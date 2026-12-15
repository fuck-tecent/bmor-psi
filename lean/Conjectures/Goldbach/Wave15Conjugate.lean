import Mathlib
import Conjectures.Goldbach.GmDirichletZeroCount

-- Use the real-axis nonvanishing and conjugate-order lemmas from
-- GmDirichletZeroCount, namespace ZetaCaseQ1 (goldbach-proofs, f6b59d19d).
open Conjectures.Goldbach.GmDirichletZeroCountAux.ZetaCaseQ1
open scoped ComplexConjugate

theorem Conjectures.Goldbach.Wave15Conjugate : (by
  classical
  exact
    let zeros := fun (T : ℝ) (S : Finset ℂ) => ∀ r : ℂ,
     (r ∈ S ↔ 0 < r.re ∧ r.re < 1 ∧ |r.im| ≤ T ∧ riemannZeta r = 0)
    let W := fun (S : Finset ℂ) (x : ℝ) =>
     x - (∑ r ∈ S, (analyticOrderNatAt riemannZeta r : ℂ)*(x : ℂ)^r/r).re -
     Real.log (2*Real.pi) - Real.log (1-1/x^2)/2
    let J := fun (S : Finset ℂ) (n : ℕ) => W S (n+1/2) - W S ((n : ℝ)-1/2)
    ∀ (T x : ℝ) (S : Finset ℂ), 2 ≤ T → 1 < x → zeros T S →
     let f := fun r : ℂ => (analyticOrderNatAt riemannZeta r : ℂ)*(x : ℂ)^r/r
     (∑ r ∈ S, f r).re = 2*(∑ r ∈ S.filter (fun r => 0 < r.im), f r).re) := by
  classical
  intro zeros W J T x S _ hx hS f
  have hmem (z : ℂ) (hz : z ∈ S) : conj z ∈ S := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (hS z).mp hz
    exact (hS _).mpr ⟨h₁, h₂, by simpa using h₃, by rw [riemannZeta_conj, h₄, map_zero]⟩
  have him (z : ℂ) (hz : z ∈ S) : z.im ≠ 0 := by
    obtain ⟨h₁,h₂,_,h₄⟩ := (hS z).mp hz
    intro he
    have eq : (z.re : ℂ) = z := by apply Complex.ext <;> simp [he]
    exact riemannZeta_ne_zero_of_re_Ioo h₁ h₂ (eq.symm ▸ h₄)
  have hc (z : ℂ) (hz : z ∈ S) : f (conj z) = conj (f z) := by
    have h₁ : z ≠ 1 := by intro h; exact him z hz (by simp [h])
    have hx' : (x : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg (by linarith : 0 ≤ x)]
      exact Real.pi_pos.ne
    dsimp only [f]
    rw [analyticOrderNatAt_riemannZeta_conj h₁, Complex.cpow_conj _ _ hx',
      Complex.conj_ofReal, map_div₀, map_mul, map_natCast]
  rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_filter_add_sum_filter_not S
    (fun z => 0 < z.im) (fun z => (f z).re), two_mul]
  congr 1
  refine Finset.sum_bij (fun z _ => conj z) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hmem z h, by simpa using lt_of_le_of_ne (le_of_not_gt h') (him z h)⟩
  · intro a _ b _ e
    exact (starRingEnd ℂ).injective e
  · intro z hz
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hz
    exact ⟨conj z, Finset.mem_filter.mpr ⟨hmem z h, by simp; linarith⟩, Complex.conj_conj z⟩
  · intro z hz
    rw [hc z (Finset.mem_filter.mp hz).1, Complex.conj_re]
