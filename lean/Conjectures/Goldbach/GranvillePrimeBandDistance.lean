import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

namespace PrimeBandDistance
private noncomputable def phase (v : ℝ) (p : ℕ) : ℂ :=
  Complex.exp (((v * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)

private theorem phase_shift (s t : ℝ) (p : ℕ) (c : ℂ) :
    (phase s p * star (c * phase t p)).re = (c * phase (t-s) p).re := by
  change (phase s p * (starRingEnd ℂ) (c * phase t p)).re = _
  rw [← Complex.conj_re (phase s p * (starRingEnd ℂ) (c * phase t p)), map_mul,
    Complex.conj_conj]
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 3
  push_cast
  ring

private theorem phase_norm (s : ℝ) (p : ℕ) : ‖phase s p‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

end PrimeBandDistance


theorem Conjectures.Goldbach.GranvillePrimeBandDistance : (by
  classical
  exact ∀ (Y U : ℕ) (X Q τ B D : ℝ) (f : ℕ → ℂ),
    2 ≤ Y → Y ≤ U → (U : ℝ) ≤ X → 1 ≤ Q →
    (∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1) →
    let P := Nat.primesLE U \ Nat.primesLE Y
    (∀ p ∈ P, f p = Complex.exp (((τ * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) →
    |(∑ p ∈ P, 1 / (p : ℝ)) -
      (Real.log (Real.log (U : ℝ)) - Real.log (Real.log (Y : ℝ)))| ≤ D →
    (∀ q : ℕ, 0 < q → (q : ℝ) ≤ Q → ∀ (χ : DirichletCharacter ℂ q) (u : ℝ),
      |τ| - X ≤ |u| → |u| ≤ |τ| + X →
      |(∑ p ∈ P, (χ (p : ZMod q) *
        Complex.exp (((u * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) / (p : ℂ)).re| ≤ B) →
    let M : ℝ := sInf {v : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q ∧
      ∃ χ : DirichletCharacter ℂ q, ∃ t : ℝ, |t| ≤ X ∧
        v = Finset.sum (Nat.primesLE ⌊X⌋₊) (fun p : ℕ =>
          (1 - (f p * star (χ (p : ZMod q) *
            Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ))}
    Real.log (Real.log (U : ℝ)) - Real.log (Real.log (Y : ℝ)) - D - B ≤ M)  := by
  classical
  intro Y U X Q τ B D f hY hYU hUX hQ hf
  let P := Nat.primesLE U \ Nat.primesLE Y
  intro _P hp hmass htwist
  dsimp only
  let L := Real.log (Real.log (U : ℝ)) - Real.log (Real.log (Y : ℝ))
  have hX : 0 ≤ X := (show (0 : ℝ) ≤ U by positivity).trans hUX
  apply le_csInf
  · refine ⟨_, 1, by decide, by simpa using hQ, 1, 0, ?_, rfl⟩
    simpa using hX
  · rintro v ⟨q, hq, hqQ, χ, t, ht, rfl⟩
    letI : NeZero q := ⟨hq.ne'⟩
    let g (p : ℕ) := (1 - (f p * star (χ (p : ZMod q) * PrimeBandDistance.phase t p)).re) /
      (p : ℝ)
    change L - D - B ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, g p
    have hsub : P ⊆ Nat.primesLE ⌊X⌋₊ := by
      intro p hp'
      obtain ⟨hpu, hprime⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp').1
      exact Nat.mem_primesLE.mpr ⟨hpu.trans (Nat.le_floor hUX), hprime⟩
    have hnonneg (p : ℕ) (hprime : p.Prime) : 0 ≤ g p := by
      dsimp [g]
      apply div_nonneg _ (by positivity)
      apply sub_nonneg.mpr
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj, norm_mul, PrimeBandDistance.phase_norm, mul_one]
      exact mul_le_one₀ (hf p hprime) (norm_nonneg _) (χ.norm_le_one _)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp' _ =>
      hnonneg p (Nat.mem_primesLE.mp hp').2))
    have hphase (p : ℕ) (hP : p ∈ P) :
        g p = 1 / (p : ℝ) -
          ((χ (p : ZMod q) * PrimeBandDistance.phase (t-τ) p) / (p : ℂ)).re := by
      unfold g
      have H : f p = PrimeBandDistance.phase τ p := hp p hP
      rw [H, PrimeBandDistance.phase_shift, sub_div]
      congr 1
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
    have hs : (∑ p ∈ P, g p) = (∑ p ∈ P, 1 / (p : ℝ)) -
        ∑ p ∈ P, ((χ (p : ZMod q) * PrimeBandDistance.phase (t-τ) p) / (p : ℂ)).re := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl hphase
    rw [hs]
    have hl : |τ|-X ≤ |t-τ| := by
      rw [abs_sub_comm t τ]
      have hh := abs_sub_abs_le_abs_sub τ t
      linarith [hh]
    have hh : |t-τ| ≤ |τ|+X := by
      calc
        _ ≤ |t|+|τ| := abs_sub _ _
        _ ≤ _ := by linarith
    have hB := htwist q hq hqQ χ (t-τ) hl hh
    change |Complex.reAddGroupHom (∑ p ∈ P, (χ (p : ZMod q) *
      PrimeBandDistance.phase (t-τ) p) / (p : ℂ))| ≤ B at hB
    rw [map_sum] at hB
    change |(∑ p ∈ P, ((χ (p : ZMod q) * PrimeBandDistance.phase (t-τ) p) / (p : ℂ)).re)| ≤ B at hB
    change |(∑ p ∈ P, 1 / (p : ℝ)) - L| ≤ D at hmass
    linarith [(abs_le.mp hB).2, (abs_le.mp hmass).1]

