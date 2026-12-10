import Mathlib

namespace KCSevenMinor

def frameDet {R : Type*} [Ring R] (v w : R × R) : R :=
  v.1 * w.2 - v.2 * w.1

def scaledFrame (w w₀ : ℤ × ℤ) (g : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (v.1 * w.1 - g * v.2 * w₀.1, v.1 * w.2 - g * v.2 * w₀.2)

theorem scaledFrame_det {w w₀ : ℤ × ℤ} (h : frameDet w w₀ = 1) (g : ℤ)
    (v v' : ℤ × ℤ) :
    frameDet (scaledFrame w w₀ g v) (scaledFrame w w₀ g v') = -g * frameDet v v' := by
  dsimp only [frameDet, scaledFrame] at h ⊢
  linear_combination -g * (v.1 * v'.2 - v.2 * v'.1) * h

theorem scaledFrame_det_base {w w₀ : ℤ × ℤ} (h : frameDet w w₀ = 1) (g : ℤ)
    (v : ℤ × ℤ) : frameDet w (scaledFrame w w₀ g v) = -g * v.2 := by
  dsimp only [frameDet, scaledFrame] at h ⊢
  linear_combination -g * v.2 * h

/-- Form the real identity (C.21), with the determinant convention of the paper
implemented by the second column \`-g*w₀\` of the scaled frame. -/
theorem scaledFrame_relative_eq {w w₀ : ℤ × ℤ} (h : frameDet w w₀ = 1)
    {g e e' b b' s x j u : ℤ} (hg : g ≠ 0)
    (hdet : frameDet (scaledFrame w w₀ g (j, u)) (scaledFrame w w₀ g (x, e * (b - e' * s))) =
      -g * (e' * (b' - e * s))) (α : ℝ) :
    j * e * (b - e' * s) - u * x = e' * (b' - e * s) ∧
    let τv : ℝ := (x : ℝ) + (e : ℝ) * ((b : ℝ) - (e' : ℝ) * (s : ℝ)) * α
    let τz : ℝ := (j : ℝ) + (u : ℝ) * α
    (u : ℝ) * τv = (e : ℝ) * (b : ℝ) * τz - (e' : ℝ) * (b' : ℝ) +
      (1 - τz) * (e : ℝ) * (e' : ℝ) * (s : ℝ) := by
  rw [scaledFrame_det h] at hdet
  have heq := mul_left_cancel₀ (neg_ne_zero.mpr hg) hdet
  have heq' : j * e * (b - e' * s) - u * x = e' * (b' - e * s) := by
    dsimp only [frameDet] at heq
    linear_combination heq
  refine ⟨heq', ?_⟩
  dsimp only
  have heqR :
      (j : ℝ) * (e : ℝ) * ((b : ℝ) - (e' : ℝ) * (s : ℝ)) - (u : ℝ) * (x : ℝ) =
        (e' : ℝ) * ((b' : ℝ) - (e : ℝ) * (s : ℝ)) := by exact_mod_cast heq'
  linear_combination -heqR

private theorem eq_of_det_fiber {R : Type*} [CommRing R] [IsDomain R]
    {w v v' : R × R} {c : R} (hc : c ≠ 0) (hv : frameDet w v = c)
    (hv' : frameDet w v' = c) (hvline : frameDet v v' = 0) : v = v' := by
  dsimp only [frameDet] at hv hv' hvline
  have h1 : c * (v.1 - v'.1) = 0 := by
    linear_combination w.1 * hvline + v'.1 * hv - v.1 * hv'
  have h2 : c * (v.2 - v'.2) = 0 := by
    linear_combination w.2 * hvline + v'.2 * hv - v.2 * hv'
  exact Prod.ext
    (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hc))
    (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hc))

theorem primeFactors_dvd_int {N : ℕ} (hN : Squarefree N) {z : ℤ}
    (h : ∀ p ∈ N.primeFactors, (p : ℤ) ∣ z) : (N : ℤ) ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [Int.natCast_dvd, ← Nat.prod_primeFactors_of_squarefree hN]
  apply (Nat.prod_primeFactors_dvd_iff (Int.natAbs_ne_zero.mpr hz)).mpr
  intro p hp
  exact Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, Int.natCast_dvd.mp (h p hp), Int.natAbs_ne_zero.mpr hz⟩

/-- In Appendix C.8, returned primes fix a single residue class of positions.
The determinant residue is the same for all candidate positions and is a unit
at every prime factor of the return product. -/
theorem det_same_residue {N : ℕ} (hN : Squarefree N) {w v v' : ℤ × ℤ} {c : ℤ}
    (hc : ∀ p ∈ N.primeFactors, ¬ (p : ℤ) ∣ c)
    (hv : (N : ℤ) ∣ frameDet w v - c) (hv' : (N : ℤ) ∣ frameDet w v' - c)
    (hline : (N : ℤ) ∣ frameDet v v') :
    Int.ModEq (N : ℤ) v.1 v'.1 ∧ Int.ModEq (N : ℤ) v.2 v'.2 := by
  have hdvd (p : ℕ) (hp : p ∈ N.primeFactors) :
      (p : ℤ) ∣ v'.1 - v.1 ∧ (p : ℤ) ∣ v'.2 - v.2 := by
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    let embed (z : ℤ × ℤ) : ZMod p × ZMod p := (z.1, z.2)
    have hemb (y z : ℤ × ℤ) : ((frameDet (R := ℤ) y z : ℤ) : ZMod p) =
        frameDet (embed y) (embed z) := by
      simp only [frameDet, embed, Int.cast_sub, Int.cast_mul]
    have hpN : (p : ℤ) ∣ (N : ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
    have hc' : (c : ZMod p) ≠ 0 :=
      fun h => hc p hp ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h)
    have hve : frameDet (embed w) (embed v) = (c : ZMod p) := by
      have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (frameDet w v - c) p).mpr (hpN.trans hv)
      rw [Int.cast_sub, hemb] at he
      exact sub_eq_zero.mp he
    have hve' : frameDet (embed w) (embed v') = (c : ZMod p) := by
      have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (frameDet w v' - c) p).mpr (hpN.trans hv')
      rw [Int.cast_sub, hemb] at he
      exact sub_eq_zero.mp he
    have hlinee : frameDet (embed v) (embed v') = 0 := by
      have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (frameDet v v') p).mpr (hpN.trans hline)
      rwa [hemb] at he
    have heq := eq_of_det_fiber hc' hve hve' hlinee
    exact ⟨(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrArg Prod.fst heq),
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrArg Prod.snd heq)⟩
  exact ⟨Int.modEq_iff_dvd.mpr (primeFactors_dvd_int hN fun p hp => (hdvd p hp).1),
    Int.modEq_iff_dvd.mpr (primeFactors_dvd_int hN fun p hp => (hdvd p hp).2)⟩

end KCSevenMinor
