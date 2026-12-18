import Conjectures.TriangleLogSaving.X10.BaseX

open Finset Polynomial
namespace X10

theorem block_approx (a L m t h : ℕ) (hL : L = 4*a*m) (E : ℕ → ℕ → ℝ)
    (he : CoreWitness m t h E) (s : ℕ → ℕ → ℝ) (hs : ∀ c d, |s c d| = 1)
    (F : ℕ → ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hF : ∀ x y : ℕ, L/4 ≤ x → L/4 ≤ y → x+t*h < 3*L/4 → y+t*h < 3*L/4 →
      ∃ p : ℝ[X], p.natDegree < t ∧ ∀ i ≤ t, |F (x+i*h) (y+i*h) - p.eval (i:ℝ)| ≤ δ) :
    |∑ c ∈ range a, ∑ d ∈ range a, s c d *
      quad m (fun x y => E x y * F (a*m+(c*m+x)) (a*m+a*m+(d*m+y)))| ≤ (L:ℝ)^2*δ := by
  rw [mul_assoc] at hL
  calc
    _ ≤ ∑ _c ∈ range a, ∑ _d ∈ range a, (m:ℝ)^2*δ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro c hc
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro d hd
      rw [abs_mul,hs,one_mul]
      apply he.2.2.2 (fun x y => F (a*m+(c*m+x)) (a*m+a*m+(d*m+y))) δ hδ
      intro x _ y _ hx hy
      have hc' := Nat.mul_le_mul_right m (show c+1 ≤ a from mem_range.mp hc)
      have hd' := Nat.mul_le_mul_right m (show d+1 ≤ a from mem_range.mp hd)
      rw [Nat.add_mul, Nat.one_mul] at hc' hd'
      obtain ⟨p,hp,hf⟩ := hF (a*m+(c*m+x)) (a*m+a*m+(d*m+y))
        (by omega) (by omega) (by omega) (by omega)
      refine ⟨p,hp,?_⟩
      simpa only [Nat.add_assoc] using hf
    _ ≤ (L:ℝ)^2*δ := by
      have heq : (L:ℝ) = 4*((a:ℝ)*m) := by exact_mod_cast hL
      rw [heq]
      simp only [Finset.sum_const,card_range,nsmul_eq_mul]
      have hle : 0 ≤ (a:ℝ)^2 * (m:ℝ)^2 * δ := by positivity
      nlinarith

end X10
