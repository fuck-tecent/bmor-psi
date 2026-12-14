import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Tactic

theorem Conjectures.Goldbach.Schur1912PolynomialInfinitelyManyPrimeDivisors : (letI := Classical.propDecidable;
∀ (f : Polynomial ℤ), 1 ≤ f.natDegree →
  ∀ (M : ℕ), ∃ (p : ℕ), Nat.Prime p ∧ M < p ∧ ∃ (n : ℤ), (p : ℤ) ∣ f.eval n) := by
  intro f hf M
  let c := f.eval 0
  by_cases hc : c = 0
  · obtain ⟨p, hM, hp⟩ := Nat.exists_infinite_primes (M+1)
    exact ⟨p,hp,hM,0,show (p:ℤ) ∣ c by rw [hc]; exact dvd_zero _⟩
  let g := f.map (Int.castRingHom ℝ)
  have hg : 0 < g.natDegree := by
    dsimp [g]
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ))]
    omega
  have ht := g.abs_tendsto_atTop (Polynomial.natDegree_pos_iff_degree_pos.mp hg)
  obtain ⟨Lr,hL⟩ := Filter.tendsto_atTop_atTop.mp ht ((|c|:ℤ)+1)
  let L : ℤ := ⌈Lr⌉
  let F : ℤ := M.factorial
  have hF : 0 < F := by dsimp [F]; exact_mod_cast M.factorial_pos
  let n := c^2*F*(|L|+1)
  have hn : L ≤ n := by
    have hpos : 1 ≤ c^2*F := by have : 0 < c^2*F := mul_pos (sq_pos_of_ne_zero hc) hF; omega
    exact (le_abs_self L).trans (by dsimp [n]; nlinarith [mul_le_mul_of_nonneg_right hpos (show 0 ≤ |L|+1 by positivity)])
  have hreal := hL (n:ℝ) ((Int.le_ceil Lr).trans (show (L:ℝ) ≤ n by exact_mod_cast hn))
  change ((|c|:ℤ):ℝ)+1 ≤ |(f.map (Int.castRingHom ℝ)).eval (Int.castRingHom ℝ n)| at hreal
  rw [Polynomial.eval_map_apply] at hreal
  change ((|c|:ℤ):ℝ)+1 ≤ |((f.eval n:ℤ):ℝ)| at hreal
  have h : |c|+1 ≤ |f.eval n| := by exact_mod_cast hreal
  obtain ⟨v,hv⟩ := Polynomial.sub_dvd_eval_sub n 0 f
  let z := 1 + F*(c*(|L|+1)*v)
  have he : f.eval n = c*z := by
    change f.eval n - c = (n-0)*v at hv
    dsimp [n] at hv
    dsimp [z]
    linarith only [hv]
  have hz : z.natAbs ≠ 1 := by
    intro hz
    have hab : |z| = 1 := by rw [← Int.natCast_natAbs, hz]; rfl
    change |c|+1 ≤ |f.eval n| at h
    rw [he,abs_mul,hab,mul_one] at h
    omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hz
  have hpz : (p:ℤ) ∣ z := Int.natCast_dvd.mpr hd
  refine ⟨p,hp,?_,n,he ▸ dvd_mul_of_dvd_right hpz _⟩
  by_contra! hle
  have hpf : (p:ℤ) ∣ F := by dsimp [F]; exact_mod_cast Nat.dvd_factorial hp.pos hle
  have hone := dvd_sub hpz (dvd_mul_of_dvd_left hpf (c*(|L|+1)*v))
  have hone' : (p:ℤ) ∣ 1 := by simpa [z] using hone
  exact hp.not_dvd_one (by exact_mod_cast hone')
