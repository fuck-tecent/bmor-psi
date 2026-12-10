import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.NearAbel

open Finset

noncomputable section

namespace KcCriticalNear

def wave (t : ℝ) : ℂ := Complex.exp (Complex.I * ((2*Real.pi*t : ℝ) : ℂ))

theorem wave_norm (t : ℝ) : ‖wave t‖ = 1 := by
  unfold wave
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem wave_add (s t : ℝ) : wave (s+t) = wave s * wave t := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_dist (s t : ℝ) : ‖wave s - wave t‖ ≤ (2*Real.pi)*|s-t| := by
  have he : wave s - wave t = wave t * (wave (s-t) - 1) := by
    rw [mul_sub, ← wave_add, add_sub_cancel, mul_one]
  rw [he, norm_mul, wave_norm, one_mul, wave, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2*|(2*Real.pi*(s-t))/2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = _ := by rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]; norm_num; ring

def angular (u d : ℕ) (β : ℝ) (i : ℕ) := wave (β*((u+1+i : ℕ) : ℝ)^d)

theorem angular_variation (u k d : ℕ) (β : ℝ) :
    variation (angular u d β) k ≤ 1 + 2*Real.pi*|β| * ((u+k+1 : ℕ) : ℝ)^d := by
  let x (i : ℕ) : ℝ := ((u+1+i : ℕ) : ℝ)^d
  have hstep (i : ℕ) : x i ≤ x (i+1) := by dsimp [x]; gcongr; omega
  have hdiff (i : ℕ) : ‖angular u d β (i+1) - angular u d β i‖ ≤
      (2*Real.pi*|β|)*(x (i+1)-x i) := by
    refine (wave_dist (β*x (i+1)) (β*x i)).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hstep i))]
    exact le_of_eq (by ring)
  unfold variation
  rw [show ‖angular u d β (k-1)‖ = 1 from wave_norm _]
  apply add_le_add_right
  calc
    _ ≤ ∑ i ∈ range (k-1), (2*Real.pi*|β|)*(x (i+1)-x i) := sum_le_sum fun i _ => hdiff i
    _ = (2*Real.pi*|β|)*(x (k-1)-x 0) := by rw [← mul_sum, sum_range_sub]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hx0 : 0 ≤ x 0 := by dsimp [x]; positivity
      refine (sub_le_self _ hx0).trans ?_
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact_mod_cast (show u+1+(k-1) ≤ u+k+1 by omega)

def oscillatory (u k d : ℕ) (α : ℝ) : ℂ :=
  ∑ i ∈ range k, (primeLog (u+1+i) : ℂ) * angular u d α i

def rationalFactor (q d : ℕ) [NeZero q] (a : ℤ) (n : ℕ) : ℂ :=
  ZMod.stdAddChar ((a : ZMod q)*(n : ZMod q)^d)

theorem rationalFactor_eq (q d : ℕ) [NeZero q] (a : ℤ) (n : ℕ) :
    rationalFactor q d a (Nat.mod n q) = wave (((a : ℝ)/q)*(n : ℝ)^d) := by
  unfold rationalFactor wave
  rw [show ((Nat.mod n q : ℕ) : ZMod q) = (n : ZMod q) from ZMod.natCast_mod n q]
  have h := ZMod.stdAddChar_coe (N := q) (a*(n : ℤ)^d)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at h
  rw [h]
  congr 1
  push_cast
  ring

theorem near_weighted
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u k q d : ℕ) [NeZero q], 2 ≤ u → q ≤ u → ∀ (a : ℤ) (β : ℝ),
      ‖oscillatory u k d ((a : ℝ)/q+β) -
        mean q (rationalFactor q d a) * (∑ i ∈ range k, angular u d β i)‖ ≤
        (q : ℝ)*errorSize C q (u+k)*(1+2*Real.pi*|β| * ((u+k+1 : ℕ) : ℝ)^d) := by
  obtain ⟨C,hC,H⟩ := reduced_sum hGRH
  refine ⟨C,hC,?_⟩
  intro u k q d _ hu hqu a β
  have eq : oscillatory u k d ((a : ℝ)/q+β) =
      signal u k q (rationalFactor q d a) (angular u d β) := by
    unfold oscillatory signal
    apply sum_congr rfl
    intro i _
    rw [rationalFactor_eq]
    unfold angular
    rw [add_mul, wave_add]
    ring
  rw [eq]
  have hg (a' : ℕ) (ha' : a' ∈ classes q) : ‖rationalFactor q d a a'‖ ≤ 1 := by
    have hx : Nat.mod a' q = a' := Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha').1)
    rw [← hx, rationalFactor_eq, wave_norm]
  apply (H u k q hu (NeZero.pos q) hqu _ _ hg).trans
  apply mul_le_mul_of_nonneg_left (angular_variation _ _ _ _)
  have hu1 : (1 : ℝ) ≤ ((u+k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ u+k by omega)
  dsimp [errorSize]
  positivity [Real.log_nonneg hu1]

private theorem variation_decreasing (f : ℕ → ℂ) (v : ℕ → ℝ)
    (hf : ∀ i, ‖f i‖ = 1) (hv : ∀ i, 0 ≤ v i) (hm : Antitone v) (k : ℕ) :
    variation (fun i => (v i : ℂ)*f i) k ≤ v 0 * variation f k := by
  have step (i : ℕ) :
      ‖(v (i+1) : ℂ)*f (i+1) - (v i : ℂ)*f i‖ ≤
        (v i-v (i+1)) + v 0*‖f (i+1)-f i‖ := by
    have eq : (v (i+1) : ℂ)*f (i+1) - (v i : ℂ)*f i =
        ((v (i+1)-v i : ℝ) : ℂ)*f i + (v (i+1) : ℂ)*(f (i+1)-f i) := by push_cast; ring
    rw [eq]
    apply (norm_add_le _ _).trans
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hf, mul_one,
      abs_of_nonpos (sub_nonpos.mpr (hm (Nat.le_succ i))), abs_of_nonneg (hv _), neg_sub]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (hm (Nat.zero_le _)) (norm_nonneg _)) _
  have H := sum_le_sum (s := range (k-1)) (fun i _ => step i)
  rw [sum_add_distrib, sum_range_sub', ← mul_sum] at H
  unfold variation
  simp only [norm_mul, hf, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv _), mul_one]
  linarith

def unweighted (u k d : ℕ) (α : ℝ) : ℂ :=
  ∑ i ∈ (range k).filter (fun i => (u+1+i).Prime), angular u d α i

def inverseLog (u : ℕ) (i : ℕ) : ℝ := (Real.log ((u+1+i : ℕ) : ℝ))⁻¹

theorem near_unweighted
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u k q d : ℕ) [NeZero q], 2 ≤ u → q ≤ u → ∀ (a : ℤ) (β : ℝ),
      ‖unweighted u k d ((a : ℝ)/q+β) - mean q (rationalFactor q d a) *
        (∑ i ∈ range k, (inverseLog u i : ℂ)*angular u d β i)‖ ≤
        (q : ℝ)*errorSize C q (u+k)*
          (inverseLog u 0*(1+2*Real.pi*|β| * ((u+k+1 : ℕ) : ℝ)^d)) := by
  classical
  obtain ⟨C,hC,H⟩ := reduced_sum hGRH
  refine ⟨C,hC,?_⟩
  intro u k q d _ hu hqu a β
  have hl (i : ℕ) : 0 < Real.log ((u+1+i : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < u+1+i by omega))
  have hv (i : ℕ) : 0 ≤ inverseLog u i := (inv_pos.mpr (hl i)).le
  have hm : Antitone (inverseLog u) := by
    intro i j hij
    apply inv_anti₀ (hl i)
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show u+1+i ≤ u+1+j by omega)
  let f := fun i => (inverseLog u i : ℂ) * angular u d β i
  have eq : unweighted u k d ((a : ℝ)/q+β) =
      signal u k q (rationalFactor q d a) f := by
    unfold unweighted signal
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    rw [rationalFactor_eq]
    unfold f angular inverseLog primeLog
    by_cases hp : (u+1+i).Prime
    · simp only [hp, ite_true, Complex.ofReal_inv, add_mul, wave_add]
      have hne : ((Real.log ((u+1+i : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hl i).ne'
      field_simp
    · simp only [hp, ite_false, Complex.ofReal_zero, zero_mul, mul_zero]
  rw [eq]
  have hg (a' : ℕ) (ha' : a' ∈ classes q) : ‖rationalFactor q d a a'‖ ≤ 1 := by
    have hx : Nat.mod a' q = a' := Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha').1)
    rw [← hx, rationalFactor_eq, wave_norm]
  have hvar := variation_decreasing (angular u d β) (inverseLog u) (fun _ => wave_norm _) hv hm k
  apply (H u k q hu (NeZero.pos q) hqu _ _ hg).trans
  apply mul_le_mul_of_nonneg_left (hvar.trans (mul_le_mul_of_nonneg_left (angular_variation _ _ _ _) (hv 0)))
  have hu1 : (1 : ℝ) ≤ ((u+k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ u+k by omega)
  dsimp [errorSize]
  positivity [Real.log_nonneg hu1]

end KcCriticalNear
