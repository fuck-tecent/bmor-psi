import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEvenOddMomentTransport

/- Normalize the finite wave sum with ParityMomentTransport.normalize.
The zero-wave case of its transport theorem controls the entire parity term. -/
open MeasureTheory Set ParityMomentTransport
namespace CountTransfer
noncomputable section

def kernel (N j : ℕ) (η θ γ : ℝ) :=
  ∫ u : ℝ in Set.Ioi (0 : ℝ),
    let x := Real.exp u/(N : ℝ)
    let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
    (((1-Real.exp (-(5/2-η)*u))*x^(j+1) : ℝ) : ℂ)*
      Complex.exp (-rate*(x : ℂ))*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)

def rest (N j : ℕ) (η θ a : ℝ) := J N j η θ a (fun _ => 0)

theorem rest_bound {N j : ℕ} (hN : 2 ≤ N) {η θ : ℝ} (he : 0 < η) (he' : η ≤ 1/16) :
    ‖rest N j η θ 0 - rest N j η θ 1‖ ≤
      (N : ℝ)^(-1/2 : ℝ)*Real.Gamma ((j : ℝ)+1/2)/(84 : ℝ)^((j : ℝ)+1/2) := by
  let z : Fin 0 → ℝ := fun _ => 0
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hz : full z z = fun _ => 0 := by funext u; simp [full,waves]
  have h := transport hn he he' j θ z z z z
  rw [hz] at h
  simpa only [rest,Nat.cast_zero,zero_add,Finset.univ_eq_empty,Finset.sum_empty,mul_zero] using h

theorem decompose {N j : ℕ} (hN : 2 ≤ N) {η θ a : ℝ} (he : 0 < η) (he' : η ≤ 1/16)
    (ha : 0 ≤ a) (S : Finset ℝ) (m : ℝ → ℕ) (x : ℝ → ℝ) (Z : ℝ → ℂ)
    (hz : ∀ u, Z u = ∑ i ∈ S, (m i : ℂ) * phase (x i) u) :
    J N j η θ a Z = (∑ i ∈ S, (m i : ℂ) * kernel N j η θ (x i)) + rest N j η θ a := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let p := (j : ℝ)+1
  have hp : 0 < p := by unfold p; positivity
  let U := Ioi (0 : ℝ)
  let atom := fun (γ u : ℝ) => (delta η u : ℂ) * radial N p θ u * phase γ u
  have hint (γ : ℝ) : IntegrableOn (atom γ) U := by
    have hm : Measurable (atom γ) := by
      unfold atom delta radial phase X
      fun_prop
    apply (moment hn hp).1.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    obtain ⟨hl,hu',_⟩ := delta_bounds he he' hu
    dsimp only [atom, phase]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul,
      Complex.norm_real,Real.norm_of_nonneg hl,norm_radial hn]
    exact mul_le_of_le_one_left (E_nonneg hn p u) hu'
  have hatom (γ : ℝ) : (∫ u in U, atom γ u) = kernel N j η θ γ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    have hx : X N u ^ p = X N u ^ (j+1) := by
      rw [show p = ((j+1 : ℕ) : ℝ) by simp [p], Real.rpow_natCast]
    dsimp only [atom,radial,phase,delta]
    rw [hx, show -(84 - 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I) = -84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I by ring]
    simp only [X,Complex.ofReal_mul]
    ring
  let z : Fin 0 → ℝ := fun _ => 0
  have ht : IntegrableOn (profile N p η θ a (fun _ => 0)) U := by
    have hz0 : full z z = fun _ => 0 := by funext u; simp [full,waves]
    rw [← hz0]
    exact profile_int hn hp he he' ha θ z z
  have hi (i : ℝ) (_ : i ∈ S) : Integrable (fun u => (m i : ℂ) * atom (x i) u)
      (volume.restrict U) := (hint _).const_mul _
  have splitp : profile N p η θ a Z =
      fun u => (∑ i ∈ S, (m i : ℂ) * atom (x i) u) + profile N p η θ a (fun _ => 0) u := by
    funext u
    simp only [profile,hz,zero_add,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [atom]
    ring
  rw [rest,normalize hn,normalize hn,splitp,integral_add (integrable_finsetSum _ hi) ht,
    integral_finsetSum _ hi]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,hatom]

end
end CountTransfer
