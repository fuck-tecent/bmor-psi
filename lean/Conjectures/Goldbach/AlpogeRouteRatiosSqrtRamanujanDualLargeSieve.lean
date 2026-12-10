import Conjectures.Goldbach.AnalyticLargeSieve
import Mathlib
open Finset Real
open scoped ComplexConjugate
private theorem adjoint_bound {ι κ:Type*} (S:Finset ι) (T:Finset κ) (A:ι→κ→ℂ) (K:ℝ) (hK:0≤K)
    (h:∀ x:κ→ℂ, (∑ i ∈ S,‖∑ j ∈ T,x j*A i j‖^2) ≤ K*(∑ j ∈ T,‖x j‖^2))
    (c:ι→ℂ) :
    (∑ j ∈ T,‖∑ i ∈ S,c i*conj (A i j)‖^2) ≤ K*(∑ i ∈ S,‖c i‖^2) := by
  let y := fun j=>∑ i ∈ S,c i*conj (A i j)
  let u := fun i=>∑ j ∈ T,y j*A i j
  let L := ∑ j ∈ T,‖y j‖^2
  let C := ∑ i ∈ S,‖c i‖^2
  have hL : 0≤L := sum_nonneg (fun j _=>sq_nonneg _)
  have hC : 0≤C := sum_nonneg (fun i _=>sq_nonneg _)
  have he : (L:ℂ) = ∑ i ∈ S,u i*conj (c i) := calc
    _ = ∑ j ∈ T,y j*conj (y j) := by simp [L,Complex.mul_conj']
    _ = ∑ j ∈ T,∑ i ∈ S,(y j*A i j)*conj (c i) := by
      apply sum_congr rfl;intro j _
      conv_lhs => arg 2; rw [show y j = ∑ i ∈ S,c i*conj (A i j) from rfl,map_sum]
      rw [mul_sum]
      apply sum_congr rfl;intro i _
      simp [mul_comm,mul_assoc,mul_left_comm]
    _ = _ := by rw [sum_comm];apply sum_congr rfl;intro i _;dsimp only [u];rw [sum_mul]
  have hl : L ≤ ∑ i ∈ S,‖u i‖*‖c i‖ := by
    calc
      L = ‖(L:ℂ)‖ := by simp [abs_of_nonneg hL]
      _ ≤ _ := by rw [he];simpa [norm_mul] using norm_sum_le S (fun i=>u i*conj (c i))
  have H := (pow_le_pow_left₀ hL hl 2).trans (sum_mul_sq_le_sq_mul_sq S (fun i=>‖u i‖) (fun i=>‖c i‖))
  have H' : L^2 ≤ (K*L)*C := H.trans (mul_le_mul_of_nonneg_right (h y) hC)
  change L≤K*C
  rcases eq_or_lt_of_le hL with h0|hp
  · rw [←h0]; exact mul_nonneg hK hC
  · exact le_of_mul_le_mul_right (b:=L) (by nlinarith only [H'] : L*L≤K*C*L) hp
set_option maxHeartbeats 500000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanDualLargeSieve : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    ∀ (M H T : ℕ) (c : ℕ → ℕ → ℂ),
      (∑ n ∈ Finset.Ico M (M+H),
        ‖∑ q ∈ Finset.Icc 1 T, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          c q a*e (-(n : ℝ)*(a : ℝ)/(q : ℝ))‖^2) ≤
        (Real.pi*(H : ℝ)+(T : ℝ)^2)*
          (∑ q ∈ Finset.Icc 1 T, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖c q a‖^2)) := by
  classical
  intro e M H T c
  let S : Finset (Σ _q:ℕ,ℕ) := (Icc 1 T).sigma (fun q=>(range q).filter (fun a=>a.Coprime q))
  let A := fun (i:Σ _q:ℕ,ℕ) (n:ℕ)=>e ((n:ℝ)*((i.2:ℝ)/(i.1:ℝ)))
  have hd (x:ℕ→ℂ) : (∑ i ∈ S,‖∑ j ∈ Ico M (M+H),x j*A i j‖^2) ≤ (π*(H:ℝ)+(T:ℝ)^2)*(∑ j ∈ Ico M (M+H),‖x j‖^2) := by
    dsimp only [S];rw [sum_sigma];exact Conjectures.Goldbach.AnalyticLargeSieve M H T x
  have ha (i:Σ _q:ℕ,ℕ) (j:ℕ) : conj (A i j)=e (-(j:ℝ)*(i.2:ℝ)/(i.1:ℝ)) := by
    dsimp only [A,e]
    rw [←Complex.exp_conj];congr 1
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I];push_cast;ring
  have ht := adjoint_bound S (Ico M (M+H)) A _ (by positivity) hd (fun i=>c i.1 i.2)
  simpa only [ha,S,sum_sigma] using ht