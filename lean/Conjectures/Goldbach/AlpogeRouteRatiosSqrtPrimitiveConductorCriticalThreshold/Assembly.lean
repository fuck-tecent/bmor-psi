import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveConductorCriticalThreshold.ConductorSum
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveConductorCriticalThreshold.LogTransfer

namespace RatiosThreshold
open Finset

theorem assemble_from_pointwise (N : ℕ) (X C C₀ loss a s v b γ : ℝ)
    (hX : 1 ≤ X) (hNX : X ≤ N) (hC : 0 ≤ C) (hc : 0 ≤ C₀) (hl : 0 < loss)
    (hv : 0 ≤ v) (hs : 1/2 ≤ s) (ht : 1/2 ≤ s-v) (hb : 0 ≤ b) (hg : 0 < γ)
    (γ_eq : γ = 1-s-a-1/24) (f : ℕ → ℝ)
    (vanish : ∀ q ∈ N.divisors, q % 4=2 → f q=0)
    (pointwise : ∀ q ∈ N.divisors, 13 ≤ q → q % 4 ≠ 2 →
      f q ≤ (C*C₀^loss)*((1+100*Real.log (2*(N:ℝ)))^b)*
      ((1+(30*Real.log (2*(N:ℝ))+60))^5-1)*
      (64*(q:ℝ)^(s-v)+(1/8)*(q:ℝ)^s))
    (weighted : ∀ t : ℝ, 1/2 ≤ t → (N:ℝ)/(N.totient:ℝ)*
      (∑ q ∈ N.divisors.filter (fun q => q % 4 ≠ 2), ((q:ℝ)/(N:ℝ))^t)
      ≤ 646*((N:ℝ)/X)^(1/24:ℝ))
    (maximum : ∀ (γ m u₀ : ℝ), 0 < γ → 0 ≤ m → 0 < u₀ → ∀ x : ℝ, u₀ ≤ x →
      x^m*Real.exp (-γ*x) ≤ (max u₀ (m/γ))^m*Real.exp (-γ*max u₀ (m/γ))) :
    let u := max (Real.log (2*X)+61/30) ((b+5)/γ)
    let J := C*(64*X^(-v)+1/8)*646*X^(-(1/24:ℝ))*100^b*30^5*
      Real.exp (γ*(Real.log 2+61/30-u))*u^(b+5)
    0 < J → C₀ ≤ ((3/32)/J)^(1/loss) →
    (N:ℝ)^a/(N.totient:ℝ)*(∑ q ∈ N.divisors.filter (fun q => 13 ≤ q), f q) ≤ 3/32 := by
  intro u J hJ cut
  apply close_budget hc hJ hl cut
  let D := N.divisors.filter (fun q => q % 4≠2)
  let Q := N.divisors.filter (fun q => 13≤q)
  let L := Real.log (2*(N:ℝ))
  let V := (1+100*L)^b*((1+(30*L+60))^5-1)
  let T := C*C₀^loss*V
  let g := fun q : ℕ => 64*(q:ℝ)^(s-v)+(1/8)*(q:ℝ)^s
  have hN : 0 < (N:ℝ) := by linarith
  have natpos : 0 < N := by exact_mod_cast hN
  have hφ : 0 < (N.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr natpos
  have lpos : 0 ≤ L := Real.log_nonneg (by linarith)
  have ht5 : 1 ≤ (1+(30*L+60))^5 := one_le_pow₀ (by linarith)
  have hpV : 0 ≤ V := mul_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith)
  have hpT : 0 ≤ T := by dsimp [T]; positivity
  have hpg (q : ℕ) : 0 ≤ g q := by dsimp [g]; positivity
  have sum_le : ∑ q ∈ Q, f q ≤ T*∑ q ∈ D, g q := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ q ∈ Q.filter (fun q => q % 4≠2), f q := by
        symm; apply Finset.sum_subset (Finset.filter_subset ..)
        intro q h h'
        exact vanish q (Finset.mem_filter.mp h).1 (by simpa [h] using h')
      _ ≤ ∑ q ∈ Q.filter (fun q => q % 4≠2), T*g q := by
        apply Finset.sum_le_sum
        intro q h
        obtain ⟨hq,hm⟩ := Finset.mem_filter.mp h
        obtain ⟨hd,h13⟩ := Finset.mem_filter.mp hq
        simpa only [T,V,L,g,mul_assoc] using pointwise q hd h13 hm
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q h
          obtain ⟨hq,hm⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,hm⟩
        · intro q _ _; exact mul_nonneg hpT (hpg q)
  have tw := two_weight_bound hN hφ (by linarith : (0:ℝ)<X) hNX D a s v hv hs ht weighted
  have sig : (∑ q ∈ D, g q) = 64*(∑ q ∈ D, (q:ℝ)^(s-v))+(1/8)*(∑ q ∈ D, (q:ℝ)^s) := by
    simp only [g,Finset.sum_add_distrib, Finset.mul_sum]
  rw [← sig] at tw
  have logs := log_transfer N X b γ hX hNX hb hg maximum
  have log' : (N:ℝ)^(-γ)*V ≤ (100:ℝ)^b*30^5*Real.exp (γ*(Real.log 2+61/30-u))*u^(b+5) := by
    simpa only [V,L,u,mul_assoc] using logs
  have fac : a+s+1/24-1 = -γ := by linarith
  rw [fac] at tw
  let K := (64*X^(-v)+1/8)*646*X^(-(1/24:ℝ))
  have kp : 0 ≤ K := by dsimp [K]; positivity
  calc
    _ ≤ (N:ℝ)^a/(N.totient:ℝ)*(T*∑ q ∈ D, g q) :=
      mul_le_mul_of_nonneg_left sum_le (by positivity)
    _ = T*((N:ℝ)^a/(N.totient:ℝ)*(∑ q ∈ D, g q)) := by ring
    _ ≤ T*(K*(N:ℝ)^(-γ)) := mul_le_mul_of_nonneg_left tw hpT
    _ = (C*C₀^loss*K)*((N:ℝ)^(-γ)*V) := by dsimp [T]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left log' (by positivity : 0 ≤ C*C₀^loss*K)
    _ = J*C₀^loss := by dsimp [J,K]; ring

end RatiosThreshold
