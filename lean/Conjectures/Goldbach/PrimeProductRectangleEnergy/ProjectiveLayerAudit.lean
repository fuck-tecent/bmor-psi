import Conjectures.Goldbach.PrimeProductRectangleEnergy.SharpStAggregation

open Finset
open RectangleSharp
namespace ProjectiveLayer

private theorem iSup_count {ι : Type} (S : Finset ι) (f : ι → ℕ) (n : ℕ) :
    (S.filter (fun t => n≤f t)).card*n ≤ ∑ t∈S,f t := by
  classical
  let L := S.filter (fun t => n≤f t)
  change L.card*n ≤ _
  calc
    _ = ∑ t∈L,n := by simp [Finset.sum_const]
    _ ≤ ∑ t∈L,f t := Finset.sum_le_sum (fun _ ht => (Finset.mem_filter.mp ht).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)

theorem layer_interp {ι : Type} (S : Finset ι) (w : ι → ℕ) {j N D : ℕ}
    (hj : 0 < j) (hN : ∑ t∈S,w t ≤ N) (hD : ∑ t∈S,(w t)^2 ≤ D) :
    root3 ((S.filter (fun t => j≤w t)).card:ℝ)^2 ≤ root3 (N:ℝ)*root3 (D:ℝ)/(j:ℝ) := by
  classical
  let L := S.filter (fun t => j≤w t)
  have h₁ : L.card*j≤N := (iSup_count S w j).trans hN
  have h₂ : L.card*j^2≤D := by
    have he : L = S.filter (fun t => j^2≤(w t)^2) := by
      ext t
      simp only [L,Finset.mem_filter,Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)]
    rw [he]
    exact (iSup_count S (fun t => (w t)^2) (j^2)).trans hD
  have hc : (L.card:ℝ)^2 * (j:ℝ)^3 ≤ (N:ℝ)*D := by
    have hprod := Nat.mul_le_mul h₁ h₂
    have hrc : (L.card:ℝ)*(j:ℝ)*((L.card:ℝ)*(j:ℝ)^2) ≤ (N:ℝ)*(D:ℝ) := by
      exact_mod_cast hprod
    nlinarith only [hrc]
  have hrL : root3 (L.card:ℝ)^3=(L.card:ℝ) := root3_cube (by positivity)
  have hRN : root3 (N:ℝ)^3=(N:ℝ) := root3_cube (by positivity)
  have hRD : root3 (D:ℝ)^3=(D:ℝ) := root3_cube (by positivity)
  have hx : (root3 (L.card:ℝ)^2*(j:ℝ))^3≤(root3 (N:ℝ)*root3 (D:ℝ))^3 := by
    rw [mul_pow,mul_pow,hRN,hRD,show (root3 (L.card:ℝ)^2)^3=(root3 (L.card:ℝ)^3)^2 by ring,hrL]
    exact hc
  have hx₀ : 0 ≤ root3 (L.card:ℝ)^2*(j:ℝ) := by positivity
  have hy₀ : 0 ≤ root3 (N:ℝ)*root3 (D:ℝ) := mul_nonneg (root3_nonneg (by positivity))
    (root3_nonneg (by positivity))
  exact (le_div_iff₀ (by exact_mod_cast hj)).mpr
    ((pow_le_pow_iff_left₀ hx₀ hy₀ (by decide : (3:ℕ)≠0)).mp hx)

theorem sum_layer_interp {ι : Type} (S : Finset ι) (w : ι → ℕ) (M : ℕ) {N D : ℕ}
    (hN : ∑ t∈S,w t ≤ N) (hD : ∑ t∈S,(w t)^2 ≤ D) :
    (∑ j∈Finset.range M,root3 ((S.filter (fun t => j<w t)).card:ℝ)^2) ≤
      (root3 (N:ℝ)*root3 (D:ℝ)) * (∑ j∈Finset.range M,((j:ℝ)+1)⁻¹) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := layer_interp S w (j:=i+1) (by omega) hN hD
  rw [show (i:ℝ)+1=((i+1:ℕ):ℝ) by simp]
  rw [← div_eq_mul_inv]
  exact h

theorem cube_sum_hol {ι : Type} (T : Finset ι) (D : ι→ℝ) (hD : ∀ i∈T,0≤D i) :
    (∑ i∈T,root3 (D i))^3 ≤ (T.card:ℝ)^2*(∑ i∈T,D i) := by
  have hn (i : ι) (hi : i∈T) : 0≤root3 (D i) := root3_nonneg (hD i hi)
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg T (f:=fun i => root3 (D i))
    (p:=3) (by norm_num) hn
  have he : (∑ i∈T,(root3 (D i))^3) = ∑ i∈T,D i := by
    exact Finset.sum_congr rfl (fun i hi => root3_cube (hD i hi))
  
  simp only [show (3:ℝ)-1=2 by norm_num,Real.rpow_ofNat] at h
  rw [he] at h
  exact h

theorem remove_diagonal (M d₁ d₂ t₁ t₂ : ℕ)
    (hb₁ : d₁≤M^3) (hb₂ : d₂≤M^3) (ht₁ : d₁+t₁≤M^4) (ht₂ : d₂+t₂≤M^4) :
    (d₁+t₁)*(d₂+t₂) ≤ t₁*t₂+2*M^7 := by
  have hx := Nat.mul_le_mul hb₁ ht₂
  have hy : t₁*d₂ ≤ M^4*M^3 := Nat.mul_le_mul (by omega) hb₂
  nlinarith only [hx,hy]

end ProjectiveLayer
