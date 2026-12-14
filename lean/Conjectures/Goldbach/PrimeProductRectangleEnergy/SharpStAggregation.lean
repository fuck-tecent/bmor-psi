import Mathlib
open Finset

namespace RectangleSharp

noncomputable def root3 (x : ℝ) : ℝ := x ^ ((1:ℝ)/3)

theorem root3_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ root3 x :=
  Real.rpow_nonneg hx _

theorem root3_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    root3 x ≤ root3 y := Real.rpow_le_rpow hx hxy (by norm_num)

theorem root3_cube {x : ℝ} (hx : 0 ≤ x) : root3 x ^ 3 = x := by
  unfold root3
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem root3_sq {x : ℝ} (hx : 0 ≤ x) :
    root3 x ^ 2 = x ^ ((2:ℝ)/3) := by
  unfold root3
  rw [← Real.rpow_mul_natCast hx]
  congr 1
  norm_num

theorem root3_pos {x : ℝ} (hx : 0 < x) : 0 < root3 x := Real.rpow_pos_of_pos hx _

theorem reciprocalCube_step (i : ℕ) :
    (root3 ((i:ℝ)+1)^2)⁻¹ ≤ 3*(root3 ((i:ℝ)+1)-root3 (i:ℝ)) := by
  let u := root3 ((i:ℝ)+1)
  let v := root3 (i:ℝ)
  have hv : 0 ≤ v := root3_nonneg (by positivity)
  have hvu : v ≤ u := root3_mono (by positivity) (by linarith)
  have hu : 0 < u := root3_pos (by positivity)
  have hcu : u^3=(i:ℝ)+1 := root3_cube (by positivity)
  have hcv : v^3=i := root3_cube (by positivity)
  have h₁ : u*v ≤ u*u := mul_le_mul_of_nonneg_left hvu hu.le
  have h₂ : v^2 ≤ u^2 := pow_le_pow_left₀ hv hvu _
  have hbound : u^2+u*v+v^2 ≤ 3*u^2 := by linarith only [h₁,h₂]
  have hz := mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hvu)
  change (u^2)⁻¹ ≤ 3*(u-v)
  rw [← one_div]
  apply (div_le_iff₀ (pow_pos hu _)).mpr
  nlinarith only [hz,hcu,hcv]

theorem reciprocalCube_sum (M : ℕ) :
    (∑ i ∈ Finset.range M, (root3 ((i:ℝ)+1)^2)⁻¹) ≤ 3*root3 (M:ℝ) := by
  induction M with
  | zero => simp [root3,Real.zero_rpow]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have h := add_le_add ih (reciprocalCube_step M)
    simp only [Nat.cast_succ]
    linarith only [h]

theorem layerCake {ι : Type} (F : Finset ι) (M : ℕ) (W : ι→ℕ) (N : ι→ℝ)
    (h : ∀ x∈F, W x ≤ M) :
    (∑ x ∈ F,(W x:ℝ)*N x) =
      ∑ i ∈ Finset.range M, ∑ x ∈ F.filter (fun x => i < W x), N x := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [←Finset.sum_filter]
  have hf : (Finset.range M).filter (fun i => i < W x) = Finset.range (W x) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun hi => ⟨hi.trans_le (h x hx),hi⟩⟩
  rw [hf]
  simp

theorem layerCardBound {ι : Type} (F : Finset ι) (i : ℕ) (W : ι→ℕ) :
    (F.filter (fun x => i < W x)).card*(i+1) ≤ ∑ x ∈ F, W x := by
  calc
    _ = (∑ x ∈ F.filter (fun x => i < W x), (i+1)) := by simp
    _ ≤ ∑ x ∈ F.filter (fun x => i < W x), W x := by
      apply Finset.sum_le_sum
      intro x hx
      exact Nat.succ_le_of_lt (Finset.mem_filter.mp hx).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

theorem layerRescale {M t L : ℕ} (ht : 1 ≤ t) (htM : t ≤ M)
    (hLt : L*t ≤ M^2) :
    3*((M:ℝ)^3*(L:ℝ))^((2:ℝ)/3)+(M:ℝ)^2+(M:ℝ)*L ≤
      5*(M:ℝ)^2*root3 (M:ℝ)^4*(root3 (t:ℝ)^2)⁻¹ := by
  let m : ℝ := M
  let b : ℝ := (L:ℝ)
  let v : ℝ := root3 (t:ℝ)
  let u : ℝ := root3 m
  let z : ℝ := root3 b
  have htR : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hmR : (1:ℝ) ≤ M := by exact_mod_cast ht.trans htM
  have hv1 : 1 ≤ v := by simpa [root3,v] using root3_mono (by norm_num : 0 ≤ (1:ℝ)) htR
  have hu1 : 1 ≤ u := by simpa [root3,u,m] using root3_mono (by norm_num : 0 ≤ (1:ℝ)) hmR
  have htMR : (t:ℝ) ≤ (M:ℝ) := by exact_mod_cast htM
  have hvu : v ≤ u := root3_mono (by positivity) htMR
  have hLtR : b*(t:ℝ) ≤ m^2 := by
    change (L:ℝ)*(t:ℝ) ≤ (M:ℝ)^2
    exact_mod_cast hLt
  have hva : v^3 = t := root3_cube (by positivity)
  have hua : u^3 = m := root3_cube (by positivity)
  have hza : z^3 = b := root3_cube (by positivity)
  have hnom : z*v ≤ u^2 := by
    have h : (z*v)^3 ≤ (u^2)^3 := by
      rw [mul_pow,hza,hva,pow_right_comm,hua]
      exact hLtR
    exact (pow_le_pow_iff_left₀
      (mul_nonneg (root3_nonneg (by positivity)) (root3_nonneg (by positivity))) (sq_nonneg _)
      (by norm_num : (3:ℕ)≠0)).mp h
  have hroot : root3 (m^3*b)=m*z := by
    have hsq : (root3 (m^3*b))^3=(m*z)^3 := by
      rw [root3_cube (by positivity),mul_pow,hza]
    exact (pow_left_inj₀ (root3_nonneg (by positivity))
      (mul_nonneg (by positivity) (root3_nonneg (by positivity)))
      (by norm_num : (3:ℕ)≠0)).mp hsq
  have h₁ : ((m^3*b)^((2:ℝ)/3))*v^2 ≤ m^2*u^4 := by
    rw [← root3_sq (show 0 ≤ m^3*b by positivity), hroot]
    have hh := pow_le_pow_left₀
      (mul_nonneg (root3_nonneg (by positivity)) (root3_nonneg (by positivity))) hnom 2
    change (z*v)^2 ≤ (u^2)^2 at hh
    rw [mul_pow] at hh
    have hi := mul_le_mul_of_nonneg_left hh (sq_nonneg m)
    nlinarith only [hi]
  have h₂ : m^2*v^2 ≤ m^2*u^4 := by
    have hvs : v^2 ≤ u^2 := pow_le_pow_left₀ (by linarith) hvu _
    have hu2 : u^2 ≤ u^4 := by
      have h4 := le_mul_of_one_le_right (sq_nonneg u) (one_le_pow₀ hu1 (n:=2))
      simpa only [←pow_add] using h4
    exact mul_le_mul_of_nonneg_left (hvs.trans hu2) (sq_nonneg _)
  have h₃ : (m*b)*v^2 ≤ m^2*u^4 := by
    have hvpow : v^2 ≤ v^2*v := le_mul_of_one_le_right (sq_nonneg _) hv1
    have hmul := mul_le_mul_of_nonneg_left hvpow (show 0 ≤ b by positivity)
    have hj : b*v^3 ≤ m^2 := by rw [hva]; exact hLtR
    have hz := mul_le_mul_of_nonneg_left hj (show 0 ≤ m by positivity)
    have hbase : m ≤ u^4 := by
      rw [←hua,pow_succ]
      exact le_mul_of_one_le_right (by positivity [root3_nonneg (show 0 ≤ m by positivity)]) hu1
    have hfinal := mul_le_mul_of_nonneg_left hbase (sq_nonneg m)
    nlinarith only [hmul,hz,hfinal,
      mul_le_mul_of_nonneg_left hmul (show 0 ≤ m by positivity)]
  change 3*((m^3*b)^((2:ℝ)/3))+m^2+m*b ≤ 5*m^2*u^4*(v^2)⁻¹
  exact (le_mul_inv_iff₀ (pow_pos (by linarith : 0 < v) _)).mpr
    (by nlinarith only [h₁,h₂,h₃])

theorem weightedSharpLayers {ι : Type} (F : Finset ι) (W : ι→ℕ) (N : ι→ℝ)
    {M : ℕ} (hm : 1 ≤ M) (hW : ∀ x∈F, W x ≤ M) (hs : ∑ x∈F,W x ≤ M^2)
    (hinc : ∀ S⊆F, ∑ x∈S,N x ≤ 3*((M:ℝ)^3*(S.card:ℝ))^((2:ℝ)/3)
      +(M:ℝ)^2+(M:ℝ)*S.card) :
    (∑ x∈F,(W x:ℝ)*N x) ≤ 15*(M:ℝ)^2*root3 (M:ℝ)^5 := by
  rw [layerCake F M W N hW]
  have h₁ : (∑ i ∈ Finset.range M, ∑ x ∈ F.filter (fun x => i<W x), N x) ≤
      ∑ i ∈ Finset.range M, (5*(M:ℝ)^2*root3 (M:ℝ)^4)*(root3 ((i:ℝ)+1)^2)⁻¹ := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have hiM : i<M := Finset.mem_range.mp hi
    have hcard := (layerCardBound F i W).trans hs
    have hresc := layerRescale (by omega : 1 ≤ i+1) (by omega : i+1 ≤ M) hcard
    have hsub := hinc (F.filter (fun x => i<W x)) (Finset.filter_subset _ _)
    push_cast at hresc
    exact hsub.trans hresc
  rw [←Finset.mul_sum] at h₁
  have hcoef : 0 ≤ 5*(M:ℝ)^2*root3 (M:ℝ)^4 := by positivity
  have hu := mul_le_mul_of_nonneg_left (reciprocalCube_sum M) hcoef
  exact h₁.trans (hu.trans_eq (by ring))

theorem root3M_le_eps {K M : ℕ} {ε : ℝ} (hK : 1 ≤ K) (hscale : M^25 ≤ K^3)
    (hε : (1:ℝ)/25 ≤ ε) :
    root3 (M:ℝ) ≤ (K:ℝ)^ε := by
  have hs : (M:ℝ)^25 ≤ (K:ℝ)^3 := by exact_mod_cast hscale
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  calc
    root3 (M:ℝ) = ((M:ℝ)^25)^((1:ℝ)/75) := by
      rw [←Real.rpow_natCast_mul (by positivity : 0 ≤ (M:ℝ))]
      unfold root3
      norm_num
    _ ≤ ((K:ℝ)^3)^((1:ℝ)/75) := Real.rpow_le_rpow (by positivity) hs (by norm_num)
    _ = (K:ℝ)^((1:ℝ)/25) := by
      rw [←Real.rpow_natCast_mul (by positivity : 0 ≤ (K:ℝ))]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hk hε

theorem scaledSquared_from_17thirds {K M : ℕ} {ε E : ℝ}
    (hK : 1 ≤ K) (hscale : M^25 ≤ K^3) (hε : (1:ℝ)/25 ≤ ε)
    (hEnonneg : 0 ≤ E) (hE : E ≤ 17*(M:ℝ)^5*root3 (M:ℝ)^2) :
    E^2 ≤ 289*(K:ℝ)^ε*(M:ℝ)^11 := by
  have hs : (root3 (M:ℝ))^4=(M:ℝ)*root3 (M:ℝ) := by
    rw [pow_succ,root3_cube (by positivity)]
  calc
    _ ≤ (17*(M:ℝ)^5*root3 (M:ℝ)^2)^2 := pow_le_pow_left₀ hEnonneg hE _
    _ = 289*root3 (M:ℝ)*(M:ℝ)^11 := by
      rw [show (17*(M:ℝ)^5*root3 (M:ℝ)^2)^2 =
        289*(M:ℝ)^10*(root3 (M:ℝ))^4 by ring,hs]
      ring
    _ ≤ _ := by
      gcongr
      exact root3M_le_eps hK hscale hε

theorem aggregateSharpEnergy {ι : Type} (S : Finset ι) (R : ι→ℝ)
    {M : ℕ} {E : ℝ} (hm : 1 ≤ M) (hS : S.card ≤ M)
    (hper : ∀ s∈S, R s ≤ 15*(M:ℝ)^2*root3 (M:ℝ)^5)
    (hE : E ≤ 2*(M:ℝ)^5+(M:ℝ)*(∑ s∈S,R s)) :
    E ≤ 17*(M:ℝ)^5*root3 (M:ℝ)^2 := by
  let m : ℝ := M
  let V : ℝ := 15*m^2*root3 m^5
  have hV : 0 ≤ V := by
    unfold V root3 m
    positivity
  have hcard : (S.card:ℝ) ≤ m := by
    change (S.card:ℝ) ≤ (M:ℝ)
    exact_mod_cast hS
  have hsum : (∑ s∈S,R s) ≤ m*V := calc
    _ ≤ ∑ s∈S,V := Finset.sum_le_sum hper
    _ = (S.card:ℝ)*V := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hV
  have hm0 : 0 ≤ m := by positivity
  have hm1 : 1 ≤ m := by
    change (1:ℝ) ≤ (M:ℝ)
    exact_mod_cast hm
  have hR1 : 1 ≤ root3 m := by simpa [root3] using root3_mono (by norm_num : 0 ≤ (1:ℝ)) hm1
  have hr2 : 1 ≤ root3 m^2 := one_le_pow₀ hR1
  have hRe : root3 m^5=m*root3 m^2 := by
    rw [show (5:ℕ)=3+2 by norm_num,pow_add,root3_cube hm0]
  have hA := mul_le_mul_of_nonneg_left hsum hm0
  have hB := mul_le_mul_of_nonneg_left hr2 (show 0 ≤ 2*m^5 by positivity)
  change E ≤ 17*m^5*root3 m^2
  change E ≤ 2*m^5+m*(∑ s∈S,R s) at hE
  unfold V at hA
  rw [hRe] at hA
  linarith only [hA,hB,hE]

end RectangleSharp
