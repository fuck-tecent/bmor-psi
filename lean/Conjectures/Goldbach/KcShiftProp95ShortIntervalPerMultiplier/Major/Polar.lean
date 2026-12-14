import Mathlib
noncomputable section
open Finset
namespace KcShift95.Polar
set_option maxHeartbeats 1000000 in
/-- Four normalized polarization directions. No self-adjointness is assumed. -/
def unit4 (j : Fin 4) : ℂ := Complex.I ^ j.val
set_option maxHeartbeats 1000000 in
def mix {ι : Type*} (j : Fin 4) (u v : ι → ℂ) : ι → ℂ :=
  fun i => (u i + unit4 j * v i)/2
set_option maxHeartbeats 1000000 in
lemma unit4_norm (j : Fin 4) : ‖unit4 j‖ = 1 := by simp [unit4]
set_option maxHeartbeats 1000000 in
lemma mix_bound {ι : Type*} (j : Fin 4) (u v : ι → ℂ) (K : ℝ)
    (hu : ∀ i, ‖u i‖ ≤ K) (hv : ∀ i, ‖v i‖ ≤ K) : ∀ i, ‖mix j u v i‖ ≤ K := by
  intro i
  have hvj : ‖unit4 j * v i‖ ≤ K := by simpa [norm_mul, unit4_norm] using hv i
  rw [mix, norm_div]
  norm_num
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((norm_add_le _ _).trans (by linarith [hu i,hvj]))
set_option maxHeartbeats 1000000 in
lemma scalar (a b c d : ℂ) :
    (∑ j : Fin 4, unit4 j * ((a+unit4 j*b)/2) * star ((c+unit4 j*d)/2)) = a*star d := by
  simp [Fin.sum_univ_succ, unit4, star_div₀, star_add, star_mul', Complex.star_def,
    Complex.conj_I, pow_succ]
  ring_nf
  simp [Complex.I_sq]
  ring
set_option maxHeartbeats 1000000 in
lemma norm_sum4 (f : Fin 4 → ℂ) (K : ℝ) (hf : ∀ j, ‖f j‖ ≤ K) :
    ‖∑ j : Fin 4, unit4 j*f j‖ ≤ 4*K := by
  calc _ ≤ ∑ j : Fin 4, ‖unit4 j*f j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 4, K := sum_le_sum fun j _ => by simpa [norm_mul,unit4_norm] using hf j
    _ = 4*K := by simp
set_option maxHeartbeats 1000000 in
/-- A finite tensor contraction with three independent sesquilinear blocks. -/
def tri {Ω ι κ ν : Type*} (S : Finset Ω) (K : Ω → ℂ)
    (i : Ω → ι × ι) (j : Ω → κ × κ) (k : Ω → ν × ν)
    (u u' : ι → ℂ) (v v' : κ → ℂ) (w w' : ν → ℂ) : ℂ :=
  ∑ a ∈ S, K a * (u (i a).1 * star (u' (i a).2)) *
    (v (j a).1 * star (v' (j a).2)) * (w (k a).1 * star (w' (k a).2))
set_option maxHeartbeats 1000000 in
lemma polar1 {Ω ι κ ν : Type*} (S : Finset Ω) (K : Ω → ℂ)
    (i : Ω → ι × ι) (j : Ω → κ × κ) (k : Ω → ν × ν)
    (u u' : ι → ℂ) (v v' : κ → ℂ) (w w' : ν → ℂ) :
    tri S K i j k u u' v v' w w' =
    ∑ a : Fin 4, unit4 a * tri S K i j k (mix a u u') (mix a u u') v v' w w' := by
  unfold tri
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  have hs := scalar (u (i z).1) (u' (i z).1) (u (i z).2) (u' (i z).2)
  rw [← hs]
  simp only [Finset.sum_mul, Finset.mul_sum, mix]
  apply Finset.sum_congr rfl
  intro a ha
  ring
set_option maxHeartbeats 1000000 in
lemma polar2 {Ω ι κ ν : Type*} (S : Finset Ω) (K : Ω → ℂ)
    (i : Ω → ι × ι) (j : Ω → κ × κ) (k : Ω → ν × ν)
    (u u' : ι → ℂ) (v v' : κ → ℂ) (w w' : ν → ℂ) :
    tri S K i j k u u' v v' w w' =
    ∑ a : Fin 4, unit4 a * tri S K i j k u u' (mix a v v') (mix a v v') w w' := by
  unfold tri
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  have hs := scalar (v (j z).1) (v' (j z).1) (v (j z).2) (v' (j z).2)
  rw [← hs]
  simp only [Finset.sum_mul, Finset.mul_sum, mix]
  apply Finset.sum_congr rfl
  intro a ha
  ring
set_option maxHeartbeats 1000000 in
lemma polar3 {Ω ι κ ν : Type*} (S : Finset Ω) (K : Ω → ℂ)
    (i : Ω → ι × ι) (j : Ω → κ × κ) (k : Ω → ν × ν)
    (u u' : ι → ℂ) (v v' : κ → ℂ) (w w' : ν → ℂ) :
    tri S K i j k u u' v v' w w' =
    ∑ a : Fin 4, unit4 a * tri S K i j k u u' v v' (mix a w w') (mix a w w') := by
  unfold tri
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  have hs := scalar (w (k z).1) (w' (k z).1) (w (k z).2) (w' (k z).2)
  rw [← hs]
  simp only [Finset.sum_mul, Finset.mul_sum, mix]
  apply Finset.sum_congr rfl
  intro a ha
  ring
set_option maxHeartbeats 1000000 in
lemma tri_bound {Ω ι κ ν : Type*} (S : Finset Ω) (K : Ω → ℂ)
    (i : Ω → ι × ι) (j : Ω → κ × κ) (k : Ω → ν × ν)
    (u u' : ι → ℂ) (v v' : κ → ℂ) (w w' : ν → ℂ) (B : ℝ)
    (hb : ∀ a b c : Fin 4,
      ‖tri S K i j k (mix a u u') (mix a u u') (mix b v v') (mix b v v')
        (mix c w w') (mix c w w')‖ ≤ B) :
    ‖tri S K i j k u u' v v' w w'‖ ≤ 64*B := by
  rw [polar1]
  calc _ ≤ 4*(4*(4*B)) := norm_sum4 _ _ (fun a => by
      rw [polar2]
      exact norm_sum4 _ _ (fun b => by
        rw [polar3]
        exact norm_sum4 _ _ (hb a b)))
    _ = 64*B := by ring
end KcShift95.Polar
