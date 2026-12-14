import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.Coprime.Lemmas
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle006
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle009
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle023

section
namespace SmoothPred.C4Cyclic
open Finset
open scoped BigOperators

variable {J : ℕ} [NeZero J]


noncomputable def sample (B : ℝ) (ψ : ℝ → ℝ) (k : ZMod J) : ℂ :=
  (ψ ((k.valMinAbs : ℝ) / B) : ℂ)

private theorem second_diff_bound {ψ ψ' ψ'' : ℝ → ℝ}
    (hψ₁ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ₂ : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    {M : ℝ} (hM : ∀ x, ‖ψ'' x‖ ≤ M) (x s : ℝ) :
    ‖(ψ (x+s+s) - ψ (x+s)) - (ψ (x+s) - ψ x)‖ ≤ M*‖s‖^2 := by
  have hLip (u v : ℝ) : ‖ψ' v - ψ' u‖ ≤ M * ‖v-u‖ := by
    apply Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.univ) (fun y _ => (hψ₂ y).differentiableAt) _ (convex_univ : Convex ℝ Set.univ)
      (Set.mem_univ u) (Set.mem_univ v)
    intro y _
    rw [(hψ₂ y).deriv]
    exact hM y
  let g (y : ℝ) := ψ (y+s)-ψ y
  have hg (y : ℝ) : HasDerivAt g (ψ' (y+s)-ψ' y) y := by
    have h := (hψ₁ (y+s)).comp y ((hasDerivAt_id y).add_const s)
    convert h.sub (hψ₁ y) using 1 <;> simp [Function.comp_def, g]
    rfl
  have hdiff : ‖g (x+s)-g x‖ ≤ (M*‖s‖)*‖(x+s)-x‖ := by
    apply Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.univ) (fun y _ => (hg y).differentiableAt) _ (convex_univ : Convex ℝ Set.univ)
      (Set.mem_univ x) (Set.mem_univ (x+s))
    intro y _
    rw [(hg y).deriv]
    simpa only [add_sub_cancel_left] using hLip y (y+s)
  simpa only [g,add_sub_cancel_left,pow_two,mul_assoc] using hdiff



theorem sample_small_shift {B R : ℝ} (hB : 0 < B) (hJ2 : 2 ≤ J)
    (hJ : 2*B*R+4 ≤ (J:ℝ)) {ψ : ℝ → ℝ} (hz : ∀ x, R ≤ |x| → ψ x = 0)
    (n : ZMod J) {j : ℕ} (hj : j ≤ 2) :
    sample B ψ (n+(j : ZMod J)) = (ψ (((n.valMinAbs : ℝ)+(j : ℝ))/B) : ℂ) := by
  let r : ℤ := n.valMinAbs
  let z : ℤ := r+j
  have hr : -(J:ℤ) < 2*r ∧ 2*r ≤ (J:ℤ) := by
    simpa [r,mul_comm,Set.mem_Ioc] using n.valMinAbs_mem_Ioc
  have hzcast : ((z : ℤ) : ℝ) = (r : ℝ)+(j : ℝ) := by simp [z]
  have hzmod : (n+(j : ZMod J)) = (z : ZMod J) := by simp [z,r]
  by_cases hb : 2*z ≤ (J:ℤ)
  · have hval : (n+(j : ZMod J)).valMinAbs = z :=
      (ZMod.valMinAbs_spec _ _).2 ⟨hzmod, ⟨by omega, by linarith⟩⟩
    rw [sample,hval,hzcast]
  · have hval : (n+(j : ZMod J)).valMinAbs = z - (J:ℤ) := by
      refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, ⟨by omega, by omega⟩⟩
      rw [hzmod,Int.cast_sub,Int.cast_natCast,ZMod.natCast_self,sub_zero]
    have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast hj
    have hr' : (2:ℝ)*(r : ℝ) ≤ J := by exact_mod_cast hr.2
    have hb' : (J:ℝ) < 2*(z:ℝ) := by exact_mod_cast (lt_of_not_ge hb)
    have houtr : R ≤ (z:ℝ)/B := by
      rw [le_div_iff₀ hB]
      linarith only [hJ,hb']
    rw [← hzcast, hz _ (houtr.trans (le_abs_self _)), sample, hval]
    have houtl : R ≤ -((z - (J:ℤ):ℤ):ℝ)/B := by
      rw [le_div_iff₀ hB, Int.cast_sub, Int.cast_natCast, hzcast]
      linarith only [hJ,hr',hj']
    rw [hz _ (by rw [neg_div] at houtl; exact houtl.trans (neg_le_abs _))]

theorem sample_second_diff {B R : ℝ} (hB : 0 < B) (hJ2 : 2 ≤ J)
    (hJ : 2*B*R+4 ≤ (J:ℝ)) {ψ ψ' ψ'' : ℝ → ℝ}
    (hz : ∀ x, R ≤ |x| → ψ x = 0) (hψ₁ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ₂ : ∀ x, HasDerivAt ψ' (ψ'' x) x) {M : ℝ} (hM : ∀ x, ‖ψ'' x‖ ≤ M)
    (n : ZMod J) :
    ‖diff (diff (sample B ψ)) n‖ ≤ M/B^2 := by
  have ha := sample_small_shift hB hJ2 hJ hz n (j := 1) (by decide)
  have hb := sample_small_shift hB hJ2 hJ hz n (j := 2) (by decide)
  norm_num at ha hb
  simp only [diff,add_assoc,one_add_one_eq_two,ha,hb]
  unfold sample
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real]
  have h1 : ((n.valMinAbs : ℝ)+1)/B = (n.valMinAbs : ℝ)/B+1/B := by rw [add_div]
  have h2 : ((n.valMinAbs : ℝ)+2)/B = (n.valMinAbs : ℝ)/B+1/B+1/B := by ring
  rw [h1,h2]
  simpa only [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/B), div_pow, one_pow,
    ← mul_div_assoc, mul_one] using
    second_diff_bound hψ₁ hψ₂ hM ((n.valMinAbs : ℝ)/B) (1/B)



theorem sample_fourier_bounds {B R M A : ℝ} (hB : 0 < B) (hJ2 : 2 ≤ J)
    (hJ : 2*B*R+4 ≤ (J:ℝ)) {ψ ψ' ψ'' : ℝ → ℝ}
    (hz : ∀ x, R ≤ |x| → ψ x = 0) (hψ₁ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ₂ : ∀ x, HasDerivAt ψ' (ψ'' x) x) (hM : ∀ x, ‖ψ'' x‖ ≤ M)
    (hA : ∀ x, ‖ψ x‖ ≤ A) :
    (∑ k : ZMod J, ‖normalized (sample B ψ) k‖) ≤
      3*A + (M/B^2)*(J:ℝ)^2/8 ∧
    ∀ K : ℕ, 0 < K →
      (∑ k ∈ univ.filter (fun k : ZMod J => K < k.valMinAbs.natAbs),
        ‖normalized (sample B ψ) k‖) ≤ (M/B^2)*(J:ℝ)^2/(8*(K:ℝ)) := by
  have hM0 := (norm_nonneg _).trans (hM 0)
  have hA0 := (norm_nonneg _).trans (hA 0)
  have hD := sample_second_diff hB hJ2 hJ hz hψ₁ hψ₂ hM
  exact ⟨normalized_sum_bound (by positivity) hA0 hD (by
    intro n
    rw [sample,Complex.norm_real]
    exact hA _),
    fun K hK => normalized_tail_bound (by positivity) hD hK⟩


end SmoothPred.C4Cyclic

end


section
namespace SmoothPred.C4Cyclic
open Finset
open scoped BigOperators

variable {J : ℕ} [NeZero J]

private theorem char_ortho (x y : ZMod J) :
    (∑ k : ZMod J, ZMod.stdAddChar (-(k*x)) * ZMod.stdAddChar (k*y)) =
      if x = y then (J:ℂ) else 0 := by
  simp_rw [← AddChar.map_add_eq_mul, ← sub_eq_neg_add, ← mul_sub]
  by_cases h : x = y
  · simp [h,ZMod.card,nsmul_eq_mul]
  · rw [ite_eq_right h]
    simp_rw [mul_comm _ (y-x)]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar J (sub_ne_zero.mpr (Ne.symm h)))

theorem normalized_inversion (w : ZMod J → ℂ) (x : ZMod J) :
    (∑ k : ZMod J, normalized w k * ZMod.stdAddChar (k*x)) = w x := by
  simp_rw [normalized, div_mul_eq_mul_div]
  rw [← sum_div]
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum, char_ortho, mul_ite, mul_zero]
  have hJ : (J:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne J
  simp [hJ]


theorem sampled_inversion (B : ℝ) (ψ : ℝ → ℝ) (z : ℤ)
    (hz : -(J:ℤ) < z*2 ∧ z*2 ≤ J) :
    (ψ ((z:ℝ)/B) : ℂ) =
      ∑ k : ZMod J, normalized (sample B ψ) k * ZMod.stdAddChar (k*(z:ZMod J)) := by
  rw [normalized_inversion, sample, (ZMod.valMinAbs_spec _ _).2 ⟨rfl,hz⟩]



theorem sample_smoothing_uniform {B R M A C D : ℝ} (hB : 0 < B) (hJ2 : 2 ≤ J)
    (hJ : 2*B*R+4 ≤ (J:ℝ)) (hC : (J:ℝ) ≤ C*B) (hD : 0 < D)
    (hT : 2 ≤ (J:ℝ)*D/(2*B)) {ψ ψ' ψ'' : ℝ → ℝ}
    (hz : ∀ x, R ≤ |x| → ψ x = 0) (hψ₁ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ₂ : ∀ x, HasDerivAt ψ' (ψ'' x) x) (hM : ∀ x, ‖ψ'' x‖ ≤ M)
    (hA : ∀ x, ‖ψ x‖ ≤ A) :
    (∑ k : ZMod J, ‖normalized (sample B ψ) k‖) ≤ 3*A + M*C^2/8 ∧
    (∑ k ∈ univ.filter (fun k : ZMod J => (J:ℝ)*D/(2*B) < (k.valMinAbs.natAbs : ℝ)),
      ‖normalized (sample B ψ) k‖) ≤ M*C/(2*D) := by
  obtain ⟨hfull,htail⟩ := sample_fourier_bounds hB hJ2 hJ hz hψ₁ hψ₂ hM hA
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hJpos : 0 < (J:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne J))
  have hJB : (J:ℝ)/B ≤ C := (div_le_iff₀ hB).2 hC
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ (J:ℝ)/B).trans hJB
  constructor
  · refine hfull.trans (add_le_add le_rfl ?_)
    calc
      _ = M*((J:ℝ)/B)^2/8 := by field_simp [hB.ne']
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hJB 2) hM0) (by norm_num)
  · let T := (J:ℝ)*D/(2*B)
    let K := ⌊T⌋₊
    have hK' : T < (K:ℝ)+1 := Nat.lt_floor_add_one T
    have hK0 : (0:ℝ) < K := by linarith
    have hK : 0 < K := by exact_mod_cast hK0
    have hK2 : T ≤ 2*(K:ℝ) := by linarith
    have heq : (univ.filter (fun k : ZMod J => T < (k.valMinAbs.natAbs : ℝ))) =
        univ.filter (fun k : ZMod J => K < k.valMinAbs.natAbs) := by
      ext k
      simp only [mem_filter,mem_univ,true_and]
      exact (Nat.floor_lt (by positivity : 0 ≤ T)).symm
    change (∑ k ∈ univ.filter (fun k : ZMod J => T < (k.valMinAbs.natAbs : ℝ)), _) ≤ _
    rw [heq]
    refine (htail K hK).trans ?_
    have hDK : (J:ℝ)*D ≤ 4*B*(K:ℝ) := by
      have H := (div_le_iff₀ (by positivity : (0:ℝ) < 2*B)).1 hK2
      nlinarith only [H]
    have he : (J:ℝ)/(8*B*(K:ℝ)) ≤ 1/(2*D) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [hDK]
    calc
      _ = (M*((J:ℝ)/B))*((J:ℝ)/(8*B*(K:ℝ))) := by field_simp [hB.ne',hK0.ne']
      _ ≤ (M*C)*(1/(2*D)) := mul_le_mul (mul_le_mul_of_nonneg_left hJB hM0) he
        (by positivity) (by positivity)
      _ = _ := by ring



end SmoothPred.C4Cyclic

end


section
namespace SmoothPred.C4Cyclic
open Finset AddCircle L5Kernel
open scoped BigOperators Real

def iboxEmb (a : ℤ) : ℕ ↪ ℤ :=
  ⟨fun j : ℕ => a+(j : ℤ), by intro x y h; exact_mod_cast add_left_cancel h⟩

@[simp] theorem iboxEmb_apply (a : ℤ) (j : ℕ) : iboxEmb a j = a+(j:ℤ) := rfl

def ibox (a : ℤ) (N : ℕ) : Finset ℤ := (range N).map (iboxEmb a)

theorem card_ibox (a : ℤ) (N : ℕ) : (ibox a N).card = N := by simp [ibox]

theorem mem_ibox {a x : ℤ} {N : ℕ} : x ∈ ibox a N ↔ a ≤ x ∧ x < a+(N:ℤ) := by
  rw [ibox, mem_map]
  simp only [mem_range, iboxEmb_apply]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · intro hx
    exact ⟨(x-a).toNat, by omega, by omega⟩

noncomputable def centeredFrac (x : ℝ) : ℝ := x - (round x : ℤ)

theorem centeredFrac_bound (x : ℝ) : |centeredFrac x| ≤ 1/2 :=
  abs_sub_round x

private theorem fourier_eval_norm (k : ℤ) (α : Torus) : ‖fourier k α‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

theorem circle_chord (α : ℝ) (k : ℤ) :
    4*|centeredFrac ((k:ℝ)*α)| ≤ ‖fourier k (α : Torus)-1‖ := by
  let r := centeredFrac ((k:ℝ)*α)
  have hr : |r| ≤ 1/2 := centeredFrac_bound _
  have hp : 0 < (π : ℝ) := Real.pi_pos
  have hround : (((round ((k:ℝ)*α) : ℤ) : ℝ) : Torus) = 0 := by
    exact (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).2 ⟨round ((k:ℝ)*α), by simp [zsmul_eq_mul]⟩
  have hs : fourier k (α : Torus) = Complex.exp (Complex.I * ((2*π*r : ℝ):ℂ)) := by
    have ht : fourier k (α : Torus) = fourier 1 (((k:ℝ)*α : ℝ):Torus) := by
      rw [fourier_coe_apply, fourier_coe_apply]
      simp only [Int.cast_one,mul_one,Complex.ofReal_mul,Complex.ofReal_intCast]
      congr 1
      ring
    rw [ht]
    have he : (((k:ℝ)*α : ℝ) : Torus) = (r : Torus) := by
      symm
      change ((centeredFrac ((k:ℝ)*α):ℝ):Torus) = _
      rw [centeredFrac, AddCircle.coe_sub, hround, sub_zero]
    rw [he, fourier_coe_apply]
    push_cast
    congr 1
    ring
  rw [hs, Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have he : (2*π*r)/2 = π*r := by ring
  rw [he]
  have hπr : |π*r| ≤ π/2 := by
    rw [abs_mul,abs_of_pos hp]
    linarith only [mul_le_mul_of_nonneg_left hr hp.le]
  have hh := mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hπr) (by norm_num : (0:ℝ) ≤ 2)
  rw [abs_mul,abs_of_pos hp] at hh
  exact le_trans (le_of_eq (by field_simp [hp.ne']; norm_num [r])) hh

theorem geom_ibox_trivial (a : ℤ) (N : ℕ) (α : Torus) (k : ℤ) :
    ‖geom (ibox a N) α k‖ ≤ N := by
  unfold geom
  exact (norm_sum_le _ _).trans_eq (by simp [card_ibox])

private theorem fourier_nat_mul_pow (k : ℤ) (α : Torus) (j : ℕ) :
    fourier (k*(j:ℤ)) α = (fourier k α)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [Nat.cast_succ, mul_add,mul_one,fourier_add,ih,pow_succ]

theorem geom_ibox_times_distance (a : ℤ) (N : ℕ) (α : ℝ) (k : ℤ) :
    ‖geom (ibox a N) (α:Torus) k‖ * (2*|centeredFrac ((k:ℝ)*α)|) ≤ 1 := by
  let z := fourier k (α:Torus)
  have hz : ‖z‖ = 1 := fourier_eval_norm _ _
  have hh : ‖geom (ibox a N) (α:Torus) k‖ = ‖∑ j ∈ range N, z^j‖ := by
    unfold geom ibox
    rw [sum_map]
    simp only [iboxEmb_apply,mul_add,fourier_add,fourier_nat_mul_pow]
    rw [← mul_sum,norm_mul,fourier_eval_norm,one_mul]
  rw [hh]
  have hu : ‖∑ j ∈ range N, z^j‖ * ‖z-1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    exact (norm_sub_le _ _).trans_eq (by norm_num [norm_pow,hz])
  have hch : 4*|centeredFrac ((k:ℝ)*α)| ≤ ‖z-1‖ := circle_chord α k
  have hbound := (mul_le_mul_of_nonneg_left hch (norm_nonneg (∑ j ∈ range N, z^j))).trans hu
  linarith only [hbound]


end SmoothPred.C4Cyclic

end


section
namespace SmoothPred.C4Cyclic
open Finset L5Kernel
open scoped BigOperators



theorem rational_block_separation {α : ℝ} {p i j : ℤ} {d : ℕ}
    (hd : 0 < d) (hp : IsCoprime (d : ℤ) p) (ha : |α-(p:ℝ)/(d:ℝ)| ≤ 1/(d:ℝ)^2)
    (hij : i ≠ j) (hgap : 2 * |i-j| ≤ (d:ℤ)) :
    1/(2*(d:ℝ)) ≤ |centeredFrac ((i:ℝ)*α) - centeredFrac ((j:ℝ)*α)| := by
  let n := i-j
  let c := round ((i:ℝ)*α) - round ((j:ℝ)*α)
  let z := p*n-(d:ℤ)*c
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn : n ≠ 0 := sub_ne_zero.mpr hij
  have hn1 : 0 < n.natAbs := by
    exact Nat.pos_of_ne_zero (fun h => hn (Int.natAbs_eq_zero.mp h))
  have hnd : n.natAbs < d := by
    rw [Int.abs_eq_natAbs] at hgap
    have h' : 2 * n.natAbs ≤ d := by exact_mod_cast hgap
    omega
  have hz : z ≠ 0 := by
    intro hz
    have hmul : p*n=(d:ℤ)*c := sub_eq_zero.mp hz
    have hdiv : (d:ℤ) ∣ p*n := ⟨c,hmul⟩
    have hdvd : (d:ℤ) ∣ n := hp.dvd_of_dvd_mul_left hdiv
    have hdvd' : d ∣ n.natAbs := by simpa using (Int.natAbs_dvd_natAbs.mpr hdvd)
    exact (not_le_of_gt hnd) (Nat.le_of_dvd hn1 hdvd')
  have hz1 : 1 ≤ |(z:ℝ)| := by
    have hz' : 1 ≤ z.natAbs := Nat.pos_of_ne_zero (fun hm => hz (Int.natAbs_eq_zero.mp hm))
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hz'
  have hres : 1/(d:ℝ) ≤ |(p:ℝ)/(d:ℝ)*(n:ℝ)-(c:ℝ)| := by
    have he : (p:ℝ)/(d:ℝ)*(n:ℝ)-(c:ℝ) = (z:ℝ)/(d:ℝ) := by
      dsimp only [z]
      push_cast
      field_simp [hd'.ne']
    rw [he,abs_div,abs_of_pos hd']
    exact div_le_div_of_nonneg_right hz1 hd'.le
  have hn2 : |(n:ℝ)| ≤ (d:ℝ)/2 := by
    have hgap' : (2:ℝ)*|(n:ℝ)| ≤ d := by
      rw [← Int.cast_abs]
      exact_mod_cast hgap
    linarith
  have herr : |(n:ℝ)*((p:ℝ)/(d:ℝ)-α)| ≤ 1/(2*(d:ℝ)) := by
    rw [abs_mul,abs_sub_comm ((p:ℝ)/(d:ℝ)) α]
    refine (mul_le_mul hn2 ha (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp [hd'.ne']
  have hform : (p:ℝ)/(d:ℝ)*(n:ℝ)-(c:ℝ) =
      (centeredFrac ((i:ℝ)*α) - centeredFrac ((j:ℝ)*α)) +
      (n:ℝ)*((p:ℝ)/(d:ℝ)-α) := by
    dsimp [n,c,centeredFrac]
    push_cast
    ring
  rw [hform] at hres
  have hh := (hres.trans (abs_add_le ..)).trans
    (add_le_add le_rfl herr)
  have he : 1 / (d:ℝ) = 2 * (1/(2*(d:ℝ))) := by ring
  linarith only [hh,he]



private theorem centered_bin_card {α : ℝ} {d : ℕ} (hd : 0 < d) {S : Finset ℤ}
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      1/(2*(d:ℝ)) ≤ |centeredFrac ((i:ℝ)*α)-centeredFrac ((j:ℝ)*α)|)
    (v : ℕ) :
    (S.filter (fun k : ℤ => ⌊2*(d:ℝ)*|centeredFrac ((k:ℝ)*α)|⌋₊ = v)).card ≤ 2 := by
  let r (k : ℤ) := centeredFrac ((k:ℝ)*α)
  let t := S.filter (fun k => ⌊2*(d:ℝ)*|r k|⌋₊ = v)
  have hd' : 0 < 2*(d:ℝ) := by positivity
  have hb (k : ℤ) (hk : k ∈ t) :
      (v:ℝ) ≤ 2*(d:ℝ)*|r k| ∧ 2*(d:ℝ)*|r k| < (v:ℝ)+1 := by
    have he := (mem_filter.mp hk).2
    constructor
    · rw [← he]
      exact Nat.floor_le (by positivity)
    · rw [← he]
      exact Nat.lt_floor_add_one _
  have hcard : t.card ≤ (univ : Finset Bool).card := by
    apply card_le_card_of_injOn (fun k => decide (0 ≤ r k)) (fun _ _ => mem_univ _)
    intro i hi j hj he
    by_contra hne
    have hs := hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne
    change 1/(2*(d:ℝ)) ≤ |r i - r j| at hs
    have hi' : (v:ℝ) ≤ (2*(d:ℝ))*|r i| ∧ (2*(d:ℝ))*|r i| < (v:ℝ)+1 := hb i hi
    have hj' : (v:ℝ) ≤ (2*(d:ℝ))*|r j| ∧ (2*(d:ℝ))*|r j| < (v:ℝ)+1 := hb j hj
    have hs' : 1 ≤ (2*(d:ℝ))*|r i-r j| := by
      rw [div_le_iff₀ hd'] at hs
      simpa only [mul_comm] using hs
    have hprod : (2*(d:ℝ))*|r i-r j| = |(2*(d:ℝ))*r i-(2*(d:ℝ))*r j| := by
      rw [← mul_sub,abs_mul,abs_of_pos hd']
    rw [hprod,le_abs] at hs'
    by_cases hi₀ : 0 ≤ r i <;> by_cases hj₀ : 0 ≤ r j
    · rw [abs_of_nonneg hi₀] at hi'
      rw [abs_of_nonneg hj₀] at hj'
      rcases hs' with hs'|hs' <;> linarith only [hi'.1,hi'.2,hj'.1,hj'.2,hs']
    · simp [hi₀,hj₀] at he
    · simp [hi₀,hj₀] at he
    · rw [abs_of_neg (lt_of_not_ge hi₀)] at hi'
      rw [abs_of_neg (lt_of_not_ge hj₀)] at hj'
      rcases hs' with hs'|hs' <;> linarith only [hi'.1,hi'.2,hj'.1,hj'.2,hs']
  simpa [t] using hcard

theorem geom_one_block {α : ℝ} {d : ℕ} {p : ℤ} (hd : 0 < d) (hp : IsCoprime (d:ℤ) p)
    (ha : |α-(p:ℝ)/(d:ℝ)| ≤ 1/(d:ℝ)^2) (S : Finset ℤ)
    (hgap : ∀ i ∈ S, ∀ j ∈ S, 2 * |i-j| ≤ (d:ℤ)) (a : ℤ) (N : ℕ) :
    (∑ k ∈ S, ‖geom (ibox a N) (α:Torus) k‖) ≤
      2*(N:ℝ) + 2*(d:ℝ)*(1+Real.log d) := by
  let r (k : ℤ) := centeredFrac ((k:ℝ)*α)
  let g (k : ℤ) := ⌊2*(d:ℝ)*|r k|⌋₊
  let f (k : ℤ) := ‖geom (ibox a N) (α:Torus) k‖
  have hg (k : ℤ) (_ : k ∈ S) : g k ∈ Icc 0 d := by
    have h := mul_le_mul_of_nonneg_left (centeredFrac_bound ((k:ℝ)*α))
      (by positivity : 0 ≤ 2*(d:ℝ))
    have hh : 2*(d:ℝ)*|r k| ≤ (d:ℝ) := by
      change 2*(d:ℝ)*|r k| ≤ 2*(d:ℝ)*(1/2) at h
      linarith
    exact mem_Icc.mpr ⟨Nat.zero_le _, (Nat.floor_le (by positivity)).trans hh |> Nat.cast_le.mp⟩
  have hcard (v : ℕ) : (S.filter (fun k => g k = v)).card ≤ 2 :=
    centered_bin_card hd (fun i hi j hj hij => rational_block_separation hd hp ha hij (hgap i hi j hj)) v
  have hloc (v : ℕ) : (∑ k ∈ S.filter (fun k => g k = v), f k) ≤
      if v=0 then 2*(N:ℝ) else 2*(d:ℝ)/(v:ℝ) := by
    by_cases hv : v=0
    · rw [ite_eq_left hv]
      refine (sum_le_sum (fun k _ => geom_ibox_trivial a N (α:Torus) k)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard v) (Nat.cast_nonneg _)
    · have hv0 : 0 < (v:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hv
      rw [ite_eq_right hv]
      have hh (k : ℤ) (hk : k ∈ S.filter (fun k => g k = v)) :
          f k ≤ (d:ℝ)/(v:ℝ) := by
        have hu : (v:ℝ) ≤ 2*(d:ℝ)*|r k| := by
          rw [← (mem_filter.mp hk).2]
          exact Nat.floor_le (by positivity)
        apply (le_div_iff₀ hv0).2
        calc
          _ ≤ f k*(2*(d:ℝ)*|r k|) := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
          _ = (f k*(2*|r k|))*(d:ℝ) := by ring
          _ ≤ _ := by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (geom_ibox_times_distance a N α k) (Nat.cast_nonneg d)
      refine (sum_le_sum (fun k hk => hh k hk)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      have hcard' : ((S.filter (fun k => g k = v)).card : ℝ) ≤ 2 := by exact_mod_cast hcard v
      exact (mul_le_mul_of_nonneg_right hcard'
        (by positivity : 0 ≤ (d:ℝ)/(v:ℝ))).trans_eq (by ring)
  change (∑ k ∈ S, f k) ≤ _
  rw [← sum_fiberwise_of_maps_to hg f]
  refine (sum_le_sum (fun v _ => hloc v)).trans ?_
  have hsplit : Icc 0 d = insert 0 (Icc 1 d) := by
    ext v
    simp only [mem_Icc,mem_insert]
    omega
  rw [hsplit,sum_insert (by simp), ite_eq_left rfl]
  apply add_le_add le_rfl
  have hh : (∑ v ∈ Icc 1 d, (v:ℝ)⁻¹) ≤ 1+Real.log d := by
    have hq : ((harmonic d : ℚ) : ℝ) = ∑ v ∈ Icc 1 d, (v:ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    rw [← hq]
    exact harmonic_le_one_add_log d
  calc
    _ = (2*(d:ℝ))*(∑ v ∈ Icc 1 d, (v:ℝ)⁻¹) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      rw [ite_eq_right (by have := (mem_Icc.mp hv).1; omega), div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)



end SmoothPred.C4Cyclic

end


section
namespace SmoothPred.C4Cyclic
open Finset L5Kernel
open scoped BigOperators



theorem geom_many_blocks {α : ℝ} {d : ℕ} {p : ℤ} (hd : 2 ≤ d) (hp : IsCoprime (d:ℤ) p)
    (ha : |α-(p:ℝ)/(d:ℝ)| ≤ 1/(d:ℝ)^2) (s a : ℤ) (L N : ℕ) :
    (∑ k ∈ ibox s L, ‖geom (ibox a N) (α:Torus) k‖) ≤
      (1+3*(L:ℝ)/(d:ℝ))*(2*(N:ℝ)+2*(d:ℝ)*(1+Real.log d)) := by
  let b := d/2
  let f (k : ℤ) := ‖geom (ibox a N) (α:Torus) k‖
  let g (k : ℤ) := (k-s).toNat/b
  let A := 2*(N:ℝ)+2*(d:ℝ)*(1+Real.log d)
  have hb : 0 < b := by dsimp [b]; omega
  have hd0 : 0 < d := by omega
  have hmem (k : ℤ) (hk : k ∈ ibox s L) : (k-s).toNat ≤ L := by
    have := mem_ibox.mp hk
    omega
  have hg (k : ℤ) (hk : k ∈ ibox s L) : g k ∈ range (L/b+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hmem k hk)))
  have hg' (j : ℕ) (k : ℤ) (hk : k ∈ (ibox s L).filter (fun k => g k = j)) :
      (j*b : ℕ) ≤ (k-s).toNat ∧ (k-s).toNat < (j+1)*b := by
    have he := (mem_filter.mp hk).2
    have h1 := Nat.div_mul_le_self (k-s).toNat b
    have h2 : ((k-s).toNat/b) < j+1 := by change g k < _; omega
    exact ⟨by simpa only [← he] using h1, (Nat.div_lt_iff_lt_mul hb).mp h2⟩
  have hloc (j : ℕ) : (∑ k ∈ (ibox s L).filter (fun k => g k = j), f k) ≤ A := by
    apply geom_one_block hd0 hp ha _ _ a N
    intro i hi j' hj'
    have hi₀ : s ≤ i := (mem_ibox.mp (mem_filter.mp hi).1).1
    have hj₀ : s ≤ j' := (mem_ibox.mp (mem_filter.mp hj').1).1
    obtain ⟨hi₁,hi₂⟩ := hg' j i hi
    obtain ⟨hj₁,hj₂⟩ := hg' j j' hj'
    have h1 : (j*b : ℕ) ≤ (i-s).toNat := hi₁
    have h2 : (i-s).toNat < j*b+b := by rw [Nat.add_mul,one_mul] at hi₂; exact hi₂
    have h3 : (j*b : ℕ) ≤ (j'-s).toNat := hj₁
    have h4 : (j'-s).toNat < j*b+b := by rw [Nat.add_mul,one_mul] at hj₂; exact hj₂
    have hdiff : |i-j'| ≤ (b:ℤ) := by rw [abs_le]; constructor <;> omega
    have hbd : 2*(b:ℤ) ≤ (d:ℤ) := by dsimp [b]; omega
    linarith
  have hd' : (0:ℝ) < d := by exact_mod_cast hd0
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd0)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  change (∑ k ∈ ibox s L, f k) ≤ (1+3*(L:ℝ)/(d:ℝ))*A
  rw [← sum_fiberwise_of_maps_to hg f]
  refine (sum_le_sum (fun j _ => hloc j)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  apply mul_le_mul_of_nonneg_right _ hA
  have hb3 : (d:ℝ) ≤ 3*(b:ℝ) := by
    exact_mod_cast (show d ≤ 3*b by dsimp [b]; omega)
  have hLd : ((L/b:ℕ):ℝ) ≤ (L:ℝ)/(b:ℝ) := (le_div_iff₀ hb').2 (by
    exact_mod_cast Nat.div_mul_le_self L b)
  have hbnd : (L:ℝ)/(b:ℝ) ≤ 3*(L:ℝ)/(d:ℝ) :=
    (div_le_div_iff₀ hb' hd').2 (by
      nlinarith only [mul_le_mul_of_nonneg_left hb3 (Nat.cast_nonneg L : (0:ℝ) ≤ L)])
  linarith only [hLd.trans hbnd]

private theorem sum_ibox_shift (f : ℤ → ℝ) (i a : ℤ) (N : ℕ) :
    (∑ k ∈ ibox a N, f (k-i)) = ∑ k ∈ ibox (a-i) N, f k := by
  refine sum_bij' (fun k _ => k-i) (fun k _ => k+i) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_ibox] at hk ⊢
    omega
  · intro k hk
    rw [mem_ibox] at hk ⊢
    omega
  · intros; omega
  · intros; omega
  · intros; rfl

private theorem sum_ibox_reflect (f : ℤ → ℝ) (i a : ℤ) (N : ℕ) :
    (∑ k ∈ ibox a N, f (i-k)) = ∑ k ∈ ibox (i-a-(N:ℤ)+1) N, f k := by
  refine sum_bij' (fun k _ => i-k) (fun k _ => i-k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_ibox] at hk ⊢
    omega
  · intro k hk
    rw [mem_ibox] at hk ⊢
    omega
  · intros; omega
  · intros; omega
  · intros; rfl

noncomputable def gramCost (d L N : ℕ) : ℝ :=
  (1+3*(L:ℝ)/(d:ℝ))*(2*(N:ℝ)+2*(d:ℝ)*(1+Real.log d))

theorem gramCost_nonneg (d L N : ℕ) (hd : 0 < d) : 0 ≤ gramCost d L N := by
  have := Real.log_nonneg (by exact_mod_cast hd : (1:ℝ) ≤ d)
  unfold gramCost
  positivity


theorem determinant_gram_spacing {α : ℝ} {d : ℕ} {p : ℤ} (hd : 2 ≤ d)
    (hp : IsCoprime (d:ℤ) p) (ha : |α-(p:ℝ)/(d:ℝ)| ≤ 1/(d:ℝ)^2)
    (a b : ℤ) (A B : ℕ) (i : ℤ × ℤ) :
    (∑ k ∈ ibox a A ×ˢ ibox b B,
      ‖gram (ibox a A ×ˢ ibox b B) (matrix det (fun _ _ => 1) (α:Torus)) i k‖) ≤
      gramCost d A B * gramCost d B A := by
  rw [det_gram_row]
  rw [sum_ibox_reflect (fun k => ‖geom (ibox b B) (α:Torus) k‖) i.1 a A,
    sum_ibox_shift (fun k => ‖geom (ibox a A) (α:Torus) k‖) i.2 b B]
  exact mul_le_mul (geom_many_blocks hd hp ha _ _ _ _) (geom_many_blocks hd hp ha _ _ _ _)
    (sum_nonneg fun _ _ => norm_nonneg _) (gramCost_nonneg _ _ _ (by omega))



end SmoothPred.C4Cyclic

end


section
namespace SmoothPred.C4Cyclic
open Finset L5Kernel
open scoped BigOperators



def outsideMajor (θ W D : ℝ) : Prop :=
  ∀ (p : ℤ) (d : ℕ), 0 < d → (d:ℝ) ≤ D → IsCoprime (d:ℤ) p →
    2*D/W < |θ-(p:ℝ)/(d:ℝ)|

theorem actual_shifted_dirichlet {θ W D α : ℝ} (hW : 0 < W) (hD : 1 ≤ D)
    (hfar : outsideMajor θ W D) (hnear : |α-θ| ≤ D/(2*W)) :
    ∃ (p : ℤ) (d : ℕ), D < (d:ℝ) ∧ d ≤ ⌈W/D⌉₊ ∧ IsCoprime (d:ℤ) p ∧
      |α-(p:ℝ)/(d:ℝ)| ≤ 1/(d:ℝ)^2 := by
  let Q := ⌈W/D⌉₊
  have hD0 : 0 < D := by linarith
  have hQ' : W/D ≤ (Q:ℝ) := Nat.le_ceil _
  have hQ : 0 < Q := by exact_mod_cast (div_pos hW hD0).trans_le hQ'
  obtain ⟨q,hq,hQq⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ
  let p := q.num
  let d := q.den
  have hd : 0 < d := q.pos
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp : IsCoprime (d:ℤ) p := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change Nat.gcd ((q.den:ℤ).natAbs) q.num.natAbs = 1
    rw [Int.natAbs_natCast]
    exact q.reduced.symm
  rw [Rat.cast_def] at hq
  change |α-(p:ℝ)/(d:ℝ)| ≤ 1/(((Q:ℝ)+1)*(d:ℝ)) at hq
  have hQpos : (0:ℝ) < Q := by exact_mod_cast hQ
  have hQmul : W/D ≤ ((Q:ℝ)+1)*(d:ℝ) := hQ'.trans (by
    calc
      (Q:ℝ) ≤ (Q:ℝ)+1 := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hd1)
  have hQmul' : (d:ℝ)^2 ≤ ((Q:ℝ)+1)*(d:ℝ) := by
    have hqd : (d:ℝ) ≤ Q := by exact_mod_cast hQq
    simpa only [sq] using mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ (Q:ℝ)+1 by linarith) hd0.le
  have hqd : |α-(p:ℝ)/(d:ℝ)| ≤ D/W := hq.trans (by
    have h := one_div_le_one_div_of_le (div_pos hW hD0) hQmul
    simpa only [one_div_div, one_mul] using h)
  have hlarge : D < (d:ℝ) := by
    by_contra h
    have hf := hfar p d hd (le_of_not_gt h) hp
    have htriangle := (abs_sub_le θ α ((p:ℝ)/(d:ℝ))).trans
      (add_le_add (by simpa only [abs_sub_comm] using hnear) hqd)
    have he : D/(2*W)+D/W ≤ 2*D/W := by
      apply (le_div_iff₀ hW).2
      norm_num [add_mul, div_mul_cancel₀ _ hW.ne', show D/(2*W)*W = D/2 by
        field_simp [hW.ne']]
      linarith
    exact (not_le_of_gt hf) (htriangle.trans he)
  exact ⟨p,d,hlarge,hQq,hp,
    hq.trans (one_div_le_one_div_of_le (by positivity) hQmul')⟩



noncomputable def rectBudget (D : ℝ) (Q A B : ℕ) : ℝ :=
  2*(max A B:ℕ) + 2*(Q:ℝ)*(1+Real.log Q) +
    6*(A:ℝ)*(B:ℝ)/D + 6*(max A B:ℕ)*(1+Real.log Q)

theorem rectBudget_nonneg {D : ℝ} {Q A B : ℕ} (hD : 0 < D) (hQ : 0 < Q) :
    0 ≤ rectBudget D Q A B := by
  have := Real.log_nonneg (by exact_mod_cast hQ : (1:ℝ) ≤ Q)
  unfold rectBudget
  positivity

theorem gramCost_le_rectBudget {D : ℝ} {Q d A B : ℕ} (hD : 0 < D) (hd : D < (d:ℝ))
    (hqd : d ≤ Q) : gramCost d A B ≤ rectBudget D Q A B := by
  have hd0 : 0 < (d:ℝ) := hD.trans hd
  have hd' : 0 < d := by exact_mod_cast hd0
  have hQ0 : (0:ℝ) < Q := hd0.trans_le (by exact_mod_cast hqd)
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd')
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hd'.trans_le hqd)
  have hlogle := Real.log_le_log hd0 (by exact_mod_cast hqd : (d:ℝ) ≤ Q)
  have h19 : 0 ≤ (1:ℝ)+Real.log d := by positivity
  have h11 : (1:ℝ)+Real.log d ≤ 1+Real.log Q := by linarith
  have hA : (A:ℝ) ≤ ((max A B:ℕ):ℝ) := by exact_mod_cast le_max_left A B
  have hB : (B:ℝ) ≤ ((max A B:ℕ):ℝ) := by exact_mod_cast le_max_right A B
  calc
    _ = 2*(B:ℝ)+2*(d:ℝ)*(1+Real.log d) + 6*(A:ℝ)*(B:ℝ)/(d:ℝ) +
        6*(A:ℝ)*(1+Real.log d) := by unfold gramCost; field_simp [hd0.ne']; ring
    _ ≤ _ := by
      unfold rectBudget
      refine add_le_add (add_le_add (add_le_add (by linarith) ?_) ?_) ?_
      · exact mul_le_mul (by exact_mod_cast Nat.mul_le_mul_left 2 hqd) h11 h19 (by positivity)
      · exact div_le_div_of_nonneg_left (by positivity) hD hd.le
      · exact mul_le_mul (by linarith) h11 h19 (by positivity)

theorem rectBudget_swap (D : ℝ) (Q A B : ℕ) : rectBudget D Q B A = rectBudget D Q A B := by
  unfold rectBudget
  rw [max_comm B A]
  ring

theorem shifted_determinant_gram_actual {θ W D α : ℝ}
    (hW : 0 < W) (hD : 1 ≤ D) (hfar : outsideMajor θ W D) (hnear : |α-θ| ≤ D/(2*W))
    (a b : ℤ) (A B : ℕ) (i : ℤ × ℤ) :
    (∑ k ∈ ibox a A ×ˢ ibox b B,
      ‖gram (ibox a A ×ˢ ibox b B) (matrix det (fun _ _ => 1) (α:Torus)) i k‖) ≤
      (rectBudget D ⌈W/D⌉₊ A B)^2 := by
  obtain ⟨p,d,hd,hqd,hp,ha⟩ := actual_shifted_dirichlet hW hD hfar hnear
  have hd' : 2 ≤ d := by
    have h : (1:ℝ) < d := hD.trans_lt hd
    exact Nat.succ_le_of_lt (show 1 < d by exact_mod_cast h)
  have hD0 : 0 < D := by linarith
  have h1 := gramCost_le_rectBudget (A:=A) (B:=B) hD0 hd hqd
  have h2 := gramCost_le_rectBudget (A:=B) (B:=A) hD0 hd hqd
  rw [rectBudget_swap] at h2
  rw [sq]
  exact (determinant_gram_spacing hd' hp ha _ _ _ _ _).trans
    (mul_le_mul h1 h2 (gramCost_nonneg _ _ _ (by omega))
      ((gramCost_nonneg _ _ _ (by omega)).trans h1))



end SmoothPred.C4Cyclic

end


section
namespace SmoothPred.C4Cyclic
open Finset AddCircle L5Kernel
open scoped BigOperators ComplexConjugate

variable {J : ℕ} [NeZero J]

private theorem coeff_char_eq_fourier (k : ZMod J) (n : ℤ) :
    ZMod.stdAddChar (k*(n:ZMod J)) = fourier n (((k.valMinAbs:ℝ)/(J:ℝ)):Torus) := by
  have h : k*(n:ZMod J) = ((k.valMinAbs*n:ℤ):ZMod J) := by simp
  rw [h,ZMod.stdAddChar_coe,fourier_coe_apply]
  push_cast
  simp only [div_one]
  congr 1
  ring

private theorem fibre_discrete {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (P : ι → κ → ℤ) (W : ℝ) (ψ : ℝ → ℝ) (θ : ℝ) (u : ι → ℂ) (v : κ → ℂ)
    (hpad : ∀ i ∈ S, ∀ j ∈ T, -(J:ℤ) < P i j*2 ∧ P i j*2 ≤ J) :
    fibre S T P (fun i j => (ψ ((P i j : ℝ)/W):ℂ)) (θ:Torus) u v =
      ∑ k : ZMod J, normalized (sample W ψ) k *
        fibre S T P (fun _ _ => 1) (((θ+(k.valMinAbs:ℝ)/(J:ℝ)):ℝ):Torus) u v := by
  unfold fibre
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sampled_inversion W ψ (P i j) (hpad i hi j hj),sum_mul]
  apply sum_congr rfl
  intro k _
  rw [coeff_char_eq_fourier,AddCircle.coe_add,shift_char]
  ring

private theorem unweighted_fibre_trivial {ι : Type*} (S : Finset ι) (P : ι → ι → ℤ)
    (θ : Torus) (u v : ι → ℂ) :
    ‖fibre S S P (fun _ _ => 1) θ u v‖ ≤ (S.card:ℝ)/2 *
      ((∑ i ∈ S, ‖u i‖^2)+(∑ j ∈ S, ‖v j‖^2)) := by
  apply fibre_gram S S P (fun _ _ => 1) θ u v (by positivity)
  intro i _
  have hpoint (k : ι) : ‖gram S (matrix P (fun _ _ => 1) θ) i k‖ ≤ (S.card:ℝ) := by
    unfold gram
    refine (norm_sum_le _ _).trans_eq ?_
    simp [matrix]
  calc
    _ ≤ ∑ _k ∈ S, (S.card:ℝ) := sum_le_sum (fun k _ => hpoint k)
    _ = _ := by simp [nsmul_eq_mul,pow_two]

noncomputable def fibreBudget (W D M A C : ℝ) (U V : ℕ) : ℝ :=
  (3*A + M*C^2/8) * rectBudget D ⌈W/D⌉₊ U V + (M*C/(2*D)) * (U:ℝ)*(V:ℝ)

theorem fibreBudget_nonneg {W D M A C : ℝ} {U V : ℕ}
    (hW : 0 < W) (hD : 0 < D) (hM : 0 ≤ M) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    0 ≤ fibreBudget W D M A C U V := by
  have hQ : 0 < ⌈W/D⌉₊ := by
    exact_mod_cast (div_pos hW hD).trans_le (Nat.le_ceil (W/D))
  have := rectBudget_nonneg (A:=U) (B:=V) hD hQ
  unfold fibreBudget
  positivity



theorem c4_actual_smoothed_fibre {W D R M A C : ℝ} (hW : 0 < W) (hD : 1 ≤ D)
    (hJ2 : 2 ≤ J) (hJ : 2*W*R+4 ≤ (J:ℝ)) (hC : (J:ℝ) ≤ C*W)
    (hT : 2 ≤ (J:ℝ)*D/(2*W)) {ψ ψ' ψ'' : ℝ → ℝ}
    (hz : ∀ x, R ≤ |x| → ψ x = 0) (hψ₁ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ₂ : ∀ x, HasDerivAt ψ' (ψ'' x) x) (hM : ∀ x, ‖ψ'' x‖ ≤ M)
    (hA : ∀ x, ‖ψ x‖ ≤ A) (θ : ℝ) (hfar : outsideMajor θ W D)
    (a b : ℤ) (U V : ℕ) (u v : (ℤ × ℤ) → ℂ)
    (hpad : ∀ i ∈ ibox a U ×ˢ ibox b V, ∀ j ∈ ibox a U ×ˢ ibox b V,
      -(J:ℤ) < det i j*2 ∧ det i j*2 ≤ J) :
    ‖fibre (ibox a U ×ˢ ibox b V) (ibox a U ×ˢ ibox b V) det
      (fun i j => (ψ ((det i j:ℝ)/W):ℂ)) (θ:Torus) u v‖ ≤
      fibreBudget W D M A C U V / 2 *
        ((∑ i ∈ ibox a U ×ˢ ibox b V, ‖u i‖^2)+(∑ j ∈ ibox a U ×ˢ ibox b V, ‖v j‖^2)) := by
  let S := ibox a U ×ˢ ibox b V
  let E := (∑ i ∈ S, ‖u i‖^2)+(∑ j ∈ S, ‖v j‖^2)
  let β (k : ZMod J) := (k.valMinAbs:ℝ)/(J:ℝ)
  let c := normalized (sample W ψ : ZMod J → ℂ)
  let lim := (J:ℝ)*D/(2*W)
  let z (k : ZMod J) := fibre S S det (fun _ _ => 1) (((θ+β k):ℝ):Torus) u v
  have hD0 : 0 < D := by linarith
  have hQ : 0 < ⌈W/D⌉₊ := by
    exact_mod_cast (div_pos hW hD0).trans_le (Nat.le_ceil (W/D))
  have hE : 0 ≤ E := by unfold E; positivity
  have hn : (0:ℝ) < (J:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne J))
  have hR := rectBudget_nonneg (A:=U) (B:=V) hD0 hQ
  have hl (k : ZMod J) (hk : (k.valMinAbs.natAbs:ℝ) ≤ lim) :
      ‖z k‖ ≤ rectBudget D ⌈W/D⌉₊ U V / 2 * E := by
    have hnear : |(θ+β k)-θ| ≤ D/(2*W) := by
      rw [show θ+β k-θ = β k by ring]
      unfold β
      rw [abs_div, abs_of_pos hn, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact (div_le_iff₀ hn).2 (hk.trans_eq (by dsimp [lim]; ring))
    exact fibre_gram S S det (fun _ _ => 1) _ u v hR
      (fun i _ => shifted_determinant_gram_actual hW hD hfar hnear a b U V i)
  have hh (k : ZMod J) : ‖z k‖ ≤ ((U:ℝ)*(V:ℝ))/2 * E := by
    have ht := unweighted_fibre_trivial S det (((θ+β k):ℝ):Torus) u v
    simpa [z,S,E,card_product,card_ibox,Nat.cast_mul] using ht
  obtain ⟨hfull,htail⟩ := sample_smoothing_uniform hW hJ2 hJ hC hD0 hT hz hψ₁ hψ₂ hM hA
  rw [fibre_discrete _ _ _ W ψ θ u v hpad]
  change ‖∑ k : ZMod J, c k * z k‖ ≤ fibreBudget W D M A C U V/2 * E
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  rw [← sum_filter_add_sum_filter_not (p := fun k : ZMod J => (k.valMinAbs.natAbs:ℝ) ≤ lim)]
  simp only [not_le]
  have hlowCost :
      (∑ k ∈ univ.filter (fun k : ZMod J => (k.valMinAbs.natAbs:ℝ) ≤ lim), ‖c k‖) ≤
        3*A + M*C^2/8 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans hfull
  calc
    _ ≤ (3*A + M*C^2/8)*(rectBudget D ⌈W/D⌉₊ U V/2*E) +
        (M*C/(2*D))*((U:ℝ)*(V:ℝ)/2*E) := by
      apply add_le_add
      · refine (sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left
          (hl k (mem_filter.mp hk).2) (norm_nonneg _))).trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hlowCost (by positivity)
      · refine (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hh k) (norm_nonneg _))).trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right htail (by positivity)
    _ = _ := by unfold fibreBudget; ring


end SmoothPred.C4Cyclic

end


section
namespace SmoothPred.C4Cyclic
open Finset AddCircle L5Kernel
open scoped BigOperators ComplexConjugate

noncomputable def majorSet (W D : ℝ) : Set Torus :=
  ⋃ d : ℕ, ⋃ p : ℤ, if 0 < d ∧ (d:ℝ) ≤ D ∧ IsCoprime (d:ℤ) p then
    Metric.closedBall ((((p:ℝ)/(d:ℝ)):ℝ):Torus) (2*D/W) else ∅

theorem measurable_majorSet (W D : ℝ) : MeasurableSet (majorSet W D) := by
  classical
  unfold majorSet
  refine MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun p => ?_
  split
  · exact Metric.isClosed_closedBall.measurableSet
  · exact MeasurableSet.empty

theorem of_not_mem_majorSet {θ W D : ℝ} (ht : (θ:Torus) ∉ majorSet W D) :
    outsideMajor θ W D := by
  classical
  intro p d hd hD hp
  by_contra! h
  have hdist : dist (θ:Torus) ((((p:ℝ)/(d:ℝ)):ℝ):Torus) ≤ |θ-(p:ℝ)/(d:ℝ)| := by
    rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
    exact (round_le _ 0).trans_eq (by simp)
  apply ht
  refine Set.mem_iUnion.mpr ⟨d,Set.mem_iUnion.mpr ⟨p,?_⟩⟩
  rw [ite_eq_left ⟨hd,hD,hp⟩]
  exact Metric.mem_closedBall.mpr (hdist.trans h)

private theorem choose_cycle {W D R P : ℝ} (hW : 1 ≤ W) (hD : 1 ≤ D)
    (hR : 0 ≤ R) (hP : 0 ≤ P) :
    ∃ J : ℕ, 2 ≤ J ∧ 2*W*R+4 ≤ (J:ℝ) ∧
      (J:ℝ) ≤ (2*(R+P+4)+3)*W ∧ 2 ≤ (J:ℝ)*D/(2*W) ∧
      ∀ z : ℤ, |(z:ℝ)| ≤ P*W → -(J:ℤ) < z*2 ∧ z*2 ≤ J := by
  let r := (R+P+4)*W
  let K := ⌈r⌉₊
  let J := 2*K+1
  have hW0 : 0 < W := by linarith
  have hK : r ≤ (K:ℝ) := Nat.le_ceil _
  have hr : 0 ≤ r := by unfold r; positivity
  have hK' : (K:ℝ) < r+1 := Nat.ceil_lt_add_one hr
  have hKr : 4*W ≤ r := by unfold r; nlinarith only [mul_nonneg (add_nonneg hR hP) hW0.le]
  have hrR : W*R+4*W ≤ r := by unfold r; nlinarith only [mul_nonneg hP hW0.le]
  have hrP : W*P+4*W ≤ r := by unfold r; nlinarith only [mul_nonneg hR hW0.le]
  have hJ : (J:ℝ) = 2*(K:ℝ)+1 := by simp [J]
  have hJ1 : 2 ≤ (J:ℝ) := by linarith
  refine ⟨J,by exact_mod_cast hJ1, by linarith, ?_, ?_, ?_⟩
  · unfold r at hK'
    nlinarith only [hK',hJ,hW]
  · apply (le_div_iff₀ (by positivity : (0:ℝ)<2*W)).2
    have hDD : (J:ℝ) ≤ (J:ℝ)*D := le_mul_of_one_le_right (by positivity) hD
    linarith only [hJ,hKr,hK,hW,hDD]
  · intro z hz
    obtain ⟨hleft,hright⟩ := abs_le.mp hz
    have hleft' : -(J:ℝ) < (z:ℝ)*2 := by nlinarith only [hleft,hrP,hK,hJ,hW]
    have hright' : (z:ℝ)*2 ≤ (J:ℝ) := by nlinarith only [hright,hrP,hK,hJ,hW]
    exact ⟨by exact_mod_cast hleft',by exact_mod_cast hright'⟩



theorem c4_signed_comparison {W D R P M A : ℝ} (hW : 1 ≤ W) (hD : 1 ≤ D)
    (hR : 0 ≤ R) (hP : 0 ≤ P) {ψ ψ' ψ'' : ℝ → ℝ}
    (hz : ∀ x, R ≤ |x| → ψ x = 0) (hψ₁ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ₂ : ∀ x, HasDerivAt ψ' (ψ'' x) x) (hM : ∀ x, ‖ψ'' x‖ ≤ M)
    (hA : ∀ x, ‖ψ x‖ ≤ A) (a b : ℤ) (U V : ℕ)
    (B₁ B₂ : Finset ℤ) (f g : (ℤ × ℤ) → ℤ → ℂ)
    (hψ : ∀ b ∈ B₁, ∀ a ∈ B₂, ψ (((b-a:ℤ):ℝ)/W)=1)
    (hdet : ∀ i ∈ ibox a U ×ˢ ibox b V, ∀ j ∈ ibox a U ×ˢ ibox b V,
      |(det i j : ℝ)| ≤ P*W) :
    ‖∑ i ∈ ibox a U ×ˢ ibox b V, ∑ j ∈ ibox a U ×ˢ ibox b V,
      ∑ b ∈ B₁, ∑ a ∈ B₂, conj (f i b)*g j a*
        entry (majorSet W D) (fun z => ψ ((z:ℝ)/W)) (det i j) b a‖ ≤
      fibreBudget W D M A (2*(R+P+4)+3) U V / 2 *
        ((∑ i ∈ ibox a U ×ˢ ibox b V, ∑ b ∈ B₁, ‖f i b‖^2)+
          (∑ j ∈ ibox a U ×ˢ ibox b V, ∑ a ∈ B₂, ‖g j a‖^2)) := by
  classical
  let S := ibox a U ×ˢ ibox b V
  let C := 2*(R+P+4)+3
  have hW0 : 0 < W := by linarith
  have hD0 : 0 < D := by linarith
  have hC0 : 0 ≤ C := by unfold C; positivity
  have hM0 := (norm_nonneg _).trans (hM 0)
  have hA0 := (norm_nonneg _).trans (hA 0)
  obtain ⟨J,hJ2,hJ,hC,hT,hpad⟩ := choose_cycle hW hD hR hP
  let _ : NeZero J := ⟨by omega⟩
  have hc : 0 ≤ fibreBudget W D M A C U V / 2 :=
    div_nonneg (fibreBudget_nonneg hW0 hD0 hM0 hA0 hC0) (by norm_num)
  refine comparison_transfer (measurable_majorSet W D) S S det _ B₁ B₂ f g hψ hc ?_
  intro θ hθ u v
  obtain ⟨θ',rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact c4_actual_smoothed_fibre hW0 hD hJ2 hJ hC hT hz hψ₁ hψ₂ hM hA θ'
    (of_not_mem_majorSet hθ) a b U V u v (fun i hi j hj => hpad _ (hdet i hi j hj))


end SmoothPred.C4Cyclic

end


section
namespace SmoothPred.C4Cyclic
open Filter
open scoped Topology


theorem rectBudget_box_scales {W D G γ : ℝ} {U V : ℕ}
    (hD : 1 ≤ D) (hDW : D ≤ W) (hG : 0 ≤ G)
    (hprod : (U:ℝ)*(V:ℝ) ≤ G*W)
    (hside : ((max U V:ℕ):ℝ) ≤ G*W^(1-γ)) :
    rectBudget D ⌈W/D⌉₊ U V ≤
      (8*G*W^(-γ)+(4+6*G)/D)*W*(1+Real.log (2*W)) := by
  have hW : 1 ≤ W := hD.trans hDW
  have hW0 : 0 < W := by linarith
  have hD0 : 0 < D := by linarith
  let Q := ⌈W/D⌉₊
  let L := 1+Real.log (2*W)
  have hL : 1 ≤ L := by
    have := Real.log_nonneg (show 1 ≤ 2*W by linarith)
    dsimp [L]; linarith
  have hWQ : 1 ≤ W/D := (le_div_iff₀ hD0).2 (by rwa [one_mul])
  have hQ : 0 < (Q:ℝ) := (zero_lt_one.trans_le hWQ).trans_le (Nat.le_ceil _)
  have hQ' : (Q:ℝ) ≤ 2*W/D := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ W/D by positivity)
    change (Q:ℝ) < W/D+1 at h
    rw [mul_div_assoc]
    linarith only [h,hWQ]
  have hq2 : (Q:ℝ) ≤ 2*W :=
    hQ'.trans (div_le_self (by positivity) hD)
  have hlogQ : 0 ≤ Real.log (Q:ℝ) := Real.log_nonneg (hWQ.trans (Nat.le_ceil _))
  have hLQ : 1+Real.log (Q:ℝ) ≤ L := by
    have := Real.log_le_log hQ hq2
    dsimp [L]; linarith
  have hside' : ((max U V:ℕ):ℝ) ≤ G*(W*W^(-γ)) := by
    have he : W * W^(-γ) = W^(1-γ) := calc
      _ = W^(1:ℝ)*W^(-γ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hW0, sub_eq_add_neg]
    rwa [he]
  have h0 : 0 ≤ G*(W*W^(-γ)) := by positivity
  have h1 : 2*((max U V:ℕ):ℝ) ≤ 2*(G*(W*W^(-γ)))*L := by
    exact (mul_le_mul_of_nonneg_left hside' (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hL)
  have h2 : 2*(Q:ℝ)*(1+Real.log (Q:ℝ)) ≤ (4*(W/D))*L := by
    have hh := mul_le_mul_of_nonneg_left hQ' (show (0:ℝ) ≤ 2 by norm_num)
    exact mul_le_mul (hh.trans_eq (by ring)) hLQ (by positivity) (by positivity)
  have h3 : 6*(U:ℝ)*(V:ℝ)/D ≤ (6*(G*W)/D)*L := by
    refine (div_le_div_of_nonneg_right ?_ hD0.le).trans
      (le_mul_of_one_le_right (by positivity) hL)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod (by norm_num)
  have h4 : 6*((max U V:ℕ):ℝ)*(1+Real.log (Q:ℝ)) ≤ 6*(G*(W*W^(-γ)))*L :=
    mul_le_mul (by linarith only [hside']) hLQ (by positivity) (by positivity)
  change 2*((max U V:ℕ):ℝ)+2*(Q:ℝ)*(1+Real.log (Q:ℝ)) +
      6*(U:ℝ)*(V:ℝ)/D + 6*((max U V:ℕ):ℝ)*(1+Real.log (Q:ℝ)) ≤ _
  refine (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans_eq ?_
  change _ = (8*G*W^(-γ)+(4+6*G)/D)*W*L
  ring

noncomputable def scaleCoeff (M A C G : ℝ) : ℝ :=
  (3*A+M*C^2/8)*(14*G+4) + M*C*G/2

theorem fibreBudget_box_scales {W D M A C G γ : ℝ} {U V : ℕ}
    (hD : 1 ≤ D) (hDW : D ≤ W) (hM : 0 ≤ M) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hG : 0 ≤ G) (hpow : W^(-γ) ≤ 1/D)
    (hprod : (U:ℝ)*(V:ℝ) ≤ G*W)
    (hside : ((max U V:ℕ):ℝ) ≤ G*W^(1-γ)) :
    fibreBudget W D M A C U V ≤ scaleCoeff M A C G * (W*(1+Real.log (2*W))/D) := by
  have hW : 1 ≤ W := hD.trans hDW
  have hW0 : 0 < W := by linarith
  have hD0 : 0 < D := by linarith
  let L := 1+Real.log (2*W)
  have hL : 1 ≤ L := by
    have := Real.log_nonneg (show 1 ≤ 2*W by linarith)
    dsimp [L]; linarith
  have hrect := rectBudget_box_scales hD hDW hG hprod hside
  have hrect' : rectBudget D ⌈W/D⌉₊ U V ≤ (14*G+4)*(W*L/D) := by
    refine hrect.trans ?_
    change (8*G*W^(-γ)+(4+6*G)/D)*W*L ≤ _
    have he : 8*G*W^(-γ)+(4+6*G)/D ≤ 8*G*(1/D)+(4+6*G)/D := by
      exact add_le_add (mul_le_mul_of_nonneg_left hpow (by positivity)) le_rfl
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hW0.le)
      (zero_le_one.trans hL)).trans_eq (by ring)
  have hlarge : (M*C/(2*D))*(U:ℝ)*(V:ℝ) ≤ (M*C*G/2)*(W*L/D) := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans ?_
    have hn : 0 ≤ M*C/(2*D)*(G*W) := by positivity
    exact (le_mul_of_one_le_right hn hL).trans_eq (by ring)
  unfold fibreBudget scaleCoeff
  exact (add_le_add (mul_le_mul_of_nonneg_left hrect' (by positivity)) hlarge).trans_eq (by ring)



theorem eventually_fibreBudget_log_saving {σ τ γ A₀ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (hγ : 0 < γ) (hA₀ : 0 ≤ A₀)
    {M A C G H : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hG : 0 ≤ G) (hH : 0 ≤ H) :
    ∀ᶠ l : ℝ in atTop, ∀ {W : ℝ} {U V : ℕ},
      Real.exp (l^σ) ≤ W → Real.log W ≤ H*l^τ →
      (U:ℝ)*(V:ℝ) ≤ G*W → ((max U V:ℕ):ℝ) ≤ G*W^(1-γ) →
      fibreBudget W (l^A₀) M A C U V ≤
        (2+H)*scaleCoeff M A C G * W * l^(τ-A₀) := by
  have h0 := ((isLittleO_rpow_exp_atTop (A₀/σ)).bound zero_lt_one)
  have h1 := ((isLittleO_exp_neg_mul_rpow_atTop hγ ((-A₀)/σ)).bound zero_lt_one)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hσ).eventually h0,
    (tendsto_rpow_atTop hσ).eventually h1] with l hl he hp W U V hW hlog hprod hside
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hD : 1 ≤ l^A₀ := Real.one_le_rpow hl hA₀
  have hW0 : 0 < W := (Real.exp_pos _).trans_le hW
  have h1' : 1 ≤ l^τ := Real.one_le_rpow hl hτ.le
  have hD' : l^A₀ ≤ W := by
    change ‖(l^σ)^(A₀/σ)‖ ≤ 1*‖Real.exp (l^σ)‖ at he
    rw [one_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
      ← Real.rpow_mul hl0.le, mul_div_cancel₀ _ hσ.ne'] at he
    exact he.trans hW
  have hpow : W^(-γ) ≤ 1/l^A₀ := by
    change ‖Real.exp (-γ*l^σ)‖ ≤ 1*‖(l^σ)^((-A₀)/σ)‖ at hp
    rw [one_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
      ← Real.rpow_mul hl0.le, mul_div_cancel₀ _ hσ.ne'] at hp
    have h := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hW (by linarith : -γ ≤ 0)
    rw [Real.rpow_def_of_pos (Real.exp_pos (l^σ)),Real.log_exp,mul_comm (l^σ)] at h
    rw [Real.rpow_neg hl0.le] at hp
    exact h.trans (by simpa only [one_div] using hp)
  have hL : 1+Real.log (2*W) ≤ (2+H)*l^τ := by
    rw [Real.log_mul (by norm_num) hW0.ne']
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith
    nlinarith only [hlog,hlog2,h1']
  have hcoef : 0 ≤ scaleCoeff M A C G := by unfold scaleCoeff; positivity
  refine (fibreBudget_box_scales hD hD' hM hA hC hG hpow hprod hside).trans ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hL hW0.le) (by positivity)) hcoef).trans_eq ?_
  rw [mul_div_assoc,mul_div_assoc (2+H),← Real.rpow_sub hl0]
  ring


end SmoothPred.C4Cyclic

end


section
namespace SmoothPred.C4Cyclic
open Finset Filter L5Kernel
open scoped BigOperators ComplexConjugate





theorem eventually_c4_signed_log_bound {κ τ γ A₀ : ℝ}
    (hκ : 0 < κ) (hτ : 0 < τ) (hγ : 0 < γ) (hA₀ : 0 ≤ A₀)
    {R P M A G H : ℝ} (hR : 0 ≤ R) (hP : 0 ≤ P) (hG : 0 ≤ G) (hH : 0 ≤ H)
    {ψ ψ' ψ'' : ℝ → ℝ} (hz : ∀ x, R ≤ |x| → ψ x = 0)
    (hψ₁ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ₂ : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hM : ∀ x, ‖ψ'' x‖ ≤ M) (hA : ∀ x, ‖ψ x‖ ≤ A) :
    ∀ᶠ l : ℝ in atTop, ∀ (W : ℝ) (a b : ℤ) (U V : ℕ),
      Real.exp (l^κ) ≤ W → Real.log W ≤ H*l^τ →
      (U:ℝ)*(V:ℝ) ≤ G*W → ((max U V:ℕ):ℝ) ≤ G*W^(1-γ) →
      (∀ i ∈ ibox a U ×ˢ ibox b V, ∀ j ∈ ibox a U ×ˢ ibox b V,
        |(det i j : ℝ)| ≤ P*W) →
      ∀ (B₁ B₂ : Finset ℤ) (f g : (ℤ × ℤ) → ℤ → ℂ),
        (∀ b ∈ B₁, ∀ a ∈ B₂, ψ (((b-a:ℤ):ℝ)/W)=1) →
        ‖∑ i ∈ ibox a U ×ˢ ibox b V, ∑ j ∈ ibox a U ×ˢ ibox b V,
          ∑ b ∈ B₁, ∑ a ∈ B₂, conj (f i b)*g j a*
            entry (majorSet W (l^A₀)) (fun z => ψ ((z:ℝ)/W)) (det i j) b a‖ ≤
          ((2+H)*scaleCoeff M A (2*(R+P+4)+3) G/2) * W * l^(τ-A₀) *
            ((∑ i ∈ ibox a U ×ˢ ibox b V, ∑ b ∈ B₁, ‖f i b‖^2)+
              (∑ j ∈ ibox a U ×ˢ ibox b V, ∑ a ∈ B₂, ‖g j a‖^2)) := by
  have hM0 := (norm_nonneg _).trans (hM 0)
  have hA0 := (norm_nonneg _).trans (hA 0)
  have hC0 : 0 ≤ 2*(R+P+4)+3 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_fibreBudget_log_saving hκ hτ hγ hA₀ hM0 hA0 hC0 hG hH] with
    l hl hsc W a b U V hW hlog hprod hside hdet B₁ B₂ f g hψ
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have h1W : 1 ≤ W := (Real.one_le_exp (by positivity)).trans hW
  have hD : 1 ≤ l^A₀ := Real.one_le_rpow hl hA₀
  refine (c4_signed_comparison h1W hD hR hP hz hψ₁ hψ₂ hM hA a b U V B₁ B₂ f g hψ hdet).trans ?_
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hsc hW hlog hprod hside) (show (0:ℝ) ≤ 2 by norm_num))
    (by positivity)).trans_eq (by ring)


end SmoothPred.C4Cyclic

end


section
namespace SmoothPred.CResidual.C4
open Finset Filter Real L5Kernel C4Cyclic
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {ι κ α β : Type*}


def pad (S : Finset ι) (e : ι → α) (f : ι → ℂ) (a : α) : ℂ :=
  ∑ i ∈ S, if e i = a then f i else 0

theorem pad_sum {S : Finset ι} {E : Finset α} {e : ι → α}
    (he : Set.MapsTo e S E) (hi : Set.InjOn e S)
    (f : ι → ℂ) {R : Type*} [AddCommMonoid R] (F : α → ℂ → R)
    (hF : ∀ a, F a 0 = 0) :
    (∑ a ∈ E, F a (pad S e f a)) = ∑ i ∈ S, F (e i) (f i) := by
  classical
  have hs : S.image e ⊆ E := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact he hi
  rw [← sum_subset hs (fun a _ ha => ?_), sum_image hi]
  · refine sum_congr rfl fun i hi' => ?_
    congr 1
    unfold pad
    rw [sum_eq_single_of_mem i hi']
    · simp
    · intro j hj hji
      exact ite_eq_right (fun heq => hji (hi hj hi' heq))
  · have h0 : pad S e f a = 0 := sum_eq_zero fun i hi' =>
      ite_eq_right (fun heq => ha (mem_image.mpr ⟨i, hi', heq⟩))
    rw [h0, hF]

theorem pad_energy {S : Finset ι} {E : Finset α} {e : ι → α}
    (he : Set.MapsTo e S E) (hi : Set.InjOn e S) (f : ι → ℂ) :
    (∑ a ∈ E, ‖pad S e f a‖^2) = ∑ i ∈ S, ‖f i‖^2 :=
  pad_sum he hi f (fun _ z => ‖z‖^2) (by simp)

theorem pad_pair {S : Finset ι} {T : Finset κ} {E : Finset α} {F : Finset β}
    {e : ι → α} {e' : κ → β}
    (he : Set.MapsTo e S E) (hi : Set.InjOn e S)
    (he' : Set.MapsTo e' T F) (hi' : Set.InjOn e' T)
    (f : ι → ℂ) (g : κ → ℂ) (K : α → β → ℂ) :
    (∑ a ∈ E, ∑ b ∈ F, conj (pad S e f a) * pad T e' g b * K a b) =
    ∑ i ∈ S, ∑ j ∈ T, conj (f i) * g j * K (e i) (e' j) := by
  rw [pad_sum he hi f (fun a z => ∑ b ∈ F, conj z * pad T e' g b * K a b) (by simp)]
  refine sum_congr rfl fun i _ => ?_
  exact pad_sum he' hi' g (fun b z => conj (f i) * z * K (e i) b) (by simp)

def frame (u v z : ℤ × ℤ) : ℤ × ℤ := (u.1*z.1 + v.1*z.2, u.2*z.1 + v.2*z.2)

theorem frame_det (u v z w : ℤ × ℤ) :
    det (frame u v z) (frame u v w) = det u v * det z w := by
  unfold frame det
  ring

theorem frame_div {D : ℤ} {u v : ℤ × ℤ} (huv : det u v = D) (hD : D ≠ 0)
    (z w : ℤ × ℤ) : det (frame u v z) (frame u v w) / D = det z w := by
  rw [frame_det, huv, Int.mul_ediv_cancel_left _ hD]


end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.L5Box
noncomputable section

def plateau : ContDiffBump (0:ℝ) := ⟨4,8,by norm_num,by norm_num⟩

theorem plateau_even (x : ℝ) : plateau (-x) = plateau x := plateau.neg x
theorem plateau_one (x : ℝ) (hx : |x| ≤ 4) : plateau x=1 :=
  plateau.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,Real.dist_eq,plateau] using hx)
theorem plateau_zero (x : ℝ) (hx : 8 ≤ |x|) : plateau x=0 :=
  plateau.zero_of_le_dist (by simpa [Real.dist_eq,plateau] using hx)
theorem plateau_bound (x : ℝ) : ‖plateau x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg plateau.nonneg]
  exact plateau.le_one

open scoped ContDiff
theorem plateau_derivs :
    (∀ x, HasDerivAt (⇑plateau) (deriv (⇑plateau) x) x) ∧
    (∀ x, HasDerivAt (deriv (⇑plateau)) (deriv (deriv (⇑plateau)) x) x) ∧
    ∃ W : ℝ, (∀ x, ‖deriv (⇑plateau) x‖ ≤ W) ∧
      ∀ x, ‖deriv (deriv (⇑plateau)) x‖ ≤ W := by
  have hc : ContDiff ℝ ∞ (⇑plateau) := plateau.contDiff
  obtain ⟨h1,h1'⟩ := contDiff_infty_iff_deriv.mp hc
  obtain ⟨h2,h2'⟩ := contDiff_infty_iff_deriv.mp h1'
  obtain ⟨A,ha⟩ := plateau.hasCompactSupport.deriv.exists_bound_of_continuous h1'.continuous
  obtain ⟨B,hb⟩ := plateau.hasCompactSupport.deriv.deriv.exists_bound_of_continuous h2'.continuous
  exact ⟨fun x => (h1 x).hasDerivAt,fun x => (h2 x).hasDerivAt,
    max A B,fun x => (ha x).trans (le_max_left _ _),fun x => (hb x).trans (le_max_right _ _)⟩

end
end SmoothPred.L5Box

end


section
namespace SmoothPred.CResidual.C4
open Finset Filter Real L5Kernel C4Cyclic L5Box
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {ι κ : Type*}

abbrev Pos := ℤ × ℤ

def signed (W D : ℝ) (k b a : ℤ) : ℂ :=
  entry (majorSet W D) (fun z => plateau ((z:ℝ)/W)) k b a

def blockPair (S : Finset ι) (T : Finset κ) (f : ι → ℂ) (g : κ → ℂ)
    (p : ι → Pos) (q : κ → Pos) (b : ι → ℤ) (a : κ → ℤ)
    (d : ℤ) (W D : ℝ) : ℂ :=
  ∑ i ∈ S, ∑ j ∈ T, conj (f i)*g j*signed W D (det (p i) (q j)/d) (b i) (a j)

def indexed (p : ι → Pos) (b : ι → ℤ) := fun i => (p i,b i)

theorem encode_maps {S : Finset ι} {p : ι → Pos} {b : ι → ℤ}
    {R : Finset Pos} (h : ∀ i ∈ S, p i ∈ R) :
    Set.MapsTo (indexed p b) S ↑(R ×ˢ S.image b) := by
  intro i hi
  exact mem_product.mpr ⟨h i hi,mem_image_of_mem b (show i ∈ S from hi)⟩

theorem encode_inj {S : Finset ι} {p x : ι → Pos} {b : ι → ℤ} {u v : Pos}
    (h : ∀ i ∈ S, p i = frame u v (x i))
    (hi : Set.InjOn (indexed p b) S) : Set.InjOn (indexed x b) S := by
  intro i hi' j hj' he
  apply hi hi' hj'
  change (x i,b i)=(x j,b j) at he
  simp only [Prod.mk.injEq] at he
  simp [indexed,h i hi',h j hj',he.1,he.2]

theorem encode_energy {S : Finset ι} {p : ι → Pos} {b : ι → ℤ} {R : Finset Pos}
    (hm : ∀ i ∈ S, p i ∈ R) (hi : Set.InjOn (indexed p b) S) (f : ι → ℂ) :
    (∑ i ∈ R, ∑ j ∈ S.image b, ‖pad S (indexed p b) f (i,j)‖^2) =
    ∑ i ∈ S, ‖f i‖^2 := by
  simpa only [sum_product] using pad_energy (encode_maps (b:=b) hm) hi f

theorem encode_pair {S : Finset ι} {T : Finset κ} {p x : ι → Pos} {q y : κ → Pos}
    {b : ι → ℤ} {a : κ → ℤ} {u v : Pos} {d : ℤ} {R : Finset Pos}
    (huv : det u v = d) (hd : d ≠ 0)
    (hp : ∀ i ∈ S, p i = frame u v (x i)) (hq : ∀ j ∈ T, q j = frame u v (y j))
    (hx : ∀ i ∈ S, x i ∈ R) (hy : ∀ j ∈ T, y j ∈ R)
    (hi : Set.InjOn (indexed p b) S) (hj : Set.InjOn (indexed q a) T)
    (f : ι → ℂ) (g : κ → ℂ) (W D : ℝ) :
    (∑ i ∈ R, ∑ j ∈ R, ∑ k ∈ S.image b, ∑ l ∈ T.image a,
      conj (pad S (indexed x b) f (i,k)) * pad T (indexed y a) g (j,l) *
      signed W D (det i j) k l) = blockPair S T f g p q b a d W D := by
  have h := pad_pair (encode_maps (b:=b) hx) (encode_inj hp hi) (encode_maps (b:=a) hy) (encode_inj hq hj)
    f g (fun z w => signed W D (det z.1 w.1) z.2 w.2)
  simp only [sum_product] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact sum_congr rfl fun i _ => sum_comm
  · refine sum_congr rfl fun i hi' => sum_congr rfl fun j hj' => ?_
    rw [hp i hi', hq j hj', frame_div huv hd]
    rfl

theorem on_plateau {W : ℝ} (hw : 0 < W) {b a : ℤ}
    (hb : W ≤ (b:ℝ) ∧ (b:ℝ) ≤ 4*W) (ha : W ≤ (a:ℝ) ∧ (a:ℝ) ≤ 4*W) :
    plateau (((b-a:ℤ):ℝ)/W)=1 := by
  apply plateau_one
  rw [abs_div,abs_of_pos hw,div_le_iff₀ hw,Int.cast_sub]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Filter Real L5Kernel C4Cyclic L5Box
open scoped BigOperators ComplexConjugate Classical
noncomputable section

def width (r : ℝ) : ℕ := 2*⌊r⌋₊ + 1
def lower (r : ℝ) : ℤ := -(⌊r⌋₊:ℤ)
def window (r s : ℝ) := ibox (lower r) (width r) ×ˢ ibox (lower s) (width s)

theorem in_width {r : ℝ} (hr : 0 ≤ r) {n : ℤ} :
    n ∈ ibox (lower r) (width r) ↔ |(n:ℝ)| ≤ r := by
  have hn : |(n:ℝ)| = (n.natAbs:ℝ) := by simp
  rw [hn,← Nat.le_floor_iff hr,mem_ibox]
  unfold lower width
  omega

theorem in_window {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {z : Pos} :
    z ∈ window r s ↔ |(z.1:ℝ)| ≤ r ∧ |(z.2:ℝ)| ≤ s := by
  rw [window,mem_product,in_width hr,in_width hs]

structure Shape (W G r s : ℝ) : Prop where
  hW : 1 ≤ W
  hG : 0 ≤ G
  hr : 0 ≤ r
  hs : 0 ≤ s
  area : r*s ≤ G*W
  side : max r s ≤ G*W^((9:ℝ)/10)

theorem width_le {r : ℝ} (hr : 0 ≤ r) : (width r : ℝ) ≤ 2*r+1 := by
  unfold width
  push_cast
  linarith only [Nat.floor_le hr]

variable {W G r s : ℝ}

theorem Shape.widths (h : Shape W G r s) :
    (width r:ℝ)*(width s:ℝ) ≤ (8*G+1)*W ∧
    ((max (width r) (width s):ℕ):ℝ) ≤ (8*G+1)*W^(1-(1:ℝ)/10) := by
  have hW := h.hW
  have hG := h.hG
  have hw : 0 < W := by linarith
  have hq : W^((9:ℝ)/10) ≤ W :=
    (Real.rpow_le_rpow_of_exponent_le hW (by norm_num : (9:ℝ)/10 ≤ 1)).trans_eq (Real.rpow_one _)
  have hq' : 1 ≤ W^((9:ℝ)/10) := Real.one_le_rpow hW (by norm_num)
  have h₁ := (le_max_left _ _).trans h.side
  have h₂ := (le_max_right _ _).trans h.side
  have h₃ := mul_le_mul_of_nonneg_left hq hG
  constructor
  · refine (mul_le_mul (width_le h.hr) (width_le h.hs) (by positivity)
      (by have := h.hr; positivity)).trans ?_
    linarith only [h.area,h₁,h₂,h₃,hW]
  · rw [Nat.cast_max,show 1-(1:ℝ)/10=9/10 by norm_num,max_le_iff]
    have h₄ := mul_nonneg hG (zero_le_one.trans hq')
    constructor
    · linarith only [width_le h.hr,h₁,hq',h₄]
    · linarith only [width_le h.hs,h₂,hq',h₄]

theorem Shape.det_bound (h : Shape W G r s) (i : Pos) (hi : i ∈ window r s)
    (j : Pos) (hj : j ∈ window r s) :
    |(det i j : ℝ)| ≤ 2*G*W := by
  obtain ⟨hi₁,hi₂⟩ := (in_window h.hr h.hs).mp hi
  obtain ⟨hj₁,hj₂⟩ := (in_window h.hr h.hs).mp hj
  unfold det
  push_cast
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hx := mul_le_mul hi₁ hj₂ (abs_nonneg _) h.hr
  have hy := mul_le_mul hj₁ hi₂ (abs_nonneg _) h.hr
  linarith only [hx,hy,h.area]

def Placed (u v z : Pos) (r s : ℝ) : Prop :=
  ∃ t : Pos, z = frame u v t ∧ |(t.1:ℝ)| ≤ r ∧ |(t.2:ℝ)| ≤ s

theorem locate {ι : Type*} {S : Finset ι} {p : ι → Pos} {u v : Pos}
    (h : Shape W G r s) (hp : ∀ i ∈ S, Placed u v (p i) r s) :
    ∃ x : ι → Pos, (∀ i ∈ S, p i = frame u v (x i)) ∧ (∀ i ∈ S, x i ∈ window r s) := by
  unfold Placed at hp
  choose! x h₁ h₂ h₃ using hp
  exact ⟨x,h₁,fun i hi => (in_window h.hr h.hs).mpr ⟨h₂ i hi,h₃ i hi⟩⟩


end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.V5
open Real SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open SmoothPred.CResidual.C4 SmoothPred.TransitionMarkFibre.MarkBox
noncomputable section

set_option maxHeartbeats 1000000 in
def timesPoint (D : ℤ) (w : Point) : Point := (D*w.1,D*w.2)

set_option maxHeartbeats 1000000 in
theorem tau_place_linear (ρ : ℝ) (z w p : Point) :
    tau ρ (place z w p) = tau ρ z*(p.1:ℝ)+tau ρ w*(p.2:ℝ) := by
  simp only [tau,place,Int.cast_add,Int.cast_mul]
  ring

set_option maxHeartbeats 1000000 in
theorem shared_cross {z w : Point} (hw : unitRow z w) (D : ℤ) :
    crossV z (timesPoint D w) = D := by
  unfold unitRow at hw
  unfold crossV timesPoint
  dsimp only
  linear_combination D*hw

set_option maxHeartbeats 1000000 in
theorem shared_tau (ρ : ℝ) (z w p : Point) (D : ℤ) (hz : 0 < tau ρ z) :
    tau ρ (place z (timesPoint D w) p)/tau ρ z =
      latX ((D:ℝ)*(tau ρ w/tau ρ z)) p := by
  rw [tau_place_linear]
  have hz' : (z.1:ℝ)+ρ*z.2 ≠ 0 := hz.ne'
  simp only [latX, tau,timesPoint,Int.cast_mul]
  field_simp [hz']
  <;> ring

set_option maxHeartbeats 1000000 in
theorem place_compose (z w a b p : Point) :
    place z w (place a b p) = place (place z w a) (place z w b) p := by
  apply Prod.ext <;> simp only [place] <;> ring

set_option maxHeartbeats 1000000 in
theorem shared_coords {z w p : Point} (hw : unitRow z w) {D : ℤ}
    (hdiv : D ∣ crossV z p) :
    ∃ a : Point, p = place z (timesPoint D w) a ∧ crossV z p = D*a.2 := by
  obtain ⟨j,hj⟩ := hdiv
  refine ⟨((extract z w p).1,j),?_ ,hj⟩
  calc
    p = place z w (extract z w p) := (place_extract hw _).symm
    _ = _ := by
      have he : (extract z w p).2 = D*j := hj
      unfold place timesPoint
      simp only [Prod.mk.injEq,he]
      constructor <;> ring

set_option maxHeartbeats 1000000 in
private theorem rect_shape {σ B Z : ℝ} (R : RectBasis σ B) (hB : 1 ≤ B) (hZ : 1 ≤ Z) :
    Shape B (12*Z^2) (6*Z*R.A1) (2*Z*R.A2) := by
  have hB0 : 0 < B := by linarith
  have ha : 0 ≤ R.A1 := (by positivity : (0:ℝ)≤B^((1:ℝ)/10)).trans R.lo1
  have hb : 0 ≤ R.A2 := (by positivity : (0:ℝ)≤B^((1:ℝ)/10)).trans R.lo2
  refine ⟨hB,by positivity,by positivity,by positivity,?_,?_⟩
  · exact le_of_eq (by nlinarith only [congrArg (fun t : ℝ => 12*Z^2*t) R.area])
  · rw [max_le_iff]
    have hs : sqrt B ≤ B^((9:ℝ)/10) := by
      rw [sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_le hB (by norm_num)
    have h1 : 6*Z ≤ 12*Z^2 := by nlinarith
    have h2 : 4*Z ≤ 12*Z^2 := by nlinarith
    constructor
    · apply (mul_le_mul_of_nonneg_left
        (R.hi1.trans (rpow_le_rpow_of_exponent_le hB (show (4:ℝ)/5≤9/10 by norm_num))) (by positivity)).trans
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    · refine (mul_le_mul_of_nonneg_left R.hi2 (by positivity : 0≤2*Z)).trans ?_
      calc
        2*Z*(2*sqrt B) = 4*Z*sqrt B := by ring
        _ ≤ _ := mul_le_mul h2 hs (by positivity) (by positivity)





set_option maxHeartbeats 1000000 in
theorem c4_physical_box {B Z ρ : ℝ} {D : ℤ} {z w : Point}
    (hB : 32 ≤ B) (hZ : 1 ≤ Z) (hD : 0 < D) (hw : unitRow z w)
    (hz : 0 < tau ρ z) (hgood : GoodSlope ((D:ℝ)*(tau ρ w/tau ρ z)) B) :
    ∃ (u v : Point) (r s : ℝ),
      L5Kernel.det u v = D ∧ Shape B (12*Z^2) r s ∧
      (∀ p : Point, D ∣ crossV z p →
        |(crossV z p:ℝ)| ≤ (D:ℝ)*B*Z → |tau ρ p/tau ρ z| ≤ Z → Placed u v p r s) ∧
      (∃ a b : ℝ, |a| ≤ 6*Z ∧ |b| ≤ 6*Z ∧ ∀ t : Point,
        tau ρ (frame u v t)/tau ρ z = a*((t.1:ℝ)/r)+b*((t.2:ℝ)/s)) := by
  let σ := (D:ℝ)*(tau ρ w/tau ρ z)
  obtain ⟨R⟩ := exists_rectBasis σ B hB hgood
  let W := timesPoint D w
  let u := place z W R.a
  let v := place z W R.b
  let r := 6*Z*R.A1
  let s := 2*Z*R.A2
  have hB0 : 0<B := by linarith
  have ha : 0 < R.A1 := (rpow_pos_of_pos hB0 _).trans_le R.lo1
  have hb : 0 < R.A2 := (rpow_pos_of_pos hB0 _).trans_le R.lo2
  have hZ0 : 0 < Z := by linarith
  refine ⟨u,v,r,s,?_,rect_shape R (by linarith) hZ,?_,?_⟩
  · change L5Kernel.det (frame z W R.a) (frame z W R.b) = D
    rw [frame_det,show L5Kernel.det z W = D from shared_cross hw D,
      show L5Kernel.det R.a R.b = 1 from R.unit,mul_one]
  · intro p hdiv hdet hhor
    obtain ⟨a,he,hj⟩ := shared_coords hw hdiv
    have hposD : (0:ℝ) < D := Int.cast_pos.mpr hD
    have hX : |latX σ a| ≤ Z := by rwa [he,shared_tau ρ z w a D hz] at hhor
    have hY : |latY B a| ≤ Z := by
      rw [latY,abs_div,abs_of_pos hB0]
      apply (div_le_iff₀ hB0).mpr
      have hj' : (crossV z p:ℝ) = (D:ℝ)*(a.2:ℝ) := by exact_mod_cast hj
      rw [hj',abs_mul,abs_of_pos hposD,mul_assoc] at hdet
      exact (le_of_mul_le_mul_left hdet hposD).trans_eq (mul_comm _ _)
    obtain ⟨t,ht,ht₁,ht₂⟩ := R.coordinates hB0 a (max_le hX hY)
    refine ⟨t,?_,ht₁,ht₂⟩
    change p = place u v t
    rw [he,ht,place_compose]
  · obtain ⟨a,b,ha',hb',hlin⟩ := R.linear_form hB0
    refine ⟨6*Z*a,2*Z*b,?_,?_,?_⟩
    · rw [abs_mul,abs_of_nonneg (by positivity : 0≤6*Z)]
      exact mul_le_of_le_one_right (by positivity) ha'
    · rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Z)]
      exact (mul_le_mul_of_nonneg_left hb' (by positivity)).trans_eq (by ring)
    · intro t
      change tau ρ (place (place z W R.a) (place z W R.b) t)/tau ρ z = _
      rw [← place_compose,shared_tau ρ z w (place R.a R.b t) D hz,hlin]
      dsimp [r,s]
      field_simp


end
end SmoothPred.V5

end


section
open Finset Set
open scoped ENNReal
noncomputable section
namespace SmoothPred.V2.PhaseBV




def windowWitnesses (A B m eps : ℝ) : Finset ℤ :=
  let R := (|A|+|B|)/m+eps
  Finset.Icc ⌈-R⌉ ⌊R⌋

theorem fraction_abs_bound {A B C D m r : ℝ} (hm:0 < m) (hτ:m≤C+D*r)
    (hr:r ∈ Set.Icc (0:ℝ) 1) :
    |fracLine A B C D r| ≤ (|A|+|B|)/m := by
  have hD := hm.trans_le hτ
  unfold fracLine
  rw [abs_div,abs_of_pos hD]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) hm hτ).trans ?_
  apply div_le_div_of_nonneg_right _ hm.le
  exact (abs_add_le _ _).trans (by
    rw [abs_mul,abs_of_nonneg hr.1]
    have := mul_le_mul_of_nonneg_left hr.2 (abs_nonneg B)
    linarith)

theorem windowWitnesses_iff {A B C D m eps r : ℝ} (hm:0 < m) (hτ:m≤C+D*r)
    (hr:r ∈ Set.Icc (0:ℝ) 1) (strict:Bool) :
    rhoWindow (windowWitnesses A B m eps) A B C D eps strict r = true ↔
      ∃ k:ℤ, if strict then |fracLine A B C D r-(k:ℝ)|<eps
        else |fracLine A B C D r-(k:ℝ)|≤eps := by
  rw [rhoWindow_iff (hm.trans_le hτ)]
  constructor
  · rintro ⟨k,_,hk⟩
    exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    have hkle : |fracLine A B C D r-(k:ℝ)|≤eps := by
      cases strict
      · exact hk
      · exact le_of_lt hk
    have hsum : |(k:ℝ)| ≤ (|A|+|B|)/m+eps := by
      calc
        _ = |fracLine A B C D r-(fracLine A B C D r-(k:ℝ))| := by ring_nf
        _ ≤ |fracLine A B C D r-0|+|0-(fracLine A B C D r-(k:ℝ))| := abs_sub_le _ _ _
        _ = |fracLine A B C D r|+|fracLine A B C D r-(k:ℝ)| := by
          rw [sub_zero,zero_sub,abs_neg]
        _ ≤ _ := add_le_add (fraction_abs_bound hm hτ hr) hkle
    have hkr := abs_le.mp hsum
    refine ⟨k, ?_, hk⟩
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hkr.1,Int.le_floor.mpr hkr.2⟩

theorem witness_card_le {A B m eps : ℝ} (hm : 0 < m) (heps : 0≤eps) :
    ((windowWitnesses A B m eps).card : ℝ) ≤ 2*((|A|+|B|)/m+eps)+1 := by
  let R := (|A|+|B|)/m+eps
  have hR : 0≤R := by dsimp [R]; positivity
  have hf := Int.floor_le R
  have hc := Int.le_ceil (-R)
  have hj : (⌈-R⌉:ℤ) ≤ ⌊R⌋ := by
    exact (Int.ceil_le.mpr (show -R ≤ ((0:ℤ):ℝ) by norm_num; linarith)).trans
      (Int.le_floor.mpr (show ((0:ℤ):ℝ) ≤ R by exact_mod_cast hR))
  change ((Finset.Icc ⌈-R⌉ ⌊R⌋ : Finset ℤ).card : ℝ)≤2*R+1
  rw [Int.card_Icc]
  have hnonneg : 0 ≤ ⌊R⌋ + 1 - ⌈-R⌉ := by omega
  rw [←Int.cast_natCast,Int.toNat_of_nonneg hnonneg]
  push_cast
  linarith

theorem actual_witness_variation {A B C D m eps : ℝ} (hm : 0 < m) (heps : 0≤eps) (strict:Bool) :
    eVariationOn (fun r => bitReal (rhoWindow (windowWitnesses A B m eps) A B C D eps strict r))
      (Icc 0 1) ≤ ENNReal.ofReal (4*((|A|+|B|)/m+eps)+2) := by
  refine (rhoWindow_variation _ _ _ _ _ _ _).trans ?_
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  linarith [witness_card_le (A:=A) (B:=B) hm heps]




end SmoothPred.V2.PhaseBV
end

end


section
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

theorem measurable_decision {α : Type*} [MeasurableSpace α] {P : α → Prop}
    [DecidablePred P] (hP : MeasurableSet {x | P x}) :
    Measurable (fun x => decide (P x)) := by
  have he : (fun x => decide (P x)) = (fun x => if P x then true else false) := by
    funext x
    split <;> simp_all
  rw [he]
  exact Measurable.ite hP measurable_const measurable_const

theorem measurable_fin_aggregate {α : Type*} [MeasurableSpace α] {ι : Type*}
    [Finite ι] (T : ι → α → Bool) (combine : (ι → Bool) → Bool)
    (hT : ∀ i, Measurable (T i)) : Measurable (fun x => combine (fun i => T i x)) := by
  exact (measurable_of_finite combine).comp (Measurable.of_eval hT)

theorem rhoThreshold_measurable (A B : ℝ) (strict : Bool) :
    Measurable (rhoThreshold A B strict) := by
  cases strict
  · exact measurable_decision (measurableSet_le (by fun_prop) measurable_const)
  · exact measurable_decision (measurableSet_lt (by fun_prop) measurable_const)

theorem rhoWindow_measurable (I : Finset ℤ) (A B C D eps : ℝ) (strict : Bool) :
    Measurable (rhoWindow I A B C D eps strict) := by
  classical
  let T (i : I × Bool) := rhoWindowTest A B C D eps strict (i.1,i.2)
  let Boo (a : I × Bool → Bool) := decide (∃ i : I, a (i,true)=true ∧ a (i,false)=true)
  have h (i : I × Bool) : Measurable (T i) := by
    rcases i with ⟨i,z⟩
    cases z <;> apply rhoThreshold_measurable
  have he : rhoWindow I A B C D eps strict = fun x => Boo (fun i => T i x) := by
    funext x
    unfold rhoWindow Boo T
    apply Bool.eq_iff_iff.mpr
    simp [Subtype.exists, and_left_comm]
  rw [he]
  exact measurable_fin_aggregate T Boo h

theorem rootAngle_measurable (J : Finset ℕ) (a b c d wt : ℕ → ℝ) (W p : ℝ) :
    Measurable (fun z : ℝ × ℝ × ℝ => rootAngle J a b c d wt W p z.1 z.2.1 z.2.2) := by
  unfold rootAngle
  refine Finset.measurable_sum _ fun j _ => ?_
  unfold rootProduct shearTau
  fun_prop

theorem signedRootAngle_measurable (J : Finset ℕ) (a b G : ℕ → ℝ) (W p : ℝ) :
    Measurable (fun z : ℝ × ℝ × ℝ => signedRootAngle J a b G W p z.1 z.2.1 z.2.2) := by
  unfold signedRootAngle
  exact (rootAngle_measurable _ _ _ _ _ _ _ _).sub (rootAngle_measurable _ _ _ _ _ _ _ _)

theorem phase_on_measurable {α : Type*} [MeasurableSpace α] {a : α → ℝ}
    (ha : Measurable a) (p q : ℝ) : Measurable (fun x => phase p q (a x)) := by
  unfold phase
  fun_prop

def rawRootGate (K : Finset ℕ) (a b : ℕ → ℝ)
    (W loX hiX loY hiY loTau hiTau : ℝ) (extraRho : ℝ → Bool)
    (s t r : ℝ) : Bool := by
  classical
  exact decide (extraRho r=true ∧ ∀ j ∈ K,
    sx (a j) (b j) r s ∈ Icc loX hiX ∧ sy W t (a j) (b j) r s ∈ Icc loY hiY ∧
    shearTau (a j) (b j) r ∈ Icc loTau hiTau)

theorem rawRootGate_measurable (K : Finset ℕ) (a b : ℕ → ℝ)
    (W loX hiX loY hiY loTau hiTau : ℝ) (extraRho : ℝ → Bool)
    (he : Measurable extraRho) :
    Measurable (fun z : ℝ × ℝ × ℝ =>
      rawRootGate K a b W loX hiX loY hiY loTau hiTau extraRho z.1 z.2.1 z.2.2) := by
  classical
  unfold rawRootGate
  apply measurable_decision
  have hr : Measurable (fun z : ℝ × ℝ × ℝ => z.2.2) :=
    measurable_snd.comp measurable_snd
  let P j : Set (ℝ × ℝ × ℝ) := {z | sx (a j) (b j) z.2.2 z.1 ∈ Icc loX hiX ∧
    sy W z.2.1 (a j) (b j) z.2.2 z.1 ∈ Icc loY hiY ∧
    shearTau (a j) (b j) z.2.2 ∈ Icc loTau hiTau}
  have hP (j : ℕ) : MeasurableSet (P j) := by
    have hX : Measurable (fun z : ℝ × ℝ × ℝ => sx (a j) (b j) z.2.2 z.1) := by
      unfold sx shearTau
      fun_prop
    have hY : Measurable (fun z : ℝ × ℝ × ℝ => sy W z.2.1 (a j) (b j) z.2.2 z.1) := by
      unfold sy shearTau
      fun_prop
    have hT : Measurable (fun z : ℝ × ℝ × ℝ => shearTau (a j) (b j) z.2.2) := by
      unfold shearTau
      fun_prop
    exact (hX measurableSet_Icc).inter ((hY measurableSet_Icc).inter (hT measurableSet_Icc))
  have hset : {z : ℝ × ℝ × ℝ | extraRho z.2.2=true ∧ ∀ j ∈ K, z ∈ P j} =
      (fun z : ℝ × ℝ × ℝ => extraRho z.2.2) ⁻¹' {true} ∩ ⋂ j : K, P j := by
    ext z
    simp [Subtype.forall]
  change MeasurableSet {z : ℝ × ℝ × ℝ | extraRho z.2.2=true ∧ ∀ j ∈ K, z∈P j}
  rw [hset]
  exact ((he.comp hr) (measurableSet_singleton true)).inter
    (MeasurableSet.iInter fun j : K => hP j)

def rawRootF (K J : Finset ℕ) (a b G : ℕ → ℝ)
    (W p loX hiX loY hiY loTau hiTau : ℝ) (extraRho : ℝ → Bool) (s t r : ℝ) : ℂ :=
  if rawRootGate K a b W loX hiX loY hiY loTau hiTau extraRho s t r then
    phase 1 0 (signedRootAngle J a b G W p s t r) else 0

theorem rawRootF_measurable (K J : Finset ℕ) (a b G : ℕ → ℝ)
    (W p loX hiX loY hiY loTau hiTau : ℝ) (extraRho : ℝ → Bool) (he : Measurable extraRho) :
    Measurable (fun z : ℝ × ℝ × ℝ =>
      rawRootF K J a b G W p loX hiX loY hiY loTau hiTau extraRho z.1 z.2.1 z.2.2) := by
  unfold rawRootF
  exact Measurable.ite (rawRootGate_measurable K a b _ _ _ _ _ _ _ _ he
    (measurableSet_singleton true)) (phase_on_measurable (signedRootAngle_measurable _ _ _ _ _ _) 1 0)
      measurable_const

theorem rawRootF_norm (K J : Finset ℕ) (a b G : ℕ → ℝ)
    (W p loX hiX loY hiY loTau hiTau : ℝ) (extraRho : ℝ → Bool) (s t r : ℝ) :
    ‖rawRootF K J a b G W p loX hiX loY hiY loTau hiTau extraRho s t r‖≤1 := by
  unfold rawRootF
  split <;> simp [phase_norm]




end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

theorem four_tests_iff (K : Finset ℕ) (a b : ℕ → ℝ)
    (W t r loX hiX loY hiY s : ℝ) :
    (∀ i ∈ K ×ˢ (Finset.univ : Finset (Bool × Bool)),
       sTest a b W t r loX hiX loY hiY i s = true) ↔
    ∀ j ∈ K, sx (a j) (b j) r s ∈ Icc loX hiX ∧
      sy W t (a j) (b j) r s ∈ Icc loY hiY := by
  constructor
  · intro h j hj
    have H (u v : Bool) := h (j,u,v) (Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩)
    simp only [Set.mem_Icc]
    exact ⟨⟨by simpa [sTest] using H false true, by simpa [sTest] using H false false⟩,
      ⟨by simpa [sTest] using H true true, by simpa [sTest] using H true false⟩⟩
  · rintro h ⟨j,u,v⟩ hmem
    have hbox := h j (Finset.mem_product.mp hmem).1
    cases u <;> cases v
    · simpa [sTest] using hbox.1.2
    · simpa [sTest] using hbox.1.1
    · simpa [sTest] using hbox.2.2
    · simpa [sTest] using hbox.2.1

def goodFixed (K : Finset ℕ) (a b : ℕ → ℝ) (loTau hiTau r : ℝ)
    (extraRho : ℝ → Bool) : Bool := by
  classical
  exact decide (extraRho r=true ∧ ∀ j ∈ K, shearTau (a j) (b j) r ∈ Icc loTau hiTau)

theorem rawRootF_s_eq (K J : Finset ℕ) (a b G : ℕ → ℝ)
    (W p loX hiX loY hiY loTau hiTau : ℝ) (extraRho : ℝ → Bool) (t r : ℝ) :
    (fun s => rawRootF K J a b G W p loX hiX loY hiY loTau hiTau extraRho s t r) =
      sRootF K J a b G W p t r loX hiX loY hiY
        (goodFixed K a b loTau hiTau r extraRho) := by
  funext s
  unfold rawRootF sRootF
  have h : rawRootGate K a b W loX hiX loY hiY loTau hiTau extraRho s t r =
      allTests (K ×ˢ (Finset.univ : Finset (Bool × Bool)))
        (sTest a b W t r loX hiX loY hiY) (goodFixed K a b loTau hiTau r extraRho) s := by
    apply Bool.eq_iff_iff.mpr
    simp only [rawRootGate,allTests,goodFixed,decide_eq_true_eq,four_tests_iff]
    constructor
    · rintro ⟨hE,hbox⟩
      exact ⟨⟨hE,fun j hj => (hbox j hj).2.2⟩,
        fun j hj => ⟨(hbox j hj).1,(hbox j hj).2.1⟩⟩
    · rintro ⟨⟨hE,hτ⟩,hbox⟩
      exact ⟨hE,fun j hj => ⟨(hbox j hj).1,(hbox j hj).2,hτ j hj⟩⟩
  rw [h]

theorem signedRootAngle_t (J : Finset ℕ) (a b G : ℕ → ℝ) (W p s t r : ℝ) :
    signedRootAngle J a b G W p s t r =
      p * pathTheta J (fun j => sx (a j) (b j) r s)
        (fun j => shearTau (a j) (b j) r) (fun j => b j/(W*s)) G t := by
  unfold signedRootAngle rootAngle pathTheta
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold rootProduct sx
  rw [div_eq_mul_inv,div_eq_mul_inv]
  ring

theorem rawRootF_t_eq (K J : Finset ℕ) (a b G : ℕ → ℝ)
    (W p loX hiX loY hiY loTau hiTau : ℝ) (extraRho : ℝ → Bool) (s r : ℝ) :
    (fun t => rawRootF K J a b G W p loX hiX loY hiY loTau hiTau extraRho s t r) =
      pathTSlice K J
        (extraRho r=true ∧ ∀ j ∈ K, sx (a j) (b j) r s ∈ Icc loX hiX ∧
           shearTau (a j) (b j) r ∈ Icc loTau hiTau)
        (fun j => sx (a j) (b j) r s) (fun j => shearTau (a j) (b j) r)
        (fun j => b j/(W*s)) G loY hiY p := by
  classical
  funext t
  unfold rawRootF rawRootGate pathTSlice
  rw [signedRootAngle_t,show phase 1 0 (p*pathTheta J (fun j => sx (a j) (b j) r s)
      (fun j => shearTau (a j) (b j) r) (fun j => b j/(W*s)) G t) =
      phase 0 (p*pathTheta J (fun j => sx (a j) (b j) r s) (fun j => shearTau (a j) (b j) r)
        (fun j => b j/(W*s)) G t) t by simp [phase]]
  have h :
      (extraRho r=true ∧ ∀ j ∈ K, sx (a j) (b j) r s ∈ Icc loX hiX ∧
        sy W t (a j) (b j) r s ∈ Icc loY hiY ∧
        shearTau (a j) (b j) r ∈ Icc loTau hiTau) ↔
      (extraRho r=true ∧ ∀ j ∈ K, sx (a j) (b j) r s ∈ Icc loX hiX ∧
           shearTau (a j) (b j) r ∈ Icc loTau hiTau) ∧
      (∀ j ∈ K, loY ≤ shearTau (a j) (b j) r*t+b j/(W*s) ∧
        shearTau (a j) (b j) r*t+b j/(W*s) ≤ hiY) := by
    simp only [sy,mul_comm t,Set.mem_Icc]
    constructor
    · rintro ⟨he,hj⟩
      exact ⟨⟨he,fun j hj' => ⟨(hj j hj').1,(hj j hj').2.2⟩⟩,fun j hj' => (hj j hj').2.1⟩
    · rintro ⟨⟨he,hxt⟩,hy⟩
      exact ⟨he,fun j hj => ⟨(hxt j hj).1,hy j hj,(hxt j hj).2⟩⟩
  simp only [decide_eq_true_eq,h]
  split <;> simp_all

theorem rawRootF_t_BV (K J : Finset ℕ) (hK : K.Nonempty) (a b G : ℕ → ℝ)
    (W p loX hiX loY hiY loTau hiTau : ℝ) (extraRho : ℝ → Bool) (s r l u : ℝ)
    (hlo : 0 < loTau) (hlu : l ≤ u) :
    eVariationOn (fun t => rawRootF K J a b G W p loX hiX loY hiY loTau hiTau extraRho s t r)
      (Icc l u) ≤ ENNReal.ofReal |p*thetaSlope J (fun j => sx (a j) (b j) r s)
        (fun j => shearTau (a j) (b j) r) G| * ENNReal.ofReal (u-l) + 2 := by
  classical
  rw [rawRootF_t_eq]
  let ok := extraRho r=true ∧ ∀ j ∈ K, sx (a j) (b j) r s ∈ Icc loX hiX ∧
    shearTau (a j) (b j) r ∈ Icc loTau hiTau
  by_cases h : ok
  · exact (pathTSlice_BV K J hK ok _ _ _ _ (fun j hj => hlo.trans_le (h.2 j hj).2.1)
      loY hiY p l u hlu).2.1
  · have hz :
        pathTSlice K J ok (fun j => sx (a j) (b j) r s) (fun j => shearTau (a j) (b j) r)
        (fun j => b j/(W*s)) G loY hiY p = fun _ => 0 := by
      funext t
      simp [pathTSlice,h]
    change eVariationOn (pathTSlice K J ok _ _ _ _ _ _ _) _ ≤ _
    have hv : eVariationOn (fun _ : ℝ => (0:ℂ)) (Icc l u) = 0 :=
      eVariationOn.constant_on (by rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩; rfl)
    rw [hz,hv]
    positivity




end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset
open scoped BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

theorem shearTau_abs {a b r H : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (ha : |a|≤H) (hb : |b|≤H) : |shearTau a b r|≤2*H := by
  unfold shearTau
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hr.1]
  have hprod := mul_le_mul_of_nonneg_right hb hr.1
  have hm := mul_le_mul_of_nonneg_left hr.2 ((abs_nonneg b).trans hb)
  linarith

theorem rootProduct_abs {W s t r a b c d H S T : ℝ}
    (hW : 1≤W) (hs : 1 ≤ s) (hS : s≤S) (hT : |t|≤T) (hr : r ∈ Icc (0:ℝ) 1)
    (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) (hd : |d|≤H) :
    |rootProduct W s t r a b c d| ≤ (4*S*T+2)*H^2 := by
  have hH : 0≤H := (abs_nonneg a).trans ha
  have hs0 := zero_lt_one.trans_le hs
  have hw0 := zero_lt_one.trans_le hW
  have hS0 : 0≤S := hs0.le.trans hS
  have hT0 : 0≤T := (abs_nonneg t).trans hT
  rw [rootProduct_cancel hs0.ne']
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hs0.le,abs_div,abs_of_nonneg hw0.le]
  have hτ := shearTau_abs hr ha hb
  have hτ' := shearTau_abs hr hc hd
  have hdiv : |d|/W≤H := by
    exact ((div_le_div_of_nonneg_left (abs_nonneg d) zero_lt_one hW).trans (by simpa))
  have h1 : s*|t| *|shearTau a b r| *|shearTau c d r|≤S*T*(2*H)*(2*H) := by
    gcongr
  have h2 : |shearTau a b r| *(|d|/W)≤(2*H)*H := by
    gcongr
  nlinarith [h1,h2]

def angleMagnitude (J : Finset ℕ) (p H S T : ℝ) : ℝ :=
  2*(J.card:ℝ)*|p| *((4*S*T+2)*H^2)

theorem signed_angle_abs (J : Finset ℕ) (a b G : ℕ → ℝ) {W p s t r H S T : ℝ}
    (hW : 1≤W) (hs : 1 ≤ s) (hS : s≤S) (hT : |t|≤T) (hr : r ∈ Icc (0:ℝ) 1)
    (ha : ∀ j ∈ J, |a j|≤H ∧ |a (j+1)|≤H)
    (hb : ∀ j ∈ J, |b j|≤H ∧ |b (j+1)|≤H)
    (hG : ∀ j ∈ J, 1≤|G j| ∧ 1≤|G (j+1)|) :
    |signedRootAngle J a b G W p s t r| ≤ angleMagnitude J p H S T := by
  have hS0 : 0≤S := zero_le_one.trans (hs.trans hS)
  have hT0 : 0≤T := (abs_nonneg t).trans hT
  let C := |p| *((4*S*T+2)*H^2)
  have hC : 0≤C := by dsimp [C]; positivity
  have hterm {j : ℕ} (hj : j ∈ J) :
      |p*(G j)⁻¹*rootProduct W s t r (a j) (b j) (a (j+1)) (b (j+1))|≤C ∧
      |p*(G (j+1))⁻¹*rootProduct W s t r (a (j+1)) (b (j+1)) (a j) (b j)|≤C := by
    have hd (z : ℝ) (hz : 1≤|z|) : |z⁻¹|≤1 := by
      rw [abs_inv,inv_eq_one_div]
      exact (div_le_div_of_nonneg_left (by norm_num) zero_lt_one hz).trans (by simp)
    have e₁ := rootProduct_abs hW hs hS hT hr (ha j hj).1 (hb j hj).1 (ha j hj).2 (hb j hj).2
    have e₂ := rootProduct_abs hW hs hS hT hr (ha j hj).2 (hb j hj).2 (ha j hj).1 (hb j hj).1
    have hd₁ := hd _ (hG j hj).1
    have hd₂ := hd _ (hG j hj).2
    constructor
    · rw [abs_mul,abs_mul,show C=|p| *1*((4*S*T+2)*H^2) by simp [C]]
      gcongr
    · rw [abs_mul,abs_mul,show C=|p| *1*((4*S*T+2)*H^2) by simp [C]]
      gcongr
  unfold signedRootAngle rootAngle
  rw [←Finset.sum_sub_distrib]
  calc
    |∑ j ∈ J, _| ≤ ∑ j ∈ J, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ J, (C+C) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := hterm hj
      exact (abs_sub _ _).trans (add_le_add h.1 h.2)
    _ = _ := by simp [angleMagnitude,C]; ring

theorem affine_slope_from_samples {A B M : ℝ} (h₁ : |A*1+B|≤M) (h₂ : |A*2+B|≤M) :
    |A|≤2*M := by
  calc
    _=|(A*2+B)-(A*1+B)| := by ring_nf
    _≤|A*2+B|+|A*1+B| := abs_sub _ _
    _≤_ := by linarith

theorem quadratic_variation_from_samples {A B C M : ℝ}
    (h₀ : |quadratic A B C 0|≤M) (h₁ : |quadratic A B C 1|≤M)
    (hhalf : |quadratic A B C (1/2)|≤M) :
    2*|A|+|B|≤26*M := by
  have hA : |A|≤8*M := by
    have he : A=2*(quadratic A B C 1+quadratic A B C 0-2*quadratic A B C (1/2)) := by
      unfold quadratic
      ring
    rw [he,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have hu := abs_sub (quadratic A B C 1+quadratic A B C 0) (2*quadratic A B C (1/2))
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hu
    linarith [abs_add_le (quadratic A B C 1) (quadratic A B C 0)]
  have hB : |B|≤10*M := by
    have he : B=quadratic A B C 1-quadratic A B C 0-A := by unfold quadratic; ring
    have hv := abs_sub (quadratic A B C 1-quadratic A B C 0) A
    have hh := abs_sub (quadratic A B C 1) (quadratic A B C 0)
    rw [←he] at hv
    linarith
  linarith




end SmoothPred.V2.PhaseBV
end

end


section
open Finset Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

def rhoCoord (a b W s t : ℝ) (k : Fin 3) : ℝ × ℝ :=
  if k=0 then (s*a,s*b)
  else if k=1 then (t*a+b/(W*s),t*b)
  else (a,b)

theorem rhoCoord_eval (a b W s t r : ℝ) (k : Fin 3) :
    let c := rhoCoord a b W s t k
    c.1+c.2*r =
      if k=0 then sx a b r s else if k=1 then sy W t a b r s else shearTau a b r := by
  fin_cases k <;> norm_num [rhoCoord,sx,sy,shearTau] <;> ring

def rhL (loX loY loTau : ℝ) (k : Fin 3) : ℝ :=
  if k=0 then loX else if k=1 then loY else loTau

def rhoBoxTest (a b : ℕ → ℝ) (W s t loX hiX loY hiY loTau hiTau : ℝ)
    (i : ℕ × (Fin 3 × Bool)) (r : ℝ) : Bool :=
  let c := rhoCoord (a i.1) (b i.1) W s t i.2.1
  if i.2.2 then rhoThreshold (rhL loX loY loTau i.2.1-c.1) (-c.2) false r
  else rhoThreshold (c.1-rhL hiX hiY hiTau i.2.1) c.2 false r

set_option maxHeartbeats 1500000 in
theorem rhoBoxTest_variation (a b : ℕ → ℝ) (W s t loX hiX loY hiY loTau hiTau : ℝ)
    (i : ℕ × (Fin 3 × Bool)) :
    eVariationOn (fun r => bitReal (rhoBoxTest a b W s t loX hiX loY hiY loTau hiTau i r))
      (Icc (0:ℝ) 1) ≤ 1 := by
  rcases i with ⟨j,k,z⟩
  cases z <;> simp only [rhoBoxTest,Bool.false_eq_true,ite_false,ite_true] <;>
    exact rhoThreshold_variation _ _ false

set_option maxHeartbeats 1000000 in
theorem rhoBoxTest_iff (a b : ℕ → ℝ) (W s t loX hiX loY hiY loTau hiTau : ℝ)
    (j : ℕ) (k : Fin 3) (r : ℝ) :
    (∀ z : Bool, rhoBoxTest a b W s t loX hiX loY hiY loTau hiTau (j,k,z) r = true) ↔
      (rhoCoord (a j) (b j) W s t k).1+(rhoCoord (a j) (b j) W s t k).2*r ∈
        Icc (rhL loX loY loTau k) (rhL hiX hiY hiTau k) := by
  simp only [Bool.forall_bool, rhoBoxTest, ite_true, Bool.false_eq_true, ite_false,
    rhoThreshold,decide_eq_true_eq,Set.mem_Icc]
  constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩

def rhoTests (K : Finset ℕ) : Finset (Option (ℕ × (Fin 3 × Bool))) :=
  insert none ((K ×ˢ (Finset.univ : Finset (Fin 3 × Bool))).map
    ⟨some,Option.some_injective _⟩)

theorem rhoTests_gate_determined (K : Finset ℕ) (a b : ℕ → ℝ)
    (W s t loX hiX loY hiY loTau hiTau : ℝ) (extraRho : ℝ → Bool) (r₁ r₂ : ℝ)
    (hn : extraRho r₁ = extraRho r₂)
    (h : ∀ i ∈ K ×ˢ (Finset.univ : Finset (Fin 3 × Bool)),
      rhoBoxTest a b W s t loX hiX loY hiY loTau hiTau i r₁ =
      rhoBoxTest a b W s t loX hiX loY hiY loTau hiTau i r₂) :
    rawRootGate K a b W loX hiX loY hiY loTau hiTau extraRho s t r₁ =
    rawRootGate K a b W loX hiX loY hiY loTau hiTau extraRho s t r₂ := by
  classical
  have hb (j : ℕ) (hj : j ∈ K) (k : Fin 3) :
      (∀ z, rhoBoxTest a b W s t loX hiX loY hiY loTau hiTau (j,k,z) r₁ = true) ↔
      (∀ z, rhoBoxTest a b W s t loX hiX loY hiY loTau hiTau (j,k,z) r₂ = true) := by
    have he z := h (j,k,z) (Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩)
    constructor
    · exact fun h₁ z => (he z).symm.trans (h₁ z)
    · exact fun h₂ z => (he z).trans (h₂ z)
  have hbox (j : ℕ) (hj : j ∈ K) (k : Fin 3) := hb j hj k
  simp_rw [rhoBoxTest_iff,rhoCoord_eval] at hbox
  unfold rawRootGate
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,hn]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have hX := hbox j hj (0:Fin 3)
  have hY := hbox j hj (1:Fin 3)
  have hT := hbox j hj (2:Fin 3)
  norm_num [rhL] at hX hY hT
  exact and_congr hX (and_congr hY hT)

theorem rawRootF_rho_BV (K J : Finset ℕ) (a b G : ℕ → ℝ)
    (W p loX hiX loY hiY loTau hiTau : ℝ) (extraRho : ℝ → Bool) {E : ℝ}
    (hE : eVariationOn (fun r => bitReal (extraRho r)) (Icc (0:ℝ) 1) ≤ ENNReal.ofReal E)
    (s t : ℝ) (hs : s ≠ 0) :
    ∃ A B C : ℝ, (∀ r, signedRootAngle J a b G W p s t r = quadratic A B C r) ∧
      eVariationOn (fun r => rawRootF K J a b G W p loX hiX loY hiY loTau hiTau extraRho s t r)
        (Icc (0:ℝ) 1) ≤ ENNReal.ofReal (2*|A|+|B|)+ENNReal.ofReal E+(6*K.card : ℕ) := by
  classical
  let TT := rhoTests K
  let T (i : Option (ℕ × (Fin 3 × Bool))) : ℝ → Bool := match i with
    | none => extraRho
    | some j => rhoBoxTest a b W s t loX hiX loY hiY loTau hiTau j
  let Cost (i : Option (ℕ × (Fin 3 × Bool))) : ENNReal := match i with
    | none => ENNReal.ofReal E
    | some _ => 1
  have hdet (x y : ℝ) (h : ∀ i ∈ TT, T i x=T i y) :
      rawRootGate K a b W loX hiX loY hiY loTau hiTau extraRho s t x =
        rawRootGate K a b W loX hiX loY hiY loTau hiTau extraRho s t y := by
    apply rhoTests_gate_determined
    · exact h none (by simp [TT,rhoTests])
    · intro i hi
      exact h (some i) (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i,hi,rfl⟩))
  have hvar (i : Option (ℕ × (Fin 3 × Bool))) (_ : i ∈ TT) :
      eVariationOn (fun r => bitReal (T i r)) (Icc (0:ℝ) 1) ≤ Cost i := by
    cases i
    · exact hE
    · exact rhoBoxTest_variation a b W s t loX hiX loY hiY loTau hiTau _
  obtain ⟨A,B,C,hABC,hBV,_⟩ := signedRho_gated_bound TT T Cost
    (rawRootGate K a b W loX hiX loY hiY loTau hiTau extraRho s t)
    J a b G W p s t hs (fun x _ y _ => hdet x y) hvar
      (fun i _ => by cases i <;> simp [Cost])
  refine ⟨A,B,C,hABC,?_⟩
  refine hBV.trans_eq ?_
  rw [show (∑ i ∈ TT, Cost i)=ENNReal.ofReal E+(6*K.card : ℕ) by
    simp [TT,rhoTests,Cost,Finset.sum_insert,Finset.card_product,Nat.mul_comm]]
  ac_rfl



end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

def phaseBudget (K J : Finset ℕ) (p H S E : ℝ) : ℝ :=
  (2*(S-1)+28)*angleMagnitude J p H S 2+E+6*K.card+2




theorem rawRootF_sectionBounds (K J : Finset ℕ) (hK : K.Nonempty)
    (a b G : ℕ → ℝ) {W p loX hiX loY hiY loTau hiTau S H E : ℝ}
    (extraRho : ℝ → Bool) (he : Measurable extraRho)
    (hE0 : 0≤E)
    (hE : eVariationOn (fun r => bitReal (extraRho r)) (Icc (0:ℝ) 1) ≤ ENNReal.ofReal E)
    (hlo : 0<loTau) (hW : 1≤W) (hS : 2≤S)
    (ha : ∀ j ∈ J, |a j|≤H ∧ |a (j+1)|≤H)
    (hb : ∀ j ∈ J, |b j|≤H ∧ |b (j+1)|≤H)
    (hG : ∀ j ∈ J, 1≤|G j| ∧ 1≤|G (j+1)|) :
    SmoothPred.V2.Intrinsic.SectionBounds 1 S 1 2 1 (phaseBudget K J p H S E)
      (rawRootF K J a b G W p loX hiX loY hiY loTau hiTau extraRho) := by
  let M := angleMagnitude J p H S 2
  have hS' : 1≤S := by linarith
  have hS0 : 0≤S := by linarith
  have hM : 0≤M := by dsimp [M,angleMagnitude]; positivity
  have hCost : 0≤(6:ℝ)*K.card := by positivity
  have hbudget : phaseBudget K J p H S E = 2*M*(S-1)+28*M+E+6*K.card+2 := by
    unfold phaseBudget M
    ring
  have haBound {s t r : ℝ} (hs : s ∈ Icc (1:ℝ) S) (ht : t ∈ Icc (1:ℝ) 2) (hr : r ∈ Icc (0:ℝ) 1) :
      |signedRootAngle J a b G W p s t r|≤M :=
    signed_angle_abs J a b G hW hs.1 hs.2 (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.2)
      hr ha hb hG
  have hS1 : (1:ℝ) ∈ Icc 1 S := ⟨le_rfl,hS'⟩
  have hS2 : (2:ℝ) ∈ Icc 1 S := ⟨by norm_num,hS⟩
  have hT1 : (1:ℝ) ∈ Set.Icc (1:ℝ) 2 := ⟨le_rfl,by norm_num⟩
  have hT2 : (2:ℝ) ∈ Set.Icc (1:ℝ) 2 := ⟨by norm_num,le_rfl⟩
  refine ⟨rawRootF_measurable _ _ _ _ _ _ _ _ _ _ _ _ _ _ he,
    (fun s _ t _ r _ => rawRootF_norm _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t r),?_,?_,?_⟩
  · intro s hs r hr
    let x j := sx (a j) (b j) r s
    let m j := shearTau (a j) (b j) r
    let c j := b j/(W*s)
    let A := p*thetaSlope J x m G
    let B := p*thetaOffset J x c G
    have hAB (t : ℝ) : signedRootAngle J a b G W p s t r=A*t+B := by
      rw [signedRootAngle_t,pathTheta_affine]
      unfold A B x m c
      ring
    have hv : |A|≤2*M :=
      affine_slope_from_samples (A:=A) (B:=B) (by rw [←hAB 1]; exact haBound hs hT1 hr)
        (by rw [←hAB 2]; exact haBound hs hT2 hr)
    refine (rawRootF_t_BV K J hK a b G W p loX hiX loY hiY loTau hiTau extraRho s r 1 2
      hlo (by norm_num)).trans ?_
    change ENNReal.ofReal |A| * ENNReal.ofReal ((2:ℝ)-1) + 2 ≤ _
    rw [show (2:ℝ)-1=1 by norm_num,ENNReal.ofReal_one,mul_one,
      ← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_add (abs_nonneg _) (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rw [hbudget]
    nlinarith [mul_nonneg hM (sub_nonneg.mpr hS')]
  · intro s hs t ht
    obtain ⟨A,B,C,hABC,hv⟩ := rawRootF_rho_BV K J a b G W p loX hiX loY hiY loTau hiTau
       extraRho hE s t (by linarith [hs.1] : s≠0)
    have hx : 2*|A|+|B|≤26*M :=
      quadratic_variation_from_samples
        (by rw [←hABC]; exact haBound hs ht (by norm_num [Set.mem_Icc]))
        (by rw [←hABC]; exact haBound hs ht (by norm_num [Set.mem_Icc]))
        (by rw [←hABC]; exact haBound hs ht (by norm_num [Set.mem_Icc]))
    refine hv.trans ?_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_add (by positivity : 0≤2*|A|+|B|) hE0,
      ← ENNReal.ofReal_add (by positivity : 0≤(2*|A|+|B|)+E) (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    rw [hbudget]
    nlinarith [mul_nonneg hM (sub_nonneg.mpr hS')]
  · intro t ht r hr
    rw [rawRootF_s_eq]
    obtain ⟨A,B,hAB,hv⟩ := sRootF_variation K J a b G W p t r loX hiX loY hiY
      (goodFixed K a b loTau hiTau r extraRho) (l:=1) (r:=S) zero_lt_one hS'
    have hx : |A|≤2*M :=
      affine_slope_from_samples
        (by rw [← hAB 1 one_ne_zero]; exact haBound hS1 ht hr)
        (by rw [← hAB 2 (by norm_num)]; exact haBound hS2 ht hr)
    refine hv.trans ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hS')) (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    rw [hbudget]
    have hxs := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hS')
    nlinarith


end SmoothPred.V2.PhaseBV
end

end
