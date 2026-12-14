import Mathlib
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle002
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle007
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle012
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle024

section
namespace SmoothPred.CResidual.C4
open Finset Filter Real L5Kernel C4Cyclic L5Box
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {ι κ : Type*} {S : Finset ι} {T : Finset κ}


theorem of_pair {K : ι → κ → ℂ} {C : ℝ} (hc : 0 < C)
    (h : ∀ f g, ‖∑ i ∈ S, ∑ j ∈ T, conj (f i) * g j * K i j‖ ≤
      C/2 * (V5.energy S f + V5.energy T g)) (g : κ → ℂ) :
    V5.energy S (V5.applyKernel T K g) ≤ C^2 * V5.energy T g := by
  let f := V5.applyKernel T K g
  have hp (i : ι) :
      (∑ j ∈ T, conj (f i)*((C:ℂ)*g j)*K i j) = (C:ℂ)*(‖f i‖^2:ℝ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm (f i)]
    calc
      _ = (C:ℂ) * (conj (f i) * ∑ j ∈ T, K i j * g j) := by
        simp only [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := rfl
  have he : V5.energy T (fun j => (C:ℂ)*g j) = C^2*V5.energy T g := by
    simp only [V5.energy,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,mul_pow,mul_sum]
  have hh := h f (fun j => (C:ℂ)*g j)
  rw [he, sum_congr rfl (fun i _ => hp i), ← mul_sum, ← Complex.ofReal_sum,
      norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
      Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at hh
  change C*V5.energy S f ≤ C/2 * (V5.energy S f+C^2*V5.energy T g) at hh
  change V5.energy S f ≤ C^2*V5.energy T g
  apply le_of_mul_le_mul_left _ hc
  linarith only [hh]

theorem endpoint_energy {W C : ℝ} (hw : 0 < W) {e : ι → ℂ}
    (he : ∀ i ∈ S, ‖e i‖^2 * W ≤ C) (f : ι → ℂ) :
    V5.energy S (fun i => e i * f i) ≤ C/W * V5.energy S f := by
  simp only [V5.energy, mul_sum,norm_mul,mul_pow]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ((le_div_iff₀ hw).mpr (he i hi))
    (sq_nonneg _)

def signedKernel (p : ι → Pos) (q : κ → Pos) (b : ι → ℤ) (a : κ → ℤ)
    (d : ℤ) (W D : ℝ) (e : ι → ℂ) (e' : κ → ℂ) (i : ι) (j : κ) : ℂ :=
  conj (e i)*e' j*signed W D (det (p i) (q j)/d) (b i) (a j)

theorem weighted_energy {W D C H : ℝ} {d : ℤ}
    {p : ι → Pos} {q : κ → Pos} {b : ι → ℤ} {a : κ → ℤ}
    {e : ι → ℂ} {e' : κ → ℂ}
    (hw : 0 < W) (hc : 0 < C) (hh : 0 < H)
    (he : ∀ i ∈ S, ‖e i‖^2 * W ≤ C) (he' : ∀ j ∈ T, ‖e' j‖^2 * W ≤ C)
    (hp : ∀ f g, ‖blockPair S T f g p q b a d W D‖ ≤
      H/2 * W * (V5.energy S f + V5.energy T g)) (g : κ → ℂ) :
    V5.energy S (V5.applyKernel T (signedKernel p q b a d W D e e') g) ≤
      (H*C)^2 * V5.energy T g := by
  refine of_pair (mul_pos hh hc) ?_ g
  intro f g'
  have hm := hp (fun i => e i*f i) (fun j => e' j*g' j)
  have hs := add_le_add (endpoint_energy hw he f) (endpoint_energy hw he' g')
  refine le_trans (le_of_eq ?_) (hm.trans
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_))
  · congr 1
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [map_mul,signedKernel]
    ring
  · field_simp

end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Filter Real L5Kernel C4Cyclic L5Box
open scoped BigOperators ComplexConjugate Classical
noncomputable section

theorem eventual_gain {τ E A : ℝ} (ha : τ+E < A) {C : ℝ} (hc : 0 < C) (K : ℝ) :
    ∀ᶠ l : ℝ in atTop, K*l^(τ-A) ≤ (l^(-E)/C)/2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < A-τ-E by linarith)).eventually_ge_atTop (2*C*K)]
    with l hl hb
  have hp : 0 < l := zero_lt_one.trans_le hl
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_div_iff₀ hc]
  have hi := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hp.le (τ-A))
  rw [← Real.rpow_add hp,show A-τ-E+(τ-A) = -E by ring] at hi
  linarith only [hi]

set_option maxHeartbeats 1550000 in




theorem eventual_empty_energy {ι κ : Type*} {δ τ A E G H C : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hA : 0 ≤ A) (hgain : τ+E < A)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hc : 0 < C) :
    ∀ᶠ l : ℝ in atTop, ∀ (W r s : ℝ) (u v : Pos) (d : ℤ)
      (S : Finset ι) (T : Finset κ) (p : ι → Pos) (q : κ → Pos)
      (b : ι → ℤ) (a : κ → ℤ) (e : ι → ℂ) (e' : κ → ℂ),
      Real.exp (l^δ) ≤ W → Real.log W ≤ H*l^τ →
      Shape W G r s → det u v = d → d ≠ 0 →
      (∀ i ∈ S, Placed u v (p i) r s) → (∀ j ∈ T, Placed u v (q j) r s) →
      Set.InjOn (indexed p b) S → Set.InjOn (indexed q a) T →
      (∀ i ∈ S, W ≤ (b i:ℝ) ∧ (b i:ℝ) ≤ 4*W) →
      (∀ j ∈ T, W ≤ (a j:ℝ) ∧ (a j:ℝ) ≤ 4*W) →
      (∀ i ∈ S, ‖e i‖^2 * W ≤ C) → (∀ j ∈ T, ‖e' j‖^2 * W ≤ C) →
      ∀ g : κ → ℂ, V5.energy S (V5.applyKernel T
        (signedKernel p q b a d W (l^A) e e') g) ≤ (l^(-E))^2 * V5.energy T g := by
  obtain ⟨h₁,h₂,M,_,hm⟩ := plateau_derivs
  have hcut := eventually_c4_signed_log_bound hδ hτ
      (by norm_num : (0:ℝ)<1/10) hA (by norm_num : (0:ℝ)≤8)
      (by positivity : 0 ≤ 2*G) (by positivity : 0 ≤ 8*G+1) hH
      plateau_zero h₁ h₂ hm plateau_bound
  let K := (2+H)*scaleCoeff M 1 (2*(8+2*G+4)+3) (8*G+1)/2
  filter_upwards [eventually_ge_atTop (1:ℝ),hcut,eventual_gain hgain hc K] with
    l hl hrect hr W r s u v d S T p q b a e e' hlo hup hshape huv hd hp hq hi hj hb ha he he' g
  have hl' := zero_lt_one.trans_le hl
  have hw := zero_lt_one.trans_le hshape.hW
  obtain ⟨x,hx,hxm⟩ := locate hshape hp
  obtain ⟨y,hy,hym⟩ := locate hshape hq
  have hW := hshape.widths
  have hrect' := hrect W (lower r) (lower s) (width r) (width s)
    hlo hup hW.1 hW.2 hshape.det_bound (S.image b) (T.image a)
  have hψ : ∀ i ∈ S.image b, ∀ j ∈ T.image a, plateau (((i-j:ℤ):ℝ)/W)=1 := by
    intro i hi' j hj'
    obtain ⟨i,hsi,rfl⟩ := mem_image.mp hi'
    obtain ⟨j,htj,rfl⟩ := mem_image.mp hj'
    exact on_plateau hw (hb i hsi) (ha j htj)
  rw [← div_mul_cancel₀ (l^(-E)) hc.ne']
  refine weighted_energy hw hc (by positivity) he he' ?_ g
  intro f g'
  have hf := hrect' (fun i k => pad S (indexed x b) f (i,k))
    (fun j k => pad T (indexed y a) g' (j,k)) hψ
  change ‖∑ i ∈ window r s, ∑ j ∈ window r s, ∑ k ∈ S.image b, ∑ l ∈ T.image a,
    conj (pad S (indexed x b) f (i,k)) * pad T (indexed y a) g' (j,l) *
    signed W _ (det i j) k l‖ ≤ K*W*l^(τ-A)*
      ((∑ i ∈ window r s, ∑ k ∈ S.image b, ‖pad S (indexed x b) f (i,k)‖^2)+
       (∑ j ∈ window r s, ∑ k ∈ T.image a, ‖pad T (indexed y a) g' (j,k)‖^2)) at hf
  rw [encode_pair huv hd hx hy hxm hym hi hj,
    encode_energy hxm (encode_inj hx hi),encode_energy hym (encode_inj hy hj)] at hf
  refine hf.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [mul_right_comm K]
  exact mul_le_mul_of_nonneg_right hr hw.le

end
end SmoothPred.CResidual.C4

end


section
section
open Real Finset MeasureTheory intervalIntegral
open scoped ComplexConjugate
noncomputable section
namespace SmoothPred.Mellin

def wave (x t : ℝ) := Complex.exp ((Complex.I * x) * t)
def poly (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) := ∑ j ∈ S, a j * wave (log j) t

theorem wave_norm (x t : ℝ) : ‖wave x t‖ = 1 := by
  simp [wave,Complex.norm_exp]

theorem wave_sub (x y t : ℝ) : wave x t * conj (wave y t) = wave (x-y) t := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp
  ring_nf

theorem integral_wave {x : ℝ} (hx : x ≠ 0) (a b : ℝ) :
    ‖∫ t in a..b, wave x t‖ ≤ 2/|x| := by
  let c := Complex.I*(x:ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hx)
  have D : ∀ t : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (c * y) / c) (Complex.exp (c * t)) t := by
    intro t
    conv => congr
    rw [← mul_div_cancel_right₀ (Complex.exp (c * t)) hc]
    apply ((Complex.hasDerivAt_exp _).comp t _).div_const c
    simpa only [mul_one] using! ((hasDerivAt_id (t : ℂ)).const_mul _).comp_ofReal
  change ‖∫ t in a..b, Complex.exp (c*t)‖ ≤ _
  rw [integral_deriv_eq_sub' _ (funext fun t => (D t).deriv) fun t _ => (D t).differentiableAt]
  · rw [← sub_div,norm_div]
    have hc' : ‖c‖ = |x| := by simp [c]
    rw [hc']
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    exact (norm_sub_le _ _).trans (by change ‖wave x b‖ + ‖wave x a‖ ≤ 2; rw [wave_norm,wave_norm]; norm_num)
  · exact (by fun_prop : Continuous fun t : ℝ => Complex.exp (c * t)).continuousOn

theorem harmonic_image {S : Finset ℕ} {N : ℕ} (f : ℕ → ℕ)
    (hf : Set.InjOn f S) (hr : ∀ k ∈ S, f k ∈ Icc 1 N) :
    ∑ k ∈ S, 1/(f k:ℝ) ≤ 1 + log N := by
  rw [← sum_image (f := fun i : ℕ => 1/(i:ℝ)) hf]
  apply le_trans _ (D8.harmonic_bound N)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro x hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  exact hr k hk

def gap (j k : ℕ) : ℝ := 1/((j-k:ℕ):ℝ) + 1/((k-j:ℕ):ℝ)

theorem gap_symm (j k : ℕ) : gap j k = gap k j := by unfold gap; ring

theorem gap_sum {S : Finset ℕ} {N : ℕ} (hs : ∀ k ∈ S, k ≤ N) {j : ℕ} (hj : j ≤ N) :
    ∑ k ∈ S, gap j k ≤ 2*(1+log N) := by
  unfold gap
  rw [sum_add_distrib,two_mul]
  apply add_le_add
  · rw [← sum_filter_of_ne (p := fun k => k < j) (by
      intro k hk h
      by_contra! he
      simp [Nat.sub_eq_zero_of_le he] at h)]
    apply harmonic_image (fun k => j-k)
    · intro a ha b hb he
      simp only [mem_coe,mem_filter] at ha hb
      dsimp only at he
      omega
    · intro k hk
      rw [mem_filter] at hk
      rw [mem_Icc]
      omega
  · rw [← sum_filter_of_ne (p := fun k => j < k) (by
      intro k hk h
      by_contra! he
      simp [Nat.sub_eq_zero_of_le he] at h)]
    apply harmonic_image (fun k => k-j)
    · intro a ha b hb he
      simp only [mem_coe,mem_filter] at ha hb
      dsimp only at he
      omega
    · intro k hk
      rw [mem_filter] at hk
      have := hs _ hk.1
      rw [mem_Icc]
      omega

theorem log_gap {N j k : ℕ} (hj : 0 < j) (hjk : j < k) (hk : k ≤ N) :
    2 / |log j - log k| ≤ 2*N*gap j k := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hj.trans hjk
  have hsub : 0 < (k:ℝ)-j := sub_pos.mpr (by exact_mod_cast hjk)
  have hlog : ((k:ℝ)-j)/k ≤ |log j - log k| := by
    rw [abs_sub_comm]
    apply le_trans _ (le_abs_self _)
    have hx := one_sub_inv_le_log_of_pos (div_pos hk' hj')
    rw [Real.log_div hk'.ne' hj'.ne',inv_div] at hx
    exact le_trans (by rw [sub_div,div_self hk'.ne']) hx
  unfold gap
  rw [Nat.sub_eq_zero_of_le hjk.le,Nat.cast_zero,div_zero,zero_add,Nat.cast_sub hjk.le]
  calc
    _ ≤ 2/(((k:ℝ)-j)/k) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog
    _ = 2*k*(1/((k:ℝ)-j)) := by field_simp
    _ ≤ _ := by gcongr
def major (D E F : ℝ) (j k : ℕ) := (if j = k then D else 0) + E*gap j k + F

theorem schur {S : Finset ℕ} {N : ℕ} (hs : ∀ k ∈ S, k ≤ N)
    (a : ℕ → ℂ) (R : ℕ → ℕ → ℂ) {D E F : ℝ} (he : 0 ≤ E)
    (hr : ∀ j ∈ S, ∀ k ∈ S, ‖R j k‖ ≤ major D E F j k) :
    ‖∑ j ∈ S, ∑ k ∈ S, a j * conj (a k) * R j k‖ ≤
      (D + E*(2*(1+log N)) + S.card*F) * ∑ j ∈ S, ‖a j‖^2 := by
  let m := major D E F
  let G := D + E*(2*(1+log N)) + S.card*F
  have hm : ∀ j k, m j k = m k j := by
    intro j k
    unfold m major
    rw [gap_symm j k]
    simp [eq_comm]
  have hrow : ∑ j ∈ S, ∑ k ∈ S, ‖a j‖^2*m j k ≤ G * ∑ j ∈ S, ‖a j‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← mul_sum,mul_comm G]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simp only [m,major,sum_add_distrib,sum_ite_eq,hj,ite_true,← mul_sum,sum_const,nsmul_eq_mul]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (gap_sum hs (hs j hj)) he)) le_rfl
  have hcol : ∑ j ∈ S, ∑ k ∈ S, ‖a k‖^2*m j k ≤ G * ∑ j ∈ S, ‖a j‖^2 := by
    rw [sum_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      congrArg (fun x => ‖a j‖^2*x) (hm k j))) hrow
  calc
    _ ≤ ∑ j ∈ S, ∑ k ∈ S, ‖a j * conj (a k) * R j k‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ j ∈ S, ∑ k ∈ S, (‖a j‖^2*m j k + ‖a k‖^2*m j k)/2 := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro k hk
      rw [norm_mul,norm_mul,RCLike.norm_conj]
      have hx : 0 ≤ m j k := (norm_nonneg _).trans (hr j hj k hk)
      exact le_trans (mul_le_mul_of_nonneg_left (hr j hj k hk) (by positivity))
        (by change ‖a j‖*‖a k‖*m j k ≤ _; linarith [mul_nonneg (sq_nonneg (‖a j‖-‖a k‖)) hx])
    _ ≤ _ := by
      simp only [← sum_div,sum_add_distrib]
      exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        ((add_le_add hrow hcol).trans_eq (by unfold G; ring))

theorem wave_bound {S : Finset ℕ} {N : ℕ} (hs : ∀ j ∈ S, j ∈ Icc 1 N)
    (a b : ℝ) (hab : a ≤ b) (j : ℕ) (hj : j ∈ S) (k : ℕ) (hk : k ∈ S) :
    ‖∫ t in a..b, wave (log j - log k) t‖ ≤ major (b-a) (2*N) 0 j k := by
  obtain ⟨hj0,hjn⟩ := mem_Icc.mp (hs j hj)
  obtain ⟨hk0,hkn⟩ := mem_Icc.mp (hs k hk)
  by_cases he : j=k
  · subst k
    simp [wave,major,gap,intervalIntegral.integral_const]
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)]
  · unfold major
    rw [ite_eq_right he,zero_add,add_zero]
    rcases lt_or_gt_of_ne he with hl|hl
    · exact (integral_wave (sub_ne_zero.mpr (Real.log_lt_log
        (by exact_mod_cast (show 0 < j from hj0)) (by exact_mod_cast hl)).ne) a b).trans
          (log_gap hj0 hl hkn)
    · apply le_trans (integral_wave (sub_ne_zero.mpr (Real.log_lt_log
        (by exact_mod_cast (show 0 < k from hk0)) (by exact_mod_cast hl)).ne') a b)
      rw [abs_sub_comm,gap_symm]
      exact log_gap hk0 hl hjn

theorem poly_square (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    ((‖poly S c t‖^2:ℝ):ℂ) =
      ∑ j ∈ S, ∑ k ∈ S, c j * conj (c k) * wave (log j - log k) t := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  unfold poly
  rw [map_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [map_mul,← wave_sub]
  ring

theorem mean_square {S : Finset ℕ} {N : ℕ} (hs : ∀ j ∈ S, j ∈ Icc 1 N)
    (a b : ℝ) (hab : a ≤ b) (c : ℕ → ℂ) :
    (∫ t in a..b, ‖poly S c t‖^2) ≤
      (b-a + 4*N*(1+log N)) * ∑ j ∈ S, ‖c j‖^2 := by
  let g := fun j k (t : ℝ) => c j * conj (c k) * wave (log j - log k) t
  have hg : ∀ j k, Continuous (g j k) := by intros; unfold g wave; fun_prop
  have heq : ((∫ t in a..b, ‖poly S c t‖^2 : ℝ):ℂ) =
      ∑ j ∈ S, ∑ k ∈ S, c j * conj (c k) * ∫ t in a..b, wave (log j - log k) t := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [poly_square]
    rw [intervalIntegral.integral_finsetSum (f := fun j t => ∑ k ∈ S, g j k t)
      (fun j _ => (continuous_finsetSum _ fun k _ => hg j k).intervalIntegrable _ _)]
    apply sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_finsetSum (f := g j)
      (fun k _ => (hg j k).intervalIntegrable _ _)]
    apply sum_congr rfl
    intro k _
    exact intervalIntegral.integral_const_mul _ _
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs,← Complex.norm_real,heq]
  apply le_trans (schur (fun j hj => (mem_Icc.mp (hs j hj)).2) c _ (by positivity)
    (wave_bound hs a b hab))
  exact le_of_eq (by ring)

end SmoothPred.Mellin
end
end


section
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace SmoothPred.Mellin

def kernel (S : Finset ℕ) (t : ℝ) := ∑ k ∈ S, wave (log k) t

theorem wave_time (v x y : ℝ) : wave v x * conj (wave v y) = wave v (x-y) := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp
  ring_nf

theorem gram_expansion (S : Finset ℕ) (m : ℕ) (b : ℕ → ℂ) (u : ℕ → ℝ) :
    ((∑ k ∈ S, ‖∑ j ∈ range m, b j * wave (log k) (u j)‖^2 : ℝ):ℂ) =
    ∑ i ∈ range m, ∑ j ∈ range m, b i * conj (b j) * kernel S (u i-u j) := by
  rw [Complex.ofReal_sum]
  have h (k : ℕ) : ((‖∑ j ∈ range m, b j * wave (log k) (u j)‖^2:ℝ):ℂ) =
      ∑ i ∈ range m, ∑ j ∈ range m, b i * conj (b j) * wave (log k) (u i-u j) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul,← wave_time]
    ring
  simp only [h,kernel,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem gram_dual (S : Finset ℕ) (m : ℕ) (u : ℕ → ℝ)
    {D E F : ℝ} (hd : 0 ≤ D) (he : 0 ≤ E) (hf : 0 ≤ F)
    (hr : ∀ i ∈ range m, ∀ j ∈ range m, ‖kernel S (u i-u j)‖ ≤ major D E F i j)
    (c : ℕ → ℂ) :
    (∑ j ∈ range m, ‖poly S c (u j)‖^2) ≤
      (D + E*(2*(1+log m)) + m*F) * ∑ k ∈ S, ‖c k‖^2 := by
  let b := fun j => conj (poly S c (u j))
  let z := fun k => ∑ j ∈ range m, b j * wave (log k) (u j)
  let Y := ∑ j ∈ range m, ‖poly S c (u j)‖^2
  let B := D + E*(2*(1+log m)) + m*F
  have hgram : (∑ k ∈ S, ‖z k‖^2) ≤ B * Y := by
    apply le_trans (le_abs_self _)
    unfold z
    rw [← Real.norm_eq_abs,← Complex.norm_real,gram_expansion]
    simpa only [card_range,b,Complex.norm_conj] using
      (schur (S:=range m) (N:=m) (fun i hi => (mem_range.mp hi).le) b
        (fun i j => kernel S (u i-u j)) he hr)
  have hy : (Y:ℂ) = ∑ k ∈ S, c k*z k := by
    unfold Y z
    rw [Complex.ofReal_sum]
    simp only [mul_sum]
    rw [sum_comm (s:=S)]
    apply sum_congr rfl
    intro i _
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    change poly S c (u i) * b i = _
    unfold poly
    rw [sum_mul]
    exact sum_congr rfl fun k _ => by ring
  have hy0 : 0 ≤ Y := sum_nonneg fun _ _ => sq_nonneg _
  have hy2 : Y^2 ≤ B*Y*(∑ k ∈ S, ‖c k‖^2) := by
    have h := norm_sum_le S (fun k => c k*z k)
    rw [← hy,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy0] at h
    simp only [norm_mul] at h
    rw [mul_comm (B*Y)]
    exact (pow_le_pow_left₀ hy0 h 2).trans ((sum_mul_sq_le_sq_mul_sq S
      (fun k => ‖c k‖) (fun k => ‖z k‖)).trans
        (mul_le_mul_of_nonneg_left hgram (sum_nonneg fun _ _ => sq_nonneg _)))
  rcases eq_or_lt_of_le hy0 with h|h
  · have hB : 0 ≤ B := by unfold B; have := Real.log_natCast_nonneg m; positivity
    exact le_trans h.ge (mul_nonneg hB (sum_nonneg fun _ _ => sq_nonneg _))
  · apply le_of_mul_le_mul_right _ h
    change Y*Y ≤ B*_*Y
    exact le_trans (by rw [sq]) (hy2.trans_eq (by ring))

theorem kernel_gap {m : ℕ} {u : ℕ → ℝ} {E F X : ℝ} {S : Finset ℕ}
    (he : 0 ≤ E)
    (hC9 : ∀ t : ℝ, 1 ≤ |t| → |t| ≤ X → ‖kernel S t‖ ≤ E / |t| + F)
    (hsep : ∀ i j : ℕ, i < j → j < m → (j:ℝ)-i ≤ u j-u i)
    (hspan : ∀ i < m, ∀ j < m, |u i-u j| ≤ X)
    (i j : ℕ) (hi : i < m) (hj : j < m) (hne : i ≠ j) :
    ‖kernel S (u i-u j)‖ ≤ E*gap i j + F := by
  have aux : ∀ k l : ℕ, k < l → l < m →
      1 ≤ |u k-u l| ∧ E/|u k-u l| ≤ E*gap k l := by
    intro k l hkl hl
    have h := hsep k l hkl hl
    have h1 : (1:ℝ) ≤ (l:ℝ)-k := by
      have : (k:ℝ)+1 ≤ l := by exact_mod_cast hkl
      linarith
    rw [abs_sub_comm,abs_of_nonneg (by linarith : 0 ≤ u l-u k)]
    refine ⟨h1.trans h,?_⟩
    unfold gap
    rw [Nat.sub_eq_zero_of_le hkl.le,Nat.cast_zero,div_zero,zero_add,Nat.cast_sub hkl.le,
      ← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left he (by linarith) h
  have hx : 1 ≤ |u i-u j| ∧ E/|u i-u j| ≤ E*gap i j := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact aux i j h hj
    · rw [abs_sub_comm,gap_symm]
      exact aux j i h hi
  exact (hC9 _ hx.1 (hspan i hi j hj)).trans (add_le_add hx.2 le_rfl)



theorem sparse_sampling {m : ℕ} {u : ℕ → ℝ} {E F X : ℝ} {S : Finset ℕ}
    (he : 0 ≤ E) (hf : 0 ≤ F)
    (hC9 : ∀ t : ℝ, 1 ≤ |t| → |t| ≤ X → ‖kernel S t‖ ≤ E/|t| + F)
    (hsep : ∀ i j : ℕ, i < j → j < m → (j:ℝ)-i ≤ u j-u i)
    (hspan : ∀ i < m, ∀ j < m, |u i-u j| ≤ X)
    (c : ℕ → ℂ) :
    (∑ i ∈ range m, ‖poly S c (u i)‖^2) ≤
      (S.card + E*(2*(1+log m)) + m*F) * ∑ k ∈ S, ‖c k‖^2 := by
  apply gram_dual S m u (Nat.cast_nonneg _) he hf
  intro i hi j hj
  by_cases h : i=j
  · subst j
    simpa [major,gap,kernel,wave] using (le_add_of_nonneg_right hf : (S.card:ℝ) ≤ S.card + F)
  · unfold major
    rw [ite_eq_right h,zero_add]
    exact kernel_gap he hC9 hsep hspan i j (mem_range.mp hi) (mem_range.mp hj) h

theorem unit_bin_spacing {m : ℕ} {v u : ℕ → ℝ}
    (hv : ∀ i, i+1 < m → v i + 2 ≤ v (i+1))
    (hu : ∀ i < m, v i ≤ u i ∧ u i ≤ v i + 1) :
    ∀ i j : ℕ, i < j → j < m → (j:ℝ)-i ≤ u j-u i := by
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base =>
    have hx := hv i hj
    push_cast
    linarith [(hu i (by omega)).2,(hu (i+1) hj).1]
  | succ j hij ih =>
    have h := ih (by omega)
    push_cast
    linarith [hv j hj,(hu j (by omega)).2,(hu (j+1) hj).1]

end SmoothPred.Mellin
end
end


section






open scoped InnerProductSpace
namespace SmoothPred.L5Projection

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : I → E) (ε : ℝ)

def Small (x : E) : Prop := ∀ i, ‖⟪A i,x⟫_ℂ‖ ≤ ε

noncomputable def coeff (a x : E) : ℂ := ⟪a,x⟫_ℂ / ⟪a,a⟫_ℂ

noncomputable def cost (l : List (I × ℂ)) : ℝ := (l.map fun p => ‖p.2‖).sum

noncomputable def synth (l : List (I × ℂ)) : E := (l.map fun p => p.2 • A p.1).sum

inductive Run : E → List (I × ℂ) → E → Prop
  | stop (x : E) (h : Small A ε x) : Run x [] x
  | take (x : E) (i : I) (l : List (I × ℂ)) (r : E) (hi : ε < ‖⟪A i,x⟫_ℂ‖)
      (tail : Run (x - coeff (A i) x • A i) l r) :
      Run x ((i,coeff (A i) x)::l) r

theorem projection_energy {a x : E} (h : 0 < ‖⟪a,x⟫_ℂ‖) :
    ‖x - coeff a x • a‖^2 + ‖coeff a x‖ * ‖⟪a,x⟫_ℂ‖ = ‖x‖^2 ∧
    ‖coeff a x‖ * ‖a‖^2 = ‖⟪a,x⟫_ℂ‖ := by
  have ha : a ≠ 0 := by intro he; simp [he] at h
  have hn : ⟪a,a⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr ha
  have hc : coeff a x * ⟪a,a⟫_ℂ = ⟪a,x⟫_ℂ := div_mul_cancel₀ _ hn
  have hnorm : ‖coeff a x‖ * ‖a‖^2 = ‖⟪a,x⟫_ℂ‖ := by
    have hh := congrArg norm hc
    rw [norm_mul,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
      abs_norm] at hh
    exact hh
  have ho : ⟪coeff a x • a,x-coeff a x • a⟫_ℂ=0 := by
    rw [inner_smul_left,inner_sub_right,inner_smul_right,hc,sub_self,mul_zero]
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [add_sub_cancel,norm_smul] at he
  refine ⟨?_,hnorm⟩
  rw [← hnorm]
  nlinarith only [he]

theorem step_bounds {a x : E} {D ε : ℝ} (hε : 0 < ε)
    (ha : ‖a‖^2 ≤ D) (hi : ε < ‖⟪a,x⟫_ℂ‖) :
    ‖x-coeff a x • a‖^2*D + ε^2 ≤ ‖x‖^2*D ∧
    ‖x-coeff a x • a‖^2 + ε*‖coeff a x‖ ≤ ‖x‖^2 := by
  obtain ⟨he,hc⟩ := projection_energy (hε.trans hi)
  have h₁ := mul_le_mul_of_nonneg_left ha (norm_nonneg (coeff a x))
  rw [hc] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (norm_nonneg ⟪a,x⟫_ℂ)
  constructor
  · rw [← he]
    nlinarith only [h₂,pow_le_pow_left₀ hε.le hi.le 2]
  · rw [← he, mul_comm ε]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi.le (norm_nonneg _))

theorem greedy {ε D : ℝ} (hε : 0 < ε) (hD : ∀ i, ‖A i‖^2 ≤ D) (x : E) :
    ∃ l r, Run A ε x l r := by
  have aux (n : ℕ) (y : E) (hy : ‖y‖^2*D < n*ε^2) : ∃ l r, Run A ε y l r := by
    induction n generalizing y with
    | zero =>
      refine ⟨[],y,.stop y ?_⟩
      intro i
      have h := mul_nonneg (sq_nonneg ‖y‖) ((sq_nonneg _).trans (hD i))
      simp only [Nat.cast_zero,zero_mul] at hy
      exact False.elim (not_lt.mpr h hy)
    | succ n ih =>
      by_cases hs : Small A ε y
      · exact ⟨[],y,.stop y hs⟩
      unfold Small at hs
      push Not at hs
      obtain ⟨i,hi⟩ := hs
      have hstep := (step_bounds hε (hD i) hi).1
      rw [Nat.cast_succ] at hy
      obtain ⟨l,r,hr⟩ := ih (y-coeff (A i) y • A i) (by linarith)
      exact ⟨_,_,.take y i l r hi hr⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (‖x‖^2*D/ε^2)
  exact aux n x ((div_lt_iff₀ (by positivity)).mp hn)

variable {A ε} {x r : E} {l : List (I × ℂ)}

theorem Run.budget {D : ℝ} (hr : Run A ε x l r) (hε : 0 < ε) (hD : ∀ i, ‖A i‖^2 ≤ D) :
    Small A ε r ∧ x=synth A l+r ∧ ‖r‖^2 ≤ ‖x‖^2 ∧
    ‖r‖^2*D+l.length*ε^2 ≤ ‖x‖^2*D ∧ ‖r‖^2+ε*cost l ≤ ‖x‖^2 := by
  induction hr with
  | stop x h => simp [h,synth,cost]
  | take y i l r hi _ ih =>
    obtain ⟨hs,he,he',hn,hc⟩ := ih
    obtain ⟨hb,hb'⟩ := step_bounds hε (hD i) hi
    refine ⟨hs,?_,?_,?_,?_⟩
    · change y = coeff (A i) y • A i + synth A l + r
      rw [add_assoc,← he,add_sub_cancel]
    · exact he'.trans ((le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg _))).trans hb')
    · rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
    · change ‖r‖^2+ε*(‖coeff (A i) y‖+cost l) ≤ _
      linarith

theorem Run.coefficient_bound {D : ℝ} (hr : Run A ε x l r) (hε : 0 < ε)
    (hD : ∀ i, ‖A i‖^2 ≤ D) {p : I × ℂ} (hp : p ∈ l) : ‖p.2‖ ≤ ‖x‖^2/ε := by
  have he := (hr.budget hε hD).2.2.2.2
  have hc : ‖p.2‖ ≤ cost l := by
    apply List.single_le_sum _ _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    intro y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
    exact norm_nonneg _
  rw [le_div_iff₀ hε,mul_comm]
  exact (mul_le_mul_of_nonneg_left hc hε.le).trans
    ((le_add_of_nonneg_left (sq_nonneg _)).trans he)


theorem Run.return_identity {F : Type*} [AddCommGroup F] [Module ℂ F]
    (hr : Run A ε x l r) (B : E →ₗ[ℂ] F) :
    B x = (l.map fun p => p.2 • B (A p.1)).sum + B r := by
  induction hr with
  | stop => simp
  | take y i l r _ _ ih =>
    rw [map_sub,map_smul] at ih
    rw [List.map_cons,List.sum_cons,add_assoc,← ih,add_sub_cancel]

theorem Run.return_error {D H : ℝ} (hr : Run A ε x l r) (hε : 0 < ε)
    (hD : ∀ i, ‖A i‖^2 ≤ D) (B : E →ₗ[ℂ] ℂ) (hH : 0 ≤ H)
    (hatom : ∀ i, ‖B (A i)‖ ≤ H) :
    ‖B x - B r‖ ≤ ((‖x‖^2-‖r‖^2)/ε)*H := by
  have hc := (hr.budget hε hD).2.2.2.2
  have h : cost l ≤ (‖x‖^2-‖r‖^2)/ε := by
    rw [le_div_iff₀ hε,mul_comm]; linarith
  rw [hr.return_identity B,add_sub_cancel_right]
  apply le_trans _ (mul_le_mul_of_nonneg_right h hH)
  clear h hc hr
  induction l with
  | nil => simp [cost]
  | cons p l ih =>
    rw [List.map_cons,List.sum_cons]
    change ‖_ + _‖ ≤ (‖p.2‖+cost l)*H
    rw [add_mul]
    apply (norm_add_le _ _).trans
    rw [norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hatom _) (norm_nonneg _)) ih



theorem small_plain {J : Type*} [Fintype J] {A : I → EuclideanSpace ℂ J}
    {r : EuclideanSpace ℂ J} (hs : Small A ε r)
    (hconj : ∀ i, ∃ k, ∀ j, star (A k j) = A i j) (i : I) :
    ‖∑ j, r j * A i j‖ ≤ ε := by
  obtain ⟨k,hk⟩ := hconj i
  have he := hs k
  rw [EuclideanSpace.inner_eq_star_dotProduct] at he
  simpa only [dotProduct,Pi.star_apply,hk] using he

open Finset



theorem strip_card (s : Finset ℕ) {m R b : ℝ} (hm : 0 < m) (hR : 0 ≤ R)
    (hs : ∀ n ∈ s, |m*n-b| ≤ R) :
    (s.card:ℝ)*m ≤ m+2*R := by
  by_cases hn : s.Nonempty
  · have hle := s.min'_le _ (s.max'_mem hn)
    have hb : s ⊆ Icc (s.min' hn) (s.max' hn) :=
      fun n hn' => mem_Icc.mpr ⟨s.min'_le n hn',s.le_max' n hn'⟩
    have hc : (s.card:ℝ) ≤ ((Icc (s.min' hn) (s.max' hn)).card:ℝ) := by
      exact_mod_cast card_le_card hb
    rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hc
    have h₁ := (abs_le.mp (hs _ (s.min'_mem hn))).1
    have h₂ := (abs_le.mp (hs _ (s.max'_mem hn))).2
    linarith [mul_le_mul_of_nonneg_right hc hm.le]
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_mul]
    positivity



theorem frozen_window_error (s : Finset ℕ) (f : ℕ → ℂ) {m m₀ N H : ℝ}
    (hm : 0 < m) (hN : 0 ≤ N) (hH : 0 ≤ H)
    (hf : ∀ n ∈ s, ‖f n‖ ≤ H) :
    ‖(∑ n ∈ s, if N ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*N then f n else 0) -
      (∑ n ∈ s, if m₀*N ≤ m*n ∧ m*n ≤ 2*m₀*N then f n else 0)‖ ≤
      (2+6*|m-m₀| * N/m)*H := by
  let R := |m-m₀| * N
  have hR : 0 ≤ R := mul_nonneg (abs_nonneg _) hN
  let L := s.filter (fun n : ℕ => |m*n-m*N| ≤ R)
  let U := s.filter (fun n : ℕ => |m*n-2*m*N| ≤ 2*R)
  have hL : (L.card:ℝ)*m ≤ m+2*R :=
    strip_card L (b:=m*N) hm hR (fun _ h => (mem_filter.mp h).2)
  have hU : (U.card:ℝ)*m ≤ m+2*(2*R) :=
    strip_card U (b:=2*m*N) hm (by positivity) (fun _ h => (mem_filter.mp h).2)
  have hc : (L.card:ℝ)+U.card ≤ 2+6*|m-m₀| * N/m := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hm]
    unfold R at hL hU
    linarith
  have hr : |m*N-m₀*N| ≤ R := by rw [← sub_mul,abs_mul,abs_of_nonneg hN]
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ s, ((if |m*n-m*N| ≤ R then H else 0) +
          (if |m*n-2*m*N| ≤ 2*R then H else 0)) := by
      apply sum_le_sum
      intro n hn
      have h1 : N ≤ (n:ℝ) ↔ m*N ≤ m*n := (mul_le_mul_iff_right₀ hm).symm
      have h2 : (n:ℝ) ≤ 2*N ↔ m*n ≤ 2*m*N := by
        rw [show 2*m*N=m*(2*N) by ring]
        exact (mul_le_mul_iff_right₀ hm).symm
      simp only [h1,h2]
      have hfn := hf n hn
      by_cases hlow : |m*n-m*N| ≤ R
      · rw [ite_eq_left hlow]
        split_ifs <;> simp only [sub_self,sub_zero,zero_sub,norm_zero,norm_neg] <;> linarith
      by_cases hupp : |m*n-2*m*N| ≤ 2*R
      · rw [ite_eq_left hupp]
        split_ifs <;> simp only [sub_self,sub_zero,zero_sub,norm_zero,norm_neg] <;> linarith
      rw [ite_eq_right hlow,ite_eq_right hupp]
      rw [abs_le,not_and_or] at hlow hupp
      have hl : m*N ≤ m*n ↔ m₀*N ≤ m*n := by
        rcases hlow with h|h <;> constructor <;> intro <;> linarith
      have hu : m*n ≤ 2*m*N ↔ m*n ≤ 2*m₀*N := by
        rcases hupp with h|h <;> constructor <;> intro <;> linarith
      simp only [hl,hu,sub_self,norm_zero,add_zero,le_refl]
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,
        nsmul_eq_mul,← add_mul]
      exact mul_le_mul_of_nonneg_right hc hH



theorem p1 (A : I → E) (x : E) {N C B : ℝ} (hN : 0 < N) (hB : 0 < B)
    (hx : ‖x‖^2 ≤ N*C^2) (ha : ∀ i, ‖A i‖^2 ≤ 2*N) :
    ∃ l r, Run A (N/B) x l r ∧ Small A (N/B) r ∧ x=synth A l+r ∧
      ‖r‖^2 ≤ ‖x‖^2 ∧ (l.length:ℝ) ≤ 2*C^2*B^2 ∧ cost l ≤ C^2*B := by
  have he : 0 < N/B := by positivity
  obtain ⟨l,r,hr⟩ := greedy A he ha x
  obtain ⟨hs,hsyn,henergy,hcount,hcost⟩ := hr.budget he ha
  refine ⟨l,r,hr,hs,hsyn,henergy,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (sq_pos_of_pos he)).mp
    calc
      _ ≤ ‖x‖^2*(2*N) := (le_add_of_nonneg_left (by positivity)).trans hcount
      _ ≤ (N*C^2)*(2*N) := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = _ := by field_simp
  · apply (mul_le_mul_iff_right₀ he).mp
    calc
      _ ≤ ‖x‖^2 := (le_add_of_nonneg_left (sq_nonneg _)).trans hcost
      _ ≤ N*C^2 := hx
      _ = _ := by field_simp

end SmoothPred.L5Projection
end

end


section
namespace SmoothPred.CResidual
open Finset Mellin L5Projection
open scoped ComplexConjugate Classical
noncomputable section

structure Index (R : ℕ) (T : ℝ) where
  d : ℕ
  a : ℕ
  u : ℝ
  hd : 0 < d
  hR : d ≤ R
  ha : a < d
  hu : |u| ≤ T

variable {R : ℕ} {T : ℝ}

def packet (i : Index R T) (n : ℕ) : ℂ :=
  if n % i.d = i.a then wave (Real.log n) i.u else 0

theorem packet_bound (i : Index R T) (n : ℕ) : ‖packet i n‖ ≤ 1 := by
  unfold packet
  split <;> simp [wave_norm]

def reflect (i : Index R T) : Index R T :=
  ⟨i.d,i.a,-i.u,i.hd,i.hR,i.ha,by simpa using i.hu⟩

theorem packet_reflect (i : Index R T) (n : ℕ) :
    star (packet (reflect i) n) = packet i n := by
  simp only [packet,reflect]
  by_cases h : n % i.d = i.a <;> simp only [h, ite_true, ite_false]
  · change conj (wave _ (-i.u)) = _
    generalize Real.log n = x
    unfold wave
    rw [← Complex.exp_conj]
    simp
  · simp

abbrev Vec (S : Finset ℕ) := EuclideanSpace ℂ (↥S)

def vec (S : Finset ℕ) (a : ℕ → ℂ) : Vec S :=
  WithLp.toLp 2 fun i => a i.val

theorem vec_energy (S : Finset ℕ) (a : ℕ → ℂ) :
    ‖vec S a‖ ^ 2 = ∑ n ∈ S, ‖a n‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_coe_sort S (fun n => ‖a n‖ ^ 2)

def extract {S : Finset ℕ} (r : Vec S) (n : ℕ) : ℂ :=
  if h : n ∈ S then r ⟨n,h⟩ else 0

theorem vec_extract {S : Finset ℕ} (r : Vec S) : vec S (extract r) = r := by
  ext i
  simp [vec,extract]

def functional (S : Finset ℕ) (W : ℕ → ℂ) : Vec S →ₗ[ℂ] ℂ :=
  ∑ i : ↥S, W i.val • EuclideanSpace.projₗ i

theorem functional_vec (S : Finset ℕ) (W a : ℕ → ℂ) :
    functional S W (vec S a) = ∑ n ∈ S, W n * a n := by
  simp only [functional,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_coe_sort S (fun n => W n * a n)

def longSet (N Z : ℕ) := (Ioc (N/2) N).filter (Rough Z)

theorem longSet_card (N Z : ℕ) : (longSet N Z).card ≤ N := by
  unfold longSet
  exact (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)



def CZero (S : Finset ℕ) (R : ℕ) (T ε : ℝ) (r : ℕ → ℂ) : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ R → ∀ a : ℕ, a < d → ∀ u : ℝ, |u| ≤ T →
    ‖poly (S.filter fun n => n % d = a) r u‖ ≤ ε

theorem cZero_of_small {S : Finset ℕ} {r : Vec S} {ε : ℝ}
    (hs : SmoothPred.L5Projection.Small (fun i : Index R T => vec S (packet i)) ε r) :
    CZero S R T ε (extract r) := by
  intro d hd hR a ha u hu
  let i : Index R T := ⟨d,a,u,hd,hR,ha,hu⟩
  have h := small_plain hs (fun j => ⟨reflect j,fun k => packet_reflect j k.val⟩) i
  have e : (∑ k : ↥S, r k * vec S (packet i) k) =
      ∑ n ∈ S, extract r n * packet i n := by
    rw [← sum_coe_sort S (fun n => extract r n * packet i n)]
    apply sum_congr rfl
    intro k _
    simp [vec,extract]
  rw [e] at h
  simpa only [poly,sum_filter,packet,i,mul_ite,mul_zero] using h




theorem split_actual_long (N Z R : ℕ) (T : ℝ) (β : ℕ → ℂ) {C B : ℝ}
    (hN : 0 < N) (hB : 0 < B)
    (hβ : ∑ n ∈ longSet N Z, ‖β n‖^2 ≤ (N:ℝ) * C^2) :
    ∃ r : ℕ → ℂ,
      (∀ n ∉ longSet N Z, r n = 0) ∧
      (∑ n ∈ longSet N Z, ‖r n‖^2) ≤ (N:ℝ) * C^2 ∧
      (∀ n ∈ longSet N Z, ‖β n - r n‖ ≤ C^2 * B) ∧
      CZero (longSet N Z) R T (N/B) r ∧
      ∀ (W : ℕ → ℂ) (H : ℝ), 0 ≤ H →
        (∀ i : Index R T, ‖∑ n ∈ longSet N Z, W n * packet i n‖ ≤ H) →
        ‖(∑ n ∈ longSet N Z, W n * β n) - ∑ n ∈ longSet N Z, W n * r n‖
          ≤ C^2 * B * H := by
  let S := longSet N Z
  let A := fun i : Index R T => vec S (packet i)
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have he : 0 < (N:ℝ)/B := div_pos hN' hB
  have hv : ‖vec S β‖^2 ≤ (N:ℝ) * C^2 := by rw [vec_energy]; exact hβ
  have ha : ∀ i, ‖A i‖^2 ≤ 2*(N:ℝ) := by
    intro i
    unfold A
    rw [vec_energy]
    calc
      _ ≤ ∑ _n ∈ S, (1:ℝ) := by
          apply sum_le_sum
          intro n _
          simpa using pow_le_pow_left₀ (norm_nonneg _) (packet_bound i n) 2
      _ = (S.card:ℝ) := by simp
      _ ≤ (N:ℝ) := by exact_mod_cast longSet_card N Z
      _ ≤ _ := by linarith
  obtain ⟨l,r,hr,hsmall,_,henergy,_,_⟩ := p1 A (vec S β) hN' hB hv ha
  have hc : (‖vec S β‖^2-‖r‖^2)/((N:ℝ)/B) ≤ C^2 * B := by
    apply (div_le_iff₀ he).mpr
    rw [show C^2*B*((N:ℝ)/B) = (N:ℝ)*C^2 by field_simp]
    exact (sub_le_self _ (sq_nonneg _)).trans hv
  refine ⟨extract r,?_,?_,?_,cZero_of_small hsmall,?_⟩
  · intro n hn
    exact dite_eq_right hn
  · rw [← vec_energy,vec_extract]
    exact henergy.trans hv
  · intro n hn
    let j : ↥S := ⟨n,hn⟩
    have hj := hr.return_error he ha (EuclideanSpace.projₗ j) zero_le_one
      (fun i => packet_bound i n)
    rw [mul_one] at hj
    rw [extract,dite_eq_left hn]
    exact hj.trans hc
  · intro W H hH hw
    have hker : ∀ i, ‖functional S W (A i)‖ ≤ H := by
      intro i
      rw [show A i = vec S (packet i) from rfl,functional_vec]
      exact hw i
    have hb := (hr.return_error he ha (functional S W) hH hker).trans
      (mul_le_mul_of_nonneg_right hc hH)
    rw [functional_vec,← vec_extract r,functional_vec] at hb
    exact hb

theorem rough_unit {m Z d : ℕ} (hm : Rough Z m) (hd : 0 < d) (hdZ : d ≤ Z) :
    d.Coprime m := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpm
  exact not_le_of_gt (hm p hp hpm) ((Nat.le_of_dvd hd hpd).trans hdZ)



theorem packet_residue {m n a h j Z : ℕ} (i : Index R T) (hm : Rough Z m)
    (hR : R ≤ Z) (hj : m ≡ j [MOD i.d]) (he : m*n=a*h+1) :
    n % i.d = i.a ↔ a*h+1 ≡ j*i.a [MOD i.d] := by
  rw [← he,← Nat.mod_eq_of_lt i.ha]
  have hc := rough_unit hm i.hd (i.hR.trans hR)
  constructor
  · intro hn
    have hn' : n ≡ i.a [MOD i.d] := hn
    exact (hn'.mul_left m).trans (by simpa only [Nat.mod_eq_of_lt i.ha] using hj.mul_right i.a)
  · intro hn
    rw [Nat.mod_eq_of_lt i.ha] at hn
    exact Nat.ModEq.cancel_left_of_coprime hc ((hn.trans (hj.mul_right i.a).symm))



end
end SmoothPred.CResidual

end


section
section
open Finset Real
open scoped Real

namespace SmoothPred.L5
open SmoothPred.D5

noncomputable def phaseRecip (t : ℝ) : ℂ :=
  (-1/2 : ℝ) + ((-((cos (π*t))/(sin (π*t)))/2 : ℝ) : ℂ)*Complex.I

private theorem phaseRecip_re (t : ℝ) : (phaseRecip t).re = -1/2 := by
  simp only [phaseRecip, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero]

private theorem phaseRecip_im (t : ℝ) :
    (phaseRecip t).im = -((cos (π*t))/(sin (π*t)))/2 := by
  simp only [phaseRecip, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero]

private theorem e_square (t : ℝ) :
    e t = (((cos (π*t):ℝ):ℂ) + ((sin (π*t):ℝ):ℂ)*Complex.I)^2 := by
  unfold e
  rw [show Complex.I * ((2*π*t:ℝ):ℂ) =
      ((π*t:ℝ):ℂ)*Complex.I + ((π*t:ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, pow_two]

private theorem phaseRecip_spec {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    phaseRecip t * (e t-1) = 1 := by
  let s := sin (π*t)
  let c := cos (π*t)
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h0)
    (by simpa using mul_lt_mul_of_pos_left h1 pi_pos)
  have hsc : s^2+c^2=1 := Real.sin_sq_add_cos_sq _
  rw [e_square]
  change ((-1/2 : ℝ) + ((-((c/s))/2 : ℝ):ℂ)*Complex.I) *
      ((((c:ℂ)+(s:ℂ)*Complex.I)^2)-1) = 1
  apply Complex.ext
  · simp only [pow_two, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im]
    field_simp [hs.ne'] at *
    linear_combination s * hsc
  · simp only [pow_two, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im]
    field_simp [hs.ne']
    linear_combination -c * hsc

private theorem phaseRecip_im_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    (phaseRecip s).im ≤ (phaseRecip t).im := by
  have hs' : 0 < sin (π*s) := Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hs)
    (by simpa using mul_lt_mul_of_pos_left (hst.trans_lt ht) pi_pos)
  have ht' : 0 < sin (π*t) := Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (hs.trans_le hst))
    (by simpa using mul_lt_mul_of_pos_left ht pi_pos)
  have hd : 0 ≤ sin (π*t-π*s) := by
    have h0 : 0 ≤ π*t-π*s := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hst pi_pos.le)
    have h1 : π*t-π*s ≤ π := by
      linarith only [mul_lt_mul_of_pos_left ht pi_pos,mul_pos pi_pos hs]
    exact Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  rw [Real.sin_sub] at hd
  have hc : cos (π*t)/sin (π*t) ≤ cos (π*s)/sin (π*s) :=
    (div_le_div_iff₀ ht' hs').2 (by nlinarith only [hd])
  rw [phaseRecip_im,phaseRecip_im]
  linarith

private theorem phaseRecip_norm {δ t : ℝ} (hδ : 0 < δ)
    (hl : δ ≤ t) (hu : t ≤ 1-δ) :
    ‖phaseRecip t‖ ≤ 1/(4*δ) := by
  have h0 : 0 < t := hδ.trans_le hl
  have h1 : t < 1 := hu.trans_lt (by linarith)
  have hd : δ ≤ angleDist t := by
    unfold angleDist
    by_cases h : round t ≤ 0
    · have hr : (round t:ℝ) ≤ 0 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hZ : (1:ℤ) ≤ round t := by omega
      have hr : (1:ℝ) ≤ (round t:ℝ) := by exact_mod_cast hZ
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hx : 4*δ ≤ ‖e t-1‖ := (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (chord _)
  have h := congrArg (fun z : ℂ => ‖z‖) (phaseRecip_spec h0 h1)
  rw [norm_mul,norm_one] at h
  rw [le_div_iff₀ (by positivity : 0 < 4*δ)]
  exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans h.le




theorem kusmin_landau {δ : ℝ} (hδ : 0 < δ) (f : ℕ → ℝ) (n : ℕ) (k : ℤ)
    (hcell : ∀ j ≤ n, δ ≤ f (j+1)-f j-(k:ℝ) ∧ f (j+1)-f j-(k:ℝ) ≤ 1-δ)
    (hmono : (∀ j<n, f (j+2)-f (j+1) ≤ f (j+1)-f j) ∨
      (∀ j<n, f (j+1)-f j ≤ f (j+2)-f (j+1))) :
    ‖∑ j ∈ range (n+1), e (f j)‖ ≤ 1/δ := by
  let t (j : ℕ) := f (j+1)-f j-(k:ℝ)
  have hpos (j) (hj : j ≤ n) : 0 < t j := hδ.trans_le (hcell j hj).1
  have hlt (j) (hj : j ≤ n) : t j < 1 := (hcell j hj).2.trans_lt (by linarith)
  have hnorm (j) (hj : j ≤ n) : ‖phaseRecip (t j)‖ ≤ 1/(4*δ) :=
    phaseRecip_norm hδ (hcell j hj).1 (hcell j hj).2
  have hrel (j) (hj : j ≤ n) :
      phaseRecip (t j) * (e (f (j+1))-e (f j)) = e (f j) := by
    have he : e (t j) * e (f j) = e (f (j+1)) := by
      rw [← e_add, show t j + f j = f (j+1)-(k:ℝ) by dsimp [t]; ring, e_sub, e_int,
        map_one, mul_one]
    rw [← he, show e (t j)*e (f j)-e (f j) = (e (t j)-1)*e (f j) by ring, ← mul_assoc, phaseRecip_spec (hpos _ hj) (hlt _ hj), one_mul]
  have hm : (∀ j<n, (phaseRecip (t (j+1))).im ≤ (phaseRecip (t j)).im) ∨
      (∀ j<n, (phaseRecip (t j)).im ≤ (phaseRecip (t (j+1))).im) := by
    rcases hmono with h|h
    · exact Or.inl (fun j hj => phaseRecip_im_mono (hpos _ (by omega))
        (sub_le_sub_right (h j hj) _) (hlt _ (by omega)))
    · exact Or.inr (fun j hj => phaseRecip_im_mono (hpos _ (by omega))
        (sub_le_sub_right (h j hj) _) (hlt _ (by omega)))
  have hb := monotone_reciprocal_increment_sum (fun j => e (f j)) (fun j => phaseRecip (t j))
    n (fun i _ => e_norm _) hrel (hnorm 0 (Nat.zero_le _)) (hnorm n le_rfl)
    (fun _ _ => by simp only [phaseRecip_re]) hm
  convert hb using 1
  field_simp [hδ.ne']

end SmoothPred.L5
end


section
open Finset
open SmoothPred.D5

namespace SmoothPred.L5

private theorem sum_nat_interval_shift {V : Type*} [AddCommMonoid V]
    (a : ℕ → V) (l r : ℕ) (hlr : l ≤ r) :
    ∑ j ∈ Icc l r, a j = ∑ j ∈ range (r-l+1), a (l+j) := by
  refine sum_bij (fun j _ => j-l) ?_ ?_ ?_ ?_
  · intro j hj
    have h := mem_Icc.mp hj
    exact mem_range.mpr (by omega)
  · intro i hi j hj h
    have h1 := mem_Icc.mp hi
    have h2 := mem_Icc.mp hj
    omega
  · intro j hj
    have h := mem_range.mp hj
    exact ⟨l+j,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro j hj
    have h := mem_Icc.mp hj
    rw [show l+(j-l) = j by omega]

private theorem card_from_phase_width (g : ℕ → ℝ) {N : ℕ} (S : Finset ℕ)
    (hS : S ⊆ range N) {qlo a b : ℝ} (hqlo : 0 < qlo) (hab : a ≤ b)
    (hgap : ∀ i j, i ≤ j → j < N → qlo*((j:ℝ)-(i:ℝ)) ≤ g j-g i)
    (hval : ∀ j ∈ S, a ≤ g j ∧ g j ≤ b) :
    (S.card : ℝ) ≤ (b-a)/qlo+1 := by
  by_cases he : S.Nonempty
  · let l := S.min' he
    let r := S.max' he
    have hl : l ∈ S := S.min'_mem he
    have hr : r ∈ S := S.max'_mem he
    have hlr := S.min'_le r hr
    have hcard : S.card ≤ r+1-l := by
      have hsub : S ⊆ Icc l r := fun j hj => mem_Icc.mpr ⟨S.min'_le j hj,S.le_max' j hj⟩
      simpa only [Nat.card_Icc] using card_le_card hsub
    have hcap := (hgap l r hlr (mem_range.mp (hS hr))).trans
      (sub_le_sub (hval r hr).2 (hval l hl).1)
    have hcap' : (r:ℝ)-(l:ℝ) ≤ (b-a)/qlo := (le_div_iff₀ hqlo).mpr (by
      rwa [mul_comm])
    have hc : (S.card : ℝ) ≤ ((r+1-l : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hc
    linarith only [hc,hcap']
  · simp only [Finset.not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
    exact add_nonneg (div_nonneg (sub_nonneg.mpr hab) hqlo.le) zero_le_one

def phaseStep (f : ℕ → ℝ) (j : ℕ) := f (j+1)-f j

private theorem phase_middle_cell (f : ℕ → ℝ) {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (k : ℤ) (hm : ∀ i j, i ≤ j → j < N → phaseStep f i ≤ phaseStep f j) :
    ‖∑ j ∈ (range N).filter (fun j => (k:ℝ)+δ ≤ phaseStep f j ∧ phaseStep f j ≤ (k:ℝ)+1-δ),
        e (f j)‖ ≤ 1/δ := by
  classical
  let S := (range N).filter (fun j => (k:ℝ)+δ ≤ phaseStep f j ∧ phaseStep f j ≤ (k:ℝ)+1-δ)
  change ‖∑ j ∈ S, e (f j)‖ ≤ _
  by_cases he : S.Nonempty
  · let l := S.min' he
    let r := S.max' he
    have hl : l ∈ S := S.min'_mem he
    have hr : r ∈ S := S.max'_mem he
    obtain ⟨hrN,hrg⟩ := mem_filter.mp hr
    have hlr := S.min'_le r hr
    have hrN' := mem_range.mp hrN
    have hEq : S = Icc l r := by
      ext j
      constructor
      · intro hj
        exact mem_Icc.mpr ⟨S.min'_le j hj,S.le_max' j hj⟩
      · intro hj
        obtain ⟨hjL,hjR⟩ := mem_Icc.mp hj
        have hjN : j < N := hjR.trans_lt hrN'
        exact mem_filter.mpr ⟨mem_range.mpr hjN,
          ((mem_filter.mp hl).2.1.trans (hm l j hjL hjN)),
          (hm j r hjR hrN').trans hrg.2⟩
    rw [hEq, sum_nat_interval_shift (fun j => e (f j)) l r hlr]
    apply kusmin_landau hδ (fun j => f (l+j)) (r-l) k
    · intro j hj
      have hj' : l+j ∈ S := by
        rw [hEq]
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      have xx := (mem_filter.mp hj').2
      change (k:ℝ)+δ ≤ phaseStep f (l+j) ∧ phaseStep f (l+j) ≤ (k:ℝ)+1-δ at xx
      unfold phaseStep at xx
      rw [← Nat.add_assoc]
      constructor <;> linarith [xx.1,xx.2]
    · apply Or.inr
      intro j hj
      have hh : l+j+1 < N := by omega
      have hde := hm (l+j) (l+j+1) (by omega) hh
      simpa [phaseStep, Nat.add_assoc] using hde
  · simp only [Finset.not_nonempty_iff_eq_empty.mp he, sum_empty, norm_zero]
    exact div_nonneg zero_le_one hδ.le


private theorem summand_count (f : ℕ → ℝ) (T : Finset ℕ) :
    ‖∑ j ∈ T, e (f j)‖ ≤ (T.card:ℝ) := by
  calc
    _ ≤ ∑ j ∈ T, ‖e (f j)‖ := norm_sum_le _ _
    _ = _ := by simp [e_norm]

private theorem phase_cell_bound (f : ℕ → ℝ) {N : ℕ} {δ qlo : ℝ}
    (hδ : 0 < δ) (hqlo : 0 < qlo) (k : ℤ)
    (hgap : ∀ i j, i ≤ j → j < N → qlo*((j:ℝ)-(i:ℝ)) ≤ phaseStep f j-phaseStep f i) :
    ‖∑ j ∈ (range N).filter (fun j => ⌊phaseStep f j⌋ = k), e (f j)‖ ≤
      1/δ + 2*(δ/qlo+1) := by
  let S := (range N).filter (fun j => ⌊phaseStep f j⌋ = k)
  let T := (range N).filter (fun j => (k:ℝ)+δ ≤ phaseStep f j ∧ phaseStep f j ≤ (k:ℝ)+1-δ)
  let Lo := (range N).filter (fun j => (k:ℝ) ≤ phaseStep f j ∧ phaseStep f j ≤ (k:ℝ)+δ)
  let Hi := (range N).filter (fun j => (k:ℝ)+1-δ ≤ phaseStep f j ∧ phaseStep f j ≤ (k:ℝ)+1)
  have hTS : T ⊆ S := by
    intro j hj
    obtain ⟨hjN,hl,hr⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hjN,Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩⟩
  have hB : S \ T ⊆ Lo ∪ Hi := by
    intro j hj
    obtain ⟨hjs,hjt⟩ := mem_sdiff.mp hj
    obtain ⟨hN,hfloor⟩ := mem_filter.mp hjs
    have hbetween := Int.floor_eq_iff.mp hfloor
    by_cases hL : phaseStep f j < (k:ℝ)+δ
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hN,hbetween.1,hL.le⟩))
    · have hH : (k:ℝ)+1-δ < phaseStep f j := by
        by_contra! h
        exact hjt (mem_filter.mpr ⟨hN,not_lt.mp hL,h⟩)
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hN,hH.le,hbetween.2.le⟩))
  have hmono : ∀ i j, i ≤ j → j < N → phaseStep f i ≤ phaseStep f j := by
    intro i j hij hj
    have h := (mul_nonneg hqlo.le (sub_nonneg.mpr (Nat.cast_le.mpr hij))).trans (hgap i j hij hj)
    exact sub_nonneg.mp h
  have hlow : (Lo.card:ℝ) ≤ δ/qlo+1 := by
    simpa [add_sub_cancel_left] using
      card_from_phase_width (phaseStep f) Lo (filter_subset _ _) hqlo
        (show (k:ℝ) ≤ (k:ℝ)+δ by linarith) hgap (fun j hj => (mem_filter.mp hj).2)
  have hhigh : (Hi.card:ℝ) ≤ δ/qlo+1 := by
    simpa using card_from_phase_width (phaseStep f) Hi (filter_subset _ _) hqlo
      (show (k:ℝ)+1-δ ≤ (k:ℝ)+1 by linarith) hgap (fun j hj => (mem_filter.mp hj).2)
  have hc : ((S\T).card:ℝ) ≤ (Lo.card:ℝ)+(Hi.card:ℝ) := by
    exact_mod_cast (card_le_card hB).trans (card_union_le Lo Hi)
  change ‖∑ j ∈ S, e (f j)‖ ≤ _
  have hdis : Disjoint T (S\T) := Finset.disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 ha)
  rw [← union_sdiff_of_subset hTS, sum_union hdis]
  exact (norm_add_le _ _).trans (by
    linarith only [phase_middle_cell f hδ k hmono,summand_count f (S\T),hc,hlow,hhigh])





theorem discrete_second_difference_test (f : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ qlo qhi : ℝ} (hδ : 0 < δ) (hlo : 0 < qlo) (hhi : 0 ≤ qhi)
    (hgap : ∀ i j, i ≤ j → j < N →
      qlo*((j:ℝ)-(i:ℝ)) ≤ phaseStep f j-phaseStep f i ∧
      phaseStep f j-phaseStep f i ≤ qhi*((j:ℝ)-(i:ℝ))) :
    ‖∑ j ∈ range N, e (f j)‖ ≤ (qhi*(N:ℝ)+2)*(1/δ + 2*(δ/qlo+1)) := by
  let a := ⌊phaseStep f 0⌋
  let b := ⌊phaseStep f (N-1)⌋
  let T := Finset.Icc a b
  have hmono : ∀ i j, i ≤ j → j < N → phaseStep f i ≤ phaseStep f j := by
    intro i j hij hj
    exact sub_nonneg.mp ((mul_nonneg hlo.le (sub_nonneg.mpr (Nat.cast_le.mpr hij))).trans (hgap i j hij hj).1)
  have hab : a ≤ b := Int.floor_mono (hmono 0 (N-1) zero_le (by omega))
  have hmap : ∀ j ∈ range N, ⌊phaseStep f j⌋ ∈ T := by
    intro j hj
    have h := mem_range.mp hj
    exact mem_Icc.mpr ⟨Int.floor_mono (hmono 0 j zero_le h),
      Int.floor_mono (hmono j (N-1) (by omega) (by omega))⟩
  have hTc : (T.card:ℝ) ≤ qhi*(N:ℝ)+2 := by
    have hcard : T.card = (b+1-a).toNat := by exact Int.card_Icc a b
    have hcast : ((T.card:ℕ):ℤ) = b+1-a := by
      rw [hcard, Int.toNat_of_nonneg (by omega)]
    have hcr : (T.card:ℝ) = (b:ℝ)+1-(a:ℝ) := by exact_mod_cast hcast
    have h0 : (b:ℝ) ≤ phaseStep f (N-1) := Int.floor_le _
    have h1 : phaseStep f 0 < (a:ℝ)+1 := Int.lt_floor_add_one _
    have hlast := (hgap 0 (N-1) (by omega) (by omega)).2
    have hsmall : qhi*((N-1:ℕ):ℝ) ≤ qhi*(N:ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) hhi
    simp only [Nat.cast_zero, sub_zero] at hlast
    linarith only [hcr,h0,h1,hlast,hsmall]
  rw [← sum_fiberwise_of_maps_to hmap (fun j => e (f j))]
  calc
    _ ≤ ∑ k ∈ T, ‖∑ j ∈ (range N).filter (fun j => ⌊phaseStep f j⌋ = k), e (f j)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ T, (1/δ + 2*(δ/qlo+1)) :=
      sum_le_sum (fun k _ => phase_cell_bound f hδ hlo k (fun i j hij hj => (hgap i j hij hj).1))
    _ = (T.card:ℝ)*(1/δ + 2*(δ/qlo+1)) := by simp [nsmul_eq_mul, mul_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right hTc (by positivity)

end SmoothPred.L5
end


section
open Finset
open SmoothPred.D5

namespace SmoothPred.L5



theorem derivative_increment_gap (f fp fpp : ℝ → ℝ) (N : ℕ)
    {lo hi : ℝ}
    (hf : ∀ x ∈ Set.Icc (0:ℝ) N, HasDerivAt f (fp x) x)
    (hfp : ∀ x ∈ Set.Icc (0:ℝ) N, HasDerivAt fp (fpp x) x)
    (hval : ∀ x ∈ Set.Icc (0:ℝ) N, lo ≤ fpp x ∧ fpp x ≤ hi)
    {i j : ℕ} (hij : i ≤ j) (hj : j < N) :
    lo*((j:ℝ)-(i:ℝ)) ≤ (f ((j:ℝ)+1)-f j)-(f ((i:ℝ)+1)-f i) ∧
      (f ((j:ℝ)+1)-f j)-(f ((i:ℝ)+1)-f i) ≤ hi*((j:ℝ)-(i:ℝ)) := by
  rcases lt_or_eq_of_le hij with hij' | rfl
  · let g (x : ℝ) := f (x+1)-f x
    let gp (x : ℝ) := fp (x+1)-fp x
    have hD (x) (hx : x ∈ Set.Icc (i:ℝ) (j:ℝ)) : HasDerivAt g (gp x) x := by
      have hz : 0 ≤ x := (Nat.cast_nonneg i).trans hx.1
      have hN : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
      have hx0 : x ∈ Set.Icc (0:ℝ) N := ⟨hz,by linarith [hx.2]⟩
      have hx1 : x+1 ∈ Set.Icc (0:ℝ) N := ⟨by linarith,by linarith [hx.2]⟩
      have hfun : ((f ∘ fun t : ℝ => t+1) - f) = g := rfl
      simpa only [hfun, gp, id_eq, mul_one] using
        (((hf (x+1) hx1).comp x ((hasDerivAt_id x).add_const 1)).sub (hf x hx0))
    have hgcont : ContinuousOn g (Set.Icc (i:ℝ) (j:ℝ)) :=
      fun x hx => (hD x hx).continuousAt.continuousWithinAt
    have hab : (i:ℝ)<j := by exact_mod_cast hij'
    obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope g gp hab hgcont
      (fun x hx => hD x ⟨hx.1.le,hx.2.le⟩)
    have hN : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
    have hfpcont : ContinuousOn fp (Set.Icc x (x+1)) := by
      intro y hy
      have hy' : y ∈ Set.Icc (0:ℝ) N :=
        ⟨(Nat.cast_nonneg i).trans (hx.1.le.trans hy.1),by linarith [hy.2,hx.2]⟩
      exact (hfp y hy').continuousAt.continuousWithinAt
    obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope fp fpp (show x<x+1 by linarith) hfpcont
      (fun y hy => hfp y ⟨(Nat.cast_nonneg i).trans (hx.1.le.trans hy.1.le),
        by linarith [hy.2,hx.2]⟩)
    have hybox : y ∈ Set.Icc (0:ℝ) N :=
      ⟨(Nat.cast_nonneg i).trans (hx.1.le.trans hy.1.le),by linarith [hy.2,hx.2]⟩
    have hgp : fpp y = gp x := by
      rw [show x+1-x = 1 by ring,div_one] at hy'
      exact hy'
    rw [← hgp] at hx'
    have hsq : fpp y*((j:ℝ)-(i:ℝ)) = g j-g i :=
      (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hx'
    change lo*((j:ℝ)-(i:ℝ)) ≤ g j-g i ∧ g j-g i ≤ hi*((j:ℝ)-(i:ℝ))
    rw [← hsq]
    exact ⟨mul_le_mul_of_nonneg_right (hval y hybox).1 (sub_nonneg.mpr hab.le),
      mul_le_mul_of_nonneg_right (hval y hybox).2 (sub_nonneg.mpr hab.le)⟩
  · simp



theorem real_second_derivative_exp_sum (f fp fpp : ℝ → ℝ) (N : ℕ) (hN : 0 < N)
    {qlo C : ℝ} (hlo : 0 < qlo) (hsmall : qlo ≤ 1) (hC : 0 ≤ C)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) N, HasDerivAt f (fp x) x)
    (hfp : ∀ x ∈ Set.Icc (0:ℝ) N, HasDerivAt fp (fpp x) x)
    (hval : ∀ x ∈ Set.Icc (0:ℝ) N, qlo ≤ fpp x ∧ fpp x ≤ C*qlo) :
    ‖∑ j ∈ range N, e (f j)‖ ≤ 5*C*(N:ℝ)*√qlo + 10/√qlo := by
  let d := √qlo
  have hd : 0 < d := Real.sqrt_pos.mpr hlo
  have hd2 : d^2 = qlo := Real.sq_sqrt hlo.le
  have h1 : d ≤ 1 := Real.sqrt_le_one.mpr hsmall
  have hm : d/qlo = 1/d := by
    rw [← hd2]
    field_simp [hd.ne']
  have hL : 1 ≤ 1/d := (le_div_iff₀ hd).mpr (by simpa)
  have hbd := discrete_second_difference_test (fun j => f (j:ℝ)) hN hd hlo
    (mul_nonneg hC hlo.le) (fun i j hij hj => by
      simpa [phaseStep, Nat.cast_succ] using derivative_increment_gap f fp fpp N hf hfp hval hij hj)
  calc
    _ ≤ (C*qlo*(N:ℝ)+2)*(1/d+2*(d/qlo+1)) := hbd
    _ ≤ (C*qlo*(N:ℝ)+2)*(5/d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hm]
      rw [show 5/d = 5*(1/d) by ring]
      linarith
    _ = 5*C*(N:ℝ)*d + 10/d := by
      rw [← hd2]
      field_simp [hd.ne']
      ring

end SmoothPred.L5
end


section
open Real

namespace SmoothPred.L5



theorem a4_exists_level {X v : ℝ} (hv : 1 < v) (J : ℕ) (h : v ≤ X^(J+1)) :
    ∃ j ≤ J, X^j < v ∧ v ≤ X^(j+1) := by
  classical
  let P (j : ℕ) := v ≤ X^(j+1)
  have e : ∃ j, P j := ⟨J,h⟩
  let j := Nat.find e
  have hp : P j := Nat.find_spec e
  have hj : j ≤ J := Nat.find_min' e h
  refine ⟨j,hj,?_,hp⟩
  cases w : j with
  | zero => simpa [w] using hv
  | succ k =>
    have hk : k < Nat.find e := by change k < j; rw [w]; omega
    have hnk : ¬ P k := Nat.find_min e hk
    exact lt_of_not_ge hnk

private theorem prod_lag_power {X ω : ℝ} (hX : 0 < X) (s : List ℝ)
    (hs : ∀ h ∈ s, X^(ω/2) ≤ h ∧ h ≤ X^ω) :
    X^((s.length:ℝ)*(ω/2)) ≤ s.prod ∧ s.prod ≤ X^((s.length:ℝ)*ω) := by
  induction s with
  | nil => simp
  | cons h t ih =>
    have ht : ∀ y ∈ t, X^(ω/2) ≤ y ∧ y ≤ X^ω := fun y hy => hs y (List.mem_cons_of_mem _ hy)
    have hh := hs h (List.mem_cons_self ..)
    have hp := ih ht
    simp only [List.length_cons, List.prod_cons, Nat.cast_succ]
    have hrw (a : ℝ) : X^(((t.length:ℝ)+1)*a) = X^a * X^((t.length:ℝ)*a) := by
      rw [show (((t.length:ℝ)+1)*a) = a+(t.length:ℝ)*a by ring, Real.rpow_add hX]
    rw [hrw,hrw]
    exact ⟨mul_le_mul hh.1 hp.1 (Real.rpow_nonneg hX.le _)
        ((Real.rpow_nonneg hX.le _).trans hh.1),
      mul_le_mul hh.2 hp.2 ((Real.rpow_nonneg hX.le _).trans hp.1)
        (Real.rpow_nonneg hX.le _)⟩



theorem a4_normalized_curvature_bounds {X v ω : ℝ} (hX : 1 ≤ X)
    (hω : 0 < ω) (hω' : ω/2 ≤ 1/3)
    (h1 : X^((1:ℝ)/3) ≤ v) (J j : ℕ) (hj : j ≤ J)
    (hlo : X^j < v) (hhi : v ≤ X^(j+1)) (s : List ℝ) (hlen : s.length=j)
    (hs : ∀ h ∈ s, X^(ω/2) ≤ h ∧ h ≤ X^ω) :
    X^(-2+ω/2) ≤ v*s.prod/X^(j+2) ∧
      v*s.prod/X^(j+2) ≤ X^(-1+(J:ℝ)*ω) := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hXj : 0 < X^(j+2) := pow_pos hX0 _
  have hv0 : 0 ≤ v := (Real.rpow_nonneg hX0.le _).trans h1
  obtain ⟨hpL,hpU⟩ := prod_lag_power hX0 s hs
  rw [hlen] at hpL hpU
  have hp0 : 0 ≤ s.prod := (Real.rpow_nonneg hX0.le _).trans hpL
  constructor
  · apply (le_div_iff₀ hXj).mpr
    rw [← Real.rpow_natCast, ← Real.rpow_add hX0]
    by_cases hz : j=0
    · have hn : s=[] := List.length_eq_zero_iff.mp (hlen.trans hz)
      rw [hz,hn,List.prod_nil,mul_one]
      refine (Real.rpow_le_rpow_of_exponent_le hX ?_).trans h1
      push_cast
      linarith
    · have hjr : (1:ℝ)≤j := by exact_mod_cast (show 1 ≤ j by omega)
      have hf : -2+ω/2+((j+2:ℕ):ℝ) ≤ (j:ℝ)+((j:ℝ)*(ω/2)) := by
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hjr (by positivity : 0 ≤ ω/2)]
      calc
        _ ≤ X^((j:ℝ)+((j:ℝ)*(ω/2)) ) := Real.rpow_le_rpow_of_exponent_le hX hf
        _ = X^j * X^((j:ℝ)*(ω/2)) := by rw [Real.rpow_add hX0,Real.rpow_natCast]
        _ ≤ _ := mul_le_mul hlo.le hpL (Real.rpow_nonneg hX0.le _) hv0
  · apply (div_le_iff₀ hXj).mpr
    rw [← Real.rpow_natCast, ← Real.rpow_add hX0]
    have hjr : (j:ℝ)≤ J := Nat.cast_le.mpr hj
    have hf : ((j+1:ℕ):ℝ)+(j:ℝ)*ω ≤ -1+(J:ℝ)*ω+((j+2:ℕ):ℝ) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hjr hω.le]
    calc
      _ ≤ X^(j+1)*X^((j:ℝ)*ω) := mul_le_mul hhi hpU hp0 (pow_nonneg hX0.le _)
      _ = X^(((j+1:ℕ):ℝ)+(j:ℝ)*ω) := by rw [Real.rpow_add hX0,Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX hf




theorem a4_exists_level_ambient {X N v C η : ℝ} (hX : 1 ≤ X)
    (hN : X^η ≤ N) (hv : 1 < v) (hv' : v ≤ X^C)
    (J : ℕ) (hJ : C ≤ η*((J+1:ℕ):ℝ)) :
    ∃ j ≤ J, N^j < v ∧ v ≤ N^(j+1) := by
  apply a4_exists_level hv J
  calc
    _ ≤ X^C := hv'
    _ ≤ X^(η*((J+1:ℕ):ℝ)) := Real.rpow_le_rpow_of_exponent_le hX hJ
    _ = (X^η)^(J+1) := by
      rw [Real.rpow_mul (zero_le_one.trans hX),Real.rpow_natCast]
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans hX) _) hN _



theorem a4_log_box_curvature {X v ω c : ℝ} (hX : 1 ≤ X) (hc : 1 ≤ c)
    (hω : 0 < ω) (hω' : ω/2 ≤ 1/3)
    (h1 : X^((1:ℝ)/3) ≤ v) (J j : ℕ) (hj : j ≤ J)
    (hlo : X^j < v) (hhi : v ≤ X^(j+1)) (s : List ℝ) (hlen : s.length=j)
    (hs : ∀ h ∈ s, X^(ω/2) ≤ h ∧ h ≤ X^ω) :
    let lo := v*(((j+1).factorial:ℝ)*(c*X)^(-((j:ℝ)+2)))*s.prod
    let hi := v*(((j+1).factorial:ℝ)*X^(-((j:ℝ)+2)))*s.prod
    c^(-((J:ℝ)+2))*X^(-2+ω/2) ≤ lo ∧
      lo ≤ ((J+1).factorial:ℝ)*X^(-1+(J:ℝ)*ω) ∧
      hi/lo ≤ c^((J:ℝ)+2) := by
  dsimp only
  let w := v*s.prod/X^(j+2)
  let k : ℝ := (j:ℝ)+2
  let K : ℝ := (J:ℝ)+2
  let a : ℝ := (j+1).factorial
  let A : ℝ := (J+1).factorial
  have hxp := zero_lt_one.trans_le hX
  have hcp := zero_lt_one.trans_le hc
  have ⟨hwl,hwu⟩ := a4_normalized_curvature_bounds hX hω hω' h1 J j hj hlo hhi s hlen hs
  have hw : 0 < w := (Real.rpow_pos_of_pos hxp _).trans_le hwl
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hkK : k ≤ K := by dsimp [k,K]; exact add_le_add (Nat.cast_le.mpr hj) le_rfl
  have ha : 1 ≤ a := by dsimp [a]; exact_mod_cast Nat.factorial_pos _
  have hAA : a ≤ A := by
    dsimp [a,A]
    exact_mod_cast Nat.factorial_le (Nat.succ_le_succ hj)
  have he : X^(-k) = (X^(j+2))⁻¹ := by
    rw [Real.rpow_neg hxp.le]
    congr 1
    dsimp [k]; rw [← Real.rpow_natCast]; push_cast; rfl
  have hHi : v*(((j+1).factorial:ℝ)*X^(-((j:ℝ)+2)))*s.prod = a*w := by
    change v*(a*X^(-k))*s.prod = a*w
    rw [he]
    dsimp [w]
    rw [div_eq_mul_inv]
    ring
  have hLo : v*(((j+1).factorial:ℝ)*(c*X)^(-((j:ℝ)+2)))*s.prod = (c^(-k))*(a*w) := by
    change v*(a*(c*X)^(-k))*s.prod = c^(-k)*(a*w)
    rw [Real.mul_rpow hcp.le hxp.le,he]
    dsimp [w]
    rw [div_eq_mul_inv]
    ring
  rw [hLo,hHi]
  refine ⟨?_,?_,?_⟩
  · change c^(-K)*X^(-2+ω/2) ≤ _
    have heq : w ≤ a*w := by simpa using mul_le_mul_of_nonneg_right ha hw.le
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hc (neg_le_neg hkK))
      (hwl.trans heq) (Real.rpow_nonneg hxp.le _) (Real.rpow_nonneg hcp.le _)
  · change _ ≤ A*X^(-1+(J:ℝ)*ω)
    have hfirst : c^(-k)*(a*w) ≤ a*w := by
      have hpow : c^(-k) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hc (neg_nonpos.mpr hk)
      simpa using mul_le_mul_of_nonneg_right hpow (mul_nonneg (zero_le_one.trans ha) hw.le)
    exact hfirst.trans (mul_le_mul hAA hwu hw.le ((zero_le_one.trans ha).trans hAA))
  · change (a*w)/(c^(-k)*(a*w)) ≤ c^K
    have hpos : 0 < a*w := mul_pos (zero_lt_one.trans_le ha) hw
    rw [Real.rpow_neg hcp.le, mul_comm _ (a*w), div_mul_cancel_left₀ hpos.ne', inv_inv]
    exact Real.rpow_le_rpow_of_exponent_le hc hkK

end SmoothPred.L5
end


section
open Finset
open scoped BigOperators

namespace SmoothPred.L5


def a4Pad (N H : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if H≤n ∧ n<H+N then a (n-H) else 0


def a4CorrSeq (N d : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n+d<N then a (n+d)*star (a n) else 0

def a4Corr (N d : ℕ) (a : ℕ → ℂ) : ℂ :=
  ∑ n∈range N,a4CorrSeq N d a n

def a4Pair (N H : ℕ) (a : ℕ → ℂ) (r s : ℕ) : ℂ :=
  ∑ n∈range (N+H), a4Pad N H a (n+s)*star (a4Pad N H a (n+r))

private theorem a4_reindex {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N S : ℕ) :
    (∑ n∈Ico S (S+N),f n)=∑ k∈range N,f (k+S) := by
  simpa [Nat.Ico_zero_eq_range,add_comm] using (sum_Ico_add' f 0 N S).symm

private theorem a4_pad_shift_range {N H h : ℕ} (hh : h≤H) (a : ℕ → ℂ) :
    (∑ n∈range (N+H), a4Pad N H a (n+h)) = ∑ n∈range N,a n := by
  let T := Ico (H-h) (H-h+N)
  have hsub : T⊆range (N+H) := by
    intro n hn
    have hu := (mem_Ico.mp hn).2
    exact mem_range.mpr (by omega)
  have hz (n : ℕ) (_hn : n∈range (N+H)) (hnt : n∉T) :
      a4Pad N H a (n+h)=0 := by
    apply ite_eq_right
    intro hm
    exact hnt (mem_Ico.mpr ⟨by omega,by omega⟩)
  rw [←sum_subset hsub hz]
  change (∑ n∈Ico (H-h) (H-h+N),a4Pad N H a (n+h))=_
  rw [a4_reindex]
  apply sum_congr rfl
  intro n hn
  have hnN := mem_range.mp hn
  rw [a4Pad,ite_eq_left (show H≤n+(H-h)+h ∧ n+(H-h)+h<H+N by omega)]
  congr 1
  omega



theorem a4_pair_eq_corr {N H r s : ℕ} (hr : r≤H) (hrs : r ≤ s) (a : ℕ → ℂ) :
    a4Pair N H a r s=a4Corr N (s-r) a := by
  let T := Ico (H-r) (H-r+N)
  have hsub : T⊆range (N+H) := by
    intro n hn
    have hu := (mem_Ico.mp hn).2
    exact mem_range.mpr (by omega)
  have hz (n : ℕ) (_hn : n∈range (N+H)) (hnt : n∉T) :
      a4Pad N H a (n+s)*star (a4Pad N H a (n+r))=0 := by
    have hzero : a4Pad N H a (n+r)=0 := by
      apply ite_eq_right
      intro hm
      exact hnt (mem_Ico.mpr ⟨by omega,by omega⟩)
    simp [hzero]
  rw [a4Pair,←sum_subset hsub hz]
  change (∑ n∈Ico (H-r) (H-r+N),
    a4Pad N H a (n+s)*star (a4Pad N H a (n+r)))=_
  rw [a4_reindex,a4Corr]
  apply sum_congr rfl
  intro n hn
  have hnN := mem_range.mp hn
  have hbase : a4Pad N H a (n+(H-r)+r)=a n := by
    rw [a4Pad,ite_eq_left (show H≤n+(H-r)+r ∧ n+(H-r)+r<H+N by omega)]
    congr 1
    omega
  rw [hbase,a4CorrSeq]
  by_cases h : n+(s-r)<N
  · rw [ite_eq_left h,a4Pad,ite_eq_left (show H≤n+(H-r)+s ∧ n+(H-r)+s<H+N by omega)]
    have he : n+(H-r)+s-H=n+(s-r) := by omega
    rw [he]
  · rw [ite_eq_right h,a4Pad,ite_eq_right (show ¬(H≤n+(H-r)+s ∧ n+(H-r)+s<H+N) by omega),
      zero_mul]

theorem a4_pair_conj (N H r s : ℕ) (a : ℕ → ℂ) :
    a4Pair N H a s r=star (a4Pair N H a r s) := by
  simp [a4Pair,star_sum,star_mul]


theorem a4_padded_energy (N H : ℕ) (a : ℕ → ℂ) :
    (∑ n∈range (N+H), ‖∑ s∈range H, a4Pad N H a (n+s)‖^2) =
      (∑ r∈range H,∑ s∈range H,a4Pair N H a r s).re := by
  let f (n i : ℕ) := a4Pad N H a (n+i)
  have he (n : ℕ) : ‖∑ i∈range H,f n i‖^2 =
      (∑ r∈range H,∑ s∈range H,f n s*star (f n r)).re := by
    have hei : (∑ r∈range H,∑ s∈range H,f n s*star (f n r)) =
        (∑ s∈range H,f n s)*star (∑ r∈range H,f n r) := by
      rw [star_sum,mul_sum]
      apply sum_congr rfl
      intro r _
      rw [sum_mul]
    rw [hei,Complex.star_def,Complex.mul_conj,← Complex.normSq_eq_norm_sq]
    rfl
  change (∑ n∈range (N+H),‖∑ s∈range H,f n s‖^2) = _
  simp_rw [he]
  rw [← Complex.re_sum]
  congr 1
  change (∑ n∈range (N+H),∑ r∈range H,∑ s∈range H,f n s*star (f n r)) =
    ∑ r∈range H,∑ s∈range H,∑ n∈range (N+H),f n s*star (f n r)
  rw [sum_comm (s := range (N+H)) (t := range H)]
  apply sum_congr rfl
  intro r _
  exact sum_comm (s := range (N+H)) (t := range H)


theorem a4_padded_cauchy (N H : ℕ) (a : ℕ → ℂ) :
    (H:ℝ)^2*‖∑ n∈range N,a n‖^2 ≤
      ((N:ℝ)+(H:ℝ))*∑ n∈range (N+H), ‖∑ s∈range H,a4Pad N H a (n+s)‖^2 := by
  let f (n : ℕ) := ∑ s∈range H,a4Pad N H a (n+s)
  have hs : (∑ n∈range (N+H), f n)=(H:ℂ)*(∑ n∈range N,a n) := by
    dsimp [f]
    rw [sum_comm]
    have hc : (∑ s∈range H,∑ n∈range (N+H),a4Pad N H a (n+s)) =
        ∑ _s∈range H,∑ n∈range N,a n :=
      sum_congr rfl (fun s hs => a4_pad_shift_range (Nat.le_of_lt (mem_range.mp hs)) a)
    rw [hc,sum_const,card_range,nsmul_eq_mul]
  have hc := sum_mul_sq_le_sq_mul_sq (range (N+H)) (fun _ => (1:ℝ)) (fun n => ‖f n‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add] at hc
  have htri := norm_sum_le (range (N+H)) f
  have hh := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hc
  rw [hs,Complex.norm_mul,mul_pow] at hh
  simpa [Complex.norm_natCast] using hh



theorem a4_corr_eq_short_sum (N d : ℕ) (a : ℕ → ℂ) :
    a4Corr N d a=∑ n∈range (N-d),a (n+d)*star (a n) := by
  unfold a4Corr
  have hsub : range (N-d)⊆range N := range_mono (Nat.sub_le _ _)
  have hz (n : ℕ) (hn : n∈range N) (hn' : n∉range (N-d)) : a4CorrSeq N d a n=0 := by
    have hnN := mem_range.mp hn
    have hnl : ¬n<N-d := fun h => hn' (mem_range.mpr h)
    exact ite_eq_right (by omega)
  rw [←sum_subset hsub hz]
  apply sum_congr rfl
  intro n hn
  have h := mem_range.mp hn
  exact ite_eq_left (by omega)

theorem a4_corr_seq_bounded {N : ℕ} (d : ℕ) (a : ℕ → ℂ)
    (ha : ∀ n<N, ‖a n‖≤1) :
    ∀ n<N, ‖a4CorrSeq N d a n‖≤1 := by
  intro n hn
  by_cases h : n+d<N
  · rw [a4CorrSeq,ite_eq_left h,Complex.norm_mul,Complex.star_def,Complex.norm_conj]
    simpa only [one_mul] using mul_le_mul (ha _ h) (ha _ hn) (norm_nonneg _) (by norm_num)
  · simp [a4CorrSeq,h]

theorem a4_corr_trivial {N : ℕ} (d : ℕ) (a : ℕ → ℂ)
    (ha : ∀ n<N, ‖a n‖≤1) : ‖a4Corr N d a‖≤(N:ℝ) := by
  unfold a4Corr
  calc
    _ ≤ ∑ n∈range N,‖a4CorrSeq N d a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈range N,(1:ℝ) :=
      sum_le_sum (fun n hn => a4_corr_seq_bounded d a ha n (mem_range.mp hn))
    _ = _ := by simp

theorem a4_pair_norm {N H r s : ℕ} (hr : r≤H) (hs : s≤H) (a : ℕ → ℂ) :
    ‖a4Pair N H a r s‖=‖a4Corr N (Nat.dist r s) a‖ := by
  rcases le_total r s with h | h
  · rw [Nat.dist_eq_sub_of_le h,a4_pair_eq_corr hr h]
  · rw [Nat.dist_eq_sub_of_le_right h, a4_pair_conj N H s r a,
      Complex.star_def,Complex.norm_conj,a4_pair_eq_corr hs h]

private theorem a4_short_shift_card (r H b : ℕ) :
    ((range H).filter fun s => Nat.dist r s < b).card≤2*b := by
  have hsub : (range H).filter (fun s => Nat.dist r s < b) ⊆ Ico (r+1-b) (r+b) := by
    intro s hs
    have hh := (mem_filter.mp hs).2
    unfold Nat.dist at hh
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)

private theorem a4_row_energy {N H b r : ℕ} (hr : r<H) (B : ℝ) (hB : 0≤B)
    (a : ℕ → ℂ) (ha : ∀ n<N, ‖a n‖≤1)
    (hgood : ∀ d, b≤d → d<H → ‖a4Corr N d a‖≤(N:ℝ)*B) :
    (∑ s∈range H,‖a4Pair N H a r s‖)≤2*(b:ℝ)*(N:ℝ)+(H:ℝ)*((N:ℝ)*B) := by
  classical
  let Q := (range H).filter fun s => Nat.dist r s < b
  let R := (range H).filter fun s => ¬Nat.dist r s < b
  have hshort : (Q.card:ℝ)≤2*(b:ℝ) := by exact_mod_cast a4_short_shift_card r H b
  have hrest : (R.card:ℝ)≤(H:ℝ) := by
    exact_mod_cast (show R.card≤H from (card_filter_le _ _).trans_eq (card_range H))
  have hf (s : ℕ) (hs : s∈R) : ‖a4Pair N H a r s‖≤(N:ℝ)*B := by
    obtain ⟨hs,hd⟩ := mem_filter.mp hs
    have hsh := mem_range.mp hs
    rw [a4_pair_norm hr.le hsh.le]
    apply hgood _ (by omega)
    unfold Nat.dist
    omega
  have hs (s : ℕ) (hs : s∈Q) : ‖a4Pair N H a r s‖≤(N:ℝ) := by
    have hsh := mem_range.mp (mem_filter.mp hs).1
    rw [a4_pair_norm hr.le hsh.le]
    exact a4_corr_trivial _ a ha
  rw [←sum_filter_add_sum_filter_not (range H) (fun s => Nat.dist r s < b)
    (fun s => ‖a4Pair N H a r s‖)]
  calc
    _ ≤ (∑ _s∈Q,(N:ℝ))+(∑ _s∈R,(N:ℝ)*B) :=
      (add_le_add) (sum_le_sum hs) (sum_le_sum hf)
    _ = (Q.card:ℝ)*(N:ℝ)+(R.card:ℝ)*((N:ℝ)*B) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hshort (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right hrest (mul_nonneg (Nat.cast_nonneg _) hB))

noncomputable def a4Normalized (N : ℕ) (a : ℕ → ℂ) : ℝ :=
  ‖∑ n∈range N,a n‖/(N:ℝ)





theorem a4_van_der_corput {N H b : ℕ} (hH : 0<H) (hHN : H≤N)
    (a : ℕ → ℂ) (ha : ∀ n<N, ‖a n‖≤1)
    (B : ℝ) (hB : 0≤B)
    (hgood : ∀ d, b≤d → d<H → ‖a4Corr N d a‖≤(N:ℝ)*B) :
    a4Normalized N a ^ 2 ≤ 4*((b:ℝ)/(H:ℝ)+B) := by
  have hHf : 0<(H:ℝ) := Nat.cast_pos.mpr hH
  have hNf : 0<(N:ℝ) := Nat.cast_pos.mpr (hH.trans_le hHN)
  let E : ℝ := ∑ n∈range (N+H),‖∑ s∈range H,a4Pad N H a (n+s)‖^2
  have hE0 : 0≤E := sum_nonneg (fun _ _ => sq_nonneg _)
  have hE : E≤(H:ℝ)*(2*(b:ℝ)*(N:ℝ)+(H:ℝ)*((N:ℝ)*B)) := calc
    _ = (∑ r∈range H,∑ s∈range H,a4Pair N H a r s).re := a4_padded_energy N H a
    _ ≤ ‖∑ r∈range H,∑ s∈range H,a4Pair N H a r s‖ := Complex.re_le_norm _
    _ ≤ ∑ r∈range H, ∑ s∈range H,‖a4Pair N H a r s‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun r _ => norm_sum_le _ _))
    _ ≤ ∑ _r∈range H, (2*(b:ℝ)*(N:ℝ)+(H:ℝ)*((N:ℝ)*B)) :=
      sum_le_sum (fun _r hr => a4_row_energy (mem_range.mp hr) B hB a ha hgood)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have hh : (N:ℝ)+(H:ℝ)≤2*(N:ℝ) := by
    have h : (H:ℝ)≤(N:ℝ) := Nat.cast_le.mpr hHN
    linarith
  have hs : (H:ℝ)^2*‖∑ n∈range N,a n‖^2≤
      (H:ℝ)^2*(4*((b:ℝ)/(H:ℝ)+B)*(N:ℝ)^2) := calc
    _ ≤ ((N:ℝ)+(H:ℝ))*E := a4_padded_cauchy N H a
    _ ≤ (2*(N:ℝ))*((H:ℝ)*(2*(b:ℝ)*(N:ℝ)+(H:ℝ)*((N:ℝ)*B))) :=
      mul_le_mul hh hE hE0 (by positivity)
    _ = (H:ℝ)^2*((4*(b:ℝ)/(H:ℝ)+2*B)*(N:ℝ)^2) := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [mul_div_assoc]
      linarith
  have hcancel := le_of_mul_le_mul_left hs (sq_pos_of_pos hHf)
  unfold a4Normalized
  rw [div_pow]
  exact (div_le_iff₀ (sq_pos_of_pos hNf)).mpr hcancel



def a4IterCorr (N : ℕ) : List ℕ → (ℕ → ℂ) → (ℕ → ℂ)
  | [], a => a
  | d::l, a => a4IterCorr N l (a4CorrSeq N d a)



theorem a4_iterated_van_der_corput {N H b : ℕ} (hH : 0<H) (hHN : H≤N) (hbH : b≤H)
    (j : ℕ) (a : ℕ → ℂ) (ha : ∀ n<N, ‖a n‖≤1)
    (B : ℝ) (hB : 0≤B)
    (hterminal : ∀ l : List ℕ, l.length=j →
      (∀ d∈l, b≤d ∧ d<H) → a4Normalized N (a4IterCorr N l a)≤B) :
    a4Normalized N a ^ (2^j) ≤ (8:ℝ)^(2^j-1)*((b:ℝ)/(H:ℝ)+B) := by
  let τ := (b:ℝ)/(H:ℝ)
  have hHf : 0<(H:ℝ) := Nat.cast_pos.mpr hH
  have hNf : 0<(N:ℝ) := Nat.cast_pos.mpr (hH.trans_le hHN)
  have hτ0 : 0≤τ := by dsimp [τ]; positivity
  have hτ1 : τ≤1 := (div_le_one hHf).mpr (Nat.cast_le.mpr hbH)
  have hz : 0≤τ+B := add_nonneg hτ0 hB
  induction j generalizing a with
  | zero =>
      simp only [pow_zero, Nat.sub_self, pow_one, one_mul]
      have h0 := hterminal [] rfl (by simp)
      change a4Normalized N a≤B at h0
      exact h0.trans (by linarith)
  | succ j ih =>
      classical
      let q : ℕ := 2^j
      have hq : 0<q := by dsimp [q]; positivity
      let W : Finset ℝ := insert 0 ((Ico b H).image (fun d => a4Normalized N (a4CorrSeq N d a)))
      let U := W.max' ⟨0,mem_insert_self _ _⟩
      have hU0 : 0≤U := le_max' W _ (mem_insert_self _ _)
      have hUg (d : ℕ) (hd : b≤d) (hdH : d<H) :
          a4Normalized N (a4CorrSeq N d a)≤U :=
        le_max' W _ (mem_insert_of_mem (mem_image.mpr ⟨d,mem_Ico.mpr ⟨hd,hdH⟩,rfl⟩))
      have hUq : U^q≤(8:ℝ)^(q-1)*(τ+B) := by
        have hUm : U∈W := max'_mem _ _
        rcases mem_insert.mp hUm with hzU | hdU
        · rw [hzU,zero_pow hq.ne']
          positivity
        · obtain ⟨d,hd,he⟩ := mem_image.mp hdU
          obtain ⟨hdb,hdH⟩ := mem_Ico.mp hd
          rw [←he]
          apply ih (a4CorrSeq N d a) (a4_corr_seq_bounded d a ha)
          intro l hl hg
          apply hterminal (d::l) (by simp [hl])
          intro k hk
          rcases List.mem_cons.mp hk with e | e
          · exact e ▸ ⟨hdb,hdH⟩
          · exact hg k e
      have hbase : a4Normalized N a^2≤4*(τ+U) := by
        apply a4_van_der_corput hH hHN a ha U hU0
        intro d hd hdH
        have hu := hUg d hd hdH
        change ‖a4Corr N d a‖/(N:ℝ)≤U at hu
        simpa only [mul_comm] using (div_le_iff₀ hNf).mp hu
      have hC : (1:ℝ)≤8^(q-1) := one_le_pow₀ (by norm_num)
      have hτq : τ^q≤(8:ℝ)^(q-1)*(τ+B) := calc
        _ ≤ τ^1 := pow_le_pow_of_le_one hτ0 hτ1 hq
        _ = τ := pow_one _
        _ ≤ τ+B := by linarith
        _ ≤ _ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hz
      have hxq : (max τ U)^q≤(8:ℝ)^(q-1)*(τ+B) := by
        rcases le_total τ U with h | h
        · simpa only [max_eq_right h] using hUq
        · simpa only [max_eq_left h] using hτq
      have hmax : 4*(τ+U)≤8*max τ U := by
        linarith only [le_max_left τ U,le_max_right τ U]
      have hpow : 2^(j+1)=2*q := by simp only [q,pow_succ,mul_comm]
      calc
        _ = (a4Normalized N a^2)^q := by rw [←pow_mul,←hpow]
        _ ≤ (8*max τ U)^q := pow_le_pow_left₀ (sq_nonneg _) (hbase.trans hmax) _
        _ = (8:ℝ)^q*(max τ U)^q := mul_pow _ _ _
        _ ≤ (8:ℝ)^q*((8:ℝ)^(q-1)*(τ+B)) :=
          mul_le_mul_of_nonneg_left hxq (by positivity)
        _ = _ := by rw [←mul_assoc,←pow_add,hpow]; congr 2; omega


def a4CutPhase (l r : ℕ) (P : ℝ → ℂ) (f : ℕ → ℝ) (n : ℕ) : ℂ :=
  if l≤n ∧ n < r then P (f n) else 0

def a4PhaseDifferences : List ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | [], f => f
  | d::l, f => a4PhaseDifferences l (fun n => f (n+d)-f n)


theorem a4_one_phase_window {N l r : ℕ} (hr : r≤N) (d : ℕ)
    (P : ℝ → ℂ) (hP : ∀ x y, P (x-y)=P x*star (P y)) (f : ℕ → ℝ) :
    a4CorrSeq N d (a4CutPhase l r P f) =
      a4CutPhase l (r-d) P (fun n => f (n+d)-f n) := by
  funext n
  by_cases h : l≤n ∧ n < r-d
  · have hnd : n+d<N := by omega
    have hold : l≤n ∧ n < r := ⟨h.1,by omega⟩
    have hnew : l≤n+d ∧ n+d < r := ⟨by omega,by omega⟩
    simp only [a4CorrSeq,a4CutPhase,ite_eq_left h,ite_eq_left hnd,ite_eq_left hold,
      ite_eq_left hnew,hP]
  · by_cases hn : n+d<N
    · simp only [a4CorrSeq,a4CutPhase,ite_eq_left hn,ite_eq_right h]
      by_cases h0 : l≤n ∧ n < r
      · have h1 : ¬(l≤n+d ∧ n+d < r) := by
          intro h1
          exact h ⟨h0.1,by omega⟩
        simp [h1]
      · simp [h0]
    · simp [a4CorrSeq,a4CutPhase,h,hn]



theorem a4_iter_phase_window {N l r : ℕ} (hr : r≤N) (lags : List ℕ)
    (P : ℝ → ℂ) (hP : ∀ x y, P (x-y)=P x*star (P y)) (f : ℕ → ℝ) :
    a4IterCorr N lags (a4CutPhase l r P f) =
      a4CutPhase l (r-lags.sum) P (a4PhaseDifferences lags f) := by
  induction lags generalizing r f with
  | nil => simp [a4IterCorr,a4PhaseDifferences]
  | cons d ds ih =>
      rw [a4IterCorr,a4_one_phase_window hr d P hP]
      rw [ih ((Nat.sub_le _ _).trans hr)]
      simp [a4PhaseDifferences,Nat.sub_sub]


theorem a4_cut_phase_sum {N l r : ℕ} (hr : r≤N) (P : ℝ → ℂ) (f : ℕ → ℝ) :
    (∑ n∈range N,a4CutPhase l r P f n)=∑ n∈Ico l r,P (f n) := by
  have hSub : Ico l r⊆range N := fun n hn => mem_range.mpr ((mem_Ico.mp hn).2.trans_le hr)
  have h0 (n : ℕ) (_ : n∈range N) (hn : n∉Ico l r) : a4CutPhase l r P f n=0 :=
    ite_eq_right (fun h=>hn (mem_Ico.mpr h))
  rw [←sum_subset hSub h0]
  exact sum_congr rfl (fun n hn => ite_eq_left (mem_Ico.mp hn))



theorem a4_terminal_phase_sums {N H b l r : ℕ} (hH : 0<H) (hHN : H≤N) (hbH : b≤H)
    (hr : r≤N) (j : ℕ) (P : ℝ → ℂ) (f : ℕ → ℝ)
    (hPunit : ∀ t, ‖P t‖≤1) (hP : ∀ x y, P (x-y)=P x*star (P y))
    (B : ℝ) (hB : 0≤B)
    (hterminal : ∀ lags : List ℕ, lags.length=j → (∀ d∈lags, b≤d ∧ d<H) →
      ‖∑ n∈Ico l (r-lags.sum), P (a4PhaseDifferences lags f n)‖≤(N:ℝ)*B) :
    (‖∑ n∈Ico l r,P (f n)‖/(N:ℝ))^(2^j)≤(8:ℝ)^(2^j-1)*((b:ℝ)/(H:ℝ)+B) := by
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (hH.trans_le hHN)
  have ha (n : ℕ) (_ : n<N) : ‖a4CutPhase l r P f n‖≤1 := by
    unfold a4CutPhase
    split
    · exact hPunit _
    · simp
  have hI := a4_iterated_van_der_corput hH hHN hbH j _ ha B hB
    (fun lags hlen hgood => by
      rw [a4_iter_phase_window hr lags P hP f,a4Normalized,
        a4_cut_phase_sum ((Nat.sub_le _ _).trans hr)]
      apply (div_le_iff₀ hN).mpr
      simpa only [mul_comm] using hterminal lags hlen hgood)
  simpa only [a4Normalized,a4_cut_phase_sum hr P f] using hI


noncomputable def a4ExpPhase (c x : ℝ) : ℂ :=
  Complex.exp (Complex.I*((c*x:ℝ):ℂ))

theorem a4_exp_phase_unit (c x : ℝ) : ‖a4ExpPhase c x‖=1 := by
  simp [a4ExpPhase,Complex.norm_exp,Complex.mul_re]

theorem a4_exp_phase_sub (c x y : ℝ) :
    a4ExpPhase c (x-y)=a4ExpPhase c x * star (a4ExpPhase c y) := by
  unfold a4ExpPhase
  rw [Complex.star_def,← Complex.exp_conj,←Complex.exp_add]
  congr 1
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  ring



theorem a4_fixed_depth_power_extraction {N x η : ℝ} {j J : ℕ}
    (hN : 1≤N) (_hx : 0≤x) (hη : 0≤η) (hj : j≤J)
    (hbound : x^(2^j)≤(8:ℝ)^(2^j-1)*(2*N^(-η))) :
    x≤8*N^(-η/(2:ℝ)^J) := by
  let p : ℕ := 2^j
  have hp : 0<p := by dsimp [p]; positivity
  have hN0 : 0≤N := zero_le_one.trans hN
  have hR : 0≤(8:ℝ)*N^(-η/(2:ℝ)^J) := by positivity
  have hpow : (p:ℝ)≤(2:ℝ)^J := by
    dsimp [p]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hj
  have hC : (8:ℝ)^(p-1)*2≤(8:ℝ)^p := calc
    _ ≤ (8:ℝ)^(p-1)*8 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = _ := by
      rw [←pow_succ, Nat.sub_add_cancel (by omega : 1≤p)]
  have hexp : -η≤(-η/(2:ℝ)^J)*(p:ℝ) := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr (mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr hη))
  apply le_of_pow_le_pow_left₀ (n:=p) hp.ne' hR
  calc
    _ ≤ (8:ℝ)^(p-1)*(2*N^(-η)) := hbound
    _ = ((8:ℝ)^(p-1)*2)*N^(-η) := by ring
    _ ≤ (8:ℝ)^p*N^(-η) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ (8:ℝ)^p*N^((-η/(2:ℝ)^J)*(p:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) (by positivity)
    _ = _ := by rw [Real.rpow_mul hN0,Real.rpow_natCast,mul_pow]




theorem a4_log_phase_caller_bound {N H b l r j J : ℕ}
    (hH : 0<H) (hHN : H≤N) (hbH : b≤H) (hr : r≤N) (hj : j≤J)
    (η c : ℝ) (hη : 0≤η) (f : ℕ → ℝ)
    (hcost : (b:ℝ)/(H:ℝ)≤(N:ℝ)^(-η))
    (hterminal : ∀ lags : List ℕ, lags.length=j → (∀ d∈lags, b≤d ∧ d<H) →
      ‖∑ n∈Ico l (r-lags.sum), a4ExpPhase c (a4PhaseDifferences lags f n)‖≤
        (N:ℝ)*(N:ℝ)^(-η)) :
    ‖∑ n∈Ico l r,a4ExpPhase c (f n)‖≤8*(N:ℝ)*(N:ℝ)^(-η/(2:ℝ)^J) := by
  have hN : (1:ℝ)≤(N:ℝ) := by exact_mod_cast (hH.trans_le hHN)
  have hNpos : 0<(N:ℝ) := zero_lt_one.trans_le hN
  have hηpow : 0≤(N:ℝ)^(-η) := Real.rpow_nonneg hNpos.le _
  have hb := a4_terminal_phase_sums hH hHN hbH hr j (a4ExpPhase c) f
    (fun t => (a4_exp_phase_unit c t).le) (a4_exp_phase_sub c) _ hηpow hterminal
  have hbb := hb.trans
    (mul_le_mul_of_nonneg_left (show (b:ℝ)/(H:ℝ)+(N:ℝ)^(-η)≤2*(N:ℝ)^(-η) by linarith)
      (pow_nonneg (by norm_num) _))
  have h := a4_fixed_depth_power_extraction hN
    (div_nonneg (norm_nonneg _) hNpos.le) hη hj hbb
  have hh := (div_le_iff₀ hNpos).mp h
  exact hh.trans_eq (by ring)

end SmoothPred.L5
end


section
open Real

namespace SmoothPred.L5


def forwardDifferences : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | h :: t, f => fun x => forwardDifferences t f (x+h)-forwardDifferences t f x

theorem forwardDifferences_hasDerivAt {A B : ℝ} (s : List ℝ)
    (hs : ∀ h ∈ s, 0 ≤ h) (f g : ℝ → ℝ)
    (hfg : ∀ y ∈ Set.Icc A B, HasDerivAt f (g y) y)
    {x : ℝ} (hx : A ≤ x) (hx' : x+s.sum ≤ B) :
    HasDerivAt (forwardDifferences s f) (forwardDifferences s g x) x := by
  induction s generalizing x with
  | nil =>
    apply hfg x
    exact ⟨hx,by simpa using hx'⟩
  | cons h t ih =>
    have hh := hs h (List.mem_cons_self ..)
    have ht : ∀ j ∈ t, 0 ≤ j := fun j hj => hs j (List.mem_cons_of_mem _ hj)
    simp only [List.sum_cons] at hx'
    have H0 := ih ht hx (by linarith)
    have H1 := ih ht (x := x+h) (by linarith) (by linarith)
    have hs1 :
        HasDerivAt (forwardDifferences t f ∘ fun y : ℝ => y+h)
          (forwardDifferences t g (x+h)) x := by
      simpa only [id_eq,mul_one] using H1.comp x ((hasDerivAt_id x).add_const h)
    have he : ((forwardDifferences t f ∘ fun y : ℝ => y+h) - forwardDifferences t f) =
        forwardDifferences (h::t) f := rfl
    simpa only [he, forwardDifferences] using hs1.sub H0



theorem forwardDifferences_sandwich {A B m M : ℝ} (s : List ℝ)
    (hs : ∀ h ∈ s, 0 ≤ h) (F : ℕ → ℝ → ℝ)
    (hDer : ∀ j < s.length, ∀ y ∈ Set.Icc A B, HasDerivAt (F j) (F (j+1) y) y)
    (hLast : ∀ y ∈ Set.Icc A B, m ≤ F s.length y ∧ F s.length y ≤ M)
    {x : ℝ} (hx : A ≤ x) (hx' : x+s.sum ≤ B) :
    m*s.prod ≤ forwardDifferences s (F 0) x ∧ forwardDifferences s (F 0) x ≤ M*s.prod := by
  induction s generalizing F x with
  | nil => simpa [forwardDifferences] using hLast x ⟨hx,by simpa using hx'⟩
  | cons h t ih =>
    have hh := hs h (List.mem_cons_self ..)
    have ht : ∀ j ∈ t, 0 ≤ j := fun j hj => hs j (List.mem_cons_of_mem _ hj)
    simp only [List.sum_cons] at hx'
    by_cases hz : h = 0
    · simp [hz,forwardDifferences]
    have hh' := lt_of_le_of_ne hh (Ne.symm hz)
    let D (y : ℝ) := forwardDifferences t (F 0) y
    let D' (y : ℝ) := forwardDifferences t (F 1) y
    have hd (y) (hy : y ∈ Set.Icc x (x+h)) : HasDerivAt D (D' y) y :=
      forwardDifferences_hasDerivAt t ht _ _ (hDer 0 (by simp))
        (hx.trans hy.1) (by linarith [hy.2])
    have hc : ContinuousOn D (Set.Icc x (x+h)) :=
      fun y hy => (hd y hy).continuousAt.continuousWithinAt
    obtain ⟨y,hy,hq⟩ := exists_hasDerivAt_eq_slope D D' (by linarith : x < x+h) hc
      (fun y hy => hd y ⟨hy.1.le,hy.2.le⟩)
    have he : D' y*h = D (x+h)-D x := by
      rw [show x+h-x=h by ring] at hq
      exact (eq_div_iff hh'.ne').mp hq
    have h' : m*t.prod ≤ D' y ∧ D' y ≤ M*t.prod := by
      apply ih ht (fun j => F (j+1))
      · intro j hj z hz
        have hb : j+1 < (h::t).length := by simpa using Nat.succ_lt_succ hj
        exact hDer (j+1) hb z hz
      · simpa [Nat.add_comm] using hLast
      · exact hx.trans hy.1.le
      · linarith [hy.2]
    change m*(h*t.prod) ≤ D (x+h)-D x ∧ D (x+h)-D x ≤ M*(h*t.prod)
    rw [← he,show m*(h*t.prod)=m*t.prod*h by ring,show M*(h*t.prod)=M*t.prod*h by ring]
    exact ⟨mul_le_mul_of_nonneg_right h'.1 hh,mul_le_mul_of_nonneg_right h'.2 hh⟩



noncomputable def realLogTower : ℕ → ℝ → ℝ
  | 0 => Real.log
  | n+1 => fun x => (-1:ℝ)^n*(n.factorial:ℝ)*x^(-(n:ℝ)-1)

theorem realLogTower_hasDerivAt (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (realLogTower n) (realLogTower (n+1) x) x := by
  cases n with
  | zero =>
    simpa [realLogTower, Real.rpow_neg_one, one_div] using Real.hasDerivAt_log hx.ne'
  | succ n =>
    change HasDerivAt (fun y => (-1:ℝ)^n*(n.factorial:ℝ)*y^(-(n:ℝ)-1))
      ((-1:ℝ)^(n+1)*((n+1).factorial:ℝ)*x^(-((n+1:ℕ):ℝ)-1)) x
    convert (Real.hasDerivAt_rpow_const (p := -(n:ℝ)-1) (Or.inl hx.ne')).const_mul
      ((-1:ℝ)^n*(n.factorial:ℝ)) using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, show
      -((n:ℝ)+1)-1 = -(n:ℝ)-1-1 by ring]
    ring


theorem forwardDifferences_const_mul (s : List ℝ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    forwardDifferences s (fun y => a*f y) x = a*forwardDifferences s f x := by
  induction s generalizing x with
  | nil => rfl
  | cons h t ih => simp only [forwardDifferences,ih]; ring




theorem log_forward_second_bounds {A B : ℝ} (hA : 0 < A) (s : List ℝ)
    (hs : ∀ h ∈ s, 0 ≤ h) {x : ℝ} (hx : A ≤ x) (hx' : x+s.sum ≤ B) :
    (((s.length+1).factorial:ℝ) * B^(-((s.length:ℝ)+2)))*s.prod ≤
      (-1:ℝ)^(s.length+1)*forwardDifferences s (realLogTower 2) x ∧
    (-1:ℝ)^(s.length+1)*forwardDifferences s (realLogTower 2) x ≤
      (((s.length+1).factorial:ℝ) * A^(-((s.length:ℝ)+2)))*s.prod := by
  let sign : ℝ := (-1:ℝ)^(s.length+1)
  let F (j : ℕ) (y : ℝ) := sign*realLogTower (j+2) y
  have hder : ∀ j < s.length, ∀ y ∈ Set.Icc A B, HasDerivAt (F j) (F (j+1) y) y := by
    intro j _ y hy
    change HasDerivAt (fun u => sign*realLogTower (j+2) u) (sign*realLogTower (j+1+2) y) y
    simpa only [show j+1+2=j+2+1 by omega] using
      (realLogTower_hasDerivAt (j+2) (hA.trans_le hy.1)).const_mul sign
  have ht (y : ℝ) : F s.length y =
      ((s.length+1).factorial:ℝ)*y^(-((s.length:ℝ)+2)) := by
    dsimp only [F,sign,show s.length+2=(s.length+1)+1 by omega,realLogTower]
    have hv : (-1:ℝ)^(s.length+1)*(-1:ℝ)^(s.length+1) = 1 := by
      rw [← mul_pow]
      norm_num
    rw [← mul_assoc, ← mul_assoc, hv, one_mul, Nat.cast_succ, show
      -((s.length:ℝ)+1)-1 = -((s.length:ℝ)+2) by ring]
  have hb : ∀ y ∈ Set.Icc A B,
      ((s.length+1).factorial:ℝ)*B^(-((s.length:ℝ)+2)) ≤ F s.length y ∧
      F s.length y ≤ ((s.length+1).factorial:ℝ)*A^(-((s.length:ℝ)+2)) := by
    intro y hy
    rw [ht y]
    exact ⟨mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hA.trans_le hy.1) hy.2 (neg_nonpos.mpr (by positivity))) (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hA hy.1 (neg_nonpos.mpr (by positivity))) (Nat.cast_nonneg _)⟩
  have hr := forwardDifferences_sandwich s hs F hder hb hx hx'
  have he : F 0 = (fun y => sign*realLogTower 2 y) := rfl
  rw [he,forwardDifferences_const_mul] at hr
  exact hr

end SmoothPred.L5
end

end
