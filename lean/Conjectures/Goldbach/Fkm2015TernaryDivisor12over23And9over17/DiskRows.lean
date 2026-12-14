import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Curve
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SplitTower
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.Radii
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DiskFrobenius
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.TateAlgebra

/-!
# Analytic rows of the quotient map

A row is polynomial on each ambient monomial. We pass to the completed space
using a maximum principle proved here by finite Fourier inversion. The cutoff
is larger than the Weierstrass degree and prime to the residue characteristic,
so the omitted tail has strictly smaller norm and division costs nothing.
-/

noncomputable section
namespace Dwork.FKM
open TateDisk Birch

variable {p : ℕ} [Fact p.Prime] {ρ : PosReal}

private theorem fourier_delta {N : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ N)
    {d j : ℕ} (hd : d < N) (hj : j < N) :
    (∑ t ∈ Finset.range N, (ζ ^ (N - d + j)) ^ t) =
      if j = d then (N : ℂ_[p]) else 0 := by
  split_ifs with h
  · subst j
    simp [Nat.sub_add_cancel hd.le, hζ.pow_eq_one]
  · have hz : ζ ^ (N - d + j) ≠ 1 := by
      intro he
      apply h
      apply hζ.pow_inj hj hd
      calc
        ζ ^ j = ζ ^ N * ζ ^ j := by rw [hζ.pow_eq_one, one_mul]
        _ = ζ ^ (N - d + j) * ζ ^ d := by
          rw [← pow_add, ← pow_add, show N - d + j + d = N + j by omega]
        _ = ζ ^ d := by rw [he, one_mul]
    have hs := geom_sum_mul (ζ ^ (N - d + j)) N
    rw [← pow_mul, mul_comm _ N, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at hs
    exact (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hz)

private theorem fourier_approx {N d : ℕ} (hd : d < N)
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ N) {u : ℂ_[p]} (hu : ‖u‖ = ρ.1)
    (f : TateDisk p ρ) :
    (∑ t ∈ Finset.range N, ζ ^ (t * (N-d)) *
      eval (u * ζ ^ t) (show ‖u * ζ ^ t‖ ≤ ρ.1 by
        rw [norm_mul, hu]
        exact mul_le_of_le_one_right ρ.2.le (norm_pow_le_one_of_isPrimitiveRoot (by omega) hζ t))
        (trunc N f)) = (N : ℂ_[p]) * (f.coeff d * u ^ d) := by
  rw [trunc_eq_sum_fin]
  simp only [map_sum, map_smul, smul_eq_mul, map_pow, eval_T, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (j : Fin N) (t : ℕ) :
      ζ ^ (t * (N-d)) * (f.coeff j.val * (u * ζ ^ t) ^ j.val) =
        f.coeff j.val * u ^ j.val * (ζ ^ (N-d+j.val)) ^ t := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (N-d+j.val), mul_add, pow_add]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_eq_single (⟨d,hd⟩ : Fin N)]
  · rw [fourier_delta hζ hd hd, ite_eq_left rfl, mul_comm]
  · intro j _ hne
    rw [fourier_delta hζ hd j.isLt, ite_eq_right (fun e => hne (Fin.ext e)), mul_zero]
  · simp

private theorem tail_lt {f : TateDisk p ρ} (hf : f ≠ 0) {N : ℕ}
    (hN : weierstrassDeg f < N) : ‖f - trunc N f‖ < ‖f‖ := by
  by_cases h : f - trunc N f = 0
  · rw [h, norm_zero]
    exact norm_pos_iff.mpr hf
  obtain ⟨k,hk⟩ := exists_eq_norm h
  rw [← hk, coeff_sub, coeff_trunc]
  split_ifs with hlt
  · rw [sub_self, norm_zero, zero_mul]
    exact norm_pos_iff.mpr hf
  rw [sub_zero]
  exact norm_coeff_lt_of_gt_weierstrassDeg hf (by omega)

private theorem coeff_estimate {N d : ℕ} (hd : d < N) {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ N) {u : ℂ_[p]} (hu : ‖u‖ = ρ.1)
    (f : TateDisk p ρ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ z hz, ‖eval z hz f‖ ≤ C) :
    ‖(N : ℂ_[p]) * (f.coeff d * u ^ d)‖ ≤ max C ‖f - trunc N f‖ := by
  rw [← fourier_approx hd hζ hu f]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (hC.trans (le_max_left ..)) ?_
  intro t _
  rw [norm_mul]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _)
    (norm_pow_le_one_of_isPrimitiveRoot (by omega) hζ _)) ?_
  have ht (z : ℂ_[p]) (hz : ‖z‖ ≤ ρ.1) :
      ‖eval z hz (trunc N f)‖ ≤ max C ‖f - trunc N f‖ := by
    conv_lhs => rw [show trunc N f = f - (f - trunc N f) by abel, map_sub, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg]
    exact max_le_max (h z hz) (norm_eval_le _ _ _)
  exact ht _ _

theorem gauss_bound {f : TateDisk p ρ} {C : ℝ} (hρ : ∃ u : ℂ_[p], ‖u‖ = ρ.1)
    (hC : 0 ≤ C) (h : ∀ z hz, ‖eval z hz f‖ ≤ C) : ‖f‖ ≤ C := by
  by_cases hf : f = 0
  · simpa [hf]
  obtain ⟨u,hu⟩ := hρ
  let d := weierstrassDeg f
  let N := p*d+1
  have hd : d < N := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left d (Fact.out : p.Prime).pos)
  have hn : ‖(N : ℂ_[p])‖ = 1 := by
    have hlt : ‖(p:ℂ_[p]) * d‖ < ‖(1 : ℂ_[p])‖ := by
      rw [norm_mul, norm_p_padicComplex, norm_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
        (IsUltrametricDist.norm_natCast_le_one ℂ_[p] d))
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
    rw [show (N : ℂ_[p]) = (p : ℂ_[p])*d+1 by simp [N],
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, norm_one]
  obtain ⟨ζ,hζ⟩ := exists_isPrimitiveRoot_padicComplex (p := p) (K := N) (by omega)
  have hmax : ‖f‖ ≤ max C ‖f - trunc N f‖ := by
    calc
      ‖f‖ = ‖(N : ℂ_[p]) * (f.coeff d * u ^ d)‖ := by
        rw [norm_mul, norm_mul, hn, one_mul, norm_pow, hu]
        exact (norm_coeff_weierstrassDeg hf).symm
      _ ≤ _ := coeff_estimate hd hζ hu f hC h
  exact (le_max_iff.mp hmax).resolve_right (not_le.mpr (tail_lt hf hd))


private theorem attained_rpow (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ∃ t : ℂ_[p], ‖t‖ = (p : ℝ) ^ ((1 : ℝ) / n) := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (p:ℂ_[p])⁻¹ hn
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine ⟨t, (pow_left_inj₀ (norm_nonneg _) (by positivity) hn.ne').mp ?_⟩
  rw [← norm_pow, ht, norm_inv, norm_p_padicComplex, inv_inv,
    ← Real.rpow_natCast, ← Real.rpow_mul hp.le, div_mul_cancel₀ _ (by positivity), Real.rpow_one]

theorem rb_attained (p : ℕ) [Fact p.Prime] : ∃ t : ℂ_[p], ‖t‖ = (rb p).1 := by
  rw [rb_val]
  simpa using attained_rpow p (by decide : 0 < 16)

theorem rc_attained (p : ℕ) [Fact p.Prime] : ∃ t : ℂ_[p], ‖t‖ = (rc p).1 := by
  rw [rc_val]
  have hp := (Fact.out : p.Prime).pos
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using attained_rpow p (show 0 < 16*p by positivity)

private theorem disk_ext {f g : TateDisk p ρ} (hρ : ∃ u : ℂ_[p], ‖u‖ = ρ.1)
    (h : ∀ z hz, eval z hz f = eval z hz g) : f = g := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  exact gauss_bound hρ le_rfl fun z hz => by rw [map_sub, h z hz, sub_self, norm_zero]

theorem rb_ext {f g : TateDisk p (rb p)}
    (h : ∀ z hz, eval z hz f = eval z hz g) : f = g := disk_ext (rb_attained p) h

theorem rc_ext {f g : TateDisk p (rc p)}
    (h : ∀ z hz, eval z hz f = eval z hz g) : f = g := disk_ext (rc_attained p) h

private theorem poly_disk (C : W p →L[ℂ_[p]] ℂ_[p])
    {f : {t : ℂ_[p] // ‖t‖ ≤ ρ.1} → W p} (hf : PolyFam Subtype.val f) :
    ∃ F : TateDisk p ρ, ∀ t : {t : ℂ_[p] // ‖t‖ ≤ ρ.1}, eval t.1 t.2 F = C (f t) := by
  induction hf with
  | zero => exact ⟨0, fun _ => by simp⟩
  | mk v => exact ⟨algebraMap ℂ_[p] _ (C (mk v)), fun t => (eval t.1 t.2).commutes _⟩
  | add _ _ ih ig =>
    obtain ⟨F,hF⟩ := ih
    obtain ⟨G,hG⟩ := ig
    exact ⟨F+G, fun t => by rw [map_add, hF, hG, map_add]⟩
  | sub _ _ ih ig =>
    obtain ⟨F,hF⟩ := ih
    obtain ⟨G,hG⟩ := ig
    exact ⟨F-G, fun t => by rw [map_sub, hF, hG, map_sub]⟩
  | smul a _ ih =>
    obtain ⟨F,hF⟩ := ih
    refine ⟨Polynomial.aeval TateDisk.T a * F, fun t => ?_⟩
    rw [map_mul, hF, map_smul, smul_eq_mul, ← Polynomial.aeval_algHom_apply,
      eval_T]
    rfl

private def ofWeighted : WeightedC0 p ℕ (fun k => PosReal.pow ρ k) →L[ℂ_[p]] TateDisk p ρ :=
  { toFun w := ⟨w⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    cont := TateDisk.toWeightedIsometry.symm.continuous }

private def evalRowCLM (z : ℂ_[p]) (hz : ‖z‖ ≤ ρ.1) : TateDisk p ρ →L[ℂ_[p]] ℂ_[p] :=
  (eval z hz).toLinearMap.mkContinuous 1 fun f => by
    rw [one_mul]
    exact norm_eval_le z hz f

namespace Tower
variable {large : Bool} {A : Params large (Subtype.val : ParamPt p → ℂ_[p])}
  (D : Tower A) (C : W p →L[ℂ_[p]] ℂ_[p])

private theorem exists_row :
    ∃ R : W p →L[ℂ_[p]] TateDisk p (rb p), ∀ t : ParamPt p, ∀ v : W p,
      eval t.1 t.2 (R v) = C (D.P t v) := by
  choose F hF using fun v => poly_disk C (D.poly v)
  have hB (v : Idx) : ‖F v‖ ≤ ‖C‖ * (dworkWeight p 6 (1/6) v).1 := by
    apply gauss_bound (rb_attained p) (mul_nonneg (norm_nonneg _) (dworkWeight p 6 (1/6) v).2.le)
    intro z hz
    let t : ParamPt p := ⟨z,hz⟩
    rw [hF v t]
    refine (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine ((D.P t).le_opNorm _).trans ?_
    have h := mul_le_of_le_one_left (norm_nonneg (FKM.mk v : W p)) (D.step6 t).bound
    simpa only [FKM.mk, DworkSpace.norm_monomial, norm_one, one_mul] using h
  let L := WeightedC0.mkCLM (w := dworkWeight p 6 (1/6))
    (fun v => (F v).toWeighted) ‖C‖ (norm_nonneg _) hB
  let R : W p →L[ℂ_[p]] TateDisk p (rb p) :=
    ofWeighted.comp (L.comp DworkSpace.toWeightedCLM.toContinuousLinearMap)
  refine ⟨R,fun t => ?_⟩
  have he : (evalRowCLM t.1 t.2).comp R = C.comp (D.P t) := by
    apply DworkSpace.clm_eq_of_monomial
    intro v
    change eval t.1 t.2 (ofWeighted (L (WeightedC0.single v 1))) = C (D.P t (FKM.mk v))
    unfold L
    rw [WeightedC0.mkCLM_single, one_smul]
    exact hF v t
  exact fun v => DFunLike.congr_fun he v

/-- A coordinate of the projected vector, analytic in the parameter. -/
def row : W p →L[ℂ_[p]] TateDisk p (rb p) := Classical.choose (D.exists_row C)

theorem eval_row (t : ParamPt p) (v : W p) :
    eval t.1 t.2 (D.row C v) = C (D.P t v) :=
  Classical.choose_spec (D.exists_row C) t v

end Tower
end Dwork.FKM
