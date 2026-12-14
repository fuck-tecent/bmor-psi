import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMBasic

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField NumberField.Units
open NumberField.Units.dirichletUnitTheorem
open scoped Classical
noncomputable section
namespace CMGold

abbrev DIdx (K : Type) [Field K] [NumberField K] :=
  Fin (NumberField.Units.rank K) ⊕ InfinitePlace K

variable {K : Type} [Field K] [NumberField K]

def meanLog (x : Arch K) : ℝ :=
  (∑ v, Real.log ‖x v‖) / (Fintype.card (InfinitePlace K) : ℝ)

def archRadius (x : Arch K) : ℝ :=
  if ∀ v, x v ≠ 0 then Real.exp (meanLog x) else 0

def logBasis (K : Type) [Field K] [NumberField K] :
    Module.Basis (Fin (NumberField.Units.rank K)) ℝ (logSpace K) :=
  basisOfIsMaxRank (isMaxRank_fundSystem K)

def logCoord (x : Arch K) : Fin (NumberField.Units.rank K) → ℝ :=
  (logBasis K).equivFun (fun w => 2 * (Real.log ‖x w.val‖ - meanLog x))

def logLin (t : Fin (NumberField.Units.rank K) → ℝ) (v : InfinitePlace K) : ℝ :=
  ∑ i, t i * Real.log ‖emb (fundSystem K i : 𝓞 K) v‖

theorem arch_emb_ne_zero {x : 𝓞 K} (hx : x ≠ 0) (v : InfinitePlace K) : emb x v ≠ 0 := by
  exact (map_ne_zero_iff _ v.embedding.injective).mpr
    (mt RingOfIntegers.coe_eq_zero_iff.mp hx)

theorem arch_emb_unit_ne_zero (u : (𝓞 K)ˣ) (v : InfinitePlace K) :
    emb (u : 𝓞 K) v ≠ 0 := arch_emb_ne_zero u.ne_zero v

theorem arch_emb_mul (x y : 𝓞 K) : emb (x * y) = emb x * emb y := by
  ext v : 1
  simp [emb]

theorem arch_emb_one : emb (1 : 𝓞 K) = 1 := by
  ext v : 1
  simp [emb]

theorem arch_mul_ne_zero {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0)
    (v : InfinitePlace K) : (x * y) v ≠ 0 := mul_ne_zero (hx v) (hy v)

theorem arch_smul_ne_zero {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r)
    (v : InfinitePlace K) : (r • x) v ≠ 0 := smul_ne_zero hr.ne' (hx v)

theorem meanLog_mul {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    meanLog (x * y) = meanLog x + meanLog y := by
  simp only [meanLog, Pi.mul_apply, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (hx _)) (norm_ne_zero_iff.mpr (hy _)),
    Finset.sum_add_distrib, add_div]

theorem meanLog_smul {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    meanLog (r • x) = Real.log r + meanLog x := by
  have hn : (Fintype.card (InfinitePlace K) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [meanLog, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    Real.log_mul hr.ne' (norm_ne_zero_iff.mpr (hx _)), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hn]

theorem logCoord_mul {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    logCoord (x * y) = logCoord x + logCoord y := by
  rw [logCoord, logCoord, logCoord, ← map_add, meanLog_mul hx hy]
  congr 1
  funext w
  rw [Pi.add_apply, Pi.mul_apply, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (hx w.val)) (norm_ne_zero_iff.mpr (hy w.val))]
  ring

theorem logCoord_smul {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    logCoord (r • x) = logCoord x := by
  rw [logCoord, logCoord, meanLog_smul hx hr]
  congr 1
  funext w
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    Real.log_mul hr.ne' (norm_ne_zero_iff.mpr (hx w.val))]
  ring

theorem archRadius_pos {x : Arch K} (hx : ∀ v, x v ≠ 0) : 0 < archRadius x := by
  rw [archRadius, ite_eq_left hx]
  exact Real.exp_pos _

theorem archRadius_smul {r : ℝ} (hr : 0 < r) (x : Arch K) :
    archRadius (r • x) = r * archRadius x := by
  by_cases hx : ∀ v, x v ≠ 0
  · rw [archRadius, archRadius, ite_eq_left hx, ite_eq_left (arch_smul_ne_zero hx hr),
      meanLog_smul hx hr, Real.exp_add, Real.exp_log hr]
  · have hn : ¬ ∀ v, (r • x) v ≠ 0 := fun h =>
      hx fun v hv => h v (by rw [Pi.smul_apply, hv, smul_zero])
    rw [archRadius, archRadius, ite_eq_right hx, ite_eq_right hn, mul_zero]

variable [IsTotallyComplex K]

theorem arch_sum_log_unit (u : (𝓞 K)ˣ) :
    ∑ v, Real.log ‖emb (u : 𝓞 K) v‖ = 0 := by
  have h := sum_mult_mul_log u
  simp only [IsTotallyComplex.mult_eq, Nat.cast_ofNat, ← Finset.mul_sum] at h
  simp only [emb, InfinitePlace.norm_embedding_eq]
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem meanLog_unit (u : (𝓞 K)ˣ) : meanLog (emb (u : 𝓞 K)) = 0 := by
  rw [meanLog, arch_sum_log_unit, zero_div]

theorem archRadius_unit_mul (u : (𝓞 K)ˣ) (x : Arch K) :
    archRadius (emb (u : 𝓞 K) * x) = archRadius x := by
  by_cases hx : ∀ v, x v ≠ 0
  · rw [archRadius, archRadius, ite_eq_left hx,
      ite_eq_left (arch_mul_ne_zero (arch_emb_unit_ne_zero u) hx),
      meanLog_mul (arch_emb_unit_ne_zero u) hx, meanLog_unit, zero_add]
  · have hn : ¬ ∀ v, (emb (u : 𝓞 K) * x) v ≠ 0 := fun h =>
      hx fun v hv => h v (by rw [Pi.mul_apply, hv, mul_zero])
    rw [archRadius, archRadius, ite_eq_right hx, ite_eq_right hn]

theorem logCoord_unit (u : (𝓞 K)ˣ) :
    logCoord (emb (u : 𝓞 K)) = (logBasis K).equivFun (logEmbedding K (Additive.ofMul u)) := by
  rw [logCoord, meanLog_unit]
  congr 1
  funext w
  simp only [emb, InfinitePlace.norm_embedding_eq, sub_zero, logEmbedding_component,
    IsTotallyComplex.mult_eq, Nat.cast_ofNat]

theorem logCoord_fund (i j : Fin (NumberField.Units.rank K)) :
    logCoord (emb (fundSystem K i : 𝓞 K)) j = if i = j then 1 else 0 := by
  rw [logCoord_unit, logBasis, ← basisOfIsMaxRank_apply (isMaxRank_fundSystem K),
    Module.Basis.equivFun_self]

theorem logCoord_torsion {u : (𝓞 K)ˣ} (hu : u ∈ torsion K) :
    logCoord (emb (u : 𝓞 K)) = 0 := by
  rw [logCoord_unit, logEmbedding_eq_zero_iff.mpr hu, map_zero]

theorem sum_logLin (t : Fin (NumberField.Units.rank K) → ℝ) :
    ∑ v, logLin t v = 0 := by
  unfold logLin
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, arch_sum_log_unit, mul_zero, Finset.sum_const_zero]

theorem logLin_apply (t : Fin (NumberField.Units.rank K) → ℝ)
    (w : {v : InfinitePlace K // v ≠ w₀}) :
    (logBasis K).equivFun.symm t w = 2 * logLin t w.val := by
  rw [Module.Basis.equivFun_symm_apply, Finset.sum_apply, logLin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, logBasis, basisOfIsMaxRank_apply, logEmbedding_component,
    IsTotallyComplex.mult_eq, emb, InfinitePlace.norm_embedding_eq]
  push_cast
  ring

theorem logLin_logCoord (x : Arch K) (v : InfinitePlace K) :
    logLin (logCoord x) v = Real.log ‖x v‖ - meanLog x := by
  have hother : ∀ w : InfinitePlace K, w ≠ w₀ →
      logLin (logCoord x) w = Real.log ‖x w‖ - meanLog x := by
    intro w hw
    have h := logLin_apply (logCoord x) ⟨w, hw⟩
    rw [logCoord, LinearEquiv.symm_apply_apply] at h
    exact (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h.symm)
  by_cases hv : v = w₀
  · subst v
    let f : InfinitePlace K → ℝ := fun w => Real.log ‖x w‖ - meanLog x
    have hf : ∑ w, f w = 0 := by
      have hn : (Fintype.card (InfinitePlace K) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, meanLog, mul_div_cancel₀ _ hn, sub_self]
    have he : (∑ w, logLin (logCoord x) w) = ∑ w, f w := (sum_logLin _).trans hf.symm
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, Fintype.sum_eq_add_sum_subtype_ne f w₀] at he
    have he' : ∑ w : {v : InfinitePlace K // v ≠ w₀}, logLin (logCoord x) w.val =
        ∑ w : {v : InfinitePlace K // v ≠ w₀}, f w.val :=
      Finset.sum_congr rfl fun w _ => hother w.val w.prop
    rw [he'] at he
    exact add_right_cancel he
  · exact hother _ hv

theorem archRadius_emb (x : 𝓞 K) :
    archRadius (emb x) = (nrm x : ℝ) ^ (1 / (deg K : ℝ)) := by
  have hd : 0 < (deg K : ℝ) := by exact_mod_cast deg_pos K
  by_cases hx : x = 0
  · subst x
    have h : ¬ ∀ v, emb (0 : 𝓞 K) v ≠ 0 := fun hn => hn w₀ (by simp [emb])
    rw [archRadius, ite_eq_right h, nrm_eq_zero.mpr rfl, Nat.cast_zero,
      Real.zero_rpow (by positivity : (1 : ℝ) / (deg K : ℝ) ≠ 0)]
  have hn : 0 < (nrm x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hx))
  have hp : (nrm x : ℝ) = ∏ w : InfinitePlace K, ‖emb x w‖ ^ 2 := by
    have hp := InfinitePlace.prod_eq_abs_norm (x : K)
    rw [← Algebra.coe_norm_int] at hp
    simp only [IsTotallyComplex.mult_eq, Rat.cast_abs, Rat.cast_intCast] at hp
    rw [nrm, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    simp only [emb, InfinitePlace.norm_embedding_eq]
    exact hp.symm
  have hdeg : (deg K : ℝ) = (Fintype.card (InfinitePlace K) : ℝ) * 2 := by
    rw [deg_eq, ← InfinitePlace.sum_mult_eq]
    simp [IsTotallyComplex.mult_eq]
  rw [archRadius, ite_eq_left (arch_emb_ne_zero hx), Real.rpow_def_of_pos hn, hp,
    Real.log_prod (fun w _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (arch_emb_ne_zero hx w)))]
  simp only [Real.log_pow, Nat.cast_ofNat, ← Finset.mul_sum, hdeg, meanLog]
  congr 1
  ring

end CMGold
end
