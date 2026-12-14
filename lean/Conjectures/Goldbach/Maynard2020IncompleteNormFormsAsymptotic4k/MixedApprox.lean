import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ArchApprox
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ArchLattice
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticeDefs
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.RaySiegelFamily

/- 据 gfhdhytghd 的 ArchLogs、ArchDirection（6e2fb3b1，Apache-2.0）改写。
   在实、复无穷位共存时，对数投影按各无穷位重数加权。 -/
namespace MaynardMixedModes

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem CMGold
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K]

def weightedMean (x : Arch K) : ℝ :=
  (∑ v : InfinitePlace K, (v.mult:ℝ) * Real.log ‖x v‖) / (deg K : ℝ)

def weightedCoord (x : Arch K) : Fin (NumberField.Units.rank K) → ℝ :=
  (logBasis K).equivFun (fun w => (w.val.mult:ℝ) * (Real.log ‖x w.val‖ - weightedMean x))

theorem sum_mult (K : Type) [Field K] [NumberField K] :
    ∑ v : InfinitePlace K, (v.mult:ℝ) = (deg K:ℝ) := by
  rw [←Nat.cast_sum,InfinitePlace.sum_mult_eq,deg_eq]

theorem weightedMean_mul {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    weightedMean (x*y) = weightedMean x + weightedMean y := by
  simp only [weightedMean, Pi.mul_apply,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (hx _)) (norm_ne_zero_iff.mpr (hy _)),
    mul_add, Finset.sum_add_distrib, add_div]

theorem weightedMean_smul {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    weightedMean (r • x) = Real.log r + weightedMean x := by
  have hn : (deg K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (deg_pos K).ne'
  simp only [weightedMean, Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    Real.log_mul hr.ne' (norm_ne_zero_iff.mpr (hx _)),mul_add,Finset.sum_add_distrib,
    ←Finset.sum_mul,sum_mult,add_div,mul_div_cancel_left₀ _ hn]

theorem weightedMean_unit (u : (𝓞 K)ˣ) : weightedMean (emb (u:𝓞 K)) = 0 := by
  simp only [weightedMean,emb,InfinitePlace.norm_embedding_eq]
  exact div_eq_zero_iff.mpr (Or.inl (sum_mult_mul_log u))

theorem weightedCoord_unit (u : (𝓞 K)ˣ) :
    weightedCoord (emb (u:𝓞 K)) = (logBasis K).equivFun (logEmbedding K (Additive.ofMul u)) := by
  rw [weightedCoord,weightedMean_unit]
  congr 1
  funext w
  simp only [emb, InfinitePlace.norm_embedding_eq, sub_zero, logEmbedding_component]

theorem weighted_sum_logLin (t : Fin (NumberField.Units.rank K) → ℝ) :
    ∑ v : InfinitePlace K, (v.mult:ℝ) * logLin t v = 0 := by
  have hunit (u : (𝓞 K)ˣ) :
      ∑ v : InfinitePlace K, (v.mult:ℝ) * Real.log ‖emb (u:𝓞 K) v‖ = 0 := by
    simp only [emb, InfinitePlace.norm_embedding_eq]
    exact sum_mult_mul_log u
  unfold logLin
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => by
    simp_rw [mul_left_comm _ (t i),←Finset.mul_sum,hunit,mul_zero]

theorem logLin_apply_mixed (t : Fin (NumberField.Units.rank K) → ℝ)
    (w : {v : InfinitePlace K // v ≠ w₀}) :
    (logBasis K).equivFun.symm t w = (w.val.mult:ℝ) * logLin t w.val := by
  rw [Module.Basis.equivFun_symm_apply,Finset.sum_apply,logLin,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,logBasis,basisOfIsMaxRank_apply,logEmbedding_component,
    emb,InfinitePlace.norm_embedding_eq,mul_left_comm]

theorem logLin_weightedCoord (x : Arch K) (v : InfinitePlace K) :
    logLin (weightedCoord x) v = Real.log ‖x v‖ - weightedMean x := by
  let f (w : InfinitePlace K) := (w.mult:ℝ) * (Real.log ‖x w‖ - weightedMean x)
  let g (w : InfinitePlace K) := (w.mult:ℝ) * logLin (weightedCoord x) w
  have hother (w : InfinitePlace K) (hw : w ≠ w₀) : g w = f w := by
    have h := logLin_apply_mixed (weightedCoord x) ⟨w,hw⟩
    rw [weightedCoord,LinearEquiv.symm_apply_apply] at h
    exact h.symm
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr InfinitePlace.mult_ne_zero : (v.mult:ℝ) ≠ 0)
  change g v = f v
  by_cases hv : v = w₀
  · subst v
    have hn : (deg K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (deg_pos K).ne'
    have hf : ∑ w, f w = 0 := by
      simp only [f,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,sum_mult,
        weightedMean,mul_div_cancel₀ _ hn,sub_self]
    have he : ∑ w, g w = ∑ w, f w := (weighted_sum_logLin _).trans hf.symm
    rw [Fintype.sum_eq_add_sum_subtype_ne g w₀,Fintype.sum_eq_add_sum_subtype_ne f w₀] at he
    have he' : ∑ w : {v : InfinitePlace K // v ≠ w₀}, g w.val =
        ∑ w : {v : InfinitePlace K // v ≠ w₀}, f w.val :=
      Finset.sum_congr rfl fun w _ => hother w.val w.prop
    rw [he'] at he
    exact add_right_cancel he
  exact hother _ hv

theorem weightedCoord_mul {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    weightedCoord (x * y) = weightedCoord x + weightedCoord y := by
  rw [weightedCoord, weightedCoord, weightedCoord, ← map_add, weightedMean_mul hx hy]
  congr 1
  funext w
  rw [Pi.add_apply, Pi.mul_apply, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (hx w.val)) (norm_ne_zero_iff.mpr (hy w.val))]
  ring

theorem weightedCoord_smul {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    weightedCoord (r • x) = weightedCoord x := by
  rw [weightedCoord, weightedCoord, weightedMean_smul hx hr]
  congr 1
  funext w
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    Real.log_mul hr.ne' (norm_ne_zero_iff.mpr (hx w.val))]
  ring


theorem weightedCoord_fund (i j : Fin (NumberField.Units.rank K)) :
    weightedCoord (emb (fundSystem K i : 𝓞 K)) j = if i = j then 1 else 0 := by
  rw [weightedCoord_unit, logBasis, ← basisOfIsMaxRank_apply (isMaxRank_fundSystem K),
    Module.Basis.equivFun_self]

def mixedDir (x : Arch K) : DIdx K → ℝ :=
  Sum.elim (weightedCoord x) (fun v => unitPhase (x v) - phaseLin (weightedCoord x) v)

theorem mixedDir_smul {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    mixedDir (r • x) = mixedDir x := by
  simp only [mixedDir, weightedCoord_smul hx hr, Pi.smul_apply, Complex.real_smul,
    unitPhase, Complex.arg_real_mul _ hr]

theorem dirE_mixedDir_mul {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0)
    (i : DIdx K) :
    circleE (mixedDir (x * y) i) = circleE (mixedDir x i) * circleE (mixedDir y i) := by
  cases i with
  | inl j => simp [mixedDir, weightedCoord_mul hx hy, circleE_add]
  | inr v =>
    simp only [mixedDir, Sum.elim_inr, Pi.mul_apply, weightedCoord_mul hx hy, phaseLin_add,
      dirE_sub, dirE_unitPhase_mul (hx v) (hy v), circleE_add]
    ring

theorem mixedWave_mul (m : DIdx K → ℤ) {x y : Arch K} (hx : ∀ v, x v ≠ 0)
    (hy : ∀ v, y v ≠ 0) :
    fourierWave m (mixedDir (x * y)) = fourierWave m (mixedDir x) * fourierWave m (mixedDir y) := by
  simp only [fourierWave, dirE_sum, dirE_int_mul, dirE_mixedDir_mul hx hy,
    mul_zpow, Finset.prod_mul_distrib]

theorem mixedDir_fund (j : Fin (NumberField.Units.rank K)) :
    mixedDir (emb (fundSystem K j : 𝓞 K)) = Pi.single (Sum.inl j) 1 := by
  funext i
  cases i with
  | inl i => simp [mixedDir, weightedCoord_fund, Pi.single_apply, eq_comm]
  | inr v => simp [mixedDir, phaseLin, weightedCoord_fund, ite_mul]

theorem archPoint_mixedDir {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    archPoint (mixedDir x) = Real.exp (-weightedMean x) • x := by
  funext v
  simp only [archPoint, mixedDir, Sum.elim_inl, Sum.elim_inr, sub_add_cancel,
    logLin_weightedCoord, Pi.smul_apply, Complex.real_smul]
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (norm_pos_iff.mpr (hx v)), Complex.ofReal_mul,
    mul_comm (‖x v‖ : ℂ), mul_assoc, dirE_unitPhase]

theorem weightedMean_archPoint (s : DIdx K → ℝ) : weightedMean (archPoint s) = 0 := by
  simp only [weightedMean,norm_archPoint,Real.log_exp,weighted_sum_logLin,zero_div]

theorem weightedMean_emb {z : 𝓞 K} (hz : z ≠ 0) :
    weightedMean (emb z) = Real.log (nrm z : ℝ)/(deg K:ℝ) := by
  have h := prod_norm_emb z
  unfold weightedMean
  rw [← h,Real.log_prod (fun v _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (emb_ne_zero hz v)))]
  simp only [Real.log_pow]

theorem exp_weightedMean_emb {z : 𝓞 K} (hz : z ≠ 0) :
    Real.exp (weightedMean (emb z)) = (nrm z:ℝ)^(1/(deg K:ℝ)) := by
  have hn : 0 < (nrm z:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hz))
  rw [weightedMean_emb hz,Real.rpow_def_of_pos hn,mul_one_div]

end
end MaynardMixedModes

/- 据 gfhdhytghd 的 ArchModes、ArchLipschitz（6e2fb3b1，Apache-2.0）改写。
   对实复混合无穷位，单位坐标的权重是各自的实维数。 -/
namespace MaynardMixedModes

open NumberField NumberField.Units CMGold
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : 𝓞 K}

def mixedMode (χ : QChar d) (m : DIdx K → ℤ) (x : Arch K) : ℂ :=
  fourierWave m (mixedDir x) * circleE (-charLin χ (weightedCoord x))

def MixedCompat (χ : QChar d) (m : DIdx K → ℤ) : Prop :=
  ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * mixedMode χ m (emb (u : 𝓞 K)) = 1

theorem mixedMode_norm (χ : QChar d) (m : DIdx K → ℤ) (x : Arch K) :
    ‖mixedMode χ m x‖ = 1 := by
  rw [mixedMode, norm_mul, norm_fourierWave, norm_circleE, one_mul]

theorem mixedMode_ne_zero (χ : QChar d) (m : DIdx K → ℤ) (x : Arch K) :
    mixedMode χ m x ≠ 0 := norm_ne_zero_iff.mp (by rw [mixedMode_norm]; norm_num)

theorem mixedMode_mul (χ : QChar d) (m : DIdx K → ℤ) {x y : Arch K}
    (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    mixedMode χ m (x*y) = mixedMode χ m x * mixedMode χ m y := by
  rw [mixedMode, mixedMode, mixedMode, mixedWave_mul m hx hy, weightedCoord_mul hx hy,
    charLin_add, neg_add, circleE_add, mul_mul_mul_comm]

theorem mixedMode_scale (χ : QChar d) (m : DIdx K → ℤ) {x : Arch K}
    (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    mixedMode χ m (r • x) = mixedMode χ m x := by
  rw [mixedMode, mixedMode, mixedDir_smul hx hr, weightedCoord_smul hx hr]

theorem mixedMode_apply_one (χ : QChar d) (m : DIdx K → ℤ) : mixedMode χ m 1 = 1 := by
  have h : ∀ v, (1 : Arch K) v ≠ 0 := fun _ => one_ne_zero
  apply mul_left_cancel₀ (mixedMode_ne_zero χ m 1)
  rw [← mixedMode_mul χ m h h, mul_one, mul_one]

def mixedUnit (χ : QChar d) (m : DIdx K → ℤ) : (𝓞 K)ˣ →* ℂ where
  toFun u := qCharEval χ (u : 𝓞 K) * mixedMode χ m (emb (u : 𝓞 K))
  map_one' := by rw [Units.val_one, qCharEval_one, arch_emb_one, mixedMode_apply_one, one_mul]
  map_mul' u v := by
    rw [Units.val_mul, qCharEval_mul, arch_emb_mul,
      mixedMode_mul χ m (arch_emb_unit_ne_zero u) (arch_emb_unit_ne_zero v), mul_mul_mul_comm]

theorem mixedUnit_apply (χ : QChar d) (m : DIdx K → ℤ) (u : (𝓞 K)ˣ) :
    mixedUnit χ m u = qCharEval χ (u : 𝓞 K) * mixedMode χ m (emb (u : 𝓞 K)) := rfl

theorem mixedUnit_fund (hd : d ≠ 0) (χ : QChar d) (m : DIdx K → ℤ)
    (j : Fin (NumberField.Units.rank K)) : mixedUnit χ m (fundSystem K j) = 1 := by
  have he : fourierWave m (Pi.single (Sum.inl j) 1) = 1 := by
    have hi (n : ℤ) : circleE (n : ℝ) = 1 := by
      simpa [dirE_one] using dirE_int_mul n 1
    simp [fourierWave, Pi.single_apply, mul_ite, hi]
  have hlog : weightedCoord (emb (fundSystem K j : 𝓞 K)) = Pi.single j 1 := by
    funext i
    simp [weightedCoord_fund, Pi.single_apply, eq_comm]
  rw [mixedUnit_apply, mixedMode, mixedDir_fund, he, one_mul, hlog, dirE_neg, charLin_basis hd,
    mul_inv_cancel₀ ((qCharEval_ne_zero_iff χ _).mpr (qIsCoprime_unit d (fundSystem K j)))]

theorem mixedCompat_iff_torsion (hd : d ≠ 0) (χ : QChar d) (m : DIdx K → ℤ) :
    MixedCompat χ m ↔ ∀ ζ : torsion K, mixedUnit χ m ζ.val = 1 := by
  refine ⟨fun h ζ => h ζ.val, fun h => ?_⟩
  have hk : ⊤ ≤ (mixedUnit χ m).ker := by
    rw [← closure_fundSystem_sup_torsion_eq_top K, sup_le_iff, Subgroup.closure_le]
    refine ⟨?_, fun u hu => MonoidHom.mem_ker.mpr (h ⟨u, hu⟩)⟩
    rintro _ ⟨i, rfl⟩
    exact MonoidHom.mem_ker.mpr (mixedUnit_fund hd χ m i)
  intro u
  exact MonoidHom.mem_ker.mp (hk (Subgroup.mem_top u))

theorem sum_mixedUnit_torsion [Fintype (torsion K)] (hd : d ≠ 0) (χ : QChar d) (m : DIdx K → ℤ) :
    ∑ ζ : torsion K, mixedUnit χ m ζ.val =
      if MixedCompat χ m then (Fintype.card (torsion K) : ℂ) else 0 := by
  by_cases h : MixedCompat χ m
  · rw [ite_eq_left h]
    simp only [(mixedCompat_iff_torsion hd χ m).mp h, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  rw [ite_eq_right h]
  obtain ⟨ζ, hζ⟩ := not_forall.mp (mt (mixedCompat_iff_torsion hd χ m).mpr h)
  have hm : mixedUnit χ m ζ.val * ∑ w : torsion K, mixedUnit χ m w.val =
      ∑ w : torsion K, mixedUnit χ m w.val := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ζ) _ _ fun w => (map_mul _ _ _).symm
  exact (mul_eq_zero.mp (show (mixedUnit χ m ζ.val - 1) *
      (∑ w : torsion K, mixedUnit χ m w.val) = 0 by rw [sub_mul, hm, one_mul, sub_self])).resolve_left
        (sub_ne_zero.mpr hζ)

private theorem dir_product_diff {a b c d : ℂ} (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  rw [show a * b - c * d = (a - c) * d + a * (b - d) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, ha, hd, mul_one, one_mul]

private theorem dir_prod_diff {ι : Type} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i, ‖f i‖ = 1) (hg : ∀ i, ‖g i‖ = 1) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (dir_product_diff (hf i) (by simp [norm_prod, hg])).trans (add_le_add le_rfl ih)

private theorem dir_pow_diff {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * ‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (dir_product_diff (by rw [norm_pow, ha, one_pow]) hb).trans (add_le_add ih le_rfl)

private theorem dir_zpow_diff {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (m : ℤ) :
    ‖a ^ m - b ^ m‖ ≤ |(m : ℝ)| * ‖a-b‖ := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa using dir_pow_diff ha hb n
  · have ha' : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
    have hb' : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; norm_num)
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_sub_inv (pow_ne_zero _ ha')
      (pow_ne_zero _ hb'), norm_div, norm_mul, norm_pow, norm_pow, ha, hb, one_pow, mul_one,
      div_one, norm_sub_rev]
    simpa using dir_pow_diff ha hb n

private theorem arch_log_diff_aux {z w : ℂ} {r : ℝ} (hr : 0 < r) (hz : r ≤ ‖z‖)
    (hw : r ≤ ‖w‖) : Real.log ‖z‖ - Real.log ‖w‖ ≤ ‖z-w‖ / r := by
  have hz' := hr.trans_le hz
  have hw' := hr.trans_le hw
  rw [← Real.log_div hz'.ne' hw'.ne']
  calc
    _ ≤ ‖z‖ / ‖w‖ - 1 := Real.log_le_sub_one_of_pos (div_pos hz' hw')
    _ = (‖z‖ - ‖w‖) / ‖w‖ := by rw [sub_div, div_self hw'.ne']
    _ ≤ ‖z-w‖ / ‖w‖ := div_le_div_of_nonneg_right (norm_sub_norm_le z w) hw'.le
    _ ≤ ‖z-w‖ / r := div_le_div_of_nonneg_left (norm_nonneg _) hr hw

private theorem arch_log_diff {x y : Arch K} {r : ℝ} (hr : 0 < r)
    (hx : ∀ v, r ≤ ‖x v‖) (hy : ∀ v, r ≤ ‖y v‖) (v : InfinitePlace K) :
    |Real.log ‖x v‖ - Real.log ‖y v‖| ≤ ‖x-y‖ / r := by
  have hxy : ‖x v - y v‖ / r ≤ ‖x-y‖ / r :=
    div_le_div_of_nonneg_right (norm_le_pi_norm (x-y) v) hr.le
  refine abs_sub_le_iff.mpr ⟨(arch_log_diff_aux hr (hx v) (hy v)).trans hxy, ?_⟩
  have h := arch_log_diff_aux hr (hy v) (hx v)
  rw [norm_sub_rev (y v)] at h
  exact h.trans hxy

theorem weightedMean_lipschitz {x y : Arch K} {r : ℝ} (hr : 0 < r)
    (hx : ∀ v, r ≤ ‖x v‖) (hy : ∀ v, r ≤ ‖y v‖) :
    |weightedMean x - weightedMean y| ≤ ‖x-y‖ / r := by
  have hn : 0 < (deg K:ℝ) := Nat.cast_pos.mpr (deg_pos K)
  rw [weightedMean,weightedMean,← sub_div,abs_div,abs_of_pos hn,div_le_iff₀ hn,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ v : InfinitePlace K, (v.mult:ℝ)*(‖x-y‖ / r) := by
      apply Finset.sum_le_sum
      intro v _
      rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (arch_log_diff hr hx hy v) (Nat.cast_nonneg _)
    _ = _ := by rw [←Finset.sum_mul,sum_mult,mul_comm]

theorem weightedCoord_lipschitz (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : Arch K) (r : ℝ), 0 < r →
      (∀ v, r ≤ ‖x v‖) → (∀ v, r ≤ ‖y v‖) →
      ‖weightedCoord x - weightedCoord y‖ ≤ C * (‖x-y‖ / r) := by
  let T := (logBasis K).equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨‖T‖ * 4, by positivity, fun x y r hr hx hy => ?_⟩
  let f (z : Arch K) : dirichletUnitTheorem.logSpace K :=
    fun w => (w.val.mult:ℝ) * (Real.log ‖z w.val‖ - weightedMean z)
  change ‖T (f x) - T (f y)‖ ≤ _
  rw [← map_sub, mul_assoc]
  refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro w
  rw [Real.norm_eq_abs, Pi.sub_apply]
  dsimp only [f]
  have h₁ := abs_le.mp (arch_log_diff hr hx hy w.val)
  have h₂ := abs_le.mp (weightedMean_lipschitz hr hx hy)
  rw [InfinitePlace.mult]
  split <;> norm_num <;> rw [abs_le] <;> constructor <;>
    linarith only [h₁.1,h₁.2,h₂.1,h₂.2,show 0 ≤ ‖x-y‖/r by positivity]

private theorem dirE_neg_diff (s t : ℝ) :
    ‖circleE (-s) - circleE (-t)‖ ≤ 2 * Real.pi * |s-t| := by
  simpa only [neg_sub_neg, abs_sub_comm t s] using dirE_lipschitz (-s) (-t)

private theorem mixedDir_phase_diff {x y : Arch K} {r : ℝ} (hr : 0 < r)
    (hx : ∀ v, r ≤ ‖x v‖) (i : DIdx K) :
    ‖circleE (mixedDir x i) - circleE (mixedDir y i)‖ ≤
      2 * (‖x-y‖ / r) + 2 * Real.pi *
      (((NumberField.Units.rank K : ℝ) + 1) * ‖weightedCoord x - weightedCoord y‖) := by
  have hl : (NumberField.Units.rank K : ℝ) ≤ (NumberField.Units.rank K : ℝ) + 1 := by
    linarith only
  cases i with
  | inl j =>
    simp only [mixedDir, Sum.elim_inl]
    refine (dirE_lipschitz _ _).trans ?_
    refine le_add_of_nonneg_of_le (by positivity) ?_
    refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
    have h := norm_le_pi_norm (weightedCoord x - weightedCoord y) j
    rw [Real.norm_eq_abs, Pi.sub_apply] at h
    exact h.trans (le_mul_of_one_le_left (norm_nonneg _) (by simp))
  | inr v =>
    simp only [mixedDir, Sum.elim_inr, sub_eq_add_neg _ (phaseLin _ _),
      circleE_add]
    refine (dir_product_diff (norm_circleE _) (norm_circleE _)).trans (add_le_add ?_ ?_)
    · refine (dirE_unitPhase_lipschitz hr (hx v)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (norm_le_pi_norm (x-y) v) hr.le) (by norm_num)
    · refine (dirE_neg_diff _ _).trans (mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le)
      exact (phaseLin_lipschitz _ _ _).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

private theorem dirWave_diff (m : DIdx K → ℤ) (s t : DIdx K → ℝ) {E : ℝ}
    (h : ∀ i, ‖circleE (s i) - circleE (t i)‖ ≤ E) :
    ‖fourierWave m s - fourierWave m t‖ ≤
      Fintype.card (DIdx K) * (‖fun i => (m i : ℝ)‖ * E) := by
  simp only [fourierWave, dirE_sum, dirE_int_mul]
  refine (dir_prod_diff _ _ _ (fun i => by simp [norm_zpow, norm_circleE])
    (fun i => by simp [norm_zpow, norm_circleE])).trans ?_
  calc
    _ ≤ ∑ _ : DIdx K, ‖fun i => (m i : ℝ)‖ * E := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (dir_zpow_diff (norm_circleE _) (norm_circleE _) _).trans ?_
      have hmi := norm_le_pi_norm (fun j => (m j : ℝ)) i
      rw [Real.norm_eq_abs] at hmi
      exact mul_le_mul hmi (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp

/-- Each component stays at distance at least r from zero. On this region
the frequency dependence of the Lipschitz constant is at most linear. -/
theorem mixedMode_lipschitz (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : 𝓞 K} (χ : QChar d) (m : DIdx K → ℤ)
      (x y : Arch K) (r : ℝ), 0 < r → (∀ v, r ≤ ‖x v‖) → (∀ v, r ≤ ‖y v‖) →
        ‖mixedMode χ m x - mixedMode χ m y‖ ≤ C * (‖fun i => (m i : ℝ)‖ + 1) * ‖x-y‖ / r := by
  obtain ⟨A, hA, hlog⟩ := weightedCoord_lipschitz K
  let R : ℝ := NumberField.Units.rank K
  let N : ℝ := Fintype.card (DIdx K)
  let Q := 2 + 2 * Real.pi * ((R + 1) * A)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hQ : 1 ≤ Q := by dsimp [Q]; exact le_add_of_le_of_nonneg (by norm_num) (by positivity)
  refine ⟨(N + 1) * Q, one_le_mul_of_one_le_of_one_le (by linarith only [hN]) hQ,
    fun {d} χ m x y r hr hx hy => ?_⟩
  let D := ‖x-y‖ / r
  let M := ‖fun i => (m i : ℝ)‖
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hM : 0 ≤ M := norm_nonneg _
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  have hmajor : 2 * D + 2 * Real.pi * ((R + 1) * ‖weightedCoord x - weightedCoord y‖) ≤ Q * D := by
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hlog x y r hr hx hy) (by positivity : 0 ≤ R + 1))
        Real.two_pi_pos.le)).trans_eq ?_
    dsimp only [Q, D]
    ring
  have hphase : ∀ i, ‖circleE (mixedDir x i) - circleE (mixedDir y i)‖ ≤ Q * D :=
    fun i => (mixedDir_phase_diff hr hx i).trans hmajor
  have htwist : ‖circleE (-charLin χ (weightedCoord x)) - circleE (-charLin χ (weightedCoord y))‖ ≤ Q * D := by
    refine (dirE_neg_diff _ _).trans (le_trans ?_ hmajor)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
    exact (charLin_lipschitz _ _ _).trans
      (mul_le_mul_of_nonneg_right (by dsimp [R]; linarith only) (norm_nonneg _))
  rw [mixedMode, mixedMode]
  calc
    _ ≤ N * (M * (Q * D)) + Q * D :=
      (dir_product_diff (norm_fourierWave _ _) (norm_circleE _)).trans
        (add_le_add (dirWave_diff m _ _ hphase) htwist)
    _ = (N * M + 1) * Q * D := by ring
    _ ≤ ((N + 1) * (M + 1)) * Q * D := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hQ0) hD
      nlinarith only [hN, hM]
    _ = _ := by dsimp only [M, D]; ring


theorem mixedMode_good (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : 𝓞 K} (χ : QChar d) (m : DIdx K → ℤ),
      GoodMode (mixedMode χ m) (C*(‖fun i => (m i:ℝ)‖+1)) := by
  obtain ⟨C,hC,h⟩ := mixedMode_lipschitz K
  refine ⟨C,hC,fun χ m => ?_⟩
  exact ⟨one_le_mul_of_one_le_of_one_le hC (le_add_of_nonneg_left (norm_nonneg _)),
    fun x _ => mixedMode_norm χ m x,fun hx hy => mixedMode_mul χ m hx hy,
    fun _ hx _ hr => mixedMode_scale χ m hx hr,h χ m⟩

end
end MaynardMixedModes

/- 据 gfhdhytghd 的 ArchApproxCore、ArchApprox（6e2fb3b1，Apache-2.0）改写。
   由自由单位上的周期性和根单位平均得到兼容频率。有限特征仅需在单位上转到主模。 -/
namespace MaynardMixedModes
open NumberField NumberField.Units CMGold MaynardFiniteRay
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K]

section Element

variable {d : 𝓞 K}

theorem mixedLift_approx (χ : QChar d) (F : Arch K → ℂ)
    (hs : ∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ r : ℝ, 0 < r → F (r • x) = F x)
    (S : Finset (DIdx K → ℤ)) (c : (DIdx K → ℤ) → ℂ) {E : ℝ}
    (ha : ∀ s, ‖archLift χ F s - ∑ m ∈ S, c m * fourierWave m s‖ ≤ E)
    (x : Arch K) (hx : ∀ v, x v ≠ 0) :
    ‖F x - ∑ m ∈ S, c m * mixedMode χ m x‖ ≤ E := by
  have h := ha (mixedDir x)
  have he : archLift χ F (mixedDir x) = circleE (charLin χ (weightedCoord x)) * F x := by
    rw [archLift, archPoint_mixedDir hx, hs x hx _ (Real.exp_pos _)]
    rfl
  rw [he] at h
  let p := circleE (charLin χ (weightedCoord x))
  have hp : ‖p‖ = 1 := norm_circleE _
  have hterm : ∀ m, p * (c m * mixedMode χ m x) = c m * fourierWave m (mixedDir x) := by
    intro m
    rw [mixedMode, dirE_neg]
    change p * (c m * (fourierWave m (mixedDir x) * p⁻¹)) = _
    have hn : p ≠ 0 := dirE_ne_zero _
    field_simp
  rw [← one_mul ‖F x - _‖, ← hp, ← norm_mul, mul_sub, Finset.mul_sum]
  simp only [hterm]
  exact h

theorem mixed_project_sum [Fintype (torsion K)] (hd : d ≠ 0) (χ : QChar d)
    (S : Finset (DIdx K → ℤ)) (c : (DIdx K → ℤ) → ℂ)
    (x : Arch K) (hx : ∀ v, x v ≠ 0) :
    (∑ ζ : torsion K, qCharEval χ (ζ.val : 𝓞 K) *
        ∑ m ∈ S, c m * mixedMode χ m (emb (ζ.val : 𝓞 K) * x)) =
      (Fintype.card (torsion K) : ℂ) *
        ∑ m ∈ S, (if MixedCompat χ m then c m else 0) * mixedMode χ m x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have ht : ∀ ζ : torsion K, qCharEval χ (ζ.val : 𝓞 K) *
        (c m * mixedMode χ m (emb (ζ.val : 𝓞 K) * x)) =
      mixedUnit χ m ζ.val * (c m * mixedMode χ m x) := by
    intro ζ
    rw [mixedMode_mul χ m (arch_emb_unit_ne_zero ζ.val) hx, mixedUnit_apply]
    ring
  simp only [ht, ← Finset.sum_mul, sum_mixedUnit_torsion hd]
  split_ifs <;> simp

theorem mixed_project_approx (hd : d ≠ 0) (χ : QChar d) (F : Arch K → ℂ)
    (hu : ∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ u : (𝓞 K)ˣ,
      qCharEval χ (u : 𝓞 K) * F (emb (u : 𝓞 K) * x) = F x)
    (S : Finset (DIdx K → ℤ)) (c : (DIdx K → ℤ) → ℂ) {E : ℝ}
    (ha : ∀ x : Arch K, (∀ v, x v ≠ 0) → ‖F x - ∑ m ∈ S, c m * mixedMode χ m x‖ ≤ E)
    (x : Arch K) (hx : ∀ v, x v ≠ 0) :
    ‖F x - ∑ m ∈ S, (if MixedCompat χ m then c m else 0) * mixedMode χ m x‖ ≤ E := by
  let : Fintype (torsion K) := Fintype.ofFinite _
  have hc : 0 < (Fintype.card (torsion K) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let R (y : Arch K) := F y - ∑ m ∈ S, c m * mixedMode χ m y
  have he : (Fintype.card (torsion K) : ℂ) *
      (F x - ∑ m ∈ S, (if MixedCompat χ m then c m else 0) * mixedMode χ m x) =
        ∑ ζ : torsion K, qCharEval χ (ζ.val : 𝓞 K) * R (emb (ζ.val : 𝓞 K) * x) := by
    simp only [R, mul_sub, Finset.sum_sub_distrib, hu x hx, mixed_project_sum hd χ S c x hx,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [← Complex.norm_natCast, ← norm_mul, he]
  refine (norm_sum_le _ _).trans ?_
  rw [Complex.norm_natCast]
  calc
    _ ≤ ∑ _ : torsion K, E := by
      refine Finset.sum_le_sum fun ζ _ => ?_
      rw [norm_mul, norm_qCharEval_unit hd, one_mul]
      exact ha _ (arch_mul_ne_zero (arch_emb_unit_ne_zero ζ.val) hx)
    _ = _ := by simp

theorem approx_for_element (K : Type) [Field K] [NumberField K] :
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : 𝓞 K}, d ≠ 0 → ∀ (χ : QChar d) (F : Arch K → ℂ)
    (B L : ℝ), 0 ≤ B → 0 ≤ L →
    (∀ s : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖F (archPoint s)‖ ≤ B) →
    (∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ r : ℝ, 0 < r → F (r • x) = F x) →
    (∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ u : (𝓞 K)ˣ,
      qCharEval χ (u : 𝓞 K) * F (emb (u : 𝓞 K) * x) = F x) →
    (∀ s t : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
      ‖F (archPoint s) - F (archPoint t)‖ ≤ L * ‖s - t‖) →
    ∀ M : ℕ, 1 ≤ M → ∃ c : (DIdx K → ℤ) → ℂ,
      (∀ m, ‖c m‖ ≤ B) ∧ (∀ m, ¬MixedCompat χ m → c m = 0) ∧
      ∀ x : Arch K, (∀ v, x v ≠ 0) →
        ‖F x - ∑ m ∈ freqBox (DIdx K) M, c m * mixedMode χ m x‖ ≤ C * (L + B) / Real.sqrt M := by
  let H : ℝ := 2 * Real.pi * (NumberField.Units.rank K : ℝ)
  let N : ℝ := Fintype.card (DIdx K)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨(H + 1) * (N + 1), one_le_mul_of_one_le_of_one_le
    (by linarith only [hH]) (by linarith only [hN]), ?_⟩
  intro d hd χ F B L hB hL hb hs hu hl M hM
  have hbound : ∀ s, ‖s‖ ≤ 2 → ‖archLift χ F s‖ ≤ B := by
    intro s h
    rw [archLift_norm]
    exact hb s h
  obtain ⟨c, hc, ha⟩ := fejer_approx (archLift χ F) hB
    (by positivity : 0 ≤ L + H * B) hbound (archLift_lipschitz χ F hb hl)
    (archLift_periodic hd χ F hu) M hM
  let S := freqBox (DIdx K) M
  let g : (DIdx K → ℤ) → ℂ := fun m => if m ∈ S then
    (if MixedCompat χ m then c m else 0) else 0
  refine ⟨g, ?_, ?_, ?_⟩
  · intro m
    dsimp only [g]
    split_ifs with hm hgood
    · exact hc m hm
    · simpa using hB
    · simpa using hB
  · intro m hm
    simp [g, hm]
  intro x hx
  have he : ∑ m ∈ S, g m * mixedMode χ m x =
      ∑ m ∈ S, (if MixedCompat χ m then c m else 0) * mixedMode χ m x := by
    exact Finset.sum_congr rfl fun m hm => by rw [show g m = _ from ite_eq_left hm]
  change ‖F x - ∑ m ∈ S, g m * mixedMode χ m x‖ ≤ _
  rw [he]
  refine (mixed_project_approx hd χ F hu S c (mixedLift_approx χ F hs S c ha) x hx).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc
    (L + H * B) * N ≤ ((H + 1) * (L + B)) * (N + 1) := by
      exact mul_le_mul (by nlinarith only [hB, mul_nonneg hH hL]) (by linarith only)
        hN (by positivity)
    _ = _ := by ring


end Element

variable {d : Ideal (𝓞 K)}

def liftLevel (χ : MulChar (𝓞 K ⧸ d) ℂ) : QChar (d.absNorm : 𝓞 K) :=
  changeLevel (show spanI (d.absNorm:𝓞 K) ≤ d from Ideal.span_le.mpr (Set.singleton_subset_iff.mpr d.absNorm_mem)) χ

theorem liftLevel_unit (χ : MulChar (𝓞 K ⧸ d) ℂ) (u : (𝓞 K)ˣ) :
    qCharEval (liftLevel χ) (u:𝓞 K) = χ (Ideal.Quotient.mk d u) :=
  changeLevel_apply _ χ ((unit_residue _).mp (u.isUnit.map _))

def idealMode (χ : MulChar (𝓞 K ⧸ d) ℂ) (m : DIdx K → ℤ) := mixedMode (liftLevel χ) m

def Compatible (χ : MulChar (𝓞 K ⧸ d) ℂ) (m : DIdx K → ℤ) : Prop :=
  ∀ u : (𝓞 K)ˣ, χ (Ideal.Quotient.mk d u) * idealMode χ m (emb (u : 𝓞 K)) = 1

theorem compatible_iff (χ : MulChar (𝓞 K ⧸ d) ℂ) (m : DIdx K → ℤ) :
    Compatible χ m ↔ MixedCompat (liftLevel χ) m := by
  simp only [Compatible,MixedCompat,liftLevel_unit,idealMode]

theorem idealMode_good (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : Ideal (𝓞 K)} (χ : MulChar (𝓞 K ⧸ d) ℂ) (m : DIdx K → ℤ),
      GoodMode (idealMode χ m) (C*(‖fun i => (m i:ℝ)‖+1)) := by
  obtain ⟨C,hC,h⟩ := mixedMode_good K
  exact ⟨C,hC,fun χ m => h (liftLevel χ) m⟩

theorem exists_mode_approx (K : Type) [Field K] [NumberField K] :
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) (F : Arch K → ℂ)
    (B L : ℝ), 0 ≤ B → 0 ≤ L →
    (∀ s : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖F (archPoint s)‖ ≤ B) →
    (∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ r : ℝ, 0 < r → F (r • x) = F x) →
    (∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ u : (𝓞 K)ˣ,
      χ (Ideal.Quotient.mk d u) * F (emb (u : 𝓞 K) * x) = F x) →
    (∀ s t : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
      ‖F (archPoint s) - F (archPoint t)‖ ≤ L * ‖s - t‖) →
    ∀ M : ℕ, 1 ≤ M → ∃ c : (DIdx K → ℤ) → ℂ,
      (∀ m, ‖c m‖ ≤ B) ∧ (∀ m, ¬Compatible χ m → c m = 0) ∧
      ∀ x : Arch K, (∀ v, x v ≠ 0) →
        ‖F x - ∑ m ∈ freqBox (DIdx K) M, c m * idealMode χ m x‖ ≤ C * (L + B) / Real.sqrt M := by
  obtain ⟨C,hC,h⟩ := approx_for_element K
  refine ⟨C,hC,?_⟩
  intro d hd χ F B L hB hL hb hs hu hl M hM
  have hn : (d.absNorm:𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (CMGold.absNorm_pos hd).ne'
  obtain ⟨c,hc,hcompat,herr⟩ := h hn (liftLevel χ) F B L hB hL hb hs
    (fun x hx u => by rw [liftLevel_unit,hu x hx u]) hl M hM
  exact ⟨c,hc,fun m hm => hcompat m (mt (compatible_iff χ m).mpr hm),herr⟩

end
end MaynardMixedModes
