import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSieveBoundary

open Finset Filter Real ChenCore BuchstabSwitching TwinSwitch.Sieve.Cost WeakChen17693
open scoped Classical Topology

namespace Chen1715.Triple

 
def withoutBand (P : Finset ℕ) (R : ℕ) : Finset ℕ :=
  P.filter fun p => p < R ∨ 2*R < p

private theorem condition_subset {P Q : Finset ℕ} {K : ℝ} (hsub : Q ⊆ P)
    (h : AllLevelsMertensCond chenG P K) :
    AllLevelsMertensCond chenG Q K := by
  intro w z hw hwz
  have hh := h hw hwz
  rw [sieveV_filter_lt_eq_prod_mul (fun p _ => (chenG_range p).2) hwz] at hh ⊢
  apply mul_le_mul_of_nonneg_right _ (V_pos _).le
  refine le_trans ?_ (le_of_mul_le_mul_right hh (V_pos _))
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    obtain ⟨hQ,hann⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hsub hQ,hann⟩
  · intro p _
    positivity [sub_pos.mpr (chenG_range p).2]
  · intro p _ _
    exact (one_le_inv₀ (sub_pos.mpr (chenG_range p).2)).mpr (by linarith [(chenG_range p).1])

private theorem one_sub_sum_le_V (S : Finset ℕ) :
    1 - ∑ p ∈ S, chenG p ≤ sieveV chenG S := by
  classical
  unfold sieveV
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [sum_insert hp, prod_insert hp]
    have hh := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (chenG_range p).2.le)
    have he : 0 ≤ chenG p * ∑ q ∈ S, chenG q :=
      mul_nonneg (chenG_range p).1 (sum_nonneg fun q _ => (chenG_range q).1)
    linarith only [hh,he]

private theorem V_withoutBand {P : Finset ℕ} {R : ℕ} {e : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1)
    (hSum : ∑ p ∈ P \ withoutBand P R, chenG p ≤ e/2) :
    sieveV chenG (withoutBand P R) ≤ (1+e)*sieveV chenG P := by
  let Q := withoutBand P R
  have hQ : Q ⊆ P := filter_subset _ _
  have hprod : sieveV chenG (P \ Q) * sieveV chenG Q = sieveV chenG P :=
    Finset.prod_sdiff hQ
  have hV := (sub_le_sub_left hSum 1).trans (one_sub_sum_le_V (P \ Q))
  have hh : 1 ≤ (1+e)*sieveV chenG (P \ Q) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hV (by linarith))
    nlinarith [mul_nonneg he (sub_nonneg.mpr he')]
  calc
    _ ≤ ((1+e)*sieveV chenG (P \ Q))*sieveV chenG Q :=
      le_mul_of_one_le_left (V_pos _).le hh
    _ = _ := by rw [mul_assoc, hprod]

set_option maxHeartbeats 1800000 in

 
theorem eventually_pruned_upper_main {a u η : ℝ} (ha : 0 < a)
    (hu : 0 < u) (hua : u ≤ a) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ {D z : ℝ} {R : ℕ}, 1 < z →
      (X:ℝ)^a ≤ z → (X:ℝ)^(1/10:ℝ) ≤ R →
      z^3 = D →
      let P := withoutBand (TwinSwitch.Sieve.largePrimes X u z) R
      let V := sieveV chenG (siftPrimes 2 1 ((X:ℝ)^u))
      V*WPlus chenG D P ≤ (2/3+η)*(2*twinConst)/Real.log z := by
  let e := min (1:ℝ) (η/6)
  let E := Real.exp Real.eulerMascheroniConstant
  have he : 0 < e := lt_min zero_lt_one (by positivity)
  have he' : e ≤ 1 := min_le_left _ _
  have heη : 6*e ≤ η := by linarith [min_le_right (1:ℝ) (η/6)]
  have hE : 0 < E := Real.exp_pos _
  let δ := min (1/74) (min (e/8) (e/(1+bjsLyapBound/E)))
  have hB : 0 ≤ bjsLyapBound := tsum_nonneg fun n =>
    tauPrimeBJS_nonneg (by norm_num) (fun _ _ => by norm_num [constDecaySeq]) n
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ₁ : δ ≤ 1/74 := min_le_left _ _
  have hδ₂ : δ ≤ e/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδE : δ*bjsLyapBound ≤ E*e := by
    have ht : δ ≤ e/(1+bjsLyapBound/E) := (min_le_right _ _).trans (min_le_right _ _)
    have hh := (le_div_iff₀ (by positivity : 0 < 1+bjsLyapBound/E)).mp ht
    have hh' := mul_le_mul_of_nonneg_left hh hE.le
    field_simp [hE.ne'] at hh'
    nlinarith [mul_nonneg hE.le hδ.le]
  obtain ⟨Z, hZ⟩ := Metric.tendsto_atTop.mp ChenTriangle.chen_full_mass e he
  have hXZ := ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop Z)
  have htlog : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [large_condition hu hδ, hXZ,
    htlog.eventually_ge_atTop (80*log 3/e), eventually_gt_atTop (1:ℕ)] with X hCond hZX hlog hX
  intro D z R hz hza hR hD P V
  let P₀ := TwinSwitch.Sieve.largePrimes X u z
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hR0 : 1 < (R:ℝ) := (Real.one_lt_rpow hx (by norm_num)).trans_le hR
  have hsub : P ⊆ P₀ := filter_subset _ _
  have hQ := condition_subset hsub (hCond z)
  have hdz : z ≤ D := by rw [← hD]; nlinarith [sq_nonneg (z-1)]
  have hs : log D/log z = 3 := by
    rw [← hD, Real.log_pow]
    push_cast
    exact mul_div_cancel_right₀ _ (Real.log_pos hz).ne'
  have hP (p : ℕ) (hp : p ∈ P) := large_spec (hsub hp)
  have hupper := WeakChen17693.WPlus_le_buchstabF hz hdz hδ hδ₁ hP hQ
  dsimp only at hupper
  rw [hs, buchstabF_on_zero_three cBuchstab (by norm_num) le_rfl] at hupper
  have hrate : cBuchstab/3 + δ*bjsLyapBound ≤ E*(2/3+e) := by
    unfold cBuchstab
    dsimp [E] at hδE ⊢
    linarith only [hδE]
  have hSum := sum_bound (hCond z) hR0
    (show (R:ℝ) ≤ 3*R by linarith)
    (S := P₀ \ P) (by
      intro p hp
      obtain ⟨hp₀,hp'⟩ := mem_sdiff.mp hp
      have hband : R ≤ p ∧ p ≤ 2*R := by
        by_contra! hh
        exact hp' (mem_filter.mpr ⟨hp₀, by omega⟩)
      exact ⟨hp₀, by exact_mod_cast hband.1, by
        have hr : (p:ℝ) ≤ 2*R := by exact_mod_cast hband.2
        linarith⟩)
  have hlogR : log (R:ℝ) ≥ log (X:ℝ)/10 := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _) hR
    rw [Real.log_rpow (zero_lt_one.trans hx)] at hh
    linarith
  have hlog3 : log 3 / log (R:ℝ) ≤ e/8 := by
    apply (div_le_iff₀ (Real.log_pos hR0)).mpr
    have hh := (div_le_iff₀ he).mp hlog
    nlinarith [mul_le_mul_of_nonneg_left hlogR he.le]
  have hratio : log (3*(R:ℝ))/log (R:ℝ) ≤ 1+e/8 := by
    rw [Real.log_mul (by norm_num) (by linarith), add_div, div_self (Real.log_pos hR0).ne']
    linarith
  have hSum' : ∑ p ∈ P₀ \ P, chenG p ≤ e/2 := by
    have hh := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 1+δ)
    have ht := mul_le_mul_of_nonneg_right hδ₂ (by positivity : 0 ≤ 1+e/8)
    nlinarith only [hSum,hh,ht,he.le,mul_nonneg he.le (sub_nonneg.mpr he')]
  have hpruned := V_withoutBand he.le he' hSum'
  have hzu : (X:ℝ)^u ≤ z := (Real.rpow_le_rpow_of_exponent_le hx.le hua).trans hza
  have hfull := hZ z (hZX.trans hza)
  rw [Real.dist_eq] at hfull
  have hnorm : E*log z*sieveV chenG (siftPrimes 2 1 z)/(2*twinConst) ≤ 1+e := by
    rw [mul_assoc]
    dsimp [E]
    linarith only [(abs_le.mp hfull.le).2]
  have hγ : (1+e)^2*(2/3+e) ≤ 2/3+η := by
    have he2 : e^2 ≤ e := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he')]
    have he3 : e^3 ≤ e := by
      have hh := mul_le_mul_of_nonneg_right he2 he.le
      nlinarith
    nlinarith
  have hVz := ChenTriangle.chen_tail_factor hzu
  have hscale : 0 ≤ (2*twinConst)/log z := by
    exact div_nonneg (mul_nonneg (by norm_num) twinConst_pos.le) (Real.log_pos hz).le
  have hmain : E*sieveV chenG (siftPrimes 2 1 z) ≤ (1+e)*((2*twinConst)/log z) := by
    have h := (div_le_iff₀ (show 0 < 2*twinConst by positivity [twinConst_pos])).mp hnorm
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (Real.log_pos hz)).mpr
    linarith only [h]
  calc
    _ ≤ V*(sieveV chenG P*(cBuchstab/3 + δ*bjsLyapBound)) :=
      mul_le_mul_of_nonneg_left hupper (V_pos _).le
    _ ≤ V*(((1+e)*sieveV chenG P₀)*(E*(2/3+e))) := by
      apply mul_le_mul_of_nonneg_left _ (V_pos _).le
      exact mul_le_mul hpruned hrate
        (add_nonneg (div_nonneg (by unfold BuchstabSwitching.cBuchstab; positivity) (by norm_num))
          (mul_nonneg hδ.le hB))
        (mul_nonneg (by positivity) (V_pos P₀).le)
    _ = ((1+e)*(2/3+e))*(E*sieveV chenG (siftPrimes 2 1 z)) := by
      rw [← hVz]
      dsimp [V, P₀]
      ring
    _ ≤ ((1+e)*(2/3+e))*((1+e)*((2*twinConst)/log z)) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = ((1+e)^2*(2/3+e))*((2*twinConst)/log z) := by ring
    _ ≤ (2/3+η)*((2*twinConst)/log z) := mul_le_mul_of_nonneg_right hγ hscale
    _ = _ := by ring

end Chen1715.Triple
