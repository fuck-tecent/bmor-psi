import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.QuantitativeEuler
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.NormGrid
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SliceOscillation
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.InteriorBoxes
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.OrderedAverage
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ActiveRate

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ModelComparison (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardQuantitativeBrun

open NumberField Filter Finset MaynardTruncated MaynardIdealSifting MaynardIdealPreSieve
open MaynardBoxPreSieve MaynardPrimeUpper
open MaynardComparison (window window_limit)
open scoped Classical

variable {n : ℕ} {a b c : ℝ}

/-- 对数幂可由任一固定幂次节省吸收。 -/
theorem power_log_half {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) (L : ℝ) :
    ∀ᶠ H : ℕ in atTop, D*(H:ℝ)^(-δ) ≤ (1/2:ℝ)/(Real.log H)^L := by
  have ht := (isLittleO_log_rpow_rpow_atTop L hδ).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_le_const (show 0 < 1/(2*D) by positivity),
    eventually_gt_atTop (1:ℕ)] with H h hH
  have hx : 1 < (H:ℝ) := by exact_mod_cast hH
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  change (Real.log H)^L / (H:ℝ)^δ ≤ 1/(2*D) at h
  rw [Real.rpow_neg hx0.le,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  linarith only [h]

private theorem relative_truncation {x y V D E T δ γ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hD : 0 < D) (hE : 0 < E) (hc : 0 < c) (hδ : 0 < δ)
    (hγ : γ = ((n:ℝ)-b)*δ/2) (ht : T ≤ x^γ) (hb : y ≤ x^b) (hv : D*x^n ≤ V) :
    E*T*(c*x^n/y)^(1-δ) ≤ V/y*(E*c^(1-δ)/D*x^(-γ)) := by
  have hp : x^γ*x^((n:ℝ)*(1-δ))*x^(b*δ) = x^n*x^(-γ) := by
    rw [←Real.rpow_natCast x n,←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_add hx]
    congr 1
    linarith only [hγ]
  have hy' : y^δ ≤ x^(b*δ) := by
    rw [Real.rpow_mul hx.le]
    exact Real.rpow_le_rpow hy.le hb hδ.le
  calc
    _ = E*T*(c^(1-δ)*x^((n:ℝ)*(1-δ)))*y^δ/y := by
      rw [Real.div_rpow (by positivity) hy.le,Real.mul_rpow hc.le (by positivity),
        Real.rpow_natCast_mul hx.le,Real.rpow_sub hy,Real.rpow_one,div_div_eq_mul_div]
      ring
    _ ≤ E*x^γ*(c^(1-δ)*x^((n:ℝ)*(1-δ)))*x^(b*δ)/y := by gcongr
    _ = D*x^n/y*(E*c^(1-δ)/D*x^(-γ)) := by
      rw [show E*x^γ*(c^(1-δ)*x^((n:ℝ)*(1-δ)))*x^(b*δ) =
        E*c^(1-δ)*(x^γ*x^((n:ℝ)*(1-δ))*x^(b*δ)) by ring,hp]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv hy.le) (by positivity)

/-- 模数小于窗口尺度的固定幂时，预筛理想倍数的相对误差对模数一致。 -/
theorem window_log_saving (K : Type) [Field K] [NumberField K]
    (hn : 1 ≤ n) (ha : 0 < a) (hac : a < c) (hbn : b < n) (L : ℝ) (hL : 0 < L) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ J : Ideal (𝓞 K), J ≠ 0 → (J.absNorm:ℝ) ≤ (H:ℝ)^b →
        (primorial (cutoff κ C H)).Coprime J.absNorm →
        |((preSift (window K n a c H) (cutoff κ C H) J).card:ℝ) / (window K n a c H).card -
          (1/(J.absNorm:ℝ)) * idealProduct K (cutoff κ C H)| ≤
            (1/(J.absNorm:ℝ))/(Real.log H)^L := by
  obtain ⟨A,z₀,E,hA,hE,hs⟩ := window_presieve K
  let d := Module.finrank ℚ K + 1
  have hd : 0 < (d:ℝ) := by unfold d; positivity
  let γ := ((n:ℝ)-b)*saving K/2
  have hγ : 0 < γ := half_pos (mul_pos (sub_pos.mpr hbn) (saving_pos K))
  let ρ := γ/(d:ℝ)
  have hρ : 0 < ρ := div_pos hγ hd
  have hρd : ρ*(d:ℝ) = γ := div_mul_cancel₀ _ hd.ne'
  let D := dedekindZeta_residue K * (c-a) / 2
  have hp := mul_pos (dedekindZeta_residue_pos K) (sub_pos.mpr hac)
  have hD : 0 < D := half_pos hp
  have hc := ha.trans hac
  have ht : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨ρ/A,threshold L 0,by positivity,threshold_pos hL 0,fun κ C hκ hκ₀ hC₀ => ?_⟩
  have hC := (threshold_pos hL 0).trans_le hC₀
  filter_upwards [(order_tendsto hC).eventually_ge_atTop 3,
    (cutoff_tendsto hκ hC).eventually_ge_atTop z₀, eventually_ge_atTop 1,
    ht.eventually_ge_atTop 40, (window_limit K hn ha hac).eventually_const_lt (half_lt_self hp),
    power_log_half (div_pos (mul_pos hE (Real.rpow_pos_of_pos hc (1-saving K))) hD) hγ L]
    with H hu hz hH hlog hw he
  intro J hJ hb hcop
  let V := ((window K n a c H).card:ℝ)
  let N := (J.absNorm:ℝ)
  have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have hw' : D*(H:ℝ)^n ≤ V := (le_div_iff₀ (pow_pos hh _)).mp hw.le
  have hv := (mul_pos hD (pow_pos hh _)).trans_le hw'
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ))
  let T := ⌊(H:ℝ)^ρ⌋₊
  have ht' : (T:ℝ)^d ≤ (H:ℝ)^γ := by
    rw [←hρd,Real.rpow_mul_natCast hh.le]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
  have hsupp : cutoff κ C H ^ (A*order C H) ≤ T := by
    have hu' : 0 < (order C H:ℝ) := Nat.cast_pos.mpr (by omega)
    apply power_support hH
    rw [Nat.cast_mul]
    calc
      _ = κ * A := by field_simp
      _ ≤ ρ := (le_div_iff₀ (by positivity : 0 < (A:ℝ))).mp hκ₀
  let z := cutoff κ C H
  let R := ((preSift (window K n a c H) z J).card:ℝ)
  let U := idealProduct K z
  have hmain : 20*(1/2:ℝ)^(order C H)*(V/N*U) ≤ V/N*((1/2:ℝ)/(Real.log H)^L) := by
    have hf := brun_factor (m:=0) hC₀ hlog (by norm_num; linarith)
    rw [pow_zero,mul_one] at hf
    have hm : V/N*U ≤ V/N :=
      mul_le_of_le_one_right (div_pos hv hN).le (idealProduct_le_one K z)
    apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 20*(1/2:ℝ)^(order C H))).trans
    rw [mul_comm (V/N)]
    exact mul_le_mul_of_nonneg_right hf (div_pos hv hN).le
  have hrem : E*(T:ℝ)^d*(c*(H:ℝ)^n/N)^(1-saving K) ≤ V/N*((1/2:ℝ)/(Real.log H)^L) :=
    (relative_truncation (b:=b) (n:=n) (γ:=γ) (T:=(T:ℝ)^d) hh hN hD hE hc (saving_pos K) rfl ht' hb hw').trans
      (mul_le_mul_of_nonneg_left he (div_pos hv hN).le)
  have hrow : |R - V/N*U| ≤ V/N/(Real.log H)^L :=
    (hs _ hu _ hz T hsupp n a c ha.le hac.le H J hJ hcop).trans
      ((add_le_add hmain hrem).trans_eq (by ring))
  change |R/V - (1/N)*U| ≤ (1/N)/(Real.log H)^L
  rw [show R/V - (1/N)*U = (R - V/N*U)/V by field_simp,
    abs_div,abs_of_pos hv]
  exact (div_le_div_of_nonneg_right hrow hv.le).trans_eq (by field_simp)

end MaynardQuantitativeBrun

namespace MaynardBilinear

open NumberField Finset Filter CMGold MaynardTruncated MaynardQuantitativeBrun MaynardFrozenSeries
open MaynardComparison (window window_limit)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {a b c : ℝ}

theorem row_scale_lower (hc : 0 < c) (hbn : b < n) :
    ∀ᶠ H : ℕ in atTop, ∀ y : ℝ, 0 < y → y ≤ (H:ℝ)^b →
      (H:ℝ)^(((n:ℝ)-b)/2) ≤ c*(H:ℝ)^n / y := by
  let γ := ((n:ℝ)-b)/2
  have hγ : 0 < γ := half_pos (sub_pos.mpr hbn)
  have ht : Tendsto (fun H : ℕ => (H:ℝ)^γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (1/c),eventually_gt_atTop (0:ℕ)] with H ht' hH
  intro y hy hy'
  have hx : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have h := (div_le_iff₀ hc).mp ht'
  calc
    _ ≤ (H:ℝ)^γ * ((H:ℝ)^γ * c) := le_mul_of_one_le_right (by positivity) h
    _ = c*(H:ℝ)^n / (H:ℝ)^b := by
      rw [←mul_assoc,←Real.rpow_add hx,show γ+γ = (n:ℝ)-b from add_halves _,
        Real.rpow_sub hx,Real.rpow_natCast]
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hy hy'

theorem model_factor_bound (K : Type) [Field K] [NumberField K] (k θ : ℕ)
    (hn : 0 < n) (ha : 0 < a) (hac : a < c) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ H : ℕ in atTop,
      |singularRatio K n θ (n-k)*(H:ℝ)^(n-k)/(window K n a c H).card| ≤
        R*(H:ℝ)^(n-k)/(H:ℝ)^n := by
  let D := dedekindZeta_residue K*(c-a)/2
  let α := singularRatio K n θ (n-k)
  have hp := mul_pos (dedekindZeta_residue_pos K) (sub_pos.mpr hac)
  have hd : 0 < D := half_pos hp
  refine ⟨(|α|+1)/D,by positivity,?_⟩
  filter_upwards [(window_limit K hn ha hac).eventually_const_lt (half_lt_self hp),
    eventually_gt_atTop (0:ℕ)] with H hw hH
  have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have hW : D*(H:ℝ)^n ≤ (window K n a c H).card := (le_div_iff₀ (pow_pos hh _)).mp hw.le
  rw [abs_div,abs_mul, abs_of_nonneg (pow_nonneg hh.le _),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (window K n a c H).card)]
  apply (div_le_div_of_nonneg_left (by positivity) (mul_pos hd (pow_pos hh _)) hW).trans
  rw [← div_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) hd.le)
    (by positivity)

theorem rough_row_eq (K : Type) [Field K] [NumberField K] (n k θ : ℕ) (a c : ℝ) (H z : ℕ)
    (J : Ideal (𝓞 K)) :
    rowModel K n k θ a c H (roughWeight z (fun _ => 1)) J =
      ((rowSupport K n a c H z J).card:ℝ) *
        (singularRatio K n θ (n-k)*(H:ℝ)^(n-k)/(window K n a c H).card) := by
  rw [rowModel,← nsmul_eq_mul,←sum_const,rowSupport,sum_filter]
  apply sum_congr rfl
  intro F _
  by_cases hw : F*J ∈ window K n a c H <;>
    simp only [roughWeight,modelWeight,windowWeight,hw,ite_true,ite_false,true_and,false_and,
      ite_mul,one_mul,zero_mul,mul_zero]

theorem rough_row_upper (K : Type) [Field K] [NumberField K] (k θ : ℕ)
    (hn : 0 < n) (ha : 0 < a) (hac : a < c) (hbn : b < n) :
    ∃ κ₀ C₀ R : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ 0 < R ∧
      ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ J : Ideal (𝓞 K), J ≠ 0 → (J.absNorm:ℝ) ≤ (H:ℝ)^b →
        |rowModel K n k θ a c H (roughWeight (cutoff κ C H) (fun _ => 1)) J| ≤
          R*(H:ℝ)^(n-k)*idealProduct K (cutoff κ C H)/(J.absNorm:ℝ) := by
  have hc := ha.trans hac
  obtain ⟨U,hU,hf⟩ := model_factor_bound K k θ hn ha hac
  obtain ⟨δ,hδ,hd⟩ := cutoff_idealProduct_lower K
  obtain ⟨κ₀,C₀,hκ₀,hC₀,hball⟩ :=
    ideal_ball_log_saving K _ (half_pos (sub_pos.mpr hbn)) 1 one_pos
  have hr := dedekindZeta_residue_pos K
  refine ⟨κ₀,C₀,(dedekindZeta_residue K+1/δ)*c*U,hκ₀,hC₀,by positivity,
    fun κ C hκ hκ' hC' => ?_⟩
  filter_upwards [hf,hd κ C hκ (hC₀.trans_le hC'),hball κ C hκ hκ' hC',
    row_scale_lower hc hbn, eventually_gt_atTop (1:ℕ)] with H hfactor he hcount hlow hH
  intro J hJ hN
  have hhr : 1 < (H:ℝ) := by exact_mod_cast hH
  have hh := zero_lt_one.trans hhr
  have hlog := Real.log_pos hhr
  have hj : 0 < (J.absNorm:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ))
  let Y := c*(H:ℝ)^n / (J.absNorm:ℝ)
  let z := cutoff κ C H
  let P := idealProduct K z
  have hy : 0 < Y := by unfold Y; positivity
  have hsub : rowSupport K n a c H z J ⊆ screenedBall K z Y := by
    intro F hF
    obtain ⟨h₀,hcop,_,hsize⟩ := (rowSupport_norm ha hac hJ).mp hF
    exact mem_filter.mpr ⟨mem_idealBall.mpr ⟨h₀,Nat.le_floor hsize⟩,hcop⟩
  have herror : Y/Real.log H ≤ 1/δ * Y * P := by
    rw [div_le_iff₀ hlog]
    calc
      _ = 1/δ * Y * δ := by field_simp
      _ ≤ 1/δ * Y * (P * Real.log H) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have hcard : ((rowSupport K n a c H z J).card:ℝ) ≤ (dedekindZeta_residue K+1/δ)*Y*P := by
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans
    have hb := (abs_le.mp (hcount Y (hlow _ hj hN))).2
    rw [Real.rpow_one] at hb
    change ((screenedBall K z Y).card:ℝ) - dedekindZeta_residue K*Y*P ≤ _ at hb
    linarith only [hb,herror]
  rw [rough_row_eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hP : 0 < P := idealProduct_pos K z
  apply (mul_le_mul hcard hfactor (abs_nonneg _) (by positivity)).trans_eq
  change (dedekindZeta_residue K+1/δ)*Y*P*(U*(H:ℝ)^(n-k)/(H:ℝ)^n) =
    (dedekindZeta_residue K+1/δ)*c*U*(H:ℝ)^(n-k)*P/(J.absNorm:ℝ)
  unfold Y
  field_simp

end MaynardBilinear

namespace MaynardBilinear

open NumberField Finset Filter CMGold MaynardTruncated MaynardQuantitativeBrun MaynardFrozenSeries
open MaynardIdealSifting
open MaynardComparison (window mem_window)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n H z : ℕ} {a b c w τ D : ℝ}

noncomputable def normPartial (B : Finset (Ideal (𝓞 K))) (q : Ideal (𝓞 K) → ℝ) (Y : ℝ) : ℝ :=
  ∑ F ∈ B with (F.absNorm:ℝ) ≤ Y, q F

theorem row_model_partial (k θ : ℕ) (ha : 0 < a) (hac : a < c) (H : ℕ)
    (q : Ideal (𝓞 K) → ℝ) (J : Ideal (𝓞 K)) (hJ : J ≠ 0) :
    let B := idealBall K ⌊c*(H:ℝ)^n⌋₊
    rowModel K n k θ a c H q J =
      (normPartial B q (c*(H:ℝ)^n/J.absNorm) - normPartial B q (a*(H:ℝ)^n/J.absNorm)) *
      (singularRatio K n θ (n-k)*(H:ℝ)^(n-k)/(window K n a c H).card) := by
  intro B
  have hj : 0 < (J.absNorm:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ))
  have hu : a*(H:ℝ)^n/J.absNorm ≤ c*(H:ℝ)^n/J.absNorm :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hac.le (by positivity)) hj.le
  rw [rowModel,normPartial,normPartial,sum_filter,sum_filter,←sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro F _
  have hw : F*J ∈ window K n a c H ↔
      a*(H:ℝ)^n/J.absNorm < F.absNorm ∧ (F.absNorm:ℝ) ≤ c*(H:ℝ)^n/J.absNorm := by
    rw [mem_window K n ha.le (ha.trans hac).le,map_mul,Nat.cast_mul,
      div_lt_iff₀ hj,le_div_iff₀ hj]
  by_cases h₁ : (F.absNorm:ℝ) ≤ a*(H:ℝ)^n/J.absNorm
  · have h₂ := h₁.trans hu
    rw [modelWeight,windowWeight,ite_eq_right (fun h => h₁.not_gt (hw.mp h).1),
      ite_eq_left h₁,ite_eq_left h₂,sub_self,zero_mul,mul_zero]
  by_cases h₂ : (F.absNorm:ℝ) ≤ c*(H:ℝ)^n/J.absNorm
  · rw [modelWeight,windowWeight,ite_eq_left (hw.mpr ⟨lt_of_not_ge h₁,h₂⟩),
      ite_eq_right h₁,ite_eq_left h₂,sub_zero]
  rw [modelWeight,windowWeight,ite_eq_right (fun h => h₂ (hw.mp h).2),
    ite_eq_right h₁,ite_eq_right h₂,sub_self,zero_mul,mul_zero]

private theorem column_single_bound (B : Finset (Ideal (𝓞 K))) (w : ℝ) (z : ℕ)
    (q : Ideal (𝓞 K) → ℝ) (hq : ∀ F ∈ B, |q F| ≤ 1) (F : Ideal (𝓞 K)) :
    |columnMean B (normCode w) z q F| ≤ 1 := by
  simpa using columnMean_norm B (normCode w) z ({0} : Finset ℕ) (fun _ => q)
    (fun F hF => by simpa using hq F hF) F

/-- 用分箱左端点替代实际范数。所有完整分箱相消，仅保留跨过 Y 的部分。 -/
theorem normPartial_centered (B : Finset (Ideal (𝓞 K))) (hB : ∀ F ∈ B, F ≠ 0)
    (hw : 0 < w) (z : ℕ) (q : Ideal (𝓞 K) → ℝ) (hq : ∀ F ∈ B, |q F| ≤ 1)
    (hs : ∀ F ∈ B, q F ≠ 0 → (primorial z).Coprime F.absNorm) {Y : ℝ} (hy : 0 < Y) :
    |normPartial B (q - columnMean B (normCode w) z q) Y| ≤
      2 * ((idealBall K ⌊Y*(1+w)⌋₊ \ idealBall K ⌊Y⌋₊).card:ℝ) := by
  let S := B.filter (fun F => (F.absNorm:ℝ) ≤ Y)
  let T := B.filter (fun F => normLeft w F ≤ Y)
  let g := q - columnMean B (normCode w) z q
  have hT : ∑ F ∈ T, g F = 0 := by
    have hh := columnMean_cancel B (normCode w) z q hs
      (fun j => if (1+w)^((j:ℝ)-1) ≤ Y then 1 else 0)
    unfold T
    rw [sum_filter]
    apply Eq.trans _ hh
    apply sum_congr rfl
    intro F _
    by_cases h : (1+w)^((normCode w F:ℝ)-1) ≤ Y
    · rw [ite_eq_left (show normLeft w F ≤ Y from h),ite_eq_left h,mul_one]
      rfl
    · rw [ite_eq_right (show ¬normLeft w F ≤ Y from h),ite_eq_right h,mul_zero]
  have hsub : S ⊆ T := by
    intro F hF
    obtain ⟨hf,h⟩ := mem_filter.mp hF
    exact mem_filter.mpr ⟨hf,(normLeft_bounds hw (hB F hf)).1.le.trans h⟩
  have hrem : T \ S ⊆ idealBall K ⌊Y*(1+w)⌋₊ \ idealBall K ⌊Y⌋₊ := by
    intro F hF
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hF
    obtain ⟨hf,h⟩ := mem_filter.mp ht
    have hz := hB F hf
    have hsize := (normLeft_bounds hw hz).2.trans
      (mul_le_mul_of_nonneg_right h (by positivity))
    refine mem_sdiff.mpr ⟨mem_idealBall.mpr ⟨hz,Nat.le_floor hsize⟩,fun hsmall => ?_⟩
    exact hn (mem_filter.mpr ⟨hf,(Nat.le_floor_iff hy.le).mp (mem_idealBall.mp hsmall).2⟩)
  have hgs (F) (hF : F ∈ T \ S) : |g F| ≤ 2 := by
    have hf := (mem_filter.mp (mem_sdiff.mp hF).1).1
    exact (abs_sub ..).trans ((add_le_add (hq F hf) (column_single_bound B w z q hq F)).trans
      (by norm_num))
  calc
    _ = |∑ F ∈ T \ S, g F| := by rw [sum_sdiff_eq_sub hsub,hT,zero_sub,abs_neg]; rfl
    _ ≤ ∑ F ∈ T \ S, |g F| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _F ∈ T \ S, (2:ℝ) := sum_le_sum hgs
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hrem)) (by norm_num)

private theorem thin_band (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ w Y : ℝ, 0 < w → w ≤ 1 → 0 < Y → Y^(-saving K) ≤ w →
      ((idealBall K ⌊Y*(1+w)⌋₊ \ idealBall K ⌊Y⌋₊).card:ℝ) ≤ C*Y*w := by
  obtain ⟨R,hR,h⟩ := ball_count_real K
  have hr := dedekindZeta_residue_pos K
  refine ⟨dedekindZeta_residue K+3*R,by positivity,fun w Y hw hw' hy hp => ?_⟩
  have hmono : Y ≤ Y*(1+w) := le_mul_of_one_le_right hy.le (le_add_of_nonneg_right hw.le)
  have hsub : idealBall K ⌊Y⌋₊ ⊆ idealBall K ⌊Y*(1+w)⌋₊ :=
    idealBall_mono (Nat.floor_mono hmono)
  have he (x : ℝ) (hx : Y ≤ x) :
      |((idealBall K ⌊x⌋₊).card:ℝ) - dedekindZeta_residue K*x| ≤ R*x*w := by
    have hx' := hy.trans_le hx
    apply (h x hx'.le).trans
    rw [sub_eq_add_neg,Real.rpow_add hx',Real.rpow_one,←mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_nonpos hy hx (neg_nonpos.mpr (saving_pos K).le)).trans hp)
      (mul_pos hR hx').le
  have hu : ((idealBall K ⌊Y*(1+w)⌋₊).card:ℝ) - dedekindZeta_residue K*(Y*(1+w)) ≤
      R*(Y*2)*w := by
    apply (abs_le.mp (he _ hmono)).2.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith only [hw']) hy.le) hR.le) hw.le
  rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
  linarith only [hu,(abs_le.mp (he Y le_rfl)).1]

theorem normPartial_tail (K : Type) [Field K] [NumberField K] {γ : ℝ}
    (hγ : 0 < γ) (hD : 1 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, let w := (Real.log H)^(-D)
      ∀ (B : Finset (Ideal (𝓞 K))), (∀ F ∈ B, F ≠ 0) → ∀ (z : ℕ) (q : Ideal (𝓞 K) → ℝ),
      (∀ F ∈ B, |q F| ≤ 1) → (∀ F ∈ B, q F ≠ 0 → (primorial z).Coprime F.absNorm) →
      ∀ Y : ℝ, (H:ℝ)^γ ≤ Y →
        |normPartial B (q - columnMean B (normCode w) z q) Y| ≤ C*Y*w := by
  obtain ⟨C,hC,hb⟩ := thin_band K
  have ht : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [power_log_half one_pos (mul_pos hγ (saving_pos K)) D,
    ht.eventually_ge_atTop 1, eventually_gt_atTop (0:ℕ)] with H hp hl hH
  intro w B hB z q hq hs Y hY
  have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have hy := (Real.rpow_pos_of_pos hh γ).trans_le hY
  have hlog := zero_lt_one.trans_le hl
  have hw : 0 < w := Real.rpow_pos_of_pos hlog _
  have hw' : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl (by linarith only [hD])
  have he : Y^(-saving K) ≤ w := by
    apply (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hh γ) hY
      (neg_nonpos.mpr (saving_pos K).le)).trans
    rw [←Real.rpow_mul hh.le,mul_neg]
    rw [one_mul] at hp
    apply hp.trans
    unfold w
    rw [Real.rpow_neg hlog.le,←one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  apply (normPartial_centered B hB hw z q hq hs hy).trans
  exact (mul_le_mul_of_nonneg_left (hb w Y hw hw' hy he) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

theorem column_tail_pointwise (K : Type) [Field K] [NumberField K] (k θ : ℕ)
    (hn : 0 < n) (ha : 0 < a) (hac : a < c) (hbn : b < n) (hD : 1 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop,
      let B := idealBall K ⌊c*(H:ℝ)^n⌋₊
      let w := (Real.log H)^(-D)
      ∀ z : ℕ, ∀ J : Ideal (𝓞 K), J ≠ 0 → (J.absNorm:ℝ) ≤ (H:ℝ)^b →
      ∀ q : Ideal (𝓞 K) → ℝ,
      (∀ F ∈ B, |q F| ≤ 1) → (∀ F ∈ B, q F ≠ 0 → (primorial z).Coprime F.absNorm) →
      |rowModel K n k θ a c H (q - columnMean B (normCode w) z q) J| ≤
        C*(H:ℝ)^(n-k)*w*(1/(J.absNorm:ℝ)) := by
  obtain ⟨R,hR,hfactor⟩ := model_factor_bound K k θ hn ha hac
  obtain ⟨U,hU,htail⟩ := normPartial_tail K (half_pos (sub_pos.mpr hbn)) hD
  have hc := ha.trans hac
  refine ⟨U*(c+a)*R,by positivity,?_⟩
  filter_upwards [hfactor,htail,row_scale_lower ha hbn,row_scale_lower hc hbn,
    eventually_gt_atTop (1:ℕ)] with H hf ht hl hu hH
  intro B w z J hJ hN q hq hs
  have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr (by omega)
  have hj : 0 < (J.absNorm:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ))
  have hw : 0 < w := Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hH)) _
  have hp := ht B (fun _ h => (mem_idealBall.mp h).1) z q hq hs
  have h₁ := hp _ (hu _ hj hN)
  have h₂ := hp _ (hl _ hj hN)
  rw [row_model_partial k θ ha hac H _ J hJ,abs_mul]
  apply (mul_le_mul ((abs_sub ..).trans (add_le_add h₁ h₂)) hf (abs_nonneg _) (by positivity)).trans_eq
  change (U*(c*(H:ℝ)^n/J.absNorm)*w + U*(a*(H:ℝ)^n/J.absNorm)*w) *
    (R*(H:ℝ)^(n-k)/(H:ℝ)^n) = _
  field_simp

theorem column_tail_sum (K : Type) [Field K] [NumberField K] (k θ : ℕ)
    (hn : 0 < n) (ha : 0 < a) (hac : a < c)
    (hτ : 0 < τ) (hb : τ ≤ b) (hbn : b < n) (hD : 1 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop,
      let B := idealBall K ⌊c*(H:ℝ)^n⌋₊
      let w := (Real.log H)^(-D)
      ∀ z : ℕ, ∀ S : Finset (Ideal (𝓞 K)),
      (∀ J ∈ S, J ≠ 0 ∧ (J.absNorm:ℝ) ≤ (H:ℝ)^b ∧
        (primorial ⌊(H:ℝ)^τ⌋₊).Coprime J.absNorm) →
      ∀ q : Ideal (𝓞 K) → Ideal (𝓞 K) → ℝ,
      (∀ J ∈ S, ∀ F ∈ B, |q J F| ≤ 1) →
      (∀ J ∈ S, ∀ F ∈ B, q J F ≠ 0 → (primorial z).Coprime F.absNorm) →
      (∑ J ∈ S, |rowModel K n k θ a c H (q J - columnMean B (normCode w) z (q J)) J|) ≤
        C*(H:ℝ)^(n-k)*w := by
  obtain ⟨C,hC,hpoint⟩ := column_tail_pointwise K k θ hn ha hac hbn hD
  obtain ⟨M,hM,hm⟩ := MaynardPreSieve.reciprocal_mass K
  have ht : Tendsto (fun H : ℕ => (H:ℝ)^τ) atTop atTop :=
    (tendsto_rpow_atTop hτ).comp tendsto_natCast_atTop_atTop
  have hb' := hτ.trans_le hb
  refine ⟨C*(M*(1+b/τ)),by positivity,?_⟩
  filter_upwards [hpoint,ht.eventually_ge_atTop 2,eventually_gt_atTop (1:ℕ)] with H hp ht' hH
  intro B w z S hS q hq hs
  have hh : 1 < (H:ℝ) := by exact_mod_cast hH
  have hw : 0 < w := Real.rpow_pos_of_pos (Real.log_pos hh) _
  calc
    _ ≤ ∑ J ∈ S, C*(H:ℝ)^(n-k)*w*(1/(J.absNorm:ℝ)) :=
      sum_le_sum fun J hJ => hp z J (hS J hJ).1 (hS J hJ).2.1 (q J) (hq J hJ) (hs J hJ)
    _ ≤ C*(H:ℝ)^(n-k)*w * (M*(1+b/τ)) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (hm H τ b hh hτ hb ht' S hS) (by positivity)
    _ = _ := by ring

end MaynardBilinear

namespace MaynardBilinear

open Finset Filter NumberField CMGold MaynardMaximal MaynardTruncated MaynardFrozenSeries
open MaynardQuantitativeBrun MaynardBoxPreSieve MaynardSquarefree MaynardBrunSandwich
open MaynardSelbergUpper MaynardCoefficientMinima
open MaynardComparison (window)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n k θ m H z : ℕ} {τ b a c : ℝ}

theorem row_model_presift (n k θ : ℕ) (a c : ℝ) (H z : ℕ) (J : Ideal (𝓞 K))
    (hJ : J ≠ 0) (hcop : (primorial z).Coprime J.absNorm) :
    rowModel K n k θ a c H (roughWeight z (fun _ => 1)) J =
      (H:ℝ)^(n-k) * singularRatio K n θ (n-k) *
        (((preSift (window K n a c H) z J).card:ℝ) / (window K n a c H).card) := by
  let V := window K n a c H
  let W := V.filter (fun I => (primorial z).Coprime I.absNorm)
  let u := singularRatio K n θ (n-k) * (H:ℝ)^(n-k) / V.card
  have hs : W ⊆ idealBall K ⌊c*(H:ℝ)^n⌋₊ := (filter_subset ..).trans sdiff_subset
  calc
    _ = ∑ _D ∈ rowSupport K n a c H z J, u := by
      rw [rowModel,rowSupport,sum_filter]
      apply sum_congr rfl
      intro D _
      by_cases hw : D*J ∈ window K n a c H <;>
        simp only [roughWeight,modelWeight,windowWeight,u,V,hw,ite_true,ite_false,
          true_and,false_and,ite_mul,one_mul,zero_mul,mul_zero]
    _ = ∑ D ∈ idealBall K ⌊c*(H:ℝ)^n⌋₊ with J*D ∈ W, u := by
      apply sum_congr _ (fun _ _ => rfl)
      ext D
      simp only [rowSupport,mem_filter,W,V,map_mul,Nat.coprime_mul_iff_right,mul_comm J]
      exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ⟨h,hcop⟩,And.left⟩
    _ = ∑ _I ∈ preSift V z J, u := by
      rw [←cofactor_sum_eq W _ hs J hJ (fun _ => u),preSift,←filter_filter]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold u V; ring

private theorem euler_abs_le (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (θ z : ℕ) :
    |euler (density n m θ) z| ≤ 1 := by
  have h (p) (hp : p ∈ Nat.primesLE z) :
      0 ≤ 1-density n m θ p ∧ 1-density n m θ p ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := primeDensity_bounds (θ:=θ) hn hm hmn (Nat.prime_of_mem_primesLE hp)
    exact ⟨sub_nonneg.mpr h₂.le,sub_le_self _ h₁.le⟩
  unfold euler
  rw [abs_of_nonneg (prod_nonneg (fun p hp => (h p hp).1))]
  exact prod_le_one₀ (fun p hp => (h p hp).1) (fun p hp => (h p hp).2)

private theorem row_transfer {x r y α U V t ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hU : |U| ≤ 1) (he : |U-α*V| ≤ ε) (ht : |t-1/y*V| ≤ (1/y)*ε) :
    |x/r*U - x*α*t| ≤ x * (|1/r-1/y| + (1+|α|)*ε*(1/y)) := by
  have heq : x/r*U - x*α*t = x * ((1/r-1/y)*U + (1/y*(U-α*V) + α*(1/y*V-t))) := by ring
  rw [heq,abs_mul,abs_of_nonneg hx]
  apply mul_le_mul_of_nonneg_left _ hx
  apply (abs_add_le ..).trans
  apply add_le_add
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hU
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/y),abs_sub_comm (1/y*V)]
  exact (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_left ht (abs_nonneg _))).trans_eq (by ring)

private theorem row_main_bound (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm : 0 < n-k) (a c : ℝ) (H z : ℕ) (S : Finset (Ideal (𝓞 K))) {ε : ℝ}
    (hs : ∀ J ∈ S, J ≠ 0 ∧ (primorial z).Coprime J.absNorm)
    (he : |euler (density n (n-k) θ) z - singularRatio K n θ (n-k)*idealProduct K z| ≤ ε)
    (ht : ∀ J ∈ S,
      |((preSift (window K n a c H) z J).card:ℝ) / (window K n a c H).card -
        (1/(J.absNorm:ℝ)) * idealProduct K z| ≤ (1/(J.absNorm:ℝ))*ε) :
    (∑ J ∈ S, |mainTerm hn (Nat.sub_le n k) E H z J -
      rowModel K n k θ a c H (roughWeight z (fun _ => 1)) J|) ≤
    (H:ℝ)^(n-k) * ((∑ J ∈ S, |1/(idx hn (Nat.sub_le n k) E J:ℝ) - 1/(J.absNorm:ℝ)|) +
      (1+|singularRatio K n θ (n-k)|)*ε * ∑ J ∈ S, 1/(J.absNorm:ℝ)) := by
  rw [mul_sum (s:=S) (a:=(1+|singularRatio K n θ (n-k)|)*ε),←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro J hJ
  rw [mainTerm,base,row_model_presift n k θ a c H z J (hs J hJ).1 (hs J hJ).2]
  exact row_transfer (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
    (euler_abs_le hn hm (Nat.sub_le n k) θ z) he (ht J hJ)

private theorem log_half {x L α B : ℝ} (hx : 0 < x) (h : 2*((1+|α|)*B) ≤ x) :
    (1+|α|)*x^(-(L+1))*B ≤ (1/2:ℝ)/x^L := by
  rw [Real.rpow_neg hx.le,Real.rpow_add_one hx.ne']
  calc
    _ = ((1+|α|)*B/x) / x^L := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hx).mpr (by linarith only [h])) (by positivity)

theorem row_main_log_saving (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hn2 : 2 ≤ n) (hm2 : 2 ≤ n-k) (hθpos : 0 < θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (hτ : 0 < τ) (hb : τ ≤ b) (hbn : b < n) (ha : 0 < a) (hac : a < c)
    (L : ℝ) (hL : 0 < L) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ S : Finset (Ideal (𝓞 K)),
      (∀ J ∈ S, J ≠ 0 ∧ (J.absNorm:ℝ) ≤ (H:ℝ)^b ∧
        (primorial ⌊(H:ℝ)^τ⌋₊).Coprime J.absNorm) →
      (∑ J ∈ S, |mainTerm hn (Nat.sub_le n k) E H (cutoff κ C H) J -
        rowModel K n k θ a c H (roughWeight (cutoff κ C H) (fun _ => 1)) J|) ≤
          (H:ℝ)^(n-k)/(Real.log H)^L := by
  obtain ⟨κ₀,C₀,hκ₀,hC₀,hwin⟩ := window_log_saving K hn ha hac hbn (L+1) (by positivity)
  obtain ⟨D,hD,hdiff⟩ := rough_moduli_mass_error hn (Nat.sub_le n k) E hm2 hθpos hτ hb
  obtain ⟨M,_,hm⟩ := MaynardPreSieve.reciprocal_mass K
  let α := singularRatio K n θ (n-k)
  let B := M*(1+b/τ)
  have hlog : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun H : ℕ => (H:ℝ)^τ) atTop atTop :=
    (tendsto_rpow_atTop hτ).comp tendsto_natCast_atTop_atTop
  refine ⟨κ₀,C₀,hκ₀,hC₀,fun κ C hκ hκ' hC' => ?_⟩
  have hC := hC₀.trans_le hC'
  have heuler := euler_cutoff_log_saving hn2 hm2 (Nat.sub_le n k) hθpos hθ E hκ hC (L+1)
  filter_upwards [hwin κ C hκ hκ' hC',hdiff,heuler,cutoff_le_power hκ hC hτ,
    power_log_half hD hτ L,hlog.eventually_ge_atTop (2*((1+|α|)*B)),
    ht.eventually_ge_atTop 2,eventually_gt_atTop (1:ℕ)]
    with H hrow herror he hz hp hl ht' hH
  intro S hs
  have hx : 1 < (H:ℝ) := by exact_mod_cast hH
  have hlog' := Real.log_pos hx
  have hsub (J) (hJ : J ∈ S) : J ≠ 0 ∧ (primorial (cutoff κ C H)).Coprime J.absNorm :=
    ⟨(hs J hJ).1,Nat.Coprime.of_dvd_left (primorial_dvd_primorial hz) (hs J hJ).2.2⟩
  have hdiff' := herror S (fun J hJ => ⟨(hs J hJ).1,(hs J hJ).2.2,(hs J hJ).2.1⟩)
  have hmass : (∑ J ∈ S, 1/(J.absNorm:ℝ)) ≤ B := hm H τ b hx hτ hb ht' S hs
  have hpoint := row_main_bound hn E (k:=k) (by omega) a c H _ S hsub he
    (fun J hJ => by
      rw [Real.rpow_neg hlog'.le,←div_eq_mul_inv]
      exact hrow J (hs J hJ).1 (hs J hJ).2.1 (hsub J hJ).2)
  apply hpoint.trans
  have hhalf : (1+|α|)*(Real.log H)^(-(L+1)) * (∑ J ∈ S, 1/(J.absNorm:ℝ)) ≤
      (1/2:ℝ)/(Real.log H)^L :=
    (mul_le_mul_of_nonneg_left hmass (by positivity)).trans (log_half hlog' hl)
  exact (mul_le_mul_of_nonneg_left (add_le_add (hdiff'.trans hp) hhalf)
    (pow_nonneg (Nat.cast_nonneg H) (n-k))).trans_eq (by ring)

end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField CMGold MaynardMaximal MaynardCell MaynardComparison
open MaynardTruncated MaynardFrozenSeries MaynardBoxPreSieve
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {β : Type*} {n k θ M H z : ℕ} {a c : ℝ}
  {J : Ideal (𝓞 K)}

theorem coupled_sum {ι : Type*} (s : Finset ι) (f g h : ι → ℝ) {δ : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) (hh : ∀ i ∈ s, |h i| ≤ 1)
    (hd : 0 ≤ δ) (hv : ∀ i ∈ s, ∀ j ∈ s, |h i - h j| ≤ δ) :
    |(∑ i ∈ s, h i * f i) - ∑ i ∈ s, h i * g i| ≤
      |(∑ i ∈ s, f i) - ∑ i ∈ s, g i| + δ * ∑ i ∈ s, g i := by
  let R := ∑ i ∈ s, f i
  let Q := ∑ i ∈ s, g i
  let X := ∑ i ∈ s, h i*f i
  let Y := ∑ i ∈ s, h i*g i
  have hx : |X| ≤ R := by
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro i hi
    rw [abs_mul,abs_of_nonneg (hf i hi)]
    exact mul_le_of_le_one_left (hf i hi) (hh i hi)
  have hy : |Y| ≤ Q := by
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro i hi
    rw [abs_mul,abs_of_nonneg (hg i hi)]
    exact mul_le_of_le_one_left (hg i hi) (hh i hi)
  have hR : 0 ≤ R := (abs_nonneg _).trans hx
  have hQ : 0 ≤ Q := (abs_nonneg _).trans hy
  change |X-Y| ≤ |R-Q| + δ * Q
  rcases hR.eq_or_lt with he | hr
  · have hx0 := abs_nonpos_iff.mp (hx.trans he.ge)
    rw [←he,hx0,zero_sub,zero_sub,abs_neg,abs_neg,abs_of_nonneg hQ]
    exact hy.trans (le_add_of_nonneg_right (mul_nonneg hd hQ))
  have hxy : |X*Q-R*Y| ≤ R*(δ*Q) := by
    change |(∑ i ∈ s, h i*f i) * Q - (∑ i ∈ s, f i) * Y| ≤ (∑ i ∈ s, f i)*(δ*Q)
    rw [sum_mul,sum_mul,←sum_sub_distrib,sum_mul]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro i hi
    unfold Q Y
    rw [mul_sum,mul_sum,←sum_sub_distrib,mul_sum,mul_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro j hj
    rw [show h i*f i*g j - f i*(h j*g j) = f i*((h i-h j)*g j) by ring,abs_mul,abs_mul,
      abs_of_nonneg (hf i hi),abs_of_nonneg (hg j hj)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hv i hi j hj) (hg j hj)) (hf i hi)
  apply le_of_mul_le_mul_left _ hr
  rw [← abs_of_pos hr,← abs_mul,abs_of_pos hr,
    show R*(X-Y) = X*(R-Q) + (X*Q-R*Y) by ring,mul_add]
  refine (abs_add_le ..).trans (add_le_add ?_ hxy)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem rowModel_restrict (n k θ : ℕ) (H z : ℕ) (a c : ℝ)
    (q : Ideal (𝓞 K) → ℝ) (J : Ideal (𝓞 K)) :
    rowModel K n k θ a c H (roughWeight z q) J =
      ∑ D ∈ rowSupport K n a c H z J, q D * modelWeight K n k θ a c H (D*J) := by
  rw [rowModel,rowSupport,sum_filter]
  apply sum_congr rfl
  intro D _
  by_cases hw : D*J ∈ window K n a c H <;>
    simp only [roughWeight,modelWeight,windowWeight,hw,ite_true,ite_false,
      true_and,false_and,ite_mul,zero_mul,mul_zero]

theorem model_nonneg (hs : 0 ≤ singularRatio K n θ (n-k))
    (a c : ℝ) (H : ℕ) (D : Ideal (𝓞 K)) : 0 ≤ modelWeight K n k θ a c H D := by
  unfold modelWeight windowWeight
  split <;> positivity

theorem fiberMean_bound {α : Type*} (B : Finset α) (p : α → β) (q : α → ℝ)
    (hq : ∀ x ∈ B, |q x| ≤ 1) (x : α) :
    |fiberMean B p q x| ≤ 1 := by
  simpa only [sum_singleton] using fiberMean_norm B p ({0} : Finset ℕ) (fun _ => q)
    (fun y hy => by simpa only [sum_singleton] using hq y hy) x

def meanRow (K : Type) [Field K] [NumberField K] (n H : ℕ) (c : ℝ)
    (p : Ideal (𝓞 K) → β) (z : ℕ) (q : Ideal (𝓞 K) → ℝ) :=
  fiberMean ((idealBall K ⌊c*(H:ℝ)^n⌋₊).filter fun D => (primorial z).Coprime D.absNorm) p q

theorem coupled_row (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hac : a < c)
    (hb : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0 < H)
    (hs : 0 ≤ singularRatio K n θ (n-k)) (hJ : J ≠ 0) (hcop : (primorial z).Coprime J.absNorm)
    (p : Ideal (𝓞 K) → β) (q : Ideal (𝓞 K) → ℝ)
    (hq : ∀ D, |q D| ≤ 1) {δ : ℝ} (hd : 0 ≤ δ)
    (hv : ∀ D ∈ rowSupport K n a c H z J, ∀ F ∈ rowSupport K n a c H z J,
      |meanRow K n H c p z q D - meanRow K n H c p z q F| ≤ δ) :
    let B := idealBall K ⌊c*(H:ℝ)^n⌋₊
    let Q := rowModel K n k θ a c H (roughWeight z (fun _ => 1)) J
    |(∑ D ∈ B, columnMean B p z q D * multiplicity hn E b H (D*J)) -
      rowModel K n k θ a c H q J| ≤
      rowRemainder hn E b H z J + |mainTerm hn (Nat.sub_le n k) E H z J-Q| + δ*Q +
        |rowModel K n k θ a c H (q - columnMean B p z q) J| := by
  intro B Q
  let R := rowSupport K n a c H z J
  let h := meanRow K n H c p z q
  let f := fun D => multiplicity hn E b H (D*J)
  let g := fun D => modelWeight K n k θ a c H (D*J)
  have hsum : (∑ D ∈ R, g D) = Q := by
    unfold Q
    rw [rowModel_restrict]
    simp only [one_mul,R,g]
  have hmean (D) : |h D| ≤ 1 := fiberMean_bound _ p q (fun F _ => hq F) D
  have hdiff : rowModel K n k θ a c H (q - columnMean B p z q) J =
      rowModel K n k θ a c H q J - rowModel K n k θ a c H (columnMean B p z q) J := by
    simp only [rowModel,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [hdiff,abs_sub_comm (rowModel _ _ _ _ _ _ _ q J)]
  apply (abs_sub_le _ (rowModel K n k θ a c H (columnMean B p z q) J) _).trans
  apply add_le_add_left
  have hcouple := coupled_sum R f g h (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ => model_nonneg hs a c H _) (fun D _ => hmean D) hd hv
  rw [hsum,show (∑ D ∈ R, f D) = rowCount hn E b H z J from
    rowSupport_count hn E ha hac hb hH hJ hcop] at hcouple
  rw [columnMean,rowSupport_sum hn E ha hac hb hH,rowModel_restrict]
  exact hcouple.trans (add_le_add (abs_sub_le _ (mainTerm hn (Nat.sub_le n k) E H z J) _) le_rfl)

end
end MaynardBilinear

namespace MaynardBilinear

open NumberField Filter Finset MaynardMaximal MaynardTruncated MaynardFrozenSeries
open MaynardQuantitativeBrun MaynardBoxPreSieve MaynardTypeILevel MaynardStatement
open CMGold (idealBall)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n k M H θ z : ℕ} {a b' c τ D A R w : ℝ}

omit [NumberField K] in
private theorem prefix_weight_bound (T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g : Ideal (𝓞 K) → ℝ) (hg : ∀ F ∈ T, |g F| ≤ 1) (J F : Ideal (𝓞 K)) :
    |prefixWeight T U r g J F| ≤ 1 := by
  unfold prefixWeight
  split
  · next h => exact hg F h.1
  · simp

private theorem model_difference_bound (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hac : a < c)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0 < H)
    (hs : 0 ≤ singularRatio K n θ (n-k))
    (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (g : Ideal (𝓞 K) → ℝ)
    (hS : ∀ J ∈ S, J ≠ 0 ∧ (primorial z).Coprime J.absNorm)
    (hg : ∀ F ∈ T, |g F| ≤ 1)
    (hQ : ∀ J ∈ S, |rowModel K n k θ a c H (roughWeight z (fun _ => 1)) J| ≤
      R*(H:ℝ)^(n-k)*idealProduct K z / J.absNorm)
    (V : Ideal (𝓞 K) → ℝ) (hV : ∀ J ∈ S, 0 ≤ V J)
    (hv : ∀ J ∈ S, ∀ F ∈ rowSupport K n a c H z J, ∀ G ∈ rowSupport K n a c H z J,
      idealProduct K z *
        |meanRow K n H c (normCode w) z (prefixWeight T U r g J) F -
         meanRow K n H c (normCode w) z (prefixWeight T U r g J) G| ≤ V J) :
    let B := idealBall K ⌊c*(H:ℝ)^n⌋₊
    let q := prefixWeight T U r g
    |modelDifference hn E b H a c S T U r g (normCode w) z| ≤
      (∑ J ∈ S, rowRemainder hn E b H z J) +
      (∑ J ∈ S, |mainTerm hn (Nat.sub_le n k) E H z J -
        rowModel K n k θ a c H (roughWeight z (fun _ => 1)) J|) +
      R*(H:ℝ)^(n-k)*(∑ J ∈ S, V J / J.absNorm) +
      ∑ J ∈ S, |rowModel K n k θ a c H (q J - columnMean B (normCode w) z (q J)) J| := by
  intro B q
  have hp := idealProduct_pos K z
  unfold modelDifference
  dsimp only
  apply (abs_sum_le_sum_abs ..).trans
  rw [mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro J hJ
  have hd := div_nonneg (hV J hJ) hp.le
  have hm := coupled_row hn E ha hac hband hH hs (hS J hJ).1 (hS J hJ).2
    (normCode w) (q J) (prefix_weight_bound T U r g hg J) hd
    (fun F hF G hG => (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact hv J hJ F hF G hG))
  apply hm.trans
  apply add_le_add_left
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hQ J hJ)) hd).trans_eq
    (by field_simp)

private theorem comparison_scale (m : ℕ) {η : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hD : 1 < D) (hη : 0 < η) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop,
      (H:ℝ)^m/(Real.log H)^2 + (H:ℝ)^m/(Real.log H)^2 +
      R*(H:ℝ)^m*(A/(Real.log H)^2) + B*(H:ℝ)^m*(Real.log H)^(-D) ≤ η * scale m H := by
  have ht : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr := (ht.const_div_atTop (2+R*A)).add
    (((tendsto_rpow_neg_atTop (sub_pos.mpr hD)).comp ht).const_mul B)
  rw [mul_zero,add_zero] at hr
  filter_upwards [hr.eventually_le_const hη,ht.eventually_ge_atTop (2+R*A)] with H he hl
  have hlog : 0 < Real.log H := (by positivity : 0 < 2+R*A).trans_le hl
  change (2+R*A)/Real.log H + B*(Real.log H)^(-(D-1)) ≤ η at he
  apply le_trans _ (mul_le_mul_of_nonneg_right he (show 0 ≤ scale m H by unfold scale; positivity))
  rw [show -(D-1) = -D+1 by ring,Real.rpow_add_one hlog.ne',scale]
  apply le_of_eq
  field_simp
  ring

theorem model_comparison (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hn2 : 2 ≤ n) (hm2 : 2 ≤ n-k) (hθpos : 0 < θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hac : a < c) (hτ : 0 < τ) (hb : τ ≤ b')
    (hbm : b' < ((n-k:ℕ):ℝ)) (hD : 1 < D) (hA : 0 < A) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ η : ℝ, 0 < η → ∀ᶠ H : ℕ in atTop,
      let z := cutoff κ C H
      let w := (Real.log H)^(-D)
      ∀ M : ℕ, ∀ b : Fin (n-k) → Fin M, MaynardCell.inBand (n:=n) (k:=k) θ b a c →
      ∀ (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (g : Ideal (𝓞 K) → ℝ),
      RoughRows H τ b' S → (∀ F ∈ T, |g F| ≤ 1) →
      (∀ F ∈ T, (primorial ⌊(H:ℝ)^τ⌋₊).Coprime F.absNorm) →
      ∀ V : Ideal (𝓞 K) → ℝ, (∀ J ∈ S, 0 ≤ V J) →
      (∑ J ∈ S, V J / J.absNorm) ≤ A/(Real.log H)^2 →
      (∀ J ∈ S, ∀ F ∈ rowSupport K n a c H z J, ∀ G ∈ rowSupport K n a c H z J,
        idealProduct K z *
          |meanRow K n H c (normCode w) z (prefixWeight T U r g J) F -
           meanRow K n H c (normCode w) z (prefixWeight T U r g J) G| ≤ V J) →
      |modelDifference hn E b H a c S T U r g (normCode w) z| ≤ η * scale (n-k) H := by
  have hbn : b' < (n:ℝ) := hbm.trans_le (Nat.cast_le.mpr (Nat.sub_le n k))
  have hs := (singular_ratio_convergence K hn2 hm2 (Nat.sub_le n k) hθpos hθ E).2.2.1.le
  let σ := ((n-k:ℕ):ℝ)-b'
  have hσ : 0 < σ := sub_pos.mpr hbm
  have hσm : σ < ((n-k:ℕ):ℝ) := sub_lt_self _ (hτ.trans_le hb)
  obtain ⟨κ₁,C₁,hκ₁,hC₁,hrows⟩ := row_remainder_log hn E hm2 hσ hσm 2 zero_lt_two
  obtain ⟨κ₂,C₂,hκ₂,hC₂,hmain⟩ :=
    row_main_log_saving hn E hn2 hm2 hθpos hθ hτ hb hbn ha hac 2 zero_lt_two
  obtain ⟨κ₃,C₃,R,hκ₃,hC₃,hR,hrough⟩ := rough_row_upper K k θ hn ha hac hbn
  obtain ⟨B,_,htail⟩ := column_tail_sum K k θ hn ha hac hτ hb hbn hD
  refine ⟨min (min κ₁ κ₂) κ₃,max (max C₁ C₂) C₃,
    lt_min (lt_min hκ₁ hκ₂) hκ₃,hC₃.trans_le (le_max_right ..),?_⟩
  intro κ C hκ hκ' hC' η hη
  obtain ⟨hκ12,hκ3⟩ := le_min_iff.mp hκ'
  obtain ⟨hκ1,hκ2⟩ := le_min_iff.mp hκ12
  obtain ⟨hC12,hC3⟩ := max_le_iff.mp hC'
  obtain ⟨hC1,hC2⟩ := max_le_iff.mp hC12
  have hC := hC₃.trans_le hC3
  filter_upwards [hrows κ C hκ hκ1 hC1,hmain κ C hκ hκ2 hC2,
    hrough κ C hκ hκ3 hC3,htail,cutoff_le_power hκ hC hτ,
    comparison_scale (n-k) hA hR hD hη B,eventually_gt_atTop (0:ℕ)]
    with H hr hm hq ht hz hscale hH
  intro z w M b hband S T U r g hS hg hT V hV hsum hv
  have hj (J) (hJ : J ∈ S) : J ≠ 0 ∧ (primorial z).Coprime J.absNorm :=
    ⟨(hS J hJ).1,Nat.Coprime.of_dvd_left (primorial_dvd_primorial hz) (hS J hJ).2.2⟩
  have hsub : S ⊆ levelIdeals K (n-k) σ H (primorial z) := by
    intro J hJ
    refine (mem_levelIdeals K).mpr ⟨(hj J hJ).1,(hj J hJ).2,?_⟩
    rw [show ((n-k:ℕ):ℝ)-σ = b' from sub_sub_cancel ..]
    exact (hS J hJ).2.1
  have hr' := (sum_le_sum_of_subset_of_nonneg hsub
    (fun J _ _ => show 0 ≤ rowRemainder hn E b H z J from abs_nonneg _)).trans (hr M b)
  have htail' := ht z S hS (prefixWeight T U r g)
    (fun J _ F _ => prefix_weight_bound T U r g hg J F)
    (fun J _ F _ h => by
      unfold prefixWeight at h
      split at h
      · next hh => exact Nat.Coprime.of_dvd_left (primorial_dvd_primorial hz) (hT F hh.1)
      · exact (h rfl).elim)
  have hrow := model_difference_bound hn E ha hac hband hH hs S T U r g hj hg
    (fun J hJ => hq J (hS J hJ).1 (hS J hJ).2.1) V hV hv
  have hm' := hm S hS
  rw [Real.rpow_two] at hr' hm'
  exact hrow.trans ((add_le_add (add_le_add (add_le_add hr' hm')
    (mul_le_mul_of_nonneg_left hsum (by positivity))) htail').trans hscale)

end MaynardBilinear
