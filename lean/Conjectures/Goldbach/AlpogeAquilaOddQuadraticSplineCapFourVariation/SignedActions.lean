import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ColorFamily
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.KernelBounds

section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal

namespace AquilaSpline

theorem listTerm_nonpos (k : ℕ) (b : ℝ → ℝ≥0∞) {t : ℝ} (ht : t ≤ 0) :
    listTerm k b t = 0 := by
  have he : simplex k t = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx ↦ by
    have hsum : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ ↦ (hx.1 i).le)
    exact (not_lt_of_ge (ht.trans hsum)) hx.2)
  simp [listTerm,rankMass,slice,he]

def localAction (R : ℝ) (b : ℝ → ℝ≥0∞) (G : ℝ → ℕ → ℝ≥0∞) :=
  G 0 0 + ∑' k, ∫⁻ t in Ioo 0 R, listTerm k b t * G t (k+1)

variable {X C : Type*} [AddCommMonoid X]

def localActs (R : ℝ) (b : C → ℝ → ℝ≥0∞) (L : C → ℝ →+ X) (v : C → X)
    (H : X → ℝ≥0∞) : List C → X → ℝ≥0∞
  | [], z => H z
  | c::cs,z => localAction R (b c) (fun t n ↦ localActs R b L v H cs (z + L c t + n • v c))

def localJoint (R : ℝ) (b : C → ℝ → ℝ≥0∞) (L : C → ℝ →+ X) (v : C → X)
    (H : X → ℝ≥0∞) : List C → ℝ≥0∞
  | [] => 0
  | c::cs => localActs R b (fun d ↦ sumLine (L d)) (fun d ↦ (v d,0))
      (fun z ↦ scalarPin (b c) (R-z.2) (fun t n ↦ H (z.1+L c t+n•v c))) cs 0 +
    localJoint R b L v H cs

theorem wide_step_snd (L : ℝ →+ X) (v : X) (z : X × ℝ) (t : ℝ) (n : ℕ) :
    (z + sumLine L t + n • (v,0)).2 = z.2 + t := by simp [sumLine,Prod.smul_mk]

theorem freeActs_above (R : ℝ) (b : C → ℝ → ℝ≥0∞) (L : C → ℝ →+ X) (v : C → X)
    {G : (X × ℝ) → ℝ≥0∞} (hG : ∀ z, R ≤ z.2 → G z = 0) (cs : List C)
    (z : X × ℝ) (hz : R ≤ z.2) :
    freeActs b (fun d ↦ sumLine (L d)) (fun d ↦ (v d,0)) G cs z = 0 := by
  induction cs generalizing z with
  | nil => exact hG z hz
  | cons c cs ih =>
    rw [freeActs,scalarAction]
    rw [ih _ (by rw [wide_step_snd, add_zero]; exact hz), zero_add]
    apply tsum_eq_zero_iff.mpr
    intro k
    convert lintegral_zero_fun (μ := (volume : Measure ℝ)) using 1
    apply lintegral_congr
    intro t
    dsimp
    by_cases ht : t ≤ 0
    · simp [listTerm_nonpos _ _ ht]
    · rw [ih _ (by simp [sumLine]; linarith),mul_zero]

theorem freeActs_local (R : ℝ) (b : C → ℝ → ℝ≥0∞) (L : C → ℝ →+ X) (v : C → X)
    {G : (X × ℝ) → ℝ≥0∞} (hG : ∀ z, R ≤ z.2 → G z = 0) (cs : List C)
    (z : X × ℝ) (hz : 0 ≤ z.2) :
    freeActs b (fun d ↦ sumLine (L d)) (fun d ↦ (v d,0)) G cs z =
      localActs R b (fun d ↦ sumLine (L d)) (fun d ↦ (v d,0)) G cs z := by
  induction cs generalizing z with
  | nil => rfl
  | cons c cs ih =>
    rw [freeActs,localActs,scalarAction,localAction]
    congr 1
    · exact ih _ (by rw [wide_step_snd,add_zero]; exact hz)
    · apply tsum_congr
      intro k
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ Ioo 0 R
      · rw [Set.indicator_of_mem ht,ih _ (by rw [wide_step_snd]; linarith [ht.1])]
      · rw [Set.indicator_of_notMem ht]
        by_cases h0 : t ≤ 0
        · rw [listTerm_nonpos _ _ h0,zero_mul]
        · have hR : R ≤ t := le_of_not_gt (fun h ↦ ht ⟨lt_of_not_ge h0,h⟩)
          rw [freeActs_above R b L v hG cs _ (by rw [wide_step_snd]; linarith),mul_zero]

theorem jointActs_local [DecidableEq C] (R : ℝ) (b : C → ℝ → ℝ≥0∞) (L : C → ℝ →+ X)
    (v : C → X) (H : X → ℝ≥0∞) (cs : List C) :
    jointActs b L v H R cs = localJoint R b L v H cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [jointActs,localJoint,ih]
    congr 1
    apply freeActs_local
    · intro z hz
      simp [scalarPin,listTerm_nonpos _ _ (sub_nonpos.mpr hz)]
    · exact le_rfl

end AquilaSpline

end
end

section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal

namespace AquilaSpline

def layerWeight (c a : ℝ) := floorWeight c (ENNReal.ofReal a)

theorem listTerm_all_scaled (k : ℕ) {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (t : ℝ) :
    listTerm k (layerWeight c a) t = ENNReal.ofReal (scaledLayer k c a t) := by
  by_cases ht : 0 < t
  · exact listTerm_scaled k hc ha ht
  · rw [listTerm_nonpos _ _ (le_of_not_gt ht)]
    have hq : t/c < (k+1 : ℕ) := (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt ht) hc.le).trans_lt (by positivity)
    simp [scaledLayer,layer_vanish k hq]

theorem listSum_bounded {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (ha' : a ≤ 1) (t : ℝ) :
    listSum (layerWeight c a) t ≤ ENNReal.ofReal (a/c) := by
  by_cases ht : 0 < t
  · rw [layerWeight,listSum_hard hc ha ht]
    exact ENNReal.ofReal_le_ofReal (hardDensity_uniform hc ha ha' t)
  · simp [listSum,listTerm_nonpos _ _ (le_of_not_gt ht)]

theorem oneLayer_bound (k : ℕ) {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (ha' : a ≤ 1) (t : ℝ) :
    listTerm k (layerWeight c a) t ≤ ENNReal.ofReal (a/c) := by
  apply le_trans _ (listSum_bounded hc ha ha' t)
  exact le_tsum (fun j ↦ listTerm j (layerWeight c a) t) k

theorem layer_cut {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∃ N : ℕ, ∀ k, N ≤ k → ∀ t ≤ R, ∀ a, scaledLayer k c a t = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (R/c)
  refine ⟨N,fun k hk t ht a ↦ ?_⟩
  have h : t/c < (k+1 : ℕ) := (div_le_div_of_nonneg_right ht hc.le).trans_lt
    (hN.trans_le (Nat.cast_le.mpr (by omega)))
  simp [scaledLayer,layer_vanish k h]

theorem layer_sign (k : ℕ) (c a s t : ℝ) :
    scaledLayer k c (s*a) t = s^(k+1) * scaledLayer k c a t := by
  unfold scaledLayer
  rw [mul_pow]
  ring

theorem scalarPin_bound {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (ha' : a ≤ 1) (t : ℝ)
    {P : ℝ → ℕ → ℝ≥0∞} {A : ℝ≥0∞} (hp : ∀ x n, P x n ≤ A) :
    scalarPin (layerWeight c a) t P ≤ ENNReal.ofReal (a/c) * A := by
  unfold scalarPin
  calc
    _ ≤ ∑' k, listTerm k (layerWeight c a) t * A := tsum_le_tsum (fun k ↦
        mul_le_mul' le_rfl (hp t (k+1)))
    _ = listSum (layerWeight c a) t * A := ENNReal.tsum_mul_right
    _ ≤ _ := mul_le_mul' (listSum_bounded hc ha ha' t) le_rfl

theorem localAction_bound {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (ha' : a ≤ 1) (R : ℝ)
    {P : ℝ → ℕ → ℝ≥0∞} {A : ℝ≥0∞} (hp : ∀ x n, P x n ≤ A) :
    localAction R (layerWeight c a) P ≤ A +
      (ENNReal.ofReal (a/c) * A) * volume (Ioo 0 R) := by
  unfold localAction
  apply add_le_add (hp 0 0)
  calc
    _ ≤ ∑' k, ∫⁻ t in Ioo 0 R, listTerm k (layerWeight c a) t * A :=
      tsum_le_tsum (fun k ↦ lintegral_mono (fun t ↦ mul_le_mul' le_rfl (hp t (k+1))))
    _ = ∫⁻ t in Ioo 0 R, listSum (layerWeight c a) t * A := by
      rw [← lintegral_tsum]
      · exact lintegral_congr (fun t ↦ ENNReal.tsum_mul_right)
      · intro k
        exact ((listTerm_measurable k (floorWeight_measurable _ _)).mul_const A).aemeasurable
    _ ≤ ∫⁻ _ in Ioo 0 R, ENNReal.ofReal (a/c) * A :=
      lintegral_mono (fun t ↦ mul_le_mul' (listSum_bounded hc ha ha' t) le_rfl)
    _ = _ := by simp

theorem layer_integral_finite (k : ℕ) {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (ha' : a ≤ 1) (R : ℝ)
    {P : ℝ → ℝ≥0∞} {A : ℝ≥0∞} (hA : A ≠ ⊤) (hp : ∀ t, P t ≤ A) :
    (∫⁻ t in Ioo 0 R, listTerm k (layerWeight c a) t * P t) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := (ENNReal.ofReal (a/c) * A) * volume (Ioo 0 R))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) (by simp)) ?_
  calc
    _ ≤ ∫⁻ _ in Ioo 0 R, ENNReal.ofReal (a/c) * A := lintegral_mono (fun t ↦
      mul_le_mul' (oneLayer_bound k hc ha ha' t) (hp t))
    _ = _ := by simp

theorem layer_integral_real (k : ℕ) {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (R : ℝ)
    {P : ℝ → ℝ≥0∞} (hm : Measurable P) {A : ℝ≥0∞} (hA : A ≠ ⊤) (hp : ∀ t, P t ≤ A) :
    (∫⁻ t in Ioo 0 R, listTerm k (layerWeight c a) t * P t).toReal =
      ∫ t in Ioo 0 R, scaledLayer k c a t * (P t).toReal := by
  have hl := listTerm_measurable k (floorWeight_measurable c (ENNReal.ofReal a))
  rw [← integral_toReal (f := fun t ↦ listTerm k (layerWeight c a) t * P t)
    (hl.mul hm).aemeasurable (ae_of_all _ (fun t ↦ by
      rw [listTerm_all_scaled k hc ha]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hp t).trans_lt hA.lt_top)))]
  apply integral_congr_ae
  exact ae_of_all _ (fun t ↦ by dsimp only; rw [listTerm_all_scaled k hc ha, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (scaledLayer_nonneg k hc ha t)])

theorem localAction_toReal {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (ha' : a ≤ 1) (R : ℝ)
    {P : ℝ → ℕ → ℝ≥0∞} (hm : ∀ n, Measurable (fun t ↦ P t n)) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hp : ∀ t n, P t n ≤ A) (N : ℕ) (hN : ∀ k, N ≤ k → ∀ t ≤ R, scaledLayer k c a t = 0) :
    (localAction R (layerWeight c a) P).toReal = (P 0 0).toReal +
      ∑ k ∈ range N, ∫ t in Ioo 0 R, scaledLayer k c a t * (P t (k+1)).toReal := by
  have hzero (k : ℕ) (hk : k ∉ range N) :
      (∫⁻ t in Ioo 0 R, listTerm k (layerWeight c a) t * P t (k+1)) = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Ioo (fun t ht ↦ by
      rw [listTerm_all_scaled k hc ha,hN k (Nat.le_of_not_gt (mt mem_range.mpr hk)) t ht.2.le,
        ENNReal.ofReal_zero,zero_mul])]
    simp
  have hfin (k : ℕ) := layer_integral_finite k hc ha ha' R hA (fun t ↦ hp t (k+1))
  rw [localAction,tsum_eq_sum hzero,ENNReal.toReal_add
    (ne_top_of_le_ne_top hA (hp 0 0)) (ENNReal.sum_ne_top.mpr (fun k _ ↦ hfin k)),
    ENNReal.toReal_sum (fun k _ ↦ hfin k)]
  congr 1
  exact Finset.sum_congr rfl (fun k _ ↦ layer_integral_real k hc ha R (hm (k+1)) hA (fun t ↦ hp t (k+1)))

end AquilaSpline

end
end

section

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal

namespace AquilaSpline

theorem projection_mul_bounded {F G : ℝ → ℝ} (hf : boundedField F) (hg : boundedField G) :
    boundedField (fun x ↦ F x * G x) := by
  obtain ⟨hm,A,hA⟩ := hf
  obtain ⟨hn,B,hB⟩ := hg
  refine ⟨hm.mul hn,|A| * |B|,fun x ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hA x).trans (le_abs_self _)) ((hB x).trans (le_abs_self _))
    (abs_nonneg _) (abs_nonneg _)

theorem projection_toReal_bounded {P : ℝ → ℝ≥0∞} (hm : Measurable P)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (hp : ∀ x, P x ≤ A) : boundedField (fun x ↦ (P x).toReal) := by
  refine ⟨hm.ennreal_toReal,A.toReal,fun x ↦ ?_⟩
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hA (hp x)

theorem projection_sub_bounded {F G : ℝ → ℝ} (hf : boundedField F) (hg : boundedField G) :
    boundedField (fun t ↦ F t - G t) := by
  obtain ⟨hm,A,hA⟩ := hf
  obtain ⟨hn,B,hB⟩ := hg
  exact ⟨hm.sub hn,A+B,fun t ↦ (abs_sub _ _).trans (add_le_add (hA t) (hB t))⟩

def kernelAct (R : ℝ) (u G : ℝ → ℝ) := G 0 + ∫ t in Ioo 0 R, u t * G t

theorem localAction_project {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (ha' : a ≤ 1) (R s : ℝ)
    {P N : ℝ → ℕ → ℝ≥0∞} (hmP : ∀ n, Measurable (fun t ↦ P t n))
    (hmN : ∀ n, Measurable (fun t ↦ N t n)) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hp : ∀ t n, P t n ≤ A) (hn : ∀ t n, N t n ≤ A)
    {F : ℝ → ℝ} (hF : ∀ t n, (P t n).toReal - (N t n).toReal = s^n * F t) :
    (localAction R (layerWeight c a) P).toReal - (localAction R (layerWeight c a) N).toReal =
      kernelAct R (hardDensity c (s*a)) F := by
  have hat (t : ℝ) : (P t 0).toReal - (N t 0).toReal = F t := by simpa using hF t 0
  have hfield : boundedField F := by
    rw [← funext hat]
    exact projection_sub_bounded (projection_toReal_bounded (hmP 0) hA (fun t ↦ hp t 0))
      (projection_toReal_bounded (hmN 0) hA (fun t ↦ hn t 0))
  obtain ⟨K,hK⟩ := layer_cut hc R
  have hcut (k : ℕ) (hk : K ≤ k) (t : ℝ) (ht : t ≤ R) := hK k hk t ht a
  rw [localAction_toReal hc ha ha' R hmP hA hp K hcut,
    localAction_toReal hc ha ha' R hmN hA hn K hcut, add_sub_add_comm,hat,
    ← Finset.sum_sub_distrib,kernelAct]
  congr 1
  have hrow (k : ℕ) :
      (∫ t in Ioo 0 R, scaledLayer k c a t * (P t (k+1)).toReal) -
        (∫ t in Ioo 0 R, scaledLayer k c a t * (N t (k+1)).toReal) =
      ∫ t in Ioo 0 R, scaledLayer k c (s*a) t * F t := by
    have hL := scaledLayer_bounded k c a
    have hI := (projection_mul_bounded hL
      (projection_toReal_bounded (hmP (k+1)) hA (fun t ↦ hp t (k+1)))).integrable (volume.restrict (Ioo 0 R))
    have hJ := (projection_mul_bounded hL
      (projection_toReal_bounded (hmN (k+1)) hA (fun t ↦ hn t (k+1)))).integrable (volume.restrict (Ioo 0 R))
    rw [← integral_sub hI hJ]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    dsimp only
    rw [← mul_sub,hF,layer_sign]
    ring
  simp only [hrow]
  rw [← integral_finsetSum _ (fun k _ ↦ (projection_mul_bounded (scaledLayer_bounded k c (s*a))
    hfield).integrable (volume.restrict (Ioo 0 R)))]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [← Finset.sum_mul,hardDensity_eq_sum hc,tsum_eq_sum (s := range K)
    (fun k hk ↦ hK k (Nat.le_of_not_gt (mt mem_range.mpr hk)) t ht.2.le (s*a))]

theorem scalarPin_toReal {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (t : ℝ)
    {P : ℝ → ℕ → ℝ≥0∞} {A : ℝ≥0∞} (hA : A ≠ ⊤) (hp : ∀ n, P t n ≤ A)
    (K : ℕ) (hK : ∀ k, K ≤ k → scaledLayer k c a t = 0) :
    (scalarPin (layerWeight c a) t P).toReal =
      ∑ k ∈ range K, scaledLayer k c a t * (P t (k+1)).toReal := by
  have hzero (k : ℕ) (hk : k ∉ range K) :
      listTerm k (layerWeight c a) t * P t (k+1) = 0 := by
    rw [listTerm_all_scaled k hc ha,hK k (Nat.le_of_not_gt (mt mem_range.mpr hk)),ENNReal.ofReal_zero,zero_mul]
  rw [scalarPin,tsum_eq_sum hzero,ENNReal.toReal_sum (fun k _ ↦ by
    rw [listTerm_all_scaled k hc ha]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hA (hp (k+1))))]
  apply Finset.sum_congr rfl
  intro k _
  rw [listTerm_all_scaled k hc ha,ENNReal.toReal_mul,ENNReal.toReal_ofReal (scaledLayer_nonneg k hc ha t)]

theorem scalarPin_project {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (t s : ℝ)
    {P N : ℝ → ℕ → ℝ≥0∞} {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hp : ∀ n, P t n ≤ A) (hn : ∀ n, N t n ≤ A)
    {F : ℝ} (hF : ∀ n, (P t n).toReal - (N t n).toReal = s^n * F) :
    (scalarPin (layerWeight c a) t P).toReal - (scalarPin (layerWeight c a) t N).toReal =
      hardDensity c (s*a) t * F := by
  obtain ⟨K,hK⟩ := layer_cut hc t
  have hcut (k : ℕ) (hk : K ≤ k) := hK k hk t le_rfl a
  rw [scalarPin_toReal hc ha t hA hp K hcut,scalarPin_toReal hc ha t hA hn K hcut,
    ← Finset.sum_sub_distrib,hardDensity_eq_sum hc,tsum_eq_sum (s := range K)
      (fun k hk ↦ hK k (Nat.le_of_not_gt (mt mem_range.mpr hk)) t le_rfl (s*a)),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_sub,hF,layer_sign]
  ring

end AquilaSpline

end
end
