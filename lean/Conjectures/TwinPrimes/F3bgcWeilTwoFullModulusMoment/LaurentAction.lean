import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Generic
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Perturb


namespace FullMoment.Affine.HVar
open Polynomial Finset Filter Dwork GermExpansion Topology
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

variable {v w : ℤ → K}

lemma finite_bound (hv : Tendsto v cofinite (𝓝 0)) : ∃ L : ℝ, 0 < L ∧ ∀ z, ‖v z‖ ≤ L := by
  obtain ⟨s,hs⟩ := finite_large hv zero_lt_one
  have hl : 0 ≤ ∑ z ∈ s, ‖v z‖ := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(∑ z ∈ s, ‖v z‖) + 1,by positivity,fun z => ?_⟩
  by_cases hz : z ∈ s
  · exact (single_le_sum (f := fun i => ‖v i‖) (fun _ _ => norm_nonneg _) hz).trans
      (le_add_of_nonneg_right zero_le_one)
  exact (not_lt.mp (mt (hs z).mpr hz)).trans (le_add_of_nonneg_left hl)

lemma rows_product (hv : Tendsto v cofinite (𝓝 0)) (hw : Tendsto w cofinite (𝓝 0)) :
    Tendsto (fun p : ℤ × ℤ => v p.1 * w p.2) cofinite (𝓝 0) := by
  obtain ⟨A,hA,ha⟩ := finite_bound hv
  obtain ⟨B,hB,hb⟩ := finite_bound hw
  apply Metric.tendsto_nhds.mpr
  intro u hu
  have hs := (tendsto_zero_iff_norm_tendsto_zero.mp hv).eventually
    (gt_mem_nhds (div_pos hu hB))
  have ht := (tendsto_zero_iff_norm_tendsto_zero.mp hw).eventually
    (gt_mem_nhds (div_pos hu hA))
  apply eventually_cofinite.mpr
  refine ((eventually_cofinite.mp hs).prod (eventually_cofinite.mp ht)).subset ?_
  intro p hp
  change ¬ dist (v p.1 * w p.2) 0 < u at hp
  rw [dist_zero_right,norm_mul] at hp
  constructor
  · intro h
    exact hp ((mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)).trans_lt ((lt_div_iff₀ hB).mp h))
  · intro h
    exact hp ((mul_le_mul_of_nonneg_right (ha _) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀' hA).mp h))

def convolution (v w : ℤ → K) (z : ℤ) : K := ∑' k : ℤ, v k * w (z-k)

def stratify : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2,p.1-p.2)
  invFun p := (p.1+p.2,p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

lemma convolution_zero (hv : Tendsto v cofinite (𝓝 0)) (hw : Tendsto w cofinite (𝓝 0)) :
    Tendsto (convolution v w) cofinite (𝓝 0) := by
  have hs : Summable (fun p : ℤ × ℤ => v p.1 * w p.2) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
    exact rows_product hv hw
  exact ((stratify.summable_iff.mpr hs).prod).tendsto_cofinite_zero

lemma laurent_mul (hv : Tendsto v cofinite (𝓝 0)) (hw : Tendsto w cofinite (𝓝 0)) :
    laurent (convolution v w) = laurent v * laurent w := by
  apply PowerSeries.ext
  intro n
  let F (p : ℤ × ℤ) := v p.1 * w p.2 * PowerSeries.coeff n (zterm oneCenter (p.1+p.2))
  have hs : Summable F := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp (rows_product hv hw))
    unfold F
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (zterm_norm oneCenter monoX _ n)
  calc
    _ = ∑' p, (F ∘ stratify) p := by
      rw [← ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff K).mp
        (laurent_sum (convolution_zero hv hw)) n).tsum_eq,
        (stratify.summable_iff.mpr hs).tsum_prod]
      refine tsum_congr fun z => ?_
      rw [PowerSeries.coeff_smul,smul_eq_mul,convolution,← tsum_mul_right]
      exact tsum_congr fun k => by simp [F,stratify]
    _ = ∑' p, F p := stratify.tsum_eq F
    _ = _ := by
      rw [hs.tsum_prod,← ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff K).mp
        ((laurent_sum hv).mul_right (laurent w)) n).tsum_eq]
      refine tsum_congr fun j => ?_
      rw [← ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff K).mp
        ((laurent_sum hw).mul_left (v j • zterm oneCenter j)) n).tsum_eq]
      refine tsum_congr fun k => ?_
      simp only [F,zterm_add,smul_mul_assoc,mul_smul_comm,smul_smul,
        PowerSeries.coeff_smul,smul_eq_mul]
      rw [mul_comm (v j)]


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Polynomial Finset Filter Dwork GermExpansion Topology
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

variable {v w : ℤ → K}

variable {I J : Type}

def row (v : I × ℤ → K) (i : I) : ℤ → K := fun z => v (i,z)

lemma row_zero {v : I × ℤ → K} (hv : Tendsto v cofinite (𝓝 0)) (i : I) :
    Tendsto (row v i) cofinite (𝓝 0) :=
  hv.comp (show Function.Injective (fun z : ℤ => (i,z)) from
    fun _ _ h => congrArg Prod.snd h).tendsto_cofinite

lemma laurent_finite (s : Finset I) (v : I → ℤ → K) (hv : ∀ i, Tendsto (v i) cofinite (𝓝 0)) :
    Tendsto (∑ i ∈ s, v i) cofinite (𝓝 0) ∧
      laurent (∑ i ∈ s, v i) = ∑ i ∈ s, laurent (v i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty,laurent_zero]
    exact ⟨tendsto_const_nhds,rfl⟩
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,laurent_add (hv i) ih.1,ih.2]
    exact ⟨by simpa only [zero_add] using! (hv i).add ih.1,rfl⟩

def col (T : (I × ℤ → K) → J × ℤ → K) (j : J) (i : I) :=
  row (T (Pi.single (i,0) 1)) j

structure LaurentAction (admissible : (I × ℤ → K) → Prop) (T : (I × ℤ → K) → J × ℤ → K) : Prop where
  decay : ∀ j i, Tendsto (col T j i) cofinite (𝓝 0)
  shift : ∀ i k j z, T (Pi.single (i,k) 1) (j,z) = col T j i (z-k)
  expand : ∀ f, admissible f → ∀ j z,
    HasSum (fun p : I × ℤ => f p * T (Pi.single p 1) (j,z)) (T f (j,z))

def laurentMatrix (T : (I × ℤ → K) → J × ℤ → K) (j : J) (i : I) : S :=
  laurent (col T j i)

namespace LaurentAction
variable {admissible : (I × ℤ → K) → Prop} {T : (I × ℤ → K) → J × ℤ → K}
  (h : LaurentAction admissible T)
include h

lemma approx (j : J) (i : I) : Approx (laurentMatrix T j i) := laurent_approx (h.decay j i)

variable [Fintype I] {f : I × ℤ → K}

lemma eval (hf : admissible f) (j : J) :
    row (T f) j = ∑ i, convolution (row f i) (col T j i) := by
  funext z
  have ht := h.expand f hf j z
  rw [row,← ht.tsum_eq,ht.summable.tsum_prod,tsum_fintype]
  simp only [Finset.sum_apply,convolution,row,h.shift]

lemma matrix (hf : admissible f) (hv : ∀ i, Tendsto (row f i) cofinite (𝓝 0)) (j : J) :
    Tendsto (row (T f) j) cofinite (𝓝 0) ∧
      laurent (row (T f) j) = ∑ i, laurentMatrix T j i * laurent (row f i) := by
  rw [h.eval hf]
  have hz := laurent_finite univ (fun i => convolution (row f i) (col T j i))
    (fun i => convolution_zero (hv i) (h.decay j i))
  refine ⟨hz.1,hz.2.trans (sum_congr rfl fun i _ => ?_)⟩
  rw [laurent_mul (hv i) (h.decay j i),mul_comm,laurentMatrix]

lemma matrix_pair (hf : admissible f) (hv : Tendsto f cofinite (𝓝 0)) (j : J) :
    laurent (row (T f) j) = ∑ i, laurentMatrix T j i * laurent (row f i) :=
  (h.matrix hf (row_zero hv) j).2

end LaurentAction

end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Polynomial Finset Filter Dwork GermExpansion Topology
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

variable {v w : ℤ → K}

variable {I J : Type} {a : I → ℝ} {b : J → ℝ} {σ : ℝ}
  {T : (I → K) → J → K}

def Small (a : I → ℝ) (f : I → K) : Prop :=
  Tendsto (fun i => ‖f i‖ * a i) cofinite (𝓝 0)

lemma Op.expand [DecidableEq I] (h : Op a b σ T) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {f : I → K} (hf : Small a f) (j : J) :
    HasSum (fun i => f i * T (Pi.single i 1) j) (T f j) := by
  let w (i : I) : PosReal := ⟨a i,ha i⟩
  have hd (x : WeightedC0 3 I w) : Dom a x := ⟨‖x‖,norm_nonneg x,WeightedC0.term_le_norm x⟩
  let l : WeightedC0 3 I w →ₗ[K] K :=
    { toFun x := T x j
      map_add' x y := congrFun (h.add (hd x) (hd y)) j
      map_smul' c x := congrFun (h.smul c (hd x)) j }
  have hl (x : WeightedC0 3 I w) : ‖l x‖ ≤ (σ/b j)*‖x‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (hb j)]
    exact h.bound (x := x) (norm_nonneg x) (WeightedC0.term_le_norm x) j
  let L := l.mkContinuous (σ/b j) hl
  let v : WeightedC0 3 I w := ⟨f,hf⟩
  have hs := L.hasSum (WeightedC0.hasSum_single v)
  refine hs.congr_fun (fun i => ?_)
  have he : WeightedC0.single (w := w) i (v i) = f i • WeightedC0.single (w := w) i 1 := by
    simpa only [mul_one] using! (WeightedC0.single_smul (w := w) i (v i) 1)
  have ht : (⇑(WeightedC0.single (w := w) i (1 : K))) = Pi.single i 1 := by
    funext k
    by_cases hk : k = i
    · subst k; simp
    · simp [WeightedC0.single_apply_ne hk,Pi.single_eq_of_ne hk]
  rw [he,map_smul,smul_eq_mul,← ht]
  rfl

def RowIncreasing (a : I × ℤ → ℝ) : Prop :=
  ∀ i, Tendsto (fun z => (a (i,z))⁻¹) cofinite (𝓝 0)

lemma Dom.row_zero {a : I × ℤ → ℝ} {x : I × ℤ → K} (hx : Dom a x)
    (ha : ∀ i, 0 < a i) (ha' : RowIncreasing a) (i : I) :
    Tendsto (row x i) cofinite (𝓝 0) := by
  obtain ⟨A,-,hA⟩ := hx
  have h := (ha' i).const_mul A
  rw [mul_zero] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h
  rw [← div_eq_mul_inv,le_div_iff₀ (ha _)]
  exact hA _

lemma Dom.small {p : I → ℝ} {x : I → K} (hx : Dom p x)
    (hp : ∀ i, 0 < p i) (ha : ∀ i, 0 < a i)
    (hr : Tendsto (fun i => a i / p i) cofinite (𝓝 0)) : Small a x := by
  obtain ⟨A,-,hA⟩ := hx
  have h := hr.const_mul A
  rw [mul_zero] at h
  refine squeeze_zero (fun i => mul_nonneg (norm_nonneg _) (ha i).le) (fun i => ?_) h
  rw [← mul_div_assoc,le_div_iff₀ (hp i),mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hA _) (ha i).le

lemma Op.action {a : I × ℤ → ℝ} {b : J × ℤ → ℝ} {T : (I × ℤ → K) → J × ℤ → K}
    (h : Op a b σ T) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hb' : RowIncreasing b)
    (hs : ∀ i k j z, T (Pi.single (i,k) 1) (j,z) = T (Pi.single (i,0) 1) (j,z-k)) :
    LaurentAction (Small a) T := by
  refine ⟨fun j i => ?_,hs,fun _ hf j z => h.expand ha hb hf (j,z)⟩
  have hx : Dom a (Pi.single (i,0) 1) := by
    refine ⟨a (i,0),(ha _).le,fun p => ?_⟩
    by_cases hp : p = (i,0)
    · subst p; simp
    simp [Pi.single_eq_of_ne hp,(ha (i,0)).le]
  exact (h.dom hx).row_zero hb hb' j


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Polynomial Finset Filter Dwork GermExpansion Topology
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

variable {v w : ℤ → K}

open TgfqtLongProof TgfqtLongProof.EvalSum

lemma euler_row_zero (hv : Tendsto v cofinite (𝓝 0)) :
    Tendsto (fun z : ℤ => (z:K) * v z) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun z => norm_nonneg _) (fun z => ?_)
    (tendsto_zero_iff_norm_tendsto_zero.mp hv)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K _)

lemma laurent_relation (hv : Tendsto v cofinite (𝓝 0)) (hw : Tendsto w cofinite (𝓝 0))
    (a : K) (he : ∀ z : ℤ, (z:K) * v z + w z + a * v (z-1) = 0) :
    H * PowerSeries.derivative (laurent v) + laurent w +
      PowerSeries.C a * H * laurent v = 0 := by
  have hi : (fun z : ℤ => (z:K) * v z) + w = (-a) • fun z => v (z-1) := by
    funext z
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_mul]
    exact eq_neg_of_add_eq_zero_left (he z)
  have ht := congrArg laurent hi
  rw [laurent_add (euler_row_zero hv) hw,laurent_smul,laurent_shift hv,laurent_euler hv,
    PowerSeries.smul_eq_C_mul,map_neg,neg_mul,← mul_assoc] at ht
  exact eq_neg_iff_add_eq_zero.mp ht

variable {I : Type} [Fintype I] {π : K} {admissible : (I × ℤ → K) → Prop}
  {T : (I × ℤ → K) → I × ℤ → K}

theorem LaurentAction.generic (h : LaurentAction admissible T) (hπ : ‖π‖^2 = (3:ℝ)⁻¹) :
    ∃ (d : ℕ) (c : FF 3 d 1), 0 < d ∧
      ∀ v : I × ℤ → K, admissible v → (∀ i, Tendsto (row v i) cofinite (𝓝 0)) →
      (∀ i (z : ℤ), (z:K) * v (i,z) + T v (i,z) + (π * lift 3 d 1 c) * v (i,z-1) = 0) →
      v = 0 := by
  obtain ⟨d,c,hd,hc⟩ := generic_lift hπ (laurentMatrix T)
  refine ⟨d,c,hd,fun v hv hz he => ?_⟩
  have hf : (fun i => laurent (row v i)) = 0 := by
    refine hc _ (fun i => laurent_approx (hz i)) (fun i => ?_)
    obtain ⟨ht,hm⟩ := h.matrix hv hz i
    rw [← hm]
    exact laurent_relation (hz i) ht _ (he i)
  funext p
  exact congrFun (laurent_inj (hz p.1) (congrFun hf p.1)) p.2


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Polynomial Finset Filter Dwork GermExpansion Topology
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

variable {v w : ℤ → K}

open TgfqtLongProof TgfqtLongProof.EvalSum

variable {I : Type} {a b : I → ℝ} {ρ τ σ : ℝ}

def radial (a : I → ℝ) (ρ : ℝ) (p : I × ℤ) := a p.1 * ρ^p.2.natAbs

lemma radial_pos (ha : ∀ i, 0 < a i) (hr : 1 < ρ) (p : I × ℤ) :
    0 < radial a ρ p := mul_pos (ha _) (pow_pos (by linarith : 0 < ρ) _)

lemma radial_inc (a : I → ℝ) (hr : 1 < ρ) : RowIncreasing (radial a ρ) := by
  intro i
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (by linarith : 0 ≤ ρ)) (inv_lt_one_of_one_lt₀ hr)).comp abs_proper).const_mul
      (a i)⁻¹
  simpa only [radial,mul_inv,inv_pow,Function.comp_def,mul_zero] using h

lemma pair_tendsto [Finite I] {g : I × ℤ → ℝ}
    (h : ∀ i, Tendsto (fun z => g (i,z)) cofinite (𝓝 0)) :
    Tendsto g cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply eventually_cofinite.mpr
  refine (Set.finite_iUnion (fun i =>
      (eventually_cofinite.mp (Metric.tendsto_nhds.mp (h i) ε hε)).image (Prod.mk i))).subset ?_
  intro p hp
  exact Set.mem_iUnion.mpr ⟨p.1,p.2,hp,rfl⟩

lemma radial_ratio [Finite I] (a b : I → ℝ) (hr : 1 < ρ) (hs : ρ < τ) :
    Tendsto (fun p => radial a ρ p / radial b τ p) cofinite (𝓝 0) := by
  apply pair_tendsto
  intro i
  have ht : 0 < τ := by linarith
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (by linarith : 0 ≤ ρ) ht.le) ((div_lt_one ht).mpr hs)).comp abs_proper).const_mul
      (a i/b i)
  simpa only [radial,div_pow,div_mul_div_comm,Function.comp_def,mul_zero] using h

theorem Op.generic_radial [Fintype I] {π : K} {T : (I × ℤ → K) → I × ℤ → K}
    (h : Op (radial a ρ) (radial b τ) σ T)
    (ha : ∀ i, 0 < a i) (hr : 1 < ρ) (hb : ∀ i, 0 < b i) (hs : 1 < τ)
    (ht : ∀ i k j z, T (Pi.single (i,k) 1) (j,z) = T (Pi.single (i,0) 1) (j,z-k))
    (hπ : ‖π‖^2 = (3:ℝ)⁻¹) :
    ∃ (d : ℕ) (c : FF 3 d 1), 0 < d ∧
      ∀ (v : I × ℤ → K) (w : I → ℝ) (r : ℝ), (∀ i, 0 < w i) → ρ < r → Dom (radial w r) v →
      (∀ i (z : ℤ), (z:K)*v (i,z) + T v (i,z) + (π * lift 3 d 1 c)*v (i,z-1) = 0) →
      v = 0 := by
  have hk := h.action (radial_pos ha hr) (radial_pos hb hs) (radial_inc b hs) ht
  obtain ⟨d,c,hd,hc⟩ := hk.generic hπ
  refine ⟨d,c,hd,fun v w r hw ht' hv => ?_⟩
  have hp := radial_pos hw (hr.trans ht')
  exact hc v (hv.small hp (radial_pos ha hr) (radial_ratio a w hr ht'))
    (hv.row_zero hp (radial_inc w (hr.trans ht')))


end
end FullMoment.Affine.HVar
