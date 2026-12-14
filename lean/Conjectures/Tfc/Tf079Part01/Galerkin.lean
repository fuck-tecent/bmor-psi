import Conjectures.Tfc.Tf079Part01.Nodal
import Conjectures.Tfc.Tf079Part01.PlanarCore
import Conjectures.Tfc.Tf079Part01.AngularCore

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Osc

variable {N : ℕ} {R : ℝ}

def OneSide (R : ℝ) (v : Space N → ℝ) : Prop :=
  ∃ S : Set (Space N), (∀ᵐ x ∂coreMeasure N R, x ∈ S) ∧ NoPeak S (fun x => ‖x‖) v

theorem oneSide_closed {v : ℕ → radial (coreMeasure N R)} {f : radial (coreMeasure N R)}
    (hv : ∀ i, OneSide R (v i).val)
    (ht : Tendsto v atTop (𝓝 f)) : OneSide R f.val := by
  choose S hS hp using hv
  have hu : Tendsto (fun n => (v n).val) atTop (𝓝 f.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp ht
  obtain ⟨φ,-,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  let D := {x | (∀ i, x ∈ S i) ∧ Tendsto (fun n => (v (φ n)).val x) atTop (𝓝 (f.val x))}
  refine ⟨D,(ae_all_iff.mpr hS).and hφ,?_⟩
  intro x hx y hy z hz hxy hyz hfx hfy hfz
  obtain ⟨n,hnx,hny,hnz⟩ := ((hx.2.eventually (lt_mem_nhds hfx)).and
    ((hy.2.eventually (gt_mem_nhds hfy)).and (hz.2.eventually (lt_mem_nhds hfz)))).exists
  exact hp (φ n) x (hx.1 _) y (hy.1 _) z (hz.1 _) hxy hyz hnx hny hnz

theorem mass_continuous (N : ℕ) (R : ℝ) :
    Continuous (fun f : radial (coreMeasure N R) => ∫ x, f.val x ∂coreMeasure N R) := by
  let μ := coreMeasure N R
  let w := fun _ : Space N => (1:ℝ)
  have hw : MemLp w 2 μ := memLp_const 1
  have he (f : radial μ) : (∫ x, f.val x ∂μ) = inner ℝ (hw.toLp w) f.val := by
    change _ = moment (radial μ) w hw f
    rw [moment_apply]; simp only [w,one_mul]
  change Continuous (fun f : radial μ => ∫ x, f.val x ∂μ)
  simp_rw [he]
  exact continuous_const.inner continuous_subtype_val

def AlmostNull {N : ℕ} {R : ℝ}
    (L : radial (coreMeasure N R) →L[ℝ] radial (coreMeasure N R)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ f, ‖f‖ = 1 ∧ ‖L f‖ ≤ δ ∧
    (∫ x, f.val x ∂coreMeasure N R) ≤ δ ∧ OneSide R f.val

theorem limit_mode {L J K : radial (coreMeasure N R) →L[ℝ] radial (coreMeasure N R)}
    (hK : IsCompactOperator K) (hparam : ∀ f, J (L f) + K f = f)
    (hn : AlmostNull L) :
    ∃ y, ‖y‖ = 1 ∧ L y = 0 ∧ (∫ x, y.val x ∂coreMeasure N R) ≤ 0 ∧ OneSide R y.val := by
  choose v hv hv' hm hs using fun n : ℕ => hn (1 / ((n:ℝ)+1)) (by positivity)
  have hz : Tendsto (fun i => L (v i)) atTop (𝓝 0) :=
    squeeze_zero_norm hv' tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨S,hS,hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := K.toLinearMap) hK 1
  obtain ⟨y,-,φ,hφ,hlim⟩ := hS.tendsto_subseq (x := fun i => K (v i))
    (fun i => hsub ⟨v i,by simp [hv],rfl⟩)
  have ht : Tendsto (fun i => v (φ i)) atTop (𝓝 y) := by
    have hj := (J.continuous.continuousAt.tendsto.comp (hz.comp hφ.tendsto_atTop)).add hlim
    simpa only [Function.comp_def,map_zero,zero_add,hparam] using hj
  refine ⟨y,?_,tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp ht)
    (hz.comp hφ.tendsto_atTop),?_,oneSide_closed (fun i => hs (φ i)) ht⟩
  · exact tendsto_nhds_unique ht.norm (by simp only [hv]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto'
      ((mass_continuous N R).continuousAt.tendsto.comp ht)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) (fun i => hm (φ i))

end Spectral079.Osc
end
end

section
noncomputable section
open Set Metric Filter Topology TF079Planar
open scoped Matrix
namespace Spectral079.Gal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m : ℕ} {W L : H →L[ℝ] H} {K : Vals m →ₗ[ℝ] Vals m} {c δ : ℝ}

def quad (W : H →L[ℝ] H) (x : H) : ℝ := inner ℝ x (W x)

structure Projection (W : H →L[ℝ] H) (m : ℕ) where
  P : H →ₗ[ℝ] Vals m
  J : Vals m →ₗ[ℝ] H
  retract : ∀ v, P (J v) = v
  adj : ∀ x v, inner ℝ x (W (J v)) = P x ⬝ᵥ v

def Close (L : H →L[ℝ] H) (D : Projection W m) (K : Vals m →ₗ[ℝ] Vals m) (δ : ℝ) : Prop :=
  ∀ x y, |inner ℝ x (L y) - (inner ℝ x (W y) - K (D.P y) ⬝ᵥ D.P x)| ≤ δ * ‖x‖ * ‖y‖

def Positive (W : H →L[ℝ] H) (c : ℝ) : Prop :=
  W.toLinearMap.IsSymmetric ∧ 0 < c ∧ ∀ x, c * ‖x‖^2 ≤ quad W x

def Negative (L : H →L[ℝ] H) : Prop :=
  ∃ g, quad L g < 0 ∧ ∀ x, inner ℝ g (L x) = 0 → 0 ≤ quad L x

lemma bound_inner (x y : H) : |inner ℝ x (W y)| ≤ ‖W‖ * ‖x‖ * ‖y‖ := by
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_inner_le_norm _ _)
  exact (mul_le_mul_of_nonneg_left (W.le_opNorm y) (norm_nonneg _)).trans_eq (by ring)

lemma upper (W : H →L[ℝ] H) (x : H) : quad W x ≤ ‖W‖ * ‖x‖^2 :=
  ((le_abs_self _).trans (bound_inner x x)).trans_eq (by ring)

lemma symmetric (h : W.toLinearMap.IsSymmetric) (x y : H) :
    inner ℝ x (W y) = inner ℝ y (W x) := by
  rw [← h.apply_clm,real_inner_comm]

lemma of_index (hL : L.toLinearMap.IsSymmetric)
    (hn : ∃ g, inner ℝ g (L g) < 0)
    (hi : ∀ M : Submodule ℝ H, (∀ f ∈ M, f ≠ 0 → inner ℝ f (L f) < 0) →
      Module.rank ℝ M ≤ 1) : Negative L := by
  obtain ⟨g,hg⟩ := hn
  refine ⟨g,hg,?_⟩
  intro x hx
  by_contra! hn
  let F : (ℝ × ℝ) →ₗ[ℝ] H :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight g + (LinearMap.snd ℝ ℝ ℝ).smulRight x
  have hF (z : ℝ × ℝ) (hz : z ≠ 0) : inner ℝ (F z) (L (F z)) < 0 := by
    change inner ℝ (z.1 • g + z.2 • x) (L (z.1 • g + z.2 • x)) < 0
    rw [map_add,map_smul,map_smul,inner_add_left,inner_add_right,inner_add_right]
    simp only [real_inner_smul_left,real_inner_smul_right,symmetric hL x g,hx,mul_zero,zero_add,add_zero]
    rw [← mul_assoc,← mul_assoc,← sq,← sq]
    by_cases h : z.1 = 0
    · have h' : z.2 ≠ 0 := fun e => hz (Prod.ext h e)
      rw [h,zero_pow (by decide),zero_mul,zero_add]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h') hn
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h) hg)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn.le)
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    by_contra hn'
    have hh := hF z hn'
    rw [hz,inner_zero_left] at hh
    exact (lt_irrefl _) hh
  have hh := hi (LinearMap.range F) (by
    rintro _ ⟨z,rfl⟩ h
    exact hF z (by intro e; rw [e,map_zero] at h; exact h rfl))
  have hr : Module.finrank ℝ (LinearMap.range F) ≤ 1 :=
    Module.finrank_le_of_rank_le (by simpa using hh)
  rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_prod] at hr
  simp at hr

variable {D : Projection W m}

lemma proj_norm (D : Projection W m) (v) : quad W (D.J v) = v ⬝ᵥ v := by
  rw [quad,D.adj,D.retract]

lemma proj_ne (D : Projection W m) (v) (hv : v ≠ 0) : D.J v ≠ 0 := by
  intro h
  have he := D.retract v
  rw [h,map_zero] at he
  exact hv he.symm

lemma proj_bound (hp : Positive W c) (D : Projection W m) (x) :
    D.P x ⬝ᵥ D.P x ≤ quad W x := by
  have hh : 0 ≤ quad W (x-D.J (D.P x)) :=
    (mul_nonneg hp.2.1.le (sq_nonneg _)).trans (hp.2.2 _)
  unfold quad at hh ⊢
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,symmetric hp.1 (D.J _) x,
    D.adj,D.adj,D.retract] at hh
  linarith

lemma upper_model (hp : Positive W c) (hd : Close L D K δ) {t : ℝ} (ht : 0 ≤ t) (x) :
    dualForm K t (D.P x) (D.P x) ≤ quad L x + (t-1)*quad W x + δ*‖x‖^2 := by
  have h := (abs_le.mp (hd x x)).1
  rw [dual_apply]
  have he := mul_le_mul_of_nonneg_left (proj_bound hp D x) ht
  unfold quad at he ⊢
  linarith only [he,h]

lemma lower_model (hd : Close L D K δ) (t : ℝ) (v) :
    quad L (D.J v) + (t-1)*quad W (D.J v) - δ*‖D.J v‖^2 ≤ dualForm K t v v := by
  have h := (abs_le.mp (hd (D.J v) (D.J v))).2
  rw [D.retract,D.adj,D.retract] at h
  rw [dual_apply,proj_norm,quad]
  linarith only [h]

end Spectral079.Gal
end
end

section
noncomputable section
open Set Metric Filter Topology TF079Planar
open scoped Matrix
namespace Spectral079.Gal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m : ℕ} {W L : H →L[ℝ] H} {K : Vals m →ₗ[ℝ] Vals m} {c δ : ℝ}

variable {D : Projection W m}

theorem high_tangent {V : Type*} [AddCommGroup V] [Module ℝ V] {B : Form V}
    (hs : ∀ x y, B x y = B y x) (F : V →ₗ[ℝ] ℝ)
    (hf : ∀ v, F v = 0 → v ≠ 0 → 0 < B v v)
    {u : V} (hu : B u u < 0) (v : V) (hv : B u v = 0) (hne : v ≠ 0) :
    0 < B v v := by
  have hne' : u ≠ 0 := by intro h; rw [h,map_zero] at hu; exact (lt_irrefl (0:ℝ)) hu
  have hu' : F u ≠ 0 := fun h => hu.not_ge (hf u h hne').le
  let a := F v / F u
  let y := v - a • u
  have hy : F y = 0 := by
    unfold y
    rw [map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hu').symm
  have hyn : y ≠ 0 := by
    intro he
    have h : v = a • u := sub_eq_zero.mp he
    rw [h,map_smul,smul_eq_mul] at hv
    rw [(mul_eq_zero.mp hv).resolve_right hu.ne,zero_smul] at h
    exact hne h
  have hb := hf y hy hyn
  simp only [y,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    hs v u,hv] at hb
  linarith only [hb,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hu.le]

theorem choose_tol (hp : Positive W c) {g : H} (hg : quad L g < 0) {ε : ℝ} (he : 0 < ε) :
    ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ 0 < δ ∧ δ < s*c ∧
      δ + s*‖W‖ ≤ ε ∧ quad L g + s*quad W g + δ*‖g‖^2 < 0 := by
  have hh : Continuous fun s : ℝ => s*c/2 + s*‖W‖ := by fun_prop
  have hi : Continuous fun s : ℝ => quad L g + s*quad W g + s*c/2*‖g‖^2 := by fun_prop
  have h₁ : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have h₂ : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)
  have h₃ : ∀ᶠ s in 𝓝[>] (0:ℝ), s*c/2 + s*‖W‖ < ε :=
    hh.continuousWithinAt.eventually (gt_mem_nhds (by simpa using he))
  have h₄ : ∀ᶠ s in 𝓝[>] (0:ℝ), quad L g + s*quad W g + s*c/2*‖g‖^2 < 0 :=
    hi.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hg))
  obtain ⟨s,hs,hs',h₃',h₄'⟩ := (h₁.and (h₂.and (h₃.and h₄))).exists
  have hh' := mul_pos hs hp.2.1
  exact ⟨s,s*c/2,hs,hs',by linarith,by linarith,h₃'.le,h₄'⟩

theorem dual_symm (hk : ∀ x y, K x ⬝ᵥ y = K y ⬝ᵥ x) (t : ℝ) (x y : Vals m) :
    dualForm K t x y = dualForm K t y x := by
  rw [dual_apply,dual_apply,dotProduct_comm x y,hk x y]

theorem dual_cont (K : Vals m →ₗ[ℝ] Vals m) :
    Continuous (fun p : ℝ × Vals m × Vals m => dualForm K p.1 p.2.1 p.2.2) := by
  simp_rw [dual_apply]
  have hx : Continuous (fun p : ℝ × Vals m × Vals m => p.2.1) := continuous_snd.fst
  have hy : Continuous (fun p : ℝ × Vals m × Vals m => p.2.2) := continuous_snd.snd
  exact (continuous_fst.mul (hx.dotProduct hy)).sub
    ((K.continuous_of_finiteDimensional.comp hx).dotProduct hy)

theorem threshold {g k : H} {s : ℝ} (hp : Positive W c)
    (hL : L.toLinearMap.IsSymmetric) (hg : quad L g < 0)
    (htan : ∀ x, inner ℝ g (L x) = 0 → 0 ≤ quad L x)
    (hk : L k = 0) (hk' : k ≠ 0)
    (hs : 0 < s) (hs' : s < 1) (hδ : δ < s*c)
    (hneg : quad L g + s*quad W g + δ*‖g‖^2 < 0)
    (hm : ∀ x y, K x ⬝ᵥ y = K y ⬝ᵥ x) (hd : Close L D K δ) :
    ∃ t ∈ Icc (1-s) (1+s), IndexOne (dualForm K t) ∧
      ∃ v, Null (dualForm K t) v ∧ v ≠ 0 := by
  have hb : 1-s ≤ 1+s := by linarith
  have hu (t) (ht : t ∈ Icc (1-s) (1+s)) : dualForm K t (D.P g) (D.P g) < 0 := by
    have hw : 0 ≤ quad W g := (mul_nonneg hp.2.1.le (sq_nonneg _)).trans (hp.2.2 _)
    exact (upper_model hp hd (le_trans (sub_nonneg.mpr hs'.le) ht.1) g).trans_lt (by
      linarith only [hneg,mul_le_mul_of_nonneg_right ht.2 hw])
  refine finite_crossing _ (dual_cont K) (dual_symm hm) hb (D.P g) hu ?_ ?_
  · let B := dualForm K (1-s)
    let a := B (D.P g) (D.P k) / B (D.P g) (D.P g)
    let z := k-a • g
    have hbg : B (D.P g) (D.P g) < 0 := hu _ (left_mem_Icc.mpr hb)
    have hz : z ≠ 0 := by
      intro he
      have h : k = a • g := sub_eq_zero.mp he
      have hL' : L g ≠ 0 := by
        intro hz
        rw [quad,hz,inner_zero_right] at hg
        exact (lt_irrefl _) hg
      rw [h,map_smul] at hk
      have h0 : a = 0 := (smul_eq_zero.mp hk).resolve_right hL'
      rw [h0,zero_smul] at h
      exact hk' h
    have hq : quad L z ≤ 0 := by
      unfold quad z
      rw [map_sub,map_smul,hk,zero_sub,inner_sub_left,inner_neg_right,inner_neg_right,
        real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,symmetric hL k g,hk,
        inner_zero_right]
      unfold quad at hg
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hg.le]
    refine ⟨D.P z,?_,?_⟩
    · change B (D.P g) (D.P z) = 0
      rw [show z = k-a • g from rfl,map_sub,map_smul,map_sub,map_smul,smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hbg.ne).symm
    · apply lt_of_le_of_lt (upper_model hp hd (sub_nonneg.mpr hs'.le) z)
      linarith only [hq,mul_le_mul_of_nonneg_left (hp.2.2 z) hs.le,
        mul_lt_mul_of_pos_right hδ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))]
  · let T := ((innerₗ H g).comp L.toLinearMap).comp D.J
    refine high_tangent (dual_symm hm _) T ?_ (hu _ (right_mem_Icc.mpr hb))
    intro v hv hv'
    apply lt_of_lt_of_le _ (lower_model hd (1+s) v)
    linarith only [htan _ hv,mul_le_mul_of_nonneg_left (hp.2.2 (D.J v)) hs.le,
      mul_lt_mul_of_pos_right hδ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (proj_ne D v hv')))]

end Spectral079.Gal
end
end

section
noncomputable section
open MeasureTheory Set Metric Filter Topology TF079Planar
open scoped Matrix
namespace Spectral079.Gal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m : ℕ} {W L : H →L[ℝ] H} {K : Vals m →ₗ[ℝ] Vals m} {c δ : ℝ}

variable {D : Projection W m}

lemma mode_estimate {v : Vals m} {t s : ℝ} (h : K v = t • v)
    (ht : t ∈ Icc (1-s) (1+s)) (hd : Close L D K δ) (hδ : 0 < δ) :
    ‖L (D.J v)‖ ≤ (δ+s*‖W‖)*‖D.J v‖ := by
  have hs : |1-t| ≤ s := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hx (x) : |inner ℝ x (L (D.J v))| ≤ (δ+s*‖W‖)*‖x‖*‖D.J v‖ := by
    have h' := hd x (D.J v)
    rw [D.retract,h,smul_dotProduct,smul_eq_mul,dotProduct_comm v,← D.adj,
      ← one_sub_mul] at h'
    have hw := mul_le_mul hs (bound_inner (W:=W) x (D.J v)) (abs_nonneg _) ((abs_nonneg _).trans hs)
    rw [← abs_mul] at hw
    have hh := (abs_sub_abs_le_abs_sub _ _).trans h'
    linarith only [hw,hh]
  have h' := hx (L (D.J v))
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h'
  by_cases hz : ‖L (D.J v)‖ = 0
  · rw [hz]
    have : 0 ≤ s := (abs_nonneg _).trans hs
    positivity
  · apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    linarith only [h']

def FreeModel {N : ℕ} {R : ℝ} (L W : radial (coreMeasure N R) →L[ℝ] radial (coreMeasure N R)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (m n : ℕ) (D : Projection W m) (q a : Vals n) (b : Vals m),
    (∀ j, 0 < q j) ∧ (∀ j, q j < 1) ∧ (∀ j, j ≠ 0 → q j < q 0) ∧
    (∀ j, 0 ≤ a j) ∧ 0 < a 0 ∧ (∀ i, 0 ≤ b i) ∧
    Close L D (mix (fun j => free (q j)) a b) δ ∧
    ∀ v, RowNoThree v → (∑ i : Sites m, (q 0)⁻¹ ^ i.val * b i * v i) ≤ 0 →
      (∫ x, (D.J v).val x ∂coreMeasure N R) ≤ 0 ∧ Osc.OneSide R (D.J v).val

lemma positive_scale {N : ℕ} {R : ℝ} {v : radial (coreMeasure N R)}
    (hm : (∫ x, v.val x ∂coreMeasure N R) ≤ 0) (hp : Osc.OneSide R v.val)
    {b : ℝ} (hb : 0 < b) :
    (∫ x, (b • v).val x ∂coreMeasure N R) ≤ 0 ∧ Osc.OneSide R (b • v).val := by
  let μ := coreMeasure N R
  have he : ∀ᵐ x ∂μ, (b • v).val x = b*v.val x := Lp.coeFn_smul _ _
  constructor
  · rw [integral_congr_ae he,integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hb.le hm
  · obtain ⟨S,hS,hp⟩ := hp
    let T := {x | x ∈ S ∧ (b • v).val x = b*v.val x}
    refine ⟨T,hS.and he,?_⟩
    intro x hx y hy z hz hxy hyz hf hg hh
    rw [hx.2] at hf
    rw [hy.2] at hg
    rw [hz.2] at hh
    exact hp x hx.1 y hy.1 z hz.1 hxy hyz ((mul_pos_iff_of_pos_left hb).mp hf)
      (lt_of_mul_lt_mul_left (by rwa [mul_zero]) hb.le) ((mul_pos_iff_of_pos_left hb).mp hh)

theorem almost_of_free {N : ℕ} {R : ℝ} {L W : radial (coreMeasure N R) →L[ℝ] radial (coreMeasure N R)}
    (hfree : FreeSelect) (hp : Positive W c) (hL : L.toLinearMap.IsSymmetric)
    (hn : Negative L) (hk : ∃ k, L k = 0 ∧ k ≠ 0) (hM : FreeModel L W) :
    Osc.AlmostNull L := by
  intro ε he
  obtain ⟨g,hg,htan⟩ := hn
  obtain ⟨k,hk,hk'⟩ := hk
  obtain ⟨s,δ,hs,hs',hδ,hδ',ht,hneg⟩ := choose_tol hp hg he
  obtain ⟨m,n,D,q,a,b,hq,hq',hq'',ha,ha',hb,hd,hlift⟩ := hM δ hδ
  obtain ⟨t,ht',hi,hh⟩ := threshold hp hL hg htan hk hk' hs hs' hδ' hneg
    (free_mix_symm q a b) hd
  obtain ⟨v,hv,hv',hv₁,hv₂⟩ := hfree q a b t hq hq' hq'' ha ha' hb
    ((sub_pos.mpr hs').trans_le ht'.1) hi hh
  have hz := norm_pos_iff.mpr (proj_ne D v hv')
  obtain ⟨hm,hp'⟩ := hlift v hv₁ hv₂
  obtain ⟨hm',hp''⟩ := positive_scale hm hp' (inv_pos.mpr hz)
  refine ⟨‖D.J v‖⁻¹ • D.J v,?_,?_,hm'.trans he.le,hp''⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),inv_mul_cancel₀ hz.ne']
  · rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),inv_mul_eq_div]
    exact (div_le_iff₀ hz).mpr ((mode_estimate hv ht' hd hδ).trans
      (mul_le_mul_of_nonneg_right ht hz.le))

end Spectral079.Gal
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TF079Planar
open scoped Matrix
namespace Spectral079.Gal
open TfcTf000 BoundaryScalar
variable {N : ℕ} {R α : ℝ}

abbrev H (N : ℕ) (R : ℝ) := radial (coreMeasure N R)

def Mult (w : C(ℝ,ℝ)) (W : H N R →L[ℝ] H N R) : Prop :=
  ∀ f, ∀ᵐ x ∂coreMeasure N R, (W f).val x = w ‖x‖ * f.val x

def Act (w : C(ℝ,ℝ)) (α : ℝ) (L : H N R →L[ℝ] H N R) : Prop :=
  ∀ f, ∀ᵐ x ∂coreMeasure N R, (L f).val x = w ‖x‖ * f.val x - Osc.field α R f.val x

def GridInput : Prop :=
  ∀ (N : ℕ) (α R : ℝ), 1 ≤ N → 0 < α → α < min 2 (N:ℝ) → 0 < R →
  ∀ w : C(ℝ,ℝ), (∀ r : ℝ, 0 < w r) →
  ∀ W L : H N R →L[ℝ] H N R, Mult w W → Act w α L → FreeModel L W

theorem multiplier (N : ℕ) (hR : 0 < R) (w : C(ℝ,ℝ)) (hw : ∀ r : ℝ, 0 < w r) :
    ∃ (W : H N R →L[ℝ] H N R) (c : ℝ), Positive W c ∧ Mult w W := by
  let μ := coreMeasure N R
  obtain ⟨r,hr,hr'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hR.le)
    w.continuous.continuousOn
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (w.continuous.continuousOn (s:=Icc 0 R))
  have hx : ∀ᵐ x ∂μ, ‖x‖ ∈ Icc 0 R := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact ⟨norm_nonneg _,(mem_ball_zero_iff.mp hx).le⟩
  obtain ⟨W,hW,hact⟩ := mul_radial (μ:=μ)
    (w.continuous.comp continuous_norm).aestronglyMeasurable
    (hx.mono fun x h => hC _ h) ⟨w,Eventually.of_forall fun x => rfl⟩
  refine ⟨W,w r,⟨hW,hw _,?_⟩,hact⟩
  intro x
  rw [← real_inner_self_eq_norm_sq,quad]
  change w r * inner ℝ x.val x.val ≤ inner ℝ x.val (W x).val
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,← integral_const_mul]
  apply integral_mono_ae
  · exact ((Lp.memLp x.val).integrable_mul (Lp.memLp x.val)).const_mul _
  · exact (Lp.memLp (W x).val).integrable_mul (Lp.memLp x.val)
  filter_upwards [hx,hact x] with y hy h
  simp only [Real.inner_apply,h]
  dsimp
  nlinarith only [mul_le_mul_of_nonneg_right (show w r ≤ w ‖y‖ from hr' hy)
    (sq_nonneg (x.val y))]

theorem crossing_of_grid (free : FreeSelect) (grid : GridInput) : OnlyCrossing := by
  intro a ha hα hp hq u hu R hR hs hj
  obtain ⟨L,hL,hact,hneg,hidx,hm⟩ := Chart.morse_ground hp hq hu hR hs hj
  obtain ⟨w,hw,hw'⟩ := Osc.continuous_diagonal hp hu hj
  let μ := coreMeasure a.N R
  have hact' : Act w a.alpha L := by
    intro f
    filter_upwards [hw',hact f] with x hx hy
    rw [hx]
    exact hy
  have hJ := Endpoint.jumpValue_pos hp ha.q_gt_p
  obtain ⟨M,J,T,-,hT,hparam,hactM⟩ := raw_operator hp ha.q_gt_p hJ
    (Endpoint.jumpValue_power hp ha.q_gt_p) hj hu.1.isSolution.1.1 hu.2
    (actual_riesz ha.1 ha.alpha_pos ha.alpha_lt_N R)
  have heq : M = L := by
    ext f
    filter_upwards [hactM f,hact f] with x hx hy using hx.trans hy.symm
  subst M
  obtain ⟨W,c,hpos,hW⟩ := multiplier a.N hR w hw
  have hg := grid a.N a.alpha R ha.1 ha.alpha_pos (lt_min hα ha.alpha_lt_N) hR w hw W L hW hact'
  have hk (f : radial μ) (h : L f = 0) : f = 0 := by
    by_contra hne
    have hn := almost_of_free free hpos hL (of_index hL hneg hidx) ⟨f,h,hne⟩ hg
    obtain ⟨g,hg',hg0,hgm,D,hD,hp'⟩ := Osc.limit_mode hT hparam hn
    obtain ⟨S,γ,l,r,hγ,hl,hS,hA,ho,hn'⟩ := Osc.ground_weights hp hu hj
    obtain ⟨ha',hb'⟩ := hm g hg0
    obtain ⟨_,hWeight,_⟩ := core_bounds ha.p_pos hJ hj hu.1.isSolution.1.1 hu.2
    have hmem := Lp.memLp g.val
    have hSD : ∀ᵐ x ∂μ, x ∈ S ∩ D := hS.and hD
    have hzero : g.val =ᵐ[μ] 0 := by
      refine Osc.two_weights hγ hl hSD (fun x hx => hA _ hx.1) hn'
        ((hWeight _).integrable_mul hmem) ((hWeight _).integrable_mul hmem)
        (hmem.integrable (by norm_num)) ha' hb' hgm ?_
      intro x hx y hy z hz hxy hyz
      exact hp' x hx.2 y hy.2 z hz.2 ((ho x hx.1 y hy.1).mp hxy) ((ho y hy.1 z hz.1).mp hyz)
    have hz : g = 0 := Subtype.ext (Lp.ext (hzero.trans (Lp.coeFn_zero _ _ _).symm))
    rw [hz,norm_zero] at hg'
    exact zero_ne_one hg'
  unfold CrossInput
  intro _ _ f he
  have hL0 : L f = 0 := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hact f,he,Lp.coeFn_zero ℝ 2 μ] with x hx he' h0
    rw [hx,he',sub_self,Submodule.coe_zero,h0,Pi.zero_apply]
  have hf0 : f.val =ᵐ[μ] 0 := by rw [hk f hL0,Submodule.coe_zero]; exact Lp.coeFn_zero _ _ _
  refine ⟨0,?_,Or.inl ?_⟩
  · filter_upwards [hf0] with x hx using fun _ => hx
  · filter_upwards [hf0] with x hx
    rw [hx,Pi.zero_apply,mul_zero]

end Spectral079.Gal
end
end

section
namespace Spectral079

theorem grid_reduction (f : TF079Planar.FreeSelect) (g : Gal.GridInput) : (by
    classical
    exact open MeasureTheory in
    ∀ (N : ℕ) (α p q : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) →
    2 < p → 2*(N : ℝ)*p/((N : ℝ)+α) < q → q ≤ 2*p-2 →
    let X := EuclideanSpace ℝ (Fin N);
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
    let potential : (X → ℝ) → X → ℝ := fun u x =>
      ∫ y : X, K (x-y) * |u y|^p;
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
    let C : (X → ℝ) → ℝ := fun u =>
      (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
    let admissible : (X → ℝ) → Prop := fun u =>
      MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
        ¬ (u =ᵐ[volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    let rad := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, ∀ᵐ x ∂volume, f x = g ‖x-a‖;
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x-a‖;
    (∃ F : Finset (X → ℝ), (∀ u ∈ F, ground u ∧ dec 0 u) ∧
      ∀ u : X → ℝ, ground u → dec 0 u → ∃ v ∈ F, u =ᵐ[volume] v) ∧
    (∀ u : X → ℝ, ground u → dec 0 u →
      ∃ R : ℝ, 0 < R ∧ (∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R) ∧
      let μ := (volume : Measure X).restrict (Metric.ball 0 R);
      let Y := Lp ℝ 2 μ;
      let m := 2/p; let n := q/p; let ρ := fun x => (u x)^p;
      let ell := fun x => (m-1)*(ρ x)^(m-2)+(n-1)*(ρ x)^(n-2);
      ∃ H : Submodule ℝ Y, (∀ f : Y, f ∈ H ↔ ∃ g : ℝ → ℝ, ∀ᵐ x ∂μ, f x = g ‖x‖) ∧
       ∃ L : H ≃L[ℝ] H,
         (∀ f : H, ∀ᵐ x ∂μ, ((L f).val : Y) x = ell x * (f.val : Y) x -
           ∫ y, K (x-y)*(f.val : Y) y ∂μ) ∧
         (∃ f : H, inner ℝ f (L f) < 0) ∧
         (∀ M : Submodule ℝ H, (∀ f ∈ M, f ≠ 0 → inner ℝ f (L f) < 0) →
           Module.rank ℝ M ≤ 1))) :=
  crossing_reduction (Gal.crossing_of_grid f g)

end Spectral079
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TF079Planar
open scoped Matrix
namespace Spectral079.Gal
open TfcTf000 BoundaryScalar
variable {N : ℕ} {R α : ℝ}


variable {m n : ℕ}

structure Shells (N : ℕ) (R : ℝ) (m : ℕ) where
  cut : Sites m → Set ℝ
  meas : ∀ i, MeasurableSet (cut i)
  thick : ∀ i, 0 < coreMeasure N R {x | ‖x‖ ∈ cut i}
  ordered : ∀ i j, i < j → ∀ r ∈ cut i, ∀ s ∈ cut j, r < s

namespace Shells

variable (S : Shells N R m)

def cell (i : Sites m) : Set (Space N) := {x | ‖x‖ ∈ S.cut i}

lemma measurable (i) : MeasurableSet (S.cell i) := (S.meas i).preimage measurable_norm

lemma unique {x : Space N} {i j : Sites m} (hi : x ∈ S.cell i) (hj : x ∈ S.cell j) : i = j :=
  le_antisymm (le_of_not_gt fun h => (lt_irrefl _) (S.ordered _ _ h _ hj _ hi))
    (le_of_not_gt fun h => (lt_irrefl _) (S.ordered _ _ h _ hi _ hj))

def slice (i) (f : H N R) := ∫ x in S.cell i, f.val x ∂coreMeasure N R

def atoms (i : Sites m) (x : Space N) := (S.cell i).indicator (fun _ => (1:ℝ)) x

lemma atom_mem (i) : MemLp (S.atoms i) 2 (coreMeasure N R) := (memLp_const _).indicator (S.measurable i).nullMeasurableSet

def shellsLinear (i : Sites m) : H N R →ₗ[ℝ] ℝ :=
  moment (radial _) _ (S.atom_mem i)

lemma atom_integral (i) (f : H N R) :
    (∫ x, S.atoms i x * f.val x ∂coreMeasure N R) = S.slice i f := by
  rw [slice,← integral_indicator (S.measurable i)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ S.cell i
  · rw [atoms,indicator_of_mem h,indicator_of_mem h,one_mul]
  · rw [atoms,indicator_of_notMem h,indicator_of_notMem h,zero_mul]

lemma shellsLinear_apply (i) (f : H N R) : S.shellsLinear i f = S.slice i f := by
  rw [shellsLinear,moment_apply,S.atom_integral]

def row (w : C(ℝ,ℝ)) (i : Sites m) (x : Space N) : ℝ :=
  (S.cell i).indicator (fun y => (w ‖y‖)⁻¹) x

lemma row_mem {w : C(ℝ,ℝ)} (hw : ∀ r, 0 < w r) (i) :
    MemLp (S.row w i) 2 (coreMeasure N R) := by
  have hc := w.continuous.inv₀ (fun r => (hw r).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s:=Icc 0 R))
  have h : MemLp (fun y : Space N => (w ‖y‖)⁻¹) 2 (coreMeasure N R) := by
    apply MemLp.of_bound (hc.comp continuous_norm).aestronglyMeasurable C
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hC _ ⟨norm_nonneg _,(mem_ball_zero_iff.mp hy).le⟩
  exact h.indicator (S.measurable i).nullMeasurableSet

def weight (w : C(ℝ,ℝ)) (i : Sites m) : ℝ :=
  Real.sqrt (∫ x, S.row w i x ∂coreMeasure N R)

lemma weight_pos {w : C(ℝ,ℝ)} (hw : ∀ r, 0 < w r) (i) : 0 < S.weight w i := by
  apply Real.sqrt_pos_of_pos
  apply (integral_pos_iff_support_of_nonneg_ae _ ((S.row_mem hw i).integrable (by norm_num))).mpr
  · apply lt_of_lt_of_le (S.thick i)
    apply measure_mono
    intro x hx
    change S.row w i x ≠ 0
    rw [row,indicator_of_mem (show x ∈ S.cell i from hx)]
    exact (inv_pos.mpr (hw _)).ne'
  · filter_upwards with x
    exact Set.indicator_nonneg (fun _ _ => (inv_pos.mpr (hw _)).le) _

lemma row_integral {w : C(ℝ,ℝ)} (hw : ∀ r, 0 < w r) (i) :
    (∫ x, S.row w i x ∂coreMeasure N R) = (S.weight w i)^2 := by
  exact (Real.sq_sqrt (Real.sqrt_pos.mp (S.weight_pos hw i)).le).symm

variable {w : C(ℝ,ℝ)}

def vector (hw : ∀ r, 0 < w r) (i : Sites m) : H N R := by
  refine ⟨(S.row_mem hw i).toLp _,?_⟩
  refine ⟨(S.cut i).indicator (fun r => (w r)⁻¹),?_⟩
  filter_upwards [(S.row_mem hw i).coeFn_toLp] with x hx
  rw [hx,row]
  by_cases h : ‖x‖ ∈ S.cut i
  · rw [indicator_of_mem (show x ∈ S.cell i from h),indicator_of_mem h]
  · rw [indicator_of_notMem (show x ∉ S.cell i from h),indicator_of_notMem h]

lemma vector_val (hw : ∀ r, 0 < w r) (i) :
    (S.vector hw i).val =ᵐ[coreMeasure N R] S.row w i := (S.row_mem hw i).coeFn_toLp

lemma vector_slice (hw : ∀ r, 0 < w r) (i j) :
    S.shellsLinear i (S.vector hw j) = if i=j then (S.weight w i)^2 else 0 := by
  rw [shellsLinear_apply,← atom_integral]
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl,← row_integral S hw i]
    apply integral_congr_ae
    filter_upwards [S.vector_val hw i] with x hx
    rw [hx,atoms,row]
    by_cases h : x ∈ S.cell i
    · rw [indicator_of_mem h,one_mul]
    · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]
  · rw [ite_eq_right h]
    apply integral_eq_zero_of_ae
    filter_upwards [S.vector_val hw j] with x hx
    rw [hx,row,atoms,Pi.zero_apply]
    by_cases hx' : x ∈ S.cell i
    · rw [indicator_of_notMem (show x ∉ S.cell j from fun hh => h (S.unique hx' hh)),mul_zero]
    · rw [indicator_of_notMem hx',zero_mul]

theorem vector_adj {W : H N R →L[ℝ] H N R} (hw : ∀ r, 0 < w r) (hW : Mult w W)
    (x) (i) : inner ℝ x (W (S.vector hw i)) = S.shellsLinear i x := by
  rw [shellsLinear_apply,← atom_integral]
  change inner ℝ x.val (W (S.vector hw i)).val = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hW (S.vector hw i),S.vector_val hw i] with y hy hy'
  rw [Real.inner_apply,hy,hy',atoms,row]
  by_cases h : y ∈ S.cell i
  · rw [indicator_of_mem h,indicator_of_mem h,mul_inv_cancel₀ (hw _).ne',mul_comm]
  · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero,mul_comm]

end Shells
end Spectral079.Gal
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TF079Planar
open scoped Matrix
namespace Spectral079.Gal
open TfcTf000 BoundaryScalar
variable {N : ℕ} {R α : ℝ}


variable {m n : ℕ}
namespace Shells
variable (S : Shells N R m) {w : C(ℝ,ℝ)} {W : H N R →L[ℝ] H N R}

def project (w : C(ℝ,ℝ)) : H N R →ₗ[ℝ] Vals m :=
  LinearMap.pi fun i => (S.weight w i)⁻¹ • S.shellsLinear i

lemma project_apply (w : C(ℝ,ℝ)) (x) (i) :
    S.project w x i = (S.weight w i)⁻¹ * S.slice i x := by
  change (S.weight w i)⁻¹ * S.shellsLinear i x = _
  rw [S.shellsLinear_apply]

def inject (hw : ∀ r, 0 < w r) : Vals m →ₗ[ℝ] H N R :=
  ∑ i, ((S.weight w i)⁻¹ • (LinearMap.proj i : Vals m →ₗ[ℝ] ℝ)).smulRight (S.vector hw i)

lemma inject_apply (hw : ∀ r, 0 < w r) (v) :
    S.inject hw v = ∑ i, ((S.weight w i)⁻¹ * v i) • S.vector hw i := by
  rw [inject,LinearMap.sum_apply]
  rfl

def projection (hw : ∀ r, 0 < w r) (hW : Mult w W) : Projection W m where
  P := S.project w
  J := S.inject hw
  retract := by
    intro v
    ext i
    change (S.weight w i)⁻¹ * S.shellsLinear i (S.inject hw v) = v i
    rw [S.inject_apply,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [map_smul,smul_eq_mul,S.vector_slice,ite_eq_left rfl]
      have hh := S.weight_pos hw i
      field_simp
    · intro j _ hj
      rw [map_smul,smul_eq_mul,S.vector_slice,ite_eq_right hj.symm,mul_zero]
  adj := by
    intro x v
    rw [S.inject_apply,map_sum,inner_sum,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    refine (real_inner_smul_right x (W (S.vector hw i)) ((S.weight w i)⁻¹ * v i)).trans ?_
    rw [S.vector_adj hw hW]
    change _ = ((S.weight w i)⁻¹ * S.shellsLinear i x)*v i
    ring

theorem aeSum (f : Sites m → H N R) (s : Finset (Sites m)) :
    ∀ᵐ x ∂coreMeasure N R, (∑ i ∈ s, f i).val x = ∑ i ∈ s, (f i).val x := by
  induction s using Finset.induction with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (coreMeasure N R)] with x hx
    rw [Finset.sum_empty,Finset.sum_empty,Submodule.coe_zero,hx,Pi.zero_apply]
  | @insert a s ha ih =>
    filter_upwards [ih,Lp.coeFn_add (f a).val (∑ i ∈ s, f i).val] with x hx hy
    rw [Finset.sum_insert ha,Finset.sum_insert ha,Submodule.coe_add,hy,Pi.add_apply,hx]

theorem inject_val (hw : ∀ r, 0 < w r) (v) :
    ∀ᵐ x ∂coreMeasure N R, (S.inject hw v).val x =
      ∑ i, ((S.weight w i)⁻¹ * v i) * S.row w i x := by
  rw [S.inject_apply]
  have ha (i : Sites m) : ∀ᵐ x ∂coreMeasure N R,
      (((S.weight w i)⁻¹ * v i) • S.vector hw i).val x =
      ((S.weight w i)⁻¹ * v i) * S.row w i x := by
    filter_upwards [S.vector_val hw i,
      Lp.coeFn_smul ((S.weight w i)⁻¹ * v i) (S.vector hw i).val] with x hx hy
    rw [Submodule.coe_smul,hy,Pi.smul_apply,hx,smul_eq_mul]
  filter_upwards [aeSum (fun i => ((S.weight w i)⁻¹ * v i) • S.vector hw i) Finset.univ,
    ae_all_iff.mpr ha] with x hx hy
  rw [hx]
  exact Finset.sum_congr rfl fun i _ => hy i

lemma inject_mass (hw : ∀ r, 0 < w r) (v) :
    (∫ x, (S.inject hw v).val x ∂coreMeasure N R) =
      ∑ i, S.weight w i * v i := by
  rw [integral_congr_ae (S.inject_val hw v)]
  rw [integral_finsetSum _ (f := fun i x => ((S.weight w i)⁻¹ * v i) * S.row w i x)
    (fun i _ => ((S.row_mem hw i).integrable (by norm_num)).const_mul _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,S.row_integral hw]
  have hh := S.weight_pos hw i
  field_simp

theorem inject_order (hw : ∀ r, 0 < w r) {v : Vals m}
    (hv : RowNoThree v) : Osc.OneSide R (S.inject hw v).val := by
  let G := (S.inject hw v).val
  let D := {x | G x = ∑ i, ((S.weight w i)⁻¹ * v i) * S.row w i x}
  have hp (x : Space N) (hx : x ∈ D) (hne : G x ≠ 0) :
      ∃ i, x ∈ S.cell i ∧ (0 < G x → 0 < v i) ∧ (G x < 0 → v i < 0) := by
    have he : ∃ i, x ∈ S.cell i := by
      by_contra! h
      apply hne
      refine Eq.trans hx (Finset.sum_eq_zero ?_)
      intro i _
      rw [row,indicator_of_notMem (h i),mul_zero]
    obtain ⟨i,hi⟩ := he
    have hval : G x = ((S.weight w i)⁻¹ * (w ‖x‖)⁻¹) * v i := by
      refine Eq.trans hx ?_
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [row,indicator_of_mem hi]
        ring
      · intro j _ hj
        rw [row,indicator_of_notMem (show x ∉ S.cell j from fun h => hj (S.unique h hi)),mul_zero]
    have hw' := mul_pos (inv_pos.mpr (S.weight_pos hw i)) (inv_pos.mpr (hw ‖x‖))
    refine ⟨i,hi,?_,?_⟩
    · rw [hval]
      exact (mul_pos_iff_of_pos_left hw').mp
    · rw [hval]
      intro h
      exact lt_of_mul_lt_mul_left (by rwa [mul_zero]) hw'.le
  have hle {x y : Space N} {i j} (hi : x ∈ S.cell i) (hj : y ∈ S.cell j)
      (h : ‖x‖ < ‖y‖) : i ≤ j := le_of_not_gt fun h' => h.not_ge (S.ordered _ _ h' _ hj _ hi).le
  refine ⟨D,S.inject_val hw v,?_⟩
  intro x hx y hy z hz hxy hyz hfx hfy hfz
  obtain ⟨i,hi,hi',_⟩ := hp _ hx hfx.ne'
  obtain ⟨j,hj,_,hj'⟩ := hp _ hy hfy.ne
  obtain ⟨k,hk,hk',_⟩ := hp _ hz hfz.ne'
  have ha := hi' hfx
  have hb := hj' hfy
  have hc := hk' hfz
  have hij : i < j := lt_of_le_of_ne (hle hi hj hxy) (by intro h; rw [h] at ha; exact hb.not_ge ha.le)
  have hjk : j < k := lt_of_le_of_ne (hle hj hk hyz) (by intro h; rw [h] at hb; exact hb.not_ge hc.le)
  exact hv i j k hij hjk ha hb hc

end Shells
end Spectral079.Gal
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TF079Planar
open scoped Matrix
namespace Spectral079.Gal
open TfcTf000 BoundaryScalar
variable {N : ℕ} {R α : ℝ}


variable {m n : ℕ}

def pairing (α : ℝ) (x y : H N R) :=
  ∫ z, Osc.field α R y.val z * x.val z ∂coreMeasure N R

def entry (q a : Vals n) (i k : Sites m) :=
  (q 0)^i.val * (q 0)^k.val * ∑ j, a j * (q j)^(Nat.dist i.val k.val)

def shellPair (S : Shells N R m) (q a : Vals n) (x y : H N R) : ℝ :=
  ∑ i, ∑ k, entry q a i k * S.slice k y * S.slice i x

def ShellInput : Prop :=
  ∀ (N : ℕ) (α R : ℝ), 1 ≤ N → 0 < α → α < min 2 (N:ℝ) → 0 < R →
  ∀ δ : ℝ, 0 < δ → ∃ (m n : ℕ) (S : Shells N R m) (q a : Vals n),
    (∀ j, 0 < q j) ∧ (∀ j, q j < 1) ∧ (∀ j, j ≠ 0 → q j < q 0) ∧
    (∀ j, 0 ≤ a j) ∧ 0 < a 0 ∧
    ∀ x y, |pairing α x y - shellPair S q a x y| ≤ δ*‖x‖*‖y‖

lemma pair_apply {w : C(ℝ,ℝ)} {W L : H N R →L[ℝ] H N R}
    (hw : Mult w W) (ha : Act w α L) (x y : H N R) :
    inner ℝ x (W y) - inner ℝ x (L y) = pairing α x y := by
  rw [← inner_sub_right]
  change inner ℝ x.val (W y-L y).val = _
  rw [MeasureTheory.L2.inner_def,pairing]
  apply integral_congr_ae
  filter_upwards [hw y,ha y,Lp.coeFn_sub (W y).val (L y).val] with z hz hz' hz''
  rw [Real.inner_apply,Submodule.coe_sub,hz'',Pi.sub_apply,hz,hz']
  ring

namespace Shells
variable (S : Shells N R m) {w : C(ℝ,ℝ)}

def coeff (q : Vals n) (w : C(ℝ,ℝ)) (i : Sites m) := (q 0)^i.val * S.weight w i

lemma cancel (q : Vals n) (hw : ∀ r, 0 < w r) (x : H N R) (i) :
    S.coeff q w i * (S.project w x) i = (q 0)^i.val * S.slice i x := by
  rw [coeff,project_apply,mul_assoc,mul_inv_cancel_left₀ (S.weight_pos hw i).ne']

lemma pair_eq (q a : Vals n) (hw : ∀ r, 0 < w r) (x y : H N R) :
    mix (fun j => free (q j)) a (S.coeff q w) (S.project w y) ⬝ᵥ S.project w x =
      shellPair S q a x y := by
  rw [dotProduct,shellPair]
  apply Finset.sum_congr rfl
  intro i _
  rw [mix_apply,mul_comm _ (observe _ _ _ _ _),mul_assoc,S.cancel q hw,observe_apply]
  have he (j) : (free (m:=m) (q j) *ᵥ Matrix.diagonal (S.coeff q w) *ᵥ S.project w y) i =
      ∑ k : Sites m, (q j)^(Nat.dist i.val k.val)*((q 0)^k.val*S.slice k y) := by
    rw [Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mulVec_diagonal,S.cancel q hw]
    rfl
  simp only [he,entry,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma mass_eq {q : Vals n} (hq : 0 < q 0) (hw : ∀ r, 0 < w r) (v : Vals m) :
    (∫ x, (S.inject hw v).val x ∂coreMeasure N R) =
      ∑ i, (q 0)⁻¹ ^ i.val * S.coeff q w i * v i := by
  rw [inject_mass]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hq.ne')]

end Shells

theorem grid_of_shell (input : ShellInput) : GridInput := by
  intro N α R hN hα hαN hR w hw W L hW hL δ hδ
  obtain ⟨m,n,S,q,a,hq,hq',hq'',ha,ha',hd⟩ := input N α R hN hα hαN hR δ hδ
  refine ⟨m,n,S.projection hw hW,q,a,S.coeff q w,hq,hq',hq'',ha,ha',
    fun i => (mul_pos (pow_pos (hq 0) _) (S.weight_pos hw i)).le,?_,?_⟩
  · intro x y
    change |inner ℝ x (L y) - (inner ℝ x (W y) -
      mix (fun j => free (q j)) a (S.coeff q w) (S.project w y) ⬝ᵥ S.project w x)| ≤ _
    rw [S.pair_eq q a hw x y]
    have h := hd x y
    rw [← pair_apply hW hL] at h
    rw [show inner ℝ x (L y) - (inner ℝ x (W y) - shellPair S q a x y) =
      -(inner ℝ x (W y)-inner ℝ x (L y)-shellPair S q a x y) by ring,abs_neg]
    exact h
  · intro v hv hm
    exact ⟨(S.mass_eq (hq 0) hw v).trans_le hm,S.inject_order hw hv⟩

end Spectral079.Gal
end
end

section
namespace Spectral079

theorem shell_reduction (h : Gal.ShellInput) : (by
    classical
    exact open MeasureTheory in
    ∀ (N : ℕ) (α p q : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) →
    2 < p → 2*(N : ℝ)*p/((N : ℝ)+α) < q → q ≤ 2*p-2 →
    let X := EuclideanSpace ℝ (Fin N);
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
    let potential : (X → ℝ) → X → ℝ := fun u x =>
      ∫ y : X, K (x-y) * |u y|^p;
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
    let C : (X → ℝ) → ℝ := fun u =>
      (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
    let admissible : (X → ℝ) → Prop := fun u =>
      MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
        ¬ (u =ᵐ[volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    let rad := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, ∀ᵐ x ∂volume, f x = g ‖x-a‖;
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x-a‖;
    (∃ F : Finset (X → ℝ), (∀ u ∈ F, ground u ∧ dec 0 u) ∧
      ∀ u : X → ℝ, ground u → dec 0 u → ∃ v ∈ F, u =ᵐ[volume] v) ∧
    (∀ u : X → ℝ, ground u → dec 0 u →
      ∃ R : ℝ, 0 < R ∧ (∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R) ∧
      let μ := (volume : Measure X).restrict (Metric.ball 0 R);
      let Y := Lp ℝ 2 μ;
      let m := 2/p; let n := q/p; let ρ := fun x => (u x)^p;
      let ell := fun x => (m-1)*(ρ x)^(m-2)+(n-1)*(ρ x)^(n-2);
      ∃ H : Submodule ℝ Y, (∀ f : Y, f ∈ H ↔ ∃ g : ℝ → ℝ, ∀ᵐ x ∂μ, f x = g ‖x‖) ∧
       ∃ L : H ≃L[ℝ] H,
         (∀ f : H, ∀ᵐ x ∂μ, ((L f).val : Y) x = ell x * (f.val : Y) x -
           ∫ y, K (x-y)*(f.val : Y) y ∂μ) ∧
         (∃ f : H, inner ℝ f (L f) < 0) ∧
         (∀ M : Submodule ℝ H, (∀ f ∈ M, f ≠ 0 → inner ℝ f (L f) < 0) →
           Module.rank ℝ M ≤ 1))) :=
  grid_reduction TF079Planar.free_select (Gal.grid_of_shell h)

end Spectral079
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TF079Planar
open scoped Matrix
namespace Spectral079.Gal
open TfcTf000 BoundaryScalar
variable {N : ℕ} {R α : ℝ}


def NN (x : H N R) := ∀ᵐ t ∂coreMeasure N R, 0 ≤ x.val t

lemma nn_zero : NN (0 : H N R) := by
  filter_upwards [Lp.coeFn_zero ℝ 2 (coreMeasure N R)] with t ht
  rw [Submodule.coe_zero,ht,Pi.zero_apply]

lemma nn_smul {x : H N R} (hx : NN x) {c : ℝ} (hc : 0 ≤ c) : NN (c • x) := by
  filter_upwards [hx,Lp.coeFn_smul c x.val] with t ht he
  rw [Submodule.coe_smul,he,Pi.smul_apply,smul_eq_mul]
  exact mul_nonneg hc ht

lemma nn_add {x y : H N R} (hx : NN x) (hy : NN y) : NN (x+y) := by
  filter_upwards [hx,hy,Lp.coeFn_add x.val y.val] with t ht ht' he
  rw [Submodule.coe_add,he,Pi.add_apply]
  exact add_nonneg ht ht'

lemma nn_pair {x y : H N R} (hx : NN x) (hy : NN y) : 0 ≤ inner ℝ x y := by
  change 0 ≤ inner ℝ x.val y.val
  rw [MeasureTheory.L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hx,hy] with t ht ht'
  rw [Pi.zero_apply,Real.inner_apply]
  exact mul_nonneg ht ht'

theorem modulus (x : H N R) :
    ∃ u : H N R, NN u ∧ NN (u-x) ∧ NN (u+x) ∧ ‖u‖ = ‖x‖ := by
  let μ := coreMeasure N R
  let f := fun t => ‖x.val t‖
  have hm : MemLp f 2 μ := (Lp.memLp x.val).norm
  have hr : hm.toLp f ∈ radial μ := by
    obtain ⟨g,hg⟩ := x.property
    refine ⟨fun r => ‖g r‖,?_⟩
    filter_upwards [hg,hm.coeFn_toLp] with t ht he
    rw [he,show f t = ‖x.val t‖ from rfl,ht]
  let u : H N R := ⟨hm.toLp f,hr⟩
  have hu : ∀ᵐ t ∂μ, u.val t = |x.val t| := hm.coeFn_toLp.mono
    (fun t ht => ht.trans (Real.norm_eq_abs _))
  refine ⟨u,?_,?_,?_,?_⟩
  · filter_upwards [hu] with t ht
    rw [ht]
    exact abs_nonneg _
  · filter_upwards [hu,Lp.coeFn_sub u.val x.val] with t ht he
    rw [Submodule.coe_sub,he,Pi.sub_apply,ht]
    exact sub_nonneg.mpr (le_abs_self _)
  · filter_upwards [hu,Lp.coeFn_add u.val x.val] with t ht he
    rw [Submodule.coe_add,he,Pi.add_apply,ht]
    linarith only [neg_le_abs (x.val t)]
  · have he : inner ℝ u u = inner ℝ x x := by
      change inner ℝ u.val u.val = inner ℝ x.val x.val
      rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hu] with t ht
      rw [Real.inner_apply,Real.inner_apply,ht,← sq,← sq,sq_abs]
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

lemma cone_dual {x : H N R} (h : ∀ y, NN y → 0 ≤ inner ℝ y x) : NN x := by
  obtain ⟨u,hu,hu',-,hn⟩ := modulus x
  have he : u = x := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    have hs := h _ hu'
    rw [inner_sub_left] at hs
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm u x,
      real_inner_self_eq_norm_sq,hn,real_inner_self_eq_norm_sq]
    rw [real_inner_self_eq_norm_sq] at hs
    have hb : inner ℝ u x ≤ ‖u‖ * ‖x‖ := by
      apply le_trans (le_abs_self _)
      rw [← Real.norm_eq_abs]
      exact norm_inner_le_norm _ _
    rw [hn,← sq] at hb
    linarith
  exact he ▸ hu

def OrderPos (T : H N R →ₗ[ℝ] H N R) : Prop := ∀ x, NN x → NN (T x)

theorem cone_abs (T : H N R →ₗ[ℝ] H N R) (hT : OrderPos T) (x y : H N R) :
    ∃ u v, NN u ∧ NN v ∧ ‖u‖ = ‖x‖ ∧ ‖v‖ = ‖y‖ ∧
      |inner ℝ x (T y)| ≤ inner ℝ u (T v) := by
  obtain ⟨u,hu,hu',hu'',hun⟩ := modulus x
  obtain ⟨v,hv,hv',hv'',hvn⟩ := modulus y
  refine ⟨u,v,hu,hv,hun,hvn,?_⟩
  have ha := nn_pair hu' (hT _ hv')
  have hb := nn_pair hu'' (hT _ hv'')
  have hc := nn_pair hu' (hT _ hv'')
  have hd := nn_pair hu'' (hT _ hv')
  simp only [map_add,map_sub,inner_sub_right,inner_sub_left,inner_add_left,inner_add_right] at ha hb hc hd
  exact abs_le.mpr ⟨by linarith only [ha,hb],by linarith only [hc,hd]⟩

end Spectral079.Gal
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TF079Planar
open scoped Matrix
namespace Spectral079.Gal
open TfcTf000 BoundaryScalar
variable {N : ℕ} {R α : ℝ}


variable {T : H N R →L[ℝ] H N R} {A : ℕ → H N R →ₗ[ℝ] H N R}

structure Dom (T : H N R →L[ℝ] H N R) (A : ℕ → H N R →ₗ[ℝ] H N R) : Prop where
  symm : ∀ i, (A i).IsSymmetric
  pos : ∀ i, OrderPos (A i)
  le : ∀ i x, NN x → NN (T x - A i x)
  lim : ∀ x y, NN x → NN y → Tendsto (fun i => inner ℝ x (A i y)) atTop (𝓝 0)

lemma cauchy (x y : H N R) : inner ℝ x y ≤ ‖x‖ * ‖y‖ := by
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

namespace Dom
variable (h : Dom T A)
include h

lemma monotone (i) {x : H N R} (hx : NN x) :
    ‖A i x‖^2 ≤ inner ℝ (T x) (A i x) := by
  have hp := nn_pair (h.le i _ hx) (h.pos i _ hx)
  rwa [inner_sub_left,real_inner_self_eq_norm_sq,sub_nonneg] at hp

lemma bounded (i) {x : H N R} (hx : NN x) (hn : ‖x‖ = 1) : ‖A i x‖ ≤ ‖T‖ := by
  by_cases hz : ‖A i x‖ = 0
  · rw [hz]; exact norm_nonneg T
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg (A i x)) (Ne.symm hz))
  rw [← sq]
  have hb := T.le_opNorm x
  rw [hn,mul_one] at hb
  exact (h.monotone i hx).trans ((cauchy _ _).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))

lemma posT {x : H N R} (hx : NN x) : NN (T x) := by
  simpa only [sub_add_cancel] using nn_add (h.le 0 x hx) (h.pos 0 x hx)

lemma strong {x : H N R} (hx : NN x) : Tendsto (fun i => ‖A i x‖) atTop (𝓝 0) := by
  have hs : Tendsto (fun i => ‖A i x‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun i => h.monotone i hx)
      (h.lim _ _ (h.posT hx) hx)
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt

variable (hT : IsCompactOperator T)
include hT

lemma uniform {δ : ℝ} (hd : 0 < δ) :
    ∃ i, ∀ x : H N R, NN x → ‖x‖ = 1 → ‖A i x‖ ≤ δ := by
  by_contra! hh
  choose v hv hv' hv'' using hh
  obtain ⟨S,hS,hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f:=T.toLinearMap) hT 1
  obtain ⟨z,-,φ,hφ,ht⟩ := hS.tendsto_subseq (x:=fun i => T (v i))
    (fun i => hsub ⟨v i,by simp [hv'],rfl⟩)
  have hpos : NN z := by
    apply cone_dual
    intro y hy
    exact ge_of_tendsto' ((tendsto_const_nhds (x:=y)).inner ht)
      (fun i => nn_pair hy (h.posT (hv _)))
  have hs : Tendsto (fun i => ‖A (φ i) z‖ + ‖T (v (φ i))-z‖ * ‖T‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul,zero_add] using
      ((h.strong hpos).comp hφ.tendsto_atTop).add ((tendsto_iff_norm_sub_tendsto_zero.mp ht).mul_const ‖T‖)
  have hineq (i) :
      δ^2 ≤ ‖A i z‖ + ‖T (v i)-z‖*‖T‖ := by
    have ha := (cauchy (T (v i)-z) (A i (v i))).trans
      (mul_le_mul_of_nonneg_left (h.bounded i (hv i) (hv' i)) (norm_nonneg _))
    rw [inner_sub_left] at ha
    have hb := cauchy (A i z) (v i)
    rw [hv' i,mul_one,h.symm i z (v i)] at hb
    linarith only [ha,hb,h.monotone i (hv i),pow_le_pow_left₀ hd.le (hv'' i).le 2]
  exact (pow_pos hd 2).not_ge (ge_of_tendsto' hs (fun i => hineq (φ i)))

theorem norm {δ : ℝ} (hd : 0 < δ) :
    ∃ i, ∀ x y, |inner ℝ x (A i y)| ≤ δ * ‖x‖ * ‖y‖ := by
  obtain ⟨i,hi⟩ := h.uniform hT hd
  have hle (v) (hv : NN v) : ‖A i v‖ ≤ δ * ‖v‖ := by
    by_cases he : v = 0
    · simp [he]
    have h0 := norm_pos_iff.mpr he
    have h1 := hi _ (nn_smul hv (inv_pos.mpr h0).le) (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h0),inv_mul_cancel₀ h0.ne'])
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h0),inv_mul_eq_div] at h1
    exact (div_le_iff₀ h0).mp h1
  refine ⟨i,fun x y => ?_⟩
  obtain ⟨u,v,-,hv,hu',hv',he⟩ := cone_abs _ (h.pos i) x y
  apply he.trans
  apply (cauchy _ _).trans
  apply (mul_le_mul_of_nonneg_left (hle v hv) (norm_nonneg u)).trans
  rw [hu',hv']
  exact le_of_eq (by ring)

end Dom
end Spectral079.Gal
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TF079Planar
open scoped Matrix
namespace Spectral079.Gal
open TfcTf000 BoundaryScalar
variable {N : ℕ} {R α : ℝ}


structure Pack (N : ℕ) (R : ℝ) where
  m : ℕ
  n : ℕ
  S : Shells N R m
  q : Vals n
  a : Vals n
  qp : ∀ j, 0 < q j
  qs : ∀ j, q j < 1
  qtop : ∀ j, j ≠ 0 → q j < q 0
  ap : ∀ j, 0 ≤ a j
  a0 : 0 < a 0

def Pack.form (p : Pack N R) := shellPair p.S p.q p.a

def WeakShell : Prop :=
  ∀ (N : ℕ) (α R : ℝ), 1 ≤ N → 0 < α → α < min 2 (N:ℝ) → 0 < R →
  ∃ p : ℕ → Pack N R, ∀ x y, NN x → NN y →
    (∀ i, 0 ≤ (p i).form x y ∧ (p i).form x y ≤ pairing α x y) ∧
      Tendsto (fun i => (p i).form x y) atTop (𝓝 (pairing α x y))

theorem pack_op (p : Pack N R) :
    ∃ B : H N R →ₗ[ℝ] H N R, B.IsSymmetric ∧
      ∀ x y, inner ℝ x (B y) = p.form x y := by
  let W := ContinuousLinearMap.id ℝ (H N R)
  have hW : Mult 1 W := by
    intro f
    filter_upwards with x
    simp [W]
  have hw : ∀ r, 0 < (1 : C(ℝ,ℝ)) r := fun _ => one_pos
  let D := p.S.projection hw hW
  let K := mix (fun j => free (p.q j)) p.a (p.S.coeff p.q 1)
  let B := D.J.comp (K.comp D.P)
  have he (x y) : inner ℝ x (B y) = K (D.P y) ⬝ᵥ D.P x := by
    rw [dotProduct_comm]
    exact D.adj x (K (D.P y))
  refine ⟨B,?_,fun x y => (he x y).trans (p.S.pair_eq p.q p.a hw x y)⟩
  intro x y
  rw [real_inner_comm,he,he]
  exact free_mix_symm _ _ _ _ _

theorem shell_of_weak (hw : WeakShell) : ShellInput := by
  intro N α R hN hα hαN hR δ hδ
  obtain ⟨p,hp⟩ := hw N α R hN hα hαN hR
  obtain ⟨T,hTs,hTc,hT⟩ := actual_riesz hN hα (hαN.trans_le (min_le_right _ _)) R
  have he (x y : H N R) : inner ℝ x (T y) = pairing α x y := by
    change inner ℝ x.val (T y).val = _
    rw [MeasureTheory.L2.inner_def,pairing]
    apply integral_congr_ae
    filter_upwards [hT y] with z hz
    rw [Real.inner_apply,hz,mul_comm]
    rfl
  choose B hB hB' using fun i => pack_op (p i)
  let A := fun i => T.toLinearMap-B i
  have ha (i x y) : inner ℝ x (A i y) = pairing α x y - (p i).form x y := by
    simp only [A,LinearMap.sub_apply,inner_sub_right,
      ContinuousLinearMap.coe_coe,he,hB']
  have hd : Dom T A := by
    refine ⟨fun i => hTs.sub (hB i),?_,?_,?_⟩
    · intro i y hy
      apply cone_dual
      intro x hx
      rw [ha]
      exact sub_nonneg.mpr ((hp x y hx hy).1 i).2
    · intro i y hy
      apply cone_dual
      intro x hx
      rw [inner_sub_right,he,ha,sub_sub_cancel]
      exact ((hp x y hx hy).1 i).1
    · intro x y hx hy
      simp_rw [ha]
      simpa only [sub_self] using ((hp x y hx hy).2.const_sub (pairing α x y))
  obtain ⟨i,hi⟩ := hd.norm hTc hδ
  refine ⟨(p i).m,(p i).n,(p i).S,(p i).q,(p i).a,(p i).qp,(p i).qs,
    (p i).qtop,(p i).ap,(p i).a0,?_⟩
  intro x y
  have h := hi x y
  rw [ha] at h
  exact h

end Spectral079.Gal
end
end

section
namespace Spectral079

theorem weak_reduction (h : Gal.WeakShell) : (by
    classical
    exact open MeasureTheory in
    ∀ (N : ℕ) (α p q : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) →
    2 < p → 2*(N : ℝ)*p/((N : ℝ)+α) < q → q ≤ 2*p-2 →
    let X := EuclideanSpace ℝ (Fin N);
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
    let potential : (X → ℝ) → X → ℝ := fun u x =>
      ∫ y : X, K (x-y) * |u y|^p;
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
    let C : (X → ℝ) → ℝ := fun u =>
      (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
    let admissible : (X → ℝ) → Prop := fun u =>
      MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
        ¬ (u =ᵐ[volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    let rad := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, ∀ᵐ x ∂volume, f x = g ‖x-a‖;
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x-a‖;
    (∃ F : Finset (X → ℝ), (∀ u ∈ F, ground u ∧ dec 0 u) ∧
      ∀ u : X → ℝ, ground u → dec 0 u → ∃ v ∈ F, u =ᵐ[volume] v) ∧
    (∀ u : X → ℝ, ground u → dec 0 u →
      ∃ R : ℝ, 0 < R ∧ (∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R) ∧
      let μ := (volume : Measure X).restrict (Metric.ball 0 R);
      let Y := Lp ℝ 2 μ;
      let m := 2/p; let n := q/p; let ρ := fun x => (u x)^p;
      let ell := fun x => (m-1)*(ρ x)^(m-2)+(n-1)*(ρ x)^(n-2);
      ∃ H : Submodule ℝ Y, (∀ f : Y, f ∈ H ↔ ∃ g : ℝ → ℝ, ∀ᵐ x ∂μ, f x = g ‖x‖) ∧
       ∃ L : H ≃L[ℝ] H,
         (∀ f : H, ∀ᵐ x ∂μ, ((L f).val : Y) x = ell x * (f.val : Y) x -
           ∫ y, K (x-y)*(f.val : Y) y ∂μ) ∧
         (∃ f : H, inner ℝ f (L f) < 0) ∧
         (∀ M : Submodule ℝ H, (∀ f ∈ M, f ≠ 0 → inner ℝ f (L f) < 0) →
           Module.rank ℝ M ≤ 1))) :=
  shell_reduction (Gal.shell_of_weak h)

end Spectral079
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TF079Planar
open scoped Matrix
namespace Spectral079.Gal
open TfcTf000 BoundaryScalar
variable {N : ℕ} {R α : ℝ}


open TF079Angular

abbrev sph (N : ℕ) := Measure.toSphere (volume : Measure (Space N))
abbrev ray (N : ℕ) := Measure.volumeIoiPow (Module.finrank ℝ (Space N)-1)

def average (f : Space N → ℝ) (x : Space N) : ℝ :=
  ((sph N).real univ)⁻¹ * (∫ θ : S N, f (‖x‖ • (θ : Space N)) ∂sph N)

lemma mass_pos (hN : 1 ≤ N) : 0 < (sph N).real univ := by
  let : NeZero N := ⟨by omega⟩
  have : NeZero (sph N) := ⟨Measure.toSphere_ne_zero _⟩
  exact measureReal_univ_pos

theorem toPolar (hN : 1 ≤ N) (f : Space N → ℝ) :
    let g := fun p : S N × Ioi (0:ℝ) => f (p.2.val • (p.1 : Space N))
    (Integrable f volume ↔ Integrable g ((sph N).prod (ray N))) ∧
    (∫ x, f x) = ∫ p, g p ∂(sph N).prod (ray N) := by
  let : NeZero N := ⟨by omega⟩
  intro g
  let e := homeomorphUnitSphereProd (Space N)
  let μ := (volume : Measure (Space N))
  have h := μ.measurePreserving_homeomorphUnitSphereProd
  have he : g ∘ e = f ∘ (Subtype.val : ({(0:Space N)}ᶜ : Set (Space N)) → Space N) := by
    funext x
    change f ((e.symm (e x)).val) = f x.val
    rw [e.symm_apply_apply]
  constructor
  · change Integrable f μ ↔ _
    rw [← restrict_compl_singleton (μ:=μ) (0:Space N),← IntegrableOn,
      integrableOn_iff_comap_subtypeVal (by measurability),← he]
    exact h.integrable_comp_emb (Homeomorph.measurableEmbedding _)
  · have hp := h.integral_comp (Homeomorph.measurableEmbedding _) g
    change (∫ x, (g ∘ e) x ∂(μ.comap Subtype.val)) = _ at hp
    rw [he] at hp
    change (∫ x : ({(0:Space N)}ᶜ : Set (Space N)), f x.val ∂(μ.comap Subtype.val)) = _ at hp
    rw [integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton] at hp
    exact hp

lemma theta_norm (θ : S N) : ‖(θ : Space N)‖ = 1 := by
  have hh := θ.property
  rwa [mem_sphere,dist_zero_right] at hh

lemma scaled_theta {r : ℝ} (hr : 0 ≤ r) (θ : S N) : ‖r • (θ : Space N)‖ = r := by
  rw [norm_smul,theta_norm,mul_one,Real.norm_eq_abs,abs_of_nonneg hr]

theorem average_integral (hN : 1 ≤ N) {f : Space N → ℝ} (hf : Integrable f volume) :
    Integrable (average f) volume ∧ (∫ x, average f x) = ∫ x, f x := by
  have hg := (toPolar hN f).1.mp hf
  let h := fun r : Ioi (0:ℝ) => ((sph N).real univ)⁻¹ *
    (∫ θ : S N, f (r.val • (θ : Space N)) ∂sph N)
  have he : (fun p : S N × Ioi (0:ℝ) => average f (p.2.val • (p.1 : Space N))) =
      fun p => h p.2 := by
    funext p
    unfold average h
    rw [scaled_theta (le_of_lt p.2.property)]
  constructor
  · rw [(toPolar hN _).1,he]
    exact (hg.integral_prod_right.const_mul _).comp_snd _
  · rw [(toPolar hN _).2,he,(toPolar hN f).2,integral_prod_symm _ hg,integral_fun_snd h]
    unfold h
    rw [integral_const_mul,smul_eq_mul,mul_inv_cancel_left₀ (mass_pos hN).ne']

end Spectral079.Gal
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TF079Planar
open scoped Matrix
namespace Spectral079.Gal
open TfcTf000 BoundaryScalar
variable {N : ℕ} {R α : ℝ}

open TF079Angular

def meanK (α : ℝ) (z : Space N) : Space N → ℝ :=
  average (fun t => rieszKernel N α (z-t))

lemma mean_row (hN : 1 ≤ N) {z : Space N} (f : H N R)
    (hi : Integrable (fun y => rieszKernel N α (z-y) * f.val y) (coreMeasure N R)) :
    Integrable (fun y => meanK α z y * f.val y) (coreMeasure N R) ∧
    (∫ y, meanK α z y * f.val y ∂coreMeasure N R) = Osc.field α R f.val z := by
  obtain ⟨g,hg⟩ := f.property
  let B := ball (0:Space N) R
  let φ := fun y => rieszKernel N α (z-y) * g ‖y‖
  have he : (fun y => rieszKernel N α (z-y)*f.val y) =ᵐ[coreMeasure N R] φ := by
    filter_upwards [hg] with y hy
    unfold φ
    rw [hy]
  have hi' : Integrable (B.indicator φ) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (hi.congr he)
  have hav : average (B.indicator φ) = B.indicator (fun y => meanK α z y * g ‖y‖) := by
    funext y
    have hv (θ : S N) : ‖y‖ • (θ : Space N) ∈ B ↔ y ∈ B := by
      unfold B
      rw [mem_ball_zero_iff,mem_ball_zero_iff,scaled_theta (norm_nonneg _)]
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy,meanK,average,average,mul_assoc,← integral_mul_const]
      congr 1
      apply integral_congr_ae
      filter_upwards with θ
      rw [indicator_of_mem ((hv θ).mpr hy)]
      unfold φ
      rw [scaled_theta (norm_nonneg _)]
    · rw [indicator_of_notMem hy,average]
      have hh (θ : S N) : B.indicator φ (‖y‖ • (θ : Space N)) = 0 :=
        indicator_of_notMem (mt (hv θ).mp hy) _
      simp only [hh,integral_zero,mul_zero]
  obtain ⟨havg,hint⟩ := average_integral hN hi'
  rw [hav] at havg hint
  have he' : (fun y => meanK α z y * g ‖y‖) =ᵐ[coreMeasure N R] fun y => meanK α z y * f.val y := by
    filter_upwards [hg] with y hy
    rw [hy]
  refine ⟨((integrable_indicator_iff measurableSet_ball).mp havg).congr he',?_⟩
  rw [integral_indicator measurableSet_ball,integral_indicator measurableSet_ball] at hint
  exact (integral_congr_ae he'.symm).trans (hint.trans (integral_congr_ae he.symm))

theorem mean_rows (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < (N:ℝ)) (f : H N R) :
    ∀ᵐ z ∂coreMeasure N R,
      Integrable (fun y => meanK α z y * f.val y) (coreMeasure N R) ∧
      (∫ y, meanK α z y * f.val y ∂coreMeasure N R) = Osc.field α R f.val z := by
  have hrd : Round (rieszKernel N α) := by
    rw [rieszKernel_eq_norm_rpow hαN]
    intro x y hxy
    dsimp
    rw [hxy]
  have hK := translated_bound (rieszKernel_measurable _ _)
    (rieszKernel_nonneg hα hαN) hrd
    (rieszKernel_integrableOn_ball hN hα hαN (2*R)) zero_lt_one
  filter_upwards [(hK.pair ((Lp.memLp f.val).integrable (by norm_num))).prod_right_ae] with z hz
  exact mean_row hN f hz

lemma pair_int (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < (N:ℝ)) (x y : H N R) :
    Integrable (fun z => Osc.field α R y.val z * x.val z) (coreMeasure N R) := by
  obtain ⟨T,-,-,hT⟩ := actual_riesz hN hα hαN R
  apply ((Lp.memLp (T y).val).integrable_mul (Lp.memLp x.val)).congr
  filter_upwards [hT y] with z hz
  rw [Pi.mul_apply,hz]
  rfl

end Spectral079.Gal
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TF079Planar
open scoped Matrix
namespace Spectral079.Gal
open TfcTf000 BoundaryScalar
variable {N : ℕ} {R α : ℝ}

open TF079Angular

def term (β : ℝ) (c : ℕ → ℝ) (l h : ℝ) (j : ℕ) : ℝ :=
  c j * h ^ (-(2*β)) * (l/h)^(2*j)

def Channels (N : ℕ) (α : ℝ) (β : ℝ) (c : ℕ → ℝ) : Prop :=
  0 < β ∧ 0 < c 0 ∧ (∀ j, 0 ≤ c j) ∧
    ∀ z y : Space N, 0 < ‖z‖ → 0 < ‖y‖ → ‖z‖ ≠ ‖y‖ →
      HasSum (term β c (min ‖z‖ ‖y‖) (max ‖z‖ ‖y‖)) (meanK α z y)

lemma exchange_unit {e u : Space N} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (t : ℝ) :
    ‖t • e - u‖ = ‖e - t • u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,he,hu,real_inner_smul_right,
    real_inner_smul_left]
  ring

lemma angle_norm {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {e u : Space N}
    (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    ‖r • e - s • u‖ = max r s * ‖e - (min r s / max r s) • u‖ := by
  rcases le_total s r with h | h
  · rw [max_eq_left h,min_eq_right h]
    have he' : r • (e-(s/r) • u) = r • e - s • u := by
      rw [smul_sub,smul_smul,mul_div_cancel₀ _ hr.ne']
    rw [← he',norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  · rw [max_eq_right h,min_eq_left h,← exchange_unit he hu]
    have he' : s • ((r/s) • e-u) = r • e - s • u := by
      rw [smul_sub,smul_smul,mul_div_cancel₀ _ hs.ne']
    rw [← he',norm_smul,Real.norm_eq_abs,abs_of_pos hs]

theorem channels_of_expand (input : Expand) (hN : 1 ≤ N) (hα : 0 < α)
    (hαN : α < min 2 (N:ℝ)) :
    ∃ β c, Channels N α β c := by
  have hα' := hαN.trans_le (min_le_right _ _)
  obtain ⟨c,hc,hc',h⟩ := input N α hN hα hαN
  let β := ((N:ℝ)-α)/2
  let A := ((sph N).real univ)⁻¹ * rieszConstant N α
  have ha : 0 < A := mul_pos (inv_pos.mpr (mass_pos hN)) (rieszConstant_pos hα hα')
  refine ⟨β,fun j => A * c j,half_pos (sub_pos.mpr hα'),mul_pos ha hc,
    fun j => mul_nonneg ha.le (hc' j),?_⟩
  intro z y hz hy hne
  let e := ‖z‖⁻¹ • z
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),inv_mul_cancel₀ hz.ne']
  let l := min ‖z‖ ‖y‖
  let m := max ‖z‖ ‖y‖
  have hm : 0 < m := hz.trans_le (le_max_left _ _)
  have hl : 0 < l := lt_min hz hy
  have hlm : l < m := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_of_le_of_lt (min_le_left _ _) (h.trans_le (le_max_right _ _))
    · exact lt_of_le_of_lt (min_le_right _ _) (h.trans_le (le_max_left _ _))
  have hβ : -(2*β) = α-(N:ℝ) := by unfold β; ring
  let g := fun θ : S N => ‖e - (l/m) • (θ : Space N)‖ ^ (α-(N:ℝ))
  have hk (θ : S N) : rieszKernel N α (z-‖y‖ • (θ : Space N)) =
      (rieszConstant N α * m^(-(2*β))) * g θ := by
    have hnorm : ‖z-‖y‖ • (θ : Space N)‖ =
        m * ‖e-(l/m) • (θ : Space N)‖ := by
      have hh := angle_norm hz hy he (theta_norm θ)
      rwa [show ‖z‖ • e = z from smul_inv_smul₀ hz.ne' z] at hh
    simp only [rieszKernel_eq_norm_rpow hα',hnorm,Real.mul_rpow hm.le (norm_nonneg _),hβ,mul_assoc,g]
  have hs : meanK α z y = (A*m^(-(2*β))) * ∫ θ, g θ ∂σ N := by
    unfold meanK average
    simp_rw [hk]
    rw [integral_const_mul]
    change _ = (((sph N).real univ)⁻¹ * rieszConstant N α * _) * (∫ θ, g θ ∂sph N)
    ring
  rw [hs]
  have hsum := (h e he (l/m) ⟨(div_pos hl hm).le,(div_lt_one hm).mpr hlm⟩).mul_left (A*m^(-(2*β)))
  have heq : term β (fun j => A*c j) l m =
      fun j => A*m^(-(2*β)) * (c j * (l/m)^(2*j)) := by
    funext j
    unfold term
    ring
  rw [heq]
  exact hsum

end Spectral079.Gal
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TF079Planar
open scoped Matrix
namespace Spectral079.Gal
open TfcTf000 BoundaryScalar
variable {N : ℕ} {R α : ℝ}

open TF079Angular

namespace Mesh
variable {β d r s : ℝ} {m n : ℕ} {c : ℕ → ℝ}

def rad (R d : ℝ) (m i : ℕ) : ℝ := R * Real.exp (d * ((i:ℝ) - ((m:ℝ)+1)))

lemma pos (hR : 0 < R) (d : ℝ) (m i : ℕ) : 0 < rad R d m i := mul_pos hR (Real.exp_pos _)

lemma last (R d : ℝ) (m : ℕ) : rad R d m (m+1) = R := by simp [rad]

lemma succ (R d : ℝ) (m i : ℕ) : rad R d m (i+1) = rad R d m i * Real.exp d := by
  unfold rad
  rw [mul_assoc,← Real.exp_add,Nat.cast_add,Nat.cast_one]
  congr 2
  ring

lemma increasing (hR : 0 < R) (hd : 0 < d) (m : ℕ) : StrictMono (rad R d m) := by
  intro i j hij
  apply mul_lt_mul_of_pos_left _ hR
  rw [Real.exp_lt_exp]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (by exact_mod_cast hij) _) hd

lemma upper (hR : 0 < R) (hd : 0 < d) (i : Sites m) : rad R d m (i.val+1) ≤ R :=
  ((increasing hR hd m).monotone (Nat.succ_le_of_lt i.isLt)).trans_eq (last R d m)

lemma pick (hl : rad R d m 0 ≤ r) (hr : r < R) :
    ∃ i : Sites m, r ∈ Ico (rad R d m i.val) (rad R d m (i.val+1)) := by
  classical
  have he : ∃ i : ℕ, r < rad R d m (i+1) := ⟨m,by rwa [last]⟩
  let i := Nat.find he
  have hi : i ≤ m := Nat.find_min' he (by rwa [last])
  refine ⟨⟨i,Nat.lt_succ_of_le hi⟩,?_,Nat.find_spec he⟩
  change rad R d m i ≤ r
  by_cases hz : i = 0
  · rwa [hz]
  · have h : ¬ r < rad R d m (i-1+1) := Nat.find_min he (show i-1 < i by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h
    exact le_of_not_gt h

def cuts (hN : 1 ≤ N) (hR : 0 < R) (hd : 0 < d) (m : ℕ) : Shells N R m where
  cut i := Ico (rad R d m i.val) (rad R d m (i.val+1))
  meas _ := measurableSet_Ico
  thick := by
    let : NeZero N := ⟨by omega⟩
    intro i
    let l := rad R d m i.val
    let r := rad R d m (i.val+1)
    let U := {x : Space N | l < ‖x‖ ∧ ‖x‖ < r}
    have ho : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    have hlt : l < r := increasing hR hd m (Nat.lt_succ_self _)
    have hn : U.Nonempty := by
      obtain ⟨t,ht,ht'⟩ := exists_between hlt
      obtain ⟨x,hx⟩ := exists_norm_eq (Space N) ((pos hR d m _).trans ht).le
      exact ⟨x,hx.symm ▸ ht,hx.symm ▸ ht'⟩
    unfold coreMeasure
    rw [Measure.restrict_apply' measurableSet_ball]
    apply (ho.measure_pos volume hn).trans_le
    apply measure_mono
    intro x hx
    exact ⟨⟨hx.1.le,hx.2⟩,mem_ball_zero_iff.mpr (hx.2.trans_le (upper hR hd i))⟩
  ordered := by
    intro i j hij r hr s hs
    exact hr.2.trans_le (((increasing hR hd m).monotone
      (Nat.succ_le_of_lt (show i.val < j.val from hij))).trans hs.1)

def step (n : ℕ) := (1:ℝ)/((n:ℝ)+1)
def size (n : ℕ) := n^2+2*n

lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

lemma step_zero : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma first_eq (R : ℝ) (n : ℕ) : rad R (step n) (size n) 0 = R * Real.exp (-((n:ℝ)+1)) := by
  unfold rad step size
  push_cast
  congr 2
  field_simp
  ring

lemma first_zero (R : ℝ) : Tendsto (fun n => rad R (step n) (size n) 0) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  simp_rw [first_eq]
  simpa only [Function.comp_def,mul_zero] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).const_mul R

end Mesh
end Spectral079.Gal
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TF079Planar
open scoped Matrix
namespace Spectral079.Gal
open TfcTf000 BoundaryScalar
variable {N : ℕ} {R α : ℝ}

open TF079Angular

namespace Mesh
variable {β d r s : ℝ} {m n : ℕ} {c : ℕ → ℝ}

def q (β d : ℝ) (j : ℕ) := Real.exp (-(β+2*(j:ℝ))*d)
def a (β d R : ℝ) (m : ℕ) (c : ℕ → ℝ) (j : ℕ) :=
  c j * R^(-(2*β)) * Real.exp (2*β*d*(m:ℝ) - 2*(j:ℝ)*d)

lemma exact_entry_le (hR : 0 < R) (d β : ℝ) (c : ℕ → ℝ) (m i k j : ℕ)
    (h : i ≤ k) :
    (q β d 0)^i * (q β d 0)^k *
      (a β d R m c j * (q β d j)^Nat.dist i k) =
    term β c (rad R d m i) (rad R d m (k+1)) j := by
  have he : rad R d m (k+1) = R * Real.exp (d*((k:ℝ)-(m:ℝ))) := by
    unfold rad
    push_cast
    congr 2
    ring
  have hr : rad R d m i / rad R d m (k+1) =
      Real.exp (d * ((i:ℝ)-(k:ℝ)-1)) := by
    rw [he,rad,mul_div_mul_left _ _ hR.ne',← Real.exp_sub]
    congr 1
    ring
  have hp (t : ℝ) (n : ℕ) : Real.exp t ^ n = Real.exp ((n:ℝ)*t) := (Real.exp_nat_mul t n).symm
  have hv (t b : ℝ) : Real.exp t ^ b = Real.exp (t*b) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  rw [term,hr,he,Real.mul_rpow hR.le (Real.exp_pos _).le,hv,hp]
  simp only [q,a,hp,Nat.dist_eq_sub_of_le h,Nat.cast_sub h]
  push_cast
  have hh (s t v w : ℝ) :
      Real.exp s * Real.exp t * (c j * R^(-(2*β)) * Real.exp v * Real.exp w) =
      c j * R^(-(2*β)) * Real.exp (s+t+v+w) := by
    rw [Real.exp_add,Real.exp_add,Real.exp_add]
    ring
  rw [hh,← mul_assoc (c j),mul_assoc (c j * R^(-(2*β))),← Real.exp_add]
  congr 2
  ring

lemma exact_entry (hR : 0 < R) (d β : ℝ) (c : ℕ → ℝ) (m i k j : ℕ) :
    (q β d 0)^i * (q β d 0)^k *
      (a β d R m c j * (q β d j)^Nat.dist i k) =
    term β c (rad R d m (min i k)) (rad R d m (max i k+1)) j := by
  rcases le_total i k with h | h
  · rw [min_eq_left h,max_eq_right h]
    exact exact_entry_le hR d β c m i k j h
  · rw [min_eq_right h,max_eq_left h,mul_comm ((q β d 0)^i),Nat.dist_comm]
    exact exact_entry_le hR d β c m k i j h

lemma entry_eq (hR : 0 < R) (d β : ℝ) (c : ℕ → ℝ) (n : ℕ) (i k : Sites m) :
    entry (fun j : Sites n => q β d j.val) (fun j => a β d R m c j.val) i k =
      ∑ j ∈ Finset.range (n+1),
        term β c (rad R d m (min i.val k.val)) (rad R d m (max i.val k.val+1)) j := by
  rw [entry,Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => exact_entry hR d β c m _ _ j.val

def pack (hN : 1 ≤ N) (hR : 0 < R) (hb : 0 < β)
    (hc₀ : 0 < c 0) (hc : ∀ j, 0 ≤ c j) (n : ℕ) : Pack N R where
  m := size n
  n := n
  S := cuts hN hR (step_pos n) (size n)
  q j := q β (step n) j.val
  a j := a β (step n) R (size n) c j.val
  qp _ := Real.exp_pos _
  qs j := by
    rw [q,Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (step_pos n)
  qtop j hj := by
    rw [q,q,Real.exp_lt_exp]
    apply mul_lt_mul_of_pos_right _ (step_pos n)
    simp only [Fin.val_zero,Nat.cast_zero,mul_zero,add_zero,neg_lt_neg_iff]
    exact lt_add_of_pos_right _ (mul_pos zero_lt_two (Nat.cast_pos.mpr (Fin.pos_of_ne_zero hj)))
  ap j := mul_nonneg (mul_nonneg (hc _) (Real.rpow_nonneg hR.le _)) (Real.exp_pos _).le
  a0 := mul_pos (mul_pos hc₀ (Real.rpow_pos_of_pos hR _)) (Real.exp_pos _)

end Mesh
end Spectral079.Gal
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TF079Planar
open scoped Matrix
namespace Spectral079.Gal
open TfcTf000 BoundaryScalar
variable {N : ℕ} {R α : ℝ}

open TF079Angular

namespace Mesh
variable {β d r s : ℝ} {m n : ℕ} {c : ℕ → ℝ}

lemma nonneg {l h : ℝ} (hc : ∀ j, 0 ≤ c j) (hl : 0 < l) (hh : 0 < h) (j) :
    0 ≤ term β c l h j :=
  mul_nonneg (mul_nonneg (hc _) (Real.rpow_nonneg hh.le _))
    (pow_nonneg (div_pos hl hh).le _)

lemma widen {l l' h h' : ℝ} (hb : 0 < β) (hc : ∀ j, 0 ≤ c j)
    (hl : 0 < l') (hh : 0 < h) (hl' : l' ≤ l) (hh' : h ≤ h') (j) :
    term β c l' h' j ≤ term β c l h j := by
  have hl0 := hl.trans_le hl'
  have hh0 := hh.trans_le hh'
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hh hh' (neg_nonpos.mpr (by positivity))) (hc j))
    (pow_le_pow_left₀ (div_pos hl hh0).le (div_le_div₀ hl0.le hl' hh hh') _)
    (pow_nonneg (div_pos hl hh0).le _) (mul_nonneg (hc _) (Real.rpow_nonneg hh.le _))

lemma fit {i k : ℕ} (hR : 0 < R) (hd : 0 < d)
    (hi : r ∈ Ico (rad R d m i) (rad R d m (i+1)))
    (hk : s ∈ Ico (rad R d m k) (rad R d m (k+1))) :
    min r s/Real.exp d ≤ rad R d m (min i k) ∧
    rad R d m (min i k) ≤ min r s ∧
    max r s ≤ rad R d m (max i k+1) ∧
    rad R d m (max i k+1) ≤ max r s*Real.exp d := by
  have h := (increasing hR hd m).monotone
  rw [← max_add_add_right,h.map_max,h.map_min]
  have he := Real.exp_pos d
  refine ⟨?_,min_le_min hi.1 hk.1,max_le_max hi.2.le hk.2.le,?_⟩
  · rw [div_le_iff₀ he,min_mul_of_nonneg _ _ he.le,← succ,← succ]
    exact min_le_min hi.2.le hk.2.le
  · rw [max_mul_of_nonneg _ _ he.le,succ,succ]
    exact max_le_max (mul_le_mul_of_nonneg_right hi.1 he.le) (mul_le_mul_of_nonneg_right hk.1 he.le)

def trunc (β : ℝ) (c : ℕ → ℝ) (l h : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), term β c l h j

lemma cap {l h l' h' A : ℝ} (hb : 0 < β) (hc : ∀ j, 0 ≤ c j)
    (hl : 0 < l') (hh : 0 < h) (hl' : l' ≤ l) (hh' : h ≤ h')
    (hs : HasSum (term β c l h) A) (n : ℕ) :
    0 ≤ trunc β c l' h' n ∧ trunc β c l' h' n ≤ A := by
  refine ⟨Finset.sum_nonneg (fun j _ => nonneg hc hl (hh.trans_le hh') j),?_⟩
  apply le_trans (Finset.sum_le_sum (s:=Finset.range (n+1))
    (fun j _ => widen hb hc hl hh hl' hh' j))
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum _ (fun j _ => nonneg hc (hl.trans_le hl') hh j)

lemma floor_limit {l h A : ℝ} (hc : ∀ j, 0 ≤ c j) (hl : 0 < l) (hh : 0 < h)
    (hs : HasSum (term β c l h) A) {a : ℝ} (ha : a < A) :
    ∀ᶠ n in atTop, a < trunc β c (l/Real.exp (step n)) (h*Real.exp (step n)) n := by
  obtain ⟨m,hm⟩ := (hs.tendsto_sum_nat.eventually (lt_mem_nhds ha)).exists
  have he : Tendsto (fun n => Real.exp (step n)) atTop (𝓝 1) := by
    simpa only [Real.exp_zero] using step_zero.rexp
  have hl' : Tendsto (fun n => l/Real.exp (step n)) atTop (𝓝 l) := by
    simpa only [div_one] using! (tendsto_const_nhds (x:=l)).div he one_ne_zero
  have hh' : Tendsto (fun n => h*Real.exp (step n)) atTop (𝓝 h) := by
    simpa only [mul_one] using he.const_mul h
  have ht (j : ℕ) : Tendsto (fun n => term β c (l/Real.exp (step n)) (h*Real.exp (step n)) j)
      atTop (𝓝 (term β c l h j)) :=
    ((hh'.rpow_const (Or.inl hh.ne')).const_mul (c j)).mul ((hl'.div hh' hh.ne').pow _)
  have hu := tendsto_finsetSum (Finset.range m) (fun j _ => ht j)
  filter_upwards [eventually_ge_atTop m,hu.eventually (lt_mem_nhds hm)] with n hn hn'
  apply lt_of_lt_of_le hn'
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (hn.trans (Nat.le_succ _)))
    (fun j _ _ => nonneg hc (div_pos hl (Real.exp_pos _)) (mul_pos hh (Real.exp_pos _)) j)

end Mesh
end Spectral079.Gal
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TF079Planar
open scoped Matrix
namespace Spectral079.Gal
open TfcTf000 BoundaryScalar
variable {N : ℕ} {R α : ℝ}

open TF079Angular

namespace Pack
variable (p : Pack N R)

def ker (x y : Space N) : ℝ :=
  ∑ i, p.S.atoms i x * ∑ k, entry p.q p.a i k * p.S.atoms k y

lemma on_cell {x y : Space N} {i k} (hi : x ∈ p.S.cell i) (hk : y ∈ p.S.cell k) :
    p.ker x y = entry p.q p.a i k := by
  rw [ker,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · rw [Shells.atoms,Shells.atoms,indicator_of_mem hi,indicator_of_mem hk,one_mul,mul_one]
    · intro j _ hj
      rw [Shells.atoms,indicator_of_notMem (show y ∉ p.S.cell j from
        fun h => hj (p.S.unique h hk)),mul_zero]
  · intro j _ hj
    rw [Shells.atoms,indicator_of_notMem (show x ∉ p.S.cell j from
      fun h => hj (p.S.unique h hi)),zero_mul]

lemma missing {x y : Space N} (h : ¬ ∃ i k, x ∈ p.S.cell i ∧ y ∈ p.S.cell k) :
    p.ker x y = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hx : x ∈ p.S.cell i
  · rw [Finset.sum_eq_zero (show ∀ j ∈ Finset.univ, entry p.q p.a i j * p.S.atoms j y = 0 by
      intro j _
      rw [Shells.atoms,indicator_of_notMem (show y ∉ p.S.cell j from fun hy => h ⟨i,j,hx,hy⟩),
        mul_zero]),mul_zero]
  · rw [Shells.atoms,indicator_of_notMem hx,zero_mul]

lemma atom_int (x : H N R) (i) :
    Integrable (fun z => p.S.atoms i z * x.val z) (coreMeasure N R) :=
  (p.S.atom_mem i).integrable_mul (Lp.memLp x.val)

lemma row (z : Space N) (f : H N R) :
    Integrable (fun y => p.ker z y * f.val y) (coreMeasure N R) ∧
    (∫ y, p.ker z y * f.val y ∂coreMeasure N R) =
      ∑ i, p.S.atoms i z * ∑ k, entry p.q p.a i k * p.S.slice k f := by
  let μ := coreMeasure N R
  let T := fun i k y => entry p.q p.a i k * (p.S.atoms k y * f.val y)
  let U := fun i y => p.S.atoms i z * ∑ k, T i k y
  have ht (i k) : Integrable (T i k) μ := (p.atom_int f k).const_mul _
  have hu (i) : Integrable (U i) μ :=
    (integrable_finsetSum Finset.univ (fun k _ => ht i k)).const_mul _
  have he (y) : p.ker z y * f.val y = ∑ i, U i y := by
    simp only [ker,Finset.sum_mul,mul_assoc,U,T]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hu i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hu i)]
  apply Finset.sum_congr rfl
  intro i _
  unfold U
  rw [integral_const_mul,integral_finsetSum _ (fun k _ => ht i k)]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold T
  rw [integral_const_mul,p.S.atom_integral]

def push (f : H N R) (z : Space N) := ∫ y, p.ker z y * f.val y ∂coreMeasure N R

theorem action (f g : H N R) :
    Integrable (fun z => p.push g z * f.val z) (coreMeasure N R) ∧
    (∫ z, p.push g z * f.val z ∂coreMeasure N R) = p.form f g := by
  let U := fun i => ∑ k, entry p.q p.a i k * p.S.slice k g
  let V := fun i z => U i * (p.S.atoms i z * f.val z)
  have hv (i) : Integrable (V i) (coreMeasure N R) := (p.atom_int f i).const_mul _
  have he (z) : p.push g z * f.val z = ∑ i, V i z := by
    rw [push,(p.row z g).2,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    change p.S.atoms i z * U i * f.val z = U i * (p.S.atoms i z * f.val z)
    ring
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hv i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hv i),form,shellPair]
  apply Finset.sum_congr rfl
  intro i _
  unfold V U
  rw [integral_const_mul,p.S.atom_integral,Finset.sum_mul]

end Pack
end Spectral079.Gal
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TF079Planar
open scoped Matrix
namespace Spectral079.Gal
open TfcTf000 BoundaryScalar
variable {N : ℕ} {R α : ℝ}

open TF079Angular

namespace Mesh
variable {β d r s : ℝ} {m n : ℕ} {c : ℕ → ℝ}

variable (hN : 1 ≤ N) (hR : 0 < R) (hβ : 0 < β) (hc₀ : 0 < c 0) (hc : ∀ j, 0 ≤ c j)
variable {z y : Space N} {u : ℝ}

lemma pack_entry (n) (i k : Sites (size n)) :
    let p := pack hN hR hβ hc₀ hc n
    entry p.q p.a (m:=size n) i k = trunc β c
      (rad R (step n) (size n) (min i.val k.val))
      (rad R (step n) (size n) (max i.val k.val+1)) n :=
  entry_eq hR (step n) β c n i k

theorem bounds (hz : 0 < ‖z‖) (hy : 0 < ‖y‖)
    (hs : HasSum (term β c (min ‖z‖ ‖y‖) (max ‖z‖ ‖y‖)) u) (n : ℕ) :
    0 ≤ (pack hN hR hβ hc₀ hc n).ker z y ∧
    (pack hN hR hβ hc₀ hc n).ker z y ≤ u := by
  let p := pack hN hR hβ hc₀ hc n
  by_cases he : ∃ i k, z ∈ p.S.cell i ∧ y ∈ p.S.cell k
  · obtain ⟨i,k,hi,hk⟩ := he
    have hp := (p.on_cell hi hk).trans (pack_entry hN hR hβ hc₀ hc n i k)
    rw [hp]
    have hb := fit (m:=size n) (i:=i.val) (k:=k.val) hR (step_pos n) hi hk
    have hu := cap hβ hc (pos hR (step n) (size n) (min i.val k.val))
      (hz.trans_le (le_max_left ‖z‖ ‖y‖)) hb.2.1 hb.2.2.1 hs n
    exact hu
  · rw [p.missing he]
    have hn := nonneg (β:=β) hc (lt_min hz hy) (hz.trans_le (le_max_left ‖z‖ ‖y‖))
    exact ⟨le_rfl,(tsum_nonneg hn).trans_eq hs.tsum_eq⟩

theorem converge (hz : 0 < ‖z‖) (hy : 0 < ‖y‖) (hz' : ‖z‖ < R) (hy' : ‖y‖ < R)
    (hs : HasSum (term β c (min ‖z‖ ‖y‖) (max ‖z‖ ‖y‖)) u) :
    Tendsto (fun n => (pack hN hR hβ hc₀ hc n).ker z y) atTop (𝓝 u) := by
  rw [tendsto_order]
  constructor
  · intro t ht
    have hmin := lt_min hz hy
    have hmax := hz.trans_le (le_max_left ‖z‖ ‖y‖)
    filter_upwards [floor_limit hc hmin hmax hs ht,
      (first_zero R).eventually (gt_mem_nhds hmin)] with n hn hn'
    obtain ⟨i,hi⟩ := pick (le_trans (le_of_lt hn') (min_le_left _ _)) hz'
    obtain ⟨k,hk⟩ := pick (le_trans (le_of_lt hn') (min_le_right _ _)) hy'
    obtain ⟨h₁,-,-,h₂⟩ := fit hR (step_pos n) hi hk
    let p := pack hN hR hβ hc₀ hc n
    have hi' : z ∈ p.S.cell i := hi
    have hk' : y ∈ p.S.cell k := hk
    have hp := (p.on_cell hi' hk').trans (pack_entry hN hR hβ hc₀ hc n i k)
    rw [hp]
    apply hn.trans_le
    exact Finset.sum_le_sum (fun j _ => widen hβ hc (div_pos hmin (Real.exp_pos _))
      (pos hR _ _ _) h₁ h₂ j)
  · intro t ht
    exact Eventually.of_forall fun n => ((bounds hN hR hβ hc₀ hc hz hy hs n).2).trans_lt ht

end Mesh
end Spectral079.Gal
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TF079Planar
open scoped Matrix
namespace Spectral079.Gal
open TfcTf000 BoundaryScalar
variable {N : ℕ} {R α : ℝ}

open TF079Angular

def Below (f : ℕ → ℝ) (t : ℝ) : Prop :=
  (∀ i, 0 ≤ f i ∧ f i ≤ t) ∧ Tendsto f atTop (𝓝 t)

lemma Below.mul_right {f : ℕ → ℝ} {t c : ℝ} (h : Below f t) (hc : 0 ≤ c) :
    Below (fun i => f i * c) (t*c) :=
  ⟨fun i => ⟨mul_nonneg (h.1 i).1 hc,mul_le_mul_of_nonneg_right (h.1 i).2 hc⟩,
    h.2.mul_const c⟩

lemma integrate_below {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, Below (fun i => f i x) (g x)) :
    Below (fun i => ∫ x, f i x ∂μ) (∫ x, g x ∂μ) := by
  constructor
  · intro i
    exact ⟨integral_nonneg_of_ae (h.mono fun _ hx => (hx.1 i).1),
      integral_mono_ae (hf i) hg (h.mono fun _ hx => (hx.1 i).2)⟩
  · apply tendsto_integral_of_dominated_convergence g
      (fun i => (hf i).aestronglyMeasurable) hg _ (h.mono fun _ hx => hx.2)
    intro i
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hx.1 i).1]
    exact (hx.1 i).2

lemma norm_ne (hN : 1 ≤ N) (R r : ℝ) :
    ∀ᵐ x ∂coreMeasure N R, ‖x‖ ≠ r := by
  let : NeZero N := ⟨by omega⟩
  apply ae_restrict_of_ae
  rw [ae_iff]
  apply measure_mono_null _ (Measure.addHaar_sphere volume (0:Space N) r)
  intro x hx
  rw [mem_sphere,dist_zero_right]
  exact not_not.mp hx

theorem weak_of_expand (input : Expand) : WeakShell := by
  intro N α R hN hα hαN hR
  have hα' := hαN.trans_le (min_le_right _ _)
  obtain ⟨β,c,hβ,hc₀,hc,hs⟩ := channels_of_expand input hN hα hαN
  let p := Mesh.pack hN hR hβ hc₀ hc
  let μ := coreMeasure N R
  refine ⟨p,?_⟩
  intro x y hx hy
  have hrad : ∀ᵐ z ∂μ, 0 < ‖z‖ ∧ ‖z‖ < R := by
    filter_upwards [norm_ne hN R 0,ae_restrict_mem measurableSet_ball] with z hz hz'
    exact ⟨lt_of_le_of_ne (norm_nonneg _) hz.symm,mem_ball_zero_iff.mp hz'⟩
  have hrow : ∀ᵐ z ∂μ, Below (fun i => (p i).push y z) (Osc.field α R y.val z) := by
    filter_upwards [mean_rows hN hα hα' y,hrad] with z hz hz'
    rw [← hz.2]
    apply integrate_below (f:=fun i t => (p i).ker z t * y.val t)
      (fun i => ((p i).row z y).1) hz.1
    filter_upwards [hy,hrad,norm_ne hN R ‖z‖] with t ht ht' hne
    have hsum := hs z t hz'.1 ht'.1 hne.symm
    have hb : Below (fun i => (p i).ker z t) (meanK α z t) :=
      ⟨Mesh.bounds hN hR hβ hc₀ hc hz'.1 ht'.1 hsum,
        Mesh.converge hN hR hβ hc₀ hc hz'.1 ht'.1 hz'.2 ht'.2 hsum⟩
    exact hb.mul_right ht
  have hres := integrate_below (f:=fun i z => (p i).push y z * x.val z)
    (fun i => ((p i).action x y).1) (pair_int hN hα hα' x y) (by
      filter_upwards [hx,hrow] with z hz hz' using hz'.mul_right hz)
  have he (i : ℕ) : (∫ z, (p i).push y z * x.val z ∂μ) = (p i).form x y := ((p i).action x y).2
  unfold μ at he
  simp_rw [he] at hres
  exact hres

end Spectral079.Gal
end
end

