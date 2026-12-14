import Mathlib
import Conjectures.Tfc.Tf022Part02.Tf022Part01Group3

open TF022Prior

/-!
# TF-022, part 2

We use the centered witnesses and compactness estimates from TF-022, part 1.
Strong convergence and radial monotonicity give a small exterior coefficient.
Absorbing its Riesz potential yields an integrable density envelope. The same
envelope controls the far field uniformly, including the moving boundary.
-/

section
namespace TF022B

private theorem bridge_control {p q r M w V : ℝ}
    (hr : 2 < r) (hq : r < q) (hM : 0 < M) (hm : M^(q-r) ≤ 2) (hw : 0 < w)
    (he : M^(2-q)*w + w^(q-1) = V*w^(p-1)) :
    w^(q-p) ≤ V ∧ w^(r-p) ≤ 2*V := by
  have h₁ : w^(q-1) ≤ V*w^(p-1) := by
    rw [←he]
    exact le_add_of_nonneg_left (by positivity)
  have h₂ : M^(2-q)*w ≤ V*w^(p-1) := by
    rw [←he]
    exact le_add_of_nonneg_right (by positivity)
  have hmul (a : ℝ) : w^(a-p) * w^(p-1) = w^(a-1) := by
    rw [←Real.rpow_add hw]
    congr 1
    ring
  have hc := Real.rpow_pos_of_pos hw (p-1)
  refine ⟨(le_of_mul_le_mul_right ((hmul q).trans_le h₁) hc),?_⟩
  apply le_of_mul_le_mul_right _ hc
  rw [hmul,mul_assoc]
  rcases le_total (M*w) 1 with h | h
  · have ht := Real.rpow_le_one (mul_pos hM hw).le h (sub_nonneg.mpr hr.le)
    have hpow : (M*w)^(r-2) * (M^(q-r) * (M^(2-q)*w)) = w^(r-1) := by
      rw [Real.mul_rpow hM.le hw.le,←mul_assoc (M^(q-r)),←Real.rpow_add hM,
        mul_mul_mul_comm, ←Real.rpow_add hM, show r-2+(q-r+(2-q))=0 by ring,Real.rpow_zero,
        one_mul, ←Real.rpow_add_one hw.ne', show r-2+1=r-1 by ring]
    calc
      _ = _ := hpow.symm
      _ ≤ M^(q-r)*(M^(2-q)*w) := mul_le_of_le_one_left (by positivity) ht
      _ ≤ _ := mul_le_mul hm h₂ (by positivity) (by norm_num)
  · have ht := Real.one_le_rpow h (sub_nonneg.mpr hq.le)
    calc
      _ ≤ (M*w)^(q-r)*w^(r-1) := le_mul_of_one_le_left (by positivity) ht
      _ = M^(q-r)*w^(q-1) := by
        rw [Real.mul_rpow hM.le hw.le,mul_assoc,← Real.rpow_add hw,
          show q-r+(r-1)=q-1 by ring]
      _ ≤ _ := mul_le_mul hm h₁ (by positivity) (by norm_num)

/-- Simultaneous gain for the two possible regimes of the normalized
equation. The lower-order term controls values below the reciprocal peak. -/
theorem bridge_exponents {n α p r : ℝ} (hN : 0<n) (ha : 0<α) (han : α<n)
    (hp : 2<p) (hr : r=2*n*p/(n+α)) :
    ∃ a : ℝ, n/(n-α)<a ∧ r<p+p/a ∧ ∀ δ : ℝ, 0<δ →
      ∃ η : ℝ, 0<η ∧ ∀ q M w V R : ℝ, r<q → q<p+p/a →
      0<M → M^(q-r)≤2 → 0≤w → w≤1 → 0≤V →
      M^(2-q)*w+w^(q-1)=V*w^(p-1) →
      (w^p≤V^a ∧ (0<R → w^r*R^n≤η → w^p ≤ δ*R^(-α)*V)) := by
  have hm := sub_pos.mpr han
  have hp0 : 0<p := by linarith
  have hb := div_lt_div_of_pos_right (lt_add_of_pos_right n ha) hm
  obtain ⟨a,hna,hab⟩ := exists_between hb
  have ha0 := (div_pos hN hm).trans hna
  have heq : r = p+p/((n+α)/(n-α)) := by
    rw [hr]
    field_simp
    ring
  have hpr : p < r := by rw [heq]; exact lt_add_of_pos_right _ (by positivity)
  have hra : r < p+p/a := heq.trans_lt
    (add_lt_add_right (div_lt_div_of_pos_left hp0 ha0 hab) _)
  refine ⟨a,hna,hra,?_⟩
  intro δ hδ
  let η := (δ/2)^(n/α)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,?_⟩
  intro q M w V R hq hqa hM hscale hw hw1 hV he
  rcases hw.eq_or_lt with hz|hw0
  · rw [←hz,Real.zero_rpow hp0.ne']
    exact ⟨Real.rpow_nonneg hV _,fun hR _ => by positivity⟩
  obtain ⟨h₁,h₂⟩ := bridge_control (hp.trans hpr) hq hM hscale hw0 he
  have hqa' := (lt_div_iff₀ ha0).mp (show q-p<p/a by linarith)
  constructor
  · calc
      _ ≤ w^((q-p)*a) := Real.rpow_le_rpow_of_exponent_ge hw0 hw1 hqa'.le
      _ = (w^(q-p))^a := Real.rpow_mul hw _ _
      _ ≤ V^a := Real.rpow_le_rpow (by positivity) h₁ ha0.le
  intro hR htail
  have ht := Real.rpow_le_rpow (by positivity) htail (div_pos ha hN).le
  have hrs : r*(α/n) = 2*p-r := by
    rw [hr]; field_simp; ring
  unfold η at ht
  rw [Real.mul_rpow (by positivity : 0 ≤ w^r) (by positivity : 0 ≤ R^n),
    ← Real.rpow_mul hw,← Real.rpow_mul hR.le, ← Real.rpow_mul (by positivity : 0 ≤ δ/2),
    show (n/α)*(α/n)=1 by field_simp,Real.rpow_one,hrs,
    show n*(α/n)=α by field_simp] at ht
  rw [Real.rpow_neg hR.le,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = w^(r-p)*(w^(2*p-r)*R^α) := by
      rw [←mul_assoc,←Real.rpow_add hw0,show r-p+(2*p-r)=p by ring]
    _ ≤ (2*V)*(δ/2) := mul_le_mul h₂ ht (by positivity) (by positivity)
    _ = _ := by ring

end TF022B
end

section
open MeasureTheory MeasureTheory.Measure TfcTf000 Filter Topology Set Metric
namespace TF022B

/-- Compare every late profile with one fixed compactly supported member.
A ball at half the radius then tests their difference without a loss at
the critical decay exponent. -/
theorem radial_tight {N : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {w : ℕ → Profile N} {g : Profile N}
    (hn : ∀ j x, 0 ≤ w j x)
    (hm : ∀ j, ∀ x y : Space N, ‖x‖ ≤ ‖y‖ → w j y ≤ w j x)
    (hs : ∀ j, ∃ B : ℝ, ∀ x, B ≤ ‖x‖ → w j x = 0)
    (hl : Tendsto (fun j => eLpNorm (fun x => w j x-g x)
      (ENNReal.ofReal r) volume) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ j in atTop, ∀ x : Space N, T ≤ ‖x‖ →
      w j x ^ r * ‖x‖ ^ (N:ℝ) ≤ η := by
  let P := ENNReal.ofReal r
  have hr' : 0 < r := by linarith
  have hP : 1 ≤ P := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  let A := volume.real (ball (0 : Space N) 1)
  have ha : 0 < A := ENNReal.toReal_pos
    (ne_of_gt (measure_ball_pos volume _ (by norm_num : (0:ℝ)<1))) measure_ball_lt_top.ne
  let d := (η*A/4^N)^r⁻¹
  have hd : 0 < d := by unfold d; positivity
  have ht : ∀ᶠ j in atTop, eLpNorm (w j - g) P volume ≤ ENNReal.ofReal (d/2) :=
    (hl.eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hd))).mono fun _ h => h.le
  obtain ⟨k,hk⟩ := ht.exists
  obtain ⟨B,hB⟩ := hs k
  refine ⟨max 1 (4*B),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [ht] with j hj
  intro x hx
  have hR : 0 < ‖x‖ := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
  let D := ball ((1/2:ℝ) • x) (‖x‖/4)
  have hDm : MeasurableSet D := measurableSet_ball
  have hcmp : ∀ y, ‖(D.indicator (fun _ : Space N => w j x)) y‖ ≤ ‖(w j - w k) y‖ := by
    intro y
    by_cases hy : y ∈ D
    · have hb : ‖y - (1/2:ℝ) • x‖ < ‖x‖ / 4 := by simpa [D,dist_eq_norm] using hy
      have hn' := abs_le.mp (abs_norm_sub_norm_le y ((1/2:ℝ) • x))
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hn'
      have hyB : B ≤ ‖y‖ := by linarith [(le_max_right _ _).trans hx]
      rw [indicator_of_mem hy,Pi.sub_apply,hB _ hyB,sub_zero,
        Real.norm_of_nonneg (hn j x),Real.norm_of_nonneg (hn j y)]
      exact hm j y x (by linarith)
    · rw [indicator_of_notMem hy, norm_zero]
      exact norm_nonneg _
  have hc : eLpNorm (D.indicator (fun _ : Space N => w j x)) P volume ≤ ENNReal.ofReal d := by
    refine (eLpNorm_mono (aestronglyMeasurable_const.indicator hDm) hcmp).trans ?_
    rw [← sub_add_sub_cancel (w j) g (w k)]
    refine (eLpNorm_add_le hP).trans ?_
    rw [eLpNorm_sub_comm g]
    exact (add_le_add hj hk).trans_eq (by rw [← ENNReal.ofReal_add (half_pos hd).le
      (half_pos hd).le, add_halves])
  rw [eLpNorm_indicator_const hDm.nullMeasurableSet (ne_of_gt (zero_lt_one.trans_le hP))
    ENNReal.ofReal_ne_top] at hc
  have ht' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eNorm, Real.norm_of_nonneg (hn j x),
    ENNReal.toReal_ofReal hd.le, show P.toReal = r from ENNReal.toReal_ofReal hr'.le,
    one_div] at ht'
  have hb : (volume D).toReal = (‖x‖/4)^N * A := by
    unfold D
    rw [addHaar_ball_of_pos _ _ (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace, Fintype.card_fin]
    rfl
  rw [hb] at ht'
  have he := Real.rpow_le_rpow (mul_nonneg (hn j x) (Real.rpow_nonneg (by positivity) _)) ht' hr'.le
  unfold d at he
  rw [Real.mul_rpow (hn j x) (by positivity), Real.rpow_inv_rpow (by positivity) hr'.ne',
    Real.rpow_inv_rpow (by positivity) hr'.ne',div_pow] at he
  rw [Real.rpow_natCast]
  apply le_of_mul_le_mul_right _ ha
  have hp4 : 0 < (4:ℝ)^N := by positivity
  exact (div_le_div_iff_of_pos_right hp4).mp (by convert he using 1; ring)

end TF022B
end

section
open MeasureTheory Filter TfcTf000 HardCap
open scoped Topology

namespace TF022B

/-- Convolution against a power envelope, with an arbitrary nonnegative
coefficient. The bound is uniform in the support radius. -/
theorem weighted_riesz {N : ℕ} (hN : 1 ≤ N) {α s : ℝ}
    (ha : 0 < α) (hs : 0 < s) (hsN : s < (N:ℝ)-α) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (ρ : Profile N) (C : ℝ), 0 ≤ C →
      (∀ᵐ y ∂lebesgue N, ρ y * ‖y‖^(α+s) ≤ C) →
      ∀ x : Space N, x ≠ 0 →
        (∫ y, rieszKernel N α (x-y) * ρ y ∂lebesgue N) ≤ B*C*‖x‖^(-s) := by
  let k := (N:ℝ)-α
  let d := α+s
  have hk : 0<k := hs.trans hsN
  have hd : 0<d := add_pos ha hs
  have hkN : k<(N:ℝ) := sub_lt_self _ ha
  have hdN : d<(N:ℝ) := by unfold d; linarith
  have ht : (N:ℝ)<k+d := by unfold k d; linarith
  have han : α < N := by linarith
  have hc := (rieszConstant_pos ha han).le
  let B := max 1 (rieszConstant N α * massMajorant N k d)
  have hb : 1 ≤ B := le_max_left _ _
  refine ⟨B,hb,?_⟩
  intro ρ C hC he x hx
  obtain ⟨hi,hbnd⟩ := scaled_row_integral hN hk hd hkN hdN ht hx
  by_cases hint : Integrable (fun y => rieszKernel N α (x-y) * ρ y) (lebesgue N)
  · calc
      _ ≤ ∫ y, rieszConstant N α * C * powerRow k d x y ∂lebesgue N := by
        apply integral_mono_ae hint (hi.const_mul _)
        let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
        have hnz : ∀ᵐ y ∂lebesgue N, y≠(0:Space N) := volume.ae_ne _
        filter_upwards [he,hnz] with y hy hy0
        have hyy := norm_pos_iff.mpr hy0
        have hyr : ρ y ≤ C * ‖y‖^(-d) := by
          rw [Real.rpow_neg hyy.le, ← div_eq_mul_inv]
          exact (le_div_iff₀ (Real.rpow_pos_of_pos hyy d)).mpr hy
        rw [rieszKernel_eq_norm_rpow han,show α-(N:ℝ) = -k by unfold k; ring]
        exact (mul_le_mul_of_nonneg_left hyr
          (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq (by unfold powerRow; ring)
      _ ≤ rieszConstant N α * C * (‖x‖^((N:ℝ)-k-d) * massMajorant N k d) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hbnd (mul_nonneg hc hC)
      _ = rieszConstant N α * massMajorant N k d * C * ‖x‖^(-s) := by
        rw [show (N:ℝ)-k-d = -s by unfold k d; ring]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) hC) (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [integral_undef hint]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans hb) hC) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Any a priori finite power envelope can be made uniform by repeatedly
halving the exterior coefficient while keeping the same interior cap. -/
theorem absorb_riesz {N : ℕ} (hN : 1 ≤ N) {α s : ℝ}
    (ha : 0 < α) (hs : 0 < s) (hsN : s < (N:ℝ)-α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 0 < T → ∃ D : ℝ, 1 ≤ D ∧
      ∀ (ρ V : Profile N),
      (∀ x, V x = ∫ y, rieszKernel N α (x-y) * ρ y ∂lebesgue N) →
      (∀ᵐ y ∂lebesgue N, ρ y ≤ 1) →
      (∃ R : ℝ, ∀ y, R ≤ ‖y‖ → ρ y=0) →
      (∀ᵐ y ∂lebesgue N, T ≤ ‖y‖ → ρ y ≤ δ * ‖y‖^(-α) * V y) →
      ∀ x : Space N, x ≠ 0 → V x ≤ D * ‖x‖^(-s) := by
  obtain ⟨B,hB,hw⟩ := weighted_riesz hN ha hs hsN
  have hB' : 0 < B := by linarith
  let δ := 1/(2*B)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro T hT
  let d := α+s
  let L := T^d
  have hd : 0 < d := add_pos ha hs
  have hL : 0 < L := Real.rpow_pos_of_pos hT _
  refine ⟨B*(L+1),one_le_mul_of_one_le_of_one_le hB (by linarith),?_⟩
  intro ρ V hV hcap hsup hout
  obtain ⟨R,hR⟩ := hsup
  let Z := (max R 1)^d
  have hZ : 0 < Z := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  let U := fun i : ℕ => L + Z * (1/2:ℝ)^i
  have hU (i : ℕ) : 0 ≤ U i := by unfold U; positivity
  have hi (i : ℕ) : ∀ᵐ y ∂lebesgue N, ρ y * ‖y‖^d ≤ U i := by
    induction i with
    | zero =>
      filter_upwards [hcap] with y hy
      by_cases hr : R ≤ ‖y‖
      · rw [hR y hr,zero_mul]
        exact hU _
      have ht := mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg (norm_nonneg y) d)
      rw [one_mul] at ht
      have hk : ‖y‖^d ≤ Z := Real.rpow_le_rpow (norm_nonneg y)
        ((lt_of_not_ge hr).le.trans (le_max_left _ _)) hd.le
      simp only [U,pow_zero,mul_one]
      linarith
    | succ i ih =>
      filter_upwards [hcap,hout] with y hy hoy
      by_cases hr : T ≤ ‖y‖
      · have hpos := hT.trans_le hr
        have hf : V y ≤ B * U i * ‖y‖^(-s) := by
          rw [hV]
          exact hw ρ _ (hU i) ih y (norm_pos_iff.mp hpos)
        calc
          _ ≤ δ * ‖y‖^(-α) * (B*U i*‖y‖^(-s)) * ‖y‖^d :=
            mul_le_mul_of_nonneg_right ((hoy hr).trans (mul_le_mul_of_nonneg_left hf
              (by positivity))) (by positivity)
          _ = U i / 2 := by
            have he : ‖y‖^(-α) * ‖y‖^(-s) * ‖y‖^d = 1 := by
              rw [←Real.rpow_add hpos,←Real.rpow_add hpos,
                show -α + -s + d = 0 by unfold d; ring, Real.rpow_zero]
            calc
              _ = δ*B*U i*(‖y‖^(-α)*‖y‖^(-s)*‖y‖^d) := by ring
              _ = _ := by rw [he]; unfold δ; field_simp
          _ ≤ U (i+1) := by unfold U; rw [pow_succ]; linarith
      · have hlt : ‖y‖ ≤ T := (lt_of_not_ge hr).le
        have ht := mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg (norm_nonneg y) d)
        rw [one_mul] at ht
        have hk : ‖y‖^d ≤ L := Real.rpow_le_rpow (norm_nonneg y) hlt hd.le
        exact (ht.trans hk).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨i,hi'⟩ := exists_pow_lt_of_lt_one (show 0 < Z⁻¹ by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  have hsmall : Z * (1/2:ℝ)^i ≤ 1 := by
    rw [mul_comm]
    rw [←one_div] at hi'
    exact ((lt_div_iff₀ hZ).mp hi').le
  intro x hx
  rw [hV]
  exact (hw ρ _ (hU i) (hi i) x hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hsmall) hB'.le) (Real.rpow_nonneg (norm_nonneg _) _))

/-- Uniform integrable pointwise envelope for the normalized densities.
Only the small exterior coefficient is needed from the critical norm. -/
theorem boosted_density_ae {N : ℕ} (hN : 1 ≤ N) {α a : ℝ}
    (ha : 0 < α) (han : α < N) (ha' : (N:ℝ)/((N:ℝ)-α) < a) :
    ∃ β δ : ℝ, (N:ℝ) < β ∧ 0 < δ ∧ ∀ T : ℝ, 0 < T → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (ρ V : Profile N),
      (∀ x, V x = ∫ y, rieszKernel N α (x-y) * ρ y ∂lebesgue N) →
      (∀ y, 0 ≤ ρ y ∧ ρ y ≤ 1) →
      (∃ R : ℝ, ∀ y, R ≤ ‖y‖ → ρ y=0) →
      (∀ᵐ y ∂lebesgue N, T ≤ ‖y‖ → ρ y ≤ δ * ‖y‖^(-α) * V y) →
      (∀ᵐ y ∂lebesgue N, ρ y ≤ (V y)^a) →
      (∀ x y, ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x) →
      ∀ x : Space N, ρ x ≤ C * (1 + ‖x‖)^(-β) := by
  have hm := sub_pos.mpr han
  have hn := ha.trans han
  have ha0 : 0 < a := (div_pos hn hm).trans ha'
  have hgap : (N:ℝ)/a < (N:ℝ)-α := by
    rw [div_lt_iff₀ ha0,mul_comm]
    exact (div_lt_iff₀ hm).mp ha'
  obtain ⟨s,hsa,hsN⟩ := exists_between hgap
  have hs := (div_pos hn ha0).trans hsa
  let β := s*a
  have hb : (N:ℝ) < β := (div_lt_iff₀ ha0).mp hsa
  have hb0 := hn.trans hb
  obtain ⟨δ,hδ,habs⟩ := absorb_riesz hN ha hs hsN
  refine ⟨β,δ,hb,hδ,?_⟩
  intro T hT
  obtain ⟨D,hD,hpot⟩ := habs T hT
  have hD0 := zero_lt_one.trans_le hD
  have hD' := Real.one_le_rpow hD ha0.le
  have h2 := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 4) hb0.le
  refine ⟨D^a * 4^β,one_le_mul_of_one_le_of_one_le hD' h2,?_⟩
  intro ρ V hV hcap hsup hout hpow hanti x
  have hr : 0 < 1 + ‖x‖ := by positivity
  rw [Real.rpow_neg hr.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hr β)]
  by_cases hx : ‖x‖ ≤ 1
  · refine mul_le_mul ((hcap x).2.trans hD') ?_ (by positivity) (by positivity)
    exact Real.rpow_le_rpow hr.le (by linarith) hb0.le
  have hx0 := zero_lt_one.trans (lt_of_not_ge hx)
  have hopen : IsOpen {z : Space N | ‖x‖/2 < ‖z‖ ∧ ‖z‖ < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hne : {z : Space N | ‖x‖/2 < ‖z‖ ∧ ‖z‖ < ‖x‖}.Nonempty := by
    refine ⟨(3/4 : ℝ) • x,?_⟩
    simp only [Set.mem_ofPred_eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 3/4)]
    constructor <;> linarith
  obtain ⟨y,hy,hy₁,hy₂⟩ := ((volume : Measure (Space N)).dense_of_ae hpow).exists_mem_open hopen hne
  have hy0 : 0 < ‖y‖ := by linarith
  have hv0 : 0 ≤ V y := by
    rw [hV]
    exact integral_nonneg fun z => mul_nonneg (rieszKernel_nonneg ha han _) (hcap z).1
  have hf := hpot ρ V hV (ae_of_all _ (fun z => (hcap z).2)) hsup hout y (norm_pos_iff.mp hy0)
  have hbnd := ((hanti y x hy₂.le).trans hy).trans (Real.rpow_le_rpow hv0 hf ha0.le)
  rw [Real.mul_rpow hD0.le (Real.rpow_nonneg hy0.le (-s)),←Real.rpow_mul hy0.le,neg_mul] at hbnd
  have hc : 1 + ‖x‖ ≤ 4 * ‖y‖ := by linarith
  refine (mul_le_mul hbnd (Real.rpow_le_rpow hr.le hc hb0.le)
    (by positivity) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hy0.le]
  change D^a * ‖y‖^(-β) * (4^β * ‖y‖^β) = _
  rw [Real.rpow_neg hy0.le]
  have hnz : ‖y‖^β ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
  field_simp

end TF022B
end

section
open TfcTf000 MeasureTheory Filter Topology
namespace TF022B

theorem profile_envelope {N : ℕ} {α p r : ℝ} {q M : ℕ → ℝ}
    {w V : ℕ → Profile N} {w₀ : Profile N}
    (hn : 1 ≤ N) (ha : 0 < α) (han : α < (N:ℝ)) (hp : 2 < p)
    (hr : r = 2*(N:ℝ)*p/(N+α))
    (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ j, r < q j)
    (hm : ∀ j, 0 < M j)
    (hlog : Tendsto (fun j => (q j-r)*Real.log (M j)) atTop (𝓝 0))
    (hcap : ∀ j x, 0 ≤ w j x ∧ w j x ≤ 1)
    (hmono : ∀ j, ∀ x y : Space N, ‖x‖ ≤ ‖y‖ → w j y ≤ w j x)
    (hs : ∀ j, ∃ B : ℝ, ∀ x, B ≤ ‖x‖ → w j x = 0)
    (hl : Tendsto (fun j => eLpNorm (fun x => w j x-w₀ x) (ENNReal.ofReal r) volume)
      atTop (𝓝 0))
    (hv : ∀ j x, V j x = ∫ y, rieszKernel N α (x-y)*(w j y)^p ∂lebesgue N)
    (he : ∀ j, ∀ᵐ x ∂lebesgue N,
      M j^(2-q j)*w j x+(w j x)^(q j-1) = V j x*(w j x)^(p-1)) :
    ∃ β C : ℝ, (N:ℝ) < β ∧ 0 < C ∧ ∀ᶠ j in atTop, ∀ x,
      (w j x)^p ≤ C*(1+‖x‖)^(-β) := by
  have hn' := ha.trans han
  have hp' : 0 < p := by linarith
  have hr' : 1 ≤ r := by
    rw [hr, le_div_iff₀ (by positivity)]
    nlinarith
  have ht : Tendsto (fun j => (M j)^(q j-r)) atTop (𝓝 1) := by
    have hh := hlog.rexp
    rw [Real.exp_zero] at hh
    exact hh.congr fun j => by rw [Real.rpow_def_of_pos (hm j),mul_comm]
  obtain ⟨a,ha',hup,hstep⟩ := bridge_exponents hn' ha han hp hr
  obtain ⟨β,δ,hβ,hδ,hd⟩ := boosted_density_ae hn ha han ha'
  obtain ⟨η,hη,hcoef⟩ := hstep δ hδ
  obtain ⟨T,hT,htail⟩ := radial_tight hr' (fun j x => (hcap j x).1) hmono hs hl hη
  obtain ⟨C,hC,hpow⟩ := hd T hT
  refine ⟨β,C,hβ,zero_lt_one.trans_le hC,?_⟩
  filter_upwards [htail, hq.eventually_lt_const hup, ht.eventually_lt_const
    (by norm_num : (1:ℝ)<2)] with j htailj hqj htj
  have hnn x := Real.rpow_nonneg (hcap j x).1 p
  have hvp (x) : 0 ≤ V j x := by
    rw [hv]
    exact integral_nonneg fun y => mul_nonneg (rieszKernel_nonneg ha han _) (hnn y)
  have hb : ∀ᵐ x ∂lebesgue N, (w j x)^p ≤ (V j x)^a ∧
      (T ≤ ‖x‖ → (w j x)^p ≤ δ * ‖x‖^(-α) * V j x) := by
    filter_upwards [he j] with x hx
    have h := hcoef (q j) (M j) (w j x) (V j x) ‖x‖ (hqr j) hqj
      (hm j) htj.le (hcap j x).1 (hcap j x).2 (hvp x) hx
    exact ⟨h.1,fun htx => h.2 (hT.trans_le htx) (htailj x htx)⟩
  refine hpow (fun x => w j x ^ p) (V j) (hv j)
    (fun x => ⟨hnn x,Real.rpow_le_one (hcap j x).1 (hcap j x).2 hp'.le⟩) ?_
    (hb.mono fun _ h => h.2) (hb.mono fun _ h => h.1)
    (fun x y hxy => Real.rpow_le_rpow (hcap j y).1 (hmono j x y hxy) hp'.le)
  obtain ⟨B,hB⟩ := hs j
  exact ⟨B,fun y hy => by rw [hB y hy,Real.zero_rpow hp'.ne']⟩

end TF022B
end

noncomputable section
open Filter Set MeasureTheory Metric Topology Bornology
namespace TF022B

private abbrev FarSpace (N : ℕ) := EuclideanSpace ℝ (Fin N)
variable {N : ℕ} {m β C : ℝ}

private def farNear (m : ℝ) (z : FarSpace N) : ℝ :=
  (ball 0 (1/2:ℝ)).indicator (fun w => ‖w‖ ^ (-m)) z

private def farOuter (m : ℝ) (z : FarSpace N) : ℝ :=
  if ‖z‖ < 1/2 then 0 else ‖z‖ ^ (-m)

private theorem farNear_int (hn : 1 ≤ N) (hmN : m < (N : ℝ)) :
    Integrable (farNear m : FarSpace N → ℝ) volume := by
  apply (integrable_indicator_iff measurableSet_ball).2
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := m)
  · simpa only [FarSpace, finrank_euclideanSpace_fin] using hmN
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · simpa only [FarSpace, finrank_euclideanSpace_fin] using hn

private theorem farOuter_bounds (hm : 0 < m) (z : FarSpace N) :
    0 ≤ farOuter m z ∧ farOuter m z ≤ (1/2 : ℝ)^(-m) := by
  unfold farOuter
  split
  · exact ⟨le_rfl, by positivity⟩
  · rename_i h
    exact ⟨by positivity, Real.rpow_le_rpow_of_nonpos (by norm_num) (not_lt.mp h) (by linarith)⟩

private theorem farWeight_int (hβ : (N:ℝ) < β) :
    Integrable (fun y : FarSpace N => (1+‖y‖)^(-β)) volume :=
  integrable_one_add_norm (by simpa only [FarSpace, finrank_euclideanSpace_fin] using hβ)


private theorem far_ratio (y : FarSpace N) :
    Tendsto (fun x => ‖‖x‖⁻¹ • (x-y)‖) (cobounded (FarSpace N)) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := ‖y‖)).div_atTop tendsto_norm_cobounded_atTop)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with x hx
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx.le),
    inv_mul_eq_div, div_sub_one hx.ne', abs_div, abs_of_pos hx]
  exact div_le_div_of_nonneg_right
    ((abs_norm_sub_norm_le (x-y) x).trans_eq (by simp)) hx.le

private def farErr (m β : ℝ) (x y : FarSpace N) :=
  |farOuter m (‖x‖⁻¹ • (x-y)) - 1| * (1+‖y‖)^(-β)

private theorem farErr_meas (m β : ℝ) (x : FarSpace N) :
    AEStronglyMeasurable (farErr m β x) volume := by
  unfold farErr farOuter
  apply Measurable.aestronglyMeasurable
  apply Measurable.mul _ (by fun_prop)
  apply continuous_abs.measurable.comp
  apply Measurable.sub _ measurable_const
  apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    measurable_const (by fun_prop)

private theorem farErr_dom (hm : 0 < m) (β : ℝ) (x y : FarSpace N) :
    ‖farErr m β x y‖ ≤ ((1/2:ℝ)^(-m)+1) * (1+‖y‖)^(-β) := by
  obtain ⟨h,h'⟩ := farOuter_bounds hm (‖x‖⁻¹ • (x-y))
  unfold farErr
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)

private theorem farErr_lim (hm : 0 < m) (hβ : (N:ℝ) < β) :
    Tendsto (fun x : FarSpace N => ∫ y, farErr m β x y) (cobounded _) (𝓝 0) := by
  have h : Tendsto (fun x : FarSpace N => ∫ y, farErr m β x y)
      (cobounded _) (𝓝 (∫ _ : FarSpace N, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => ((1/2:ℝ)^(-m)+1) * (1+‖y‖)^(-β)) (.of_forall (farErr_meas m β))
      (.of_forall fun x => .of_forall (farErr_dom hm β x))
      ((farWeight_int hβ).const_mul _) ?_
    filter_upwards with y
    have hl := ((far_ratio y).rpow_const (p := -m) (Or.inl one_ne_zero))
    have ht := ((hl.sub (tendsto_const_nhds (x := (1:ℝ)))).abs).mul_const ((1+‖y‖)^(-β))
    simp only [Real.one_rpow, sub_self, abs_zero, zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [(far_ratio y).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with x hx
    simp only [farErr, farOuter, ite_eq_right (not_lt.mpr (le_of_lt hx))]
  simpa using h


private theorem far_near_eq (m : ℝ) (z : FarSpace N) :
    0 ≤ farNear m z ∧ ‖z‖^(-m) = farNear m z + farOuter m z := by
  simp only [farNear, farOuter, Set.indicator, Metric.mem_ball, dist_zero_right]
  split <;> simp [Real.rpow_nonneg (norm_nonneg _) (-m)]

private theorem far_point (m : ℝ) (hβ : (N:ℝ) < β) (hC : 0 ≤ C)
    {x y : FarSpace N} (hx : 0 < ‖x‖) {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ C * (1+‖y‖)^(-β)) :
    |‖x‖^m * (‖x-y‖^(-m) * r) - r| ≤
      C * farErr m β x y +
      C * (‖x‖/2)^(-β) * farNear m (‖x‖⁻¹ • (x-y)) := by
  let z := ‖x‖⁻¹ • (x-y)
  have hz : ‖z‖ = ‖x‖⁻¹ * ‖x-y‖ := by
    rw [show ‖z‖ = _ from norm_smul ‖x‖⁻¹ (x-y), Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hx.le)]
  have he : ‖z‖^(-m) = ‖x‖^m * ‖x-y‖^(-m) := by
    rw [hz, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hx.le,
      Real.rpow_neg hx.le, inv_inv]
  have hs : farNear m z * r ≤ C * (‖x‖/2)^(-β) * farNear m z := by
    by_cases hu : ‖z‖ < 1/2
    · rw [hz, inv_mul_eq_div, div_lt_iff₀ hx] at hu
      have hh : ‖x‖ / 2 ≤ 1 + ‖y‖ := by linarith [norm_sub_norm_le x y]
      rw [mul_comm (farNear m z)]
      exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hh
          (by linarith [show (0:ℝ) ≤ N by positivity])) hC)) (far_near_eq m z).1
    · have hzz : farNear m z = 0 := by
        simp only [farNear,Set.indicator,Metric.mem_ball,dist_zero_right,ite_eq_right hu]
      rw [hzz,zero_mul,mul_zero]
  rw [← mul_assoc, ← he, (far_near_eq m z).2,
    show (farNear m z + farOuter m z) * r - r = (farOuter m z - 1) * r + farNear m z * r by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by unfold farErr z; ring)
  · rwa [abs_of_nonneg (mul_nonneg (far_near_eq m z).1 h0)]


private theorem far_rho_int (hβ : (N:ℝ) < β) {ρ : FarSpace N → ℝ}
    (hρ : AEStronglyMeasurable ρ volume) (h0 : ∀ y, 0 ≤ ρ y)
    (hr : ∀ y, ρ y ≤ C * (1+‖y‖)^(-β)) : Integrable ρ volume := by
  apply ((farWeight_int hβ).const_mul C).mono' hρ
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 y)]
  exact hr y

private theorem far_local_bound (hn : 1 ≤ N) (hm : 0 < m) (hmN : m < (N:ℝ))
    (hβ : (N:ℝ) < β) (hC : 0 ≤ C) {ρ : FarSpace N → ℝ}
    (hρ : AEStronglyMeasurable ρ volume) (h0 : ∀ y, 0 ≤ ρ y)
    (hr : ∀ y, ρ y ≤ C * (1+‖y‖)^(-β)) (x : FarSpace N) :
    Integrable (fun y => ‖x-y‖^(-m) * ρ y) volume ∧
    (∫ y, ‖x-y‖^(-m) * ρ y) ≤
      C * (∫ y : FarSpace N, farNear m y) +
      (1/2:ℝ)^(-m) * (∫ y, ρ y) := by
  have hi := ((farNear_int hn hmN).comp_sub_left x).const_mul C
  have hj := (far_rho_int hβ hρ h0 hr).const_mul ((1/2:ℝ)^(-m))
  have hb (y : FarSpace N) :
      ‖x-y‖^(-m) * ρ y ≤ C * farNear m (x-y) + (1/2:ℝ)^(-m) * ρ y := by
    have hl : ρ y ≤ C := (hr y).trans (mul_le_of_le_one_right hC
      (Real.rpow_le_one_of_one_le_of_nonpos (by simp)
        (by linarith [show (0:ℝ) ≤ N by positivity])))
    rw [(far_near_eq m (x-y)).2,add_mul,mul_comm (farNear m (x-y))]
    exact add_le_add (mul_le_mul_of_nonneg_right hl (far_near_eq m _).1)
      (mul_le_mul_of_nonneg_right (farOuter_bounds hm _).2 (h0 y))
  have ha : Integrable (fun y => ‖x-y‖^(-m) * ρ y) volume := by
    refine (hi.add hj).mono' (AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop)) hρ) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (h0 y))]
    exact hb y
  refine ⟨ha, (integral_mono ha (hi.add hj) hb).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hj, integral_const_mul, integral_const_mul, integral_sub_left_eq_self]


private def farBound (m β C : ℝ) (x : FarSpace N) :=
  C * (∫ y, farErr m β x y) +
  C * (1/2:ℝ)^(-β) * ‖x‖^(-(β-N)) * (∫ z : FarSpace N, farNear m z)

private theorem farBound_lim (hm : 0 < m) (hβ : (N:ℝ) < β) (C : ℝ) :
    Tendsto (farBound (N:=N) m β C) (cobounded _) (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).comp
    (tendsto_norm_cobounded_atTop (E := FarSpace N))
  have h' := ((farErr_lim hm hβ).const_mul C).add
    ((h.const_mul (C * (1/2:ℝ)^(-β))).mul_const (∫ z : FarSpace N, farNear m z))
  simpa only [Function.comp_def, mul_zero, zero_mul, zero_add] using! h'

private theorem farBound_est (hn : 1 ≤ N) (hm : 0 < m) (hmN : m < (N:ℝ))
    (hβ : (N:ℝ) < β) (hC : 0 ≤ C) {ρ : FarSpace N → ℝ}
    (hρ : AEStronglyMeasurable ρ volume) (h0 : ∀ y, 0 ≤ ρ y)
    (hr : ∀ y, ρ y ≤ C * (1+‖y‖)^(-β)) {x : FarSpace N} (hx : 0 < ‖x‖) :
    |‖x‖^m * (∫ y, ‖x-y‖^(-m) * ρ y) - (∫ y, ρ y)| ≤ farBound m β C x := by
  have hi := (far_local_bound hn hm hmN hβ hC hρ h0 hr x).1.const_mul (‖x‖^m)
  have hρi := far_rho_int hβ hρ h0 hr
  have he : Integrable (farErr m β x) volume :=
    ((farWeight_int hβ).const_mul _).mono' (farErr_meas m β x)
      (.of_forall (farErr_dom hm β x))
  have h1 := he.const_mul C
  have h2 := (((integrable_comp_smul_iff volume
    (farNear m : FarSpace N → ℝ) (inv_ne_zero hx.ne')).2
      (farNear_int hn hmN)).comp_sub_left x).const_mul (C * (‖x‖/2)^(-β))
  rw [← integral_const_mul, ← integral_sub hi hρi]
  refine (abs_integral_le_integral_abs).trans
    ((integral_mono (hi.sub hρi).abs (h1.add h2)
      (fun y => far_point m hβ hC hx (h0 y) (hr y))).trans_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_sub_left_eq_self (fun t : FarSpace N => farNear m (‖x‖⁻¹ • t)) volume x,
    Measure.integral_comp_inv_smul_of_nonneg volume (farNear m) hx.le,
    smul_eq_mul,finrank_euclideanSpace_fin]
  unfold farBound
  rw [show ‖x‖/2 = (1/2:ℝ) * ‖x‖ by ring, Real.mul_rpow (by norm_num) hx.le,
    show -(β-(N:ℝ)) = -β + N by ring, Real.rpow_add hx, Real.rpow_natCast]
  ring


private theorem far_scaling (hm : 0 < m) (c : ℝ) (ρ : FarSpace N → ℝ) (x : FarSpace N) :
    (∫ y, (if x-y=0 then 0 else c*‖x-y‖^(-m))*ρ y) = c * (∫ y, ‖x-y‖^(-m)*ρ y) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  split
  · rename_i h
    rw [h,norm_zero,Real.zero_rpow (by linarith : -m ≠ 0)]
    ring
  · ring

/-- Uniform far-field expansion for all measurable densities with a common
integrable power envelope. -/
theorem far_uniform (hn : 1 ≤ N) (hm : 0 < m) (hmN : m < (N:ℝ))
    (hβ : (N:ℝ) < β) (hC : 0 ≤ C) (c : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
      ∀ ρ : EuclideanSpace ℝ (Fin N) → ℝ, AEStronglyMeasurable ρ volume →
      (∀ y, 0 ≤ ρ y) → (∀ y, ρ y ≤ C * (1+‖y‖)^(-β)) →
      ∀ x : EuclideanSpace ℝ (Fin N), T ≤ ‖x‖ →
        |‖x‖^m * (∫ y, (if x-y=0 then 0 else c*‖x-y‖^(-m))*ρ y) - c*(∫ y, ρ y)| < ε := by
  intro ε he
  have ht := (farBound_lim hm hβ C).const_mul |c|
  rw [mul_zero] at ht
  obtain ⟨T,_,hT⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp
    (ht.eventually (gt_mem_nhds he))
  refine ⟨max 1 T, by positivity, ?_⟩
  intro ρ hρ h0 hr x hx
  obtain ⟨h1,h2⟩ := max_le_iff.mp hx
  have hp : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one h1
  rw [far_scaling hm c ρ x, mul_left_comm, ← mul_sub, abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (farBound_est hn hm hmN hβ hC
    hρ h0 hr hp) (abs_nonneg c)) (hT h2)


/-- A global estimate at the full decay exponent follows by combining the
uniform expansion with a fixed-scale local bound. -/
theorem far_decay (hn : 1 ≤ N) (hm : 0 < m) (hmN : m < (N:ℝ))
    (hβ : (N:ℝ) < β) (hC : 0 ≤ C) (c : ℝ) (hc : 0 ≤ c) :
    ∃ B : ℝ, 0 < B ∧
      ∀ ρ : EuclideanSpace ℝ (Fin N) → ℝ, AEStronglyMeasurable ρ volume →
      (∀ y, 0 ≤ ρ y) → (∀ y, ρ y ≤ C * (1+‖y‖)^(-β)) →
      ∀ x : EuclideanSpace ℝ (Fin N),
        (∫ y, (if x-y=0 then 0 else c*‖x-y‖^(-m))*ρ y) ≤ B*(1+‖x‖)^(-m) := by
  obtain ⟨T,hT,hE⟩ := far_uniform hn hm hmN hβ hC c 1 one_pos
  let M := C * (∫ y : FarSpace N, (1+‖y‖)^(-β))
  let A := c * (C * (∫ y : FarSpace N, farNear m y) + (1/2:ℝ)^(-m) * M)
  let B := max 1 (max ((1+max 1 T)^m * A) ((2:ℝ)^m * (1+c*M)))
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro ρ hρ h0 hr x
  let V := (∫ y, (if x-y=0 then 0 else c*‖x-y‖^(-m))*ρ y)
  have hV : 0 ≤ V := by
    apply integral_nonneg
    intro y
    exact mul_nonneg (by split <;> positivity) (h0 y)
  have hM : (∫ y, ρ y) ≤ M := by
    unfold M
    rw [← integral_const_mul]
    exact integral_mono (far_rho_int hβ hρ h0 hr) ((farWeight_int hβ).const_mul C) hr
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  change (1+‖x‖)^m * V ≤ B
  refine (le_trans ?_ (le_max_right (1:ℝ) _))
  rcases le_total ‖x‖ (max 1 T) with hx|hx
  · apply le_max_of_le_left
    have hA : V ≤ A := by
      unfold V A
      rw [far_scaling hm c ρ x]
      refine mul_le_mul_of_nonneg_left
        ((far_local_bound hn hm hmN hβ hC hρ h0 hr x).2.trans ?_) hc
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hM (by positivity))
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by linarith) hm.le)
      hA hV (by positivity)
  · apply le_max_of_le_right
    obtain ⟨h1,h2⟩ := max_le_iff.mp hx
    have ht : ‖x‖^m * V ≤ 1+c*M := by
      have h := (abs_lt.mp (hE _ hρ h0 hr x h2)).2
      exact (sub_lt_iff_lt_add.mp h).le.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM hc))
    have hd : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hd hm.le) hV).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by positivity)

end TF022B
end

section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace TF022B

theorem decay_le_bracket {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 < β) :
    (1+r)^(-β) ≤ (1+r^2)^(-β/2) := by
  have h : ((1+r)^2)^(-β/2) = (1+r)^(-β) := by
    rw [←Real.rpow_natCast_mul (by positivity : 0 ≤ 1+r), Nat.cast_ofNat]
    congr 1
    ring
  rw [←h]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)

theorem strong_one_of_power {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    {ρ : ℕ → X → ℝ} {ρ₀ : X → ℝ} {C β : ℝ}
    (hβ : (Module.finrank ℝ X : ℝ) < β)
    (hmeas : ∀ j, AEStronglyMeasurable (ρ j) μ)
    (hpt : ∀ x, Tendsto (fun j => ρ j x) atTop (𝓝 (ρ₀ x)))
    (hdom : ∀ᶠ j in atTop, ∀ x, 0 ≤ ρ j x ∧ ρ j x ≤ C*(1+‖x‖)^(-β)) :
    Tendsto (fun j => eLpNorm (fun x => ρ j x - ρ₀ x) (ENNReal.ofReal 1) μ)
      atTop (𝓝 0) := by
  let b := fun x : X => C*(1+‖x‖)^(-β)
  have hb : Integrable b μ := (integrable_one_add_norm (μ:=μ) hβ).const_mul C
  have hm : AEStronglyMeasurable ρ₀ μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas (ae_of_all μ hpt)
  have h0 (x : X) : 0 ≤ ρ₀ x ∧ ρ₀ x ≤ b x :=
    ⟨ge_of_tendsto (hpt x) (hdom.mono fun _ hj => (hj x).1),
      le_of_tendsto (hpt x) (hdom.mono fun _ hj => (hj x).2)⟩
  have hs (j : ℕ) : AEStronglyMeasurable (fun x => ρ j x - ρ₀ x) μ := (hmeas j).sub hm
  have hlim : Tendsto (fun j => ∫⁻ x, ‖ρ j x - ρ₀ x‖ₑ ∂μ) atTop (𝓝 (∫⁻ _ : X, (0:ℝ≥0∞) ∂μ)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence' (fun x => ‖b x‖ₑ)
    · exact Eventually.of_forall fun j => (hs j).aemeasurable.eNorm
    · filter_upwards [hdom] with j hj
      refine ae_of_all _ fun x => ?_
      have hd : 0 ≤ ρ j x ∧ ρ j x ≤ b x := hj x
      rw [eNorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hd.1.trans hd.2)]
      exact abs_le.mpr (by constructor <;> linarith [h0 x])
    · exact hb.hasFiniteIntegral.ne
    · exact ae_of_all _ fun x => by simpa using ((hpt x).sub_const (ρ₀ x)).eNorm
  simpa only [ENNReal.ofReal_one,eLpNorm_one_eq_lintegral_eNorm (hs _),lintegral_zero] using hlim

end TF022B
end

section
open Filter
open scoped Topology
namespace TF022B

private theorem sq_rpow_half {x : ℝ} (hx : 0 ≤ x) (m : ℝ) :
    (x^2)^(m/2) = x^m := by
  rw [← Real.rpow_natCast_mul hx, Nat.cast_ofNat]
  congr 1
  ring

private theorem bubble_tail {A m : ℝ} (hA : 0 < A) :
    Tendsto (fun t : ℝ => t^m * (1+t^2/A^2)^(-m/2)) atTop (𝓝 (A^m)) := by
  have ht : Tendsto (fun t : ℝ => t^2) atTop atTop := by
    simpa only [Real.rpow_natCast] using
      (tendsto_rpow_atTop (show 0 < ((2:ℕ):ℝ) by positivity))
  have hb : Tendsto (fun t : ℝ => (t^2)⁻¹+(A^2)⁻¹) atTop (𝓝 ((A^2)⁻¹)) := by
    simpa only [zero_add,Pi.inv_apply] using ht.inv_tendsto_atTop.add_const ((A^2)⁻¹)
  have hu := hb.rpow_const (p := -m/2) (.inl (by positivity))
  rw [Real.inv_rpow (sq_nonneg A), ← Real.rpow_neg (sq_nonneg A),
    show -(-m/2) = m/2 by ring, sq_rpow_half hA.le] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [show (t^2)⁻¹+(A^2)⁻¹ = (1+t^2/A^2)/t^2 by field_simp,
    Real.div_rpow (by positivity) (sq_nonneg t), div_eq_mul_inv _ ((t^2)^(-m/2)),
    ← Real.rpow_neg (sq_nonneg t), show -(-m/2) = m/2 by ring, sq_rpow_half ht.le, mul_comm]

private theorem weighted_far_le {t m : ℝ} (ht : 1 ≤ t) (hm : 0 < m) :
    (1+t^2)^(m/2) ≤ (2:ℝ)^(m/2)*t^m := by
  have ht0 : 0 ≤ t := by linarith
  calc
    _ ≤ (2*t^2)^(m/2) := Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num) (sq_nonneg t),sq_rpow_half ht0]

theorem weighted_and_trace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] [Nontrivial X] {m A : ℝ} {V : ℕ → X → ℝ}
    (hm : 0 < m) (hA : 0 < A)
    (hloc : TendstoLocallyUniformly V (fun x => (1+‖x‖^2/A^2)^(-m/2)) atTop)
    (hfar : ∃ b : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ᶠ j in atTop,
      ∀ x : X, T ≤ ‖x‖ → |‖x‖^m * V j x - b j| < ε) :
    (∀ S F : ℕ → ℝ, Tendsto S atTop atTop → (∀ j, ∀ x : X, ‖x‖ = S j → V j x = F j) →
      Tendsto (fun j => S j^m * F j) atTop (𝓝 (A^m))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : X,
      (1+‖x‖^2)^(m/2)*|V j x-(1+‖x‖^2/A^2)^(-m/2)| < ε) := by
  let v := fun x : X => (1+‖x‖^2/A^2)^(-m/2)
  obtain ⟨b,hb⟩ := hfar
  have tail (ε : ℝ) (he : 0 < ε) : ∃ T : ℝ, 1 ≤ T ∧ ∀ x : X,
      T ≤ ‖x‖ → |‖x‖^m * v x - A^m| < ε := by
    have h := Metric.tendsto_nhds.mp (bubble_tail (m:=m) hA) ε he
    obtain ⟨T,hT⟩ := eventually_atTop.1 h
    refine ⟨max 1 T,le_max_left _ _,?_⟩
    intro x hx
    simpa only [Real.dist_eq,v] using hT ‖x‖ ((le_max_right _ _).trans hx)
  have hb' : Tendsto b atTop (𝓝 (A^m)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have he' : 0 < ε/3 := by positivity
    obtain ⟨T,hT,hbig⟩ := hb _ he'
    obtain ⟨U,_,hu⟩ := tail _ he'
    obtain ⟨x,hx⟩ := exists_norm_eq X (show 0 ≤ max T U from hT.le.trans (le_max_left _ _))
    have ht : T ≤ ‖x‖ := hx.symm ▸ le_max_left T U
    have hux := hu x (hx.symm ▸ le_max_right T U)
    have hpoint : Tendsto (fun j => V j x) atTop (𝓝 (v x)) :=
      (tendstoLocallyUniformlyOn_univ.mpr hloc).tendsto_at (Set.mem_univ x)
    filter_upwards [hbig,Metric.tendsto_nhds.mp (hpoint.const_mul (‖x‖^m)) _ he'] with j hj hv
    rw [Real.dist_eq] at hv ⊢
    exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp (hj x ht),abs_lt.mp hux,abs_lt.mp hv])
  constructor
  · intro S F hS hF
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have he' : 0 < ε/2 := by positivity
    obtain ⟨T,hT,hbig⟩ := hb _ he'
    filter_upwards [hbig,hS.eventually_ge_atTop T,Metric.tendsto_nhds.mp hb' _ he'] with j hj ht hv
    obtain ⟨x,hx⟩ := exists_norm_eq X (hT.le.trans ht)
    have hvj := hj x (hx.symm ▸ ht)
    rw [hx,hF j x hx] at hvj
    rw [Real.dist_eq] at hv ⊢
    exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp hvj,abs_lt.mp hv])
  intro ε he
  let B := (2:ℝ)^(m/2)
  have hB : 0 < B := by unfold B; positivity
  let e := ε/B/3
  have he' : 0 < e := by unfold e; positivity
  obtain ⟨T,_,hbig⟩ := hb _ he'
  obtain ⟨U,hU,hu⟩ := tail _ he'
  let L := max T U
  let C := (1+L^2)^(m/2)
  have hC : 0 < C := by unfold C; positivity
  have hloc' := tendstoLocallyUniformly_iff_forall_isCompact.mp hloc _
    (isCompact_closedBall (0 : X) L)
  filter_upwards [hbig, Metric.tendsto_nhds.mp hb' _ he',
    Metric.tendstoUniformlyOn_iff.mp hloc' (ε/C) (by positivity)] with j hj hj' hsmall
  intro x
  change (1+‖x‖^2)^(m/2) * |V j x-v x| < ε
  rcases le_total ‖x‖ L with hx | hx
  · have hz := hsmall x (by simpa [Metric.mem_closedBall] using hx)
    rw [dist_comm, Real.dist_eq] at hz
    have hw : (1+‖x‖^2)^(m/2) ≤ C :=
      Real.rpow_le_rpow (by positivity) (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg x) hx 2))
        (by positivity)
    exact (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans_lt ((lt_div_iff₀' hC).mp hz)
  have htx := (le_max_left T U).trans hx
  have hux := (le_max_right T U).trans hx
  rw [Real.dist_eq] at hj'
  have hdiff : |‖x‖^m * V j x - ‖x‖^m * v x| < ε/B := by
    have heq : ε/B = 3*e := by unfold e; ring
    rw [heq]
    exact abs_lt.mpr (by constructor <;>
      linarith [abs_lt.mp (hj x htx),abs_lt.mp (hu x hux),abs_lt.mp hj'])
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖x‖^m)] at hdiff
  refine (mul_le_mul_of_nonneg_right (weighted_far_le (hU.trans hux) hm) (abs_nonneg _)).trans_lt ?_
  rw [mul_assoc]
  exact (lt_div_iff₀' hB).mp hdiff

end TF022B
end

section
open Filter
open scoped Topology
namespace TF022B

noncomputable def edgeValue (p q : ℝ) : ℝ :=
  let L := (q*(p-2)/(2*(q-p)))^(1/(q-2))
  L^(2-p) + L^(q-p)

theorem edgeValue_pos {p r : ℝ} (hp : 2 < p) (hr : p < r) : 0 < edgeValue p r := by
  have hp' : 0 < p-2 := by linarith
  have hr' : 0 < r-p := by linarith
  have hr0 : 0 < r := by linarith
  unfold edgeValue
  dsimp only
  positivity

theorem edgeValue_tendsto {p r : ℝ} {q : ℕ → ℝ} (hp : 2 < p) (hr : p < r)
    (hq : Tendsto q atTop (𝓝 r)) :
    Tendsto (fun j => edgeValue p (q j)) atTop (𝓝 (edgeValue p r)) := by
  let L := fun t : ℝ => (t*(p-2)/(2*(t-p)))^(1/(t-2))
  have hp' : 0 < p-2 := by linarith
  have hr' : 0 < r-p := by linarith
  have hr0 : 0 < r := by linarith
  have hL : Tendsto (fun j => L (q j)) atTop (𝓝 (L r)) := by
    apply Tendsto.rpow
    · exact (hq.mul_const (p-2)).div ((hq.sub_const p).const_mul 2) (by positivity)
    · exact tendsto_const_nhds.div (hq.sub_const 2) (by linarith)
    · exact .inl (by positivity)
  have hLr : 0 < L r := by unfold L; positivity
  exact (hL.rpow_const (.inl hLr.ne')).add (hL.rpow (hq.sub_const p) (.inl hLr.ne'))

private theorem boundary_scale_identity {n α p r q M R : ℝ}
    (ha : 0 < α) (han : α < n) (hr : r = 2*n*p/(n+α))
    (hM : 0 < M) (hR : 0 < R) :
    (R/M^((q-2*p)/α))^(n-α) * (M^(p-q)*edgeValue p q) =
      (R*M^(p/(n+α)))^(n-α) * (M^((-n/α)*(q-r))*edgeValue p q) := by
  have hn : 0 < n := ha.trans han
  have hid : p-q-(q-2*p)/α*(n-α) = p/(n+α)*(n-α)+(-n/α)*(q-r) := by
    rw [hr]
    field_simp
    ring
  have hu := congrArg (fun t : ℝ => M^t) hid
  rw [Real.rpow_sub hM, Real.rpow_add hM] at hu
  rw [Real.div_rpow hR.le (by positivity), Real.mul_rpow hR.le (by positivity),
    ←Real.rpow_mul hM.le, ←Real.rpow_mul hM.le]
  calc
    _ = R^(n-α) * (M^(p-q)/M^((q-2*p)/α*(n-α))) * edgeValue p q := by ring
    _ = _ := by rw [hu]; ring

theorem boundary_radius_limit {n α p r A : ℝ} {q M R : ℕ → ℝ}
    (ha : 0 < α) (han : α < n) (hp : 2 < p) (hr : r = 2*n*p/(n+α)) (hA : 0 < A)
    (hq : Tendsto q atTop (𝓝 r)) (hM : Tendsto M atTop atTop)
    (hR : ∀ j, 0 < R j)
    (hd : Tendsto (fun j => (q j-r)*Real.log (M j)) atTop (𝓝 0))
    (hedge : Tendsto (fun j => (R j/M j^((q j-2*p)/α))^(n-α) *
      (M j^(p-q j)*edgeValue p (q j))) atTop (𝓝 (A^(n-α)))) :
    Tendsto (fun j => R j*M j^(p/(n+α))) atTop (𝓝 (A*edgeValue p r^(-1/(n-α)))) ∧
    Tendsto R atTop (𝓝 0) := by
  have hn : 0 < n := ha.trans han
  have hp0 : 0 < p := by linarith
  have hm : 0 < n-α := by linarith
  have hrp : p < r := by
    rw [hr,lt_div_iff₀ (by positivity)]
    nlinarith
  have hE := edgeValue_pos hp hrp
  have hY : Tendsto (fun j => M j^((-n/α)*(q j-r))) atTop (𝓝 1) := by
    have ht := (hd.const_mul (-n/α)).rexp
    rw [mul_zero,Real.exp_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hM.eventually_gt_atTop 0] with j hj
    rw [Real.rpow_def_of_pos hj]
    congr 1
    ring
  have hC := hY.mul (edgeValue_tendsto hp hrp hq)
  rw [one_mul] at hC
  have hZ : Tendsto (fun j => (R j*M j^(p/(n+α)))^(n-α)) atTop
      (𝓝 (A^(n-α)/edgeValue p r)) := by
    refine (hedge.div hC hE.ne').congr' ?_
    filter_upwards [hM.eventually_gt_atTop 0, hq.eventually (lt_mem_nhds hrp)] with j hj hj'
    rw [Pi.div_apply, boundary_scale_identity ha han hr hj (hR j), mul_div_cancel_right₀]
    exact mul_ne_zero (Real.rpow_pos_of_pos hj _).ne' (edgeValue_pos hp hj').ne'
  have conv : Tendsto (fun j => R j*M j^(p/(n+α))) atTop
      (𝓝 (A*edgeValue p r^(-1/(n-α)))) := by
    have ht := hZ.rpow_const (p := (n-α)⁻¹) (.inr (by positivity))
    rw [Real.div_rpow (by positivity) hE.le, ←Real.rpow_mul hA.le, mul_inv_cancel₀ hm.ne',
      Real.rpow_one, div_eq_mul_inv A (edgeValue p r ^ ((n-α)⁻¹)), ←Real.rpow_neg hE.le] at ht
    rw [neg_div,one_div]
    refine ht.congr' ?_
    filter_upwards [hM.eventually_gt_atTop 0] with j hj
    rw [←Real.rpow_mul (mul_pos (hR j) (Real.rpow_pos_of_pos hj _)).le, mul_inv_cancel₀ hm.ne',
      Real.rpow_one]
  refine ⟨conv, (conv.div_atTop ((tendsto_rpow_atTop (show 0 < p/(n+α) by positivity)).comp hM)).congr' ?_⟩
  filter_upwards [hM.eventually_gt_atTop 0] with j hj
  exact mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hj _).ne'

end TF022B
end

open TfcTf000 SmallSetInteraction CriticalScale HardCap MeasureTheory Filter Set TF022B
open scoped Topology

/- Keep the same centered representatives throughout. We use the extraction
argument of Tf022Part01 with its stronger CenteredWitness data, so that
the physical boundary identity holds for the very same radii. -/
set_option maxHeartbeats 4000000 in
theorem Conjectures.Tfc.Tf022Part02 : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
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
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground;
    ∀ (N : ℕ) (α p : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) → 2 < p → let X := EuclideanSpace ℝ (Fin N);
    let r := (2 * (N : ℝ) * p / ((N : ℝ) + α));
    let m := (N : ℝ)-α;
    let t := 2*(N : ℝ)/((N : ℝ)+α);
    let c := Real.Gamma (m/2)/(Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2));
    let c₀ := Real.Gamma (m/2)/((2 : ℝ)^α*Real.Gamma (((N : ℝ)+α)/2));
    let a₀ := c₀^(-1/α);
    let w₀ : X → ℝ := fun x => (1+‖x‖^2/a₀^2)^(-((N : ℝ)+α)/(2*p));
    let v₀ : X → ℝ := fun x => (1+‖x‖^2/a₀^2)^(-m/2);
    let ker : X → ℝ := fun z => if z=0 then 0 else c*‖z‖^(-m);
    let L := (r*(p-2)/(2*(r-p)))^(1/(r-2));
    let Vb := L^(2-p)+L^(r-p);
    let CR := a₀*Vb^(-1/m);
    let tend := fun (v : ℕ → ℝ) (b : ℝ) => Filter.Tendsto v Filter.atTop (nhds b);
    let strong := fun (k : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x - b x) (ENNReal.ofReal k) MeasureTheory.volume) Filter.atTop (nhds 0);
    ∀ (q : ℕ → ℝ) (u : ℕ → X → ℝ), Antitone q → (∀ j, r < q j) → tend q r →
    (∀ j, target N α p (q j) (u j)) →
    let M := fun j => essSup (u j) MeasureTheory.volume;
    let μ := fun j => (M j)^(2-q j);
    let ℓ := fun j => (M j)^((q j-2*p)/α);
    let δ := fun j => q j-r;
    ∃ (z : ℕ → X) (u₀ : ℕ → X → ℝ) (R : ℕ → ℝ),
    (∀ j, (∀ᵐ x ∂MeasureTheory.volume, u₀ j x = u j (x+z j)) ∧
      (∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ ∀ x, u₀ j x = f ‖x‖) ∧
      u₀ j 0 = M j ∧ 0 < R j ∧ (∀ x, ‖x‖ < R j → 0 < u₀ j x) ∧ (∀ x, R j ≤ ‖x‖ → u₀ j x=0)) ∧
    let w := fun (j : ℕ) (x : X) => u₀ j (ℓ j • x) / M j;
    let ρ := fun (j : ℕ) (x : X) => (w j x)^p;
    let v := fun (j : ℕ) (x : X) => ∫ y : X, ker (x-y) * ρ j y;
    strong 1 ρ (fun x => (w₀ x)^p) ∧
    (∃ β C : ℝ, (N : ℝ) < β ∧ 0 < C ∧ ∀ᶠ j in Filter.atTop, ∀ x : X,
      ρ j x ≤ C*(1+‖x‖^2)^(-β/2) ∧ v j x ≤ C*(1+‖x‖^2)^(-m/2)) ∧
    (∀ e : ℝ, 0 < e → ∃ T : ℝ, 0 < T ∧ ∀ᶠ j in Filter.atTop, ∀ x : X, T ≤ ‖x‖ →
      |‖x‖^m*v j x - c*(∫ y : X, ρ j y)| < e) ∧
    tend (fun j => R j*(M j)^(p/((N : ℝ)+α))) CR ∧ tend R 0 ∧
    (∀ e : ℝ, 0 < e → ∀ᶠ j in Filter.atTop, ∀ x : X, (1+‖x‖^2)^(m/2)*|v j x-v₀ x| < e)) := by
  classical
  intro target N α p hn ha han hp X r m t c c₀ a₀ w₀ v₀ ker L Vb CR tend strong q u _ hqr hq hg M μ l δ
  have hq' : Tendsto q atTop (𝓝 r) := hq
  have hg' (j) : frozenGround N α p (q j) (u j) := hg j
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hratio := (div_lt_one hn').mpr haN
  have hgs j := from_frozen_one hn ha han (by linarith : 1+α/N<p) (hqr j) (hg' j)
  choose z v R hW using fun j => exists_centeredWitness (hgs j) hp
  obtain ⟨hv,hMt,hlt,hμ,hR,_⟩ := fixed_profile_compact hn ha han hp hq' hqr hg' z v R hW
  refine ⟨z,v,R,hv,?_⟩
  intro w ρ V
  have hnw j x : 0≤w j x := by
    have hvp : 0≤v j (l j • x) := by
      by_cases h : ‖l j • x‖ < R j
      · exact ((hv j).2.2.2.2.1 _ h).le
      · rw [(hv j).2.2.2.2.2 _ (le_of_not_gt h)]
    exact div_nonneg hvp (peak_ae_bound (hgs j)).2.le
  have hker : ker=rieszKernel N α := by
    funext x
    dsimp [ker,m,c,rieszKernel,rieszKernelWithOrigin,rieszConstant]
    rw [neg_sub]
  have hpot (j) : V j=densityPotential N α (absPow p (w j)) := by
    funext x
    change (∫ y, ker (x-y)*(w j y)^p) = ∫ y, rieszKernel N α (x-y)*|w j y|^p
    rw [hker]
    simp only [abs_of_nonneg (hnw j _)] <;> rfl
  have extract (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoLocallyUniformly (fun n => w (σ (φ n))) w₀ atTop ∧
        TendstoLocallyUniformly (fun n => V (σ (φ n))) v₀ atTop ∧
        Tendsto (fun n => eLpNorm (fun x => (w (σ (φ n)) x)^p-(w₀ x)^p) (ENNReal.ofReal t) volume) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun x => w (σ (φ n)) x-w₀ x) (ENNReal.ofReal r) volume) atTop (𝓝 0) := by
    obtain ⟨φ,hφ,hw,hV,hρ,hstrong⟩ := fixed_explicit_subsequence hn ha han hp (hq'.comp hσ)
      (fun n => hqr (σ n)) (fun n => hg' (σ n)) (z ∘ σ) (v ∘ σ) (R ∘ σ) (fun n => hW (σ n))
    exact ⟨φ,hφ,hw,by simp only [hpot]; exact hV,hρ,hstrong⟩
  have hwloc : TendstoLocallyUniformly w w₀ atTop := by
    apply locallyUniform_of_subsequences
    intro σ hσ
    obtain ⟨φ,_,hw,_⟩ := extract σ hσ.tendsto_atTop
    exact ⟨φ,hw⟩
  have hvloc : TendstoLocallyUniformly V v₀ atTop := by
    apply locallyUniform_of_subsequences
    intro σ hσ
    obtain ⟨φ,_,_,hV,_⟩ := extract σ hσ.tendsto_atTop
    exact ⟨φ,hV⟩
  have hwstrong : Tendsto (fun j => eLpNorm (fun x => w j x-w₀ x)
      (ENNReal.ofReal r) volume) atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro σ hσ
    obtain ⟨φ,_,_,_,_,hw⟩ := extract σ hσ
    exact ⟨φ,hw⟩
  have hlog : Tendsto (fun j => (q j-r)*Real.log (M j)) atTop (𝓝 0) :=
    frozen_log_limit hn ha han hp hq' hqr hg'
  have hM (j) : 0 < M j := (peak_ae_bound (hgs j)).2
  have hl (j) : 0 < l j := Real.rpow_pos_of_pos (hM j) _
  have hp0 : 0 < p := by linarith
  have hVmono (j) (x y : X) (h : ‖x‖ ≤ ‖y‖) : v j y ≤ v j x := by
    obtain ⟨f,hf,he⟩ := (hv j).2.1
    rw [he,he]
    exact hf (norm_nonneg _) (norm_nonneg _) h
  have hmono (j) (x y : X) (h : ‖x‖ ≤ ‖y‖) : w j y ≤ w j x := by
    apply div_le_div_of_nonneg_right _ (hM j).le
    apply hVmono
    rw [norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hcap j x : 0 ≤ w j x ∧ w j x ≤ 1 := by
    refine ⟨hnw j x,(div_le_one (hM j)).mpr ?_⟩
    exact (hVmono j 0 (l j • x) (by simp)).trans_eq (hv j).2.2.1
  have hs (j) : ∃ B : ℝ, ∀ x : X, B ≤ ‖x‖ → w j x = 0 := by
    refine ⟨R j/l j,fun x hx => ?_⟩
    have hy : R j ≤ ‖l j • x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hl j),mul_comm]
      exact (div_le_iff₀ (hl j)).mp hx
    exact div_eq_zero_iff.mpr (Or.inl ((hv j).2.2.2.2.2 _ hy))
  have hgV j : IsGroundState ⟨N,α,p,q j⟩ (v j) := (hW j).2.2.2.2.2.2.1
  have hpm (j) : V j = potential ⟨N,α,p,q j⟩ (w j) := hpot j
  have hconv j x : V j x = ∫ y, rieszKernel N α (x-y)*(w j y)^p ∂lebesgue N := by
    rw [hpm]
    change (∫ y, rieszKernel N α (x-y)*|w j y|^p ∂lebesgue N) = _
    simp only [abs_of_nonneg (hnw j _)]
  have he j : ∀ᵐ x ∂lebesgue N,
      M j^(2-q j)*w j x+(w j x)^(q j-1)=V j x*(w j x)^(p-1) := by
    rw [hpm]
    exact peak_scale_equation (hgV j) (hM j)
  have hmeas (j) : AEStronglyMeasurable (ρ j) volume := by
    have hsm := Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) (hl j).ne'
    exact ((((hgV j).isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      hsm).aemeasurable.div_const (M j)).pow_const p).aestronglyMeasurable
  have hρnn j x : 0 ≤ ρ j x := Real.rpow_nonneg (hnw j x) _
  obtain ⟨β,C,hβ,hC,hdom⟩ := profile_envelope hn ha haN hp (r:=r) rfl hq' hqr hM
    hlog hcap hmono hs hwstrong hconv he
  have hm : 0 < m := sub_pos.mpr haN
  have hmN : m < (N:ℝ) := sub_lt_self _ ha
  have hc : 0 < c := by
    unfold c
    exact div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
  have hA : 0 < a₀ := by
    apply Real.rpow_pos_of_pos
    exact div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
  have hfar : ∀ e : ℝ, 0 < e → ∃ T : ℝ, 0 < T ∧ ∀ᶠ j in atTop,
      ∀ x : X, T ≤ ‖x‖ → |‖x‖^m*V j x - c*(∫ y : X, ρ j y)| < e := by
    intro e he'
    obtain ⟨T,hT,hf⟩ := far_uniform hn hm hmN hβ hC.le c e he'
    exact ⟨T,hT,hdom.mono fun j hj => hf (ρ j) (hmeas j) (hρnn j) hj⟩
  let : NeZero N := ⟨by omega⟩
  obtain ⟨htrace,hglobal⟩ := weighted_and_trace hm hA hvloc
    ⟨fun j => c*(∫ y : X, ρ j y),hfar⟩
  have hedge (j) (x : X) (hx : ‖x‖=R j/l j) : V j x = M j^(p-q j)*edgeValue p (q j) := by
    have hb := (hW j).2.2.2.2.2.2.2.2.1 (l j • x) (by
      rw [norm_smul,hx,Real.norm_eq_abs,abs_of_pos (hl j),mul_div_cancel₀ _ (hl j).ne'])
    rw [hpm]
    exact (peak_scale_field ⟨N,α,p,q j⟩ (v j) (hM j) ha x).trans
      (congrArg (fun s => M j^(p-q j)*s) hb)
  obtain ⟨hscale,hzero⟩ := boundary_radius_limit ha haN hp (r:=r) rfl hA hq' hMt
    (fun j => (hv j).2.2.2.1) hlog (htrace _ _ hR hedge)
  refine ⟨?_,?_,hfar,hscale,hzero,hglobal⟩
  · apply strong_one_of_power (β:=β) (C:=C) (ρ:=ρ) (μ:=volume) (by simpa [X] using hβ) hmeas
    · intro x
      have hx : Tendsto (fun j => w j x) atTop (𝓝 (w₀ x)) :=
        (tendstoLocallyUniformlyOn_univ.mpr hwloc).tendsto_at (Set.mem_univ x)
      exact hx.rpow_const (p := p) (Or.inr hp0.le)
    · exact hdom.mono fun j hj x => ⟨hρnn j x,hj x⟩
  · obtain ⟨B,hB,hbd⟩ := far_decay hn hm hmN hβ hC.le c hc.le
    refine ⟨β,max C B,hβ,hC.trans_le (le_max_left _ _),?_⟩
    filter_upwards [hdom] with j hj
    intro x
    have hvb : V j x ≤ B*(1+‖x‖)^(-m) := hbd (ρ j) (hmeas j) (hρnn j) hj x
    exact ⟨(hj x).trans (mul_le_mul (le_max_left _ _)
      (decay_le_bracket (norm_nonneg _) (hn'.trans hβ)) (by positivity) (by positivity)),
      hvb.trans (mul_le_mul (le_max_right _ _) (decay_le_bracket (norm_nonneg _) hm)
        (by positivity) (by positivity))⟩
