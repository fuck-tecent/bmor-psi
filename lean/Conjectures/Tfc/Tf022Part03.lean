import Mathlib
import Conjectures.Tfc.Tf022Part02

/-!
# TF-022.03. Strong convergence in the inner range

The strict upper bound on p makes the power 2/(q-p) of the potential
envelope integrable with a uniform margin. This controls both moments of
the normalized profiles. Their ratio determines the scale, and the common
radial factor in the two limiting beta integrals cancels.
-/

open TF022Prior

section
open Filter Topology MeasureTheory

namespace T23

/-- The strict inner range leaves room to dominate the squares by an integrable
power of a single potential envelope, uniformly for all sufficiently large indices. -/
theorem square_dom {N : ℕ} {α p C : ℝ} {q M : ℕ → ℝ}
    {w V : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 1 ≤ N) (ha : 0 < α) (han : α < (N:ℝ)) (hp : 2 < p)
    (hp' : p < 2*((N:ℝ)+α)/N)
    (hq : Tendsto q atTop (𝓝 (2*(N:ℝ)*p/((N:ℝ)+α))))
    (hM : ∀ j, 0 < M j)
    (hw : ∀ j, ∀ᵐ x ∂volume, 0 ≤ w j x ∧ w j x ≤ 1)
    (he : ∀ j, ∀ᵐ x ∂volume,
      M j^(2-q j)*w j x+(w j x)^(q j-1)=V j x*(w j x)^(p-1))
    (hC : 0 < C)
    (hV : ∀ᶠ j in atTop, ∀ x, V j x ≤ C*(1+‖x‖^2)^(-((N:ℝ)-α)/2)) :
    ∃ D : EuclideanSpace ℝ (Fin N) → ℝ, Integrable D ∧
      ∀ᶠ j in atTop, ∀ᵐ x, (w j x)^2 ≤ D x := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  have hm := sub_pos.mpr han
  have hp₀ := zero_lt_two.trans hp
  have hna : 0 < (N:ℝ)+α := by positivity
  have hsmall : p/((N:ℝ)+α) < 2/(N:ℝ) := by
    rw [div_lt_div_iff₀ hna hn]
    exact (lt_div_iff₀ hn).mp hp'
  obtain ⟨s,hs₁,hs₂⟩ := exists_between (mul_lt_mul_of_pos_right hsmall hm)
  have hs := (mul_pos (div_pos hp₀ hna) hm).trans hs₁
  have hq' : 2*(N:ℝ)*p/((N:ℝ)+α) < s+p := by
    rw [← sub_lt_iff_lt_add, show 2*(N:ℝ)*p/((N:ℝ)+α)-p =
      p/((N:ℝ)+α)*((N:ℝ)-α) by field_simp; ring]
    exact hs₁
  let a := 2/s
  have ha' : 0 < a := div_pos zero_lt_two hs
  have hβ : (N:ℝ) < ((N:ℝ)-α)*a := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hn] at hs₂
    unfold a
    rw [← mul_div_assoc,lt_div_iff₀ hs]
    linarith
  refine ⟨fun x => C^a * (1+‖x‖^2)^(-(((N:ℝ)-α)*a)/2),?_,?_⟩
  · apply Integrable.const_mul
    apply integrable_rpow_neg_one_add_norm_sq
    simpa only [finrank_euclideanSpace_fin] using hβ
  filter_upwards [hq.eventually_lt_const hq', hV] with j hj hv
  filter_upwards [hw j, he j] with x hx hex
  rcases hx.1.eq_or_lt with hz|hw₀
  · rw [← hz, zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  have hstep : (w j x)^s ≤ V j x := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hw₀ (p-1))
    rw [← Real.rpow_add hw₀, ← hex]
    exact (Real.rpow_le_rpow_of_exponent_ge hw₀ hx.2 (by linarith : q j-1 ≤ s+(p-1))).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (hM j).le _) hw₀.le))
  have heq : ((w j x)^s)^a = (w j x)^2 := by
    rw [← Real.rpow_mul hw₀.le, show s*a = 2 by unfold a; field_simp, Real.rpow_two]
  rw [← heq]
  refine (Real.rpow_le_rpow (Real.rpow_nonneg hw₀.le _) (hstep.trans (hv x)) ha'.le).trans_eq ?_
  rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul (by positivity : 0 ≤ 1+‖x‖^2)]
  congr 2
  ring

end T23
end

noncomputable section
open MeasureTheory TfcTf000

namespace T23

private theorem moment_factor {n α p q r : ℝ}
    (ha : 0 < α) (han : α < n) (hp : 2 < p)
    (hr : r = 2*n*p/(n+α)) (hrq : r < q) :
    2 < r ∧ (n*(p-1)-α)/(n+α-2*n*p/q) = q*(r-2)/(2*(q-r)) := by
  have hn := ha.trans han
  have hna := add_pos hn ha
  have hpr : p < r := by
    rw [hr,lt_div_iff₀ hna]
    nlinarith [mul_lt_mul_of_pos_left han (show 0 < p by linarith)]
  have hq : 0 < q := by linarith
  have he := (eq_div_iff hna.ne').mp hr
  have ha' : n*(p-1)-α = (n+α)*(r-2)/2 := by linarith
  have hb' : n+α-2*n*p/q = (n+α)*(q-r)/q := by
    field_simp
    linarith
  have hgap := sub_pos.mpr hrq
  refine ⟨hp.trans hpr, ?_⟩
  rw [ha',hb']
  field_simp

/-- The dilation factor cancels in the ratio of the rescaled moments. -/
theorem moment {N : ℕ} {α p q : ℝ} {v : Profile N}
    (h : IsGroundState ⟨N,α,p,q⟩ v) (hp : 2 < p) {M : ℝ} (hM : 0 < M) :
    let r := 2*(N:ℝ)*p/((N:ℝ)+α)
    let l := M^((q-2*p)/α)
    let w := fun x => v (l • x) / M
    M^(2-q)/(q-r) = 2/(q*(r-2)) * ((∫ x, |w x|^q) / (∫ x, |w x|^(2:ℕ))) := by
  intro r l w
  have hrq : r < q := h.1.2.2.2.2
  obtain ⟨hr,hfac⟩ := moment_factor (r:=r) (n:=(N:ℝ)) (α:=α) h.1.2.1 h.1.2.2.1 hp rfl hrq
  have hq : 0 < q := by linarith
  have hratio : localLq q v = q*(r-2)/(2*(q-r)) * massL2 v := by
    rw [← hfac]
    exact HardCap.ground_moment_ratio (a:=⟨N,α,p,q⟩) h
      (by change 1 < p; linarith) (by change 1 < q; linarith)
  have hl : 0 < l := Real.rpow_pos_of_pos hM _
  have hm : 0 < massL2 v := h.isSolution.1.massL2_pos h.isSolution.2.2.1
  have he (u : Profile N) : massL2 u = localLq 2 u := by
    simp only [massL2, localLq, absPow, Real.rpow_two]
  change M^(2-q)/(q-r) = 2/(q*(r-2)) * (localLq q w / massL2 w)
  rw [he, CriticalScale.scaled_moment v q hM hl, CriticalScale.scaled_moment v 2 hM hl,
    ← he v, hratio, sub_eq_add_neg (2:ℝ) q, Real.rpow_add hM, Real.rpow_neg hM.le 2]
  have hl' := Real.rpow_pos_of_pos hl (-(N:ℝ))
  have hgap := sub_pos.mpr hrq
  have hr' := sub_pos.mpr hr
  field_simp

end T23
end

section
namespace T23
open MeasureTheory Set TfcTf000

/-- The part of the radial beta integral independent of the exponent
cancels when comparing the two moments of the same bubble. -/
theorem bubble_integral {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    ∃ F : ℝ, 0 < F ∧ ∀ b : ℝ, (N : ℝ)/2 < b →
      Integrable (fun x : EuclideanSpace ℝ (Fin N) => (1 + ‖x‖^2/a^2)^(-b)) volume ∧
      (∫ x : EuclideanSpace ℝ (Fin N), (1 + ‖x‖^2/a^2)^(-b)) =
        F * (Real.Gamma (b-(N:ℝ)/2) / Real.Gamma b) := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn2 : 0 < (N : ℝ)/2 := by positivity
  have hv : 0 < volume.real (Metric.ball (0 : Space N) 1) := by
    rw [CriticalScale.unit_volume_real hN]
    exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))
  let F := (N:ℝ) * volume.real (Metric.ball (0 : Space N) 1) *
    a^(N:ℝ) * Real.Gamma ((N:ℝ)/2) / 2
  have hF : 0 < F := div_pos (mul_pos (mul_pos (mul_pos hn hv)
    (Real.rpow_pos_of_pos ha _)) (Real.Gamma_pos_of_pos hn2)) zero_lt_two
  refine ⟨F,hF,?_⟩
  intro b hb
  let g := fun x : ℝ => (1 + x^2/a^2)^(-b)
  have hrad : (∫ x in Ioi (0:ℝ), x^(N-1) • g x) =
      a^(N:ℝ) * (ProbabilityTheory.beta ((N:ℝ)/2) (b-(N:ℝ)/2) / 2) := by
    have h := CriticalScale.radial_beta hn (show 0 < 2*b-(N:ℝ) by linarith) ha
    rw [show (2*b-(N:ℝ))/2 = b-(N:ℝ)/2 by ring,
        show (2*b-(N:ℝ)+(N:ℝ))/2 = b by ring] at h
    rw [← h]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    change x^(N-1) * g x = x^((N:ℝ)-1) * g x
    rw [← Real.rpow_natCast x (N-1), Nat.cast_sub hN, Nat.cast_one]
  have hi : (∫ x : Space N, g ‖x‖) =
      F * (Real.Gamma (b-(N:ℝ)/2) / Real.Gamma b) := by
    rw [integral_fun_norm_addHaar (volume : Measure (Space N)) g,
      show Module.finrank ℝ (Space N) = N by simp [Space], nsmul_eq_mul, smul_eq_mul,
      hrad, ProbabilityTheory.beta, show (N:ℝ)/2 + (b-(N:ℝ)/2) = b by ring]
    unfold F
    ring
  refine ⟨?_,hi⟩
  by_contra h
  have pos : 0 < ∫ x : Space N, g ‖x‖ := hi.symm ▸ mul_pos hF
    (div_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hb)) (Real.Gamma_pos_of_pos (hn2.trans hb)))
  exact pos.ne' (integral_undef h)

end T23
end

section
open MeasureTheory TfcTf000

namespace T23

theorem coefficient {N : ℕ} {α p a : ℝ} (hn : 1 ≤ N) (ha : 0 < α) (han : α < (N:ℝ))
    (hp : 2 < p) (hpu : p < 2*((N:ℝ)+α)/N) (ha₀ : 0 < a) :
    let n := (N:ℝ)
    let r := 2*n*p/(n+α)
    let w₀ : Space N → ℝ := fun x => (1+‖x‖^2/a^2)^(-(n+α)/(2*p))
    let C := (n+α)/(r*(n*(p-1)-α)) *
      Real.Gamma (n/2)*Real.Gamma ((n+α)/p) /
      (Real.Gamma n*Real.Gamma ((n+α)/p-n/2))
    2 < r ∧ Integrable (fun x => w₀ x ^ 2) ∧ 0 < (∫ x, w₀ x ^ 2) ∧
      0 < C ∧ 2/(r*(r-2)) * ((∫ x, w₀ x ^ r) / (∫ x, w₀ x ^ 2)) = C := by
  intro n r w₀ C
  have hn0 : 0 < n := ha.trans han
  have hp0 : 0 < p := by linarith
  have hs : 0 < n+α := add_pos hn0 ha
  have ht : 0 < n*(p-1)-α := by nlinarith [mul_pos hn0 (sub_pos.mpr hp)]
  have hr : 2 < r := (lt_div_iff₀ hs).mpr (by nlinarith)
  have hr0 : 0 < r := by linarith
  have hr2 := sub_pos.mpr hr
  have he : n/2 < (n+α)/p := by
    apply (lt_div_iff₀ hp0).mpr
    change p < 2*(n+α)/n at hpu
    nlinarith [(lt_div_iff₀ hn0).mp hpu]
  have hpos (x : Space N) : 0 < 1+‖x‖^2/a^2 := by positivity
  have he₂ : (fun x => w₀ x ^ 2) =
      fun x : Space N => (1+‖x‖^2/a^2)^(-((n+α)/p)) := by
    funext x
    unfold w₀
    rw [←Real.rpow_two,←Real.rpow_mul (hpos x).le]
    congr 1
    ring
  have heq : (fun x => w₀ x ^ r) = fun x : Space N => (1+‖x‖^2/a^2)^(-n) := by
    funext x
    unfold w₀
    rw [←Real.rpow_mul (hpos x).le]
    congr 1
    unfold r
    field_simp
  obtain ⟨F,hF,hform⟩ := bubble_integral hn ha₀
  obtain ⟨hi,h2⟩ := hform _ he
  have hq := (hform n (by change n / 2 < n; linarith)).2
  change (∫ x : Space N, (1+‖x‖^2/a^2)^(-n)) =
    F * (Real.Gamma (n-n/2) / Real.Gamma n) at hq
  rw [show n-n/2=n/2 by ring] at hq
  have hg := Real.Gamma_pos_of_pos (sub_pos.mpr he)
  have hg' := Real.Gamma_pos_of_pos (show 0 < (n+α)/p by positivity)
  have hn' := Real.Gamma_pos_of_pos hn0
  have hn2 := Real.Gamma_pos_of_pos (half_pos hn0)
  refine ⟨hr,he₂.symm ▸ hi,?_,?_,?_⟩
  · rw [he₂,h2]
    exact mul_pos hF (div_pos hg hg')
  · unfold C
    positivity
  · rw [he₂,heq,h2,hq]
    have hfac : 2/(r*(r-2)) = (n+α)/(r*(n*(p-1)-α)) := by
      have hre : (n+α)*r = 2*n*p := by unfold r; field_simp
      field_simp
      nlinarith
    rw [hfac]
    change (n+α)/(r*(n*(p-1)-α)) * (F*(Real.Gamma (n/2) / Real.Gamma n) /
      (F*(Real.Gamma ((n+α)/p-n/2) / Real.Gamma ((n+α)/p)))) = _
    unfold C
    field_simp

end T23
end

section
open MeasureTheory Filter TfcTf000
open scoped Topology

namespace T23

/-- A common integrable majorant for the squares controls both moments,
including the varying exponent. -/
theorem limits {N : ℕ} {r : ℝ} {q : ℕ → ℝ}
    {w : ℕ → Profile N} {b D : Profile N} (hr : 2 < r)
    (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ j, r < q j)
    (hm : ∀ j, AEStronglyMeasurable (w j) volume)
    (hc : ∀ j x, 0 ≤ w j x ∧ w j x ≤ 1)
    (hpt : ∀ x, Tendsto (fun j => w j x) atTop (𝓝 (b x)))
    (hi : Integrable D) (hdom : ∀ᶠ j in atTop, ∀ᵐ x, (w j x)^2 ≤ D x)
    (hbi : Integrable (fun x => b x ^ 2)) :
    Tendsto (fun j => eLpNorm (fun x => w j x-b x) (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ x, |w j x|^(2:ℕ)) atTop (𝓝 (∫ x, b x ^ 2)) ∧
    Tendsto (fun j => ∫ x, |w j x|^q j) atTop (𝓝 (∫ x, b x ^ r)) := by
  have hbn x := ge_of_tendsto (hpt x) (Eventually.of_forall fun j => (hc j x).1)
  have hbm := aestronglyMeasurable_of_tendsto_ae atTop hm (ae_of_all volume hpt)
  have hsq : Tendsto (fun j => ∫ x, |w j x|^(2:ℕ)) atTop (𝓝 (∫ x, b x ^ 2)) := by
    simp only [sq_abs]
    apply tendsto_integral_filter_of_dominated_convergence D
    · exact Eventually.of_forall fun j => (hm j).pow 2
    · simpa only [Pi.pow_apply,Real.norm_eq_abs,abs_pow,sq_abs] using hdom
    · exact hi
    · exact ae_of_all volume fun x => (hpt x).pow 2
  refine ⟨?_,hsq,?_⟩
  · obtain ⟨J,hJ⟩ := eventually_atTop.1 hdom
    have hw2 j : MemLp (w (j+J)) (ENNReal.ofReal 2) (lebesgue N) := by
      rw [show ENNReal.ofReal 2 = 2 by norm_num]
      apply (memLp_two_iff_integrable_sq (hm (j+J))).mpr
      apply hi.mono' ((hm _).pow 2)
      simpa only [Pi.pow_apply,Real.norm_eq_abs,abs_pow,sq_abs] using hJ (j+J) (by omega)
    have hb2 : MemLp b (ENNReal.ofReal 2) (lebesgue N) := by
      rw [show ENNReal.ofReal 2 = 2 by norm_num]
      exact (memLp_two_iff_integrable_sq hbm).mpr hbi
    apply (tendsto_add_atTop_iff_nat J).mp
    apply CriticalScale.strong_of_power_moments (u:=fun j => w (j+J)) (b:=b)
      (by norm_num : (1:ℝ) ≤ 2) hw2 hb2 (fun j x => (hc _ _).1) hbn
      (fun x => (tendsto_add_atTop_iff_nat J).mpr (hpt x))
    simpa only [localLq,absPow,Real.rpow_two,sq_abs,lebesgue] using
      (tendsto_add_atTop_iff_nat J).mpr hsq
  · apply tendsto_integral_filter_of_dominated_convergence D
    · exact Eventually.of_forall fun j =>
        ((hm j).aemeasurable.norm.pow_const (q j)).aestronglyMeasurable.congr
          (ae_of_all _ fun x => by simp only [Real.norm_eq_abs])
    · filter_upwards [hdom] with j hj
      filter_upwards [hj] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (hc j x).1]
      rcases (hc j x).1.eq_or_lt with h|h
      · rw [← h,Real.zero_rpow (show q j ≠ 0 by linarith [hqr j])]
        simpa [← h] using hx
      exact (Real.rpow_le_rpow_of_exponent_ge h (hc j x).2
        (hr.trans (hqr j)).le).trans (by simpa only [Real.rpow_two] using hx)
    · exact hi
    · apply ae_of_all
      intro x
      simpa only [abs_of_nonneg (hbn x)] using
        (hpt x).abs.rpow hq (Or.inr (show 0 < r by linarith))

end T23
end

open TfcTf000 SmallSetInteraction CriticalScale HardCap MeasureTheory Filter Set TF022B
open scoped Topology

/- Centering, compactness and the envelope argument below follow
   Conjectures.Tfc.Tf022Part02 (Goldbach Proofs, Apache-2.0). Keeping the
   same witnesses gives the exact scaled equation for those profiles. -/
set_option maxHeartbeats 4000000 in
theorem Conjectures.Tfc.Tf022Part03 : (by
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
    ∀ (N : ℕ) (α p : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) → 2 < p → p < 2*((N : ℝ)+α)/(N : ℝ) → let X := EuclideanSpace ℝ (Fin N);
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
    let C := ((N : ℝ)+α)/(r*((N : ℝ)*(p-1)-α)) *
      Real.Gamma ((N : ℝ)/2)*Real.Gamma (((N : ℝ)+α)/p) /
      (Real.Gamma (N : ℝ)*Real.Gamma (((N : ℝ)+α)/p-(N : ℝ)/2));
    strong 2 w w₀ ∧ 0 < C ∧ tend (fun j => μ j/δ j) C) := by
  classical
  intro target N α p hn ha han hp hpu X r m t c c₀ a₀ w₀ v₀ ker L Vb CR tend strong q u _ hqr hq hg M μ l δ
  have hq' : Tendsto q atTop (𝓝 r) := hq
  have hg' (j) : frozenGround N α p (q j) (u j) := hg j
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hratio := (div_lt_one hn').mpr haN
  have hgs j := from_frozen_one hn ha han (by linarith : 1+α/N<p) (hqr j) (hg' j)
  choose z v R hW using fun j => exists_centeredWitness (hgs j) hp
  obtain ⟨hv,_,_,_,_,_⟩ := fixed_profile_compact hn ha han hp hq' hqr hg' z v R hW
  refine ⟨z,v,R,hv,?_⟩
  intro w ρ V Cgoal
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
  have hmeas (j) : AEStronglyMeasurable (w j) volume := by
    have hsm := Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) (hl j).ne'
    exact (((hgV j).isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      hsm).aemeasurable.div_const (M j)).aestronglyMeasurable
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
  obtain ⟨B,hB,hbd⟩ := far_decay hn hm hmN hβ hC.le c hc.le
  have hV : ∀ᶠ j in atTop, ∀ x : X, V j x ≤ B*(1+‖x‖^2)^(-m/2) := by
    filter_upwards [hdom] with j hj
    intro x
    have hvb : V j x ≤ B*(1+‖x‖)^(-m) := hbd (ρ j) (hmeas j |>.aemeasurable.pow_const p |>.aestronglyMeasurable)
      (fun y => Real.rpow_nonneg (hnw j y) _) hj x
    exact hvb.trans (mul_le_mul_of_nonneg_left (decay_le_bracket (norm_nonneg _) hm) hB.le)
  obtain ⟨D,hD,hsq⟩ := T23.square_dom (w:=w) (V:=V) hn ha haN hp hpu hq' hM
    (fun j => ae_of_all _ (hcap j)) he hB hV
  obtain ⟨hr,hi,hpos,hcpos,hval⟩ := T23.coefficient hn ha haN hp hpu hA
  have hpt (x : X) : Tendsto (fun j => w j x) atTop (𝓝 (w₀ x)) :=
    (tendstoLocallyUniformlyOn_univ.mpr hwloc).tendsto_at (Set.mem_univ x)
  obtain ⟨hstrong,h2,hqmom⟩ := T23.limits (r:=r) hr hq' hqr hmeas hcap hpt hD hsq hi
  refine ⟨hstrong,hcpos,?_⟩
  have hrp : 0 < r := zero_lt_two.trans hr
  have hfac : Tendsto (fun j => 2/(q j*(r-2))) atTop (𝓝 (2/(r*(r-2)))) :=
    tendsto_const_nhds.div (hq'.mul_const (r-2)) (mul_pos hrp (sub_pos.mpr hr)).ne'
  change Tendsto (fun j => μ j/δ j) atTop (𝓝 Cgoal)
  have hvlim : 2/(r*(r-2)) * ((∫ x, w₀ x ^ r) / (∫ x, w₀ x ^ 2)) = Cgoal := hval
  rw [← hvlim]
  apply (hfac.mul (hqmom.div h2 hpos.ne')).congr'
  exact Eventually.of_forall fun j => (T23.moment (hgV j) hp (hM j)).symm
