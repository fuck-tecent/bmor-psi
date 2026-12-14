import Mathlib
import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf004.OriginalRepresentatives
open MeasureTheory Set Real
open scoped ContDiff
noncomputable section
namespace TF046
abbrev X (N : ℕ) := EuclideanSpace ℝ (Fin N)
abbrev L (N : ℕ) := Lp ℝ 2 (volume : Measure (X N))

theorem kappa_lt {p q : ℝ} (hp : 1 < p) (hq : 2*p < q) :
    (1+(2-2/p)*(q/p-2)/2)⁻¹ < (1 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hm : 0 < 2-2/p := sub_pos.mpr ((div_lt_iff₀ hp0).mpr (by linarith))
  have hn : 0 < q/p-2 := sub_pos.mpr ((lt_div_iff₀ hp0).mpr hq)
  exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (by positivity))

theorem unique_on_tests {N : ℕ} {T S : L N →L[ℝ] L N}
    (he : ∀ h : X N → ℝ, (∀ k : ℕ, ContDiff ℝ k h) → HasCompactSupport h →
      ∀ hh : MemLp h 2 volume, T (hh.toLp h) =ᵐ[volume] S (hh.toLp h)) : T = S := by
  let D := {f : L N | ∃ h : X N → ℝ, f =ᵐ[volume] h ∧ HasCompactSupport h ∧ ContDiff ℝ ∞ h}
  have hd : Dense D := Lp.dense_hasCompactSupport_contDiff (by norm_num : (2 : ENNReal) ≠ ⊤)
  have hag : Set.EqOn (⇑T) (⇑S) D := by
    rintro f ⟨h,hfh,hc,hdiff⟩
    have hh : MemLp h 2 volume := hdiff.continuous.memLp_of_hasCompactSupport hc
    have hfe : f = hh.toLp h := Lp.ext (hfh.trans hh.coeFn_toLp.symm)
    rw [hfe]
    exact Lp.ext (he h (fun k => hdiff.of_le (by simp)) hc hh)
  exact ContinuousLinearMap.ext fun f => hag.closure T.continuous S.continuous (hd f)

theorem masses_pos {N : ℕ} {q : ℝ} {u : X N → ℝ}
    (hq : 0 < q) (h₂ : MemLp u 2 volume) (hQ : MemLp u (ENNReal.ofReal q) volume)
    (hc : Continuous u) (hu : ∀ x, 0 < u x) :
    0 < (∫ x, (u x)^2) ∧ 0 < (∫ x, (u x)^q) := by
  have hi : Integrable (fun x => (u x)^q) volume := by
    simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs, abs_of_pos (hu _)] using
      hQ.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top
  exact ⟨integral_pos_of_integrable_nonneg_ne_zero (hc.pow 2) h₂.integrable_sq
      (fun x => sq_nonneg _) (pow_pos (hu 0) 2).ne',
    integral_pos_of_integrable_nonneg_ne_zero
      (hc.rpow_const (fun x => Or.inl (hu x).ne')) hi
      (fun x => (Real.rpow_pos_of_pos (hu x) q).le) (Real.rpow_pos_of_pos (hu 0) q).ne'⟩

theorem normalized {N : ℕ} {p q : ℝ} {u : X N → ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hq : 2*p < q)
    (hu : ∀ x, 0 < u x) (h₂ : 0 < ∫ x, (u x)^2) (hQ : 0 < ∫ x, (u x)^q) :
    let scale := ((∫ x, (u x)^2)/(∫ x, (u x)^q))^(1/(q-2))
    let length := (scale^2*(∫ x, (u x)^2))^(1/(N : ℝ))
    let ρ := fun x : X N => (scale * u (length • x))^p
    0 < scale ∧ 0 < length ∧ (∫ x, (ρ x)^(2/p)) = 1 ∧ (∫ x, (ρ x)^(q/p)) = 1 := by
  intro scale length ρ
  have hp0 : 0 < p := by linarith
  have hq2 : 0 < q - 2 := by linarith
  have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hs : 0 < scale := by unfold scale; positivity
  have hl : 0 < length := by unfold length; positivity
  have hd : length ^ N = scale^2 * (∫ x, (u x)^2) := by
    unfold length
    rw [← Real.rpow_mul_natCast (by positivity), one_div, inv_mul_cancel₀ hn.ne', Real.rpow_one]
  have he : scale^q * (∫ x, (u x)^q) = scale^2 * (∫ x, (u x)^2) := by
    have hf : scale^(q-2) = (∫ x, (u x)^2)/(∫ x, (u x)^q) := by
      unfold scale
      rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hq2.ne', Real.rpow_one]
    rw [Real.rpow_sub hs, Real.rpow_two, div_eq_div_iff (by positivity) hQ.ne'] at hf
    rw [hf, mul_comm]
  have hscale (d : ℝ) :
      (∫ x, (ρ x)^(d/p)) = scale^d * ((length^N)⁻¹ * (∫ x, (u x)^d)) := by
    have hid (x : X N) : (ρ x)^(d/p) = scale^d * (u (length • x))^d := by
      unfold ρ
      have hh := hu (length • x)
      rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hp0.ne', Real.mul_rpow hs.le hh.le]
    simp_rw [hid]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
      (fun x => (u x)^d) length (hR := hl.le), finrank_euclideanSpace_fin, smul_eq_mul]
  refine ⟨hs,hl,?_,?_⟩
  · rw [hscale, Real.rpow_two, mul_left_comm, ← integral_congr_ae
      (show (fun x => (u x)^2) =ᵐ[volume] (fun x => (u x)^(2:ℝ)) from
        .of_forall fun x => (Real.rpow_two _).symm), ← hd, inv_mul_cancel₀ (by positivity)]
  · rw [hscale, mul_left_comm, he, ← hd, inv_mul_cancel₀ (by positivity)]


/-- Direct consequences of the original ground-state and centered-profile hypotheses.
No normalization, integrability, or density hypotheses are added. -/
theorem frozen_components : (by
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
    ∀ (N : ℕ) (p q : ℝ), 2 ≤ N → 1 < p → p < 2 → 2*p < q →
    let X := EuclideanSpace ℝ (Fin N);
    let L := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure X);
    let n := q/p; let m := 2/p; let bound := min 2 (min (N : ℝ) ((N : ℝ)*(p-1)));
    let R := ((MeasureTheory.volume (Metric.ball (0 : X) 1)).toReal)^(-1/(N : ℝ));
    let κ := (1+(2-m)*(n-2)/2)⁻¹;
    let kernel := fun (α : ℝ) (x : X) => if x=0 then 0 else
      Real.Gamma (((N : ℝ)-α)/2)/(Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2))*‖x‖^(α-(N : ℝ));
    let realises := fun (α : ℝ) (w : X → ℝ) (T : L →L[ℝ] L) =>
      (∀ f g : L, inner ℝ (T f) g = inner ℝ f (T g)) ∧ ∀ h : X → ℝ,
        (∀ k : ℕ, ContDiff ℝ k h) → HasCompactSupport h → ∀ hh : MeasureTheory.MemLp h 2 MeasureTheory.volume,
        ∀ᵐ x ∂MeasureTheory.volume, T (hh.toLp h) x = Real.sqrt (w x)*(∫ y : X, kernel α (x-y)*Real.sqrt (w y)*h y);
    let centered' := fun (u : X → ℝ) => Continuous u ∧ (∀ x, 0 < u x) ∧
      (∃ C : ℝ, ∀ x, u x ≤ C) ∧ (∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ x, u x=g ‖x‖);
    let scale := fun (u : X → ℝ) => ((∫ x : X, (u x)^2)/(∫ x : X, (u x)^q))^(1/(q-2));
    let length := fun (u : X → ℝ) => ((scale u)^2*(∫ x : X, (u x)^2))^(1/(N : ℝ));
    let ρ := fun (u : X → ℝ) (x : X) => (scale u * u (length u • x))^p;
    let actual := fun (α : ℝ) (u : X → ℝ) => target N α p q u ∧ centered' u;
    κ < 1 ∧ 0 < bound ∧ 0 < R ∧
      (∀ (α : ℝ) u, actual α u → 0 < scale u ∧ 0 < length u ∧
        (∫ x : X, (ρ u x)^m)=1 ∧ (∫ x : X, (ρ u x)^n)=1) ∧
      (∀ (α : ℝ) (w : X → ℝ) (T S : L →L[ℝ] L),
        realises α w T → realises α w S → T = S)) := by
  intro target N p q hN hp _hp2 hq X L n m bound R κ kernel realises centered' scale length ρ actual
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp1 : 0 < p-1 := by linarith
  refine ⟨kappa_lt hp hq, ?_, ?_, ?_, ?_⟩
  · unfold bound
    positivity
  · have hv : 0 < (volume (Metric.ball (0 : X) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos _ _ zero_lt_one).ne' (lt_of_le_of_lt
        (measure_mono Metric.ball_subset_closedBall) measure_closedBall_lt_top).ne
    exact Real.rpow_pos_of_pos hv _
  · intro α u hu
    obtain ⟨h2,hQ⟩ := masses_pos (by linarith : 0 < q)
      hu.1.1.1 hu.1.1.2.1 hu.2.1 hu.2.2.1
    exact normalized hN hp hq hu.2.2.1 h2 hQ
  · intro α w T S hT hS
    apply unique_on_tests
    intro h hd hc hh
    filter_upwards [hT.2 h hd hc hh, hS.2 h hd hc hh] with x hx hx' using hx.trans hx'.symm

theorem poisson_mass {N : ℕ} {u V : X N → ℝ} {p q : ℝ}
    (hq : 0 < q) (hu : ∀ x, 0 < u x) (h₂ : MemLp u 2 volume)
    (hQ : MemLp u (ENNReal.ofReal q) volume)
    (he : ∀ᵐ x ∂volume, u x + (u x)^(q-1) = V x * (u x)^(p-1)) :
    (∫ x, V x * |u x|^p) = (∫ x, (u x)^2) + (∫ x, (u x)^q) := by
  have hi : Integrable (fun x => (u x)^q) volume := by
    simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs, abs_of_pos (hu _)] using
      hQ.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top
  rw [← integral_add h₂.integrable_sq hi]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [Real.rpow_sub (hu x), Real.rpow_sub (hu x),Real.rpow_one] at hx
  simp only [abs_of_pos (hu x)]
  have h := (hu x).ne'
  field_simp at hx
  linarith only [hx]

theorem theta_mass {N α p q A B D : ℝ} (hn : 0 < N) (hp : 1 < p) (hq : 2*p < q)
    (hd : D = A + B) (hP : N*(A/2+B/q) - (N+α)*D/(2*p) = 0) :
    let θ := (q*(N+α)-2*N*p)/(N*p*(q-2))
    θ * D = A ∧ (1-θ) * D = B := by
  intro θ
  have hq2 : 0 < q-2 := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have h : θ * D = A := by
    unfold θ
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    field_simp at hP
    rw [hd] at hP ⊢
    linarith only [hP]
  exact ⟨h,by linarith⟩

def riesz (N : ℕ) (α : ℝ) (x : X N) : ℝ :=
  if x=0 then 0 else
    Real.Gamma (((N : ℝ)-α)/2)/(Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2))*‖x‖^(α-(N : ℝ))

theorem riesz_smul {N : ℕ} (α : ℝ) {r : ℝ} (hr : 0 < r) (x : X N) :
    riesz N α (r • x) = r^α / r^N * riesz N α x := by
  by_cases hx : x = 0
  · simp [hx,riesz]
  have hne : r • x ≠ 0 := smul_ne_zero hr.ne' hx
  simp only [riesz,hne,hx,ite_false,norm_smul, Real.norm_eq_abs,abs_of_pos hr,
    Real.mul_rpow hr.le (norm_nonneg x),Real.rpow_sub hr]
  rw [Real.rpow_natCast]
  ring

def rawV {N : ℕ} (α p : ℝ) (u : X N → ℝ) (x : X N) : ℝ :=
  ∫ y : X N, riesz N α (x-y) * |u y|^p

def dens {N : ℕ} (p s r : ℝ) (u : X N → ℝ) (x : X N) : ℝ :=
  (s*u (r • x))^p

def potV {N : ℕ} (α p s r : ℝ) (u : X N → ℝ) (x : X N) : ℝ :=
  ∫ y : X N, riesz N α (x-y) * dens p s r u y

theorem scaled_pot {N : ℕ} {p α r s : ℝ} {u : X N → ℝ} (hu : ∀ x, 0 < u x)
    (hr : 0 < r) (hs : 0 < s) (x : X N) :
    potV α p s r u x = s^p/r^α * rawV α p u (r • x) := by
  let g := fun y => riesz N α (r • x - y) * |u y|^p
  have he (y : X N) :
      riesz N α (x-y) * dens p s r u y = (s^p/r^α * r^N) * g (r • y) := by
    unfold g dens
    rw [← smul_sub, riesz_smul α hr, abs_of_pos (hu _), Real.mul_rpow hs.le (hu _).le]
    field_simp
  unfold potV
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le),
    finrank_euclideanSpace_fin,smul_eq_mul]
  change _ = s^p/r^α * (∫ y, g y)
  field_simp

theorem scaled_energy {N : ℕ} {p α r s : ℝ} {u : X N → ℝ} (hu : ∀ x, 0 < u x)
    (hr : 0 < r) (hs : 0 < s) :
    (∫ x, potV α p s r u x * dens p s r u x) =
      ((s^p)^2 / (r^α * r^N)) * (∫ x, rawV α p u x * |u x|^p) := by
  let g := fun y => rawV α p u y * |u y|^p
  have he (x : X N) : potV α p s r u x * dens p s r u x = ((s^p)^2/r^α)*g (r • x) := by
    unfold g dens
    rw [scaled_pot hu hr hs x,abs_of_pos (hu _), Real.mul_rpow hs.le (hu _).le]
    ring
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le),
    finrank_euclideanSpace_fin,smul_eq_mul]
  change _ = ((s^p)^2 / (r^α * r^N)) * (∫ y, g y)
  ring

theorem scaled_component {N : ℕ} {p α r s v d D A C θ : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hs : 0 < s) (hv : 0 < v)
    (hC : C = ((s^p)^2/(r^α * r^N))*D) (hθ : θ*D = A) (hd : r^N = s^d*A) :
    C * θ * ((s*v)^p)^(d/p-2) = v^d/(r^α*(v^p)^2) := by
  have hA : 0 < A := by
    have ht := hd ▸ pow_pos hr N
    exact pos_of_mul_pos_right ht (by positivity)
  rw [Real.rpow_sub (by positivity : 0 < (s*v)^p), ← Real.rpow_mul (by positivity : 0 ≤ s*v),
    mul_div_cancel₀ _ hp.ne',Real.rpow_two,Real.mul_rpow hs.le hv.le,Real.mul_rpow hs.le hv.le,
    hC,mul_assoc _ D θ,mul_comm D,hθ,hd]
  field_simp

theorem weights_scalar {N : ℕ} {p q α r s v D A B C θ : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hs : 0 < s) (hv : 0 < v)
    (hC : C = ((s^p)^2/(r^α * r^N))*D) (hθ : θ*D = A) (hθ' : (1-θ)*D = B)
    (hd : r^N = s^(2:ℝ)*A) (hd' : r^N = s^q*B) :
    (C*(θ*(2/p-1)*((s*v)^p)^(2/p-2)+(1-θ)*(q/p-1)*((s*v)^p)^(q/p-2)))⁻¹ =
      r^α * (p*v^(2*p-2)/((2-p)+(q-p)*v^(q-2))) := by
  have ha := scaled_component hp hr hs hv hC hθ hd
  have hb := scaled_component hp hr hs hv hC hθ' hd'
  have hg : v^(2*p-2) = (v^p)^2/v^2 := by
    rw [Real.rpow_sub hv, mul_comm (2:ℝ) p,Real.rpow_mul hv.le, Real.rpow_two,Real.rpow_two]
  have hf : v^(q-2) = v^q/v^2 := by rw [Real.rpow_sub hv,Real.rpow_two]
  rw [hg,hf]
  have hid :
      C*(θ*(2/p-1)*((s*v)^p)^(2/p-2)+(1-θ)*(q/p-1)*((s*v)^p)^(q/p-2)) =
      ((2-p)+(q-p)*(v^q/v^2))/(r^α*(p*((v^p)^2/v^2))) := by
    calc
      _ = (2/p-1)*(v^(2:ℝ)/(r^α*(v^p)^2))+(q/p-1)*(v^q/(r^α*(v^p)^2)) := by
        rw [← ha, ← hb]
        ring
      _ = _ := by rw [Real.rpow_two]; field_simp
  rw [hid, inv_div, mul_div_assoc]

theorem length_eqs {N : ℕ} {q A B : ℝ} (hN : 2 ≤ N) (hq : 2 < q)
    (ha : 0 < A) (hb : 0 < B) :
    let s := (A/B)^(1/(q-2))
    let r := (s^2*A)^(1/(N:ℝ))
    0 < s ∧ 0 < r ∧ r^N = s^(2:ℝ)*A ∧ r^N = s^q*B := by
  intro s r
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hs : 0 < s := by unfold s; positivity
  have hr : 0 < r := by unfold r; positivity
  have hd : r ^ N = s^2 * A := by
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity), one_div, inv_mul_cancel₀ hn.ne', Real.rpow_one]
  have hf : s^(q-2) = A/B := by
    unfold s
    rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ (sub_pos.mpr hq).ne', Real.rpow_one]
  rw [Real.rpow_sub hs, Real.rpow_two, div_eq_div_iff (by positivity) hb.ne'] at hf
  exact ⟨hs,hr,by rw [Real.rpow_two,hd],by rw [hd,hf,mul_comm]⟩

theorem frozen_weight : (by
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
    ∀ (N : ℕ) (p q : ℝ), 2 ≤ N → 1 < p → p < 2 → 2*p < q →
    let X := EuclideanSpace ℝ (Fin N);
    let n := q/p; let m := 2/p;
    let kernel := fun (α : ℝ) (x : X) => if x=0 then 0 else
      Real.Gamma (((N : ℝ)-α)/2)/(Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2))*‖x‖^(α-(N : ℝ));
    let centered' := fun (u : X → ℝ) => Continuous u ∧ (∀ x, 0 < u x) ∧
      (∃ C : ℝ, ∀ x, u x ≤ C) ∧ (∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ x, u x=g ‖x‖);
    let scale := fun (u : X → ℝ) => ((∫ x : X, (u x)^2)/(∫ x : X, (u x)^q))^(1/(q-2));
    let length := fun (u : X → ℝ) => ((scale u)^2*(∫ x : X, (u x)^2))^(1/(N : ℝ));
    let ρ := fun (u : X → ℝ) (x : X) => (scale u * u (length u • x))^p;
    let θ := fun (α : ℝ) => (q*((N : ℝ)+α)-2*(N : ℝ)*p)/((N : ℝ)*p*(q-2));
    let potential := fun (α : ℝ) (u : X → ℝ) (x : X) => ∫ y : X, kernel α (x-y)*ρ u y;
    let C := fun (α : ℝ) (u : X → ℝ) => ∫ x : X, potential α u x*ρ u x;
    let W := fun (α : ℝ) (u : X → ℝ) (x : X) => (C α u*(θ α*(m-1)*(ρ u x)^(m-2)+(1-θ α)*(n-1)*(ρ u x)^(n-2)))⁻¹;
    let Wo := fun (u : X → ℝ) (x : X) => p*(u x)^(2*p-2)/((2-p)+(q-p)*(u x)^(q-2));
    let actual := fun (α : ℝ) (u : X → ℝ) => target N α p q u ∧ centered' u;
    ∀ (α : ℝ) u, actual α u → ∀ x, W α u x = (length u)^α * Wo u (length u • x)) := by
  intro target N p q hN hp _hp2 hq X n m kernel centered' scale length ρ θ potential C W Wo actual α u hu x
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpos : ∀ x, 0 < u x := hu.2.2.1
  have h₂ : MemLp u 2 volume := hu.1.1.1
  have hQ : MemLp u (ENNReal.ofReal q) volume := hu.1.1.2.1
  have he : ∀ᵐ x ∂volume, u x + (u x)^(q-1) = rawV α p u x * (u x)^(p-1) := hu.1.2.2.1
  let D := ∫ x, rawV α p u x * |u x|^p
  let A := ∫ x, (u x)^2
  let B := ∫ x, (u x)^q
  have hP : (N:ℝ)*((∫ x, |u x|^2)/2+(∫ x, |u x|^q)/q)-((N:ℝ)+α)*D/(2*p)=0 :=
    hu.1.1.2.2.2
  simp only [abs_of_pos (hpos _)] at hP
  have hd : D = A+B := poisson_mass hq0 hpos h₂ hQ he
  obtain ⟨hθ,hθ'⟩ := theta_mass hn hp hq hd hP
  obtain ⟨ha,hb⟩ := masses_pos hq0 h₂ hQ hu.2.1 hpos
  obtain ⟨hs,hr,hA,hB⟩ := length_eqs hN (by linarith : 2 < q) ha hb
  have hC : C α u = ((scale u ^ p)^2 / (length u ^ α * length u ^ N))*D :=
    scaled_energy hpos hr hs
  exact weights_scalar hp0 hr hs (hpos (length u • x)) hC hθ hθ' hA hB

open Filter Topology

theorem radial_majorant {N : ℕ} [NeZero N] {u : X N → ℝ} (hu : ∀ x, 0 < u x)
    (hbound : ∃ C : ℝ, ∀ x, u x ≤ C)
    (hr : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ x, u x=g ‖x‖)
    (a z : X N) : ∃ M : ℝ, 0 < M ∧ ∀ x : X N, ‖x‖ ≤ ‖a‖+1 → ∀ y : X N,
      u (x-y) ≤ M * u (z - (1/2:ℝ) • y) := by
  obtain ⟨C,hC⟩ := hbound
  obtain ⟨g,hg,he⟩ := hr
  obtain ⟨w,hw⟩ := exists_norm_eq (X N) (by positivity : 0 ≤ 2*‖z‖+‖a‖+1)
  have hmono {v w : X N} (h : ‖v‖ ≤ ‖w‖) : u w ≤ u v := by
    rw [he w,he v]
    exact hg (norm_nonneg _) (norm_nonneg _) h
  refine ⟨max 1 (C/u w),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x hx y
  have hz : ‖z - (1/2:ℝ) • y‖ ≤ ‖z‖ + (1/2)*‖y‖ := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      using norm_sub_le z ((1/2:ℝ) • y)
  by_cases h : ‖z - (1/2:ℝ) • y‖ ≤ ‖x-y‖
  · exact (hmono h).trans (le_mul_of_one_le_left (hu _).le (le_max_left _ _))
  have hl : ‖y‖-‖x‖ ≤ ‖x-y‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have hsmall : ‖z - (1/2:ℝ) • y‖ ≤ ‖w‖ := by linarith
  calc
    _ ≤ C := hC _
    _ ≤ max 1 (C/u w) * u w := (div_le_iff₀ (hu w)).mp (le_max_right _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmono hsmall) (le_trans zero_le_one (le_max_left _ _))

theorem rawV_shift {N : ℕ} {u : X N → ℝ} (hu : ∀ x, 0 < u x)
    (α p : ℝ) (x : X N) :
    rawV α p u x = ∫ y, riesz N α y * (u (x-y))^p := by
  unfold rawV
  rw [← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel,abs_of_pos (hu _)]

theorem rawV_continuous {N : ℕ} [NeZero N] {u : X N → ℝ} {p α : ℝ}
    (hp : 0 < p) (hu : ∀ x, 0 < u x) (hc : Continuous u)
    (hbound : ∃ C : ℝ, ∀ x, u x ≤ C)
    (hr : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ x, u x=g ‖x‖)
    {z : X N} (hz : rawV α p u z ≠ 0) : Continuous (rawV α p u) := by
  have hi : Integrable (fun y => riesz N α y * (u (z-y))^p) volume := by
    by_contra h
    apply hz
    rw [rawV_shift hu,integral_undef h]
  have hhalf : Integrable (fun y => riesz N α y * (u (z - (1/2:ℝ) • y))^p) volume := by
    let d := (1/2:ℝ)^α / (1/2:ℝ)^N
    have hd : 0 < d := by unfold d; positivity
    have hh := (hi.comp_smul (by norm_num : (1/2:ℝ) ≠ 0)).const_mul d⁻¹
    apply hh.congr
    filter_upwards with y
    simp only [riesz_smul α (by norm_num : (0:ℝ) < 1/2), ← mul_assoc]
    change d⁻¹ * d * _ * _ = _
    rw [inv_mul_cancel₀ hd.ne',one_mul]
  have hm : Measurable (riesz N α) := by
    unfold riesz
    refine Measurable.ite (by measurability) measurable_const ?_
    exact measurable_const.mul (measurable_norm.pow_const (α-(N:ℝ)))
  rw [show rawV α p u = (fun x => ∫ y, riesz N α y * (u (x-y))^p) from funext (rawV_shift hu α p)]
  refine continuous_iff_continuousAt.mpr (fun a => ?_)
  obtain ⟨M,hM,hdom⟩ := radial_majorant hu hbound hr a z
  refine continuousAt_of_dominated ?_ ?_ (hhalf.norm.const_mul (M^p)) ?_
  · filter_upwards with x
    exact (hm.mul ((hc.measurable.comp (measurable_const.sub measurable_id)).pow_const _)).aestronglyMeasurable
  · filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (by linarith : ‖a‖ < ‖a‖ + 1))] with x hx
    filter_upwards with y
    have hle := Real.rpow_le_rpow (hu _).le (hdom x hx.le y) hp.le
    rw [Real.mul_rpow hM.le (hu _).le] at hle
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (hu _) p)]
    rw [mul_left_comm (M^p)]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  · filter_upwards with y
    exact (continuous_const.mul
      ((hc.comp (continuous_id.sub continuous_const)).rpow_const
        (fun x => Or.inr hp.le))).continuousAt

theorem rawV_euler {N : ℕ} [NeZero N] {u : X N → ℝ} {p q α : ℝ}
    (hp : 0 < p) (hu : ∀ x, 0 < u x) (hc : Continuous u)
    (hbound : ∃ C : ℝ, ∀ x, u x ≤ C)
    (hr : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ x, u x=g ‖x‖)
    (he : ∀ᵐ x ∂volume, u x + (u x)^(q-1) = rawV α p u x * (u x)^(p-1)) (x : X N) :
    rawV α p u x * (u x)^p = (u x)^2 + (u x)^q := by
  obtain ⟨z,hz⟩ := he.exists
  have hne : rawV α p u z ≠ 0 := by
    intro h
    rw [h,zero_mul] at hz
    exact (add_pos (hu z) (Real.rpow_pos_of_pos (hu z) (q-1))).ne' hz
  have hv := rawV_continuous hp hu hc hbound hr hne
  have hfun : (fun y => u y + (u y)^(q-1)) = (fun y => rawV α p u y * (u y)^(p-1)) :=
    Measure.eq_of_ae_eq he
      (hc.add (hc.rpow_const (fun y => Or.inl (hu y).ne')))
      (hv.mul (hc.rpow_const (fun y => Or.inl (hu y).ne')))
  have hx := congrFun hfun x
  simp only [Real.rpow_sub (hu x),Real.rpow_one] at hx
  have h := (hu x).ne'
  field_simp at hx
  linarith only [hx]

theorem pot_component {N : ℕ} {p α r s v d D A C θ : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hs : 0 < s) (hv : 0 < v)
    (hC : C = ((s^p)^2/(r^α * r^N))*D) (hθ : θ*D = A) (hd : r^N = s^d*A) :
    C * θ * ((s*v)^p)^(d/p-1) = s^p/r^α * (v^d/v^p) := by
  have hA : 0 < A := by
    have ht := hd ▸ pow_pos hr N
    exact pos_of_mul_pos_right ht (by positivity)
  rw [Real.rpow_sub (by positivity : 0 < (s*v)^p), ← Real.rpow_mul (by positivity : 0 ≤ s*v),
    mul_div_cancel₀ _ hp.ne',Real.rpow_one,Real.mul_rpow hs.le hv.le,Real.mul_rpow hs.le hv.le,
    hC,mul_assoc _ D θ,mul_comm D,hθ,hd]
  field_simp

theorem pot_scalar {N : ℕ} {p q α r s v D A B C θ V : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hs : 0 < s) (hv : 0 < v)
    (hC : C = ((s^p)^2/(r^α * r^N))*D) (hθ : θ*D = A) (hθ' : (1-θ)*D = B)
    (hd : r^N = s^(2:ℝ)*A) (hd' : r^N = s^q*B)
    (he : V * v^p = v^2+v^q) :
    s^p / r^α * V = C * (θ*((s*v)^p)^(2/p-1) + (1-θ)*((s*v)^p)^(q/p-1)) := by
  rw [mul_add, ← mul_assoc C θ, ← mul_assoc C (1-θ),pot_component hp hr hs hv hC hθ hd,
    pot_component hp hr hs hv hC hθ' hd',Real.rpow_two, ← mul_add, ← add_div, ← he,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hv p).ne']

theorem frozen_potential : (by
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
    ∀ (N : ℕ) (p q : ℝ), 2 ≤ N → 1 < p → p < 2 → 2*p < q →
    let X := EuclideanSpace ℝ (Fin N);
    let n := q/p; let m := 2/p;
    let kernel := fun (α : ℝ) (x : X) => if x=0 then 0 else
      Real.Gamma (((N : ℝ)-α)/2)/(Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2))*‖x‖^(α-(N : ℝ));
    let centered' := fun (u : X → ℝ) => Continuous u ∧ (∀ x, 0 < u x) ∧
      (∃ C : ℝ, ∀ x, u x ≤ C) ∧ (∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ x, u x=g ‖x‖);
    let scale := fun (u : X → ℝ) => ((∫ x : X, (u x)^2)/(∫ x : X, (u x)^q))^(1/(q-2));
    let length := fun (u : X → ℝ) => ((scale u)^2*(∫ x : X, (u x)^2))^(1/(N : ℝ));
    let ρ := fun (u : X → ℝ) (x : X) => (scale u * u (length u • x))^p;
    let θ := fun (α : ℝ) => (q*((N : ℝ)+α)-2*(N : ℝ)*p)/((N : ℝ)*p*(q-2));
    let potential := fun (α : ℝ) (u : X → ℝ) (x : X) => ∫ y : X, kernel α (x-y)*ρ u y;
    let C := fun (α : ℝ) (u : X → ℝ) => ∫ x : X, potential α u x*ρ u x;
    let actual := fun (α : ℝ) (u : X → ℝ) => target N α p q u ∧ centered' u;
    ∀ (α : ℝ) u, actual α u → ∀ x, potential α u x=C α u*(θ α*(ρ u x)^(m-1)+(1-θ α)*(ρ u x)^(n-1))) := by
  intro target N p q hN hp _hp2 hq X n m kernel centered' scale length ρ θ potential C actual α u hu x
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpos : ∀ x, 0 < u x := hu.2.2.1
  have h₂ : MemLp u 2 volume := hu.1.1.1
  have hQ : MemLp u (ENNReal.ofReal q) volume := hu.1.1.2.1
  have he : ∀ᵐ x ∂volume, u x + (u x)^(q-1) = rawV α p u x * (u x)^(p-1) := hu.1.2.2.1
  let D := ∫ x, rawV α p u x * |u x|^p
  let A := ∫ x, (u x)^2
  let B := ∫ x, (u x)^q
  have hP : (N:ℝ)*((∫ x, |u x|^2)/2+(∫ x, |u x|^q)/q)-((N:ℝ)+α)*D/(2*p)=0 :=
    hu.1.1.2.2.2
  simp only [abs_of_pos (hpos _)] at hP
  have hd : D = A+B := poisson_mass hq0 hpos h₂ hQ he
  obtain ⟨hθ,hθ'⟩ := theta_mass hn hp hq hd hP
  obtain ⟨ha,hb⟩ := masses_pos hq0 h₂ hQ hu.2.1 hpos
  obtain ⟨hs,hr,hA,hB⟩ := length_eqs hN (by linarith : 2 < q) ha hb
  have hC : C α u = ((scale u ^ p)^2 / (length u ^ α * length u ^ N))*D :=
    scaled_energy hpos hr hs
  let _ : NeZero N := ⟨by omega⟩
  have hel := rawV_euler hp0 hpos hu.2.1 hu.2.2.2.1 hu.2.2.2.2 he (length u • x)
  exact (scaled_pot (p := p) (α := α) hpos hr hs x).trans
    (pot_scalar hp0 hr hs (hpos (length u • x)) hC hθ hθ' hA hB hel)

end TF046
end

open MeasureTheory Function Real Set
noncomputable section
namespace TF046S
abbrev X (N : ℕ) := EuclideanSpace ℝ (Fin N)
abbrev L (N : ℕ) := Lp ℝ 2 (volume : Measure (X N))
abbrev μ (N : ℕ) : Measure (X N × X N) := (volume : Measure (X N)).prod volume
variable {N : ℕ}

structure Schur (N : ℕ) where
  A : X N → X N → ℝ
  B : X N → X N → ℝ
  c : ℝ
  cp : 0 < c
  Am : Measurable (uncurry A)
  Bm : Measurable (uncurry B)
  sym : ∀ x y, A x y = A y x
  pos : ∀ x y, 0 ≤ B x y
  sq : ∀ x y, A x y ^ 2 = B x y * B y x
  row : ∀ x, Integrable (B x) volume
  mass : ∀ x, (∫ y, B x y) ≤ c

namespace Schur
variable (S : Schur N)

def Q (f : L N) (z : X N × X N) := S.B z.2 z.1 * f z.2 ^ 2
def op (f : L N) (x : X N) := ∫ y, S.A x y * f y

theorem Q_nn (f : L N) (z : X N × X N) : 0 ≤ S.Q f z :=
  mul_nonneg (S.pos _ _) (sq_nonneg _)

theorem Q_meas (f : L N) : AEStronglyMeasurable (S.Q f) (μ N) :=
  (S.Bm.comp measurable_swap).aestronglyMeasurable.mul
    (Lp.memLp f).integrable_sq.aestronglyMeasurable.comp_snd

theorem Q_row (f : L N) (y : X N) : Integrable (fun x => S.Q f (x,y)) volume :=
  (S.row y).mul_const (f y ^ 2)

theorem Q_upper (f : L N) (y : X N) :
    (∫ x, S.Q f (x,y)) ≤ S.c * f y ^ 2 := by
  simp only [Q]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (S.mass y) (sq_nonneg _)

theorem Q_int (f : L N) : Integrable (S.Q f) (μ N) := by
  apply (integrable_prod_iff' (S.Q_meas f)).mpr
  refine ⟨.of_forall (S.Q_row f), ?_⟩
  have hm : AEStronglyMeasurable (fun z : X N × X N => S.Q f (z.2,z.1)) (μ N) :=
    S.Bm.aestronglyMeasurable.mul (Lp.memLp f).integrable_sq.aestronglyMeasurable.comp_fst
  apply ((Lp.memLp f).integrable_sq.const_mul S.c).mono' hm.norm.integral_prod_right'
  filter_upwards with y
  simp only [Real.norm_eq_abs, abs_of_nonneg (S.Q_nn f _)]
  rw [abs_of_nonneg (integral_nonneg (fun x => S.Q_nn f (x,y)))]
  exact S.Q_upper f y

theorem Q_total (f : L N) : (∫ z, S.Q f z ∂μ N) ≤ S.c * (∫ y, f y ^ 2) := by
  rw [integral_prod_symm _ (S.Q_int f), ← integral_const_mul]
  exact integral_mono (S.Q_int f).integral_prod_right
    ((Lp.memLp f).integrable_sq.const_mul S.c) (S.Q_upper f)

theorem young (x y : X N) (a b : ℝ) :
    |2 * S.A x y * a * b| ≤ S.B x y * a^2 + S.B y x * b^2 := by
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (S.pos _ _) (sq_nonneg _))
    (mul_nonneg (S.pos _ _) (sq_nonneg _)))
  rw [sq_abs,mul_pow,mul_pow,mul_pow,S.sq]
  linarith only [sq_nonneg (S.B x y * a^2 - S.B y x * b^2)]

theorem A_row (x : X N) : Measurable (S.A x) :=
  S.Am.comp (measurable_const.prodMk measurable_id)

theorem A_int (f : L N) : ∀ᵐ x ∂volume, Integrable (fun y => S.A x y * f y) volume := by
  filter_upwards [(S.Q_int f).prod_right_ae] with x hx
  apply ((S.row x).add hx).mono' ((S.A_row x).aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
  filter_upwards with y
  change ‖S.A x y * f y‖ ≤ S.B x y + S.B y x * f y ^ 2
  rw [Real.norm_eq_abs]
  have hh := S.young x y 1 (f y)
  rw [mul_one, mul_assoc, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),one_pow,mul_one] at hh
  linarith only [hh,abs_nonneg (S.A x y * f y)]

theorem op_meas (f : L N) : AEStronglyMeasurable (S.op f) volume :=
  (S.Am.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable.comp_snd).integral_prod_right'

theorem op_sq (f : L N) :
    ∀ᵐ x ∂volume, (S.op f x)^2 ≤ S.c * (∫ y, S.Q f (x,y)) := by
  filter_upwards [(S.Q_int f).prod_right_ae, S.A_int f] with x hx hi
  let a := S.op f x
  have hineq : (∫ y, 2 * a * S.c * (S.A x y * f y)) ≤
      ∫ y, a^2 * S.B x y + S.c^2 * S.Q f (x,y) := by
    apply integral_mono (hi.const_mul (2*a*S.c))
      (((S.row x).const_mul (a^2)).add (hx.const_mul (S.c^2)))
    intro y
    change 2*a*S.c*(S.A x y*f y) ≤ a^2*S.B x y + S.c^2*(S.B y x * f y^2)
    linarith only [(le_abs_self _).trans (S.young x y a (S.c*f y))]
  rw [integral_const_mul, integral_add ((S.row x).const_mul (a^2)) (hx.const_mul (S.c^2)),
    integral_const_mul, integral_const_mul] at hineq
  change 2 * a * S.c * a ≤ _ at hineq
  change a^2 ≤ _
  apply le_of_mul_le_mul_left _ S.cp
  linarith only [hineq, mul_le_mul_of_nonneg_left (S.mass x) (sq_nonneg a)]

theorem op_mem (f : L N) : MemLp (S.op f) 2 volume := by
  rw [memLp_two_iff_integrable_sq (S.op_meas f)]
  refine ((S.Q_int f).integral_prod_left.const_mul S.c).mono'
    ((S.op_meas f).aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable ?_
  filter_upwards [S.op_sq f] with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (S.op f x))] using hx

theorem op_bound (f : L N) : (∫ x, S.op f x ^ 2) ≤ S.c^2 * (∫ x, f x ^ 2) := by
  have hh := integral_mono_ae (S.op_mem f).integrable_sq
      ((S.Q_int f).integral_prod_left.const_mul S.c) (S.op_sq f)
  rw [integral_const_mul, ← integral_prod _ (S.Q_int f)] at hh
  apply hh.trans
  rw [pow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left (S.Q_total f) S.cp.le

def lift (f : L N) : L N := (S.op_mem f).toLp _
theorem lift_ae (f : L N) : S.lift f =ᵐ[volume] S.op f := (S.op_mem f).coeFn_toLp

theorem lift_add (f g : L N) : S.lift (f+g) = S.lift f + S.lift g := by
  apply Lp.ext
  filter_upwards [S.lift_ae (f+g), Lp.coeFn_add (S.lift f) (S.lift g),
    S.lift_ae f,S.lift_ae g,S.A_int f,S.A_int g] with x hfg hsum hf hg hi hj
  rw [hfg,hsum,Pi.add_apply,hf,hg]
  unfold op
  rw [← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g] with y hy
  rw [hy,Pi.add_apply,mul_add]

theorem lift_smul (a : ℝ) (f : L N) : S.lift (a • f) = a • S.lift f := by
  apply Lp.ext
  filter_upwards [S.lift_ae (a • f), Lp.coeFn_smul a (S.lift f),
    S.lift_ae f] with x haf hs hf
  rw [haf,hs,Pi.smul_apply,hf,smul_eq_mul]
  unfold op
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a f] with y hy
  rw [hy,Pi.smul_apply,smul_eq_mul,mul_left_comm]

def linear : L N →ₗ[ℝ] L N where
  toFun := S.lift
  map_add' := S.lift_add
  map_smul' := S.lift_smul

theorem L_sq (f : L N) : ‖f‖^2 = (∫ x, f x ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial,pow_two]

theorem lift_norm (f : L N) : ‖S.lift f‖ ≤ S.c * ‖f‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg S.cp.le (norm_nonneg _))
  rw [L_sq, mul_pow, L_sq]
  apply le_trans _ (S.op_bound f)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [S.lift_ae f] with x hx
  rw [hx]

def operator : L N →L[ℝ] L N := S.linear.mkContinuous S.c S.lift_norm

theorem operator_ae (f : L N) : S.operator f =ᵐ[volume] S.op f := S.lift_ae f

theorem bilinear (f g : L N) :
    Integrable (uncurry (fun x y => S.A x y * g x * f y)) (μ N) := by
  refine ((S.Q_int g).swap.add (S.Q_int f)).mono'
    ((S.Am.aestronglyMeasurable.mul (Lp.memLp g).aestronglyMeasurable.comp_fst).mul
      (Lp.memLp f).aestronglyMeasurable.comp_snd) ?_
  filter_upwards with z
  rcases z with ⟨x,y⟩
  change ‖S.A x y * g x * f y‖ ≤ S.B x y * g x^2 + S.B y x * f y^2
  have hh := S.young x y (g x) (f y)
  rw [mul_assoc 2,mul_assoc 2,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  rw [Real.norm_eq_abs]
  linarith only [hh,abs_nonneg (S.A x y*g x*f y)]

theorem symmetric (f g : L N) :
    inner ℝ (S.operator f) g = inner ℝ f (S.operator g) := by
  simp only [L2.inner_def,RCLike.inner_apply,conj_trivial]
  calc
    _ = ∫ x, ∫ y, S.A x y * g x * f y := by
      apply integral_congr_ae
      filter_upwards [S.operator_ae f] with x hx
      rw [hx,op,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      ring
    _ = ∫ y, ∫ x, S.A x y * g x * f y := integral_integral_swap (S.bilinear f g)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [S.operator_ae g] with y hy
      rw [hy,op,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      rw [S.sym x y]

end Schur


end TF046S
end

open MeasureTheory Function Real Set TF046
noncomputable section
namespace TF046S
variable {N : ℕ}

def Schur.dil (S : Schur N) {r : ℝ} (hr : 0 < r) : Schur N where
  A x y := r^N * S.A (r • x) (r • y)
  B x y := r^N * S.B (r • x) (r • y)
  c := S.c
  cp := S.cp
  Am := measurable_const.mul (S.Am.comp
    (show Measurable (fun z : X N × X N => (r • z.1,r • z.2)) by fun_prop))
  Bm := measurable_const.mul (S.Bm.comp
    (show Measurable (fun z : X N × X N => (r • z.1,r • z.2)) by fun_prop))
  sym := fun x y => by rw [S.sym]
  pos := fun x y => mul_nonneg (pow_nonneg hr.le _) (S.pos _ _)
  sq := fun x y => by rw [mul_pow,S.sq]; ring
  row := fun x => ((S.row (r • x)).comp_smul hr.ne').const_mul (r^N)
  mass := fun x => by
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume (S.B (r • x)) r (hR := hr.le),
      finrank_euclideanSpace_fin,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    exact S.mass _

theorem Schur.intertwine (S : Schur N) {r : ℝ} (hr : 0 < r) (a : ℝ)
    (f g : L N) (hg : ∀ᵐ x ∂volume, g x = a*f (r • x)) :
    ∀ᵐ x ∂volume, (S.dil hr).operator g x = a*S.operator f (r • x) := by
  have hq := (volume : Measure (X N)).quasiMeasurePreserving_smul hr.ne'
  filter_upwards [(S.dil hr).operator_ae g, hq.ae (S.operator_ae f)] with x hx hy
  change S.operator f (r • x) = S.op f (r • x) at hy
  rw [hx,hy]
  let F := fun z => S.A (r • x) z * f z
  calc
    _ = ∫ y, (a*r^N) * F (r • y) := by
      apply integral_congr_ae
      filter_upwards [hg] with y he
      change r^N * S.A (r • x) (r • y) * g y = _
      unfold F
      rw [he]
      ring
    _ = a*S.op f (r • x) := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume F r (hR := hr.le),
        finrank_euclideanSpace_fin, smul_eq_mul, mul_assoc a, ← mul_assoc (r^N),
        mul_inv_cancel₀ (by positivity),one_mul]
      rfl

def weighted (α : ℝ) (w : X N → ℝ) (x y : X N) :=
  Real.sqrt (w x) * riesz N α (x-y) * Real.sqrt (w y)

theorem weighted_dil {r α : ℝ} {w w' : X N → ℝ} (hr : 0 < r)
    (hw : ∀ x, w' x = r^α * w (r • x)) (x y : X N) :
    r^N * weighted α w (r • x) (r • y) = weighted α w' x y := by
  have hr' := Real.rpow_pos_of_pos hr α
  unfold weighted
  rw [← smul_sub,riesz_smul α hr,hw x,hw y,Real.sqrt_mul hr'.le,Real.sqrt_mul hr'.le]
  field_simp
  linear_combination -(Real.sqrt (w (r • x)) * riesz N α (x-y) * Real.sqrt (w (r • y))) *
    (Real.sq_sqrt hr'.le)

def realisesW (α : ℝ) (w : X N → ℝ) (T : L N →L[ℝ] L N) : Prop :=
  (∀ f g : L N, inner ℝ (T f) g = inner ℝ f (T g)) ∧ ∀ h : X N → ℝ,
    (∀ k : ℕ, ContDiff ℝ k h) → HasCompactSupport h → ∀ hh : MemLp h 2 volume,
    ∀ᵐ x ∂volume, T (hh.toLp h) x = Real.sqrt (w x)*(∫ y : X N, riesz N α (x-y)*Real.sqrt (w y)*h y)

theorem Schur.realises (S : Schur N) {α : ℝ} {w : X N → ℝ} (he : S.A = weighted α w) :
    realisesW α w S.operator := by
  refine ⟨S.symmetric,?_⟩
  intro h _ _ hh
  filter_upwards [S.operator_ae (hh.toLp h)] with x hx
  rw [hx, Schur.op, he, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hh.coeFn_toLp] with y hy
  rw [hy,weighted]
  ring

def wo (p q : ℝ) (v : ℝ) := p*v^(2*p-2)/((2-p)+(q-p)*v^(q-2))

theorem wo_pos {p q v : ℝ} (hp : 1 < p) (hp' : p < 2) (hq : 2*p < q) (hv : 0 < v) :
    0 < wo p q v := by
  have ha : 0 < 2-p := by linarith
  have hb : 0 < q-p := by linarith
  have hc : 0 < p := by linarith
  unfold wo
  positivity

theorem wo_mass {p q v V : ℝ} (hp : 1 < p) (hp' : p < 2) (hq : 2*p < q) (hv : 0 < v)
    (he : V*v^p = v^2 + v^q) : (wo p q v / v^p) * V ≤ p/(2-p) := by
  have ha : 0 < 2-p := by linarith
  have hb : 0 < q-p := by linarith
  have hc : 0 < p := by linarith
  have hq' : 2-p ≤ q-p := by linarith
  have he' := (eq_div_iff (Real.rpow_pos_of_pos hv p).ne').mpr he
  unfold wo
  rw [he',Real.rpow_sub hv,Real.rpow_two,mul_comm (2:ℝ) p,Real.rpow_mul hv.le,
    Real.rpow_two,Real.rpow_sub hv,Real.rpow_two]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hq' (Real.rpow_pos_of_pos hv q).le]

theorem riesz_sym (α : ℝ) (x y : X N) : riesz N α (x-y) = riesz N α (y-x) := by
  unfold riesz
  rw [norm_sub_rev]
  simp only [sub_eq_zero,eq_comm]

theorem riesz_pos {α : ℝ} (hα : 0 < α) (hn : α < (N:ℝ)) (x : X N) : 0 ≤ riesz N α x := by
  unfold riesz
  split
  · exact le_rfl
  have h₁ := Real.Gamma_pos_of_pos (by linarith : 0 < ((N:ℝ)-α)/2)
  have h₂ := Real.Gamma_pos_of_pos (by linarith : 0 < α/2)
  positivity

theorem riesz_meas (N : ℕ) (α : ℝ) : Measurable (riesz N α) := by
  unfold riesz
  refine Measurable.ite (by measurability) measurable_const ?_
  exact measurable_const.mul (measurable_norm.pow_const (α-(N:ℝ)))

theorem make_schur {p q α : ℝ} {u : X N → ℝ}
    (hp : 1 < p) (hp' : p < 2) (hq : 2*p < q) (hα : 0 < α) (hn : α < (N:ℝ))
    (hu : ∀ x, 0 < u x) (hc : Continuous u)
    (he : ∀ x, rawV α p u x * (u x)^p = (u x)^2 + (u x)^q) :
    ∃ S : Schur N, S.A = weighted α (fun x => wo p q (u x)) ∧ S.c = p/(2-p) := by
  let w := fun x => wo p q (u x)
  have hw (x) : 0 < w x := wo_pos hp hp' hq (hu x)
  have hm : Measurable w := by
    unfold w wo
    fun_prop
  have hK : Measurable (fun z : X N × X N => riesz N α (z.1-z.2)) :=
    (riesz_meas N α).comp (measurable_fst.sub measurable_snd)
  have hMeasA : Measurable (uncurry (weighted α w)) :=
    ((hm.comp measurable_fst).sqrt.mul hK).mul (hm.comp measurable_snd).sqrt
  let B := fun x y => (w x/(u x)^p) * (riesz N α (x-y) * |u y|^p)
  have hMeasB : Measurable (uncurry B) :=
    ((hm.comp measurable_fst).div ((hc.measurable.comp measurable_fst).pow_const p)).mul
      (hK.mul ((hc.measurable.comp measurable_snd).abs.pow_const p))
  have hpos : 0 < p/(2-p) := div_pos (by linarith) (by linarith)
  refine ⟨⟨weighted α w,B,p/(2-p),hpos,hMeasA,hMeasB,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro x y
    unfold weighted
    rw [riesz_sym α x y]
    ring
  · intro x y
    exact mul_nonneg (div_nonneg (hw x).le (Real.rpow_pos_of_pos (hu x) p).le)
      (mul_nonneg (riesz_pos hα hn _) (Real.rpow_nonneg (abs_nonneg _) _))
  · intro x y
    unfold weighted B
    rw [riesz_sym α y x,abs_of_pos (hu x),abs_of_pos (hu y),mul_pow,mul_pow,
      Real.sq_sqrt (hw x).le,Real.sq_sqrt (hw y).le]
    have hux := hu x
    have huy := hu y
    field_simp
  · intro x
    have hi : Integrable (fun y => riesz N α (x-y)*|u y|^p) volume := by
      by_contra hh
      have hh' : rawV α p u x = 0 := integral_undef hh
      have hx := he x
      rw [hh',zero_mul] at hx
      exact (add_pos (pow_pos (hu x) 2) (Real.rpow_pos_of_pos (hu x) q)).ne hx
    exact hi.const_mul (w x/(u x)^p)
  · intro x
    unfold B
    rw [integral_const_mul]
    exact wo_mass hp hp' hq (hu x) (he x)

theorem frozen_operators : (by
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
    ∀ (N : ℕ) (p q : ℝ), 2 ≤ N → 1 < p → p < 2 → 2*p < q →
    let X := EuclideanSpace ℝ (Fin N);
    let L := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure X);
    let n := q/p; let m := 2/p; let bound := min 2 (min (N : ℝ) ((N : ℝ)*(p-1)));
    let kernel := fun (α : ℝ) (x : X) => if x=0 then 0 else
      Real.Gamma (((N : ℝ)-α)/2)/(Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2))*‖x‖^(α-(N : ℝ));
    let realises := fun (α : ℝ) (w : X → ℝ) (T : L →L[ℝ] L) =>
      (∀ f g : L, inner ℝ (T f) g = inner ℝ f (T g)) ∧ ∀ h : X → ℝ,
        (∀ k : ℕ, ContDiff ℝ k h) → HasCompactSupport h → ∀ hh : MeasureTheory.MemLp h 2 MeasureTheory.volume,
        ∀ᵐ x ∂MeasureTheory.volume, T (hh.toLp h) x = Real.sqrt (w x)*(∫ y : X, kernel α (x-y)*Real.sqrt (w y)*h y);
    let centered' := fun (u : X → ℝ) => Continuous u ∧ (∀ x, 0 < u x) ∧
      (∃ C : ℝ, ∀ x, u x ≤ C) ∧ (∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ x, u x=g ‖x‖);
    let scale := fun (u : X → ℝ) => ((∫ x : X, (u x)^2)/(∫ x : X, (u x)^q))^(1/(q-2));
    let length := fun (u : X → ℝ) => ((scale u)^2*(∫ x : X, (u x)^2))^(1/(N : ℝ));
    let ρ := fun (u : X → ℝ) (x : X) => (scale u * u (length u • x))^p;
    let θ := fun (α : ℝ) => (q*((N : ℝ)+α)-2*(N : ℝ)*p)/((N : ℝ)*p*(q-2));
    let potential := fun (α : ℝ) (u : X → ℝ) (x : X) => ∫ y : X, kernel α (x-y)*ρ u y;
    let C := fun (α : ℝ) (u : X → ℝ) => ∫ x : X, potential α u x*ρ u x;
    let W := fun (α : ℝ) (u : X → ℝ) (x : X) => (C α u*(θ α*(m-1)*(ρ u x)^(m-2)+(1-θ α)*(n-1)*(ρ u x)^(n-2)))⁻¹;
    let Wo := fun (u : X → ℝ) (x : X) => p*(u x)^(2*p-2)/((2-p)+(q-p)*(u x)^(q-2));
    let actual := fun (α : ℝ) (u : X → ℝ) => target N α p q u ∧ centered' u;
    ∀ α : ℝ, 0 < α → α < bound → ∀ u, actual α u →
      ∃ T T₀ : L →L[ℝ] L, realises α (W α u) T ∧ realises α (Wo u) T₀ ∧ ∀ f g : L,
          (∀ᵐ x ∂MeasureTheory.volume, g x=(length u)^((N : ℝ)/2)*f (length u • x)) →
          (∀ᵐ x ∂MeasureTheory.volume, T g x=(length u)^((N : ℝ)/2)*T₀ f (length u • x))) := by
  intro target N p q hN hp hp' hq X L n m bound kernel realises centered' scale length ρ θ potential C W Wo actual α hα hα' u hu
  let _ : NeZero N := ⟨by omega⟩
  have hn : α < (N:ℝ) := hα'.trans_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have he : ∀ᵐ x ∂volume, u x + (u x)^(q-1) = rawV α p u x * (u x)^(p-1) := hu.1.2.2.1
  have hpos : ∀ x, 0 < u x := hu.2.2.1
  have hel := rawV_euler (by linarith : 0 < p) hpos hu.2.1 hu.2.2.2.1 hu.2.2.2.2 he
  obtain ⟨S,hS,-⟩ := make_schur hp hp' hq hα hn hpos hu.2.1 hel
  have hl : 0 < length u := ((frozen_components N p q hN hp hp' hq).2.2.2.1 α u hu).2.1
  have hw : ∀ x, W α u x = (length u)^α * Wo u (length u • x) :=
    frozen_weight N p q hN hp hp' hq α u hu
  have hW : (S.dil hl).A = weighted α (W α u) := by
    funext x y
    change length u ^ N * S.A (length u • x) (length u • y) = _
    rw [hS]
    exact weighted_dil hl hw x y
  exact ⟨(S.dil hl).operator,S.operator,(S.dil hl).realises hW,S.realises hS,
    S.intertwine hl ((length u)^((N:ℝ)/2))⟩

end TF046S
end



namespace TF046
noncomputable section
theorem rho_cap {N : ℕ} {v : X N → ℝ} {m : ℝ} (hm : 0 < m)
    (hp : ∀ x, 0 < v x) (hmon : ∀ x y, ‖x‖ ≤ ‖y‖ → v y ≤ v x)
    (hunit : (∫ x, (v x)^m) = 1) (h0 : v 0 ≤ 2) (x : X N) :
    (v x)^m * (1 + ‖x‖)^N ≤ 2^N * (2^m + 1/volume.real (Metric.closedBall (0 : X N) 1)) := by
  let B := volume.real (Metric.closedBall (0 : X N) 1)
  have hb : 0 < B := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hi : Integrable (fun x => (v x)^m) volume := integrable_of_integral_eq_one hunit
  have hmax := Real.rpow_le_rpow (hp x).le
    ((hmon 0 x (by simp)).trans h0) hm.le
  have hmom : (v x)^m*‖x‖^N ≤ 1/B := by
    rw [le_div_iff₀ hb,mul_assoc,mul_comm ((v x)^m)]
    have hball : ‖x‖^N * B = volume.real (Metric.closedBall (0 : X N) ‖x‖) := by
      rw [Measure.addHaar_real_closedBall' _ _ (norm_nonneg x),finrank_euclideanSpace_fin]
    rw [hball]
    calc
      _ = ∫ _y in Metric.closedBall (0 : X N) ‖x‖, (v x)^m := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ y in Metric.closedBall (0 : X N) ‖x‖, (v y)^m := by
        apply setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
            hi.integrableOn measurableSet_closedBall
        intro y hy
        exact Real.rpow_le_rpow (hp _).le (hmon y x (mem_closedBall_zero_iff.mp hy)) hm.le
      _ ≤ ∫ y, (v y)^m := setIntegral_le_integral hi (.of_forall fun y => (Real.rpow_pos_of_pos (hp y) _).le)
      _ = 1 := hunit
  have hpx := Real.rpow_pos_of_pos (hp x) m
  change _ ≤ 2^N * (2^m+1/B)
  rcases le_total ‖x‖ 1 with hx|hx
  · calc
      _ ≤ 2^m * 2^N := mul_le_mul hmax (pow_le_pow_left₀ (by positivity) (by linarith) N)
          (by positivity) (by positivity)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_add_of_nonneg_right (by positivity)
  · calc
      _ ≤ (v x)^m * (2*‖x‖)^N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) N) hpx.le
      _ ≤ _ := by
        rw [mul_pow,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hmom.trans (le_add_of_nonneg_left (by positivity))) (by positivity)

theorem rho_tail {N : ℕ} {v : X N → ℝ} {p : ℝ} (hp : 1 < p)
    (hpos : ∀ x, 0 < v x) (hmon : ∀ x y, ‖x‖ ≤ ‖y‖ → v y ≤ v x)
    (hunit : (∫ x, (v x)^(2/p)) = 1) (h0 : v 0 ≤ 2) (x : X N) :
    (v x)^(2-2/p) ≤
      (2^N * (2^(2/p) + 1/volume.real (Metric.closedBall (0 : X N) 1)))^(p-1) *
        (1+‖x‖)^(-(N:ℝ)*(p-1)) := by
  have hp0 : 0 < p := by linarith
  have hx := hpos x
  have h := Real.rpow_le_rpow (by positivity) (rho_cap (by positivity : 0 < 2/p)
      hpos hmon hunit h0 x) (sub_pos.mpr hp).le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show 2/p*(p-1) = 2 - 2/p by field_simp] at h
  rw [neg_mul,Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h

def decayFactor (m n : ℝ) : ℝ := (m-1)*(1/2:ℝ)^(m-2) + (n-1)*2^(n-2)

theorem factor_pos {m n : ℝ} (hm : 1 < m) (hn : 2 < n) : 0 < decayFactor m n := by
  have h₁ : 0 < m-1 := by linarith
  have h₂ : 0 < n-1 := by linarith
  unfold decayFactor
  positivity

theorem weight_cap {m n θ t C a b : ℝ} (hm : 1 < m) (hm' : m < 2) (hn : 2 < n)
    (ht : 0 < t) (hθ : t ≤ θ) (hθ' : θ ≤ 1)
    (ha : 1/2 ≤ a) (ha' : a ≤ 2) (hb : 0 < b)
    (hW : (C * (θ*(m-1)*a^(m-2)+(1-θ)*(n-1)*a^(n-2)))⁻¹ ≤ 2) :
    (C * (θ*(m-1)*b^(m-2)+(1-θ)*(n-1)*b^(n-2)))⁻¹ ≤
      (2 * decayFactor m n / (t*(m-1))) * b^(2-m) := by
  have hm1 : 0 < m-1 := by linarith
  have hn1 : 0 < n-1 := by linarith
  have hθ0 := ht.trans_le hθ
  have hθ1 := sub_nonneg.mpr hθ'
  let F := fun z : ℝ => θ*(m-1)*z^(m-2)+(1-θ)*(n-1)*z^(n-2)
  have hp (z : ℝ) (hz : 0 < z) : 0 < F z := by unfold F; positivity
  have hf := factor_pos hm hn
  change (C*F a)⁻¹ ≤ 2 at hW
  change (C*F b)⁻¹ ≤ _
  by_cases hC : 0 < C
  · have hFa := hp a (by linarith)
    have hFb := hp b hb
    have hu : F a ≤ decayFactor m n := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/2) ha (sub_nonpos.mpr hm'.le)
      have h2 := Real.rpow_le_rpow (by linarith : 0 ≤ a) ha' (sub_nonneg.mpr hn.le)
      unfold F decayFactor
      apply add_le_add
      · apply mul_le_mul _ h1 (by positivity) hm1.le
        exact mul_le_of_le_one_left hm1.le hθ'
      · apply mul_le_mul _ h2 (by positivity) hn1.le
        exact mul_le_of_le_one_left hn1.le (by linarith)
    have hl : t*(m-1)*b^(m-2) ≤ F b := by
      unfold F
      apply le_add_of_le_of_nonneg _ (by positivity)
      gcongr
    have hmul : 1 ≤ 2*(C * decayFactor m n) := by
      have hh := (inv_le_iff_one_le_mul₀ (mul_pos hC hFa)).mp hW
      exact hh.trans (by gcongr)
    calc
      _ ≤ (C*(t*(m-1)*b^(m-2)))⁻¹ := by
        rw [← one_div, ← one_div (C*(t*(m-1)*b^(m-2)))]
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hl hC.le)
      _ ≤ _ := by
        rw [show 2-m = -(m-2) by ring,Real.rpow_neg hb.le]
        field_simp
        linarith only [hmul]
  · apply le_trans (inv_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hC) (hp b hb).le))
    positivity

theorem theta_range {p q α d : ℝ} (hd : 0 < d) (hp : 1 < p) (hq : 2*p < q)
    (hα : 0 < α) (hα' : α < d*(p-1)) :
    let t := (q-2*p)/(p*(q-2))
    let θ := (q*(d+α)-2*d*p)/(d*p*(q-2))
    0 < t ∧ t ≤ θ ∧ θ ≤ 1 := by
  intro t θ
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q-2 := by linarith
  have hqp : 0 < q-2*p := by linarith
  unfold t θ
  refine ⟨by positivity,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have he : (q-2*p)/(p*(q-2))*(d*p*(q-2)) = d*(q-2*p) := by field_simp
    rw [he]
    linarith only [mul_pos hq0 hα]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left hα' hq0]

theorem frozen_decay : (by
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
    ∀ (N : ℕ) (p q : ℝ), 2 ≤ N → 1 < p → p < 2 → 2*p < q →
    let X := EuclideanSpace ℝ (Fin N);
    let n := q/p; let m := 2/p; let bound := min 2 (min (N : ℝ) ((N : ℝ)*(p-1)));
    let κ := (1+(2-m)*(n-2)/2)⁻¹;
    let kernel := fun (α : ℝ) (x : X) => if x=0 then 0 else
      Real.Gamma (((N : ℝ)-α)/2)/(Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2))*‖x‖^(α-(N : ℝ));
    let centered' := fun (u : X → ℝ) => Continuous u ∧ (∀ x, 0 < u x) ∧
      (∃ C : ℝ, ∀ x, u x ≤ C) ∧ (∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ x, u x=g ‖x‖);
    let scale := fun (u : X → ℝ) => ((∫ x : X, (u x)^2)/(∫ x : X, (u x)^q))^(1/(q-2));
    let length := fun (u : X → ℝ) => ((scale u)^2*(∫ x : X, (u x)^2))^(1/(N : ℝ));
    let ρ := fun (u : X → ℝ) (x : X) => (scale u * u (length u • x))^p;
    let θ := fun (α : ℝ) => (q*((N : ℝ)+α)-2*(N : ℝ)*p)/((N : ℝ)*p*(q-2));
    let potential := fun (α : ℝ) (u : X → ℝ) (x : X) => ∫ y : X, kernel α (x-y)*ρ u y;
    let C := fun (α : ℝ) (u : X → ℝ) => ∫ x : X, potential α u x*ρ u x;
    let W := fun (α : ℝ) (u : X → ℝ) (x : X) => (C α u*(θ α*(m-1)*(ρ u x)^(m-2)+(1-θ α)*(n-1)*(ρ u x)^(n-2)))⁻¹;
    let actual := fun (α : ℝ) (u : X → ℝ) => target N α p q u ∧ centered' u;
    ∃ K : ℝ, 0 < K ∧ ∀ α : ℝ, 0 < α → α < bound → ∀ u, actual α u →
      |ρ u 0 - 1| < 1/2 → |W α u 0 - κ| < 1/2 →
      ∀ x, W α u x ≤ K*(1+‖x‖)^(-(N:ℝ)*(p-1))) := by
  intro target N p q hN hp hp' hq X n m bound κ kernel centered' scale length ρ θ potential C W actual
  let t := (q-2*p)/(p*(q-2))
  let B := volume.real (Metric.closedBall (0 : X) 1)
  let D := 2 * decayFactor m n / (t*(m-1))
  have ht : 0 < t := div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hb : 0 < B := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hp0 : 0 < p := by linarith
  have hm : 1 < m := (lt_div_iff₀ hp0).mpr (by linarith)
  have hm' : m < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hn : 2 < n := (lt_div_iff₀ hp0).mpr hq
  have hD : 0 < D := div_pos (mul_pos (by norm_num) (factor_pos hm hn))
    (mul_pos ht (sub_pos.mpr hm))
  refine ⟨D*(2^N * (2^m + 1/B))^(p-1),by positivity,?_⟩
  intro α hα hbound u hu h0 hW x
  obtain ⟨-,hθ,hθ'⟩ := theta_range (by exact_mod_cast (by omega : 0 < N) : 0 < (N:ℝ)) hp hq hα
    (hbound.trans_le (le_trans (min_le_right _ _) (min_le_right _ _)))
  obtain ⟨hk, -, -, hnorm, -⟩ := frozen_components N p q hN hp hp' hq
  obtain ⟨hs,hr,hunit,-⟩ := hnorm α u hu
  have hρ (y : X) : 0 < ρ u y := Real.rpow_pos_of_pos (mul_pos hs (hu.2.2.1 _)) p
  have hmon (y z : X) (h : ‖y‖ ≤ ‖z‖) : ρ u z ≤ ρ u y := by
    have hh : ‖length u • y‖ ≤ ‖length u • z‖ := by
      rw [norm_smul,norm_smul]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    obtain ⟨g,hg,he⟩ := hu.2.2.2.2
    have haz : u (length u • z) ≤ u (length u • y) := by
      rw [he,he]
      exact hg (norm_nonneg _) (norm_nonneg _) hh
    exact Real.rpow_le_rpow (mul_pos hs (hu.2.2.1 _)).le (mul_le_mul_of_nonneg_left haz hs.le) hp0.le
  have hlow : 1/2 ≤ ρ u 0 := by linarith [(abs_lt.mp h0).1]
  have hhigh : ρ u 0 ≤ 2 := by linarith [(abs_lt.mp h0).2]
  have hk' : κ < 1 := hk
  have hcap : W α u 0 ≤ 2 := by linarith [(abs_lt.mp hW).2]
  have hest : W α u x ≤ D * (ρ u x)^(2-m) :=
    weight_cap hm hm' hn ht hθ hθ' hlow hhigh (hρ x) hcap
  rw [mul_assoc]
  exact hest.trans (mul_le_mul_of_nonneg_left (rho_tail hp hρ hmon hunit hhigh x) hD.le)

end
end TF046

open MeasureTheory Set Real Function Filter Topology TF046
noncomputable section
namespace TF046M
variable {N : ℕ}

-- Scalar polar integration for the two truncations of the exact Riesz power.
def powCut (N : ℕ) (t : ℝ) (s : Set ℝ) (x : X N) :=
  if x = 0 then (0:ℝ) else s.indicator (fun r => r^(t-(N:ℝ))) ‖x‖

def area (N : ℕ) := (N:ℝ)*volume.real (Metric.ball (0:X N) 1)
def coeff (N : ℕ) (a : ℝ) :=
  Real.Gamma (((N:ℝ)-a)/2)/(Real.pi^((N:ℝ)/2)*(2:ℝ)^a*Real.Gamma (a/2))
def mass (N : ℕ) (a : ℝ) :=
  Real.Gamma (((N:ℝ)-a)/2)/(Real.Gamma ((N:ℝ)/2)*(2:ℝ)^a*Real.Gamma (a/2+1))

theorem cut_int (hN : 2 ≤ N) (t : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x, powCut N t s x) = area N * (∫ r in Ioi (0:ℝ) ∩ s, r^(t-1)) := by
  let _ : NeZero N := ⟨by omega⟩
  let f := s.indicator (fun r => r^(t-(N:ℝ)))
  have ha : ∀ᵐ x : X N ∂volume, x ≠ 0 := by simp [ae_iff]
  have he : (fun x => powCut N t s x) =ᵐ[volume] (fun x : X N => f ‖x‖) := by
    filter_upwards [ha] with x hx
    simp only [powCut,hx,ite_false]; rfl
  rw [integral_congr_ae he,integral_fun_norm_addHaar volume f,finrank_euclideanSpace_fin]
  simp only [nsmul_eq_mul,smul_eq_mul,area]
  rw [← setIntegral_indicator hs,← mul_assoc]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hp : 0 < r := hr
  by_cases h : r ∈ s
  · simp only [f,indicator_of_mem h]
    rw [← Real.rpow_natCast,← Real.rpow_add hp, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    ring_nf
  · simp only [f,indicator_of_notMem h,mul_zero]

theorem cut_near (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) :
    (∫ x, powCut N t (Iio 1) x) = area N / t := by
  rw [cut_int hN t measurableSet_Iio, Ioi_inter_Iio]
  have hi := integral_rpow (a := (0:ℝ)) (b := 1) (r := t-1) (Or.inl (by linarith))
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    sub_add_cancel,Real.one_rpow,Real.zero_rpow ht.ne',sub_zero] at hi
  rw [hi,mul_one_div]

theorem cut_far (hN : 2 ≤ N) {a d : ℝ} (ha : a < d) :
    (∫ x, powCut N (a-d) (Ici 1) x) = area N / (d-a) := by
  rw [cut_int hN _ measurableSet_Ici,inter_eq_right.mpr
    (show Ici (1:ℝ) ⊆ Ioi 0 from fun x h => show (0:ℝ) < x from lt_of_lt_of_le zero_lt_one h),
    integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
    sub_add_cancel,show a-d = -(d-a) by ring,neg_div_neg_eq,mul_one_div]

theorem area_pos (hN : 2 ≤ N) : 0 < area N :=
  mul_pos (by exact_mod_cast (by omega : 0 < N))
    (ENNReal.toReal_pos (Metric.measure_ball_pos _ _ zero_lt_one).ne'
      (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) measure_closedBall_lt_top).ne)

theorem area_eq (hN : 2 ≤ N) :
    area N = 2 * Real.pi ^ ((N:ℝ)/2) / Real.Gamma ((N:ℝ)/2) := by
  let _ : NeZero N := ⟨by omega⟩
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hg := Real.Gamma_pos_of_pos (by positivity : 0 < (N:ℝ)/2+1)
  have hv := EuclideanSpace.volume_ball (Fin N) (0 : X N) 1
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul] at hv
  have hs : Real.sqrt Real.pi ^ N = Real.pi ^ ((N : ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  unfold area
  rw [measureReal_def,hv,ENNReal.toReal_ofReal (by positivity),hs,Real.Gamma_add_one (by positivity)]
  field_simp

theorem area_coeff (hN : 2 ≤ N) {a : ℝ} (ha : 0 < a) :
    coeff N a * area N = a * mass N a := by
  rw [area_eq hN]
  unfold coeff mass
  rw [Real.Gamma_add_one (by positivity)]
  field_simp

theorem mass_at_zero (hN : 2 ≤ N) : Tendsto (mass N) (𝓝 0) (𝓝 1) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hgm (r : ℝ) (hr : 0 < r) : ContinuousAt Real.Gamma r :=
    (Real.differentiableAt_Gamma (fun n => ne_of_gt ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans_lt hr))).continuousAt
  have hg := Real.Gamma_pos_of_pos (half_pos hn)
  have h0 : mass N 0 = 1 := by simp [mass, Real.Gamma_one,hg.ne']
  have hc : ContinuousAt (mass N) 0 := by
    have hnum : ContinuousAt (fun a : ℝ => Real.Gamma (((N:ℝ)-a)/2)) 0 :=
      (hgm _ (by simp; positivity : 0 < ((N:ℝ)-0)/2)).comp (f := fun a : ℝ => ((N:ℝ)-a)/2)
        (show ContinuousAt (fun a : ℝ => ((N:ℝ)-a)/2) 0 by fun_prop)
    have hden : ContinuousAt (fun a : ℝ => Real.Gamma (a/2+1)) 0 :=
      (hgm _ (by norm_num : 0 < (0:ℝ)/2+1)).comp (f := fun a : ℝ => a/2+1)
        (show ContinuousAt (fun a : ℝ => a/2+1) 0 by fun_prop)
    exact hnum.div ((continuousAt_const.mul (Real.continuousAt_const_rpow (by norm_num :
      (2:ℝ) ≠ 0))).mul hden) (by simp [Real.Gamma_one,hg.ne'])
  rw [← h0]
  exact hc


end TF046M
end

open MeasureTheory Set Real Function Filter Topology TF046
noncomputable section
namespace TF046M
variable {N : ℕ}

def major (N : ℕ) (a d A B j : ℝ) (x : X N) :=
  coeff N a * (A * powCut N (a+j) (Iio 1) x + B * powCut N (a-d) (Ici 1) x)

theorem cut_meas (N : ℕ) (t : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (powCut N t s) := by
  unfold powCut
  refine Measurable.ite (by measurability) measurable_const ?_
  exact ((measurable_id.pow_const (t-(N:ℝ))).indicator hs).comp measurable_norm

theorem major_meas (N : ℕ) (a d A B j : ℝ) : Measurable (major N a d A B j) :=
  measurable_const.mul ((measurable_const.mul (cut_meas N (a+j) measurableSet_Iio)).add
    (measurable_const.mul (cut_meas N (a-d) measurableSet_Ici)))

theorem major_eq (N : ℕ) (a d A B j : ℝ) (x : X N) :
    major N a d A B j x =
      if ‖x‖ < 1 then A * riesz N a x * ‖x‖^j else B * riesz N a x * ‖x‖^(-d) := by
  by_cases hx : x = 0
  · simp [hx,major,powCut,riesz]
  have hp := norm_pos_iff.mpr hx
  by_cases h : ‖x‖ < 1
  · simp only [major,powCut,hx,ite_false,h,ite_true,indicator_of_mem (mem_Iio.mpr h),
      indicator_of_notMem (show ‖x‖ ∉ Ici 1 from not_le.mpr h),riesz,
      show a+j-(N:ℝ) = a-(N:ℝ)+j by ring,Real.rpow_add hp]
    unfold coeff
    ring
  · simp only [major,powCut,hx,ite_false,h,indicator_of_notMem (show ‖x‖ ∉ Iio 1 from h),
      indicator_of_mem (mem_Ici.mpr (le_of_not_gt h)),riesz,
      show a-d-(N:ℝ) = a-(N:ℝ)+(-d) by ring,Real.rpow_add hp]
    unfold coeff
    ring

theorem major_symm (a d A B j : ℝ) (x y : X N) :
    major N a d A B j (x-y) = major N a d A B j (y-x) := by
  rw [major_eq,major_eq,norm_sub_rev,TF046S.riesz_sym]

theorem major_nn {a d A B j : ℝ} (ha : 0 < a) (han : a < (N:ℝ)) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (x : X N) : 0 ≤ major N a d A B j x := by
  have hk := TF046S.riesz_pos ha han x
  rw [major_eq]
  split <;> positivity

theorem major_data (hN : 2 ≤ N) {a d A B j : ℝ} (ha : 0 < a) (had : a < d) (hj : 0 ≤ j) :
    Integrable (major N a d A B j) volume ∧
      (∫ x, major N a d A B j x) = mass N a * (A * (a/(a+j)) + B * (a/(d-a))) := by
  have haj := add_pos_of_pos_of_nonneg ha hj
  have har := area_pos hN
  have hd := sub_pos.mpr had
  have h₁ : Integrable (powCut N (a+j) (Iio 1)) volume := by
    by_contra h
    have hh := (cut_near hN haj).symm.trans (integral_undef h)
    exact (div_pos har haj).ne' hh
  have h₂ : Integrable (powCut N (a-d) (Ici 1)) volume := by
    by_contra h
    have hh := (cut_far hN had).symm.trans (integral_undef h)
    exact (div_pos har hd).ne' hh
  refine ⟨((h₁.const_mul A).add (h₂.const_mul B)).const_mul (coeff N a),?_⟩
  unfold major
  rw [integral_const_mul, integral_add (h₁.const_mul A) (h₂.const_mul B),
    integral_const_mul,integral_const_mul, cut_near hN haj, cut_far hN had]
  linear_combination (A/(a+j) + B/(d-a)) * (area_coeff hN ha)

def nearCost (N : ℕ) (d A B a : ℝ) := mass N a * (A + B * (a/(d-a)))
def commCost (N : ℕ) (d A B a : ℝ) := mass N a * (A/(a+1) + B/(d-a))

theorem costs (hN : 2 ≤ N) {d A B J k : ℝ} (hd : 0 < d) (hA : A < k) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ a : ℝ, 0 < a → a < D →
      nearCost N d A B a ≤ k ∧ commCost N d J B a ≤ C := by
  have hc : Tendsto (nearCost N d A B) (𝓝 0) (𝓝 A) := by
    have hct : ContinuousAt (fun a : ℝ => A + B * (a/(d-a))) 0 := by
      fun_prop (disch := simp [hd.ne'])
    unfold nearCost
    simpa using (mass_at_zero hN).mul hct.tendsto
  have ht : Tendsto (commCost N d J B) (𝓝 0) (𝓝 (J+B/d)) := by
    have htt : ContinuousAt (fun a : ℝ => J/(a+1) + B/(d-a)) 0 := by
      fun_prop (disch := simp [hd.ne'])
    unfold commCost
    simpa using (mass_at_zero hN).mul htt.tendsto
  let C := |J+B/d|+1
  have hh : J+B/d < C := lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
  obtain ⟨D,hD,hlim⟩ := Metric.eventually_nhds_iff.mp
    ((hc.eventually (gt_mem_nhds hA)).and (ht.eventually (gt_mem_nhds hh)))
  refine ⟨C,D,by unfold C; positivity,hD,?_⟩
  intro a ha hda
  have he := hlim (show dist a 0 < D by simpa [abs_of_pos ha] using hda)
  exact ⟨he.1.le, he.2.le⟩


end TF046M
end

open MeasureTheory Set Real Function Filter Topology TF046
noncomputable section
namespace TF046M
variable {N : ℕ}

open TF046S (weighted riesz_pos)

def away (R δ : ℝ) (x : X N) := δ ≤ |‖x‖-R|
def cut (R δ : ℝ) (x : X N) := max 0 (-(max (-(2/δ * (|‖x‖-R| - δ/2))) (-1)))

theorem cut_01 (R δ : ℝ) (x : X N) : 0 ≤ cut R δ x ∧ cut R δ x ≤ 1 := by
  unfold cut
  exact ⟨le_max_left _ _,max_le zero_le_one (neg_le.mpr (le_max_right _ _))⟩

theorem cut_zero {R δ : ℝ} (hδ : 0 < δ) (x : X N) (hx : ¬away R (δ/2) x) :
    cut R δ x = 0 := by
  have ht : |‖x‖-R| < δ/2 := lt_of_not_ge hx
  unfold cut
  apply max_eq_left
  apply neg_nonpos.mpr
  apply le_max_of_le_left
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht.le))

theorem cut_one {R δ : ℝ} (hδ : 0 < δ) (x : X N) (hx : away R δ x) :
    cut R δ x = 1 := by
  have hh : δ ≤ |‖x‖-R| := hx
  have he : 1 ≤ 2/δ * (|‖x‖-R| - δ/2) := by field_simp; linarith
  unfold cut
  rw [max_eq_right (neg_le_neg he)]
  norm_num

theorem cut_lip (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (x y : X N) :
    |cut R δ x - cut R δ y| ≤ (2/δ)*‖x-y‖ := by
  unfold cut
  rw [max_comm 0, max_comm 0]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [neg_sub_neg,abs_sub_comm]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [neg_sub_neg,abs_sub_comm,← mul_sub,sub_sub_sub_cancel_right,abs_mul,
    abs_of_pos (by positivity : 0 < 2/δ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [sub_sub_sub_cancel_right]
  exact abs_norm_sub_norm_le x y

theorem far_sqrt {C d : ℝ} {w : X N → ℝ} (hC : 0 < C) (hd : 0 < d)
    (hw : ∀ x, w x ≤ C*(1+‖x‖)^(-(2*d))) (x y : X N) (hxy : 1 ≤ ‖x-y‖) :
    Real.sqrt (w x) * Real.sqrt (w y) ≤ C*‖x-y‖^(-d) := by
  have h1 (z : X N) : Real.sqrt (w z) ≤ Real.sqrt C * (1+‖z‖)^(-d) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hC.le,← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,
      show -d*2 = -(2*d) by ring]
    exact hw z
  calc
    _ ≤ (Real.sqrt C * (1+‖x‖)^(-d)) * (Real.sqrt C * (1+‖y‖)^(-d)) :=
      mul_le_mul (h1 _) (h1 _) (by positivity) (by positivity)
    _ = C * ((1+‖x‖)*(1+‖y‖))^(-d) := by
      rw [Real.mul_rpow (by positivity) (by positivity),mul_mul_mul_comm, ← pow_two,
        Real.sq_sqrt hC.le]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hxy) _ (by linarith)
      nlinarith [norm_sub_le x y,mul_nonneg (norm_nonneg x) (norm_nonneg y)]

theorem main_major {R δ a A C d : ℝ} {w : X N → ℝ} (ha : 0 < a)
    (han : a < (N:ℝ)) (hA : 0 < A) (hC : 0 < C) (hd : 0 < d)
    (hw : ∀ x, w x ≤ C*(1+‖x‖)^(-(2*d)))
    (haway : ∀ x, away R δ x → w x ≤ A)
    {x y : X N} (hx : away R δ x) (hy : away R δ y) :
    |weighted a w x y| ≤ major N a d A C 0 (x-y) := by
  have hk := riesz_pos ha han (x-y)
  rw [major_eq,weighted,abs_of_nonneg (by positivity),mul_right_comm]
  split
  · have hxy := mul_le_mul (Real.sqrt_le_sqrt (haway x hx))
      (Real.sqrt_le_sqrt (haway y hy)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← pow_two,Real.sq_sqrt hA.le] at hxy
    rw [Real.rpow_zero,mul_one]
    exact mul_le_mul_of_nonneg_right hxy hk
  · rename_i h
    rw [mul_right_comm C]
    exact mul_le_mul_of_nonneg_right (far_sqrt hC hd hw x y (le_of_not_gt h)) hk

theorem comm_major {R δ a C d : ℝ} {w : X N → ℝ} (ha : 0 < a)
    (han : a < (N:ℝ)) (hδ : 0 < δ) (hC : 0 < C) (hd : 0 < d)
    (hw : ∀ x, w x ≤ C*(1+‖x‖)^(-(2*d))) (x y : X N) :
    |cut R δ x - cut R δ y| * |weighted a w x y| ≤ major N a d (2/δ*C) C 1 (x-y) := by
  have hk := riesz_pos ha han (x-y)
  rw [major_eq,abs_of_nonneg (show 0 ≤ weighted a w x y by unfold weighted; positivity),
    weighted,mul_right_comm (Real.sqrt (w x))]
  split
  · have hc (z : X N) : w z ≤ C := by
      have hpow := Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ 1+‖z‖ by simp)
        (show -(2*d) ≤ 0 by linarith)
      exact (hw z).trans (mul_le_of_le_one_right hC.le hpow)
    have hxy := mul_le_mul (Real.sqrt_le_sqrt (hc x)) (Real.sqrt_le_sqrt (hc y))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← pow_two,Real.sq_sqrt hC.le] at hxy
    apply (mul_le_mul (cut_lip R hδ x y) (mul_le_mul_of_nonneg_right hxy hk)
      (by positivity) (by positivity)).trans
    rw [Real.rpow_one]
    exact le_of_eq (by ring)
  · rename_i h
    have hcut : |cut R δ x - cut R δ y| ≤ 1 := by
      obtain ⟨h1,h2⟩ := cut_01 R δ x
      obtain ⟨h3,h4⟩ := cut_01 R δ y
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    apply (mul_le_of_le_one_left (show 0 ≤ Real.sqrt (w x)*Real.sqrt (w y)*riesz N a (x-y) by positivity) hcut).trans
    rw [mul_right_comm C]
    exact mul_le_mul_of_nonneg_right (far_sqrt hC hd hw x y (le_of_not_gt h)) hk


end TF046M
end

open MeasureTheory Set Real Function Filter Topology TF046
noncomputable section
namespace TF046M
variable {N : ℕ}

open TF046S (Schur weighted)
theorem lp_le {f : X N → ℝ} (hm : AEStronglyMeasurable f volume) {g : L N}
    (h : ∀ᵐ x ∂volume, ‖f x‖ ≤ g x) : (eLpNorm f 2 volume).toReal ≤ ‖g‖ := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) (eLpNorm_mono_ae_real hm h)

def mask (R δ : ℝ) (f : L N) (x : X N) : ℝ :=
  if δ ≤ |‖x‖ - R| then f x else 0

theorem mask_meas (R δ : ℝ) (f : L N) : AEStronglyMeasurable (mask R δ f) volume :=
  (Lp.memLp f).aestronglyMeasurable.indicator
    (s := {x : X N | δ ≤ |‖x‖ - R|}) (by measurability)

theorem abs_lift (f : L N) :
    ∃ g : L N, ‖g‖ = ‖f‖ ∧ ∀ᵐ x ∂volume, g x = |f x| := by
  have ha := (Lp.memLp f).abs
  refine ⟨ha.toLp _,?_,ha.coeFn_toLp⟩
  have he : ‖ha.toLp _‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [Schur.L_sq,Schur.L_sq]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp] with x hx
    rw [hx]
    exact sq_abs _
  exact le_antisymm (le_of_sq_le_sq he.le (norm_nonneg _)) (le_of_sq_le_sq he.ge (norm_nonneg _))

theorem major_schur {a d A B j c : ℝ} (hN : 2 ≤ N) (ha : 0 < a) (han : a < (N:ℝ))
    (had : a < d) (hA : 0 ≤ A) (hB : 0 ≤ B) (hj : 0 ≤ j) (hc : 0 < c)
    (hcost : mass N a * (A * (a/(a+j)) + B * (a/(d-a))) ≤ c) (f : L N) :
    ∃ v : L N, ‖v‖ ≤ c * ‖f‖ ∧ ∀ᵐ x ∂volume,
      Integrable (fun y => major N a d A B j (x-y)*|f y|) volume ∧
      v x = (∫ y, major N a d A B j (x-y)*|f y|) ∧ 0 ≤ v x := by
  let M := major N a d A B j
  let F := fun x y : X N => M (x-y)
  have hm : Measurable (uncurry F) :=
    (major_meas N a d A B j).comp (measurable_fst.sub measurable_snd)
  have hsym (x y : X N) : F x y = F y x := major_symm _ _ _ _ _ _ _
  have hpos (x y : X N) : 0 ≤ F x y := major_nn ha han hA hB _
  obtain ⟨hi,he⟩ := major_data (A := A) (B := B) hN ha had hj
  have hrow (x : X N) : Integrable (F x) volume := hi.comp_sub_left x
  have hmss (x : X N) : (∫ y, F x y) ≤ c :=
    (integral_sub_left_eq_self M volume x).trans_le (he.trans_le hcost)
  let S : Schur N := ⟨F,F,c,hc,hm,hm,hsym,hpos,
    fun x y => by rw [← hsym x y,pow_two],hrow,hmss⟩
  obtain ⟨g,hgn,hg⟩ := abs_lift f
  refine ⟨S.operator g,by rw [← hgn]; exact S.lift_norm g,?_⟩
  filter_upwards [S.A_int g,S.operator_ae g] with x hx hv
  have heq : (fun y => S.A x y * g y) =ᵐ[volume] (fun y => M (x-y)*|f y|) := by
    filter_upwards [hg] with y hy
    rw [hy]
  have hv' : S.operator g x = (∫ y, M (x-y)*|f y|) := hv.trans (integral_congr_ae heq)
  refine ⟨hx.congr heq,hv',?_⟩
  rw [hv']
  exact integral_nonneg (fun y => mul_nonneg (hpos x y) (abs_nonneg _))

theorem masked_bound {R δ a A C d k : ℝ} {w : X N → ℝ} (hN : 2 ≤ N)
    (ha : 0 < a) (han : a < (N:ℝ)) (hA : 0 < A) (hC : 0 < C) (had : a < d)
    (hw : ∀ x, w x ≤ C*(1+‖x‖)^(-(2*d)))
    (haway : ∀ x, away R δ x → w x ≤ A)
    (hk : 0 < k) (hcost : nearCost N d A C a ≤ k) (S : Schur N)
    (hS : S.A = weighted a w) (f : L N) (hf : ∀ᵐ x ∂volume, f x = mask R δ f x) :
    (eLpNorm (mask R δ (S.operator f)) 2 volume).toReal ≤ k * ‖f‖ := by
  have hc : mass N a * (A * (a/(a+0)) + C * (a/(d-a))) ≤ k := by
    simpa [nearCost,ha.ne'] using hcost
  obtain ⟨v,hv,he⟩ := major_schur hN ha han had hA.le hC.le le_rfl hk hc f
  apply le_trans _ hv
  apply lp_le (mask_meas _ _ _)
  filter_upwards [he,S.operator_ae f] with x hx hfx
  unfold mask
  split
  · rename_i hx'
    rw [hfx,Schur.op,hS,hx.2.1]
    apply norm_integral_le_of_norm_le hx.1
    filter_upwards [hf] with y hy
    rw [Real.norm_eq_abs,abs_mul]
    by_cases hy' : δ ≤ |‖y‖ - R|
    · exact mul_le_mul_of_nonneg_right
        (main_major ha han hA hC (ha.trans had) hw haway hx' hy') (abs_nonneg _)
    · have hz : f y = 0 := by simpa [mask,hy'] using hy
      simp [hz]
  · rw [norm_zero]
    exact hx.2.2


end TF046M
end

open MeasureTheory Set Real Function Filter Topology TF046
noncomputable section
namespace TF046M
variable {N : ℕ}

open TF046S (Schur weighted)

theorem cut_lift (R δ : ℝ) (hδ : 0 < δ) (f : L N) :
    ∃ g : L N, (∀ᵐ x ∂volume, g x = cut R δ x*f x) ∧
      (eLpNorm (mask R δ f) 2 volume).toReal ≤ ‖g‖ := by
  have hm : Measurable (cut (N := N) R δ) := by unfold cut; fun_prop
  have hg : MemLp (fun x => cut R δ x*f x) 2 volume := by
    apply (Lp.memLp f).mono (hm.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
    filter_upwards with x
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (cut_01 _ _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut_01 _ _ _).2
  refine ⟨hg.toLp _,hg.coeFn_toLp,?_⟩
  rw [Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
  apply eLpNorm_mono_ae (mask_meas _ _ _)
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]
  unfold mask
  split
  · rename_i h
    rw [cut_one hδ x h,one_mul]
  · rw [norm_zero]; exact norm_nonneg _

theorem mixed_dom {R δ a A C d : ℝ} {w : X N → ℝ} (ha : 0 < a)
    (han : a < (N:ℝ)) (hδ : 0 < δ) (hA : 0 < A) (hC : 0 < C) (hd : 0 < d)
    (hw : ∀ x, w x ≤ C*(1+‖x‖)^(-(2*d)))
    (haway : ∀ x, away R (δ/2) x → w x ≤ A)
    {x y : X N} (hx : away R (δ/2) x) (z : ℝ) :
    ‖cut R δ x * (weighted a w x y * z)‖ ≤
      major N a d A C 0 (x-y) * |cut R δ y * z| +
      major N a d (2/δ*C) C 1 (x-y) * |z| := by
  let b := weighted a w x y
  have h₁ : |b * (cut R δ y * z)| ≤ major N a d A C 0 (x-y) * |cut R δ y * z| := by
    by_cases hy : away R (δ/2) y
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (main_major ha han hA hC hd hw haway hx hy) (abs_nonneg _)
    · simp [cut_zero hδ y hy]
  have h₂ : |(cut R δ x - cut R δ y) * b * z| ≤ major N a d (2/δ*C) C 1 (x-y) * |z| := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (comm_major ha han hδ hC hd hw x y) (abs_nonneg _)
  rw [Real.norm_eq_abs, show cut R δ x * (weighted a w x y * z) =
      b * (cut R δ y * z) + (cut R δ x - cut R δ y) * b * z by unfold b; ring]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem eigen_bound {R δ a A C d k H : ℝ} {w : X N → ℝ} (hN : 2 ≤ N)
    (ha : 0 < a) (han : a < (N:ℝ)) (hδ : 0 < δ) (hA : 0 < A) (hC : 0 < C) (had : a < d)
    (hw : ∀ x, w x ≤ C*(1+‖x‖)^(-(2*d)))
    (haway : ∀ x, away R (δ/2) x → w x ≤ A)
    (hk : 0 < k) (hk' : k < 1) (hH : 0 < H)
    (hcost : nearCost N d A C a ≤ k) (hcomm : commCost N d (2/δ*C) C a ≤ H)
    (S : Schur N) (hS : S.A = weighted a w) (f : L N) (hf : ‖f‖ = 1) (he : S.operator f = f) :
    (eLpNorm (mask R δ f) 2 volume).toReal ≤ H/(1-k) * a := by
  obtain ⟨g,hg,hgm⟩ := cut_lift R δ hδ f
  have hc : mass N a * (A * (a/(a+0)) + C * (a/(d-a))) ≤ k := by
    simpa [nearCost,ha.ne'] using hcost
  have hb : mass N a * ((2/δ*C) * (a/(a+1)) + C * (a/(d-a))) ≤ H*a := by
    convert mul_le_mul_of_nonneg_right hcomm ha.le using 1
    unfold commCost
    ring
  obtain ⟨v,hv,h₁⟩ := major_schur hN ha han had hA.le hC.le le_rfl hk hc g
  obtain ⟨z,hz,h₂⟩ := major_schur hN ha han had (by positivity) hC.le zero_le_one (mul_pos hH ha) hb f
  have hle : ‖g‖ ≤ ‖v+z‖ := by
    rw [Lp.norm_def g]
    apply lp_le (Lp.memLp g).aestronglyMeasurable
    filter_upwards [h₁,h₂,hg,Lp.coeFn_add v z,S.operator_ae f] with x h1 h2 hx hs ht
    rw [he,Schur.op,hS] at ht
    rw [hs,Pi.add_apply,hx]
    by_cases hxx : away R (δ/2) x
    · rw [ht,h1.2.1,h2.2.1,← integral_const_mul,← integral_add h1.1 h2.1]
      apply norm_integral_le_of_norm_le (h1.1.add h2.1)
      filter_upwards [hg] with y hy
      simp only [Pi.add_apply,hy]
      exact mixed_dom ha han hδ hA hC (ha.trans had) hw haway hxx _
    · rw [cut_zero hδ x hxx,zero_mul,norm_zero]
      exact add_nonneg h1.2.2 h2.2.2
  apply hgm.trans
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hk')]
  rw [hf,mul_one] at hz
  linarith only [hle,norm_add_le v z,hv,hz]


end TF046M
end

open MeasureTheory Set Real Function Filter Topology TF046
noncomputable section
namespace TF046M
variable {N : ℕ}

open TF046S (Schur weighted)

theorem uniform {ι : Type*} (P : ℝ → ι → Prop) (W : ℝ → ι → X N → ℝ)
    {R κ δ b d C a₀ k : ℝ}
    (hN : 2 ≤ N) (hk0 : 0 < κ) (hk : κ < k) (hk' : k < 1)
    (hδ : 0 < δ) (hδ' : δ < R/4) (hd : 0 < d) (hC : 0 < C)
    (hb : b ≤ (N:ℝ)) (ha₀ : 0 < a₀)
    (hw : ∀ a, 0 < a → a < b → a < a₀ → ∀ u, P a u →
      ∀ x, W a u x ≤ C*(1+‖x‖)^(-(2*d)))
    (ha : ∀ δ' : ℝ, 0 < δ' → δ' < R/4 → ∀ e : ℝ, 0 < e →
      ∃ t : ℝ, 0 < t ∧ t ≤ b ∧ ∀ a, 0 < a → a < t → ∀ u, P a u →
        ∀ x, away R δ' x → W a u x ≤ κ+e) :
    ∃ t H : ℝ, 0 < t ∧ t ≤ b ∧ 0 < H ∧
      ∀ a, 0 < a → a < t → ∀ u, P a u → ∀ S : Schur N, S.A = weighted a (W a u) →
        (∀ f : L N, (∀ᵐ x ∂volume, f x = mask R δ f x) →
          (eLpNorm (mask R δ (S.operator f)) 2 volume).toReal ≤ k*‖f‖) ∧
        (∀ f : L N, ‖f‖=1 → S.operator f = f →
          (eLpNorm (mask R δ f) 2 volume).toReal ≤ H*a) := by
  let e := (k-κ)/2
  have he : 0 < e := by unfold e; linarith
  have hke : κ + e < k := by unfold e; linarith
  have hA := add_pos hk0 he
  obtain ⟨t,ht,htb,hsmall⟩ := ha (δ/2) (by positivity) (by linarith) e he
  obtain ⟨H,D,hH,hD,hcosts⟩ := costs (B := C) (J := 2/δ*C) hN hd hke
  refine ⟨min t (min d (min D a₀)), H/(1-k),by positivity,
    (min_le_left _ _).trans htb,div_pos hH (sub_pos.mpr hk'),?_⟩
  intro a hpos hlim u hu S hS
  simp only [lt_min_iff] at hlim
  obtain ⟨hat,had,hDa,h₀⟩ := hlim
  have hab := hat.trans_le htb
  obtain ⟨hc,hcm⟩ := hcosts a hpos hDa
  have hres := hsmall a hpos hat u hu
  have haway : ∀ x, away R δ x → W a u x ≤ κ+e := fun x hx =>
    hres x (le_trans (by linarith : δ/2 ≤ δ) hx)
  have hdec := hw a hpos hab h₀ u hu
  exact ⟨masked_bound hN hpos (hab.trans_le hb) hA hC had hdec haway (hk0.trans hk) hc S hS,
    eigen_bound hN hpos (hab.trans_le hb) hδ hA hC had hdec hres
      (hk0.trans hk) hk' hH hc hcm S hS⟩

end TF046M
end

namespace TF046S

theorem frozen_schur : (by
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
    ∀ (N : ℕ) (p q : ℝ), 2 ≤ N → 1 < p → p < 2 → 2*p < q →
    let X := EuclideanSpace ℝ (Fin N);
    let L := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure X);
    let n := q/p; let m := 2/p; let bound := min 2 (min (N : ℝ) ((N : ℝ)*(p-1)));
    let kernel := fun (α : ℝ) (x : X) => if x=0 then 0 else
      Real.Gamma (((N : ℝ)-α)/2)/(Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2))*‖x‖^(α-(N : ℝ));
    let realises := fun (α : ℝ) (w : X → ℝ) (T : L →L[ℝ] L) =>
      (∀ f g : L, inner ℝ (T f) g = inner ℝ f (T g)) ∧ ∀ h : X → ℝ,
        (∀ k : ℕ, ContDiff ℝ k h) → HasCompactSupport h → ∀ hh : MeasureTheory.MemLp h 2 MeasureTheory.volume,
        ∀ᵐ x ∂MeasureTheory.volume, T (hh.toLp h) x = Real.sqrt (w x)*(∫ y : X, kernel α (x-y)*Real.sqrt (w y)*h y);
    let centered' := fun (u : X → ℝ) => Continuous u ∧ (∀ x, 0 < u x) ∧
      (∃ C : ℝ, ∀ x, u x ≤ C) ∧ (∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ x, u x=g ‖x‖);
    let scale := fun (u : X → ℝ) => ((∫ x : X, (u x)^2)/(∫ x : X, (u x)^q))^(1/(q-2));
    let length := fun (u : X → ℝ) => ((scale u)^2*(∫ x : X, (u x)^2))^(1/(N : ℝ));
    let ρ := fun (u : X → ℝ) (x : X) => (scale u * u (length u • x))^p;
    let θ := fun (α : ℝ) => (q*((N : ℝ)+α)-2*(N : ℝ)*p)/((N : ℝ)*p*(q-2));
    let potential := fun (α : ℝ) (u : X → ℝ) (x : X) => ∫ y : X, kernel α (x-y)*ρ u y;
    let C := fun (α : ℝ) (u : X → ℝ) => ∫ x : X, potential α u x*ρ u x;
    let W := fun (α : ℝ) (u : X → ℝ) (x : X) => (C α u*(θ α*(m-1)*(ρ u x)^(m-2)+(1-θ α)*(n-1)*(ρ u x)^(n-2)))⁻¹;
    let _Wo := fun (u : X → ℝ) (x : X) => p*(u x)^(2*p-2)/((2-p)+(q-p)*(u x)^(q-2));
    let actual := fun (α : ℝ) (u : X → ℝ) => target N α p q u ∧ centered' u;
    ∀ α : ℝ, 0 < α → α < bound → ∀ u, actual α u →
      ∀ T : L →L[ℝ] L, realises α (W α u) T →
        ∃ S : Schur N, S.A = weighted α (W α u) ∧ T = S.operator) := by
  intro target N p q hN hp hp' hq X L n m bound kernel realises centered' scale length ρ θ potential C W Wo actual α hα hα' u hu
  let _ : NeZero N := ⟨by omega⟩
  have hn : α < (N:ℝ) := hα'.trans_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have he : ∀ᵐ x ∂volume, u x + (u x)^(q-1) = rawV α p u x * (u x)^(p-1) := hu.1.2.2.1
  have hpos : ∀ x, 0 < u x := hu.2.2.1
  have hel := rawV_euler (by linarith : 0 < p) hpos hu.2.1 hu.2.2.2.1 hu.2.2.2.2 he
  obtain ⟨S,hS,-⟩ := make_schur hp hp' hq hα hn hpos hu.2.1 hel
  have hl : 0 < length u := ((frozen_components N p q hN hp hp' hq).2.2.2.1 α u hu).2.1
  have hw : ∀ x, W α u x = (length u)^α * Wo u (length u • x) :=
    frozen_weight N p q hN hp hp' hq α u hu
  have hW : (S.dil hl).A = weighted α (W α u) := by
    funext x y
    change length u ^ N * S.A (length u • x) (length u • y) = _
    rw [hS]
    exact weighted_dil hl hw x y
  intro T hT
  have huniq := (frozen_components N p q hN hp hp' hq).2.2.2.2
  exact ⟨S.dil hl,hW,huniq α (W α u) T (S.dil hl).operator hT ((S.dil hl).realises hW)⟩

end TF046S


open MeasureTheory Set Real
noncomputable section
namespace TF046
end TF046
end

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.OriginalSymmetry TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace TF046C

theorem admissible {N : ℕ} {a p q : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hq : 2*p < q)
    (ha : 0 < a) (hab : a < min 2 (min (N:ℝ) ((N:ℝ)*(p-1)))) :
    Parameters.IsAdmissible ⟨N,a,p,q⟩ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hu := hab.trans_le (min_le_right _ _)
  refine ⟨by change 1 ≤ N; omega,ha,hu.trans_le (min_le_left _ _),?_,?_⟩
  · change ((N:ℝ)+a)/(N:ℝ) < p
    rw [div_lt_iff₀ hn]
    linarith only [hu.trans_le (min_le_right _ _)]
  · change 2*(N:ℝ)*p/((N:ℝ)+a) < q
    rw [div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left hq hn,mul_pos ha (by linarith : 0 < q)]

def original (N : ℕ) (a p q : ℝ) (u : Profile N) : Prop :=
  let b : Parameters := ⟨N,a,p,q⟩
  let adm := fun v : Profile N => MemLp v 2 volume ∧ MemLp v (ENNReal.ofReal q) volume ∧
    ¬ (v =ᵐ[volume] (fun _ => 0)) ∧
    (N:ℝ)*localEnergy b v - ((N:ℝ)+a)*interaction b v/(2*p)=0
  adm u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
    (∀ᵐ x ∂volume, u x + (u x)^(q-1) = TfcTf000.potential b u x * (u x)^(p-1)) ∧
    ∀ v, adm v → energy b u ≤ energy b v

theorem original_iff {N : ℕ} {a p q : ℝ} (hp : Parameters.IsAdmissible ⟨N,a,p,q⟩)
    (u : Profile N) :
    original N a p q u ↔ IsGroundState ⟨N,a,p,q⟩ u := by
  let b : Parameters := ⟨N,a,p,q⟩
  have hc (v : Profile N) :
      (MemLp v 2 volume ∧ MemLp v (ENNReal.ofReal q) volume ∧
        ¬ (v =ᵐ[volume] (fun _ => 0)) ∧
        (N:ℝ)*localEnergy b v - ((N:ℝ)+a)*interaction b v/(2*p)=0) ↔
          IsPohozaevCompetitor b v := by
    unfold IsPohozaevCompetitor
    rw [pohozaev_eq_localEnergy]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  constructor
  · rintro ⟨hu,hn,he,hm⟩
    have hpu := (hc u).mp hu
    exact ⟨hp,⟨hpu.1,hn,hpu.2.1,he⟩,hpu,fun v hv => hm v ((hc v).mpr hv)⟩
  · rintro ⟨-,hs,hu,hm⟩
    exact ⟨(hc u).mpr hu,hs.2.1,hs.2.2.2,fun v hv => hm v ((hc v).mp hv)⟩

theorem centered {b : Parameters} {v : Profile b.N} (hv : IsGroundState b v) (hp : b.p < 2) :
    ∃ (z : Space b.N) (u : Profile b.N),
      (IsGroundState b u ∧ Continuous u ∧ (∀ x, 0 < u x) ∧
        (∃ C : ℝ, ∀ x, u x ≤ C) ∧ (∃ g : ℝ → ℝ, AntitoneOn g (Ici 0) ∧ ∀ x, u x=g ‖x‖)) ∧
      (∀ᵐ x ∂volume, v (x+z)=u x) := by
  obtain ⟨v₀,hv₀,⟨z,hz⟩,⟨w⟩⟩ := original_ground_has_translated_weakRadialWitness hv
  obtain ⟨he,hc,hpos,-⟩ := ground_canonical_p_lt_two w hv₀ hp
  let u := positiveGroundRepresentative b v₀
  have hN := hv.isAdmissible.1
  let _ : NeZero b.N := ⟨by omega⟩
  obtain ⟨e,hne⟩ := exists_norm_eq (Space b.N) zero_le_one
  let g := fun r : ℝ => u (r • e)
  have hpoint {x : Space b.N} (hx : 0 < ‖x‖) : u x = w.radial ‖x‖ :=
    (ground_radial_inverse_p_lt_two w hv₀ hp hx).symm
  have hr (r : ℝ) (hr : 0 < r) : g r = w.radial r := by
    have hn : ‖r • e‖ = r := by rw [norm_smul,hne,mul_one,Real.norm_eq_abs,abs_of_pos hr]
    exact (hpoint (x := r • e) (hn.symm ▸ hr)).trans (congrArg w.radial hn)
  have heq (x : Space b.N) : u x = g ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx,g]
    · exact (hpoint (norm_pos_iff.mpr hx)).trans (hr _ (norm_pos_iff.mpr hx)).symm
  have hag : AntitoneOn g (Ioi 0) := by
    intro x hx y hy hxy
    rw [hr x hx,hr y hy]
    exact w.antitone hx hy hxy
  have hfull : AntitoneOn g (Ici 0) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le (show 0 ≤ x from hx) with rfl | hx'
    · rcases eq_or_lt_of_le (show 0 ≤ y from hy) with rfl | hy'
      · exact le_rfl
      have hg : Continuous g := hc.comp (continuous_id.smul continuous_const)
      have hsub : Ioo (0:ℝ) y ⊆ {r | g y ≤ g r} :=
        fun _ h => hag h.1 hy' h.2.le
      have ht : (0:ℝ) ∈ closure (Ioo 0 y) := by rw [closure_Ioo hy'.ne]; exact ⟨le_rfl,hy'.le⟩
      exact closure_minimal hsub (isClosed_le continuous_const hg) ht
    · exact hag hx' (hx'.trans_le hxy) hxy
  refine ⟨z,u,⟨(isGroundState_congr_ae he).mp hv₀,hc,hpos,
    ⟨g 0,fun x => (heq x).trans_le (hfull (mem_Ici.mpr le_rfl) (mem_Ici.mpr (norm_nonneg x)) (norm_nonneg x))⟩,g,hfull,heq⟩,?_⟩
  have ht := (measurePreserving_add_right volume z).quasiMeasurePreserving.ae hz
  filter_upwards [ht,he] with x hx hx'
  change v (x+z) = v₀ (x+z-z) at hx
  rw [add_sub_cancel_right] at hx
  exact hx.trans hx'

theorem frozen_center : (by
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
    ∀ (N : ℕ) (p q : ℝ), 2 ≤ N → 1 < p → p < 2 → 2*p < q →
    let X := EuclideanSpace ℝ (Fin N);
    let bound := min 2 (min (N : ℝ) ((N : ℝ)*(p-1)));
    let centered' := fun (u : X → ℝ) => Continuous u ∧ (∀ x, 0 < u x) ∧
      (∃ C : ℝ, ∀ x, u x ≤ C) ∧ (∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ x, u x=g ‖x‖);
    let actual := fun (α : ℝ) (u : X → ℝ) => target N α p q u ∧ centered' u;
    ∀ α : ℝ, 0 < α → α < bound →
      ∀ v, target N α p q v → ∃ (z : X) (u : X → ℝ), actual α u ∧
        (∀ᵐ x ∂MeasureTheory.volume, v (x+z)=u x)) := by
  intro target N p q hN hp hp2 hq X bound centered' actual α hα ha v hv
  have had := admissible hN hp hq hα ha
  have he (u : X → ℝ) : target N α p q u ↔ IsGroundState ⟨N,α,p,q⟩ u := original_iff had u
  obtain ⟨z,u,⟨hu,hh⟩,hz⟩ := centered ((he v).mp hv) hp2
  exact ⟨z,u,⟨(he u).mpr hu,hh⟩,hz⟩

end TF046C
end


noncomputable section
namespace TF046
/-- Uniform pointwise concentration at the normalized ball. -/
def Remaining : Prop := (by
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
    ∀ (N : ℕ) (p q : ℝ), 2 ≤ N → 1 < p → p < 2 → 2*p < q →
    let X := EuclideanSpace ℝ (Fin N);
    let n := q/p; let m := 2/p; let bound := min 2 (min (N : ℝ) ((N : ℝ)*(p-1)));
    let R := ((MeasureTheory.volume (Metric.ball (0 : X) 1)).toReal)^(-1/(N : ℝ));
    let κ := (1+(2-m)*(n-2)/2)⁻¹;
    let kernel := fun (α : ℝ) (x : X) => if x=0 then 0 else
      Real.Gamma (((N : ℝ)-α)/2)/(Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2))*‖x‖^(α-(N : ℝ));
    let centered' := fun (u : X → ℝ) => Continuous u ∧ (∀ x, 0 < u x) ∧
      (∃ C : ℝ, ∀ x, u x ≤ C) ∧ (∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ x, u x=g ‖x‖);
    let scale := fun (u : X → ℝ) => ((∫ x : X, (u x)^2)/(∫ x : X, (u x)^q))^(1/(q-2));
    let length := fun (u : X → ℝ) => ((scale u)^2*(∫ x : X, (u x)^2))^(1/(N : ℝ));
    let ρ := fun (u : X → ℝ) (x : X) => (scale u * u (length u • x))^p;
    let θ := fun (α : ℝ) => (q*((N : ℝ)+α)-2*(N : ℝ)*p)/((N : ℝ)*p*(q-2));
    let potential := fun (α : ℝ) (u : X → ℝ) (x : X) => ∫ y : X, kernel α (x-y)*ρ u y;
    let C := fun (α : ℝ) (u : X → ℝ) => ∫ x : X, potential α u x*ρ u x;
    let W := fun (α : ℝ) (u : X → ℝ) (x : X) => (C α u*(θ α*(m-1)*(ρ u x)^(m-2)+(1-θ α)*(n-1)*(ρ u x)^(n-2)))⁻¹;
    let _Wo := fun (u : X → ℝ) (x : X) => p*(u x)^(2*p-2)/((2-p)+(q-p)*(u x)^(q-2));
    let actual := fun (α : ℝ) (u : X → ℝ) => target N α p q u ∧ centered' u;
    ∀ δ : ℝ, 0 < δ → δ < R/4 →
    (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ d ≤ bound ∧ ∀ α : ℝ, 0 < α → α < d → ∀ u, actual α u →
      |ρ u 0 - 1| < e ∧ (∀ x : X, ‖x‖ ≤ R-δ → |ρ u x-1| < e ∧ |W α u x-κ| < e) ∧
      (∀ x : X, R+δ ≤ ‖x‖ → |ρ u x| < e ∧ |W α u x| < e)))

/-- Reduction to uniform concentration, established in the entry module. -/
theorem reduction (h : Remaining) : (by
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
    ∀ (N : ℕ) (p q : ℝ), 2 ≤ N → 1 < p → p < 2 → 2*p < q →
    let X := EuclideanSpace ℝ (Fin N);
    let L := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure X);
    let n := q/p; let m := 2/p; let bound := min 2 (min (N : ℝ) ((N : ℝ)*(p-1)));
    let R := ((MeasureTheory.volume (Metric.ball (0 : X) 1)).toReal)^(-1/(N : ℝ));
    let κ := (1+(2-m)*(n-2)/2)⁻¹;
    let kernel := fun (α : ℝ) (x : X) => if x=0 then 0 else
      Real.Gamma (((N : ℝ)-α)/2)/(Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2))*‖x‖^(α-(N : ℝ));
    let realises := fun (α : ℝ) (w : X → ℝ) (T : L →L[ℝ] L) =>
      (∀ f g : L, inner ℝ (T f) g = inner ℝ f (T g)) ∧ ∀ h : X → ℝ,
        (∀ k : ℕ, ContDiff ℝ k h) → HasCompactSupport h → ∀ hh : MeasureTheory.MemLp h 2 MeasureTheory.volume,
        ∀ᵐ x ∂MeasureTheory.volume, T (hh.toLp h) x = Real.sqrt (w x)*(∫ y : X, kernel α (x-y)*Real.sqrt (w y)*h y);
    let centered' := fun (u : X → ℝ) => Continuous u ∧ (∀ x, 0 < u x) ∧
      (∃ C : ℝ, ∀ x, u x ≤ C) ∧ (∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ x, u x=g ‖x‖);
    let scale := fun (u : X → ℝ) => ((∫ x : X, (u x)^2)/(∫ x : X, (u x)^q))^(1/(q-2));
    let length := fun (u : X → ℝ) => ((scale u)^2*(∫ x : X, (u x)^2))^(1/(N : ℝ));
    let ρ := fun (u : X → ℝ) (x : X) => (scale u * u (length u • x))^p;
    let θ := fun (α : ℝ) => (q*((N : ℝ)+α)-2*(N : ℝ)*p)/((N : ℝ)*p*(q-2));
    let potential := fun (α : ℝ) (u : X → ℝ) (x : X) => ∫ y : X, kernel α (x-y)*ρ u y;
    let C := fun (α : ℝ) (u : X → ℝ) => ∫ x : X, potential α u x*ρ u x;
    let W := fun (α : ℝ) (u : X → ℝ) (x : X) => (C α u*(θ α*(m-1)*(ρ u x)^(m-2)+(1-θ α)*(n-1)*(ρ u x)^(n-2)))⁻¹;
    let Wo := fun (u : X → ℝ) (x : X) => p*(u x)^(2*p-2)/((2-p)+(q-p)*(u x)^(q-2));
    let actual := fun (α : ℝ) (u : X → ℝ) => target N α p q u ∧ centered' u;
    (∃ d C₀ : ℝ, 0 < d ∧ d ≤ bound ∧ 0 < C₀ ∧ ∀ α : ℝ, 0 < α → α < d →
      (∀ v, target N α p q v → ∃ (z : X) (u : X → ℝ), actual α u ∧ (∀ᵐ x ∂MeasureTheory.volume, v (x+z)=u x)) ∧
      (∀ u, actual α u → (∫ x : X, (ρ u x)^m)=1 ∧ (∫ x : X, (ρ u x)^n)=1 ∧
        (∀ x, potential α u x=C α u*(θ α*(ρ u x)^(m-1)+(1-θ α)*(ρ u x)^(n-1)) ∧
          W α u x=(length u)^α*Wo u (length u • x) ∧ W α u x ≤ C₀*(1+‖x‖)^(-(N : ℝ)*(p-1))) ∧
        ∃ T T₀ : L →L[ℝ] L, realises α (W α u) T ∧ realises α (Wo u) T₀ ∧ ∀ f g : L,
          (∀ᵐ x ∂MeasureTheory.volume, g x=(length u)^((N : ℝ)/2)*f (length u • x)) →
          (∀ᵐ x ∂MeasureTheory.volume, T g x=(length u)^((N : ℝ)/2)*T₀ f (length u • x)))) ∧
    κ < 1 ∧ ∀ δ : ℝ, 0 < δ → δ < R/4 →
    (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ d ≤ bound ∧ ∀ α : ℝ, 0 < α → α < d → ∀ u, actual α u →
      |ρ u 0 - 1| < e ∧ (∀ x : X, ‖x‖ ≤ R-δ → |ρ u x-1| < e ∧ |W α u x-κ| < e) ∧
      (∀ x : X, R+δ ≤ ‖x‖ → |ρ u x| < e ∧ |W α u x| < e)) ∧
    let mask := fun (f : L) (x : X) => if δ ≤ |‖x‖-R| then f x else 0;
    (∀ κ' : ℝ, κ < κ' → κ' < 1 → ∃ d : ℝ, 0 < d ∧ d ≤ bound ∧ ∀ α : ℝ, 0 < α → α < d →
      ∀ u, actual α u → ∀ T : L →L[ℝ] L, realises α (W α u) T →
      ∀ f : L, (∀ᵐ x ∂MeasureTheory.volume, f x=mask f x) → (MeasureTheory.eLpNorm (mask (T f)) 2 MeasureTheory.volume).toReal ≤ κ'*‖f‖) ∧
    (∃ d C₁ : ℝ, 0 < d ∧ d ≤ bound ∧ 0 < C₁ ∧ ∀ α : ℝ, 0 < α → α < d →
      ∀ u, actual α u → ∀ T : L →L[ℝ] L, realises α (W α u) T →
      ∀ f : L, ‖f‖=1 → T f=f → (∃ g : ℝ → ℝ, ∀ᵐ x ∂MeasureTheory.volume, f x=g ‖x‖) →
        (MeasureTheory.eLpNorm (mask f) 2 MeasureTheory.volume).toReal ≤ C₁*α)) := by
  intro target N p q hN hp hp2 hq X L n m bound R κ kernel realises centered' scale length ρ θ potential C W Wo actual
  obtain ⟨hk, hb0, hR, hnorm, -⟩ := frozen_components N p q hN hp hp2 hq
  have hR0 : 0 < R := hR
  have hrest := h N p q hN hp hp2 hq
  let d := bound
  have hd : 0 < d := hb0
  have hd' : d ≤ bound := le_rfl
  have hfirst := TF046C.frozen_center N p q hN hp hp2 hq
  obtain ⟨K,hK,hdecay⟩ := frozen_decay N p q hN hp hp2 hq
  obtain ⟨d₀,hd₀,_,hpeak⟩ :=
    (hrest (R/8) (by positivity) (by linarith)) (1/2) (by norm_num)
  refine ⟨⟨min d d₀,K,lt_min hd hd₀,(min_le_left _ _).trans hd',hK,?_⟩,hk,?_⟩
  · intro α hα hmin
    obtain ⟨hα',hα₀⟩ := lt_min_iff.mp hmin
    refine ⟨hfirst α hα hα',?_⟩
    intro u hu
    obtain ⟨-, -, h2,hQ⟩ := hnorm α u hu
    obtain ⟨h0,hin,-⟩ := hpeak α hα hα₀ u hu
    have hz : ‖(0 : X)‖ ≤ R - R/8 := by rw [norm_zero]; linarith
    have hpt := hdecay α hα (lt_of_lt_of_le hα' hd') u hu h0 (hin 0 hz).2
    have hop := TF046S.frozen_operators N p q hN hp hp2 hq α hα (lt_of_lt_of_le hα' hd') u hu
    refine ⟨h2,hQ,?_,hop⟩
    intro x
    exact ⟨frozen_potential N p q hN hp hp2 hq α u hu x,
      frozen_weight N p q hN hp hp2 hq α u hu x,hpt x⟩
  · intro δ hδ hδ'
    have hp0 : 0 < p := by linarith
    have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hm : 0 < 2-m := sub_pos.mpr ((div_lt_iff₀ hp0).mpr (by linarith))
    have hn2 : 0 < n-2 := sub_pos.mpr ((lt_div_iff₀ hp0).mpr hq)
    have hk0 : 0 < κ := by unfold κ; positivity
    have hk1 : κ < 1 := hk
    let r := (N:ℝ)*(p-1)/2
    have hr : 0 < r := div_pos (mul_pos hn (sub_pos.mpr hp)) (by norm_num)
    have hb : bound ≤ (N:ℝ) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hwear : ∀ α, 0 < α → α < bound → α < d₀ → ∀ u, actual α u →
        ∀ x, W α u x ≤ K*(1+‖x‖)^(-(2*r)) := by
      intro α hα ha hα₀ u hu
      obtain ⟨h0,hin,-⟩ := hpeak α hα hα₀ u hu
      have hz : ‖(0 : X)‖ ≤ R - R/8 := by rw [norm_zero]; linarith
      have hpt := hdecay α hα ha u hu h0 (hin 0 hz).2
      rw [show -(2*r) = -(N:ℝ)*(p-1) by unfold r; ring]
      exact hpt
    have haway : ∀ δ' : ℝ, 0 < δ' → δ' < R/4 → ∀ e : ℝ, 0 < e →
        ∃ t : ℝ, 0 < t ∧ t ≤ bound ∧ ∀ α, 0 < α → α < t → ∀ u, actual α u →
          ∀ x, TF046M.away R δ' x → W α u x ≤ κ+e := by
      intro s hs hs' e he
      obtain ⟨t,ht,htb,hest⟩ := hrest s hs hs' e he
      refine ⟨t,ht,htb,?_⟩
      intro α hα ha u hu x hx
      obtain ⟨-,hin,hout⟩ := hest α hα ha u hu
      change s ≤ |‖x‖-R| at hx
      rcases le_abs.mp hx with h | h
      · have hz : R+s ≤ ‖x‖ := by linarith
        linarith [(abs_lt.mp (hout x hz).2).2]
      · have hz : ‖x‖ ≤ R-s := by linarith
        linarith [(abs_lt.mp (hin x hz).2).2]
    have hsch := TF046S.frozen_schur N p q hN hp hp2 hq
    refine ⟨hrest δ hδ hδ',?_,?_⟩
    · intro k hκ hκ'
      obtain ⟨t,_,ht,htb,_,hall⟩ :=
        TF046M.uniform actual W hN hk0 hκ hκ' hδ hδ' hr hK hb hd₀ hwear haway
      refine ⟨t,ht,htb,?_⟩
      intro α hα hα' u hu T hT
      obtain ⟨S,hS,hT'⟩ := hsch α hα (hα'.trans_le htb) u hu T hT
      subst T
      exact (hall α hα hα' u hu S hS).1
    · let k := (κ+1)/2
      have hκ : κ < k := by unfold k; linarith
      have hκ' : k < 1 := by unfold k; linarith
      obtain ⟨t,H,ht,htb,hH,hall⟩ :=
        TF046M.uniform actual W hN hk0 hκ hκ' hδ hδ' hr hK hb hd₀ hwear haway
      refine ⟨t,H,ht,htb,hH,?_⟩
      intro α hα hα' u hu T hT f hf he _
      obtain ⟨S,hS,hT'⟩ := hsch α hα (hα'.trans_le htb) u hu T hT
      subst T
      exact (hall α hα hα' u hu S hS).2 f hf he

end TF046
end

