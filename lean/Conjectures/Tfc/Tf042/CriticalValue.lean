import Conjectures.Tfc.Tf042.Transform

-- Frozen
section
def Frozen042 : Prop := (by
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
    ∀ N : ℕ, 1 ≤ N → let X := EuclideanSpace ℝ (Fin N);
    let σ := (N : ℝ)*(MeasureTheory.volume (Metric.ball (0 : X) 1)).toReal;
    let ψ := fun x : ℝ => deriv Real.Gamma x / Real.Gamma x;
    let κ := -(ψ ((N : ℝ)/2)+ψ 1)/2-Real.log 2;
    let M := fun (m : ℝ) (f : X → ℝ) => AEMeasurable f MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ f x) ∧
      (∫ x : X, |f x|^m)=1 ∧ (∫ x : X, |f x|^2)=1;
    let H := fun (f : X → ℝ) => ∫⁻ z : X, if 0<‖z‖ ∧ ‖z‖<1 then
      ENNReal.ofReal (‖z‖^(-(N : ℝ))*(∫ x : X, |f (x-z)-f x|^2)) else 0;
    let J := fun (f : X → ℝ) => κ*(∫ x : X, |f x|^2) - (H f).toReal/(2*σ) +
      (∫ z : X, if 1 < ‖z‖ then ‖z‖^(-(N : ℝ))*(∫ x : X, f x*f (x-z)) else 0)/σ;
    let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
    let maxer := fun (m : ℝ) (f : X → ℝ) => M m f ∧ centered f ∧ H f ≠ ⊤ ∧
      (∀ g, M m g → H g ≠ ⊤ → J g ≤ J f);
    let tend := fun (v : ℕ → ℝ) (a : ℝ) => Filter.Tendsto v Filter.atTop (nhds a);
    let strong := fun (s : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x-b x) (ENNReal.ofReal s) MeasureTheory.volume) Filter.atTop (nhds 0);
    let select := fun (m : ℝ) (f : X → ℝ) =>
      let p := 2/m;
      let bound := min (N : ℝ) ((N : ℝ)*(p-1));
      (∀ α : ℝ, 0 < α → α < bound → (∃ u, target N α p (2*p) u) ∧
        (∀ u, target N α p (2*p) u → ∃ z : X, centered (fun x => u (z+x)))) ∧
      ∀ (α : ℕ → ℝ) (u : ℕ → X → ℝ) (y : ℕ → X), tend α 0 →
      (∀ j, 0 < α j ∧ α j < bound ∧ target N (α j) p (2*p) (u j) ∧ centered (fun x => u j (y j+x))) →
      let A := fun j => ∫ x : X, |u j x|^2;
      let B := fun j => ∫ x : X, |u j x|^(2*p);
      let c := fun j => (A j / B j)^(1/(2-m));
      let d := fun j => (1/((c j)^2*B j))^(1/(N : ℝ));
      let ρ := fun (j : ℕ) (x : X) => c j*|u j (y j+(d j)⁻¹ • x)|^p;
      let w := fun (j : ℕ) (x : X) => (ρ j x)^(1/p);
      strong m ρ f ∧ strong 2 ρ f ∧ strong 2 w (fun x => |f x|^(1/p)) ∧ strong (2*p) w (fun x => |f x|^(1/p));
    let single := fun m => ∃ f, maxer m f ∧ (∀ g, maxer m g → g =ᵐ[MeasureTheory.volume] f) ∧ select m f;
    let Y := EuclideanSpace ℝ (Fin (N+1));
    let Ω := ((N+1 : ℕ) : ℝ)*(MeasureTheory.volume (Metric.ball (0 : Y) 1)).toReal;
    let b₀ := fun x : X => Ω^(-(1:ℝ)/2)*(2/(1+‖x‖^2))^((N : ℝ)/2);
    let Ent := fun (b : X → ℝ) => ∫ x : X, (b x)^2 * Real.log (b x);
    let a := Real.exp (-2*Ent b₀/(N : ℝ));
    let b := fun x : X => a^((N : ℝ)/2)*b₀ (a • x);
    let C := -ψ ((N : ℝ)/2)-Real.log Ω/(N : ℝ);
    ∃ e : ℝ, 0 < e ∧ e < 1/4 ∧ (∀ m : ℝ, 2-e < m → m < 2 → single m) ∧
    (∫ x : X, (b x)^2)=1 ∧ Ent b=0 ∧
    ∀ (m : ℕ → ℝ) (f : ℕ → X → ℝ), tend m 2 →
    (∀ j, 2-e < m j ∧ m j < 2 ∧ maxer (m j) (f j)) →
    tend (fun j => J (f j)) C ∧ strong 2 f b ∧ tend (fun j => ∫ x : X, |f j x-b x|^(m j)) 0)
end

-- RootNorm
section
open MeasureTheory Filter Topology
noncomputable section
namespace Dot042

theorem power_sub_bound {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 < r) (hr' : r ≤ 1) : |a^r - b^r| ≤ |a-b|^r := by
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb h hr.le)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_iff_le_add.mpr (by
      simpa only [sub_add_cancel] using Real.rpow_add_le_add_rpow (sub_nonneg.mpr h) hb hr.le hr')
  · rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr
      (Real.rpow_le_rpow ha h hr.le)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_iff_le_add.mpr (by
      simpa only [sub_add_cancel] using Real.rpow_add_le_add_rpow (sub_nonneg.mpr h) ha hr.le hr')

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
def strong (μ : Measure X) (s : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) :=
  Tendsto (fun j => eLpNorm (fun x => v j x - b x) (ENNReal.ofReal s) μ) atTop (𝓝 0)

theorem strong_power {r s : ℝ} {g : ℕ → X → ℝ} {f : X → ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hs : 0 ≤ s)
    (hg : ∀ j, AEMeasurable (g j) μ) (hn : ∀ j, ∀ᵐ x ∂μ, 0 ≤ g j x)
    (hf : AEMeasurable f μ) (h : strong μ (s*r) g f) :
    strong μ s (fun j x => (g j x)^r) (fun x => |f x|^r) := by
  unfold strong at *
  rw [ENNReal.ofReal_mul hs] at h
  have t := (ENNReal.continuous_rpow_const (y := r)).continuousAt.tendsto.comp h
  rw [ENNReal.zero_rpow_of_pos hr] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => bot_le) (fun j => ?_)
  change _ ≤ eLpNorm (fun x => g j x - f x)
    (ENNReal.ofReal s * ENNReal.ofReal r) μ ^ r
  rw [← eLpNorm_norm_rpow (fun x => g j x - f x) ((hg j).sub hf).aestronglyMeasurable hr]
  refine eLpNorm_mono_ae_real (((hg j).pow_const r).sub (hf.abs.pow_const r)).aestronglyMeasurable ?_
  filter_upwards [hn j] with x hx
  simp only [Real.norm_eq_abs]
  refine (power_sub_bound hx (abs_nonneg _) hr hr').trans (Real.rpow_le_rpow (abs_nonneg _) ?_ hr.le)
  simpa only [abs_of_nonneg hx] using abs_abs_sub_abs_le_abs_sub (g j x) (f x)

theorem selected_limits {m p : ℝ} {ρ : ℕ → X → ℝ} {f : X → ℝ}
    (hm : 0 < m) (hm' : m < 2) (hp : p = 2/m)
    (hg : ∀ j, AEMeasurable (ρ j) μ) (hn : ∀ j, ∀ᵐ x ∂μ, 0 ≤ ρ j x)
    (hf : AEMeasurable f μ) (h : strong μ m ρ f) (h' : strong μ 2 ρ f) :
    let w := fun (j : ℕ) (x : X) => (ρ j x)^(1/p)
    strong μ m ρ f ∧ strong μ 2 ρ f ∧ strong μ 2 w (fun x => |f x|^(1/p)) ∧
      strong μ (2*p) w (fun x => |f x|^(1/p)) := by
  have hp1 : 1 < p := by rw [hp, lt_div_iff₀ hm]; linarith
  have hp0 : 0 < p := by linarith
  have hr : 0 < 1/p := by positivity
  have hr' : 1/p ≤ 1 := by rw [div_le_iff₀ hp0]; linarith
  refine ⟨h, h', strong_power hr hr' (by norm_num) hg hn hf ?_,
    strong_power hr hr' (by positivity) hg hn hf ?_⟩
  · rwa [show 2 * (1/p) = m by rw [hp]; field_simp]
  · rwa [show 2 * p * (1/p) = 2 by field_simp]
end Dot042
end
end

-- Mass
section
open Real MeasureTheory Module Set
noncomputable section
namespace Dot042
abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

theorem radial_integral (N : ℕ) {r : ℝ} (hr : (N : ℝ)/2 < r) :
    (∫ x : Space N, (1 + ‖x‖^2)^(-r)) * Gamma r =
      π^((N : ℝ)/2) * Gamma (r - (N : ℝ)/2) := by
  let F := fun (t : ℝ) (x : Space N) => t^(r-1) * exp (-((1 + ‖x‖^2)*t))
  have hr0 : 0 < r := by linarith [(Nat.cast_nonneg (α := ℝ) N)]
  have hs : 0 < r - (N : ℝ)/2 := sub_pos.mpr hr
  have hleft (x : Space N) : (∫ t in Ioi (0 : ℝ), F t x) =
      (1 + ‖x‖^2)^(-r) * Gamma r := by
    rw [rpow_neg (by positivity), ← inv_rpow (by positivity), ← one_div]
    exact integral_rpow_mul_exp_neg_mul_Ioi hr0 (by positivity)
  have hright (t : ℝ) (ht : 0 < t) : (∫ x, F t x) =
      π^((N : ℝ)/2) * (exp (-t) * t^(r-(N : ℝ)/2-1)) := by
    have hfun : F t = fun x => t^(r-1) * exp (-t) * exp (-t * ‖x‖^2) := by
      funext x
      dsimp only [F]
      rw [mul_assoc, ← exp_add]
      ring_nf
    rw [hfun, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm ht,
      finrank_euclideanSpace_fin, div_rpow pi_pos.le ht.le,
      show r - (N : ℝ) / 2 - 1 = (r-1) - (N : ℝ)/2 by ring, rpow_sub ht (r-1) ((N : ℝ)/2)]
    ring
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod volume) := by
    apply (integrable_prod_iff (by unfold F Function.uncurry; fun_prop)).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      by_contra hn
      have e := integral_undef hn
      change (∫ x, F t x) = 0 at e
      rw [hright t ht] at e
      have ht' : 0 < t := ht
      exact (ne_of_gt (by positivity)) e
    · refine ((GammaIntegral_convergent hs).integrable.const_mul (π^((N : ℝ)/2))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change _ = ∫ x, ‖F t x‖
      rw [← hright t ht]
      apply integral_congr_ae
      filter_upwards with x
      have ht' : 0 < t := ht
      exact (Real.norm_of_nonneg (show 0 ≤ F t x by unfold F; positivity)).symm
  have he := integral_integral_swap (f := F) hi
  simp_rw [hleft, integral_mul_const] at he
  rw [← he, Gamma_eq_integral hs, ← integral_const_mul]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hright t ht)
end Dot042
end
end

-- Sphere
section
open Real MeasureTheory Module Set
noncomputable section
namespace Dot042
def area (N : ℕ) : ℝ :=
  ((N+1 : ℕ) : ℝ)*(volume (Metric.ball (0 : Space (N+1)) 1)).toReal

theorem area_pos (N : ℕ) : 0 < area N := by
  unfold area
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  have := Gamma_pos_of_pos (show (0:ℝ) < ((N + 1 : ℕ) : ℝ) / 2 + 1 by positivity)
  rw [ENNReal.toReal_ofReal (by positivity)]
  positivity

theorem area_gamma (N : ℕ) (hN : 1 ≤ N) :
    area N * Gamma N = (2 : ℝ)^N * π^((N : ℝ)/2) * Gamma ((N : ℝ)/2) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hg := Gamma_pos_of_pos (show 0 < ((N : ℝ) + 1)/2 by positivity)
  have hd := Gamma_mul_Gamma_add_half ((N : ℝ)/2)
  rw [show (N : ℝ)/2 + 1/2 = ((N : ℝ)+1)/2 by ring, mul_div_cancel₀ _ (two_ne_zero' ℝ),
    rpow_sub (by norm_num : (0 : ℝ) < 2), rpow_one, rpow_natCast] at hd
  have hpi : √π ^ N = π ^ ((N : ℝ)/2) := by
    rw [sqrt_eq_rpow, ← rpow_mul_natCast pi_pos.le, show 1 / (2 : ℝ) * N = N / 2 by ring]
  unfold area
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    Nat.cast_add, Nat.cast_one, Gamma_add_one (by positivity), ENNReal.toReal_ofReal (by positivity),
    pow_succ, hpi]
  have hp : (0 : ℝ) < 2^N := by positivity
  field_simp at hd ⊢
  nlinarith [congrArg (fun z : ℝ => z * π ^ ((N : ℝ)/2)) hd]

def base (N : ℕ) (x : Space N) :=
  area N ^ (-(1:ℝ)/2) * (2/(1+‖x‖^2))^((N : ℝ)/2)

theorem base_pos (N : ℕ) (x : Space N) : 0 < base N x := by
  have := area_pos N
  unfold base
  positivity

theorem half_square {a : ℝ} (ha : 0 ≤ a) (r : ℝ) : (a^(r/2))^2 = a^r := by
  rw [← rpow_mul_natCast ha]
  norm_num

theorem base_square (N : ℕ) (x : Space N) :
    (base N x)^2 = ((area N)⁻¹ * (2:ℝ)^N) * (1 + ‖x‖^2)^(-(N : ℝ)) := by
  unfold base
  rw [mul_pow, half_square (area_pos N).le, half_square (by positivity),
    rpow_neg_one, div_rpow (by norm_num) (by positivity), rpow_neg (by positivity), rpow_natCast]
  ring

theorem base_mass (N : ℕ) (hN : 1 ≤ N) : (∫ x, (base N x)^2) = 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hi := radial_integral N (r := N) (by linarith)
  rw [show (N : ℝ) - N/2 = N/2 by ring] at hi
  have hg := Gamma_pos_of_pos hn
  have ha := area_pos N
  simp_rw [base_square, integral_const_mul]
  apply mul_right_cancel₀ hg.ne'
  rw [mul_assoc, hi, one_mul, ← mul_assoc, mul_assoc (area N)⁻¹,
    mul_assoc (area N)⁻¹, ← area_gamma N hN, inv_mul_cancel_left₀ ha.ne']
end Dot042
end
end

-- Entropy
section
open Real MeasureTheory Module Set
noncomputable section
namespace Dot042

theorem log_weight_integrable (N : ℕ) (hN : 1 ≤ N) :
    Integrable (fun x : Space N => (1 + ‖x‖^2)^(-(N:ℝ)) * log (1+‖x‖^2)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let e := (N:ℝ)/4
  have he : 0 < e := by unfold e; positivity
  have hi : Integrable (fun x : Space N => (1 + ‖x‖^2)^(-(N:ℝ)+e)) := by
    rw [show -(N:ℝ) + e = -(2*(N-e))/2 by ring]
    apply integrable_rpow_neg_one_add_norm_sq
    rw [finrank_euclideanSpace_fin]
    unfold e
    linarith
  refine (hi.div_const e).mono' (by fun_prop) ?_
  filter_upwards with x
  have hu : 1 ≤ 1+‖x‖^2 := by simp
  have hu' : 0 < 1+‖x‖^2 := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (log_nonneg hu)),
    rpow_add hu', mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (log_le_rpow_div hu'.le he) (by positivity)

theorem base_entropy_integrable (N : ℕ) (hN : 1 ≤ N) :
    Integrable (fun x => (base N x)^2 * log (base N x)) := by
  have hi : Integrable (fun x => (base N x)^2) := by
    by_contra hn
    have := base_mass N hN
    rw [integral_undef hn] at this
    exact zero_ne_one this
  have hj := (log_weight_integrable N hN).const_mul ((area N)⁻¹ * (2:ℝ)^N)
  refine ((hi.mul_const ((-1 / 2 : ℝ)*log (area N) + ((N:ℝ)/2) * log 2)).sub
    (hj.mul_const ((N:ℝ)/2))).congr ?_
  filter_upwards with x
  have ha := area_pos N
  have hl : log (base N x) = (-1 / 2 : ℝ)*log (area N) +
      ((N:ℝ)/2)*(log 2 - log (1+‖x‖^2)) := by
    unfold base
    rw [log_mul (by positivity) (by positivity), log_rpow ha, log_rpow (by positivity),
      log_div (by norm_num) (by positivity)]
  simp only [Pi.sub_apply, hl, base_square]
  ring

def entropy {N : ℕ} (f : Space N → ℝ) := ∫ x, (f x)^2 * log (f x)
def scale (N : ℕ) := exp (-2 * entropy (base N) / (N:ℝ))
def bubble (N : ℕ) (x : Space N) :=
  (scale N)^((N:ℝ)/2) * base N (scale N • x)

theorem bubble_mass (N : ℕ) (hN : 1 ≤ N) : (∫ x, (bubble N x)^2) = 1 := by
  have ha : 0 < scale N := exp_pos _
  simp_rw [bubble, mul_pow, half_square ha.le, rpow_natCast, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x => (base N x)^2) (scale N)
    (hR := ha.le), finrank_euclideanSpace_fin, base_mass N hN, smul_eq_mul, mul_one,
    mul_inv_cancel₀ (by positivity)]

theorem bubble_entropy (N : ℕ) (hN : 1 ≤ N) : entropy (bubble N) = 0 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have ha : 0 < scale N := exp_pos _
  have hi : Integrable (fun x => (base N x)^2) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans (base_mass N hN))
  let k := ((N:ℝ)/2) * log (scale N)
  let F := fun x => (base N x)^2 * k + (base N x)^2 * log (base N x)
  have hF : (∫ x, F x) = 0 := by
    unfold F
    rw [integral_add (hi.mul_const k) (base_entropy_integrable N hN),
      integral_mul_const, base_mass N hN]
    change 1 * k + entropy (base N) = 0
    unfold k scale
    rw [log_exp]
    field_simp
    ring
  have eq (x : Space N) : (bubble N x)^2 * log (bubble N x) =
      scale N ^ N * F (scale N • x) := by
    unfold bubble F k
    rw [mul_pow, half_square ha.le, rpow_natCast, log_mul (by positivity)
      (base_pos N _).ne', log_rpow ha]
    ring
  unfold entropy
  simp_rw [eq, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume F (scale N) (hR := ha.le),
    hF, smul_zero, mul_zero]
end Dot042
end
end

-- Tail
section
open Real MeasureTheory Module
noncomputable section
namespace Dot042
theorem bubble_pos (N : ℕ) (x : Space N) : 0 < bubble N x :=
  mul_pos (rpow_pos_of_pos (exp_pos _) _) (base_pos N _)

theorem bubble_meas (N : ℕ) : Measurable (bubble N) := by
  unfold bubble base
  fun_prop

theorem bubble_power (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    Integrable (fun x => bubble N x ^ p) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hi : Integrable (fun x : Space N => (1+‖x‖^2)^(-((N:ℝ)*p)/2)) := by
    apply integrable_rpow_neg_one_add_norm_sq
    rw [finrank_euclideanSpace_fin]
    exact lt_mul_of_one_lt_right hn hp
  have ha : 0 < scale N := exp_pos _
  have ho := area_pos N
  let C := scale N ^ ((N:ℝ)/2) * area N ^ (-(1:ℝ)/2) * (2:ℝ)^((N:ℝ)/2)
  refine (((integrable_comp_smul_iff volume _ ha.ne').mpr hi).const_mul (C^p)).congr ?_
  filter_upwards with x
  have h : bubble N x = C * (1 + ‖scale N • x‖^2)^(-((N:ℝ)/2)) := by
    unfold bubble base C
    rw [div_rpow (by norm_num) (by positivity), rpow_neg (by positivity)]
    ring
  have hc : 0 < C := by unfold C; positivity
  rw [h, mul_rpow hc.le (by positivity), ← rpow_mul (by positivity)]
  rw [show -((N:ℝ)/2) * p = -((N:ℝ)*p)/2 by ring]

theorem moving_bound {x m : ℝ} (hx : 0 < x) (hm : 3/2 ≤ m) (hu : m ≤ 2) :
    x^m ≤ x^((3:ℝ)/2) + x^2 := by
  rcases le_total x 1 with h | h
  · exact le_add_of_le_of_nonneg (rpow_le_rpow_of_exponent_ge hx h hm) (sq_nonneg _)
  · exact le_add_of_nonneg_of_le (by positivity)
      ((rpow_le_rpow_of_exponent_le h hu).trans_eq (rpow_two _))

theorem gap_bound {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 1 ≤ m) :
    |a-b|^m ≤ |a|^m + b^m - 2 * min (|a|^m) (b^m) := by
  rw [abs_of_nonneg ha]
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right (rpow_le_rpow hb h (by linarith))]
    have ht := add_rpow_le_rpow_add (sub_nonneg.mpr h) hb hm
    rw [sub_add_cancel] at ht
    linarith
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), min_eq_left (rpow_le_rpow ha h (by linarith))]
    have ht := add_rpow_le_rpow_add (sub_nonneg.mpr h) ha hm
    rw [sub_add_cancel] at ht
    linarith
end Dot042
end
end

-- Moving
section
open Filter Topology Real MeasureTheory
noncomputable section
namespace Dot042
variable {N : ℕ} {m : ℕ → ℝ} {f : ℕ → Space N → ℝ}

theorem moving_ae (hN : 1 ≤ N) (hm : Tendsto m atTop (𝓝 2))
    (hb : ∀ i, 3/2 ≤ m i ∧ m i ≤ 2)
    (hn : ∀ i, ∀ᵐ x, 0 ≤ f i x)
    (hv : ∀ i, (∫ x, |f i x|^(m i)) = 1)
    (hl : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (bubble N x))) :
    Tendsto (fun i => ∫ x, |f i x - bubble N x|^(m i)) atTop (𝓝 0) := by
  let B := bubble N
  let U := fun x => B x ^ ((3:ℝ)/2) + (B x)^2
  let F := fun i x => |f i x| ^ (m i)
  let G := fun i x => B x ^ (m i)
  let W := fun i x => min (F i x) (G i x)
  have hp (x) : 0 < B x := bubble_pos N x
  have hsq : Integrable (fun x => (B x)^2) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans (bubble_mass N hN))
  have hU : Integrable U := (bubble_power N hN (by norm_num : (1:ℝ) < 3/2)).add hsq
  have hG (i) : Integrable (G i) :=
    bubble_power N hN (by linarith [(hb i).1] : 1 < m i)
  have hF (i) : Integrable (F i) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans (hv i))
  have hW (i) : Integrable (W i) := (hF i).inf (hG i)
  have hdom (i x) : G i x ≤ U x := moving_bound (hp x) (hb i).1 (hb i).2
  have hGl (x) : Tendsto (fun i => G i x) atTop (𝓝 (B x ^ 2)) := by
    rw [← rpow_two]
    exact tendsto_const_nhds.rpow hm (Or.inl (hp x).ne')
  have hGlim : Tendsto (fun i => ∫ x, G i x) atTop (𝓝 1) := by
    rw [← bubble_mass N hN]
    refine tendsto_integral_of_dominated_convergence U (fun i => (hG i).aestronglyMeasurable)
      hU ?_ (Eventually.of_forall hGl)
    intro i
    filter_upwards with x
    rw [Real.norm_of_nonneg (rpow_pos_of_pos (hp x) (m i)).le]
    exact hdom i x
  have hWlim : Tendsto (fun i => ∫ x, W i x) atTop (𝓝 1) := by
    rw [← bubble_mass N hN]
    refine tendsto_integral_of_dominated_convergence U (fun i => (hW i).aestronglyMeasurable)
      hU ?_ ?_
    · intro i
      filter_upwards with x
      have hw : 0 ≤ W i x := le_min (rpow_nonneg (abs_nonneg _) _) (rpow_pos_of_pos (hp x) _).le
      rw [Real.norm_of_nonneg hw]
      exact (min_le_right _ _).trans (hdom i x)
    · filter_upwards [hl] with x hx
      have ht : Tendsto (fun i => F i x) atTop (𝓝 (B x ^ 2)) := by
        have hh := hx.abs.rpow hm (Or.inr (by norm_num : (0:ℝ) < 2))
        rwa [abs_of_pos (bubble_pos N x), rpow_two] at hh
      simpa only [min_self] using ht.min (hGl x)
  have ht : Tendsto (fun i => 1 + (∫ x, G i x) - 2 * (∫ x, W i x)) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := (1:ℝ)) |>.add hGlim).sub (hWlim.const_mul 2) using 2
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => integral_nonneg (fun _ => rpow_nonneg (abs_nonneg _) _)) ?_
  intro i
  have hcap : Integrable (fun x => F i x + G i x - 2 * W i x) :=
    ((hF i).add (hG i)).sub ((hW i).const_mul 2)
  refine (integral_mono_of_nonneg (Eventually.of_forall (fun _ => rpow_nonneg (abs_nonneg _) _))
    hcap ?_).trans_eq ?_
  · filter_upwards [hn i] with x hx
    exact gap_bound hx (hp x).le (by linarith [(hb i).1])
  · have hsum : Integrable (fun x => F i x + G i x) := (hF i).add (hG i)
    rw [integral_sub hsum ((hW i).const_mul 2), integral_add (hF i) (hG i),
      integral_const_mul, show (∫ x, F i x) = 1 from hv i]

theorem moving_limit (hN : 1 ≤ N) (hm : Tendsto m atTop (𝓝 2))
    (hb : ∀ i, 3/2 ≤ m i ∧ m i ≤ 2)
    (hn : ∀ i, ∀ᵐ x, 0 ≤ f i x)
    (hv : ∀ i, (∫ x, |f i x|^(m i)) = 1)
    (hs : strong volume 2 f (bubble N)) :
    Tendsto (fun i => ∫ x, |f i x - bubble N x|^(m i)) atTop (𝓝 0) := by
  have ht : TendstoInMeasure volume f atTop (bubble N) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := ENNReal.ofReal 2) (by norm_num) hs
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hlim⟩ := (ht.comp hns).exists_seq_tendsto_ae
  exact ⟨ms, moving_ae (f := fun i => f (ns (ms i))) hN
    ((hm.comp hns).comp hms.tendsto_atTop) (fun _ => hb _) (fun _ => hn _) (fun _ => hv _) hlim⟩
end Dot042
end
end

-- Bridge
section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf042Selection.Height041 Tf042Selection.Selection033
open scoped ENNReal
noncomputable section
namespace Dot042

def psi (x : ℝ) := deriv Real.Gamma x / Real.Gamma x
def offset (N : ℕ) := -(psi ((N:ℝ)/2)+psi 1)/2 - Real.log 2
def threshold (N : ℕ) := -psi ((N:ℝ)/2) - Real.log (area N)/(N:ℝ)

def NearUnique (N : ℕ) : Prop :=
  ∃ e : ℝ, 0 < e ∧ e < 1/4 ∧
    ∀ m : ℝ, 2-e < m → m < 2 → UniqueAt N (2/m)

def Limit (N : ℕ) : Prop :=
  ∀ (m : ℕ → ℝ) (f : ℕ → Profile N), Tendsto m atTop (𝓝 2) →
    (∀ j, 3/2 ≤ m j ∧ m j < 2 ∧ maxer (offset N) (m j) (f j)) →
    Tendsto (fun j => literalJ (offset N) (f j)) atTop (𝓝 (threshold N)) ∧
      Dot042.strong volume 2 f (bubble N)

theorem assemble (hu : ∀ N, 1 ≤ N → NearUnique N)
    (hl : ∀ N, 1 ≤ N → Limit N) : Frozen042 := by
  unfold Frozen042
  intro target N hN X σ ψ κ M H J centered maxer tend strong select single Y Ω b₀ Ent a b C
  obtain ⟨e, he, he', hU⟩ := hu N hN
  refine ⟨e, he, he', ?_, bubble_mass N hN, bubble_entropy N hN, ?_⟩
  · intro m hm hm'
    have hm₀ : 0 < m := by linarith
    let p := 2/m
    have hp : 1 < p := (one_lt_div hm₀).mpr hm'
    have heq : 2/p = m := by unfold p; field_simp
    have huniq : UniqueAt N p := hU m hm hm'
    obtain ⟨_,_,f,hr,hf,_⟩ := critical_supremum_finite_attained hN hp
    have hc := bounded_global hN hp hf hr
    refine ⟨f,?_,?_,?_⟩
    · rw [← heq]
      exact (maxer_iff hN hp κ).mpr ⟨hf,hc⟩
    · intro g hg
      rw [← heq] at hg
      obtain ⟨hgm,hgc⟩ := (maxer_iff (f := g) hN hp κ).mp hg
      exact huniq hgm hf hgc hc
    · rw [← heq]
      have hpp : 2/(2/p) = p := by rw [heq]
      unfold select
      rw [hpp]
      intro bound
      constructor
      · exact fun _ ha hb => every_alpha hN hp ha hb
      · intro α u y ha hd A B c d ρ w
        exact whole_at huniq hN hp hf hc (a := α) (v := u) (z := y) ha hd
  · intro m f hm hf
    have hb (i) : 3/2 ≤ m i ∧ m i ≤ 2 := ⟨by linarith [(hf i).1], (hf i).2.1.le⟩
    obtain ⟨hJ,hs⟩ := hl N hN m f hm (fun i => ⟨(hb i).1, (hf i).2⟩)
    exact ⟨hJ, hs, moving_limit hN hm hb (fun i => (hf i).2.2.1.2.1)
      (fun i => (hf i).2.2.1.2.2.1) hs⟩

end Dot042
end
end

-- Near
section
open Filter MeasureTheory Real Topology
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf042Selection.Selection033
noncomputable section
namespace Dot042

theorem log_shift (N : ℕ) (x z : Space N) :
    log (1+‖x-z‖^2) - log (1+‖x‖^2) ≤ 2*‖z‖ := by
  have h : 1+‖x-z‖^2 ≤ (1+‖x‖^2)*(1+‖z‖)^2 := by
    have hx := sq_le_sq₀ (norm_nonneg (x-z)) (add_nonneg (norm_nonneg x) (norm_nonneg z))
    have ha : ‖x‖ ≤ 1 + ‖x‖^2 := by nlinarith [sq_nonneg (‖x‖-1)]
    nlinarith [hx.mpr (norm_sub_le x z), mul_le_mul_of_nonneg_right ha (norm_nonneg z),
      mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖z‖)]
  have hl := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_pow] at hl
  norm_num at hl
  linarith [log_le_sub_one_of_pos (show 0 < 1+‖z‖ by positivity)]

theorem bubble_log (N : ℕ) (x : Space N) :
    log (bubble N x) = ((N:ℝ)/2)*log (scale N) + ((-1/2:ℝ)*log (area N) +
      ((N:ℝ)/2)*(log 2 - log (1+‖scale N • x‖^2))) := by
  have ha : 0 < scale N := exp_pos _
  have ho := area_pos N
  unfold bubble base
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow ha, log_rpow ho, log_rpow (by positivity), log_div (by norm_num) (by positivity)]

theorem bubble_shift (N : ℕ) (x z : Space N) :
    (1-(N:ℝ)*scale N*‖z‖)*bubble N x ≤ bubble N (x-z) := by
  have ha : 0 < scale N := exp_pos _
  have hl := log_shift N (scale N • x) (scale N • z)
  rw [norm_smul (scale N) z, Real.norm_of_nonneg ha.le, ← smul_sub] at hl
  have ht : 1-(N:ℝ)*scale N*‖z‖ ≤ log (bubble N (x-z) / bubble N x) + 1 := by
    rw [log_div (bubble_pos N _).ne' (bubble_pos N _).ne', bubble_log, bubble_log]
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) N)]
  rw [← le_div_iff₀ (bubble_pos N x)]
  exact ht.trans ((add_one_le_exp _).trans_eq (exp_log (div_pos (bubble_pos N _) (bubble_pos N _))))

theorem mass_eq (N : ℕ) (hN : 1 ≤ N) : massL2 (bubble N) = 1 := by
  unfold massL2
  simp_rw [sq_abs]
  exact bubble_mass N hN

theorem bubble_sq_int (N : ℕ) (hN : 1 ≤ N) : Integrable (fun x => (bubble N x)^2) := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans (bubble_mass N hN))

theorem bubble_l2 (N : ℕ) (hN : 1 ≤ N) : MemLp (bubble N) 2 (lebesgue N) :=
  (memLp_two_iff_integrable_sq (bubble_meas N).aestronglyMeasurable).mpr (bubble_sq_int N hN)

theorem bubble_near (N : ℕ) (hN : 1 ≤ N) : FiniteNearForm (bubble N) := by
  apply fixedTrial_zero_near_integrable hN (bubble_meas N) (bubble_l2 N hN)
    (C := 2*(N:ℝ)*scale N)
  intro z
  let c := 1 - (N:ℝ)*scale N*‖z‖
  have hc : c ≤ correlation (bubble N) z := by
    have h : (∫ x, c*(bubble N x)^2) = c := by
      rw [integral_const_mul, bubble_mass N hN, mul_one]
    refine h.ge.trans (integral_mono ((bubble_sq_int N hN).const_mul c)
      (correlation_integrable (bubble_l2 N hN) z) ?_)
    intro x
    change c * (bubble N x)^2 ≤ bubble N x * bubble N (x-z)
    rw [sq, ← mul_assoc, mul_comm (c * _)]
    exact mul_le_mul_of_nonneg_left (bubble_shift N x z) (bubble_pos N _).le
  rw [translationError_eq (bubble_l2 N hN), mass_eq N hN]
  unfold c at hc
  linarith
end Dot042
end
end

-- Slope
section
open Filter MeasureTheory Real Topology Set
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf042Selection.Selection033
noncomputable section
namespace Dot042

theorem log_cap {a s : ℝ} (ha : 0 < a) (hs : s ∈ Icc (7/4:ℝ) (9/4)) :
    ‖a^s * log a‖ ≤ 4 * (a^((3:ℝ)/2) + a^((5:ℝ)/2)) := by
  rw [norm_mul, Real.norm_of_nonneg (rpow_pos_of_pos ha _).le, Real.norm_eq_abs]
  rcases le_total 1 a with h | h
  · rw [abs_of_nonneg (log_nonneg h)]
    have hm := mul_le_mul_of_nonneg_left (log_le_rpow_div ha.le (by norm_num : (0:ℝ) < 1/4))
      (rpow_pos_of_pos ha s).le
    rw [← mul_div_assoc, ← rpow_add ha] at hm
    linarith [rpow_le_rpow_of_exponent_le h (show s+1/4 ≤ 5/2 by linarith [hs.2]),
      rpow_pos_of_pos ha ((3:ℝ)/2)]
  · rw [abs_of_nonpos (log_nonpos ha.le h), ← log_inv]
    have hm := mul_le_mul_of_nonneg_left
      (log_le_rpow_div (inv_nonneg.mpr ha.le) (by norm_num : (0:ℝ) < 1/4))
      (rpow_pos_of_pos ha s).le
    rw [inv_rpow ha.le, ← rpow_neg ha.le, ← mul_div_assoc, ← rpow_add ha] at hm
    linarith [rpow_le_rpow_of_exponent_ge ha h (show 3/2 ≤ s + -(1/4) by linarith [hs.1]),
      rpow_pos_of_pos ha ((5:ℝ)/2)]

def moment (N : ℕ) (s : ℝ) := ∫ x, (bubble N x)^s

theorem moment_local (N : ℕ) (s : ℝ) : localLq s (bubble N) = moment N s := by
  unfold localLq absPow moment
  simp_rw [abs_of_pos (bubble_pos N _)]
  rfl

theorem moment_two (N : ℕ) (hN : 1 ≤ N) : moment N 2 = 1 := by
  unfold moment
  simp_rw [rpow_two]
  exact bubble_mass N hN

theorem moment_pos (N : ℕ) (hN : 1 ≤ N) {s : ℝ} (hs : 1 < s) : 0 < moment N s := by
  have hp (x) : 0 < (bubble N x)^s := rpow_pos_of_pos (bubble_pos N x) s
  apply (integral_pos_iff_support_of_nonneg (fun x => (hp x).le) (bubble_power N hN hs)).mpr
  rw [show Function.support (fun x => bubble N x ^ s) = Set.univ from Set.eq_univ_of_forall (fun x => (hp x).ne')]
  exact isOpen_univ.measure_pos _ Set.univ_nonempty

theorem moment_slope (N : ℕ) (hN : 1 ≤ N) : HasDerivAt (moment N) 0 2 := by
  let F := fun s x => (bubble N x)^(s:ℝ)
  let G := fun s x => F s x * log (bubble N x)
  have hi : Integrable (fun x => 4 * (F (3/2) x + F (5/2) x)) :=
    ((bubble_power N hN (by norm_num : (1:ℝ) < 3/2)).add
      (bubble_power N hN (by norm_num : (1:ℝ) < 5/2))).const_mul 4
  have he : (∫ x, G 2 x) = 0 := by
    unfold G F
    simp_rw [rpow_two]
    exact bubble_entropy N hN
  have hs : Icc (7/4:ℝ) (9/4) ∈ 𝓝 (2:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  rw [← he]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) hs ?_
    (bubble_power N hN (by norm_num : (1:ℝ) < 2)) ?_ ?_ hi ?_).2
  · exact Eventually.of_forall fun s => ((bubble_meas N).pow_const s).aestronglyMeasurable
  · exact (((bubble_meas N).pow_const (2:ℝ)).mul (bubble_meas N).log).aestronglyMeasurable
  · exact Eventually.of_forall fun x _ h => log_cap (bubble_pos N x) h
  · filter_upwards with x s _
    simpa only [G, F, mul_one, one_mul, id_eq, mul_comm] using
      HasDerivAt.const_rpow (bubble_pos N x) (hasDerivAt_id s)

theorem log_moment_slope (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun m => log (moment N m) / (m-2)) (𝓝[≠] (2:ℝ)) (𝓝 0) := by
  have h := (moment_slope N hN).log (by rw [moment_two N hN]; norm_num)
  rw [zero_div, hasDerivAt_iff_tendsto_slope] at h
  simpa only [funext (slope_def_field (fun y => log (moment N y)) 2),
    moment_two N hN, log_one, sub_zero] using h
end Dot042
end
end

-- Compare
section
open Filter MeasureTheory Real Topology Set
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf042Selection.Selection033
noncomputable section
namespace Dot042

theorem bubble_raw (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hm : 1 < 2/p) :
    Raw p (bubble N) := by
  have hpos := zero_lt_one.trans hm
  refine ⟨Eventually.of_forall fun x => (bubble_pos N x).le, ?_, bubble_l2 N hN,
    ?_, (mass_eq N hN).symm ▸ one_pos, bubble_near N hN⟩
  · apply (integrable_norm_rpow_iff (bubble_meas N).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top).mp
    simp_rw [ENNReal.toReal_ofReal hpos.le, Real.norm_of_nonneg (bubble_pos N _).le]
    exact bubble_power N hN hm
  · rw [moment_local]
    exact moment_pos N hN hm

def lower (N : ℕ) (m : ℝ) :=
  literalJ (offset N) (bubble N) + 2/(N:ℝ) * (log (moment N m) / (m-2))

theorem bubble_comparison {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 1 < m) (hu : m < 2)
    {f : Profile N} (hf : maxer (offset N) m f) :
    lower N m ≤ literalJ (offset N) f := by
  have hm0 := zero_lt_one.trans hm
  let p := 2/m
  have hp : 1 < p := (one_lt_div hm0).mpr hu
  have heq : 2/p = m := by unfold p; field_simp
  rw [← heq] at hf
  have hf' := ((maxer_iff hN hp (offset N)).mp hf).1
  have hb := bubble_raw N hN (p := p) (heq.symm ▸ hm)
  have hc := hb.compare hN hp hf'
  rw [mass_eq N hN, moment_local, heq, div_one, log_one, zero_sub] at hc
  have ht : -(p * log (moment N m)) / ((N:ℝ)*(p-1)) =
      2/(N:ℝ) * (log (moment N m) / (m-2)) := by
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    have hd := (sub_neg.mpr hu).ne
    have he : p-1 = -(m-2)/m := by unfold p; field_simp; ring
    rw [he]
    unfold p
    field_simp
  rw [ht] at hc
  unfold lower
  rw [literalJ_eq hN _ (bubble_near N hN) (mass_eq N hN),
    literalJ_eq hN _ hf'.2.1 hf'.1.moment_two]
  linarith

theorem lower_limit (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (lower N) (𝓝[≠] (2:ℝ)) (𝓝 (literalJ (offset N) (bubble N))) := by
  unfold lower
  simpa only [mul_zero, add_zero] using
    ((log_moment_slope N hN).const_mul (2/(N:ℝ))).const_add (literalJ (offset N) (bubble N))

theorem value_lower {N : ℕ} (hN : 1 ≤ N) {m : ℕ → ℝ} {f : ℕ → Profile N}
    (hm : Tendsto m atTop (𝓝 2))
    (hf : ∀ j, 3/2 ≤ m j ∧ m j < 2 ∧ maxer (offset N) (m j) (f j))
    {c : ℝ} (hc : c < literalJ (offset N) (bubble N)) :
    ∀ᶠ j in atTop, c < literalJ (offset N) (f j) := by
  have ht : Tendsto m atTop (𝓝[≠] 2) :=
    tendsto_nhdsWithin_iff.mpr ⟨hm, Eventually.of_forall fun j => (hf j).2.1.ne⟩
  filter_upwards [((lower_limit N hN).comp ht).eventually_const_lt hc] with j hj
  exact hj.trans_le (bubble_comparison hN (by linarith [(hf j).1]) (hf j).2.1 (hf j).2.2)
end Dot042
end
end

-- Kelvin
section
open MeasureTheory Real EuclideanGeometry TfcTf000 CriticalScale SmallSetInteraction
noncomputable section
namespace Dot042

def shell {N : ℕ} (R s : ℝ) (x : Space N) := (1+‖x‖^2/R^2)^(-s/2)

-- Geometry as in CriticalScale.sphere_test_flip (verified TF-022, part 1).
theorem shell_inversion {N : ℕ} {R : ℝ} (hR : 0 < R) (s : ℝ)
    (c y : Space N) (hy : y ≠ c) :
    kelvin s c (orthogonalRadius R c) (shell R s) y = shell R s y := by
  let S := orthogonalRadius R c
  let z := y - c
  let t := S / dist y c
  have hs : S^2 = R^2 + ‖c‖^2 := Real.sq_sqrt (by positivity)
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have ht : 0 < t := div_pos hS (dist_pos.mpr hy)
  have ht2 : t^2 * ‖z‖^2 = R^2 + ‖c‖^2 := by
    unfold t z
    rw [← dist_eq_norm, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (dist_pos.mpr hy).ne'), hs]
  have hid : ‖inversion c S y‖^2 + R^2 = t^2*(‖y‖^2+R^2) := by
    change ‖t^2 • z + c‖^2 + R^2 = _
    rw [norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
      mul_pow, show y = z+c from (sub_add_cancel y c).symm, norm_add_sq_real]
    linear_combination (t^2-1)*ht2
  have hd : 1+‖inversion c S y‖^2/R^2 = t^2*(1+‖y‖^2/R^2) := by
    field_simp
    linarith
  change t^s * (1+‖inversion c S y‖^2/R^2)^(-s/2) = _
  rw [hd, mul_rpow (sq_nonneg _) (by positivity), ← rpow_two, ← rpow_mul ht.le,
    ← mul_assoc, ← rpow_add ht, show s + 2 * (-s/2) = 0 by ring, rpow_zero, one_mul]
  rfl

def factor (N : ℕ) (R α : ℝ) :=
  R^α * (Gamma (((N:ℝ)-α)/2) / ((2:ℝ)^α*Gamma (((N:ℝ)+α)/2)))

theorem potential_shell {N : ℕ} (hn : 1 ≤ N) {R α : ℝ}
    (hR : 0 < R) (ha : 0 < α) (han : α < N) (x : Space N) :
    densityPotential N α (shell R (N+α)) x =
      factor N R α * shell R (N-α) x := by
  let V := densityPotential N α (shell R (N+α))
  have h0 : V 0 = factor N R α := bubble_origin hn ha han hR
  have hp : 0 < factor N R α := by
    have := Gamma_pos_of_pos (show 0 < ((N:ℝ)-α)/2 by linarith)
    have := Gamma_pos_of_pos (show 0 < ((N:ℝ)+α)/2 by positivity)
    unfold factor
    positivity
  let W := fun y => V y / factor N R α
  have hw : W 0 = 1 := by unfold W; rw [h0, div_self hp.ne']
  have hsym (c : Space N) (hc : c ≠ 0) :
      W 0 = kelvin ((N:ℝ)-α) c (orthogonalRadius R c) W 0 := by
    let S := orthogonalRadius R c
    have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
    have he : kelvin ((N:ℝ)-α) c S V 0 = V 0 := by
      rw [kelvin_potential hn han hS c _ (Ne.symm hc)]
      unfold V densityPotential lebesgue
      have : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
      apply integral_congr_ae
      filter_upwards [volume.ae_ne c] with y hy
      rw [shell_inversion hR _ c y hy]
    change V 0 / factor N R α = (S / dist 0 c)^((N:ℝ)-α) * (V (inversion c S 0) / factor N R α)
    rw [← mul_div_assoc, ← show kelvin ((N:ℝ)-α) c S V 0 = V 0 from he]
    rfl
  have ht : V x / factor N R α = shell R (N-α) x :=
    normalized_shape_of_inversions hw hR hsym x
  rw [mul_comm]
  exact (div_eq_iff hp.ne').mp ht
end Dot042
end
end

-- Test
section
open MeasureTheory Real TfcTf000 SmallSetInteraction
noncomputable section
namespace Dot042
def width (N : ℕ) := (scale N)⁻¹
def height (N : ℕ) := (scale N)^((N:ℝ)/2) * area N^(-(1:ℝ)/2) * (2:ℝ)^((N:ℝ)/2)
def test (N : ℕ) (s : ℝ) (x : Space N) :=
  height N * shell (width N) ((N:ℝ)+s) x

theorem width_pos (N : ℕ) : 0 < width N := inv_pos.mpr (exp_pos _)
theorem height_pos (N : ℕ) : 0 < height N := by
  have hs : 0 < scale N := exp_pos _
  have := area_pos N
  unfold height
  positivity

theorem test_pos (N : ℕ) (s : ℝ) (x : Space N) : 0 < test N s x :=
  mul_pos (height_pos N) (rpow_pos_of_pos (by positivity) _)

theorem test_zero (N : ℕ) : test N 0 = bubble N := by
  funext x
  have ha : 0 < scale N := exp_pos _
  unfold test shell width height bubble base
  rw [add_zero, norm_smul, Real.norm_of_nonneg ha.le, mul_pow, inv_pow, div_inv_eq_mul,
    mul_comm (‖x‖^2), div_rpow (by positivity) (by positivity), neg_div 2 (N:ℝ), rpow_neg (by positivity)]
  ring

theorem test_meas (N : ℕ) (s : ℝ) : Measurable (test N s) := by
  unfold test shell
  fun_prop

theorem test_le (N : ℕ) {s : ℝ} (hs : 0 ≤ s) (x : Space N) :
    test N s x ≤ bubble N x := by
  rw [← test_zero]
  apply mul_le_mul_of_nonneg_left _ (height_pos N).le
  exact rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) (by linarith)

theorem test_prod (N : ℕ) (s t : ℝ) (x : Space N) :
    test N s x * test N t x = test N (s+t) x * bubble N x := by
  rw [← test_zero]
  unfold test shell
  rw [mul_mul_mul_comm, mul_mul_mul_comm (height N) _ (height N),
    ← rpow_add (by positivity), ← rpow_add (by positivity)]
  ring_nf

theorem test_potential {N : ℕ} (hn : 1 ≤ N) {α : ℝ}
    (ha : 0 < α) (han : α < N) (x : Space N) :
    densityPotential N α (test N α) x = factor N (width N) α * test N (-α) x := by
  have e : densityPotential N α (test N α) x =
      height N * densityPotential N α (shell (width N) ((N:ℝ)+α)) x := by
    unfold densityPotential test
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring
  rw [e, potential_shell hn (width_pos N) ha han, test, ← sub_eq_add_neg]
  ring

theorem test_power {N : ℕ} (hn : 1 ≤ N) (s : ℝ) (x : Space N) :
    test N s x * bubble N x = height N^(-s/(N:ℝ)) * (bubble N x)^(2+s/(N:ℝ)) := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  rw [← test_zero]
  let a := 1 + ‖x‖^2/(width N)^2
  have hp : 0 < a := by unfold a; positivity
  unfold test shell
  rw [mul_mul_mul_comm, ← rpow_add hp, mul_rpow (height_pos N).le (by positivity),
    ← mul_assoc, ← rpow_add (height_pos N), ← rpow_mul hp.le,
    show -s/(N:ℝ) + (2+s/(N:ℝ)) = 2 by ring, rpow_two, sq,
    show -((N:ℝ)+s)/2 + -((N:ℝ)+0)/2 = -((N:ℝ)+0)/2 * (2+s/(N:ℝ)) by field_simp; ring]

end Dot042
end
end

-- Pair
section
open MeasureTheory Real TfcTf000 SmallSetInteraction AlphaZero CriticalProfile
noncomputable section
namespace Dot042

def rowPair (N : ℕ) (α s : ℝ) :=
  pairIntegrand (rieszKernel N α) (test N (s+α)) (test N α)
def cost (N : ℕ) (α s : ℝ) :=
  (factor N (width N) α * height N^(-s/(N:ℝ))) * moment N (2+s/(N:ℝ))

theorem factor_pos {N : ℕ} {α : ℝ} (ha : 0 < α) (han : α < N) :
    0 < factor N (width N) α := by
  have := width_pos N
  have := Gamma_pos_of_pos (show 0 < ((N:ℝ)-α)/2 by linarith)
  have := Gamma_pos_of_pos (show 0 < ((N:ℝ)+α)/2 by positivity)
  unfold factor
  positivity

theorem pair_eval {N : ℕ} (hn : 1 ≤ N) {α s : ℝ}
    (ha : 0 < α) (han : α < N) (hs : 1 < 2+s/(N:ℝ)) :
    Integrable (rowPair N α s) (volume.prod volume) ∧
    (∫ z, rowPair N α s z ∂volume.prod volume) = cost N α s := by
  let C := factor N (width N) α * height N^(-s/(N:ℝ))
  have hc := mul_pos (factor_pos ha han) (rpow_pos_of_pos (height_pos N) (-s/(N:ℝ)))
  have hrow (x : Space N) : (∫ y, rowPair N α s (x,y)) =
      C * bubble N x ^ (2+s/(N:ℝ)) := by
    have he : (∫ y, rowPair N α s (x,y)) =
        test N (s+α) x * densityPotential N α (test N α) x := by
      unfold densityPotential lebesgue rowPair pairIntegrand
      simp_rw [mul_assoc, integral_const_mul]
    rw [he, test_potential hn ha han, mul_left_comm, test_prod, add_neg_cancel_right, test_power hn]
    unfold C
    ring
  have hpos (x y : Space N) : 0 ≤ rowPair N α s (x,y) :=
    mul_nonneg (mul_nonneg (test_pos N _ _).le (rieszKernel_nonneg ha han _)) (test_pos N _ _).le
  have hi : Integrable (rowPair N α s) (volume.prod volume) := by
    have hm : Measurable (rowPair N α s) :=
      (((test_meas N _).comp measurable_fst).mul
        ((rieszKernel_measurable N α).comp (measurable_fst.sub measurable_snd))).mul
          ((test_meas N _).comp measurable_snd)
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with x
      by_contra h
      have he := integral_undef h
      rw [hrow] at he
      exact (mul_pos hc (rpow_pos_of_pos (bubble_pos N x) _)).ne' he
    · simp_rw [Real.norm_of_nonneg (hpos _ _), hrow]
      exact (bubble_power N hn hs).const_mul C
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  simp_rw [hrow, integral_const_mul]
  rfl

theorem scalar_upper {a b x y u v k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : u*a = x*x) (hv : v*b = y*y) (hk : 0 ≤ k) :
    2 * (x*k*y) ≤ u*k*b + v*k*a := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  have h := mul_nonneg hk (sq_nonneg (x*b-y*a))
  linear_combination h - k*b^2*hu - k*a^2*hv

theorem scalar_lower {a b x y k : ℝ} (hx : a ≤ x) (hy : b ≤ y) (hk : 0 ≤ k) :
    x*k*b + y*k*a - a*k*b ≤ x*k*y := by
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) hk) (sub_nonneg.mpr hy)]

end Dot042
end
end

-- Sandwich
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile
noncomputable section
namespace Dot042

theorem sandwich {N : ℕ} (hn : 1 ≤ N) {α : ℝ}
    (ha : 0 < α) (hs : α < (N:ℝ)/2)
    (hw : α < alphaZeroWindow N (3/2)) :
    2*cost N α (-α) - cost N α 0 ≤ rieszDensityEnergy N α (bubble N) ∧
      rieszDensityEnergy N α (bubble N) ≤ cost N α (-2*α) := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have han : α < N := by linarith
  have hsmall (s : ℝ) (he : -2*α ≤ s) : 1 < 2+s/(N:ℝ) := by
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ hn0]
    linarith
  obtain ⟨h₀,e₀⟩ := pair_eval hn ha han (hsmall 0 (by linarith))
  obtain ⟨h₁,e₁⟩ := pair_eval hn ha han (hsmall (-α) (by linarith))
  obtain ⟨h₂,e₂⟩ := pair_eval hn ha han (hsmall (-2*α) le_rfl)
  have hr := bubble_raw N hn (p:=3/2) (by norm_num)
  have hpar := zeroParameters_isAdmissible hn (by norm_num : (1:ℝ)<3/2) le_rfl ha hw.le
  let F := pairIntegrand (rieszKernel N α) (bubble N) (bubble N)
  let μ := (volume : Measure (Space N)).prod (volume : Measure (Space N))
  have hi : Integrable F μ := partial_density_riesz_pair_integrable hpar hr.nn hr.lm hr.l2
  change 2*cost N α (-α) - cost N α 0 ≤ (∫ z, F z ∂μ) ∧ (∫ z, F z ∂μ) ≤ cost N α (-2*α)
  have swap (x y : Space N) : rieszKernel N α (y-x) = rieszKernel N α (x-y) := by
    rw [← neg_sub x y, rieszKernel_neg]
  constructor
  · have hsum : Integrable (fun z => rowPair N α (-α) z + rowPair N α (-α) z.swap) μ :=
      h₁.add h₁.swap
    have he : (∫ z, rowPair N α (-α) z + rowPair N α (-α) z.swap - rowPair N α 0 z ∂μ) =
        2*cost N α (-α) - cost N α 0 := by
      unfold μ
      rw [integral_sub hsum h₀, integral_add h₁ (show Integrable
        (fun z => rowPair N α (-α) z.swap) μ from h₁.swap), integral_prod_swap, e₁, e₀]
      ring
    rw [← he]
    apply integral_mono (hsum.sub h₀) hi
    rintro ⟨x,y⟩
    simp only [F, Pi.sub_apply, rowPair, pairIntegrand, Prod.swap_prod_mk, neg_add_cancel,
      zero_add, test_zero, swap x y]
    exact scalar_lower (test_le N ha.le x) (test_le N ha.le y) (rieszKernel_nonneg ha han _)
  · have ht (x : Space N) : test N (-2*α+α) x * test N α x = bubble N x * bubble N x := by
      rw [test_prod, show -2*α+α+α = 0 by ring, test_zero]
    have hsum : Integrable (fun z => rowPair N α (-2*α) z + rowPair N α (-2*α) z.swap) μ :=
      h₂.add h₂.swap
    have he : (∫ z, rowPair N α (-2*α) z + rowPair N α (-2*α) z.swap ∂μ) =
        2*cost N α (-2*α) := by
      unfold μ
      rw [integral_add h₂ (show Integrable (fun z => rowPair N α (-2*α) z.swap) μ from h₂.swap),
        integral_prod_swap, e₂]
      ring
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
    rw [← he, ← integral_const_mul]
    apply integral_mono (hi.const_mul 2) hsum
    rintro ⟨x,y⟩
    simp only [F, rowPair, pairIntegrand, Prod.swap_prod_mk, swap x y]
    exact scalar_upper (test_pos N α x) (test_pos N α y) (ht x) (ht y)
      (rieszKernel_nonneg ha han _)
end Dot042
end
end

-- Gamma
section
open Real Filter Topology TfcTf000 AlphaZero
noncomputable section
namespace Dot042

theorem gamma_at {u : ℝ} (hu : 0 < u) : HasDerivAt Gamma (deriv Gamma u) u :=
  (differentiableAt_Gamma fun k => by linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt

theorem numerator {N : ℕ} (hn : 1 ≤ N) :
    HasDerivAt (fun x => Gamma (((N:ℝ)-x)/2)) (deriv Gamma ((N:ℝ)/2)*(-1/2)) 0 := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have h := ((hasDerivAt_id' (0:ℝ)).const_sub (N:ℝ)).div_const 2
  simpa only [Function.comp_def, sub_zero] using
    (gamma_at (show 0 < ((N:ℝ)-0)/2 by positivity)).comp (h := fun x : ℝ => ((N:ℝ)-x)/2) 0 h

theorem offset_eq {N : ℕ} (hn : 1 ≤ N) : firstCoefficient N = offset N := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hp := Gamma_pos_of_pos (show 0 < (N:ℝ)/2 by positivity)
  have h := (((hasDerivAt_id' (0:ℝ)).div_const 2).const_add 1)
  have hg := (gamma_at (show (0:ℝ)<1+0/2 by norm_num)).comp (h := fun x : ℝ => 1+x/2) 0 h
  have hd := ((HasDerivAt.const_rpow (by norm_num : (0:ℝ)<2) (hasDerivAt_id' (0:ℝ))).const_mul
    (Gamma ((N:ℝ)/2))).mul hg
  have hx := (numerator hn).div hd (by
    simp only [Pi.mul_apply, Function.comp_apply, zero_div, add_zero, Gamma_one, rpow_zero, mul_one]
    exact hp.ne')
  unfold firstCoefficient kernelMassFactor
  refine hx.deriv.trans ?_
  unfold offset psi
  simp only [Pi.mul_apply, Function.comp_apply, zero_div, add_zero, sub_zero,
    Gamma_one, rpow_zero, mul_one, div_one]
  field_simp
  ring

def slopeFactor (N : ℕ) := log (width N) - log 2 - psi ((N:ℝ)/2)

theorem factor_zero {N : ℕ} (hn : 1 ≤ N) : factor N (width N) 0 = 1 := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hp := Gamma_pos_of_pos (show 0 < (N:ℝ)/2 by positivity)
  simp [factor, hp.ne']

theorem factor_slope {N : ℕ} (hn : 1 ≤ N) :
    HasDerivAt (factor N (width N)) (slopeFactor N) 0 := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hp := Gamma_pos_of_pos (show 0 < (N:ℝ)/2 by positivity)
  have h := ((hasDerivAt_id' (0:ℝ)).const_add (N:ℝ)).div_const 2
  have hg := (gamma_at (show 0 < ((N:ℝ)+0)/2 by positivity)).comp (h := fun x : ℝ => ((N:ℝ)+x)/2) 0 h
  have hd := (HasDerivAt.const_rpow (by norm_num : (0:ℝ)<2) (hasDerivAt_id' (0:ℝ))).mul hg
  have hx := (HasDerivAt.const_rpow (width_pos N) (hasDerivAt_id' (0:ℝ))).mul
    ((numerator hn).div hd (by simpa only [Pi.mul_apply, Function.comp_apply, add_zero, rpow_zero, one_mul]
      using hp.ne'))
  convert hx using 1
  · rfl
  unfold slopeFactor psi
  simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply, add_zero, sub_zero, rpow_zero,
    mul_one, one_mul]
  field_simp
  ring

theorem slope_value {N : ℕ} (hn : 1 ≤ N) :
    slopeFactor N + 2/(N:ℝ) * log (height N) = threshold N := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hs : 0 < scale N := exp_pos _
  have ho := area_pos N
  unfold slopeFactor width height threshold
  rw [log_inv, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hs, log_rpow ho, log_rpow (by norm_num)]
  field_simp
  ring
end Dot042
end
end

-- Value
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033
noncomputable section
namespace Dot042

theorem cost_zero {N : ℕ} (hn : 1 ≤ N) : cost N 0 0 = 1 := by
  simp [cost, factor_zero hn, moment_two N hn]

theorem cost_slope {N : ℕ} (hn : 1 ≤ N) (c : ℝ) :
    HasDerivAt (fun α => cost N α (c*α))
      (slopeFactor N - c/(N:ℝ)*log (height N)) 0 := by
  have hj := ((hasDerivAt_id' (0:ℝ)).const_mul c)
  have hh := HasDerivAt.const_rpow (height_pos N) (hj.neg.div_const (N:ℝ))
  have hm : HasDerivAt (moment N) 0 (2+c*0/(N:ℝ)) := by
    simp only [mul_zero, zero_div, add_zero]
    exact moment_slope N hn
  have ht := hm.comp (h:= fun x : ℝ => 2+c*x/(N:ℝ)) 0
    ((hj.div_const (N:ℝ)).const_add 2)
  have h := ((factor_slope hn).mul hh).mul ht
  convert h using 1
  · rfl
  simp only [Pi.mul_apply, Pi.neg_apply, Function.comp_apply, mul_zero, zero_mul, mul_one,
    neg_zero, zero_div, add_zero, factor_zero hn, rpow_zero, one_mul, moment_two N hn]
  ring

theorem upper_d {N : ℕ} (hn : 1 ≤ N) :
    HasDerivAt (fun α => cost N α (-2*α)) (threshold N) 0 := by
  rw [← slope_value hn]
  simpa only [neg_div, neg_mul, sub_neg_eq_add] using cost_slope hn (-2)

theorem lower_d {N : ℕ} (hn : 1 ≤ N) :
    HasDerivAt (fun α => 2*cost N α (-α) - cost N α 0) (threshold N) 0 := by
  have h := ((cost_slope hn (-1)).const_mul 2).sub (cost_slope hn 0)
  simp only [neg_one_mul, zero_mul, Pi.sub_def, zero_div, sub_zero] at h
  rw [← slope_value hn]
  convert h using 1
  ring

theorem bubble_value {N : ℕ} (hn : 1 ≤ N) :
    literalJ (offset N) (bubble N) = threshold N := by
  have hr := bubble_raw N hn (p := 3/2) (by norm_num)
  rw [literalJ_eq hn _ hr.near (mass_eq N hn), offset_eq hn, sub_self, add_zero]
  have h := hr.pair_limit hn (by norm_num)
  rw [mass_eq N hn] at h
  have hlow := (lower_d hn).tendsto_slope_zero.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsGT_le_nhdsNE _)
  have hhigh := (upper_d hn).tendsto_slope_zero.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsGT_le_nhdsNE _)
  simp only [zero_add, neg_zero, mul_zero, cost_zero hn, smul_eq_mul,
    mul_one, show (2:ℝ)-1 = 1 by norm_num] at hlow hhigh
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hw : ∀ᶠ α in 𝓝[>] (0:ℝ), α < alphaZeroWindow N (3/2) :=
    (gt_mem_nhds (alphaZeroWindow_pos hn (by norm_num : (1:ℝ) < 3/2))).filter_mono
      nhdsWithin_le_nhds
  have hs : ∀ᶠ α in 𝓝[>] (0:ℝ), α < (N:ℝ)/2 :=
    (gt_mem_nhds (by positivity : (0:ℝ)<N/2)).filter_mono nhdsWithin_le_nhds
  refine tendsto_nhds_unique h (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin, hw, hs] with α ha ha' hs'
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (sandwich hn ha hs' ha').1 1)
      (inv_nonneg.mpr (le_of_lt ha))
  · filter_upwards [self_mem_nhdsWithin, hw, hs] with α ha ha' hs'
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (sandwich hn ha hs' ha').2 1)
      (inv_nonneg.mpr (le_of_lt ha))

end Dot042
end
end

-- Ground
section
open TfcTf000 SmallSetInteraction PotentialRegularity MeasureTheory Filter Set HardCap CriticalScale
open scoped Topology
noncomputable section
namespace Dot042

def refMass (N : ℕ) (α : ℝ) :=
  ∫ x : Space N, (1+‖x‖^2/(bubbleScale N α)^2)^(-(N:ℝ))

def Certificate (N : ℕ) (α p : ℝ) : Prop :=
  ∃ (q : ℕ → ℝ) (u : ℕ → Profile N) (e : ℝ),
    Tendsto q atTop (𝓝 (2*N*p/((N:ℝ)+α))) ∧
    (∀ n, 2*N*p/((N:ℝ)+α) < q n) ∧
    (∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n)) ∧
    Tendsto (fun n => energy ⟨N,α,p,q n⟩ (u n)) atTop (𝓝 e) ∧
    (2*p*N/α)*e = refMass N α

-- Adapted from TF-022-01, CriticalScale.fixed_shape_compact, retaining its energy identity.
set_option maxHeartbeats 800000 in
theorem obtain_certificate {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 2<p) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 (2*N*p/((N:ℝ)+α)))) (hqr : ∀ j, 2*N*p/((N:ℝ)+α)<q j)
    (hg : ∀ j, frozenGround N α p (q j) (u j)) (z : ℕ → Space N) (v : ℕ → Profile N) (R : ℕ → ℝ)
    (hwit : ∀ j, CenteredWitness ⟨N,α,p,q j⟩ (u j) (z j) (v j) (R j)) :
    Certificate N α p := by
  let M := fun j => essSup (u j) (lebesgue N)
  let l := fun j => (M j)^((q j-2*p)/α)
  obtain ⟨hv,hMt,_,_,_,W,φ,hφ,h0,_,hw,hposW,_,hEq,hceil⟩ := fixed_energy_ceiling hn ha han hp hq hqr hg z v R hwit
  let a := fun j => (⟨N,α,p,q j⟩ : Parameters)
  let r := 2*N*p/((N:ℝ)+α)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hs := add_pos hn0 ha
  have hpr : p<r := by dsimp [r]; rw [lt_div_iff₀ hs]; nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr haN)]
  have hgs j : IsGroundState (a j) (u j) := from_frozen_one hn ha han (by linarith [(div_lt_one hn0).mpr haN]) (hqr j) (hg j)
  have hvgs j : IsGroundState (a j) (v j) := by
    apply (isGroundState_congr_ae (params:=a j) (u:=v j) (v:=TfcTf000.translate (-(z j)) (u j)) ?_).2 ((isGroundState_translate_iff (a j) (-(z j)) (u j)).2 (hgs j))
    change v j =ᵐ[lebesgue N] fun x => u j (x - -(z j))
    simpa only [sub_neg_eq_add] using (hv j).1

  obtain ⟨e,ψ,hψ,he⟩ := subsequence_cost (by linarith : 1<p) (fun n => ((hp.trans hpr).trans (hqr (φ n))).le) (fun n => hgs (φ n))
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  have hcost := hceil σ e hσ he
  have reindex {F : ℕ → Profile N} {f : Profile N} (h : TendstoLocallyUniformly F f atTop) :
      TendstoLocallyUniformly (fun n => F (ψ n)) f atTop := by
    intro U hU x
    obtain ⟨S,hS,h₁⟩ := h U hU x
    exact ⟨S,hS,hψ.tendsto_atTop.eventually h₁⟩
  let w := fun n x => v (σ n) (l (σ n) • x)/M (σ n)
  let b := fun x => (W x)^((r-p)⁻¹)
  have hM j : 0<M j := (peak_ae_bound (hgs j)).2
  have hl j : 0<l j := Real.rpow_pos_of_pos (hM j) _
  have hm j {x y : Space N} (h : ‖x‖≤‖y‖) : v j y≤v j x := by
    obtain ⟨f,hf,he⟩ := (hv j).2.1
    rw [he y,he x]; exact hf (norm_nonneg _) (norm_nonneg _) h
  have hcap j x : v j x≤M j := (hm j (x:=0) (by simp)).trans (hv j).2.2.1.le
  have hnn j x : 0≤v j x := by
    obtain ⟨_,_,_,_,hi,ho⟩ := hv j
    by_cases h : ‖x‖<R j
    · exact (hi x h).le
    · rw [ho x (le_of_not_gt h)]
  have H n : Integrable (absPow p (w n)) (lebesgue N) :=
    (density_inputs (hvgs (σ n)) (hv (σ n)).2.2.2.1 (hv (σ n)).2.2.2.2.2 (hl (σ n)) (ae_of_all _ (hcap _)) (hM (σ n))).1
  have hwl x : Tendsto (fun n => w n x) atTop (𝓝 (b x)) :=
    (reindex hw).tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have hB : ∀ᶠ n in atTop, localLq r (w n) ≤ momentBound N α p := by
    filter_upwards [(hMt.comp hσ.tendsto_atTop).eventually_ge_atTop 1] with n h
    exact critical_moment_bound hn ha rfl (hp.trans hpr) (hqr (σ n)) hp (hvgs (σ n)) h
  have hbw n y : 0≤w n y ∧ w n y≤1 :=
    ⟨div_nonneg (hnn _ _) (hM _).le,(div_le_one (hM _)).2 (hcap _ _)⟩

  have hbc : Continuous b := W.continuous.rpow_const fun _ => Or.inr (inv_nonneg.mpr (sub_pos.mpr hpr).le)
  have hbi := (limit_moment (by linarith : 0<p) hpr.le hbc hbw H hB hwl).1
  have hbpos x : 0<b x := Real.rpow_pos_of_pos (hposW x) _
  have Jpos : 0<localLq r b := by
    let _ : (ae (lebesgue N)).NeBot := by unfold lebesgue; infer_instance
    have hpp x : 0<absPow r b x := Real.rpow_pos_of_pos (abs_pos.mpr (hbpos x).ne') _
    refine lt_of_le_of_ne (localLq_nonneg _ _) ?_
    intro hh
    obtain ⟨x,hx⟩ := ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => (hpp x).le) hbi).mp hh.symm).exists
    exact (hpp x).ne' hx
  have hm' n : AEStronglyMeasurable (w n) (lebesgue N) :=
    ((hvgs (σ n)).isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) (hl (σ n)).ne')).aemeasurable.div_const _ |>.aestronglyMeasurable
  have hi n : Integrable (absPow r (w n)) (lebesgue N) := by
    apply (H n).mono' ((hm' n).aemeasurable.abs.pow_const r).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖|w n x|^r‖≤|w n x|^p
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_of_nonneg (hbw n x).1]
    exact Real.rpow_le_rpow_of_exponent_ge' (hbw n x).1 (hbw n x).2 (by linarith) hpr.le
  have henergy j : energy (a j) (u j)=energy (a j) (v j) := by
    have htr : v j =ᵐ[lebesgue N] TfcTf000.translate (-(z j)) (u j) := by
      change v j =ᵐ[lebesgue N] fun x => u j (x - -(z j))
      simpa only [sub_neg_eq_add] using (hv j).1
    exact ((energy_congr_ae (params:=a j) htr).trans (energy_translate _ _ _)).symm
  have hve : Tendsto (fun n => energy (a (σ n)) (v (σ n))) atTop (𝓝 e) :=
    he.congr' (Eventually.of_forall fun n => henergy (σ n))
  obtain ⟨hequal,_,_⟩ := scaled_energy_no_loss hn0 ha (by linarith : 1<p) (r:=r) rfl (hp.trans hpr)
    (fun n => hqr (σ n)) (fun n => hM (σ n)) (hMt.comp hσ.tendsto_atTop) (fun n => hvgs (σ n)) Jpos hbi hve hcost hi hwl
  let t := 2*(N:ℝ)/((N:ℝ)+α)
  have hpt : p*t=r := by dsimp [t,r]; ring
  let f := fun x => (b x)^p
  let θ := ((N:ℝ)-α)/((N:ℝ)+α)
  have he' : r-p=p*((N:ℝ)-α)/((N:ℝ)+α) := by dsimp [r]; field_simp; ring
  have hex : (r-p)⁻¹*p=((N:ℝ)+α)/((N:ℝ)-α) := by
    rw [he']; field_simp [sub_ne_zero.mpr haN.ne',show p≠0 by linarith]
  have hfW : f=fun x => (W x)^(((N:ℝ)+α)/((N:ℝ)-α)) := by
    funext x; dsimp [f,b]; rw [←Real.rpow_mul (hposW x).le,hex]
  have hfθ (x) : (f x)^θ=W x := by
    rw [hfW]; dsimp only [θ]
    rw [←Real.rpow_mul (hposW x).le,show (((N:ℝ)+α)/((N:ℝ)-α))*(((N:ℝ)-α)/((N:ℝ)+α))=1 by field_simp,Real.rpow_one]
  have hfEq (x) : densityPotential N α f x=(f x)^θ := by
    rw [hfθ,hfW]; exact (hEq x).symm
  have hbc1 (x) : b x≤1 := le_of_tendsto (hwl x) (Eventually.of_forall fun n => (hbw n x).2)
  have hfn (x) : 0<f x ∧ f x≤1 := ⟨Real.rpow_pos_of_pos (hbpos x) _,Real.rpow_le_one (hbpos x).le (hbc1 x) (by linarith)⟩
  have hbev (x) : b (-x)=b x := by
    apply tendsto_nhds_unique (hwl (-x))
    apply (hwl x).congr'
    apply Eventually.of_forall
    intro n
    obtain ⟨g,_,hgf⟩ := (hv (σ n)).2.1
    dsimp [w]
    rw [hgf,hgf,smul_neg,norm_neg]
  have hmass : (fun x => (f x)^t)=absPow r b := by
    funext x; change ((b x)^p)^t=|b x|^r
    rw [abs_of_nonneg (hbpos x).le,←Real.rpow_mul (hbpos x).le,hpt]
  have hfc : Continuous f := hbc.rpow_const fun x => Or.inl (hbpos x).ne'
  have hf0 : f 0=1 := by simp [f,b,h0]
  obtain ⟨A,hA,hshape⟩ := critical_density_shape hn ha haN (by linarith : 0<p) (hp.trans hpr)
    (r:=r) rfl (hq.comp hσ.tendsto_atTop) (fun n => hqr (σ n)) (fun n => hvgs (σ n)) hve
    f hfc hfn hf0 (fun x => congrArg (fun v : ℝ => v^p) (hbev x)) (hmass ▸ hbi)
    (show 0<∫ x, (f x)^t from hmass ▸ Jpos) (show (2*p*N/α)*e=∫ x, (f x)^t from hmass ▸ hequal) hfEq
  have hshapeW (x) : W x = (1+‖x‖^2/A^2)^(-((N:ℝ)-α)/2) := by
    rw [←hfθ,hshape,←Real.rpow_mul (by positivity : 0≤1+‖x‖^2/A^2)]
    congr 1
    dsimp [θ]; field_simp
  have hscale := bubble_scale_unique hn ha haN hA W h0 (hEq 0) hshapeW
  refine ⟨q ∘ σ,v ∘ σ,e,hq.comp hσ.tendsto_atTop,fun n => hqr _,fun n => hvgs _,hve,?_⟩
  rw [hequal,localLq,←hmass,refMass,←hscale]
  apply integral_congr_ae
  filter_upwards with x
  rw [hshape,←Real.rpow_mul (by positivity : 0≤1+‖x‖^2/A^2)]
  congr 1
  dsimp [t]
  field_simp
end Dot042
end
end

-- Cert
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale
noncomputable section
namespace Dot042

theorem certificate {N : ℕ} (hn : 1 ≤ N) {α : ℝ} (ha : 0 < α)
    (han : α < min 2 (N:ℝ)) : Certificate N α 3 := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hlt := han.trans_le (min_le_right _ _)
  obtain ⟨q,_,hqr,hq⟩ := exists_seq_strictAnti_tendsto (2*N*3/((N:ℝ)+α))
  have hex (j) : ∃ u, IsGroundState ⟨N,α,3,q j⟩ u := by
    apply Tf030Proof.Direct057.ground_exists
    refine ⟨hn, ha, hlt, ?_, hqr j⟩
    change ((N:ℝ)+α)/N < 3
    rw [div_lt_iff₀ hn0]
    linarith
  choose u hu using hex
  choose z v R hw using fun j => exists_centeredWitness (hu j) (by norm_num)
  exact obtain_certificate hn ha han (by norm_num) hq hqr (u:=u)
    (fun j => target_of_ground (hu j)) z v R hw
end Dot042
end
end

-- Trial
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale
noncomputable section
namespace Dot042

theorem restore_bound {n α p r B D J e : ℝ} (hn : 0<n) (ha : 0<α) (hp : 0<p)
    (hb : 0<B) (hd : 0<D) (hj : 0<J) (hr : r=2*n*p/(n+α)) (he : (2*p*n/α)*e=J)
    (h : e ≤ Restoration.restoredEnergy n α p (B/r) D) :
    D ≤ J^(-α/n) * B^(1+α/n) := by
  have heq : Restoration.restoringRatio n α p (B/r) D = B/D := by
    unfold Restoration.restoringRatio
    rw [hr]
    field_simp
  have h₀ : J ≤ B * (B/D)^(n/α) := by
    rw [Restoration.restoredEnergy, heq] at h
    rw [← he]
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*p*n/α)).trans_eq ?_
    rw [hr]
    field_simp
  have h₁ := rpow_le_rpow hj.le h₀ (div_pos ha hn).le
  rw [mul_rpow hb.le (by positivity), ← rpow_mul (by positivity),
    show n/α*(α/n)=1 by field_simp, rpow_one] at h₁
  rw [neg_div, rpow_neg hj.le, rpow_add hb, rpow_one, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  rw [← mul_div_assoc, le_div_iff₀ hd] at h₁
  linarith

def index (N : ℕ) (α : ℝ) := 2*(N:ℝ)/((N:ℝ)+α)
def sharp (N : ℕ) (α : ℝ) := refMass N α ^ (-α/(N:ℝ))

theorem trial_bound {N : ℕ} (hn : 1 ≤ N) {α : ℝ} (ha : 0 < α)
    (han : α < min 2 (N:ℝ)) (hj : 0 < refMass N α)
    {v : Profile N} (h2 : MemLp v 2 (lebesgue N)) (hv : ∀ᵐ x ∂lebesgue N, |v x|≤1)
    (hb : 0 < localLq (3*index N α) v) :
    interaction ⟨N,α,3,0⟩ v ≤ sharp N α * (localLq (3*index N α) v)^(1+α/(N:ℝ)) := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  by_cases hd : 0 < interaction ⟨N,α,3,0⟩ v
  · obtain ⟨q,u,e,hq,hqr,hg,he,hc⟩ := certificate hn ha han
    have hr : 3*index N α = 2*N*3/((N:ℝ)+α) := by unfold index; ring
    have hr2 : 2 < 3*index N α := by
      rw [hr, lt_div_iff₀ (by positivity)]
      linarith [han.trans_le (min_le_right _ _)]
    have hnz : NonzeroAE v := by
      intro h
      have hh : absPow (3*index N α) v =ᵐ[lebesgue N] 0 := by
        filter_upwards [h] with x hx
        change |v x|^(3*index N α) = 0
        rw [hx, Pi.zero_apply, abs_zero, zero_rpow (by linarith)]
      unfold localLq at hb
      rw [integral_eq_zero_of_ae hh] at hb
      exact lt_irrefl _ hb
    rw [← hr] at hq hqr
    exact restore_bound hn0 ha (by norm_num) hb hd hj hr hc
      (trial_comparison hn ha (by norm_num) hr2 hr hq hqr hg he v h2 hv hnz hb hd)
  · exact (not_lt.mp hd).trans (by unfold sharp; positivity)
end Dot042
end
end

-- Sharp
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale
noncomputable section
namespace Dot042

theorem scale_id {N : ℕ} {α : ℝ} (ha : 0 < α) (han : α < N) :
    0 < bubbleScale N α ∧ bubbleScale N α ^ (-α) =
      Gamma (((N:ℝ)-α)/2) / ((2:ℝ)^α * Gamma (((N:ℝ)+α)/2)) := by
  have hc := div_pos (Gamma_pos_of_pos (show 0<((N:ℝ)-α)/2 by linarith))
    (mul_pos (rpow_pos_of_pos (by norm_num : (0:ℝ)<2) α)
    (Gamma_pos_of_pos (show 0<((N:ℝ)+α)/2 by positivity)))
  unfold bubbleScale
  refine ⟨rpow_pos_of_pos hc _,?_⟩
  rw [← rpow_mul hc.le, show -1/α * -α = 1 by field_simp, rpow_one]

theorem ref_mass {N : ℕ} (hn : 1 ≤ N) {α : ℝ} (ha : 0 < α) (han : α < N) :
    refMass N α = ((bubbleScale N α / width N)^N) * (height N ^ 2)⁻¹ := by
  have hw := width_pos N
  have hh := height_pos N
  have hA := (scale_id ha han).1
  let R := width N / bubbleScale N α
  have hr : 0 < R := div_pos hw hA
  have he (x : Space N) : (1+‖x‖^2/(bubbleScale N α)^2)^(-(N:ℝ)) =
      (height N ^ 2)⁻¹ * (bubble N (R • x))^2 := by
    rw [← test_zero]
    unfold test shell
    rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul,
      half_square (by positivity), add_zero, norm_smul, Real.norm_of_nonneg hr.le,
      show (R*‖x‖)^2/width N^2 = ‖x‖^2/bubbleScale N α^2 by unfold R; field_simp]
  unfold refMass
  simp_rw [he, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x => (bubble N x)^2) R
    (hR := hr.le), finrank_euclideanSpace_fin, bubble_mass N hn, smul_eq_mul,
    mul_one, ← inv_pow R N, show R⁻¹ = bubbleScale N α / width N by unfold R; rw [inv_div], mul_comm]

theorem sharp_eq {N : ℕ} (hn : 1 ≤ N) {α : ℝ} (ha : 0 < α) (han : α < N) :
    sharp N α = factor N (width N) α * height N^(2*α/(N:ℝ)) := by
  have hw := width_pos N
  have hh := height_pos N
  have hA := (scale_id ha han).1
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  unfold sharp
  rw [ref_mass hn ha han, mul_rpow (by positivity) (by positivity),
    ← rpow_natCast_mul (by positivity), show (N:ℝ)*(-α/N) = -α by field_simp,
    div_rpow hA.le hw.le, (scale_id ha han).2, rpow_neg hw.le, div_inv_eq_mul,
    inv_rpow (by positivity), ← rpow_neg (by positivity), ← rpow_two (height N), ← rpow_mul hh.le,
    show (2:ℝ)* -(-α/N) = 2*α/N by ring]
  unfold factor
  ring
end Dot042
end
end

-- Cap
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open CriticalScale
noncomputable section
namespace Dot042

variable {N : ℕ} {α : ℝ}
abbrev pairs (N : ℕ) := (volume : Measure (Space N)).prod (volume : Measure (Space N))

theorem int_pair {v : Profile N}
    (hi : Integrable (pairIntegrand (rieszKernel N α) (absPow 3 v) (absPow 3 v)) (pairs N)) :
    interaction ⟨N,α,3,0⟩ v = rieszDensityEnergy N α (absPow 3 v) := by
  unfold rieszDensityEnergy pairEnergy lebesgue
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ y, rieszKernel N α (x-y)*absPow 3 v y) * absPow 3 v x = _
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  unfold pairIntegrand
  ring

theorem bounded_trial (hn : 1 ≤ N) (ha : 0 < α) (han : α < min 2 (N:ℝ))
    {g : Profile N} (hm : Measurable g) (hg : ∀ x, 0 ≤ g x)
    {B : ℝ} (hb : 0 < B) (hcap : ∀ x, g x ≤ B)
    {n : ℕ} (hs : ∀ x, x ∉ Metric.ball (0 : Space N) (n:ℝ) → g x = 0)
    (hi : Integrable (pairIntegrand (rieszKernel N α) g g) (pairs N))
    (hv : 0 < ∫ x, g x ^ index N α) :
    rieszDensityEnergy N α g ≤ sharp N α * (∫ x, g x ^ index N α)^(1+α/(N:ℝ)) := by
  let v := fun x => (B⁻¹ * g x)^((3:ℝ)⁻¹)
  have hm' : Measurable v := (measurable_const.mul hm).pow_const _
  have hp x : 0 ≤ B⁻¹ * g x := mul_nonneg (inv_nonneg.mpr hb.le) (hg _)
  have hv' x : 0 ≤ v x := rpow_nonneg (hp x) _
  have hcap' x : |v x| ≤ 1 := by
    rw [abs_of_nonneg (hv' _)]
    exact rpow_le_one (hp x) ((inv_mul_le_iff₀ hb).mpr (by simpa using hcap x)) (by norm_num)
  have heq : ballCut n v = v := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : Space N) (n:ℝ)
    · exact indicator_of_mem hx _
    · unfold ballCut
      rw [indicator_of_notMem hx]
      simp [v,hs x hx]
  have hl := cutoff_mem_two hm'.aestronglyMeasurable hcap' n
  rw [heq] at hl
  have hpow x : absPow 3 v x = B⁻¹ * g x := by
    unfold absPow
    rw [abs_of_nonneg (hv' _)]
    exact rpow_inv_rpow (hp x) (by norm_num)
  have he : pairIntegrand (rieszKernel N α) (absPow 3 v) (absPow 3 v) =
      fun z => (B⁻¹)^2 * pairIntegrand (rieszKernel N α) g g z := by
    funext z
    simp only [pairIntegrand,hpow]
    ring
  have hvint : Integrable (pairIntegrand (rieszKernel N α) (absPow 3 v) (absPow 3 v)) (pairs N) :=
    he.symm ▸ hi.const_mul _
  have hmq : localLq (3*index N α) v = (B⁻¹)^(index N α) * (∫ x, g x ^ index N α) := by
    unfold localLq lebesgue
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    change |v x|^(3*index N α) = _
    rw [rpow_mul (abs_nonneg _), show |v x|^(3:ℝ) = _ from hpow x, mul_rpow (by positivity) (hg x)]
  have hj : 0 < refMass N α := by
    have hw := width_pos N
    have hh := height_pos N
    have hA := (scale_id ha (han.trans_le (min_le_right _ _))).1
    rw [ref_mass hn ha (han.trans_le (min_le_right _ _))]
    positivity
  have hb' : 0 < localLq (3*index N α) v := by rw [hmq]; positivity
  have h := trial_bound hn ha han hj hl (Eventually.of_forall hcap') hb'
  rw [int_pair hvint, hmq, mul_rpow (by positivity) hv.le, ← rpow_mul (by positivity),
    show index N α * (1+α/(N:ℝ)) = 2 by
      have hn0 : (0:ℝ)<N := by exact_mod_cast hn
      unfold index
      field_simp, rpow_two, mul_left_comm (sharp N α)] at h
  unfold rieszDensityEnergy pairEnergy at h
  rw [he, integral_const_mul] at h
  exact le_of_mul_le_mul_left h (by positivity)
end Dot042
end
end

-- HLS
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
noncomputable section
namespace Dot042
variable {N : ℕ} {α : ℝ}

theorem sharp_meas (hn : 1 ≤ N) (ha : 0 < α) (han : α < min 2 (N:ℝ))
    {f : Profile N} (hf : Measurable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : Integrable (pairIntegrand (rieszKernel N α) f f) (pairs N))
    (hm : Integrable (fun x => f x ^ index N α))
    (hp : 0 < ∫ x, f x ^ index N α) :
    rieszDensityEnergy N α f ≤ sharp N α * (∫ x, f x ^ index N α)^(1+α/(N:ℝ)) := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have ht : 0 < index N α := by unfold index; positivity
  let S := fun n : ℕ => Metric.ball (0 : Space N) (n:ℝ) ∩ {x | f x ≤ (n:ℝ)}
  have hmS (n) : MeasurableSet (S n) := measurableSet_ball.inter (measurableSet_le hf measurable_const)
  let g := fun n => (S n).indicator f
  have hg (n) : Measurable (g n) := hf.indicator (hmS n)
  have hx (x : Space N) : ∀ᶠ n in atTop, x ∈ S n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x‖),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))] with n hn' hf'
    exact ⟨by simpa using hn', hf'⟩
  let F := pairIntegrand (rieszKernel N α) f f
  let G := fun n => pairIntegrand (rieszKernel N α) (g n) (g n)
  have he (n) : G n = (S n ×ˢ S n).indicator F := by
    funext z
    by_cases ha' : z.1 ∈ S n <;> by_cases hb' : z.2 ∈ S n <;>
      simp [G, F, pairIntegrand, g, ha', hb', indicator, mem_prod]
  have hG (n) : Integrable (G n) (pairs N) := by
    rw [he]
    exact hi.indicator ((hmS _).prod (hmS _))
  have hD : Tendsto (fun n => rieszDensityEnergy N α (g n)) atTop
      (𝓝 (rieszDensityEnergy N α f)) := by
    refine tendsto_integral_of_dominated_convergence (μ:=pairs N) (F:=G) (f:=F)
      (fun z => ‖F z‖) (fun n => (hG n).aestronglyMeasurable) hi.norm ?_ ?_
    · intro n
      filter_upwards with z
      rw [he]
      exact norm_indicator_le_norm_self _ _
    · filter_upwards with z
      apply tendsto_const_nhds.congr'
      filter_upwards [hx z.1, hx z.2] with n h₁ h₂
      exact (congrFun (he n) z |>.trans (indicator_of_mem (show z ∈ S n ×ˢ S n from ⟨h₁,h₂⟩) F)).symm
  have hB : Tendsto (fun n => ∫ x, (g n x)^index N α) atTop
      (𝓝 (∫ x, f x ^ index N α)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => f x ^ index N α)
      (fun n => ((hg n).pow_const _).aestronglyMeasurable) hm ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_of_nonneg (rpow_nonneg (indicator_nonneg (fun y _ => hnn y) x) _)]
      exact rpow_le_rpow (indicator_nonneg (fun y _ => hnn y) x)
        (indicator_le_self' (fun y _ => hnn y) x) ht.le
    · filter_upwards with x
      exact tendsto_const_nhds.congr' ((hx x).mono fun n h =>
        congrArg (fun z : ℝ => z ^ index N α) (indicator_of_mem h f).symm)
  refine le_of_tendsto_of_tendsto hD ((hB.rpow_const (Or.inl hp.ne')).const_mul _) ?_
  filter_upwards [hB.eventually_const_lt hp, eventually_gt_atTop 0] with n hpos hn'
  refine bounded_trial hn ha han (hg n) (indicator_nonneg (fun x _ => hnn x))
    (show (0:ℝ)<n by exact_mod_cast hn') ?_ (n:=n) ?_ (hG n) hpos
  · intro x
    by_cases h : x ∈ S n
    · exact (indicator_of_mem h f).le.trans h.2
    · rw [show g n x = 0 from indicator_of_notMem h f]
      positivity
  · exact fun x h => indicator_of_notMem (fun hx : x ∈ S n => h hx.1) _

theorem sharp_bound (hn : 1 ≤ N) (ha : 0 < α) (han : α < min 2 (N:ℝ))
    {f : Profile N} (hf : AEMeasurable f volume) (hnn : ∀ᵐ x, 0 ≤ f x)
    (hi : Integrable (pairIntegrand (rieszKernel N α) f f) (pairs N))
    (hm : Integrable (fun x => |f x| ^ index N α))
    (hp : 0 < ∫ x, |f x| ^ index N α) :
    rieszDensityEnergy N α f ≤ sharp N α * (∫ x, |f x| ^ index N α)^(1+α/(N:ℝ)) := by
  let g := fun x => |hf.mk f x|
  have he : f =ᵐ[volume] g := by
    filter_upwards [hnn,hf.ae_eq_mk] with x hx he
    unfold g
    rw [← he,abs_of_nonneg hx]
  have hD : pairIntegrand (rieszKernel N α) f f =ᵐ[pairs N]
      pairIntegrand (rieszKernel N α) g g := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae he] with z h₁ h₂
    unfold pairIntegrand
    rw [h₁,h₂]
  have hB : (fun x => |f x| ^ index N α) =ᵐ[volume] fun x => g x ^ index N α := by
    filter_upwards [hf.ae_eq_mk] with x hx
    rw [hx]
  rw [integral_congr_ae hB] at hp ⊢
  exact (integral_congr_ae hD).le.trans (sharp_meas hn ha han hf.measurable_mk.abs
    (fun _ => abs_nonneg _) (hi.congr hD) (hm.congr hB) hp)
end Dot042
end
end

-- Interp
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
noncomputable section
namespace Dot042
variable {N : ℕ} {m t : ℝ} {f : Profile N}

theorem between_mass (hf : DensityClass N m f) (hm : 0 < m) (hmt : m < t) (ht : t < 2) :
    Integrable (fun x => |f x| ^ t) ∧
      0 < (∫ x, |f x| ^ t) ∧ (∫ x, |f x| ^ t) ≤ 1 := by
  let a := (2-t)/(2-m)
  let b := (t-m)/(2-m)
  have hs : 0 < 2-m := by linarith
  have ha : 0 < a := div_pos (sub_pos.mpr ht) hs
  have hb : 0 < b := div_pos (sub_pos.mpr hmt) hs
  have hab : a+b=1 := by unfold a b; field_simp; ring
  have he : m*a + 2*b = t := by unfold a b; field_simp; ring
  have ht0 := hm.trans hmt
  let F := fun x => a*|f x|^m + b*|f x|^2
  have hle (x) : |f x|^t ≤ F x := by
    have h := geom_mean_le_arith_mean2_weighted ha.le hb.le
      (rpow_nonneg (abs_nonneg (f x)) m) (sq_nonneg |f x|) hab
    rw [← rpow_mul (abs_nonneg _), ← rpow_two |f x|, ← rpow_mul (abs_nonneg _),
      ← rpow_add' (abs_nonneg _) (he.symm ▸ ht0.ne'), he, rpow_two] at h
    exact h
  have hi : Integrable (fun x => |f x|^m) := finite_power_integrable hm hf.memLp_m
  have hj : Integrable (fun x => |f x|^2) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hf.moment_two)
  have hF : Integrable F := (hi.const_mul a).add (hj.const_mul b)
  have hI : Integrable (fun x => |f x|^t) := by
    refine hF.mono' ((hf.memLp_two.aestronglyMeasurable.aemeasurable.abs.pow_const t).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)]; exact hle x
  refine ⟨hI, ?_, (integral_mono hI hF hle).trans_eq ?_⟩
  · refine lt_of_le_of_ne (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) ?_
    intro h
    have hzero := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => rpow_nonneg (abs_nonneg _) _) hI).mp h.symm
    have hz : (fun x => |f x|^2) =ᵐ[volume] 0 := by
      filter_upwards [hzero] with x hx
      have he' := (rpow_eq_zero (abs_nonneg (f x)) ht0.ne').mp hx
      simp [he']
    exact zero_ne_one ((integral_eq_zero_of_ae hz).symm.trans hf.moment_two)
  · unfold F
    rw [integral_add (hi.const_mul a) (hj.const_mul b), integral_const_mul, integral_const_mul,
      show (∫ x, |f x|^m) = 1 from hf.moment_m, show (∫ x, |f x|^2) = 1 from hf.moment_two,
      mul_one, mul_one, hab]
end Dot042
end
end

-- Upper
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033
noncomputable section
namespace Dot042
variable {N : ℕ} {p m : ℝ} {f : Profile N}

def sharpExt (N : ℕ) (α : ℝ) := factor N (width N) α * height N^(2*α/(N:ℝ))

theorem sharp_deriv (hn : 1 ≤ N) : HasDerivAt (sharpExt N) (threshold N) 0 := by
  have hh := HasDerivAt.const_rpow (height_pos N)
    (((hasDerivAt_id' (0:ℝ)).const_mul 2).div_const (N:ℝ))
  have h := (factor_slope hn).mul hh
  rw [← slope_value hn]
  convert h using 1
  · rfl
  simp only [mul_zero, zero_div, rpow_zero, factor_zero hn, mul_one, one_mul]
  ring

theorem critical_upper (hn : 1 ≤ N) (hp : 1 < p)
    (hf : DensityClass N (2/p) f) (hi : FiniteNearForm f) : criticalForm f ≤ threshold N := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hp0 := zero_lt_one.trans hp
  have hu := (sharp_deriv hn).tendsto_slope_zero.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsGT_le_nhdsNE _)
  have hz : sharpExt N 0 = 1 := by simp [sharpExt, factor_zero hn]
  simp only [zero_add, hz, smul_eq_mul] at hu
  apply le_of_tendsto_of_tendsto (full_class_pairEnergy_first_order_tendsto hn hp hf hi) hu
  have hw : ∀ᶠ α in 𝓝[>] (0:ℝ), α < alphaZeroWindow N p :=
    (gt_mem_nhds (alphaZeroWindow_pos hn hp)).filter_mono nhdsWithin_le_nhds
  have hs : ∀ᶠ α in 𝓝[>] (0:ℝ), α < min 2 (N:ℝ) :=
    (gt_mem_nhds (by positivity : (0:ℝ)< min 2 (N:ℝ))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hw, hs] with α ha hw' han
  have ha0 : 0 < α := ha
  have hpar := zeroParameters_isAdmissible hn hp le_rfl ha0 hw'.le
  have hint := partial_density_riesz_pair_integrable hpar hf.nonnegative hf.memLp_m hf.memLp_two
  have hmt : 2/p < index N α := by
    unfold index
    rw [div_lt_div_iff₀ hp0 (by positivity)]
    linarith [hw'.trans (alphaZeroWindow_lt_critical hn hp)]
  have ht : index N α < 2 := by
    unfold index
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨hI,hp',hle⟩ := between_mass hf (by positivity) hmt ht
  have h := sharp_bound hn ha0 han hf.memLp_m.aestronglyMeasurable.aemeasurable hf.nonnegative hint hI hp'
  have hej : rieszDensityEnergy N α f ≤ sharpExt N α := by
    have hsh : 0 ≤ sharp N α := by
      rw [sharp_eq hn ha0 (han.trans_le (min_le_right _ _))]
      exact mul_nonneg (factor_pos ha0 (han.trans_le (min_le_right _ _))).le
        (rpow_pos_of_pos (height_pos N) _).le
    refine h.trans ((mul_le_of_le_one_right hsh (rpow_le_one hp'.le hle (by positivity))).trans_eq ?_)
    exact sharp_eq hn ha0 (han.trans_le (min_le_right _ _))
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hej 1) (inv_nonneg.mpr ha0.le)

theorem value_upper (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) : literalJ (offset N) f ≤ threshold N := by
  have hp : 1 < 2/m := (one_lt_div hm).mpr hu
  rw [← show 2/(2/m) = m by field_simp] at hf
  have hg := ((maxer_iff hn hp _).mp hf).1
  rw [literalJ_eq hn _ hg.2.1 hg.1.moment_two, offset_eq hn, sub_self, add_zero]
  exact critical_upper hn hp hg.1 hg.2.1

theorem value_limit (hn : 1 ≤ N) {m : ℕ → ℝ} {f : ℕ → Profile N}
    (hm : Tendsto m atTop (𝓝 2))
    (hf : ∀ j, 3/2 ≤ m j ∧ m j < 2 ∧ maxer (offset N) (m j) (f j)) :
    Tendsto (fun j => literalJ (offset N) (f j)) atTop (𝓝 (threshold N)) := by
  have ht : Tendsto m atTop (𝓝[≠] 2) :=
    tendsto_nhdsWithin_iff.mpr ⟨hm, Eventually.of_forall fun j => (hf j).2.1.ne⟩
  have h := (lower_limit N hn).comp ht
  rw [bubble_value hn] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun i => bubble_comparison hn (by linarith [(hf i).1]) (hf i).2.1 (hf i).2.2)
    (fun i => value_upper hn (by linarith [(hf i).1]) (hf i).2.1 (hf i).2.2)
end Dot042
end
end
