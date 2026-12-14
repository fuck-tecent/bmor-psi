import Conjectures.Tfc.UniversalUniqueness.NightContact

-- Continuation along the common parameter path.
noncomputable section
open Filter Set Topology MeasureTheory
namespace Variational

def Jet (C : ℝ → ℝ) (d q : ℝ) : Prop :=
  ∃ D : ℝ → ℝ, D 0 = d ∧ (∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt C (D x) x) ∧ HasDerivAt D q 0

variable {C B : ℝ → ℝ} {d e q r η l : ℝ}

lemma Jet.pos (h : Jet C d q) (c : 0 < C 0) : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < C x := by
  obtain ⟨_, _, D, _⟩ := h
  exact D.self_of_nhds.continuousAt.eventually (lt_mem_nhds c)

lemma Jet.sub (h : Jet C d q) (g : Jet B e r) : Jet (fun x => C x - B x) (d-e) (q-r) := by
  obtain ⟨D, hD, D₁, D₂⟩ := h
  obtain ⟨E, hE, E₁, E₂⟩ := g
  refine ⟨fun x => D x - E x, by simp [hD, hE], ?_, D₂.sub E₂⟩
  filter_upwards [D₁, E₁] with x i j using i.sub j

lemma Jet.power (h : Jet C d q) (c : 0 < C 0) (b η : ℝ) :
    Jet (fun x => b * (C x / C 0) ^ η) (b * (d / C 0 * η))
      (b * (q / C 0 * η + d / C 0 * η * (d / C 0 * (η-1)))) := by
  have p := h.pos c
  obtain ⟨D, hD, D₁, D₂⟩ := h
  let f := fun x => C x / C 0
  have z : f 0 = 1 := div_self c.ne'
  have f₁ (x : ℝ) (hx : HasDerivAt C (D x) x) :
      HasDerivAt f (D x / C 0) x := hx.div_const _
  refine ⟨fun x => b * (D x / C 0 * η * f x ^ (η-1)), by simp [hD,z], ?_, ?_⟩
  · filter_upwards [D₁, p] with x hx px
    exact ((f₁ x hx).rpow_const (p := η) (.inl (div_pos px c).ne')).const_mul b
  · have P := (f₁ 0 D₁.self_of_nhds).rpow_const (p := η-1) (Or.inl (by rw [z]; norm_num))
    apply ((((D₂.div_const _).mul_const η).mul P).const_mul b).congr_deriv
    simp [hD, z]

lemma Jet.minimum (h : Jet C d q) (M : IsLocalMin C 0) : d = 0 ∧ 0 ≤ q := by
  obtain ⟨D, rfl, D₁, D₂⟩ := h
  have Z := M.hasDerivAt_eq_zero D₁.self_of_nhds
  have H := Spectral079.sqrt_parameter Z D₁ D₂
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at H
  have m : ∀ᶠ x in 𝓝 (0 : ℝ), C 0 ≤ C x := M
  have S : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have n : 0 ≤ q/2 := by
    apply ge_of_tendsto H
    filter_upwards [S.eventually m, self_mem_nhdsWithin] with x h x0
    rw [slope_def_field, Real.sqrt_zero, sub_zero]
    exact div_nonneg (sub_nonneg.mpr h) (le_of_lt x0)
  exact ⟨Z, by linarith only [n]⟩

theorem rank_one (c : 0 < C 0) (b : 0 < B 0) (H : 1 < η)
    (L : l = 2 * C 0 / (η * B 0)) (hc : Jet C d q) (hb : Jet B e r)
    (M : ∀ᶠ x in 𝓝 (0 : ℝ), B x ≤ B 0 * (C x / C 0) ^ η) :
    d = l*e/2 ∧ 0 ≤ q - l*r/2 + ((η-1)/C 0)*d^2 := by
  have A : IsLocalMin (fun x => B 0 * (C x / C 0) ^ η - B x) 0 := by
    filter_upwards [M] with x X
    simpa [div_self c.ne'] using sub_nonneg.mpr X
  obtain ⟨a, k⟩ := ((hc.power c (B 0) η).sub hb).minimum A
  have hη := zero_lt_one.trans H
  have hl : 0 < l/2 := by rw [L]; positivity
  constructor
  · apply sub_eq_zero.mp
    calc
      _ = l/2 * (B 0 * (d / C 0 * η) - e) := by rw [L]; field_simp
      _ = 0 := by rw [a, mul_zero]
  · refine (mul_nonneg hl.le k).trans_eq ?_
    rw [L]
    field_simp
    ring

lemma compare_cost {p c₀ b₀ c b : ℝ} (P : 0 < p) (E : η*p = 1+p)
    (C₀ : 0 < c₀) (B₀ : 0 < b₀) (C : 0 < c) (B : 0 < b)
    (M : c₀ ^ (1+p) * b₀ ^ (-p) ≤ c ^ (1+p) * b ^ (-p)) :
    b ≤ b₀ * (c/c₀) ^ η := by
  rw [Real.rpow_neg B₀.le, Real.rpow_neg B.le, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)] at M
  apply (Real.rpow_le_rpow_iff B.le (by positivity) P).mp
  rw [Real.mul_rpow B₀.le (by positivity), ← Real.rpow_mul (by positivity), E,
    Real.div_rpow C.le C₀.le, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact (mul_comm _ _).le.trans (M.trans_eq (mul_comm _ _))

theorem restored {N α : ℝ} (hn : 0 < N) (hα : 0 < α) (E : η = (N+α)/N)
    (c : 0 < C 0) (b : 0 < B 0) (L : l = 2 * C 0 / (η * B 0))
    (hc : Jet C d q) (hb : Jet B e r)
    (M : IsLocalMin (fun x => C x ^ (1+N/α) * B x ^ (-(N/α))) 0) :
    d = l*e/2 ∧ 0 ≤ q - l*r/2 + ((η-1)/C 0)*d^2 := by
  have H : 1 < η := by rw [E, lt_div_iff₀ hn]; linarith
  refine rank_one c b H L hc hb ?_
  have o : η * (N/α) = 1 + N/α := by rw [E]; field_simp; ring
  filter_upwards [hc.pos c, hb.pos b, M] with x h k m
  exact compare_cost (div_pos hn hα) o c b h k m

section Densities

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {a b M : ℝ} {h v : X → ℝ}

theorem integral_jet {H F L : ℝ → ℝ}
    (hm : Measurable H) (fm : Measurable F) (lm : Measurable L)
    (D : ∀ x, 0 < x → HasDerivAt H (F x) x)
    (DD : ∀ x, 0 < x → HasDerivAt F (L x) x)
    (Lc : ContinuousOn L (Ioi 0))
    (P : 0 < a) (mM : 0 ≤ M) (A : ∀ᵐ x ∂μ, h x ∈ Icc a b) (V : ∀ᵐ x ∂μ, |v x| ≤ M)
    (hm' : AEMeasurable h μ) (vm : AEMeasurable v μ) :
    Jet (fun s => ∫ x, H (h x + s*v x) ∂μ)
      (∫ x, F (h x)*v x ∂μ) (∫ x, L (h x)*(v x)^2 ∂μ) := by
  let f := fun s => ∫ x, F (h x + s*v x)*v x ∂μ
  have p : 0 < a/(2*(M+1)) := by positivity
  refine ⟨f, by simp [f], ?_, ?_⟩
  · have e : ∀ᶠ t : ℝ in 𝓝 0, |t| < a/(2*(M+1)) :=
      (continuous_abs.tendsto 0).eventually (gt_mem_nhds (by simpa using p))
    have Fc : ContinuousOn F (Ioi 0) :=
      fun x hx => (DD x hx).continuousAt.continuousWithinAt
    filter_upwards [e] with t ht
    have m := Spectral079.chain_deriv (w := fun _ => 1) P mM zero_le_one A V
      (ae_of_all _ fun _ => by simp) hm' vm aemeasurable_const hm fm D Fc t ht
    simpa only [f,mul_one] using m
  · have m := Spectral079.chain_deriv P mM mM A V V hm' vm vm fm lm DD Lc 0
      (by rw [abs_zero]; exact p)
    simpa only [f,zero_mul,add_zero,mul_assoc,pow_two] using m

def H (m n x : ℝ) := ((n-1)*x^m + (1-m)*x^n)/(n-m)
def F (m n x : ℝ) := ((n-1)*(m*x^(m-1)) + (1-m)*(n*x^(n-1)))/(n-m)
def ell (m n x : ℝ) :=
  ((n-1)*(m*((m-1)*x^(m-2))) + (1-m)*(n*((n-1)*x^(n-2))))/(n-m)

lemma cost_deriv (m n : ℝ) {x : ℝ} (p : 0 < x) : HasDerivAt (H m n) (F m n x) x := by
  have D (r : ℝ) := Real.hasDerivAt_rpow_const (x := x) (p := r) (Or.inl p.ne')
  exact (((D m).const_mul (n-1)).add ((D n).const_mul (1-m))).div_const _

lemma force_deriv (m n : ℝ) {x : ℝ} (p : 0 < x) : HasDerivAt (F m n) (ell m n x) x := by
  have D (r : ℝ) := Real.hasDerivAt_rpow_const (x := x) (p := r-1) (Or.inl p.ne')
  apply ((((D m).const_mul m).const_mul (n-1)).add
    (((D n).const_mul n).const_mul (1-m)) |>.div_const (n-m)).congr_deriv
  rw [show m-1-1=m-2 by ring, show n-1-1=n-2 by ring]
  rfl

lemma ell_cont (m n : ℝ) : ContinuousOn (ell m n) (Ioi 0) := by
  have D (r : ℝ) : ContinuousOn (fun x : ℝ => x^r) (Ioi 0) :=
    continuousOn_id.rpow_const (fun _ h => .inl (ne_of_gt h))
  have Y (r : ℝ) := continuousOn_const (c:=r) (s:=Ioi (0:ℝ))
  exact (((Y (n-1)).mul ((Y m).mul ((Y (m-1)).mul (D (m-2))))).add
    ((Y (1-m)).mul ((Y n).mul ((Y (n-1)).mul (D (n-2)))))).div_const _

theorem normalized (m n : ℝ)
    (P : 0 < a) (mM : 0 ≤ M) (A : ∀ᵐ x ∂μ, h x ∈ Icc a b) (V : ∀ᵐ x ∂μ, |v x| ≤ M)
    (hm : AEMeasurable h μ) (vm : AEMeasurable v μ) :
    Jet (fun s => ∫ x, H m n (h x + s*v x) ∂μ)
      (∫ x, F m n (h x)*v x ∂μ) (∫ x, ell m n (h x)*(v x)^2 ∂μ) := by
  exact integral_jet (by unfold H; fun_prop) (by unfold F; fun_prop) (by unfold ell; fun_prop)
    (fun _ => cost_deriv m n) (fun _ => force_deriv m n) (ell_cont m n) P mM A V hm vm

end Densities

section Interaction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def interaction (T : E →L[ℝ] E) (h : E) := inner ℝ h (T h)

theorem quadratic (T : E →L[ℝ] E) (S : T.toLinearMap.IsSymmetric) (h v : E) :
    Jet (fun s => interaction T (h + s • v))
      (2 * inner ℝ v (T h)) (2 * interaction T v) := by
  have eq : (fun s : ℝ => interaction T (h + s • v)) = fun s =>
      interaction T h + 2*s*inner ℝ v (T h) + s^2*interaction T v :=
    funext (Spectral079.symmetric_expand T S h v)
  rw [eq]
  refine ⟨fun s => 2 * inner ℝ v (T h) + 2*s*interaction T v, by simp, ?_, ?_⟩
  · filter_upwards with s
    apply ((((hasDerivAt_id' s).const_mul 2).mul_const (inner ℝ v (T h)) |>.const_add
      (interaction T h)).add (((hasDerivAt_id' s).pow 2).mul_const (interaction T v))).congr_deriv
    norm_num
  · apply ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (interaction T v)).const_add
      (2 * inner ℝ v (T h))).congr_deriv
    ring

theorem direction {N α : ℝ} (hn : 0 < N) (hα : 0 < α) (eη : η = (N+α)/N)
    {T : E →L[ℝ] E} (S : T.toLinearMap.IsSymmetric) {h v : E}
    (c : 0 < C 0) (b : 0 < interaction T h) (L : l = 2 * C 0 / (η * interaction T h))
    (hc : Jet C d q)
    (M : IsLocalMin (fun s => C s ^ (1+N/α) * interaction T (h + s • v) ^ (-(N/α))) 0) :
    d = inner ℝ v (l • T h) ∧
      0 ≤ q - l * interaction T v + ((η-1)/C 0) * (inner ℝ v (l • T h))^2 := by
  obtain ⟨D, Q⟩ := restored hn hα eη c (by simpa using b) (l:=l) (by simpa using L)
    hc (quadratic T S h v) M
  rw [real_inner_smul_right]
  have R : d = l * inner ℝ v (T h) := by linarith only [D]
  refine ⟨R, ?_⟩
  rw [← R]
  linarith only [Q]

lemma form_sub (D T : E →L[ℝ] E) (l : ℝ) (v : E) :
    inner ℝ v ((D - l • T) v) = inner ℝ v (D v) - l * interaction T v := by
  simp only [interaction, sub_apply, smul_apply, inner_sub_right, real_inner_smul_right]

end Interaction

section Radial

open Spectral079 (radial bounded)
variable {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] {μ : Measure X}

def Occupied (h : radial μ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ ∀ᵐ x ∂μ, h.val x ∈ Icc a b

def cost (m n : ℝ) (h : radial μ) := ∫ x, H m n (h.val x) ∂μ

def diag (m n : ℝ) (h v : radial μ) := ∫ x, ell m n (h.val x) * (v.val x)^2 ∂μ

def Minimum (N α m n : ℝ) (T : radial μ →L[ℝ] radial μ) (h : radial μ) : Prop :=
  ∀ y : radial μ, Occupied y →
    cost m n h ^ (1+N/α) * interaction T h ^ (-(N/α)) ≤
      cost m n y ^ (1+N/α) * interaction T y ^ (-(N/α))

lemma shift (h v : radial μ) (s : ℝ) :
    ∀ᵐ x ∂μ, (h + s • v).val x = h.val x + s * v.val x := by
  filter_upwards [Lp.coeFn_add h.val (s • v.val), Lp.coeFn_smul s v.val] with x hx hv
  change (h.val + s • v.val) x = _
  rw [hx, Pi.add_apply, hv, Pi.smul_apply, smul_eq_mul]

lemma perturb {h v : radial μ} (p : Occupied h) (V : bounded v) :
    ∀ᶠ s in 𝓝 (0 : ℝ), Occupied (h + s • v) := by
  obtain ⟨a,b,A,B⟩ := p
  obtain ⟨M,Vb⟩ := V
  have g : ∀ᶠ s : ℝ in 𝓝 0, |s| < a/(2*(|M|+1)) :=
    (continuous_abs.tendsto 0).eventually (gt_mem_nhds (by rw [abs_zero]; positivity))
  filter_upwards [g] with s hs
  refine ⟨a/2, b+a/2, half_pos A, ?_⟩
  filter_upwards [B,Vb,shift h v s] with x hx hv he
  rw [he]
  exact Spectral079.variation_bound A (abs_nonneg M) hx (hv.trans (le_abs_self _)) hs

variable [IsFiniteMeasure μ] {N α m n : ℝ} {T : radial μ →L[ℝ] radial μ} {h v : radial μ}

theorem cost_jet (m n : ℝ) (p : Occupied h) (V : bounded v) :
    Jet (fun s : ℝ => cost m n (h + s • v))
      (∫ x, F m n (h.val x)*v.val x ∂μ) (diag m n h v) := by
  obtain ⟨a,b,A,B⟩ := p
  obtain ⟨M,Vb⟩ := V
  have e : (fun s : ℝ => cost m n (h + s • v)) =
      (fun s : ℝ => ∫ x, H m n (h.val x + s*v.val x) ∂μ) := by
    funext s
    exact integral_congr_ae ((shift h v s).mono fun _ a => congrArg (H m n) a)
  rw [e]
  exact normalized m n A (abs_nonneg M) B (Vb.mono fun _ f => f.trans (le_abs_self _))
    (Lp.memLp h.val).aemeasurable (Lp.memLp v.val).aemeasurable

theorem bounded_nonneg (hn : 0 < N) (hα : 0 < α) (eη : η = (N+α)/N)
    (S : T.toLinearMap.IsSymmetric) (p : Occupied h)
    (c : 0 < cost m n h) (b : 0 < interaction T h)
    (L : l = 2 * cost m n h / (η * interaction T h))
    (M : Minimum N α m n T h) (V : bounded v) :
    (∫ x, F m n (h.val x) * v.val x ∂μ) = inner ℝ v (l • T h) ∧
      0 ≤ diag m n h v - l * interaction T v +
        ((η-1)/cost m n h) * (inner ℝ v (l • T h))^2 := by
  have k := direction hn hα eη S (h:=h) (v:=v) (l:=l)
    (by simpa using c) b (by simpa using L) (cost_jet m n p V)
  simp only [zero_smul, add_zero] at k
  apply k
  filter_upwards [perturb p V] with s E
  simpa using M _ E

omit [IsFiniteMeasure μ] in
lemma diag_eq {D : radial μ →L[ℝ] radial μ}
    (O : ∀ f : radial μ, ∀ᵐ x ∂μ, (D f).val x = ell m n (h.val x)*f.val x)
    (v : radial μ) : diag m n h v = inner ℝ v (D v) := by
  change diag m n h v = inner ℝ v.val (D v).val
  rw [diag, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [O v] with x e
  rw [Real.inner_apply, e]
  ring

theorem operator_nonneg (hn : 0 < N) (hα : 0 < α) (eη : η = (N+α)/N)
    (S : T.toLinearMap.IsSymmetric) (p : Occupied h)
    (c : 0 < cost m n h) (b : 0 < interaction T h)
    (L : l = 2 * cost m n h / (η * interaction T h))
    (M : Minimum N α m n T h) {D : radial μ →L[ℝ] radial μ}
    (O : ∀ f : radial μ, ∀ᵐ x ∂μ, (D f).val x = ell m n (h.val x)*f.val x) :
    ∀ v : radial μ, 0 ≤ inner ℝ v ((D - l • T) v) +
      ((η-1)/cost m n h) * (inner ℝ v (l • T h))^2 := by
  let q := fun v : radial μ => inner ℝ v ((D - l • T) v) +
    ((η-1)/cost m n h) * (inner ℝ v (l • T h))^2
  have Q : Continuous q := by unfold q; fun_prop
  intro f
  obtain ⟨g, V, lim⟩ := Spectral079.radial_density f
  refine ge_of_tendsto ((Q.tendsto f).comp lim) ?_
  filter_upwards with i
  have k := (bounded_nonneg hn hα eη S p c b L M (V i)).2
  rw [diag_eq O, ← form_sub] at k
  exact k

end Radial

section Euclidean

open Spectral079 (radial Space)
variable {k : ℕ} {μ : Measure (Space k)} {h : radial μ} {N α m n : ℝ}
  {T : radial μ →L[ℝ] radial μ}

lemma multiplier (m n : ℝ) (p : Occupied h) :
    ∃ D : radial μ →L[ℝ] radial μ, D.toLinearMap.IsSymmetric ∧
      ∀ v : radial μ, ∀ᵐ x ∂μ, (D v).val x = ell m n (h.val x)*v.val x := by
  obtain ⟨a,b,A,B⟩ := p
  have e : Icc a b ⊆ Ioi (0:ℝ) := fun _ i => A.trans_le i.1
  obtain ⟨M,U⟩ := isCompact_Icc.exists_bound_of_continuousOn ((ell_cont m n).mono e)
  have hm : Measurable (ell m n) := by unfold ell; fun_prop
  obtain ⟨g,G⟩ := h.property
  exact Spectral079.mul_radial
    (hm.comp_aemeasurable (Lp.memLp h.val).aemeasurable).aestronglyMeasurable
    (B.mono fun _ i => U _ i) ⟨fun r => ell m n (g r), G.mono fun _ a => congrArg _ a⟩

theorem radial_nonneg [IsFiniteMeasure μ] (hn : 0 < N) (hα : 0 < α) (eη : η = (N+α)/N)
    (S : T.toLinearMap.IsSymmetric) (p : Occupied h)
    (c : 0 < cost m n h) (b : 0 < interaction T h)
    (L : l = 2 * cost m n h / (η * interaction T h))
    (M : Minimum N α m n T h) :
    ∀ v : radial μ, 0 ≤ diag m n h v - l * interaction T v +
      ((η-1)/cost m n h) * (inner ℝ v (l • T h))^2 := by
  obtain ⟨D, _, O⟩ := multiplier m n p
  intro v
  rw [diag_eq O, ← form_sub]
  exact operator_nonneg hn hα eη S p c b L M O v

end Euclidean

section Physical

open Spectral079 (radial Space coreMeasure physC physD densityC densityD localCost
  PhysicalMin DilationMinimum scale)
open Metric

private lemma cost_of_compare {p c₀ b₀ c b : ℝ} (P : 0 < p) (E : η*p = 1+p)
    (C₀ : 0 < c₀) (B₀ : 0 < b₀) (C : 0 < c) (B : 0 < b)
    (M : b/b₀ ≤ (c/c₀) ^ η) :
    c₀ ^ (1+p) * b₀ ^ (-p) ≤ c ^ (1+p) * b ^ (-p) := by
  have h := Real.rpow_le_rpow (div_pos B B₀).le M P.le
  rw [← Real.rpow_mul (by positivity), E, Real.div_rpow B.le B₀.le,
    Real.div_rpow C.le C₀.le, div_le_div_iff₀ (by positivity) (by positivity)] at h
  rw [Real.rpow_neg B₀.le, Real.rpow_neg B.le, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity), mul_comm]
  exact h

private lemma cancel_radius {N α R C D c b w z : ℝ}
    (hn : 0 < N) (hr : 0 < R) (hc : 0 < C) (hd : 0 < D) (hp : 0 < c)
    (hw : 0 < w) (hz : 0 < z)
    (A : z*b / (R^(N+α)*(z*D)) ≤ (w*c / (R^N*(w*C)))^(1+α/N)) :
    b / D ≤ (c / C)^(1+α/N) := by
  rw [show z*b / (R^(N+α)*(z*D)) = b/D / R^(N+α) by field_simp,
    show w*c / (R^N*(w*C)) = c/C / R^N by field_simp,
    Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hr.le,
    show N*(1+α/N) = N+α by field_simp] at A
  exact (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hr _)).mp A

lemma maxwell {m n p q b x : ℝ} (hp : 0 < p) (hm : 0 < m) (hu : m < 1)
    (hn : 1 < n) (E : m = 2/p) (G : n = q/p) (hb : 0 < b)
    (J : b^(n-m) = n*(1-m)/(m*(n-1))) (X : 0 < x) :
    localCost p q (b*x) = localCost p q b * H m n x := by
  have hn' := zero_lt_one.trans hn
  have N := sub_pos.mpr hn
  have Q : q = 2*n/m := by rw [E,G]; field_simp
  have R : b^n = b^m * (n*(1-m)/(m*(n-1))) := by
    rw [← J, ← Real.rpow_add hb, add_sub_cancel]
  have M := sub_pos.mpr (hu.trans hn)
  unfold localCost H
  rw [← E, ← G, Real.mul_rpow hb.le X.le, Real.mul_rpow hb.le X.le, R, Q]
  field_simp
  ring

variable {k : ℕ} {K : Space k → ℝ} {α p q m n b R : ℝ}
  {T : radial (coreMeasure k 1) →L[ℝ] radial (coreMeasure k 1)}
  {h y : radial (coreMeasure k 1)}

def Acts (K : Space k → ℝ) (T : radial (coreMeasure k 1) →L[ℝ] radial (coreMeasure k 1)) :=
  ∀ y : radial (coreMeasure k 1), ∀ᵐ x ∂coreMeasure k 1,
    (T y).val x = ∫ z, K (x-z) * y.val z ∂coreMeasure k 1

private lemma scaled_cost (O : Occupied y)
    (M : ∀ x : ℝ, 0 < x → localCost p q (b*x) = localCost p q b * H m n x) :
    densityC (coreMeasure k 1) p q (fun x => b * y.val x) =
      localCost p q b * cost m n y := by
  obtain ⟨a, _, A, P⟩ := O
  rw [densityC, cost, ← integral_const_mul]
  exact integral_congr_ae (P.mono fun x i => M _ (A.trans_le i.1))

private lemma scaled_interaction (A : Acts K T) (y : radial (coreMeasure k 1)) (b : ℝ) :
    densityD (coreMeasure k 1) K (fun x => b * y.val x) = b^2 * interaction T y := by
  unfold densityD interaction
  change _ = b^2 * inner ℝ y.val (T y).val
  rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [A y] with x e
  have g : (∫ z, K (x-z) * (b * y.val z) ∂coreMeasure k 1) = b * (T y).val x := by
    rw [e, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    ring
  rw [g,Real.inner_apply]
  ring

private lemma anchor_eq {u : Space k → ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < R)
    (hk : ∀ x : Space k, K (R • x) = R^(α-(k:ℝ))*K x)
    (O : Occupied h) (A : Acts K T)
    (M : ∀ x : ℝ, 0 < x → localCost p q (b*x) = localCost p q b * H m n x)
    (hu : MemLp u 2 volume) (hv : MemLp u (ENNReal.ofReal q) volume)
    (out : ∀ᵐ x ∂volume, x ∉ ball (0 : Space k) R → u x = 0)
    (rep : ∀ᵐ x ∂coreMeasure k 1, |u (R • x)|^p = b * h.val x) :
    physC q u = R^(k:ℝ)*(localCost p q b * cost m n h) ∧
    physD K p u = R^((k:ℝ)+α)*(b^2 * interaction T h) := by
  let w := scale R⁻¹ u
  have wf (x : Space k) : w x = u (R • x) := by simp [w,scale]
  have W : ∀ᵐ x ∂volume, x ∉ ball (0 : Space k) 1 → w x = 0 := by
    filter_upwards [((volume : Measure (Space k)).quasiMeasurePreserving_smul hr.ne').ae out]
      with x hx H
    rw [wf]
    apply hx
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, not_lt]
    rw [mem_ball_zero_iff, not_lt] at H
    exact le_mul_of_one_le_right hr.le H
  have E : ∀ᵐ x ∂coreMeasure k 1, |w x|^p = b * h.val x := by
    filter_upwards [rep] with x i
    rwa [wf]
  obtain ⟨g,j⟩ := Spectral079.phys_core (K:=K) hp hq
    (Spectral079.scale_mem (inv_pos.mpr hr) hu)
    (Spectral079.scale_mem (inv_pos.mpr hr) hv) W E
  change physC q w = _ at g
  change physD K p w = _ at j
  have e : scale R w = u := by
    funext x
    change w (R⁻¹ • x) = u x
    rw [wf,smul_inv_smul₀ hr.ne']
  rw [← e, Spectral079.scale_C hr, Spectral079.scale_D hr p K w hk,
    g, j, scaled_cost O M, scaled_interaction A]
  exact ⟨rfl,rfl⟩

private lemma cost_pos (hm : m < 1) (hn : 1 < n) (O : Occupied y) : 0 < cost m n y := by
  obtain ⟨a,b,p,A⟩ := O
  have D (r : ℝ) : ContinuousOn (fun x : ℝ => x^r) (Icc a b) :=
    continuousOn_id.rpow_const fun _ i => .inl (p.trans_le i.1).ne'
  have hc : ContinuousOn (H m n) (Icc a b) :=
    ((continuousOn_const.mul (D m)).add (continuousOn_const.mul (D n))).div_const _
  obtain ⟨M, u⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hm' : Measurable (H m n) := by unfold H; fun_prop
  have hi : Integrable (fun x => H m n (y.val x)) (coreMeasure k 1) :=
    Integrable.of_bound (hm'.comp_aemeasurable (Lp.memLp y.val).aemeasurable).aestronglyMeasurable
      M (A.mono fun _ i => u _ i)
  have P : ∀ᵐ x ∂coreMeasure k 1, 0 < H m n (y.val x) := by
    filter_upwards [A] with x i
    have z := p.trans_le i.1
    exact div_pos (add_pos (mul_pos (sub_pos.mpr hn) (Real.rpow_pos_of_pos z _))
      (mul_pos (sub_pos.mpr hm) (Real.rpow_pos_of_pos z _))) (sub_pos.mpr (hm.trans hn))
  have e := P.mono fun _ i => i.le
  refine (integral_nonneg_of_ae e).lt_of_ne fun E => ?_
  have Q := (integral_eq_zero_iff_of_nonneg_ae e hi).mp E.symm
  have : (ae (coreMeasure k 1)).NeBot := ae_neBot.mpr (Spectral079.core_pos one_pos)
  obtain ⟨x,u,v⟩ := (P.and Q).exists
  exact u.ne' v

private lemma pair_nonneg (J : ∀ x, 0 ≤ K x) (A : Acts K T)
    (x y : radial (coreMeasure k 1))
    (X : ∀ᵐ i ∂coreMeasure k 1, 0 ≤ x.val i) (Y : ∀ᵐ i ∂coreMeasure k 1, 0 ≤ y.val i) :
    0 ≤ inner ℝ x (T y) := by
  change 0 ≤ inner ℝ x.val (T y).val
  rw [MeasureTheory.L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [X,A y] with i h e
  rw [Real.inner_apply,e]
  exact mul_nonneg h (integral_nonneg_of_ae (Y.mono fun z j => mul_nonneg (J (i-z)) j))

private lemma interaction_pos (J : ∀ x, 0 ≤ K x) (A : Acts K T)
    (p : Occupied h) (P : 0 < interaction T h) (O : Occupied y) : 0 < interaction T y := by
  obtain ⟨a,b,B,H⟩ := p
  obtain ⟨c,_,C,Y⟩ := O
  let t := |b|/c
  have U : 0 ≤ t := div_nonneg (abs_nonneg _) C.le
  have Z : ∀ᵐ i ∂coreMeasure k 1, 0 ≤ (t • y - h).val i := by
    filter_upwards [H, Y, Lp.coeFn_sub (t • y.val) h.val,Lp.coeFn_smul t y.val] with i u v e f
    change 0 ≤ (t • y.val - h.val) i
    rw [e,Pi.sub_apply,f,Pi.smul_apply,smul_eq_mul,sub_nonneg]
    exact (u.2.trans (le_abs_self _)).trans
      ((div_mul_cancel₀ |b| C.ne').symm.le.trans (mul_le_mul_of_nonneg_left v.1 U))
  have L := pair_nonneg J A h _ (H.mono fun _ i => B.le.trans i.1) Z
  have R := pair_nonneg J A _ y Z (Y.mono fun _ i => C.le.trans i.1)
  rw [map_sub,map_smul,inner_sub_right,real_inner_smul_right h (T y) t] at L
  rw [inner_sub_left,real_inner_smul_left y (T y) t] at R
  have g := mul_le_mul_of_nonneg_left (sub_nonneg.mp R) U
  exact pos_of_mul_pos_right (pos_of_mul_pos_right
    ((P.trans_le (sub_nonneg.mp L)).trans_le g) U) U

private lemma anchor_scale {N R α p b c C D : ℝ}
    (hn : 0 < N) (hα : 0 < α) (hp : 0 < p) (hr : 0 < R)
    (hb : 0 < b) (hc : 0 < c) (H : 0 < C)
    (P : N*(R^N*(c*C)) - (N+α)*(R^(N+α)*(b^2*D))/(2*p) = 0) :
    0 < D ∧ R^α*b^2/(p*c) = 2*C / (((N+α)/N)*D) := by
  rw [Real.rpow_add hr] at P
  have e : (N+α)*R^α*b^2*D = 2*C*N*p*c := by
    apply mul_left_cancel₀ (Real.rpow_pos_of_pos hr N).ne'
    field_simp at P
    linarith only [P]
  have f : 0 < D := pos_of_mul_pos_right (show 0 < (N+α)*R^α*b^2*D by rw [e]; positivity)
    (by positivity)
  exact ⟨f, by field_simp; linarith only [e]⟩

private lemma minimum_of_dilation (hn : 0 < (k:ℝ)) (hα : 0 < α)
    (hp : 0 < p) (hq : 0 < q) (hm : m < 1) (hu : 1 < n) (hr : 0 < R) (hb : 0 < b)
    (p₀ : Occupied h) (B : 0 < interaction T h)
    (J : ∀ x, 0 ≤ K x) (A : Acts K T)
    (Y : ∀ x : ℝ, 0 < x → localCost p q (b*x) = localCost p q b * H m n x)
    (P : (k:ℝ)*(R^(k:ℝ)*(localCost p q b*cost m n h)) -
      ((k:ℝ)+α)*(R^((k:ℝ)+α)*(b^2*interaction T h))/(2*p) = 0)
    (D : DilationMinimum (coreMeasure k 1) k α p q (R^(k:ℝ)*(localCost p q b*cost m n h))
      (R^((k:ℝ)+α)*(b^2*interaction T h)) K) :
    Minimum k α m n T h := by
  intro y O
  have c := cost_pos hm hu p₀
  have d := cost_pos hm hu O
  have b' := interaction_pos J A p₀ B O
  have C : 0 < localCost p q b := by unfold localCost; positivity
  obtain ⟨s, hs, ps⟩ := Spectral079.radius_exists (C:=localCost p q b * cost m n y)
    (D:=b^2*interaction T y) hn hα hp (by positivity) (by positivity)
  have L := D (fun x => b * y.val x) ((Lp.memLp y.val).aemeasurable.const_mul b)
  obtain ⟨l,u,Z,r⟩ := O
  have e : ∀ᵐ x ∂coreMeasure k 1, b*y.val x ∈ Icc (b*l) (b*u) :=
    r.mono fun _ i => ⟨mul_le_mul_of_nonneg_left i.1 hb.le, mul_le_mul_of_nonneg_left i.2 hb.le⟩
  specialize L ⟨_, _, mul_pos hb Z, e⟩ s hs
  rw [scaled_cost ⟨l,u,Z,r⟩ Y, scaled_interaction A] at L
  have V := Spectral079.restored_comparison hn hα hp (by positivity) (by positivity)
    (by positivity) (by positivity) hs P ps (L ps)
  exact cost_of_compare (div_pos hn hα) (by field_simp; ring) c B d b'
    (cancel_radius hn hr c B d C (sq_pos_of_pos hb) V)

theorem physical_minimum {u : Space k → ℝ}
    (hn : 0 < (k:ℝ)) (ha : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hm : 0 < m) (hu : m < 1) (hn' : 1 < n)
    (em : m = 2/p) (en : n = q/p) (hr : 0 < R) (hb : 0 < b)
    (J : b^(n-m) = n*(1-m)/(m*(n-1)))
    (O : Occupied h) (A : Acts K T) (K0 : ∀ x, 0 ≤ K x)
    (hk : ∀ r : ℝ, 0 < r → ∀ x : Space k, K (r • x) = r^(α-(k:ℝ))*K x)
    (u₂ : MemLp u 2 volume) (uq : MemLp u (ENNReal.ofReal q) volume)
    (out : ∀ᵐ x ∂volume, x ∉ ball (0 : Space k) R → u x = 0)
    (rep : ∀ᵐ x ∂coreMeasure k 1, |u (R • x)|^p = b * h.val x)
    (P : (k:ℝ)*physC q u - ((k:ℝ)+α)*physD K p u/(2*p) = 0)
    (G : PhysicalMin k α p q (physC q u) (physD K p u) K) :
    0 < cost m n h ∧ 0 < interaction T h ∧
    R^α*b^2/(p*localCost p q b) =
      2*cost m n h / ((((k:ℝ)+α)/k)*interaction T h) ∧
    Minimum k α m n T h := by
  have M : ∀ x : ℝ, 0 < x → localCost p q (b*x) = localCost p q b * H m n x :=
    fun _ => maxwell hp hm hu hn' em en hb J
  obtain ⟨c,d⟩ := anchor_eq hp hq hr (hk R hr) O A M u₂ uq out rep
  have D := Spectral079.dilation_min_of_ground (R:=1) one_pos hp hq hk G
  rw [c,d] at D P
  have H := cost_pos hu hn' O
  obtain ⟨B,L⟩ := anchor_scale hn ha hp hr hb
    (show 0 < localCost p q b by unfold localCost; positivity) H P
  exact ⟨H,B,L,minimum_of_dilation hn ha hp hq hu hn' hr hb O B K0 A M P D⟩

theorem ground_minimum {u : Space k → ℝ}
    (g : TfcTf000.IsGroundState ⟨k,α,p,q⟩ u)
    (hp2 : 2 < p) (em : m = 2/p) (en : n = q/p) (hr : 0 < R) (hb : 0 < b)
    (J : b^(n-m) = n*(1-m)/(m*(n-1))) (O : Occupied h)
    (A : Acts (TfcTf000.rieszKernel k α) T)
    (out : ∀ᵐ x ∂volume, x ∉ ball (0 : Space k) R → u x = 0)
    (rep : ∀ᵐ x ∂coreMeasure k 1, |u (R • x)|^p = b * h.val x) :
    0 < cost m n h ∧ 0 < interaction T h ∧
    R^α*b^2/(p*localCost p q b) =
      2*cost m n h / ((((k:ℝ)+α)/k)*interaction T h) ∧
    Minimum k α m n T h := by
  let a : TfcTf000.Parameters := ⟨k,α,p,q⟩
  let K := TfcTf000.rieszKernel k α
  have hn : 0 < (k:ℝ) := g.isAdmissible.N_pos_real
  have ha : 0 < α := g.isAdmissible.alpha_pos
  have hak : α < (k:ℝ) := g.isAdmissible.alpha_lt_N
  have hp : 0 < p := g.isAdmissible.p_pos
  have hq : 0 < q := g.isAdmissible.q_pos
  have hm : 0 < m := by rw [em]; positivity
  have hu : m < 1 := by rw [em,div_lt_one hp]; exact hp2
  have hn' : 1 < n := by rw [en,one_lt_div hp]; exact g.isAdmissible.q_gt_p
  have P : (k:ℝ)*physC q u - ((k:ℝ)+α)*physD K p u/(2*p) = 0 :=
    (TfcTf000.pohozaev_eq_localEnergy a u).symm.trans g.isPohozaevCompetitor.2.2
  have G : PhysicalMin k α p q (physC q u) (physD K p u) K :=
    fun w hw => g.minimizes w
      ⟨⟨hw.1,hw.2.1⟩, hw.2.2.1, (TfcTf000.pohozaev_eq_localEnergy a w).trans hw.2.2.2⟩
  have hk : ∀ r : ℝ, 0 < r → ∀ x : Space k, K (r • x) = r^(α-(k:ℝ))*K x :=
    fun _ i => Spectral079.riesz_scale i α (TfcTf000.rieszConstant k α)
  exact physical_minimum hn ha hp hq hm hu hn' em en hr hb J O A
    (TfcTf000.rieszKernel_nonneg ha hak) hk g.isSolution.1.1 g.isSolution.1.2 out rep P G

theorem from_ground {u : Space k → ℝ}
    (g : TfcTf000.IsGroundState ⟨k,α,p,q⟩ u)
    (hp2 : 2 < p) (em : m = 2/p) (en : n = q/p) (hr : 0 < R) (hb : 0 < b)
    (J : b^(n-m) = n*(1-m)/(m*(n-1))) (O : Occupied h)
    (A : Acts (TfcTf000.rieszKernel k α) T) (S : T.toLinearMap.IsSymmetric)
    (out : ∀ᵐ x ∂volume, x ∉ ball (0 : Space k) R → u x = 0)
    (rep : ∀ᵐ x ∂coreMeasure k 1, |u (R • x)|^p = b * h.val x) :
    let η := ((k:ℝ)+α)/k
    let l := R^α*b^2/(p*localCost p q b)
    ∀ v : radial (coreMeasure k 1),
      0 ≤ diag m n h v - l * interaction T v +
        ((η-1)/cost m n h) * (inner ℝ v (l • T h))^2 := by
  obtain ⟨c,b',L,M⟩ := ground_minimum g hp2 em en hr hb J O A out rep
  exact radial_nonneg g.isAdmissible.N_pos_real g.isAdmissible.alpha_pos rfl S O c b' L M

open Spectral079.Chart

theorem radial_lift (k : ℕ) (f : E) :
    ∃ v : radial (coreMeasure k 1), ∀ᵐ x ∂coreMeasure k 1, v.val x = f (coord x) := by
  let g : Space k → ℝ := fun x => f (coord x)
  have hg : MemLp g 2 (coreMeasure k 1) :=
    (memLp_const ‖f‖).mono' (f.continuous.comp coord_cont).aestronglyMeasurable
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  have hr : hg.toLp g ∈ radial (coreMeasure k 1) := by
    let G : ℝ → ℝ := fun t => f ⟨min |t| 1,le_min (abs_nonneg _) zero_le_one,min_le_right _ _⟩
    refine ⟨G,?_⟩
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
    unfold G g coord
    congr 2
    simp only [abs_norm]
  exact ⟨⟨hg.toLp g,hr⟩,hg.coeFn_toLp⟩

lemma radial_equation (hn : 0 < (k:ℝ)) (ha : 0 < α)
    (S : T.toLinearMap.IsSymmetric) (O : Occupied h)
    (c : 0 < cost m n h) (d : 0 < interaction T h)
    (L : l = 2*cost m n h / ((((k:ℝ)+α)/k)*interaction T h))
    (M : Minimum k α m n T h) {f : E} (P : ∀ r, 1 ≤ f r)
    (R : ∀ᵐ x ∂coreMeasure k 1, h.val x = f (coord x)) :
    ∀ᵐ x ∂coreMeasure k 1, F m n (f (coord x)) = l * (T h).val x := by
  let g : E := ⟨fun r => F m n (f r), continuous_iff_continuousAt.mpr fun r =>
    ((force_deriv m n (zero_lt_one.trans_le (P r))).continuousAt.comp f.continuous.continuousAt)⟩
  obtain ⟨w,W⟩ := radial_lift k g
  have gap (v : radial (coreMeasure k 1)) (hv : Spectral079.bounded v) :
      inner ℝ v (w - l • T h) = 0 := by
    rw [inner_sub_right,sub_eq_zero,← (bounded_nonneg hn ha rfl S O c d L M hv).1]
    change inner ℝ v.val w.val = _
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [R,W] with x i j
    rw [Real.inner_apply,i,j,mul_comm]
    rfl
  have H : w = l • T h := by
    obtain ⟨v,hv,t⟩ := Spectral079.radial_density (w - l • T h)
    have t₀ : Continuous (fun y => inner ℝ y (w - l • T h)) := by fun_prop
    have q := (t₀.tendsto _).comp t
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (tendsto_nhds_unique q
      ((tendsto_const_nhds (x:=(0:ℝ))).congr fun i => (gap _ (hv i)).symm)))
  rw [H] at W
  filter_upwards [W,Lp.coeFn_smul l (T h).val] with x i j
  exact i.symm.trans j

lemma closed_equation {a : TfcTf000.Parameters}
    (ha : a.IsAdmissible) {e : Space a.N} (he : ‖e‖ = 1)
    {U : E →L[ℝ] E} (s : Samples a e U)
    {T : radial (coreMeasure a.N 1) →L[ℝ] radial (coreMeasure a.N 1)}
    (A : Acts (TfcTf000.rieszKernel a.N a.alpha) T)
    {f : E} (P : ∀ r, 1 ≤ f r) {h : radial (coreMeasure a.N 1)}
    (R : ∀ᵐ x ∂coreMeasure a.N 1, h.val x = f (coord x))
    (Q : ∀ᵐ x ∂coreMeasure a.N 1, F m n (f (coord x)) = l * (T h).val x) :
    ∀ r, F m n (f r) = l * U f r := by
  have c : Continuous (fun r => F m n (f r)) :=
    continuous_iff_continuousAt.mpr fun r =>
      ((force_deriv m n (zero_lt_one.trans_le (P r))).continuousAt.comp f.continuous.continuousAt)
  refine forall_of_ae ha.1 one_pos (P:=fun r => F m n (f r) = l * U f r)
    (isClosed_eq c (continuous_const.mul (U f).continuous)) ?_
  filter_upwards [Q, A h,ae_restrict_mem measurableSet_ball] with x i j u
  have y := conv_eval ha he s one_pos f u
  simp only [index,inv_one,one_smul,Real.one_rpow,one_mul] at y ⊢
  rw [i,j,← y]
  apply congrArg (l * ·)
  exact integral_congr_ae (R.mono fun _ t => congrArg (_ * ·) t)

open TfcTf000.BoundaryScalar (jumpValue)

lemma jump {p q : ℝ} (hp : 2 < p) (hq : p < q) :
    0 < jumpValue p q ^ p ∧
    (jumpValue p q ^ p)^(q/p-2/p) = (q/p)*(1-2/p)/((2/p)*(q/p-1)) := by
  have b := TfcTf000.Endpoint.jumpValue_pos hp hq
  have h : 0 < p := by linarith
  refine ⟨Real.rpow_pos_of_pos b _, ?_⟩
  rw [← Real.rpow_mul b.le,show p*(q/p-2/p) = q-2 by field_simp,
    TfcTf000.Endpoint.jumpValue_power hp hq]
  have z := sub_pos.mpr hq
  have e : 0 < q/p-1 := sub_pos.mpr ((one_lt_div h).mpr hq)
  field_simp

open TfcTf000 (Parameters IsGroundState TranslationEquivalent)
variable {a : Parameters}
abbrev Hilbert (k : ℕ) := radial (coreMeasure k 1)

def height (a : Parameters) := jumpValue a.p a.q ^ a.p

def normalizedProfile (a : Parameters) (z : Z) : E :=
  (height a)⁻¹ • expo a.p z.2

def physicalFactor (a : Parameters) (z : Z) :=
  (Real.exp z.1)^a.alpha * (height a)^2 / (a.p*localCost a.p a.q (height a))

def eta (a : Parameters) := ((a.N:ℝ)+a.alpha)/a.N

def factorMN (a : Parameters) (m n : ℝ) (T : Hilbert a.N →L[ℝ] Hilbert a.N) (h : Hilbert a.N) :=
  2*cost m n h / (eta a * interaction T h)

def GoodMN (a : Parameters) (m n : ℝ) (T : Hilbert a.N →L[ℝ] Hilbert a.N) (U : E →L[ℝ] E) (f : E) : Prop :=
  (∀ r, 1 ≤ f r) ∧ ∃ h : Hilbert a.N,
    (∀ᵐ x ∂coreMeasure a.N 1, h.val x = f (coord x)) ∧
    0 < cost m n h ∧ 0 < interaction T h ∧
    (∀ r, F m n (f r) = factorMN a m n T h * U f r) ∧
    ∀ v : Hilbert a.N, 0 ≤ diag m n h v - factorMN a m n T h * interaction T v +
      ((eta a-1)/cost m n h) * (inner ℝ v (factorMN a m n T h • T h))^2

abbrev factor (a : Parameters) := factorMN a (2/a.p) (a.q/a.p)
abbrev Good (a : Parameters) := GoodMN a (2/a.p) (a.q/a.p)

lemma profile_floor (hp : 2 < a.p) {z : Z} (hz : z ∈ lifted a) :
    ∀ r, 1 ≤ normalizedProfile a z r := by
  have g : IsGroundState a (wave a.N z) := hz
  have b := TfcTf000.Endpoint.jumpValue_pos hp g.isAdmissible.q_gt_p
  intro r
  change 1 ≤ (height a)⁻¹ * expo a.p z.2 r
  rw [inv_mul_eq_div,one_le_div (show 0 < height a from Real.rpow_pos_of_pos b _),
    expo_apply,← exp_rpow]
  exact Real.rpow_le_rpow b.le (wave_floor hp hz r) g.isAdmissible.p_pos.le

lemma profile_rep (a : Parameters) (z : Z) (hb : 0 < height a) :
    ∀ᵐ x ∂coreMeasure a.N 1, |wave a.N z (Real.exp z.1 • x)|^a.p =
      height a * normalizedProfile a z (coord x) := by
  have hr := Real.exp_pos z.1
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hm : Real.exp z.1 • x ∈ ball (0 : Space a.N) (Real.exp z.1) :=
    (unit_mem hr _).mp (by rwa [inv_smul_smul₀ hr.ne'])
  rw [abs_of_nonneg (wave_nonneg z _),wave_pow z _ hm,index,inv_smul_smul₀ hr.ne']
  exact (mul_inv_cancel_left₀ hb.ne' _).symm

theorem start_lifted (hp : 2 < a.p)
    {T : Hilbert a.N →L[ℝ] Hilbert a.N}
    (A : Acts (TfcTf000.rieszKernel a.N a.alpha) T)
    (S : T.toLinearMap.IsSymmetric)
    {e : Space a.N} (he : ‖e‖ = 1) {U : E →L[ℝ] E} (s : Samples a e U)
    {z : Z} (hz : z ∈ lifted a) :
    Good a T U (normalizedProfile a z) ∧
    ∀ h : Hilbert a.N, (∀ᵐ x ∂coreMeasure a.N 1, h.val x = normalizedProfile a z (coord x)) →
      physicalFactor a z = factor a T h := by
  have g : IsGroundState a (wave a.N z) := hz
  have ha := g.isAdmissible
  obtain ⟨b,j⟩ := jump hp ha.q_gt_p
  obtain ⟨h,H⟩ := radial_lift a.N (normalizedProfile a z)
  have f := profile_floor hp hz
  have O : Occupied h := by
    refine ⟨1,‖normalizedProfile a z‖,one_pos,?_⟩
    filter_upwards [H] with x i
    rw [i]
    exact ⟨f _, (le_abs_self _).trans ((normalizedProfile a z).norm_coe_le_norm _)⟩
  have rep : ∀ᵐ x ∂coreMeasure a.N 1, |wave a.N z (Real.exp z.1 • x)|^a.p =
      height a * h.val x := by
    filter_upwards [profile_rep a z b, H] with x i t
    rwa [t]
  obtain ⟨c,d,L,M⟩ := ground_minimum g hp rfl rfl (Real.exp_pos z.1) b j O A
    (Eventually.of_forall fun _ => wave_out z) rep
  have D : physicalFactor a z = factor a T h := L
  refine ⟨⟨f,h,H,c,d,?_,?_⟩,?_⟩
  · exact closed_equation ha he s A f H
      (radial_equation ha.N_pos_real ha.alpha_pos S O c d rfl M f H)
  · exact radial_nonneg ha.N_pos_real ha.alpha_pos rfl S O c d rfl M
  · intro y hy
    have e : y = h := Subtype.ext (Lp.ext ((hy.and H).mono fun _ i => i.1.trans i.2.symm))
    rwa [e]

theorem central {u : Space a.N → ℝ} (g : IsGroundState a u) :
    ∃ v, TranslationEquivalent u v ∧ Spectral079.Compact.Ground a v := by
  obtain ⟨v,h,t,⟨w⟩⟩ := TfcTf000.OriginalSymmetry.original_ground_has_translated_weakRadialWitness g
  have ha := h.isAdmissible
  obtain ⟨K,_,k⟩ := h.isSolution.density_ae_bound ha
  let M := K^(a.p⁻¹)
  have b : ∀ᵐ x ∂volume, v x ≤ M := by
    filter_upwards [k] with x i
    have l : |v x|^a.p ≤ K := (le_abs_self _).trans i
    have d := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (v x)) _) l (inv_nonneg.mpr ha.p_pos.le)
    rw [← Real.rpow_mul (abs_nonneg _),mul_inv_cancel₀ ha.p_pos.ne',Real.rpow_one] at d
    exact (le_abs_self _).trans d
  let f := fun r : ℝ => if r = 0 then M else min (w.radial r) M
  have hf : AntitoneOn f (Ici 0) := by
    intro r hr s _ hrs
    by_cases hr0 : r = 0
    · simp only [f,hr0,ite_true]
      split
      · exact le_rfl
      · exact min_le_right _ _
    · have hr' := lt_of_le_of_ne (mem_Ici.mp hr) (Ne.symm hr0)
      have hs := hr'.trans_le hrs
      simp only [f,ite_eq_right hr0,ite_eq_right hs.ne']
      exact min_le_min (w.antitone hr' hs hrs) le_rfl
  have hN := ha.1
  let : NeZero a.N := ⟨by omega⟩
  refine ⟨v,t,h,f,hf,?_⟩
  filter_upwards [b,w.ae_eq,(volume : Measure (Space a.N)).ae_ne 0] with x i j l
  simp only [f,sub_zero,ite_eq_right (norm_ne_zero_iff.mpr l),← j]
  exact (min_eq_left i).symm

theorem lift_original (hp : 2 < a.p) {e : Space a.N} (he : ‖e‖ = 1)
    {u : Space a.N → ℝ} (g : IsGroundState a u) :
    ∃ z ∈ lifted a, TranslationEquivalent u (wave a.N z) := by
  obtain ⟨v,t,h⟩ := central g
  obtain ⟨z,j,l⟩ := represented hp h he
  exact ⟨z,j,(TfcTf000.translationEquivalent_congr_ae (EventuallyEq.refl _ _) l).mp t⟩

lemma reconstruct (ha : a.IsAdmissible) (hp : 2 < a.p) {x y : Z}
    (f : normalizedProfile a x = normalizedProfile a y)
    (l : physicalFactor a x = physicalFactor a y) : x = y := by
  have b : 0 < height a := (jump hp ha.q_gt_p).1
  have c : 0 < localCost a.p a.q (height a) := by
    have hq := ha.q_pos
    unfold localCost
    positivity
  refine Prod.ext ?_ ?_
  · have hp' := ha.p_pos
    unfold physicalFactor at l
    have t := (div_left_inj₀ (mul_pos hp' c).ne').mp l
    have d := (mul_left_inj' (sq_pos_of_pos b).ne').mp t
    exact Real.exp_injective ((Real.rpow_left_inj (Real.exp_pos _).le (Real.exp_pos _).le
      ha.alpha_pos.ne').mp d)
  · apply ContinuousMap.ext
    intro r
    have u := DFunLike.congr_fun f r
    simp only [normalizedProfile, ContinuousMap.smul_apply,smul_eq_mul,expo_apply] at u
    have v := (mul_right_inj' (inv_pos.mpr b).ne').mp u
    exact (mul_right_inj' ha.p_pos.ne').mp (Real.exp_injective v)

theorem reduction (hp : 2 < a.p)
    (uniq : ∀ (e : Space a.N) (T : Hilbert a.N →L[ℝ] Hilbert a.N) (U : E →L[ℝ] E),
      ‖e‖ = 1 → Acts (TfcTf000.rieszKernel a.N a.alpha) T →
      T.toLinearMap.IsSymmetric → IsCompactOperator T → Samples a e U → IsCompactOperator U →
      ∀ f g, Good a T U f → Good a T U g → f = g)
    {u v : Space a.N → ℝ} (g : IsGroundState a u) (j : IsGroundState a v) :
    TranslationEquivalent u v := by
  have ha := g.isAdmissible
  have hN := ha.1
  let : NeZero a.N := ⟨by omega⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  obtain ⟨U,s⟩ := exists_T ha he
  obtain ⟨T,S,C,A⟩ := Spectral079.actual_riesz hN ha.alpha_pos ha.alpha_lt_N 1
  obtain ⟨x,hx,tx⟩ := lift_original hp he g
  obtain ⟨y,hy,ty⟩ := lift_original hp he j
  obtain ⟨X,P⟩ := start_lifted hp A S he s hx
  obtain ⟨Y,Q⟩ := start_lifted hp A S he s hy
  have E := uniq e T U he A S C s (compact_T ha he s) _ _ X Y
  obtain ⟨h,H⟩ := radial_lift a.N (normalizedProfile a x)
  have J := P h H
  rw [E] at H
  have W := reconstruct ha hp E (J.trans (Q h H).symm)
  rw [W] at tx
  exact tx.trans ty.symm

end Physical
end Variational
end

noncomputable section
open Filter Metric Set Topology
namespace Continue

abbrev T := Set.Icc (0 : ℝ) 1

section General
variable {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]

def Branch (Good : P → E → Prop) (t : P) (z : E) : Prop :=
  (∀ U ∈ 𝓝 z, ∀ᶠ s in 𝓝 t, ∃ x ∈ U, Good s x) ∧
    ∃ U ∈ 𝓝 z, ∀ᶠ s in 𝓝 t, ∀ x ∈ U, ∀ y ∈ U, Good s x → Good s y → x = y

theorem topological [T2Space P] [PreconnectedSpace P] [T2Space E]
    {Good : P → E → Prop} (K : IsCompact {w : P × E | Good w.1 w.2})
    (B : ∀ t z, Good t z → Branch Good t z)
    (b : P) (anchor : ∀ x y, Good b x → Good b y → x = y) :
    ∀ t x y, Good t x → Good t y → x = y := by
  let A : Set P := {t | ∃ x y, Good t x ∧ Good t y ∧ x ≠ y}
  have O : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨x, y, X, Y, e⟩
    obtain ⟨U, V, u, v, h⟩ := t2_separation_nhds e
    filter_upwards [(B t x X).1 U u, (B t y Y).1 V v] with s i j
    obtain ⟨a, ha, p⟩ := i
    obtain ⟨c, hc, q⟩ := j
    exact ⟨a, c, p, q, fun d => Set.disjoint_left.mp h ha (d.symm ▸ hc)⟩
  let Γ := {w : P × E | Good w.1 w.2}
  let : CompactSpace Γ := isCompact_iff_compactSpace.mp K
  let p (x : Γ) := x.val.1
  let v (x : Γ) := x.val.2
  have g (x : Γ) : Good (p x) (v x) := x.property
  have cp : Continuous p := continuous_fst.comp continuous_subtype_val
  have cv : Continuous v := continuous_snd.comp continuous_subtype_val
  let D : Set (Γ × Γ) := {q | p q.1 = p q.2 ∧ v q.1 ≠ v q.2}
  have C : IsClosed D := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro q h
    by_cases a : p q.1 = p q.2
    · have e : v q.1 = v q.2 := by_contradiction fun k => h ⟨a, k⟩
      obtain ⟨U, u, H⟩ := (B _ _ (g q.1)).2
      have u' : U ∈ 𝓝 (v q.2) := e ▸ u
      filter_upwards [((cp.comp continuous_fst).tendsto q).eventually H,
        (cv.comp continuous_fst).tendsto q u, (cv.comp continuous_snd).tendsto q u']
        with r f i j
      rintro ⟨E, N⟩
      exact N (f _ i _ j (g r.1) (show Good (p r.1) (v r.2) from E.symm ▸ g r.2))
    · filter_upwards [(isOpen_ne_fun (cp.comp continuous_fst)
        (cp.comp continuous_snd)).mem_nhds a] with r d
      exact fun h => d h.1
  have J : (p ∘ Prod.fst) '' D = A := by
    ext t
    constructor
    · rintro ⟨q, ⟨h, e⟩, rfl⟩
      exact ⟨_, _, g q.1, show Good (p q.1) (v q.2) from h.symm ▸ g q.2, e⟩
    · rintro ⟨x, y, X, Y, e⟩
      exact ⟨(⟨(t,x), X⟩, ⟨(t,y), Y⟩), ⟨rfl, e⟩, rfl⟩
  have F : IsClosed A := J ▸ (C.isCompact.image (cp.comp continuous_fst)).isClosed
  intro t x y X Y
  by_contra n
  have H : IsClopen A := ⟨F, O⟩
  have h : b ∈ A := H.eq_univ ⟨t, x, y, X, Y, n⟩ ▸ mem_univ b
  obtain ⟨u, w, i, j, k⟩ := h
  exact k (anchor u w i j)

end General

section Banach
variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

def Small (G : P → E → E) (t : P) (z : E) (L : E →L[ℝ] E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p : P × E × E in 𝓝 (t,z,z),
    ‖G p.1 p.2.1 - G p.1 p.2.2 - L (p.2.1 - p.2.2)‖ ≤ ε * ‖p.2.1 - p.2.2‖

variable {G : P → E → E} {t : P} {z : E}

theorem small_of_C1 {D : P → E → E →L[ℝ] E}
    (H : ∀ᶠ p : P × E in 𝓝 (t,z), HasFDerivAt (G p.1) (D p.1 p.2) p.2)
    (C : ContinuousAt (fun p : P × E => D p.1 p.2) (t,z)) :
    Small G t z (D t z) := by
  intro ε e
  have A := H.and (C.eventually (ball_mem_nhds (D t z) e))
  rw [nhds_prod_eq] at A
  obtain ⟨U, u, V, v, i⟩ := mem_prod_iff.mp A
  obtain ⟨δ, hδ, a⟩ := Metric.mem_nhds_iff.mp v
  rw [nhds_prod_eq, nhds_prod_eq]
  refine mem_prod_iff.mpr ⟨U, u, _, prod_mem_prod (ball_mem_nhds z hδ) (ball_mem_nhds z hδ), ?_⟩
  rintro ⟨s, x, y⟩ ⟨hs, hx, hy⟩
  let L := D t z
  have A (r : E) (hr : r ∈ ball z δ) :
      HasFDerivAt (G s) (D s r) r ∧ ‖D s r - L‖ ≤ ε := by
    obtain ⟨q, k⟩ := i (show (s,r) ∈ U ×ˢ V from ⟨hs, a hr⟩)
    exact ⟨q, by rw [← dist_eq_norm]; exact (show dist (D s r) L < ε from k).le⟩
  have B := (convex_ball z δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := G s - ⇑L) (f' := fun r => D s r - L)
    (fun r hr => ((A r hr).1.sub L.hasFDerivAt).hasFDerivWithinAt)
    (fun r hr => (A r hr).2) hy hx
  change ‖G s x - G s y - L (x-y)‖ ≤ ε * ‖x-y‖
  rw [map_sub, sub_sub_sub_comm]
  exact B

variable [CompleteSpace E]

theorem branch {Good : P → E → Prop} {L : E →L[ℝ] E}
    (Z : ∀ s x, Good s x → G s x = 0) (h : Good t z)
    (W : ∀ᶠ p : P × E in 𝓝 (t,z), G p.1 p.2 = 0 → Good p.1 p.2)
    (C : ContinuousAt (fun s => G s z) t)
    (B : Function.Bijective L) (R : Small G t z L) :
    Branch Good t z := by
  let D := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr B.1) (LinearMap.range_eq_top.mpr B.2)
  let J := D.symm.toContinuousLinearMap
  let F (s : P) (x : E) := J (L x - G s x)
  have fixed (s x) : F s x = x ↔ G s x = 0 := by
    change D.symm (D x - G s x) = x ↔ G s x = 0
    rw [D.symm_apply_eq, sub_eq_self]
  let M := ‖J‖ + 1
  have m : 0 < M := by unfold M; positivity
  have a := R ((1/2)/M) (by positivity)
  rw [nhds_prod_eq, nhds_prod_eq] at a
  obtain ⟨U, u, V, v, i⟩ := mem_prod_iff.mp a
  obtain ⟨X, x, Y, y, j⟩ := mem_prod_iff.mp v
  let Q := X ∩ Y
  have q : Q ∈ 𝓝 z := inter_mem x y
  have H : ∀ᶠ s in 𝓝 t, ∀ x ∈ Q, ∀ y ∈ Q,
      dist (F s x) (F s y) ≤ 1/2 * dist x y := by
    filter_upwards [u] with s hs x hx y hy
    have E : ‖G s x - G s y - L (x-y)‖ ≤ ((1/2)/M)*‖x-y‖ :=
      i (show (s,x,y) ∈ U ×ˢ V from ⟨hs, j ⟨hx.1, hy.2⟩⟩)
    unfold F
    rw [dist_eq_norm, dist_eq_norm, ← map_sub,
      show L x - G s x - (L y - G s y) = -(G s x - G s y - L (x-y)) by rw [map_sub]; abel]
    apply (J.le_opNorm _).trans
    rw [norm_neg]
    refine (mul_le_mul (show ‖J‖ ≤ M from le_add_of_nonneg_right zero_le_one)
      E (norm_nonneg _) m.le).trans_eq ?_
    rw [← mul_assoc, mul_div_cancel₀ _ m.ne']
  constructor
  · intro O o
    rw [nhds_prod_eq] at W
    obtain ⟨A, l, B, k, w⟩ := mem_prod_iff.mp W
    obtain ⟨r, p, b⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem o (inter_mem k q))
    have c : ContinuousAt (fun s => F s z) t :=
      J.continuous.continuousAt.comp (continuousAt_const.sub C)
    have f := c.preimage_mem_nhds (ball_mem_nhds _ (half_pos p))
    rw [(fixed t z).mpr (Z t z h)] at f
    filter_upwards [l, H, f] with s hs g e
    let S := closedBall z r
    have G' (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) :=
      g x (b hx).2.2 y (b hy).2.2
    have mZ : z ∈ S := mem_closedBall_self p.le
    have M : MapsTo (F s) S S := by
      intro x hx
      change dist (F s x) z ≤ r
      change dist x z ≤ r at hx
      change dist (F s z) z < r/2 at e
      linarith only [hx, e, G' x hx z mZ, dist_triangle (F s x) (F s z) z]
    have K : ContractingWith (⟨1/2, by norm_num⟩ : NNReal) (M.restrict (F s) S S) :=
      ⟨by exact_mod_cast (one_half_lt_one (α := ℝ)),
        LipschitzWith.of_dist_le_mul fun x y => G' _ x.property _ y.property⟩
    obtain ⟨x, hx, hf, _⟩ := K.exists_fixedPoint' isClosed_closedBall.isComplete M mZ (edist_ne_top _ _)
    exact ⟨x, (b hx).1, w (show (s,x) ∈ A ×ˢ B from ⟨hs, (b hx).2.1⟩) ((fixed s x).mp hf)⟩
  refine ⟨Q, q, ?_⟩
  filter_upwards [H] with s g x hx y hy a b
  have k := g x hx y hy
  rw [(fixed s x).mpr (Z s x a), (fixed s y).mpr (Z s y b)] at k
  exact dist_le_zero.mp (by linarith)

end Banach

theorem unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Good : T → E → Prop} (G : T → E → E)
    (K : IsCompact {p : T × E | Good p.1 p.2})
    (Z : ∀ t z, Good t z → G t z = 0)
    (W : ∀ t z, Good t z → ∀ᶠ p : T × E in 𝓝 (t,z), G p.1 p.2 = 0 → Good p.1 p.2)
    (C : ∀ t z, Good t z → ContinuousAt (fun s => G s z) t)
    (R : ∀ t z, Good t z → ∃ L : E →L[ℝ] E, Function.Bijective L ∧ Small G t z L)
    (anchor : ∀ x y, Good 1 x → Good 1 y → x = y) :
    ∀ t x y, Good t x → Good t y → x = y := by
  apply topological K _ 1 anchor
  intro t z h
  obtain ⟨L, b, a⟩ := R t z h
  exact branch Z h (W t z h) (C t z h) b a

end Continue
end

noncomputable section
open Filter Metric Set Topology
namespace Continue
section
variable {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]
theorem topological_end [T2Space P] [PreconnectedSpace P] [T2Space E]
    {Good : P → E → Prop} (K : IsCompact {w : P × E | Good w.1 w.2})
    (b : P)
    (B : ∀ t z, Good t z →
      (t ≠ b → ∀ U ∈ 𝓝 z, ∀ᶠ s in 𝓝 t, ∃ x ∈ U, Good s x) ∧
      ∃ U ∈ 𝓝 z, ∀ᶠ s in 𝓝 t, ∀ x ∈ U, ∀ y ∈ U, Good s x → Good s y → x = y)
    (anchor : ∀ x y, Good b x → Good b y → x = y) :
    ∀ t x y, Good t x → Good t y → x = y := by
  let A : Set P := {t | ∃ x y, Good t x ∧ Good t y ∧ x ≠ y}
  have O : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨x, y, X, Y, e⟩
    have ne : t ≠ b := by rintro rfl; exact e (anchor x y X Y)
    obtain ⟨U, V, u, v, h⟩ := t2_separation_nhds e
    filter_upwards [(B t x X).1 ne U u, (B t y Y).1 ne V v] with s i j
    obtain ⟨a, ha, p⟩ := i
    obtain ⟨c, hc, q⟩ := j
    exact ⟨a, c, p, q, fun d => Set.disjoint_left.mp h ha (d.symm ▸ hc)⟩
  let Γ := {w : P × E | Good w.1 w.2}
  let : CompactSpace Γ := isCompact_iff_compactSpace.mp K
  let p (x : Γ) := x.val.1
  let v (x : Γ) := x.val.2
  have g (x : Γ) : Good (p x) (v x) := x.property
  have cp : Continuous p := continuous_fst.comp continuous_subtype_val
  have cv : Continuous v := continuous_snd.comp continuous_subtype_val
  let D : Set (Γ × Γ) := {q | p q.1 = p q.2 ∧ v q.1 ≠ v q.2}
  have C : IsClosed D := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro q h
    by_cases a : p q.1 = p q.2
    · have e : v q.1 = v q.2 := by_contradiction fun k => h ⟨a, k⟩
      obtain ⟨U, u, H⟩ := (B _ _ (g q.1)).2
      have u' : U ∈ 𝓝 (v q.2) := e ▸ u
      filter_upwards [((cp.comp continuous_fst).tendsto q).eventually H,
        (cv.comp continuous_fst).tendsto q u, (cv.comp continuous_snd).tendsto q u']
        with r f i j
      rintro ⟨E, N⟩
      exact N (f _ i _ j (g r.1) (show Good (p r.1) (v r.2) from E.symm ▸ g r.2))
    · filter_upwards [(isOpen_ne_fun (cp.comp continuous_fst)
        (cp.comp continuous_snd)).mem_nhds a] with r d
      exact fun h => d h.1
  have J : (p ∘ Prod.fst) '' D = A := by
    ext t
    constructor
    · rintro ⟨q, ⟨h, e⟩, rfl⟩
      exact ⟨_, _, g q.1, show Good (p q.1) (v q.2) from h.symm ▸ g q.2, e⟩
    · rintro ⟨x, y, X, Y, e⟩
      exact ⟨(⟨(t,x), X⟩, ⟨(t,y), Y⟩), ⟨rfl, e⟩, rfl⟩
  have F : IsClosed A := J ▸ (C.isCompact.image (cp.comp continuous_fst)).isClosed
  intro t x y X Y
  by_contra n
  have H : IsClopen A := ⟨F, O⟩
  have h : b ∈ A := H.eq_univ ⟨t, x, y, X, Y, n⟩ ▸ mem_univ b
  obtain ⟨u, w, i, j, k⟩ := h
  exact k (anchor u w i j)

end
theorem unique_end {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Good : T → E → Prop} (G : T → E → E)
    (K : IsCompact {p : T × E | Good p.1 p.2})
    (Z : ∀ t z, Good t z → G t z = 0)
    (W : ∀ t z, Good t z → t ≠ 1 → ∀ᶠ p : T × E in 𝓝 (t,z), G p.1 p.2 = 0 → Good p.1 p.2)
    (C : ∀ t z, Good t z → ContinuousAt (fun s => G s z) t)
    (R : ∀ t z, Good t z → ∃ L : E →L[ℝ] E, Function.Bijective L ∧ Small G t z L)
    (anchor : ∀ x y, Good 1 x → Good 1 y → x = y) :
    ∀ t x y, Good t x → Good t y → x = y := by
  apply topological_end K 1 _ anchor
  intro t z h
  obtain ⟨L, b, a⟩ := R t z h
  refine ⟨fun ne => (branch Z h (W t z h ne) (C t z h) b a).1,?_⟩
  let Sol (s : T) (v : E) := G s v = 0
  have H : Branch Sol t z := branch (G:=G) (fun _ _ h => h) (Z _ _ h)
    (Eventually.of_forall fun _ e => e) (C t z h) b a
  obtain ⟨U,hU,w⟩ := H.2
  refine ⟨U,hU,?_⟩
  filter_upwards [w] with s hs x hx y hy p q
  exact hs x hx y hy (Z _ _ p) (Z _ _ q)

end Continue
end

noncomputable section
open Spectral079.Chart Filter Topology
namespace ContactSecant

variable {P : Type*} [TopologicalSpace P] {m n : P → ℝ} {t : P} {h : E}

private abbrev Good (X : Type) := {p : ℝ × ℝ × X // p.1 ≠ p.2.1}

private lemma composeAt {X : Type} [TopologicalSpace X]
    (hm : ContinuousAt m t) (hn : ContinuousAt n t) (hne : m t ≠ n t)
    (g : ℝ → ℝ → X → E) (x : X)
    (hg : Continuous (fun p : Good X × Segment => g p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2)) :
    ContinuousAt (fun p : P × X => g (m p.1) (n p.1) p.2) (t,x) := by
  let D : Set (ℝ × ℝ × X) := {p | p.1 ≠ p.2.1}
  let G := fun p : ℝ × ℝ × X => g p.1 p.2.1 p.2.2
  have op : IsOpen D := isOpen_ne_fun continuous_fst continuous_snd.fst
  have hc : ContinuousOn G D := continuousOn_iff_continuous_domRestrict.mpr
    (⟨_, hg⟩ : C(Good X × Segment, ℝ)).curry.continuous
  have hh : ContinuousAt G (m t,n t,x) := hc.continuousAt (op.mem_nhds hne)
  exact hh.comp (f := fun p : P × X => (m p.1,n p.1,p.2)) (x := (t,x))
    ((hm.comp (x := (t,x)) (f := Prod.fst) continuousAt_fst).prodMk
      ((hn.comp (x := (t,x)) (f := Prod.fst) continuousAt_fst).prodMk continuousAt_snd))

private def Regular (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {a b s : X → ℝ},
    Continuous a → Continuous b → Continuous s → (∀ p, a p ≠ b p) →
    Continuous (fun p => f (a p) (b p) (clip (s p)))

private lemma power_cont {X : Type} [TopologicalSpace X] {s a : X → ℝ}
    (hs : Continuous s) (ha : Continuous a) :
    Continuous fun p => clip (s p) ^ (a p) :=
  (continuous_const.max hs).rpow ha (fun _ => Or.inl
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)).ne')

private lemma regH : Regular H := by
  intro X _ a b s ha hb hs hab
  exact (((hb.sub continuous_const).mul (power_cont hs ha)).add
    ((continuous_const.sub ha).mul (power_cont hs hb))).div (hb.sub ha)
      (fun p => sub_ne_zero.mpr (hab p).symm)

private lemma regF : Regular F := by
  intro X _ a b s ha hb hs hab
  exact (((ha.mul (hb.sub continuous_const)).mul (power_cont hs (ha.sub continuous_const))).add
    ((hb.mul (continuous_const.sub ha)).mul (power_cont hs (hb.sub continuous_const)))).div
      (hb.sub ha) (fun p => sub_ne_zero.mpr (hab p).symm)

private lemma regL : Regular ell := by
  intro X _ a b s ha hb hs hab
  exact ((((ha.sub continuous_const).mul ha).mul (hb.sub continuous_const) |>.mul
      (power_cont hs ((ha.sub continuous_const).sub continuous_const))).add
    (((hb.sub continuous_const).mul hb).mul (continuous_const.sub ha) |>.mul
      (power_cont hs ((hb.sub continuous_const).sub continuous_const)))).div
        (hb.sub ha) (fun p => sub_ne_zero.mpr (hab p).symm)

lemma continuousAt_makeH (hm : ContinuousAt m t) (hn : ContinuousAt n t)
    (hne : m t ≠ n t) (h : E) :
    ContinuousAt (fun p : P × E => makeH (m p.1) (n p.1) p.2) (t,h) := by
  apply composeAt hm hn hne makeH h
  change Continuous (fun p : Good E × Segment =>
    H p.1.1.1 p.1.1.2.1 (clip (p.1.1.2.2 p.2)))
  exact regH (by fun_prop) (by fun_prop) (by fun_prop) (fun p => p.1.2)

lemma continuousAt_makeF (hm : ContinuousAt m t) (hn : ContinuousAt n t)
    (hne : m t ≠ n t) (h : E) :
    ContinuousAt (fun p : P × E => makeF (m p.1) (n p.1) p.2) (t,h) := by
  apply composeAt hm hn hne makeF h
  change Continuous (fun p : Good E × Segment =>
    F p.1.1.1 p.1.1.2.1 (clip (p.1.1.2.2 p.2)))
  exact regF (by fun_prop) (by fun_prop) (by fun_prop) (fun p => p.1.2)

lemma continuousAt_makeL (hm : ContinuousAt m t) (hn : ContinuousAt n t)
    (hne : m t ≠ n t) (h : E) :
    ContinuousAt (fun p : P × E => makeL (m p.1) (n p.1) p.2) (t,h) := by
  apply composeAt hm hn hne makeL h
  change Continuous (fun p : Good E × Segment =>
    ell p.1.1.1 p.1.1.2.1 (clip (p.1.1.2.2 p.2)))
  exact regL (by fun_prop) (by fun_prop) (by fun_prop) (fun p => p.1.2)

private lemma averageAt (hm : ContinuousAt m t) (hn : ContinuousAt n t)
    (hne : m t ≠ n t) {f : ℝ → ℝ → ℝ → ℝ}
    (cf : ∀ a b, Continuous fun s => f a b (clip s)) (rf : Regular f) (x y : E) :
    ContinuousAt (fun p : P × E × E =>
      secant (f (m p.1) (n p.1)) (cf (m p.1) (n p.1)) p.2.2 p.2.1) (t,x,y) := by
  apply composeAt hm hn hne (fun a b z => secant (f a b) (cf a b) z.2 z.1) (x,y)
  let A (p : Good (E × E) × Segment) := p.1.1.2.2.1 p.2
  let B (p : Good (E × E) × Segment) := p.1.1.2.2.2 p.2
  change Continuous fun p : Good (E × E) × Segment =>
    average (f p.1.1.1 p.1.1.2.1) (B p) (A p)
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p : Good (E × E) × Segment => fun u =>
      f p.1.1.1 p.1.1.2.1 (clip (B p + u*(A p-B p)))) ?_ 0 1
  change Continuous fun p : (Good (E × E) × Segment) × ℝ =>
    f p.1.1.1.1 p.1.1.1.2.1 (clip (B p.1 + p.2*(A p.1-B p.1)))
  exact rf (by fun_prop) (by fun_prop) (by unfold A B; fun_prop) (fun p => p.1.1.2)

lemma average_sub_half {G f : ℝ → ℝ} (hf : Continuous fun s => f (clip s))
    (hd : ∀ s, 0 < s → HasDerivAt G (f s) s)
    {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
    G y - G x = average f x y * (y-x) := by
  let a (t : ℝ) := x + t*(y-x)
  have ha (t : ℝ) : HasDerivAt a (y-x) t := by
    simpa [a] using (((hasDerivAt_id' t).mul_const (y-x)).const_add x)
  have d : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (G ∘ a) (f (clip (a t))*(y-x)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have he : 1/2 ≤ a t := by
      dsimp [a]
      nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hy),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx)]
    rw [clip, max_eq_right he]
    exact (hd _ ((by norm_num : (0:ℝ) < 1/2).trans_le he)).comp t (ha t)
  have c : Continuous (fun t => f (clip (a t))*(y-x)) :=
    (hf.comp (continuous_iff_continuousAt.mpr (fun t => (ha t).continuousAt))).mul continuous_const
  rw [average, ← intervalIntegral.integral_mul_const]
  simpa [a] using (intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable _ _)).symm

lemma eventually_half (hh : ∀ r, 1 ≤ h r) :
    ∀ᶠ x in 𝓝 h, ∀ r, 1/2 ≤ x r := by
  filter_upwards [Metric.ball_mem_nhds h (by norm_num : (0 : ℝ) < 1/2)] with x hx r
  have d := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := x) (g := h) r)
    (Metric.mem_ball.mp hx)
  rw [Real.dist_eq, abs_lt] at d
  linarith only [hh r, d.1]

theorem parametric (hm : ContinuousAt m t) (hn : ContinuousAt n t)
    (hne : m t ≠ n t) (hh : ∀ r, 1 ≤ h r) :
    ∃ C K : P × E × E → E,
      ContinuousAt C (t,h,h) ∧ ContinuousAt K (t,h,h) ∧
      C (t,h,h) = makeF (m t) (n t) h ∧ K (t,h,h) = makeL (m t) (n t) h ∧
      ∀ᶠ p in 𝓝 (t,h,h),
        makeH (m p.1) (n p.1) p.2.1 - makeH (m p.1) (n p.1) p.2.2 =
          C p * (p.2.1 - p.2.2) ∧
        makeF (m p.1) (n p.1) p.2.1 - makeF (m p.1) (n p.1) p.2.2 =
          K p * (p.2.1 - p.2.2) := by
  refine ⟨_, _, averageAt hm hn hne contF regF h h, averageAt hm hn hne contL regL h h,
    ContinuousMap.ext (fun r => average_same _ _),
    ContinuousMap.ext (fun r => average_same _ _), ?_⟩
  have cx : Tendsto (fun p : P × E × E => p.2.1) (𝓝 (t,h,h)) (𝓝 h) :=
    continuous_snd.fst.tendsto _
  have cy : Tendsto (fun p : P × E × E => p.2.2) (𝓝 (t,h,h)) (𝓝 h) :=
    continuous_snd.snd.tendsto _
  filter_upwards [cx.eventually (eventually_half hh), cy.eventually (eventually_half hh)]
    with p hx hy
  constructor
  · ext r
    change H _ _ (clip (p.2.1 r)) - H _ _ (clip (p.2.2 r)) = _
    rw [clip, clip, max_eq_right (hx r), max_eq_right (hy r)]
    exact average_sub_half (contF _ _) (fun _ => derivH _ _) (hy r) (hx r)
  · ext r
    change F _ _ (clip (p.2.1 r)) - F _ _ (clip (p.2.2 r)) = _
    rw [clip, clip, max_eq_right (hx r), max_eq_right (hy r)]
    exact average_sub_half (contL _ _) (fun _ => derivF _ _) (hy r) (hx r)

end ContactSecant
end

noncomputable section
open Spectral079.Chart TF079Planar ContactShell Filter Topology
namespace Contact.Mesh

structure Panel (F : Type*) where
  d : ℕ
  k : ℕ
  x : Fin d → Segment
  inc : StrictMono x
  q : Vals k
  a : Vals k
  hq : ∀ j, 0 ≤ q j
  hp : 0 < q 0
  hl : ∀ j, q j < 1
  hs : ∀ j, j ≠ 0 → q j < q 0
  ha : ∀ j, 0 ≤ a j
  h0 : 0 < a 0
  diag : Fin d → ℝ
  B : ℝ → Form (Fin d → ℝ)
  block_eq : ∀ y z, block q a diag y z = B 0 y z
  cont : Continuous fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) => B p.1 p.2.1 p.2.2
  symm : ∀ t y z, B t y z = B t z y
  neg : ∃ u, ∀ t ∈ Set.Icc (0:ℝ) 1, B t u u < 0
  plane : ∃ φ : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ z, φ z = 0 → 0 ≤ B 1 z z
  lift : (Fin d → ℝ) → F
  inj : Function.Injective lift

namespace Panel
variable {F : Type*}

def row (p : Panel F) (y : Fin p.d → ℝ) (i : Fin p.d) : ℝ :=
  p.diag i * y i - ∑ j : Fin p.d, coef p.q p.a i.castSucc j.castSucc * y j

lemma apply_row (p : Panel F) (y z : Fin p.d → ℝ) : p.B 0 y z = column (p.row y) z :=
  (p.block_eq y z).symm

lemma index (p : Panel F)
    (hi : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ y, Null (p.B t) y → y = 0) :
    IndexOne (p.B 0) := by
  obtain ⟨u,hu⟩ := p.neg
  obtain ⟨φ,hφ⟩ := p.plane
  apply transfer p.B u p.cont p.symm hu hi
  have neg := hu 1 (Set.right_mem_Icc.mpr zero_le_one)
  have idx := (RankOne.tangent (p.symm 1) hφ ⟨u,neg⟩).1
  intro z hz
  by_contra! hn
  obtain ⟨a,b,ab,zero⟩ := null_of_split (p.symm 1) idx neg.le hn.le hz
  have e := zero u
  have f := zero z
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,p.symm 1 z u,hz,mul_zero,zero_add,add_zero] at e f
  exact ab.elim (fun h => mul_ne_zero h neg.ne e) (fun h => mul_ne_zero h hn.ne f)

lemma solve_face (p : Panel F) (hi : ∀ y, Null (p.B 0) y → y = 0) :
    ∃ u, ∀ z, p.B 0 u z = face p.q p.a z :=
  solveForm (p.B 0) hi
    (column fun i : Fin p.d => coef p.q p.a i.castSucc (Fin.last p.d))

def grid (p : Panel F) {m : ℝ} {h : E} (hm : m < 1) (ha : StrictAnti h)
    (hf : ∀ r, 1 ≤ h r) (hi : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ y, Null (p.B t) y → y = 0)
    (u : Fin p.d → ℝ) (hu : ∀ z, p.B 0 u z = face p.q p.a z) : ContactShell.Grid :=
  let w := grid_weights hm (ha.comp_strictMono p.inc) (fun i => hf (p.x i))
  { d := p.d
    k := p.k
    q := p.q
    a := p.a
    D := p.diag
    u := u
    X := fun i => h (p.x i) ^ (m-1)
    B := p.B 0
    hq := p.hq
    hp := p.hp
    hl := p.hl
    hs := p.hs
    ha := p.ha
    h0 := p.h0
    hi := p.index hi
    hinv := hi 0 (Set.left_mem_Icc.mpr zero_le_one)
    hB := p.block_eq
    symm := p.symm 0
    hu := hu
    hX := w.1
    P := w.2.1
    U := w.2.2 }

end Panel

structure Gallery {F : Type*} [NormedAddCommGroup F] (T : E →L[ℝ] E) (D : E) (A : F → F) where
  panel : ℕ → Panel F
  K : ℝ
  hK : 0 ≤ K
  δ : ℕ → ℝ
  decay : Tendsto δ atTop (𝓝 0)
  bound : ∀ i y, |face (panel i).q (panel i).a y| ≤ K * ‖(panel i).lift y‖
  estimate : ∀ i t, t ∈ Set.Icc (0:ℝ) 1 → ∀ y f,
    (∀ z, (panel i).B t y z = column f z) →
    ‖A ((panel i).lift y)‖ ≤ ‖f‖ + δ i * ‖(panel i).lift y‖
  test : ∀ v : E, ∃ y : ∀ i, Fin (panel i).d → ℝ,
    Tendsto (fun i => ‖(fun j => (D*v - T v) ((panel i).x j)) - (panel i).row (y i)‖)
      atTop (𝓝 0) ∧
    Tendsto (fun i => face (panel i).q (panel i).a (y i)) atTop (𝓝 (T v 1))

namespace Gallery
variable {F : Type*} [NormedAddCommGroup F] {A : F → F}
variable {T : E →L[ℝ] E} {D h : E} {M m : ℝ} (g : Gallery T D A)

lemma nonsingular (hM : 0 ≤ M) (lower : ∀ v : F, ‖v‖ ≤ M * ‖A v‖)
    (i : ℕ) (small : M * g.δ i ≤ 1/2) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∀ y, Null ((g.panel i).B t) y → y = 0 := by
  have kill (y) (hy : Null ((g.panel i).B t) y) : (g.panel i).lift y = 0 := by
    have e := g.estimate i t ht y 0 (fun z => by rw [hy z]; simp [column])
    rw [norm_zero,zero_add] at e
    have p := (lower _).trans (mul_le_mul_of_nonneg_left e hM)
    have q := mul_le_mul_of_nonneg_right small (norm_nonneg ((g.panel i).lift y))
    apply norm_eq_zero.mp
    linarith only [p,q,norm_nonneg ((g.panel i).lift y)]
  intro y hy
  apply (g.panel i).inj
  exact (kill y hy).trans (kill 0 (fun z => by rw [map_zero]; rfl)).symm

include g

theorem approximation (hm : m < 1) (ha : StrictAnti h) (hf : ∀ r, 1 ≤ h r)
    (hM : 0 ≤ M) (lower : ∀ v : F, ‖v‖ ≤ M * ‖A v‖) :
    Approximation T D h m := by
  have lim : Tendsto (fun i => M * g.δ i) atTop (𝓝 0) := by
    simpa using g.decay.const_mul M
  obtain ⟨a,sa⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  let P (i : ℕ) := g.panel (i+a)
  have sm (i : ℕ) : M * g.δ (i+a) ≤ 1/2 := (sa (i+a) (Nat.le_add_left _ _)).le
  have inv (i : ℕ) : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ y, Null ((P i).B t) y → y = 0 :=
    g.nonsingular hM lower (i+a) (sm i)
  have z := Set.left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  choose u hu using fun i : ℕ => (P i).solve_face (inv i 0 z)
  let G (i : ℕ) := (P i).grid hm ha hf (inv i) (u i) (hu i)
  refine ⟨G,fun i => (P i).x,2*M*g.K,Eventually.of_forall ?_,fun _ _ => rfl,?_⟩
  · intro i
    exact (G i).stable_lift A (P i).lift M g.K (g.δ (i+a))
      hM g.hK (sm i) lower (g.bound (i+a)) (g.estimate (i+a) 0 z)
  intro v
  obtain ⟨y,hy,hb⟩ := g.test v
  let f (i : ℕ) := fun j => (D*v-T v) ((P i).x j)
  refine ⟨fun i => y (i+a), fun i => f i - (P i).row (y (i+a)), Eventually.of_forall ?_,
    hy.comp (tendsto_add_atTop_nat a),hb.comp (tendsto_add_atTop_nat a)⟩
  intro i z
  change (P i).B 0 (y (i+a)) z = column (f i - (f i - (P i).row (y (i+a)))) z
  rw [sub_sub_cancel]
  exact (P i).apply_row _ _

omit g in
theorem of_equiv (g : Gallery T D (fun v : E => D*v-T v)) (hm : m < 1) (ha : StrictAnti h) (hf : ∀ r, 1 ≤ h r)
    (B : E ≃L[ℝ] E) (act : ∀ x, B x = D*x-T x) :
    Approximation T D h m := by
  apply g.approximation hm ha hf (norm_nonneg B.symm.toContinuousLinearMap)
  intro v
  rw [← act v]
  simpa using B.symm.toContinuousLinearMap.le_opNorm (B v)

end Gallery

variable {T : E →L[ℝ] E} {D h : E} {M m : ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Extension (T : E →L[ℝ] E) (D : E) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] where
  e : E →ₗᵢ[ℝ] F
  J : F →L[ℝ] E
  agree : ∀ v, J (e v) = T v
  mul : F →ₗ[ℝ] F
  act : ∀ v, mul (e v) = e (D*v)
  inv : E →L[ℝ] E
  inverse : ∀ v, D * inv v = v
  c : ℝ
  nonneg : 0 ≤ c
  lower : ∀ z, ‖z‖ ≤ c * ‖mul z‖

namespace Extension
variable (S : Extension T D F)

def A (z : F) := S.mul z - S.e (S.J z)

def bound (M : ℝ) := (1 + M * ‖S.J‖) * S.c

lemma bound_nonneg (hM : 0 ≤ M) : 0 ≤ S.bound M :=
  mul_nonneg (add_nonneg zero_le_one (mul_nonneg hM (norm_nonneg S.J))) S.nonneg

theorem estimate (hM : 0 ≤ M) (lower : ∀ v : E, ‖v‖ ≤ M * ‖D*v - T v‖) (z : F) :
    ‖z‖ ≤ S.bound M * ‖S.A z‖ := by
  let u := S.inv (S.J z)
  have hu : D*u = S.J z := S.inverse _
  have h₁ : S.mul (z - S.e u) = S.A z := by
    rw [map_sub,S.act,hu]; rfl
  have h₂ : S.J (z - S.e u) = D*u - T u := by rw [map_sub,S.agree,hu]
  have hz := S.lower (z - S.e u)
  rw [h₁] at hz
  have hv := lower u
  rw [← h₂] at hv
  have tri := norm_add_le (z-S.e u) (S.e u)
  rw [sub_add_cancel,S.e.norm_map] at tri
  calc
    ‖z‖ ≤ (1 + M * ‖S.J‖) * ‖z-S.e u‖ := by
      linarith only [tri,hv,mul_le_mul_of_nonneg_left (S.J.le_opNorm (z-S.e u)) hM]
    _ ≤ (1 + M * ‖S.J‖) * (S.c * ‖S.A z‖) := mul_le_mul_of_nonneg_left hz
      (add_nonneg zero_le_one (mul_nonneg hM (norm_nonneg S.J)))
    _ = S.bound M * ‖S.A z‖ := (mul_assoc _ _ _).symm

end Extension

namespace Gallery

theorem extended {S : Extension T D F} (g : Gallery T D S.A)
    (hm : m < 1) (ha : StrictAnti h) (hf : ∀ r, 1 ≤ h r)
    (hM : 0 ≤ M) (lower : ∀ v : E, ‖v‖ ≤ M * ‖D*v-T v‖) :
    Approximation T D h m :=
  g.approximation hm ha hf (S.bound_nonneg hM) (S.estimate hM lower)

theorem of_extension {S : Extension T D F} (g : Gallery T D S.A)
    (hm : m < 1) (ha : StrictAnti h) (hf : ∀ r, 1 ≤ h r)
    (B : E ≃L[ℝ] E) (act : ∀ x, B x = D*x-T x) :
    Approximation T D h m := by
  apply g.extended hm ha hf (norm_nonneg B.symm.toContinuousLinearMap)
  intro v
  rw [← act v]
  simpa using B.symm.toContinuousLinearMap.le_opNorm (B v)

end Gallery
end Contact.Mesh
end

noncomputable section
open MeasureTheory Filter Topology Set Metric Spectral079 Spectral079.Chart
open TfcTf000 (Parameters rieszKernel rieszKernel_nonneg rieszKernel_pos_of_ne_zero)

namespace ContactAnchor
variable {a : Parameters} {e : Space a.N} {T : E →L[ℝ] E}
variable {f g : E} {t s : ℝ}

theorem nonneg (ha : a.IsAdmissible) (hT : Samples a e T)
    (hf : ∀ r, 0 ≤ f r) (r : Segment) : 0 ≤ T f r := by
  rw [hT]
  exact integral_nonneg fun y => mul_nonneg
    (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _) (hf (coord y))

theorem zero_of_touch (ha : a.IsAdmissible) (hT : Samples a e T)
    (hf : ∀ r, 0 ≤ f r) {r : Segment} (hz : T f r = 0) : f = 0 := by
  let x := ray e r
  have hn : 0 ≤ᵐ[coreMeasure a.N 1]
      fun y => rieszKernel a.N a.alpha (x-y) * f (coord y) :=
    Eventually.of_forall fun y => mul_nonneg
      (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _) (hf (coord y))
  rw [hT] at hz
  have hxy := (integral_eq_zero_iff_of_nonneg_ae hn (Vint ha x f)).mp hz
  have hvan : ∀ᵐ y ∂coreMeasure a.N 1, f (coord y) = 0 := by
    filter_upwards [hxy,Gal.norm_ne ha.1 1 ‖x‖] with y hy hne
    have h : x-y ≠ 0 := sub_ne_zero.mpr fun h => hne (congrArg norm h.symm)
    exact (mul_eq_zero.mp hy).resolve_left
      (rieszKernel_pos_of_ne_zero ha.alpha_pos ha.alpha_lt_N h).ne'
  ext u
  refine forall_of_ae ha.1 zero_lt_one (P:=fun u => f u = 0)
    (isClosed_eq f.continuous continuous_const) ?_ u
  simpa only [index,inv_one,one_smul] using hvan

theorem contact (f : E) (hg : ∀ r, 0 < g r) :
    ∃ (c : ℝ) (r : Segment), (∀ u, 0 ≤ (c • g - f) u) ∧ c * g r = f r := by
  have hc : Continuous (fun r => f r / g r) :=
    f.continuous.div g.continuous (fun r => (hg r).ne')
  obtain ⟨r,-,hr⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  refine ⟨f r / g r,r,?_,div_mul_cancel₀ _ (hg r).ne'⟩
  intro u
  exact sub_nonneg.mpr ((div_le_iff₀ (hg u)).mp (hr (mem_univ u)))

theorem eigen_apply (ef : t • T f = f) (r : Segment) : t * T f r = f r :=
  DFunLike.congr_fun ef r

theorem compare (ha : a.IsAdmissible) (hT : Samples a e T)
    (hf : ∀ r, 0 < f r) (hg : ∀ r, 0 < g r) (ht : 0 < t) (hs : 0 < s)
    (ef : t • T f = f) (eg : s • T g = g) : s ≤ t := by
  obtain ⟨c,r,hc,hr⟩ := contact f hg
  have hn := nonneg ha hT hc r
  rw [map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul] at hn
  have he : s*t*(c*T g r - T f r) = (t-s)*f r := by
    calc
      _ = t*c*(s*T g r) - s*(t*T f r) := by ring
      _ = (t-s)*f r := by rw [eigen_apply eg, eigen_apply ef, mul_assoc, hr, sub_mul]
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_left ((mul_nonneg (mul_pos hs ht).le hn).trans_eq he) (hf r)

theorem eigenvalue (ha : a.IsAdmissible) (hT : Samples a e T)
    (hf : ∀ r, 0 < f r) (hg : ∀ r, 0 < g r) (ht : 0 < t) (hs : 0 < s)
    (ef : t • T f = f) (eg : s • T g = g) : t = s :=
  le_antisymm (compare ha hT hg hf hs ht eg ef) (compare ha hT hf hg ht hs ef eg)

theorem simple (ha : a.IsAdmissible) (hT : Samples a e T)
    (hg : ∀ r, 0 < g r) (ht : 0 < t)
    (ef : t • T f = f) (eg : t • T g = g) : ∃ c : ℝ, f = c • g := by
  obtain ⟨c,r,hc,hr⟩ := contact f hg
  have hq : t • T (c • g - f) = c • g - f := by
    rw [map_sub,map_smul,smul_sub,ef,smul_comm t c,eg]
  have hz : T (c • g - f) r = 0 := by
    apply (mul_eq_zero.mp _).resolve_left ht.ne'
    exact (eigen_apply hq r).trans (sub_eq_zero.mpr hr)
  exact ⟨c,(sub_eq_zero.mp (zero_of_touch ha hT hc hz)).symm⟩

theorem normalized (ha : a.IsAdmissible) (hT : Samples a e T)
    (hf : ∀ r, 1 ≤ f r) (hg : ∀ r, 1 ≤ g r) (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (ht : 0 < t) (hs : 0 < s) (ef : t • T f = f) (eg : s • T g = g) :
    t = s ∧ f = g := by
  have hp (r) := zero_lt_one.trans_le (hf r)
  have hq (r) := zero_lt_one.trans_le (hg r)
  have hts := eigenvalue ha hT hp hq ht hs ef eg
  subst s
  obtain ⟨c,hc⟩ := simple ha hT hq ht ef eg
  have hv := DFunLike.congr_fun hc 1
  rw [hf1,ContinuousMap.smul_apply,smul_eq_mul,hg1,mul_one] at hv
  rw [← hv,one_smul] at hc
  exact ⟨rfl,hc⟩

theorem unique (ha : a.IsAdmissible) (hT : Samples a e T)
    (hf : ∀ r, 1 ≤ f r) (hg : ∀ r, 1 ≤ g r) (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (ht : 0 < t) (hs : 0 < s) (ef : t • T f = f) (eg : s • T g = g) : f = g :=
  (normalized ha hT hf hg hf1 hg1 ht hs ef eg).2

end ContactAnchor
end

noncomputable section
open MeasureTheory Filter Topology Set Metric Spectral079 Spectral079.Chart
open TfcTf000 (Parameters)

namespace ContactAnchor
variable {a : Parameters} {e : Space a.N} {T : E →L[ℝ] E} {M : E →L[ℝ] ℝ}
variable {h : E} {t κ : ℝ}

theorem square_pos (av : Averages a.N M) (hf : ∀ r, 1 ≤ h r) : 0 < M (h*h) := by
  have hp : 0 < M 1 := by
    rw [av]
    simp only [ContinuousMap.one_apply,integral_const,smul_eq_mul,mul_one]
    exact ENNReal.toReal_pos (by simpa only [coreMeasure,Measure.restrict_apply_univ] using
      (measure_ball_pos volume (0 : Space a.N) one_pos).ne') (measure_ne_top _ _)
  have hj : 0 ≤ M (h*h-1) := ContactScale.positive av _ (fun r =>
    sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (hf r) (hf r)))
  rw [map_sub] at hj
  exact hp.trans_le (sub_nonneg.mp hj)

theorem rank_compact (d : E →L[ℝ] ℝ) (h : E) : IsCompactOperator (d.smulRight h) := by
  have hd : IsCompactOperator d := by
    refine ⟨closedBall (0:ℝ) 1,isCompact_closedBall _ _,?_⟩
    apply d.continuous.continuousAt.preimage_mem_nhds
    rw [map_zero]
    exact closedBall_mem_nhds _ zero_lt_one
  exact hd.clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight h)

theorem regular (ha : a.IsAdmissible) (he : ‖e‖ = 1)
    (hT : Samples a e T) (av : Averages a.N M)
    (hf : ∀ r, 1 ≤ h r) (ht : 0 < t) (hk : 0 < κ) (eq : (t • T) h = h) :
    Function.Bijective (Contact.derivative M (t • T) h 1 κ) := by
  let J := t • T
  let d := Contact.moment M h
  let C := J - κ • d.smulRight h
  have hc : IsCompactOperator C :=
    ((compact_T ha he hT).smul t).sub ((rank_compact d h).smul κ)
  have hp : d h ≠ 0 := by
    unfold d
    rw [Contact.moment_eq]
    exact (square_pos (a:=a) av hf).ne'
  have hd (x : E) : d (J x) = d x := by
    unfold d J
    rw [Contact.moment_eq, Contact.moment_eq, mul_comm _ h,
      ContactScale.symmetric_smul ha he hT av, eq, mul_comm]
  have heq (x : E) : Contact.derivative M J h 1 κ x = x - C x := by
    rw [Contact.apply_derivative, show J h = h from eq, one_mul, mul_smul]
    change x-J x + κ • (d x • h) = x - (J x - κ • (d x • h))
    abel
  have hker (x : E) (hx : C x = x) : x = 0 := by
    have hz := (heq x).trans (sub_eq_zero.mpr hx.symm)
    rw [Contact.apply_derivative, show J h = h from eq, one_mul] at hz
    change x - J x + (κ*d x) • h = 0 at hz
    have hw := congrArg d hz
    rw [map_add, map_sub, hd, sub_self, zero_add, map_smul, smul_eq_mul, map_zero] at hw
    have hdx := (mul_eq_zero.mp ((mul_eq_zero.mp hw).resolve_right hp)).resolve_left hk.ne'
    rw [hdx, mul_zero, zero_smul, add_zero] at hz
    obtain ⟨c,hx'⟩ := simple ha hT (fun r => zero_lt_one.trans_le (hf r))
      ht (sub_eq_zero.mp hz).symm eq
    rw [hx', map_smul, smul_eq_mul] at hdx
    rw [hx',(mul_eq_zero.mp hdx).resolve_right hp, zero_smul]
  exact (funext heq).symm ▸ resolvent C hc hker

end ContactAnchor
end

noncomputable section
open Spectral079.Chart ContactSecant Filter Topology Set Metric

namespace ContactCompact
variable {P : Type*} [MetricSpace P] {m n t : P → ℝ}
variable {T : E →L[ℝ] E}

lemma ell_pos {m n s : ℝ} (hm0 : 0 ≤ m) (hm : m < 1) (hn : 1 < n) (hs : 1 ≤ s) :
    0 < ell m n s := by
  have hsp := zero_lt_one.trans_le hs
  have hd := sub_pos.mpr (hm.trans hn)
  have hpow : s^(m-1-1) ≤ s^(n-1-1) :=
    Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  have hlt : m*s^(m-1-1) < n*s^(n-1-1) :=
    (mul_le_mul_of_nonneg_left hpow hm0).trans_lt
      (mul_lt_mul_of_pos_right (hm.trans hn) (Real.rpow_pos_of_pos hsp _))
  unfold ell
  apply div_pos _ hd
  convert mul_pos (mul_pos (sub_pos.mpr hn) (sub_pos.mpr hm)) (sub_pos.mpr hlt) using 1
  ring

lemma strict {m n : ℝ} (hm0 : 0 ≤ m) (hm : m < 1) (hn : 1 < n) :
    StrictMonoOn (F m n) (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro x hx
    exact (derivF m n (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    have h := interior_subset hx
    rw [(derivF m n (zero_lt_one.trans_le h)).deriv]
    exact ell_pos hm0 hm hn h

lemma joint {X : Type*} [TopologicalSpace X] {p : X → P} {u : X → ℝ}
    (cm : Continuous m) (cn : Continuous n)
    (hm : ∀ p, m p < 1) (hn : ∀ p, 1 < n p)
    (cp : Continuous p) (cu : Continuous u) (hu : ∀ x, 0 < u x) :
    Continuous (fun x => F (m (p x)) (n (p x)) (u x)) := by
  have hm' : Continuous (fun x => m (p x)) := cm.comp cp
  have hn' : Continuous (fun x => n (p x)) := cn.comp cp
  have hc (v : X → ℝ) (hv : Continuous v) :
      Continuous (fun x => (u x)^(v x - 1)) :=
    cu.rpow (hv.sub continuous_const) (fun x => Or.inl (hu x).ne')
  exact (((hm'.mul (hn'.sub continuous_const)).mul (hc _ hm')).add
    ((hn'.mul (continuous_const.sub hm')).mul (hc _ hn'))).div (hn'.sub hm')
    (fun x => (sub_pos.mpr ((hm _).trans (hn _))).ne')

theorem continuous_makeF (cm : Continuous m) (cn : Continuous n)
    (hm : ∀ p, m p < 1) (hn : ∀ p, 1 < n p) :
    Continuous (fun z : P × E => makeF (m z.1) (n z.1) z.2) := by
  let u (z : (P × E) × Segment) := clip (z.1.2 z.2)
  have cu : Continuous u := continuous_const.max
    (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd))
  have hu (z) : 0 < u z := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)
  let v : C((P × E) × Segment,ℝ) :=
    ⟨fun z => F (m z.1.1) (n z.1.1) (u z), joint cm cn hm hn continuous_fst.fst cu hu⟩
  exact v.curry.continuous

theorem closed (cm : Continuous m) (cn : Continuous n) (ct : Continuous t)
    (hm : ∀ p, m p < 1) (hn : ∀ p, 1 < n p) (C : ℝ) :
    IsClosed {z : P × E | (∀ r, 1 ≤ z.2 r ∧ z.2 r ≤ C) ∧
      makeF (m z.1) (n z.1) z.2 = t z.1 • T z.2} := by
  rw [ofPred_and]
  apply IsClosed.inter
  · change IsClosed {z : P × E | ∀ r, 1 ≤ z.2 r ∧ z.2 r ≤ C}
    rw [ofPred_forall]
    apply isClosed_iInter
    intro r
    have h : Continuous (fun z : P × E => z.2 r) :=
      continuous_eval.comp (continuous_snd.prodMk continuous_const)
    exact (isClosed_le continuous_const h).inter (isClosed_le h continuous_const)
  · exact isClosed_eq (continuous_makeF cm cn hm hn)
      ((ct.comp continuous_fst).smul (T.continuous.comp continuous_snd))

variable [CompactSpace P]

def scalar (m n : P → ℝ) (C : ℝ) (x : P × Icc (1:ℝ) C) : P × ℝ :=
  (x.1, F (m x.1) (n x.1) (x.2:ℝ))

theorem embedding (cm : Continuous m) (cn : Continuous n)
    (hm0 : ∀ p, 0 ≤ m p) (hm : ∀ p, m p < 1) (hn : ∀ p, 1 < n p) (C : ℝ) :
    IsClosedEmbedding (scalar m n C) := by
  have hc : Continuous (scalar m n C) :=
    continuous_fst.prodMk (joint cm cn hm hn continuous_fst
      (continuous_subtype_val.comp continuous_snd) (fun x => zero_lt_one.trans_le x.2.property.1))
  apply hc.isClosedEmbedding
  rintro ⟨p,x⟩ ⟨q,y⟩ h
  have e : p = q := congrArg Prod.fst h
  subst q
  have hxy : F (m p) (n p) (x:ℝ) = F (m p) (n p) (y:ℝ) := congrArg Prod.snd h
  have he : (x:ℝ) = y := (strict (hm0 p) (hm p) (hn p)).injOn x.property.1 y.property.1 hxy
  exact Prod.ext rfl (Subtype.ext he)

theorem graph (cm : Continuous m) (cn : Continuous n) (ct : Continuous t)
    (hm0 : ∀ p, 0 ≤ m p) (hm : ∀ p, m p < 1) (hn : ∀ p, 1 < n p)
    (hc : IsCompactOperator T) (C : ℝ) :
    IsCompact {z : P × E | (∀ r, 1 ≤ z.2 r ∧ z.2 r ≤ C) ∧
      makeF (m z.1) (n z.1) z.2 = t z.1 • T z.2} := by
  obtain ⟨K,hK,hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f:=T.toLinearMap) hc |C|
  let φ := scalar m n C
  have hi := (embedding cm cn hm0 hm hn C).toIsEmbedding
  have hr : IsClosed (range φ) := (embedding cm cn hm0 hm hn C).isClosed_range
  let v (z : P × E) (r : Segment) : P × ℝ := (z.1,t z.1 * z.2 r)
  have cv : Continuous (fun x : (P × E) × Segment => v x.1 x.2) :=
    continuous_fst.fst.prodMk ((ct.comp continuous_fst.fst).mul
      (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)))
  let Y := (univ ×ˢ K) ∩ {z : P × E | ∀ r, v z r ∈ range φ}
  have hY : IsCompact Y := by
    apply (isCompact_univ.prod hK).inter_right
    rw [ofPred_forall]
    exact isClosed_iInter fun r => hr.preimage
      (cv.comp (continuous_id.prodMk (continuous_const (y:=r))))
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  have hrange (y : Y × Segment) : ∃ u, φ u = v y.1.val y.2 := y.1.property.2 y.2
  choose u hu using hrange
  have hcu : Continuous u := by
    apply hi.continuous_iff.mpr
    change Continuous (fun x => φ (u x))
    simp_rw [hu]
    exact cv.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let G : C(Y × Segment,ℝ) :=
    ⟨fun x => (u x).2, continuous_subtype_val.comp hcu.snd⟩
  let H (y : Y) : P × E := (y.val.1,G.curry y)
  have hcH : Continuous H := continuous_subtype_val.fst.prodMk G.curry.continuous
  apply (isCompact_range hcH).of_isClosed_subset (closed cm cn ct hm hn C)
  rintro ⟨p,h⟩ ⟨hb,he⟩
  have hK' : T h ∈ K := by
    refine hsub ⟨h,?_,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    apply (ContinuousMap.norm_le _ (abs_nonneg _)).mpr
    intro r
    rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (hb r).1)]
    exact (hb r).2.trans (le_abs_self C)
  have hp (r : Segment) : φ (p,⟨h r,hb r⟩) = v (p,T h) r := by
    refine Prod.ext rfl ?_
    exact (makeF_apply (m p) (n p) (h:=h) (r:=r) (hb r).1).symm.trans
      (DFunLike.congr_fun he r)
  let y : Y := ⟨(p,T h),⟨⟨mem_univ _,hK'⟩,fun r => ⟨_,hp r⟩⟩⟩
  refine ⟨y,Prod.ext rfl ?_⟩
  change G.curry y = h
  ext r
  have heq : u (y,r) = (p,⟨h r,hb r⟩) := hi.injective ((hu (y,r)).trans (hp r).symm)
  change ((u (y,r)).2:ℝ) = h r
  rw [heq]

end ContactCompact
end

noncomputable section
open Spectral079.Chart ContactSecant Filter Topology
namespace Contact

variable {M : E →L[ℝ] ℝ} {T : E →L[ℝ] E} {m n t κ q : ℝ} {x y h c k : E}

def energy (M : E →L[ℝ] ℝ) (T : E →L[ℝ] E) (h : E) := M (h * T h)

def scale (M : E →L[ℝ] ℝ) (T : E →L[ℝ] E) (q m n : ℝ) (h : E) :=
  q * M (makeH m n h) / energy M T h

def G (M : E →L[ℝ] ℝ) (T : E →L[ℝ] E) (q m n : ℝ) (h : E) :=
  makeF m n h - scale M T q m n h • T h

lemma energy_cont (M : E →L[ℝ] ℝ) (T : E →L[ℝ] E) : Continuous (energy M T) :=
  M.continuous.comp (continuous_id.mul T.continuous)

lemma energy_diff (s : ContactDilation.Symmetric M T) (x y : E) :
    energy M T x - energy M T y = M ((x-y) * (T x+T y)) := by
  unfold energy
  rw [sub_mul,mul_add,mul_add,map_sub,map_add,map_add,s x y,mul_comm (T x)]
  ring

def diffScale (M : E →L[ℝ] ℝ) (T : E →L[ℝ] E) (q t : ℝ) (x y c : E) : E →L[ℝ] ℝ :=
  (energy M T x)⁻¹ • (q • moment M c - t • moment M (T x+T y))

def diffG (M : E →L[ℝ] ℝ) (T : E →L[ℝ] E) (q t : ℝ) (x y c k : E) : E →L[ℝ] E :=
  ContinuousLinearMap.mul ℝ E k - t • T - (diffScale M T q t x y c).smulRight (T x)

lemma scale_diff (s : ContactDilation.Symmetric M T)
    (hx : energy M T x ≠ 0) (hy : energy M T y ≠ 0)
    (hc : makeH m n x - makeH m n y = c*(x-y)) :
    scale M T q m n x - scale M T q m n y =
      diffScale M T q (scale M T q m n y) x y c (x-y) := by
  simp only [diffScale, smul_apply, smul_eq_mul, sub_apply,
    moment_eq]
  rw [← energy_diff s,mul_comm (x-y) c,←hc,map_sub]
  unfold scale
  field_simp
  ring

lemma G_diff (s : ContactDilation.Symmetric M T)
    (hx : energy M T x ≠ 0) (hy : energy M T y ≠ 0)
    (hc : makeH m n x - makeH m n y = c*(x-y))
    (hk : makeF m n x - makeF m n y = k*(x-y)) :
    G M T q m n x - G M T q m n y =
      diffG M T q (scale M T q m n y) x y c k (x-y) := by
  rw [G,G,sub_sub_sub_comm,hk,diffG,sub_apply,sub_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.mul_apply',
    ← scale_diff s hx hy hc,sub_smul,map_sub,smul_sub]
  abel

lemma diffG_diagonal (hB : energy M T h ≠ 0) (hk : κ * (t * energy M T h) = 2-q)
    (D : E) :
    diffG M T q t h h ((t • T) h) D = derivative M (t • T) h D κ := by
  apply ContinuousLinearMap.ext
  intro z
  have d : diffScale M T q t h h ((t • T) h) z = -(κ * moment M ((t • T) h) z) * t := by
    simp only [diffScale,smul_apply,sub_apply,smul_eq_mul,
      moment_eq,mul_smul_comm,map_smul,mul_add,map_add]
    rw [← div_eq_inv_mul,div_eq_iff hB]
    have e := congrArg (fun a => a * (t * M (z*T h))) hk
    linarith only [e]
  rw [apply_derivative,diffG,sub_apply,sub_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.smulRight_apply,d,mul_smul,neg_smul,sub_neg_eq_add]
  rfl

section Family
variable {P : Type*} [TopologicalSpace P] {m n : P → ℝ} {r : P}

lemma scale_cont (hm : ContinuousAt m r) (hn : ContinuousAt n r)
    (ne : m r ≠ n r) (hB : energy M T h ≠ 0) (q : ℝ) :
    ContinuousAt (fun p : P × E => scale M T q (m p.1) (n p.1) p.2) (r,h) :=
  (continuousAt_const.mul (M.continuous.continuousAt.comp
    (continuousAt_makeH hm hn ne h))).div
      ((energy_cont M T).continuousAt.comp continuousAt_snd) hB

lemma G_cont (hm : ContinuousAt m r) (hn : ContinuousAt n r)
    (ne : m r ≠ n r) (hB : energy M T h ≠ 0) (q : ℝ) :
    ContinuousAt (fun p : P × E => G M T q (m p.1) (n p.1) p.2) (r,h) :=
  (continuousAt_makeF hm hn ne h).sub ((scale_cont hm hn ne hB q).smul
    (T.continuous.continuousAt.comp continuousAt_snd))

lemma moment_cont (M : E →L[ℝ] ℝ) : Continuous (moment M) := by
  change Continuous (fun x : E => M.comp (ContinuousLinearMap.mul ℝ E x))
  exact (continuous_const (y:=M)).clm_comp (ContinuousLinearMap.mul ℝ E).continuous

lemma sr_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X] {w : X} {f : X → E →L[ℝ] ℝ} {g : X → E}
    (cf : ContinuousAt f w) (cg : ContinuousAt g w) :
    ContinuousAt (fun x => (f x).smulRight (g x)) w := by
  have C : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1.smulRight p.2) :=
    (ContinuousLinearMap.smulRightL ℝ E E).continuous₂
  exact C.continuousAt.comp (cf.prodMk cg)

lemma diffScale_cont {X : Type*} [TopologicalSpace X] {x y c : X → E} {u : X → ℝ} {w : X}
    (q : ℝ) (hB : energy M T (x w) ≠ 0) (hx : ContinuousAt x w) (hy : ContinuousAt y w)
    (hc : ContinuousAt c w) (ht : ContinuousAt u w) :
    ContinuousAt (fun p => diffScale M T q (u p) (x p) (y p) (c p)) w := by
  have v : ContinuousAt (fun p => T (x p)+T (y p)) w :=
    (T.continuous.continuousAt.comp hx).add (T.continuous.continuousAt.comp hy)
  have a : ContinuousAt (fun p => moment M (c p)) w := (moment_cont M).continuousAt.comp hc
  have b : ContinuousAt (fun p => moment M (T (x p)+T (y p))) w :=
    (moment_cont M).continuousAt.comp v
  have d : ContinuousAt (fun p => (energy M T (x p))⁻¹) w :=
    ((energy_cont M T).continuousAt.comp hx).inv₀ hB
  exact d.smul (((continuousAt_const (y:=q)).smul a).sub (ht.smul b))

lemma diffG_cont {X : Type*} [TopologicalSpace X] {x y c k : X → E} {u : X → ℝ} {w : X}
    (q : ℝ) (hB : energy M T (x w) ≠ 0) (hx : ContinuousAt x w) (hy : ContinuousAt y w)
    (hc : ContinuousAt c w) (hd : ContinuousAt k w) (ht : ContinuousAt u w) :
    ContinuousAt (fun p => diffG M T q (u p) (x p) (y p) (c p) (k p)) w := by
  have ct : ContinuousAt (fun p => T (x p)) w := T.continuous.continuousAt.comp hx
  have c₁ : ContinuousAt (fun p => ContinuousLinearMap.mul ℝ E (k p)) w :=
    (ContinuousLinearMap.mul ℝ E).continuous.continuousAt.comp hd
  have c₂ : ContinuousAt (fun p => u p • T) w := ht.smul (continuousAt_const (y:=T))
  have ds := diffScale_cont q hB hx hy hc ht
  exact (c₁.sub c₂).sub (sr_cont ds ct)

lemma small_of_diff {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F : P → U → U} {z : U} {A : P × U × U → U →L[ℝ] U}
    (ca : ContinuousAt A (r,z,z))
    (df : ∀ᶠ p : P × U × U in 𝓝 (r,z,z), F p.1 p.2.1 - F p.1 p.2.2 = A p (p.2.1-p.2.2)) :
    Continue.Small F r z (A (r,z,z)) := by
  intro ε he
  filter_upwards [df,ca.preimage_mem_nhds (Metric.ball_mem_nhds _ he)] with p hp c
  have d : dist (A p) (A (r,z,z)) < ε := c
  rw [dist_eq_norm] at d
  rw [hp]
  exact ((A p - A (r,z,z)).le_opNorm _).trans (mul_le_mul_of_nonneg_right d.le (norm_nonneg _))

lemma scale_pair (hm : ContinuousAt m r) (hn : ContinuousAt n r)
    (ne : m r ≠ n r) (hB : energy M T h ≠ 0) (q : ℝ) :
    ContinuousAt (fun p : P × E × E => scale M T q (m p.1) (n p.1) p.2.2) (r,h,h) := by
  have cp : ContinuousAt (fun p : P × E × E => (p.1,p.2.2)) (r,h,h) :=
    continuousAt_fst.prodMk continuousAt_snd.snd
  have z := (scale_cont hm hn ne hB q).comp_of_eq cp rfl
  exact z

lemma diff_cont_family (hm : ContinuousAt m r) (hn : ContinuousAt n r)
    (ne : m r ≠ n r) (hB : energy M T h ≠ 0) (q : ℝ)
    {C K : P × E × E → E} (ch : ContinuousAt C (r,h,h)) (kh : ContinuousAt K (r,h,h)) :
    ContinuousAt (fun p : P × E × E => diffG M T q (scale M T q (m p.1) (n p.1) p.2.2)
      p.2.1 p.2.2 (C p) (K p)) (r,h,h) := by
  have cs := scale_pair hm hn ne hB q
  have hx : ContinuousAt (fun p : P × E × E => p.2.1) (r,h,h) := continuousAt_snd.fst
  have hy : ContinuousAt (fun p : P × E × E => p.2.2) (r,h,h) := continuousAt_snd.snd
  have z := diffG_cont (M:=M) (T:=T) (X:=P × E × E) (x:=fun p => p.2.1)
    (y:=fun p => p.2.2) (c:=C) (k:=K) (w:=(r,h,h)) (u:=fun p => scale M T q (m p.1) (n p.1) p.2.2)
    q hB hx hy ch kh cs
  exact z

lemma equation_small (s : ContactDilation.Symmetric M T)
    (hm : ContinuousAt m r) (hn : ContinuousAt n r)
    (ne : m r ≠ n r) (hh : ∀ v, 1 ≤ h v) (hB : energy M T h ≠ 0)
    (sc : scale M T q (m r) (n r) h = t)
    (hk : κ * (t * energy M T h) = 2-q) (eq : makeF (m r) (n r) h = (t • T) h) :
    Continue.Small (fun p => G M T q (m p) (n p)) r h
      (derivative M (t • T) h (makeL (m r) (n r) h) κ) := by
  obtain ⟨C,K,ch,kh,c0,k0,sec⟩ := parametric hm hn ne hh
  let A (p : P × E × E) := diffG M T q (scale M T q (m p.1) (n p.1) p.2.2)
    p.2.1 p.2.2 (C p) (K p)
  let w := (r,h,h)
  have ca : ContinuousAt A w := diff_cont_family hm hn ne hB q ch kh
  have base : A w = derivative M (t • T) h (makeL (m r) (n r) h) κ := by
    dsimp only [A,w]
    rw [c0,k0,sc,eq,diffG_diagonal hB hk]
  have bx : ∀ᶠ p : P × E × E in 𝓝 w, energy M T p.2.1 ≠ 0 :=
    ((energy_cont M T).continuousAt.comp continuousAt_snd.fst).eventually_ne hB
  have by' : ∀ᶠ p : P × E × E in 𝓝 w, energy M T p.2.2 ≠ 0 :=
    ((energy_cont M T).continuousAt.comp continuousAt_snd.snd).eventually_ne hB
  rw [←base]
  refine small_of_diff (F:=fun p => G M T q (m p) (n p)) (A:=A) (z:=h) (r:=r) ca ?_
  filter_upwards [sec,bx,by'] with p hp a b
  exact G_diff s a b hp.1 hp.2

end Family
end Contact
end

noncomputable section
open Spectral079 Spectral079.Chart MeasureTheory Filter Topology
open ContactBody (lift lift_ae)
open Variational (GoodMN eta factorMN interaction diag cost Acts Hilbert Occupied)
namespace Contact
variable {a : TfcTf000.Parameters} {e : Space a.N} {m n t κ : ℝ}
  {M : E →L[ℝ] ℝ} {U : E →L[ℝ] E} {f : E} {T : Hilbert a.N →L[ℝ] Hilbert a.N}

def zeta (a : TfcTf000.Parameters) := 2 / eta a

lemma eta_gt (ha : a.IsAdmissible) : 1 < eta a := by
  have h : 0 < (a.N:ℝ) := by exact_mod_cast (show 0 < a.N from ha.1)
  exact (one_lt_div h).mpr (lt_add_of_pos_right _ ha.alpha_pos)

lemma ell_real (m n x : ℝ) : Variational.ell m n x = ContactSecant.ell m n x := by
  unfold Variational.ell ContactSecant.ell
  rw [show m-1-1 = m-2 by ring,show n-1-1 = n-2 by ring]
  ring

lemma force_real (m n x : ℝ) : Variational.F m n x = ContactSecant.F m n x := by
  unfold Variational.F ContactSecant.F
  ring

lemma var_lift {N : ℕ} {g : Hilbert N}
    (h : ∀ᵐ x ∂coreMeasure N 1, g.val x = f (coord x)) : g = lift N f :=
  by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [h,lift_ae N f] with x a b
    exact a.trans b.symm

lemma occupied (N : ℕ) (hf : ∀ r, 1 ≤ f r) : Occupied (lift N f) := by
  refine ⟨1,‖f‖,one_pos,?_⟩
  filter_upwards [lift_ae N f] with x h
  rw [h]
  exact ⟨hf _,(le_abs_self _).trans (f.norm_coe_le_norm _)⟩

lemma profile_cost {N : ℕ} (av : Averages N M) (hf : ∀ r, 1 ≤ f r) :
    cost m n (lift N f) = M (ContactSecant.makeH m n f) := by
  rw [av,cost]
  apply integral_congr_ae
  filter_upwards [lift_ae N f] with x h
  rw [h,ContactSecant.makeH_apply m n (hf (coord x))]
  rfl

lemma interaction_lift (ha : a.IsAdmissible) (he : ‖e‖ = 1)
    (hT : Acts (TfcTf000.rieszKernel a.N a.alpha) T) (hU : Chart.Samples a e U)
    (f : E) : T (lift a.N f) = lift a.N (U f) := by
  apply var_lift
  filter_upwards [hT _,ContactBody.samples_of_chart ha he hU f] with x hx hv
  rw [hx,hv]
  apply integral_congr_ae
  filter_upwards [lift_ae a.N f] with y hy
  rw [hy]

lemma profile_energy (ha : a.IsAdmissible) (he : ‖e‖ = 1)
    (hT : Acts (TfcTf000.rieszKernel a.N a.alpha) T) (hU : Chart.Samples a e U)
    (av : Averages a.N M) (f : E) :
    interaction T (lift a.N f) = M (f*U f) := by
  rw [interaction,interaction_lift ha he hT hU,ContactBody.lift_pair,av]
  rfl

lemma scaled_multiplication (hT : Acts (TfcTf000.rieszKernel a.N a.alpha) T)
    (hf : ∀ r, 1 ≤ f r) {D : Hilbert a.N →L[ℝ] Hilbert a.N}
    (hD : ∀ v, ∀ᵐ x ∂coreMeasure a.N 1,
      (D v).val x = Variational.ell m n ((lift a.N f).val x)*v.val x) (t : ℝ) :
    ContactBody.Scaled (ContactBody.extend (ContactSecant.makeL m n f)) a.alpha t (D-t • T) := by
  intro v
  filter_upwards [hD v,hT v,lift_ae a.N f,Lp.coeFn_sub (D v).val (t • (T v).val),
    Lp.coeFn_smul t (T v).val] with x hd h1 h2 h3 h4
  change ((D v).val - t • (T v).val) x = _
  rw [h3,Pi.sub_apply,h4,Pi.smul_apply,smul_eq_mul,hd,h1,h2,ell_real,ContactBody.extend_norm,
    ContactSecant.makeL_apply m n (hf (coord x))]
  rfl

lemma to_tangent (ha : a.IsAdmissible) (he : ‖e‖ = 1)
    (hT : Acts (TfcTf000.rieszKernel a.N a.alpha) T) (hU : Chart.Samples a e U)
    (hf : ∀ r, 1 ≤ f r)
    (semi : ∀ v : Hilbert a.N, 0 ≤ diag m n (lift a.N f) v - t * interaction T v +
      κ * (inner ℝ v (t • T (lift a.N f)))^2) :
    Tangent a.N a.alpha t U f (ContactSecant.makeL m n f) := by
  intro v _ h
  obtain ⟨D,_,hd⟩ := Variational.multiplier m n (occupied a.N hf)
  have s := scaled_multiplication hT hf hd t
  have d : inner ℝ v (T (lift a.N f)) = 0 := by
    rw [interaction_lift ha he hT hU]
    change inner ℝ v.val (lift a.N (U f)).val = 0
    rw [MeasureTheory.L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [lift_ae a.N (U f)] with x hx
    rw [Real.inner_apply,hx,mul_comm]
  have d' : inner ℝ v (t • T (lift a.N f)) = 0 := by
    exact (real_inner_smul_right v (T (lift a.N f)) t).trans (by rw [d,mul_zero])
  have z := semi v
  rw [d',zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,
    Variational.diag_eq hd, ← Variational.form_sub,ContactBody.quadratic_eq s] at z
  exact z

end Contact
end

noncomputable section
open Spectral079 Spectral079.Chart MeasureTheory Filter Topology ContactSecant
open ContactBody (lift lift_ae)
open Variational (GoodMN eta factorMN interaction diag cost Acts Hilbert Occupied)
namespace Contact
variable {a : TfcTf000.Parameters} {e : Space a.N} {m n t κ : ℝ}
  {M : E →L[ℝ] ℝ} {U : E →L[ℝ] E} {f : E} {T : Hilbert a.N →L[ℝ] Hilbert a.N}

def coeff (a : TfcTf000.Parameters) (M : E →L[ℝ] ℝ) (m n : ℝ) (f : E) :=
  (eta a - 1)/M (makeH m n f)

structure State (a : TfcTf000.Parameters) (M : E →L[ℝ] ℝ) (U : E →L[ℝ] E)
    (m n : ℝ) (f : E) : Prop where
  floor : ∀ r, 1 ≤ f r
  cost : 0 < M (makeH m n f)
  inter : 0 < energy M U f
  force : makeF m n f = (scale M U (zeta a) m n f • U) f
  tangent : Tangent a.N a.alpha (scale M U (zeta a) m n f) U f (makeL m n f)

lemma base_state (ha : a.IsAdmissible) (he : ‖e‖ = 1)
    (hT : Acts (TfcTf000.rieszKernel a.N a.alpha) T) (hU : Chart.Samples a e U)
    (av : Averages a.N M) (g : GoodMN a m n T U f) : State a M U m n f := by
  obtain ⟨hf,w,hw,ch,bh,eq,semi⟩ := g
  have rep := var_lift hw
  subst w
  have hC : cost m n (lift a.N f) = M (makeH m n f) := profile_cost av hf
  have hB : interaction T (lift a.N f) = energy M U f := profile_energy ha he hT hU av f
  have l : factorMN a m n T (lift a.N f) = scale M U (zeta a) m n f := by
    rw [factorMN,hC,hB,scale,zeta]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [l] at eq semi
  refine ⟨hf,hC ▸ ch,hB ▸ bh,?_,to_tangent ha he hT hU hf semi⟩
  ext r
  rw [makeF_apply m n (hf _),← force_real,eq]
  rfl

lemma generic_balance (ha : a.IsAdmissible) (hB : energy M U f ≠ 0) :
    (a.N:ℝ)*M (makeH m n f) = ((a.N:ℝ)+a.alpha)/2*
      M (f*(scale M U (zeta a) m n f • U) f) := by
  have hN : 0 < (a.N:ℝ) := by exact_mod_cast (show 0 < a.N from ha.1)
  have hi := ha.alpha_pos
  rw [smul_apply,mul_smul_comm,map_smul,smul_eq_mul]
  change _ = _*(scale M U (zeta a) m n f*energy M U f)
  rw [scale,div_mul_cancel₀ _ hB,zeta,eta]
  field_simp

namespace State

variable (s : State a M U m n f)
include s
lemma pos (ha : a.IsAdmissible) : 0 < scale M U (zeta a) m n f :=
  div_pos (mul_pos (div_pos (by norm_num) (zero_lt_one.trans (eta_gt ha))) s.cost) s.inter

lemma kpos (ha : a.IsAdmissible) : 0 < coeff a M m n f :=
  div_pos (sub_pos.mpr (eta_gt ha)) s.cost

lemma k_id (ha : a.IsAdmissible) : coeff a M m n f * ((a.N:ℝ)*M (makeH m n f)) = a.alpha := by
  have hN : 0 < (a.N:ℝ) := by exact_mod_cast (show 0 < a.N from ha.1)
  have c := s.cost
  unfold coeff eta
  field_simp
  ring

lemma derivative_id (ha : a.IsAdmissible) :
    coeff a M m n f * (scale M U (zeta a) m n f * energy M U f) = 2-zeta a := by
  have c := s.cost
  have en := zero_lt_one.trans (eta_gt ha)
  rw [scale,div_mul_cancel₀ _ s.inter.ne',coeff,zeta]
  field_simp

lemma zero : G M U (zeta a) m n f = 0 := sub_eq_zero.mpr s.force

lemma edge (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hU : Chart.Samples a e U)
    (av : Averages a.N M) (hm : m < 1) (hn : 1 < n) (anti : StrictAnti f) :
    f 1 = 1 := boundary ha he hU av hm hn s.floor anti.antitone s.force
      (generic_balance ha s.inter.ne')

lemma inverse (ha : a.IsAdmissible) (ha2 : a.alpha < 2) (he : ‖e‖ = 1)
    (hU : Chart.Samples a e U) (av : Averages a.N M)
    (h0 : 0 < m) (hm : m < 1) (hn : 1 < n) (hn2 : n ≤ 2) (anti : StrictAnti f)
    (app : Approximation (scale M U (zeta a) m n f • U) (makeL m n f) f m) :
    Function.Bijective (derivative M (scale M U (zeta a) m n f • U) f
      (makeL m n f) (coeff a M m n f)) :=
  (unit_regular ha ha2 he hU av h0 hm hn hn2 (s.pos ha) s.floor anti s.force
    (generic_balance ha s.inter.ne') (s.k_id ha) s.tangent app).2

end State

lemma terminal_F (hf : ∀ r, 1 ≤ f r) : makeF 0 2 f = f := by
  ext r
  rw [makeF_apply _ _ (hf r),F]
  norm_num

lemma terminal_L (hf : ∀ r, 1 ≤ f r) : makeL 0 2 f = 1 := by
  ext r
  rw [makeL_apply _ _ (hf r),ell]
  norm_num

lemma terminal_regular (ha : a.IsAdmissible) (he : ‖e‖ = 1)
    (hU : Chart.Samples a e U) (av : Averages a.N M)
    (s : State a M U 0 2 f) :
    Function.Bijective (derivative M (scale M U (zeta a) 0 2 f • U) f
      (makeL 0 2 f) (coeff a M 0 2 f)) := by
  rw [terminal_L s.floor]
  exact ContactAnchor.regular ha he hU av s.floor (s.pos ha) (s.kpos ha)
    (s.force.symm.trans (terminal_F s.floor))

lemma terminal_unique (ha : a.IsAdmissible) (he : ‖e‖ = 1)
    (hU : Chart.Samples a e U) (av : Averages a.N M) {g : E}
    (x : State a M U 0 2 f) (y : State a M U 0 2 g) (a1 : StrictAnti f) (a2 : StrictAnti g) : f=g :=
  ContactAnchor.unique ha hU x.floor y.floor
    (x.edge ha he hU av zero_lt_one (by norm_num) a1)
    (y.edge ha he hU av zero_lt_one (by norm_num) a2)
    (x.pos ha) (y.pos ha) (x.force.symm.trans (terminal_F x.floor))
    (y.force.symm.trans (terminal_F y.floor))

end Contact
end

noncomputable section
open Spectral079 Spectral079.Chart MeasureTheory Filter Topology ContactSecant
open Variational (GoodMN eta factorMN interaction diag cost Acts Hilbert Occupied)
namespace Contact
variable {a : TfcTf000.Parameters}

structure View (a : TfcTf000.Parameters) where
  ha : a.IsAdmissible
  h2 : a.alpha < 2
  hp : 2 < a.p
  hq : a.q ≤ 2*a.p
  e : Space a.N
  T : Hilbert a.N →L[ℝ] Hilbert a.N
  U : E →L[ℝ] E
  M : E →L[ℝ] ℝ
  he : ‖e‖ = 1
  hT : Acts (TfcTf000.rieszKernel a.N a.alpha) T
  sym : T.toLinearMap.IsSymmetric
  comp : IsCompactOperator T
  hU : Chart.Samples a e U
  av : Averages a.N M

def low (a : TfcTf000.Parameters) (p : Continue.T) := (1-(p:ℝ)) * (2/a.p)
def high (a : TfcTf000.Parameters) (p : Continue.T) := (1-(p:ℝ)) * (a.q/a.p)+2*p

@[simp] lemma low_zero (a : TfcTf000.Parameters) : low a 0 = 2/a.p := by simp [low]
@[simp] lemma high_zero (a : TfcTf000.Parameters) : high a 0 = a.q/a.p := by simp [high]
@[simp] lemma low_one (a : TfcTf000.Parameters) : low a 1 = 0 := by simp [low]
@[simp] lemma high_one (a : TfcTf000.Parameters) : high a 1 = 2 := by simp [high]
lemma low_c (a : TfcTf000.Parameters) : Continuous (low a) := by unfold low; fun_prop
lemma high_c (a : TfcTf000.Parameters) : Continuous (high a) := by unfold high; fun_prop

namespace View
variable (v : View a) {p : Continue.T} {f : E}

def good (p : Continue.T) (f : E) := GoodMN a (low a p) (high a p) v.T v.U f
def lam (p : Continue.T) (f : E) := scale v.M v.U (zeta a) (low a p) (high a p) f
def kap (p : Continue.T) (f : E) := coeff a v.M (low a p) (high a p) f
def residual (p : Continue.T) (f : E) := G v.M v.U (zeta a) (low a p) (high a p) f
def linear (p : Continue.T) (f : E) :=
  derivative v.M (v.lam p f • v.U) f (makeL (low a p) (high a p) f) (v.kap p f)
def approx (p : Continue.T) (f : E) :=
  Approximation (v.lam p f • v.U) (makeL (low a p) (high a p) f) f (low a p)

include v
lemma lowP (p : Continue.T) : 0 ≤ low a p :=
  mul_nonneg (sub_nonneg.mpr p.property.2) (div_nonneg (by norm_num) v.ha.p_pos.le)
lemma lowUpper (p : Continue.T) : low a p ≤ 2/a.p :=
  mul_le_of_le_one_left (div_nonneg (by norm_num) v.ha.p_pos.le) (sub_le_self _ p.property.1)
lemma lowL (p : Continue.T) : low a p < 1 :=
  (v.lowUpper p).trans_lt ((div_lt_one v.ha.p_pos).mpr v.hp)
lemma lowS (hp : p ≠ 1) : 0 < low a p :=
  mul_pos (sub_pos.mpr (lt_of_le_of_ne p.property.2 (fun h => hp (Subtype.ext h))))
    (div_pos (by norm_num) v.ha.p_pos)
lemma highFloor (p : Continue.T) : a.q/a.p ≤ high a p := by
  unfold high
  have b := mul_nonneg p.property.1 (sub_nonneg.mpr ((div_le_iff₀ v.ha.p_pos).mpr v.hq))
  linarith only [b]
lemma highL (p : Continue.T) : 1 < high a p :=
  ((one_lt_div v.ha.p_pos).mpr v.ha.q_gt_p).trans_le (v.highFloor p)
lemma highU (p : Continue.T) : high a p ≤ 2 := by
  unfold high
  have b := mul_nonneg (sub_nonneg.mpr p.property.2) (sub_nonneg.mpr ((div_le_iff₀ v.ha.p_pos).mpr v.hq))
  linarith only [b]
lemma sep (p : Continue.T) : low a p ≠ high a p := ((v.lowL p).trans (v.highL p)).ne

lemma state (hg : v.good p f) : State a v.M v.U (low a p) (high a p) f :=
  base_state v.ha v.he v.hT v.hU v.av hg

lemma smooth (hg : v.good p f) : Continue.Small v.residual p f (v.linear p f) := by
  have s := v.state hg
  exact equation_small (ContactScale.symmetric v.ha v.he v.hU v.av)
    (low_c a).continuousAt (high_c a).continuousAt (v.sep p) s.floor s.inter.ne' rfl
    (s.derivative_id v.ha) s.force

lemma contAt (hg : v.good p f) : ContinuousAt (fun t => v.residual t f) p := by
  have c := G_cont (low_c a).continuousAt (high_c a).continuousAt (v.sep p)
    (v.state hg).inter.ne' (zeta a)
  have h : ContinuousAt (fun t : Continue.T => (t,f)) p := continuousAt_id.prodMk continuousAt_const
  have z := c.comp_of_eq h rfl
  exact z

lemma regular' (hg : v.good p f) (anti : StrictAnti f) (app : p ≠ 1 → v.approx p f) :
    Function.Bijective (v.linear p f) := by
  have s := v.state hg
  by_cases hp : p = 1
  · subst p
    rw [low_one,high_one] at s
    unfold linear lam kap
    rw [low_one,high_one]
    exact terminal_regular v.ha v.he v.hU v.av s
  exact s.inverse v.ha v.h2 v.he v.hU v.av (v.lowS hp) (v.lowL p) (v.highL p)
    (v.highU p) anti (app hp)

lemma unique (K : IsCompact {z : Continue.T × E | v.good z.1 z.2})
    (W : ∀ p f, v.good p f → p ≠ 1 →
      ∀ᶠ z : Continue.T × E in 𝓝 (p,f), v.residual z.1 z.2 = 0 → v.good z.1 z.2)
    (anti : ∀ p f, v.good p f → StrictAnti f)
    (app : ∀ p f, v.good p f → p ≠ 1 → v.approx p f) :
    ∀ p f g, v.good p f → v.good p g → f = g := by
  refine Continue.unique_end v.residual K (fun _ _ h => (v.state h).zero) W
    (fun _ _ h => v.contAt h) ?_ ?_
  · intro p f h
    exact ⟨_,v.regular' h (anti _ _ h) (app _ _ h),v.smooth h⟩
  intro f g hf hg
  have x := v.state hf
  have y := v.state hg
  rw [low_one,high_one] at x y
  exact terminal_unique v.ha v.he v.hU v.av x y (anti _ _ hf) (anti _ _ hg)

end View

theorem reduction (ha : a.IsAdmissible) (h2 : a.alpha < 2) (hp : 2 < a.p) (hq : a.q ≤ 2*a.p)
    (proof : ∀ v : View a, ∀ p f g, v.good p f → v.good p g → f = g)
    {x y : Space a.N → ℝ} (g : TfcTf000.IsGroundState a x) (j : TfcTf000.IsGroundState a y) :
    TfcTf000.TranslationEquivalent x y := by
  apply Variational.reduction hp _ g j
  intro e T U he hT sym comp hU _ f k hf hk
  obtain ⟨M,av⟩ := exists_J a.N
  let v : View a := ⟨ha,h2,hp,hq,e,T,U,M,he,hT,sym,comp,hU,av⟩
  apply proof v 0 f k
  · simpa only [View.good,low_zero,high_zero] using hf
  · simpa only [View.good,low_zero,high_zero] using hk
end Contact
end

theorem Conjectures.Tfc.NightPath : (
by
  classical
  exact
    let I := Set.Icc (0:ℝ) 1
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (Good : I → E → Prop) (G : I → E → E),
    IsCompact {p : I × E | Good p.1 p.2} →
    (∀ t z, Good t z → G t z = 0) →
    (∀ t z, Good t z → t ≠ 1 → ∀ᶠ p : I × E in nhds (t,z), G p.1 p.2 = 0 → Good p.1 p.2) →
    (∀ t z, Good t z → ContinuousAt (fun s => G s z) t) →
    (∀ t z, Good t z → ∃ L : E →L[ℝ] E, Function.Bijective L ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ p : I × E × E in nhds (t,z,z),
        ‖G p.1 p.2.1 - G p.1 p.2.2 - L (p.2.1 - p.2.2)‖ ≤ ε * ‖p.2.1 - p.2.2‖) →
    (∀ x y, Good 1 x → Good 1 y → x = y) →
    ∀ t x y, Good t x → Good t y → x = y
) := by
  intro I E _ _ _ Good G
  exact Continue.unique_end (Good:=Good) G
