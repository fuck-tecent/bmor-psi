import Mathlib
import Conjectures.Tfc.Tf001

section
section
noncomputable section
open MeasureTheory Filter Topology
namespace Spectral079

section Rank

variable {H W : Type} [AddCommGroup H] [Module ℝ H] [AddCommGroup W] [Module ℝ W]

theorem negative_rank (Q : H → ℝ) (T : H →ₗ[ℝ] W)
    (htan : ∀ x, T x = 0 → 0 ≤ Q x)
    (M : Submodule ℝ H) (hM : ∀ x ∈ M, x ≠ 0 → Q x < 0) :
    Module.rank ℝ M ≤ Module.rank ℝ W := by
  let F := T.comp M.subtype
  apply F.rank_le_of_injective
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  apply Subtype.ext
  by_contra h
  exact (hM f f.property h).not_ge (htan f hf)

theorem negative_rank_d {d : ℕ} (Q : H → ℝ) (T : H →ₗ[ℝ] (Fin d → ℝ))
    (htan : ∀ x, T x = 0 → 0 ≤ Q x)
    (M : Submodule ℝ H) (hM : ∀ x ∈ M, x ≠ 0 → Q x < 0) :
    Module.rank ℝ M ≤ d := by
  simpa only [rank_fun', Fintype.card_fin] using negative_rank Q T htan M hM

theorem negative_rank_one (Q : H → ℝ) (T : H →ₗ[ℝ] ℝ)
    (htan : ∀ x, T x = 0 → 0 ≤ Q x)
    (M : Submodule ℝ H) (hM : ∀ x ∈ M, x ≠ 0 → Q x < 0) :
    Module.rank ℝ M ≤ 1 := by
  simpa only [Module.rank_self] using negative_rank Q T htan M hM

end Rank

section Moments

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def cFirst (p : ℝ) (A B : H →ₗ[ℝ] ℝ) (x : H) : ℝ := (A x + B x)/p
def dFirst (A B : H →ₗ[ℝ] ℝ) (x : H) : ℝ := 2*(A x + B x)
def pFirst (N α p : ℝ) (A B : H →ₗ[ℝ] ℝ) (x : H) : ℝ :=
  N * cFirst p A B x - (N+α) * dFirst A B x / (2*p)

theorem tangent_eq {N α p : ℝ} (hα : 0 < α) (hp : 0 < p)
    (A B : H →ₗ[ℝ] ℝ) (x : H) : pFirst N α p A B x = 0 ↔ (A+B) x = 0 := by
  have he : pFirst N α p A B x = (-α/p)*((A+B) x) := by
    simp only [pFirst,cFirst,dFirst,LinearMap.add_apply]
    ring
  rw [he, mul_eq_zero, or_iff_right (div_ne_zero (neg_ne_zero.mpr hα.ne') hp.ne')]

theorem null_tangent (L : H →ₗ[ℝ] H) (hL : L.IsSymmetric)
    (T : H →ₗ[ℝ] ℝ) (htan : ∀ x, T x = 0 → 0 ≤ inner ℝ x (L x))
    (r : H) (hr : inner ℝ r (L r) < 0) (x : H) (hx : L x = 0) : T x = 0 := by
  let w := (T r) • x - (T x) • r
  have hw : T w = 0 := by simp only [w,map_sub,map_smul,smul_eq_mul]; ring
  have hxr : inner ℝ x (L r) = 0 := by rw [← hL x r, hx, inner_zero_left]
  have he : inner ℝ w (L w) = T x ^ 2 * inner ℝ r (L r) := by
    simp only [w,map_sub,map_smul,hx,smul_zero,zero_sub,inner_sub_left,inner_neg_right,
      real_inner_smul_left,real_inner_smul_right,hxr]
    ring
  by_contra h
  exact (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h) hr).not_ge (he ▸ htan w hw)

theorem rho_negative {m n : ℝ} (hm : m < 2) (hn : n < 2)
    (A B : H →ₗ[ℝ] ℝ) (L : H →ₗ[ℝ] H) (r : H)
    (ha : 0 < A r) (hb : 0 ≤ B r)
    (hρ : ∀ x, inner ℝ x (L r) = (m-2)*A x + (n-2)*B x) :
    inner ℝ r (L r) < 0 := by
  rw [hρ]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos (sub_neg.mpr hm) ha)
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn.le) hb)

theorem two_null_moments {m n : ℝ} (hmn : m ≠ n)
    (A B : H →ₗ[ℝ] ℝ) (L : H →ₗ[ℝ] H) (hL : L.IsSymmetric)
    (htan : ∀ x, (A+B) x = 0 → 0 ≤ inner ℝ x (L x))
    (r : H) (hr : inner ℝ r (L r) < 0)
    (hρ : ∀ x, inner ℝ x (L r) = (m-2)*A x + (n-2)*B x)
    (x : H) (hx : L x = 0) : A x = 0 ∧ B x = 0 := by
  have hx1 := null_tangent L hL (A+B) htan r hr x hx
  rw [LinearMap.add_apply] at hx1
  have hx2 := hρ x
  rw [← hL x r, hx, inner_zero_left] at hx2
  have h0 : (m-n)*A x = 0 := by
    linarith only [congrArg (fun y : ℝ => (n-2)*y) hx1, hx2]
  have ha := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hmn)
  exact ⟨ha, by linarith⟩

end Moments

section Radial

variable {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] (μ : Measure X)

def radial : Submodule ℝ (Lp ℝ 2 μ) := by
  refine Submodule.ofLinearComb {f | ∃ g : ℝ → ℝ, ∀ᵐ x ∂μ, f x = g ‖x‖}
    ⟨0,fun _ => 0,Lp.coeFn_zero ℝ 2 μ⟩ ?_
  rintro f ⟨a,ha⟩ g ⟨b,hb⟩ c d
  refine ⟨fun r => c • a r + d • b r, ?_⟩
  filter_upwards [ha,hb,Lp.coeFn_add (c • f) (d • g),Lp.coeFn_smul c f,Lp.coeFn_smul d g]
    with x hx hy hz hc hd
  rw [hz,Pi.add_apply,hc,hd,Pi.smul_apply,Pi.smul_apply,hx,hy]

theorem radial_closed : IsClosed (radial μ : Set (Lp ℝ 2 μ)) := by
  apply IsSeqClosed.isClosed
  intro f u hf hu
  have h : ∀ n, ∃ g : ℝ → ℝ, ∀ᵐ x ∂μ, f n x = g ‖x‖ := hf
  choose g hg using h
  obtain ⟨s, -, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  refine ⟨fun r => limUnder atTop (fun n => g (s n) r), ?_⟩
  filter_upwards [hs, ae_all_iff.mpr hg] with x hu' hg'
  have hlim : Tendsto (fun n => g (s n) ‖x‖) atTop (𝓝 (u x)) :=
    hu'.congr' (Eventually.of_forall fun n => hg' (s n))
  exact hlim.limUnder_eq.symm

instance radial_complete : CompleteSpace (radial μ) :=
  (radial_closed μ).completeSpace_coe

end Radial

section Weights

variable {X : Type} [MeasurableSpace X] {μ : Measure X} (H : Submodule ℝ (Lp ℝ 2 μ))

def moment (w : X → ℝ) (hw : MemLp w 2 μ) : H →ₗ[ℝ] ℝ :=
  (innerₗ (Lp ℝ 2 μ) (hw.toLp w)).comp H.subtype

theorem moment_apply (w : X → ℝ) (hw : MemLp w 2 μ) (f : H) :
    moment H w hw f = ∫ x, w x * f.val x ∂μ := by
  change inner ℝ (hw.toLp w) f.val = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx]

theorem moment_pos (hμ : μ ≠ 0) (w : X → ℝ) (hw : MemLp w 2 μ)
    (hw0 : ∀ᵐ x ∂μ, 0 < w x) (f : H) (hf : ∀ᵐ x ∂μ, 0 < f.val x) :
    0 < moment H w hw f := by
  rw [moment_apply]
  have hi : Integrable (fun x => w x * f.val x) μ := hw.integrable_mul (Lp.memLp _)
  have hp : ∀ᵐ x ∂μ, 0 < w x * f.val x := by
    filter_upwards [hw0,hf] with x hx hy using mul_pos hx hy
  have hn : 0 ≤ᵐ[μ] (fun x => w x * f.val x) := hp.mono fun _ hx => hx.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
  have : (ae μ).NeBot := ae_neBot.mpr hμ
  obtain ⟨x,hx,hy⟩ := (hp.and hz).exists
  exact hx.ne' hy

theorem pairing_of_ae {A B : X → ℝ} (ha : MemLp A 2 μ) (hb : MemLp B 2 μ)
    (a b : ℝ) (y : H) (hy : ∀ᵐ t ∂μ, y.val t = a*A t + b*B t) (x : H) :
    inner ℝ x y = a * moment H A ha x + b * moment H B hb x := by
  have hA : Integrable (fun t => A t * x.val t) μ := ha.integrable_mul (Lp.memLp _)
  have hB : Integrable (fun t => B t * x.val t) μ := hb.integrable_mul (Lp.memLp _)
  rw [real_inner_comm]
  change inner ℝ y.val x.val = _
  rw [MeasureTheory.L2.inner_def, moment_apply, moment_apply,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hA.const_mul a)
      (hB.const_mul b)]
  apply integral_congr_ae
  filter_upwards [hy] with t ht
  rw [Real.inner_apply,ht]
  ring

end Weights

section Crossing

variable {X : Type} [MeasurableSpace X] {μ : Measure X} (H : Submodule ℝ (Lp ℝ 2 μ))

def OneCrossing (A B : X → ℝ) (f : H) : Prop :=
  ∃ c : ℝ, (∀ᵐ x ∂μ, B x = c * A x → f.val x = 0) ∧
   ((∀ᵐ x ∂μ, 0 ≤ (B x - c * A x) * f.val x) ∨
    (∀ᵐ x ∂μ, (B x - c * A x) * f.val x ≤ 0))

theorem two_moments_crossing {A B : X → ℝ} (ha : MemLp A 2 μ) (hb : MemLp B 2 μ)
    (f : H) (hcross : OneCrossing H A B f)
    (ha0 : moment H A ha f = 0) (hb0 : moment H B hb f = 0) : f = 0 := by
  obtain ⟨c,hc,hs⟩ := hcross
  let g := fun x => (B x - c * A x) * f.val x
  have hi : Integrable g μ := (hb.sub (ha.const_mul c)).integrable_mul (Lp.memLp _)
  have hiA : Integrable (fun x => A x * f.val x) μ := ha.integrable_mul (Lp.memLp _)
  have hiB : Integrable (fun x => B x * f.val x) μ := hb.integrable_mul (Lp.memLp _)
  rw [moment_apply] at ha0 hb0
  have hzero : (∫ x, g x ∂μ) = 0 := by
    simp only [g, sub_mul, mul_assoc c]
    rw [integral_sub hiB (hiA.const_mul c),integral_const_mul,ha0,hb0,mul_zero,sub_zero]
  have hz : g =ᵐ[μ] 0 := by
    rcases hs with h|h
    · exact (integral_eq_zero_iff_of_nonneg_ae (show 0 ≤ᵐ[μ] g from h) hi).mp hzero
    · have hn : 0 ≤ᵐ[μ] -g := h.mono fun _ hx => neg_nonneg.mpr hx
      have hnz := (integral_eq_zero_iff_of_nonneg_ae hn hi.neg).mp (by
        simp only [Pi.neg_apply, integral_neg,hzero,neg_zero])
      filter_upwards [hnz] with x hx
      exact neg_eq_zero.mp hx
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hz,hc,Lp.coeFn_zero ℝ 2 μ] with x hx hy h0
  change (B x - c * A x) * f.val x = 0 at hx
  change f.val x = (0 : Lp ℝ 2 μ) x
  rw [h0]
  exact (mul_eq_zero.mp hx).elim (fun e => hy (sub_eq_zero.mp e)) id

end Crossing

section Operator

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem invert_of_closed (L : H →L[ℝ] H) (hL : L.toLinearMap.IsSymmetric)
    (hcl : IsClosed (Set.range L)) (hker : ∀ x, L x = 0 → x = 0) :
    ∃ T : H ≃L[ℝ] H, ∀ x, T x = L x := by
  have hk : LinearMap.ker L.toLinearMap = ⊥ := LinearMap.ker_eq_bot'.mpr hker
  have hc : IsClosed (LinearMap.range L.toLinearMap : Set H) := hcl
  have : CompleteSpace (LinearMap.range L.toLinearMap) := hc.completeSpace_coe
  have hs : LinearMap.range L.toLinearMap = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp (hL.orthogonal_range.trans hk)
  exact ⟨ContinuousLinearEquiv.ofBijective L hk hs, fun _ => rfl⟩
end Operator

section Density

variable {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] {μ : Measure X}

def weight (m : ℝ) (ρ : X → ℝ) (t : X) : ℝ := (ρ t)^(m-1)

def coeff (m n : ℝ) (ρ : X → ℝ) (t : X) : ℝ :=
  (m-1)*(ρ t)^(m-2) + (n-1)*(ρ t)^(n-2)

theorem euler_density {p q u W : ℝ} (hp : 0 < p) (hu : 0 < u)
    (heu : u + u^(q-1) = W * u^(p-1)) :
    W = (u^p)^(2/p-1) + (u^p)^(q/p-1) := by
  rw [← Real.rpow_mul hu.le, ← Real.rpow_mul hu.le]
  apply mul_right_cancel₀ (Real.rpow_pos_of_pos hu (p-1)).ne'
  rw [add_mul, ← Real.rpow_add hu, ← Real.rpow_add hu,
    show p*(2/p-1)+(p-1) = 1 by field_simp; ring,
    show p*(q/p-1)+(p-1) = q-1 by field_simp; ring, Real.rpow_one]
  exact heu.symm

theorem parameters {N α p q : ℝ} (hα : 0 < α) (hN : α < N) (hp : 2 < p)
    (hl : 2*N*p/(N+α) < q) (hu : q ≤ 2*p-2) :
    2/p < 2 ∧ q/p < 2 ∧ 2/p ≠ q/p := by
  have hp0 : 0 < p := by linarith
  have hq : p < q := by
    refine lt_trans ?_ hl
    rw [lt_div_iff₀ (by linarith : 0 < N + α)]
    nlinarith [mul_pos (sub_pos.mpr hN) hp0]
  exact ⟨(div_lt_iff₀ hp0).mpr (by linarith),
    (div_lt_iff₀ hp0).mpr (by linarith), (div_lt_div_of_pos_right (hp.trans hq) hp0).ne⟩

theorem on_density {K ρ : X → ℝ} {m n : ℝ} (hρ : ∀ᵐ t ∂μ, 0 < ρ t)
    (heu : ∀ᵐ t ∂μ, (∫ y, K (t-y)*ρ y ∂μ) = weight m ρ t + weight n ρ t)
    (r y : radial μ) (hr : ∀ᵐ t ∂μ, r.val t = ρ t)
    (hy : ∀ᵐ t ∂μ, y.val t = coeff m n ρ t * r.val t -
      ∫ z, K (t-z) * r.val z ∂μ) :
    ∀ᵐ t ∂μ, y.val t = (m-2)*weight m ρ t + (n-2)*weight n ρ t := by
  filter_upwards [hρ,heu,hr,hy] with t ht he hrt hyt
  have heq : (∫ z, K (t-z) * r.val z ∂μ) = ∫ z, K (t-z)*ρ z ∂μ := by
    apply integral_congr_ae
    filter_upwards [hr] with z hz
    rw [hz]
  have hs (a : ℝ) : (ρ t)^(a-2) * ρ t = weight a ρ t := by
    rw [← Real.rpow_add_one ht.ne',show a-2+1=a-1 by ring]
    rfl
  rw [hyt,heq,he,hrt,coeff,add_mul,mul_assoc,mul_assoc (n-1),hs,hs]
  ring

theorem spectral {K ρ : X → ℝ} {N α p q : ℝ} (hμ : μ ≠ 0)
    (hα : 0 < α) (hN : α < N) (hp : 2 < p)
    (hl : 2*N*p/(N+α) < q) (hu : q ≤ 2*p-2)
    (hρ : ∀ᵐ t ∂μ, 0 < ρ t)
    (ha : MemLp (weight (2/p) ρ) 2 μ) (hb : MemLp (weight (q/p) ρ) 2 μ)
    (heu : ∀ᵐ t ∂μ, (∫ y, K (t-y)*ρ y ∂μ) = weight (2/p) ρ t + weight (q/p) ρ t)
    (r : radial μ) (hr : ∀ᵐ t ∂μ, r.val t = ρ t)
    (L : radial μ →L[ℝ] radial μ) (hL : L.toLinearMap.IsSymmetric)
    (hcl : IsClosed (Set.range L))
    (hact : ∀ f : radial μ, ∀ᵐ t ∂μ, (L f).val t =
      coeff (2/p) (q/p) ρ t * f.val t - ∫ z, K (t-z) * f.val z ∂μ)
    (htan : ∀ f : radial μ, pFirst N α p (moment (radial μ) _ ha)
      (moment (radial μ) _ hb) f = 0 → 0 ≤ inner ℝ f (L f))
    (hcross : ∀ f : radial μ, L f = 0 →
      OneCrossing (radial μ) (weight (2/p) ρ) (weight (q/p) ρ) f) :
    ∃ H : Submodule ℝ (Lp ℝ 2 μ),
      (∀ f : Lp ℝ 2 μ, f ∈ H ↔ ∃ g : ℝ → ℝ, ∀ᵐ t ∂μ, f t = g ‖t‖) ∧
      ∃ T : H ≃L[ℝ] H,
        (∀ f : H, ∀ᵐ t ∂μ, (T f).val t =
          coeff (2/p) (q/p) ρ t * f.val t - ∫ z, K (t-z) * f.val z ∂μ) ∧
        (∃ f : H, inner ℝ f (T f) < 0) ∧
        (∀ M : Submodule ℝ H, (∀ f ∈ M, f ≠ 0 → inner ℝ f (T f) < 0) →
          Module.rank ℝ M ≤ 1) := by
  let A := moment (radial μ) _ ha
  let B := moment (radial μ) _ hb
  obtain ⟨hm,hn,hmn⟩ := parameters hα hN hp hl hu
  have hp0 : 0 < p := by linarith
  have hrp : ∀ᵐ t ∂μ, 0 < r.val t := by
    filter_upwards [hr,hρ] with t ht ht' using ht.symm ▸ ht'
  have ha' : 0 < A r := moment_pos _ hμ _ ha
    (hρ.mono fun t ht => Real.rpow_pos_of_pos ht _) r hrp
  have hb' : 0 < B r := moment_pos _ hμ _ hb
    (hρ.mono fun t ht => Real.rpow_pos_of_pos ht _) r hrp
  have he := pairing_of_ae _ ha hb (2/p-2) (q/p-2) (L r)
    (on_density hρ heu r (L r) hr (hact r))
  have hneg : inner ℝ r (L r) < 0 :=
    rho_negative hm hn A B L.toLinearMap r ha' hb'.le he
  have ht : ∀ f : radial μ, (A+B) f = 0 → 0 ≤ inner ℝ f (L f) :=
    fun f hf => htan f ((tangent_eq hα hp0 A B f).mpr hf)
  have hk : ∀ f, L f = 0 → f = 0 := by
    intro f hf
    obtain ⟨h1,h2⟩ := two_null_moments hmn A B L.toLinearMap hL ht r hneg he f hf
    exact two_moments_crossing _ ha hb f (hcross f hf) h1 h2
  obtain ⟨T,hT⟩ := invert_of_closed L hL hcl hk
  refine ⟨radial μ, fun _ => Iff.rfl, T, ?_, ⟨r, by rw [hT]; exact hneg⟩, ?_⟩
  · intro f
    rw [hT]
    exact hact f
  · apply negative_rank_one _ (A+B)
    intro f hf
    rw [hT]
    exact ht f hf

end Density
end Spectral079
end
end

section
noncomputable section
open MeasureTheory Filter Topology
namespace Spectral079

theorem restored_comparison {N α p C₀ D₀ C D r : ℝ}
    (hN : 0 < N) (hα : 0 < α) (hp : 0 < p)
    (hc : 0 < C₀) (hd : 0 < D₀) (hC : 0 < C) (hD : 0 < D) (hr : 0 < r)
    (hp₀ : N*C₀ - (N+α)*D₀/(2*p) = 0)
    (hpr : N*(r^N*C) - (N+α)*(r^(N+α)*D)/(2*p) = 0)
    (hle : C₀ - D₀/(2*p) ≤ r^N*C - r^(N+α)*D/(2*p)) :
    D/D₀ ≤ (C/C₀)^(1+α/N) := by
  have h₀ : (2*p*N)*C₀ = (N+α)*D₀ := by
    field_simp at hp₀
    linarith
  have h₁ : (2*p*N)*(r^N*C) = (N+α)*(r^(N+α)*D) := by
    field_simp at hpr
    linarith
  have h₂ : C₀ ≤ r^N*C := by
    apply le_of_mul_le_mul_left _ hα
    field_simp at hle
    apply le_of_mul_le_mul_left _ (show 0 < 2*p by positivity)
    linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ N+α by positivity),h₀,h₁]
  have h₃ : (D/D₀) * r^α = C/C₀ := by
    rw [Real.rpow_add hr] at h₁
    field_simp
    apply mul_left_cancel₀ (show (N+α)*r^N ≠ 0 by positivity)
    linarith only [congrArg (fun t : ℝ => t*C₀) h₁, congrArg (fun t : ℝ => t*(r^N*C)) h₀]
  have h₄ : 1 ≤ r^N*(C/C₀) := by
    rw [← mul_div_assoc,one_le_div hc]
    exact h₂
  have h₅ := Real.one_le_rpow h₄ (show 0 ≤ α/N by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hr.le,
    mul_div_cancel₀ _ hN.ne'] at h₅
  rw [Real.rpow_add (by positivity : 0 < C/C₀), Real.rpow_one,← h₃, mul_assoc]
  rw [h₃]
  exact le_mul_of_one_le_right (by positivity) h₅

theorem jet_bound {N α p c d C₀ D₀ : ℝ} {C D : ℝ → ℝ}
    (hN : 0 < N) (hα : 0 < α) (hp : 0 < p) (hc : 0 < C₀) (hd : 0 < D₀)
    (hP : N*C₀ - (N+α)*D₀/(2*p) = 0)
    (hc₀ : C 0 = C₀) (hd₀ : D 0 = D₀)
    (hC : HasDerivWithinAt C (c/(2*p)) (Set.Ioi 0) 0)
    (hD : HasDerivWithinAt D d (Set.Ioi 0) 0)
    (hb : ∀ᶠ s in 𝓝[>] (0:ℝ), D s/D₀ ≤ (C s/C₀)^(1+α/N)) : 0 ≤ c-d := by
  have hq := (hC.div_const C₀).rpow_const (p := 1+α/N) (Or.inl (by
    rw [hc₀,div_self hc.ne']; norm_num))
  have hl := (hD.div_const D₀)
  have hu := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hq
  have hv := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hl
  have h := le_of_tendsto_of_tendsto hv hu (by
    filter_upwards [hb,self_mem_nhdsWithin] with s hs hs'
    rw [slope_def_field,slope_def_field,hc₀,hd₀,div_self hc.ne',div_self hd.ne',Real.one_rpow]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hs 1) (sub_nonneg.mpr (le_of_lt hs')))
  simp only [hc₀,div_self hc.ne',Real.one_rpow,mul_one] at h
  have he : D₀ = 2*p*N*C₀/(N+α) := by
    field_simp at hP ⊢
    linarith
  rw [he] at h
  field_simp at h
  exact sub_nonneg.mpr h


section Approximation

variable {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] {μ : Measure X}

def bounded (f : radial μ) : Prop := ∃ C : ℝ, ∀ᵐ x ∂μ, |f.val x| ≤ C

theorem radial_density (f : radial μ) :
    ∃ g : ℕ → radial μ, (∀ k, bounded (g k)) ∧ Tendsto g atTop (𝓝 f) := by
  let cut (k : ℕ) (a : ℝ) := if |a| ≤ (k:ℝ) then a else 0
  let F (k : ℕ) (x : X) := cut k (f.val x)
  have hm (k : ℕ) : MemLp (F k) 2 μ := by
    have hc : Measurable (cut k) := by
      unfold cut
      exact measurable_id.ite (measurableSet_le measurable_id.abs measurable_const) measurable_const
    apply (Lp.memLp f.val).mono (hc.comp_aemeasurable (Lp.memLp f.val).aemeasurable).aestronglyMeasurable
    filter_upwards with x
    simp only [Function.comp_apply,cut]
    split <;> simp
  have hr (k : ℕ) : (hm k).toLp (F k) ∈ radial μ := by
    obtain ⟨a,ha⟩ := f.property
    refine ⟨fun r => cut k (a r), ?_⟩
    filter_upwards [(hm k).coeFn_toLp,ha] with x hx hx'
    simp only [hx,F,hx']
  let g (k : ℕ) : radial μ := ⟨(hm k).toLp (F k),hr k⟩
  refine ⟨g, ?_, ?_⟩
  · intro k
    refine ⟨k, ?_⟩
    filter_upwards [(hm k).coeFn_toLp] with x hx
    change |((hm k).toLp (F k)) x| ≤ (k:ℝ)
    simp only [hx,F,cut]
    split
    · assumption
    · simp
  let D (k : ℕ) (x : X) := (F k x - f.val x)^2
  have hlim : Tendsto (fun k => ∫ x, D k x ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => f.val x ^ 2)
    · exact fun k => ((hm k).sub (Lp.memLp f.val)).integrable_sq.aestronglyMeasurable
    · exact (Lp.memLp f.val).integrable_sq
    · intro k
      filter_upwards with x
      simp only [Real.norm_eq_abs,D,F,cut,abs_of_nonneg (sq_nonneg (_ : ℝ))]
      split <;> simp [sq_nonneg]
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      obtain ⟨N,hN⟩ := exists_nat_gt |f.val x|
      filter_upwards [eventually_ge_atTop N] with k hk
      have hb : |f.val x| ≤ (k:ℝ) := hN.le.trans (Nat.cast_le.mpr hk)
      simp [D,F,cut,hb]
  rw [integral_zero] at hlim
  have he (k : ℕ) : ‖(g k).val - f.val‖^2 = ∫ x, D k x ∂μ := by
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (g k).val f.val,(hm k).coeFn_toLp] with x hx hx'
    have hx'' : (g k).val x = F k x := hx'
    simp only [Real.inner_apply,hx,Pi.sub_apply,hx'',D,sq]
  rw [tendsto_subtype_rng,tendsto_iff_norm_sub_tendsto_zero]
  have hu := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  simpa only [Function.comp_def,← he, Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hu

theorem extend_tangent (T : radial μ →ₗ[ℝ] ℝ) (hc : Continuous T)
    (r : radial μ) (hr : bounded r) (hT : T r ≠ 0)
    (L : radial μ →L[ℝ] radial μ)
    (ht : ∀ f : radial μ, bounded f → T f = 0 → 0 ≤ inner ℝ f (L f)) :
    ∀ f : radial μ, T f = 0 → 0 ≤ inner ℝ f (L f) := by
  intro f hf
  obtain ⟨g,hg,hlim⟩ := radial_density f
  let c := fun k => T (g k) / T r
  let v := fun k => g k - c k • r
  have hv : Tendsto v atTop (𝓝 f) := by
    have hcl : Tendsto c atTop (𝓝 0) := by
      simpa only [Function.comp_def,hf,zero_div,c] using
        ((hc.continuousAt.tendsto.comp hlim).div_const (T r))
    simpa only [zero_smul,sub_zero,v] using hlim.sub (hcl.smul (tendsto_const_nhds (x := r)))
  refine ge_of_tendsto (hv.inner (L.continuous.continuousAt.tendsto.comp hv)) ?_
  filter_upwards with k
  apply ht
  · obtain ⟨C,hC⟩ := hg k
    obtain ⟨D,hD⟩ := hr
    refine ⟨C + |c k| * D, ?_⟩
    filter_upwards [hC,hD,Lp.coeFn_sub (g k).val (c k • r.val),Lp.coeFn_smul (c k) r.val]
      with x hx hy hz hw
    change |((g k).val - c k • r.val) x| ≤ _
    rw [hz,Pi.sub_apply,hw,Pi.smul_apply,smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact add_le_add hx (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  · simp only [v,map_sub,map_smul,smul_eq_mul,c,div_mul_cancel₀ _ hT,sub_self]

end Approximation

section Test

variable {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] {μ : Measure X}

/-- The path parameter is the square of the size of a bounded density perturbation. -/
def RestoredJet (N α p C₀ D₀ Q : ℝ) : Prop :=
  ∃ (C : ℝ → ℝ) (c d : ℝ),
    C 0 = C₀ ∧ HasDerivWithinAt C (c/(2*p)) (Set.Ioi 0) 0 ∧
    Q = c - d ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < C s ∧ 0 < D₀ + s*d ∧ ∃ r : ℝ, 0 < r ∧
      N*(r^N*C s) - (N+α)*(r^(N+α)*(D₀+s*d))/(2*p) = 0 ∧
      C₀ - D₀/(2*p) ≤ r^N*C s - r^(N+α)*(D₀+s*d)/(2*p)

theorem restored_jet_nonneg {N α p C₀ D₀ Q : ℝ}
    (hN : 0 < N) (hα : 0 < α) (hp : 0 < p) (hc : 0 < C₀) (hd : 0 < D₀)
    (hP : N*C₀ - (N+α)*D₀/(2*p) = 0)
    (hj : RestoredJet N α p C₀ D₀ Q) : 0 ≤ Q := by
  obtain ⟨C,c,d,h0,hC,hQ,hm⟩ := hj
  rw [hQ]
  have hD : HasDerivWithinAt (fun s : ℝ => D₀+s*d) d (Set.Ioi 0) 0 := by
    apply HasDerivAt.hasDerivWithinAt
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const d).const_add D₀
  refine jet_bound hN hα hp hc hd hP h0 (by simp) hC hD ?_
  filter_upwards [hm] with s hs
  obtain ⟨hs₁,hs₂,r,hr,hrp,hle⟩ := hs
  exact restored_comparison hN hα hp hc hd hs₁ hs₂ hr hP hrp hle

theorem restored_tangent {N α p C₀ D₀ : ℝ}
    (hN : 0 < N) (hα : 0 < α) (hp : 0 < p) (hc : 0 < C₀) (hd : 0 < D₀)
    (hP : N*C₀ - (N+α)*D₀/(2*p) = 0)
    {A B : X → ℝ} (ha : MemLp A 2 μ) (hb : MemLp B 2 μ)
    (r : radial μ) (hr : bounded r)
    (hT : (moment (radial μ) A ha + moment (radial μ) B hb) r ≠ 0)
    (L : radial μ →L[ℝ] radial μ)
    (hpath : ∀ f : radial μ, bounded f →
      (moment (radial μ) A ha + moment (radial μ) B hb) f = 0 →
      RestoredJet N α p C₀ D₀ (inner ℝ f (L f))) :
    ∀ f : radial μ, pFirst N α p (moment (radial μ) A ha) (moment (radial μ) B hb) f = 0 →
      0 ≤ inner ℝ f (L f) := by
  let T := moment (radial μ) A ha + moment (radial μ) B hb
  have hcont : Continuous T := by
    change Continuous (fun f : radial μ =>
      inner ℝ (ha.toLp A) f.val + inner ℝ (hb.toLp B) f.val)
    exact (continuous_const.inner continuous_subtype_val).add
      (continuous_const.inner continuous_subtype_val)
  intro f hf
  apply extend_tangent T hcont r hr hT L _ f ((tangent_eq hα hp _ _ f).mp hf)
  exact fun x hx ht => restored_jet_nonneg hN hα hp hc hd hP (hpath x hx ht)

end Test
end Spectral079
end
end

section
open MeasureTheory Filter Topology Metric

noncomputable section
namespace Spectral079

section Compact

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem compact_closed (L J K : H →L[ℝ] H) (hK : IsCompactOperator K)
    (hparam : ∀ f : H, J (L f) + K f = f) (hker : ∀ f : H, L f = 0 → f = 0) :
    IsClosed (Set.range L) := by
  suffices ∃ C : NNReal, ∀ f : H, ‖f‖ ≤ (C:ℝ) * ‖L f‖ by
    obtain ⟨C,hC⟩ := this
    exact (L.antilipschitz_of_bound hC).isClosed_range L.uniformContinuous
  by_contra! h
  have seq (n : ℕ) : ∃ y : H, ‖y‖ = 1 ∧ ‖L y‖ ≤ 1 / ((n:ℝ)+1) := by
    obtain ⟨x,hx⟩ := h ⟨(n:ℝ)+1,by positivity⟩
    change ((n:ℝ)+1)*‖L x‖ < ‖x‖ at hx
    have hx' : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hx
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx'),inv_mul_cancel₀ hx'.ne']
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx'),
      inv_mul_eq_div,div_le_div_iff₀ hx' (by positivity)]
    linarith
  choose u hu hu' using seq
  have hz : Tendsto (fun i => L (u i)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => norm_nonneg _) hu'
  obtain ⟨S,hS,hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := K.toLinearMap) hK 1
  obtain ⟨y,-,φ,hφ,hlim⟩ := hS.tendsto_subseq (x := fun i => K (u i))
    (fun i => hsub ⟨u i, by simp [hu], rfl⟩)
  have hulim : Tendsto (fun i => u (φ i)) atTop (𝓝 y) := by
    have hj := (J.continuous.continuousAt.tendsto.comp (hz.comp hφ.tendsto_atTop)).add hlim
    simpa only [Function.comp_def,map_zero,zero_add,hparam] using hj
  have h1 : ‖y‖ = 1 := tendsto_nhds_unique hulim.norm
    (by simpa only [hu] using (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds))
  have h0 : L y = 0 := tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp hulim)
    (hz.comp hφ.tendsto_atTop)
  simp [hker y h0] at h1

end Compact


section Core

abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

variable {N : ℕ}

def coreMeasure (N : ℕ) (R : ℝ) : Measure (Space N) :=
  volume.restrict (ball 0 R)

theorem core_pos {R : ℝ} (hR : 0 < R) : coreMeasure N R ≠ 0 := by
  intro h
  have hc := congrArg (fun ν : Measure (Space N) => ν Set.univ) h
  simp [coreMeasure] at hc
  exact (measure_ball_pos volume (0 : Space N) hR).ne' hc

instance core_finite (N : ℕ) (R : ℝ) : IsFiniteMeasure (coreMeasure N R) := by
  constructor
  rw [coreMeasure, Measure.restrict_apply_univ]
  exact measure_ball_lt_top

theorem core_euler {R p q : ℝ} {K u : Space N → ℝ}
    (hp : 0 < p) (hpos : ∀ᵐ x ∂volume, 0 ≤ u x)
    (hs : ∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R)
    (he : ∀ᵐ x ∂volume, u x + (u x)^(q-1) =
      (∫ y, K (x-y)*|u y|^p) * (u x)^(p-1)) :
    ∀ᵐ x ∂coreMeasure N R, (∫ y, K (x-y)*(u y)^p ∂coreMeasure N R) =
      weight (2/p) (fun t => (u t)^p) x + weight (q/p) (fun t => (u t)^p) x := by
  unfold coreMeasure
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae hs,ae_restrict_of_ae he]
    with x hx hx' hxe
  have hu := hx'.mpr (mem_ball_zero_iff.mp hx)
  refine Eq.trans ?_ (euler_density hp hu hxe)
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards [hpos] with y hy
    rw [abs_of_nonneg hy]
  · filter_upwards [hs,hpos] with y hy hy' hnot
    have hyn : ¬ 0 < u y := fun h => hnot (mem_ball_zero_iff.mpr (hy.mp h))
    rw [le_antisymm (le_of_not_gt hyn) hy',Real.zero_rpow hp.ne',mul_zero]

theorem core_bounds {R a p : ℝ} {u : Space N → ℝ} (hp : 0 < p) (ha : 0 < a)
    (hlo : ∀ᵐ x ∂coreMeasure N R, a ≤ u x)
    (hu : MemLp u 2 volume)
    (hr : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, u x = g ‖x-0‖) :
    let ρ := fun x => (u x)^p
    (∀ᵐ t ∂coreMeasure N R, 0 < ρ t) ∧
    (∀ m : ℝ, MemLp (weight m ρ) 2 (coreMeasure N R)) ∧
    ∃ r : radial (coreMeasure N R), bounded r ∧ ∀ᵐ t ∂coreMeasure N R, r.val t = ρ t := by
  intro ρ
  obtain ⟨g,hg,he⟩ := hr
  have he' : ∀ᵐ x ∂coreMeasure N R, u x = g ‖x‖ := by
    simp only [sub_zero] at he
    exact ae_restrict_of_ae he
  have hpos : ∀ᵐ x ∂coreMeasure N R, 0 < ρ x :=
    hlo.mono fun _ hx => Real.rpow_pos_of_pos (ha.trans_le hx) _
  have hb : ∀ᵐ t ∂coreMeasure N R, ρ t ∈ Set.Icc (a^p) ((g 0)^p) := by
    filter_upwards [hlo,he'] with x hx hx'
    refine ⟨Real.rpow_le_rpow ha.le hx hp.le, Real.rpow_le_rpow (ha.le.trans hx) ?_ hp.le⟩
    rw [hx']
    exact hg (show (0:ℝ) ∈ Set.Ici (0:ℝ) by simp) (show ‖x‖ ∈ Set.Ici (0:ℝ) from norm_nonneg x) (norm_nonneg x)
  have hm : AEMeasurable ρ (coreMeasure N R) := by
    have hum : AEMeasurable u (coreMeasure N R) := hu.aemeasurable.restrict
    unfold ρ
    fun_prop
  have hmem : MemLp ρ 2 (coreMeasure N R) := by
    apply MemLp.of_bound hm.aestronglyMeasurable ((g 0)^p)
    filter_upwards [hb,hpos] with x hx hxp
    rw [Real.norm_eq_abs,abs_of_pos hxp]
    exact hx.2
  refine ⟨hpos, ?_, ?_⟩
  · intro m
    have hc : ContinuousOn (fun z : ℝ => z^(m-1)) (Set.Icc (a^p) ((g 0)^p)) := by
      exact continuousOn_id.rpow_const (fun z hz =>
        Or.inl ((Real.rpow_pos_of_pos ha p).trans_le hz.1).ne')
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    have hwm : AEMeasurable (weight m ρ) (coreMeasure N R) := by unfold weight; fun_prop
    exact MemLp.of_bound hwm.aestronglyMeasurable B (hb.mono fun x hx => hB (ρ x) hx)
  · have hg' : hmem.toLp ρ ∈ radial (coreMeasure N R) := by
      refine ⟨fun t => (g t)^p, ?_⟩
      filter_upwards [hmem.coeFn_toLp,he'] with x hx hx'
      rw [hx]
      change (u x)^p = _
      rw [hx']
    refine ⟨⟨hmem.toLp ρ,hg'⟩,⟨(g 0)^p,?_⟩,hmem.coeFn_toLp⟩
    filter_upwards [hmem.coeFn_toLp,hb,hpos] with x hx hx' hp'
    change |(hmem.toLp ρ) x| ≤ _
    rw [hx,abs_of_pos hp']
    exact hx'.2
end Core

section Reduction

def AnalyticInput {N : ℕ} (α p q R C₀ D₀ : ℝ) (K u : Space N → ℝ) : Prop :=
  let μ := coreMeasure N R
  let ρ := fun x => (u x)^p
  let A := weight (2/p) ρ
  let B := weight (q/p) ρ
  ∃ L J T : radial μ →L[ℝ] radial μ,
    L.toLinearMap.IsSymmetric ∧ IsCompactOperator T ∧
    (∀ f : radial μ, J (L f) + T f = f) ∧
    (∀ f : radial μ, ∀ᵐ t ∂μ, (L f).val t =
      coeff (2/p) (q/p) ρ t * f.val t - ∫ z, K (t-z) * f.val z ∂μ) ∧
    (∀ f : radial μ, bounded f → (∫ t, (A t + B t) * f.val t ∂μ) = 0 →
      RestoredJet N α p C₀ D₀ (inner ℝ f (L f))) ∧
    (∀ f : radial μ, L f = 0 → OneCrossing (radial μ) A B f)

theorem spectral_from_core {N : ℕ} {α p q R C₀ D₀ : ℝ} {K u : Space N → ℝ}
    (hα : 0 < α) (hN : α < (N:ℝ)) (hp : 2 < p)
    (hl : 2*(N:ℝ)*p/((N:ℝ)+α) < q) (hu : q ≤ 2*p-2)
    (hR : 0 < R) (hs : ∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R)
    (hjump : ∃ a : ℝ, 0 < a ∧ ∀ᵐ x ∂coreMeasure N R, a ≤ u x)
    (hu2 : MemLp u 2 volume) (hun : ∀ᵐ x ∂volume, 0 ≤ u x)
    (hrd : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, u x = g ‖x-0‖)
    (he : ∀ᵐ x ∂volume, u x + (u x)^(q-1) =
      (∫ y, K (x-y)*|u y|^p) * (u x)^(p-1))
    (hc : 0 < C₀) (hP : (N:ℝ)*C₀-((N:ℝ)+α)*D₀/(2*p) = 0)
    (hinput : AnalyticInput α p q R C₀ D₀ K u) :
    let μ := coreMeasure N R
    let ρ := fun x => (u x)^p
    ∃ H : Submodule ℝ (Lp ℝ 2 μ),
      (∀ f : Lp ℝ 2 μ, f ∈ H ↔ ∃ g : ℝ → ℝ, ∀ᵐ t ∂μ, f t = g ‖t‖) ∧
      ∃ T : H ≃L[ℝ] H,
        (∀ f : H, ∀ᵐ t ∂μ, (T f).val t =
          coeff (2/p) (q/p) ρ t * f.val t - ∫ z, K (t-z) * f.val z ∂μ) ∧
        (∃ f : H, inner ℝ f (T f) < 0) ∧
        (∀ M : Submodule ℝ H, (∀ f ∈ M, f ≠ 0 → inner ℝ f (T f) < 0) →
          Module.rank ℝ M ≤ 1) := by
  intro μ ρ
  obtain ⟨a,ha,hlo⟩ := hjump
  have hp0 : 0 < p := by linarith
  have hN0 := hα.trans hN
  have hd : 0 < D₀ := by
    have h : 0 < ((N:ℝ)+α)*D₀/(2*p) := by linarith [mul_pos hN0 hc]
    by_contra! h'
    exact h.not_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h') (by positivity))
  obtain ⟨hρ,hW,r,hrb,hr⟩ := core_bounds hp0 ha hlo hu2 hrd
  obtain ⟨L,J,T,hL,hT,hparam,hact,hpath,hcross⟩ := hinput
  have hμ : μ ≠ 0 := core_pos hR
  have heu := core_euler hp0 hun hs he
  let A := moment (radial μ) _ (hW (2/p))
  let B := moment (radial μ) _ (hW (q/p))
  have hrp : ∀ᵐ t ∂μ, 0 < r.val t := by
    filter_upwards [hr,hρ] with t ht ht' using ht.symm ▸ ht'
  have ha' : 0 < A r := moment_pos _ hμ _ (hW (2/p))
    (hρ.mono fun t ht => Real.rpow_pos_of_pos ht _) r hrp
  have hb' : 0 < B r := moment_pos _ hμ _ (hW (q/p))
    (hρ.mono fun t ht => Real.rpow_pos_of_pos ht _) r hrp
  have hsum : (A+B) r ≠ 0 := (add_pos ha' hb').ne'
  have htan : ∀ f : radial μ, pFirst N α p A B f = 0 → 0 ≤ inner ℝ f (L f) := by
    apply restored_tangent hN0 hα hp0 hc hd hP (hW (2/p)) (hW (q/p)) r hrb hsum L
    intro f hf hfm
    apply hpath f hf
    have hi (m : ℝ) : Integrable (fun t => weight m ρ t * f.val t) μ :=
      (hW m).integrable_mul (Lp.memLp _)
    simp only [LinearMap.add_apply, moment_apply] at hfm
    simp only [add_mul]
    rw [integral_add (hi _) (hi _)]
    exact hfm
  have hcl : IsClosed (Set.range L) := by
    apply compact_closed L J T hT hparam
    obtain ⟨hm,hn,hmn⟩ := parameters hα hN hp hl hu
    have hpair := pairing_of_ae _ (hW (2/p)) (hW (q/p)) (2/p-2) (q/p-2) (L r)
      (on_density hρ heu r (L r) hr (hact r))
    have hneg := rho_negative hm hn A B L.toLinearMap r ha' hb'.le hpair
    have ht : ∀ f : radial μ, (A+B) f = 0 → 0 ≤ inner ℝ f (L f) :=
      fun f hf => htan f ((tangent_eq hα hp0 A B f).mpr hf)
    intro f hf
    obtain ⟨h₁,h₂⟩ := two_null_moments hmn A B L.toLinearMap hL ht r hneg hpair f hf
    exact two_moments_crossing _ (hW _) (hW _) f (hcross f hf) h₁ h₂
  exact spectral hμ hα hN hp hl hu hρ (hW _) (hW _) heu r hr L hL hcl hact htan hcross

end Reduction
end Spectral079
end
end

section
open MeasureTheory Filter
namespace Spectral079

theorem cost_pos {N : ℕ} {u : Space N → ℝ} {q : ℝ} (hq : 0 < q)
    (h : MemLp u 2 volume) (hne : ¬ u =ᵐ[volume] (fun _ => 0)) :
    0 < (∫ x, |u x|^(2 : ℕ))/2 + (∫ x, |u x|^q)/q := by
  have hs : 0 < ∫ x, |u x|^(2 : ℕ) := by
    simp only [sq_abs]
    have hp : 0 ≤ᵐ[volume] (fun x => u x ^ 2) := Eventually.of_forall fun x => sq_nonneg _
    refine lt_of_le_of_ne (integral_nonneg_of_ae hp) ?_
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae hp h.integrable_sq).mp he.symm
    apply hne
    filter_upwards [hz] with x hx
    exact sq_eq_zero_iff.mp hx
  exact add_pos_of_pos_of_nonneg (by positivity)
    (div_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) q) hq.le)

end Spectral079
end

section
noncomputable section
open MeasureTheory Filter Topology
namespace Spectral079

theorem symmetric_expand {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : H →L[ℝ] H) (hsym : L.toLinearMap.IsSymmetric) (r f : H) (v : ℝ) :
    inner ℝ (r+v • f) (L (r+v • f)) =
      inner ℝ r (L r) + 2*v*inner ℝ f (L r) + v^2*inner ℝ f (L f) := by
  have hq : inner ℝ r (L f) = inner ℝ f (L r) :=
    (real_inner_comm _ _).trans (hsym f r)
  simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,hq]
  ring

section D

variable {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] {μ : Measure X}

def densityD (μ : Measure X) (K w : X → ℝ) : ℝ :=
  ∫ x, (∫ y, K (x-y) * w y ∂μ) * w x ∂μ

def densityLocal (μ : Measure X) (ell w : X → ℝ) : ℝ :=
  ∫ x, ell x * w x^2 ∂μ

theorem densityD_eq {K ell : X → ℝ} (L : radial μ →L[ℝ] radial μ)
    (hact : ∀ f : radial μ, ∀ᵐ t ∂μ, (L f).val t =
      ell t * f.val t - ∫ z, K (t-z)*f.val z ∂μ)
    (f : radial μ) {w : X → ℝ} (hf : ∀ᵐ t ∂μ, f.val t = w t)
    (hi : Integrable (fun t => ell t * w t^2) μ) :
    densityD μ K w = densityLocal μ ell w - inner ℝ f (L f) := by
  have hq : Integrable (fun t => f.val t * (L f).val t) μ :=
    (Lp.memLp f.val).integrable_mul (Lp.memLp _)
  have he : inner ℝ f (L f) = ∫ t, f.val t * (L f).val t ∂μ := by
    change inner ℝ f.val (L f).val = _
    rw [MeasureTheory.L2.inner_def]
    simp only [Real.inner_apply]
  rw [he,densityLocal,← integral_sub hi hq,densityD]
  apply integral_congr_ae
  filter_upwards [hact f,hf] with t ht htf
  have heq : (∫ z, K (t-z)*f.val z ∂μ) = ∫ z, K (t-z)*w z ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf] with z hz
    rw [hz]
  rw [ht,htf,heq]
  ring

theorem densityD_expand {K ell ρ : X → ℝ}
    (L : radial μ →L[ℝ] radial μ) (hsym : L.toLinearMap.IsSymmetric)
    (hact : ∀ f : radial μ, ∀ᵐ t ∂μ, (L f).val t =
      ell t * f.val t - ∫ z, K (t-z)*f.val z ∂μ)
    (r f : radial μ) (hr : ∀ᵐ t ∂μ, r.val t = ρ t)
    (hi : Integrable (fun t => ell t * ρ t^2) μ)
    (hj : Integrable (fun t => ell t * f.val t^2) μ)
    (hk : Integrable (fun t => ell t * ρ t * f.val t) μ)
    (htan : (∫ t, (∫ z, K (t-z)*ρ z ∂μ)*f.val t ∂μ) = 0) (v : ℝ) :
    densityD μ K (fun t => ρ t + v*f.val t) =
      densityD μ K ρ + v^2 * (densityLocal μ ell f.val - inner ℝ f (L f)) := by
  have he : (∫ t, ell t * ρ t * f.val t ∂μ) = inner ℝ f (L r) := by
    have hq : Integrable (fun t => f.val t * (L r).val t) μ :=
      (Lp.memLp f.val).integrable_mul (Lp.memLp _)
    have heq : inner ℝ f (L r) = ∫ t, f.val t * (L r).val t ∂μ := by
      change inner ℝ f.val (L r).val = _
      rw [MeasureTheory.L2.inner_def]
      simp only [Real.inner_apply]
    rw [heq,← sub_eq_zero,← integral_sub hk hq,← htan]
    apply integral_congr_ae
    filter_upwards [hact r,hr] with t ht htr
    have hi' : (∫ z, K (t-z)*r.val z ∂μ) = ∫ z, K (t-z)*ρ z ∂μ := by
      apply integral_congr_ae
      filter_upwards [hr] with z hz
      rw [hz]
    rw [ht,htr,hi']
    ring
  let w := fun t => ρ t + v*f.val t
  have hw : ∀ᵐ t ∂μ, (r+v • f : radial μ).val t = w t := by
    filter_upwards [Lp.coeFn_add r.val (v • f.val),Lp.coeFn_smul v f.val,hr] with t ht hv hrr
    change (r.val + v • f.val) t = _
    rw [ht,Pi.add_apply,hv,Pi.smul_apply,smul_eq_mul,hrr]
  have hw' : (fun t => ell t * (w t)^2) =
      (fun t => (ell t * ρ t^2 + (2*v)*(ell t * ρ t * f.val t)) +
        v^2 * (ell t * f.val t^2)) := by
    funext t
    simp only [w]
    ring
  have hiw : Integrable (fun t => ell t * (w t)^2) μ := by
    rw [hw']
    exact (hi.add (hk.const_mul _)).add (hj.const_mul _)
  rw [densityD_eq L hact (r+v • f) hw hiw,densityD_eq L hact r hr hi]
  unfold densityLocal
  have hleft : Integrable (fun t => ell t * ρ t^2 + (2*v)*(ell t * ρ t * f.val t)) μ :=
    hi.add (hk.const_mul _)
  rw [hw',integral_add hleft (hj.const_mul _),
    integral_add hi (hk.const_mul _), integral_const_mul,integral_const_mul,he]
  rw [symmetric_expand L hsym]
  ring


omit [NormedAddCommGroup X] in
theorem bounded_coeff {ρ : X → ℝ} {a b : ℝ} (ha : 0 < a)
    (hm : AEMeasurable ρ μ) (hρ : ∀ᵐ t ∂μ, ρ t ∈ Set.Icc a b) (m n : ℝ) :
    ∃ C : ℝ, AEStronglyMeasurable (coeff m n ρ) μ ∧
      ∀ᵐ t ∂μ, ‖coeff m n ρ t‖ ≤ C := by
  have hp (r : ℝ) : ContinuousOn (fun z : ℝ => z^(r-2)) (Set.Icc a b) :=
    continuousOn_id.rpow_const (fun _ h => Or.inl (ha.trans_le h.1).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((hp m).const_smul (m-1)).add ((hp n).const_smul (n-1)))
  have hme : AEMeasurable (coeff m n ρ) μ := by unfold coeff; fun_prop
  exact ⟨C,hme.aestronglyMeasurable,hρ.mono fun t ht => hC _ ht⟩

theorem D_on_tangent {K ρ : X → ℝ} {m n a b : ℝ}
    (ha : 0 < a) (hρ : ∀ᵐ t ∂μ, ρ t ∈ Set.Icc a b)
    (L : radial μ →L[ℝ] radial μ) (hsym : L.toLinearMap.IsSymmetric)
    (hact : ∀ f : radial μ, ∀ᵐ t ∂μ, (L f).val t =
      coeff m n ρ t * f.val t - ∫ z, K (t-z)*f.val z ∂μ)
    (heu : ∀ᵐ t ∂μ, (∫ z, K (t-z)*ρ z ∂μ) = weight m ρ t + weight n ρ t)
    (r f : radial μ) (hr : ∀ᵐ t ∂μ, r.val t = ρ t)
    (htan : (∫ t, (weight m ρ t + weight n ρ t)*f.val t ∂μ) = 0)
    (s : ℝ) (hs : 0 ≤ s) :
    densityD μ K (fun t => ρ t + Real.sqrt s*f.val t) =
      densityD μ K ρ + s * (densityLocal μ (coeff m n ρ) f.val - inner ℝ f (L f)) := by
  have hmem : MemLp ρ 2 μ := MemLp.ae_eq hr (Lp.memLp r.val)
  obtain ⟨C,hm,hC⟩ := bounded_coeff ha hmem.aemeasurable hρ m n
  have ht : (∫ t, (∫ z, K (t-z)*ρ z ∂μ)*f.val t ∂μ) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) htan
    filter_upwards [heu] with t he
    rw [he]
  have hmixed : Integrable (fun t => coeff m n ρ t * ρ t * f.val t) μ := by
    simp only [mul_assoc]
    exact (hmem.integrable_mul (Lp.memLp f.val)).bdd_mul hm hC
  rw [densityD_expand L hsym hact r f hr (hmem.integrable_sq.bdd_mul hm hC)
    ((Lp.memLp _).integrable_sq.bdd_mul hm hC) hmixed ht, Real.sq_sqrt hs]

end D
end Spectral079
end
end

section
open MeasureTheory Filter Topology Set
noncomputable section
namespace Spectral079

theorem sqrt_parameter {F G : ℝ → ℝ} {c : ℝ} (hG : G 0 = 0)
    (hF : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt F (G x) x) (hd : HasDerivAt G c 0) :
    HasDerivWithinAt (fun s => F (Real.sqrt s)) (c/2) (Ioi 0) 0 := by
  have h0 : Tendsto (fun x => F x - F 0) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (hF.self_of_nhds.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).sub_const (F 0)
    simpa only [sub_self] using h
  have hq : Tendsto (fun x : ℝ => G x / (2*x)) (𝓝[>] 0) (𝓝 (c/2)) := by
    apply (((hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).div_const 2)).congr'
    filter_upwards with x
    rw [slope_def_field,hG,sub_zero,sub_zero]
    ring
  have hl : Tendsto (fun x => (F x - F 0)/x^2) (𝓝[>] (0:ℝ)) (𝓝 (c/2)) := by
    refine HasDerivAt.lhopital_zero_nhdsGT (f' := G) (g' := fun x => 2*x)
      ((hF.filter_mono nhdsWithin_le_nhds).mono fun x hx => hx.sub_const _) ?_ ?_ h0 ?_ hq
    · filter_upwards with x
      exact ((hasDerivAt_id' x).pow 2).congr_deriv (by norm_num)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_ne_zero two_ne_zero (ne_of_gt hx)
    · simpa using (show ContinuousAt (fun x : ℝ => x^2) 0 by fun_prop).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hs : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs using Real.sqrt_pos_of_pos hs
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  apply (hl.comp hs).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply,Real.sq_sqrt (le_of_lt hs),slope_def_field,Real.sqrt_zero,sub_zero]

section Local

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem variation_bound {a b B t r v : ℝ} (_ha : 0 < a) (hB : 0 ≤ B)
    (hr : r ∈ Icc a b) (hv : |v| ≤ B) (ht : |t| < a/(2*(B+1))) :
    r+t*v ∈ Icc (a/2) (b+a/2) := by
  have hl := (lt_div_iff₀ (by positivity : 0 < 2*(B+1))).mp ht
  have hh : |t*v| ≤ a/2 := by
    rw [abs_mul]
    nlinarith only [hl,mul_le_mul_of_nonneg_left hv (abs_nonneg t),abs_nonneg t]
  constructor <;> linarith [hr.1,hr.2,(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem chain_deriv {ρ v w : X → ℝ} {a b B W : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (_hW : 0 ≤ W)
    (hρ : ∀ᵐ x ∂μ, ρ x ∈ Icc a b) (hv : ∀ᵐ x ∂μ, |v x| ≤ B) (hw : ∀ᵐ x ∂μ, |w x| ≤ W)
    (hρm : AEMeasurable ρ μ) (hvm : AEMeasurable v μ) (hwm : AEMeasurable w μ)
    {g g' : ℝ → ℝ} (hgm : Measurable g) (hg'm : Measurable g')
    (hg : ∀ z : ℝ, 0 < z → HasDerivAt g (g' z) z) (hgc : ContinuousOn g' (Ioi 0))
    (t : ℝ) (ht : |t| < a/(2*(B+1))) :
    HasDerivAt (fun u => ∫ x, g (ρ x + u*v x) * w x ∂μ)
      (∫ x, g' (ρ x+t*v x) * v x * w x ∂μ) t := by
  have hsub : Icc (a/2) (b+a/2) ⊆ Ioi (0:ℝ) :=
    fun z hz => lt_of_lt_of_le (by positivity : (0:ℝ) < a/2) hz.1
  have hgco : ContinuousOn g (Ioi 0) := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hgco.mono hsub)
  obtain ⟨P,hP⟩ := isCompact_Icc.exists_bound_of_continuousOn (hgc.mono hsub)
  let U := {u : ℝ | |u| < a/(2*(B+1))}
  have hu : U ∈ 𝓝 t := (isOpen_lt continuous_abs continuous_const).mem_nhds ht
  let F := fun (u : ℝ) (x : X) => g (ρ x+u*v x)*w x
  let D := fun (u : ℝ) (x : X) => g' (ρ x+u*v x)*v x*w x
  have hm (u : ℝ) : AEStronglyMeasurable (F u) μ := by
    exact ((hgm.comp_aemeasurable (hρm.add (hvm.const_mul u))).mul hwm).aestronglyMeasurable
  have hd : AEStronglyMeasurable (D t) μ := by
    exact (((hg'm.comp_aemeasurable (hρm.add (hvm.const_mul t))).mul hvm).mul hwm).aestronglyMeasurable
  have hi : Integrable (F t) μ := by
    apply Integrable.of_bound (hm t) (|M| * W)
    filter_upwards [hρ,hv,hw] with x hx hy hz
    unfold F
    rw [norm_mul,Real.norm_eq_abs (w x)]
    exact mul_le_mul ((hM _ (variation_bound ha hB hx hy ht)).trans (le_abs_self M)) hz
      (abs_nonneg _) (abs_nonneg _)
  have hb : ∀ᵐ x ∂μ, ∀ u ∈ U, ‖D u x‖ ≤ |P| * B * W := by
    filter_upwards [hρ,hv,hw] with x hx hy hz u hu'
    simp only [D,norm_mul,Real.norm_eq_abs (v x),Real.norm_eq_abs (w x)]
    have hq := (hP _ (variation_bound ha hB hx hy hu')).trans (le_abs_self P)
    exact mul_le_mul (mul_le_mul hq hy (abs_nonneg _) (abs_nonneg _)) hz
      (abs_nonneg _) (by positivity)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    hu (Eventually.of_forall hm) hi hd hb (integrable_const _) ?_).2
  filter_upwards [hρ,hv] with x hx hy u hu'
  have ht' : HasDerivAt (fun s : ℝ => ρ x+s*v x) (v x) u := by
    simpa using ((hasDerivAt_id' u).mul_const (v x)).const_add (ρ x)
  exact ((hg _ (hsub (variation_bound ha hB hx hy hu'))).comp u ht').mul_const (w x)


def localCost (p q z : ℝ) := z^(2/p)/2 + z^(q/p)/q
def localSlope (p q z : ℝ) := (z^(2/p-1)+z^(q/p-1))/p
def localHess (p q z : ℝ) :=
  ((2/p-1)*z^(2/p-2) + (q/p-1)*z^(q/p-2))/p

theorem slope_true {p q z : ℝ} (hp : 0 < p) (hq : 0 < q) (hz : 0 < z) :
    HasDerivAt (localCost p q) (localSlope p q z) z := by
  have h (r : ℝ) := Real.hasDerivAt_rpow_const (x := z) (p := r) (Or.inl hz.ne')
  apply (((h (2/p)).div_const 2).add ((h (q/p)).div_const q)).congr_deriv
  unfold localSlope
  field_simp

theorem hess_true {p q z : ℝ} (hz : 0 < z) :
    HasDerivAt (localSlope p q) (localHess p q z) z := by
  have h (r : ℝ) := Real.hasDerivAt_rpow_const (x := z) (p := r) (Or.inl hz.ne')
  apply (((h (2/p-1)).add (h (q/p-1))).div_const p).congr_deriv
  rw [show (2/p-1)-1 = 2/p-2 by ring, show (q/p-1)-1 = q/p-2 by ring]
  rfl

def densityC (μ : Measure X) (p q : ℝ) (w : X → ℝ) := ∫ x, localCost p q (w x) ∂μ

theorem C_on_tangent {p q a b B : ℝ} (hp : 0 < p) (hq : 0 < q)
    {ρ v : X → ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hρ : ∀ᵐ x ∂μ, ρ x ∈ Icc a b) (hv : ∀ᵐ x ∂μ, |v x| ≤ B)
    (hρm : AEMeasurable ρ μ) (hvm : AEMeasurable v μ)
    (htan : (∫ t, (weight (2/p) ρ t + weight (q/p) ρ t)*v t ∂μ) = 0) :
    HasDerivWithinAt
      (fun s => densityC μ p q (fun x => ρ x + Real.sqrt s*v x))
      (densityLocal μ (coeff (2/p) (q/p) ρ) v / (2*p)) (Ioi 0) 0 := by
  let F := fun t => densityC μ p q (fun x => ρ x+t*v x)
  let G := fun t => ∫ x, localSlope p q (ρ x+t*v x)*v x ∂μ
  have h0 : G 0 = 0 := by
    simp only [G,localSlope,zero_mul,add_zero,div_mul_eq_mul_div,integral_div]
    unfold weight at htan
    rw [htan,zero_div]
  have hm : Measurable (localSlope p q) := by unfold localSlope; fun_prop
  have hG : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt F (G t) t := by
    have he : ∀ᶠ t : ℝ in 𝓝 0, |t| < a/(2*(B+1)) :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by rw [Set.mem_ofPred_eq,abs_zero]; positivity)
    filter_upwards [he] with t ht
    have hgc : ContinuousOn (localSlope p q) (Ioi 0) :=
      fun z hz => (hess_true (p := p) (q := q) hz).continuousAt.continuousWithinAt
    have h := chain_deriv (w := fun _ => 1) ha hB zero_le_one hρ hv
      (ae_of_all _ fun _ => by simp) hρm hvm aemeasurable_const
      (show Measurable (localCost p q) by unfold localCost; fun_prop)
      hm (fun _ hz => slope_true hp hq hz) hgc t ht
    simpa only [F,G,densityC,mul_one] using h
  have hH : HasDerivAt G (densityLocal μ (coeff (2/p) (q/p) ρ) v / p) 0 := by
    have hgc : ContinuousOn (localHess p q) (Ioi 0) := by
      have h (r : ℝ) : ContinuousOn (fun z : ℝ => z^r) (Ioi 0) :=
        continuousOn_id.rpow_const (fun z hz => Or.inl (ne_of_gt hz))
      exact ((continuousOn_const.mul (h (2/p-2))).add
        (continuousOn_const.mul (h (q/p-2)))).div_const _
    have h := chain_deriv ha hB hB hρ hv hv hρm hvm hvm hm
      (show Measurable (localHess p q) by unfold localHess; fun_prop)
      (fun _ hz => hess_true hz) hgc 0 (by rw [abs_zero]; positivity)
    apply h.congr_deriv
    rw [densityLocal, ← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    simp only [zero_mul,add_zero,localHess,coeff]
    ring
  exact (sqrt_parameter h0 hG hH).congr_deriv (by ring)

end Local
end Spectral079
end
end

section
open MeasureTheory Filter Topology Set
noncomputable section
namespace Spectral079

section Variational

variable {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] {μ : Measure X}

def DilationMinimum (μ : Measure X) (N α p q C₀ D₀ : ℝ) (K : X → ℝ) : Prop :=
  ∀ w : X → ℝ, AEMeasurable w μ →
    (∃ a b : ℝ, 0 < a ∧ ∀ᵐ x ∂μ, w x ∈ Icc a b) →
    ∀ r : ℝ, 0 < r →
    N*(r^N*densityC μ p q w) - (N+α)*(r^(N+α)*densityD μ K w)/(2*p) = 0 →
    C₀ - D₀/(2*p) ≤ r^N*densityC μ p q w - r^(N+α)*densityD μ K w/(2*p)

theorem radius_exists {N α p C D : ℝ}
    (hN : 0 < N) (hα : 0 < α) (hp : 0 < p) (hC : 0 < C) (hD : 0 < D) :
    ∃ r : ℝ, 0 < r ∧ N*(r^N*C) - (N+α)*(r^(N+α)*D)/(2*p) = 0 := by
  let a := 2*p*N*C/((N+α)*D)
  have ha : 0 < a := by unfold a; positivity
  let r := a^(1/α)
  have hr : 0 < r := by unfold r; positivity
  have hpow : r^α = a := by
    unfold r
    rw [← Real.rpow_mul ha.le,div_mul_cancel₀ _ hα.ne',Real.rpow_one]
  refine ⟨r,hr,?_⟩
  rw [Real.rpow_add hr,hpow]
  unfold a
  field_simp
  ring

theorem jet_of_minimum [IsFiniteMeasure μ]
    {N α p q a b : ℝ} {ρ K : X → ℝ}
    (hN : 0 < N) (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (hρ : ∀ᵐ t ∂μ, ρ t ∈ Icc a b)
    (hc : 0 < densityC μ p q ρ) (hd : 0 < densityD μ K ρ)
    (hmin : DilationMinimum μ N α p q (densityC μ p q ρ) (densityD μ K ρ) K)
    (L : radial μ →L[ℝ] radial μ) (hsym : L.toLinearMap.IsSymmetric)
    (hact : ∀ f : radial μ, ∀ᵐ t ∂μ, (L f).val t =
      coeff (2/p) (q/p) ρ t * f.val t - ∫ z, K (t-z)*f.val z ∂μ)
    (heu : ∀ᵐ t ∂μ, (∫ z, K (t-z)*ρ z ∂μ) = weight (2/p) ρ t + weight (q/p) ρ t)
    (r : radial μ) (hr : ∀ᵐ t ∂μ, r.val t = ρ t)
    (f : radial μ) (hf : bounded f)
    (htan : (∫ t, (weight (2/p) ρ t + weight (q/p) ρ t)*f.val t ∂μ) = 0) :
    RestoredJet N α p (densityC μ p q ρ) (densityD μ K ρ) (inner ℝ f (L f)) := by
  obtain ⟨B',hB'⟩ := hf
  let B := |B'|
  have hB : 0 ≤ B := abs_nonneg _
  have hv : ∀ᵐ t ∂μ, |f.val t| ≤ B := hB'.mono fun _ ht => ht.trans (le_abs_self _)
  have hρm := (MemLp.ae_eq hr (Lp.memLp r.val)).aemeasurable
  have hfm := (Lp.memLp f.val).aemeasurable
  let w := fun s t => ρ t + Real.sqrt s * f.val t
  let C := fun s => densityC μ p q (w s)
  let c := densityLocal μ (coeff (2/p) (q/p) ρ) f.val
  let d := c - inner ℝ f (L f)
  have hC : HasDerivWithinAt C (c/(2*p)) (Ioi 0) 0 :=
    C_on_tangent hp hq ha hB hρ hv hρm hfm htan
  have h0 : C 0 = densityC μ p q ρ := by simp only [C,w,Real.sqrt_zero,zero_mul,add_zero]
  refine ⟨C,c,d,h0,hC,by unfold d; ring,?_⟩
  have hc' : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < C s :=
    hC.continuousWithinAt.eventually (lt_mem_nhds (show 0 < C 0 by rwa [h0]))
  have hd' : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < densityD μ K ρ + s*d := by
    have h := (show Continuous (fun s : ℝ => densityD μ K ρ + s*d) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0)
    exact h.eventually (lt_mem_nhds (by simpa using hd))
  have ht : ∀ᶠ s in 𝓝[>] (0:ℝ), |Real.sqrt s| < a/(2*(B+1)) := by
    have h := (Real.continuous_sqrt.abs.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact h.eventually (gt_mem_nhds (by rw [Real.sqrt_zero,abs_zero]; positivity))
  filter_upwards [hc',hd',ht,self_mem_nhdsWithin] with s hcs hds hs hs'
  obtain ⟨u,hu,hp'⟩ := radius_exists hN hα hp hcs hds
  refine ⟨hcs,hds,u,hu,hp',?_⟩
  have he : densityD μ K (w s) = densityD μ K ρ + s*d :=
    D_on_tangent ha hρ L hsym hact heu r f hr htan s (le_of_lt hs')
  rw [← he] at hp' ⊢
  refine hmin (w s) (hρm.add (hfm.const_mul _)) ⟨a/2, b+a/2, by positivity, ?_⟩ u hu hp'
  filter_upwards [hρ,hv] with x hx hx' using variation_bound ha hB hx hx' hs

end Variational
end Spectral079
end
end

section
open MeasureTheory Filter Topology Set Metric
noncomputable section
namespace Spectral079

variable {N : ℕ}

def physC (q : ℝ) (u : Space N → ℝ) : ℝ :=
  (∫ x, |u x|^(2 : ℕ))/2 + (∫ x, |u x|^q)/q

def physD (K : Space N → ℝ) (p : ℝ) (u : Space N → ℝ) : ℝ :=
  ∫ x, (∫ y, K (x-y)*|u y|^p)*|u x|^p

theorem phys_core {K : Space N → ℝ} {p q R : ℝ} (hp : 0 < p) (hq : 0 < q)
    {u w : Space N → ℝ} (h2 : MemLp u 2 volume) (hq' : MemLp u (ENNReal.ofReal q) volume)
    (hx : ∀ᵐ x ∂volume, x ∉ ball 0 R → u x = 0)
    (hw : ∀ᵐ x ∂coreMeasure N R, |u x|^p = w x) :
    physC q u = densityC (coreMeasure N R) p q w ∧
      physD K p u = densityD (coreMeasure N R) K w := by
  have hqint : Integrable (fun x => |u x|^q) volume := by
    simpa only [ENNReal.toReal_ofReal hq.le,Real.norm_eq_abs] using
      hq'.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
  have h2int : Integrable (fun x => |u x|^2) volume := by
    simpa only [sq_abs] using h2.integrable_sq
  constructor
  · rw [physC, ← integral_div, ← integral_div, ← integral_add (h2int.div_const 2)
      (hqint.div_const q),← setIntegral_eq_integral_of_ae_compl_eq_zero (s := ball 0 R)]
    · apply integral_congr_ae
      filter_upwards [hw] with x hx'
      simp only [localCost, ← hx', ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp.ne',
        Real.rpow_two]
    · filter_upwards [hx] with x hh hn
      simp [hh hn, Real.zero_rpow hq.ne']
  · have hei (t : Space N) : (∫ y, K (t-y)*|u y|^p) =
        ∫ y, K (t-y)*w y ∂coreMeasure N R := by
      rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := ball 0 R)]
      · apply integral_congr_ae
        filter_upwards [hw] with y hy
        rw [hy]
      · filter_upwards [hx] with y hy hn
        simp [hy hn,Real.zero_rpow hp.ne']
    rw [physD, ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := ball 0 R)]
    · apply integral_congr_ae
      filter_upwards [hw] with x hy
      rw [hei,hy]
    · filter_upwards [hx] with x hy hn
      simp [hy hn,Real.zero_rpow hp.ne']

def scale (r : ℝ) (u : Space N → ℝ) (x : Space N) := u (r⁻¹ • x)

theorem scale_mem {s : ENNReal} {r : ℝ} (hr : 0 < r) {u : Space N → ℝ}
    (hm : MemLp u s volume) : MemLp (scale r u) s volume := by
  have hu : MemLp u s (Measure.map (fun x : Space N => r⁻¹ • x) volume) := by
    rw [Measure.map_addHaar_smul _ (inv_ne_zero hr.ne')]
    exact hm.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff hu.aestronglyMeasurable (by fun_prop)).mp hu

theorem scale_nz {r : ℝ} (hr : 0 < r) {u : Space N → ℝ}
    (hu : ¬ u =ᵐ[volume] (fun _ => 0)) : ¬ scale r u =ᵐ[volume] (fun _ => 0) := by
  intro h
  apply hu
  filter_upwards [((volume : Measure (Space N)).quasiMeasurePreserving_smul hr.ne').ae h]
    with x hx
  simpa only [scale,inv_smul_smul₀ hr.ne'] using hx

theorem scale_int {r : ℝ} (hr : 0 < r) (f : Space N → ℝ) :
    (∫ x : Space N, f (r⁻¹ • x)) = r^(N:ℝ) * ∫ x, f x := by
  simpa only [Real.rpow_natCast, Space, finrank_euclideanSpace_fin,smul_eq_mul] using
    (volume : Measure (Space N)).integral_comp_inv_smul_of_nonneg f hr.le

theorem scale_C {r : ℝ} (hr : 0 < r) (q : ℝ) (u : Space N → ℝ) :
    physC q (scale r u) = r^(N:ℝ)*physC q u := by
  unfold physC scale
  rw [scale_int hr (fun t => |u t|^2),scale_int hr (fun t => |u t|^q)]
  ring

theorem scale_D {r α : ℝ} (hr : 0 < r) (p : ℝ) (K u : Space N → ℝ)
    (hk : ∀ x : Space N, K (r • x) = r^(α-(N:ℝ))*K x) :
    physD K p (scale r u) = r^((N:ℝ)+α)*physD K p u := by
  have hint (x : Space N) : (∫ y, K (x-y) * |u (r⁻¹ • y)|^p) =
      r^α * ∫ y, K (r⁻¹ • x-y) * |u y|^p := by
    have heq (y : Space N) : K (x-y) * |u (r⁻¹ • y)|^p =
        r^(α-(N:ℝ)) * (K (r⁻¹ • x-r⁻¹ • y) * |u (r⁻¹ • y)|^p) := by
      rw [← mul_assoc,← hk,← smul_sub,smul_inv_smul₀ hr.ne']
    simp_rw [heq]
    rw [integral_const_mul,scale_int hr (fun t => K (r⁻¹ • x-t)*|u t|^p),
      ← mul_assoc,← Real.rpow_add hr,sub_add_cancel]
  unfold physD scale
  simp_rw [hint,mul_assoc (r^α)]
  rw [integral_const_mul,scale_int hr (fun t => (∫ y, K (t-y)*|u y|^p)*|u t|^p),
    ← mul_assoc,← Real.rpow_add hr,add_comm α]

theorem riesz_scale {r : ℝ} (hr : 0 < r) (α c : ℝ) :
    let K := fun x : Space N => if x = 0 then 0 else c * ‖x‖^(α-(N:ℝ))
    ∀ x : Space N, K (r • x) = r^(α-(N:ℝ))*K x := by
  intro K x
  by_cases hx : x = 0
  · simp [hx,K]
  · have hne := smul_ne_zero hr.ne' hx
    simp only [K,ite_eq_right hne,ite_eq_right hx,norm_smul,Real.norm_of_nonneg hr.le,
      Real.mul_rpow hr.le (norm_nonneg _)]
    ring

theorem core_wave (K : Space N → ℝ) {R p q a b : ℝ} (hR : 0 < R) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (w : Space N → ℝ) (hw : AEMeasurable w (coreMeasure N R))
    (hb : ∀ᵐ t ∂coreMeasure N R, w t ∈ Icc a b) :
    ∃ u : Space N → ℝ, MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
      ¬ u =ᵐ[volume] (fun _ => 0) ∧
      physC q u = densityC (coreMeasure N R) p q w ∧
      physD K p u = densityD (coreMeasure N R) K w := by
  let v := fun x => (w x)^(p⁻¹)
  let u := (ball (0:Space N) R).indicator v
  have he : ∀ᵐ x ∂coreMeasure N R, u x = v x := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using indicator_of_mem hx _
  have hm (s : ENNReal) : MemLp u s volume := by
    have hv : AEMeasurable v (coreMeasure N R) := by unfold v; fun_prop
    have hm' : MemLp v s (coreMeasure N R) := by
      refine MemLp.of_bound hv.aestronglyMeasurable (b^(p⁻¹)) ?_
      filter_upwards [hb] with x hx
      have hx' := ha.trans_le hx.1
      rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hx' p⁻¹).le]
      exact Real.rpow_le_rpow hx'.le hx.2 (by positivity)
    exact (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hm'
  have hpw : ∀ᵐ x ∂coreMeasure N R, |u x|^p = w x := by
    filter_upwards [he,hb] with x hx hx'
    have hp' := ha.trans_le hx'.1
    rw [hx,abs_of_pos (Real.rpow_pos_of_pos hp' p⁻¹),Real.rpow_inv_rpow hp'.le hp.ne']
  have hn : ¬ u =ᵐ[volume] (fun _ => 0) := by
    intro hz
    have : (ae (coreMeasure N R)).NeBot := ae_neBot.mpr (core_pos hR)
    have hz' : ∀ᵐ x ∂coreMeasure N R, u x = 0 := ae_restrict_of_ae hz
    obtain ⟨x,hx,hx',hx''⟩ := (hz'.and (hb.and hpw)).exists
    rw [hx,abs_zero,Real.zero_rpow hp.ne'] at hx''
    exact (ha.trans_le hx'.1).ne hx''
  refine ⟨u,hm _,hm _,hn,phys_core hp hq (hm _) (hm _) ?_ hpw⟩
  exact ae_of_all _ fun _ hx => indicator_of_notMem hx _

def PhysicalMin (N : ℕ) (α p q C₀ D₀ : ℝ) (K : Space N → ℝ) : Prop :=
  ∀ u : Space N → ℝ, MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
    ¬ u =ᵐ[volume] (fun _ => 0) ∧ (N:ℝ)*physC q u-((N:ℝ)+α)*physD K p u/(2*p) = 0 →
    C₀-D₀/(2*p) ≤ physC q u-physD K p u/(2*p)

theorem dilation_min_of_ground {R p q α C₀ D₀ : ℝ} {K : Space N → ℝ} (hR : 0 < R)
    (hp : 0 < p) (hq : 0 < q)
    (hk : ∀ r : ℝ, 0 < r → ∀ x : Space N, K (r • x) = r^(α-(N:ℝ))*K x)
    (hmin : PhysicalMin N α p q C₀ D₀ K) :
    DilationMinimum (coreMeasure N R) N α p q C₀ D₀ K := by
  rintro w hw ⟨a,b,ha,hb⟩ r hr hP
  obtain ⟨u,h2,hu,hn,hc,hd⟩ := core_wave K hR hp hq ha w hw hb
  rw [← hc, ← hd,← scale_C hr,← scale_D hr p K u (hk r hr)] at hP ⊢
  exact hmin (scale r u) ⟨scale_mem hr h2,scale_mem hr hu,scale_nz hr hn,hP⟩

end Spectral079
end
end

section
open MeasureTheory Filter Topology Set Metric
noncomputable section
namespace Spectral079

def OperatorInput {N : ℕ} (p q R : ℝ) (K u : Space N → ℝ) : Prop :=
  let μ := coreMeasure N R
  let ρ := fun x => (u x)^p
  let A := weight (2/p) ρ
  let B := weight (q/p) ρ
  ∃ L J T : radial μ →L[ℝ] radial μ,
    L.toLinearMap.IsSymmetric ∧ IsCompactOperator T ∧
    (∀ f : radial μ, J (L f) + T f = f) ∧
    (∀ f : radial μ, ∀ᵐ t ∂μ, (L f).val t =
      coeff (2/p) (q/p) ρ t * f.val t - ∫ z, K (t-z) * f.val z ∂μ) ∧
    (∀ f : radial μ, L f = 0 → OneCrossing (radial μ) A B f)

theorem physical_jet {N : ℕ} {R α p q : ℝ} {K u : Space N → ℝ}
    (hR : 0 < R) (hN : 0 < (N:ℝ)) (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (h2 : MemLp u 2 volume) (hu : MemLp u (ENNReal.ofReal q) volume)
    (hn : ¬ u =ᵐ[volume] (fun _ => 0))
    (hP : (N:ℝ)*physC q u-((N:ℝ)+α)*physD K p u/(2*p) = 0)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ u x)
    (hs : ∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R)
    (hjump : ∃ a : ℝ, 0 < a ∧ ∀ᵐ x ∂coreMeasure N R, a ≤ u x)
    (hrd : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, u x = g ‖x-0‖)
    (he : ∀ᵐ x ∂volume, u x + (u x)^(q-1) =
      (∫ y, K (x-y)*|u y|^p) * (u x)^(p-1))
    (hk : ∀ r : ℝ, 0 < r → ∀ x : Space N, K (r • x) = r^(α-(N:ℝ))*K x)
    (hmin : PhysicalMin N α p q (physC q u) (physD K p u) K)
    (hin : OperatorInput p q R K u) : AnalyticInput α p q R (physC q u) (physD K p u) K u := by
  obtain ⟨L,J,T,hL,hT,hparam,hact,hcross⟩ := hin
  refine ⟨L,J,T,hL,hT,hparam,hact,?_,hcross⟩
  let ρ : Space N → ℝ := fun x => (u x)^p
  let μ := coreMeasure N R
  obtain ⟨a,ha,hlo⟩ := hjump
  obtain ⟨-, -, r, hrb,hr⟩ := core_bounds hp ha hlo h2 hrd
  obtain ⟨b,hb⟩ := hrb
  have hb' : ∀ᵐ t ∂μ, ρ t ∈ Icc (a^p) b := by
    filter_upwards [hlo,hr,hb] with t ht ht' ht''
    exact ⟨Real.rpow_le_rpow ha.le ht hp.le, ht'.symm.le.trans ((le_abs_self _).trans ht'')⟩
  have hx : ∀ᵐ x ∂volume, x ∉ ball 0 R → u x = 0 := by
    filter_upwards [hs,hpos] with x hxs hxp hxo
    exact le_antisymm (le_of_not_gt fun h => hxo (mem_ball_zero_iff.mpr (hxs.mp h))) hxp
  have hw : ∀ᵐ x ∂μ, |u x|^p = ρ x := by
    filter_upwards [hlo] with x hxl
    rw [abs_of_pos (ha.trans_le hxl)]
  obtain ⟨hc,hd⟩ := phys_core (K := K) hp hq h2 hu hx hw
  have hmin' := dilation_min_of_ground hR hp hq hk hmin
  have hc0 : 0 < physC q u := cost_pos hq h2 hn
  have hd0 : 0 < physD K p u := by
    by_contra! h
    linarith only [hP,mul_pos hN hc0,div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (N:ℝ)+α by positivity) h)
      (show 0 ≤ 2*p by positivity)]
  rw [hc,hd] at hmin' ⊢
  rw [hc] at hc0
  rw [hd] at hd0
  exact jet_of_minimum hN hα hp hq (Real.rpow_pos_of_pos ha p) hb' hc0 hd0 hmin'
    L hL hact (core_euler hp hpos hs he) r hr

end Spectral079
end
end

section
namespace Spectral079

def Remaining : Prop := (by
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
      (∃ a : ℝ, 0 < a ∧ ∀ᵐ x ∂coreMeasure N R, a ≤ u x) ∧
      OperatorInput p q R K u))

theorem reduction (input : Remaining) : (by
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
           Module.rank ℝ M ≤ 1))) := by
  intro N α p q hN hα hαN hp hl hu X K potential D C E P admissible ground _rad dec
  have h := input N α p q hN hα hαN hp hl hu
  refine ⟨h.1, ?_⟩
  intro u hg hd
  obtain ⟨R,hR,hs,hj,hin⟩ := h.2 u hg hd
  refine ⟨R,hR,hs,?_⟩
  have hN' := lt_of_lt_of_le hαN (min_le_right 2 (N:ℝ))
  have hp' : 0 < p := by linarith
  have hn0 := hα.trans hN'
  have hq : 0 < q := lt_trans (by positivity) hl
  have hk : ∀ r : ℝ, 0 < r → ∀ x : X, K (r • x) = r^(α-(N:ℝ))*K x :=
    fun r hr => riesz_scale hr α (Real.Gamma (((N:ℝ)-α)/2) /
      (Real.pi^((N:ℝ)/2)*(2:ℝ)^α*Real.Gamma (α/2)))
  refine spectral_from_core hα hN' hp hl hu hR hs hj hg.1.1 hg.2.1 hd hg.2.2.1
    (cost_pos hq hg.1.1 hg.1.2.2.1) hg.1.2.2.2 ?_
  exact physical_jet hR hn0 hα hp' hq hg.1.1 hg.1.2.1 hg.1.2.2.1 hg.1.2.2.2 hg.2.1 hs hj
    hd hg.2.2.1 hk hg.2.2.2 hin

end Spectral079
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric
namespace Spectral079

theorem jump_trace_bound {N : ℕ} (hN : 1 ≤ N) {u : Space N → ℝ} {g : ℝ → ℝ}
    {R L : ℝ} (hg : AntitoneOn g (Ici 0)) (he : ∀ᵐ x ∂volume, u x = g ‖x‖)
    (ht : ∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε, 0 < ε → ε < δ →
      ∀ᵐ x ∂volume, x ∈ ball (0:Space N) R \ ball 0 (R-ε) → |u x-L| ≤ η) :
    ∀ r ∈ Ico 0 R, L ≤ g r := by
  have : NeZero N := ⟨by omega⟩
  intro r hr
  by_contra! hlt
  obtain ⟨δ,hδ,htr⟩ := ht ((L-g r)/2) (by linarith)
  specialize htr (δ/2) (by linarith) (by linarith)
  let a := max r (R-δ/2)
  have ha : a < R := max_lt hr.2 (by linarith)
  have ha0 : 0 ≤ a := hr.1.trans (le_max_left _ _)
  let U := {x : Space N | a < ‖x‖ ∧ ‖x‖ < R}
  have ho : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hn : U.Nonempty := by
    obtain ⟨x,hx⟩ := exists_norm_eq (Space N) (show 0 ≤ (a+R)/2 by linarith)
    exact ⟨x,by change a < ‖x‖ ∧ ‖x‖ < R; rw [hx]; constructor <;> linarith⟩
  obtain ⟨x,⟨hax,hxR⟩,heq,hbound⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (ho.measure_pos volume hn).ne' (ae_restrict_of_ae (he.and htr))
  obtain ⟨hrx,hdx⟩ := max_lt_iff.mp hax
  specialize hbound ⟨mem_ball_zero_iff.mpr hxR,fun h => hdx.not_ge (mem_ball_zero_iff.mp h).le⟩
  have hu := hg hr.1 (norm_nonneg _) hrx.le
  linarith only [hu,heq,(abs_le.mp hbound).1,hlt]

def kernel079 (N : ℕ) (α : ℝ) (z : Space N) : ℝ := by
  classical
  exact if z = 0 then 0 else Real.Gamma (((N : ℝ) - α) / 2) /
    (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ))

theorem edge_of_ground {N : ℕ} {α p q : ℝ} {u : Space N → ℝ}
    (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < (N:ℝ)) (hp : 2 < p)
    (hl : 2*(N : ℝ)*p/((N : ℝ)+α) < q)
    (h2 : MemLp u 2 volume) (hu : MemLp u (ENNReal.ofReal q) volume)
    (hn : ¬ u =ᵐ[volume] (fun _ => 0))
    (hP : (N:ℝ)*physC q u-((N:ℝ)+α)*physD (kernel079 N α) p u/(2*p) = 0)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ u x)
    (he : ∀ᵐ x ∂volume, u x + (u x)^(q-1) =
      (∫ y, kernel079 N α (x-y)*|u y|^p) * (u x)^(p-1))
    (hmin : PhysicalMin N α p q (physC q u) (physD (kernel079 N α) p u) (kernel079 N α))
    (hd : ∃ g : ℝ → ℝ, AntitoneOn g (Ici 0) ∧ ∀ᵐ x ∂volume, u x = g ‖x-0‖) :
    ∃ R L : ℝ, 0 < R ∧ 0 < L ∧ L^(q-2) = q*(p-2)/(2*(q-p)) ∧
      (∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R) ∧
      (∀ᵐ x ∂coreMeasure N R, L ≤ u x) := by
  classical
  obtain ⟨g,hg,heq⟩ := hd
  simp only [sub_zero] at heq
  have hadm : ((N:ℝ)+α)/(N:ℝ) < p := by
    exact lt_trans ((div_lt_iff₀ (hα.trans hαN)).mpr (by linarith) : ((N:ℝ)+α)/(N:ℝ) < 2) hp
  have hw : ∃ f : ℝ → ℝ, AntitoneOn f (Ioi 0) ∧
      (∀ r : ℝ, 0 < r → 0 ≤ f r) ∧ u =ᵐ[volume] (fun x => f ‖x‖) := by
    refine ⟨fun r => max (g r) 0, ?_,fun r _ => le_max_right _ _,?_⟩
    · intro a ha b hb hab
      exact max_le_max (hg (show 0 ≤ a from (show 0 < a from ha).le) (show 0 ≤ b from (show 0 < b from hb).le) hab) le_rfl
    · filter_upwards [heq,hpos] with x hx hxp
      exact hx.trans (max_eq_left (hx ▸ hxp)).symm
  have hed := (Conjectures.Tfc.Tf001 N α p q).1 u hw
  have hpoh (v : Space N → ℝ) :
      (N:ℝ)*(∫ x : Space N, |v x|^(2 : ℕ))/2 + (N:ℝ)*(∫ x : Space N, |v x|^q)/q -
        ((N:ℝ)+α)*physD (kernel079 N α) p v/(2*p) =
        (N:ℝ)*physC q v-((N:ℝ)+α)*physD (kernel079 N α) p v/(2*p) := by
    unfold physC
    ring
  obtain ⟨R,L,hR,hL,hout,htr,-,-,-,hbal,-⟩ := hed
    ⟨⟨hN,hα,hαN,hadm,hl⟩,⟨⟨h2,hu⟩,hpos,hn,he⟩,⟨⟨h2,hu⟩,hn,(hpoh u).trans hP⟩,
      fun w hw' => hmin w ⟨hw'.1.1,hw'.1.2,hw'.2.1,(hpoh w).symm.trans hw'.2.2⟩⟩ hp
  have hb := jump_trace_bound hN hg heq htr
  refine ⟨R,L,hR,hL,hbal,?_,?_⟩
  · filter_upwards [heq,hout] with x hx hzero
    constructor
    · intro hux
      by_contra h
      exact hux.ne' (hzero (mt mem_ball_zero_iff.mp h))
    · intro hxr
      exact hL.trans_le ((hb _ ⟨norm_nonneg _,hxr⟩).trans hx.ge)
  · filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae heq] with x hx hxe
    exact (hb _ ⟨norm_nonneg _,mem_ball_zero_iff.mp hx⟩).trans hxe.ge


def centeredClasses {N : ℕ} (G : (Space N → ℝ) → Prop) : Set (Lp ℝ 2 (volume : Measure (Space N))) :=
  {z | ∃ u : Space N → ℝ, G u ∧ u =ᵐ[volume] z}

theorem finite_representatives {N : ℕ} {G : (Space N → ℝ) → Prop}
    (hL : ∀ u, G u → MemLp u 2 volume)
    (hc : IsCompact (centeredClasses G)) (hi : IsDiscrete (centeredClasses G)) :
    ∃ F : Finset (Space N → ℝ), (∀ u ∈ F, G u) ∧
      ∀ u : Space N → ℝ, G u → ∃ v ∈ F, u =ᵐ[volume] v := by
  classical
  have hrep (z : centeredClasses G) : ∃ u, G u ∧ u =ᵐ[volume] z.val := z.property
  choose f hf he using hrep
  have := (hc.finite hi).fintype
  refine ⟨Finset.univ.image f,?_,?_⟩
  · intro u hu
    obtain ⟨z,-,rfl⟩ := Finset.mem_image.mp hu
    exact hf z
  · intro u hu
    let z : centeredClasses G := ⟨(hL u hu).toLp u,u,hu,(hL u hu).coeFn_toLp.symm⟩
    exact ⟨f z,Finset.mem_image_of_mem f (Finset.mem_univ z),
      (hL u hu).coeFn_toLp.symm.trans (he z).symm⟩


end Spectral079
end
end

section
open MeasureTheory Filter Topology Set Metric
namespace Spectral079
variable {Y : Type*} [TopologicalSpace Y]

def Charts (S : Set Y) (θ : Y → ℝ) : Prop :=
  ∀ z ∈ S, ∃ (f : ℝ → ℝ) (F : ℝ → Y), AnalyticAt ℝ f (θ z) ∧
    F (θ z) = z ∧ (∀ᶠ w in 𝓝[S] z, f (θ w) = 0 ∧ F (θ w) = w) ∧
    (∀ᶠ t in 𝓝 (θ z), f t = 0 → ContinuousAt F t ∧ F t ∈ S ∧ θ (F t) = t)

theorem discrete_of_charts [T1Space Y] {S : Set Y} {θ : Y → ℝ}
    (hs : IsCompact S) (ht : ContinuousOn θ S) (hc : Charts S θ) :
    IsDiscrete S := by
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  by_contra hn
  have hx' : x ∈ derivedSet S := mem_derivedSet.mpr ⟨hn⟩
  obtain ⟨z,⟨hz,haz⟩,hmax⟩ := (hs.inter_right (isClosed_derivedSet S)).exists_isMaxOn
    ⟨x,hx,hx'⟩ (ht.mono inter_subset_left)
  obtain ⟨f,F,ha,hF,hlocal,hlift⟩ := hc z hz
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with he|he
  · have hg : ∀ᶠ t in 𝓝 (θ z), ContinuousAt F t ∧ F t ∈ S ∧ θ (F t) = t := by
      filter_upwards [he,hlift] with t ht hlt using hlt ht
    have hg' : ∀ᶠ t in 𝓝[>] (θ z), ∀ᶠ u in 𝓝 t,
        ContinuousAt F u ∧ F u ∈ S ∧ θ (F u) = u :=
      eventually_nhdsWithin_of_eventually_nhds hg.eventually_nhds
    obtain ⟨t,htt,hgt⟩ := (hg'.and self_mem_nhdsWithin).exists
    obtain ⟨hFt,hSt,hθt⟩ := htt.self_of_nhds
    have hacc : F t ∈ derivedSet S := by
      rw [mem_derivedSet,accPt_iff_frequently]
      apply (hFt.continuousWithinAt (s := Ioi t)).tendsto.frequently
      apply Eventually.frequently
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds htt,self_mem_nhdsWithin]
        with u hu htu
      refine ⟨fun h => (show t < u from htu).ne ?_,hu.2.1⟩
      exact hθt.symm.trans ((congrArg θ h.symm).trans hu.2.2)
    exact (show θ z < t from hgt).not_ge (hθt ▸ hmax (show F t ∈ S ∩ derivedSet S from ⟨hSt,hacc⟩))
  · have hne := (ht z hz).tendsto.eventually (eventually_nhdsWithin_iff.mp he)
    have hiso : ∀ᶠ w in 𝓝[S] z, w = z := by
      filter_upwards [hlocal,hne] with w hw hne'
      have hθ : θ w = θ z := by
        by_contra h
        exact hne' h hw.1
      exact hw.2.symm.trans ((congrArg F hθ).trans hF)
    obtain ⟨w,⟨hnz,hws⟩,hwz⟩ := ((accPt_iff_frequently.mp (mem_derivedSet.mp haz)).and_eventually
      (eventually_nhdsWithin_iff.mp hiso)).exists
    exact hnz (hwz hws)
end Spectral079
end

section
open MeasureTheory Filter Topology Set Metric
noncomputable section
namespace Spectral079
abbrev SphereClass (N : ℕ) := Lp ℝ 2 (volume : Measure (Space N))

def Occ {N : ℕ} (p q : ℝ) (z : SphereClass N) (R : ℝ) : Prop :=
  0 < R ∧ ∃ L : ℝ, 0 < L ∧ L^(q-2) = q*(p-2)/(2*(q-p)) ∧
    ∀ᵐ x ∂volume, (‖x‖ < R → L ≤ z x) ∧ (R ≤ ‖x‖ → z x = 0)

theorem annulus_sep {N : ℕ} (hN : 1 ≤ N) {a b L : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hL : 0 < L) :
    ∃ ε > (0:ℝ), ∀ z w : SphereClass N,
      (∀ᵐ x ∂volume, a < ‖x‖ → ‖x‖ < b → L ≤ z x) →
      (∀ᵐ x ∂volume, a < ‖x‖ → ‖x‖ < b → w x = 0) → ε ≤ dist z w := by
  have : NeZero N := ⟨by omega⟩
  let U := {x : Space N | a < ‖x‖ ∧ ‖x‖ < b}
  have ho : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hn : U.Nonempty := by
    obtain ⟨x,hx⟩ := exists_norm_eq (Space N) (show 0 ≤ (a+b)/2 by linarith)
    exact ⟨x,by change a < ‖x‖ ∧ ‖x‖ < b; rw [hx]; constructor <;> linarith⟩
  have hf : volume U ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (show U ⊆ ball (0:Space N) b from
      fun _ hx => mem_ball_zero_iff.mpr hx.2)) measure_ball_lt_top).ne
  let v : SphereClass N := indicatorConstLp 2 ho.measurableSet hf L
  refine ⟨‖v‖,?_,?_⟩
  · rw [show v = _ from rfl,norm_indicatorConstLp (by norm_num) (by norm_num)]
    exact mul_pos (norm_pos_iff.mpr hL.ne') (Real.rpow_pos_of_pos
      (ENNReal.toReal_pos (ho.measure_pos volume hn).ne' hf) _)
  intro z w hz hw
  rw [dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  have hv : v =ᵐ[volume] U.indicator (fun _ => L) := indicatorConstLp_coeFn
  filter_upwards [hv,hz,hw,Lp.coeFn_sub z w] with x hx hz' hw' hsub
  rw [hx,hsub,Pi.sub_apply]
  by_cases hu : x ∈ U
  · rw [indicator_of_mem hu,hw' hu.1 hu.2,sub_zero,Real.norm_eq_abs,abs_of_pos hL,Real.norm_eq_abs]
    exact (hz' hu.1 hu.2).trans (le_abs_self _)
  · rw [indicator_of_notMem hu,norm_zero]
    exact norm_nonneg _

theorem occ_continuous {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hq : 2 < q)
    {S : Set (SphereClass N)} {θ : SphereClass N → ℝ} (hs : ∀ z ∈ S, Occ p q z (θ z)) :
    ContinuousOn θ S := by
  intro z hz
  obtain ⟨hr,L,hL,hbal,hZ⟩ := hs z hz
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨ε,hε,hsep⟩ := annulus_sep hN (le_max_left 0 a) (max_lt hr ha) hL
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hε)] with w hw hwz
    by_contra! hwa
    obtain ⟨-,M,-,-,hW⟩ := hs w hw
    apply (mem_ball.mp hwz).not_ge
    rw [dist_comm]
    apply hsep z w
    · filter_upwards [hZ] with x hx using fun _ => hx.1
    · filter_upwards [hW] with x hx using fun hy _ => hx.2 (hwa.trans ((le_max_right _ _).trans hy.le))
  · intro b hb
    obtain ⟨ε,hε,hsep⟩ := annulus_sep hN hr.le hb hL
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hε)] with w hw hwz
    by_contra! hbw
    obtain ⟨-,M,hM,hbal',hW⟩ := hs w hw
    have hm : M = L := (Real.rpow_left_inj hM.le hL.le (sub_pos.mpr hq).ne').mp
      (hbal'.trans hbal.symm)
    apply (mem_ball.mp hwz).not_ge
    apply hsep w z
    · filter_upwards [hW] with x hx using fun _ hy => hm ▸ hx.1 (hy.trans_le hbw)
    · filter_upwards [hZ] with x hx using fun hy _ => hx.2 hy.le
end Spectral079
end
end

section
open MeasureTheory Filter Topology Set Metric
noncomputable section
namespace Spectral079

theorem mul_radial {N : ℕ} {μ : Measure (Space N)} {a : Space N → ℝ} {C : ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : ∀ᵐ t ∂μ, ‖a t‖ ≤ C)
    (hr : ∃ g : ℝ → ℝ, ∀ᵐ x ∂μ, a x = g ‖x‖) :
    ∃ M : radial μ →L[ℝ] radial μ, M.toLinearMap.IsSymmetric ∧
      ∀ f : radial μ, ∀ᵐ t ∂μ, (M f).val t = a t * f.val t := by
  obtain ⟨g,hg⟩ := hr
  have hp (f : radial μ) : ∃ u : radial μ, ∀ᵐ t ∂μ, u.val t = a t * f.val t := by
    have hm : MemLp (fun x => a x * f.val x) 2 μ := by
      apply (Lp.memLp f.val).of_le_mul (c:=C) (ha.mul (Lp.aestronglyMeasurable f.val))
      filter_upwards [hb] with x hx
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    refine ⟨⟨hm.toLp _,?_⟩,hm.coeFn_toLp⟩
    obtain ⟨k,hk⟩ := f.property
    refine ⟨fun r => g r * k r,?_⟩
    filter_upwards [hm.coeFn_toLp,hg,hk] with x hx hax hfx
    rw [hx,hax,hfx]
  choose M hM using hp
  let A : radial μ →ₗ[ℝ] radial μ := {
    toFun := M
    map_add' := by
      intro f j
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [hM (f+j),hM f,hM j,Lp.coeFn_add f.val j.val,
        Lp.coeFn_add (M f).val (M j).val] with x hfj hf hj hx hy
      change (M (f+j)).val x = ((M f).val + (M j).val) x
      rw [hfj,Submodule.coe_add,hx,hy,Pi.add_apply,Pi.add_apply,hf,hj,mul_add]
    map_smul' := by
      intro c f
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [hM (c • f),hM f,Lp.coeFn_smul c f.val,
        Lp.coeFn_smul c (M f).val] with x hcf hf hx hy
      change (M (c • f)).val x = (c • (M f).val) x
      rw [hcf,Submodule.coe_smul_of_tower,hx,hy,Pi.smul_apply,Pi.smul_apply,hf,smul_eq_mul,
        smul_eq_mul,mul_left_comm]
  }
  have hc (f : radial μ) : ‖A f‖ ≤ ‖C‖ * ‖f‖ := by
    rw [← norm_smul C f]
    change ‖(M f).val‖ ≤ ‖C • f.val‖
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hM f,hb,Lp.coeFn_smul C f.val] with x hx hb' hc'
    rw [hx,hc',Pi.smul_apply,norm_smul,norm_mul]
    exact mul_le_mul_of_nonneg_right (hb'.trans (le_abs_self C)) (norm_nonneg _)
  refine ⟨A.mkContinuous ‖C‖ hc,?_,hM⟩
  intro f j
  change inner ℝ (M f).val j.val = inner ℝ f.val (M j).val
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hM f,hM j] with x hx hy
  rw [hx,hy,Real.inner_apply,Real.inner_apply]
  ring

def diag (p q x : ℝ) : ℝ :=
  (2/p-1)*(x^p)^(2/p-2)+(q/p-1)*(x^p)^(q/p-2)

theorem diag_pos {p q x L : ℝ} (hp : 2 < p) (hpq : p < q) (hL : 0 < L)
    (hbal : L^(q-2) = q*(p-2)/(2*(q-p))) (hx : L ≤ x) : 0 < diag p q x := by
  have hp0 : 0 < p := by linarith
  have hx0 := hL.trans_le hx
  have hpq' := sub_pos.mpr hpq
  have hh : (p-2) < (q-p)*x^(q-2) := by
    have h := Real.rpow_le_rpow hL.le hx (show 0 ≤ q-2 by linarith)
    rw [hbal,div_le_iff₀ (by positivity)] at h
    nlinarith only [h,mul_pos (sub_pos.mpr hp) (sub_pos.mpr (hp.trans hpq))]
  have he : (x^p)^(q/p-2) = (x^p)^(2/p-2)*x^(q-2) := by
    rw [← Real.rpow_mul hx0.le,← Real.rpow_mul hx0.le,← Real.rpow_add hx0]
    congr 1
    field_simp
    ring
  unfold diag
  rw [he]
  have hm := mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hx0 p) (2/p-2)) (sub_pos.mpr hh)
  convert div_pos hm hp0 using 1
  field_simp
  ring


def RieszInput {N : ℕ} (R : ℝ) (K : Space N → ℝ) : Prop :=
  let μ := coreMeasure N R
  ∃ T : radial μ →L[ℝ] radial μ, T.toLinearMap.IsSymmetric ∧ IsCompactOperator T ∧
    ∀ f : radial μ, ∀ᵐ t ∂μ, (T f).val t = ∫ z, K (t-z) * f.val z ∂μ

def CrossInput {N : ℕ} (p q R : ℝ) (K u : Space N → ℝ) : Prop :=
  let μ := coreMeasure N R
  let ρ := fun x => (u x)^p
  ∀ f : radial μ, (∀ᵐ t ∂μ, coeff (2/p) (q/p) ρ t * f.val t =
    ∫ z, K (t-z) * f.val z ∂μ) →
    OneCrossing (radial μ) (weight (2/p) ρ) (weight (q/p) ρ) f

theorem diag_operator {N : ℕ} {p q R L : ℝ} {K u : Space N → ℝ}
    (hp : 2 < p) (hpq : p < q) (hL : 0 < L)
    (hbal : L^(q-2) = q*(p-2)/(2*(q-p))) (hlo : ∀ᵐ x ∂coreMeasure N R, L ≤ u x)
    (hu : MemLp u 2 volume)
    (hr : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, u x = g ‖x-0‖)
    (hriesz : RieszInput R K) (hcross : CrossInput p q R K u) :
    OperatorInput p q R K u := by
  let μ := coreMeasure N R
  let a := fun x => diag p q (u x)
  obtain ⟨g,hg,he⟩ := hr
  simp only [sub_zero] at he
  have he' : ∀ᵐ x ∂μ, u x = g ‖x‖ := ae_restrict_of_ae he
  have hb : ∀ᵐ x ∂μ, u x ∈ Icc L (g 0) := by
    filter_upwards [hlo,he'] with x hx hy
    exact ⟨hx,hy.le.trans (hg (mem_Ici.mpr le_rfl) (mem_Ici.mpr (norm_nonneg _)) (norm_nonneg _))⟩
  have hpw (m : ℝ) : ContinuousOn (fun x : ℝ => (x^p)^(m-2)) (Icc L (g 0)) := by
    exact ((continuousOn_id (s:=Icc L (g 0))).rpow_const (p:=p) (fun _ h => Or.inl (hL.trans_le h.1).ne')).rpow_const
      (fun x h => Or.inl (Real.rpow_pos_of_pos (hL.trans_le h.1) p).ne')
  have hcont : ContinuousOn (diag p q) (Icc L (g 0)) :=
    ((hpw (2/p)).const_smul (2/p-1)).add ((hpw (q/p)).const_smul (q/p-1))
  have hne : ∀ x ∈ Icc L (g 0), diag p q x ≠ 0 :=
    fun _ hx => (diag_pos hp hpq hL hbal hx.1).ne'
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.inv₀ hne)
  have hm : AEMeasurable a μ := by
    have hum : AEMeasurable u μ := hu.aestronglyMeasurable.aemeasurable.restrict
    unfold a diag
    fun_prop
  obtain ⟨M,hMs,hM⟩ := mul_radial hm.aestronglyMeasurable (hb.mono fun _ hx => hC _ hx)
    ⟨fun r => diag p q (g r),he'.mono fun _ hx => congrArg (diag p q) hx⟩
  obtain ⟨J,-,hJ⟩ := mul_radial hm.inv.aestronglyMeasurable (hb.mono fun _ hx => hD _ hx)
    ⟨fun r => (diag p q (g r))⁻¹,he'.mono fun _ hx => congrArg (fun t => (diag p q t)⁻¹) hx⟩
  obtain ⟨T,hTs,hTc,hT⟩ := hriesz
  have hact (f : radial μ) : ∀ᵐ t ∂μ, ((M-T) f).val t =
      a t * f.val t - ∫ z, K (t-z)*f.val z ∂μ := by
    filter_upwards [hM f,hT f,Lp.coeFn_sub (M f).val (T f).val] with t hm' ht hs
    change ((M f).val - (T f).val) t = _
    rw [hs,Pi.sub_apply,hm',ht]
  refine ⟨M-T,J,J.comp T,hMs.sub hTs,hTc.clm_comp J,?_,hact,?_⟩
  · intro f
    change J (M f - T f) + J (T f) = f
    rw [map_sub,sub_add_cancel]
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hJ (M f),hM f,hb] with x hj hf hx
    rw [hj,hf,Pi.inv_apply,inv_mul_cancel_left₀ (show a x ≠ 0 from hne _ hx)]
  · intro f hf
    apply hcross
    filter_upwards [hact f,Lp.coeFn_zero ℝ 2 μ] with x hx h0
    rw [hf,Submodule.coe_zero,h0,Pi.zero_apply] at hx
    exact sub_eq_zero.mp hx.symm

end Spectral079
end
end

section
section
open MeasureTheory Filter Topology Set Metric
noncomputable section
namespace Spectral079
section Schur
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

structure RowData (μ : Measure X) (k : X → X → ℝ) (B : ℝ) : Prop where
  meas : Measurable (fun z : X × X => k z.1 z.2)
  pos : ∀ x y, 0 ≤ k x y
  symm : ∀ x y, k x y = k y x
  bound : 0 < B
  rows : ∀ᵐ x ∂μ, Integrable (k x) μ ∧ (∫ y, k x y ∂μ) ≤ B

variable {k : X → X → ℝ} {B : ℝ}

theorem RowData.pair (h : RowData μ k B) {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fun z : X × X => k z.1 z.2 * f z.2) (μ.prod μ) := by
  have hm : AEStronglyMeasurable (fun z : X × X => k z.1 z.2 * f z.2) (μ.prod μ) :=
    h.meas.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  apply (integrable_prod_iff' hm).mpr
  constructor
  · filter_upwards [h.rows] with y hy
    exact (hy.1.mul_const (f y)).congr (Eventually.of_forall fun x => by dsimp; rw [h.symm y x])
  · apply (hf.norm.const_mul B).mono' hm.norm.prod_swap.integral_prod_right'
    filter_upwards [h.rows] with y hy
    have he : (fun x => ‖k x y * f y‖) = fun x => k y x * ‖f y‖ := by
      funext x
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (h.pos _ _),h.symm]
    change ‖∫ x, ‖k x y * f y‖ ∂μ‖ ≤ B * ‖f y‖
    rw [he,integral_mul_const,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (integral_nonneg (fun x => h.pos y x)) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right hy.2 (norm_nonneg _)

theorem RowData.row_sq (h : RowData μ k B) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (∫ y, k x y * f y ∂μ)^2 ≤ B * (∫ y, k x y * (f y)^2 ∂μ) := by
  have hf := (Lp.memLp f).integrable (by norm_num)
  have hf2 := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  filter_upwards [h.rows, (h.pair hf).prod_right_ae,(h.pair hf2).prod_right_ae] with x hx hi hi2
  let T := ∫ y, k x y * f y ∂μ
  have hn : 0 ≤ ∫ y, B^2 * (k x y * (f y)^2) - 2 * B * T * (k x y * f y) + T^2 * k x y ∂μ := by
    apply integral_nonneg
    intro y
    convert mul_nonneg (h.pos x y) (sq_nonneg (B*f y - T)) using 1
    ring
  have hsub : Integrable (fun y => B^2 * (k x y * (f y)^2) - 2 * B * T * (k x y * f y)) μ :=
    (hi2.const_mul _).sub (hi.const_mul _)
  rw [integral_add hsub (hx.1.const_mul (T^2)),
    integral_sub (hi2.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul] at hn
  apply le_of_mul_le_mul_left _ h.bound
  dsimp [T] at hn
  linarith only [hn,mul_le_mul_of_nonneg_left hx.2 (sq_nonneg (∫ y, k x y * f y ∂μ))]

omit [IsFiniteMeasure μ] in
theorem norm_sq_integral (f : Lp ℝ 2 μ) : ‖f‖^2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp only [Real.inner_apply,sq]

theorem RowData.lp (h : RowData μ k B) (f : Lp ℝ 2 μ) :
    MemLp (fun x => ∫ y, k x y*f y ∂μ) 2 μ ∧
    (∫ x, (∫ y, k x y*f y ∂μ)^2 ∂μ) ≤ (B * ‖f‖)^2 := by
  have hf := (Lp.memLp f).integrable (by norm_num)
  have hf2 := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hm := (h.pair hf).integral_prod_left.aestronglyMeasurable
  have hpart := h.pair hf2
  have hi := hpart.integral_prod_left
  have hi' : Integrable (fun x => (∫ y, k x y * f y ∂μ)^2) μ := by
    apply (hi.const_mul B).mono' (hm.pow 2)
    filter_upwards [h.row_sq f] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hi',?_⟩
  refine (integral_mono_ae hi' (hi.const_mul B) (h.row_sq f)).trans ?_
  rw [integral_const_mul,integral_integral_swap hpart,mul_pow,norm_sq_integral,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.bound.le
  rw [← integral_const_mul]
  apply integral_mono_ae hpart.integral_prod_right (hf2.const_mul B)
  filter_upwards [h.rows] with y hy
  rw [integral_mul_const,show (fun x => k x y) = k y from funext (fun x => h.symm x y)]
  exact mul_le_mul_of_nonneg_right hy.2 (sq_nonneg _)


theorem RowData.pair_prod (h : RowData μ k B) (f g : Lp ℝ 2 μ) :
    Integrable (fun z : X × X => k z.1 z.2 * f z.2 * g z.1) (μ.prod μ) := by
  have hf2 := h.pair ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
  have hg2 := h.pair ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable g)).mp (Lp.memLp g))
  apply (hf2.add hg2.swap).mono'
    ((h.meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd).mul
      (Lp.aestronglyMeasurable g).comp_fst)
  apply Eventually.of_forall
  rintro ⟨x,y⟩
  change ‖k x y * f y * g x‖ ≤ k x y * (f y)^2 + k y x * (g x)^2
  rw [h.symm y x,Real.norm_eq_abs,mul_assoc,abs_mul,abs_of_nonneg (h.pos _ _),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.pos _ _)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (f y - g x),sq_nonneg (f y + g x)]

theorem RowData.swap (h : RowData μ k B) (f g : Lp ℝ 2 μ) :
    (∫ x, (∫ y, k x y * f y ∂μ) * g x ∂μ) =
    (∫ y, f y * (∫ x, k y x * g x ∂μ) ∂μ) := by
  simp_rw [← integral_mul_const,← integral_const_mul]
  rw [integral_integral_swap (h.pair_prod f g)]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  rw [h.symm x y]
  ring

end Schur
end Spectral079
end
end

section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
noncomputable section
namespace Spectral079
variable {N : ℕ} {R : ℝ} {K : Space N → ℝ}

def Round (K : Space N → ℝ) := ∀ ⦃x y : Space N⦄, ‖x‖ = ‖y‖ → K x = K y

theorem radial_convolution (hK : Round K) (f : radial (coreMeasure N R)) :
    ∃ g : ℝ → ℝ, ∀ x : Space N, (∫ y, K (x-y)*f.val y ∂coreMeasure N R) = g ‖x‖ := by
  let μ := coreMeasure N R
  let F := fun x => ∫ y, K (x-y)*f.val y ∂μ
  have he : Function.FactorsThrough F (fun x => ‖x‖) := by
    intro x z hxz
    let e : Space N ≃ₗᵢ[ℝ] Space N := (ℝ ∙ (x-z))ᗮ.reflection
    have he : e x = z := Submodule.reflection_sub hxz
    have hpre : e ⁻¹' ball (0:Space N) R = ball 0 R := by
      ext y
      simp only [mem_preimage,mem_ball_zero_iff,e.norm_map]
    have hm : MeasurePreserving e μ μ := by
      have h := e.measurePreserving.restrict_preimage (measurableSet_ball (x:=(0:Space N)) (ε:=R))
      rw [hpre] at h
      exact h
    change (∫ y, K (x-y)*f.val y ∂μ) = (∫ y, K (z-y)*f.val y ∂μ)
    rw [← hm.integral_comp e.toMeasurableEquiv.measurableEmbedding (fun y => K (z-y)*f.val y)]
    obtain ⟨g,hg⟩ := f.property
    apply integral_congr_ae
    filter_upwards [hg,hm.quasiMeasurePreserving.ae hg] with y hy hey
    rw [hey,e.norm_map,hy,← he,← map_sub,hK (e.norm_map (x-y))]
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff F).mp he
  exact ⟨g,fun x => congrFun hg x⟩

def Acts (R : ℝ) (K : Space N → ℝ)
    (T : radial (coreMeasure N R) →L[ℝ] radial (coreMeasure N R)) : Prop :=
  ∀ f, ∀ᵐ x ∂coreMeasure N R, (T f).val x = ∫ y, K (x-y)*f.val y ∂coreMeasure N R

theorem radial_map {B : ℝ} (hk : Round K)
    (h : RowData (coreMeasure N R) (fun x y => K (x-y)) B) :
    ∃ T : radial (coreMeasure N R) →L[ℝ] radial (coreMeasure N R),
      Acts R K T ∧ T.toLinearMap.IsSymmetric := by
  let μ := coreMeasure N R
  have ht (f : radial μ) : ∃ u : radial μ, ∀ᵐ x ∂μ, u.val x = ∫ y, K (x-y)*f.val y ∂μ := by
    have hp := (h.lp f.val).1
    refine ⟨⟨hp.toLp _,?_⟩,hp.coeFn_toLp⟩
    obtain ⟨g,hg⟩ := radial_convolution hk f
    exact ⟨g,hp.coeFn_toLp.mono fun x hx => hx.trans (hg x)⟩
  choose T hT using ht
  have hi (f : radial μ) : ∀ᵐ x ∂μ, Integrable (fun y => K (x-y)*f.val y) μ :=
    (h.pair ((Lp.memLp f.val).integrable (by norm_num))).prod_right_ae
  let A : radial μ →ₗ[ℝ] radial μ := {
    toFun := T
    map_add' := by
      intro f g
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [hT (f+g),hT f,hT g,hi f,hi g,Lp.coeFn_add (T f).val (T g).val]
        with x hfg hf hg hif hig ha
      change (T (f+g)).val x = ((T f).val + (T g).val) x
      rw [hfg,ha,Pi.add_apply,hf,hg,← integral_add hif hig]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f.val g.val] with y hy
      rw [Submodule.coe_add,hy,Pi.add_apply,mul_add]
    map_smul' := by
      intro c f
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [hT (c • f),hT f,Lp.coeFn_smul c (T f).val] with x hcf hf ha
      change (T (c • f)).val x = (c • (T f).val) x
      rw [hcf,ha,Pi.smul_apply,hf,smul_eq_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c f.val] with y hy
      rw [Submodule.coe_smul_of_tower,hy,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  }
  have hc (f : radial μ) : ‖A f‖ ≤ B * ‖f‖ := by
    change ‖(T f).val‖ ≤ B * ‖f.val‖
    apply le_of_sq_le_sq _ (mul_nonneg h.bound.le (norm_nonneg _))
    rw [norm_sq_integral]
    exact le_trans (integral_congr_ae ((hT f).mono fun x hx => congrArg (fun t => t^2) hx)).le
      (h.lp f.val).2
  refine ⟨A.mkContinuous B hc,hT,?_⟩
  intro f g
  change inner ℝ (T f).val g.val = inner ℝ f.val (T g).val
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  refine Eq.trans ?_ ((h.swap f.val g.val).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hT f] with x hx
    rw [Real.inner_apply,hx]
  · apply integral_congr_ae
    filter_upwards [hT g] with x hx
    rw [Real.inner_apply,hx]

end Spectral079
end
end

section
open MeasureTheory Filter Topology Set Metric
noncomputable section
namespace Spectral079

theorem unit_weak {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] (f : ℕ → E) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ u : E, ‖u‖ ≤ 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ v : E, Tendsto (fun n => inner ℝ (f (φ n)) v) atTop (𝓝 (inner ℝ u v)) := by
  let A := InnerProductSpace.toDual ℝ E
  let w (n : ℕ) : WeakDual ℝ E := StrongDual.toWeakDual (A (f n))
  have hw (n : ℕ) : w n ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) 1 := by
    change A (f n) ∈ closedBall 0 1
    rw [mem_closedBall,dist_zero_right,A.norm_map]
    exact hf n
  obtain ⟨g,hg,φ,hφ,ht⟩ := (WeakDual.isSeqCompact_closedBall ℝ E 0 1) hw
  refine ⟨A.symm (WeakDual.toStrongDual g),?_,φ,hφ,?_⟩
  · rw [A.symm.norm_map]
    simpa only [mem_preimage,mem_closedBall,dist_zero_right] using hg
  · intro v
    rw [show A = _ from rfl,InnerProductSpace.toDual_symm_apply]
    exact ((WeakDual.eval_continuous (𝕜:=ℝ) v).tendsto g).comp ht

theorem radial_dominated {N : ℕ} {R C : ℝ} {f : ℕ → radial (coreMeasure N R)}
    {u : radial (coreMeasure N R)}
    (ha : ∀ᵐ x ∂coreMeasure N R, Tendsto (fun n => (f n).val x) atTop (𝓝 (u.val x)))
    (hb : ∀ n, ∀ᵐ x ∂coreMeasure N R, ‖(f n).val x‖ ≤ C) :
    Tendsto f atTop (𝓝 u) := by
  let μ := coreMeasure N R
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖(((f n).val-u.val) x)^2‖ ≤ (2*C)^2 := by
    filter_upwards [Lp.coeFn_sub (f n).val u.val,ha,ae_all_iff.mpr hb] with x hx ht hbx
    have hu : ‖u.val x‖ ≤ C := le_of_tendsto ht.norm (Eventually.of_forall hbx)
    rw [hx,Pi.sub_apply,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hbx n])) _
  have hsub : ∀ᵐ x ∂μ, Tendsto (fun n => (((f n).val-u.val) x)^2) atTop (𝓝 0) := by
    filter_upwards [ha,ae_all_iff.mpr (fun n => Lp.coeFn_sub (f n).val u.val)] with x ht hs
    simp only [hs,Pi.sub_apply]
    simpa using (ht.sub_const (u.val x)).pow 2
  have hint := tendsto_integral_of_dominated_convergence (fun _ : Space N => (2*C)^2)
    (fun n => (Lp.aestronglyMeasurable ((f n).val-u.val)).pow 2)
    (integrable_const _) hdom hsub
  simp only [integral_zero,Pi.pow_apply,← norm_sq_integral] at hint
  have hs := (Real.continuous_sqrt.tendsto _).comp hint
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at hs
  simp only [dist_eq_norm]
  exact hs


theorem bounded_compact {N : ℕ} {R C : ℝ} {K : Space N → ℝ} (hm : Measurable K)
    (hC : 0 ≤ C) (hb : ∀ x, ‖K x‖ ≤ C)
    {T : radial (coreMeasure N R) →L[ℝ] radial (coreMeasure N R)}
    (hact : Acts R K T) : IsCompactOperator T := by
  let μ := coreMeasure N R
  let M := (measureUnivNNReal μ : ℝ) ^ (2:ENNReal).toReal⁻¹ * C
  have hr (x : Space N) : MemLp (fun y => K (x-y)) 2 μ :=
    MemLp.of_bound (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable C
      (Eventually.of_forall fun _ => hb _)
  let W (x : Space N) := (hr x).toLp _
  have hbW (x : Space N) : ‖W x‖ ≤ M := by
    apply Lp.norm_le_of_ae_bound hC
    filter_upwards [(hr x).coeFn_toLp] with y hy
    rw [show W x = _ from rfl,hy]
    exact hb _
  let V (x : Space N) := (radial μ).orthogonalProjectionOnto (W x)
  have hi (f : radial μ) : ∀ᵐ x ∂μ, (T f).val x = inner ℝ f (V x) := by
    filter_upwards [hact f] with x hx
    rw [hx,show V x = _ from rfl,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hr x).coeFn_toLp] with y hy
    rw [Real.inner_apply,show W x = _ from rfl,hy,mul_comm]
  have hbT (f : radial μ) (hf : ‖f‖ ≤ 1) : ∀ᵐ x ∂μ, ‖(T f).val x‖ ≤ M := by
    filter_upwards [hi f] with x hx
    rw [hx,show V x = _ from rfl,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact (norm_inner_le_norm f.val (W x)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hf).trans (hbW x))
  apply (isCompactOperator_iff_image_closedBall_subset_compact T.toLinearMap zero_lt_one).mpr
  refine ⟨_,IsSeqCompact.isCompact ?_,Subset.rfl⟩
  intro u hu
  choose f hf hu' using hu
  have hfn (n : ℕ) : ‖f n‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hf n
  have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨v,hv,φ,hφ,hlim⟩ := unit_weak f hfn
  refine ⟨T v,⟨v,by simpa only [mem_closedBall,dist_zero_right] using hv,rfl⟩,φ,hφ,?_⟩
  have he : u ∘ φ = fun n => T (f (φ n)) := funext fun n => (hu' (φ n)).symm
  rw [he]
  refine radial_dominated ?_ (fun n => hbT _ (hfn (φ n)))
  filter_upwards [hi v,ae_all_iff.mpr (fun n => hi (f (φ n)))] with x hx hy
  simp only [hy,hx]
  exact hlim (V x)
end Spectral079
end
end

section
open MeasureTheory Filter Topology Set Metric
noncomputable section
namespace Spectral079
variable {N : ℕ} {R : ℝ} {K P : Space N → ℝ}
theorem translated_bound (hm : Measurable K) (hn : ∀ x, 0 ≤ K x) (hr : Round K)
    (hi : Integrable K (coreMeasure N (2*R))) {ε : ℝ} (hε : 0 < ε) :
    RowData (coreMeasure N R) (fun x y => K (x-y))
      ((∫ x, K x ∂coreMeasure N (2*R)) + ε) := by
  refine ⟨hm.comp (measurable_fst.sub measurable_snd),fun _ _ => hn _,
    fun x y => hr (norm_sub_rev x y),add_pos_of_nonneg_of_pos (integral_nonneg hn) hε,?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_ball (x:=(0:Space N)) (ε:=R))] with x hx
  let D := ball (0:Space N) (2*R)
  let e (y : Space N) := x-y
  have hs : ball (0:Space N) R ⊆ e ⁻¹' D := by
    intro y hy
    change x-y ∈ ball (0:Space N) (2*R)
    apply mem_ball_zero_iff.mpr
    exact (norm_sub_le _ _).trans_lt (by linarith [mem_ball_zero_iff.mp hx,mem_ball_zero_iff.mp hy])
  have hm' : MeasurePreserving e (volume.restrict (e ⁻¹' D)) (coreMeasure N (2*R)) :=
    (Measure.measurePreserving_sub_left volume x).restrict_preimage measurableSet_ball
  have hi' : IntegrableOn (fun y => K (e y)) (e ⁻¹' D) volume :=
    hm'.integrable_comp_of_integrable hi
  refine ⟨hi'.mono_set hs,?_⟩
  refine (setIntegral_mono_set hi' (Eventually.of_forall fun _ => hn _)
    (Eventually.of_forall hs)).trans ?_
  rw [hm'.integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding K]
  exact le_add_of_nonneg_right hε.le

theorem op_error {B A C : ℝ}
    (hk : RowData (coreMeasure N R) (fun x y => K (x-y)) B)
    (hp : RowData (coreMeasure N R) (fun x y => P (x-y)) A)
    (hd : RowData (coreMeasure N R) (fun x y => K (x-y)-P (x-y)) C)
    {T U : radial (coreMeasure N R) →L[ℝ] radial (coreMeasure N R)}
    (ht : Acts R K T) (hu : Acts R P U) : ‖T-U‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hd.bound.le
  intro f
  apply le_of_sq_le_sq _ (mul_nonneg hd.bound.le (norm_nonneg _))
  change ‖(T f).val - (U f).val‖^2 ≤ (C * ‖f.val‖)^2
  rw [norm_sq_integral]
  refine le_trans (le_of_eq ?_) (hd.lp f.val).2
  apply integral_congr_ae
  have hi := (Lp.memLp f.val).integrable (by norm_num)
  filter_upwards [ht f,hu f,Lp.coeFn_sub (T f).val (U f).val,
    (hk.pair hi).prod_right_ae,(hp.pair hi).prod_right_ae] with x htx hux hx hki hpi
  rw [hx,Pi.sub_apply,htx,hux,← integral_sub hki hpi]
  simp only [sub_mul]


theorem compact_convolution (hm : Measurable K) (hn : ∀ x, 0 ≤ K x) (hr : Round K)
    (hi : Integrable K (coreMeasure N (2*R))) : RieszInput R K := by
  let μ := coreMeasure N R
  let ν := coreMeasure N (2*R)
  have hk := translated_bound hm hn hr hi zero_lt_one
  obtain ⟨T,hT,hs⟩ := radial_map hr hk
  refine ⟨T,hs,?_,hT⟩
  let P (n : ℕ) (x : Space N) := min (K x) (n:ℝ)
  let L (n : ℕ) (x : Space N) := K x-P n x
  have hmP (n : ℕ) : Measurable (P n) := hm.min measurable_const
  have hnP (n : ℕ) (x : Space N) : 0 ≤ P n x := le_min (hn _) (by positivity)
  have hrP (n : ℕ) : Round (P n) := fun _ _ hx => congrArg (fun t => min t (n:ℝ)) (hr hx)
  have hiP (n : ℕ) : Integrable (P n) ν := hi.mono' (hmP n).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hnP n x)]; exact min_le_left _ _)
  have hp (n : ℕ) := translated_bound (hmP n) (hnP n) (hrP n) (hiP n) zero_lt_one
  choose U hu _ using fun n => radial_map (hrP n) (hp n)
  have hc (n : ℕ) : IsCompactOperator (U n) := by
    apply bounded_compact (hmP n) (Nat.cast_nonneg n) _ (hu n)
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (hnP n x)]
    exact min_le_right _ _
  have hnL (n : ℕ) (x : Space N) : 0 ≤ L n x := sub_nonneg.mpr (min_le_left _ _)
  have hrL (n : ℕ) : Round (L n) := fun _ _ hx => congrArg₂ (· - ·) (hr hx) (hrP n hx)
  have hiL (n : ℕ) : Integrable (L n) ν := hi.sub (hiP n)
  have hL : Tendsto (fun n => ∫ x, L n x ∂ν) atTop (𝓝 0) := by
    have hlim : ∀ᵐ x ∂ν, Tendsto (fun n => L n x) atTop (𝓝 ((fun _ => (0:ℝ)) x)) := by
      filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (K x))] with n hnx
      exact (sub_eq_zero.mpr (min_eq_left hnx).symm).symm
    have hb (n : ℕ) : ∀ᵐ x ∂ν, ‖L n x‖ ≤ K x := by
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (hnL n x)]
      exact sub_le_self _ (hnP n x)
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence K
      (fun n => (hiL n).aestronglyMeasurable) hi hb hlim
  have he (n : ℕ) : dist (U n) T ≤ (∫ x, L n x ∂ν) + 1 / ((n:ℝ)+1) := by
    rw [dist_comm]
    refine (dist_eq_norm T (U n)).le.trans ?_
    exact op_error hk (hp n)
      (translated_bound (hm.sub (hmP n)) (hnL n) (hrL n) (hiL n) (by positivity)) hT (hu n)
  have ht : Tendsto U atTop (𝓝 T) := by
    have ht' : Tendsto (fun n => (∫ x, L n x ∂ν) + 1 / ((n:ℝ)+1)) atTop (𝓝 0) := by
      simpa using hL.add tendsto_one_div_add_atTop_nhds_zero_nat
    have hd : Tendsto (fun n => dist (U n) T) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' (fun _ => dist_nonneg) he
    exact tendsto_iff_dist_tendsto_zero.mpr hd
  exact isClosed_setOfPred_isCompactOperator.mem_of_tendsto ht (Eventually.of_forall hc)

theorem actual_riesz {α : ℝ} (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < (N:ℝ)) (R : ℝ) :
    RieszInput R (kernel079 N α) := by
  change RieszInput R (TfcTf000.rieszKernel N α)
  apply compact_convolution (TfcTf000.rieszKernel_measurable N α)
    (TfcTf000.rieszKernel_nonneg hα hαN) _
    (TfcTf000.rieszKernel_integrableOn_ball hN hα hαN (2*R))
  rw [TfcTf000.rieszKernel_eq_norm_rpow hαN]
  intro x y hxy
  dsimp
  rw [hxy]

end Spectral079
end
end

namespace Spectral079
def ContactInputs : Prop := (by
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
    let _rad := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, ∀ᵐ x ∂volume, f x = g ‖x-a‖;
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x-a‖;
    let S := centeredClasses (fun u => ground u ∧ dec 0 u)
    IsCompact S ∧
    (∀ θ : SphereClass N → ℝ, (∀ z ∈ S, Occ p q z (θ z)) →
      ContinuousOn θ S → Charts S θ) ∧
    (∀ u : X → ℝ, ground u → dec 0 u →
      ∀ R L : ℝ, 0 < R → 0 < L → L^(q-2) = q*(p-2)/(2*(q-p)) →
      (∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R) →
      (∀ᵐ x ∂coreMeasure N R, L ≤ u x) → CrossInput p q R K u))

open MeasureTheory Filter Topology Set Metric in
theorem contact_inputs (input : ContactInputs) : Remaining := by
  classical
  intro N α p q hN hα hαN hp hl hu X K potential D C E P admissible ground _rad dec
  obtain ⟨hc,hcharts,hcross⟩ := input N α p q hN hα hαN hp hl hu
  have hN' := lt_of_lt_of_le hαN (min_le_right 2 (N:ℝ))
  have hp0 : 0 < p := by linarith
  have hpq : p < q := by
    refine lt_trans ?_ hl
    rw [lt_div_iff₀ (by linarith : 0 < (N:ℝ) + α)]
    nlinarith [mul_pos (sub_pos.mpr hN') hp0]
  have hedge (u : X → ℝ) (hg : ground u) (hd : dec 0 u) :=
    edge_of_ground hN hα hN' hp hl hg.1.1 hg.1.2.1 hg.1.2.2.1 hg.1.2.2.2 hg.2.1
      hg.2.2.1 hg.2.2.2 hd
  constructor
  · let S := centeredClasses (fun u => ground u ∧ dec 0 u)
    have hocc (z : SphereClass N) : ∃ R : ℝ, z ∈ S → Occ p q z R := by
      by_cases hz : z ∈ S
      · obtain ⟨u,⟨hg,hd⟩,he⟩ := hz
        obtain ⟨R,L,hR,hL,hbal,hs,hj⟩ := hedge u hg hd
        refine ⟨R,fun _ => ⟨hR,L,hL,hbal,?_⟩⟩
        have hj' := (ae_restrict_iff' measurableSet_ball).mp hj
        filter_upwards [hg.2.1,he,hs,hj'] with x hx hxe hxs hxj
        rw [← hxe]
        exact ⟨fun hr => hxj (mem_ball_zero_iff.mpr hr),
          fun hr => le_antisymm (le_of_not_gt fun h => hr.not_gt (hxs.mp h)) hx⟩
      · exact ⟨0,fun h => (hz h).elim⟩
    choose θ hθ using hocc
    have ht : ContinuousOn θ S := occ_continuous hN (hp.trans hpq) hθ
    obtain ⟨F,hg,hf⟩ := finite_representatives (G:=fun u => ground u ∧ dec 0 u)
      (fun _ h => h.1.1.1) hc (discrete_of_charts hc ht (hcharts θ hθ ht))
    exact ⟨F,hg,fun u h hd => hf u ⟨h,hd⟩⟩
  · intro u hg hd
    obtain ⟨R,L,hR,hL,hbal,hs,hj⟩ := hedge u hg hd
    refine ⟨R,hR,hs,⟨L,hL,hj⟩,?_⟩
    exact diag_operator hp hpq hL hbal hj hg.1.1 hd (actual_riesz hN hα hN' R)
      (hcross u hg hd R L hR hL hbal hs hj)


theorem contact_reduction (input : ContactInputs) : (by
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
           Module.rank ℝ M ≤ 1))) := reduction (contact_inputs input)
end Spectral079
end

