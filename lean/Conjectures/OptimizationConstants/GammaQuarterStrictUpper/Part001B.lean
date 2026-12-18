import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part000
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part001

-- 来源单元：LSG.Weierstrass.Degree
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
open Module Filter Complex Set
open scoped Topology

section
noncomputable section

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sigma_eq_mul_sigmaProd (u : ℂ) : sigma L u = u * sigmaProd L u := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma continuous_sigma : Continuous (sigma L) := (differentiable_sigma L).continuous

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma continuous_sigmaProd : Continuous (sigmaProd L) := (differentiable_sigmaProd L).continuous

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma differentiableAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    DifferentiableAt ℂ ℘[L] z :=
  L.differentiableOn_weierstrassP.differentiableAt ((isOpen_compl_lattice L).mem_nhds hz)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma continuousAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) : ContinuousAt ℘[L] z :=
  (differentiableAt_weierstrassP L hz).continuousAt

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma continuousAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) : ContinuousAt ℘'[L] z :=
  (differentiableAt_derivWeierstrassP L hz).continuousAt

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma weierstrassP_add_mem (u : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) : ℘[L] (u + ω) = ℘[L] u :=
  L.weierstrassP_add_coe u ⟨ω, hω⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma derivWeierstrassP_add_mem (u : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) :
    ℘'[L] (u + ω) = ℘'[L] u :=
  L.derivWeierstrassP_add_coe u ⟨ω, hω⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma weierstrassP_eq_except_zero (u : ℂ) : ℘[L] u = L.weierstrassPExcept 0 u + 1 / u ^ 2 := by
  have := L.weierstrassPExcept_add ⟨0, L.lattice.zero_mem⟩ u
  simp only [sub_zero, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at this
  rw [← this]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma derivWeierstrassP_eq_except_zero (u : ℂ) : ℘'[L] u = L.derivWeierstrassPExcept 0 u - 2 / u
    ^ 3 := by
  have := L.derivWeierstrassPExcept_def ⟨0, L.lattice.zero_mem⟩ u
  simp only [sub_zero] at this
  rw [this]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma continuousAt_weierstrassPExcept_zero : ContinuousAt (L.weierstrassPExcept 0) 0 :=
  (L.analyticAt_weierstrassPExcept 0).continuousAt

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma continuousAt_derivWeierstrassPExcept_zero : ContinuousAt (L.derivWeierstrassPExcept 0) 0 :=
  (L.analyticAt_derivWeierstrassPExcept 0).continuousAt


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sigma_add' {ω : ℂ} (hω : ω ∈ L.lattice) (u : ℂ) :
    sigma L (u + ω) = (sigmaSign L ω * exp (eta L ω * (u + ω / 2))) * sigma L u :=
  sigma_add L hω u

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sigmaSign_mul_exp_ne_zero (ω v : ℂ) : sigmaSign L ω * exp v ≠ 0 :=
  mul_ne_zero (sigmaSign_ne_zero L ω) (exp_ne_zero v)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exp_mul_exp_eq {e a b c : ℂ} (h : a + b = 2 * c) :
    exp (e * a) * exp (e * b) = exp (e * c) * exp (e * c) := by
  rw [← exp_add, ← exp_add]
  congr 1
  linear_combination e * h


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dslope_eq_div {f : ℂ → ℂ} {a u : ℂ} (hu : u ≠ a) :
    dslope f a u = (f u - f a) / (u - a) := by
  rw [dslope_of_ne _ hu, slope_def_field]




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def degF (z u : ℂ) : ℂ :=
  (℘[L] u - ℘[L] z) * sigma L u ^ 2 / (sigma L (u - z) * sigma L (u + z))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma degF_add (z : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) (u : ℂ) :
    degF L z (u + ω) = degF L z u := by
  unfold degF
  rw [weierstrassP_add_mem L u hω, sigma_add' L hω u, show u + ω - z = (u - z) + ω by ring,
    sigma_add' L hω (u - z), show u + ω + z = (u + z) + ω by ring, sigma_add' L hω (u + z)]
  set s := sigmaSign L ω
  set e := eta L ω
  have hE := exp_mul_exp_eq (e := e) (a := u - z + ω / 2) (b := u + z + ω / 2) (c := u + ω / 2)
    (by ring)
  have hK : s * s * (exp (e * (u + ω / 2)) * exp (e * (u + ω / 2))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sigmaSign_ne_zero L ω) (sigmaSign_ne_zero L ω))
      (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))
  rw [show s * exp (e * (u - z + ω / 2)) * sigma L (u - z) *
      (s * exp (e * (u + z + ω / 2)) * sigma L (u + z)) =
      sigma L (u - z) * sigma L (u + z) *
        (s * s * (exp (e * (u - z + ω / 2)) * exp (e * (u + z + ω / 2)))) by ring, hE,
    show (℘[L] u - ℘[L] z) * (s * exp (e * (u + ω / 2)) * sigma L u) ^ 2 =
      (℘[L] u - ℘[L] z) * sigma L u ^ 2 *
        (s * s * (exp (e * (u + ω / 2)) * exp (e * (u + ω / 2)))) by ring,
    mul_div_mul_right _ _ hK]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma degF_neg (z u : ℂ) : degF L z (-u) = degF L z u := by
  unfold degF
  rw [weierstrassP_neg, sigma_neg, show -u - z = -(u + z) by ring, sigma_neg,
    show -u + z = -(u - z) by ring, sigma_neg]
  rw [neg_sq, neg_mul_neg, mul_comm (sigma L (u + z)) (sigma L (u - z))]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def degS (z : ℂ) : Set ℂ := {u | u ∈ L.lattice ∨ u - z ∈ L.lattice ∨ u + z ∈ L.lattice}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma discr_degS (z : ℂ) : Discr (degS L z) := by
  have h := ((discr_add L 0).union (discr_sub L z)).union (discr_add L z)
  convert h using 1
  ext u
  simp [degS, or_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma degS_add {z u ω : ℂ} (hu : u ∈ degS L z) (hω : ω ∈ L.lattice) : u + ω ∈ degS L z := by
  rcases hu with h | h | h
  · exact Or.inl (add_mem h hω)
  · right; left
    rw [show u + ω - z = (u - z) + ω by ring]; exact add_mem h hω
  · right; right
    rw [show u + ω + z = (u + z) + ω by ring]; exact add_mem h hω

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma differentiableAt_degF {z x : ℂ} (hx : x ∉ degS L z) : DifferentiableAt ℂ (degF L z) x := by
  have h0 : x ∉ L.lattice := fun h => hx (Or.inl h)
  have h1 : x - z ∉ L.lattice := fun h => hx (Or.inr (Or.inl h))
  have h2 : x + z ∉ L.lattice := fun h => hx (Or.inr (Or.inr h))
  have hP := differentiableAt_weierstrassP L h0
  have hs := differentiable_sigma L
  unfold degF
  refine DifferentiableAt.div
    (c := fun u : ℂ => (℘[L] u - ℘[L] z) * sigma L u ^ 2)
    (d := fun u : ℂ => sigma L (u - z) * sigma L (u + z))
    ?_ ?_ (mul_ne_zero (sigma_ne_zero L h1) (sigma_ne_zero L h2))
  · exact (hP.sub_const _).mul ((hs x).pow 2)
  · exact ((hs _).comp x (differentiableAt_id.sub_const z)).mul
      ((hs _).comp x (differentiableAt_id.add_const z))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma locBdd_degF_zero {z : ℂ} (hz : z ∉ L.lattice) : LocBdd (degF L z) 0 := by
  have hz' : -z ∉ L.lattice := fun h => hz (by simpa using neg_mem h)
  set g : ℂ → ℂ := fun u => (1 + u ^ 2 * L.weierstrassPExcept 0 u - u ^ 2 * ℘[L] z) * sigmaProd
      L u ^ 2 /
    (sigma L (u - z) * sigma L (u + z))
  have hc : ContinuousAt g 0 := by
    refine ContinuousAt.div
      (f := fun u : ℂ => ((1 + u ^ 2 * L.weierstrassPExcept 0 u - u ^ 2 * ℘[L] z) * sigmaProd
      L u ^ 2))
      (g := fun u : ℂ => ((sigma L (u - z) * sigma L (u + z)))) ?_ ?_ ?_
    · exact ((continuousAt_const.add ((continuousAt_id.pow 2).mul
        (continuousAt_weierstrassPExcept_zero L))).sub ((continuousAt_id.pow 2).mul
        continuousAt_const)).mul ((continuous_sigmaProd L).continuousAt.pow 2)
    · exact ((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [zero_sub, zero_add]
      exact mul_ne_zero (sigma_ne_zero L hz') (sigma_ne_zero L hz)
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u ≠ 0 := hu
  simp only [g, degF, sigma_eq_mul_sigmaProd L u, weierstrassP_eq_except_zero L u]
  congr 1
  field_simp
  ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma locBdd_degF_self {z : ℂ} (hz : z ∉ L.lattice) (h2 : 2 * z ∉ L.lattice) :
    LocBdd (degF L z) z := by
  set g : ℂ → ℂ := fun u => dslope ℘[L] z u * sigma L u ^ 2 /
    (sigmaProd L (u - z) * sigma L (u + z))
  have hc : ContinuousAt g z := by
    refine ContinuousAt.div
      (f := fun u : ℂ => (dslope ℘[L] z u * sigma L u ^ 2))
      (g := fun u : ℂ => ((sigmaProd L (u - z) * sigma L (u + z)))) ?_ ?_ ?_
    · exact (continuousAt_dslope_same.mpr (differentiableAt_weierstrassP L hz)).mul
        ((continuous_sigma L).continuousAt.pow 2)
    · exact ((continuous_sigmaProd L).continuousAt.comp (continuousAt_id.sub
        continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [sub_self, sigmaProd_zero, one_mul]
      exact sigma_ne_zero L (by rwa [← two_mul])
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u - z ≠ 0 := sub_ne_zero.mpr hu
  simp only [g, degF, dslope_eq_div hu, sigma_eq_mul_sigmaProd L (u - z)]
  field_simp


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma locBdd_mul_degF_self_of_two_mul_mem {z : ℂ} (hz : z ∉ L.lattice) (h2 : 2 * z ∈ L.lattice) :
    LocBdd (fun u => (u - z) * degF L z u) z := by
  set s := sigmaSign L (2 * z)
  set e := eta L (2 * z)
  set g : ℂ → ℂ := fun u => dslope ℘[L] z u * sigma L u ^ 2 /
    (sigmaProd L (u - z) ^ 2 * (s * exp (e * u)))
  have hc : ContinuousAt g z := by
    refine ContinuousAt.div
      (f := fun u : ℂ => (dslope ℘[L] z u * sigma L u ^ 2))
      (g := fun u : ℂ => ((sigmaProd L (u - z) ^ 2 * (s * exp (e * u))))) ?_ ?_ ?_
    · exact (continuousAt_dslope_same.mpr (differentiableAt_weierstrassP L hz)).mul
        ((continuous_sigma L).continuousAt.pow 2)
    · exact (((continuous_sigmaProd L).continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).pow 2).mul (by fun_prop)
    · simp only [sub_self, sigmaProd_zero, one_pow, one_mul]
      exact sigmaSign_mul_exp_ne_zero L _ _
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u - z ≠ 0 := sub_ne_zero.mpr hu
  have hσ : sigma L (u + z) = s * exp (e * u) * sigma L (u - z) := by
    have := sigma_add L h2 (u - z)
    rw [show u - z + 2 * z = u + z by ring, show u - z + 2 * z / 2 = u by ring] at this
    exact this
  have hne := sigmaSign_mul_exp_ne_zero L (2 * z) (e * u)
  simp only [g, degF, dslope_eq_div hu, hσ, sigma_eq_mul_sigmaProd L (u - z)]
  field_simp



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sigma_identity {z : ℂ} (hz : z ∉ L.lattice) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ u ∉ L.lattice,
      (℘[L] u - ℘[L] z) * sigma L u ^ 2 = C * (sigma L (u - z) * sigma L (u + z)) := by
  have hb : ∀ s ∈ degS L z, s - z ∉ L.lattice → LocBdd (degF L z) s := by
    intro s hs hsz
    rcases hs with h | h | h
    · have := (locBdd_degF_zero L hz).of_periodic (ω := s) (fun u => degF_add L z h u)
      rwa [zero_add] at this
    · exact absurd h hsz
    · have h2 : 2 * z ∉ L.lattice := by
        intro h2
        apply hsz
        have := sub_mem h h2
        rwa [show s + z - 2 * z = s - z by ring] at this
      have h1 := ((locBdd_degF_self L hz h2).of_even (degF_neg L z)).of_periodic (ω := s + z)
        (fun u => degF_add L z h u)
      rwa [show -z + (s + z) = s by ring] at h1
  have ha : LocBdd (fun u => (u - z) * degF L z u) z := by
    by_cases h2 : 2 * z ∈ L.lattice
    · exact locBdd_mul_degF_self_of_two_mul_mem L hz h2
    · exact (LocBdd.of_continuousAt (f := fun u => u - z) (by fun_prop)).mul
        (locBdd_degF_self L hz h2)
  obtain ⟨C, hC⟩ := eq_const_of_simple_pole L z (discr_degS L z)
    (fun u hu ω hω => degS_add L hu hω) (fun u _ ω hω => degF_add L z hω u)
    (fun x hx => differentiableAt_degF L hx) hb ha
  have key : ∀ u ∉ L.lattice,
      (℘[L] u - ℘[L] z) * sigma L u ^ 2 = C * (sigma L (u - z) * sigma L (u + z)) := by
    intro u hu
    by_cases hS : u ∈ degS L z
    · rcases hS with h | h | h
      · exact absurd h hu
      · have hP : ℘[L] u = ℘[L] z := by
          have := weierstrassP_add_mem L z h
          rwa [show z + (u - z) = u by ring] at this
        rw [hP, (sigma_eq_zero_iff L).mpr h]
        ring
      · have hP : ℘[L] u = ℘[L] z := by
          have := weierstrassP_add_mem L (-z) h
          rwa [show -z + (u + z) = u by ring, weierstrassP_neg] at this
        rw [hP, (sigma_eq_zero_iff L).mpr h]
        ring
    · have h1 : u - z ∉ L.lattice := fun h => hS (Or.inr (Or.inl h))
      have h2 : u + z ∉ L.lattice := fun h => hS (Or.inr (Or.inr h))
      have := hC u hS
      unfold degF at this
      rw [div_eq_iff (mul_ne_zero (sigma_ne_zero L h1) (sigma_ne_zero L h2))] at this
      exact this
  refine ⟨C, fun hC0 => ?_, key⟩
  obtain ⟨u, hu, hM⟩ := exists_norm_weierstrassP_gt L ‖℘[L] z‖
  have := key u hu
  rw [hC0, zero_mul, mul_eq_zero] at this
  rcases this with h | h
  · rw [sub_eq_zero.mp h] at hM
    exact lt_irrefl _ hM
  · exact sigma_ne_zero L hu (pow_eq_zero_iff (by norm_num) |>.mp h)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weierstrassP_eq_iff {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) :
    ℘[L] w = ℘[L] z ↔ w - z ∈ L.lattice ∨ w + z ∈ L.lattice := by
  constructor
  · intro h
    obtain ⟨C, hC, key⟩ := sigma_identity L hz
    have := key w hw
    rw [h, sub_self, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero] at this
    rcases this with h0 | h0 | h0
    · exact absurd h0 hC
    · exact Or.inl ((sigma_eq_zero_iff L).mp h0)
    · exact Or.inr ((sigma_eq_zero_iff L).mp h0)
  · rintro (h | h)
    · have := weierstrassP_add_mem L z h
      rwa [show z + (w - z) = w by ring] at this
    · have := weierstrassP_add_mem L (-z) h
      rwa [show -z + (w + z) = w by ring, weierstrassP_neg] at this


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem derivWeierstrassP_eq_zero_iff {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z = 0 ↔ 2 * z ∈ L.lattice := by
  constructor
  · intro h
    obtain ⟨C, hC, key⟩ := sigma_identity L hz
    have hs := differentiable_sigma L
    have hL : HasDerivAt (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2)
        (℘'[L] z * sigma L z ^ 2 + (℘[L] z - ℘[L] z) * (2 * sigma L z ^ 1 * deriv (sigma L) z))
        z := by
      have := ((hasDerivAt_weierstrassP L hz).sub_const (℘[L] z)).mul ((hs z).hasDerivAt.pow 2)
      convert this using 1
    have hR : HasDerivAt (fun u => C * (sigma L (u - z) * sigma L (u + z)))
        (C * (deriv (sigma L) (z - z) * 1 * sigma L (z + z) +
          sigma L (z - z) * (deriv (sigma L) (z + z) * 1))) z := by
      have h1 : HasDerivAt (fun u => sigma L (u - z)) (deriv (sigma L) (z - z) * 1) z :=
        (hs (z - z)).hasDerivAt.comp (h := fun u => u - z) z ((hasDerivAt_id' z).sub_const z)
      have h2 : HasDerivAt (fun u => sigma L (u + z)) (deriv (sigma L) (z + z) * 1) z :=
        (hs (z + z)).hasDerivAt.comp (h := fun u => u + z) z ((hasDerivAt_id' z).add_const z)
      exact (h1.mul h2).const_mul C
    have heq : (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2) =ᶠ[𝓝 z]
        fun u => C * (sigma L (u - z) * sigma L (u + z)) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
      exact key u hu
    have := hL.unique (hR.congr_of_eventuallyEq heq)
    rw [h, sub_self, sub_self, deriv_sigma_zero, sigma_zero] at this
    simp only [zero_mul, add_zero, mul_one, one_mul] at this
    have h0 : sigma L (z + z) = 0 := by
      rcases mul_eq_zero.mp this.symm with h' | h'
      · exact absurd h' hC
      · exact h'
    rw [← two_mul] at h0
    exact (sigma_eq_zero_iff L).mp h0
  · intro h
    have := derivWeierstrassP_half L h
    rwa [mul_div_cancel_left₀ _ two_ne_zero] at this

end LSG.Weierstrass

end
end
end

-- 来源单元：LSG.Weierstrass.Addition
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
open Module Filter Complex Set
open scoped Topology

section
noncomputable section

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vieta_three {a b c x₁ x₂ x₃ : ℂ} (h₁ : 4 * x₁ ^ 3 + a * x₁ ^ 2 + b * x₁ + c = 0)
    (h₂ : 4 * x₂ ^ 3 + a * x₂ ^ 2 + b * x₂ + c = 0) (h₃ : 4 * x₃ ^ 3 + a * x₃ ^ 2 + b * x₃ + c = 0)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) : x₁ + x₂ + x₃ = -a / 4 := by
  have q12 : 4 * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) + a * (x₁ + x₂) + b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h12)
    linear_combination h₁ - h₂
  have q13 : 4 * (x₁ ^ 2 + x₁ * x₃ + x₃ ^ 2) + a * (x₁ + x₃) + b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h13)
    linear_combination h₁ - h₃
  have : 4 * (x₁ + x₂ + x₃) + a = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h23)
    linear_combination q12 - q13
  linear_combination this / 4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma notMem_of_sub {x y : ℂ} (hx : x ∉ L.lattice) (hy : y ∈ L.lattice) : x - y ∉ L.lattice :=
  fun h => hx (by simpa using add_mem h hy)

section Generic

variable {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hzw : z + w ∉ L.lattice)
  (hd : z - w ∉ L.lattice) (h1 : 2 * z + w ∉ L.lattice) (h2 : z + 2 * w ∉ L.lattice)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chordSlope (z w : ℂ) : ℂ := (℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chordFun (z w t : ℂ) : ℂ :=
  ℘'[L] t - chordSlope L z w * ℘[L] t - (℘'[L] z - chordSlope L z w * ℘[L] z)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def addF (z w t : ℂ) : ℂ :=
  chordFun L z w t * sigma L t ^ 3 /
    (sigma L (t - z) * sigma L (t - w) * sigma L (t + (z + w)))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def addS (z w : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ t - z ∈ L.lattice ∨ t - w ∈ L.lattice ∨ t + (z + w) ∈ L.lattice}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma discr_addS (z w : ℂ) : Discr (addS L z w) := by
  have h := (((discr_add L 0).union (discr_sub L z)).union (discr_sub L w)).union
    (discr_add L (z + w))
  convert h using 1
  ext u
  simp [addS, or_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma addS_add {t ω : ℂ} (ht : t ∈ addS L z w) (hω : ω ∈ L.lattice) : t + ω ∈ addS L z w := by
  rcases ht with h | h | h | h
  · exact Or.inl (add_mem h hω)
  · right; left; rw [show t + ω - z = (t - z) + ω by ring]; exact add_mem h hω
  · right; right; left; rw [show t + ω - w = (t - w) + ω by ring]; exact add_mem h hω
  · right; right; right; rw [show t + ω + (z + w) = (t + (z + w)) + ω by ring]; exact add_mem h hω

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chordFun_add (z w t : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) :
    chordFun L z w (t + ω) = chordFun L z w t := by
  unfold chordFun
  rw [weierstrassP_add_mem L t hω, derivWeierstrassP_add_mem L t hω]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma addF_add (z w t : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) : addF L z w (t + ω) = addF L z w t := by
  unfold addF
  rw [chordFun_add L z w t hω, sigma_add' L hω t, show t + ω - z = (t - z) + ω by ring,
    sigma_add' L hω (t - z), show t + ω - w = (t - w) + ω by ring, sigma_add' L hω (t - w),
    show t + ω + (z + w) = (t + (z + w)) + ω by ring, sigma_add' L hω (t + (z + w))]
  set s := sigmaSign L ω
  set e := eta L ω
  have hE : exp (e * (t - z + ω / 2)) * exp (e * (t - w + ω / 2)) *
      exp (e * (t + (z + w) + ω / 2)) =
      exp (e * (t + ω / 2)) * exp (e * (t + ω / 2)) * exp (e * (t + ω / 2)) := by
    simp only [← exp_add]
    congr 1
    ring
  have hK : s * s * s * (exp (e * (t + ω / 2)) * exp (e * (t + ω / 2)) *
      exp (e * (t + ω / 2))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sigmaSign_ne_zero L ω) (sigmaSign_ne_zero L ω))
      (sigmaSign_ne_zero L ω)) (mul_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))
      (exp_ne_zero _))
  rw [show s * exp (e * (t - z + ω / 2)) * sigma L (t - z) *
      (s * exp (e * (t - w + ω / 2)) * sigma L (t - w)) *
      (s * exp (e * (t + (z + w) + ω / 2)) * sigma L (t + (z + w))) =
      sigma L (t - z) * sigma L (t - w) * sigma L (t + (z + w)) *
        (s * s * s * (exp (e * (t - z + ω / 2)) * exp (e * (t - w + ω / 2)) *
          exp (e * (t + (z + w) + ω / 2)))) by ring, hE,
    show chordFun L z w t * (s * exp (e * (t + ω / 2)) * sigma L t) ^ 3 =
      chordFun L z w t * sigma L t ^ 3 * (s * s * s * (exp (e * (t + ω / 2)) *
        exp (e * (t + ω / 2)) * exp (e * (t + ω / 2)))) by ring,
    mul_div_mul_right _ _ hK]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma differentiableAt_chordFun {t : ℂ} (ht : t ∉ L.lattice) :
    DifferentiableAt ℂ (chordFun L z w) t := by
  unfold chordFun
  exact ((differentiableAt_derivWeierstrassP L ht).sub
    ((differentiableAt_weierstrassP L ht).const_mul _)).sub_const _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma differentiableAt_addF {x : ℂ} (hx : x ∉ addS L z w) : DifferentiableAt ℂ (addF L z w) x := by
  have h0 : x ∉ L.lattice := fun h => hx (Or.inl h)
  have h1 : x - z ∉ L.lattice := fun h => hx (Or.inr (Or.inl h))
  have h2 : x - w ∉ L.lattice := fun h => hx (Or.inr (Or.inr (Or.inl h)))
  have h3 : x + (z + w) ∉ L.lattice := fun h => hx (Or.inr (Or.inr (Or.inr h)))
  have hs := differentiable_sigma L
  unfold addF
  refine DifferentiableAt.div
    (c := fun t : ℂ => chordFun L z w t * sigma L t ^ 3)
    (d := fun t : ℂ => sigma L (t - z) * sigma L (t - w) * sigma L (t + (z + w)))
    ?_ ?_ (mul_ne_zero (mul_ne_zero (sigma_ne_zero L h1) (sigma_ne_zero L h2)) (sigma_ne_zero L h3))
  · exact (differentiableAt_chordFun L h0).mul ((hs x).pow 3)
  · exact (((hs _).comp x (differentiableAt_id.sub_const z)).mul
      ((hs _).comp x (differentiableAt_id.sub_const w))).mul
      ((hs _).comp x (differentiableAt_id.add_const (z + w)))

include hz hw hzw hd in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pdiff_ne : ℘[L] z - ℘[L] w ≠ 0 := by
  intro h
  rw [sub_eq_zero, eq_comm] at h
  rcases (weierstrassP_eq_iff L hz hw).mp h with h' | h'
  · exact hd (by simpa using neg_mem h')
  · exact hzw (by rwa [add_comm] at h')

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chordFun_self : chordFun L z w z = 0 := by unfold chordFun; ring

include hz hw hzw hd in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chordFun_right : chordFun L z w w = 0 := by
  have := pdiff_ne L hz hw hzw hd
  unfold chordFun chordSlope
  field_simp
  ring

include hz hw hzw in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma locBdd_addF_zero : LocBdd (addF L z w) 0 := by
  set m := chordSlope L z w
  set ν := ℘'[L] z - m * ℘[L] z
  have hz' : -z ∉ L.lattice := fun h => hz (by simpa using neg_mem h)
  have hw' : -w ∉ L.lattice := fun h => hw (by simpa using neg_mem h)
  set g : ℂ → ℂ := fun t => (t ^ 3 * L.derivWeierstrassPExcept 0 t - 2 -
      m * (t ^ 3 * L.weierstrassPExcept 0 t + t) - ν * t ^ 3) * sigmaProd L t ^ 3 /
    (sigma L (t - z) * sigma L (t - w) * sigma L (t + (z + w)))
  have hc : ContinuousAt g 0 := by
    refine ContinuousAt.div
      (f := fun t : ℂ => ((t ^ 3 * L.derivWeierstrassPExcept 0 t - 2 -
      m * (t ^ 3 * L.weierstrassPExcept 0 t + t) - ν * t ^ 3) * sigmaProd L t ^ 3))
      (g := fun t : ℂ => ((sigma L (t - z) * sigma L (t - w) * sigma L (t + (z + w))))) ?_ ?_ ?_
    · refine ContinuousAt.mul
        (f := fun t : ℂ => t ^ 3 * L.derivWeierstrassPExcept 0 t - 2 -
          m * (t ^ 3 * L.weierstrassPExcept 0 t + t) - ν * t ^ 3)
        (g := fun t : ℂ => sigmaProd L t ^ 3)
        ?_ ((continuous_sigmaProd L).continuousAt.pow 3)
      exact ((((continuousAt_id.pow 3).mul (continuousAt_derivWeierstrassPExcept_zero L)).sub
        continuousAt_const).sub (continuousAt_const.mul (((continuousAt_id.pow 3).mul
        (continuousAt_weierstrassPExcept_zero L)).add continuousAt_id))).sub
        (continuousAt_const.mul (continuousAt_id.pow 3))
    · exact (((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const))).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [zero_sub, zero_add]
      exact mul_ne_zero (mul_ne_zero (sigma_ne_zero L hz') (sigma_ne_zero L hw'))
        (sigma_ne_zero L hzw)
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp only [g, addF, chordFun, sigma_eq_mul_sigmaProd L t, weierstrassP_eq_except_zero L t,
    derivWeierstrassP_eq_except_zero L t]
  congr 1
  field_simp
  ring

include hz hd h1 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma locBdd_addF_left : LocBdd (addF L z w) z := by
  set g : ℂ → ℂ := fun t => dslope (chordFun L z w) z t * sigma L t ^ 3 /
    (sigmaProd L (t - z) * sigma L (t - w) * sigma L (t + (z + w)))
  have hc : ContinuousAt g z := by
    refine ContinuousAt.div
      (f := fun t : ℂ => (dslope (chordFun L z w) z t * sigma L t ^ 3))
      (g := fun t : ℂ => ((sigmaProd L (t - z) * sigma L (t - w) * sigma L (t + (z + w))))) ?_ ?_ ?_
    · exact (continuousAt_dslope_same.mpr (differentiableAt_chordFun L hz)).mul
        ((continuous_sigma L).continuousAt.pow 3)
    · exact (((continuous_sigmaProd L).continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const))).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [sub_self, sigmaProd_zero, one_mul]
      refine mul_ne_zero (sigma_ne_zero L hd) (sigma_ne_zero L ?_)
      rwa [show z + (z + w) = 2 * z + w by ring]
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t - z ≠ 0 := sub_ne_zero.mpr ht
  simp only [g, addF, dslope_eq_div ht, chordFun_self, sub_zero, sigma_eq_mul_sigmaProd L (t - z)]
  field_simp

include hz hw hzw hd h2 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma locBdd_addF_right : LocBdd (addF L z w) w := by
  set g : ℂ → ℂ := fun t => dslope (chordFun L z w) w t * sigma L t ^ 3 /
    (sigma L (t - z) * sigmaProd L (t - w) * sigma L (t + (z + w)))
  have hd' : w - z ∉ L.lattice := fun h => hd (by simpa using neg_mem h)
  have hc : ContinuousAt g w := by
    refine ContinuousAt.div
      (f := fun t : ℂ => (dslope (chordFun L z w) w t * sigma L t ^ 3))
      (g := fun t : ℂ => ((sigma L (t - z) * sigmaProd L (t - w) * sigma L (t + (z + w))))) ?_ ?_ ?_
    · exact (continuousAt_dslope_same.mpr (differentiableAt_chordFun L hw)).mul
        ((continuous_sigma L).continuousAt.pow 3)
    · exact (((continuous_sigma L).continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigmaProd L).continuousAt.comp (continuousAt_id.sub continuousAt_const))).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [sub_self, sigmaProd_zero, mul_one]
      refine mul_ne_zero (sigma_ne_zero L hd') (sigma_ne_zero L ?_)
      rwa [show w + (z + w) = z + 2 * w by ring]
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t - w ≠ 0 := sub_ne_zero.mpr ht
  simp only [g, addF, dslope_eq_div ht, chordFun_right L hz hw hzw hd, sub_zero,
    sigma_eq_mul_sigmaProd L (t - w)]
  field_simp

include hzw h1 h2 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma locBdd_mul_addF_pole : LocBdd (fun t => (t - -(z + w)) * addF L z w t) (-(z + w)) := by
  have ha : -(z + w) ∉ L.lattice := fun h => hzw (by simpa using neg_mem h)
  set g : ℂ → ℂ := fun t => chordFun L z w t * sigma L t ^ 3 /
    (sigma L (t - z) * sigma L (t - w) * sigmaProd L (t + (z + w)))
  have hc : ContinuousAt g (-(z + w)) := by
    refine ContinuousAt.div
      (f := fun t : ℂ => (chordFun L z w t * sigma L t ^ 3))
      (g := fun t : ℂ => ((sigma L (t - z) * sigma L (t - w) * sigmaProd L (t + (z + w))))) ?_ ?_ ?_
    · exact (differentiableAt_chordFun L ha).continuousAt.mul
        ((continuous_sigma L).continuousAt.pow 3)
    · exact (((continuous_sigma L).continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const))).mul
        ((continuous_sigmaProd L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [neg_add_cancel, sigmaProd_zero, mul_one]
      refine mul_ne_zero (sigma_ne_zero L ?_) (sigma_ne_zero L ?_)
      · intro h; apply h1; have := neg_mem h; rwa [show -(-(z + w) - z) = 2 * z + w by ring] at this
      · intro h; apply h2; have := neg_mem h; rwa [show -(-(z + w) - w) = z + 2 * w by ring] at this
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t + (z + w) ≠ 0 := by
    intro h; apply ht; simp only [mem_singleton_iff]; linear_combination h
  simp only [g, addF, sub_neg_eq_add, sigma_eq_mul_sigmaProd L (t + (z + w))]
  field_simp

include hz hw hzw hd h1 h2 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chordFun_neg_add : chordFun L z w (-(z + w)) = 0 := by
  have hb : ∀ s ∈ addS L z w, s - -(z + w) ∉ L.lattice → LocBdd (addF L z w) s := by
    intro s hs hsa
    rcases hs with h | h | h | h
    · have := (locBdd_addF_zero L hz hw hzw).of_periodic (ω := s) (fun t => addF_add L z w t h)
      rwa [zero_add] at this
    · have := (locBdd_addF_left L hz hd h1).of_periodic (ω := s - z)
        (fun t => addF_add L z w t h)
      rwa [show z + (s - z) = s by ring] at this
    · have := (locBdd_addF_right L hz hw hzw hd h2).of_periodic (ω := s - w)
        (fun t => addF_add L z w t h)
      rwa [show w + (s - w) = s by ring] at this
    · exact absurd (by rwa [sub_neg_eq_add]) hsa
  obtain ⟨C, hC⟩ := eq_const_of_simple_pole L (-(z + w)) (discr_addS L z w)
    (fun u hu ω hω => addS_add L hu hω) (fun u _ ω hω => addF_add L z w u hω)
    (fun x hx => differentiableAt_addF L hx) hb (locBdd_mul_addF_pole L hzw h1 h2)
  have ha : -(z + w) ∉ L.lattice := fun h => hzw (by simpa using neg_mem h)
  have hs := continuous_sigma L
  have key := eq_of_eventuallyEq_nhdsNE
    (F₁ := fun t => C * (sigma L (t - z) * sigma L (t - w) * sigma L (t + (z + w))))
    (F₂ := fun t => chordFun L z w t * sigma L t ^ 3) (u := -(z + w)) (by fun_prop)
    ((differentiableAt_chordFun L ha).continuousAt.mul (hs.continuousAt.pow 3)) (by
      filter_upwards [discr_addS L z w (-(z + w))] with t ht
      have h1 : t - z ∉ L.lattice := fun h => ht (Or.inr (Or.inl h))
      have h2 : t - w ∉ L.lattice := fun h => ht (Or.inr (Or.inr (Or.inl h)))
      have h3 : t + (z + w) ∉ L.lattice := fun h => ht (Or.inr (Or.inr (Or.inr h)))
      have := hC t ht
      unfold addF at this
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero (sigma_ne_zero L h1) (sigma_ne_zero L h2))
        (sigma_ne_zero L h3))] at this
      exact this.symm)
  simp only [neg_add_cancel, sigma_zero, mul_zero] at key
  rcases mul_eq_zero.mp key.symm with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) (sigma_ne_zero L ha)

include hz hw hzw hd h1 h2 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma addition_generic :
    ℘[L] (z + w) = -℘[L] z - ℘[L] w + chordSlope L z w ^ 2 / 4 ∧
      ℘'[L] (z + w) = -chordSlope L z w * (℘[L] (z + w) - ℘[L] z) - ℘'[L] z := by
  have hφ := chordFun_neg_add L hz hw hzw hd h1 h2
  have hne := pdiff_ne L hz hw hzw hd
  set m := chordSlope L z w with hm
  set ν := ℘'[L] z - m * ℘[L] z with hν
  unfold chordFun at hφ
  rw [L.derivWeierstrassP_neg, L.weierstrassP_neg] at hφ
  rw [← hm] at hφ
  set x₁ := ℘[L] z
  set x₂ := ℘[L] w
  set x₃ := ℘[L] (z + w)
  have hy₃ : ℘'[L] (z + w) = -(m * x₃ + ν) := by linear_combination -hφ
  have hy₂ : ℘'[L] w = m * x₂ + ν := by
    have : m * (x₁ - x₂) = ℘'[L] z - ℘'[L] w := by
      rw [hm]
      change (℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w) * (℘[L] z - ℘[L] w) = _
      exact div_mul_cancel₀ _ hne
    linear_combination this
  have c₁ := L.derivWeierstrassP_sq z hz
  have c₂ := L.derivWeierstrassP_sq w hw
  have c₃ := L.derivWeierstrassP_sq (z + w) hzw
  have e₁ : 4 * x₁ ^ 3 + (-m ^ 2) * x₁ ^ 2 + (-(L.g₂ + 2 * m * ν)) * x₁ + (-(L.g₃ + ν ^ 2)) = 0
      := by
    linear_combination -c₁
  have e₂ : 4 * x₂ ^ 3 + (-m ^ 2) * x₂ ^ 2 + (-(L.g₂ + 2 * m * ν)) * x₂ + (-(L.g₃ + ν ^ 2)) = 0
      := by
    linear_combination -c₂ + (℘'[L] w + m * x₂ + ν) * hy₂
  have e₃ : 4 * x₃ ^ 3 + (-m ^ 2) * x₃ ^ 2 + (-(L.g₂ + 2 * m * ν)) * x₃ + (-(L.g₃ + ν ^ 2)) = 0
      := by
    linear_combination -c₃ + (℘'[L] (z + w) - m * x₃ - ν) * hy₃
  have d₁₂ : x₁ ≠ x₂ := sub_ne_zero.mp hne
  have d₁₃ : x₁ ≠ x₃ := by
    intro h
    rcases (weierstrassP_eq_iff L hz hzw).mp h.symm with h' | h'
    · exact hw (by rwa [show z + w - z = w by ring] at h')
    · exact h1 (by rwa [show z + w + z = 2 * z + w by ring] at h')
  have d₂₃ : x₂ ≠ x₃ := by
    intro h
    rcases (weierstrassP_eq_iff L hw hzw).mp h.symm with h' | h'
    · exact hz (by rwa [show z + w - w = z by ring] at h')
    · exact h2 (by rwa [show z + w + w = z + 2 * w by ring] at h')
  have hsum := vieta_three e₁ e₂ e₃ d₁₂ d₁₃ d₂₃
  refine ⟨by linear_combination hsum, ?_⟩
  rw [hy₃, hν]
  ring

end Generic


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eventually_generic (z w₀ : ℂ) :
    ∀ᶠ w in 𝓝[≠] w₀, w ∉ L.lattice ∧ z + w ∉ L.lattice ∧ z - w ∉ L.lattice ∧
      2 * z + w ∉ L.lattice ∧ z + 2 * w ∉ L.lattice := by
  filter_upwards [discr_affine L one_ne_zero 0 w₀, discr_affine L one_ne_zero z w₀,
    discr_affine L (neg_ne_zero.mpr one_ne_zero) z w₀, discr_affine L one_ne_zero (2 * z) w₀,
    discr_affine L two_ne_zero z w₀] with w h₁ h₂ h₃ h₄ h₅
  simp only [one_mul, add_zero, neg_mul] at h₁ h₂ h₃ h₄ h₅
  refine ⟨h₁, by rwa [add_comm], by rwa [neg_add_eq_sub] at h₃, by rwa [add_comm],
    by rwa [add_comm]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma continuousAt_chordSlope {z w : ℂ} (hw : w ∉ L.lattice) (hne : ℘[L] z - ℘[L] w ≠ 0) :
    ContinuousAt (fun v => chordSlope L z v) w := by
  unfold chordSlope
  exact (continuousAt_const.sub (continuousAt_derivWeierstrassP L hw)).div
    (continuousAt_const.sub (continuousAt_weierstrassP L hw)) hne


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weierstrassP_add {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hzw : z + w ∉ L.lattice) (hd : z - w ∉ L.lattice) :
    ℘[L] (z + w) = -℘[L] z - ℘[L] w + chordSlope L z w ^ 2 / 4 := by
  refine eq_of_eventuallyEq_nhdsNE (F₁ := fun v => ℘[L] (z + v))
    (F₂ := fun v => -℘[L] z - ℘[L] v + chordSlope L z v ^ 2 / 4)
    ((continuousAt_weierstrassP L hzw).comp (continuousAt_const.add continuousAt_id))
    ((continuousAt_const.sub (continuousAt_weierstrassP L hw)).add
      (((continuousAt_chordSlope L hw (pdiff_ne L hz hw hzw hd)).pow 2).div_const _)) ?_
  filter_upwards [eventually_generic L z w] with v ⟨h₁, h₂, h₃, h₄, h₅⟩
  exact (addition_generic L hz h₁ h₂ h₃ h₄ h₅).1


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem derivWeierstrassP_add {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hzw : z + w ∉ L.lattice) (hd : z - w ∉ L.lattice) :
    ℘'[L] (z + w) = -chordSlope L z w * (℘[L] (z + w) - ℘[L] z) - ℘'[L] z := by
  refine eq_of_eventuallyEq_nhdsNE (F₁ := fun v => ℘'[L] (z + v))
    (F₂ := fun v => -chordSlope L z v * (℘[L] (z + v) - ℘[L] z) - ℘'[L] z)
    ((continuousAt_derivWeierstrassP L hzw).comp (continuousAt_const.add continuousAt_id))
    (((continuousAt_chordSlope L hw (pdiff_ne L hz hw hzw hd)).neg.mul
      (((continuousAt_weierstrassP L hzw).comp (continuousAt_const.add continuousAt_id)).sub
      continuousAt_const)).sub continuousAt_const) ?_
  filter_upwards [eventually_generic L z w] with v ⟨h₁, h₂, h₃, h₄, h₅⟩
  exact (addition_generic L hz h₁ h₂ h₃ h₄ h₅).2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tangentSlope (z : ℂ) : ℂ := (6 * ℘[L] z ^ 2 - L.g₂ / 2) / ℘'[L] z

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma notMem_of_two_mul_notMem {z : ℂ} (h2 : 2 * z ∉ L.lattice) : z ∉ L.lattice :=
  fun h => h2 (by simpa [two_mul] using add_mem h h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma derivWeierstrassP_ne_zero {z : ℂ} (h2 : 2 * z ∉ L.lattice) : ℘'[L] z ≠ 0 := by
  rw [Ne, derivWeierstrassP_eq_zero_iff L (notMem_of_two_mul_notMem L h2)]
  exact h2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chordSlope_eq_dslope {z v : ℂ} (hv : v ≠ z) (hne : ℘[L] z - ℘[L] v ≠ 0) :
    chordSlope L z v = dslope ℘'[L] z v / dslope ℘[L] z v := by
  rw [dslope_eq_div hv, dslope_eq_div hv]
  have hv' : v - z ≠ 0 := sub_ne_zero.mpr hv
  have hne' : ℘[L] v - ℘[L] z ≠ 0 := by
    intro h; apply hne; linear_combination -h
  unfold chordSlope
  field_simp
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma continuousAt_slope_quot {z : ℂ} (h2 : 2 * z ∉ L.lattice) :
    ContinuousAt (fun v => dslope ℘'[L] z v / dslope ℘[L] z v) z := by
  have hz := notMem_of_two_mul_notMem L h2
  refine ContinuousAt.div (continuousAt_dslope_same.mpr (differentiableAt_derivWeierstrassP L hz))
    (continuousAt_dslope_same.mpr (differentiableAt_weierstrassP L hz)) ?_
  rw [dslope_same, L.deriv_weierstrassP]
  exact derivWeierstrassP_ne_zero L h2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slope_quot_self {z : ℂ} (h2 : 2 * z ∉ L.lattice) :
    dslope ℘'[L] z z / dslope ℘[L] z z = tangentSlope L z := by
  have hz := notMem_of_two_mul_notMem L h2
  rw [dslope_same, dslope_same, L.deriv_weierstrassP, (hasDerivAt_derivWeierstrassP L hz).deriv]
  rfl


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eventually_near_self {z : ℂ} (h2 : 2 * z ∉ L.lattice) :
    ∀ᶠ v in 𝓝[≠] z, v ∉ L.lattice ∧ z + v ∉ L.lattice ∧ z - v ∉ L.lattice ∧ v ≠ z := by
  have hz := notMem_of_two_mul_notMem L h2
  have e1 : ∀ᶠ v in 𝓝 z, v ∉ L.lattice := (isOpen_compl_lattice L).mem_nhds hz
  have e2 : ∀ᶠ v in 𝓝 z, v ∉ {u | 1 * u + z ∈ L.lattice} :=
    (discr_affine L one_ne_zero z).eventually_nhds (by simpa [two_mul] using h2)
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2,
    discr_affine L (neg_ne_zero.mpr one_ne_zero) z z, self_mem_nhdsWithin] with v h₁ h₂ h₃ h₄
  simp only [one_mul, neg_mul] at h₂ h₃
  exact ⟨h₁, by rwa [add_comm], by rwa [neg_add_eq_sub] at h₃, h₄⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weierstrassP_two_mul {z : ℂ} (h2 : 2 * z ∉ L.lattice) :
    ℘[L] (2 * z) = -2 * ℘[L] z + tangentSlope L z ^ 2 / 4 := by
  have hz := notMem_of_two_mul_notMem L h2
  have h2' : z + z ∉ L.lattice := by rwa [← two_mul]
  have key := eq_of_eventuallyEq_nhdsNE (F₁ := fun v => ℘[L] (z + v))
    (F₂ := fun v => -℘[L] z - ℘[L] v + (dslope ℘'[L] z v / dslope ℘[L] z v) ^ 2 / 4) (u := z)
    ((continuousAt_weierstrassP L h2').comp (continuousAt_const.add continuousAt_id))
    ((continuousAt_const.sub (continuousAt_weierstrassP L hz)).add
      (((continuousAt_slope_quot L h2).pow 2).div_const _)) (by
      filter_upwards [eventually_near_self L h2] with v ⟨h₁, h₂, h₃, h₄⟩
      have hne := pdiff_ne L hz h₁ h₂ h₃
      rw [weierstrassP_add L hz h₁ h₂ h₃, chordSlope_eq_dslope L h₄ hne])
  simp only [slope_quot_self L h2] at key
  rw [two_mul, key]
  ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem derivWeierstrassP_two_mul {z : ℂ} (h2 : 2 * z ∉ L.lattice) :
    ℘'[L] (2 * z) = -tangentSlope L z * (℘[L] (2 * z) - ℘[L] z) - ℘'[L] z := by
  have hz := notMem_of_two_mul_notMem L h2
  have h2' : z + z ∉ L.lattice := by rwa [← two_mul]
  have key := eq_of_eventuallyEq_nhdsNE (F₁ := fun v => ℘'[L] (z + v))
    (F₂ := fun v => -(dslope ℘'[L] z v / dslope ℘[L] z v) * (℘[L] (z + v) - ℘[L] z) - ℘'[L] z)
    (u := z)
    ((continuousAt_derivWeierstrassP L h2').comp (continuousAt_const.add continuousAt_id))
    ((((continuousAt_slope_quot L h2).neg.mul
      (((continuousAt_weierstrassP L h2').comp (continuousAt_const.add continuousAt_id)).sub
      continuousAt_const))).sub continuousAt_const) (by
      filter_upwards [eventually_near_self L h2] with v ⟨h₁, h₂, h₃, h₄⟩
      have hne := pdiff_ne L hz h₁ h₂ h₃
      rw [derivWeierstrassP_add L hz h₁ h₂ h₃, chordSlope_eq_dslope L h₄ hne])
  simp only [slope_quot_self L h2] at key
  rw [two_mul, key]

end LSG.Weierstrass

end
end
end

-- 来源单元：LSG.LemniscateIndep.Symm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
noncomputable section

open Complex PeriodPair

namespace LSG.LemniscateIndep

variable {L : PeriodPair} {a : ℝ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mem_lattice_sq (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) {z : ℂ} :
    z ∈ L.lattice ↔ ∃ m n : ℤ, (m : ℂ) * a + n * (I * a) = z := by
  rw [PeriodPair.mem_lattice, h₁, h₂]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma I_mul_mem (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) {z : ℂ} (hz : z ∈ L.lattice) :
    I * z ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := (mem_lattice_sq h₁ h₂).1 hz
  refine (mem_lattice_sq h₁ h₂).2 ⟨-n, m, ?_⟩
  push_cast
  linear_combination (-(n : ℂ) * a) * I_sq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma conj_mem (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) {z : ℂ} (hz : z ∈ L.lattice) :
    (starRingEnd ℂ) z ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := (mem_lattice_sq h₁ h₂).1 hz
  refine (mem_lattice_sq h₁ h₂).2 ⟨m, -n, ?_⟩
  simp only [map_add, map_mul, map_intCast, conj_ofReal, conj_I]
  push_cast
  ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mulIEquiv (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) : L.lattice ≃ L.lattice where
  toFun l := ⟨I * l, I_mul_mem h₁ h₂ l.property⟩
  invFun l := ⟨I * (I * (I * l)), I_mul_mem h₁ h₂ (I_mul_mem h₁ h₂ (I_mul_mem h₁ h₂ l.property))⟩
  left_inv l := by
    ext; simp only
    linear_combination (I ^ 2 - 1) * (l : ℂ) * I_sq
  right_inv l := by
    ext; simp only
    linear_combination (I ^ 2 - 1) * (l : ℂ) * I_sq


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def conjEquiv (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) : L.lattice ≃ L.lattice where
  toFun l := ⟨(starRingEnd ℂ) l, conj_mem h₁ h₂ l.property⟩
  invFun l := ⟨(starRingEnd ℂ) l, conj_mem h₁ h₂ l.property⟩
  left_inv l := by ext; simp
  right_inv l := by ext; simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tsum_mulI (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (f : ℂ → ℂ) :
    ∑' l : L.lattice, f (I * l) = ∑' l : L.lattice, f l :=
  (mulIEquiv h₁ h₂).tsum_eq (fun l => f l)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tsum_conj (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (f : ℂ → ℂ) :
    ∑' l : L.lattice, f ((starRingEnd ℂ) l) = ∑' l : L.lattice, f l :=
  (conjEquiv h₁ h₂).tsum_eq (fun l => f l)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G_six_eq_zero (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) : L.G 6 = 0 := by
  have h := tsum_mulI h₁ h₂ (fun z => (z ^ 6)⁻¹)
  have hI6 : I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, I_sq]; norm_num
  simp only [mul_pow, hI6, neg_one_mul, inv_neg, tsum_neg] at h
  have : L.G 6 = -L.G 6 := by rw [PeriodPair.G]; exact h.symm
  linear_combination this / 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g₃_eq_zero_of_square (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) : L.g₃ = 0 := by
  rw [PeriodPair.g₃, G_six_eq_zero h₁ h₂, mul_zero]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma weierstrassP_I_mul (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (z : ℂ) :
    ℘[L] (I * z) = -℘[L] z := by
  have h := tsum_mulI h₁ h₂ (fun w => 1 / (I * z - w) ^ 2 - 1 / w ^ 2)
  have hpt : ∀ w : ℂ, 1 / (I * z - I * w) ^ 2 - 1 / (I * w) ^ 2 =
      -(1 / (z - w) ^ 2 - 1 / w ^ 2) := by
    intro w
    rw [← mul_sub, mul_pow, mul_pow, I_sq]
    simp only [neg_one_mul, one_div, inv_neg]
    ring
  simp only [hpt, tsum_neg] at h
  change ℘[L] (I * z) = -(∑' l : L.lattice, (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
  rw [h]
  rfl


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma weierstrassP_conj (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (z : ℂ) :
    ℘[L] ((starRingEnd ℂ) z) = (starRingEnd ℂ) (℘[L] z) := by
  have h := tsum_conj h₁ h₂ (fun w => 1 / ((starRingEnd ℂ) z - w) ^ 2 - 1 / w ^ 2)
  change _ = (starRingEnd ℂ) (∑' l : L.lattice, (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
  rw [Complex.conj_tsum]
  simp only [map_sub, map_div₀, map_one, map_pow] at h ⊢
  rw [h]
  rfl


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma derivWeierstrassP_conj (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (z : ℂ) :
    ℘'[L] ((starRingEnd ℂ) z) = (starRingEnd ℂ) (℘'[L] z) := by
  have h := tsum_conj h₁ h₂ (fun w => 2 / ((starRingEnd ℂ) z - w) ^ 3)
  change _ = (starRingEnd ℂ) (-∑' l : L.lattice, 2 / (z - l) ^ 3)
  rw [map_neg, Complex.conj_tsum]
  simp only [map_sub, map_div₀, map_ofNat, map_pow] at h ⊢
  rw [h]
  rfl


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma weierstrassP_ofReal (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (t : ℝ) :
    ℘[L] (t : ℂ) = ((℘[L] (t : ℂ)).re : ℂ) := by
  have h := weierstrassP_conj h₁ h₂ (t : ℂ)
  rw [conj_ofReal] at h
  exact (Complex.conj_eq_iff_re.1 h.symm).symm


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma derivWeierstrassP_ofReal (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (t : ℝ) :
    ℘'[L] (t : ℂ) = ((℘'[L] (t : ℂ)).re : ℂ) := by
  have h := derivWeierstrassP_conj h₁ h₂ (t : ℂ)
  rw [conj_ofReal] at h
  exact (Complex.conj_eq_iff_re.1 h.symm).symm


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ofReal_notMem (ha : 0 < a) (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) {t : ℝ} (ht0 : 0 < t)
    (hta : t < a) : (t : ℂ) ∉ L.lattice := by
  intro hm
  obtain ⟨m, n, h⟩ := (mem_lattice_sq h₁ h₂).1 hm
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [add_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero, sub_zero,
    I_re, zero_mul, I_im, sub_self, mul_im, one_mul, zero_add, add_zero, add_im, mul_eq_zero,
    Int.cast_eq_zero] at hre him
  rcases him with hn | hn
  · subst hn
    have h1 : (0 : ℝ) < m := by
      by_contra hc; rw [not_lt] at hc; nlinarith
    have h2 : (m : ℝ) < 1 := by
      by_contra hc; rw [not_lt] at hc; nlinarith
    have h1' : (0 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  · exact absurd hn ha.ne'

end LSG.LemniscateIndep

end
end
end

-- 来源单元：LSG.LemniscateIndep.RealLine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
noncomputable section

open Complex PeriodPair Filter Topology Set LSG.Weierstrass

namespace LSG.LemniscateIndep


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Sq (L : PeriodPair) (a : ℝ) : Prop where
  pos : 0 < a
  h₁ : L.ω₁ = a
  h₂ : L.ω₂ = I * a


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rP (L : PeriodPair) (t : ℝ) : ℝ := (℘[L] (t : ℂ)).re


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rQ (L : PeriodPair) (t : ℝ) : ℝ := (℘'[L] (t : ℂ)).re


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rPhi (L : PeriodPair) (t : ℝ) : ℝ := t ^ 2 * (L.weierstrassPExcept 0 (t : ℂ)).re + 1


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tau (L : PeriodPair) (a t : ℝ) : ℝ := Real.sqrt (rP L (a / 2)) * t / Real.sqrt (rPhi L t)

variable {L : PeriodPair} {a : ℝ}

namespace Sq

variable (S : Sq L a)
include S

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma notMem {t : ℝ} (ht0 : 0 < t) (hta : t < a) : (t : ℂ) ∉ L.lattice :=
  ofReal_notMem S.pos S.h₁ S.h₂ ht0 hta

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma P_ofReal (t : ℝ) : ℘[L] (t : ℂ) = (rP L t : ℂ) := weierstrassP_ofReal S.h₁ S.h₂ t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q_ofReal (t : ℝ) : ℘'[L] (t : ℂ) = (rQ L t : ℂ) := derivWeierstrassP_ofReal S.h₁ S.h₂ t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasDerivAt_rP {t : ℝ} (ht0 : 0 < t) (hta : t < a) : HasDerivAt (rP L) (rQ L t) t :=
  (hasDerivAt_weierstrassP L (S.notMem ht0 hta)).real_of_complex

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma half_eq : L.ω₁ / 2 = ((a / 2 : ℝ) : ℂ) := by rw [S.h₁]; push_cast; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rP_half_ne_zero : rP L (a / 2) ≠ 0 := by
  intro he
  have hP : ℘[L] (L.ω₁ / 2) = 0 := by rw [S.half_eq, S.P_ofReal, he, ofReal_zero]
  have hI : ℘[L] (L.ω₂ / 2) = 0 := by
    rw [show L.ω₂ / 2 = I * (L.ω₁ / 2) by rw [S.h₁, S.h₂]; ring, weierstrassP_I_mul S.h₁ S.h₂,
      hP, neg_zero]
  rcases (weierstrassP_eq_iff L L.ω₁_div_two_notMem_lattice L.ω₂_div_two_notMem_lattice).1
    (hI.trans hP.symm) with h | h
  · have := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := -1 / 2) (β := 1 / 2)).1
      (by convert h using 1; push_cast; ring)
    exact absurd this.1 (by norm_num)
  · have := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).1
      (by convert h using 1; push_cast; ring)
    exact absurd this.1 (by norm_num)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g₂_eq : L.g₂ = 4 * (rP L (a / 2) : ℂ) ^ 2 := by
  have hc := weierstrassP_half_cubic L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice
  rw [g₃_eq_zero_of_square S.h₁ S.h₂, S.half_eq, S.P_ofReal] at hc
  have h0 : (rP L (a / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 S.rP_half_ne_zero
  have : (rP L (a / 2) : ℂ) * (4 * (rP L (a / 2) : ℂ) ^ 2 - L.g₂) = 0 := by
    linear_combination hc
  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h0)).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma relation {t : ℝ} (ht0 : 0 < t) (hta : t < a) :
    rQ L t ^ 2 = 4 * rP L t ^ 3 - 4 * rP L (a / 2) ^ 2 * rP L t := by
  have h := L.derivWeierstrassP_sq (t : ℂ) (S.notMem ht0 hta)
  rw [S.P_ofReal, S.Q_ofReal, S.g₂_eq, g₃_eq_zero_of_square S.h₁ S.h₂, sub_zero] at h
  exact_mod_cast h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rQ_ne_zero {t : ℝ} (ht0 : 0 < t) (hta : t < a / 2) : rQ L t ≠ 0 := by
  have h := derivWeierstrassP_ne_zero L (z := (t : ℂ)) (by
    rw [show (2 : ℂ) * t = ((2 * t : ℝ) : ℂ) by push_cast; ring]
    exact S.notMem (by linarith) (by linarith))
  rw [S.Q_ofReal] at h
  exact_mod_cast h

end Sq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rPhi_eq {t : ℝ} (ht : t ≠ 0) : rPhi L t = t ^ 2 * rP L t := by
  have h := congrArg Complex.re (weierstrassP_eq_except_zero L (t : ℂ))
  rw [show (1 : ℂ) / (t : ℂ) ^ 2 = ((1 / t ^ 2 : ℝ) : ℂ) by push_cast; ring, add_re,
    ofReal_re] at h
  rw [rPhi, rP, h]
  field_simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma continuousAt_rPhi {t : ℝ} (h : (t : ℂ) ∉ (L.lattice : Set ℂ) \ {0}) :
    ContinuousAt (rPhi L) t := by
  have hw : ContinuousAt (fun s : ℝ => L.weierstrassPExcept 0 (s : ℂ)) t :=
    (L.analyticOnNhd_weierstrassPExcept 0 _ h).continuousAt.comp continuous_ofReal.continuousAt
  exact ((continuousAt_id.pow 2).mul (continuous_re.continuousAt.comp hw)).add continuousAt_const

namespace Sq

variable (S : Sq L a)
include S

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exists_large : ∃ t₀ ∈ Ioo 0 (a / 2), |rP L (a / 2)| < rP L t₀ := by
  have h0 : rPhi L 0 = 1 := by simp [rPhi]
  have hφ : Tendsto (rPhi L) (𝓝[>] 0) (𝓝 1) := by
    have := (continuousAt_rPhi (L := L) (t := 0) (by simp)).tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun t : ℝ => (t⁻¹) ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero
  have hprod := hφ.pos_mul_atTop one_pos hinv
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (a / 2) := Ioo_mem_nhdsGT (half_pos S.pos)
  obtain ⟨t, ht, hgt⟩ := (hev1.and (hprod.eventually_gt_atTop |rP L (a / 2)|)).exists
  refine ⟨t, ht, ?_⟩
  rw [rPhi_eq ht.1.ne'] at hgt
  have : t ^ 2 * rP L t * (t⁻¹) ^ 2 = rP L t := by
    have := ht.1.ne'; field_simp
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma abs_lt_rP {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) : |rP L (a / 2)| < rP L t := by
  obtain ⟨t₀, ht₀, hgt⟩ := S.exists_large
  by_contra hle
  rw [not_lt] at hle
  have hsub : uIcc t t₀ ⊆ Ioo 0 (a / 2) := ordConnected_Ioo.uIcc_subset ht ht₀
  have hcont : ContinuousOn (rP L) (uIcc t t₀) := fun x hx =>
    (S.hasDerivAt_rP (hsub hx).1 (by linarith [(hsub hx).2, S.pos])).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hPc⟩ := intermediate_value_uIcc hcont (mem_uIcc.2 (Or.inl ⟨hle, hgt.le⟩))
  have hrel := S.relation (hsub hc).1 (by linarith [(hsub hc).2, S.pos])
  rw [hPc] at hrel
  have h3 : |rP L (a / 2)| ^ 3 = |rP L (a / 2)| ^ 2 * |rP L (a / 2)| := pow_succ _ 2
  have : rQ L c ^ 2 = 0 := by rw [hrel, h3, sq_abs]; ring
  exact S.rQ_ne_zero (hsub hc).1 (hsub hc).2 (pow_eq_zero_iff two_ne_zero |>.1 this)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rP_half_pos : 0 < rP L (a / 2) := by
  have hcont : ContinuousAt (rP L) (a / 2) :=
    (S.hasDerivAt_rP (half_pos S.pos) (half_lt_self S.pos)).continuousAt
  have hle : |rP L (a / 2)| ≤ rP L (a / 2) := by
    refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (a / 2)))) ?_
    filter_upwards [Ioo_mem_nhdsLT (half_pos S.pos)] with t ht using (S.abs_lt_rP ht).le
  exact lt_of_le_of_ne ((abs_nonneg _).trans hle) (Ne.symm S.rP_half_ne_zero)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lt_rP {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) : rP L (a / 2) < rP L t :=
  (le_abs_self _).trans_lt (S.abs_lt_rP ht)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma le_rP {t : ℝ} (ht : t ∈ Ioc 0 (a / 2)) : rP L (a / 2) ≤ rP L t := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h]
  · exact (S.lt_rP ⟨ht.1, h⟩).le

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rPhi_pos {t : ℝ} (ht : t ∈ Icc 0 (a / 2)) : 0 < rPhi L t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; simp [rPhi]
  · rw [rPhi_eq h.ne']
    exact mul_pos (pow_pos h 2) (S.rP_half_pos.trans_le (S.le_rP ⟨h, ht.2⟩))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tau_eq {t : ℝ} (ht : t ∈ Ioc 0 (a / 2)) :
    tau L a t = Real.sqrt (rP L (a / 2)) / Real.sqrt (rP L t) := by
  have hP : 0 < rP L t := S.rP_half_pos.trans_le (S.le_rP ht)
  rw [tau, rPhi_eq ht.1.ne', Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1.le]
  have := Real.sqrt_pos.2 hP
  have := ht.1.ne'
  field_simp

omit S in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tau_zero : tau L a 0 = 0 := by simp [tau]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tau_half : tau L a (a / 2) = 1 := by
  rw [S.tau_eq ⟨half_pos S.pos, le_rfl⟩]
  exact div_self (Real.sqrt_pos.2 S.rP_half_pos).ne'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tau_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 (a / 2)) : tau L a t ∈ Icc 0 1 := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; rw [tau_zero]; exact ⟨le_rfl, zero_le_one⟩
  · rw [S.tau_eq ⟨h, ht.2⟩]
    have hP : 0 < rP L t := S.rP_half_pos.trans_le (S.le_rP ⟨h, ht.2⟩)
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (Real.sqrt_pos.2 hP)]
    exact Real.sqrt_le_sqrt (S.le_rP ⟨h, ht.2⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tau_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) : tau L a t ∈ Ioo 0 1 := by
  rw [S.tau_eq ⟨ht.1, ht.2.le⟩]
  have hP : 0 < rP L t := S.rP_half_pos.trans (S.lt_rP ht)
  refine ⟨div_pos (Real.sqrt_pos.2 S.rP_half_pos) (Real.sqrt_pos.2 hP), ?_⟩
  rw [div_lt_one (Real.sqrt_pos.2 hP)]
  exact Real.sqrt_lt_sqrt S.rP_half_pos.le (S.lt_rP ht)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma continuousOn_tau : ContinuousOn (tau L a) (Icc 0 (a / 2)) := by
  have hφ : ContinuousOn (rPhi L) (Icc 0 (a / 2)) := by
    intro t ht
    refine (continuousAt_rPhi ?_).continuousWithinAt
    rintro ⟨hm, hne⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; exact hne (by simp)
    · exact S.notMem h (by linarith [ht.2, S.pos]) hm
  exact (continuousOn_const.mul continuousOn_id).div hφ.sqrt
    (fun t ht => (Real.sqrt_pos.2 (S.rPhi_pos ht)).ne')


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dtau (L : PeriodPair) (a t : ℝ) : ℝ :=
  (0 * Real.sqrt (rP L t) - Real.sqrt (rP L (a / 2)) * (rQ L t / (2 * Real.sqrt (rP L t)))) /
    Real.sqrt (rP L t) ^ 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasDerivAt_tau {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) : HasDerivAt (tau L a) (dtau L a t) t := by
  have hP : 0 < rP L t := S.rP_half_pos.trans (S.lt_rP ht)
  have hs := (S.hasDerivAt_rP ht.1 (by linarith [ht.2, S.pos])).sqrt hP.ne'
  have hd := (hasDerivAt_const t (Real.sqrt (rP L (a / 2)))).div hs (Real.sqrt_pos.2 hP).ne'
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using S.tau_eq ⟨hs.1, hs.2.le⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deriv_sq {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) :
    (lemInt (tau L a t) * dtau L a t) ^ 2 = rP L (a / 2) := by
  have hP : 0 < rP L t := S.rP_half_pos.trans (S.lt_rP ht)
  have hτ := S.tau_mem_Ioo ht
  have hrel := S.relation ht.1 (by linarith [ht.2, S.pos])
  rw [S.tau_eq ⟨ht.1, ht.2.le⟩] at hτ ⊢
  set r := Real.sqrt (rP L (a / 2)) with hr
  set s := Real.sqrt (rP L t) with hs
  have hr0 : 0 < r := Real.sqrt_pos.2 S.rP_half_pos
  have hs0 : 0 < s := Real.sqrt_pos.2 hP
  have hr2 : r ^ 2 = rP L (a / 2) := Real.sq_sqrt S.rP_half_pos.le
  have hs2 : s ^ 2 = rP L t := Real.sq_sqrt hP.le
  have h4 : (r / s) ^ 4 < 1 := pow_lt_one₀ hτ.1.le hτ.2 (by norm_num)
  set u := Real.sqrt (1 - (r / s) ^ 4) with hu
  have hu0 : 0 < u := Real.sqrt_pos.2 (by linarith)
  have hu2 : u ^ 2 = 1 - (r / s) ^ 4 := Real.sq_sqrt (by linarith)
  have hQ : rQ L t ^ 2 = 4 * s ^ 6 - 4 * r ^ 4 * s ^ 2 := by
    rw [hrel, ← hs2, ← hr2]; ring
  have hX : (dtau L a t) ^ 2 = r ^ 2 * u ^ 2 := by
    rw [dtau, ← hr, ← hs, hu2, div_pow]
    field_simp
    linear_combination r ^ 2 * hQ
  rw [lemInt, ← hu, mul_pow, hX, ← hr2]
  field_simp


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rP_half_eq : rP L (a / 2) = (varpi / a) ^ 2 := by
  have ha := S.pos
  have hGc : ContinuousOn (fun t => lemF (tau L a t)) (Icc 0 (a / 2)) :=
    continuousOn_lemF.comp S.continuousOn_tau (fun t ht => S.tau_mem_Icc ht)
  have hGd : ∀ x ∈ Ioo 0 (a / 2),
      HasDerivAt (fun t => lemF (tau L a t)) (lemInt (tau L a x) * dtau L a x) x :=
    fun x hx => (hasDerivAt_lemF (S.tau_mem_Ioo hx)).comp x (S.hasDerivAt_tau hx)
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope _ _ (half_pos ha) hGc hGd
  rw [S.tau_half, tau_zero, lemF_one, lemF_zero] at hcd
  have hsl : (varpi / 2 - 0) / (a / 2 - 0) = varpi / a := by
    rw [sub_zero, sub_zero]; field_simp
  rw [← S.deriv_sq hc, hcd, hsl]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g₂_eq_of_square : L.g₂ = 4 * ((varpi / a : ℝ) : ℂ) ^ 4 := by
  rw [S.g₂_eq, S.rP_half_eq]; push_cast; ring

end Sq

end LSG.LemniscateIndep

end
end
end

-- 来源单元：LSG.LemniscateIndep.Main
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
noncomputable section

open Complex

namespace LSG.LemniscateIndep

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g₂_eq_four_of (L : PeriodPair) (h₁ : L.ω₁ = (varpi : ℂ))
    (h₂ : L.ω₂ = Complex.I * varpi) : L.g₂ = 4 := by
  rw [Sq.g₂_eq_of_square ⟨varpi_pos, h₁, h₂⟩, div_self varpi_pos.ne']
  norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g₃_eq_zero_of (L : PeriodPair) (h₁ : L.ω₁ = (varpi : ℂ))
    (h₂ : L.ω₂ = Complex.I * varpi) : L.g₃ = 0 :=
  g₃_eq_zero_of_square h₁ h₂

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g₂_isAlgebraic_of (L : PeriodPair) (h₁ : L.ω₁ = (varpi : ℂ))
    (h₂ : L.ω₂ = Complex.I * varpi) : IsAlgebraic ℚ L.g₂ := by
  rw [g₂_eq_four_of L h₁ h₂]
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (4 : ℚ)

end LSG.LemniscateIndep

end
end
end

-- 来源单元：GammaCMPeriods
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section

open Complex PeriodPair LSG.Weierstrass
namespace LSG.CM

variable (L : PeriodPair) {α : ℂ}


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure IsLatUnit (L : PeriodPair) (α : ℂ) : Prop where
  ne : α ≠ 0
  mul_mem : ∀ x ∈ L.lattice, α * x ∈ L.lattice
  inv_mul_mem : ∀ x ∈ L.lattice, α⁻¹ * x ∈ L.lattice


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def latEquiv (h : IsLatUnit L α) : L.lattice ≃ L.lattice where
  toFun l := ⟨α * l, h.mul_mem _ l.property⟩
  invFun l := ⟨α⁻¹ * l, h.inv_mul_mem _ l.property⟩
  left_inv l := by ext; simp [← mul_assoc, inv_mul_cancel₀ h.ne]
  right_inv l := by ext; simp [← mul_assoc, mul_inv_cancel₀ h.ne]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zetaSummand_mul (hα : α ≠ 0) (l z : ℂ) :
    zetaSummand (α * l) (α * z) = α⁻¹ * zetaSummand l z := by
  unfold zetaSummand
  rw [← mul_sub, mul_pow]
  simp only [mul_inv, div_eq_mul_inv]
  have : (α ^ 2)⁻¹ = α⁻¹ * α⁻¹ := by rw [sq, mul_inv]
  rw [this]
  field_simp


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zeta_mul (h : IsLatUnit L α) (z : ℂ) : zeta L (α * z) = α⁻¹ * zeta L z := by
  calc zeta L (α * z) = ∑' l : L.lattice, zetaSummand ((latEquiv L h l : L.lattice) : ℂ) (α * z) :=
        ((latEquiv L h).tsum_eq (fun l : L.lattice => zetaSummand (l : ℂ) (α * z))).symm
    _ = ∑' l : L.lattice, α⁻¹ * zetaSummand (l : ℂ) z := by
        congr 1 with l
        exact zetaSummand_mul h.ne _ _
    _ = α⁻¹ * zeta L z := tsum_mul_left


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weierstrassP_mul (h : IsLatUnit L α) (z : ℂ) :
    L.weierstrassP (α * z) = (α ^ 2)⁻¹ * L.weierstrassP z := by
  unfold PeriodPair.weierstrassP
  calc ∑' l : L.lattice, (1 / (α * z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
      = ∑' l : L.lattice, (1 / (α * z - ((latEquiv L h l : L.lattice) : ℂ)) ^ 2 -
          1 / ((latEquiv L h l : L.lattice) : ℂ) ^ 2) :=
        ((latEquiv L h).tsum_eq (fun l : L.lattice => 1 / (α * z - l) ^ 2 - 1 / (l : ℂ) ^ 2)).symm
    _ = ∑' l : L.lattice, (α ^ 2)⁻¹ * (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2) := by
        congr 1 with l
        change 1 / (α * z - α * l) ^ 2 - 1 / (α * l) ^ 2 = _
        rw [← mul_sub, mul_pow, mul_pow]
        simp only [one_div, mul_inv]
        ring
    _ = _ := tsum_mul_left


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eta_mul (h : IsLatUnit L α) {ω : ℂ} (hω : ω ∈ L.lattice) :
    eta L (α * ω) = α⁻¹ * eta L ω := by
  have ht (u : ℂ) (hu : u ∈ L.lattice) : zeta L u = eta L u := by
    have hz := zeta_add L hu 0
    have h0 := zeta_neg L 0
    rw [neg_zero] at h0
    rw [zero_add] at hz
    linear_combination hz + h0 / 2
  rw [← ht _ (h.mul_mem _ hω), ← ht ω hω, zeta_mul L h]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure CMData (L : PeriodPair) (α : ℂ) : Prop where
  unit : IsLatUnit L α
  hω : L.ω₂ = α * L.ω₁
  conj_eq : starRingEnd ℂ α = α⁻¹
  im_pos : 0 < α.im
  alg : IsAlgebraic ℚ α

namespace CMData

variable {L} (hd : CMData L α)
include hd

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ω₁_ne : L.ω₁ ≠ 0 := by
  intro h
  exact ω₂_ne_zero L (by rw [hd.hω, h, mul_zero])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ne_inv : α - α⁻¹ ≠ 0 := by
  rw [← hd.conj_eq, sub_ne_zero]
  intro h
  have := congrArg Complex.im h
  rw [Complex.conj_im] at this
  linarith [hd.im_pos]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mem_lattice_iff {x : ℂ} : x ∈ L.lattice ↔ ∃ m n : ℤ, x = (m + n * α) * L.ω₁ := by
  rw [PeriodPair.mem_lattice, hd.hω]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by ring⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by ring⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma div_eq {x : ℂ} (hx : x ∈ L.lattice) : ∃ m n : ℤ, x / L.ω₁ = m + n * α := by
  obtain ⟨m, n, rfl⟩ := hd.mem_lattice_iff.mp hx
  exact ⟨m, n, by field_simp [hd.ω₁_ne]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma isAlgebraic_div {x : ℂ} (hx : x ∈ L.lattice) : IsAlgebraic ℚ (x / L.ω₁) := by
  obtain ⟨m, n, h⟩ := hd.div_eq hx
  rw [h]
  exact (isAlgebraic_intCast m).add ((isAlgebraic_intCast n).mul hd.alg)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eta_eq_conj {x : ℂ} (hx : x ∈ L.lattice) :
    eta L x = starRingEnd ℂ (x / L.ω₁) * eta L L.ω₁ := by
  obtain ⟨m, n, hmn⟩ := hd.mem_lattice_iff.mp hx
  have h1 : x / L.ω₁ = m + n * α := by rw [hmn]; field_simp [hd.ω₁_ne]
  have hx' : x = (m : ℂ) * L.ω₁ + (n : ℂ) * (α * L.ω₁) := by rw [hmn]; ring
  have hm : (m : ℂ) * L.ω₁ ∈ L.lattice := intCast_mul_mem L L.ω₁_mem_lattice m
  have hαω : α * L.ω₁ ∈ L.lattice := hd.unit.mul_mem _ L.ω₁_mem_lattice
  have hn : (n : ℂ) * (α * L.ω₁) ∈ L.lattice := intCast_mul_mem L hαω n
  rw [h1, hx', eta_add L hm hn, eta_zsmul L L.ω₁_mem_lattice, eta_zsmul L hαω,
    eta_mul L hd.unit L.ω₁_mem_lattice, map_add, map_mul, map_intCast, map_intCast,
    hd.conj_eq]
  ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eta_one_mul : eta L L.ω₁ * L.ω₁ * (α - α⁻¹) = 2 * Real.pi * I := by
  have hpos : 0 < (L.ω₂ / L.ω₁).im := by
    rw [hd.hω, mul_div_cancel_right₀ _ hd.ω₁_ne]; exact hd.im_pos
  have h := legendre_of_im_pos L hpos
  rw [hd.hω, eta_mul L hd.unit L.ω₁_mem_lattice] at h
  linear_combination h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eta_one_ne : eta L L.ω₁ ≠ 0 := by
  intro h0
  have := hd.eta_one_mul
  rw [h0, zero_mul, zero_mul] at this
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  exact (mul_ne_zero (mul_ne_zero two_ne_zero hπ) I_ne_zero) this.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lattice_smul_mem {x : ℂ} (hx : x ∈ L.lattice) : α * x ∈ L.lattice := hd.unit.mul_mem x hx

end CMData

end LSG.CM
open Complex Module Real PeriodPair LSG.Weierstrass LSG.CM
namespace GammaMeasure.CM
abbrev varpi := LSG.LemniscateIndep.varpi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem varpi_pos : 0 < varpi := LSG.LemniscateIndep.varpi_pos
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def omegaRho : ℝ := Real.Gamma (1 / 3) ^ 3 / (2 * π)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma varpi_ne_zero : varpi ≠ 0 := varpi_pos.ne'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def etaLem (m n : ℤ) : ℂ := ((m : ℂ) - n * I) * (Real.pi / varpi)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma linearIndependent_varpi : LinearIndependent ℝ ![(varpi : ℂ), I * varpi] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [real_smul, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re,
        zero_mul, I_im, sub_self, mul_im, one_mul, zero_add, add_zero, zero_re,
        mul_eq_zero] at hre
  simp only [real_smul, add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_mul,
        /- 字段或引理 -/ add_zero, I_re, I_im, one_mul, zero_add, mul_re, sub_self, zero_im, mul_eq_zero]
        at him
  exact ⟨by simpa [varpi_ne_zero] using hre, by simpa [varpi_ne_zero] using him⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def lemniscatic : PeriodPair where
  ω₁ := varpi
  ω₂ := I * varpi
  indep := linearIndependent_varpi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma omegaRho_pos : 0 < omegaRho := by
  unfold omegaRho
  have h1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h2 : (0 : ℝ) < 2 ^ ((4 : ℝ) / 3) := by positivity
  have h3 := Real.pi_pos
  positivity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def r3 : ℂ := (Real.sqrt 3 : ℂ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rho : ℂ := (-1 + I * r3) / 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rhoBar : ℂ := (-1 - I * r3) / 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma linearIndependent_rho : LinearIndependent ℝ ![(omegaRho : ℂ), rho * omegaRho] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hO := omegaRho_pos
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  have e1 : (s • (omegaRho : ℂ) + t • (rho * omegaRho)).im = t * (Real.sqrt 3 / 2 * omegaRho) := by
    simp [rho, r3]
  have e2 : (s • (omegaRho : ℂ) + t • (rho * omegaRho)).re = s * omegaRho - t * (omegaRho / 2) := by
    simp [rho, r3]; ring
  rw [e1] at him; rw [e2] at hre
  simp only [Complex.zero_im, Complex.zero_re] at him hre
  have ht : t = 0 := by
    rcases mul_eq_zero.mp him with h1 | h1
    · exact h1
    · exfalso; have : 0 < Real.sqrt 3 / 2 * omegaRho := by positivity
      linarith
  subst ht
  refine ⟨?_, rfl⟩
  rcases mul_eq_zero.mp (by linarith : s * omegaRho = 0) with h1 | h1
  · exact h1
  · linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def equianharmonic : PeriodPair where
  ω₁ := omegaRho
  ω₂ := rho * omegaRho
  indep := linearIndependent_rho

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def etaRho : ℂ := 2 * Real.pi / (r3 * omegaRho)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def etaR (m n : ℤ) : ℂ := ((m : ℂ) + n * rhoBar) * etaRho

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma varpi_ne_zero' : (varpi : ℂ) ≠ 0 := by exact_mod_cast varpi_ne_zero

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma I_mul_mem_lem {x : ℂ} (hx : x ∈ lemniscatic.lattice) : I * x ∈ lemniscatic.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx
  refine PeriodPair.mem_lattice.mpr ⟨-n, m, ?_⟩
  simp only [lemniscatic]; push_cast; ring_nf; rw [Complex.I_sq]; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma isAlgebraic_I : IsAlgebraic ℚ I :=
  ⟨Polynomial.X ^ 2 + Polynomial.C 1, (Polynomial.monic_X_pow_add_C 1 two_ne_zero).ne_zero,
    by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cmLem : CMData lemniscatic I where
  unit := ⟨I_ne_zero, fun x hx => I_mul_mem_lem hx, fun x hx => by
    rw [Complex.inv_I, neg_mul]; exact neg_mem (I_mul_mem_lem hx)⟩
  hω := rfl
  conj_eq := by rw [Complex.conj_I, Complex.inv_I]
  im_pos := by simp
  alg := isAlgebraic_I


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eta_varpi : eta lemniscatic lemniscatic.ω₁ = (Real.pi / varpi : ℝ) := by
  have h := cmLem.eta_one_mul
  rw [Complex.inv_I] at h
  have hv := varpi_ne_zero'
  change eta lemniscatic (varpi : ℂ) * (varpi : ℂ) * (I - -I) = _ at h
  change eta lemniscatic (varpi : ℂ) = _
  push_cast
  rw [eq_div_iff hv]
  linear_combination (-I / 2) * h + (eta lemniscatic (varpi : ℂ) * varpi - Real.pi) * I_sq


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eta_lem (m n : ℤ) :
    eta lemniscatic (m * lemniscatic.ω₁ + n * lemniscatic.ω₂) = etaLem m n := by
  have hx : (m : ℂ) * lemniscatic.ω₁ + n * lemniscatic.ω₂ ∈ lemniscatic.lattice :=
    PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩
  rw [cmLem.eta_eq_conj hx, eta_varpi]
  have hv := varpi_ne_zero'
  have : ((m : ℂ) * lemniscatic.ω₁ + n * lemniscatic.ω₂) / lemniscatic.ω₁ = m + n * I := by
    change ((m : ℂ) * varpi + n * (I * varpi)) / varpi = _
    field_simp
  rw [this, etaLem, map_add, map_mul, map_intCast, map_intCast, Complex.conj_I]
  push_cast
  ring



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma omegaRho_ne_zero' : (omegaRho : ℂ) ≠ 0 := by exact_mod_cast omegaRho_pos.ne'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r3_sq : r3 ^ 2 = 3 := by
  simp [r3, ← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r3_ne_zero : r3 ≠ 0 := by
  intro h; have := r3_sq; rw [h] at this; norm_num at this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rho_sq : rho ^ 2 = -1 - rho := by simp only [rho]; ring_nf; rw [Complex.I_sq, r3_sq]; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rho_mul_mem {x : ℂ} (hx : x ∈ equianharmonic.lattice) : rho * x ∈ equianharmonic.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx
  refine PeriodPair.mem_lattice.mpr ⟨-n, m - n, ?_⟩
  simp only [equianharmonic]; push_cast
  linear_combination (-(n : ℂ) * omegaRho) * rho_sq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rho_ne_zero : rho ≠ 0 := by
  intro h; have := rho_sq; rw [h] at this; norm_num at this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma conj_r3 : starRingEnd ℂ r3 = r3 := by simp [r3, Complex.conj_ofReal]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma conj_rho : starRingEnd ℂ rho = rhoBar := by
  simp only [rho, rhoBar, map_div₀, map_add, map_neg, map_one, map_mul, Complex.conj_I,
    Complex.conj_ofNat, conj_r3]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rho_inv : rho⁻¹ = rhoBar := by
  apply inv_eq_of_mul_eq_one_right
  simp only [rho, rhoBar]
  linear_combination (-(r3 ^ 2) / 4) * Complex.I_sq + (1 / 4 : ℂ) * r3_sq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rhoBar_eq : rhoBar = -1 - rho := by simp only [rho, rhoBar]; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cmRho : CMData equianharmonic rho where
  unit := ⟨rho_ne_zero, fun x hx => rho_mul_mem hx, fun x hx => by
    rw [rho_inv, rhoBar_eq, sub_mul, neg_mul, one_mul]
    exact sub_mem (neg_mem hx) (rho_mul_mem hx)⟩
  hω := rfl
  conj_eq := by rw [conj_rho, rho_inv]
  im_pos := by
    simp [rho, r3]
  alg := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.X + Polynomial.C 1, ?_, ?_⟩
    · intro h
      have := congrArg (Polynomial.eval 0) h
      simp at this
    · simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
      linear_combination rho_sq


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eta_omegaRho : eta equianharmonic equianharmonic.ω₁ = etaRho := by
  have h := cmRho.eta_one_mul
  rw [rho_inv] at h
  have hO := omegaRho_ne_zero'
  have hr := r3_ne_zero
  change eta equianharmonic (omegaRho : ℂ) * (omegaRho : ℂ) * (rho - rhoBar) = _ at h
  change eta equianharmonic (omegaRho : ℂ) = _
  have hd : rho - rhoBar = I * r3 := by simp only [rho, rhoBar]; ring
  rw [hd] at h
  rw [etaRho, eq_div_iff (mul_ne_zero hr hO)]
  linear_combination (-I) * h +
    (eta equianharmonic (omegaRho : ℂ) * (r3 * omegaRho) - 2 * Real.pi) * I_sq


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eta_rho (m n : ℤ) :
    eta equianharmonic (m * equianharmonic.ω₁ + n * equianharmonic.ω₂) = etaR m n := by
  have hx : (m : ℂ) * equianharmonic.ω₁ + n * equianharmonic.ω₂ ∈ equianharmonic.lattice :=
    PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩
  rw [cmRho.eta_eq_conj hx, eta_omegaRho]
  have hO := omegaRho_ne_zero'
  have : ((m : ℂ) * equianharmonic.ω₁ + n * equianharmonic.ω₂) / equianharmonic.ω₁ =
      m + n * rho := by
    change ((m : ℂ) * omegaRho + n * (rho * omegaRho)) / omegaRho = _
    field_simp
  rw [this, etaR, map_add, map_mul, map_intCast, map_intCast, conj_rho]

end GammaMeasure.CM

end
end

