import Conjectures.Tfc.Tf077.Coord
import Conjectures.Tfc.Tf077.Moment
import Conjectures.Tfc.Tf077.Power
import Conjectures.Tfc.Tf077.Entropy

namespace Tf77

open TfcRoute251 TfcTf000 Filter MeasureTheory
open scoped Topology

noncomputable section

def density (u : X3 → ℝ) (x : X3) := |u x| ^ (3/2 : ℝ)

def integralP (u : X3 → ℝ) (x : X3) :=
  ∫ y : X3, (if x - y = 0 then 0 else (2 * Real.pi^2 * ‖x-y‖^2)⁻¹) * density u y

def originalD (u : X3 → ℝ) := ∫ x, integralP u x * density u x

def originalE (q : ℝ) (u : X3 → ℝ) := localEnergy (Nearby.par q) u - originalD u / 3

def admissible (q : ℝ) (u : X3 → ℝ) :=
  MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
    ¬ (u =ᵐ[volume] fun _ => 0) ∧
    3 * localEnergy (Nearby.par q) u - 4 * originalD u / 3 = 0

def stationary (q : ℝ) (u : X3 → ℝ) :=
  admissible q u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
    ∀ᵐ x ∂volume, u x + (u x)^(q-1) = integralP u x * (u x)^((1:ℝ)/2)

def originalGround (q : ℝ) (u : X3 → ℝ) :=
  stationary q u ∧ Q4C.Center u ∧ ∀ w, admissible q w → originalE q u ≤ originalE q w

def slope (u : X3 → ℝ) :=
  (∫ x : X3, (u x)^4 * Real.log (u x))/4 - (∫ x : X3, (u x)^4)/16

lemma integralP_eq (u : X3 → ℝ) : integralP u = potentialFun u := by
  have hk (z : X3) : (if z = 0 then 0 else (2 * Real.pi^2 * ‖z‖^2)⁻¹) = KFun z := by
    rw [KFun_eq]
    by_cases h : z = 0
    · simp [h]
    · rw [ite_eq_right h, one_div]
  funext x
  simp only [integralP, hk, potentialFun, density]

lemma originalD_eq (q : ℝ) (u : X3 → ℝ) :
    originalD u = interaction (Nearby.par q) u := by
  unfold originalD
  rw [integralP_eq]
  rfl

lemma originalE_eq (q : ℝ) (u : X3 → ℝ) :
    originalE q u = energy (Nearby.par q) u := by
  rw [originalE, originalD_eq q, energy, show 2 * (Nearby.par q).p = 3 by norm_num [Nearby.par]]

lemma eligible (q : ℝ) (u : X3 → ℝ) : admissible q u ↔ Nearby.Legal q u := by
  unfold admissible Nearby.Legal
  rw [originalD_eq q]
  norm_num

lemma ground_iff {q : ℝ} (hq : 3 ≤ q) (u : X3 → ℝ) :
    originalGround q u ↔ Centered q u := by
  have heq : (∀ᵐ x ∂volume, u x + (u x)^(q-1) = integralP u x * (u x)^((1:ℝ)/2)) ↔
      SatisfiesEquation (Nearby.par q) u := by
    rw [integralP_eq, show (1:ℝ)/2 = (3:ℝ)/2-1 by norm_num]
    rfl
  simp only [originalGround, stationary, eligible, heq, originalE_eq, Centered,
    ← Nearby.raw_eq hq, Nearby.Raw]
  exact ⟨fun h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2, h.2.2⟩, h.2.1⟩,
    fun h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1⟩, h.2, h.1.2.2.2⟩⟩

theorem single_branch :
    ∃ U : ℝ → X3 → ℝ, ∃ g : ℝ → ℝ,
      (∀ q, g q = originalE q (U q)) ∧
      AnalyticAt ℝ g 4 ∧ HasDerivAt g (slope (U 4)) 4 ∧
      ∀ᶠ q : ℝ in 𝓝 4, originalGround q (U q) ∧
        (∀ᵐ x ∂volume, 0 < U q x) ∧
        (∀ u, originalGround q u ↔ u =ᵐ[volume] U q) := by
  classical
  obtain ⟨f, hf, he⟩ := coordinates analyticAt_pfield
  let U (q : ℝ) := Classical.epsilon (Centered q)
  let g (q : ℝ) := originalE q (U q)
  have hc : ∀ᶠ q : ℝ in 𝓝 4, Centered q (U q) :=
    he.mono fun _ h => Classical.epsilon_spec h.1
  have hE (q : ℝ) : g q = energy (Nearby.par q) (U q) := originalE_eq q _
  have ha : AnalyticAt ℝ g 4 := by
    apply analytic_energy hf
    filter_upwards [hc, he] with q hu h
    exact ⟨U q, hu.1, h.2 _ hu, hE q⟩
  have h₄ := hc.self_of_nhds
  refine ⟨U, g, fun _ => rfl, ha, energy_slope h₄.1 h₄.2 ha (hE 4) ?_, ?_⟩
  · filter_upwards [hc] with q hu
    intro w hw
    rw [hE]
    exact hu.1.minimizes w ((Nearby.leg q _).mp hw)
  filter_upwards [he, hc, lt_mem_nhds (show (3:ℝ) < 4 by norm_num)] with q h hu hq
  have hrep := h.2 _ hu
  refine ⟨(ground_iff hq.le _).mpr hu, ?_, ?_⟩
  · filter_upwards [hrep] with x hx
    rw [hx]
    have hv := Nearby.vf_pos x
    positivity
  intro u
  rw [ground_iff hq.le]
  constructor
  · intro hh
    exact Filter.EventuallyEq.trans (h.2 _ hh) (Filter.EventuallyEq.symm hrep)
  · intro hu'
    refine ⟨(isGroundState_congr_ae (params := Nearby.par q) hu').mpr hu.1, ?_⟩
    obtain ⟨w, hw, h₁⟩ := hu.2
    exact ⟨w, hw, hu'.trans h₁⟩

end

end Tf77
