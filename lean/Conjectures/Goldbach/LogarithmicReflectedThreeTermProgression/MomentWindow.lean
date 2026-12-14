import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.MomentCenter
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTWindow
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LossBudget
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LossLocal
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.MomentLocal
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.MomentSix
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.MomentSigned
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.ShortScales

/-! Combining the distinct-coordinate moment with the finite collision estimates. -/

noncomputable section
namespace ShortAP
open Filter Finset
open scoped BigOperators Topology Asymptotics ComplexConjugate


namespace Patterns

theorem stable (A : ℕ) {C δ : ℝ} (hC : 0 ≤ C) (hd : 0 < δ) (h1 : δ ≤ 1) :
    ∀ᶠ X in atTop, ∀ {q a b N₀ : ℕ} [NeZero q] {E : Finset ℕ} {ν : ℤ → ℝ},
      Sample X A q a b N₀ E → Sieve X ν →
      ∀ {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [Nonempty γ],
      Fintype.card β ≤ 12 → ∀ (g : γ → β → ZMod q), Sparse g C →
        Flat (windows X b E) (wt X ν) g (8192 * δ) ∧
        ∀ s, collisionCost (windows X b E) (wt X ν) g s ≤ δ := by
  filter_upwards [wt_moment A hd, eventually_H_le, L_tendsto.eventually (loss_budget C hC hd),
    L_tendsto.eventually (eventually_ge_atTop 1)] with X hm hH hu hl
  intro q a b N₀ _ E ν s hν β γ _ _ _ _ hb g hc
  have hl' : (1:ℝ) ≤ L X := by exact_mod_cast hl
  have hM : 1 ≤ (40*(L X : ℝ))^2 := one_le_pow₀ (by linarith)
  refine assemble hM ?_ (hm s hν) hd.le h1 hb hc (hu q s.prime.pos s.lower)
  intro i hi z
  obtain ⟨ht,ht',ha⟩ := s.f_le hH hν hi z
  exact ⟨ht.trans ht',ha⟩

theorem on_samples {p : (q : ℕ) → [NeZero q] → Prop}
    (hp : ∀ᶠ q in atTop, ∀ [NeZero q], q.Prime → p q) :
    ∀ᶠ X in atTop, ∀ q : ℕ, ∀ [NeZero q], q.Prime → L X ^ 59 ≤ q ^ 10 → p q := by
  obtain ⟨q₀,hq₀⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_q_ge q₀] with X hX q _ hq h
  exact hq₀ q (hX q h) hq

structure Control {ι : Type} {q : ℕ} [NeZero q] (Ω : Finset ι) (w : ι → ZMod q → ℝ) (δ : ℝ) : Prop where
  energy_le : (𝔼 i ∈ Ω, energy (Δ (w i))) ≤ 8192 * δ
  P_le : (𝔼 i ∈ Ω, errP (w i)) ≤ 3 * (8192 * δ)
  T_le : (𝔼 i ∈ Ω, errT (w i)) ≤ 3 * (8192 * δ)
  six_le : (𝔼 i ∈ Ω, traceSix (w i)) ≤ 8192 * δ
  p_cost : ∀ z s, collisionCost Ω w (formsP z) s ≤ δ
  t_cost : ∀ z s, collisionCost Ω w (formsT z) s ≤ δ

theorem eventual_control (A : ℕ) {δ : ℝ} (hd : 0 < δ) (h1 : δ ≤ 1) :
    ∀ᶠ X in atTop, ∀ {q a b N₀ : ℕ} [NeZero q] {E : Finset ℕ} {ν : ℤ → ℝ},
      Sample X A q a b N₀ E → Sieve X ν →
      Control (windows X b E) (wt (q:=q) X ν) δ := by
  obtain ⟨CE,hCE,he⟩ := loss_energy
  obtain ⟨CP,hCP,hp⟩ := loss_P
  obtain ⟨CT,hCT,ht⟩ := loss_T
  obtain ⟨CS,hCS,hs⟩ := loss_six
  have he' := on_samples (p:=fun q _ => ∀ z : ZMod q, Sparse (formsEnergy z) CE) he
  have hp' := on_samples (p:=fun q _ => ∀ z : ZMod q, Sparse (formsP z) CP) hp
  have ht' := on_samples (p:=fun q _ => ∀ z : ZMod q, Sparse (formsT z) CT) ht
  have hs' := on_samples (p:=fun q _ => Sparse (formsSix (q:=q)) CS) hs
  filter_upwards [he',hp',ht',hs',stable A hCE hd h1,stable A hCP hd h1,
    stable A hCT hd h1,stable A hCS hd h1,eventually_H_le] with X e p t s be bp bt bs hH
  intro q a b N₀ _ E ν hx hν
  have hΩ := hx.windows_nonempty hH
  have hE (z : ZMod q) := be hx hν (β:=Fin 4) (by decide) (formsEnergy z)
    (e q hx.prime hx.lower z)
  have hP (z : ZMod q) := bp hx hν (β:=Fin 5) (by decide) (formsP z)
    (p q hx.prime hx.lower z)
  have hT (z : ZMod q) := bt hx hν (β:=Fin 7) (by decide) (formsT z)
    (t q hx.prime hx.lower z)
  have hS := bs hx hν (β:=Fin 12) (by decide) formsSix (s q hx.prime hx.lower)
  exact ⟨energy_of_flat (fun z => (hE z).1),
    errP_of_flat hΩ (fun z => (hP z).1), errT_of_flat hΩ (fun z => (hT z).1),
    traceSix_of_flat hS.1, fun z => (hP z).2, fun z => (hT z).2⟩

end Patterns

end ShortAP
