import Conjectures.Tfc.Tf055.PackForceEq
import Conjectures.Tfc.Tf055.PackEntropyChart

-- Conjectures.Tfc.Tf055.PairCmp
section UnitConjecturesTfcTf055PairCmp
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t q B M t₀ : ℝ} {f g h R : Profile N}
open Dot042 (Domain dot mixed testPair)
open scoped BoundedContinuousFunction
variable {ι : Type} [TopologicalSpace ι]

theorem sameJ {a : ℝ} (hp : 1 < p) (ht : 0 < a)
    (hg : Champion p a g) (hh : Champion p a h) : J a g=J a h := by
  have u := hg.win h (hh.toBase.raw hp) (fun _ => hh.proper ht.ne')
  have v := hh.win g (hg.toBase.raw hp) (fun _ => hg.proper ht.ne')
  rw [hh.toBase.objective_unit hh.mass] at u
  rw [hg.toBase.objective_unit hg.mass] at v
  exact le_antisymm v u

theorem pairCmp {a : ℝ} (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (ha : 0 < a) (hg : Champion p a g) (hh : Champion p a h)
    (hne : ¬ g =ᵐ[volume] h) {E : Readout N ι} {z y : ι →ᵇ ℝ}
    (hz : ∀ᵐ x ∂volume,E z x=g x/f x-1) (hy : ∀ᵐ x ∂volume,E y x=h x/f x-1) :
    ((a-t,J a g-J t f,z) : State ι) ≠ (a-t,J a h-J t f,y) ∧ a-t=a-t ∧
    J a g-J t f=J a h-J t f ∧ (a-t)*(entropy g-entropy f)≤0 ∧
    (a-t)*(entropy h-entropy f)≤0 ∧ (a-t=0 → J a g-J t f=0) := by
  refine ⟨?_,rfl,congrArg (·-J t f) (sameJ hp ha hg hh),
    entropyOrder hp ht ha hf hg,entropyOrder hp ht ha hf hh,?_⟩
  · intro eq
    have ey : z=y := congrArg (fun w : State ι=>w.2.2) eq
    obtain ⟨b,B,bp,_,hb⟩ := twoSided hn hp hu ht |J t f|
    apply hne
    filter_upwards [hz,hy,hb t f ⟨by linarith,by linarith,hf,le_rfl⟩] with x hx h' fx
    rw [ey,h'] at hx
    exact (div_left_inj₀ ((mul_pos bp (wt_pos _ x)).trans_le fx.1).ne').mp
      (sub_left_inj.mp hx.symm)
  · intro e
    have := sub_eq_zero.mp e
    subst a
    exact sub_eq_zero.mpr (sameJ hp ht hg hf)
end TF55
end
end UnitConjecturesTfcTf055PairCmp
