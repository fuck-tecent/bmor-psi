import Conjectures.Tfc.Tf052.Test
import Conjectures.Tfc.Tf052.Mid
import Conjectures.Tfc.Tf052.Scalar
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof TF45
namespace TF52
variable {N : ℕ} {m p t A K : ℝ} {f g R : Profile N}

def Valid (m K : ℝ) := ∀ A t a b R : ℝ, 0 ≤ t → 0 ≤ A-t*K →
    0 ≤ a → 0 ≤ b → 0 < R → a ≤ R → b ≤ R →
    (A-t*K)*m*(m-1)*R^(m-2)*(a-b)^2/8 ≤
    A*((a^m+b^m)/2-((a+b)/2)^m)+t*((ent a+ent b)/2-ent ((a+b)/2))

theorem testPair52 {d : Profile N} {s : ℝ} (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2)
    (ht : 0 ≤ t) (hf : Champion p t f) (hg : Champion p t g)
    (hd : Dot042.Domain (2/p) d) (nd : massL2 d = 1) (hs : 0 < s)
    (he : ∀ x, s*d x=f x-g x)
    (hR : AEMeasurable R volume) (hfg : ∀ᵐ x ∂volume, 0 < R x ∧ f x ≤ R x ∧ g x ≤ R x)
    (hv : Valid (2/p) K) (hc : 0 ≤ coeff p t K f g) (C : ℝ) :
    let D := strength p t K f g
    Test 0 (D*C-(J t f+liftB N p t)) (fun x=>D*(R x^(2/p-2)+C)) d := by
  intro D
  have hp0 := zero_lt_one.trans hp
  have hm : 1 < 2/p := (one_lt_div hp0).mpr hu
  have hm' : 2/p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  obtain ⟨wr,wp⟩ := midRaw hn hp hu ht hf hg
  obtain ⟨mw,_,hl⟩ := mid hn hp hu ht hf hg
  rw [mw] at hl
  let B := (1-massL2 (f-g)/4)*liftA N p t
  obtain ⟨hi,hb⟩ := integrateGap (A:=B) (K:=K) hm hc hf.lm hg.lm hf.nn hg.nn
    hf.proper hg.proper hf.mass hg.mass hR hfg (fun a b r => hv B t a b r ht hc) wr.lm wp
  refine makeTest (m:=2/p) (R:=R) (D:=D) (by omega) (zero_lt_one.trans hm) hm' hd nd hs he hi ?_ C
  refine hb.trans ?_
  unfold B
  linarith only [hl]
end TF52
