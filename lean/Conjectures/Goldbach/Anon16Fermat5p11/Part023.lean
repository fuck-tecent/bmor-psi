import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

namespace F511Signature

def f (t : ℝ) := t^5+t^4-4*t^3-3*t^2+3*t+1

private theorem roots :
    (∃ a ∈ Set.Ioo (-2 : ℝ) (-3/2), f a = 0) ∧
    (∃ b ∈ Set.Ioo (-4/3 : ℝ) (-1), f b = 0) ∧
    (∃ c ∈ Set.Ioo (-1 : ℝ) 0, f c = 0) ∧
    (∃ d ∈ Set.Ioo (0 : ℝ) 1, f d = 0) ∧
    (∃ e ∈ Set.Ioo (3/2 : ℝ) 2, f e = 0) := by
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -3/2) hf.continuousOn
    norm_num [f]
  · apply intermediate_value_Ioo' (by norm_num : (-4/3 : ℝ) ≤ -1) hf.continuousOn
    norm_num [f]
  · apply intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 0) hf.continuousOn
    norm_num [f]
  · apply intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1) hf.continuousOn
    norm_num [f]
  · apply intermediate_value_Ioo (by norm_num : (3/2 : ℝ) ≤ 2) hf.continuousOn
    norm_num [f]

set_option maxHeartbeats 800000 in
theorem real_signature :
    ∃ a b c d e : ℝ, f a = 0 ∧ f b = 0 ∧ f c = 0 ∧ f d = 0 ∧ f e = 0 ∧
      a < b ∧ b < c ∧ c < d ∧ d < e ∧
      (a+1 < 0 ∧ b+1 < 0 ∧ 0 < c+1 ∧ 0 < d+1 ∧ 0 < e+1) ∧
      (a-1 < 0 ∧ b-1 < 0 ∧ c-1 < 0 ∧ d-1 < 0 ∧ 0 < e-1) ∧
      (a < 0 ∧ b < 0 ∧ c < 0 ∧ 0 < d ∧ 0 < e) ∧
      (0 < a^2-2 ∧ b^2-2 < 0 ∧ c^2-2 < 0 ∧ d^2-2 < 0 ∧ 0 < e^2-2) := by
  obtain ⟨⟨a,⟨ha,ha'⟩,fa⟩, ⟨b,⟨hb,hb'⟩,fb⟩, ⟨c,⟨hc,hc'⟩,fc⟩,
    ⟨d,⟨hd,hd'⟩,fd⟩, ⟨e,⟨he,he'⟩,fe⟩⟩ := roots
  refine ⟨a,b,c,d,e,fa,fb,fc,fd,fe,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith, hc', hd, by linarith⟩
  · exact ⟨by nlinarith only [ha'], by nlinarith only [hb,hb'],
      by nlinarith only [hc,hc'], by nlinarith only [hd,hd'], by nlinarith only [he]⟩

/-- Sign bits of the products of t+1, t-1, t, t²-2 and -1 in that order. -/
def bits (i j k l m : Bool) : Bool × Bool × Bool × Bool × Bool :=
  (i ^^ j ^^ k ^^ m, i ^^ j ^^ k ^^ l ^^ m, j ^^ k ^^ l ^^ m, j ^^ l ^^ m, m)

theorem real_allowed : ∀ i j k l m : Bool,
    let s := bits i j k l m
    s.1 = s.2.1 → s.2.2.1 = s.2.2.2.1 → s.2.2.2.2 = false →
    k = false ∧ l = false ∧ m = false := by decide +kernel

theorem independent : ∀ i j k l m : Bool,
    bits i j k l m = (false,false,false,false,false) →
    i = false ∧ j = false ∧ k = false ∧ l = false ∧ m = false := by decide +kernel

end F511Signature
