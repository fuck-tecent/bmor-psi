import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MainAnalytic
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Parity
open scoped Topology Classical
open Complex Set
open GouMainAnalytic
namespace GouAffineContinuation
noncomputable section

def arg (A c:ℝ) (z:ℂ) : ℂ := 1/2+(A:ℂ)*Complex.I+(c:ℂ)*z
def strip : Set ℂ := {z:ℂ | |z.re|<1/4}
def pole (A B c d:ℝ) : ℂ := -((A+B:ℝ):ℂ)*Complex.I/((c+d:ℝ):ℂ)

theorem strip_open : IsOpen strip := by
  unfold strip
  exact isOpen_lt (Complex.continuous_re.abs) continuous_const

theorem arg_re (A c:ℝ) (z:ℂ) : (arg A c z).re=1/2+c*z.re := by
  simp [arg,Complex.mul_re]

theorem arg_diff (A c:ℝ) : Differentiable ℂ (arg A c) := by
  unfold arg
  fun_prop

theorem arg_range (A c:ℝ) (hc:|c|≤1) {z:ℂ} (hz:z∈strip) :
    1/4<(arg A c z).re ∧ (arg A c z).re<3/4 := by
  rw [arg_re]
  have hh : |c*z.re|<1/4 := by
    calc
      _ = |c| * |z.re| := abs_mul _ _
      _ ≤ 1*|z.re| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      _ < _ := by simpa only [one_mul] using (show |z.re|<1/4 from hz)
  rw [abs_lt] at hh
  constructor <;> linarith

theorem pole_re (A B c d:ℝ) : (pole A B c d).re=0 := by
  simp [pole,Complex.div_re,Complex.mul_re,Complex.mul_im]

theorem pole_mem (A B c d:ℝ) : pole A B c d∈strip := by
  change |(pole A B c d).re|<1/4
  rw [pole_re]
  norm_num

theorem arg_sum_identity (A B c d:ℝ) (hcd:c+d≠0) (z:ℂ) :
    arg A c z+arg B d z-1=((c+d:ℝ):ℂ)*(z-pole A B c d) := by
  have hc : ((c+d:ℝ):ℂ)≠0 := by exact_mod_cast hcd
  unfold arg pole
  push_cast
  push_cast at hc
  field_simp [hc]
  ring

theorem path_numerator_diff (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q]
    (A B c d:ℝ) (hc:|c|≤1) (hd:|d|≤1) (s t:ℂ) (hs:1/2<s.re) (ht:1/2<t.re) :
    DifferentiableOn ℂ (fun z=>numerator q (arg A c z) (arg B d z) s t) strip := by
  apply numerator_curve_diff hGRH q strip_open (arg_diff A c).differentiableOn (arg_diff B d).differentiableOn
  · intro z hz
    have hh:=arg_range A c hc hz
    constructor <;> linarith
  · intro z hz
    have hh:=arg_range B d hd hz
    constructor <;> linarith
  · intro z hz
    rw [Complex.add_re]
    linarith [(arg_range A c hc hz).1]
  · intro z hz
    rw [Complex.add_re]
    linarith [(arg_range B d hd hz).1]
  · intro z hz
    simp only [Complex.add_re,Complex.sub_re,Complex.one_re]
    linarith [(arg_range B d hd hz).2]
  · intro z hz
    simp only [Complex.add_re,Complex.sub_re,Complex.one_re]
    linarith [(arg_range A c hc hz).2]
  · rw [Complex.add_re]
    linarith

theorem path_main_analytic (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q]
    (A B c d:ℝ) (hc:|c|≤1) (hd:|d|≤1) (s t:ℂ) (hs:1/2<s.re) (ht:1/2<t.re) :
    AnalyticOnNhd ℂ (mainAlong q (arg A c) (arg B d) s t (pole A B c d) ((c+d:ℝ):ℂ)) strip :=
  mainAlong_analytic q strip_open (path_numerator_diff hGRH q A B c d hc hd s t hs ht)

theorem path_main_eq (q:ℕ) [NeZero q] (A B c d:ℝ) (hc:|c|≤1) (hd:|d|≤1)
    (hcd:c+d≠0) (s t:ℂ) {z:ℂ} (hz:z∈strip) (hzp:z≠pole A B c d) :
    mainAlong q (arg A c) (arg B d) s t (pole A B c d) ((c+d:ℝ):ℂ) z =
      rawRegularized q (arg A c z) (arg B d z) s t := by
  have hzero : numerator q (arg A c (pole A B c d)) (arg B d (pole A B c d)) s t=0 := by
    have he := arg_sum_identity A B c d hcd (pole A B c d)
    rw [sub_self,mul_zero] at he
    have hb : arg B d (pole A B c d)=1-arg A c (pole A B c d) := by linear_combination he
    rw [hb]
    have hr := arg_range A c hc (pole_mem A B c d)
    exact numerator_reflect q _ s t (by linarith) (by linarith)
  apply mainAlong_eq q hzp (by exact_mod_cast hcd) (arg_sum_identity A B c d hcd z) hzero
  · intro he
    have h := congrArg Complex.re he
    simp only [Complex.add_re,Complex.zero_re] at h
    linarith [(arg_range A c hc hz).1,(arg_range B d hd hz).1]
  · intro he
    have h := congrArg Complex.re he
    norm_num only [Complex.sub_re,Complex.zero_re] at h
    have htwo : (2:ℂ).re=2 := by norm_num
    rw [htwo] at h
    linarith [(arg_range A c hc hz).2,(arg_range B d hd hz).2]

theorem ratio_curve_diff (q:ℕ) [NeZero q] (hq:1<q) {U:Set ℂ} {a b:ℂ→ℂ}
    (ha:DifferentiableOn ℂ a U) (hb:DifferentiableOn ℂ b U) (s t:ℂ) :
    DifferentiableOn ℂ (fun z=>GouParityRecovery.ratio q (a z) (b z) s t) U := by
  intro z hz
  unfold GouParityRecovery.ratio
  apply DifferentiableWithinAt.fun_sum
  intro χ hχ
  have hp : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
  have hχ1 := GouRatioBounds.primitive_nontrivial hq hp
  have hχi : χ⁻¹≠1 := by
    intro he
    apply hχ1
    have hh:=congrArg (fun ξ:DirichletCharacter ℂ q=>ξ⁻¹) he
    simpa using hh
  have hla := (DirichletCharacter.differentiable_LFunction hχ1 (a z)).comp_differentiableWithinAt z (ha z hz)
  have hlb := (DirichletCharacter.differentiable_LFunction hχi (b z)).comp_differentiableWithinAt z (hb z hz)
  exact (hla.mul hlb).div_const _

def errorPath (q:ℕ) [NeZero q] (A B c d:ℝ) (s t:ℂ) (z:ℂ) : ℂ :=
  (GouParityRecovery.ratio q (arg A c z) (arg B d z) s t -
    mainAlong q (arg A c) (arg B d) s t (pole A B c d) ((c+d:ℝ):ℂ) z)/(q:ℂ)

theorem errorPath_analytic (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] (hq:1<q)
    (A B c d:ℝ) (hc:|c|≤1) (hd:|d|≤1) (s t:ℂ) (hs:1/2<s.re) (ht:1/2<t.re) :
    AnalyticOnNhd ℂ (errorPath q A B c d s t) strip := by
  have hr := (ratio_curve_diff q hq (arg_diff A c).differentiableOn
    (arg_diff B d).differentiableOn s t).analyticOnNhd strip_open
  have hm := path_main_analytic hGRH q A B c d hc hd s t hs ht
  exact (hr.sub hm).div_const

end
end GouAffineContinuation
