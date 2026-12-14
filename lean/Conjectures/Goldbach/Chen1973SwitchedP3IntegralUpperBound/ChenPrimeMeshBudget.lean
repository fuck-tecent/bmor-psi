import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Integral

open Finset Filter Topology
namespace ChenP3

noncomputable def meshStep (M : ℕ) : ℝ := ((1:ℝ)/3-1/10)/M
noncomputable def meshNode (M j : ℕ) : ℝ := 1/10+(j:ℝ)*meshStep M
noncomputable def meshMass (M : ℕ) : ℝ := ∑ j ∈ range M,
  (Real.log (2-3*meshNode M j)/(1-meshNode M (j+1))) *
    Real.log (meshNode M (j+1)/meshNode M j)

private theorem left_right (f:ℕ→ℝ) (M:ℕ) :
    (∑ j∈range M,f j) + f M = (∑ j∈Icc 1 M,f j) + f 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ,sum_Icc_succ_top (by omega : 1≤M+1),ih]
    ring

private theorem cell_upper {a b h:ℝ} (hap : 0<a) (hab : a≤ b) (hb : b≤1/3)
    (step : b=a+h) :
    Real.log (2-3*a)/(1-b)*Real.log (b/a) ≤ (1+2*h)*(h*g a) := by
  have ha : a ≤ 1/3 := hab.trans hb
  have hnn : 0≤h := by linarith
  have bpos : 0 < 1-b := by linarith
  have apos : 0 < 1-a := by linarith
  have lnn : 0 ≤ Real.log (2-3*a) := Real.log_nonneg (by linarith)
  have hl : Real.log (b/a) ≤ h/a := by
    calc Real.log (b/a) ≤ b/a-1 := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hap hab) hap)
      _ = _ := by rw [step];field_simp;ring
  have ratio : (1-a)/(1-b) ≤ 1+2*h := by
    apply (div_le_iff₀ bpos).mpr
    nlinarith [mul_nonneg hnn (show 0≤1-2*b by linarith)]
  have wnon : 0≤h*g a := mul_nonneg hnn (div_nonneg lnn (mul_nonneg hap.le apos.le))
  calc Real.log (2-3*a)/(1-b)*Real.log (b/a) ≤ Real.log (2-3*a)/(1-b)*(h/a) :=
          mul_le_mul_of_nonneg_left hl (div_nonneg lnn bpos.le)
    _ = ((1-a)/(1-b))*(h*g a) := by unfold g; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ratio wnon

theorem meshMass_le (M:ℕ) (hM:1≤M) :
    meshMass M ≤ (1+2*meshStep M)*(I3+meshStep M*g (1/10)) := by
  have mp : 0<(M:ℝ) := by exact_mod_cast (by omega : 0<M)
  have hp : 0 < meshStep M := div_pos (by norm_num) mp
  have mono : Monotone (meshNode M) := by intro i j hij;unfold meshNode;gcongr
  have first : meshNode M 0=1/10 := by simp [meshNode]
  have last : meshNode M M=1/3 := by unfold meshNode meshStep;field_simp;ring
  have endG : g (meshNode M M) = 0 := by rw [last];norm_num [g]
  have add (j:ℕ) : meshNode M (j+1)=meshNode M j+meshStep M := by unfold meshNode;push_cast;ring
  have heach (j:ℕ) (hj:j∈range M) :
      Real.log (2-3*meshNode M j)/(1-meshNode M (j+1))*Real.log (meshNode M (j+1)/meshNode M j) ≤
        (1+2*meshStep M)*(meshStep M*g (meshNode M j)) := by
    exact cell_upper ((by rw [first];norm_num : 0 < meshNode M 0).trans_le (mono (Nat.zero_le j)))
      (mono (Nat.le_succ j)) (last ▸ mono (Nat.succ_le_of_lt (mem_range.mp hj))) (add j)
  have htel := left_right (fun j => g (meshNode M j)) M
  rw [endG,add_zero,first] at htel
  have hright : meshStep M * (∑ j∈Icc 1 M,g (meshNode M j)) ≤ I3 := (I3_bounds M hM).1
  calc meshMass M ≤ ∑ j∈range M,(1+2*meshStep M)*(meshStep M*g (meshNode M j)) := sum_le_sum heach
    _ = (1+2*meshStep M)*(meshStep M * (∑ j∈range M,g (meshNode M j))) := by rw [mul_sum];simp_rw [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [htel,mul_add]
      linarith

theorem meshMass_eventually {ε:ℝ} (hε:0<ε) :
    ∀ᶠ M:ℕ in atTop, meshMass M ≤ I3+ε := by
  have h0 : Tendsto meshStep atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim : Tendsto (fun M => (1+2*meshStep M)*(I3+meshStep M*g (1/10))) atTop (𝓝 I3) := by
    simpa using ((h0.const_mul 2).const_add 1).mul ((h0.mul_const (g (1/10))).const_add I3)
  filter_upwards [eventually_ge_atTop 1,hlim.eventually_lt_const (by linarith : I3<I3+ε)] with M hM hbound
  exact (meshMass_le M hM).trans hbound.le

end ChenP3
