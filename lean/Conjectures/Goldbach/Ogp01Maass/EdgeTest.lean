import Conjectures.Goldbach.Ogp01Maass.Part9Convolution

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace MaassReduction.Edge
open Harcos
open scoped ContDiff Topology

def affine (a b x : ℝ) := a*x + b

lemma affbound {a b M x : ℝ} (hx : 0 < x) (ha : |a| *x ≤ 1) (hb : |b| ≤ 1)
    (hm : 1 ≤ M) (n : ℕ) : x^n * |iteratedDeriv n (affine a b) x| ≤ 2*M^n := by
  have hM : 0 ≤ M := zero_le_one.trans hm
  cases n with
  | zero =>
    rw [iteratedDeriv_zero,pow_zero,pow_zero,one_mul,mul_one,affine]
    exact (abs_add_le _ _).trans (by rw [abs_mul,abs_of_pos hx]; linarith)
  | succ n =>
    have he : deriv (affine a b) = fun _ => a := by
      funext t
      change deriv (fun x : ℝ => a*x+b) t = a
      simpa only [mul_one, affine] using (((hasDerivAt_id' t).const_mul a).add_const b).deriv
    rw [iteratedDeriv_succ',he,iteratedDeriv_const]
    split
    · subst n; rw [pow_one,pow_one,mul_comm x]; linarith
    · simp; positivity

def larger (D : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), (n.choose i:ℝ) * 2 * D (n-i)

set_option maxHeartbeats 700000 in
lemma affine_test {a b M U R : ℝ} {D : ℕ → ℝ} {w : ℝ → ℝ}
    (hw : Test D M U w) (hm : 1 ≤ M) (hu : 0 < U)
    (ha : |a| *R ≤ 1) (hb : |b| ≤ 1) (hs : ∀ x, R < x → w x = 0) :
    Test (larger D) M U (affine a b * w) := by
  have hM := zero_lt_one.trans_le hm
  have hc : ContDiff ℝ ∞ (affine a b) := by unfold affine; fun_prop
  have hd (i : ℕ) : 0 ≤ D i :=
    nonneg_of_mul_nonneg_left ((show 0 ≤ (1+1/U)*((1:ℝ)^i * |iteratedDeriv i w 1|) by
      positivity).trans (hw.2 i _ one_pos)) (by positivity)
  refine ⟨hc.mul hw.1,?_⟩
  intro n x hx
  by_cases hr : x ≤ R
  · rw [larger,iteratedDeriv_mul
      (hc.of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt
      (hw.1.of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) (by positivity)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    have he (z : ℝ) : z^n = z^i * z^(n-i) := by rw [← pow_add,Nat.add_sub_of_le hin]
    have h₁ := affbound hx ((mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans ha) hb hm i
    have h₂ := hw.2 (n-i) x hx
    rw [abs_mul,abs_mul,Nat.abs_cast,he x,he M]
    convert mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity)
      (by positivity)) (Nat.cast_nonneg (α := ℝ) (n.choose i)) using 1 <;> ring
  · have he : affine a b * w =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
      (lt_mem_nhds (lt_of_not_ge hr)).mono fun y hy => by simp [hs y hy]
    rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
    have ht : 0 ≤ larger D n :=
      sum_nonneg fun i _ => mul_nonneg (by positivity) (hd _)
    simpa using (mul_nonneg ht (pow_nonneg hM.le n))

def firstWeight (r l u : ℕ) (X : ℝ) (h : ℤ) :=
  affine (1 / ((r:ℝ)*X)) (h/X) * left r l u (width X)

lemma left_vanish {r l u : ℕ} {X x : ℝ} (hr : 0 < (r:ℝ)) (hu : (u:ℝ) ≤ X)
    (hd : 0 < (width X:ℝ)) (hx : r*X < x) :
    left r l u (width X) x = 0 := by
  have hx' := (lt_div_iff₀' hr).mpr hx
  rw [show x = (r:ℝ)*(x/r) from (mul_div_cancel₀ _ hr.ne').symm]
  rw [left_eval hr _ _ _ _ hd,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hu.trans hx'.le)) hd.le),mul_zero]

lemma tests : ∃ D : ℕ → ℝ, ∀ X : ℝ, 0 < X → 0 < width X → 1 ≤ ceilingZ X →
    ∀ p r : ℕ, p ∈ pool X → r ∈ pool X → ∀ l u : ℕ, (u:ℝ) ≤ X →
    ∀ h : ℤ, |(h:ℝ)| ≤ X →
    let M := 2 * ceilingZ X ^ 12
    let U := 2 * ceilingZ X * X
    Test D M U (firstWeight r l u X h) ∧ Test D M U (left p l u (width X)) := by
  obtain ⟨D,hD⟩ := weight_tests
  refine ⟨larger D,?_⟩
  intro X hX hd hz p r hp hr l u hu h hh
  have hp0 : (0:ℝ) < p := by exact_mod_cast (pool_mem hp).1.pos
  have hr0 : (0:ℝ) < r := by exact_mod_cast (pool_mem hr).1.pos
  have hd0 : (0:ℝ) < width X := by positivity
  have hz0 := zero_lt_one.trans_le hz
  have hm := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2) (one_le_pow₀ hz (n := 12))
  constructor
  · refine affine_test (hD X hX hd hz p r hp hr l u hu).1 hm (by positivity)
      ?_ ?_ (fun _ => left_vanish hr0 hu hd0)
    · rw [abs_of_pos (by positivity),one_div,inv_mul_cancel₀ (by positivity)]
    · rw [abs_div,abs_of_pos hX]; exact (div_le_one hX).mpr hh
  · have e : affine 0 1 = 1 := by ext; simp [affine]
    have ht := affine_test (hD X hX hd hz r p hr hp l u hu).1 hm (by positivity)
      (a := 0) (b := 1) (by simp) (by simp) (fun _ => left_vanish hp0 hu hd0)
    rwa [e,one_mul] at ht

end MaassReduction.Edge
end
