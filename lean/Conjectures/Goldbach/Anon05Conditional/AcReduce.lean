import Conjectures.Goldbach.Anon05Conditional.AcBase
import Conjectures.Goldbach.Anon05Sign.AsAReduce

open GaussDisk Finset Filter Real As05
open scoped Classical
noncomputable section
namespace Ac05

def signSet (X : ℕ) : Finset (ℤ × ℤ) :=
  (S X).filter (fun w => Squarefree (Z w) ∧ Squarefree (Z w + 1))

def signCount (X : ℕ) (s t : ℤ) : ℕ :=
  ((signSet X).filter fun w => l (Z w) = s ∧ l (Z w+1) = t).card

def signExpr (s t : ℤ) (z : GaussianInt) : ℂ :=
  s * (M z * W (z+1)) + t * (W z * M (z+1)) +
    (s : ℂ) * t * (M z * M (z+1))

lemma signExpand (s t : ℤ) (z : GaussianInt) :
    signExpr s t z = if Squarefree z ∧ Squarefree (z+1) then pairExpr s t z else 0 := by
  by_cases h : Squarefree z <;> by_cases h' : Squarefree (z+1) <;>
    simp [signExpr, pairExpr, M, W, h, h']

theorem signSum (X : ℕ) (s t : ℤ) (hs : |s| = 1) (ht : |t| = 1) :
    4 * (signCount X s t : ℂ) - (signSet X).card =
      (s : ℂ) * corr X M W 1 1 0 + (t : ℂ) * corr X W M 1 1 0 +
        (s : ℂ) * t * corr X M M 1 1 0 := by
  have h0 : signExpr s t 0 = 0 := by simp [signExpand]
  have hm : signExpr s t (-1) = 0 := by simp [signExpand]
  have he : coset X 1 0 = disk X := by simp [coset]
  symm
  calc
    _ = ∑ z ∈ disk X, signExpr s t z := by
      simp only [corr, he, signExpr, Finset.mul_sum, sum_add_distrib]
    _ = ∑ w ∈ S X, signExpr s t (Z w) := S_sum X _ h0 hm
    _ = ∑ w ∈ signSet X, pairExpr s t (Z w) := by
      simp only [signSet, sum_filter, signExpand]
    _ = ∑ w ∈ signSet X, ((if l (Z w) = s ∧ l (Z w + 1) = t then (4:ℂ) else 0) - 1) := by
      apply sum_congr rfl
      intro w hw
      obtain ⟨_,h₁,h₂⟩ := in_S.mp (mem_filter.mp hw).1
      exact sign_pair _ h₁ h₂ s t hs ht
    _ = _ := by
      rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      simp [signCount, mul_comm]

lemma signShift {X : ℝ} (hX : 1 ≤ X) :
    ‖corr X W M 1 1 0 - corr X M W (-1) 1 0‖ ≤ 200 * √X := by
  let F : GaussianInt → ℂ := fun z => M z * W (z + -1)
  have hf : ∀ z, ‖F z‖ ≤ 1 := by
    intro z
    have h₁ : ‖M z‖ ≤ 1 := by
      unfold M
      split
      · exact Lf_B.2.1 _
      · simp
    have h₂ : ‖W (z + -1)‖ ≤ 1 := by
      unfold W
      split
      · exact Uf_B.2.1 _
      · simp
    dsimp [F]
    rw [norm_mul]
    simpa using mul_le_mul h₁ h₂ (norm_nonneg _) zero_le_one
  have h1 : 1 ≤ √X := by simpa using sqrt_le_sqrt hX
  have hh : ‖GaussDisk.ι 1‖ ≤ 1 := by simp
  have hv := disk_translate (zero_le_one.trans hX) le_rfl h1 hh zero_le_one hf
  have he : coset X 1 0 = disk X := by simp [coset]
  have hF (z : GaussianInt) : F (1+z) = W z * M (z+1) := by
    simp [F,add_comm 1 z,mul_comm]
  simpa only [corr,he,hF,mul_one,F] using hv

lemma absSignError {X : ℕ} (s t : ℤ) (hs : |s| = 1) (ht : |t| = 1)
    {B : ℝ} (hX : 1 ≤ (X:ℝ)) (h₁ : ‖corr X M M 1 1 0‖ ≤ B)
    (h₂ : ‖corr X M W 1 1 0‖ ≤ B) (h₃ : ‖corr X M W (-1) 1 0‖ ≤ B) :
    |4 * (signCount X s t : ℝ) - (signSet X).card| ≤ 3 * B + 200 * √(X:ℝ) := by
  have h4 := norm_le_norm_sub_add (corr X W M 1 1 0) (corr X M W (-1) 1 0)
  have h5 := h4.trans (add_le_add (signShift hX) h₃)
  have he : |4 * (signCount X s t : ℝ) - (signSet X).card| =
      ‖4 * (signCount X s t : ℂ) - (signSet X).card‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  rw [he, signSum X s t hs ht]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, sign_norm s hs, sign_norm t ht]
  linarith

lemma signRatio {x m a C L : ℝ} (hx : 0 < x) (hm : x/100 ≤ m) (hC : 0 < C)
    (hL : 0 < L) (hl : L ≤ √x) (he : |4*a-m| ≤ 3 * (C * x / L) + 200 * √x) :
    |a/m - 1/4| ≤ (25*(3*C+200))/L := by
  have hm' : 0 < m := by linarith
  have h1 : √x * L ≤ x := by
    simpa only [Real.mul_self_sqrt hx.le] using mul_le_mul_of_nonneg_left hl (sqrt_nonneg x)
  have h2 : |4*a-m| * L ≤ (3*C + 200) * x := by
    refine (mul_le_mul_of_nonneg_right he hL.le).trans ?_
    rw [add_mul, mul_assoc 3, div_mul_cancel₀ _ hL.ne']
    linarith
  have h3 : a/m - 1/4 = (4*a - m)/(4*m) := by field_simp
  rw [h3, abs_div, abs_of_pos (by positivity : 0 < 4*m)]
  apply (div_le_div_iff₀ (by positivity) hL).mpr
  have hh := mul_le_mul_of_nonneg_left (show x ≤ 100*m by linarith) (by positivity : 0 ≤ 3*C+200)
  linarith only [h2, hh]

theorem reduce (C γ : ℝ) (hC : 0 < C) (hγ : 0 < γ) (N : ℕ)
    (hc : ∀ X : ℕ, N ≤ X →
      ‖corr X M M 1 1 0‖ ≤ C * X / Real.log X ^ γ ∧
      ‖corr X M W 1 1 0‖ ≤ C * X / Real.log X ^ γ ∧
      ‖corr X M W (-1) 1 0‖ ≤ C * X / Real.log X ^ γ)
    (hd : ∀ᶠ X : ℕ in atTop, (X : ℝ)/100 ≤
      (((As05.S X).filter (fun w => Squarefree (As05.Z w) ∧ Squarefree (As05.Z w + 1))).card : ℝ)) : (by
  classical
  exact
    let S := fun X : ℕ => ((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(X : ℤ)) (X : ℤ))).filter (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))
    let _U := fun X : ℕ => Real.log (Real.log X)
    let Z := fun z : ℤ × ℤ => (⟨z.1,z.2⟩ : GaussianInt)
    let l := fun z : GaussianInt => (-1 : ℤ)^(UniqueFactorizationMonoid.factors z).card
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let T := (S X).filter (fun z => Squarefree (Z z) ∧ Squarefree (Z z + 1))
    ∀ s t : ℤ, |s| = 1 → |t| = 1 → |((T.filter (fun z => l (Z z) = s ∧ l (Z z+1) = t)).card : ℝ)/T.card - 1/4| ≤ C / (Real.log X)^γ) := by
  dsimp only
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((log_bound γ).and hd)
  refine ⟨25*(3*C+200), γ, by positivity, hγ, max (max n N) 2, ?_⟩
  intro X hx s t hs ht
  have hx' : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hp := Real.log_pos hx'
  obtain ⟨h₁,h₂,h₃⟩ := hc X (by omega)
  obtain ⟨hl, hd'⟩ := hn X (by omega)
  change |(signCount X s t : ℝ)/(signSet X).card - 1/4| ≤ _
  exact signRatio (by positivity) hd' hC
    (by positivity) hl (absSignError s t hs ht hx'.le h₁ h₂ h₃)

end Ac05
