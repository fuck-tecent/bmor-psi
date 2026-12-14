import Conjectures.Goldbach.PcFixedShiftApDistribution.Prime

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

theorem split_four {A X : ℕ} (ha : A < X) (f : ℕ → ℂ) (θ : ℝ) :
    four X f θ = four (A+1) f θ + block f θ A (X-1) := by
  have he : Ioc A (X-1) = Ico (A+1) X := by
    ext i
    rw [mem_Ioc,mem_Ico]
    omega
  rw [four,four,block,he,sum_range_add_sum_Ico _ ha]

theorem split_kernel {A X : ℕ} (ha : A < X) (θ : ℝ) :
    kernel X θ = kernel (A+1) θ + geom A (X-1) θ := by
  simpa [four,kernel,block,geom] using split_four ha (fun _ => 1) θ

theorem kernel_le (X : ℕ) (θ : ℝ) : ‖kernel X θ‖ ≤ X := by
  exact (norm_sum_le _ _).trans (by simp [norm_ee])

theorem pw_le {X n : ℕ} (hx : 10 ≤ X) (hn : n ≤ X) : ‖pw n‖ ≤ logs X := by
  have hh := one_le_logs hx
  by_cases hp : n.Prime
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp.one_le
    have h2 : (n:ℝ) ≤ X := by exact_mod_cast hn
    rw [pw,ite_eq_left hp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg h1)]
    exact small_log hx (by linarith) (by nlinarith)
  · simpa [pw,hp] using zero_le_one.trans hh

theorem ap_le {X A : ℕ} (hx : 10 ≤ X) (ha : A ≤ X) (m v : ℕ) (θ : ℝ) :
    ‖four A (ap m v pw) θ‖ ≤ A * logs X := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ range A, logs X := by
      refine sum_le_sum fun n hn => ?_
      rw [norm_mul,norm_ee,one_mul,ap]
      split
      · exact pw_le hx ((mem_range.mp hn).le.trans ha)
      · rw [norm_zero]
        exact zero_le_one.trans (one_le_logs hx)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem ap_estimate (grh : SingleN2sSelberg.GRHProp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m q v X J T A : ℕ) (a : ℤ) (β : ℝ),
      v < m → v.Coprime m → a.natAbs.Coprime q → 10 ≤ X → X ≤ J*T → 1 ≤ q → q ≤ J →
      |β| ≤ 1 / ((q:ℝ)*T) → 1000*J ≤ A → m*q ≤ A → A < X →
      ‖four X (ap m v pw) ((a:ℝ)/↑(m*q : ℕ) + β) - amp m q v a * kernel X β‖ ≤
        2 * ((A:ℝ)+1) * logs X + C * Real.sqrt J * Real.sqrt X * logs X ^ 3 := by
  obtain ⟨C,hC,h⟩ := ap_large grh
  refine ⟨C,hC,?_⟩
  intro m q v X J T A a β hv hc ha hx hxt hq hqj hβ hj hmq hl
  let θ := (a:ℝ)/↑(m*q : ℕ) + β
  rw [split_four hl,split_kernel hl,mul_add,add_sub_add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_
    (h m q v X J T A (X-1) a β hv hx hxt hq hqj hβ hj hmq (Nat.sub_le _ _)))
  refine (norm_sub_le _ _).trans ?_
  have h1 := ap_le hx (show A+1 ≤ X from hl) m v θ
  have h2 := mul_le_mul (amp_le_one hv hc hq ha) (kernel_le (A+1) β)
    (norm_nonneg _) zero_le_one
  rw [norm_mul]
  change ‖four _ _ θ‖ + _ ≤ _
  push_cast at h1 h2
  nlinarith only [h1,h2,mul_le_mul_of_nonneg_left (one_le_logs hx)
    (by positivity : (0:ℝ) ≤ A+1)]

structure Approx (m X J T : ℕ) (θ : ℝ) where
  q : ℕ
  a : ℤ
  β : ℝ
  qpos : 1 ≤ q
  qle : q ≤ J
  cop : a.natAbs.Coprime q
  eqn : θ = (a:ℝ)/↑(m*q : ℕ) + β
  small : |β| ≤ 1 / ((q:ℝ)*T)

open KcOmegaVeryShortAsymptotic.ShortParseval

theorem findApprox {m X J T : ℕ} (hm : 0 < m) (hj : 0 < J) (ht : 0 < T)
    (hmj : T ≤ m*J) (θ : ℝ) : Nonempty (Approx m X J T θ) := by
  obtain ⟨q,a,hq,hqj,ha,he⟩ := dirichlet_approx (m * θ) J hj
  have hp : (0:ℝ) < m := by positivity
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let β := θ - (a:ℝ)/↑(m*q : ℕ)
  refine ⟨⟨q,a,β,hq,hqj,ha,by unfold β; ring,?_⟩⟩
  have hh : (m:ℝ)*|β| ≤ 1 / ((q:ℝ)*J) := by
    rw [← abs_of_pos hp,← abs_mul]
    have h : (m:ℝ) * β = m * θ - (a:ℝ)/q := by
      unfold β
      push_cast
      field_simp
    rwa [h]
  have hj' : (T:ℝ) ≤ m* (J:ℝ) := by exact_mod_cast hmj
  rw [le_div_iff₀ (by positivity)] at hh ⊢
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj' hq'.le)
    (abs_nonneg β)).trans (by linarith only [hh])

theorem atZero {m X J T : ℕ} (hj : 0 < J) (_ht : 0 < T) :
    ∃ p : Approx m X J T 0, p.q = 1 ∧ p.a = 0 ∧ p.β = 0 := by
  exact ⟨⟨1,0,0,le_rfl,hj,by simp,by simp,by simp⟩,rfl,rfl,rfl⟩

end PCDist
