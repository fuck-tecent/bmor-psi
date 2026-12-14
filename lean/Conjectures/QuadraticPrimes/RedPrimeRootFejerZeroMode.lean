import Conjectures.QuadraticPrimes.RedPrimeRootFejerZeroMode.Pairs
import Conjectures.QuadraticPrimes.RedPrimeRootFejerZeroMode.Block

noncomputable section
namespace QuadraticFejer
open Finset Filter

def ps (P : ℕ) := (Ioc P (2*P)).filter Nat.Prime

lemma T_zero (P : ℕ) (hP : 2 ≤ P) :
    T (ps P) 0 = ((2*(theta (2*P)-theta P):ℝ):ℂ) := by
  rw [theta_diff,mul_sum,Complex.ofReal_sum,T]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h,pp⟩ := mem_filter.mp hp
  have hr := root_count p pp (hP.trans_lt (mem_Ioc.mp h).1)
  unfold Z
  by_cases hm : Nat.ModEq 4 p 1 <;> simp [hr,hm,mul_comm]

lemma norm_limit : Tendsto (fun P : ℕ => ‖T (ps P) 0‖ / P) atTop (nhds 1) := by
  apply block_limit.congr'
  filter_upwards [eventually_ge_atTop 2] with P hP
  have h : 0 ≤ theta (2*P) - theta P := by
    rw [theta_diff]
    apply sum_nonneg
    intro p _
    split <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl
  rw [T_zero P hP,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) h)]

end QuadraticFejer
open QuadraticFejer Filter

theorem Conjectures.QuadraticPrimes.RedPrimeRootFejerZeroMode : (by
  classical
  exact
    let roots := fun p : ℕ => (Finset.range p).filter fun r => p ∣ r^2+1
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
    let z := fun p h : ℕ => (Real.log p:ℂ) * ∑ r ∈ roots p, e ((h:ℝ)*r/p)

    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ P₀ : ℕ, ∀ P ≥ P₀,
      let H := Nat.sqrt (Nat.sqrt (2*P))
      let ps := (Finset.Ioc P (2*P)).filter Nat.Prime
      let T := fun h : ℕ => ∑ p ∈ ps, z p h
      let K := fun x : ℝ => ‖∑ j ∈ Finset.range (H+1), e (j*x)‖^2 / ((H:ℝ)+1)
      c*(P:ℝ)^2 ≤ ‖T 0‖^2 ∧ ‖T 0‖^2 ≤ C*(P:ℝ)^2 ∧
      ‖T 0‖^2 + 2*(∑ h ∈ Finset.Icc 1 H, (1-(h:ℝ)/(H+1))*‖T h‖^2) =
        ∑ p ∈ ps, ∑ q ∈ ps, Real.log p * Real.log q *
          (∑ r ∈ roots p, ∑ s ∈ roots q, K ((r:ℝ)/p-(s:ℝ)/q))) := by
  intro roots e z
  refine ⟨1/4,4,by norm_num,by norm_num,eventually_atTop.mp ?_⟩
  filter_upwards [norm_limit.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    norm_limit.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),eventually_gt_atTop 0]
    with P hlo hhi hp
  have hp' : 0 < (P:ℝ) := by exact_mod_cast hp
  have hl : (1:ℝ)/2*P < ‖T (ps P) 0‖ := (lt_div_iff₀ hp').mp hlo
  have hu : ‖T (ps P) 0‖ < 2*(P:ℝ) := (div_lt_iff₀ hp').mp hhi
  refine ⟨?_,?_,QuadraticFejer.identity (Nat.sqrt (Nat.sqrt (2*P))) (ps P)⟩
  · change 1/4*(P:ℝ)^2 ≤ ‖T (ps P) 0‖^2
    nlinarith [norm_nonneg (T (ps P) 0)]
  · change ‖T (ps P) 0‖^2 ≤ 4*(P:ℝ)^2
    nlinarith [norm_nonneg (T (ps P) 0)]
