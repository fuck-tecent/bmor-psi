import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.TwistAbel
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.LinnikK3ThreePowersGrhEhTwistedPrefix
import Main

open Finset GoldbachProgression ArithmeticFunction
noncomputable section
namespace GoldbachPowers113.Twist

def θterm {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n.Prime then (Real.log (n:ℝ):ℂ)*χ (n:ZMod q) else 0

/-- Prime-weighted initial sum with a uniform bound for every nonprincipal character. -/
theorem theta_prefix :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b n : ℕ),
      χ ≠ 1 → 3 ≤ n → n ≤ b+1 →
      ‖∑ m ∈ range n, θterm χ m‖ ≤ C*Real.sqrt b*(Real.log (2*(q:ℝ)*b))^2 := by
  classical
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside.LinnikK3Outside.twistedPrefix LFunction_eq_zero_re
  refine ⟨C+2,by linarith,?_⟩
  intro q _ χ b n hχ hn hnb
  have h2 : 2 ≤ n-1 := by omega
  have hb : n-1 ≤ b := by omega
  have hx : (2:ℝ) ≤ (n-1:ℕ) := by exact_mod_cast h2
  have hr : ((n-1:ℕ):ℝ) ≤ b := by exact_mod_cast hb
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  let L := Real.log (2*(q:ℝ)*b)
  have hsz : ((n-1:ℕ):ℝ) ≤ 2*(q:ℝ)*b := by nlinarith only [hr,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg b : (0:ℝ) ≤ b)]
  have hL : 1 ≤ L := by
    have harg : (4:ℝ) ≤ 2*(q:ℝ)*b := by nlinarith only [hx,hr,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg b : (0:ℝ) ≤ b)]
    calc (1:ℝ) ≤ Real.log 4 := by rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
         _ ≤ L := Real.log_le_log (by norm_num) harg
  have hlg := Real.log_le_log (by linarith : (0:ℝ) < (n-1:ℕ)) hsz
  have hlg' : Real.log (2*(q:ℝ)*(n-1:ℕ)) ≤ L := Real.log_le_log (by positivity) (by gcongr)
  have hlog0 : 0 ≤ Real.log (2*(q:ℝ)*(n-1:ℕ)) := Real.log_nonneg (by nlinarith [mul_le_mul_of_nonneg_right hq (show (0:ℝ) ≤ (n-1:ℕ) by positivity)])
  have hs := h q χ (n-1) h2
  simp only [principalMainTerm,hχ,ite_false,sub_zero] at hs
  have hdiff : ‖(∑ m ∈ range n, θterm χ m)-twistedVonMangoldt χ (n-1)‖ ≤
        2*Real.sqrt (n-1:ℕ)*Real.log (n-1:ℕ) := by
    rw [twistedVonMangoldt,show n-1+1=n by omega,← sum_sub_distrib]
    apply (norm_sum_le ..).trans
    let Err := fun m : ℕ => if m.Prime then (0:ℝ) else vonMangoldt m
    have hterm : ∀ m, ‖θterm χ m-χ (m:ZMod q)*(vonMangoldt m:ℂ)‖ ≤ Err m := by
      intro m; by_cases hp : m.Prime
      · simp [θterm,Err,hp,vonMangoldt_apply_prime hp,mul_comm]
      · simp only [θterm,Err,hp,ite_false,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg vonMangoldt_nonneg]
        exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)
    apply (sum_le_sum fun m _ => hterm m).trans
    have hea := Chebyshev.psi_sub_theta_eq_sum_not_prime ((n-1:ℕ):ℝ)
    rw [Nat.floor_natCast] at hea
    have hmass := Chebyshev.psi_sub_theta_le (x:=((n-1:ℕ):ℝ)) (by linarith)
    rw [hea] at hmass
    have hd : range n = insert 0 (Ioc 0 (n-1)) := by ext i; simp; omega
    rw [hd,sum_insert (by simp)]
    simp only [Err,Nat.not_prime_zero,↓reduceIte,ArithmeticFunction.map_zero,zero_add]
    simp_rw [← ite_not (Nat.Prime _) (vonMangoldt _) 0]
    rw [← sum_filter]
    exact hmass
  have hi : ‖∑ m ∈ range n, θterm χ m‖ ≤
      2*Real.sqrt (n-1:ℕ)*Real.log (n-1:ℕ)+C*Real.sqrt (n-1:ℕ)*(Real.log (2*(q:ℝ)*(n-1:ℕ)))^2 := by
    have htri := norm_add_le ((∑ m ∈ range n, θterm χ m)-twistedVonMangoldt χ (n-1)) (twistedVonMangoldt χ (n-1))
    rw [sub_add_cancel] at htri
    exact htri.trans (add_le_add hdiff hs)
  have hL2 : L ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
  have hsr := Real.sqrt_le_sqrt hr
  calc _ ≤ 2*Real.sqrt (n-1:ℕ)*Real.log (n-1:ℕ) + C*Real.sqrt (n-1:ℕ)*(Real.log (2*(q:ℝ)*(n-1:ℕ)))^2 := hi
       _ ≤ 2*Real.sqrt b*L^2+C*Real.sqrt b*L^2 := by
         apply add_le_add
         · exact mul_le_mul (by gcongr) (hlg.trans hL2) (Real.log_natCast_nonneg _) (by positivity)
         · exact mul_le_mul (by gcongr) (pow_le_pow_left₀ hlog0 hlg' 2) (sq_nonneg _) (by positivity)
       _ = _ := by dsimp [L]; ring

private theorem cpow_phase {p : ℕ} (hp : 0 < p) (t : ℝ) :
    (p:ℂ)^(Complex.I*(t:ℂ)) = phase (t*Real.log p) := by
  have hpr : (0:ℝ) < p := by exact_mod_cast hp
  rw [phase,Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne' : (p:ℂ) ≠ 0)]
  have he : Complex.log (p:ℂ) = ((Real.log p:ℝ):ℂ) := by
    simpa using (Complex.ofReal_log hpr.le).symm
  rw [he,Complex.ofReal_mul]
  congr 1; ring

theorem prime_twist_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (a b : ℕ),
    χ ≠ 1 → 3 ≤ a → a ≤ b → 1 ≤ Real.log (a:ℝ) →
    ‖∑ p ∈ (Icc a b).filter Nat.Prime, χ (p:ZMod q)*(p:ℂ)^(Complex.I*(t:ℂ))‖ ≤
      (2+(|t|+1)*(Real.log b-Real.log a))*(C*Real.sqrt b*(Real.log (2*(q:ℝ)*b))^2) := by
  obtain ⟨C,hC,hpref⟩ := theta_prefix
  refine ⟨C,hC,?_⟩
  intro q _ χ t a b hχ ha hab hl
  have he := interval_abel t (θterm χ) _ hab hl (fun n hn hb => hpref χ b n hχ (ha.trans hn) hb)
  convert he using 2
  rw [sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hpr : p.Prime
  · have hp0 := hpr.pos
    have hlog : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    rw [cpow_phase hp0]
    simp only [hpr,ite_true,θterm,weight,Complex.ofReal_inv]
    have hnz : ((Real.log p:ℝ):ℂ) ≠ 0 := by exact_mod_cast hlog.ne'
    field_simp [hnz]
  · simp [hpr,θterm]

end GoldbachPowers113.Twist
