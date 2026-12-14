import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.ThreeLog
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev080

namespace TijdemanApproximation
open Real Finset Height

theorem exists_three_log_bound : ∃ K : ℝ, 1 ≤ K ∧ ThreeLogBound K := by
  let k₀ := exp 1 / 2 * (3:ℝ)^(4.5:ℝ) * (30:ℝ)^6
  have h₀ : 0 ≤ k₀ := by dsimp [k₀]; positivity
  refine ⟨k₀ + 1, by linarith, ?_⟩
  intro a b c i j k B ha hb hc hi hj hk hB hne
  let v : Fin 3 → ℚ := ![a,b,c]
  let t : Fin 3 → ℤ := ![i,j,k]
  have hv : ∀ l, v l ≠ 0 := by intro l; fin_cases l <;> assumption
  have hsize : ∀ l, (t l).natAbs ≤ B := by intro l; fin_cases l <;> assumption
  have hprod : ∏ l, v l ^ t l = a^i*b^j*c^k := by
    simp [v,t,Fin.prod_univ_three, mul_assoc]
  have hN : (univ.sup (fun l => (t l).natAbs)) ≤ B := Finset.sup_le (fun l _ => hsize l)
  let b₀ : ℝ := max 1 ((univ.sup (fun l => (t l).natAbs) : ℕ) : ℝ)
  have hb₀ : 1 ≤ b₀ := le_max_left _ _
  have hbb : b₀ ≤ (B:ℝ) := max_le (by exact_mod_cast hB) (by exact_mod_cast hN)
  have hBpos : (0:ℝ) < B := by exact_mod_cast hB
  let P := logHeightCutoff a * logHeightCutoff b * logHeightCutoff c
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC : Matveev.Crat v = k₀*P := by
    simp [Matveev.Crat,v,k₀,P,logHeightCutoff,Fin.prod_univ_three,mul_assoc]
  have hh := Matveev.matveev_rat' v hv t (by rwa [hprod])
  rw [hprod] at hh
  change (exp 1 * b₀)^(-(Matveev.Crat v+1)) ≤ _ at hh
  have hbase : 0 < exp 1 * b₀ := mul_pos (exp_pos _) (by linarith)
  have hlog := log_le_log (rpow_pos_of_pos hbase _) hh
  rw [log_rpow hbase, log_mul (exp_pos _).ne' (by linarith), log_exp, hC] at hlog
  have hCmp : 0 ≤ k₀*P+1 := by nlinarith only [h₀,hP,mul_nonneg h₀ (by linarith : 0 ≤ P)]
  have hlogB := log_le_log (by linarith : 0 < b₀) hbb
  have hB1 : 0 ≤ 1+log (B:ℝ) := by linarith [log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast hB)]
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add_left hlogB 1) hCmp
  have h₂ := mul_le_mul_of_nonneg_right (show k₀*P+1 ≤ (k₀+1)*P by linarith) hB1
  change -log _ ≤ _
  dsimp [P] at h₁ h₂ hlog
  linarith only [h₁,h₂,hlog]

end TijdemanApproximation
