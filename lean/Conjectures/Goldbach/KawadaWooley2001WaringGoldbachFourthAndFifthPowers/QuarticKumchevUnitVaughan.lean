import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.VaughanBlocks

namespace KawadaWooley.QuarticKumchev
open Finset ArithmeticFunction Vaughan
open scoped Classical
noncomputable section

/-- A factorized interval sum in which each argument runs over units
modulo q. The weight w is an arbitrary function of their product. -/
def unitBlock (q A B : ℕ) (a b : ℕ → ℝ) (w : ℕ → ℂ) :=
  ∑ m ∈ (Ioc 0 B).filter (fun m => m.Coprime q), ∑ n ∈ (Ioc (A/m) (B/m)).filter (fun n => n.Coprime q),
    (a m:ℂ)*(b n:ℂ)*w (m*n)

private theorem unit_antidiagonal (q A B : ℕ) (a b : ℕ → ℝ) (w : ℕ → ℂ) :
    ∑ n ∈ (Ioc A B).filter (fun n => n.Coprime q),((∑ d ∈ n.divisorsAntidiagonal,a d.1*b d.2:ℝ):ℂ)*w n =
      unitBlock q A B a b w := by
  let f (m n : ℕ) := if (m*n).Coprime q then (a m:ℂ)*(b n:ℂ)*w (m*n) else 0
  calc
    _ = ∑ n ∈ Ioc A B,∑ d ∈ n.divisorsAntidiagonal,f d.1 d.2 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      have hh (d : ℕ×ℕ) (hd : d∈n.divisorsAntidiagonal) : f d.1 d.2 =
          if n.Coprime q then (a d.1:ℂ)*(b d.2:ℂ)*w n else 0 := by
        dsimp only [f];rw [(Nat.mem_divisorsAntidiagonal.mp hd).1]
      rw [sum_congr rfl hh]
      by_cases h : n.Coprime q <;> simp [h,sum_mul]
    _ = unitBlock q A B a b w := by
      rw [hyperbola_slices]
      dsimp only [unitBlock,f]
      rw [sum_filter]
      apply sum_congr rfl
      intro m _
      rw [sum_filter]
      simp only [Nat.coprime_mul_iff_left]
      by_cases h : m.Coprime q
      · rw [if_pos h]
        apply sum_congr rfl
        intro n _
        by_cases hn : n.Coprime q
        · rw [if_pos ⟨h,hn⟩,if_pos hn]
        · rw [if_neg (fun hmn => hn hmn.2),if_neg hn]
      · rw [if_neg h]
        apply sum_eq_zero
        intro n _
        rw [if_neg (fun hmn => h hmn.1)]

/-- Vaughan's identity with the restriction (n,q)=1 carried from the original
Λ sum into every individual row and column. -/
theorem unit_vaughan (q U V A B : ℕ) (hU : U≤A) (hV : 1≤V) (w : ℕ → ℂ) :
    ∑ n ∈ (Ioc A B).filter (fun n => n.Coprime q),(vonMangoldt n:ℂ)*w n =
      unitBlock q A B (smallMu V) (fun n => Real.log n) w -
      unitBlock q A B (lambdaZero U V) (fun _ => 1) w -
      unitBlock q A B (fun m => if V< m then lambdaOne V m else 0)
        (fun n => if U<n then vonMangoldt n else 0) w := by
  rw [←unit_antidiagonal,←unit_antidiagonal,←unit_antidiagonal,←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  rw [decomposition U V n (hU.trans_lt (mem_Ioc.mp (mem_filter.mp hn).1).1) hV]
  have h₂ : typeTwo U V n = ∑ d ∈ n.divisorsAntidiagonal,lambdaZero U V d.1*1 := by
    simp only [mul_one]
    rw [Nat.sum_divisorsAntidiagonal (fun m _ => lambdaZero U V m)]
    rfl
  have h₃ : typeThree U V n=∑ d ∈ n.divisorsAntidiagonal,
      (if V<d.1 then lambdaOne V d.1 else 0)*(if U<d.2 then vonMangoldt d.2 else 0) := by
    apply sum_congr rfl
    intro d _
    split_ifs <;> simp_all
  rw [h₂,h₃]
  simp only [typeOne,←smallMu_eq,Complex.ofReal_sub,sub_mul]

/-- All non-unit von Mangoldt mass in a range starting beyond q is supported
on proper prime powers, so the usual Chebyshev error controls it uniformly. -/
theorem nonunit_mangoldt_error (q A b B : ℕ) (hq : 0<q) (hqA : q≤A) (hB : 1≤B) (hb : b≤B)
    (w : ℕ → ℂ) (hw : ∀ n ∈ Ioc A b,‖w n‖≤1) :
    ‖(∑ n ∈ Ioc A b,(vonMangoldt n:ℂ)*w n) -
       ∑ n ∈ (Ioc A b).filter (fun n => n.Coprime q),(vonMangoldt n:ℂ)*w n‖ ≤
      2*Real.sqrt B*Real.log B := by
  rw [←sum_filter_add_sum_filter_not (Ioc A b) (fun n => n.Coprime q) (fun n => (vonMangoldt n:ℂ)*w n),add_sub_cancel_left]
  let D := (Ioc A b).filter (fun n => ¬n.Coprime q)
  have hsub : D⊆(Ioc 0 B).filter (fun n => ¬n.Prime) := by
    intro n hn
    obtain ⟨hn,hnc⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le A).trans_lt hl,hu.trans hb⟩,?_⟩
    intro hp
    exact hnc (hp.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt (hqA.trans_lt hl)) (Nat.le_of_dvd hq hd)))
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ D,vonMangoldt n := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_of_le_one_right vonMangoldt_nonneg (hw n (mem_filter.mp hn).1)
    _ ≤ ∑ n ∈ (Ioc 0 B).filter (fun n => ¬n.Prime),vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    _ = Chebyshev.psi B-Chebyshev.theta B := by simp only [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hB)

end
end KawadaWooley.QuarticKumchev
