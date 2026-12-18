import Conjectures.TriangleLogSaving.Am114.PMass
namespace MEdge
open MeasureTheory Finset Real Filter
open scoped ArithmeticFunction.vonMangoldt Topology
noncomputable section

def shell (x : ℝ) (n : ℕ) (u : ℝ) :=
  (Set.Iic (x/n)).indicator (fun v : ℝ => 3*v^2*(Λ n)^2) u -
  (Set.Ici ((n:ℝ)/x)).indicator (fun _ => (Λ n)^2) u

def layers (x u : ℝ) := ∑ n ∈ band x, shell x n u

def radial (x : ℝ) (n : ℕ) := (min 1 (x/n))^3 - max (1-(n:ℝ)/x) 0

def heavy (x : ℝ) := ∑ n ∈ band x, radial x n * (Λ n)^2/x

theorem shell_int (x : ℝ) (n : ℕ) :
    IntegrableOn (shell x n) (Set.Ioc 0 1) := by
  have h1 : Continuous (fun v : ℝ => 3*v^2*(Λ n)^2) := by fun_prop
  have h2 : Continuous (fun _ : ℝ => (Λ n)^2) := continuous_const
  exact (h1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self |>.indicator
    measurableSet_Iic).sub (h2.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self |>.indicator
    measurableSet_Ici)

theorem shell_integral {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    (∫ u in Set.Ioc (0:ℝ) 1, shell x n u) = radial x n * (Λ n)^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn2 : 0 < (n:ℝ)/x := by positivity
  have h1 : Continuous (fun v : ℝ => 3*v^2*(Λ n)^2) := by fun_prop
  have h2 : Continuous (fun _ : ℝ => (Λ n)^2) := continuous_const
  have hs : Set.Ioc (0:ℝ) 1 ∩ Set.Ici ((n:ℝ)/x) = Set.Icc ((n:ℝ)/x) 1 := by
    ext u; simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Ici,Set.mem_Icc]; grind
  have htop : 0 ≤ min 1 (x/(n:ℝ)) := by positivity
  unfold shell
  rw [integral_sub
    ((h1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Iic)
    ((h2.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ici),
    setIntegral_indicator measurableSet_Iic, setIntegral_indicator measurableSet_Ici,
    Set.Ioc_inter_Iic, hs,
    ←intervalIntegral.integral_of_le htop, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, integral_pow, setIntegral_const,
    Real.volume_real_Icc,smul_eq_mul]
  unfold radial
  norm_num
  ring

theorem layers_int (x : ℝ) : IntegrableOn (layers x) (Set.Ioc 0 1) :=
  integrable_finsetSum _ (fun n _ => shell_int x n)

theorem layers_integral {x : ℝ} (hx : 0 < x) :
    (∫ u in Set.Ioc (0:ℝ) 1, layers x u/(x*log x)) = heavy x/log x := by
  unfold layers heavy
  rw [integral_div,integral_finsetSum _ (fun n _ => shell_int x n),sum_div,sum_div]
  apply sum_congr rfl
  intro n hn
  rw [shell_integral hx (mem_Icc.mp hn).1]
  ring

theorem band_filter {x y : ℝ} (hy : 0 ≤ y) :
    (band x).filter (fun n : ℕ => (n:ℝ) ≤ y) = Icc 1 ⌊min (x^2) y⌋₊ := by
  ext n
  have hm : 0 ≤ min (x^2) y := by positivity
  simp only [band,mem_filter, mem_Icc,Nat.le_floor_iff (sq_nonneg x), Nat.le_floor_iff hm,le_min_iff]
  tauto

theorem layers_eq {x u : ℝ} (hx : 1 ≤ x) (hu : u ∈ Set.Ioc (0:ℝ) 1) :
    layers x u = 3*u^2*mass (min (x^2) (x/u)) - mass (x*u) := by
  have hx0 : 0 < x := by linarith
  have hu0 := hu.1
  have hl : x*u ≤ x^2 := by nlinarith [hu.2]
  have hhi : (∑ n ∈ band x,
      (Set.Iic (x/n)).indicator (fun v => 3*v^2*(Λ n)^2) u) =
      3*u^2*mass (min (x^2) (x/u)) := by
    unfold mass
    rw [←band_filter (by positivity : 0 ≤ x/u),mul_sum,sum_filter]
    apply sum_congr rfl
    intro n hn
    have hn1 : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    have hh : u ≤ x/n ↔ (n:ℝ) ≤ x/u := by rw [le_div_iff₀ hn1,le_div_iff₀ hu0,mul_comm]
    simp [Set.indicator,hh]
  have hlo : (∑ n ∈ band x, (Set.Ici ((n:ℝ)/x)).indicator
      (fun _ => (Λ n)^2) u) = mass (x*u) := by
    unfold mass
    rw [←min_eq_right hl,←band_filter (by positivity : 0 ≤ x*u),sum_filter]
    apply sum_congr rfl
    intro n _
    have hh : (n:ℝ)/x ≤ u ↔ (n:ℝ) ≤ x*u := by rw [div_le_iff₀ hx0,mul_comm]
    simp [Set.indicator,hh]
  unfold layers shell
  rw [sum_sub_distrib,hhi,hlo]

end
end MEdge
