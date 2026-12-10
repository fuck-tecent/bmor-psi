import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology Moebius zeta
namespace CoprimeSquare1849
private noncomputable def m (n : ℕ) : ℝ := (μ n : ℤ)
private noncomputable def u (n : ℕ) : ℝ := m n / (n:ℝ)^2
private lemma mBound (n) : |m n| ≤ 1 := by
  unfold m
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))
private lemma series : HasSum u (6/Real.pi^2) := by
  have h : 1 < (2:ℂ).re := by norm_num
  have hm := (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h).LSeriesHasSum
  have he := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius h
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta h,riemannZeta_two] at he
  have hc : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have val : LSeries (fun n => (μ n:ℂ)) 2 = 6/(Real.pi:ℂ)^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hc)).mpr
    linear_combination (6:ℂ)*he
  rw [val] at hm
  apply Complex.hasSum_ofReal.mp
  push_cast
  refine HasSum.congr_fun hm (fun n => ?_)
  rw [LSeries.term_of_ne_zero' (by norm_num : (2:ℂ)≠0)]
  simp [u,m,Complex.cpow_two]
private lemma count (N : ℕ) [DecidablePred (fun p:ℕ×ℕ => Nat.Coprime p.1 p.2)] :
    ((((Icc 1 N ×ˢ Icc 1 N).filter (fun p:ℕ×ℕ => Nat.Coprime p.1 p.2)).card : ℝ)) =
    ∑ d ∈ Icc 1 N,m d*((N/d:ℕ):ℝ)^2 := by
  classical
  let J := Icc 1 N
  let P := J ×ˢ J
  have sumDiv (g : ℕ) : (∑ d ∈ g.divisors,m d) = if g=1 then 1 else 0 := by
    have id := congrArg (fun f : ArithmeticFunction ℤ => f g) ArithmeticFunction.moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at id
    dsimp only [m]
    split_ifs at id ⊢ with hg <;> exact_mod_cast id
  have ind (p : ℕ×ℕ) (hp : p ∈ P) :
      (if Nat.Coprime p.1 p.2 then (1:ℝ) else 0) =
        ∑ d ∈ J,if d ∣ p.1 ∧ d ∣ p.2 then m d else 0 := by
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have hx' := mem_Icc.mp hx
    have hg : 0 < p.1.gcd p.2 := Nat.gcd_pos_of_pos_left _ hx'.1
    have eq : J.filter (fun d => d ∣ p.1 ∧ d ∣ p.2) = (p.1.gcd p.2).divisors := by
      ext d
      constructor
      · intro hd
        exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2,hg.ne'⟩
      · intro hd
        have h1 := (Nat.mem_divisors.mp hd).1
        have hx := h1.trans (Nat.gcd_dvd_left ..)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd hx'.1 hx).trans hx'.2⟩,
          hx,h1.trans (Nat.gcd_dvd_right ..)⟩
    rw [←sum_filter,eq,sumDiv]
    all_goals by_cases h : p.1.gcd p.2=1 <;> simp [Nat.Coprime,h]
  have mults (d : ℕ) : (J.filter (d ∣ ·)).card=N/d := by
    have eq : J = Ioc 0 N := by ext x; simp [J,Nat.lt_iff_add_one_le]
    rw [eq,Nat.Ioc_filter_dvd_card_eq_div]
  have per (d : ℕ) : (∑ p ∈ P,if d ∣ p.1 ∧ d ∣ p.2 then m d else 0) = m d*((N/d:ℕ):ℝ)^2 := by
    have eq : P.filter (fun p => d ∣ p.1 ∧ d ∣ p.2) = J.filter (d ∣ ·) ×ˢ J.filter (d ∣ ·) := by
      ext p
      simp [P,and_assoc,and_left_comm,and_comm]
    rw [←sum_filter,eq,sum_const,nsmul_eq_mul,card_product,mults]
    push_cast
    ring
  calc
    _ = ∑ p ∈ P, if Nat.Coprime p.1 p.2 then (1:ℝ) else 0 := by rw [←sum_filter]; simp [P,J]
    _ = _ := sum_congr rfl ind
    _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun d _ => per d)
private noncomputable def S (N : ℕ) := ∑ d ∈ range (N+1),u d
private lemma near (N : ℕ) :
    |(∑ d ∈ Icc 1 N,m d*((N/d:ℕ):ℝ)^2) - (N:ℝ)^2*S N| ≤
    2*(N:ℝ)*(1+Real.log N) := by
  classical
  have se : S N = ∑ d ∈ Icc 1 N,u d := by
    symm
    apply sum_subset (show Icc 1 N ⊆ range (N+1) from fun d hd => mem_range.mpr (by have := (mem_Icc.mp hd).2; omega))
    intro d hd h
    have : d=0 := by simp only [mem_Icc,mem_range] at hd h; omega
    simp [this,u]
  rw [se,mul_sum,←sum_sub_distrib]
  have each (d : ℕ) : |m d*((N/d:ℕ):ℝ)^2 - (N:ℝ)^2*u d| ≤ (2*(N:ℝ))*(d:ℝ)⁻¹ := by
    let t := (N:ℝ)/d
    let b := ((N/d:ℕ):ℝ)
    have eq : ⌊t⌋₊ = N/d := by rw [Nat.floor_div_natCast,Nat.floor_natCast]
    have h1 : b ≤ t := by simpa only [eq,b] using (Nat.floor_le (show 0≤t by dsimp only [t]; positivity))
    have h2 : t ≤ b+1 := by simpa only [b,eq] using (Nat.lt_floor_add_one t).le
    have hb : 0 ≤ b := Nat.cast_nonneg _
    have err : t^2-b^2 ≤ 2*t := by nlinarith only [mul_le_mul_of_nonneg_right (show t-b ≤ 1 by linarith) (show 0≤t+b by linarith),h1]
    have id : m d*((N/d:ℕ):ℝ)^2-(N:ℝ)^2*u d = m d*(b^2-t^2) := by dsimp only [b,t,u]; ring
    rw [id,abs_mul,abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hb h1 2))]
    calc
      _ ≤ 1 * -(b^2-t^2) := mul_le_mul_of_nonneg_right (mBound d) (by nlinarith [pow_le_pow_left₀ hb h1 2])
      _ ≤ 2*t := by linarith
      _ = _ := by dsimp only [t]; ring
  calc
    _ ≤ ∑ d ∈ Icc 1 N,|m d*((N/d:ℕ):ℝ)^2-(N:ℝ)^2*u d| := abs_sum_le_sum_abs ..
    _ ≤ ∑ d ∈ Icc 1 N,(2*(N:ℝ))*(d:ℝ)⁻¹ := sum_le_sum (fun d _ => each d)
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (by simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log N) (by positivity)
private lemma tailBound (N : ℕ) (hN : 0<N) : |6/Real.pi^2-S N| ≤ 1/(N:ℝ) := by
  have step (k : ℕ) (hk : 0<k) : |u (k+1)| ≤ 1/(k:ℝ)-1/((k:ℝ)+1) := by
    have hp : 0 < (k:ℝ) := by exact_mod_cast hk
    rw [u,abs_div,abs_of_nonneg (sq_nonneg ((↑(k+1:ℕ)):ℝ))]
    push_cast
    calc
      _ ≤ 1/((k:ℝ)+1)^2 := div_le_div_of_nonneg_right (mBound _) (sq_nonneg _)
      _ ≤ _ := by field_simp; nlinarith
  have finite (K : ℕ) (hK : N ≤ K) : |S K-S N| ≤ 1/(N:ℝ)-1/(K:ℝ) := by
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have eq : S (k+1)-S N = (S k-S N)+u (k+1) := by simp [S,sum_range_succ (n:=k+1)]; ring
      rw [eq]
      push_cast
      exact (abs_add_le ..).trans ((add_le_add ih (step k (hN.trans_le hk))).trans_eq (by ring))
  have lim : Tendsto S atTop (𝓝 (6/Real.pi^2)) := series.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto (lim.sub_const (S N)).abs
  filter_upwards [eventually_ge_atTop N] with k hk
  exact (finite k hk).trans (sub_le_self _ (by positivity))
end CoprimeSquare1849
open CoprimeSquare1849
theorem Conjectures.Goldbach.Dirichlet1849CoprimePairsDensitySixOverPiSquared : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ N : ℕ, 2 ≤ N →
    |((((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
        (fun p : ℕ × ℕ => Nat.Coprime p.1 p.2)).card : ℝ) -
      (6 / ((Real.pi) ^ 2)) * ((N : ℝ) ^ 2))| ≤
      C * (N : ℝ) * Real.log (N : ℝ)) := by
  refine ⟨2+3/Real.log 2,by have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity,?_⟩
  intro N hN
  have hp : 0<N := lt_of_lt_of_le (Nat.zero_lt_succ 1) hN
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hab := Real.log_le_log (by norm_num : 0 < (2:ℝ)) hn
  have h3 : 3 ≤ 3/Real.log 2 * Real.log N := by
    calc
      (3:ℝ) = 3/Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hl.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hab (by positivity)
  rw [count]
  let U := ∑ d ∈ Icc 1 N,m d*((N/d:ℕ):ℝ)^2
  have htail := tailBound N hp
  have id : U - (6/Real.pi^2)*(N:ℝ)^2 = (U-(N:ℝ)^2*S N) + (N:ℝ)^2*(S N-6/Real.pi^2) := by ring
  change |U-_| ≤ _
  rw [id]
  calc
    _ ≤ _ := abs_add_le .. 
    _ ≤ 2*(N:ℝ)*(1+Real.log N)+(N:ℝ)^2*(1/(N:ℝ)) := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (N:ℝ)),abs_sub_comm (S N)]
      exact add_le_add (near N) (mul_le_mul_of_nonneg_left htail (sq_nonneg _))
    _ ≤ _ := by
      have hz : (N:ℝ) ≠ 0 := by positivity
      have hc : (N:ℝ)^2*(1/(N:ℝ)) = (N:ℝ) := by field_simp
      rw [hc]
      nlinarith only [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg N)]

