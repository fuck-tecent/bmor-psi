import Conjectures.TriangleLogSaving.SF9.Counting

noncomputable section
open Finset ArithmeticFunction
namespace SquareWindow

lemma square_part {n : ℕ} (hn : 0 < n) :
    ∃ g : ℕ, 0 < g ∧ (∀ d, d^2 ∣ n ↔ d ∣ g) ∧ (Squarefree n ↔ g = 1) := by
  let f := Finsupp.mapRange (fun a : ℕ => a/2) (by rfl) n.factorization
  let g := f.prod (fun p e => p^e)
  have hf (p : ℕ) (hp : p ∈ f.support) : p.Prime := by
    have h : p ∈ n.factorization.support := Finsupp.support_mapRange hp
    exact Nat.prime_of_mem_primeFactors (by simpa using h)
  have hg : 0 < g := Finset.prod_pos (fun p hp => pow_pos (hf p hp).pos _)
  have hgf : g.factorization = f := Nat.factorization_prod_pow_eq_self hf
  have h (d : ℕ) : d^2 ∣ n ↔ d ∣ g := by
    by_cases hd : d = 0
    · simp [hd,hg.ne',hn.ne']
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hd) hn.ne',
      ← Nat.factorization_le_iff_dvd hd hg.ne', Nat.factorization_pow,hgf,
      Finsupp.le_def,Finsupp.le_def]
    apply forall_congr'
    intro p
    unfold f
    rw [Finsupp.mapRange_apply,Finsupp.smul_apply,smul_eq_mul]
    omega
  refine ⟨g,hg,h,?_⟩
  constructor
  · intro hs
    exact Nat.isUnit_iff.mp (hs g (by rw [← sq]; exact (h g).mpr (dvd_refl g)))
  · intro hg1 d hd
    rw [← sq] at hd
    rw [h,hg1,Nat.dvd_one] at hd
    exact Nat.isUnit_iff.mpr hd

lemma mu_square_sum {n N : ℕ} (hn : 0 < n) (hN : n ≤ N^2) :
    (moebius n:ℝ)^2 =
      ∑ d ∈ Icc 1 N, muR d * (if d^2 ∣ n then (1:ℝ) else 0) := by
  classical
  obtain ⟨g,hg,h,he⟩ := square_part hn
  have ht : {d ∈ Icc 1 N | d^2 ∣ n} = g.divisors := by
    ext d
    rw [mem_filter,mem_Icc,Nat.mem_divisors,h]
    refine ⟨fun hm => ⟨hm.2,hg.ne'⟩,fun hm => ⟨⟨Nat.pos_of_dvd_of_pos hm.1 hg,?_⟩,hm.1⟩⟩
    have hd := (Nat.le_of_dvd hn ((h d).mpr hm.1)).trans hN
    nlinarith
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,ht,muR]
  rw [← Int.cast_sum,← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply,← Int.cast_pow,
    moebius_sq]
  simp only [he]

lemma mass_multiples {H N : ℕ} {x : ℝ} (hx : 0 ≤ x) (hN : x+H ≤ (N:ℝ)^2) :
    Sf9C2.mass H x = ∑ d ∈ Icc 1 N, muR d * multiples (d^2) H ⌊x⌋₊ := by
  unfold Sf9C2.mass multiples
  rw [Nat.floor_add_natCast hx]
  simp_rw [mul_sum]
  rw [sum_comm (s := Icc 1 N)]
  apply sum_congr rfl
  intro n hn
  obtain ⟨hn₀,hn₁⟩ := mem_Ioc.mp hn
  apply mu_square_sum (Nat.zero_le _ |>.trans_lt hn₀)
  rw [← Nat.floor_add_natCast hx] at hn₁
  have h := (Nat.le_floor_iff (by positivity : 0 ≤ x+H)).mp hn₁
  exact_mod_cast h.trans hN

def den (d : ℕ) := muR d / (d:ℝ)^2

lemma split_mass {H N D : ℕ} {x : ℝ} (hx : 0 ≤ x) (hN : x+H ≤ (N:ℝ)^2)
    (hDN : D ≤ N) :
    err H x = (∑ d ∈ Icc 1 D, centered d H ⌊x⌋₊) +
      (∑ d ∈ Ioc D N, centered d H ⌊x⌋₊) +
      H * ((∑ d ∈ Icc 1 N, den d) - 6 / Real.pi^2) := by
  have hEq (k : ℕ) : Icc 1 k = Ioc 0 k := by ext; simp only [mem_Icc,mem_Ioc]; omega
  rw [err,mass_multiples hx hN,hEq D,
    sum_Ioc_consecutive (fun d => centered d H ⌊x⌋₊) (Nat.zero_le D) hDN,← hEq N]
  have hC : (∑ d ∈ Icc 1 N, centered d H ⌊x⌋₊) =
      (∑ d ∈ Icc 1 N, muR d * multiples (d^2) H ⌊x⌋₊) - H * ∑ d ∈ Icc 1 N, den d := by
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun d _ => by unfold centered den; ring
  rw [hC]
  ring


lemma den_bound (n : ℕ) : ‖den n‖ ≤ 1/(n:ℝ)^2 := by
  unfold den muR
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right (muAbs _) (sq_nonneg _)

lemma den_sum : HasSum den (6 / Real.pi^2) := by
  have h : Summable den := .of_norm_bounded hasSum_zeta_two.summable den_bound
  have h₁ : 1 < (2:ℂ).re := by norm_num
  have h₂ := LSeries_zeta_mul_Lseries_moebius h₁
  rw [LSeries_zeta_eq_riemannZeta h₁,riemannZeta_two] at h₂
  have h₃ : Complex.ofReal (∑' n, den n) = LSeries (fun n => (moebius n:ℂ)) 2 := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [LSeries.term_def,Complex.cpow_two]
    by_cases hn : n = 0
    · simp [hn,den]
    rw [ite_eq_right hn]
    unfold den muR
    push_cast
    rfl
  rw [← h₃] at h₂
  have ht : Real.pi^2 / 6 * ∑' n, den n = 1 := by exact_mod_cast h₂
  suffices hval : ∑' n, den n = 6 / Real.pi^2 by
    rw [← hval]
    exact h.hasSum
  rw [eq_div_iff (by positivity)]
  linarith

open Filter Topology

lemma den_tail (N : ℕ) :
    |(∑ d ∈ Icc 1 N, den d) - 6 / Real.pi^2| ≤ 2/((N:ℝ)+1) := by
  have ht : Tendsto (fun m => ∑ d ∈ Icc 1 m, den d) atTop (𝓝 (6/Real.pi^2)) := by
    have ha := den_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine ha.congr' (Eventually.of_forall (fun m => ?_))
    change ∑ i ∈ range (m+1), den i = _
    rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < m+1))]
    rw [show den 0 = 0 by simp [den],zero_add]
    apply sum_congr _ fun _ _ => rfl
    ext
    simp only [mem_erase, mem_range,mem_Icc]
    omega
  apply le_of_tendsto ((tendsto_const_nhds (x := ∑ d ∈ Icc 1 N, den d)).sub ht).abs
  filter_upwards [eventually_ge_atTop N] with m hm
  have hid (k : ℕ) : Icc 1 k = Ioc 0 k := by ext; simp only [mem_Icc,mem_Ioc]; omega
  change |(∑ d ∈ Icc 1 N, den d) - (∑ d ∈ Icc 1 m, den d)| ≤ _
  rw [hid m, hid N, ← sum_Ioc_consecutive den (Nat.zero_le _) hm,
    sub_add_cancel_left,abs_neg,← Real.norm_eq_abs]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun d _ => den_bound d)).trans (recip_sq_tail N m))

end SquareWindow
end
