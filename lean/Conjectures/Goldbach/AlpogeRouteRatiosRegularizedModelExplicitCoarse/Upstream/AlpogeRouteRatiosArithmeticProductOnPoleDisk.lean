import Mathlib

/- Adapted from Goldbach-Proofs/goldbach-proofs, revision e2cca9593b78168ebcf790f9d0c976cf1b43b1fe,
lean/Conjectures/Goldbach/AlpogeRouteRatiosArithmeticProductOnPoleDisk.lean, git blob 4315176f2c2c999de840c10c8918846e59e5d784.
Original declarations: local_bound, cutoff, tail, assemble_product, A, bound, Conjectures.Goldbach.AlpogeRouteRatiosArithmeticProductOnPoleDisk. -/


open Set Filter MeasureTheory
namespace RegularizedModelCoarseSource.PoleDiskProduct

private theorem local_bound {x y z : ℂ} {P : ℝ} (hP : 0 ≤ P) (hsmall : P ≤ 3/5)
    (hx : ‖x‖ ≤ P) (hy : ‖y‖ ≤ P) (hz : ‖z‖ ≤ P) :
    ‖(1-z)*(1-x-y+z)/((1-x)*(1-y))-1‖ ≤ 25*P^2 := by
  have low (w : ℂ) (hw : ‖w‖ ≤ P) : 2/5 ≤ ‖1-w‖ := by
    have hh := norm_sub_norm_le (1:ℂ) w
    rw [norm_one] at hh
    linarith
  have hd := mul_le_mul (low x hx) (low y hy) (by norm_num) (norm_nonneg _)
  have hden : (1-x)*(1-y) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_mul]
    nlinarith only [hd]
  have hform : (1-z)*(1-x-y+z)/((1-x)*(1-y))-1 =
      -((x-z)*(y-z))/((1-x)*(1-y)) := by
    apply (eq_div_iff hden).2
    rw [sub_mul, div_mul_cancel₀ _ hden, one_mul]
    ring
  rw [hform,norm_div,norm_neg,norm_mul,norm_mul]
  apply (div_le_iff₀ (by nlinarith only [hd])).2
  have hh := mul_le_mul ((norm_sub_le x z).trans (add_le_add hx hz))
    ((norm_sub_le y z).trans (add_le_add hy hz)) (norm_nonneg _) (add_nonneg hP hP)
  have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ 25*P^2 by positivity)
  nlinarith only [hh,h]

private theorem cutoff {p : ℕ} (hp : p.Prime) {v : ℝ} (hv : 3/4 ≤ v) :
    (p:ℝ)^(-v) ≤ 3/5 := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc
    _ ≤ (2:ℝ)^(-v) := Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)
    _ ≤ (2:ℝ)^(-(3/4:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ _ := by
      rw [show -(3/4:ℝ) = (-3)*(4:ℝ)⁻¹ by norm_num,Real.rpow_mul (by norm_num)]
      apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by norm_num) (by norm_num)).2
      norm_num

/- Sum-integral comparison as in AlpogeRoutePostGrhAnchoredLogDerivative.lean, tail_rpow at e0987a60. -/
private theorem tail {p : ℝ} (hp : p < -1) :
    (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ p) ≤ 1 / (-p - 1) := by
  have hanti : AntitoneOn (fun t : ℝ => t ^ p) (Ici (1 : ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (by linarith [show 1 ≤ a from ha]) hab (by linarith)
  have h := AntitoneOn.tsum_comp_add_le_integral 1 hanti
    (integrableOn_Ioi_rpow_of_lt hp zero_lt_one) (fun t ht => Real.rpow_nonneg (by linarith [show 1<t from ht]) _)
  rw [Nat.cast_one,integral_Ioi_rpow_of_lt hp zero_lt_one,Real.one_rpow] at h
  rw [show -p-1=-(p+1) by ring,div_neg,← neg_div]
  exact h

private theorem assemble_product (A : ℕ → ℂ) {p : ℝ} (hp : p < -1)
    (hzero : A 0 = 1) (hone : A 1 = 1)
    (hlocal : ∀ n : ℕ, 2 ≤ n → ‖A n-1‖ ≤ 25*(n:ℝ)^p) :
    Summable (fun n : ℕ => ‖A n-1‖) ∧ ‖∏' n, A n‖ ≤ Real.exp (25/(-p-1)) := by
  let err := fun n : ℕ => ‖A n-1‖
  let b := fun n : ℕ => ((n+2:ℕ):ℝ)^p
  have hb : Summable b := (summable_nat_add_iff 2).2 (Real.summable_nat_rpow.mpr hp)
  have he (n : ℕ) : err (n+2) ≤ 25 * b n := hlocal (n+2) (by omega)
  have hs' : Summable (fun n : ℕ => err (n+2)) := (hb.mul_left 25).of_nonneg_of_le (fun n => norm_nonneg _) he
  have hs := (summable_nat_add_iff 2).1 hs'
  have hmass : ∑' n, err n ≤ 25/(-p-1) := by
    rw [← hs.sum_add_tsum_nat_add 2]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,err,hzero,hone,sub_self,norm_zero,zero_add]
    calc
      _ ≤ ∑' n, 25*b n := hs'.tsum_le_tsum he (hb.mul_left 25)
      _ = 25*∑' n, b n := tsum_mul_left
      _ ≤ _ := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (tail hp) (show (0:ℝ) ≤ 25 by norm_num)
  have hprod : Multipliable A := by
    convert multipliable_one_add_of_summable (f:=fun n => A n-1) hs using 1
    simp
  refine ⟨hs,le_of_tendsto hprod.hasProd.norm ?_⟩
  apply Filter.Eventually.of_forall
  intro S
  calc
    _ ≤ ∏ n ∈ S, Real.exp (err n) := by
      apply Finset.prod_le_prod₀ (fun n _ => norm_nonneg _)
      intro n _
      have ht := norm_add_le (A n-1) (1:ℂ)
      rw [sub_add_cancel,norm_one] at ht
      exact ht.trans (Real.add_one_le_exp _)
    _ = Real.exp (∑ n ∈ S, err n) := (Real.exp_sum ..).symm
    _ ≤ _ := Real.exp_le_exp.mpr ((hs.sum_le_tsum S (fun n _ => norm_nonneg _)).trans hmass)

noncomputable def A (q p : ℕ) (a b c d : ℂ) :=
  if p.Prime ∧ ¬ p ∣ q then
    ((1-(p : ℂ)^(-c-d))*(1-(p : ℂ)^(-a-d)-(p : ℂ)^(-b-c)+(p : ℂ)^(-c-d)))/
    ((1-(p : ℂ)^(-a-d))*(1-(p : ℂ)^(-b-c))) else 1

theorem bound (q : ℕ) (a b c d : ℂ) {v : ℝ} (hv : 3/4 ≤ v)
    (had : v ≤ a.re+d.re) (hbc : v ≤ b.re+c.re) (hcd : v ≤ c.re+d.re) :
    Summable (fun p : ℕ => ‖A q p a b c d-1‖) ∧
      ‖∏' p : ℕ, A q p a b c d‖ ≤ Real.exp (25/(-(-2*v)-1)) := by
  apply assemble_product (fun p => A q p a b c d) (by linarith) (by simp [A,Nat.not_prime_zero]) (by simp [A,Nat.not_prime_one])
  intro p hp2
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 := zero_lt_one.trans_le hp
  by_cases h : p.Prime ∧ ¬p ∣ q
  · rw [A,if_pos h]
    have hn (u w : ℂ) (hu : v ≤ u.re+w.re) : ‖(p:ℂ)^(-u-w)‖ ≤ (p:ℝ)^(-v) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0,Complex.sub_re,Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)
    apply (local_bound (Real.rpow_nonneg hp0.le _) (cutoff h.1 hv) (hn a d had) (hn b c hbc) (hn c d hcd)).trans_eq
    rw [sq,← Real.rpow_add hp0,show -v+-v = -2*v by ring]
  · simp only [A,if_neg h,sub_self,norm_zero]
    positivity
end RegularizedModelCoarseSource.PoleDiskProduct

theorem RegularizedModelCoarseSource.AlpogeRouteRatiosArithmeticProductOnPoleDisk : (by
  classical
  exact
    let A := fun (q p : ℕ) (a b c d : ℂ) =>
      if p.Prime ∧ ¬ p ∣ q then
        ((1-(p : ℂ)^(-c-d))*(1-(p : ℂ)^(-a-d)-(p : ℂ)^(-b-c)+(p : ℂ)^(-c-d)))/
          ((1-(p : ℂ)^(-a-d))*(1-(p : ℂ)^(-b-c)))
      else 1
    ∀ (q : ℕ) (a b c d : ℂ), 1/4 ≤ a.re → 1/4 ≤ b.re → 1/2 ≤ c.re → 1/2 ≤ d.re →
      Summable (fun p : ℕ => ‖A q p a b c d-1‖) ∧
      ‖∏' p : ℕ, A q p a b c d‖ ≤ Real.exp 50) := by
  intro A q a b c d ha hb hc hd
  have h := RegularizedModelCoarseSource.PoleDiskProduct.bound q a b c d (v:=(3/4:ℝ)) (by norm_num) (by linarith) (by linarith) (by linarith)
  have he : (25:ℝ)/(-(-2*(3/4:ℝ))-1) = 50 := by norm_num
  rw [he] at h
  exact h
