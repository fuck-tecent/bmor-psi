import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.BwSphereMeanSquare.Prime.EnergySieve
import Conjectures.Goldbach.BwSphereMeanSquare.Prime.Harmonic

namespace SpBWA.EnergyRam
open SpBW Finset GoldbachDensity ArithmeticFunction
open SpBWA.SieveFoundation
open CentralSelberg
open scoped ComplexConjugate
noncomputable section

def ram (d : ℤ) (q : ℕ) := ∑ a ∈ R q, e (-(d:ℝ) * ((a:ℝ)/q))

theorem alt (q : ℕ) (hq : 1 < q) :
    R q = (range q).filter (fun a => a.Coprime q) := by
  ext a
  simp only [R,mem_filter,mem_Icc,mem_range]
  by_cases ha : a.Coprime q
  · have h0 : a ≠ 0 := by rintro rfl; simp at ha; omega
    have h1 : a ≠ q := by rintro rfl; simp at ha; omega
    omega
  · simp [ha]

theorem ramNat (n q : ℕ) (hq : 0 < q) :
    ram n q = ∑ a ∈ (range q).filter (fun a => a.Coprime q), rationalPhase n q a := by
  by_cases h : q = 1
  · subst q
    have he : e (-(n:ℝ)) = 1 := by simpa using e_int (-(n:ℤ))
    simp [ram,R,rationalPhase,he]
  rw [ram,alt q (by omega)]
  apply sum_congr rfl
  intro a ha
  unfold e rationalPhase
  congr 1
  push_cast
  ring

theorem ramAbs (d : ℤ) (q : ℕ) : ‖ram d q‖ = ‖ram d.natAbs q‖ := by
  rcases le_total 0 d with h|h
  · rw [Int.natAbs_of_nonneg h]
  rw [show (d.natAbs:ℤ) = -d by omega]
  have he (x : ℝ) : conj (e x) = e (-x) := by
    simp [e,← Complex.exp_conj,map_ofNat]
  have ht : ram d q = conj (ram (-d) q) := by
    rw [ram,ram,map_sum]
    apply sum_congr rfl
    intro a _
    rw [he, Int.cast_neg,neg_neg,neg_mul]
  rw [ht,Complex.norm_conj]

def term (n p : ℕ) : ℝ := ‖(if p ∣ n then (p:ℂ) else 0)-1‖ / ((p:ℝ)-1)^2

theorem term_nonneg (n p : ℕ) : 0 ≤ term n p := by unfold term; positivity

theorem term_formula (d : ℤ) (q : ℕ) (hq : 0 < q) (hs : Squarefree q) :
    ‖((c q ^ 2 : ℝ):ℂ) * ram d q‖ = ∏ p ∈ q.primeFactors, term d.natAbs p := by
  have hm : (moebius q : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
  have hp := Nat.prod_primeFactors_of_squarefree hs
  have hϕ : (q.totient:ℝ) = ∏ p ∈ q.primeFactors, ((p:ℝ)-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, hp,Nat.div_self hq,one_mul,Nat.cast_prod]
    apply prod_congr rfl
    intro p hy
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hy).one_le, Nat.cast_one]
  have hr := squarefree_ramanujan_sum q.primeFactors (fun _ hy => Nat.prime_of_mem_primeFactors hy) d.natAbs
  rw [hp] at hr
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),ramAbs,ramNat _ _ hq,hr,
    norm_prod,c,div_pow,hm,hϕ]
  unfold term
  rw [prod_div_distrib,prod_pow]
  ring

def f (p : ℕ) := (4:ℝ) * (1 / (p:ℝ)^2)
def constRam := Real.exp (∑' p, f p)

theorem constRam_pos : 0 < constRam := Real.exp_pos _

theorem term_le (n p : ℕ) (hp : p.Prime) :
    1 + term n p ≤ (1 + f p) * loc n p := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have hp0 : 0 < (p:ℝ) := by linarith
  have hf : 0 ≤ f p := by unfold f; positivity
  by_cases hd : p ∣ n
  · have hterm : term n p = 1 / ((p:ℝ)-1) := by
      unfold term
      rw [ite_eq_left hd,show (p:ℂ)-1 = (((p:ℝ)-1 : ℝ):ℂ) by push_cast; rfl,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp1]
      field_simp
    rw [hterm]
    by_cases h : 2 < p
    · have h2 : 0 < (p:ℝ)-2 := sub_pos.mpr (by exact_mod_cast h)
      apply le_trans _ (le_mul_of_one_le_left (show 0 ≤ loc n p from zero_le_one.trans (factor_one_le n p)) (by linarith : 1 ≤ 1 + f p))
      rw [loc,ite_eq_left ⟨h,hd⟩]
      gcongr; linarith
    · have he : p = 2 := by have := hp.two_le; omega
      subst p
      norm_num [loc,f]
  · have ht : term n p ≤ f p := by
      simp only [term,ite_eq_right hd,zero_sub,norm_neg,norm_one,f,← mul_div_assoc]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hp2) (show 0 ≤ 3*(p:ℝ)-2 by linarith)]
    exact (add_le_add_right ht 1).trans (le_mul_of_one_le_right (by positivity) (factor_one_le n p))

theorem euler (n B : ℕ) (hn : 0 < n) :
    (∏ p ∈ B.primesLE, (1 + term n p)) ≤ constRam * singular n := by
  have hf : Summable f := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4
  have hf0 (p : ℕ) : 0 ≤ f p := by unfold f; positivity
  have h1 : (∏ p ∈ B.primesLE, (1 + f p)) ≤ constRam :=
    (Real.prod_one_add_le_exp_sum B.primesLE hf0).trans
      (Real.exp_le_exp.mpr (hf.sum_le_tsum _ (fun p _ => hf0 p)))
  calc
    _ ≤ ∏ p ∈ B.primesLE, (1 + f p) * loc n p :=
      prod_le_prod₀ (fun p _ => by linarith [term_nonneg n p])
        (fun p hp => term_le n p (Nat.prime_of_mem_primesLE hp))
    _ = _ := prod_mul_distrib
    _ ≤ _ := mul_le_mul h1 (local_correction n B hn)
      (prod_nonneg (fun p _ => zero_le_one.trans (factor_one_le n p))) constRam_pos.le

theorem nonzero (d : ℤ) (hd : d ≠ 0) (B : ℕ) :
    ‖∑ q ∈ Icc 1 B, ((c q ^ 2 : ℝ):ℂ) * ram d q‖ ≤ constRam * D d := by
  classical
  have hd' : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  let S := (Icc 1 B).filter Squarefree
  rw [D,ite_eq_right hd]
  change _ ≤ constRam * singular d.natAbs
  apply le_trans _ (euler d.natAbs B hd')
  rw [prod_one_add]
  apply (norm_sum_le _ _).trans
  have hf : (∑ q ∈ Icc 1 B, ‖((c q ^ 2 : ℝ):ℂ) * ram d q‖) =
      ∑ q ∈ S, ‖((c q ^ 2 : ℝ):ℂ) * ram d q‖ := by
    apply (sum_subset (filter_subset ..) ?_).symm
    intro q hq hn
    have hns : ¬Squarefree q := fun h => hn (mem_filter.mpr ⟨hq,h⟩)
    simp [c,moebius_eq_zero_of_not_squarefree hns]
  rw [hf]
  apply sum_le_sum_of_injOn Nat.primeFactors
  · intro q hq r hr he
    exact (Nat.prod_primeFactors_of_squarefree (mem_filter.mp hq).2).symm.trans
      ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) he).trans (Nat.prod_primeFactors_of_squarefree (mem_filter.mp hr).2))
  · intro s hs
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
    apply mem_powerset.mpr
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp (mem_filter.mp hq).1).2,
      Nat.prime_of_mem_primeFactors hp⟩
  · intro q hq
    exact le_of_eq (term_formula d q (mem_Icc.mp (mem_filter.mp hq).1).1 (mem_filter.mp hq).2)
  · exact fun s _ _ => prod_nonneg fun p _ => term_nonneg _ _


theorem zero (B : ℕ) (hb : 0 < B) :
    ‖∑ q ∈ Icc 1 B, ((c q ^ 2 : ℝ):ℂ) * ram 0 q‖ ≤ Real.exp 1 * (1 + Real.log B) := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (SpBWA.harmonicBound B hb)
  apply sum_le_sum
  intro q hq
  have hq0 := (mem_Icc.mp hq).1
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
  have hr : ram 0 q = q.totient := by
    have htot := Nat.totient_eq_card_coprime q
    rw [show (0:ℤ) = (↑(0:ℕ):ℤ) by simp, ramNat _ q hq0,htot]
    simp [rationalPhase,Nat.coprime_comm]
  rw [hr,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Complex.norm_natCast]
  by_cases hs : Squarefree q
  · have hm : (moebius q : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
    rw [c,div_pow,hm]
    exact le_of_eq (by field_simp)
  · rw [c,moebius_eq_zero_of_not_squarefree hs,Int.cast_zero,zero_div,pow_two,zero_mul,zero_mul]
    positivity

end
end SpBWA.EnergyRam
