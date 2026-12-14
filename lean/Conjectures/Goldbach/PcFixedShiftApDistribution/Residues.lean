import Conjectures.Goldbach.PcFixedShiftApDistribution.Chars

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

theorem ee_eq {x : ℝ} (he : ee x = 1) : ∃ k : ℤ, x = k := by
  rw [ee,Complex.exp_eq_one_iff] at he
  obtain ⟨k,hk⟩ := he
  have hn : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  refine ⟨k,Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_intCast]
  apply mul_right_cancel₀ hn
  linear_combination hk

theorem ee_div_one {q : ℕ} (hq : 0 < q) {a : ℤ}
    (h : ee ((a:ℝ)/q) = 1) : (q:ℤ) ∣ a := by
  obtain ⟨k,hk⟩ := ee_eq h
  have ha := (div_eq_iff (by positivity : (q:ℝ) ≠ 0)).mp hk
  exact ⟨k,by rw [mul_comm]; exact_mod_cast ha⟩

theorem cyclic {q : ℕ} (f : ℕ → ℂ) (hf : ∀ i, f (i+q) = f i) (t : ℕ) :
    ∑ i ∈ range q, f (i+t) = ∑ i ∈ range q, f i := by
  have h₁ := sum_range_add f t q
  rw [add_comm t q,sum_range_add] at h₁
  simp only [add_comm q,add_comm t,hf] at h₁
  linear_combination -h₁

theorem geom_ortho {q : ℕ} (hq : 0 < q) (a : ℤ) :
    ∑ i ∈ range q, ee ((a:ℝ)/q*i) = if (q:ℤ) ∣ a then (q:ℂ) else 0 := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  by_cases hd : (q:ℤ) ∣ a
  · rw [ite_eq_left hd]
    obtain ⟨k,rfl⟩ := hd
    have he (i : ℕ) : ee (((↑q * k : ℤ):ℝ)/q*i) = 1 := by
      rw [show (((↑q * k : ℤ):ℝ)/q*i) = ((k * (i:ℤ) : ℤ):ℝ) by push_cast; field_simp, ee_int]
    simp only [he,sum_const,card_range,nsmul_eq_mul,mul_one]
  rw [ite_eq_right hd]
  let f := fun i : ℕ => ee ((a:ℝ)/q*i)
  have hp : ∀ i, f (i+q) = f i := by
    intro i
    dsimp [f]
    rw [Nat.cast_add,mul_add,div_mul_cancel₀ _ hq',ee_add_int]
  have hc := cyclic f hp 1
  have he (i : ℕ) : f (i+1) = f i * ee ((a:ℝ)/q) := by
    simp [f,mul_add,ee_add]
  simp only [he,← sum_mul] at hc
  exact (mul_eq_zero.mp (show (∑ i ∈ range q, f i) * (ee ((a:ℝ)/q) - 1) = 0 by
    rw [mul_sub,hc,mul_one,sub_self])).resolve_right
      (sub_ne_zero.mpr fun h => hd (ee_div_one hq h))

theorem cop_mu {q : ℕ} (hq : 0 < q) (x : ℕ) :
    (if x.Coprime q then (1:ℂ) else 0) =
    ∑ t ∈ q.divisors, if t ∣ x then ((moebius t : ℤ):ℂ) else 0 := by
  have he : q.divisors.filter (fun t => t ∣ x) = (x.gcd q).divisors := by
    ext t
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    have h := (Nat.gcd_pos_of_pos_right x hq).ne'
    have h' := hq.ne'
    tauto
  rw [← sum_filter,he,← Int.cast_sum,← coe_zeta_mul_apply,coe_zeta_mul_moebius,
    ArithmeticFunction.one_apply]
  simp only [Nat.coprime_iff_gcd_eq_one]
  split <;> simp

def ph (m q v : ℕ) (a : ℤ) (i : ℕ) :=
  ee ((a:ℝ) * (↑(v + m*i : ℕ)) / (↑(m*q : ℕ)))

theorem ph_add {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (v : ℕ) (a : ℤ) (i t : ℕ) :
    ph m q v a (i+t) = ph m q v a i * ee (((a * (t:ℤ) : ℤ):ℝ)/q) := by
  unfold ph
  rw [← ee_add]
  congr 1
  push_cast
  field_simp
  ring

theorem sum_cancel {m q t : ℕ} (hm : 0 < m) (hq : 0 < q) {a : ℤ}
    (ha : a.natAbs.Coprime q) (v : ℕ) (ht : t ∣ q) (hne : t ≠ q) :
    ∑ i ∈ range q, (if t ∣ v+m*i then ph m q v a i else 0) = 0 := by
  let f := fun i : ℕ => if t ∣ v+m*i then ph m q v a i else 0
  have he (i l : ℕ) (hl : t ∣ l) : f (i+l) = f i * ee (((a * (l:ℤ) : ℤ):ℝ)/q) := by
    dsimp only [f]
    rw [ph_add hm hq,mul_add,← add_assoc,ite_mul,zero_mul]
    simp only [Nat.dvd_add_left (dvd_mul_of_dvd_right hl m)]
  have hp (i : ℕ) : f (i+q) = f i := by
    rw [he _ _ ht,show (((a * (q:ℤ) : ℤ):ℝ)/q) = (a:ℝ) by push_cast; field_simp,
      ee_int,mul_one]
  have h := cyclic f hp t
  simp only [he _ _ (dvd_refl t),← sum_mul] at h
  have hn : ee (((a * (t:ℤ) : ℤ):ℝ)/q) ≠ 1 := by
    intro h1
    have hc : IsCoprime (q:ℤ) a :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using ha.symm)
    exact hne (Nat.dvd_antisymm ht (Int.natCast_dvd_natCast.mp
      (hc.dvd_of_dvd_mul_left (ee_div_one hq h1))))
  exact (mul_eq_zero.mp (show (∑ i ∈ range q, f i) *
    (ee (((a * (t:ℤ) : ℤ):ℝ)/q) - 1) = 0 by
      rw [mul_sub,h,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hn)

theorem class_param {m v q : ℕ} (hv : v < m) (f : ℕ → ℂ) :
    ∑ r ∈ classes (m*q) m v, f r =
      ∑ i ∈ range q, if (v+m*i).Coprime (m*q) then f (v+m*i) else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => v+m*i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [mem_filter,mem_range] at hi
    have h := Nat.mul_le_mul_left m hi.1
    rw [Nat.mul_succ] at h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hi.2,Nat.add_modulus_mul_modEq_iff.mpr .rfl⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (Nat.add_left_cancel he)
  · intro r hr
    obtain ⟨hr,hc,he⟩ := mem_filter.mp hr
    have hl : v ≤ r := by
      have hh : Nat.mod r m = v := Eq.trans he (Nat.mod_eq_of_lt hv)
      exact hh ▸ Nat.mod_le _ _
    obtain ⟨i,rfl⟩ := (Nat.modEq_iff_exists_eq_add hl).mp he.symm
    refine ⟨i,mem_filter.mpr ⟨mem_range.mpr ?_,hc⟩,rfl⟩
    exact Nat.lt_of_mul_lt_mul_left ((Nat.le_add_left _ _).trans_lt (mem_range.mp hr))

end PCDist
