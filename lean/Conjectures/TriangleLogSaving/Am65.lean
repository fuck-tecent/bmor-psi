import Mathlib

namespace Count65
open Finset
open scoped Pointwise
noncomputable section

def I (K : ℕ) := Icc 1 K
def H (K : ℕ) := ∑ a ∈ I K, 1/(a:ℝ)
def t (a : ℕ) : ℝ := (a.divisors.card:ℝ)

lemma hlog (K : ℕ) (hk : 2 ≤ K) : H K ≤ 3*Real.log K := by
  have he : H K = (harmonic K:ℝ) := by
    simp [H,I,harmonic_eq_sum_Icc]
  rw [he]
  have h := Real.log_le_log (by norm_num) (show (2:ℝ) ≤ K by exact_mod_cast hk)
  linarith [Real.log_two_gt_d9,harmonic_le_one_add_log K]

lemma expand (K : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ I K, t a * f a) = ∑ d ∈ I K, ∑ a ∈ (I K).filter (fun a => d ∣ a), f a := by
  simp_rw [sum_filter]
  rw [sum_comm (s:=I K) (t:=I K) (f:=fun d a => if d ∣ a then f a else 0)]
  apply sum_congr rfl
  intro a ha
  obtain ⟨ha₁,haK⟩ := mem_Icc.mp ha
  have he : (I K).filter (fun d => d ∣ a) = a.divisors := by
    ext d
    simp only [I,mem_filter,mem_Icc,Nat.mem_divisors]
    refine ⟨fun h => ⟨h.2,by omega⟩,fun h => ⟨⟨?_,(Nat.le_of_dvd ha₁ h.1).trans haK⟩,h.1⟩⟩
    have : d ≠ 0 := by intro h0;simp [h0,h.2] at h
    omega
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,t]

lemma linear (K : ℕ) :
    (∑ a ∈ I K, t a) ≤ (K:ℝ)*H K := by
  have h := expand K (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at h
  rw [h,H,mul_sum]
  apply sum_le_sum
  intro d hd
  have hd₁ := (mem_Icc.mp hd).1
  have he : (I K).filter (fun a => d ∣ a) =
      (range K.succ).filter (fun a => a ≠ 0 ∧ d ∣ a) := by
    ext a;simp only [mem_filter,I,mem_Icc,mem_range];omega
  rw [he,Nat.card_multiples',mul_one_div,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self K d

lemma weighted (K : ℕ) :
    (∑ a ∈ I K, t a * (1/(a:ℝ))) ≤ H K ^ 2 := by
  rw [expand K (fun a => 1/(a:ℝ)),sq]
  conv_rhs => lhs;unfold H
  rw [sum_mul]
  apply sum_le_sum
  intro d hd
  have hd₁ := (mem_Icc.mp hd).1
  calc
    _ = ∑ b ∈ I (K/d), 1 / ((d:ℝ)*b) := by
      apply sum_bij' (fun a _ => a/d) (fun b _ => b*d)
      · intro a ha
        obtain ⟨ha',dv⟩ := mem_filter.mp ha
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha'
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ dv) hd₁,Nat.div_le_div_right h₂⟩
      · intro b hb
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hb
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h₁ hd₁,(Nat.le_div_iff_mul_le hd₁).mp h₂⟩,
          dvd_mul_left _ _⟩
      · exact fun _ ha => Nat.div_mul_cancel (mem_filter.mp ha).2
      · exact fun b _ => Nat.mul_div_cancel _ hd₁
      · intro a ha
        rw [← Nat.cast_mul,Nat.mul_div_cancel' (mem_filter.mp ha).2]
    _ ≤ ∑ b ∈ I K, 1 / ((d:ℝ)*b) := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact Icc_subset_Icc_right (Nat.div_le_self K d)
      · intros;positivity
    _ = _ := by simp only [H,mul_sum,one_div,mul_inv]

lemma tmul (a b : ℕ) : t (a*b) ≤ t a * t b := by
  unfold t
  rw [Nat.divisors_mul]
  exact_mod_cast card_mul_le

def box (K : ℕ) := I K ×ˢ I K
def md (p : ℕ × ℕ) := p.1*p.2
def w (p : ℕ × ℕ) : ℝ := 1/(p.1:ℝ)+1/(p.2:ℝ)

lemma count (K : ℕ) (p : ℕ × ℕ) (hp : p ∈ box K) :
    (∑ q ∈ box K, if md p = md q then w p else 0) ≤ t (md p)*w p := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,t]
  apply mul_le_mul_of_nonneg_right _ (by unfold w;positivity)
  apply Nat.cast_le.mpr
  have h : (box K).filter (fun q => md p = md q) ⊆ (md p).divisorsAntidiagonal := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hq).2.symm,
      (Nat.mul_pos (mem_Icc.mp h₁).1 (mem_Icc.mp h₂).1).ne'⟩
  have he := Nat.sum_divisorsAntidiagonal (n:=md p) (fun _ _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  exact (card_le_card h).trans he.le

lemma side (K : ℕ) :
    (∑ p ∈ box K, ∑ q ∈ box K, if md p = md q then w p else 0) ≤
      2*((K:ℝ)*H K)*H K^2 := by
  let v (a : ℕ) := t a * (1/(a:ℝ))
  have h0 : ∀ a, 0 ≤ t a := by intro a;unfold t;positivity
  have h1 : 0 ≤ ∑ a ∈ I K, v a :=
    sum_nonneg (fun i _ => mul_nonneg (h0 i) (by positivity))
  have h2 : 0 ≤ ∑ a ∈ I K, t a := sum_nonneg (fun i _ => h0 i)
  calc
    _ ≤ ∑ p ∈ box K, (v p.1 * t p.2 + t p.1 * v p.2) := by
      apply sum_le_sum
      intro p hp
      refine (count K p hp).trans ?_
      refine (mul_le_mul_of_nonneg_right (tmul _ _) (show 0 ≤ w p by unfold w;positivity)).trans ?_
      unfold w v
      exact le_of_eq (by ring)
    _ = 2 * (∑ a ∈ I K,t a) * ∑ a ∈ I K, v a := by
      rw [sum_add_distrib,box,sum_product,sum_product]
      simp only [← mul_sum,← sum_mul]
      ring
    _ ≤ _ := by
      have hv : (∑ a ∈ I K,v a) ≤ H K^2 := weighted K
      have ht := linear K
      exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) hv h1
        (mul_nonneg (by norm_num) (h2.trans ht))

lemma scalar (a b c d K : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hk : 0 < K) (h : a*b = c*d) :
    ((Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d)^2 / K) / (a*b)
      ≤ 4 / K * ((1/a+1/b)+(1/c+1/d)) := by
  have h₀ : (Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d)^2 ≤ 4*(a+b+c+d) := by
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, Real.sq_sqrt hc.le,
      Real.sq_sqrt hd.le, sq_nonneg (Real.sqrt a-Real.sqrt b),sq_nonneg (Real.sqrt c-Real.sqrt d),
      sq_nonneg (Real.sqrt a+Real.sqrt b-(Real.sqrt c+Real.sqrt d))]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h₀ hk.le)
    (mul_pos ha hb).le).trans (le_of_eq ?_)
  rw [show 1/a + 1/b = (a+b)/(a*b) by field_simp;ring,
    show 1/c + 1/d = (c+d)/(c*d) by field_simp;ring,← h]
  ring

lemma all_bound (K : ℕ) (hk : 2 ≤ K) :
    (∑ p ∈ box K, ∑ q ∈ box K, if md p = md q then
     ((Real.sqrt p.1 + Real.sqrt p.2 + Real.sqrt q.1 + Real.sqrt q.2)^2 / K) /
       ((p.1:ℝ)*p.2) else 0) ≤ 432 * Real.log K ^ 3 := by
  let u (p q : ℕ × ℕ) := if md p = md q then w p else 0
  have hb : (∑ p ∈ box K, ∑ q ∈ box K, u p q) ≤ 2*((K:ℝ)*H K)*H K^2 := side K
  have hk' : 0 < (K:ℝ) := by positivity
  calc
    _ ≤ (4 / (K:ℝ)) * ∑ p ∈ box K, ∑ q ∈ box K, (u p q + u q p) := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      rw [mul_sum]
      apply sum_le_sum
      intro q hq
      have pos (r : ℕ × ℕ) (hr : r ∈ box K) :
          0 < (r.1:ℝ) ∧ 0 < (r.2:ℝ) := by
        obtain ⟨h1,h2⟩ := mem_product.mp hr
        exact ⟨by exact_mod_cast (mem_Icc.mp h1).1,by exact_mod_cast (mem_Icc.mp h2).1⟩
      unfold u
      by_cases he : md p = md q
      · rw [ite_eq_left he,ite_eq_left he,ite_eq_left he.symm]
        exact scalar _ _ _ _ _ (pos p hp).1 (pos p hp).2 (pos q hq).1 (pos q hq).2 hk'
          (by exact_mod_cast he)
      · simp [he,Ne.symm he]
    _ ≤ (4 / (K:ℝ)) * (2*((K:ℝ)*H K)*H K^2+2*((K:ℝ)*H K)*H K^2) := by
      simp only [sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add hb (by rw [sum_comm];exact hb)
    _ = 16*(H K)^3 := by field_simp;ring
    _ ≤ 16*(3*Real.log K)^3 := by
      have hn : 0 ≤ H K := sum_nonneg (fun _ _ => by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (hlog K hk) _) (by norm_num)
    _ = _ := by ring

end
end Count65

theorem Conjectures.TriangleLogSaving.Am65 : (open MeasureTheory in
open scoped Classical in
∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 2 ≤ K →
 let I := Finset.Icc 1 K
 (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, ∑ d ∈ I, if a*b = c*d then
   ((Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d)^2 / K) / ((a:ℝ)*b)
   else 0) ≤ C * Real.log K ^ 3) := by
  refine ⟨432,by norm_num,?_⟩
  intro K hk I
  have hh := Count65.all_bound K hk
  simp only [Count65.box,Count65.I,Finset.sum_product,Count65.md] at hh
  exact hh
