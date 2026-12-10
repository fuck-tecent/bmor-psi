import Conjectures.Goldbach.KcShiftThm115RTupleAverage.PinnedBrun
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.VaughanPair

import Conjectures.Goldbach.KcShiftThm115RTupleAverage.PairBVAtScale
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.VaughanMultiples

open Finset KcShiftP71 KcShiftP71.TypeI

namespace KcShiftTuple

/-- Sum the two pinned conditions with signed coefficients. The second modulus
can be one for a correlation with the small-level weight. -/
theorem signed_pinned_brun {ι : Type*} (I : Finset ι) (h k : ι → ℕ) (c : ι → ℝ)
    {a b P : ℕ} (N : ℤ) (hP : Squarefree P)
    (hh : ∀ i ∈ I, 1 ≤ h i ∧ 1 ≤ k i ∧ (h i).Coprime (k i) ∧
      (h i).Coprime P ∧ (k i).Coprime P ∧ a.Coprime (h i) ∧ b.Coprime (k i) ∧
      N.gcd (h i) = 1 ∧ N.gcd (k i) = 1)
    {lo hi : ℕ} (hlh : lo ≤ hi) {Y B : ℝ} (hY : 0 ≤ Y) (hhi : (hi : ℝ) ≤ Y) (hB : 0 ≤ B)
    (w : ι → ℕ → ℝ) (hw0 : ∀ i ∈ I, ∀ n, lo < n → n ≤ hi → 0 ≤ w i n)
    (hwB : ∀ i ∈ I, ∀ n, lo < n → n ≤ hi → w i n ≤ B)
    (hmono : ∀ i ∈ I, ∀ n, lo < n → n < hi → w i n ≤ w i (n+1))
    (hqP : ∀ q ∈ Ioc lo hi, q.Prime → q.Coprime P)
    (R : ℕ) (hR : Real.exp 2 * ∑ p ∈ P.primeFactors,
      ((roots N ![a,b] p).card : ℝ) / ((p : ℝ) - 1) ≤ (R : ℝ) + 1) :
    let Q := (Ioc lo hi).filter Nat.Prime
    let v := fun (a q : ℕ) => (a:ℤ)*q+N
    let φ := fun i => ((h i).totient:ℝ)*(k i).totient
    let E := ∏ p ∈ P.primeFactors, (1-((roots N ![a,b] p).card:ℝ)/((p:ℝ)-1))
    let err := fun i => ∑ e ∈ P.divisors.filter (fun e => e.primeFactors.card ≤ R+1),
      ((roots N ![a,b] e).card : ℝ)*(4*B*(ChenCore.maxPrimeAPError Y (h i*(k i*e))+
        ChenCore.maxPrimeAPError Y 1 / ((h i*(k i*e)).totient:ℝ)))
    |(∑ q ∈ Q, ∑ i ∈ I, c i*(if (h i:ℤ) ∣ v a q ∧ (k i:ℤ) ∣ v b q ∧
      (v a q*v b q).natAbs.Coprime P then w i q else 0)) -
      E*∑ q ∈ Q, ∑ i ∈ I, c i*w i q/φ i| ≤
      (∑ i ∈ I, |c i| * err i) + 3*Real.exp (-((R:ℝ)+1))*
        (∑ i ∈ I, |c i| * (∑ q ∈ Q, w i q)/φ i) := by
  classical
  intro Q v φ E err
  let A := fun i q => if (h i:ℤ) ∣ v a q ∧ (k i:ℤ) ∣ v b q ∧
    (v a q*v b q).natAbs.Coprime P then w i q else 0
  let M := fun i => (∑ q ∈ Q, w i q)/φ i
  have hat (i) (hi' : i ∈ I) : |(∑ q ∈ Q, A i q)-E*M i| ≤
      err i + 3*Real.exp (-((R:ℝ)+1))*M i := by
    obtain ⟨hh₁,hh₂,hcop,h₁P,h₂P,h₁,h₂,hN₁,hN₂⟩ := hh i hi'
    exact pinned_pair_brun N hh₁ hh₂ hP hcop h₁P h₂P h₁ h₂ hN₁ hN₂ hlh hY hhi hB (w i)
      (hw0 i hi') (hwB i hi') (hmono i hi') hqP R hR
  have heq : (∑ q ∈ Q, ∑ i ∈ I, c i*A i q)-E*(∑ q ∈ Q, ∑ i ∈ I, c i*w i q/φ i) =
      ∑ i ∈ I, c i*((∑ q ∈ Q, A i q)-E*M i) := by
    rw [sum_comm (s := Q),sum_comm (s := Q),mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [M,←sum_div,←mul_sum]
    ring
  change |(∑ q ∈ Q, ∑ i ∈ I, c i*A i q)-_| ≤ _
  rw [heq]
  calc _ ≤ ∑ i ∈ I, |c i| * |(∑ q ∈ Q, A i q)-E*M i| := by
            simpa only [abs_mul] using abs_sum_le_sum_abs
              (fun i => c i*((∑ q ∈ Q, A i q)-E*M i)) I
       _ ≤ ∑ i ∈ I, |c i| * (err i+3*Real.exp (-((R:ℝ)+1))*M i) :=
         sum_le_sum (fun i hi' => mul_le_mul_of_nonneg_left (hat i hi') (abs_nonneg _))
       _ = _ := by
         simp only [mul_add,sum_add_distrib,mul_sum,M]; congr 1
         apply sum_congr rfl; intros; simp only [←mul_sum]; ring


/-- Both terms of Brun's signed error, uniformly over a subset of Vaughan
index pairs. Singleton second-index families give the mixed estimate. -/
theorem signed_brun_at_scale {ζ A T : ℝ} (hζ : ζ < 1) (hA : 0 < A) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop, ∀ Y : ℝ, x^(9/10:ℝ) ≤ Y →
      let z := Real.exp ((Real.log x)^ζ)
      let U := x^(1/10:ℝ)
      let R := ⌈T*Real.log (Real.log x)⌉₊
      ∀ (J : Finset ((ℕ ⊕ (ℕ × ℕ)) × (ℕ ⊕ (ℕ × ℕ)))), J ⊆ I12 U ×ˢ I12 U →
      ∀ (a b P : ℕ) (N : ℤ), Squarefree P →
      (∀ p ∈ P.primeFactors, (p:ℝ) ≤ z ∧ ¬(p:ℤ) ∣ N) →
      (∀ i ∈ J, (hS i.1).Coprime (hS i.2) ∧ (hS i.1).Coprime P ∧ (hS i.2).Coprime P ∧
        a.Coprime (hS i.1) ∧ b.Coprime (hS i.2) ∧ N.gcd (hS i.1) = 1 ∧ N.gcd (hS i.2) = 1) →
      ∀ (lo hi : ℕ), lo ≤ hi → (hi:ℝ) ≤ Y →
      (∀ q ∈ Ioc lo hi, q.Prime → q.Coprime P) →
      Real.exp 2*(∑ p ∈ P.primeFactors, ((roots N ![a,b] p).card:ℝ)/((p:ℝ)-1)) ≤ (R:ℝ)+1 →
      ∀ (c : _ → ℝ) (w : _ → ℕ → ℝ) (K B : ℝ), 0 ≤ K → 0 ≤ B →
      (∀ i ∈ J, |c i| ≤ K) →
      (∀ i ∈ J, ∀ q, lo < q → q ≤ hi → 0 ≤ w i q ∧ w i q ≤ B) →
      (∀ i ∈ J, ∀ q, lo < q → q < hi → w i q ≤ w i (q+1)) →
      let Q := (Ioc lo hi).filter Nat.Prime
      let v := fun (t q : ℕ) => (t:ℤ)*q+N
      let φ := fun i : (ℕ ⊕ (ℕ × ℕ)) × (ℕ ⊕ (ℕ × ℕ)) =>
        ((hS i.1).totient:ℝ)*(hS i.2).totient
      let E := ∏ p ∈ P.primeFactors, (1-((roots N ![a,b] p).card:ℝ)/((p:ℝ)-1))
      let H := (1+Real.log ⌊U⌋₊)^2
      |(∑ q ∈ Q, ∑ i ∈ J, c i*(if (hS i.1:ℤ) ∣ v a q ∧ (hS i.2:ℤ) ∣ v b q ∧
        (v a q*v b q).natAbs.Coprime P then w i q else 0)) -
        E*∑ q ∈ Q, ∑ i ∈ J, c i*w i q/φ i| ≤
      4*K*B*(C*Y*(Real.log Y)^(-A)) +
        3*Real.exp (-((R:ℝ)+1))*K*B*Q.card*(H+H^2)^2 := by
  classical
  obtain ⟨C,hC,hbv⟩ := pair_bv_at_scale hA hζ hT
  refine ⟨C,hC,?_⟩
  filter_upwards [hbv, Filter.eventually_ge_atTop (1:ℝ)] with x hb hx
  intro Y hY z U R J hJ a b P N hP hpr hcop lo hi hlo hhi hq hR c w K B hK hB hc hw hm Q v φ E H
  have hY0 := (Real.rpow_nonneg (zero_le_one.trans hx) (9/10:ℝ)).trans hY
  let D := P.divisors.filter (fun e => e.primeFactors.card ≤ R+1)
  let u := fun i : ℕ ⊕ (ℕ × ℕ) => 1/((hS i).totient:ℝ)
  let er := fun (i : (ℕ ⊕ (ℕ × ℕ)) × (ℕ ⊕ (ℕ × ℕ))) (e : ℕ) =>
    let m := hS i.1*(hS i.2*e)
    ((roots N ![a,b] e).card:ℝ)*(ChenCore.maxPrimeAPError Y m+ChenCore.maxPrimeAPError Y 1/(m.totient:ℝ))
  have he0 (i e) : 0 ≤ er i e := mul_nonneg (by positivity) (add_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _)
    (div_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _) (by positivity)))
  have heBV : (∑ i ∈ J, ∑ e ∈ D, er i e) ≤ C*Y*(Real.log Y)^(-A) := by
    refine (sum_le_sum_of_subset_of_nonneg hJ (fun i _ _ => sum_nonneg (fun e _ => he0 i e))).trans ?_
    rw [sum_product]
    have h := hb Y hY P N ![a,b] hP hpr
    apply le_trans _ h
    apply le_of_eq
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro e he
    have hd := (Nat.mem_divisors.mp (mem_filter.mp he).1).1
    simp only [er,card_roots_squarefree N ![a,b] (hP.squarefree_of_dvd hd),mul_assoc]
  have huu : ∑ i ∈ J, u i.1*u i.2 ≤ (H+H^2)^2 := by
    refine (sum_le_sum_of_subset_of_nonneg hJ (fun i _ _ => mul_nonneg (by dsimp [u]; positivity) (by dsimp [u]; positivity))).trans ?_
    rw [sum_product,←sum_mul_sum]
    have hu : (∑ i ∈ I12 U, u i) ≤ H+H^2 := sum_I12_inv_totient_le U
    exact (mul_self_le_mul_self (sum_nonneg (fun _ _ => by dsimp [u]; positivity)) hu).trans_eq (sq _).symm
  have hpin (i) (h : i ∈ J) := And.intro (Nat.pos_of_ne_zero (hS_ne_zero U i.1 (mem_product.mp (hJ h)).1))
    (And.intro (Nat.pos_of_ne_zero (hS_ne_zero U i.2 (mem_product.mp (hJ h)).2)) (hcop i h))
  have h := signed_pinned_brun J (fun i => hS i.1) (fun i => hS i.2) c N hP hpin hlo hY0 hhi hB w
    (fun i hi' q h₁ h₂ => (hw i hi' q h₁ h₂).1) (fun i hi' q h₁ h₂ => (hw i hi' q h₁ h₂).2) hm hq R hR
  apply h.trans
  apply add_le_add
  · calc _ ≤ ∑ i ∈ J, (4*K*B)*(∑ e ∈ D, er i e) := by
           apply sum_le_sum; intro i hi'
           rw [mul_sum,mul_sum]; apply sum_le_sum; intro e _
           have h₁ := mul_le_mul_of_nonneg_right (hc i hi') (mul_nonneg (by positivity : 0 ≤ 4*B) (he0 i e))
           convert h₁ using 1 <;> dsimp only [er] <;> ring
         _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left heBV (by positivity)
  · have he (i) (hi' : i ∈ J) : |c i| * (∑ q ∈ Q, w i q)/φ i ≤ (K*B*Q.card)*(u i.1*u i.2) := by
      have hw' : ∑ q ∈ Q, w i q ≤ (Q.card:ℝ)*B := by
        rw [←nsmul_eq_mul,←sum_const]
        exact sum_le_sum (fun q h => (hw i hi' q (mem_Ioc.mp (mem_filter.mp h).1).1 (mem_Ioc.mp (mem_filter.mp h).1).2).2)
      have hw0 := sum_nonneg (s := Q) (fun q h => (hw i hi' q (mem_Ioc.mp (mem_filter.mp h).1).1 (mem_Ioc.mp (mem_filter.mp h).1).2).1)
      refine (div_le_div_of_nonneg_right (mul_le_mul (hc i hi') hw' hw0 hK) (by dsimp [φ]; positivity)).trans_eq ?_
      dsimp only [u,φ]; ring
    have ht : (∑ i ∈ J, |c i| * (∑ q ∈ Q, w i q)/φ i) ≤ K*B*Q.card*(H+H^2)^2 :=
      (sum_le_sum he).trans (by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left huu (by positivity))
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3*Real.exp (-((R:ℝ)+1)))).trans_eq (by ring)

end KcShiftTuple
