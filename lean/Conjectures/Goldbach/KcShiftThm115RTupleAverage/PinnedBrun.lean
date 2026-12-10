import Conjectures.Goldbach.KcShiftThm115RTupleAverage.WeightedBrun
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.MixedClasses

open Finset KcShiftP71.TypeI

namespace KcShiftTuple

/-- The two-shift Brun formula with both Vaughan moduli pinned. Every prime
progression error has the combined modulus, including the omitted layer. -/
theorem pinned_pair_brun {a b h k P : ℕ} (N : ℤ) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hP : Squarefree P) (hhk : h.Coprime k) (hhP : h.Coprime P) (hkP : k.Coprime P)
    (hah : a.Coprime h) (hbk : b.Coprime k) (hNh : N.gcd h = 1) (hNk : N.gcd k = 1)
    {lo hi : ℕ} (hlh : lo ≤ hi) {Y B : ℝ} (hY : 0 ≤ Y) (hhi : (hi : ℝ) ≤ Y) (hB : 0 ≤ B)
    (w : ℕ → ℝ) (hw0 : ∀ n, lo < n → n ≤ hi → 0 ≤ w n)
    (hwB : ∀ n, lo < n → n ≤ hi → w n ≤ B)
    (hmono : ∀ n, lo < n → n < hi → w n ≤ w (n + 1))
    (hqP : ∀ q ∈ Ioc lo hi, q.Prime → q.Coprime P)
    (R : ℕ) (hR : Real.exp 2 * ∑ p ∈ P.primeFactors,
      ((roots N ![a,b] p).card : ℝ) / ((p : ℝ) - 1) ≤ (R : ℝ) + 1) :
    let Q := (Ioc lo hi).filter Nat.Prime
    let v := fun (a q : ℕ) => (a : ℤ)*q+N
    let M := (∑ q ∈ Q, w q)/((h.totient:ℝ)*k.totient)
    let E := ∏ p ∈ P.primeFactors, (1-((roots N ![a,b] p).card : ℝ)/((p:ℝ)-1))
    |(∑ q ∈ Q, if (h:ℤ) ∣ v a q ∧ (k:ℤ) ∣ v b q ∧ (v a q*v b q).natAbs.Coprime P
         then w q else 0) - E*M| ≤
      (∑ e ∈ P.divisors.filter (fun e => e.primeFactors.card ≤ R+1),
        ((roots N ![a,b] e).card : ℝ)*(4*B*(ChenCore.maxPrimeAPError Y (h*(k*e))+
          ChenCore.maxPrimeAPError Y 1 / ((h*(k*e)).totient:ℝ)))) +
      3*Real.exp (-((R:ℝ)+1))*M := by
  classical
  intro Q v M E
  let pin := fun q : ℕ => (h:ℤ) ∣ v a q ∧ (k:ℤ) ∣ v b q
  let wp := fun q => if pin q then w q else 0
  let err := fun e : ℕ => ((roots N ![a,b] e).card:ℝ)*(4*B*(ChenCore.maxPrimeAPError Y (h*(k*e))+
    ChenCore.maxPrimeAPError Y 1/((h*(k*e)).totient:ℝ)))
  have hw (q : ℕ) (hq : q ∈ Q) := hw0 q (mem_Ioc.mp (mem_filter.mp hq).1).1 (mem_Ioc.mp (mem_filter.mp hq).1).2
  have hw' (q : ℕ) (hq : q ∈ Q) : 0 ≤ wp q := by dsimp [wp]; split <;> simp_all
  have hc (q : ℕ) (hq : q ∈ Q) := hqP q (mem_filter.mp hq).1 (mem_filter.mp hq).2
  have hmass : 0 ≤ M := div_nonneg (sum_nonneg hw) (by positivity)
  have progress (e : ℕ) (he : e ∈ P.divisors) (_ : e.primeFactors.card ≤ R+1) :
      |(∑ q ∈ Q, if q % e ∈ roots N ![a,b] e then wp q else 0) -
       ((roots N ![a,b] e).card : ℝ) / e.totient * M| ≤ err e := by
    have hd := (Nat.mem_divisors.mp he).1
    have hs := hP.squarefree_of_dvd hd
    have hke := hkP.coprime_dvd_right hd
    have hhke := Nat.coprime_mul_iff_right.mpr ⟨hhk,hhP.coprime_dvd_right hd⟩
    have hprog := mixed_progressions N hh hk hs hhke hke hah hbk hNh hNk hlh hY hhi hB w hw0 hwB hmono
    have heq : (∑ q ∈ Q, if q % e ∈ roots N ![a,b] e then wp q else 0) =
        ∑ q ∈ Ioc lo hi, if q.Prime ∧ (h:ℤ) ∣ v a q ∧ (k:ℤ) ∣ v b q ∧ q.Coprime e ∧
        (e:ℤ) ∣ v a q*v b q then w q else 0 := by
      rw [show Q = _ from rfl, sum_filter]
      apply sum_congr rfl
      intro q _
      simp only [mem_roots_mod (Nat.pos_of_ne_zero hs.ne_zero), ← Int.ofNat_dvd_left]
      simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,wp,pin,v]
      split_ifs <;> tauto
    have hmain : ((roots N ![a,b] e).card : ℝ) / e.totient * M =
        ((∏ p ∈ e.primeFactors, (roots N ![a,b] p).card : ℕ):ℝ) /
        ((h*(k*e)).totient:ℝ) * ∑ q ∈ Ioc lo hi, (if q.Prime then w q else 0) := by
      rw [card_roots_squarefree N ![a,b] hs,Nat.totient_mul hhke,Nat.totient_mul hke]
      simp only [M,Q,sum_filter,Nat.cast_mul]
      ring
    rw [heq,hmain]
    simpa only [err,v,←card_roots_squarefree N ![a,b] hs] using hprog
  have bound := weighted_brun_remainder N ![a,b] hP Q wp hw' hc R hR hmass err progress
  refine le_trans (le_of_eq ?_) bound
  congr 2
  apply sum_congr rfl
  intro q _
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,wp,pin,v]
  split_ifs <;> tauto

end KcShiftTuple
