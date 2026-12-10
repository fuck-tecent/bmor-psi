import Conjectures.Goldbach.AlpogeRouteRatiosPrimitiveProjectionDeletedPrimes
open Finset DeletedPrimeProjection
namespace DyadicCoprimeEndpoints
noncomputable section

def term (d s : ℕ) : ℂ := if d∣s then (d.totient:ℂ) else 0

theorem term_mul {a b : ℕ} (hc : a.Coprime b) (s : ℕ) : term (a*b) s = term a s*term b s := by
  unfold term
  have hh : a*b ∣ s ↔ a ∣ s ∧ b ∣ s :=
    ⟨fun h => ⟨(dvd_mul_right a b).trans h,(dvd_mul_left b a).trans h⟩,fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases ha:a∣s <;> by_cases hb:b∣s <;> simp [hh,ha,hb,Nat.totient_mul hc]


def sel (N s:ℕ) : ℂ := ((Real.sinc (Real.pi*((s:ℝ)/(N:ℝ)-1))^2:ℝ):ℂ)
lemma sel_norm (N s:ℕ) : ‖sel N s‖≤1 := by
  simp only [sel,Complex.norm_real,Real.norm_eq_abs,abs_pow]
  simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one _) 2

lemma sel_dvd {N s:ℕ} (hn:0<N) (hs:N∣s) : sel N s = if s=N then 1 else 0 := by
  obtain ⟨k,rfl⟩ := hs
  have hN : (N:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hx : ((N*k:ℕ):ℝ)/(N:ℝ)=(k:ℝ) := by push_cast;field_simp
  by_cases hk : k=1
  · simp [hk,sel,hN]
  have hs : N*k≠N := by simpa [hn.ne'] using hk
  have hkr : (k:ℝ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hk)
  have hsin : Real.sin (Real.pi*((k:ℝ)-1))=0 := by
    convert Real.sin_int_mul_pi ((k:ℤ)-1) using 2 <;> push_cast <;> ring
  unfold sel
  rw [hx,Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hkr),hsin]
  simp [hs]

theorem end_sum {N d:ℕ} (hn:0<N) (a b:ℕ→ℂ) (ha:Summable fun n => ‖a n‖)
    (hb:Summable fun n => ‖b n‖) :
    (∑' p:ℕ×ℕ,a p.1*star (b p.2)*(term N (p.1+p.2)-term d (p.1+p.2))*sel N (p.1+p.2)) =
    (N.totient:ℂ)*(∑ n∈range (N+1),a n*star (b (N-n))) -
    (d.totient:ℂ)*(∑' p:ℕ×ℕ,if d∣p.1+p.2 then a p.1*star (b p.2)*sel N (p.1+p.2) else 0) := by
  let A := fun (p:ℕ×ℕ) => if p.1+p.2=N then a p.1*star (b p.2) else 0
  let B := fun (p:ℕ×ℕ) => if d∣p.1+p.2 then a p.1*star (b p.2)*sel N (p.1+p.2) else 0
  have ha0 (p:ℕ×ℕ) (hp:p∉HasAntidiagonal.antidiagonal N) : A p=0 := if_neg (fun he => hp (HasAntidiagonal.mem_antidiagonal.mpr he))
  have hA : Summable A := summable_of_ne_finset_zero ha0
  have hB : Summable B := by
    apply (ha.mul_of_nonneg hb (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)).of_norm_bounded
    intro p
    simp only [B]
    split_ifs
    · rw [norm_mul,norm_mul,norm_star]
      exact mul_le_of_le_one_right (by positivity) (sel_norm _ _)
    · simp [mul_nonneg]
  have ht (p:ℕ×ℕ) : a p.1*star (b p.2)*(term N (p.1+p.2)-term d (p.1+p.2))*sel N (p.1+p.2) =
      (N.totient:ℂ)*A p-(d.totient:ℂ)*B p := by
    have top : term N (p.1+p.2)*sel N (p.1+p.2) = if p.1+p.2=N then (N.totient:ℂ) else 0 := by
      by_cases h:N∣p.1+p.2
      · rw [sel_dvd hn h];by_cases e:p.1+p.2=N <;> simp [term,h,e]
      · have e : p.1+p.2≠N := fun e => h (e ▸ dvd_refl N)
        simp [term,h,e]
    calc
      _ = a p.1*star (b p.2)*(term N (p.1+p.2)*sel N (p.1+p.2)) -
        a p.1*star (b p.2)*(term d (p.1+p.2)*sel N (p.1+p.2)) := by ring
      _ = _ := by rw [top];unfold A B term;split_ifs <;> ring
  have hsum : (∑' p, A p) = ∑ n∈range (N+1),a n*star (b (N-n)) := by
    rw [tsum_eq_sum ha0,←Nat.sum_antidiagonal_eq_sum_range_succ (fun n m=>a n*star (b m))]
    exact sum_congr rfl fun p hp => if_pos (HasAntidiagonal.mem_antidiagonal.mp hp)
  simp_rw [ht]
  rw [Summable.tsum_sub (hA.mul_left _) (hB.mul_left _),tsum_mul_left,tsum_mul_left,hsum]
end
end DyadicCoprimeEndpoints
open DyadicCoprimeEndpoints
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicCoprimeSpectrumEndpoints : (by
  classical
  exact
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let parityKernel := fun (q : ℕ) [NeZero q] (n m : ℕ) =>
      ∑ χ ∈ prim q, χ (-1 : ZMod q)*χ (n : ZMod q)*star (χ (m : ZMod q))
    let divisorTerm := fun (d s : ℕ) =>
      if d ∣ s then (d.totient : ℂ) else 0
    let coprimePart := fun (M n m : ℕ) =>
      ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ n*m), p^(M.factorization p)
    let indicator := fun (M lo hi n m : ℕ) =>
      if Odd n ∧ Odd m then
        let c := coprimePart M n m
        divisorTerm c (n+m)*
          (divisorTerm (2^hi) (n+m)-divisorTerm (2^(lo-1)) (n+m))
      else 0
    let conductors := fun (M lo hi : ℕ) =>
      ((2^hi*M).divisors).filter (fun q => 2^lo ∣ q)
    ∀ (M lo hi : ℕ), Odd M → 1 ≤ lo → lo ≤ hi →
      ∀ a b : ℕ → ℂ, Summable (fun n => ‖a n‖) → Summable (fun n => ‖b n‖) →
        let N := 2^hi*M
        let d := 2^(lo-1)*M
        let selector := fun (n m : ℕ) =>
          ((Real.sinc (Real.pi*(((n : ℝ)+(m : ℝ))/(N : ℝ)-1))^2 : ℝ) : ℂ)
        (∀ n : ℕ, ¬ N.Coprime n → a n = 0 ∧ b n = 0) →
        (∑' p : ℕ × ℕ, a p.1*star (b p.2)*indicator M lo hi p.1 p.2*selector p.1 p.2) =
          (N.totient : ℂ)*(∑ n ∈ Finset.range (N+1), a n*star (b (N-n))) -
          (d.totient : ℂ)*(∑' p : ℕ × ℕ,
            if d ∣ p.1+p.2 then a p.1*star (b p.2)*selector p.1 p.2 else 0)) := by
  classical
  intro prim kernel term' cp ind cond M lo hi hm hl hlh a b ha hb N d sel' hsupp
  have hm0 : M≠0 := by obtain ⟨k,hk⟩ := hm;omega
  have hN : 0<N := by dsimp only [N];positivity
  have hM : M∣N := dvd_mul_left _ _
  have h2 : 2∣N := (dvd_pow_self 2 (by omega : hi≠0)).trans (dvd_mul_right _ _)
  have eqv (p:ℕ×ℕ) : a p.1*star (b p.2)*ind M lo hi p.1 p.2*sel' p.1 p.2 =
      a p.1*star (b p.2)*(term N (p.1+p.2)-term d (p.1+p.2))*sel N (p.1+p.2) := by
    by_cases hx:N.Coprime p.1
    · by_cases hy:N.Coprime p.2
      · have hop := And.intro (hx.coprime_dvd_left h2).odd_of_left (hy.coprime_dvd_left h2).odd_of_left
        have hc := (hx.mul_right hy).coprime_dvd_left hM
        have hcp : cp M p.1 p.2=M := by
          change strip M (p.1*p.2)=M
          exact Nat.dvd_antisymm (strip_dvd hm0 _) (dvd_strip hm0 (dvd_refl M) hc.symm)
        have hm' := hm.coprime_two_left
        dsimp only [ind]
        rw [if_pos hop,hcp]
        change _*(_*_)*_ = _*(term (2^hi*M) _ - term (2^(lo-1)*M) _)*_
        rw [term_mul (hm'.pow_left hi),term_mul (hm'.pow_left (lo-1))]
        change _*(term M _*(term (2^hi) _-term (2^(lo-1)) _))*_ = _
        simp only [sel',sel,Nat.cast_add]
        ring
      · simp [(hsupp _ hy).2]
    · simp [(hsupp _ hx).1]
  simp_rw [eqv]
  simpa only [sel',sel,Nat.cast_add] using end_sum (d:=d) hN a b ha hb
