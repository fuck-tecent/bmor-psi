import Conjectures.Goldbach.AlpogeRouteRatiosPrimitiveProjectionDeletedPrimes
open Finset DeletedPrimeProjection
namespace DyadicParityFamily
def term (d s : ℕ) : ℂ := if d∣s then (d.totient:ℂ) else 0

theorem term_mul {a b : ℕ} (hc : a.Coprime b) (s : ℕ) : term (a*b) s = term a s*term b s := by
  unfold term
  have hh : a*b ∣ s ↔ a ∣ s ∧ b ∣ s :=
    ⟨fun h => ⟨(dvd_mul_right a b).trans h,(dvd_mul_left b a).trans h⟩,fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases ha:a∣s <;> by_cases hb:b∣s <;> simp [hh,ha,hb,Nat.totient_mul hc]

theorem strip_pow {M h:ℕ} (hm:Odd M) (hh:Odd h) (k:ℕ) :
    strip (2^k*M) h = 2^k*strip M h := by
  have hm0 : M≠0 := by obtain ⟨a,ha⟩ := hm; omega
  have hn : 2^k*M≠0 := by positivity
  let c := strip (2^k*M) h
  have hcn : c ∣ 2^k*M := strip_dvd hn _
  have hc : h.Coprime c := cop_strip _ _
  have hsplit := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (x:=c) (hm.coprime_two_left.pow_left k)).mpr hcn
  apply Nat.dvd_antisymm
  · change c ∣ _
    rw [←hsplit]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (dvd_strip hm0 (Nat.gcd_dvd_right _ _) (hc.coprime_dvd_right (Nat.gcd_dvd_left _ _)))
  · apply dvd_strip hn
    · exact Nat.mul_dvd_mul (dvd_refl _) (strip_dvd hm0 _)
    · exact (hh.coprime_two_right.pow_right _).mul_right (cop_strip M h)

theorem lower_divisors {M lo hi:ℕ} (hm:Odd M) (hl:1≤lo) (hlh:lo≤hi) :
    ((2^hi*M).divisors.filter (fun q => ¬2^lo ∣ q))=(2^(lo-1)*M).divisors := by
  classical
  have hm0 : M≠0 := by obtain ⟨a,ha⟩ := hm; omega
  have hu : 2^hi*M≠0 := by positivity
  have hb : 2^(lo-1)*M≠0 := by positivity
  have hbad : ¬2^lo∣2^(lo-1)*M := by
    intro h
    have h' : 2^lo∣2^(lo-1) := (hm.coprime_two_left.pow_left lo).dvd_of_dvd_mul_right h
    have hle := (pow_dvd_pow_iff (by decide : (2:ℕ)≠0) (by decide : ¬IsUnit (2:ℕ))).mp h'
    omega
  ext q
  simp only [mem_filter,Nat.mem_divisors,hu,hb,ne_eq,not_false_eq_true,and_true]
  constructor
  · rintro ⟨hq,hn⟩
    have hs := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (x:=q) (hm.coprime_two_left.pow_left hi)).mpr hq
    obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right q (2^hi))
    have he' : e<lo := by
      by_contra! h
      exact hn ((pow_dvd_pow 2 h).trans (he ▸ Nat.gcd_dvd_left q (2^hi)))
    rw [←hs,he]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega)) (Nat.gcd_dvd_right _ _)
  · intro h
    exact ⟨h.trans (Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega)) (dvd_refl M)),fun h' => hbad (h'.trans h)⟩

theorem nonunit {q n m:ℕ} (hq:q≠0) (hc:¬(n*m).Coprime q) : K q n m=0 := by
  classical
  simp only [K,dite_eq_right hq]
  apply sum_eq_zero
  intro χ _
  rw [Nat.coprime_mul_iff_left,not_and_or] at hc
  rcases hc with hn|hm
  · rw [MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime] : ¬ IsUnit (n:ZMod q)),mul_zero,zero_mul]
  · rw [MulChar.map_nonunit (star χ) (by rwa [ZMod.isUnit_iff_coprime] : ¬ IsUnit (m:ZMod q)),mul_zero]

end DyadicParityFamily
open DyadicParityFamily
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicParityFamilyProjector : (by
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
    ∀ (M lo hi n m : ℕ), Odd M → 1 ≤ lo → lo ≤ hi →
      (∑ q ∈ conductors M lo hi,
        if hq : q = 0 then 0 else @parityKernel q ⟨hq⟩ n m) =
          indicator M lo hi n m) := by
  classical
  intro prim kernel term' cp ind cond M lo hi n m hm hl hlh
  have hk (q:ℕ) : (if hq : q=0 then (0:ℂ) else @kernel q ⟨hq⟩ n m) = K q n m := by
    by_cases h:q=0 <;> simp [h,K,kernel,prim,MulChar.star_apply]
  simp_rw [hk]
  by_cases h:Odd n ∧ Odd m
  · have hs (k:ℕ) : (∑ q ∈ (2^k*M).divisors,K q n m) = term (strip M (n*m)) (n+m)*term (2^k) (n+m) := by
      have hm0 : M≠0 := by obtain ⟨a,ha⟩ := hm; omega
      rw [assembled _ (by positivity)]
      change term (strip (2^k*M) (n*m)) (n+m) = _
      rw [strip_pow hm (h.1.mul h.2),term_mul ((hm.coprime_two_left.coprime_dvd_right (strip_dvd hm0 _)).pow_left k),mul_comm]
    have heq := sum_filter_add_sum_filter_not (2^hi*M).divisors (fun q => 2^lo ∣ q) (fun q => K q n m)
    rw [lower_divisors hm hl hlh,hs,hs] at heq
    change _ = (if Odd n ∧ Odd m then _ else _)
    rw [if_pos h]
    change _ = term (strip M (n*m)) (n+m)*(term (2^hi) (n+m)-term (2^(lo-1)) (n+m))
    dsimp only [cond]
    linear_combination heq
  · change _ = (if Odd n ∧ Odd m then _ else _)
    rw [if_neg h]
    apply sum_eq_zero
    intro q hq
    have ht := (mem_filter.mp hq).2
    have hn := Nat.pos_of_mem_divisors (mem_filter.mp hq).1
    apply nonunit hn.ne'
    intro hc
    have h2 : 2∣q := (dvd_pow_self 2 (by omega : lo≠0)).trans ht
    have hp := Nat.coprime_mul_iff_left.mp hc
    exact h ⟨(hp.1.coprime_dvd_right h2).odd_of_right,(hp.2.coprime_dvd_right h2).odd_of_right⟩
