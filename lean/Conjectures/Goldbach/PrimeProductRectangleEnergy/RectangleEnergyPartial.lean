import Mathlib
open Finset

namespace RectangleEnergyLocal

theorem prime_rectangle_injective {K : ℕ} (A B : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime ∧ K < p ∧ p ≤ 2*K)
    (hB : ∀ q ∈ B, q.Prime ∧ 3*K < q ∧ q ≤ 4*K) :
    Set.InjOn (fun (u : ℕ × ℕ) => 2 * (u.1 * u.2)) (↑(A.product B)) := by
  intro x hx y hy he
  have hx' := mem_product.mp (show x ∈ A.product B from hx)
  have hy' := mem_product.mp (show y ∈ A.product B from hy)
  have hp := hA x.1 hx'.1
  have hr := hA y.1 hy'.1
  have hq := hB x.2 hx'.2
  have hs := hB y.2 hy'.2
  change 2 * (x.1 * x.2) = 2 * (y.1 * y.2) at he
  have hmul : x.1 * x.2 = y.1 * y.2 := by omega
  have hd : x.1 ∣ y.1 * y.2 := by
    rw [← hmul]
    exact dvd_mul_right _ _
  apply Prod.ext
  · rcases hp.1.dvd_mul.mp hd with hd' | hd'
    · exact (Nat.dvd_prime hr.1).mp hd' |>.resolve_left hp.1.ne_one
    · have := (Nat.dvd_prime hs.1).mp hd' |>.resolve_left hp.1.ne_one
      omega
  · have h1 : x.1 = y.1 := by
      rcases hp.1.dvd_mul.mp hd with hd' | hd'
      · exact (Nat.dvd_prime hr.1).mp hd' |>.resolve_left hp.1.ne_one
      · have := (Nat.dvd_prime hs.1).mp hd' |>.resolve_left hp.1.ne_one
        omega
    rw [← h1] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.1.pos hmul

theorem prime_rectangle_card {K : ℕ} (A B : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime ∧ K < p ∧ p ≤ 2*K)
    (hB : ∀ q ∈ B, q.Prime ∧ 3*K < q ∧ q ≤ 4*K) :
    ((A.product B).image (fun (u : ℕ × ℕ) => 2 * (u.1 * u.2))).card = A.card * B.card := by
  rw [card_image_of_injOn (prime_rectangle_injective A B hA hB), product_eq_sprod, card_product]

theorem additive_energy_trivial (T : Finset ℕ) :
    (((T.product T).product (T.product T)).filter (fun u =>
      u.1.1 + u.1.2 = u.2.1 + u.2.2)).card ≤ T.card ^ 3 := by
  let U := T.product T
  let S := (U.product U).filter (fun u => u.1.1 + u.1.2 = u.2.1 + u.2.2)
  change S.card ≤ T.card ^ 3
  have h := card_le_card_of_injOn (s := S) (t := U.product T)
    (fun (u : (ℕ × ℕ) × (ℕ × ℕ)) => (u.1,u.2.1))
    (by
      intro u hu
      have hm := mem_product.mp (mem_filter.mp (show u ∈ S from hu)).1
      exact mem_product.mpr ⟨hm.1,(mem_product.mp hm.2).1⟩)
    (by
      intro u hu v hv he
      have h₁ : u.1 = v.1 := congrArg (fun w : (ℕ × ℕ) × ℕ => w.1) he
      have h₂ : u.2.1 = v.2.1 := congrArg (fun w : (ℕ × ℕ) × ℕ => w.2) he
      have hu' := (mem_filter.mp (show u ∈ S from hu)).2
      have hv' := (mem_filter.mp (show v ∈ S from hv)).2
      have h₃ : u.2.2 = v.2.2 := by rw [h₁, h₂] at hu'; omega
      exact Prod.ext h₁ (Prod.ext h₂ h₃))
  calc
    _ ≤ (U.product T).card := h
    _ = T.card ^ 3 := by simp [U, pow_succ]

theorem large_prime_divisors_le_two {K n : ℕ} (S : Finset ℕ)
    (hK : 0 < K) (hn : 0 < n) (hsize : n < K ^ 3)
    (hS : ∀ p ∈ S, p.Prime ∧ K ≤ p ∧ p ∣ n) : S.card ≤ 2 := by
  have hsub : S ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hS p hp).1, (hS p hp).2.2, hn.ne'⟩
  have hd : (∏ p ∈ S, p) ∣ n :=
    (prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n)
  have hprod : K ^ S.card ≤ ∏ p ∈ S, p := by
    simpa using (Finset.prod_le_prod (s := S) (f := fun _ : ℕ => K) (g := id)
      (fun p hp => (hS p hp).2.1))
  by_contra! h
  have hpow : K ^ 3 ≤ K ^ S.card := Nat.pow_le_pow_right hK (by omega)
  exact (not_le_of_gt hsize) (hpow.trans (hprod.trans (Nat.le_of_dvd hn hd)))

end RectangleEnergyLocal



namespace RectangleEnergyLocal

def signedFiber (P Q : Finset ℕ) (e n : ℤ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((P.product Q).product Q).filter (fun z =>
    (z.1.1 : ℤ) * ((z.1.2 : ℤ) + e * (z.2 : ℤ)) = n)

theorem signedFiber_card_le (P Q : Finset ℕ) (e n : ℤ) (he : e ≠ 0)
    (hP : ∀ p ∈ P, 0 < p) :
    (signedFiber P Q e n).card ≤ ((P.filter (fun p => p ∣ n.natAbs)).card) * Q.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun z => z.1) ?_ ?_
  · intro z hz
    obtain ⟨hm,hz'⟩ := mem_filter.mp (show z ∈ signedFiber P Q e n from hz)
    obtain ⟨hP',hQ'⟩ := mem_product.mp (mem_product.mp hm).1
    have hd : (z.1.1 : ℤ) ∣ n := ⟨(z.1.2 : ℤ) + e * z.2, hz'.symm⟩
    have hd' : z.1.1 ∣ n.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hP',hd'⟩,hQ'⟩
  · intro z hz w hw heq
    change z.1 = w.1 at heq
    obtain ⟨hm,hz'⟩ := mem_filter.mp (show z ∈ signedFiber P Q e n from hz)
    have hw' := (mem_filter.mp (show w ∈ signedFiber P Q e n from hw)).2
    have hp : (z.1.1 : ℤ) ≠ 0 := by
      exact_mod_cast (hP z.1.1 (mem_product.mp (mem_product.mp hm).1).1).ne'
    rw [← heq] at hw'
    have hh := mul_left_cancel₀ hp (hz'.trans hw'.symm)
    have hh' : e * (z.2 : ℤ) = e * (w.2 : ℤ) := by omega
    exact Prod.ext heq (by exact_mod_cast mul_left_cancel₀ he hh')

theorem signedFiber_card_le_mul (P Q : Finset ℕ) (e n : ℤ) (he : e ≠ 0)
    (hP : ∀ p ∈ P, 0 < p) :
    (signedFiber P Q e n).card ≤ P.card * Q.card :=
  (signedFiber_card_le P Q e n he hP).trans
    (Nat.mul_le_mul_right _ (card_filter_le _ _))

theorem nonzero_signedFiber_le {K : ℕ} (P Q : Finset ℕ) (e n : ℤ) (he : e ≠ 0)
    (hK : 0 < K) (hn : n ≠ 0) (hb : n.natAbs < K ^ 3)
    (hP : ∀ p ∈ P, p.Prime ∧ K ≤ p) :
    (signedFiber P Q e n).card ≤ 2 * Q.card := by
  refine (signedFiber_card_le P Q e n he (fun p hp => (hP p hp).1.pos)).trans ?_
  apply Nat.mul_le_mul_right
  apply large_prime_divisors_le_two _ hK (Int.natAbs_pos.mpr hn) hb
  intro p hp
  obtain ⟨hs,hd⟩ := mem_filter.mp hp
  exact ⟨(hP p hs).1,(hP p hs).2,hd⟩

theorem different_primes_unique_in_short_rectangle {p r K : ℕ} (hp : p.Prime)
    (hr : r.Prime) (hne : p ≠ r) (hKr : K ≤ r)
    {x x' y y' : ℕ}
    (hxx : ((x : ℤ) - x').natAbs < K)
    (he : (p : ℤ) * x - (r : ℤ) * y = (p : ℤ) * x' - (r : ℤ) * y') :
    x = x' ∧ y = y' := by
  have hh : (p : ℤ) * ((x : ℤ) - x') = (r : ℤ) * ((y : ℤ) - y') := by linarith
  have hprime : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have hdiv : (r : ℤ) ∣ (p : ℤ) * ((x : ℤ) - x') := ⟨_,hh⟩
  have hnot : ¬ (r : ℤ) ∣ (p : ℤ) := by
    intro h
    have h' : r ∣ p := by simpa using Int.natAbs_dvd_natAbs.mpr h
    exact hne ((Nat.dvd_prime hp).mp h' |>.resolve_left hr.ne_one).symm
  have hdx : (r : ℤ) ∣ (x : ℤ) - x' := (hprime.dvd_mul.mp hdiv).resolve_left hnot
  have hdx' : r ∣ ((x : ℤ) - x').natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdx
  have h0 : (x : ℤ) - x' = 0 := by
    by_contra hz
    have hh' := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hdx'
    omega
  have hxeq : x = x' := by omega
  rw [h0, mul_zero, eq_comm, mul_eq_zero] at hh
  rcases hh with hz | hh
  · exact ((by exact_mod_cast hr.ne_zero : (r : ℤ) ≠ 0) hz).elim
  · exact ⟨hxeq, by omega⟩

theorem rectangle_energy_le_M6 {K M : ℕ} (A B : Finset ℕ)
    (ha : A.card = M) (hb : B.card = M)
    (hA : ∀ p ∈ A, p.Prime ∧ K < p ∧ p ≤ 2*K)
    (hB : ∀ q ∈ B, q.Prime ∧ 3*K < q ∧ q ≤ 4*K) :
    let T := (A.product B).image (fun (u : ℕ × ℕ) => 2*(u.1*u.2))
    let U := T.product T
    ((U.product U).filter (fun u => u.1.1 + u.1.2 = u.2.1 + u.2.2)).card ≤ M ^ 6 := by
  intro T U
  have he := additive_energy_trivial T
  have hc : T.card = M * M := by simpa [T,ha,hb] using prime_rectangle_card A B hA hB
  simpa only [hc, show (M * M)^3 = M ^ 6 by ring] using he

theorem rectangle_energy_large_epsilon {K M : ℕ} (A B : Finset ℕ)
    (hK : 32 ≤ K) (hscale : M^25 ≤ K^3)
    (ha : A.card = M) (hb : B.card = M)
    (hA : ∀ p ∈ A, p.Prime ∧ K < p ∧ p ≤ 2*K)
    (hB : ∀ q ∈ B, q.Prime ∧ 3*K < q ∧ q ≤ 4*K)
    (ε : ℝ) (hε : (3 : ℝ) / 25 ≤ ε) :
    let T := (A.product B).image (fun (u : ℕ × ℕ) => 2*(u.1*u.2))
    let U := T.product T
    (((U.product U).filter (fun u => u.1.1 + u.1.2 = u.2.1 + u.2.2)).card : ℝ)^2
      ≤ (K : ℝ)^ε*(M : ℝ)^11 := by
  intro T U
  have hmk : (M : ℝ) ≤ (K : ℝ) ^ ε := by
    have hs : (M : ℝ)^25 ≤ (K : ℝ)^3 := by exact_mod_cast hscale
    have hcast : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    calc
      (M : ℝ) = ((M : ℝ)^25)^((1 : ℝ)/25) := by
        rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (M : ℝ))]
        norm_num
      _ ≤ ((K : ℝ)^3)^((1 : ℝ)/25) := Real.rpow_le_rpow (by positivity) hs (by norm_num)
      _ = (K : ℝ)^((3 : ℝ)/25) := by rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (K : ℝ))]; norm_num
      _ ≤ (K : ℝ)^ε := Real.rpow_le_rpow_of_exponent_le hcast hε
  have he := rectangle_energy_le_M6 A B ha hb hA hB
  have hE : (((U.product U).filter (fun u => u.1.1 + u.1.2 = u.2.1 + u.2.2)).card : ℝ) ≤
      (M : ℝ)^6 := by exact_mod_cast he
  calc
    _ ≤ ((M : ℝ)^6)^2 := by gcongr
    _ = (M : ℝ) * (M : ℝ)^11 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmk (by positivity)

end RectangleEnergyLocal


namespace RectangleEnergyLocal

theorem signed_repeated_factor_total_le {K : ℕ} (P Q V : Finset ℕ) (e : ℤ) (he : e ≠ 0)
    (hK : 0 < K) (hP : ∀ p ∈ P, p.Prime ∧ K ≤ p)
    (N : ℕ × ℕ → ℤ)
    (habs : ∀ i ∈ V.product V, (N i).natAbs < K^3)
    (hzero : ∀ i ∈ V.product V, N i = 0 → i.1 = i.2) :
    ((V.product V).sigma (fun i => signedFiber P Q e (N i))).card ≤
      2 * Q.card * V.card^2 + P.card * Q.card * V.card := by
  classical
  let W := V.product V
  let D := W.filter (fun i => i.1 = i.2)
  have hD : D.card ≤ V.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro a ha
      exact (mem_product.mp (mem_filter.mp (show a ∈ D from ha)).1).1
    · intro a ha b hb he'
      exact Prod.ext he' ((mem_filter.mp (show a ∈ D from ha)).2.symm.trans
        ((show a.1 = b.1 from he').trans (mem_filter.mp (show b ∈ D from hb)).2))
  change (W.sigma (fun i => signedFiber P Q e (N i))).card ≤ _
  rw [card_sigma]
  calc
    _ ≤ ∑ i ∈ W, (2 * Q.card + if i.1 = i.2 then P.card * Q.card else 0) := by
      refine sum_le_sum fun i hi => ?_
      by_cases hn : N i = 0
      · rw [ite_eq_left (hzero i hi hn)]
        exact (signedFiber_card_le_mul P Q e _ he (fun p hp => (hP p hp).1.pos)).trans
          (Nat.le_add_left _ _)
      · exact (nonzero_signedFiber_le P Q e _ he hK hn (habs i hi) hP).trans (Nat.le_add_right _ _)
    _ = W.card * (2 * Q.card) + D.card * (P.card * Q.card) := by
      rw [sum_add_distrib, ← sum_filter]
      simp [D]
    _ ≤ _ := by
      have hW : W.card = V.card^2 := by
        simp [W, product_eq_sprod, pow_two]
      rw [hW]
      have := Nat.mul_le_mul_right (P.card * Q.card) hD
      linarith [show V.card ^ 2 * (2 * Q.card) = 2 * Q.card * V.card ^ 2 by ring,
        show V.card * (P.card * Q.card) = P.card * Q.card * V.card by ring]

theorem repeated_factor_M5 {K M : ℕ} (P Q V : Finset ℕ) (e : ℤ) (he : e ≠ 0)
    (hK : 0 < K) (hP : ∀ p ∈ P, p.Prime ∧ K ≤ p)
    (hp : P.card = M) (hq : Q.card = M) (hv : V.card = M^2)
    (N : ℕ × ℕ → ℤ)
    (habs : ∀ i ∈ V.product V, (N i).natAbs < K^3)
    (hzero : ∀ i ∈ V.product V, N i = 0 → i.1 = i.2) :
    ((V.product V).sigma (fun i => signedFiber P Q e (N i))).card ≤ 2*M^5 + M^4 := by
  have h := signed_repeated_factor_total_le P Q V e he hK hP N habs hzero
  rw [hp,hq,hv] at h
  convert h using 1; ring

end RectangleEnergyLocal
