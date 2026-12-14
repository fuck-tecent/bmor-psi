import Mathlib


namespace Envelope
open Finset

theorem fold (q N : ℕ) (hq : q.Prime) (h3 : 3 ≤ q) :
    ∃ B : Finset (ZMod q), 2*B.card+1 ≤ q ∧
      ∀ x : ℕ, x ≤ N → ¬ q ∣ x → ¬ q ∣ N-x →
        ((x*(N-x) % q:ℕ):ZMod q) ∈ B := by
  classical
  let n := N  %  q
  let A := Finset.Ioc 0 (n/2) ∪ Finset.Ioc n ((q+n)/2)
  let f := fun r : ℕ => (r : ZMod q) * ((N : ZMod q) - r)
  refine ⟨A.image f, ?_, ?_⟩
  · obtain ⟨k,hk⟩ := hq.odd_of_ne_two (by omega)
    have hn : n < q := Nat.mod_lt _ hq.pos
    have hc : (A.image f).card ≤ A.card := Finset.card_image_le
    have hb : A.card ≤ (Finset.Ioc 0 (n/2)).card + (Finset.Ioc n ((q+n)/2)).card :=
      Finset.card_union_le _ _
    rw [Nat.card_Ioc,Nat.card_Ioc] at hb
    omega
  · intro x hx h1 h2
    let u := x  %  q
    let v := (N-x)  %  q
    have hu : u < q := Nat.mod_lt _ hq.pos
    have hv : v < q := Nat.mod_lt _ hq.pos
    have hu0 : u ≠ 0 := mt Nat.dvd_of_mod_eq_zero h1
    have hv0 : v ≠ 0 := mt Nat.dvd_of_mod_eq_zero h2
    have hsum : (u+v) % q = n := by
      unfold u v n
      rw [← Nat.add_mod, Nat.add_sub_of_le hx]
    have hm : min u v ∈ A := by
      simp only [A, Finset.mem_union, Finset.mem_Ioc]
      by_cases hl : u+v < q
      · rw [Nat.mod_eq_of_lt hl] at hsum
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : q ≤ u+v),
          Nat.mod_eq_of_lt (by omega : u+v-q < q)] at hsum
        omega
    refine Finset.mem_image.mpr ⟨min u v, hm, ?_⟩
    rcases le_total u v with hl|hl
    · rw [min_eq_left hl]
      simp only [f, u, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub hx]
    · rw [min_eq_right hl]
      simp only [f, v, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub hx]
      ring

end Envelope


namespace Envelope

theorem poly (q N : ℕ) (S : Finset ℕ) (hq : q.Prime)
    (h : ∀ P : Polynomial (ZMod q), P ≠ 0 → P.natDegree^2 ≤ q →
      let T := S.filter fun x => P.eval ((x*(N-x) % q:ℕ):ZMod q) = 0
      (q:ℝ)*T.card ≤ 2*(P.natDegree:ℝ)*(S.card:ℝ) +
        (P.natDegree:ℝ)*Real.sqrt ((N:ℝ)*q)*Real.log N)
    (b : ZMod q) :
    (q:ℝ)*((S.filter fun x => ((x*(N-x) % q:ℕ):ZMod q) = b).card:ℝ) ≤
      2*(S.card:ℝ)+Real.sqrt ((N:ℝ)*q)*Real.log N := by
  let : Fact q.Prime := ⟨hq⟩
  have hd : (Polynomial.X - Polynomial.C b).natDegree ^ 2 ≤ q := by
    rw [Polynomial.natDegree_X_sub_C, one_pow]
    exact hq.one_lt.le
  simpa only [Polynomial.natDegree_X_sub_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero, Nat.cast_one, one_mul, mul_one] using
      h (Polynomial.X - Polynomial.C b) (Polynomial.X_sub_C_ne_zero b) hd

end Envelope


namespace Envelope

theorem upper (q N : ℕ) (S : Finset ℕ) (B : Finset (ZMod q)) (hN : 1 ≤ N)
    (hp : ∀ x ∈ S, x ≤ N ∧ Nat.Prime x ∧ Nat.Prime (N-x))
    (h3 : 3 ≤ q) (hc : 2*B.card+1 ≤ q)
    (hb : ∀ x : ℕ, x ≤ N → ¬ q ∣ x → ¬ q ∣ N-x → ((x*(N-x) % q:ℕ):ZMod q) ∈ B)
    (ht : ∀ b : ZMod q, (q:ℝ)*((S.filter fun x => ((x*(N-x) % q:ℕ):ZMod q) = b).card:ℝ) ≤
      2*(S.card:ℝ)+Real.sqrt ((N:ℝ)*q)*Real.log N) :
    (S.card:ℝ) ≤ 2*q + q*Real.sqrt ((N:ℝ)*q)*Real.log N := by
  classical
  let A := fun b : ZMod q => S.filter fun x : ℕ => ((x*(N-x) % q:ℕ):ZMod q) = b
  have sub : S ⊆ insert q (insert (N-q) (B.biUnion A)) := by
    intro x hx
    obtain ⟨hxn, px, py⟩ := hp x hx
    by_cases hxq : q ∣ x
    · have e := (Nat.dvd_prime px).mp hxq
      exact Finset.mem_insert.mpr (Or.inl (by omega))
    apply Finset.mem_insert.mpr
    right
    by_cases hyq : q ∣ N-x
    · have e := (Nat.dvd_prime py).mp hyq
      exact Finset.mem_insert.mpr (Or.inl (by omega))
    apply Finset.mem_insert.mpr
    right
    exact Finset.mem_biUnion.mpr ⟨_,hb x hxn hxq hyq, Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  have hnat : S.card ≤ 2 + ∑ b ∈ B, (A b).card := by
    have h₁ := Finset.card_le_card sub
    have h₂ := Finset.card_insert_le q (insert (N-q) (B.biUnion A))
    have h₃ := Finset.card_insert_le (N-q) (B.biUnion A)
    have h₄ : (B.biUnion A).card ≤ ∑ b ∈ B, (A b).card := Finset.card_biUnion_le
    omega
  have hreal : (S.card:ℝ) ≤ 2 + ∑ b ∈ B, ((A b).card:ℝ) := by exact_mod_cast hnat
  let E := Real.sqrt ((N:ℝ)*q)*Real.log N
  have hE : 0 ≤ E := mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by exact_mod_cast hN))
  have hsum : (q:ℝ)*S.card ≤ q*2 + (B.card:ℝ)*(2*S.card+E) := by
    calc
      _ ≤ (q:ℝ)*(2 + ∑ b ∈ B, ((A b).card:ℝ)) :=
        mul_le_mul_of_nonneg_left hreal (by positivity)
      _ = (q:ℝ)*2 + ∑ b ∈ B, (q:ℝ)*((A b).card:ℝ) := by rw [mul_add, Finset.mul_sum]
      _ ≤ (q:ℝ)*2 + ∑ _b ∈ B, (2*(S.card:ℝ)+E) :=
        by gcongr; exact ht _
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbq : (B.card:ℝ) ≤ q := by exact_mod_cast (show B.card ≤ q by omega)
  have hcq : 2*(B.card:ℝ)+1 ≤ q := by exact_mod_cast hc
  have he := mul_le_mul_of_nonneg_right hbq hE
  have hs := mul_le_mul_of_nonneg_right hcq (Nat.cast_nonneg (α := ℝ) S.card)
  rw [mul_assoc (q:ℝ)]
  change (S.card:ℝ) ≤ 2*q + q*E
  linarith only [he, hs, hsum]

end Envelope


namespace Envelope

theorem dense (q : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ q^2 ≤ p ∧ 2*p ≤ q^4) (hn : P.Nonempty) :
    ∃ N : ℕ, Even N ∧ q^2 ≤ N ∧ N ≤ q^4 ∧
      P.card^2 ≤ (q^4+1)*((Finset.Icc (1:ℕ) (N-1)).filter fun x =>
        Nat.Prime x ∧ Nat.Prime (N-x)).card := by
  let D := P.product P
  let f (t : ℕ × ℕ) := t.1 + t.2
  let S := D.image f
  let F (N : ℕ) := D.filter fun t => f t = N
  have bd (N : ℕ) (hN : N ∈ S) : Even N ∧ q^2 ≤ N ∧ N ≤ q^4 := by
    obtain ⟨⟨p,r⟩,hpr,rfl⟩ := Finset.mem_image.mp hN
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hpr
    obtain ⟨h1,h2,h3,h4⟩ := hp p ha
    obtain ⟨k1,k2,k3,k4⟩ := hp r hb
    change Even (p+r) ∧ q^2 ≤ p+r ∧ p+r ≤ q^4
    exact ⟨(h1.odd_of_ne_two (by omega)).add_odd (k1.odd_of_ne_two (by omega)),
      by omega, by omega⟩
  have hS : S.Nonempty := (hn.product hn).image f
  obtain ⟨N,hN,hmax⟩ := Finset.exists_max_image S (fun n => (F n).card) hS
  obtain ⟨he,hl,hu⟩ := bd N hN
  refine ⟨N,he,hl,hu,?_⟩
  let B := (Finset.Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
  have hF : (F N).card ≤ B.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro t ht
      obtain ⟨htD,htf⟩ := Finset.mem_filter.mp ht
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp htD
      obtain ⟨ha,hb,_⟩ := hp _ h1
      obtain ⟨hc,hd,_⟩ := hp _ h2
      change t.1+t.2 = N at htf
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,ha,?_⟩
      rwa [show N-t.1 = t.2 by omega]
    · intro t ht u hv heq
      have h1 : t.1+t.2 = N := (Finset.mem_filter.mp ht).2
      have h2 : u.1+u.2 = N := (Finset.mem_filter.mp hv).2
      exact Prod.ext heq (by omega)
  have hsize : S.card ≤ q^4+1 := by
    rw [← Finset.card_range (q^4+1)]
    apply Finset.card_le_card
    exact fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (bd n hn).2.2)
  have cover : D ⊆ S.biUnion F := by
    intro t ht
    exact Finset.mem_biUnion.mpr ⟨f t,Finset.mem_image_of_mem f ht,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
  calc
    P.card^2 = D.card := by simp [D,pow_two]
    _ ≤ (S.biUnion F).card := Finset.card_le_card cover
    _ ≤ ∑ n ∈ S, (F n).card := Finset.card_biUnion_le
    _ ≤ ∑ _n ∈ S, (F N).card := Finset.sum_le_sum hmax
    _ = S.card * (F N).card := by simp
    _ ≤ (q^4+1)*B.card := Nat.mul_le_mul hsize hF

end Envelope


namespace Envelope
open Filter Finset

theorem lower : ∀ᶠ q : ℕ in Filter.atTop, ∃ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ 2 < p ∧ q^2 ≤ p ∧ 2*p ≤ q^4) ∧
    (q:ℝ)^4 ≤ 1000 * Real.log (q:ℝ) * P.card := by
  filter_upwards [eventually_ge_atTop 100] with q hq
  let n := q^4/2
  let P := (Nat.primesLE n).filter (fun p => q^2 ≤ p)
  have hq4 : 100^4 ≤ q^4 := Nat.pow_le_pow_left hq _
  have hn : 7 ≤ n := by unfold n; omega
  refine ⟨P, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpr, hlow⟩ := mem_filter.mp hp
    obtain ⟨hupper, hpri⟩ := Nat.mem_primesLE.mp hpr
    have hq2 : 100^2 ≤ q^2 := Nat.pow_le_pow_left hq _
    unfold n at hupper
    exact ⟨hpri, by omega, hlow, by omega⟩
  have hsub : Nat.primesLE n ⊆ P ∪ range (q^2) := by
    intro p hp
    rcases le_or_gt (q^2) p with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    · exact mem_union_right _ (mem_range.mpr h)
  have hc : n.primeCounting ≤ P.card + q^2 := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    simpa using (card_le_card hsub).trans (card_union_le P (range (q^2)))
  have hcr : (n.primeCounting:ℝ) ≤ P.card + (q:ℝ)^2 := by exact_mod_cast hc
  have hqn : (q:ℝ)^4 ≤ 3*(n:ℝ) := by
    exact_mod_cast (show q^4 ≤ 3*n by unfold n; omega)
  have hqr : (100:ℝ) ≤ q := by exact_mod_cast hq
  have hn0 : (0:ℝ) < n := by positivity
  have hl : Real.log n ≤ 4*Real.log q := by
    have hle : (n:ℝ) ≤ (q:ℝ)^4 := by exact_mod_cast Nat.div_le_self (q^4) 2
    simpa [Real.log_pow] using Real.log_le_log hn0 hle
  have hlq : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by linarith)
  have hhalf : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmain : (n:ℝ)*(1/2) ≤ (P.card + (q:ℝ)^2) * (4*Real.log q) := by
    calc
      _ ≤ (n:ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hhalf hn0.le
      _ ≤ _ := Chebyshev.psi_ge_of_seven_le hn
      _ ≤ _ := Chebyshev.psi_le_primeCounting_mul_log n
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcr (by positivity)
  have hsmall : (q:ℝ)^2 * Real.log (q:ℝ) ≤ (q:ℝ)^2 * q :=
    mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
  have hbig := mul_le_mul_of_nonneg_right hqr (show 0 ≤ (q:ℝ)^3 by positivity)
  linarith [show (0:ℝ) ≤ (q:ℝ)^4 by positivity]

end Envelope

namespace Envelope
open Filter Real

theorem impossible : ∀ᶠ q : ℕ in Filter.atTop, ∀ N p s : ℕ,
    q^2 ≤ N → N ≤ q^4 →
    (q:ℝ)^4 ≤ 1000 * Real.log (q:ℝ) * p →
    p^2 ≤ (q^4+1)*s →
    (s:ℝ) ≤ 2*q + q*Real.sqrt ((N:ℝ)*q)*Real.log N → False := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ) < 1/24000000)
  filter_upwards [hnat.eventually (eventually_ge_atTop 1),
    hnat.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    hnat.eventually hl] with q hq hL hsmall
  intro N p s hN hN' hp hs hs'
  let Q := (q:ℝ)
  let L := Real.log Q
  change 1 ≤ Q at hq
  change 1 ≤ L at hL
  have hQ : 0 < Q := by linarith
  have hL0 : 0 < L := by linarith
  have hl3 : L^3 ≤ 1/24000000 * Real.sqrt Q := by
    rw [Real.sqrt_eq_rpow]
    change ‖L ^ ((3:ℕ):ℝ)‖ ≤ 1/24000000 * ‖Q ^ (1/2:ℝ)‖ at hsmall
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hL0.le 3),
      abs_of_nonneg (Real.rpow_nonneg hQ.le (1/2:ℝ))] at hsmall
    exact hsmall
  have hNlo : Q^2 ≤ (N:ℝ) := by unfold Q; exact_mod_cast hN
  have hNup : (N:ℝ) ≤ Q^4 := by unfold Q; exact_mod_cast hN'
  have hNpos : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hNlo
  have hlogN : Real.log N ≤ 4*L := by
    have h := Real.log_le_log hNpos hNup
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hsqrt : Real.sqrt ((N:ℝ)*Q) ≤ Q^2 * Real.sqrt Q := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow,Real.sq_sqrt hQ.le,← pow_mul]
    exact mul_le_mul_of_nonneg_right hNup hQ.le
  have hsq1 : 1 ≤ Real.sqrt Q := by simpa using Real.sqrt_le_sqrt hq
  have hprod : 1 ≤ Q^2 * Real.sqrt Q * L :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) hsq1) hL
  have hsup : (s:ℝ) ≤ 6*Q^3 * Real.sqrt Q * L := by
    apply hs'.trans
    calc
      _ ≤ 2*Q * (Q^2 * Real.sqrt Q * L) + Q*(Q^2 * Real.sqrt Q)*(4*L) := by
        apply add_le_add
        · exact le_mul_of_one_le_right (by positivity) hprod
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hQ.le) hlogN
            (Real.log_nonneg ((one_le_pow₀ hq).trans hNlo)) (by positivity)
      _ = _ := by ring
  have hp2 : (p:ℝ)^2 ≤ (Q^4+1)*(s:ℝ) := by unfold Q; exact_mod_cast hs
  have htop : Q^8 ≤ Q^8 / 2 := by
    calc
      _ = (Q^4)^2 := by ring
      _ ≤ (1000 * L * (p:ℝ))^2 := pow_le_pow_left₀ (by positivity) hp 2
      _ = (1000 * L)^2 * (p:ℝ)^2 := by ring
      _ ≤ (1000 * L)^2 * ((Q^4+1)*(s:ℝ)) := mul_le_mul_of_nonneg_left hp2 (by positivity)
      _ ≤ (1000 * L)^2 * ((2*Q^4)*(6*Q^3 * Real.sqrt Q * L)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (by linarith only [one_le_pow₀ (n:=4) hq]) hsup (by positivity) (by positivity)) (by positivity)
      _ = 12000000*Q^7 * Real.sqrt Q * L^3 := by ring
      _ ≤ 12000000*Q^7 * Real.sqrt Q * (1/24000000 * Real.sqrt Q) :=
        mul_le_mul_of_nonneg_left hl3 (by positivity)
      _ = Q^8 / 2 := by
        rw [show 12000000*Q^7 * Real.sqrt Q * (1/24000000 * Real.sqrt Q) =
          Q^7 * (Real.sqrt Q)^2 / 2 by ring, Real.sq_sqrt hQ.le]
        ring
  linarith only [htop, pow_pos hQ 8]
end Envelope

theorem Conjectures.Cuts.Refute550fffef46e73dca99b29445 : ¬ (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    ∀ q : ℕ, Nat.Prime q → N ≤ q^4 → q^2 ≤ N →
    let U := fun x : ℕ => x*(N-x) % q
    let A := (Finset.range q).filter fun a => a ≠ 0 ∧ a ≠ N % q
    let B := A.image U
    let C := fun b : ℕ => (((S.filter fun x => U x=b).card):ℝ)
    ∀ P : Polynomial (ZMod q), P ≠ 0 → P.natDegree^2 ≤ q →
     let T := S.filter fun x => P.eval (U x : ZMod q) = 0
     (q:ℝ)*T.card ≤ 2*(P.natDegree:ℝ)*M + (P.natDegree:ℝ)*Real.sqrt ((N:ℝ)*q)*L) := by
  classical
  rintro ⟨n, hn⟩
  obtain ⟨Q,hQ⟩ := Filter.eventually_atTop.mp (Envelope.lower.and Envelope.impossible)
  obtain ⟨q, hq, hpr⟩ := Nat.exists_infinite_primes (max 3 (max n Q))
  have h3 : 3 ≤ q := by omega
  have hq2 : q ≤ q^2 := by nlinarith
  obtain ⟨⟨P,hP,hpc⟩,hi⟩ := hQ q (by omega)
  have hne : P.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero, mul_zero] at hpc
    have hqp : 0 < (q:ℝ) := by exact_mod_cast hpr.pos
    exact (not_lt.mpr hpc) (by positivity)
  obtain ⟨N, heven, hlo, hhi, hcount⟩ := Envelope.dense q P hP hne
  let S := (Finset.Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
  have hs : ∀ x ∈ S, x ≤ N ∧ Nat.Prime x ∧ Nat.Prime (N-x) := by
    intro x hx
    obtain ⟨hI,hx'⟩ := Finset.mem_filter.mp hx
    exact ⟨le_trans (Finset.mem_Icc.mp hI).2 (Nat.sub_le _ _),hx'⟩
  obtain ⟨B,hB,hb⟩ := Envelope.fold q N hpr h3
  apply hi N P.card S.card hlo hhi hpc hcount
  apply Envelope.upper q N S B (by omega) hs h3 hB hb
  exact Envelope.poly q N S hpr (hn N (by omega) heven q hpr hhi hlo)
