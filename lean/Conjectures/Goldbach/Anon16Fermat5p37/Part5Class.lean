import Conjectures.Goldbach.Anon16Fermat5p37.Part5Norm
import Conjectures.Goldbach.Anon16Fermat5p37.Part5Field

/- For a nonramified prime ideal P, write N for its norm. Frobenius on a
primitive root forces N to be 1 or -1 modulo 37. For odd N greater than
one the table alternates between 74k+73 and 74k+75. The only even prime
power to check is 2^18.

Codes below 3000 give a divisor ruling out a prime power. For the other
codes read the digits of t-3000 in base 39, least significant first, and
subtract one from each digit. Entries 0 through 18 denote 1 and the
eighteen traces ζ^i+ζ^(-i). Entries 19 through 37 give their negatives.
The list represents the sum x of these terms. The test certifies that
N divides the 22nd power of the absolute norm of x, and that the latter
norm lies strictly between zero and N². Thus one conjugate of x belongs
to P. Its principal ideal factors as P times an ideal of smaller norm. -/
noncomputable section
namespace F537Real.Table
open NumberField
open scoped NumberField nonZeroDivisors

theorem length_dec (n t : ℕ) : (dec n t).length ≤ n := by
  induction n generalizing t with
  | zero => simp [dec]
  | succ n ih =>
    rw [dec]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

theorem pp_dvd {n t : ℕ} (h : IsPrimePow n) (hb : n < 3476567)
    (ht : 1 < t) (hd : t ∣ n) : n ∣ t^22 := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp h
  have hpk : p ∣ t := by
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    exact dvd_pow_self _ (by intro hi;rw [hi,pow_zero] at ht;omega)
  have hle : k ≤ 22 := by
    by_contra! hgt
    have hx := (Nat.pow_le_pow_left hp.two_le 23).trans
      (Nat.pow_le_pow_right hp.pos (show 23 ≤ k by omega))
    omega
  exact (pow_dvd_pow _ hle).trans (pow_dvd_pow_of_dvd hpk _)

set_option maxHeartbeats 900000 in
theorem find_test (hall : Covered 0 93960) {n : ℕ}
    (hp : IsPrimePow n) (hb : n < 3476567)
    (hr : n % 37 = 1 ∨ n % 37 = 36) : ∃ t, test n t = true := by
  have hn : 1 < n := hp.one_lt
  by_cases he : 2 ∣ n
  · have hd := pp_dvd hp hb (by decide : 1 < 2) he
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hd
    have ht : i=18 := by
      exact (show ∀ j : Fin 23, 1 < 2^j.val → (2^j.val % 37 = 1 ∨ 2^j.val % 37 = 36) →
        j.val = 18 by decide +kernel) ⟨i,by omega⟩ hn hr
    subst i
    exact ⟨3040,by decide +kernel⟩
  have eq : n = 74*((n/37-1)/2)+73+2*((n/37-1) % 2) := by omega
  rw [eq]
  exact hall (n/37-1) (Nat.zero_le _) (by omega)

theorem witness (hall : Covered 0 93960) {n : ℕ}
    (hp : IsPrimePow n) (hb : n < 3476567)
    (hr : n % 37 = 1 ∨ n % 37 = 36) :
    ∃ x : R, 0 < (Algebra.norm ℤ x).natAbs ∧
      (Algebra.norm ℤ x).natAbs < n*n ∧ n ∣ (Algebra.norm ℤ x).natAbs^22 := by
  obtain ⟨t,ht⟩ := find_test hall hp hb hr
  unfold test at ht
  split at ht
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at ht
    exact False.elim (ht.2 (Nat.mod_eq_zero_of_dvd
      (pp_dvd hp hb ht.1.1 (Nat.dvd_of_mod_eq_zero ht.1.2))))
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
    rw [magnitude (code t) (length_dec 10 _)] at ht
    exact ⟨elt (code t),ht.1.1,ht.1.2,Nat.dvd_of_mod_eq_zero ht.2⟩

theorem reduction (hall : Covered 0 93960) (P : Ideal R) (hP : P.IsPrime)
    (h0 : P ≠ 0) (hb : P.absNorm < 3476567) :
    ∃ x ∈ P, 0 < (Algebra.norm ℤ x).natAbs ∧
      (Algebra.norm ℤ x).natAbs < P.absNorm*P.absNorm := by
  have hmax := hP.isMaximal h0
  let _ := Ideal.Quotient.field P
  have hcard := Ideal.absNorm_eq_natCard P
  let _ : Finite (R ⧸ P) := Nat.finite_of_card_ne_zero (by
    rw [←hcard]; exact Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_of_ne_zero h0))
  let _ := Fintype.ofFinite (R ⧸ P)
  rw [Nat.card_eq_fintype_card] at hcard
  by_cases hl : lam ∈ P
  · have eq : Ideal.span {lam}=P :=
      (Ideal.isPrime_span_singleton_of_prime lam_prime).isMaximal
        (by simpa using lam_prime.ne_zero) |>.eq_of_le hP.ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr hl)
    refine ⟨lam,hl,?_⟩
    rw [←Ideal.absNorm_span_singleton,←eq,lam_norm]
    decide
  have hr := Bounds.residue (Ideal.Quotient.mk P) (fun e => hl
    (Ideal.Quotient.eq_zero_iff_mem.mp e))
  obtain ⟨x,hpos,hlt,hd⟩ := witness hall
    (by rw [hcard];exact FiniteField.isPrimePow_card _) hb (by rw [hcard];exact hr)
  have hm : (Algebra.norm ℤ x : R) ∈ P := by
    apply hP.mem_of_pow_mem 22
    rw [←Int.cast_pow]
    have hd' : (P.absNorm:ℤ) ∣ (Algebra.norm ℤ x)^22 := by
      rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast];exact hd
    obtain ⟨m,hm⟩ := hd'
    rw [hm,Int.cast_mul,Int.cast_natCast]
    exact Ideal.mul_mem_right _ _ P.absNorm_mem
  rw [prod_act] at hm
  obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
  refine ⟨act i x,hi,?_⟩
  rw [norm_act]
  exact ⟨hpos,hlt⟩

set_option maxHeartbeats 600000 in
theorem principal (hall : Covered 0 93960) (n : ℕ) (hb : n < 3476567)
    (I : (Ideal R)⁰) (hn : (I:Ideal R).absNorm = n) :
    Submodule.IsPrincipal (I:Ideal R) := by
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    rw [←Ideal.mem_isPrincipalSubmonoid_iff,
      ←Ideal.prod_normalizedFactors_eq_self (nonZeroDivisors.coe_ne_zero I)]
    refine Submonoid.multiset_prod_mem _ _ (fun P hp => Ideal.mem_isPrincipalSubmonoid_iff.mpr ?_)
    have hP := ((Ideal.mem_normalizedFactors_iff (nonZeroDivisors.coe_ne_zero I)).mp hp).1
    have hd : P.absNorm ∣ n := by
      rw [←hn]
      exact map_dvd Ideal.absNorm (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp)
    have hle := Nat.le_of_dvd (hn ▸ Ideal.absNorm_pos_of_nonZeroDivisors I : 0 < n) hd
    by_cases h0 : P = 0
    · simp [h0,bot_isPrincipal]
    obtain ⟨x,hx,hpos,hlt⟩ := reduction hall P hP h0 (hle.trans_lt hb)
    obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hx)
    rw [←Ideal.absNorm_span_singleton,hJ,map_mul] at hpos hlt
    have hJlt : J.absNorm < P.absNorm := Nat.lt_of_mul_lt_mul_left hlt
    have hJn : J.absNorm < n := hJlt.trans_le hle
    have hj0 : J ∈ (Ideal R)⁰ := Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mp
      (Nat.pos_of_mul_pos_left hpos)
    have hj := ih J.absNorm hJn (hJn.trans hb) ⟨J,hj0⟩ rfl
    rw [←ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero h0)]
    have hclass : ClassGroup.mk0 ⟨P,mem_nonZeroDivisors_of_ne_zero h0⟩ =
        (ClassGroup.mk0 ⟨J,hj0⟩)⁻¹ :=
      ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨x,by
        intro e
        rw [←map_mul,←hJ,e] at hpos
        simp at hpos,hJ.symm⟩
    rw [hclass,(ClassGroup.mk0_eq_one_iff hj0).mpr hj,inv_one]

theorem pid (hall : Covered 0 93960) : IsPrincipalIdealRing R := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le
  intro I hI
  have hb := hI.trans_lt Bounds.bound
  exact principal hall _ (by exact_mod_cast hb) I rfl

end F537Real.Table
