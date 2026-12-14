import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RAliasReduction
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrbitHead

/-! Adapted from the Goldbach-Proofs contributors’ #2753,
BlueLinnikSubpowerTripleVariance.AliasNodes (Apache-2.0).
The local Fourier expansion uses the Ramanujan sum evaluation and
period conventions of yanze6767’s Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8.
-/

noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators ComplexConjugate

def slotChar (q a : ℕ) {Q : ℕ} [NeZero Q] (x : ZMod Q) : ℂ :=
  phase ((x.val:ℝ)*((a:ℝ)/q))

private theorem slot_phase {q : ℕ} [NeZero q] (a r : ℕ) :
    phase ((r:ℝ)*((a:ℝ)/q)) = ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q)) := by
  rw [show (a : ZMod q) * (r : ZMod q) = (((a : ℤ) * r : ℤ) : ZMod q) by
    push_cast; rfl, ZMod.stdAddChar_coe]
  unfold phase
  push_cast
  congr 1
  ring

theorem slotChar_std {q Q : ℕ} [NeZero Q] [NeZero q] (h : q ∣ Q) (a : ℕ) (x : ZMod Q) :
    slotChar q a x = ZMod.stdAddChar ((a:ZMod q)*ZMod.castHom h (ZMod q) x) := by
  rw [slotChar,slot_phase]
  have he : ZMod.castHom h (ZMod q) x = (x.val:ZMod q) := by
    simpa only [map_natCast] using congrArg (ZMod.castHom h (ZMod q))
      (ZMod.natCast_zmod_val x).symm
  rw [he]

theorem slotChar_natCast {q Q : ℕ} [NeZero Q] (h : q ∣ Q) (a r : ℕ) :
    slotChar q a (r : ZMod Q) = phase ((r:ℝ)*((a:ℝ)/q)) := by
  let : NeZero q := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) h⟩
  rw [slotChar_std h,map_natCast,slot_phase]

theorem slotChar_add {q Q : ℕ} [NeZero Q] (h : q ∣ Q) (a : ℕ) (x y : ZMod Q) :
    slotChar q a (x+y) = slotChar q a x * slotChar q a y := by
  let : NeZero q := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) h⟩
  rw [slotChar_std h,map_add,mul_add,AddChar.map_add_eq_mul,slotChar_std h,slotChar_std h]

theorem slotChar_sub {q Q : ℕ} [NeZero Q] (h : q ∣ Q) (a : ℕ) (x y : ZMod Q) :
    slotChar q a (x-y) = slotChar q a x * conj (slotChar q a y) := by
  let : NeZero q := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) h⟩
  rw [slotChar_std h,map_sub,mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj,slotChar_std h,slotChar_std h]

theorem slotChar_two {q Q : ℕ} [NeZero Q] (h : q ∣ Q) (a : ℕ) {d : ℕ} (t : Fin d) :
    slotChar q a ((2:ZMod Q)^t.val) = orbitChar d q a t := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat,orbitChar] using slotChar_natCast h a (2^t.val)

theorem slotChar_sum {q Q : ℕ} [NeZero Q] (h : q ∣ Q) (a : ℕ)
    {ι : Type*} (s : Finset ι) (f : ι → ZMod Q) :
    slotChar q a (∑ i ∈ s, f i) = ∏ i ∈ s, slotChar q a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [slotChar,phase]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,slotChar_add h,ih]

private theorem totient_prod_sqfree {q : ℕ} (hs : Squarefree q) :
    (q.totient:ℂ) = ∏ p ∈ q.primeFactors, ((p:ℂ)-1) := by
  have he := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hs,mul_comm] at he
  rw [Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs.ne_zero) he, Nat.cast_prod]
  exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,
    Nat.cast_one]

private def slotFactor (r p : ℕ) : ℂ :=
  ((-1:ℂ)/((p:ℂ)-1)) * ((if p ∣ r then (p:ℂ) else 0)-1)

private theorem slot_factor {q : ℕ} (hs : Squarefree q) (r : ℕ) :
    ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) * reducedTwist q r =
      ∏ p ∈ q.primeFactors, slotFactor r p := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hs,
    ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hs.ne_zero).mpr hs,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, Int.cast_pow, Int.cast_neg,
    Int.cast_one, ← prod_const, totient_prod_sqfree hs,reducedTwist_squarefree hs]
  simp only [slotFactor,prod_mul_distrib,prod_div_distrib,Int.natAbs_natCast]

theorem baseWeight_fourier {Q : ℕ} [NeZero Q] (hs : Squarefree Q) (x : ZMod Q) :
    (baseWeight Q x:ℂ) = ∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q,
      ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) * slotChar q a x := by
  have hprod : (∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q,
      ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) * slotChar q a x) =
      ∏ p ∈ Q.primeFactors, (1 + slotFactor x.val p) := by
    rw [prod_one_add,← Nat.divisors_filter_squarefree_of_squarefree hs,
      Nat.sum_divisors_filter_squarefree hs.ne_zero,Nat.factors_eq]
    refine sum_congr rfl fun t ht => ?_
    have ht' : t ⊆ Q.primeFactors := mem_powerset.mp ht
    have hd : (∏ p ∈ t, p) ∣ Q :=
      (prod_dvd_prod_of_subset t _ (fun p => p) ht').trans (Nat.prod_primeFactors_dvd _)
    rw [Finset.prod_val,Function.id_def,← mul_sum]
    have he (q : ℕ) : ∑ a ∈ openNumerators q, slotChar q a x = reducedTwist q x.val := by
      unfold reducedTwist
      simp only [Int.cast_natCast]
      rfl
    rw [he,slot_factor (hs.squarefree_of_dvd hd),
      Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (ht' hp))]
  rw [hprod, baseWeight]
  have hu : IsUnit x ↔ x.val.Coprime Q := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  have hne (p : ℕ) (hp : p ∈ Q.primeFactors) : (p:ℂ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_one)
  split_ifs with h
  · rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,
      totient_prod_sqfree hs,show (Q:ℂ) = ∏ p ∈ Q.primeFactors, (p:ℂ) by
        rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs],← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hnd : ¬ p ∣ x.val := fun hh => Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,Nat.prime_of_mem_primeFactors hp,hh,Nat.dvd_of_mem_primeFactors hp⟩ (hu.mp h)
    rw [slotFactor,ite_eq_right hnd]
    have hn := hne p hp
    field_simp
    ring
  · obtain ⟨p,hp,hx,hQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp (mt hu.mpr h)
    have hp' : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hQ,hs.ne_zero⟩
    rw [Complex.ofReal_zero]
    symm
    refine prod_eq_zero hp' ?_
    rw [slotFactor,ite_eq_left hx,div_mul_cancel₀ _ (hne p hp')]
    ring

private theorem slot_sum_period {q d : ℕ} [NeZero q] [NeZero d]
    (ho : Odd q) (h2 : 2 ^ d ≡ 1 [MOD q]) (a : ℕ) :
    (∑ k ∈ range d, ZMod.stdAddChar ((a:ZMod q)*2^k)) / (d:ℂ) = oddOrbitLimit q a := by
  let h := orderOf (2:ZMod q)
  let F (k : ℕ) := ZMod.stdAddChar ((a : ZMod q)*2^k)
  have he : F h = F 0 := by
    unfold F h
    rw [pow_orderOf_eq_one, pow_zero]
  have hs := sum_range_succ' F h
  rw [sum_range_succ, he] at hs
  rw [AliasPack.odd_eq_period ho (h := h) rfl, ← add_right_cancel hs]
  have hd : h ∣ d := orderOf_dvd_iff_pow_eq_one.mpr (by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ q).mpr h2)
  have rep (m : ℕ) : (∑ k ∈ range (h*m), F k) = (m:ℂ) * ∑ k ∈ range h, F k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
      rw [add_right_inj]
      refine sum_congr rfl fun k _ => ?_
      unfold F h
      rw [pow_add,pow_mul,pow_orderOf_eq_one,one_pow,one_mul]
  obtain ⟨m,hm⟩ := hd
  have hm' : m ≠ 0 := by
    intro hz
    exact (NeZero.ne d) (by rw [hm,hz,mul_zero])
  change (∑ k ∈ range d, F k) / (d:ℂ) = _
  rw [hm,rep m,Nat.cast_mul,mul_comm (h:ℂ),
    mul_div_mul_left _ _ (show (m:ℂ) ≠ 0 by exact_mod_cast hm')]

theorem orbitChar_mean {q d : ℕ} [NeZero d] (ho : Odd q)
    (h2 : 2 ^ d ≡ 1 [MOD q]) (a : ℕ) :
    (𝔼 t, orbitChar d q a t) = oddOrbitLimit q a := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  have he (t : Fin d) : orbitChar d q a t = ZMod.stdAddChar ((a:ZMod q)*2^t.val) := by
    simpa only [orbitChar,Nat.cast_pow,Nat.cast_ofNat] using slot_phase (q:=q) a (2^t.val)
  simp_rw [expect_eq_sum_div_card,he,card_univ,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => ZMod.stdAddChar ((a:ZMod q)*2^k))]
  exact slot_sum_period ho h2 a

theorem expect_fin_product {d : ℕ} (n : ℕ) (f : Fin d → ℂ) :
    (𝔼 u : Fin n → Fin d, ∏ k, f (u k)) = (𝔼 t, f t)^n := by
  have he := Fintype.prod_sum (fun (_ : Fin n) => f)
  simp only [prod_const,card_univ,Fintype.card_fin] at he
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,← he,div_pow]
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

private theorem avg_slot_char {Q q d : ℕ} [NeZero Q] [NeZero d]
    (h : q ∣ Q) (ho : Odd Q) (h2 : 2 ^ d ≡ 1 [MOD Q]) (a n m : ℕ) (r : ZMod Q)
    (z : ℂ) :
    (𝔼 u : Fin n → Fin d, 𝔼 v : Fin m → Fin d,
      z * slotChar q a (r + (∑ k, (2:ZMod Q)^(u k).val) -
        (∑ k, (2:ZMod Q)^(v k).val))) =
      z * slotChar q a r * (oddOrbitLimit q a ^ n * conj (oddOrbitLimit q a) ^ m) := by
  have hh (l : ℕ) :
      (𝔼 u : Fin l → Fin d, ∏ k, orbitChar d q a (u k)) = oddOrbitLimit q a ^ l := by
    rw [expect_fin_product,orbitChar_mean (ho.of_dvd_nat h) (h2.of_dvd h)]
  have hc : (𝔼 v : Fin m → Fin d, conj (∏ k, orbitChar d q a (v k))) =
      conj (oddOrbitLimit q a)^m := by
    rw [← map_pow, ← hh m, expect_eq_sum_div_card,expect_eq_sum_div_card,
      map_div₀,map_sum,map_natCast]
  simp_rw [slotChar_sub h,slotChar_add h,slotChar_sum h,slotChar_two h,← mul_expect]
  rw [hc,← expect_mul,← mul_expect,hh n]
  ring

theorem walk_fourier {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q) (hs : Squarefree Q)
    (h2 : 2 ^ d ≡ 1 [MOD Q]) (n m : ℕ) (x : ZMod Q) :
    (walk d n m (baseWeight Q) x : ℂ) = ∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q,
      ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) * slotChar q a x *
        (oddOrbitLimit q a ^ n * conj (oddOrbitLimit q a) ^ m) := by
  simp_rw [walk,Complex.ofReal_expect,baseWeight_fourier hs,expect_sum_comm]
  exact sum_congr rfl fun q hq => sum_congr rfl fun a _ =>
    avg_slot_char (Nat.mem_divisors.mp hq).1 ho h2 a n m x _

theorem aliasD_eq {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q) (hs : Squarefree Q)
    (h2 : 2 ^ d ≡ 1 [MOD Q]) (j r : ℕ) :
    (aliasD Q d j r : ℂ) = ∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q,
      kernelCoeff q a r * ((‖oddOrbitLimit q a‖ ^ (2*j) : ℝ) : ℂ) := by
  rw [aliasD,walk_fourier ho hs h2]
  refine sum_congr rfl fun q hq => sum_congr rfl fun a _ => ?_
  rw [kernelCoeff,slotChar_natCast (Nat.mem_divisors.mp hq).1,← mul_pow,Complex.mul_conj',
    pow_mul,Complex.ofReal_pow,Complex.ofReal_pow]

def aliasPos (Q d : ℕ) (a : Fin d) : ZMod Q := 2^a.val

end GBLin.Alias
