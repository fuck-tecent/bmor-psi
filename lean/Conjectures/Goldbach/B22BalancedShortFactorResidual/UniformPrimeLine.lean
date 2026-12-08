import Conjectures.Goldbach.B22BalancedShortFactorResidual.ShortWindowScales

section

open Finset ArithmeticFunction
open scoped Classical

namespace B22BalancedMarkExpansion

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def markProduct (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

private theorem markProduct_dvd {a : ℕ} {S : Finset ℕ} (hS : S ⊆ a.primeFactors) :
    markProduct S ∣ a :=
  (prod_dvd_prod_of_subset _ _ _ hS).trans (Nat.prod_primeFactors_dvd a)

private theorem markProduct_squarefree {a : ℕ} {S : Finset ℕ} (hS : S ⊆ a.primeFactors) :
    Squarefree (markProduct S) := (Nat.squarefree_prod_primeFactors a).squarefree_of_dvd
      (prod_dvd_prod_of_subset _ _ _ hS)

private theorem markProduct_coprime_quotient {a : ℕ} (ha : 0 < a)
    {S : Finset ℕ} (hS : S ⊆ a.primeFactors) (hsq : ∀ p ∈ S, ¬p^2 ∣ a) :
    (markProduct S).Coprime (a / markProduct S) := by
  by_contra hc
  obtain ⟨p,hp,hpS,hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hpos := Nat.pos_of_dvd_of_pos (markProduct_dvd hS) ha
  have hs : p ∈ (markProduct S).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpS,hpos.ne'⟩
  have heq : (markProduct S).primeFactors = S :=
    Nat.primeFactors_prod (fun p hp' => Nat.prime_of_mem_primeFactors (hS hp'))
  rw [heq] at hs
  apply hsq p hs
  rw [pow_two, ← Nat.mul_div_cancel' (markProduct_dvd hS)]
  exact mul_dvd_mul hpS hpa

private theorem sum_mark_divisors {a : ℕ} {S : Finset ℕ} (hS : S ⊆ a.primeFactors)
    (f : ℕ → ℝ) :
    (∑ e ∈ (markProduct S).divisors, f e) = ∑ I ∈ S.powerset, f (markProduct I) := by
  have hsf := markProduct_squarefree hS
  have hpf : (markProduct S).primeFactors = S :=
    Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hS hp))
  have hpfI {I : Finset ℕ} (hI : I ⊆ S) : (markProduct I).primeFactors = I :=
    Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hS (hI hp)))
  refine sum_bij' (fun e _ => e.primeFactors) (fun I _ => markProduct I) ?_ ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_powerset, ← hpf]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors he) hsf.ne_zero
  · intro I hI
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hI),hsf.ne_zero⟩
  · intro e he
    exact Nat.prod_primeFactors_of_squarefree (hsf.squarefree_of_dvd (Nat.dvd_of_mem_divisors he))
  · intro I hi
    exact hpfI (mem_powerset.mp hi)
  · intro e he
    exact congrArg f (Nat.prod_primeFactors_of_squarefree
      (hsf.squarefree_of_dvd (Nat.dvd_of_mem_divisors he))).symm

private theorem moebius_markProduct {a : ℕ} {I : Finset ℕ} (hI : I ⊆ a.primeFactors) :
    ((ArithmeticFunction.moebius (markProduct I) : ℤ) : ℝ) = (-1 : ℝ)^I.card := by
  have hs := markProduct_squarefree hI
  have hp (p : ℕ) (hp : p ∈ I) : p.Prime := Nat.prime_of_mem_primeFactors (hI hp)
  have he : (markProduct I).primeFactors = I := Nat.primeFactors_prod hp
  have hw := ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors hs
  rw [he] at hw
  rw [← hw, Int.cast_prod]
  have h1 (p : ℕ) (hp' : p ∈ I) : ArithmeticFunction.moebius p = -1 :=
    ArithmeticFunction.moebius_apply_prime (hp p hp')
  calc
    _ = ∏ p ∈ I, (-1 : ℝ) := prod_congr rfl (fun p hp' => by simp [h1 p hp'])
    _ = _ := by simp

/-- The original short Möbius weight splits over all subsets of the chosen
distinct mark primes, with its cutoff retained exactly. -/
theorem marked_shortWeight_expansion (n : ℕ) {a : ℕ} (ha : 0 < a)
    {S : Finset ℕ} (hS : S ⊆ a.primeFactors) (hsq : ∀ p ∈ S, ¬p^2 ∣ a) :
    shortWeight n a = ∑ I ∈ S.powerset,
      (-1 : ℝ)^I.card * cutoffMoebius (cutoff n / markProduct I) (a / markProduct S) := by
  let P := markProduct S
  let b := a/P
  have ha' : P*b = a := Nat.mul_div_cancel' (markProduct_dvd hS)
  have hco : P.Coprime b := markProduct_coprime_quotient ha hS hsq
  calc
    _ = shortWeight n (P*b) := by rw [ha']
    _ = ∑ e ∈ P.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) *
        cutoffMoebius (cutoff n / e) b := shortWeight_of_mark_product n P b hco
    _ = ∑ I ∈ S.powerset, ((ArithmeticFunction.moebius (markProduct I) : ℤ) : ℝ) *
        cutoffMoebius (cutoff n / markProduct I) b := sum_mark_divisors hS _
    _ = _ := by
      refine sum_congr rfl fun I hI => ?_
      rw [moebius_markProduct ((mem_powerset.mp hI).trans hS)]

/-- Choosing the active primes entirely in or entirely out of the cutoff
subset leaves at most one power of their product in that cutoff. -/
theorem marked_active_cutoff {I K : Finset ℕ}
    (hclass : K ⊆ I ∨ Disjoint K I) :
    markProduct I = (if K ⊆ I then markProduct K else 1) * markProduct (I \ K) := by
  by_cases h : K ⊆ I
  · rw [ite_eq_left h, mul_comm]
    exact (prod_sdiff h).symm
  · rw [ite_eq_right h,one_mul]
    have hd := hclass.resolve_left h
    rw [Finset.sdiff_eq_self_iff_disjoint.mpr hd.symm]

/-- Exact change of variables on the original target equation after one active
subset and a complementary rough divisor have been selected. -/
theorem marked_factor_equation {n a b p ℓ m dₛ b₀ : ℕ} {S K : Finset ℕ}
    (hK : K ⊆ S) (hS : S ⊆ a.primeFactors) (hb : b = dₛ*m*b₀) :
    let u := markProduct K
    let q := (markProduct (S \ K) * (a / markProduct S))*p
    let v := dₛ*b₀*ℓ
    a*p+b*ℓ=n ↔ u*q+m*v=n := by
  intro u q v
  have he : markProduct (S \ K) * markProduct K = markProduct S := prod_sdiff hK
  have ha : markProduct S * (a / markProduct S) = a := Nat.mul_div_cancel' (markProduct_dvd hS)
  have hu : u*q = a*p := by
    dsimp only [u,q]
    calc
      _ = (markProduct (S \ K) * markProduct K) * (a / markProduct S) * p := by ring
      _ = _ := by rw [he,ha]
  have hv : m*v=b*ℓ := by dsimp only [v]; rw [hb]; ring
  rw [hu,hv]

end
end B22BalancedMarkExpansion

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkReading

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

private def markLogEndpoint (ε : ℝ) (n j : ℕ) : ℝ :=
  (2 : ℝ)^j * (Real.log (n : ℝ))^(ε/8)

def eligibleMark (ε : ℝ) (n j p : ℕ) : Prop :=
  p.Prime ∧ ¬p ∣ n ∧ Real.exp (markLogEndpoint ε n j) < (p : ℝ) ∧
    (p : ℝ) ≤ Real.exp (2*markLogEndpoint ε n j)

def markingPrimes (ε : ℝ) (n j a : ℕ) : Finset ℕ :=
  a.primeFactors.filter (eligibleMark ε n j)

private theorem mem_markingPrimes {ε : ℝ} {n j a p : ℕ} (ha : a ≠ 0) :
    p ∈ markingPrimes ε n j a ↔ p ∣ a ∧ eligibleMark ε n j p := by
  simp only [markingPrimes,mem_filter,Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨_,h,_⟩,hp⟩
    exact ⟨h,hp⟩
  · rintro ⟨h,hp⟩
    exact ⟨⟨hp.1,h,ha⟩,hp⟩

theorem mark_separated {ε : ℝ} {n i j p : ℕ}
    (hi : eligibleMark ε n i p) (hj : eligibleMark ε n j p) : i = j := by
  have hIncompatible {i j : ℕ} (hij : i < j)
      (hi : eligibleMark ε n i p) (hj : eligibleMark ε n j p) : False := by
    have hp : (2 : ℝ)^(i+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hij)
    have hlog : 0 ≤ (Real.log (n : ℝ))^(ε/8) :=
      Real.rpow_nonneg (Real.log_natCast_nonneg _) _
    have he : 2*markLogEndpoint ε n i ≤ markLogEndpoint ε n j := by
      dsimp only [markLogEndpoint]
      rw [pow_succ] at hp
      nlinarith [mul_le_mul_of_nonneg_right hp hlog]
    exact (not_lt_of_ge (hi.2.2.2.trans (Real.exp_le_exp.mpr he))) hj.2.2.1
  rcases lt_trichotomy i j with h | h | h
  · exact (hIncompatible h hi hj).elim
  · exact h
  · exact (hIncompatible h hj hi).elim

private theorem prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction with
  | empty => simp [hp.ne_one]
  | insert i s hi ih => simp only [prod_insert hi,hp.dvd_mul,ih,mem_insert,exists_eq_or_imp]

private theorem prime_product_markingPrimes {ε : ℝ} {n : ℕ} (I : Finset ℕ) (p : ℕ → ℕ)
    (hp : ∀ i ∈ I, eligibleMark ε n i (p i)) (j : ℕ) :
    markingPrimes ε n j (∏ i ∈ I, p i) = if j ∈ I then {p j} else ∅ := by
  have hprod : 0 < ∏ i ∈ I, p i := prod_pos (fun i hi => (hp i hi).1.pos)
  ext r
  rw [mem_markingPrimes hprod.ne']
  by_cases hj : j ∈ I
  · rw [ite_eq_left hj,mem_singleton]
    constructor
    · rintro ⟨hD,hr⟩
      obtain ⟨i,hi,hrD⟩ := (prime_dvd_finset_prod hr.1 I p).mp hD
      have he : r = p i := (Nat.prime_dvd_prime_iff_eq hr.1 (hp i hi).1).mp hrD
      have hij : i = j := mark_separated (hp i hi) (he ▸ hr)
      simpa [hij] using he
    · intro h
      subst r
      exact ⟨(prime_dvd_finset_prod (hp j hj).1 I p).mpr ⟨j,hj,dvd_refl _⟩,hp j hj⟩
  · simp only [ite_eq_right hj,notMem_empty,iff_false]
    rintro ⟨hD,hr⟩
    obtain ⟨i,hi,hrD⟩ := (prime_dvd_finset_prod hr.1 I p).mp hD
    have he : r = p i := (Nat.prime_dvd_prime_iff_eq hr.1 (hp i hi).1).mp hrD
    exact hj (mark_separated (hp i hi) (he ▸ hr) ▸ hi)

private theorem markingPrimes_mul {ε : ℝ} {n j a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    markingPrimes ε n j (a*b) = markingPrimes ε n j a ∪ markingPrimes ε n j b := by
  ext p
  rw [mem_union,mem_markingPrimes (Nat.mul_pos ha hb).ne',mem_markingPrimes ha.ne',
    mem_markingPrimes hb.ne']
  by_cases hp : eligibleMark ε n j p
  · simp [hp,hp.1.dvd_mul]
  · simp [hp]

/-- With no repeated mark prime, reading the number of eligible marks in each
group can be moved to the remaining short factor. Each active group adds
exactly one prime, irrespective of the value of the selected prime. -/
theorem mark_count_reads_on_remainder {ε : ℝ} {n a : ℕ} (ha : 0 < a)
    (I : Finset ℕ) (p : ℕ → ℕ) (hp : ∀ i ∈ I, eligibleMark ε n i (p i))
    (hnew : ∀ i ∈ I, ¬p i ∣ a) (j : ℕ) :
    (markingPrimes ε n j ((∏ i ∈ I, p i)*a)).card =
      (markingPrimes ε n j a).card + (if j ∈ I then 1 else 0) := by
  have hprod : 0 < ∏ i ∈ I, p i := prod_pos (fun i hi => (hp i hi).1.pos)
  rw [markingPrimes_mul hprod ha,prime_product_markingPrimes I p hp j]
  by_cases hj : j ∈ I
  · rw [ite_eq_left hj]
    have hn : p j ∉ markingPrimes ε n j a :=
      fun h => hnew j hj ((mem_markingPrimes ha.ne').mp h).1
    rw [singleton_union,card_insert_of_notMem hn]
    simp [hj]
  · simp [hj]

private theorem markLogEndpoint_upper {ε : ℝ} {n j : ℕ} (hL : 1 ≤ Real.log (n : ℝ))
    (he : 0 < ε) (he' : ε < 1) (hj : j < markIndexCount (Real.log (n : ℝ)) ε) :
    2 * markLogEndpoint ε n j ≤ (Real.log (n : ℝ))^(3/4 : ℝ) := by
  let L := Real.log (n : ℝ)
  let B := markIndexCount L ε
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ : 0 ≤ 1/2-ε/4 := by linarith
  have hB : (B : ℝ) ≤ (1/2-ε/4)*Real.log L/Real.log 2 :=
    Nat.floor_le (div_nonneg (mul_nonneg hβ (Real.log_nonneg hL)) hlog2.le)
  have hN : (2 : ℝ)^B ≤ L^(1/2-ε/4 : ℝ) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num),Real.rpow_def_of_pos hL₀]
    apply Real.exp_le_exp.mpr
    simpa only [mul_comm] using (le_div_iff₀ hlog2).mp hB
  have hjB : (2 : ℝ)^(j+1) ≤ 2^B := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hj)
  calc
    _ = (2 : ℝ)^(j+1)*L^(ε/8) := by dsimp [markLogEndpoint,L]; rw [pow_succ]; ring
    _ ≤ L^(1/2-ε/4 : ℝ)*L^(ε/8) := mul_le_mul_of_nonneg_right (hjB.trans hN) (by positivity)
    _ = L^(1/2-ε/8 : ℝ) := by rw [← Real.rpow_add hL₀]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)

/-- The actual opposite unmarked indicator is independent of the complementary
rough divisor. Only its remaining short factor enters it. -/
theorem opposite_unmarked_reads_on_remainder {ε : ℝ} {k n a m : ℕ}
    (hL : 1 ≤ Real.log (n : ℝ)) (he : 0 < ε) (he' : ε < 1)
    (hm : ∀ p : ℕ, p.Prime → p ∣ m → Real.exp ((Real.log (n : ℝ))^(3/4 : ℝ)) < (p : ℝ)) :
    shortUnmarked ε k n (a*m) ↔ shortUnmarked ε k n a := by
  unfold shortUnmarked
  have heq : shortMarkIndices ε n (a*m) = shortMarkIndices ε n a := by
    ext j
    simp only [shortMarkIndices,mem_filter,mem_range]
    constructor
    · rintro ⟨hj,p,hp,hpn,hdiv,hp₁,hp₂⟩
      have hpa : p ∣ a := by
        rcases hp.dvd_mul.mp hdiv with h | h
        · exact h
        · have hg := markLogEndpoint_upper hL he he' hj
          exact ((not_le_of_gt (hm p hp h)) (hp₂.trans (Real.exp_le_exp.mpr hg))).elim
      exact ⟨hj,p,hp,hpn,hpa,hp₁,hp₂⟩
    · rintro ⟨hj,p,hp,hpn,hdiv,hp₁,hp₂⟩
      exact ⟨hj,p,hp,hpn,dvd_mul_of_dvd_left hdiv _,hp₁,hp₂⟩
  rw [heq]

end
end B22BalancedMarkReading

end

section

open Finset
open scoped Classical

namespace B22BalancedUnmarkedPrimeCover

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedPrimeProduct ErdosStraus.PrimeEstimates.Mertens

def markBoundary (ε : ℝ) (n i : ℕ) : ℝ :=
  Real.exp ((2 : ℝ)^i*(Real.log (n : ℝ))^(ε/8))

def lastMarkCutoff (ε : ℝ) (n : ℕ) : ℕ :=
  ⌊markBoundary ε n (markIndexCount (Real.log (n : ℝ)) ε)⌋₊

def markedPrimeBand (ε : ℝ) (n i : ℕ) : Finset ℕ :=
  intervalPrimes ⌊markBoundary ε n i⌋₊ ⌊markBoundary ε n (i+1)⌋₊

theorem markedPrimeBand_mem {ε : ℝ} {n i p : ℕ} :
    p ∈ markedPrimeBand ε n i ↔
      p.Prime ∧ markBoundary ε n i < (p : ℝ) ∧ (p : ℝ) ≤ markBoundary ε n (i+1) := by
  unfold markedPrimeBand intervalPrimes
  have h₁ : ⌊markBoundary ε n i⌋₊ < p ↔ markBoundary ε n i < (p : ℝ) :=
    Nat.floor_lt (by unfold markBoundary; positivity)
  have h₂ : p ≤ ⌊markBoundary ε n (i+1)⌋₊ ↔ (p : ℝ) ≤ markBoundary ε n (i+1) :=
    Nat.le_floor_iff (by unfold markBoundary; positivity)
  simp only [mem_filter,mem_Ioc,h₁,h₂,and_assoc]
  tauto

/-- Every prime below the last marker either precedes the first marker,
is a prime divisor of the target, or belongs to one of the actual hit
intervals. The upper endpoints are included exactly as in the frozen mark. -/
theorem prime_under_last_marker {ε : ℝ} {n a p : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpa : p ∣ a) (hpZ : p ≤ lastMarkCutoff ε n) :
    p ∈ primesUpTo ⌊markBoundary ε n 0⌋₊ ∨ p ∈ n.primeFactors ∨
      p ∈ (shortMarkIndices ε n a).biUnion (markedPrimeBand ε n) := by
  by_cases h₀ : (p : ℝ) ≤ markBoundary ε n 0
  · exact Or.inl (mem_primesUpTo.mpr ⟨hp,Nat.le_floor h₀⟩)
  · by_cases hN : p ∣ n
    · exact Or.inr (Or.inl (Nat.mem_primeFactors.mpr ⟨hp,hN,hn.ne'⟩))
    · let k := markIndexCount (Real.log (n : ℝ)) ε
      let S := (range (k+1)).filter (fun j : ℕ => (p : ℝ) ≤ markBoundary ε n j)
      have hZ : (p : ℝ) ≤ markBoundary ε n k :=
        (by exact_mod_cast hpZ : (p : ℝ) ≤ lastMarkCutoff ε n).trans
          (Nat.floor_le (Real.exp_nonneg _))
      have hS : S.Nonempty := ⟨k,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),hZ⟩⟩
      let j := S.min' hS
      have hj := min'_mem S hS
      have hjp : 0 < j := by
        by_contra! h
        have he : j=0 := by omega
        exact h₀ (he ▸ (mem_filter.mp hj).2)
      let i := j-1
      have hij : i+1=j := Nat.sub_add_cancel hjp
      have hi : i<j := by omega
      have hiK : i<k := by
        have hjK := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj).1)
        exact hi.trans_le hjK
      have hlo : markBoundary ε n i < (p : ℝ) := by
        by_contra! h
        have hI : i ∈ S := mem_filter.mpr ⟨mem_range.mpr (hiK.trans (Nat.lt_succ_self _)),h⟩
        exact hi.not_ge (min'_le S i hI)
      have hhi : (p : ℝ) ≤ markBoundary ε n (i+1) := by rw [hij]; exact (mem_filter.mp hj).2
      have hhi' : (p : ℝ) ≤ Real.exp (2*((2 : ℝ)^i*(Real.log (n : ℝ))^(ε/8))) := by
        dsimp only [markBoundary] at hhi
        rwa [pow_succ,show (2 : ℝ)^i*2*(Real.log (n : ℝ))^(ε/8) =
          2*((2 : ℝ)^i*(Real.log (n : ℝ))^(ε/8)) by ring] at hhi
      have hiS : i ∈ shortMarkIndices ε n a := by
        unfold shortMarkIndices
        exact mem_filter.mpr ⟨mem_range.mpr hiK,⟨p,hp,hN,hpa,hlo,hhi'⟩⟩
      exact Or.inr (Or.inr (mem_biUnion.mpr ⟨i,hiS,markedPrimeBand_mem.mpr ⟨hp,hlo,hhi⟩⟩))

def unmarkedPrimeCover (ε : ℝ) (n : ℕ) (I : Finset ℕ) : Finset ℕ :=
  primesUpTo ⌊markBoundary ε n 0⌋₊ ∪ n.primeFactors ∪ I.biUnion (markedPrimeBand ε n)

/-- The smooth part of an original unmarked short factor has a prime cover
with fewer than (6k) marked bands, even after any fixed divisor is removed. -/
theorem unmarked_smooth_prime_cover {ε : ℝ} {n a f k : ℕ} (hn : 0 < n) (hfa : f ∣ a)
    (hZ : ∀ p ∈ f.primeFactors, p ≤ lastMarkCutoff ε n) (hu : shortUnmarked ε k n a) :
    ∃ I ⊆ range (markIndexCount (Real.log (n : ℝ)) ε), I.card < 6*k ∧
      f.primeFactors ⊆ unmarkedPrimeCover ε n I := by
  refine ⟨shortMarkIndices ε n a,filter_subset _ _,shortUnmarked_card_lt hu,?_⟩
  intro p hp
  have h := prime_under_last_marker hn (Nat.prime_of_mem_primeFactors hp)
    ((Nat.dvd_of_mem_primeFactors hp).trans hfa) (hZ p hp)
  simp only [unmarkedPrimeCover,mem_union]
  tauto

end
end B22BalancedUnmarkedPrimeCover

end

section

open Finset
open scoped Classical

namespace B22BalancedSmoothFactorSplit

noncomputable section

/-- Every positive short factor splits into its small-prime factor and the
remaining rough part. The prime restraints, including endpoints, are exact. -/
theorem smooth_rough_factorization (Z : ℕ) {a : ℕ} (ha : 0 < a) :
    ∃ f y : ℕ, 0 < f ∧ 0 < y ∧ a=f*y ∧
      (∀ p ∈ f.primeFactors, p ≤ Z) ∧ (∀ p ∈ y.primeFactors, Z < p) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases h : a=1
    · subst a
      exact ⟨1,1,by decide,by decide,by decide,by simp,by simp⟩
    · obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd h
      obtain ⟨m,hm⟩ := hpa
      have hm₀ : 0 < m := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at hm
        omega
      have hml : m<a := by
        rw [hm]
        exact (one_mul m).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hm₀)
      obtain ⟨f,y,hf,hy,hfy,hSmall,hLarge⟩ := ih m hml hm₀
      by_cases hpZ : p ≤ Z
      · refine ⟨p*f,y,Nat.mul_pos hp.pos hf,hy,by rw [hm,hfy,mul_assoc],?_ ,hLarge⟩
        intro r hr
        rw [Nat.primeFactors_mul hp.ne_zero hf.ne',hp.primeFactors] at hr
        exact (mem_union.mp hr).elim (fun hr => mem_singleton.mp hr ▸ hpZ) (hSmall r)
      · refine ⟨f,p*y,hf,Nat.mul_pos hp.pos hy,by rw [hm,hfy,mul_left_comm],hSmall,?_⟩
        intro r hr
        rw [Nat.primeFactors_mul hp.ne_zero hy.ne',hp.primeFactors] at hr
        exact (mem_union.mp hr).elim (fun hr => mem_singleton.mp hr ▸ (not_le.mp hpZ)) (hLarge r)

theorem smooth_rough_components_coprime {Z f y : ℕ} (hf : 0 < f) (hy : 0 < y)
    (hF : ∀ p ∈ f.primeFactors, p ≤ Z) (hY : ∀ p ∈ y.primeFactors, Z < p) :
    f.Coprime y := by
  by_contra h
  obtain ⟨p,hp,hpD⟩ := Nat.exists_prime_and_dvd (show f.gcd y ≠ 1 from h)
  have hfp := hF p (Nat.mem_primeFactors.mpr ⟨hp,hpD.trans (Nat.gcd_dvd_left _ _),hf.ne'⟩)
  have hyp := hY p (Nat.mem_primeFactors.mpr ⟨hp,hpD.trans (Nat.gcd_dvd_right _ _),hy.ne'⟩)
  exact hyp.not_ge hfp

end
end B22BalancedSmoothFactorSplit

end

section

open Finset
open scoped Classical

namespace B22BalancedTiltedBands

noncomputable section

open B22BalancedSquarefreeCount B22BalancedPrimeProduct

/-- Physical dyadic bands for a positive squarefree multiplicative weight. -/
theorem squarefree_dyadic_harmonic {f : ℕ → ℝ} {K : ℝ} (hf : ∀ p, 0 ≤ f p)
    (hK : 0 ≤ K) (hfK : ∀ p, p.Prime → f p ≤ K)
    (hfs : ∀ p, p.Prime → f p ≤ Real.sqrt (p : ℝ))
    (Y : ℕ) (hY : 2 ≤ Y) :
    (∑ m ∈ Ioc (Y/2) Y, squarefreeWeight f m/(m : ℝ)) ≤
      ((8+4*K*Real.log 4)/Real.log (Y : ℝ)) *
        ∏ p ∈ (Ioc 0 Y).filter Nat.Prime, (1+f p/(p : ℝ)) := by
  let x : ℝ := Y
  let P := ∏ p ∈ (Ioc 0 Y).filter Nat.Prime, (1+f p/(p : ℝ))
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : 1 < x := by dsimp [x]; exact_mod_cast (show 1 < Y by omega)
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hP : 1 ≤ P := by
    exact one_le_prod₀ (fun p _ => le_add_of_nonneg_right (div_nonneg (hf p) (Nat.cast_nonneg _)))
  have hm (m : ℕ) (hm : m ∈ Ioc (Y/2) Y) : x/2 ≤ (m : ℝ) := by
    obtain ⟨hm,hmY⟩ := mem_Ioc.mp hm
    have hN : Y ≤ m*2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp hm |>.le
    have hr : x ≤ (m : ℝ)*2 := by dsimp [x]; exact_mod_cast hN
    linarith
  have hSmall : 2*(Real.sqrt x*Real.sqrt (Real.sqrt x))/x ≤ 8/Real.log x := by
    have hE : Real.sqrt x*Real.sqrt (Real.sqrt x) = x^(3/4 : ℝ) := by
      simp only [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul hx.le,
        ← Real.rpow_add hx]
      norm_num
    rw [hE]
    have hLogBound := Real.log_le_rpow_div hx.le (show (0 : ℝ) < 1/4 by norm_num)
    apply (le_div_iff₀ hlog).mpr
    have he : 2*x^(3/4 : ℝ)/x = 2*(x^(1/4 : ℝ))⁻¹ := by
      have hxmain := Real.rpow_add hx (3/4 : ℝ) (1/4 : ℝ)
      rw [show (3/4 : ℝ)+1/4=1 by ring,Real.rpow_one] at hxmain
      calc
        _ = 2*x^(3/4 : ℝ)/(x^(3/4 : ℝ)*x^(1/4 : ℝ)) := by conv_lhs => enter [2]; rw [hxmain]
        _ = _ := by field_simp
    rw [he]
    have hpow := Real.rpow_pos_of_pos hx (1/4 : ℝ)
    have hM := mul_le_mul_of_nonneg_left hLogBound (show 0 ≤ 2*(x^(1/4 : ℝ))⁻¹ by positivity)
    refine hM.trans_eq ?_
    field_simp
    norm_num
  calc
    _ ≤ ∑ m ∈ Ioc (Y/2) Y, (2/x)*squarefreeWeight f m := by
      refine sum_le_sum fun m hm' => ?_
      calc
        _ ≤ squarefreeWeight f m/(x/2) := div_le_div_of_nonneg_left
          (weight_nonneg hf _) (by positivity) (hm m hm')
        _ = _ := by ring
    _ ≤ (2/x)*∑ m ∈ Ioc 0 Y, squarefreeWeight f m := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le _)) (fun m _ _ => weight_nonneg hf m))
        (by positivity)
    _ ≤ (2/x)*(Real.sqrt x*Real.sqrt (Real.sqrt x)+(2*K*Real.log 4*x/Real.log x)*P) :=
      mul_le_mul_of_nonneg_left (squarefree_count_le hf hK hfK hfs Y (by omega)) (by positivity)
    _ = 2*(Real.sqrt x*Real.sqrt (Real.sqrt x))/x + (4*K*Real.log 4/Real.log x)*P := by
      field_simp
      ring
    _ ≤ (8/Real.log x)*P+(4*K*Real.log 4/Real.log x)*P := by
      exact add_le_add (hSmall.trans (le_mul_of_one_le_right (by positivity) hP)) le_rfl
    _ = _ := by dsimp only [P,x]; ring

/-- Correction weights with prime values at most one minus the tilt have the
narrow-band harmonic decay needed for the tilted Möbius convolution. -/
theorem correction_dyadic_band {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ C > (0 : ℝ), ∀ (Z Y : ℕ), 2 ≤ Z → Z ≤ Y → ∀ f : ℕ → ℝ,
      (∀ p, 0 ≤ f p) → (∀ p, f p ≤ 1-u) → (∀ p ≤ Z, f p = 0) →
      (∑ m ∈ Ioc (Y/2) Y, squarefreeWeight f m/(m : ℝ)) ≤
        C / Real.log (Z : ℝ) * (Real.log (Y : ℝ)/Real.log (Z : ℝ))^(-u) := by
  obtain ⟨M,hM,hproduct⟩ := prime_interval_tilt_product
  have hcap : 0 ≤ 1-u := by linarith
  refine ⟨(8+4*(1-u)*Real.log 4)*Real.exp (M*(1-u)),by positivity,?_⟩
  intro Z Y hZ hZY f hf hfu hzero
  have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hYr : (2 : ℝ) ≤ Y := by exact_mod_cast hZ.trans hZY
  have hlgZ : 0 < Real.log (Z : ℝ) := Real.log_pos (by linarith)
  have hlgY : 0 < Real.log (Y : ℝ) := Real.log_pos (by linarith)
  have hsqrt (p : ℕ) (hp : p.Prime) : f p ≤ Real.sqrt (p : ℝ) := by
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hs := Real.sqrt_le_sqrt hp'
    rw [Real.sqrt_one] at hs
    exact (hfu p).trans ((by linarith : 1-u ≤ 1).trans hs)
  have hE :
      (∏ p ∈ (Ioc 0 Y).filter Nat.Prime, (1+f p/(p : ℝ))) ≤
        Real.exp (M*(1-u)) * (Real.log (Y : ℝ)/Real.log (Z : ℝ))^(1-u) := by
    have hsubset : intervalPrimes Z Y ⊆ (Ioc 0 Y).filter Nat.Prime := by
      intro p hp
      change p ∈ (Ioc Z Y).filter Nat.Prime at hp
      obtain ⟨hpI,hpP⟩ := mem_filter.mp hp
      obtain ⟨hp₀,hpY⟩ := mem_Ioc.mp hpI
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hp₀,hpY⟩,hpP⟩
    have he :
        (∏ p ∈ intervalPrimes Z Y, (1+f p/(p : ℝ))) =
          ∏ p ∈ (Ioc 0 Y).filter Nat.Prime, (1+f p/(p : ℝ)) := by
      refine prod_subset hsubset fun p hp hx => ?_
      have hp' := mem_filter.mp hp
      have hpZ : p ≤ Z := by
        by_contra! h
        exact hx (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,(mem_Ioc.mp hp'.1).2⟩,hp'.2⟩)
      simp [hzero p hpZ]
    rw [← he]
    exact (prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (div_nonneg (hf p) (Nat.cast_nonneg _))) (fun p _ =>
      (add_le_add) le_rfl (div_le_div_of_nonneg_right (hfu p) (Nat.cast_nonneg _)))).trans
        (hproduct Z Y hZ hZY (1-u) hcap)
  have hs : (∑ m ∈ Ioc (Y/2) Y, squarefreeWeight f m/(m : ℝ)) ≤
      ((8+4*(1-u)*Real.log 4)/Real.log (Y : ℝ))*
        (Real.exp (M*(1-u))*(Real.log (Y : ℝ)/Real.log (Z : ℝ))^(1-u)) :=
    (squarefree_dyadic_harmonic hf hcap (fun p _ => hfu p) hsqrt Y (by omega)).trans
      (mul_le_mul_of_nonneg_left hE (by positivity))
  refine hs.trans_eq ?_
  have hr : 0 < Real.log (Y : ℝ)/Real.log (Z : ℝ) := div_pos hlgY hlgZ
  rw [sub_eq_add_neg (1 : ℝ) u, Real.rpow_add hr,Real.rpow_one]
  field_simp

end
end B22BalancedTiltedBands

end

section

open Finset
open scoped Classical

namespace B22BalancedRoughLogBands

noncomputable section

open B22BalancedSquarefreeCount B22BalancedTiltedBands

private def dyadicIndex (b : ℕ) : ℕ := Nat.log 2 (b-1)+1

private theorem dyadicIndex_mem {b : ℕ} (hb : 2 ≤ b) :
    b ∈ Ioc (2^dyadicIndex b/2) (2^dyadicIndex b) ∧ 2^dyadicIndex b ≤ 2*b := by
  have hb' : b-1 ≠ 0 := by omega
  have hlo := Nat.pow_log_le_self 2 hb'
  have hup := Nat.lt_pow_succ_log_self (show 1 < (2 : ℕ) by decide) (b-1)
  have he : 2^dyadicIndex b = 2^(Nat.log 2 (b-1))*2 := by rw [dyadicIndex,pow_succ]
  have hhalf : 2^dyadicIndex b/2 = 2^(Nat.log 2 (b-1)) := by
    rw [he,Nat.mul_div_cancel _ (by decide : (0 : ℕ) < 2)]
  exact ⟨mem_Ioc.mpr ⟨by omega,by dsimp only [dyadicIndex]; omega⟩,by omega⟩

theorem card_nat_of_real_span (s : Finset ℕ) {lo hi : ℝ} (hI : lo ≤ hi)
    (hs : ∀ k ∈ s, lo ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi) :
    (s.card : ℝ) ≤ hi-lo+1 := by
  by_cases h : s.Nonempty
  · let L := s.min' h
    let H := s.max' h
    have hl := hs L (min'_mem _ _)
    have hh := hs H (max'_mem _ _)
    have hLH : L ≤ H := min'_le _ _ (max'_mem _ _)
    have hsub : s ⊆ Icc L H := fun k hk => mem_Icc.mpr ⟨min'_le _ _ hk,le_max' _ _ hk⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hcr : (s.card : ℝ) ≤ ((H+1-L : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub (hLH.trans (Nat.le_succ _)), Nat.cast_succ] at hcr
    linarith
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    linarith

/-- A logarithmic band uses at most its logarithmic width divided by log 2,
plus two, dyadic intervals. The weight may have different local behavior at
different primes. -/
theorem squarefree_log_band_of_dyadic (Z J : ℕ) (hZ : 2 ≤ Z) (V : ℝ)
    (hV : Real.log (Z : ℝ) ≤ V) (hVJ : V ≤ Real.log (J : ℝ))
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (B : ℝ) (hB : 0 ≤ B)
    (hDyad : ∀ Y : ℕ, Z ≤ Y → V ≤ Real.log (Y : ℝ) →
      (∑ b ∈ Ioc (Y/2) Y, squarefreeWeight f b/(b : ℝ)) ≤ B) :
    (∑ b ∈ (Ioc 0 J).filter (fun b : ℕ => V ≤ Real.log (b : ℝ)),
      squarefreeWeight f b/(b : ℝ)) ≤
      ((Real.log (J : ℝ)-V)/Real.log 2+2)*B := by
  let A := (Ioc 0 J).filter (fun b : ℕ => V ≤ Real.log (b : ℝ))
  let K := (range (Nat.log 2 J+2)).filter
    (fun j : ℕ => V ≤ (j : ℝ)*Real.log 2 ∧ (j : ℝ)*Real.log 2 ≤ Real.log (J : ℝ)+Real.log 2)
  have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hlogZ : 0 < Real.log (Z : ℝ) := Real.log_pos (by linarith)
  have hV₀ : 0 < V := hlogZ.trans_le hV
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ₀ : (0 : ℝ) < J := by
    by_contra! h
    have hZ' : (J : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hZ',Real.log_zero] at hVJ
    linarith
  have hchoose (b : ℕ) (hb : b ∈ A) :
      dyadicIndex b ∈ K ∧ b ∈ Ioc (2^dyadicIndex b/2) (2^dyadicIndex b) := by
    obtain ⟨hbI,hbV⟩ := mem_filter.mp hb
    obtain ⟨hb₀,hbJ⟩ := mem_Ioc.mp hbI
    have hb2 : 2 ≤ b := by
      by_contra! h
      have he : b=1 := by omega
      rw [he,Nat.cast_one,Real.log_one] at hbV
      linarith
    obtain ⟨hM,hUp⟩ := dyadicIndex_mem hb2
    have h2b : (0 : ℝ) < b := by positivity
    have hY₀ : (0 : ℝ) < ((2^dyadicIndex b : ℕ) : ℝ) := by positivity
    have hYup : ((2^dyadicIndex b : ℕ) : ℝ) ≤ 2*(J : ℝ) := by
      exact_mod_cast hUp.trans (Nat.mul_le_mul_left 2 hbJ)
    have hL := Real.log_le_log h2b (show (b : ℝ) ≤ ((2^dyadicIndex b : ℕ) : ℝ) by
      exact_mod_cast (mem_Ioc.mp hM).2)
    have hH := Real.log_le_log hY₀ hYup
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hL hH
    rw [Real.log_mul (by norm_num) hJ₀.ne'] at hH
    have hJlog := Nat.log_mono_right (b := 2) (show b-1 ≤ J from (Nat.sub_le _ _).trans hbJ)
    refine ⟨mem_filter.mpr ⟨mem_range.mpr ?_,hbV.trans hL,by linarith⟩,hM⟩
    dsimp [dyadicIndex]
    omega
  have hcard : (K.card : ℝ) ≤ (Real.log (J : ℝ)-V)/Real.log 2+2 := by
    have h₁ : V/Real.log 2 ≤ (Real.log (J : ℝ)+Real.log 2)/Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith) hlog2.le
    have h := card_nat_of_real_span K h₁ (fun j hj =>
      ⟨(div_le_iff₀ hlog2).mpr (mem_filter.mp hj).2.1,
        (le_div_iff₀ hlog2).mpr (mem_filter.mp hj).2.2⟩)
    refine h.trans_eq ?_
    field_simp
    ring
  rw [← sum_fiberwise_of_maps_to (fun b hb => (hchoose b hb).1)]
  calc
    _ ≤ ∑ j ∈ K, B := by
      refine sum_le_sum fun j hj => ?_
      let Y := 2^j
      have hlogY : Real.log (Y : ℝ) = (j : ℝ)*Real.log 2 := by
        dsimp [Y]; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      have hlogY' := (mem_filter.mp hj).2.1
      rw [← hlogY] at hlogY'
      have hY : Z ≤ Y := by
        exact_mod_cast (Real.log_le_log_iff (by positivity : (0 : ℝ) < Z)
          (by dsimp [Y]; positivity)).mp (hV.trans hlogY')
      have hsub : A.filter (fun b => dyadicIndex b=j) ⊆ Ioc (Y/2) Y := by
        intro b hb
        obtain ⟨hA,he⟩ := mem_filter.mp hb
        simpa only [he] using (hchoose b hA).2
      calc
        _ ≤ ∑ b ∈ Ioc (Y/2) Y, squarefreeWeight f b/(b : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => div_nonneg (weight_nonneg hf _) (Nat.cast_nonneg _))
        _ ≤ B := hDyad Y hY hlogY'
    _ = (K.card : ℝ)*B := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hB

/-- A logarithmic band is covered by the expected number of dyadic intervals.
The exact integer assignment includes the powers of two at their upper
endpoint. -/
theorem squarefree_log_band_decay {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ C > (0 : ℝ), ∀ (Z J : ℕ), 2 ≤ Z → ∀ V : ℝ, Real.log (Z : ℝ) ≤ V →
      V ≤ Real.log (J : ℝ) → ∀ f : ℕ → ℝ,
      (∀ p, 0 ≤ f p) → (∀ p, f p ≤ 1-u) → (∀ p ≤ Z, f p=0) →
      (∑ b ∈ (Ioc 0 J).filter (fun b : ℕ => V ≤ Real.log (b : ℝ)),
        squarefreeWeight f b/(b : ℝ)) ≤
        ((Real.log (J : ℝ)-V)/Real.log 2+2) *
          (C/Real.log (Z : ℝ)*(V/Real.log (Z : ℝ))^(-u)) := by
  obtain ⟨C,hC,hDyad⟩ := correction_dyadic_band hu hu'
  refine ⟨C,hC,fun Z J hZ V hV hVJ f hf hfu hz => ?_⟩
  have hlogZ : 0 < Real.log (Z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hV₀ : 0 < V := hlogZ.trans_le hV
  apply squarefree_log_band_of_dyadic Z J hZ V hV hVJ f hf _ (by positivity)
  intro Y hY hVY
  refine (hDyad Z Y hZ hY f hf hfu hz).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (div_pos hV₀ hlogZ)
      (div_le_div_of_nonneg_right hVY hlogZ.le) (neg_nonpos.mpr hu)) (by positivity)

end
end B22BalancedRoughLogBands

end

section

open Finset
open scoped Classical

namespace B22BalancedPositiveTiltBands

noncomputable section

open B22BalancedSquarefreeCount B22BalancedTiltedBands B22BalancedPrimeProduct B22BalancedRoughLogBands

/-- Two prime bands of the actual positive diagonal, with the common rough
cutoff retained. The second band's exponent is one. -/
theorem mixed_prime_product {v : ℝ} (hv : 0 ≤ v) :
    ∃ C > (0 : ℝ), ∀ Z K Y : ℕ, 2 ≤ Z → Z ≤ K → K ≤ Y →
      ∀ f : ℕ → ℝ, (∀ p, 0 ≤ f p) → (∀ p ≤ Z, f p = 0) →
      (∀ p ≤ K, f p ≤ v) → (∀ p, K < p → f p ≤ 1) →
      (∏ p ∈ (Ioc 0 Y).filter Nat.Prime, (1+f p/(p : ℝ))) ≤
        C*(Real.log (Y : ℝ)/Real.log (Z : ℝ))*
          (Real.log (K : ℝ)/Real.log (Z : ℝ))^(v-1) := by
  obtain ⟨A,hA,hP⟩ := prime_interval_tilt_product
  refine ⟨Real.exp (A*v)*Real.exp A,by positivity,?_⟩
  intro Z K Y hZ hZK hKY f hf hz hvK hvY
  have hZY := hZK.trans hKY
  have hsub : intervalPrimes Z Y ⊆ (Ioc 0 Y).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpI,hp⟩ := mem_filter.mp hp
    obtain ⟨hpZ,hpY⟩ := mem_Ioc.mp hpI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hpZ,hpY⟩,hp⟩
  have he : (∏ p ∈ intervalPrimes Z Y, (1+f p/(p : ℝ))) =
      ∏ p ∈ (Ioc 0 Y).filter Nat.Prime, (1+f p/(p : ℝ)) := by
    refine prod_subset hsub fun p hp hout => ?_
    have hpI := mem_filter.mp hp
    have hpZ : p ≤ Z := by
      by_contra! h
      exact hout (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,(mem_Ioc.mp hpI.1).2⟩,hpI.2⟩)
    simp [hz p hpZ]
  have hu : intervalPrimes Z K ∪ intervalPrimes K Y = intervalPrimes Z Y := by
    ext p
    simp only [intervalPrimes,mem_union,mem_filter,mem_Ioc]
    constructor
    · rintro (⟨⟨hlo,hhi⟩,hp⟩ | ⟨⟨hlo,hhi⟩,hp⟩)
      · exact ⟨⟨hlo,hhi.trans hKY⟩,hp⟩
      · exact ⟨⟨hZK.trans_lt hlo,hhi⟩,hp⟩
    · rintro ⟨⟨hlo,hhi⟩,hp⟩
      by_cases h : p ≤ K
      · exact Or.inl ⟨⟨hlo,h⟩,hp⟩
      · exact Or.inr ⟨⟨lt_of_not_ge h,hhi⟩,hp⟩
  have hd : Disjoint (intervalPrimes Z K) (intervalPrimes K Y) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hp).1).2) (mem_Ioc.mp (mem_filter.mp hq).1).1
  rw [← he,← hu,prod_union hd]
  have h0 : ∀ p, 0 ≤ 1+f p/(p : ℝ) := fun p =>
    (add_nonneg) zero_le_one (div_nonneg (hf p) (Nat.cast_nonneg _))
  have hleft := (prod_le_prod₀ (s := intervalPrimes Z K) (fun p _ => h0 p)
    (fun p hp => add_le_add le_rfl
      (div_le_div_of_nonneg_right (hvK p (mem_Ioc.mp (mem_filter.mp hp).1).2)
        (Nat.cast_nonneg _)))).trans (hP Z K hZ hZK v hv)
  have hright := (prod_le_prod₀ (s := intervalPrimes K Y) (fun p _ => h0 p)
    (fun p hp => add_le_add le_rfl
      (div_le_div_of_nonneg_right (hvY p (mem_Ioc.mp (mem_filter.mp hp).1).1)
        (Nat.cast_nonneg _)))).trans (hP K Y (hZ.trans hZK) hKY 1 zero_le_one)
  have hlogZ : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  calc
    _ ≤ (Real.exp (A*v)*(Real.log (K : ℝ)/Real.log (Z : ℝ))^v)*
        (Real.exp (A*1)*(Real.log (Y : ℝ)/Real.log (K : ℝ))^(1 : ℝ)) :=
      mul_le_mul hleft hright (prod_nonneg fun p _ => h0 p) (by positivity)
    _ = _ := by
      rw [Real.rpow_one,mul_one,sub_eq_add_neg,Real.rpow_add (div_pos hlogK hlogZ),
        Real.rpow_neg_one]
      field_simp

/-- The same two prime bands pay for a initial interval and for every prescribed
logarithmic band above the change of tilt. -/
theorem mixed_squarefree_bands {v : ℝ} (hv : 0 ≤ v) :
    ∃ C > (0 : ℝ), ∀ Z K : ℕ, 2 ≤ Z → Z ≤ K →
      ∀ f : ℕ → ℝ, (∀ p, 0 ≤ f p) → (∀ p, f p ≤ 1) →
      (∀ p ≤ Z, f p = 0) → (∀ p ≤ K, f p ≤ v) →
      ∀ J : ℕ, K ≤ J →
        ((∑ b ∈ Ioc 0 J, squarefreeWeight f b/(b : ℝ)) ≤
            C*(Real.log (J : ℝ)/Real.log (Z : ℝ))*
              (Real.log (K : ℝ)/Real.log (Z : ℝ))^(v-1)) ∧
        (∀ V : ℝ, Real.log (K : ℝ) ≤ V → V ≤ Real.log (J : ℝ) →
          (∑ b ∈ (Ioc 0 J).filter (fun b : ℕ => V ≤ Real.log (b : ℝ)),
            squarefreeWeight f b/(b : ℝ)) ≤
            ((Real.log (J : ℝ)-V)/Real.log 2+2)*
              (C/Real.log (Z : ℝ)*(Real.log (K : ℝ)/Real.log (Z : ℝ))^(v-1))) := by
  obtain ⟨A,hA,hP⟩ := mixed_prime_product hv
  let D := (8+4*Real.log 4)*A
  have hD : 0 < D := by dsimp [D]; positivity
  have hAD : A ≤ D := by
    dsimp only [D]
    have h : 1 ≤ 8+4*Real.log 4 := by linarith [Real.log_nonneg (by norm_num : 1 ≤ (4 : ℝ))]
    exact le_mul_of_one_le_left hA.le h
  refine ⟨D,hD,fun Z K hZ hZK f hf hf₁ hz hvK J hKJ => ?_⟩
  have hlogZ : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hp (p : ℕ) (hp : p.Prime) : f p ≤ Real.sqrt (p : ℝ) := by
    apply (hf₁ p).trans
    have h : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h
  let W := Real.log (Z : ℝ)
  let R := (Real.log (K : ℝ)/W)^(v-1)
  have hW : 0 < W := hlogZ
  have hR : 0 ≤ R := Real.rpow_nonneg (div_nonneg hlogK.le hW.le) _
  constructor
  · refine (squarefree_harmonic_euler hf J).trans ?_
    refine (hP Z K J hZ hZK hKJ f hf hz hvK (fun p _ => hf₁ p)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAD (by positivity)) hR
  · intro V hV hVJ
    change _ ≤ _ * (D/W*R)
    apply squarefree_log_band_of_dyadic K J (hZ.trans hZK) V hV hVJ f hf _ (by positivity)
    intro Y hKY _
    have hlogY : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
    refine (squarefree_dyadic_harmonic hf (K := 1) zero_le_one (fun p _ => hf₁ p) hp
      Y (hZ.trans (hZK.trans hKY))).trans ?_
    refine (mul_le_mul_of_nonneg_left (hP Z K Y hZ hZK hKY f hf hz hvK (fun p _ => hf₁ p))
      (by positivity)).trans_eq ?_
    change (8+4*1*Real.log 4)/Real.log (Y : ℝ)*(A*(Real.log (Y : ℝ)/W)*R) = D/W*R
    dsimp only [D]
    field_simp <;> ring

end
end B22BalancedPositiveTiltBands

end

section

open Finset
open scoped Classical

namespace B22BalancedDivisorMoments

noncomputable section

open ErdosStraus.PrimeEstimates.Mertens
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337

set_option maxHeartbeats 1300000 in
private theorem reciprocal_euler_factor_bound (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ p : ℕ, p.Prime →
      (∑' j : ℕ, ((j+1 : ℕ) : ℝ)^r * ((p : ℝ)⁻¹)^j) ≤ 1 + C/(p : ℝ) := by
  let f (j : ℕ) : ℝ := ((j+2 : ℕ) : ℝ)^r * ((1/2 : ℝ))^j
  have hf : Summable f := by
    have h : Summable (fun j : ℕ => ((j+1 : ℕ) : ℝ)^r * (1/2 : ℝ)^j) :=
      (summable_successor_pow_geometric r (by norm_num) (by norm_num)).of_norm
    convert ((summable_nat_add_iff 1).2 h).mul_left (2 : ℝ) using 1
    funext j
    dsimp [f]
    push_cast
    rw [pow_succ ((1/2 : ℝ)) j]
    ring
  refine ⟨∑' j, f j, tsum_nonneg (fun j => by dsimp [f]; positivity), fun p hp => ?_⟩
  let q : ℝ := (p : ℝ)⁻¹
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq : 0 < q := by dsimp [q]; positivity
  have hq2 : q ≤ 1/2 := by
    dsimp [q]
    exact (inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < p)).mpr (by linarith)
  have hq1 : q < 1 := hq2.trans_lt (by norm_num)
  let g (j : ℕ) : ℝ := ((j+1 : ℕ) : ℝ)^r * q^j
  have hg : Summable g := (summable_successor_pow_geometric r hq hq1).of_norm
  change (∑' j, g j) ≤ _
  have hadd : g 0 + (∑' j : ℕ, g (j+1)) = ∑' j : ℕ, g j :=
    (((summable_nat_add_iff 1).2 hg).hasSum.zero_add (f := g)).tsum_eq.symm
  rw [← hadd]
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0]
  have hle (j : ℕ) : g (j+1) ≤ q*f j := by
    dsimp only [g,f]
    rw [show j+1+1 = j+2 by omega,pow_succ q j]
    calc
      _ = q * (((j+2 : ℕ) : ℝ)^r * q^j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hq.le hq2 j) (by positivity)) hq.le
  have hb := ((summable_nat_add_iff 1).2 hg).tsum_le_tsum hle (hf.mul_left q)
  rw [tsum_mul_left] at hb
  rw [div_eq_inv_mul]
  linarith

/-- Uniform summatory divisor moments through the finite Euler product.
The proof uses only the explicitly imported Mertens estimate. -/
theorem divisor_moment_bound (r : ℕ) :
    ∃ C > (0 : ℝ), ∃ K : ℕ, ∀ N : ℕ, 2 ≤ N →
      (∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ)^r) ≤
        C * (N : ℝ) * (1 + Real.log (N : ℝ))^K := by
  obtain ⟨A,hA,hEuler⟩ := reciprocal_euler_factor_bound r
  obtain ⟨M,hM,hPr⟩ := mertensSecond
  let D := mertensSecondConstant + M/Real.log 2
  let K := ⌈A⌉₊
  refine ⟨Real.exp (A*D),Real.exp_pos _,K,fun N hN => ?_⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hNr
  have hlogN0 := hlog2.trans_le hlogN
  have hMertens := hPr (N : ℝ) hNr
  rw [Nat.floor_natCast] at hMertens
  have hrecip : primeReciprocalSum N ≤ Real.log (Real.log (N : ℝ)) + D := by
    dsimp [D]
    linarith [(abs_le.mp hMertens).2,div_le_div_of_nonneg_left hM.le hlog2 hlogN]
  have hbase : 1 ≤ 1+Real.log (N : ℝ) := by linarith
  have hsmooth (n : ℕ) (hn : n ∈ Ioc 0 N) : n ∈ (N+1).smoothNumbers :=
    Nat.mem_smoothNumbers_of_lt (mem_Ioc.mp hn).1 (Nat.lt_succ_of_le (mem_Ioc.mp hn).2)
  have hprime : (N+1).primesBelow = primesUpTo N := by
    ext p
    simp [Nat.mem_primesBelow, and_comm]
  have hseries := divisor_harmonic_sum_le_euler_product r (N+1) (Ioc 0 N) hsmooth
  rw [hprime] at hseries
  have hlocal :
      (∏ p ∈ primesUpTo N, ∑' j : ℕ, ((j+1 : ℕ) : ℝ)^r * ((p : ℝ)⁻¹)^j) ≤
        Real.exp (A*D) * (1+Real.log (N : ℝ))^K := by
    calc
      _ ≤ ∏ p ∈ primesUpTo N, Real.exp (A/(p : ℝ)) := by
        refine prod_le_prod₀ (fun _ _ => tsum_nonneg (fun _ => by positivity)) fun p hp => ?_
        exact (hEuler _ (mem_primesUpTo.mp hp).1).trans (by
          simpa only [add_comm] using Real.add_one_le_exp (A/(p : ℝ)))
      _ = Real.exp (A * primeReciprocalSum N) := by
        rw [← Real.exp_sum, primeReciprocalSum, mul_sum]
        congr 1
        exact sum_congr rfl fun p _ => by ring
      _ ≤ Real.exp (A*(Real.log (Real.log (N : ℝ))+D)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrecip hA)
      _ = Real.exp (A*D) * (Real.log (N : ℝ))^A := by
        rw [mul_add, Real.exp_add, mul_comm, Real.rpow_def_of_pos hlogN0, mul_comm (Real.log _) A]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        rw [← Real.rpow_natCast]
        exact (Real.rpow_le_rpow hlogN0.le (by linarith) hA).trans
          (Real.rpow_le_rpow_of_exponent_le hbase (Nat.le_ceil A))
  calc
    _ ≤ (N : ℝ) * ∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ)^r / (n : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
      have hn1 : (n : ℝ) ≤ N := by exact_mod_cast (mem_Ioc.mp hn).2
      rw [← mul_div_assoc,le_div_iff₀ hn0]
      nlinarith [mul_le_mul_of_nonneg_right hn1 (show 0 ≤ (n.divisors.card : ℝ)^r by positivity)]
    _ ≤ (N : ℝ) * (Real.exp (A*D) * (1+Real.log (N : ℝ))^K) :=
      mul_le_mul_of_nonneg_left (hseries.trans hlocal) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Transfer a small support count in the original position variable to a bound
for signed weights even when both sides carry fixed powers of the divisor count. -/
theorem sparse_positions_squared (r : ℕ) :
    ∃ C > (0 : ℝ), ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ s ⊆ Ioo 0 n,
      ∀ (w : ℕ → ℂ) (B : ℝ), 0 ≤ B →
        (∀ x ∈ s, ‖w x‖ ≤ B * ((x.divisors.card : ℝ)^r * (((n-x).divisors.card : ℝ)^r))) →
        ‖∑ x ∈ s, w x‖^2 ≤
          B^2 * (s.card : ℝ) * (C * (n : ℝ) * (1+Real.log (n : ℝ))^K) := by
  obtain ⟨C,hC,K,hM⟩ := divisor_moment_bound (4*r)
  refine ⟨C,hC,K,fun n hn s hs w B hB hw => ?_⟩
  let a (x : ℕ) : ℝ := (x.divisors.card : ℝ)^r
  let t (x : ℕ) : ℕ := n-x
  let V : ℝ := C * (n : ℝ) * (1+Real.log (n : ℝ))^K
  have ha (x : ℕ) : 0 ≤ a x := by dsimp [a]; positivity
  have ha4 (x : ℕ) : a x ^ 4 = (x.divisors.card : ℝ)^(4*r) := by
    simp [a, ← pow_mul, Nat.mul_comm]
  have ht : ∀ x ∈ s, t x ∈ Ioc 0 n := by
    intro x hx
    have h := mem_Ioo.mp (hs hx)
    exact mem_Ioc.mpr ⟨by dsimp [t]; omega,Nat.sub_le _ _⟩
  have hinj : Set.InjOn t ↑s := by
    intro x hx y hy hxy
    have hx' := (mem_Ioo.mp (hs hx)).2
    have hy' := (mem_Ioo.mp (hs hy)).2
    dsimp [t] at hxy
    omega
  have hn' : s ⊆ Ioc 0 n := fun x hx => by
    obtain ⟨hx₀,hxn⟩ := mem_Ioo.mp (hs hx)
    exact mem_Ioc.mpr ⟨hx₀,hxn.le⟩
  have hleft : (∑ x ∈ s, a x ^ 4) ≤ V := by
    simp_rw [ha4]
    exact (sum_le_sum_of_subset_of_nonneg hn' fun x _ _ => by positivity).trans (hM n hn)
  have hright : (∑ x ∈ s, a (t x) ^ 4) ≤ V := by
    rw [← sum_image (f := fun x => a x^4) hinj]
    simp_rw [ha4]
    have hi : s.image t ⊆ Ioc 0 n := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact ht x hx
    exact (sum_le_sum_of_subset_of_nonneg hi fun x _ _ => by positivity).trans (hM n hn)
  have hcompare :
      (∑ x ∈ s, (a x * a (t x)) ^ 2) ≤ V := by
    calc
      _ ≤ ∑ x ∈ s, (a x^4 + a (t x)^4)/2 := by
        refine sum_le_sum fun x _ => ?_
        nlinarith [sq_nonneg (a x^2-a (t x)^2)]
      _ = ((∑ x ∈ s, a x^4)+(∑ x ∈ s, a (t x)^4))/2 := by rw [← sum_div, sum_add_distrib]
      _ ≤ _ := by linarith
  have hsum :
      (∑ x ∈ s, a x * a (t x))^2 ≤ (s.card : ℝ) * V := by
    have hc := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun x => a x * a (t x))
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left hcompare (Nat.cast_nonneg _))
  have htriangle : ‖∑ x ∈ s, w x‖ ≤ B * ∑ x ∈ s, a x * a (t x) := by
    rw [mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum hw)
  calc
    _ ≤ (B * ∑ x ∈ s, a x * a (t x))^2 := pow_le_pow_left₀ (norm_nonneg _) htriangle _
    _ = B^2 * (∑ x ∈ s, a x * a (t x))^2 := mul_pow _ _ _
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

end
end B22BalancedDivisorMoments

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedSquareError

noncomputable section

open B22BalancedDivisorMoments
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def squarePositions (n Z : ℕ) : Finset ℕ :=
  (Ioo 0 n).filter (fun x => ∃ p > Z, p^2 ∣ x)

def badSquarePositions (n Z : ℕ) : Finset ℕ :=
  (Ioo 0 n).filter (fun x => (∃ p > Z, p^2 ∣ x) ∨ (∃ p > Z, p^2 ∣ n-x))

theorem squarePositions_card {n Z : ℕ} (hZ : 0 < Z) (hZn : Z ≤ n) :
    ((squarePositions n Z).card : ℝ) ≤ (n : ℝ)/(Z : ℝ) := by
  let A (p : ℕ) := (Ioc 0 n).filter (fun x => p^2 ∣ x)
  have hsub : squarePositions n Z ⊆ (Ioc Z n).biUnion A := by
    intro x hx
    obtain ⟨hx,p,hp,hpx⟩ := mem_filter.mp hx
    obtain ⟨hx₀,hxn⟩ := mem_Ioo.mp hx
    have hp₀ : 0 < p := hZ.trans hp
    have hpn : p ≤ n := by
      refine le_trans ?_ ((Nat.le_of_dvd hx₀ hpx).trans hxn.le)
      exact Nat.le_self_pow (by decide : 2 ≠ 0) p
    exact mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨hp,hpn⟩,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hx₀,hxn.le⟩,hpx⟩⟩
  calc
    _ ≤ (((Ioc Z n).biUnion A).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ p ∈ Ioc Z n, ((A p).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (card_biUnion_le (s := Ioc Z n) (t := A))
    _ ≤ ∑ p ∈ Ioc Z n, (n : ℝ)*((p : ℝ)^2)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      have hp₀ : 0 < p := hZ.trans (mem_Ioc.mp hp).1
      have hpR : (0 : ℝ) < p := by positivity
      dsimp [A]
      rw [Nat.Ioc_filter_dvd_card_eq_div, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hpR)]
      exact_mod_cast Nat.div_mul_le_self n (p^2)
    _ ≤ _ := by
      rw [← mul_sum,div_eq_mul_inv]
      have h := sum_Ioc_inv_sq_le_sub (α := ℝ) hZ.ne' hZn
      refine mul_le_mul_of_nonneg_left (h.trans ?_) (Nat.cast_nonneg _)
      exact sub_le_self _ (by positivity)

/-- A uniform count of physical positions contaminated by a large marked square
on either side of the fixed target. -/
theorem badSquarePositions_card {n Z : ℕ} (hZ : 0 < Z) (hZn : Z ≤ n) :
    ((badSquarePositions n Z).card : ℝ) ≤ (2 : ℝ)*(n : ℝ)/(Z : ℝ) := by
  let A := squarePositions n Z
  let B := (Ioo 0 n).filter (fun x => ∃ p > Z, p^2 ∣ n-x)
  have hEq : badSquarePositions n Z = A ∪ B := by
    ext x
    simp only [badSquarePositions,A,B,squarePositions,mem_filter,mem_union,and_or_left]
  have hB : B.card ≤ A.card := by
    apply card_le_card_of_injOn (fun x : ℕ => n-x)
    · intro x hx
      change x ∈ B at hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      have hxi := mem_Ioo.mp hx
      change n-x ∈ A
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,hp⟩
    · intro x hx y hy he
      have hx' := (mem_Ioo.mp (mem_filter.mp (show x ∈ B from hx)).1).2
      have hy' := (mem_Ioo.mp (mem_filter.mp (show y ∈ B from hy)).1).2
      change n-x = n-y at he
      omega
  have h := (card_union_le (s := A) (t := B)).trans (Nat.add_le_add_left hB _)
  have he : ((badSquarePositions n Z).card : ℝ) ≤ (A.card : ℝ)+(A.card : ℝ) := by
    rw [hEq]
    exact_mod_cast h
  rw [two_mul,add_div]
  exact he.trans (add_le_add (squarePositions_card hZ hZn) (squarePositions_card hZ hZn))

private theorem fibre_weight_sum_le (n x : ℕ) (s : Finset ProductRow) (hs : s ⊆ products n) :
    (∑ v ∈ s.filter (fun v => physical v = x), ‖rowWeight n v‖) ≤
      (x.divisors.card : ℝ)^2 * logScale n := by
  let F := s.filter (fun v => physical v = x)
  let d : ℝ := x.divisors.card
  have hD : 0 ≤ d := Nat.cast_nonneg _
  have hL : 0 ≤ logScale n := zero_le_one.trans (one_le_logScale n)
  have hcardN : F.card ≤ x.divisors.card :=
    (card_le_card (filter_subset_filter _ hs)).trans (card_physical_fiber_le n x)
  have hcard : (F.card : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hcardN
  calc
    _ ≤ ∑ _v ∈ F, d * logScale n := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨hv',hx⟩ := mem_filter.mp hv
      obtain ⟨ha,hp,_,_,_,hpn⟩ := products_info (hs hv')
      have hDv : (v.1.divisors.card : ℝ) ≤ d := by
        apply Nat.cast_le.mpr
        refine card_le_card fun e he => Nat.mem_divisors.mpr ⟨?_,?_⟩
        · rw [← hx]
          exact (Nat.dvd_of_mem_divisors he).trans (dvd_mul_right _ _)
        · rw [← hx]
          exact (Nat.mul_pos ha hp).ne'
      have hlog : Real.log (v.2 : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hpn)
      rw [norm_rowWeight_eq]
      refine mul_le_mul ((norm_shortWeight_le_divisors n _).trans hDv) ?_
        ArithmeticFunction.vonMangoldt_nonneg hD
      exact ArithmeticFunction.vonMangoldt_le_log.trans (hlog.trans (by unfold logScale; linarith))
    _ = (F.card : ℝ)*(d*logScale n) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ d*(d*logScale n) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hD hL)
    _ = _ := by dsimp [d]; ring

set_option maxHeartbeats 1000000 in
/-- The original exact product sum over a specified set of physical positions,
with any additional sharp pair mask and both original signed weights. -/
theorem exact_positions_squared :
    ∃ C > (0 : ℝ), ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ A : Finset ℕ, A ⊆ Ioo 0 n →
      ∀ (s t : Finset ProductRow), s ⊆ products n → t ⊆ products n →
      ∀ mask : ProductRow → ProductRow → Prop,
        ‖exactMasked n s t (fun v w => mask v w ∧ physical v ∈ A)‖^2 ≤
          (logScale n)^4 * (A.card : ℝ) * (C*(n : ℝ)*(logScale n)^K) := by
  obtain ⟨C,hC,K,hM⟩ := sparse_positions_squared 2
  refine ⟨C,hC,K,fun n hn A hA s t hs ht mask => ?_⟩
  let F (v : ProductRow) : ℂ :=
    ∑ w ∈ t, if physical v+physical w=n ∧ mask v w then rowWeight n v*rowWeight n w else 0
  let G (x : ℕ) : ℂ := ∑ v ∈ s.filter (fun v => physical v = x), F v
  have he : exactMasked n s t (fun v w => mask v w ∧ physical v ∈ A) =
      ∑ x ∈ A, G x := by
    rw [show (∑ x ∈ A, G x) = ∑ v ∈ s.filter (fun v => physical v ∈ A), F v from
      sum_fiberwise_eq_sum_filter s A physical F]
    unfold exactMasked
    rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : physical v ∈ A <;> simp [F,hv]
  have hG (x : ℕ) (hx : x ∈ A) : ‖G x‖ ≤ (logScale n)^2 *
      ((x.divisors.card : ℝ)^2 * (((n-x).divisors.card : ℝ)^2)) := by
    let R := t.filter (fun w => physical w = n-x)
    have hb (v : ProductRow) (hv : v ∈ s.filter (fun v => physical v = x)) :
        ‖F v‖ ≤ ‖rowWeight n v‖ * ∑ w ∈ R, ‖rowWeight n w‖ := by
      have hv' := (mem_filter.mp hv).2
      have hx' := (mem_Ioo.mp (hA hx)).2
      have heq (w : ProductRow) : physical v+physical w=n ↔ physical w=n-x := by omega
      unfold F
      simp only [heq]
      rw [← sum_filter]
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, mul_sum]
      apply sum_le_sum_of_subset_of_nonneg
      · intro w hw
        exact mem_filter.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2.1⟩
      · intro w _ _
        positivity
    have hR : (∑ w ∈ R, ‖rowWeight n w‖) ≤ ((n-x).divisors.card : ℝ)^2 * logScale n :=
      fibre_weight_sum_le n (n-x) t ht
    have hR₀ : 0 ≤ ∑ w ∈ R, ‖rowWeight n w‖ := by positivity
    calc
      _ ≤ ∑ v ∈ s.filter (fun v => physical v = x), ‖F v‖ := norm_sum_le _ _
      _ ≤ (∑ v ∈ s.filter (fun v => physical v = x), ‖rowWeight n v‖) *
        (∑ w ∈ R, ‖rowWeight n w‖) := by
        rw [sum_mul]
        exact sum_le_sum hb
      _ ≤ ((x.divisors.card : ℝ)^2*logScale n)*(((n-x).divisors.card : ℝ)^2*logScale n) := by
        exact mul_le_mul (fibre_weight_sum_le n x s hs) hR hR₀
          (mul_nonneg (by positivity) (zero_le_one.trans (one_le_logScale n)))
      _ = _ := by ring
  rw [he]
  calc
    _ ≤ ((logScale n)^2)^2*(A.card : ℝ)*(C*(n : ℝ)*(logScale n)^K) :=
      hM n hn A hA G ((logScale n)^2) (sq_nonneg _) hG
    _ = _ := by rw [← pow_mul]

/-- Marked-square deletion specialized to the original product sum. -/
theorem exact_marked_square_error_squared :
    ∃ C > (0 : ℝ), ∃ K : ℕ, ∀ n Z : ℕ, 2 ≤ n → 0 < Z → Z ≤ n →
      ∀ (s t : Finset ProductRow), s ⊆ products n → t ⊆ products n →
      ∀ mask : ProductRow → ProductRow → Prop,
        ‖exactMasked n s t (fun v w => mask v w ∧ physical v ∈ badSquarePositions n Z)‖^2 ≤
          (logScale n)^4 * (2*(n : ℝ)/(Z : ℝ)) * (C*(n : ℝ)*(logScale n)^K) := by
  obtain ⟨C,hC,K,hM⟩ := exact_positions_squared
  refine ⟨C,hC,K,fun n Z hn hZ hZn s t hs ht mask => ?_⟩
  have hl := hM n hn (badSquarePositions n Z) (filter_subset _ _) s t hs ht mask
  refine hl.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (badSquarePositions_card hZ hZn) (by positivity))
    (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (one_le_logScale n)) K))

end
end B22BalancedMarkedSquareError

end

section

open Finset ArithmeticFunction
open scoped Classical

namespace B22BalancedTiltedPrimeDensity

noncomputable section

open B22BalancedRoughMoment B22BalancedPrimeProduct
open ErdosStraus.PrimeEstimates.Mertens

/-- A single exact prime range for the two weights of the tilted square. -/
def sievePrimes (K : ℕ) : Finset ℕ := primesUpTo K

def tiltWeight (Z : ℕ) (u : ℝ) (p : ℕ) : ℝ :=
  if p ≤ Z then 1 else 1-u

def diagonalWeight (Z K : ℕ) (u : ℝ) (p : ℕ) : ℝ :=
  if p ≤ Z then u else if p ≤ K then u/(1-(1-u)/(p : ℝ)) else 1

theorem actual_diagonalWeight {Z K p : ℕ} {u : ℝ} (hp : p.Prime) (hpZ : Z < p) :
    localDensity (sievePrimes K) (tiltWeight Z u) p = diagonalWeight Z K u p := by
  by_cases h : p ≤ K
  · simp [localDensity,sievePrimes,tiltWeight,diagonalWeight,mem_primesUpTo,hp,h,not_le.mpr hpZ]
  · simp [localDensity,sievePrimes,diagonalWeight,mem_primesUpTo,hp,h,not_le.mpr hpZ]

/-- The exact local density is squeezed between the original tilt and one.
In the middle prime band its excess is bounded by the reciprocal prime. -/
theorem diagonalWeight_bounds {Z K : ℕ} {u : ℝ} (hZ : 2 ≤ Z) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (∀ p, u ≤ diagonalWeight Z K u p ∧ diagonalWeight Z K u p ≤ 1) ∧
      (∀ p, Z < p → p ≤ K → diagonalWeight Z K u p ≤ u+(p : ℝ)⁻¹) := by
  have hb (p : ℕ) (hp : Z < p) : 0 < 1-(1-u)/(p : ℝ) ∧
      1-u ≥ (1-u)/(p : ℝ) := by
    have h₁ : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    have h₂ : 0 < (p : ℝ) := zero_lt_one.trans h₁
    have h₃ : 0 ≤ 1-u := by linarith
    exact ⟨sub_pos.mpr ((div_lt_one h₂).mpr (by linarith)),
      (div_le_iff₀ h₂).mpr (le_mul_of_one_le_right h₃ h₁.le)⟩
  constructor
  · intro p
    by_cases hp : p ≤ Z
    · simp [diagonalWeight,hp,hu']
    · by_cases hk : p ≤ K
      · simp only [diagonalWeight,ite_eq_right hp,ite_eq_left hk]
        have hpb := hb p (not_le.mp hp)
        refine ⟨(le_div_iff₀ hpb.1).mpr ?_,(div_le_one hpb.1).mpr (by linarith only [hpb.2])⟩
        rw [mul_sub,mul_one]
        exact sub_le_self _ (by positivity)
      · simp [diagonalWeight,hp,hk,hu']
  · intro p hp hk
    have hpb := hb p hp
    have h₁ : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    have h₂ : 0 < (p : ℝ) := zero_lt_one.trans h₁
    rw [diagonalWeight,ite_eq_right (not_le.mpr hp),ite_eq_left hk]
    apply (div_le_iff₀ hpb.1).mpr
    have hc : (p : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ h₂).mpr h₁.le
    have hprod : u*(1-u)+(1-u)*(p : ℝ)⁻¹ ≤ 1 := by
      refine (add_le_add_right (mul_le_mul_of_nonneg_left hc (show 0 ≤ 1-u by linarith)) _).trans ?_
      nlinarith only [sq_nonneg u]
    have hh : 0 ≤ (1-u*(1-u)-(1-u)*(p : ℝ)⁻¹)*(p : ℝ)⁻¹ :=
      mul_nonneg (by linarith only [hprod]) (inv_nonneg.mpr h₂.le)
    rw [div_eq_mul_inv]
    nlinarith only [hh]

/-- The finite progression density supplies both the small-prime roughness
factor and the middle-prime tilt factor, uniformly for the moving cutoffs. -/
theorem tiltedDensity_upper {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ C > (0 : ℝ), ∀ Z K : ℕ, 2 ≤ Z → Z ≤ K →
      sieveDensity (sievePrimes K) (tiltWeight Z u) ≤
        C/Real.log (Z : ℝ)*(Real.log (K : ℝ)/Real.log (Z : ℝ))^(u-1) := by
  obtain ⟨A,hA,hM⟩ := mertensSecond
  obtain ⟨B,hB,hInt⟩ := mertens_prime_interval
  let a := mertensSecondConstant - A/Real.log 2
  refine ⟨Real.exp (-a+(1-u)*B),Real.exp_pos _,?_⟩
  intro Z K hZ hZK
  have hZ' : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogZ : 0 < Real.log (Z : ℝ) := hlog2.trans_le (Real.log_le_log (by norm_num) hZ')
  have hlogK : 0 < Real.log (K : ℝ) :=
    hlogZ.trans_le (Real.log_le_log (by positivity) (by exact_mod_cast hZK))
  have hsumZ : Real.log (Real.log (Z : ℝ))+a ≤ primeReciprocalSum Z := by
    have h := hM (Z : ℝ) hZ'
    rw [Nat.floor_natCast] at h
    have h' := h.trans (div_le_div_of_nonneg_left hA.le hlog2
      (Real.log_le_log (by norm_num) hZ'))
    dsimp only [a]
    linarith [(abs_le.mp h').1]
  have hsumI : Real.log (Real.log (K : ℝ))-Real.log (Real.log (Z : ℝ))-B ≤
      ∑ p ∈ intervalPrimes Z K, (1 : ℝ)/(p : ℝ) := by
    linarith [(abs_le.mp (hInt Z K hZ hZK)).1]
  have he : primesUpTo Z ∪ intervalPrimes Z K = sievePrimes K := by
    ext p
    simp only [sievePrimes,mem_union,mem_primesUpTo,intervalPrimes,mem_filter,mem_Ioc]
    constructor
    · rintro (⟨hp,hl⟩ | ⟨⟨_,hl⟩,hp⟩)
      · exact ⟨hp,hl.trans hZK⟩
      · exact ⟨hp,hl⟩
    · rintro ⟨hp,hl⟩
      exact (le_or_gt p Z).elim (fun h => Or.inl ⟨hp,h⟩) (fun h => Or.inr ⟨⟨h,hl⟩,hp⟩)
  have hd : Disjoint (primesUpTo Z) (intervalPrimes Z K) :=
    disjoint_left.mpr fun p hp h =>
      (not_lt_of_ge (mem_primesUpTo.mp hp).2) (mem_Ioc.mp (mem_filter.mp h).1).1
  have hs : (∑ p ∈ sievePrimes K, tiltWeight Z u p/(p : ℝ)) =
      primeReciprocalSum Z+(1-u)*∑ p ∈ intervalPrimes Z K, (1 : ℝ)/(p : ℝ) := by
    rw [← he,sum_union hd,mul_sum]
    congr 1
    · exact sum_congr rfl fun p hp => by rw [tiltWeight,ite_eq_left (mem_primesUpTo.mp hp).2]
    · exact sum_congr rfl fun p hp => by
        rw [tiltWeight,ite_eq_right (not_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).1),mul_one_div]
  unfold sieveDensity
  calc
    _ ≤ ∏ p ∈ sievePrimes K, Real.exp (-(tiltWeight Z u p/(p : ℝ))) := by
      refine prod_le_prod₀ (fun p hp => ?_) fun p _ => ?_
      · have hp' := (mem_primesUpTo.mp hp).1
        have hP : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_le
        have hw : tiltWeight Z u p ≤ 1 := by
          by_cases hpZ : p ≤ Z <;> simp [tiltWeight,hpZ,hu]
        exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hP)).mpr (hw.trans hP))
      · simpa [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(tiltWeight Z u p/(p : ℝ)))
    _ = Real.exp (-(∑ p ∈ sievePrimes K, tiltWeight Z u p/(p : ℝ))) := by rw [← Real.exp_sum,sum_neg_distrib]
    _ ≤ Real.exp (-(Real.log (Real.log (Z : ℝ))+a+(1-u)*
        (Real.log (Real.log (K : ℝ))-Real.log (Real.log (Z : ℝ))-B))) := by
      rw [Real.exp_le_exp,neg_le_neg_iff,hs]
      exact add_le_add hsumZ (mul_le_mul_of_nonneg_left hsumI (by linarith))
    _ = _ := by
      have hinv : (Real.log (Z : ℝ))⁻¹ = Real.exp (-Real.log (Real.log (Z : ℝ))) := by
        rw [Real.exp_neg,Real.exp_log hlogZ]
      rw [Real.rpow_def_of_pos (div_pos hlogK hlogZ),Real.log_div hlogK.ne' hlogZ.ne',div_eq_mul_inv,
        hinv,← Real.exp_add,← Real.exp_add]
      congr 1
      ring

end
end B22BalancedTiltedPrimeDensity

end

section

open Finset
open scoped Classical

namespace B22BalancedInverseTilt

noncomputable section

open B22BalancedSquarefreeCount B22BalancedPositiveTiltBands B22BalancedMarkedSquareError
open B22BalancedDivisorMoments B22BalancedTiltedPrimeDensity B22BalancedRoughMoment B22BalancedPrimeProduct
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open ErdosStraus.PrimeEstimates.Mertens

def roughPrefix (Z X : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter (fun y => ∀ p ∈ y.primeFactors, Z < p)

def middleFactors (Z K y : ℕ) : Finset ℕ :=
  y.primeFactors.filter (fun p => Z < p ∧ p ≤ K)

def inverseTilt (Z K : ℕ) (u : ℝ) (y : ℕ) : ℝ :=
  u⁻¹^(middleFactors Z K y).card

def inversePrimeWeight (Z K : ℕ) (u : ℝ) (p : ℕ) : ℝ :=
  if p ≤ Z then 0 else if p ≤ K then u⁻¹ else 1

theorem squarefree_inverse_eq {Z K y : ℕ} {u : ℝ} (hy : Squarefree y)
    (hr : ∀ p ∈ y.primeFactors, Z < p) :
    squarefreeWeight (inversePrimeWeight Z K u) y = inverseTilt Z K u y := by
  unfold squarefreeWeight inverseTilt middleFactors
  rw [ite_eq_left hy,← prod_const,prod_filter]
  refine prod_congr rfl fun p hp => ?_
  have hZ := hr p hp
  by_cases hK : p ≤ K <;> simp [inversePrimeWeight,not_le.mpr hZ,hZ,hK]

/-- The exact inverse tilt is bounded by the ordinary divisor function, also
on numbers with repeated prime factors. -/
theorem inverseTilt_le_divisors {Z K y : ℕ} {u : ℝ} (hy : 0 < y) (hu : 1/2 ≤ u) :
    inverseTilt Z K u y ≤ (y.divisors.card : ℝ) := by
  let F := middleFactors Z K y
  have hf (U : Finset ℕ) (hU : U ∈ F.powerset) : U ⊆ y.primeFactors :=
    (mem_powerset.mp hU).trans (filter_subset _ _)
  have hcard : F.powerset.card ≤ y.divisors.card := by
    refine card_le_card_of_injOn (fun U : Finset ℕ => ∏ p ∈ U, p) ?_ ?_
    · intro U hU
      exact Nat.mem_divisors.mpr
        ⟨(Finset.prod_dvd_prod_of_subset U y.primeFactors id (hf U hU)).trans (Nat.prod_primeFactors_dvd y),hy.ne'⟩
    · intro U hU V hV he
      change (∏ p ∈ U, p) = ∏ p ∈ V, p at he
      have h₁ := Nat.primeFactors_prod (s := U) (fun p hp => Nat.prime_of_mem_primeFactors (hf U hU hp))
      have h₂ := Nat.primeFactors_prod (s := V) (fun p hp => Nat.prime_of_mem_primeFactors (hf V hV hp))
      rw [he,h₂] at h₁
      exact h₁.symm
  rw [card_powerset] at hcard
  have hu₀ : 0 < u := by linarith
  have hu₂ : u⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1/2) hu
    norm_num at h
    exact h
  exact (pow_le_pow_left₀ (inv_nonneg.mpr hu₀.le) hu₂ _).trans (by exact_mod_cast hcard)

/-- For rough inputs, a nonsquarefree integer has a square divisor above
the actual rough cutoff. Its inverse tilt is paid for by the divisor moment. -/
theorem inverseTilt_nonsquare_bound :
    ∃ C > (0 : ℝ), ∃ J : ℕ, ∀ Z K X : ℕ, 1 ≤ Z → Z ≤ X → 1 ≤ X →
      ∀ u : ℝ, 1/2 ≤ u →
        (∑ y ∈ (roughPrefix Z X).filter (fun y => ¬Squarefree y), inverseTilt Z K u y) ≤
          C*(X : ℝ)*((1+Real.log ((X+1 : ℕ) : ℝ))^J)/Real.sqrt (Z : ℝ) := by
  obtain ⟨C,hC,J,hDiv⟩ := divisor_moment_bound 2
  refine ⟨2*Real.sqrt C,by positivity,J,?_⟩
  intro Z K X hZ hZX hX u hu
  let S := (roughPrefix Z X).filter (fun y => ¬Squarefree y)
  let F := ((X+1 : ℕ) : ℝ)
  let L := 1+Real.log F
  have hF : (2 : ℕ) ≤ X+1 := by omega
  have hL : 1 ≤ L := by dsimp [L,F]; linarith [Real.log_natCast_nonneg (X+1)]
  have hS₁ : S ⊆ squarePositions (X+1) Z := by
    intro y hy
    obtain ⟨hyR,hySq⟩ := mem_filter.mp hy
    obtain ⟨hyI,hyP⟩ := mem_filter.mp hyR
    obtain ⟨hy0,hyX⟩ := mem_Ioc.mp hyI
    have hSq := (Nat.squarefree_iff_prime_squarefree).not.mp hySq
    push_neg at hSq
    obtain ⟨p,hp,hpd⟩ := hSq
    have hpF := Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_right p p).trans hpd,hy0.ne'⟩
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hy0,by omega⟩,p,hyP p hpF,by simpa only [pow_two] using hpd⟩
  have hS₂ : S ⊆ Ioc 0 (X+1) := fun y hy =>
    Ioc_subset_Ioc_right (Nat.le_succ X) (mem_filter.mp (mem_filter.mp hy).1).1
  have hCount : (S.card : ℝ) ≤ F/(Z : ℝ) := by
    refine (show (S.card : ℝ) ≤ ((squarePositions (X+1) Z).card : ℝ) by
      exact_mod_cast card_le_card hS₁).trans (squarePositions_card hZ (hZX.trans (Nat.le_succ _)))
  have hMass : (∑ y ∈ S, (y.divisors.card : ℝ)^2) ≤ C*F*L^J :=
    (sum_le_sum_of_subset_of_nonneg hS₂ (fun _ _ _ => sq_nonneg _)).trans (hDiv (X+1) hF)
  have hCS := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun y => (y.divisors.card : ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hCS
  have hsum : (∑ y ∈ S, (y.divisors.card : ℝ)) ≤
      Real.sqrt ((F/(Z : ℝ))*(C*F*L^J)) := by
    have h0 : 0 ≤ ∑ y ∈ S, (y.divisors.card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hh := hCS.trans (mul_le_mul hCount hMass
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    exact (by simpa only [← pow_two,Real.sqrt_sq h0] using Real.sqrt_le_sqrt hh)
  have hF₀ : 0 ≤ F := Nat.cast_nonneg _
  have hZ₀ : 0 < (Z : ℝ) := by exact_mod_cast hZ
  have hFbound : F ≤ 2*(X : ℝ) := by
    have hx : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    dsimp [F]
    push_cast
    linarith
  calc
    _ ≤ ∑ y ∈ S, (y.divisors.card : ℝ) := sum_le_sum fun y hy =>
      inverseTilt_le_divisors (mem_Ioc.mp (hS₂ hy)).1 hu
    _ ≤ _ := hsum
    _ = Real.sqrt C*F*Real.sqrt (L^J)/Real.sqrt (Z : ℝ) := by
      rw [show F/(Z : ℝ)*(C*F*L^J) = (F^2*(C*L^J))/(Z : ℝ) by ring,
        Real.sqrt_div (by positivity),Real.sqrt_mul (sq_nonneg F),Real.sqrt_sq hF₀,Real.sqrt_mul hC.le]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have hLs : Real.sqrt (L^J) ≤ L^J := by
        exact Real.sqrt_le_self_iff.mpr (Or.inr (one_le_pow₀ hL))
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hFbound (Real.sqrt_nonneg _))
        hLs (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)

end
end B22BalancedInverseTilt

end

section

open Finset ArithmeticFunction
open scoped Classical

namespace B22BalancedRoughEuler

noncomputable section

open B22BalancedTiltConvolution B22BalancedRoughHarmonicBound
open ErdosStraus.PrimeEstimates.Mertens

private def rankinWeight (β : ℝ) (d : ℕ) : ℝ := (d : ℝ)^(-1+β)

private theorem prime_rankin_small {p : ℕ} (hp : p.Prime) {β : ℝ} (hβ : β ≤ 1/2) :
    rankinWeight β p ≤ 3/4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hs : 4/3 ≤ Real.sqrt (p : ℝ) := by
    nlinarith [Real.sq_sqrt hp0, Real.sqrt_nonneg (p : ℝ)]
  calc
    _ ≤ (p : ℝ)^(-(1/2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (Real.sqrt (p : ℝ))⁻¹ := by rw [Real.rpow_neg hp0, ← Real.sqrt_eq_rpow]
    _ ≤ _ := (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)

private theorem prime_rankin_pow (β : ℝ) (p j : ℕ) :
    rankinWeight β (p^j) = (rankinWeight β p)^j := by
  unfold rankinWeight
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg p),mul_comm,
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]

/-- Finite Rankin mass of a multiplicative semigroup, with an explicit
dependence on the reciprocal weights of its generator primes. -/
theorem rankin_support_euler {β : ℝ} (hβ : β ≤ 1/2) (S T : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ d ∈ T, d ∈ Nat.factoredNumbers S) :
    (∑ d ∈ T, (d : ℝ)^(-1+β)) ≤
      Real.exp (4 * ∑ p ∈ S, (p : ℝ)^(-1+β)) := by
  let f := rankinWeight β
  have hf (d : ℕ) : 0 ≤ f d := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hf1 : f 1 = 1 := by simp [f,rankinWeight]
  have hmul {a b : ℕ} (_ : a.Coprime b) : f (a*b) = f a * f b := by
    dsimp [f,rankinWeight]
    rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
  have hgeom {p : ℕ} (hp : p.Prime) : Summable (fun j : ℕ => ‖f (p^j)‖) := by
    have hlt : f p < 1 := (prime_rankin_small hp hβ).trans_lt (by norm_num)
    simpa only [f,Real.norm_eq_abs,prime_rankin_pow,abs_of_nonneg (pow_nonneg (hf p) _)] using
      summable_geometric_of_lt_one (hf p) hlt
  obtain ⟨_,hprod⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hf1 (fun h => hmul h) (fun hp => hgeom hp) S
  have hpure : S.filter Nat.Prime = S := filter_eq_self.mpr hS
  calc
    (∑ d ∈ T, f d) =
        ∑ d ∈ T.subtype (fun d => d ∈ Nat.factoredNumbers S), f d :=
      (sum_subtype_of_mem f hT).symm
    _ ≤ ∑' d : Nat.factoredNumbers S, f d := hprod.summable.sum_le_tsum _ (fun d _ => hf d)
    _ = ∏ p ∈ S, ∑' j : ℕ, f (p^j) := by rw [hprod.tsum_eq,hpure]
    _ ≤ ∏ p ∈ S, Real.exp (4 * f p) := by
      refine prod_le_prod₀ (fun p _ => tsum_nonneg fun j => hf (p^j)) fun p hp => ?_
      have hu := prime_rankin_small (hS p hp) hβ
      have hlt : f p < 1 := hu.trans_lt (by norm_num)
      simp only [f,prime_rankin_pow]
      rw [tsum_geometric_of_lt_one (hf p) hlt]
      calc
        (1 - f p)⁻¹ ≤ 1+4*f p := (inv_le_iff_one_le_mul₀ (sub_pos.mpr hlt)).mpr
          (by nlinarith [mul_nonneg (hf p) (show 0 ≤ 3-4*f p by linarith)])
        _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (4*f p)
    _ = _ := by rw [← Real.exp_sum, mul_sum]; rfl

private theorem forbidden_prime_indicator (S : Finset ℕ) {d : ℕ} (hd : d ≠ 0) :
    forbiddenSupportWeight (fun p => p ∉ S) d =
      if d ∈ Nat.factoredNumbers S then 1 else 0 := by
  rw [forbiddenSupportWeight,prodPrimeFactors_apply hd]
  have hm := Nat.mem_factoredNumbers_iff_primeFactors_subset (m := d) (s := S)
  by_cases h : d.primeFactors ⊆ S
  · rw [ite_eq_left (hm.mpr ⟨hd,h⟩)]
    exact (prod_congr rfl fun p hp => ite_eq_right (not_not_intro (h hp))).trans prod_const_one
  · rw [ite_eq_right (fun H => h (hm.mp H).2)]
    obtain ⟨p,hp,hS⟩ := Finset.not_subset.mp h
    exact prod_eq_zero hp (ite_eq_left hS)

private theorem forbidden_rankin_total {β : ℝ} (hβ : β ≤ 1/2) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (D : ℕ) :
    (∑ d ∈ Ioc 0 D, forbiddenSupportWeight (fun p => p ∉ S) d * (d : ℝ)^(-1+β)) ≤
      Real.exp (4*∑ p ∈ S, (p : ℝ)^(-1+β)) := by
  rw [show (∑ d ∈ Ioc 0 D, forbiddenSupportWeight (fun p => p ∉ S) d * (d : ℝ)^(-1+β)) =
      ∑ d ∈ (Ioc 0 D).filter (fun d => d ∈ Nat.factoredNumbers S), (d : ℝ)^(-1+β) by
    rw [sum_filter]
    refine sum_congr rfl fun d hd => ?_
    rw [forbidden_prime_indicator S (mem_Ioc.mp hd).1.ne']
    split_ifs <;> simp]
  exact rankin_support_euler hβ S _ hS (fun _ hd => (mem_filter.mp hd).2)

/-- Exact rough harmonic estimate with the Rankin tail summed over the forbidden
prime factors. It is uniform over all finite sets of excluded primes. -/
theorem rough_harmonic_rankin :
    ∃ C > (0 : ℝ), ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      ∀ D T : ℕ, 0 < T → T ≤ D → ∀ β : ℝ, 0 ≤ β → β ≤ 1/2 →
      |∑ j ∈ Ioc 0 D, roughMoebius (fun p => p ∉ S) (fun _ => 1) j/(j : ℝ)| ≤
        C*(((D/T : ℕ) : ℝ)^(-1/10 : ℝ) + (T : ℝ)^(-β)) *
          Real.exp (4*∑ p ∈ S, (p : ℝ)^(-1+β)) := by
  obtain ⟨C,hC,h⟩ := rough_harmonic_split_verified
  refine ⟨C,hC,fun S hS D T hT hTD β hβ hβ' => ?_⟩
  let F := forbiddenSupportWeight (fun p => p ∉ S)
  let M := Real.exp (4*∑ p ∈ S, (p : ℝ)^(-1+β))
  have hM := forbidden_rankin_total hβ' S hS D
  have hsum : (∑ d ∈ Ioc 0 D, F d/(d : ℝ)) ≤ M := by
    refine (sum_le_sum (fun d hd => ?_)).trans hM
    have hd₀ := (mem_Ioc.mp hd).1
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd₀
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hdR (by linarith))
      (forbiddenSupportWeight_nonneg _ _)
  have htail :
      (∑ d ∈ Ioc T D, F d/(d : ℝ)) ≤ (T : ℝ)^(-β)*M :=
    (harmonic_rankin_tail F (forbiddenSupportWeight_nonneg _) T D hT hβ).trans
      (mul_le_mul_of_nonneg_left hM (by positivity))
  calc
    _ ≤ C*((D/T : ℕ) : ℝ)^(-1/10 : ℝ)*(∑ d ∈ Ioc 0 D, F d/(d : ℝ)) +
          C*∑ d ∈ Ioc T D, F d/(d : ℝ) := h (fun p => p ∉ S) D T hT hTD
    _ ≤ C*((D/T : ℕ) : ℝ)^(-1/10 : ℝ)*M + C*((T : ℝ)^(-β)*M) :=
      (add_le_add) (mul_le_mul_of_nonneg_left hsum (by positivity))
        (mul_le_mul_of_nonneg_left htail hC.le)
    _ = _ := by unfold M; ring

end
end B22BalancedRoughEuler

end

section

open Finset Filter ArithmeticFunction
open scoped Classical

namespace B22BalancedRoughTarget

noncomputable section

open B22BalancedRoughEuler B22BalancedTiltConvolution B22BalancedAffineDensity
open ErdosStraus.PrimeEstimates.Mertens

def forbiddenPrimes (W : ℝ) (c : ℕ) : Finset ℕ :=
  primesUpTo ⌊Real.exp W⌋₊ ∪ c.primeFactors

theorem forbiddenPrimes_prime {W : ℝ} {c p : ℕ} (hp : p ∈ forbiddenPrimes W c) : p.Prime := by
  rcases mem_union.mp hp with h | h
  · exact (mem_primesUpTo.mp h).1
  · exact Nat.prime_of_mem_primeFactors h

theorem mem_forbiddenPrimes {W : ℝ} {c p : ℕ} (hc : c ≠ 0) (hp : p.Prime) :
    p ∈ forbiddenPrimes W c ↔ (p : ℝ) ≤ Real.exp W ∨ p ∣ c := by
  simp only [forbiddenPrimes,mem_union,mem_primesUpTo,Nat.mem_primeFactors,hp,
    true_and,Nat.le_floor_iff (Real.exp_nonneg W)]
  simp [hc]

/-- Rankin exponents on the required union of the small prime cutoff and
the prime factors of the fixed divisor. -/
theorem forbidden_rankin_mass :
    ∃ C > (0 : ℝ), ∀ W : ℝ, 2 ≤ W → ∀ c : ℕ, 0 < c → Real.log (c : ℝ) ≤ Real.exp (W-1) →
      Real.exp (4 * ∑ p ∈ forbiddenPrimes W c, (p : ℝ)^(-1+1/W)) ≤
        C * W^(4*Real.exp 1) := by
  obtain ⟨M,hM,hPr⟩ := mertensSecond
  let K := mertensSecondConstant + M/Real.log 2
  let D := Real.exp 1*K+1/Real.log 2
  refine ⟨Real.exp (4*D),Real.exp_pos _,fun W hW c hc hcW => ?_⟩
  let Z := ⌊Real.exp W⌋₊
  let S := primesUpTo Z
  let U := c.primeFactors \ S
  have hW₀ : 0 < W := by linarith
  have hE : (2 : ℝ) ≤ Real.exp W := by linarith [Real.add_one_le_exp W]
  have hZ : 2 ≤ Z := Nat.le_floor hE
  have hZup : (Z : ℝ) ≤ Real.exp W := Nat.floor_le (Real.exp_nonneg _)
  have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hZp : (0 : ℝ) < Z := by linarith
  have hZlog : Real.log (Z : ℝ) ≤ W := by
    simpa only [Real.log_exp] using Real.log_le_log hZp hZup
  have hZlog₀ := Real.log_pos (by linarith : (1 : ℝ) < Z)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall : (∑ p ∈ S, (p : ℝ)^(-1+1/W)) ≤ Real.exp 1*(Real.log W + K) := by
    have hm := hPr (Z : ℝ) hZr
    rw [Nat.floor_natCast] at hm
    have hr := Real.log_le_log hZlog₀ hZlog
    have hZ2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hZr
    have hUB : primeReciprocalSum Z ≤ Real.log W + K := by
      dsimp [K]
      linarith [(abs_le.mp hm).2,div_le_div_of_nonneg_left hM.le hlog2 hZ2]
    calc
      _ ≤ ∑ p ∈ S, Real.exp 1*(1/(p : ℝ)) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hP,hZp'⟩ := mem_primesUpTo.mp hp
        have hp₀ : (0 : ℝ) < p := by exact_mod_cast hP.pos
        have hpLog : Real.log (p : ℝ) ≤ W :=
          (Real.log_le_log hp₀ (by exact_mod_cast hZp')).trans hZlog
        have hpow : (p : ℝ)^(1/W) ≤ Real.exp 1 := by
          rw [Real.rpow_def_of_pos hp₀]
          apply Real.exp_le_exp.mpr
          rwa [mul_one_div,div_le_one hW₀]
        rw [Real.rpow_add hp₀,Real.rpow_neg_one,mul_comm]
        simpa only [one_div] using mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hp₀.le)
      _ = Real.exp 1*primeReciprocalSum Z := by unfold S primeReciprocalSum; rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hUB (Real.exp_nonneg _)
  have hlarge : (∑ p ∈ U, (p : ℝ)^(-1+1/W)) ≤ 1/Real.log 2 := by
    have hCard : (U.card : ℝ) ≤ Real.log (c : ℝ)/Real.log 2 := by
      apply (le_div_iff₀ hlog2).mpr
      have hsub : (U.card : ℝ) ≤ (c.primeFactors.card : ℝ) := by
        exact_mod_cast card_le_card (sdiff_subset (s := c.primeFactors) (t := S))
      exact (mul_le_mul_of_nonneg_right hsub hlog2.le).trans (prime_factor_divisor_card_log hc)
    calc
      _ ≤ ∑ p ∈ U, Real.exp (1-W) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hp
        have hP := Nat.prime_of_mem_primeFactors hp₁
        have hP₀ : (0 : ℝ) < p := by exact_mod_cast hP.pos
        have hPZ : Z < p := by
          by_contra! h
          exact hp₂ (mem_primesUpTo.mpr ⟨hP,h⟩)
        have hfloor := Nat.lt_floor_add_one (Real.exp W)
        have hPlo : Real.exp W ≤ (p : ℝ) := hfloor.le.trans (by exact_mod_cast Nat.succ_le_of_lt hPZ)
        have hExpSign : -1+1/W ≤ 0 := by
          linarith [(div_le_one hW₀).mpr (show (1 : ℝ) ≤ W by linarith)]
        have h := Real.rpow_le_rpow_of_nonpos (Real.exp_pos W) hPlo hExpSign
        rw [Real.rpow_def_of_pos (Real.exp_pos W),Real.log_exp] at h
        refine h.trans_eq ?_
        congr 1
        field_simp
        ring
      _ = (U.card : ℝ)*Real.exp (1-W) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (Real.exp (W-1)/Real.log 2)*Real.exp (1-W) := by
        exact mul_le_mul_of_nonneg_right
          (hCard.trans (div_le_div_of_nonneg_right hcW hlog2.le)) (Real.exp_nonneg _)
      _ = _ := by
        rw [div_mul_eq_mul_div,← Real.exp_add,show W-1+(1-W)=0 by ring,Real.exp_zero]
  have hdis : Disjoint U S := sdiff_disjoint
  have hunion : U ∪ S = forbiddenPrimes W c := by
    dsimp [U,S,forbiddenPrimes,Z]
    rw [sdiff_union_self_eq_union,union_comm]
  have hbound : (∑ p ∈ forbiddenPrimes W c, (p : ℝ)^(-1+1/W)) ≤ Real.exp 1*Real.log W+D := by
    rw [← hunion,sum_union hdis]
    dsimp [D]
    linarith
  calc
    _ ≤ Real.exp (4*D + (4*Real.exp 1)*Real.log W) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add,Real.rpow_def_of_pos hW₀,mul_comm (Real.log W) (4*Real.exp 1)]

/-- The unweighted harmonic rough sum for the target-dependent excluded primes. -/
theorem ordinary_rough_target_bound :
    ∃ C > (0 : ℝ), ∀ W : ℝ, 2 ≤ W → ∀ c : ℕ, 0 < c → Real.log (c : ℝ) ≤ Real.exp (W-1) →
      ∀ D T : ℕ, 0 < T → T ≤ D →
      |∑ j ∈ Ioc 0 D, roughMoebius (fun p => p ∉ forbiddenPrimes W c) (fun _ => 1) j/(j : ℝ)| ≤
        C * W^(4*Real.exp 1) *
          (((D/T : ℕ) : ℝ)^(-1/10 : ℝ) + (T : ℝ)^(-(1/W))) := by
  obtain ⟨A,hA,h⟩ := rough_harmonic_rankin
  obtain ⟨B,hB,hM⟩ := forbidden_rankin_mass
  refine ⟨A*B,by positivity,fun W hW c hc hlog D T hT hTD => ?_⟩
  have hW₀ : 0 < W := by linarith
  have hβ : 1/W ≤ (1/2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hW
  have hsum := h (forbiddenPrimes W c) (fun _ hp => forbiddenPrimes_prime hp) D T hT hTD
    (1/W) (by positivity) hβ
  refine hsum.trans ?_
  calc
    _ ≤ A*(((D/T : ℕ) : ℝ)^(-1/10 : ℝ) + (T : ℝ)^(-(1/W))) * (B*W^(4*Real.exp 1)) :=
      mul_le_mul_of_nonneg_left (hM W hW c hc hlog) (by positivity)
    _ = _ := by ring

end
end B22BalancedRoughTarget

end

section

open Finset ArithmeticFunction
open scoped Classical

namespace B22BalancedDiagonalInner

noncomputable section

open B22BalancedRoughTarget B22BalancedTiltConvolution
open B22BalancedRoughMoment

def roughSquarefrees (Z D : ℕ) : Finset ℕ :=
  (Ioc 0 D).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, Z < p)

def harmonicCoefficient (Z : ℕ) (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  roughMoebius (fun p => Z < p) f d/(d : ℝ)

private theorem roughMoebius_apply {Z d : ℕ} {f : ℕ → ℝ} (hd : 0 < d)
    (hr : ∀ p ∈ d.primeFactors, Z < p) :
    roughMoebius (fun p => Z < p) f d = (ArithmeticFunction.moebius d : ℝ)*supportWeight f d.primeFactors := by
  unfold roughMoebius supportWeight
  rw [pmul_apply,prodPrimeFactors_apply hd.ne',intCoe_apply]
  exact congrArg ((ArithmeticFunction.moebius d : ℝ)*·)
    (prod_congr rfl fun p hp => ite_eq_left (hr p hp))

private theorem coefficient_zero_off_support {Z D d : ℕ} {f : ℕ → ℝ}
    (hd : d ∈ Ioc 0 D) (h : d ∉ roughSquarefrees Z D) : harmonicCoefficient Z f d = 0 := by
  have hd₀ := (mem_Ioc.mp hd).1
  unfold harmonicCoefficient roughMoebius
  rw [pmul_apply,prodPrimeFactors_apply hd₀.ne',intCoe_apply]
  by_cases hsq : Squarefree d
  · have hn : ¬∀ p ∈ d.primeFactors, Z < p := fun h' => h (mem_filter.mpr ⟨hd,hsq,h'⟩)
    push_neg at hn
    obtain ⟨p,hp,hpZ⟩ := hn
    rw [prod_eq_zero hp (ite_eq_right (not_lt_of_ge hpZ)),mul_zero,zero_div]
  · rw [moebius_eq_zero_of_not_squarefree hsq,Int.cast_zero,zero_mul,zero_div]

private theorem forbidden_at_coprime {Z c j : ℕ} (hZ : 0 < Z) (hc : 0 < c) (hj : 0 < j)
    (hcop : c.Coprime j) (f : ℕ → ℝ) :
    roughMoebius (fun p => p ∉ forbiddenPrimes (Real.log (Z : ℝ)) c) f j =
      roughMoebius (fun p => Z < p) f j := by
  have hZr : (0 : ℝ) < Z := by exact_mod_cast hZ
  unfold roughMoebius
  simp only [pmul_apply,prodPrimeFactors_apply hj.ne']
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hjd := Nat.dvd_of_mem_primeFactors hp
  have hnc : ¬ p ∣ c := fun hcd => hp'.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hcd hjd)
  have h₀ := mem_forbiddenPrimes (W := Real.log (Z : ℝ)) hc.ne' hp'
  rw [Real.exp_log hZr,or_iff_left hnc,Nat.cast_le] at h₀
  have h : p ∉ forbiddenPrimes (Real.log (Z : ℝ)) c ↔ Z < p := (not_congr h₀).trans not_le
  simp only [h]

private theorem forbidden_at_common_prime {Z c j : ℕ} (hc : 0 < c) (hj : 0 < j)
    (hcop : ¬c.Coprime j) (f : ℕ → ℝ) :
    roughMoebius (fun p => p ∉ forbiddenPrimes (Real.log (Z : ℝ)) c) f j = 0 := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show c.gcd j ≠ 1 from hcop)
  have hpc := hpd.trans (Nat.gcd_dvd_left c j)
  have hpj := hpd.trans (Nat.gcd_dvd_right c j)
  have hpF := Nat.mem_primeFactors.mpr ⟨hp,hpj,hj.ne'⟩
  have hForb := (mem_forbiddenPrimes (W := Real.log (Z : ℝ)) hc.ne' hp).mpr (Or.inr hpc)
  unfold roughMoebius
  rw [pmul_apply,prodPrimeFactors_apply hj.ne',prod_eq_zero hpF
    (ite_eq_right (not_not_intro hForb)),mul_zero]

/-- Reading a multiple of a squarefree diagonal divisor as a new rough
harmonic coefficient retains the restriction against every prime of the
actual divisor. -/
theorem harmonic_divisor_factorization {Z c j : ℕ}
    (hZ : 0 < Z) (hc : 0 < c) (hj : 0 < j) (f : ℕ → ℝ) :
    harmonicCoefficient Z f (c*j) = harmonicCoefficient Z f c *
      (roughMoebius (fun p => p ∉ forbiddenPrimes (Real.log (Z : ℝ)) c) f j/(j : ℝ)) := by
  unfold harmonicCoefficient
  by_cases hf : c.Coprime j
  · rw [forbidden_at_coprime hZ hc hj hf f,
      (roughMoebius_multiplicative (fun p => Z < p) f).map_mul_of_coprime hf,Nat.cast_mul]
    exact mul_div_mul_comm (roughMoebius (fun p => Z < p) f c)
      (roughMoebius (fun p => Z < p) f j) (c : ℝ) (j : ℝ)
  · have hs : ¬Squarefree (c*j) := fun h => hf (Nat.coprime_of_squarefree_mul h)
    rw [forbidden_at_common_prime hc hj hf f,zero_div,mul_zero,roughMoebius,pmul_apply,
      intCoe_apply,moebius_eq_zero_of_not_squarefree hs,Int.cast_zero,zero_mul,zero_div]

/-- The exact signed inner sum from the lcm diagonal is the tilted harmonic
initial interval of the actual complementary divisor. -/
theorem diagonal_inner_eq_prefix {Z D c : ℕ} (hZ : 0 < Z) (hc : 0 < c) (f : ℕ → ℝ) :
    (∑ d ∈ (roughSquarefrees Z D).filter (fun d => c ∣ d),
      (ArithmeticFunction.moebius d : ℝ)*supportWeight (fun p => f p/(p : ℝ)) d.primeFactors) =
      harmonicCoefficient Z f c * (∑ j ∈ Ioc 0 (D/c),
        roughMoebius (fun p => p ∉ forbiddenPrimes (Real.log (Z : ℝ)) c) f j/(j : ℝ)) := by
  calc
    _ = ∑ d ∈ (roughSquarefrees Z D).filter (fun d => c ∣ d), harmonicCoefficient Z f d := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hdI,hsq,hR⟩ := mem_filter.mp (mem_filter.mp hd).1
      have he : supportWeight (fun p => f p/(p : ℝ)) d.primeFactors =
          supportWeight f d.primeFactors/(d : ℝ) := by
        unfold supportWeight
        rw [prod_div_distrib,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hsq]
      rw [he,harmonicCoefficient,roughMoebius_apply (mem_Ioc.mp hdI).1 hR,mul_div_assoc]
    _ = ∑ d ∈ (Ioc 0 D).filter (fun d => c ∣ d), harmonicCoefficient Z f d := by
      refine sum_subset (fun d hd =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩) ?_
      intro d hd hn
      exact coefficient_zero_off_support (mem_filter.mp hd).1
        (fun hm => hn (mem_filter.mpr ⟨hm,(mem_filter.mp hd).2⟩))
    _ = ∑ j ∈ Ioc 0 (D/c), harmonicCoefficient Z f (c*j) :=
      sum_multiples_rescale D c hc _
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => harmonic_divisor_factorization hZ hc (mem_Ioc.mp hj).1 f

end
end B22BalancedDiagonalInner

end

section

open Finset Filter
open scoped Classical

namespace B22BalancedLongRoughPrefix

noncomputable section

open B22BalancedRoughTarget B22BalancedTiltConvolution

private theorem square_root_cut {D : ℕ} (hD : 64 ≤ D) :
    ∃ T : ℕ, 0 < T ∧ T ≤ D ∧ (D : ℝ)^(1/3 : ℝ) ≤ (T : ℝ) ∧
      (D : ℝ)^(1/2 : ℝ)/2 ≤ ((D/T : ℕ) : ℝ) := by
  let x : ℝ := D
  let U := Real.sqrt x
  let T := ⌊U⌋₊
  have hx : (64 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hD
  have hx₀ : 0 < x := by linarith
  have hU2 : U^2 = x := Real.sq_sqrt hx₀.le
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hU8 : 8 ≤ U := by nlinarith
  have hUpos : 0 < U := by linarith
  have hT : (T : ℝ) ≤ U := Nat.floor_le hU0
  have hl := Nat.lt_floor_add_one U
  change U < (T : ℝ)+1 at hl
  have hTr : (0 : ℝ) < T := by linarith
  have hT0 : 0 < T := by exact_mod_cast hTr
  have hTD : T ≤ D := by
    have h := hT.trans (show U ≤ x by nlinarith)
    dsimp [x] at h
    exact_mod_cast h
  have hTlow : U/2 ≤ (T : ℝ) := by linarith
  have hUs : x^(1/3 : ℝ) ≤ U/2 := by
    have h2 : (2 : ℝ) ≤ x^(1/6 : ℝ) := by
      have he : (64 : ℝ)^(1/6 : ℝ) = 2 := by
        rw [show (64 : ℝ) = (2 : ℝ)^6 by norm_num,
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), show (6 : ℕ)*(1/6 : ℝ)=1 by norm_num, Real.rpow_one]
      exact he.ge.trans (Real.rpow_le_rpow (by norm_num) hx (by norm_num))
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ x^(1/3 : ℝ)*x^(1/6 : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = U := by dsimp [U]; rw [← Real.rpow_add hx₀,Real.sqrt_eq_rpow]; norm_num
  have hmod : (((Nat.mod D T) : ℕ) : ℝ) < T := by exact_mod_cast Nat.mod_lt D hT0
  have hq : (T : ℝ)*((D/T : ℕ) : ℝ)+(((Nat.mod D T) : ℕ) : ℝ) = x := by
    dsimp [x]
    exact_mod_cast Nat.div_add_mod D T
  have hq0 : (0 : ℝ) ≤ (D/T : ℕ) := Nat.cast_nonneg _
  have hQ : U/2 ≤ ((D/T : ℕ) : ℝ) := by
    apply le_of_mul_le_mul_left _ hUpos
    have hu := mul_le_mul_of_nonneg_right hT hq0
    nlinarith [mul_nonneg hU0 (show 0 ≤ U-2 by linarith)]
  refine ⟨T,hT0,hTD,hUs.trans hTlow,?_⟩
  rw [← Real.sqrt_eq_rpow]
  exact hQ

/-- Uniform in the moving modulus and the lower end of the long rough initial interval. -/
theorem ordinary_rough_long_prefix_bound :
    ∃ C > (0 : ℝ), ∀ W : ℝ, 2 ≤ W → ∀ c : ℕ, 0 < c → Real.log (c : ℝ) ≤ Real.exp (W-1) →
      ∀ D : ℕ, 64 ≤ D →
      |∑ j ∈ Ioc 0 D, roughMoebius (fun p => p ∉ forbiddenPrimes W c) (fun _ => 1) j/(j : ℝ)| ≤
        C * W^(4*Real.exp 1) *
          (2*(D : ℝ)^(-1/20 : ℝ)+Real.exp (-(Real.log (D : ℝ))/(3*W))) := by
  obtain ⟨C,hC,h⟩ := ordinary_rough_target_bound
  refine ⟨C,hC,fun W hW c hc hlog D hD => ?_⟩
  obtain ⟨T,hT,hTD,hTL,hQ⟩ := square_root_cut hD
  have hD₀ : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hW₀ : 0 < W := by linarith
  have hbase : (0 : ℝ) < (D : ℝ)^(1/2 : ℝ)/2 := by positivity
  have hleft : ((D/T : ℕ) : ℝ)^(-1/10 : ℝ) ≤ 2*(D : ℝ)^(-1/20 : ℝ) := by
    calc
      _ ≤ ((D : ℝ)^(1/2 : ℝ)/2)^(-1/10 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hbase hQ (by norm_num)
      _ = (D : ℝ)^(-1/20 : ℝ)*(2 : ℝ)^(1/10 : ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hD₀.le,
          show (-1/10 : ℝ) = -(1/10) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, show (1/2 : ℝ)*(-(1/10)) = -1/20 by norm_num]
      _ ≤ _ := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  have hright : (T : ℝ)^(-(1/W)) ≤ Real.exp (-(Real.log (D : ℝ))/(3*W)) := by
    calc
      _ ≤ ((D : ℝ)^(1/3 : ℝ))^(-(1/W)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hTL (by linarith [show 0 ≤ 1/W by positivity])
      _ = _ := by
        rw [← Real.rpow_mul hD₀.le, Real.rpow_def_of_pos hD₀]
        congr 1
        field_simp
  refine (h W hW c hc hlog D T hT hTD).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add hleft hright) (by positivity)

/-- On the long side of the logarithmic split of the rough convolution,
the unweighted rough factor has arbitrary fixed logarithmic saving. -/
theorem ordinary_rough_long_prefix_log_saving {α σ B : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, ∀ W : ℝ, L^α ≤ W → W ≤ L →
      ∀ c : ℕ, 0 < c → Real.log (c : ℝ) ≤ L →
      ∀ D : ℕ, Real.exp (W*L^σ) ≤ (D : ℝ) →
      |∑ j ∈ Ioc 0 D, roughMoebius (fun p => p ∉ forbiddenPrimes W c) (fun _ => 1) j/(j : ℝ)| ≤ L^(-B) := by
  obtain ⟨C,hC,hR⟩ := ordinary_rough_long_prefix_bound
  let K := 4*Real.exp 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC₀ : 0 < 1/(3*C) := by positivity
  have ht1 := (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop (2 : ℝ))
  have ht2 := (tendsto_rpow_atTop hσ).eventually (eventually_ge_atTop (64 : ℝ))
  have hlog := (isLittleO_log_rpow_atTop hα).bound (show (0 : ℝ) < 1/2 by norm_num)
  have hlittle := ((isLittleO_rpow_exp_pos_mul_atTop ((K+B)/σ)
    (show (0 : ℝ) < 1/20 by norm_num)).comp_tendsto (tendsto_rpow_atTop hσ)).bound hC₀
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht1, ht2, hlog, hlittle] with L hL hLα hLσ hlog hfree
    W hLW hWL c hc hcL D hD
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hW : 2 ≤ W := hLα.trans hLW
  have hW₀ : 0 < W := by linarith
  have hCexp : Real.log (c : ℝ) ≤ Real.exp (W-1) := by
    have hLogL : Real.log L ≤ W-1 := by
      change ‖Real.log L‖ ≤ (1/2 : ℝ)*‖L^α‖ at hlog
      rw [Real.norm_of_nonneg (Real.log_nonneg hL),Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le _)] at hlog
      linarith
    exact hcL.trans ((Real.exp_log hL₀).symm.le.trans (Real.exp_le_exp.mpr hLogL))
  have hDr : (64 : ℝ) ≤ D := by
    have h := Real.add_one_le_exp (W*L^σ)
    have ht : (64 : ℝ) ≤ W*L^σ := hLσ.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    linarith
  have hD₀ : (0 : ℝ) < D := by linarith
  have hLD : W*L^σ ≤ Real.log (D : ℝ) := by
    simpa only [Real.log_exp] using (Real.log_le_log (Real.exp_pos _) hD)
  have hterm1 : (D : ℝ)^(-1/20 : ℝ) ≤ Real.exp (-(L^σ)/20) := by
    rw [Real.rpow_def_of_pos hD₀]
    apply Real.exp_le_exp.mpr
    nlinarith [le_mul_of_one_le_left (show 0 ≤ L^σ by positivity) (show 1 ≤ W by linarith)]
  have hterm2 : Real.exp (-(Real.log (D : ℝ))/(3*W)) ≤ Real.exp (-(L^σ)/20) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ (by positivity : 0 < (3 : ℝ)*W)).mpr
    nlinarith [mul_nonneg (show 0 ≤ W by positivity) (show 0 ≤ L^σ by positivity)]
  have hWpow : W^K ≤ L^K := Real.rpow_le_rpow hW₀.le hWL hK
  have hpay : 3*C*L^(K+B) ≤ Real.exp ((1/20 : ℝ)*L^σ) := by
    change ‖(L^σ)^((K+B)/σ)‖ ≤ (1/(3*C))*‖Real.exp ((1/20 : ℝ)*L^σ)‖ at hfree
    rw [← Real.rpow_mul hL₀.le,show σ*((K+B)/σ)=K+B by field_simp,
      Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le _),Real.norm_of_nonneg (Real.exp_nonneg _),
      one_div,mul_comm ((3*C)⁻¹), ← div_eq_mul_inv] at hfree
    simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < (3 : ℝ)*C)).mp hfree
  have hmain := hR W hW c hc hCexp D (by exact_mod_cast hDr)
  calc
    _ ≤ C*(L^K)*(3*Real.exp (-(L^σ)/20)) := by
      refine hmain.trans ?_
      have ht := add_le_add (mul_le_mul_of_nonneg_left hterm1 (by norm_num : (0 : ℝ) ≤ 2)) hterm2
      have ht' : 2*(D : ℝ)^(-1/20 : ℝ)+Real.exp (-(Real.log (D : ℝ))/(3*W)) ≤
        3*Real.exp (-(L^σ)/20) := ht.trans_eq (by ring)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hWpow hC.le) ht' (by positivity) (by positivity)
    _ = (3*C*L^(K+B))*(Real.exp (-(L^σ)/20))*L^(-B) := by
      rw [show 3*C*L^(K+B)*Real.exp (-(L^σ)/20)*L^(-B) =
        3*C*(L^(K+B)*L^(-B))*Real.exp (-(L^σ)/20) by ring,
        ← Real.rpow_add hL₀,show K+B+(-B)=K by ring]
      ring
    _ ≤ _ := by
      refine mul_le_of_le_one_left (Real.rpow_nonneg hL₀.le _) ?_
      rw [show -(L^σ)/20 = -((1/20 : ℝ)*L^σ) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr hpay

end
end B22BalancedLongRoughPrefix

end

section

open Filter Finset
open scoped Classical Topology

namespace B22BalancedAffineParameters

noncomputable section

open B22BalancedAffineDensity B22BalancedSieveError B22BalancedOriginalAffine
open ErdosStraus.PrimeEstimates.Mertens
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

private abbrev theta : ℝ := 999/1000
def primeCutoff (L : ℝ) : ℕ := ⌊Real.exp (L^theta)⌋₊

theorem primeCutoff_eventually :
    ∀ᶠ L : ℝ in atTop, 5 ≤ L ∧ 2 ≤ primeCutoff L ∧
      L^theta/2 ≤ Real.log (primeCutoff L : ℝ) ∧
      Real.log (primeCutoff L : ℝ) ≤ L^theta ∧
      (primeCutoff L : ℝ) ≤ Real.exp (L/16) := by
  have ht := (tendsto_rpow_atTop (show 0 < 1-theta by norm_num)).eventually
    (eventually_ge_atTop (16 : ℝ))
  filter_upwards [eventually_ge_atTop (5 : ℝ), ht] with L hL hsmall
  have hL1 : 1 ≤ L := by linarith
  have hLθ := Real.rpow_le_rpow_of_exponent_le hL1 (show (1/2 : ℝ) ≤ theta by norm_num [theta])
  have hoc : 2 ≤ L^theta := by
    rw [← Real.sqrt_eq_rpow] at hLθ
    have hs : 2 ≤ Real.sqrt L := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ L), Real.sqrt_nonneg L]
    exact hs.trans hLθ
  have hp : 3 ≤ Real.exp (L^theta) := by
    linarith [Real.add_one_le_exp (L^theta)]
  have hfloor := Nat.lt_floor_add_one (Real.exp (L^theta))
  change Real.exp (L^theta) < (primeCutoff L : ℝ)+1 at hfloor
  have hu : (primeCutoff L : ℝ) ≤ Real.exp (L^theta) := Nat.floor_le (Real.exp_nonneg _)
  have hZr : (2 : ℝ) ≤ primeCutoff L := by linarith
  have hZ : 2 ≤ primeCutoff L := by exact_mod_cast hZr
  have hZp : (0 : ℝ) < primeCutoff L := by linarith
  have hhalf : Real.exp (L^theta)/2 ≤ (primeCutoff L : ℝ) := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hl := Real.log_le_log (by positivity : 0 < Real.exp (L^theta)/2) hhalf
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hl
  have hwide : L^theta ≤ L/16 := by
    have h := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ L^theta by positivity)
    rw [← Real.rpow_add (by linarith : 0 < L), show theta+(1-theta)=1 by ring, Real.rpow_one] at h
    linarith
  exact ⟨hL,hZ,by linarith,by simpa using Real.log_le_log hZp hu,
    hu.trans (Real.exp_le_exp.mpr hwide)⟩

theorem sieve_mass_upper :
    ∃ C > (0 : ℝ), ∀ L : ℝ, Real.exp 1 ≤ L → ∀ Z : ℕ, 2 ≤ Z → Real.log (Z : ℝ) ≤ L →
      ∀ S ⊆ primesUpTo Z, (∑ p ∈ S, (2 : ℝ)/(p : ℝ)) ≤ C*Real.log L := by
  obtain ⟨M,hM,hMertens⟩ := mertensSecond
  let K := |mertensSecondConstant| + M/Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ K := add_nonneg (abs_nonneg _) (div_nonneg hM.le h2.le)
  refine ⟨2*(1+K), by positivity, fun L hL Z hZ hLog S hS => ?_⟩
  have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hZlog : Real.log 2 ≤ Real.log (Z : ℝ) := Real.log_le_log (by norm_num) hZr
  have hML := hMertens (Z : ℝ) hZr
  rw [Nat.floor_natCast] at hML
  have hbound := (abs_le.mp hML).2
  have hLm : 1 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL
  have hloglog := Real.log_le_log (h2.trans_le hZlog) hLog
  have hMfrac := div_le_div_of_nonneg_left hM.le h2 hZlog
  have hmass : primeReciprocalSum Z ≤ Real.log L + K := by
    dsimp [K]
    linarith [le_abs_self mertensSecondConstant]
  calc
    _ = 2*(∑ p ∈ S, (1 : ℝ)/(p : ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ 2*primeReciprocalSum Z := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity) (by norm_num)
    _ ≤ _ := by nlinarith [mul_nonneg hK (sub_nonneg.mpr hLm)]

private theorem bad_prime_factor_power :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ N : ℕ, 4 ≤ N → Real.log (N : ℝ) ≤ 4*L →
      Real.exp (2*∑ p ∈ N.primeFactors, (1 : ℝ)/(p : ℝ)) ≤ C * L^(1/1000 : ℝ) := by
  obtain ⟨K,hK⟩ := reciprocal_divisor_primes_mertens
  let C := 4 * Real.exp (2*K)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/2000 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (5 : ℝ),hsmall] with L hL hLsmall N hN hNL
  have hLpos : 0 < L := by linarith
  have hLlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  simp only [Real.norm_of_nonneg hLlog, Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _),
    one_mul] at hLsmall
  let J := ⌈Real.log (N : ℝ)⌉₊ + 2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have Jhi : (J : ℝ) ≤ 5*L := by
    dsimp [J]
    push_cast
    linarith [Nat.ceil_lt_add_one (Real.log_nonneg hNr)]
  have Jlo : (2 : ℝ) ≤ J := by
    exact_mod_cast (show 2 ≤ J by dsimp [J]; omega)
  have Jlog : 0 < Real.log (J : ℝ) := Real.log_pos (by linarith)
  have hlogJL : Real.log (J : ℝ) ≤ 2*Real.log L := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < J) Jhi
    rw [Real.log_mul (by norm_num) hLpos.ne'] at h
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 5) hL]
  calc
    _ ≤ Real.exp (2*K + 2*Real.log (Real.log (J : ℝ))) := Real.exp_le_exp.mpr
      (by have h := hK N hN; change _ ≤ Real.log (Real.log (J : ℝ)) + K at h; linarith)
    _ = Real.exp (2*K) * (Real.log (J : ℝ))^2 := by
      rw [Real.exp_add]
      congr 1
      calc
        _ = Real.exp ((2 : ℕ)*Real.log (Real.log (J : ℝ))) := by norm_num
        _ = _ := by rw [Real.exp_nat_mul, Real.exp_log Jlog]
    _ ≤ Real.exp (2*K) * (2*L^(1/2000 : ℝ))^2 := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply pow_le_pow_left₀ Jlog.le
      linarith
    _ = _ := by
      dsimp [C]
      rw [mul_pow, ← Real.rpow_mul_natCast hLpos.le]
      norm_num
      ring

/-- Pick a sieve cutoff and truncation simultaneously for every admissible
pair of short factors of the fixed target. -/
theorem affine_budget_at_cutoff :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
    ∃ Z k : ℕ, 2 ≤ Z ∧ (Z : ℝ) ≤ Real.exp (L/16) ∧
      ∀ N : ℕ, 4 ≤ N → Real.log (N : ℝ) ≤ 4*L →
      ∀ S ⊆ primesUpTo Z, (∀ p ∈ primesUpTo Z \ S, p ∣ N) →
      ∀ len : ℕ, affineSieveBudget S len k ≤
        (len : ℝ)*(C*L^(-1997/1000 : ℝ) + 2*L^(-3 : ℝ)) + 2*Real.exp (L/24) := by
  obtain ⟨C,hC,hMass⟩ := sieve_mass_upper
  obtain ⟨D,hD,hDensity⟩ := two_residue_density_fixed_target
  obtain ⟨E,hE,hBad⟩ := bad_prime_factor_power
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := (2*C+3)/Real.log 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hAf : 0 < A+3 := by positivity
  have hcrt := floor_budget_eventually hAf (by norm_num : (0 : ℝ) ≤ theta)
    (by norm_num : theta < 1) (by norm_num : (0 : ℝ) < 1/24)
  refine ⟨4*D*E,by positivity,?_⟩
  filter_upwards [primeCutoff_eventually, hBad, hcrt, eventually_ge_atTop (Real.exp 1)] with L hL hbad hfloor hLexp
  obtain ⟨hL5,hZ,hZl,hZu,hcut⟩ := hL
  let Z := primeCutoff L
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLθ1 := Real.one_le_rpow hL1 (show (0 : ℝ) ≤ theta by norm_num)
  have hLθL := Real.rpow_le_self_of_one_le hL1 (show theta ≤ (1 : ℝ) by norm_num)
  have hLlog : 1 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hLexp
  let k := ⌈A*Real.log L⌉₊
  refine ⟨Z,k,hZ,hcut,fun N hN hNL S hS hbadS len => ?_⟩
  have hAlog : 0 ≤ A*Real.log L := mul_nonneg hA.le (by linarith)
  have hk : (A*Real.log L) ≤ (k : ℝ) := Nat.le_ceil _
  have hk' : (k : ℝ) < A*Real.log L+1 := Nat.ceil_lt_add_one hAlog
  have hcost : (2*C+3)*Real.log L ≤ ((k+1 : ℕ) : ℝ)*Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hk hlog2.le
    have hAeq : A*Real.log 2 = 2*C+3 := by dsimp [A]; field_simp
    rw [mul_right_comm, hAeq] at h
    push_cast
    nlinarith
  have hs0 : 0 ≤ ∑ p ∈ S, (2 : ℝ)/(p : ℝ) := by positivity
  have htail := factorial_log_cost (J := 3) hL1 hs0 hC.le
    (hMass L hLexp Z hZ (hZu.trans hLθL) S hS) (k+1) hcost
  have hzTheta : 0 < L^theta := Real.rpow_pos_of_pos hLpos _
  have hbp := hbad N hN hNL
  have hlogbound :
      (Real.log (Z : ℝ))^(-2 : ℝ) ≤ 4*L^(-1998/1000 : ℝ) := by
    calc
      _ ≤ (L^theta/2)^(-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hZl (by norm_num)
      _ = _ := by
        rw [Real.div_rpow hzTheta.le (by norm_num), ← Real.rpow_mul hLpos.le]
        norm_num [theta, Real.rpow_neg, Real.rpow_natCast]
        ring
  have hmain : (∏ p ∈ S, (1-2/(p : ℝ))) ≤ (4*D*E)*L^(-1997/1000 : ℝ) := by
    calc
      _ ≤ D*(Real.log (Z : ℝ))^(-2 : ℝ) *
          Real.exp (2*∑ p ∈ N.primeFactors, (1 : ℝ)/(p : ℝ)) := hDensity Z N hZ (by omega) S hS hbadS
      _ ≤ D*(4*L^(-1998/1000 : ℝ))*(E*L^(1/1000 : ℝ)) := by gcongr
      _ = _ := by
        rw [show D*(4*L^(-1998/1000 : ℝ))*(E*L^(1/1000 : ℝ)) =
          (4*D*E)*(L^(-1998/1000 : ℝ)*L^(1/1000 : ℝ)) by ring,
          ← Real.rpow_add hLpos]
        norm_num
  have hcard : S.card ≤ Z+1 := (card_le_card hS).trans (by
    unfold primesUpTo
    simpa only [card_range] using card_filter_le (s := range (Z+1)) (p := Nat.Prime))
  let Y : ℝ := 2 * (max 1 S.card : ℕ)
  have hY : 1 ≤ Y := by
    have hm : (1 : ℝ) ≤ (max 1 S.card : ℕ) := by exact_mod_cast le_max_left 1 S.card
    dsimp [Y]
    linarith
  have hYu : Y ≤ 4*Real.exp (L^theta) := by
    have hm : (max 1 S.card : ℕ) ≤ Z+1 := max_le (by omega) hcard
    have hmr : (max 1 S.card : ℕ) ≤ (Z : ℝ)+1 := by exact_mod_cast hm
    have hZfloor : (Z : ℝ) ≤ Real.exp (L^theta) := Nat.floor_le (Real.exp_nonneg _)
    dsimp [Y]
    linarith [Real.add_one_le_exp (L^theta)]
  have hYlog : Real.log Y ≤ 2*L^theta := by
    have h := Real.log_le_log (zero_lt_one.trans_le hY) hYu
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
    have hlt : Real.log 4 ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have ht2 : (2 : ℝ) ≤ L^theta := by
      have hθ := Real.rpow_le_rpow_of_exponent_le hL1 (show (1/2 : ℝ) ≤ theta by norm_num)
      rw [← Real.sqrt_eq_rpow] at hθ
      exact (show 2 ≤ Real.sqrt L by nlinarith [Real.sq_sqrt hLpos.le, Real.sqrt_nonneg L]).trans hθ
    linarith
  have hdeg : ((k+2 : ℕ) : ℝ) ≤ (A+3)*Real.log L := by
    push_cast
    nlinarith
  have hfloor' := hfloor k Y hdeg hY hYlog
  calc
    _ ≤ (len : ℝ)*((4*D*E)*L^(-1997/1000 : ℝ)+2*L^(-3 : ℝ)) +
        2*(k+2 : ℕ)*Y^(k+1) := affine_budget_control S len k hmain htail
    _ ≤ _ := by
      apply add_le_add_right
      rw [mul_assoc, show L/24 = (1/24 : ℝ)*L by ring]
      exact mul_le_mul_of_nonneg_left hfloor' (by norm_num)

end
end B22BalancedAffineParameters

end

section

open Filter Finset
open scoped Classical Topology

namespace B22BalancedUniformPrimeLine

noncomputable section

open B22BalancedAffineParameters B22BalancedPrimeLineBound B22BalancedOriginalAffine B22BalancedExactBlocks
open ErdosStraus.PrimeEstimates.Mertens
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

private def lineScale (n a b : ℕ) : ℝ :=
  (n : ℝ) * (a.gcd b : ℝ) / ((a : ℝ)*(b : ℝ))

private def lineLength (n a b : ℕ) : ℕ :=
  (n/a.gcd b)/((a/a.gcd b)*(b/a.gcd b))+1

private theorem lineLength_upper {n a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hg : a.gcd b ∣ n) :
    (lineLength n a b : ℝ) ≤ lineScale n a b + 1 := by
  let g := a.gcd b
  let A := a/g
  let B := b/g
  let N := n/g
  have hg₀ : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hA : 0 < A := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) hg₀
  have hB : 0 < B := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _)) hg₀
  have ha' : (g : ℝ)*(A : ℝ)=a := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb' : (g : ℝ)*(B : ℝ)=b := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hn' : (g : ℝ)*(N : ℝ)=n := by exact_mod_cast Nat.mul_div_cancel' hg
  have hgR : (g : ℝ) ≠ 0 := by positivity
  have hAr : (A : ℝ) ≠ 0 := by positivity
  have hBr : (B : ℝ) ≠ 0 := by positivity
  have hf : ((N/(A*B) : ℕ) : ℝ) ≤ (N : ℝ) / ((A : ℝ)*(B : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self N (A*B)
  have he : (N : ℝ) / ((A : ℝ)*(B : ℝ)) = lineScale n a b := by
    unfold lineScale
    change _ = (n : ℝ)*(g : ℝ)/((a : ℝ)*(b : ℝ))
    rw [← ha', ← hb', ← hn']
    field_simp
  change ((N/(A*B)+1 : ℕ) : ℝ) ≤ _
  push_cast
  exact add_le_add_left (hf.trans_eq he) _

private theorem lineScale_lower {n a b : ℕ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (haU : a ≤ shortUpper n) (hbU : b ≤ shortUpper n) :
    (n : ℝ)^(1/3 : ℝ) ≤ lineScale n a b := by
  have hnR : (0 : ℝ) < n := by positivity
  let R := (n : ℝ)^(1/3 : ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos hnR _
  have haR : (a : ℝ) ≤ R := (by exact_mod_cast haU : (a : ℝ) ≤ shortUpper n).trans (Nat.floor_le hR.le)
  have hbR : (b : ℝ) ≤ R := (by exact_mod_cast hbU : (b : ℝ) ≤ shortUpper n).trans (Nat.floor_le hR.le)
  have hAB : (a : ℝ)*(b : ℝ) ≤ R*R := mul_le_mul haR hbR (Nat.cast_nonneg _) hR.le
  have hg : (1 : ℝ) ≤ a.gcd b := by exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  have hcube : R*(R*R) = n := by
    calc
      _ = R^3 := by ring
      _ = _ := by dsimp [R]; rw [← Real.rpow_mul_natCast hnR.le]; norm_num
  unfold lineScale
  apply (le_div_iff₀ (by positivity)).mpr
  exact ((mul_le_mul_of_nonneg_left hAB hR.le).trans_eq hcube).trans
    (le_mul_of_one_le_right hnR.le hg)

private theorem line_sieve_primes {n a b Z : ℕ} (hZ : Z ≤ cutoff n) (hg : a.gcd b ∣ n) :
    let S := (primesUpTo Z).filter (fun p => ¬p ∣ 2*a*b*n)
    ∀ p ∈ S, p.Prime ∧ p ≤ cutoff n ∧
      ¬(p : ℤ) ∣ ((a/a.gcd b : ℕ) : ℤ) ∧ ¬(p : ℤ) ∣ ((b/a.gcd b : ℕ) : ℤ) ∧
      ¬(p : ℤ) ∣ ((n/a.gcd b : ℕ) : ℤ) := by
  intro S p hp
  have hpS := mem_filter.mp hp
  obtain ⟨hpP,hpZ⟩ := mem_primesUpTo.mp hpS.1
  have hna : ¬ p ∣ a := fun h => hpS.2 (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 2) b) n)
  have hnb : ¬ p ∣ b := fun h => hpS.2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h (2*a)) n)
  have hnn : ¬ p ∣ n := fun h => hpS.2 (dvd_mul_of_dvd_right h (2*a*b))
  have has : (a/a.gcd b) ∣ a := by
    refine ⟨a.gcd b,?_⟩
    rw [mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
  have hbs : (b/a.gcd b) ∣ b := by
    refine ⟨a.gcd b,?_⟩
    rw [mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
  have hns : (n/a.gcd b) ∣ n := by
    refine ⟨a.gcd b,?_⟩
    rw [mul_comm, Nat.mul_div_cancel' hg]
  refine ⟨hpP,hpZ.trans hZ,fun hh => hna (dvd_trans (by exact_mod_cast hh) has),
    fun hh => hnb (dvd_trans (by exact_mod_cast hh) hbs),fun hh => hnn (dvd_trans (by exact_mod_cast hh) hns)⟩

/-- The affine pair of original long primes, with both logarithmic weights, is
bounded uniformly over the two allowed short factors of each fixed target. -/
theorem original_primeLine_uniform :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ,
      0 < a → 0 < b → a ≤ shortUpper n → b ≤ shortUpper n → a.gcd b ∣ n →
      primeLineWeight n a b ≤ C * lineScale n a b * (Real.log (n : ℝ))^(3/1000 : ℝ) := by
  obtain ⟨D,hD,hSieve⟩ := affine_budget_at_cutoff
  let C := 2*D+6
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  let toLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlarge := toLog.eventually (eventually_ge_atTop (1 : ℝ))
  have hsub := toLog.eventually ((isLittleO_rpow_exp_pos_mul_atTop (2 : ℝ)
    (show (0 : ℝ) < 7/24 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [toLog.eventually hSieve,hlarge,hsub,eventually_ge_atTop (2 : ℕ)] with n hS hL hsub hn a b ha hb haU hbU hg
  let L := Real.log (n : ℝ)
  change 1 ≤ L at hL
  have hLp : (0 : ℝ) < L := zero_lt_one.trans_le hL
  have hnR : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨Z,k,hZ,hcut,hbudget⟩ := hS
  change (Z : ℝ) ≤ Real.exp (L/16) at hcut
  have hZH : Z ≤ cutoff n := by
    apply Nat.le_floor
    exact hcut.trans_eq (by dsimp [L]; rw [Real.rpow_def_of_pos hnR]; ring_nf)
  let P := 2*a*b*n
  let S := (primesUpTo Z).filter (fun p => ¬p ∣ P)
  have hP : 4 ≤ P := by
    have h2 : (2 : ℕ) ≤ 2*a*b := by
      simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 2 (show 1 ≤ a by omega)) (show 1 ≤ b by omega)
    exact Nat.mul_le_mul h2 hn
  have hS' : S ⊆ primesUpTo Z := filter_subset _ _
  have hbad : ∀ p ∈ primesUpTo Z \ S, p ∣ P := by
    intro p hp
    by_contra h
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
  have haN : (a : ℝ) ≤ n := calc
    _ ≤ (shortUpper n : ℝ) := by exact_mod_cast haU
    _ ≤ (n : ℝ)^(1/3 : ℝ) := Nat.floor_le (by positivity)
    _ ≤ _ := Real.rpow_le_self_of_one_le hn1 (by norm_num)
  have hbN : (b : ℝ) ≤ n := calc
    _ ≤ (shortUpper n : ℝ) := by exact_mod_cast hbU
    _ ≤ (n : ℝ)^(1/3 : ℝ) := Nat.floor_le (by positivity)
    _ ≤ _ := Real.rpow_le_self_of_one_le hn1 (by norm_num)
  have hPL : Real.log (P : ℝ) ≤ 4*L := by
    have hPu : (P : ℝ) ≤ 2*(n : ℝ)^3 := by
      dsimp [P]
      push_cast
      rw [show 2*(n : ℝ)^3 = 2*n*n*n by ring]
      gcongr
    have hPr : (0 : ℝ) < P := by positivity
    have h := Real.log_le_log hPr hPu
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hnR.ne'),Real.log_pow] at h
    dsimp [L] at hL ⊢
    push_cast at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  let X := lineScale n a b
  let J := lineLength n a b
  have hX := lineScale_lower (by omega : 0 < n) ha hb haU hbU
  have hX' : Real.exp (L/3) ≤ X := by
    rw [show Real.exp (L/3) = (n : ℝ)^(1/3 : ℝ) from by dsimp [L]; rw [Real.rpow_def_of_pos hnR]; ring_nf]
    exact hX
  have hX1 : 1 ≤ X := (Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 1/3)).trans hX
  have hJ : (J : ℝ) ≤ 2*X := (lineLength_upper ha hb hg).trans (by linarith)
  have hcrt : L^2 * Real.exp (L/24) ≤ X := by
    change ‖L^(2 : ℝ)‖ ≤ 1 * ‖Real.exp ((7/24 : ℝ)*L)‖ at hsub
    rw [Real.rpow_two,
      Real.norm_of_nonneg (sq_nonneg _), one_mul, Real.norm_of_nonneg (Real.exp_nonneg _)] at hsub
    calc
      _ ≤ Real.exp ((7/24 : ℝ)*L) * Real.exp (L/24) :=
        mul_le_mul_of_nonneg_right hsub (Real.exp_nonneg _)
      _ = Real.exp (L/3) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := hX'
  have hLpow : 1 ≤ L^(3/1000 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hLinv : L^(-1 : ℝ) ≤ L^(3/1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hcoef : 0 ≤ D*L^(-1997/1000 : ℝ)+2*L^(-3 : ℝ) := by positivity
  have hline := original_primeLine_sieve ha hb hg S k (line_sieve_primes hZH hg)
  have hs := hbudget P hP hPL S hS' hbad J
  have hprod : L^2*(D*L^(-1997/1000 : ℝ)+2*L^(-3 : ℝ)) =
      D*L^(3/1000 : ℝ)+2*L^(-1 : ℝ) := by
    rw [show L^2*(D*L^(-1997/1000 : ℝ)+2*L^(-3 : ℝ)) =
      D*(L^2*L^(-1997/1000 : ℝ))+2*(L^2*L^(-3 : ℝ)) by ring,
      ← Real.rpow_natCast, ← Real.rpow_add hLp, ← Real.rpow_add hLp]
    norm_num
  calc
    _ ≤ L^2*affineSieveBudget S J k := hline
    _ ≤ L^2*((J : ℝ)*(D*L^(-1997/1000 : ℝ)+2*L^(-3 : ℝ)) + 2*Real.exp (L/24)) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ L^2*((2*X)*(D*L^(-1997/1000 : ℝ)+2*L^(-3 : ℝ)) + 2*Real.exp (L/24)) := by
      gcongr
    _ = (2*X)*(D*L^(3/1000 : ℝ)+2*L^(-1 : ℝ)) + 2*(L^2*Real.exp (L/24)) := by
      nlinarith [congrArg ((2*X)*·) hprod]
    _ ≤ (2*X)*(D*L^(3/1000 : ℝ)+2*L^(3/1000 : ℝ)) + 2*(X*L^(3/1000 : ℝ)) := by
      have hX0 : 0 ≤ X := by linarith
      exact add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hLinv (by norm_num : (0 : ℝ) ≤ 2)) _) (by positivity))
        (mul_le_mul_of_nonneg_left (hcrt.trans (le_mul_of_one_le_right hX0 hLpow)) (by norm_num))
    _ = _ := by dsimp [C]; ring

end
end B22BalancedUniformPrimeLine

end
