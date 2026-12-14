import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.PrimePowerGauss
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMajorArcs

section
noncomputable section
namespace KawadaWooley.QuarticKumchev
open Finset
open scoped Classical

def smallPrimes (z₀ z₁ : ℕ) := (Ico z₀ (z₁+1)).filter Nat.Prime
def largePrimes (z₁ z₂ : ℕ) := (Ico (z₁+1) z₂).filter Nat.Prime

def orderedTerm (z₀ p n : ℕ) (w : ℂ) :=
  if p∣n ∧ p ≤ n/p then sift z₀ (n/p) w else 0

def correctionTerm (p q n : ℕ) (w : ℂ) :=
  if p∣n ∧ p ≤ n/p then factorTerm q (n/p) w else 0

theorem large_prime_expansion {z₀ z₁ z₂ p n : ℕ} (hz : 1 ≤ z₁) (hl : z₀ ≤ z₁+1)
    (hp : p∈largePrimes z₁ z₂) (hn : z₂ ≤ n) (hmax : n<(z₁+1)^3) (w : ℂ) :
    factorTerm p n w=orderedTerm z₀ p n w-∑ q∈smallPrimes z₀ z₁,correctionTerm p q n w := by
  obtain ⟨hh,hprime⟩ := mem_filter.mp hp
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hh
  by_cases hd : p∣n
  · have hmul : p*(n/p)=n := Nat.mul_div_cancel' hd
    have hj : 1<n/p := by
      by_contra he
      have hle : p*(n/p) ≤ p*1 := Nat.mul_le_mul_left p (by omega)
      omega
    by_cases ho : p ≤ n/p
    · have hc := ordered_cofactor (show z₁<p by omega) ho (show p*(n/p)<(z₁+1)^3 by simpa only [hmul] using hmax) hz
      simpa only [factorTerm,orderedTerm,correctionTerm,hd,ho,true_and,↓reduceIte,smallPrimes,sift,hc] using
        (buchstab_step (n:=n/p) hl w)
    · have hr : ¬rough p (n/p) := by
        intro hs
        exact ho (((rough_iff.mp hs).resolve_left (by omega)).trans (Nat.minFac_le (by omega)))
      simp [factorTerm,hd,ho,orderedTerm,correctionTerm,sift,hr]
  · simp [factorTerm,hd,orderedTerm,correctionTerm]

/-- The exact four signed coefficients in the proof of Kumchev's Theorem 1,
for any integer product inside the specified square and cube cutoffs. -/
theorem prime_four_terms {z₀ z₁ z₂ n : ℕ} (hz : 1 ≤ z₁) (hl : z₀ ≤ z₁+1) (hu : z₁+1 ≤ z₂)
    (hn : 1<n) (hnt : z₂ ≤ n) (hsq : n<z₂^2) (hcu : n<(z₁+1)^3) (w : ℂ) :
    (if n.Prime then w else 0) =
      sift z₀ n w - (∑ p∈smallPrimes z₀ z₁,factorTerm p n w) -
        (∑ p∈largePrimes z₁ z₂,orderedTerm z₀ p n w) +
        ∑ p∈largePrimes z₁ z₂,∑ q∈smallPrimes z₀ z₁,correctionTerm p q n w := by
  have top : (if n.Prime then w else 0)=sift z₂ n w := by
    simp only [sift,rough_top_prime hn hnt hsq]
  have h := buchstab_step (n:=n) hu w
  have h' := buchstab_step (n:=n) hl w
  have he : (∑ p∈largePrimes z₁ z₂,factorTerm p n w)=
      (∑ p∈largePrimes z₁ z₂,orderedTerm z₀ p n w)-
        ∑ p∈largePrimes z₁ z₂,∑ q∈smallPrimes z₀ z₁,correctionTerm p q n w := by
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun p hp => large_prime_expansion hz hl hp hnt hcu w
  change sift z₂ n w=sift (z₁+1) n w-∑ p∈largePrimes z₁ z₂,factorTerm p n w at h
  change sift (z₁+1) n w=sift z₀ n w-∑ p∈smallPrimes z₀ z₁,factorTerm p n w at h'
  rw [top,h,h',he]
  abel

end KawadaWooley.QuarticKumchev
end
end

section
noncomputable section
namespace KawadaWooley.QuarticKumchev
open Finset
open scoped Classical

/-- Reindex the multiples of p in a half-open integer interval by their
cofactors, retaining both the original integer and cofactor in the weight. -/
theorem multiples_interval {p : ℕ} (hp : 0<p) (L U : ℕ) (f : ℕ→ℕ→ℂ) :
    (∑ n∈Ioc L U,if p∣n then f n (n/p) else 0)=∑ j∈Ioc (L/p) (U/p),f (p*j) j := by
  rw [←sum_filter]
  apply sum_bij (fun n _ => n/p)
  · intro n hn
    obtain ⟨hi,hd⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have he := Nat.mul_div_cancel' hd
    apply mem_Ioc.mpr
    constructor
    · apply (Nat.div_lt_iff_lt_mul hp).mpr
      rwa [Nat.mul_comm,he]
    · exact Nat.div_le_div_right hu
  · intro n hn m hm he
    calc
      n = p*(n/p) := (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm
      _ = p*(m/p) := congrArg (fun j => p*j) he
      _ = m := Nat.mul_div_cancel' (mem_filter.mp hm).2
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
    have he : p*j/p=j := by rw [Nat.mul_comm,Nat.mul_div_cancel _ hp]
    refine ⟨p*j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,Nat.dvd_mul_right p j⟩,he⟩
    · simpa only [Nat.mul_comm j p] using (Nat.div_lt_iff_lt_mul hp).mp hl
    · simpa only [Nat.mul_comm j p] using (Nat.le_div_iff_mul_le hp).mp hu
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

private theorem factor_interval {p : ℕ} (hp : 0<p) (L U : ℕ) (w : ℕ→ℂ) :
    (∑ n∈Ioc L U,factorTerm p n (w n))=∑ j∈Ioc (L/p) (U/p),sift p j (w (p*j)) :=
  multiples_interval hp L U (fun n j => sift p j (w n))

private theorem ordered_interval {p : ℕ} (hp : 0<p) (z L U : ℕ) (w : ℕ→ℂ) :
    (∑ n∈Ioc L U,orderedTerm z p n (w n))=
      ∑ j∈Ioc (L/p) (U/p),if p ≤ j then sift z j (w (p*j)) else 0 := by
  simpa only [orderedTerm,ite_and] using
    multiples_interval hp L U (fun n j => if p ≤ j then sift z j (w n) else 0)

private theorem correction_interval {p q : ℕ} (hp : 0<p) (hq : 0<q) (L U : ℕ) (w : ℕ→ℂ) :
    (∑ n∈Ioc L U,correctionTerm p q n (w n))=
      ∑ j∈Ioc (L/(p*q)) (U/(p*q)),if p ≤ q*j then sift q j (w (p*(q*j))) else 0 := by
  have h := multiples_interval hp L U (fun n j => if p ≤ j then factorTerm q j (w n) else 0)
  simp only [←ite_and] at h
  unfold correctionTerm
  rw [h]
  have h' := multiples_interval hq (L/p) (U/p) (fun n j => if p ≤ n then sift q j (w (p*n)) else 0)
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul] at h'
  apply Eq.trans _ h'
  apply sum_congr rfl
  intro n _
  by_cases hd : q∣n <;> by_cases ho : p ≤ n <;> simp [factorTerm,hd,ho]

/-- The four rough-number sums in Kumchev, section 4, expressed in the
ordered cofactor intervals appropriate to an inclusive upper endpoint. -/
theorem prime_four_sums (L U z₀ z₁ z₂ : ℕ) (w : ℕ→ℂ) (hz : 1 ≤ z₁) (hl : z₀ ≤ z₁+1)
    (hu : z₁+1 ≤ z₂) (hL : 1 ≤ L) (ht : z₂ ≤ L+1) (hsq : U<z₂^2) (hcu : U<(z₁+1)^3) :
    (∑ n∈(Ioc L U).filter Nat.Prime,w n)=
      (∑ n∈Ioc L U,sift z₀ n (w n))-
      (∑ p∈smallPrimes z₀ z₁,∑ j∈Ioc (L/p) (U/p),sift p j (w (p*j)))-
      (∑ p∈largePrimes z₁ z₂,∑ j∈Ioc (L/p) (U/p),if p ≤ j then sift z₀ j (w (p*j)) else 0)+
      ∑ p∈largePrimes z₁ z₂,∑ q∈smallPrimes z₀ z₁,∑ j∈Ioc (L/(p*q)) (U/(p*q)),
        if p ≤ q*j then sift q j (w (p*(q*j))) else 0 := by
  rw [sum_filter]
  have h := sum_congr (s₁:=Ioc L U) rfl (fun n hn => prime_four_terms hz hl hu
    (by have h := (mem_Ioc.mp hn).1;omega) (by have h := (mem_Ioc.mp hn).1;omega)
    ((mem_Ioc.mp hn).2.trans_lt hsq) ((mem_Ioc.mp hn).2.trans_lt hcu) (w n))
  rw [h,sum_add_distrib,sum_sub_distrib,sum_sub_distrib]
  have hs : (∑ n∈Ioc L U,∑ p∈smallPrimes z₀ z₁,factorTerm p n (w n))=
      ∑ p∈smallPrimes z₀ z₁,∑ j∈Ioc (L/p) (U/p),sift p j (w (p*j)) := by
    rw [sum_comm]
    exact sum_congr rfl fun p hp => factor_interval (mem_filter.mp hp).2.pos L U w
  have ho : (∑ n∈Ioc L U,∑ p∈largePrimes z₁ z₂,orderedTerm z₀ p n (w n))=
      ∑ p∈largePrimes z₁ z₂,∑ j∈Ioc (L/p) (U/p),if p ≤ j then sift z₀ j (w (p*j)) else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun p hp => ordered_interval (mem_filter.mp hp).2.pos z₀ L U w
  have hc : (∑ n∈Ioc L U,∑ p∈largePrimes z₁ z₂,∑ q∈smallPrimes z₀ z₁,correctionTerm p q n (w n))=
      ∑ p∈largePrimes z₁ z₂,∑ q∈smallPrimes z₀ z₁,∑ j∈Ioc (L/(p*q)) (U/(p*q)),
        if p ≤ q*j then sift q j (w (p*(q*j))) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    rw [sum_comm]
    exact sum_congr rfl fun q hq => correction_interval (mem_filter.mp hp).2.pos (mem_filter.mp hq).2.pos L U w
  rw [hs,ho,hc]

end KawadaWooley.QuarticKumchev
end
end

section
noncomputable section
namespace KawadaWooley.QuarticKumchev
open Finset KawadaQuarticMajorArcs AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

def buchstabLower (P : ℝ) := ⌈P^(1/4:ℝ)⌉₊
def buchstabMiddle (P : ℝ) := ⌊2*P^(1/3:ℝ)⌋₊
def buchstabTop (P : ℝ) := ⌊Real.sqrt (2*P)⌋₊+1

theorem buchstab_cutoffs {P : ℝ} (hp : 4096 ≤ P) :
    let l := buchstabLower P
    let m := buchstabMiddle P
    let t := buchstabTop P
    1 ≤ m ∧ l ≤ m+1 ∧ m+1 ≤ t ∧ 1 ≤ ⌊P⌋₊ ∧ t ≤ ⌊P⌋₊+1 ∧
      ⌊2*P⌋₊ < t^2 ∧ ⌊2*P⌋₊ < (m+1)^3 := by
  let Y := P^(1/3:ℝ)
  let X := P^(1/4:ℝ)
  let T := Real.sqrt (2*P)
  have hp₁ : 1 ≤ P := by linarith
  have hp₀ := zero_lt_one.trans_le hp₁
  have hY : 0 ≤ Y := Real.rpow_nonneg hp₀.le _
  have hyc : Y^3=P := by
    dsimp [Y];rw [←Real.rpow_natCast _ 3,←Real.rpow_mul hp₀.le];norm_num
  have hY₂ : 2 ≤ Y := by
    by_contra hc
    have h := pow_le_pow_left₀ hY (le_of_not_ge hc) 3
    norm_num at h
    linarith
  have hXY : X ≤ Y := Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num)
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hTs : T^2=2*P := Real.sq_sqrt (by positivity)
  have hyT : 2*Y ≤ T := by nlinarith only [hTs,hyc,mul_nonneg (sq_nonneg Y) (sub_nonneg.mpr hY₂),hY,hT]
  have hTP : T ≤ P := by nlinarith only [hTs,mul_nonneg hp₀.le (show 0 ≤ P-2 by linarith),hp₀]
  have hfloor := Nat.floor_le (show 0 ≤ 2*P by positivity)
  have hm := Nat.lt_floor_add_one (2*Y)
  have ht := Nat.lt_floor_add_one T
  refine ⟨Nat.le_floor (by norm_num;linarith : (1:ℝ) ≤ 2*Y),?_,
    Nat.succ_le_succ (Nat.floor_le_floor hyT),Nat.le_floor (by simpa using hp₁),
    Nat.succ_le_succ (Nat.floor_le_floor hTP),?_,?_⟩
  · apply Nat.ceil_le.mpr
    push_cast
    apply hXY.trans
    change Y ≤ (⌊2*Y⌋₊:ℝ)+1
    linarith
  · have hlt := pow_lt_pow_left₀ ht hT (by decide : 2≠0)
    have he : (⌊2*P⌋₊:ℝ)<((⌊T⌋₊:ℝ)+1)^2 := by linarith
    exact_mod_cast he
  · have hlt := pow_lt_pow_left₀ hm (by positivity) (by decide : 3≠0)
    have he : (⌊2*P⌋₊:ℝ)<((⌊2*Y⌋₊:ℝ)+1)^3 := by nlinarith only [hlt,hfloor,hyc,hp₀]
    exact_mod_cast he

def quarticPhaseValue (α : ℝ) (n : ℕ) := e (α*(n:ℝ)^4)

def roughWhole (L U l : ℕ) (w : ℕ→ℂ) := ∑ n∈Ioc L U,sift l n (w n)

def roughSmall (L U l m : ℕ) (w : ℕ→ℂ) :=
   ∑ p∈smallPrimes l m,∑ j∈Ioc (L/p) (U/p),sift p j (w (p*j))

def roughLarge (L U l m t : ℕ) (w : ℕ→ℂ) :=
   ∑ p∈largePrimes m t,∑ j∈Ioc (L/p) (U/p),if p ≤ j then sift l j (w (p*j)) else 0

def roughCorrection (L U l m t : ℕ) (w : ℕ→ℂ) :=
   ∑ p∈largePrimes m t,∑ q∈smallPrimes l m,∑ j∈Ioc (L/(p*q)) (U/(p*q)),
     if p ≤ q*j then sift q j (w (p*(q*j))) else 0

/-- The actual unweighted quartic prime sum is exactly the four ordered
rough sums in Kumchev's section 4. Both endpoint square primes are handled. -/
theorem quartic_prime_buchstab {P : ℝ} (hp : 4096 ≤ P) (α : ℝ) :
    let L := ⌊P⌋₊
    let U := ⌊2*P⌋₊
    let l := buchstabLower P
    let m := buchstabMiddle P
    let t := buchstabTop P
    let w := quarticPhaseValue α
    primeBlock P α=roughWhole L U l w-roughSmall L U l m w-roughLarge L U l m t w+
      roughCorrection L U l m t w := by
  obtain ⟨hz,hl,hu,hL,ht,hsq,hcu⟩ := buchstab_cutoffs hp
  simpa only [primeBlock,genExpSum,one_mul,Int.cast_pow,Int.cast_natCast,quarticPhaseValue,
    roughWhole,roughSmall,roughLarge,roughCorrection] using
    prime_four_sums ⌊P⌋₊ ⌊2*P⌋₊ _ _ _ (quarticPhaseValue α) hz hl hu hL ht hsq hcu

end KawadaWooley.QuarticKumchev
end
end
