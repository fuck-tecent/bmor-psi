import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.PrimePowerGauss
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevFactorCut
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticBuchstabWindow
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevGlobalTails

section
noncomputable section
namespace KawadaWooley.QuarticKumchev
open Finset ArithmeticFunction
open scoped Classical

/-- The product of primes strictly below z. -/
def roughPrimorial (z : ℕ) := primorial (z-1)

theorem roughPrimorial_pos (z : ℕ) : 0<roughPrimorial z := primorial_pos _
theorem roughPrimorial_squarefree (z : ℕ) : Squarefree (roughPrimorial z) := squarefree_primorial _

theorem dvd_roughPrimorial {p z : ℕ} (hp : p.Prime) : p∣roughPrimorial z ↔ p<z := by
  rw [roughPrimorial,hp.dvd_primorial_iff]
  have := hp.two_le
  omega

theorem rough_iff_coprime {z n : ℕ} : rough z n ↔ n.Coprime (roughPrimorial z) := by
  constructor
  · intro hr
    by_contra h
    obtain ⟨p,hp,hn,hs⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (not_lt_of_ge (hr p hp hn)) ((dvd_roughPrimorial hp).mp hs)
  · intro hc p hp hd
    by_contra h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,(dvd_roughPrimorial hp).mpr (by omega)⟩) hc

private theorem moebius_divisors_complex (g : ℕ) : (∑ d∈g.divisors,(moebius d:ℂ))=
    if g=1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f g) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at h
  rw [←Int.cast_sum,h]
  split_ifs <;> norm_num

/-- Exact Möbius expansion of the weighted rough indicator at the primorial for z. -/
theorem sift_moebius (z n : ℕ) (w : ℂ) :
    sift z n w=∑ d∈(roughPrimorial z).divisors,if d∣n then (moebius d:ℂ)*w else 0 := by
  let s := roughPrimorial z
  let g := n.gcd s
  have hs : 0<s := roughPrimorial_pos _
  have hg : 0<g := Nat.gcd_pos_of_pos_right n hs
  have hset : s.divisors.filter (fun d => d∣n)=g.divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,hs.ne',hg.ne',ne_eq,not_false_eq_true,and_true]
    change d∣s ∧ d∣n ↔ d∣n.gcd s
    rw [Nat.dvd_gcd_iff]
    exact and_comm
  change sift z n w=∑ d∈s.divisors,if d∣n then (moebius d:ℂ)*w else 0
  rw [←sum_filter,hset,←sum_mul,moebius_divisors_complex]
  change _=(if n.Coprime (roughPrimorial z) then (1:ℂ) else 0)*w
  simp only [sift,rough_iff_coprime]
  split_ifs <;> simp

end KawadaWooley.QuarticKumchev
end
end

section
namespace KawadaWooley.QuarticKumchev
open Finset ArithmeticFunction
open scoped Classical
noncomputable section

/-- The Möbius sum on large divisors of a squarefree s equals the sum over
the independently available divisors v,b with the two rank comparisons of
(3.46). The lower cutoff on v is a consequence of the largest allowed prime. -/
theorem split_moebius_tail (s B z : ℕ) (R : ℝ) (f : ℕ → ℂ) (hs : Squarefree s)
    (hz : z≤B) (hB : 1≤B) (hR : R*(z:ℝ)≤B)
    (hsm : ∀ p : ℕ,p.Prime → p∣s → p≤z) :
    ∑ d ∈ s.divisors.filter (fun d => B<d),(moebius d:ℂ)*f d =
      ∑ t ∈ (s.divisors ×ˢ s.divisors).filter (fun t : ℕ×ℕ =>
        1<t.1 ∧ 1<t.2 ∧ R<(t.1:ℝ) ∧ t.1≤B ∧ t.2.maxPrimeFac<t.1.minFac ∧ B<t.1*t.2.maxPrimeFac),
          (moebius t.1:ℂ)*(moebius t.2:ℂ)*f (t.1*t.2) := by
  classical
  symm
  refine sum_bij (fun t _ => t.1*t.2) ?_ ?_ ?_ ?_
  · rintro ⟨v,b⟩ ht
    obtain ⟨hvb,hv,hb,_,_,hse,hcut⟩ := mem_filter.mp ht
    obtain ⟨hvd,hbd⟩ := mem_product.mp hvb
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(coprime_of_separation hv hb hse).mul_dvd_of_dvd_of_dvd
      (Nat.mem_divisors.mp hvd).1 (Nat.mem_divisors.mp hbd).1,hs.ne_zero⟩,
      hcut.trans_le (Nat.mul_le_mul_left v Nat.maxPrimeFac_le)⟩
  · rintro ⟨v,b⟩ ht ⟨w,c⟩ ht' heq
    obtain ⟨_,hv,hb,_,hBv,hsb,hcb⟩ := mem_filter.mp ht
    obtain ⟨_,hw,hc,_,hBw,hsc,hcc⟩ := mem_filter.mp ht'
    exact unique_divisor_cut (d := v*b) ⟨rfl,hv,hb,hsb,hBv,hcb⟩
      ⟨heq.symm,hw,hc,hsc,hBw,hcc⟩
  · intro d hd
    obtain ⟨hds,hBd⟩ := mem_filter.mp hd
    have hdiv := (Nat.mem_divisors.mp hds).1
    obtain ⟨⟨v,b⟩,hvb,hv,hb,hse,hvB,hcut⟩ := exists_divisor_cut hz hB hBd (hs.squarefree_of_dvd hdiv)
      fun p hp hpd => hsm p hp (hpd.trans hdiv)
    have hvd : v∣d := ⟨b,hvb.symm⟩
    have hbd : b∣d := ⟨v,by rw [mul_comm,hvb]⟩
    have hp := Nat.prime_maxPrimeFac_of_one_lt hb
    have hmax := hsm b.maxPrimeFac hp (Nat.maxPrimeFac_dvd.trans (hbd.trans hdiv))
    have hlow : R<(v:ℝ) := by
      by_contra! hle
      have hh := mul_le_mul hle (show (b.maxPrimeFac:ℝ)≤z by exact_mod_cast hmax)
        (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hle)
      exact (not_lt_of_ge (hh.trans hR)) (by exact_mod_cast hcut)
    exact ⟨(v,b),mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hvd.trans hdiv,hs.ne_zero⟩,
      Nat.mem_divisors.mpr ⟨hbd.trans hdiv,hs.ne_zero⟩⟩,hv,hb,hlow,hvB,hse,hcut⟩,hvb⟩
  · rintro ⟨v,b⟩ ht
    obtain ⟨_,hv,hb,_,_,hse,_⟩ := mem_filter.mp ht
    change (moebius v:ℂ)*(moebius b:ℂ)*f (v*b)=(moebius (v*b):ℂ)*f (v*b)
    rw [isMultiplicative_moebius.map_mul_of_coprime (coprime_of_separation hv hb hse),Int.cast_mul]

end
end KawadaWooley.QuarticKumchev
end

section
noncomputable section
namespace KawadaWooley.QuarticKumchev
open Finset ArithmeticFunction
open scoped Classical

def cutPairs (s B : ℕ) (R : ℝ) := (s.divisors ×ˢ s.divisors).filter (fun t : ℕ×ℕ =>
  1<t.1 ∧ 1<t.2 ∧ R<(t.1:ℝ) ∧ t.1 ≤ B ∧ t.2.maxPrimeFac<t.1.minFac ∧ B<t.1*t.2.maxPrimeFac)

/-- The integer crossing at B places the selected first factor strictly above R
as soon as R*z < B+1, even for nonintegral power cutoffs. -/
theorem rounded_cut_pairs {s B z : ℕ} {R : ℝ} (hR : R*(z:ℝ)<B+1) (hR₀ : 0 ≤ R)
    (hsm : ∀ p : ℕ,p.Prime → p∣s → p ≤ z) :
    cutPairs s B 0=cutPairs s B R := by
  apply Finset.ext
  intro t
  constructor
  · intro ht
    obtain ⟨hs,ha,hb,_,hB,hsep,hcut⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨hs,ha,hb,?_,hB,hsep,hcut⟩
    have hp := hsm t.2.maxPrimeFac (Nat.prime_maxPrimeFac_of_one_lt hb)
      (Nat.maxPrimeFac_dvd.trans (Nat.mem_divisors.mp (mem_product.mp hs).2).1)
    have hh : (B:ℝ)+1 ≤ (t.1:ℝ)*t.2.maxPrimeFac := by exact_mod_cast hcut
    by_contra hn
    have he := mul_le_mul (le_of_not_gt hn) (Nat.cast_le.mpr hp) (Nat.cast_nonneg _) hR₀
    linarith
  · intro ht
    obtain ⟨hs,ha,hb,hr,hB,hsep,hcut⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hs,ha,hb,hR₀.trans_lt hr,hB,hsep,hcut⟩

def smallDivisorSum (s D : ℕ) (f : ℕ→ℂ) :=
  ∑ d∈(Icc 1 D).filter (fun d => d∣s),(moebius d:ℂ)*f d

def mediumDivisorSum (s D B : ℕ) (f : ℕ→ℂ) :=
  ∑ d∈(Ioc D B).filter (fun d => d∣s),(moebius d:ℂ)*f d

def largeDivisorSum (s B : ℕ) (R : ℝ) (f : ℕ→ℂ) :=
  ∑ t∈cutPairs s B R,(moebius t.1:ℂ)*(moebius t.2:ℂ)*f (t.1*t.2)

/-- Decompose the primorial Möbius convolution into its small, medium
and ordered large-factor parts at the two integer divisor boundaries. -/
theorem primorial_divisor_split (l D B : ℕ) {R : ℝ} (f : ℕ→ℂ) (hDB : D ≤ B)
    (hl : l-1 ≤ B) (hB : 1 ≤ B) (hR : R*((l-1:ℕ):ℝ)<B+1) (hR₀ : 0 ≤ R) :
    let s := roughPrimorial l
    (∑ d∈s.divisors,(moebius d:ℂ)*f d)=smallDivisorSum s D f+mediumDivisorSum s D B f+
      largeDivisorSum s B R f := by
  let s := roughPrimorial l
  have hs : 0<s := roughPrimorial_pos _
  have hsm (p : ℕ) (hp : p.Prime) (hd : p∣s) : p ≤ l-1 := by
    have h := (dvd_roughPrimorial hp).mp hd
    omega
  let F := fun d => (moebius d:ℂ)*f d
  let T := s.divisors
  have htail := split_moebius_tail s B (l-1) 0 f (roughPrimorial_squarefree _) hl hB (by simp) hsm
  change (∑ d∈T.filter (fun d => B<d),F d)=largeDivisorSum s B 0 f at htail
  have hpairs := rounded_cut_pairs hR hR₀ hsm
  have he : largeDivisorSum s B 0 f=largeDivisorSum s B R f := by unfold largeDivisorSum;rw [hpairs]
  have h1 : T.filter (fun d => d ≤ D)=(Icc 1 D).filter (fun d => d∣s) := by
    ext d
    simp only [T,mem_filter,Nat.mem_divisors,mem_Icc]
    constructor
    · rintro ⟨⟨hd,_⟩,hi⟩;exact ⟨⟨Nat.pos_of_dvd_of_pos hd hs,hi⟩,hd⟩
    · rintro ⟨⟨_,hi⟩,hd⟩;exact ⟨⟨hd,hs.ne'⟩,hi⟩
  have h2 : (T.filter (fun d => d ≤ B)).filter (fun d => ¬d ≤ D)=(Ioc D B).filter (fun d => d∣s) := by
    ext d
    simp only [T,mem_filter,Nat.mem_divisors,mem_Ioc,not_le]
    constructor
    · rintro ⟨⟨⟨hd,_⟩,hb⟩,ha⟩;exact ⟨⟨ha,hb⟩,hd⟩
    · rintro ⟨⟨ha,hb⟩,hd⟩;exact ⟨⟨⟨hd,hs.ne'⟩,hb⟩,ha⟩
  have h3 : (T.filter (fun d => d ≤ B)).filter (fun d => d ≤ D)=T.filter (fun d => d ≤ D) := by
    ext d;simp only [mem_filter];constructor
    · rintro ⟨⟨hd,_⟩,hh⟩;exact ⟨hd,hh⟩
    · rintro ⟨hd,hh⟩;exact ⟨⟨hd,hh.trans hDB⟩,hh⟩
  have ha := sum_filter_add_sum_filter_not T (fun d => d ≤ B) F
  have hb := sum_filter_add_sum_filter_not (T.filter (fun d => d ≤ B)) (fun d => d ≤ D) F
  simp only [not_le] at ha
  rw [h3,h1,h2] at hb
  change (∑ d∈T,F d)=_
  rw [←ha,←hb,htail,he]
  rfl

end KawadaWooley.QuarticKumchev
end
end

section
noncomputable section
namespace KawadaWooley.QuarticKumchev
open Finset ArithmeticFunction
open scoped Classical

/-- Reindex the full rough sieve by its squarefree primorial divisor and
the unrestricted remaining cofactor. -/
theorem roughWhole_moebius (L U z : ℕ) (w : ℕ→ℂ) :
    roughWhole L U z w=∑ d∈(roughPrimorial z).divisors,
      (moebius d:ℂ)*∑ k∈Ioc (L/d) (U/d),w (d*k) := by
  dsimp only [roughWhole]
  simp_rw [sift_moebius]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum]
  exact multiples_interval (Nat.pos_of_mem_divisors hd) L U (fun n _ => (moebius d:ℂ)*w n)

private theorem mask_sift (b : Prop) [Decidable b] (z j : ℕ) (w : ℂ) :
    (if b then sift z j w else 0)=sift z j (if b then w else 0) := by
  by_cases h : b <;> simp [sift,h]

/-- Regroup the ordered large-prime branch. The condition p ≤ d*k
remains on the cofactor after the Möbius expansion. -/
theorem roughLarge_moebius (L U z m t : ℕ) (w : ℕ→ℂ) :
    roughLarge L U z m t w=
      ∑ p∈largePrimes m t,∑ d∈(roughPrimorial z).divisors,
        (moebius d:ℂ)*∑ k∈Ioc (L/(p*d)) (U/(p*d)),if p ≤ d*k then w (p*(d*k)) else 0 := by
  unfold roughLarge
  apply sum_congr rfl
  intro p _
  simp_rw [mask_sift]
  simpa only [roughWhole,Nat.div_div_eq_div_mul] using
    roughWhole_moebius (L/p) (U/p) z (fun j => if p ≤ j then w (p*j) else 0)

def sieveDivisors (z U : ℕ) := (Icc 1 U).filter fun d => d∣roughPrimorial z

theorem sieveDivisors_eq (z U : ℕ) :
    sieveDivisors z U=(roughPrimorial z).divisors.filter (fun d => d ≤ U) := by
  ext d
  simp only [sieveDivisors,mem_filter,mem_Icc,Nat.mem_divisors]
  constructor
  · intro h;exact ⟨⟨h.2,(roughPrimorial_pos z).ne'⟩,h.1.2⟩
  · intro h;exact ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (roughPrimorial_pos _),h.2⟩,h.1.1⟩

/-- Divisors exceeding the product endpoint contribute the empty cofactor interval. -/
theorem finite_divisor_range (z U : ℕ) (f : ℕ→ℂ)
    (hf : ∀ d∈(roughPrimorial z).divisors,U<d → f d=0) :
    (∑ d∈(roughPrimorial z).divisors,f d)=∑ d∈sieveDivisors z U,f d := by
  rw [sieveDivisors_eq]
  apply (sum_subset (filter_subset ..) ?_).symm
  intro d hd hbad
  exact hf d hd (lt_of_not_ge (fun h => hbad (mem_filter.mpr ⟨hd,h⟩)))

theorem roughWhole_finite (L U z : ℕ) (w : ℕ→ℂ) :
    roughWhole L U z w=∑ d∈sieveDivisors z U,
      (moebius d:ℂ)*∑ k∈Ioc (L/d) (U/d),w (d*k) := by
  rw [roughWhole_moebius]
  apply finite_divisor_range
  intro d _ hd
  simp [Nat.div_eq_of_lt hd]

theorem roughLarge_finite (L U z m t : ℕ) (w : ℕ→ℂ) :
    roughLarge L U z m t w=
      ∑ p∈largePrimes m t,∑ d∈sieveDivisors z U,
        (moebius d:ℂ)*∑ k∈Ioc (L/(p*d)) (U/(p*d)),if p ≤ d*k then w (p*(d*k)) else 0 := by
  rw [roughLarge_moebius]
  apply sum_congr rfl
  intro p hp
  apply finite_divisor_range
  intro d _ hd
  have hp₁ := (mem_filter.mp hp).2.pos
  have hpd : U<p*d := hd.trans_le (by simpa using Nat.mul_le_mul_right d hp₁)
  simp [Nat.div_eq_of_lt hpd]

end KawadaWooley.QuarticKumchev
end
end

section
noncomputable section
namespace KawadaWooley.QuarticKumchev
open Finset ArithmeticFunction Bilinear
open scoped Classical

/-- The common phase used by the global Type II estimates in the original integer window. -/
theorem productPhase_window {P : ℝ} (hp : 0 ≤ P) (α : ℝ) (m n : ℕ) (hn : 0<n) :
    productPhase P α m n=
      if P<((m*n:ℕ):ℝ) ∧ ((m*n:ℕ):ℝ) ≤ 2*P then quarticPhaseValue α (m*n) else 0 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have he : m∈Ioc ⌊P/n⌋₊ ⌊2*P/n⌋₊ ↔ P<(m:ℝ)*n ∧ (m:ℝ)*n ≤ 2*P := by
    rw [mem_Ioc,Nat.floor_lt (by positivity),Nat.le_floor_iff (by positivity),div_lt_iff₀ hn',le_div_iff₀ hn']
  simp only [productPhase,phase,he,quarticPhaseValue,Nat.cast_mul]
  rfl

theorem productPhase_assoc {P : ℝ} (hp : 0 ≤ P) (α : ℝ) (m d k : ℕ) (hd : 0<d) (hk : 0<k) :
    productPhase P α m (d*k)=productPhase P α (m*k) d := by
  rw [productPhase_window hp _ _ _ (Nat.mul_pos hd hk),productPhase_window hp _ _ _ hd]
  rw [show m*(d*k)=m*k*d by ring]

/-- The active cofactor interval, on a common ambient set independent of d. -/
theorem cofactor_interval {d : ℕ} (hd : 0<d) (L U : ℕ) (F : ℕ→ℂ) :
    (∑ k∈Ioc (L/d) (U/d),F k)=∑ k∈Icc 1 U,if L<d*k ∧ d*k ≤ U then F k else 0 := by
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext k
  rw [mem_filter,mem_Icc,mem_Ioc,Nat.div_lt_iff_lt_mul hd,Nat.le_div_iff_mul_le hd]
  rw [Nat.mul_comm k d]
  constructor
  · rintro ⟨ha,hb⟩
    have hk : 0<k := by
      cases k with
      | zero => simp at ha
      | succ k => exact Nat.succ_pos _
    have hkp : k ≤ d*k := by simpa using Nat.mul_le_mul_right k hd
    exact ⟨⟨hk,hkp.trans hb⟩,ha,hb⟩
  · exact fun h => h.2

def roughRows (M : Finset ℕ) (L U z : ℕ) (u : ℕ→ℂ) (θ : ℕ→ℕ→Prop) (P α : ℝ) :=
  ∑ m∈M,u m*roughWhole L U z (fun j => if θ m j then productPhase P α m j else 0)

def rowCofactor (L U : ℕ) (θ : ℕ→ℕ→Prop) (P α : ℝ) (m d : ℕ) :=
  ∑ k∈Ioc (L/d) (U/d),if θ m (d*k) then productPhase P α m (d*k) else 0

/-- Move the factored variable into the inner slot of the analytic phase.
The row order is arbitrary and the cofactor cut is retained. -/
theorem rowCofactor_eq {P : ℝ} (hp : 0 ≤ P) (α : ℝ) (L U m d : ℕ) (hd : 0<d) (θ : ℕ→ℕ→Prop) :
    rowCofactor L U θ P α m d=
      ∑ k∈Icc 1 U,if L<d*k ∧ d*k ≤ U then
        (if θ m (d*k) then productPhase P α (m*k) d else 0) else 0 := by
  rw [rowCofactor,cofactor_interval hd]
  apply sum_congr rfl
  intro k hk
  rw [productPhase_assoc hp _ _ _ _ hd (mem_Icc.mp hk).1]

/-- Medium divisors regroup as the exact pairs and phases of the translated
large-sieve estimate, including an optional ordering mask on the original row. -/
theorem medium_row_sum {P : ℝ} (hp : 0 ≤ P) (α : ℝ) (M : Finset ℕ) (s D B L U : ℕ)
    (u : ℕ→ℂ) (θ : ℕ→ℕ→Prop) :
    (∑ m∈M,u m*(∑ d∈(Ioc D B).filter (fun d => d∣s),(moebius d:ℂ)*rowCofactor L U θ P α m d))=
      ∑ t∈M ×ˢ Icc 1 U,∑ v∈(Ioc D B).filter (fun v => v∣s),
        if θ t.1 (t.2*v) then mediumTerm L U u P α t v else 0 := by
  rw [sum_product]
  apply sum_congr rfl
  intro m _
  rw [mul_sum,sum_comm]
  apply sum_congr rfl
  intro v hv
  have hv₀ : 0<v := by have h := (mem_Ioc.mp (mem_filter.mp hv).1).1;omega
  rw [rowCofactor_eq hp _ _ _ _ _ hv₀,mul_sum,mul_sum]
  apply sum_congr rfl
  intro k _
  dsimp only [mediumTerm,Prod.fst,Prod.snd]
  rw [Nat.mul_comm k v]
  by_cases h₁ : L<v*k ∧ v*k ≤ U <;> by_cases h₂ : θ m (v*k) <;>
    simp [h₁,h₂,mul_assoc]

end KawadaWooley.QuarticKumchev
end
end

section
noncomputable section
namespace KawadaWooley.QuarticKumchev
open Finset
open scoped Classical

def factorLower (P : ℝ) := ⌊P^(1/12:ℝ)⌋₊
def factorUpper (P : ℝ) := ⌊P^(1/3:ℝ)⌋₊

/-- The split at the two original power cutoffs, with the selected large-tail
factor lying strictly above P^(1/12). -/
theorem paper_divisor_split {P : ℝ} (hp : 1 ≤ P) (f : ℕ→ℂ) :
    let s := roughPrimorial (buchstabLower P)
    let D := factorLower P
    let B := factorUpper P
    (∑ d∈s.divisors,(ArithmeticFunction.moebius d:ℂ)*f d)=
      smallDivisorSum s D f+mediumDivisorSum s D B f+largeDivisorSum s B (P^(1/12:ℝ)) f := by
  let R := P^(1/12:ℝ)
  let X := P^(1/4:ℝ)
  let Y := P^(1/3:ℝ)
  have hp₀ := zero_lt_one.trans_le hp
  have hx : 0 ≤ X := Real.rpow_nonneg hp₀.le _
  have hr : 0 ≤ R := Real.rpow_nonneg hp₀.le _
  have hxy : X ≤ Y := Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  have hry : R ≤ Y := Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  have hfloor : buchstabLower P-1 ≤ ⌊X⌋₊ := by
    have h := Nat.ceil_le_floor_add_one X
    change ⌈X⌉₊-1 ≤ ⌊X⌋₊
    omega
  have hprod : R*X=Y := by
    dsimp [R,X,Y];rw [←Real.rpow_add hp₀];congr 1;norm_num
  apply primorial_divisor_split _ _ _ f (Nat.floor_le_floor hry) (hfloor.trans (Nat.floor_le_floor hxy))
    (Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hp (by norm_num : (0:ℝ) ≤ 1/3)))
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hfloor).trans (Nat.floor_le hx)) hr)
    rw [hprod]
    exact Nat.lt_floor_add_one Y
  · exact hr

def wholeCofactor (L U : ℕ) (w : ℕ→ℂ) (d : ℕ) := ∑ k∈Ioc (L/d) (U/d),w (d*k)

def orderedCofactor (L U : ℕ) (w : ℕ→ℂ) (p d : ℕ) :=
  ∑ k∈Ioc (L/(p*d)) (U/(p*d)),if p ≤ d*k then w (p*(d*k)) else 0

theorem roughWhole_blocks {P : ℝ} (hp : 1 ≤ P) (L U : ℕ) (w : ℕ→ℂ) :
    let l := buchstabLower P
    let s := roughPrimorial l
    let D := factorLower P
    let B := factorUpper P
    let f := wholeCofactor L U w
    roughWhole L U l w=smallDivisorSum s D f+mediumDivisorSum s D B f+largeDivisorSum s B (P^(1/12:ℝ)) f :=
  (roughWhole_moebius L U (buchstabLower P) w).trans (paper_divisor_split hp (wholeCofactor L U w))

theorem roughLarge_blocks {P : ℝ} (hp : 1 ≤ P) (L U m t : ℕ) (w : ℕ→ℂ) :
    let l := buchstabLower P
    let s := roughPrimorial l
    let D := factorLower P
    let B := factorUpper P
    let f := orderedCofactor L U w
    roughLarge L U l m t w=
      (∑ p∈largePrimes m t,smallDivisorSum s D (f p))+
      (∑ p∈largePrimes m t,mediumDivisorSum s D B (f p))+
      ∑ p∈largePrimes m t,largeDivisorSum s B (P^(1/12:ℝ)) (f p) := by
  dsimp only
  rw [roughLarge_moebius,←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl fun p _ => paper_divisor_split hp (orderedCofactor L U w p)

end KawadaWooley.QuarticKumchev
end
end

section
noncomputable section
namespace KawadaWooley.QuarticKumchev
open Finset ArithmeticFunction
open scoped Classical

private theorem floor_band {P : ℝ} (hp : 0 ≤ P) (n : ℕ) :
    (P<(n:ℝ) ∧ (n:ℝ) ≤ 2*P) ↔ ⌊P⌋₊<n ∧ n ≤ ⌊2*P⌋₊ := by
  rw [Nat.floor_lt hp,Nat.le_floor_iff (by positivity)]

private theorem row_phase_window {P : ℝ} (hp : 0 ≤ P) (α : ℝ) (l m : ℕ) (hm : 0< m)
    (θ : ℕ→ℕ→Prop) :
    roughWhole 0 ⌊2*P⌋₊ l (fun j => if θ m j then productPhase P α m j else 0)=
      ∑ j∈Ioc (⌊P⌋₊/m) (⌊2*P⌋₊/m),
        if θ m j then sift l j (quarticPhaseValue α (m*j)) else 0 := by
  rw [roughWhole,cofactor_interval hm]
  have hI : Ioc 0 ⌊2*P⌋₊=Icc 1 ⌊2*P⌋₊ := by ext j;simp only [mem_Ioc,mem_Icc];rfl
  rw [hI]
  apply sum_congr rfl
  intro j hj
  rw [productPhase_window hp _ _ _ (mem_Icc.mp hj).1]
  by_cases hg : ⌊P⌋₊< m*j ∧ m*j ≤ ⌊2*P⌋₊
  · have hr := (floor_band hp (m*j)).mpr hg
    by_cases hθ : θ m j <;> by_cases hrough : rough l j <;> simp only [hg,hr,hθ,sift,hrough,true_and,and_true,ite_self,↓reduceIte]
  · have hr := mt (floor_band hp (m*j)).mp hg
    by_cases hθ : θ m j <;> by_cases hrough : rough l j <;> simp only [hg,hr,hθ,sift,hrough,true_and,and_true,ite_self,↓reduceIte]

theorem whole_as_rows {P : ℝ} (hp : 0 ≤ P) (α : ℝ) (l : ℕ) :
    roughWhole ⌊P⌋₊ ⌊2*P⌋₊ l (quarticPhaseValue α)=
      roughRows {1} 0 ⌊2*P⌋₊ l (fun _ => 1) (fun _ _ => True) P α := by
  simp only [roughRows,sum_singleton,one_mul]
  rw [row_phase_window hp α l 1 (by decide) (fun _ _ => True)]
  simp [roughWhole]

theorem whole_as_ordered_rows {P : ℝ} (hp : 0 ≤ P) (α : ℝ) (l : ℕ) :
    roughWhole ⌊P⌋₊ ⌊2*P⌋₊ l (quarticPhaseValue α)=
      roughRows {1} 0 ⌊2*P⌋₊ l (fun _ => 1) (fun p j => p ≤ j) P α := by
  rw [whole_as_rows hp]
  simp only [roughRows,sum_singleton,one_mul,roughWhole]
  apply sum_congr rfl
  intro j hj
  have hj₁ : 1 ≤ j := (mem_Ioc.mp hj).1
  simp [hj₁]

theorem large_as_rows {P : ℝ} (hp : 0 ≤ P) (α : ℝ) (l m t : ℕ) :
    roughLarge ⌊P⌋₊ ⌊2*P⌋₊ l m t (quarticPhaseValue α)=
      roughRows (largePrimes m t) 0 ⌊2*P⌋₊ l (fun _ => 1) (fun p j => p ≤ j) P α := by
  unfold roughLarge roughRows
  apply sum_congr rfl
  intro p hp'
  rw [one_mul]
  rw [row_phase_window hp α l p (mem_filter.mp hp').2.pos (fun p j => p ≤ j)]
  apply sum_congr rfl
  intro j _
  by_cases h : p ≤ j <;> simp [h]

/-- The original small-divisor terms have exactly the phase and product filter
in the short-divisor estimate. The row mask remains attached to its cofactor. -/
theorem small_row_sum {P : ℝ} (hp : 0 ≤ P) (α : ℝ) (M : Finset ℕ) (s D L U : ℕ)
    (u : ℕ→ℂ) (θ : ℕ→ℕ→Prop) :
    (∑ m∈M,u m*smallDivisorSum s D (rowCofactor L U θ P α m))=
      ∑ m∈M,u m*∑ d∈(Icc 1 D).filter (fun d => d∣s),(moebius d:ℂ)*
        ∑ k∈(Ioc (L/d) (U/d)).filter (fun k : ℕ => P<(m:ℝ)*d*k ∧ (m:ℝ)*d*k ≤ 2*P),
          if θ m (d*k) then quarticPhaseValue α (m*(d*k)) else 0 := by
  apply sum_congr rfl
  intro m _
  apply congrArg (fun x : ℂ => u m*x)
  apply sum_congr rfl
  intro d hd
  apply congrArg (fun x : ℂ => (moebius d:ℂ)*x)
  rw [sum_filter,rowCofactor]
  apply sum_congr rfl
  intro k hk
  have hd₀ := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hk₀ : 0<k := (Nat.zero_le _).trans_lt (mem_Ioc.mp hk).1
  rw [productPhase_window hp _ _ _ (Nat.mul_pos hd₀ hk₀)]
  push_cast
  rw [mul_assoc (m:ℝ) d k]
  by_cases he : P<(m:ℝ)*(d*k) ∧ (m:ℝ)*(d*k) ≤ 2*P <;>
    by_cases hθ : θ m (d*k) <;> simp [he,hθ]

/-- Expand all weighted rows of the rough-number sieve, retaining an
arbitrary order or rectangle mask on each row and its cofactor. -/
theorem sieve_rows_split {P : ℝ} (hp : 1 ≤ P) (α : ℝ) (M : Finset ℕ) (L U : ℕ)
    (u : ℕ→ℂ) (θ : ℕ→ℕ→Prop) :
    let l := buchstabLower P
    let s := roughPrimorial l
    let D := factorLower P
    let B := factorUpper P
    let f := rowCofactor L U θ P α
    roughRows M L U l u θ P α=
      (∑ m∈M,u m*smallDivisorSum s D (f m))+(∑ m∈M,u m*mediumDivisorSum s D B (f m))+
      ∑ m∈M,u m*largeDivisorSum s B (P^(1/12:ℝ)) (f m) := by
  dsimp only
  rw [roughRows,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [roughWhole_blocks hp,←mul_add,←mul_add]
  rfl

end KawadaWooley.QuarticKumchev
end
end

section
noncomputable section
namespace KawadaWooley.QuarticKumchev
open Finset ArithmeticFunction Bilinear
open scoped Classical

def selectedDivisors (s B : ℕ) (R : ℝ) : Finset ℕ := s.divisors.filter (fun v : ℕ => 1<v ∧ R<(v:ℝ) ∧ v ≤ B)

def residualDivisors (s : ℕ) := s.divisors.filter (fun b => 1<b)

theorem selectedDivisors_filter (s B : ℕ) (R : ℝ) :
    (selectedDivisors s B R).filter (fun v => v∣s)=selectedDivisors s B R :=
  filter_eq_self.mpr fun _ hv => (Nat.mem_divisors.mp (mem_filter.mp hv).1).1

theorem selectedDivisors_bounds {P : ℝ} (hp : 0 ≤ P) (s : ℕ) {v : ℕ}
    (hv : v∈selectedDivisors s ⌊P^(1/3:ℝ)⌋₊ (P^(1/12:ℝ))) :
    P^(1/12:ℝ) ≤ v ∧ (v:ℝ) ≤ P^(1/3:ℝ) :=
  ⟨(mem_filter.mp hv).2.2.1.le,(Nat.cast_le.mpr (mem_filter.mp hv).2.2.2).trans
    (Nat.floor_le (Real.rpow_nonneg hp _))⟩

theorem mediumDivisors_bounds {P : ℝ} (hp : 0 ≤ P) {v : ℕ}
    (hv : v∈Ioc ⌊P^(1/12:ℝ)⌋₊ ⌊P^(1/3:ℝ)⌋₊) :
    P^(1/12:ℝ) ≤ v ∧ (v:ℝ) ≤ P^(1/3:ℝ) :=
  ⟨(Nat.lt_of_floor_lt (mem_Ioc.mp hv).1).le,(Nat.cast_le.mpr (mem_Ioc.mp hv).2).trans
    (Nat.floor_le (Real.rpow_nonneg hp _))⟩

private theorem cutPairs_rectangle (s B : ℕ) (R : ℝ) :
    cutPairs s B R=((selectedDivisors s B R) ×ˢ residualDivisors s).filter (fun t : ℕ×ℕ =>
      t.2.maxPrimeFac<t.1.minFac ∧ B<t.1*t.2.maxPrimeFac) := by
  apply Finset.ext;intro t
  simp only [cutPairs,selectedDivisors,residualDivisors,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨hv,hb⟩,hv₁,hb₁,hr,hB,hs,hc⟩
    exact ⟨⟨⟨hv,hv₁,hr,hB⟩,hb,hb₁⟩,hs,hc⟩
  · rintro ⟨⟨⟨hv,hv₁,hr,hB⟩,hb,hb₁⟩,hs,hc⟩
    exact ⟨⟨hv,hb⟩,hv₁,hb₁,hr,hB,hs,hc⟩

theorem largeDivisorSum_rectangle (s B : ℕ) (R : ℝ) (f : ℕ→ℂ) :
    largeDivisorSum s B R f=
      ∑ v∈selectedDivisors s B R,∑ b∈residualDivisors s,
        if b.maxPrimeFac<v.minFac ∧ B<v*b.maxPrimeFac then (moebius v:ℂ)*(moebius b:ℂ)*f (v*b) else 0 := by
  rw [largeDivisorSum,cutPairs_rectangle,sum_filter,sum_product]

/-- One large-divisor summand in the order of the global analytic bound. -/
private theorem large_row_entry {P : ℝ} (hp : 0 ≤ P) (α : ℝ) (L U B m v b : ℕ)
    (hv : 0<v) (hb : 0<b) (u : ℕ→ℂ) (θ : ℕ→ℕ→Prop) :
    u m*(if b.maxPrimeFac<v.minFac ∧ B<v*b.maxPrimeFac then
      (moebius v:ℂ)*(moebius b:ℂ)*rowCofactor L U θ P α m (v*b) else 0)=
      ∑ k∈Icc 1 U,if θ m (v*(k*b)) then largeTerm B L U u P α (m,(k,b)) v else 0 := by
  rw [rowCofactor_eq hp _ _ _ _ _ (Nat.mul_pos hv hb)]
  by_cases hr : b.maxPrimeFac<v.minFac ∧ B<v*b.maxPrimeFac
  · rw [if_pos hr,mul_sum,mul_sum]
    apply sum_congr rfl
    intro k hk
    have hph : productPhase P α (m*k) (v*b)=productPhase P α (m*(k*b)) v := by
      rw [productPhase_window hp _ _ _ (Nat.mul_pos hv hb),productPhase_window hp _ _ _ hv]
      rw [show m*k*(v*b)=m*(k*b)*v by ring]
    dsimp only [largeTerm,total,Prod.fst,Prod.snd]
    rw [show v*b*k=v*(k*b) by ring,hph]
    by_cases h₁ : L<v*(k*b) ∧ v*(k*b) ≤ U <;> by_cases h₂ : θ m (v*(k*b)) <;>
      simp [h₁,h₂,hr.1,hr.2] <;> ring
  · rw [if_neg hr,mul_zero]
    apply (sum_eq_zero ?_).symm
    intro k _
    by_cases h₂ : θ m (v*(k*b))
    · rw [if_pos h₂]
      dsimp only [largeTerm,Prod.fst,Prod.snd]
      exact if_neg (fun h => hr ⟨h.1,h.2.1⟩)
    · exact if_neg h₂

private theorem sum_reverse (K B V : Finset ℕ) (F : ℕ→ℕ→ℕ→ℂ) :
    (∑ k∈K,∑ b∈B,∑ v∈V,F k b v)=∑ v∈V,∑ b∈B,∑ k∈K,F k b v := by
  calc
    _ = ∑ b∈B,∑ k∈K,∑ v∈V,F k b v := sum_comm
    _ = ∑ b∈B,∑ v∈V,∑ k∈K,F k b v := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

/-- Regroup the large tail as (m,k,b) outer rows and independently selected
v inner columns. Any order condition on the original pair (m,j) is retained. -/
theorem large_row_sum {P : ℝ} (hp : 0 ≤ P) (α : ℝ) (M : Finset ℕ) (s B L U : ℕ) (R : ℝ)
    (u : ℕ→ℂ) (θ : ℕ→ℕ→Prop) :
    (∑ m∈M,u m*largeDivisorSum s B R (rowCofactor L U θ P α m))=
      ∑ t∈M ×ˢ ((Icc 1 U) ×ˢ residualDivisors s),∑ v∈selectedDivisors s B R,
        if θ t.1 (v*(t.2.1*t.2.2)) then largeTerm B L U u P α t v else 0 := by
  rw [sum_product]
  apply sum_congr rfl
  intro m _
  rw [largeDivisorSum_rectangle,mul_sum,sum_product,
    sum_reverse (Icc 1 U) (residualDivisors s) (selectedDivisors s B R)]
  apply sum_congr rfl
  intro v hv
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  exact large_row_entry hp _ _ _ _ _ _ _ (Nat.pos_of_mem_divisors (mem_filter.mp hv).1)
    (Nat.pos_of_mem_divisors (mem_filter.mp hb).1) u θ

end KawadaWooley.QuarticKumchev
end
end

section
/-! The sieve dissection follows A. V. Kumchev, “On Weyl sums over primes
and almost primes,” Michigan Mathematical Journal 54 (2006), 243–268,
Sections 3 and 4. The product interval here has an inclusive upper endpoint. -/

noncomputable section
namespace KawadaWooley.QuarticKumchev
open Finset ArithmeticFunction
open scoped Classical

def smallRows (M : Finset ℕ) (s D L U : ℕ) (u : ℕ→ℂ) (θ : ℕ→ℕ→Prop) (P α : ℝ) :=
  ∑ m∈M,u m*∑ d∈(Icc 1 D).filter (fun d => d∣s),(moebius d:ℂ)*
    ∑ k∈(Ioc (L/d) (U/d)).filter (fun k : ℕ => P<(m:ℝ)*d*k ∧ (m:ℝ)*d*k ≤ 2*P),
      if θ m (d*k) then quarticPhaseValue α (m*(d*k)) else 0

def mediumRows (M : Finset ℕ) (s D B L U : ℕ) (u : ℕ→ℂ) (θ : ℕ→ℕ→Prop) (P α : ℝ) :=
  ∑ t∈M ×ˢ Icc 1 U,∑ v∈(Ioc D B).filter (fun v => v∣s),
    if θ t.1 (t.2*v) then mediumTerm L U u P α t v else 0

def largeRows (M : Finset ℕ) (s B L U : ℕ) (R : ℝ) (u : ℕ→ℂ) (θ : ℕ→ℕ→Prop) (P α : ℝ) :=
  ∑ t∈M ×ˢ ((Icc 1 U) ×ˢ residualDivisors s),∑ v∈selectedDivisors s B R,
    if θ t.1 (v*(t.2.1*t.2.2)) then largeTerm B L U u P α t v else 0

theorem mediumRows_ordered (M : Finset ℕ) (s D B L U : ℕ) (u : ℕ→ℂ) (P α : ℝ)
    (hM : ∀ m∈M,0< m) :
    mediumRows M s D B L U u (fun m j => m ≤ j) P α=
      ∑ t∈M ×ˢ Icc 1 U,∑ v∈(Ioc D B).filter (fun v => v∣s),
        if t.1-1<t.2*v then mediumTerm L U u P α t v else 0 := by
  apply sum_congr rfl
  intro t ht
  have h := hM t.1 (mem_product.mp ht).1
  apply sum_congr rfl
  intro v _
  by_cases hh : t.1 ≤ t.2*v
  · have hh' : t.1-1<t.2*v := by omega
    simp only [hh,hh',↓reduceIte]
  · have hh' : ¬t.1-1<t.2*v := by omega
    simp only [hh,hh',↓reduceIte]

theorem largeRows_ordered (M : Finset ℕ) (s B L U : ℕ) (R : ℝ) (u : ℕ→ℂ) (P α : ℝ)
    (hM : ∀ m∈M,0< m) :
    largeRows M s B L U R u (fun m j => m ≤ j) P α=
      ∑ t∈M ×ˢ ((Icc 1 U) ×ˢ residualDivisors s),∑ v∈(selectedDivisors s B R).filter (fun v => v∣s),
        if t.1-1<(t.2.1*t.2.2)*v then largeTerm B L U u P α t v else 0 := by
  rw [selectedDivisors_filter]
  apply sum_congr rfl
  intro t ht
  have h := hM t.1 (mem_product.mp ht).1
  apply sum_congr rfl
  intro v _
  rw [Nat.mul_comm v (t.2.1*t.2.2)]
  by_cases hh : t.1 ≤ (t.2.1*t.2.2)*v
  · have hh' : t.1-1<(t.2.1*t.2.2)*v := by omega
    simp only [hh,hh',↓reduceIte]
  · have hh' : ¬t.1-1<(t.2.1*t.2.2)*v := by omega
    simp only [hh,hh',↓reduceIte]

/-- Exact assembly on any row set and any comparison between the original
row and cofactor. The three terms now have the phases of the analytic bounds. -/
theorem sieve_rows_analytic {P : ℝ} (hp : 1 ≤ P) (α : ℝ) (M : Finset ℕ) (L U : ℕ)
    (u : ℕ→ℂ) (θ : ℕ→ℕ→Prop) :
    let l := buchstabLower P
    let s := roughPrimorial l
    let D := factorLower P
    let B := factorUpper P
    roughRows M L U l u θ P α=smallRows M s D L U u θ P α+mediumRows M s D B L U u θ P α+
      largeRows M s B L U (P^(1/12:ℝ)) u θ P α := by
  dsimp only
  rw [sieve_rows_split hp]
  have hp₀ := zero_le_one.trans hp
  rw [small_row_sum hp₀]
  unfold mediumDivisorSum
  rw [medium_row_sum hp₀,large_row_sum hp₀] <;> rfl

def analyticRows (M : Finset ℕ) (θ : ℕ→ℕ→Prop) (P α : ℝ) :=
  let s := roughPrimorial (buchstabLower P)
  let D := factorLower P
  let B := factorUpper P
  let U := ⌊2*P⌋₊
  smallRows M s D 0 U (fun _ => 1) θ P α+mediumRows M s D B 0 U (fun _ => 1) θ P α+
    largeRows M s B 0 U (P^(1/12:ℝ)) (fun _ => 1) θ P α

/-- Final sieve dissection of the quartic prime polynomial. The two ordered
Buchstab correction branches remain available for the direct bilinear estimates. -/
theorem quartic_prime_range_dissection {P : ℝ} (hp : 4096 ≤ P) (α : ℝ) :
    let L := ⌊P⌋₊
    let U := ⌊2*P⌋₊
    let l := buchstabLower P
    let m := buchstabMiddle P
    let t := buchstabTop P
    KawadaQuarticMajorArcs.primeBlock P α=
      analyticRows {1} (fun p j => p ≤ j) P α-roughSmall L U l m (quarticPhaseValue α)-
      analyticRows (largePrimes m t) (fun p j => p ≤ j) P α+
      roughCorrection L U l m t (quarticPhaseValue α) := by
  have hp₁ : 1 ≤ P := by linarith
  have hp₀ := zero_le_one.trans hp₁
  dsimp only
  rw [quartic_prime_buchstab hp,whole_as_ordered_rows hp₀,large_as_rows hp₀]
  rw [sieve_rows_analytic hp₁,sieve_rows_analytic hp₁] <;> rfl

end KawadaWooley.QuarticKumchev
end
end
