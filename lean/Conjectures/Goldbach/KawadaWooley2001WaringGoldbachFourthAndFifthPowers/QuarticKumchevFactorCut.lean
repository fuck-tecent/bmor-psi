import Mathlib
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.LinearAndWeyl

section
namespace KawadaWooley.QuarticRootFiber
noncomputable section
open Finset
open scoped Classical

def fourthRoots (G : Type*) [CommGroup G] [Fintype G] : Finset G :=
  univ.filter fun x => x^4=1

private theorem product_bound {G A B : Type*} [CommGroup G] [CommGroup A] [CommGroup B]
    [Fintype G] [Fintype A] [Fintype B] (E : G ≃* A × B) :
    (fourthRoots G).card ≤ (fourthRoots A).card * (fourthRoots B).card := by
  rw [← card_product]
  apply card_le_card_of_injOn E _ E.injective.injOn
  intro x hx
  have hx' : x^4=1 := (mem_filter.mp hx).2
  have hu : (E x)^4=1 := by rw [← map_pow,hx',map_one]
  apply mem_product.mpr
  exact ⟨mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst hu⟩,mem_filter.mpr ⟨mem_univ _,congrArg Prod.snd hu⟩⟩

private theorem cyclic_bound (G : Type*) [CommGroup G] [Fintype G] [IsCyclic G] : (fourthRoots G).card ≤ 4 := by
  have h := IsCyclic.card_pow_eq_one_le (α := G) (n := 4) (by decide)
  convert h using 2
  ext x
  simp [fourthRoots]

set_option maxHeartbeats 800000 in
private theorem prime_power_bound {p : ℕ} (hp : p.Prime) (e : ℕ) [NeZero (p^e)] :
    (fourthRoots (ZMod (p^e))ˣ).card ≤ 16 := by
  by_cases h : p=2
  · subst p
    let H := Subgroup.zpowers (ZMod.unitFive : (ZMod (2^e))ˣ)
    let K := Subgroup.zpowers (-1 : (ZMod (2^e))ˣ)
    let m : H × K →* (ZMod (2^e))ˣ :=
      (H.subtype.comp (MonoidHom.fst H K)) * (K.subtype.comp (MonoidHom.snd H K))
    have hm : Function.Bijective m := ZMod.isComplement'_zpowers_unitFive_neg_one e
    have hH : (fourthRoots H).card ≤ 4 := cyclic_bound H
    have hK : (fourthRoots K).card ≤ 4 := cyclic_bound K
    exact (product_bound (MulEquiv.ofBijective m hm).symm).trans (Nat.mul_le_mul hH hK)
  · let := ZMod.isCyclic_units_of_prime_pow p hp h e
    exact (cyclic_bound (ZMod (p^e))ˣ).trans (by decide : 4 ≤ 16)

theorem fourth_roots_le_divisors (q : ℕ) [hq : NeZero q] :
    (fourthRoots (ZMod q)ˣ).card ≤ q.divisors.card ^ 4 := by
  revert hq
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro hq
    apply (prime_power_bound hp e).trans
    simp only [Nat.divisors_prime_pow hp,card_map,card_range]
    exact Nat.pow_le_pow_left (by omega : 2 ≤ e+1) 4
  | zero => intro h; exact (NeZero.ne (0:ℕ) rfl).elim
  | one =>
    intro _
    simpa only [Nat.divisors_one,card_singleton,one_pow] using
      (card_le_one.mpr fun a _ b _ => Subsingleton.elim a b : (fourthRoots (ZMod 1)ˣ).card ≤ 1)
  | coprime x y hx hy h ihx ihy =>
    intro _
    let : NeZero x := ⟨by omega⟩
    let : NeZero y := ⟨by omega⟩
    let E := (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
    rw [h.card_divisors_mul,mul_pow]
    exact (product_bound E).trans (Nat.mul_le_mul ihx ihy)

theorem fiber_card_le_fourth_roots {G : Type*} [CommGroup G] [Fintype G] (y : G) :
    (univ.filter (fun x : G => x^4=y^4)).card ≤ (fourthRoots G).card := by
  apply card_le_card_of_injOn (fun x : G => x/y) _ (div_left_injective (b := y)).injOn
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, by rw [div_pow,(mem_filter.mp hx).2,div_self']⟩

/-- Each reduced residue has at most Oε(q^ε) fourth-power collisions, uniformly in q. -/
theorem unit_fiber_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (y : (ZMod q)ˣ),
      ((univ.filter (fun x : (ZMod q)ˣ => x^4=y^4)).card : ℝ) ≤ C*(q:ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow
    (show 0 < ε/4 by positivity)
  refine ⟨C^4,by positivity,?_⟩
  intro q hq y
  have hd := (fiber_card_le_fourth_roots y).trans (fourth_roots_le_divisors q)
  have hqpos := Nat.pos_of_ne_zero (NeZero.ne q)
  calc
    _ ≤ ((q.divisors.card:ℝ)^4) := by
      rw [← Nat.cast_pow,Nat.cast_le]
      convert hd using 2
      ext x
      simp
    _ ≤ (C*(q:ℝ)^(ε/4))^4 := pow_le_pow_left₀ (by positivity) (h q hqpos) _
    _ = _ := by rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num

end
end KawadaWooley.QuarticRootFiber
end

section
namespace KawadaWooley.QuarticKumchev
noncomputable section

/-- An initial segment of the prime factors in decreasing order, ending just before
multiplication by the next prime crosses the divisor cutoff B. -/
def divisorCut (d B : ℕ) (t : ℕ×ℕ) : Prop :=
  t.1*t.2=d ∧ 1<t.1 ∧ 1<t.2 ∧ t.2.maxPrimeFac<t.1.minFac ∧ t.1≤B ∧ B<t.1*t.2.maxPrimeFac

/-- Existence of the two adjacent factors in (3.46). The induction strips the
least prime from the residual product, preserving the largest residual prime. -/
theorem exists_divisor_cut {d B z : ℕ} (hz : z≤B) (hB : 1≤B)
    (hd : B<d) (hs : Squarefree d) (hpr : ∀ p : ℕ,p.Prime → p∣d → p≤z) :
    ∃ t,divisorCut d B t := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hd₁ : 1<d := hB.trans_lt hd
    let q := d.minFac
    let e := d/q
    have hq := Nat.minFac_prime hd₁.ne'
    have hqd : q∣d := Nat.minFac_dvd _
    have heq : q*e=d := Nat.mul_div_cancel' hqd
    have he' : 1<e := by
      have hle := (hpr q hq hqd).trans hz
      have hpos : 0<e := Nat.div_pos (Nat.le_of_dvd (by omega) hqd) hq.pos
      by_contra! hh
      have hone : e=1 := by omega
      simp [hone] at heq
      omega
    have hed : e∣d := ⟨q,by rw [mul_comm,heq]⟩
    have heSq : Squarefree e := hs.squarefree_of_dvd hed
    have hcop : q.Coprime e := Nat.coprime_of_squarefree_mul (heq ▸ hs)
    have hmin : q<e.minFac := by
      have hh := Nat.minFac_prime he'.ne'
      have hqle : q≤e.minFac := Nat.minFac_le_of_dvd hh.two_le ((Nat.minFac_dvd _).trans hed)
      apply lt_of_le_of_ne hqle
      intro he
      exact (hq.coprime_iff_not_dvd.mp hcop) ((congrArg (fun t : ℕ => t∣e) he).mpr (Nat.minFac_dvd e))
    by_cases heB : e≤B
    · refine ⟨(e,q),?_⟩
      change e*q=d ∧ 1<e ∧ 1<q ∧ q.maxPrimeFac<e.minFac ∧ e≤B ∧ B<e*q.maxPrimeFac
      rw [hq.maxPrimeFac_eq_self,mul_comm e q,heq]
      exact ⟨rfl,he',hq.one_lt,hmin,heB,hd⟩
    · have hel : e<d := Nat.div_lt_self (by omega) hq.one_lt
      obtain ⟨⟨a,b⟩,hab,ha,hb,hprime,haB,hnext⟩ := ih e hel (lt_of_not_ge heB) heSq
        (fun p hp h => hpr p hp (h.trans hed))
      have hbd : b∣d := (show b∣e from ⟨a,by rw [mul_comm,hab]⟩).trans hed
      have hqle : q ≤ b.maxPrimeFac := Nat.minFac_le_of_dvd (Nat.prime_maxPrimeFac_of_one_lt hb).two_le
        (Nat.maxPrimeFac_dvd.trans hbd)
      have hmax : (b*q).maxPrimeFac=b.maxPrimeFac := by
        rw [Nat.maxPrimeFac_mul (by omega) hq.ne_zero,hq.maxPrimeFac_eq_self,max_eq_left hqle]
      exact ⟨(a,b*q),by
        change a*(b*q)=d ∧ 1<a ∧ 1 < b*q ∧ (b*q).maxPrimeFac<a.minFac ∧ a≤B ∧ B<a*(b*q).maxPrimeFac
        rw [hmax,←mul_assoc,hab,mul_comm e q,heq]
        exact ⟨rfl,ha,one_lt_mul'' hb hq.one_lt,hprime,haB,hnext⟩⟩

theorem coprime_of_separation {x y : ℕ} (hx : 1<x) (hy : 1<y) (h : y.maxPrimeFac<x.minFac) :
    x.Coprime y := by
  by_contra hn
  obtain ⟨p,hp,hpx,hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hmin := Nat.minFac_le_of_dvd hp.two_le hpx
  have hmax := Nat.le_maxPrimeFac (by omega) hp hpy
  omega

private theorem cut_le {d B a b c e : ℕ} (h₁ : divisorCut d B (a,b)) (h₂ : divisorCut d B (c,e))
    (hord : c.minFac≤a.minFac) : a=c := by
  obtain ⟨hab,ha,hb,hba,haB,hBa⟩ := h₁
  obtain ⟨hce,hc,he,hec,hcB,hBc⟩ := h₂
  have hcop := coprime_of_separation ha he (hec.trans_le hord)
  have had : a∣c*e := hce.symm ▸ ⟨b,hab.symm⟩
  have hac : a∣c := hcop.dvd_of_dvd_mul_right had
  obtain ⟨w,hw⟩ := hac
  have hwb : w*e=b := Nat.eq_of_mul_eq_mul_left (by omega : 0<a) (by
    rw [←mul_assoc,←hw,hce,hab])
  by_contra hn
  have hw' : 1<w := by
    by_contra! hh
    interval_cases w <;> simp_all
  have hp := Nat.prime_maxPrimeFac_of_one_lt hw'
  have hwp : w.maxPrimeFac∣w := Nat.maxPrimeFac_dvd
  have hwc : w∣c := ⟨a,by rw [hw,mul_comm]⟩
  have hh := Nat.minFac_le_of_dvd hp.two_le (hwp.trans hwc)
  have hbmax : b.maxPrimeFac=w.maxPrimeFac := by
    rw [←hwb,Nat.maxPrimeFac_mul (by omega) (by omega),max_eq_left ((le_of_lt hec).trans hh)]
  have hle : a*b.maxPrimeFac≤c := by
    rw [hbmax,hw];exact Nat.mul_le_mul_left a Nat.maxPrimeFac_le
  exact (not_lt_of_ge (hle.trans hcB)) hBa

/-- The splitting of a large squarefree divisor is canonical, so regrouping
the signed Möbius sum by these factors introduces no multiplicity. -/
theorem unique_divisor_cut {d B : ℕ} {t w : ℕ×ℕ} (ht : divisorCut d B t) (hw : divisorCut d B w) : t=w := by
  obtain ⟨a,b⟩ := t
  obtain ⟨c,e⟩ := w
  have hac : a=c := by
    rcases le_total c.minFac a.minFac with hh|hh
    · exact cut_le ht hw hh
    · exact (cut_le hw ht hh).symm
  subst c
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (by have := ht.2.1;exact (by omega : 0<a)) (ht.1.trans hw.1.symm))

end
end KawadaWooley.QuarticKumchev
end
