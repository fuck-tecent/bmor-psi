import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared14
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared15
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared16
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared18
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared19
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared20
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Intervals

section

namespace B33CoherentFirstZero

open Finset B33FinePairFactor B33FineReferenceAverage B33ReferenceAveraging
open B33CoherentFinePair B33UnitFineReference B33FullZeroFrequency
open B33CoherentCommonKappa
open scoped Classical SchwartzMap FourierTransform
noncomputable section

theorem normalizedTrunc_eq_shortWeight (g U u : ℕ) :
    B33ShortZeroSlab.normalizedTrunc g U u=B33MobiusNormalization.shortWeight U g u := by
  simp only [B33ShortZeroSlab.normalizedTrunc,B33MobiusNormalization.shortWeight,Complex.ofReal_div]

theorem coprime_lcm_of_rows {a d e : ℕ} (hd : a.Coprime d) (he : a.Coprime e) :
    a.Coprime (d.lcm e) :=
  (hd.mul_right he).coprime_dvd_right (Nat.lcm_dvd_mul d e)

theorem target_coprime_period_of_rows {q d e a : ℕ}
    (had : a.Coprime (q*d)) (hae : a.Coprime (q*e)) :
    a.Coprime (q*(d.lcm e)) := by
  have haq := had.coprime_dvd_right (dvd_mul_right q d)
  have had₀ := had.coprime_dvd_right (dvd_mul_left d q)
  have hae₀ := hae.coprime_dvd_right (dvd_mul_left e q)
  exact haq.mul_right (coprime_lcm_of_rows had₀ hae₀)

def periodCorner {q d e W : ℕ} (M : ℕ) [NeZero M]
    (leftRef rightRef : Bool) (hqd : q.Coprime d) (hqe : q.Coprime e)
    (hdW : d∣W) (heW : e∣W) (a u v : ℕ) (L R : (ZMod W)ˣ) : ℂ :=
  ∑ p : (ZMod M)ˣ,
    hit (q*d) (cornerTarget leftRef hqd hdW a L) p.val.val u*
      star (hit (q*e) (cornerTarget rightRef hqe heW a R) p.val.val v)

def signedPeriod {q d e W : ℕ} (M : ℕ) [NeZero M]
    (hqd : q.Coprime d) (hqe : q.Coprime e)
    (hdW : d∣W) (heW : e∣W) (a u v : ℕ) (L R : (ZMod W)ˣ) : ℂ :=
  periodCorner M false false hqd hqe hdW heW a u v L R-
    periodCorner M false true hqd hqe hdW heW a u v L R-
    periodCorner M true false hqd hqe hdW heW a u v L R+
    periodCorner M true true hqd hqe hdW heW a u v L R

theorem signedPeriod_expansion {q d e W : ℕ} (M : ℕ) [NeZero M]
    (hqd : q.Coprime d) (hqe : q.Coprime e)
    (hdW : d∣W) (heW : e∣W) (a u v : ℕ) (L R : (ZMod W)ˣ) :
    signedPeriod M hqd hqe hdW heW a u v L R=
      ∑ p : (ZMod M)ˣ,
        (hit (q*d) a p.val.val u-
          hit (q*d) (target hqd a (ZMod.unitsMap hdW L)) p.val.val u)*
        star (hit (q*e) a p.val.val v-
          hit (q*e) (target hqe a (ZMod.unitsMap heW R)) p.val.val v) := by
  unfold signedPeriod periodCorner cornerTarget
  simp only [Bool.false_eq_true,ite_false,ite_true]
  simp_rw [star_sub,mul_sub,sub_mul,Finset.sum_sub_distrib]
  ring

theorem coherent_unit_period {q d e W : ℕ}
    [NeZero d] [NeZero e] [NeZero W] [NeZero (q*d)] [NeZero (q*e)]
    (M : ℕ) [NeZero M] (hqd : q.Coprime d) (hqe : q.Coprime e)
    (hdW : d∣W) (heW : e∣W) (a u v : ℕ)
    (had : a.Coprime (q*d)) (hae : a.Coprime (q*e)) :
    mean (fun L : (ZMod W)ˣ => mean (fun R : (ZMod W)ˣ =>
      signedPeriod M hqd hqe hdW heW a u v L R))=
      ∑ p : (ZMod M)ˣ,unitFine q d a p.val.val u*star (unitFine q e a p.val.val v) := by
  simp only [signedPeriod_expansion,mean_sum]
  apply sum_congr rfl
  intro p _
  exact (unitFine_pair_coherent hdW heW hqd hqe had hae).symm

theorem coherent_complete_period {q d e W a u v : ℕ}
    [NeZero q] [NeZero d] [NeZero e] [NeZero W]
    [NeZero (q*d)] [NeZero (q*e)] [NeZero (d.lcm e)] [NeZero (q*(d.lcm e))]
    (hql : q.Coprime (d.lcm e)) (ha : a.Coprime (q*(d.lcm e)))
    (hdW : d∣W) (heW : e∣W)
    (huq : u.Coprime q) (hud : u.Coprime d) (hve : v.Coprime e) :
    mean (fun L : (ZMod W)ˣ => mean (fun R : (ZMod W)ˣ =>
      signedPeriod (q*(d.lcm e))
        (hql.coprime_dvd_right (Nat.dvd_lcm_left d e))
        (hql.coprime_dvd_right (Nat.dvd_lcm_right d e)) hdW heW a u v L R))=
      commonKernel q (d.gcd e) u v := by
  let M := q*(d.lcm e)
  have hdM : d∣M := (Nat.dvd_lcm_left d e).trans (dvd_mul_left (d.lcm e) q)
  have heM : e∣M := (Nat.dvd_lcm_right d e).trans (dvd_mul_left (d.lcm e) q)
  have had : a.Coprime (q*d) := ha.coprime_dvd_right
    (Nat.mul_dvd_mul_left q (Nat.dvd_lcm_left d e))
  have hae : a.Coprime (q*e) := ha.coprime_dvd_right
    (Nat.mul_dvd_mul_left q (Nat.dvd_lcm_right d e))
  rw [coherent_unit_period _ _ _ _ _ a u v had hae]
  calc
    _ = ∑ p : (ZMod M)ˣ,
        B33CoarseProjection.fine q d a p.val.val (u:ℤ)*
          star (B33CoarseProjection.fine q e a p.val.val (v:ℤ)) := by
      apply sum_congr rfl
      intro p _
      have hp := ZMod.val_coe_unit_coprime p
      rw [unitFine_eq_fine (hp.coprime_dvd_right hdM),
        unitFine_eq_fine (hp.coprime_dvd_right heM)]
    _ = _ := complete_fine_pair_sum hql ha huq hud hve

theorem mean_mul_left {G : Type*} [Fintype G] (c : ℂ) (f : G → ℂ) :
    mean (fun x => c*f x)=c*mean f := by
  unfold mean
  rw [←mul_sum]
  ring

theorem mean_finset_sum {G ι : Type*} [Fintype G]
    (S : Finset ι) (f : G → ι → ℂ) :
    mean (fun x => ∑ i ∈ S,f x i)=∑ i ∈ S,mean (fun x => f x i) := by
  unfold mean
  rw [sum_comm,mul_sum]

theorem coherent_weighted_period {q d e W a : ℕ}
    [NeZero d] [NeZero e] [NeZero W] [NeZero (q*d)] [NeZero (q*e)]
    (M : ℕ) [NeZero M] (hqd : q.Coprime d) (hqe : q.Coprime e)
    (hdW : d∣W) (heW : e∣W) (hdM : d∣M) (heM : e∣M)
    (had : a.Coprime (q*d)) (hae : a.Coprime (q*e))
    (X Z : Finset ℕ) (α β : ℕ → ℂ) :
    mean (fun L : (ZMod W)ˣ => mean (fun R : (ZMod W)ˣ =>
      ∑ u ∈ X,∑ v ∈ Z,α u*star (β v)*signedPeriod M hqd hqe hdW heW a u v L R))=
      ∑ u ∈ X,∑ v ∈ Z,α u*star (β v)*
        (∑ p : (ZMod M)ˣ,B33CoarseProjection.fine q d a p.val.val (u:ℤ)*
          star (B33CoarseProjection.fine q e a p.val.val (v:ℤ))) := by
  simp only [mean_finset_sum,mean_mul_left]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [coherent_unit_period M hqd hqe hdW heW a u v had hae]
  congr 1
  apply sum_congr rfl
  intro p _
  have hp := ZMod.val_coe_unit_coprime p
  rw [unitFine_eq_fine (hp.coprime_dvd_right hdM),
    unitFine_eq_fine (hp.coprime_dvd_right heM)]

theorem coherent_short_pair {q s t v W a : ℕ}
    [NeZero q] [NeZero (s*t)] [NeZero (s*v)] [NeZero W]
    [NeZero (q*(s*t))] [NeZero (q*(s*v))]
    [NeZero ((s*t).lcm (s*v))] [NeZero (q*((s*t).lcm (s*v)))]
    (hql : q.Coprime ((s*t).lcm (s*v)))
    (ha : a.Coprime (q*((s*t).lcm (s*v))))
    (hdW : s*t∣W) (heW : s*v∣W) (hG : (s*t).gcd (s*v)=s)
    (l H g U : ℕ) :
    mean (fun L : (ZMod W)ˣ => mean (fun R : (ZMod W)ˣ =>
      ∑ u ∈ B33DivisorClassVariance.cofactorWindow l H (q*(s*t)),
        ∑ w ∈ B33DivisorClassVariance.cofactorWindow l H (q*(s*v)),
          B33ShortZeroSlab.normalizedTrunc g U u*star (B33ShortZeroSlab.normalizedTrunc g U w)*
            signedPeriod (q*((s*t).lcm (s*v)))
              (hql.coprime_dvd_right (Nat.dvd_lcm_left (s*t) (s*v)))
              (hql.coprime_dvd_right (Nat.dvd_lcm_right (s*t) (s*v))) hdW heW a u w L R))=
      B33ShortZeroSlab.pair l H g U q s t v := by
  have hdM : s*t∣q*((s*t).lcm (s*v)) :=
    (Nat.dvd_lcm_left (s*t) (s*v)).trans (dvd_mul_left ((s*t).lcm (s*v)) q)
  have heM : s*v∣q*((s*t).lcm (s*v)) :=
    (Nat.dvd_lcm_right (s*t) (s*v)).trans (dvd_mul_left ((s*t).lcm (s*v)) q)
  have had : a.Coprime (q*(s*t)) := ha.coprime_dvd_right
    (Nat.mul_dvd_mul_left q (Nat.dvd_lcm_left (s*t) (s*v)))
  have hae : a.Coprime (q*(s*v)) := ha.coprime_dvd_right
    (Nat.mul_dvd_mul_left q (Nat.dvd_lcm_right (s*t) (s*v)))
  rw [coherent_weighted_period _ _ _ hdW heW hdM heM had hae]
  exact B33ShortZeroComplete.complete_weighted_pair hql ha hG l H g U

theorem coherent_zero_coefficient {q d e W a u v : ℕ}
    [NeZero q] [NeZero d] [NeZero e] [NeZero W]
    [NeZero (q*d)] [NeZero (q*e)] [NeZero (d.lcm e)] [NeZero (q*(d.lcm e))]
    (hql : q.Coprime (d.lcm e)) (ha : a.Coprime (q*(d.lcm e)))
    (hdW : d∣W) (heW : e∣W)
    (huq : u.Coprime q) (hud : u.Coprime d) (hve : v.Coprime e) (c : ℂ) :
    mean (fun L : (ZMod W)ˣ => mean (fun R : (ZMod W)ˣ =>
      c*signedPeriod (q*(d.lcm e))
        (hql.coprime_dvd_right (Nat.dvd_lcm_left d e))
        (hql.coprime_dvd_right (Nat.dvd_lcm_right d e)) hdW heW a u v L R))=
      c*commonKernel q (d.gcd e) u v := by
  simp only [mean_mul_left]
  rw [coherent_complete_period hql ha hdW heW huq hud hve]

theorem coherent_window_zero {q d e W a u v : ℕ}
    [NeZero q] [NeZero d] [NeZero e] [NeZero W]
    [NeZero (q*d)] [NeZero (q*e)] [NeZero (d.lcm e)] [NeZero (q*(d.lcm e))]
    (hql : q.Coprime (d.lcm e)) (ha : a.Coprime (q*(d.lcm e)))
    (hdW : d∣W) (heW : e∣W)
    (huq : u.Coprime q) (hud : u.Coprime d) (hve : v.Coprime e)
    (ψ : 𝓢(ℝ,ℂ)) (P : ℝ) (hP : 0 < P) :
    mean (fun L : (ZMod W)ˣ => mean (fun R : (ZMod W)ˣ =>
      B33ProgressionPoisson.frequency (B33WindowDilation.window ψ P hP) ((q*(d.lcm e):ℕ):ℝ) 0*
        signedPeriod (q*(d.lcm e))
          (hql.coprime_dvd_right (Nat.dvd_lcm_left d e))
          (hql.coprime_dvd_right (Nat.dvd_lcm_right d e)) hdW heW a u v L R))=
      ((P/((q*(d.lcm e):ℕ):ℝ):ℝ):ℂ)*(𝓕 ψ) 0*commonKernel q (d.gcd e) u v := by
  rw [coherent_zero_coefficient hql ha hdW heW huq hud hve,
    B33WindowDilation.frequency_window]
  simp only [Int.cast_zero,mul_zero]

end
end B33CoherentFirstZero

end

section

namespace B33ActualCornerZero

open B33CoherentCommonKappa B33CoherentFirstZero B33FirstZeroCount B33ActualRowPhase
open B33FineReferenceAverage
open scoped Classical
noncomputable section

theorem cornerTarget_coprime {q d W a : ℕ} [NeZero (q*d)]
    (useRef : Bool) (hqd : q.Coprime d) (hdW : d∣W)
    (ha : a.Coprime (q*d)) (L : (ZMod W)ˣ) :
    (cornerTarget useRef hqd hdW a L).Coprime (q*d) := by
  cases useRef
  · exact ha
  · exact target_coprime hqd (ha.coprime_dvd_right (dvd_mul_right q d)) _

theorem corner_period_count {q s t v W : ℕ}
    [NeZero (((q*s)*t)*v)]
    (leftRef rightRef : Bool) (hqst : q.Coprime (s*t)) (hqsv : q.Coprime (s*v))
    (hdW : s*t∣W) (heW : s*v∣W) (a u w : ℕ) (L R : (ZMod W)ˣ) :
    periodCorner (((q*s)*t)*v) leftRef rightRef hqst hqsv hdW heW a u w L R=
      unitPairCount (q*s) t v
        (cornerTarget leftRef hqst hdW a L) (cornerTarget rightRef hqsv heW a R) u w := by
  rw [unitPairCount_nat]
  unfold periodCorner
  simp only [Nat.mul_assoc]

theorem actual_corner_zero {q s t v W a : ℕ}
    [NeZero (q*s)] [NeZero v] [NeZero ((q*s)*t)] [NeZero (((q*s)*t)*v)]
    [NeZero (q*(s*t))] [NeZero (q*(s*v))] [NeZero W]
    (leftRef rightRef : Bool) (hqs : q.Coprime s)
    (hqst : q.Coprime (s*t)) (hqsv : q.Coprime (s*v))
    (hc : ((q*s)*t).Coprime v) (hdW : s*t∣W) (heW : s*v∣W) (hsW : s∣W)
    (haqs : a.Coprime (q*s)) (had : a.Coprime (q*(s*t))) (hae : a.Coprime (q*(s*v)))
    (u w : ℕ) (L R : (ZMod W)ˣ) :
    periodCorner (((q*s)*t)*v) leftRef rightRef hqst hqsv hdW heW a u w L R=
      if (w:ZMod (q*s))=
        (kappaRep leftRef rightRef hqs a haqs
          (ZMod.unitsMap hsW L) (ZMod.unitsMap hsW R):ZMod (q*s))*(u:ZMod (q*s)) then
        rowPhase (q*s) t v 0
          (cornerTarget leftRef hqst hdW a L) (cornerTarget rightRef hqsv heW a R) u w else 0 := by
  rw [corner_period_count]
  let κ := kappaRep leftRef rightRef hqs a haqs (ZMod.unitsMap hsW L) (ZMod.unitsMap hsW R)
  have haL : IsUnit
      ((cornerTarget leftRef hqst hdW a L:ℤ):ZMod ((q*s)*t)) := by
    have hcop : (cornerTarget leftRef hqst hdW a L).Coprime ((q*s)*t) := by
      simpa only [Nat.mul_assoc] using cornerTarget_coprime leftRef hqst hdW had L
    have hh := (ZMod.isUnit_iff_coprime _ ((q*s)*t)).2 hcop
    simpa only [Int.cast_natCast] using hh
  have haR : IsUnit
      ((cornerTarget rightRef hqsv heW a R:ℤ):ZMod ((q*s)*v)) := by
    have hcop : (cornerTarget rightRef hqsv heW a R).Coprime ((q*s)*v) := by
      simpa only [Nat.mul_assoc] using cornerTarget_coprime rightRef hqsv heW hae R
    have hh := (ZMod.isUnit_iff_coprime _ ((q*s)*v)).2 hcop
    simpa only [Int.cast_natCast] using hh
  have htarget : ((cornerTarget rightRef hqsv heW a R:ℤ):ZMod (q*s))=
      (κ:ZMod (q*s))*((cornerTarget leftRef hqst hdW a L:ℤ):ZMod (q*s)) := by
    simpa only [κ,Int.cast_natCast] using corner_pair_common_kappa
      leftRef rightRef hqs (dvd_mul_right s t) (dvd_mul_right s v) hdW heW hsW
      hqst hqsv a haqs L R
  simpa only [Int.cast_natCast,κ] using unit_pair_count_zero hc
    (cornerTarget leftRef hqst hdW a L) (cornerTarget rightRef hqsv heW a R) u w κ haL haR htarget

theorem actual_period_is_lcm {q s t v : ℕ} (hs : 0 < s)
    (hG : (s*t).gcd (s*v)=s) : q*((s*t).lcm (s*v))=((q*s)*t)*v := by
  rw [shared_lcm_period hs hG]
  ring

end
end B33ActualCornerZero

end

section

namespace B33ActualCornerData

open Finset B33FrozenData B33CenteredMixed B33OriginalRowGrouping B33OriginalPairGrouping
open B33CoherentCommonKappa B33ActualCornerZero B33ActualCorrOuter B33ActualCorrelation
open B33FineReferenceAverage B33ActualLabelEnvelopes B33RamanujanZeroSum
open scoped Classical
noncomputable section

theorem row_d_pos {n g q d : ℕ} (E : ℕ → Finset ℕ)
    (hE : E q ⊆ Ioc 0 (U n)) (h : rowLam n g E q d≠0) : 0 < d := by
  have hh := (mem_Ioc.mp (hE (rowLam_support E h).1)).1
  by_contra hn
  have hz : d=0 := by omega
  rw [hz,mul_zero] at hh
  omega

theorem row_d_le_U {n g q d : ℕ} (hg : 0 < g) (E : ℕ → Finset ℕ)
    (hE : E q ⊆ Ioc 0 (U n)) (h : rowLam n g E q d≠0) : d ≤ U n := by
  have hh := (mem_Ioc.mp (hE (rowLam_support E h).1)).2
  exact (Nat.le_mul_of_pos_left d hg).trans hh

theorem row_d_ambient {n g q d : ℕ} (hg : 0 < g) (E : ℕ → Finset ℕ)
    (hE : E q ⊆ Ioc 0 (U n)) (h : rowLam n g E q d≠0) : d∣(U n).factorial :=
  Nat.dvd_factorial (row_d_pos E hE h) (row_d_le_U hg E hE h)

def sourceTarget (n g q s : ℕ) (hg : 0 < g) (hq : q ∈ smallPrimes n)
    (E : ℕ → Finset ℕ) (hE : E q ⊆ Ioc 0 (U n))
    (useRef : Bool) (L : (ZMod (U n).factorial)ˣ) (t : ℕ) : ℤ :=
  if h : rowLam n g E q (s*t)≠0 then
    (cornerTarget useRef (rowLam_q_coprime hg hq E hE h)
      (row_d_ambient hg E hE h) (n/g) L:ℤ)
  else 1

theorem sourceTarget_on_row {n g q s t : ℕ} (hg : 0 < g)
    (hq : q ∈ smallPrimes n) (E : ℕ → Finset ℕ) (hE : E q ⊆ Ioc 0 (U n))
    (useRef : Bool) (L : (ZMod (U n).factorial)ˣ) (h : rowLam n g E q (s*t)≠0) :
    sourceTarget n g q s hg hq E hE useRef L t=
      (cornerTarget useRef (rowLam_q_coprime hg hq E hE h)
        (row_d_ambient hg E hE h) (n/g) L:ℤ) := dif_pos h

theorem sourceTarget_unit_divisor {n g q s t r : ℕ} (hg : 0 < g)
    (hq : q ∈ smallPrimes n) (E : ℕ → Finset ℕ) (hE : E q ⊆ Ioc 0 (U n))
    (useRef : Bool) (L : (ZMod (U n).factorial)ˣ) (h : rowLam n g E q (s*t)≠0)
    (hr : r∣q*(s*t)) :
    IsCoprime (r:ℤ) (sourceTarget n g q s hg hq E hE useRef L t) := by
  have hqd := rowLam_q_coprime hg hq E hE h
  have hd := row_d_pos E hE h
  have hqP := (B33FrozenGridReduction.small_specs hq).1
  letI : NeZero (q*(s*t)) := ⟨(Nat.mul_pos hqP.pos hd).ne'⟩
  have ha := rowLam_target_coprime hg (B33FrozenGridReduction.small_specs hq).2.2.2 E hE h
  have hcp := (cornerTarget_coprime useRef hqd (row_d_ambient hg E hE h) ha L).coprime_dvd_right hr
  rw [sourceTarget_on_row hg hq E hE useRef L h]
  apply (ZMod.isUnit_intCast_iff_isCoprime _ r).1
  simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ r).2 hcp

theorem sourceTarget_common_q {n g q s t : ℕ} (hg : 0 < g)
    (hq : q ∈ smallPrimes n) (E : ℕ → Finset ℕ) (hE : E q ⊆ Ioc 0 (U n))
    (useRef : Bool) (L : (ZMod (U n).factorial)ˣ) (h : rowLam n g E q (s*t)≠0) :
    sourceTarget n g q s hg hq E hE useRef L t ≡ (n/g:ℕ) [ZMOD (q:ℤ)] := by
  have hqd := rowLam_q_coprime hg hq E hE h
  have hd := row_d_pos E hE h
  letI : NeZero (q*(s*t)) := ⟨(Nat.mul_pos (B33FrozenGridReduction.small_specs hq).1.pos hd).ne'⟩
  rw [sourceTarget_on_row hg hq E hE useRef L h]
  apply (ZMod.intCast_eq_intCast_iff _ _ q).1
  simpa only [Int.cast_natCast,commonTarget,cornerTarget] using
    commonTarget_mod_q useRef hqd (n/g) (ZMod.unitsMap (row_d_ambient hg E hE h) L)

theorem sourceTarget_compatible {n g q s t v : ℕ} [NeZero (q*s)]
    (hg : 0 < g) (hq : q ∈ smallPrimes n) (E : ℕ → Finset ℕ)
    (hE : E q ⊆ Ioc 0 (U n)) (leftRef rightRef : Bool)
    (L R : (ZMod (U n).factorial)ˣ) (ht : rowLam n g E q (s*t)≠0)
    (hv : rowLam n g E q (s*v)≠0) (hqs : q.Coprime s)
    (haqs : (n/g).Coprime (q*s)) (hsW : s∣(U n).factorial) :
    (sourceTarget n g q s hg hq E hE rightRef R v:ZMod (q*s))=
      (kappaRep leftRef rightRef hqs (n/g) haqs
        (ZMod.unitsMap hsW L) (ZMod.unitsMap hsW R):ZMod (q*s))*
      (sourceTarget n g q s hg hq E hE leftRef L t:ZMod (q*s)) := by
  have hqP := (B33FrozenGridReduction.small_specs hq).1
  letI : NeZero (q*(s*t)) := ⟨(Nat.mul_pos hqP.pos (row_d_pos E hE ht)).ne'⟩
  letI : NeZero (q*(s*v)) := ⟨(Nat.mul_pos hqP.pos (row_d_pos E hE hv)).ne'⟩
  letI : NeZero (U n).factorial := ⟨Nat.factorial_ne_zero _⟩
  rw [sourceTarget_on_row hg hq E hE rightRef R hv,sourceTarget_on_row hg hq E hE leftRef L ht]
  simpa only [Int.cast_natCast] using corner_pair_common_kappa leftRef rightRef hqs
    (dvd_mul_right s t) (dvd_mul_right s v) (row_d_ambient hg E hE ht) (row_d_ambient hg E hE hv)
    hsW (rowLam_q_coprime hg hq E hE ht) (rowLam_q_coprime hg hq E hE hv) (n/g) haqs L R

def emptyData (q s B T H : ℕ) : CorrData q s B T H where
  labels := ∅
  coeff := fun _ => 0
  leftTarget := fun _ => 1
  rightTarget := fun _ => 1
  slope := 1
  commonQ := 1
  support := by simp
  coeff_bound := by simp
  slope_unit := by simp
  row_coprime := by simp
  left_unit := by simp
  right_unit := by simp
  common_q := by simp
  compatible := by simp

def sourceDataNonempty (n g q s B T H : ℕ) (hg : 0 < g) (hs : 0 < s)
    (hq : q ∈ smallPrimes n) (E : ℕ → Finset ℕ) (hE : E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (hbox : activePairs n g q s E D ⊆ boxPairs B T)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ)
    (hne : (activeLabels n g q s E D H).Nonempty) : CorrData q s B T H := by
  let j₀ := hne.choose
  have hj₀ : j₀ ∈ activeLabels n g q s E D H := hne.choose_spec
  have hp₀ := (mem_filter.mp (mem_product.mp hj₀).1).2
  have hleft₀ := (pairLam_rows_nonzero E hp₀).1
  have hqN := (B33FrozenGridReduction.small_specs hq).2.2.2
  have hqs : q.Coprime s := (rowLam_q_coprime hg hq E hE hleft₀).coprime_dvd_right
    (dvd_mul_right s j₀.1.1)
  have haqs : (n/g).Coprime (q*s) := common_coprime_of_row
    (rowLam_target_coprime hg hqN E hE hleft₀) (dvd_mul_right s j₀.1.1)
  have hsW : s∣(U n).factorial := (dvd_mul_right s j₀.1.1).trans (row_d_ambient hg E hE hleft₀)
  letI : NeZero (q*s) := ⟨(Nat.mul_pos (B33FrozenGridReduction.small_specs hq).1.pos hs).ne'⟩
  refine {
    labels := activeLabels n g q s E D H
    coeff := fun _ => 0
    leftTarget := sourceTarget n g q s hg hq E hE leftRef L
    rightTarget := sourceTarget n g q s hg hq E hE rightRef R
    slope := kappaRep leftRef rightRef hqs (n/g) haqs (ZMod.unitsMap hsW L) (ZMod.unitsMap hsW R)
    commonQ := (n/g:ℕ)
    support := ?_
    coeff_bound := ?_
    slope_unit := ?_
    row_coprime := ?_
    left_unit := ?_
    right_unit := ?_
    common_q := ?_
    compatible := ?_ }
  · intro j hj
    obtain ⟨hp,hh⟩ := mem_product.mp hj
    exact mem_product.mpr ⟨hbox hp,hh⟩
  · intro j _
    simp only [norm_zero,zero_le_one]
  · exact kappaRep_isUnit leftRef rightRef hqs (n/g) haqs _ _
  · intro j hj
    exact (activeLabels_valid hg hs hq E hE D hD j hj).2.2
  · intro j hj
    have hp := (mem_filter.mp (mem_product.mp hj).1).2
    have ht := (pairLam_rows_nonzero E hp).1
    exact sourceTarget_unit_divisor hg hq E hE leftRef L ht
      (by rw [Nat.mul_assoc])
  · intro j hj
    have hp := (mem_filter.mp (mem_product.mp hj).1).2
    have hv := (pairLam_rows_nonzero E hp).2
    exact sourceTarget_unit_divisor hg hq E hE rightRef R hv
      ((dvd_mul_left j.1.2 s).trans (dvd_mul_left (s*j.1.2) q))
  · intro j hj
    have hp := (mem_filter.mp (mem_product.mp hj).1).2
    exact sourceTarget_common_q hg hq E hE leftRef L (pairLam_rows_nonzero E hp).1
  · intro j hj
    have hp := (mem_filter.mp (mem_product.mp hj).1).2
    exact sourceTarget_compatible hg hq E hE leftRef rightRef L R
      (pairLam_rows_nonzero E hp).1 (pairLam_rows_nonzero E hp).2 hqs haqs hsW

def sourceData (n g q s B T H : ℕ) (hg : 0 < g) (hs : 0 < s)
    (hq : q ∈ smallPrimes n) (E : ℕ → Finset ℕ) (hE : E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (hbox : activePairs n g q s E D ⊆ boxPairs B T)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ) : CorrData q s B T H :=
  if hne : (activeLabels n g q s E D H).Nonempty then
    sourceDataNonempty n g q s B T H hg hs hq E hE D hD hbox leftRef rightRef L R hne
  else emptyData q s B T H

theorem sourceData_labels (n g q s B T H : ℕ) (hg : 0 < g) (hs : 0 < s)
    (hq : q ∈ smallPrimes n) (E : ℕ → Finset ℕ) (hE : E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (hbox : activePairs n g q s E D ⊆ boxPairs B T)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ) :
    (sourceData n g q s B T H hg hs hq E hE D hD hbox leftRef rightRef L R).labels=
      activeLabels n g q s E D H := by
  unfold sourceData
  split
  · rfl
  · rename_i hn
    exact (not_nonempty_iff_eq_empty.mp hn).symm

theorem sourceData_targets_on_label (n g q s B T H : ℕ) (hg : 0 < g) (hs : 0 < s)
    (hq : q ∈ smallPrimes n) (E : ℕ → Finset ℕ) (hE : E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (hbox : activePairs n g q s E D ⊆ boxPairs B T)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ)
    (j : Label) (hj : j ∈ activeLabels n g q s E D H) :
    (sourceData n g q s B T H hg hs hq E hE D hD hbox leftRef rightRef L R).leftTarget j.1.1=
      sourceTarget n g q s hg hq E hE leftRef L j.1.1 ∧
    (sourceData n g q s B T H hg hs hq E hE D hD hbox leftRef rightRef L R).rightTarget j.1.2=
      sourceTarget n g q s hg hq E hE rightRef R j.1.2 := by
  rw [sourceData,dif_pos (show (activeLabels n g q s E D H).Nonempty from ⟨j,hj⟩)]
  exact ⟨rfl,rfl⟩

def sourceFamily (n g B T H : ℕ) (hg : 0 < g)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ)
    (q s : ℕ) : CorrData q s B T H :=
  if h : q ∈ smallPrimes n ∧ 0 < s ∧ activePairs n g q s E D ⊆ boxPairs B T then
    sourceData n g q s B T H hg h.2.1 h.1 E (hE q) D hD h.2.2 leftRef rightRef L R
  else emptyData q s B T H

theorem sourceFamily_labels (n g B T H : ℕ) (hg : 0 < g)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ)
    (q s : ℕ) (hq : q ∈ smallPrimes n) (hs : 0 < s)
    (hbox : activePairs n g q s E D ⊆ boxPairs B T) :
    (sourceFamily n g B T H hg E hE D hD leftRef rightRef L R q s).labels=
      activeLabels n g q s E D H := by
  rw [sourceFamily,dif_pos ⟨hq,hs,hbox⟩]
  exact sourceData_labels n g q s B T H hg hs hq E (hE q) D hD hbox leftRef rightRef L R

end
end B33ActualCornerData

end

section

namespace B33FrequencyIndependentRows

open Finset B33ActualCorrOuter B33ActualCorrelation B33ActualLabelEnvelopes
open B33ActualCornerData B33OriginalPairGrouping
open scoped Classical
noncomputable section

def rows {q s B T : ℕ} (base : CorrData q s B T 1) : Finset (ℕ×ℕ) :=
  base.labels.image Prod.fst

theorem mem_rows {q s B T : ℕ} (base : CorrData q s B T 1) (p : ℕ×ℕ) :
    p ∈ rows base ↔ (p,1) ∈ base.labels := by
  constructor
  · intro hp
    obtain ⟨j,hj,he⟩ := mem_image.mp hp
    have hg := label_geometry (base.support hj)
    have hh : j.2=1 := by omega
    have heq : j=(p,1) := Prod.ext he hh
    exact heq ▸ hj
  · intro hp
    exact mem_image_of_mem Prod.fst hp

def withCutoff {q s B T : ℕ} (base : CorrData q s B T 1) (H : ℕ) : CorrData q s B T H where
  labels := rows base ×ˢ Ioc 0 H
  coeff := fun _ => 0
  leftTarget := base.leftTarget
  rightTarget := base.rightTarget
  slope := base.slope
  commonQ := base.commonQ
  support := by
    intro j hj
    obtain ⟨hp,hh⟩ := mem_product.mp hj
    have hj₁ := base.support ((mem_rows base j.1).1 hp)
    exact mem_product.mpr ⟨(mem_product.mp hj₁).1,hh⟩
  coeff_bound := by simp
  slope_unit := base.slope_unit
  row_coprime := by
    intro j hj
    exact base.row_coprime (j.1,1) ((mem_rows base j.1).1 (mem_product.mp hj).1)
  left_unit := by
    intro j hj
    exact base.left_unit (j.1,1) ((mem_rows base j.1).1 (mem_product.mp hj).1)
  right_unit := by
    intro j hj
    exact base.right_unit (j.1,1) ((mem_rows base j.1).1 (mem_product.mp hj).1)
  common_q := by
    intro j hj
    exact base.common_q (j.1,1) ((mem_rows base j.1).1 (mem_product.mp hj).1)
  compatible := by
    intro j hj
    exact base.compatible (j.1,1) ((mem_rows base j.1).1 (mem_product.mp hj).1)

theorem withCutoff_targets {q s B T : ℕ} (base : CorrData q s B T 1) (H : ℕ) :
    (withCutoff base H).leftTarget=base.leftTarget ∧
      (withCutoff base H).rightTarget=base.rightTarget ∧
      (withCutoff base H).slope=base.slope := ⟨rfl,rfl,rfl⟩

theorem source_rows (n g B T : ℕ) (hg : 0 < g)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (B33FrozenData.U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (leftRef rightRef : Bool) (L R : (ZMod (B33FrozenData.U n).factorial)ˣ)
    (q s : ℕ) (hq : q ∈ B33CenteredMixed.smallPrimes n) (hs : 0 < s)
    (hbox : activePairs n g q s E D ⊆ B33RamanujanZeroSum.boxPairs B T) :
    rows (sourceFamily n g B T 1 hg E hE D hD leftRef rightRef L R q s)=
      activePairs n g q s E D := by
  ext p
  rw [mem_rows,sourceFamily_labels n g B T 1 hg E hE D hD leftRef rightRef L R q s hq hs hbox]
  simp only [activeLabels,mem_product,mem_Ioc,Nat.lt_one_iff,le_refl,and_self,and_true]

end
end B33FrequencyIndependentRows

end

section

namespace B33ActualFirstPoisson

open Finset B33ActualRowPoint B33ActualCRTArithmetic B33ActualRowPhase
open B33PhysicalPeriodization B33ProgressionPoisson
open scoped Classical SchwartzMap FourierTransform
noncomputable section

theorem prime_window_finite_support (P : ℝ) (hP : 0<P) :
    (Function.support (fun p : ℤ =>
      B33WindowDilation.window B33PositivePrimeWindow.primeWindow P hP (p:ℝ))).Finite := by
  apply (Set.finite_Icc (0:ℤ) ⌈4*P⌉).subset
  intro p hp
  have hn : B33WindowDilation.window B33PositivePrimeWindow.primeWindow P hP (p:ℝ)≠0 := hp
  constructor
  · by_contra h
    have hp₀ : (p:ℝ) ≤ 0 := by exact_mod_cast (show p ≤ 0 by omega)
    exact hn (B33PositivePrimeWindow.scaled_zero_nonpos hP hp₀)
  · by_contra h
    have hp₄ : 4*P ≤ (p:ℝ) := (Int.le_ceil (4*P)).trans
      (by exact_mod_cast (show ⌈4*P⌉ ≤ p by omega))
    apply hn
    rw [B33WindowDilation.window_apply]
    exact B33PositivePrimeWindow.primeWindow_zero
      (Or.inr ((le_div_iff₀ hP).2 hp₄))

theorem progression_indicator (M : ℕ) [NeZero M] (f : ℤ → ℂ)
    (hf : (Function.support f).Finite) (a : ZMod M) :
    (∑' p : ℤ,if (p:ZMod M)=a then f p else 0)=period f M a := by
  have hh := residue_formula M f hf (fun b => if b=a then 1 else 0)
  simpa only [ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] using hh

theorem nat_to_int_prime_window (P : ℝ) (hP : 0<P) (F : ℤ → ℂ) :
    (∑' p : ℕ,B33WindowDilation.window B33PositivePrimeWindow.primeWindow P hP
      (p:ℝ)*F (p:ℤ))=
    ∑' p : ℤ,B33WindowDilation.window B33PositivePrimeWindow.primeWindow P hP
      (p:ℝ)*F p := by
  let f := fun p : ℤ =>
    B33WindowDilation.window B33PositivePrimeWindow.primeWindow P hP (p:ℝ)*F p
  have hs : Summable f := by
    apply summable_of_hasFiniteSupport
    exact (prime_window_finite_support P hP).subset (Function.support_mul_subset_left _ _)
  have hz : (fun k : ℕ => f (-(k+1)))=(fun _ : ℕ => (0:ℂ)) := by
    funext k
    dsimp only [f]
    rw [B33PositivePrimeWindow.scaled_zero_nonpos hP (by
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      linarith),zero_mul]
  have hsNat : Summable (fun k : ℕ => f k) := hs.comp_injective Nat.cast_injective
  have hsNeg : Summable (fun k : ℕ => f (-(k+1))) := by rw [hz]; exact summable_zero
  have hh := tsum_of_nat_of_neg_add_one hsNat hsNeg
  rw [hz,tsum_zero,add_zero] at hh
  simpa only [f,Nat.cast_ofNat,Int.cast_natCast] using hh.symm

theorem actual_first_poisson {m t v : ℕ}
    [NeZero m] [NeZero v] [NeZero (m*t)] [NeZero ((m*t)*v)]
    (hc : (m*t).Coprime v) (a b u w κ : ℤ)
    (hu : IsUnit (u:ZMod (m*t))) (hw : IsUnit (w:ZMod (m*v)))
    (hba : (b:ZMod m)=(κ:ZMod m)*(a:ZMod m))
    (hshared : (w:ZMod m)=(κ:ZMod m)*(u:ZMod m))
    (P : ℝ) (hP : 0<P) :
    (∑' p : ℤ,if p*u ≡ a [ZMOD ((m*t:ℕ):ℤ)] ∧
        p*w ≡ b [ZMOD ((m*v:ℕ):ℤ)] then
      B33WindowDilation.window B33PositivePrimeWindow.primeWindow P hP (p:ℝ) else 0)=
      ∑' h : ℤ,B33ProgressionPoisson.frequency
        (B33WindowDilation.window B33PositivePrimeWindow.primeWindow P hP)
        (((m*t)*v:ℕ):ℝ) h*rowPhase m t v h a b u w := by
  let M := (m*t)*v
  let p₀ := actualPoint hc a b u w
  let f := B33WindowDilation.window B33PositivePrimeWindow.primeWindow P hP
  have hM : (0:ℝ)<M := by exact_mod_cast NeZero.pos ((m*t)*v)
  have hcanonical : (((p₀:ZMod M).val:ℕ):ℤ)=p₀ := by
    simp only [p₀,actualPoint,rowPoint,M,Int.cast_natCast,ZMod.natCast_zmod_val]
  calc
    _ = ∑' p : ℤ,if (p:ZMod M)=(p₀:ZMod M) then f (p:ℝ) else 0 := by
      apply tsum_congr
      intro p
      simp only [actualPoint_progression hc a b u w κ hu hw hba hshared p]
      exact if_congr (ZMod.intCast_eq_intCast_iff p p₀ M).symm rfl rfl
    _ = period (fun p : ℤ => f (p:ℝ)) M (p₀:ZMod M) :=
      progression_indicator M _ (prime_window_finite_support P hP) _
    _ = ∑' k : ℤ,f ((p₀:ℝ)+(M:ℝ)*(k:ℝ)) := by
      unfold period
      apply tsum_congr
      intro k
      have hh := congrArg (fun z : ℤ => (z:ℝ)) hcanonical
      push_cast at hh ⊢
      rw [hh]
    _ = ∑' h : ℤ,frequency f M h*fourier h (↑((p₀:ℝ)/M):UnitAddCircle) :=
      progression_full_sum f p₀ M hM
    _ = _ := by
      apply tsum_congr
      intro h
      have he : rowPhase m t v h a b u w=
          fourier h (↑((p₀:ℝ)/M):UnitAddCircle) := by
        rw [rowPhase,dif_pos hc,if_pos ⟨hu,hw⟩]
        have hden : (m:ℚ)*t*v=(M:ℚ) := by dsimp only [M]; push_cast; ring
        rw [hden,B33ActualCRTPhase.e_fourier]
      simp only [f,M,he]

theorem actual_first_poisson_full {m t v : ℕ}
    [NeZero m] [NeZero v] [NeZero (m*t)] [NeZero ((m*t)*v)]
    (hc : (m*t).Coprime v) (a b u w κ : ℤ)
    (ha : IsUnit (a:ZMod (m*t))) (hb : IsUnit (b:ZMod (m*v)))
    (hba : (b:ZMod m)=(κ:ZMod m)*(a:ZMod m))
    (P : ℝ) (hP : 0<P) :
    (∑' p : ℤ,if p*u ≡ a [ZMOD ((m*t:ℕ):ℤ)] ∧
        p*w ≡ b [ZMOD ((m*v:ℕ):ℤ)] then
      B33WindowDilation.window B33PositivePrimeWindow.primeWindow P hP (p:ℝ) else 0)=
      if (w:ZMod m)=(κ:ZMod m)*(u:ZMod m) then
        ∑' h : ℤ,B33ProgressionPoisson.frequency
          (B33WindowDilation.window B33PositivePrimeWindow.primeWindow P hP)
          (((m*t)*v:ℕ):ℝ) h*rowPhase m t v h a b u w else 0 := by
  by_cases hmask : IsUnit (u:ZMod (m*t)) ∧ IsUnit (w:ZMod (m*v)) ∧
      (w:ZMod m)=(κ:ZMod m)*(u:ZMod m)
  · rw [if_pos hmask.2.2]
    exact actual_first_poisson hc a b u w κ hmask.1 hmask.2.1 hba hmask.2.2 P hP
  · have hn (p : ℤ) : ¬(p*u ≡ a [ZMOD ((m*t:ℕ):ℤ)] ∧
        p*w ≡ b [ZMOD ((m*v:ℕ):ℤ)]) := by
      intro hh
      exact hmask (B33ActualFirstSupport.pair_hits_support p u w a b κ ha hb hba hh.1 hh.2)
    simp only [hn,ite_false,tsum_zero]
    by_cases hshared : (w:ZMod m)=(κ:ZMod m)*(u:ZMod m)
    · rw [if_pos hshared]
      have hunit : ¬(IsUnit (u:ZMod (m*t)) ∧ IsUnit (w:ZMod (m*v))) := by
        intro hh
        exact hmask ⟨hh.1,hh.2,hshared⟩
      simp only [rowPhase,dif_pos hc,if_neg hunit,mul_zero,tsum_zero]
    · rw [if_neg hshared]

end
end B33ActualFirstPoisson

end

section

namespace B33FirstFrequencySplit

open Finset
open scoped Classical
noncomputable section

def core (H : ℕ) : Finset ℤ := Icc (-(H:ℤ)) (H:ℤ)

theorem mem_core (H : ℕ) (h : ℤ) : h ∈ core H ↔ h.natAbs ≤ H := by
  rw [core,mem_Icc,←abs_le,←Int.natCast_natAbs]
  exact_mod_cast (Iff.rfl : h.natAbs ≤ H ↔ h.natAbs ≤ H)

def tail (f : ℤ → ℂ) (H : ℕ) (h : ℤ) : ℂ :=
  if H < h.natAbs then f h else 0

theorem cutoff_split (f : ℤ → ℂ) (hf : Summable f) (H : ℕ) :
    Summable (tail f H) ∧
      (∑' h : ℤ,f h)=(∑ h ∈ core H,f h)+∑' h : ℤ,tail f H h := by
  let g := fun h : ℤ => if h ∈ core H then f h else 0
  have hg : Summable g := by
    apply summable_of_hasFiniteSupport
    apply (core H).finite_toSet.subset
    intro h hh
    by_contra hn
    change h ∉ core H at hn
    exact hh (by dsimp only [g]; rw [if_neg hn])
  have hsub : (fun h : ℤ => f h-g h)=tail f H := by
    funext h
    by_cases hh : h.natAbs ≤ H
    · have hm := (mem_core H h).2 hh
      simp only [g,hm,ite_true,tail,not_lt.mpr hh,ite_false,sub_self]
    · have hm : h ∉ core H := by simpa only [mem_core] using hh
      simp only [g,hm,ite_false,tail,lt_of_not_ge hh,ite_true,sub_zero]
  have ht : Summable (tail f H) := by simpa only [hsub] using hf.sub hg
  refine ⟨ht,?_⟩
  have he : f=(fun h => g h+tail f H h) := by
    funext h
    have hh := congrFun hsub h
    rw [←hh]
    ring
  calc
    _ = (∑' h : ℤ,(g h+tail f H h)) := tsum_congr (congrFun he)
    _ = (∑' h : ℤ,g h)+∑' h : ℤ,tail f H h := hg.tsum_add ht
    _ = _ := by
      rw [tsum_eq_sum (s:=core H) (fun h hh => by dsimp only [g]; rw [if_neg hh])]
      congr 1
      exact sum_congr rfl (fun h hh => by dsimp only [g]; rw [if_pos hh])

theorem cutoff_zero_split (f : ℤ → ℂ) (hf : Summable f) (H : ℕ) :
    (∑' h : ℤ,f h)=f 0+(∑ h ∈ (core H).erase 0,f h)+∑' h : ℤ,tail f H h := by
  rw [(cutoff_split f hf H).2]
  rw [Finset.add_sum_erase (core H) f (by simp [core])]

theorem core_signed_sum (f : ℤ → ℂ) (H : ℕ) :
    (∑ h ∈ core H,f h)=f 0+∑ h ∈ Ioc 0 H,(f (h:ℤ)+f (-(h:ℤ))) := by
  change (∑ h ∈ Icc (-(H:ℤ)) (H:ℤ),f h)=_
  induction H with
  | zero => simp [Finset.Ioc_self]
  | succ H ih =>
    simp only [Nat.cast_succ]
    rw [Finset.sum_Icc_succ_eq_add_endpoints,ih,
      Finset.sum_Ioc_succ_top (Nat.zero_le H)]
    push_cast
    ring

theorem cutoff_signed_split (f : ℤ → ℂ) (hf : Summable f) (H : ℕ) :
    (∑' h : ℤ,f h)=f 0+(∑ h ∈ Ioc 0 H,f (h:ℤ))+
      (∑ h ∈ Ioc 0 H,f (-(h:ℤ)))+∑' h : ℤ,tail f H h := by
  rw [(cutoff_split f hf H).2,core_signed_sum,sum_add_distrib]
  ring

theorem row_frequency_summable {m t v : ℕ} [NeZero ((m*t)*v)]
    (ψ : SchwartzMap ℝ ℂ) (P : ℝ) (hP : 0 < P) (a b u w : ℤ) :
    Summable (fun h : ℤ => B33ProgressionPoisson.frequency
      (B33WindowDilation.window ψ P hP) (((m*t)*v:ℕ):ℝ) h*
        B33ActualRowPhase.rowPhase m t v h a b u w) := by
  by_cases hc : (m*t).Coprime v
  · by_cases hunit : IsUnit (u:ZMod (m*t)) ∧ IsUnit (w:ZMod (m*v))
    · let M := (m*t)*v
      let p₀ := B33ActualRowPoint.actualPoint hc a b u w
      have hM : (0:ℝ) < M := by exact_mod_cast NeZero.pos ((m*t)*v)
      have hs := B33ProgressionPoisson.progression_freq_summable
        (B33WindowDilation.window ψ P hP) p₀ M hM
      apply hs.congr
      intro h
      rw [B33ActualRowPhase.rowPhase,dif_pos hc,if_pos hunit]
      have hden : (m:ℚ)*t*v=(M:ℚ) := by dsimp only [M]; push_cast; ring
      rw [hden,B33ActualCRTPhase.e_fourier]
    · simp only [B33ActualRowPhase.rowPhase,dif_pos hc,if_neg hunit,mul_zero]
      exact summable_zero
  · simp only [B33ActualRowPhase.rowPhase,dif_neg hc,mul_zero]
    exact summable_zero

end
end B33FirstFrequencySplit

end

section

namespace B33NatPairPoisson

open Finset B33ActualFirstPoisson B33FirstZeroCount B33FinePairFactor
open B33WindowDilation B33PositivePrimeWindow B33ActualRowPhase
open scoped Classical SchwartzMap
noncomputable section

def primeRange (P : ℝ) : Finset ℕ := Icc 0 ⌈4*P⌉₊

theorem prime_window_outside {P : ℝ} (hP : 0 < P) {p : ℕ}
    (hp : p ∉ primeRange P) : window primeWindow P hP (p:ℝ)=0 := by
  have hpn : ⌈4*P⌉₊ ≤ p := by
    simp only [primeRange,mem_Icc,Nat.zero_le,true_and,not_le] at hp
    omega
  have hbound : 4*P ≤ (p:ℝ) := (Nat.le_ceil (4*P)).trans (by exact_mod_cast hpn)
  rw [window_apply]
  exact primeWindow_zero (Or.inr ((le_div_iff₀ hP).2 hbound))

theorem finite_window_sum (P : ℝ) (hP : 0 < P) (F : ℕ → ℂ) :
    (∑ p ∈ primeRange P,window primeWindow P hP (p:ℝ)*F p)=
      ∑' p : ℕ,window primeWindow P hP (p:ℝ)*F p := by
  symm
  apply tsum_eq_sum
  intro p hp
  rw [prime_window_outside hP hp,zero_mul]

set_option maxHeartbeats 800000 in

theorem finite_nat_pair_poisson {m t v : ℕ}
    [NeZero m] [NeZero v] [NeZero (m*t)] [NeZero ((m*t)*v)]
    (hc : (m*t).Coprime v) (a b u w : ℕ) (κ : ℤ)
    (ha : IsUnit (a:ZMod (m*t))) (hb : IsUnit (b:ZMod (m*v)))
    (hba : (b:ZMod m)=(κ:ZMod m)*(a:ZMod m))
    (P : ℝ) (hP : 0 < P) :
    (∑ p ∈ primeRange P,window primeWindow P hP (p:ℝ)*
      (hit (m*t) a p u*star (hit (m*v) b p w)))=
      if (w:ZMod m)=(κ:ZMod m)*(u:ZMod m) then
        ∑' h : ℤ,B33ProgressionPoisson.frequency (window primeWindow P hP)
          (((m*t)*v:ℕ):ℝ) h*rowPhase m t v h (a:ℤ) (b:ℤ) (u:ℤ) (w:ℤ) else 0 := by
  rw [finite_window_sum]
  calc
    _ = ∑' p : ℕ,window primeWindow P hP (p:ℝ)*
        (if (p:ℤ)*(u:ℤ) ≡ (a:ℤ) [ZMOD ((m*t:ℕ):ℤ)] ∧
          (p:ℤ)*(w:ℤ) ≡ (b:ℤ) [ZMOD ((m*v:ℕ):ℤ)] then (1:ℂ) else 0) := by
      apply tsum_congr
      intro p
      rw [hit_pair_int]
    _ = ∑' p : ℤ,window primeWindow P hP (p:ℝ)*
        (if p*(u:ℤ) ≡ (a:ℤ) [ZMOD ((m*t:ℕ):ℤ)] ∧
          p*(w:ℤ) ≡ (b:ℤ) [ZMOD ((m*v:ℕ):ℤ)] then (1:ℂ) else 0) := by
      exact nat_to_int_prime_window P hP (fun p : ℤ =>
        if p*(u:ℤ) ≡ (a:ℤ) [ZMOD ((m*t:ℕ):ℤ)] ∧
          p*(w:ℤ) ≡ (b:ℤ) [ZMOD ((m*v:ℕ):ℤ)] then (1:ℂ) else 0)
    _ = ∑' p : ℤ,if p*(u:ℤ) ≡ (a:ℤ) [ZMOD ((m*t:ℕ):ℤ)] ∧
          p*(w:ℤ) ≡ (b:ℤ) [ZMOD ((m*v:ℕ):ℤ)] then
        window primeWindow P hP (p:ℝ) else 0 := by
      apply tsum_congr
      intro p
      split_ifs <;> simp
    _ = _ := by
      simpa only [Int.cast_natCast] using actual_first_poisson_full hc
        (a:ℤ) (b:ℤ) (u:ℤ) (w:ℤ) κ
        (by simpa only [Int.cast_natCast] using ha)
        (by simpa only [Int.cast_natCast] using hb)
        (by simpa only [Int.cast_natCast] using hba) P hP

def rowFrequency (m t v a b u w : ℕ) (P : ℝ) (hP : 0 < P) (h : ℤ) : ℂ :=
  B33ProgressionPoisson.frequency (window primeWindow P hP) (((m*t)*v:ℕ):ℝ) h*
    rowPhase m t v h (a:ℤ) (b:ℤ) (u:ℤ) (w:ℤ)

theorem finite_nat_pair_split {m t v : ℕ}
    [NeZero m] [NeZero v] [NeZero (m*t)] [NeZero ((m*t)*v)]
    (hc : (m*t).Coprime v) (a b u w : ℕ) (κ : ℤ)
    (ha : IsUnit (a:ZMod (m*t))) (hb : IsUnit (b:ZMod (m*v)))
    (hba : (b:ZMod m)=(κ:ZMod m)*(a:ZMod m))
    (P : ℝ) (hP : 0 < P) (H : ℕ) :
    (∑ p ∈ primeRange P,window primeWindow P hP (p:ℝ)*
      (hit (m*t) a p u*star (hit (m*v) b p w)))=
      if (w:ZMod m)=(κ:ZMod m)*(u:ZMod m) then
        rowFrequency m t v a b u w P hP 0+
          (∑ h ∈ Ioc 0 H,rowFrequency m t v a b u w P hP (h:ℤ))+
          (∑ h ∈ Ioc 0 H,rowFrequency m t v a b u w P hP (-(h:ℤ)))+
          ∑' h : ℤ,B33FirstPoissonTail.tailTerm primeWindow P hP (((m*t)*v:ℕ):ℝ) H
            (fun h => rowPhase m t v h (a:ℤ) (b:ℤ) (u:ℤ) (w:ℤ)) h else 0 := by
  rw [finite_nat_pair_poisson hc a b u w κ ha hb hba P hP]
  split_ifs
  · have hs := B33FirstFrequencySplit.row_frequency_summable (m:=m) (t:=t) (v:=v) primeWindow P hP
      (a:ℤ) (b:ℤ) (u:ℤ) (w:ℤ)
    simpa only [rowFrequency,B33FirstFrequencySplit.tail,B33FirstPoissonTail.tailTerm]
      using B33FirstFrequencySplit.cutoff_signed_split _ hs H
  · rfl

end
end B33NatPairPoisson

end

section

namespace B33FiniteCornerSource

open Finset B33FiniteCornerKernel B33FrequencyIndependentRows B33NatPairPoisson
open B33ActualFirstKernel B33ActualTailBudget B33ActualTailN B33ActualSecondCauchy
open B33ActualRowPhase B33ActualFirstPoisson B33FirstFrequencySplit B33FirstPoissonTail
open B33ActualCorrOuter B33ActualCorrelation B33PhysicalCRTCompletion
open B33WindowDilation B33PositivePrimeWindow
open scoped Classical SchwartzMap
noncomputable section

def pairSource (m t v : ℕ) (a b u w : ℤ) (P : ℝ) (hP : 0 < P) : ℂ :=
  ∑ p ∈ primeRange P,window primeWindow P hP (p:ℝ)*
    (if (p:ℤ)*u ≡ a [ZMOD ((m*t:ℕ):ℤ)] ∧
      (p:ℤ)*w ≡ b [ZMOD ((m*v:ℕ):ℤ)] then 1 else 0)

def finiteSource (P : ℝ) (hP : 0 < P) (K : Finset Outer)
    (J : Outer → Finset (ℕ×ℕ)) (U V : Finset ℤ) (A B : Outer → ℕ → ℤ)
    (lam : Outer → (ℕ×ℕ) → ℂ) (α : ℤ → ℂ) : ℂ :=
  ∑ k ∈ K,∑ p ∈ J k,∑ u ∈ U,∑ v ∈ V,
    (lam k p*α u*star (α v))*pairSource (modulus k) p.1 p.2 (A k p.1) (B k p.2) u v P hP

set_option maxHeartbeats 800000 in
theorem pair_source_poisson {m t v : ℕ}
    [NeZero m] [NeZero v] [NeZero (m*t)] [NeZero ((m*t)*v)]
    (hc : (m*t).Coprime v) (a b u w κ : ℤ)
    (ha : IsUnit (a:ZMod (m*t))) (hb : IsUnit (b:ZMod (m*v)))
    (hba : (b:ZMod m)=(κ:ZMod m)*(a:ZMod m)) (P : ℝ) (hP : 0 < P) :
    pairSource m t v a b u w P hP=
      if (w:ZMod m)=(κ:ZMod m)*(u:ZMod m) then
        ∑' h : ℤ,B33ProgressionPoisson.frequency (window primeWindow P hP)
          (((m*t)*v:ℕ):ℝ) h*rowPhase m t v h a b u w else 0 := by
  unfold pairSource
  rw [finite_window_sum]
  calc
    _ = ∑' p : ℤ,window primeWindow P hP (p:ℝ)*
        (if p*u ≡ a [ZMOD ((m*t:ℕ):ℤ)] ∧ p*w ≡ b [ZMOD ((m*v:ℕ):ℤ)] then 1 else 0) := by
      exact nat_to_int_prime_window P hP (fun p : ℤ =>
        if p*u ≡ a [ZMOD ((m*t:ℕ):ℤ)] ∧ p*w ≡ b [ZMOD ((m*v:ℕ):ℤ)] then 1 else 0)
    _ = ∑' p : ℤ,if p*u ≡ a [ZMOD ((m*t:ℕ):ℤ)] ∧ p*w ≡ b [ZMOD ((m*v:ℕ):ℤ)] then
        window primeWindow P hP (p:ℝ) else 0 := by
      apply tsum_congr
      intro p
      split_ifs <;> simp
    _ = _ := actual_first_poisson_full hc a b u w κ ha hb hba P hP

theorem row_units {q s B T : ℕ} (base : CorrData q s B T 1) (p : ℕ×ℕ)
    (hp : p ∈ rows base) :
    IsUnit (base.leftTarget p.1:ZMod ((q*s)*p.1)) ∧
      IsUnit (base.rightTarget p.2:ZMod ((q*s)*p.2)) := by
  have hj := (mem_rows base p).1 hp
  have ha : IsUnit (base.leftTarget p.1:ZMod ((q*s)*p.1)) :=
    (ZMod.isUnit_intCast_iff_isCoprime _ _).2 (base.left_unit (p,1) hj)
  have ham : IsUnit (base.leftTarget p.1:ZMod (q*s)) := ((unit_mul_moduli _ _ _).1 ha).1
  have hbm : IsUnit (base.rightTarget p.2:ZMod (q*s)) := by
    rw [base.compatible (p,1) hj]
    exact base.slope_unit.mul ham
  have hbv : IsUnit (base.rightTarget p.2:ZMod p.2) :=
    (ZMod.isUnit_intCast_iff_isCoprime _ _).2 (base.right_unit (p,1) hj)
  exact ⟨ha,(unit_mul_moduli _ _ _).2 ⟨hbm,hbv⟩⟩

set_option maxHeartbeats 800000 in

theorem full_corner_decomposition {B T : ℕ} (hT : 0 < T)
    (base : ∀ q s : ℕ,CorrData q s B T 1) (K : Finset Outer)
    (hm : ∀ k ∈ K,0 < modulus k) (U V : Finset ℤ)
    (lam : Outer → (ℕ×ℕ) → ℂ) (α : ℤ → ℂ) (P : ℝ) (hP : 0 < P) (H : ℕ) :
    let J := fun k : Outer => rows (base k.1 k.2)
    let A := fun k : Outer => (base k.1 k.2).leftTarget
    let E := fun k : Outer => (base k.1 k.2).rightTarget
    let κ := fun k : Outer => (base k.1 k.2).slope
    finiteSource P hP K J U V A E lam α=
      (∑ z ∈ labelSet K J U V κ,tailCoefficient lam α z*dualRow primeWindow P hP A E z 0)+
      kernelSum false primeWindow P hP lam (fun k => J k ×ˢ Ioc 0 H) A E K U V κ α+
      kernelSum true primeWindow P hP lam (fun k => J k ×ˢ Ioc 0 H) A E K U V κ α+
      ∑ z ∈ labelSet K J U V κ,tailCoefficient lam α z*
        (∑' h : ℤ,tailTerm primeWindow P hP (firstPeriod modulus z) H
          (actualTailPhase modulus A E z) h) := by
  dsimp only
  let J := fun k : Outer => rows (base k.1 k.2)
  let A := fun k : Outer => (base k.1 k.2).leftTarget
  let E := fun k : Outer => (base k.1 k.2).rightTarget
  let κ := fun k : Outer => (base k.1 k.2).slope
  let tailRow (z : TailLabel Outer) :=
    ∑' h : ℤ,tailTerm primeWindow P hP (firstPeriod modulus z) H (actualTailPhase modulus A E z) h
  let rowSplit (z : TailLabel Outer) := dualRow primeWindow P hP A E z 0+
    (∑ h ∈ Ioc 0 H,dualRow primeWindow P hP A E z (h:ℤ))+
    (∑ h ∈ Ioc 0 H,dualRow primeWindow P hP A E z (-(h:ℤ)))+tailRow z
  have hpoint (k : Outer) (hk : k ∈ K) (p : ℕ×ℕ) (hp : p ∈ J k) (u v : ℤ) :
      pairSource (modulus k) p.1 p.2 (A k p.1) (E k p.2) u v P hP=
        if (v:ZMod (modulus k))=(κ k:ZMod (modulus k))*(u:ZMod (modulus k)) then
          rowSplit ((k,(u,v)),p) else 0 := by
    have hj := (mem_rows (base k.1 k.2) p).1 hp
    have hg := B33ActualLabelEnvelopes.label_geometry ((base k.1 k.2).support hj)
    have ht : 0 < p.1 := hT.trans_le hg.1
    have hv : 0 < p.2 := hT.trans_le hg.2.2.1
    letI : NeZero (modulus k) := ⟨(hm k hk).ne'⟩
    letI : NeZero p.2 := ⟨hv.ne'⟩
    letI : NeZero (modulus k*p.1) := ⟨(Nat.mul_pos (hm k hk) ht).ne'⟩
    letI : NeZero ((modulus k*p.1)*p.2) := ⟨(Nat.mul_pos (Nat.mul_pos (hm k hk) ht) hv).ne'⟩
    have hu := row_units (base k.1 k.2) p hp
    rw [pair_source_poisson (m:=modulus k) (t:=p.1) (v:=p.2)
      ((base k.1 k.2).row_coprime (p,1) hj)
      (A k p.1) (E k p.2) u v (κ k) hu.1 hu.2 ((base k.1 k.2).compatible (p,1) hj) P hP]
    split_ifs
    · have hs := row_frequency_summable (m:=modulus k) (t:=p.1) (v:=p.2)
        primeWindow P hP (A k p.1) (E k p.2) u v
      simpa only [rowSplit,tailRow,dualRow,actualTailPhase,firstPeriod,
        B33FirstFrequencySplit.tail,tailTerm,Nat.cast_mul] using cutoff_signed_split _ hs H
    · rfl
  have hsource : finiteSource P hP K J U V A E lam α=
      ∑ z ∈ labelSet K J U V κ,tailCoefficient lam α z*rowSplit z := by
    rw [label_sum_as_source]
    unfold finiteSource
    apply sum_congr rfl
    intro k hk
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    rw [hpoint k hk p hp u v]
    split_ifs <;> simp only [tailCoefficient,mul_zero]
  have hpos := kernel_as_label_sum false primeWindow P hP K J H U V κ A E lam α
  have hneg := kernel_as_label_sum true primeWindow P hP K J H U V κ A E lam α
  simp only [Bool.false_eq_true,ite_false,ite_true] at hpos hneg
  calc
    _ = ∑ z ∈ labelSet K J U V κ,tailCoefficient lam α z*rowSplit z := hsource
    _ = (∑ z ∈ labelSet K J U V κ,tailCoefficient lam α z*dualRow primeWindow P hP A E z 0)+
        (∑ z ∈ labelSet K J U V κ,tailCoefficient lam α z*
          (∑ h ∈ Ioc 0 H,dualRow primeWindow P hP A E z (h:ℤ)))+
        (∑ z ∈ labelSet K J U V κ,tailCoefficient lam α z*
          (∑ h ∈ Ioc 0 H,dualRow primeWindow P hP A E z (-(h:ℤ))))+
        ∑ z ∈ labelSet K J U V κ,tailCoefficient lam α z*tailRow z := by
      simp only [rowSplit,mul_add,sum_add_distrib]
    _ = _ := by rw [←hpos,←hneg]

end
end B33FiniteCornerSource

end

section

namespace B33CoherentSourceWindow

open Finset B33FinePairFactor B33CoherentReference B33CoherentFinePair
open B33CoherentCommonKappa B33UnitFineReference B33CoherentFirstZero B33ReferenceAveraging
open scoped Classical
noncomputable section

def sourceCorner {q d e W : ℕ} (leftRef rightRef : Bool)
    (hqd : q.Coprime d) (hqe : q.Coprime e) (hdW : d∣W) (heW : e∣W)
    (a : ℕ) (P X Z : Finset ℕ) (ψ α β : ℕ → ℂ) (L R : (ZMod W)ˣ) : ℂ :=
  ∑ p ∈ P,∑ u ∈ X,∑ v ∈ Z,(ψ p*α u*star (β v))*
    (hit (q*d) (cornerTarget leftRef hqd hdW a L) p u*
      star (hit (q*e) (cornerTarget rightRef hqe heW a R) p v))

def signedSource {q d e W : ℕ}
    (hqd : q.Coprime d) (hqe : q.Coprime e) (hdW : d∣W) (heW : e∣W)
    (a : ℕ) (P X Z : Finset ℕ) (ψ α β : ℕ → ℂ) (L R : (ZMod W)ˣ) : ℂ :=
  sourceCorner false false hqd hqe hdW heW a P X Z ψ α β L R-
    sourceCorner false true hqd hqe hdW heW a P X Z ψ α β L R-
    sourceCorner true false hqd hqe hdW heW a P X Z ψ α β L R+
    sourceCorner true true hqd hqe hdW heW a P X Z ψ α β L R

theorem signed_source_expansion {q d e W : ℕ}
    (hqd : q.Coprime d) (hqe : q.Coprime e) (hdW : d∣W) (heW : e∣W)
    (a : ℕ) (P X Z : Finset ℕ) (ψ α β : ℕ → ℂ) (L R : (ZMod W)ˣ) :
    signedSource hqd hqe hdW heW a P X Z ψ α β L R=
      ∑ p ∈ P,∑ u ∈ X,∑ v ∈ Z,(ψ p*α u*star (β v))*
        ((hit (q*d) a p u-hit (q*d) (B33FineReferenceAverage.target hqd a (ZMod.unitsMap hdW L)) p u)*
          star (hit (q*e) a p v-hit (q*e) (B33FineReferenceAverage.target hqe a (ZMod.unitsMap heW R)) p v)) := by
  unfold signedSource sourceCorner cornerTarget
  simp only [Bool.false_eq_true,ite_false,ite_true]
  have hdist (a b c d e : ℂ) : e*((a-b)*star (c-d))=
      e*(a*star c)-e*(a*star d)-e*(b*star c)+e*(b*star d) := by
    rw [star_sub]
    ring
  simp only [hdist,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem coherent_weighted_source {q d e W : ℕ}
    [NeZero d] [NeZero e] [NeZero W] [NeZero (q*d)] [NeZero (q*e)]
    (hqd : q.Coprime d) (hqe : q.Coprime e) (hdW : d∣W) (heW : e∣W)
    (a : ℕ) (had : a.Coprime (q*d)) (hae : a.Coprime (q*e))
    (P X Z : Finset ℕ) (ψ α β : ℕ → ℂ) :
    mean (fun L : (ZMod W)ˣ => mean (fun R : (ZMod W)ˣ =>
      signedSource hqd hqe hdW heW a P X Z ψ α β L R))=
      ∑ p ∈ P,∑ u ∈ X,∑ v ∈ Z,(ψ p*α u*star (β v))*
        (unitFine q d a p u*star (unitFine q e a p v)) := by
  simp only [signed_source_expansion,mean_finset_sum,mean_mul_left]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have he := unitFine_pair_coherent (p:=p) (u:=u) (v:=v) hdW heW hqd hqe had hae
  simp only [mean_mul_left] at he
  linear_combination -(ψ p*α u*star (β v))*he

end
end B33CoherentSourceWindow

end

section

namespace B33CofactorCornerWindow

open Finset B33FiniteCornerSource B33CoherentSourceWindow B33CoherentCommonKappa
open B33NatPairPoisson B33WindowDilation B33PositivePrimeWindow B33FinePairFactor
open B33CoherentFirstZero B33ReferenceAveraging
open scoped Classical
noncomputable section

def intImage (X : Finset ℕ) : Finset ℤ := X.image (fun u : ℕ => (u:ℤ))

def cofactorCorner (m t v : ℕ) (a b : ℤ) (P : ℝ) (hP : 0 < P)
    (X Z : Finset ℕ) (α β : ℤ → ℂ) : ℂ :=
  ∑ u ∈ intImage X,∑ w ∈ intImage Z,
    (α u*star (β w))*pairSource m t v a b u w P hP

theorem pairSource_nat (m t v a b u w : ℕ) (P : ℝ) (hP : 0 < P) :
    pairSource m t v (a:ℤ) (b:ℤ) (u:ℤ) (w:ℤ) P hP=
      ∑ p ∈ primeRange P,window primeWindow P hP (p:ℝ)*
        (hit (m*t) a p u*star (hit (m*v) b p w)) := by
  unfold pairSource
  apply sum_congr rfl
  intro p _
  rw [B33FirstZeroCount.hit_pair_int]

theorem cofactor_corner_nat (m t v a b : ℕ) (P : ℝ) (hP : 0 < P)
    (X Z : Finset ℕ) (α β : ℤ → ℂ) :
    cofactorCorner m t v (a:ℤ) (b:ℤ) P hP X Z α β=
      ∑ p ∈ primeRange P,∑ u ∈ X,∑ w ∈ Z,
        (window primeWindow P hP (p:ℝ)*α (u:ℤ)*star (β (w:ℤ)))*
          (hit (m*t) a p u*star (hit (m*v) b p w)) := by
  have hImage (S : Finset ℕ) (F : ℤ → ℂ) :
      ∑ u ∈ intImage S,F u=∑ u ∈ S,F (u:ℤ) := by
    unfold intImage
    rw [sum_image]
    intro a ha b hb hab
    change (a:ℤ)=(b:ℤ) at hab
    exact_mod_cast hab
  unfold cofactorCorner
  rw [hImage]
  simp_rw [hImage,pairSource_nat,mul_sum]
  calc
    _ = ∑ u ∈ X,∑ p ∈ primeRange P,∑ w ∈ Z,
        (α (u:ℤ)*star (β (w:ℤ)))*
          (window primeWindow P hP (p:ℝ)*(hit (m*t) a p u*star (hit (m*v) b p w))) := by
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
    _ = ∑ p ∈ primeRange P,∑ u ∈ X,∑ w ∈ Z,
        (α (u:ℤ)*star (β (w:ℤ)))*
          (window primeWindow P hP (p:ℝ)*(hit (m*t) a p u*star (hit (m*v) b p w))) := by rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro w _
      ring

theorem corner_window_eq {q s t v W : ℕ} (leftRef rightRef : Bool)
    (hqt : q.Coprime (s*t)) (hqv : q.Coprime (s*v))
    (htW : s*t∣W) (hvW : s*v∣W) (a : ℕ) (L R : (ZMod W)ˣ)
    (P : ℝ) (hP : 0 < P) (X Z : Finset ℕ) (α β : ℤ → ℂ) :
    cofactorCorner (q*s) t v (cornerTarget leftRef hqt htW a L:ℤ)
      (cornerTarget rightRef hqv hvW a R:ℤ) P hP X Z α β=
      sourceCorner leftRef rightRef hqt hqv htW hvW a (primeRange P) X Z
        (fun p => window primeWindow P hP (p:ℝ)) (fun u => α (u:ℤ)) (fun w => β (w:ℤ)) L R := by
  simpa only [sourceCorner,Nat.mul_assoc] using
    cofactor_corner_nat (q*s) t v (cornerTarget leftRef hqt htW a L)
      (cornerTarget rightRef hqv hvW a R) P hP X Z α β

theorem coherent_cofactor_window {q s t v W : ℕ}
    [NeZero (s*t)] [NeZero (s*v)] [NeZero W]
    [NeZero (q*(s*t))] [NeZero (q*(s*v))]
    (hqt : q.Coprime (s*t)) (hqv : q.Coprime (s*v))
    (htW : s*t∣W) (hvW : s*v∣W) (a : ℕ)
    (hat : a.Coprime (q*(s*t))) (hav : a.Coprime (q*(s*v)))
    (P : ℝ) (hP : 0 < P) (X Z : Finset ℕ) (α β : ℤ → ℂ) :
    mean (fun L : (ZMod W)ˣ => mean (fun R : (ZMod W)ˣ =>
      cofactorCorner (q*s) t v (cornerTarget false hqt htW a L:ℤ)
          (cornerTarget false hqv hvW a R:ℤ) P hP X Z α β-
        cofactorCorner (q*s) t v (cornerTarget false hqt htW a L:ℤ)
          (cornerTarget true hqv hvW a R:ℤ) P hP X Z α β-
        cofactorCorner (q*s) t v (cornerTarget true hqt htW a L:ℤ)
          (cornerTarget false hqv hvW a R:ℤ) P hP X Z α β+
        cofactorCorner (q*s) t v (cornerTarget true hqt htW a L:ℤ)
          (cornerTarget true hqv hvW a R:ℤ) P hP X Z α β))=
      ∑ p ∈ primeRange P,∑ u ∈ X,∑ w ∈ Z,
        (window primeWindow P hP (p:ℝ)*α (u:ℤ)*star (β (w:ℤ)))*
          (B33UnitFineReference.unitFine q (s*t) a p u*
            star (B33UnitFineReference.unitFine q (s*v) a p w)) := by
  simp only [corner_window_eq]
  exact coherent_weighted_source hqt hqv htW hvW a hat hav (primeRange P) X Z
    (fun p => window primeWindow P hP (p:ℝ)) (fun u => α (u:ℤ)) (fun w => β (w:ℤ))

end
end B33CofactorCornerWindow

end

section

namespace B33ActualKernelBudget

open Finset Filter Real B33ActualCorrelation B33ActualCorrOuter B33ActualFirstKernel
open B33ActualKernelData B33ActualSourceLoss B33UniformDivisorCap B33RHKernelMain
open scoped Classical SchwartzMap FourierTransform
noncomputable section

def cornerKernel (negative : Bool) (ψ : 𝓢(ℝ,ℂ)) (P : ℝ) (hP : 0 < P)
    {B T H : ℕ} (data : ∀ q s : ℕ,CorrData q s B T H)
    (lam : Outer → (ℕ×ℕ) → ℂ) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (U V : Finset ℤ) (α : ℤ → ℂ) : ℂ :=
  kernelSum negative ψ P hP lam (fun k => (data k.1 k.2).labels)
    (fun k => (data k.1 k.2).leftTarget) (fun k => (data k.1 k.2).rightTarget)
    (outerSet Qidx Sidx) U V (fun k => (data k.1 k.2).slope) α

set_option maxHeartbeats 800000 in

theorem signed_kernel_N (ψ : 𝓢(ℝ,ℂ)) :
    ∀ B : ℕ,1 ≤ B → ∀ᶠ N : ℕ in atTop,
      ∀ (Q S T H : ℕ),0 < Q → 0 < S → 0 < T →
      ∀ (Y : ℝ) (hY : 1 ≤ Y) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ),
      Qidx ⊆ Ico Q (2*Q) → (∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) →
      (∀ q ∈ Qidx,q.Prime) → 2*H*(B*T)^2 < Q →
      ∀ (data : ∀ q s : ℕ,CorrData q s B T H) (lam : Outer → (ℕ×ℕ) → ℂ),
      (∀ q ∈ Qidx,∀ s ∈ Sidx q,∀ j ∈ (data q s).labels,‖lam (q,s) j.1‖ ≤ 1) →
      ∀ (U V : Finset ℤ) (α : ℤ → ℂ),
      (∀ u ∈ U,0 ≤ (u:ℝ) ∧ (u:ℝ) ≤ 4*Y) →
      (∀ v ∈ V,0 ≤ (v:ℝ) ∧ (v:ℝ) ≤ 4*Y) →
      (∀ u ∈ U,‖α u‖ ≤ (divisorCap N:ℝ)) →
      (∀ v ∈ V,‖α v‖ ≤ (divisorCap N:ℝ)) →
      ∀ (P R : ℝ) (g : ℕ) (L W : ℝ) (hP : 0 < P),0 ≤ R → 0 < g → g ≤ N →
      1 ≤ L → 0 ≤ W → (S:ℝ)*T ≤ R → (Q:ℝ)*S ≤ Y →
      (N:ℝ)^(59/128-1/4096:ℝ) ≤ P → (Q:ℝ) ≤ (N:ℝ)^(7/16:ℝ) →
      R ≤ (N:ℝ)^(1/16:ℝ)/(g:ℝ) → (N:ℝ)/((g:ℝ)*L) ≤ P*Y →
      W ≤ (N:ℝ)^(1/1024:ℝ) → L ≤ (N:ℝ)^(1/1024:ℝ) →
      (H:ℝ) ≤ W*Q*S*T^2/P →
      (B33MovingBoundaryMass.tau g*(B33RHKernelMain.L N)^2)^4*
        ‖cornerKernel false ψ P hP data lam Qidx Sidx U V α+
          cornerKernel true ψ P hP data lam Qidx Sidx U V α‖^2 ≤
        6*P^2*Y^4/((Q:ℝ)^2*S)*(N:ℝ)^(-1/128:ℝ) := by
  obtain ⟨Cψ,hCψ,hψ⟩ := fourier_uniform_bound ψ
  obtain ⟨C,D,hC,hD,hNg⟩ := B33ActualOriginalBudget.actual_corr_original_N
  intro B hB
  filter_upwards [hNg B hB,eventually_cauchy_normalizations (C:=900*Cψ^2) (by positivity) 0]
    with N hNgN hsource
  intro Q S T H hQ hS hT Y hY Qidx Sidx hQidx hSidx hPrime hsize data lam hlam
    U V α hU hV hαU hαV P R g L W hP hR hg hgN hL hW hST hQS hPmin hQmax hRmax
    hprod hWmax hLmax hHmax
  let β := B33MovingBoundaryMass.tau g*(B33RHKernelMain.L N)^2
  let G := 900*Cψ^2*β^4*(divisorCap N:ℝ)^4
  let corrSum (negative : Bool) : ℝ :=
    ∑ k ∈ outerSet Qidx Sidx,actualCorr (modulus k) (data k.1 k.2).slope
      Y (zero_lt_one.trans_le hY) (data k.1 k.2).labels
      (budgetCoef negative ψ P (slabScale P Q S T) Cψ lam k)
      (data k.1 k.2).leftTarget (data k.1 k.2).rightTarget
  have hG₀ : 0 ≤ G := by dsimp only [G]; positivity
  have hGmax : G ≤ (N:ℝ)^(1/512:ℝ) := by
    simpa only [G,β,pow_zero,mul_one] using hsource g hg hgN
  have hg₁ : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hCorr (negative : Bool) : G*corrSum negative ≤
      3*(Y^2*(T:ℝ)^4*S)*(N:ℝ)^(-1/128:ℝ) := by
    let kd := kernelData negative ψ hP hCψ hQ hS hT hψ Qidx Sidx hQidx hSidx data lam hlam
    have hb := hNgN Q S T H hQ hS hT Y hY Qidx Sidx hQidx hSidx hPrime hsize
      kd P R (g:ℝ) L W G hP hR hg₁ hL hW hG₀ hST hQS hPmin hQmax hRmax hprod
      hWmax hLmax hHmax hGmax
    have he : corrSum negative=
        ∑ q ∈ Qidx,∑ s ∈ Sidx q,(kd q s).value Y (zero_lt_one.trans_le hY) := by
      dsimp only [corrSum]
      rw [sum_outerSet]
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro s hs
      exact (kernel_data_value negative ψ hP hCψ hQ hS hT hψ Qidx Sidx hQidx hSidx
        data lam hlam Y (zero_lt_one.trans_le hY) q hq s hs).symm
    rw [he]
    exact hb
  have hk := kernel_signed_cauchy ψ hQ hS hT hP hCψ hY
    (Nat.cast_nonneg (divisorCap N)) hQS (outerSet Qidx Sidx)
    (outerSet_subset Qidx Sidx hQidx hSidx) U V hU hV
    (fun k => (data k.1 k.2).slope) (fun k => (data k.1 k.2).labels) lam
    (fun k => (data k.1 k.2).leftTarget) (fun k => (data k.1 k.2).rightTarget)
    α hαU hαV
  have hcpos : budgetCoef false ψ P (slabScale P Q S T) Cψ lam=
      kernelCoef false ψ P (slabScale P Q S T) Cψ lam := rfl
  have hcneg : budgetCoef true ψ P (slabScale P Q S T) Cψ lam=
      fun k j => star (kernelCoef true ψ P (slabScale P Q S T) Cψ lam k j) := rfl
  have hk' : ‖cornerKernel false ψ P hP data lam Qidx Sidx U V α+
      cornerKernel true ψ P hP data lam Qidx Sidx U V α‖^2 ≤
        900*(slabScale P Q S T*Cψ)^2*(divisorCap N:ℝ)^4*Y^2*
          (corrSum false+corrSum true) := by
    simpa only [cornerKernel,corrSum,hcpos,hcneg,sum_add_distrib] using hk
  have hQreal : (Q:ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hSreal : (S:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hTreal : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  calc
    _ ≤ β^4*(900*(slabScale P Q S T*Cψ)^2*(divisorCap N:ℝ)^4*Y^2*
        (corrSum false+corrSum true)) := mul_le_mul_of_nonneg_left hk' (by positivity)
    _ = (slabScale P Q S T)^2*Y^2*(G*corrSum false+G*corrSum true) := by dsimp only [G]; ring
    _ ≤ (slabScale P Q S T)^2*Y^2*
        (6*(Y^2*(T:ℝ)^4*S)*(N:ℝ)^(-1/128:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hCorr false,hCorr true]
    _ = _ := by unfold slabScale; field_simp <;> ring

end
end B33ActualKernelBudget

end

section

namespace B33ActualKernelCutoff

open Finset Filter Real B33ActualKernelBudget B33ActualCutoff B33ActualCorrOuter
open B33ActualFirstKernel B33UniformDivisorCap
open scoped Classical SchwartzMap
noncomputable section

theorem signed_kernel_actual_cutoff (ψ : 𝓢(ℝ,ℂ)) (B k : ℕ) (hB : 1 ≤ B) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (Q S T : ℕ),0 < Q → 0 < S → 0 < T →
      ∀ (Y P R : ℝ) (g : ℕ) (hY : 1 ≤ Y) (hP : 0 < P),0 ≤ R → 0 < g → g ≤ N →
      (S:ℝ)*T ≤ R → (Q:ℝ)*S ≤ Y →
      (N:ℝ)^(59/128-1/4096:ℝ) ≤ P → (Q:ℝ) ≤ (N:ℝ)^(7/16:ℝ) →
      R ≤ (N:ℝ)^(1/16:ℝ)/(g:ℝ) →
      (N:ℝ)/((g:ℝ)*(B33RHKernelMain.L N)^k) ≤ P*Y →
      ∀ (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ),
      Qidx ⊆ Ico Q (2*Q) → (∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) →
      (∀ q ∈ Qidx,q.Prime) →
      ∀ (data : ∀ q s : ℕ,CorrData q s B T (cutoff N Q S B T P))
        (lam : Outer → (ℕ×ℕ) → ℂ),
      (∀ q ∈ Qidx,∀ s ∈ Sidx q,∀ j ∈ (data q s).labels,‖lam (q,s) j.1‖ ≤ 1) →
      ∀ (U V : Finset ℤ) (α : ℤ → ℂ),
      (∀ u ∈ U,0 ≤ (u:ℝ) ∧ (u:ℝ) ≤ 4*Y) →
      (∀ v ∈ V,0 ≤ (v:ℝ) ∧ (v:ℝ) ≤ 4*Y) →
      (∀ u ∈ U,‖α u‖ ≤ (divisorCap N:ℝ)) →
      (∀ v ∈ V,‖α v‖ ≤ (divisorCap N:ℝ)) →
      (B33MovingBoundaryMass.tau g*(B33RHKernelMain.L N)^2)^4*
        ‖cornerKernel false ψ P hP data lam Qidx Sidx U V α+
          cornerKernel true ψ P hP data lam Qidx Sidx U V α‖^2 ≤
        6*P^2*Y^4/((Q:ℝ)^2*S)*(N:ℝ)^(-1/128:ℝ) := by
  have hlog := B33LogPower.eventually_log_le_rpow k
    (s:=1/1024) (c:=1) (by norm_num) (by norm_num)
  filter_upwards [signed_kernel_N ψ B hB,eventually_cutoff_valid B hB,hlog]
    with N hKernel hCut hLog
  intro Q S T hQ hS hT Y P R g hY hP hR hg hgN hST hQS hPmin hQmax hRmax hprod
    Qidx Sidx hQidx hSidx hPrime data lam hlam U V α hU hV hαU hαV
  have hg₁ : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hL₁ : 1 ≤ (B33RHKernelMain.L N)^k := by
    apply one_le_pow₀
    unfold B33RHKernelMain.L
    linarith [Real.log_natCast_nonneg N]
  have hsize := hCut.2.2.2 Q S T P R (g:ℝ) hQ hS hg₁ hST hRmax hPmin
  exact hKernel Q S T (cutoff N Q S B T P) hQ hS hT Y hY Qidx Sidx
    hQidx hSidx hPrime hsize data lam hlam U V α hU hV hαU hαV
    P R g ((B33RHKernelMain.L N)^k) (budgetWidth N B) hP hR hg hgN hL₁ hCut.2.1
    hST hQS hPmin hQmax hRmax hprod hCut.2.2.1
    (by simpa only [one_mul] using hLog) (cutoff_bound N Q S B T hP)

end
end B33ActualKernelCutoff

end

section

namespace B33OriginalCofactorSupport

open Finset B33FrozenData B33FineAtCommonRectangle B33MobiusNormalization
open B33UniformDivisorCap B33MovingBoundaryMass
open scoped Classical
noncomputable section

def intCofactorBox (n g H j k : ℕ) : Finset ℤ :=
  (cofactorBox n g H j k).image (fun u : ℕ => (u:ℤ))

def sourceAlpha (n g : ℕ) (u : ℤ) : ℂ := shortWeight (U n) g u.toNat

theorem B3_le_n {n : ℕ} (hn : 1 ≤ n) : B3 n ≤ n := by
  unfold B3
  exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))

theorem cofactor_box_bounds {n g H j k u : ℕ} (hn : 1 ≤ n)
    (hu : u ∈ cofactorBox n g H j k) : 0 < u ∧ u ≤ n := by
  have hi := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hu).1).1
  exact ⟨(Nat.zero_le _).trans_lt hi.1,
    (hi.2.trans (Nat.div_le_self _ _)).trans (B3_le_n hn)⟩

theorem cofactor_box_weight_cap {n g H j k u : ℕ} (hn : 1 ≤ n) (hg : 0 < g)
    (hu : u ∈ cofactorBox n g H j k) :
    ‖shortWeight (U n) g u‖ ≤ (divisorCap n:ℝ) := by
  have hb := cofactor_box_bounds hn hu
  have ht : tau u ≤ (divisorCap n:ℝ) := by
    unfold tau
    exact_mod_cast divisor_le_cap hb.1 hb.2
  exact (shortWeight_norm hg hb.1).trans ht

theorem sourceAlpha_cap {n g H j k : ℕ} (hn : 1 ≤ n) (hg : 0 < g)
    (u : ℤ) (hu : u ∈ intCofactorBox n g H j k) :
    ‖sourceAlpha n g u‖ ≤ (divisorCap n:ℝ) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  simpa only [sourceAlpha,Int.toNat_natCast] using cofactor_box_weight_cap hn hg hv

theorem sourceAlpha_restore (n g u : ℕ) :
    sourceAlpha n g (u:ℤ)=shortWeight (U n) g u := by
  simp only [sourceAlpha,Int.toNat_natCast]

theorem cofactor_box_dyadic {n g H j k u : ℕ}
    (hu : u ∈ cofactorBox n g H j k) : g*u < 2*(2^j) := by
  have hj := (mem_filter.mp (mem_filter.mp hu).1).2
  have hh := Nat.lt_log2_self (n:=g*u)
  rw [hj,pow_succ,Nat.mul_comm (2^j) 2] at hh
  exact hh

theorem int_cofactor_container {n g H j k : ℕ} (hg : 0 < g) {Y : ℝ}
    (hY : 0 ≤ Y) (hscale : ((2^j:ℕ):ℝ) ≤ (g:ℝ)*Y)
    (u : ℤ) (hu : u ∈ intCofactorBox n g H j k) :
    0 ≤ (u:ℝ) ∧ (u:ℝ) ≤ 4*Y := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  have hgv : (g:ℝ)*(v:ℝ) < 2*((2^j:ℕ):ℝ) := by
    exact_mod_cast cofactor_box_dyadic hv
  have hgR : (0:ℝ) < g := by exact_mod_cast hg
  constructor
  · exact_mod_cast Nat.zero_le v
  · have hmul : (g:ℝ)*(v:ℝ) ≤ (g:ℝ)*(2*Y) := by nlinarith only [hgv,hscale]
    have hvY : (v:ℝ) ≤ 2*Y := (mul_le_mul_iff_right₀ hgR).1 hmul
    simpa only [Int.cast_natCast] using hvY.trans (by linarith only [hY])

theorem common_divisor_bounds {n g : ℕ} (hg : g ∈ n.divisors) :
    0 < g ∧ g ≤ n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  exact ⟨Nat.pos_of_mem_divisors hg,Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hg)⟩

end
end B33OriginalCofactorSupport

end

section

namespace B33OriginalBoxGeometry

open Finset B33RamanujanZeroSum B33ActualLabelEnvelopes
open scoped Classical
noncomputable section

def shortScale (R S : ℕ) : ℕ := max 1 (R/(2*S))

theorem shortScale_pos (R S : ℕ) : 0 < shortScale R S :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem cofactor_in_box {R S s d t : ℕ}
    (hS : 0 < S) (hs : s ∈ Ico S (2*S)) (hd : d ∈ Ico R (2*R))
    (ht : 0 < t) (hdt : s*t=d) :
    t ∈ Ico (shortScale R S) (8*shortScale R S) := by
  have hsB := mem_Ico.mp hs
  have hdB := mem_Ico.mp hd
  have hfloor : R/(2*S) ≤ t := by
    apply Nat.div_le_of_le_mul
    nlinarith only [hdB.1,hdt,mul_le_mul_of_nonneg_right hsB.2.le (Nat.zero_le t)]
  have hleft : shortScale R S ≤ t := max_le ht hfloor
  have hEuclid : R < (2*S)*(R/(2*S)+1) := Nat.lt_mul_div_succ R (by positivity)
  have hSprod : S*t < 2*R := by
    have hh := Nat.mul_le_mul_right t hsB.1
    omega
  have hnext : R/(2*S)+1 ≤ 2*shortScale R S := by
    have h₁ : 1 ≤ shortScale R S := le_max_left _ _
    have h₂ : R/(2*S) ≤ shortScale R S := le_max_right _ _
    omega
  have hright : t < 8*shortScale R S := by
    have hbound : S*t < S*(8*shortScale R S) := by
      nlinarith only [hSprod,hEuclid,mul_le_mul_of_nonneg_left hnext (Nat.zero_le (4*S))]
    exact (Nat.mul_lt_mul_left hS).1 hbound
  exact mem_Ico.mpr ⟨hleft,hright⟩

theorem shortScale_budget {R S s d t V : ℕ}
    (hS : 0 < S) (hs : s ∈ Ico S (2*S)) (hd : d ∈ Ico R (2*R))
    (ht : 0 < t) (hdt : s*t=d) (hdV : d ≤ V) :
    S*shortScale R S ≤ V := by
  by_cases hfloor : R/(2*S) ≤ 1
  · have hT : shortScale R S=1 := max_eq_left hfloor
    rw [hT,mul_one]
    exact (mem_Ico.mp hs).1.trans
      ((Nat.le_mul_of_pos_right s ht).trans (hdt.le.trans hdV))
  · have hT : shortScale R S=R/(2*S) := max_eq_right (by omega)
    rw [hT]
    have hh := Nat.div_mul_le_self R (2*S)
    have hRV : R ≤ V := (mem_Ico.mp hd).1.trans hdV
    nlinarith

theorem primitive_pair_in_box {R S s d e t v : ℕ}
    (hS : 0 < S) (hs : s ∈ Ico S (2*S))
    (hd : d ∈ Ico R (2*R)) (he : e ∈ Ico R (2*R))
    (ht : 0 < t) (hv : 0 < v) (hdt : s*t=d) (hev : s*v=e) :
    (t,v) ∈ boxPairs 8 (shortScale R S) :=
  mem_product.mpr ⟨cofactor_in_box hS hs hd ht hdt,cofactor_in_box hS hs he hv hev⟩

end
end B33OriginalBoxGeometry

end

section

namespace B33OriginalNonzeroN

open Finset Filter Real B33ActualKernelCutoff B33ActualKernelBudget B33ActualCutoff
open B33ActualCornerData B33FrequencyIndependentRows B33ActualCorrOuter B33ActualFirstKernel
open B33OriginalPairGrouping B33OriginalCofactorSupport B33OriginalBoxGeometry B33OriginalRowGrouping
open B33FrozenData B33CenteredMixed
open scoped Classical SchwartzMap
noncomputable section

def originalData (n g R S H : ℕ) (hg : 0 < g)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (leftRef rightRef : Bool) (L Rref : (ZMod (U n).factorial)ˣ) (q s : ℕ) :
    CorrData q s 8 (shortScale R S) H :=
  withCutoff (sourceFamily n g 8 (shortScale R S) 1 hg E hE D hD
    leftRef rightRef L Rref q s) H

theorem actual_pair_box {n g q s R S : ℕ} (hR : 0 < R) (hS : 0 < S)
    (E : ℕ → Finset ℕ) (D : Finset ℕ) (hD : D ⊆ Ico R (2*R))
    (hs : s ∈ Ico S (2*S)) :
    activePairs n g q s E D ⊆ B33RamanujanZeroSum.boxPairs 8 (shortScale R S) := by
  intro p hp
  have hr := (mem_filter.mp (mem_filter.mp hp).1).2
  have hd := hD hr.1
  have he := hD hr.2.1
  have ht : 0 < p.1 := by
    by_contra hn
    have hz : p.1=0 := by omega
    have hh := (mem_Ico.mp hd).1
    rw [hz,mul_zero] at hh
    omega
  have hv : 0 < p.2 := by
    by_contra hn
    have hz : p.2=0 := by omega
    have hh := (mem_Ico.mp he).1
    rw [hz,mul_zero] at hh
    omega
  exact primitive_pair_in_box hS hs hd he ht hv rfl rfl

theorem original_nonzero_N (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (Q S R G j c : ℕ) (hQ : 0 < Q) (hS : 0 < S) (hR : 0 < R),
      ∀ (g : ℕ) (hgd : g ∈ n.divisors),
      ∀ (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
        (D : Finset ℕ) (hDbox : D ⊆ Ico R (2*R)),
      ∀ (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ),Qidx ⊆ smallPrimes n →
      Qidx ⊆ Ico Q (2*Q) → (∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) →
      ∀ (Y P Rbudget : ℝ) (hY : 1 ≤ Y) (hP : 0 < P),0 ≤ Rbudget →
      ((2^j:ℕ):ℝ) ≤ (g:ℝ)*Y → (S:ℝ)*(shortScale R S) ≤ Rbudget → (Q:ℝ)*S ≤ Y →
      (n:ℝ)^(59/128-1/4096:ℝ) ≤ P → (Q:ℝ) ≤ (n:ℝ)^(7/16:ℝ) →
      Rbudget ≤ (n:ℝ)^(1/16:ℝ)/(g:ℝ) →
      (n:ℝ)/((g:ℝ)*(B33RHKernelMain.L n)^k) ≤ P*Y →
      ∀ (leftRef rightRef : Bool) (L Rref : (ZMod (U n).factorial)ˣ),
      let hg := (common_divisor_bounds hgd).1
      let hD : ∀ d ∈ D,0 < d := fun d hd => hR.trans_le (mem_Ico.mp (hDbox hd)).1
      let H := cutoff n Q S 8 (shortScale R S) P
      let data := originalData n g R S H hg E hE D hD leftRef rightRef L Rref
      let X := intCofactorBox n g G j c
      (B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2)^4*
        ‖cornerKernel false B33PositivePrimeWindow.primeWindow P hP data (pairLam n g E)
            Qidx Sidx X X (sourceAlpha n g)+
          cornerKernel true B33PositivePrimeWindow.primeWindow P hP data (pairLam n g E)
            Qidx Sidx X X (sourceAlpha n g)‖^2 ≤
        6*P^2*Y^4/((Q:ℝ)^2*S)*(n:ℝ)^(-1/128:ℝ) ∧
      (∀ q ∈ Qidx,∀ s ∈ Sidx q,(data q s).labels=activeLabels n g q s E D H) := by
  filter_upwards [signed_kernel_actual_cutoff B33PositivePrimeWindow.primeWindow 8 k (by decide),
    eventually_ge_atTop (1:ℕ)] with n hKernel hn
  intro Q S R G j c hQ hS hR g hgd E hE D hDbox Qidx Sidx hQsmall hQidx hSidx
    Y P Rbudget hY hP hRbudget hscale hST hQS hPmin hQmax hRmax hprod leftRef rightRef L Rref
  dsimp only
  let hg := (common_divisor_bounds hgd).1
  let hD : ∀ d ∈ D,0 < d := fun d hd => hR.trans_le (mem_Ico.mp (hDbox hd)).1
  let H := cutoff n Q S 8 (shortScale R S) P
  let data := originalData n g R S H hg E hE D hD leftRef rightRef L Rref
  let X := intCofactorBox n g G j c
  have hlabels (q : ℕ) (hq : q ∈ Qidx) (s : ℕ) (hs : s ∈ Sidx q) :
      (data q s).labels=activeLabels n g q s E D H := by
    dsimp only [data,originalData,withCutoff]
    rw [source_rows n g 8 (shortScale R S) hg E hE D hD leftRef rightRef L Rref
      q s (hQsmall hq) (hS.trans_le (mem_Ico.mp (hSidx q hq hs)).1)
      (actual_pair_box hR hS E D hDbox (hSidx q hq hs))]
    rfl
  refine ⟨?_,hlabels⟩
  exact hKernel Q S (shortScale R S) hQ hS (shortScale_pos R S)
    Y P Rbudget g hY hP hRbudget hg (common_divisor_bounds hgd).2
    hST hQS hPmin hQmax hRmax hprod Qidx Sidx hQidx hSidx
    (fun q hq => (B33FrozenGridReduction.small_specs (hQsmall hq)).1) data (pairLam n g E)
    (fun q hq s hs z hz => pairLam_norm_le n g E (q,s) z.1)
    X X (sourceAlpha n g)
    (int_cofactor_container hg (zero_le_one.trans hY) hscale)
    (int_cofactor_container hg (zero_le_one.trans hY) hscale)
    (sourceAlpha_cap hn hg) (sourceAlpha_cap hn hg)

end
end B33OriginalNonzeroN

end

section

namespace B33OriginalFineSquare

open Finset B33OriginalRowGrouping B33OriginalPairGrouping B33FirstCauchyFine
open B33MobiusNormalization B33UnitFineReference
open scoped Classical
noncomputable section

def cofactorPair (X : Finset ℕ) (g V q a p d e : ℕ) : ℂ :=
  ∑ u ∈ X,∑ w ∈ X,
    (shortWeight V g u*star (shortWeight V g w))*
      unitFine q d a p u*star (unitFine q e a p w)

theorem fine_row_square (D X : Finset ℕ) (g V q a p : ℕ) (lam : ℕ → ℂ) :
    ((‖fineRow D X g V (fun _ => a) (fun _ d => lam d) (q,p)‖^2:ℝ):ℂ)=
      ∑ d ∈ D,∑ e ∈ D,lam d*star (lam e)*cofactorPair X g V q a p d e := by
  have hn : ((‖fineRow D X g V (fun _ => a) (fun _ d => lam d) (q,p)‖^2:ℝ):ℂ)=
      fineRow D X g V (fun _ => a) (fun _ d => lam d) (q,p)*
        star (fineRow D X g V (fun _ => a) (fun _ d => lam d) (q,p)) :=
    by simpa only [Complex.ofReal_pow,starRingEnd_apply] using (Complex.mul_conj'
      (fineRow D X g V (fun _ => a) (fun _ d => lam d) (q,p))).symm
  rw [hn]
  unfold fineRow cofactorPair
  simp only [star_sum,star_mul]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro w _
  ring

theorem fine_square_by_gcd (n g q p V : ℕ) (E : ℕ → Finset ℕ)
    (D X : Finset ℕ) (hD : ∀ d ∈ D,0 < d) :
    ((‖fineRow D X g V (fun _ => n/g) (rowLam n g E) (q,p)‖^2:ℝ):ℂ)=
      ∑ s ∈ (D ×ˢ D).image (fun z => z.1.gcd z.2),
        ∑ z ∈ activePairs n g q s E D,
          pairLam n g E (q,s) z*cofactorPair X g V q (n/g) p (s*z.1) (s*z.2) := by
  have he := fine_row_square D X g V q (n/g) p (rowLam n g E q)
  change ((‖fineRow D X g V (fun _ => n/g) (rowLam n g E) (q,p)‖^2:ℝ):ℂ)=_ at he
  rw [he,pair_sum_by_gcd n g q E D hD]
  apply sum_congr rfl
  intro s _
  exact activePairs_sum n g q s E D _

theorem weighted_square_by_gcd (n g q V : ℕ) (E : ℕ → Finset ℕ)
    (D X P : Finset ℕ) (hD : ∀ d ∈ D,0 < d) (ψ : ℕ → ℂ) :
    (∑ p ∈ P,ψ p*((‖fineRow D X g V (fun _ => n/g) (rowLam n g E) (q,p)‖^2:ℝ):ℂ))=
      ∑ s ∈ (D ×ˢ D).image (fun z => z.1.gcd z.2),
        ∑ z ∈ activePairs n g q s E D,pairLam n g E (q,s) z*
          (∑ p ∈ P,ψ p*cofactorPair X g V q (n/g) p (s*z.1) (s*z.2)) := by
  simp_rw [fine_square_by_gcd n g q _ V E D X hD,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro p _
  ring

end
end B33OriginalFineSquare

end
