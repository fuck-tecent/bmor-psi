import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part040
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part063
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part061
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part041
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part007

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzScalarPrimeInputs
open scoped Classical BigOperators

noncomputable def clipWidth (W z : ℝ) := max 0 (min W z)

theorem mem_cutoff_clipped {r s W H : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hW : 0<W) (hH : 0<H)
    (z : ℝ×ℝ) (a : GI) :
    a∈cutoffPoints ht hn 0 0 hW hH z.1 z.2 ↔
      (0<σ r a ∧ σ r a≤clipWidth W z.1) ∧
      (0<σ s a ∧ σ s a≤clipWidth H z.2) := by
  rw [cutoffPoints,Finset.mem_filter,mem_cellPoints,inCell]
  simp only [zero_add]
  constructor
  · rintro ⟨⟨har,hrW,has,hsH⟩,hrz,hsz⟩
    exact ⟨⟨har,(le_min hrW hrz).trans (le_max_right _ _)⟩,
      ⟨has,(le_min hsH hsz).trans (le_max_right _ _)⟩⟩
  · rintro ⟨⟨har,hr⟩,⟨has,hs⟩⟩
    have hr' : σ r a≤min W z.1 :=
      (le_max_iff.mp hr).resolve_left (not_le.mpr har)
    have hs' : σ s a≤min H z.2 :=
      (le_max_iff.mp hs).resolve_left (not_le.mpr has)
    exact ⟨⟨har,hr'.trans (min_le_left _ _),has,hs'.trans (min_le_left _ _)⟩,
      hr'.trans (min_le_right _ _),hs'.trans (min_le_right _ _)⟩

theorem cutoff_principal_norm_le {r s W H : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hW : 0<W) (hH : 0<H)
    (z : ℝ×ℝ) {a : GI} (ha : a∈cutoffPoints ht hn 0 0 hW hH z.1 z.2) :
    normI (prin a)≤clippedArea W H z := by
  obtain ⟨⟨har,hr⟩,⟨has,hs⟩⟩ := (mem_cutoff_clipped ht hn hW hH z a).mp ha
  rw [norm_prin ht hn har.le has.le]
  exact mul_le_mul hr hs has.le (har.le.trans hr)

theorem cutoff_empty_of_clip_zero {r s W H : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hW : 0<W) (hH : 0<H) (z : ℝ×ℝ)
    (h : clipWidth W z.1=0 ∨ clipWidth H z.2=0) :
    cutoffPoints ht hn 0 0 hW hH z.1 z.2=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨⟨har,hr⟩,⟨has,hs⟩⟩ := (mem_cutoff_clipped ht hn hW hH z a).mp ha
  rcases h with h | h
  · exact (not_le_of_gt har) (hr.trans_eq h)
  · exact (not_le_of_gt has) (hs.trans_eq h)

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Complex Set AddCircle
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzMitsuiAngle HinzMitsuiModes
  HinzMitsuiShifted HinzPerronPrimeOnly
open scoped Classical BigOperators
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def primesLE (X : ℝ) : Finset (Ideal GI) :=
  (bounded X).filter Prime

noncomputable def primeAnnulus (Y X : ℝ) : Finset (Ideal GI) :=
  primesLE X \ primesLE Y

noncomputable def canonicalAngle {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (J : Ideal GI) : ℝ :=
  if hJ : J≠⊥ then rawAngle r s (canonicalGenerator ht hn hr J hJ) else 0

theorem primesLE_mono {Y X : ℝ} (hY : 0≤Y) (hYX : Y≤X) : primesLE Y⊆primesLE X := by
  intro J hJ
  obtain ⟨hJb,hP⟩ := Finset.mem_filter.mp hJ
  obtain ⟨h₀,hJ'⟩ := (mem_bounded hY).mp hJb
  exact Finset.mem_filter.mpr ⟨(mem_bounded (hY.trans hYX)).mpr ⟨h₀,hJ'.trans hYX⟩,hP⟩

theorem annular_modes_exact {r s t Y X : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) (hY : 0≤Y) (hYX : Y≤X) (m : ℤ) :
    (∑ J∈primeAnnulus Y X,
      ((Real.log (normI J):ℂ)*twistedIdeal ht hn hr ψ t J) *
        fourier (T:=1) m (↑(canonicalAngle ht hn hr J):AddCircle (1:ℝ))) =
      weightedTheta (twistedIdeal ht hn hr ψ (t+(m:ℝ))) X -
      weightedTheta (twistedIdeal ht hn hr ψ (t+(m:ℝ))) Y := by
  have he (J : Ideal GI) (hJ : J∈primeAnnulus Y X) :
      ((Real.log (normI J):ℂ)*twistedIdeal ht hn hr ψ t J) *
        fourier (T:=1) m (↑(canonicalAngle ht hn hr J):AddCircle (1:ℝ)) =
      (Real.log (normI J):ℂ)*twistedIdeal ht hn hr ψ (t+(m:ℝ)) J := by
    have hb : J∈bounded X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hJ).1).1
    have hJ0 := ((mem_bounded (hY.trans hYX)).mp hb).1
    rw [canonicalAngle,dite_eq_left hJ0,mul_assoc,twist_times_integer_mode]
  rw [Finset.sum_congr rfl he,primeAnnulus,Finset.sum_sdiff_eq_sub (primesLE_mono hY hYX)]
  rfl

theorem annular_actual_finite_bound {r s B : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) (hB : 0≤B) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ Y X : ℝ, 1≤Y → 1≤Real.log Y → Y≤X →
      ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
        (Nat.card (GI⧸Q):ℝ)≤(Real.log Y)^B →
      ∀ (ψ : MulChar (GI⧸Q) ℂ), ψ≠1 →
      ∀ t : ℝ, ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
      ∀ m : ℤ, |t+(m:ℝ)|≤(Real.log Y)^B →
    ‖∑ J∈primeAnnulus Y X,
      ((Real.log (normI J):ℂ)*twistedIdeal ht hn hr ψ t J) *
        fourier (T:=1) m (↑(canonicalAngle ht hn hr J):AddCircle (1:ℝ))‖ ≤
      C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y))) := by
  obtain ⟨k,C,hk,hC,hbound⟩ := actual_finite_theta_bound ht hn hr hB
  refine ⟨k,2*C,hk,by positivity,?_⟩
  intro Y X hY hLY hYX Q _ hQ hd ψ hψ t hp m hm
  have hy0 : 0<Y := by linarith
  have hLX : Real.log Y≤Real.log X := Real.log_le_log hy0 hYX
  have hlogpow : (Real.log Y)^B≤(Real.log X)^B :=
    Real.rpow_le_rpow (by linarith) hLX hB
  have hp' := shifted_frequency_compatible ψ hp m
  have h1 := hbound X (hY.trans hYX) (hLY.trans hLX) Q hQ (hd.trans hlogpow)
    ψ hψ (t+(m:ℝ)) (hm.trans hlogpow) hp'
  have h2 := hbound Y hY hLY Q hQ hd ψ hψ (t+(m:ℝ)) hm hp'
  have hX : 0<X := hy0.trans_le hYX
  have hExp : Real.exp (-k*Real.sqrt (Real.log X))≤Real.exp (-k*Real.sqrt (Real.log Y)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hLX) (by linarith)
  have hXL : 0≤X*Real.log X := mul_nonneg hX.le (by linarith)
  have hYY : Y*Real.log Y≤X*Real.log X := mul_le_mul hYX hLX (by linarith) hX.le
  rw [annular_modes_exact ht hn hr ψ hy0.le hYX]
  have h1' : ‖weightedTheta (twistedIdeal ht hn hr ψ (t+(m:ℝ))) X‖ ≤
      C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y))) :=
    h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp hXL) hC.le)
  have h2' : ‖weightedTheta (twistedIdeal ht hn hr ψ (t+(m:ℝ))) Y‖ ≤
      C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y))) :=
    h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYY (Real.exp_pos _).le) hC.le)
  exact (norm_sub_le _ _).trans ((add_le_add h1' h2').trans_eq (by ring))

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Set
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes
  HinzHigherPrimePowers HinzScalarPrimeInputs
open scoped Classical BigOperators

theorem prime_cutoff_lift_spec {r s W H : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hW : 0<W) (hH : 0<H)
    (z : ℝ×ℝ) {a : GI} (ha : a∈cutoffPoints ht hn 0 0 hW hH z.1 z.2)
    (hpa : Prime a) :
    prin a∈primesLE (clippedArea W H z) ∧
      ∃! j : ℤ,liftGenerator ht hn hr (prin a) (prin_ne hpa.ne_zero) j=a := by
  have hJ := prin_ne hpa.ne_zero
  obtain ⟨⟨har,hrW⟩,⟨has,hsH⟩⟩ := (mem_cutoff_clipped ht hn hW hH z a).mp ha
  have hn0 : 0≤normI (prin a) := by
    rw [norm_prin ht hn har.le has.le]
    exact mul_nonneg har.le has.le
  have hX : 0≤clippedArea W H z := hn0.trans (cutoff_principal_norm_le ht hn hW hH z ha)
  refine ⟨Finset.mem_filter.mpr ⟨(mem_bounded hX).mpr ⟨hJ,cutoff_principal_norm_le ht hn hW hH z ha⟩,
    (prime_iff_prin hpa.ne_zero).mp hpa⟩,?_⟩
  exact positive_box_generator_lift ht hn hr (prin a) hJ rfl ⟨har,has⟩

theorem lift_prime_cutoff_exact {r s W H : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hW : 0<W) (hH : 0<H)
    (z : ℝ×ℝ) (hW' : 0<clipWidth W z.1) (hH' : 0<clipWidth H z.2)
    {J : Ideal GI} (hJ : J≠⊥) (hp : Prime J) (j : ℤ) :
    let a := liftGenerator ht hn hr J hJ j
    (a∈cutoffPoints ht hn 0 0 hW hH z.1 z.2 ∧ Prime a) ↔
      j∈liftIndices (rawAngle r s (canonicalGenerator ht hn hr J hJ))
        (lowerAngle r (clipWidth H z.2) (normI J)) (upperAngle r (clipWidth W z.1) (normI J)) := by
  have ha := lift_spec ht hn hr J hJ j
  dsimp only at ha ⊢
  have ha0 : liftGenerator ht hn hr J hJ j≠0 := by
    intro h
    apply hJ
    rw [←ha.1,h]
    simp [prin]
  have hPrime : Prime (liftGenerator ht hn hr J hJ j) := (prime_iff_prin ha0).mpr (ha.1.symm ▸ hp)
  rw [mem_cutoff_clipped ht hn hW hH z,mem_liftIndices]
  have he := lift_box_exact ht hn hr hW' hH' J hJ j
  constructor
  · rintro ⟨⟨⟨_,h1⟩,⟨_,h2⟩⟩,_⟩
    exact he.mp ⟨h1,h2⟩
  · intro h
    obtain ⟨h1,h2⟩ := he.mpr h
    exact ⟨⟨⟨ha.2.1.1,h1⟩,⟨ha.2.1.2,h2⟩⟩,hPrime⟩

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Set
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes HinzScalarPrimeInputs
open HinzHigherPrimePowers
open scoped Classical BigOperators

noncomputable def liftAt {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (J : Ideal GI) (j : ℤ) : GI :=
  if hJ : J≠⊥ then liftGenerator ht hn hr J hJ j else 0

noncomputable def clippedLiftPairs {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (W H : ℝ) (z : ℝ×ℝ) : Finset (Σ _ : Ideal GI, ℤ) :=
  (primesLE (clippedArea W H z)).sigma (fun J=>
    liftIndices (canonicalAngle ht hn hr J)
      (lowerAngle r (clipWidth H z.2) (normI J)) (upperAngle r (clipWidth W z.1) (normI J)))

theorem clipped_lift_sum_bij {A : Type*} [AddCommMonoid A]
    {r s W H : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hW : 0<W) (hH : 0<H)
    (z : ℝ×ℝ) (hW' : 0<clipWidth W z.1) (hH' : 0<clipWidth H z.2) (f : GI→A) :
    (∑ p∈clippedLiftPairs ht hn hr W H z,f (liftAt ht hn hr p.1 p.2)) =
      ∑ a∈(cutoffPoints ht hn 0 0 hW hH z.1 z.2).filter Prime,f a := by
  let P := clippedLiftPairs ht hn hr W H z
  have harea : 0≤clippedArea W H z := mul_nonneg hW'.le hH'.le
  have hp₀ (p : Σ _ : Ideal GI,ℤ) (hp : p∈P) : p.1≠⊥ := by
    have hB : p.1∈bounded (clippedArea W H z) :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).1
    exact ((mem_bounded harea).mp hB).1
  have hpP (p : Σ _ : Ideal GI,ℤ) (hp : p∈P) : Prime p.1 :=
    (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2
  have hPa (p : Σ _ : Ideal GI,ℤ) (hp : p∈P) :
      liftAt ht hn hr p.1 p.2∈(cutoffPoints ht hn 0 0 hW hH z.1 z.2).filter Prime := by
    rw [liftAt,dite_eq_left (hp₀ p hp),Finset.mem_filter]
    apply (lift_prime_cutoff_exact ht hn hr hW hH z hW' hH' (hp₀ p hp) (hpP p hp) p.2).mpr
    have hj := (Finset.mem_sigma.mp hp).2
    rw [canonicalAngle,dite_eq_left (hp₀ p hp)] at hj
    exact hj
  change ∑ p∈P,f (liftAt ht hn hr p.1 p.2) = _
  refine Finset.sum_bij (fun p _=>liftAt ht hn hr p.1 p.2) hPa ?_ ?_ (fun p _=>rfl)
  · intro p hp q hq he
    have hP' := lift_spec ht hn hr p.1 (hp₀ p hp) p.2
    have hQ' := lift_spec ht hn hr q.1 (hp₀ q hq) q.2
    rw [liftAt,dite_eq_left (hp₀ p hp),liftAt,dite_eq_left (hp₀ q hq)] at he
    have hJ : p.1=q.1 := hP'.1.symm.trans ((congrArg prin he).trans hQ'.1)
    obtain ⟨J,j⟩ := p
    obtain ⟨I,k⟩ := q
    change J=I at hJ
    subst I
    have hj : j=k := by
      have hA := congrArg (rawAngle r s) he
      rw [hP'.2.2,hQ'.2.2] at hA
      exact_mod_cast (add_left_cancel hA)
    subst k
    rfl
  · intro a ha
    obtain ⟨ha',hp'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hJ,j,he,_⟩ := prime_cutoff_lift_spec ht hn hr hW hH z ha' hp'
    let p : Σ _ : Ideal GI,ℤ := ⟨prin a,j⟩
    have hp : p∈P := by
      apply Finset.mem_sigma.mpr
      refine ⟨hJ,?_⟩
      have hh := (lift_prime_cutoff_exact ht hn hr hW hH z hW' hH' (prin_ne hp'.ne_zero)
        ((prime_iff_prin hp'.ne_zero).mp hp') j).mp (by rw [he]; exact ⟨ha',hp'⟩)
      simpa only [p,canonicalAngle,dite_eq_left (prin_ne hp'.ne_zero)] using hh
    refine ⟨p,hp,?_⟩
    simpa only [p,liftAt,dite_eq_left (prin_ne hp'.ne_zero)] using he

theorem sharp_primeSum_reindex {r s W H : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hW : 0<W) (hH : 0<H) (z : ℝ×ℝ) (hW' : 0<clipWidth W z.1) (hH' : 0<clipWidth H z.2)
    (Q : Ideal GI) (ψ : MulChar (GI ⧸ Q) ℂ) :
    primeSum ht hn hW hH Q ψ z =
      ∑ p∈clippedLiftPairs ht hn hr W H z,(Real.log (normI p.1):ℂ)*
        ψ (Ideal.Quotient.mk Q (liftAt ht hn hr p.1 p.2)) := by
  have harea : 0≤clippedArea W H z := mul_nonneg hW'.le hH'.le
  have hF : primeSum ht hn hW hH Q ψ z =
      ∑ a∈(cutoffPoints ht hn 0 0 hW hH z.1 z.2).filter Prime,
        (Real.log (normI (prin a)):ℂ)*ψ (Ideal.Quotient.mk Q a) := by
    unfold primeSum
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : Prime a <;> simp [primeWeight,ha]
  rw [hF,←clipped_lift_sum_bij ht hn hr hW hH z hW' hH']
  apply Finset.sum_congr rfl
  intro p hp
  have hp₀ : p.1≠⊥ := ((mem_bounded harea).mp
    (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).1).1
  rw [liftAt,dite_eq_left hp₀,(lift_spec ht hn hr p.1 hp₀ p.2).1]

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzSharpBoxBoundary
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes
  HinzMitsuiSectorIdeals HinzMitsuiUnweightedSector HinzDivisorEnergy
open scoped Classical BigOperators

noncomputable def arcIdeals (r s X l u : ℝ) :=
  sectorIdeals r s X u \ sectorIdeals r s X l

theorem sector_mono (r s X : ℝ) {l u : ℝ} (h : l≤u) :
    sectorIdeals r s X l ⊆ sectorIdeals r s X u := by
  intro J hJ
  obtain ⟨hB,a,ha,hp,hθ,hθ'⟩ := Finset.mem_filter.mp hJ
  exact Finset.mem_filter.mpr ⟨hB,a,ha,hp,hθ,hθ'.trans_le h⟩

theorem arc_card_upper {r s X l u : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hX : 1≤X) (hl : 0≤l) (hlu : l≤u) (hu : u≤1) :
    ((arcIdeals r s X l u).card:ℝ) ≤ idealDensity r s*X*(u-l)+34*Real.sqrt X := by
  have hL := abs_le.mp (sector_prefix_count ht hn hr hX hl (hlu.trans hu))
  have hU := abs_le.mp (sector_prefix_count ht hn hr hX (hl.trans hlu) hu)
  unfold arcIdeals
  have hs := sector_mono r s X hlu
  rw [Finset.card_sdiff_of_subset hs,Nat.cast_sub (Finset.card_le_card hs)]
  linarith only [hL.1,hU.2]

theorem mem_arc_iff {r s X l u : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hX : 0≤X) {J : Ideal GI} (hJ : J∈bounded X) :
    J∈arcIdeals r s X l u ↔
      rawAngle r s (canonicalGenerator ht hn hr J ((mem_bounded hX).mp hJ).1) ∈ Set.Ico l u := by
  rw [arcIdeals,Finset.mem_sdiff,mem_sector_canonical ht hn hr hX hJ,
    mem_sector_canonical ht hn hr hX hJ,Set.mem_Ico,not_lt]
  exact and_comm

 


theorem arc_log_mass_upper {r s X l u : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hX : 1≤X) (hl : 0≤l) (hlu : l≤u) (hu : u≤1) :
    (∑ J∈arcIdeals r s X l u,Real.log (normI J))≤
      (idealDensity r s*X*(u-l)+34*Real.sqrt X)*Real.log X := by
  have hB : ∀ J∈arcIdeals r s X l u,J∈bounded X := fun J hJ =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hJ).1).1
  calc
    _ ≤ ∑ _J∈arcIdeals r s X l u,Real.log X := by
      apply Finset.sum_le_sum
      intro J hJ
      obtain ⟨hJ₀,hJN⟩ := (mem_bounded (zero_le_one.trans hX)).mp (hB J hJ)
      exact Real.log_le_log (zero_lt_one.trans_le (normI_ge_one hJ₀)) hJN
    _ = ((arcIdeals r s X l u).card:ℝ)*Real.log X := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (arc_card_upper ht hn hr hX hl hlu hu) (Real.log_nonneg hX)

theorem arc_radial_mono {r s Y X l u : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hY : 0≤Y) (hYX : Y≤X) :
    arcIdeals r s Y l u ⊆ arcIdeals r s X l u := by
  intro J hJ
  have hBY : J∈bounded Y := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hJ).1).1
  have hX := hY.trans hYX
  have hb := (mem_bounded hY).mp hBY
  have hBX := (mem_bounded hX).mpr ⟨hb.1,hb.2.trans hYX⟩
  exact (mem_arc_iff ht hn hr hX hBX).mpr ((mem_arc_iff ht hn hr hY hBY).mp hJ)

noncomputable def annularArc (r s Y X l u : ℝ) :=
  arcIdeals r s X l u \ arcIdeals r s Y l u

theorem annulus_arc_card_upper {r s X Y l u : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hY : 1≤Y) (hYX : Y≤X) (hl : 0≤l) (hlu : l≤u) (hu : u≤1) :
    ((annularArc r s Y X l u).card:ℝ) ≤ idealDensity r s*(X-Y)*(u-l)+68*Real.sqrt X := by
  have hX := hY.trans hYX
  have hXl := abs_le.mp (sector_prefix_count ht hn hr hX hl (hlu.trans hu))
  have hXu := abs_le.mp (sector_prefix_count ht hn hr hX (hl.trans hlu) hu)
  have hYl := abs_le.mp (sector_prefix_count ht hn hr hY hl (hlu.trans hu))
  have hYu := abs_le.mp (sector_prefix_count ht hn hr hY (hl.trans hlu) hu)
  have hS := Real.sqrt_le_sqrt hYX
  have hA := arc_radial_mono (l:=l) (u:=u) ht hn hr (zero_le_one.trans hY) hYX
  have hL (P : ℝ) := sector_mono r s P hlu
  unfold annularArc
  rw [Finset.card_sdiff_of_subset hA,Nat.cast_sub (Finset.card_le_card hA)]
  unfold arcIdeals
  rw [Finset.card_sdiff_of_subset (hL X),Finset.card_sdiff_of_subset (hL Y),
    Nat.cast_sub (Finset.card_le_card (hL X)),Nat.cast_sub (Finset.card_le_card (hL Y))]
  linarith only [hXl.1,hXu.2,hYl.2,hYu.1,hS]

end GoldbachDot.HinzSharpBoxBoundary

end
