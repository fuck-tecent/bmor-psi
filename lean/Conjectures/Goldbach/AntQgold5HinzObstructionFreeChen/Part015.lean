import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part014
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part013
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part011

section
namespace GoldbachDot.HinzAssociateBound
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy GoldenTypeI
open scoped Classical BigOperators

theorem associates_separated {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1) {a b : GI}
    (ha : 0<σ r a) (has : 0<σ s a) (hb : 0<σ s b)
    (he : prin a=prin b) (hlt : σ r a<σ r b) :
    2*σ r a ≤ σ r b := by
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he
  have hr : r*r=1+r := by linear_combination r*htr-hnm
  have hs : s*s=1+s := by linear_combination s*htr-hnm
  have hx : σ r a*σ r (u:GI)=σ r b := (σ_mul hr a u).symm.trans (congrArg (σ r) hu)
  have hy : σ s a*σ s (u:GI)=σ s b := (σ_mul hs a u).symm.trans (congrArg (σ s) hu)
  have hru : 1<σ r (u:GI) := by
    apply lt_of_mul_lt_mul_left _ ha.le; rw [hx,mul_one]; exact hlt
  have hsu : 0<σ s (u:GI) := pos_of_mul_pos_right (hy.symm ▸ hb) has.le
  have hp := (HinzBridge.frozen_pos_iff (a:=((u:GI).re:ℝ)) (b:=((u:GI).im:ℝ)) htr hnm).mpr
    ⟨zero_lt_one.trans hru,hsu⟩
  have huT : 0<2*(u:GI).re+(u:GI).im := by exact_mod_cast hp.1
  have huN : 0<QuadraticAlgebra.norm (u:GI) := by
    rw [QuadraticAlgebra.norm_def]
    simp only [one_mul]
    exact_mod_cast hp.2
  have hh := HinzBridge.ordered_positive_units_double htr hnm (1:GIˣ) u
    (by change 0<(2:ℤ) ∧ 0<(1:ℤ); norm_num) ⟨huT,huN⟩
    (by change (1:ℤ)+(0:ℤ)*r<σ r (u:GI); push_cast; simpa using hru)
  change 2*((1:ℤ)+(0:ℤ)*r)<σ r (u:GI) at hh
  push_cast at hh
  have h2 : 2≤σ r (u:GI) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 ha.le]

 

theorem equal_ideal_box_count {r s W H : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hH : 0<H)
    (K : ℕ) (hK : W*H<(2:ℝ)^K) (A : Finset GI) (I : Ideal GI)
    (hA : ∀ a∈A,prin a=I ∧ 0<σ r a ∧ σ r a≤W ∧ 0<σ s a ∧ σ s a≤H) : A.card≤K := by
  by_cases hne : A.Nonempty
  · let T:=A.image (σ r)
    have hinj : Set.InjOn (σ r) A := by
      intro a ha b hb he
      by_contra hab
      have hs : |σ s a-σ s b|≤H := abs_le.mpr ⟨by linarith [(hA a ha).2.2.2.1,(hA b hb).2.2.2.2],
        by linarith [(hA b hb).2.2.2.1,(hA a ha).2.2.2.2]⟩
      have hsep:=golden_strip_separation htr hnm hH hab hs
      change 1/H ≤ |σ r a-σ r b| at hsep
      rw [he,sub_self,abs_zero] at hsep
      exact (not_lt_of_ge hsep) (by positivity)
    have hbounds (y : ℝ) (hy : y∈T) : 1/H≤y ∧ y≤W := by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      have H:=hA a ha
      have ha0 : a≠0 := by rintro rfl; simpa [σ] using H.2.1
      have hp := normI_ge_one (prin_ne ha0)
      rw [norm_prin htr hnm H.2.1.le H.2.2.2.1.le] at hp
      exact ⟨(div_le_iff₀ hH).mpr (hp.trans (mul_le_mul_of_nonneg_left H.2.2.2.2 H.2.1.le)),H.2.2.1⟩
    have hsep (a : ℝ) (ha : a∈T) (b : ℝ) (hb : b∈T) (h : a<b) : 2*a≤b := by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
      exact associates_separated htr hnm (hA u hu).2.1 (hA u hu).2.2.2.1 (hA v hv).2.2.2.1
        ((hA u hu).1.trans (hA v hv).1.symm) h
    have hh:=HinzBridge.finite_geometric_spacing T (hne.image _) hbounds hsep
    change (2:ℝ)^(A.image (σ r)).card.pred*(1/H)≤W at hh
    rw [Finset.card_image_of_injOn hinj,mul_one_div] at hh
    have he:=((div_le_iff₀ hH).mp hh).trans_lt hK
    have hct: A.card.pred<K := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp he
    change A.card - 1 < K at hct
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

end GoldbachDot.HinzAssociateBound

end

section
namespace GoldbachDot.HinzBadPrimePowers
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzAssociateBound GoldenTypeI
open UniqueFactorizationMonoid
open scoped Classical BigOperators

theorem nonunit_prime_support {q : Ideal GI} (hq : q≠⊥) {n : GI} {p : Ideal GI} (hp : Prime p)
    {k : ℕ} (he : prin n=p^(k+1)) (hn : ¬IsUnit (Ideal.Quotient.mk q n)) : p∣q := by
  let f:=Ideal.Quotient.mk q
  have hne : Ideal.span ({f n}:Set (GI ⧸ q))≠⊤ := mt Ideal.span_singleton_eq_top.mp hn
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal _ hne
  let m:=M.comap f
  have hmQ : q≤m := fun a ha=>by
    change f a∈M
    rw [show f a=0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact M.zero_mem
  have hm0 : m≠⊥ := fun he'=> hq (le_bot_iff.mp (he' ▸ hmQ))
  letI : M.IsMaximal := hM
  have hm : Prime m := (Ideal.prime_iff_isPrime hm0).mpr (Ideal.comap_isPrime f M)
  have hmn : prin n≤m := (Ideal.span_singleton_le_iff_mem _).mpr (show f n∈M from (Ideal.span_singleton_le_iff_mem M).mp hle)
  have hmdiv : m∣p^(k+1) := he ▸ (Ideal.dvd_iff_le.mpr hmn)
  have hmm := associated_iff_eq.mp (hm.irreducible.associated_of_dvd hp.irreducible (hm.dvd_of_dvd_pow hmdiv))
  exact Ideal.dvd_iff_le.mpr (hmm ▸ hmQ)

theorem two_le_prime_norm {p : Ideal GI} (hp : Prime p) : 2≤normI p := by
  have h0 : Ideal.absNorm p ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
  have h1 : Ideal.absNorm p ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr (fun h=>hp.not_isUnit (Ideal.isUnit_iff.mpr h))
  simp only [normI,←Ideal.absNorm_eq_natCard]
  exact_mod_cast (show 2≤Ideal.absNorm p by omega)

theorem normI_pow (p : Ideal GI) (k : ℕ) : normI (p^k)=(normI p)^k := by
  simp only [normI,←Ideal.absNorm_eq_natCard,map_pow,Nat.cast_pow]

theorem prime_power_exponent {p : Ideal GI} (hp : Prime p) {k K : ℕ}
    (h : normI (p^(k+1))<(2:ℝ)^K) : k+1<K := by
  rw [normI_pow] at h
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
    ((pow_le_pow_left₀ (by norm_num) (two_le_prime_norm hp) _).trans_lt h)

theorem fixed_prime_box_count {r s W H : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hH : 0<H)
    (K : ℕ) (hK : W*H<(2:ℝ)^K) (A : Finset GI) (p : Ideal GI) (hp : Prime p)
    (hA : ∀ n∈A,(∃ k : ℕ,prin n=p^(k+1)) ∧ 0<σ r n ∧ σ r n≤W ∧ 0<σ s n ∧ σ s n≤H) :
    A.card≤K*K := by
  let f (k : ℕ) := A.filter (fun n=>prin n=p^(k+1))
  have hf (k : ℕ) : (f k).card≤K := by
    apply equal_ideal_box_count htr hnm hH K hK (f k) (p^(k+1))
    intro n hn
    obtain ⟨h,nhe⟩:= Finset.mem_filter.mp hn; exact ⟨nhe,(hA n h).2⟩
  have hsub : A⊆(Finset.range K).biUnion f := by
    intro n hn
    obtain ⟨⟨k,he⟩,hr,hrW,hs,hsH⟩:=hA n hn
    have hx : normI (prin n)≤W*H := (norm_prin htr hnm hr.le hs.le) ▸
      (mul_le_mul hrW hsH hs.le (hr.le.trans hrW))
    have hk:=prime_power_exponent hp (he ▸ hx.trans_lt hK)
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨hn,he⟩⟩
  have hc := Finset.card_biUnion_le_card_mul (Finset.range K) f K (fun k _=>hf k)
  exact (Finset.card_le_card hsub).trans (by simpa using hc)
end GoldbachDot.HinzBadPrimePowers

end

section
namespace GoldbachDot.HinzMitsuiFiniteRemoval
open HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes HinzMitsuiShifted
open HinzMitsuiFiniteSquare HinzBadPrimePowers
open scoped Classical BigOperators

theorem prime_generator_unit_iff {Q p : Ideal GI} (hQ : Q≠⊥) (hp : Prime p)
    {a : GI} (ha : prin a=p) : IsUnit (Ideal.Quotient.mk Q a) ↔ ¬p∣Q := by
  constructor
  · intro hu hpQ
    have hp0 : p≠⊥ := hp.ne_zero
    have hpT : p≠⊤ := fun ht=>hp.not_isUnit (Ideal.isUnit_iff.mpr ht)
    letI : Nontrivial (GI ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hpT
    have he : Ideal.Quotient.mk p a=0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [←ha]
      exact Ideal.subset_span (Set.mem_singleton a)
    have hx := hu.map (Ideal.Quotient.factor (Ideal.dvd_iff_le.mp hpQ))
    rw [Ideal.Quotient.factor_mk,he] at hx
    exact not_isUnit_zero hx
  · intro h
    by_contra hh
    exact h (nonunit_prime_support hQ hp (k:=0) (by simpa using ha) hh)

theorem principal_local_twist {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q p : Ideal GI} (hQ : Q≠⊥) (hp : Prime p) {k : ℤ} (hk : t=k) :
    twistedIdeal ht hn hr (1 : MulChar (GI ⧸ Q) ℂ) t p =
      if p∣Q then 0 else idealMode ht hn hr k p := by
  have hp' : p≠⊥ := hp.ne_zero
  let a := canonicalGenerator ht hn hr p hp'
  have ha : prin a=p := (canonical_spec ht hn hr p hp').1
  by_cases h : p∣Q
  · have he : ¬IsUnit (Ideal.Quotient.mk Q a) := fun hu=>(prime_generator_unit_iff hQ hp ha).mp hu h
    rw [if_pos h,twistedIdeal,dite_eq_left hp',twistedValue,MulChar.map_nonunit _ he,zero_mul]
  · rw [if_neg h,principalTwist_generator_eq_angular ht hn hr hk hp'
      ((prime_generator_unit_iff hQ hp ha).mpr h)]

noncomputable def badPrimes (Q : Ideal GI) : Finset (Ideal GI) :=
  (bounded (normI Q)).filter (fun p=>Prime p ∧ p∣Q)

theorem mem_badPrimes {Q p : Ideal GI} (hQ : Q≠⊥) :
    p∈badPrimes Q ↔ Prime p ∧ p∣Q := by
  rw [badPrimes,Finset.mem_filter,mem_bounded (by unfold normI; positivity)]
  exact ⟨And.right,fun ⟨hp,hd⟩=>⟨⟨hp.ne_zero,normI_le_of_dvd hQ hd⟩,hp,hd⟩⟩

noncomputable def finiteCorrection {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (Q : Ideal GI) (z : ℂ) : ℂ :=
  ∏ p∈badPrimes Q, (1-idealMode ht hn hr k p*(Ideal.absNorm p:ℂ)^(-z))

theorem finiteCorrection_ne_zero {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) {Q : Ideal GI} (hQ : Q≠⊥) {z : ℂ} (hz : 0<z.re) :
    finiteCorrection ht hn hr k Q z≠0 := by
  unfold finiteCorrection
  apply Finset.prod_ne_zero_iff.mpr
  intro p hP
  have hp := ((mem_badPrimes hQ).mp hP).1
  have hp2 := two_le_prime_norm hp
  rw [HinzMitsuiNormGrouping.normI_eq_absNorm] at hp2
  have hpN : (1:ℝ)<Ideal.absNorm p := by linarith
  have hnorm : ‖idealMode ht hn hr k p*(Ideal.absNorm p:ℂ)^(-z)‖<1 := by
    rw [norm_mul,idealMode_norm ht hn hr k p hp.ne_zero,one_mul,
      ←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hpN),Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hpN (neg_neg_of_pos hz)
  intro he
  have hE := congrArg norm (eq_of_sub_eq_zero he).symm
  simp only [norm_one] at hE
  linarith

end GoldbachDot.HinzMitsuiFiniteRemoval

end

section
namespace GoldbachDot.HinzGoldenEulerBoundary
open HinzGoldenEuler HinzEulerPositivity HinzMitsuiModes
open scoped Classical NumberField
open Complex
noncomputable section
set_option maxHeartbeats 1400000 in
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
set_option maxHeartbeats 1400000 in
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

set_option maxHeartbeats 1400000 in
noncomputable def angularL {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (z : ℂ) : ℂ :=
  ∑' J : Ideal HinzVaughan.GI, idealMode ht hn hr k J * (Ideal.absNorm J : ℂ)^(-z)

set_option maxHeartbeats 1400000 in
theorem mode_double {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) {J : Ideal HinzVaughan.GI} (hJ : J≠⊥) :
    idealMode ht hn hr (2*k) J = (idealMode ht hn hr k J)^2 := by
  simp only [idealMode,dite_eq_left hJ,phase_double]

set_option maxHeartbeats 1400000 in
theorem mode_zero {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {J : Ideal HinzVaughan.GI} (hJ : J≠⊥) : idealMode ht hn hr 0 J = 1 := by
  simp [idealMode,hJ,phase]

set_option maxHeartbeats 1400000 in
theorem boundary_euler_three_four_one {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) {x : ℝ} (hx : 1<x) (y : ℝ) :
    1 ≤ ‖angularL ht hn hr 0 x ^ 3 *
        angularL ht hn hr k ((x:ℂ) + I*(y:ℂ)) ^ 4 *
        angularL ht hn hr (2*k) ((x:ℂ) + 2*I*(y:ℂ))‖ := by
  let PS := IsDedekindDomain.HeightOneSpectrum (𝓞 K)
  let N (P : PS) := Ideal.absNorm P.asIdeal
  let A (P : PS) := (N P : ℝ)^(-x)
  let Z (P : PS) := idealMode ht hn hr k (toGoldenIdeals P.asIdeal) * (N P:ℂ)^(-(I*(y:ℂ)))
  have hN (P : PS) : 1 < N P := by
    have h0 : N P ≠ 0 := fun h => P.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have h1 : N P ≠ 1 := fun h => P.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  have hNb (P : PS) : (1:ℝ) < N P := by exact_mod_cast hN P
  have hpos (P : PS) : (0:ℝ) < N P := zero_lt_one.trans (hNb P)
  have hj (P : PS) : toGoldenIdeals P.asIdeal ≠ ⊥ := by
    intro h
    have sole : toGoldenIdeals (⊥ : Ideal (𝓞 K)) = ⊥ := Ideal.map_bot
    exact P.ne_bot (toGoldenIdeals.injective (h.trans sole.symm))
  have hAl (P : PS) : 0 ≤ A P ∧ A P < 1 := by
    dsimp [A]
    exact ⟨by positivity,Real.rpow_lt_one_of_one_lt_of_neg (hNb P) (by linarith)⟩
  have hZ (P : PS) : ‖Z P‖ = 1 := by
    dsimp [Z]
    rw [norm_mul,idealMode_norm ht hn hr k _ (hj P),one_mul,
      ← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (hpos P)]
    simp [Complex.mul_re]
  have hsum0 := goldenAngular_summable ht hn hr 0 (x:ℂ) (by simpa using hx)
  let E : PS ↪ Ideal HinzVaughan.GI := ⟨fun P => toGoldenIdeals P.asIdeal,
    fun P Q h => IsDedekindDomain.HeightOneSpectrum.ext (toGoldenIdeals.injective h)⟩
  have hA : Summable A := by
    have h := hsum0.comp_injective E.injective
    change Summable (fun P : PS => ‖idealMode ht hn hr 0 (toGoldenIdeals P.asIdeal) *
      (Ideal.absNorm (toGoldenIdeals P.asIdeal):ℂ)^(-(x:ℂ))‖) at h
    have he (P : PS) : ‖idealMode ht hn hr 0 (toGoldenIdeals P.asIdeal) *
        (Ideal.absNorm (toGoldenIdeals P.asIdeal):ℂ)^(-(x:ℂ))‖ = A P := by
      rw [mode_zero ht hn hr (hj P),one_mul,transport_absNorm]
      change ‖(N P:ℂ)^(-(x:ℂ))‖ = A P
      rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (hpos P)]
      simp [A]
    simpa only [he] using h
  have hp0 := goldenAngularEuler_hasProd ht hn hr 0 (x:ℂ) (by simpa using hx)
  have hp1 := goldenAngularEuler_hasProd ht hn hr k ((x:ℂ)+I*(y:ℂ)) (by simpa [Complex.mul_re] using hx)
  have hp2 := goldenAngularEuler_hasProd ht hn hr (2*k) ((x:ℂ)+2*I*(y:ℂ))
    (by simpa [Complex.mul_re] using hx)
  have local0 (P : PS) : idealMode ht hn hr 0 (toGoldenIdeals P.asIdeal) *
      (N P:ℂ)^(-(x:ℂ)) = (A P:ℂ) := by
    rw [mode_zero ht hn hr (hj P),one_mul]
    dsimp [A]
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (hpos P).le, Complex.ofReal_neg]
  have local1 (P : PS) : idealMode ht hn hr k (toGoldenIdeals P.asIdeal) *
      (N P:ℂ)^(-((x:ℂ)+I*(y:ℂ))) = (A P:ℂ)*Z P := by
    have hnz : (N P:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (hN P)).ne'
    rw [neg_add, Complex.cpow_add _ _ hnz]
    dsimp [Z]
    have h := local0 P
    rw [mode_zero ht hn hr (hj P),one_mul] at h
    rw [h]
    ring
  have local2 (P : PS) : idealMode ht hn hr (2*k) (toGoldenIdeals P.asIdeal) *
      (N P:ℂ)^(-((x:ℂ)+2*I*(y:ℂ))) = (A P:ℂ)*Z P^2 := by
    have hnz : (N P:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (hN P)).ne'
    rw [neg_add, Complex.cpow_add _ _ hnz,mode_double ht hn hr k (hj P)]
    dsimp [Z]
    have h := local0 P
    rw [mode_zero ht hn hr (hj P),one_mul] at h
    rw [h,show -(2*I*(y:ℂ)) = (2:ℕ)*(-(I*(y:ℂ))) by push_cast; ring,
      Complex.cpow_nat_mul,mul_pow]
    ring
  have h0 : HasProd (fun P => (1-(A P:ℂ))⁻¹) (angularL ht hn hr 0 x) :=
    hp0.congr_fun fun P => congrArg (fun w : ℂ => (1-w)⁻¹) (local0 P).symm
  have h1 : HasProd (fun P => (1-(A P:ℂ)*Z P)⁻¹) (angularL ht hn hr k ((x:ℂ)+I*(y:ℂ))) :=
    hp1.congr_fun fun P => congrArg (fun w : ℂ => (1-w)⁻¹) (local1 P).symm
  have h2 : HasProd (fun P => (1-(A P:ℂ)*Z P^2)⁻¹) (angularL ht hn hr (2*k) ((x:ℂ)+2*I*(y:ℂ))) :=
    hp2.congr_fun fun P => congrArg (fun w : ℂ => (1-w)⁻¹) (local2 P).symm
  have haabs (P : PS) : ‖(A P : ℂ)‖ = A P := Complex.norm_of_nonneg (hAl P).1
  have s0 : Summable (fun P => ‖(A P : ℂ)‖) := by simpa only [haabs] using hA
  have s1 : Summable (fun P => ‖(A P : ℂ)*Z P‖) := by simpa [norm_mul,hZ] using s0
  have s2 : Summable (fun P => ‖(A P : ℂ)*Z P^2‖) := by simpa [norm_mul,norm_pow,hZ] using s0
  have e0 := factorL_eq_of_hasProd _ s0.of_norm (fun P => by rw [haabs]; exact (hAl P).2) h0
  have e1 := factorL_eq_of_hasProd _ s1.of_norm (fun P => by simpa only [norm_mul,hZ,haabs,mul_one] using (hAl P).2) h1
  have e2 := factorL_eq_of_hasProd _ s2.of_norm (fun P => by simpa only [norm_mul,norm_pow,hZ,haabs,one_pow,mul_one] using (hAl P).2) h2
  simpa only [e0,e1,e2] using norm_three_four_one A Z hA hAl hZ

end
end GoldbachDot.HinzGoldenEulerBoundary

end

section
namespace GoldbachDot.HinzGoldenPrincipalGrowth
open HinzGoldenEulerBoundary HinzMitsuiNormGrouping HinzMitsuiUnweightedSector
open HinzDivisorMoment HinzMitsuiModes Asymptotics Filter MeasureTheory
open scoped Classical BigOperators
open Set Complex

theorem coeff_sum_norm_le {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {t : ℝ} (ht1 : 1≤t) :
    ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ‖angularCoeff ht hn hr 0 n‖ ≤
      (17+|idealDensity r s|)*t := by
  have ht0 : 0≤t := by linarith
  have hrow (m : ℕ) : ‖angularCoeff ht hn hr 0 m‖=(normFiber m).card := by
    have he : angularCoeff ht hn hr 0 m = (normFiber m).card := by
      unfold angularCoeff
      rw [Finset.sum_congr rfl (g := fun _ => (1:ℂ))
        (fun J hJ => mode_zero ht hn hr (mem_normFiber.mp hJ).1)]
      simp
    rw [he, Complex.norm_natCast]
  simp_rw [hrow]
  have hsum : (∑ m∈Finset.Icc 1 ⌊t⌋₊,((normFiber m).card:ℝ))=((bounded t).card:ℝ) := by
    have hh := group_by_norm ht0 (fun _=>(1:ℂ))
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    exact_mod_cast hh
  rw [hsum]
  have hh:=sector_prefix_count ht hn hr ht1 zero_le_one le_rfl
  rw [sector_one ht hn hr ht0,mul_one,abs_le] at hh
  have hsq : Real.sqrt t≤t := (Real.sqrt_le_iff).mpr ⟨ht0,by nlinarith⟩
  have hx := mul_le_mul_of_nonneg_right (le_abs_self (idealDensity r s)) ht0
  nlinarith

theorem principal_bound {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {x : ℝ} (hx : 1<x) :
    ‖angularL ht hn hr 0 x‖ ≤ x * ((17+|idealDensity r s|)/(x-1)) := by
  have hO : (fun n : ℕ => ∑ i ∈ Finset.Icc 1 n, ‖angularCoeff ht hn hr 0 i‖)
      =O[atTop] (fun n => (n:ℝ)^ (1:ℝ)) := by
    apply IsBigO.of_bound (17+|idealDensity r s|)
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    have h := coeff_sum_norm_le ht hn hr (t:=(m:ℝ)) (by exact_mod_cast hm)
    simpa [Real.rpow_one,Nat.floor_natCast,abs_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))] using h
  rw [angularL,HinzGoldenEuler.angularCoeff_tsum_eq ht hn hr 0 (x:ℂ) (by simpa using hx),
    LSeries_eq_mul_integral' _ zero_le_one (show 1 < (x:ℂ).re by simpa using hx) hO,
    norm_mul,Complex.norm_of_nonneg (by linarith : 0≤x)]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  let C := 17+|idealDensity r s|
  have hpow : -x < -1 := by linarith
  have hg : IntegrableOn (fun t : ℝ => C*t^(-x)) (Ioi (1:ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt hpow zero_lt_one).const_mul C
  have hg_eval : (∫ t in Ioi (1:ℝ), C*t^(-x))=C/(x-1) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hpow zero_lt_one,Real.one_rpow]
    rw [show -x+1= -(x-1) by ring]
    simp [div_eq_mul_inv]
    rw [show 1-x = -(x-1) by ring, inv_neg, mul_neg, neg_neg]
  rw [← hg_eval]
  apply norm_integral_le_of_norm_le hg
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht'
  have htp : 0<t := zero_lt_one.trans ht'
  have ht1 : 1≤t := le_of_lt ht'
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos htp]
  simp only [Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.one_re]
  calc
    _ ≤ (C*t)*t^(-(x+1)) := mul_le_mul_of_nonneg_right
      ((norm_sum_le _ _).trans (coeff_sum_norm_le ht hn hr ht1)) (by positivity)
    _ = C*t^(-x) := by
      rw [mul_assoc]
      have h := Real.rpow_add htp (1:ℝ) (-(x+1))
      rw [Real.rpow_one,show (1:ℝ)+(-(x+1))= -x by ring] at h
      rw [h]

end GoldbachDot.HinzGoldenPrincipalGrowth

end
