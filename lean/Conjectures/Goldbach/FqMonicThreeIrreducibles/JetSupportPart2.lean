import Conjectures.Goldbach.FqMonicThreeIrreducibles.JetSupportPart1

section

namespace FqMonicThree.Jet
open Polynomial
open FqMonicThree.TracePolynomial
open scoped BigOperators Classical

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

theorem sum_good_degree {M : Type*} [AddCommMonoid M] (g : K[X]) (n : ℕ) (A : K[X]→M) :
    ∑ p ∈ goodDegree K g n,A p.1 =
      ∑ f ∈ (monicDegreePolys K n).filter (fun f => IsCoprime f g),A f := by
  classical
  unfold goodDegree Finset.subtype
  rw [Finset.sum_map]
  change (∑ i ∈ ((monicDegreePolys K n).filter (fun p => p.Monic ∧ IsCoprime p g)).attach,A i.1)=_
  rw [Finset.sum_attach]
  congr 1
  ext f
  simp only [Finset.mem_filter,mem_monicDegreePolys_iff]
  tauto

noncomputable def flagModel (g : K[X]) [Fintype (AdjoinRoot g)ˣ] (d : ℕ)
    (w : ℕ → K) (ψ : AddChar K ℂ) (c : K) (v : (AdjoinRoot g)ˣ → ℂ) : ℂ :=
    (∑ h : (AdjoinRoot g)ˣ × principalUnits K d, v h.1 * unitTest K d w ψ c h.2) /
       (Fintype.card ((AdjoinRoot g)ˣ × principalUnits K d) : ℂ)

theorem norm_flagModel (g : K[X]) [Fintype (AdjoinRoot g)ˣ] (d : ℕ)
    (w : ℕ → K) (ψ : AddChar K ℂ) (c : K) (v : (AdjoinRoot g)ˣ → ℂ)
    (hv : ∀x, ‖v x‖=1) : ‖flagModel K g d w ψ c v‖≤1 := by
  unfold flagModel
  rw [norm_div,Complex.norm_natCast,div_le_one (by exact_mod_cast Fintype.card_pos)]
  calc
    _ ≤ ∑ h : (AdjoinRoot g)ˣ × principalUnits K d, ‖v h.1 * unitTest K d w ψ c h.2‖ := norm_sum_le _ _
    _ ≤ ∑ _h : (AdjoinRoot g)ˣ × principalUnits K d, (1:ℝ) := by
      refine Finset.sum_le_sum fun h _ => ?_
      rw [norm_mul,hv,one_mul]
      unfold unitTest
      dsimp only
      split_ifs <;> simp
    _ = _ := by simp

set_option maxHeartbeats 2400000 in
/-- A polynomial phase on excluded nonunits need not be a ray function: its norm alone suffices.
    The two explicit deg(g) terms pay both discarded values and the principal-model correction. -/
theorem full_lambda_pointwise
    (g : K[X]) (hg : g.Monic) [Fintype (AdjoinRoot g)ˣ] (d n : ℕ) (hn : 0<n)
    (w : ℕ → K) (ψ : AddChar K ℂ) (c : K) (v : (AdjoinRoot g)ˣ → ℂ) (hv : ∀x, ‖v x‖=1)
    (W : K[X] → ℂ) (hW : ∀f, ‖W f‖≤1)
    (hm : ∀p∈goodDegree K g n,W p.1 = v (residueUnit K p.1 g p.2.2) *
      if p.1.nextCoeff=c then ψ (linearPhase w d p.1.reverse) else 0)
    (hχ : ∀ χ : ((AdjoinRoot g)ˣ × principalUnits K d) →* ℂˣ, χ≠1 →
       ‖lambdaCharacter K g d n χ‖ ≤
        ((g.natDegree+d+2 : ℕ):ℝ) * Real.sqrt ((Fintype.card K:ℝ)^n)) :
    ‖(∑ f ∈ monicDegreePolys K n,(polyMangoldt K f:ℂ)*W f) -
      (Fintype.card K:ℂ)^n * flagModel K g d w ψ c v‖ ≤
       ((g.natDegree+d+2 : ℕ):ℝ) * Real.sqrt ((Fintype.card K:ℝ)^(n+g.natDegree+d))
          + 2*(g.natDegree:ℝ) := by
  classical
  let T := (monicDegreePolys K n).filter (fun f => ¬ IsCoprime f g)
  let Gs := (monicDegreePolys K n).filter (fun f => IsCoprime f g)
  let mass := fun f : K[X] => (polyMangoldt K f:ℂ)
  let avg := flagModel K g d w ψ c v
  let err := flagLambdaDiff K g d n w ψ c v
  have htotal : (∑ f ∈ Gs,mass f)+(∑ f ∈ T,mass f)=(Fintype.card K:ℂ)^n := by
    rw [show (∑ f ∈ Gs,mass f)+(∑ f ∈ T,mass f)=∑ f ∈ monicDegreePolys K n,mass f from
      Finset.sum_filter_add_sum_filter_not _ _ _]
    simpa only [mass,Nat.card_eq_fintype_card,Nat.cast_sum,Nat.cast_pow] using
      congrArg (fun a : ℕ => (a:ℂ)) (monic_mangoldt_mass K n hn)
  have he : err = (∑f ∈ Gs,mass f*W f) - (∑f ∈ Gs,mass f)*avg := by
    unfold err flagLambdaDiff
    rw [← sum_good_degree K g n (fun f => mass f*W f), ← sum_good_degree K g n mass]
    have htest := Finset.sum_congr (s₁:=goodDegree K g n) rfl
      (fun p hp => congrArg ((polyMangoldt K p.1:ℂ)*·) (hm p hp))
    rw [← htest]
    dsimp [avg,flagModel,mass]
    ring
  have hide :
      (∑ f ∈ monicDegreePolys K n,mass f*W f) - (Fintype.card K:ℂ)^n*avg =
         err + (∑f∈T,mass f*W f) - (∑f∈T,mass f)*avg := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun f => IsCoprime f g),← htotal,he]
    dsimp only [Gs,T]; ring
  have hT : ‖∑ f ∈ T,mass f‖≤(g.natDegree:ℝ) := by
    have h := nonunit_lambda_norm K g hg.ne_zero n hn (fun _ => (1:ℂ)) (by simp)
    simpa only [T,mass,mul_one] using h
  have hT' : ‖∑f∈T,mass f*W f‖≤(g.natDegree:ℝ) := nonunit_lambda_norm K g hg.ne_zero n hn W hW
  have hcorr : ‖(∑f∈T,mass f)*avg‖≤(g.natDegree:ℝ) := by
    rw [norm_mul]
    simpa only [mul_one] using mul_le_mul hT (norm_flagModel K g d w ψ c v hv) (norm_nonneg _) (by positivity)
  have herr := lambda_flag_budget K g hg d n w ψ c v hv hχ
  let B : ℝ := (g.natDegree+d+2 : ℕ)
  let Q : ℝ := (Fintype.card K:ℝ)^(n+g.natDegree+d)
  have hbudget : ‖err‖ ≤ B*Real.sqrt Q := by
    have hs : ‖err‖^2 ≤ (B*Real.sqrt Q)^2 := by
      rw [mul_pow,Real.sq_sqrt (by dsimp [Q];positivity)]
      exact herr
    exact le_of_sq_le_sq hs (by dsimp [B];positivity)
  change ‖(∑ f∈monicDegreePolys K n,mass f*W f) - (Fintype.card K:ℂ)^n*avg‖≤_
  rw [hide]
  calc
    _ ≤ ‖err + (∑f∈T,mass f*W f)‖ + ‖(∑f∈T,mass f)*avg‖ := norm_sub_le _ _
    _ ≤ (‖err‖+‖∑f∈T,mass f*W f‖)+ ‖(∑f∈T,mass f)*avg‖ :=
      by exact add_le_add (norm_add_le _ _) le_rfl
    _ ≤ B*Real.sqrt Q+2*(g.natDegree:ℝ) := by linarith

set_option maxHeartbeats 900000 in
/-- Balanced degree n=m+1. Using a square root the main exponent is exactly
    (1+deg g+d−m)/2, equivalently −(m−(deg g+ℓ)+2)/2 with ℓ=d+3. -/
theorem full_flag_normalized
    (g : K[X]) (hg : g.Monic) [Fintype (AdjoinRoot g)ˣ] (d m : ℕ)
    (w : ℕ → K) (ψ : AddChar K ℂ) (c : K) (v : (AdjoinRoot g)ˣ → ℂ) (hv : ∀x, ‖v x‖=1)
    (W : K[X] → ℂ) (hW : ∀f, ‖W f‖≤1)
    (hm : ∀p∈goodDegree K g (m+1),W p.1 = v (residueUnit K p.1 g p.2.2) *
      if p.1.nextCoeff=c then ψ (linearPhase w d p.1.reverse) else 0)
    (hχ : ∀ χ : ((AdjoinRoot g)ˣ × principalUnits K d) →* ℂˣ, χ≠1 →
       ‖lambdaCharacter K g d (m+1) χ‖ ≤
        ((g.natDegree+d+2 : ℕ):ℝ) * Real.sqrt ((Fintype.card K:ℝ)^(m+1))) :
    ‖(∑ f ∈ monicDegreePolys K (m+1),(polyMangoldt K f:ℂ)*W f)/(Fintype.card K:ℂ)^m -
       (Fintype.card K:ℂ) * flagModel K g d w ψ c v‖ ≤
       ((g.natDegree+d+2 : ℕ):ℝ) *
        Real.sqrt ((Fintype.card K:ℝ)^(1+g.natDegree+d)/(Fintype.card K:ℝ)^m) +
          2*(g.natDegree:ℝ)/(Fintype.card K:ℝ)^m := by
  classical
  let q : ℝ := Fintype.card K
  let z : ℂ := Fintype.card K
  let B : ℝ := (g.natDegree+d+2 : ℕ)
  let S : ℂ := ∑ f ∈ monicDegreePolys K (m+1),(polyMangoldt K f:ℂ)*W f
  let A := flagModel K g d w ψ c v
  have hq : 0<q := by dsimp [q];exact_mod_cast Fintype.card_pos
  have hz : z≠0 := by dsimp [z];exact_mod_cast Fintype.card_ne_zero
  have h := full_lambda_pointwise K g hg d (m+1) (by omega) w ψ c v hv W hW hm hχ
  change ‖S - z^(m+1)*A‖ ≤ B*Real.sqrt (q^(m+1+g.natDegree+d))+2*g.natDegree at h
  have hall := div_le_div_of_nonneg_right h (pow_nonneg hq.le m)
  have hn : ‖S / z^m-z*A‖=‖S-z^(m+1)*A‖/q^m := by
    rw [show S/z^m-z*A=(S-z^(m+1)*A)/z^m by rw [pow_succ];field_simp]
    simp only [norm_div,norm_pow, show ‖z‖=q from Complex.norm_natCast _]
  have hr : Real.sqrt (q^(m+1+g.natDegree+d))/q^m =
      Real.sqrt (q^(1+g.natDegree+d)/q^m) := by
    have he : q^(m+1+g.natDegree+d)/(q^m)^2=q^(1+g.natDegree+d)/q^m := by
      rw [show m+1+g.natDegree+d=m+(1+g.natDegree+d) by omega,pow_add]
      field_simp
    rw [← he,Real.sqrt_div (by positivity),Real.sqrt_sq (pow_nonneg hq.le _)]
  change ‖S/z^m-z*A‖ ≤ B*Real.sqrt (q^(1+g.natDegree+d)/q^m)+2*g.natDegree/q^m
  rw [hn]
  convert hall using 1
  rw [add_div,← hr];ring

end FqMonicThree.Jet

end

section

namespace FqMonicThree.Jet
open Polynomial
open FqMonicThree.TracePolynomial
open scoped BigOperators Classical

def LevelSaving {K : Type*} (c : Option K) (ℓ k : ℕ) : Prop :=
  k=0 ∨ (k=1 ∧ 0<ℓ ∧ (c=none ∨ 1<ℓ)) ∨ (k=2 ∧ 3≤ℓ ∧ ∃x, c=some x)

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

omit [Fintype K] in
theorem anyTest_agrees (d : ℕ) (w : ℕ→K) (ψ : AddChar K ℂ) (c : K) (u : unitsAt K (d+3)) :
    anyTest K (d+3) w ψ (some c) u=unitTest K d w ψ c u := by
  unfold anyTest unitTest
  dsimp only
  simp only [allowedFlag,Option.some.injEq,forall_eq']
  change (if _ then ψ (linearPhase w d (polyRep K d (u.1:Trunc K d))) else 0)=_
  have hr : repAt K (d+3) (u.1:TruncAt K (d+3)) = polyRep K d (u.1:Trunc K d) := rfl
  rw [hr]

theorem spectral_all_levels (G : Type*) [CommGroup G] [Fintype G]
    (ℓ k : ℕ) (w : ℕ→K) (ψ : AddChar K ℂ) (c : Option K)
    (hc : c=none ∨ 0<ℓ) (hk : LevelSaving c ℓ k)
    (v : G→ℂ) (hv : ∀x, ‖v x‖=1) (a : G × unitsAt K ℓ→ℂ) (E : ℝ) (hE : 0≤E)
    (ha : ∀ χ : (G × unitsAt K ℓ) →* ℂˣ, χ≠1 → ‖rayMoment a χ‖≤E) :
    let f := fun h : G × unitsAt K ℓ => v h.1 * anyTest K ℓ w ψ c h.2
    (Fintype.card K:ℝ)^(k+flagNumber c) * ‖centered a f‖^2 ≤ E^2 * Fintype.card (G × unitsAt K ℓ) := by
  rcases hk with h|h|⟨rfl,h₃,c₀,rfl⟩
  · exact single_spectral_saving K G ℓ k w ψ c hc (Or.inl h) v hv a E hE ha
  · exact single_spectral_saving K G ℓ k w ψ c hc (Or.inr h) v hv a E hE ha
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h₃
    rw [Nat.add_comm] at hd
    subst ℓ
    dsimp only
    simp_rw [anyTest_agrees]
    exact squared_three_q_gain K G d w ψ c₀ v hv a E hE ha

noncomputable def reciprocalAt (ℓ : ℕ) (p : K[X]) (hm : p.Monic) : unitsAt K ℓ :=
  zeroUnitAt K ℓ ⟨classAt K ℓ p.reverse-1,by
    change evalAtZero K ℓ (classAt K ℓ p.reverse-1)=0
    rw [map_sub,map_one,evalAtZero_mk,coeff_zero_reverse,hm,sub_self]⟩

omit [Fintype K] [DecidableEq K] in
theorem reciprocalAt_val (ℓ : ℕ) (p : K[X]) (hm : p.Monic) :
    ((reciprocalAt K ℓ p hm).1 : TruncAt K ℓ)=classAt K ℓ p.reverse := by
  unfold reciprocalAt
  rw [zeroUnitAt_val]
  dsimp only;abel

def matchCoeff (c : Option K) (p : K[X]) : Prop := ∀x, c=some x → p.nextCoeff=x

theorem test_reciprocalAt (ℓ : ℕ) (w : ℕ→K) (ψ : AddChar K ℂ) (c : Option K)
    (hc : c=none ∨ 0<ℓ) (p : K[X]) (hp : p.Monic) :
    anyTest K ℓ w ψ c (reciprocalAt K ℓ p hp) =
      (if matchCoeff K c p then ψ (phaseAt K ℓ w p.reverse) else 0) := by
  rcases hc with rfl|hpos
  · simp [matchCoeff,anyTest,allowedFlag,reciprocalAt_val,phaseAt_class]
  · rw [anyTest_of_class K ℓ hpos w ψ c _ _ (reciprocalAt_val K ℓ p hp).symm]
    simp only [allowedFlag,matchCoeff,coeff_one_reverse]
    split_ifs with h
    · exact (ite_eq_left h).symm
    · exact (ite_eq_right h).symm

noncomputable def mixedRayAt (ℓ : ℕ) (g : K[X]) (p : GoodPolynomial K g) :
    (AdjoinRoot g)ˣ × unitsAt K ℓ :=
  (residueUnit K p.1 g p.2.2,reciprocalAt K ℓ p.1 p.2.1)

noncomputable def mixedLambdaAt (g : K[X]) (ℓ n : ℕ)
    (χ : ((AdjoinRoot g)ˣ × unitsAt K ℓ) →* ℂˣ) : ℂ :=
  ∑ p ∈ goodDegree K g n, (polyMangoldt K p.1 : ℂ) * (χ (mixedRayAt K ℓ g p):ℂ)

noncomputable def mixedModelAt (g : K[X]) [Fintype (AdjoinRoot g)ˣ] (ℓ : ℕ)
    (w : ℕ → K) (ψ : AddChar K ℂ) (c : Option K) (v : (AdjoinRoot g)ˣ → ℂ) : ℂ :=
    (∑ h : (AdjoinRoot g)ˣ × unitsAt K ℓ, v h.1 * anyTest K ℓ w ψ c h.2) /
       (Fintype.card ((AdjoinRoot g)ˣ × unitsAt K ℓ) : ℂ)

end FqMonicThree.Jet

end

section

namespace FqMonicThree.Jet
open Polynomial
open FqMonicThree.TracePolynomial
open scoped BigOperators Classical

theorem divide_budget (q B x : ℝ) (hq : 0<q) (hB : 0≤B) (m D k e : ℕ) (hk : k≤D)
    (h : q^(k+e)*x^2≤B^2*q^(m+e)*q^D) :
    x/q^m ≤ B * Real.sqrt (q^(D-k)/q^m) := by
  have ht : x^2≤B^2*q^m*q^(D-k) := by
    apply (mul_le_mul_iff_right₀ (pow_pos hq (k+e))).mp
    calc
      _ = q^(k+e)*x^2 := by ring
      _ ≤ _ := h
      _ = _ := by
        conv_lhs => rw [show q^D=q^(D-k)*q^k by rw [←pow_add,Nat.sub_add_cancel hk]]
        simp only [pow_add];ring
  have hm : 0<q^m := pow_pos hq _
  apply le_of_sq_le_sq _ (mul_nonneg hB (Real.sqrt_nonneg _))
  rw [div_pow,mul_pow,Real.sq_sqrt (div_nonneg (pow_nonneg hq.le _) hm.le)]
  apply (div_le_iff₀ (sq_pos_of_pos hm)).mpr
  calc
    x^2 ≤ B^2*q^m*q^(D-k) := ht
    _ = (B^2*(q^(D-k)/q^m))*(q^m)^2 := by field_simp

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem norm_mixedModelAt (g : K[X]) [Fintype (AdjoinRoot g)ˣ] (ℓ : ℕ) (w : ℕ→K)
    (ψ : AddChar K ℂ) (c : Option K) (v : (AdjoinRoot g)ˣ→ℂ) (hv : ∀x,‖v x‖=1) :
    ‖mixedModelAt K g ℓ w ψ c v‖≤1 := by
  unfold mixedModelAt
  rw [norm_div,Complex.norm_natCast,div_le_one (by exact_mod_cast Fintype.card_pos)]
  calc
    _ ≤ ∑h : (AdjoinRoot g)ˣ × unitsAt K ℓ,‖v h.1*anyTest K ℓ w ψ c h.2‖ := norm_sum_le _ _
    _ ≤ ∑_h : (AdjoinRoot g)ˣ × unitsAt K ℓ,(1:ℝ) := by
      refine Finset.sum_le_sum fun h _ => ?_
      rw [norm_mul,hv,one_mul]
      unfold anyTest;dsimp only
      split_ifs <;> simp
    _ = _ := by simp

theorem all_unit_model (g : K[X]) (hg : g.Monic) [Fintype (AdjoinRoot g)ˣ]
    (ℓ k n : ℕ) (w : ℕ→K) (ψ : AddChar K ℂ) (c : Option K) (hc : c=none ∨ 0<ℓ)
    (hk : LevelSaving c ℓ k) (v : (AdjoinRoot g)ˣ→ℂ) (hv : ∀x,‖v x‖=1)
    (W : K[X]→ℂ)
    (hm : ∀p∈goodDegree K g n, W p.1 = v (residueUnit K p.1 g p.2.2) *
      if matchCoeff K c p.1 then ψ (phaseAt K ℓ w p.1.reverse) else 0)
    (E : ℝ) (hE : 0≤E) (ha : ∀χ:((AdjoinRoot g)ˣ × unitsAt K ℓ)→*ℂˣ,χ≠1 →
      ‖mixedLambdaAt K g ℓ n χ‖≤E) :
    (Fintype.card K:ℝ)^(k+flagNumber c) *
     ‖(∑f∈(monicDegreePolys K n).filter (fun f => IsCoprime f g),(polyMangoldt K f:ℂ)*W f) -
       (∑f∈(monicDegreePolys K n).filter (fun f => IsCoprime f g),(polyMangoldt K f:ℂ))*
         mixedModelAt K g ℓ w ψ c v‖^2 ≤ E^2*(Fintype.card K:ℝ)^(g.natDegree+ℓ) := by
  classical
  let H := (AdjoinRoot g)ˣ × unitsAt K ℓ
  let ρ := mixedRayAt K ℓ g
  let mass := fun p : GoodPolynomial K g => (polyMangoldt K p.1 : ℂ)
  let s := goodDegree K g n
  let a : H→ℂ := fun h => ∑p∈s, if ρ p=h then mass p else 0
  let f := fun h : H => v h.1*anyTest K ℓ w ψ c h.2
  have hmχ (χ : H→*ℂˣ) (hχ : χ≠1) : ‖rayMoment a χ‖≤E := by
    unfold rayMoment
    change ‖∑ h, (∑p∈s,if ρ p=h then mass p else 0)*(χ h:ℂ)‖≤E
    rw [pushforward_testing]
    exact ha χ hχ
  have h := spectral_all_levels K (AdjoinRoot g)ˣ ℓ k w ψ c hc hk v hv a E hE hmχ
  change (Fintype.card K:ℝ)^(k+flagNumber c)*‖centered a f‖^2≤E^2*Fintype.card H at h
  have hmass : ∑x,a x=∑p∈s,mass p := by
    simpa only [mul_one] using pushforward_testing s ρ mass (fun _ => (1:ℂ))
  have ht : ∑x,a x*f x=∑p∈s,mass p*W p.1 := by
    change (∑ h,(∑p∈s,if ρ p=h then mass p else 0)*f h)=_
    rw [pushforward_testing]
    refine Finset.sum_congr rfl fun p hp => congrArg (mass p*·) ?_
    change v _ * anyTest K ℓ w ψ c (reciprocalAt K ℓ p.1 p.2.1)=W p.1
    rw [test_reciprocalAt K ℓ w ψ c hc]
    exact (hm p hp).symm
  have hcard : (Fintype.card H:ℝ)≤(Fintype.card K:ℝ)^(g.natDegree+ℓ) := by
    have : Finite (AdjoinRoot g) := Finite.of_equiv (Fin g.natDegree→K)
      (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv.symm
    have hu := Nat.card_le_card_of_injective (fun u:(AdjoinRoot g)ˣ => (u:AdjoinRoot g)) Units.val_injective
    rw [card_residue_eq K g hg] at hu
    have hn : Nat.card H≤Nat.card K^(g.natDegree+ℓ) := by
      rw [show Nat.card H=Nat.card (AdjoinRoot g)ˣ * Nat.card (unitsAt K ℓ) from Nat.card_prod _ _,
        cardinalAt,pow_add]
      exact Nat.mul_le_mul_right _ hu
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using hn)
  have hcent : centered a f =
       (∑p∈s,mass p*W p.1)-(∑p∈s,mass p)*mixedModelAt K g ℓ w ψ c v := by
    unfold centered
    rw [ht,hmass]
    change _ - _ * (∑h,f h) / _ = _ - _ * ((∑h,f h)/_)
    ring
  rw [hcent] at h
  rw [← sum_good_degree K g n (fun p => (polyMangoldt K p:ℂ)*W p),
      ← sum_good_degree K g n (fun p => (polyMangoldt K p:ℂ))]
  exact h.trans (mul_le_mul_of_nonneg_left hcard (sq_nonneg E))

/-- This is independent of the number of retained jets. -/
theorem reanchor_nonunits (g : K[X]) (hg : g≠0) (n : ℕ) (hn : 0<n)
    (W : K[X]→ℂ) (hW : ∀x,‖W x‖≤1) (M : ℂ) (hM : ‖M‖≤1) :
    ‖(∑f∈monicDegreePolys K n,(polyMangoldt K f:ℂ)*W f)-(Fintype.card K:ℂ)^n*M‖ ≤
    ‖(∑f∈(monicDegreePolys K n).filter (fun f=>IsCoprime f g),(polyMangoldt K f:ℂ)*W f) -
      (∑f∈(monicDegreePolys K n).filter (fun f=>IsCoprime f g),(polyMangoldt K f:ℂ))*M‖ + 2*g.natDegree := by
  classical
  let T := (monicDegreePolys K n).filter (fun f=>¬IsCoprime f g)
  let S := (monicDegreePolys K n).filter (fun f=>IsCoprime f g)
  let j := fun f : K[X] => (polyMangoldt K f:ℂ)
  let A := (∑f∈S,j f*W f)-(∑f∈S,j f)*M
  have hj : (∑f∈S,j f)+(∑f∈T,j f)=(Fintype.card K:ℂ)^n := by
    rw [show (∑f∈S,j f)+(∑f∈T,j f)=∑f∈monicDegreePolys K n,j f from Finset.sum_filter_add_sum_filter_not _ _ _]
    simpa only [j,Nat.card_eq_fintype_card,Nat.cast_sum,Nat.cast_pow] using
      congrArg (fun z : ℕ => (z:ℂ)) (monic_mangoldt_mass K n hn)
  have hshape : (∑f∈monicDegreePolys K n,j f*W f)-(Fintype.card K:ℂ)^n*M =
      A+(∑f∈T,j f*W f)-(∑f∈T,j f)*M := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun f=>IsCoprime f g),←hj]
    dsimp only [A,S,T];ring
  have hLeak : ‖∑f∈T,j f*W f‖≤g.natDegree := nonunit_lambda_norm K g hg n hn W hW
  have hCorr : ‖(∑f∈T,j f)*M‖≤g.natDegree := by
    have hi : ‖∑f∈T,j f‖≤g.natDegree := by
      simpa only [T,j,mul_one] using nonunit_lambda_norm K g hg n hn (fun _=>(1:ℂ)) (by simp)
    rw [norm_mul]
    simpa only [mul_one] using mul_le_mul hi hM (norm_nonneg _) (Nat.cast_nonneg g.natDegree)
  change ‖(∑f∈monicDegreePolys K n,j f*W f)-(Fintype.card K:ℂ)^n*M‖ ≤ ‖A‖+2*g.natDegree
  rw [hshape]
  calc
    _ ≤ ‖A+(∑f∈T,j f*W f)‖+‖(∑f∈T,j f)*M‖ := norm_sub_le _ _
    _ ≤ (‖A‖+‖∑f∈T,j f*W f‖)+‖(∑f∈T,j f)*M‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by linarith

set_option maxHeartbeats 900000 in
/-- Unified exact b(a,ℓ,k) at every allowed level. The flag costs one more degree
    than the common balancing index m; the unflagged term is degree m. -/
theorem full_all_normalized (g : K[X]) (hg : g.Monic) [Fintype (AdjoinRoot g)ˣ]
    (ℓ k m : ℕ) (w : ℕ→K) (ψ : AddChar K ℂ) (c : Option K) (hc : c=none ∨ 0<ℓ)
    (hk : LevelSaving c ℓ k) (hn : 0<m+flagNumber c)
    (v : (AdjoinRoot g)ˣ→ℂ) (hv : ∀x,‖v x‖=1)
    (W : K[X]→ℂ) (hW : ∀x,‖W x‖≤1)
    (hm : ∀p∈goodDegree K g (m+flagNumber c), W p.1=v (residueUnit K p.1 g p.2.2) *
      if matchCoeff K c p.1 then ψ (phaseAt K ℓ w p.1.reverse) else 0)
    (ha : ∀χ:((AdjoinRoot g)ˣ × unitsAt K ℓ)→*ℂˣ, χ≠1 →
      ‖mixedLambdaAt K g ℓ (m+flagNumber c) χ‖ ≤
        ((g.natDegree+ℓ-1:ℕ):ℝ)*Real.sqrt ((Fintype.card K:ℝ)^(m+flagNumber c))) :
    ‖(∑f∈monicDegreePolys K (m+flagNumber c),(polyMangoldt K f:ℂ)*W f)/(Fintype.card K:ℂ)^m -
       (Fintype.card K:ℂ)^(flagNumber c)*mixedModelAt K g ℓ w ψ c v‖ ≤
       ((g.natDegree+ℓ-1:ℕ):ℝ) * Real.sqrt ((Fintype.card K:ℝ)^(g.natDegree+ℓ-k)/(Fintype.card K:ℝ)^m)
        + 2*(g.natDegree:ℝ)/(Fintype.card K:ℝ)^m := by
  classical
  let n := m+flagNumber c
  let M := mixedModelAt K g ℓ w ψ c v
  let B : ℝ := (g.natDegree+ℓ-1:ℕ)
  let q : ℝ := Fintype.card K
  let z : ℂ := Fintype.card K
  let E := B*Real.sqrt (q^n)
  let Gs := (monicDegreePolys K n).filter (fun f=>IsCoprime f g)
  let mass := fun f:K[X] => (polyMangoldt K f:ℂ)
  let S : ℂ := ∑f∈monicDegreePolys K n,mass f*W f
  let x : ℝ := ‖(∑f∈Gs,mass f*W f)-(∑f∈Gs,mass f)*M‖
  have hq : 0<q := by dsimp [q];exact_mod_cast Fintype.card_pos
  have hz : z≠0 := by dsimp [z];exact_mod_cast Fintype.card_ne_zero
  have hB : 0≤B := by dsimp [B];positivity
  have hE : 0≤E := mul_nonneg hB (Real.sqrt_nonneg _)
  have h := all_unit_model K g hg ℓ k n w ψ c hc hk v hv W hm E hE ha
  change q^(k+flagNumber c)*x^2≤E^2*q^(g.natDegree+ℓ) at h
  have he : E^2=B^2*q^n := by dsimp only [E];rw [mul_pow,Real.sq_sqrt (by positivity)]
  rw [he] at h
  have hkd : k≤g.natDegree+ℓ := by rcases hk with h|⟨h,h',_⟩|⟨h,h',_⟩ <;> omega
  have hBudget := divide_budget q B x hq hB m (g.natDegree+ℓ) k (flagNumber c) hkd h
  have hFull : ‖S-z^n*M‖≤x+2*g.natDegree :=
    reanchor_nonunits K g hg.ne_zero n hn W hW M (norm_mixedModelAt K g ℓ w ψ c v hv)
  have heq : ‖S/z^m-z^(flagNumber c)*M‖=‖S-z^n*M‖/q^m := by
    rw [show S/z^m-z^(flagNumber c)*M=(S-z^n*M)/z^m by dsimp only [n]; rw [pow_add];field_simp]
    simp only [norm_div,norm_pow,show ‖z‖=q from Complex.norm_natCast _]
  change ‖S/z^m-z^(flagNumber c)*M‖≤_
  rw [heq]
  calc
    _ ≤ (x+2*g.natDegree)/q^m := div_le_div_of_nonneg_right hFull (pow_nonneg hq.le _)
    _ = x/q^m+(2*g.natDegree)/q^m := add_div _ _ _
    _ ≤ _ := add_le_add hBudget le_rfl

end FqMonicThree.Jet

end
