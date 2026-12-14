import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part038
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part041
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part039
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part040

section
namespace RootTwoDot.HinzConductorGrouping
open HinzConductorMultiplicity HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzFiniteConductor
open HinzConductorCases GoldenDirectSieve GoldenTypeI
open scoped Classical BigOperators

abbrev Id:=Ideal GI
abbrev Ch (d : Id):=MulChar (GI ⧸ d) ℂ
noncomputable def prim (d : Id) : Finset (Ch d) := if h : d≠⊥ then by
  let : Finite (GI ⧸ d):=Ring.HasFiniteQuotients.finiteQuotient h
  let : Fintype (Ch d):=Fintype.ofFinite _
  exact Finset.univ.filter GoldenGauss.PrimitiveOnCongruenceKernels
  else ∅
theorem mem_prim {d : Id} (hd : d≠⊥) (c : Ch d) :
    c∈prim d ↔ GoldenGauss.PrimitiveOnCongruenceKernels c := by
  unfold prim; simp [hd]

theorem norm_gt_one {d : Id} (h0 : d≠⊥) (h1 : d≠⊤) : 1<normI d := by
  have h0' := Ideal.absNorm_eq_zero_iff.not.mpr h0
  have h1' := Ideal.absNorm_eq_one_iff.not.mpr h1
  simp only [normI,←Ideal.absNorm_eq_natCard]
  exact_mod_cast (show 1<Ideal.absNorm d by omega)

noncomputable def conductors (Q : ℝ) := (bounded Q).filter (fun d=>1<normI d)

theorem nat_mean_bounded (q : Id) (hq : q≠⊥) (J : Finset (Ch q)) {e : ℝ} (he : 0≤e) :
    (∑ _χ∈J,e)/(phi q:ℝ)≤e := by
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
  let : Fintype (GI ⧸ q) := Fintype.ofFinite _
  let : Fintype (Ch q) := Fintype.ofFinite _
  have hcard : J.card≤phi q := by
    unfold phi; rw [Nat.card_eq_fintype_card,←GoldenModulus.card_mulchar_eq_card_units]
    exact Finset.card_le_univ J
  apply (div_le_iff₀ (by exact_mod_cast phi_pos hq)).mpr
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) he).trans_eq (mul_comm _ _)

theorem induction_injective {q : Id} {c c' : Ch q} {a b : (d : Id) × Ch d}
    (ha : q≤a.1) (hb : q≤b.1) (hca : Induces ha c a.2) (hcb : Induces hb c' b.2)
    (he : a=b) : c=c' := by
  subst b; exact induced_unique ha hca hcb



theorem row {q : Id} (hq : q≠⊥) {Q : ℝ} (hQ : 0≤Q) (hqQ : normI q≤Q)
    (J : Finset (Ch q)) (hJ : ∀ c∈J,c≠1) (f : Ch q→ℝ)
    (g : ∀ d:Id,Ch d→ℝ) (hg : ∀ d ψ,0≤g d ψ) {e : ℝ} (he : 0≤e)
    (hcomp : ∀ c∈J,∀ (d : Id) (h : q≤d) (ψ : Ch d), Induces h c ψ →
      GoldenGauss.PrimitiveOnCongruenceKernels ψ → f c≤g d ψ+e) :
    (∑ c∈J,f c)/(phi q:ℝ) ≤
      (∑ d∈conductors Q with d∣q,∑ ψ∈prim d,g d ψ)/(phi q:ℝ)+e := by
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
  choose D H C Hc Hp using exists_primitive_inducing q
  let F (c : Ch q) : (d : Id) × Ch d := ⟨D c,C c⟩
  let S:=(conductors Q).filter (·∣q)
  let T:=S.sigma prim
  let G (p : (d : Id) × Ch d):=g p.1 p.2
  have hsub : J.image F⊆T := by
    intro p hp; obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hp
    have hd0 : D c≠⊥ := by rintro h; exact hq (le_bot_iff.mp (h ▸ H c))
    have hd1 : D c≠⊤ := fun h=>hJ c hc ((induces_principal_iff (H c) (Hc c)).mpr
        ((primitive_principal_iff_top (Hp c)).mpr h))
    have hdv : D c∣q := Ideal.dvd_iff_le.mpr (H c)
    have hmem : D c∈conductors Q := Finset.mem_filter.mpr ⟨(mem_bounded hQ).mpr
      ⟨hd0,(normI_le_of_dvd hq hdv).trans hqQ⟩,norm_gt_one hd0 hd1⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hmem,hdv⟩,(mem_prim hd0 _).mpr (Hp c)⟩
  have hinj : Set.InjOn F J := fun a _ b _ hh=>induction_injective (a:=F a) (b:=F b) (H a) (H b) (Hc a) (Hc b) hh
  have hsum : ∑ c∈J,G (F c) ≤ ∑ d∈S,∑ ψ∈prim d,g d ψ := by
    rw [←Finset.sum_image hinj]; calc
      _ ≤ ∑ p∈T,G p := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>hg _ _)
      _ = _ := Finset.sum_sigma S prim G
  have hbound : ∑ c∈J,f c ≤ (∑ d∈S,∑ ψ∈prim d,g d ψ)+(∑ _c∈J,e) := by
    calc
      _ ≤ ∑ c∈J,(G (F c)+e) := Finset.sum_le_sum (fun c hc=>hcomp c hc _ (H c) _ (Hc c) (Hp c))
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hsum le_rfl
  calc
    _ ≤ ((∑ d∈S,∑ ψ∈prim d,g d ψ)+(∑ _c∈J,e))/(phi q:ℝ) :=
      div_le_div_of_nonneg_right hbound (Nat.cast_nonneg _)
    _ ≤ _ := by rw [add_div]; exact add_le_add le_rfl (nat_mean_bounded q hq J he)

theorem exchange_conductors {r s Q : ℝ} (tr : r+s=2) (nm : r*s= -1) (hr : 1<r) (hQ : 1≤Q)
    (S : Finset Id) (hS : ∀ q∈S,q≠⊥ ∧ normI q≤Q)
    (a : Id→ℝ) (ha : ∀ d,0≤a d) :
    (∑ q∈S,(∑ d∈conductors Q with d∣q,a d)/(phi q:ℝ)) ≤
    (CΦ*(1+Real.log Q))*(∑ d∈conductors Q,a d/(phi d:ℝ)) := by
  let B:=conductors Q
  have swap (q : Id) : (∑ d∈B with d∣q,a d)/(phi q:ℝ) =
      ∑ d∈B,if d∣q then a d*(phi q:ℝ)⁻¹ else 0 := by
    rw [div_eq_mul_inv,Finset.sum_mul,Finset.sum_filter]
  have hrow (d) (hm : d∈B) : (∑ q∈S,if d∣q then a d*(phi q:ℝ)⁻¹ else 0) ≤
      (CΦ*(1+Real.log Q))*(a d/(phi d:ℝ)) := by
    have hd := ((mem_bounded (zero_le_one.trans hQ)).mp (Finset.mem_filter.mp hm).1).1
    have H:=conductor_multiples tr nm hr hQ d hd (S.filter (d∣·)) (by
      intro q hq; obtain ⟨hq',hdv⟩:=Finset.mem_filter.mp hq; exact ⟨(hS q hq').1,(hS q hq').2,hdv⟩)
    rw [←Finset.sum_filter,←Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left H (ha d)).trans_eq (by ring)
  change (∑ q∈S,(∑ d∈B with d∣q,a d)/(phi q:ℝ)) ≤ _
  simp_rw [swap]; rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum hrow
end RootTwoDot.HinzConductorGrouping

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
open GoldenDirectSieve UniqueFactorizationMonoid
open HinzConductorGrouping HinzConductorMultiplicity HinzGeneralTotient HinzFiniteConductor
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
theorem switched_imprimitive_nonunit {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {q d : Ideal GI} (hq : q≠⊥) (h : q≤d) {χ : Ch q} {ψ : Ch d}
    (hc : Induces h χ ψ) :
    let x := σ r ξ*σ s ξ
    ‖switchedCharSum ht hn ξ hr hs x χ-switchedCharSum ht hn ξ hr hs x ψ‖ ≤
      principalNonunitMass ht hn ξ hr hs x q := by
  let x := σ r ξ*σ s ξ
  let A := paperA₀ ξ x
  let B := strictBox ht hn hr hs
  have hd : d≠⊥ := by rintro rfl; exact hq (le_bot_iff.mp h)
  let : Finite (GI ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  have hA (b : GZ) : 0≤A b := Finset.sum_nonneg (fun m hm=>rowWeight_nonneg hx hm b)
  dsimp only
  unfold switchedCharSum principalNonunitMass
  rw [←Finset.sum_sub_distrib,Finset.sum_filter]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b hb=>?_ ))
  by_cases hu : IsUnit (Ideal.Quotient.mk q b)
  · have he := induces_apply_unit h hc b hu
    simp [he,(quotient_unit_iff_ideal_coprime b q).mp hu]
  · have hnot := fun h => hu ((quotient_unit_iff_ideal_coprime b q).mpr h)
    simp only [ite_eq_left hnot,MulChar.map_nonunit χ hu,mul_zero,zero_sub,norm_neg,norm_mul]
    change ‖(A b:ℂ)‖ * ‖ψ (Ideal.Quotient.mk d b)‖≤A b
    rw [Complex.norm_of_nonneg (hA b)]
    exact mul_le_of_le_one_right (hA b) (HinzImprimitiveError.norm_char_le_one ψ _)


set_option maxHeartbeats 900000 in
noncomputable def switchedRestrictedCharSum {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (e : Ideal GI)
    {d : Ideal GI} (ψ : Ch d) : ℂ :=
  ∑ β∈strictBox ht hn hr hs with ¬IsCoprime (prin β) e,
    (paperA₀ ξ x β:ℂ)*ψ (Ideal.Quotient.mk d β)




set_option maxHeartbeats 900000 in
theorem switched_induction_subtract {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ)
    {q d : Ideal GI} (h : q≤d) {χ : Ch q} {ψ : Ch d} (hc : Induces h χ ψ) :
    switchedCharSum ht hn ξ hr hs x χ = switchedCharSum ht hn ξ hr hs x ψ -
      switchedRestrictedCharSum ht hn ξ hr hs x (quotI q d) ψ := by
  unfold switchedCharSum switchedRestrictedCharSum
  rw [Finset.sum_filter,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _=>?_ )
  have hq := quotI_spec h
  have htest : IsUnit (Ideal.Quotient.mk q b) ↔
      IsCoprime (prin b) d ∧ IsCoprime (prin b) (quotI q d) := by
    rw [quotient_unit_iff_ideal_coprime]
    exact (congrArg (IsCoprime (prin b)) hq).to_iff.trans IsCoprime.mul_right_iff
  by_cases hd : IsCoprime (prin b) d
  · by_cases he : IsCoprime (prin b) (quotI q d)
    · simp [he,induces_apply_unit h hc b (htest.mpr ⟨hd,he⟩)]
    · rw [MulChar.map_nonunit χ (fun h=>he (htest.mp h).2),mul_zero,ite_eq_left he,sub_self]
  · have hd' : ¬IsUnit (Ideal.Quotient.mk d b) := fun hu=>hd ((quotient_unit_iff_ideal_coprime b d).mp hu)
    have hq' : ¬IsUnit (Ideal.Quotient.mk q b) := fun hu=>hd (htest.mp hu).1
    rw [MulChar.map_nonunit χ hq',MulChar.map_nonunit ψ hd',mul_zero]
    simp

set_option maxHeartbeats 900000 in
theorem squarefree_conductor_weight_lift_to {Q : ℝ} (d : Ideal GI) (hd : d≠⊥)
    (S : Finset (Ideal GI)) (hS : ∀ q∈S,q≠⊥ ∧ normI q≤Q ∧ sf q ∧ d∣q)
    (E : Finset (Ideal GI)) (hE : S.image (fun q=>quotI q d) ⊆ E)
    (g : Ideal GI→ℝ) (hg : ∀ e,0≤g e) :
    ∑ q∈S,(weight 3 q/(phi q:ℝ))*g (quotI q d) ≤
      (weight 3 d/(phi d:ℝ))*(∑ e∈E,(weight 3 e/(phi e:ℝ))*g e) := by
  let F (q : Ideal GI) := quotI q d
  let a (q : Ideal GI) := weight 3 q/(phi q:ℝ)
  have ha (q : Ideal GI) : 0≤a q := by dsimp [a,weight]; positivity
  have he (q : Ideal GI) (hq : q∈S) : q=d*F q :=
    quotI_spec (Ideal.dvd_iff_le.mp (hS q hq).2.2.2)
  have hdv (q : Ideal GI) (hq : q∈S) : F q∣q := ⟨d,(he q hq).trans (mul_comm _ _)⟩
  have hf₀ (q : Ideal GI) (hq : q∈S) : F q≠⊥ := by
    intro hh
    exact (hS q hq).1 ((he q hq).trans (by rw [hh,←Ideal.zero_eq_bot,mul_zero]))
  have hi : Set.InjOn F S := fun q hq e he' hh =>
    (he q hq).trans ((congrArg (d*·) hh).trans (he e he').symm)
  have hrow (q : Ideal GI) (hq : q∈S) : a q≤a d*a (F q) := by
    have hf := hf₀ q hq
    have hφd : 0<(phi d:ℝ) := by exact_mod_cast phi_pos hd
    have hφf : 0<(phi (F q):ℝ) := by exact_mod_cast phi_pos hf
    have hφ := phi_supermultiplicative hd hf
    rw [show (phi (d*F q):ℝ)=(phi q:ℝ) from congrArg (fun I : Ideal GI=>(phi I:ℝ)) (he q hq).symm] at hφ
    have hw : weight 3 q = weight 3 d*weight 3 (F q) := by
      conv_lhs => rw [he q hq]
      simp only [weight,omegaI,normalizedFactors_mul hd hf,Multiset.card_add,pow_add]
    dsimp only [a]
    rw [hw]
    calc
      _ ≤ (weight 3 d*weight 3 (F q))/((phi d:ℝ)*(phi (F q):ℝ)) :=
        div_le_div_of_nonneg_left (by unfold weight; positivity) (mul_pos hφd hφf)
          hφ
      _ = _ := by ring
  calc
    _ ≤ ∑ q∈S,a d*(a (F q)*g (F q)) := Finset.sum_le_sum (fun q hq =>
      (mul_le_mul_of_nonneg_right (hrow q hq) (hg _)).trans_eq (mul_assoc _ _ _))
    _ = a d*(∑ e∈S.image F,a e*g e) := by rw [Finset.sum_image hi,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hE (fun e _ _=>mul_nonneg (ha e) (hg e))) (ha d)

set_option maxHeartbeats 900000 in
theorem squarefree_conductor_weight_lift {Q : ℝ} (hQ : 1≤Q) (d : Ideal GI) (hd : d≠⊥)
    (S : Finset (Ideal GI)) (hS : ∀ q∈S,q≠⊥ ∧ normI q≤Q ∧ sf q ∧ d∣q)
    (g : Ideal GI→ℝ) (hg : ∀ e,0≤g e) :
    ∑ q∈S,(weight 3 q/(phi q:ℝ))*g (quotI q d) ≤
      (weight 3 d/(phi d:ℝ))*(∑ e∈sfBounded Q,(weight 3 e/(phi e:ℝ))*g e) := by
  let F (q : Ideal GI) := quotI q d
  let a (q : Ideal GI) := weight 3 q/(phi q:ℝ)
  have ha (q : Ideal GI) : 0≤a q := by dsimp [a,weight]; positivity
  have he (q : Ideal GI) (hq : q∈S) : q=d*F q :=
    quotI_spec (Ideal.dvd_iff_le.mp (hS q hq).2.2.2)
  have hdv (q : Ideal GI) (hq : q∈S) : F q∣q := ⟨d,(he q hq).trans (mul_comm _ _)⟩
  have hf₀ (q : Ideal GI) (hq : q∈S) : F q≠⊥ := by
    intro hh
    exact (hS q hq).1 ((he q hq).trans (by rw [hh,←Ideal.zero_eq_bot,mul_zero]))
  have hF : S.image F⊆sfBounded Q := by
    intro e he'
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he'
    have hq' := hS q hq
    exact Finset.mem_filter.mpr
      ⟨(mem_bounded (zero_le_one.trans hQ)).mpr
        ⟨hf₀ q hq,(normI_le_of_dvd hq'.1 (hdv q hq)).trans hq'.2.1⟩,
        Multiset.nodup_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors (hf₀ q hq) hq'.1).mp
          (hdv q hq)) hq'.2.2.1⟩
  have hi : Set.InjOn F S := fun q hq e he' hh =>
    (he q hq).trans ((congrArg (d*·) hh).trans (he e he').symm)
  have hrow (q : Ideal GI) (hq : q∈S) : a q≤a d*a (F q) := by
    have hf := hf₀ q hq
    have hφd : 0<(phi d:ℝ) := by exact_mod_cast phi_pos hd
    have hφf : 0<(phi (F q):ℝ) := by exact_mod_cast phi_pos hf
    have hφ := phi_supermultiplicative hd hf
    rw [show (phi (d*F q):ℝ)=(phi q:ℝ) from congrArg (fun I : Ideal GI=>(phi I:ℝ)) (he q hq).symm] at hφ
    have hw : weight 3 q = weight 3 d*weight 3 (F q) := by
      conv_lhs => rw [he q hq]
      simp only [weight,omegaI,normalizedFactors_mul hd hf,Multiset.card_add,pow_add]
    dsimp only [a]
    rw [hw]
    calc
      _ ≤ (weight 3 d*weight 3 (F q))/((phi d:ℝ)*(phi (F q):ℝ)) :=
        div_le_div_of_nonneg_left (by unfold weight; positivity) (mul_pos hφd hφf)
          hφ
      _ = _ := by ring
  calc
    _ ≤ ∑ q∈S,a d*(a (F q)*g (F q)) := Finset.sum_le_sum (fun q hq =>
      (mul_le_mul_of_nonneg_right (hrow q hq) (hg _)).trans_eq (mul_assoc _ _ _))
    _ = a d*(∑ e∈S.image F,a e*g e) := by rw [Finset.sum_image hi,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hF (fun e _ _=>mul_nonneg (ha e) (hg e))) (ha d)

set_option maxHeartbeats 900000 in
theorem squarefree_conductor_weight_multiples {r s Q : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr : 1<r) (hQ : 1≤Q) (d : Ideal GI) (hd : d≠⊥)
    (S : Finset (Ideal GI)) (hS : ∀ q∈S,q≠⊥ ∧ normI q≤Q ∧ sf q ∧ d∣q) :
    ∑ q∈S,weight 3 q/(phi q:ℝ) ≤
      (CΦ*(1+Real.log Q))^3*(weight 3 d/(phi d:ℝ)) := by
  have h := squarefree_conductor_weight_lift hQ d hd S hS (fun _=>1) (fun _=>zero_le_one)
  simp only [mul_one] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (sf_totient_color_log ht hn hr hQ (m:=3) (by norm_num))
    (show 0≤weight 3 d/(phi d:ℝ) by unfold weight; positivity)).trans_eq (mul_comm _ _))

set_option maxHeartbeats 900000 in
noncomputable def switchedPrimitiveMean {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x Q : ℝ) : ℝ :=
  ∑ d∈((conductors Q).filter sf), (weight 3 d/(phi d:ℝ))*(∑ ψ∈prim d,‖switchedCharSum ht hn ξ hr hs x ψ‖)



set_option maxHeartbeats 900000 in
noncomputable def switchedRestrictedPrimitiveMean {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x Q : ℝ) (e : Ideal GI) : ℝ :=
  ∑ d∈((conductors Q).filter sf),(weight 3 d/(phi d:ℝ))*(∑ ψ∈prim d,‖switchedRestrictedCharSum ht hn ξ hr hs x e ψ‖)




set_option maxHeartbeats 900000 in
theorem switched_sigma_four_primitive_reduction {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr1 : 1<r) (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (z : ℝ) (hz : 1≤z) :
    let x := σ r ξ*σ s ξ
    let Q := z^2
    paperSigmaFourCombined ht hn ξ hr hs x z ≤
      (CΦ*(1+Real.log Q))^3 * switchedPrimitiveMean ht hn ξ hr hs x Q +
        ∑ e∈selbergBigLevel ξ z,(weight 3 e/(phi e:ℝ))*switchedRestrictedPrimitiveMean ht hn ξ hr hs x Q e := by
  let x := σ r ξ*σ s ξ
  let Q := z^2
  let S := selbergBigLevel ξ z
  let T := (conductors Q).filter sf
  let a (q : Ideal GI) := weight 3 q/(phi q:ℝ)
  let g0 (d : Ideal GI) := ∑ ψ∈prim d,‖switchedCharSum ht hn ξ hr hs x ψ‖
  let g1 (d e : Ideal GI) := ∑ ψ∈prim d,‖switchedRestrictedCharSum ht hn ξ hr hs x e ψ‖
  let H := (CΦ*(1+Real.log Q))^3
  have ha (q : Ideal GI) : 0≤a q := by dsimp [a,weight]; positivity
  have h0 (d : Ideal GI) : 0≤g0 d := Finset.sum_nonneg (fun ψ _=>norm_nonneg _)
  have h1 (d e : Ideal GI) : 0≤g1 d e := Finset.sum_nonneg (fun ψ _=>norm_nonneg _)
  have hQ : 1≤Q := one_le_pow₀ hz
  have hS (q : Ideal GI) (hq : q∈S) : q≠⊥ ∧ normI q≤Q ∧ sf q :=
    ⟨(selberg_big_squarefree hq).1,(mem_selbergBigLevel.mp hq).2,(selberg_big_squarefree hq).2⟩
  have hrow (q : Ideal GI) (hq : q∈S) :
      nonprincipalCharMass ht hn ξ hr hs x q/(phi q:ℝ) ≤
      (∑ d∈T with d∣q,(g0 d+g1 d (quotI q d)))/(phi q:ℝ) := by
    obtain ⟨hq₀,hqN,_⟩ := hS q hq
    let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq₀
    let : Fintype (GI ⧸ q) := Fintype.ofFinite _
    let : Fintype (Ch q) := Fintype.ofFinite _
    let J := Finset.univ.erase (1:Ch q)
    let f (χ : Ch q) := ‖switchedCharSum ht hn ξ hr hs x χ‖
    let g (d : Ideal GI) (ψ : Ch d) := ‖switchedCharSum ht hn ξ hr hs x ψ‖+
      ‖switchedRestrictedCharSum ht hn ξ hr hs x (quotI q d) ψ‖
    have hf : ∀ c∈J,∀ d : Ideal GI,∀ h:q≤d,∀ ψ:Ch d, Induces h c ψ →
        GoldenGauss.PrimitiveOnCongruenceKernels ψ → f c≤g d ψ+0 := by
      intro c hc d h ψ he hp
      dsimp only [f,g]
      rw [switched_induction_subtract ht hn ξ hr hs x h he,add_zero]
      exact norm_sub_le _ _
    have h := HinzConductorGrouping.row hq₀ (zero_le_one.trans hQ) hqN J
      (fun χ hχ => (Finset.mem_erase.mp hχ).1) f g
      (fun d ψ=>add_nonneg (norm_nonneg _) (norm_nonneg _)) (le_refl (0:ℝ)) hf
    rw [nonprincipalCharMass,dite_eq_left hq₀]
    have hEq : ((conductors Q).filter (fun d=>d∣q)) = (T.filter (fun d=>d∣q)) := by
      ext d
      simp only [T,Finset.mem_filter]
      refine ⟨fun ⟨hm,hd⟩ => ⟨⟨hm,?_⟩,hd⟩,fun ⟨⟨hm,_⟩,hd⟩=>⟨hm,hd⟩⟩
      have hd₀ := ((mem_bounded (zero_le_one.trans hQ)).mp (Finset.mem_filter.mp hm).1).1
      exact Multiset.nodup_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors hd₀ hq₀).mp hd) (hS q hq).2.2
    rw [hEq] at h
    simpa only [f,g,J,g0,g1,Finset.sum_add_distrib,add_zero] using h
  have hCol (d : Ideal GI) (hd : d∈T) :
      (∑ q∈S with d∣q,a q*(g0 d+g1 d (quotI q d))) ≤
      H*(a d*g0 d)+a d*(∑ e∈S,a e*g1 d e) := by
    have hd' : d∈conductors Q := (Finset.mem_filter.mp hd).1
    have hd₀ := ((mem_bounded (zero_le_one.trans hQ)).mp (Finset.mem_filter.mp hd').1).1
    let R := S.filter (d∣·)
    have hR (q : Ideal GI) (hq : q∈R) : q≠⊥ ∧ normI q≤Q ∧ sf q ∧ d∣q := by
      obtain ⟨hq,hqd⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0,hN,hsf⟩ := hS q hq
      exact ⟨h0,hN,hsf,hqd⟩
    have hm := squarefree_conductor_weight_multiples ht hn hr1 hQ d hd₀ R hR
    have hE : R.image (fun q=>quotI q d) ⊆ S := by
      intro e he
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
      have hh := hR q hq
      have hq' : q∈S := (Finset.mem_filter.mp hq).1
      have hdv : quotI q d ∣ q :=
        ⟨d,(quotI_spec (Ideal.dvd_iff_le.mp hh.2.2.2)).trans (mul_comm _ _)⟩
      exact mem_selbergBigLevel.mpr
        ⟨hdv.trans (mem_selbergBigLevel.mp hq').1,(normI_le_of_dvd hh.1 hdv).trans hh.2.1⟩
    have hlift := squarefree_conductor_weight_lift_to d hd₀ R hR S hE (g1 d) (h1 d)
    change (∑ q∈R,a q)≤H*a d at hm
    change (∑ q∈R,a q*g1 d (quotI q d))≤a d*(∑ e∈S,a e*g1 d e) at hlift
    change (∑ q∈R,a q*(g0 d+g1 d (quotI q d)))≤_
    simp_rw [mul_add,Finset.sum_add_distrib]
    rw [←Finset.sum_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_right hm (h0 d)).trans_eq (mul_assoc _ _ _)) hlift
  apply (paperSigmaFourCombined_le_majorant ht hn ξ hr hs x z).trans
  rw [paperSigmaFour_eq]
  change (∑ q∈S,a q*nonprincipalCharMass ht hn ξ hr hs x q)≤_
  calc
    _ ≤ ∑ q∈S,a q*(∑ d∈T with d∣q,(g0 d+g1 d (quotI q d))) := by
      refine Finset.sum_le_sum (fun q hq=>?_ )
      have h := mul_le_mul_of_nonneg_left (hrow q hq) (show 0≤weight 3 q by unfold weight; positivity)
      dsimp only [a]
      rwa [←mul_div_assoc,←mul_div_assoc,mul_div_right_comm,mul_div_right_comm] at h
    _ = ∑ d∈T,∑ q∈S with d∣q,a q*(g0 d+g1 d (quotI q d)) := by
      simp_rw [Finset.sum_filter,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun d _=>Finset.sum_congr rfl (fun q _=>by split_ifs <;> simp))
    _ ≤ ∑ d∈T,(H*(a d*g0 d)+a d*(∑ e∈S,a e*g1 d e)) :=
      Finset.sum_le_sum hCol
    _ = _ := by
      change _=H*(∑ d∈T,a d*g0 d)+∑ e∈S,a e*(∑ d∈T,a d*g1 d e)
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun e _=>Finset.sum_congr rfl (fun d _=>by ring))


end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
theorem pairIdeal_injOn {ξ : GZ} {x : ℝ} (hx : 1<x) :
    Set.InjOn pairIdeal (paperPairs ξ x) := by
  intro a ha b hb he
  have ha' := (mem_paperPairs hx).mp ha
  have hb' := (mem_paperPairs hx).mp hb
  have hp : a.1∣b.1*b.2 := ⟨a.2,he.symm⟩
  rcases (ha'.1.dvd_mul.mp hp) with h | h
  · have h₁ : a.1=b.1 := associated_iff_eq.mp ((ha'.1.dvd_prime_iff_associated hb'.1).mp h)
    exact Prod.ext h₁ (mul_left_cancel₀ hb'.1.ne_zero (by simpa only [pairIdeal,h₁] using he))
  · have h₁ : a.1=b.2 := associated_iff_eq.mp ((ha'.1.dvd_prime_iff_associated hb'.2.1).mp h)
    have h₂ := ha'.2.2.2.1
    rw [h₁] at h₂
    exact False.elim ((not_lt_of_ge hb'.2.2.2.2.1) h₂)

set_option maxHeartbeats 900000 in
theorem paperPair_norm_power_band {ξ : GZ} {x : ℝ} (hx : 1<x) {m : Pair} (hm : m∈paperPairs ξ x) :
    x^(13/30:ℝ)≤normI (pairIdeal m) ∧ normI (pairIdeal m)<x^(2/3:ℝ) := by
  have hx0 := zero_lt_one.trans hx
  have ha := (mem_paperPairs hx).mp hm
  have hp := zero_lt_one.trans_le (normI_ge_one ha.1.ne_zero)
  have hq := zero_lt_one.trans_le (normI_ge_one ha.2.1.ne_zero)
  have h₀ : x^(1/10:ℝ)*x^(1/3:ℝ)=x^(13/30:ℝ) := by
    rw [←Real.rpow_add hx0]; congr 1; norm_num
  have hN : normI (pairIdeal m)=normI m.1*normI m.2 := normI_mul _ _
  constructor
  · rw [←h₀,hN]
    exact mul_le_mul ha.2.2.1 ha.2.2.2.2.1 (Real.rpow_nonneg hx0.le _) hp.le
  · have hY := paperPair_quotient_area_lower hx hm
    have hN0 := mul_pos hp hq
    have hh : (x^(1/3:ℝ))*normI (pairIdeal m)<x := (lt_div_iff₀ (hN ▸ hN0)).mp hY
    have hpow : x^(1/3:ℝ)*x^(2/3:ℝ)=x := by rw [←Real.rpow_add hx0,show (1/3:ℝ)+2/3=1 by norm_num,Real.rpow_one]
    exact lt_of_mul_lt_mul_left (hh.trans_eq hpow.symm) (Real.rpow_nonneg hx0.le _)

set_option maxHeartbeats 900000 in
theorem paperPair_log_third {ξ : GZ} {x : ℝ} (hx : 1<x) {m : Pair} (hm : m∈paperPairs ξ x) :
    Real.log x/3<Real.log (x/normI (pairIdeal m)) := by
  have hN := normI_ge_one (pair_norm_lt hx hm).1
  have h := Real.log_lt_log (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)
    (paperPair_quotient_area_lower hx hm)
  rw [Real.log_rpow (zero_lt_one.trans hx)] at h
  linarith



set_option maxHeartbeats 900000 in
theorem strictBox_closed_cutoff {r s W H : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hW : 0<W) (hH : 0<H) :
    ∃ u v : ℝ, u≤W ∧ v≤H ∧ strictBox ht hn hW hH=cutoffPoints ht hn 0 0 hW hH u v := by
  let S := strictBox ht hn hW hH
  by_cases hS : S.Nonempty
  · let u := S.sup' hS (σ r)
    let v := S.sup' hS (σ s)
    obtain ⟨b,hb,hr⟩ := Finset.exists_mem_eq_sup' hS (σ r)
    obtain ⟨c,hc,hs⟩ := Finset.exists_mem_eq_sup' hS (σ s)
    have hu : u<W := by simpa only [u,hr] using (mem_strictBox ht hn hW hH |>.mp hb).2.1
    have hv : v<H := by simpa only [v,hs] using (mem_strictBox ht hn hW hH |>.mp hc).2.2.2
    refine ⟨u,v,hu.le,hv.le,?_⟩
    ext b
    rw [cutoffPoints,Finset.mem_filter,mem_cellPoints,inCell,zero_add,zero_add]
    constructor
    · intro hb
      obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox ht hn hW hH).mp hb
      exact ⟨⟨h1,h2.le,h3,h4.le⟩, Finset.le_sup' _ hb,Finset.le_sup' _ hb⟩
    · rintro ⟨⟨h1,_,h2,_⟩,h3,h4⟩
      exact (mem_strictBox ht hn hW hH).mpr ⟨h1,h3.trans_lt hu,h2,h4.trans_lt hv⟩
  · refine ⟨0,0,hW.le,hH.le,?_⟩
    change S=_
    rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    symm
    refine Finset.eq_empty_iff_forall_notMem.mpr (fun b hb=>?_ )
    have h := (Finset.mem_filter.mp hb)
    have h' := (mem_cellPoints ht hn hW hH b).mp h.1
    exact (not_lt_of_ge h.2.1) (by simpa [inCell] using h'.1)

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzConductorGrouping
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
noncomputable def strictBoxLambdaChar {r s W H : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hW : 0<W) (hH : 0<H) {q : Ideal GI} (χ : Ch q) : ℂ :=
  ∑ β∈strictBox ht hn hW hH,(lambdaI (prin β):ℂ)*χ (Ideal.Quotient.mk q β)

set_option maxHeartbeats 900000 in
theorem switched_twisted_row_quotient {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (m : Pair) (a : GZ)
    (hI : pairIdeal m≠⊥) (ha : prin a=pairIdeal m) (haR : 0<σ r a) (haS : 0<σ s a)
    {q : Ideal GI} (χ : Ch q) :
    (∑ β∈strictBox ht hn hr hs,(rowWeight x m β:ℂ)*χ (Ideal.Quotient.mk q β)) =
      χ (Ideal.Quotient.mk q a)*
        strictBoxLambdaChar ht hn (div_pos hr haR) (div_pos hs haS) χ /
          (Real.log (x/normI (pairIdeal m)):ℂ) := by
  let B := strictBox ht hn hr hs
  let U := quotientBox ht hn hr hs a
  let f (η : GZ) := a*η
  let F (β : GZ) : ℂ := (lambdaI (quotI (prin β) (pairIdeal m))/Real.log (x/normI (pairIdeal m)):ℝ)*
    χ (Ideal.Quotient.mk q β)
  have ha0 : a≠0 := fun h => hI (ha.symm.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hbij : U.image f = B.filter (fun β=>pairIdeal m∣prin β) := by
    ext β
    rw [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨η,hη,rfl⟩
      refine ⟨(mem_quotientBox ht hn hr hs haR haS).mp hη,⟨prin η,?_⟩⟩
      rw [show prin (a*η)=prin a*prin η from (Ideal.span_singleton_mul_span_singleton _ _).symm,ha]
    · rintro ⟨hβ,hd⟩
      have hb : β∈prin a := by
        rw [ha]
        exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hd)
      obtain ⟨η,rfl⟩ := Ideal.mem_span_singleton.mp hb
      exact ⟨η,(mem_quotientBox ht hn hr hs haR haS).mpr hβ,rfl⟩
  have hInj : Function.Injective f := fun _ _ h=>mul_left_cancel₀ ha0 h
  calc
    _ = ∑ β∈B.filter (fun β=>pairIdeal m∣prin β),F β := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun β _=>?_ )
      by_cases h : pairIdeal m∣prin β <;> simp [rowWeight,F,h]
    _ = ∑ η∈U,F (f η) := by rw [←hbij,Finset.sum_image hInj.injOn]
    _ = _ := by
      have hU : U=strictBox ht hn (div_pos hr haR) (div_pos hs haS) := by dsimp only [U]; rw [quotientBox,dite_eq_left haR,dite_eq_left haS]
      rw [strictBoxLambdaChar,←hU,Finset.mul_sum,Finset.sum_div]
      refine Finset.sum_congr rfl (fun η _=>?_ )
      have hQ : quotI (prin (f η)) (pairIdeal m)=prin η :=
        (congrArg (quotI (prin (f η))) ha).symm.trans (HinzTypeIIReindex.quotient_prin ha0)
      dsimp only [F]
      rw [hQ,Complex.ofReal_div,show f η=a*η from rfl,map_mul,map_mul]
      ring



set_option maxHeartbeats 900000 in
def SwitchPrimitiveLambdaSW : Prop :=
  ∀ B C : ℕ, ∃ K X : ℝ, 0<K ∧ 1≤X ∧
    ∀ {r s W H : ℝ} (ht : r+s=2) (hn : r*s= -1), 1<r →
      ∀ (hW : 0<W) (hH : 0<H), X≤W*H → W+H≤4*Real.sqrt (W*H) →
      ∀ (q : Ideal GI) (χ : Ch q), q≠⊥ → 1<normI q → normI q≤(1+Real.log (W*H))^B →
        GoldenGauss.PrimitiveOnCongruenceKernels χ →
        ‖strictBoxLambdaChar ht hn hW hH χ‖≤K*(W*H)/(1+Real.log (W*H))^C

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzBilinearIdeal HinzTypeIIBlock HinzTypeIIReindex HinzTypeIIBudget HinzTypeIILogSaving
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 1200000 in
noncomputable def switchPairBlock {r s W H : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hw : 0<W) (hh : 0<H) (I : Finset Id) (χ : GI→ℂ) : ℂ :=
  ∑ n∈strictBox ht hn hw hh,∑ j∈I,
    if j∣prin n then (lambdaI (quotI (prin n) j)/Real.log (W*H/normI j):ℝ)*(χ n:ℂ)
    else 0

set_option maxHeartbeats 1200000 in
noncomputable def switchPairCoeff (x : ℝ) (a : GI) : ℂ :=
  ((Real.log (x/normI (prin a)))⁻¹:ℝ)

set_option maxHeartbeats 1200000 in
theorem switchPairBlock_factor {ι : Type*} [Fintype ι] (F : Family ι)
    {r s W H M : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hM : 0<M)
    (hW : 0<W) (hH : 0<H) (I : Finset Id) (hI : ∀ j∈I,j≠⊥ ∧ M/2≤normI j ∧ normI j≤M) :
    ∃ u v : ℝ, ∀ p : Index F,
      switchPairBlock ht hn hW hH I (char F p) =
      hypSum F (aSupport ht hn hr hM I hI) (bSupport ht hn hM hW hH)
        (switchPairCoeff (W*H)) aCoeff p (u,v) := by
  obtain ⟨u,v,hu,hv,hBox⟩ := strictBox_closed_cutoff ht hn hW hH
  refine ⟨u,v,?_⟩
  intro p
  let rep := HinzTypeIIBlock.rep ht hn hr
  have hinj : Set.InjOn rep I := by
    intro a ha b hb he
    exact (rep_spec ht hn hr (hI a ha).1).1.symm.trans
      ((congrArg prin he).trans (rep_spec ht hn hr (hI b hb).1).1)
  unfold switchPairBlock hypSum HinzBilinearAux.boxSum
  rw [hBox,Finset.sum_comm]
  change (∑ j∈I, _) = ∑ a∈I.image rep, _
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun j hj=>?_ )
  obtain ⟨hj0,hj1,hj2⟩ := hI j hj
  have hpr : prin (rep j)=j := (rep_spec ht hn hr hj0).1
  have hA0 : rep j≠0 := by rintro h; rw [h] at hpr; exact hj0 (hpr.symm.trans (Ideal.span_singleton_eq_bot.mpr rfl))
  have hdiv (b : GI) : j∣prin b ↔ b∈j := by rw [Ideal.dvd_iff_le,prin,Ideal.span_singleton_le_iff_mem]
  simp_rw [hdiv]
  rw [←Finset.sum_filter]
  rw [raw_fiber ht hn hr hM hW hH hj0 hj1 hj2 hu hv]
  refine Finset.sum_congr rfl (fun b _=>?_ )
  by_cases hB : σ r (rep j*b)≤u ∧ σ s (rep j*b)≤v
  · have he : quotI (prin (rep j*b)) j=prin b :=
      (congrArg (quotI (prin (rep j*b))) hpr).symm.trans (quotient_prin hA0)
    have hC : HinzBilinearAux.emb r (rep j*b)≤u ∧ HinzBilinearAux.emb s (rep j*b)≤v := hB
    change (if σ r (rep j*b)≤u ∧ σ s (rep j*b)≤v then
      (lambdaI (quotI (prin (rep j*b)) j)/Real.log (W*H/normI j):ℝ)*char F p (rep j*b) else 0)=_
    rw [ite_eq_left hB,he,ite_eq_left hC,switchPairCoeff,aCoeff,hpr]
    push_cast
    ring
  · have hC : ¬(HinzBilinearAux.emb r (rep j*b)≤u ∧ HinzBilinearAux.emb s (rep j*b)≤v) := hB
    change (if σ r (rep j*b)≤u ∧ σ s (rep j*b)≤v then
      (lambdaI (quotI (prin (rep j*b)) j)/Real.log (W*H/normI j):ℝ)*char F p (rep j*b) else 0)=_
    rw [ite_eq_right hB,ite_eq_right hC]

set_option maxHeartbeats 1200000 in
theorem switch_block_rhs_energy {r s W H M : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hW : 0<W) (hH : 0<H) (hM : 1≤M) (hL : M≤W*H) :
    let Y := (W*H)/M
    let L := 1+Real.log (W*H)
    let B := bSupport ht hn (zero_lt_one.trans_le hM) hW hH
    (∑ b∈B.S,‖aCoeff b‖^2)≤HinzTypeIILogSaving.C^2*Y*L^4 := by
  let x := W*H
  let Y := x/M
  let L := 1+Real.log x
  let hM₀ := zero_lt_one.trans_le hM
  let B := bSupport ht hn hM₀ hW hH
  have hx := hM.trans hL
  have hY : 1≤Y := (one_le_div hM₀).mpr hL
  have hYx : Y≤x := div_le_self (zero_le_one.trans hx) hM
  have hLog : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hx]
  have hArea : B.X*B.Y=12*Y := by rw [show B.X*B.Y=12*(W*H)/M from size_bSupport ht hn hM₀ hW hH]; dsimp [Y,x]; ring
  have hCard : (B.S.card:ℝ)≤13*Y := by
    have h := rectangle_pack (L:=0) (V:=0) ht hn (W:=B.X) (H:=B.Y) B.hx.le B.hy B.S (by
      intro b hb
      obtain ⟨hb1,hb2,hb3,hb4⟩ := B.inside b hb
      exact ⟨hb1.le,by rw [zero_add]; exact hb3,hb2.le,by rw [zero_add]; exact hb4⟩)
    rw [hArea] at h
    have hh : (B.S.card:ℝ)≤(⌊12*Y⌋₊:ℝ)+1 := by exact_mod_cast h
    linarith [Nat.floor_le (show 0≤12*Y by positivity)]
  have hN (b : GI) (hb : b∈B.S) : prin b≠⊥ ∧ normI (prin b)≤12*Y := by
    obtain ⟨hr,hs,hW,hH⟩ := B.inside b hb
    have hb0 : b≠0 := by rintro rfl; simp [HinzBilinearAux.emb] at hr
    refine ⟨prin_ne hb0,?_⟩
    rw [norm_prin ht hn hr.le hs.le,←hArea]
    exact mul_le_mul hW hH hs.le B.hx.le
  have h12 : Real.log (12*Y)≤12*L := by
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hY).ne']
    have hlog := Real.log_le_log (zero_lt_one.trans_le hY) hYx
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)
    dsimp [L]
    linarith [Real.log_nonneg hx]
  have hpt (b : GI) (hb : b∈B.S) : ‖aCoeff b‖≤12*L := by
    simp only [aCoeff,Complex.norm_real,Real.norm_eq_abs]
    exact ((abs_lambdaI_le_log (hN b hb).1).trans (Real.log_le_log
      (zero_lt_one.trans_le (normI_ge_one (hN b hb).1)) (hN b hb).2)).trans h12
  calc
    _ ≤ ∑ _b∈B.S,(12*L)^2 := Finset.sum_le_sum (fun b hb=>pow_le_pow_left₀ (norm_nonneg _) (hpt b hb) 2)
    _ = (B.S.card:ℝ)*(12*L)^2 := by simp
    _ ≤ (13*Y)*(12*L)^2 := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)
    _ ≤ _ := by
      have hC := const_bounds.2.1
      have hl := pow_le_pow_right₀ hLog (show (2:ℕ)≤4 by norm_num)
      have hN : (1872:ℝ)≤HinzTypeIILogSaving.C^2 := (by norm_num : (1872:ℝ)≤1000000).trans hC
      have h := mul_le_mul (mul_le_mul_of_nonneg_right hN (zero_le_one.trans hY)) hl
        (sq_nonneg _) (by positivity : 0≤HinzTypeIILogSaving.C^2*Y)
      convert h using 1
      ring


set_option maxHeartbeats 1200000 in
theorem switch_block_lhs_energy {r s M x : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hM : 1≤M) (hx : M≤x)
    (I : Finset Id) (hI : ∀ j∈I,j≠⊥ ∧ M/2≤normI j ∧ normI j≤M)
    (hlog : ∀ j∈I,1≤Real.log (x/normI j)) :
    let A := aSupport ht hn hr (zero_lt_one.trans_le hM) I hI
    (∑ a∈A.S,‖switchPairCoeff x a‖^2)≤HinzTypeIILogSaving.C^2*M*(1+Real.log x)^2 := by
  let A := aSupport ht hn hr (zero_lt_one.trans_le hM) I hI
  have hCard : (A.S.card:ℝ)≤4*M := by
    have h1 : A.S.card≤I.card := Finset.card_image_le
    have h := nonzero_ideal_count_le ht hn hr (zero_lt_one.trans_le hM) I
      (fun j hj=>⟨(hI j hj).1,(hI j hj).2.2⟩)
    have hh : (A.S.card:ℝ)≤(⌊3*M⌋₊:ℝ)+1 := by exact_mod_cast h1.trans h
    linarith [Nat.floor_le (by positivity : 0≤3*M)]
  have hc (b : GI) (hb : b∈A.S) : ‖switchPairCoeff x b‖≤1 := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    rw [switchPairCoeff,(rep_spec ht hn hr (hI j hj).1).1,Complex.norm_of_nonneg
      (inv_nonneg.mpr (zero_le_one.trans (hlog j hj)))]
    exact inv_le_one_of_one_le₀ (hlog j hj)
  have hL : 1≤1+Real.log x := by linarith [Real.log_nonneg (hM.trans hx)]
  calc
    _ ≤ ∑ _a∈A.S,(1:ℝ) := Finset.sum_le_sum (fun b hb=>by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hc b hb) 2)
    _ = A.S.card := by simp
    _ ≤ 4*M := hCard
    _ ≤ _ := by
      have hC : (4:ℝ)≤HinzTypeIILogSaving.C^2 := (by norm_num : (4:ℝ)≤1000000).trans const_bounds.2.1
      exact (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hM)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))




set_option maxHeartbeats 1200000 in
theorem switch_pair_block_high_conductor {ι : Type*} [Fintype ι] (F : Family ι)
    {r s W H M P T : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hW : 0<W) (hH : 0<H) (hM : 1≤M) (hMX : M≤W*H) (hT : 0<T)
    (hPl : T≤P) (hPh : P≤Real.sqrt (W*H)/T) (hQ : (F.Q:ℝ)≤2*P)
    (hMl : M*T^2≤2*(W*H)) (hYl : (W*H)/M*T^2≤2*(W*H))
    (hBand : ∀ i,P≤HinzBilinearIdeal.absNorm F i)
    (I : Finset Id) (hI : ∀ j∈I,j≠⊥ ∧ M/2≤normI j ∧ normI j≤M)
    (hlog : ∀ j∈I,1≤Real.log (W*H/normI j)) :
    (∑ p : Index F, (HinzBilinearIdeal.phi F p.1)⁻¹*‖switchPairBlock ht hn hW hH I (char F p)‖)≤
      6*HinzTypeIILogSaving.C^6*(1+Real.log (W*H))^5*(W*H)/T := by
  let x:=W*H
  let L:=1+Real.log x
  let Y:=x/M
  let hm:=zero_lt_one.trans_le hM
  let A:=aSupport ht hn hr hm I hI
  let B:=bSupport ht hn hm hW hH
  have hP := hT.trans_le hPl
  have hx1 := hM.trans hMX
  have hx0 := zero_lt_one.trans_le hx1
  have hy1 : 1≤Y := (one_le_div hm).mpr hMX
  have hxy : M*Y=x := by dsimp [Y]; field_simp
  have hl : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hx1]
  have haArea : A.X*A.Y=6*M := size_aSupport ht hn hr hm I hI
  have hbArea : B.X*B.Y=12*Y := by rw [size_bSupport]; dsimp [Y,x]; ring
  have hV : (A.X*B.X)*(A.Y*B.Y)=72*x := by
    rw [show (A.X*B.X)*(A.Y*B.Y)=(A.X*A.Y)*(B.X*B.Y) by ring,haArea,hbArea]
    linarith [congrArg (fun t:ℝ=>72*t) hxy]
  obtain ⟨N,hNn,hNb,hNl⟩ := fourier_length hx1
  let : NeZero N := ⟨hNn⟩
  have hraw := dyadic_ideal_bilinear_max F ht hn hr A B (switchPairCoeff x) aCoeff N
    (by simpa only [hV] using hNb) P hP hBand
  obtain ⟨u,v,hfact⟩ := switchPairBlock_factor F ht hn hr hm hW hH I hI
  have hk (S : Support r s) : 0≤sieveK F S := by unfold sieveK; positivity
  have hc := const_bounds
  have hq1 := sieveK_le F A rfl hP.le hQ hM (by rw [haArea]; linarith)
  have hq2 := sieveK_le F B rfl hP.le hQ hy1 hbArea.le
  have hn1 : (1:ℝ)≤N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hNn
  refine (Finset.sum_le_sum (fun p _=>?_)).trans (hraw.trans ?_)
  · rw [hfact p]
    apply mul_le_mul_of_nonneg_left _ (by unfold HinzBilinearIdeal.phi; positivity)
    exact le_ciSup (HinzBilinearAux.finite_boxSum_norm _ _ _ _ _).bddAbove (u,v)
  · unfold result
    apply normalize hP hm (zero_lt_one.trans_le hy1) hT hl hxy hPl hPh hMl hYl
      (hk A) (hk B) (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
      (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (by linarith [Real.log_nonneg hn1])
    · exact hq1.trans (mul_le_mul_of_nonneg_right hc.2.1 (by positivity))
    · exact hq2.trans (mul_le_mul_of_nonneg_right hc.2.1 (by positivity))
    · exact switch_block_lhs_energy ht hn hr hM hMX I hI hlog
    · exact switch_block_rhs_energy ht hn hW hH hM hMX
    · exact hNl.trans (mul_le_mul_of_nonneg_right hc.2.2.1 (zero_le_one.trans hl))


end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzPrimitivePrimeConditional
open HinzHighConductor HinzVaughan HinzDivisorMoment HinzHighPrimeMean HinzScalarPrimeInputs GoldenTypeI
open GoldenModulus (GMod)
open scoped Classical BigOperators




theorem all_primitive_prime_mean (sw : NonprincipalPrimeSW) (A : ℕ) :
    ∃ C X₀ : ℝ, 0<C ∧ 1≤X₀ ∧
    ∀ {r s W H Q : ℝ} (tr : r+s=2) (nm : r*s= -1), 1<r →
    ∀ (hw : 0<W) (hh : 0<H), X₀≤W*H → 2≤1+Real.log (W*H) → 1≤Q →
      Q≤Real.sqrt (W*H)/(1+Real.log (W*H))^(5*A+37) →
    ∀ (D : Finset GI), (∀ d∈D,d≠0 ∧ 1<normI (prin d) ∧ normI (prin d)≤Q) →
      (D:Set GI).InjOn prin → ∀ (J : ∀ d : GI,Finset (MulChar (GMod d) ℂ)),
      (∀ d∈D,∀ χ∈J d,GoldenGauss.PrimitiveOnCongruenceKernels χ) →
      (∑ d∈D,(∑ χ∈J d,pmax tr nm hw hh χ)/(Nat.card (GMod d)ˣ:ℝ)) ≤
      C*(W*H)/(1+Real.log (W*H))^A := by
  let T:=A+8
  obtain ⟨K,X₀,hK,hX₀,hsw⟩:=sw T (A+T)
  let HC:=highConstant A+16*c₀
  refine ⟨4*K+|HC|,X₀,by positivity,hX₀,?_⟩
  intro r s W H Q tr nm hr hw hh hx hL hQ hQ' D hd hi J hJ
  let x:=W*H
  let L:=1+Real.log x
  let small (d : GI):=normI (prin d)<2*L^(A+7)
  let S:=D.filter small
  let B:=D.filter (fun d=>¬small d)
  let f (d : GI):=(∑ χ∈J d,pmax tr nm hw hh χ)/(Nat.card (GMod d)ˣ:ℝ)
  have hl : 1≤L := by linarith
  have hp := zero_lt_one.trans_le hl
  have hx1 : 1≤x := hX₀.trans hx
  have hpow : 2*L^(A+7)≤L^T := by
    have h:=mul_le_mul_of_nonneg_right hL (pow_nonneg hp.le (A+7))
    change _≤L^(A+7+1)
    rw [pow_succ L (A+7),mul_comm (L^(A+7)) L]; exact h
  have P {d} (hm : d∈S) : d∈D ∧ normI (prin d)≤L^T :=
    ⟨(Finset.mem_filter.mp hm).1,le_trans (le_of_lt (Finset.mem_filter.mp hm).2) hpow⟩
  have hmax (d) (hm : d∈S) (χ) (hχ : χ∈J d) : pmax tr nm hw hh χ≤K*x/L^(A+T) := by
    apply ciSup_le; intro z
    have hpr:=hJ d (P hm).1 χ hχ
    have hne : χ≠1 := by
      intro he
      have hd' : prin d=⊤:= (HinzConductorCases.primitive_principal_iff_top hpr).mp he
      have htop : normI (prin d)=1 := by simp [hd',normI]
      have ht:=(hd d (P hm).1).2.1; linarith
    exact hsw tr nm hr hw hh hx (prin d) χ (prin_ne (hd d (P hm).1).1) (hd d (P hm).1).2.1 (P hm).2 hne hpr z
  have hsingle (d) (hm : d∈S) : f d ≤ K*x/L^(A+T) :=
    mean_bounded (hd d (P hm).1).1 _ _ (by have hx':=zero_lt_one.trans_le hx1; positivity) (hmax d hm)
  have hsCard:=(count_moduli tr nm hr (pow_pos hp T) S (fun d hm=>⟨(hd d (P hm).1).1,(P hm).2⟩)
    (hi.mono (Finset.filter_subset _ _)))
  have hsCard' : (S.card:ℝ) ≤ 4*L^T := hsCard.trans (by linarith [one_le_pow₀ (n:=T) hl])
  have hsMean : ∑ d∈S,f d ≤ 4*K*x/L^A := by
    calc
      _ ≤ ∑ _d∈S,K*x/L^(A+T) := Finset.sum_le_sum hsingle
      _ = (S.card:ℝ)*(K*x/L^(A+T)) := by simp
      _ ≤ 4*L^T*(K*x/L^(A+T)) := mul_le_mul_of_nonneg_right hsCard' (by have hx':=zero_lt_one.trans_le hx1; positivity)
      _ = _ := by rw [pow_add]; field_simp [hp.ne']; ring
  have hbMean : ∑ d∈B,f d ≤ HC*x/L^A := by
    apply high_prime_mean tr nm hr hw hh hx1 hL hQ A hQ' B
    · intro d hm; obtain ⟨hd',hlow⟩:=Finset.mem_filter.mp hm
      exact ⟨(hd d hd').1,le_of_not_gt hlow,(hd d hd').2.2⟩
    · exact hi.mono (Finset.filter_subset _ _)
    · exact fun d hm=>hJ d (Finset.mem_filter.mp hm).1
  change ∑ d∈D,f d ≤ _
  rw [←Finset.sum_filter_add_sum_filter_not D small]
  calc
    _ ≤ 4*K*x/L^A + HC*x/L^A := add_le_add hsMean hbMean
    _ ≤ 4*K*x/L^A + |HC| *x/L^A := add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (zero_le_one.trans hx1)) (pow_nonneg hp.le _))
    _ = _ := by dsimp [x,L]; ring
end RootTwoDot.HinzPrimitivePrimeConditional

end
