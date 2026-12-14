import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part037
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part038
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part031
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part033

/-! Adapted from aesisverystrong, AntQgold5HinzObstructionFreeChen
(614d6d9b1, Apache-2.0).

The optimal Selberg inequality is applied only to safe targets, so the
model weight agrees with the reciprocal totient on the sieve support. -/

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
theorem paper_lemma_five_tight {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ x≥X, ∀ ξ : GZ,
      paperPairNormSum ξ x < (49201/100000:ℝ)/Real.log x := by
  obtain ⟨X,hX,h⟩ := paper_pair_norm_limit_of_PNT
    (HinzPrimePsiBridge.golden_primeIdealThetaPNT htr hnm hr1) (1/100000) (by norm_num)
  refine ⟨X,hX,?_⟩
  intro x hx ξ
  apply (lt_div_iff₀ (Real.log_pos (hX.trans_le hx))).mpr
  rw [mul_comm]
  have he := (le_abs_self _).trans (h x hx ξ)
  linarith only [he,paperPairIntegral_lt]

theorem paper_lemma_five {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ x≥X, ∀ ξ : GZ,
      paperPairNormSum ξ x < (493/1000:ℝ)/Real.log x := by
  obtain ⟨X,hX,h⟩ := paper_lemma_five_tight htr hnm hr1
  refine ⟨X,hX,?_⟩
  intro x hx ξ
  exact (h x hx ξ).trans (div_lt_div_of_pos_right (by norm_num) (Real.log_pos (hX.trans_le hx)))

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
open GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem quotient_unit_iff_ideal_coprime (β : GZ) (q : Id) :
    IsUnit (Ideal.Quotient.mk q β) ↔ IsCoprime (prin β) q := by
  let f := Ideal.Quotient.mk q
  constructor
  · intro h
    obtain ⟨b,hb⟩ := isUnit_iff_dvd_one.mp h
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective b
    have hh : f (1-β*c) = 0 := by
      change 1 = f β * f c at hb
      rw [map_sub,map_one,map_mul,←hb,sub_self]
    exact Ideal.isCoprime_iff_exists.mpr ⟨β*c,Ideal.mem_span_singleton.mpr ⟨c,rfl⟩,
      1-β*c,Ideal.Quotient.eq_zero_iff_mem.mp hh,by ring⟩
  · intro h
    obtain ⟨a,ha,b,hb,hab⟩ := Ideal.isCoprime_iff_exists.mp h
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp ha
    have hh := congrArg f hab
    rw [map_add,map_mul,show f b=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb,add_zero,map_one] at hh
    exact isUnit_iff_dvd_one.mpr ⟨f c,hh.symm⟩

noncomputable def switchedCharSum {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) {q : Id}
    (χ : MulChar (GI ⧸ q) ℂ) : ℂ :=
  ∑ β∈strictBox htr hnm hr hs, (paperA₀ ξ x β:ℂ)*χ (Ideal.Quotient.mk q β)

noncomputable def nonprincipalCharMass {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (q : Id) : ℝ :=
  if hq : q≠⊥ then
    letI : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
    letI : Fintype (GI ⧸ q) := Fintype.ofFinite _
    letI : Fintype (MulChar (GI ⧸ q) ℂ) := Fintype.ofFinite _
    ∑ χ∈Finset.univ.erase (1 : MulChar (GI ⧸ q) ℂ), ‖switchedCharSum htr hnm ξ hr hs x χ‖
  else 0

theorem switched_principal_deviation {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    (q : Id) (_hq : q≠⊥) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
    ‖switchedCharSum htr hnm ξ hr hs x (1:MulChar (GI ⧸ q) ℂ)-(M:ℂ)‖ =
      principalNonunitMass htr hnm ξ hr hs x q := by
  let x := σ r ξ*σ s ξ
  let A := paperA₀ ξ x
  let B := strictBox htr hnm hr hs
  let M := ∑ β∈B,A β
  let N := principalNonunitMass htr hnm ξ hr hs x q
  have hA (b : GZ) : 0≤A b := Finset.sum_nonneg (fun m hm => rowWeight_nonneg hx hm b)
  have hN : 0≤N := Finset.sum_nonneg (fun b _ => hA b)
  have hsplit : (∑ b∈B with IsCoprime (prin b) q,A b)+N=M :=
    Finset.sum_filter_add_sum_filter_not B (fun b=>IsCoprime (prin b) q) A
  have hP : switchedCharSum htr hnm ξ hr hs x (1:MulChar (GI ⧸ q) ℂ) =
      (∑ b∈B with IsCoprime (prin b) q,(A b:ℂ)) := by
    unfold switchedCharSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hb : IsCoprime (prin b) q
    · rw [MulChar.one_apply ((quotient_unit_iff_ideal_coprime b q).mpr hb),mul_one,ite_eq_left hb]
    · rw [MulChar.map_nonunit _ (fun he => hb ((quotient_unit_iff_ideal_coprime b q).mp he)),
        mul_zero,ite_eq_right hb]
  change ‖switchedCharSum htr hnm ξ hr hs x (1:MulChar (GI ⧸ q) ℂ)-(M:ℂ)‖=N
  rw [hP,←Complex.ofReal_sum,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [show (∑ b∈B with IsCoprime (prin b) q,A b)-M = -N by linarith only [hsplit]]
  rw [abs_neg,abs_of_nonneg hN]

theorem switched_centered_char_bound {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {q : Id} {z : ℝ} (hq : q∈selbergBigLevel ξ z) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
    |switchedProgression htr hnm ξ hr hs x q-M/(phi q:ℝ)| ≤
      (principalNonunitMass htr hnm ξ hr hs x q+nonprincipalCharMass htr hnm ξ hr hs x q)/(phi q:ℝ) := by
  let x := σ r ξ*σ s ξ
  let B := strictBox htr hnm hr hs
  let M := ∑ b∈B,paperA₀ ξ x b
  have hq₀ := (selberg_big_squarefree hq).1
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq₀
  let : Fintype (GI ⧸ q) := Fintype.ofFinite _
  let : Fintype (MulChar (GI ⧸ q) ℂ) := Fintype.ofFinite _
  let f := Ideal.Quotient.mk q
  obtain ⟨a,ha⟩ := switched_modulus_unit (mem_selbergBigLevel.mp hq).1
  have hAP := HinzAPOrthogonality.ap_centered B a f (fun b => (paperA₀ ξ x b:ℂ)) (M:ℂ)
  have hbf : B.filter (fun b => f b = (a:GI ⧸ q)) = B.filter (fun b => q∣prin (ξ-b)) := by
    ext b
    simp only [Finset.mem_filter,dvd_complement_iff_residue]
    change (_ ∧ f b=(a:GI ⧸ q)) ↔ _ ∧ f ξ=f b
    rw [show (a:GI ⧸ q)=f ξ from ha]
    exact and_congr_right (fun _ => eq_comm)
  have hphi : Fintype.card (GI ⧸ q)ˣ = phi q := (Nat.card_eq_fintype_card (α:=(GI ⧸ q)ˣ)).symm
  rw [hbf,hphi,←Complex.ofReal_sum] at hAP
  change ‖(switchedProgression htr hnm ξ hr hs x q:ℂ)-(M:ℂ)/(phi q:ℂ)‖ ≤
    (‖switchedCharSum htr hnm ξ hr hs x (1:MulChar (GI ⧸ q) ℂ)-(M:ℂ)‖+
      ∑ χ∈Finset.univ.erase (1 : MulChar (GI ⧸ q) ℂ), ‖switchedCharSum htr hnm ξ hr hs x χ‖)/(phi q:ℝ) at hAP
  rw [←Complex.ofReal_natCast,←Complex.ofReal_div,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    switched_principal_deviation htr hnm ξ hr hs hx q hq₀] at hAP
  simpa only [nonprincipalCharMass,dite_eq_left hq₀] using hAP




noncomputable def paperSigmaFour {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) : ℝ :=
  ∑ q∈selbergBigLevel ξ z, (muI q)^2*weight 3 q/(phi q:ℝ) *
    nonprincipalCharMass htr hnm ξ hr hs x q

theorem paperSigmaFour_eq {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) :
    paperSigmaFour htr hnm ξ hr hs x z =
      ∑ q∈selbergBigLevel ξ z, weight 3 q/(phi q:ℝ) *
        nonprincipalCharMass htr hnm ξ hr hs x q := by
  unfold paperSigmaFour
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hsq : (normalizedFactors q).Nodup := (selberg_big_squarefree hq).2
  have ha : |muI q|=1 := by simp [muI,hsq,abs_pow]
  have hs : (muI q)^2=1 := by rw [←sq_abs,ha,one_pow]
  rw [hs,one_mul]

theorem switched_paperRho_sigma_split_bound {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hSafe : RootTwoDot.Safe ξ) (z : ℝ) (hz : 1≤z)
    (hzN : ∀ I : Id, normI I ≠ z) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
    (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) ≤
      M / paperG ξ ⊤ z + paperSigmaThree htr hnm ξ hr hs x z + paperSigmaFour htr hnm ξ hr hs x z := by
  let x := σ r ξ*σ s ξ
  let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
  let Nu := principalNonunitMass htr hnm ξ hr hs x
  let Nc := nonprincipalCharMass htr hnm ξ hr hs x
  let B := selbergBigLevel ξ z
  let E (q : Id) := |switchedProgression htr hnm ξ hr hs x q-M/(phi q:ℝ)|
  have hErr : (∑ q∈B,weight 3 q * E q) ≤
      paperSigmaThree htr hnm ξ hr hs x z + paperSigmaFour htr hnm ξ hr hs x z := by
    rw [paperSigmaThree_eq,paperSigmaFour_eq,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun q hq => ?_)
    have h := switched_centered_char_bound htr hnm ξ hr hs hx hq
    calc
      _ ≤ weight 3 q*((Nu q+Nc q)/(phi q:ℝ)) :=
        mul_le_mul_of_nonneg_left h (by unfold weight; positivity)
      _ = _ := by ring
  exact (switched_paperRho_optimal_bound htr hnm ξ hr hs hSafe z hz hzN hx).trans
    ((add_le_add_right hErr (M / paperG ξ ⊤ z)).trans_eq (add_assoc _ _ _).symm)

theorem switched_paperRho_sigma_three_closed {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hSafe : RootTwoDot.Safe ξ) (z : ℝ) (hz : 1≤z)
    (hzN : ∀ I : Id, normI I ≠ z) (hx : 1<σ r ξ*σ s ξ)
    (hz₁ : z≤(σ r ξ*σ s ξ)^(1/3:ℝ)) (hz₂ : z^2≤σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
    (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) ≤
      M / paperG ξ ⊤ z + paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 +
      paperSigmaFour htr hnm ξ hr hs x z := by
  let x := σ r ξ*σ s ξ
  let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
  exact (switched_paperRho_sigma_split_bound htr hnm ξ hr hs hSafe z hz hzN hx).trans
    (add_le_add_left (add_le_add_right (paper_sigma_three_bound htr hnm hr1 ξ hr hs hx hz₁ hz₂)
      (M/paperG ξ ⊤ z)) (paperSigmaFour htr hnm ξ hr hs x z))

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
open GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
private theorem centered_combined {R : Type*} [CommRing R] [Fintype R] [Fintype (MulChar R ℂ)]
    {α : Type*} (S : Finset α) (a : Rˣ) (f : α→R) (w : α→ℂ) (M : ℂ) :
    ‖(∑ n∈S with f n=(a:R),w n)-M/(Fintype.card Rˣ:ℂ)‖ ≤
      (‖(∑ n∈S,w n*(1:MulChar R ℂ) (f n))-M‖ +
        ‖∑ χ∈(Finset.univ.erase (1:MulChar R ℂ)),χ⁻¹ (a:R)*(∑ n∈S,w n*χ (f n))‖)/(Fintype.card Rˣ:ℝ) := by
  let T (χ : MulChar R ℂ):=∑ n∈S,w n*χ (f n)
  let V:=(∑ n∈S with f n=(a:R),w n)
  let D:=(Fintype.card Rˣ:ℝ)
  have hd : 0<D := by dsimp [D]; exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty Rˣ))
  have hd' : (D:ℂ)≠0 := by exact_mod_cast hd.ne'
  have H:=HinzAPOrthogonality.ap_inversion S a f w
  change (D:ℂ)*V=∑ χ : MulChar R ℂ,χ⁻¹ (a:R)*T χ at H
  let U:=Finset.univ.erase (1:MulChar R ℂ)
  have he : (D:ℂ)*V=T 1+∑ χ∈U,χ⁻¹ (a:R)*T χ := by
    rw [H,←Finset.sum_erase_add _ _ (Finset.mem_univ (1:MulChar R ℂ))]
    simp only [inv_one,MulChar.one_apply a.isUnit,one_mul]; rw [add_comm]
  have he' : V-M/(D:ℂ)=((T 1-M)+(∑ χ∈U,χ⁻¹ (a:R)*T χ))/(D:ℂ) := by
    apply (eq_div_iff hd').mpr; rw [sub_mul,div_mul_cancel₀ _ hd',mul_comm V,he]; ring
  change ‖V-M/(D:ℂ)‖ ≤ (‖T 1-M‖+‖∑ χ∈U,χ⁻¹ (a:R)*T χ‖)/D
  rw [he',norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) hd.le

set_option maxHeartbeats 900000 in
noncomputable def nonprincipalCombinedMass {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (q : Id) : ℝ :=
  if hq : q≠⊥ then
    letI : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
    letI : Fintype (GI ⧸ q) := Fintype.ofFinite _
    letI : Fintype (MulChar (GI ⧸ q) ℂ) := Fintype.ofFinite _
    ‖∑ χ∈Finset.univ.erase (1 : MulChar (GI ⧸ q) ℂ),
      χ⁻¹ (Ideal.Quotient.mk q ξ)*switchedCharSum ht hn ξ hr hs x χ‖
  else 0

set_option maxHeartbeats 900000 in
theorem switched_centered_combined_bound {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {q : Id} {z : ℝ} (hq : q∈selbergBigLevel ξ z) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox ht hn hr hs, paperA₀ ξ x β
    |switchedProgression ht hn ξ hr hs x q-M/(phi q:ℝ)| ≤
      (principalNonunitMass ht hn ξ hr hs x q+nonprincipalCombinedMass ht hn ξ hr hs x q)/(phi q:ℝ) := by
  let x := σ r ξ*σ s ξ
  let B := strictBox ht hn hr hs
  let M := ∑ b∈B,paperA₀ ξ x b
  have hq₀ := (selberg_big_squarefree hq).1
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq₀
  let : Fintype (GI ⧸ q) := Fintype.ofFinite _
  let : Fintype (MulChar (GI ⧸ q) ℂ) := Fintype.ofFinite _
  let f := Ideal.Quotient.mk q
  obtain ⟨a,ha⟩ := switched_modulus_unit (mem_selbergBigLevel.mp hq).1
  have hAP := centered_combined B a f (fun b => (paperA₀ ξ x b:ℂ)) (M:ℂ)
  have hbf : B.filter (fun b => f b = (a:GI ⧸ q)) = B.filter (fun b => q∣prin (ξ-b)) := by
    ext b
    simp only [Finset.mem_filter,dvd_complement_iff_residue]
    change (_ ∧ f b=(a:GI ⧸ q)) ↔ _ ∧ f ξ=f b
    rw [show (a:GI ⧸ q)=f ξ from ha]
    exact and_congr_right (fun _ => eq_comm)
  have hphi : Fintype.card (GI ⧸ q)ˣ = phi q := (Nat.card_eq_fintype_card (α:=(GI ⧸ q)ˣ)).symm
  rw [hbf,hphi,←Complex.ofReal_sum,show (a:GI ⧸ q)=f ξ from ha] at hAP
  change ‖(switchedProgression ht hn ξ hr hs x q:ℂ)-(M:ℂ)/(phi q:ℂ)‖ ≤
    (‖switchedCharSum ht hn ξ hr hs x (1:MulChar (GI ⧸ q) ℂ)-(M:ℂ)‖+
      ‖∑ χ∈Finset.univ.erase (1 : MulChar (GI ⧸ q) ℂ),
        χ⁻¹ (Ideal.Quotient.mk q ξ)*switchedCharSum ht hn ξ hr hs x χ‖)/(phi q:ℝ) at hAP
  rw [←Complex.ofReal_natCast,←Complex.ofReal_div,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    switched_principal_deviation ht hn ξ hr hs hx q hq₀] at hAP
  simpa only [nonprincipalCombinedMass,dite_eq_left hq₀] using hAP

set_option maxHeartbeats 900000 in
noncomputable def paperSigmaFourCombined {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) : ℝ :=
  ∑ q∈selbergBigLevel ξ z, (muI q)^2*weight 3 q/(phi q:ℝ) *
    nonprincipalCombinedMass ht hn ξ hr hs x q

set_option maxHeartbeats 900000 in
theorem paperSigmaFourCombined_eq {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) :
    paperSigmaFourCombined ht hn ξ hr hs x z =
      ∑ q∈selbergBigLevel ξ z, weight 3 q/(phi q:ℝ) *
        nonprincipalCombinedMass ht hn ξ hr hs x q := by
  unfold paperSigmaFourCombined
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hsq : (normalizedFactors q).Nodup := (selberg_big_squarefree hq).2
  have ha : |muI q|=1 := by simp [muI,hsq,abs_pow]
  have hs : (muI q)^2=1 := by rw [←sq_abs,ha,one_pow]
  rw [hs,one_mul]

set_option maxHeartbeats 900000 in
theorem switched_paperRho_sigma_combined_bound {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hSafe : RootTwoDot.Safe ξ) (z : ℝ) (hz : 1≤z)
    (hzN : ∀ I : Id, normI I ≠ z) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
      paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z +
        paperSigmaThree ht hn ξ hr hs x z+paperSigmaFourCombined ht hn ξ hr hs x z := by
  let x := σ r ξ*σ s ξ
  let M := paperSwitchM ht hn ξ hr hs
  let Nu := principalNonunitMass ht hn ξ hr hs x
  let Nc := nonprincipalCombinedMass ht hn ξ hr hs x
  let B := selbergBigLevel ξ z
  let E (q : Id) := |switchedProgression ht hn ξ hr hs x q-M/(phi q:ℝ)|
  have hErr : (∑ q∈B,weight 3 q * E q) ≤
      paperSigmaThree ht hn ξ hr hs x z + paperSigmaFourCombined ht hn ξ hr hs x z := by
    rw [paperSigmaThree_eq,paperSigmaFourCombined_eq,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun q hq => ?_)
    have h := switched_centered_combined_bound ht hn ξ hr hs hx hq
    calc
      _ ≤ weight 3 q*((Nu q+Nc q)/(phi q:ℝ)) :=
        mul_le_mul_of_nonneg_left h (by unfold weight; positivity)
      _ = _ := by ring
  exact (switched_paperRho_optimal_bound ht hn ξ hr hs hSafe z hz hzN hx).trans
    ((add_le_add_right hErr (M/paperG ξ ⊤ z)).trans_eq (add_assoc _ _ _).symm)

set_option maxHeartbeats 900000 in
theorem nonprincipalCombinedMass_printed {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) {q : Id}
    (hq : q≠⊥) (hu : IsUnit (Ideal.Quotient.mk q ξ)) :
    nonprincipalCombinedMass ht hn ξ hr hs x q =
    (letI : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
     letI : Fintype (GI ⧸ q) := Fintype.ofFinite _
     letI : Fintype (MulChar (GI ⧸ q) ℂ) := Fintype.ofFinite _
     ‖∑ χ∈Finset.univ.erase (1 : MulChar (GI ⧸ q) ℂ),
       (starRingEnd ℂ) (χ (Ideal.Quotient.mk q ξ))*switchedCharSum ht hn ξ hr hs x χ‖) := by
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
  let : Fintype (GI ⧸ q) := Fintype.ofFinite _
  rw [nonprincipalCombinedMass,dite_eq_left hq]
  congr 1
  refine Finset.sum_congr rfl (fun χ _=>?_ )
  obtain ⟨v,hv⟩ := hu
  have h := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity v)
  rw [MulChar.coe_equivToUnitHom,hv] at h
  rw [MulChar.inv_apply_eq_inv',Complex.inv_eq_conj h]

set_option maxHeartbeats 900000 in
theorem paperSigmaFourCombined_le_majorant {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) :
    paperSigmaFourCombined ht hn ξ hr hs x z ≤ paperSigmaFour ht hn ξ hr hs x z := by
  rw [paperSigmaFourCombined_eq,paperSigmaFour_eq]
  apply Finset.sum_le_sum
  intro q hq
  have hq₀ := (selberg_big_squarefree hq).1
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq₀
  let : Fintype (GI ⧸ q) := Fintype.ofFinite _
  let : Fintype (MulChar (GI ⧸ q) ℂ) := Fintype.ofFinite _
  apply mul_le_mul_of_nonneg_left _ (by unfold weight; positivity)
  rw [nonprincipalCombinedMass,dite_eq_left hq₀,nonprincipalCharMass,dite_eq_left hq₀]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun χ _=>?_ ))
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (HinzImprimitiveError.norm_char_le_one (χ⁻¹) _)


end RootTwoDot.HinzSwitch

end
