import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportCRT

/- CrtModes -/
namespace Chowla02
open Polynomial Finset
open scoped ComplexConjugate Classical

variable {P T J ξ ζ α β : R3}

theorem crtDerivative (hξ : P ∣ ξ-T^2*derivative P*α)
    (hζ : P ∣ ζ-T^2*derivative P*β) (t : R3 × R3)
    (h : (AdjoinRoot.mk P t.2)^3 * (-AdjoinRoot.mk P α) -
      (AdjoinRoot.mk P t.1)^3 * (-AdjoinRoot.mk P β) = 0) :
    P ∣ freqCross ξ ζ t := by
  apply jetLocal_dvd hξ hζ
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub, map_mul, map_mul, map_pow, map_pow]
  rw [mul_neg, mul_neg, sub_eq_zero, neg_inj] at h
  exact sub_eq_zero.mpr h

variable [Fact (Irreducible P)]

noncomputable def crtLine (hP : P.Monic) (z : AdjoinRoot P) (t : R3 × R3) : CrtQuad P :=
  crtRow (jetResidueChar hP) z ((AdjoinRoot.mk P t.1)^3) ((AdjoinRoot.mk P t.2)^3)

theorem crtLine_conj (hP : P.Monic) (z : AdjoinRoot P) (t : R3 × R3) (x y : R3) :
    conj (crtEval P (crtLine hP z t) x y) = crtEval P (crtLine hP (-z) t) x y := by
  let _ := crtField hP
  exact crtRow_conj _ _ _ _ _ _ _ _

theorem crtFactor_single (hP : P.Monic) (hJ : P^2 ∣ T^2*J-1) (ξ ζ : R3)
    {z : AdjoinRoot P} (hz : z ≠ 0) {t : R3 × R3} (ht : ¬P ∣ t.1 ∨ ¬P ∣ t.2) :
    let W := crtFactor P J ξ ζ (crtEval P (crtLine hP z t))
    (W ≠ 0 → P ∣ freqCross ξ ζ t) ∧ ‖W‖ * (3:ℝ)^(2*P.natDegree) ≤ 4 := by
  let _ := crtField hP
  have hi : Irreducible P := Fact.out
  have : CharP (AdjoinRoot P) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot P)).injective 3
  have hp := jetResidueChar_ne_one hP hi.natDegree_pos
  obtain ⟨l,k,α,β,hξ,hζ,h⟩ := crtLinear_factor hP hi hJ ξ ζ (crtLine hP z t)
  unfold crtLine at h
  rw [crtRow_single] at h
  dsimp only
  rw [show crtFactor P J ξ ζ (crtEval P (crtLine hP z t)) = _ from h]
  constructor
  · intro hn
    exact crtDerivative hξ hζ t
      (slopeMode_support _ hp _ _ _ _ _ _ _ (right_ne_zero_of_mul hn))
  · apply crtFour_norm hP
    apply slopeMode_bound _ hp _ _ _ _ _ _ _ hz
    exact ht.imp (fun hx => pow_ne_zero 3 (fun he => hx (AdjoinRoot.mk_eq_zero.mp he)))
      (fun hx => pow_ne_zero 3 (fun he => hx (AdjoinRoot.mk_eq_zero.mp he)))

end Chowla02


namespace Chowla02
open Polynomial Finset
open scoped Classical ComplexConjugate

variable {P T J A A' : R3} [Fact (Irreducible P)]

theorem crtFactor_shared (hP : P.Monic) (hJ : P^2 ∣ T^2*J-1) (ξ ζ : R3)
    {z : AdjoinRoot P} (hz : z ≠ 0) (ha : AdjoinRoot.mk P A ≠ 0) (ha' : AdjoinRoot.mk P A' ≠ 0)
    {t : R3 × R3} (ht : ¬P ∣ t.1 ∨ ¬P ∣ t.2) (t' : R3 × R3) :
    let W := crtFactor P J ξ ζ (fun x y =>
      crtEval P (crtLine hP (z/(AdjoinRoot.mk P A)^3) t) x y *
      conj (crtEval P (crtLine hP (z/(AdjoinRoot.mk P A')^3) t') x y))
    (W ≠ 0 → P ∣ cancelDet t t' ∧ P ∣ freqCross ξ ζ t ∧ P ∣ freqCross ξ ζ t') ∧
      ‖W‖ * (3:ℝ)^(2*P.natDegree) ≤
        4 * (if P ∣ A*t'.1-A'*t.1 ∧ P ∣ A*t'.2-A'*t.2 then (3:ℝ)^P.natDegree else 1) := by
  let _ := crtField hP
  have hi : Irreducible P := Fact.out
  have : CharP (AdjoinRoot P) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot P)).injective 3
  let φ := AdjoinRoot.mk P
  let ψ := jetResidueChar hP
  have hp : ψ ≠ 1 := jetResidueChar_ne_one hP hi.natDegree_pos
  have hφ (u : R3) : φ u = 0 ↔ P ∣ u := AdjoinRoot.mk_eq_zero
  let f : CrtQuad P := fun a b c d =>
    crtLine hP (z/(φ A)^3) t a b c d * conj (crtLine hP (z/(φ A')^3) t' a b c d)
  change (crtFactor P J ξ ζ (crtEval P f) ≠ 0 → _) ∧
    ‖crtFactor P J ξ ζ (crtEval P f)‖ * _ ≤ _
  obtain ⟨l,k,α,β,hξ,hζ,h⟩ := crtLinear_factor hP hi hJ ξ ζ f
  have h' := h
  unfold f crtLine at h'
  rw [crtRow_shared] at h'
  rw [show crtFactor P J ξ ζ (crtEval P f) = _ from h']
  constructor
  · intro hn
    have hh := right_ne_zero_of_mul hn
    have hdet := sharedSupport_det ψ φ hφ t t' _ _ _ _ _ _ hh
    have hne := div_ne_zero hz (pow_ne_zero 3 ha')
    obtain ⟨h₁,h₂⟩ := sharedMode_support ψ hp _ _ _ _ _ _ _ _ _ _ hne hh
    exact ⟨hdet,crtDerivative hξ hζ t h₁,crtDerivative hξ hζ t' h₂⟩
  · apply crtFour_norm hP
    have ht' : φ t.1 ≠ 0 ∨ φ t.2 ≠ 0 :=
      ht.imp (fun ha he => ha ((hφ _).mp he)) (fun ha he => ha ((hφ _).mp he))
    refine (sharedSupport_bound ψ hp φ hφ z hz ha ha' t t' ht' _ _ _ _).trans ?_
    split
    · rw [crtField_card hP, Nat.cast_pow, Nat.cast_ofNat, pow_succ _ 2]
      have hn : (0:ℝ) ≤ (3:ℝ)^P.natDegree := by positivity
      nlinarith [show 0 ≤ ((3:ℝ)^P.natDegree)^2 * 3^P.natDegree by positivity]
    · rw [mul_one]

end Chowla02

/- CrtPart -/
namespace Chowla02
open Finset Polynomial
open scoped Classical ComplexConjugate

abbrev CrtBase := (P : R3) → AdjoinRoot P

/-- A row of the paired sum, with the inverse cube contributed by
the cofactor of its own modulus. The common numerator depends only on P. -/
noncomputable def crtPart (Z : CrtBase) (I : Finset R3) (t : R3 × R3) (P : R3) :
    R3 → R3 → ℂ :=
  if h : P.Monic ∧ Irreducible P then
    let _ : Fact (Irreducible P) := ⟨h.2⟩
    crtEval P (crtLine h.1 (Z P / (AdjoinRoot.mk P (crtCof I P))^3) t)
  else fun _ _ => 0

noncomputable def crtPair (Z : CrtBase) (I J : Finset R3) (t t' : R3 × R3)
    (P x y : R3) : ℂ :=
  (if P ∈ I then crtPart Z I t P x y else 1) *
    (if P ∈ J then conj (crtPart Z J t' P x y) else 1)

noncomputable def crtValue (Z : CrtBase) (I : Finset R3) (t : R3 × R3) (x y : R3) : ℂ :=
  ∏ P ∈ I, crtPart Z I t P x y

variable {I J : Finset R3} {P j T : R3}

theorem crtPair_prod (Z : CrtBase) (I J : Finset R3) (t t' : R3 × R3) (x y : R3) :
    (∏ P ∈ I ∪ J, crtPair Z I J t t' P x y) =
      crtValue Z I t x y * conj (crtValue Z J t' x y) := by
  unfold crtValue crtPair
  rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, inter_eq_right.mpr subset_union_left,
    inter_eq_right.mpr subset_union_right, map_prod]

theorem crtPart_periodic (h : P.Monic ∧ Irreducible P) (Z : CrtBase)
    (I : Finset R3) (t : R3 × R3) : CrtPeriodic P (crtPart Z I t P) := by
  unfold crtPart
  rw [dite_eq_left h]
  exact crtFour_periodic h.2 _

theorem crtPair_periodic (h : P.Monic ∧ Irreducible P) (Z : CrtBase)
    (I J : Finset R3) (t t' : R3 × R3) : CrtPeriodic P (crtPair Z I J t t' P) := by
  intro x y x' y' hx hy
  rw [crtPair, crtPair, crtPart_periodic h Z I t x y x' y' hx hy,
    crtPart_periodic h Z J t' x y x' y' hx hy]

theorem crtCof_nonzero (hI : ∀ Q ∈ I, Q.Monic ∧ Irreducible Q) (hP : P ∈ I) :
    AdjoinRoot.mk P (crtCof I P) ≠ 0 := by
  intro h
  have hd := AdjoinRoot.mk_eq_zero.mp h
  exact (hI P hP).2.not_isUnit ((crtCof_coprime hI hP).isUnit_of_dvd hd)

theorem crtPart_shared {Z : CrtBase} (hS : ∀ Q ∈ I ∪ J, Q.Monic ∧ Irreducible Q)
    (hP : P ∈ I ∩ J) (hz : Z P ≠ 0)
    (hJ : P^2 ∣ T^2*j-1) (ξ ζ : R3)
    {t : R3 × R3} (ht : ¬P ∣ t.1 ∨ ¬P ∣ t.2) (t' : R3 × R3) :
    let W := crtFactor P j ξ ζ (crtPair Z I J t t' P)
    (W ≠ 0 → P ∣ cancelDet t t' ∧ P ∣ freqCross ξ ζ t ∧ P ∣ freqCross ξ ζ t') ∧
      ‖W‖ * (3:ℝ)^(2*P.natDegree) ≤
        4 * (if P ∈ varSharedPrimes I J t t' then (3:ℝ)^P.natDegree else 1) := by
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hP
  have h := hS P (mem_union_left _ h₁)
  let _ : Fact (Irreducible P) := ⟨h.2⟩
  have hC := crtCof_nonzero (fun Q hQ => hS Q (mem_union_left _ (mem_inter.mp hQ).1)) hP
  have hA := crtCof_nonzero (fun Q hQ => hS Q (mem_union_left _ hQ)) h₁
  have hA' := crtCof_nonzero (fun Q hQ => hS Q (mem_union_right _ hQ)) h₂
  rw [crtCof_inter hP, map_mul] at hA
  rw [crtCof_inter_right hP, map_mul] at hA'
  have hW := crtFactor_shared h.1 hJ ξ ζ (div_ne_zero hz (pow_ne_zero 3 hC))
    (right_ne_zero_of_mul hA) (right_ne_zero_of_mul hA') ht t'
  have he : crtPair Z I J t t' P = (fun x y =>
      crtEval P (crtLine h.1 (Z P / (AdjoinRoot.mk P (crtCof (I ∩ J) P))^3 /
        (AdjoinRoot.mk P (∏ Q ∈ I \ J,Q))^3) t) x y *
      conj (crtEval P (crtLine h.1 (Z P / (AdjoinRoot.mk P (crtCof (I ∩ J) P))^3 /
        (AdjoinRoot.mk P (∏ Q ∈ J \ I,Q))^3) t') x y)) := by
    funext x y
    rw [crtPair, ite_eq_left h₁, ite_eq_left h₂]
    unfold crtPart
    rw [dite_eq_left h, dite_eq_left h]
    rw [crtCof_inter hP, crtCof_inter_right hP, map_mul, map_mul, mul_pow, mul_pow, div_div,
      div_div]
  rw [he]
  simp only [varSharedPrimes, mem_filter, hP, true_and]
  exact hW

theorem crtPair_bound {Z : CrtBase} (hS : ∀ Q ∈ I ∪ J, Q.Monic ∧ Irreducible Q)
    (hP : P ∈ I ∪ J) (hz : Z P ≠ 0)
    (hJ : P^2 ∣ T^2*j-1) (ξ ζ : R3)
    {t t' : R3 × R3} (ht : P ∈ I → ¬P ∣ t.1 ∨ ¬P ∣ t.2)
    (ht' : P ∈ J → ¬P ∣ t'.1 ∨ ¬P ∣ t'.2) :
    let W := crtFactor P j ξ ζ (crtPair Z I J t t' P)
    (P ∈ I ∩ J → W ≠ 0 → P ∣ cancelDet t t') ∧
    (P ∈ I → W ≠ 0 → P ∣ freqCross ξ ζ t) ∧
    (P ∈ J → W ≠ 0 → P ∣ freqCross ξ ζ t') ∧
      ‖W‖ * (3:ℝ)^(2*P.natDegree) ≤
        4 * (if P ∈ varSharedPrimes I J t t' then (3:ℝ)^P.natDegree else 1) := by
  have h := hS P hP
  let _ : Fact (Irreducible P) := ⟨h.2⟩
  by_cases hs : P ∈ I ∩ J
  · obtain ⟨hd,hn⟩ := crtPart_shared hS hs hz hJ ξ ζ (ht (mem_inter.mp hs).1) t'
    exact ⟨fun _ hw => (hd hw).1,fun _ hw => (hd hw).2.1,fun _ hw => (hd hw).2.2,hn⟩
  have he : P ∉ varSharedPrimes I J t t' := fun hp => hs (mem_filter.mp hp).1
  rcases mem_union.mp hP with h₁ | h₂
  · have h₂ : P ∉ J := fun h' => hs (mem_inter.mpr ⟨h₁,h'⟩)
    have ha := crtCof_nonzero (fun Q hQ => hS Q (mem_union_left _ hQ)) h₁
    have hx := crtFactor_single h.1 hJ ξ ζ (div_ne_zero hz (pow_ne_zero 3 ha)) (ht h₁)
    have eq : crtPair Z I J t t' P =
        crtEval P (crtLine h.1 (Z P/(AdjoinRoot.mk P (crtCof I P))^3) t) := by
      funext x y
      rw [crtPair, ite_eq_left h₁, ite_eq_right h₂, mul_one, crtPart, dite_eq_left h]
    rw [eq]
    simp only [hs, he, h₁, h₂, ite_false, mul_one]
    exact ⟨fun h' => False.elim h',fun _ => hx.1,fun h' => False.elim h',hx.2⟩
  · have h₁ : P ∉ I := fun h' => hs (mem_inter.mpr ⟨h',h₂⟩)
    have ha := crtCof_nonzero (fun Q hQ => hS Q (mem_union_right _ hQ)) h₂
    have hx := crtFactor_single h.1 hJ ξ ζ (neg_ne_zero.mpr (div_ne_zero hz (pow_ne_zero 3 ha))) (ht' h₂)
    have eq : crtPair Z I J t t' P =
        crtEval P (crtLine h.1 (-(Z P/(AdjoinRoot.mk P (crtCof J P))^3)) t') := by
      funext x y
      rw [crtPair, ite_eq_right h₁, ite_eq_left h₂, one_mul, crtPart, dite_eq_left h]
      exact crtLine_conj _ _ _ _ _
    rw [eq]
    simp only [hs, he, h₁, h₂, ite_false, mul_one]
    exact ⟨fun h' => False.elim h',fun h' => False.elim h',fun _ => hx.1,hx.2⟩

end Chowla02


namespace Chowla02
open Polynomial Finset
open scoped Classical ComplexConjugate

abbrev CrtIndex := (R3 × R3) × R3

structure CrtValid (r v x y : ℕ) (Z : CrtBase) (R : R3)
    (i : CrtIndex) (I : Finset R3) : Prop where
  ht : i.1 ∈ basisBox x ×ˢ basisBox y
  hY : i.2 = ∏ P ∈ I, P
  hv : (∏ P ∈ I, P).natDegree = v
  hp : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree
  hc : ∀ P ∈ I, IsCoprime P R
  hz : ∀ P ∈ I, Z P ≠ 0
  hn : ∀ P ∈ I, ¬ P ∣ i.1.1 ∨ ¬ P ∣ i.1.2

variable {r v x y : ℕ} {Z : CrtBase} {R : R3} {i j : CrtIndex} {I J : Finset R3}

theorem CrtValid.primes (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J) :
    ∀ P ∈ I ∪ J, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree :=
  fun P h => (mem_union.mp h).elim (hi.hp P) (hj.hp P)

theorem CrtValid.good (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J) :
    ∀ P ∈ I ∪ J, P.Monic ∧ Irreducible P :=
  fun P h => ⟨(hi.primes hj P h).1,(hi.primes hj P h).2.1⟩

theorem CrtValid.monic (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J) :
    (∏ P ∈ I ∪ J, P).Monic :=
  monic_prod_of_monic _ _ fun P hp => (hi.good hj P hp).1

theorem CrtValid.coprime (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J) :
    IsCoprime (∏ P ∈ I ∪ J, P) R :=
  IsCoprime.prod_left fun P hp => (mem_union.mp hp).elim (hi.hc P) (hj.hc P)

/-- All the local hypotheses of the counting argument follow from the
row hypotheses and the coefficient of the product of the two rows. -/
theorem crtIndex_local (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J)
    [Fintype (V3 ((∏ P ∈ I ∪ J, P)^2).natDegree)]
    {L D : ℕ} {s : R3 × R3} (hs : s ∈ basisBox L ×ˢ basisBox D)
    {ξ ζ : R3} (he : s = (jetUnit (∏ P ∈ I ∪ J, P) R ξ, jetUnit (∏ P ∈ I ∪ J, P) R ζ))
    {C : ℂ} (hC : ‖C‖ ≤ ‖varHat (hi.monic hj)
      (fun z => ∏ P ∈ I ∪ J, crtPair Z I J i.1 j.1 P z.1.val z.2.val) ξ ζ‖) :
    ∃ F : R3 → ℂ, VarLocal r v x y (∏ P ∈ I ∩ J, P).natDegree
      (varSharedM I J i.1 j.1).natDegree L D ((i,j),s) C I J R ξ ζ F := by
  obtain ⟨a,ha,_⟩ := crtResidue (hi.good hj) 2
  let F (P : R3) := crtFactor P (a P) ξ ζ (crtPair Z I J i.1 j.1 P)
  have h (P : R3) (hp : P ∈ I ∪ J) := crtPair_bound (hi.good hj) hp
    (show Z P ≠ 0 from (mem_union.mp hp).elim (hi.hz P) (hj.hz P)) (ha P hp) ξ ζ (hi.hn P) (hj.hn P)
  rw [crtHat_prod (hi.good hj) ha (hi.monic hj) (crtPair Z I J i.1 j.1)
    (fun P hp => crtPair_periodic (hi.good hj P hp) _ _ _ _ _)] at hC
  exact ⟨F, hi.ht, hj.ht, hs, hi.hY, hj.hY, hi.hv, hj.hv, rfl, rfl, hi.primes hj,
    hi.coprime hj, he, fun P hp => (h P (mem_union_left _ (mem_inter.mp hp).1)).1 hp,
    fun P hp => (h P (mem_union_left _ hp)).2.1 hp,
    fun P hp => (h P (mem_union_right _ hp)).2.2.1 hp, hC, fun P hp => (h P hp).2.2.2⟩

end Chowla02

/- CrtExpand -/
namespace Chowla02
open Polynomial Finset
open scoped Classical ComplexConjugate

variable {r v x y : ℕ} {Z : CrtBase} {R : R3} {i j : CrtIndex} {I J : Finset R3}

theorem crtValue_residue (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J)
    (X Y : R3) :
    (∏ P ∈ I ∪ J, crtPair Z I J i.1 j.1 P
      (residue3 ((hi.monic hj).pow 2) X).val (residue3 ((hi.monic hj).pow 2) Y).val) =
        crtValue Z I i.1 X Y * conj (crtValue Z J j.1 X Y) := by
  rw [← crtPair_prod]
  exact CrtPeriodic.prod (crtPair Z I J i.1 j.1)
    (fun P hP => crtPair_periodic (hi.good hj P hP) _ _ _ _ _) _ _ _ _
    (dvd_modByMonic_sub _ _) (dvd_modByMonic_sub _ _)

/-- Full sum of a pair of weighted rows on an affine box. The domain of
the two short frequencies is determined solely by the union of the primes. -/
theorem crtIndex_expand (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J)
    (A C : R3) (m n : ℕ) [Fintype (V3 m)] [Fintype (V3 n)]
    {p q : ℂ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    let d := (∏ P ∈ I ∪ J, P).natDegree
    let T := basisBox (2*d-m) ×ˢ basisBox (2*d-n)
    ∃ F : R3 × R3 → ℂ,
      (∑ a : V3 m, ∑ b : V3 n,
        (p * crtValue Z I i.1 (A+R*a.val) (C+R*b.val)) *
        conj (q * crtValue Z J j.1 (A+R*a.val) (C+R*b.val))) =
        (3:ℂ)^(m+n) * ∑ s ∈ T, F s ∧
      ∀ s ∈ T, ∃ ξ ζ f, VarLocal r v x y (∏ P ∈ I ∩ J, P).natDegree
        (varSharedM I J i.1 j.1).natDegree (2*d-m) (2*d-n)
        ((i,j),s) (F s) I J R ξ ζ f := by
  let B := ∏ P ∈ I ∪ J, P
  let _ := boxFintype (B^2).natDegree
  let f : RP (B^2) (B^2) → ℂ := fun z => ∏ P ∈ I ∪ J, crtPair Z I J i.1 j.1 P z.1.val z.2.val
  obtain ⟨U,hU,_,hinv⟩ := varReindex (hi.monic hj) (hi.coprime hj)
  let K (s : R3 × R3) := varTranslate (hi.monic hj) f A C (jetUnit B U s.1) (jetUnit B U s.2)
  refine ⟨fun s => p*conj q*K s,?_,?_⟩
  · rw [← mul_sum, mul_left_comm, sum_product]
    have he := varPoisson (hi.monic hj) (hi.coprime hj) hU A C m n f
    refine Eq.trans ?_ (congrArg (p*conj q*·) he)
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    dsimp only [f]
    rw [crtValue_residue hi hj, map_mul]
    ring
  · intro s hs
    obtain ⟨hs₁,hs₂⟩ := mem_product.mp hs
    have hi' {s : R3} {m : ℕ} (hs : s ∈ basisBox (2*B.natDegree-m)) :
        jetUnit B R (jetUnit B U s) = s :=
      hinv s ((basisBox_mem _ _).mpr
        (((basisBox_mem _ _).mp hs).trans_le (Nat.cast_le.mpr (Nat.sub_le _ _))))
    refine ⟨jetUnit B U s.1,jetUnit B U s.2,crtIndex_local hi hj hs
      (Prod.ext (hi' hs₁).symm (hi' hs₂).symm) ?_⟩
    have hc : ‖p*conj q‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul hp hq (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans_eq ?_
    exact varTranslate_norm (hi.monic hj) f A C _ _

end Chowla02

/- CrtFamily -/
namespace Chowla02
open Finset Polynomial
open scoped Classical ComplexConjugate

variable {r v x y : ℕ} {Z : CrtBase} {R : R3}

noncomputable def crtSeries (Z : CrtBase) (S : Finset CrtIndex)
    (I : CrtIndex → Finset R3) (p : CrtIndex → ℂ) (E K : R3) : ℂ :=
  ∑ i ∈ S, p i * crtValue Z (I i) i.1 E K

/-- A full square expansion over arbitrary active rows. Every frequency
is tagged by the ordered pair of rows, including when their moduli agree. -/
theorem crtFamily (A C : R3) (m n : ℕ) [Fintype (V3 m)] [Fintype (V3 n)]
    (S : Finset CrtIndex) (I : CrtIndex → Finset R3) (p : CrtIndex → ℂ)
    (hS : ∀ i ∈ S, CrtValid r v x y Z R i (I i)) (hp : ∀ i ∈ S, ‖p i‖ ≤ 1) :
    ∃ (T : Finset VarTerm) (F : VarTerm → ℂ),
      (∑ a : V3 m, ∑ b : V3 n,
        ‖crtSeries Z S I p (A+R*a.val) (C+R*b.val)‖^2) =
        (3:ℝ)^(m+n) * ‖∑ z ∈ T, F z‖ ∧
      ∀ z ∈ T, ∃ g h I' J' ξ ζ f, VarLocal r v x y g h
        (2*(2*v-g)-m) (2*(2*v-g)-n) z (F z) I' J' R ξ ζ f := by
  let d (u : VarPair) := (∏ P ∈ I u.1 ∪ I u.2, P).natDegree
  let T (u : VarPair) := basisBox (2*d u-m) ×ˢ basisBox (2*d u-n)
  let a (i : CrtIndex) (z : V3 m × V3 n) :=
    p i * crtValue Z (I i) i.1 (A+R*z.1.val) (C+R*z.2.val)
  let W := (univ : Finset (V3 m × V3 n))
  have hc : W.card = 3^(m+n) := by
    rw [show W = univ by rfl, card_univ, Fintype.card_prod, degreeLT_card_three,
      degreeLT_card_three, pow_add]
  have hex (u : VarPair) : ∃ F : R3 × R3 → ℂ, u.1 ∈ S → u.2 ∈ S →
      (∑ w ∈ W, a u.1 w * conj (a u.2 w)) = (W.card:ℂ) * ∑ s ∈ T u, F s ∧
      ∀ s ∈ T u, ∃ g h I' J' ξ ζ f, VarLocal r v x y g h
        (2*(2*v-g)-m) (2*(2*v-g)-n) (u,s) (F s) I' J' R ξ ζ f := by
    by_cases hu : u.1 ∈ S ∧ u.2 ∈ S
    · have h₁ := hS _ hu.1
      have h₂ := hS _ hu.2
      obtain ⟨F,he,hl⟩ := crtIndex_expand h₁ h₂ A C m n (hp _ hu.1) (hp _ hu.2)
      refine ⟨F,fun _ _ => ⟨?_,?_⟩⟩
      · rw [hc, Nat.cast_pow, Nat.cast_ofNat, show W = univ by rfl, Fintype.sum_prod_type]
        exact he
      intro s hs
      obtain ⟨ξ,ζ,f,hf⟩ := hl s hs
      rw [varShared_union_degree (h₁.primes h₂) h₁.hv h₂.hv] at hf
      exact ⟨_,_,_,_,ξ,ζ,f,hf⟩
    exact ⟨fun _ => 0,fun h₁ h₂ => (hu ⟨h₁,h₂⟩).elim⟩
  let F (z : VarTerm) := Classical.choose (hex z.1) z.2
  refine ⟨crtTerms S T,F,?_,?_⟩
  · have he := crtEnergy S T W a F (fun i hi j hj =>
      (Classical.choose_spec (hex (i,j)) hi hj).1)
    rw [hc, Nat.cast_pow, Nat.cast_ofNat, show W = univ by rfl, Fintype.sum_prod_type] at he
    exact he
  intro z hz
  obtain ⟨h₁,h₂,hs⟩ := crtTerms_mem.mp hz
  exact (Classical.choose_spec (hex z.1) h₁ h₂).2 z.2 hs

end Chowla02

/- CrtWitness -/
namespace Chowla02
open Finset Polynomial Window
open scoped Classical

variable {n d e r k l w q u δ : ℕ} {R : R3}

/-- A representation on a fibre by a sum of rows with bounded constant
weights. The active sets and weights can vary with the fibre. -/
def CrtSeriesOn (r v x y l w δ : ℕ) (R A C : R3) (G : R3 × R3 → ℂ) : Prop :=
  ∃ (Z : CrtBase) (S : Finset CrtIndex) (I : CrtIndex → Finset R3) (p : CrtIndex → ℂ),
    (∀ i ∈ S, CrtValid r v x y Z R i (I i)) ∧ (∀ i ∈ S, ‖p i‖ ≤ 1) ∧
    ∀ E ∈ boundFiber R (l+1) δ A, ∀ K ∈ boundFiber R (w+1) δ C,
      G (E,K) = crtSeries Z S I p E K

theorem crtSeriesOn_expand {v x y : ℕ} {G : R3 × R3 → ℂ}
    (hR : R ≠ 0) {A C : R3} (h : CrtSeriesOn r v x y l w δ R A C G) :
    let m := l+1-δ-R.natDegree
    let n' := w+1-δ-R.natDegree
    ∃ (T : Finset VarTerm) (F : VarTerm → ℂ),
      (∑ E ∈ boundFiber R (l+1) δ A, ∑ K ∈ boundFiber R (w+1) δ C, ‖G (E,K)‖^2) =
        (3:ℝ)^(m+n') * ‖∑ z ∈ T, F z‖ ∧
      ∀ z ∈ T, ∃ g h I J ξ ζ f, VarLocal r v x y g h
        (2*(2*v-g)-m) (2*(2*v-g)-n') z (F z) I J R ξ ζ f := by
  obtain ⟨Z,S,I,p,hS,hp,hf⟩ := h
  let _ := boxFintype (l+1-δ-R.natDegree)
  let _ := boxFintype (w+1-δ-R.natDegree)
  obtain ⟨T,F,he,hl⟩ := crtFamily A C (l+1-δ-R.natDegree) (w+1-δ-R.natDegree) S I p hS hp
  refine ⟨T,F,?_,hl⟩
  rw [← he]
  have he' : (∑ E ∈ boundFiber R (l+1) δ A, ∑ K ∈ boundFiber R (w+1) δ C, ‖G (E,K)‖^2) =
      ∑ E ∈ boundFiber R (l+1) δ A, ∑ K ∈ boundFiber R (w+1) δ C,
        ‖crtSeries Z S I p E K‖^2 :=
    sum_congr rfl fun E hE => sum_congr rfl fun K hK => by rw [hf E hE K hK]
  rw [he']
  simp_rw [boundFiber_sum hR]

/-- The inner Fourier majorant in varLift_witness is proved here for
the concrete row sum. Only a representation of the extension by these
rows on each fibre is required. -/
theorem crtWitness (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : q ≤ 6*k) (hs : 200*n ≤ r*r)
    (hw : l+w = wideA n d e r+1) (hl : l ≤ w) (hu : u ≤ wideV d e r)
    (hy : 0 < coeffLen n d e r k w u)
    {S : Finset R3}
    (hS : ∀ Z ∈ S, Z ≠ 0 ∧ ∃ E F : R3, W E F = Z ∧ E.natDegree = l ∧ F.natDegree = w)
    (f : R3 → ℂ) (G : R3 × R3 → ℂ)
    (hext : ∀ Z ∈ S, ∀ t : R3 × R3, W t.1 t.2 = Z → t.1.natDegree = l →
      t.2.natDegree = w → f Z = G t)
    (hR : R ≠ 0) (hc : δ+R.natDegree = boundCost n d e r k q)
    (hrep : ∀ (X : V3 (l+1)) (Y : V3 (w+1)),
      CrtSeriesOn r (wideV d e r-u) (coeffLen n d e r k l u) (coeffLen n d e r k w u)
        l w δ R X.val Y.val G) :
    ‖∑ Z ∈ S, f Z‖ * 3^(2*r) ≤ (3:ℝ)^(wideA n d e r+(wideV d e r-u)) := by
  apply varLift_witness H he hr hk hq hs hw hl hu hy hS f G hext hR δ
  intro X Y
  obtain ⟨T,F,he',hf⟩ := crtSeriesOn_expand hR (hrep X Y)
  refine ⟨T,F,he'.le,?_⟩
  intro z hz _
  obtain ⟨g,h,I,J,ξ,ζ,f',h'⟩ := hf z hz
  refine ⟨g,h,I,J,R,ξ,ζ,f',?_⟩
  simp only [wideFreq, ← hc, ← Nat.sub_sub]
  exact h'

end Chowla02

/- Local source credit: Chowla02, Task02Rows.lean. The proof text is included here. -/
