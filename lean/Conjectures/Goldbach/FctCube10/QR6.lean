import Conjectures.Goldbach.FctCube10.QR4
import Conjectures.Goldbach.FctCube10.QR5
import Conjectures.Goldbach.FctCube10.QR2

section
-- C10CubicM1Force
open NumberField IsDedekindDomain FctCube10.CubicQR FctCube10.CubicQR.Tame
namespace FctCube10.PureCubic.Five.CubicM1
noncomputable section
set_option maxHeartbeats 1200000 in
theorem lin_five (P:Place) (h3:(3:O)∉P.asIdeal)
    (hL : (1-2*A)∈P.asIdeal) :
    (5:O ⧸ P.asIdeal)=0 ∧ Ideal.Quotient.mk P.asIdeal A=3 := by
  let φ := Ideal.Quotient.mk P.asIdeal
  have h0 : (3:O ⧸ P.asIdeal)≠0 := by
    rw [← map_ofNat φ];exact mt Ideal.Quotient.eq_zero_iff_mem.mp h3
  have hm : φ (1-2*A)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hL
  rw [map_sub,map_one,map_mul,map_ofNat] at hm
  have h := congrArg φ A_relation
  rw [map_sub,map_pow,map_ofNat,map_zero] at h
  have h5 : (5:O ⧸ P.asIdeal)=0 := by
    apply (mul_eq_zero.mp (show (3:O ⧸ P.asIdeal)*5=0 by
      linear_combination (-(1+2*φ A+4*(φ A)^2))*hm-8*h)).resolve_left h0
  refine ⟨h5,?_⟩
  change φ A=3
  linear_combination -3*hm-φ A*h5
set_option maxHeartbeats 1200000 in
theorem val_int_unit (P:Place) (x:O) (hx:x∉P.asIdeal) :
    P.valuation K (x:K)=1 := by
  apply val_one
  rw [red_int]
  exact mt Ideal.Quotient.eq_zero_iff_mem.mp hx
set_option maxHeartbeats 1200000 in
theorem no_other (P:Place) (h2:(2:O)∉P.asIdeal) (h3:(3:O)∉P.asIdeal)
    (hL:(1-2*A)∉P.asIdeal)
    {u v z:ℤ} {α:K} (he:u^3-2*v^3=z^5) (hα:α≠0) (ee:(u:K)-v*a=eps (-1)*α^5) :
    localBit P (D b1) (r1 z α)+localBit P (D b2) (r2 z α)=0 := by
  have hv3 := val_int_unit P _ h3
  have hv2 := val_int_unit P _ h2
  have hvL := val_int_unit P _ hL
  change P.valuation K (algebraMap O K 3)=1 at hv3
  change P.valuation K (algebraMap O K 2)=1 at hv2
  change P.valuation K (algebraMap O K (1-2*A))=1 at hvL
  rw [map_ofNat] at hv3 hv2
  rw [map_sub,map_mul,map_ofNat,map_one] at hvL
  change P.valuation K (1-2*a)=1 at hvL
  have hs : 1+A∉P.asIdeal := by
    intro hx
    apply h3
    have hm := P.asIdeal.mul_mem_left (A^2-A+1) hx
    rw [show (A^2-A+1)*(1+A)=3 by linear_combination A_relation] at hm
    exact hm
  have hvS := val_int_unit P _ hs
  change P.valuation K (algebraMap O K (1+A))=1 at hvS
  rw [map_add,map_one] at hvS
  change P.valuation K (1+a)=1 at hvS
  have ha : P.valuation K a=1 := by
    have hh : (P.valuation K a)^3=1 := by rw [←map_pow,sub_eq_zero.mp a_relation,hv2]
    simpa using hh
  have ht := congrArg (P.valuation K) t_spec
  rw [map_mul,map_pow,e_val,one_pow,mul_one,ha] at ht
  have h1 : P.valuation K (D b1)=1 := by rw [d1,map_mul,map_pow,e_val,hvL,one_pow,one_mul]
  have h2' : P.valuation K (D b2)=1 := by
    rw [d2,map_mul,map_mul,map_pow,map_pow,e_val,hvL,hvS];simp
  have hb1 : P.valuation K (B1:K)≤1 := P.valuation_le_one (K:=K) B1
  have hb2 : P.valuation K (B2:K)≤1 := P.valuation_le_one (K:=K) B2
  have hb : (B1:K)=b1 := by
    change algebraMap O K (A^2-1)=_
    rw [map_sub,map_pow,map_one];rfl
  have hd : (B2:K)=b2 := by
    change algebraMap O K (1-A)=_
    rw [map_sub,map_one];rfl
  rw [hb] at hb1
  rw [hd] at hb2
  obtain ⟨hn1,hn2⟩ := r_ne he hα ee
  have hi : IsSquare (D (c z α)) := (isSquare_iff_exists_sq _).mpr ⟨_,square_eq he hα ee⟩
  exact (congrArg₂ (·+·) (good P t b1 (c z α) hv3 ht hb1 h1 hn1 hi)
    (good P t b2 (c z α) hv3 ht hb2 h2' hn2 hi)).trans (zero_add _)
set_option maxHeartbeats 1200000 in
theorem force (σ:K →+* ℝ)
    {u v z:ℤ} {α:K} (hc:IsCoprime u v) (hz:¬(3:ℤ)∣z) (he:u^3-2*v^3=z^5)
    (hα:α≠0) (ee:(u:K)-v*a=eps (-1)*α^5) :
    (H σ).bit (D b1) (r1 z α)+(H σ).bit (D b2) (r2 z α)=0 := by
  classical
  have hzero (P:Place) : oddBit P (D b1) (r1 z α)+oddBit P (D b2) (r2 z α)=0 := by
    by_cases h2 : (2:O)∈P.asIdeal
    · simp [oddBit,h2]
    rw [oddBit,oddBit,ite_eq_right h2,ite_eq_right h2]
    by_cases h3 : (3:O)∈P.asIdeal
    · exact at_three P h3 hz he hα ee
    by_cases hl : (1-2*A)∈P.asIdeal
    · obtain ⟨h5,ha⟩ := lin_five P h3 hl
      exact at_five_linear P h5 ha hc he hα ee
    exact no_other P h2 h3 hl he hα ee
  obtain ⟨hn1,hn2⟩ := r_ne he hα ee
  obtain ⟨h1,h2⟩ := real_pos σ he hα ee
  have hr1 : realBit σ (D b1) (r1 z α)=0 := by simp [realBit,not_lt.mpr h1.le]
  have hr2 : realBit σ (D b2) (r2 z α)=0 := by simp [realBit,not_lt.mpr h2.le]
  change (realBit σ (D b1) (r1 z α)+∑ᶠ P:Place,oddBit P (D b1) (r1 z α))+
    (realBit σ (D b2) (r2 z α)+∑ᶠ P:Place,oddBit P (D b2) (r2 z α))=0
  rw [hr1,hr2,zero_add,zero_add,← finsum_add_distrib (finite_oddBit d1_ne hn1) (finite_oddBit d2_ne hn2)]
  simp only [hzero,finsum_zero]
end
end FctCube10.PureCubic.Five.CubicM1
end
section
-- C10CubicTransport
namespace FctCube10.CubicQR
open FctCube10.PureCubic FctCube10.PureCubic.Five
def LinearLocalTransport : Prop :=
  ∀ {q X Y : ℚ}, q≠0 → ((X:K)+(Y:K)*a)≠0 →
    ∀ (p:ℕ) [Fact p.Prime], p≠2 →
      (∑ P:Tame.Over p,Tame.localBit P.point (q:K) ((X:K)+(Y:K)*a)) =
        Tame.localBit (Rational.place p) q (X^3+2*Y^3)
theorem linearTransport_of_local (hloc: LinearLocalTransport) :
    LinearTransport (Tame.H realEmbedding) := by
  intro q X Y hq hz
  have hh := Rational.project realEmbedding q ((X:K)+(Y:K)*a) hq hz
  rw [Rational.norm_linear] at hh
  apply hh
  intro p fp hp
  exact hloc hq hz p hp
theorem S2.cut_of_local_transport (hloc : LinearLocalTransport) : SpecializedCut 2 :=
  S2.cut_of_linear_transport (linearTransport_of_local hloc)
end FctCube10.CubicQR
end
section
-- C10CubicClearDenom
namespace FctCube10.CubicQR
open FctCube10.PureCubic NumberField
open scoped BigOperators
noncomputable section
def IntegralLinearAt (p:ℕ) [Fact p.Prime] : Prop :=
  ∀ (q:ℚ) (x y:ℤ), q≠0 → ((x:K)+(y:K)*a)≠0 →
    (∑ P:Tame.Over p,Tame.localBit P.point (q:K) ((x:K)+(y:K)*a)) =
      Tame.localBit (Rational.place p) q (Algebra.norm ℚ ((x:K)+(y:K)*a))
theorem rat_mul_den (X : ℚ) : X*(X.den:ℚ)=X.num := by
  have h : X=(X.num:ℚ)/(X.den:ℚ) := (Rat.num_div_den X).symm
  nth_rw 1 [h]
  exact div_mul_cancel₀ _ (by exact_mod_cast X.den_nz)
theorem clear_linear {p:ℕ} [Fact p.Prime] (hi : IntegralLinearAt p)
    {q X Y : ℚ} (hq:q≠0) (hz:((X:K)+(Y:K)*a)≠0) :
    (∑ P:Tame.Over p,Tame.localBit P.point (q:K) ((X:K)+(Y:K)*a)) =
      Tame.localBit (Rational.place p) q (X^3+2*Y^3) := by
  let i : ℤ := X.num * Y.den
  let j : ℤ := Y.num * X.den
  let d : ℤ := X.den * Y.den
  let z : K := (X:K)+(Y:K)*a
  have hdp : 0<d := by
    unfold d
    exact mul_pos (by exact_mod_cast X.den_pos) (by exact_mod_cast Y.den_pos)
  have hd : (d:K)≠0 := by exact_mod_cast ne_of_gt hdp
  have hXd : X*(d:ℚ)=(i:ℚ) := by
    unfold d i
    push_cast
    rw [←mul_assoc,rat_mul_den]
  have hYd : Y*(d:ℚ)=(j:ℚ) := by
    unfold d j
    push_cast
    rw [mul_comm (X.den:ℚ),←mul_assoc,rat_mul_den]
  have hI : (X:K)*(d:K)=(i:K) := by exact_mod_cast hXd
  have hJ : (Y:K)*(d:K)=(j:K) := by exact_mod_cast hYd
  have hij : (i:K)+(j:K)*a=z*(d:K) := by
    unfold z
    rw [←hI,←hJ]
    ring
  have hz' : (i:K)+(j:K)*a≠0 := hij.symm ▸ mul_ne_zero hz hd
  have Hprod := hi q i j hq hz'
  rw [hij,map_mul] at Hprod
  have Hd := hi q d 0 hq (by simpa using hd)
  simp at Hd
  have hl (P : Tame.Over p) :
      Tame.localBit P.point (q:K) (z*(d:K)) =
        Tame.localBit P.point (q:K) z + Tame.localBit P.point (q:K) (d:K) := by
    rw [Tame.localBit_symm P.point (q:K), Tame.localBit_mul P.point hz hd,
      Tame.localBit_symm P.point z, Tame.localBit_symm P.point (d:K)]
  have hnz : Algebra.norm ℚ z ≠ 0 := by
    exact (Algebra.norm_ne_zero_iff).mpr hz
  have hnd : Algebra.norm ℚ (d:K) ≠ 0 := by
    exact (Algebra.norm_ne_zero_iff).mpr hd
  have hr :
      Tame.localBit (Rational.place p) q (Algebra.norm ℚ z * Algebra.norm ℚ (d:K)) =
        Tame.localBit (Rational.place p) q (Algebra.norm ℚ z) +
          Tame.localBit (Rational.place p) q (Algebra.norm ℚ (d:K)) := by
    rw [Tame.localBit_symm (Rational.place p) q,Tame.localBit_mul (Rational.place p) hnz hnd,
      Tame.localBit_symm (Rational.place p) (Algebra.norm ℚ z),
      Tame.localBit_symm (Rational.place p) (Algebra.norm ℚ (d:K))]
  simp_rw [hl,Finset.sum_add_distrib,hr,Hd] at Hprod
  change (∑ P:Tame.Over p,Tame.localBit P.point (q:K) z) =
    Tame.localBit (Rational.place p) q (X^3+2*Y^3)
  have hh := add_right_cancel Hprod
  rwa [show Algebra.norm ℚ z = X^3+2*Y^3 from Rational.norm_linear X Y] at hh
end
end FctCube10.CubicQR
end
section
-- C10CubicAllPlaces
namespace FctCube10.CubicQR
open FctCube10.PureCubic FctCube10.PureCubic.Five
open scoped BigOperators
theorem local_transport_of_unramified (h : ∀ (p:ℕ) [Fact p.Prime],
    p≠2 → p≠3 → IntegralLinearAt p) : LinearLocalTransport := by
  intro q X Y hq hz p fp hp
  by_cases hp3 : p=3
  · subst p
    have H := Tame.Over.at_three q ((X:K)+(Y:K)*a) hq hz
    rw [Rational.norm_linear] at H
    exact H
  · exact clear_linear (h p hp hp3) hq hz
theorem S2.cut_of_unramified (h : ∀ (p:ℕ) [Fact p.Prime],
    p≠2 → p≠3 → IntegralLinearAt p) : SpecializedCut 2 :=
  S2.cut_of_local_transport (local_transport_of_unramified h)
end FctCube10.CubicQR
end
section
-- C10M1SingleBridge
namespace FctCube10.CubicQR
open FctCube10.PureCubic FctCube10.PureCubic.Five
theorem m1_cut_of_linear_transport (P : LinearTransport (Tame.H realEmbedding)) :
    SpecializedCut (-1) := by
  intro u v z α _ _ hc hu hz he ha hee
  let H := Tame.H realEmbedding
  exact False.elim (m1_from_linear_and_local H
    (fun _ _ hx => d1_linear_bit H P hx)
    (fun _ _ hx => d2_linear_bit H Rational.h rationalBitInputs P hx)
    hu he ha hee (CubicM1.force realEmbedding hc hz he ha hee))
theorem m1_cut_of_unramified (h : ∀ (p:ℕ) [Fact p.Prime],
    p≠2 → p≠3 → IntegralLinearAt p) : SpecializedCut (-1) :=
  m1_cut_of_linear_transport (linearTransport_of_local (local_transport_of_unramified h))
end FctCube10.CubicQR
end
section
-- C10CubicSpecializedCuts
namespace FctCube10.CubicQR
open FctCube10.PureCubic.Five
theorem at_unramified (p:ℕ) [Fact p.Prime] (h2:p≠2) (h3:p≠3) :
    IntegralLinearAt p := by
  intro q x y hq hz
  exact Tame.Over.at_linear h2 h3 q x y hq hz
theorem specialized_s2 : SpecializedCut 2 := S2.cut_of_unramified at_unramified
theorem specialized_m1 : SpecializedCut (-1) := m1_cut_of_unramified at_unramified
end FctCube10.CubicQR
end
