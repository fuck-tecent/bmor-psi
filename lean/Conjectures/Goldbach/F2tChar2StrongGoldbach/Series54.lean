import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series04
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series40
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series48
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series50
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series52
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series53
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoAlgebra. See entry for licenses and changes.
section Part64AxisTwoAlgebra
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite54x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite54x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_coeff_of_monic {F : K[X]} {a : ℕ} (fm : F.Monic) (fd : F.natDegree=a) :
    F.coeff a=1 := by
  rw [←fd,coeff_natDegree]
  exact fm

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_trace_mul_square {s Q : K[X]} (sm : s.Monic) (qm : Q.Monic) :
    (s^2*Q).nextCoeff=Q.nextCoeff := by
  rw [(sm.pow 2).nextCoeff_mul qm,pow_two, sm.nextCoeff_mul sm,CharTwo.add_self_eq_zero,zero_add]

set_option maxHeartbeats 4000000 in
def axisTwoTop (a : ℕ) (c : K) : K[X] := X^(a+1)+C c*X^a

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_top_add_low {a : ℕ} (c : K) {Z : K[X]} (hz : Z.degree < a) :
    (axisTwoTop a c+Z).Monic ∧ (axisTwoTop a c+Z).natDegree=a+1 ∧
      (axisTwoTop a c+Z).nextCoeff=c := by
  let P := axisTwoTop a c+Z
  have hc (j : ℕ) (hj : a ≤ j) :
      P.coeff j=(if j=a+1 then 1 else 0)+(if j=a then c else 0) := by
    have hZ : Z.coeff j=0 := coeff_eq_zero_of_degree_lt (hz.trans_le (by exact_mod_cast hj))
    dsimp only [P,axisTwoTop]
    rw [coeff_add,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X_pow,hZ,add_zero,mul_ite,mul_one,mul_zero]
  have hc' : P.coeff (a+1)=1 := by rw [hc (a+1) (Nat.le_succ a)]; simp
  have hn : P ≠ 0 := by
    intro ep
    rw [ep,coeff_zero] at hc'
    exact zero_ne_one hc'
  have hD : P.degree < ((a+2:ℕ):WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    rw [hc j (by omega)]
    simp [show j≠a+1 by omega,show j≠a by omega]
  have hnat : P.natDegree=a+1 := by
    have l : a+1 ≤ P.natDegree := le_natDegree_of_ne_zero (by rw [hc']; exact one_ne_zero)
    have u := (natDegree_lt_iff_degree_lt hn).mpr hD
    omega
  refine ⟨?_,hnat,?_⟩
  · unfold Monic leadingCoeff
    rw [hnat,hc']
  · rw [nextCoeff_of_natDegree_pos (by omega : 0< P.natDegree),hnat,show a+1-1=a by omega,
      hc _ le_rfl]
    simp

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_top_spec (a : ℕ) (c : K) :
    (axisTwoTop a c).Monic ∧ (axisTwoTop a c).natDegree=a+1 ∧
      (axisTwoTop a c).nextCoeff=c := by
  simpa only [add_zero] using axisTwo_top_add_low c (Z:=(0:K[X])) (by simp)

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_top_exact {a : ℕ} (c : K) {Y : K[X]}
    (ym : Y.Monic) (yd : Y.natDegree=a+1) (yc : Y.nextCoeff=c) :
    ∃ Z : degreeLT K a, Y=axisTwoTop a c+Z.val := by
  let Z := Y-axisTwoTop a c
  have hz : Z.degree < a := by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    change (Y-axisTwoTop a c).coeff j=0
    rw [coeff_sub]
    obtain ⟨tm,td,tc⟩ := axisTwo_top_spec a c
    by_cases h₁ : j=a
    · subst j
      have eY : Y.coeff a=c := by
        rwa [nextCoeff_of_natDegree_pos (by omega : 0< Y.natDegree),yd,show a+1-1=a by omega] at yc
      have eT : (axisTwoTop a c).coeff a=c := by
        rwa [nextCoeff_of_natDegree_pos (by omega : 0<(axisTwoTop a c).natDegree),
          td,show a+1-1=a by omega] at tc
      rw [eY,eT,sub_self]
    · by_cases h₂ : j=a+1
      · subst j
        rw [axisTwo_coeff_of_monic ym yd,axisTwo_coeff_of_monic tm td,sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : Y.natDegree < j),
          coeff_eq_zero_of_natDegree_lt (by omega : (axisTwoTop a c).natDegree < j),sub_zero]
  exact ⟨⟨Z,mem_degreeLT.mpr hz⟩,by dsimp only [Z];ring⟩

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_cancel_degree {P H : K[X]} {a : ℕ}
    (pm : P.Monic) (hm : H.Monic) (pd : P.natDegree=a+1) (hd : H.natDegree=a+1)
    (ht : P.nextCoeff=H.nextCoeff) :
    (P+H).degree < a := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_add]
  by_cases h₁ : j=a
  · subst j
    rw [nextCoeff_of_natDegree_pos (by omega : 0< P.natDegree),
      nextCoeff_of_natDegree_pos (by omega : 0< H.natDegree), pd,hd,show a+1-1=a by omega] at ht
    rw [ht,CharTwo.add_self_eq_zero]
  · by_cases h₂ : j=a+1
    · subst j
      rw [axisTwo_coeff_of_monic pm pd,axisTwo_coeff_of_monic hm hd,CharTwo.add_self_eq_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j),
        coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < j),zero_add]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_add_profile {P H : K[X]} {a : ℕ}
    (pm : P.Monic) (hm : H.Monic) (pd : P.natDegree=a+1) (hd : H.natDegree=a+1) :
    P.nextCoeff=H.nextCoeff+1 ↔ (P+H).Monic ∧ (P+H).natDegree=a := by
  have hp1 : 0< P.natDegree := by omega
  have hh1 : 0< H.natDegree := by omega
  have traceP : P.nextCoeff=P.coeff a := by rw [nextCoeff_of_natDegree_pos hp1,pd,show a+1-1=a by omega]
  have traceH : H.nextCoeff=H.coeff a := by rw [nextCoeff_of_natDegree_pos hh1,hd,show a+1-1=a by omega]
  rw [traceP,traceH]
  constructor
  · intro ht
    have c : (P+H).coeff a=1 := by
      rw [coeff_add,ht,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
    have hn : P+H≠0 := by
      intro e
      rw [e,coeff_zero] at c
      exact zero_ne_one c
    have hde : (P+H).degree < ((a+1:ℕ):WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]
      intro j hj
      rw [coeff_add]
      by_cases h₁ : j=a+1
      · subst j
        rw [axisTwo_coeff_of_monic pm pd,axisTwo_coeff_of_monic hm hd,CharTwo.add_self_eq_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j),
          coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < j),zero_add]
    have hnat : (P+H).natDegree=a := by
      have l : a ≤ (P+H).natDegree := le_natDegree_of_ne_zero (c ▸ one_ne_zero)
      have u := (natDegree_lt_iff_degree_lt hn).mpr hde
      omega
    exact ⟨by unfold Monic leadingCoeff; rwa [hnat],hnat⟩
  · intro h
    have c := axisTwo_coeff_of_monic h.1 h.2
    rw [coeff_add] at c
    have hh := CharTwo.add_self_eq_zero (H.coeff a)
    linear_combination c-hh

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem axisTwo_gate_iff {D M A B H : K[X]} (eq : M*B=D*A+H) (hh : IsCoprime (D*M) H) :
    IsCoprime A H ↔ IsCoprime B H := by
  rw [IsCoprime.mul_left_iff] at hh
  have hh' : IsCoprime (D*A) H ↔ IsCoprime (M*B) H := by
    rw [eq]
    exact ⟨fun u => (shift_unit_self.mpr u.symm).symm,fun u => (shift_unit_self.mp u.symm).symm⟩
  simpa only [IsCoprime.mul_left_iff,hh.1,hh.2,true_and] using hh'

set_option maxHeartbeats 4000000 in
def axisTwoSourceSum (n : ℕ) (H : K[X]) (d e : ℕ)
    (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) : ℂ :=
    ∑ M : MonicDegK K e, β M.val *
      ∑ D : MonicDegK K d, ∑ B : MonicDegK K (n-e),
        if IsCoprime M.val D.val ∧ IsCoprime (D.val*M.val) H ∧
          IsCoprime B.val H ∧ D.val∣M.val*B.val+H ∧
          (M.val*B.val).nextCoeff=H.nextCoeff+1 then
            let A := (M.val*B.val+H)/ₘ D.val
            α B.val * (muK A:ℂ) * tag D.val A
        else 0

set_option maxHeartbeats 4000000 in
def axisTwoBStar (M H D : K[X]) : K[X] := (compactAxisLift M H D).1

set_option maxHeartbeats 4000000 in
def axisTwoB (D b : K[X]) (a : ℕ) (t : K) (Z : K[X]) : K[X] :=
  b+D*(axisTwoTop a t+Z)

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_B_independent {s H Q₀ Q₁ D : K[X]} (dm : D.Monic)
    (hcop : IsCoprime (s^2*Q₀) D) (hc : D ∣ Q₀-Q₁)
    (ht : Q₀.nextCoeff=Q₁.nextCoeff)
    (a : ℕ) (Z : K[X]) :
    axisTwoB D (axisTwoBStar (s^2*Q₀) H D) a
        (Q₀.nextCoeff+H.nextCoeff+D.nextCoeff+1) Z =
      axisTwoB D (axisTwoBStar (s^2*Q₁) H D) a
        (Q₁.nextCoeff+H.nextCoeff+D.nextCoeff+1) Z := by
  have hc' : D∣s^2*Q₀-s^2*Q₁ := by
    rw [←mul_sub]
    exact dvd_mul_of_dvd_right hc _
  obtain ⟨_,hB⟩ := compact_axis_lift_congr dm hcop hc' H
  unfold axisTwoBStar
  rw [hB,ht]

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem axisTwo_adjusted_shift_low {D M H : K[X]} {n d e a : ℕ}
    (dm : D.Monic) (mm : M.Monic) (hm : H.Monic)
    (dd : D.natDegree=d) (md : M.natDegree=e) (hd : H.natDegree=n)
    (hdeg : e+d+a+1=n) :
    (H+(M*D)*axisTwoTop a (H.nextCoeff+M.nextCoeff+D.nextCoeff)).degree < ((n-1:ℕ):WithBot ℕ) := by
  let L := axisTwoTop a (H.nextCoeff+M.nextCoeff+D.nextCoeff)
  have spec := axisTwo_top_spec a (H.nextCoeff+M.nextCoeff+D.nextCoeff)
  change L.Monic ∧ L.natDegree=a+1 ∧ L.nextCoeff=H.nextCoeff+M.nextCoeff+D.nextCoeff at spec
  obtain ⟨lm,ld,ltc⟩ := spec
  have lm' : ((M*D)*L).Monic := (mm.mul dm).mul lm
  have ld' : ((M*D)*L).natDegree=(n-1)+1 := by
    rw [(mm.mul dm).natDegree_mul lm,mm.natDegree_mul dm,md,dd,ld]
    omega
  have ht : H.nextCoeff=((M*D)*L).nextCoeff := by
    rw [(mm.mul dm).nextCoeff_mul lm,mm.nextCoeff_mul dm,ltc]
    linear_combination -(CharTwo.add_self_eq_zero M.nextCoeff)-(CharTwo.add_self_eq_zero D.nextCoeff)
  exact axisTwo_cancel_degree hm lm' (by omega) ld' ht

end
end SuperPolyChar2.Part64

end Part64AxisTwoAlgebra

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoClasses. See entry for licenses and changes.
section Part64AxisTwoClasses
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite54x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite54x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_add_low_monic {F Z : K[X]} {b : ℕ} (fm : F.Monic) (fd : F.natDegree=b)
    (hb : 0 < b) (hz : Z.degree < ((b-1:ℕ):WithBot ℕ)) :
    (Z+F).Monic ∧ (Z+F).natDegree=b ∧ (Z+F).nextCoeff=F.nextCoeff := by
  have hlt : Z.degree < F.degree := by
    rw [degree_eq_natDegree fm.ne_zero,fd]
    exact hz.trans_le (by exact_mod_cast Nat.sub_le b 1)
  have d : (Z+F).natDegree=b :=
    (natDegree_eq_of_degree_eq (degree_add_eq_right_of_degree_lt hlt)).trans fd
  refine ⟨fm.add_of_right hlt,d,?_⟩
  rw [nextCoeff_of_natDegree_pos (by omega : 0 < (Z+F).natDegree),
    nextCoeff_of_natDegree_pos (by omega : 0 < F.natDegree),d,fd,coeff_add,
      coeff_eq_zero_of_degree_lt hz,zero_add]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
def axisTwoClass {d : ℕ} (D : MonicDegK K d) (u : degreeLT K d) (t : K) (b : ℕ) :
    Finset (MonicDegK K b) :=
  (compactQClass D u b).filter (fun Q => Q.val.nextCoeff=t)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_profile_from_box {d b : ℕ} (db : d < b)
    (D : MonicDegK K d) (u : degreeLT K d) (t : K) (Z : degreeLT K (b-d-1)) :
    let Y := axisTwoTop (b-d-1) (t+D.val.nextCoeff)+Z.val
    let Q := u.val+D.val*Y
    Q.Monic ∧ Q.natDegree=b ∧ Q.nextCoeff=t := by
  intro Y Q
  have ⟨ym,yd,yt⟩ := axisTwo_top_add_low (t+D.val.nextCoeff) (mem_degreeLT.mp Z.property)
  have ym' : Y.Monic := ym
  have yd' : Y.natDegree=b-d := by change Y.natDegree=b-d-1+1 at yd; omega
  have ft : (D.val*Y).nextCoeff=t := by
    rw [D.property.1.nextCoeff_mul ym',show Y.nextCoeff=t+D.val.nextCoeff from yt]
    linear_combination CharTwo.add_self_eq_zero D.val.nextCoeff
  have Fm := D.property.1.mul ym'
  have Fd : (D.val*Y).natDegree=b := by
    rw [D.property.1.natDegree_mul ym',D.property.2,yd']
    omega
  have hsmall : u.val.degree < ((b-1:ℕ):WithBot ℕ) :=
    (mem_degreeLT.mp u.property).trans_le (by exact_mod_cast (show d≤ b-1 by omega))
  exact ⟨(axisTwo_add_low_monic Fm Fd (by omega) hsmall).1,
    (axisTwo_add_low_monic Fm Fd (by omega) hsmall).2.1,
      (axisTwo_add_low_monic Fm Fd (by omega) hsmall).2.2.trans ft⟩

set_option maxHeartbeats 4000000 in
theorem axisTwo_class_iff {d b : ℕ} (db : d < b)
    (D : MonicDegK K d) (u : degreeLT K d) (t : K) (Q : MonicDegK K b) :
    Q∈ axisTwoClass D u t b ↔ ∃ Z : degreeLT K (b-d-1),
      Q.val = u.val+D.val*(axisTwoTop (b-d-1) (t+D.val.nextCoeff)+Z.val) := by
  constructor
  · intro hs
    have ht := (mem_filter.mp hs).2
    have hd := (mem_filter.mp (mem_filter.mp hs).1).2
    obtain ⟨Y,he⟩ := hd
    have hsmall : (-u.val).degree < ((b-1:ℕ):WithBot ℕ) := by
      rw [degree_neg]
      exact (mem_degreeLT.mp u.property).trans_le (by exact_mod_cast (show d≤ b-1 by omega))
    obtain ⟨fm,fd,ft⟩ := axisTwo_add_low_monic Q.property.1 Q.property.2 (by omega : 0 < b) hsmall
    have eq : -u.val+Q.val=D.val*Y := by linear_combination he
    rw [eq] at fm fd ft
    have ym := D.property.1.of_mul_monic_left fm
    have yd : Y.natDegree=b-d-1+1 := by
      rw [D.property.1.natDegree_mul ym,D.property.2] at fd
      omega
    have yt : Y.nextCoeff=t+D.val.nextCoeff := by
      rw [D.property.1.nextCoeff_mul ym,ht] at ft
      linear_combination ft-CharTwo.add_self_eq_zero D.val.nextCoeff
    obtain ⟨Z,hZ⟩ := axisTwo_top_exact (t+D.val.nextCoeff) ym yd yt
    refine ⟨Z,?_⟩
    exact (show Q.val=u.val+D.val*Y by linear_combination he).trans (by rw [hZ])
  · rintro ⟨Z,hZ⟩
    have ht := (axisTwo_profile_from_box db D u t Z).2.2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [hZ,add_sub_cancel_left]
      exact dvd_mul_right ..
    · rw [hZ]
      exact ht

set_option maxHeartbeats 4000000 in
theorem axisTwo_class_card {d b : ℕ} (db : d < b)
    (D : MonicDegK K d) (u : degreeLT K d) (t : K) :
    (axisTwoClass D u t b).card=qK K^(b-d-1) := by
  let a := b-d-1
  let f (Z : degreeLT K a) : MonicDegK K b :=
    ⟨u.val+D.val*(axisTwoTop a (t+D.val.nextCoeff)+Z.val),
      (axisTwo_profile_from_box db D u t Z).1,(axisTwo_profile_from_box db D u t Z).2.1⟩
  rw [← card_degreeLTK (K:=K) a,← card_univ]
  symm
  refine card_bij (fun Z _=> f Z) ?_ ?_ ?_
  · intro Z _
    exact (axisTwo_class_iff db D u t (f Z)).mpr ⟨Z,rfl⟩
  · intro Z _ Z' _ h
    have e := congrArg (fun A : MonicDegK K b => A.val) h
    change u.val+D.val*(axisTwoTop a (t+D.val.nextCoeff)+Z.val)=
      u.val+D.val*(axisTwoTop a (t+D.val.nextCoeff)+Z'.val) at e
    exact Subtype.ext (add_left_cancel (mul_left_cancel₀ D.property.1.ne_zero (add_left_cancel e)))
  · intro Q hQ
    obtain ⟨Z,hZ⟩ := (axisTwo_class_iff db D u t Q).mp hQ
    exact ⟨Z,mem_univ _,Subtype.ext hZ.symm⟩

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem axisTwo_class_sum {V : Type*} [AddCommMonoid V] {d b : ℕ}
    (D : MonicDegK K d) (f : MonicDegK K b → V) :
    (∑ u : degreeLT K d,∑ t : K,∑ Q∈ axisTwoClass D u t b,f Q) = ∑ Q,f Q := by
  rw [←compact_Q_class_sum D f]
  apply sum_congr rfl
  intro u _
  exact sum_fiberwise_of_maps_to (fun (Q : MonicDegK K b) (_ : Q∈ compactQClass D u b) =>
    mem_univ (Q.val.nextCoeff)) f

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_B_star_spec {M H D : K[X]} (dm : D.Monic) (co : IsCoprime M D) :
    (axisTwoBStar M H D).degree < D.degree ∧ D∣M*(axisTwoBStar M H D)+H := by
  unfold axisTwoBStar compactAxisLift
  rw [dite_eq_left (show D.Monic ∧ IsCoprime M D from ⟨dm,co⟩)]
  obtain ⟨hdeg,hdiv⟩ := (compact_axis_lift_exists dm co H).choose_spec
  exact ⟨hdeg,⟨_,hdiv.symm⟩⟩

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_B_congruence {M H D B : K[X]} (dm : D.Monic) (co : IsCoprime M D) :
    D∣M*B+H ↔ D∣B-axisTwoBStar M H D := by
  let b := axisTwoBStar M H D
  have hb := (axisTwo_B_star_spec (H:=H) dm co).2
  constructor
  · intro e
    apply co.symm.dvd_of_dvd_mul_left
    have h := dvd_sub e hb
    convert h using 1; ring
  · intro e
    have he := dvd_add (dvd_mul_of_dvd_right e M) hb
    convert he using 1; ring

set_option maxHeartbeats 4000000 in
theorem axisTwo_actual_B_class {n d e a : ℕ} {M H : K[X]}
    (D : MonicDegK K d) (mm : M.Monic) (co : IsCoprime M D.val)
    (room : e+d+a+1=n) (B : MonicDegK K (n-e)) :
    (D.val∣M*B.val+H ∧ (M*B.val).nextCoeff=H.nextCoeff+1) ↔
      ∃ Z : degreeLT K a, B.val=axisTwoB D.val (axisTwoBStar M H D.val) a
        (M.nextCoeff+H.nextCoeff+D.val.nextCoeff+1) Z.val := by
  have deg : d< n-e := by omega
  have da : n-e-d-1=a := by omega
  let c : degreeLT K d := ⟨axisTwoBStar M H D.val,by
    have h := (axisTwo_B_star_spec (H:=H) D.property.1 co).1
    apply mem_degreeLT.mpr
    rwa [degree_eq_natDegree D.property.1.ne_zero,D.property.2] at h⟩
  let t := M.nextCoeff+H.nextCoeff+1
  have ht : (M*B.val).nextCoeff=H.nextCoeff+1 ↔ B.val.nextCoeff=t := by
    rw [mm.nextCoeff_mul B.property.1]
    have e := CharTwo.add_self_eq_zero M.nextCoeff
    unfold t
    constructor
    · intro h
      linear_combination h-e
    · intro h
      linear_combination h+e
  have e : t+D.val.nextCoeff=M.nextCoeff+H.nextCoeff+D.val.nextCoeff+1 := by unfold t; ring
  rw [axisTwo_B_congruence D.property.1 co,ht]
  have cl := axisTwo_class_iff deg D c t B
  unfold axisTwoClass compactQClass at cl
  simp only [mem_filter,mem_univ,true_and] at cl
  rw [cl,da,e]
  rfl

end
end SuperPolyChar2.Part64

end Part64AxisTwoClasses

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoFixedMReindex. See entry for licenses and changes.
section Part64AxisTwoFixedMReindex
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite54x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
def axisTwoARows (M D H : K[X]) (b : ℕ) : Finset (MonicDegK K b) :=
  univ.filter fun A => M ∣ D*A.val+H

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_congruence_stable {M D H h A : K[X]} (hh : M∣h-H) :
    M∣D*A+H ↔ M∣D*A+h := by
  constructor
  · intro ha
    convert dvd_add ha hh using 1
    ring
  · intro ha
    convert dvd_sub ha hh using 1
    ring

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_baseField_E_dvd {M D h : K[X]} (dm : D.Monic) (hc : IsCoprime M D) :
    M ∣ D*(compactAxisLift M h D).2+h := by
  unfold compactAxisLift
  rw [dite_eq_left (show D.Monic ∧ IsCoprime M D from ⟨dm,hc⟩)]
  have eq := (compact_axis_lift_exists dm hc h).choose_spec.2
  use (compact_axis_lift_exists dm hc h).choose.1
  linear_combination eq+CharTwo.add_self_eq_zero h

set_option maxHeartbeats 4000000 in
theorem axisTwo_A_baseField_row {M D h H : K[X]} {d e a : ℕ}
    (mm : M.Monic) (md : M.natDegree=e) (hd : IsMonicOfDegree D d)
    (hc : IsCoprime M D) (hh : h.degree < ((e+d+a:ℕ):WithBot ℕ)) (hmod : M∣h-H)
    {V : Type*} [AddCommMonoid V] (f : K[X]→V) :
    (∑ A∈ axisTwoARows M D H (e+a),f A.val) =
      ∑ X₀ : MonicDegK K a, f (M*X₀.val+(compactAxisLift M h D).2) := by
  let E := (compactAxisLift M h D).2
  have ht : h.degree < ((M.natDegree+d+a:ℕ):WithBot ℕ) := by rwa [md]
  have he : E.degree < ((e+a:ℕ):WithBot ℕ) := by
    simpa only [E,md] using (compact_axis_lift_stats mm hd hc ht).2.2
  have Ediv : M∣D*E+h := axisTwo_baseField_E_dvd hd.monic hc
  let Aof (X₀ : MonicDegK K a) : MonicDegK K (e+a) := by
    have mX := mm.mul X₀.property.1
    have dX : (M*X₀.val).natDegree=e+a := by rw [mm.natDegree_mul X₀.property.1,md,X₀.property.2]
    have he' : E.degree < (M*X₀.val).degree := by rwa [degree_eq_natDegree mX.ne_zero,dX]
    exact ⟨M*X₀.val+E,mX.add_of_left he',(natDegree_add_eq_left_of_degree_lt he').trans dX⟩
  symm
  refine sum_bij (fun X₀ _ => Aof X₀) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro X₀ _
    apply mem_filter.mpr
    refine ⟨mem_univ _,(axisTwo_congruence_stable (D:=D) hmod).mpr ?_⟩
    change M∣D*(M*X₀.val+E)+h
    have hdvd : M∣D*(M*X₀.val) :=
      (dvd_mul_right M X₀.val).trans (dvd_mul_left (M*X₀.val) D)
    exact (dvd_add hdvd Ediv).trans (dvd_of_eq (by ring))
  · intro X₀ _ Y₀ _ e
    have h : (Aof X₀).val=(Aof Y₀).val := congrArg Subtype.val e
    change M*X₀.val+E=M*Y₀.val+E at h
    exact Subtype.ext (mul_left_cancel₀ mm.ne_zero (add_right_cancel h))
  · intro A hA
    have h1 := (axisTwo_congruence_stable (D:=D) hmod).mp (mem_filter.mp hA).2
    have h2 : M∣A.val-E := by
      apply hc.dvd_of_dvd_mul_left
      convert dvd_sub h1 Ediv using 1
      ring
    obtain ⟨X₀,hX⟩ := h2
    have hE' : (-E).degree < A.val.degree := by
      rw [degree_neg,degree_eq_natDegree A.property.1.ne_zero,A.property.2]
      exact he
    have hm : (M*X₀).Monic := by
      rw [←hX,sub_eq_add_neg]
      exact A.property.1.add_of_left hE'
    have hXm := mm.of_mul_monic_left hm
    have deg : (M*X₀).natDegree=e+a := by
      rw [←hX,sub_eq_add_neg,natDegree_add_eq_left_of_degree_lt hE',A.property.2]
    have xd : X₀.natDegree=a := by rw [mm.natDegree_mul hXm,md] at deg; omega
    refine ⟨⟨X₀,hXm,xd⟩,mem_univ _,Subtype.ext ?_⟩
    change M*X₀+E=A.val
    linear_combination -hX

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_small_coprime_prime {h F : K[X]} (hi : Irreducible h)
    (hn : F≠0) (hd : F.natDegree < h.natDegree) :
    IsCoprime F h := (hi.coprime_iff_not_dvd.mpr
      (fun dv => (not_le_of_gt hd) (natDegree_le_of_dvd dv hn))).symm

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem axisTwo_short_side_subset {M H h : K[X]} {d : ℕ} (hm : M.Monic)
    (hi : Irreducible h) (dsmall : d < h.natDegree) (msmall : M.natDegree < h.natDegree) :
    compactShortSide M H d ⊆ compactShortSide M h d := by
  intro D hD
  obtain ⟨dm,hc,_⟩ := compactShortSide_mem.mp hD
  exact compactShortSide_mem.mpr ⟨dm,hc,
    (axisTwo_small_coprime_prime hi hm.ne_zero msmall).mul_left
      (axisTwo_small_coprime_prime hi dm.monic.ne_zero (dm.natDegree_eq.symm ▸ dsmall))⟩

end
end SuperPolyChar2.Part64

end Part64AxisTwoFixedMReindex

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoSourceReindex. See entry for licenses and changes.
section Part64AxisTwoSourceReindex
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite54x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem axisTwo_div_exact {D F : K[X]} (dm : D.Monic) (df : D∣F) :
    D*(F/ₘ D)=F := by
  have hh := modByMonic_add_div F D
  rwa [(modByMonic_eq_zero_iff_dvd dm).mpr df,zero_add] at hh

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem axisTwo_div_monic {D F : K[X]} (dm : D.Monic) (fm : F.Monic) (df : D∣F) :
    (F/ₘ D).Monic :=
  dm.of_mul_monic_left ((axisTwo_div_exact dm df).symm ▸ fm)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
def axisTwoBRows (M D H : K[X]) (b : ℕ) : Finset (MonicDegK K b) :=
  univ.filter fun B => D∣M*B.val+H ∧ (M*B.val).nextCoeff=H.nextCoeff+1

set_option maxHeartbeats 4000000 in
theorem axisTwo_A_B_reindex {H : K[X]} {N e d : ℕ}
    (Mh : H.Monic) (Hn : H.natDegree=N+1)
    (D : MonicDegK K d) (M : MonicDegK K e) (hde : d+e ≤ N)
    {V : Type*} [AddCommMonoid V] (f : K[X]→K[X]→V) :
      (∑ B∈ axisTwoBRows M.val D.val H (N+1-e),f ((M.val*B.val+H)/ₘ D.val) B.val) =
        ∑ A∈ axisTwoARows M.val D.val H (N-d),f A.val ((D.val*A.val+H)/ₘ M.val) := by
  let bf (B : MonicDegK K (N+1-e)) := (M.val*B.val+H)/ₘ D.val
  let af (A : MonicDegK K (N-d)) := (D.val*A.val+H)/ₘ M.val
  have bm (B : MonicDegK K (N+1-e)) : (M.val*B.val).Monic := M.property.1.mul B.property.1
  have bd (B : MonicDegK K (N+1-e)) : (M.val*B.val).natDegree=N+1 := by
    rw [M.property.1.natDegree_mul B.property.1,M.property.2,B.property.2]
    omega
  have am (A : MonicDegK K (N-d)) : (D.val*A.val).Monic := D.property.1.mul A.property.1
  have ad (A : MonicDegK K (N-d)) : (D.val*A.val).natDegree=N := by
    rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2]
    omega
  have A0 (B : MonicDegK K (N+1-e)) (hg : B∈ axisTwoBRows M.val D.val H (N+1-e)) :
      (bf B).Monic ∧ (bf B).natDegree=N-d ∧ D.val*bf B=M.val*B.val+H := by
    obtain ⟨dv,tr⟩ := (mem_filter.mp hg).2
    obtain ⟨m,dg⟩ := (axisTwo_add_profile (bm B) Mh (bd B) Hn).mp tr
    exact ⟨axisTwo_div_monic D.property.1 m dv,
      (natDegree_divByMonic _ D.property.1).trans (by rw [dg,D.property.2]),
      axisTwo_div_exact D.property.1 dv⟩
  have B0 (A : MonicDegK K (N-d)) (hg : A∈ axisTwoARows M.val D.val H (N-d)) :
      (af A).Monic ∧ (af A).natDegree=N+1-e ∧ M.val*af A=D.val*A.val+H := by
    have lower : (D.val*A.val).degree < H.degree := by
      rw [degree_eq_natDegree (am A).ne_zero,degree_eq_natDegree Mh.ne_zero,ad A,Hn]
      exact_mod_cast (show N < N+1 by omega)
    have m := Mh.add_of_right lower
    have g : (D.val*A.val+H).natDegree=N+1 :=
      (natDegree_add_eq_right_of_degree_lt lower).trans Hn
    have dv := (mem_filter.mp hg).2
    exact ⟨axisTwo_div_monic M.property.1 m dv,
      (natDegree_divByMonic _ M.property.1).trans (by rw [g,M.property.2]),
      axisTwo_div_exact M.property.1 dv⟩
  let Aof (B : MonicDegK K (N+1-e)) (hg : B∈ axisTwoBRows M.val D.val H (N+1-e)) :
      MonicDegK K (N-d) := ⟨bf B,(A0 B hg).1,(A0 B hg).2.1⟩
  let Bof (A : MonicDegK K (N-d)) (hg : A∈ axisTwoARows M.val D.val H (N-d)) :
      MonicDegK K (N+1-e) := ⟨af A,(B0 A hg).1,(B0 A hg).2.1⟩
  have mA (B : MonicDegK K (N+1-e)) (hB : B∈ axisTwoBRows M.val D.val H (N+1-e)) :
      Aof B hB∈ axisTwoARows M.val D.val H (N-d) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change M.val∣D.val*bf B+H
    rw [(A0 B hB).2.2,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact dvd_mul_right ..
  have mB (A : MonicDegK K (N-d)) (hA : A∈ axisTwoARows M.val D.val H (N-d)) :
      Bof A hA∈ axisTwoBRows M.val D.val H (N+1-e) := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · change D.val∣M.val*af A+H
      rw [(B0 A hA).2.2,add_assoc,CharTwo.add_self_eq_zero,add_zero]
      exact dvd_mul_right ..
    · have eq := (axisTwo_add_profile (bm (Bof A hA)) Mh (bd (Bof A hA)) Hn).mpr
      apply eq
      change (M.val*af A+H).Monic ∧ (M.val*af A+H).natDegree=N
      rw [(B0 A hA).2.2,add_assoc,CharTwo.add_self_eq_zero,add_zero]
      exact ⟨am A,ad A⟩
  have fe (B : MonicDegK K (N+1-e)) (hB : B∈ axisTwoBRows M.val D.val H (N+1-e)) :
      af (Aof B hB)=B.val := by
    unfold af
    change (D.val*(bf B)+H)/ₘ M.val=B.val
    rw [(A0 B hB).2.2,add_assoc,CharTwo.add_self_eq_zero,add_zero,
      mul_divByMonic_cancel_left _ M.property.1]
  have ge (A : MonicDegK K (N-d)) (hA : A∈ axisTwoARows M.val D.val H (N-d)) :
      bf (Bof A hA)=A.val := by
    unfold bf
    change (M.val*(af A)+H)/ₘ D.val=A.val
    rw [(B0 A hA).2.2,add_assoc,CharTwo.add_self_eq_zero,add_zero,
      mul_divByMonic_cancel_left _ D.property.1]
  refine sum_bij' Aof Bof mA mB (fun B hB => Subtype.ext (fe B hB))
    (fun A hA => Subtype.ext (ge A hA)) ?_
  intro B hB
  change f (bf B) B.val=f (bf B) (af (Aof B hB))
  rw [fe B hB]

end
end SuperPolyChar2.Part64

end Part64AxisTwoSourceReindex

-- Adapted for this bundle from SuperPolyChar2.Part64BrunAxisTwoBBox. See entry for licenses and changes.
section Part64BrunAxisTwoBBox
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part34 Part36b1b Part46f Part32a
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology BigOperators
noncomputable section
noncomputable local instance localFinite54x6 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite54x7 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {N d e : ℕ} {H : K[X]}

set_option maxHeartbeats 4000000 in
theorem axisTwo_trueB_box_sum {M : K[X]}
    (hM : M.Monic) (D : MonicDegK K d) (hc : IsCoprime M D.val) (hde : d+e≤ N)
    {V : Type*} [AddCommMonoid V] (f : K[X]→V) :
    (∑ B∈ axisTwoBRows M D.val H (N+1-e), f B.val) =
      ∑ Z : degreeLT K (N-e-d),
        f (axisTwoB D.val (axisTwoBStar M H D.val) (N-e-d)
          (M.nextCoeff+H.nextCoeff+D.val.nextCoeff+1) Z.val) := by
  let a := N-e-d
  let b := axisTwoBStar M H D.val
  let τ := M.nextCoeff+H.nextCoeff+1
  let c := M.nextCoeff+H.nextCoeff+D.val.nextCoeff+1
  let B (Z : degreeLT K a) := axisTwoB D.val b a c Z.val
  have hd : d< N+1-e := by omega
  have ha : N+1-e-d-1=a := by dsimp only [a]; omega
  have hn : e+d+a+1=N+1 := by dsimp only [a]; omega
  have hb : b.degree < (d:WithBot ℕ) := by
    have h := (axisTwo_B_star_spec (H:=H) D.property.1 hc).1
    rwa [degree_eq_natDegree D.property.1.ne_zero,D.property.2] at h
  let u : degreeLT K d := ⟨b,mem_degreeLT.mpr hb⟩
  have prof (Z : degreeLT K a) : (B Z).Monic ∧ (B Z).natDegree=N+1-e := by
    let Z' : degreeLT K (N+1-e-d-1) := ⟨Z.val,by rw [ha]; exact Z.property⟩
    have h := axisTwo_profile_from_box hd D u τ Z'
    have ht : τ+D.val.nextCoeff=c := by dsimp only [τ,c]; ring
    simp only [ha,ht,Z',u,axisTwoB,B] at h ⊢
    exact ⟨h.1,h.2.1⟩
  let F (Z : degreeLT K a) := (⟨B Z,prof Z⟩ : MonicDegK K (N+1-e))
  symm
  apply sum_bij (fun Z _ => F Z)
  · intro Z _
    refine mem_filter.mpr ⟨mem_univ _,(axisTwo_actual_B_class (H:=H) D hM hc hn (F Z)).mpr ?_⟩
    exact ⟨Z,rfl⟩
  · intro Z _ Y _ hZ
    have h := congrArg Subtype.val hZ
    change b+D.val*(axisTwoTop a c+Z.val)=b+D.val*(axisTwoTop a c+Y.val) at h
    exact Subtype.ext (add_left_cancel (mul_left_cancel₀ D.property.1.ne_zero (add_left_cancel h)))
  · intro G hG
    obtain ⟨Z,hZ⟩ := (axisTwo_actual_B_class (H:=H) D hM hc hn G).mp (mem_filter.mp hG).2
    exact ⟨Z,mem_univ _,Subtype.ext hZ.symm⟩
  · intro Z _
    rfl

end
end SuperPolyChar2.Part64

end Part64BrunAxisTwoBBox

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoAuxiliaryPrime. See entry for licenses and changes.
section Part64AxisTwoAuxiliaryPrime
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part46h1 Part53AdditiveVaughanArithmetic SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite54x8 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_unit_card_le {M : K[X]} (mm : M.Monic) :
    Nat.card (AdjoinRoot M)ˣ ≤ qK K^M.natDegree := by
  let _ : Fintype (AdjoinRoot M) := Part46l4.residueFintype mm
  have coe : Function.Injective (fun u : (AdjoinRoot M)ˣ => (u : AdjoinRoot M)) := Units.val_injective
  have n := Nat.card_le_card_of_injective _ coe
  have E := Nat.card_congr (AdjoinRoot.powerBasisAux' mm).equivFun.toEquiv
  calc
    _ ≤ Nat.card (AdjoinRoot M) := n
    _ = Nat.card (Fin M.natDegree → K) := E
    _ = _ := by rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin];rfl

set_option maxHeartbeats 4000000 in
theorem axisTwo_Iq_pos {p : ℕ} (hp : 0< p) : 0<(Iq K p:ℝ) := by
  have hi := Iq_lower_bound (K:=K) hp
  have hq : 0< qK K^p := pow_pos Fintype.card_pos _
  exact_mod_cast Nat.pos_of_ne_zero (fun he : Iq K p=0 => by
    rw [he,Nat.mul_zero,Nat.mul_zero] at hi
    omega)

set_option maxHeartbeats 4000000 in
theorem axisTwo_auxiliary_prime_finite {M H : K[X]} (mm : M.Monic) (hc : IsCoprime H M)
    {p : ℕ} (hp : 0 < p) (wide : 2*M.natDegree ≤ p)
    (gain : (3*(M.natDegree:ℝ)+p+2) < (Real.sqrt (qK K))^(p-2*M.natDegree)) :
    ∃ h : K[X], h.Monic ∧ Irreducible h ∧ h.natDegree=p ∧ M ∣ h-H := by
  by_cases m0 : M.natDegree=0
  · have eM : M=1 := eq_one_of_monic_natDegree_zero mm m0
    have ip := axisTwo_Iq_pos (K:=K) hp
    have hc : 0<(monicIrredFinsetK K p).card := by
      change 0<((monicIrredFinsetK K p).card:ℝ) at ip
      exact_mod_cast ip
    obtain ⟨h,hh⟩ := card_pos.mp hc
    obtain ⟨hm,hi,hd⟩ := mem_monicIrredFinsetK_iff.mp hh
    exact ⟨h,hm,hi,hd,by rw [eM];exact one_dvd _⟩
  let q : ℝ := qK K
  let t := Real.sqrt q
  let e := M.natDegree
  let S : ℝ := ∑ F∈ monics K p,if M∣F-H then movingLambda F else 0
  let phase (F : K[X]) : ℝ := if M∣F-H then 1 else 0
  let φ : ℝ := Nat.card (AdjoinRoot M)ˣ
  have q0 : 0< q := qK_cast_pos
  have t0 : 0< t := Real.sqrt_pos.mpr q0
  have hsq : q=t^2 := (Real.sq_sqrt q0.le).symm
  have φ0 : 0<φ := by
    let _ : Fintype (AdjoinRoot M) := Part46l4.residueFintype mm
    let _ : Fintype (AdjoinRoot M)ˣ := Fintype.ofFinite _
    have p0 : 0< Nat.card (AdjoinRoot M)ˣ := Nat.card_pos
    dsimp only [φ]
    exact_mod_cast p0
  have φB : φ≤ q^e := by
    dsimp only [φ,q,e]
    exact_mod_cast axisTwo_unit_card_le mm
  have A := s94_baseField_mangoldt_AP_half mm (Nat.pos_of_ne_zero m0) hc hp wide
  change |S-q^p/φ|≤(3*(e:ℝ)+2)*t^p at A
  have B := GenericPowerTail.additive_proper_prime_power_error phase
      (fun G => by unfold phase; split <;> norm_num) hp
  have eS : (∑ F∈ monics K p,(mangoldt F:ℝ)*phase F)=S := by
    apply sum_congr rfl
    intro F _
    by_cases hd : M∣F-H <;> simp [phase,hd,movingLambda]
  rw [eS] at B
  by_contra! no
  have hs : (∑ F∈ monicIrredFinsetK K p,phase F)=0 := by
    apply sum_eq_zero
    intro F hF
    obtain ⟨fm,fi,fd⟩ := mem_monicIrredFinsetK_iff.mp hF
    exact ite_eq_right (fun d => no F fm fi fd d)
  rw [hs,mul_zero,sub_zero] at B
  have upper : q^p/φ ≤ (3*(e:ℝ)+p+2)*t^p := by
    have AA := neg_le_of_abs_le A
    have BB := le_of_abs_le B
    linarith only [AA,BB]
  have eq : q^p=q^e*(t^p*t^(p-2*e)) := by
    rw [hsq,←pow_mul,←pow_mul,←pow_add,←pow_add]
    congr 1
    omega
  have lo : t^p*t^(p-2*e) ≤ q^p/φ := by
    refine le_trans ?_ (div_le_div_of_nonneg_left (pow_nonneg q0.le _) φ0 φB)
    rw [eq,mul_div_cancel_left₀ _ (pow_ne_zero _ q0.ne')]
  rw [mul_comm (3*(e:ℝ)+p+2)] at upper
  exact (not_le_of_gt (mul_lt_mul_of_pos_left gain (pow_pos t0 p))) (lo.trans upper)

set_option maxHeartbeats 4000000 in
theorem axisTwo_auxiliary_prime_uniform (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (M H : K[X]), M.Monic → IsCoprime H M →
      (M.natDegree:ℝ)≤(1/2-δ)*n →
      ∃ h : K[X], h.Monic ∧ Irreducible h ∧ h.natDegree=n-2 ∧ M∣h-H := by
  let q : ℝ := qK K
  let t := Real.sqrt q
  have q1 : 1< q := by linarith [qK_cast_ge_two (K:=K)]
  have t0 : 0< t := Real.sqrt_pos.mpr (zero_lt_one.trans q1)
  have t1 : 1< t := by
    by_contra! C
    have h := pow_le_pow_left₀ t0.le C 2
    rw [show t^2=q from Real.sq_sqrt (zero_lt_one.trans q1).le] at h
    norm_num at h
    linarith
  have c0 : 0<δ*Real.log t := mul_pos hδ (Real.log_pos t1)
  have aux := (isLittleO_pow_exp_pos_mul_atTop 1 c0).bound (show (0:ℝ)<1/8 by norm_num)
  obtain ⟨N,hiN⟩ := exists_nat_ge ((2:ℝ)/δ)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually aux,
    eventually_ge_atTop N,eventually_ge_atTop 3] with n H hN hn
  intro M Ht mm hc room
  have En : (2:ℝ)≤δ*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (hiN.trans (Nat.cast_le.mpr hN))
  have n0 : 0<(n:ℝ) := by positivity
  have e0 : (0:ℝ)≤ M.natDegree := by positivity
  have δn0 : 0≤δ*n := by positivity
  have wide : 2*M.natDegree≤ n-2 := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]
    norm_num
    nlinarith only [En,room,δn0]
  have diff : δ*(n:ℝ) ≤ ((n-2-2*M.natDegree:ℕ):ℝ) := by
    rw [Nat.cast_sub wide,Nat.cast_sub (by omega),Nat.cast_mul]
    norm_num
    nlinarith only [En,room]
  have H0 : (n:ℝ) ≤ 1/8 * Real.exp ((δ*Real.log t)*(n:ℝ)) := by
    change ‖(n:ℝ)^1‖ ≤ (1/8:ℝ)*‖Real.exp ((δ*Real.log t)*(n:ℝ))‖ at H
    simpa only [pow_one,Real.norm_of_nonneg n0.le,Real.norm_of_nonneg (Real.exp_pos _).le] using H
  have e1 : Real.exp ((δ * Real.log t)*(n:ℝ)) ≤ t^(n-2-2*M.natDegree) := by
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos t0]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left diff (Real.log_pos t1).le
    linarith only [this,show δ*Real.log t*(n:ℝ)=Real.log t*(δ*n) by ring]
  apply axisTwo_auxiliary_prime_finite mm hc (by omega) wide
  refine lt_of_lt_of_le ?_ e1
  rw [Nat.cast_sub (by omega)]
  norm_num
  nlinarith only [H0,room,n0,e0,δn0]

end
end SuperPolyChar2.Part64

end Part64AxisTwoAuxiliaryPrime

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoFixedMMask. See entry for licenses and changes.
section Part64AxisTwoFixedMMask
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
noncomputable local instance localFinite54x9 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def axisTwoWeight (ρ : Fin J → ℕ) (r : ℕ) (s Q H A : K[X]) : ℂ :=
  (∑ π∈ monicIrredFinsetK K r,
      if π∣(s^2*Q)*A*H then 0 else axisDivisorCount ρ (s^2*Q) (axisD (π*Q) A)) /
    ((Iq K r:ℂ)*(compactWitnessDensity ρ (s^2*Q):ℂ))

set_option maxHeartbeats 4000000 in
theorem axisTwo_weight_agrees (ρ : Fin J → ℕ) (r : ℕ) (s Q H E X₀ : K[X]) :
    axisTwoWeight ρ r s Q H (s^2*Q*X₀+E)=compactAxisWeight ρ r s Q H E X₀ := by
  rw [compactAxisWeight_eq]
  rfl

set_option maxHeartbeats 4000000 in
def axisTwoMaskBudget (ρ : Fin J → ℕ) (r : ℕ) (s Q H h : K[X]) (L : ℝ) : ℝ :=
  ((H.natDegree+h.natDegree:ℕ):ℝ)*L /
    ((Iq K r:ℝ)*compactWitnessDensity ρ (s^2*Q))

set_option maxHeartbeats 4000000 in
theorem axisTwo_mask_change {ρ : Fin J → ℕ} {r : ℕ} {s Q H h A : K[X]}
    (hr : 0 < r) (hH : H≠0) (hh : h≠0)
    (hp : 0 < compactWitnessDensity ρ (s^2*Q)) {L : ℝ} (hL : 0≤ L)
    (cap : ∀ π∈ monicIrredFinsetK K r, ‖axisDivisorCount ρ (s^2*Q) (axisD (π*Q) A)‖≤ L) :
    ‖axisTwoWeight ρ r s Q H A-axisTwoWeight ρ r s Q h A‖ ≤
      axisTwoMaskBudget ρ r s Q H h L := by
  let S := monicIrredFinsetK K r
  let bad := S.filter fun π => π∣H*h
  let P := (s^2*Q)*A
  let V (π : K[X]) := axisDivisorCount ρ (s^2*Q) (axisD (π*Q) A)
  let f (π : K[X]) := (if π∣P*H then 0 else V π)-(if π∣P*h then 0 else V π)
  have zero (π : K[X]) (hπ : π∈ S) (hbad : π∉ bad) : f π=0 := by
    have hd : ¬π∣H*h := fun d => hbad (mem_filter.mpr ⟨hπ,d⟩)
    have ht : ¬π∣H := fun a => hd (dvd_mul_of_dvd_left a h)
    have ht' : ¬π∣h := fun a => hd (dvd_mul_of_dvd_right a H)
    have pr := (mem_monicIrredFinsetK_iff.mp hπ).2.1.prime
    simp only [f,pr.dvd_mul,ht,ht',or_false,sub_self]
  have Hb : (bad.card:ℝ) ≤ ((H.natDegree+h.natDegree:ℕ):ℝ) := by
    have h1 := Part33a.card_irred_dvd_le (mul_ne_zero hH hh) hr
    rw [natDegree_mul hH hh] at h1
    exact_mod_cast h1.trans (Nat.div_le_self ..)
  have row : ∀ π∈ bad, ‖f π‖≤ L := by
    intro π hπ
    have hc := cap π (mem_filter.mp hπ).1
    change ‖V π‖≤ L at hc
    unfold f
    split <;> split <;>
      first | simpa only [sub_zero,zero_sub,norm_neg,sub_self,norm_zero] using hc
            | simpa only [sub_zero,zero_sub,norm_neg,sub_self,norm_zero] using hL
  have normB : ‖∑ π∈ S,f π‖≤((H.natDegree+h.natDegree:ℕ):ℝ)*L := by
    rw [←sum_subset (filter_subset _ _) zero]
    refine (norm_sum_le _ _).trans ((sum_le_sum row).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right Hb hL
  unfold axisTwoWeight axisTwoMaskBudget
  rw [←sub_div,←sum_sub_distrib,norm_div,norm_mul,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact div_le_div_of_nonneg_right normB (by positivity)

set_option maxHeartbeats 4000000 in
def axisTwoWError (ρ : Fin J → ℕ) (r : ℕ) (s Q H : K[X]) (d a : ℕ) : ℝ :=
  ∑ D∈ compactShortSide (s^2*Q) H d,
    ∑ A∈ axisTwoARows (s^2*Q) D H ((s^2*Q).natDegree+a),
      ‖axisTwoWeight ρ r s Q H A.val-1‖^2

set_option maxHeartbeats 4000000 in
private theorem axisTwo_mask_point {f g : ℂ} {z : ℝ} (W : ‖f-g‖≤ z) :
    ‖f-1‖^2≤2*‖g-1‖^2+2*z^2 := by
  have h := norm_add_le (f-g) (g-1)
  rw [show (f-g)+(g-1)=f-1 by ring] at h
  have u := h.trans (add_le_add W le_rfl)
  exact (pow_le_pow_left₀ (norm_nonneg _) u 2).trans (by nlinarith [sq_nonneg (z-‖g-1‖)])

set_option maxHeartbeats 4000000 in
private theorem axisTwo_mask_sums {ι T : Type*} [Fintype T]
    {S U : Finset ι} (sub : S⊆ U) {B z : ℝ}
    (hc : (S.card:ℝ)≤ B) {f g : ι→T→ℂ}
    (W : ∀ i∈ S,∀ j,‖f i j-g i j‖≤ z) :
    (∑ i∈ S,∑ j : T,‖f i j-1‖^2) ≤
      2*(∑ i∈ U,∑ j : T,‖g i j-1‖^2)+2*((Fintype.card T:ℝ)*B)*z^2 := by
  let Q (i : ι) := ∑ j : T,‖g i j-1‖^2
  calc
    _ ≤ ∑ i∈ S,∑ j : T,(2*‖g i j-1‖^2+2*z^2) :=
        sum_le_sum (fun i hi => sum_le_sum (fun j _ => axisTwo_mask_point (W i hi j)))
    _ = 2*(∑ i∈ S,Q i)+2*((Fintype.card T:ℝ)*(S.card:ℝ))*z^2 := by
      simp only [sum_add_distrib,←mul_sum,Q,sum_const,nsmul_eq_mul,card_univ]
      ring
    _ ≤ _ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg sub (f:=Q) (fun _ _ _ => by unfold Q;positivity)) (by norm_num)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) (by norm_num))
          (sq_nonneg z)

set_option maxHeartbeats 4000000 in
theorem axisTwo_w_fixedM_compare {ρ : Fin J → ℕ} {r d a : ℕ} {s Q H h : K[X]}
    (hs : s.Monic) (hq : Q.Monic) (hr : 0 < r) (hH : H≠0) (hi : Irreducible h)
    (hmod : s^2*Q∣h-H) (hd : d < h.natDegree) (he : (s^2*Q).natDegree < h.natDegree)
    (hroom : h.degree < (((s^2*Q).natDegree+d+a:ℕ):WithBot ℕ))
    (hp : 0 < compactWitnessDensity ρ (s^2*Q)) {L : ℝ} (hL : 0≤ L)
    (cap : ∀ A : K[X], IsMonicOfDegree A ((s^2*Q).natDegree+a) →
      ∀ π∈ monicIrredFinsetK K r,
        ‖axisDivisorCount ρ (s^2*Q) (axisD (π*Q) A)‖≤ L) :
    axisTwoWError ρ r s Q H d a ≤ 2*compactWError ρ s Q h d a r +
      2*((qK K:ℝ)^a*(qK K:ℝ)^d)*(axisTwoMaskBudget ρ r s Q H h L)^2 := by
  let M := s^2*Q
  let e := M.natDegree
  let S := compactShortSide M H d
  let M' := compactShortSide M h d
  let z := axisTwoMaskBudget ρ r s Q H h L
  let E (D : K[X]) := (compactAxisLift M h D).2
  let F (D : K[X]) (X₀ : MonicDegK K a) := M*X₀.val+E D
  have mm : M.Monic := (hs.pow 2).mul hq
  have sub : S ⊆ M' := axisTwo_short_side_subset mm hi hd he
  have V (D : K[X]) (hD : D∈ S) :
      ∀ X₀ : MonicDegK K a, IsMonicOfDegree (F D X₀) (e+a) := by
    obtain ⟨dm,mc,_⟩ := compactShortSide_mem.mp hD
    intro X₀
    have pd : (M*X₀.val).natDegree=e+a := by rw [mm.natDegree_mul X₀.property.1,X₀.property.2]
    have pm := mm.mul X₀.property.1
    have degreeE := (compact_axis_lift_stats mm dm mc hroom).2.2
    have lt : (E D).degree < (M*X₀.val).degree := by
      rw [degree_eq_natDegree pm.ne_zero,pd]
      exact degreeE
    exact ⟨(natDegree_add_eq_left_of_degree_lt lt).trans pd,pm.add_of_left lt⟩
  have eq (D : K[X]) (hD : D∈ S) :
      (∑ A∈ axisTwoARows M D H (e+a),‖axisTwoWeight ρ r s Q H A.val-1‖^2) =
        ∑ X₀ : MonicDegK K a,‖axisTwoWeight ρ r s Q H (F D X₀)-1‖^2 := by
    obtain ⟨dm,mc,_⟩ := compactShortSide_mem.mp hD
    exact axisTwo_A_baseField_row mm rfl dm mc hroom hmod (fun A => ‖axisTwoWeight ρ r s Q H A-1‖^2)

  have Torig : (∑ D∈ M', ∑ X₀ : MonicDegK K a, ‖axisTwoWeight ρ r s Q h (F D X₀)-1‖^2)=
      compactWError ρ s Q h d a r := by
    unfold compactWError
    refine sum_congr rfl (fun D _ => sum_congr rfl (fun X₀ _ => ?_))
    change ‖axisTwoWeight ρ r s Q h (s^2*Q*X₀.val+(compactAxisLift (s^2*Q) h D).2)-1‖^2 = _
    rw [axisTwo_weight_agrees]
  have tB : (S.card:ℝ)≤(qK K:ℝ)^d := by
    exact_mod_cast compactShortSide_card M H d
  have tW := axisTwo_mask_sums sub tB
    (f:=fun D X₀ => axisTwoWeight ρ r s Q H (F D X₀))
    (g:=fun D X₀ => axisTwoWeight ρ r s Q h (F D X₀))
    (fun D hD X₀ => axisTwo_mask_change hr hH hi.ne_zero hp hL (cap _ (V D hD X₀)))
  rw [Torig,card_monicDegK,Nat.cast_pow] at tW
  unfold axisTwoWError
  exact (le_of_eq (sum_congr rfl eq)).trans tW

end
end SuperPolyChar2.Part64

end Part64AxisTwoFixedMMask

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoBlocks. See entry for licenses and changes.
section Part64AxisTwoBlocks
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
noncomputable local instance localFinite54x10 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite54x11 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def axisTwoBReal (s Q H D : K[X]) (a : ℕ) (Z : K[X]) : K[X] :=
  axisTwoB D (axisTwoBStar (s^2*Q) H D) a
    (Q.nextCoeff+H.nextCoeff+D.nextCoeff+1) Z

set_option maxHeartbeats 4000000 in
def axisTwoAReal (s Q H D : K[X]) (a : ℕ) (Z : K[X]) : K[X] :=
  ((s^2*Q)*axisTwoBReal s Q H D a Z+H)/ₘ D

set_option maxHeartbeats 4000000 in
def axisTwoBlockOuter (α : K[X] → ℂ) (s H D u : K[X]) (t : K) (a : ℕ) (Z : K[X]) : ℂ :=
  let B := axisTwoB D (axisTwoBStar (s^2*u) H D) a
    (t+H.nextCoeff+D.nextCoeff+1) Z
  if IsCoprime B H then α B else 0

set_option maxHeartbeats 4000000 in
def axisTwoSignedRow (ρ : Fin J → ℕ) (r : ℕ) (α β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q H D : K[X]) (a : ℕ) (Z : K[X]) : ℂ :=
  let M := s^2*Q
  let B := axisTwoBReal s Q H D a Z
  let A := axisTwoAReal s Q H D a Z
  if Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H then
    (if IsCoprime B H then α B else 0) *
      (β M * (muK A:ℂ) * tag D A * axisTwoWeight ρ r s Q H A)
  else 0

set_option maxHeartbeats 4000000 in
def axisTwoSignedQ (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q H D : K[X]) (a : ℕ) (Z π : K[X]) : ℂ :=
  let M := s^2*Q
  let A := axisTwoAReal s Q H D a Z
  if Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H then
    β M * (muK A:ℂ) * tag D A *
      (if π∣M*A*H then 0 else axisDivisorCount ρ M (axisD (π*Q) A)) /
        (compactWitnessDensity ρ M:ℂ)
  else 0

set_option maxHeartbeats 4000000 in
theorem axisTwo_signed_block_row {d b : ℕ} (ρ : Fin J → ℕ) (r : ℕ)
    (α β : K[X] → ℂ) (tag : K[X]→K[X]→ℂ) (s H : K[X]) (a : ℕ) (Z : K[X])
    {D : MonicDegK K d} {u : degreeLT K d} {t : K} {Q : MonicDegK K b}
    (hq : Q∈ axisTwoClass D u t b) :
    axisTwoSignedRow ρ r α β tag s Q.val H D.val a Z =
      axisTwoBlockOuter α s H D.val u.val t a Z *
        ((∑ π∈ monicIrredFinsetK K r,axisTwoSignedQ ρ β tag s Q.val H D.val a Z π)/(Iq K r:ℂ)) := by
  by_cases hg : Squarefree Q.val ∧ IsCoprime (s^2*Q.val) D.val ∧ IsCoprime (s^2*Q.val*D.val) H
  · obtain ⟨rQ,tQ⟩ := mem_filter.mp hq
    have B : axisTwoBReal s Q.val H D.val a Z =
        axisTwoB D.val (axisTwoBStar (s^2*u.val) H D.val) a
          (t+H.nextCoeff+D.val.nextCoeff+1) Z := by
      unfold axisTwoBReal axisTwoBStar
      rw [(compact_Q_class_lift rQ hg.2.1 H).2,tQ]
    simp only [axisTwoSignedRow,axisTwoSignedQ,ite_eq_left hg,axisTwoBlockOuter,B,axisTwoWeight]
    rw [←sum_div,←mul_sum]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  · simp only [axisTwoSignedRow,axisTwoSignedQ,ite_eq_right hg,sum_const_zero,zero_div,mul_zero]

set_option maxHeartbeats 4000000 in
theorem axisTwo_signed_block_split {d b : ℕ} (ρ : Fin J → ℕ) (r : ℕ) (α β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (s H : K[X]) (a : ℕ) (Z : K[X]) (D : MonicDegK K d) :
    (∑ Q : MonicDegK K b,axisTwoSignedRow ρ r α β tag s Q.val H D.val a Z) =
      ∑ u : degreeLT K d,∑ t : K,∑ π ∈ monicIrredFinsetK K r,
        axisTwoBlockOuter α s H D.val u.val t a Z *
          (∑ Q∈ axisTwoClass D u t b,axisTwoSignedQ ρ β tag s Q.val H D.val a Z π) /
          (Iq K r:ℂ) := by
  rw [←axisTwo_class_sum D]
  refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => ?_
  rw [←sum_div,←mul_sum,sum_comm]
  simp only [sum_div,mul_sum]
  refine sum_congr rfl fun Q hQ => ?_
  rw [axisTwo_signed_block_row ρ r α β tag s H a Z hQ,sum_div,mul_sum]
  simp only [mul_div_assoc]

set_option maxHeartbeats 4000000 in
abbrev AxisTwoBlockIndex (K : Type*) [Field K] (d a : ℕ) :=
  Σ b : ℕ, MonicDegK K b × MonicDegK K d × degreeLT K a × degreeLT K d × K × K[X]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
def axisTwoBlocks (K : Type*) [Field K] [Fintype K] (S : Finset ℕ) (d a r : ℕ) :
    Finset (AxisTwoBlockIndex K d a) :=
  S.sigma fun _ => univ ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ monicIrredFinsetK K r

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
def axisTwoBlockWeight (K : Type*) [Field K] [Fintype K] (e d a r b : ℕ) : ℝ :=
  (qK K:ℝ)^(e-2*b-d-1) / ((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))

set_option maxHeartbeats 4000000 in
private theorem axisTwo_geom (q : ℝ) (hq : 2 ≤ q) (t : ℕ) :
    (∑ b∈ range t,1/q^b) ≤ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ,←div_div]
    rw [←sum_div,pow_zero,div_one]
    have hp : 0 < q := by linarith
    have v := (div_le_one hp).mpr (ih.trans hq)
    linarith

set_option maxHeartbeats 4000000 in
theorem axisTwo_block_mass (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (S : Finset ℕ) (e d a r : ℕ) (hfit : ∀ b∈ S,2*b+d+1 ≤ e) (hr : 0 < r) :
    (∑ i∈ axisTwoBlocks K S d a r,axisTwoBlockWeight K e d a r i.1) =
      (∑ b∈ S,1/(qK K:ℝ)^b) ∧
      (∑ i∈ axisTwoBlocks K S d a r,axisTwoBlockWeight K e d a r i.1) ≤ 2 := by
  have q0 : 0 < (qK K:ℝ) := qK_cast_pos
  have I0 : 0 < (Iq K r:ℝ) := axisTwo_Iq_pos hr
  have H : (∑ i∈ axisTwoBlocks K S d a r,axisTwoBlockWeight K e d a r i.1) =
      ∑ b∈ S,1/(qK K:ℝ)^b := by
    rw [axisTwoBlocks,sum_sigma]
    apply sum_congr rfl
    intro b hB
    dsimp only
    rw [sum_const]
    simp only [card_product,card_univ,card_monicDegK,card_degreeLTK,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
    have cK : (Fintype.card K:ℝ)=(qK K:ℝ) := rfl
    rw [cK]
    change ((qK K:ℝ)^b*((qK K:ℝ)^d*((qK K:ℝ)^a*((qK K:ℝ)^d*((qK K:ℝ)*(Iq K r:ℝ))))))*
      axisTwoBlockWeight K e d a r b = _
    unfold axisTwoBlockWeight
    rw [←mul_div_assoc,div_eq_div_iff (by positivity) (by positivity),one_mul]
    have z := hfit b hB
    rw [show e+d+a=b+d+a+d+1+(e-2*b-d-1)+b by omega]
    simp only [pow_add,pow_one]
    ring
  refine ⟨H,H.trans_le ?_⟩
  have hsub : S ⊆ range (e+1) := fun b hb => mem_range.mpr (by have := hfit b hb;omega)
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (axisTwo_geom (qK K:ℝ) (qK_cast_ge_two (K:=K)) (e+1))

end
end SuperPolyChar2.Part64

end Part64AxisTwoBlocks

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoCauchy. See entry for licenses and changes.
section Part64AxisTwoCauchy
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J d e a r : ℕ}
noncomputable local instance localFinite54x12 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite54x13 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def axisTwoSignedW (ρ : Fin J → ℕ) (S : Finset ℕ) (d e a r : ℕ)
    (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X]) : ℂ :=
  (∑ b∈ S, ∑ s : MonicDegK K b, ∑ D : MonicDegK K d,
    ∑ Z : degreeLT K a, ∑ Q : MonicDegK K (e-2*b),
      axisTwoSignedRow ρ r α β tag s.val Q.val H D.val a Z.val)/(qK K:ℂ)^(e+d+a)

set_option maxHeartbeats 4000000 in
def axisTwoBlockedOuter (α : K[X]→ℂ) (H : K[X]) (i : AxisTwoBlockIndex K d a) : ℂ :=
  axisTwoBlockOuter α i.2.1.val H i.2.2.1.val i.2.2.2.2.1.val i.2.2.2.2.2.1 a
    i.2.2.2.1.val

set_option maxHeartbeats 4000000 in
def axisTwoBlockedInner (ρ : Fin J → ℕ) (e : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) (i : AxisTwoBlockIndex K d a) : ℂ :=
  let s := i.2.1.val
  let D := i.2.2.1
  let Z := i.2.2.2.1
  let u := i.2.2.2.2.1
  let c := i.2.2.2.2.2.1
  let π := i.2.2.2.2.2.2
  (∑ Q∈ axisTwoClass D u c (e-2*i.1),axisTwoSignedQ ρ β tag s Q.val H D.val a Z.val π) /
    (qK K:ℂ)^(e-2*i.1-d-1)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem axisTwo_scale (K : Type*) [Field K] [Fintype K]
    (x y : ℂ) (e d a r b : ℕ) :
    x*y/(Iq K r:ℂ)/(qK K:ℂ)^(e+d+a) =
      (axisTwoBlockWeight K e d a r b:ℂ)*x*(y/(qK K:ℂ)^(e-2*b-d-1)) := by
  have hq : (qK K:ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=K)).ne'
  have hqp := pow_ne_zero (e-2*b-d-1) hq
  unfold axisTwoBlockWeight
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_natCast]
  simp only [div_eq_mul_inv,mul_inv]
  apply Eq.trans _ (show (qK K:ℂ)^(e-2*b-d-1)*((qK K:ℂ)^(e-2*b-d-1))⁻¹*
      (x*y*(Iq K r:ℂ)⁻¹*((qK K:ℂ)^(e+d+a))⁻¹) = _ by ring)
  rw [mul_inv_cancel₀ hqp,one_mul]

set_option maxHeartbeats 4000000 in
theorem axisTwo_block_identity (ρ : Fin J → ℕ) (S : Finset ℕ) (d e a r : ℕ)
    (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X]) :
    axisTwoSignedW ρ S d e a r α β tag H =
      ∑ i∈ axisTwoBlocks K S d a r,
        (axisTwoBlockWeight K e d a r i.1:ℂ)*axisTwoBlockedOuter α H i*
          axisTwoBlockedInner ρ e β tag H i := by
  rw [axisTwoSignedW,axisTwoBlocks,sum_sigma,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun Z _ => ?_
  rw [axisTwo_signed_block_split,sum_div,sum_product]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun π _ => ?_
  exact axisTwo_scale K _ _ e d a r b

set_option maxHeartbeats 4000000 in
private theorem axisTwo_cs {ι : Type*} (S : Finset ι) (w : ι→ℝ)
    (f g : ι→ℂ) (hw : ∀ i∈ S,0 ≤ w i) {B : ℝ}
    (hf : ∀ i∈ S,‖f i‖ ≤ B) (hm : (∑ i∈ S,w i) ≤ 2) :
    ‖∑ i∈ S,(w i:ℂ)*f i*g i‖^2 ≤ 2*B^2*∑ i∈ S,w i*‖g i‖^2 := by
  have hcs : (∑ i∈ S,‖(w i:ℂ)*f i*g i‖)^2 ≤
      (∑ i∈ S,w i*‖f i‖^2)*∑ i∈ S,w i*‖g i‖^2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
    intro i hi
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi)]
    exact le_of_eq (by ring)
  have ha : (∑ i∈ S,w i*‖f i‖^2) ≤ 2*B^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hf i hi) 2) (hw i hi)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_right ha
      (sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)))))

set_option maxHeartbeats 4000000 in
def axisTwoBlockDiag (ρ : Fin J → ℕ) (e : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) (i : AxisTwoBlockIndex K d a) : ℝ :=
  let s := i.2.1.val
  let D := i.2.2.1
  let Z := i.2.2.2.1
  let u := i.2.2.2.2.1
  let c := i.2.2.2.2.2.1
  let π := i.2.2.2.2.2.2
  (∑ Q∈ axisTwoClass D u c (e-2*i.1), ‖axisTwoSignedQ ρ β tag s Q.val H D.val a Z.val π‖^2) /
    ((qK K:ℝ)^(e-2*i.1-d-1))^2

set_option maxHeartbeats 4000000 in
def axisTwoBlockCross (ρ : Fin J → ℕ) (e : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) (i : AxisTwoBlockIndex K d a) : ℝ :=
  let s := i.2.1.val
  let D := i.2.2.1
  let Z := i.2.2.2.1
  let u := i.2.2.2.2.1
  let c := i.2.2.2.2.2.1
  let π := i.2.2.2.2.2.2
  let C := axisTwoClass D u c (e-2*i.1)
  let f := fun Q : MonicDegK K (e-2*i.1) => axisTwoSignedQ ρ β tag s Q.val H D.val a Z.val π
  (∑ Q∈ C,∑ Q'∈ C.erase Q,(f Q*star (f Q')).re)/((qK K:ℝ)^(e-2*i.1-d-1))^2

set_option maxHeartbeats 4000000 in
private theorem axisTwo_norm_split {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι→ℂ) :
    ‖∑ i∈ S,f i‖^2 = (∑ i∈ S,‖f i‖^2)+∑ i∈ S,∑ j∈ S.erase i,(f i*star (f j)).re := by
  have hn (z : ℂ) : ‖z‖^2=(z*star z).re := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  rw [hn,star_sum,sum_mul_sum,Complex.re_sum,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [Complex.re_sum,←sum_erase_add S _ hi,hn,add_comm]

set_option maxHeartbeats 4000000 in
theorem axisTwo_block_inner_sq (ρ : Fin J → ℕ) (e : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) (i : AxisTwoBlockIndex K d a) :
    ‖axisTwoBlockedInner ρ e β tag H i‖^2 =
      axisTwoBlockDiag ρ e β tag H i+axisTwoBlockCross ρ e β tag H i := by
  unfold axisTwoBlockedInner axisTwoBlockDiag axisTwoBlockCross
  dsimp only
  rw [norm_div,norm_pow,Complex.norm_natCast,div_pow,axisTwo_norm_split,add_div]

set_option maxHeartbeats 4000000 in
def axisTwoDiagonal (ρ : Fin J → ℕ) (S : Finset ℕ) (e d a r : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) : ℝ :=
  ∑ i∈ axisTwoBlocks K S d a r,
    axisTwoBlockWeight K e d a r i.1*axisTwoBlockDiag ρ e β tag H i

set_option maxHeartbeats 4000000 in
def axisTwoOffDiagonal (ρ : Fin J → ℕ) (S : Finset ℕ) (e d a r : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) : ℝ :=
  ∑ i∈ axisTwoBlocks K S d a r,
    axisTwoBlockWeight K e d a r i.1*axisTwoBlockCross ρ e β tag H i

set_option maxHeartbeats 4000000 in
theorem axisTwo_block_cauchy_split (ρ : Fin J → ℕ) (S : Finset ℕ) (d e a r : ℕ)
    (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X])
    (ht : ∀ b∈ S,2*b+d+1 ≤ e) (hr : 0 < r)
    {B : ℝ} (hb : 0 ≤ B) (hα : ∀ P : K[X],‖α P‖ ≤ B) :
    ‖axisTwoSignedW ρ S d e a r α β tag H‖^2 ≤
      2*B^2*(axisTwoDiagonal ρ S e d a r β tag H+axisTwoOffDiagonal ρ S e d a r β tag H) := by
  rw [axisTwo_block_identity]
  have cap (i : AxisTwoBlockIndex K d a) : ‖axisTwoBlockedOuter α H i‖ ≤ B := by
    unfold axisTwoBlockedOuter axisTwoBlockOuter
    dsimp only
    split
    · exact hα _
    · rw [norm_zero]
      exact hb
  have ht' := axisTwo_cs (axisTwoBlocks K S d a r)
    (fun i => axisTwoBlockWeight K e d a r i.1) (axisTwoBlockedOuter α H)
    (axisTwoBlockedInner ρ e β tag H) (fun _ _ => by unfold axisTwoBlockWeight; positivity)
    (fun i _ => cap i)
    (axisTwo_block_mass K S e d a r ht hr).2
  refine ht'.trans_eq ?_
  simp only [axisTwo_block_inner_sq,mul_add,sum_add_distrib,axisTwoDiagonal,axisTwoOffDiagonal]

end
end SuperPolyChar2.Part64

end Part64AxisTwoCauchy

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoPay. See entry for licenses and changes.
section Part64AxisTwoPay
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part32a SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
noncomputable local instance localFinite54x14 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite54x15 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
private theorem axisTwo_pay_sq {N B p : ℕ} {T X : ℝ} (hN : 4 ≤ N) (Z W : ℂ)
    (err : ‖Z-W‖*(N:ℝ)^(B+1) ≤ 1)
    (hW : ‖W‖^2 ≤ 2*((N:ℝ)^p)^2*(T+X))
    (hT : T ≤ 1/(N:ℝ)^(2*(B+p)+2)) (hX : X ≤ 1/(N:ℝ)^(2*(B+p)+2)) :
    ‖Z‖*(N:ℝ)^B ≤ 1 := by
  have h4 : (4:ℝ) ≤ N := by exact_mod_cast hN
  have n0 : 0 < (N:ℝ) := by linarith
  have e : ‖Z-W‖*(N:ℝ)^B ≤ 1/N := by
    apply (le_div_iff₀ n0).mpr
    rwa [mul_assoc,←pow_succ]
  have pN : (N:ℝ)^(2*(B+p)) = ((N:ℝ)^B)^2*((N:ℝ)^p)^2 := by
    rw [Nat.mul_comm 2,pow_mul,pow_add,mul_pow]
  have d : (N:ℝ)^(2*(B+p))*(T+X) ≤ 2/(N:ℝ)^2 := by
    have e' : T+X ≤ 2/(N:ℝ)^(2*(B+p)+2) := by
      rw [show (2:ℝ)=1+1 by norm_num,add_div]
      exact add_le_add hT hX
    refine (mul_le_mul_of_nonneg_left e' (by positivity)).trans_eq ?_
    rw [pow_add]
    field_simp
  have hWs : (‖W‖*(N:ℝ)^B)^2 ≤ (2/N)^2 := by
    calc
      _ = ‖W‖^2*((N:ℝ)^B)^2 := mul_pow ..
      _ ≤ (2*((N:ℝ)^p)^2*(T+X))*((N:ℝ)^B)^2 := mul_le_mul_of_nonneg_right hW (sq_nonneg _)
      _ = 2*((N:ℝ)^(2*(B+p))*(T+X)) := by rw [pN];ring
      _ ≤ 2*(2/(N:ℝ)^2) := mul_le_mul_of_nonneg_left d (by norm_num)
      _ = (2/N)^2 := by field_simp
  have w : ‖W‖*(N:ℝ)^B ≤ 2/N := le_of_sq_le_sq hWs (by positivity)
  calc
    ‖Z‖*(N:ℝ)^B ≤ (‖Z-W‖+‖W‖)*(N:ℝ)^B :=
      mul_le_mul_of_nonneg_right (by simpa using norm_add_le (Z-W) W) (by positivity)
    _ ≤ 1/N+2/N := by rw [add_mul];exact add_le_add e w
    _ ≤ 1 := by rw [←add_div];exact (div_le_one n0).mpr (by linarith)

set_option maxHeartbeats 4000000 in
theorem axisTwo_real_complete_of_bounds (ρ : Fin J → ℕ) (S : Finset ℕ) (r d e a N p B : ℕ)
    (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X])
    (hN : 4 ≤ N) (hS : ∀ b∈ S,2*b+d+1 ≤ e) (hr : 0 < r)
    (err : ‖axisTwoSourceSum (N+1) H d e α β tag/(qK K:ℂ)^N-
      axisTwoSignedW ρ S d e a r (compactAxisAlphaClip N p α) β tag H‖*(N:ℝ)^(B+1) ≤ 1)
    (dia : axisTwoDiagonal ρ S e d a r β tag H ≤ 1/(N:ℝ)^(2*(B+p)+2))
    (cross : axisTwoOffDiagonal ρ S e d a r β tag H ≤ 1/(N:ℝ)^(2*(B+p)+2)) :
    ‖axisTwoSourceSum (N+1) H d e α β tag/(qK K:ℂ)^N‖*(N:ℝ)^B ≤ 1 := by
  refine axisTwo_pay_sq hN _ _ err ?_ dia cross
  exact axisTwo_block_cauchy_split ρ S d e a r (compactAxisAlphaClip N p α) β tag H hS hr
    (pow_nonneg (Nat.cast_nonneg _) _) (fun P => (compact_axis_clip_norm N p α P).2)

set_option maxHeartbeats 4000000 in
theorem axisTwo_diag_power_absorb (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (C : ℝ) (J B : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      C*(N:ℝ)^J / (qK K:ℝ)^((Nat.clog 2 N)^2-1) ≤ 1/(N:ℝ)^B := by
  obtain ⟨c,hc'⟩ := exists_nat_ge C
  let U := c+J+B+2
  filter_upwards [eventually_ge_atTop (2^U : ℕ)] with N hN
  let u := Nat.clog 2 N
  have uU : U ≤ u := (Nat.le_log_of_pow_le (by decide : 1<2) hN).trans (Nat.log_le_clog _ _)
  have que : 2 ≤ qK K := Fintype.one_lt_card
  have bPow : N ≤ qK K^u := (Nat.le_pow_clog (by decide : 1<2) N).trans
    (Nat.pow_le_pow_left que _)
  have u0 : 1 ≤ u := by unfold U at uU;omega
  have qf : 0 < (qK K:ℝ) := qK_cast_pos
  have Nq : 0 < (N:ℝ) := by exact_mod_cast ((pow_pos (by decide : 0 < (2:ℕ)) U).trans_le hN)
  have cu : c ≤ qK K^u := by
    have H : u ≤ 2^u := le_of_lt Nat.lt_two_pow_self
    exact (show c ≤ u by unfold U at uU;omega).trans (H.trans (Nat.pow_le_pow_left que _))
  have hr : (J+B+1)*u ≤ u^2-1 := by
    have D : J+B+2 ≤ u := by unfold U at uU;omega
    have H : (J+B+2)*u ≤ u*u := Nat.mul_le_mul_right _ D
    rw [sq]
    rw [show J+B+2=J+B+1+1 by omega,add_mul,one_mul] at H
    omega
  have G : (qK K:ℝ)^u*((qK K:ℝ)^u)^(J+B) ≤ (qK K:ℝ)^(u^2-1) := by
    rw [←pow_mul,←pow_add]

    have hh : u+u*(J+B) ≤ u^2-1 := by
      rwa [show u+u*(J+B)=(J+B+1)*u by ring]
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ qK K by omega)) hh
  rw [div_le_div_iff₀ (pow_pos qf _) (pow_pos Nq _),one_mul, mul_assoc,←pow_add]
  exact (mul_le_mul (hc'.trans (by exact_mod_cast cu))
    (pow_le_pow_left₀ Nq.le (by exact_mod_cast bPow) _) (by positivity) (by positivity)).trans G

end
end SuperPolyChar2.Part64

end Part64AxisTwoPay

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoDiagonal. See entry for licenses and changes.
section Part64AxisTwoDiagonal
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J d e a r : ℕ}
noncomputable local instance localFinite54x16 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite54x17 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
def axisTwoDiagSum (ρ : Fin J → ℕ) (S : Finset ℕ) (e d a : ℕ)
    (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H π : K[X]) : ℝ :=
  ∑ b∈ S,∑ s : MonicDegK K b,∑ D : MonicDegK K d,∑ Z : degreeLT K a,
    ∑ Q : MonicDegK K (e-2*b),‖axisTwoSignedQ ρ β tag s.val Q.val H D.val a Z.val π‖^2

set_option maxHeartbeats 4000000 in
private theorem axisTwo_diag_scale (e d a r b : ℕ) (z : ℝ) :
    axisTwoBlockWeight K e d a r b*(z/((qK K:ℝ)^(e-2*b-d-1))^2) =
      (z/((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ)))*(1/(qK K:ℝ)^(e-2*b-d-1)) := by
  have q0 : (0:ℝ) < qK K := qK_cast_pos
  unfold axisTwoBlockWeight
  rw [div_mul_div_comm,sq,show ∀ x y : ℝ,x*(y*y)=y*(x*y) by intros;ring]
  rw [mul_div_mul_left _ _ (pow_pos q0 _).ne',div_mul_div_comm,mul_one]

set_option maxHeartbeats 4000000 in
theorem axisTwo_diagonal_reindex (ρ : Fin J → ℕ) (S : Finset ℕ) (e d a r L : ℕ)
    (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X])
    (hl : ∀ b∈ S,L ≤ e-2*b-d-1) (hr : 0 < r) {C : ℝ}
    (hc : ∀ π∈ monicIrredFinsetK K r,
      axisTwoDiagSum ρ S e d a β tag H π/(qK K:ℝ)^(e+d+a) ≤ C) :
    axisTwoDiagonal ρ S e d a r β tag H ≤ C/(qK K:ℝ)^L := by
  have hq : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  have I0 : 0 < (Iq K r:ℝ) := axisTwo_Iq_pos hr
  have s0 : (0:ℝ) < (qK K:ℝ)^L := by positivity
  have mass : (∑ π∈ monicIrredFinsetK K r,
      axisTwoDiagSum ρ S e d a β tag H π/((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))) ≤ C := by
    simp only [←div_div,←sum_div]
    rw [sum_div]
    refine (div_le_iff₀ I0).mpr ?_
    refine (sum_le_sum hc).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    rfl
  refine le_trans ?_ (div_le_div_of_nonneg_right mass s0.le)
  rw [axisTwoDiagonal,axisTwoBlocks,sum_sigma]
  simp only [axisTwoDiagSum,sum_div]
  rw [sum_comm (s:=monicIrredFinsetK K r)]
  refine sum_le_sum fun b hb => ?_
  simp only [sum_product]
  rw [sum_comm (s:=monicIrredFinsetK K r)]
  refine sum_le_sum fun s _ => ?_
  rw [sum_comm (s:=monicIrredFinsetK K r)]
  refine sum_le_sum fun D _ => ?_
  rw [sum_comm (s:=monicIrredFinsetK K r)]
  refine sum_le_sum fun Z _ => ?_
  let f := fun (Q : MonicDegK K (e-2*b)) (π : K[X]) =>
    ‖axisTwoSignedQ ρ β tag s.val Q.val H D.val a Z.val π‖^2/
      ((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))/(qK K:ℝ)^L
  change _ ≤ ∑ π∈ monicIrredFinsetK K r,∑ Q,f Q π
  have rf : (∑ π∈ monicIrredFinsetK K r,∑ Q,f Q π) =
      ∑ Q,∑ π∈ monicIrredFinsetK K r,f Q π := sum_comm
  rw [rf,←axisTwo_class_sum D]
  refine sum_le_sum fun u _ => sum_le_sum fun c _ => ?_
  have rc : (∑ Q∈ axisTwoClass D u c (e-2*b),∑ π∈ monicIrredFinsetK K r,f Q π) =
      ∑ π∈ monicIrredFinsetK K r,∑ Q∈ axisTwoClass D u c (e-2*b),f Q π := sum_comm
  rw [rc]
  refine sum_le_sum fun π _ => ?_
  unfold axisTwoBlockDiag
  dsimp only
  rw [axisTwo_diag_scale]
  simp only [sum_div,sum_mul]
  refine sum_le_sum fun Q _ => ?_
  unfold f
  rw [←div_eq_mul_one_div]
  exact div_le_div_of_nonneg_left (by positivity) s0 (pow_le_pow_right₀ hq (hl b hb))

end
end SuperPolyChar2.Part64

end Part64AxisTwoDiagonal

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseOneCoeff. See entry for licenses and changes.
section Part63S86CaseOneCoeff
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def tagHead (K : Type*) [Field K] [Fintype K] (x : ℝ) : ℕ :=
  qK K+99+202*(primeBand K 1 (5*⌈x⌉₊)).card

set_option maxHeartbeats 4000000 in
def tagBudget (K : Type*) [Field K] [Fintype K] (x : ℝ) (n : ℕ) : ℝ :=
  (qK K:ℝ)^(tagHead K x + ⌈(n:ℝ)/x⌉₊/2)

set_option maxHeartbeats 4000000 in
theorem tag_card {n z : ℕ} {T : Finset K[X]} (ht : T ∈ tags K n z)
    {x : ℝ} (hx : 0 < x) :
    202*T.card ≤ 202*(primeBand K 1 (5*⌈x⌉₊)).card + ⌈(n:ℝ)/x⌉₊/2 := by
  let k := ⌈x⌉₊
  let c := ⌈(n:ℝ)/x⌉₊
  let L := primeBand K 1 (5*k)
  have hk : 0 < k := Nat.ceil_pos.mpr hx
  have hn : n ≤ k*c := by
    have hn' : (n:ℝ) ≤ (k:ℝ)*c := by
      exact (div_le_iff₀' hx).mp (Nat.le_ceil ((n:ℝ)/x)) |>.trans
        (mul_le_mul_of_nonneg_right (Nat.le_ceil x) (by positivity))
    exact_mod_cast hn'
  have hd : (5*k)*T.card ≤ (5*k)*L.card + n/100 := by
    have hh (P : K[X]) (hp : P ∈ T) :
        5*k ≤ (if P ∈ L then 5*k else 0) + P.natDegree := by
      split
      · omega
      · next h =>
        obtain ⟨hm,hi,hl,_⟩ := band_spec (mem_powerset.mp (mem_filter.mp ht).1 hp)
        by_contra! h'
        exact h (mem_biUnion.mpr ⟨P.natDegree,mem_Icc.mpr ⟨by omega,by omega⟩,
          mem_monicIrredFinsetK_iff.mpr ⟨hm,hi,rfl⟩⟩)
    have he := sum_le_sum hh
    rw [sum_const,smul_eq_mul,mul_comm T.card,sum_add_distrib,←sum_filter,
      sum_const,smul_eq_mul,mul_comm (T.filter fun P => P∈ L).card] at he
    exact he.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card
      (fun _ h => (mem_filter.mp h).2))) (mem_filter.mp ht).2)
  have hh : T.card ≤ L.card+c/500 := by
    have he : 500*k*T.card ≤ 500*k*L.card + k*c := by
      rw [show 500*k = 100*(5*k) by ring,mul_assoc 100 (5*k) T.card,mul_assoc 100 (5*k) L.card]
      apply (Nat.mul_le_mul_left 100 hd).trans
      rw [Nat.mul_add]
      exact Nat.add_le_add_left ((Nat.mul_div_le n 100).trans hn) _
    have h' : 500*T.card ≤ 500*L.card + c :=
      Nat.le_of_mul_le_mul_left
        (by nlinarith only [he]) hk
    omega
  change 202*T.card ≤ 202*L.card + c/2
  omega

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem coeff_budget {n z : ℕ} {D M : K[X]} {u : K[X] → ℝ}
    (hm : M ∈ moduli D n z u) (hu : ∀ P,0 ≤ u P) {x : ℝ} (hx : 0 < x) :
    |upperCoeff D z u M| ≤ tagBudget K x n := by
  obtain ⟨⟨T,S⟩,hp,rfl⟩ := mem_image.mp hm
  have ht := (mem_filter.mp (mem_product.mp hp).1).1
  have h : 2 ≤ (qK K:ℝ) := qK_cast_ge_two
  rw [coeff_tag hp,abs_mul,abs_of_nonneg (tagWeight_nonneg T)]
  apply (mul_le_of_le_one_right (tagWeight_nonneg T) (lowCoeff_abs D z hu S)).trans
  rw [tagWeight, ← pow_mul, ← pow_add]
  apply (pow_le_pow_left₀ (by norm_num) h _).trans
  exact pow_le_pow_right₀ (by linarith) (by unfold tagHead; have := tag_card (T:=T) ht hx; omega)

end
end SuperPolyChar2.Part63.S86.CaseOne

end Part63S86CaseOneCoeff

