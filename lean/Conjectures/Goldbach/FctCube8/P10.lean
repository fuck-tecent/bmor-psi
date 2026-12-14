import Conjectures.Goldbach.FctCube8.P09
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Conjectures.Goldbach.FctCube8.P08
import Mathlib.Data.Fin.VecNotation
import Conjectures.Goldbach.FctCube8.P07
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.FctCube8.P05

/- C31Cal9 -/
section Bundled_C31Cal9

namespace FctCube8.C31.Test

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def k9 : Z := ⟨485,0⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def J90 : Site :=
  ⟨⟨268,0⟩,⟨301,0⟩,⟨304,0⟩,⟨363,0⟩,
   (⟨277,0⟩,⟨392,0⟩),
   (⟨953,0⟩,⟨603,0⟩),
   (⟨805,0⟩,⟨661,0⟩),
   (⟨604,0⟩,⟨926,0⟩),
   (⟨114,0⟩,⟨688,0⟩),
   ⟨954,0⟩,⟨804,0⟩,⟨311,0⟩,⟨512,0⟩,
   ⟨8,0⟩,⟨1,0⟩,⟨10,0⟩,⟨10,0⟩,⟨9,0⟩,⟨22,0⟩⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def L90 : Steps :=
  ⟨[⟨450,0⟩,⟨187,0⟩,⟨300,0⟩,⟨362,0⟩,⟨621,0⟩,⟨78,0⟩],
   [⟨750,0⟩,⟨781,0⟩],
   [⟨336,0⟩,⟨371,0⟩,⟨331,0⟩,⟨486,0⟩,⟨836,0⟩,⟨274,0⟩],
   [⟨83,0⟩,⟨852,0⟩,⟨301,0⟩,⟨630,0⟩,⟨787,0⟩,⟨623,0⟩,⟨783,0⟩,⟨442,0⟩,⟨158,0⟩,⟨260,0⟩,⟨320,0⟩,⟨53,0⟩,⟨170,0⟩,⟨331,0⟩]⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem check90 : J90.checked k9 L90 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def J91 : Site :=
  ⟨⟨283,0⟩,⟨0,528⟩,⟨643,89⟩,⟨427,777⟩,
   (⟨409,457⟩,⟨91,814⟩),
   (⟨156,195⟩,⟨492,286⟩),
   (⟨564,421⟩,⟨554,91⟩),
   (⟨137,650⟩,⟨707,142⟩),
   (⟨364,197⟩,⟨360,217⟩),
   ⟨106,795⟩,⟨862,188⟩,⟨851,421⟩,⟨399,369⟩,
   ⟨12,0⟩,⟨23,18⟩,⟨1,6⟩,⟨28,20⟩,⟨11,21⟩,⟨19,12⟩⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def L91 : Steps :=
  ⟨[⟨509,767⟩,⟨105,624⟩,⟨350,312⟩,⟨756,114⟩,⟨318,63⟩,⟨728,444⟩,⟨933,514⟩,⟨511,785⟩,⟨256,187⟩,⟨756,734⟩,⟨412,839⟩,⟨570,128⟩,⟨44,581⟩],
   [⟨41,228⟩,⟨303,837⟩,⟨585,897⟩,⟨91,537⟩,⟨565,709⟩,⟨347,31⟩,⟨269,817⟩,⟨254,899⟩,⟨782,957⟩,⟨463,506⟩,⟨368,215⟩,⟨24,155⟩,⟨785,662⟩],
   [⟨726,285⟩,⟨926,186⟩,⟨262,867⟩,⟨895,597⟩,⟨690,179⟩,⟨238,156⟩,⟨156,614⟩,⟨260,332⟩,⟨246,94⟩,⟨668,440⟩,⟨487,399⟩,⟨776,74⟩,⟨150,823⟩,⟨881,640⟩,⟨292,795⟩,⟨491,668⟩,⟨94,942⟩,⟨22,647⟩,⟨885,843⟩,⟨339,311⟩,⟨291,456⟩,⟨373,56⟩,⟨362,1⟩,⟨721,892⟩,⟨275,628⟩,⟨138,154⟩,⟨492,248⟩,⟨478,378⟩],
   [⟨276,432⟩,⟨102,422⟩,⟨241,648⟩,⟨671,328⟩,⟨919,687⟩,⟨779,510⟩,⟨579,443⟩,⟨35,944⟩,⟨175,160⟩,⟨361,173⟩,⟨923,772⟩,⟨350,484⟩,⟨400,463⟩]⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem check91 : J91.checked k9 L91 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def J92 : Site :=
  ⟨⟨410,0⟩,⟨0,473⟩,⟨400,18⟩,⟨669,264⟩,
   (⟨129,880⟩,⟨465,531⟩),
   (⟨381,754⟩,⟨633,904⟩),
   (⟨904,442⟩,⟨64,426⟩),
   (⟨565,778⟩,⟨217,211⟩),
   (⟨539,709⟩,⟨9,603⟩),
   ⟨526,591⟩,⟨640,61⟩,⟨353,118⟩,⟨838,812⟩,
   ⟨22,11⟩,⟨29,22⟩,⟨22,17⟩,⟨5,21⟩,⟨21,9⟩,⟨18,2⟩⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def L92 : Steps :=
  ⟨[⟨751,291⟩,⟨688,830⟩,⟨456,807⟩,⟨940,636⟩,⟨533,884⟩,⟨767,510⟩,⟨382,228⟩,⟨364,107⟩,⟨223,450⟩,⟨537,450⟩,⟨580,869⟩,⟨533,396⟩,⟨534,880⟩],
   [⟨190,754⟩,⟨797,51⟩,⟨931,517⟩,⟨960,43⟩,⟨711,525⟩,⟨671,257⟩,⟨74,782⟩,⟨330,536⟩,⟨184,184⟩,⟨247,136⟩,⟨528,269⟩,⟨425,299⟩,⟨438,723⟩],
   [⟨903,76⟩,⟨850,941⟩,⟨67,643⟩,⟨192,610⟩,⟨799,933⟩,⟨229,535⟩,⟨559,501⟩,⟨623,67⟩,⟨445,552⟩,⟨337,883⟩,⟨686,17⟩,⟨150,307⟩,⟨514,688⟩,⟨720,853⟩,⟨751,729⟩,⟨793,130⟩,⟨88,90⟩,⟨4,141⟩,⟨58,635⟩,⟨879,335⟩,⟨871,222⟩,⟨1,594⟩,⟨260,752⟩,⟨117,375⟩,⟨223,362⟩,⟨594,891⟩,⟨726,259⟩,⟨159,200⟩],
   [⟨318,320⟩,⟨539,54⟩,⟨361,424⟩,⟨137,356⟩,⟨86,93⟩,⟨692,812⟩,⟨329,111⟩,⟨351,99⟩,⟨241,124⟩,⟨75,821⟩,⟨795,548⟩,⟨322,612⟩,⟨194,382⟩]⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem check92 : J92.checked k9 L92 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def J93 : Site :=
  ⟨⟨410,0⟩,⟨0,488⟩,⟨561,18⟩,⟨636,57⟩,
   (⟨189,33⟩,⟨458,152⟩),
   (⟨249,36⟩,⟨452,703⟩),
   (⟨875,856⟩,⟨606,99⟩),
   (⟨395,116⟩,⟨299,765⟩),
   (⟨623,788⟩,⟨653,61⟩),
   ⟨374,122⟩,⟨348,151⟩,⟨900,386⟩,⟨282,678⟩,
   ⟨22,23⟩,⟨9,6⟩,⟨25,20⟩,⟨0,5⟩,⟨22,21⟩,⟨13,3⟩⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def L93 : Steps :=
  ⟨[⟨724,742⟩,⟨483,690⟩,⟨323,525⟩,⟨690,881⟩,⟨307,566⟩,⟨158,273⟩,⟨123,113⟩,⟨521,697⟩,⟨461,223⟩,⟨678,585⟩,⟨755,606⟩,⟨140,290⟩,⟨197,57⟩,⟨776,34⟩,⟨652,623⟩,⟨11,429⟩,⟨915,662⟩,⟨569,234⟩,⟨275,678⟩,⟨27,409⟩,⟨769,77⟩,⟨960,423⟩,⟨375,180⟩,⟨431,70⟩,⟨845,571⟩,⟨478,339⟩,⟨18,721⟩,⟨445,215⟩],
   [⟨883,378⟩,⟨102,243⟩,⟨781,600⟩,⟨764,681⟩,⟨522,950⟩,⟨339,735⟩,⟨263,943⟩,⟨394,533⟩,⟨176,720⟩,⟨696,247⟩,⟨566,873⟩,⟨267,58⟩,⟨854,872⟩,⟨721,446⟩,⟨411,384⟩,⟨823,810⟩,⟨298,864⟩,⟨256,5⟩,⟨510,712⟩,⟨207,131⟩,⟨270,471⟩,⟨139,819⟩,⟨463,332⟩,⟨243,268⟩,⟨857,774⟩,⟨626,538⟩,⟨288,801⟩,⟨604,316⟩],
   [⟨957,833⟩,⟨875,616⟩,⟨707,946⟩,⟨791,159⟩,⟨503,216⟩,⟨890,885⟩,⟨21,137⟩,⟨29,87⟩,⟨7,488⟩,⟨146,456⟩,⟨192,859⟩,⟨467,379⟩,⟨771,460⟩,⟨21,290⟩,⟨703,755⟩,⟨523,677⟩,⟨808,844⟩,⟨285,828⟩,⟨363,518⟩,⟨379,457⟩,⟨928,366⟩,⟨486,416⟩,⟨363,234⟩,⟨69,681⟩,⟨822,872⟩,⟨862,140⟩,⟨534,895⟩,⟨523,833⟩],
   [⟨551,843⟩,⟨925,319⟩,⟨515,883⟩,⟨219,55⟩,⟨848,426⟩,⟨934,892⟩,⟨36,481⟩,⟨903,303⟩,⟨910,736⟩,⟨33,644⟩,⟨484,821⟩,⟨181,784⟩,⟨334,874⟩]⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem check93 : J93.checked k9 L93 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def J94 : Site :=
  ⟨⟨283,0⟩,⟨0,433⟩,⟨318,89⟩,⟨96,380⟩,
   (⟨261,546⟩,⟨27,244⟩),
   (⟨217,278⟩,⟨219,204⟩),
   (⟨0,254⟩,⟨664,690⟩),
   (⟨823,97⟩,⟨353,3⟩),
   (⟨782,800⟩,⟨843,856⟩),
   ⟨787,488⟩,⟨802,579⟩,⟨720,276⟩,⟨785,922⟩,
   ⟨7,8⟩,⟨21,22⟩,⟨16,24⟩,⟨24,12⟩,⟨2,14⟩,⟨11,26⟩⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def L94 : Steps :=
  ⟨[⟨855,600⟩,⟨321,447⟩,⟨270,235⟩,⟨346,938⟩,⟨320,710⟩,⟨954,550⟩,⟨412,293⟩,⟨927,880⟩,⟨687,665⟩,⟨868,663⟩,⟨683,549⟩,⟨189,316⟩,⟨363,257⟩,⟨171,334⟩,⟨16,892⟩,⟨704,784⟩,⟨437,37⟩,⟨1,549⟩,⟨682,508⟩,⟨408,851⟩,⟨152,198⟩,⟨195,572⟩,⟨551,798⟩,⟨816,462⟩,⟨98,411⟩,⟨890,328⟩,⟨104,850⟩,⟨111,259⟩],
   [⟨441,621⟩,⟨275,251⟩,⟨218,776⟩,⟨760,336⟩,⟨707,195⟩,⟨97,215⟩,⟨59,560⟩,⟨893,879⟩,⟨222,632⟩,⟨336,443⟩,⟨221,659⟩,⟨5,314⟩,⟨598,666⟩,⟨101,813⟩,⟨690,410⟩,⟨102,170⟩,⟨67,438⟩,⟨345,132⟩,⟨708,939⟩,⟨501,322⟩,⟨304,166⟩,⟨679,746⟩,⟨314,587⟩,⟨335,505⟩,⟨946,181⟩,⟨435,94⟩,⟨771,654⟩,⟨38,590⟩],
   [⟨257,47⟩,⟨688,847⟩,⟨206,852⟩,⟨183,735⟩,⟨20,299⟩,⟨956,28⟩,⟨869,378⟩,⟨144,595⟩,⟨263,357⟩,⟨537,312⟩,⟨325,263⟩,⟨890,902⟩,⟨75,367⟩,⟨517,672⟩,⟨145,579⟩,⟨230,429⟩,⟨177,251⟩,⟨108,635⟩,⟨599,157⟩,⟨15,171⟩,⟨640,781⟩,⟨1,564⟩,⟨894,400⟩,⟨51,361⟩,⟨493,642⟩,⟨795,108⟩,⟨409,940⟩,⟨350,295⟩],
   [⟨542,525⟩,⟨553,679⟩,⟨635,122⟩]⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem check94 : J94.checked k9 L94 = true := by decide +kernel

end FctCube8.C31.Test

end Bundled_C31Cal9

/- C31Link -/
section Bundled_C31Link

namespace FctCube8.C31.Test

def z24 : Z := ⟨921,0⟩

theorem z24_inv : (24:Z)*z24=1 := by decide +kernel

variable {K O L : Type} [Field K] [CommRing O] [Field L] [CharZero L] [CharZero K]

theorem linked_of (R : Residue O L Z E) (hred : R.red=Q3.red)
    (m : Coordinates Form) (b t w : K) (J : Site) (κ : Z) (hs : Steps)
    (hchecked : J.checked κ hs=true)
    (hsite : (evaluate m J.b J.t J.w z24).atSite J κ)
    (f : K →+* L) (B T W : O)
    (hb : f b=R.ι B) (ht : f t=R.ι T) (hw : f w=R.ι W)
    (hB : R.τ B=J.b) (hT : R.τ T=J.t) (hW : R.τ W=J.w) :
    Coordinates.Linked R (evaluate m b t w (1/24)) J := by
  have h24 : R.ρ 24≠0 := by
    rw [R.compat,map_ofNat,hred]
    decide +kernel
  obtain ⟨z,hz⟩ := (R.unit h24).exists_right_inv
  have hz' : R.ι z=f (1/24) := by
    rw [map_div₀,map_ofNat,map_one]
    apply (eq_div_iff (by norm_num : (24:L)≠0)).mpr
    simpa [map_ofNat,mul_comm] using congrArg R.ι hz
  have hz'' : R.τ z=z24 := by
    apply (IsUnit.map R.τ (R.unit h24)).mul_left_cancel
    rw [←map_mul,hz,map_one,map_ofNat,z24_inv]
  refine ⟨evaluate m B T W z,f,κ,hs,?_,?_,hchecked⟩
  · rw [map_evaluate,map_evaluate,hb,ht,hw,hz']
  · rw [map_evaluate,hB,hT,hW,hz'']
    exact hsite

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem at70 : (family7 J70.b J70.t J70.w z24).atSite J70 k7 := by
  unfold Coordinates.atSite
  decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem at71 : (family7 J71.b J71.t J71.w z24).atSite J71 k7 := by
  unfold Coordinates.atSite
  decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem at72 : (family7 J72.b J72.t J72.w z24).atSite J72 k7 := by
  unfold Coordinates.atSite
  decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem at73 : (family7 J73.b J73.t J73.w z24).atSite J73 k7 := by
  unfold Coordinates.atSite
  decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem at74 : (family7 J74.b J74.t J74.w z24).atSite J74 k7 := by
  unfold Coordinates.atSite
  decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem at90 : (family9 J90.b J90.t J90.w z24).atSite J90 k9 := by
  unfold Coordinates.atSite
  decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem at91 : (family9 J91.b J91.t J91.w z24).atSite J91 k9 := by
  unfold Coordinates.atSite
  decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem at92 : (family9 J92.b J92.t J92.w z24).atSite J92 k9 := by
  unfold Coordinates.atSite
  decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem at93 : (family9 J93.b J93.t J93.w z24).atSite J93 k9 := by
  unfold Coordinates.atSite
  decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem at94 : (family9 J94.b J94.t J94.w z24).atSite J94 k9 := by
  unfold Coordinates.atSite
  decide +kernel
end FctCube8.C31.Test

end Bundled_C31Link

/- K12Cubic -/
section Bundled_K12Cubic

open Polynomial NumberField Module
namespace FctCube8.K12

noncomputable def PZ : ℤ[X] := X^3-C 2
noncomputable def PQ : ℚ[X] := X^3-C 2

theorem irr_PZ : Irreducible PZ := by
  have hm : PZ.Monic := monic_X_pow_sub_C _ (by decide)
  have hd : PZ.natDegree=3 := natDegree_X_pow_sub_C _
  have h : PZ.IsEisensteinAt (Ideal.span {(2:ℤ)}) := by
    constructor
    · rw [hm.leadingCoeff,Ideal.mem_span_singleton]; decide
    · intro i hi
      rw [hd] at hi
      rw [Ideal.mem_span_singleton]
      interval_cases i <;> norm_num [PZ,coeff_X_pow]
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      norm_num [PZ,coeff_X_pow]
  exact h.irreducible ((Ideal.span_singleton_prime (by decide : (2:ℤ)≠0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))) hm.isPrimitive (by rw [hd];decide)

theorem irr_PQ : Irreducible PQ := by
  have hm : PZ.Monic := monic_X_pow_sub_C _ (by decide)
  have h := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    hm.isPrimitive).mp irr_PZ
  rw [PZ,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C] at h
  norm_num [PQ] at h ⊢
  exact h

instance PQ_fact : Fact (Irreducible PQ) := ⟨irr_PQ⟩
abbrev K3 := AdjoinRoot PQ
noncomputable def b : K3 := AdjoinRoot.root PQ

theorem b_cube : b^3=2 := by
  have h : AdjoinRoot.mk PQ PQ = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk PQ (X^3-C (2:ℚ)) = 0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at h
  exact (sub_eq_zero.mp h).trans (map_ofNat _ _)

theorem deg3 : finrank ℚ K3=3 := by
  rw [(AdjoinRoot.powerBasis irr_PQ.ne_zero).finrank]
  change PQ.natDegree = 3
  exact natDegree_X_pow_sub_C _

section
variable {L : Type*} [Field L] [CharZero L]

noncomputable def lift3 (x : L) (hx : x^3=2) : K3 →+* L :=
  AdjoinRoot.lift (algebraMap ℚ L) x (by
    rw [PQ,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_ofNat,hx,sub_self])

theorem lift3_b (x : L) (hx : x^3=2) : lift3 x hx b=x := AdjoinRoot.lift_root _

end

theorem real_b_exists : ∃ x : ℝ, x^3=2 ∧ 1<x ∧ x<2 := by
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc (f:=fun t : ℝ=>t^3) (by norm_num : (1:ℝ)≤2)
    (continuous_id.pow 3).continuousOn (show (2:ℝ) ∈ Set.Icc ((1:ℝ)^3) ((2:ℝ)^3) by norm_num)
  change x^3=2 at h
  refine ⟨x,h,lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩
  · intro e; rw [← e] at h; norm_num at h
  · intro e; rw [e] at h; norm_num at h

noncomputable def real3 : K3 →+* ℝ := lift3 _ real_b_exists.choose_spec.1
theorem real3_bound : 1<real3 b ∧ real3 b<2 := by
  rw [real3,lift3_b]
  exact real_b_exists.choose_spec.2

end FctCube8.K12

end Bundled_K12Cubic

/- K12PadicBase -/
section Bundled_K12PadicBase

open Polynomial FctCube8.C31

namespace FctCube8.K12

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

noncomputable def rho : ℤ_[31] →+* ZMod 31 := PadicInt.toZMod
noncomputable def tau : ℤ_[31] →+* ZMod 961 := PadicInt.toZModPow (p:=31) 2
noncomputable def iota : ℤ_[31] →+* ℚ_[31] := PadicInt.Coe.ringHom
def red : ZMod 961 →+* ZMod 31 := ZMod.castHom (by decide) _

theorem iota_injective : Function.Injective iota := fun _ _ h => PadicInt.coe_inj.mp h

theorem rho_eq_zero_iff (x : ℤ_[31]) : rho x=0 ↔ 31 ∣ x := by
  rw [rho,← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  norm_num

theorem tau_eq_zero_iff (x : ℤ_[31]) : tau x=0 ↔ 961 ∣ x := by
  change PadicInt.toZModPow 2 x=0 ↔ 961 ∣ x
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  norm_num

theorem rho_of_tau_zero {x : ℤ_[31]} (h : tau x=0) : rho x=0 := by
  rw [rho_eq_zero_iff]
  exact dvd_trans (show (31:ℤ_[31]) ∣ 961 from ⟨31,by norm_num⟩) ((tau_eq_zero_iff x).mp h)

theorem rho_tau (x : ℤ_[31]) : rho x=red (tau x) := by
  have h : tau (x - (tau x).val) = 0 := by rw [map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
  have hr := rho_of_tau_zero h
  rw [map_sub,map_natCast] at hr
  exact sub_eq_zero.mp hr

theorem rho_ne_zero_unit {x : ℤ_[31]} (h : rho x≠0) : IsUnit x := by
  by_contra hn
  exact h ((rho_eq_zero_iff x).mpr (by
    simpa using (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hn)))

theorem lift_square {Y : ℚ_[31]} {x : ℤ_[31]} (h : Y^2=iota x) :
    ∃ y, iota y=Y := by
  have h₂ : ‖Y‖^2 ≤ 1 := by rw [← norm_pow,h]; exact x.2
  have h₁ : ‖Y‖ ≤ 1 := by nlinarith
  exact ⟨⟨Y,h₁⟩,rfl⟩

theorem nonsquare_lift {x : ℤ_[31]} (h : ¬IsSquare (rho x)) : ¬IsSquare (iota x) := by
  rintro ⟨y,hy⟩
  obtain ⟨z,rfl⟩ := lift_square (Y:=y) (x:=x) (by rw [sq,← hy])
  exact h ⟨rho z,by rw [←map_mul]; exact congrArg rho (iota_injective (by rw [map_mul,hy]))⟩

theorem nonsquare_three : ¬IsSquare (3:ℚ_[31]) := by
  rw [← map_ofNat iota 3]
  apply nonsquare_lift
  rw [map_ofNat]
  exact Q3.nonsquare31

theorem lift_simple (P : ℤ_[31][X]) (a : ℤ_[31])
    (he : tau (P.aeval a) = 0) (hd : rho (P.derivative.aeval a) ≠ 0) :
    ∃ b : ℤ_[31], P.aeval b=0 ∧ rho b=rho a := by
  have hN : ‖P.derivative.aeval a‖=1 := PadicInt.isUnit_iff.mp (rho_ne_zero_unit hd)
  have h : ‖P.aeval a‖ < ‖P.derivative.aeval a‖^2 := by
    rw [hN,one_pow,PadicInt.norm_lt_one_iff_dvd]
    simpa using (rho_eq_zero_iff _).mp (rho_of_tau_zero he)
  obtain ⟨b,hb,hr,_,_⟩ := hensels_lemma h
  refine ⟨b,hb,?_⟩
  rw [←sub_eq_zero,←map_sub,rho_eq_zero_iff]
  rw [hN,PadicInt.norm_lt_one_iff_dvd] at hr
  simpa using hr

theorem tau_eq_of_dvd {a b c : ℤ_[31]} (h : rho c≠0) (he : tau ((a-b)*c)=0) :
    tau a=tau b := by
  rw [←sub_eq_zero,← map_sub,tau_eq_zero_iff,← (rho_ne_zero_unit h).dvd_mul_right]
  exact (tau_eq_zero_iff _).mp he

theorem cubic_lift (r : ZMod 961) (hr : r^3=2) :
    ∃ x : ℤ_[31], x^3=2 ∧ tau x=r := by
  let a : ℤ_[31] := r.val
  have ha : tau a=r := by rw [show a=(r.val:ℤ_[31]) from rfl,map_natCast,ZMod.natCast_zmod_val]
  have h3 : rho a ^3 = 2 := by rw [rho_tau,ha,← map_pow,hr,map_ofNat]
  have h0 : rho a ≠0 := by
    intro h
    rw [h] at h3
    exact (show (0:ZMod 31)^3 ≠ 2 by decide) h3
  let P : ℤ_[31][X] := X^3-C 2
  have eval (x : ℤ_[31]) : P.aeval x = x^3-2 := by simp [P,map_ofNat]
  obtain ⟨x,hx,hρ⟩ := lift_simple P a
    (by rw [eval,map_sub,map_pow,map_ofNat,ha,hr,sub_self])
    (by simp [P,map_ofNat]; exact ⟨by decide,h0⟩)
  rw [eval] at hx
  have hs := sub_eq_zero.mp hx
  refine ⟨x,hs,?_⟩
  rw [←ha]
  apply tau_eq_of_dvd (c:=x^2+x*a+a^2)
  · simp only [map_add,map_mul,map_pow,hρ]
    rw [show rho a^2+rho a*rho a+rho a^2=3*rho a^2 by ring]
    exact mul_ne_zero (by decide) (pow_ne_zero _ h0)
  · rw [show (x-a)*(x^2+x*a+a^2)=x^3-a^3 by ring,hs,map_sub,map_ofNat,map_pow,ha,hr,sub_self]

end FctCube8.K12

end Bundled_K12PadicBase

/- K12Quad -/
section Bundled_K12Quad

open QuadraticAlgebra
namespace FctCube8.K12

variable {K L : Type} [Field K] [Field L]

noncomputable def qroot (d : K) : QuadraticAlgebra K d 0 := ⟨0,1⟩

theorem qroot_sq (d : K) : qroot d ^2 = algebraMap K (QuadraticAlgebra K d 0) d := by
  rw [sq]
  ext <;> simp [qroot]

noncomputable def qlift (φ : K →+* L) (d : K) (x : L) (hx : x^2=φ d) :
    QuadraticAlgebra K d 0 →+* L where
  toFun z := φ z.re+φ z.im*x
  map_zero' := by simp
  map_one' := by simp
  map_add' z w := by simp; ring
  map_mul' z w := by
    simp only [re_mul,im_mul,map_add,map_mul,zero_mul,add_zero]
    linear_combination -(φ z.im*φ w.im)*hx

theorem qlift_base (φ : K →+* L) (d : K) (x : L) (hx : x^2=φ d) (z : K) :
    qlift φ d x hx (algebraMap K _ z)=φ z := by
  change φ z + φ 0*x = _
  rw [map_zero,zero_mul,add_zero]

theorem qlift_root (φ : K →+* L) (d : K) (x : L) (hx : x^2=φ d) :
    qlift φ d x hx (qroot d)=x := by
  change φ 0 + φ 1*x = _
  rw [map_zero,map_one,one_mul,zero_add]

noncomputable def quad (d : K) [Fact (¬IsSquare d)] (hd : Tower.AwayUnit d) :
    Tower.Quad (algebraMap K (QuadraticAlgebra K d 0)) where
  d := d
  r := qroot d
  σ := qlift (algebraMap K _) d (-(qroot d)) (by rw [neg_sq,qroot_sq])
  r_sq := qroot_sq d
  σr := qlift_root ..
  σf x := qlift_base ..
  rep z := by
    refine ⟨z.re,z.im,?_⟩
    ext <;> simp [qroot]
  good := hd

end FctCube8.K12

end Bundled_K12Quad

/- K12Tower -/
section Bundled_K12Tower

open QuadraticAlgebra NumberField Module

namespace FctCube8.K12

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

theorem eta_nonsquare : ¬IsSquare (b-1) := by
  obtain ⟨x,hx,ht⟩ := cubic_lift 283 (by decide)
  have hξ : (iota x)^3=2 := by rw [←map_pow,hx,map_ofNat]
  have hn : ¬IsSquare (rho (x-1)) := by
    rw [map_sub,map_one,rho_tau,ht,show red 283-1=3 by decide]
    exact C31.Q3.nonsquare31
  intro hs
  apply nonsquare_lift hn
  have h := hs.map (lift3 _ hξ)
  rw [map_sub,map_one,lift3_b] at h
  rw [map_sub,map_one]
  exact h

instance eta_fact : Fact (¬IsSquare (b-1)) := ⟨eta_nonsquare⟩

abbrev K6 := QuadraticAlgebra K3 (b-1) 0
instance number6 : NumberField K6 := NumberField.of_module_finite K3 K6

noncomputable def f : K3 →+* K6 := algebraMap K3 K6
noncomputable def t : K6 := qroot (b-1)
noncomputable def D0 : K6 := f b - (f b)^2 + 2*t

theorem t_sq : t^2=f (b-1) := qroot_sq _
noncomputable def quad6 (h : Tower.AwayUnit (b-1)) : Tower.Quad f := quad _ h

theorem rep6 (x : K6) : ∃ r s : K3, x=f r+f s*t := by
  refine ⟨x.re,x.im,?_⟩
  ext <;> simp [f,t,qroot]

theorem neg_real_exists : ∃ σ : K6 →+* ℝ, σ D0<0 := by
  let y := Real.sqrt (real3 b-1)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have h := real3_bound.1
  have he : (-y)^2=real3 (b-1) := by
    rw [neg_sq,map_sub,map_one,Real.sq_sqrt (by linarith : 0≤real3 b-1)]
  refine ⟨qlift real3 _ _ he,?_⟩
  rw [D0,map_add,map_sub,map_pow,map_mul,map_ofNat,f,t,qlift_base,qlift_root]
  nlinarith

theorem D0_nonsquare : ¬IsSquare D0 := by
  obtain ⟨σ,hσ⟩ := neg_real_exists
  rintro ⟨x,hx⟩
  rw [hx,map_mul] at hσ
  exact (mul_self_nonneg _).not_gt hσ

instance D0_fact : Fact (¬IsSquare D0) := ⟨D0_nonsquare⟩

abbrev K12F := QuadraticAlgebra K6 D0 0
instance number12 : NumberField K12F := NumberField.of_module_finite K6 K12F

noncomputable def g : K6 →+* K12F := algebraMap K6 K12F
noncomputable def w0 : K12F := qroot D0
theorem w0_sq : w0^2=g D0 := qroot_sq _
noncomputable def quad12 (h : Tower.AwayUnit D0) : Tower.Quad g := quad _ h

theorem rep12 (x : K12F) : ∃ r s : K6, x=g r+g s*w0 := by
  refine ⟨x.re,x.im,?_⟩
  ext <;> simp [g,w0,qroot]

theorem deg6 : finrank ℚ K6=6 := by
  rw [← finrank_mul_finrank ℚ K3 K6,deg3,QuadraticAlgebra.finrank_eq_two]

theorem deg12 : finrank ℚ K12F=12 := by
  rw [← finrank_mul_finrank ℚ K6 K12F,deg6,QuadraticAlgebra.finrank_eq_two]

end FctCube8.K12

end Bundled_K12Tower

/- K12Hensel -/
section Bundled_K12Hensel

open Polynomial
namespace FctCube8.K12
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

noncomputable def biquad (a c A B : ℤ_[31]) : ℤ_[31][X] :=
  C (4*a)*X^4 - C (4*A)*X^2 + C (c*B^2)

theorem biquad_eval (a c A B x : ℤ_[31]) :
    (biquad a c A B).aeval x = 4*a*x^4-4*A*x^2+c*B^2 := by
  simp [biquad,map_ofNat]

theorem biquad_der (a c A B x : ℤ_[31]) :
    (biquad a c A B).derivative.aeval x = 8*x*(2*a*x^2-A) := by
  rw [biquad,derivative_add,derivative_C,add_zero]
  simp [derivative_mul,map_ofNat]
  ring

theorem lift_pivot (a c A B u v : ℤ_[31])
    (hu : rho u ≠ 0) (hd : rho (a*u^2-c*v^2) ≠ 0)
    (hA : tau A = tau (a*u^2+c*v^2)) (hB : tau B = tau (2*u*v)) :
    ∃ x y : ℤ_[31], a*x^2+c*y^2=A ∧ 2*x*y=B ∧ tau x=tau u ∧ tau y=tau v := by
  have hρ : rho A=rho (a*u^2+c*v^2) := by rw [rho_tau,hA,←rho_tau]
  have he : tau ((biquad a c A B).aeval u)=0 := by
    rw [biquad_eval]
    simp only [map_add,map_sub,map_mul,map_pow,hA,hB,map_ofNat]
    ring
  have hder : rho ((biquad a c A B).derivative.aeval u)≠0 := by
    rw [biquad_der,map_mul,map_mul,map_ofNat,map_sub,hρ,←map_sub,
      show 2*a*u^2-(a*u^2+c*v^2)=a*u^2-c*v^2 by ring]
    exact mul_ne_zero (mul_ne_zero (by decide) hu) hd
  obtain ⟨x,hx,hr⟩ := lift_simple _ _ he hder
  rw [biquad_eval] at hx
  have ht : tau x=tau u := by
    let z := 4*a*(x^3+x^2*u+x*u^2+u^3) - 4*A*(x+u)
    have h1 : rho z = rho ((biquad a c A B).derivative.aeval u) := by
      rw [biquad_der]
      simp only [z,map_add,map_sub,map_mul,map_pow,hr,map_ofNat]
      ring
    apply tau_eq_of_dvd (c:=z) (h1.symm ▸ hder)
    have h2 : (x-u)*z=0-(biquad a c A B).aeval u := by
      rw [biquad_eval]
      unfold z
      linear_combination hx
    rw [h2,map_sub,map_zero,he,sub_self]
  have hc : rho (2*x) ≠ 0 := by rw [map_mul,map_ofNat,hr]; exact mul_ne_zero (by decide) hu
  have hunit := rho_ne_zero_unit hc
  obtain ⟨z,hz⟩ := hunit.exists_right_inv
  let y := z*B
  have hy : 2*x*y=B := by rw [show y=z*B from rfl,←mul_assoc,hz,one_mul]
  refine ⟨x,y,?_,hy,ht,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hunit.ne_zero)
    linear_combination hx+c*(2*x*y+B)*hy
  · apply tau_eq_of_dvd hc
    rw [mul_comm,mul_sub,hy,map_sub,hB]
    simp only [map_mul,ht,sub_self]

end FctCube8.K12

end Bundled_K12Hensel

/- K12Local -/
section Bundled_K12Local

open FctCube8.C31
namespace FctCube8.K12
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

abbrev O31 := Q3 ℤ_[31]
abbrev L31 := Q3 ℚ_[31]
abbrev E31 := Q3 (ZMod 31)
abbrev Z31 := Q3 (ZMod 961)

noncomputable instance localField : Field L31 := Q3.field nonsquare_three

theorem norm_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Q3 R) :
    Q3.norm (Q3.map φ x)=φ (Q3.norm x) := by
  simp [Q3.norm,Q3.map_re,Q3.map_im,map_ofNat]

theorem map_inj : Function.Injective (Q3.map iota) := by
  intro x y h
  apply Q3.ext
  · exact iota_injective (congrArg Q3.re h)
  · exact iota_injective (congrArg Q3.im h)

instance localDomain : IsDomain O31 := by
  apply Q3.domain
  intro x hx hn
  apply Q3.norm_nonzero nonsquare_three (show Q3.map iota x≠0 from
    (map_ne_zero_iff _ map_inj).mpr hx)
  rw [norm_map,hn,map_zero]

theorem base_mul_dvd {R : Type*} [CommRing R] (n : R) (x : Q3 R) :
    Q3.base n ∣ x ↔ n ∣ x.re ∧ n ∣ x.im := by
  constructor
  · rintro ⟨y,rfl⟩
    simp only [Q3.mul_re,Q3.mul_im,Q3.base_re,Q3.base_im,mul_zero,zero_mul,add_zero,dvd_mul_right,and_self]
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    refine ⟨⟨u,v⟩,?_⟩
    apply Q3.ext <;> simp only [Q3.mul_re,Q3.mul_im,Q3.base_re,Q3.base_im,mul_zero,zero_mul,add_zero,hu,hv]

theorem cancel31_base (x : ZMod 961) (h : 31*x=0) : red x=0 := by
  have he : 31*31 ∣ 31*x.val := by
    rw [show 31*31=961 by decide,← ZMod.natCast_eq_zero_iff,Nat.cast_mul,
      ZMod.natCast_zmod_val]
    exact h
  change (x.val:ZMod 31)=0
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<31) he

theorem cancel31 (x : Z31) (h : 31*x=0) : Q3.red x=0 := by
  rw [← map_ofNat (Q3.base : ZMod 961 →+* Z31) 31] at h
  apply Q3.ext
  · apply cancel31_base
    simpa only [Q3.mul_re,Q3.base_re,Q3.base_im,Q3.zero_re,mul_zero,zero_mul,add_zero] using congrArg Q3.re h
  · apply cancel31_base
    simpa only [Q3.mul_im,Q3.base_re,Q3.base_im,Q3.zero_im,zero_mul,add_zero] using congrArg Q3.im h

theorem ker31 (x : O31) : Q3.map rho x=0 ↔ 31 ∣ x := by
  rw [← map_ofNat (Q3.base : ℤ_[31] →+* O31) 31,base_mul_dvd,
    ← rho_eq_zero_iff,← rho_eq_zero_iff]
  exact ⟨fun h => ⟨congrArg Q3.re h,congrArg Q3.im h⟩,fun ⟨h1,h2⟩ => Q3.ext h1 h2⟩

noncomputable def localResidue : C31.Residue O31 L31 Z31 E31 where
  ι := Q3.map iota
  inj := map_inj
  ρ := Q3.map rho
  τ := Q3.map tau
  red := Q3.red
  unit := by
    intro x hx
    apply Q3.unit_of_norm
    apply rho_ne_zero_unit
    rw [← norm_map]
    exact Q3.norm_nonzero Q3.nonsquare31 hx
  ker := ker31
  compat x := Q3.ext (rho_tau x.re) (rho_tau x.im)
  cancel31 := cancel31
  char31 := by
    rw [← map_ofNat (Q3.base : ZMod 31 →+* E31) 31,show (31 : ZMod 31)=0 by decide,map_zero]

theorem lift_square_mul {Y : ℚ_[31]} {a x : ℤ_[31]} (ha : IsUnit a)
    (h : iota a * Y^2=iota x) : ∃ y, iota y=Y := by
  obtain ⟨u,hu⟩ := ha.exists_right_inv
  apply lift_square (x:=u*x)
  rw [map_mul,← h,←mul_assoc,←map_mul,mul_comm u a,hu,map_one,one_mul]

theorem local_lift_square {Y : L31} {x : O31} (h : Y^2=localResidue.ι x) :
    ∃ y, localResidue.ι y=Y := by
  change Y^2=Q3.map iota x at h
  have hN : (Q3.norm Y)^2=iota (Q3.norm x) := by
    rw [sq,← Q3.norm_mul,← sq,h,norm_map]
  obtain ⟨n,hn⟩ := lift_square hN
  have he := congrArg Q3.re h
  rw [sq,Q3.mul_re,Q3.map_re] at he
  unfold Q3.norm at hn
  have h2 : IsUnit (2:ℤ_[31]) := rho_ne_zero_unit (by rw [map_ofNat];decide)
  have h6 : IsUnit (6:ℤ_[31]) := rho_ne_zero_unit (by rw [map_ofNat];decide)
  obtain ⟨u,hu⟩ := lift_square_mul (Y:=Y.re) (x:=x.re+n) h2 (by
    rw [map_ofNat,map_add]; linear_combination he - hn)
  obtain ⟨v,hv⟩ := lift_square_mul (Y:=Y.im) (x:=x.re-n) h6 (by
    rw [map_ofNat,map_sub]; linear_combination he + hn)
  exact ⟨⟨u,v⟩,Q3.ext hu hv⟩

end FctCube8.K12

end Bundled_K12Local

/- K12SquareLift -/
section Bundled_K12SquareLift

open FctCube8.C31
namespace FctCube8.K12

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

theorem lift_pair (A B u v : ℤ_[31])
    (hd : rho (u^2-3*v^2)≠0)
    (hA : tau A=tau (u^2+3*v^2)) (hB : tau B=tau (2*u*v)) :
    ∃ x y : ℤ_[31], x^2+3*y^2=A ∧ 2*x*y=B ∧ tau x=tau u ∧ tau y=tau v := by
  by_cases hu : rho u≠0
  · simpa only [one_mul] using lift_pivot 1 3 A B u v hu
      (by rw [one_mul];exact hd) (by rw [one_mul];exact hA) hB
  push Not at hu
  have hv : rho v≠0 := by
    intro hz
    rw [map_sub,map_mul,map_pow,map_pow,hu,hz] at hd
    simp at hd
  obtain ⟨y,x,he,hf,hy,hx⟩ := lift_pivot 3 1 A B v u hv
    (by rw [one_mul,←neg_sub,map_neg]; exact neg_ne_zero.mpr hd)
    (by rw [one_mul,add_comm]; exact hA)
    (by rw [show 2*v*u=2*u*v by ring];exact hB)
  exact ⟨x,y,by rw [add_comm,←one_mul (x^2)];exact he,
    by rw [show 2*x*y=2*y*x by ring];exact hf,hx,hy⟩

theorem square_lift (A : O31) (z : Z31) (hz : z^2=Q3.map tau A) (hn : Q3.red z≠0) :
    ∃ x : O31, x^2=A ∧ Q3.map tau x=z := by
  let u : ℤ_[31] := z.re.val
  let v : ℤ_[31] := z.im.val
  have hu : tau u=z.re := by rw [show u=(z.re.val:ℤ_[31]) from rfl,map_natCast,ZMod.natCast_zmod_val]
  have hv : tau v=z.im := by rw [show v=(z.im.val:ℤ_[31]) from rfl,map_natCast,ZMod.natCast_zmod_val]
  have hc : Q3.map rho (⟨u,v⟩:O31)=Q3.red z := by
    apply Q3.ext
    · change rho u=red z.re; rw [rho_tau,hu]
    · change rho v=red z.im; rw [rho_tau,hv]
  have hd : rho (u^2-3*v^2)≠0 := by
    change rho (Q3.norm (⟨u,v⟩:O31))≠0
    rw [←norm_map,hc]
    exact Q3.norm_nonzero Q3.nonsquare31 hn
  obtain ⟨x,y,h1,h2,hx,hy⟩ := lift_pair A.re A.im u v hd
    (by rw [← Q3.map_re,← hz,sq,Q3.mul_re,map_add,map_mul,map_pow,map_pow,map_ofNat,hu,hv];ring)
    (by rw [← Q3.map_im,← hz,sq,Q3.mul_im,map_mul,map_mul,map_ofNat,hu,hv];ring)
  refine ⟨⟨x,y⟩,?_,Q3.ext (hx.trans hu) (hy.trans hv)⟩
  rw [sq]
  apply Q3.ext
  · change x*x+3*y*y=A.re
    linear_combination h1
  · change x*y+y*x=A.im
    linear_combination h2

end FctCube8.K12

end Bundled_K12SquareLift

/- K12Places -/
section Bundled_K12Places

open FctCube8.C31
namespace FctCube8.K12

def rowBase : Fin 5 → ZMod 961 := ![268,283,410,410,283]
def rowB (i : Fin 5) : Z31 := Q3.base (rowBase i)
def rowT : Fin 5 → Z31 := ![⟨301,0⟩,⟨0,528⟩,⟨0,473⟩,⟨0,488⟩,⟨0,433⟩]
def rowW : Fin 5 → Z31 := ![⟨304,0⟩,⟨643,89⟩,⟨400,18⟩,⟨561,18⟩,⟨318,89⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem row_check : ∀ i : Fin 5, rowBase i^3=2 ∧ (rowT i)^2=rowB i-1 ∧
    (rowW i)^2=rowB i-(rowB i)^2+2*rowT i ∧ Q3.red (rowT i)≠0 ∧ Q3.red (rowW i)≠0 := by
  decide +kernel

theorem tower_lift {L : Type} [Field L] [CharZero L] (B T W : L)
    (hB : B^3=2) (hT : T^2=B-1) (hW : W^2=B-B^2+2*T) :
    ∃ σ : K12F →+* L, σ (g (f b))=B ∧ σ (g t)=T ∧ σ w0=W := by
  let φ := lift3 B hB
  have e : T^2=φ (b-1) := by unfold φ; rw [map_sub,map_one,lift3_b,hT]
  let ψ := qlift φ _ T e
  have hb : ψ (f b)=B := by unfold ψ φ; rw [f,qlift_base,lift3_b]
  have ht : ψ t=T := qlift_root ..
  have d : W^2=ψ D0 := by rw [D0,map_add,map_sub,map_pow,map_mul,map_ofNat,hb,ht,hW]
  refine ⟨qlift ψ _ W d,?_,?_,qlift_root ..⟩
  · rw [g,qlift_base,hb]
  · rw [g,qlift_base,ht]

theorem place_exists (i : Fin 5) :
    ∃ (σ : K12F →+* L31) (B T W : O31),
      σ (g (f b))=localResidue.ι B ∧ σ (g t)=localResidue.ι T ∧ σ w0=localResidue.ι W ∧
      localResidue.τ B=rowB i ∧ localResidue.τ T=rowT i ∧ localResidue.τ W=rowW i := by
  obtain ⟨hb,ht,hw,ht0,hw0⟩ := row_check i
  obtain ⟨u,hu,hu'⟩ := cubic_lift _ hb
  let B : O31 := Q3.base u
  have hB : B^3=2 := by unfold B; rw [←map_pow,hu,map_ofNat]
  have hB' : Q3.map tau B=rowB i := by
    apply Q3.ext
    · exact hu'
    · exact map_zero tau
  obtain ⟨T,hT,hT'⟩ := square_lift (B-1) (rowT i) (by rw [map_sub,map_one,hB',ht]) ht0
  obtain ⟨W,hW,hW'⟩ := square_lift (B-B^2+2*T) (rowW i)
    (by rw [map_add,map_sub,map_pow,map_mul,map_ofNat,hB',hT',hw]) hw0
  obtain ⟨σ,h1,h2,h3⟩ := tower_lift (localResidue.ι B) (localResidue.ι T) (localResidue.ι W)
    (by rw [←map_pow,hB,map_ofNat])
    (by rw [←map_pow,hT,map_sub,map_one])
    (by rw [←map_pow,hW,map_add,map_sub,map_pow,map_mul,map_ofNat])
  exact ⟨σ,B,T,W,h1,h2,h3,hB',hT',hW'⟩

end FctCube8.K12

end Bundled_K12Places

/- C31Linked -/
section Bundled_C31Linked

namespace FctCube8.C31.Test
open FctCube8.K12

noncomputable def global7 := family7 (g (f b)) (g t) w0 (1/24)
noncomputable def global9 := family9 (g (f b)) (g t) w0 (1/24)

theorem linked_row {m : Coordinates Form} {κ : Z} {J : Site} {hs : Steps}
    (i : Fin 5) (hB : rowB i=J.b) (hT : rowT i=J.t) (hW : rowW i=J.w)
    (hc : J.checked κ hs=true)
    (h : (evaluate m J.b J.t J.w z24).atSite J κ) :
    Coordinates.Linked localResidue (evaluate m (g (f b)) (g t) w0 (1/24)) J := by
  obtain ⟨σ,B,T,W,hb,ht,hw,h1,h2,h3⟩ := place_exists i
  exact linked_of _ rfl _ _ _ _ _ _ _ hc h σ B T W hb ht hw (h1.trans hB)
    (h2.trans hT) (h3.trans hW)

theorem linked70 : Coordinates.Linked localResidue global7 J70 :=
  linked_row (m:=form7) 0 rfl rfl rfl check70 at70

theorem linked71 : Coordinates.Linked localResidue global7 J71 :=
  linked_row (m:=form7) 1 rfl rfl rfl check71 at71

theorem linked72 : Coordinates.Linked localResidue global7 J72 :=
  linked_row (m:=form7) 2 rfl rfl rfl check72 at72

theorem linked73 : Coordinates.Linked localResidue global7 J73 :=
  linked_row (m:=form7) 3 rfl rfl rfl check73 at73

theorem linked74 : Coordinates.Linked localResidue global7 J74 :=
  linked_row (m:=form7) 4 rfl rfl rfl check74 at74

theorem linked90 : Coordinates.Linked localResidue global9 J90 :=
  linked_row (m:=form9) 0 rfl rfl rfl check90 at90

theorem linked91 : Coordinates.Linked localResidue global9 J91 :=
  linked_row (m:=form9) 1 rfl rfl rfl check91 at91

theorem linked92 : Coordinates.Linked localResidue global9 J92 :=
  linked_row (m:=form9) 2 rfl rfl rfl check92 at92

theorem linked93 : Coordinates.Linked localResidue global9 J93 :=
  linked_row (m:=form9) 3 rfl rfl rfl check93 at93

theorem linked94 : Coordinates.Linked localResidue global9 J94 :=
  linked_row (m:=form9) 4 rfl rfl rfl check94 at94
end FctCube8.C31.Test

end Bundled_C31Linked

/- C31Inverse7 -/
section Bundled_C31Inverse7

namespace FctCube8.C31.Test

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def profile7 := Site.profile J70 J71 J72 J73 J74

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem pass7_4 : Pass (profile7 false) := by
  constructor
  · exact full ⟨27,10,3,10,14⟩ ⟨4,13,21,16,4⟩ ⟨29,11,26,2,1⟩ ⟨23,10,28,14,3⟩ ⟨6,6,24,3,10⟩ (by decide +kernel)
  · exact full ⟨23,23,27,18,2⟩ ⟨12,21,27,20,24⟩ ⟨4,11,0,27,24⟩ ⟨25,18,29,24,0⟩ ⟨7,20,3,23,21⟩ (by decide +kernel)
  · exact full ⟨6,19,2,16,15⟩ ⟨3,4,3,20,19⟩ ⟨29,25,6,4,17⟩ ⟨22,18,30,16,2⟩ ⟨12,9,10,16,30⟩ (by decide +kernel)
  · exact full ⟨10,22,15,21,4⟩ ⟨24,0,5,23,0⟩ ⟨6,28,24,27,12⟩ ⟨7,5,9,10,8⟩ ⟨20,29,20,13,0⟩ (by decide +kernel)
  · exact full ⟨24,26,3,25,9⟩ ⟨2,1,20,6,2⟩ ⟨11,29,9,9,5⟩ ⟨9,17,14,12,26⟩ ⟨17,8,15,29,20⟩ (by decide +kernel)
  · exact full ⟨9,11,6,7,2⟩ ⟨13,12,29,16,16⟩ ⟨30,17,3,28,16⟩ ⟨8,16,22,13,2⟩ ⟨21,12,11,17,9⟩ (by decide +kernel)
  · exact full ⟨24,6,19,21,2⟩ ⟨8,5,27,23,20⟩ ⟨2,6,14,27,17⟩ ⟨23,0,18,10,19⟩ ⟨17,28,28,13,27⟩ (by decide +kernel)
  · exact full ⟨21,20,3,28,11⟩ ⟨25,16,20,14,28⟩ ⟨29,3,9,22,24⟩ ⟨4,7,14,17,19⟩ ⟨11,27,15,4,24⟩ (by decide +kernel)
  · exact full ⟨5,24,24,14,6⟩ ⟨21,17,24,2,8⟩ ⟨27,19,1,10,19⟩ ⟨1,0,7,2,9⟩ ⟨22,1,22,23,8⟩ (by decide +kernel)
  · exact full ⟨12,21,27,4,13⟩ ⟨7,23,18,22,25⟩ ⟨9,9,11,18,1⟩ ⟨21,18,20,0,29⟩ ⟨28,25,29,10,14⟩ (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem pass7_5 : Pass (profile7 true) := by
  constructor
  · exact full ⟨1,15,23,28,12⟩ ⟨2,11,13,15,11⟩ ⟨12,25,20,9,14⟩ ⟨14,1,23,25,19⟩ ⟨19,19,14,25,11⟩ (by decide +kernel)
  · exact full ⟨7,26,29,23,16⟩ ⟨5,1,24,28,3⟩ ⟨12,25,30,9,17⟩ ⟨18,29,26,1,10⟩ ⟨4,7,15,22,12⟩ (by decide +kernel)
  · exact full ⟨7,12,8,7,2⟩ ⟨12,3,26,1,26⟩ ⟨13,13,3,24,8⟩ ⟨21,25,24,25,15⟩ ⟨18,29,15,24,14⟩ (by decide +kernel)
  · exact full ⟨21,24,26,8,4⟩ ⟨27,9,8,11,0⟩ ⟨4,22,22,4,12⟩ ⟨5,30,7,18,8⟩ ⟨3,9,3,19,0⟩ (by decide +kernel)
  · exact full ⟨14,14,27,28,10⟩ ⟨21,30,24,22,28⟩ ⟨8,13,10,13,27⟩ ⟨4,11,26,29,11⟩ ⟨18,3,25,7,23⟩ (by decide +kernel)
  · exact full ⟨30,23,17,24,11⟩ ⟨23,0,18,30,7⟩ ⟨6,21,17,13,19⟩ ⟨4,27,14,26,18⟩ ⟨20,7,9,28,13⟩ (by decide +kernel)
  · exact full ⟨8,7,20,27,24⟩ ⟨28,27,18,0,8⟩ ⟨3,4,12,15,4⟩ ⟨27,23,10,24,29⟩ ⟨10,11,11,4,25⟩ (by decide +kernel)
  · exact full ⟨22,14,10,3,16⟩ ⟨2,30,14,0,6⟩ ⟨17,13,18,12,26⟩ ⟨24,11,30,13,26⟩ ⟨15,3,12,28,13⟩ (by decide +kernel)
  · exact full ⟨6,17,25,8,12⟩ ⟨17,14,20,26,15⟩ ⟨26,26,0,16,13⟩ ⟨7,20,13,28,14⟩ ⟨4,3,4,7,24⟩ (by decide +kernel)
  · exact full ⟨2,1,10,27,8⟩ ⟨16,10,24,23,14⟩ ⟨19,29,28,26,6⟩ ⟨23,22,11,14,30⟩ ⟨22,13,25,30,11⟩ (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem pass7 (finite : Bool) : Pass (profile7 finite) := by
  cases finite
  · exact pass7_4
  · exact pass7_5

end FctCube8.C31.Test

end Bundled_C31Inverse7

/- C31Inverse9 -/
section Bundled_C31Inverse9

namespace FctCube8.C31.Test

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def profile9 := Site.profile J90 J91 J92 J93 J94

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem pass9_4 : Pass (profile9 false) := by
  constructor
  · exact full ⟨21,10,12,28,25⟩ ⟨10,2,21,15,0⟩ ⟨7,20,3,18,16⟩ ⟨27,23,28,3,0⟩ ⟨8,12,18,19,22⟩ (by decide +kernel)
  · exact full ⟨30,27,21,6,21⟩ ⟨19,24,18,14,16⟩ ⟨20,10,8,14,27⟩ ⟨4,15,15,9,28⟩ ⟨17,11,2,2,8⟩ (by decide +kernel)
  · exact full ⟨27,5,16,27,4⟩ ⟨20,22,11,14,20⟩ ⟨8,26,27,20,13⟩ ⟨29,27,26,9,4⟩ ⟨12,10,29,18,27⟩ (by decide +kernel)
  · exact full ⟨13,9,28,18,21⟩ ⟨27,5,13,16,29⟩ ⟨6,25,4,11,2⟩ ⟨3,20,13,28,25⟩ ⟨10,0,3,25,17⟩ (by decide +kernel)
  · exact full ⟨23,13,19,9,12⟩ ⟨29,12,5,8,21⟩ ⟨6,24,26,11,26⟩ ⟨19,9,28,26,19⟩ ⟨21,9,19,12,30⟩ (by decide +kernel)
  · exact full ⟨15,12,22,29,3⟩ ⟨13,23,10,18,11⟩ ⟨12,15,9,3,19⟩ ⟨21,25,1,24,22⟩ ⟨21,25,13,18,16⟩ (by decide +kernel)
  · exact full ⟨26,19,0,11,9⟩ ⟨23,21,24,11,16⟩ ⟨12,1,3,3,6⟩ ⟨6,8,28,24,27⟩ ⟨20,22,22,22,3⟩ (by decide +kernel)
  · exact full ⟨21,23,30,14,3⟩ ⟨13,30,0,17,11⟩ ⟨23,1,10,15,25⟩ ⟨16,24,29,18,21⟩ ⟨3,6,25,26,11⟩ (by decide +kernel)
  · exact full ⟨29,21,6,13,2⟩ ⟨21,6,23,0,6⟩ ⟨17,16,21,15,12⟩ ⟨22,19,22,14,2⟩ ⟨22,19,3,8,27⟩ (by decide +kernel)
  · exact full ⟨8,7,4,1,24⟩ ⟨9,29,13,2,23⟩ ⟨25,11,7,24,11⟩ ⟨5,18,13,22,8⟩ ⟨5,18,25,16,2⟩ (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem pass9_5 : Pass (profile9 true) := by
  constructor
  · exact full ⟨29,22,30,16,16⟩ ⟨16,11,19,6,1⟩ ⟨27,19,17,19,9⟩ ⟨21,14,30,12,30⟩ ⟨5,23,19,8,6⟩ (by decide +kernel)
  · exact full ⟨26,8,26,11,10⟩ ⟨30,22,12,8,23⟩ ⟨13,0,9,15,0⟩ ⟨17,7,22,16,25⟩ ⟨8,7,21,21,22⟩ (by decide +kernel)
  · exact full ⟨9,21,19,0,10⟩ ⟨11,30,28,16,23⟩ ⟨16,12,5,1,0⟩ ⟨28,21,21,23,25⟩ ⟨27,7,11,25,22⟩ (by decide +kernel)
  · exact full ⟨24,9,22,30,18⟩ ⟨17,5,10,22,12⟩ ⟨17,25,29,23,30⟩ ⟨2,20,22,10,14⟩ ⟨27,0,5,21,18⟩ (by decide +kernel)
  · exact full ⟨25,5,9,19,6⟩ ⟨28,16,10,3,24⟩ ⟨29,25,4,2,19⟩ ⟨20,5,23,0,16⟩ ⟨28,12,15,16,9⟩ (by decide +kernel)
  · exact full ⟨2,29,11,9,30⟩ ⟨23,29,28,0,26⟩ ⟨27,24,5,7,26⟩ ⟨0,0,19,6,6⟩ ⟨17,4,12,19,10⟩ (by decide +kernel)
  · exact full ⟨27,17,29,9,20⟩ ⟨23,21,24,11,16⟩ ⟨23,10,12,12,3⟩ ⟨10,0,20,16,9⟩ ⟨11,9,9,9,28⟩ (by decide +kernel)
  · exact full ⟨16,13,9,12,26⟩ ⟨8,20,10,15,3⟩ ⟨26,7,4,10,5⟩ ⟨19,30,23,13,1⟩ ⟨8,16,15,28,19⟩ (by decide +kernel)
  · exact full ⟨16,14,0,28,10⟩ ⟨29,27,10,17,13⟩ ⟨30,23,27,0,4⟩ ⟨0,0,19,6,6⟩ ⟨12,16,27,10,26⟩ (by decide +kernel)
  · exact full ⟨29,2,16,0,20⟩ ⟨8,13,8,5,4⟩ ⟨4,16,26,25,15⟩ ⟨0,0,19,6,6⟩ ⟨14,7,8,20,18⟩ (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem pass9 (finite : Bool) : Pass (profile9 finite) := by
  cases finite
  · exact pass9_4
  · exact pass9_5

end FctCube8.C31.Test

end Bundled_C31Inverse9

/- C31Global -/
section Bundled_C31Global

namespace FctCube8.C31.Test
open FctCube8.K12 FctCube8.Bruin03.Cross
open FctCube8.C5.E7 (curve)

private theorem primitive31 {x y : ℤ} (hx : IsCoprime x y) :
    ¬ ((31:ℤ) ∣ x ∧ (31:ℤ) ∣ y) := by
  rintro ⟨a,b⟩
  exact (by decide : Prime (31:ℤ)).not_isUnit (hx.isUnit_of_dvd' a b)

variable [DecidableEq K12F]

theorem discs7 (hc7 : global7.Sound 1)
    (hd7 : ∀ x y : ℤ, Lifted7 x y →
      IsSquare (global7.pencil.discr global7.γ (x:K12F) (y:K12F)))
    (hr7 : Module.Finite ℤ (curve global7.γ).Point ∧
      Module.finrank ℤ (curve global7.γ).Point ≤ 4) : Disc7 := by
  classical
  obtain ⟨fg,hr⟩ := hr7
  intro x y hx hf
  have hh := discs (s:=x) (t:=y) (R:=localResidue) hc7 rfl local_lift_square
    linked70 linked71 linked72 linked73 linked74 pass7 hr (primitive31 hx) (hd7 x y hf)
  simpa only [one_mul] using hh

theorem discs9 (hc9 : global9.Sound 9)
    (hd9 : ∀ x y : ℤ, Lifted9 x y →
      IsSquare (global9.pencil.discr global9.γ (3*(x:K12F)) (y:K12F)))
    (hr9 : Module.Finite ℤ (curve global9.γ).Point ∧
      Module.finrank ℤ (curve global9.γ).Point ≤ 4) : Disc9 := by
  classical
  obtain ⟨fg,hr⟩ := hr9
  intro x y hx hf
  have hp : ¬((31:ℤ) ∣ 3*x ∧ (31:ℤ) ∣ y) := by
    rintro ⟨a,b⟩
    exact primitive31 hx ⟨((by decide : Prime (31:ℤ)).dvd_or_dvd a).resolve_left (by norm_num),b⟩
  have hh := discs (s:=3*x) (t:=y) (R:=localResidue) hc9 rfl local_lift_square
    linked90 linked91 linked92 linked93 linked94 pass9 hr hp (by
      rw [Int.cast_mul,Int.cast_ofNat]; exact hd9 x y hf)
  refine ⟨hh.1,?_⟩
  intro he
  have hz : (31:ℤ) ∣ 2*(3*x)-9*y := by
    rw [show 2*(3*x)-9*y=3*(2*x-3*y) by ring]
    exact dvd_mul_of_dvd_right he _
  have he' := hh.2 hz
  omega

end FctCube8.C31.Test

end Bundled_C31Global

/- C31Rational -/
section Bundled_C31Rational

namespace FctCube8.C31.Code

structure Tri where
  a : ℚ
  b : ℚ
  c : ℚ
  deriving DecidableEq

theorem Tri.ext {x y : Tri} (ha : x.a=y.a) (hb : x.b=y.b) (hc : x.c=y.c) : x=y := by
  cases x; cases y; simp_all

namespace Tri
instance : Zero Tri := ⟨⟨0,0,0⟩⟩
instance : One Tri := ⟨⟨1,0,0⟩⟩
instance : Add Tri := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩⟩
instance : Neg Tri := ⟨fun x => ⟨-x.a,-x.b,-x.c⟩⟩
instance : Mul Tri := ⟨fun x y =>
  ⟨x.a*y.a + 2*x.b*y.c + 2*x.c*y.b,
   x.a*y.b + x.b*y.a + 2*x.c*y.c,
   x.a*y.c + x.b*y.b + x.c*y.a⟩⟩

@[simp] theorem zero_a : (0:Tri).a = 0 := rfl
@[simp] theorem zero_b : (0:Tri).b = 0 := rfl
@[simp] theorem zero_c : (0:Tri).c = 0 := rfl
@[simp] theorem one_a : (1:Tri).a = 1 := rfl
@[simp] theorem one_b : (1:Tri).b = 0 := rfl
@[simp] theorem one_c : (1:Tri).c = 0 := rfl
@[simp] theorem add_a (x y : Tri) : (x+y).a = x.a+y.a := rfl
@[simp] theorem add_b (x y : Tri) : (x+y).b = x.b+y.b := rfl
@[simp] theorem add_c (x y : Tri) : (x+y).c = x.c+y.c := rfl
@[simp] theorem neg_a (x : Tri) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : Tri) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : Tri) : (-x).c = -x.c := rfl
@[simp] theorem mul_a (x y : Tri) :
    (x*y).a = x.a*y.a + 2*x.b*y.c + 2*x.c*y.b := rfl
@[simp] theorem mul_b (x y : Tri) :
    (x*y).b = x.a*y.b + x.b*y.a + 2*x.c*y.c := rfl
@[simp] theorem mul_c (x y : Tri) :
    (x*y).c = x.a*y.c + x.b*y.b + x.c*y.a := rfl

instance : CommRing Tri :=
  { add_assoc _ _ _ := by apply Tri.ext <;> simp <;> ring
    zero_add _ := by apply Tri.ext <;> simp, add_zero _ := by apply Tri.ext <;> simp, add_comm _ _ := by apply Tri.ext <;> simp <;> ring
    natCast n := ⟨n,0,0⟩
    natCast_zero := by apply Tri.ext <;> simp
    natCast_succ _ := by apply Tri.ext <;> simp
    intCast n := ⟨n,0,0⟩
    intCast_ofNat n := by
      change (⟨((n:ℤ):ℚ),0,0⟩ : Tri)=⟨(n:ℚ),0,0⟩
      simp
    intCast_negSucc n := by
      change (⟨((Int.negSucc n:ℤ):ℚ),0,0⟩ : Tri)= -⟨((n+1:ℕ):ℚ),0,0⟩
      apply Tri.ext <;> simp <;> ring
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel _ := by apply Tri.ext <;> simp
    mul_assoc _ _ _ := by apply Tri.ext <;> simp <;> ring
    one_mul _ := by apply Tri.ext <;> simp
    mul_one _ := by apply Tri.ext <;> simp
    zero_mul _ := by apply Tri.ext <;> simp
    mul_zero _ := by apply Tri.ext <;> simp
    left_distrib _ _ _ := by apply Tri.ext <;> simp <;> ring
    right_distrib _ _ _ := by apply Tri.ext <;> simp <;> ring
    mul_comm _ _ := by apply Tri.ext <;> simp <;> ring }

@[simp] theorem sub_a (x y : Tri) : (x-y).a = x.a-y.a := by simp [sub_eq_add_neg]
@[simp] theorem sub_b (x y : Tri) : (x-y).b = x.b-y.b := by simp [sub_eq_add_neg]
@[simp] theorem sub_c (x y : Tri) : (x-y).c = x.c-y.c := by simp [sub_eq_add_neg]

end Tri
open QuadraticAlgebra

abbrev Six := QuadraticAlgebra Tri (⟨-1,1,0⟩:Tri) 0
def d₀ : Six := ⟨⟨0,1,-1⟩,⟨2,0,0⟩⟩
abbrev Twelve := QuadraticAlgebra Six d₀ 0

def b₀ : Twelve := ⟨⟨⟨0,1,0⟩,0⟩,0⟩
def t₀ : Twelve := ⟨⟨0,1⟩,0⟩
def w₀ : Twelve := ⟨0,1⟩
def z₀ : Twelve := ⟨⟨⟨1/24,0,0⟩,0⟩,0⟩

variable {K : Type} [Field K] [CharZero K]

def hom3 (b : K) (hb : b^3=2) : Tri →+* K where
  toFun x := (x.a:K)+x.b*b+x.c*b^2
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [Tri.mul_a,Tri.mul_b,Tri.mul_c,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
    linear_combination (-((x.b:K)*y.c+(x.c:K)*y.b+(x.c:K)*y.c*b))*hb

def extend {R : Type} [CommRing R] (f : R →+* K) (d : R) (x : K) (hx : x^2=f d) :
    QuadraticAlgebra R d 0 →+* K where
  toFun z := f z.re+f z.im*x
  map_zero' := by simp
  map_one' := by simp
  map_add' z w := by simp; ring
  map_mul' z w := by
    simp only [re_mul,im_mul,map_add,map_mul,zero_mul,add_zero]
    linear_combination -(f z.im*f w.im)*hx

def hom6 (b t : K) (hb : b^3=2) (ht : t^2=b-1) : Six →+* K :=
  extend (hom3 b hb) _ t (by simp [hom3,ht];ring)

def hom12 (b t w : K) (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=b-b^2+2*t) :
    Twelve →+* K := extend (hom6 b t hb ht) _ w (by simp [hom6,extend,hom3,d₀,hw];ring)

variable {b t w : K} {hb : b^3=2} {ht : t^2=b-1} {hw : w^2=b-b^2+2*t}

@[simp] theorem hom_b : hom12 b t w hb ht hw b₀=b := by
  simp [hom12,hom6,extend,hom3,b₀]
@[simp] theorem hom_t : hom12 b t w hb ht hw t₀=t := by
  simp [hom12,hom6,extend,hom3,t₀]
@[simp] theorem hom_w : hom12 b t w hb ht hw w₀=w := by
  simp [hom12,hom6,extend,hom3,w₀]
@[simp] theorem hom_z : hom12 b t w hb ht hw z₀=1/24 := by
  simp [hom12,hom6,extend,hom3,z₀]

theorem test_ring : b₀^3=2 ∧ t₀^2=b₀-1 ∧ w₀^2=b₀-b₀^2+2*t₀ ∧ 24*z₀=1 :=
  by decide +kernel

end FctCube8.C31.Code

end Bundled_C31Rational

/- C31Sound -/
section Bundled_C31Sound

namespace FctCube8.C31.Test
open Code

variable {R K : Type} [CommRing R] [Field K]

def Good (c : Coordinates R) (i : R) (k : ℤ) : Prop :=
  c.γ*i=1 ∧ c.κ*2=(k:R) ∧ c.pencil.Valid c.γ ∧
  c.On c.P ∧ c.On c.Q ∧ c.On c.S ∧ c.On c.T ∧ c.On c.R₀ ∧
  c.pencil.Fiber c.γ c.κ 1 c.R₀.1 c.R₀.2

theorem sound_map (f : R →+* K) {c : Coordinates R} {i : R} {k : ℤ} (h : Good c i k) :
    Coordinates.Sound (c.map f) k := by
  obtain ⟨hv,hk,⟨hh,hbase⟩,hp,hq,hs,ht,hr,⟨hroot,hline⟩⟩ := h
  have hm : f c.γ * f i=1 := by rw [←map_mul,hv,map_one]
  refine ⟨left_ne_zero_of_mul (hm.trans_ne one_ne_zero),?_,⟨?_,?_⟩,?_,?_,?_,?_,?_,⟨?_,?_⟩⟩
  · simpa [Coordinates.map,map_ofNat] using congrArg f hk
  · simpa [Coordinates.map,Pencil.map] using congrArg f hh
  · simpa [Coordinates.map,Pencil.map,map_ofNat] using congrArg f hbase
  · simpa [Coordinates.map,Coordinates.On,map_ofNat] using congrArg f hp
  · simpa [Coordinates.map,Coordinates.On,map_ofNat] using congrArg f hq
  · simpa [Coordinates.map,Coordinates.On,map_ofNat] using congrArg f hs
  · simpa [Coordinates.map,Coordinates.On,map_ofNat] using congrArg f ht
  · simpa [Coordinates.map,Coordinates.On,map_ofNat] using congrArg f hr
  · unfold Pencil.Root Pencil.constant Pencil.lin Pencil.B Pencil.J at hroot
    simpa [Coordinates.map,Pencil.map,Pencil.Root,Pencil.constant,Pencil.lin,Pencil.B,Pencil.J,
      map_ofNat] using congrArg f hroot
  · unfold Pencil.B Pencil.J at hline
    simpa [Coordinates.map,Pencil.map,Pencil.B,Pencil.J,map_ofNat] using congrArg f hline

theorem sound_of [CharZero K] {m : Coordinates Form} {i : Twelve} {k : ℤ}
    (hc : Good (evaluate m b₀ t₀ w₀ z₀) i k)
    {b t w : K} (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=b-b^2+2*t) :
    (evaluate m b t w (1/24)).Sound k := by
  have h := sound_map (hom12 b t w hb ht hw) hc
  rw [map_evaluate,hom_b,hom_t,hom_w,hom_z] at h
  exact h

end FctCube8.C31.Test

end Bundled_C31Sound

/- C31DiscPoly -/
section Bundled_C31DiscPoly

namespace FctCube8.C31.Test
open FctCube8.Bruin03.Cross

structure Quart (R : Type) where
  a : R
  b : R
  c : R
  d : R
  e : R
  deriving DecidableEq

variable {R S' : Type} [CommRing R] [CommRing S']

def Quart.map (f : R →+* S') (q : Quart R) : Quart S' :=
  ⟨f q.a,f q.b,f q.c,f q.d,f q.e⟩
def Quart.atXY (q : Quart R) (x y : R) : R :=
  q.a*x^4+q.b*x^3*y+q.c*x^2*y^2+q.d*x*y^3+q.e*y^4

def discriminant (p : Pencil R) (g : R) : Quart R :=
  let A := -(g*p.D^2)
  let B := 2*g*p.A*p.D
  let C := 288+144*p.h-g*p.A^2
  let U := -(2*g*p.D*p.E)+p.h*A
  let V := 2*g*(p.A*p.E+p.D*p.C)+p.h*B
  let W := 288-2*g*p.A*p.C+p.h*C
  ⟨A^2,2*A*B,B^2+2*A*C-576*U,2*B*C-576*V,C^2-576*W⟩

def monic_pair (c a b d e : R) : Quart R :=
  ⟨c,c*(a+d),c*(b+e+a*d),c*(a*e+b*d),c*b*e⟩

theorem at_discriminant (p : Pencil R) (g x y : R) :
    (discriminant p g).atXY x y = p.discr g x y := by
  unfold discriminant Quart.atXY Pencil.discr Pencil.constant Pencil.lin Pencil.B Pencil.J
  dsimp;ring

theorem at_monic_pair (c a b d e x y : R) :
    (monic_pair c a b d e).atXY x y = c*((x^2+a*x*y+b*y^2)*(x^2+d*x*y+e*y^2)) := by
  unfold monic_pair Quart.atXY
  dsimp;ring

theorem map_discriminant (f : R →+* S') (p : Pencil R) (g : R) :
    Quart.map f (discriminant p g) = discriminant (p.map f) (f g) := by
  simp only [Quart.map,discriminant,Pencil.map,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]

theorem map_monic_pair (f : R →+* S') (c a b d e : R) :
    Quart.map f (monic_pair c a b d e) =
      monic_pair (f c) (f a) (f b) (f d) (f e) := by
  simp only [Quart.map,monic_pair,map_add,map_mul]

def W7 (b t w : R) : R := (3+b-2*b^2+(2*b-1)*t)*w
def W9 (b t w : R) : R := (-1+b+2*b^2-(1+2*b+b^2)*t)*w

def target7 (b t w c : R) : Quart R :=
  monic_pair c (2*b^2+2*b+2) (-2*b-1)
    (-b^2-b+2+w*(-b^2-b+t*(b^2+b+2)-1)) (3*b^2*t+b-1+w)

def target9 (b t w c : R) : Quart R :=
  monic_pair c (-2*b^2+2*b-2) (3-6*b)
    (b^2-b-2+w) (3*b+t*(3*b^2+6*b+12)+3+w*(3*b^2+3*b+t*(5*b^2+7*b+8)+3))

theorem map_target7 (f : R →+* S') (b t w c : R) :
    Quart.map f (target7 b t (W7 b t w) c) =
      target7 (f b) (f t) (W7 (f b) (f t) (f w)) (f c) := by
  simp only [target7,W7,map_monic_pair,map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat,map_one]

theorem map_target9 (f : R →+* S') (b t w c : R) :
    Quart.map f (target9 b t (W9 b t w) c) =
      target9 (f b) (f t) (W9 (f b) (f t) (f w)) (f c) := by
  simp only [target9,W9,map_monic_pair,map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat,map_one]

theorem at_target7 (b t w c x y : R) :
    (target7 b t w c).atXY x y = c*Cover7 b t w x y := by
  unfold target7
  rw [at_monic_pair]
  unfold Cover7 Q7 L7 U7 V7
  congr 2 <;> ring

theorem at_target9 (b t w c x y : R) :
    (target9 b t w c).atXY x y = c*Cover9 b t w x y := by
  unfold target9
  rw [at_monic_pair]
  unfold Cover9 Q9 L9 U9 V9
  congr 2 <;> ring

end FctCube8.C31.Test

end Bundled_C31DiscPoly

/- C31Fast -/
section Bundled_C31Fast

namespace FctCube8.C31.Test
open Code

def Form.coded (p : Form) : Twelve :=
  ⟨⟨⟨p.a/24,p.b/24,p.c/24⟩,⟨p.d/24,p.e/24,p.f/24⟩⟩,
   ⟨⟨p.g/24,p.h/24,p.i/24⟩,⟨p.j/24,p.k/24,p.l/24⟩⟩⟩

def coded (a : Coordinates Form) : Coordinates Twelve :=
  let f := Form.coded
  ⟨f a.γ,f a.κ,⟨f a.pencil.A,f a.pencil.C,f a.pencil.D,f a.pencil.E,f a.pencil.h⟩,
    (f a.P.1,f a.P.2),(f a.Q.1,f a.Q.2),(f a.S.1,f a.S.2),
    (f a.T.1,f a.T.2),(f a.R₀.1,f a.R₀.2)⟩

variable {K : Type} [Field K] [CharZero K]
variable {b t w : K} {hb : b^3=2} {ht : t^2=b-1} {hw : w^2=b-b^2+2*t}

@[simp] theorem hom_coded (p : Form) :
    hom12 b t w hb ht hw p.coded = Form.eval b t w (1/24) p := by
  simp [hom12,hom6,extend,hom3,Form.coded,Form.eval]
  ring

theorem coded_map (m : Coordinates Form) :
    (coded m).map (hom12 b t w hb ht hw) = evaluate m b t w (1/24) := by
  simp only [coded,Coordinates.map,Pencil.map,evaluate,hom_coded]

end FctCube8.C31.Test

end Bundled_C31Fast
