import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FiniteBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools

namespace PrimePowerAP.CertificateNumbers

abbrev x3ccf859b1b43 : Nat := 0xaef8abf48804bcb4000000000000000000000000000ce873e84d7075ff4e000000000000000000000000003bea4d603a74c3e470400000000000000000000000006a13f75976df8b0a5e80000000000000000000000000554b386ad609ea31982800000000000000000000000021ae6a7089af100b2cd400000000000000000000000006b167d2b3a24e8ee61e80000000000000000000000000a7ff1ca0ec2156d31680000000000000000000000000078d95bc263ef5757c240000000000000000000000000021a94961ca63501e8e000000000000000000000000000025a6ebb71090afe140000000000000000000000
abbrev x59c7d6c7440c : Nat := 0x40f76d467d8099f0c000000000000000000000000004cfc0020e32eb350ee000000000000000000000000016700bd57150edfefa4c00000000000000000000000027f2b2a8f36fa793b00800000000000000000000000020577fda8bdc2bf4d0a98000000000000000000000000ce1948cdac4c794f72340000000000000000000000002967f749090f77370537800000000000000000000000041e5ce066b92a3f10ec800000000000000000000000003055115ef03232d644dc00000000000000000000000000dd40be39435d84e80e000000000000000000000000000100f6e3405f7621bbc0000000000000000000000
abbrev x805caafdc028 : Nat := 0x155f80c639a6b6780000000000000000000000000001921e1b1b5efd054800000000000000000000000000074232ec6bdffc27bc800000000000000000000000000cc867cabe09b2e334000000000000000000000000000a36514a569b3ae38e300000000000000000000000000400308425a62ee1749000000000000000000000000000c9811577565787dbc1000000000000000000000000001381c14d27e0ff70b00000000000000000000000000000dcd081925214bc21d80000000000000000000000000003c2a43737dd781fe8000000000000000000000000000004158c319eeca01a80000000000000000000000
abbrev xa3ceb6f1e109 : Nat := 0xae807d2a6de516f4000000000000000000000000000cdfb5602d5a5d7576000000000000000000000000003bc25cb1a1eb70da324000000000000000000000000069ce942e5a4a8c77a8800000000000000000000000005514ab72e8d30f7e06280000000000000000000000002199735bb27e5d62678400000000000000000000000006ad600928ac614393aa80000000000000000000000000a79e02fb07b68f4f388000000000000000000000000007897034e115f09d84e4000000000000000000000000002197f962e1cc9c9ef60000000000000000000000000000259519b5518f4d8340000000000000000000000
abbrev xe05f9514a56d : Nat := 0xd012415c628a40a33c0000000000000000000000000f90185376e8c6b4711200000000000000000000000049711beb82867dbf6ff4c0000000000000000000000084aca3dacd64b1befd958000000000000000000000006d64843453a3d412cf8f3800000000000000000000002c9b57fdaa52a000a1442c0000000000000000000000093f5202b3be1b542c29ab800000000000000000000000f5fae3538b7b6a7bf4758000000000000000000000000c0576924b51bf53ed738c0000000000000000000000003cce179edaa4b57ca81200000000000000000000000000532e2eaa07ee762c7fc0000000000000000000000
abbrev xf3d76eae48f7 : Nat := 0x40a397511a07f7b94000000000000000000000000004c99eb0bbf8625ae2200000000000000000000000001653e2adda9207cfca5400000000000000000000000027c172c7360dd7485ab800000000000000000000000020307a5a3f4ce6697eaa8000000000000000000000000cd271d2c8b050dc9942c0000000000000000000000002938e5552e68f79fb2ac8000000000000000000000000419dfc64d753dc45dff8000000000000000000000000030233422312e7ca4074400000000000000000000000000dc6c750677d53f89020000000000000000000000000001001721e378b5585640000000000000000000000

end PrimePowerAP.CertificateNumbers

-- Integer enclosures of the signed short moments and the Abel summation center.
-- The computations follow Ap105ShortInt and Ap105Center with variable resolution.
noncomputable section
namespace PrimePowerAP

namespace Boxes
open BinTransfer

structure Box where
  lo : ℤ
  hi : ℤ

def Contains (b : Box) (x : ℝ) : Prop := (b.lo:ℝ) ≤ x ∧ x ≤ (b.hi:ℝ)
def point (z : ℤ) : Box := ⟨z,z⟩
def add (b c : Box) : Box := ⟨b.lo+c.lo,b.hi+c.hi⟩
def neg (b : Box) : Box := ⟨-b.hi,-b.lo⟩
def sub (b c : Box) := add b (neg c)
def times (z : ℤ) (b : Box) : Box := if 0 ≤ z then ⟨z*b.lo,z*b.hi⟩ else ⟨z*b.hi,z*b.lo⟩
def posProd (b c : Box) : Box := ⟨(times c.lo b).lo,(times c.hi b).hi⟩
def reciprocal (z : ℤ) (d : ℕ) : Box := ⟨z/(d:ℤ),-((-z)/(d:ℤ))⟩
noncomputable def logarithm (R : ℕ+) (n : ℕ) : Box := ⟨logBin R n,(logBin R n:ℤ)+1⟩

theorem point_ok (z : ℤ) : Contains (point z) (z:ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_ok {b c : Box} {x y : ℝ} (h : Contains b x) (k : Contains c y) :
    Contains (add b c) (x+y) := by
  simpa only [Contains,add,Int.cast_add] using And.intro (add_le_add h.1 k.1) (add_le_add h.2 k.2)

theorem neg_ok {b : Box} {x : ℝ} (h : Contains b x) : Contains (neg b) (-x) := by
  simpa only [neg,Contains,Int.cast_neg] using And.intro (neg_le_neg h.2) (neg_le_neg h.1)

theorem sub_ok {b c : Box} {x y : ℝ} (h : Contains b x) (k : Contains c y) :
    Contains (sub b c) (x-y) := by simpa only [sub,sub_eq_add_neg] using add_ok h (neg_ok k)

theorem times_ok (z : ℤ) {b : Box} {x : ℝ} (h : Contains b x) : Contains (times z b) ((z:ℝ)*x) := by
  by_cases pos : 0 ≤ z
  · have hz : 0 ≤ (z:ℝ) := by exact_mod_cast pos
    simpa only [times,ite_eq_left pos,Contains,Int.cast_mul] using
      And.intro (mul_le_mul_of_nonneg_left h.1 hz) (mul_le_mul_of_nonneg_left h.2 hz)
  · have hz : (z:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge pos)
    simpa only [times,ite_eq_right pos,Contains,Int.cast_mul] using
      And.intro (mul_le_mul_of_nonpos_left h.2 hz) (mul_le_mul_of_nonpos_left h.1 hz)

theorem mul_ok {b c : Box} {x y : ℝ} (hx : 0 ≤ x) (h : Contains b x) (k : Contains c y) :
    Contains (posProd b c) (x*y) := by
  have low := (times_ok c.lo h).1.trans (mul_le_mul_of_nonneg_right k.1 hx)
  have high := (mul_le_mul_of_nonneg_right k.2 hx).trans (times_ok c.hi h).2
  exact ⟨by simpa only [posProd,mul_comm y x] using low,by simpa only [posProd,mul_comm y x] using high⟩

private theorem div_lower (z : ℤ) {d : ℕ} (hd : 0 < d) : ((z/(d:ℤ):ℤ):ℝ) ≤ (z:ℝ)/d := by
  have dr : (0:ℝ) < d := by exact_mod_cast hd
  have dn : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  apply (le_div_iff₀ dr).mpr
  exact_mod_cast (Int.ediv_mul_le z dn)

theorem reciprocal_ok (z : ℤ) {d : ℕ} (hd : 0 < d) : Contains (reciprocal z d) ((z:ℝ)/d) := by
  refine ⟨div_lower z hd,?_⟩
  have h := neg_le_neg (div_lower (-z) hd)
  simpa only [reciprocal,Int.cast_neg,neg_div,neg_neg] using h


theorem log_ok (R : ℕ+) {n : ℕ} (hn : 0 < n) :
    Contains (logarithm R n) (((R : ℕ) : ℝ) * Real.log (n : ℝ)) := by
  have hr : (0 : ℝ) < (R : ℕ) := by exact_mod_cast R.2
  have h := logBin_bounds R hn
  have l := (div_le_iff₀ hr).1 h.1
  have u := (lt_div_iff₀ hr).1 h.2
  simp only [Contains,logarithm,Int.cast_natCast,Int.cast_add,Int.cast_one]
  rw [mul_comm ((R : ℕ) : ℝ)]
  exact ⟨l, u.le⟩

def sum {ι : Type} (s : Finset ι) (b : ι → Box) : Box :=
  ⟨∑ i ∈ s, (b i).lo, ∑ i ∈ s, (b i).hi⟩

theorem sum_ok {ι : Type} (s : Finset ι) {b : ι → Box} {f : ι → ℝ} (h : ∀ i ∈ s, Contains (b i) (f i)) :
    Contains (sum s b) (∑ i ∈ s, f i) := by
  simp only [sum,Contains,Int.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1),Finset.sum_le_sum (fun i hi => (h i hi).2)⟩
end Boxes

namespace ShortInt
open Finset Boxes BinTransfer ShortMass
noncomputable section

def row (R : ℕ+) (q B k a j : ℕ) : Box :=
  ⟨((∑ i ∈ (range (j+1)).filter (fun i => i+k ≤ j), i*count q B (logBin R) k a i : ℕ):ℤ),
    ((∑ i ∈ range (j+1), (i+k)*count q B (logBin R) k a i : ℕ):ℤ)⟩

private theorem row_endpoints (R : ℕ+) (q B k a j : ℕ) :
    ((row R q B k a j).lo:ℝ) = ((R : ℕ) : ℝ) * lo R q B (logBin R) k a j ∧
    ((row R q B k a j).hi:ℝ) = ((R : ℕ) : ℝ) * hi R q B (logBin R) k a j := by
  have hr : (0 : ℝ) < (R : ℕ) := by exact_mod_cast R.2
  constructor <;> simp only [row,lo,hi,lowWeight,highWeight,Int.cast_natCast,Nat.cast_sum,
    Nat.cast_mul,Nat.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_add,Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro i h <;> field_simp [hr.ne'] <;> ring

def coeff (m : ℕ) : ℤ :=
  match m with
  | 0 => 840 | 1 => -420 | 2 => 280 | 3 => -210 | 4 => 168 | 5 => -140 | 6 => 120 | _ => 0

def shortBox (R : ℕ+) (q B a j : ℕ) := sum (range LogShort.terms) (fun m => times (coeff m) (row R q B (m+1) a j))

private theorem signed_endpoints {R : ℕ+} {b : Box} {l u : ℝ} (hl : (b.lo:ℝ) = ((R : ℕ) : ℝ) * l)
    (hu : (b.hi:ℝ) = ((R : ℕ) : ℝ) * u) {m : ℕ} (hm : m < LogShort.terms) :
    ((times (coeff m) b).lo:ℝ) = (840*((R : ℕ) : ℝ))*(shortWeight m *
      (if false = decide (0 ≤ shortWeight m) then u else l)) ∧
    ((times (coeff m) b).hi:ℝ) = (840*((R : ℕ) : ℝ))*(shortWeight m *
      (if true = decide (0 ≤ shortWeight m) then u else l)) := by
  change m < 7 at hm
  interval_cases m <;> norm_num [coeff,shortWeight,times,hl,hu] <;> constructor <;> ring

theorem endpoints (R : ℕ+) (q B a j : ℕ) :
    ((shortBox R q B a j).lo:ℝ) = (840*((R : ℕ) : ℝ))*bound R false q B (logBin R) a j ∧
    ((shortBox R q B a j).hi:ℝ) = (840*((R : ℕ) : ℝ))*bound R true q B (logBin R) a j := by
  have pt (m : ℕ) (hm : m ∈ range LogShort.terms) :=
    signed_endpoints (row_endpoints R q B (m+1) a j).1 (row_endpoints R q B (m+1) a j).2 (mem_range.mp hm)
  simp only [shortBox,sum,Int.cast_sum,bound,Finset.mul_sum]
  exact ⟨sum_congr rfl (fun m hm => (pt m hm).1),sum_congr rfl (fun m hm => (pt m hm).2)⟩

end
end ShortInt

namespace Center
open Finset BinTransfer Boxes Long
open scoped ArithmeticFunction.Moebius
noncomputable section

abbrev F : ℕ := 281474976710656

def invBox (D : Finset ℕ) := sum D (fun d => reciprocal ((F:ℤ) * μ d) d)
def logBox (R : ℕ+) (D : Finset ℕ) := sum D (fun d => times (μ d) (logarithm R d))
def total (D : Finset ℕ) : ℤ := ∑ d ∈ D, μ d

def center (R : ℕ+) (B x : ℕ) : Box :=
  let D := divs B x
  let lx := sub (logarithm R x) (point (R : ℕ))
  let lb := sub (logarithm R B) (point (R : ℕ))
  sub (times x (posProd lx (invBox D)))
    (times ((B:ℤ)*F) (add (times (total D) lb) (logBox R D)))

theorem regroup (B x : ℕ) (bp : 0 < B) :
    ∑ d ∈ divs B x, (μ d : ℝ) * mainTerm B x d =
      (x:ℝ)*(Real.log x-1)*(∑ d ∈ divs B x, (μ d : ℝ)/d) -
      B*((∑ d ∈ divs B x, (μ d : ℝ))*(Real.log B-1) +
        ∑ d ∈ divs B x, (μ d : ℝ)*Real.log d) := by
  let D := divs B x
  change ∑ d ∈ D, _ = _
  calc
    _ = ∑ d ∈ D, ((x:ℝ)*(Real.log x-1)*((μ d:ℝ)/d) -
        B*((μ d:ℝ)*(Real.log B-1)+(μ d:ℝ)*Real.log d)) := by
      apply sum_congr rfl
      intro d hd
      have hp : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      rw [mainTerm,Real.log_mul (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr bp.ne')]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]

theorem center_ok (R : ℕ+) {B x : ℕ} (bp : 0 < B) (xp : 3 ≤ x) :
    Contains (center R B x) ((F:ℝ)*R*∑ d ∈ divs B x, (μ d : ℝ)*mainTerm B x d) := by
  let D := divs B x
  have positive (d : ℕ) (hd : d ∈ D) : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have invH : Contains (invBox D) ((F:ℝ)*∑ d ∈ D, (μ d : ℝ)/d) := by
    have z := sum_ok D (fun d hd => reciprocal_ok ((F:ℤ)*μ d) (positive d hd))
    rw [Finset.mul_sum]
    simpa only [invBox,Int.cast_mul,Int.cast_natCast,mul_div_assoc] using z
  have logH : Contains (logBox R D) (((R : ℕ):ℝ)*∑ d ∈ D, (μ d : ℝ)*Real.log d) := by
    have z := sum_ok D (fun d hd => times_ok (μ d) (log_ok R (positive d hd)))
    change Contains (logBox R D) _ at z
    rw [Finset.mul_sum]
    convert z using 1
    apply sum_congr rfl
    intro d _
    ring
  have x0 : 0 < x := by omega
  have lx := sub_ok (log_ok R x0) (point_ok ((R : ℕ):ℤ))
  have lb := sub_ok (log_ok R bp) (point_ok ((R : ℕ):ℤ))
  have ge : 1 ≤ Real.log (x:ℝ) := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr x0)).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast xp))
  have xx := mul_ok (h:=lx) (k:=invH) (by
    push_cast
    have h := mul_le_mul_of_nonneg_left ge (Nat.cast_nonneg (R : ℕ) : (0 : ℝ) ≤ _)
    linarith only [h])
  have z := sub_ok (times_ok (x:ℤ) xx)
    (times_ok ((B:ℤ)*F) (add_ok (times_ok (total D) lb) logH))
  change Contains (center R B x) _ at z
  rw [regroup B x bp]
  convert z using 1
  unfold total D
  push_cast
  try dsimp only
  ring

end
end Center

end PrimePowerAP
end

namespace PrimePowerAP.CommonBands
open FineGeometry SharedBand

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb30976k7 : Cache ((collect FineGeometry.Nine.source 7 30976).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb30976k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 30976)) eb30976k7.val (endValue FineGeometry.Nine.source 7 30976)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b30976k7 := input (q:=9) (k:=7) (t:=30976) (by decide) FineGeometry.Nine.source eb30976k7 vb30976k7 (by decide +kernel)
private noncomputable abbrev originalhb30976k7 := coarsen b30976k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb30976k7 : Cache (originalhb30976k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb30976k7 : Cache (originalhb30976k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb30976k7 := memo originalhb30976k7 ehb30976k7 vhb30976k7
private noncomputable abbrev originalub30976k7 := coarsen hb30976k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub30976k7 : Cache (originalub30976k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub30976k7 : Cache (originalub30976k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub30976k7 := memo originalub30976k7 eub30976k7 vub30976k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb31104k7 : Cache ((collect FineGeometry.Nine.source 7 31104).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb31104k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 31104)) eb31104k7.val (endValue FineGeometry.Nine.source 7 31104)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b31104k7 := input (q:=9) (k:=7) (t:=31104) (by decide) FineGeometry.Nine.source eb31104k7 vb31104k7 (by decide +kernel)
private noncomputable abbrev originalhb31104k7 := coarsen b31104k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb31104k7 : Cache (originalhb31104k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb31104k7 : Cache (originalhb31104k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb31104k7 := memo originalhb31104k7 ehb31104k7 vhb31104k7
private noncomputable abbrev originalub31104k7 := coarsen hb31104k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub31104k7 : Cache (originalub31104k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub31104k7 : Cache (originalub31104k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub31104k7 := memo originalub31104k7 eub31104k7 vub31104k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb31232k7 : Cache ((collect FineGeometry.Nine.source 7 31232).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb31232k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 31232)) eb31232k7.val (endValue FineGeometry.Nine.source 7 31232)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b31232k7 := input (q:=9) (k:=7) (t:=31232) (by decide) FineGeometry.Nine.source eb31232k7 vb31232k7 (by decide +kernel)
private noncomputable abbrev originalhb31232k7 := coarsen b31232k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb31232k7 : Cache (originalhb31232k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb31232k7 : Cache (originalhb31232k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb31232k7 := memo originalhb31232k7 ehb31232k7 vhb31232k7
private noncomputable abbrev originalub31232k7 := coarsen hb31232k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub31232k7 : Cache (originalub31232k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub31232k7 : Cache (originalub31232k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub31232k7 := memo originalub31232k7 eub31232k7 vub31232k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb31360k6 : Cache ((collect FineGeometry.Nine.source 6 31360).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb31360k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 31360)) eb31360k6.val (endValue FineGeometry.Nine.source 6 31360)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b31360k6 := input (q:=9) (k:=6) (t:=31360) (by decide) FineGeometry.Nine.source eb31360k6 vb31360k6 (by decide +kernel)
private noncomputable abbrev originalhb31360k6 := coarsen b31360k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb31360k6 : Cache (originalhb31360k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb31360k6 : Cache (originalhb31360k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb31360k6 := memo originalhb31360k6 ehb31360k6 vhb31360k6
private noncomputable abbrev originalub31360k6 := coarsen hb31360k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub31360k6 : Cache (originalub31360k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub31360k6 : Cache (originalub31360k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub31360k6 := memo originalub31360k6 eub31360k6 vub31360k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb31424k6 : Cache ((collect FineGeometry.Nine.source 6 31424).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb31424k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 31424)) eb31424k6.val (endValue FineGeometry.Nine.source 6 31424)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b31424k6 := input (q:=9) (k:=6) (t:=31424) (by decide) FineGeometry.Nine.source eb31424k6 vb31424k6 (by decide +kernel)
private noncomputable abbrev originalhb31424k6 := coarsen b31424k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb31424k6 : Cache (originalhb31424k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb31424k6 : Cache (originalhb31424k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb31424k6 := memo originalhb31424k6 ehb31424k6 vhb31424k6
private noncomputable abbrev originalub31424k6 := coarsen hb31424k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub31424k6 : Cache (originalub31424k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub31424k6 : Cache (originalub31424k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub31424k6 := memo originalub31424k6 eub31424k6 vub31424k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb31488k6 : Cache ((collect FineGeometry.Nine.source 6 31488).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb31488k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 31488)) eb31488k6.val (endValue FineGeometry.Nine.source 6 31488)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b31488k6 := input (q:=9) (k:=6) (t:=31488) (by decide) FineGeometry.Nine.source eb31488k6 vb31488k6 (by decide +kernel)
private noncomputable abbrev originalhb31488k6 := coarsen b31488k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb31488k6 : Cache (originalhb31488k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb31488k6 : Cache (originalhb31488k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb31488k6 := memo originalhb31488k6 ehb31488k6 vhb31488k6
private noncomputable abbrev originalub31488k6 := coarsen hb31488k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub31488k6 : Cache (originalub31488k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub31488k6 : Cache (originalub31488k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub31488k6 := memo originalub31488k6 eub31488k6 vub31488k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb31552k6 : Cache ((collect FineGeometry.Nine.source 6 31552).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb31552k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 31552)) eb31552k6.val (endValue FineGeometry.Nine.source 6 31552)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b31552k6 := input (q:=9) (k:=6) (t:=31552) (by decide) FineGeometry.Nine.source eb31552k6 vb31552k6 (by decide +kernel)
private noncomputable abbrev originalhb31552k6 := coarsen b31552k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb31552k6 : Cache (originalhb31552k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb31552k6 : Cache (originalhb31552k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb31552k6 := memo originalhb31552k6 ehb31552k6 vhb31552k6
private noncomputable abbrev originalub31552k6 := coarsen hb31552k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub31552k6 : Cache (originalub31552k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub31552k6 : Cache (originalub31552k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub31552k6 := memo originalub31552k6 eub31552k6 vub31552k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb31616k6 : Cache ((collect FineGeometry.Nine.source 6 31616).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb31616k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 31616)) eb31616k6.val (endValue FineGeometry.Nine.source 6 31616)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b31616k6 := input (q:=9) (k:=6) (t:=31616) (by decide) FineGeometry.Nine.source eb31616k6 vb31616k6 (by decide +kernel)
private noncomputable abbrev originalhb31616k6 := coarsen b31616k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb31616k6 : Cache (originalhb31616k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb31616k6 : Cache (originalhb31616k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb31616k6 := memo originalhb31616k6 ehb31616k6 vhb31616k6
private noncomputable abbrev originalub31616k6 := coarsen hb31616k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub31616k6 : Cache (originalub31616k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub31616k6 : Cache (originalub31616k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub31616k6 := memo originalub31616k6 eub31616k6 vub31616k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb31680k6 : Cache ((collect FineGeometry.Nine.source 6 31680).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb31680k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 31680)) eb31680k6.val (endValue FineGeometry.Nine.source 6 31680)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b31680k6 := input (q:=9) (k:=6) (t:=31680) (by decide) FineGeometry.Nine.source eb31680k6 vb31680k6 (by decide +kernel)
private noncomputable abbrev originalhb31680k6 := coarsen b31680k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb31680k6 : Cache (originalhb31680k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb31680k6 : Cache (originalhb31680k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb31680k6 := memo originalhb31680k6 ehb31680k6 vhb31680k6
private noncomputable abbrev originalub31680k6 := coarsen hb31680k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub31680k6 : Cache (originalub31680k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub31680k6 : Cache (originalub31680k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub31680k6 := memo originalub31680k6 eub31680k6 vub31680k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb31744k6 : Cache ((collect FineGeometry.Nine.source 6 31744).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb31744k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 31744)) eb31744k6.val (endValue FineGeometry.Nine.source 6 31744)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b31744k6 := input (q:=9) (k:=6) (t:=31744) (by decide) FineGeometry.Nine.source eb31744k6 vb31744k6 (by decide +kernel)
private noncomputable abbrev originalhb31744k6 := coarsen b31744k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb31744k6 : Cache (originalhb31744k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb31744k6 : Cache (originalhb31744k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb31744k6 := memo originalhb31744k6 ehb31744k6 vhb31744k6
private noncomputable abbrev originalub31744k6 := coarsen hb31744k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub31744k6 : Cache (originalub31744k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub31744k6 : Cache (originalub31744k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub31744k6 := memo originalub31744k6 eub31744k6 vub31744k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb31808k6 : Cache ((collect FineGeometry.Nine.source 6 31808).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb31808k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 31808)) eb31808k6.val (endValue FineGeometry.Nine.source 6 31808)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b31808k6 := input (q:=9) (k:=6) (t:=31808) (by decide) FineGeometry.Nine.source eb31808k6 vb31808k6 (by decide +kernel)
private noncomputable abbrev originalhb31808k6 := coarsen b31808k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb31808k6 : Cache (originalhb31808k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb31808k6 : Cache (originalhb31808k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb31808k6 := memo originalhb31808k6 ehb31808k6 vhb31808k6
private noncomputable abbrev originalub31808k6 := coarsen hb31808k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub31808k6 : Cache (originalub31808k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub31808k6 : Cache (originalub31808k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub31808k6 := memo originalub31808k6 eub31808k6 vub31808k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb31872k6 : Cache ((collect FineGeometry.Nine.source 6 31872).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb31872k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 31872)) eb31872k6.val (endValue FineGeometry.Nine.source 6 31872)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b31872k6 := input (q:=9) (k:=6) (t:=31872) (by decide) FineGeometry.Nine.source eb31872k6 vb31872k6 (by decide +kernel)
private noncomputable abbrev originalhb31872k6 := coarsen b31872k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb31872k6 : Cache (originalhb31872k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb31872k6 : Cache (originalhb31872k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb31872k6 := memo originalhb31872k6 ehb31872k6 vhb31872k6
private noncomputable abbrev originalub31872k6 := coarsen hb31872k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub31872k6 : Cache (originalub31872k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub31872k6 : Cache (originalub31872k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub31872k6 := memo originalub31872k6 eub31872k6 vub31872k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb31936k6 : Cache ((collect FineGeometry.Nine.source 6 31936).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb31936k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 31936)) eb31936k6.val (endValue FineGeometry.Nine.source 6 31936)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b31936k6 := input (q:=9) (k:=6) (t:=31936) (by decide) FineGeometry.Nine.source eb31936k6 vb31936k6 (by decide +kernel)
private noncomputable abbrev originalhb31936k6 := coarsen b31936k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb31936k6 : Cache (originalhb31936k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb31936k6 : Cache (originalhb31936k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb31936k6 := memo originalhb31936k6 ehb31936k6 vhb31936k6
private noncomputable abbrev originalub31936k6 := coarsen hb31936k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub31936k6 : Cache (originalub31936k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub31936k6 : Cache (originalub31936k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub31936k6 := memo originalub31936k6 eub31936k6 vub31936k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32000k6 : Cache ((collect FineGeometry.Nine.source 6 32000).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32000k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 32000)) eb32000k6.val (endValue FineGeometry.Nine.source 6 32000)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32000k6 := input (q:=9) (k:=6) (t:=32000) (by decide) FineGeometry.Nine.source eb32000k6 vb32000k6 (by decide +kernel)
private noncomputable abbrev originalhb32000k6 := coarsen b32000k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32000k6 : Cache (originalhb32000k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32000k6 : Cache (originalhb32000k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32000k6 := memo originalhb32000k6 ehb32000k6 vhb32000k6
private noncomputable abbrev originalub32000k6 := coarsen hb32000k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32000k6 : Cache (originalub32000k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32000k6 : Cache (originalub32000k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32000k6 := memo originalub32000k6 eub32000k6 vub32000k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32064k6 : Cache ((collect FineGeometry.Nine.source 6 32064).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32064k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 32064)) eb32064k6.val (endValue FineGeometry.Nine.source 6 32064)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32064k6 := input (q:=9) (k:=6) (t:=32064) (by decide) FineGeometry.Nine.source eb32064k6 vb32064k6 (by decide +kernel)
private noncomputable abbrev originalhb32064k6 := coarsen b32064k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32064k6 : Cache (originalhb32064k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32064k6 : Cache (originalhb32064k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32064k6 := memo originalhb32064k6 ehb32064k6 vhb32064k6
private noncomputable abbrev originalub32064k6 := coarsen hb32064k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32064k6 : Cache (originalub32064k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32064k6 : Cache (originalub32064k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32064k6 := memo originalub32064k6 eub32064k6 vub32064k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32128k6 : Cache ((collect FineGeometry.Nine.source 6 32128).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32128k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 32128)) eb32128k6.val (endValue FineGeometry.Nine.source 6 32128)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32128k6 := input (q:=9) (k:=6) (t:=32128) (by decide) FineGeometry.Nine.source eb32128k6 vb32128k6 (by decide +kernel)
private noncomputable abbrev originalhb32128k6 := coarsen b32128k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32128k6 : Cache (originalhb32128k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32128k6 : Cache (originalhb32128k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32128k6 := memo originalhb32128k6 ehb32128k6 vhb32128k6
private noncomputable abbrev originalub32128k6 := coarsen hb32128k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32128k6 : Cache (originalub32128k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32128k6 : Cache (originalub32128k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32128k6 := memo originalub32128k6 eub32128k6 vub32128k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32192k6 : Cache ((collect FineGeometry.Nine.source 6 32192).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32192k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 32192)) eb32192k6.val (endValue FineGeometry.Nine.source 6 32192)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32192k6 := input (q:=9) (k:=6) (t:=32192) (by decide) FineGeometry.Nine.source eb32192k6 vb32192k6 (by decide +kernel)
private noncomputable abbrev originalhb32192k6 := coarsen b32192k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32192k6 : Cache (originalhb32192k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32192k6 : Cache (originalhb32192k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32192k6 := memo originalhb32192k6 ehb32192k6 vhb32192k6
private noncomputable abbrev originalub32192k6 := coarsen hb32192k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32192k6 : Cache (originalub32192k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32192k6 : Cache (originalub32192k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32192k6 := memo originalub32192k6 eub32192k6 vub32192k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32256k6 : Cache ((collect FineGeometry.Nine.source 6 32256).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32256k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 32256)) eb32256k6.val (endValue FineGeometry.Nine.source 6 32256)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32256k6 := input (q:=9) (k:=6) (t:=32256) (by decide) FineGeometry.Nine.source eb32256k6 vb32256k6 (by decide +kernel)
private noncomputable abbrev originalhb32256k6 := coarsen b32256k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32256k6 : Cache (originalhb32256k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32256k6 : Cache (originalhb32256k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32256k6 := memo originalhb32256k6 ehb32256k6 vhb32256k6
private noncomputable abbrev originalub32256k6 := coarsen hb32256k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32256k6 : Cache (originalub32256k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32256k6 : Cache (originalub32256k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32256k6 := memo originalub32256k6 eub32256k6 vub32256k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32320k6 : Cache ((collect FineGeometry.Nine.source 6 32320).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32320k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 32320)) eb32320k6.val (endValue FineGeometry.Nine.source 6 32320)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32320k6 := input (q:=9) (k:=6) (t:=32320) (by decide) FineGeometry.Nine.source eb32320k6 vb32320k6 (by decide +kernel)
private noncomputable abbrev originalhb32320k6 := coarsen b32320k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32320k6 : Cache (originalhb32320k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32320k6 : Cache (originalhb32320k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32320k6 := memo originalhb32320k6 ehb32320k6 vhb32320k6
private noncomputable abbrev originalub32320k6 := coarsen hb32320k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32320k6 : Cache (originalub32320k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32320k6 : Cache (originalub32320k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32320k6 := memo originalub32320k6 eub32320k6 vub32320k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32384k6 : Cache ((collect FineGeometry.Nine.source 6 32384).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32384k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 32384)) eb32384k6.val (endValue FineGeometry.Nine.source 6 32384)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32384k6 := input (q:=9) (k:=6) (t:=32384) (by decide) FineGeometry.Nine.source eb32384k6 vb32384k6 (by decide +kernel)
private noncomputable abbrev originalhb32384k6 := coarsen b32384k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32384k6 : Cache (originalhb32384k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32384k6 : Cache (originalhb32384k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32384k6 := memo originalhb32384k6 ehb32384k6 vhb32384k6
private noncomputable abbrev originalub32384k6 := coarsen hb32384k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32384k6 : Cache (originalub32384k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32384k6 : Cache (originalub32384k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32384k6 := memo originalub32384k6 eub32384k6 vub32384k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32448k6 : Cache ((collect FineGeometry.Nine.source 6 32448).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32448k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 32448)) eb32448k6.val (endValue FineGeometry.Nine.source 6 32448)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32448k6 := input (q:=9) (k:=6) (t:=32448) (by decide) FineGeometry.Nine.source eb32448k6 vb32448k6 (by decide +kernel)
private noncomputable abbrev originalhb32448k6 := coarsen b32448k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32448k6 : Cache (originalhb32448k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32448k6 : Cache (originalhb32448k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32448k6 := memo originalhb32448k6 ehb32448k6 vhb32448k6
private noncomputable abbrev originalub32448k6 := coarsen hb32448k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32448k6 : Cache (originalub32448k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32448k6 : Cache (originalub32448k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32448k6 := memo originalub32448k6 eub32448k6 vub32448k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32512k6 : Cache ((collect FineGeometry.Nine.source 6 32512).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32512k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 32512)) eb32512k6.val (endValue FineGeometry.Nine.source 6 32512)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32512k6 := input (q:=9) (k:=6) (t:=32512) (by decide) FineGeometry.Nine.source eb32512k6 vb32512k6 (by decide +kernel)
private noncomputable abbrev originalhb32512k6 := coarsen b32512k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32512k6 : Cache (originalhb32512k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32512k6 : Cache (originalhb32512k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32512k6 := memo originalhb32512k6 ehb32512k6 vhb32512k6
private noncomputable abbrev originalub32512k6 := coarsen hb32512k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32512k6 : Cache (originalub32512k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32512k6 : Cache (originalub32512k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32512k6 := memo originalub32512k6 eub32512k6 vub32512k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32576k6 : Cache ((collect FineGeometry.Nine.source 6 32576).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32576k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 32576)) eb32576k6.val (endValue FineGeometry.Nine.source 6 32576)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32576k6 := input (q:=9) (k:=6) (t:=32576) (by decide) FineGeometry.Nine.source eb32576k6 vb32576k6 (by decide +kernel)
private noncomputable abbrev originalhb32576k6 := coarsen b32576k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32576k6 : Cache (originalhb32576k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32576k6 : Cache (originalhb32576k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32576k6 := memo originalhb32576k6 ehb32576k6 vhb32576k6
private noncomputable abbrev originalub32576k6 := coarsen hb32576k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32576k6 : Cache (originalub32576k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32576k6 : Cache (originalub32576k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32576k6 := memo originalub32576k6 eub32576k6 vub32576k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32640k6 : Cache ((collect FineGeometry.Nine.source 6 32640).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32640k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 32640)) eb32640k6.val (endValue FineGeometry.Nine.source 6 32640)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32640k6 := input (q:=9) (k:=6) (t:=32640) (by decide) FineGeometry.Nine.source eb32640k6 vb32640k6 (by decide +kernel)
private noncomputable abbrev originalhb32640k6 := coarsen b32640k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32640k6 : Cache (originalhb32640k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32640k6 : Cache (originalhb32640k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32640k6 := memo originalhb32640k6 ehb32640k6 vhb32640k6
private noncomputable abbrev originalub32640k6 := coarsen hb32640k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32640k6 : Cache (originalub32640k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32640k6 : Cache (originalub32640k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32640k6 := memo originalub32640k6 eub32640k6 vub32640k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32704k6 : Cache ((collect FineGeometry.Nine.source 6 32704).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32704k6 : Cache (flagWord (8+6) (wordWidth 9 (endValue FineGeometry.Nine.source 6 32704)) eb32704k6.val (endValue FineGeometry.Nine.source 6 32704)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32704k6 := input (q:=9) (k:=6) (t:=32704) (by decide) FineGeometry.Nine.source eb32704k6 vb32704k6 (by decide +kernel)
private noncomputable abbrev originalhb32704k6 := coarsen b32704k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32704k6 : Cache (originalhb32704k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32704k6 : Cache (originalhb32704k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32704k6 := memo originalhb32704k6 ehb32704k6 vhb32704k6
private noncomputable abbrev originalub32704k6 := coarsen hb32704k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32704k6 : Cache (originalub32704k6.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32704k6 : Cache (originalub32704k6.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32704k6 := memo originalub32704k6 eub32704k6 vub32704k6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32768k5 : Cache ((collect FineGeometry.Nine.source 5 32768).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32768k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 32768)) eb32768k5.val (endValue FineGeometry.Nine.source 5 32768)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32768k5 := input (q:=9) (k:=5) (t:=32768) (by decide) FineGeometry.Nine.source eb32768k5 vb32768k5 (by decide +kernel)
private noncomputable abbrev originalhb32768k5 := coarsen b32768k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32768k5 : Cache (originalhb32768k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32768k5 : Cache (originalhb32768k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32768k5 := memo originalhb32768k5 ehb32768k5 vhb32768k5
private noncomputable abbrev originalub32768k5 := coarsen hb32768k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32768k5 : Cache (originalub32768k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32768k5 : Cache (originalub32768k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32768k5 := memo originalub32768k5 eub32768k5 vub32768k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32800k5 : Cache ((collect FineGeometry.Nine.source 5 32800).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32800k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 32800)) eb32800k5.val (endValue FineGeometry.Nine.source 5 32800)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32800k5 := input (q:=9) (k:=5) (t:=32800) (by decide) FineGeometry.Nine.source eb32800k5 vb32800k5 (by decide +kernel)
private noncomputable abbrev originalhb32800k5 := coarsen b32800k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32800k5 : Cache (originalhb32800k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32800k5 : Cache (originalhb32800k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32800k5 := memo originalhb32800k5 ehb32800k5 vhb32800k5
private noncomputable abbrev originalub32800k5 := coarsen hb32800k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32800k5 : Cache (originalub32800k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32800k5 : Cache (originalub32800k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32800k5 := memo originalub32800k5 eub32800k5 vub32800k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32832k5 : Cache ((collect FineGeometry.Nine.source 5 32832).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32832k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 32832)) eb32832k5.val (endValue FineGeometry.Nine.source 5 32832)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32832k5 := input (q:=9) (k:=5) (t:=32832) (by decide) FineGeometry.Nine.source eb32832k5 vb32832k5 (by decide +kernel)
private noncomputable abbrev originalhb32832k5 := coarsen b32832k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32832k5 : Cache (originalhb32832k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32832k5 : Cache (originalhb32832k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32832k5 := memo originalhb32832k5 ehb32832k5 vhb32832k5
private noncomputable abbrev originalub32832k5 := coarsen hb32832k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32832k5 : Cache (originalub32832k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32832k5 : Cache (originalub32832k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32832k5 := memo originalub32832k5 eub32832k5 vub32832k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32864k5 : Cache ((collect FineGeometry.Nine.source 5 32864).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32864k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 32864)) eb32864k5.val (endValue FineGeometry.Nine.source 5 32864)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32864k5 := input (q:=9) (k:=5) (t:=32864) (by decide) FineGeometry.Nine.source eb32864k5 vb32864k5 (by decide +kernel)
private noncomputable abbrev originalhb32864k5 := coarsen b32864k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32864k5 : Cache (originalhb32864k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32864k5 : Cache (originalhb32864k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32864k5 := memo originalhb32864k5 ehb32864k5 vhb32864k5
private noncomputable abbrev originalub32864k5 := coarsen hb32864k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32864k5 : Cache (originalub32864k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32864k5 : Cache (originalub32864k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32864k5 := memo originalub32864k5 eub32864k5 vub32864k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32896k5 : Cache ((collect FineGeometry.Nine.source 5 32896).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32896k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 32896)) eb32896k5.val (endValue FineGeometry.Nine.source 5 32896)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32896k5 := input (q:=9) (k:=5) (t:=32896) (by decide) FineGeometry.Nine.source eb32896k5 vb32896k5 (by decide +kernel)
private noncomputable abbrev originalhb32896k5 := coarsen b32896k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32896k5 : Cache (originalhb32896k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32896k5 : Cache (originalhb32896k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32896k5 := memo originalhb32896k5 ehb32896k5 vhb32896k5
private noncomputable abbrev originalub32896k5 := coarsen hb32896k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32896k5 : Cache (originalub32896k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32896k5 : Cache (originalub32896k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32896k5 := memo originalub32896k5 eub32896k5 vub32896k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32928k5 : Cache ((collect FineGeometry.Nine.source 5 32928).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32928k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 32928)) eb32928k5.val (endValue FineGeometry.Nine.source 5 32928)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32928k5 := input (q:=9) (k:=5) (t:=32928) (by decide) FineGeometry.Nine.source eb32928k5 vb32928k5 (by decide +kernel)
private noncomputable abbrev originalhb32928k5 := coarsen b32928k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32928k5 : Cache (originalhb32928k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32928k5 : Cache (originalhb32928k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32928k5 := memo originalhb32928k5 ehb32928k5 vhb32928k5
private noncomputable abbrev originalub32928k5 := coarsen hb32928k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32928k5 : Cache (originalub32928k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32928k5 : Cache (originalub32928k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32928k5 := memo originalub32928k5 eub32928k5 vub32928k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32960k5 : Cache ((collect FineGeometry.Nine.source 5 32960).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32960k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 32960)) eb32960k5.val (endValue FineGeometry.Nine.source 5 32960)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32960k5 := input (q:=9) (k:=5) (t:=32960) (by decide) FineGeometry.Nine.source eb32960k5 vb32960k5 (by decide +kernel)
private noncomputable abbrev originalhb32960k5 := coarsen b32960k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32960k5 : Cache (originalhb32960k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32960k5 : Cache (originalhb32960k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32960k5 := memo originalhb32960k5 ehb32960k5 vhb32960k5
private noncomputable abbrev originalub32960k5 := coarsen hb32960k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32960k5 : Cache (originalub32960k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32960k5 : Cache (originalub32960k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32960k5 := memo originalub32960k5 eub32960k5 vub32960k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb32992k5 : Cache ((collect FineGeometry.Nine.source 5 32992).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32992k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 32992)) eb32992k5.val (endValue FineGeometry.Nine.source 5 32992)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32992k5 := input (q:=9) (k:=5) (t:=32992) (by decide) FineGeometry.Nine.source eb32992k5 vb32992k5 (by decide +kernel)
private noncomputable abbrev originalhb32992k5 := coarsen b32992k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb32992k5 : Cache (originalhb32992k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb32992k5 : Cache (originalhb32992k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb32992k5 := memo originalhb32992k5 ehb32992k5 vhb32992k5
private noncomputable abbrev originalub32992k5 := coarsen hb32992k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub32992k5 : Cache (originalub32992k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub32992k5 : Cache (originalub32992k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub32992k5 := memo originalub32992k5 eub32992k5 vub32992k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33024k5 : Cache ((collect FineGeometry.Nine.source 5 33024).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33024k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33024)) eb33024k5.val (endValue FineGeometry.Nine.source 5 33024)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33024k5 := input (q:=9) (k:=5) (t:=33024) (by decide) FineGeometry.Nine.source eb33024k5 vb33024k5 (by decide +kernel)
private noncomputable abbrev originalhb33024k5 := coarsen b33024k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33024k5 : Cache (originalhb33024k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33024k5 : Cache (originalhb33024k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33024k5 := memo originalhb33024k5 ehb33024k5 vhb33024k5
private noncomputable abbrev originalub33024k5 := coarsen hb33024k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33024k5 : Cache (originalub33024k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33024k5 : Cache (originalub33024k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33024k5 := memo originalub33024k5 eub33024k5 vub33024k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33056k5 : Cache ((collect FineGeometry.Nine.source 5 33056).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33056k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33056)) eb33056k5.val (endValue FineGeometry.Nine.source 5 33056)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33056k5 := input (q:=9) (k:=5) (t:=33056) (by decide) FineGeometry.Nine.source eb33056k5 vb33056k5 (by decide +kernel)
private noncomputable abbrev originalhb33056k5 := coarsen b33056k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33056k5 : Cache (originalhb33056k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33056k5 : Cache (originalhb33056k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33056k5 := memo originalhb33056k5 ehb33056k5 vhb33056k5
private noncomputable abbrev originalub33056k5 := coarsen hb33056k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33056k5 : Cache (originalub33056k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33056k5 : Cache (originalub33056k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33056k5 := memo originalub33056k5 eub33056k5 vub33056k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33088k5 : Cache ((collect FineGeometry.Nine.source 5 33088).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33088k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33088)) eb33088k5.val (endValue FineGeometry.Nine.source 5 33088)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33088k5 := input (q:=9) (k:=5) (t:=33088) (by decide) FineGeometry.Nine.source eb33088k5 vb33088k5 (by decide +kernel)
private noncomputable abbrev originalhb33088k5 := coarsen b33088k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33088k5 : Cache (originalhb33088k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33088k5 : Cache (originalhb33088k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33088k5 := memo originalhb33088k5 ehb33088k5 vhb33088k5
private noncomputable abbrev originalub33088k5 := coarsen hb33088k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33088k5 : Cache (originalub33088k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33088k5 : Cache (originalub33088k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33088k5 := memo originalub33088k5 eub33088k5 vub33088k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33120k5 : Cache ((collect FineGeometry.Nine.source 5 33120).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33120k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33120)) eb33120k5.val (endValue FineGeometry.Nine.source 5 33120)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33120k5 := input (q:=9) (k:=5) (t:=33120) (by decide) FineGeometry.Nine.source eb33120k5 vb33120k5 (by decide +kernel)
private noncomputable abbrev originalhb33120k5 := coarsen b33120k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33120k5 : Cache (originalhb33120k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33120k5 : Cache (originalhb33120k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33120k5 := memo originalhb33120k5 ehb33120k5 vhb33120k5
private noncomputable abbrev originalub33120k5 := coarsen hb33120k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33120k5 : Cache (originalub33120k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33120k5 : Cache (originalub33120k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33120k5 := memo originalub33120k5 eub33120k5 vub33120k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33152k5 : Cache ((collect FineGeometry.Nine.source 5 33152).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33152k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33152)) eb33152k5.val (endValue FineGeometry.Nine.source 5 33152)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33152k5 := input (q:=9) (k:=5) (t:=33152) (by decide) FineGeometry.Nine.source eb33152k5 vb33152k5 (by decide +kernel)
private noncomputable abbrev originalhb33152k5 := coarsen b33152k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33152k5 : Cache (originalhb33152k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33152k5 : Cache (originalhb33152k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33152k5 := memo originalhb33152k5 ehb33152k5 vhb33152k5
private noncomputable abbrev originalub33152k5 := coarsen hb33152k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33152k5 : Cache (originalub33152k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33152k5 : Cache (originalub33152k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33152k5 := memo originalub33152k5 eub33152k5 vub33152k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33184k5 : Cache ((collect FineGeometry.Nine.source 5 33184).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33184k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33184)) eb33184k5.val (endValue FineGeometry.Nine.source 5 33184)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33184k5 := input (q:=9) (k:=5) (t:=33184) (by decide) FineGeometry.Nine.source eb33184k5 vb33184k5 (by decide +kernel)
private noncomputable abbrev originalhb33184k5 := coarsen b33184k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33184k5 : Cache (originalhb33184k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33184k5 : Cache (originalhb33184k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33184k5 := memo originalhb33184k5 ehb33184k5 vhb33184k5
private noncomputable abbrev originalub33184k5 := coarsen hb33184k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33184k5 : Cache (originalub33184k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33184k5 : Cache (originalub33184k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33184k5 := memo originalub33184k5 eub33184k5 vub33184k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33216k5 : Cache ((collect FineGeometry.Nine.source 5 33216).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33216k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33216)) eb33216k5.val (endValue FineGeometry.Nine.source 5 33216)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33216k5 := input (q:=9) (k:=5) (t:=33216) (by decide) FineGeometry.Nine.source eb33216k5 vb33216k5 (by decide +kernel)
private noncomputable abbrev originalhb33216k5 := coarsen b33216k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33216k5 : Cache (originalhb33216k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33216k5 : Cache (originalhb33216k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33216k5 := memo originalhb33216k5 ehb33216k5 vhb33216k5
private noncomputable abbrev originalub33216k5 := coarsen hb33216k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33216k5 : Cache (originalub33216k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33216k5 : Cache (originalub33216k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33216k5 := memo originalub33216k5 eub33216k5 vub33216k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33248k5 : Cache ((collect FineGeometry.Nine.source 5 33248).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33248k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33248)) eb33248k5.val (endValue FineGeometry.Nine.source 5 33248)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33248k5 := input (q:=9) (k:=5) (t:=33248) (by decide) FineGeometry.Nine.source eb33248k5 vb33248k5 (by decide +kernel)
private noncomputable abbrev originalhb33248k5 := coarsen b33248k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33248k5 : Cache (originalhb33248k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33248k5 : Cache (originalhb33248k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33248k5 := memo originalhb33248k5 ehb33248k5 vhb33248k5
private noncomputable abbrev originalub33248k5 := coarsen hb33248k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33248k5 : Cache (originalub33248k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33248k5 : Cache (originalub33248k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33248k5 := memo originalub33248k5 eub33248k5 vub33248k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33280k5 : Cache ((collect FineGeometry.Nine.source 5 33280).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33280k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33280)) eb33280k5.val (endValue FineGeometry.Nine.source 5 33280)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33280k5 := input (q:=9) (k:=5) (t:=33280) (by decide) FineGeometry.Nine.source eb33280k5 vb33280k5 (by decide +kernel)
private noncomputable abbrev originalhb33280k5 := coarsen b33280k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33280k5 : Cache (originalhb33280k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33280k5 : Cache (originalhb33280k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33280k5 := memo originalhb33280k5 ehb33280k5 vhb33280k5
private noncomputable abbrev originalub33280k5 := coarsen hb33280k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33280k5 : Cache (originalub33280k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33280k5 : Cache (originalub33280k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33280k5 := memo originalub33280k5 eub33280k5 vub33280k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33312k5 : Cache ((collect FineGeometry.Nine.source 5 33312).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33312k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33312)) eb33312k5.val (endValue FineGeometry.Nine.source 5 33312)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33312k5 := input (q:=9) (k:=5) (t:=33312) (by decide) FineGeometry.Nine.source eb33312k5 vb33312k5 (by decide +kernel)
private noncomputable abbrev originalhb33312k5 := coarsen b33312k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33312k5 : Cache (originalhb33312k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33312k5 : Cache (originalhb33312k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33312k5 := memo originalhb33312k5 ehb33312k5 vhb33312k5
private noncomputable abbrev originalub33312k5 := coarsen hb33312k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33312k5 : Cache (originalub33312k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33312k5 : Cache (originalub33312k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33312k5 := memo originalub33312k5 eub33312k5 vub33312k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33344k5 : Cache ((collect FineGeometry.Nine.source 5 33344).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33344k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33344)) eb33344k5.val (endValue FineGeometry.Nine.source 5 33344)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33344k5 := input (q:=9) (k:=5) (t:=33344) (by decide) FineGeometry.Nine.source eb33344k5 vb33344k5 (by decide +kernel)
private noncomputable abbrev originalhb33344k5 := coarsen b33344k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33344k5 : Cache (originalhb33344k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33344k5 : Cache (originalhb33344k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33344k5 := memo originalhb33344k5 ehb33344k5 vhb33344k5
private noncomputable abbrev originalub33344k5 := coarsen hb33344k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33344k5 : Cache (originalub33344k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33344k5 : Cache (originalub33344k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33344k5 := memo originalub33344k5 eub33344k5 vub33344k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33376k5 : Cache ((collect FineGeometry.Nine.source 5 33376).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33376k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33376)) eb33376k5.val (endValue FineGeometry.Nine.source 5 33376)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33376k5 := input (q:=9) (k:=5) (t:=33376) (by decide) FineGeometry.Nine.source eb33376k5 vb33376k5 (by decide +kernel)
private noncomputable abbrev originalhb33376k5 := coarsen b33376k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33376k5 : Cache (originalhb33376k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33376k5 : Cache (originalhb33376k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33376k5 := memo originalhb33376k5 ehb33376k5 vhb33376k5
private noncomputable abbrev originalub33376k5 := coarsen hb33376k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33376k5 : Cache (originalub33376k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33376k5 : Cache (originalub33376k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33376k5 := memo originalub33376k5 eub33376k5 vub33376k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33408k5 : Cache ((collect FineGeometry.Nine.source 5 33408).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33408k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33408)) eb33408k5.val (endValue FineGeometry.Nine.source 5 33408)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33408k5 := input (q:=9) (k:=5) (t:=33408) (by decide) FineGeometry.Nine.source eb33408k5 vb33408k5 (by decide +kernel)
private noncomputable abbrev originalhb33408k5 := coarsen b33408k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33408k5 : Cache (originalhb33408k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33408k5 : Cache (originalhb33408k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33408k5 := memo originalhb33408k5 ehb33408k5 vhb33408k5
private noncomputable abbrev originalub33408k5 := coarsen hb33408k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33408k5 : Cache (originalub33408k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33408k5 : Cache (originalub33408k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33408k5 := memo originalub33408k5 eub33408k5 vub33408k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33440k5 : Cache ((collect FineGeometry.Nine.source 5 33440).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33440k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33440)) eb33440k5.val (endValue FineGeometry.Nine.source 5 33440)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33440k5 := input (q:=9) (k:=5) (t:=33440) (by decide) FineGeometry.Nine.source eb33440k5 vb33440k5 (by decide +kernel)
private noncomputable abbrev originalhb33440k5 := coarsen b33440k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33440k5 : Cache (originalhb33440k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33440k5 : Cache (originalhb33440k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33440k5 := memo originalhb33440k5 ehb33440k5 vhb33440k5
private noncomputable abbrev originalub33440k5 := coarsen hb33440k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33440k5 : Cache (originalub33440k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33440k5 : Cache (originalub33440k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33440k5 := memo originalub33440k5 eub33440k5 vub33440k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33472k5 : Cache ((collect FineGeometry.Nine.source 5 33472).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33472k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33472)) eb33472k5.val (endValue FineGeometry.Nine.source 5 33472)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33472k5 := input (q:=9) (k:=5) (t:=33472) (by decide) FineGeometry.Nine.source eb33472k5 vb33472k5 (by decide +kernel)
private noncomputable abbrev originalhb33472k5 := coarsen b33472k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33472k5 : Cache (originalhb33472k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33472k5 : Cache (originalhb33472k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33472k5 := memo originalhb33472k5 ehb33472k5 vhb33472k5
private noncomputable abbrev originalub33472k5 := coarsen hb33472k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33472k5 : Cache (originalub33472k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33472k5 : Cache (originalub33472k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33472k5 := memo originalub33472k5 eub33472k5 vub33472k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33504k5 : Cache ((collect FineGeometry.Nine.source 5 33504).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33504k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33504)) eb33504k5.val (endValue FineGeometry.Nine.source 5 33504)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33504k5 := input (q:=9) (k:=5) (t:=33504) (by decide) FineGeometry.Nine.source eb33504k5 vb33504k5 (by decide +kernel)
private noncomputable abbrev originalhb33504k5 := coarsen b33504k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33504k5 : Cache (originalhb33504k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33504k5 : Cache (originalhb33504k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33504k5 := memo originalhb33504k5 ehb33504k5 vhb33504k5
private noncomputable abbrev originalub33504k5 := coarsen hb33504k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33504k5 : Cache (originalub33504k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33504k5 : Cache (originalub33504k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33504k5 := memo originalub33504k5 eub33504k5 vub33504k5

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33536k5 : Cache ((collect FineGeometry.Nine.source 5 33536).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33536k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33536)) eb33536k5.val (endValue FineGeometry.Nine.source 5 33536)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33536k5 := input (q:=9) (k:=5) (t:=33536) (by decide) FineGeometry.Nine.source eb33536k5 vb33536k5 (by decide +kernel)
private noncomputable abbrev originalhb33536k5 := coarsen b33536k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33536k5 : Cache (originalhb33536k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33536k5 : Cache (originalhb33536k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33536k5 := memo originalhb33536k5 ehb33536k5 vhb33536k5
private noncomputable abbrev originalub33536k5 := coarsen hb33536k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33536k5 : Cache (originalub33536k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33536k5 : Cache (originalub33536k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33536k5 := memo originalub33536k5 eub33536k5 vub33536k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33568k5 : Cache ((collect FineGeometry.Nine.source 5 33568).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33568k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33568)) eb33568k5.val (endValue FineGeometry.Nine.source 5 33568)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33568k5 := input (q:=9) (k:=5) (t:=33568) (by decide) FineGeometry.Nine.source eb33568k5 vb33568k5 (by decide +kernel)
private noncomputable abbrev originalhb33568k5 := coarsen b33568k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33568k5 : Cache (originalhb33568k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33568k5 : Cache (originalhb33568k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33568k5 := memo originalhb33568k5 ehb33568k5 vhb33568k5
private noncomputable abbrev originalub33568k5 := coarsen hb33568k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33568k5 : Cache (originalub33568k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33568k5 : Cache (originalub33568k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33568k5 := memo originalub33568k5 eub33568k5 vub33568k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33600k5 : Cache ((collect FineGeometry.Nine.source 5 33600).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33600k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33600)) eb33600k5.val (endValue FineGeometry.Nine.source 5 33600)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33600k5 := input (q:=9) (k:=5) (t:=33600) (by decide) FineGeometry.Nine.source eb33600k5 vb33600k5 (by decide +kernel)
private noncomputable abbrev originalhb33600k5 := coarsen b33600k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33600k5 : Cache (originalhb33600k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33600k5 : Cache (originalhb33600k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33600k5 := memo originalhb33600k5 ehb33600k5 vhb33600k5
private noncomputable abbrev originalub33600k5 := coarsen hb33600k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33600k5 : Cache (originalub33600k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33600k5 : Cache (originalub33600k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33600k5 := memo originalub33600k5 eub33600k5 vub33600k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33632k5 : Cache ((collect FineGeometry.Nine.source 5 33632).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33632k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33632)) eb33632k5.val (endValue FineGeometry.Nine.source 5 33632)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33632k5 := input (q:=9) (k:=5) (t:=33632) (by decide) FineGeometry.Nine.source eb33632k5 vb33632k5 (by decide +kernel)
private noncomputable abbrev originalhb33632k5 := coarsen b33632k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33632k5 : Cache (originalhb33632k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33632k5 : Cache (originalhb33632k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33632k5 := memo originalhb33632k5 ehb33632k5 vhb33632k5
private noncomputable abbrev originalub33632k5 := coarsen hb33632k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33632k5 : Cache (originalub33632k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33632k5 : Cache (originalub33632k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33632k5 := memo originalub33632k5 eub33632k5 vub33632k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33664k5 : Cache ((collect FineGeometry.Nine.source 5 33664).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33664k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33664)) eb33664k5.val (endValue FineGeometry.Nine.source 5 33664)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33664k5 := input (q:=9) (k:=5) (t:=33664) (by decide) FineGeometry.Nine.source eb33664k5 vb33664k5 (by decide +kernel)
private noncomputable abbrev originalhb33664k5 := coarsen b33664k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33664k5 : Cache (originalhb33664k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33664k5 : Cache (originalhb33664k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33664k5 := memo originalhb33664k5 ehb33664k5 vhb33664k5
private noncomputable abbrev originalub33664k5 := coarsen hb33664k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33664k5 : Cache (originalub33664k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33664k5 : Cache (originalub33664k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33664k5 := memo originalub33664k5 eub33664k5 vub33664k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33696k5 : Cache ((collect FineGeometry.Nine.source 5 33696).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33696k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33696)) eb33696k5.val (endValue FineGeometry.Nine.source 5 33696)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33696k5 := input (q:=9) (k:=5) (t:=33696) (by decide) FineGeometry.Nine.source eb33696k5 vb33696k5 (by decide +kernel)
private noncomputable abbrev originalhb33696k5 := coarsen b33696k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33696k5 : Cache (originalhb33696k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33696k5 : Cache (originalhb33696k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33696k5 := memo originalhb33696k5 ehb33696k5 vhb33696k5
private noncomputable abbrev originalub33696k5 := coarsen hb33696k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33696k5 : Cache (originalub33696k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33696k5 : Cache (originalub33696k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33696k5 := memo originalub33696k5 eub33696k5 vub33696k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33728k5 : Cache ((collect FineGeometry.Nine.source 5 33728).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33728k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33728)) eb33728k5.val (endValue FineGeometry.Nine.source 5 33728)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33728k5 := input (q:=9) (k:=5) (t:=33728) (by decide) FineGeometry.Nine.source eb33728k5 vb33728k5 (by decide +kernel)
private noncomputable abbrev originalhb33728k5 := coarsen b33728k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33728k5 : Cache (originalhb33728k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33728k5 : Cache (originalhb33728k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33728k5 := memo originalhb33728k5 ehb33728k5 vhb33728k5
private noncomputable abbrev originalub33728k5 := coarsen hb33728k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33728k5 : Cache (originalub33728k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33728k5 : Cache (originalub33728k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33728k5 := memo originalub33728k5 eub33728k5 vub33728k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33760k5 : Cache ((collect FineGeometry.Nine.source 5 33760).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33760k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33760)) eb33760k5.val (endValue FineGeometry.Nine.source 5 33760)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33760k5 := input (q:=9) (k:=5) (t:=33760) (by decide) FineGeometry.Nine.source eb33760k5 vb33760k5 (by decide +kernel)
private noncomputable abbrev originalhb33760k5 := coarsen b33760k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33760k5 : Cache (originalhb33760k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33760k5 : Cache (originalhb33760k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33760k5 := memo originalhb33760k5 ehb33760k5 vhb33760k5
private noncomputable abbrev originalub33760k5 := coarsen hb33760k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33760k5 : Cache (originalub33760k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33760k5 : Cache (originalub33760k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33760k5 := memo originalub33760k5 eub33760k5 vub33760k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33792k5 : Cache ((collect FineGeometry.Nine.source 5 33792).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33792k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33792)) eb33792k5.val (endValue FineGeometry.Nine.source 5 33792)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33792k5 := input (q:=9) (k:=5) (t:=33792) (by decide) FineGeometry.Nine.source eb33792k5 vb33792k5 (by decide +kernel)
private noncomputable abbrev originalhb33792k5 := coarsen b33792k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33792k5 : Cache (originalhb33792k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33792k5 : Cache (originalhb33792k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33792k5 := memo originalhb33792k5 ehb33792k5 vhb33792k5
private noncomputable abbrev originalub33792k5 := coarsen hb33792k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33792k5 : Cache (originalub33792k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33792k5 : Cache (originalub33792k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33792k5 := memo originalub33792k5 eub33792k5 vub33792k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33824k5 : Cache ((collect FineGeometry.Nine.source 5 33824).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33824k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33824)) eb33824k5.val (endValue FineGeometry.Nine.source 5 33824)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33824k5 := input (q:=9) (k:=5) (t:=33824) (by decide) FineGeometry.Nine.source eb33824k5 vb33824k5 (by decide +kernel)
private noncomputable abbrev originalhb33824k5 := coarsen b33824k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33824k5 : Cache (originalhb33824k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33824k5 : Cache (originalhb33824k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33824k5 := memo originalhb33824k5 ehb33824k5 vhb33824k5
private noncomputable abbrev originalub33824k5 := coarsen hb33824k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33824k5 : Cache (originalub33824k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33824k5 : Cache (originalub33824k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33824k5 := memo originalub33824k5 eub33824k5 vub33824k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33856k5 : Cache ((collect FineGeometry.Nine.source 5 33856).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33856k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33856)) eb33856k5.val (endValue FineGeometry.Nine.source 5 33856)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33856k5 := input (q:=9) (k:=5) (t:=33856) (by decide) FineGeometry.Nine.source eb33856k5 vb33856k5 (by decide +kernel)
private noncomputable abbrev originalhb33856k5 := coarsen b33856k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33856k5 : Cache (originalhb33856k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33856k5 : Cache (originalhb33856k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33856k5 := memo originalhb33856k5 ehb33856k5 vhb33856k5
private noncomputable abbrev originalub33856k5 := coarsen hb33856k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33856k5 : Cache (originalub33856k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33856k5 : Cache (originalub33856k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33856k5 := memo originalub33856k5 eub33856k5 vub33856k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33888k5 : Cache ((collect FineGeometry.Nine.source 5 33888).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33888k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33888)) eb33888k5.val (endValue FineGeometry.Nine.source 5 33888)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33888k5 := input (q:=9) (k:=5) (t:=33888) (by decide) FineGeometry.Nine.source eb33888k5 vb33888k5 (by decide +kernel)
private noncomputable abbrev originalhb33888k5 := coarsen b33888k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33888k5 : Cache (originalhb33888k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33888k5 : Cache (originalhb33888k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33888k5 := memo originalhb33888k5 ehb33888k5 vhb33888k5
private noncomputable abbrev originalub33888k5 := coarsen hb33888k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33888k5 : Cache (originalub33888k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33888k5 : Cache (originalub33888k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33888k5 := memo originalub33888k5 eub33888k5 vub33888k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33920k5 : Cache ((collect FineGeometry.Nine.source 5 33920).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33920k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33920)) eb33920k5.val (endValue FineGeometry.Nine.source 5 33920)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33920k5 := input (q:=9) (k:=5) (t:=33920) (by decide) FineGeometry.Nine.source eb33920k5 vb33920k5 (by decide +kernel)
private noncomputable abbrev originalhb33920k5 := coarsen b33920k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33920k5 : Cache (originalhb33920k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33920k5 : Cache (originalhb33920k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33920k5 := memo originalhb33920k5 ehb33920k5 vhb33920k5
private noncomputable abbrev originalub33920k5 := coarsen hb33920k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33920k5 : Cache (originalub33920k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33920k5 : Cache (originalub33920k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33920k5 := memo originalub33920k5 eub33920k5 vub33920k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33952k5 : Cache ((collect FineGeometry.Nine.source 5 33952).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33952k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33952)) eb33952k5.val (endValue FineGeometry.Nine.source 5 33952)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33952k5 := input (q:=9) (k:=5) (t:=33952) (by decide) FineGeometry.Nine.source eb33952k5 vb33952k5 (by decide +kernel)
private noncomputable abbrev originalhb33952k5 := coarsen b33952k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33952k5 : Cache (originalhb33952k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33952k5 : Cache (originalhb33952k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33952k5 := memo originalhb33952k5 ehb33952k5 vhb33952k5
private noncomputable abbrev originalub33952k5 := coarsen hb33952k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33952k5 : Cache (originalub33952k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33952k5 : Cache (originalub33952k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33952k5 := memo originalub33952k5 eub33952k5 vub33952k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb33984k5 : Cache ((collect FineGeometry.Nine.source 5 33984).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb33984k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 33984)) eb33984k5.val (endValue FineGeometry.Nine.source 5 33984)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b33984k5 := input (q:=9) (k:=5) (t:=33984) (by decide) FineGeometry.Nine.source eb33984k5 vb33984k5 (by decide +kernel)
private noncomputable abbrev originalhb33984k5 := coarsen b33984k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb33984k5 : Cache (originalhb33984k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb33984k5 : Cache (originalhb33984k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb33984k5 := memo originalhb33984k5 ehb33984k5 vhb33984k5
private noncomputable abbrev originalub33984k5 := coarsen hb33984k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub33984k5 : Cache (originalub33984k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub33984k5 : Cache (originalub33984k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub33984k5 := memo originalub33984k5 eub33984k5 vub33984k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34016k5 : Cache ((collect FineGeometry.Nine.source 5 34016).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34016k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 34016)) eb34016k5.val (endValue FineGeometry.Nine.source 5 34016)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34016k5 := input (q:=9) (k:=5) (t:=34016) (by decide) FineGeometry.Nine.source eb34016k5 vb34016k5 (by decide +kernel)
private noncomputable abbrev originalhb34016k5 := coarsen b34016k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34016k5 : Cache (originalhb34016k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34016k5 : Cache (originalhb34016k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34016k5 := memo originalhb34016k5 ehb34016k5 vhb34016k5
private noncomputable abbrev originalub34016k5 := coarsen hb34016k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34016k5 : Cache (originalub34016k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34016k5 : Cache (originalub34016k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34016k5 := memo originalub34016k5 eub34016k5 vub34016k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34048k5 : Cache ((collect FineGeometry.Nine.source 5 34048).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34048k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 34048)) eb34048k5.val (endValue FineGeometry.Nine.source 5 34048)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34048k5 := input (q:=9) (k:=5) (t:=34048) (by decide) FineGeometry.Nine.source eb34048k5 vb34048k5 (by decide +kernel)
private noncomputable abbrev originalhb34048k5 := coarsen b34048k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34048k5 : Cache (originalhb34048k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34048k5 : Cache (originalhb34048k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34048k5 := memo originalhb34048k5 ehb34048k5 vhb34048k5
private noncomputable abbrev originalub34048k5 := coarsen hb34048k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34048k5 : Cache (originalub34048k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34048k5 : Cache (originalub34048k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34048k5 := memo originalub34048k5 eub34048k5 vub34048k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34080k5 : Cache ((collect FineGeometry.Nine.source 5 34080).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34080k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 34080)) eb34080k5.val (endValue FineGeometry.Nine.source 5 34080)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34080k5 := input (q:=9) (k:=5) (t:=34080) (by decide) FineGeometry.Nine.source eb34080k5 vb34080k5 (by decide +kernel)
private noncomputable abbrev originalhb34080k5 := coarsen b34080k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34080k5 : Cache (originalhb34080k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34080k5 : Cache (originalhb34080k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34080k5 := memo originalhb34080k5 ehb34080k5 vhb34080k5
private noncomputable abbrev originalub34080k5 := coarsen hb34080k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34080k5 : Cache (originalub34080k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34080k5 : Cache (originalub34080k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34080k5 := memo originalub34080k5 eub34080k5 vub34080k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34112k5 : Cache ((collect FineGeometry.Nine.source 5 34112).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34112k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 34112)) eb34112k5.val (endValue FineGeometry.Nine.source 5 34112)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34112k5 := input (q:=9) (k:=5) (t:=34112) (by decide) FineGeometry.Nine.source eb34112k5 vb34112k5 (by decide +kernel)
private noncomputable abbrev originalhb34112k5 := coarsen b34112k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34112k5 : Cache (originalhb34112k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34112k5 : Cache (originalhb34112k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34112k5 := memo originalhb34112k5 ehb34112k5 vhb34112k5
private noncomputable abbrev originalub34112k5 := coarsen hb34112k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34112k5 : Cache (originalub34112k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34112k5 : Cache (originalub34112k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34112k5 := memo originalub34112k5 eub34112k5 vub34112k5
end PrimePowerAP.CommonBands
