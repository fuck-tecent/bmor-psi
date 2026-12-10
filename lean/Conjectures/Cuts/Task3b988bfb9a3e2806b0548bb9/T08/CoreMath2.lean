import Mathlib
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.CoreMath1


noncomputable section
namespace O08DScale18Edges
open Finset

abbrev scale : ℕ := 5192296858534827628530496329220096
abbrev unitLo : ℕ := 5192316665613235174516293715221981
def one : ℕ × ℕ := (scale, scale)
def unit : ℕ × ℕ := (unitLo, unitLo+1)
def mul (p r : ℕ × ℕ) : ℕ × ℕ :=
  (p.1*r.1/scale, (p.2*r.2+scale-1)/scale)

def Covers (j : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1:ℝ) ≤ scale * Real.exp ((j:ℝ)/262144) ∧ scale * Real.exp ((j:ℝ)/262144) ≤ p.2

theorem one_covers : Covers 0 one := by norm_num [Covers,one]

theorem unit_covers : Covers 1 unit := by
  have lo := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 / 262144 by norm_num) 8
  have hi := Real.exp_bound' (n:=8) (show (0:ℝ) ≤ 1 / 262144 by norm_num)
    (show (1:ℝ)/262144 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at lo hi
  norm_num only [Covers,unit,Nat.cast_one,Nat.cast_ofNat,Nat.cast_add,Prod.fst,Prod.snd]
  constructor <;> linarith only [lo,hi]

theorem mul_covers {a b : ℕ} {p r : ℕ × ℕ} (hp : Covers a p) (hr : Covers b r) :
    Covers (a+b) (mul p r) := by
  have hs : (0:ℝ) < scale := by norm_num
  have low := mul_le_mul hp.1 hr.1 (Nat.cast_nonneg r.1) (mul_nonneg hs.le (Real.exp_pos _).le)
  have high := mul_le_mul hp.2 hr.2 (mul_nonneg hs.le (Real.exp_pos _).le) (Nat.cast_nonneg p.2)
  have l : ((mul p r).1:ℝ) * scale ≤ (p.1:ℝ)*r.1 := by
    exact_mod_cast Nat.div_mul_le_self (p.1*r.1) scale
  have u : (p.2:ℝ)*r.2 ≤ ((mul p r).2:ℝ)*scale := by
    have h : p.2*r.2 ≤ ((p.2*r.2+scale-1)/scale)*scale := by dsimp only [scale]; omega
    exact_mod_cast h
  unfold Covers
  rw [Nat.cast_add,add_div,Real.exp_add]
  constructor
  · apply (le_of_mul_le_mul_right · hs)
    exact (l.trans low).trans_eq (by ring)
  · apply (le_of_mul_le_mul_right · hs)
    exact le_trans (le_of_eq (by ring)) (high.trans u)

def atIndex (j : ℕ) : ℕ × ℕ :=
  if j = 0 then one else
    let t := atIndex (j/2)
    let s := mul t t
    if j % 2 = 0 then s else mul s unit
termination_by j
decreasing_by omega

theorem atIndex_covers (j : ℕ) : Covers j (atIndex j) := by
  induction j using Nat.strong_induction_on with
  | ind j prev =>
    rw [atIndex]
    split_ifs with hz hpar
    · subst j; exact one_covers
    · have h := prev (j/2) (by omega)
      have h2 := mul_covers h h
      rwa [show j/2+j/2 = j by omega] at h2
    · have h := prev (j/2) (by omega)
      have h2 := mul_covers (mul_covers h h) unit_covers
      rwa [show j/2+j/2+1 = j by omega] at h2

def up (v : ℕ) := (v + scale-1)/scale
def exactEdge (p : ℕ × ℕ) : Bool := up p.1 == up p.2

theorem up_le (v n : ℕ) : up v ≤ n ↔ v ≤ n*scale := by
  dsimp only [up,scale]
  omega

theorem boundary {j : ℕ} {p : ℕ × ℕ} (h : Covers j p) (eq : exactEdge p = true) (n : ℕ) :
    up p.1 ≤ n ↔ Real.exp ((j:ℝ)/262144) ≤ n := by
  have hs : (0:ℝ) < scale := by norm_num
  have e : up p.1 = up p.2 := beq_iff_eq.mp eq
  constructor
  · intro le
    have hn : p.2 ≤ n*scale := (up_le _ _).mp (e ▸ le)
    have hu : (p.2:ℝ) ≤ (n:ℝ)*scale := by exact_mod_cast hn
    apply (le_of_mul_le_mul_left · hs)
    simpa only [mul_comm (scale:ℝ) (n:ℝ)] using h.2.trans hu
  · intro le
    apply (up_le _ _).mpr
    have hl := h.1.trans (mul_le_mul_of_nonneg_left le hs.le)
    exact_mod_cast (by simpa only [mul_comm (scale:ℝ) (n:ℝ)] using hl : (p.1:ℝ) ≤ (n:ℝ)*scale)

noncomputable def logBin (n : ℕ) : ℕ := ⌊262144 * Real.log (n:ℝ)⌋₊

theorem bin_le_log {n : ℕ} (hn : 0 < n) :
    (logBin n:ℝ)/262144 ≤ Real.log (n:ℝ) ∧ Real.log (n:ℝ) < ((logBin n:ℝ)+1)/262144 := by
  have nonneg : 0 ≤ 262144 * Real.log (n:ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  have h := Nat.floor_le nonneg
  have hi := Nat.lt_floor_add_one (262144 * Real.log (n:ℝ))
  unfold logBin
  constructor <;> linarith only [h,hi]

theorem index_le {j n : ℕ} {p : ℕ × ℕ} (hp : Covers j p) (ep : exactEdge p = true) (hn : 0 < n) :
    j ≤ logBin n ↔ up p.1 ≤ n := by
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have nonneg : 0 ≤ 262144 * Real.log (n:ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  rw [boundary hp ep, ← Real.le_log_iff_exp_le npos, div_le_iff₀ (by norm_num : (0:ℝ) < 262144), mul_comm (Real.log _)]
  exact Nat.le_floor_iff nonneg

end O08DScale18Edges
end


section
namespace O08DScale18Boxes
open O08DScale18Edges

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
noncomputable def logarithm (n : ℕ) : Box := ⟨logBin n,(logBin n:ℤ)+1⟩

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

theorem log_ok {n : ℕ} (hn : 0 < n) : Contains (logarithm n) (262144 * Real.log (n:ℝ)) := by
  have h := bin_le_log hn
  simp only [Contains,logarithm,Int.cast_natCast,Int.cast_add,Int.cast_one]
  constructor <;> linarith only [h.1,h.2]

def sum {ι : Type} (s : Finset ι) (b : ι → Box) : Box :=
  ⟨∑ i ∈ s, (b i).lo, ∑ i ∈ s, (b i).hi⟩

theorem sum_ok {ι : Type} (s : Finset ι) {b : ι → Box} {f : ι → ℝ} (h : ∀ i ∈ s, Contains (b i) (f i)) :
    Contains (sum s b) (∑ i ∈ s, f i) := by
  simp only [sum,Contains,Int.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1),Finset.sum_le_sum (fun i hi => (h i hi).2)⟩

end O08DScale18Boxes
end

section
noncomputable section
namespace O08DScale18BinTransfer
open Finset O08DBinTransfer O08DAtomTuples
noncomputable section
def binGood (B : ℕ) (bin : ℕ → ℕ) : Prop :=
  ∀ a : Atom B, ((bin (value a):ℝ))/262144 ≤ Real.log (value a) ∧
    Real.log (value a) ≤ ((bin (value a):ℝ)+1)/262144

def lowWeight (_k i : ℕ) : ℝ := (i:ℝ)/262144
def highWeight (k i : ℕ) : ℝ := ((i:ℝ)+k)/262144

theorem log_bounds {B : ℕ} {bin : ℕ → ℕ} (good : binGood B bin) {k : ℕ} (t : Tuple B k) :
    lowWeight k (index bin t) ≤ Real.log (product t) ∧
      Real.log (product t) ≤ highWeight k (index bin t) := by
  have hlog : Real.log (product t) = ∑ i, Real.log (value (t i)) := by
    simp only [product, Nat.cast_prod]
    rw [Real.log_prod (fun j _ ↦ Nat.cast_ne_zero.mpr (value_pos (t j)).ne')]
  have lo := Finset.sum_le_sum (s:=univ) (fun i _ ↦ (good (t i)).1)
  have hi := Finset.sum_le_sum (s:=univ) (fun i _ ↦ (good (t i)).2)
  simp only [← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lo hi
  rw [hlog]
  simp only [lowWeight,highWeight,index,Nat.cast_sum]
  constructor <;> linarith

private theorem product_pos {B k : ℕ} (t : Tuple B k) : 0 < product t :=
  Finset.prod_pos fun i _ ↦ value_pos (t i)

theorem weighted_power_bounds {q B k c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) (hk : k ≤ 7)
    {bin : ℕ → ℕ} (good : binGood B bin)
    (lo : (j:ℝ)/262144 ≤ Real.log x) (hi : Real.log x < ((j:ℝ)+1)/262144) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % q=c % q),
      Real.log n * (O08DLogShort.atoms B^k) n
    (∑ i ∈ (range (j+1)).filter (fun i ↦ i+k≤ j), lowWeight k i * (count q B bin k c i : ℝ)) ≤ mass ∧
    mass ≤ ∑ i ∈ range (j+1), highWeight k i * (count q B bin k c i : ℝ) := by
  classical
  dsimp only
  rw [weighted_power_as_tuples q B k x c hB, weighted_counts, weighted_counts]
  have transfer (t : Tuple B k) : (index bin t+k≤ j → product t≤ x) ∧
      (product t≤ x → index bin t≤ j) := by
    have hh := log_bounds good t
    have hp : (0:ℝ) < product t := by exact_mod_cast product_pos t
    have hx' : (0:ℝ)< x := by exact_mod_cast hx
    constructor
    · intro H
      have hr : (index bin t:ℝ)+k ≤ j := by exact_mod_cast H
      have HL : Real.log (product t) ≤ Real.log x := by
        dsimp [highWeight] at hh; linarith [hh.2]
      exact_mod_cast (Real.log_le_log_iff hp hx').1 HL
    · intro H
      have HL := Real.log_le_log hp (show (product t:ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr : (j:ℝ)+1 ≤ index bin t := by exact_mod_cast (show j+1 ≤ index bin t by omega)
      have hkr : (k:ℝ) ≤ 7 := by exact_mod_cast hk
      dsimp [lowWeight] at hh
      linarith [hh.1]
  constructor <;> apply Finset.sum_le_sum <;> intro t _
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    by_cases H : index bin t+k≤ j ∧ product t % q=c % q
    · simp [H.1,H.2, show index bin t ≤ j by omega, (transfer t).1 H.1, (log_bounds good t).1]
    · split_ifs <;> first | omega | exact Real.log_nonneg (by exact_mod_cast product_pos t) | simp_all
  · simp only [Finset.mem_range,Nat.lt_succ_iff]
    split_ifs with h h' h'
    · exact (log_bounds good t).2
    · exact (h' ⟨(transfer t).2 h.1,h.2⟩).elim
    · unfold highWeight; positivity
    · rfl

end
end O08DScale18BinTransfer
end
end
section
-- Alternating bounds adapted from lzauony, verified module c76ab08e.
noncomputable section
namespace O08DScale18ShortMass
open O08DScale18BinTransfer O08DBinTransfer Finset
noncomputable section

def lo (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ (range (j+1)).filter (fun i ↦ i+k ≤ j),
    lowWeight k i * (count q B bin k c i : ℝ)

def hi (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ range (j+1), highWeight k i * (count q B bin k c i : ℝ)

def shortWeight (m : ℕ) : ℝ := (-1:ℝ)^m / (m+1:ℝ)

def bound (upper : Bool) (q B : ℕ) (bin : ℕ → ℕ) (c j : ℕ) : ℝ :=
  ∑ m ∈ range 7, shortWeight m *
    (if upper = decide (0 ≤ shortWeight m) then hi q B bin (m+1) c j else lo q B bin (m+1) c j)

theorem short_mass_bounds {q B c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) {bin : ℕ → ℕ}
    (good : binGood B bin)
    (jl : (j:ℝ)/262144 ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/262144) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % q=c % q), ∑ m ∈ range 7,
      (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (O08DLogShort.atoms B^(m+1)) n
    bound false q B bin c j ≤ mass ∧ mass ≤ bound true q B bin c j := by
  dsimp only
  let f := (range (x+1)).filter (fun n ↦ n % q=c % q)
  let v := fun m ↦ ∑ n ∈ f, Real.log n * (O08DLogShort.atoms B^(m+1)) n
  let sm := fun n : ℕ ↦ ∑ m ∈ range 7,
    (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (O08DLogShort.atoms B^(m+1)) n
  have eq : (∑ n ∈ f, sm n) = ∑ m ∈ range 7, shortWeight m * v m := by
    simp only [sm, shortWeight, v, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  change bound false q B bin c j ≤ (∑ n ∈ f, sm n) ∧
    (∑ n ∈ f, sm n) ≤ bound true q B bin c j
  rw [eq]
  have H (m : ℕ) (hm : m ∈ range 7) : lo q B bin (m+1) c j ≤ v m ∧ v m ≤ hi q B bin (m+1) c j :=
    weighted_power_bounds (q:=q) (c:=c) hB hx (by have := mem_range.mp hm; omega) good jl jh
  constructor <;> apply Finset.sum_le_sum <;> intro m hm
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).1 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).2 (le_of_not_ge h)
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).2 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).1 (le_of_not_ge h)

end
end O08DScale18ShortMass
end

namespace O08DScale18Node
open O08DLogShort O08DWheelCertificate O08DLong O08DDensity
open O08DScale18BinTransfer (binGood)
open Finset
open scoped ArithmeticFunction.Moebius

noncomputable def psi (q a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n

theorem bounds {q B x a j : ℕ} {ρ E : ℝ} (hq : 0 < q) 
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (hprod : x < (B+1)*(B+1)) (hcap : x < 29^8)
    {bin : ℕ → ℕ} (good : binGood B bin)
    (jl : (j:ℝ)/262144 ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/262144) :
    let center := ρ * ∑ d ∈ unitDivs q B x, (μ d:ℝ)*mainTerm B x d
    let err := ((nonzeroDivs q B x).card:ℝ)*(2*E*Real.log x)
    O08DScale18ShortMass.bound false q B bin a j + center - err ≤ psi q a x ∧
      psi q a x ≤ O08DScale18ShortMass.bound true q B bin a j + center + err + 9*Real.log x := by
  intro center err
  have hb := O08DScale18ShortMass.short_mass_bounds (q:=q) (c:=a) hB hx good jl jh
  let f := (range (x+1)).filter (fun n => n % q = a)
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := long_estimate hq ha hc den hB hx hE
  have heq : mass B q a x = (∑ n ∈ f,short B n)+(∑ n ∈ f,long B n) := by
    unfold mass f
    rw [Nat.mod_eq_of_lt ha,Finset.sum_add_distrib]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [Nat.mod_eq_of_lt ha] at hb
  change O08DScale18ShortMass.bound false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ O08DScale18ShortMass.bound true q B bin a j at hb
  change |(∑ n ∈ f,long B n)-center| ≤ err at hmu
  obtain ⟨le1,le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1,hb.1,le1],by linarith only [hm.2,hb.2,le2]⟩


theorem bounds_tight {q B x a j : ℕ} {ρ E E0 : ℝ} (hq : 0 < q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E)
    (denB : EndpointBound q wheel B ρ E0) (hB : 0 < B)
    (hx : 1 ≤ x) (hprod : x < (B + 1) * (B + 1)) (hcap : x < 29 ^ 8)
    {bin : ℕ → ℕ} (good : binGood B bin)
    (jl : (j : ℝ) / 262144 ≤ Real.log x) (jh : Real.log x < ((j : ℝ) + 1) / 262144) :
    let center := ρ * ∑ d ∈ unitDivs q B x, (μ d : ℝ) * mainTerm B x d
    let err := ((nonzeroDivs q B x).card : ℝ) * (2 * E * Real.log x) -
      (E - E0) * (((nonzeroDivs q B x).card : ℝ) * Real.log (B : ℝ) +
        ∑ d ∈ nonzeroDivs q B x, Real.log (d : ℝ))
    O08DScale18ShortMass.bound false q B bin a j + center - err ≤ psi q a x ∧
      psi q a x ≤ O08DScale18ShortMass.bound true q B bin a j + center + err + 9 * Real.log x := by
  intro center err
  have hb := O08DScale18ShortMass.short_mass_bounds (q := q) (c := a) hB hx good jl jh
  let f := (range (x + 1)).filter (fun n => n % q = a)
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := long_estimate_tight (x := x) hq ha hc den denB hB
  have heq : mass B q a x = (∑ n ∈ f, short B n) + (∑ n ∈ f, long B n) := by
    unfold mass f
    rw [Nat.mod_eq_of_lt ha, Finset.sum_add_distrib]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [Nat.mod_eq_of_lt ha] at hb
  change O08DScale18ShortMass.bound false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ O08DScale18ShortMass.bound true q B bin a j at hb
  change |(∑ n ∈ f, long B n) - center| ≤ err at hmu
  obtain ⟨le1, le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1, hb.1, le1], by linarith only [hm.2, hb.2, le2]⟩

end O08DScale18Node
end


section
namespace O08DScale18ShortInt
open Finset O08DScale18Boxes O08DBinTransfer O08DScale18BinTransfer O08DScale18ShortMass O08DScale18Edges
noncomputable section

def row (q B k a j : ℕ) : Box :=
  ⟨((∑ i ∈ (range (j+1)).filter (fun i => i+k ≤ j), i*count q B logBin k a i : ℕ):ℤ),
    ((∑ i ∈ range (j+1), (i+k)*count q B logBin k a i : ℕ):ℤ)⟩

private theorem row_endpoints (q B k a j : ℕ) :
    ((row q B k a j).lo:ℝ) = 262144 * lo q B logBin k a j ∧
    ((row q B k a j).hi:ℝ) = 262144 * hi q B logBin k a j := by
  constructor <;> simp only [row,lo,hi,lowWeight,highWeight,Int.cast_natCast,Nat.cast_sum,
    Nat.cast_mul,Nat.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_add,Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro i h <;> ring

def coeff (m : ℕ) : ℤ :=
  match m with
  | 0 => 420 | 1 => -210 | 2 => 140 | 3 => -105 | 4 => 84 | 5 => -70 | 6 => 60 | _ => 0

def shortBox (q B a j : ℕ) := sum (range 7) (fun m => times (coeff m) (row q B (m+1) a j))

private theorem signed_endpoints {b : Box} {l u : ℝ} (hl : (b.lo:ℝ) = 262144 * l)
    (hu : (b.hi:ℝ) = 262144 * u) {m : ℕ} (hm : m < 7) :
    ((times (coeff m) b).lo:ℝ) = (420*262144)*(shortWeight m *
      (if false = decide (0 ≤ shortWeight m) then u else l)) ∧
    ((times (coeff m) b).hi:ℝ) = (420*262144)*(shortWeight m *
      (if true = decide (0 ≤ shortWeight m) then u else l)) := by
  interval_cases m <;> norm_num [coeff,shortWeight,times,hl,hu] <;> constructor <;> ring

theorem endpoints (q B a j : ℕ) :
    ((shortBox q B a j).lo:ℝ) = (420*262144)*bound false q B logBin a j ∧
    ((shortBox q B a j).hi:ℝ) = (420*262144)*bound true q B logBin a j := by
  have pt (m : ℕ) (hm : m ∈ range 7) :=
    signed_endpoints (row_endpoints q B (m+1) a j).1 (row_endpoints q B (m+1) a j).2 (mem_range.mp hm)
  simp only [shortBox,sum,Int.cast_sum,bound,Finset.mul_sum]
  exact ⟨sum_congr rfl (fun m hm => (pt m hm).1),sum_congr rfl (fun m hm => (pt m hm).2)⟩

end
end O08DScale18ShortInt
end

noncomputable section
namespace O08DScale19Edges
open Finset

abbrev scale : ℕ := 5192296858534827628530496329220096
abbrev unitLo : ℕ := 5192306762064586650543237179114564
def one : ℕ × ℕ := (scale, scale)
def unit : ℕ × ℕ := (unitLo, unitLo+1)
def mul (p r : ℕ × ℕ) : ℕ × ℕ :=
  (p.1*r.1/scale, (p.2*r.2+scale-1)/scale)

def Covers (j : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1:ℝ) ≤ scale * Real.exp ((j:ℝ)/524288) ∧ scale * Real.exp ((j:ℝ)/524288) ≤ p.2

theorem one_covers : Covers 0 one := by norm_num [Covers,one]

theorem unit_covers : Covers 1 unit := by
  have lo := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 / 524288 by norm_num) 8
  have hi := Real.exp_bound' (n:=8) (show (0:ℝ) ≤ 1 / 524288 by norm_num)
    (show (1:ℝ)/524288 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at lo hi
  norm_num only [Covers,unit,Nat.cast_one,Nat.cast_ofNat,Nat.cast_add,Prod.fst,Prod.snd]
  constructor <;> linarith only [lo,hi]

theorem mul_covers {a b : ℕ} {p r : ℕ × ℕ} (hp : Covers a p) (hr : Covers b r) :
    Covers (a+b) (mul p r) := by
  have hs : (0:ℝ) < scale := by norm_num
  have low := mul_le_mul hp.1 hr.1 (Nat.cast_nonneg r.1) (mul_nonneg hs.le (Real.exp_pos _).le)
  have high := mul_le_mul hp.2 hr.2 (mul_nonneg hs.le (Real.exp_pos _).le) (Nat.cast_nonneg p.2)
  have l : ((mul p r).1:ℝ) * scale ≤ (p.1:ℝ)*r.1 := by
    exact_mod_cast Nat.div_mul_le_self (p.1*r.1) scale
  have u : (p.2:ℝ)*r.2 ≤ ((mul p r).2:ℝ)*scale := by
    have h : p.2*r.2 ≤ ((p.2*r.2+scale-1)/scale)*scale := by dsimp only [scale]; omega
    exact_mod_cast h
  unfold Covers
  rw [Nat.cast_add,add_div,Real.exp_add]
  constructor
  · apply (le_of_mul_le_mul_right · hs)
    exact (l.trans low).trans_eq (by ring)
  · apply (le_of_mul_le_mul_right · hs)
    exact le_trans (le_of_eq (by ring)) (high.trans u)

def atIndex (j : ℕ) : ℕ × ℕ :=
  if j = 0 then one else
    let t := atIndex (j/2)
    let s := mul t t
    if j % 2 = 0 then s else mul s unit
termination_by j
decreasing_by omega

theorem atIndex_covers (j : ℕ) : Covers j (atIndex j) := by
  induction j using Nat.strong_induction_on with
  | ind j prev =>
    rw [atIndex]
    split_ifs with hz hpar
    · subst j; exact one_covers
    · have h := prev (j/2) (by omega)
      have h2 := mul_covers h h
      rwa [show j/2+j/2 = j by omega] at h2
    · have h := prev (j/2) (by omega)
      have h2 := mul_covers (mul_covers h h) unit_covers
      rwa [show j/2+j/2+1 = j by omega] at h2

def up (v : ℕ) := (v + scale-1)/scale
def exactEdge (p : ℕ × ℕ) : Bool := up p.1 == up p.2

theorem up_le (v n : ℕ) : up v ≤ n ↔ v ≤ n*scale := by
  dsimp only [up,scale]
  omega

theorem boundary {j : ℕ} {p : ℕ × ℕ} (h : Covers j p) (eq : exactEdge p = true) (n : ℕ) :
    up p.1 ≤ n ↔ Real.exp ((j:ℝ)/524288) ≤ n := by
  have hs : (0:ℝ) < scale := by norm_num
  have e : up p.1 = up p.2 := beq_iff_eq.mp eq
  constructor
  · intro le
    have hn : p.2 ≤ n*scale := (up_le _ _).mp (e ▸ le)
    have hu : (p.2:ℝ) ≤ (n:ℝ)*scale := by exact_mod_cast hn
    apply (le_of_mul_le_mul_left · hs)
    simpa only [mul_comm (scale:ℝ) (n:ℝ)] using h.2.trans hu
  · intro le
    apply (up_le _ _).mpr
    have hl := h.1.trans (mul_le_mul_of_nonneg_left le hs.le)
    exact_mod_cast (by simpa only [mul_comm (scale:ℝ) (n:ℝ)] using hl : (p.1:ℝ) ≤ (n:ℝ)*scale)

noncomputable def logBin (n : ℕ) : ℕ := ⌊524288 * Real.log (n:ℝ)⌋₊

theorem bin_le_log {n : ℕ} (hn : 0 < n) :
    (logBin n:ℝ)/524288 ≤ Real.log (n:ℝ) ∧ Real.log (n:ℝ) < ((logBin n:ℝ)+1)/524288 := by
  have nonneg : 0 ≤ 524288 * Real.log (n:ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  have h := Nat.floor_le nonneg
  have hi := Nat.lt_floor_add_one (524288 * Real.log (n:ℝ))
  unfold logBin
  constructor <;> linarith only [h,hi]

theorem index_le {j n : ℕ} {p : ℕ × ℕ} (hp : Covers j p) (ep : exactEdge p = true) (hn : 0 < n) :
    j ≤ logBin n ↔ up p.1 ≤ n := by
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have nonneg : 0 ≤ 524288 * Real.log (n:ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  rw [boundary hp ep, ← Real.le_log_iff_exp_le npos, div_le_iff₀ (by norm_num : (0:ℝ) < 524288), mul_comm (Real.log _)]
  exact Nat.le_floor_iff nonneg

end O08DScale19Edges
end


section
namespace O08DScale19Boxes
open O08DScale19Edges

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
noncomputable def logarithm (n : ℕ) : Box := ⟨logBin n,(logBin n:ℤ)+1⟩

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

theorem log_ok {n : ℕ} (hn : 0 < n) : Contains (logarithm n) (524288 * Real.log (n:ℝ)) := by
  have h := bin_le_log hn
  simp only [Contains,logarithm,Int.cast_natCast,Int.cast_add,Int.cast_one]
  constructor <;> linarith only [h.1,h.2]

def sum {ι : Type} (s : Finset ι) (b : ι → Box) : Box :=
  ⟨∑ i ∈ s, (b i).lo, ∑ i ∈ s, (b i).hi⟩

theorem sum_ok {ι : Type} (s : Finset ι) {b : ι → Box} {f : ι → ℝ} (h : ∀ i ∈ s, Contains (b i) (f i)) :
    Contains (sum s b) (∑ i ∈ s, f i) := by
  simp only [sum,Contains,Int.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1),Finset.sum_le_sum (fun i hi => (h i hi).2)⟩

end O08DScale19Boxes
end

section
noncomputable section
namespace O08DScale19BinTransfer
open Finset O08DBinTransfer O08DAtomTuples
noncomputable section
def binGood (B : ℕ) (bin : ℕ → ℕ) : Prop :=
  ∀ a : Atom B, ((bin (value a):ℝ))/524288 ≤ Real.log (value a) ∧
    Real.log (value a) ≤ ((bin (value a):ℝ)+1)/524288

def lowWeight (_k i : ℕ) : ℝ := (i:ℝ)/524288
def highWeight (k i : ℕ) : ℝ := ((i:ℝ)+k)/524288

theorem log_bounds {B : ℕ} {bin : ℕ → ℕ} (good : binGood B bin) {k : ℕ} (t : Tuple B k) :
    lowWeight k (index bin t) ≤ Real.log (product t) ∧
      Real.log (product t) ≤ highWeight k (index bin t) := by
  have hlog : Real.log (product t) = ∑ i, Real.log (value (t i)) := by
    simp only [product, Nat.cast_prod]
    rw [Real.log_prod (fun j _ ↦ Nat.cast_ne_zero.mpr (value_pos (t j)).ne')]
  have lo := Finset.sum_le_sum (s:=univ) (fun i _ ↦ (good (t i)).1)
  have hi := Finset.sum_le_sum (s:=univ) (fun i _ ↦ (good (t i)).2)
  simp only [← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lo hi
  rw [hlog]
  simp only [lowWeight,highWeight,index,Nat.cast_sum]
  constructor <;> linarith

private theorem product_pos {B k : ℕ} (t : Tuple B k) : 0 < product t :=
  Finset.prod_pos fun i _ ↦ value_pos (t i)

theorem weighted_power_bounds {q B k c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) (hk : k ≤ 7)
    {bin : ℕ → ℕ} (good : binGood B bin)
    (lo : (j:ℝ)/524288 ≤ Real.log x) (hi : Real.log x < ((j:ℝ)+1)/524288) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % q=c % q),
      Real.log n * (O08DLogShort.atoms B^k) n
    (∑ i ∈ (range (j+1)).filter (fun i ↦ i+k≤ j), lowWeight k i * (count q B bin k c i : ℝ)) ≤ mass ∧
    mass ≤ ∑ i ∈ range (j+1), highWeight k i * (count q B bin k c i : ℝ) := by
  classical
  dsimp only
  rw [weighted_power_as_tuples q B k x c hB, weighted_counts, weighted_counts]
  have transfer (t : Tuple B k) : (index bin t+k≤ j → product t≤ x) ∧
      (product t≤ x → index bin t≤ j) := by
    have hh := log_bounds good t
    have hp : (0:ℝ) < product t := by exact_mod_cast product_pos t
    have hx' : (0:ℝ)< x := by exact_mod_cast hx
    constructor
    · intro H
      have hr : (index bin t:ℝ)+k ≤ j := by exact_mod_cast H
      have HL : Real.log (product t) ≤ Real.log x := by
        dsimp [highWeight] at hh; linarith [hh.2]
      exact_mod_cast (Real.log_le_log_iff hp hx').1 HL
    · intro H
      have HL := Real.log_le_log hp (show (product t:ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr : (j:ℝ)+1 ≤ index bin t := by exact_mod_cast (show j+1 ≤ index bin t by omega)
      have hkr : (k:ℝ) ≤ 7 := by exact_mod_cast hk
      dsimp [lowWeight] at hh
      linarith [hh.1]
  constructor <;> apply Finset.sum_le_sum <;> intro t _
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    by_cases H : index bin t+k≤ j ∧ product t % q=c % q
    · simp [H.1,H.2, show index bin t ≤ j by omega, (transfer t).1 H.1, (log_bounds good t).1]
    · split_ifs <;> first | omega | exact Real.log_nonneg (by exact_mod_cast product_pos t) | simp_all
  · simp only [Finset.mem_range,Nat.lt_succ_iff]
    split_ifs with h h' h'
    · exact (log_bounds good t).2
    · exact (h' ⟨(transfer t).2 h.1,h.2⟩).elim
    · unfold highWeight; positivity
    · rfl

end
end O08DScale19BinTransfer
end
end
section
-- Alternating bounds adapted from lzauony, verified module c76ab08e.
noncomputable section
namespace O08DScale19ShortMass
open O08DScale19BinTransfer O08DBinTransfer Finset
noncomputable section

def lo (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ (range (j+1)).filter (fun i ↦ i+k ≤ j),
    lowWeight k i * (count q B bin k c i : ℝ)

def hi (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ range (j+1), highWeight k i * (count q B bin k c i : ℝ)

def shortWeight (m : ℕ) : ℝ := (-1:ℝ)^m / (m+1:ℝ)

def bound (upper : Bool) (q B : ℕ) (bin : ℕ → ℕ) (c j : ℕ) : ℝ :=
  ∑ m ∈ range 7, shortWeight m *
    (if upper = decide (0 ≤ shortWeight m) then hi q B bin (m+1) c j else lo q B bin (m+1) c j)

theorem short_mass_bounds {q B c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) {bin : ℕ → ℕ}
    (good : binGood B bin)
    (jl : (j:ℝ)/524288 ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/524288) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % q=c % q), ∑ m ∈ range 7,
      (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (O08DLogShort.atoms B^(m+1)) n
    bound false q B bin c j ≤ mass ∧ mass ≤ bound true q B bin c j := by
  dsimp only
  let f := (range (x+1)).filter (fun n ↦ n % q=c % q)
  let v := fun m ↦ ∑ n ∈ f, Real.log n * (O08DLogShort.atoms B^(m+1)) n
  let sm := fun n : ℕ ↦ ∑ m ∈ range 7,
    (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (O08DLogShort.atoms B^(m+1)) n
  have eq : (∑ n ∈ f, sm n) = ∑ m ∈ range 7, shortWeight m * v m := by
    simp only [sm, shortWeight, v, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  change bound false q B bin c j ≤ (∑ n ∈ f, sm n) ∧
    (∑ n ∈ f, sm n) ≤ bound true q B bin c j
  rw [eq]
  have H (m : ℕ) (hm : m ∈ range 7) : lo q B bin (m+1) c j ≤ v m ∧ v m ≤ hi q B bin (m+1) c j :=
    weighted_power_bounds (q:=q) (c:=c) hB hx (by have := mem_range.mp hm; omega) good jl jh
  constructor <;> apply Finset.sum_le_sum <;> intro m hm
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).1 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).2 (le_of_not_ge h)
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).2 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).1 (le_of_not_ge h)

end
end O08DScale19ShortMass
end

namespace O08DScale19Node
open O08DLogShort O08DWheelCertificate O08DLong O08DDensity
open O08DScale19BinTransfer (binGood)
open Finset
open scoped ArithmeticFunction.Moebius

noncomputable def psi (q a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n

theorem bounds {q B x a j : ℕ} {ρ E : ℝ} (hq : 0 < q) 
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (hprod : x < (B+1)*(B+1)) (hcap : x < 29^8)
    {bin : ℕ → ℕ} (good : binGood B bin)
    (jl : (j:ℝ)/524288 ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/524288) :
    let center := ρ * ∑ d ∈ unitDivs q B x, (μ d:ℝ)*mainTerm B x d
    let err := ((nonzeroDivs q B x).card:ℝ)*(2*E*Real.log x)
    O08DScale19ShortMass.bound false q B bin a j + center - err ≤ psi q a x ∧
      psi q a x ≤ O08DScale19ShortMass.bound true q B bin a j + center + err + 9*Real.log x := by
  intro center err
  have hb := O08DScale19ShortMass.short_mass_bounds (q:=q) (c:=a) hB hx good jl jh
  let f := (range (x+1)).filter (fun n => n % q = a)
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := long_estimate hq ha hc den hB hx hE
  have heq : mass B q a x = (∑ n ∈ f,short B n)+(∑ n ∈ f,long B n) := by
    unfold mass f
    rw [Nat.mod_eq_of_lt ha,Finset.sum_add_distrib]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [Nat.mod_eq_of_lt ha] at hb
  change O08DScale19ShortMass.bound false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ O08DScale19ShortMass.bound true q B bin a j at hb
  change |(∑ n ∈ f,long B n)-center| ≤ err at hmu
  obtain ⟨le1,le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1,hb.1,le1],by linarith only [hm.2,hb.2,le2]⟩


theorem bounds_tight {q B x a j : ℕ} {ρ E E0 : ℝ} (hq : 0 < q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E)
    (denB : EndpointBound q wheel B ρ E0) (hB : 0 < B)
    (hx : 1 ≤ x) (hprod : x < (B + 1) * (B + 1)) (hcap : x < 29 ^ 8)
    {bin : ℕ → ℕ} (good : binGood B bin)
    (jl : (j : ℝ) / 524288 ≤ Real.log x) (jh : Real.log x < ((j : ℝ) + 1) / 524288) :
    let center := ρ * ∑ d ∈ unitDivs q B x, (μ d : ℝ) * mainTerm B x d
    let err := ((nonzeroDivs q B x).card : ℝ) * (2 * E * Real.log x) -
      (E - E0) * (((nonzeroDivs q B x).card : ℝ) * Real.log (B : ℝ) +
        ∑ d ∈ nonzeroDivs q B x, Real.log (d : ℝ))
    O08DScale19ShortMass.bound false q B bin a j + center - err ≤ psi q a x ∧
      psi q a x ≤ O08DScale19ShortMass.bound true q B bin a j + center + err + 9 * Real.log x := by
  intro center err
  have hb := O08DScale19ShortMass.short_mass_bounds (q := q) (c := a) hB hx good jl jh
  let f := (range (x + 1)).filter (fun n => n % q = a)
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := long_estimate_tight (x := x) hq ha hc den denB hB
  have heq : mass B q a x = (∑ n ∈ f, short B n) + (∑ n ∈ f, long B n) := by
    unfold mass f
    rw [Nat.mod_eq_of_lt ha, Finset.sum_add_distrib]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [Nat.mod_eq_of_lt ha] at hb
  change O08DScale19ShortMass.bound false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ O08DScale19ShortMass.bound true q B bin a j at hb
  change |(∑ n ∈ f, long B n) - center| ≤ err at hmu
  obtain ⟨le1, le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1, hb.1, le1], by linarith only [hm.2, hb.2, le2]⟩

end O08DScale19Node
end


section
namespace O08DScale19ShortInt
open Finset O08DScale19Boxes O08DBinTransfer O08DScale19BinTransfer O08DScale19ShortMass O08DScale19Edges
noncomputable section

def row (q B k a j : ℕ) : Box :=
  ⟨((∑ i ∈ (range (j+1)).filter (fun i => i+k ≤ j), i*count q B logBin k a i : ℕ):ℤ),
    ((∑ i ∈ range (j+1), (i+k)*count q B logBin k a i : ℕ):ℤ)⟩

private theorem row_endpoints (q B k a j : ℕ) :
    ((row q B k a j).lo:ℝ) = 524288 * lo q B logBin k a j ∧
    ((row q B k a j).hi:ℝ) = 524288 * hi q B logBin k a j := by
  constructor <;> simp only [row,lo,hi,lowWeight,highWeight,Int.cast_natCast,Nat.cast_sum,
    Nat.cast_mul,Nat.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_add,Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro i h <;> ring

def coeff (m : ℕ) : ℤ :=
  match m with
  | 0 => 420 | 1 => -210 | 2 => 140 | 3 => -105 | 4 => 84 | 5 => -70 | 6 => 60 | _ => 0

def shortBox (q B a j : ℕ) := sum (range 7) (fun m => times (coeff m) (row q B (m+1) a j))

private theorem signed_endpoints {b : Box} {l u : ℝ} (hl : (b.lo:ℝ) = 524288 * l)
    (hu : (b.hi:ℝ) = 524288 * u) {m : ℕ} (hm : m < 7) :
    ((times (coeff m) b).lo:ℝ) = (420*524288)*(shortWeight m *
      (if false = decide (0 ≤ shortWeight m) then u else l)) ∧
    ((times (coeff m) b).hi:ℝ) = (420*524288)*(shortWeight m *
      (if true = decide (0 ≤ shortWeight m) then u else l)) := by
  interval_cases m <;> norm_num [coeff,shortWeight,times,hl,hu] <;> constructor <;> ring

theorem endpoints (q B a j : ℕ) :
    ((shortBox q B a j).lo:ℝ) = (420*524288)*bound false q B logBin a j ∧
    ((shortBox q B a j).hi:ℝ) = (420*524288)*bound true q B logBin a j := by
  have pt (m : ℕ) (hm : m ∈ range 7) :=
    signed_endpoints (row_endpoints q B (m+1) a j).1 (row_endpoints q B (m+1) a j).2 (mem_range.mp hm)
  simp only [shortBox,sum,Int.cast_sum,bound,Finset.mul_sum]
  exact ⟨sum_congr rfl (fun m hm => (pt m hm).1),sum_congr rfl (fun m hm => (pt m hm).2)⟩

end
end O08DScale19ShortInt
end

noncomputable section
namespace O08DScale20Edges
open Finset

abbrev scale : ℕ := 5192296858534827628530496329220096
abbrev unitLo : ℕ := 5192301810297345954043630865175927
def one : ℕ × ℕ := (scale, scale)
def unit : ℕ × ℕ := (unitLo, unitLo+1)
def mul (p r : ℕ × ℕ) : ℕ × ℕ :=
  (p.1*r.1/scale, (p.2*r.2+scale-1)/scale)

def Covers (j : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1:ℝ) ≤ scale * Real.exp ((j:ℝ)/1048576) ∧ scale * Real.exp ((j:ℝ)/1048576) ≤ p.2

theorem one_covers : Covers 0 one := by norm_num [Covers,one]

theorem unit_covers : Covers 1 unit := by
  have lo := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 / 1048576 by norm_num) 8
  have hi := Real.exp_bound' (n:=8) (show (0:ℝ) ≤ 1 / 1048576 by norm_num)
    (show (1:ℝ)/1048576 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at lo hi
  norm_num only [Covers,unit,Nat.cast_one,Nat.cast_ofNat,Nat.cast_add,Prod.fst,Prod.snd]
  constructor <;> linarith only [lo,hi]

theorem mul_covers {a b : ℕ} {p r : ℕ × ℕ} (hp : Covers a p) (hr : Covers b r) :
    Covers (a+b) (mul p r) := by
  have hs : (0:ℝ) < scale := by norm_num
  have low := mul_le_mul hp.1 hr.1 (Nat.cast_nonneg r.1) (mul_nonneg hs.le (Real.exp_pos _).le)
  have high := mul_le_mul hp.2 hr.2 (mul_nonneg hs.le (Real.exp_pos _).le) (Nat.cast_nonneg p.2)
  have l : ((mul p r).1:ℝ) * scale ≤ (p.1:ℝ)*r.1 := by
    exact_mod_cast Nat.div_mul_le_self (p.1*r.1) scale
  have u : (p.2:ℝ)*r.2 ≤ ((mul p r).2:ℝ)*scale := by
    have h : p.2*r.2 ≤ ((p.2*r.2+scale-1)/scale)*scale := by dsimp only [scale]; omega
    exact_mod_cast h
  unfold Covers
  rw [Nat.cast_add,add_div,Real.exp_add]
  constructor
  · apply (le_of_mul_le_mul_right · hs)
    exact (l.trans low).trans_eq (by ring)
  · apply (le_of_mul_le_mul_right · hs)
    exact le_trans (le_of_eq (by ring)) (high.trans u)

def atIndex (j : ℕ) : ℕ × ℕ :=
  if j = 0 then one else
    let t := atIndex (j/2)
    let s := mul t t
    if j % 2 = 0 then s else mul s unit
termination_by j
decreasing_by omega

theorem atIndex_covers (j : ℕ) : Covers j (atIndex j) := by
  induction j using Nat.strong_induction_on with
  | ind j prev =>
    rw [atIndex]
    split_ifs with hz hpar
    · subst j; exact one_covers
    · have h := prev (j/2) (by omega)
      have h2 := mul_covers h h
      rwa [show j/2+j/2 = j by omega] at h2
    · have h := prev (j/2) (by omega)
      have h2 := mul_covers (mul_covers h h) unit_covers
      rwa [show j/2+j/2+1 = j by omega] at h2

def up (v : ℕ) := (v + scale-1)/scale
def exactEdge (p : ℕ × ℕ) : Bool := up p.1 == up p.2

theorem up_le (v n : ℕ) : up v ≤ n ↔ v ≤ n*scale := by
  dsimp only [up,scale]
  omega

theorem boundary {j : ℕ} {p : ℕ × ℕ} (h : Covers j p) (eq : exactEdge p = true) (n : ℕ) :
    up p.1 ≤ n ↔ Real.exp ((j:ℝ)/1048576) ≤ n := by
  have hs : (0:ℝ) < scale := by norm_num
  have e : up p.1 = up p.2 := beq_iff_eq.mp eq
  constructor
  · intro le
    have hn : p.2 ≤ n*scale := (up_le _ _).mp (e ▸ le)
    have hu : (p.2:ℝ) ≤ (n:ℝ)*scale := by exact_mod_cast hn
    apply (le_of_mul_le_mul_left · hs)
    simpa only [mul_comm (scale:ℝ) (n:ℝ)] using h.2.trans hu
  · intro le
    apply (up_le _ _).mpr
    have hl := h.1.trans (mul_le_mul_of_nonneg_left le hs.le)
    exact_mod_cast (by simpa only [mul_comm (scale:ℝ) (n:ℝ)] using hl : (p.1:ℝ) ≤ (n:ℝ)*scale)

noncomputable def logBin (n : ℕ) : ℕ := ⌊1048576 * Real.log (n:ℝ)⌋₊

theorem bin_le_log {n : ℕ} (hn : 0 < n) :
    (logBin n:ℝ)/1048576 ≤ Real.log (n:ℝ) ∧ Real.log (n:ℝ) < ((logBin n:ℝ)+1)/1048576 := by
  have nonneg : 0 ≤ 1048576 * Real.log (n:ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  have h := Nat.floor_le nonneg
  have hi := Nat.lt_floor_add_one (1048576 * Real.log (n:ℝ))
  unfold logBin
  constructor <;> linarith only [h,hi]

theorem index_le {j n : ℕ} {p : ℕ × ℕ} (hp : Covers j p) (ep : exactEdge p = true) (hn : 0 < n) :
    j ≤ logBin n ↔ up p.1 ≤ n := by
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have nonneg : 0 ≤ 1048576 * Real.log (n:ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  rw [boundary hp ep, ← Real.le_log_iff_exp_le npos, div_le_iff₀ (by norm_num : (0:ℝ) < 1048576), mul_comm (Real.log _)]
  exact Nat.le_floor_iff nonneg

end O08DScale20Edges
end


section
namespace O08DScale20Boxes
open O08DScale20Edges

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
noncomputable def logarithm (n : ℕ) : Box := ⟨logBin n,(logBin n:ℤ)+1⟩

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

theorem log_ok {n : ℕ} (hn : 0 < n) : Contains (logarithm n) (1048576 * Real.log (n:ℝ)) := by
  have h := bin_le_log hn
  simp only [Contains,logarithm,Int.cast_natCast,Int.cast_add,Int.cast_one]
  constructor <;> linarith only [h.1,h.2]

def sum {ι : Type} (s : Finset ι) (b : ι → Box) : Box :=
  ⟨∑ i ∈ s, (b i).lo, ∑ i ∈ s, (b i).hi⟩

theorem sum_ok {ι : Type} (s : Finset ι) {b : ι → Box} {f : ι → ℝ} (h : ∀ i ∈ s, Contains (b i) (f i)) :
    Contains (sum s b) (∑ i ∈ s, f i) := by
  simp only [sum,Contains,Int.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1),Finset.sum_le_sum (fun i hi => (h i hi).2)⟩

end O08DScale20Boxes
end

section
noncomputable section
namespace O08DScale20BinTransfer
open Finset O08DBinTransfer O08DAtomTuples
noncomputable section
def binGood (B : ℕ) (bin : ℕ → ℕ) : Prop :=
  ∀ a : Atom B, ((bin (value a):ℝ))/1048576 ≤ Real.log (value a) ∧
    Real.log (value a) ≤ ((bin (value a):ℝ)+1)/1048576

def lowWeight (_k i : ℕ) : ℝ := (i:ℝ)/1048576
def highWeight (k i : ℕ) : ℝ := ((i:ℝ)+k)/1048576

theorem log_bounds {B : ℕ} {bin : ℕ → ℕ} (good : binGood B bin) {k : ℕ} (t : Tuple B k) :
    lowWeight k (index bin t) ≤ Real.log (product t) ∧
      Real.log (product t) ≤ highWeight k (index bin t) := by
  have hlog : Real.log (product t) = ∑ i, Real.log (value (t i)) := by
    simp only [product, Nat.cast_prod]
    rw [Real.log_prod (fun j _ ↦ Nat.cast_ne_zero.mpr (value_pos (t j)).ne')]
  have lo := Finset.sum_le_sum (s:=univ) (fun i _ ↦ (good (t i)).1)
  have hi := Finset.sum_le_sum (s:=univ) (fun i _ ↦ (good (t i)).2)
  simp only [← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lo hi
  rw [hlog]
  simp only [lowWeight,highWeight,index,Nat.cast_sum]
  constructor <;> linarith

private theorem product_pos {B k : ℕ} (t : Tuple B k) : 0 < product t :=
  Finset.prod_pos fun i _ ↦ value_pos (t i)

theorem weighted_power_bounds {q B k c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) (hk : k ≤ 7)
    {bin : ℕ → ℕ} (good : binGood B bin)
    (lo : (j:ℝ)/1048576 ≤ Real.log x) (hi : Real.log x < ((j:ℝ)+1)/1048576) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % q=c % q),
      Real.log n * (O08DLogShort.atoms B^k) n
    (∑ i ∈ (range (j+1)).filter (fun i ↦ i+k≤ j), lowWeight k i * (count q B bin k c i : ℝ)) ≤ mass ∧
    mass ≤ ∑ i ∈ range (j+1), highWeight k i * (count q B bin k c i : ℝ) := by
  classical
  dsimp only
  rw [weighted_power_as_tuples q B k x c hB, weighted_counts, weighted_counts]
  have transfer (t : Tuple B k) : (index bin t+k≤ j → product t≤ x) ∧
      (product t≤ x → index bin t≤ j) := by
    have hh := log_bounds good t
    have hp : (0:ℝ) < product t := by exact_mod_cast product_pos t
    have hx' : (0:ℝ)< x := by exact_mod_cast hx
    constructor
    · intro H
      have hr : (index bin t:ℝ)+k ≤ j := by exact_mod_cast H
      have HL : Real.log (product t) ≤ Real.log x := by
        dsimp [highWeight] at hh; linarith [hh.2]
      exact_mod_cast (Real.log_le_log_iff hp hx').1 HL
    · intro H
      have HL := Real.log_le_log hp (show (product t:ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr : (j:ℝ)+1 ≤ index bin t := by exact_mod_cast (show j+1 ≤ index bin t by omega)
      have hkr : (k:ℝ) ≤ 7 := by exact_mod_cast hk
      dsimp [lowWeight] at hh
      linarith [hh.1]
  constructor <;> apply Finset.sum_le_sum <;> intro t _
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    by_cases H : index bin t+k≤ j ∧ product t % q=c % q
    · simp [H.1,H.2, show index bin t ≤ j by omega, (transfer t).1 H.1, (log_bounds good t).1]
    · split_ifs <;> first | omega | exact Real.log_nonneg (by exact_mod_cast product_pos t) | simp_all
  · simp only [Finset.mem_range,Nat.lt_succ_iff]
    split_ifs with h h' h'
    · exact (log_bounds good t).2
    · exact (h' ⟨(transfer t).2 h.1,h.2⟩).elim
    · unfold highWeight; positivity
    · rfl

end
end O08DScale20BinTransfer
end
end
section
-- Alternating bounds adapted from lzauony, verified module c76ab08e.
noncomputable section
namespace O08DScale20ShortMass
open O08DScale20BinTransfer O08DBinTransfer Finset
noncomputable section

def lo (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ (range (j+1)).filter (fun i ↦ i+k ≤ j),
    lowWeight k i * (count q B bin k c i : ℝ)

def hi (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ range (j+1), highWeight k i * (count q B bin k c i : ℝ)

def shortWeight (m : ℕ) : ℝ := (-1:ℝ)^m / (m+1:ℝ)

def bound (upper : Bool) (q B : ℕ) (bin : ℕ → ℕ) (c j : ℕ) : ℝ :=
  ∑ m ∈ range 7, shortWeight m *
    (if upper = decide (0 ≤ shortWeight m) then hi q B bin (m+1) c j else lo q B bin (m+1) c j)

theorem short_mass_bounds {q B c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) {bin : ℕ → ℕ}
    (good : binGood B bin)
    (jl : (j:ℝ)/1048576 ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/1048576) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % q=c % q), ∑ m ∈ range 7,
      (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (O08DLogShort.atoms B^(m+1)) n
    bound false q B bin c j ≤ mass ∧ mass ≤ bound true q B bin c j := by
  dsimp only
  let f := (range (x+1)).filter (fun n ↦ n % q=c % q)
  let v := fun m ↦ ∑ n ∈ f, Real.log n * (O08DLogShort.atoms B^(m+1)) n
  let sm := fun n : ℕ ↦ ∑ m ∈ range 7,
    (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (O08DLogShort.atoms B^(m+1)) n
  have eq : (∑ n ∈ f, sm n) = ∑ m ∈ range 7, shortWeight m * v m := by
    simp only [sm, shortWeight, v, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  change bound false q B bin c j ≤ (∑ n ∈ f, sm n) ∧
    (∑ n ∈ f, sm n) ≤ bound true q B bin c j
  rw [eq]
  have H (m : ℕ) (hm : m ∈ range 7) : lo q B bin (m+1) c j ≤ v m ∧ v m ≤ hi q B bin (m+1) c j :=
    weighted_power_bounds (q:=q) (c:=c) hB hx (by have := mem_range.mp hm; omega) good jl jh
  constructor <;> apply Finset.sum_le_sum <;> intro m hm
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).1 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).2 (le_of_not_ge h)
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).2 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).1 (le_of_not_ge h)

end
end O08DScale20ShortMass
end

namespace O08DScale20Node
open O08DLogShort O08DWheelCertificate O08DLong O08DDensity
open O08DScale20BinTransfer (binGood)
open Finset
open scoped ArithmeticFunction.Moebius

noncomputable def psi (q a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n

theorem bounds {q B x a j : ℕ} {ρ E : ℝ} (hq : 0 < q) 
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (hprod : x < (B+1)*(B+1)) (hcap : x < 29^8)
    {bin : ℕ → ℕ} (good : binGood B bin)
    (jl : (j:ℝ)/1048576 ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/1048576) :
    let center := ρ * ∑ d ∈ unitDivs q B x, (μ d:ℝ)*mainTerm B x d
    let err := ((nonzeroDivs q B x).card:ℝ)*(2*E*Real.log x)
    O08DScale20ShortMass.bound false q B bin a j + center - err ≤ psi q a x ∧
      psi q a x ≤ O08DScale20ShortMass.bound true q B bin a j + center + err + 9*Real.log x := by
  intro center err
  have hb := O08DScale20ShortMass.short_mass_bounds (q:=q) (c:=a) hB hx good jl jh
  let f := (range (x+1)).filter (fun n => n % q = a)
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := long_estimate hq ha hc den hB hx hE
  have heq : mass B q a x = (∑ n ∈ f,short B n)+(∑ n ∈ f,long B n) := by
    unfold mass f
    rw [Nat.mod_eq_of_lt ha,Finset.sum_add_distrib]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [Nat.mod_eq_of_lt ha] at hb
  change O08DScale20ShortMass.bound false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ O08DScale20ShortMass.bound true q B bin a j at hb
  change |(∑ n ∈ f,long B n)-center| ≤ err at hmu
  obtain ⟨le1,le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1,hb.1,le1],by linarith only [hm.2,hb.2,le2]⟩


theorem bounds_tight {q B x a j : ℕ} {ρ E E0 : ℝ} (hq : 0 < q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E)
    (denB : EndpointBound q wheel B ρ E0) (hB : 0 < B)
    (hx : 1 ≤ x) (hprod : x < (B + 1) * (B + 1)) (hcap : x < 29 ^ 8)
    {bin : ℕ → ℕ} (good : binGood B bin)
    (jl : (j : ℝ) / 1048576 ≤ Real.log x) (jh : Real.log x < ((j : ℝ) + 1) / 1048576) :
    let center := ρ * ∑ d ∈ unitDivs q B x, (μ d : ℝ) * mainTerm B x d
    let err := ((nonzeroDivs q B x).card : ℝ) * (2 * E * Real.log x) -
      (E - E0) * (((nonzeroDivs q B x).card : ℝ) * Real.log (B : ℝ) +
        ∑ d ∈ nonzeroDivs q B x, Real.log (d : ℝ))
    O08DScale20ShortMass.bound false q B bin a j + center - err ≤ psi q a x ∧
      psi q a x ≤ O08DScale20ShortMass.bound true q B bin a j + center + err + 9 * Real.log x := by
  intro center err
  have hb := O08DScale20ShortMass.short_mass_bounds (q := q) (c := a) hB hx good jl jh
  let f := (range (x + 1)).filter (fun n => n % q = a)
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := long_estimate_tight (x := x) hq ha hc den denB hB
  have heq : mass B q a x = (∑ n ∈ f, short B n) + (∑ n ∈ f, long B n) := by
    unfold mass f
    rw [Nat.mod_eq_of_lt ha, Finset.sum_add_distrib]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [Nat.mod_eq_of_lt ha] at hb
  change O08DScale20ShortMass.bound false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ O08DScale20ShortMass.bound true q B bin a j at hb
  change |(∑ n ∈ f, long B n) - center| ≤ err at hmu
  obtain ⟨le1, le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1, hb.1, le1], by linarith only [hm.2, hb.2, le2]⟩

end O08DScale20Node
end


section
namespace O08DScale20ShortInt
open Finset O08DScale20Boxes O08DBinTransfer O08DScale20BinTransfer O08DScale20ShortMass O08DScale20Edges
noncomputable section

def row (q B k a j : ℕ) : Box :=
  ⟨((∑ i ∈ (range (j+1)).filter (fun i => i+k ≤ j), i*count q B logBin k a i : ℕ):ℤ),
    ((∑ i ∈ range (j+1), (i+k)*count q B logBin k a i : ℕ):ℤ)⟩

private theorem row_endpoints (q B k a j : ℕ) :
    ((row q B k a j).lo:ℝ) = 1048576 * lo q B logBin k a j ∧
    ((row q B k a j).hi:ℝ) = 1048576 * hi q B logBin k a j := by
  constructor <;> simp only [row,lo,hi,lowWeight,highWeight,Int.cast_natCast,Nat.cast_sum,
    Nat.cast_mul,Nat.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_add,Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro i h <;> ring

def coeff (m : ℕ) : ℤ :=
  match m with
  | 0 => 420 | 1 => -210 | 2 => 140 | 3 => -105 | 4 => 84 | 5 => -70 | 6 => 60 | _ => 0

def shortBox (q B a j : ℕ) := sum (range 7) (fun m => times (coeff m) (row q B (m+1) a j))

private theorem signed_endpoints {b : Box} {l u : ℝ} (hl : (b.lo:ℝ) = 1048576 * l)
    (hu : (b.hi:ℝ) = 1048576 * u) {m : ℕ} (hm : m < 7) :
    ((times (coeff m) b).lo:ℝ) = (420*1048576)*(shortWeight m *
      (if false = decide (0 ≤ shortWeight m) then u else l)) ∧
    ((times (coeff m) b).hi:ℝ) = (420*1048576)*(shortWeight m *
      (if true = decide (0 ≤ shortWeight m) then u else l)) := by
  interval_cases m <;> norm_num [coeff,shortWeight,times,hl,hu] <;> constructor <;> ring

theorem endpoints (q B a j : ℕ) :
    ((shortBox q B a j).lo:ℝ) = (420*1048576)*bound false q B logBin a j ∧
    ((shortBox q B a j).hi:ℝ) = (420*1048576)*bound true q B logBin a j := by
  have pt (m : ℕ) (hm : m ∈ range 7) :=
    signed_endpoints (row_endpoints q B (m+1) a j).1 (row_endpoints q B (m+1) a j).2 (mem_range.mp hm)
  simp only [shortBox,sum,Int.cast_sum,bound,Finset.mul_sum]
  exact ⟨sum_congr rfl (fun m hm => (pt m hm).1),sum_congr rfl (fun m hm => (pt m hm).2)⟩

end
end O08DScale20ShortInt
end


section
namespace O08DCenter
open Finset O08DScale17Edges O08DScale17Boxes O08DLong O08DLogShort O08DDensity
open scoped ArithmeticFunction.Moebius
noncomputable section

abbrev F : ℕ := 281474976710656
abbrev R0 : ℕ := 131072
abbrev phiWheel : ℕ := 36495360
abbrev B0 : ℕ := 250000000
abbrev FW : ℕ := F * wheel
abbrev jb0 : ℕ := 2534535

private def pow17 : ℕ → ℕ → ℕ × ℕ
  | 0, _ => O08DScale17Edges.one
  | d + 1, j =>
    if j = 0 then O08DScale17Edges.one else
      match pow17 d (j / 2) with
      | (a, b) =>
        match O08DScale17Edges.mul (a, b) (a, b) with
        | (sa, sb) => if j % 2 = 0 then (sa, sb) else O08DScale17Edges.mul (sa, sb) O08DScale17Edges.unit

private theorem pow17_covers : ∀ d j, j < 2 ^ d → O08DScale17Edges.Covers j (pow17 d j)
  | 0, j, hj => by
    have : j = 0 := by omega
    subst this; exact O08DScale17Edges.one_covers
  | d + 1, j, hj => by
    unfold pow17
    by_cases hz : j = 0
    · rw [ite_eq_left hz]; subst hz; exact O08DScale17Edges.one_covers
    · rw [ite_eq_right hz]
      have hsq := O08DScale17Edges.mul_covers (pow17_covers d (j / 2) (by rw [pow_succ] at hj; omega))
        (pow17_covers d (j / 2) (by rw [pow_succ] at hj; omega))
      dsimp only
      by_cases hp : j % 2 = 0
      · rw [ite_eq_left hp]; simpa [show j / 2 + j / 2 = j by omega] using hsq
      · rw [ite_eq_right hp]; simpa [show j / 2 + j / 2 + 1 = j by omega] using O08DScale17Edges.mul_covers hsq O08DScale17Edges.unit_covers

theorem jb0_le : jb0 ≤ O08DScale17Edges.logBin B0 :=
  (O08DScale17Edges.index_le (pow17_covers 22 jb0 (by decide)) (by decide +kernel) (by decide)).mpr (by decide +kernel)

theorem coprime_of_dvd_wheel_six {q d : ℕ} (hq : q ∣ wheel ^ 6) (hd : d.Coprime wheel) :
    d.Coprime q :=
  (hd.pow_right 6).coprime_dvd_right hq

theorem unitDivs_eq_divs {q B x : ℕ} (hq : q ∣ wheel ^ 6) :
    unitDivs q B x = divs B x := by
  ext d
  simp only [unitDivs, divs, mem_filter]
  exact ⟨fun h => h.1, fun h => ⟨h, coprime_of_dvd_wheel_six hq h.2⟩⟩

def allNonzeroDivs (B x : ℕ) := (divs B x).filter fun d => μ d ≠ 0

theorem nonzeroDivs_eq {q B x : ℕ} (hq : q ∣ wheel ^ 6) :
    nonzeroDivs q B x = allNonzeroDivs B x := by
  simp only [nonzeroDivs, allNonzeroDivs, unitDivs_eq_divs hq]

private theorem small_not_coprime_wheel {m : ℕ} (hm1 : 1 < m) (hm29 : m < 29) :
    ¬ m.Coprime wheel := by
  have key : ∀ n < 29, 1 < n → ¬ n.Coprime 223092870 := by decide +kernel
  exact key m hm29 hm1

theorem unitDivs_erase_prime {q B x : ℕ} (hp : q.Prime) (hqw : q.Coprime wheel)
    (hqhi : x / B < 29 * q) :
    unitDivs q B x = (divs B x).erase q := by
  ext d
  simp only [unitDivs, mem_filter, mem_erase]
  constructor
  · rintro ⟨hd, hdc⟩
    refine ⟨?_, hd⟩
    intro hdq; subst hdq
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at hdc
    exact hp.ne_one hdc
  · rintro ⟨hne, hd⟩
    refine ⟨hd, ?_⟩
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    rintro ⟨m, rfl⟩
    have hdI := mem_Icc.mp (mem_filter.mp hd).1
    have hdw := (mem_filter.mp hd).2
    have hm1 : 1 < m := by
      rcases m with _ | _ | m
      · simp at hdI
      · simp at hne
      · omega
    have hmw : m.Coprime wheel := (Nat.coprime_mul_iff_left.mp hdw).2
    have hm29 : 29 ≤ m := by
      by_contra hlt
      exact small_not_coprime_wheel hm1 (Nat.lt_of_not_le hlt) hmw
    have hmul : 29 * q ≤ q * m := by rw [Nat.mul_comm q m]; exact Nat.mul_le_mul_right q hm29
    omega

theorem mem_divs_prime {q B x : ℕ} (hp : q.Prime) (hqw : q.Coprime wheel) (hqlo : q ≤ x / B) :
    q ∈ divs B x := by
  simp only [divs, mem_filter, mem_Icc]
  exact ⟨⟨hp.pos, hqlo⟩, hqw⟩

theorem nonzeroDivs_erase_prime {q B x : ℕ} (hp : q.Prime) (hqw : q.Coprime wheel)
    (hqhi : x / B < 29 * q) :
    nonzeroDivs q B x = (allNonzeroDivs B x).erase q := by
  ext d
  simp only [nonzeroDivs, allNonzeroDivs, unitDivs_erase_prime hp hqw hqhi, mem_filter, mem_erase]
  tauto

theorem mem_allNonzeroDivs_prime {q B x : ℕ} (hp : q.Prime) (hqw : q.Coprime wheel) (hqlo : q ≤ x / B) :
    q ∈ allNonzeroDivs B x := by
  simp only [allNonzeroDivs, mem_filter]
  refine ⟨mem_divs_prime hp hqw hqlo, ?_⟩
  rw [ArithmeticFunction.moebius_apply_prime hp]; decide

theorem errorBound_of_wheel_six {q w : ℕ} {ρ E : ℝ}
    (h1 : wheel ∣ w) (h2 : w ∣ wheel ^ 6) (hb : ErrorBound q w ρ E) :
    ErrorBound q wheel ρ E := by
  intro a ha hc t ht
  have h := hb a ha hc t ht
  have heq : points q wheel a t = points q w a t := by
    ext n
    simp only [points, mem_filter]
    constructor
    · rintro ⟨hi, hn, hm⟩
      exact ⟨hi, (hn.pow_right 6).coprime_dvd_right h2, hm⟩
    · rintro ⟨hi, hn, hm⟩
      exact ⟨hi, hn.coprime_dvd_right h1, hm⟩
  simpa only [O08DDensity.count, ← heq] using h

theorem endpointBound_of_wheel_six {q w B : ℕ} {ρ E : ℝ}
    (h1 : wheel ∣ w) (h2 : w ∣ wheel ^ 6) (hb : EndpointBound q w B ρ E) :
    EndpointBound q wheel B ρ E := by
  intro a ha hc
  have h := hb a ha hc
  have heq : points q wheel a B = points q w a B := by
    ext n
    simp only [points, mem_filter]
    constructor
    · rintro ⟨hi, hn, hm⟩
      exact ⟨hi, (hn.pow_right 6).coprime_dvd_right h2, hm⟩
    · rintro ⟨hi, hn, hm⟩
      exact ⟨hi, hn.coprime_dvd_right h1, hm⟩
  simpa only [O08DDensity.count, ← heq] using h

theorem errorBound_of_mul_wheel {q : ℕ} {ρ E : ℝ}
    (hb : ErrorBound q (q * wheel) ρ E) : ErrorBound q wheel ρ E := by
  intro a ha hc t ht
  have h := hb a ha hc t ht
  have heq : points q wheel a t = points q (q * wheel) a t := by
    ext n
    simp only [points, mem_filter, Nat.coprime_mul_iff_right]
    constructor
    · rintro ⟨hi, hnw, hmod⟩
      have hnq : n.Coprime q := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
        exact hc
      exact ⟨hi, ⟨hnq, hnw⟩, hmod⟩
    · rintro ⟨hi, ⟨_, hnw⟩, hmod⟩
      exact ⟨hi, hnw, hmod⟩
  simpa only [O08DDensity.count, ← heq] using h

def invBox (D : Finset ℕ) : Box := sum D (fun d => reciprocal ((F : ℤ) * μ d) d)
def logBox (D : Finset ℕ) : Box := sum D (fun d => times (μ d) (logarithm d))
def total (D : Finset ℕ) : ℤ := ∑ d ∈ D, μ d
def sumLogDivs (D : Finset ℕ) : ℕ := ∑ d ∈ D, O08DScale17Edges.logBin d

def centerOf (D : Finset ℕ) (B x : ℕ) : Box :=
  let lx := sub (logarithm x) (point R0)
  let lb := sub (logarithm B) (point R0)
  sub (times x (posProd lx (invBox D)))
    (times ((B : ℤ) * F) (add (times (total D) lb) (logBox D)))

def center (B x : ℕ) : Box := centerOf (divs B x) B x

theorem regroupOf (D : Finset ℕ) (B x : ℕ) (bp : 0 < B) (hpos : ∀ d ∈ D, 0 < d) :
    ∑ d ∈ D, (μ d : ℝ) * mainTerm B x d =
      (x : ℝ) * (Real.log x - 1) * (∑ d ∈ D, (μ d : ℝ) / d) -
      B * ((∑ d ∈ D, (μ d : ℝ)) * (Real.log B - 1) +
        ∑ d ∈ D, (μ d : ℝ) * Real.log d) := by
  calc
    _ = ∑ d ∈ D, ((x : ℝ) * (Real.log x - 1) * ((μ d : ℝ) / d) -
        B * ((μ d : ℝ) * (Real.log B - 1) + (μ d : ℝ) * Real.log d)) := by
      apply sum_congr rfl
      intro d hd
      have hp := hpos d hd
      rw [mainTerm, Real.log_mul (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr bp.ne')]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]

theorem centerOf_ok {D : Finset ℕ} {B x : ℕ} (bp : 0 < B) (xp : 3 ≤ x) (hpos : ∀ d ∈ D, 0 < d) :
    Contains (centerOf D B x) ((F : ℝ) * R0 * ∑ d ∈ D, (μ d : ℝ) * mainTerm B x d) := by
  have invH : Contains (invBox D) ((F : ℝ) * ∑ d ∈ D, (μ d : ℝ) / d) := by
    have z := sum_ok D (fun d hd => reciprocal_ok ((F : ℤ) * μ d) (hpos d hd))
    rw [Finset.mul_sum]
    simpa only [invBox, Int.cast_mul, Int.cast_natCast, mul_div_assoc] using z
  have logH : Contains (logBox D) ((R0 : ℝ) * ∑ d ∈ D, (μ d : ℝ) * Real.log d) := by
    have z := sum_ok D (fun d hd => times_ok (μ d) (log_ok (hpos d hd)))
    change Contains (logBox D) _ at z
    rw [Finset.mul_sum]
    convert z using 1
    apply sum_congr rfl
    intro d _
    ring
  have x0 : 0 < x := by omega
  have lx := sub_ok (log_ok x0) (point_ok (R0 : ℤ))
  have lb := sub_ok (log_ok bp) (point_ok (R0 : ℤ))
  have ge : 1 ≤ Real.log (x : ℝ) := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr x0)).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast xp))
  have xx := mul_ok (show 0 ≤ 131072 * Real.log (x : ℝ) - ((R0 : ℤ) : ℝ) by norm_num; linarith only [ge]) lx invH
  have z := sub_ok (times_ok (x : ℤ) xx)
    (times_ok ((B : ℤ) * F) (add_ok (times_ok (total D) lb) logH))
  change Contains (centerOf D B x) _ at z
  rw [regroupOf D B x bp hpos]
  convert z using 1
  unfold total
  push_cast
  ring

theorem center_ok {B x : ℕ} (bp : 0 < B) (xp : 3 ≤ x) :
    Contains (center B x) ((F : ℝ) * R0 * ∑ d ∈ divs B x, (μ d : ℝ) * mainTerm B x d) :=
  centerOf_ok bp xp (fun _ hd => (mem_Icc.mp (mem_filter.mp hd).1).1)

theorem centerPrime_ok {q B x : ℕ} (bp : 0 < B) (xp : 3 ≤ x) :
    Contains (centerOf ((divs B x).erase q) B x)
      ((F : ℝ) * R0 * ∑ d ∈ (divs B x).erase q, (μ d : ℝ) * mainTerm B x d) :=
  centerOf_ok bp xp (fun _ hd => (mem_Icc.mp (mem_filter.mp (mem_of_mem_erase hd)).1).1)

theorem sumLogDivs_le_sum_log {D : Finset ℕ} (hpos : ∀ d ∈ D, 0 < d) :
    (sumLogDivs D : ℝ) / (R0 : ℝ) ≤ ∑ d ∈ D, Real.log (d : ℝ) := by
  unfold sumLogDivs
  rw [Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_le_sum fun d hd => (O08DScale17Edges.bin_le_log (hpos d hd)).1

end
end O08DCenter
end

section
namespace O08DIntegerNode
open Finset O08DCenter O08DLong O08DLogShort O08DDensity O08DScale17Boxes
open scoped ArithmeticFunction.Moebius
noncomputable section

def qMul (q : ℕ) : ℕ := if q ∣ wheel ^ 6 then 1 else if q = 87 then 29 else if q = 93 then 31 else q
def cMul (q : ℕ) : ℕ := if q ∣ wheel ^ 6 then 1 else if q = 87 then 28 else if q = 93 then 30 else q.totient
def FWq (q : ℕ) : ℕ := FW * qMul q
def fac (q : ℕ) : ℕ := FWq q * q.totient
def den (s q : ℕ) : ℕ := 420 * (s * R0) * fac q

private theorem clear_den_tight {f rd R₀ s F₀ H ρ z d J L m l u sl su cl cu sv S v : ℝ}
    (hf : 0 ≤ f) (hH : 0 ≤ H) (hs : 0 ≤ s) (hz : 0 ≤ z) (hd : 0 ≤ d) (hR : 0 < R₀)
    (rden : rd = 420 * (s * R₀) * f) (rcenter : rd * ρ = 420 * s * H * (F₀ * R₀))
    (hlog : s * R₀ * L ≤ J) (hsave : sv / R₀ ≤ S)
    (slo : sl = (420 * (s * R₀)) * l) (shi : su = (420 * (s * R₀)) * u)
    (clo : cl ≤ F₀ * R₀ * m) (chi : F₀ * R₀ * m ≤ cu)
    (vl : l + ρ * m - (z * (d * L) - S) ≤ v) (vu : v ≤ u + ρ * m + (z * (d * L) - S) + 9 * L) :
    f * sl + 420 * s * H * cl - (420 * f * z * d * J - 420 * s * f * sv) ≤ rd * v ∧
    rd * v ≤ f * su + 420 * s * H * cu + (420 * f * (z * d + 9) * J - 420 * s * f * sv) := by
  have rd0 : 0 ≤ rd := by rw [rden]; positivity
  have cL := mul_le_mul_of_nonneg_left clo (show 0 ≤ 420 * s * H by positivity)
  have cU := mul_le_mul_of_nonneg_left chi (show 0 ≤ 420 * s * H by positivity)
  have cE : rd * (ρ * m) = 420 * s * H * (F₀ * R₀ * m) := by rw [← mul_assoc, rcenter]; ring
  have eL := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 420 * f * z * d by positivity)
  have eU := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 420 * f * (z * d + 9) by positivity)
  have hS : 420 * s * f * sv ≤ rd * S := by
    have h1 := mul_le_mul_of_nonneg_left hsave rd0
    have h2 : rd * (sv / R₀) = 420 * s * f * sv := by rw [rden]; field_simp [hR.ne']
    linarith only [h1, h2]
  have lv := mul_le_mul_of_nonneg_left vl rd0
  have uv := mul_le_mul_of_nonneg_left vu rd0
  simp only [mul_add, mul_sub, cE] at lv uv
  rw [slo, shi]
  rw [rden] at lv uv hS ⊢
  constructor <;> linarith only [cL, cU, eL, eU, hS, lv, uv]

def psi (q a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n

theorem psi_mono (q a : ℕ) : Monotone (psi q a) := by
  intro l n hln
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hln)))
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

def boxWith (s shMul q E E0 j nz sumLogNz : ℕ) (shLo shHi : ℤ) (c : Box) : Box :=
  let f := (fac q : ℤ)
  let cm := (cMul q : ℤ)
  let J := ((shMul * (j + 1) : ℕ) : ℤ)
  let sv := (((E - E0) * (nz * jb0 + sumLogNz) : ℕ) : ℤ)
  ⟨f * ((shMul : ℤ) * shLo) + 420 * (s : ℤ) * phiWheel * cm * c.lo
     - (420 * f * (nz : ℤ) * (2 * (E : ℤ)) * J - 420 * (s : ℤ) * f * sv),
   f * ((shMul : ℤ) * shHi) + 420 * (s : ℤ) * phiWheel * cm * c.hi
     + (420 * f * ((nz : ℤ) * (2 * (E : ℤ)) + 9) * J - 420 * (s : ℤ) * f * sv)⟩

private theorem save_le_real {D : Finset ℕ} {E E0 : ℕ} (hE0 : E0 ≤ E) (hpos : ∀ d ∈ D, 0 < d) :
    (((E - E0) * (D.card * jb0 + sumLogDivs D) : ℕ) : ℝ) / (R0 : ℝ) ≤
      ((E : ℝ) - (E0 : ℝ)) * ((D.card : ℝ) * Real.log (B0 : ℝ) + ∑ d ∈ D, Real.log (d : ℝ)) := by
  have hEE : ((E - E0 : ℕ) : ℝ) = (E : ℝ) - (E0 : ℝ) := Nat.cast_sub hE0
  have hEE0 : (0 : ℝ) ≤ (E : ℝ) - (E0 : ℝ) := by linarith only [show (E0 : ℝ) ≤ (E : ℝ) by exact_mod_cast hE0]
  have hB : (jb0 : ℝ) / (R0 : ℝ) ≤ Real.log (B0 : ℝ) := by
    have h1 : (jb0 : ℝ) ≤ (O08DScale17Edges.logBin B0 : ℝ) := by exact_mod_cast jb0_le
    have h2 := (O08DScale17Edges.bin_le_log (by decide : 0 < B0)).1
    have hR : (0 : ℝ) < R0 := by norm_num [R0]
    exact (div_le_div_of_nonneg_right h1 hR.le).trans h2
  have hS := sumLogDivs_le_sum_log hpos
  push_cast
  rw [hEE, mul_div_assoc, add_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)) hS) hEE0

private theorem rcenter_dvd {s q : ℕ} (hq : 0 < q) (hdvd : q ∣ wheel ^ 6) :
    (den s q : ℝ) * ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) =
      420 * (s : ℝ) * ((phiWheel : ℝ) * (cMul q : ℝ)) * ((F : ℝ) * R0) := by
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have wpos : (0 : ℝ) < wheel := by norm_num [wheel]
  unfold den fac FWq FW qMul cMul
  simp only [hdvd, ite_true]
  push_cast; field_simp

theorem sound16 {q E E0 a x : ℕ} (hq : 0 < q) (hdvd : q ∣ wheel ^ 6) (hE0 : E0 ≤ E)
    (ha : a < q) (hc : a.Coprime q)
    (rho : ErrorBound q wheel ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) (E : ℝ))
    (rhoB : EndpointBound q wheel B0 ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) (E0 : ℝ))
    (xp : 3 ≤ x) (hx' : x < 29 ^ 8) :
    let j := O08DScale16Edges.logBin x
    let sh := O08DScale16ShortInt.shortBox q B0 a j
    let Nz := allNonzeroDivs B0 x
    Contains (boxWith 1 2 q E E0 j Nz.card (sumLogDivs Nz) sh.lo sh.hi (center B0 x))
      ((den 1 q : ℝ) * psi q a x) := by
  have hg : O08DScale16BinTransfer.binGood B0 O08DScale16Edges.logBin := fun t =>
    let h := O08DScale16Edges.bin_le_log (O08DAtomTuples.value_pos t); ⟨h.1, h.2.le⟩
  have binH := O08DScale16Edges.bin_le_log (n := x) (by omega)
  have th := O08DScale16Node.bounds_tight hq ha hc rho rhoB (by decide : 0 < B0) (by omega)
    (hx'.trans (by decide : 29 ^ 8 < (B0 + 1) * (B0 + 1))) hx' hg binH.1 binH.2
  rw [unitDivs_eq_divs hdvd, nonzeroDivs_eq hdvd] at th
  have cc := center_ok (B := B0) (by decide) xp
  have ss := O08DScale16ShortInt.endpoints q B0 a (O08DScale16Edges.logBin x)
  have rden : (den 1 q : ℝ) = 420 * ((1 : ℝ) * R0) * (fac q : ℝ) := by unfold den; push_cast; ring
  have rc := rcenter_dvd (s := 1) hq hdvd
  have hsave := save_le_real hE0 (D := allNonzeroDivs B0 x) (fun _ hd =>
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1)
  have H := @clear_den_tight (fac q : ℝ) (den 1 q : ℝ) R0 1 F ((phiWheel : ℝ) * (cMul q : ℝ))
    ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) ((allNonzeroDivs B0 x).card : ℝ) (2 * (E : ℝ))
    (((2 * (O08DScale16Edges.logBin x + 1) : ℕ) : ℝ)) (Real.log (x : ℝ))
    (∑ d ∈ divs B0 x, (μ d : ℝ) * mainTerm B0 x d)
    _ _ ((2 : ℤ) * (O08DScale16ShortInt.shortBox q B0 a (O08DScale16Edges.logBin x)).lo : ℤ)
    ((2 : ℤ) * (O08DScale16ShortInt.shortBox q B0 a (O08DScale16Edges.logBin x)).hi : ℤ)
    _ _ (((E - E0) * ((allNonzeroDivs B0 x).card * jb0 + sumLogDivs (allNonzeroDivs B0 x)) : ℕ) : ℝ)
    _ (psi q a x) (Nat.cast_nonneg _) (by positivity) (by norm_num)
    (Nat.cast_nonneg _) (by positivity) (by norm_num) rden rc
    (by push_cast; change (1 : ℝ) * 131072 * Real.log (x : ℝ) ≤ 2 * ((O08DScale16Edges.logBin x : ℝ) + 1); linarith only [binH.2])
    hsave
    (by push_cast; rw [ss.1]; norm_num [R0]; ring)
    (by push_cast; rw [ss.2]; norm_num [R0]; ring) cc.1 cc.2 th.1 th.2
  simpa only [Contains, boxWith, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_one, Nat.cast_one, mul_assoc] using H

theorem sound17 {q E E0 a x : ℕ} (hq : 0 < q) (hdvd : q ∣ wheel ^ 6) (hE0 : E0 ≤ E)
    (ha : a < q) (hc : a.Coprime q)
    (rho : ErrorBound q wheel ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) (E : ℝ))
    (rhoB : EndpointBound q wheel B0 ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) (E0 : ℝ))
    (xp : 3 ≤ x) (hx' : x < 29 ^ 8) :
    let j := O08DScale17Edges.logBin x
    let sh := O08DScale17ShortInt.shortBox q B0 a j
    let Nz := allNonzeroDivs B0 x
    Contains (boxWith 1 1 q E E0 j Nz.card (sumLogDivs Nz) sh.lo sh.hi (center B0 x))
      ((den 1 q : ℝ) * psi q a x) := by
  have hg : O08DScale17BinTransfer.binGood B0 O08DScale17Edges.logBin := fun t =>
    let h := O08DScale17Edges.bin_le_log (O08DAtomTuples.value_pos t); ⟨h.1, h.2.le⟩
  have binH := O08DScale17Edges.bin_le_log (n := x) (by omega)
  have th := O08DScale17Node.bounds_tight hq ha hc rho rhoB (by decide : 0 < B0) (by omega)
    (hx'.trans (by decide : 29 ^ 8 < (B0 + 1) * (B0 + 1))) hx' hg binH.1 binH.2
  rw [unitDivs_eq_divs hdvd, nonzeroDivs_eq hdvd] at th
  have cc := center_ok (B := B0) (by decide) xp
  have ss := O08DScale17ShortInt.endpoints q B0 a (O08DScale17Edges.logBin x)
  have rden : (den 1 q : ℝ) = 420 * ((1 : ℝ) * R0) * (fac q : ℝ) := by unfold den; push_cast; ring
  have rc := rcenter_dvd (s := 1) hq hdvd
  have hsave := save_le_real hE0 (D := allNonzeroDivs B0 x) (fun _ hd =>
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1)
  have H := @clear_den_tight (fac q : ℝ) (den 1 q : ℝ) R0 1 F ((phiWheel : ℝ) * (cMul q : ℝ))
    ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) ((allNonzeroDivs B0 x).card : ℝ) (2 * (E : ℝ))
    (((1 * (O08DScale17Edges.logBin x + 1) : ℕ) : ℝ)) (Real.log (x : ℝ))
    (∑ d ∈ divs B0 x, (μ d : ℝ) * mainTerm B0 x d)
    _ _ ((1 : ℤ) * (O08DScale17ShortInt.shortBox q B0 a (O08DScale17Edges.logBin x)).lo : ℤ)
    ((1 : ℤ) * (O08DScale17ShortInt.shortBox q B0 a (O08DScale17Edges.logBin x)).hi : ℤ)
    _ _ (((E - E0) * ((allNonzeroDivs B0 x).card * jb0 + sumLogDivs (allNonzeroDivs B0 x)) : ℕ) : ℝ)
    _ (psi q a x) (Nat.cast_nonneg _) (by positivity) (by norm_num)
    (Nat.cast_nonneg _) (by positivity) (by norm_num) rden rc
    (by push_cast; change (1 : ℝ) * 131072 * Real.log (x : ℝ) ≤ 1 * ((O08DScale17Edges.logBin x : ℝ) + 1); linarith only [binH.2])
    hsave
    (by push_cast; rw [ss.1]; norm_num [R0])
    (by push_cast; rw [ss.2]; norm_num [R0]) cc.1 cc.2 th.1 th.2
  simpa only [Contains, boxWith, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_one, Nat.cast_one, mul_assoc] using H

theorem sound18 {q E E0 a x : ℕ} (hq : 0 < q) (hdvd : q ∣ wheel ^ 6) (hE0 : E0 ≤ E)
    (ha : a < q) (hc : a.Coprime q)
    (rho : ErrorBound q wheel ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) (E : ℝ))
    (rhoB : EndpointBound q wheel B0 ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) (E0 : ℝ))
    (xp : 3 ≤ x) (hx' : x < 29 ^ 8) :
    let j := O08DScale18Edges.logBin x
    let sh := O08DScale18ShortInt.shortBox q B0 a j
    let Nz := allNonzeroDivs B0 x
    Contains (boxWith 2 1 q E E0 j Nz.card (sumLogDivs Nz) sh.lo sh.hi (center B0 x))
      ((den 2 q : ℝ) * psi q a x) := by
  have hg : O08DScale18BinTransfer.binGood B0 O08DScale18Edges.logBin := fun t =>
    let h := O08DScale18Edges.bin_le_log (O08DAtomTuples.value_pos t); ⟨h.1, h.2.le⟩
  have binH := O08DScale18Edges.bin_le_log (n := x) (by omega)
  have th := O08DScale18Node.bounds_tight hq ha hc rho rhoB (by decide : 0 < B0) (by omega)
    (hx'.trans (by decide : 29 ^ 8 < (B0 + 1) * (B0 + 1))) hx' hg binH.1 binH.2
  rw [unitDivs_eq_divs hdvd, nonzeroDivs_eq hdvd] at th
  have cc := center_ok (B := B0) (by decide) xp
  have ss := O08DScale18ShortInt.endpoints q B0 a (O08DScale18Edges.logBin x)
  have rden : (den 2 q : ℝ) = 420 * ((2 : ℝ) * R0) * (fac q : ℝ) := by unfold den; push_cast; ring
  have rc := rcenter_dvd (s := 2) hq hdvd
  have hsave := save_le_real hE0 (D := allNonzeroDivs B0 x) (fun _ hd =>
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1)
  have H := @clear_den_tight (fac q : ℝ) (den 2 q : ℝ) R0 2 F ((phiWheel : ℝ) * (cMul q : ℝ))
    ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) ((allNonzeroDivs B0 x).card : ℝ) (2 * (E : ℝ))
    (((1 * (O08DScale18Edges.logBin x + 1) : ℕ) : ℝ)) (Real.log (x : ℝ))
    (∑ d ∈ divs B0 x, (μ d : ℝ) * mainTerm B0 x d)
    _ _ ((1 : ℤ) * (O08DScale18ShortInt.shortBox q B0 a (O08DScale18Edges.logBin x)).lo : ℤ)
    ((1 : ℤ) * (O08DScale18ShortInt.shortBox q B0 a (O08DScale18Edges.logBin x)).hi : ℤ)
    _ _ (((E - E0) * ((allNonzeroDivs B0 x).card * jb0 + sumLogDivs (allNonzeroDivs B0 x)) : ℕ) : ℝ)
    _ (psi q a x) (Nat.cast_nonneg _) (by positivity) (by norm_num)
    (Nat.cast_nonneg _) (by positivity) (by norm_num) rden rc
    (by push_cast; change (2 : ℝ) * 131072 * Real.log (x : ℝ) ≤ 1 * ((O08DScale18Edges.logBin x : ℝ) + 1); linarith only [binH.2])
    hsave
    (by push_cast; rw [ss.1]; norm_num [R0])
    (by push_cast; rw [ss.2]; norm_num [R0]) cc.1 cc.2 th.1 th.2
  simpa only [Contains, boxWith, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_one, Nat.cast_one, mul_assoc] using H

theorem sound20 {q E E0 a x : ℕ} (hq : 0 < q) (hdvd : q ∣ wheel ^ 6) (hE0 : E0 ≤ E)
    (ha : a < q) (hc : a.Coprime q)
    (rho : ErrorBound q wheel ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) (E : ℝ))
    (rhoB : EndpointBound q wheel B0 ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) (E0 : ℝ))
    (xp : 3 ≤ x) (hx' : x < 29 ^ 8) :
    let j := O08DScale20Edges.logBin x
    let sh := O08DScale20ShortInt.shortBox q B0 a j
    let Nz := allNonzeroDivs B0 x
    Contains (boxWith 8 1 q E E0 j Nz.card (sumLogDivs Nz) sh.lo sh.hi (center B0 x))
      ((den 8 q : ℝ) * psi q a x) := by
  have hg : O08DScale20BinTransfer.binGood B0 O08DScale20Edges.logBin := fun t =>
    let h := O08DScale20Edges.bin_le_log (O08DAtomTuples.value_pos t); ⟨h.1, h.2.le⟩
  have binH := O08DScale20Edges.bin_le_log (n := x) (by omega)
  have th := O08DScale20Node.bounds_tight hq ha hc rho rhoB (by decide : 0 < B0) (by omega)
    (hx'.trans (by decide : 29 ^ 8 < (B0 + 1) * (B0 + 1))) hx' hg binH.1 binH.2
  rw [unitDivs_eq_divs hdvd, nonzeroDivs_eq hdvd] at th
  have cc := center_ok (B := B0) (by decide) xp
  have ss := O08DScale20ShortInt.endpoints q B0 a (O08DScale20Edges.logBin x)
  have rden : (den 8 q : ℝ) = 420 * ((8 : ℝ) * R0) * (fac q : ℝ) := by unfold den; push_cast; ring
  have rc := rcenter_dvd (s := 8) hq hdvd
  have hsave := save_le_real hE0 (D := allNonzeroDivs B0 x) (fun _ hd =>
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1)
  have H := @clear_den_tight (fac q : ℝ) (den 8 q : ℝ) R0 8 F ((phiWheel : ℝ) * (cMul q : ℝ))
    ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) ((allNonzeroDivs B0 x).card : ℝ) (2 * (E : ℝ))
    (((1 * (O08DScale20Edges.logBin x + 1) : ℕ) : ℝ)) (Real.log (x : ℝ))
    (∑ d ∈ divs B0 x, (μ d : ℝ) * mainTerm B0 x d)
    _ _ ((1 : ℤ) * (O08DScale20ShortInt.shortBox q B0 a (O08DScale20Edges.logBin x)).lo : ℤ)
    ((1 : ℤ) * (O08DScale20ShortInt.shortBox q B0 a (O08DScale20Edges.logBin x)).hi : ℤ)
    _ _ (((E - E0) * ((allNonzeroDivs B0 x).card * jb0 + sumLogDivs (allNonzeroDivs B0 x)) : ℕ) : ℝ)
    _ (psi q a x) (Nat.cast_nonneg _) (by positivity) (by norm_num)
    (Nat.cast_nonneg _) (by positivity) (by norm_num) rden rc
    (by push_cast; change (8 : ℝ) * 131072 * Real.log (x : ℝ) ≤ 1 * ((O08DScale20Edges.logBin x : ℝ) + 1); linarith only [binH.2])
    hsave
    (by push_cast; rw [ss.1]; norm_num [R0])
    (by push_cast; rw [ss.2]; norm_num [R0]) cc.1 cc.2 th.1 th.2
  simpa only [Contains, boxWith, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_one, Nat.cast_one, mul_assoc] using H

/-- Exact integer ceiling/floor targets for `q.totient * shortBox` on interval `[l, u]`. -/
def targetLo (s shMul q E E0 jL nzL sumLogL u l : ℕ) (cLo : ℤ) : ℤ :=
  let v := min u (10 ^ 11)
  let w := max l (10 ^ 10)
  let sq := Nat.sqrt w
  let fwq := (FWq q : ℤ)
  let D := fwq * (shMul : ℤ)
  let J := ((shMul * (jL + 1) : ℕ) : ℤ)
  let sv := (((E - E0) * (nzL * jb0 + sumLogL) : ℕ) : ℤ)
  let num : ℤ := 420 * (s : ℤ) * R0 * fwq * v
    - 4 * (sq : ℤ) * 420 * (s : ℤ) * R0 * fwq * q.totient
    - 420 * (s : ℤ) * phiWheel * (cMul q : ℤ) * cLo
    + (420 * fwq * q.totient * nzL * (2 * E) * J - 420 * (s : ℤ) * fwq * q.totient * sv)
  (num + D - 1) / D

def targetHi (s shMul q E E0 jU nzU sumLogU l : ℕ) (cHi : ℤ) : ℤ :=
  let w := max l (10 ^ 10)
  let sq := Nat.sqrt w
  let fwq := (FWq q : ℤ)
  let D := fwq * (shMul : ℤ)
  let J := ((shMul * (jU + 1) : ℕ) : ℤ)
  let sv := (((E - E0) * (nzU * jb0 + sumLogU) : ℕ) : ℤ)
  let num : ℤ := 420 * (s : ℤ) * R0 * fwq * w
    + 4 * (sq : ℤ) * 420 * (s : ℤ) * R0 * fwq * q.totient
    - 420 * (s : ℤ) * phiWheel * (cMul q : ℤ) * cHi
    - (420 * fwq * q.totient * (nzU * (2 * E) + 9) * J - 420 * (s : ℤ) * fwq * q.totient * sv)
  num / D

theorem interpolate_int {s shMul q E E0 a l u x jL jU nzL nzU sumLogL sumLogU : ℕ}
    {shLo shHi : ℤ} {cL cU : Box}
    (hs : 0 < s) (hsh : 0 < shMul) (hq : 0 < q)
    (hlx : l ≤ x) (hxu : x ≤ u) (h10 : 10 ^ 10 ≤ x) (h11 : x ≤ 10 ^ 11)
    (hBoxL : (boxWith s shMul q E E0 jL nzL sumLogL shLo 0 cL).lo ≤ (den s q : ℝ) * psi q a l)
    (hBoxU : (den s q : ℝ) * psi q a u ≤ (boxWith s shMul q E E0 jU nzU sumLogU 0 shHi cU).hi)
    (hLo : targetLo s shMul q E E0 jL nzL sumLogL u l cL.lo ≤ (q.totient : ℤ) * shLo)
    (hHi : (q.totient : ℤ) * shHi ≤ targetHi s shMul q E E0 jU nzU sumLogU l cU.hi) :
    |psi q a x - (x : ℝ) / (q.totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  have hqM : 0 < qMul q := by
    unfold qMul
    split_ifs <;> first | decide | exact hq
  have hFW : (0 : ℤ) < FWq q := by
    unfold FWq FW
    have : 0 < F * wheel := by decide
    exact_mod_cast Nat.mul_pos this hqM
  have hD : (0 : ℤ) < (FWq q : ℤ) * (shMul : ℤ) := mul_pos hFW (by exact_mod_cast hsh)
  have hφ : 0 < q.totient := Nat.totient_pos.mpr hq
  have hφ_R : (0 : ℝ) < q.totient := by exact_mod_cast hφ
  have hden_pos : (0 : ℝ) < den s q := by
    unfold den fac
    have hFW' : 0 < FWq q := by exact_mod_cast hFW
    positivity
  set w := max l (10 ^ 10)
  set v := min u (10 ^ 11)
  set sq := Nat.sqrt w
  set fwq : ℤ := (FWq q : ℤ)
  set D : ℤ := fwq * (shMul : ℤ)
  set JL : ℤ := ((shMul * (jL + 1) : ℕ) : ℤ)
  set JU : ℤ := ((shMul * (jU + 1) : ℕ) : ℤ)
  set svL : ℤ := (((E - E0) * (nzL * jb0 + sumLogL) : ℕ) : ℤ)
  set svU : ℤ := (((E - E0) * (nzU * jb0 + sumLogU) : ℕ) : ℤ)
  have hw : w ≤ x := max_le hlx h10
  have hv : x ≤ v := le_min hxu h11
  have hsq : (sq : ℝ) ≤ √(x : ℝ) :=
    (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
      (by exact_mod_cast (Nat.sqrt_le' w).trans hw)
  have hLoZ : 420 * (s : ℤ) * R0 * fwq * v
      - 4 * (sq : ℤ) * 420 * (s : ℤ) * R0 * fwq * q.totient
      - 420 * (s : ℤ) * phiWheel * (cMul q : ℤ) * cL.lo
      + (420 * fwq * q.totient * nzL * (2 * E) * JL - 420 * (s : ℤ) * fwq * q.totient * svL)
      ≤ D * ((q.totient : ℤ) * shLo) := by
    have hmul := Int.mul_le_mul_of_nonneg_left hLo hD.le
    have hceil : ∀ a : ℤ, a ≤ D * ((a + D - 1) / D) := fun a => by
      have := Int.emod_add_mul_ediv (a + D - 1) D
      have hmod := Int.emod_lt_of_pos (a + D - 1) hD
      linarith
    exact (hceil _).trans hmul
  have hHiZ : D * ((q.totient : ℤ) * shHi) ≤
      420 * (s : ℤ) * R0 * fwq * w
      + 4 * (sq : ℤ) * 420 * (s : ℤ) * R0 * fwq * q.totient
      - 420 * (s : ℤ) * phiWheel * (cMul q : ℤ) * cU.hi
      - (420 * fwq * q.totient * (nzU * (2 * E) + 9) * JU - 420 * (s : ℤ) * fwq * q.totient * svU) := by
    have hmul := Int.mul_le_mul_of_nonneg_left hHi hD.le
    have hfl : ∀ a : ℤ, D * (a / D) ≤ a := fun a => by
      have := Int.ediv_mul_le a hD.ne'; linarith
    exact hmul.trans (hfl _)
  have hLoR : ((420 * (s : ℤ) * R0 * fwq * v
      - 4 * (sq : ℤ) * 420 * (s : ℤ) * R0 * fwq * q.totient : ℤ) : ℝ) ≤
      ((boxWith s shMul q E E0 jL nzL sumLogL shLo 0 cL).lo : ℝ) := by
    have h1 : (420 * (s : ℤ) * R0 * fwq * v - 4 * (sq : ℤ) * 420 * (s : ℤ) * R0 * fwq * q.totient : ℤ) ≤
        (boxWith s shMul q E E0 jL nzL sumLogL shLo 0 cL).lo := by
      simp only [boxWith, fac]
      change _ ≤ (fwq * q.totient) * ((shMul : ℤ) * shLo) + 420 * (s : ℤ) * phiWheel * (cMul q : ℤ) * cL.lo
        - (420 * (fwq * q.totient) * (nzL : ℤ) * (2 * (E : ℤ)) * JL - 420 * (s : ℤ) * (fwq * q.totient) * svL)
      linarith [hLoZ, show D * ((q.totient : ℤ) * shLo) = (fwq * q.totient) * ((shMul : ℤ) * shLo) by dsimp [D]; ring]
    exact_mod_cast h1
  have hHiR : ((boxWith s shMul q E E0 jU nzU sumLogU 0 shHi cU).hi : ℝ) ≤
      ((420 * (s : ℤ) * R0 * fwq * w
      + 4 * (sq : ℤ) * 420 * (s : ℤ) * R0 * fwq * q.totient : ℤ) : ℝ) := by
    have h1 : (boxWith s shMul q E E0 jU nzU sumLogU 0 shHi cU).hi ≤
        (420 * (s : ℤ) * R0 * fwq * w + 4 * (sq : ℤ) * 420 * (s : ℤ) * R0 * fwq * q.totient : ℤ) := by
      simp only [boxWith, fac]
      change (fwq * q.totient) * ((shMul : ℤ) * shHi) + 420 * (s : ℤ) * phiWheel * (cMul q : ℤ) * cU.hi
        + (420 * (fwq * q.totient) * ((nzU : ℤ) * (2 * (E : ℤ)) + 9) * JU - 420 * (s : ℤ) * (fwq * q.totient) * svU) ≤ _
      linarith [hHiZ, show D * ((q.totient : ℤ) * shHi) = (fwq * q.totient) * ((shMul : ℤ) * shHi) by dsimp [D]; ring]
    exact_mod_cast h1
  have hpsiL : psi q a l ≤ psi q a x := psi_mono q a hlx
  have hpsiU : psi q a x ≤ psi q a u := psi_mono q a hxu
  have h1 : (den s q : ℝ) * ((v : ℝ) / (q.totient : ℝ) - 4 * (sq : ℝ)) ≤ (den s q : ℝ) * psi q a x := by
    have heq : (den s q : ℝ) * ((v : ℝ) / (q.totient : ℝ) - 4 * (sq : ℝ)) =
        ((420 * (s : ℤ) * R0 * fwq * v - 4 * (sq : ℤ) * 420 * (s : ℤ) * R0 * fwq * q.totient : ℤ) : ℝ) := by
      unfold den fac; dsimp only [fwq]; push_cast; field_simp
    rw [heq]
    exact (hLoR.trans hBoxL).trans (mul_le_mul_of_nonneg_left hpsiL hden_pos.le)
  have h2 : (den s q : ℝ) * psi q a x ≤ (den s q : ℝ) * ((w : ℝ) / (q.totient : ℝ) + 4 * (sq : ℝ)) := by
    have heq : (den s q : ℝ) * ((w : ℝ) / (q.totient : ℝ) + 4 * (sq : ℝ)) =
        ((420 * (s : ℤ) * R0 * fwq * w + 4 * (sq : ℤ) * 420 * (s : ℤ) * R0 * fwq * q.totient : ℤ) : ℝ) := by
      unfold den fac; dsimp only [fwq]; push_cast; field_simp
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hpsiU hden_pos.le).trans (hBoxU.trans hHiR)
  have hlo' : (v : ℝ) / (q.totient : ℝ) - 4 * (sq : ℝ) ≤ psi q a x := le_of_mul_le_mul_left h1 hden_pos
  have hhi' : psi q a x ≤ (w : ℝ) / (q.totient : ℝ) + 4 * (sq : ℝ) := le_of_mul_le_mul_left h2 hden_pos
  have hxv : (x : ℝ) / (q.totient : ℝ) ≤ (v : ℝ) / (q.totient : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hv) hφ_R.le
  have hwx : (w : ℝ) / (q.totient : ℝ) ≤ (x : ℝ) / (q.totient : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hw) hφ_R.le
  rw [abs_le]
  constructor <;> linarith

end
end O08DIntegerNode
end
