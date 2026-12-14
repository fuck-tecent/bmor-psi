import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources10

section
namespace Goldbach.SmallCompositeAP

def binLowTarget (R j l u T C t e φ : ℕ) (o : ℤ) : ℤ :=
  let S : ℤ := 840*(R:ℤ)*T
  let diff := maxLinear (lowSlope R j T C φ) l u-φ*(scaledLower R j 0 T C t e o 0+S*(4*l.sqrt))
  Neg.neg ((-diff)/(φ*T:ℤ))

def binHighTarget (R j l u T C t e φ : ℕ) (p : ℤ) : ℤ :=
  let S : ℤ := 840*(R:ℤ)*T
  let diff := S*(φ*(4*l.sqrt:ℤ))-maxLinear (highSlope R j T C φ) l u-φ*scaledUpper R j 0 T C t e p 0
  diff/(φ*T:ℤ)

theorem binLowTarget_sound {R j l u T C t e φ : ℕ} {o short : ℤ} (ht : 0 < T) (hp : 0 < φ)
    (h : binLowTarget R j l u T C t e φ o ≤ short) : maxLinear (lowSlope R j T C φ) l u ≤
      φ*(scaledLower R j 0 T C t e o short+(840*R*T:ℤ)*(4*l.sqrt)) := by
  dsimp only [binLowTarget] at h
  have k := (Int.le_ediv_iff_mul_le (show (0:ℤ) < φ*T by positivity)).mp (neg_le_of_neg_le h)
  have eqn : scaledLower R j 0 T C t e o short=T*short+scaledLower R j 0 T C t e o 0 := by
    unfold scaledLower; ring
  rw [eqn]
  linarith only [k]

theorem binHighTarget_sound {R j l u T C t e φ : ℕ} {p short : ℤ} (ht : 0 < T) (hp : 0 < φ)
    (h : short ≤ binHighTarget R j l u T C t e φ p) :
    maxLinear (highSlope R j T C φ) l u+φ*scaledUpper R j 0 T C t e p short ≤
      (840*R*T:ℤ)*(φ*(4*l.sqrt:ℤ)) := by
  dsimp only [binHighTarget] at h
  have k := (Int.le_ediv_iff_mul_le (show (0:ℤ) < φ*T by positivity)).mp h
  have eqn : scaledUpper R j 0 T C t e p short=T*short+scaledUpper R j 0 T C t e p 0 := by
    unfold scaledUpper; ring
  rw [eqn]
  linarith only [k]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.TileEdges PrimePowerAP.Packing
open PrimePowerAP.WordOps PrimePowerAP.LaneTools

def quickPair (s j : ℕ) : EdgePair := (quick s j,quick s (j+1))

theorem quickPair_eq (s j : ℕ) : quickPair s j=exactPair s j := by simp only [quickPair,exactPair,quick_eq]

def sampledLeaf (s : ℕ) (r : Fin 4) (f : ℕ → EdgePair → ℤ) (m : ℕ) (p : EdgePair) :=
  clippedTarget (f (4*m+r.val) (fourPair s r p))

def scannedWord (s w first len inner outer : ℕ) (f : ℕ → EdgePair → ℤ) :=
  let b := 2^inner
  let root := first/4/b
  let r : Fin 4 := ⟨first % 4,Nat.mod_lt _ (by decide)⟩
  let data (p : ℕ) := edgePack s w (sampledLeaf s r f) inner (root+p) (quickPair s (root+p))
  cut w len ((first/4) % b) (joinPages w b data outer 0)

theorem scannedWord_eq (s w first len inner outer : ℕ) (f : ℕ → EdgePair → ℤ)
    (hw : 96≤ w) (start : 0< first/4/2^inner) (room : (first/4) % (2^inner)+len ≤ 2^inner*2^outer) :
    scannedWord s w first len inner outer f =
      packed w len (fun i => clippedTarget (f (first+4*i) (exactPair s (first+4*i)))) := by
  let b := 2^inner
  let root := first/4/b
  let skip := (first/4) % b
  let r : Fin 4 := ⟨first % 4,Nat.mod_lt _ (by decide)⟩
  let ix (i : ℕ) := 4*(root*b+i)+r.val
  let v (i : ℕ) := clippedTarget (f (ix i) (exactPair s (ix i)))
  let data (p : ℕ) := edgePack s w (sampledLeaf s r f) inner (root+p) (quickPair s (root+p))
  have pos : 0< root := start
  have bp : 0< b := Nat.two_pow_pos _
  have page (p : ℕ) : data p=packed w b (fun i => v (b*p+i)) := by
    unfold data
    rw [quickPair_eq,edgePack_values _ _ _ _ _ (by omega)]
    apply pack_congr
    intro i _
    change sampledLeaf s r f ((root+p)*b+i) _=v (b*p+i)
    have h : 0 < (root+p)*b+i := Nat.add_pos_left (Nat.mul_pos (by omega) bp) _
    rw [sampledLeaf,fourPair_eq _ _ h]
    have idx : 4*((root+p)*b+i)+r.val=ix (b*p+i) := by unfold ix; ring
    rw [idx]
  have tree := joinPages_eq page outer 0
  simp only [Nat.mul_zero,Nat.zero_add] at tree
  have fits : Fits w (b*2^outer) v := by
    intro i _
    exact (clippedTarget_bound _).trans_lt ((by decide : 2^91 < 2^96).trans_le (Nat.pow_le_pow_right (by decide) hw))
  change cut w len skip (joinPages w b data outer 0)=_
  rw [tree,cut_eq v fits room]
  apply pack_congr
  intro i _
  have div := Nat.mod_add_div (first/4) b
  rw [Nat.mul_comm b _] at div
  have whole := Nat.mod_add_div first 4
  have atIndex : ix (skip+i)=first+4*i := by dsimp only [ix,root,skip,r]; omega
  change clippedTarget (f (ix (skip+i)) (exactPair s (ix (skip+i))))=_
  rw [atIndex]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Period PrimePowerAP.WordOps PrimePowerAP.Rank PrimePowerAP.Density

theorem odd_prefix {V : ℕ} (even : 2 ∣ V) (stage : CountStage 2 V) (n : ℕ) :
    prefixCount V n=stage.count 1 n := by
  rw [← stage.correct 1 (by decide) (by decide)]
  let entries := (range n).filter (fun i => (i+1).Coprime V)
  have number : entries.card=prefixCount V n := by simp only [entries,card_filter,prefixCount,total,flag]
  rw [← number]
  change entries.card=((Icc 1 ⌊(n:ℝ)⌋₊).filter _).card
  rw [Nat.floor_natCast]
  apply card_bij (fun i _ => i+1)
  · intro i hi
    obtain ⟨limit,unit⟩ := mem_filter.mp hi
    have lim := mem_range.mp limit
    have odd := Nat.coprime_two_right.mp (unit.coprime_dvd_right even)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,unit,Nat.odd_iff.mp odd⟩
  · intro i _ j _ h
    omega
  · intro i hi
    obtain ⟨⟨lo,up⟩,unit,_⟩ := (by simpa only [mem_filter,mem_Icc] using hi :
      (1 ≤ i ∧ i ≤ n) ∧ i.Coprime V ∧ Nat.mod i 2=1)
    have key : i-1+1=i := by omega
    exact ⟨i-1,mem_filter.mpr ⟨mem_range.mpr (by omega),key.symm ▸ unit⟩,key⟩

namespace SourceDensityPeriodsDetails
end SourceDensityPeriodsDetails
open SourceDensityPeriodsDetails

private theorem SourceDensityPeriodsDetails.normalized_window {q v m x h s a cs count low high e : ℝ}
    (qpos : 0 < q) (vpos : 0 < v) (mpos : 0 ≤ m)
    (lower : m*(s+h) ≤ v*(count+cs)+low) (upper : v*(count+cs) ≤ m*(s+h)+high)
    (left : x ≤ q*h+a) (right : q*h+a ≤ x+q)
    (oLo : q*(v*cs+low)+m*a ≤ e+q*m*s)
    (oHi : q*(high+m*s)+m*(q-a) ≤ e+q*v*cs) :
    |count-m/(q*v)*x| ≤ e/(q*v) := by
  have pos := mul_pos qpos vpos
  rw [show count-m/(q*v)*x=(q*v*count-m*x)/(q*v) by field_simp, abs_div,abs_of_pos pos]
  apply div_le_div_of_nonneg_right _ pos.le
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left lower qpos.le,
      mul_le_mul_of_nonneg_left left mpos,oLo],
    by linarith only [mul_le_mul_of_nonneg_left upper qpos.le,
      mul_le_mul_of_nonneg_left right mpos,oHi]⟩

def ShiftLimits (q v m low high e inv : ℕ) (get : ℕ → ℕ) : Prop :=
  ∀ a : Fin q, a.val.Coprime q →
    let s := progressionOffset v inv a.val
    q*(s+1) ≡ a.val [MOD v] ∧
      q*(v*get s+low)+m*a.val ≤ e+q*m*s ∧ q*(high+m*s)+m*(q-a.val) ≤ e+q*v*get s

theorem period_density {q v m low high e inv : ℕ} (qbig : 1 < q) (vpos : 0 < v) (cop : q.Coprime v)
    (even : 2∣v) (stage : CountStage 2 v) (profile : Bounds v m low high)
    (good : ShiftLimits q v m low high e inv (stage.count 1)) :
    ErrorBound q (q*v) ((m:ℝ)/((q:ℝ)*v)) ((e:ℝ)/((q:ℝ)*v)) := by
  intro a ha hc x hx
  let n := ⌊x⌋₊
  let t := rank0 q a n
  let s := progressionOffset v inv a
  obtain ⟨shift,left,right⟩ := good ⟨a,ha⟩ hc
  change q*(s+1) ≡ a [MOD v] at shift
  change q*(v*stage.count 1 s+low)+m*a ≤ e+q*m*s at left
  change q*(high+m*s)+m*(q-a) ≤ e+q*v*stage.count 1 s at right
  rw [← odd_prefix even stage] at left right
  have add : prefixCount v s ≤ prefixCount v (s+t) := by
    simp only [prefixCount,total,sum_range_add]
    omega
  have old : Density.count q (q*v) a x=Density.count q (q*v) a n := by
    unfold Density.count Density.points
    rw [Nat.floor_natCast]
  have cnt : Density.count q (q*v) a x+prefixCount v s=prefixCount v (s+t) := by
    rw [old,rank_progression qbig ha hc cop shift]
    exact Nat.sub_add_cancel add
  have lb := profile.lower (s+t)
  have ub := profile.upper (s+t)
  rw [← cnt] at lb ub
  have qr : q*t+(n+q-a) % q=n+q-a := Nat.div_add_mod _ _
  have rem := Nat.mod_lt (n+q-a) (by omega : 0 < q)
  have nlo : q*t+a ≤ n+q := by omega
  have nhi : n+1 ≤ q*t+a := by omega
  have nl : (n:ℝ) ≤ x := Nat.floor_le hx
  have nh : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  have un : (q:ℝ)*t+a ≤ n+q := by exact_mod_cast nlo
  have ln : (n:ℝ)+1 ≤ q*t+a := by exact_mod_cast nhi
  apply normalized_window (s:=(s:ℝ)) (h:=(t:ℝ)) (cs:=(prefixCount v s:ℝ))
    (a:=(a:ℝ)) (low:=(low:ℝ)) (high:=(high:ℝ)) (by positivity) (by positivity) (by positivity)
  · exact_mod_cast lb
  · exact_mod_cast ub
  · exact nh.le.trans ln
  · linarith only [un,nl]
  · exact_mod_cast left
  · rw [← Nat.cast_sub ha.le]
    exact_mod_cast right

theorem period_wheel {q w : ℕ} {ρ e : ℝ} (est : ErrorBound q w ρ e)
    (lower : w∣LogShort.wheel) (higher : LogShort.wheel∣w^3) : ErrorBound q LogShort.wheel ρ e := by
  intro a ha hc t ht
  have units (i : ℕ) : i.Coprime LogShort.wheel ↔ i.Coprime w :=
    ⟨fun h => h.coprime_dvd_right lower,fun h => (h.pow_right 3).coprime_dvd_right higher⟩
  have sides : Density.points q LogShort.wheel a t=Density.points q w a t := by
    ext i
    simp only [Density.points,mem_filter,units]
  have card := congrArg Finset.card sides
  change Density.count q LogShort.wheel a t=Density.count q w a t at card
  rw [card]
  exact est a ha hc t ht

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset Polynomial PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer PrimePowerAP.Packing

structure ResidueTable (q : ℕ) where
  count : ℕ
  residues : ℕ
  indices : ℕ
  quotients : ℕ
  positive : 0 < count
  modulus : 0 < q
  wheel : q ∣ LogShort.wheel

namespace ResidueTable

def residue {q : ℕ} (g : ResidueTable q) (c : ℕ) := lane 8 (c % g.count) g.residues % q
def lookup {q : ℕ} (g : ResidueTable q) (x : ℕ) := lane 8 x g.indices
def difference {q : ℕ} (g : ResidueTable q) (c d : ℕ) :=
  lane 8 ((c % g.count)*g.count+d % g.count) g.quotients % g.count

def Valid {q : ℕ} (g : ResidueTable q) : Prop :=
  ∀ x : Fin q, x.val.Coprime q → g.lookup x.val < g.count ∧
    (∀ c : Fin g.count, x.val=g.residue c.val ↔ g.lookup x.val=c.val) ∧
    (∀ (c : Fin g.count) (y : Fin q),
      Nat.mod (x.val*y.val) q=g.residue c.val ↔ y.val=g.residue (g.difference c.val (g.lookup x.val)))

noncomputable def polynomial {q : ℕ} (g : ResidueTable q) (B : ℕ) (f : ℕ → ℕ) (k c : ℕ) : ℕ[X] :=
  ∑ t : Tuple B k, if Nat.mod (product t) q=g.residue c then X^(index f t) else 0

theorem coefficient {q : ℕ} (g : ResidueTable q) (B : ℕ) (f : ℕ → ℕ) (k c i : ℕ) :
    (g.polynomial B f k c).coeff i=BinTransfer.count q B f k (g.residue c) i := by
  rw [polynomial,finsetSum_coeff,count_tuples]
  apply sum_congr rfl
  intro t _
  have h : Nat.mod (g.residue c) q=g.residue c := Nat.mod_eq_of_lt (Nat.mod_lt _ g.modulus)
  rw [h]
  by_cases r : Nat.mod (product t) q=g.residue c
  · rw [ite_eq_left r,coeff_X_pow]
    by_cases e : i=index f t
    · simp [e,r]
    · simp [e,Ne.symm e,r]
  · simp [r]

theorem convolution {q B a b : ℕ} (g : ResidueTable q) (good : g.Valid) (f : ℕ → ℕ) {c : ℕ}
    (hc : c < g.count) :
    g.polynomial B f (a+b) c=∑ d ∈ range g.count, g.polynomial B f a d*g.polynomial B f b (g.difference c d) := by
  unfold polynomial
  rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Atom B) a b)
    (fun t : Tuple B (a+b) => (if Nat.mod (product t) q=g.residue c then X^(index f t) else 0 : ℕ[X])),
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (if Nat.mod (product (Fin.append u v)) q=g.residue c then X^(index f (Fin.append u v)) else 0)=_
  have unit : (product u).Coprime q := Nat.Coprime.prod_left fun i _ =>
    Nat.Coprime.coprime_dvd_right g.wheel (u i).prop.2
  have modUnit : (Nat.mod (product u) q).Coprime q := by
    change Nat.gcd (Nat.mod (product u) q) q=1
    exact (Nat.gcd_rec q (product u)).symm.trans ((Nat.gcd_comm q (product u)).trans unit)
  let x : Fin q := ⟨Nat.mod (product u) q,Nat.mod_lt _ g.modulus⟩
  let y : Fin q := ⟨Nat.mod (product v) q,Nat.mod_lt _ g.modulus⟩
  obtain ⟨fits,unique,quotient⟩ := good x modUnit
  have productEq : product (Fin.append u v)=product u*product v := by
    simp only [product,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  have indexEq : index f (Fin.append u v)=index f u+index f v := by
    simp only [index,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  have reduced : Nat.mod (product u*product v) q=Nat.mod (Nat.mod (product u) q*Nat.mod (product v) q) q :=
    Nat.mul_mod _ _ _
  rw [productEq,indexEq,reduced,pow_add,Finset.sum_eq_single (g.lookup x.val)]
  · rw [ite_eq_left ((unique ⟨_,fits⟩).mpr rfl)]
    have h := quotient ⟨c,hc⟩ y
    change (Nat.mod (Nat.mod (product u) q*(Nat.mod (product v) q)) q=g.residue c ↔
      Nat.mod (product v) q=g.residue (g.difference c (g.lookup x.val))) at h
    by_cases e : Nat.mod (Nat.mod (product u) q*(Nat.mod (product v) q)) q=g.residue c
    · rw [ite_eq_left e,ite_eq_left (h.mp e)]
    · rw [ite_eq_right e,ite_eq_right (fun r => e (h.mpr r)),mul_zero]
  · intro d hd ne
    have different : Nat.mod (product u) q ≠ g.residue d := fun k => ne ((unique ⟨d,mem_range.mp hd⟩).mp k).symm
    rw [ite_eq_right different,zero_mul]
  · intro absent
    exact (absent (mem_range.mpr fits)).elim

end ResidueTable

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.SieveLanes PrimePowerAP.BinWindows PrimePowerAP.HistTile PrimePowerAP.HistSieve
open PrimePowerAP.Mesh PrimePowerAP.SharedBand

namespace SourcePublishedProjectionDetails
end SourcePublishedProjectionDetails
open SourcePublishedProjectionDetails

private theorem SourcePublishedProjectionDetails.projectionParameters : ∀ q : Fin 53, 9 ≤ q.val →
    2^40 ≤ q.val*SieveBank.mu q.val ∧ q.val*SieveBank.mu q.val ≤ 2^40+q.val ∧
    1000000000*q.val < 2^40 ∧ SieveBank.mu q.val ≤ 2^40 := by decide +kernel

/-- Projection of the published SharedBand sieve blocks using BinWindows.assemble. -/
def projectedFor {g : ℕ} {f : ℕ→ℕ} (q : ℕ) (a : Block g f) :=
  let n := 1 <<< g
  let b := ncycles q a.width
  let w := q*b
  let r := remainder q (SieveBank.mu q) (ones 96 n) a.edges
  let org := spread g 96 w r g
  let v := spread g a.width w a.data g
  let moved := reach w (ones w n) org (Nat.log2 q+1) v
  compact g w (8*q) (assemble q w b (ones w n) (ones q (n*b)) moved q)

theorem projectedFor_eq {q g : ℕ} {f : ℕ→ℕ} (ql : 9 ≤ q) (qu : q ≤ 52) (a : Block g f)
    (fits : ncycles q a.width ≤ 256) (gap : ∀ i < 2^g, f (i+1)-f i ≤ 250*q) :
    projectedFor q a=packed (8*q) (2^g) (fun i => packed 8 q (countCell q (f i) (f (i+1)-f i))) := by
  let n := 2^g
  let b := ncycles q a.width
  let w := q*b
  let rem := fun i => Nat.mod (f i) q
  let start := fun i => f i-rem i
  let len := fun i => f (i+1)-f i
  let pay := fun i => payload a.width (f i) 0 (len i)
  let moved := fun i => payload w (start i) (rem i) (rem i+len i)
  have qp : 0 < q := by omega
  have bp : 0 < b := Nat.succ_pos _
  have shape : a.width+q ≤ q*b ∧ 8*q ≤ q*b := by
    let x := max (8*q) (a.width+q)
    have h : x < q*(x/q+1) := by
      rw [Nat.mul_comm q]; exact (Nat.div_lt_iff_lt_mul qp).mp (Nat.lt_succ_self _)
    exact ⟨(le_max_right ..).trans h.le,(le_max_left ..).trans h.le⟩
  change a.width+q ≤ w ∧ 8*q ≤ w at shape
  have bound := a.minWidth
  have wp : 0 < w := by omega
  have old : a.width ≤ w := by omega
  have hi96 : 96 ≤ w := by omega
  have rl (i : ℕ) : rem i < q := Nat.mod_lt _ qp
  have md (i : ℕ) : Nat.mod (rem i) (2^(Nat.log2 q+1))=rem i := Nat.mod_eq_of_lt ((rl i).trans Nat.lt_log2_self)
  have rr (i : ℕ) : rem i ≤ f i := Nat.mod_le ..
  have st (i : ℕ) : start i+rem i=f i := Nat.sub_add_cancel (rr i)
  have cap (i : ℕ) (hi : i < n) : rem i+len i+49 ≤ w := by
    have l : len i+49 ≤ a.width := a.span i hi
    have r := rl i; omega
  have whole (i : ℕ) (hi : i < n) : pay i*2^(rem i)=moved i := by
    rw [← Nat.shiftLeft_eq]
    exact payload_move (rr i) (a.span i hi) (cap i hi)
  have fit0 : Fits a.width n pay := by
    intro i hi
    have v : len i+49 ≤ a.width := a.span i hi
    exact payload_fit (Nat.zero_le _) (show len i ≤ a.width by omega)
  have fit1 : Fits w n moved :=
    fun i hi => payload_fit (by have h:=cap i hi; omega) (by have h:=cap i hi; omega)
  have rf : Fits 96 n rem := fun i _ => (rl i).trans_le (qu.trans (by decide))
  have wf : Fits w n rem := fun i hi => (rf i hi).trans_le (Nat.pow_le_pow_right (by decide) hi96)
  have data0 : a.data=packed a.width n pay := a.data_eq
  have eqn : ∀ i < n, pay i*2^(Nat.mod (rem i) (2^(Nat.log2 q+1))) < 2^w := by
    intro i hi; rw [md,whole i hi]; exact fit1 i hi
  have ksmall : Nat.log2 q+1 ≤ w := by have := Nat.log2_le_self q; omega
  have move := (reach_eq wp rem wf (Nat.log2 q+1) ksmall pay eqn).trans
    (pack_congr _ _ (fun i hi => by rw [md,whole i hi]))
  have params : 2^40 ≤ q*SieveBank.mu q ∧ q*SieveBank.mu q ≤ 2^40+q ∧
      1000000000*q < 2^40 ∧ SieveBank.mu q ≤ 2^40 := by
    exact projectionParameters ⟨q,by omega⟩ ql
  have rword := remainder_eq qp params.1 params.2.1 params.2.2.1 params.2.2.2 f (n:=n) (fun i hi=>a.bound i hi.le)
  change remainder q (SieveBank.mu q) (ones 96 (2^g)) (packed 96 (2^g) f)=packed 96 (2^g) rem at rword
  have actual (i c : ℕ) (hi : i < n) (hc : c < q) :
      window q b (residue q c) (moved i)=countCell q (f i) (len i) c := by
    have origin : q ∣ start i := by
      refine ⟨f i/q,?_⟩
      have d : q*(f i/q)+rem i=f i := Nat.div_add_mod ..
      dsimp [start]; omega
    have v := window_eq qp bp (rfl : w=q*b) origin (Nat.le_add_right (rem i) (len i)) (cap i hi) hc
    simpa only [moved,st,Nat.add_sub_cancel_left] using v
  have sizes (i c : ℕ) (hi : i < n) : countCell q (f i) (len i) c < 256 := (count_cap qp (gap i hi) _ _).trans_lt (by decide)
  have result := assemble_eq (n:=n) ql bp fits moved fit1 q le_rfl
    (fun c hc i hi => by rw [actual i c hi hc]; exact sizes i c hi)
  have roweq : packed w n (fun i => packed 8 q (fun c => window q b (residue q c) (moved i))) =
      packed w n (fun i => packed 8 q (countCell q (f i) (len i))) := by
    apply pack_congr
    intro i hi; exact pack_congr _ _ (fun c hc => actual i c hi hc)
  rw [projectedFor,Nat.one_shiftLeft,a.edges_eq,rword,data0]
  change compact g w (8*q) (assemble q w b _ _
    (reach w _ (spread g 96 w (packed 96 n rem) g) _ (spread g a.width w (packed a.width n pay) g)) q)=_
  rw [spread_eq (by decide : 0 < 96) hi96 g rem rf,spread_eq (by omega) old g pay fit0,move,result,roweq]
  exact compact_eq g w (8*q) wp shape.2 _ (fun i hi => packed_lt _ _ _ (fun c _ => sizes i c hi))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer

theorem bin_double {R S : ℕ+} (hs : (S:ℕ) = 2*(R:ℕ)) {n : ℕ} (hn : 0 < n) :
    2*logBin R n ≤ logBin S n ∧ logBin S n ≤ 2*logBin R n+1 := by
  let y := ((R:ℕ):ℝ)*Real.log n
  have yn : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))
  have eqn : ((S:ℕ):ℝ)*Real.log n = 2*y := by dsimp [y]; rw [hs]; push_cast; ring
  have lo := Nat.floor_le yn
  have hi := Nat.lt_floor_add_one y
  have fl := Nat.floor_le (show 0 ≤ 2*y by positivity)
  have fu := Nat.lt_floor_add_one (2*y)
  unfold logBin
  rw [eqn]
  change 2*⌊y⌋₊ ≤ ⌊2*y⌋₊ ∧ ⌊2*y⌋₊ ≤ 2*⌊y⌋₊+1
  have a : (2*⌊y⌋₊ : ℕ) < ⌊2*y⌋₊+1 := by exact_mod_cast (show 2*(⌊y⌋₊:ℝ) < ⌊2*y⌋₊+1 by linarith only [lo,fu])
  have b : ⌊2*y⌋₊ < 2*⌊y⌋₊+2 := by exact_mod_cast (show (⌊2*y⌋₊:ℝ) < 2*⌊y⌋₊+2 by linarith only [fl,hi])
  omega

theorem tuple_double {R S : ℕ+} (hs : (S:ℕ) = 2*(R:ℕ)) {B k : ℕ} (t : Tuple B k) :
    2*index (logBin R) t ≤ index (logBin S) t ∧
      index (logBin S) t ≤ 2*index (logBin R) t+k := by
  unfold index
  have h (i : Fin k) := bin_double hs (value_pos (t i))
  constructor
  · rw [mul_sum]
    exact sum_le_sum fun i _ => (h i).1
  · calc
      _ ≤ ∑ i : Fin k, (2*logBin R (value (t i))+1) := sum_le_sum fun i _ => (h i).2
      _ = _ := by rw [sum_add_distrib,← mul_sum]; simp

def coarseBins (j k : ℕ) := Icc (j/2-k/2) (j/2)

theorem fine_count_bound {R S : ℕ+} (hs : (S:ℕ) = 2*(R:ℕ)) (q B k a j : ℕ) :
    count q B (logBin S) k a j ≤ ∑ i ∈ coarseBins j k, count q B (logBin R) k a i := by
  classical
  simp only [count_tuples]
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  split_ifs with hit
  · obtain ⟨hf,hr⟩ := hit
    have h := tuple_double hs t
    have mem : index (logBin R) t ∈ coarseBins j k := mem_Icc.mpr ⟨by omega,by omega⟩
    exact (show 1 = (if index (logBin R) t = index (logBin R) t ∧
      (product t).mod q = a.mod q then 1 else 0) by simp [hr]).le.trans
      (single_le_sum (f:=fun i => if index (logBin R) t = i ∧ (product t).mod q = a.mod q then 1 else 0)
        (fun _ _ => Nat.zero_le _) mem)
  · exact Nat.zero_le _

theorem fine_count_fits {R S : ℕ+} (hs : (S:ℕ) = 2*(R:ℕ)) {q B k a j w : ℕ} (hk : k ≤ 7)
    (fit : ∀ i ∈ coarseBins j k, count q B (logBin R) k a i < 2^w) :
    count q B (logBin S) k a j < 2^(w+2) := by
  have size : (coarseBins j k).card ≤ 4 := by rw [coarseBins,Nat.card_Icc]; omega
  calc
    _ ≤ ∑ i ∈ coarseBins j k, count q B (logBin R) k a i := fine_count_bound hs q B k a j
    _ ≤ ∑ _i ∈ coarseBins j k, (2^w-1) := sum_le_sum fun i hi => by have := fit i hi; omega
    _ = (coarseBins j k).card*(2^w-1) := by simp
    _ ≤ 4*(2^w-1) := Nat.mul_le_mul_right _ size
    _ < _ := by have := Nat.two_pow_pos w; rw [pow_add]; omega

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.MomentWords

def wideMoment (w n offset x : ℕ) :=
  let l := n/2
  let h := n-l
  lowMoment w l offset (cut w l 0 x) +
    lowMoment w h (offset+l) (cut w h l x)

theorem wideMoment_eq {w n len : ℕ} (hw : 24 ≤ w) (up : w ≤ 26) (hn : n ≤ len)
    (cap : n ≤ 2^25) (offset : ℕ) (f : ℕ → ℕ) (fit : Fits w len f) :
    wideMoment w n offset (packed w len f) = moment offset f n := by
  let l := n/2
  let h := n-l
  have eqn : l+h=n := by dsimp [l,h]; omega
  have lc : l ≤ 2^24 := by dsimp [l]; omega
  have hc : h ≤ 2^24 := by dsimp [l,h]; omega
  change lowMoment w l offset (cut w l 0 _) + lowMoment w h (offset+l) (cut w h l _) = _
  rw [cut_eq (s:=0) f fit (show 0+l ≤ len by omega),
      cut_eq (s:=l) f fit (show l+h ≤ len by omega)]
  simp only [Nat.zero_add]
  rw [lowMoment_eq hw up le_rfl lc offset f (fun i hi => fit i (by omega)),
      lowMoment_eq hw up le_rfl hc (offset+l) (fun i => f (l+i)) (fun i hi => fit (l+i) (by omega))]
  unfold moment
  conv_rhs => rw [← eqn, sum_range_add]
  simp only [Nat.add_assoc]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Boxes

theorem adjacent_half_open {node : ℕ → ℕ} {last n : ℕ} (lower : node 0 ≤ n) (upper : n < node last) :
    ∃ i < last, node i ≤ n ∧ n < node (i+1) := by
  induction last with
  | zero => omega
  | succ k ih =>
    by_cases h : node k ≤ n
    · exact ⟨k,Nat.lt_succ_self k,h,upper⟩
    · obtain ⟨i,hi,l,u⟩ := ih (Nat.lt_of_not_ge h)
      exact ⟨i,hi.trans (Nat.lt_succ_self k),l,u⟩

def bucketTarget (upper : Bool) (f : ℕ → ℤ) (first : ℕ) : ℕ → ℤ
  | 0 => f first
  | n+1 => if upper then min (bucketTarget upper f first n) (f (first+n+1))
            else max (bucketTarget upper f first n) (f (first+n+1))

theorem bucketTarget_bounds (f : ℕ → ℤ) {first x count : ℕ} (low : first ≤ x) (high : x ≤ first+count) :
    bucketTarget true f first count ≤ f x ∧ f x ≤ bucketTarget false f first count := by
  induction count with
  | zero => simp only [show x=first by omega,bucketTarget,le_refl,and_self]
  | succ c ih =>
    simp only [bucketTarget,ite_true,Bool.false_eq_true,ite_false]
    by_cases h : x=first+c+1
    · exact h ▸ ⟨min_le_right _ _,le_max_right _ _⟩
    · obtain ⟨l,u⟩ := ih (by omega)
      exact ⟨(min_le_left _ _).trans l,u.trans (le_max_left _ _)⟩

def subintervalTarget (upper : Bool) (R j x y φ e : ℕ) (slope budget : ℕ → ℕ)
    (off : Bool → ℕ → ℤ) (d : ℕ) :=
  let k := bucketFor d
  (if upper then binHighTarget else binLowTarget) R j (max x (d*10^9)) (min (y-1) ((d+1)*10^9-1))
    (2^40) (slope k) (budget k) e φ (off upper k)

def coverTarget (upper : Bool) (R j x y φ e : ℕ) (slope budget : ℕ → ℕ) (off : Bool → ℕ → ℤ) :=
  bucketTarget upper (subintervalTarget upper R j x y φ e slope budget off) (x/10^9) ((y-1)/10^9-x/10^9)

theorem coverTarget_cell {R : ℕ+} {q a n x y j e φ : ℕ} {b : Box} (slope budget : ℕ → ℕ) (off : Bool → ℕ → ℤ)
    (hp : 0< φ) (tot : q.totient=φ) (hl : x≤ n) (hu : n< y)
    (lead : 2^40*budget (bucketFor (n/10^9)) ≤ slope (bucketFor (n/10^9))*n)
    (model : let k := bucketFor (n/10^9)
      (modelLow R b (affineEnd false R j n ((slope k:ℚ)/2^40) (budget k) (off false k)) e : ℝ) ≤ FiniteBand.psi q a n ∧
      FiniteBand.psi q a n ≤ (modelHigh R j b (affineEnd true R j n ((slope k:ℚ)/2^40) (budget k) (off true k)) e : ℝ))
    (low : coverTarget false R j x y φ e slope budget off ≤ b.lo)
    (high : b.hi ≤ coverTarget true R j x y φ e slope budget off) :
    |FiniteBand.psi q a n-(n:ℝ)/q.totient|≤4*Real.sqrt n := by
  let d := n/10^9
  have first : x/10^9≤ d := Nat.div_le_div_right hl
  have last : d ≤ (y-1)/10^9 := Nat.div_le_div_right (by omega)
  have limit : d≤ x/10^9+((y-1)/10^9-x/10^9) := by omega
  have ll := (bucketTarget_bounds (subintervalTarget false R j x y φ e slope budget off) first limit).2.trans low
  have rr := high.trans (bucketTarget_bounds (subintervalTarget true R j x y φ e slope budget off) first limit).1
  have left : max x (d*10^9)≤ n := max_le hl (Nat.div_mul_le_self _ _)
  have right : n≤ min (y-1) ((d+1)*10^9-1) := le_min (by omega) (by dsimp only [d]; omega)
  apply affine_bin_cell (R:=R) (T:=2^40) (by decide) (tot ▸ hp) left right lead model.1 model.2
  · rw [tot]; exact binLowTarget_sound (by decide) hp ll
  · rw [tot]; exact binHighTarget_sound (by decide) hp rr

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open Finset PrimePowerAP PrimePowerAP.BinTransfer

structure GroupProduct {q : ℕ} (g : ResidueTable q) where
  points : ℕ
  denominator : ℕ
  positive : 0 < denominator
  evaluate : ℕ → ℕ → ℤ
  recover : ℕ → ℕ → ℤ
  basis : ∀ (c i j : Fin g.count),
    ∑ t ∈ range points, recover c.val t * (evaluate t i.val * evaluate t j.val) =
      if j.val = g.difference c.val i.val then (denominator : ℤ) else 0

namespace GroupProduct

variable {q : ℕ} {g : ResidueTable q}

def linear (p : GroupProduct g) (f : ℕ → ℤ) (t : ℕ) :=
  ∑ i ∈ range g.count, p.evaluate t i * f i

theorem convolution (p : GroupProduct g) (f h : ℕ → ℤ) (c : Fin g.count) :
    ∑ t ∈ range p.points, p.recover c.val t * (p.linear f t * p.linear h t) =
      (p.denominator : ℤ) * ∑ i ∈ range g.count, f i * h (g.difference c.val i) := by
  have term (t : ℕ) :
      p.recover c.val t * (p.linear f t * p.linear h t) =
      ∑ i ∈ range g.count, ∑ j ∈ range g.count, f i * h j *
        (p.recover c.val t * (p.evaluate t i * p.evaluate t j)) := by
    unfold linear
    rw [sum_mul_sum]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [sum_congr rfl (fun t _ => term t), sum_comm, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  have inner (j : ℕ) (hj : j ∈ range g.count) :
      (∑ t ∈ range p.points, f i * h j * (p.recover c.val t * (p.evaluate t i * p.evaluate t j))) =
      f i * h j * (if j = g.difference c.val i then (p.denominator : ℤ) else 0) := by
    rw [← mul_sum]
    exact congrArg (fun z => f i * h j * z) (p.basis c ⟨i, mem_range.mp hi⟩ ⟨j, mem_range.mp hj⟩)
  rw [sum_congr rfl inner]
  let j := g.difference c.val i
  have hj : j ∈ range g.count := mem_range.mpr (Nat.mod_lt _ g.positive)
  rw [sum_eq_single_of_mem j hj]
  · simp only [j, ↓reduceIte]
    ring
  · intro k _ hk
    simp [j] at hk
    simp [hk]

end GroupProduct
end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

def residueMap15 : ResidueTable 15 :=
  ⟨8,0xe0d0b0807040201,0x706ff05ffff0403ffff02ff0100ff,0x40206010503070100040502030706020100030407060503050600070102040402010700060503050607040300010206070302050400010703050106020400,by decide,by decide,by decide⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def residueMap15_validCertificate : PLift (residueMap15.Valid) :=
  ⟨by
  unfold ResidueTable.Valid
  decide +kernel⟩

theorem residueMap15_valid : residueMap15.Valid := residueMap15_validCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer PrimePowerAP.Cyclic
open PrimePowerAP.PackedPower PrimePowerAP.HistTile PrimePowerAP.HistBank PrimePowerAP.Mesh
open PrimePowerAP.ScalarLayers PrimePowerAP.Packing

noncomputable def shiftedBin (R : ℕ+) (base n : ℕ) := logBin R n-base

theorem index_shift {R : ℕ+} {base B k : ℕ} (hbase : base ≤ logBin R 43) (t : Tuple B k) :
    index (logBin R) t = k*base+index (shiftedBin R base) t := by
  have low (i : Fin k) : base ≤ logBin R (value (t i)) :=
    hbase.trans (logBin_mono R (by decide) (atom_lower (t i)))
  unfold index shiftedBin
  have eqn : ∑ i : Fin k, logBin R (value (t i)) =
      ∑ i : Fin k, (base+(logBin R (value (t i))-base)) :=
    sum_congr rfl fun i _ => (Nat.add_sub_cancel' (low i)).symm
  rw [eqn,sum_add_distrib]
  simp

theorem shifted_count {R : ℕ+} {base : ℕ} (hbase : base ≤ logBin R 43) (q B k a i : ℕ) :
    count q B (logBin R) k a (k*base+i) = count q B (shiftedBin R base) k a i := by
  rw [count_tuples,count_tuples]
  apply sum_congr rfl
  intro t _
  rw [index_shift hbase t]
  simp only [Nat.add_left_cancel_iff]

theorem refined_class_fits {S : ℕ+} {q k c j : ℕ} (hm : Good q)
    (hs : (S:ℕ) = 2*(rate q:ℕ)) (hc : c < size q) (hk : k ≤ 7) (scalar : Scalar q k)
    (top : j/2 ≤ nodeBin q (cellCount q)) :
    count q bound (logBin S) k (res q c) j < 2^(width q+2) := by
  apply fine_count_fits hs hk
  intro i hi
  have it := (mem_Icc.mp hi).2
  by_cases low : i < k*baseBin q
  · rw [fine_zero hm low]
    exact Nat.two_pow_pos _
  · let index := i-k*baseBin q
    have key : k*baseBin q+index = i := by dsimp [index]; omega
    have limit : index < span q k := by unfold span; dsimp [index]; omega
    rw [← key,fine_coeff hm hc]
    exact (class_le_scalar hm hc k index).trans_lt (scalar.fits index limit)

theorem refined_power_word {S : ℕ+} {q b u v c len : ℕ} (hm : Good q)
    (hs : (S:ℕ) = 2*(rate q:ℕ)) (hb : b ≤ logBin S 43) (hc : c < size q)
    (hk : u+v ≤ 7) (scalar : Scalar q (u+v))
    (last : ∀ i < len, ((u+v)*b+i)/2 ≤ nodeBin q (cellCount q)) :
    Nat.mod (∑ d ∈ range (size q),
      word (2^(width q+2)) len (tuplePoly q bound (shiftedBin S b) u d).coeff *
        word (2^(width q+2)) len (tuplePoly q bound (shiftedBin S b) v (subClass q c d)).coeff)
      ((2^(width q+2))^len) =
      word (2^(width q+2)) len (tuplePoly q bound (shiftedBin S b) (u+v) c).coeff := by
  apply class_step hm _ _ _ _ _ _ _ hc (Nat.two_pow_pos _)
  intro i hi
  rw [poly_coeff hm _ _ _ _ _ hc, ← shifted_count hb]
  exact refined_class_fits hm hs hc hk scalar (last i hi)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.MomentWords PrimePowerAP.NodeMoments

def wideSamples (w depth n start offset x : ℕ) :=
  ones (4*w) (n+1)*wideMoment w start offset x +
    sampleWord w depth n 0 (offset+start) (cut w (4*n) start x)

theorem wideSamples_eq {w depth n start offset len : ℕ} (fw : 24 ≤ w) (wf : w ≤ 26)
    (lim : start+4*n ≤ len) (startCap : start ≤ 2^25) (offsetCap : offset+start ≤ 2^25)
    (tailCap : 4*n ≤ 2^24) (size : n ≤ 2^depth) (f : ℕ → ℕ) (fit : Fits w len f) :
    wideSamples w depth n start offset (packed w len f) =
      packed (4*w) (n+1) (fun i => moment offset f (start+4*i)) := by
  unfold wideSamples
  rw [wideMoment_eq fw wf (show start ≤ len by omega) startCap _ _ fit,cut_eq f fit lim,
    samples_eq fw wf offsetCap (show 0+4*n ≤ 4*n by omega) tailCap size (fun i => f (start+i))
      (fun i hi => fit _ (by omega)),constant_eq _ _ _ (by omega),pack_add]
  apply pack_congr
  intro i _
  unfold moment
  simp only [zero_add]
  conv_rhs => rw [sum_range_add]
  simp only [Nat.add_assoc]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.TileEdges PrimePowerAP.Packing
open PrimePowerAP.WordOps PrimePowerAP.LaneTools

def coverLeaf (upper : Bool) (R φ e : ℕ) (slope budget : ℕ → ℕ) (off : Bool → ℕ → ℤ)
    (j : ℕ) (v : EdgePair) : ℤ :=
  coverTarget upper R j (max (10^11) (up v.1.1)) (min (10^12+1) (up v.2.2)) φ e slope budget off

theorem coverLeaf_eq (u : Bool) (R φ e seed : ℕ) (slope budget : ℕ → ℕ) (off : Bool → ℕ → ℤ) (j : ℕ) :
    coverLeaf u R φ e slope budget off j (exactPair seed j) =
      coverTarget u R j (enclosedLow seed j) (enclosedEnd seed j) φ e slope budget off := by
  simp only [coverLeaf,enclosedLow,enclosedEnd,exactPair,quick_eq]

def scanInner (length : ℕ) := min 8 length.log2
def scanOuter (length : ℕ) := ((length-1)/2^(scanInner length)+1).log2+1

theorem BandLayout.scanned_eq {R : ℕ+} (l : BandLayout R) (u : Bool) (w depth φ e : ℕ)
    (slope budget : ℕ → ℕ) (off : Bool → ℕ → ℤ) (p : Fin 4) (s : Fin 3)
    (hw : 96≤ w) (deep : l.length p s+1 ≤ 2^depth)
    (start : 0 < l.firstBin p s/4/2^(scanInner (l.length p s+1)))
    (room : (l.firstBin p s/4) % (2^(scanInner (l.length p s+1)))+l.length p s+1 ≤
      2^(scanInner (l.length p s+1))*2^(scanOuter (l.length p s+1))) :
    scannedWord l.seed w (l.firstBin p s) (l.length p s+1) (scanInner (l.length p s+1)) (scanOuter (l.length p s+1))
      (coverLeaf u R φ e slope budget off) =
    l.word w depth p s (fun j => coverTarget u R j (enclosedLow l.seed j) (enclosedEnd l.seed j) φ e slope budget off) := by
  rw [scannedWord_eq _ _ _ _ _ _ _ hw start (by omega),l.word_eq p s hw deep]
  apply pack_congr
  intro i _
  rw [coverLeaf_eq]

def ScanRoom {R : ℕ+} (l : BandLayout R) : Prop :=
  ∀ (p : Fin 4) (s : Fin 3),
    let len := l.length p s+1
    let first := l.firstBin p s
    0 < first/4/2^(scanInner len) ∧ (first/4) % (2^(scanInner len))+len ≤ 2^(scanInner len)*2^(scanOuter len)

def phaseCover {R : ℕ+} (l : BandLayout R) (w φ e : ℕ) (slope budget : ℕ → ℕ) (off : Bool → ℕ → ℤ)
    (p : Fin 4) (s : Fin 3) (u : Bool) :=
  let len := l.length p s+1
  scannedWord l.seed w (l.firstBin p s) len (scanInner len) (scanOuter len) (coverLeaf u R φ e slope budget off)

theorem phaseCover_eq {R : ℕ+} (l : BandLayout R) (scan : ScanRoom l) (w φ e : ℕ) (hw : 96 ≤ w)
    (slope budget : ℕ → ℕ) (off : Bool → ℕ → ℤ) (p : Fin 4) (s : Fin 3) (u : Bool) :
    phaseCover l w φ e slope budget off p s u =
      packed w (l.length p s+1) (fun i =>
        let j := l.firstBin p s+4*i
        clippedTarget (coverTarget u R j (enclosedLow l.seed j) (enclosedEnd l.seed j) φ e slope budget off)) := by
  obtain ⟨start,room⟩ := scan p s
  unfold phaseCover
  dsimp only
  rw [scannedWord_eq _ _ _ _ _ _ _ hw start room]
  apply pack_congr
  intro i _
  rw [coverLeaf_eq]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset Polynomial PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer
open PrimePowerAP.PackedPower PrimePowerAP.HistTile PrimePowerAP.Mesh
open PrimePowerAP.ScalarLayers PrimePowerAP.Packing PrimePowerAP.Cyclic

theorem residue_count_le_scalar (q B k a i : ℕ) (f : ℕ → ℕ) :
    count q B f k a i ≤ (scalar B f k).coeff i := by
  classical
  rw [count_tuples,scalar,finsetSum_coeff]
  apply sum_le_sum
  intro t _
  rw [coeff_X_pow]
  by_cases h : index f t = i
  · simp only [h,ite_true,eq_self]
    split <;> decide
  · simp [h,Ne.symm h]

theorem residue_count_fits {q ref k a j : ℕ} (hm : HistBank.Good ref)
    (s : Scalar ref k) (top : j ≤ nodeBin ref (cellCount ref)) :
    count q bound (logBin (rate ref)) k a j < 2^(width ref) := by
  by_cases hj : j < k*baseBin ref
  · rw [count_tuples,Finset.sum_eq_zero]
    · exact Nat.two_pow_pos _
    · intro t _
      rw [shifted hm t]
      exact ite_eq_right (by intro h; omega)
  · let i := j-k*baseBin ref
    have key : k*baseBin ref+i=j := by dsimp only [i]; omega
    have hi : i < span ref k := by unfold span; dsimp only [i]; omega
    rw [← key,shifted_count (pin_constants hm).1.ge]
    exact (residue_count_le_scalar q bound k a i (bin ref)).trans_lt (s.fits i hi)

theorem residue_count_fits_double {S : ℕ+} {q ref k a j : ℕ} (hm : HistBank.Good ref)
    (hs : (S:ℕ)=2*(rate ref:ℕ)) (hk : k ≤ 7) (s : Scalar ref k)
    (top : j/2 ≤ nodeBin ref (cellCount ref)) : count q bound (logBin S) k a j < 2^(width ref+2) := by
  apply fine_count_fits hs hk
  intro i hi
  exact residue_count_fits hm s ((mem_Icc.mp hi).2.trans top)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def integerPhase {R : ℕ+} (l : BandLayout R) (w φ e : ℕ) (t : IntegerParameters)
    (s b : ℕ → ℕ) (o : Bool → ℕ → ℤ) (p : Fin 4) (part : Fin 3) (u : Bool) :=
  phaseCover l w φ e (IntegerParameters.cached t.slope s) (IntegerParameters.cached t.budget b)
    (fun side => IntegerParameters.cached (t.offset side) (o side)) p part u

theorem integerPhase_eq {R : ℕ+} (l : BandLayout R) (w φ e : ℕ) {t : IntegerParameters}
    {s b : ℕ → ℕ} {o : Bool → ℕ → ℤ} (h : t.Agrees s b o) (p : Fin 4) (part : Fin 3) (u : Bool) :
    integerPhase l w φ e t s b o p part u=phaseCover l w φ e s b o p part u := by
  obtain ⟨hs,hb,ho⟩ := IntegerParameters.values h
  unfold integerPhase
  rw [hs,hb,ho]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.TileEdges PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools

namespace SourceTrimmedScanDetails
end SourceTrimmedScanDetails
open SourceTrimmedScanDetails

private theorem SourceTrimmedScanDetails.cut_pages {w b skip len outer : ℕ} {data v : ℕ → ℕ}
    (bp : 0 < b) (room : skip+len ≤ b*2^outer) (fits : Fits w (b*2^outer) v)
    (pages : ∀ p, data p=packed w b (fun i => v (b*p+i))) :
    cut w len skip (joinPages w b (fun p => if b*p < skip+len then data p else 0) outer 0)=
      cut w len skip (joinPages w b data outer 0) := by
  let safe := fun i => if b*(i/b) < skip+len then v i else 0
  have kept (p : ℕ) : (if b*p < skip+len then data p else 0)=packed w b (fun i => safe (b*p+i)) := by
    have recode : packed w b (fun i => safe (b*p+i))=
        packed w b (fun i => if b*p < skip+len then v (b*p+i) else 0) := by
      apply pack_congr
      intro i hi
      have part : (b*p+i)/b=p := by
        rw [Nat.add_comm,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt hi,Nat.zero_add]
      simp only [safe,part]
    rw [recode]
    by_cases test : b*p < skip+len
    · simp only [ite_eq_left test,pages]
    · simp [test,packed,word]
  have limited := joinPages_eq kept outer 0
  have full := joinPages_eq pages outer 0
  simp only [Nat.mul_zero,Nat.zero_add] at limited full
  have bounded : Fits w (b*2^outer) safe := by
    intro i hi
    by_cases test : b*(i/b) < skip+len
    · simpa only [safe,ite_eq_left test] using fits i hi
    · simpa only [safe,ite_eq_right test] using Nat.two_pow_pos w
  rw [limited,full,cut_eq safe bounded room,cut_eq v fits room]
  apply pack_congr
  intro i hi
  apply ite_eq_left
  exact (Nat.mul_div_le (skip+i) b).trans_lt (Nat.add_lt_add_left hi skip)

def trimmedScan (s w first len inner outer : ℕ) (f : ℕ → EdgePair → ℤ) :=
  let b := 2^inner
  let root := first/4/b
  let skip := (first/4) % b
  let r : Fin 4 := ⟨first % 4,Nat.mod_lt _ (by decide)⟩
  let data (p : ℕ) := edgePack s w (sampledLeaf s r f) inner (root+p) (quickPair s (root+p))
  if 96 ≤ w ∧ 0 < root ∧ skip+len ≤ b*2^outer then
    cut w len skip (joinPages w b (fun p => if b*p < skip+len then data p else 0) outer 0)
  else scannedWord s w first len inner outer f

theorem trimmedScan_eq (s w first len inner outer : ℕ) (f : ℕ → EdgePair → ℤ) :
    trimmedScan s w first len inner outer f=scannedWord s w first len inner outer f := by
  by_cases valid : 96 ≤ w ∧ 0 < first/4/(2^inner) ∧ (first/4) % (2^inner)+len ≤ 2^inner*2^outer
  · obtain ⟨hw,start,room⟩ := valid
    let b := 2^inner
    let root := first/4/b
    let skip := (first/4) % b
    let r : Fin 4 := ⟨first % 4,Nat.mod_lt _ (by decide)⟩
    let ix (i : ℕ) := 4*(root*b+i)+r.val
    let v (i : ℕ) := clippedTarget (f (ix i) (exactPair s (ix i)))
    let data (p : ℕ) := edgePack s w (sampledLeaf s r f) inner (root+p) (quickPair s (root+p))
    have pos : 0< root := start
    have bp : 0< b := Nat.two_pow_pos _
    have page (p : ℕ) : data p=packed w b (fun i => v (b*p+i)) := by
      unfold data
      rw [quickPair_eq,edgePack_values _ _ _ _ _ (by omega)]
      apply pack_congr
      intro i _
      change sampledLeaf s r f ((root+p)*b+i) _=v (b*p+i)
      have h : 0 < (root+p)*b+i := Nat.add_pos_left (Nat.mul_pos (by omega) bp) _
      rw [sampledLeaf,fourPair_eq _ _ h]
      have idx : 4*((root+p)*b+i)+r.val=ix (b*p+i) := by unfold ix; ring
      rw [idx]
    have fits : Fits w (b*2^outer) v := by
      intro i _
      exact (clippedTarget_bound _).trans_lt ((by decide : 2^91 < 2^96).trans_le (Nat.pow_le_pow_right (by decide) hw))
    unfold trimmedScan
    dsimp only
    rw [ite_eq_left ⟨hw,start,room⟩]
    exact cut_pages bp room fits page
  · unfold trimmedScan
    dsimp only
    exact ite_eq_right valid

def trimmedIntegerPhase {R : ℕ+} (l : BandLayout R) (w φ e : ℕ) (t : IntegerParameters)
    (s b : ℕ → ℕ) (o : Bool → ℕ → ℤ) (p : Fin 4) (part : Fin 3) (u : Bool) :=
  let len := l.length p part+1
  trimmedScan l.seed w (l.firstBin p part) len (scanInner len) (scanOuter len)
    (coverLeaf u R φ e (IntegerParameters.cached t.slope s) (IntegerParameters.cached t.budget b)
      (fun side => IntegerParameters.cached (t.offset side) (o side)))

theorem trimmedIntegerPhase_eq {R : ℕ+} (l : BandLayout R) (w φ e : ℕ) {t : IntegerParameters}
    {s b : ℕ → ℕ} {o : Bool → ℕ → ℤ} (h : t.Agrees s b o) (p : Fin 4) (part : Fin 3) (u : Bool) :
    trimmedIntegerPhase l w φ e t s b o p part u=phaseCover l w φ e s b o p part u := by
  unfold trimmedIntegerPhase
  rw [trimmedScan_eq]
  exact integerPhase_eq l w φ e h p part u

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.TileEdges PrimePowerAP.Packing
open PrimePowerAP.WordOps

def encodeEdges (x y : ℕ) :=
  if x < 2^43 ∧ y < 2^43 then x+2^43*y+1 else 0

theorem encodeEdges_le (x y : ℕ) : encodeEdges x y ≤ 2^86 := by
  unfold encodeEdges
  split <;> omega

def readEdges (z x y : ℕ) : ℕ × ℕ :=
  if z=0 then (x,y) else ((z-1) % (2^43),(z-1)/2^43)

theorem readEdges_eq (x y : ℕ) : readEdges (encodeEdges x y) x y=(x,y) := by
  unfold encodeEdges
  by_cases h : x < 2^43 ∧ y < 2^43
  · simp only [ite_eq_left h,readEdges,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h.1,Nat.add_mul_div_left _ _ (by decide : 0 < 2^43),
      Nat.div_eq_of_lt h.1,Nat.zero_add]
  · simp only [ite_eq_right h,readEdges,ite_true]

def edgeCode (v : EdgePair) : ℤ :=
  (encodeEdges (max (10^11) (up v.1.1)) (min (10^12+1) (up v.2.2)) : ℤ)-targetBias

theorem edgeCode_eq (s j : ℕ) :
    clippedTarget (edgeCode (exactPair s j))=encodeEdges (enclosedLow s j) (enclosedEnd s j) := by
  simp only [edgeCode,exactPair,enclosedLow,enclosedEnd,quick_eq,clippedTarget]
  have h := encodeEdges_le (max (10^11) (up (atIndex s j).1)) (min (10^12+1) (up (atIndex s (j+1)).2))
  omega

def phaseEdges {R : ℕ+} (l : BandLayout R) (p : Fin 4) (part : Fin 3) :=
  let len := l.length p part+1
  trimmedScan l.seed 96 (l.firstBin p part) len (scanInner len) (scanOuter len) (fun _ => edgeCode)

theorem phaseEdges_eq {R : ℕ+} (l : BandLayout R) (ok : ScanRoom l) (p : Fin 4) (part : Fin 3) :
    phaseEdges l p part=packed 96 (l.length p part+1) (fun i =>
      let j := l.firstBin p part+4*i
      encodeEdges (enclosedLow l.seed j) (enclosedEnd l.seed j)) := by
  obtain ⟨start,room⟩ := ok p part
  unfold phaseEdges
  dsimp only
  rw [trimmedScan_eq,scannedWord_eq _ _ _ _ _ _ _ (by decide) start (by omega)]
  apply pack_congr
  intro i _
  exact edgeCode_eq _ _

def mappedPhase {R : ℕ+} (l : BandLayout R) (w φ e : ℕ) (t : IntegerParameters) (s b : ℕ → ℕ)
    (o : Bool → ℕ → ℤ) (p : Fin 4) (part : Fin 3) (u : Bool) (edges : ℕ) :=
  let len := l.length p part+1
  mapLanes 96 w (fun i code =>
    let j := l.firstBin p part+4*i
    let bounds := readEdges code (enclosedLow l.seed j) (enclosedEnd l.seed j)
    clippedTarget (coverTarget u R j bounds.1 bounds.2 φ e
      (IntegerParameters.cached t.slope s) (IntegerParameters.cached t.budget b)
      (fun side => IntegerParameters.cached (t.offset side) (o side)))) (len.log2+1) len 0 edges

theorem mappedPhase_eq {R : ℕ+} (l : BandLayout R) (scan : ScanRoom l) (w φ e : ℕ)
    (hw : 96 ≤ w) {t : IntegerParameters} {s b : ℕ → ℕ} {o : Bool → ℕ → ℤ} (h : t.Agrees s b o)
    (p : Fin 4) (part : Fin 3) (u : Bool) {edges : ℕ} (correct : edges=phaseEdges l p part) :
    mappedPhase l w φ e t s b o p part u edges=phaseCover l w φ e s b o p part u := by
  obtain ⟨hs,hb,ho⟩ := IntegerParameters.values h
  rw [mappedPhase,correct,phaseEdges_eq l scan,phaseCover_eq l scan _ _ _ hw]
  dsimp only
  rw [mapLanes_eq,hs,hb,ho]
  · apply pack_congr
    intro i _
    simp only [Nat.zero_add,readEdges_eq]
  · intro i _
    exact (encodeEdges_le _ _).trans_lt (by decide : 2^86 < 2^96)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.RotateRows

def phaseCell {R : ℕ+} (l : BandLayout R) (φ e : ℕ) (s b : ℕ → ℕ) (o : Bool → ℕ → ℤ)
    (p : Fin 4) (part : Fin 3) (u : Bool) (i : ℕ) :=
  let j := l.firstBin p part + 4*i
  clippedTarget (coverTarget u R j (enclosedLow l.seed j) (enclosedEnd l.seed j) φ e s b o)

def targetAtCode {R : ℕ+} (l : BandLayout R) (φ e : ℕ) (t : IntegerParameters)
    (s b : ℕ → ℕ) (o : Bool → ℕ → ℤ) (p : Fin 4) (part : Fin 3) (u : Bool) (i code : ℕ) :=
  let j := l.firstBin p part+4*i
  let edges := readEdges code (enclosedLow l.seed j) (enclosedEnd l.seed j)
  load edges.1 fun x => load edges.2 fun y =>
    clippedTarget (coverTarget u R j x y φ e
      (IntegerParameters.cached t.slope s) (IntegerParameters.cached t.budget b)
      (fun side => IntegerParameters.cached (t.offset side) (o side)))

def phasePiece {R : ℕ+} (l : BandLayout R) (w φ e : ℕ) (t : IntegerParameters)
    (s b : ℕ → ℕ) (o : Bool → ℕ → ℤ) (p : Fin 4) (part : Fin 3) (u : Bool)
    (first size edges : ℕ) :=
  load (cut 96 size first edges) (mapLanes 96 w (targetAtCode l φ e t s b o p part u)
    (size.log2+1) size first)

theorem phasePiece_eq {R : ℕ+} (l : BandLayout R) (scan : ScanRoom l) (w φ e : ℕ)
    {t : IntegerParameters} {s b : ℕ → ℕ} {o : Bool → ℕ → ℤ} (h : t.Agrees s b o)
    (p : Fin 4) (part : Fin 3) (u : Bool) (first size : ℕ) (room : first+size ≤ l.length p part+1)
    {edges : ℕ} (correct : edges=phaseEdges l p part) :
    phasePiece l w φ e t s b o p part u first size edges =
      packed w size (fun i => phaseCell l φ e s b o p part u (first+i)) := by
  obtain ⟨hs,hb,ho⟩ := IntegerParameters.values h
  let codes (i : ℕ) := let j := l.firstBin p part+4*i
                       encodeEdges (enclosedLow l.seed j) (enclosedEnd l.seed j)
  have fit (i : ℕ) : codes i < 2^96 := (encodeEdges_le _ _).trans_lt (by decide : 2^86 < 2^96)
  rw [phasePiece,load_eq,correct,phaseEdges_eq l scan]
  rw [cut_eq codes (fun i _ => fit i) room,mapLanes_eq _ _ _ _ _ _ _ (fun i _ => fit (first+i))]
  apply pack_congr
  intro i _
  simp only [targetAtCode,codes,readEdges_eq,load_eq,hs,hb,ho,phaseCell]

structure TargetPiece (w : ℕ) (f : ℕ → ℕ) (first size : ℕ) where
  data : ℕ
  correct : data=packed w size (fun i => f (first+i))

def TargetPiece.join {w first a b : ℕ} {f : ℕ → ℕ}
    (left : TargetPiece w f first a) (right : TargetPiece w f (first+a) b) : TargetPiece w f first (a+b) where
  data := left.data + (right.data <<< (w*a))
  correct := by
    rw [left.correct,right.correct]
    simpa only [packed,Nat.shiftLeft_eq,pow_mul,Nat.add_assoc,Nat.mul_comm ((2^w)^a)] using
      (Packing.split (2^w) a b (fun i => f (first+i))).symm

theorem phaseOfPieces {R : ℕ+} (l : BandLayout R) (scan : ScanRoom l) (w φ e : ℕ) (hw : 96 ≤ w)
    (s b : ℕ → ℕ) (o : Bool → ℕ → ℤ) (p : Fin 4) (part : Fin 3) (u : Bool)
    (piece : TargetPiece w (phaseCell l φ e s b o p part u) 0 (l.length p part+1)) :
    piece.data=phaseCover l w φ e s b o p part u := by
  rw [piece.correct,phaseCover_eq l scan _ _ _ hw]
  simp only [phaseCell,Nat.zero_add]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools

def bindValue {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

theorem bindValue_eq {α : Type} (n : ℕ) (f : ℕ → α) : bindValue n f=f n := by cases n <;> rfl

def edgeProduct {α : Type} (a b : ℕ × ℕ) (next : ℕ × ℕ → α) :=
  bindValue ((a.1*b.1) >>> 160) fun l =>
    bindValue ((a.2*b.2+scale-1) >>> 160) fun h => next (l,h)

theorem edgeProduct_eq {α : Type} (a b : ℕ × ℕ) (next : ℕ × ℕ → α) :
    edgeProduct a b next=next (mul a b) := by
  simp only [edgeProduct,bindValue_eq,Nat.shiftRight_eq_div_pow,mul]

def storedEdgeCode (v : EdgePair) :=
  encodeEdges (max (10^11) ((v.1.1+scale-1) >>> 160)) (min (10^12+1) ((v.2.2+scale-1) >>> 160))

theorem storedEdgeCode_eq (v : EdgePair) : storedEdgeCode v=clippedTarget (edgeCode v) := by
  let x := max (10^11) (up v.1.1)
  let y := min (10^12+1) (up v.2.2)
  have e : storedEdgeCode v=encodeEdges x y := by
    simp only [storedEdgeCode,x,y,up,Nat.shiftRight_eq_div_pow]
  rw [e]
  change encodeEdges x y=(min (2^91:ℤ) (targetBias+(((encodeEdges x y:ℕ):ℤ)-targetBias))).toNat
  have cap := encodeEdges_le x y
  omega

def fastEdgePack (s : ℕ) (r : Fin 4) : ℕ → EdgePair → ℕ
  | 0,v => storedEdgeCode (fourPair s r v)
  | d+1,v =>
    edgeProduct v.1 v.1 fun l =>
    edgeProduct l (unit s) fun m =>
    edgeProduct v.2 v.2 fun h =>
      fastEdgePack s r d (l,m)+(fastEdgePack s r d (m,h) <<< (96*(1<<<d)))

theorem fastEdgePack_eq (s : ℕ) (r : Fin 4) (d j : ℕ) (v : EdgePair) :
    fastEdgePack s r d v=edgePack s 96 (sampledLeaf s r (fun _ => edgeCode)) d j v := by
  induction d generalizing v j with
  | zero => exact storedEdgeCode_eq _
  | succ d ih =>
    simp only [fastEdgePack,edgeProduct_eq,edgePack,childPair,Bool.false_eq_true,ite_false,ite_true,
      ← ih]

def fastPhaseEdges {R : ℕ+} (l : BandLayout R) (p : Fin 4) (part : Fin 3) :=
  let first := l.firstBin p part
  let len := l.length p part+1
  let inner := scanInner len
  let outer := scanOuter len
  let b := 2^inner
  let root := first/4/b
  let skip := (first/4) % b
  let r : Fin 4 := ⟨first % 4,Nat.mod_lt _ (by decide)⟩
  let data := fun a => fastEdgePack l.seed r inner (quickPair l.seed (root+a))
  cut 96 len skip (joinPages 96 b (fun a => if b*a < skip+len then data a else 0) outer 0)

theorem fastPhaseEdges_eq {R : ℕ+} (l : BandLayout R) (ok : ScanRoom l) (p : Fin 4) (part : Fin 3) :
    fastPhaseEdges l p part=phaseEdges l p part := by
  obtain ⟨positive,room⟩ := ok p part
  unfold fastPhaseEdges phaseEdges trimmedScan
  dsimp only
  rw [ite_eq_left ⟨le_rfl,positive,room⟩]
  simp only [← fastEdgePack_eq]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.WordOps PrimePowerAP.Packing PrimePowerAP.LaneTools

def edgeSequence {R : ℕ+} (l : BandLayout R) (p : Fin 4) (part : Fin 3) (i : ℕ) :=
  let j := l.firstBin p part+4*i
  encodeEdges (enclosedLow l.seed j) (enclosedEnd l.seed j)

def edgeSlice {R : ℕ+} (l : BandLayout R) (p : Fin 4) (part : Fin 3) (start size inner outer : ℕ)
    (positive : 0 < (l.firstBin p part+4*start)/4/2^inner)
    (room : ((l.firstBin p part+4*start)/4) % (2^inner)+size ≤ 2^inner*2^outer) :
    TargetPiece 96 (edgeSequence l p part) start size := by
  let first := l.firstBin p part+4*start
  let b := 2^inner
  let root := first/4/b
  let skip := (first/4) % b
  let r : Fin 4 := ⟨first % 4,Nat.mod_lt _ (by decide)⟩
  let data := fun a => fastEdgePack l.seed r inner (quickPair l.seed (root+a))
  refine ⟨cut 96 size skip (joinPages 96 b (fun a => if b*a < skip+size then data a else 0) outer 0),?_⟩
  have equal : cut 96 size skip (joinPages 96 b (fun a => if b*a < skip+size then data a else 0) outer 0)=
      trimmedScan l.seed 96 first size inner outer (fun _ => edgeCode) := by
    unfold trimmedScan
    dsimp only
    rw [ite_eq_left ⟨le_rfl,positive,room⟩]
    simp only [data,← fastEdgePack_eq,first,b,root,skip,r]
  rw [equal,trimmedScan_eq,scannedWord_eq _ _ _ _ _ _ _ (by decide) positive room]
  apply pack_congr
  intro i _
  rw [edgeCode_eq]
  simp only [edgeSequence,Nat.mul_add,Nat.add_assoc]

theorem phaseEdgesOfPieces {R : ℕ+} (l : BandLayout R) (scan : ScanRoom l) (p : Fin 4)
    (part : Fin 3) (piece : TargetPiece 96 (edgeSequence l p part) 0 (l.length p part+1)) :
    piece.data=phaseEdges l p part := by
  rw [piece.correct,phaseEdges_eq l scan]
  simp only [edgeSequence,Nat.zero_add]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools

def lowerEdgePoint (a : ℕ × ℕ) := max (10^11) ((a.1+scale-1) >>> 160)
def upperEdgePoint (a : ℕ × ℕ) := min (10^12+1) ((a.2+scale-1) >>> 160)

def firstUpper : ℕ → ℕ × ℕ → ℕ
  | 0,a => upperEdgePoint a
  | d+1,a => edgeProduct a a fun even => firstUpper d even

def edgePoints (s d : ℕ) : ℕ × ℕ → ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ × ℕ → ℕ → ℕ)
    (fun a after => upperEdgePoint a + (encodeEdges (lowerEdgePoint a) after <<< 43))
    (fun k previous a after =>
    edgeProduct a a fun even =>
    edgeProduct even (unit s) fun odd =>
    bindValue (previous odd after) fun right =>
      previous even (right &&& 8796093022207) + ((right >>> 43) <<< (43+96*(1<<<k)))) d

def uniquePage (s d j : ℕ) :=
  let v := quickPair s j
  edgePoints s (d+2) v.1 (firstUpper (d+2) v.2) >>> 43

end Goldbach.SmallCompositeAP
end
