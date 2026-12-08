import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Bins
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools

namespace PrimePowerAP.CertificateNumbers

abbrev x6f031a3cd165 : Nat := 0x100000000000100000000000000000000000000000000000000000100000100000000000100000100000000000000000000000100000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000100000100000000000100000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000100000000000100000000000000000000000000000000000300000300000100000100000300000000000000000000000300000300000000000000000000000300000000000100000000000000000000000000000300000000000000000000000000000300000100000000000000000000000000000100000000000100000300000100000300000000000000000000000000000000000000000300000000000000000000000000000000000100000000000000000000000000000000000100000000000000000000000000000000000400000000000000000000000400000300000300000400000000000000000000000000000000000000000000000300000000000300000400000300000300000300000000000000000300000000000400000400000000000300000000000000000000000400000000000400000000000000000000000000000300000400000000000000000300000000000300000000000400000400000000000000000300000400000400000000000000000000000300000000000300000400000400000600000400000400000600000400000300000400000000000600000000000000000400000300000300000300000600000400000400000300000600000300000000000600000700000400000000000600000000000700000300000600000300000300000400000400000600000700000400000600000600000700000300000700000600000600000600000900000700000700000300000600000a00000700000600000300000300000700000600000600000c00000700000600000a00000700000600000700000600000a00000c00000900000600001000000c00000a00000c00000900000900000f00000a00000a00000a00000a00000900000c00000f00001000000f00000f00000f00001000000f00001500001500001300001300001500000f00001a00001800001800001800000f00001600001500002000001b00002200001b00001b00001b00002300002100002e00002a00003300002d00002d00003b00004800004800003900005200005d0000660000690000990000b4

end PrimePowerAP.CertificateNumbers

namespace PrimePowerAP.Cyclic
open Finset Polynomial AtomTuples BinTransfer

abbrev Allowed (q : ℕ) := q = 9 ∨ q = 25 ∨ q = 27 ∨ q = 49

def size : ℕ → ℕ
  | 9 => 6
  | 25 => 20
  | 27 => 18
  | 49 => 42
  | _ => 1

def generator (q : ℕ) : ℕ := if q = 49 then 3 else 2
def res (q c : ℕ) := Nat.mod (generator q ^ c) q
def locate (q a : ℕ) := ((List.range (size q)).map (res q)).idxOf a
def cls (q n : ℕ) := locate q (Nat.mod n q)
def op (q i j : ℕ) := Nat.mod (i+j) (size q)
def subClass (q c i : ℕ) := Nat.mod (c+size q-i) (size q)

private theorem tables {q : ℕ} (hm : Allowed q) :
    (∀ a : Fin q, a.val.Coprime q → locate q a.val < size q ∧ res q (locate q a.val) = a.val) ∧
    (∀ i j : Fin (size q), (res q i = res q j → i.val = j.val) ∧
      res q (op q i j) = Nat.mod (res q i * res q j) q) := by
  rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem op_iff {q i j c : ℕ} (hi : i < size q) (hj : j < size q) (hc : c < size q) :
    op q i j = c ↔ j = subClass q c i := by
  let m := size q
  change i < m at hi
  change j < m at hj
  change c < m at hc
  change Nat.mod (i+j) m = c ↔ j = Nat.mod (c+m-i) m
  have fold (x : ℕ) (hx : x < m+m) :
      Nat.mod x m = if x < m then x else x-m := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have eqn : x = (x-m)+m := by omega
      calc
        Nat.mod x m = Nat.mod ((x-m)+m) m := congrArg (fun a => Nat.mod a m) eqn
        _ = Nat.mod (x-m) m := Nat.add_mod_right _ _
        _ = x-m := Nat.mod_eq_of_lt (by omega)
  rw [fold (i+j) (by omega), fold (c+m-i) (by omega)]
  split_ifs <;> omega

theorem cls_spec {q n : ℕ} (hm : Allowed q) (hn : n.Coprime q) :
    cls q n < size q ∧ res q (cls q n) = Nat.mod n q := by
  have hp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h : (Nat.mod n q).Coprime q := by
    change Nat.gcd (Nat.mod n q) q = 1
    exact (Nat.gcd_rec q n).symm.trans ((Nat.gcd_comm q n).trans hn)
  exact (tables hm).1 ⟨Nat.mod n q, Nat.mod_lt n hp⟩ h

theorem cls_mul {q a b : ℕ} (hm : Allowed q) (ha : a.Coprime q) (hb : b.Coprime q) :
    cls q (a*b) = op q (cls q a) (cls q b) := by
  obtain ⟨la,ea⟩ := cls_spec hm ha
  obtain ⟨lb,eb⟩ := cls_spec hm hb
  obtain ⟨lc,ec⟩ := cls_spec hm (Nat.Coprime.mul_left ha hb)
  have mpos : 0 < size q := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  have tab := (tables hm).2 ⟨_,la⟩ ⟨_,lb⟩
  apply ((tables hm).2 ⟨_,lc⟩ ⟨_,Nat.mod_lt _ mpos⟩).1
  change res q (cls q (a*b)) = res q (op q (cls q a) (cls q b))
  rw [ec,tab.2,ea,eb]
  exact Nat.mul_mod a b q

theorem cls_eq_iff {q n c : ℕ} (hm : Allowed q) (hn : n.Coprime q) (hc : c < size q) :
    cls q n = c ↔ Nat.mod n q = Nat.mod (res q c) q := by
  obtain ⟨h1,h2⟩ := cls_spec hm hn
  have qp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  have reduced : Nat.mod (res q c) q = res q c := Nat.mod_eq_of_lt (Nat.mod_lt _ qp)
  rw [reduced]
  exact ⟨fun eqn => eqn ▸ h2.symm, fun eqn => ((tables hm).2 ⟨_,h1⟩ ⟨_,hc⟩).1 (h2.trans eqn)⟩

theorem product_unit {q B k : ℕ} (hm : Allowed q) (t : Tuple B k) : (product t).Coprime q := by
  unfold product
  exact Nat.Coprime.prod_left fun i _ => Nat.Coprime.coprime_dvd_right
    (LogShort.modulus_dvd_wheel hm) (t i).prop.2

noncomputable def tuplePoly (q B : ℕ) (bin : ℕ → ℕ) (k c : ℕ) : ℕ[X] :=
  ∑ t : Tuple B k, if cls q (product t) = c then X ^ index bin t else 0

-- Tuple concatenation gives convolution in the class and bin coordinates.
theorem poly_add {q : ℕ} (hm : Allowed q) (B : ℕ) (bin : ℕ → ℕ) (a b c : ℕ) (hc : c < size q) :
    tuplePoly q B bin (a+b) c =
      ∑ d ∈ range (size q), tuplePoly q B bin a d * tuplePoly q B bin b (subClass q c d) := by
  unfold tuplePoly
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom B) a b)
    (fun t : Tuple B (a+b) => (if cls q (product t) = c then X ^ index bin t else 0 : ℕ[X])),
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (if cls q (product (Fin.append u v)) = c then X ^ index bin (Fin.append u v) else 0) = _
  have prod_append : product (Fin.append u v) = product u * product v := by
    simp only [product, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have idx_append : index bin (Fin.append u v) = index bin u + index bin v := by
    simp only [index, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [prod_append, idx_append, cls_mul hm (product_unit hm u) (product_unit hm v), pow_add]
  have hu := (cls_spec hm (product_unit hm u)).1
  have hv := (cls_spec hm (product_unit hm v)).1
  have key := op_iff hu hv hc
  rw [Finset.sum_eq_single (cls q (product u))]
  · rw [ite_eq_left rfl]
    by_cases h : op q (cls q (product u)) (cls q (product v)) = c
    · rw [ite_eq_left h, ite_eq_left (key.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun e => h (key.mpr e)), mul_zero]
  · intro d _ hd
    rw [ite_eq_right (Ne.symm hd), zero_mul]
  · intro h
    exact (h (mem_range.mpr hu)).elim

theorem poly_coeff {q : ℕ} (hm : Allowed q) (B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) (hc : c < size q) :
    (tuplePoly q B bin k c).coeff i = count q B bin k (res q c) i := by
  rw [count_tuples, tuplePoly, finsetSum_coeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hiff := cls_eq_iff hm (product_unit hm t) hc
  by_cases h : cls q (product t) = c
  · rw [ite_eq_left h, coeff_X_pow]
    by_cases h2 : index bin t = i
    · rw [ite_eq_left h2.symm, ite_eq_left ⟨h2, hiff.mp h⟩]
    · rw [ite_eq_right (Ne.symm h2), ite_eq_right (fun e => h2 e.1)]
  · rw [ite_eq_right h, coeff_zero, ite_eq_right (fun e => h (hiff.mpr e.2))]

end PrimePowerAP.Cyclic

namespace PrimePowerAP.CommonBands
open FineGeometry SharedBand

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb0k7 : Cache ((collect FineGeometry.Nine.source 7 0).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb0k7 : valid FineGeometry.Nine.source 7 0 eb0k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb0k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 0)) eb0k7.val (endValue FineGeometry.Nine.source 7 0)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=0) (by decide) FineGeometry.Nine.source eb0k7 singleInputb0k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b0k7 := input (q:=9) (k:=7) (t:=0) (by decide) FineGeometry.Nine.source eb0k7 vb0k7 singleInputb0k7
private noncomputable abbrev originalhb0k7 := coarsen b0k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb0k7 : Cache (originalhb0k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb0k7 : Cache (originalhb0k7.data) := by
  refine SinglePair.cached b0k7 ehb0k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb0k7 := memo originalhb0k7 ehb0k7 vhb0k7
private noncomputable abbrev originalub0k7 := coarsen hb0k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub0k7 : Cache (originalub0k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub0k7 : Cache (originalub0k7.data) := by
  refine SinglePair.cached hb0k7 eub0k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub0k7 := memo originalub0k7 eub0k7 vub0k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb128k7 : Cache ((collect FineGeometry.Nine.source 7 128).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb128k7 : valid FineGeometry.Nine.source 7 128 eb128k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb128k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 128)) eb128k7.val (endValue FineGeometry.Nine.source 7 128)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=128) (by decide) FineGeometry.Nine.source eb128k7 singleInputb128k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b128k7 := input (q:=9) (k:=7) (t:=128) (by decide) FineGeometry.Nine.source eb128k7 vb128k7 singleInputb128k7
private noncomputable abbrev originalhb128k7 := coarsen b128k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb128k7 : Cache (originalhb128k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb128k7 : Cache (originalhb128k7.data) := by
  refine SinglePair.cached b128k7 ehb128k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb128k7 := memo originalhb128k7 ehb128k7 vhb128k7
private noncomputable abbrev originalub128k7 := coarsen hb128k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub128k7 : Cache (originalub128k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub128k7 : Cache (originalub128k7.data) := by
  refine SinglePair.cached hb128k7 eub128k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub128k7 := memo originalub128k7 eub128k7 vub128k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb256k7 : Cache ((collect FineGeometry.Nine.source 7 256).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb256k7 : valid FineGeometry.Nine.source 7 256 eb256k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb256k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 256)) eb256k7.val (endValue FineGeometry.Nine.source 7 256)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=256) (by decide) FineGeometry.Nine.source eb256k7 singleInputb256k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b256k7 := input (q:=9) (k:=7) (t:=256) (by decide) FineGeometry.Nine.source eb256k7 vb256k7 singleInputb256k7
private noncomputable abbrev originalhb256k7 := coarsen b256k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb256k7 : Cache (originalhb256k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb256k7 : Cache (originalhb256k7.data) := by
  refine SinglePair.cached b256k7 ehb256k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb256k7 := memo originalhb256k7 ehb256k7 vhb256k7
private noncomputable abbrev originalub256k7 := coarsen hb256k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub256k7 : Cache (originalub256k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub256k7 : Cache (originalub256k7.data) := by
  refine SinglePair.cached hb256k7 eub256k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub256k7 := memo originalub256k7 eub256k7 vub256k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb384k7 : Cache ((collect FineGeometry.Nine.source 7 384).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb384k7 : valid FineGeometry.Nine.source 7 384 eb384k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb384k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 384)) eb384k7.val (endValue FineGeometry.Nine.source 7 384)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=384) (by decide) FineGeometry.Nine.source eb384k7 singleInputb384k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b384k7 := input (q:=9) (k:=7) (t:=384) (by decide) FineGeometry.Nine.source eb384k7 vb384k7 singleInputb384k7
private noncomputable abbrev originalhb384k7 := coarsen b384k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb384k7 : Cache (originalhb384k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb384k7 : Cache (originalhb384k7.data) := by
  refine SinglePair.cached b384k7 ehb384k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb384k7 := memo originalhb384k7 ehb384k7 vhb384k7
private noncomputable abbrev originalub384k7 := coarsen hb384k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub384k7 : Cache (originalub384k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub384k7 : Cache (originalub384k7.data) := by
  refine SinglePair.cached hb384k7 eub384k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub384k7 := memo originalub384k7 eub384k7 vub384k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb512k7 : Cache ((collect FineGeometry.Nine.source 7 512).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb512k7 : valid FineGeometry.Nine.source 7 512 eb512k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb512k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 512)) eb512k7.val (endValue FineGeometry.Nine.source 7 512)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=512) (by decide) FineGeometry.Nine.source eb512k7 singleInputb512k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b512k7 := input (q:=9) (k:=7) (t:=512) (by decide) FineGeometry.Nine.source eb512k7 vb512k7 singleInputb512k7
private noncomputable abbrev originalhb512k7 := coarsen b512k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb512k7 : Cache (originalhb512k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb512k7 : Cache (originalhb512k7.data) := by
  refine SinglePair.cached b512k7 ehb512k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb512k7 := memo originalhb512k7 ehb512k7 vhb512k7
private noncomputable abbrev originalub512k7 := coarsen hb512k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub512k7 : Cache (originalub512k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub512k7 : Cache (originalub512k7.data) := by
  refine SinglePair.cached hb512k7 eub512k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub512k7 := memo originalub512k7 eub512k7 vub512k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb640k7 : Cache ((collect FineGeometry.Nine.source 7 640).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb640k7 : valid FineGeometry.Nine.source 7 640 eb640k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb640k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 640)) eb640k7.val (endValue FineGeometry.Nine.source 7 640)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=640) (by decide) FineGeometry.Nine.source eb640k7 singleInputb640k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b640k7 := input (q:=9) (k:=7) (t:=640) (by decide) FineGeometry.Nine.source eb640k7 vb640k7 singleInputb640k7
private noncomputable abbrev originalhb640k7 := coarsen b640k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb640k7 : Cache (originalhb640k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb640k7 : Cache (originalhb640k7.data) := by
  refine SinglePair.cached b640k7 ehb640k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb640k7 := memo originalhb640k7 ehb640k7 vhb640k7
private noncomputable abbrev originalub640k7 := coarsen hb640k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub640k7 : Cache (originalub640k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub640k7 : Cache (originalub640k7.data) := by
  refine SinglePair.cached hb640k7 eub640k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub640k7 := memo originalub640k7 eub640k7 vub640k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb768k7 : Cache ((collect FineGeometry.Nine.source 7 768).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb768k7 : valid FineGeometry.Nine.source 7 768 eb768k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb768k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 768)) eb768k7.val (endValue FineGeometry.Nine.source 7 768)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=768) (by decide) FineGeometry.Nine.source eb768k7 singleInputb768k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b768k7 := input (q:=9) (k:=7) (t:=768) (by decide) FineGeometry.Nine.source eb768k7 vb768k7 singleInputb768k7
private noncomputable abbrev originalhb768k7 := coarsen b768k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb768k7 : Cache (originalhb768k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb768k7 : Cache (originalhb768k7.data) := by
  refine SinglePair.cached b768k7 ehb768k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb768k7 := memo originalhb768k7 ehb768k7 vhb768k7
private noncomputable abbrev originalub768k7 := coarsen hb768k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub768k7 : Cache (originalub768k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub768k7 : Cache (originalub768k7.data) := by
  refine SinglePair.cached hb768k7 eub768k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub768k7 := memo originalub768k7 eub768k7 vub768k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb896k7 : Cache ((collect FineGeometry.Nine.source 7 896).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb896k7 : valid FineGeometry.Nine.source 7 896 eb896k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb896k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 896)) eb896k7.val (endValue FineGeometry.Nine.source 7 896)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=896) (by decide) FineGeometry.Nine.source eb896k7 singleInputb896k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b896k7 := input (q:=9) (k:=7) (t:=896) (by decide) FineGeometry.Nine.source eb896k7 vb896k7 singleInputb896k7
private noncomputable abbrev originalhb896k7 := coarsen b896k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb896k7 : Cache (originalhb896k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb896k7 : Cache (originalhb896k7.data) := by
  refine SinglePair.cached b896k7 ehb896k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb896k7 := memo originalhb896k7 ehb896k7 vhb896k7
private noncomputable abbrev originalub896k7 := coarsen hb896k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub896k7 : Cache (originalub896k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub896k7 : Cache (originalub896k7.data) := by
  refine SinglePair.cached hb896k7 eub896k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub896k7 := memo originalub896k7 eub896k7 vub896k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb1024k7 : Cache ((collect FineGeometry.Nine.source 7 1024).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb1024k7 : valid FineGeometry.Nine.source 7 1024 eb1024k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1024k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 1024)) eb1024k7.val (endValue FineGeometry.Nine.source 7 1024)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=1024) (by decide) FineGeometry.Nine.source eb1024k7 singleInputb1024k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1024k7 := input (q:=9) (k:=7) (t:=1024) (by decide) FineGeometry.Nine.source eb1024k7 vb1024k7 singleInputb1024k7
private noncomputable abbrev originalhb1024k7 := coarsen b1024k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb1024k7 : Cache (originalhb1024k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb1024k7 : Cache (originalhb1024k7.data) := by
  refine SinglePair.cached b1024k7 ehb1024k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb1024k7 := memo originalhb1024k7 ehb1024k7 vhb1024k7
private noncomputable abbrev originalub1024k7 := coarsen hb1024k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub1024k7 : Cache (originalub1024k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub1024k7 : Cache (originalub1024k7.data) := by
  refine SinglePair.cached hb1024k7 eub1024k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub1024k7 := memo originalub1024k7 eub1024k7 vub1024k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb1152k7 : Cache ((collect FineGeometry.Nine.source 7 1152).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb1152k7 : valid FineGeometry.Nine.source 7 1152 eb1152k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1152k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 1152)) eb1152k7.val (endValue FineGeometry.Nine.source 7 1152)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=1152) (by decide) FineGeometry.Nine.source eb1152k7 singleInputb1152k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1152k7 := input (q:=9) (k:=7) (t:=1152) (by decide) FineGeometry.Nine.source eb1152k7 vb1152k7 singleInputb1152k7
private noncomputable abbrev originalhb1152k7 := coarsen b1152k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb1152k7 : Cache (originalhb1152k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb1152k7 : Cache (originalhb1152k7.data) := by
  refine SinglePair.cached b1152k7 ehb1152k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb1152k7 := memo originalhb1152k7 ehb1152k7 vhb1152k7
private noncomputable abbrev originalub1152k7 := coarsen hb1152k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub1152k7 : Cache (originalub1152k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub1152k7 : Cache (originalub1152k7.data) := by
  refine SinglePair.cached hb1152k7 eub1152k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub1152k7 := memo originalub1152k7 eub1152k7 vub1152k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb1280k7 : Cache ((collect FineGeometry.Nine.source 7 1280).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb1280k7 : valid FineGeometry.Nine.source 7 1280 eb1280k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1280k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 1280)) eb1280k7.val (endValue FineGeometry.Nine.source 7 1280)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=1280) (by decide) FineGeometry.Nine.source eb1280k7 singleInputb1280k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1280k7 := input (q:=9) (k:=7) (t:=1280) (by decide) FineGeometry.Nine.source eb1280k7 vb1280k7 singleInputb1280k7
private noncomputable abbrev originalhb1280k7 := coarsen b1280k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb1280k7 : Cache (originalhb1280k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb1280k7 : Cache (originalhb1280k7.data) := by
  refine SinglePair.cached b1280k7 ehb1280k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb1280k7 := memo originalhb1280k7 ehb1280k7 vhb1280k7
private noncomputable abbrev originalub1280k7 := coarsen hb1280k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub1280k7 : Cache (originalub1280k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub1280k7 : Cache (originalub1280k7.data) := by
  refine SinglePair.cached hb1280k7 eub1280k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub1280k7 := memo originalub1280k7 eub1280k7 vub1280k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb1408k7 : Cache ((collect FineGeometry.Nine.source 7 1408).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb1408k7 : valid FineGeometry.Nine.source 7 1408 eb1408k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1408k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 1408)) eb1408k7.val (endValue FineGeometry.Nine.source 7 1408)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=1408) (by decide) FineGeometry.Nine.source eb1408k7 singleInputb1408k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1408k7 := input (q:=9) (k:=7) (t:=1408) (by decide) FineGeometry.Nine.source eb1408k7 vb1408k7 singleInputb1408k7
private noncomputable abbrev originalhb1408k7 := coarsen b1408k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb1408k7 : Cache (originalhb1408k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb1408k7 : Cache (originalhb1408k7.data) := by
  refine SinglePair.cached b1408k7 ehb1408k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb1408k7 := memo originalhb1408k7 ehb1408k7 vhb1408k7
private noncomputable abbrev originalub1408k7 := coarsen hb1408k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub1408k7 : Cache (originalub1408k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub1408k7 : Cache (originalub1408k7.data) := by
  refine SinglePair.cached hb1408k7 eub1408k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub1408k7 := memo originalub1408k7 eub1408k7 vub1408k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb1536k7 : Cache ((collect FineGeometry.Nine.source 7 1536).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb1536k7 : valid FineGeometry.Nine.source 7 1536 eb1536k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1536k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 1536)) eb1536k7.val (endValue FineGeometry.Nine.source 7 1536)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=1536) (by decide) FineGeometry.Nine.source eb1536k7 singleInputb1536k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1536k7 := input (q:=9) (k:=7) (t:=1536) (by decide) FineGeometry.Nine.source eb1536k7 vb1536k7 singleInputb1536k7
private noncomputable abbrev originalhb1536k7 := coarsen b1536k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb1536k7 : Cache (originalhb1536k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb1536k7 : Cache (originalhb1536k7.data) := by
  refine SinglePair.cached b1536k7 ehb1536k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb1536k7 := memo originalhb1536k7 ehb1536k7 vhb1536k7
private noncomputable abbrev originalub1536k7 := coarsen hb1536k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub1536k7 : Cache (originalub1536k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub1536k7 : Cache (originalub1536k7.data) := by
  refine SinglePair.cached hb1536k7 eub1536k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub1536k7 := memo originalub1536k7 eub1536k7 vub1536k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb1664k7 : Cache ((collect FineGeometry.Nine.source 7 1664).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb1664k7 : valid FineGeometry.Nine.source 7 1664 eb1664k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1664k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 1664)) eb1664k7.val (endValue FineGeometry.Nine.source 7 1664)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=1664) (by decide) FineGeometry.Nine.source eb1664k7 singleInputb1664k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1664k7 := input (q:=9) (k:=7) (t:=1664) (by decide) FineGeometry.Nine.source eb1664k7 vb1664k7 singleInputb1664k7
private noncomputable abbrev originalhb1664k7 := coarsen b1664k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb1664k7 : Cache (originalhb1664k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb1664k7 : Cache (originalhb1664k7.data) := by
  refine SinglePair.cached b1664k7 ehb1664k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb1664k7 := memo originalhb1664k7 ehb1664k7 vhb1664k7
private noncomputable abbrev originalub1664k7 := coarsen hb1664k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub1664k7 : Cache (originalub1664k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub1664k7 : Cache (originalub1664k7.data) := by
  refine SinglePair.cached hb1664k7 eub1664k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub1664k7 := memo originalub1664k7 eub1664k7 vub1664k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb1792k7 : Cache ((collect FineGeometry.Nine.source 7 1792).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb1792k7 : valid FineGeometry.Nine.source 7 1792 eb1792k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1792k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 1792)) eb1792k7.val (endValue FineGeometry.Nine.source 7 1792)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=1792) (by decide) FineGeometry.Nine.source eb1792k7 singleInputb1792k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1792k7 := input (q:=9) (k:=7) (t:=1792) (by decide) FineGeometry.Nine.source eb1792k7 vb1792k7 singleInputb1792k7
private noncomputable abbrev originalhb1792k7 := coarsen b1792k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb1792k7 : Cache (originalhb1792k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb1792k7 : Cache (originalhb1792k7.data) := by
  refine SinglePair.cached b1792k7 ehb1792k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb1792k7 := memo originalhb1792k7 ehb1792k7 vhb1792k7
private noncomputable abbrev originalub1792k7 := coarsen hb1792k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub1792k7 : Cache (originalub1792k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub1792k7 : Cache (originalub1792k7.data) := by
  refine SinglePair.cached hb1792k7 eub1792k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub1792k7 := memo originalub1792k7 eub1792k7 vub1792k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb1920k7 : Cache ((collect FineGeometry.Nine.source 7 1920).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb1920k7 : valid FineGeometry.Nine.source 7 1920 eb1920k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1920k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 1920)) eb1920k7.val (endValue FineGeometry.Nine.source 7 1920)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=1920) (by decide) FineGeometry.Nine.source eb1920k7 singleInputb1920k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1920k7 := input (q:=9) (k:=7) (t:=1920) (by decide) FineGeometry.Nine.source eb1920k7 vb1920k7 singleInputb1920k7
private noncomputable abbrev originalhb1920k7 := coarsen b1920k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb1920k7 : Cache (originalhb1920k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb1920k7 : Cache (originalhb1920k7.data) := by
  refine SinglePair.cached b1920k7 ehb1920k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb1920k7 := memo originalhb1920k7 ehb1920k7 vhb1920k7
private noncomputable abbrev originalub1920k7 := coarsen hb1920k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub1920k7 : Cache (originalub1920k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub1920k7 : Cache (originalub1920k7.data) := by
  refine SinglePair.cached hb1920k7 eub1920k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub1920k7 := memo originalub1920k7 eub1920k7 vub1920k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb2048k7 : Cache ((collect FineGeometry.Nine.source 7 2048).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb2048k7 : valid FineGeometry.Nine.source 7 2048 eb2048k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2048k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 2048)) eb2048k7.val (endValue FineGeometry.Nine.source 7 2048)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=2048) (by decide) FineGeometry.Nine.source eb2048k7 singleInputb2048k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2048k7 := input (q:=9) (k:=7) (t:=2048) (by decide) FineGeometry.Nine.source eb2048k7 vb2048k7 singleInputb2048k7
private noncomputable abbrev originalhb2048k7 := coarsen b2048k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb2048k7 : Cache (originalhb2048k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb2048k7 : Cache (originalhb2048k7.data) := by
  refine SinglePair.cached b2048k7 ehb2048k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb2048k7 := memo originalhb2048k7 ehb2048k7 vhb2048k7
private noncomputable abbrev originalub2048k7 := coarsen hb2048k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub2048k7 : Cache (originalub2048k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub2048k7 : Cache (originalub2048k7.data) := by
  refine SinglePair.cached hb2048k7 eub2048k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub2048k7 := memo originalub2048k7 eub2048k7 vub2048k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb2176k7 : Cache ((collect FineGeometry.Nine.source 7 2176).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb2176k7 : valid FineGeometry.Nine.source 7 2176 eb2176k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2176k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 2176)) eb2176k7.val (endValue FineGeometry.Nine.source 7 2176)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=2176) (by decide) FineGeometry.Nine.source eb2176k7 singleInputb2176k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2176k7 := input (q:=9) (k:=7) (t:=2176) (by decide) FineGeometry.Nine.source eb2176k7 vb2176k7 singleInputb2176k7
private noncomputable abbrev originalhb2176k7 := coarsen b2176k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb2176k7 : Cache (originalhb2176k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb2176k7 : Cache (originalhb2176k7.data) := by
  refine SinglePair.cached b2176k7 ehb2176k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb2176k7 := memo originalhb2176k7 ehb2176k7 vhb2176k7
private noncomputable abbrev originalub2176k7 := coarsen hb2176k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub2176k7 : Cache (originalub2176k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub2176k7 : Cache (originalub2176k7.data) := by
  refine SinglePair.cached hb2176k7 eub2176k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub2176k7 := memo originalub2176k7 eub2176k7 vub2176k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb2304k7 : Cache ((collect FineGeometry.Nine.source 7 2304).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb2304k7 : valid FineGeometry.Nine.source 7 2304 eb2304k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2304k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 2304)) eb2304k7.val (endValue FineGeometry.Nine.source 7 2304)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=2304) (by decide) FineGeometry.Nine.source eb2304k7 singleInputb2304k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2304k7 := input (q:=9) (k:=7) (t:=2304) (by decide) FineGeometry.Nine.source eb2304k7 vb2304k7 singleInputb2304k7
private noncomputable abbrev originalhb2304k7 := coarsen b2304k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb2304k7 : Cache (originalhb2304k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb2304k7 : Cache (originalhb2304k7.data) := by
  refine SinglePair.cached b2304k7 ehb2304k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb2304k7 := memo originalhb2304k7 ehb2304k7 vhb2304k7
private noncomputable abbrev originalub2304k7 := coarsen hb2304k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub2304k7 : Cache (originalub2304k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub2304k7 : Cache (originalub2304k7.data) := by
  refine SinglePair.cached hb2304k7 eub2304k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub2304k7 := memo originalub2304k7 eub2304k7 vub2304k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb2432k7 : Cache ((collect FineGeometry.Nine.source 7 2432).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb2432k7 : valid FineGeometry.Nine.source 7 2432 eb2432k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2432k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 2432)) eb2432k7.val (endValue FineGeometry.Nine.source 7 2432)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=2432) (by decide) FineGeometry.Nine.source eb2432k7 singleInputb2432k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2432k7 := input (q:=9) (k:=7) (t:=2432) (by decide) FineGeometry.Nine.source eb2432k7 vb2432k7 singleInputb2432k7
private noncomputable abbrev originalhb2432k7 := coarsen b2432k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb2432k7 : Cache (originalhb2432k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb2432k7 : Cache (originalhb2432k7.data) := by
  refine SinglePair.cached b2432k7 ehb2432k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb2432k7 := memo originalhb2432k7 ehb2432k7 vhb2432k7
private noncomputable abbrev originalub2432k7 := coarsen hb2432k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub2432k7 : Cache (originalub2432k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub2432k7 : Cache (originalub2432k7.data) := by
  refine SinglePair.cached hb2432k7 eub2432k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub2432k7 := memo originalub2432k7 eub2432k7 vub2432k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb2560k7 : Cache ((collect FineGeometry.Nine.source 7 2560).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb2560k7 : valid FineGeometry.Nine.source 7 2560 eb2560k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2560k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 2560)) eb2560k7.val (endValue FineGeometry.Nine.source 7 2560)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=2560) (by decide) FineGeometry.Nine.source eb2560k7 singleInputb2560k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2560k7 := input (q:=9) (k:=7) (t:=2560) (by decide) FineGeometry.Nine.source eb2560k7 vb2560k7 singleInputb2560k7
private noncomputable abbrev originalhb2560k7 := coarsen b2560k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb2560k7 : Cache (originalhb2560k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb2560k7 : Cache (originalhb2560k7.data) := by
  refine SinglePair.cached b2560k7 ehb2560k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb2560k7 := memo originalhb2560k7 ehb2560k7 vhb2560k7
private noncomputable abbrev originalub2560k7 := coarsen hb2560k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub2560k7 : Cache (originalub2560k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub2560k7 : Cache (originalub2560k7.data) := by
  refine SinglePair.cached hb2560k7 eub2560k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub2560k7 := memo originalub2560k7 eub2560k7 vub2560k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb2688k7 : Cache ((collect FineGeometry.Nine.source 7 2688).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb2688k7 : valid FineGeometry.Nine.source 7 2688 eb2688k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2688k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 2688)) eb2688k7.val (endValue FineGeometry.Nine.source 7 2688)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=2688) (by decide) FineGeometry.Nine.source eb2688k7 singleInputb2688k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2688k7 := input (q:=9) (k:=7) (t:=2688) (by decide) FineGeometry.Nine.source eb2688k7 vb2688k7 singleInputb2688k7
private noncomputable abbrev originalhb2688k7 := coarsen b2688k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb2688k7 : Cache (originalhb2688k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb2688k7 : Cache (originalhb2688k7.data) := by
  refine SinglePair.cached b2688k7 ehb2688k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb2688k7 := memo originalhb2688k7 ehb2688k7 vhb2688k7
private noncomputable abbrev originalub2688k7 := coarsen hb2688k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub2688k7 : Cache (originalub2688k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub2688k7 : Cache (originalub2688k7.data) := by
  refine SinglePair.cached hb2688k7 eub2688k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub2688k7 := memo originalub2688k7 eub2688k7 vub2688k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb2816k7 : Cache ((collect FineGeometry.Nine.source 7 2816).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb2816k7 : valid FineGeometry.Nine.source 7 2816 eb2816k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2816k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 2816)) eb2816k7.val (endValue FineGeometry.Nine.source 7 2816)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=2816) (by decide) FineGeometry.Nine.source eb2816k7 singleInputb2816k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2816k7 := input (q:=9) (k:=7) (t:=2816) (by decide) FineGeometry.Nine.source eb2816k7 vb2816k7 singleInputb2816k7
private noncomputable abbrev originalhb2816k7 := coarsen b2816k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb2816k7 : Cache (originalhb2816k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb2816k7 : Cache (originalhb2816k7.data) := by
  refine SinglePair.cached b2816k7 ehb2816k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb2816k7 := memo originalhb2816k7 ehb2816k7 vhb2816k7
private noncomputable abbrev originalub2816k7 := coarsen hb2816k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub2816k7 : Cache (originalub2816k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub2816k7 : Cache (originalub2816k7.data) := by
  refine SinglePair.cached hb2816k7 eub2816k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub2816k7 := memo originalub2816k7 eub2816k7 vub2816k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb2944k7 : Cache ((collect FineGeometry.Nine.source 7 2944).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb2944k7 : valid FineGeometry.Nine.source 7 2944 eb2944k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2944k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 2944)) eb2944k7.val (endValue FineGeometry.Nine.source 7 2944)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=2944) (by decide) FineGeometry.Nine.source eb2944k7 singleInputb2944k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2944k7 := input (q:=9) (k:=7) (t:=2944) (by decide) FineGeometry.Nine.source eb2944k7 vb2944k7 singleInputb2944k7
private noncomputable abbrev originalhb2944k7 := coarsen b2944k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb2944k7 : Cache (originalhb2944k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb2944k7 : Cache (originalhb2944k7.data) := by
  refine SinglePair.cached b2944k7 ehb2944k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb2944k7 := memo originalhb2944k7 ehb2944k7 vhb2944k7
private noncomputable abbrev originalub2944k7 := coarsen hb2944k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub2944k7 : Cache (originalub2944k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub2944k7 : Cache (originalub2944k7.data) := by
  refine SinglePair.cached hb2944k7 eub2944k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub2944k7 := memo originalub2944k7 eub2944k7 vub2944k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb3072k7 : Cache ((collect FineGeometry.Nine.source 7 3072).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb3072k7 : valid FineGeometry.Nine.source 7 3072 eb3072k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3072k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 3072)) eb3072k7.val (endValue FineGeometry.Nine.source 7 3072)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=3072) (by decide) FineGeometry.Nine.source eb3072k7 singleInputb3072k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3072k7 := input (q:=9) (k:=7) (t:=3072) (by decide) FineGeometry.Nine.source eb3072k7 vb3072k7 singleInputb3072k7
private noncomputable abbrev originalhb3072k7 := coarsen b3072k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb3072k7 : Cache (originalhb3072k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb3072k7 : Cache (originalhb3072k7.data) := by
  refine SinglePair.cached b3072k7 ehb3072k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb3072k7 := memo originalhb3072k7 ehb3072k7 vhb3072k7
private noncomputable abbrev originalub3072k7 := coarsen hb3072k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub3072k7 : Cache (originalub3072k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub3072k7 : Cache (originalub3072k7.data) := by
  refine SinglePair.cached hb3072k7 eub3072k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub3072k7 := memo originalub3072k7 eub3072k7 vub3072k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb3200k7 : Cache ((collect FineGeometry.Nine.source 7 3200).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb3200k7 : valid FineGeometry.Nine.source 7 3200 eb3200k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3200k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 3200)) eb3200k7.val (endValue FineGeometry.Nine.source 7 3200)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=3200) (by decide) FineGeometry.Nine.source eb3200k7 singleInputb3200k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3200k7 := input (q:=9) (k:=7) (t:=3200) (by decide) FineGeometry.Nine.source eb3200k7 vb3200k7 singleInputb3200k7
private noncomputable abbrev originalhb3200k7 := coarsen b3200k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb3200k7 : Cache (originalhb3200k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb3200k7 : Cache (originalhb3200k7.data) := by
  refine SinglePair.cached b3200k7 ehb3200k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb3200k7 := memo originalhb3200k7 ehb3200k7 vhb3200k7
private noncomputable abbrev originalub3200k7 := coarsen hb3200k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub3200k7 : Cache (originalub3200k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub3200k7 : Cache (originalub3200k7.data) := by
  refine SinglePair.cached hb3200k7 eub3200k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub3200k7 := memo originalub3200k7 eub3200k7 vub3200k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb3328k7 : Cache ((collect FineGeometry.Nine.source 7 3328).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb3328k7 : valid FineGeometry.Nine.source 7 3328 eb3328k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3328k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 3328)) eb3328k7.val (endValue FineGeometry.Nine.source 7 3328)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=3328) (by decide) FineGeometry.Nine.source eb3328k7 singleInputb3328k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3328k7 := input (q:=9) (k:=7) (t:=3328) (by decide) FineGeometry.Nine.source eb3328k7 vb3328k7 singleInputb3328k7
private noncomputable abbrev originalhb3328k7 := coarsen b3328k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb3328k7 : Cache (originalhb3328k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb3328k7 : Cache (originalhb3328k7.data) := by
  refine SinglePair.cached b3328k7 ehb3328k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb3328k7 := memo originalhb3328k7 ehb3328k7 vhb3328k7
private noncomputable abbrev originalub3328k7 := coarsen hb3328k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub3328k7 : Cache (originalub3328k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub3328k7 : Cache (originalub3328k7.data) := by
  refine SinglePair.cached hb3328k7 eub3328k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub3328k7 := memo originalub3328k7 eub3328k7 vub3328k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb3456k7 : Cache ((collect FineGeometry.Nine.source 7 3456).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb3456k7 : valid FineGeometry.Nine.source 7 3456 eb3456k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3456k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 3456)) eb3456k7.val (endValue FineGeometry.Nine.source 7 3456)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=3456) (by decide) FineGeometry.Nine.source eb3456k7 singleInputb3456k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3456k7 := input (q:=9) (k:=7) (t:=3456) (by decide) FineGeometry.Nine.source eb3456k7 vb3456k7 singleInputb3456k7
private noncomputable abbrev originalhb3456k7 := coarsen b3456k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb3456k7 : Cache (originalhb3456k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb3456k7 : Cache (originalhb3456k7.data) := by
  refine SinglePair.cached b3456k7 ehb3456k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb3456k7 := memo originalhb3456k7 ehb3456k7 vhb3456k7
private noncomputable abbrev originalub3456k7 := coarsen hb3456k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub3456k7 : Cache (originalub3456k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub3456k7 : Cache (originalub3456k7.data) := by
  refine SinglePair.cached hb3456k7 eub3456k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub3456k7 := memo originalub3456k7 eub3456k7 vub3456k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb3584k7 : Cache ((collect FineGeometry.Nine.source 7 3584).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb3584k7 : valid FineGeometry.Nine.source 7 3584 eb3584k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3584k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 3584)) eb3584k7.val (endValue FineGeometry.Nine.source 7 3584)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=3584) (by decide) FineGeometry.Nine.source eb3584k7 singleInputb3584k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3584k7 := input (q:=9) (k:=7) (t:=3584) (by decide) FineGeometry.Nine.source eb3584k7 vb3584k7 singleInputb3584k7
private noncomputable abbrev originalhb3584k7 := coarsen b3584k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb3584k7 : Cache (originalhb3584k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb3584k7 : Cache (originalhb3584k7.data) := by
  refine SinglePair.cached b3584k7 ehb3584k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb3584k7 := memo originalhb3584k7 ehb3584k7 vhb3584k7
private noncomputable abbrev originalub3584k7 := coarsen hb3584k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub3584k7 : Cache (originalub3584k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub3584k7 : Cache (originalub3584k7.data) := by
  refine SinglePair.cached hb3584k7 eub3584k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub3584k7 := memo originalub3584k7 eub3584k7 vub3584k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb3712k7 : Cache ((collect FineGeometry.Nine.source 7 3712).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb3712k7 : valid FineGeometry.Nine.source 7 3712 eb3712k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3712k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 3712)) eb3712k7.val (endValue FineGeometry.Nine.source 7 3712)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=3712) (by decide) FineGeometry.Nine.source eb3712k7 singleInputb3712k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3712k7 := input (q:=9) (k:=7) (t:=3712) (by decide) FineGeometry.Nine.source eb3712k7 vb3712k7 singleInputb3712k7
private noncomputable abbrev originalhb3712k7 := coarsen b3712k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb3712k7 : Cache (originalhb3712k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb3712k7 : Cache (originalhb3712k7.data) := by
  refine SinglePair.cached b3712k7 ehb3712k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb3712k7 := memo originalhb3712k7 ehb3712k7 vhb3712k7
private noncomputable abbrev originalub3712k7 := coarsen hb3712k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub3712k7 : Cache (originalub3712k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub3712k7 : Cache (originalub3712k7.data) := by
  refine SinglePair.cached hb3712k7 eub3712k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub3712k7 := memo originalub3712k7 eub3712k7 vub3712k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb3840k7 : Cache ((collect FineGeometry.Nine.source 7 3840).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb3840k7 : valid FineGeometry.Nine.source 7 3840 eb3840k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3840k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 3840)) eb3840k7.val (endValue FineGeometry.Nine.source 7 3840)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=3840) (by decide) FineGeometry.Nine.source eb3840k7 singleInputb3840k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3840k7 := input (q:=9) (k:=7) (t:=3840) (by decide) FineGeometry.Nine.source eb3840k7 vb3840k7 singleInputb3840k7
private noncomputable abbrev originalhb3840k7 := coarsen b3840k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb3840k7 : Cache (originalhb3840k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb3840k7 : Cache (originalhb3840k7.data) := by
  refine SinglePair.cached b3840k7 ehb3840k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb3840k7 := memo originalhb3840k7 ehb3840k7 vhb3840k7
private noncomputable abbrev originalub3840k7 := coarsen hb3840k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub3840k7 : Cache (originalub3840k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub3840k7 : Cache (originalub3840k7.data) := by
  refine SinglePair.cached hb3840k7 eub3840k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub3840k7 := memo originalub3840k7 eub3840k7 vub3840k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb3968k7 : Cache ((collect FineGeometry.Nine.source 7 3968).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb3968k7 : valid FineGeometry.Nine.source 7 3968 eb3968k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3968k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 3968)) eb3968k7.val (endValue FineGeometry.Nine.source 7 3968)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=3968) (by decide) FineGeometry.Nine.source eb3968k7 singleInputb3968k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3968k7 := input (q:=9) (k:=7) (t:=3968) (by decide) FineGeometry.Nine.source eb3968k7 vb3968k7 singleInputb3968k7
private noncomputable abbrev originalhb3968k7 := coarsen b3968k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb3968k7 : Cache (originalhb3968k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb3968k7 : Cache (originalhb3968k7.data) := by
  refine SinglePair.cached b3968k7 ehb3968k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb3968k7 := memo originalhb3968k7 ehb3968k7 vhb3968k7
private noncomputable abbrev originalub3968k7 := coarsen hb3968k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub3968k7 : Cache (originalub3968k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub3968k7 : Cache (originalub3968k7.data) := by
  refine SinglePair.cached hb3968k7 eub3968k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub3968k7 := memo originalub3968k7 eub3968k7 vub3968k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb4096k7 : Cache ((collect FineGeometry.Nine.source 7 4096).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb4096k7 : valid FineGeometry.Nine.source 7 4096 eb4096k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4096k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 4096)) eb4096k7.val (endValue FineGeometry.Nine.source 7 4096)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=4096) (by decide) FineGeometry.Nine.source eb4096k7 singleInputb4096k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4096k7 := input (q:=9) (k:=7) (t:=4096) (by decide) FineGeometry.Nine.source eb4096k7 vb4096k7 singleInputb4096k7
private noncomputable abbrev originalhb4096k7 := coarsen b4096k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb4096k7 : Cache (originalhb4096k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb4096k7 : Cache (originalhb4096k7.data) := by
  refine SinglePair.cached b4096k7 ehb4096k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb4096k7 := memo originalhb4096k7 ehb4096k7 vhb4096k7
private noncomputable abbrev originalub4096k7 := coarsen hb4096k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub4096k7 : Cache (originalub4096k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub4096k7 : Cache (originalub4096k7.data) := by
  refine SinglePair.cached hb4096k7 eub4096k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub4096k7 := memo originalub4096k7 eub4096k7 vub4096k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb4224k7 : Cache ((collect FineGeometry.Nine.source 7 4224).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb4224k7 : valid FineGeometry.Nine.source 7 4224 eb4224k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4224k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 4224)) eb4224k7.val (endValue FineGeometry.Nine.source 7 4224)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=4224) (by decide) FineGeometry.Nine.source eb4224k7 singleInputb4224k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4224k7 := input (q:=9) (k:=7) (t:=4224) (by decide) FineGeometry.Nine.source eb4224k7 vb4224k7 singleInputb4224k7
private noncomputable abbrev originalhb4224k7 := coarsen b4224k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb4224k7 : Cache (originalhb4224k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb4224k7 : Cache (originalhb4224k7.data) := by
  refine SinglePair.cached b4224k7 ehb4224k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb4224k7 := memo originalhb4224k7 ehb4224k7 vhb4224k7
private noncomputable abbrev originalub4224k7 := coarsen hb4224k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub4224k7 : Cache (originalub4224k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub4224k7 : Cache (originalub4224k7.data) := by
  refine SinglePair.cached hb4224k7 eub4224k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub4224k7 := memo originalub4224k7 eub4224k7 vub4224k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb4352k7 : Cache ((collect FineGeometry.Nine.source 7 4352).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb4352k7 : valid FineGeometry.Nine.source 7 4352 eb4352k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4352k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 4352)) eb4352k7.val (endValue FineGeometry.Nine.source 7 4352)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=4352) (by decide) FineGeometry.Nine.source eb4352k7 singleInputb4352k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4352k7 := input (q:=9) (k:=7) (t:=4352) (by decide) FineGeometry.Nine.source eb4352k7 vb4352k7 singleInputb4352k7
private noncomputable abbrev originalhb4352k7 := coarsen b4352k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb4352k7 : Cache (originalhb4352k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb4352k7 : Cache (originalhb4352k7.data) := by
  refine SinglePair.cached b4352k7 ehb4352k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb4352k7 := memo originalhb4352k7 ehb4352k7 vhb4352k7
private noncomputable abbrev originalub4352k7 := coarsen hb4352k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub4352k7 : Cache (originalub4352k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub4352k7 : Cache (originalub4352k7.data) := by
  refine SinglePair.cached hb4352k7 eub4352k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub4352k7 := memo originalub4352k7 eub4352k7 vub4352k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb4480k7 : Cache ((collect FineGeometry.Nine.source 7 4480).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb4480k7 : valid FineGeometry.Nine.source 7 4480 eb4480k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4480k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 4480)) eb4480k7.val (endValue FineGeometry.Nine.source 7 4480)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=4480) (by decide) FineGeometry.Nine.source eb4480k7 singleInputb4480k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4480k7 := input (q:=9) (k:=7) (t:=4480) (by decide) FineGeometry.Nine.source eb4480k7 vb4480k7 singleInputb4480k7
private noncomputable abbrev originalhb4480k7 := coarsen b4480k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb4480k7 : Cache (originalhb4480k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb4480k7 : Cache (originalhb4480k7.data) := by
  refine SinglePair.cached b4480k7 ehb4480k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb4480k7 := memo originalhb4480k7 ehb4480k7 vhb4480k7
private noncomputable abbrev originalub4480k7 := coarsen hb4480k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub4480k7 : Cache (originalub4480k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub4480k7 : Cache (originalub4480k7.data) := by
  refine SinglePair.cached hb4480k7 eub4480k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub4480k7 := memo originalub4480k7 eub4480k7 vub4480k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb4608k7 : Cache ((collect FineGeometry.Nine.source 7 4608).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb4608k7 : valid FineGeometry.Nine.source 7 4608 eb4608k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4608k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 4608)) eb4608k7.val (endValue FineGeometry.Nine.source 7 4608)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=4608) (by decide) FineGeometry.Nine.source eb4608k7 singleInputb4608k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4608k7 := input (q:=9) (k:=7) (t:=4608) (by decide) FineGeometry.Nine.source eb4608k7 vb4608k7 singleInputb4608k7
private noncomputable abbrev originalhb4608k7 := coarsen b4608k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb4608k7 : Cache (originalhb4608k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb4608k7 : Cache (originalhb4608k7.data) := by
  refine SinglePair.cached b4608k7 ehb4608k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb4608k7 := memo originalhb4608k7 ehb4608k7 vhb4608k7
private noncomputable abbrev originalub4608k7 := coarsen hb4608k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub4608k7 : Cache (originalub4608k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub4608k7 : Cache (originalub4608k7.data) := by
  refine SinglePair.cached hb4608k7 eub4608k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub4608k7 := memo originalub4608k7 eub4608k7 vub4608k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb4736k7 : Cache ((collect FineGeometry.Nine.source 7 4736).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb4736k7 : valid FineGeometry.Nine.source 7 4736 eb4736k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4736k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 4736)) eb4736k7.val (endValue FineGeometry.Nine.source 7 4736)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=4736) (by decide) FineGeometry.Nine.source eb4736k7 singleInputb4736k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4736k7 := input (q:=9) (k:=7) (t:=4736) (by decide) FineGeometry.Nine.source eb4736k7 vb4736k7 singleInputb4736k7
private noncomputable abbrev originalhb4736k7 := coarsen b4736k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb4736k7 : Cache (originalhb4736k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb4736k7 : Cache (originalhb4736k7.data) := by
  refine SinglePair.cached b4736k7 ehb4736k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb4736k7 := memo originalhb4736k7 ehb4736k7 vhb4736k7
private noncomputable abbrev originalub4736k7 := coarsen hb4736k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub4736k7 : Cache (originalub4736k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub4736k7 : Cache (originalub4736k7.data) := by
  refine SinglePair.cached hb4736k7 eub4736k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub4736k7 := memo originalub4736k7 eub4736k7 vub4736k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb4864k7 : Cache ((collect FineGeometry.Nine.source 7 4864).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb4864k7 : valid FineGeometry.Nine.source 7 4864 eb4864k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4864k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 4864)) eb4864k7.val (endValue FineGeometry.Nine.source 7 4864)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=4864) (by decide) FineGeometry.Nine.source eb4864k7 singleInputb4864k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4864k7 := input (q:=9) (k:=7) (t:=4864) (by decide) FineGeometry.Nine.source eb4864k7 vb4864k7 singleInputb4864k7
private noncomputable abbrev originalhb4864k7 := coarsen b4864k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb4864k7 : Cache (originalhb4864k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb4864k7 : Cache (originalhb4864k7.data) := by
  refine SinglePair.cached b4864k7 ehb4864k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb4864k7 := memo originalhb4864k7 ehb4864k7 vhb4864k7
private noncomputable abbrev originalub4864k7 := coarsen hb4864k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub4864k7 : Cache (originalub4864k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub4864k7 : Cache (originalub4864k7.data) := by
  refine SinglePair.cached hb4864k7 eub4864k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub4864k7 := memo originalub4864k7 eub4864k7 vub4864k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb4992k7 : Cache ((collect FineGeometry.Nine.source 7 4992).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb4992k7 : valid FineGeometry.Nine.source 7 4992 eb4992k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4992k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 4992)) eb4992k7.val (endValue FineGeometry.Nine.source 7 4992)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=4992) (by decide) FineGeometry.Nine.source eb4992k7 singleInputb4992k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4992k7 := input (q:=9) (k:=7) (t:=4992) (by decide) FineGeometry.Nine.source eb4992k7 vb4992k7 singleInputb4992k7
private noncomputable abbrev originalhb4992k7 := coarsen b4992k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb4992k7 : Cache (originalhb4992k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb4992k7 : Cache (originalhb4992k7.data) := by
  refine SinglePair.cached b4992k7 ehb4992k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb4992k7 := memo originalhb4992k7 ehb4992k7 vhb4992k7
private noncomputable abbrev originalub4992k7 := coarsen hb4992k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub4992k7 : Cache (originalub4992k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub4992k7 : Cache (originalub4992k7.data) := by
  refine SinglePair.cached hb4992k7 eub4992k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub4992k7 := memo originalub4992k7 eub4992k7 vub4992k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb5120k7 : Cache ((collect FineGeometry.Nine.source 7 5120).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb5120k7 : valid FineGeometry.Nine.source 7 5120 eb5120k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5120k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 5120)) eb5120k7.val (endValue FineGeometry.Nine.source 7 5120)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=5120) (by decide) FineGeometry.Nine.source eb5120k7 singleInputb5120k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5120k7 := input (q:=9) (k:=7) (t:=5120) (by decide) FineGeometry.Nine.source eb5120k7 vb5120k7 singleInputb5120k7
private noncomputable abbrev originalhb5120k7 := coarsen b5120k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb5120k7 : Cache (originalhb5120k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb5120k7 : Cache (originalhb5120k7.data) := by
  refine SinglePair.cached b5120k7 ehb5120k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb5120k7 := memo originalhb5120k7 ehb5120k7 vhb5120k7
private noncomputable abbrev originalub5120k7 := coarsen hb5120k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub5120k7 : Cache (originalub5120k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub5120k7 : Cache (originalub5120k7.data) := by
  refine SinglePair.cached hb5120k7 eub5120k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub5120k7 := memo originalub5120k7 eub5120k7 vub5120k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb5248k7 : Cache ((collect FineGeometry.Nine.source 7 5248).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb5248k7 : valid FineGeometry.Nine.source 7 5248 eb5248k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5248k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 5248)) eb5248k7.val (endValue FineGeometry.Nine.source 7 5248)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=5248) (by decide) FineGeometry.Nine.source eb5248k7 singleInputb5248k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5248k7 := input (q:=9) (k:=7) (t:=5248) (by decide) FineGeometry.Nine.source eb5248k7 vb5248k7 singleInputb5248k7
private noncomputable abbrev originalhb5248k7 := coarsen b5248k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb5248k7 : Cache (originalhb5248k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb5248k7 : Cache (originalhb5248k7.data) := by
  refine SinglePair.cached b5248k7 ehb5248k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb5248k7 := memo originalhb5248k7 ehb5248k7 vhb5248k7
private noncomputable abbrev originalub5248k7 := coarsen hb5248k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub5248k7 : Cache (originalub5248k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub5248k7 : Cache (originalub5248k7.data) := by
  refine SinglePair.cached hb5248k7 eub5248k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub5248k7 := memo originalub5248k7 eub5248k7 vub5248k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb5376k7 : Cache ((collect FineGeometry.Nine.source 7 5376).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb5376k7 : valid FineGeometry.Nine.source 7 5376 eb5376k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5376k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 5376)) eb5376k7.val (endValue FineGeometry.Nine.source 7 5376)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=5376) (by decide) FineGeometry.Nine.source eb5376k7 singleInputb5376k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5376k7 := input (q:=9) (k:=7) (t:=5376) (by decide) FineGeometry.Nine.source eb5376k7 vb5376k7 singleInputb5376k7
private noncomputable abbrev originalhb5376k7 := coarsen b5376k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb5376k7 : Cache (originalhb5376k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb5376k7 : Cache (originalhb5376k7.data) := by
  refine SinglePair.cached b5376k7 ehb5376k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb5376k7 := memo originalhb5376k7 ehb5376k7 vhb5376k7
private noncomputable abbrev originalub5376k7 := coarsen hb5376k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub5376k7 : Cache (originalub5376k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub5376k7 : Cache (originalub5376k7.data) := by
  refine SinglePair.cached hb5376k7 eub5376k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub5376k7 := memo originalub5376k7 eub5376k7 vub5376k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb5504k7 : Cache ((collect FineGeometry.Nine.source 7 5504).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb5504k7 : valid FineGeometry.Nine.source 7 5504 eb5504k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5504k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 5504)) eb5504k7.val (endValue FineGeometry.Nine.source 7 5504)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=5504) (by decide) FineGeometry.Nine.source eb5504k7 singleInputb5504k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5504k7 := input (q:=9) (k:=7) (t:=5504) (by decide) FineGeometry.Nine.source eb5504k7 vb5504k7 singleInputb5504k7
private noncomputable abbrev originalhb5504k7 := coarsen b5504k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb5504k7 : Cache (originalhb5504k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb5504k7 : Cache (originalhb5504k7.data) := by
  refine SinglePair.cached b5504k7 ehb5504k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb5504k7 := memo originalhb5504k7 ehb5504k7 vhb5504k7
private noncomputable abbrev originalub5504k7 := coarsen hb5504k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub5504k7 : Cache (originalub5504k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub5504k7 : Cache (originalub5504k7.data) := by
  refine SinglePair.cached hb5504k7 eub5504k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub5504k7 := memo originalub5504k7 eub5504k7 vub5504k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb5632k7 : Cache ((collect FineGeometry.Nine.source 7 5632).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb5632k7 : valid FineGeometry.Nine.source 7 5632 eb5632k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5632k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 5632)) eb5632k7.val (endValue FineGeometry.Nine.source 7 5632)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=5632) (by decide) FineGeometry.Nine.source eb5632k7 singleInputb5632k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5632k7 := input (q:=9) (k:=7) (t:=5632) (by decide) FineGeometry.Nine.source eb5632k7 vb5632k7 singleInputb5632k7
private noncomputable abbrev originalhb5632k7 := coarsen b5632k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb5632k7 : Cache (originalhb5632k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb5632k7 : Cache (originalhb5632k7.data) := by
  refine SinglePair.cached b5632k7 ehb5632k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb5632k7 := memo originalhb5632k7 ehb5632k7 vhb5632k7
private noncomputable abbrev originalub5632k7 := coarsen hb5632k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub5632k7 : Cache (originalub5632k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub5632k7 : Cache (originalub5632k7.data) := by
  refine SinglePair.cached hb5632k7 eub5632k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub5632k7 := memo originalub5632k7 eub5632k7 vub5632k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb5760k7 : Cache ((collect FineGeometry.Nine.source 7 5760).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb5760k7 : valid FineGeometry.Nine.source 7 5760 eb5760k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5760k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 5760)) eb5760k7.val (endValue FineGeometry.Nine.source 7 5760)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=5760) (by decide) FineGeometry.Nine.source eb5760k7 singleInputb5760k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5760k7 := input (q:=9) (k:=7) (t:=5760) (by decide) FineGeometry.Nine.source eb5760k7 vb5760k7 singleInputb5760k7
private noncomputable abbrev originalhb5760k7 := coarsen b5760k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb5760k7 : Cache (originalhb5760k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb5760k7 : Cache (originalhb5760k7.data) := by
  refine SinglePair.cached b5760k7 ehb5760k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb5760k7 := memo originalhb5760k7 ehb5760k7 vhb5760k7
private noncomputable abbrev originalub5760k7 := coarsen hb5760k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub5760k7 : Cache (originalub5760k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub5760k7 : Cache (originalub5760k7.data) := by
  refine SinglePair.cached hb5760k7 eub5760k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub5760k7 := memo originalub5760k7 eub5760k7 vub5760k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb5888k7 : Cache ((collect FineGeometry.Nine.source 7 5888).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb5888k7 : valid FineGeometry.Nine.source 7 5888 eb5888k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5888k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 5888)) eb5888k7.val (endValue FineGeometry.Nine.source 7 5888)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=5888) (by decide) FineGeometry.Nine.source eb5888k7 singleInputb5888k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5888k7 := input (q:=9) (k:=7) (t:=5888) (by decide) FineGeometry.Nine.source eb5888k7 vb5888k7 singleInputb5888k7
private noncomputable abbrev originalhb5888k7 := coarsen b5888k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb5888k7 : Cache (originalhb5888k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb5888k7 : Cache (originalhb5888k7.data) := by
  refine SinglePair.cached b5888k7 ehb5888k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb5888k7 := memo originalhb5888k7 ehb5888k7 vhb5888k7
private noncomputable abbrev originalub5888k7 := coarsen hb5888k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub5888k7 : Cache (originalub5888k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub5888k7 : Cache (originalub5888k7.data) := by
  refine SinglePair.cached hb5888k7 eub5888k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub5888k7 := memo originalub5888k7 eub5888k7 vub5888k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb6016k7 : Cache ((collect FineGeometry.Nine.source 7 6016).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb6016k7 : valid FineGeometry.Nine.source 7 6016 eb6016k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6016k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 6016)) eb6016k7.val (endValue FineGeometry.Nine.source 7 6016)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=6016) (by decide) FineGeometry.Nine.source eb6016k7 singleInputb6016k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6016k7 := input (q:=9) (k:=7) (t:=6016) (by decide) FineGeometry.Nine.source eb6016k7 vb6016k7 singleInputb6016k7
private noncomputable abbrev originalhb6016k7 := coarsen b6016k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb6016k7 : Cache (originalhb6016k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb6016k7 : Cache (originalhb6016k7.data) := by
  refine SinglePair.cached b6016k7 ehb6016k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb6016k7 := memo originalhb6016k7 ehb6016k7 vhb6016k7
private noncomputable abbrev originalub6016k7 := coarsen hb6016k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub6016k7 : Cache (originalub6016k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub6016k7 : Cache (originalub6016k7.data) := by
  refine SinglePair.cached hb6016k7 eub6016k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub6016k7 := memo originalub6016k7 eub6016k7 vub6016k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb6144k7 : Cache ((collect FineGeometry.Nine.source 7 6144).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb6144k7 : valid FineGeometry.Nine.source 7 6144 eb6144k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6144k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 6144)) eb6144k7.val (endValue FineGeometry.Nine.source 7 6144)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=6144) (by decide) FineGeometry.Nine.source eb6144k7 singleInputb6144k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6144k7 := input (q:=9) (k:=7) (t:=6144) (by decide) FineGeometry.Nine.source eb6144k7 vb6144k7 singleInputb6144k7
private noncomputable abbrev originalhb6144k7 := coarsen b6144k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb6144k7 : Cache (originalhb6144k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb6144k7 : Cache (originalhb6144k7.data) := by
  refine SinglePair.cached b6144k7 ehb6144k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb6144k7 := memo originalhb6144k7 ehb6144k7 vhb6144k7
private noncomputable abbrev originalub6144k7 := coarsen hb6144k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub6144k7 : Cache (originalub6144k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub6144k7 : Cache (originalub6144k7.data) := by
  refine SinglePair.cached hb6144k7 eub6144k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub6144k7 := memo originalub6144k7 eub6144k7 vub6144k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb6272k7 : Cache ((collect FineGeometry.Nine.source 7 6272).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb6272k7 : valid FineGeometry.Nine.source 7 6272 eb6272k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6272k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 6272)) eb6272k7.val (endValue FineGeometry.Nine.source 7 6272)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=6272) (by decide) FineGeometry.Nine.source eb6272k7 singleInputb6272k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6272k7 := input (q:=9) (k:=7) (t:=6272) (by decide) FineGeometry.Nine.source eb6272k7 vb6272k7 singleInputb6272k7
private noncomputable abbrev originalhb6272k7 := coarsen b6272k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb6272k7 : Cache (originalhb6272k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb6272k7 : Cache (originalhb6272k7.data) := by
  refine SinglePair.cached b6272k7 ehb6272k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb6272k7 := memo originalhb6272k7 ehb6272k7 vhb6272k7
private noncomputable abbrev originalub6272k7 := coarsen hb6272k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub6272k7 : Cache (originalub6272k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub6272k7 : Cache (originalub6272k7.data) := by
  refine SinglePair.cached hb6272k7 eub6272k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub6272k7 := memo originalub6272k7 eub6272k7 vub6272k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb6400k7 : Cache ((collect FineGeometry.Nine.source 7 6400).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb6400k7 : valid FineGeometry.Nine.source 7 6400 eb6400k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6400k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 6400)) eb6400k7.val (endValue FineGeometry.Nine.source 7 6400)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=6400) (by decide) FineGeometry.Nine.source eb6400k7 singleInputb6400k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6400k7 := input (q:=9) (k:=7) (t:=6400) (by decide) FineGeometry.Nine.source eb6400k7 vb6400k7 singleInputb6400k7
private noncomputable abbrev originalhb6400k7 := coarsen b6400k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb6400k7 : Cache (originalhb6400k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb6400k7 : Cache (originalhb6400k7.data) := by
  refine SinglePair.cached b6400k7 ehb6400k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb6400k7 := memo originalhb6400k7 ehb6400k7 vhb6400k7
private noncomputable abbrev originalub6400k7 := coarsen hb6400k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub6400k7 : Cache (originalub6400k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub6400k7 : Cache (originalub6400k7.data) := by
  refine SinglePair.cached hb6400k7 eub6400k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub6400k7 := memo originalub6400k7 eub6400k7 vub6400k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb6528k7 : Cache ((collect FineGeometry.Nine.source 7 6528).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb6528k7 : valid FineGeometry.Nine.source 7 6528 eb6528k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6528k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 6528)) eb6528k7.val (endValue FineGeometry.Nine.source 7 6528)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=6528) (by decide) FineGeometry.Nine.source eb6528k7 singleInputb6528k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6528k7 := input (q:=9) (k:=7) (t:=6528) (by decide) FineGeometry.Nine.source eb6528k7 vb6528k7 singleInputb6528k7
private noncomputable abbrev originalhb6528k7 := coarsen b6528k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb6528k7 : Cache (originalhb6528k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb6528k7 : Cache (originalhb6528k7.data) := by
  refine SinglePair.cached b6528k7 ehb6528k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb6528k7 := memo originalhb6528k7 ehb6528k7 vhb6528k7
private noncomputable abbrev originalub6528k7 := coarsen hb6528k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub6528k7 : Cache (originalub6528k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub6528k7 : Cache (originalub6528k7.data) := by
  refine SinglePair.cached hb6528k7 eub6528k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub6528k7 := memo originalub6528k7 eub6528k7 vub6528k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb6656k7 : Cache ((collect FineGeometry.Nine.source 7 6656).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb6656k7 : valid FineGeometry.Nine.source 7 6656 eb6656k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6656k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 6656)) eb6656k7.val (endValue FineGeometry.Nine.source 7 6656)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=6656) (by decide) FineGeometry.Nine.source eb6656k7 singleInputb6656k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6656k7 := input (q:=9) (k:=7) (t:=6656) (by decide) FineGeometry.Nine.source eb6656k7 vb6656k7 singleInputb6656k7
private noncomputable abbrev originalhb6656k7 := coarsen b6656k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb6656k7 : Cache (originalhb6656k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb6656k7 : Cache (originalhb6656k7.data) := by
  refine SinglePair.cached b6656k7 ehb6656k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb6656k7 := memo originalhb6656k7 ehb6656k7 vhb6656k7
private noncomputable abbrev originalub6656k7 := coarsen hb6656k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub6656k7 : Cache (originalub6656k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub6656k7 : Cache (originalub6656k7.data) := by
  refine SinglePair.cached hb6656k7 eub6656k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub6656k7 := memo originalub6656k7 eub6656k7 vub6656k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb6784k7 : Cache ((collect FineGeometry.Nine.source 7 6784).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb6784k7 : valid FineGeometry.Nine.source 7 6784 eb6784k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6784k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 6784)) eb6784k7.val (endValue FineGeometry.Nine.source 7 6784)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=6784) (by decide) FineGeometry.Nine.source eb6784k7 singleInputb6784k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6784k7 := input (q:=9) (k:=7) (t:=6784) (by decide) FineGeometry.Nine.source eb6784k7 vb6784k7 singleInputb6784k7
private noncomputable abbrev originalhb6784k7 := coarsen b6784k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb6784k7 : Cache (originalhb6784k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb6784k7 : Cache (originalhb6784k7.data) := by
  refine SinglePair.cached b6784k7 ehb6784k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb6784k7 := memo originalhb6784k7 ehb6784k7 vhb6784k7
private noncomputable abbrev originalub6784k7 := coarsen hb6784k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub6784k7 : Cache (originalub6784k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub6784k7 : Cache (originalub6784k7.data) := by
  refine SinglePair.cached hb6784k7 eub6784k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub6784k7 := memo originalub6784k7 eub6784k7 vub6784k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb6912k7 : Cache ((collect FineGeometry.Nine.source 7 6912).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb6912k7 : valid FineGeometry.Nine.source 7 6912 eb6912k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6912k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 6912)) eb6912k7.val (endValue FineGeometry.Nine.source 7 6912)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=6912) (by decide) FineGeometry.Nine.source eb6912k7 singleInputb6912k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6912k7 := input (q:=9) (k:=7) (t:=6912) (by decide) FineGeometry.Nine.source eb6912k7 vb6912k7 singleInputb6912k7
private noncomputable abbrev originalhb6912k7 := coarsen b6912k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb6912k7 : Cache (originalhb6912k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb6912k7 : Cache (originalhb6912k7.data) := by
  refine SinglePair.cached b6912k7 ehb6912k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb6912k7 := memo originalhb6912k7 ehb6912k7 vhb6912k7
private noncomputable abbrev originalub6912k7 := coarsen hb6912k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub6912k7 : Cache (originalub6912k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub6912k7 : Cache (originalub6912k7.data) := by
  refine SinglePair.cached hb6912k7 eub6912k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub6912k7 := memo originalub6912k7 eub6912k7 vub6912k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb7040k7 : Cache ((collect FineGeometry.Nine.source 7 7040).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb7040k7 : valid FineGeometry.Nine.source 7 7040 eb7040k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7040k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 7040)) eb7040k7.val (endValue FineGeometry.Nine.source 7 7040)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=7040) (by decide) FineGeometry.Nine.source eb7040k7 singleInputb7040k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7040k7 := input (q:=9) (k:=7) (t:=7040) (by decide) FineGeometry.Nine.source eb7040k7 vb7040k7 singleInputb7040k7
private noncomputable abbrev originalhb7040k7 := coarsen b7040k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb7040k7 : Cache (originalhb7040k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb7040k7 : Cache (originalhb7040k7.data) := by
  refine SinglePair.cached b7040k7 ehb7040k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb7040k7 := memo originalhb7040k7 ehb7040k7 vhb7040k7
private noncomputable abbrev originalub7040k7 := coarsen hb7040k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub7040k7 : Cache (originalub7040k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub7040k7 : Cache (originalub7040k7.data) := by
  refine SinglePair.cached hb7040k7 eub7040k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub7040k7 := memo originalub7040k7 eub7040k7 vub7040k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb7168k7 : Cache ((collect FineGeometry.Nine.source 7 7168).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb7168k7 : valid FineGeometry.Nine.source 7 7168 eb7168k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7168k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 7168)) eb7168k7.val (endValue FineGeometry.Nine.source 7 7168)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=7168) (by decide) FineGeometry.Nine.source eb7168k7 singleInputb7168k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7168k7 := input (q:=9) (k:=7) (t:=7168) (by decide) FineGeometry.Nine.source eb7168k7 vb7168k7 singleInputb7168k7
private noncomputable abbrev originalhb7168k7 := coarsen b7168k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb7168k7 : Cache (originalhb7168k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb7168k7 : Cache (originalhb7168k7.data) := by
  refine SinglePair.cached b7168k7 ehb7168k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb7168k7 := memo originalhb7168k7 ehb7168k7 vhb7168k7
private noncomputable abbrev originalub7168k7 := coarsen hb7168k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub7168k7 : Cache (originalub7168k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub7168k7 : Cache (originalub7168k7.data) := by
  refine SinglePair.cached hb7168k7 eub7168k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub7168k7 := memo originalub7168k7 eub7168k7 vub7168k7
end PrimePowerAP.CommonBands
