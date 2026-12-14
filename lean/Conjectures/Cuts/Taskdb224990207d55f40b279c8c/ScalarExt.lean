import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q9CalcA
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CommonScalar
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcB
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Parameters
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.GroupRings

namespace Even4AP.ScalarExt
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.PackedPower
open PrimePowerAP.ScalarLayers PrimePowerAP.HistBank PrimePowerAP.SharedScalar

def topMax : ℕ → ℕ
  | 9 => 15776596
  | 25 => 7889414
  | _ => 3944821

def extSpan (rq k : ℕ) : ℕ := topMax rq + 1 - k * Mesh.baseBin rq

def widthExt : ℕ → ℕ
  | 9 => 24
  | 25 => 25
  | _ => 26

theorem extSpan_le {rq a b : ℕ} (h : a ≤ b) : extSpan rq b ≤ extSpan rq a :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _

structure ExtScalar (rq k : ℕ) where
  data : ℕ
  correct : Exact 64 (extSpan rq k) (SP rq k) data
  fits : Fits (widthExt rq) (extSpan rq k) (SP rq k).coeff

structure Scalar20 (q k : ℕ) where
  data : ℕ
  correct : Exact 64 (Even4AP.span q k) (SP (Even4AP.refMod q) k) data
  fits : Fits (Even4AP.width q) (Even4AP.span q k) (SP (Even4AP.refMod q) k).coeff

private theorem sp1_eval_vanish {rq' : ℕ} (hrq' : PrimePowerAP.HistBank.Good rq') :
    ∀ j, PackedPower.baseLength rq' ≤ j → (SP rq' 1).coeff j = 0 := by
  intro j hj
  rw [scalar_eq_classes hrq', Polynomial.finsetSum_coeff]
  exact sum_eq_zero fun c hc => base_vanish hrq' (mem_range.mp hc) hj

private theorem sp1_eval_lt {rq' : ℕ} (hrq' : PrimePowerAP.HistBank.Good rq') :
    (SP rq' 1).eval (2 ^ 64) < (2 ^ 64) ^ (PackedPower.baseLength rq') := by
  have wide : ∀ j < PackedPower.baseLength rq', (SP rq' 1).coeff j < 2 ^ 64 := by
    intro j _
    have part := single_le_sum (fun t _ => Nat.zero_le ((SP rq' 1).coeff t)) (mem_range.mpr (Nat.lt_succ_self j))
    exact ((part.trans (sum_coeff_le _ _)).trans (base_total rq')).trans_lt (by decide)
  rw [eval_of_vanish _ _ _ (sp1_eval_vanish hrq')]
  exact word_bound _ _ _ (Nat.two_pow_pos _) wide

private noncomputable def lift1 (rq rq' : ℕ) (hrq' : PrimePowerAP.HistBank.Good rq')
    (hle1 : PackedPower.baseLength rq' ≤ PackedPower.span rq' 1)
    (hle2 : PackedPower.baseLength rq' ≤ extSpan rq 1)
    (hw : PackedPower.width rq' ≤ widthExt rq)
    (hsp : ∀ k, SP rq k = SP rq' k)
    (s : Scalar rq' 1) : ExtScalar rq 1 where
  data := s.data
  correct := by
    have hlt := sp1_eval_lt hrq'
    have hlt1 : (SP rq' 1).eval (2 ^ 64) < (2 ^ 64) ^ (PackedPower.span rq' 1) :=
      hlt.trans_le (Nat.pow_le_pow_right (by decide) hle1)
    have hlt2 : (SP rq' 1).eval (2 ^ 64) < (2 ^ 64) ^ (extSpan rq 1) :=
      hlt.trans_le (Nat.pow_le_pow_right (by decide) hle2)
    have hd : s.data = (SP rq' 1).eval (2 ^ 64) := s.correct.trans (Nat.mod_eq_of_lt hlt1)
    change s.data = Nat.mod ((SP rq 1).eval (2 ^ 64)) ((2 ^ 64) ^ (extSpan rq 1))
    rw [hsp 1, hd]
    exact (Nat.mod_eq_of_lt hlt2).symm
  fits i _ := by
    rw [hsp 1]
    by_cases hi : i < PackedPower.baseLength rq'
    · exact (s.fits i (hi.trans_le hle1)).trans_le (Nat.pow_le_pow_right (by decide) hw)
    · rw [sp1_eval_vanish hrq' i (by omega)]
      exact Nat.two_pow_pos _

private noncomputable def nextExt {rq k : ℕ}
    (hw : widthExt rq ≤ 26)
    (first : ExtScalar rq 1) (prev : ExtScalar rq k)
    (x : ℕ) (eqn : x = mulLow (32 * extSpan rq (k + 1)) (trim 64 (extSpan rq (k + 1)) prev.data) (trim 64 (extSpan rq (k + 1)) first.data))
    (ok : fitsTest (widthExt rq) (extSpan rq (k + 1)) x = true) : ExtScalar rq (k + 1) := by
  let n := extSpan rq (k + 1)
  have hp : trim 64 n prev.data ≡ (SP rq k).eval (2 ^ 64) [MOD (2 ^ 64) ^ n] :=
    smaller prev.correct (extSpan_le (Nat.le_succ k))
  have hb : trim 64 n first.data ≡ (SP rq 1).eval (2 ^ 64) [MOD (2 ^ 64) ^ n] :=
    smaller first.correct (extSpan_le (Nat.succ_le_succ (Nat.zero_le k)))
  have mul := hp.mul hb
  have exactV : Exact 64 n (SP rq (k + 1)) x := by
    have hmul : x = Nat.mod (trim 64 n prev.data * trim 64 n first.data) ((2 ^ 64) ^ n) := by
      rw [eqn, mulLow_eq, ← pow_mul, show 2 * (32 * n) = 64 * n by ring]
    unfold Exact
    rw [hmul, scalar_add rq k 1, Polynomial.eval_mul]
    exact mul
  have wide : Fits 64 n (SP rq (k + 1)).coeff := by
    intro i hi
    rw [scalar_add rq k 1]
    have h := product_coeff_le (SP rq k) (SP rq 1) (hi.trans_le (extSpan_le (Nat.le_succ k)))
      (fun j hj => (prev.fits j hj).le)
    exact (h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hw) (base_total rq))).trans_lt
      (by decide : 2 ^ 26 * (HistTile.bound + 1) < 2 ^ 64)
  rw [exact_pack exactV wide] at ok
  exact ⟨x, exactV, of_fits (hw.trans (by decide)) _ wide ok⟩

def nextValueExt (rq k first prev : ℕ) : ℕ :=
  let n := extSpan rq (k + 1)
  mulLow (32 * n) (trim 64 n prev) (trim 64 n first)

def checksExt (rq first : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | k, r + 1, prev =>
    ClassProduct.force (nextValueExt rq k first prev) fun v =>
      fitsTest (widthExt rq) (extSpan rq (k + 1)) v && checksExt rq first (k + 1) r v

theorem availableExt {rq : ℕ} (hw : widthExt rq ≤ 26) (first : ExtScalar rq 1) (r k : ℕ)
    (prev : ExtScalar rq k) (ok : checksExt rq first.data k r prev.data = true) :
    ∀ j ≤ r, Nonempty (ExtScalar rq (k + j)) := by
  induction r generalizing k with
  | zero =>
    intro j hj
    have e : j = 0 := by omega
    rw [e, Nat.add_zero]
    exact ⟨prev⟩
  | succ r ih =>
    rw [checksExt, ClassProduct.force_eq, Bool.and_eq_true_iff] at ok
    let v := nextValueExt rq k first.data prev.data
    let next : ExtScalar rq (k + 1) := nextExt hw first prev v rfl ok.1
    intro j hj
    cases j with
    | zero => exact ⟨prev⟩
    | succ j =>
      have cont : checksExt rq first.data (k + 1) r next.data = true := ok.2
      have ready := ih (k + 1) next cont j (by omega)
      simpa only [show k + 1 + j = k + (j + 1) by omega] using ready

noncomputable def atOrderExt {rq : ℕ} (hw : widthExt rq ≤ 26) (first : ExtScalar rq 1)
    (ok : checksExt rq first.data 1 6 first.data = true) (k : ℕ) (low : 1 ≤ k) (high : k ≤ 7) : ExtScalar rq k := by
  let x := Classical.choice (availableExt hw first 6 1 first ok (k - 1) (by omega))
  exact (show 1 + (k - 1) = k by omega) ▸ x

noncomputable def s1_9 : ExtScalar 9 1 :=
  lift1 9 9 (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) Q9Family.s1

noncomputable def s1_25 : ExtScalar 25 1 :=
  lift1 25 27 (by decide) (by decide) (by decide) (by decide) (fun k => (SharedScalar.polynomial k).symm) Q27Family.s1

noncomputable def s1_49 : ExtScalar 49 1 :=
  lift1 49 49 (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) Q49Family.s1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def guard9 : {_u : PUnit // checksExt 9 s1_9.data 1 6 s1_9.data = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def guard25 : {_u : PUnit // checksExt 25 s1_25.data 1 6 s1_25.data = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def guard49 : {_u : PUnit // checksExt 49 s1_49.data 1 6 s1_49.data = true} := ⟨(), by decide +kernel⟩

noncomputable def scalarExtOf (rq k : ℕ) (hrq : rq = 9 ∨ rq = 25 ∨ rq = 49) (h1 : 1 ≤ k) (h7 : k ≤ 7) :
    ExtScalar rq k :=
  match rq, hrq with
  | 9, _ => atOrderExt (by decide) s1_9 guard9.property k h1 h7
  | 25, _ => atOrderExt (by decide) s1_25 guard25.property k h1 h7
  | 49, _ => atOrderExt (by decide) s1_49 guard49.property k h1 h7

noncomputable def scalarOf20 {q : ℕ} (hm : Even4AP.Good20 q) (k : ℕ) (h1 : 1 ≤ k) (h7 : k ≤ 7) :
    Scalar20 q k := by
  have hrq : Even4AP.refMod q = 9 ∨ Even4AP.refMod q = 25 ∨ Even4AP.refMod q = 49 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hsp : Even4AP.span q k ≤ extSpan (Even4AP.refMod q) k := by
    have h1top : Even4AP.nodeBin q (Even4AP.cellCount q) + 1 ≤ topMax (Even4AP.refMod q) + 1 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h2base : Mesh.baseBin (Even4AP.refMod q) ≤ Even4AP.baseBin q := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (Nat.sub_le_sub_right h1top _).trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left k h2base) _)
  have hw : widthExt (Even4AP.refMod q) = Even4AP.width q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let s := scalarExtOf (Even4AP.refMod q) k hrq h1 h7
  let d := trim 64 (Even4AP.span q k) s.data
  have hmod : d ≡ (SP (Even4AP.refMod q) k).eval (2 ^ 64) [MOD (2 ^ 64) ^ (Even4AP.span q k)] :=
    smaller s.correct hsp
  have heq : Exact 64 (Even4AP.span q k) (SP (Even4AP.refMod q) k) d := by
    change d = Nat.mod ((SP (Even4AP.refMod q) k).eval (2 ^ 64)) ((2 ^ 64) ^ (Even4AP.span q k))
    have hlt : d < (2 ^ 64) ^ (Even4AP.span q k) := by
      dsimp only [d]; rw [trim_eq]; exact Nat.mod_lt _ (pow_pos (by decide) _)
    exact (Nat.mod_eq_of_lt hlt).symm.trans hmod
  exact ⟨d, heq, fun i hi => by rw [← hw]; exact s.fits i (hi.trans_le hsp)⟩

end Even4AP.ScalarExt

namespace Even4AP.ClassProductEven
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.PackedPower PrimePowerAP.ScalarLayers PrimePowerAP.ClassProduct
open Even4AP.GroupEven Even4AP.PackedPowerEven Even4AP.ScalarLayersEven Even4AP.ScalarExt

theorem lanes20 {q k c : ℕ} (hm : Even4AP.Good20 q) (rows : Rows20 q k) (scalar : Scalar20 q k)
    (hc : c < size q) : rows.data c = packed (Even4AP.width q) (Even4AP.span q k) (CP20 q k c).coeff :=
  exact_pack (rows.correct c hc) (fun i hi => (class_le_scalar20 hm hc k i).trans_lt (scalar.fits i hi))

end Even4AP.ClassProductEven

namespace Even4AP.NodeMomentsEven
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.HistTile PrimePowerAP.BinTransfer PrimePowerAP.MomentWords PrimePowerAP.NodeMoments PrimePowerAP.Mesh PrimePowerAP.AtomTuples
open Even4AP.GroupEven Even4AP.HistBankEven Even4AP.PackedPowerEven Even4AP.ScalarLayersEven Even4AP.ClassProductEven Even4AP.ScalarExt

def cut0_20 (q k : ℕ) (upper : Bool) := Even4AP.startBin q + 1 - (k * Even4AP.baseBin q + delta upper k)
def offset20 (q k : ℕ) (upper : Bool) := k * Even4AP.baseBin q + beta upper k

def momentWord20 {q k : ℕ} (rows : Rows20 q k) (c : ℕ) (upper : Bool) :=
  sampleWord (Even4AP.width q) (Even4AP.gridDepth q) (Even4AP.cellCount q) (cut0_20 q k upper) (offset20 q k upper) (rows.data c)

theorem dimensions20 {q k : ℕ} (hm : Even4AP.Good20 q) (hk : k ≤ 7) (upper : Bool) :
    24 ≤ Even4AP.width q ∧ Even4AP.width q ≤ 26 ∧ offset20 q k upper ≤ 2 ^ 25 ∧
    Even4AP.span q k ≤ 2 ^ 24 ∧ cut0_20 q k upper + 4 * Even4AP.cellCount q ≤ Even4AP.span q k ∧
    Even4AP.cellCount q ≤ 2 ^ (Even4AP.gridDepth q) ∧ k * Even4AP.baseBin q + k ≤ Even4AP.startBin q := by
  have hw1 : 24 ≤ Even4AP.width q ∧ Even4AP.width q ≤ 26 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hgd : Even4AP.cellCount q ≤ 2 ^ (Even4AP.gridDepth q) := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have htop : Even4AP.nodeBin q (Even4AP.cellCount q) + 1 ≤ 2 ^ 24 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hbase7 : 7 * Even4AP.baseBin q + 7 ≤ Even4AP.startBin q ∧ 7 * Even4AP.baseBin q + 7 ≤ 2 ^ 25 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hk_mul : k * Even4AP.baseBin q ≤ 7 * Even4AP.baseBin q := Nat.mul_le_mul_right _ hk
  have hb_le : beta upper k ≤ k := by cases upper <;> simp [beta]
  have hd_le : delta upper k ≤ k := by cases upper <;> simp [delta]
  refine ⟨hw1.1, hw1.2, ?_, ?_, ?_, hgd, by omega⟩
  · unfold offset20; omega
  · unfold Even4AP.span; omega
  · unfold cut0_20 Even4AP.span Even4AP.nodeBin; omega

private theorem shifted_sum20 {q k c : ℕ} (hm : Even4AP.Good20 q) (hc : c < size q) (n d : ℕ)
    (h : k * Even4AP.baseBin q ≤ n) :
    (∑ i ∈ range n, (i + d) * BinTransfer.count q bound (logBin (Even4AP.rate q)) k (res q c) i) =
      moment (k * Even4AP.baseBin q + d) (CP20 q k c).coeff (n - k * Even4AP.baseBin q) := by
  let b := k * Even4AP.baseBin q
  let g := fun i => BinTransfer.count q bound (logBin (Even4AP.rate q)) k (res q c) i
  have zero : (∑ i ∈ range b, (i + d) * g i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    change (i + d) * BinTransfer.count q bound (logBin (Even4AP.rate q)) k (res q c) i = 0
    rw [fine_zero20 hm (Finset.mem_range.mp hi), Nat.mul_zero]
  have split : n = b + (n - b) := by omega
  conv_lhs => rw [split, Finset.sum_range_add, zero, Nat.zero_add]
  unfold moment
  apply Finset.sum_congr rfl
  intro i _
  rw [fine_coeff20 hm hc i, Nat.add_comm i b]
  congr 1; omega

noncomputable def natRow20 (q k a j : ℕ) (upper : Bool) :=
  ∑ i ∈ range (j + 1 - delta upper k), (i + beta upper k) * BinTransfer.count q bound (logBin (Even4AP.rate q)) k a i

theorem row_spec20 {q k c : ℕ} (hm : Even4AP.Good20 q) (hk : k ≤ 7) (hc : c < size q)
    (i : ℕ) (upper : Bool) :
    moment (offset20 q k upper) (CP20 q k c).coeff (cut0_20 q k upper + 4 * i) =
      natRow20 q k (res q c) (Even4AP.nodeBin q i) upper := by
  obtain ⟨_, _, _, _, _, _, h⟩ := dimensions20 hm hk upper
  have sub : delta upper k ≤ k := by cases upper <;> simp [delta]
  have enough : k * Even4AP.baseBin q ≤ Even4AP.nodeBin q i + 1 - delta upper k := by
    unfold Even4AP.nodeBin; omega
  rw [natRow20, shifted_sum20 hm hc _ _ enough]
  have e : cut0_20 q k upper + 4 * i = Even4AP.nodeBin q i + 1 - delta upper k - k * Even4AP.baseBin q := by
    unfold cut0_20 Even4AP.nodeBin; omega
  rw [e]; rfl

theorem momentWord20_eq {q k c : ℕ} (hm : Even4AP.Good20 q) (hk : k ≤ 7) (hc : c < size q)
    (rows : Rows20 q k) (scalar : Scalar20 q k) (upper : Bool) :
    momentWord20 rows c upper = packed (4 * Even4AP.width q) (Even4AP.cellCount q + 1)
      (fun i => natRow20 q k (res q c) (Even4AP.nodeBin q i) upper) := by
  obtain ⟨fw, wf, ol, cap, lim, sz, _⟩ := dimensions20 hm hk upper
  have fit := fun i (hi : i < Even4AP.span q k) => (class_le_scalar20 hm hc k i).trans_lt (scalar.fits i hi)
  rw [momentWord20, lanes20 hm rows scalar hc, samples_eq fw wf ol lim cap sz _ fit]
  exact pack_congr _ _ fun i _ => row_spec20 hm hk hc i upper

theorem natRow20_bound {q k c i : ℕ} (hm : Even4AP.Good20 q) (hk : k ≤ 7) (hc : c < size q)
    (hi : i ≤ Even4AP.cellCount q) (scalar : Scalar20 q k) (upper : Bool) :
    natRow20 q k (res q c) (Even4AP.nodeBin q i) upper ≤ rowCap := by
  obtain ⟨_, wf, ol, cap, lim, _, _⟩ := dimensions20 hm hk upper
  rw [← row_spec20 hm hk hc]
  exact moment_bound _ wf (fun j hj => (class_le_scalar20 hm hc k j).trans_lt (scalar.fits j hj))
    ol (by omega) cap

end Even4AP.NodeMomentsEven

namespace Even4AP.SignedRowsEven
open Finset PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.HistTile
open PrimePowerAP.HistBank PrimePowerAP.PackedPower PrimePowerAP.ClassProduct PrimePowerAP.ScalarLayers
open PrimePowerAP.Mesh PrimePowerAP.NodeMoments PrimePowerAP.SignedRows
open Even4AP.GroupEven Even4AP.HistBankEven Even4AP.PackedPowerEven Even4AP.ScalarLayersEven Even4AP.NodeMomentsEven Even4AP.ScalarExt

structure Family20 (q : ℕ) where
  rows : (m : Fin 7) → Rows20 q (m.val + 1)
  scalar : (m : Fin 7) → Scalar20 q (m.val + 1)

def aggregate20 {q : ℕ} (F : Family20 q) (c : ℕ) (upper minus : Bool) :=
  part minus (fun m => momentWord20 (F.rows m) c (upper.xor minus))

noncomputable def atNode20 (q a i : ℕ) (upper minus : Bool) :=
  part minus fun m => natRow20 q (m.val + 1) a (Even4AP.nodeBin q i) (upper.xor minus)

theorem aggregate20_eq {q c : ℕ} (hm : Even4AP.Good20 q) (hc : c < size q)
    (F : Family20 q) (upper minus : Bool) : aggregate20 F c upper minus =
    packed (4 * Even4AP.width q) (Even4AP.cellCount q + 1) (fun i => atNode20 q (res q c) i upper minus) := by
  have eqn (m : Fin 7) := momentWord20_eq hm (by omega : m.val + 1 ≤ 7) hc (F.rows m) (F.scalar m) (upper.xor minus)
  unfold aggregate20
  simp_rw [eqn]
  cases minus <;> simp only [part, ite_false, ite_true, Bool.false_eq_true, positive, negative, scale_pack, pack_add, atNode20]

theorem atNode20_le {q c i : ℕ} (hm : Even4AP.Good20 q) (hc : c < size q) (hi : i ≤ Even4AP.cellCount q)
    (F : Family20 q) (upper minus : Bool) : atNode20 q (res q c) i upper minus ≤ 1408 * rowCap := by
  have each (m : Fin 7) := natRow20_bound hm (by omega : m.val + 1 ≤ 7) hc hi (F.scalar m) (upper.xor minus)
  have a := each 0; have b := each 1; have c := each 2; have d := each 3
  have e := each 4; have f := each 5; have g := each 6
  cases minus
  · simp only [atNode20, part, Bool.false_eq_true, ite_false, positive]; omega
  · simp only [atNode20, part, ite_true, negative]; omega

private theorem expand20 (v : ℕ → Boxes.Box) :
    let b := Boxes.sum (Finset.range 7) (fun m => Boxes.times (ShortInt.coeff m) (v (m + 1)))
    b.lo = 840 * (v 1).lo + 280 * (v 3).lo + 168 * (v 5).lo + 120 * (v 7).lo -
      (420 * (v 2).hi + 210 * (v 4).hi + 140 * (v 6).hi) ∧
    b.hi = 840 * (v 1).hi + 280 * (v 3).hi + 168 * (v 5).hi + 120 * (v 7).hi -
      (420 * (v 2).lo + 210 * (v 4).lo + 140 * (v 6).lo) := by
  norm_num [Boxes.sum, Finset.sum_range_succ, ShortInt.coeff, Boxes.times]; constructor <;> ring

theorem signed20 {q : ℕ} (hm : Even4AP.Good20 q) (a i : ℕ) (u : Bool) :
    (atNode20 q a i u false : ℤ) - (atNode20 q a i u true : ℤ) =
    (if u then (ShortInt.shortBox (Even4AP.rate q) q bound a (Even4AP.nodeBin q i)).hi
      else (ShortInt.shortBox (Even4AP.rate q) q bound a (Even4AP.nodeBin q i)).lo) := by
  have big : 7 ≤ Even4AP.nodeBin q i := by
    have h : 7 ≤ Even4AP.startBin q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    unfold Even4AP.nodeBin; omega
  have low (m : Fin 7) : (natRow20 q (m.val + 1) a (Even4AP.nodeBin q i) false : ℤ) =
      (ShortInt.row (Even4AP.rate q) q bound (m.val + 1) a (Even4AP.nodeBin q i)).lo := by
    have eqn : (range (Even4AP.nodeBin q i + 1)).filter (fun j => j + (m.val + 1) ≤ Even4AP.nodeBin q i) =
        range (Even4AP.nodeBin q i + 1 - (m.val + 1)) := by
      ext j; simp only [mem_range, mem_filter]; omega
    simp only [natRow20, delta, beta, Bool.false_eq_true, ite_false, Nat.add_zero, ShortInt.row, eqn]
  have up (m : Fin 7) : (natRow20 q (m.val + 1) a (Even4AP.nodeBin q i) true : ℤ) =
      (ShortInt.row (Even4AP.rate q) q bound (m.val + 1) a (Even4AP.nodeBin q i)).hi := by
    simp only [natRow20, delta, beta, ite_true, Nat.sub_zero, ShortInt.row]
  have eqn := expand20 (ShortInt.row (Even4AP.rate q) q bound · a (Even4AP.nodeBin q i))
  cases u
  · simp only [atNode20, part, ite_false, ite_true, Bool.false_eq_true, positive, negative,
      Bool.xor_self, Bool.false_xor,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, low, up]
    exact eqn.1.symm
  · simp only [atNode20, part, ite_false, ite_true, Bool.false_eq_true, positive, negative,
      Bool.xor_self, Bool.xor_false,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, low, up]
    exact eqn.2.symm

end Even4AP.SignedRowsEven
