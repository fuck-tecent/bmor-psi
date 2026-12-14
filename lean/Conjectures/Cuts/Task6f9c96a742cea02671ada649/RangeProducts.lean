import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms23P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Mesh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeFirst
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeEstimates

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on @wanyank Packing and Mesh and the Astra project.
Codex, 2026-12-12. Modified to read arbitrary windows across separate pages. -/

namespace Astra.Law
open PrimePowerAP Finset PrimePowerAP.Packing PrimePowerAP.WordOps
open PrimePowerAP.LaneTools (mask_mod cut_eq)
theorem pat_func : pat = LaneTools.pattern := by
  funext w x d
  induction d with
  | zero => rfl
  | succ d ih => rw [pat,LaneTools.pattern,ih]

theorem pat_eq (w x d : ℕ) : pat w x d = WordOps.packed w (2^d) (fun _ => x) := by
  rw [pat_func,LaneTools.pattern_eq]

theorem compact_func (d w h x : ℕ) :
    Astra.compact d w h x = LaneTools.compact d w h x := by
  induction d generalizing w h x with
  | zero => rfl
  | succ d ih =>
    rw [Astra.compact,LaneTools.compact,ih,foldStep,pat_func]
    rfl

theorem compact_eq (d w h : ℕ) (wp : 0<w) (hw : h≤w) (f : ℕ → ℕ) (fit : Fits h (2^d) f) :
    Astra.compact d w h (packed w (2^d) f) = packed h (2^d) f := by
  rw [compact_func,LaneTools.compact_eq d w h wp hw f fit]

theorem spread_eq {w p : ℕ} (wp : 0<w) (le : w≤p) (d : ℕ) (f : ℕ→ℕ) (fit : Fits w (2^d) f) :
    Astra.spread d w p (packed w (2^d) f) d = packed p (2^d) f := by
  have sp (k x : ℕ) : Astra.spread d w p x k = LaneTools.spread d w p x k := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [Astra.spread,LaneTools.spread,ih,spring,pat_func]
      rfl
  rw [sp,LaneTools.spread_eq wp le d f fit]

theorem bytes_eq (s n : ℕ) : Astra.bytes s n = packed 8 n (HistSieve.live s) := by
  rw [← HistSieve.bytes_eq]
  rfl

theorem low_eq (k v : ℕ) : take k v = Nat.mod v (2^k) := by
  change v &&& ((1 <<< k)-1) = Nat.mod v _
  rw [mask_mod,Nat.one_shiftLeft]

theorem get_eq {w n : ℕ} (f : ℕ → ℕ) (h : Fits w n f) {i : ℕ} (hi : i<n) :
    atW w i (packed w n f) = f i := by
  rw [atW,low_eq]
  exact lane_word w n f h hi

theorem subword {w n s len : ℕ} (f : ℕ → ℕ) (h : Fits w n f) (hi : s+len ≤ n) :
    cut w len s (packed w n f) = packed w len (fun i => f (s+i)) :=
  cut_eq f h hi

theorem append (w l h : ℕ) (f : ℕ→ℕ) :
    packed w l f + (packed w h (fun j => f (l+j)) <<< (w*l)) = packed w (l+h) f := by
  rw [Nat.shiftLeft_eq,pow_mul,Nat.mul_comm _ ((2^w)^l)]
  exact (Packing.split (2^w) l h f).symm

theorem append' (w l h : ℕ) (f g k : ℕ→ℕ)
    (hl : ∀ j<l, f j = k j) (hh : ∀ j<h, g j = k (l+j)) :
    packed w l f + (packed w h g <<< (w*l)) = packed w (l+h) k := by
  rw [pack_congr w l hl,pack_congr w h (g:=fun j => k (l+j)) hh,append]

theorem flat_eq (w n : ℕ) (f : ℕ→ℕ) : flat w f n = packed w n f := by
  induction n with
  | zero => simp [flat,packed,word]
  | succ n ih =>
    rw [flat,strict_eq,ih]
    simp only [packed,word,sum_range_succ,Nat.shiftLeft_eq,pow_mul]

theorem tree_eq (w d i : ℕ) (f : ℕ→ℕ) : tree w f d i = packed w (2^d) (fun k => f (i+k)) := by
  induction d generalizing i with
  | zero => simp [tree,packed,word]
  | succ d ih =>
    simp only [tree,strict_eq,ih,show 2^(d+1)=2^d+2^d by rw [pow_succ,Nat.mul_two]]
    apply append'
    · exact fun _ _ => rfl
    · exact fun _ _ => by rw [Nat.add_assoc]

/-- A certificate allowing unaligned reads, with no conditions on unused pages. -/
def Tape (w L a b : ℕ) (f data : ℕ→ℕ) : Prop :=
  ∀ j, a ≤ j → j < b → data j = packed w L (fun r => f (L*j+r)) ∧
    Fits w L (fun r => f (L*j+r))

theorem window {w L a b k s n : ℕ} {f data : ℕ→ℕ} (h : Tape w L a b f data)
    (pos : 0<L) (start : L*a ≤ s) (stop : s+n ≤ L*b)
    (fuel : s % L + n ≤ L*k) :
    within w L data k s n = packed w n (fun j => f (s+j)) := by
  induction k generalizing s n with
  | zero =>
    rw [Nat.mul_zero] at fuel
    rw [show n=0 by omega]
    simp [within,packed,word]
  | succ k ih =>
    by_cases nz : n=0
    · subst n; simp [within,packed,word]
    have ha : a ≤ s/L := (Nat.le_div_iff_mul_le pos).mpr ((Nat.mul_comm _ _).le.trans start)
    have hb : s/L < b := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_comm]; omega)
    obtain ⟨atJ,fit⟩ := h _ ha hb
    have identity : L*(s/L)+s % L=s := Nat.div_add_mod _ _
    have sm := Nat.mod_lt s pos
    rw [within,ite_eq_right nz,atJ,show Nat.mod s L = s % L from rfl]
    dsimp only
    split
    next fits =>
      rw [subword _ fit (by omega)]
      apply pack_congr
      exact fun j _ => by rw [← Nat.add_assoc,identity]
    next fails =>
      let n₀ := L - s % L
      have zero : (s+n₀) % L=0 := by
        rw [show s+n₀=L*(s/L+1) by rw [Nat.mul_succ]; unfold n₀; omega]
        exact Nat.mul_mod_right _ _
      rw [Nat.mul_succ] at fuel
      have avail : (s+n₀) % L+(n-n₀) ≤ L*k := by rw [zero]; unfold n₀; omega
      rw [subword _ fit (by omega),ih (s:=s+n₀) (n:=n-n₀) (by omega) (by unfold n₀; omega) avail]
      exact (append' w n₀ (n-n₀) (fun j => f (L*(s/L)+(s % L+j))) (fun j => f (s+n₀+j)) (fun j => f (s+j))
        (fun j _ => by rw [← Nat.add_assoc,identity])
        (fun j _ => by rw [Nat.add_assoc])).trans (by rw [Nat.add_sub_of_le (show n₀ ≤ n by unfold n₀; omega)])

end Astra.Law
end

section
/- Apache License 2.0. Based on @albertlong007 Task2ad0eab4 Sources10, @wanyank and the Astra pilot.
Codex, 2026-12-12. Modified to prove exact shared boundaries by directed multiplication with a checked continuation bit. -/

namespace Goldbach.PrimePilot.Geo

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.TileEdges PrimePowerAP.Packing
open PrimePowerAP.WordOps PrimePowerAP.LaneTools


namespace SourceRefinedTilesDetails
end SourceRefinedTilesDetails
open SourceRefinedTilesDetails

private theorem SourceRefinedTilesDetails.round_scaled {f : ℕ → ℕ} {micro x : ℕ} (eqn : micro = packed 384 256 f)
    (hx : x ≤ 2^205) (hf : ∀ i < 256, f i ≤ 2^161) :
    rounded micro x = packed 384 256 (fun i => ceilProd x (f i)) := by
  have bias : roundBias = ones 384 256*(2^320-1) := by decide +kernel
  have mask_eq : roundMask = mask 384 256 48 := by decide +kernel
  have model : rounded micro x = slice 384 256 320 48 (micro*x+ones 384 256*(2^320-1)) := by
    rw [rounded,bias,mask_eq]
    rfl
  have bound (i : ℕ) (hi : i < 256) : f i*x+(2^320-1) ≤ 2^161*2^205+(2^320-1) :=
    Nat.add_le_add_right (Nat.mul_le_mul (hf i hi) hx) _
  rw [model,eqn,pack_scale,constant_eq _ _ _ (by decide),pack_add,
    slice_eq (by decide) _ _ _ (fun i hi => (bound i hi).trans_lt (by decide)) (by decide)]
  apply pack_congr
  intro i hi
  rw [Nat.shiftRight_eq_div_pow,small_mod ((Nat.div_le_div_right (bound i hi)).trans_lt (by decide)),
    ceilProd,Nat.mul_comm x]

structure MicroTable (s : ℕ) where
  lower : ℕ
  upper : ℕ
  low_eq : lower = packed 384 256 (fun i => (atIndex s i).1)
  high_eq : upper = packed 384 256 (fun i => (atIndex s i).2)
  max_entry : ∀ i : Fin 256, (atIndex s i.val).2 ≤ 2^161

def tileMatches {s : ℕ} (t : MicroTable s) (p : ℕ × ℕ) : Bool :=
  decide (p.2 ≤ 2^205) && (rounded t.lower p.1 == rounded t.upper p.2)

theorem refined_tile {s j : ℕ} {R : ℕ+} (hs : Covers R 1 (unit s)) (t : MicroTable s)
    {p : ℕ × ℕ} (hp : Covers R j p) (ok : tileMatches t p = true) :
    rounded t.lower p.1 = packed 384 256 (fun i => ideal R (j+i)) := by
  obtain ⟨cap,eq⟩ := Bool.and_eq_true_iff.mp ok
  have bound : p.2 ≤ 2^205 := of_decide_eq_true cap
  have ord : p.1 ≤ p.2 := by exact_mod_cast hp.1.trans hp.2
  have micro (i : ℕ) : (atIndex s i).1 ≤ (atIndex s i).2 := by
    have k := atIndex_covers hs i
    exact_mod_cast k.1.trans k.2
  have high := round_scaled t.high_eq bound (fun i hi => t.max_entry ⟨i,hi⟩)
  have low := round_scaled t.low_eq (ord.trans bound) (fun i hi => (micro i).trans (t.max_entry ⟨i,hi⟩))
  have same := (low.symm.trans (beq_iff_eq.mp eq)).trans high
  rw [low]
  apply pack_congr
  intro i hi
  have each := congrArg (lane 384 i) same
  have fits {v z : ℕ} (hv : v ≤ 2^205) (hz : z ≤ 2^161) : ceilProd v z < 2^384 :=
    (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul hv hz) _)).trans_lt (by decide)
  rw [lane_word _ _ _ (fun k hk => fits (ord.trans bound) ((micro k).trans (t.max_entry ⟨k,hk⟩))) hi,
    lane_word _ _ _ (fun k hk => fits bound (t.max_entry ⟨k,hk⟩)) hi] at each
  exact tight_product hp (atIndex_covers hs i) each
abbrev seedThree : ℕ := 1461501985780088183622840871467768900659013979704
theorem seedThreeOk : Covers 4194304 1 (unit seedThree) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 / 4194304 by norm_num) 12
  have hi := Real.exp_bound' (n:=12) (show (0:ℝ) ≤ 1 / 4194304 by norm_num)
    (show (1:ℝ) / 4194304 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (seedThree:ℝ) ≤ scale * Real.exp (1 / 4194304) ∧
    scale * Real.exp (1 / 4194304) ≤ ((seedThree+1:ℕ):ℝ)
  norm_num only [seedThree,scale,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith only [lo,hi]
end Goldbach.PrimePilot.Geo
open Goldbach.PrimePilot.Geo
namespace Astra.Law
open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.TileEdges PrimePowerAP.BinTransfer
open PrimePowerAP.WordOps PrimePowerAP.Packing
abbrev fine : ℕ+ := 4194304
noncomputable def tick (i : ℕ) := ideal fine i - 1

theorem tick_mono : Monotone tick := by
  intro i j le
  exact Nat.sub_le_sub_right (ideal_mono fine le) 1

theorem pins43 : logBin fine 43 = 15775616 :=
  Mesh.pins_sound seedThreeOk (by decide) (by decide +kernel)
theorem pinsB : logBin fine 1000000000 = 86919676 :=
  Mesh.pins_sound seedThreeOk (by decide) (by decide +kernel)
theorem pinsStart : logBin fine 100000000001 = 106235160 :=
  Mesh.pins_sound seedThreeOk (by decide) (by decide +kernel)
theorem pinsEnd : logBin fine 1000000000000 = 115892902 :=
  Mesh.pins_sound seedThreeOk (by decide) (by decide +kernel)
theorem pins32 : logBin fine (2^32) = 93032639 :=
  Mesh.pins_sound seedThreeOk (by decide) (by decide +kernel)
theorem pins40 : logBin fine (2^40) = 116290799 :=
  Mesh.pins_sound seedThreeOk (by decide) (by decide +kernel)

theorem tick_iff {j n : ℕ} (hn : 0<n) : tick j < n ↔ j ≤ logBin fine n := by
  rw [← ideal_log hn,tick]
  omega

theorem tick_large (i : ℕ) : 1 ≤ ideal fine i := by
  apply Nat.succ_le_of_lt
  exact Nat.ceil_pos.mpr (Real.exp_pos _)

theorem pow_index (s k j : ℕ) (hj : j<2^k) : downAt s k j = atIndex s j := by
  induction k generalizing j with
  | zero =>
    have z : j=0 := by simpa using hj
    subst j
    rw [downAt,atIndex]
    rfl
  | succ k ih =>
    have lo : j/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).2 (by simpa only [pow_succ] using hj)
    rw [downAt,atIndex,ih _ lo]
    rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def microExact : MicroTable Astra.seed where
  lower := microLow
  upper := microHigh
  low_eq := by decide +kernel
  high_eq := by decide +kernel
  max_entry := by decide +kernel

theorem round_eq (m x : ℕ) : Astra.rounded m x = TileEdges.rounded m x := by
  have b : roundBias = Astra.ones 384 256 * ((1 <<< 320)-1) := by decide +kernel
  have t : roundMask = Astra.ones 384 256 * ((1 <<< 48)-1) := by decide +kernel
  rw [Astra.rounded,TileEdges.rounded,b,t]

theorem advance {s l h c d : ℕ} (hc : Covers fine s (l,h)) (cp : Covers fine 256 (c,d)) :
    Covers fine (s+256) (l*c/Astra.scale,(h*d+Astra.scale-1)/Astra.scale) :=
  mul_covers (p:=(l,h)) (r:=(c,d)) (R:=fine) (a:=s) (b:=256) hc cp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem emit_eq (k w : ℕ) (wp : w≤384) {s l h : ℕ} (hc : Covers fine s (l,h))
    (cap : s+256*k ≤ logBin fine (2^w)) (ok : emit w k l h ≠ 0) :
    emit w k l h = packed w (256*k) (fun i => tick (s+i)) + 2^(w*(256*k)) := by
  have cp : Covers fine 256 Astra.cycle := by
    rw [Astra.cycle,pow_index _ _ _ (by decide)]
    exact atIndex_covers seedThreeOk _
  induction k generalizing s l h with
  | zero => simp [emit,packed,word]
  | succ k ih =>
    rw [emit,strict_eq] at ok ⊢
    split at ok
    next test =>
      rw [ite_eq_left test,strict_eq,strict_eq,strict_eq]
      rw [strict_eq,strict_eq,strict_eq] at ok
      let v := Edges.mul (l,h) Astra.cycle
      have nextOk : emit w k v.1 v.2 ≠ 0 := by
        intro bad
        exact ok (ite_eq_left bad)
      change emit w k (l*Astra.cycle.1/Astra.scale) ((h*Astra.cycle.2+Astra.scale-1)/Astra.scale) ≠ 0 at nextOk
      rw [ite_eq_right nextOk]
      have nextCap : s+256+256*k ≤ logBin fine (2^w) := by omega
      have hi := ih (advance (c:=Astra.cycle.1) (d:=Astra.cycle.2) hc cp) nextCap nextOk
      have tk : tileMatches microExact (l,h)=true := by
        unfold tileMatches
        simpa only [microExact,round_eq] using test
      have eqn : Astra.rounded microLow l = packed 384 256 (fun i => ideal fine (s+i)) := by
        rw [round_eq]
        exact refined_tile (p:=(l,h)) (s:=Astra.seed) (R:=fine) (j:=s) seedThreeOk microExact hc tk
      have eq1 : Astra.ones 384 256 = packed 384 256 (fun _ => 1) :=
        WordOps.ones_eq _ _ (by decide)
      have fw : Fits w 256 (fun i => tick (s+i)) := fun i h =>
        (tick_iff (Nat.two_pow_pos _)).mpr (by omega)
      have cm : compact 8 384 w (packed 384 256 (fun i => ideal fine (s+i)-1)) =
          packed w 256 (fun i => tick (s+i)) :=
        compact_eq 8 384 w (by decide) wp (fun i => tick (s+i)) fw
      rw [eqn,eq1,pack_sub _ _ _ _ (fun i _ => tick_large _),cm,hi]
      let f := fun i => tick (s+i)
      have step : (fun i => tick (s+256+i)) = (fun i => f (256+i)) :=
        funext fun i => by rw [Nat.add_assoc]
      rw [step,show 256*(k+1)=256+256*k by omega,← append w 256 (256*k) f, Nat.shiftLeft_eq,
        Nat.add_mul,Nat.add_assoc,Nat.shiftLeft_eq,Nat.mul_add w 256, pow_add]
      rw [Nat.mul_comm (2^(w*(256*k)))]
    next => exact (ok rfl).elim

theorem view {w a b : ℕ} (book : Archive (edgePage w) a b)
    (hw : w ≤ 384) (top : 65536*b ≤ logBin fine (2^w)) (stop : 65536*b < 2^28) :
    Tape w 65536 a b tick (fun j => take (w*65536) (book.get j)) := by
  intro j l r
  have good : edgePage w j ≠ 0 := by rw [← book.recorded j l r]; exact book.alive j l r
  have cover : Covers fine (65536*j) (downAt Astra.seed 28 (65536*j)) := by
    rw [pow_index _ _ _ (by omega)]
    exact atIndex_covers seedThreeOk _
  have fit : Fits w 65536 (fun k => tick (65536*j+k)) :=
    fun k hk => (tick_iff (Nat.two_pow_pos _)).mpr (by omega)
  let p := downAt Astra.seed 28 (65536*j)
  have v : edgePage w j = packed w 65536 (fun i => tick (65536*j+i))+2^(w*65536) :=
    emit_eq (l:=p.1) (h:=p.2) 256 w hw cover (by omega) good
  refine ⟨?_,fit⟩
  dsimp only
  rw [book.recorded j l r,low_eq]
  rw [v]
  change (packed w 65536 (fun i => tick (65536*j+i)) + 2^(w*65536)) % 2^(w*65536) = _
  rw [Nat.add_mod_right,Nat.mod_eq_of_lt (packed_lt _ _ _ fit)]

theorem wheel_view (book : Archive sievePage 0 239) :
    Tape 8 4194304 0 239 (HistSieve.live 0) book.get := by
  intro j l r
  rw [book.recorded j l r,sievePage,bytes_eq]
  constructor
  · apply pack_congr
    intro i _
    simp [HistSieve.live]
  · intro i _
    simp only [HistSieve.live]
    split <;> decide

end Astra.Law
end

section
/- Apache License 2.0. Based on the precise edge gap of @wanyank and the Astra grid.
Codex, 2026-12-12. Modified to truncate at one billion, select arbitrary strides and bound every gap. -/

namespace Astra.Law
open PrimePowerAP WordOps Packing TileEdges BinTransfer
open Finset

theorem regroup (w d n : ℕ) (f : ℕ → ℕ) :
    packed w (d*n) f = packed (w*d) n (fun i => packed w d (fun j => f (d*i+j))) := by
  induction n with
  | zero => simp [packed,word]
  | succ n ih =>
    rw [Nat.mul_succ,show packed w (d*n+d) f =
        packed w (d*n) f+(2^w)^(d*n)*packed w d (fun j => f (d*n+j)) from Packing.split _ _ _ _,
      ih]
    simp only [packed,word,sum_range_succ,← pow_mul,Nat.mul_assoc]
    rw [Nat.mul_comm ((2:ℕ)^(w*(d*n)))]

theorem reframe {w d n : ℕ} (pos : 0 < w) (dp : 0 < d) (f : ℕ→ℕ) (fit : Fits w (d*n) f) :
    packed w (d*n) f &&& WordOps.mask (w*d) n w =
      packed (w*d) n (fun i => f (d*i)) := by
  let blocks := fun i => packed w d (fun j => f (d*i+j))
  have sub (i : ℕ) (hi : i<n) : Fits w d (fun j => f (d*i+j)) := by
    intro j hj
    have bound := Nat.mul_le_mul_left d hi
    rw [Nat.mul_succ] at bound
    exact fit _ (by omega)
  have block : Fits (w*d) n blocks := fun i hi => packed_lt _ _ _ (sub i hi)
  have small : 0<w*d := Nat.mul_pos pos dp
  have lo : w≤w*d := Nat.le_mul_of_pos_right _ dp
  have e := LaneTools.slice_eq small 0 w blocks block (by omega)
  rw [LaneTools.slice,Nat.shiftRight_zero] at e
  rw [regroup,e]
  apply pack_congr
  intro i hi
  have g := lane_word w d (fun j => f (d*i+j)) (sub i hi) dp
  simpa only [lane,Nat.mul_zero,Nat.add_zero] using g

theorem thin_eq (w k d : ℕ) (pos : 0<w) (dp : 0<d) (f : ℕ→ℕ) (fit : Fits w (d*2^k) f) :
    thin w k d (packed w (d*2^k) f) = packed w (2^k) (fun i => f (d*i)) := by
  unfold thin
  split
  · subst d
    simpa only [one_mul]
  · have maskEq : pat (w*d) (Astra.mask w) k = WordOps.mask (w*d) (2^k) w := by
      rw [pat_eq,Astra.mask,Nat.one_shiftLeft,WordOps.mask_eq _ _ _ (Nat.mul_pos pos dp)]
    dsimp only
    rw [maskEq,reframe pos dp f fit]
    exact compact_eq _ _ _ (Nat.mul_pos pos dp) (Nat.le_mul_of_pos_right _ dp) _
      (fun i hi => fit _ (Nat.mul_lt_mul_of_pos_left hi dp))

noncomputable def small (j : ℕ) := min 1000000000 (tick j)

theorem small_fit (j : ℕ) : small j < 2^32 :=
  (min_le_left _ _).trans_lt (by decide)

theorem small_mono : Monotone small :=
  fun _ _ h => min_le_min_left _ (tick_mono h)

theorem small_before {j : ℕ} (h : j < 86919677) : small j = tick j := by
  apply min_eq_right
  exact ((tick_iff (by decide : 0<1000000000)).mpr (by rw [pinsB]; omega)).le

theorem small_after {j : ℕ} (h : 86919677 ≤ j) : small j = 1000000000 := by
  apply min_eq_left
  exact not_lt.mp (fun t => by have x := (tick_iff (by decide : 0<1000000000)).mp t; rw [pinsB] at x; omega)

abbrev SmallTape (f : ℕ→ℕ) := Tape 32 65536 240 1327 tick f

theorem small_window {data : ℕ→ℕ} (h : SmallTape data) {s n : ℕ}
    (lo : 15728640 ≤ s) (size : n ≤ 131073) :
    capped data s n = packed 32 n (fun r => small (s+r)) := by
  let m := min n (86919677-s)
  have ml : m ≤ n := min_le_left _ _
  have en : within 32 65536 data 3 s m = packed 32 m (fun r => tick (s+r)) := by
    by_cases z : m=0
    · rw [z]; simp [within,packed,word]
    · apply window h (by decide) lo
      · unfold m at *; omega
      · have b := Nat.mod_lt s (show 0<65536 by decide)
        omega
  have tail : Astra.ones 32 (n-m)*1000000000 = packed 32 (n-m) (fun _ => 1000000000) :=
    constant_eq _ _ _ (by decide)
  unfold capped
  dsimp only
  rw [en,tail]
  refine (append' 32 m (n-m) _ _ (fun j => small (s+j)) ?_ ?_).trans ?_
  · exact fun j hj => (small_before (by unfold m at *; omega)).symm
  · exact fun j hj => (small_after (by unfold m at *; omega)).symm
  · rw [Nat.add_sub_of_le ml]

theorem frame_eq {data : ℕ→ℕ} (h : SmallTape data) {d j : ℕ}
    (lo : 15728640 ≤ d*j) (dp : 0<d) (up : d ≤ 32) :
    frame data d j = packed 32 (4096+1) (fun i => small (d*(j+i))) := by
  let f := fun i => small (d*j+i)
  let m := d*4096
  have bounds : Fits 32 m f := fun _ _ => small_fit _
  have high := LaneTools.split_word 32 m 1 f bounds
  have low : take (32*m) (packed 32 (m+1) f) = packed 32 m f := by
    rw [low_eq]; simpa only [Nat.one_shiftLeft] using high.1
  have cmp : thin 32 12 d (packed 32 m f)= packed 32 4096 (fun i => f (d*i)) :=
    thin_eq 32 12 d (by decide) dp f bounds
  rw [frame,strict_eq,small_window h lo (by omega),low,cmp,high.2]
  exact append' 32 4096 1 (fun i => f (d*i)) (fun i => f (m+i)) (fun i => small (d*(j+i))) (fun i _ => by dsimp [f]; rw [Nat.mul_add])
    (fun i hi => by
      have z : i=0 := by omega
      subst i
      simp [f,m,Nat.mul_add])

theorem growth {d : ℕ} (up : d≤32) :
    Real.exp ((d:ℝ)/(fine:ℕ)) ≤ 1+250*(d:ℝ)/1000000000 := by
  have hd : (d:ℝ)≤32 := by exact_mod_cast up
  have nd : (0:ℝ)≤d := by positivity
  change Real.exp ((d:ℝ)/4194304) ≤ _
  have h := Real.add_one_le_exp (-((d:ℝ)/4194304))
  rw [Real.exp_neg] at h
  have pos : 0 < 1+250*(d:ℝ)/1000000000 := by positivity
  apply (inv_le_inv₀ pos (Real.exp_pos _)).mp
  apply le_trans _ h
  rw [inv_eq_one_div, div_le_iff₀ pos]
  nlinarith only [mul_nonneg nd (sub_nonneg.mpr hd),nd]

theorem atom_gap {d q : ℕ} (up : d≤32) (whereQ : d≤q) (j : ℕ) :
    small (d*(j+1))-small (d*j) ≤ 250*q := by
  by_cases cap : ideal fine (d*j) ≤ 1000000000
  · let l := ideal fine (d*j)
    have lr : (l:ℝ) ≤ 1000000000 := by exact_mod_cast cap
    have lp : 0 < l := tick_large _
    have near : ideal fine (d*(j+1)) ≤ l+250*d := by
      apply Nat.ceil_le.mpr
      rw [Nat.mul_succ,Nat.cast_add,add_div,Real.exp_add]
      have first : Real.exp (((d*j:ℕ):ℝ)/(fine:ℕ)) ≤ (l:ℝ) := Nat.le_ceil _
      have ev := mul_le_mul first (growth up) (Real.exp_pos _).le (Nat.cast_nonneg l)
      have h := mul_le_mul_of_nonneg_right lr (show (0:ℝ) ≤ 250*(d:ℝ)/1000000000 by positivity)
      push_cast at ev ⊢
      linarith only [h,ev]
    change min 1000000000 (ideal fine (d*(j+1))-1) - min 1000000000 (l-1) ≤ 250*q
    omega
  · unfold small tick
    omega
end Astra.Law
end

section
/- Apache License 2.0. Based on @wanyank HistSieve and the Astra stride law.
Codex, 2026-12-12. Modified to verify the complete interval scan for arbitrary monotone endpoints. -/

namespace Astra.Law
open PrimePowerAP Packing WordOps
open PrimePowerAP.HistSieve (countCell)
open Finset

theorem take_chunk {w n len : ℕ} (f : ℕ→ℕ) (fit : Fits w n f) (hi : len≤n) :
    take (w*len) (packed w n f) = packed w len f := by
  have h := subword (s:=0) (len:=len) f fit (by omega)
  simp only [cut,Nat.mul_zero,Nat.shiftRight_zero,Nat.zero_add] at h
  exact h

theorem drop_chunk {w n s len : ℕ} (f : ℕ→ℕ) (fit : Fits w n f) (hi : s+len=n) :
    (packed w n f) >>> (w*s) = packed w len (fun j => f (s+j)) := by
  subst n
  exact (LaneTools.split_word _ _ _ _ (fun i hi => fit i (by omega))).2

theorem live_fits (s n : ℕ) : Fits 8 n (HistSieve.live s) := by
  intro i _
  unfold HistSieve.live
  split <;> decide

theorem wheel_part {s n l h : ℕ} (lo : s≤l) (order : l≤h) (hi : h≤n) :
    cut 8 (h-l) (l-s) (HistSieve.bytes s (n-s)) = HistSieve.bytes l (h-l) := by
  rw [HistSieve.bytes_eq,HistSieve.bytes_eq,subword _ (live_fits _ _) (by omega)]
  apply pack_congr
  intro i _
  simp only [HistSieve.live,← Nat.add_assoc, Nat.add_sub_of_le lo]

def cells (q : ℕ) (a : ℕ→ℕ) (j : ℕ) := countCell q (a j) (a (j+1)-a j)
def row (q : ℕ) (a : ℕ→ℕ) (j : ℕ) := packed 8 q (cells q a j)

theorem row_eq {q n : ℕ} (qp : 0<q) (f : ℕ→ℕ) (fit : Fits 32 (n+1) f)
    (mon : Monotone f) (gap : ∀ i, f (i+1)-f i ≤ 250*q) {i : ℕ} (hi : i<n) :
    readBin q (f 0) (packed 32 (n+1) f) (HistSieve.bytes (f 0) (f n - f 0)) i = row q f i := by
  simp only [readBin,get_eq _ fit (show i<n+1 by omega),get_eq _ fit (show i+1<n+1 by omega)]
  rw [wheel_part (mon (Nat.zero_le i)) (mon (Nat.le_succ i)) (mon hi)]
  exact HistSieve.fold_eq qp (gap i) _

theorem zero_scan (q k s c : ℕ) : scanRows q k s c 0 = 0 := by
  cases k with
  | zero =>
    rw [scanRows,row32,tree_eq]
    apply sum_eq_zero
    intro i _
    simp only [readBin,foldQ,cut,Nat.zero_shiftRight,Nat.zero_and,Nat.zero_shiftLeft,Nat.zero_mul]
    rw [show ∀ n, Nat.mod 0 n = 0 from fun n => Nat.zero_mod n,Nat.zero_mul]
  | succ k => rw [scanRows,ite_eq_left rfl]

theorem scan_both (q k s c z : ℕ) :
    scanRows q (k+1) s c z =
      let n := 32*2^k
      let hi := c >>> (32*n)
      let mid := atW 32 0 hi
      let bits := 8*(mid-s)
      scanRows q k s (take (32*(n+1)) c) (take bits z) +
      (scanRows q k mid hi (z >>> bits) <<< (8*q*n)) := by
  by_cases hz : z=0
  · subst z
    have zero (n : ℕ) : take n 0=0 := Nat.zero_and _
    simp only [zero,Nat.zero_shiftRight,zero_scan,Nat.zero_shiftLeft,Nat.add_zero]
  · simp only [scanRows,ite_eq_right hz,strict_eq,atW,Nat.mul_zero,Nat.shiftRight_zero]
    rfl

theorem scan_eq {q : ℕ} (qp : 0<q) (k : ℕ) (f : ℕ→ℕ)
    (fit : ∀ i, f i < 2^32) (mon : Monotone f)
    (gap : ∀ i, f (i+1)-f i ≤ 250*q) :
    scanRows q k (f 0) (packed 32 (32*2^k+1) f) (HistSieve.bytes (f 0) (f (32*2^k)-f 0)) =
      packed (8*q) (32*2^k) (row q f) := by
  induction k generalizing f with
  | zero =>
    rw [scanRows,row32,tree_eq]
    change packed (8*q) 32 _ = packed (8*q) 32 _
    apply pack_congr
    intro i hi
    rw [Nat.zero_add]
    exact row_eq (n:=32) qp f (fun i _ => fit i) mon gap hi
  | succ k ih =>
    let n := 32*2^k
    let g := fun j => f (n+j)
    have dim : 32*2^(k+1) = n+n := by dsimp [n]; rw [pow_succ]; omega
    have fm : Fits 32 (n+n+1) f := fun i _ => fit i
    have gm : Fits 32 (n+1) g := fun i _ => fit _
    have sl := take_chunk (len:=n+1) f fm (by omega)
    have su := drop_chunk (s:=n) (len:=n+1) f fm (by omega)
    have middle : atW 32 0 (packed 32 (n+1) g) = f n := by
      rw [get_eq _ gm (by omega)]
      simp [g]
    have hfg := mon (Nat.zero_le n)
    have hgl := mon (show n≤n+n by omega)
    have sub : f (n+n)-f 0 = f n-f 0+(f (n+n)-f n) := by omega
    have data := HistSieve.bytes_split (f 0) (f n-f 0) (f (n+n)-f n)
    rw [← sub,Nat.add_sub_of_le hfg] at data
    have low : take (8*(f n-f 0)) (HistSieve.bytes (f 0) (f (n+n)-f 0)) =
        HistSieve.bytes (f 0) (f n-f 0) := by
      rw [low_eq]
      simpa only [Nat.one_shiftLeft] using data.1
    have lm := ih f fit mon gap
    have gm' : Monotone g := fun i j h => mon (Nat.add_le_add_left h n)
    have gg (i : ℕ) : g (i+1)-g i ≤ 250*q := by
      simp only [g,← Nat.add_assoc]
      exact gap _
    have rm := ih g (fun i => fit _) gm' gg
    rw [dim,scan_both]
    dsimp only
    rw [su,middle,sl,low,data.2,lm]
    change packed (8*q) n (row q f) +
      (scanRows q k (g 0) (packed 32 (n+1) g) (HistSieve.bytes (g 0) (g n-g 0)) <<< (8*q*n)) = _
    rw [rm]
    apply append'
    · exact fun _ _ => rfl
    · intro i _
      simp only [row,cells,g,Nat.add_assoc]

end Astra.Law
end

section
/- Apache License 2.0. Based on Astra Fast32 and the directed histogram of @wanyank.
Codex, 2026-12-12. Modified to prove the unrolled fan and its byte rotation at all moduli. -/

namespace Astra.Law
open Finset PrimePowerAP WordOps Packing

def rawCell (period r s c z i : ℕ) : ℕ :=
  let a := Nat.land (Nat.shiftRight c (32*i)) 4294967295
  let b := Nat.land (Nat.shiftRight c (32*(i+1))) 4294967295
  let start := Nat.shiftLeft s 3
  let u := Nat.shiftLeft a 3
  let v := Nat.shiftLeft b 3
  Nat.shiftLeft
    (Nat.mod (Nat.shiftLeft
      (Nat.land (Nat.shiftRight z (Nat.sub u start)) (Nat.sub (Nat.shiftLeft 1 (Nat.sub v u)) 1))
      (Nat.mod (Nat.add u 8) period)) r) (Nat.mul i period)

set_option maxHeartbeats 0 in
theorem addShape (f : ℕ → ℕ) : ∑ i ∈ range 32, f i =
    (((((f 0 + f 1) + (f 2 + f 3)) + ((f 4 + f 5) + (f 6 + f 7))) + (((f 8 + f 9) + (f 10 + f 11)) + ((f 12 + f 13) + (f 14 + f 15)))) + ((((f 16 + f 17) + (f 18 + f 19)) + ((f 20 + f 21) + (f 22 + f 23))) + (((f 24 + f 25) + (f 26 + f 27)) + ((f 28 + f 29) + (f 30 + f 31))))) := by
  simp only [sum_range_succ,sum_range_zero,zero_add]
  ac_rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem expandRaw (period r s c z : ℕ) :
    Fast32.base32 period r s c z = ∑ i ∈ range 32, rawCell period r s c z i := by
  rw [addShape (rawCell period r s c z)]
  rfl

theorem times8 (i : ℕ) : Nat.shiftLeft i 3 = 8*i := by
  change (i <<< 3) = 8*i
  rw [Nat.shiftLeft_eq,Nat.mul_comm]

theorem rawCell_eq (q s c z i : ℕ) :
    rawCell (8*q) (Astra.mask (8*q)) s c z i = readBin q s c z i*(2^(8*q))^i := by
  let a := atW 32 i c
  let b := atW 32 (i+1) c
  have rot : Nat.mod (Nat.add (a <<< 3) 8) (8*q) = 8* Nat.mod (a+1) q := by
    change (a <<< 3 + 8) % (8*q) = 8*((a+1) % q)
    rw [Nat.shiftLeft_eq,show a*2^3+8=8*(a+1) by ring,Nat.mul_mod_mul_left]
  have left : Nat.sub (a <<< 3) (s <<< 3) = 8*(a-s) := by
    change (a <<< 3) - (s <<< 3) = _
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.mul_sub]
    omega
  have width : Nat.sub (b <<< 3) (a <<< 3) = 8*(b-a) := by
    change (b <<< 3) - (a <<< 3) = _
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.mul_sub]
    omega
  change ((Nat.mod ((z >>> Nat.sub (a <<< 3) (s <<< 3) &&&
      ((1 <<< (Nat.sub (b <<< 3) (a <<< 3)))-1)) <<< (Nat.mod (Nat.add (a <<< 3) 8) (8*q)))
      (Astra.mask (8*q))) <<< (i*(8*q))) = _
  rw [left,width,rot,Nat.shiftLeft_eq,Nat.mul_comm i, pow_mul]
  rfl

theorem base32_eq (q s c z : ℕ) : Fast32.base32 (8*q) (Astra.mask (8*q)) s c z = row32 q s c z := by
  rw [expandRaw,row32,tree_eq]
  simp only [packed,word,Nat.zero_add,rawCell_eq]
  rfl

theorem fast_correct (q k s c z : ℕ) :
    Fast32.fast (8*q) (Astra.mask (8*q)) k s c z = scanRows q k s c z := by
  induction k generalizing s c z with
  | zero => exact base32_eq q s c z
  | succ k ih =>
    rw [Fast32.fast,scanRows]
    split
    · rfl
    · dsimp only
      rw [ih,ih]
      have a : Nat.shiftLeft 32 k = 32*2^k := Nat.shiftLeft_eq _ _
      have b (n : ℕ) : Nat.shiftLeft n 5 = 32*n := by
        change (n <<< 5) = _
        rw [Nat.shiftLeft_eq,Nat.mul_comm]
      rw [a,b,b,times8,show Nat.mul (32*2^k) (8*q) = 8*q*(32*2^k) from Nat.mul_comm _ _]
      rfl
end Astra.Law
end

section
/- Apache License 2.0. Based on @wanyank transpose identities and the Astra project.
Codex, 2026-12-12. Modified to place every count into the correct discrete logarithm row. -/

namespace Astra.Law

open PrimePowerAP Packing WordOps SwapCore Finset

theorem spread_all (d w p x k : ℕ) :
    Astra.spread d w p x k = LaneTools.spread d w p x k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Astra.spread,LaneTools.spread,ih,spring,pat_func]
    rfl

theorem rep_same : Astra.rep = SwapCore.rep := by
  funext d w x
  induction d generalizing w x with
  | zero => rfl
  | succ d ih => rw [Astra.rep,SwapCore.rep,ih]

theorem perm_same (n : ℕ) (ps : List (ℕ × ℕ)) (x : ℕ) :
    Astra.permute n ps x = applySwaps n ps x := by
  induction ps generalizing x with
  | nil => rfl
  | cons u us ih =>
    rw [Astra.permute,applySwaps,ih,swapBits,permMask,rep_same]
    rfl

def unitAt (p : Spec) (t : ℕ) := atW 8 t p.powers

structure Sound (p : Spec) : Prop where
  qp : 1 < p.q
  cap : p.q≤2^p.band
  sm : p.q≤47
  dp : 0<p.d
  dm : p.d≤32
  dq : p.d≤p.q
  base : 15728640 ≤ p.d*p.base
  inside : ∀ t : Fin (p.q-1), unitAt p t.val < p.q
  valid : ValidL (3+p.band+12) p.swaps
  mapping : ∀ k : Fin (3+p.band+12), rho p.swaps k.val = Transpose.target 12 p.band k.val

def plane (w h m : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  packed (w*m) h (fun t => packed w m (f t))

theorem plane_eq {w h m : ℕ} {f g : ℕ→ℕ→ℕ} (eq : ∀ c < h, ∀ i < m, f c i=g c i) :
    plane w h m f = plane w h m g :=
  pack_congr _ _ (fun c hc => pack_congr _ _ (eq c hc))

theorem convert_eq (p : Spec) (ok : Sound p) (f : ℕ → ℕ → ℕ) (fit : ∀ i < 4096, Fits 8 p.q (f i)) :
    convertRows p (packed (8*p.q) 4096 (fun i => packed 8 p.q (f i))) =
      plane 8 (p.q-1) 4096 (fun t i => f i (unitAt p t)) := by
  rw [convertRows,strict_eq,strict_eq,flat_eq,spread_all,perm_same]
  apply pack_congr
  intro c hc
  let z := packed (8*p.q) 4096 (fun i => packed 8 p.q (f i))
  have e := Transpose.column (d:=12) (e:=p.band) (c:=unitAt p c) (by have := ok.qp; omega)
    ok.cap (ok.inside ⟨c,hc⟩) p.swaps ok.valid (fun i hi => ok.mapping ⟨i,hi⟩) f fit
  have shift (x t : ℕ) : atW 32768 t x = Transpose.row 12 t x := by
    have s : 32768*t=8*((1 <<< 12)*t) := by rw [← Nat.mul_assoc]; rfl
    unfold atW Transpose.row LaneTools.cut
    rw [s]
    rfl
  rw [shift]
  exact e

def byStep (p : Spec) (a : ℕ→ℕ) (t : ℕ) (j : ℕ) := cells p.q a j (unitAt p t)

theorem monoStep (f : ℕ→ℕ) (g : ∀ i, f (i+1)-f i≤250*47) (k : ℕ) :
    f k ≤ f 0 + k*(250*47) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul]
    have := g k
    omega

abbrev WheelTape (g : ℕ→ℕ) := Tape 8 4194304 0 239 (HistSieve.live 0) g

theorem feed_eq {f : ℕ→ℕ} (w : WheelTape f) (a : ℕ→ℕ) (mon : Monotone a)
    (cap : a 4096≤1000000000) (gap : ∀ i, a (i+1)-a i≤250*47) :
    within 8 4194304 f 14 (a 0) (a 4096-a 0) = HistSieve.bytes (a 0) (a 4096-a 0) := by
  have m := mon (show 0≤4096 by decide)
  have lim := monoStep a gap 4096
  have small := Nat.mod_lt (a 0) (show 0<4194304 by decide)
  rw [window w (by decide) (by simp) (by omega) (by omega),HistSieve.bytes_eq]
  apply pack_congr
  intro j _
  simp [HistSieve.live]

noncomputable def countAt (p : Spec) (t i : ℕ) :=
  HistSieve.countCell p.q (small (p.d*i)) (small (p.d*(i+1))-small (p.d*i)) (unitAt p t)

theorem countBound (p : Spec) (ok : Sound p) (t i : ℕ) : countAt p t i < 2^8 := by
  exact (HistSieve.count_cap (Nat.zero_lt_of_lt ok.qp) (atom_gap ok.dm ok.dq i) _ _).trans_lt (by decide)

theorem stripe_eq {edge wheel : ℕ→ℕ} (he : SmallTape edge) (hw : WheelTape wheel)
    (p : Spec) (ok : Sound p) (j : ℕ) (low : p.base≤j) :
    Fast32.withFrame edge wheel p j =
      plane 8 (p.q-1) 4096 (fun t i => countAt p t (j+i)) := by
  let a := fun i => small (p.d*(j+i))
  have am : Monotone a := fun i k h => small_mono (Nat.mul_le_mul_left _ (Nat.add_le_add_left h j))
  have ag (i : ℕ) : a (i+1)-a i≤250*p.q := by
    simp only [a,← Nat.add_assoc]
    exact atom_gap ok.dm ok.dq _
  have av (i : ℕ) : a i < 2^32 := small_fit _
  have qp := Nat.zero_lt_of_lt ok.qp
  have fed := feed_eq hw a am (min_le_left _ _) (fun i => (ag i).trans (Nat.mul_le_mul_left _ ok.sm))
  have ht : Fits 32 (4096+1) a := fun i _ => av _
  have first : take 32 (packed 32 (4096+1) a) = a 0 := by
    have r := get_eq _ ht (show 0<4096+1 by decide)
    rw [atW,Nat.mul_zero] at r
    simpa only [show ∀ x, Nat.shiftRight x 0=x from fun _ => Nat.shiftRight_zero] using r
  have last : Nat.shiftRight (packed 32 (4096+1) a) 131072 = a 4096 := by
    have r := drop_chunk (s:=4096) (len:=1) _ ht rfl
    change packed 32 (4096+1) a >>> (32*4096) = _
    rw [r]
    simp [packed,word]
  have orig := ok.base.trans (Nat.mul_le_mul_left p.d low)
  have scan : scanRows p.q 7 (a 0) (packed 32 (4096+1) a) (HistSieve.bytes (a 0) (a 4096-a 0)) =
      packed (8*p.q) 4096 (row p.q a) := scan_eq qp 7 a av am ag
  have each (i : ℕ) (_ : i < 4096) : Fits 8 p.q (cells p.q a i) :=
    fun t _ => (HistSieve.count_cap qp (ag i) (a i) t).trans_lt (by decide)
  rw [Fast32.withFrame,strict_eq,frame_eq he orig ok.dp ok.dm]
  dsimp only
  rw [first,last,strict_eq,fed,strict_eq,fast_correct,scan]
  have eq : convertRows p (packed (8*p.q) 4096 (row p.q a)) = plane 8 (p.q-1) 4096 (fun t i => cells p.q a i (unitAt p t)) := convert_eq p ok _ each
  rw [eq]
  apply plane_eq
  intro c _ i _
  simp only [cells,countAt,a,Nat.add_assoc]

end Astra.Law
end

section
/- Apache License 2.0. Based on the Astra pilot with @wanyank packed words.
Codex, 2026-12-12. Modified to transport each recorded input into any coefficient width and add empty overlap lanes. -/

namespace Astra.Law
open PrimePowerAP Packing WordOps Finset Store

theorem rootSmall : SmallTape Store.edges := by
  exact view bankSmall (by decide) (by rw [pins32]; decide) (by decide)

theorem rootWheel : WheelTape bankWheel.get := wheel_view _

theorem readPlane {w h m t : ℕ} (f : ℕ→ℕ→ℕ) (fit : ∀ c < h, Fits w m (f c))
    (ht : t < h) : atW (w*m) t (plane w h m f) = packed w m (f t) :=
  get_eq _ (fun i hi => packed_lt _ _ _ (fit i hi)) ht

theorem zip2 {w h n : ℕ} (f : ℕ→ℕ→ℕ)
    (fit : ∀ c < h, ∀ i, f c i < 2^w) :
    appendRows h (w*n) (plane w h n f) (plane w h n (fun c i => f c (n+i))) =
      plane w h (n+n) f := by
  have mf (t : ℕ) (ht : t<h) : Fits w n (f t) := fun i _ => fit t ht i
  have nf (t : ℕ) (ht : t<h) : Fits w n (fun j => f t (n+j)) := fun i _ => fit t ht _
  rw [appendRows,flat_eq,←Nat.mul_add]
  apply pack_congr
  intro i hi
  rw [readPlane _ mf hi,readPlane _ nf hi,append]

theorem zip_all (h w m : ℕ) (f : ℕ→ℕ→ℕ) (fit : ∀ c < h, ∀ i, f c i < 2^w)
    (op : ℕ→ℕ) (ok : ∀ j, op j = plane w h m (fun c i => f c (m*j+i))) (d s : ℕ) :
    zip h (w*m) op d s = plane w h (m*2^d) (fun c i => f c (m*s+i)) := by
  induction d generalizing s with
  | zero => simpa [zip] using ok s
  | succ d ih =>
    have r : (fun c i => f c (m*(s+2^d)+i)) = (fun c i => f c (m*s+(m*2^d+i))) := by
      simp only [Nat.mul_add,Nat.add_assoc]
    have h2 : m*2^(d+1) = m*2^d + m*2^d := by rw [pow_succ,← Nat.mul_assoc,Nat.mul_two]
    rw [zip,strict_eq,strict_eq,ih,ih,r,Nat.mul_assoc,h2]
    exact zip2 _ (fun c hc i => fit c hc _)

noncomputable def onePower (p : Spec) (t i : ℕ) := countAt p t (p.base+i)

theorem actual_eq {p : Spec} (ok : Sound p) (d i : ℕ) :
    actual p d i = plane 8 (p.q-1) (4096*2^d) (fun c j => onePower p c (4096*i+j)) := by
  unfold actual Fast32.block
  apply zip_all (p.q-1) 8 4096 (onePower p) (fun c _ i => countBound p ok c (p.base+i))
  intro t
  have h := stripe_eq rootSmall rootWheel p ok (p.base+4096*t) (by omega)
  simpa only [onePower,Nat.add_assoc] using h

theorem general_spread (d v w x : ℕ) (ok : v≤w) :
    Astra.spread d v w 0 x = 0 := by
  induction x with
  | zero => rfl
  | succ k ih =>
    have h (m r : ℕ) : spring v w m r 0 = 0 := by
      simp [spring]
    rw [Astra.spread,h,ih]

theorem batch_order {p : Spec} {a b : ℕ} (v : Batch p a b) : a≤b := by
  induction v with
  | node => exact Nat.le_add_right _ _
  | join l r x y => exact x.trans y

theorem batch_eq {p : Spec} (ok : Sound p) {w t : ℕ} (hw : 8≤w) (ht : t < p.q-1)
    {a b : ℕ} (v : Batch p a b) :
    v.load w t = packed w (4096*(b-a)) (fun j => onePower p t (4096*a+j)) := by
  induction v with
  | node i d v =>
    let f := fun t j => onePower p t (4096*i+j)
    have each (c : ℕ) (_ : c<p.q-1) : Fits 8 (4096*2^d) (f c) :=
      fun j _ => countBound _ ok _ _
    have eq : atW (32768*2^d) t v.val = packed 8 (4096*2^d) (f t) := by
      rw [v.property,actual_eq ok,show 32768*2^d=8*(4096*2^d) by omega]
      exact readPlane _ each ht
    rw [Batch.load,strict_eq,eq, Nat.add_sub_cancel_left]
    split
    · subst w; rfl
    · have size : 4096*2^d=2^(12+d) := by rw [pow_add]; rfl
      have fx := each t ht
      rw [size] at fx ⊢
      have hh := spread_eq (by decide : 0<8) hw (12+d) _ fx
      split
      next hz => rw [←hh,hz,general_spread _ _ _ _ hw]
      next => exact hh
  | @join a b c l r il ir =>
    have al := batch_order l
    have br := batch_order r
    have eq : 4096*(c-a) = 4096*(b-a)+4096*(c-b) := by omega
    rw [Batch.load,strict_eq,strict_eq,il,ir,eq]
    apply append'
    · exact fun _ _ => rfl
    · exact fun i _ => congrArg (onePower p t) (by omega)

theorem pad {h m b : ℕ} (le : h ≤ m) (f : ℕ→ℕ) :
    word b m (fun c => if c<h then f c else 0) = word b h f := by
  unfold word
  simp only [ite_mul,zero_mul,← sum_filter]
  have he : (range m).filter (fun c => c<h) = range h := by ext; simp; omega
  rw [he]

noncomputable def plate (w h m : ℕ) (f : ℕ→ℕ→ℕ) : ℕ :=
  packed (w*(2*m)) h (fun c => packed w m (f c))

theorem batchRead_eq {p : Spec} (ok : Sound p) {w : ℕ} (hw : 8≤w)
    {a b : ℕ} (v : Batch p a b) :
    batchRead v w = plate w (p.q-1) (4096*(b-a)) (fun t j => onePower p t (4096*a+j)) := by
  have inside : p.q-1 ≤ 2^p.band := (Nat.sub_le _ _).trans ok.cap
  rw [batchRead,tree_eq]
  simp only [Nat.zero_add]
  refine (pad (b:=2^(w*(8192*(b-a)))) inside (fun t => v.load w t)).trans ?_
  rw [plate,show 8192*(b-a)=2*(4096*(b-a)) by omega]
  apply pack_congr
  exact fun t ht => batch_eq ok hw ht v

theorem source_eq {p : Spec} (ok : Sound p) {w : ℕ} (hw : 8≤w)
    (n i : ℕ) (v : Batch p (n*i) (n*(i+1))) :
    panel n i v w = plate w (p.q-1) (4096*n)
      (fun t j => onePower p t (4096*n*i+j)) := by
  rw [panel,ite_eq_right (not_lt.mpr hw),batchRead_eq ok hw]
  rw [Nat.mul_succ,Nat.add_sub_cancel_left,Nat.mul_assoc 4096 n i]

end Astra.Law
end

section
/- Apache License 2.0. Based on the Astra Mass lemma, @wanyank packed words and @albertlong007.
Codex, 2026-12-12. Modified to bound the full carry around a cyclic period and prove exactness from four digit stripes. -/

namespace Astra.Law
open PrimePowerAP Finset Packing WordOps

theorem sumUp_eq (f : ℕ→ℕ) (n : ℕ) : sumUp f n = total f n := by
  induction n with
  | zero => simp [sumUp,total]
  | succ n ih => rw [sumUp,strict_eq,ih]; exact (sum_range_succ f n).symm

theorem group_sum {M : Type} [AddCommMonoid M] (w n : ℕ) (f : ℕ→M) :
    (∑ i ∈ range (w*n), f i) = ∑ j ∈ range n, ∑ r ∈ range w, f (w*j+r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

theorem pick_eq {w b n r : ℕ} (hw : 0<w) (hr : r<b) (f : ℕ→ℕ) (hf : Fits w (b*n) f) :
    pickDigits w b n r (packed w (b*n) f) = packed (w*b) n (fun j => f (b*j+r)) := by
  let g := fun j => packed w b (fun v => f (b*j+v))
  have blockfit (i : ℕ) (hi : i<n) : Fits w b (fun v => f (b*i+v)) := by
    intro v hv
    have bd := Nat.mul_le_mul_left b hi
    rw [Nat.mul_succ] at bd
    exact hf _ (by omega)
  have gf : Fits (w*b) n g := fun i hi => packed_lt w b _ (blockfit i hi)
  have hp := Nat.mul_le_mul_left w hr
  rw [Nat.mul_succ] at hp
  have pos : 0 < w*b := Nat.mul_pos hw (by omega)
  rw [regroup]
  change LaneTools.slice (w*b) n (w*r) w (packed (w*b) n g) = _
  rw [LaneTools.slice_eq pos _ _ _ gf hp]
  apply pack_congr
  intro i hi
  exact lane_word w b _ (blockfit i hi) hr

theorem four_eq {w n : ℕ} (pos : 0<w) (cap : n*(2^w-1)<2^(w*4)-1)
    (f : ℕ → ℕ) (fit : Fits w (4*n) f) :
    mass4 w n (packed w (4*n) f) = total f (4*n) := by
  rw [mass4,sumUp_eq,total,total,group_sum,sum_comm (s:=range n)]
  apply sum_congr rfl
  intro r hr
  rw [pick_eq pos (mem_range.mp hr) f fit,Astra.mask,Nat.one_shiftLeft]
  have small : total (fun j => f (4*j+r)) n < 2^(w*4)-1 := by
    have := mem_range.mp hr
    exact (total_cap (fun i hi => Nat.le_pred_of_lt (fit (4*i+r) (by omega)))).trans_lt cap
  exact Eq.trans (word_mod _ _ _) (Nat.mod_eq_of_lt small)

def digit (b z i : ℕ) := (z/b^i) % b

theorem repack (b n z : ℕ) : word b n (digit b z) = z % b^n := by
  induction n with
  | zero => simp [word,Nat.mod_one]
  | succ n ih =>
    change (∑ i ∈ range (n+1), digit b z i * b^i) = _
    rw [sum_range_succ]
    change word b n (digit b z) + digit b z n*b^n = _
    rw [ih,pow_succ,digit,Nat.mul_comm (_ % _) (b^n)]
    exact (Nat.mod_mul ..).symm

def weigh (b n z : ℕ) := total (digit b z) n

theorem mass4_eq {w n z : ℕ} (pos : 0<w) (cap : n*(2^w-1)<2^(w*4)-1)
    (short : z < (2^w)^(4*n)) : mass4 w n z = weigh (2^w) (4*n) z := by
  have fit : Fits w (4*n) (digit (2^w) z) := fun i _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  have h := four_eq pos cap _ fit
  unfold packed at h
  rw [repack,Nat.mod_eq_of_lt short] at h
  exact h

theorem weight_succ (b n z : ℕ) :
    weigh b (n+1) z = z % b + weigh b n (z/b) := by
  rw [weigh,total,sum_range_succ',weigh,total]
  simp only [digit,pow_zero,Nat.div_one,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm b]
  omega

theorem word_cons (b n : ℕ) (f : ℕ→ℕ) :
    word b (n+1) f = f 0 + b * word b n (fun i => f (i+1)) := by
  rw [Nat.add_comm n,Packing.split]
  simp [word,Nat.add_comm]

theorem total_cons (n : ℕ) (f : ℕ→ℕ) :
    total f (n+1) = f 0 + total (fun i => f (i+1)) n := by
  unfold total
  rw [sum_range_succ',Nat.add_comm]

theorem noncarry {b : ℕ} (hb : 1<b) (n : ℕ) (f : ℕ→ℕ) (c : ℕ) :
    weigh b n (c + word b n f) + (c + word b n f)/b^n ≤ c + total f n ∧
    (0<n → weigh b n (c + word b n f) + b*((c+word b n f)/b^n) ≤ c+total f n) ∧
    (weigh b n (c+word b n f) = c+total f n → ∀ i<n, f i < b) := by
  induction n generalizing c f with
  | zero => simp [weigh,word,total]
  | succ n ih =>
    let g := fun i => f (i+1)
    let t := c+f 0
    let q := t/b
    have bp : 0<b := by omega
    have spl : c + word b (n+1) f = t+b*word b n g := by
      rw [word_cons,←Nat.add_assoc]
    have rm := Nat.mod_add_div t b
    have q2 : 2*q ≤ b*q := Nat.mul_le_mul_right q hb
    obtain ⟨sum,more,eqn⟩ := ih g q
    rw [total_cons,← Nat.add_assoc c (f 0),spl,weight_succ,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ bp,pow_succ',
        ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ bp]
    change t % b+weigh b n (q+word b n g)+(q+word b n g)/b^n≤t+total g n ∧
      (0<n+1 → t % b+weigh b n (q+word b n g)+b*((q+word b n g)/b^n)≤t+total g n) ∧
      (t % b+weigh b n (q+word b n g)=t+total g n → ∀ i<n+1, f i < b)
    change t % b+b*q=t at rm
    refine ⟨by omega,?_,?_⟩
    · intro _
      cases n with
      | zero => simpa [weigh,total,word] using rm.le
      | succ n => have e := more (by omega); omega
    · intro h i hi
      have bound := (Nat.le_add_right _ _).trans sum
      have zero : q=0 := by omega
      have he : weigh b n (q+word b n g)=q+total g n := by omega
      cases i with
      | zero =>
        rw [zero,Nat.mul_zero] at rm
        have small := Nat.mod_lt t bp
        exact (Nat.le_add_left _ _).trans_lt (show c+f 0 < b by change t<b; omega)
      | succ i => exact eqn he i (by omega)

def Wrapped (bits raw ideal : ℕ) : Prop :=
  ∃ l h : ℕ, raw=l+2^bits*h ∧ ideal=l+h

theorem Wrapped.zero (bits : ℕ) : Wrapped bits 0 0 := ⟨0,0,by simp⟩
theorem Wrapped.add {bits x y X Y : ℕ} (u : Wrapped bits x X) (v : Wrapped bits y Y) :
    Wrapped bits (x+y) (X+Y) := by
  obtain ⟨l,h,rfl,rfl⟩ := u
  obtain ⟨m,k,rfl,rfl⟩ := v
  exact ⟨l+m,h+k,by ring,by ring⟩

theorem Wrapped.sum {α : Type} (s : Finset α) {bits : ℕ} (f g : α→ℕ)
    (h : ∀ i ∈ s, Wrapped bits (f i) (g i)) :
    Wrapped bits (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Wrapped.zero bits
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem wrapped_digits {w n raw : ℕ} (wp : 0<w) (np : 0<n) (f : ℕ→ℕ)
    (equiv : Wrapped (w*n) raw (packed w n f))
    (lim : wrapAt (w*n) raw < (2^w)^n)
    (test : weigh (2^w) n (wrapAt (w*n) raw) = total f n) :
    wrapAt (w*n) raw = packed w n f ∧ Fits w n f := by
  obtain ⟨l,h,er,ep⟩ := equiv
  let b := 2^w
  let B := b^n
  let c := l/B
  let z := wrapAt (w*n) raw
  have bp : 1<b := Nat.one_lt_two_pow_iff.mpr wp.ne'
  have bp' : 0<B := Nat.pow_pos (by omega)
  have e : z = l % B + (c+h) := by
    unfold z wrapAt
    change take (w*n) raw + (raw >>> (w*n)) = _
    rw [low_eq,Nat.shiftRight_eq_div_pow,er,pow_mul]
    exact congrArg₂ (·+·) (Nat.add_mul_mod_self_left l B h) (Nat.add_mul_div_left l h bp')
  have carry : c+packed w n f=z+B*c := by
    rw [ep,e]
    have a : l % B+B*c=l := Nat.mod_add_div l B
    omega
  have r := noncarry bp n f c
  have hm : weigh b n (z+B*c)=total f n := by
    unfold weigh
    apply Eq.trans _ test
    apply sum_congr rfl
    intro i hi
    have small := mem_range.mp hi
    have p : b^i*b ∣ B := by rw [←pow_succ]; exact pow_dvd_pow b small
    obtain ⟨d,hd⟩ := p
    unfold digit
    rw [hd,Nat.mul_assoc,Nat.mul_assoc,Nat.add_mul_div_left _ _ (by exact Nat.pow_pos (by omega))]
    exact Nat.add_mul_mod_self_left _ _ _
  change c+word b n f=z+b^n*c at carry
  rw [carry,Nat.add_mul_div_left _ _ bp',Nat.div_eq_of_lt lim,zero_add,hm] at r
  have extra := r.2.1 np
  have twice : 2*c≤b*c := Nat.mul_le_mul_right c bp
  have zero : c=0 := by omega
  rw [zero,zero_add,Nat.mul_zero,add_zero] at carry
  refine ⟨carry.symm,?_⟩
  apply (noncarry bp n f 0).2.2
  rw [zero_add,zero_add,carry]
  exact test

end Astra.Law
end

section
/- Apache License 2.0. Based on the Astra cyclic ring proof and @hansontang group encoding.
Codex, 2026-12-12. Modified to track complete residue and coefficient pairs through the unnormalized product. -/

namespace Astra.Law
open PrimePowerAP Packing WordOps Finset
abbrev Field := ℕ → ℕ → ℕ
def diff (h c r : ℕ) := (c+h-r) % h

def rectMul (h m : ℕ) (f g : Field) (c i : ℕ) :=
  ∑ r ∈ range h, ∑ x ∈ range m,
    if x ≤ i ∧ i-x < m then f r x * g (diff h c r) (i-x) else 0

theorem perm_iff {h c r t : ℕ} (hr : r<h) (ht : t<h) (hc : c<h) :
    diff h c r = t ↔ (r+t) % h=c := by
  have add (x y : ℕ) (hx : x<h) (hy : y<h) :
      (x+y) % h=if x+y<h then x+y else x+y-h := by
    split
    next he => exact Nat.mod_eq_of_lt he
    next he => rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  unfold diff
  rw [add _ _ hr ht]
  by_cases hh : r≤c
  · rw [show c+h-r=(c-r)+h by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    split <;> omega

theorem residues_sum {h r : ℕ} (hr : r<h) (f : ℕ → ℕ → ℕ) :
    ∑ c ∈ range h, f c (diff h c r) = ∑ t ∈ range h, f ((r+t) % h) t := by
  calc
    _ = ∑ c ∈ range h, ∑ t ∈ range h, if (r+t) % h=c then f c t else 0 := by
      apply sum_congr rfl
      intro c hc
      have eq : ∀ t ∈ range h, (if (r+t) % h=c then f c t else 0) =
          (if diff h c r=t then f c t else 0) := fun t ht => by
        simp only [perm_iff hr (mem_range.mp ht) (mem_range.mp hc)]
      rw [sum_congr rfl eq,sum_ite_eq]
      exact (ite_eq_left (mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_of_lt hr)))).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t ht
      rw [sum_ite_eq]
      exact ite_eq_left (mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_of_lt hr)))

theorem spatial_sum {m x : ℕ} (hx : x < m) (f : ℕ → ℕ → ℕ) :
    ∑ i ∈ range (2*m), (if x ≤ i ∧ i-x < m then f i (i-x) else 0) =
    ∑ y ∈ range m, f (x+y) y := by
  rw [← sum_filter]
  symm
  apply sum_bij' (fun y _ => x+y) (fun i _ => i-x)
  · intro y hy
    simp at hy ⊢
    omega
  · intro i hi
    simp at hi ⊢
    omega
  · intro y _
    omega
  · intro i hi
    simp at hi
    omega
  · intro y hy
    simp

theorem rectMul_sum (h m : ℕ) (f g W : Field) :
    (∑ c ∈ range h, ∑ i ∈ range (2*m), rectMul h m f g c i * W c i) =
    ∑ r ∈ range h, ∑ x ∈ range m, ∑ t ∈ range h, ∑ y ∈ range m,
      f r x * g t y * W ((r+t) % h) (x+y) := by
  simp only [rectMul,sum_mul,ite_mul,zero_mul]
  conv_lhs =>
    arg 2; ext c; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  conv_lhs =>
    arg 2; ext c; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [residues_sum (mem_range.mp hr) (fun c t => ∑ i ∈ range (2*m),
    if x ≤ i ∧ i-x < m then f r x*g t (i-x)*W c i else 0)]
  apply sum_congr rfl
  intro t ht
  exact spatial_sum (mem_range.mp hx) (fun i y => f r x*g t y*W ((r+t) % h) i)

def size (h n : ℕ) (f : Field) := ∑ t ∈ range h, ∑ i ∈ range n, f t i

theorem rectMul_size (h m : ℕ) (f g : Field) :
    size h (2*m) (rectMul h m f g) = size h m f * size h m g := by
  have e := rectMul_sum h m f g (fun _ _ => 1)
  simp only [Nat.mul_one] at e
  rw [size,e,size,size]
  simp only [sum_mul]
  simp only [mul_sum]

theorem plane_sum (w h m : ℕ) (f : Field) :
    plane w h m f = ∑ c ∈ range h, ∑ i ∈ range m, f c i*(2^w)^(m*c+i) := by
  simp only [plane,packed,word,sum_mul]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro i _
  rw [pow_add,←pow_mul,←pow_mul,←pow_mul,Nat.mul_assoc]
  ring

theorem plate_sum (w h m : ℕ) (f : Field) :
    plate w h m f = ∑ c ∈ range h, ∑ i ∈ range m, f c i*(2^w)^(2*m*c+i) := by
  simp only [plate,packed,word,sum_mul]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro i _
  rw [pow_add,←pow_mul,←pow_mul,←pow_mul,Nat.mul_assoc]
  ring

theorem rectMul_wrapped (h m w : ℕ) (f g : Field) :
    Wrapped (w*(2*m*h)) (plate w h m f * plate w h m g)
      (plane w h (2*m) (rectMul h m f g)) := by
  rw [plate_sum,plate_sum,plane_sum,rectMul_sum h m f g (fun c i => (2^w)^(2*m*c+i))]
  simp only [sum_mul]
  simp only [mul_sum]
  apply Wrapped.sum
  intro r hr
  apply Wrapped.sum
  intro x hx
  apply Wrapped.sum
  intro t ht
  apply Wrapped.sum
  intro y hy
  have a := mem_range.mp hr
  have b := mem_range.mp ht
  rw [show f r x*(2^w)^(2*m*r+x)*(g t y*(2^w)^(2*m*t+y)) =
    f r x*g t y*(2^w)^(2*m*(r+t)+(x+y)) by
    rw [show 2*m*(r+t)+(x+y)=(2*m*r+x)+(2*m*t+y) by ring,pow_add];ring]
  by_cases hlt : r+t<h
  · rw [Nat.mod_eq_of_lt hlt]
    exact ⟨f r x*g t y*(2^w)^(2*m*(r+t)+(x+y)),0,by simp⟩
  · have shift : (r+t) % h=r+t-h := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have ex : 2*m*(r+t)+(x+y) = 2*m*h+(2*m*(r+t-h)+(x+y)) := by
      conv_lhs => rw [show r+t=h+(r+t-h) by omega]
      ring
    rw [shift,ex,pow_add,←pow_mul (2:ℕ) w (2*m*h)]
    refine ⟨0,f r x*g t y*(2^w)^(2*m*(r+t-h)+(x+y)),?_,by simp⟩
    ring

end Astra.Law
end

section
/- Apache License 2.0. Based on the Astra cyclic ring proof.
Codex, 2026-12-12. Modified to verify a complete variable width diagonal and all carries with a single integer test. -/

namespace Astra.Law
open PrimePowerAP Packing WordOps Finset
def serial (n : ℕ) (f : Field) (i : ℕ) := f (i/n) (i % n)

theorem serial_at {n : ℕ} (p : 0<n) (f : Field) (c j : ℕ) (hj : j<n) :
    serial n f (n*c+j)=f c j := by
  unfold serial
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ p,Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,zero_add]

theorem serial_plane {n : ℕ} (p : 0<n) (h w : ℕ) (f : Field) :
    plane w h n f = packed w (n*h) (serial n f) := by
  rw [regroup]
  symm
  apply pack_congr
  intro c hc
  exact pack_congr _ _ (fun i hi => serial_at p f c i hi)

theorem serial_total {n : ℕ} (p : 0<n) (h : ℕ) (f : Field) :
    size h n f = total (serial n f) (n*h) := by
  rw [total,group_sum]
  symm
  apply sum_congr rfl
  intro c _
  exact sum_congr rfl (fun i hi => serial_at p f c i (mem_range.mp hi))

def Bounded (w h n : ℕ) (f : Field) : Prop := ∀ c < h, Fits w n (f c)

theorem serialized {w h n : ℕ} (p : 0<n) (f : Field) :
    Fits w (n*h) (serial n f) ↔ Bounded w h n f := by
  constructor
  · intro hfit c hc j hj
    have b := Nat.mul_le_mul_left n hc
    rw [Nat.mul_succ] at b
    have := hfit (n*c+j) (by omega)
    rwa [serial_at p f c j hj] at this
  · intro hfit i hi
    have ih : i/n < h := (Nat.div_lt_iff_lt_mul p).mpr (by rw [Nat.mul_comm];exact hi)
    exact hfit _ ih _ (Nat.mod_lt i p)

theorem twice_sum (s : ℕ) (f : ℕ→ℕ) :
    (∑ i ∈ range (s+1), f i)+(∑ i ∈ range (s+1), f i) =
      ∑ i ∈ range (s+1), (f i+f (s-i)) := by
  rw [sum_add_distrib]
  have h := Finset.sum_range_reflect f (s+1)
  simp only [Nat.add_sub_cancel] at h
  rw [h]

theorem sProd_sum (s : ℕ) (same : Bool) (f g : ℕ→ℕ) (symm : same=true → g=f) :
    rawDot same f g s (s+1) = ∑ i ∈ range (s+1), f i*g (s-i) := by
  have sum (n : ℕ) : rawDot same f g s n = ∑ i ∈ range n, sProd same f g s i := by
    induction n with
    | zero => simp [rawDot]
    | succ n ih => rw [rawDot,strict_eq,strict_eq,ih,sum_range_succ]
  rw [sum]
  cases same with
  | false => simp [sProd]
  | true =>
    have eq := symm rfl
    subst g
    suffices ∀ x y : ℕ, x+x=y+y → x=y from by
      apply this
      rw [twice_sum,twice_sum]
      apply sum_congr rfl
      intro i hi
      have a := mem_range.mp hi
      have e : s-(s-i)=i := by omega
      simp only [sProd,if_true,e,Nat.shiftLeft_eq]
      rcases lt_trichotomy i (s-i) with h|h|h
      · rw [ite_eq_left h,ite_eq_right (by omega : ¬ s-i < i),ite_eq_right (by omega : ¬s-i=i)]
        ring
      · rw [←h]; simp
      · rw [ite_eq_right (by omega : ¬ i < s-i),ite_eq_right (by omega : ¬i=s-i),ite_eq_left h]
        ring
    intros;omega

def shard (m i : ℕ) (f : Field) : Field := fun c x => f c (m*i+x)
def diagonal (h m s : ℕ) (f g : Field) : Field :=
  fun c x => ∑ i ∈ range (s+1), rectMul h m (shard m i f) (shard m (s-i) g) c x
def volume (h m s : ℕ) (f g : Field) :=
  ∑ i ∈ range (s+1), size h m (shard m i f) * size h m (shard m (s-i) g)

theorem volume_eq (h m s : ℕ) (f g : Field) :
    volume h m s f g = size h (2*m) (diagonal h m s f g) := by
  conv_lhs => unfold volume; arg 2; ext i; rw [←rectMul_size]
  rw [size]
  simp only [size,diagonal]
  conv_rhs => arg 2; ext c; rw [sum_comm]
  rw [sum_comm (s:=range h) (t:=range (s+1))]

theorem plane_linear (h n s w : ℕ) (f : ℕ→Field) :
    plane w h n (fun c j => ∑ i ∈ range s, f i c j) =
    ∑ i ∈ range s, plane w h n (f i) := by
  simp only [plane_sum,sum_mul]
  conv_lhs => arg 2; ext c; rw [sum_comm]
  rw [sum_comm (s:=range h) (t:=range s)]

def Reads (h m w s : ℕ) (f : Field) (query : ℕ→ℕ→ℕ) :=
  ∀ i ≤ s, query i w = plate w h m (shard m i f)

theorem wrapped_sum {h m w s : ℕ} (same : Bool) {f g : Field} {x y : ℕ→ℕ→ℕ}
    (symm : same=true → y=x) (fx : Reads h m w s f x) (gy : Reads h m w s g y) :
    Wrapped (w*(2*m*h)) (rawDot same (fun i => x i w) (fun i => y i w) s (s+1))
      (plane w h (2*m) (diagonal h m s f g)) := by
  rw [sProd_sum _ _ _ _ (fun eq => by rw [symm eq])]
  have rewrite : plane w h (2*m) (diagonal h m s f g) = _ := plane_linear h (2*m) (s+1) w (fun i => rectMul h m (shard m i f) (shard m (s-i) g))
  rw [rewrite]
  apply Wrapped.sum
  intro i hi
  rw [fx i (by have := mem_range.mp hi;omega),gy _ (Nat.sub_le _ _)]
  exact rectMul_wrapped h m w _ _

def Room (w n : ℕ) : Prop := 0<w ∧ 0<n ∧ 4*(n/4)=n ∧ (n/4)*(2^w-1) < 2^(w*4)-1

theorem mass_sound {w n z v : ℕ} (room : Room w n) (ok : massOK w (n/4) z v = true) :
    z < (2^w)^n ∧ weigh (2^w) n z=v := by
  obtain ⟨wp,_,eq,cap⟩ := room
  obtain ⟨lim,success⟩ := Bool.and_eq_true_iff.mp ok
  have small : z < (2^w)^(4*(n/4)) := by
    have l : z >>> (w*(4*(n/4))) = 0 := beq_iff_eq.mp lim
    rw [Nat.shiftRight_eq_div_pow,pow_mul] at l
    exact (Nat.div_eq_zero_iff.mp l).resolve_left (Nat.pow_pos (Nat.two_pow_pos _)).ne'
  have vEq := (mass4_eq wp cap small).symm.trans (beq_iff_eq.mp success : mass4 w (n/4) z=v)
  rw [eq] at small vEq
  exact ⟨small,vEq⟩

theorem exactDiagonal {h m w s : ℕ} {same : Bool} {f g : Field} {x y : ℕ→ℕ→ℕ}
    (symm : same=true → y=x) (fx : Reads h m w s f x) (gy : Reads h m w s g y)
    (room : Room w (2*m*h))
    (ok : massOK w (2*m*h/4) (crossed same h m w s x y) (volume h m s f g) = true) :
    crossed same h m w s x y = plane w h (2*m) (diagonal h m s f g) ∧
      Bounded w h (2*m) (diagonal h m s f g) := by
  have h1 := wrapped_sum same symm fx gy
  have len : 0<2*m := Nat.pos_of_mul_pos_right room.2.1
  obtain ⟨z,e⟩ := mass_sound room ok
  rw [volume_eq,serial_total len,crossed,strict_eq] at e
  rw [serial_plane len] at h1
  rw [serial_plane len,← serialized len,crossed,strict_eq]
  rw [crossed,strict_eq] at z
  exact wrapped_digits room.1 room.2.1 _ h1 z e

end Astra.Law
end

section
/- Apache License 2.0. Based on @wanyank and @albertlong007 Task2ad0eab4 and the prime pilot.
Codex, 2026-12-12. Modified to identify the compressed count rows with the true tuple coefficients at rational grid rates. -/

namespace Astra.Law
open Finset Polynomial PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer
open PrimePowerAP.HistSieve PrimePowerAP.TileEdges Goldbach.PrimePilot.Group
theorem atom_lower {B : ℕ} (a : Atom B) : 43 ≤ value a := by
  have small : ∀ n : Fin 43, n.val.Coprime LogShort.wheel → n.val=1 := by decide +kernel
  by_contra! bad
  exact (Nat.ne_of_gt a.prop.1) (small ⟨value a,bad⟩ a.prop.2)

theorem logBin_mono (R : ℕ+) {u v : ℕ} (h : 0 < u) (le : u ≤ v) : logBin R u ≤ logBin R v := by
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast le)) (Nat.cast_nonneg _)

private theorem atom_cell_between {phi : ℕ → ℕ} {q a j B l u : ℕ} (ha : a < q)
    (char : ∀ m : ℕ, 0 < m → (1 < m ∧ m ≤ B ∧ phi m = j ↔ l < m ∧ m ≤ u)) :
    count q B (phi) 1 a j = countCell q l (u-l) a := by
  classical
  let T := univ.filter (fun t : Tuple B 1 => phi (value (t 0)) = j ∧ Nat.mod (value (t 0)) q = a)
  have mt (t : Tuple B 1) : t ∈ T ↔ phi (value (t 0)) = j ∧ Nat.mod (value (t 0)) q = a := by
    simp only [T,mem_filter,mem_univ,true_and]
  rw [count_tuples]
  have hr : Nat.mod a q = a := Nat.mod_eq_of_lt ha
  simp only [index,product,Fin.sum_univ_one,Fin.prod_univ_one,hr]
  rw [← card_filter]
  change T.card = (((range (u-l)).filter (fun i => (l+i+1).Coprime LogShort.wheel)).filter
    (fun i => Nat.mod (l+i+1) q = a)).card
  apply card_bij (fun (t : Tuple B 1) _ => value (t 0)-(l+1))
  · intro t ht
    obtain ⟨key,rem⟩ := (mt t).mp ht
    have bounds := (char _ (value_pos (t 0))).mp
      ⟨(t 0).prop.1,Nat.lt_succ_iff.mp (t 0).val.isLt,key⟩
    have eqn : l+(value (t 0)-(l+1))+1=value (t 0) := by omega
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
    · rw [eqn]
      exact (t 0).prop.2
    · rwa [eqn]
  · intro t ht v hv he
    have lt (z : Tuple B 1) (hj : phi (value (z 0)) = j) : l < value (z 0) :=
      ((char _ (value_pos (z 0))).mp ⟨(z 0).prop.1,Nat.lt_succ_iff.mp (z 0).val.isLt,hj⟩).1
    have h₁ := lt t ((mt t).mp ht).1
    have h₂ := lt v ((mt v).mp hv).1
    funext i
    obtain rfl : i=0 := Subsingleton.elim _ _
    exact Subtype.ext (Fin.ext (show value (t 0) = value (v 0) by omega))
  · intro i hi
    obtain ⟨hi,rem⟩ := mem_filter.mp hi
    obtain ⟨bound,hc⟩ := mem_filter.mp hi
    have ib := mem_range.mp bound
    obtain ⟨hp,cap,key⟩ := (char (l+i+1) (by omega)).mpr ⟨by omega,by omega⟩
    let a' : Atom B := ⟨⟨l+i+1,by omega⟩,hp,hc⟩
    refine ⟨fun _ => a',(mt _).mpr ⟨key,rem⟩,?_⟩
    change l+i+1-(l+1)=i
    omega


structure Aligned (p : Spec) (g : ResidueTable p.q) : Prop extends Sound p where
  order : g.count=p.q-1
  validG : g.Valid
  diffG : ∀ c r : Fin g.count, g.difference c.val r.val = diff g.count c.val r.val
  indexG : ∀ c : Fin g.count, unitAt p c.val = g.residue c.val
  mark : p.base=15775616/p.d

noncomputable def binOf (p : Spec) (n : ℕ) := logBin fine n/p.d
noncomputable def localKey (p : Spec) (n : ℕ) := binOf p n-p.base

noncomputable def series (p : Spec) (g : ResidueTable p.q) (k : ℕ) : Field :=
  fun c i => (g.polynomial 1000000000 (localKey p) k c).coeff i

def convSum (h : ℕ) (f g : Field) : Field := fun c j =>
  ∑ r ∈ range h, ∑ x ∈ range (j+1), f r x * g (diff h c r) (j-x)

variable {p : Spec} {g : ResidueTable p.q}

theorem series_conv (ok : Aligned p g) {c : ℕ} (hc : c<p.q-1) (a b i : ℕ) :
    series p g (a+b) c i = convSum (p.q-1) (series p g a) (series p g b) c i := by
  rw [← ok.order] at hc
  rw [series,g.convolution (B:=1000000000) (a:=a) (b:=b) ok.validG _ hc,finsetSum_coeff,
    convSum,← ok.order]
  apply sum_congr rfl
  intro r hr
  have hd : g.difference c r = diff g.count c r := ok.diffG ⟨c,hc⟩ ⟨r,mem_range.mp hr⟩
  rw [Polynomial.coeff_mul,hd]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => series p g a r x*series p g b (diff g.count c r) y) i

theorem index_exact (ok : Aligned p g) {k B : ℕ} (t : Tuple B k) :
    index (binOf p) t = k*p.base + index (localKey p) t := by
  have lb (a : Atom B) : p.base ≤ binOf p (value a) := by
    rw [ok.mark,←pins43]
    exact Nat.div_le_div_right (logBin_mono _ (by decide) (atom_lower a))
  unfold index localKey
  have eqn : ∑ i : Fin k, binOf p (value (t i)) =
      ∑ i : Fin k, (p.base + (binOf p (value (t i))-p.base)) :=
    sum_congr rfl fun i _ => (Nat.add_sub_cancel' (lb (t i))).symm
  rw [eqn,sum_add_distrib]
  simp

theorem series_eq (ok : Aligned p g) (k c i : ℕ) :
    series p g k c i = BinTransfer.count p.q 1000000000 (binOf p) k (g.residue c) (k*p.base+i) := by
  rw [series,g.coefficient,count_tuples,count_tuples]
  apply sum_congr rfl
  intro t _
  rw [index_exact ok t]
  simp only [Nat.add_left_cancel_iff]

theorem before (ok : Aligned p g) {k a i : ℕ} (hi : i<k*p.base) :
    BinTransfer.count p.q 1000000000 (binOf p) k a i=0 := by
  rw [count_tuples]
  apply sum_eq_zero
  intro t _
  rw [index_exact ok t]
  exact ite_eq_right (by intro h; omega)

theorem one_eq (ok : Aligned p g) {c : ℕ} (hc : c<p.q-1) (i : ℕ) :
    series p g 1 c i = onePower p c i := by
  have cid : unitAt p c = g.residue c := ok.indexG ⟨c,by rw [ok.order]; exact hc⟩
  rw [series_eq ok,Nat.one_mul,onePower,countAt,cid]
  apply atom_cell_between (Nat.mod_lt _ g.modulus)
  intro n hn
  let j := p.base+i
  have pos : 1 ≤ small (p.d*j) := by
    have hp : 1 < ideal fine (p.d*j) := by
      by_contra! le
      have h := (ideal_log (by decide : 0<1)).mp le
      have hi := ok.base.trans (Nat.mul_le_mul_left p.d (show p.base ≤ j by unfold j;omega))
      rw [show logBin fine 1 = 0 by simp [logBin]] at h
      omega
    unfold small tick;omega
  have jlo : tick (p.d*j) < n ↔ j ≤ binOf p n := by
    rw [tick_iff hn,binOf,Nat.le_div_iff_mul_le ok.dp,Nat.mul_comm]
  have jhi : tick (p.d*(j+1)) < n ↔ j+1 ≤ binOf p n := by
    rw [tick_iff hn,binOf,Nat.le_div_iff_mul_le ok.dp,Nat.mul_comm]
  change _ ∧ _ ∧ binOf p n = j ↔ small (p.d*j) < n ∧ n ≤ small (p.d*(j+1))
  unfold small at *
  omega

theorem after_end (ok : Aligned p g) {c : ℕ} (hc : c<p.q-1) {i : ℕ}
    (hi : 86919677 ≤ p.d*(p.base+i)) : series p g 1 c i = 0 := by
  have h := hi.trans (Nat.mul_le_mul_left p.d (Nat.le_succ _))
  rw [one_eq ok hc,onePower,countAt,small_after hi,small_after h]
  simp [HistSieve.countCell,HistSieve.active]

noncomputable def momentSum (u : ℕ) (f : ℕ→ℕ) (n : ℕ) := ∑ i ∈ range n, (u+i)*f i

theorem initial_sum (ok : Aligned p g) (k c n d : ℕ) :
    (∑ i ∈ range n, (i+d)*BinTransfer.count p.q 1000000000 (binOf p) k (g.residue c) i) =
      momentSum (k*p.base+d) (series p g k c) (n-k*p.base) := by
  let b := k*p.base
  by_cases hb : b ≤ n
  · have hz : (∑ i ∈ range b, (i+d)*BinTransfer.count p.q 1000000000 (binOf p) k (g.residue c) i)=0 :=
      sum_eq_zero fun i hi => by rw [before ok (mem_range.mp hi),mul_zero]
    conv_lhs => rw [show n=b+(n-b) by omega,sum_range_add,hz,zero_add]
    apply sum_congr rfl
    intro i _
    rw [series_eq ok]
    unfold b
    ring
  · rw [show n-k*p.base=0 by change n-b=0; omega]
    simp only [momentSum,range_zero,sum_empty]
    exact sum_eq_zero fun i hi => by rw [before ok ((mem_range.mp hi).trans (lt_of_not_ge hb)),mul_zero]
end Astra.Law
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to partition all spatial coefficients into exact overlapping block diagonals. -/

namespace Astra.Law
open PrimePowerAP Packing WordOps Finset
variable (h m n : ℕ) (f g : Field)
def locate (m s : ℕ) (F : Field) : Field := fun c i =>
  if m*s≤ i ∧ i< m*s+2*m then F c (i-m*s) else 0

def portion (h m : ℕ) (f g : Field) (s t r c x i : ℕ) :=
  if t≤ s ∧ m*s≤ i ∧ i< m*s+2*m ∧ x≤ i-m*s ∧ i-m*s-x< m then
    f r (m*t+x) * g (diff h c r) (m*(s-t)+(i-m*s-x)) else 0

theorem spread_partial {c i s : ℕ} (hs : s<n) :
    locate m s (diagonal h m s f g) c i =
      ∑ t ∈ range n, ∑ r ∈ range h, ∑ x ∈ range m, portion h m f g s t r c x i := by
  unfold locate diagonal rectMul shard portion
  split
  next ok =>
    rw [← sum_subset (show range (s+1) ⊆ range n from range_mono hs)]
    · apply sum_congr rfl
      intro t ht
      have le := Nat.le_of_lt_succ (mem_range.mp ht)
      simp only [le,ok.1,ok.2,true_and]
    · intro t _ ht
      have bad : ¬t≤ s := by simp at ht; omega
      simp [bad]
  next bad =>
    symm
    refine sum_eq_zero (fun t _ => sum_eq_zero (fun r _ => sum_eq_zero (fun x hx => ?_)))
    rw [ite_eq_right]
    tauto

theorem partial_sum {x i : ℕ} (mp : 0< m) (hx : x< m) (out : i< m*n) (t r c : ℕ) :
    ∑ s ∈ range n, portion h m f g s t r c x i =
      if m*t+x≤ i then f r (m*t+x) * g (diff h c r) (i-(m*t+x)) else 0 := by
  unfold portion
  have key (s : ℕ) :
      t≤ s ∧ m*s≤ i ∧ i< m*s+2*m ∧ x≤ i-m*s ∧ i-m*s-x< m ↔
        m*t+x≤ i ∧ (i-x)/m=s := by
    have e : (i-x)/m=s ↔ m*s ≤ i-x ∧ i-x < m*(s+1) := by
      rw [show (i-x)/m=s ↔ s≤(i-x)/m ∧ (i-x)/m< s+1 by omega,
        Nat.le_div_iff_mul_le mp,Nat.div_lt_iff_lt_mul mp,Nat.mul_comm s,Nat.mul_comm (s+1)]
    rw [e,Nat.mul_succ m s]
    have iff' : t≤ s ↔ m*t≤ m*s := (Nat.mul_le_mul_left_iff mp).symm
    rw [iff']
    clear iff' e
    constructor
    · rintro ⟨a,b,c,d,e⟩; exact ⟨by omega,by omega,by omega⟩
    · rintro ⟨a,b,c⟩
      have lim : m*t < m*(s+1) := by rw [Nat.mul_succ]; omega
      have key : t ≤ s := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left lim)
      exact ⟨Nat.mul_le_mul_left m key,by omega,by omega,by omega,by omega⟩
  split
  next yes =>
    have hi : (i-x)/m<n := (Nat.div_lt_iff_lt_mul mp).mpr (by rw [Nat.mul_comm];omega)
    rw [sum_eq_single_of_mem _ (mem_range.mpr hi)]
    · have all := (key ((i-x)/m)).mpr ⟨yes,rfl⟩
      rw [ite_eq_left all,Nat.mul_sub]
      have sub := Nat.mul_le_mul_left m all.1
      rw [show m*((i-x)/m)-m*t+(i-m*((i-x)/m)-x)=i-(m*t+x) by omega]
    · intro s _ notSame
      exact ite_eq_right fun hh => notSame ((key s).mp hh).2.symm
  next no =>
    apply sum_eq_zero
    intro s _
    exact ite_eq_right fun hh => no ((key s).mp hh).1

theorem partition {n m : ℕ} (mp : 0< m) {i : ℕ} (out : i< m*n) (c : ℕ) :
    (∑ s ∈ range n, locate m s (diagonal h m s f g) c i) = convSum h f g c i := by
  rw [sum_congr rfl (fun s hs => spread_partial h m n f g (c:=c) (i:=i) (mem_range.mp hs)),sum_comm]
  conv_lhs => arg 2; ext t; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  let term := fun u => f r u * g (diff h c r) (i-u)
  change _ = ∑ u ∈ range (i+1), term u
  have set : range (i+1) = (range (m*n)).filter (fun u => u≤ i) := by
    ext; simp;omega
  rw [set,sum_filter,group_sum]
  apply sum_congr rfl
  intro t ht
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  exact partial_sum h m n f g mp (mem_range.mp hx) out t r c
end Astra.Law
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to recover each guard from the positive response marker. -/

namespace Astra.Law
open PrimePowerAP Packing WordOps Finset

def reqLow (r : Route) (h m w x : ℕ) :=
  if r.left.bits=0 then 0 else prism ((h-1).log2+1) w m x
def reqHigh (r : Route) (h m w x : ℕ) :=
  if r.right.bits=0 then 0 else prism ((h-1).log2+1) w m (x >>> (w*m))

structure Checked (r : Route) (h m w x code : ℕ) : Prop where
  whole : massOK w (2*m*h/4) x r.total = true
  partialMass : (r.left.bits=0 ∨ massOK w (2*m*h/4) (reqLow r h m w x) r.lowMass = true)
  compacted : wideEnough (h*r.len) r.bits w (extract h m w r.skip r.len x) = true
  lo : r.low h m code = adjust w h m (reqLow r h m w x)
  hi : r.high h m code = adjust w h m (reqHigh r h m w x)
  eq : r.data h code = narrow h r.len r.bits w (extract h m w r.skip r.len x)
  mom : r.recorded h code = heads h m w r.skip x

theorem check_sound {r : Route} {h m w x v : ℕ} (hv : v = r.assemble h m w x) (pass : v≠0) :
    Checked r h m w x (v-1) := by
  rw [hv] at pass ⊢
  simp only [Route.assemble,strict_eq] at pass ⊢
  have l : (if r.left.bits=0 then 0 else prism ((h-1).log2+1) w m x)=reqLow r h m w x := rfl
  have u : (if r.right.bits=0 then 0 else prism ((h-1).log2+1) w m (x >>> (w*m)))=reqHigh r h m w x := rfl
  rw [l,u] at pass ⊢
  split at pass
  next hm =>
    rw [ite_eq_left hm]
    split at pass
    next hp =>
      rw [ite_eq_left hp]
      split at pass
      next hw =>
        rw [ite_eq_left hw]
        split at pass
        next all =>
          rw [ite_eq_left all,Nat.add_sub_cancel]
          simp only [Bool.or_eq_true,decide_eq_true_eq] at hp
          exact ⟨hm,hp,hw,all.1,all.2.1,all.2.2.1,all.2.2.2⟩
        next => exact (pass rfl).elim
      next => exact (pass rfl).elim
    next => exact (pass rfl).elim
  next => exact (pass rfl).elim

theorem accepted {h m w s v : ℕ} {same : Bool} {x y : ℕ→ℕ→ℕ} {r : Route}
    (hv : v = operate same h m w s x y r) (pass : v≠0) :
    Checked r h m w (crossed same h m w s x y) (v-1) := by
  rw [operate,strict_eq] at hv
  exact check_sound hv pass
end Astra.Law
end

section
/- Apache License 2.0. Based on the Astra prime encoding and @wanyank.
Codex, 2026-12-12. Modified to transport compact restricted rows with bounded temporary storage. -/

namespace Astra.Law
open PrimePowerAP WordOps Packing Finset

def extend (n : ℕ) (f : ℕ→ℕ) (x : ℕ) := if x<n then f x else 0

theorem extend_fit {w n : ℕ} {f : ℕ→ℕ} (fit : Fits w n f) (k : ℕ) : Fits w k (extend n f) := by
  intro i _
  rw [extend]
  split
  next lt => exact fit i lt
  next => exact Nat.two_pow_pos _

theorem capPow (n : ℕ) : n ≤ 2^((n-1).log2+1) := by
  rw [Nat.log2_eq_log_two]
  have e := Nat.lt_pow_succ_log_self (b:=2) (by decide) (n-1)
  omega

theorem compLen {w v d n : ℕ} (wp : 0<w) (vw : v≤w) (cp : n ≤ 2^d)
    (f : ℕ→ℕ) (fit : Fits v n f) :
    compact d w v (packed w n f) = packed v n f := by
  have l : packed w (2^d) (extend n f) = packed w n f := pad cp _
  have r : packed v (2^d) (extend n f) = packed v n f := pad cp _
  rw [← l,compact_eq _ _ _ wp vw _ (extend_fit fit _),r]

theorem growLen {w v d n : ℕ} (wp : 0<w) (vw : w≤v) (cp : n ≤ 2^d)
    (f : ℕ→ℕ) (fit : Fits w n f) :
    spread d w v (packed w n f) d = packed v n f := by
  have l : packed w (2^d) (extend n f) = packed w n f := pad cp _
  have r : packed v (2^d) (extend n f) = packed v n f := pad cp _
  rw [← l,spread_eq wp vw d _ (extend_fit fit _),r]

theorem sliceBand {w h d lo len : ℕ} (pos : 0<w) (cp : h≤2^d) (range : lo+len≤w)
    (f : ℕ→ℕ) (fit : Fits w h f) :
    Nat.land (Nat.shiftRight (packed w h f) lo) (pat w (Astra.mask len) d) =
    packed w h (fun j => take len (Nat.shiftRight (f j) lo)) := by
  have maskEq : pat w (Astra.mask len) d = WordOps.mask w (2^d) len := by
    rw [pat_eq,Astra.mask,Nat.one_shiftLeft,WordOps.mask_eq _ _ _ pos]
  have e : packed w (2^d) (extend h f) = packed w h f := pad cp _
  rw [maskEq,←e]
  let g := fun j => take len (Nat.shiftRight (f j) lo)
  have m : packed w (2^d) (extend h g) = packed w h g := pad cp _
  change LaneTools.slice w (2^d) lo len _ = packed w h g
  rw [LaneTools.slice_eq pos _ _ _ (extend_fit fit _) range,← m]
  apply pack_congr
  intro i _
  by_cases lt : i<h
  · rw [extend,extend,ite_eq_left lt,ite_eq_left lt]
    exact (low_eq _ _).symm
  · rw [extend,extend,ite_eq_right lt,ite_eq_right lt,Nat.zero_shiftRight]
    exact Nat.zero_mod _

def fragment (f : Field) (lo : ℕ) : Field := fun c i => f c (lo+i)

theorem fragment_bounded {w h n lo len : ℕ} {f : Field} (fit : Bounded w h n f)
    (b : lo+len≤n) : Bounded w h len (fragment f lo) :=
  fun c hc j hj => fit c hc _ (by omega)

theorem areaRead {w h n : ℕ} (wp : 0<w) (np : 0<n) {f : Field}
    (fit : Bounded w h n f) (lo len : ℕ) (b : lo+len≤n) :
    Nat.land (Nat.shiftRight (plane w h n f) (w*lo))
        (pat (w*n) (Astra.mask (w*len)) ((h-1).log2+1)) =
      packed (w*n) h (fun c => packed w len (fragment f lo c)) := by
  have loc := Nat.mul_le_mul_left w b
  rw [Nat.mul_add] at loc
  unfold plane
  rw [sliceBand (Nat.mul_pos wp np) (capPow h) loc _ (fun i hi => packed_lt _ _ _ (fit i hi))]
  apply pack_congr
  intro c hc
  exact subword _ (fit c hc) b

end Astra.Law
namespace Astra.Law
open PrimePowerAP Packing WordOps Finset Slicing

theorem smallPat_eq : Slicing.smallPat = Astra.pat := by
  funext w v d
  induction d with
  | zero => rfl
  | succ k ih => rw [smallPat,pat,strict_eq,ih]

theorem squeeze_eq (v x w k : ℕ) (wp : 0<w) :
    squeeze w v k x = compact k w v x := by
  induction k generalizing w v x with
  | zero => rfl
  | succ k ih =>
    rw [squeeze,strict_eq,strict_eq,ih _ _ _ (by omega),compact,foldStep,ite_eq_right (by omega),smallPat_eq]
    rfl

theorem little_eq {w v : ℕ} (wp : 0<w) (vw : v≤w) (d k : ℕ) (f : ℕ→ℕ)
    (fit : Fits v (2^(d+k)) f) :
    little d w v k (packed w (2^(d+k)) f) = packed v (2^(d+k)) f := by
  have zero (t : ℕ) : little d w v t 0=0 := by
    cases t
    · rw [little,squeeze_eq _ _ _ _ wp]
      have z (s : ℕ) : packed s (2^d) (fun _=>0) = 0 := by simp [packed,word]
      calc
        _ = compact d w v (packed w (2^d) (fun _=>0)) := congrArg _ (z w).symm
        _ = _ := (compact_eq d w v wp vw _ (fun _ _ => Nat.two_pow_pos _)).trans (z v)
    · rw [little,ite_eq_left rfl]
  have double (r t : ℕ) :
      little d w v (r+1) t = little d w v r (take (w*2^(d+r)) t) +
        (little d w v r (t >>> (w*2^(d+r))) <<< (v*2^(d+r))) := by
    by_cases hz : t=0
    · subst t
      simp only [show ∀ w, take w 0=0 from fun _ => Nat.zero_and _,Nat.zero_shiftRight,zero,
        Nat.zero_shiftLeft,Nat.add_zero]
    · rw [little,ite_eq_right hz,strict_eq,strict_eq]
      rfl
  induction k generalizing f with
  | zero => rw [little,squeeze_eq _ _ _ _ wp]; exact compact_eq _ _ _ wp vw f fit
  | succ k ih =>
    have e : 2^(d+(k+1))=2^(d+k)+2^(d+k) := by rw [← Nat.add_assoc,pow_succ,Nat.mul_two]
    rw [e] at fit ⊢
    have ff : Fits w (2^(d+k)+2^(d+k)) f :=
      fun i hi => (fit i hi).trans_le (Nat.pow_le_pow_right (by decide) vw)
    rw [double,take_chunk _ ff (Nat.le_add_right _ _),drop_chunk (len:=2^(d+k)) _ ff rfl,
        ih _ (fun i hi => fit i (hi.trans_le (Nat.le_add_right _ _))),
        ih _ (fun i hi => fit _ (Nat.add_lt_add_left hi _)),append]

theorem smallZip_eq {w v n : ℕ} (wp : 0<w) (vw : v≤w) (s : ℕ) (f : ℕ→ℕ) (fit : Fits v n f) :
    smallZip s n w v (packed w n f) = packed v n f := by
  let k := (n-1).log2+1
  have cap : n ≤ 2^(min s k+(k-s)) := by
    rw [show min s k+(k-s)=k by omega]
    exact capPow n
  have l : packed w (2^(min s k+(k-s))) (extend n f) = packed w n f := pad cap _
  have r : packed v (2^(min s k+(k-s))) (extend n f) = packed v n f := pad cap _
  rw [smallZip,← l,← r]
  exact little_eq wp vw _ _ _ (extend_fit fit _)

theorem gather_power {w n lo len : ℕ} (range : lo+len≤n)
    (d : ℕ) (f : Field) (fit : Bounded w (2^d) n f) :
    gather w n lo len d (plane w (2^d) n f) =
      plane w (2^d) len (fragment f lo) := by
  have zero (k : ℕ) : gather w n lo len k 0=0 := by
    cases k
    · simp [gather,cut]
    · rw [gather,ite_eq_left rfl]
  have double (k t : ℕ) :
      gather w n lo len (k+1) t = gather w n lo len k (take (w*n*2^k) t) +
        (gather w n lo len k (t >>> (w*n*2^k)) <<< (w*len*2^k)) := by
    by_cases hz : t=0
    · subst t
      simp only [show ∀ w, take w 0=0 from fun _ => Nat.zero_and _,Nat.zero_shiftRight,zero,
        Nat.zero_shiftLeft,Nat.add_zero]
    · rw [gather,ite_eq_right hz,strict_eq,strict_eq]
      rfl
  induction d generalizing f with
  | zero =>
    simp only [pow_zero,gather,plane]
    have one (w : ℕ) (a : ℕ→ℕ) : packed w 1 a = a 0 := by simp [packed,word]
    rw [one,one]
    exact subword _ (fit 0 (by decide)) range
  | succ k ih =>
    have e : 2^(k+1)=2^k+2^k := by rw [pow_succ,Nat.mul_two]
    rw [e] at fit ⊢
    have a : Bounded w (2^k) n f := fun c hc => fit c (by omega)
    have b : Bounded w (2^k) n (fun t => f (2^k+t)) := fun c hc => fit _ (by omega)
    have ff : Fits (w*n) (2^k+2^k) (fun c => packed w n (f c)) :=
      fun i hi => packed_lt _ _ _ (fit i hi)
    rw [double,plane,take_chunk _ ff (Nat.le_add_right _ _),drop_chunk (len:=2^k) _ ff rfl]
    change gather w n lo len k (plane w (2^k) n f) +
      (gather w n lo len k (plane w (2^k) n (fun t => f (2^k+t))) <<< (w*len*2^k)) = _
    rw [ih _ a,ih _ b]
    exact append _ _ _ _

def blank (h : ℕ) (f : Field) : Field := fun c i => if c<h then f c i else 0

theorem fill {h d : ℕ} (w m : ℕ) (cp : h≤2^d) (f : Field) :
    plane w (2^d) m (blank h f)=plane w h m f := by
  have cols : (fun c => packed w m (blank h f c)) =
      (fun c => if c<h then packed w m (f c) else 0) := by
    funext c
    by_cases hc : c<h
    · simp [blank,hc,packed,word]
    · simp [blank,hc,packed,word]
  rw [plane,cols]
  exact pad cp _

theorem blank_fit {h w n : ℕ} {f : Field} (p : Bounded w h n f) (d : ℕ) :
    Bounded w (2^d) n (blank h f) := by
  intro c _ i hi
  by_cases hc : c<h
  · simpa only [blank,ite_eq_left hc] using p c hc i hi
  · simpa only [blank,ite_eq_right hc] using Nat.two_pow_pos w

theorem gather_exact {w n lo len h : ℕ} (b : lo+len≤n) (f : Field) (fit : Bounded w h n f) :
    gather w n lo len ((h-1).log2+1) (plane w h n f) =
    plane w h len (fragment f lo) := by
  rw [← fill w n (capPow h),gather_power b _ _ (blank_fit fit _)]
  exact fill w len (capPow h) (fragment f lo)

end Astra.Law

namespace Astra.Law
open PrimePowerAP WordOps Packing Finset
theorem extract_eq {w h m : ℕ} (wp : 0<w) (mp : 0 < m) {f : Field}
    (fit : Bounded w h (2*m) f) (lo len : ℕ) (b : lo+len≤2*m) :
    extract h m w lo len (plane w h (2*m) f) = plane w h len (fragment f lo) := by
  unfold extract
  split
  next hz => subst len; simp [plane,packed,word]
  next => exact gather_exact b f fit

theorem lower_eq {w h m : ℕ} (wp : 0<w) (mp : 0< m) {f : Field} (fit : Bounded w h (2*m) f) :
    prism ((h-1).log2+1) w m (plane w h (2*m) f) = plate w h m f := by
  have e := areaRead wp (by omega) fit 0 m (by omega)
  rw [Nat.mul_zero,show ∀ x, Nat.shiftRight x 0=x from fun _ => Nat.shiftRight_zero] at e
  rw [show fragment f 0 = f by funext c i; simp [fragment]] at e
  unfold prism
  dsimp only
  rw [show 2*(w*m) = w*(2*m) by ring]
  exact e

theorem upper_eq {w h m : ℕ} (wp : 0<w) (mp : 0< m) {f : Field} (fit : Bounded w h (2*m) f) :
    prism ((h-1).log2+1) w m (plane w h (2*m) f >>> (w*m)) = plate w h m (fragment f m) := by
  unfold prism
  dsimp only
  rw [show 2*(w*m) = w*(2*m) by ring]
  exact areaRead wp (by omega) fit m m (by omega)

theorem digit_bound {w n v : ℕ} (wp : 0<w) {f : ℕ → ℕ} (fit : Fits w n f) (vw : v≤w)
    (ok : wideEnough n v w (packed w n f)=true) : Fits v n f := by
  have same : LaneTools.slice w n 0 v (packed w n f) = packed w n f := by
    rw [LaneTools.slice,Nat.shiftRight_zero]
    exact beq_iff_eq.mp ok
  rw [LaneTools.slice_eq wp 0 v f fit (by omega)] at same
  have hf : Fits w n (fun i => Nat.mod (f i >>> 0) (2^v)) :=
    fun i _ => (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) vw)
  intro i hi
  have he := congrArg (atW w i) same
  rw [get_eq _ hf hi,get_eq _ fit hi] at he
  exact he ▸ Nat.mod_lt _ (Nat.two_pow_pos _)

theorem reduced_data {w h n v : ℕ} (wp : 0<w) {f : Field} (fit : Bounded w h n f) (vw : v≤w)
    (ok : wideEnough (h*n) v w (plane w h n f)=true) :
    narrow h n v w (plane w h n f)=plane v h n f ∧ Bounded v h n f := by
  by_cases nz : n=0
  · subst n
    simp [narrow,plane,packed,word,Bounded,Fits]
  have np : 0<n := by omega
  rw [Nat.mul_comm h n,serial_plane np] at ok
  have hf := digit_bound wp ((serialized np f).mpr fit) vw ok
  refine ⟨?_,(serialized np f).mp hf⟩
  by_cases equal : v=w
  · subst v
    rw [narrow,ite_eq_right nz,ite_eq_left rfl]
  rw [narrow,ite_eq_right nz,ite_eq_right equal,Nat.mul_comm h n,serial_plane np,serial_plane np]
  exact smallZip_eq wp vw _ _ hf

end Astra.Law
end

section
/- Apache License 2.0. Based on @wanyank digit moments, @albertlong007 and the Astra pilot.
Codex, 2026-12-12. Modified to take absolute moments by four evaluations modulo a squared Mersenne number. -/

namespace Astra.Law
open PrimePowerAP Packing WordOps Finset
theorem oneTaylor (r i : ℕ) : (1+r)^i ≡ 1+i*r [MOD r*r] := by
  induction i with
  | zero => simp only [pow_zero,Nat.zero_mul,Nat.add_zero];rfl
  | succ i ih =>
    rw [pow_succ]
    refine (ih.mul_right (1+r)).trans ?_
    rw [show (1+i*r)*(1+r)=1+(i+1)*r+i*(r*r) by ring]
    exact Nat.add_mul_mod_self_right _ _ _

def m1 (f : ℕ→ℕ) (n : ℕ) := ∑ i ∈ range n, i*f i
def price (f : ℕ→ℕ) (n : ℕ) := total f n + 2^80*m1 f n

set_option maxRecDepth 16384 in
theorem stat_exact {n : ℕ} (f : ℕ→ℕ) (low : total f n < 2^80-1) (high : m1 f n < 2^80-1) :
    let r := 2^80-1
    Nat.mod (packed 80 n f) (r*r) = total f n + r*m1 f n := by
  intro r
  have e : packed 80 n f ≡ total f n + r*m1 f n [MOD r*r] := by
    have rr : 2^80=1+r := by unfold r; decide
    change word (2^80) n f ≡ _ [MOD r*r] 
    rw [rr]
    rw [word]
    calc
      _ ≡ ∑ i ∈ range n, f i*(1+i*r) [MOD r*r] := Nat.ModEq.sum fun i _ => (oneTaylor r i).mul_left _
      _ = _ := by
        simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib,m1,total,mul_sum]
        congr 1
        apply sum_congr rfl
        intro i hi
        ring
  have bound : total f n + r*m1 f n < r*r := by
    have h : r*(m1 f n+1) ≤ r*r := Nat.mul_le_mul_left _ high
    rw [Nat.mul_succ] at h
    change total f n < r at low
    omega
  exact Eq.trans e (Nat.mod_eq_of_lt bound)

theorem limits {n : ℕ} (f : ℕ→ℕ) (sm : n≤16777216) (fit : Fits 20 n f) :
    total f n < 2^80-1 ∧ m1 f n < 2^80-1 := by
  constructor
  · have a := total_cap (fun i hi => (fit i hi).le)
    omega
  · have e := total_cap (f:=fun i => i*f i) (n:=n)
      (fun i hi => Nat.mul_le_mul (hi.le.trans sm) (fit i hi).le)
    exact e.trans_lt (by omega)

theorem price_lt {n : ℕ} (f : ℕ→ℕ) (sm : n≤16777216) (fit : Fits 20 n f) : price f n < 2^160 := by
  obtain ⟨a,b⟩ := limits f sm fit
  rw [price]
  omega

theorem fourMoment {n : ℕ} (f : ℕ→ℕ) (sm : 4*n≤16777216) (fit : Fits 20 (4*n) f) :
    strideMoment 20 (4*n) (packed 20 (4*n) f) = price f (4*n) := by
  have code : price f (4*n) = ∑ i ∈ range (4*n), (f i + i*f i*2^80) := by
    simp only [price,total,m1,sum_add_distrib,sum_mul]
    rw [Nat.mul_comm (2^80),sum_mul]
  unfold strideMoment
  dsimp only
  rw [show (4*n+3)/4=n by omega,sumUp_eq,total,code,group_sum,sum_comm (s:=range n)]
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  let g := fun j => f (4*j+i)
  have strip : Nat.land (Nat.shiftRight (packed 20 (4*n) f) (20*i))
      (Astra.ones (4*20) n*Astra.mask 20) = packed 80 n g := pick_eq (by decide) lt f fit
  have ok : Fits 20 n g := fun j hj => fit _ (by omega)
  obtain ⟨a,b⟩ := limits g (by omega) ok
  let r := 2^80-1
  have rt : Astra.mask (20*4) = r := by rfl
  have rp : 0<r := by decide
  have low : Nat.mod (total g n+r*m1 g n) r=total g n :=
    (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt a)
  rw [strip,rt,stat_exact g a b]
  change Nat.mod (total g n+r*m1 g n) r +
    ((4*((total g n+r*m1 g n)/r)+i*Nat.mod (total g n+r*m1 g n) r) <<< 80) = _
  rw [low,Nat.add_mul_div_left _ _ rp,Nat.div_eq_of_lt a,zero_add,Nat.shiftLeft_eq]
  simp only [total,m1,g,mul_sum,sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem stride_eq {n : ℕ} (f : ℕ→ℕ) (sm : n≤16000000) (fit : Fits 20 n f) :
    strideMoment 20 n (packed 20 n f) = price f n := by
  let k := (n+3)/4
  have le : n ≤ 4*k := by unfold k; omega
  have same : packed 20 n f = packed 20 (4*k) (extend n f) := (pad le _).symm
  have pr : price (extend n f) (4*k) = price f n := by
    have e : (range (4*k)).filter (fun j => j<n) = range n := by ext;simp;omega
    simp only [price,total,m1,extend,mul_ite,mul_zero,←sum_filter,e]
  rw [same,←pr,← fourMoment _ (by unfold k;omega) (extend_fit fit _)]
  simp only [strideMoment,show (4*k+3)/4=k by omega,show (n+3)/4=k from rfl]

theorem readStats {n m k : ℕ} (f : Field) (len : n ≤ m) (sm : n≤16000000)
    (fit : Bounded 20 (2^k) m f) :
    pairsMoment 20 m n k (plane 20 (2^k) m f) =
      packed 160 (2^k) (fun c => price (f c) n) := by
  have zero (r : ℕ) : pairsMoment 20 m n r 0 = 0 := by
    cases r with
    | zero =>
      rw [pairsMoment,show take (20*n) 0 = 0 from Nat.zero_and _]
      have q : packed 20 n (fun _=>0) = 0 := by simp [packed,word]
      rw [← q,stride_eq _ sm (fun _ _ => by decide)]
      simp [price,m1,total,q]
    | succ => rw [pairsMoment,ite_eq_left rfl]
  have recur (x d : ℕ) :
      pairsMoment 20 m n (d+1) x =
        pairsMoment 20 m n d (take (20*m*2^d) x) +
        (pairsMoment 20 m n d (x >>> (20*m*2^d)) <<< (160*2^d)) := by
    by_cases hz : x=0
    · subst x
      simp only [show ∀ w, take w 0=0 from fun w => Nat.zero_and _,Nat.zero_shiftRight,
        zero,Nat.zero_shiftLeft,Nat.add_zero]
    · rw [pairsMoment,ite_eq_right hz,strict_eq,strict_eq]
      rfl
  induction k generalizing f with
  | zero =>
    rw [pow_zero,pairsMoment,plane]
    have one (w : ℕ) (g : ℕ→ℕ) : packed w 1 g = g 0 := by simp [packed,word]
    rw [one,one,take_chunk _ (fit 0 (by decide : 0<1)) len]
    exact stride_eq _ sm (fun i hi => fit 0 (by decide) i (hi.trans_le len))
  | succ k ih =>
    have e : 2^(k+1)=2^k+2^k := by rw [pow_succ,Nat.mul_two]
    rw [e] at fit ⊢
    have a : Bounded 20 (2^k) m f := fun c hc => fit c (by omega)
    have b : Bounded 20 (2^k) m (fun t => f (2^k+t)) := fun c hc => fit _ (by omega)
    have ff : Fits (20*m) (2^k+2^k) (fun c => packed 20 m (f c)) :=
      fun i hi => packed_lt _ _ _ (fit i hi)
    rw [recur,plane,take_chunk _ ff (Nat.le_add_right _ _),drop_chunk (len:=2^k) _ ff rfl]
    change pairsMoment 20 m n k (plane 20 (2^k) m f) +
      (pairsMoment 20 m n k (plane 20 (2^k) m (fun t => f (2^k+t))) <<< (160*2^k)) = _
    rw [ih _ a,ih _ b]
    exact append _ _ _ _

end Astra.Law
end

namespace Astra.Viewport
open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps Astra.Law

theorem bitgrid (n v i : ℕ) (hv : v≤20) :
    (Nat.testBit (Astra.ones 20 n * Astra.mask v) i = true) ↔ (i/20<n ∧ i % 20 < v) := by
  change (Nat.testBit (WordOps.mask 20 n v) i = true) ↔ _
  rw [WordOps.mask_eq _ _ _ (by decide)]
  have fit : Fits 20 n (fun _ => 2^v-1) :=
    fun _ _ => Nat.lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) (Nat.pow_le_pow_right (by decide) hv)
  by_cases hi : i/20<n
  · have t := congrArg (fun y : ℕ => y.testBit (i % 20)) (get_eq _ fit hi)
    simp only [atW,low_eq] at t
    change Nat.testBit (((packed 20 n (fun _ => 2^v-1)) >>> (20*(i/20))) % (2^20)) (i % 20) =
      Nat.testBit (2^v-1) (i % 20) at t
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,
      decide_eq_true (show i % 20 < 20 by omega),Bool.true_and,Nat.div_add_mod] at t
    rw [t]
    simp [hi]
  · have h := packed_lt _ _ _ fit
    rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (show 20*n ≤ i by omega)))]
    simp [hi]

set_option maxHeartbeats 0 in
theorem bit_segment (x src dst skip put n v i : ℕ) :
    (segment x src dst skip put n v).testBit i = true ↔
    dst ≤ i/20 ∧ i/20 < dst+n ∧ put ≤ i % 20 ∧ i % 20 < put + v ∧
    x.testBit (20*src+skip+(i-(20*dst+put))) = true := by
  unfold segment
  split
  · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
    omega
  · simp only [Nat.testBit_shiftLeft,Nat.testBit_and,Bool.and_eq_true,decide_eq_true_eq,
      bitgrid _ _ _ (show min (20-put) v ≤ 20 by omega),Nat.testBit_shiftRight]
    constructor
    · rintro ⟨a,b,c,d⟩
      exact ⟨by omega,by omega,by omega,by omega,b⟩
    · rintro ⟨a,b,c,d,e⟩
      exact ⟨by omega,e,by omega,by omega⟩

set_option maxHeartbeats 0 in
theorem slice (x src dst skip put n v edge count : ℕ) :
    cut 20 count edge (piece .entire x src dst skip put n v) =
      piece (.part edge count) x src dst skip put n v := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [cut,piece,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,
    Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,bit_segment]
  constructor
  · rintro ⟨⟨a,b,c,d,e⟩,f⟩
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    convert e using 2 <;> omega
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨⟨by omega,by omega,by omega,by omega,?_⟩,by omega⟩
    convert e using 2 <;> omega

theorem cut_or (l s a b : ℕ) :
    cut 20 l s (a ||| b) = (cut 20 l s a ||| cut 20 l s b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [cut,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight]
  exact Bool.and_or_distrib_right _ _ _

theorem tail_cut (z head u g v k i n : ℕ) :
    cut 20 n i (tail .entire z head u g v k) = tail (.part i n) z head u g v k := by
  induction k with
  | zero => simp [cut,tail]
  | succ k ih => rw [tail,cut_or,ih,slice,tail]

theorem window_cut (z origin cells v i n : ℕ) :
    cut 20 n i (window .entire z origin cells v) = window (.part i n) z origin cells v := by
  unfold window
  split <;> simp only [cut_or,tail_cut,slice]

end Astra.Viewport

namespace Astra.Route
theorem slice_eq (r : Route) (h x beginAt takeN : Nat) :
    r.slice h x beginAt takeN = cut r.bits takeN beginAt (r.data h x) := by
  unfold slice
  split
  · rfl
  next cond =>
    have nz : r.len≠0 := fun e => cond (Or.inr (Or.inr e))
    have hw : r.bits=20 := Classical.byContradiction fun e => cond (Or.inr (Or.inl e))
    have regular : ¬ (r.fieldSize=0 ∨ r.bits≠20) :=
      fun k => cond (k.elim Or.inl (fun h => Or.inr (Or.inl h)))
    rw [data,ite_eq_right nz,ite_eq_right regular,hw,Viewport.window_cut]
end Astra.Route
