import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS

section
/-!
# Extraction and arithmetic of packed windows

Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K13–K16
(Apache-2.0). Only the lemmas used for real channels are retained.
-/

open CutSound
section
noncomputable section
namespace PrimeAP.PagesL5
open Finset CutSound.Word CutSound.PagesU1 CutSound.PagesU1b CutSound.PagesU3 CutSound.PagesU4
theorem split_sums (f : ℕ → ℕ) (c m : ℕ) :
    ∑ L ∈ range (c + m), f L = ∑ L ∈ range c, f L + ∑ L ∈ range m, f (c + L) ∧
    ∑ L ∈ range (c + m), L * f L =
      ∑ L ∈ range c, L * f L + (c * ∑ L ∈ range m, f (c + L) + ∑ L ∈ range m, L * f (c + L)) := by
  refine ⟨Finset.sum_range_add f c m, ?_⟩
  rw [Finset.sum_range_add (fun L => L * f L) c m, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun L _ => by ring)
theorem foldAdd_eq (f : ℕ → ℕ) (c m : ℕ) :
    Pilot.NodesL.foldAdd c (∑ L ∈ range c, f L, ∑ L ∈ range c, L * f L)
      (∑ L ∈ range m, f (c + L), ∑ L ∈ range m, L * f (c + L)) =
      (∑ L ∈ range (c + m), f L, ∑ L ∈ range (c + m), L * f L) := by
  obtain ⟨e0, e1⟩ := split_sums f c m
  rw [e0, e1]
  show (∑ L ∈ range c, f L + ∑ L ∈ range m, f (c + L),
      ∑ L ∈ range c, L * f L + c * ∑ L ∈ range m, f (c + L) + ∑ L ∈ range m, L * f (c + L)) = _
  rw [Nat.add_assoc]
end PrimeAP.PagesL5
end
end
section
noncomputable section
namespace PrimeAP.PagesSub
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW CutSound.PagesWord CutSound.PagesShort
  CutSound.PagesL1
theorem subC_eq (S nc v : ℕ) : Pilot.NodesPK.subC S nc v = packed S nc (fun _ => v) := by
  unfold Pilot.NodesPK.subC
  rw [natSum_eq]
  simp only [packed, word, Nat.shiftLeft_eq, pow_mul]
theorem sub_biased {S nc : ℕ} (u : ℕ → ℤ) (hu : ∀ c < nc, -(2:ℤ)^(S-1) ≤ u c ∧ u c < 2^(S-1)) :
    (∑ c ∈ range nc, u c * 2^(S*c)) + ((packed S nc (fun _ => 2^(S-1)) : ℕ) : ℤ) =
      ((packed S nc (fun c => (u c + 2^(S-1)).toNat) : ℕ) : ℤ) := by
  simp only [packed, word]
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  have h := hu c (Finset.mem_range.mp hc)
  rw [Int.toNat_of_nonneg (show (0:ℤ) ≤ u c + 2^(S-1) by linarith [h.1]), pow_mul]
  ring
theorem sub_fits {S nc : ℕ} (hS : 0 < S) (u : ℕ → ℤ) (hu : ∀ c < nc, -(2:ℤ)^(S-1) ≤ u c ∧ u c < 2^(S-1)) :
    Fits S nc (fun c => (u c + 2^(S-1)).toNat) := by
  intro c hc
  have hb := hu c hc
  have hs := two_pow_split hS
  have e : (((u c + 2^(S-1)).toNat : ℕ) : ℤ) = u c + 2^(S-1) :=
    Int.toNat_of_nonneg (by linarith [hb.1])
  have h3 : (((u c + 2^(S-1)).toNat : ℕ) : ℤ) < ((2^S : ℕ) : ℤ) := by
    rw [e]
    push_cast
    linarith [hb.2]
  show (u c + 2^(S-1)).toNat < 2^S
  exact_mod_cast h3
theorem subNonneg_spec {L S nc m x : ℕ} {u : ℕ → ℕ → ℤ} (hS : 0 < S) (hL : S * nc ≤ L)
    (hr : Rep L m x (fun j => ∑ c ∈ range nc, u c j * 2^(S*c)))
    (hu : ∀ j < m, ∀ c < nc, -(2:ℤ)^(S-1) ≤ u c j ∧ u c j < 2^(S-1))
    (h : Pilot.NodesPK.subNonneg L S nc m x = true) :
    ∀ j < m, ∀ c < nc, 0 ≤ u c j := by
  intro j hj c hc
  have hL0 : 0 < L := lt_of_lt_of_le (Nat.mul_pos hS (by omega)) hL
  have hSL : 2^(S*nc) ≤ 2^L := Nat.pow_le_pow_right (by norm_num) hL
  unfold Pilot.NodesPK.subNonneg at h
  simp only [ChainUW.natStrict_eq, beq_iff_eq] at h
  have hH : Pilot.ones L m * Pilot.NodesPK.subC S nc (1 <<< (S - 1)) =
      packed L m (fun _ => packed S nc (fun _ => 2^(S-1))) := by
    rw [subC_eq, Nat.one_shiftLeft, pones]
    exact constant_eq L m _ hL0
  rw [hH] at h
  have hbS : Fits S nc (fun _ => 2^(S-1)) := fun _ _ => CutSound.PagesU1.half_lt hS
  have hdig : ∀ i < m, Fits S nc (fun c => (u c i + 2^(S-1)).toNat) :=
    fun i hi => sub_fits hS (fun c => u c i) (hu i hi)
  have hval : ∀ i < m, (∑ c ∈ range nc, u c i * 2^(S*c)) + ((packed S nc (fun _ => 2^(S-1)) : ℕ) : ℤ) =
      ((packed S nc (fun c => (u c i + 2^(S-1)).toNat) : ℕ) : ℤ) :=
    fun i hi => sub_biased (fun c => u c i) (hu i hi)
  have hv : ∀ i < m, 0 ≤ (∑ c ∈ range nc, u c i * 2^(S*c)) + ((packed S nc (fun _ => 2^(S-1)) : ℕ) : ℤ) ∧
      (∑ c ∈ range nc, u c i * 2^(S*c)) + ((packed S nc (fun _ => 2^(S-1)) : ℕ) : ℤ) < 2^L := by
    intro i hi
    rw [hval i hi]
    constructor
    · exact_mod_cast Nat.zero_le _
    · have h1 := packed_lt S nc _ (hdig i hi)
      exact_mod_cast lt_of_lt_of_le h1 hSL
  have hr2 : Rep L m ((x &&& Pilot.lowMask (L*m)) + packed L m (fun _ => packed S nc (fun _ => 2^(S-1))))
      (fun i => (∑ c ∈ range nc, u c i * 2^(S*c)) + ((packed S nc (fun _ => 2^(S-1)) : ℕ) : ℤ)) := by
    apply rep_congr (rep_add (rep_lm hr) (rep_packed L m (fun _ => packed S nc (fun _ => 2^(S-1)))))
    intro i _
    rfl
  rw [decode_nat L m _ _ hv hr2] at h
  have hd : ∀ i < m, ((∑ c ∈ range nc, u c i * 2^(S*c)) + ((packed S nc (fun _ => 2^(S-1)) : ℕ) : ℤ)).toNat =
      packed S nc (fun c => (u c i + 2^(S-1)).toNat) := by
    intro i hi
    rw [hval i hi]
    simp
  rw [pack_congr L m hd] at h
  have hF : Fits L m (fun i => packed S nc (fun c => (u c i + 2^(S-1)).toNat)) :=
    fun i hi => lt_of_lt_of_le (packed_lt S nc _ (hdig i hi)) hSL
  have hB : Fits L m (fun _ => packed S nc (fun _ => 2^(S-1))) :=
    fun _ _ => lt_of_lt_of_le (packed_lt S nc _ hbS) hSL
  rw [word_and hL0 _ _ hF hB] at h
  have hF2 : Fits L m (fun i => packed S nc (fun c => (u c i + 2^(S-1)).toNat) &&& packed S nc (fun _ => 2^(S-1))) :=
    fun i hi => lt_of_le_of_lt Nat.and_le_right (hB i hi)
  have e1 := laneE_word L m _ hF2 hj
  have e2 := laneE_word L m (fun _ => packed S nc (fun _ => 2^(S-1))) hB hj
  have h' : packed L m (fun i => packed S nc (fun c => (u c i + 2^(S-1)).toNat) &&& packed S nc (fun _ => 2^(S-1))) =
      packed L m (fun _ => packed S nc (fun _ => 2^(S-1))) := h
  rw [h', e2] at e1
  rw [word_and hS _ _ (hdig j hj) hbS] at e1
  have e1' : packed S nc (fun _ => 2^(S-1)) = packed S nc (fun c => (u c j + 2^(S-1)).toNat &&& 2^(S-1)) := e1
  have hG2 : Fits S nc (fun c => (u c j + 2^(S-1)).toNat &&& 2^(S-1)) :=
    fun _ _ => lt_of_le_of_lt Nat.and_le_right (CutSound.PagesU1.half_lt hS)
  have f1 := laneE_word S nc _ hG2 hc
  have f2 := laneE_word S nc (fun _ => 2^(S-1)) hbS hc
  rw [← e1', f2] at f1
  have e4 : ((u c j + 2^(S-1)).toNat).testBit (S-1) = true := by
    have h6 := congrArg (fun z => Nat.testBit z (S-1)) f1
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at h6
    exact h6.symm
  have e5 : 2^(S-1) ≤ (u c j + 2^(S-1)).toNat := Nat.ge_two_pow_of_testBit e4
  have hu' := hu j hj c hc
  have e6 : (((u c j + 2^(S-1)).toNat : ℕ) : ℤ) = u c j + 2^(S-1) := Int.toNat_of_nonneg (by linarith [hu'.1])
  have e7 : ((2^(S-1) : ℕ) : ℤ) ≤ (((u c j + 2^(S-1)).toNat : ℕ) : ℤ) := by exact_mod_cast e5
  rw [e6] at e7
  push_cast at e7
  linarith
end PrimeAP.PagesSub
end
end
section
noncomputable section
namespace PrimeAP.PagesPKRec
open Finset CutSound.Word CutSound.Layout CutSound.PagesWord CutSound.PagesU1 CutSound.PagesU1b CutSound.PagesL1
theorem ckTop_withChk {E v x : ℕ} {ok : Bool} (hT : Pilot.CheckP.ckTop E v = true)
    (hv : v = Pilot.CheckP.withChk E ok x) (_hx : x < 2^E) : ok = true ∧ v = x := by
  unfold Pilot.CheckP.ckTop at hT
  simp only [beq_iff_eq] at hT
  have hlt : v < 2^E := by
    by_contra hc
    have h3 : 0 < v / 2^E := Nat.div_pos (by omega) (Nat.two_pow_pos _)
    rw [Nat.shiftRight_eq_div_pow] at hT
    omega
  cases ok with
  | true => exact ⟨rfl, hv⟩
  | false =>
    exfalso
    have e : v = x + 2^E := by
      rw [hv]
      show (bif false then x else x + (1 <<< E)) = x + 2^E
      rw [Bool.cond_false, Nat.one_shiftLeft]
    omega
theorem lmask_tb (n j : ℕ) : (Pilot.lowMask n).testBit j = decide (j < n) := by
  unfold Pilot.lowMask
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
theorem fld_add_shl {wd i E : ℕ} (x y : ℕ) (h : wd * (i + 1) ≤ E) :
    Pilot.NodesU.fld wd i (x + (y <<< E)) = Pilot.NodesU.fld wd i x := by
  have hm : Nat.mod (x + (y <<< E)) (2^E) = Nat.mod x (2^E) := by
    rw [Nat.shiftLeft_eq]
    exact Nat.add_mul_mod_self_right x y (2^E)
  unfold Pilot.NodesU.fld
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, lmask_tb]
  by_cases hj : j < wd
  · have h2 : wd * (i + 1) = wd * i + wd := by ring
    have hlt : wd * i + j < E := by omega
    have e1 : (Nat.mod (x + (y <<< E)) (2^E)).testBit (wd * i + j) = (x + (y <<< E)).testBit (wd * i + j) := by
      rw [SwarWord.bit_mod]
      simp [hlt]
    have e2 : (Nat.mod x (2^E)).testBit (wd * i + j) = x.testBit (wd * i + j) := by
      rw [SwarWord.bit_mod]
      simp [hlt]
    rw [hm] at e1
    rw [← e1, e2]
  · simp [hj]
theorem laneE_div (w s X : ℕ) : laneE w s X = Nat.mod (X / 2^(w * s)) (2^w) := by
  unfold laneE
  rw [and_lowMask, Nat.shiftRight_eq_div_pow]
theorem add_mul_lt {A B x y : ℕ} (hx : x < 2^A) (hy : y < 2^B) : x + y * 2^A < 2^(A+B) := by
  have h := add_shl_lt hx hy
  rw [Nat.shiftLeft_eq] at h
  exact h
theorem top_slots {lb hs w m X : ℕ} (hw : 0 < w) (hhs : 0 < hs) (hlb : lb = 2 * (hs * w))
    (hX : X < 2^(lb * m)) :
    X = packed lb m (fun l => packed w hs (fun s => laneE w (2 * hs * l + s) X) +
      packed w hs (fun b => Nat.mod (X / 2^(lb * l + (hs + b) * w)) (2^w)) * 2^(hs * w)) := by
  subst hlb
  have e1 : 2 * (hs * w) * m = w * (m * (2 * hs)) := by ring
  rw [e1] at hX
  have h1 : X = packed w (m * (2 * hs)) (fun j => laneE w j X) := word_lanes hw hX
  have h2 : packed (w * (2 * hs)) m (fun t => packed w (2 * hs) (fun s => laneE w (2 * hs * t + s) X)) =
      packed w (m * (2 * hs)) (fun u => laneE w (2 * hs * (u / (2 * hs)) + Nat.mod u (2 * hs)) X) :=
    SwarWord.packed_blocks w (2 * hs) (by omega) (fun t s => laneE w (2 * hs * t + s) X) m
  have h3 : packed w (m * (2 * hs)) (fun u => laneE w (2 * hs * (u / (2 * hs)) + Nat.mod u (2 * hs)) X) =
      packed w (m * (2 * hs)) (fun j => laneE w j X) := by
    apply pack_congr
    intro u _
    show laneE w (2 * hs * (u / (2 * hs)) + Nat.mod u (2 * hs)) X = laneE w u X
    congr 1
    exact Nat.div_add_mod u (2 * hs)
  have e2 : w * (2 * hs) = 2 * (hs * w) := by ring
  rw [e2, h3, ← h1] at h2
  refine h2.symm.trans ?_
  apply pack_congr
  intro l _
  have e3 : 2 * hs = hs + hs := two_mul hs
  have e5 : packed w hs (fun b => Nat.mod (X / 2^(2 * (hs * w) * l + (hs + b) * w)) (2^w)) =
      word (2^w) hs (fun j => laneE w (2 * hs * l + (hs + j)) X) := by
    apply pack_congr
    intro b _
    show Nat.mod (X / 2^(2 * (hs * w) * l + (hs + b) * w)) (2^w) = laneE w (2 * hs * l + (hs + b)) X
    have e4 : w * (2 * hs * l + (hs + b)) = 2 * (hs * w) * l + (hs + b) * w := by ring
    rw [laneE_div, e4]
  show packed w (2 * hs) (fun s => laneE w (2 * hs * l + s) X) =
    packed w hs (fun s => laneE w (2 * hs * l + s) X) +
      packed w hs (fun b => Nat.mod (X / 2^(2 * (hs * w) * l + (hs + b) * w)) (2^w)) * 2^(hs * w)
  rw [e5]
  show word (2^w) (2 * hs) (fun s => laneE w (2 * hs * l + s) X) = _
  rw [e3, word_split, ← pow_mul, Nat.mul_comm w hs, Nat.mul_comm (2^(hs * w))]
theorem lane_fits {w hs : ℕ} {F G : ℕ → ℕ} (hF : Fits w hs F) (hG : Fits w hs G) :
    packed w hs F + packed w hs G * 2^(hs * w) < 2^(2 * (hs * w)) := by
  have h1 : packed w hs F < 2^(hs * w) := by
    rw [Nat.mul_comm hs w]
    exact packed_lt w hs F hF
  have h2 : packed w hs G < 2^(hs * w) := by
    rw [Nat.mul_comm hs w]
    exact packed_lt w hs G hG
  rw [two_mul (hs * w)]
  exact add_mul_lt h1 h2
theorem lane_shr {K a b : ℕ} (ha : a < 2^K) : (a + b * 2^K) >>> K = b := by
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos K), Nat.div_eq_of_lt ha,
    Nat.zero_add]
theorem fold2_packed {lb n : ℕ} (hlb : 0 < lb) (f : ℕ → ℕ)
    (h0 : ∑ i ∈ range n, f i < 2^lb - 1) (h1 : ∑ i ∈ range n, i * f i < 2^lb - 1) :
    Pilot.CheckP.fold2 lb (packed lb n f) = ∑ i ∈ range n, f i + ((∑ i ∈ range n, i * f i) <<< lb) := by
  have h2 := two_le_pow hlb
  obtain ⟨m, hm⟩ : ∃ m, 2^lb = m + 1 := ⟨2^lb - 1, by omega⟩
  have hm' : (1 <<< lb) - 1 = m := by
    rw [Nat.one_shiftLeft]
    omega
  have hm0 : 0 < m := by omega
  have h0' : ∑ i ∈ range n, f i < m := by omega
  have h1' : ∑ i ∈ range n, i * f i < m := by omega
  have hp : packed lb n f = word (m+1) n f := by
    show word (2^lb) n f = word (m+1) n f
    rw [hm]
  have hlt : ∑ i ∈ range n, f i + m * ∑ i ∈ range n, i * f i < m * m := by
    have h3 : m * (∑ i ∈ range n, i * f i + 1) ≤ m * m := Nat.mul_le_mul_left m h1'
    rw [Nat.mul_add, Nat.mul_one] at h3
    omega
  have hx : Nat.mod (packed lb n f) (m*m) = ∑ i ∈ range n, f i + m * ∑ i ∈ range n, i * f i := by
    rw [hp, word_modsq, lmod_of_lt hlt]
  simp only [Pilot.CheckP.fold2, ChainUW.natStrict_eq, hm']
  rw [hx, lmod_add_mul, lmod_of_lt h0', Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt h0', Nat.zero_add]
theorem gmask0_eq (w : ℕ) : ∀ hs : ℕ,
    Pilot.CheckP.gmask0 hs w = packed w hs (fun b => if Nat.mod b 3 = 0 then 2^w - 1 else 0)
  | 0 => by
    unfold Pilot.CheckP.gmask0
    simp [packed, word]
  | n + 1 => by
    have ih := gmask0_eq w n
    unfold Pilot.CheckP.gmask0 at ih ⊢
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    have e : packed w (n + 1) (fun b => if Nat.mod b 3 = 0 then 2^w - 1 else 0) =
        packed w n (fun b => if Nat.mod b 3 = 0 then 2^w - 1 else 0) +
          (if Nat.mod n 3 = 0 then 2^w - 1 else 0) * 2^(n * w) := by
      simp only [packed, word, Finset.sum_range_succ]
      rw [← pow_mul, Nat.mul_comm w n]
    rw [e]
    cases hb : (Nat.mod n 3 == 0)
    · have hn : ¬ Nat.mod n 3 = 0 := fun h => by simp [h] at hb
      rw [Bool.cond_false, ite_eq_right hn, Nat.zero_mul, Nat.add_zero]
    · have hn : Nat.mod n 3 = 0 := beq_iff_eq.mp hb
      rw [Bool.cond_true, ite_eq_left hn, Nat.shiftLeft_eq, plm, lowMask_eq]
theorem gmask0_blocks (w K : ℕ) :
    Pilot.CheckP.gmask0 (3 * K) w = packed (3 * w) K (fun _ => 2^w - 1) := by
  rw [gmask0_eq]
  have h : packed (w * 3) K (fun _ => packed w 3 (fun s => if s = 0 then 2^w - 1 else 0)) =
      packed w (K * 3) (fun u => if Nat.mod u 3 = 0 then 2^w - 1 else 0) :=
    SwarWord.packed_blocks w 3 (by norm_num) (fun _ s => if s = 0 then 2^w - 1 else 0) K
  have h3 : packed w 3 (fun s => if s = 0 then 2^w - 1 else 0) = 2^w - 1 := by
    simp [packed, word]
  rw [Nat.mul_comm 3 K, ← h, h3, Nat.mul_comm w 3]
theorem packed_single (w n r v : ℕ) (hr : r < n) :
    packed w n (fun t => if t = r then v else 0) = v * 2^(r * w) := by
  show ∑ t ∈ range n, (if t = r then v else 0) * (2^w)^t = v * 2^(r * w)
  rw [Finset.sum_eq_single r]
  · rw [ite_eq_left rfl, ← pow_mul, Nat.mul_comm w r]
  · intro b _ hb
    rw [ite_eq_right hb, Nat.zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr hr) h
theorem and_three {w r : ℕ} (hw : 0 < w) (hr : r < 3) (g : ℕ → ℕ) (hg : Fits w 3 g) :
    packed w 3 g &&& ((2^w - 1) * 2^(r * w)) = g r * 2^(r * w) := by
  have hm : Fits w 3 (fun t => if t = r then 2^w - 1 else 0) := by
    intro t _
    show (if t = r then 2^w - 1 else 0) < 2^w
    have := Nat.two_pow_pos w
    split <;> omega
  rw [← packed_single w 3 r (2^w - 1) hr, word_and hw g _ hg hm, ← packed_single w 3 r (g r) hr]
  apply pack_congr
  intro t _
  show g t &&& (if t = r then 2^w - 1 else 0) = if t = r then g r else 0
  by_cases h : t = r
  · rw [ite_eq_left h, ite_eq_left h, h, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (hg r hr)
  · rw [ite_eq_right h, ite_eq_right h, Nat.and_zero]
theorem lane_mask_lt {w r : ℕ} (hr : r < 3) : (2^w - 1) * 2^(r * w) < 2^(3 * w) := by
  have hY := Nat.two_pow_pos (r * w)
  have hA : 0 < 2^w * 2^(r * w) := Nat.mul_pos (Nat.two_pow_pos w) hY
  have e : (2^w - 1) * 2^(r * w) = 2^w * 2^(r * w) - 2^(r * w) := by rw [Nat.sub_mul, Nat.one_mul]
  have h2 : 2^w * 2^(r * w) ≤ 2^(3 * w) := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (show 0 < 2 by norm_num)
    have : r * w ≤ 2 * w := Nat.mul_le_mul_right w (by omega)
    omega
  omega
theorem and_class {w K r : ℕ} (hw : 0 < w) (hr : r < 3) (D : ℕ → ℕ) (hD : Fits w (3 * K) D) :
    packed w (3 * K) D &&& (packed (3 * w) K (fun _ => 2^w - 1) * 2^(r * w)) =
      packed (3 * w) K (fun i => D (3 * i + r)) * 2^(r * w) := by
  have hb : packed (w * 3) K (fun i => packed w 3 (fun t => D (3 * i + t))) =
      packed w (K * 3) (fun u => D (3 * (u / 3) + Nat.mod u 3)) :=
    SwarWord.packed_blocks w 3 (by norm_num) (fun i t => D (3 * i + t)) K
  have hP : packed w (3 * K) D = packed (3 * w) K (fun i => packed w 3 (fun t => D (3 * i + t))) := by
    rw [Nat.mul_comm 3 w, hb, Nat.mul_comm 3 K]
    apply pack_congr
    intro u _
    show D u = D (3 * (u / 3) + Nat.mod u 3)
    congr 1
    exact (Nat.div_add_mod u 3).symm
  have hM : packed (3 * w) K (fun _ => 2^w - 1) * 2^(r * w) =
      packed (3 * w) K (fun _ => (2^w - 1) * 2^(r * w)) := pack_scale _ _ _ _
  have hw3 : 0 < 3 * w := by omega
  have hf1 : Fits (3 * w) K (fun i => packed w 3 (fun t => D (3 * i + t))) := by
    intro i hi
    have h3 : Fits w 3 (fun t => D (3 * i + t)) := fun t ht => hD (3 * i + t) (by omega)
    show packed w 3 (fun t => D (3 * i + t)) < 2^(3 * w)
    rw [Nat.mul_comm 3 w]
    exact packed_lt w 3 _ h3
  have hf2 : Fits (3 * w) K (fun _ => (2^w - 1) * 2^(r * w)) := fun _ _ => lane_mask_lt hr
  rw [hP, hM, word_and hw3 _ _ hf1 hf2, pack_scale]
  apply pack_congr
  intro i hi
  have h3 : Fits w 3 (fun t => D (3 * i + t)) := fun t ht => hD (3 * i + t) (by omega)
  exact and_three hw hr _ h3
theorem mask_lt {w Kc r : ℕ} (hr : r < 3) :
    Pilot.CheckP.gmask0 (3 * Kc) w * 2^(r * w) < 2^(3 * Kc * w) := by
  rw [gmask0_blocks, pack_scale]
  have h := packed_lt (3 * w) Kc (fun _ => (2^w - 1) * 2^(r * w)) (fun _ _ => lane_mask_lt hr)
  have e : 3 * w * Kc = 3 * Kc * w := by ring
  rw [e] at h
  exact h
theorem shr_mask {K c C M : ℕ} (hK : 0 < K) (hcC : c ≤ C) (V P : ℕ → ℕ) (hV : Fits (2 * K) c V)
    (hP : ∀ l < c, V l >>> K = P l) (hM : M < 2^K) :
    (packed (2 * K) c V >>> K) &&& packed (2 * K) C (fun _ => M) = packed (2 * K) c (fun l => P l &&& M) := by
  have h2K : 0 < 2 * K := by omega
  have hMK : 2^K ≤ 2^(2 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hMf : Fits (2 * K) C (fun _ => M) := fun _ _ => lt_of_lt_of_le hM hMK
  have hPf : Fits (2 * K) c (fun l => P l &&& M) := fun l _ =>
    lt_of_le_of_lt Nat.and_le_right (lt_of_lt_of_le hM hMK)
  apply word_eq_of_testBit h2K _ hPf
  · intro l hl i hi
    show ((packed (2 * K) c V >>> K) &&& packed (2 * K) C (fun _ => M)).testBit (2 * K * l + i) =
      (P l &&& M).testBit i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, word_testBit _ hMf (lt_of_lt_of_le hl hcC) hi,
      Nat.testBit_and]
    by_cases hiK : i < K
    · have e1 : K + (2 * K * l + i) = 2 * K * l + (K + i) := by ring
      rw [e1, word_testBit V hV hl (show K + i < 2 * K by omega), ← hP l hl, Nat.testBit_shiftRight]
    · have hMi : M.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp only [hMi, Bool.and_false]
  · intro t ht
    rw [Nat.testBit_and, Nat.testBit_shiftRight, high_bit V hV (by omega : 2 * K * c ≤ K + t), Bool.false_and]
theorem sum_cls (c Kc w s : ℕ) (E : ℕ → ℕ → ℕ) :
    ∑ l ∈ range c, packed (3 * w) Kc (E l) * 2^s = packed (3 * w) Kc (fun i => ∑ l ∈ range c, E l i) * 2^s := by
  rw [← Finset.sum_mul, packed_fsum]
theorem msum_cls (c Kc w s : ℕ) (E : ℕ → ℕ → ℕ) :
    ∑ l ∈ range c, l * (packed (3 * w) Kc (E l) * 2^s) =
      packed (3 * w) Kc (fun i => ∑ l ∈ range c, l * E l i) * 2^s := by
  have e : ∀ l ∈ range c, l * (packed (3 * w) Kc (E l) * 2^s) = packed (3 * w) Kc (fun i => l * E l i) * 2^s := by
    intro l _
    rw [← Nat.mul_assoc, scale_pack]
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul, packed_fsum]
theorem fld_cls {w Kc r i0 : ℕ} (A : ℕ → ℕ) (hA : Fits (3 * w) Kc A) (hi : i0 < Kc) :
    ((packed (3 * w) Kc A * 2^(r * w)) >>> ((3 * i0 + r) * w)) &&& Pilot.lowMask (3 * w) = A i0 := by
  have e : (packed (3 * w) Kc A * 2^(r * w)) >>> ((3 * i0 + r) * w) = packed (3 * w) Kc A >>> (3 * w * i0) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have e3 : (3 * i0 + r) * w = r * w + 3 * w * i0 := by ring
    rw [e3, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [e]
  exact laneE_word (3 * w) Kc A hA hi
theorem slotF_cls {lb w Kc r i0 : ℕ} (hi : i0 < Kc) {A B : ℕ → ℕ} (hA : Fits (3 * w) Kc A)
    (hB : Fits (3 * w) Kc B) (hS0 : packed (3 * w) Kc A * 2^(r * w) < 2^lb) :
    Pilot.CheckP.slotF lb w (3 * i0 + r)
      (packed (3 * w) Kc A * 2^(r * w) + ((packed (3 * w) Kc B * 2^(r * w)) <<< lb)) = A i0 + (B i0 <<< 128) := by
  have hlo : (packed (3 * w) Kc A * 2^(r * w) + ((packed (3 * w) Kc B * 2^(r * w)) <<< lb)) &&& Pilot.lowMask lb =
      packed (3 * w) Kc A * 2^(r * w) := by
    rw [plm, and_lowMask, Nat.shiftLeft_eq, lmod_add_mul_right, lmod_of_lt hS0]
  have hhi : (packed (3 * w) Kc A * 2^(r * w) + ((packed (3 * w) Kc B * 2^(r * w)) <<< lb)) >>> lb =
      packed (3 * w) Kc B * 2^(r * w) := shr_add_shl hS0
  unfold Pilot.CheckP.slotF
  rw [hlo, hhi, fld_cls A hA hi, fld_cls B hB hi]
theorem sel3 {α : Type} (b : ℕ) (x0 x1 x2 : α) :
    (bif Nat.mod b 3 == 0 then x0 else bif Nat.mod b 3 == 1 then x1 else x2) =
      (if Nat.mod b 3 = 0 then x0 else if Nat.mod b 3 = 1 then x1 else x2) := by
  have h : Nat.mod b 3 < 3 := Nat.mod_lt b (by norm_num)
  revert h
  generalize Nat.mod b 3 = r
  intro h
  interval_cases r <;> rfl
theorem slotF_lt (lb w b f : ℕ) (h3w : 3 * w ≤ 128) : Pilot.CheckP.slotF lb w b f < 2^256 := by
  unfold Pilot.CheckP.slotF
  have hm : ∀ z, z &&& Pilot.lowMask (3 * w) < 2^128 := by
    intro z
    have h1 := lm_le z (3 * w)
    have h2 := lm_succ (3 * w)
    have h3 : 2^(3 * w) ≤ 2^128 := Nat.pow_le_pow_right (by norm_num) h3w
    omega
  calc _ < 2^(128 + 128) := add_shl_lt (hm _) (hm _)
    _ = 2^256 := by norm_num
theorem catW_lt (wd : ℕ) : ∀ xs : List ℕ, (∀ x ∈ xs, x < 2^wd) → Pilot.NodesU.catW wd xs < 2^(wd * xs.length)
  | [], _ => Nat.two_pow_pos _
  | x :: xs, h => by
    rw [catW_cons, List.length_cons]
    have h1 : x < 2^wd := h x (by simp)
    have h2 := catW_lt wd xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    have e : wd * (xs.length + 1) = wd + wd * xs.length := by ring
    rw [e]
    exact add_shl_lt h1 h2
theorem recW_lt {lb hs w nW g0 g1 g2 c X : ℕ} (h3w : 3 * w ≤ 128) (hX : X >>> (lb * c) < 2^(lb * nW)) :
    Pilot.CheckP.recW lb hs w nW g0 g1 g2 c X < 2^(lb * nW + 256 * hs) := by
  unfold Pilot.CheckP.recW
  simp only [ChainUW.natStrict_eq]
  apply add_shl_lt hX
  refine lt_of_lt_of_eq (catW_lt 256 _ ?_) ?_
  · intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact slotF_lt _ _ _ _ h3w
  · rw [List.length_map, List.length_range]
theorem rec_congr {A E : ℕ} {M1 M2 : List ℕ} (h : M1 = M2) :
    A + (Pilot.NodesU.catW 256 M1 <<< E) = A + (Pilot.NodesU.catW 256 M2 <<< E) := by
  rw [h]
theorem folds_lt {hs : ℕ} (S M : ℕ → ℕ) (hS : ∀ b < hs, S b < 2^128) (hM : ∀ b < hs, M b < 2^128) :
    Pilot.NodesU.catW 256 ((List.range hs).map fun b => S b + (M b <<< 128)) < 2^(256 * hs) := by
  refine lt_of_lt_of_eq (catW_lt 256 _ ?_) ?_
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    have hb' := List.mem_range.mp hb
    have h := add_shl_lt (hS b hb') (hM b hb')
    exact h
  · rw [List.length_map, List.length_range]
theorem folds_fld {hs b : ℕ} (hb : b < hs) (S M : ℕ → ℕ) (hS : ∀ b < hs, S b < 2^128)
    (hM : ∀ b < hs, M b < 2^128) :
    Pilot.NodesU.fld 256 b (Pilot.NodesU.catW 256 ((List.range hs).map fun b => S b + (M b <<< 128))) =
      S b + (M b <<< 128) := by
  rw [fld_catW, PagesL1b.getD_map_range _ _ hb]
  · intro x hx
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hx
    have hb'' := List.mem_range.mp hb'
    have h := add_shl_lt (hS b' hb'') (hM b' hb'')
    exact h
  · rw [List.length_map, List.length_range]
    exact hb
theorem rec_lt {L nW B F : ℕ} {P : ℕ → ℕ} (hP : Fits L nW P) (hF : F < 2^B) :
    packed L nW P + (F <<< (L * nW)) < 2^(L * nW + B) := add_shl_lt (packed_lt L nW P hP) hF
theorem foldl_max_ge : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ c ∈ l, c ≤ l.foldl max a
  | [], a => ⟨le_refl a, fun c hc => by simp at hc⟩
  | x :: xs, a => by
    obtain ⟨h1, h2⟩ := foldl_max_ge xs (max a x)
    refine ⟨le_trans (Nat.le_max_left a x) h1, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with h | h
    · rw [h]
      exact le_trans (Nat.le_max_right a x) h1
    · exact h2 c h
theorem recWs_lt {lb hs w nW g0 g1 g2 : ℕ} (h3w : 3 * w ≤ 128) :
    ∀ (cs Xs : List ℕ), (∀ i, i < cs.length → i < Xs.length → Xs.getD i 0 >>> (lb * cs.getD i 0) < 2^(lb * nW)) →
      ∀ x ∈ Pilot.CheckP.recWs lb hs w nW g0 g1 g2 cs Xs, x < 2^(lb * nW + 256 * hs)
  | [], _, _, x, hx => by simp [Pilot.CheckP.recWs] at hx
  | _ :: _, [], _, x, hx => by simp [Pilot.CheckP.recWs] at hx
  | c :: cs, X :: Xs, hb, x, hx => by
    simp only [Pilot.CheckP.recWs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have h := hb 0 (by simp) (by simp)
      simp only [List.getD_cons_zero] at h
      exact recW_lt h3w h
    · apply recWs_lt h3w cs Xs _ x hx
      intro i h1 h2
      have h := hb (i+1) (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      simp only [List.getD_cons_succ] at h
      exact h
theorem recWs_length (lb hs w nW g0 g1 g2 : ℕ) : ∀ (cs Xs : List ℕ),
    (Pilot.CheckP.recWs lb hs w nW g0 g1 g2 cs Xs).length = min cs.length Xs.length
  | [], _ => by simp [Pilot.CheckP.recWs]
  | _ :: _, [] => by simp [Pilot.CheckP.recWs]
  | c :: cs, X :: Xs => by
    simp only [Pilot.CheckP.recWs, List.length_cons, recWs_length lb hs w nW g0 g1 g2 cs Xs]
    omega
theorem recWs_getD (lb hs w nW g0 g1 g2 : ℕ) : ∀ (cs Xs : List ℕ) (i : ℕ), i < cs.length → i < Xs.length →
    (Pilot.CheckP.recWs lb hs w nW g0 g1 g2 cs Xs).getD i 0 =
      Pilot.CheckP.recW lb hs w nW g0 g1 g2 (cs.getD i 0) (Xs.getD i 0)
  | [], _, i, h, _ => by simp at h
  | _ :: _, [], i, _, h => by simp at h
  | c :: cs, X :: Xs, 0, _, _ => by
    simp only [Pilot.CheckP.recWs, List.getD_cons_zero]
  | c :: cs, X :: Xs, i+1, h1, h2 => by
    simp only [Pilot.CheckP.recWs, List.getD_cons_succ]
    simp only [List.length_cons] at h1 h2
    exact recWs_getD lb hs w nW g0 g1 g2 cs Xs i (by omega) (by omega)
theorem extW_fld {lb hs w nW : ℕ} (h3w : 3 * w ≤ 128) {cs Xs : List ℕ} {i : ℕ} (h1 : i < cs.length)
    (h2 : i < Xs.length)
    (hb : ∀ j, j < cs.length → j < Xs.length → Xs.getD j 0 >>> (lb * cs.getD j 0) < 2^(lb * nW)) :
    ∃ C, (∀ c ∈ cs, c ≤ C) ∧
      Pilot.NodesU.fld (lb * nW + 256 * hs) i (Pilot.CheckP.extW lb hs w nW cs Xs) =
        Pilot.CheckP.recW lb hs w nW (Pilot.ones lb C * Pilot.CheckP.gmask0 hs w)
          ((Pilot.ones lb C * Pilot.CheckP.gmask0 hs w) <<< w)
          ((Pilot.ones lb C * Pilot.CheckP.gmask0 hs w) <<< (2 * w)) (cs.getD i 0) (Xs.getD i 0) := by
  refine ⟨cs.foldl max 0, fun c hc => (foldl_max_ge cs 0).2 c hc, ?_⟩
  unfold Pilot.CheckP.extW
  simp only [ChainUW.natStrict_eq]
  rw [fld_catW (recWs_lt h3w cs Xs hb), recWs_getD _ _ _ _ _ _ _ cs Xs i h1 h2]
  rw [recWs_length]; omega
theorem cmpStep_blk (w1 w2 d k : ℕ) (h21 : w2 ≤ w1) (hw2 : 0 < w2) (hkd : k < d) (f : ℕ → ℕ)
    (hf : ∀ i, f i < 2^w2) :
    Pilot.NodesP.cmpStep w1 w2 d k (packed (w1 * 2^k) (2^(d-k)) (PagesSpreadW.blk w2 k f)) =
      packed (w1 * 2^(k+1)) (2^(d-(k+1))) (PagesSpreadW.blk w2 (k+1) f) := by
  have e2k : 2^(k+1) = 2^k + 2^k := by rw [pow_succ]; ring
  have hB : 2^(d-k) = 2 * 2^(d-(k+1)) := by
    rw [← pow_succ']
    congr 1
    omega
  have hw1 : 0 < w1 := by omega
  have hs0 : 0 < w1 * 2^(k+1) := Nat.mul_pos hw1 (Nat.two_pow_pos _)
  have hs2' : w1 * 2^(k+1) = w1 * 2^k + w1 * 2^k := by rw [e2k, Nat.mul_add]
  have hs2 : 2^(w1 * 2^(k+1)) = 2^(w1 * 2^k) * 2^(w1 * 2^k) := by rw [hs2', pow_add]
  have hy : ∀ j, PagesSpreadW.blk w2 k f j < 2^(w2 * 2^k) := fun j => packed_lt w2 _ _ (fun i _ => hf _)
  have hyy : ∀ j, PagesSpreadW.blk w2 k f j < 2^(w1 * 2^k) := fun j =>
    lt_of_lt_of_le (hy j) (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ h21))
  have hin : packed (w1 * 2^k) (2^(d-k)) (PagesSpreadW.blk w2 k f) =
      packed (w1 * 2^(k+1)) (2^(d-(k+1)))
        (fun j => PagesSpreadW.blk w2 k f (2*j) + PagesSpreadW.blk w2 k f (2*j+1) * 2^(w1 * 2^k)) := by
    show word (2^(w1 * 2^k)) (2^(d-k)) (PagesSpreadW.blk w2 k f) = word (2^(w1 * 2^(k+1))) (2^(d-(k+1))) _
    rw [hs2, PagesSpreadW.word_pairs (2^(w1 * 2^k)) (PagesSpreadW.blk w2 k f), hB]
  have hM : Pilot.ones (w1 * 2^(k+1)) (2^(d-(k+1))) * Pilot.lowMask (w1 * 2^k) =
      packed (w1 * 2^(k+1)) (2^(d-(k+1))) (fun _ => 2^(w1 * 2^k) - 1) := by
    rw [pones, plm, lowMask_eq]
    exact constant_eq _ _ _ hs0
  have hxf : Fits (w1 * 2^(k+1)) (2^(d-(k+1)))
      (fun j => PagesSpreadW.blk w2 k f (2*j) + PagesSpreadW.blk w2 k f (2*j+1) * 2^(w1 * 2^k)) := by
    intro j _
    show PagesSpreadW.blk w2 k f (2*j) + PagesSpreadW.blk w2 k f (2*j+1) * 2^(w1 * 2^k) < 2^(w1 * 2^(k+1))
    rw [hs2']
    exact add_mul_lt (hyy _) (hyy _)
  have hmf : Fits (w1 * 2^(k+1)) (2^(d-(k+1))) (fun _ => 2^(w1 * 2^k) - 1) := fun _ _ => by
    show 2^(w1 * 2^k) - 1 < 2^(w1 * 2^(k+1))
    have h1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show w1 * 2^k ≤ w1 * 2^(k+1) by rw [hs2']; omega)
    have h2 := Nat.two_pow_pos (w1 * 2^k)
    omega
  have hlow : ∀ j, (PagesSpreadW.blk w2 k f (2*j) + PagesSpreadW.blk w2 k f (2*j+1) * 2^(w1 * 2^k)) &&&
      (2^(w1 * 2^k) - 1) = PagesSpreadW.blk w2 k f (2*j) := by
    intro j
    rw [Nat.and_two_pow_sub_one_eq_mod]
    have e : Nat.mod (PagesSpreadW.blk w2 k f (2*j) + PagesSpreadW.blk w2 k f (2*j+1) * 2^(w1 * 2^k))
        (2^(w1 * 2^k)) = PagesSpreadW.blk w2 k f (2*j) := by
      rw [lmod_add_mul_right, lmod_of_lt (hyy _)]
    exact e
  have hlo : packed (w1 * 2^(k+1)) (2^(d-(k+1)))
      (fun j => PagesSpreadW.blk w2 k f (2*j) + PagesSpreadW.blk w2 k f (2*j+1) * 2^(w1 * 2^k)) &&&
      packed (w1 * 2^(k+1)) (2^(d-(k+1))) (fun _ => 2^(w1 * 2^k) - 1) =
      packed (w1 * 2^(k+1)) (2^(d-(k+1))) (fun j => PagesSpreadW.blk w2 k f (2*j)) := by
    rw [word_and hs0 _ _ hxf hmf]
    exact pack_congr _ _ (fun j _ => hlow j)
  have hle : ∀ j < 2^(d-(k+1)), PagesSpreadW.blk w2 k f (2*j) ≤
      PagesSpreadW.blk w2 k f (2*j) + PagesSpreadW.blk w2 k f (2*j+1) * 2^(w1 * 2^k) :=
    fun j _ => Nat.le_add_right _ _
  have hsub : packed (w1 * 2^(k+1)) (2^(d-(k+1)))
      (fun j => PagesSpreadW.blk w2 k f (2*j) + PagesSpreadW.blk w2 k f (2*j+1) * 2^(w1 * 2^k)) -
      packed (w1 * 2^(k+1)) (2^(d-(k+1))) (fun j => PagesSpreadW.blk w2 k f (2*j)) =
      packed (w1 * 2^(k+1)) (2^(d-(k+1))) (fun j => PagesSpreadW.blk w2 k f (2*j+1) * 2^(w1 * 2^k)) := by
    rw [pack_sub _ _ _ _ hle]
    exact pack_congr _ _ (fun j _ => Nat.add_sub_cancel_left _ _)
  have hpow : ∀ j, PagesSpreadW.blk w2 k f (2*j+1) * 2^(w1 * 2^k) =
      PagesSpreadW.blk w2 k f (2*j+1) * 2^(w2 * 2^k) * 2^((w1 - w2) * 2^k) := by
    intro j
    rw [Nat.mul_assoc, ← pow_add, ← Nat.add_mul, Nat.add_sub_cancel' h21]
  have hsc : packed (w1 * 2^(k+1)) (2^(d-(k+1))) (fun j => PagesSpreadW.blk w2 k f (2*j+1) * 2^(w1 * 2^k)) =
      packed (w1 * 2^(k+1)) (2^(d-(k+1))) (fun j => PagesSpreadW.blk w2 k f (2*j+1) * 2^(w2 * 2^k)) *
        2^((w1 - w2) * 2^k) := by
    rw [pack_scale]
    exact pack_congr _ _ (fun j _ => hpow j)
  have hshr : packed (w1 * 2^(k+1)) (2^(d-(k+1))) (fun j => PagesSpreadW.blk w2 k f (2*j+1) * 2^(w1 * 2^k)) >>>
      ((w1 - w2) * 2^k) =
      packed (w1 * 2^(k+1)) (2^(d-(k+1))) (fun j => PagesSpreadW.blk w2 k f (2*j+1) * 2^(w2 * 2^k)) := by
    rw [hsc, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hblk : ∀ j, PagesSpreadW.blk w2 (k+1) f j =
      PagesSpreadW.blk w2 k f (2*j) + PagesSpreadW.blk w2 k f (2*j+1) * 2^(w2 * 2^k) := by
    intro j
    obtain ⟨h1, h2⟩ := PagesSpreadW.blk_split w2 k f hf j
    have h3 : Nat.mod (PagesSpreadW.blk w2 (k+1) f j) (2^(w2 * 2^k)) +
        2^(w2 * 2^k) * (PagesSpreadW.blk w2 (k+1) f j / 2^(w2 * 2^k)) = PagesSpreadW.blk w2 (k+1) f j :=
      Nat.mod_add_div _ _
    rw [Nat.shiftRight_eq_div_pow] at h2
    rw [h1, h2] at h3
    rw [Nat.mul_comm (PagesSpreadW.blk w2 k f (2*j+1))]
    omega
  unfold Pilot.NodesP.cmpStep
  simp only [ChainUW.natStrict_eq, Nat.one_shiftLeft]
  rw [hin, hM, hlo, hsub, hshr, pack_add]
  exact pack_congr _ _ (fun j _ => (hblk j).symm)
theorem cmpLev_blk (w1 w2 d : ℕ) (h21 : w2 ≤ w1) (hw2 : 0 < w2) (f : ℕ → ℕ) (hf : ∀ i, f i < 2^w2) :
    ∀ j, j ≤ d → Pilot.NodesP.cmpLev w1 w2 d j (packed w1 (2^d) f) =
      packed (w1 * 2^j) (2^(d-j)) (PagesSpreadW.blk w2 j f)
  | 0, _ => by
    rw [Pilot.NodesP.cmpLev, pow_zero, Nat.mul_one, Nat.sub_zero]
    exact pack_congr _ _ (fun j _ => (PagesSpreadW.blk_zero w2 f j).symm)
  | j+1, hj => by
    rw [Pilot.NodesP.cmpLev, cmpLev_blk w1 w2 d h21 hw2 f hf j (by omega)]
    exact cmpStep_blk w1 w2 d j h21 hw2 (by omega) f hf
theorem compW_packed {w1 w2 d : ℕ} (h21 : w2 ≤ w1) (hw2 : 0 < w2) (f : ℕ → ℕ) (hf : Fits w2 (2^d) f) :
    Pilot.NodesP.compW w1 w2 d (packed w1 (2^d) f) = packed w2 (2^d) f := by
  have hf' : ∀ i, (fun i => if i < 2^d then f i else 0) i < 2^w2 := by
    intro i
    show (if i < 2^d then f i else 0) < 2^w2
    split
    · next hi => exact hf i hi
    · exact Nat.two_pow_pos _
  have e1 : ∀ w, packed w (2^d) f = packed w (2^d) (fun i => if i < 2^d then f i else 0) := fun w =>
    pack_congr _ _ (fun i hi => by
      show f i = if i < 2^d then f i else 0
      rw [ite_eq_left hi])
  unfold Pilot.NodesP.compW
  rw [e1 w1, e1 w2, cmpLev_blk w1 w2 d h21 hw2 _ hf' d le_rfl, Nat.sub_self, pow_zero, SwarWord.packed_one]
  unfold PagesSpreadW.blk
  simp only [Nat.mul_zero, Nat.zero_add]
theorem reG_eq {L1 L2 hs w nW d F : ℕ} {W P : ℕ → ℕ} (hK : 0 < hs * w) (hL1 : L1 = 2 * (hs * w))
    (hL2 : hs * w ≤ L2) (h21 : L2 ≤ L1) (hnd : nW ≤ 2^d) (hW : Fits L1 nW W)
    (hP : ∀ l < nW, W l >>> (hs * w) = P l) (hPf : Fits (hs * w) nW P) :
    Pilot.NodesPK.reG L1 L2 hs w nW d (packed L1 nW W + (F <<< (L1 * nW))) =
      packed L2 nW P + (F <<< (L2 * nW)) := by
  subst hL1
  have hL1p : 0 < 2 * (hs * w) := by omega
  have hlt := packed_lt (2 * (hs * w)) nW W hW
  have e1 : (packed (2 * (hs * w)) nW W + (F <<< (2 * (hs * w) * nW))) &&& Pilot.lowMask (2 * (hs * w) * nW) =
      packed (2 * (hs * w)) nW W := by
    rw [plm, and_lowMask, Nat.shiftLeft_eq, lmod_add_mul_right, lmod_of_lt hlt]
  have e2 : (packed (2 * (hs * w)) nW W + (F <<< (2 * (hs * w) * nW))) >>> (2 * (hs * w) * nW) = F :=
    shr_add_shl hlt
  have e3 : Pilot.ones (2 * (hs * w)) nW * Pilot.lowMask (hs * w) =
      packed (2 * (hs * w)) nW (fun _ => 2^(hs * w) - 1) := by
    rw [pones, plm, lowMask_eq]
    exact constant_eq _ _ _ hL1p
  have hM : 2^(hs * w) - 1 < 2^(hs * w) := Nat.sub_lt (Nat.two_pow_pos _) (by norm_num)
  have e4 := shr_mask hK (le_refl nW) W P hW hP hM
  have e5 : packed (2 * (hs * w)) nW (fun l => P l &&& (2^(hs * w) - 1)) = packed (2 * (hs * w)) nW P := by
    apply pack_congr
    intro l hl
    show P l &&& (2^(hs * w) - 1) = P l
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (hPf l hl)
  have hPf2 : Fits L2 nW P := fun l hl => lt_of_lt_of_le (hPf l hl) (Nat.pow_le_pow_right (by norm_num) hL2)
  have ext : ∀ v, packed v nW P = packed v (2^d) (fun l => if l < nW then P l else 0) := by
    intro v
    have h := packed_extend v nW (2^d - nW) P
    rw [Nat.add_sub_cancel' hnd] at h
    exact h
  have hF' : Fits L2 (2^d) (fun l => if l < nW then P l else 0) := by
    intro l _
    show (if l < nW then P l else 0) < 2^L2
    split
    · next h => exact hPf2 l h
    · exact Nat.two_pow_pos _
  unfold Pilot.NodesPK.reG
  rw [e1, e2, e3, e4, e5, ext (2 * (hs * w)), compW_packed h21 (by omega) _ hF', ← ext L2]
theorem fld_reGs {L1 L2 hs w nW d nf X i : ℕ} (hi : i < nf)
    (hlt : ∀ j < nf, Pilot.NodesPK.reG L1 L2 hs w nW d (Pilot.NodesU.fld (L1 * nW + 256 * hs) j X) <
      2^(L2 * nW + 256 * hs)) :
    Pilot.NodesU.fld (L2 * nW + 256 * hs) i (Pilot.NodesPK.reGs L1 L2 hs w nW d nf X) =
      Pilot.NodesPK.reG L1 L2 hs w nW d (Pilot.NodesU.fld (L1 * nW + 256 * hs) i X) := by
  unfold Pilot.NodesPK.reGs
  rw [fld_catW, PagesL1b.getD_map_range _ _ hi]
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact hlt j (List.mem_range.mp hj)
  · rw [List.length_map, List.length_range]
    exact hi
theorem biasW_eq {lb hs w n v : ℕ} (hlb0 : 0 < lb) :
    (Pilot.ones lb n * Pilot.NodesPK.subC w hs v) <<< (hs * w) =
      packed lb n (fun _ => packed w hs (fun _ => v) * 2^(hs * w)) := by
  rw [PagesSub.subC_eq, pones, constant_eq lb n _ hlb0, Nat.shiftLeft_eq, pack_scale]
theorem packed2_cast (lb hs w n : ℕ) (U : ℕ → ℕ → ℕ) :
    ((packed lb n (fun l => packed w hs (U l) * 2^(hs * w)) : ℕ) : ℤ) =
      ∑ l ∈ range n, ∑ b ∈ range hs, (U l b : ℤ) * 2^(lb * l + (hs + b) * w) := by
  simp only [packed, word]
  push_cast
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring
theorem bias_add {lb hs w n β : ℕ} (f : ℕ → ℕ → ℤ) (hf : ∀ l < n, ∀ b < hs, 0 ≤ f l b + β) :
    ((packed lb n (fun _ => packed w hs (fun _ => β) * 2^(hs * w)) : ℕ) : ℤ) +
      ∑ l ∈ range n, ∑ b ∈ range hs, f l b * 2^(lb * l + (hs + b) * w) =
    ((packed lb n (fun l => packed w hs (fun b => (f l b + β).toNat) * 2^(hs * w)) : ℕ) : ℤ) := by
  rw [packed2_cast, packed2_cast, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [Int.toNat_of_nonneg (hf l (Finset.mem_range.mp hl) b (Finset.mem_range.mp hb))]
  ring
theorem sign_comb {B A U : ℕ} {V : ℤ} (pos : Bool) (hB : (B : ℤ) + V = U)
    (hA : (A : ℤ) = if pos then V else -V) : (bif pos then B + A else B - A) = U := by
  cases pos
  · simp at hA
    show B - A = U
    omega
  · simp at hA
    show B + A = U
    omega
end PrimeAP.PagesPKRec
end
end
section
noncomputable section
namespace PrimeAP.PagesPKWin
open Finset CutSound.Word CutSound.Layout CutSound.PagesWord CutSound.PagesU1 CutSound.PagesU4
  PrimeAP.PagesPKRec
theorem dig_pk {w hs b : ℕ} {D : ℕ → ℕ} (hD : Fits w hs D) (hb : b < hs) :
    Nat.mod (packed w hs D >>> (b * w)) (2^w) = D b := by
  have h := laneE_word w hs D hD hb
  rw [laneE_div] at h
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm b w]
  exact h
theorem dig_data {w hs off0 b lo : ℕ} {D : ℕ → ℕ} (hoff : off0 = hs * w) (hlo : lo < 2^(hs * w))
    (hD : Fits w hs D) (hb : b < hs) :
    Nat.mod ((lo + packed w hs D * 2^(hs * w)) >>> (off0 + b * w)) (2^w) = D b := by
  subst hoff
  rw [Nat.shiftRight_add, lane_shr hlo]
  exact dig_pk hD hb
theorem dig_g {w hs b : ℕ} {D : ℕ → ℕ} (hD : Fits w hs D) (hb : b < hs) :
    Nat.mod (packed w hs D >>> (0 + b * w)) (2^w) = D b := by
  rw [Nat.zero_add]
  exact dig_pk hD hb
theorem planeL_packed {L n nr off w : ℕ} (hL : 0 < L) (hw : off + w ≤ L) (_hnr : nr ≤ n) (Wl dig : ℕ → ℕ)
    (hW : Fits L nr Wl) (hd : ∀ l < nr, Nat.mod (Wl l >>> off) (2^w) = dig l) :
    Pilot.NodesPK.planeL L n off w (packed L nr Wl) = packed L n (fun l => if l < nr then dig l else 0) := by
  have hwL : 2^w ≤ 2^L := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (by omega)
  have hdf : Fits L n (fun l => if l < nr then dig l else 0) := by
    intro l _
    show (if l < nr then dig l else 0) < 2^L
    split
    · next h =>
      rw [← hd l h]
      exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) hwL
    · exact Nat.two_pow_pos _
  have hMf : Fits L n (fun _ => 2^w - 1) := fun _ _ => by
    show 2^w - 1 < 2^L
    have := Nat.two_pow_pos w
    omega
  have hM : Pilot.ones L n * Pilot.lowMask w = packed L n (fun _ => 2^w - 1) := by
    rw [pones, plm, lowMask_eq]
    exact constant_eq _ _ _ hL
  unfold Pilot.NodesPK.planeL
  rw [hM]
  apply word_eq_of_testBit hL _ hdf
  · intro l hl i hi
    show ((packed L nr Wl >>> off) &&& packed L n (fun _ => 2^w - 1)).testBit (L * l + i) =
      (if l < nr then dig l else 0).testBit i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, word_testBit _ hMf hl hi, Nat.testBit_two_pow_sub_one]
    by_cases hiw : i < w
    · simp only [hiw, decide_true, Bool.and_true]
      by_cases hl' : l < nr
      · have e : off + (L * l + i) = L * l + (off + i) := by ring
        rw [e, word_testBit Wl hW hl' (show off + i < L by omega), ite_eq_left hl', ← hd l hl', SwarWord.bit_mod,
          Nat.testBit_shiftRight]
        simp [hiw]
      · have h1 : L * nr ≤ L * l := Nat.mul_le_mul_left L (by omega)
        rw [high_bit Wl hW (show L * nr ≤ off + (L * l + i) by omega), ite_eq_right hl', Nat.zero_testBit]
    · simp only [hiw, decide_false, Bool.and_false]
      by_cases hl' : l < nr
      · rw [ite_eq_left hl', ← hd l hl']
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w))
          (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show w ≤ i by omega)))).symm
      · rw [ite_eq_right hl', Nat.zero_testBit]
  · intro t ht
    rw [Nat.testBit_and, high_bit _ hMf ht, Bool.and_false]
theorem cut_rec {L nW gb nr F : ℕ} {Wl : ℕ → ℕ} (hW : Fits L nW Wl) (h : gb + nr ≤ nW) :
    Pilot.NodesU.cut L gb nr (packed L nW Wl + (F <<< (L * nW))) = packed L nr (fun l => Wl (gb + l)) := by
  rw [cut_add_shl _ _ h, cut_packed hW h]
theorem winP_eq {p : Pilot.NodesPK.PlanP} {Xs : List ℕ} {gb nr k j b F : ℕ} {Wl dig : ℕ → ℕ} (hL : 0 < p.L)
    (hoff : (p.lay.getD j (0, 0)).1 + b * (p.lay.getD j (0, 0)).2 + (p.lay.getD j (0, 0)).2 ≤ p.L)
    (hgn : gb + nr ≤ p.nW) (hnr : nr ≤ 2^p.h)
    (hrec : Pilot.NodesPK.recK p Xs k j = packed p.L p.nW Wl + (F <<< (p.L * p.nW))) (hW : Fits p.L p.nW Wl)
    (hd : ∀ l < nr, Nat.mod (Wl (gb + l) >>> ((p.lay.getD j (0, 0)).1 + b * (p.lay.getD j (0, 0)).2))
      (2^(p.lay.getD j (0, 0)).2) = dig l) :
    Pilot.NodesPK.winP p Xs gb nr k j b = packed p.L (2^p.h) (fun l => if l < nr then dig l else 0) := by
  unfold Pilot.NodesPK.winP
  rw [hrec, cut_rec hW hgn, Nat.one_shiftLeft]
  exact planeL_packed hL hoff hnr (fun l => Wl (gb + l)) dig (fun l hl => hW (gb + l) (by omega)) hd
theorem fold_pair {hs b : ℕ} (hb : b < hs) (S M : ℕ → ℕ) (hS : ∀ b < hs, S b < 2^128)
    (hM : ∀ b < hs, M b < 2^128) :
    (Pilot.NodesU.fld 128 0 (Pilot.NodesU.fld 256 b
        (Pilot.NodesU.catW 256 ((List.range hs).map fun b => S b + (M b <<< 128)))),
      Pilot.NodesU.fld 128 1 (Pilot.NodesU.fld 256 b
        (Pilot.NodesU.catW 256 ((List.range hs).map fun b => S b + (M b <<< 128))))) = (S b, M b) := by
  rw [folds_fld hb S M hS hM, pair_fld0 (hS b hb), pair_fld1 (hS b hb) (hM b hb)]
theorem foldK_zero {p : Pilot.NodesPK.PlanP} {Xs : List ℕ} {k b j hs : ℕ} {Wl S M : ℕ → ℕ} (hb : b < hs)
    (hW : Fits p.L p.nW Wl) (hS : ∀ b < hs, S b < 2^128) (hM : ∀ b < hs, M b < 2^128)
    (hrec : Pilot.NodesPK.recK p Xs k j = packed p.L p.nW Wl +
      (Pilot.NodesU.catW 256 ((List.range hs).map fun b => S b + (M b <<< 128)) <<< (p.L * p.nW))) :
    Pilot.NodesPK.foldK p Xs 0 k b j = (S b, M b) := by
  unfold Pilot.NodesPK.foldK
  simp only [ChainUW.natStrict_eq]
  rw [hrec, shr_add_shl (packed_lt _ _ _ hW)]
  exact fold_pair hb S M hS hM
theorem fold1_eq {p : Pilot.NodesPK.PlanP} {R1s : List ℕ} {b j hs : ℕ} {S M : ℕ → ℕ} (hb : b < hs)
    (hS : ∀ b < hs, S b < 2^128) (hM : ∀ b < hs, M b < 2^128)
    (hr : Pilot.NodesU.fld (256 * p.hs) (p.src1.getD j (0, 0)).2 (R1s.getD (p.src1.getD j (0, 0)).1 0) =
      Pilot.NodesU.catW 256 ((List.range hs).map fun b => S b + (M b <<< 128))) :
    Pilot.NodesPK.fold1 p R1s b j = (S b, M b) := by
  unfold Pilot.NodesPK.fold1
  simp only [ChainUW.natStrict_eq]
  rw [hr]
  exact fold_pair hb S M hS hM
end PrimeAP.PagesPKWin
end
end
section
noncomputable section
namespace PrimeAP.PagesPKCls
open Finset CutSound.Word
theorem packK_eq (S : ℕ) (t : Pilot.NodesL.Tab) (xs : List ℕ) (q j : ℕ) :
    Pilot.NodesPK.packK S t xs q j =
      packed S xs.length (fun c => Pilot.LinT.part q (t.kA j (xs.getD c 0))) := by
  unfold Pilot.NodesPK.packK Pilot.NodesPK.packF
  rw [PagesL1.natSum_eq]
  simp only [packed, word, Nat.shiftLeft_eq, pow_mul]
theorem packB_eq (S : ℕ) (t : Pilot.NodesL.Tab) (xs : List ℕ) (beta q : ℕ) :
    Pilot.NodesPK.packB S t xs beta q = packed S xs.length (fun c =>
      ∑ j ∈ range t.J, Pilot.LinT.part q (t.kA j (xs.getD c 0)) * (t.biasA j * beta)) := by
  unfold Pilot.NodesPK.packB Pilot.NodesPK.packF
  simp only [PagesL1.natSum_eq, packed, word, Nat.shiftLeft_eq, pow_mul]
theorem packed_pad {w n nr : ℕ} (hnr : nr ≤ n) (f : ℕ → ℕ) :
    packed w n (fun l => if l < nr then f l else 0) = packed w nr f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnr
  show ∑ i ∈ range (nr + d), (if i < nr then f i else 0) * (2^w)^i = ∑ i ∈ range nr, f i * (2^w)^i
  rw [Finset.sum_range_add]
  have h2 : ∀ x ∈ range d, (if nr + x < nr then f (nr + x) else 0) * (2^w)^(nr + x) = 0 := fun x _ => by
    rw [ite_eq_right (show ¬(nr + x < nr) by omega), Nat.zero_mul]
  rw [Finset.sum_eq_zero h2, Nat.add_zero]
  exact Finset.sum_congr rfl (fun x hx => by rw [ite_eq_left (Finset.mem_range.mp hx)])
theorem pad_sub {S nc nr l : ℕ} (F : ℕ → ℕ) :
    (if l < nr then packed S nc F else 0) = packed S nc (fun c => if l < nr then F c else 0) := by
  by_cases h : l < nr
  · rw [ite_eq_left h]
    exact pack_congr S nc (fun c _ => (ite_eq_left h).symm)
  · rw [ite_eq_right h]
    have e : packed S nc (fun c => if l < nr then F c else 0) = packed S nc (fun _ => 0) :=
      pack_congr S nc (fun c _ => ite_eq_right h)
    rw [e]
    simp [packed, word]
theorem pk_mono {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i ≤ g i) : packed w n f ≤ packed w n g := by
  show ∑ i ∈ range n, f i * (2^w)^i ≤ ∑ i ∈ range n, g i * (2^w)^i
  exact Finset.sum_le_sum (fun i hi => Nat.mul_le_mul_right _ (h i (Finset.mem_range.mp hi)))
theorem lin2 {L S n nc J : ℕ} (Dp K : ℕ → ℕ → ℕ) :
    ∑ j ∈ range J, packed L n (Dp j) * packed S nc (K j) =
      packed L n (fun l => packed S nc (fun c => ∑ j ∈ range J, Dp j l * K j c)) := by
  have e : ∀ j ∈ range J, packed L n (Dp j) * packed S nc (K j) =
      packed L n (fun l => packed S nc (fun c => Dp j l * K j c)) := fun j _ => by
    rw [Nat.mul_comm (packed L n (Dp j)) (packed S nc (K j)), scale_pack L n (Dp j) (packed S nc (K j))]
    exact pack_congr L n (fun l _ => by
      show packed S nc (K j) * Dp j l = packed S nc (fun c => Dp j l * K j c)
      rw [Nat.mul_comm (packed S nc (K j)) (Dp j l), scale_pack S nc (K j) (Dp j l)])
  exact (Finset.sum_congr rfl e).trans ((PagesL1.packed_fsum L n (range J)
    (fun j l => packed S nc (fun c => Dp j l * K j c))).trans
    (pack_congr L n (fun l _ => PagesL1.packed_fsum S nc (range J) (fun j c => Dp j l * K j c))))
theorem sub_of_int {A B M : ℕ} (h : (A : ℤ) - (B : ℤ) = (M : ℤ)) : B ≤ A ∧ A - B = M := by
  omega
theorem lane_D {N J cnt : ℕ} {kx e : ℕ → ℤ} {D β : ℕ → ℕ}
    (hl : (N : ℤ) * (cnt : ℤ) = ∑ j ∈ range J, kx j * e j) (hd : ∀ j < J, (D j : ℤ) = e j + (β j : ℤ)) :
    ((N * cnt : ℕ) : ℤ) = ∑ j ∈ range J, kx j * ((D j : ℤ) - (β j : ℤ)) := by
  rw [Nat.cast_mul, hl]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [hd j (Finset.mem_range.mp hj)]
  ring
theorem wval_kA (J : ℕ) (k : ℕ → ℤ) (D β : ℕ → ℕ) :
    LaneG.wval J (fun j => (k j).toNat) (fun j => (-(k j)).toNat) D
      (∑ j ∈ range J, (-(k j)).toNat * β j) (∑ j ∈ range J, (k j).toNat * β j) =
      ∑ j ∈ range J, k j * ((D j : ℤ) - (β j : ℤ)) := by
  show ∑ j ∈ range J, ((((k j).toNat : ℕ) : ℤ) - (((-(k j)).toNat : ℕ) : ℤ)) * (D j : ℤ) +
      (((∑ j ∈ range J, (-(k j)).toNat * β j : ℕ) : ℤ) - ((∑ j ∈ range J, (k j).toNat * β j : ℕ) : ℤ)) = _
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Nat.cast_mul, Nat.cast_mul]
  linear_combination ((D j : ℤ) - (β j : ℤ)) * LaneG.toNat_pq (k j)
def pv (t : Pilot.NodesL.Tab) (beta : ℕ) (xs : List ℕ) (D : ℕ → ℕ → ℕ) (q r l c : ℕ) : ℕ :=
  ∑ j ∈ range t.J, D j l * Pilot.LinT.part q (t.kA j (xs.getD c 0)) +
    ∑ j ∈ range t.J, Pilot.LinT.part r (t.kA j (xs.getD c 0)) * (t.biasA j * beta)
theorem word_PQ {p : Pilot.NodesPK.PlanP} {t : Pilot.NodesL.Tab} {Xs : List ℕ} {gb nr k b q r : ℕ}
    {xs : List ℕ} {D : ℕ → ℕ → ℕ} (hL : 0 < p.L)
    (hw : ∀ j < t.J, Pilot.NodesPK.winP p Xs gb nr k j b = packed p.L nr (D j)) :
    Pilot.NodesL.natSum t.J (fun j => Pilot.NodesPK.winP p Xs gb nr k j b * Pilot.NodesPK.packK p.S t xs q j) +
      Pilot.ones p.L nr * Pilot.NodesPK.packB p.S t xs p.beta r =
      packed p.L nr (fun l => packed p.S xs.length (fun c => pv t p.beta xs D q r l c)) := by
  have e : ∀ j ∈ range t.J, Pilot.NodesPK.winP p Xs gb nr k j b * Pilot.NodesPK.packK p.S t xs q j =
      packed p.L nr (D j) * packed p.S xs.length (fun c => Pilot.LinT.part q (t.kA j (xs.getD c 0))) :=
    fun j hj => by rw [hw j (Finset.mem_range.mp hj), packK_eq]
  rw [PagesL1.natSum_eq, Finset.sum_congr rfl e,
    lin2 (L := p.L) (S := p.S) (n := nr) (nc := xs.length) (J := t.J) D
      (fun j c => Pilot.LinT.part q (t.kA j (xs.getD c 0))),
    packB_eq, PagesWord.pones, constant_eq p.L nr _ hL, pack_add]
  exact pack_congr _ _ (fun l _ => pack_add _ _ _ _)
theorem clsWP_eq {p : Pilot.NodesPK.PlanP} {t : Pilot.NodesL.Tab} {Xs : List ℕ} {gb nr k b : ℕ}
    {xs : List ℕ} {D : ℕ → ℕ → ℕ} {g : ℕ → ℕ → ℕ} (hN : 0 < t.N) (hL : 0 < p.L) (hnr : nr ≤ 2^p.h)
    (hwin : ∀ j < t.J, Pilot.NodesPK.winP p Xs gb nr k j b =
      packed p.L (2^p.h) (fun l => if l < nr then D j l else 0))
    (hlane : ∀ c < xs.length, ∀ l < nr, ((t.N * g c l : ℕ) : ℤ) =
      ∑ j ∈ range t.J, t.kA j (xs.getD c 0) * ((D j l : ℤ) - ((t.biasA j * p.beta : ℕ) : ℤ))) :
    Pilot.NodesPK.clsWP p t Xs gb nr k b xs =
      packed p.L nr (fun l => packed p.S xs.length (fun c => 6 * g c l)) := by
  have hw : ∀ j < t.J, Pilot.NodesPK.winP p Xs gb nr k j b = packed p.L nr (D j) :=
    fun j hj => (hwin j hj).trans (packed_pad hnr (D j))
  have hv : ∀ l < nr, ∀ c < xs.length, pv t p.beta xs D 1 0 l c ≤ pv t p.beta xs D 0 1 l c ∧
      pv t p.beta xs D 0 1 l c - pv t p.beta xs D 1 0 l c = t.N * g c l := by
    intro l hl c hc
    apply sub_of_int
    rw [hlane c hc l hl]
    unfold pv
    push_cast
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    linear_combination ((D j l : ℤ) - (t.biasA j : ℤ) * (p.beta : ℤ)) * PagesL1b.part_pq (t.kA j (xs.getD c 0))
  have hle : ∀ l < nr, packed p.S xs.length (fun c => pv t p.beta xs D 1 0 l c) ≤
      packed p.S xs.length (fun c => pv t p.beta xs D 0 1 l c) :=
    fun l hl => pk_mono (fun c hc => (hv l hl c hc).1)
  have hPQ : packed p.L nr (fun l => packed p.S xs.length (fun c => pv t p.beta xs D 0 1 l c)) -
      packed p.L nr (fun l => packed p.S xs.length (fun c => pv t p.beta xs D 1 0 l c)) =
      packed p.L nr (fun l => packed p.S xs.length (fun c => t.N * g c l)) := by
    rw [pack_sub _ _ _ _ hle]
    exact pack_congr _ _ (fun l hl => (pack_sub _ _ _ _ (fun c hc => (hv l hl c hc).1)).trans
      (pack_congr _ _ (fun c hc => (hv l hl c hc).2)))
  have hNs : packed p.L nr (fun l => packed p.S xs.length (fun c => t.N * g c l)) =
      t.N * packed p.L nr (fun l => packed p.S xs.length (fun c => g c l)) := by
    rw [scale_pack]
    exact pack_congr _ _ (fun l _ => (scale_pack _ _ _ _).symm)
  unfold Pilot.NodesPK.clsWP
  simp only [ChainUW.natStrict_eq]
  rw [word_PQ hL hw, word_PQ hL hw, hPQ, hNs, Nat.mul_div_cancel_left _ hN, scale_pack]
  exact pack_congr _ _ (fun l _ => scale_pack _ _ _ _)
theorem clsWP_sub {p : Pilot.NodesPK.PlanP} {t : Pilot.NodesL.Tab} {Xs : List ℕ} {gb nr k b : ℕ}
    {xs : List ℕ} {D : ℕ → ℕ → ℕ} {g : ℕ → ℕ → ℕ} (hN : 0 < t.N) (hL : 0 < p.L) (hnr : nr ≤ 2^p.h)
    (hwin : ∀ j < t.J, Pilot.NodesPK.winP p Xs gb nr k j b =
      packed p.L (2^p.h) (fun l => if l < nr then D j l else 0))
    (hlane : ∀ c < xs.length, ∀ l < nr, ((t.N * g c l : ℕ) : ℤ) =
      ∑ j ∈ range t.J, t.kA j (xs.getD c 0) * ((D j l : ℤ) - ((t.biasA j * p.beta : ℕ) : ℤ))) :
    Pilot.NodesPK.clsWP p t Xs gb nr k b xs =
      packed p.L (2^p.h) (fun l => packed p.S xs.length (fun c => if l < nr then 6 * g c l else 0)) := by
  rw [clsWP_eq hN hL hnr hwin hlane, ← packed_pad hnr]
  exact pack_congr _ _ (fun l _ => pad_sub _)
theorem stFieldK_eq {c bs beta : ℕ} {t : Pilot.NodesL.Tab} {x : ℕ} {fs : List (ℕ × ℕ)} {d : ℕ → ℕ → ℕ}
    {g : ℕ → ℕ → ℕ → ℕ} {k s : ℕ} (hN : 0 < t.N)
    (hl : ∀ L < c, ((t.N * g k (bs + L) s : ℕ) : ℤ) =
      ∑ j ∈ range t.J, t.kA j x * ((d j L : ℤ) - ((t.biasA j * beta : ℕ) : ℤ)))
    (hf : ∀ j < t.J, fs.getD j (0, 0) = (∑ L ∈ range c, d j L, ∑ L ∈ range c, L * d j L))
    (hz : ∀ b < bs, g k b s = 0) :
    Pilot.NodesL.stFieldL c bs beta t x fs =
      PagesU5.A0 g k s (bs + c) + (PagesU5.A1 g k s (bs + c) <<< 128) :=
  PagesL3.stField_of (d := d) hN (fun L hL => (hl L hL).trans
    (wval_kA t.J (fun j => t.kA j x) (fun j => d j L) (fun j => t.biasA j * beta)).symm) hf hz
def gS (G : ℕ → ℕ → ℕ) (k b s : ℕ) : ℕ := if s = 0 then G k b else 0
theorem gS_zero (G : ℕ → ℕ → ℕ) (k b : ℕ) : gS G k b 0 = G k b := by
  unfold gS
  exact ite_eq_left rfl
theorem gS_ne (G : ℕ → ℕ → ℕ) (k b s : ℕ) (hs : s ≠ 0) : gS G k b s = 0 := by
  unfold gS
  exact ite_eq_right hs
theorem A_ext {g : ℕ → ℕ → ℕ → ℕ} {k s N M : ℕ} (hNM : N ≤ M) (hz : ∀ b, N ≤ b → g k b s = 0) :
    PagesU5.A0 g k s M = PagesU5.A0 g k s N ∧ PagesU5.A1 g k s M = PagesU5.A1 g k s N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  unfold PagesU5.A0 PagesU5.A1
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have z0 : ∑ x ∈ range d, 6 * g k (N + x) s = 0 :=
    Finset.sum_eq_zero (fun x _ => by simp [hz (N + x) (by omega)])
  have z1 : ∑ x ∈ range d, (N + x) * (6 * g k (N + x) s) = 0 :=
    Finset.sum_eq_zero (fun x _ => by simp [hz (N + x) (by omega)])
  rw [z0, z1, Nat.add_zero, Nat.add_zero]
  exact ⟨rfl, rfl⟩
theorem fld_nest (X m s : ℕ) (hs : s < 6) :
    Pilot.NodesU.fld 256 (6 * m + s) X = Pilot.NodesU.fld 256 s (Pilot.NodesU.fld 1536 m X) := by
  rw [← PagesL2.fld_shr 256 (6 * m) s X, ← PagesL2.fld_low (wd := 256) (m := 6) (X >>> (256 * (6 * m))) hs]
  have e : Pilot.NodesU.fld 1536 m X = (X >>> (256 * (6 * m))) &&& Pilot.lowMask (256 * 6) := by
    unfold Pilot.NodesU.fld
    rw [show 256 * (6 * m) = 1536 * m by ring, show (256 * 6 : ℕ) = 1536 by norm_num]
  rw [e]
theorem fld256_lt {F s : ℕ} (hF : F < 2^256) : Pilot.NodesU.fld 256 s F = if s = 0 then F else 0 := by
  by_cases hs : s = 0
  · subst hs
    rw [ite_eq_left (rfl : (0:ℕ) = 0)]
    have h := PagesU4.pair_fld0 (W := 256) (a := F) (b := 0) hF
    rw [Nat.shiftLeft_eq, Nat.zero_mul, Nat.add_zero] at h
    exact h
  · rw [ite_eq_right hs]
    have e : F >>> (256 * s) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) (by omega)))
    show (F >>> (256 * s)) &&& Pilot.lowMask 256 = 0
    rw [e]
    simp
theorem stOK_cat {g : ℕ → ℕ → ℕ → ℕ} {F : ℕ → ℕ} {Wb : ℕ}
    (hF : ∀ k, 1 ≤ k → k ≤ 7 → F (k - 1) = PagesU5.A0 g k 0 Wb + (PagesU5.A1 g k 0 Wb <<< 128))
    (hA : ∀ k, 1 ≤ k → k ≤ 7 → PagesU5.A0 g k 0 Wb < 2^128 ∧ PagesU5.A1 g k 0 Wb < 2^128)
    (hz : ∀ k b s, s ≠ 0 → g k b s = 0) :
    PagesU5.StOK g (Pilot.NodesU.catW 1536 ((List.range 7).map F)) Wb := by
  have hlt : ∀ i < 7, F i < 2^256 := by
    intro i hi
    have e := hF (i + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at e
    rw [e]
    have hb := hA (i + 1) (by omega) (by omega)
    calc _ < 2^(128 + 128) := PagesU1.add_shl_lt hb.1 hb.2
      _ = 2^256 := by norm_num
  have hmem : ∀ y ∈ (List.range 7).map F, y < 2^1536 := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    have extend {x a b : ℕ} (hab : a ≤ b) (h : x < 2^a) : x < 2^b :=
      h.trans_le (Nat.pow_le_pow_right (show 0 < 2 by decide) hab)
    exact extend (a := 256) (b := 1536) (by decide) (hlt i (List.mem_range.mp hi))
  intro k hk1 hk7 s hs
  have hf : Pilot.NodesU.fld 1536 (k - 1) (Pilot.NodesU.catW 1536 ((List.range 7).map F)) = F (k - 1) := by
    rw [PagesU1.fld_catW (i := k - 1) hmem (by rw [List.length_map, List.length_range]; omega),
      PagesL1b.getD_map_range F 0 (show k - 1 < 7 by omega)]
  rw [PagesU7.stA_eq, PagesU7.stA_eq, fld_nest _ _ _ hs, hf, fld256_lt (hlt (k - 1) (by omega))]
  by_cases hs0 : s = 0
  · subst hs0
    rw [ite_eq_left (rfl : (0:ℕ) = 0), hF k hk1 hk7]
    have hb := hA k hk1 hk7
    exact ⟨PagesU4.pair_fld0 hb.1, PagesU4.pair_fld1 hb.1 hb.2⟩
  · rw [ite_eq_right hs0, PagesU5.fld_zero, PagesU5.fld_zero]
    have z0 : PagesU5.A0 g k s Wb = 0 := by
      unfold PagesU5.A0
      exact Finset.sum_eq_zero (fun b _ => by simp [hz k b s hs0])
    have z1 : PagesU5.A1 g k s Wb = 0 := by
      unfold PagesU5.A1
      exact Finset.sum_eq_zero (fun b _ => by simp [hz k b s hs0])
    exact ⟨z0.symm, z1.symm⟩
def stPF (p : Pilot.NodesPK.PlanP) (t : Pilot.NodesL.Tab) (Xs R1s : List ℕ) (gb b x i : ℕ) : ℕ :=
  if i = 0 then Pilot.NodesL.stFieldL p.n1 p.a0 p.beta t x ((List.range t.J).map (Pilot.NodesPK.fold1 p R1s b))
  else Pilot.NodesL.stFieldL (p.cs.getD (i - 1) 0 + gb) (p.bs.getD (i - 1) 0) p.beta t x
    ((List.range t.J).map (Pilot.NodesPK.foldK p Xs gb (i + 1) b))
theorem stP_eq (p : Pilot.NodesPK.PlanP) (t : Pilot.NodesL.Tab) (Xs R1s : List ℕ) (gb b x : ℕ) :
    Pilot.NodesPK.stP p t Xs R1s gb b x =
      Pilot.NodesU.catW 1536 ((List.range 7).map (stPF p t Xs R1s gb b x)) := rfl
theorem stPF_zero (p : Pilot.NodesPK.PlanP) (t : Pilot.NodesL.Tab) (Xs R1s : List ℕ) (gb b x : ℕ) :
    stPF p t Xs R1s gb b x 0 =
      Pilot.NodesL.stFieldL p.n1 p.a0 p.beta t x ((List.range t.J).map (Pilot.NodesPK.fold1 p R1s b)) := by
  unfold stPF
  exact ite_eq_left rfl
theorem stPF_k (p : Pilot.NodesPK.PlanP) (t : Pilot.NodesL.Tab) (Xs R1s : List ℕ) (gb b x : ℕ) {k : ℕ}
    (hk2 : 2 ≤ k) :
    stPF p t Xs R1s gb b x (k - 1) =
      Pilot.NodesL.stFieldL (p.cs.getD (k - 2) 0 + gb) (p.bs.getD (k - 2) 0) p.beta t x
        ((List.range t.J).map (Pilot.NodesPK.foldK p Xs gb k b)) := by
  unfold stPF
  rw [ite_eq_right (show ¬(k - 1 = 0) by omega), show k - 1 - 1 = k - 2 by omega, show k - 1 + 1 = k by omega]
theorem stP_ok_of {p : Pilot.NodesPK.PlanP} {t : Pilot.NodesL.Tab} {Xs R1s : List ℕ} {gb b x Wb : ℕ}
    {G : ℕ → ℕ → ℕ} {D : ℕ → ℕ → ℕ → ℕ} (hN : 0 < t.N)
    (hW1 : p.a0 + p.n1 ≤ Wb)
    (hWk : ∀ k, 2 ≤ k → k ≤ 7 → p.bs.getD (k - 2) 0 + (p.cs.getD (k - 2) 0 + gb) = Wb)
    (hl1 : ∀ L < p.n1, ((t.N * G 1 (p.a0 + L) : ℕ) : ℤ) =
      ∑ j ∈ range t.J, t.kA j x * ((D 1 j L : ℤ) - ((t.biasA j * p.beta : ℕ) : ℤ)))
    (hlk : ∀ k, 2 ≤ k → k ≤ 7 → ∀ L < p.cs.getD (k - 2) 0 + gb,
      ((t.N * G k (p.bs.getD (k - 2) 0 + L) : ℕ) : ℤ) =
        ∑ j ∈ range t.J, t.kA j x * ((D k j L : ℤ) - ((t.biasA j * p.beta : ℕ) : ℤ)))
    (hf1 : ∀ j < t.J, Pilot.NodesPK.fold1 p R1s b j =
      (∑ L ∈ range p.n1, D 1 j L, ∑ L ∈ range p.n1, L * D 1 j L))
    (hfk : ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < t.J, Pilot.NodesPK.foldK p Xs gb k b j =
      (∑ L ∈ range (p.cs.getD (k - 2) 0 + gb), D k j L, ∑ L ∈ range (p.cs.getD (k - 2) 0 + gb), L * D k j L))
    (hz1 : ∀ bb < p.a0, G 1 bb = 0)
    (hzk : ∀ k, 2 ≤ k → k ≤ 7 → ∀ bb < p.bs.getD (k - 2) 0, G k bb = 0)
    (hh1 : ∀ bb, p.a0 + p.n1 ≤ bb → G 1 bb = 0)
    (hA : ∀ k, 1 ≤ k → k ≤ 7 → PagesU5.A0 (gS G) k 0 Wb < 2^128 ∧ PagesU5.A1 (gS G) k 0 Wb < 2^128) :
    PagesU5.StOK (gS G) (Pilot.NodesPK.stP p t Xs R1s gb b x) Wb := by
  rw [stP_eq]
  refine stOK_cat (fun k hk1 hk7 => ?_) hA (fun k bb s hs => gS_ne G k bb s hs)
  by_cases hk : k = 1
  · subst hk
    rw [Nat.sub_self, stPF_zero]
    have e := stFieldK_eq (fs := (List.range t.J).map (Pilot.NodesPK.fold1 p R1s b)) (d := D 1) (g := gS G)
      (k := 1) (s := 0) (c := p.n1) (bs := p.a0) (beta := p.beta) (t := t) (x := x) hN
      (fun L hL => by rw [gS_zero]; exact hl1 L hL)
      (fun j hj => (PagesL1b.getD_map_range _ _ hj).trans (hf1 j hj))
      (fun bb hbb => by rw [gS_zero]; exact hz1 bb hbb)
    refine e.trans ?_
    obtain ⟨a0e, a1e⟩ := A_ext (g := gS G) (k := 1) (s := 0) hW1
      (fun bb hbb => by rw [gS_zero]; exact hh1 bb hbb)
    rw [a0e, a1e]
  · have hk2 : 2 ≤ k := by omega
    rw [stPF_k p t Xs R1s gb b x hk2]
    have e := stFieldK_eq (fs := (List.range t.J).map (Pilot.NodesPK.foldK p Xs gb k b)) (d := D k)
      (g := gS G) (k := k) (s := 0) (c := p.cs.getD (k - 2) 0 + gb) (bs := p.bs.getD (k - 2) 0)
      (beta := p.beta) (t := t) (x := x) hN
      (fun L hL => by rw [gS_zero]; exact hlk k hk2 hk7 L hL)
      (fun j hj => (PagesL1b.getD_map_range _ _ hj).trans (hfk k hk2 hk7 j hj))
      (fun bb hbb => by rw [gS_zero]; exact hzk k hk2 hk7 bb hbb)
    rw [e, hWk k hk2 hk7]
end PrimeAP.PagesPKCls
end
end
end

section
/-!
# Soundness of the window checks and the three-way fold

Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K04 and K13–K16
(Apache-2.0). Only the lemmas used for real channels are retained.
-/

open CutSound
section
noncomputable section
namespace PrimeAP.PagesPKChk
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW CutSound.PagesWord CutSound.PagesShort
  CutSound.PagesRows CutSound.PagesU1 CutSound.PagesU1b CutSound.PagesU5
theorem pk_cast (S nc : ℕ) (f : ℕ → ℕ) : ((packed S nc f : ℕ) : ℤ) = ∑ c ∈ range nc, (f c : ℤ) * 2^(S*c) := by
  simp only [packed, word]
  push_cast
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [pow_mul]
theorem packF_eq (S nc : ℕ) (f : ℕ → ℕ) : Pilot.NodesPK.packF S nc f = packed S nc f := by
  unfold Pilot.NodesPK.packF
  rw [PagesL1.natSum_eq]
  simp only [packed, word, Nat.shiftLeft_eq, pow_mul]
theorem subC_cast (nc v : ℕ) :
    ((Pilot.NodesPK.subC 96 nc v : ℕ) : ℤ) = ∑ c ∈ range nc, (v : ℤ) * 2^(96*c) := by
  rw [PagesSub.subC_eq, pk_cast]
def pkF (S nc : ℕ) (φ : ℕ → ℕ → ℕ → ℕ) (k l : ℕ) : ℕ := packed S nc (fun c => φ c k l)
theorem mvF_pk (n up dn S nc : ℕ) (φ : ℕ → ℕ → ℕ → ℕ) (k L : ℕ) :
    mvF n up dn (pkF S nc φ k) L = packed S nc (fun c => mvF n up dn (φ c k) L) := by
  unfold mvF
  by_cases h : L + dn < n ∧ up ≤ L + dn
  · rw [ite_eq_left h]
    exact pack_congr S nc (fun c _ => (ite_eq_left h).symm)
  · rw [ite_eq_right h]
    have e : packed S nc (fun c => if L + dn < n ∧ up ≤ L + dn then φ c k (L + dn - up) else 0) =
        packed S nc (fun _ => 0) := pack_congr S nc (fun c _ => ite_eq_right h)
    rw [e]
    simp [packed, word]
theorem comboL_pk (n S nc : ℕ) (e : Bool) (φ : ℕ → ℕ → ℕ → ℕ) (L : ℕ) :
    ∀ (ts : List Pilot.Nodes.OTerm) (ks : List ℕ),
      comboL n e ts (ks.map (pkF S nc φ)) L = ∑ c ∈ range nc, comboL n e ts (ks.map (φ c)) L * 2^(S*c)
  | [], _ => by
    show (0 : ℤ) = ∑ c ∈ range nc, (0 : ℤ) * 2^(S*c)
    simp
  | _ :: _, [] => by
    show (0 : ℤ) = ∑ c ∈ range nc, (0 : ℤ) * 2^(S*c)
    simp
  | t :: ts, k :: ks => by
    show comboL n e ts (ks.map (pkF S nc φ)) L +
        ((coefP e t : ℤ) - (coefN e t : ℤ)) * (mvF n t.up t.dn (pkF S nc φ k) L : ℤ) =
      ∑ c ∈ range nc, (comboL n e ts (ks.map (φ c)) L +
        ((coefP e t : ℤ) - (coefN e t : ℤ)) * (mvF n t.up t.dn (φ c k) L : ℤ)) * 2^(S*c)
    rw [comboL_pk n S nc e φ L ts ks, mvF_pk, pk_cast, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    ring
theorem ySum_pk (n Wb S nc : ℕ) (ts : List Pilot.Nodes.OTerm) (φ : ℕ → ℕ → ℕ → ℕ) (ks : List ℕ) (L : ℕ) :
    ySum n Wb ts (ks.map (pkF S nc φ)) L = ∑ c ∈ range nc, ySum n Wb ts (ks.map (φ c)) L * 2^(S*c) := by
  unfold ySum
  rw [comboL_pk n S nc false φ L ts ks, comboL_pk n S nc true φ L ts ks, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  ring
theorem pRun_pk (n Wb S nc : ℕ) (ts : List Pilot.Nodes.OTerm) (φ : ℕ → ℕ → ℕ → ℕ) (ks : List ℕ) (m : ℕ) :
    pRun n Wb ts (ks.map (pkF S nc φ)) m = ∑ c ∈ range nc, pRun n Wb ts (ks.map (φ c)) m * 2^(S*c) := by
  unfold pRun
  simp only [ySum_pk, Finset.sum_mul]
  exact Finset.sum_comm
theorem wins7_map (F : ℕ → ℕ → ℕ) : wins7 F = [1, 2, 3, 4, 5, 6, 7].map F := rfl
theorem comboL_w7 (n S nc : ℕ) (e : Bool) (ts : List Pilot.Nodes.OTerm) (φ : ℕ → ℕ → ℕ → ℕ) (L : ℕ) :
    comboL n e ts (wins7 (pkF S nc φ)) L = ∑ c ∈ range nc, comboL n e ts (wins7 (φ c)) L * 2^(S*c) :=
  comboL_pk n S nc e φ L ts [1, 2, 3, 4, 5, 6, 7]
theorem pRun_w7 (n Wb S nc : ℕ) (ts : List Pilot.Nodes.OTerm) (φ : ℕ → ℕ → ℕ → ℕ) (m : ℕ) :
    pRun n Wb ts (wins7 (pkF S nc φ)) m = ∑ c ∈ range nc, pRun n Wb ts (wins7 (φ c)) m * 2^(S*c) :=
  pRun_pk n Wb S nc ts φ [1, 2, 3, 4, 5, 6, 7] m
theorem comboL_loc (n n' : ℕ) (e : Bool) (L : ℕ) : ∀ (ts : List Pilot.Nodes.OTerm) (fs : List (ℕ → ℕ)),
    (∀ t ∈ ts, L + t.dn < n ∧ L + t.dn < n') → comboL n e ts fs L = comboL n' e ts fs L
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | t :: ts, f :: fs, h => by
    show comboL n e ts fs L + ((coefP e t : ℤ) - (coefN e t : ℤ)) * (mvF n t.up t.dn f L : ℤ) =
      comboL n' e ts fs L + ((coefP e t : ℤ) - (coefN e t : ℤ)) * (mvF n' t.up t.dn f L : ℤ)
    have ht := h t (by simp)
    have hm : mvF n t.up t.dn f L = mvF n' t.up t.dn f L := by
      unfold mvF
      by_cases hu : t.up ≤ L + t.dn
      · rw [ite_eq_left (show L + t.dn < n ∧ t.up ≤ L + t.dn from ⟨ht.1, hu⟩),
          ite_eq_left (show L + t.dn < n' ∧ t.up ≤ L + t.dn from ⟨ht.2, hu⟩)]
      · rw [ite_eq_right (show ¬(L + t.dn < n ∧ t.up ≤ L + t.dn) from fun hh => hu hh.2),
          ite_eq_right (show ¬(L + t.dn < n' ∧ t.up ≤ L + t.dn) from fun hh => hu hh.2)]
    rw [comboL_loc n n' e L ts fs (fun s hs => h s (by simp [hs])), hm]
theorem pRun_loc {n n' Wb : ℕ} (ts : List Pilot.Nodes.OTerm) (fs : List (ℕ → ℕ)) {m : ℕ}
    (h : ∀ t ∈ ts, m + t.dn ≤ n ∧ m + t.dn ≤ n') : pRun n Wb ts fs m = pRun n' Wb ts fs m := by
  unfold pRun
  refine Finset.sum_congr rfl (fun L hL => ?_)
  have hL' := Finset.mem_range.mp hL
  have hc : ∀ t ∈ ts, L + t.dn < n ∧ L + t.dn < n' := fun t ht => by
    have h1 := h t ht
    constructor <;> omega
  unfold ySum
  rw [comboL_loc n n' false L ts fs hc, comboL_loc n n' true L ts fs hc]
theorem run_num_long {Wb m : ℕ} (hm : m ≤ 2^16) (hWm : Wb + m ≤ 2^25) (ct : ℕ) (hct : ct ≤ 14466) :
    m * ((3 * (Wb + m) * 2178 + ct) * 2^33) < 2^90 := by
  have h1 : m * ((3 * (Wb + m) * 2178 + ct) * 2^33) ≤ 2^16 * ((3 * 2^25 * 2178 + 14466) * 2^33) := by
    gcongr
  calc _ ≤ 2^16 * ((3 * 2^25 * 2178 + 14466) * 2^33) := h1
    _ < 2^90 := by norm_num
theorem cls_bounds {n Wb : ℕ} (ts : List Pilot.Nodes.OTerm) (F : ℕ → ℕ → ℕ) (hF : ∀ k L, F k L ≤ 2^33)
    (hcs : csum false ts = 2178) (hct : csum true ts ≤ 14466) (h16 : n ≤ 2^16) (hWb : Wb + n ≤ 2^25) :
    (∀ L, -(2:ℤ)^95 ≤ comboL n false ts (wins7 F) L ∧ comboL n false ts (wins7 F) L < 2^95) ∧
    (∀ m ≤ n, -(2:ℤ)^90 < pRun n Wb ts (wins7 F) m ∧ pRun n Wb ts (wins7 F) m < 2^90) := by
  have hFb : ∀ f ∈ wins7 F, ∀ L < n, f L ≤ 2^33 := by
    intro f hf L _
    rw [wins7_map] at hf
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
    exact hF k L
  have n1 : (2178:ℤ) * 2^33 < 2^95 := by norm_num
  constructor
  · intro L
    have hb := comboL_bound n false (2^33) ts (wins7 F) hFb L
    rw [hcs] at hb
    push_cast at hb
    constructor <;> linarith [hb.1, hb.2]
  · intro m hm
    have hb := pRun_bound (n := n) (Wb := Wb) (m := m) (D := 2^33) ts (wins7 F) hFb
    rw [hcs] at hb
    have hnum := run_num_long (Wb := Wb) (m := m) (le_trans hm h16) (by omega) (csum true ts) hct
    have hnum' : ((m * ((3 * (Wb + m) * 2178 + csum true ts) * 2^33) : ℕ) : ℤ) < 2^90 := by exact_mod_cast hnum
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
theorem sub_val {nc : ℕ} (u : ℕ → ℤ) (hu : ∀ c < nc, -(2:ℤ)^95 ≤ u c ∧ u c < 2^95) :
    0 ≤ (∑ c ∈ range nc, u c * 2^(96*c)) + ((packed 96 nc (fun _ => 2^95) : ℕ) : ℤ) ∧
    (∑ c ∈ range nc, u c * 2^(96*c)) + ((packed 96 nc (fun _ => 2^95) : ℕ) : ℤ) < 2^(96*nc) := by
  have hu' : ∀ c < nc, -(2:ℤ)^(96-1) ≤ u c ∧ u c < 2^(96-1) := hu
  have e := PagesSub.sub_biased (S := 96) (nc := nc) u hu'
  have hf := PagesSub.sub_fits (S := 96) (nc := nc) (by norm_num) u hu'
  have hlt := packed_lt 96 nc _ hf
  have e2 : ((packed 96 nc (fun _ => 2^95) : ℕ) : ℤ) = ((packed 96 nc (fun _ => 2^(96-1)) : ℕ) : ℤ) := rfl
  rw [e2, e]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast hlt⟩
theorem sideP_rep {L n h Wb nc : ℕ} (ts : List Pilot.Nodes.OTerm) (φ : ℕ → ℕ → ℕ → ℕ) (Kp Kn : ℕ → ℕ)
    (hL : 96 * nc + 16 ≤ L) (hn4 : 4 ≤ n) (hn : n ≤ 2^40) (hh : n ≤ 2^h) (hd : ∀ t ∈ ts, t.dn ≤ n)
    (hφ : ∀ c < nc, ∀ k l, φ c k l < 2^96)
    (hG : ∀ c < nc, ∀ l < n, -(2:ℤ)^95 ≤ comboL n false ts (wins7 (φ c)) l ∧
      comboL n false ts (wins7 (φ c)) l < 2^95)
    (hP : ∀ c < nc, ∀ m < n, -(2:ℤ)^95 ≤ pRun n Wb ts (wins7 (φ c)) m ∧ pRun n Wb ts (wins7 (φ c)) m < 2^95) :
    Rep L (n - 4) (Pilot.Nodes.shortSide L n h (Pilot.NodesPK.subC 96 nc (2^95)) Wb (Pilot.NodesPK.packF 96 nc Kp)
        (Pilot.NodesPK.packF 96 nc Kn) ts ((wins7 (pkF 96 nc φ)).map (packed L n)))
      (fun j => ∑ c ∈ range nc, ((Kp c : ℤ) - (Kn c : ℤ) + pRun n Wb ts (wins7 (φ c)) (j + 4)) * 2^(96*c)) := by
  have hL0 : 0 < L := by omega
  have hpow : (2:ℕ)^(96*nc) ≤ 2^(L-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpowZ : (2:ℤ)^(96*nc) ≤ 2^(L-1) := by exact_mod_cast hpow
  have hpow1 : (2:ℕ)^(L-1) ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpowL : (2:ℤ)^(L-1) ≤ 2^L := by exact_mod_cast hpow1
  have hB0 : (0:ℤ) ≤ ((packed 96 nc (fun _ => 2^95) : ℕ) : ℤ) := Nat.cast_nonneg _
  have hB1n : packed 96 nc (fun _ => 2^95) < 2^(96*nc) := packed_lt 96 nc _ (fun _ _ => by norm_num)
  have hB1 : ((packed 96 nc (fun _ => 2^95) : ℕ) : ℤ) < 2^(96*nc) := by exact_mod_cast hB1n
  have hfL : ∀ f ∈ wins7 (pkF 96 nc φ), Fits L n f := by
    intro f hf l _
    rw [wins7_map] at hf
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
    exact lt_of_lt_of_le (packed_lt 96 nc _ (fun c hc => hφ c hc k l)) (le_trans hpow hpow1)
  have hGb : ∀ l < n, 0 ≤ comboL n false ts (wins7 (pkF 96 nc φ)) l +
        ((Pilot.NodesPK.subC 96 nc (2^95) : ℕ) : ℤ) ∧
      comboL n false ts (wins7 (pkF 96 nc φ)) l + ((Pilot.NodesPK.subC 96 nc (2^95) : ℕ) : ℤ) < 2^L := by
    intro l hl
    rw [comboL_w7, PagesSub.subC_eq]
    have hv : 0 ≤ (∑ c ∈ range nc, comboL n false ts (wins7 (φ c)) l * 2^(96*c)) +
          ((packed 96 nc (fun _ => 2^95) : ℕ) : ℤ) ∧
        (∑ c ∈ range nc, comboL n false ts (wins7 (φ c)) l * 2^(96*c)) +
          ((packed 96 nc (fun _ => 2^95) : ℕ) : ℤ) < 2^(96*nc) :=
      sub_val (fun c => comboL n false ts (wins7 (φ c)) l) (fun c hc => hG c hc l hl)
    exact ⟨hv.1, lt_of_lt_of_le hv.2 (le_trans hpowZ hpowL)⟩
  have hPL : ∀ m < n, -(2:ℤ)^(L-1) ≤ pRun n Wb ts (wins7 (pkF 96 nc φ)) m ∧
      pRun n Wb ts (wins7 (pkF 96 nc φ)) m < 2^(L-1) := by
    intro m hm
    rw [pRun_w7]
    have hv : 0 ≤ (∑ c ∈ range nc, pRun n Wb ts (wins7 (φ c)) m * 2^(96*c)) +
          ((packed 96 nc (fun _ => 2^95) : ℕ) : ℤ) ∧
        (∑ c ∈ range nc, pRun n Wb ts (wins7 (φ c)) m * 2^(96*c)) +
          ((packed 96 nc (fun _ => 2^95) : ℕ) : ℤ) < 2^(96*nc) :=
      sub_val (fun c => pRun n Wb ts (wins7 (φ c)) m) (fun c hc => hP c hc m hm)
    constructor <;> linarith [hv.1, hv.2]
  have hR := shortSide_rep L n h (Pilot.NodesPK.subC 96 nc (2^95)) Wb (Pilot.NodesPK.packF 96 nc Kp)
    (Pilot.NodesPK.packF 96 nc Kn) ts (wins7 (pkF 96 nc φ)) hL0 hn4 hn hh hd hfL hGb hPL
  refine rep_congr hR (fun j _ => ?_)
  show ((Pilot.NodesPK.packF 96 nc Kp : ℕ) : ℤ) - ((Pilot.NodesPK.packF 96 nc Kn : ℕ) : ℤ) +
      pRun n Wb ts (wins7 (pkF 96 nc φ)) (j + 4) =
    ∑ c ∈ range nc, ((Kp c : ℤ) - (Kn c : ℤ) + pRun n Wb ts (wins7 (φ c)) (j + 4)) * 2^(96*c)
  rw [packF_eq, packF_eq, pk_cast, pk_cast, pRun_w7, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  ring
theorem thrP_rep {L h nc tlW : ℕ} (_hL : 96 * nc + 16 ≤ L) (h96 : 96 ≤ L) (hh : 3 ≤ h)
    (hT : tlW = packed 96 (2^h - 5) (fun j => laneE 96 j tlW)) (hT90 : ∀ j < 2^h - 5, laneE 96 j tlW < 2^90) :
    Rep L (2^h - 5)
      (Pilot.NodesU.subW L (2^h - 5) (6 * (Pilot.NodesU.spreadW 96 L h tlW * Pilot.NodesPK.subC 96 nc 1))
        (Pilot.ones L (2^h - 5) * (6 * 2^89 * Pilot.NodesPK.subC 96 nc 1)))
      (fun j => ∑ c ∈ range nc, (6 * (laneE 96 j tlW : ℤ) - 6 * 2^89) * 2^(96*c)) := by
  have hL0 : 0 < L := by omega
  have hn8 : 8 ≤ 2^h := by
    calc 8 = 2^3 := by norm_num
      _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) hh
  have hfit : Fits 96 (2^h) (fun j => if j < 2^h - 5 then laneE 96 j tlW else 0) := by
    intro j _
    show (if j < 2^h - 5 then laneE 96 j tlW else 0) < 2^96
    split
    · next hj => exact lt_of_lt_of_le (hT90 j hj) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    · exact Nat.two_pow_pos _
  have e1 : packed 96 (2^h - 5) (fun j => laneE 96 j tlW) =
      packed 96 (2^h) (fun j => if j < 2^h - 5 then laneE 96 j tlW else 0) :=
    (PagesPKCls.packed_pad (by omega) _).symm
  have hs : Pilot.NodesU.spreadW 96 L h tlW =
      packed L (2^h) (fun j => if j < 2^h - 5 then laneE 96 j tlW else 0) := by
    calc Pilot.NodesU.spreadW 96 L h tlW =
        Pilot.NodesU.spreadW 96 L h (packed 96 (2^h) (fun j => if j < 2^h - 5 then laneE 96 j tlW else 0)) := by
          rw [← e1, ← hT]
      _ = packed L (2^h) (fun j => if j < 2^h - 5 then laneE 96 j tlW else 0) :=
          PagesSpreadW.spreadW_packed h96 hL0 _ hfit
  have e6 : 6 * (Pilot.NodesU.spreadW 96 L h tlW * Pilot.NodesPK.subC 96 nc 1) =
      packed L (2^h) (fun j => if j < 2^h - 5 then laneE 96 j tlW else 0) * Pilot.NodesPK.subC 96 nc 1 * 6 := by
    rw [hs]
    exact Nat.mul_comm _ _
  have hR1 := rep_mono (show 2^h - 5 ≤ 2^h by omega) (rep_scal 6 (rep_scal (Pilot.NodesPK.subC 96 nc 1)
    (rep_packed L (2^h) (fun j => if j < 2^h - 5 then laneE 96 j tlW else 0))))
  have hR2 := rep_scal (6 * 2^89 * Pilot.NodesPK.subC 96 nc 1) (ones_rep L (2^h - 5) hL0)
  have hRc : ((Pilot.NodesPK.subC 96 nc 1 : ℕ) : ℤ) = ∑ c ∈ range nc, (2:ℤ)^(96*c) := by
    rw [subC_cast]
    simp
  rw [e6]
  refine rep_congr (subW_rep hR1 hR2) (fun j hj => ?_)
  show ((if j < 2^h - 5 then laneE 96 j tlW else 0 : ℕ) : ℤ) * ((Pilot.NodesPK.subC 96 nc 1 : ℕ) : ℤ) *
      ((6 : ℕ) : ℤ) - 1 * ((6 * 2^89 * Pilot.NodesPK.subC 96 nc 1 : ℕ) : ℤ) =
    ∑ c ∈ range nc, (6 * (laneE 96 j tlW : ℤ) - 6 * 2^89) * 2^(96*c)
  rw [ite_eq_left hj, ← Finset.mul_sum]
  push_cast
  rw [hRc]
  ring
theorem w2_fld {p : Pilot.NodesPK.PlanP} (hS : p.S = 96) {n nc c : ℕ} (ψ : ℕ → ℕ → ℕ) (hc : c < nc)
    (hn : 2 ≤ n) (hL : 96 * nc ≤ p.L) (hψ : ∀ c < nc, ∀ l, ψ c l < 2^96) :
    ∀ L < 2, Pilot.NodesU.fld 96 L
      (Pilot.NodesPK.w2 p c (packed p.L n (fun l => packed 96 nc (fun c => ψ c l)))) = ψ c L := by
  have hF : Fits p.L n (fun l => packed 96 nc (fun c => ψ c l)) := fun l _ =>
    lt_of_lt_of_le (packed_lt 96 nc _ (fun c' hc' => hψ c' hc' l)) (Nat.pow_le_pow_right (by norm_num) hL)
  have h0 : Pilot.NodesU.fld p.L 0 (packed p.L n (fun l => packed 96 nc (fun c => ψ c l))) =
      packed 96 nc (fun c => ψ c 0) := fld_packed hF (by omega)
  have h1 : Pilot.NodesU.fld p.L 1 (packed p.L n (fun l => packed 96 nc (fun c => ψ c l))) =
      packed 96 nc (fun c => ψ c 1) := fld_packed hF (by omega)
  have a0 : Pilot.NodesU.fld p.S c (packed 96 nc (fun c => ψ c 0)) = ψ c 0 := by
    rw [hS]
    exact fld_packed (fun c' hc' => hψ c' hc' 0) hc
  have a1 : Pilot.NodesU.fld p.S c (packed 96 nc (fun c => ψ c 1)) = ψ c 1 := by
    rw [hS]
    exact fld_packed (fun c' hc' => hψ c' hc' 1) hc
  intro L hL2
  unfold Pilot.NodesPK.w2
  rw [h0, h1, a0, a1]
  interval_cases L
  · exact PagesU4.pair_fld0 (hψ c hc 0)
  · exact PagesU4.pair_fld1 (hψ c hc 0) (hψ c hc 1)
def phiT (G : ℕ → ℕ → ℕ → ℕ) (nr Wb c k l : ℕ) : ℕ := if l < nr then 6 * G c k (Wb + l) else 0
def winK (L n nc : ℕ) (φ : ℕ → ℕ → ℕ → ℕ) (k : ℕ) : ℕ := packed L n (pkF 96 nc φ k)
def uLo (p : Pilot.NodesPK.PlanP) (Wb : ℕ) (sts W : List ℕ) (φ : ℕ → ℕ → ℕ → ℕ) (n tlW c j : ℕ) : ℤ :=
  ((Pilot.NodesPK.kpl p Wb (sts.getD c 0) W c : ℕ) : ℤ) - ((Pilot.NodesPK.knl p Wb (sts.getD c 0) W c : ℕ) : ℤ) +
    pRun n Wb Pilot.Nodes.termsLo (wins7 (φ c)) (j + 4) - (6 * (laneE 96 j tlW : ℤ) - 6 * 2^89)
def uHi (p : Pilot.NodesPK.PlanP) (Wb : ℕ) (sts W : List ℕ) (φ : ℕ → ℕ → ℕ → ℕ) (n thW c j : ℕ) : ℤ :=
  (6 * (laneE 96 j thW : ℤ) - 6 * 2^89) -
    (((Pilot.NodesPK.kph p Wb (sts.getD c 0) W c : ℕ) : ℤ) - ((Pilot.NodesPK.knh p Wb (sts.getD c 0) W c : ℕ) : ℤ) +
      pRun n Wb Pilot.Nodes.termsHi (wins7 (φ c)) (j + 4))
set_option maxHeartbeats 1000000 in
theorem classOKP_sound {p : Pilot.NodesPK.PlanP} {nn Wb nr nc : ℕ} {sts W : List ℕ} {tlW thW : ℕ}
    {G : ℕ → ℕ → ℕ → ℕ} (hS : p.S = 96) (hnc : sts.length = nc) (hL : 96 * nc + 16 ≤ p.L) (h96 : 96 ≤ p.L)
    (h3 : 3 ≤ p.h)
    (h16 : p.h ≤ 16) (hnn : nn + 5 ≤ nr) (hnr : nr ≤ 2^p.h) (hWb : Wb + 2^p.h ≤ 2^25)
    (hSt : ∀ c < nc, StOK (PagesPKCls.gS (G c)) (sts.getD c 0) Wb)
    (hW : W = [winK p.L (2^p.h) nc (phiT G nr Wb) 2, winK p.L (2^p.h) nc (phiT G nr Wb) 3,
      winK p.L (2^p.h) nc (phiT G nr Wb) 4, winK p.L (2^p.h) nc (phiT G nr Wb) 5,
      winK p.L (2^p.h) nc (phiT G nr Wb) 6, winK p.L (2^p.h) nc (phiT G nr Wb) 7])
    (h1 : ∀ c < nc, ∀ l < nr, G c 1 (Wb + l) = 0)
    (hD : ∀ c < nc, ∀ k l, l < nr → 6 * G c k (Wb + l) ≤ 2^33)
    (htl : tlW = packed 96 (2^p.h - 5) (fun j => laneE 96 j tlW) ∧ ∀ j < 2^p.h - 5, laneE 96 j tlW < 2^90)
    (hth : thW = packed 96 (2^p.h - 5) (fun j => laneE 96 j thW) ∧ ∀ j < 2^p.h - 5, laneE 96 j thW < 2^90)
    (hc : Pilot.NodesPK.classOKP p nn Wb sts W tlW thW = true) :
    ∀ c < nc, ∀ j < nn,
      (laneE 96 j tlW : ℤ) - 2^89 ≤ (Split.shortF (fun k i => (G c k i : ℤ)) (Wb + 4 + j)).lo ∧
      (Split.shortF (fun k i => (G c k i : ℤ)) (Wb + 4 + j)).hi ≤ (laneE 96 j thW : ℤ) - 2^89 := by
  have hn8 : 8 ≤ 2^p.h := by
    calc 8 = 2^3 := by norm_num
      _ ≤ 2^p.h := Nat.pow_le_pow_right (by norm_num) h3
  have hn16 : 2^p.h ≤ 2^16 := Nat.pow_le_pow_right (by norm_num) h16
  have hn40 : 2^p.h ≤ 2^40 := le_trans hn16 (by norm_num)
  have hφ33 : ∀ c < nc, ∀ k l, phiT G nr Wb c k l ≤ 2^33 := by
    intro c hc k l
    unfold phiT
    split
    · next hl => exact hD c hc k l hl
    · exact Nat.zero_le _
  have hφ96 : ∀ c < nc, ∀ k l, phiT G nr Wb c k l < 2^96 :=
    fun c hc k l => lt_of_le_of_lt (hφ33 c hc k l) (by norm_num)
  have hz1 : winK p.L (2^p.h) nc (phiT G nr Wb) 1 = 0 := by
    have e : winK p.L (2^p.h) nc (phiT G nr Wb) 1 = packed p.L (2^p.h) (fun _ => 0) :=
      pack_congr _ _ (fun l _ => by
        show packed 96 nc (fun c => phiT G nr Wb c 1 l) = 0
        have e2 : packed 96 nc (fun c => phiT G nr Wb c 1 l) = packed 96 nc (fun _ => 0) :=
          pack_congr _ _ (fun c hc => by
            show phiT G nr Wb c 1 l = 0
            unfold phiT
            split
            · next hl => simp [h1 c hc l hl]
            · rfl)
        rw [e2]
        simp [packed, word])
    rw [e]
    simp [packed, word]
  have hlist : (0 :: W) = (wins7 (pkF 96 nc (phiT G nr Wb))).map (packed p.L (2^p.h)) := by
    have e : (wins7 (pkF 96 nc (phiT G nr Wb))).map (packed p.L (2^p.h)) =
        [winK p.L (2^p.h) nc (phiT G nr Wb) 1, winK p.L (2^p.h) nc (phiT G nr Wb) 2,
          winK p.L (2^p.h) nc (phiT G nr Wb) 3, winK p.L (2^p.h) nc (phiT G nr Wb) 4,
          winK p.L (2^p.h) nc (phiT G nr Wb) 5, winK p.L (2^p.h) nc (phiT G nr Wb) 6,
          winK p.L (2^p.h) nc (phiT G nr Wb) 7] := rfl
    rw [e, hz1, hW]
  have hWg : ∀ i < 6, W.getD i 0 = winK p.L (2^p.h) nc (phiT G nr Wb) (i + 2) := by
    intro i hi
    rw [hW]
    interval_cases i <;> rfl
  have hw : ∀ c < nc, ∀ i < 6, ∀ L < 2, Pilot.NodesU.fld 96 L (Pilot.NodesPK.w2 p c (W.getD i 0)) =
      6 * PagesPKCls.gS (G c) (i + 2) (Wb + L) 0 := by
    intro c hc i hi L hL2
    have e := w2_fld hS (n := 2^p.h) (nc := nc) (fun c l => phiT G nr Wb c (i + 2) l) hc (by omega) (by omega)
      (fun c' hc' l => hφ96 c' hc' (i + 2) l) L hL2
    rw [hWg i hi]
    refine e.trans ?_
    show phiT G nr Wb c (i + 2) L = 6 * PagesPKCls.gS (G c) (i + 2) (Wb + L) 0
    unfold phiT
    rw [ite_eq_left (show L < nr by omega), PagesPKCls.gS_zero]
  have h1' : ∀ c < nc, ∀ L < 2, 6 * PagesPKCls.gS (G c) 1 (Wb + L) 0 = 0 := fun c hc L hL2 => by
    simp [PagesPKCls.gS_zero, h1 c hc L (by omega)]
  have hKl : ∀ c < nc, ((Pilot.NodesPK.kpl p Wb (sts.getD c 0) W c : ℕ) : ℤ) -
      ((Pilot.NodesPK.knl p Wb (sts.getD c 0) W c : ℕ) : ℤ) = Klo (gz6 (PagesPKCls.gS (G c)) 0) Wb :=
    fun c hc => kLo_eq (PagesPKCls.gS (G c)) (s := 0) (by norm_num) (hSt c hc) (h1' c hc)
      (hw c hc 0 (by norm_num)) (hw c hc 1 (by norm_num)) (hw c hc 2 (by norm_num)) (hw c hc 3 (by norm_num))
      (hw c hc 4 (by norm_num)) (hw c hc 5 (by norm_num))
  have hKh : ∀ c < nc, ((Pilot.NodesPK.kph p Wb (sts.getD c 0) W c : ℕ) : ℤ) -
      ((Pilot.NodesPK.knh p Wb (sts.getD c 0) W c : ℕ) : ℤ) = Khi (gz6 (PagesPKCls.gS (G c)) 0) Wb :=
    fun c hc => kHi_eq (PagesPKCls.gS (G c)) (s := 0) (by norm_num) (hSt c hc) (h1' c hc)
      (hw c hc 0 (by norm_num)) (hw c hc 1 (by norm_num)) (hw c hc 2 (by norm_num)) (hw c hc 3 (by norm_num))
      (hw c hc 4 (by norm_num)) (hw c hc 5 (by norm_num))
  have hbLo := fun c (hc : c < nc) => cls_bounds (n := 2^p.h) (Wb := Wb) Pilot.Nodes.termsLo (phiT G nr Wb c)
    (fun k l => hφ33 c hc k l) csum_lo_false (by rw [csum_lo_true]; norm_num) hn16 hWb
  have hbHi := fun c (hc : c < nc) => cls_bounds (n := 2^p.h) (Wb := Wb) Pilot.Nodes.termsHi (phiT G nr Wb c)
    (fun k l => hφ33 c hc k l) csum_hi_false (le_of_eq csum_hi_true) hn16 hWb
  have n7 : (2:ℤ)^90 ≤ 2^95 := by norm_num
  have hdlo : ∀ t ∈ Pilot.Nodes.termsLo, t.dn ≤ 2^p.h := fun t ht =>
    le_trans (show t.dn ≤ 2 from (by decide : ∀ t ∈ Pilot.Nodes.termsLo, t.dn ≤ 2) t ht) (by omega)
  have hdhi : ∀ t ∈ Pilot.Nodes.termsHi, t.dn ≤ 2^p.h := fun t ht =>
    le_trans (show t.dn ≤ 2 from (by decide : ∀ t ∈ Pilot.Nodes.termsHi, t.dn ≤ 2) t ht) (by omega)
  have hRlo := sideP_rep (L := p.L) (n := 2^p.h) (h := p.h) (Wb := Wb) (nc := nc) Pilot.Nodes.termsLo
    (phiT G nr Wb) (fun c => Pilot.NodesPK.kpl p Wb (sts.getD c 0) W c)
    (fun c => Pilot.NodesPK.knl p Wb (sts.getD c 0) W c) hL (by omega) hn40 le_rfl hdlo hφ96
    (fun c hc l _ => (hbLo c hc).1 l)
    (fun c hc m hm => ⟨by linarith [((hbLo c hc).2 m hm.le).1], by linarith [((hbLo c hc).2 m hm.le).2]⟩)
  have hRhi := sideP_rep (L := p.L) (n := 2^p.h) (h := p.h) (Wb := Wb) (nc := nc) Pilot.Nodes.termsHi
    (phiT G nr Wb) (fun c => Pilot.NodesPK.kph p Wb (sts.getD c 0) W c)
    (fun c => Pilot.NodesPK.knh p Wb (sts.getD c 0) W c) hL (by omega) hn40 le_rfl hdhi hφ96
    (fun c hc l _ => (hbHi c hc).1 l)
    (fun c hc m hm => ⟨by linarith [((hbHi c hc).2 m hm.le).1], by linarith [((hbHi c hc).2 m hm.le).2]⟩)
  have hTl := thrP_rep (nc := nc) hL h96 h3 htl.1 htl.2
  have hTh := thrP_rep (nc := nc) hL h96 h3 hth.1 hth.2
  have hDlo := rep_mono (show nn ≤ 2^p.h - 5 by omega) (rep_congr
    (subW_rep (rep_mono (show 2^p.h - 5 ≤ 2^p.h - 4 by omega) hRlo) hTl)
    (v' := fun j => ∑ c ∈ range nc, uLo p Wb sts W (phiT G nr Wb) (2^p.h) tlW c j * 2^(96*c))
    (fun j _ => by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      unfold uLo
      ring))
  have hDhi := rep_mono (show nn ≤ 2^p.h - 5 by omega) (rep_congr
    (subW_rep hTh (rep_mono (show 2^p.h - 5 ≤ 2^p.h - 4 by omega) hRhi))
    (v' := fun j => ∑ c ∈ range nc, uHi p Wb sts W (phiT G nr Wb) (2^p.h) thW c j * 2^(96*c))
    (fun j _ => by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      unfold uHi
      ring))
  unfold Pilot.NodesPK.classOKP at hc
  simp only [ChainUW.natStrict_eq, Nat.one_shiftLeft, Bool.and_eq_true, hS, hnc] at hc
  obtain ⟨⟨hk, hlo⟩, hhi⟩ := hc
  rw [hlist] at hlo hhi
  have hK : ∀ c < nc, Pilot.NodesPK.kpl p Wb (sts.getD c 0) W c < 2^92 ∧
      Pilot.NodesPK.knl p Wb (sts.getD c 0) W c < 2^92 ∧ Pilot.NodesPK.kph p Wb (sts.getD c 0) W c < 2^92 ∧
      Pilot.NodesPK.knh p Wb (sts.getD c 0) W c < 2^92 := by
    intro c hc
    have h := (PagesL1.allBelow_spec _ _).mp hk c hc
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have n6 : (2:ℤ)^92 + 2^90 + 6 * 2^89 < 2^95 := by norm_num
  have n5 : (2:ℤ)^90 = 2 * 2^89 := by norm_num
  have huLo : ∀ j < nn, ∀ c < nc, -(2:ℤ)^(96-1) ≤ uLo p Wb sts W (phiT G nr Wb) (2^p.h) tlW c j ∧
      uLo p Wb sts W (phiT G nr Wb) (2^p.h) tlW c j < 2^(96-1) := by
    intro j hj c hc
    have k1 : ((Pilot.NodesPK.kpl p Wb (sts.getD c 0) W c : ℕ) : ℤ) < 2^92 := by exact_mod_cast (hK c hc).1
    have k2 : ((Pilot.NodesPK.knl p Wb (sts.getD c 0) W c : ℕ) : ℤ) < 2^92 := by exact_mod_cast (hK c hc).2.1
    have c1 : (0:ℤ) ≤ ((Pilot.NodesPK.kpl p Wb (sts.getD c 0) W c : ℕ) : ℤ) := Nat.cast_nonneg _
    have c2 : (0:ℤ) ≤ ((Pilot.NodesPK.knl p Wb (sts.getD c 0) W c : ℕ) : ℤ) := Nat.cast_nonneg _
    have hp := (hbLo c hc).2 (j + 4) (by omega)
    have t1 : ((laneE 96 j tlW : ℕ) : ℤ) < 2^90 := by exact_mod_cast htl.2 j (by omega)
    have t0 : (0:ℤ) ≤ (laneE 96 j tlW : ℤ) := Nat.cast_nonneg _
    have n4 : (2:ℤ)^(96-1) = 2^95 := by norm_num
    rw [n4]
    unfold uLo
    constructor <;> linarith [hp.1, hp.2]
  have huHi : ∀ j < nn, ∀ c < nc, -(2:ℤ)^(96-1) ≤ uHi p Wb sts W (phiT G nr Wb) (2^p.h) thW c j ∧
      uHi p Wb sts W (phiT G nr Wb) (2^p.h) thW c j < 2^(96-1) := by
    intro j hj c hc
    have k3 : ((Pilot.NodesPK.kph p Wb (sts.getD c 0) W c : ℕ) : ℤ) < 2^92 := by exact_mod_cast (hK c hc).2.2.1
    have k4 : ((Pilot.NodesPK.knh p Wb (sts.getD c 0) W c : ℕ) : ℤ) < 2^92 := by exact_mod_cast (hK c hc).2.2.2
    have c3 : (0:ℤ) ≤ ((Pilot.NodesPK.kph p Wb (sts.getD c 0) W c : ℕ) : ℤ) := Nat.cast_nonneg _
    have c4 : (0:ℤ) ≤ ((Pilot.NodesPK.knh p Wb (sts.getD c 0) W c : ℕ) : ℤ) := Nat.cast_nonneg _
    have hp := (hbHi c hc).2 (j + 4) (by omega)
    have t1 : ((laneE 96 j thW : ℕ) : ℤ) < 2^90 := by exact_mod_cast hth.2 j (by omega)
    have t0 : (0:ℤ) ≤ (laneE 96 j thW : ℤ) := Nat.cast_nonneg _
    have n4 : (2:ℤ)^(96-1) = 2^95 := by norm_num
    rw [n4]
    unfold uHi
    constructor <;> linarith [hp.1, hp.2]
  have sL := PagesSub.subNonneg_spec (u := fun c j => uLo p Wb sts W (phiT G nr Wb) (2^p.h) tlW c j)
    (by norm_num) (by omega) hDlo huLo hlo
  have sH := PagesSub.subNonneg_spec (u := fun c j => uHi p Wb sts W (phiT G nr Wb) (2^p.h) thW c j)
    (by norm_num) (by omega) hDhi huHi hhi
  intro c hc j hj
  have a := sL j hj c hc
  have b := sH j hj c hc
  have hF : ∀ k L, L < nr → ((phiT G nr Wb c k L : ℕ) : ℤ) = gz6 (PagesPKCls.gS (G c)) 0 k (Wb + L) := by
    intro k L hL'
    show ((if L < nr then 6 * G c k (Wb + L) else 0 : ℕ) : ℤ) =
      ((6 * PagesPKCls.gS (G c) k (Wb + L) 0 : ℕ) : ℤ)
    rw [ite_eq_left hL', PagesPKCls.gS_zero]
  have hlo2 : pRun (2^p.h) Wb Pilot.Nodes.termsLo (wins7 (phiT G nr Wb c)) (j + 4) =
      pRun nr Wb Pilot.Nodes.termsLo (wins7 (phiT G nr Wb c)) (j + 4) :=
    pRun_loc _ _ (fun t ht => by
      have h2 := (by decide : ∀ t ∈ Pilot.Nodes.termsLo, t.dn ≤ 2) t ht
      constructor <;> omega)
  have hhi2 : pRun (2^p.h) Wb Pilot.Nodes.termsHi (wins7 (phiT G nr Wb c)) (j + 4) =
      pRun nr Wb Pilot.Nodes.termsHi (wins7 (phiT G nr Wb c)) (j + 4) :=
    pRun_loc _ _ (fun t ht => by
      have h2 := (by decide : ∀ t ∈ Pilot.Nodes.termsHi, t.dn ≤ 2) t ht
      constructor <;> omega)
  have sLo := shortLo_lanes (gz6 (PagesPKCls.gS (G c)) 0) (phiT G nr Wb c) nr Wb j (by omega) hF
  have sHi := shortHi_lanes (gz6 (PagesPKCls.gS (G c)) 0) (phiT G nr Wb c) nr Wb j (by omega) hF
  have six := shortF_six (PagesPKCls.gS (G c)) 0 (Wb + 4 + j)
  have hg : (fun k i => ((PagesPKCls.gS (G c) k i 0 : ℕ) : ℤ)) = (fun k i => (G c k i : ℤ)) := by
    funext k i
    rw [PagesPKCls.gS_zero]
  rw [hg] at six
  have eL := hKl c hc
  have eH := hKh c hc
  have a' : 0 ≤ uLo p Wb sts W (phiT G nr Wb) (2^p.h) tlW c j := a
  have b' : 0 ≤ uHi p Wb sts W (phiT G nr Wb) (2^p.h) thW c j := b
  unfold uLo at a'
  unfold uHi at b'
  rw [hlo2] at a'
  rw [hhi2] at b'
  constructor
  · linarith [six.1]
  · linarith [six.2]
set_option maxHeartbeats 1000000 in
theorem chkWordP_sound {p : Pilot.NodesPK.PlanP} {t : Pilot.NodesL.Tab} {Xs R1s : List ℕ} {gb nn nr b : ℕ}
    {xs : List ℕ} {tlW thW : ℕ} {G : ℕ → ℕ → ℕ → ℕ} (hS : p.S = 96) (h96 : 96 ≤ p.L) (h3 : 3 ≤ p.h)
    (h16 : p.h ≤ 16)
    (hWb : p.Wb0 + gb + 2^p.h ≤ 2^25)
    (hSt : ∀ c < xs.length, StOK (PagesPKCls.gS (G c)) (Pilot.NodesPK.stP p t Xs R1s gb b (xs.getD c 0))
      (p.Wb0 + gb))
    (hW : (List.range 6).map (fun i => Pilot.NodesPK.clsWP p t Xs gb nr (i + 2) b xs) =
      [winK p.L (2^p.h) xs.length (phiT G nr (p.Wb0 + gb)) 2, winK p.L (2^p.h) xs.length (phiT G nr (p.Wb0 + gb)) 3,
        winK p.L (2^p.h) xs.length (phiT G nr (p.Wb0 + gb)) 4, winK p.L (2^p.h) xs.length (phiT G nr (p.Wb0 + gb)) 5,
        winK p.L (2^p.h) xs.length (phiT G nr (p.Wb0 + gb)) 6, winK p.L (2^p.h) xs.length (phiT G nr (p.Wb0 + gb)) 7])
    (h1 : ∀ c < xs.length, ∀ l < nr, G c 1 (p.Wb0 + gb + l) = 0)
    (hD : ∀ c < xs.length, ∀ k l, l < nr → 6 * G c k (p.Wb0 + gb + l) ≤ 2^33)
    (hc : Pilot.NodesPK.chkWordP p t Xs R1s gb nn nr b xs tlW thW = true) :
    ∀ c < xs.length, ∀ j < nn,
      (laneE 96 j tlW : ℤ) - 2^89 ≤ (Split.shortF (fun k i => (G c k i : ℤ)) (p.Wb0 + gb + 4 + j)).lo ∧
      (Split.shortF (fun k i => (G c k i : ℤ)) (p.Wb0 + gb + 4 + j)).hi ≤ (laneE 96 j thW : ℤ) - 2^89 := by
  unfold Pilot.NodesPK.chkWordP at hc
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.one_shiftLeft] at hc
  obtain ⟨⟨⟨⟨⟨⟨htl, hth⟩, hnn⟩, _⟩, hnr⟩, hSL⟩, hok⟩ := hc
  have htl' := lanesBelow_spec (w := 96) (by norm_num) (by norm_num) htl
  have hth' := lanesBelow_spec (w := 96) (by norm_num) (by norm_num) hth
  have hlen : (xs.map (Pilot.NodesPK.stP p t Xs R1s gb b)).length = xs.length := by simp
  have hL : 96 * xs.length + 16 ≤ p.L := by
    rw [hS] at hSL
    exact hSL
  exact classOKP_sound (nc := xs.length) (G := G) hS hlen hL h96 h3 h16 hnn hnr hWb
    (fun c hc => by
      rw [PagesL2.getD_map_lt (Pilot.NodesPK.stP p t Xs R1s gb b) 0 0 xs c hc]
      exact hSt c hc)
    hW h1 hD htl' hth' hok
end PrimeAP.PagesPKChk
end
end
section
noncomputable section
namespace PrimeAP.PagesPKRec2
open Finset CutSound.Word CutSound.Layout CutSound.PagesWord CutSound.PagesU1
def nxtLo (c : ℕ) (lo : ℕ → ℕ) (l : ℕ) : ℕ := if l + 1 < c then lo (l + 1) else 0
def shDig (hs w : ℕ) (D : ℕ → ℕ) (g b : ℕ) : ℕ := if b < hs then D b else laneE w (b - hs) g
theorem shDig_pos {hs w : ℕ} (D : ℕ → ℕ) (g : ℕ) {b : ℕ} (hb : b < hs) : shDig hs w D g b = D b := by
  unfold shDig
  exact ite_eq_left hb
theorem shDig_neg {hs w : ℕ} (D : ℕ → ℕ) (g : ℕ) {b : ℕ} (hb : ¬ b < hs) :
    shDig hs w D g b = laneE w (b - hs) g := by
  unfold shDig
  exact ite_eq_right hb
theorem shDig_lt {hs w : ℕ} {D : ℕ → ℕ} (hD : Fits w hs D) (g b : ℕ) : shDig hs w D g b < 2^w := by
  by_cases hb : b < hs
  · rw [shDig_pos D g hb]
    exact hD b hb
  · rw [shDig_neg D g hb]
    exact lane_lt w _ g
theorem nxtLo_lt {c K : ℕ} {lo : ℕ → ℕ} (hlo : ∀ l < c, lo l < 2^K) (l : ℕ) : nxtLo c lo l < 2^K := by
  unfold nxtLo
  by_cases h : l + 1 < c
  · rw [ite_eq_left h]
    exact hlo (l + 1) h
  · rw [ite_eq_right h]
    exact Nat.two_pow_pos K
theorem laneE_zero (w j : ℕ) : laneE w j 0 = 0 := by
  rw [PagesPKRec.laneE_div, Nat.zero_div]
  exact Nat.zero_mod _
theorem laneE_nxt0 (w j c l : ℕ) : laneE w j (nxtLo c (fun _ => 0) l) = 0 := by
  have e : nxtLo c (fun _ => 0) l = 0 := by
    unfold nxtLo
    split <;> rfl
  rw [e, laneE_zero]
theorem gmask0_ext (w : ℕ) {hs Kc : ℕ} (h1 : hs ≤ 3 * Kc) (h2 : 3 * Kc ≤ hs + 2) :
    Pilot.CheckP.gmask0 hs w = Pilot.CheckP.gmask0 (3 * Kc) w := by
  obtain ⟨e, he⟩ : ∃ e, 3 * Kc = hs + e := ⟨3 * Kc - hs, by omega⟩
  have hz : word (2^w) e (fun j => if Nat.mod (hs + j) 3 = 0 then 2^w - 1 else 0) = 0 := by
    show ∑ j ∈ range e, (if Nat.mod (hs + j) 3 = 0 then 2^w - 1 else 0) * (2^w)^j = 0
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hm : ¬ Nat.mod (hs + j) 3 = 0 := by
      show ¬ (HMod.hMod (hs + j) (3 : ℕ) : ℕ) = 0
      omega
    show (if Nat.mod (hs + j) 3 = 0 then 2^w - 1 else 0) * (2^w)^j = 0
    rw [ite_eq_right hm, Nat.zero_mul]
  have hsplit : word (2^w) (hs + e) (fun b => if Nat.mod b 3 = 0 then 2^w - 1 else 0) =
      word (2^w) hs (fun b => if Nat.mod b 3 = 0 then 2^w - 1 else 0) +
        (2^w)^hs * word (2^w) e (fun j => if Nat.mod (hs + j) 3 = 0 then 2^w - 1 else 0) :=
    word_split (2^w) hs e (fun b => if Nat.mod b 3 = 0 then 2^w - 1 else 0)
  rw [hz, Nat.mul_zero, Nat.add_zero] at hsplit
  rw [PagesPKRec.gmask0_eq w hs, PagesPKRec.gmask0_eq w (3 * Kc), he]
  exact hsplit.symm
theorem testBit_low {a b K i : ℕ} (ha : a < 2^K) (hi : i < K) : (a + b * 2^K).testBit i = a.testBit i := by
  have e := SwarWord.bit_mod (a + b * 2^K) K i
  rw [lmod_add_mul_right, lmod_of_lt ha] at e
  rw [e]
  simp only [hi, decide_true, Bool.true_and]
theorem shr_bit {K c l i : ℕ} (V : ℕ → ℕ) (hV : Fits (2 * K) c V) (hl : l < c) (hi : i < 2 * K) :
    (packed (2 * K) c V).testBit (K + (2 * K * l + i)) =
      (V l >>> K + (if l + 1 < c then Nat.mod (V (l + 1)) (2^K) else 0) * 2^K).testBit i := by
  have hhi : V l >>> K < 2^K := by
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add, ← two_mul]
    exact hV l hl
  by_cases hiK : i < K
  · have e1 : K + (2 * K * l + i) = 2 * K * l + (K + i) := by ring
    rw [e1, word_testBit V hV hl (show K + i < 2 * K by omega), testBit_low hhi hiK, Nat.testBit_shiftRight]
  · obtain ⟨i', rfl⟩ : ∃ i', i = K + i' := ⟨i - K, by omega⟩
    have hi' : i' < K := by omega
    have e2 : (V l >>> K + (if l + 1 < c then Nat.mod (V (l + 1)) (2^K) else 0) * 2^K).testBit (K + i') =
        (if l + 1 < c then Nat.mod (V (l + 1)) (2^K) else 0).testBit i' := by
      rw [← Nat.testBit_shiftRight, PagesPKRec.lane_shr hhi]
    rw [e2]
    by_cases hl1 : l + 1 < c
    · have e3 : K + (2 * K * l + (K + i')) = 2 * K * (l + 1) + i' := by ring
      rw [ite_eq_left hl1, e3, word_testBit V hV hl1 (show i' < 2 * K by omega), SwarWord.bit_mod]
      simp only [hi', decide_true, Bool.true_and]
    · have h4 : 2 * K * c ≤ 2 * K * (l + 1) := Nat.mul_le_mul_left _ (by omega)
      have e3 : 2 * K * (l + 1) = 2 * K * l + 2 * K := by ring
      rw [ite_eq_right hl1, Nat.zero_testBit,
        high_bit V hV (show 2 * K * c ≤ K + (2 * K * l + (K + i')) by omega)]
theorem shr_mask2 {K c C M : ℕ} (hK : 0 < K) (hcC : c ≤ C) (V : ℕ → ℕ) (hV : Fits (2 * K) c V)
    (hM : M < 2^(2 * K)) :
    (packed (2 * K) c V >>> K) &&& packed (2 * K) C (fun _ => M) =
      packed (2 * K) c
        (fun l => (V l >>> K + (if l + 1 < c then Nat.mod (V (l + 1)) (2^K) else 0) * 2^K) &&& M) := by
  have h2K : 0 < 2 * K := by omega
  have hMf : Fits (2 * K) C (fun _ => M) := fun _ _ => hM
  have hPf : Fits (2 * K) c
      (fun l => (V l >>> K + (if l + 1 < c then Nat.mod (V (l + 1)) (2^K) else 0) * 2^K) &&& M) :=
    fun l _ => lt_of_le_of_lt Nat.and_le_right hM
  apply word_eq_of_testBit h2K _ hPf
  · intro l hl i hi
    show ((packed (2 * K) c V >>> K) &&& packed (2 * K) C (fun _ => M)).testBit (2 * K * l + i) =
      ((V l >>> K + (if l + 1 < c then Nat.mod (V (l + 1)) (2^K) else 0) * 2^K) &&& M).testBit i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, word_testBit _ hMf (lt_of_lt_of_le hl hcC) hi, Nat.testBit_and,
      shr_bit V hV hl hi]
  · intro t ht
    rw [Nat.testBit_and, Nat.testBit_shiftRight, high_bit V hV (by omega : 2 * K * c ≤ K + t), Bool.false_and]
theorem and_modX {x m n : ℕ} (hm : m < 2^n) : x &&& m = Nat.mod x (2^n) &&& m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, SwarWord.bit_mod]
  by_cases hi : i < n
  · simp only [hi, decide_true, Bool.true_and]
  · have h0 : m.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp only [h0, Bool.and_false]
theorem lane_U {w hs c l : ℕ} {V lo : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (hl : l < c)
    (hV : ∀ l < c, V l = lo l + packed w hs (D l) * 2^(hs * w)) (hlo : ∀ l < c, lo l < 2^(hs * w)) :
    V l >>> (hs * w) + (if l + 1 < c then Nat.mod (V (l + 1)) (2^(hs * w)) else 0) * 2^(hs * w) =
      packed w hs (D l) + nxtLo c lo l * 2^(hs * w) := by
  have e1 : V l >>> (hs * w) = packed w hs (D l) := by
    rw [hV l hl]
    exact PagesPKRec.lane_shr (hlo l hl)
  have e2 : (if l + 1 < c then Nat.mod (V (l + 1)) (2^(hs * w)) else 0) = nxtLo c lo l := by
    unfold nxtLo
    by_cases h : l + 1 < c
    · rw [ite_eq_left h, ite_eq_left h, hV (l + 1) h, lmod_add_mul_right, lmod_of_lt (hlo (l + 1) h)]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [e1, e2]
theorem lane_trunc {w hs Kc g : ℕ} (hw : 0 < w) (D : ℕ → ℕ) (hD : Fits w hs D) (hg : g < 2^(hs * w))
    (_hK1 : hs ≤ 3 * Kc) (hK3 : 3 * Kc ≤ 2 * hs) :
    Nat.mod (packed w hs D + g * 2^(hs * w)) (2^(3 * Kc * w)) = packed w (3 * Kc) (shDig hs w D g) := by
  have hgl : g = packed w hs (fun j => laneE w j g) := word_lanes hw (by rw [Nat.mul_comm w hs]; exact hg)
  have hs1 : packed w (hs + hs) (shDig hs w D g) =
      packed w hs (shDig hs w D g) + (2^w)^hs * packed w hs (fun j => shDig hs w D g (hs + j)) :=
    word_split (2^w) hs hs (shDig hs w D g)
  have hA : packed w hs (shDig hs w D g) = packed w hs D := pack_congr w hs (fun b hb => shDig_pos D g hb)
  have hB : packed w hs (fun j => shDig hs w D g (hs + j)) = packed w hs (fun j => laneE w j g) := by
    apply pack_congr
    intro j _
    have hn : ¬ hs + j < hs := by omega
    show shDig hs w D g (hs + j) = laneE w j g
    rw [shDig_neg D g hn, Nat.add_sub_cancel_left]
  have h1 : packed w hs D + g * 2^(hs * w) = packed w (hs + hs) (shDig hs w D g) := by
    rw [hs1, hA, hB, ← hgl]
    ring
  obtain ⟨e, he⟩ : ∃ e, hs + hs = 3 * Kc + e := ⟨hs + hs - 3 * Kc, by omega⟩
  have e2 : 3 * Kc * w = w * (3 * Kc) := Nat.mul_comm _ _
  rw [h1, he, e2, ← and_lowMask, ← plm]
  exact mask_packed w (3 * Kc) e _ (fun b _ => shDig_lt hD g b)
theorem bound_cls2 {w Kc hs r : ℕ} (hw : 0 < w) (hr : r < 3) (hK3 : 3 * Kc + 2 ≤ 2 * hs) {A : ℕ → ℕ}
    (hA : Fits (3 * w) Kc A) : packed (3 * w) Kc A * 2^(r * w) < 2^(2 * (hs * w)) - 1 := by
  have h1 : packed (3 * w) Kc A + 1 ≤ 2^(3 * w * Kc) := packed_lt _ _ _ hA
  have ea : (3 * Kc + 2) * w = 3 * w * Kc + 2 * w := by ring
  have eb : (2 * hs) * w = 2 * (hs * w) := by ring
  have hm : (3 * Kc + 2) * w ≤ (2 * hs) * w := Nat.mul_le_mul_right w hK3
  have hX := Nat.two_pow_pos (3 * w * Kc)
  by_cases hr0 : r = 0
  · subst hr0
    have hw1 : 3 * w * Kc + 1 ≤ 2 * (hs * w) := by omega
    have h4 : 2^(3 * w * Kc + 1) ≤ 2^(2 * (hs * w)) := Nat.pow_le_pow_right (by norm_num) hw1
    have h5 : (2:ℕ)^(3 * w * Kc + 1) = 2^(3 * w * Kc) * 2 := pow_succ _ _
    have h6 : (2:ℕ)^(0 * w) = 1 := by rw [Nat.zero_mul, pow_zero]
    rw [h6, Nat.mul_one]
    omega
  · have h2 : (packed (3 * w) Kc A + 1) * 2^(r * w) ≤ 2^(3 * w * Kc) * 2^(r * w) := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul, ← pow_add] at h2
    have er : r * w ≤ 2 * w := Nat.mul_le_mul_right w (by omega)
    have h3 : 2^(3 * w * Kc + r * w) ≤ 2^(2 * (hs * w)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 : 2 ≤ 2^(r * w) := by
      have hrw : 1 ≤ r * w := by
        have hp := Nat.mul_pos (show 0 < r by omega) hw
        omega
      calc (2:ℕ) = 2^1 := by norm_num
        _ ≤ 2^(r * w) := Nat.pow_le_pow_right (by norm_num) hrw
    omega
set_option maxHeartbeats 1000000 in
theorem recW_eq2 {lb hs w Kc nW c C X g0 : ℕ} {V lo : ℕ → ℕ} {D : ℕ → ℕ → ℕ}
    (hw : 0 < w) (hK1 : hs ≤ 3 * Kc) (hK2 : 3 * Kc ≤ hs + 2) (hK3 : 3 * Kc + 2 ≤ 2 * hs)
    (hlb : lb = 2 * (hs * w)) (hcC : c ≤ C) (hg0 : g0 = Pilot.ones lb C * Pilot.CheckP.gmask0 hs w)
    (hX : X = packed lb (c + nW) V) (hVf : Fits lb (c + nW) V)
    (hV : ∀ l < c, V l = lo l + packed w hs (D l) * 2^(hs * w)) (hlo : ∀ l < c, lo l < 2^(hs * w))
    (hDf : ∀ l < c, Fits w hs (D l))
    (h0 : ∀ b < hs, ∑ l ∈ range c, D l b < 2^(3 * w))
    (h1 : ∀ b < hs, ∑ l ∈ range c, l * D l b < 2^(3 * w))
    (hz0 : ∀ j < 3 * Kc - hs, ∑ l ∈ range c, laneE w j (nxtLo c lo l) < 2^(3 * w))
    (hz1 : ∀ j < 3 * Kc - hs, ∑ l ∈ range c, l * laneE w j (nxtLo c lo l) < 2^(3 * w)) :
    Pilot.CheckP.recW lb hs w nW g0 (g0 <<< w) (g0 <<< (2 * w)) c X =
      packed lb nW (fun l => V (c + l)) +
        (Pilot.NodesU.catW 256 ((List.range hs).map fun b =>
          ∑ l ∈ range c, D l b + ((∑ l ∈ range c, l * D l b) <<< 128)) <<< (lb * nW)) := by
  subst hlb
  have hhs0 : 0 < hs := by omega
  have hK : 0 < hs * w := Nat.mul_pos hhs0 hw
  have hlb0 : 0 < 2 * (hs * w) := by omega
  have hK3' : 3 * Kc ≤ 2 * hs := by omega
  have hKw : 3 * Kc * w ≤ 2 * (hs * w) := by
    have h := Nat.mul_le_mul_right w hK3'
    rw [Nat.mul_assoc 2 hs w] at h
    exact h
  have hVc : Fits (2 * (hs * w)) c V := fun l hl => hVf l (by omega)
  have hwin : X >>> (2 * (hs * w) * c) = packed (2 * (hs * w)) nW (fun l => V (c + l)) := by
    rw [hX]
    exact shr_packed _ c nW V hVc
  have hlow : X &&& Pilot.lowMask (2 * (hs * w) * c) = packed (2 * (hs * w)) c V := by
    rw [hX]
    exact mask_packed _ c nW V hVc
  have hA : ∀ r < 3, Fits (3 * w) Kc
      (fun i => ∑ l ∈ range c, shDig hs w (D l) (nxtLo c lo l) (3 * i + r)) := by
    intro r hr i hi
    show ∑ l ∈ range c, shDig hs w (D l) (nxtLo c lo l) (3 * i + r) < 2^(3 * w)
    by_cases hb : 3 * i + r < hs
    · have e : ∑ l ∈ range c, shDig hs w (D l) (nxtLo c lo l) (3 * i + r) = ∑ l ∈ range c, D l (3 * i + r) :=
        Finset.sum_congr rfl (fun l _ => shDig_pos (D l) (nxtLo c lo l) hb)
      rw [e]
      exact h0 (3 * i + r) hb
    · have e : ∑ l ∈ range c, shDig hs w (D l) (nxtLo c lo l) (3 * i + r) =
          ∑ l ∈ range c, laneE w (3 * i + r - hs) (nxtLo c lo l) :=
        Finset.sum_congr rfl (fun l _ => shDig_neg (D l) (nxtLo c lo l) hb)
      rw [e]
      exact hz0 (3 * i + r - hs) (by omega)
  have hB : ∀ r < 3, Fits (3 * w) Kc
      (fun i => ∑ l ∈ range c, l * shDig hs w (D l) (nxtLo c lo l) (3 * i + r)) := by
    intro r hr i hi
    show ∑ l ∈ range c, l * shDig hs w (D l) (nxtLo c lo l) (3 * i + r) < 2^(3 * w)
    by_cases hb : 3 * i + r < hs
    · have e : ∑ l ∈ range c, l * shDig hs w (D l) (nxtLo c lo l) (3 * i + r) =
          ∑ l ∈ range c, l * D l (3 * i + r) :=
        Finset.sum_congr rfl (fun l _ => by rw [shDig_pos (D l) (nxtLo c lo l) hb])
      rw [e]
      exact h1 (3 * i + r) hb
    · have e : ∑ l ∈ range c, l * shDig hs w (D l) (nxtLo c lo l) (3 * i + r) =
          ∑ l ∈ range c, l * laneE w (3 * i + r - hs) (nxtLo c lo l) :=
        Finset.sum_congr rfl (fun l _ => by rw [shDig_neg (D l) (nxtLo c lo l) hb])
      rw [e]
      exact hz1 (3 * i + r - hs) (by omega)
  have bS : ∀ r < 3, packed (3 * w) Kc (fun i => ∑ l ∈ range c, shDig hs w (D l) (nxtLo c lo l) (3 * i + r)) *
      2^(r * w) < 2^(2 * (hs * w)) :=
    fun r hr => lt_of_lt_of_le (bound_cls2 hw hr hK3 (hA r hr)) (Nat.sub_le _ _)
  have hF : ∀ r < 3, Pilot.CheckP.fold2 (2 * (hs * w))
      (((X &&& Pilot.lowMask (2 * (hs * w) * c)) >>> (hs * w)) &&& (g0 * 2^(r * w))) =
      packed (3 * w) Kc (fun i => ∑ l ∈ range c, shDig hs w (D l) (nxtLo c lo l) (3 * i + r)) * 2^(r * w) +
        ((packed (3 * w) Kc (fun i => ∑ l ∈ range c, l * shDig hs w (D l) (nxtLo c lo l) (3 * i + r)) *
          2^(r * w)) <<< (2 * (hs * w))) := by
    intro r hr
    have hM : Pilot.CheckP.gmask0 (3 * Kc) w * 2^(r * w) < 2^(3 * Kc * w) := PagesPKRec.mask_lt hr
    have hM2 : Pilot.CheckP.gmask0 (3 * Kc) w * 2^(r * w) < 2^(2 * (hs * w)) :=
      lt_of_lt_of_le hM (Nat.pow_le_pow_right (by norm_num) hKw)
    have hg : g0 * 2^(r * w) =
        packed (2 * (hs * w)) C (fun _ => Pilot.CheckP.gmask0 (3 * Kc) w * 2^(r * w)) := by
      rw [hg0, gmask0_ext w hK1 hK2, pones, constant_eq _ C _ hlb0, pack_scale]
    have hQ : packed (2 * (hs * w)) c (fun l => (V l >>> (hs * w) +
          (if l + 1 < c then Nat.mod (V (l + 1)) (2^(hs * w)) else 0) * 2^(hs * w)) &&&
          Pilot.CheckP.gmask0 (3 * Kc) w * 2^(r * w)) =
        packed (2 * (hs * w)) c
          (fun l => packed (3 * w) Kc (fun i => shDig hs w (D l) (nxtLo c lo l) (3 * i + r)) * 2^(r * w)) := by
      apply pack_congr
      intro l hl
      show (V l >>> (hs * w) + (if l + 1 < c then Nat.mod (V (l + 1)) (2^(hs * w)) else 0) * 2^(hs * w)) &&&
          Pilot.CheckP.gmask0 (3 * Kc) w * 2^(r * w) =
        packed (3 * w) Kc (fun i => shDig hs w (D l) (nxtLo c lo l) (3 * i + r)) * 2^(r * w)
      rw [lane_U hl hV hlo, and_modX hM, lane_trunc hw (D l) (hDf l hl) (nxtLo_lt hlo l) hK1 hK3',
        PagesPKRec.gmask0_blocks w Kc]
      exact PagesPKRec.and_class hw hr _ (fun b _ => shDig_lt (hDf l hl) (nxtLo c lo l) b)
    have s0 : ∑ l ∈ range c, packed (3 * w) Kc (fun i => shDig hs w (D l) (nxtLo c lo l) (3 * i + r)) *
        2^(r * w) =
        packed (3 * w) Kc (fun i => ∑ l ∈ range c, shDig hs w (D l) (nxtLo c lo l) (3 * i + r)) * 2^(r * w) :=
      PagesPKRec.sum_cls c Kc w (r * w) (fun l i => shDig hs w (D l) (nxtLo c lo l) (3 * i + r))
    have s1 : ∑ l ∈ range c, l * (packed (3 * w) Kc (fun i => shDig hs w (D l) (nxtLo c lo l) (3 * i + r)) *
        2^(r * w)) =
        packed (3 * w) Kc (fun i => ∑ l ∈ range c, l * shDig hs w (D l) (nxtLo c lo l) (3 * i + r)) *
          2^(r * w) :=
      PagesPKRec.msum_cls c Kc w (r * w) (fun l i => shDig hs w (D l) (nxtLo c lo l) (3 * i + r))
    have b0 : ∑ l ∈ range c, packed (3 * w) Kc (fun i => shDig hs w (D l) (nxtLo c lo l) (3 * i + r)) *
        2^(r * w) < 2^(2 * (hs * w)) - 1 := by
      rw [s0]
      exact bound_cls2 hw hr hK3 (hA r hr)
    have b1 : ∑ l ∈ range c, l * (packed (3 * w) Kc (fun i => shDig hs w (D l) (nxtLo c lo l) (3 * i + r)) *
        2^(r * w)) < 2^(2 * (hs * w)) - 1 := by
      rw [s1]
      exact bound_cls2 hw hr hK3 (hB r hr)
    rw [hlow, hg, shr_mask2 hK hcC V hVc hM2, hQ, PagesPKRec.fold2_packed hlb0 _ b0 b1, s0, s1]
  have e0 : g0 = g0 * 2^(0 * w) := by rw [Nat.zero_mul, pow_zero, Nat.mul_one]
  have e1 : g0 <<< w = g0 * 2^(1 * w) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have e2 : g0 <<< (2 * w) = g0 * 2^(2 * w) := Nat.shiftLeft_eq _ _
  have key : ∀ r < 3, ∀ i0, 3 * i0 + r < hs →
      Pilot.CheckP.slotF (2 * (hs * w)) w (3 * i0 + r)
        (packed (3 * w) Kc (fun i => ∑ l ∈ range c, shDig hs w (D l) (nxtLo c lo l) (3 * i + r)) * 2^(r * w) +
          ((packed (3 * w) Kc (fun i => ∑ l ∈ range c, l * shDig hs w (D l) (nxtLo c lo l) (3 * i + r)) *
            2^(r * w)) <<< (2 * (hs * w)))) =
        ∑ l ∈ range c, D l (3 * i0 + r) + ((∑ l ∈ range c, l * D l (3 * i0 + r)) <<< 128) := by
    intro r hr i0 hb
    have hi0 : i0 < Kc := by omega
    refine (PagesPKRec.slotF_cls hi0 (hA r hr) (hB r hr) (bS r hr)).trans ?_
    have t0 : ∑ l ∈ range c, shDig hs w (D l) (nxtLo c lo l) (3 * i0 + r) = ∑ l ∈ range c, D l (3 * i0 + r) :=
      Finset.sum_congr rfl (fun l _ => shDig_pos (D l) (nxtLo c lo l) hb)
    have t1 : ∑ l ∈ range c, l * shDig hs w (D l) (nxtLo c lo l) (3 * i0 + r) =
        ∑ l ∈ range c, l * D l (3 * i0 + r) :=
      Finset.sum_congr rfl (fun l _ => by rw [shDig_pos (D l) (nxtLo c lo l) hb])
    show ∑ l ∈ range c, shDig hs w (D l) (nxtLo c lo l) (3 * i0 + r) +
        ((∑ l ∈ range c, l * shDig hs w (D l) (nxtLo c lo l) (3 * i0 + r)) <<< 128) = _
    rw [t0, t1]
  unfold Pilot.CheckP.recW
  simp only [ChainUW.natStrict_eq]
  rw [hwin]
  apply PagesPKRec.rec_congr
  apply List.map_congr_left
  intro b hb
  show Pilot.CheckP.slotF _ _ _ _ = _
  have hb' : b < hs := List.mem_range.mp hb
  obtain ⟨i0, r, hr, rfl⟩ : ∃ i0 r, r < 3 ∧ b = 3 * i0 + r :=
    ⟨b / 3, Nat.mod b 3, Nat.mod_lt b (by norm_num), (Nat.div_add_mod b 3).symm⟩
  have hm : Nat.mod (3 * i0 + r) 3 = r := by
    rw [Nat.add_comm (3 * i0) r, lmod_add_mul, lmod_of_lt hr]
  rw [PagesPKRec.sel3, hm]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with h | h | h <;> subst h
  · rw [ite_eq_left (rfl : (0:ℕ) = 0), e0, hF 0 (by norm_num)]
    exact key 0 (by norm_num) i0 hb'
  · rw [ite_eq_right (show ¬ ((1:ℕ) = 0) by norm_num), ite_eq_left (rfl : (1:ℕ) = 1), e1, hF 1 (by norm_num)]
    exact key 1 (by norm_num) i0 hb'
  · rw [ite_eq_right (show ¬ ((2:ℕ) = 0) by norm_num), ite_eq_right (show ¬ ((2:ℕ) = 1) by norm_num), e2,
      hF 2 (by norm_num)]
    exact key 2 (by norm_num) i0 hb'
theorem recW_top2 {lb hs w Kc nW c C X g0 : ℕ} (hw : 0 < w) (hK1 : hs ≤ 3 * Kc) (hK2 : 3 * Kc ≤ hs + 2)
    (hK3 : 3 * Kc + 2 ≤ 2 * hs) (hlb : lb = 2 * (hs * w)) (hcC : c ≤ C)
    (hg0 : g0 = Pilot.ones lb C * Pilot.CheckP.gmask0 hs w) (hX : X < 2^(lb * (c + nW)))
    (hsum : ∀ f : ℕ → ℕ, (∀ l, f l < 2^w) →
      ∑ l ∈ range c, f l < 2^(3 * w) ∧ ∑ l ∈ range c, l * f l < 2^(3 * w)) :
    Pilot.CheckP.recW lb hs w nW g0 (g0 <<< w) (g0 <<< (2 * w)) c X =
      packed lb nW (fun l => packed w hs (fun s => laneE w (2 * hs * (c + l) + s) X) +
        packed w hs (fun b => Nat.mod (X / 2^(lb * (c + l) + (hs + b) * w)) (2^w)) * 2^(hs * w)) +
      (Pilot.NodesU.catW 256 ((List.range hs).map fun b =>
        ∑ l ∈ range c, Nat.mod (X / 2^(lb * l + (hs + b) * w)) (2^w) +
          ((∑ l ∈ range c, l * Nat.mod (X / 2^(lb * l + (hs + b) * w)) (2^w)) <<< 128)) <<< (lb * nW)) := by
  have hhs0 : 0 < hs := by omega
  have hlow : ∀ l, packed w hs (fun s => laneE w (2 * hs * l + s) X) < 2^(hs * w) := fun l => by
    rw [Nat.mul_comm hs w]
    exact packed_lt w hs _ (fun s _ => lane_lt w _ X)
  have hdig : ∀ l, Fits w hs (fun b => Nat.mod (X / 2^(lb * l + (hs + b) * w)) (2^w)) :=
    fun l b _ => Nat.mod_lt _ (Nat.two_pow_pos w)
  have hVf : Fits lb (c + nW) (fun l => packed w hs (fun s => laneE w (2 * hs * l + s) X) +
      packed w hs (fun b => Nat.mod (X / 2^(lb * l + (hs + b) * w)) (2^w)) * 2^(hs * w)) := by
    intro l _
    have h := PagesPKRec.lane_fits (fun s _ => lane_lt w (2 * hs * l + s) X) (hdig l)
    rw [← hlb] at h
    exact h
  have h0 : ∀ b < hs, ∑ l ∈ range c, Nat.mod (X / 2^(lb * l + (hs + b) * w)) (2^w) < 2^(3 * w) := fun b _ =>
    (hsum (fun l => Nat.mod (X / 2^(lb * l + (hs + b) * w)) (2^w))
      (fun l => Nat.mod_lt _ (Nat.two_pow_pos w))).1
  have h1 : ∀ b < hs, ∑ l ∈ range c, l * Nat.mod (X / 2^(lb * l + (hs + b) * w)) (2^w) < 2^(3 * w) :=
    fun b _ => (hsum (fun l => Nat.mod (X / 2^(lb * l + (hs + b) * w)) (2^w))
      (fun l => Nat.mod_lt _ (Nat.two_pow_pos w))).2
  have hz0 : ∀ j < 3 * Kc - hs, ∑ l ∈ range c,
      laneE w j (nxtLo c (fun l => packed w hs (fun s => laneE w (2 * hs * l + s) X)) l) < 2^(3 * w) :=
    fun j _ => (hsum (fun l => laneE w j (nxtLo c (fun l => packed w hs (fun s => laneE w (2 * hs * l + s) X)) l))
      (fun l => lane_lt w j (nxtLo c (fun l => packed w hs (fun s => laneE w (2 * hs * l + s) X)) l))).1
  have hz1 : ∀ j < 3 * Kc - hs, ∑ l ∈ range c,
      l * laneE w j (nxtLo c (fun l => packed w hs (fun s => laneE w (2 * hs * l + s) X)) l) < 2^(3 * w) :=
    fun j _ => (hsum (fun l => laneE w j (nxtLo c (fun l => packed w hs (fun s => laneE w (2 * hs * l + s) X)) l))
      (fun l => lane_lt w j (nxtLo c (fun l => packed w hs (fun s => laneE w (2 * hs * l + s) X)) l))).2
  rw [recW_eq2 (lo := fun l => packed w hs (fun s => laneE w (2 * hs * l + s) X))
    (D := fun l b => Nat.mod (X / 2^(lb * l + (hs + b) * w)) (2^w)) hw hK1 hK2 hK3 hlb hcC hg0
    (PagesPKRec.top_slots hw hhs0 hlb hX) hVf (fun l _ => rfl) (fun l _ => hlow l) (fun l _ => hdig l)
    h0 h1 hz0 hz1]
theorem rec1_eq2 {lb hs w Kc n1 bias : ℕ} {pos : Bool} {A : ℕ} {f : ℕ → ℕ → ℤ}
    (hw : 0 < w) (hKc : 3 ≤ hs) (hhs : (hs + 2) / 3 = Kc) (hlb : lb = 2 * (hs * w))
    (hf : ∀ l < n1, ∀ b < hs, 0 ≤ f l b + ((bias * 2^(w-1) : ℕ) : ℤ) ∧
      f l b + ((bias * 2^(w-1) : ℕ) : ℤ) < 2^w)
    (hA : (A : ℤ) = if pos then ∑ l ∈ range n1, ∑ b ∈ range hs, f l b * 2^(lb * l + (hs + b) * w)
      else -(∑ l ∈ range n1, ∑ b ∈ range hs, f l b * 2^(lb * l + (hs + b) * w)))
    (h0 : ∀ b < hs, ∑ l ∈ range n1, (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat < 2^(3 * w))
    (h1 : ∀ b < hs, ∑ l ∈ range n1, l * (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat < 2^(3 * w)) :
    Pilot.NodesPK.rec1 lb hs w n1 bias pos A =
      Pilot.NodesU.catW 256 ((List.range hs).map fun b =>
        ∑ l ∈ range n1, (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat +
          ((∑ l ∈ range n1, l * (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat) <<< 128)) := by
  have hK1 : hs ≤ 3 * Kc := by omega
  have hK2 : 3 * Kc ≤ hs + 2 := by omega
  have hK3 : 3 * Kc + 2 ≤ 2 * hs := by omega
  have hlb0 : 0 < lb := by
    rw [hlb]
    exact Nat.mul_pos (by norm_num) (Nat.mul_pos (by omega) hw)
  have hB : (Pilot.ones lb n1 * Pilot.NodesPK.subC w hs (bias * (1 <<< (w - 1)))) <<< (hs * w) =
      packed lb n1 (fun _ => packed w hs (fun _ => bias * 2^(w-1)) * 2^(hs * w)) := by
    rw [Nat.one_shiftLeft]
    exact PagesPKRec.biasW_eq hlb0
  have hU : (bif pos then (Pilot.ones lb n1 * Pilot.NodesPK.subC w hs (bias * (1 <<< (w - 1)))) <<< (hs * w) + A
      else (Pilot.ones lb n1 * Pilot.NodesPK.subC w hs (bias * (1 <<< (w - 1)))) <<< (hs * w) - A) =
      packed lb n1 (fun l => packed w hs (fun b => (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat) *
        2^(hs * w)) := by
    rw [hB]
    exact PagesPKRec.sign_comb pos (PagesPKRec.bias_add f (fun l hl b hb => (hf l hl b hb).1)) hA
  have hDf : ∀ l < n1, Fits w hs (fun b => (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat) := by
    intro l hl b hb
    have h := hf l hl b hb
    have e : (((f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat : ℕ) : ℤ) = f l b + ((bias * 2^(w-1) : ℕ) : ℤ) :=
      Int.toNat_of_nonneg h.1
    have h2 : (((f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat : ℕ) : ℤ) < ((2^w : ℕ) : ℤ) := by
      rw [e]
      exact_mod_cast h.2
    show (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat < 2^w
    exact_mod_cast h2
  have hX : packed lb n1 (fun l => packed w hs (fun b => (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat) *
        2^(hs * w)) =
      packed lb (n1 + 0) (fun l => packed w hs (fun b => (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat) *
        2^(hs * w)) := by
    rw [Nat.add_zero]
  have hVf : Fits lb (n1 + 0) (fun l => packed w hs (fun b => (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat) *
      2^(hs * w)) := by
    intro l hl
    have hP : packed w hs (fun b => (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat) < 2^(hs * w) := by
      rw [Nat.mul_comm hs w]
      exact packed_lt w hs _ (hDf l (by omega))
    have h := PagesPKRec.add_mul_lt (Nat.two_pow_pos (hs * w)) hP
    rw [Nat.zero_add, ← two_mul, ← hlb] at h
    exact h
  have hV : ∀ l < n1, packed w hs (fun b => (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat) * 2^(hs * w) =
      0 + packed w hs (fun b => (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat) * 2^(hs * w) :=
    fun l _ => (Nat.zero_add _).symm
  have hlo : ∀ l < n1, (0:ℕ) < 2^(hs * w) := fun _ _ => Nat.two_pow_pos _
  have hz0 : ∀ j < 3 * Kc - hs, ∑ l ∈ range n1, laneE w j (nxtLo n1 (fun _ => 0) l) < 2^(3 * w) := by
    intro j _
    have e : ∑ l ∈ range n1, laneE w j (nxtLo n1 (fun _ => 0) l) = 0 :=
      Finset.sum_eq_zero (fun l _ => laneE_nxt0 w j n1 l)
    rw [e]
    exact Nat.two_pow_pos _
  have hz1 : ∀ j < 3 * Kc - hs, ∑ l ∈ range n1, l * laneE w j (nxtLo n1 (fun _ => 0) l) < 2^(3 * w) := by
    intro j _
    have e : ∑ l ∈ range n1, l * laneE w j (nxtLo n1 (fun _ => 0) l) = 0 :=
      Finset.sum_eq_zero (fun l _ => by rw [laneE_nxt0 w j n1 l, Nat.mul_zero])
    rw [e]
    exact Nat.two_pow_pos _
  unfold Pilot.NodesPK.rec1
  simp only [ChainUW.natStrict_eq]
  rw [hU, recW_eq2 (lo := fun _ => 0) (D := fun l b => (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat)
    hw hK1 hK2 hK3 hlb (le_refl n1) rfl hX hVf hV hlo hDf h0 h1 hz0 hz1, SwarWord.packed_zero, Nat.mul_zero,
    Nat.shiftLeft_zero, Nat.zero_add]
end PrimeAP.PagesPKRec2
end
end
end
