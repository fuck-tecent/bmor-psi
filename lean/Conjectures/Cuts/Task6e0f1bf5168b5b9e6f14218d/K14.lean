import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K13
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K01
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd95x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd95x1
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
section
noncomputable section
namespace CutSound.PagesPKRec
open Finset CutSound.Word CutSound.Layout CutSound.PagesWord CutSound.PagesU1 CutSound.PagesU1b CutSound.PagesL1
theorem ckTop_withChk {E v x : ℕ} {ok : Bool} (hT : Pilot.CheckP.ckTop E v = true)
    (hv : v = Pilot.CheckP.withChk E ok x) (hx : x < 2^E) : ok = true ∧ v = x := by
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
      rw [cond_false, Nat.one_shiftLeft]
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
      rw [cond_false, if_neg hn, Nat.zero_mul, Nat.add_zero]
    · have hn : Nat.mod n 3 = 0 := beq_iff_eq.mp hb
      rw [cond_true, if_pos hn, Nat.shiftLeft_eq, plm, lowMask_eq]
theorem gmask0_blocks (w K : ℕ) :
    Pilot.CheckP.gmask0 (3 * K) w = packed (3 * w) K (fun _ => 2^w - 1) := by
  rw [gmask0_eq]
  have h : packed (w * 3) K (fun _ => packed w 3 (fun s => if s = 0 then 2^w - 1 else 0)) =
      packed w (K * 3) (fun u => if Nat.mod u 3 = 0 then 2^w - 1 else 0) :=
    SwarWord.packed_blocks w 3 (by norm_num) (fun _ s => if s = 0 then 2^w - 1 else 0) K
  have h3 : packed w 3 (fun s => if s = 0 then 2^w - 1 else 0) = 2^w - 1 := by
    simp [packed, word, Finset.sum_range_succ]
  rw [Nat.mul_comm 3 K, ← h, h3, Nat.mul_comm w 3]
theorem packed_single (w n r v : ℕ) (hr : r < n) :
    packed w n (fun t => if t = r then v else 0) = v * 2^(r * w) := by
  show ∑ t ∈ range n, (if t = r then v else 0) * (2^w)^t = v * 2^(r * w)
  rw [Finset.sum_eq_single r]
  · rw [if_pos rfl, ← pow_mul, Nat.mul_comm w r]
  · intro b _ hb
    rw [if_neg hb, Nat.zero_mul]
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
  · rw [if_pos h, if_pos h, h, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (hg r hr)
  · rw [if_neg h, if_neg h, Nat.and_zero]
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
theorem bound_cls {w Kc r : ℕ} (hw : 0 < w) (hKc : 0 < Kc) (hr : r < 3) {A : ℕ → ℕ} (hA : Fits (3 * w) Kc A) :
    packed (3 * w) Kc A * 2^(r * w) < 2^(2 * (3 * Kc * w)) - 1 := by
  have h1 : packed (3 * w) Kc A + 1 ≤ 2^(3 * w * Kc) := packed_lt _ _ _ hA
  have h2 : (packed (3 * w) Kc A + 1) * 2^(r * w) ≤ 2^(3 * w * Kc) * 2^(r * w) := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  have hK1 : 1 ≤ Kc := hKc
  have e2 : 1 * w ≤ Kc * w := Nat.mul_le_mul_right w hK1
  have e1 : r * w ≤ 2 * w := Nat.mul_le_mul_right w (by omega)
  have e3 : 3 * w * Kc = 3 * (Kc * w) := by ring
  have e4 : 2 * (3 * Kc * w) = 6 * (Kc * w) := by ring
  have hpos : 0 < 3 * Kc * w := Nat.mul_pos (Nat.mul_pos (by norm_num) hKc) hw
  have h3 : 2^(3 * w * Kc) * 2^(r * w) ≤ 2^(2 * (3 * Kc * w) - 1) := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (show 0 < 2 by norm_num)
    omega
  have h5 : 2^(2 * (3 * Kc * w)) = 2^(2 * (3 * Kc * w) - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  have hY := Nat.two_pow_pos (r * w)
  have hZ := Nat.two_pow_pos (2 * (3 * Kc * w) - 1)
  omega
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
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem recW_eq {lb hs w Kc nW c C X g0 : ℕ} {V : ℕ → ℕ} {D : ℕ → ℕ → ℕ}
    (hw : 0 < w) (hKc : 0 < Kc) (hhs : hs = 3 * Kc) (hlb : lb = 2 * (hs * w)) (hcC : c ≤ C)
    (hg0 : g0 = Pilot.ones lb C * Pilot.CheckP.gmask0 hs w)
    (hX : X = packed lb (c + nW) V) (hVf : Fits lb (c + nW) V)
    (hD : ∀ l < c, V l >>> (hs * w) = packed w hs (D l)) (hDf : ∀ l < c, Fits w hs (D l))
    (h0 : ∀ b < hs, ∑ l ∈ range c, D l b < 2^(3 * w))
    (h1 : ∀ b < hs, ∑ l ∈ range c, l * D l b < 2^(3 * w)) :
    Pilot.CheckP.recW lb hs w nW g0 (g0 <<< w) (g0 <<< (2 * w)) c X =
      packed lb nW (fun l => V (c + l)) +
        (Pilot.NodesU.catW 256 ((List.range hs).map fun b =>
          ∑ l ∈ range c, D l b + ((∑ l ∈ range c, l * D l b) <<< 128)) <<< (lb * nW)) := by
  subst hlb
  subst hhs
  have hK : 0 < 3 * Kc * w := Nat.mul_pos (Nat.mul_pos (by norm_num) hKc) hw
  have hlb0 : 0 < 2 * (3 * Kc * w) := by omega
  have hVc : Fits (2 * (3 * Kc * w)) c V := fun l hl => hVf l (by omega)
  have hwin : X >>> (2 * (3 * Kc * w) * c) = packed (2 * (3 * Kc * w)) nW (fun l => V (c + l)) := by
    rw [hX]
    exact shr_packed _ c nW V hVc
  have hlow : X &&& Pilot.lowMask (2 * (3 * Kc * w) * c) = packed (2 * (3 * Kc * w)) c V := by
    rw [hX]
    exact mask_packed _ c nW V hVc
  have hA : ∀ r < 3, Fits (3 * w) Kc (fun i => ∑ l ∈ range c, D l (3 * i + r)) :=
    fun r _ i hi => h0 (3 * i + r) (by omega)
  have hB : ∀ r < 3, Fits (3 * w) Kc (fun i => ∑ l ∈ range c, l * D l (3 * i + r)) :=
    fun r _ i hi => h1 (3 * i + r) (by omega)
  have hF : ∀ r < 3, Pilot.CheckP.fold2 (2 * (3 * Kc * w))
      (((X &&& Pilot.lowMask (2 * (3 * Kc * w) * c)) >>> (3 * Kc * w)) &&& (g0 * 2^(r * w))) =
      packed (3 * w) Kc (fun i => ∑ l ∈ range c, D l (3 * i + r)) * 2^(r * w) +
        ((packed (3 * w) Kc (fun i => ∑ l ∈ range c, l * D l (3 * i + r)) * 2^(r * w)) <<<
          (2 * (3 * Kc * w))) := by
    intro r hr
    have hM : Pilot.CheckP.gmask0 (3 * Kc) w * 2^(r * w) < 2^(3 * Kc * w) := mask_lt hr
    have hg : g0 * 2^(r * w) =
        packed (2 * (3 * Kc * w)) C (fun _ => Pilot.CheckP.gmask0 (3 * Kc) w * 2^(r * w)) := by
      rw [hg0, pones, constant_eq _ C _ hlb0, pack_scale]
    have hQ : packed (2 * (3 * Kc * w)) c (fun l => packed w (3 * Kc) (D l) &&&
          Pilot.CheckP.gmask0 (3 * Kc) w * 2^(r * w)) =
        packed (2 * (3 * Kc * w)) c (fun l => packed (3 * w) Kc (fun i => D l (3 * i + r)) * 2^(r * w)) := by
      apply pack_congr
      intro l hl
      show packed w (3 * Kc) (D l) &&& Pilot.CheckP.gmask0 (3 * Kc) w * 2^(r * w) =
        packed (3 * w) Kc (fun i => D l (3 * i + r)) * 2^(r * w)
      rw [gmask0_blocks w Kc]
      exact and_class hw hr (D l) (hDf l hl)
    have s0 : ∑ l ∈ range c, packed (3 * w) Kc (fun i => D l (3 * i + r)) * 2^(r * w) =
        packed (3 * w) Kc (fun i => ∑ l ∈ range c, D l (3 * i + r)) * 2^(r * w) :=
      sum_cls c Kc w (r * w) (fun l i => D l (3 * i + r))
    have s1 : ∑ l ∈ range c, l * (packed (3 * w) Kc (fun i => D l (3 * i + r)) * 2^(r * w)) =
        packed (3 * w) Kc (fun i => ∑ l ∈ range c, l * D l (3 * i + r)) * 2^(r * w) :=
      msum_cls c Kc w (r * w) (fun l i => D l (3 * i + r))
    have b0 : ∑ l ∈ range c, packed (3 * w) Kc (fun i => D l (3 * i + r)) * 2^(r * w) <
        2^(2 * (3 * Kc * w)) - 1 := by
      rw [s0]
      exact bound_cls hw hKc hr (hA r hr)
    have b1 : ∑ l ∈ range c, l * (packed (3 * w) Kc (fun i => D l (3 * i + r)) * 2^(r * w)) <
        2^(2 * (3 * Kc * w)) - 1 := by
      rw [s1]
      exact bound_cls hw hKc hr (hB r hr)
    rw [hlow, hg, shr_mask hK hcC V _ hVc hD hM, hQ, fold2_packed hlb0 _ b0 b1, s0, s1]
  have e0 : g0 = g0 * 2^(0 * w) := by rw [Nat.zero_mul, pow_zero, Nat.mul_one]
  have e1 : g0 <<< w = g0 * 2^(1 * w) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have e2 : g0 <<< (2 * w) = g0 * 2^(2 * w) := Nat.shiftLeft_eq _ _
  have bS : ∀ r < 3, packed (3 * w) Kc (fun i => ∑ l ∈ range c, D l (3 * i + r)) * 2^(r * w) <
      2^(2 * (3 * Kc * w)) := fun r hr => lt_of_lt_of_le (bound_cls hw hKc hr (hA r hr)) (Nat.sub_le _ _)
  unfold Pilot.CheckP.recW
  simp only [ChainUW.natStrict_eq]
  rw [hwin]
  apply rec_congr
  apply List.map_congr_left
  intro b hb
  show Pilot.CheckP.slotF _ _ _ _ = _
  have hb' : b < 3 * Kc := List.mem_range.mp hb
  obtain ⟨i0, r, hr, rfl⟩ : ∃ i0 r, r < 3 ∧ b = 3 * i0 + r :=
    ⟨b / 3, Nat.mod b 3, Nat.mod_lt b (by norm_num), (Nat.div_add_mod b 3).symm⟩
  have hi0 : i0 < Kc := by omega
  have hm : Nat.mod (3 * i0 + r) 3 = r := by
    rw [Nat.add_comm (3 * i0) r, lmod_add_mul, lmod_of_lt hr]
  rw [sel3, hm]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with h | h | h <;> subst h
  · rw [if_pos (rfl : (0:ℕ) = 0), e0, hF 0 (by norm_num)]
    exact slotF_cls hi0 (hA 0 (by norm_num)) (hB 0 (by norm_num)) (bS 0 (by norm_num))
  · rw [if_neg (show ¬ ((1:ℕ) = 0) by norm_num), if_pos (rfl : (1:ℕ) = 1), e1, hF 1 (by norm_num)]
    exact slotF_cls hi0 (hA 1 (by norm_num)) (hB 1 (by norm_num)) (bS 1 (by norm_num))
  · rw [if_neg (show ¬ ((2:ℕ) = 0) by norm_num), if_neg (show ¬ ((2:ℕ) = 1) by norm_num), e2,
      hF 2 (by norm_num)]
    exact slotF_cls hi0 (hA 2 (by norm_num)) (hB 2 (by norm_num)) (bS 2 (by norm_num))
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
  first
    | rfl
    | (rw [recWs_length]; omega)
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
      rw [if_pos hi])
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
end CutSound.PagesPKRec
end
end
section
noncomputable section
namespace CutSound.SplitG
theorem lt_of_shr {Y K : ℕ} (hY : Y >>> K = 0) : Y < 2^K := by
  rw [Nat.shiftRight_eq_div_pow] at hY
  by_contra hc
  have h1 : 0 < Y / 2^K := Nat.div_pos (Nat.not_lt.mp hc) (Nat.two_pow_pos K)
  rw [hY] at h1
  exact Nat.lt_irrefl 0 h1
theorem fitW_lt {K : ℕ} {vs : List ℕ} (hf : Pilot.ChainS.fitW K vs = true) : ∀ u ∈ vs, u < 2^K := by
  intro u hu
  unfold Pilot.ChainS.fitW at hf
  have h1 := List.all_eq_true.mp hf u hu
  simp only [beq_iff_eq] at h1
  exact lt_of_shr h1
theorem ok_of_ckTop {E v x : ℕ} {ok : Bool} (hT : Pilot.CheckP.ckTop E v = true)
    (hv : v = Pilot.CheckP.withChk E ok x) : ok = true := by
  unfold Pilot.CheckP.ckTop at hT
  simp only [beq_iff_eq] at hT
  cases ok with
  | true => rfl
  | false =>
    exfalso
    have e : v = x + 2^E := by
      rw [hv]
      show (bif false then x else x + (1 <<< E)) = x + 2^E
      rw [cond_false, Nat.one_shiftLeft]
    rw [Nat.shiftRight_eq_div_pow, e] at hT
    have h3 : 0 < (x + 2^E) / 2^E := Nat.div_pos (Nat.le_add_left _ _) (Nat.two_pow_pos _)
    rw [hT] at h3
    exact Nat.lt_irrefl 0 h3
theorem ok_of_recB2 {N E K v x : ℕ} {ok : Bool} {vs : List ℕ} (hT : Pilot.CheckP.ckTop N v = true)
    (hv : v = Pilot.CheckP.recB2 E K ok x vs) (hN : N = E + vs.length * K) : ok = true := by
  rw [hN] at hT
  unfold Pilot.CheckP.recB2 at hv
  exact ok_of_ckTop hT hv
theorem fldAt_shl {E K X Y : ℕ} (hX : X < 2^E) (hY : Y < 2^K) :
    Pilot.CheckP.fldAt E K (X + (Y <<< E)) = Y := by
  unfold Pilot.CheckP.fldAt Pilot.lowMask
  rw [PagesU1.shr_add_shl hX, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hY]
theorem catW_one (K Y : ℕ) : Pilot.NodesU.catW K [Y] = Y := by
  rw [PagesU1.catW_cons, PagesU1.catW_nil, Nat.shiftLeft_eq, Nat.zero_mul, Nat.add_zero]
theorem fldAt_recB2 {E K X Y : ℕ} (hX : X < 2^E) (hY : Y < 2^K) :
    Pilot.CheckP.fldAt E K (Pilot.CheckP.recB2 E K true X [Y]) = Y := by
  have e : Pilot.CheckP.recB2 E K true X [Y] = X + (Y <<< E) := by
    unfold Pilot.CheckP.recB2 Pilot.CheckP.withChk
    rw [cond_true, catW_one]
  rw [e]
  exact fldAt_shl hX hY
theorem shr_lt {X lb m c nW : ℕ} (hX : X < 2^(lb * m)) (hm : m = c + nW) : X >>> (lb * c) < 2^(lb * nW) := by
  have e1 : (2:ℕ)^(lb * c) * 2^(lb * nW) = 2^(lb * m) := by rw [← pow_add, ← Nat.mul_add, hm]
  have e2 : (2:ℕ)^(lb * nW) * 2^(lb * c) = 2^(lb * m) := (Nat.mul_comm _ _).trans e1
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.div_lt_of_lt_mul
  first
    | (rw [e1]; exact hX)
    | (rw [e2]; exact hX)
theorem extW_lt {lb hs w nW : ℕ} (h3w : 3 * w ≤ 128) {cs Xs : List ℕ}
    (hb : ∀ j, j < cs.length → j < Xs.length → Xs.getD j 0 >>> (lb * cs.getD j 0) < 2^(lb * nW)) :
    Pilot.CheckP.extW lb hs w nW cs Xs < 2^((lb * nW + 256 * hs) * min cs.length Xs.length) := by
  unfold Pilot.CheckP.extW
  simp only [ChainUW.natStrict_eq]
  refine lt_of_lt_of_eq (PagesPKRec.catW_lt _ _ (PagesPKRec.recWs_lt h3w cs Xs hb)) ?_
  rw [PagesPKRec.recWs_length]
theorem extW2_lt {lb hs w nW c2 c3 E F2 F3 : ℕ} (h3w : 3 * w ≤ 128)
    (hF2 : F2 < 2^(lb * (c2 + nW))) (hF3 : F3 < 2^(lb * (c3 + nW))) (hE : (lb * nW + 256 * hs) * 2 ≤ E) :
    Pilot.CheckP.extW lb hs w nW [c2, c3] [F2, F3] < 2^E := by
  have hb : ∀ j, j < [c2, c3].length → j < [F2, F3].length →
      [F2, F3].getD j 0 >>> (lb * [c2, c3].getD j 0) < 2^(lb * nW) := by
    intro j hj _
    have hj2 : j < 2 := hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · show F2 >>> (lb * c2) < 2^(lb * nW)
      exact shr_lt hF2 rfl
    · show F3 >>> (lb * c3) < 2^(lb * nW)
      exact shr_lt hF3 rfl
  have hmin : min [c2, c3].length [F2, F3].length = 2 := rfl
  have h1 := extW_lt (hs := hs) h3w hb
  rw [hmin] at h1
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hE)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem cstL2_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CS → α) :
    Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) := by
  simp only [Pilot.ChainS.cstL2, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem cstL3_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CS → α) :
    Pilot.ChainS.cstL3 h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainS.cstL3 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) := by
  simp only [Pilot.ChainS.cstL3, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem cstL3c_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CS → α) :
    Pilot.ChainS.cstL3c h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainS.cstL3c h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) := by
  simp only [Pilot.ChainS.cstL3c, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem cstL3r_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CS → α) :
    Pilot.ChainS.cstL3r h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainS.cstL3r h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) := by
  simp only [Pilot.ChainS.cstL3r, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem cstL45_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CS → α) :
    Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) := by
  simp only [Pilot.ChainS.cstL45, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem cstL67_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CS → α) :
    Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) := by
  simp only [Pilot.ChainS.cstL67, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem cstL47_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CS → α) :
    Pilot.ChainS.cstL47 h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainS.cstL47 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) := by
  simp only [Pilot.ChainS.cstL47, ChainUW.natStrict_eq]
def cuW (h w m2 m3 m4 m5 m6 m7 : ℕ) : Pilot.ChainH.CU :=
  ⟨Word.packed (2 * h * w) m2 (fun _ => 1), ChainG.mhW h w m2, ChainG.mhW h w m3, ChainG.mhW h w m4,
    ChainG.mhW h w m5, ChainG.mhW h w m6, ChainG.mhW h w m7⟩
theorem cstU_eq {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CU → α) :
    Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 k =
      ChainG.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => k ⟨cu.one, cu.mh2, cu.mh3, cu.mh4, cu.mh5, cu.mh6, cu.mh7⟩) :=
  rfl
theorem cstU_pk {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (hlb : 2 ≤ 2 * h * w) (k : Pilot.ChainH.CU → α)
    (h3 : m3 ≤ m2) (h4 : m4 ≤ m2) (h5 : m5 ≤ m2) (h6 : m6 ≤ m2) (h7 : m7 ≤ m2) :
    Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 k = k (cuW h w m2 m3 m4 m5 m6 m7) := by
  rw [cstU_eq]
  exact ChainG.cstU_spec h w m2 m3 m4 m5 m6 m7 hlb
    (fun cu => k ⟨cu.one, cu.mh2, cu.mh3, cu.mh4, cu.mh5, cu.mh6, cu.mh7⟩) h3 h4 h5 h6 h7
theorem mhW_lt (h w m : ℕ) : ChainG.mhW h w m < 2^(2 * h * w * m) :=
  Word.packed_lt (2 * h * w) m (fun _ => LayoutNat.patHi h w) (fun _ _ => LayoutNat.patHi_lt h w)
set_option maxRecDepth 16384 in
theorem chainG3x_zero {α : Type} (h : ℕ) (cu : Pilot.ChainH.CU) (w f2 Amc : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.chainG3x h cu w 0 f2 Amc k = Pilot.ChainS.chainG3 cu f2 Amc k := by
  first
    | rfl
    | simp only [Pilot.ChainS.chainG3x, beq_self_eq_true, cond_true]
    | simp [Pilot.ChainS.chainG3x]
def gaOk (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) : Bool :=
  Pilot.ChainS.bodyGa h w b 0 cu G (fun ok _ _ _ => ok)
def gaF2 (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) : ℕ :=
  Pilot.ChainS.bodyGa h w b 0 cu G (fun _ a _ _ => a)
def gaF3 (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) : ℕ :=
  Pilot.ChainS.bodyGa h w b 0 cu G (fun _ _ a _ => a)
def gaY (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) : ℕ :=
  Pilot.ChainS.bodyGa h w b 0 cu G (fun _ _ _ a => a)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyGa_cps {α : Type} (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR)
    (k : Bool → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyGa h w b 0 cu G k = k (gaOk h w b cu G) (gaF2 h w b cu G) (gaF3 h w b cu G) (gaY h w b cu G) := by
  simp only [gaOk, gaF2, gaF3, gaY, Pilot.ChainS.bodyGa, Pilot.ChainS.chainG2, chainG3x_zero,
    Pilot.ChainS.chainG3, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem gaF2_le (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) : gaF2 h w b cu G ≤ cu.mh2 := by
  simp only [gaF2, Pilot.ChainS.bodyGa, Pilot.ChainS.chainG2, chainG3x_zero, Pilot.ChainS.chainG3,
    ChainUW.natStrict_eq]
  exact Nat.and_le_right
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem gaF3_le (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) : gaF3 h w b cu G ≤ cu.mh3 := by
  simp only [gaF3, Pilot.ChainS.bodyGa, Pilot.ChainS.chainG2, chainG3x_zero, Pilot.ChainS.chainG3,
    ChainUW.natStrict_eq]
  exact Nat.and_le_right
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyGb_cps {α : Type} (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → List ℕ → α) :
    Pilot.ChainS.bodyGb h w b cu G y k =
      k (Pilot.ChainS.bodyGb h w b cu G y (fun ok _ => ok)) (Pilot.ChainS.bodyGb h w b cu G y (fun _ F => F)) := by
  simp only [Pilot.ChainS.bodyGb, Pilot.ChainS.chainG45, Pilot.ChainS.chainG67, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyGT_ok (h w b TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU) (G T : Pilot.Check95.WR) :
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok) =
      ((Pilot.ChainH.chainT TW B t2 t3 t4 t5 t6 t7 T.P0 T.W T.R1 T.A T.Am (fun _ D => D.all (fun d => d == 0)) &&
        (Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F)).all
          (fun f => (f &&& Pilot.ChainH.chkWord cu h w b) == 0)) && G.toList.all (fun v => Nat.ble 1 v)) := by
  simp only [Pilot.CheckP.bodyGT, Pilot.ChainH.chainG, Pilot.ChainH.chainT, ChainUW.natStrict_eq]
  try rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyGT_out (h w b TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU) (G T : Pilot.Check95.WR) :
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F) =
      Pilot.ChainH.chainG h cu w G.P0 (G.W * Pilot.ChainH.cm h w) G.R1 (G.R1 * (Pilot.ChainH.cm h w <<< (2 * h * w)))
        (G.A * (Pilot.ChainH.cm h w <<< (2 * h * w))) (G.Am * Pilot.ChainH.cm h w) (fun F => F) := by
  simp only [Pilot.CheckP.bodyGT, Pilot.ChainH.chainG, Pilot.ChainH.chainT, ChainUW.natStrict_eq]
  try rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem gt_of_split (h w b TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU) (G T : Pilot.Check95.WR)
    (ha : gaOk h w b cu G = true)
    (hb : Pilot.ChainS.bodyGb h w b cu G (gaY h w b cu G) (fun ok _ => ok) = true)
    (hT : Pilot.ChainS.okT TW B t2 t3 t4 t5 t6 t7 T = true) :
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok) = true := by
  rw [bodyGT_ok, bodyGT_out]
  unfold Pilot.ChainS.okT at hT
  simp only [gaOk, gaY, Pilot.ChainS.bodyGa, Pilot.ChainS.bodyGb, Pilot.ChainS.chainG2, chainG3x_zero,
    Pilot.ChainS.chainG3, Pilot.ChainS.chainG45, Pilot.ChainS.chainG67, Pilot.ChainS.okG, Pilot.ChainH.chainG,
    ChainUW.natStrict_eq, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Pilot.Check95.WR.toList] at ha hb ⊢
  tauto
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem gCore {xa xb Na Nb E K E2 h w b TW B t2 t3 t4 t5 t6 t7 lb hs ww nW c2 c3 : ℕ} {CS4 : List ℕ}
    {cu : Pilot.ChainH.CU} {G T : Pilot.Check95.WR}
    (hxa : xa = Pilot.ChainS.bodyGa h w b 0 cu G (fun ok f2 f3 f24 => Pilot.CheckP.recB2 E K
      (ok && Pilot.ChainS.fitW K [f24]) (Pilot.CheckP.extW lb hs ww nW [c2, c3] [f2, f3]) [f24]))
    (hxb : xb = Pilot.ChainS.bodyGb h w b cu G (Pilot.CheckP.fldAt E K xa)
      (fun ok F => Pilot.CheckP.withChk E2 ok (Pilot.CheckP.extW lb hs ww nW CS4 F)))
    (ka : Pilot.CheckP.ckTop Na xa = true) (kb : Pilot.CheckP.ckTop Nb xb = true)
    (kT : Pilot.ChainS.okT TW B t2 t3 t4 t5 t6 t7 T = true)
    (h3w : 3 * ww ≤ 128) (hE : (lb * nW + 256 * hs) * 2 ≤ E) (hNa : Na = E + K) (hNb : Nb = E2)
    (hm2 : cu.mh2 < 2^(lb * (c2 + nW))) (hm3 : cu.mh3 < 2^(lb * (c3 + nW))) :
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok) = true := by
  rw [hNa] at ka
  rw [hNb] at kb
  have hxa1 : xa = Pilot.CheckP.recB2 E K (gaOk h w b cu G && Pilot.ChainS.fitW K [gaY h w b cu G])
      (Pilot.CheckP.extW lb hs ww nW [c2, c3] [gaF2 h w b cu G, gaF3 h w b cu G]) [gaY h w b cu G] :=
    hxa.trans (bodyGa_cps h w b cu G _)
  have hok : (gaOk h w b cu G && Pilot.ChainS.fitW K [gaY h w b cu G]) = true :=
    ok_of_recB2 ka hxa1 (by rw [List.length_singleton, Nat.one_mul])
  obtain ⟨hOKa, hfit⟩ := ChainCXS.band_split hok
  have hY : gaY h w b cu G < 2^K := fitW_lt hfit _ (List.mem_singleton_self _)
  have hX : Pilot.CheckP.extW lb hs ww nW [c2, c3] [gaF2 h w b cu G, gaF3 h w b cu G] < 2^E :=
    extW2_lt h3w (lt_of_le_of_lt (gaF2_le h w b cu G) hm2) (lt_of_le_of_lt (gaF3_le h w b cu G) hm3) hE
  have hxa2 : xa = Pilot.CheckP.recB2 E K true
      (Pilot.CheckP.extW lb hs ww nW [c2, c3] [gaF2 h w b cu G, gaF3 h w b cu G]) [gaY h w b cu G] := by
    rw [hxa1, hok]
  have hread : Pilot.CheckP.fldAt E K xa = gaY h w b cu G := by
    rw [hxa2]
    exact fldAt_recB2 hX hY
  have hxb1 : xb = Pilot.CheckP.withChk E2 (Pilot.ChainS.bodyGb h w b cu G (gaY h w b cu G) (fun ok _ => ok))
      (Pilot.CheckP.extW lb hs ww nW CS4 (Pilot.ChainS.bodyGb h w b cu G (gaY h w b cu G) (fun _ F => F))) := by
    rw [hxb, hread]
    exact bodyGb_cps h w b cu G (gaY h w b cu G) _
  have hOKb := ok_of_ckTop kb hxb1
  exact gt_of_split h w b TW B t2 t3 t4 t5 t6 t7 cu G T hOKa hOKb kT
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem gSplit {xa xb Na Nb E K E2 h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 lb hs ww nW c2 c3 : ℕ}
    {CS4 : List ℕ} {G T : Pilot.Check95.WR}
    (hxa : xa = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyGa h w b 0 cu G
      (fun ok f2 f3 f24 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [f24])
        (Pilot.CheckP.extW lb hs ww nW [c2, c3] [f2, f3]) [f24])))
    (hxb : xb = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyGb h w b cu G
      (Pilot.CheckP.fldAt E K xa) (fun ok F => Pilot.CheckP.withChk E2 ok (Pilot.CheckP.extW lb hs ww nW CS4 F))))
    (ka : Pilot.CheckP.ckTop Na xa = true) (kb : Pilot.CheckP.ckTop Nb xb = true)
    (kT : Pilot.ChainS.okT TW B t2 t3 t4 t5 t6 t7 T = true)
    (hlb : 2 ≤ 2 * h * w) (h3 : m3 ≤ m2) (h4 : m4 ≤ m2) (h5 : m5 ≤ m2) (h6 : m6 ≤ m2) (h7 : m7 ≤ m2)
    (hL : lb = 2 * h * w) (h3w : 3 * ww ≤ 128) (hm2 : m2 = c2 + nW) (hm3 : m3 = c3 + nW)
    (hE : (lb * nW + 256 * hs) * 2 ≤ E) (hNa : Na = E + K) (hNb : Nb = E2) :
    Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu =>
      Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok)) = true := by
  have hm2' : (cuW h w m2 m3 m4 m5 m6 m7).mh2 < 2^(lb * (c2 + nW)) := by
    rw [hL, ← hm2]
    exact mhW_lt h w m2
  have hm3' : (cuW h w m2 m3 m4 m5 m6 m7).mh3 < 2^(lb * (c3 + nW)) := by
    rw [hL, ← hm3]
    exact mhW_lt h w m3
  have hxa' : xa = Pilot.ChainS.bodyGa h w b 0 (cuW h w m2 m3 m4 m5 m6 m7) G
      (fun ok f2 f3 f24 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [f24])
        (Pilot.CheckP.extW lb hs ww nW [c2, c3] [f2, f3]) [f24]) :=
    hxa.trans (cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)
  have hxb' : xb = Pilot.ChainS.bodyGb h w b (cuW h w m2 m3 m4 m5 m6 m7) G (Pilot.CheckP.fldAt E K xa)
      (fun ok F => Pilot.CheckP.withChk E2 ok (Pilot.CheckP.extW lb hs ww nW CS4 F)) :=
    hxb.trans (cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)
  rw [cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7]
  exact gCore hxa' hxb' ka kb kT h3w hE hNa hNb hm2' hm3'
set_option maxRecDepth 16384 in
theorem chainR3x_zero {α : Type} (h : ℕ) (cs : Pilot.ChainH.CS) (w f2 Amc : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.chainR3x h cs w 0 f2 Amc k = Pilot.ChainS.chainR3 cs f2 Amc k := by
  first
    | rfl
    | simp only [Pilot.ChainS.chainR3x, beq_self_eq_true, cond_true]
    | simp [Pilot.ChainS.chainR3x]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyRa_cps {α : Type} (tau h w : ℕ) (cs : Pilot.ChainH.CS) (negPW sAm : Bool) (x : Pilot.Check95.WR)
    (k : Bool → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyRa tau h w 0 cs negPW sAm x k =
      k ([x.P0, x.W, x.R1, x.Am].all (fun u => Nat.ble 1 u))
        (Pilot.ChainS.bodyRa tau h w 0 cs negPW sAm x (fun _ a _ _ => a))
        (Pilot.ChainS.bodyRa tau h w 0 cs negPW sAm x (fun _ _ a _ => a))
        (Pilot.ChainS.bodyRa tau h w 0 cs negPW sAm x (fun _ _ _ a => a)) := by
  simp only [Pilot.ChainS.bodyRa, Pilot.ChainS.chainR2, chainR3x_zero, Pilot.ChainS.chainR3, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyRb_cps {α : Type} (tau h w : ℕ) (cs : Pilot.ChainH.CS) (sA : Bool) (x : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → List ℕ → α) :
    Pilot.ChainS.bodyRb tau h w cs sA x y k = k (Nat.ble 1 x.A) (Pilot.ChainS.bodyRb tau h w cs sA x y (fun _ F => F)) := by
  simp only [Pilot.ChainS.bodyRb, Pilot.ChainS.chainR45, Pilot.ChainS.chainR67, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okRa {v N E K tau h w m2 m3 m4 m5 m6 m7 lb hs ww nW : ℕ} {CS : List ℕ} {negPW sAm : Bool}
    {x : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.cstL3 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyRa tau h w 0 cs negPW sAm x
      (fun ok f2 f3 v24 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [v24])
        (Pilot.CheckP.extW lb hs ww nW CS [f2, f3]) [v24])))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + K) :
    [x.P0, x.W, x.R1, x.Am].all (fun u => Nat.ble 1 u) = true := by
  have e1 := hv.trans (cstL3_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyRa_cps tau h w _ negPW sAm x _)
  have hok := ok_of_recB2 hT e2 (by rw [hN, List.length_singleton, Nat.one_mul])
  exact (ChainCXS.band_split hok).1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okRb {v N E tau h w m2 m3 m4 m5 m6 m7 lb hs ww nW y : ℕ} {CS : List ℕ} {sA : Bool} {x : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.cstL47 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyRb tau h w cs sA x y
      (fun ok F => Pilot.CheckP.withChk E ok (Pilot.CheckP.extW lb hs ww nW CS F))))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E) : Nat.ble 1 x.A = true := by
  rw [hN] at hT
  have e1 := hv.trans (cstL47_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyRb_cps tau h w _ sA x y _)
  exact ok_of_ckTop hT e2
set_option maxHeartbeats 4000000 in
theorem rPos {x : Pilot.Check95.WR} (ha : [x.P0, x.W, x.R1, x.Am].all (fun u => Nat.ble 1 u) = true)
    (hb : Nat.ble 1 x.A = true) : x.toList.all (fun u => Nat.ble 1 u) = true := by
  simp only [Pilot.Check95.WR.toList, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ha ⊢
  tauto
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPF_cps {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ)
    (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyPF eis tau h w cs g re im k =
      k (Pilot.ChainS.bodyPF eis tau h w cs g re im (fun ok _ _ _ => ok))
        (Pilot.ChainS.bodyPF eis tau h w cs g re im (fun _ a _ _ => a))
        (Pilot.ChainS.bodyPF eis tau h w cs g re im (fun _ _ a _ => a))
        (Pilot.ChainS.bodyPF eis tau h w cs g re im (fun _ _ _ a => a)) := by
  simp only [Pilot.ChainS.bodyPF, Pilot.ChainS.formsW, Pilot.ChainS.prodC2, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPF_ok {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ)
    (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) :
    Pilot.ChainS.bodyPF eis tau h w cs g re im (fun ok _ _ _ => ok) =
      ([re.P0, im.P0, Pilot.CheckP.xform eis g.P0r g.P0i g.P0x re.P0 im.P0].all (fun u => Nat.ble 1 u) &&
        (Nat.ble 1 re.W && Nat.ble 1 im.W && (ChainCXS.yW eis tau h w g re im).2.2.2)) := by
  simp only [Pilot.ChainS.bodyPF, Pilot.ChainS.formsW, Pilot.ChainS.prodC2, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht, ChainCXS.yW]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPG_cps {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ)
    (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyPG eis tau h w cs g re im k =
      k (Pilot.ChainS.bodyPG eis tau h w cs g re im (fun ok _ _ _ => ok))
        (Pilot.ChainS.bodyPG eis tau h w cs g re im (fun _ a _ _ => a))
        (Pilot.ChainS.bodyPG eis tau h w cs g re im (fun _ _ a _ => a))
        (Pilot.ChainS.bodyPG eis tau h w cs g re im (fun _ _ _ a => a)) := by
  simp only [Pilot.ChainS.bodyPG, Pilot.ChainS.formsR, Pilot.ChainS.prodC2, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPG_ok {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ)
    (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) :
    Pilot.ChainS.bodyPG eis tau h w cs g re im (fun ok _ _ _ => ok) =
      ([re.R1, im.R1, Pilot.CheckP.xform eis g.Rr g.Ri g.Rx re.R1 im.R1].all (fun u => Nat.ble 1 u) &&
        (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 && (ChainCXS.yR eis tau h w g re im).2.2.2)) := by
  simp only [Pilot.ChainS.bodyPG, Pilot.ChainS.formsR, Pilot.ChainS.prodC2, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht, ChainCXS.yR]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem combV_cps {α : Type} (eis : Bool) (cs : Pilot.ChainH.CS) (g : Pilot.ChainPX.XSg) (f1 f2 f3 g1 g2 g3 : ℕ)
    (k : ℕ → ℕ → α) :
    Pilot.ChainS.combV eis cs g f1 f2 f3 g1 g2 g3 k =
      k (Pilot.ChainS.combV eis cs g f1 f2 f3 g1 g2 g3 (fun a _ => a))
        (Pilot.ChainS.combV eis cs g f1 f2 f3 g1 g2 g3 (fun _ b => b)) := by
  simp only [Pilot.ChainS.combV, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC3_cps {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ)
    (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) (k : Bool → ℕ → ℕ → α) :
    Pilot.ChainS.bodyC3 eis tau h w cs g re im V I k =
      k (Pilot.ChainS.bodyC3 eis tau h w cs g re im V I (fun ok _ _ => ok))
        (Pilot.ChainS.bodyC3 eis tau h w cs g re im V I (fun _ a _ => a))
        (Pilot.ChainS.bodyC3 eis tau h w cs g re im V I (fun _ _ a => a)) := by
  simp only [Pilot.ChainS.bodyC3, Pilot.ChainS.chainC3, Pilot.ChainPX.karaX, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC3_ok {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ)
    (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) :
    Pilot.ChainS.bodyC3 eis tau h w cs g re im V I (fun ok _ _ => ok) =
      (Nat.ble 1 re.Am && Nat.ble 1 im.Am && (ChainCXS.yM eis tau h w g re im).2.2.2) := by
  simp only [Pilot.ChainS.bodyC3, Pilot.ChainS.chainC3, Pilot.ChainPX.karaX, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht, ChainCXS.yM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC5_cps {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ)
    (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) (k : Bool → ℕ → ℕ → α) :
    Pilot.ChainS.bodyC5 eis tau h w cs g re im V I k =
      k (Pilot.ChainS.bodyC5 eis tau h w cs g re im V I (fun ok _ _ => ok))
        (Pilot.ChainS.bodyC5 eis tau h w cs g re im V I (fun _ a _ => a))
        (Pilot.ChainS.bodyC5 eis tau h w cs g re im V I (fun _ _ a => a)) := by
  simp only [Pilot.ChainS.bodyC5, Pilot.ChainS.chainC5, Pilot.ChainPX.karaX, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC5_ok {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ)
    (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) :
    Pilot.ChainS.bodyC5 eis tau h w cs g re im V I (fun ok _ _ => ok) =
      (Nat.ble 1 re.A && Nat.ble 1 im.A && (ChainCXS.yA eis tau h w g re im).2.2.2) := by
  simp only [Pilot.ChainS.bodyC5, Pilot.ChainS.chainC5, Pilot.ChainPX.karaX, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht, ChainCXS.yA]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okPF {v N E K X0 h w m2 m3 m4 m5 m6 m7 : ℕ} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyPF eis tau h w cs g re im
      (fun ok a1 a2 a3 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [a1, a2, a3]) X0 [a1, a2, a3])))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + 3 * K) :
    ([re.P0, im.P0, Pilot.CheckP.xform eis g.P0r g.P0i g.P0x re.P0 im.P0].all (fun u => Nat.ble 1 u) &&
      (Nat.ble 1 re.W && Nat.ble 1 im.W && (ChainCXS.yW eis tau h w g re im).2.2.2)) = true := by
  have e1 := hv.trans (cstL2_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyPF_cps ht h w _ g re im _)
  have hok := ok_of_recB2 hT e2 (hN.trans rfl)
  exact (bodyPF_ok ht h w _ g re im).symm.trans (ChainCXS.band_split hok).1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okPGV {v N E K X0 h w m2 m3 m4 m5 m6 m7 F1 F2 F3 : ℕ} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {g' : Pilot.ChainPX.XSg} {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyPG eis tau h w cs g re im
      (fun ok a1 a2 a3 => Pilot.ChainS.combV eis cs g' F1 F2 F3 a1 a2 a3
        (fun vr2 vi2 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [vr2, vi2]) X0 [vr2, vi2]))))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + 2 * K) :
    ([re.R1, im.R1, Pilot.CheckP.xform eis g.Rr g.Ri g.Rx re.R1 im.R1].all (fun u => Nat.ble 1 u) &&
      (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 && (ChainCXS.yR eis tau h w g re im).2.2.2)) = true := by
  have e1 := hv.trans (cstL2_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyPG_cps ht h w _ g re im _)
  have e3 := e2.trans (combV_cps eis _ g' F1 F2 F3 _ _ _ _)
  have hok := ok_of_recB2 hT e3 (hN.trans rfl)
  exact (bodyPG_ok ht h w _ g re im).symm.trans (ChainCXS.band_split hok).1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okC3 {v N E h w m2 m3 m4 m5 m6 m7 lb hs ww nW V I : ℕ} {CS : List ℕ} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.cstL3 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC3 eis tau h w cs g re im V I
      (fun ok re3 im3 => Pilot.CheckP.withChk E ok (Pilot.CheckP.extW lb hs ww nW CS [re3, im3]))))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E) :
    (Nat.ble 1 re.Am && Nat.ble 1 im.Am && (ChainCXS.yM eis tau h w g re im).2.2.2) = true := by
  rw [hN] at hT
  have e1 := hv.trans (cstL3_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyC3_cps ht h w _ g re im V I _)
  exact (bodyC3_ok ht h w _ g re im V I).symm.trans (ok_of_ckTop hT e2)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okC5 {v N E K h w m2 m3 m4 m5 m6 m7 lb hs ww nW W4 W5 : ℕ} {CS : List ℕ} {eis : Bool} {tau : ℕ}
    {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC5 eis tau h w cs g re im W4 W5
      (fun ok re5 im5 => Pilot.natStrict (re5 &&& cs.mh7) (fun r5h => Pilot.natStrict (im5 &&& cs.mh7) (fun i5h =>
        Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [r5h, i5h]) (Pilot.CheckP.extW lb hs ww nW CS [re5, im5])
          [r5h, i5h])))))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + 2 * K) :
    (Nat.ble 1 re.A && Nat.ble 1 im.A && (ChainCXS.yA eis tau h w g re im).2.2.2) = true := by
  have e1 := hv.trans (cstL45_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyC5_cps ht h w _ g re im W4 W5 _)
  simp only [ChainUW.natStrict_eq] at e2
  have hok := ok_of_recB2 hT e2 (hN.trans rfl)
  exact (bodyC5_ok ht h w _ g re im W4 W5).symm.trans (ChainCXS.band_split hok).1
set_option maxHeartbeats 4000000 in
theorem okOf23_of {eis : Bool} {tau h w : ℕ} {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hPF : ([re.P0, im.P0, Pilot.CheckP.xform eis g.P0r g.P0i g.P0x re.P0 im.P0].all (fun u => Nat.ble 1 u) &&
      (Nat.ble 1 re.W && Nat.ble 1 im.W && (ChainCXS.yW eis tau h w g re im).2.2.2)) = true)
    (hPG : ([re.R1, im.R1, Pilot.CheckP.xform eis g.Rr g.Ri g.Rx re.R1 im.R1].all (fun u => Nat.ble 1 u) &&
      (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 && (ChainCXS.yR eis tau h w g re im).2.2.2)) = true)
    (hM : (Nat.ble 1 re.Am && Nat.ble 1 im.Am && (ChainCXS.yM eis tau h w g re im).2.2.2) = true) :
    ChainCXS.okOf23 eis tau h w g re im = true := by
  unfold ChainCXS.okOf23
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hPF hPG hM ⊢
  tauto
theorem okA_of {eis : Bool} {tau h w : ℕ} {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hA : (Nat.ble 1 re.A && Nat.ble 1 im.A && (ChainCXS.yA eis tau h w g re im).2.2.2) = true) :
    ChainCXS.okOfA eis tau h w g re im = true := by
  unfold ChainCXS.okOfA
  exact hA
end CutSound.SplitG
end
end
section
noncomputable section
namespace CutSound.SplitB95
def g78 : Pilot.CheckP.CXSg := ⟨false, true, true, false, false, true, false, true, true, false, true, true, true,
  true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
def g56 : Pilot.CheckP.CXSg := ⟨true, true, false, false, false, false, true, true, false, false, true, false, false,
  false, false, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
  true⟩
theorem wr_eq (i : ℕ) : Pilot.Q95.wr i = Pilot.Q95.o95.getD i ⟨0, 0, 0, 0, 0⟩ := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem hG95 : Pilot.ChainH.cstU 9 30 502016 417767 333518 249270 165020 80772 (fun cu =>
      Pilot.CheckP.bodyGT 9 30 25 81 30 502015 417765 333515 249266 165015 80766 cu
        (Pilot.Q95.o95.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q95.o95.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true := by
  have hk := SplitG.gSplit Pilot.Nd95.xGa.property Pilot.Nd95.xGb.property Pilot.Nd95.kGa Pilot.Nd95.kGb
    Pilot.Nd95.kTk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [wr_eq 1, wr_eq 0] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos2 : (Pilot.Q95.o95.getD 2 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have ha := SplitG.okRa Pilot.Nd95.xR1a.property Pilot.Nd95.kR1a (by norm_num)
  have hb := SplitG.okRb Pilot.Nd95.xR1b.property Pilot.Nd95.kR1b (by norm_num)
  have hk := SplitG.rPos ha hb
  rw [wr_eq 2] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos3 : (Pilot.Q95.o95.getD 3 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have ha := SplitG.okRa Pilot.Nd95.xR2a.property Pilot.Nd95.kR2a (by norm_num)
  have hb := SplitG.okRb Pilot.Nd95.xR2b.property Pilot.Nd95.kR2b (by norm_num)
  have hk := SplitG.rPos ha hb
  rw [wr_eq 3] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos4 : (Pilot.Q95.o95.getD 4 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have ha := SplitG.okRa Pilot.Nd95.xR3a.property Pilot.Nd95.kR3a (by norm_num)
  have hb := SplitG.okRb Pilot.Nd95.xR3b.property Pilot.Nd95.kR3b (by norm_num)
  have hk := SplitG.rPos ha hb
  rw [wr_eq 4] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem ok78 : ChainCXS.okOf23 false 0 9 27 g78 (Pilot.Q95.o95.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q95.o95.getD 8 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hPF := SplitG.okPF ChainCXS.tw00 Pilot.Nd95.xC5PF012.property Pilot.Nd95.kC5PF012 (by norm_num)
  have hPG := SplitG.okPGV ChainCXS.tw00 Pilot.Nd95.xC5PG012V.property Pilot.Nd95.kC5PG012V (by norm_num)
  have hM := SplitG.okC3 ChainCXS.tw00 Pilot.Nd95.xC5L3.property Pilot.Nd95.kC5L3 (by norm_num)
  have hk := SplitG.okOf23_of hPF hPG hM
  rw [wr_eq 7, wr_eq 8] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okA78 : ChainCXS.okOfA false 0 9 27 g78 (Pilot.Q95.o95.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q95.o95.getD 8 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hA := SplitG.okC5 ChainCXS.tw00 Pilot.Nd95.xC5L5.property Pilot.Nd95.kC5L5 (by norm_num)
  have hk := SplitG.okA_of hA
  rw [wr_eq 7, wr_eq 8] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem ok56 : ChainCXS.okOf23 false 0 9 27 g56 (Pilot.Q95.o95.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q95.o95.getD 6 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hPF := SplitG.okPF ChainCXS.tw00 Pilot.Nd95.xC4PF012.property Pilot.Nd95.kC4PF012 (by norm_num)
  have hPG := SplitG.okPGV ChainCXS.tw00 Pilot.Nd95.xC4PG012V.property Pilot.Nd95.kC4PG012V (by norm_num)
  have hM := SplitG.okC3 ChainCXS.tw00 Pilot.Nd95.xC4L3.property Pilot.Nd95.kC4L3 (by norm_num)
  have hk := SplitG.okOf23_of hPF hPG hM
  rw [wr_eq 5, wr_eq 6] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okA56 : ChainCXS.okOfA false 0 9 27 g56 (Pilot.Q95.o95.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q95.o95.getD 6 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hA := SplitG.okC5 ChainCXS.tw00 Pilot.Nd95.xC4L5.property Pilot.Nd95.kC4L5 (by norm_num)
  have hk := SplitG.okA_of hA
  rw [wr_eq 5, wr_eq 6] at hk
  exact hk
end CutSound.SplitB95
end
end
section
noncomputable section
namespace CutSound.PagesPKWin
open Finset CutSound.Word CutSound.Layout CutSound.PagesWord CutSound.PagesU1 CutSound.PagesU4
  CutSound.PagesPKRec
set_option maxRecDepth 8192 in
theorem recW_top {lb hs w Kc nW c C X g0 : ℕ} (hw : 0 < w) (hKc : 0 < Kc) (hhs : hs = 3 * Kc)
    (hlb : lb = 2 * (hs * w)) (hcC : c ≤ C) (hg0 : g0 = Pilot.ones lb C * Pilot.CheckP.gmask0 hs w)
    (hX : X < 2^(lb * (c + nW)))
    (h0 : ∀ b < hs, ∑ l ∈ range c, Nat.mod (X / 2^(lb * l + (hs + b) * w)) (2^w) < 2^(3 * w))
    (h1 : ∀ b < hs, ∑ l ∈ range c, l * Nat.mod (X / 2^(lb * l + (hs + b) * w)) (2^w) < 2^(3 * w)) :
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
    have h := lane_fits (fun s _ => lane_lt w (2 * hs * l + s) X) (hdig l)
    rw [← hlb] at h
    exact h
  have hD : ∀ l < c, (packed w hs (fun s => laneE w (2 * hs * l + s) X) +
      packed w hs (fun b => Nat.mod (X / 2^(lb * l + (hs + b) * w)) (2^w)) * 2^(hs * w)) >>> (hs * w) =
      packed w hs (fun b => Nat.mod (X / 2^(lb * l + (hs + b) * w)) (2^w)) := fun l _ => lane_shr (hlow l)
  rw [recW_eq hw hKc hhs hlb hcC hg0 (top_slots hw hhs0 hlb hX) hVf hD (fun l _ => hdig l) h0 h1]
theorem reG_lanes {L1 L2 hs w nW d F : ℕ} {lo : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (hK : 0 < hs * w)
    (hL1 : L1 = 2 * (hs * w)) (hL2 : hs * w ≤ L2) (h21 : L2 ≤ L1) (hnd : nW ≤ 2^d)
    (hlo : ∀ l < nW, lo l < 2^(hs * w)) (hD : ∀ l < nW, Fits w hs (D l)) :
    Pilot.NodesPK.reG L1 L2 hs w nW d
        (packed L1 nW (fun l => lo l + packed w hs (D l) * 2^(hs * w)) + (F <<< (L1 * nW))) =
      packed L2 nW (fun l => packed w hs (D l)) + (F <<< (L2 * nW)) := by
  have hP : ∀ l < nW, packed w hs (D l) < 2^(hs * w) := fun l hl => by
    rw [Nat.mul_comm hs w]
    exact packed_lt w hs _ (hD l hl)
  have hW : Fits L1 nW (fun l => lo l + packed w hs (D l) * 2^(hs * w)) := by
    intro l hl
    have h := add_mul_lt (hlo l hl) (hP l hl)
    rw [← two_mul, ← hL1] at h
    exact h
  exact reG_eq hK hL1 hL2 h21 hnd hW (fun l hl => lane_shr (hlo l hl)) (fun l hl => hP l hl)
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
theorem planeL_packed {L n nr off w : ℕ} (hL : 0 < L) (hw : off + w ≤ L) (hnr : nr ≤ n) (Wl dig : ℕ → ℕ)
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
        rw [e, word_testBit Wl hW hl' (show off + i < L by omega), if_pos hl', ← hd l hl', SwarWord.bit_mod,
          Nat.testBit_shiftRight]
        simp [hiw]
      · have h1 : L * nr ≤ L * l := Nat.mul_le_mul_left L (by omega)
        rw [high_bit Wl hW (show L * nr ≤ off + (L * l + i) by omega), if_neg hl', Nat.zero_testBit]
    · simp only [hiw, decide_false, Bool.and_false]
      by_cases hl' : l < nr
      · rw [if_pos hl', ← hd l hl']
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w))
          (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show w ≤ i by omega)))).symm
      · rw [if_neg hl', Nat.zero_testBit]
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
set_option maxRecDepth 8192 in
theorem rec1_eq {lb hs w Kc n1 bias : ℕ} {pos : Bool} {A : ℕ} {f : ℕ → ℕ → ℤ}
    (hw : 0 < w) (hKc : 0 < Kc) (hhs : hs = 3 * Kc) (hlb : lb = 2 * (hs * w))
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
  have hlb0 : 0 < lb := by
    rw [hlb, hhs]
    exact Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.mul_pos (by norm_num) hKc) hw)
  have hB : (Pilot.ones lb n1 * Pilot.NodesPK.subC w hs (bias * (1 <<< (w - 1)))) <<< (hs * w) =
      packed lb n1 (fun _ => packed w hs (fun _ => bias * 2^(w-1)) * 2^(hs * w)) := by
    rw [Nat.one_shiftLeft]
    exact biasW_eq hlb0
  have hU : (bif pos then (Pilot.ones lb n1 * Pilot.NodesPK.subC w hs (bias * (1 <<< (w - 1)))) <<< (hs * w) + A
      else (Pilot.ones lb n1 * Pilot.NodesPK.subC w hs (bias * (1 <<< (w - 1)))) <<< (hs * w) - A) =
      packed lb n1 (fun l => packed w hs (fun b => (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat) *
        2^(hs * w)) := by
    rw [hB]
    exact sign_comb pos (bias_add f (fun l hl b hb => (hf l hl b hb).1)) hA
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
    have h := add_mul_lt (Nat.two_pow_pos (hs * w)) hP
    rw [Nat.zero_add, ← two_mul, ← hlb] at h
    exact h
  have hD : ∀ l < n1, (packed w hs (fun b => (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat) * 2^(hs * w)) >>>
      (hs * w) = packed w hs (fun b => (f l b + ((bias * 2^(w-1) : ℕ) : ℤ)).toNat) := fun l _ => by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  unfold Pilot.NodesPK.rec1
  simp only [ChainUW.natStrict_eq]
  rw [hU, recW_eq hw hKc hhs hlb (le_refl n1) rfl hX hVf hD hDf h0 h1, SwarWord.packed_zero, Nat.mul_zero,
    Nat.shiftLeft_zero, Nat.zero_add]
end CutSound.PagesPKWin
end
end
section
noncomputable section
namespace CutSound.PagesPKCls
open Finset CutSound.Word
theorem part0 (v : ℤ) : Pilot.LinT.part 0 v = v.toNat := rfl
theorem part1 (v : ℤ) : Pilot.LinT.part 1 v = (-v).toNat := rfl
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
    rw [if_neg (show ¬(nr + x < nr) by omega), Nat.zero_mul]
  rw [Finset.sum_eq_zero h2, Nat.add_zero]
  exact Finset.sum_congr rfl (fun x hx => by rw [if_pos (Finset.mem_range.mp hx)])
theorem pad_sub {S nc nr l : ℕ} (F : ℕ → ℕ) :
    (if l < nr then packed S nc F else 0) = packed S nc (fun c => if l < nr then F c else 0) := by
  by_cases h : l < nr
  · rw [if_pos h]
    exact pack_congr S nc (fun c _ => (if_pos h).symm)
  · rw [if_neg h]
    have e : packed S nc (fun c => if l < nr then F c else 0) = packed S nc (fun _ => 0) :=
      pack_congr S nc (fun c _ => if_neg h)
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
  exact if_pos rfl
theorem gS_ne (G : ℕ → ℕ → ℕ) (k b s : ℕ) (hs : s ≠ 0) : gS G k b s = 0 := by
  unfold gS
  exact if_neg hs
theorem A0_gS (G : ℕ → ℕ → ℕ) (k N : ℕ) : PagesU5.A0 (gS G) k 0 N = ∑ b ∈ range N, 6 * G k b := by
  unfold PagesU5.A0
  simp only [gS_zero]
theorem A1_gS (G : ℕ → ℕ → ℕ) (k N : ℕ) : PagesU5.A1 (gS G) k 0 N = ∑ b ∈ range N, b * (6 * G k b) := by
  unfold PagesU5.A1
  simp only [gS_zero]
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
    rw [if_pos (rfl : (0:ℕ) = 0)]
    have h := PagesU4.pair_fld0 (W := 256) (a := F) (b := 0) hF
    rw [Nat.shiftLeft_eq, Nat.zero_mul, Nat.add_zero] at h
    exact h
  · rw [if_neg hs]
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
    exact lt_of_lt_of_le (hlt i (List.mem_range.mp hi)) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  intro k hk1 hk7 s hs
  have hf : Pilot.NodesU.fld 1536 (k - 1) (Pilot.NodesU.catW 1536 ((List.range 7).map F)) = F (k - 1) := by
    rw [PagesU1.fld_catW (i := k - 1) hmem (by rw [List.length_map, List.length_range]; omega),
      PagesL1b.getD_map_range F 0 (show k - 1 < 7 by omega)]
  rw [PagesU7.stA_eq, PagesU7.stA_eq, fld_nest _ _ _ hs, hf, fld256_lt (hlt (k - 1) (by omega))]
  by_cases hs0 : s = 0
  · subst hs0
    rw [if_pos (rfl : (0:ℕ) = 0), hF k hk1 hk7]
    have hb := hA k hk1 hk7
    exact ⟨PagesU4.pair_fld0 hb.1, PagesU4.pair_fld1 hb.1 hb.2⟩
  · rw [if_neg hs0, PagesU5.fld_zero, PagesU5.fld_zero]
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
  exact if_pos rfl
theorem stPF_k (p : Pilot.NodesPK.PlanP) (t : Pilot.NodesL.Tab) (Xs R1s : List ℕ) (gb b x : ℕ) {k : ℕ}
    (hk2 : 2 ≤ k) :
    stPF p t Xs R1s gb b x (k - 1) =
      Pilot.NodesL.stFieldL (p.cs.getD (k - 2) 0 + gb) (p.bs.getD (k - 2) 0) p.beta t x
        ((List.range t.J).map (Pilot.NodesPK.foldK p Xs gb k b)) := by
  unfold stPF
  rw [if_neg (show ¬(k - 1 = 0) by omega), show k - 1 - 1 = k - 2 by omega, show k - 1 + 1 = k by omega]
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
end CutSound.PagesPKCls
end
end
section
namespace Pilot.Nd95
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 0 [0, 14, 28, 29]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_42 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 0 [42, 43, 57, 71]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 1 [1, 13, 15, 27]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_44 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 1 [44, 56, 58, 70]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 2 [3, 17, 26, 31]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_40 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 2 [40, 45, 54, 68]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 3 [6, 8, 20, 34]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_37 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 3 [37, 51, 63, 65]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 4 [2, 12, 16, 30]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_41 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 4 [41, 55, 59, 69]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_5_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 5 [4, 10, 24, 33]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_5_38 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 5 [38, 47, 61, 67]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_6_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 6 [5, 9, 19, 23]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_6_48 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 6 [48, 52, 62, 66]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_7_11 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 7 [11, 18, 25, 32]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_7_39 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 7 [39, 46, 53, 60]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_8_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 8 [7, 21, 22, 35]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_8_36 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 0 16379 16384 8 [36, 49, 50, 64]
    (fldAt 0 1572384 (Pilot.Th95.tlWf 0)) (fldAt 0 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 0 [0, 14, 28, 29]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_42 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 0 [42, 43, 57, 71]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 1 [1, 13, 15, 27]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_44 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 1 [44, 56, 58, 70]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 2 [3, 17, 26, 31]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_40 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 2 [40, 45, 54, 68]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 3 [6, 8, 20, 34]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_37 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 3 [37, 51, 63, 65]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 4 [2, 12, 16, 30]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_41 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 4 [41, 55, 59, 69]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_5_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 5 [4, 10, 24, 33]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_5_38 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 5 [38, 47, 61, 67]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_6_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 6 [5, 9, 19, 23]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_6_48 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 6 [48, 52, 62, 66]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_7_11 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 7 [11, 18, 25, 32]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_7_39 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 7 [39, 46, 53, 60]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_8_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 8 [7, 21, 22, 35]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_8_36 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 16379 16379 16384 8 [36, 49, 50, 64]
    (fldAt 1572384 1572384 (Pilot.Th95.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 0 [0, 14, 28, 29]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_42 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 0 [42, 43, 57, 71]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 1 [1, 13, 15, 27]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_44 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 1 [44, 56, 58, 70]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 2 [3, 17, 26, 31]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_40 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 2 [40, 45, 54, 68]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 3 [6, 8, 20, 34]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_37 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 3 [37, 51, 63, 65]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 4 [2, 12, 16, 30]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_41 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 4 [41, 55, 59, 69]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_5_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 5 [4, 10, 24, 33]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_5_38 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 5 [38, 47, 61, 67]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_6_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 6 [5, 9, 19, 23]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_6_48 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 6 [48, 52, 62, 66]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_7_11 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 7 [11, 18, 25, 32]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_7_39 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 7 [39, 46, 53, 60]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_8_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 8 [7, 21, 22, 35]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_8_36 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 32758 16379 16384 8 [36, 49, 50, 64]
    (fldAt 3144768 1572384 (Pilot.Th95.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 0 [0, 14, 28, 29]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_42 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 0 [42, 43, 57, 71]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 1 [1, 13, 15, 27]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_44 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 1 [44, 56, 58, 70]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 2 [3, 17, 26, 31]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_40 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 2 [40, 45, 54, 68]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 3 [6, 8, 20, 34]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_37 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 3 [37, 51, 63, 65]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 4 [2, 12, 16, 30]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_41 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 4 [41, 55, 59, 69]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_5_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 5 [4, 10, 24, 33]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_5_38 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 5 [38, 47, 61, 67]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_6_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 6 [5, 9, 19, 23]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_6_48 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 6 [48, 52, 62, 66]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_7_11 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 7 [11, 18, 25, 32]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_7_39 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 7 [39, 46, 53, 60]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_8_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 8 [7, 21, 22, 35]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_8_36 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t95 XsP R1P 49137 2443 2448 8 [36, 49, 50, 64]
    (fldAt 4717152 234528 (Pilot.Th95.tlWf 0)) (fldAt 4717152 234528 (Pilot.Th95.thWf 0)) = true := by
  decide +kernel
end Pilot.Nd95
end
section
noncomputable section
namespace CutSound.Glue63
open CutSound.Word CutSound.SegQ CutSound.PWordSeg
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def contig63 : contig (fun x : Pilot.SegBox Pilot.Q63.sg => x.1) (fun x => x.2.2.2.1) 526379 S1G63.segs = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def end63 : endJ (fun x : Pilot.SegBox Pilot.Q63.sg => x.1) 526379 S1G63.segs = 2900222 := by
  decide +kernel
set_option maxRecDepth 65536 in
def len63 : S1G63.segs.length ≤ 2 ^ 20 := by
  decide +kernel
theorem lo63w : Edge.edgeOk Pilot.Q63.seed 526379 43 = true := by
  decide +kernel
theorem hi63w : Edge.edgeOk Pilot.Q63.seed 2900222 1000006761 = true := by
  decide +kernel
theorem mx63w : Edge.edgeOk Pilot.Q63.seed 1980569 1399991 = true := by
  decide +kernel
theorem e_lo : Edge.ideal (3 * 46650) 526379 ≤ 43 := by
  rw [show (3:ℕ) * 46650 = 139950 by norm_num]
  exact le_of_eq (Edge.edgeOk_sound S1G63.cover (by norm_num) lo63w).symm
theorem e_hi : Node.cap + 1 ≤ Edge.ideal (3 * 46650) 2900222 := by
  rw [show (3:ℕ) * 46650 = 139950 by norm_num, ← Edge.edgeOk_sound S1G63.cover (by norm_num) hi63w]
  decide
theorem e_mx : 1399991 = Edge.ideal (3 * 46650) (3 * (175459 + 484730) + 2) := by
  rw [show (3:ℕ) * 46650 = 139950 by norm_num, show 3 * (175459 + 484730) + 2 = 1980569 by norm_num]
  exact Edge.edgeOk_sound S1G63.cover (by norm_num) mx63w
theorem WC63 : PWordG.WinCtx 46650 1399991 Node.cap 175459 791282 484730 2 1 526379 2900222 where
  R0 := by decide
  B1 := by decide +kernel
  n2 := by decide
  lmn := by decide
  p02 := by decide
  rt2 := by decide
  a01 := by decide
  hlo := by decide
  hhi := by decide
  elo := e_lo
  ehi := e_hi
  emx := e_mx
theorem ha63 : 3 * 175459 ≤ 526379 := by decide
theorem hS63 : 2900222 ≤ 3 * 175459 + 3 * 791282 := by decide
theorem h2 {x : Pilot.SegBox Pilot.Q63.sg} (hx : x ∈ S1G63.segs) : 2 ≤ x.1 := by
  obtain ⟨-, -, -, h3, -⟩ := S1G63.elem hx
  omega
theorem c128 {x : Pilot.SegBox Pilot.Q63.sg} (hx : x ∈ S1G63.segs) :
    ∀ a < 63, ∀ i < 2 ^ x.1, bcnt 63 139950 1000000001 x.1 x.2.2.2.1 a i < 128 := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := S1G63.elem hx
  have hok := S1G63.okU hx
  obtain ⟨hY, hc⟩ := SegPBatch.dataU S1G63.cover hj ⟨hb1, hb2⟩ h3 h17 S1G63.hodd S1G63.hq3 S1G63.hqL
    S1G63.hcap hok
  obtain ⟨-, hm⟩ := SegPSem.okSegP_condU hok
  have hq128 : 63 ≤ 128 := by norm_num
  refine SegPSem.mask_smallU h3 hq128 _ hc ?_
  rw [← hY]
  exact beq_iff_eq.mp hm
end CutSound.Glue63
end
end
