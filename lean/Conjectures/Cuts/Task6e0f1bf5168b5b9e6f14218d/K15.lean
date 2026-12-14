import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K14
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngineB
section
noncomputable section
namespace CutSound.PagesPKChk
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
  · rw [if_pos h]
    exact pack_congr S nc (fun c _ => (if_pos h).symm)
  · rw [if_neg h]
    have e : packed S nc (fun c => if L + dn < n ∧ up ≤ L + dn then φ c k (L + dn - up) else 0) =
        packed S nc (fun _ => 0) := pack_congr S nc (fun c _ => if_neg h)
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
      · rw [if_pos (show L + t.dn < n ∧ t.up ≤ L + t.dn from ⟨ht.1, hu⟩),
          if_pos (show L + t.dn < n' ∧ t.up ≤ L + t.dn from ⟨ht.2, hu⟩)]
      · rw [if_neg (show ¬(L + t.dn < n ∧ t.up ≤ L + t.dn) from fun hh => hu hh.2),
          if_neg (show ¬(L + t.dn < n' ∧ t.up ≤ L + t.dn) from fun hh => hu hh.2)]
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
theorem cls_bounds {n Wb : ℕ} (ts : List Pilot.Nodes.OTerm) (F : ℕ → ℕ → ℕ) (hF : ∀ k L, F k L ≤ 2^33)
    (hcs : csum false ts = 2178) (hct : csum true ts ≤ 14466) (h16 : n ≤ 2^16) (hWb : Wb + n ≤ 2^24) :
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
    have hnum := run_num (Wb := Wb) (m := m) (le_trans hm h16) (by omega) (csum true ts) hct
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
theorem thrP_rep {L h nc tlW : ℕ} (hL : 96 * nc + 16 ≤ L) (h96 : 96 ≤ L) (hh : 3 ≤ h)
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
  rw [if_pos hj, ← Finset.mul_sum]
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
    (h16 : p.h ≤ 16) (hnn : nn + 5 ≤ nr) (hnr : nr ≤ 2^p.h) (hWb : Wb + 2^p.h ≤ 2^24)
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
    rw [if_pos (show L < nr by omega), PagesPKCls.gS_zero]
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
    rw [if_pos hL', PagesPKCls.gS_zero]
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
    (hWb : p.Wb0 + gb + 2^p.h ≤ 2^24)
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
end CutSound.PagesPKChk
end
end
section
noncomputable section
namespace CutSound.PagesPKRec2
open Finset CutSound.Word CutSound.Layout CutSound.PagesWord CutSound.PagesU1
def nxtLo (c : ℕ) (lo : ℕ → ℕ) (l : ℕ) : ℕ := if l + 1 < c then lo (l + 1) else 0
def shDig (hs w : ℕ) (D : ℕ → ℕ) (g b : ℕ) : ℕ := if b < hs then D b else laneE w (b - hs) g
theorem shDig_pos {hs w : ℕ} (D : ℕ → ℕ) (g : ℕ) {b : ℕ} (hb : b < hs) : shDig hs w D g b = D b := by
  unfold shDig
  exact if_pos hb
theorem shDig_neg {hs w : ℕ} (D : ℕ → ℕ) (g : ℕ) {b : ℕ} (hb : ¬ b < hs) :
    shDig hs w D g b = laneE w (b - hs) g := by
  unfold shDig
  exact if_neg hb
theorem shDig_lt {hs w : ℕ} {D : ℕ → ℕ} (hD : Fits w hs D) (g b : ℕ) : shDig hs w D g b < 2^w := by
  by_cases hb : b < hs
  · rw [shDig_pos D g hb]
    exact hD b hb
  · rw [shDig_neg D g hb]
    exact lane_lt w _ g
theorem nxtLo_lt {c K : ℕ} {lo : ℕ → ℕ} (hlo : ∀ l < c, lo l < 2^K) (l : ℕ) : nxtLo c lo l < 2^K := by
  unfold nxtLo
  by_cases h : l + 1 < c
  · rw [if_pos h]
    exact hlo (l + 1) h
  · rw [if_neg h]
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
    rw [if_neg hm, Nat.zero_mul]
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
      rw [if_pos hl1, e3, word_testBit V hV hl1 (show i' < 2 * K by omega), SwarWord.bit_mod]
      simp only [hi', decide_true, Bool.true_and]
    · have h4 : 2 * K * c ≤ 2 * K * (l + 1) := Nat.mul_le_mul_left _ (by omega)
      have e3 : 2 * K * (l + 1) = 2 * K * l + 2 * K := by ring
      rw [if_neg hl1, Nat.zero_testBit,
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
    · rw [if_pos h, if_pos h, hV (l + 1) h, lmod_add_mul_right, lmod_of_lt (hlo (l + 1) h)]
    · rw [if_neg h, if_neg h]
  rw [e1, e2]
theorem lane_trunc {w hs Kc g : ℕ} (hw : 0 < w) (D : ℕ → ℕ) (hD : Fits w hs D) (hg : g < 2^(hs * w))
    (hK1 : hs ≤ 3 * Kc) (hK3 : 3 * Kc ≤ 2 * hs) :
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
    first
      | ring1
      | rw [← pow_mul, Nat.mul_comm (2^(w * hs)) g, Nat.mul_comm w hs]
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
set_option maxRecDepth 8192 in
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
  · rw [if_pos (rfl : (0:ℕ) = 0), e0, hF 0 (by norm_num)]
    exact key 0 (by norm_num) i0 hb'
  · rw [if_neg (show ¬ ((1:ℕ) = 0) by norm_num), if_pos (rfl : (1:ℕ) = 1), e1, hF 1 (by norm_num)]
    exact key 1 (by norm_num) i0 hb'
  · rw [if_neg (show ¬ ((2:ℕ) = 0) by norm_num), if_neg (show ¬ ((2:ℕ) = 1) by norm_num), e2,
      hF 2 (by norm_num)]
    exact key 2 (by norm_num) i0 hb'
set_option maxRecDepth 8192 in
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
set_option maxRecDepth 8192 in
theorem rec1_eq2 {lb hs w Kc n1 bias : ℕ} {pos : Bool} {A : ℕ} {f : ℕ → ℕ → ℤ}
    (hw : 0 < w) (hKc : 2 ≤ Kc) (hhs : (hs + 2) / 3 = Kc) (hlb : lb = 2 * (hs * w))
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
end CutSound.PagesPKRec2
end
end
section
noncomputable section
namespace CutSound.NdRecG
open Finset CutSound.Word
set_option maxHeartbeats 4000000 in
theorem cstS_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CS → α) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) := by
  simp only [Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxHeartbeats 4000000 in
theorem csLm4 (h w m2 m3 m4 m5 m6 m7 : ℕ) :
    (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)).lm4 = (1 <<< (m4 * (2*h*w))) - 1 := by
  simp only [Pilot.ChainH.cstS, ChainUW.natStrict_eq]
theorem lm4_lt (h w m2 m3 m4 m5 m6 m7 : ℕ) :
    (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)).lm4 < 2^(m4 * (2*h*w)) := by
  rw [csLm4, Nat.one_shiftLeft]
  exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
set_option maxHeartbeats 8000000 in
theorem boxR {v E h ww m2 m3 m4 m5 m6 m7 tau lb hs w nW : ℕ} {CS : List ℕ} {neg sAm sA : Bool}
    {x : Pilot.Check95.WR}
    (hv : v = Pilot.ChainH.cstS h ww m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyR tau h ww cs neg x
      (fun ok F => Pilot.CheckP.withChk E ok (Pilot.CheckP.extW lb hs w nW CS (Pilot.CheckP.fixR cs sAm sA F))))) :
    v = Pilot.CheckP.withChk E
      (Pilot.ChainH.cstS h ww m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyR tau h ww cs neg x (fun ok _ => ok)))
      (Pilot.CheckP.extW lb hs w nW CS (Pilot.ChainH.cstS h ww m2 m3 m4 m5 m6 m7 (fun cs =>
        Pilot.CheckP.bodyR tau h ww cs neg x (fun _ F => Pilot.CheckP.fixR cs sAm sA F)))) := by
  subst hv
  simp only [Pilot.ChainH.cstS, Pilot.CheckP.bodyR, Pilot.ChainPX.chainRc, ChainUW.natStrict_eq]
set_option maxHeartbeats 8000000 in
theorem lenR (h w m2 m3 m4 m5 m6 m7 tau : ℕ) (neg : Bool) (x : Pilot.Check95.WR) (sAm sA : Bool) :
    (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs =>
      Pilot.CheckP.bodyR tau h w cs neg x (fun _ F => Pilot.CheckP.fixR cs sAm sA F))).length = 6 := by
  simp only [Pilot.ChainH.cstS, Pilot.CheckP.bodyR, Pilot.ChainPX.chainRc, ChainUW.natStrict_eq,
    Pilot.CheckP.fixR, List.length_cons, List.length_nil]
set_option maxHeartbeats 8000000 in
theorem boxG {v E h w m2 m3 m4 m5 m6 m7 b TW B t2 t3 t4 t5 t6 t7 lb hs w' nW : ℕ} {CS : List ℕ}
    {G T : Pilot.Check95.WR}
    (hv : v = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu =>
      Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T
        (fun ok F => Pilot.CheckP.withChk E ok (Pilot.CheckP.extW lb hs w' nW CS F)))) :
    v = Pilot.CheckP.withChk E
      (Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu =>
        Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok)))
      (Pilot.CheckP.extW lb hs w' nW CS (Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu =>
        Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F)))) := by
  subst hv
  simp only [Pilot.ChainH.cstU, Pilot.CheckP.bodyGT, Pilot.ChainH.chainG, Pilot.ChainH.chainT,
    ChainUW.natStrict_eq]
set_option maxHeartbeats 8000000 in
theorem lenG (h w m2 m3 m4 m5 m6 m7 b TW B t2 t3 t4 t5 t6 t7 : ℕ) (G T : Pilot.Check95.WR) :
    (Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu =>
      Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F))).length = 6 := by
  simp only [Pilot.ChainH.cstU, Pilot.CheckP.bodyGT, Pilot.ChainH.chainG, Pilot.ChainH.chainT,
    ChainUW.natStrict_eq, List.length_cons, List.length_nil]
def p23 (eis : Bool) (h w m2 m3 m4 m5 m6 m7 : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (i : ℕ) : ℕ :=
  Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs =>
    Pilot.CheckP.bodyCX23 eis 0 h w cs g re im (fun _ a b c d => [a, b, c, d].getD i 0))
set_option maxHeartbeats 8000000 in
theorem cps23 {α : Type} (eis : Bool) (h w m2 m3 m4 m5 m6 m7 : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR)
    (K : Pilot.ChainH.CS → Bool → ℕ → ℕ → ℕ → ℕ → α) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyCX23 eis 0 h w cs g re im (K cs)) =
      K (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs))
        (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs =>
          Pilot.CheckP.bodyCX23 eis 0 h w cs g re im (fun ok _ _ _ _ => ok)))
        (p23 eis h w m2 m3 m4 m5 m6 m7 g re im 0) (p23 eis h w m2 m3 m4 m5 m6 m7 g re im 1)
        (p23 eis h w m2 m3 m4 m5 m6 m7 g re im 2) (p23 eis h w m2 m3 m4 m5 m6 m7 g re im 3) := by
  simp only [p23, Pilot.ChainH.cstS, Pilot.CheckP.bodyCX23, Pilot.CheckP.yforms, Pilot.ChainPX.chainCX23,
    Pilot.ChainPX.karaX, ChainUW.natStrict_eq, List.getD_cons_zero, List.getD_cons_succ]
set_option maxHeartbeats 8000000 in
theorem cps47 {α : Type} (eis : Bool) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) (V I : ℕ) (K : Bool → List ℕ → α) :
    Pilot.CheckP.bodyCX47 eis 0 h w cs g re im V I K =
      K (Pilot.CheckP.bodyCX47 eis 0 h w cs g re im V I (fun ok _ => ok))
        (Pilot.CheckP.bodyCX47 eis 0 h w cs g re im V I (fun _ r => r)) := by
  simp only [Pilot.CheckP.bodyCX47, Pilot.CheckP.yforms, Pilot.ChainPX.chainCX47, Pilot.ChainPX.karaX,
    Pilot.ChainPX.premul, ChainUW.natStrict_eq]
set_option maxHeartbeats 8000000 in
theorem len47 (eis : Bool) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR)
    (V I : ℕ) : (Pilot.CheckP.bodyCX47 eis 0 h w cs g re im V I (fun _ r => r)).length = 8 := by
  simp only [Pilot.CheckP.bodyCX47, Pilot.CheckP.yforms, Pilot.ChainPX.chainCX47, Pilot.ChainPX.karaX,
    Pilot.ChainPX.premul, ChainUW.natStrict_eq, List.length_cons, List.length_nil]
set_option maxHeartbeats 8000000 in
theorem mask47 {α : Type} (eis : Bool) (tau h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) (V I : ℕ) (K : Bool → List ℕ → α) :
    Pilot.CheckP.bodyCX47 eis tau h w cs g re im (V &&& cs.lm4) (I &&& cs.lm4) K =
      Pilot.CheckP.bodyCX47 eis tau h w cs g re im V I K := by
  simp only [Pilot.CheckP.bodyCX47, Pilot.ChainPX.chainCX47, ChainUW.natStrict_eq, Nat.and_assoc, Nat.and_self]
set_option maxHeartbeats 8000000 in
theorem cpsCX {α : Type} (eis : Bool) (h w m2 m3 m4 m5 m6 m7 : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR)
    (K : Pilot.ChainH.CS → List ℕ → α) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyCX eis 0 h w cs g re im (fun _ F => K cs F)) =
      K (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs))
        ([p23 eis h w m2 m3 m4 m5 m6 m7 g re im 0, p23 eis h w m2 m3 m4 m5 m6 m7 g re im 1,
          p23 eis h w m2 m3 m4 m5 m6 m7 g re im 2, p23 eis h w m2 m3 m4 m5 m6 m7 g re im 3] ++
          Pilot.CheckP.bodyCX47 eis 0 h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im
            (p23 eis h w m2 m3 m4 m5 m6 m7 g re im 0) (p23 eis h w m2 m3 m4 m5 m6 m7 g re im 1) (fun _ r => r)) := by
  simp only [p23, Pilot.ChainH.cstS, Pilot.CheckP.bodyCX, Pilot.CheckP.bodyCX23, Pilot.CheckP.bodyCX47,
    Pilot.CheckP.yforms, Pilot.ChainPX.chainCX23, Pilot.ChainPX.chainCX47, Pilot.ChainPX.karaX,
    Pilot.ChainPX.premul, ChainUW.natStrict_eq, List.getD_cons_zero, List.getD_cons_succ]
theorem box23 {v E K h w m2 m3 m4 m5 m6 m7 lb hs w' nW : ℕ} {CS : List ℕ} {eis : Bool} {g : Pilot.CheckP.CXSg}
    {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyCX23 eis 0 h w cs g re im
      (fun ok vr2 vi2 re3 im3 => Pilot.CheckP.rec23 E K cs ok
        (Pilot.CheckP.extW lb hs w' nW CS (Pilot.CheckP.bias2 cs [vr2, vi2, re3, im3])) vr2 vi2))) :
    v = Pilot.CheckP.rec23 E K (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs))
      (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs =>
        Pilot.CheckP.bodyCX23 eis 0 h w cs g re im (fun ok _ _ _ _ => ok)))
      (Pilot.CheckP.extW lb hs w' nW CS (Pilot.CheckP.bias2 (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs))
        [p23 eis h w m2 m3 m4 m5 m6 m7 g re im 0, p23 eis h w m2 m3 m4 m5 m6 m7 g re im 1,
         p23 eis h w m2 m3 m4 m5 m6 m7 g re im 2, p23 eis h w m2 m3 m4 m5 m6 m7 g re im 3]))
      (p23 eis h w m2 m3 m4 m5 m6 m7 g re im 0) (p23 eis h w m2 m3 m4 m5 m6 m7 g re im 1) := by
  rw [hv]
  exact cps23 eis h w m2 m3 m4 m5 m6 m7 g re im (fun cs ok a b c d => Pilot.CheckP.rec23 E K cs ok
    (Pilot.CheckP.extW lb hs w' nW CS (Pilot.CheckP.bias2 cs [a, b, c, d])) a b)
theorem box47 {v E h w m2 m3 m4 m5 m6 m7 lb hs w' nW V I : ℕ} {CS : List ℕ} {eis : Bool}
    {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyCX47 eis 0 h w cs g re im V I
      (fun ok r => Pilot.CheckP.withChk E ok (Pilot.CheckP.extW lb hs w' nW CS r)))) :
    v = Pilot.CheckP.withChk E
      (Pilot.CheckP.bodyCX47 eis 0 h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im V I
        (fun ok _ => ok))
      (Pilot.CheckP.extW lb hs w' nW CS
        (Pilot.CheckP.bodyCX47 eis 0 h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im V I
          (fun _ r => r))) := by
  rw [hv, cstS_cps h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyCX47 eis 0 h w cs g re im V I
      (fun ok r => Pilot.CheckP.withChk E ok (Pilot.CheckP.extW lb hs w' nW CS r)))]
  exact cps47 eis h w _ g re im V I (fun ok r => Pilot.CheckP.withChk E ok (Pilot.CheckP.extW lb hs w' nW CS r))
theorem len_b2 (cs : Pilot.ChainH.CS) (a b c d : ℕ) : (Pilot.CheckP.bias2 cs [a, b, c, d]).length = 4 := rfl
theorem evenL_getD : ∀ (r : List ℕ) (i : ℕ), (Pilot.NodesPK.evenL r).getD i 0 = r.getD (2 * i) 0
  | [], i => by simp [Pilot.NodesPK.evenL]
  | [a], 0 => rfl
  | [a], i + 1 => by
    show ([a] : List ℕ).getD (i + 1) 0 = [a].getD (2 * (i + 1)) 0
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring]
    simp
  | a :: b :: r, 0 => rfl
  | a :: b :: r, i + 1 => by
    show (a :: Pilot.NodesPK.evenL r).getD (i + 1) 0 = (a :: b :: r).getD (2 * (i + 1)) 0
    rw [show 2 * (i + 1) = (2 * i) + 1 + 1 by ring, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
    exact evenL_getD r i
theorem oddL_getD : ∀ (r : List ℕ) (i : ℕ), (Pilot.NodesPK.oddL r).getD i 0 = r.getD (2 * i + 1) 0
  | [], i => by simp [Pilot.NodesPK.oddL]
  | [a], i => by
    show ([] : List ℕ).getD i 0 = [a].getD (2 * i + 1) 0
    simp
  | a :: b :: r, 0 => rfl
  | a :: b :: r, i + 1 => by
    show (b :: Pilot.NodesPK.oddL r).getD (i + 1) 0 = (a :: b :: r).getD (2 * (i + 1) + 1) 0
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 1 + 1 by ring, List.getD_cons_succ, List.getD_cons_succ,
      List.getD_cons_succ]
    exact oddL_getD r i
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
theorem dsum_lt {c w : ℕ} (f : ℕ → ℕ) (hf : ∀ l, f l < 2^w) (hc : c ≤ 2^22) (hw1 : 23 ≤ w) (hw2 : w ≤ 30) :
    ∑ l ∈ range c, f l < 2^(3 * w) ∧ ∑ l ∈ range c, l * f l < 2^(3 * w) ∧
    ∑ l ∈ range c, f l < 2^128 ∧ ∑ l ∈ range c, l * f l < 2^128 := by
  have h0 : ∑ l ∈ range c, f l ≤ c * 2^w := PagesU1b.sum_le_mul (fun l _ => (hf l).le)
  have h1 : ∑ l ∈ range c, l * f l ≤ c * (c * 2^w) := PagesU1b.msum_le (fun l _ => (hf l).le)
  have a0 : c * 2^w ≤ 2^(22 + w) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hc
  have a1 : c * (c * 2^w) ≤ 2^(44 + w) := by
    rw [show 44 + w = 22 + (22 + w) by ring, pow_add, pow_add]
    exact Nat.mul_le_mul hc (Nat.mul_le_mul_right _ hc)
  have p0 : 2^(22 + w) < 2^(3 * w) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have p1 : 2^(44 + w) < 2^(3 * w) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have q0 : 2^(22 + w) < 2^128 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have q1 : 2^(44 + w) < 2^128 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact ⟨lt_of_le_of_lt (h0.trans a0) p0, lt_of_le_of_lt (h1.trans a1) p1, lt_of_le_of_lt (h0.trans a0) q0,
    lt_of_le_of_lt (h1.trans a1) q1⟩
theorem getD_mem' : ∀ (l : List ℕ) (i : ℕ), i < l.length → l.getD i 0 ∈ l
  | [], i, h => by simp at h
  | a :: l, 0, _ => by simp
  | a :: l, i + 1, h => by
    simp only [List.getD_cons_succ, List.length_cons] at h ⊢
    exact List.mem_cons_of_mem a (getD_mem' l i (by omega))
def dg (lb hs w X l b : ℕ) : ℕ := Nat.mod (X / 2^(lb * l + (hs + b) * w)) (2^w)
theorem dg_lt (lb hs w X l b : ℕ) : dg lb hs w X l b < 2^w := by
  unfold dg
  exact Nat.mod_lt _ (Nat.two_pow_pos w)
theorem slotD_dg (p : Pilot.NodesPK.ParamsP) (j X l b : ℕ) :
    BridgeP.slotD p j X l b = dg (p.lb.getD j 0) p.hs (p.w.getD j 0) X l b := rfl
def fl (lb hs w c X : ℕ) : List ℕ := (List.range hs).map fun b =>
  ∑ l ∈ range c, dg lb hs w X l b + ((∑ l ∈ range c, l * dg lb hs w X l b) <<< 128)
def recC (lb hs w nW C c X : ℕ) : ℕ :=
  Pilot.CheckP.recW lb hs w nW (Pilot.ones lb C * Pilot.CheckP.gmask0 hs w)
    ((Pilot.ones lb C * Pilot.CheckP.gmask0 hs w) <<< w) ((Pilot.ones lb C * Pilot.CheckP.gmask0 hs w) <<< (2 * w))
    c X
theorem and_low {y z K : ℕ} (hy : y < 2^K) : (y + (z <<< K)) &&& Pilot.lowMask K = y := by
  unfold Pilot.lowMask
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hy]
theorem and_low0 {y K : ℕ} (hy : y < 2^K) : y &&& Pilot.lowMask K = y := by
  unfold Pilot.lowMask
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]
theorem rec23_dec {v E K E2 E3 x a b : ℕ} {cs : Pilot.ChainH.CS} {ok : Bool}
    (hv : v = Pilot.CheckP.rec23 E K cs ok x a b) (hT : Pilot.CheckP.ckTop E3 v = true) (hE3 : E3 = E + 2 * K)
    (hE2 : E2 = E + K) (hx : x < 2^E) (hlm : cs.lm4 < 2^K) :
    Pilot.CheckP.fldAt E K v = a &&& cs.lm4 ∧ Pilot.CheckP.fldAt E2 K v = b &&& cs.lm4 ∧
      ∀ wd i, wd * (i + 1) ≤ E → Pilot.NodesU.fld wd i v = Pilot.NodesU.fld wd i x := by
  subst hE3 hE2
  have ha : a &&& cs.lm4 < 2^K := lt_of_le_of_lt Nat.and_le_right hlm
  have hb : b &&& cs.lm4 < 2^K := lt_of_le_of_lt Nat.and_le_right hlm
  have h1 : x + ((a &&& cs.lm4) <<< E) < 2^(E + K) := PagesU1.add_shl_lt hx ha
  have h2 : x + ((a &&& cs.lm4) <<< E) + ((b &&& cs.lm4) <<< (E + K)) < 2^(E + 2 * K) := by
    rw [show E + 2 * K = (E + K) + K by ring]
    exact PagesU1.add_shl_lt h1 hb
  unfold Pilot.CheckP.rec23 at hv
  obtain ⟨-, hv'⟩ := PagesPKRec.ckTop_withChk hT hv h2
  refine ⟨?_, ?_, ?_⟩
  · rw [hv']
    unfold Pilot.CheckP.fldAt
    have e : x + ((a &&& cs.lm4) <<< E) + ((b &&& cs.lm4) <<< (E + K)) =
        x + (((a &&& cs.lm4) + ((b &&& cs.lm4) <<< K)) <<< E) := by
      simp only [Nat.shiftLeft_eq]
      rw [pow_add]
      ring
    rw [e, PagesU1.shr_add_shl hx]
    exact and_low ha
  · rw [hv']
    unfold Pilot.CheckP.fldAt
    rw [PagesU1.shr_add_shl h1]
    exact and_low0 hb
  · intro wd i hwi
    rw [hv', PagesPKRec.fld_add_shl _ _ (le_trans hwi (Nat.le_add_right E K)), PagesPKRec.fld_add_shl _ _ hwi]
theorem hb_of {lb nW n : ℕ} {CS L : List ℕ} {Xf : ℕ → ℕ} (hCS : CS.length = n) (hL : L.length = n)
    (hX : ∀ i < n, L.getD i 0 = Xf i) (htop : ∀ i < n, Xf i < 2^(lb * (CS.getD i 0 + nW))) :
    ∀ j, j < CS.length → j < L.length → L.getD j 0 >>> (lb * CS.getD j 0) < 2^(lb * nW) := by
  intro j h1 _
  rw [hX j (by omega)]
  exact shr_lt (htop j (by omega)) rfl
theorem fieldsX {v lb hs w nW n : ℕ} {CS L : List ℕ} (Xf : ℕ → ℕ) (h3w : 3 * w ≤ 128) (hCS : CS.length = n)
    (hL : L.length = n)
    (hv : ∀ i < n, Pilot.NodesU.fld (lb * nW + 256 * hs) i v =
      Pilot.NodesU.fld (lb * nW + 256 * hs) i (Pilot.CheckP.extW lb hs w nW CS L))
    (hX : ∀ i < n, L.getD i 0 = Xf i) (htop : ∀ i < n, Xf i < 2^(lb * (CS.getD i 0 + nW))) :
    ∀ i < n, ∃ C, CS.getD i 0 ≤ C ∧
      Pilot.NodesU.fld (lb * nW + 256 * hs) i v = recC lb hs w nW C (CS.getD i 0) (Xf i) := by
  have hb := hb_of hCS hL hX htop
  intro i hi
  obtain ⟨C, hC, hf⟩ := PagesPKRec.extW_fld (hs := hs) (w := w) h3w (i := i) (by omega) (by omega) hb
  exact ⟨C, hC _ (getD_mem' CS i (by omega)),
    (hv i hi).trans (hf.trans (congrArg (recC lb hs w nW C (CS.getD i 0)) (hX i hi)))⟩
theorem fieldsC {v E lb hs w nW n : ℕ} {ok : Bool} {CS L : List ℕ} (Xf : ℕ → ℕ)
    (hv : v = Pilot.CheckP.withChk E ok (Pilot.CheckP.extW lb hs w nW CS L))
    (hT : Pilot.CheckP.ckTop E v = true) (hE : (lb * nW + 256 * hs) * n ≤ E) (h3w : 3 * w ≤ 128)
    (hCS : CS.length = n) (hL : L.length = n)
    (hX : ∀ i < n, L.getD i 0 = Xf i) (htop : ∀ i < n, Xf i < 2^(lb * (CS.getD i 0 + nW))) :
    ∀ i < n, ∃ C, CS.getD i 0 ≤ C ∧
      Pilot.NodesU.fld (lb * nW + 256 * hs) i v = recC lb hs w nW C (CS.getD i 0) (Xf i) := by
  have hb := hb_of hCS hL hX htop
  have hx : Pilot.CheckP.extW lb hs w nW CS L < 2^E := by
    refine lt_of_lt_of_le (extW_lt h3w hb) (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hCS, hL, Nat.min_self]
    exact hE
  obtain ⟨-, hv'⟩ := PagesPKRec.ckTop_withChk hT hv hx
  exact fieldsX Xf h3w hCS hL (fun i _ => congrArg _ hv') hX htop
theorem fields23 {v E K E2 E3 lb hs w nW n a b : ℕ} {cs : Pilot.ChainH.CS} {ok : Bool} {CS L : List ℕ}
    (Xf : ℕ → ℕ)
    (hv : v = Pilot.CheckP.rec23 E K cs ok (Pilot.CheckP.extW lb hs w nW CS L) a b)
    (hT : Pilot.CheckP.ckTop E3 v = true) (hE3 : E3 = E + 2 * K) (hE2 : E2 = E + K) (hlm : cs.lm4 < 2^K)
    (hE : (lb * nW + 256 * hs) * n ≤ E) (h3w : 3 * w ≤ 128) (hCS : CS.length = n) (hL : L.length = n)
    (hX : ∀ i < n, L.getD i 0 = Xf i) (htop : ∀ i < n, Xf i < 2^(lb * (CS.getD i 0 + nW))) :
    Pilot.CheckP.fldAt E K v = a &&& cs.lm4 ∧ Pilot.CheckP.fldAt E2 K v = b &&& cs.lm4 ∧
      ∀ i < n, ∃ C, CS.getD i 0 ≤ C ∧
        Pilot.NodesU.fld (lb * nW + 256 * hs) i v = recC lb hs w nW C (CS.getD i 0) (Xf i) := by
  have hb := hb_of hCS hL hX htop
  have hx : Pilot.CheckP.extW lb hs w nW CS L < 2^E := by
    refine lt_of_lt_of_le (extW_lt h3w hb) (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hCS, hL, Nat.min_self]
    exact hE
  obtain ⟨r1, r2, r3⟩ := rec23_dec hv hT hE3 hE2 hx hlm
  exact ⟨r1, r2, fieldsX Xf h3w hCS hL
    (fun i hi => r3 _ i (le_trans (Nat.mul_le_mul_left _ (by omega : i + 1 ≤ n)) hE)) hX htop⟩
theorem rec_form {lb hs w Kc nW c C X : ℕ} (hw : 0 < w) (hKc : 2 ≤ Kc) (hhs : (hs + 2) / 3 = Kc)
    (hlb : lb = 2 * (hs * w)) (hcC : c ≤ C) (hX : X < 2^(lb * (c + nW))) (hc : c ≤ 2^22) (hw1 : 23 ≤ w)
    (hw2 : w ≤ 30) :
    ∃ Wl : ℕ → ℕ, Fits lb nW Wl ∧
      (∀ l < nW, ∀ b < hs, Nat.mod (Wl l >>> (hs * w + b * w)) (2^w) = dg lb hs w X (c + l) b) ∧
      (∀ l < nW, Wl l >>> (hs * w) = packed w hs (fun b => dg lb hs w X (c + l) b)) ∧
      recC lb hs w nW C c X = packed lb nW Wl + (Pilot.NodesU.catW 256 (fl lb hs w c X) <<< (lb * nW)) := by
  have hlow : ∀ l, packed w hs (fun s => laneE w (2 * hs * (c + l) + s) X) < 2^(hs * w) := fun l => by
    rw [Nat.mul_comm hs w]
    exact packed_lt w hs _ (fun s _ => PagesU1.lane_lt w _ X)
  have hdig : ∀ l, Fits w hs (fun b => dg lb hs w X (c + l) b) := fun l b _ => dg_lt lb hs w X (c + l) b
  refine ⟨fun l => packed w hs (fun s => laneE w (2 * hs * (c + l) + s) X) +
    packed w hs (fun b => dg lb hs w X (c + l) b) * 2^(hs * w), ?_, ?_, ?_, ?_⟩
  · intro l _
    have h := PagesPKRec.lane_fits (fun s _ => PagesU1.lane_lt w (2 * hs * (c + l) + s) X) (hdig l)
    rw [← hlb] at h
    exact h
  · intro l _ b hb
    exact PagesPKWin.dig_data rfl (hlow l) (hdig l) hb
  · intro l _
    exact PagesPKRec.lane_shr (hlow l)
  · have hK1 : hs ≤ 3 * Kc := by omega
    have hK2 : 3 * Kc ≤ hs + 2 := by omega
    have hK3 : 3 * Kc + 2 ≤ 2 * hs := by omega
    exact PagesPKRec2.recW_top2 hw hK1 hK2 hK3 hlb hcC rfl hX
      (fun f hf => ⟨(dsum_lt f hf hc hw1 hw2).1, (dsum_lt f hf hc hw1 hw2).2.1⟩)
theorem recG_form {L1 L2 hs w Kc nW d c C X : ℕ} (hw : 0 < w) (hKc : 2 ≤ Kc) (hhs : (hs + 2) / 3 = Kc)
    (hlb : L1 = 2 * (hs * w)) (hL2 : hs * w ≤ L2) (h21 : L2 ≤ L1) (hnd : nW ≤ 2^d) (hcC : c ≤ C)
    (hX : X < 2^(L1 * (c + nW))) (hc : c ≤ 2^22) (hw1 : 23 ≤ w) (hw2 : w ≤ 30) :
    Pilot.NodesPK.reG L1 L2 hs w nW d (recC L1 hs w nW C c X) < 2^(L2 * nW + 256 * hs) ∧
    ∃ P : ℕ → ℕ, Fits L2 nW P ∧
      (∀ l < nW, ∀ b < hs, Nat.mod (P l >>> (0 + b * w)) (2^w) = dg L1 hs w X (c + l) b) ∧
      Pilot.NodesPK.reG L1 L2 hs w nW d (recC L1 hs w nW C c X) =
        packed L2 nW P + (Pilot.NodesU.catW 256 (fl L1 hs w c X) <<< (L2 * nW)) := by
  obtain ⟨Wl, hWf, -, hsh, hR⟩ := rec_form hw hKc hhs hlb hcC hX hc hw1 hw2
  have hPf : Fits (hs * w) nW (fun l => packed w hs (fun b => dg L1 hs w X (c + l) b)) := fun l _ => by
    rw [Nat.mul_comm hs w]
    exact packed_lt w hs _ (fun b _ => dg_lt L1 hs w X (c + l) b)
  have hP2 : Fits L2 nW (fun l => packed w hs (fun b => dg L1 hs w X (c + l) b)) := fun l hl =>
    lt_of_lt_of_le (hPf l hl) (Nat.pow_le_pow_right (by norm_num) hL2)
  have hK : 0 < hs * w := Nat.mul_pos (by omega) hw
  have hE : Pilot.NodesPK.reG L1 L2 hs w nW d (recC L1 hs w nW C c X) =
      packed L2 nW (fun l => packed w hs (fun b => dg L1 hs w X (c + l) b)) +
        (Pilot.NodesU.catW 256 (fl L1 hs w c X) <<< (L2 * nW)) := by
    rw [hR]
    exact PagesPKRec.reG_eq hK hlb hL2 h21 hnd hWf hsh hPf
  have hS : ∀ b < hs, ∑ l ∈ range c, dg L1 hs w X l b < 2^128 := fun b _ =>
    (dsum_lt (fun l => dg L1 hs w X l b) (fun l => dg_lt L1 hs w X l b) hc hw1 hw2).2.2.1
  have hM : ∀ b < hs, ∑ l ∈ range c, l * dg L1 hs w X l b < 2^128 := fun b _ =>
    (dsum_lt (fun l => dg L1 hs w X l b) (fun l => dg_lt L1 hs w X l b) hc hw1 hw2).2.2.2
  refine ⟨?_, fun l => packed w hs (fun b => dg L1 hs w X (c + l) b), hP2, ?_, hE⟩
  · rw [hE]
    exact PagesPKRec.rec_lt hP2 (PagesPKRec.folds_lt (hs := hs) _ _ hS hM)
  · intro l _ b hb
    exact PagesPKWin.dig_g (fun b' _ => dg_lt L1 hs w X (c + l) b') hb
theorem fldAt_low {E x y : ℕ} (hx : x < 2^E) : Pilot.CheckP.fldAt 0 E (x + y * 2^E) = x := by
  unfold Pilot.CheckP.fldAt Pilot.lowMask
  rw [Nat.shiftRight_zero, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hx]
theorem fldAt_low' {E x y : ℕ} (hx : x < 2^E) : Pilot.CheckP.fldAt 0 E (x + (y <<< E)) = x := by
  rw [Nat.shiftLeft_eq]
  exact fldAt_low hx
theorem recB2_dec {v E K E3 x : ℕ} {ok : Bool} {vs : List ℕ} (hv : v = Pilot.CheckP.recB2 E K ok x vs)
    (hT : Pilot.CheckP.ckTop E3 v = true) (hE3 : E3 = E + vs.length * K) (hx : x < 2^E)
    (hvs : ∀ u ∈ vs, u < 2^K) :
    ok = true ∧ Pilot.CheckP.fldAt 0 E v = x ∧
      (∀ i < vs.length, Pilot.CheckP.fldAt (E + i * K) K v = vs.getD i 0) ∧
      ∀ wd i, wd * (i + 1) ≤ E → Pilot.NodesU.fld wd i v = Pilot.NodesU.fld wd i x := by
  subst hE3
  have hc : Pilot.NodesU.catW K vs < 2^(K * vs.length) := PagesPKRec.catW_lt K vs hvs
  have h2 : x + (Pilot.NodesU.catW K vs <<< E) < 2^(E + vs.length * K) := by
    rw [Nat.mul_comm vs.length K]
    exact PagesU1.add_shl_lt hx hc
  unfold Pilot.CheckP.recB2 at hv
  obtain ⟨hok, hv'⟩ := PagesPKRec.ckTop_withChk hT hv h2
  refine ⟨hok, ?_, ?_, ?_⟩
  · rw [hv']
    exact fldAt_low' hx
  · intro i hi
    rw [hv']
    show ((x + (Pilot.NodesU.catW K vs <<< E)) >>> (E + i * K)) &&& Pilot.lowMask K = vs.getD i 0
    rw [Nat.shiftRight_add, PagesU1.shr_add_shl hx, Nat.mul_comm i K]
    exact PagesU1.fld_catW hvs hi
  · intro wd i hwi
    rw [hv', PagesPKRec.fld_add_shl _ _ hwi]
theorem laneE_fldAt {w a n j W : ℕ} (hj : j < n) :
    laneE w j (Pilot.CheckP.fldAt (w * a) (w * n) W) = laneE w (a + j) W := by
  have hl : ∀ s X, laneE w s X = HMod.hMod (X / 2^(w * s)) (2^w) := fun s X => PagesPKRec.laneE_div w s X
  have hf : Pilot.CheckP.fldAt (w * a) (w * n) W = HMod.hMod (W / 2^(w * a)) (2^(w * n)) := by
    unfold Pilot.CheckP.fldAt Pilot.lowMask
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have e1 : (2:ℕ)^(w * n) = 2^(w * j) * 2^(w * (n - j)) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hj.le]
  have e2 : (2:ℕ)^w ∣ 2^(w * (n - j)) := pow_dvd_pow 2 (Nat.le_mul_of_pos_right w (by omega))
  rw [hl, hl, hf, e1, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ e2, Nat.div_div_eq_div_mul, ← pow_add,
    Nat.mul_add]
theorem half_cover {H n0 n1 : ℕ} {P : ℕ → Prop} (hn0 : H ≤ n0) (h0 : ∀ j < n0, P j)
    (h1 : ∀ j < n1, P (H + j)) : ∀ i < H + n1, P i := by
  intro i hi
  by_cases hiH : i < H
  · exact h0 i (by omega)
  · have h := h1 (i - H) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at h
theorem split2 (D : ℕ → ℕ → ℕ) (b c m : ℕ) :
    ∑ l ∈ range (c + m), D l b = ∑ l ∈ range c, D l b + ∑ l ∈ range m, D (c + l) b ∧
    ∑ l ∈ range (c + m), l * D l b =
      ∑ l ∈ range c, l * D l b + (c * ∑ l ∈ range m, D (c + l) b + ∑ l ∈ range m, l * D (c + l) b) :=
  PagesL5.split_sums (fun l => D l b) c m
theorem foldAdd2 (D : ℕ → ℕ → ℕ) (b c m : ℕ) :
    Pilot.NodesL.foldAdd c (∑ l ∈ range c, D l b, ∑ l ∈ range c, l * D l b)
      (∑ l ∈ range m, D (c + l) b, ∑ l ∈ range m, l * D (c + l) b) =
      (∑ l ∈ range (c + m), D l b, ∑ l ∈ range (c + m), l * D l b) :=
  PagesL5.foldAdd_eq (fun l => D l b) c m
theorem foldK_gb {p : Pilot.NodesPK.PlanP} {Xs : List ℕ} {gb k b j hs : ℕ} {Wl S M dig : ℕ → ℕ}
    (hgb : 0 < gb) (hb : b < hs) (hL : 129 ≤ p.L)
    (hoff : (p.lay.getD j (0, 0)).1 + b * (p.lay.getD j (0, 0)).2 + (p.lay.getD j (0, 0)).2 ≤ p.L)
    (hgn : gb ≤ p.nW) (hW : Fits p.L p.nW Wl) (hS : ∀ b < hs, S b < 2^128) (hM : ∀ b < hs, M b < 2^128)
    (hrec : Pilot.NodesPK.recK p Xs k j = packed p.L p.nW Wl +
      (Pilot.NodesU.catW 256 ((List.range hs).map fun b => S b + (M b <<< 128)) <<< (p.L * p.nW)))
    (hd : ∀ l < gb, Nat.mod (Wl l >>> ((p.lay.getD j (0, 0)).1 + b * (p.lay.getD j (0, 0)).2))
      (2^(p.lay.getD j (0, 0)).2) = dig l)
    (h0 : ∑ l ∈ range gb, dig l < 2^128) (h1 : ∑ l ∈ range gb, l * dig l < 2^128) :
    Pilot.NodesPK.foldK p Xs gb k b j = Pilot.NodesL.foldAdd (p.cs.getD (k - 2) 0) (S b, M b)
      (∑ l ∈ range gb, dig l, ∑ l ∈ range gb, l * dig l) := by
  have hgb0 : ¬ gb = 0 := by omega
  have hL0 : 0 < p.L := by omega
  have hA : (2:ℕ)^128 ≤ 2^p.L - 1 := by
    have e1 : (2:ℕ)^129 ≤ 2^p.L := Nat.pow_le_pow_right (by norm_num) hL
    have e2 : (2:ℕ)^129 = 2 * 2^128 := by norm_num
    have e3 : 0 < (2:ℕ)^128 := Nat.two_pow_pos 128
    omega
  have hcut : Pilot.NodesU.cut p.L 0 gb (Pilot.NodesPK.recK p Xs k j) = packed p.L gb Wl := by
    rw [hrec, PagesPKWin.cut_rec (gb := 0) (nr := gb) hW (by omega)]
    all_goals simp only [Nat.zero_add]
  have hpl : Pilot.NodesPK.planeL p.L gb ((p.lay.getD j (0, 0)).1 + b * (p.lay.getD j (0, 0)).2)
      (p.lay.getD j (0, 0)).2 (packed p.L gb Wl) = packed p.L gb dig := by
    rw [PagesPKWin.planeL_packed hL0 hoff (le_refl gb) Wl dig (fun l _ => hW l (by omega)) hd]
    exact PagesPKCls.packed_pad (le_refl gb) dig
  have hfp : Pilot.NodesU.foldPair p.L (packed p.L gb dig) =
      ∑ l ∈ range gb, dig l + ((∑ l ∈ range gb, l * dig l) <<< 128) :=
    PagesU1b.foldPair_packed hL0 dig (by omega) (by omega)
  have hT : Pilot.NodesL.foldT (∑ l ∈ range gb, dig l + ((∑ l ∈ range gb, l * dig l) <<< 128)) =
      (∑ l ∈ range gb, dig l, ∑ l ∈ range gb, l * dig l) := by
    unfold Pilot.NodesL.foldT
    rw [PagesU4.pair_fld0 h0, PagesU4.pair_fld1 h0 h1]
  have hF : Pilot.NodesU.fld 256 b (Pilot.NodesPK.recK p Xs k j >>> (p.L * p.nW)) = S b + (M b <<< 128) := by
    rw [hrec, PagesU1.shr_add_shl (packed_lt _ _ _ hW)]
    exact PagesPKRec.folds_fld hb S M hS hM
  unfold Pilot.NodesPK.foldK
  simp only [ChainUW.natStrict_eq]
  rw [if_neg hgb0, hcut, hpl, hfp, hT, hF, PagesU4.pair_fld0 (hS b hb), PagesU4.pair_fld1 (hS b hb) (hM b hb)]
theorem foldK_all {p : Pilot.NodesPK.PlanP} {Xs : List ℕ} {gb k b j hs : ℕ} {Wl : ℕ → ℕ} {Dd : ℕ → ℕ → ℕ}
    (hb : b < hs) (hL : 129 ≤ p.L)
    (hoff : (p.lay.getD j (0, 0)).1 + b * (p.lay.getD j (0, 0)).2 + (p.lay.getD j (0, 0)).2 ≤ p.L)
    (hgn : gb ≤ p.nW) (hW : Fits p.L p.nW Wl)
    (hrec : Pilot.NodesPK.recK p Xs k j = packed p.L p.nW Wl +
      (Pilot.NodesU.catW 256 ((List.range hs).map fun b =>
        ∑ l ∈ range (p.cs.getD (k - 2) 0), Dd l b +
          ((∑ l ∈ range (p.cs.getD (k - 2) 0), l * Dd l b) <<< 128)) <<< (p.L * p.nW)))
    (hd : ∀ l < gb, Nat.mod (Wl l >>> ((p.lay.getD j (0, 0)).1 + b * (p.lay.getD j (0, 0)).2))
      (2^(p.lay.getD j (0, 0)).2) = Dd (p.cs.getD (k - 2) 0 + l) b)
    (h0 : ∀ b < hs, ∑ l ∈ range (p.cs.getD (k - 2) 0 + gb), Dd l b < 2^128)
    (h1 : ∀ b < hs, ∑ l ∈ range (p.cs.getD (k - 2) 0 + gb), l * Dd l b < 2^128) :
    Pilot.NodesPK.foldK p Xs gb k b j =
      (∑ l ∈ range (p.cs.getD (k - 2) 0 + gb), Dd l b,
        ∑ l ∈ range (p.cs.getD (k - 2) 0 + gb), l * Dd l b) := by
  have hS : ∀ b' < hs, ∑ l ∈ range (p.cs.getD (k - 2) 0), Dd l b' < 2^128 := fun b' hb' => by
    have e := (split2 Dd b' (p.cs.getD (k - 2) 0) gb).1
    have h := h0 b' hb'
    omega
  have hM : ∀ b' < hs, ∑ l ∈ range (p.cs.getD (k - 2) 0), l * Dd l b' < 2^128 := fun b' hb' => by
    have e := (split2 Dd b' (p.cs.getD (k - 2) 0) gb).2
    have h := h1 b' hb'
    omega
  by_cases hg : gb = 0
  · subst hg
    rw [Nat.add_zero]
    exact PagesPKWin.foldK_zero hb hW hS hM hrec
  · have w0 : ∑ l ∈ range gb, Dd (p.cs.getD (k - 2) 0 + l) b < 2^128 := by
      have e := (split2 Dd b (p.cs.getD (k - 2) 0) gb).1
      have h := h0 b hb
      omega
    have w1 : ∑ l ∈ range gb, l * Dd (p.cs.getD (k - 2) 0 + l) b < 2^128 := by
      have e := (split2 Dd b (p.cs.getD (k - 2) 0) gb).2
      have h := h1 b hb
      omega
    exact (foldK_gb (dig := fun l => Dd (p.cs.getD (k - 2) 0 + l) b) (Nat.pos_of_ne_zero hg) hb hL hoff hgn hW
      hS hM hrec hd w0 w1).trans (foldAdd2 Dd b (p.cs.getD (k - 2) 0) gb)
end CutSound.NdRecG
end
end
section
noncomputable section
namespace CutSound.NdG
open Finset CutSound.Word
structure NdCtx (q : ℕ) (p : Pilot.NodesPK.ParamsP) (t : Pilot.NodesL.Tab) (pP : Pilot.NodesPK.PlanP)
    (P : PagesQ9.Plan) (Kc KA : ℕ) : Prop where
  pq : p.q = q
  ht : p.t = t
  hN : 0 < t.N
  J0 : 0 < t.J
  hKc : 2 ≤ Kc
  hhs : (p.hs + 2) / 3 = Kc
  pS : pP.S = 96
  pL : 129 ≤ pP.L
  ph3 : 3 ≤ pP.h
  ph16 : pP.h ≤ 16
  pa0 : pP.a0 = p.a0
  pn1 : pP.n1 = p.n1
  pbs : pP.bs = p.bs
  hbc : ∀ i < 6, pP.bs.getD i 0 + pP.cs.getD i 0 = pP.Wb0
  hcs19 : ∀ i < 6, pP.cs.getD i 0 + pP.nW ≤ 2 ^ 22
  hlenK : ∀ k, 2 ≤ k → k ≤ 7 → BridgeP.lenP p k = pP.cs.getD (k - 2) 0 + pP.nW
  hW1 : p.a0 + p.n1 ≤ pP.Wb0
  hWtop : pP.Wb0 + pP.nW + 2 ^ pP.h ≤ 2 ^ 24
  hn19 : p.n1 ≤ 2 ^ 22
  hoff : ∀ j < t.J, ∀ b < p.hs,
    (pP.lay.getD j (0, 0)).1 + b * (pP.lay.getD j (0, 0)).2 + (pP.lay.getD j (0, 0)).2 ≤ pP.L
  hw : ∀ j < t.J, 23 ≤ p.w.getD j 0 ∧ p.w.getD j 0 ≤ 30
  hlbw : ∀ j < t.J, p.lb.getD j 0 = 2 * (p.hs * p.w.getD j 0)
  hbi0 : t.biasA 0 = 0
  hbi1 : ∀ j < t.J, j ≠ 0 → t.biasA j = 1
  hbw : ∀ j < t.J, t.biasA j * 2 ^ (p.w.getD j 0 - 1) = t.biasA j * pP.beta
  ress : ∀ a < q, Nat.gcd a q = 1 → ∃ x < t.nc, t.res.getD x 0 = a
  fib0 : ∀ b < p.hs, 0 < ∑ x ∈ range t.nc, (if p.slot.getD x 0 = b then t.kA 0 x else 0)
  fibj : ∀ b < p.hs, ∀ j < t.J, j ≠ 0 →
    ∑ x ∈ range t.nc, (if p.slot.getD x 0 = b then t.kA j x else 0) = 0
  kab : ∀ x < t.nc, ∀ j < t.J, -(KA : ℤ) ≤ t.kA j x ∧ t.kA j x ≤ (KA : ℤ)
  hKN : 6 * (t.J * (KA * 2 ^ 28)) ≤ t.N * 2 ^ 33
  hst : 0 < P.st
  hG : 0 < P.G
  hNG : P.N + 1 ≤ P.st * P.G
  hJ0 : P.J0 = pP.Wb0 + 4
  hPR : P.R = p.R
section Ctx
variable {q : ℕ} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR} {t : Pilot.NodesL.Tab}
  {pP : Pilot.NodesPK.PlanP} {P : PagesQ9.Plan} {Kc KA : ℕ} {d : ℕ → ℕ → ℕ → ℕ → ℤ}
theorem baseP1 (p : Pilot.NodesPK.ParamsP) : BridgeP.baseP p 1 = p.a0 := by
  unfold BridgeP.baseP
  exact if_pos rfl
theorem lenP1 (p : Pilot.NodesPK.ParamsP) : BridgeP.lenP p 1 = p.n1 := by
  unfold BridgeP.lenP
  exact if_pos rfl
theorem baseK (C : NdCtx q p t pP P Kc KA) {k : ℕ} (hk : 2 ≤ k) : BridgeP.baseP p k = pP.bs.getD (k - 2) 0 := by
  unfold BridgeP.baseP
  rw [if_neg (by omega), C.pbs]
theorem binK (C : NdCtx q p t pP P Kc KA) {k : ℕ} (hk2 : 2 ≤ k) (hk7 : k ≤ 7) :
    BridgeP.baseP p k + BridgeP.lenP p k = pP.Wb0 + pP.nW := by
  rw [baseK C hk2, C.hlenK k hk2 hk7]
  have e := C.hbc (k - 2) (by omega)
  omega
theorem slotD_lt (p : Pilot.NodesPK.ParamsP) (j X l b : ℕ) : BridgeP.slotD p j X l b < 2 ^ (p.w.getD j 0) := by
  unfold BridgeP.slotD
  exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem mem_getD : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → ∃ c < xs.length, xs.getD c 0 = x
  | [], _, h => by simp at h
  | a :: r, x, h => by
    rcases List.mem_cons.mp h with h1 | h1
    · exact ⟨0, by simp only [List.length_cons]; omega, by rw [List.getD_cons_zero, h1]⟩
    · obtain ⟨c, hc, e⟩ := mem_getD r x h1
      exact ⟨c + 1, by simp only [List.length_cons]; omega, by rw [List.getD_cons_succ]; exact e⟩
def Xo (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (j k : ℕ) : ℕ :=
  ((p.outs o).getD j []).getD (k - 1) 0
def RecP (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (pP : Pilot.NodesPK.PlanP) (Xs : List ℕ)
    (k j : ℕ) : Prop :=
  ∃ Wl : ℕ → ℕ, Fits pP.L pP.nW Wl ∧
    (∀ l < pP.nW, ∀ b < p.hs,
      Nat.mod (Wl l >>> ((pP.lay.getD j (0, 0)).1 + b * (pP.lay.getD j (0, 0)).2)) (2 ^ (pP.lay.getD j (0, 0)).2) =
      BridgeP.slotD p j (Xo p o j k) (pP.cs.getD (k - 2) 0 + l) b) ∧
    Pilot.NodesPK.recK pP Xs k j = packed pP.L pP.nW Wl +
      (Pilot.NodesU.catW 256 ((List.range p.hs).map fun b =>
        ∑ l ∈ range (pP.cs.getD (k - 2) 0), BridgeP.slotD p j (Xo p o j k) l b +
          ((∑ l ∈ range (pP.cs.getD (k - 2) 0), l * BridgeP.slotD p j (Xo p o j k) l b) <<< 128))
        <<< (pP.L * pP.nW))
theorem topK (C : NdCtx q p t pP P Kc KA) (hl : BridgeP.LanesOKP p (p.outs o) d) {j : ℕ} (hj : j < t.J)
    (k : ℕ) (hk2 : 2 ≤ k) (hk7 : k ≤ 7) :
    Xo p o j k < 2 ^ (p.lb.getD j 0 * (pP.cs.getD (k - 2) 0 + pP.nW)) := by
  have h := hl.top j (by rw [C.ht]; exact hj) k hk2 hk7
  rw [C.hlenK k hk2 hk7] at h
  exact h
theorem recP_of (C : NdCtx q p t pP P Kc KA) (hl : BridgeP.LanesOKP p (p.outs o) d) {Xs : List ℕ}
    {k j i v L w : ℕ} {CS jt kt : List ℕ} (hj : j < t.J) (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hlb : p.lb.getD j 0 = L) (hw : p.w.getD j 0 = w) (hlay : pP.lay.getD j (0, 0) = (p.hs * w, w))
    (hpL : pP.L = L)
    (hf : ∃ Cc, CS.getD i 0 ≤ Cc ∧ Pilot.NodesU.fld (L * pP.nW + 256 * p.hs) i v =
      NdRecG.recC L p.hs w pP.nW Cc (CS.getD i 0) (Xo p o (jt.getD i 0) (kt.getD i 0)))
    (hjt : jt.getD i 0 = j) (hkt : kt.getD i 0 = k) (hcs : CS.getD i 0 = pP.cs.getD (k - 2) 0)
    (hrec : Pilot.NodesPK.recK pP Xs k j = Pilot.NodesU.fld (L * pP.nW + 256 * p.hs) i v) :
    RecP p o pP Xs k j := by
  rw [hjt, hkt, hcs] at hf
  obtain ⟨Cc, hcC, hfe⟩ := hf
  have hw2 := C.hw j hj
  rw [hw] at hw2
  have hL2 : L = 2 * (p.hs * w) := by
    rw [← hlb, ← hw]
    exact C.hlbw j hj
  have htop := topK C hl hj k hk2 hk7
  rw [hlb] at htop
  have hc19 : pP.cs.getD (k - 2) 0 ≤ 2 ^ 22 := le_trans (Nat.le_add_right _ _) (C.hcs19 (k - 2) (by omega))
  obtain ⟨Wl, hWf, hWd, -, hR⟩ := NdRecG.rec_form (lb := L) (hs := p.hs) (w := w) (Kc := Kc) (nW := pP.nW)
    (by omega) C.hKc C.hhs hL2 hcC htop hc19 hw2.1 hw2.2
  have hsl : ∀ X l b, BridgeP.slotD p j X l b = NdRecG.dg L p.hs w X l b := fun X l b => by
    rw [NdRecG.slotD_dg, hlb, hw]
  unfold RecP
  rw [hpL]
  refine ⟨Wl, hWf, ?_, ?_⟩
  · intro l hl' b hb
    rw [hlay, hsl]
    exact hWd l hl' b hb
  · rw [hrec]
    simp only [hsl]
    exact hfe.trans hR
theorem recP_G (C : NdCtx q p t pP P Kc KA) (hl : BridgeP.LanesOKP p (p.outs o) d) {Xs : List ℕ}
    {k i v L1 L2 wG dd : ℕ} {CS jt kt : List ℕ} (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hlb : p.lb.getD 0 0 = L1) (hw : p.w.getD 0 0 = wG) (hlay : pP.lay.getD 0 (0, 0) = (0, wG))
    (hpL : pP.L = L2) (hL2 : p.hs * wG ≤ L2) (h21 : L2 ≤ L1) (hnd : pP.nW ≤ 2 ^ dd)
    (hf : ∃ Cc, CS.getD i 0 ≤ Cc ∧ Pilot.NodesU.fld (L1 * pP.nW + 256 * p.hs) i v =
      NdRecG.recC L1 p.hs wG pP.nW Cc (CS.getD i 0) (Xo p o (jt.getD i 0) (kt.getD i 0)))
    (hjt : jt.getD i 0 = 0) (hkt : kt.getD i 0 = k) (hcs : CS.getD i 0 = pP.cs.getD (k - 2) 0)
    (hrec : Pilot.NodesPK.recK pP Xs k 0 =
      Pilot.NodesPK.reG L1 L2 p.hs wG pP.nW dd (Pilot.NodesU.fld (L1 * pP.nW + 256 * p.hs) i v)) :
    RecP p o pP Xs k 0 := by
  rw [hjt, hkt, hcs] at hf
  obtain ⟨Cc, hcC, hfe⟩ := hf
  have hw2 := C.hw 0 C.J0
  rw [hw] at hw2
  have hL1 : L1 = 2 * (p.hs * wG) := by
    rw [← hlb, ← hw]
    exact C.hlbw 0 C.J0
  have htop := topK C hl C.J0 k hk2 hk7
  rw [hlb] at htop
  have hc19 : pP.cs.getD (k - 2) 0 ≤ 2 ^ 22 := le_trans (Nat.le_add_right _ _) (C.hcs19 (k - 2) (by omega))
  obtain ⟨-, Pw, hPf, hPd, hR⟩ := NdRecG.recG_form (L1 := L1) (L2 := L2) (hs := p.hs) (w := wG) (Kc := Kc)
    (nW := pP.nW) (d := dd) (c := pP.cs.getD (k - 2) 0) (C := Cc) (X := Xo p o 0 k)
    (by omega) C.hKc C.hhs hL1 hL2 h21 hnd hcC htop hc19 hw2.1 hw2.2
  have hsl : ∀ X l b, BridgeP.slotD p 0 X l b = NdRecG.dg L1 p.hs wG X l b := fun X l b => by
    rw [NdRecG.slotD_dg, hlb, hw]
  unfold RecP
  rw [hpL]
  refine ⟨Pw, hPf, ?_, ?_⟩
  · intro l hl' b hb
    rw [hlay, hsl]
    exact hPd l hl' b hb
  · rw [hrec, hfe]
    simp only [hsl]
    exact hR
theorem reG_lt (C : NdCtx q p t pP P Kc KA) (hl : BridgeP.LanesOKP p (p.outs o) d) {k Cc L1 L2 wG dd : ℕ}
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7) (hlb : p.lb.getD 0 0 = L1) (hw : p.w.getD 0 0 = wG) (hL2 : p.hs * wG ≤ L2)
    (h21 : L2 ≤ L1) (hnd : pP.nW ≤ 2 ^ dd) (hcC : pP.cs.getD (k - 2) 0 ≤ Cc) :
    Pilot.NodesPK.reG L1 L2 p.hs wG pP.nW dd
      (NdRecG.recC L1 p.hs wG pP.nW Cc (pP.cs.getD (k - 2) 0) (Xo p o 0 k)) < 2 ^ (L2 * pP.nW + 256 * p.hs) := by
  have hw2 := C.hw 0 C.J0
  rw [hw] at hw2
  have hL1 : L1 = 2 * (p.hs * wG) := by
    rw [← hlb, ← hw]
    exact C.hlbw 0 C.J0
  have htop := topK C hl C.J0 k hk2 hk7
  rw [hlb] at htop
  have hc19 : pP.cs.getD (k - 2) 0 ≤ 2 ^ 22 := le_trans (Nat.le_add_right _ _) (C.hcs19 (k - 2) (by omega))
  exact (NdRecG.recG_form (L1 := L1) (L2 := L2) (hs := p.hs) (w := wG) (Kc := Kc) (nW := pP.nW) (d := dd)
    (c := pP.cs.getD (k - 2) 0) (C := Cc) (X := Xo p o 0 k)
    (by omega) C.hKc C.hhs hL1 hL2 h21 hnd hcC htop hc19 hw2.1 hw2.2).1
def GX (p : Pilot.NodesPK.ParamsP) (t : Pilot.NodesL.Tab) (xs : List ℕ) (c k i : ℕ) : ℕ :=
  PagesL4.gq p.q p.R p.M (t.res.getD (xs.getD c 0) 0) k i
theorem gq_cnt (C : NdCtx q p t pP P Kc KA) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (x bb : ℕ) :
    PagesL4.gq p.q p.R p.M (t.res.getD x 0) k bb = BridgeP.cntP p k x bb := by
  unfold PagesL4.gq BridgeP.cntP
  rw [if_pos ⟨hk1, hk7⟩, C.ht]
theorem GX_cnt (C : NdCtx q p t pP P Kc KA) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (xs : List ℕ) (c bb : ℕ) :
    GX p t xs c k bb = BridgeP.cntP p k (xs.getD c 0) bb :=
  gq_cnt C hk1 hk7 (xs.getD c 0) bb
theorem g1_nonneg (C : NdCtx q p t pP P Kc KA) (hl : BridgeP.LanesOKP p (p.outs o) d) {l b : ℕ}
    (hl1 : l < p.n1) (hb : b < p.hs) : 0 ≤ d 0 1 l b := by
  have key : ∀ x ∈ range t.nc,
      (if p.slot.getD x 0 = b then
        ((t.N : ℕ) : ℤ) * (BridgeP.cntP p 1 x (BridgeP.baseP p 1 + l) : ℤ) else 0) =
      ∑ j ∈ range t.J, (if p.slot.getD x 0 = b then t.kA j x else 0) * d j 1 l b := by
    intro x hx
    by_cases hs : p.slot.getD x 0 = b
    · have h := hl.lane 1 le_rfl (by norm_num) l (by rw [lenP1]; exact hl1) x
        (by rw [C.ht]; exact mem_range.mp hx)
      rw [C.ht, hs] at h
      rw [if_pos hs, h]
      exact Finset.sum_congr rfl (fun j _ => by rw [if_pos hs])
    · rw [if_neg hs]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg hs, zero_mul]
  have hsum := Finset.sum_congr rfl key
  have hR : ∑ x ∈ range t.nc, ∑ j ∈ range t.J,
      (if p.slot.getD x 0 = b then t.kA j x else 0) * d j 1 l b =
      ∑ j ∈ range t.J, (∑ x ∈ range t.nc,
        (if p.slot.getD x 0 = b then t.kA j x else 0)) * d j 1 l b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_mul])
  have h0 : ∑ j ∈ range t.J, (∑ x ∈ range t.nc,
      (if p.slot.getD x 0 = b then t.kA j x else 0)) * d j 1 l b =
      (∑ x ∈ range t.nc, (if p.slot.getD x 0 = b then t.kA 0 x else 0)) * d 0 1 l b := by
    refine Finset.sum_eq_single 0 (fun j hj h0 => ?_) (fun h => absurd (mem_range.mpr C.J0) h)
    rw [C.fibj b hb j (mem_range.mp hj) h0, zero_mul]
  have hpos : 0 ≤ ∑ x ∈ range t.nc, (if p.slot.getD x 0 = b then
      ((t.N : ℕ) : ℤ) * (BridgeP.cntP p 1 x (BridgeP.baseP p 1 + l) : ℤ) else 0) := by
    apply Finset.sum_nonneg
    intro x _
    split_ifs
    · positivity
    · exact le_refl 0
  rw [hsum, hR, h0] at hpos
  have hf := C.fib0 b hb
  by_contra hneg
  push_neg at hneg
  have hm := mul_neg_of_pos_of_neg hf hneg
  linarith
theorem cnt_le (C : NdCtx q p t pP P Kc KA) (hl : BridgeP.LanesOKP p (p.outs o) d) {k x bb : ℕ}
    (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (hx : x < t.nc)
    (hb : bb < BridgeP.baseP p k + BridgeP.lenP p k) :
    6 * BridgeP.cntP p k x bb ≤ 2 ^ 33 := by
  by_cases hlo : bb < BridgeP.baseP p k
  · rw [hl.low k hk1 hk7 x (by rw [C.ht]; exact hx) bb hlo]
    norm_num
  · obtain ⟨L, rfl⟩ : ∃ L, bb = BridgeP.baseP p k + L := ⟨bb - BridgeP.baseP p k, by omega⟩
    have h := hl.lane k hk1 hk7 L (by omega) x (by rw [C.ht]; exact hx)
    rw [C.ht] at h
    have hterm : ∀ j ∈ range t.J, t.kA j x * d j k L (p.slot.getD x 0) ≤ (KA : ℤ) * 2 ^ 28 := by
      intro j hj
      have hj' := mem_range.mp hj
      have hd := hl.bnd j (by rw [C.ht]; exact hj') k L (p.slot.getD x 0)
      have hw := C.hw j hj'
      have hd2 : (2:ℤ) ^ (p.w.getD j 0 - 2) ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) (by omega)
      have ha : |t.kA j x| ≤ (KA : ℤ) := abs_le.mpr (C.kab x hx j hj')
      calc t.kA j x * d j k L (p.slot.getD x 0)
          ≤ |t.kA j x * d j k L (p.slot.getD x 0)| := le_abs_self _
        _ = |t.kA j x| * |d j k L (p.slot.getD x 0)| := abs_mul _ _
        _ ≤ (KA : ℤ) * 2 ^ 28 := mul_le_mul ha (hd.le.trans hd2) (abs_nonneg _) (by positivity)
    have hs : ∑ j ∈ range t.J, t.kA j x * d j k L (p.slot.getD x 0) ≤ ∑ j ∈ range t.J, (KA : ℤ) * 2 ^ 28 :=
      Finset.sum_le_sum hterm
    have hc : ∑ j ∈ range t.J, (KA : ℤ) * 2 ^ 28 = (t.J : ℤ) * ((KA : ℤ) * 2 ^ 28) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ((t.N : ℕ) : ℤ) * (BridgeP.cntP p k x (BridgeP.baseP p k + L) : ℤ) ≤
        (t.J : ℤ) * ((KA : ℤ) * 2 ^ 28) := by
      rw [h]
      exact hs.trans (le_of_eq hc)
    have h3 : t.N * BridgeP.cntP p k x (BridgeP.baseP p k + L) ≤ t.J * (KA * 2 ^ 28) := by
      exact_mod_cast h2
    have h4 : t.N * (6 * BridgeP.cntP p k x (BridgeP.baseP p k + L)) ≤ t.N * 2 ^ 33 := by
      calc t.N * (6 * BridgeP.cntP p k x (BridgeP.baseP p k + L))
          = 6 * (t.N * BridgeP.cntP p k x (BridgeP.baseP p k + L)) := by ring
        _ ≤ 6 * (t.J * (KA * 2 ^ 28)) := Nat.mul_le_mul_left 6 h3
        _ ≤ t.N * 2 ^ 33 := C.hKN
    exact le_of_mul_le_mul_left h4 C.hN
theorem gq_le (C : NdCtx q p t pP P Kc KA) (hl : BridgeP.LanesOKP p (p.outs o) d) {x k bb : ℕ}
    (hx : x < t.nc) (hbb : bb < pP.Wb0 + pP.nW) :
    6 * PagesL4.gq p.q p.R p.M (t.res.getD x 0) k bb ≤ 2 ^ 33 := by
  by_cases hk : 1 ≤ k ∧ k ≤ 7
  · rw [gq_cnt C hk.1 hk.2 x bb]
    by_cases hk1 : k = 1
    · subst hk1
      by_cases hh : p.a0 + p.n1 ≤ bb
      · rw [hl.high1 x (by rw [C.ht]; exact hx) bb hh]
        norm_num
      · exact cnt_le C hl le_rfl (by norm_num) hx (by rw [baseP1, lenP1]; omega)
    · have hk2 : 2 ≤ k := by omega
      exact cnt_le C hl hk.1 hk.2 hx (lt_of_lt_of_eq hbb (binK C hk2 hk.2).symm)
  · unfold PagesL4.gq
    rw [if_neg hk]
    norm_num
theorem GX_le (C : NdCtx q p t pP P Kc KA) (hl : BridgeP.LanesOKP p (p.outs o) d) {xs : List ℕ}
    {c k bb : ℕ} (hx : xs.getD c 0 < t.nc) (hbb : bb < pP.Wb0 + pP.nW) : 6 * GX p t xs c k bb ≤ 2 ^ 33 :=
  gq_le C hl hx hbb
theorem bias_rng {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hx : |x| < 2 ^ (w - 2)) {bias : ℕ}
    (hb : bias = 1 ∨ (bias = 0 ∧ 0 ≤ x)) :
    0 ≤ x + ((bias * 2 ^ (w - 1) : ℕ) : ℤ) ∧ x + ((bias * 2 ^ (w - 1) : ℕ) : ℤ) < 2 ^ w := by
  obtain ⟨W, rfl⟩ : ∃ W, w = W + 2 := ⟨w - 2, by omega⟩
  have e0 : W + 2 - 2 = W := by omega
  have e1 : W + 2 - 1 = W + 1 := by omega
  rw [e0] at hx
  rw [e1]
  have hp : (0:ℤ) < 2 ^ W := by positivity
  have p1 : (2:ℤ) ^ (W + 1) = 2 * 2 ^ W := by ring
  have p2 : (2:ℤ) ^ (W + 2) = 4 * 2 ^ W := by ring
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  rcases hb with rfl | ⟨rfl, h0⟩
  · push_cast
    constructor <;> linarith [p1, p2]
  · push_cast
    constructor <;> linarith [p1, p2]
theorem bias_lt {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hx : |x| < 2 ^ (w - 2)) {bias : ℕ} (hb : bias ≤ 1) :
    (x + ((bias * 2 ^ (w - 1) : ℕ) : ℤ)).toNat < 2 ^ w := by
  have hu : x + ((bias * 2 ^ (w - 1) : ℕ) : ℤ) < 2 ^ w := by
    obtain ⟨W, rfl⟩ : ∃ W, w = W + 2 := ⟨w - 2, by omega⟩
    have e0 : W + 2 - 2 = W := by omega
    have e1 : W + 2 - 1 = W + 1 := by omega
    rw [e0] at hx
    rw [e1]
    have hp : (0:ℤ) < 2 ^ W := by positivity
    have p1 : (2:ℤ) ^ (W + 1) = 2 * 2 ^ W := by ring
    have p2 : (2:ℤ) ^ (W + 2) = 4 * 2 ^ W := by ring
    obtain ⟨h1, h2⟩ := abs_lt.mp hx
    have hbn : bias * 2 ^ (W + 1) ≤ 2 ^ (W + 1) := by
      calc bias * 2 ^ (W + 1) ≤ 1 * 2 ^ (W + 1) := Nat.mul_le_mul_right _ hb
        _ = 2 ^ (W + 1) := one_mul _
    have hbz : ((bias * 2 ^ (W + 1) : ℕ) : ℤ) ≤ (2:ℤ) ^ (W + 1) := by exact_mod_cast hbn
    linarith [p1, p2]
  have hu' : x + ((bias * 2 ^ (w - 1) : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast hu
  have hQ : 0 < (2:ℕ) ^ w := Nat.two_pow_pos w
  generalize x + ((bias * 2 ^ (w - 1) : ℕ) : ℤ) = y at hu' ⊢
  generalize (2:ℕ) ^ w = Q at hu' hQ ⊢
  omega
def Dg (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (t : Pilot.NodesL.Tab)
    (d : ℕ → ℕ → ℕ → ℕ → ℤ) (b k j L : ℕ) : ℕ :=
  if k = 1 then (d j 1 L b + ((t.biasA j * 2 ^ (p.w.getD j 0 - 1) : ℕ) : ℤ)).toNat
  else BridgeP.slotD p j (Xo p o j k) L b
theorem Dg_one (b j L : ℕ) :
    Dg p o t d b 1 j L = (d j 1 L b + ((t.biasA j * 2 ^ (p.w.getD j 0 - 1) : ℕ) : ℤ)).toNat := by
  unfold Dg
  exact if_pos rfl
theorem Dg_k (b : ℕ) {k : ℕ} (hk : 2 ≤ k) (j L : ℕ) :
    Dg p o t d b k j L = BridgeP.slotD p j (Xo p o j k) L b := by
  unfold Dg
  exact if_neg (by omega)
theorem dig1_ok (C : NdCtx q p t pP P Kc KA) (hl : BridgeP.LanesOKP p (p.outs o) d) {j L b : ℕ}
    (hj : j < t.J) (hL : L < p.n1) (hb : b < p.hs) :
    0 ≤ d j 1 L b + ((t.biasA j * 2 ^ (p.w.getD j 0 - 1) : ℕ) : ℤ) ∧
      d j 1 L b + ((t.biasA j * 2 ^ (p.w.getD j 0 - 1) : ℕ) : ℤ) < 2 ^ (p.w.getD j 0) := by
  have hd := hl.bnd j (by rw [C.ht]; exact hj) 1 L b
  have hw := C.hw j hj
  refine bias_rng (by omega) hd ?_
  by_cases h0 : j = 0
  · subst h0
    exact Or.inr ⟨C.hbi0, g1_nonneg C hl hL hb⟩
  · exact Or.inl (C.hbi1 j hj h0)
theorem dig1_lt (C : NdCtx q p t pP P Kc KA) (hl : BridgeP.LanesOKP p (p.outs o) d) {j : ℕ}
    (hj : j < t.J) (L b : ℕ) :
    (d j 1 L b + ((t.biasA j * 2 ^ (p.w.getD j 0 - 1) : ℕ) : ℤ)).toNat < 2 ^ (p.w.getD j 0) := by
  have hd := hl.bnd j (by rw [C.ht]; exact hj) 1 L b
  have hw := C.hw j hj
  refine bias_lt (by omega) hd ?_
  by_cases h0 : j = 0
  · subst h0
    have e := C.hbi0
    omega
  · have e := C.hbi1 j hj h0
    omega
theorem Dg_cast (C : NdCtx q p t pP P Kc KA) (hl : BridgeP.LanesOKP p (p.outs o) d) {k j L b : ℕ}
    (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (hj : j < t.J) (hL : L < BridgeP.lenP p k) (hb : b < p.hs) :
    (Dg p o t d b k j L : ℤ) = d j k L b + ((t.biasA j * pP.beta : ℕ) : ℤ) := by
  by_cases hk : k = 1
  · subst hk
    rw [Dg_one, ← C.hbw j hj]
    have hL' : L < p.n1 := by rw [lenP1] at hL; exact hL
    exact Int.toNat_of_nonneg (dig1_ok C hl hj hL' hb).1
  · rw [Dg_k b (by omega : 2 ≤ k)]
    have h := hl.dig j (by rw [C.ht]; exact hj) k (by omega) hk7 L hL b hb
    rw [C.ht] at h
    rw [← C.hbw j hj]
    push_cast
    unfold Xo
    exact h
theorem laneB (C : NdCtx q p t pP P Kc KA) (hl : BridgeP.LanesOKP p (p.outs o) d) {k x b L bin : ℕ}
    (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (hx : x < t.nc) (hs : p.slot.getD x 0 = b) (hb : b < p.hs)
    (hL : L < BridgeP.lenP p k) (hbin : BridgeP.baseP p k + L = bin) :
    ((t.N * PagesL4.gq p.q p.R p.M (t.res.getD x 0) k bin : ℕ) : ℤ) =
      ∑ j ∈ range t.J, t.kA j x * ((Dg p o t d b k j L : ℤ) - ((t.biasA j * pP.beta : ℕ) : ℤ)) := by
  subst hbin
  have h := hl.lane k hk1 hk7 L hL x (by rw [C.ht]; exact hx)
  rw [← gq_cnt C hk1 hk7 x, hs, C.ht] at h
  exact PagesPKCls.lane_D h (fun j hj => Dg_cast C hl hk1 hk7 hj hL hb)
abbrev REC1 (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (t : Pilot.NodesL.Tab)
    (pP : Pilot.NodesPK.PlanP) (R1s : List ℕ) (j : ℕ) : Prop :=
  Pilot.NodesU.fld (256 * pP.hs) (pP.src1.getD j (0, 0)).2 (R1s.getD (pP.src1.getD j (0, 0)).1 0) =
    Pilot.NodesPK.rec1 (p.lb.getD j 0) p.hs (p.w.getD j 0) p.n1 (t.biasA j) (p.pos1.getD j true)
      (((p.outs o).getD j []).getD 0 0)
theorem winG (C : NdCtx q p t pP P Kc KA) {Xs : List ℕ} {k j gb nr b : ℕ} (hR : RecP p o pP Xs k j)
    (hk2 : 2 ≤ k) (hj : j < t.J) (hb : b < p.hs) (hgn : gb + nr ≤ pP.nW) (hnr : nr ≤ 2 ^ pP.h) :
    Pilot.NodesPK.winP pP Xs gb nr k j b =
      packed pP.L (2 ^ pP.h) (fun l => if l < nr then Dg p o t d b k j (pP.cs.getD (k - 2) 0 + gb + l) else 0) := by
  obtain ⟨Wl, hWf, hdig, hrecK⟩ := hR
  have hL0 : 0 < pP.L := by have e := C.pL; omega
  refine PagesPKWin.winP_eq hL0 (C.hoff j hj b hb) hgn hnr hrecK hWf ?_
  intro l hl'
  rw [hdig (gb + l) (by omega) b hb, Dg_k b hk2,
    show pP.cs.getD (k - 2) 0 + gb + l = pP.cs.getD (k - 2) 0 + (gb + l) from Nat.add_assoc _ _ _]
set_option maxHeartbeats 1000000 in
theorem foldKG (C : NdCtx q p t pP P Kc KA) {Xs : List ℕ} {k j gb b : ℕ} (hR : RecP p o pP Xs k j)
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7) (hj : j < t.J) (hb : b < p.hs) (hgb : gb ≤ pP.nW) :
    Pilot.NodesPK.foldK pP Xs gb k b j =
      (∑ L ∈ range (pP.cs.getD (k - 2) 0 + gb), Dg p o t d b k j L,
        ∑ L ∈ range (pP.cs.getD (k - 2) 0 + gb), L * Dg p o t d b k j L) := by
  obtain ⟨Wl, hWf, hdig, hrecK⟩ := hR
  have hw := C.hw j hj
  have hc : pP.cs.getD (k - 2) 0 + gb ≤ 2 ^ 22 :=
    le_trans (Nat.add_le_add_left hgb _) (C.hcs19 (k - 2) (by omega))
  have e := NdRecG.foldK_all (hs := p.hs)
    (Dd := fun l b' => BridgeP.slotD p j (Xo p o j k) l b')
    hb C.pL (C.hoff j hj b hb) hgb hWf hrecK (fun l hl' => hdig l (by omega) b hb)
    (fun b' _ => (NdRecG.dsum_lt (fun l => BridgeP.slotD p j (Xo p o j k) l b')
      (fun l => slotD_lt p j _ l b') hc (by omega) hw.2).2.2.1)
    (fun b' _ => (NdRecG.dsum_lt (fun l => BridgeP.slotD p j (Xo p o j k) l b')
      (fun l => slotD_lt p j _ l b') hc (by omega) hw.2).2.2.2)
  rw [e]
  simp only [Dg_k (p := p) (o := o) (t := t) (d := d) b hk2]
set_option maxHeartbeats 1000000 in
theorem fold1G (C : NdCtx q p t pP P Kc KA) (hl : BridgeP.LanesOKP p (p.outs o) d) {R1s : List ℕ} {j b : ℕ}
    (hr1 : REC1 p o t pP R1s j) (hj : j < t.J) (hb : b < p.hs) :
    Pilot.NodesPK.fold1 pP R1s b j =
      (∑ L ∈ range p.n1, Dg p o t d b 1 j L, ∑ L ∈ range p.n1, L * Dg p o t d b 1 j L) := by
  have hA := hl.one j (by rw [C.ht]; exact hj)
  unfold BridgeP.vOne at hA
  have hw := C.hw j hj
  have hsm := fun b' : ℕ => NdRecG.dsum_lt (c := p.n1)
    (fun l => (d j 1 l b' + ((t.biasA j * 2 ^ (p.w.getD j 0 - 1) : ℕ) : ℤ)).toNat)
    (fun l => dig1_lt C hl hj l b') C.hn19 (by omega) hw.2
  have hr := PagesPKRec2.rec1_eq2 (lb := p.lb.getD j 0) (hs := p.hs) (w := p.w.getD j 0) (Kc := Kc) (n1 := p.n1)
    (bias := t.biasA j) (pos := p.pos1.getD j true)
    (A := ((p.outs o).getD j []).getD 0 0) (f := d j 1)
    (by omega) C.hKc C.hhs (C.hlbw j hj) (fun l hl' b' hb' => dig1_ok C hl hj hl' hb') hA
    (fun b' _ => (hsm b').1) (fun b' _ => (hsm b').2.1)
  have e := PagesPKWin.fold1_eq (p := pP) (R1s := R1s) (hs := p.hs) hb (fun b' _ => (hsm b').2.2.1)
    (fun b' _ => (hsm b').2.2.2) (Eq.trans hr1 hr)
  rw [e]
  simp only [Dg_one (p := p) (o := o) (t := t) (d := d)]
set_option maxHeartbeats 1000000 in
theorem clsG (C : NdCtx q p t pP P Kc KA) (hl : BridgeP.LanesOKP p (p.outs o) d) {Xs : List ℕ}
    {k gb nr b : ℕ} {xs : List ℕ} (hrec : ∀ j < t.J, RecP p o pP Xs k j) (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hb : b < p.hs) (hsl : ∀ c < xs.length, xs.getD c 0 < t.nc ∧ p.slot.getD (xs.getD c 0) 0 = b)
    (hgn : gb + nr ≤ pP.nW) (hnr : nr ≤ 2 ^ pP.h) :
    Pilot.NodesPK.clsWP pP t Xs gb nr k b xs =
      PagesPKChk.winK pP.L (2 ^ pP.h) xs.length (PagesPKChk.phiT (GX p t xs) nr (pP.Wb0 + gb)) k := by
  have hwin : ∀ j < t.J, Pilot.NodesPK.winP pP Xs gb nr k j b =
      packed pP.L (2 ^ pP.h)
        (fun l => if l < nr then Dg p o t d b k j (pP.cs.getD (k - 2) 0 + gb + l) else 0) :=
    fun j hj => winG C (hrec j hj) hk2 hj hb hgn hnr
  have hlane : ∀ c < xs.length, ∀ l < nr,
      ((t.N * GX p t xs c k (pP.Wb0 + gb + l) : ℕ) : ℤ) =
      ∑ j ∈ range t.J, t.kA j (xs.getD c 0) *
        ((Dg p o t d b k j (pP.cs.getD (k - 2) 0 + gb + l) : ℤ) - ((t.biasA j * pP.beta : ℕ) : ℤ)) := by
    intro c hc l hl'
    obtain ⟨hx, hs⟩ := hsl c hc
    have hb2 := C.hbc (k - 2) (by omega)
    exact laneB C hl (by omega) hk7 hx hs hb
      (by rw [C.hlenK k hk2 hk7]; omega)
      (by rw [baseK C hk2]; omega)
  have hL0 : 0 < pP.L := by have e := C.pL; omega
  rw [PagesPKCls.clsWP_sub (D := fun j l => Dg p o t d b k j (pP.cs.getD (k - 2) 0 + gb + l))
    (g := fun c l => GX p t xs c k (pP.Wb0 + gb + l)) C.hN hL0 hnr hwin hlane, C.pS]
  rfl
theorem cls_list {pP : Pilot.NodesPK.PlanP} {t : Pilot.NodesL.Tab} {Xs : List ℕ} {gb nr b : ℕ} {xs : List ℕ}
    {V : ℕ → ℕ} (e : ∀ k, 2 ≤ k → k ≤ 7 → Pilot.NodesPK.clsWP pP t Xs gb nr k b xs = V k) :
    (List.range 6).map (fun i => Pilot.NodesPK.clsWP pP t Xs gb nr (i + 2) b xs) =
      [V 2, V 3, V 4, V 5, V 6, V 7] := by
  show [Pilot.NodesPK.clsWP pP t Xs gb nr 2 b xs, Pilot.NodesPK.clsWP pP t Xs gb nr 3 b xs,
    Pilot.NodesPK.clsWP pP t Xs gb nr 4 b xs, Pilot.NodesPK.clsWP pP t Xs gb nr 5 b xs,
    Pilot.NodesPK.clsWP pP t Xs gb nr 6 b xs, Pilot.NodesPK.clsWP pP t Xs gb nr 7 b xs] = _
  rw [e 2 (by norm_num) (by norm_num), e 3 (by norm_num) (by norm_num), e 4 (by norm_num) (by norm_num),
    e 5 (by norm_num) (by norm_num), e 6 (by norm_num) (by norm_num), e 7 (by norm_num) (by norm_num)]
set_option maxHeartbeats 1000000 in
theorem stG (C : NdCtx q p t pP P Kc KA) {Xs R1s : List ℕ}
    (hrec : ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < t.J, RecP p o pP Xs k j) (hrec1 : ∀ j < t.J, REC1 p o t pP R1s j)
    (hl : BridgeP.LanesOKP p (p.outs o) d) {gb b c : ℕ} {xs : List ℕ} (hb : b < p.hs)
    (hx : xs.getD c 0 < t.nc ∧ p.slot.getD (xs.getD c 0) 0 = b) (hgb : gb ≤ pP.nW) :
    PagesU5.StOK (PagesPKCls.gS (GX p t xs c)) (Pilot.NodesPK.stP pP t Xs R1s gb b (xs.getD c 0))
      (pP.Wb0 + gb) := by
  obtain ⟨hxn, hsx⟩ := hx
  have hW1 : pP.a0 + pP.n1 ≤ pP.Wb0 + gb := by
    rw [C.pa0, C.pn1]
    have e := C.hW1
    omega
  have hWk : ∀ k, 2 ≤ k → k ≤ 7 → pP.bs.getD (k - 2) 0 + (pP.cs.getD (k - 2) 0 + gb) = pP.Wb0 + gb := by
    intro k h2 h7
    have e := C.hbc (k - 2) (by omega)
    omega
  have hl1 : ∀ L < pP.n1, ((t.N * GX p t xs c 1 (pP.a0 + L) : ℕ) : ℤ) =
      ∑ j ∈ range t.J, t.kA j (xs.getD c 0) *
        ((Dg p o t d b 1 j L : ℤ) - ((t.biasA j * pP.beta : ℕ) : ℤ)) := by
    intro L hL
    rw [C.pn1] at hL
    rw [C.pa0]
    exact laneB C hl le_rfl (by norm_num) hxn hsx hb (by rw [lenP1]; exact hL) (by rw [baseP1])
  have hlk : ∀ k, 2 ≤ k → k ≤ 7 → ∀ L < pP.cs.getD (k - 2) 0 + gb,
      ((t.N * GX p t xs c k (pP.bs.getD (k - 2) 0 + L) : ℕ) : ℤ) =
      ∑ j ∈ range t.J, t.kA j (xs.getD c 0) *
        ((Dg p o t d b k j L : ℤ) - ((t.biasA j * pP.beta : ℕ) : ℤ)) := by
    intro k h2 h7 L hL
    exact laneB C hl (by omega) h7 hxn hsx hb (by rw [C.hlenK k h2 h7]; omega) (by rw [baseK C h2])
  have hf1 : ∀ j < t.J, Pilot.NodesPK.fold1 pP R1s b j =
      (∑ L ∈ range pP.n1, Dg p o t d b 1 j L, ∑ L ∈ range pP.n1, L * Dg p o t d b 1 j L) := by
    intro j hj
    rw [C.pn1]
    exact fold1G C hl (hrec1 j hj) hj hb
  have hfk : ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < t.J, Pilot.NodesPK.foldK pP Xs gb k b j =
      (∑ L ∈ range (pP.cs.getD (k - 2) 0 + gb), Dg p o t d b k j L,
        ∑ L ∈ range (pP.cs.getD (k - 2) 0 + gb), L * Dg p o t d b k j L) := by
    intro k h2 h7 j hj
    exact foldKG C (hrec k h2 h7 j hj) h2 h7 hj hb hgb
  have hz1 : ∀ bb < pP.a0, GX p t xs c 1 bb = 0 := by
    intro bb hbb
    rw [C.pa0] at hbb
    rw [GX_cnt C le_rfl (by norm_num)]
    exact hl.low 1 le_rfl (by norm_num) _ (by rw [C.ht]; exact hxn) bb (by rw [baseP1]; exact hbb)
  have hzk : ∀ k, 2 ≤ k → k ≤ 7 → ∀ bb < pP.bs.getD (k - 2) 0, GX p t xs c k bb = 0 := by
    intro k h2 h7 bb hbb
    rw [GX_cnt C (by omega) h7]
    exact hl.low k (by omega) h7 _ (by rw [C.ht]; exact hxn) bb (by rw [baseK C h2]; exact hbb)
  have hh1 : ∀ bb, pP.a0 + pP.n1 ≤ bb → GX p t xs c 1 bb = 0 := by
    intro bb hbb
    rw [C.pa0, C.pn1] at hbb
    rw [GX_cnt C le_rfl (by norm_num)]
    exact hl.high1 _ (by rw [C.ht]; exact hxn) bb hbb
  have hWn : pP.Wb0 + gb ≤ 2 ^ 24 :=
    le_trans (Nat.add_le_add_left hgb _) (le_trans (Nat.le_add_right _ _) C.hWtop)
  have hA : ∀ k, 1 ≤ k → k ≤ 7 → PagesU5.A0 (PagesPKCls.gS (GX p t xs c)) k 0 (pP.Wb0 + gb) < 2 ^ 128 ∧
      PagesU5.A1 (PagesPKCls.gS (GX p t xs c)) k 0 (pP.Wb0 + gb) < 2 ^ 128 := by
    intro k _ _
    exact PagesL4.A_lt hWn (fun bb hbb => by
      rw [PagesPKCls.gS_zero]
      exact GX_le C hl hxn (by omega))
  exact PagesPKCls.stP_ok_of (G := GX p t xs c) (D := Dg p o t d b) C.hN hW1 hWk hl1 hlk hf1 hfk hz1 hzk hh1 hA
set_option maxHeartbeats 1000000 in
theorem wordG (C : NdCtx q p t pP P Kc KA) {Xs R1s : List ℕ}
    (hrec : ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < t.J, RecP p o pP Xs k j) (hrec1 : ∀ j < t.J, REC1 p o t pP R1s j)
    (hl : BridgeP.LanesOKP p (p.outs o) d) {gb nn nr b : ℕ} {xs : List ℕ} {tlW thW : ℕ} (hb : b < p.hs)
    (hsl : ∀ c < xs.length, xs.getD c 0 < t.nc ∧ p.slot.getD (xs.getD c 0) 0 = b)
    (hc : Pilot.NodesPK.chkWordP pP t Xs R1s gb nn nr b xs tlW thW = true) :
    ∀ c < xs.length, ∀ j < nn,
      (laneE 96 j tlW : ℤ) - 2 ^ 89 ≤ (Split.shortF (fun k i => (GX p t xs c k i : ℤ)) (pP.Wb0 + gb + 4 + j)).lo ∧
      (Split.shortF (fun k i => (GX p t xs c k i : ℤ)) (pP.Wb0 + gb + 4 + j)).hi ≤ (laneE 96 j thW : ℤ) - 2 ^ 89 := by
  have hc' := hc
  unfold Pilot.NodesPK.chkWordP at hc'
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.one_shiftLeft] at hc'
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hgn⟩, hnr⟩, -⟩, -⟩ := hc'
  have hgn' : gb ≤ pP.nW := by omega
  have hWb : pP.Wb0 + gb + 2 ^ pP.h ≤ 2 ^ 24 :=
    le_trans (Nat.add_le_add_right (Nat.add_le_add_left hgn' _) _) C.hWtop
  have hSt : ∀ c < xs.length, PagesU5.StOK (PagesPKCls.gS (GX p t xs c))
      (Pilot.NodesPK.stP pP t Xs R1s gb b (xs.getD c 0)) (pP.Wb0 + gb) :=
    fun c hc => stG C hrec hrec1 hl hb (hsl c hc) hgn'
  have hW := cls_list (pP := pP) (t := t) (Xs := Xs) (gb := gb) (nr := nr) (b := b) (xs := xs)
    (V := PagesPKChk.winK pP.L (2 ^ pP.h) xs.length (PagesPKChk.phiT (GX p t xs) nr (pP.Wb0 + gb)))
    (fun k h2 h7 => clsG C hl (hrec k h2 h7) h2 h7 hb hsl hgn hnr)
  have h1 : ∀ c < xs.length, ∀ l < nr, GX p t xs c 1 (pP.Wb0 + gb + l) = 0 := by
    intro c hc l _
    rw [GX_cnt C le_rfl (by norm_num)]
    have e := C.hW1
    exact hl.high1 _ (by rw [C.ht]; exact (hsl c hc).1) _ (by omega)
  have hD : ∀ c < xs.length, ∀ k l, l < nr → 6 * GX p t xs c k (pP.Wb0 + gb + l) ≤ 2 ^ 33 := by
    intro c hc k l hl'
    exact GX_le C hl (hsl c hc).1 (by omega)
  have h96 : 96 ≤ pP.L := by have e := C.pL; omega
  exact PagesPKChk.chkWordP_sound (G := GX p t xs) C.pS h96 C.ph3 C.ph16 hWb hSt hW h1 hD hc
end Ctx
structure ChkW where
  g : ℕ
  gb : ℕ
  nn : ℕ
  nr : ℕ
  b : ℕ
  xs : List ℕ
def ChkTrue (pP : Pilot.NodesPK.PlanP) (t : Pilot.NodesL.Tab) (Xs R1s : List ℕ) (P : PagesQ9.Plan)
    (tlWf thWf : ℕ → ℕ) (w : ChkW) : Prop :=
  ∃ A B : ℕ, A = 96 * (w.gb - PagesQ9.gBase P w.g) ∧ B = 96 * w.nn ∧
    Pilot.NodesPK.chkWordP pP t Xs R1s w.gb w.nn w.nr w.b w.xs (Pilot.CheckP.fldAt A B (tlWf w.g))
      (Pilot.CheckP.fldAt A B (thWf w.g)) = true
theorem chk_of {pP : Pilot.NodesPK.PlanP} {t : Pilot.NodesL.Tab} {Xs R1s : List ℕ} {P : PagesQ9.Plan}
    {tlWf thWf : ℕ → ℕ} {g gb nn nr b A B : ℕ} {xs : List ℕ} (hA : A = 96 * (gb - PagesQ9.gBase P g))
    (hB : B = 96 * nn)
    (h : Pilot.NodesPK.chkWordP pP t Xs R1s gb nn nr b xs (Pilot.CheckP.fldAt A B (tlWf g))
      (Pilot.CheckP.fldAt A B (thWf g)) = true) :
    ChkTrue pP t Xs R1s P tlWf thWf ⟨g, gb, nn, nr, b, xs⟩ :=
  ⟨A, B, hA, hB, h⟩
structure NdFacts (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (t : Pilot.NodesL.Tab)
    (pP : Pilot.NodesPK.PlanP) (Xs R1s : List ℕ) (P : PagesQ9.Plan) (tlWf thWf : ℕ → ℕ) (ws : List ChkW)
    (h' : ℕ) (S : ℕ → ℕ) : Prop where
  recs : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ, BridgeP.LanesOKP p (p.outs o) d →
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < t.J, RecP p o pP Xs k j
  rec1s : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ, BridgeP.LanesOKP p (p.outs o) d → ∀ j < t.J, REC1 p o t pP R1s j
  chks : ∀ w ∈ ws, ChkTrue pP t Xs R1s P tlWf thWf w
  slots : ∀ w ∈ ws, w.b < p.hs ∧ ∀ c < w.xs.length, w.xs.getD c 0 < t.nc ∧ p.slot.getD (w.xs.getD c 0) 0 = w.b
  cover : ∀ x < t.nc, ∀ g < P.G, ∀ s < S g, ∃ w ∈ ws, x ∈ w.xs ∧ w.g = g ∧ w.gb = P.st * g + h' * s ∧
    w.nn = min h' (min (P.st * (g + 1)) (P.N + 1) - (P.st * g + h' * s))
  hS : ∀ g < P.G, min (P.st * (g + 1)) (P.N + 1) ≤ P.st * g + h' * S g
  hh : 0 < h'
abbrev NodeOK (q : ℕ) (P : PagesQ9.Plan) (M : ℕ) (tlWf thWf : ℕ → ℕ) (r ν g : ℕ) : Prop :=
  PagesQ9.lane96 (tlWf g) (ν - PagesQ9.gBase P g) ≤ (Node.shortBox q P.R M r (PagesQ9.J P ν)).lo ∧
    (Node.shortBox q P.R M r (PagesQ9.J P ν)).hi ≤ PagesQ9.lane96 (thWf g) (ν - PagesQ9.gBase P g)
section Node
variable {q : ℕ} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR} {t : Pilot.NodesL.Tab}
  {pP : Pilot.NodesPK.PlanP} {P : PagesQ9.Plan} {Kc KA : ℕ} {d : ℕ → ℕ → ℕ → ℕ → ℤ}
  {Xs R1s : List ℕ} {tlWf thWf : ℕ → ℕ} {ws : List ChkW} {h' : ℕ} {S : ℕ → ℕ}
theorem gBase_le (C : NdCtx q p t pP P Kc KA) {g : ℕ} (hg : g < P.G) : PagesQ9.gBase P g ≤ P.st * g := by
  unfold PagesQ9.gBase
  split_ifs with h
  · exact le_refl _
  · have hg1 : g + 1 = P.G := by omega
    have e : P.st * P.G = P.st * g + P.st := by
      rw [← hg1]
      exact Nat.mul_succ _ _
    have e2 := C.hNG
    omega
theorem grp_rng (C : NdCtx q p t pP P Kc KA) {ν : ℕ} (hν : ν ≤ P.N) :
    P.st * PagesQ9.gOf P ν ≤ ν ∧ ν < min (P.st * (PagesQ9.gOf P ν + 1)) (P.N + 1) ∧ PagesQ9.gOf P ν < P.G := by
  have hst := C.hst
  have hG := C.hG
  have hNG := C.hNG
  have hdm := Nat.div_add_mod ν P.st
  have hmod := Nat.mod_lt ν hst
  unfold PagesQ9.gOf
  rcases le_total (ν / P.st) (P.G - 1) with hc | hc
  · rw [min_eq_left hc]
    have hs1 : P.st * (ν / P.st + 1) = P.st * (ν / P.st) + P.st := Nat.mul_succ _ _
    rw [hs1]
    refine ⟨by omega, by omega, by omega⟩
  · rw [min_eq_right hc]
    have hs1 : P.st * (P.G - 1 + 1) = P.st * P.G := by
      congr 1
      omega
    have hmul : P.st * (P.G - 1) ≤ P.st * (ν / P.st) := Nat.mul_le_mul_left _ hc
    rw [hs1]
    refine ⟨by omega, by omega, by omega⟩
theorem nodeW (C : NdCtx q p t pP P Kc KA) (F : NdFacts p o t pP Xs R1s P tlWf thWf ws h' S)
    (hl : BridgeP.LanesOKP p (p.outs o) d) {w : ChkW} (hw : w ∈ ws) (hgb : PagesQ9.gBase P w.g ≤ w.gb)
    {x : ℕ} (hx : x ∈ w.xs) :
    ∀ j < w.nn, NodeOK q P p.M tlWf thWf (t.res.getD x 0) (w.gb + j) w.g := by
  obtain ⟨c, hc, hcx⟩ := mem_getD _ _ hx
  obtain ⟨A, B, hA, hB, hok⟩ := F.chks w hw
  obtain ⟨hb, hsl⟩ := F.slots w hw
  have hs := wordG C (F.recs d hl) (F.rec1s d hl) hl hb hsl hok c hc
  intro j hj
  obtain ⟨h1, h2⟩ := hs j hj
  subst hA hB
  rw [NdRecG.laneE_fldAt hj] at h1
  rw [NdRecG.laneE_fldAt hj] at h2
  have e : w.gb - PagesQ9.gBase P w.g + j = w.gb + j - PagesQ9.gBase P w.g := by omega
  rw [e] at h1 h2
  unfold GX at h1 h2
  rw [hcx] at h1 h2
  rw [(PagesL4.shortF_gq p.q p.R p.M _ _).1] at h1
  rw [(PagesL4.shortF_gq p.q p.R p.M _ _).2] at h2
  rw [C.pq, ← C.hPR] at h1 h2
  have eJ : pP.Wb0 + w.gb + 4 + j = PagesQ9.J P (w.gb + j) := by
    unfold PagesQ9.J
    rw [C.hJ0]
    omega
  rw [eJ] at h1 h2
  exact ⟨h1, h2⟩
theorem node_cover (C : NdCtx q p t pP P Kc KA) (F : NdFacts p o t pP Xs R1s P tlWf thWf ws h' S)
    (hl : BridgeP.LanesOKP p (p.outs o) d) {x : ℕ} (hx : x < t.nc) {ν : ℕ} (hν : ν ≤ P.N) :
    NodeOK q P p.M tlWf thWf (t.res.getD x 0) ν (PagesQ9.gOf P ν) := by
  obtain ⟨hlo, hhi, hg⟩ := grp_rng C hν
  generalize PagesQ9.gOf P ν = g at hlo hhi hg ⊢
  have hh := F.hh
  have hsS : (ν - P.st * g) / h' < S g := by
    by_contra hcon
    push_neg at hcon
    have m1 : h' * S g ≤ h' * ((ν - P.st * g) / h') := Nat.mul_le_mul_left _ hcon
    have m2 : h' * ((ν - P.st * g) / h') ≤ ν - P.st * g := Nat.mul_div_le _ _
    have m3 := F.hS g hg
    omega
  have d1 := Nat.div_add_mod (ν - P.st * g) h'
  have d2 := Nat.mod_lt (ν - P.st * g) hh
  obtain ⟨w, hw, hxw, hwg, hwgb, hwnn⟩ := F.cover x hx g hg _ hsS
  have hgb : PagesQ9.gBase P w.g ≤ w.gb := by
    rw [hwg, hwgb]
    exact le_trans (gBase_le C hg) (Nat.le_add_right _ _)
  have hj : ν - w.gb < w.nn := by
    rw [hwnn, hwgb]
    omega
  have H := nodeW C F hl hw hgb hxw (ν - w.gb) hj
  have e2 : w.gb + (ν - w.gb) = ν := by
    rw [hwgb]
    omega
  rw [e2, hwg] at H
  exact H
theorem o3 (C : NdCtx q p t pP P Kc KA) (F : NdFacts p o t pP Xs R1s P tlWf thWf ws h' S)
    (hl : BridgeP.LanesOKP p (p.outs o) d) : PagesIfaceQ.O3box q P p.M tlWf thWf := by
  intro a ha hc i hi
  obtain ⟨x, hx, hxa⟩ := C.ress a ha hc
  have H0 := node_cover C F hl hx (ν := i) (by omega)
  have H1 := node_cover C F hl hx (ν := i + 1) (by omega)
  rw [hxa] at H0 H1
  obtain ⟨H0l, -⟩ := H0
  obtain ⟨-, H1h⟩ := H1
  unfold PagesQ9.tlOf PagesQ9.thOf
  exact ⟨H0l, H1h⟩
theorem nodeSound_of (C : NdCtx q p t pP P Kc KA) (F : NdFacts p o t pP Xs R1s P tlWf thWf ws h' S) {D : ℕ}
    (o1 : PagesQ9.O1 P) (o2 : PagesIfaceQ.O2q q P D tlWf thWf) : BridgeP.NodeSoundP p o D := by
  intro _ d hl
  have h := PagesIfaceQ.cellsOK_planQ q P p.M D tlWf thWf o1 o2 (o3 C F hl)
  rw [C.hPR, ← C.pq] at h
  exact h
end Node
end CutSound.NdG
end
end
section
namespace CutSound.LinQG75
def kd : List ℕ := [0, 1, 2, 0, 1, 2, 0, 0]
def gs : List ℕ := [1, 3]
def pa : List ℕ := [22, 0, 1, 0, 2, 12, 18, 1, 4, 29, 35, 24, 7, 36, 2, 25, 28, 8, 19, 8, 31, 20, 26, 9, 14, 37, 3, 32, 34, 4, 10, 33, 38, 16, 17, 16, 39, 28, 34, 17]
def pg : List ℕ := [1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1]
def dp : List ℕ := [3, 0, 1, 0, 2, 3, 6, 1, 3, 4, 9, 4, 2, 7, 2, 9, 7, 4, 5, 4, 10, 11, 2, 5, 3, 8, 1, 8, 6, 3, 10, 9, 7, 8, 5, 8, 6, 7, 6, 5]
def dvd : 75 ∣ LogShort.wheel := LogShort.modulus_dvd_wheel (by decide)
def res : ClassQ.resB Pilot.LinT.t75 75 = true := by decide +kernel
def gen : MulGen.genB Pilot.LinT.t75 75 5 kd gs pa pg dp = true := by decide +kernel
def mul : ClassQ.mulB Pilot.LinT.t75 75 5 kd = true := MulGen.mulB_of_gen res gen
def kds : ClassQ.kdB kd Pilot.LinT.t75.J = true := by decide +kernel
def chk : DomQ.chB Pilot.LinT.t75 kd = true := by decide +kernel
end CutSound.LinQG75
end
section
namespace CutSound.LinQG77
def kd : List ℕ := [0, 3, 2, 3, 2, 0, 3, 2, 3, 2, 0, 0]
def gs : List ℕ := [1, 2]
def pa : List ℕ := [20, 0, 0, 1, 41, 1, 3, 2, 22, 3, 23, 35, 6, 43, 5, 25, 44, 38, 6, 39, 46, 7, 47, 11, 27, 12, 28, 9, 29, 49, 10, 30, 50, 46, 11, 17, 51, 12, 19, 49, 33, 53, 14, 15, 34, 54, 23, 35, 55, 25, 56, 37, 57, 17, 58, 18, 38, 59, 19, 39]
def pg : List ℕ := [1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def dp : List ℕ := [15, 0, 0, 1, 12, 1, 2, 1, 13, 2, 13, 11, 3, 7, 2, 5, 14, 9, 3, 7, 14, 2, 12, 12, 4, 4, 8, 3, 7, 6, 14, 15, 11, 14, 12, 10, 6, 4, 8, 6, 15, 11, 3, 6, 13, 10, 13, 11, 5, 5, 10, 5, 9, 10, 9, 4, 9, 8, 8, 7]
def dvd : 77 ∣ LogShort.wheel := LogShort.modulus_dvd_wheel (by decide)
def res : ClassQ.resB Pilot.LinT.t77 77 = true := by decide +kernel
def gen : MulGen.genB Pilot.LinT.t77 77 5 kd gs pa pg dp = true := by decide +kernel
def mul : ClassQ.mulB Pilot.LinT.t77 77 5 kd = true := MulGen.mulB_of_gen res gen
def kds : ClassQ.kdB kd Pilot.LinT.t77.J = true := by decide +kernel
def chk : DomQ.chB Pilot.LinT.t77 kd = true := by decide +kernel
end CutSound.LinQG77
end
section
namespace CutSound.LinQG87
def kd : List ℕ := [0, 1, 2, 0, 1, 2, 0, 0]
def gs : List ℕ := [1, 3]
def pa : List ℕ := [22, 0, 1, 0, 30, 2, 1, 23, 13, 4, 5, 46, 36, 2, 47, 14, 3, 25, 9, 26, 10, 37, 4, 49, 16, 5, 40, 17, 38, 28, 42, 39, 6, 51, 18, 7, 18, 40, 30, 52, 20, 8, 49, 19, 9, 31, 20, 42, 32, 52, 43, 10, 26, 21, 11, 33]
def pg : List ℕ := [1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1]
def dp : List ℕ := [13, 0, 1, 0, 11, 2, 1, 10, 3, 12, 3, 6, 15, 2, 11, 12, 1, 4, 13, 7, 4, 7, 12, 9, 2, 3, 6, 5, 12, 13, 10, 9, 2, 5, 14, 11, 14, 6, 11, 8, 5, 4, 9, 8, 13, 10, 5, 10, 3, 8, 9, 4, 7, 8, 7, 6]
def dvd : 87 ∣ LogShort.wheel := LogShort.modulus_dvd_wheel (by decide)
def res : ClassQ.resB Pilot.LinT.t87 87 = true := by decide +kernel
def gen : MulGen.genB Pilot.LinT.t87 87 7 kd gs pa pg dp = true := by decide +kernel
def mul : ClassQ.mulB Pilot.LinT.t87 87 7 kd = true := MulGen.mulB_of_gen res gen
def kds : ClassQ.kdB kd Pilot.LinT.t87.J = true := by decide +kernel
def chk : DomQ.chB Pilot.LinT.t87 kd = true := by decide +kernel
end CutSound.LinQG87
end
