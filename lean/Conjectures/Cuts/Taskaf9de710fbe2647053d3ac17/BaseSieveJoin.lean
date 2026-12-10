import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried10
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.BaseSieveA
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.BaseSieveB
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.BaseSieveC
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.BaseSieveD
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.BaseSieveE
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.BaseSieveF

noncomputable section

namespace BaseSieve64
open Finset B6f45 B6f45.Words B6f45.Edges B6f45.Tiles B6f45.TilesChecked B6f45.IntegerBin B6f45.LogShort B6f45.AtomTuples B6f45.BinTransfer B6f45.CoarseShort B6f45.Center B6f45.ShiftPack B6f45.WheelSheets B6f45.FoldCore B6f45.EdgeTable B6f45.BaseSieve
open ScanData64

noncomputable def grp4_0 : ℕ → T6
  | 0 => ck_0.val | 1 => ck_1.val | 2 => ck_2.val | _ => ck_3.val
theorem grp4_0_eq : ∀ r < 4, grp4_0 r = ZS6 (0 + r)
  | 0, _ => by rw [show 0+0 = 0 from rfl]; exact ck_0.property
  | 1, _ => by rw [show 0+1 = 1 from rfl]; exact ck_1.property
  | 2, _ => by rw [show 0+2 = 2 from rfl]; exact ck_2.property
  | 3, _ => by rw [show 0+3 = 3 from rfl]; exact ck_3.property
  | _+4, h => absurd h (by omega)
noncomputable def grp4_1 : ℕ → T6
  | 0 => ck_4.val | 1 => ck_5.val | 2 => ck_6.val | _ => ck_7.val
theorem grp4_1_eq : ∀ r < 4, grp4_1 r = ZS6 (4 + r)
  | 0, _ => by rw [show 4+0 = 4 from rfl]; exact ck_4.property
  | 1, _ => by rw [show 4+1 = 5 from rfl]; exact ck_5.property
  | 2, _ => by rw [show 4+2 = 6 from rfl]; exact ck_6.property
  | 3, _ => by rw [show 4+3 = 7 from rfl]; exact ck_7.property
  | _+4, h => absurd h (by omega)
noncomputable def grp4_2 : ℕ → T6
  | 0 => ck_8.val | 1 => ck_9.val | 2 => ck_10.val | _ => ck_11.val
theorem grp4_2_eq : ∀ r < 4, grp4_2 r = ZS6 (8 + r)
  | 0, _ => by rw [show 8+0 = 8 from rfl]; exact ck_8.property
  | 1, _ => by rw [show 8+1 = 9 from rfl]; exact ck_9.property
  | 2, _ => by rw [show 8+2 = 10 from rfl]; exact ck_10.property
  | 3, _ => by rw [show 8+3 = 11 from rfl]; exact ck_11.property
  | _+4, h => absurd h (by omega)
noncomputable def grp4_3 : ℕ → T6
  | 0 => ck_12.val | 1 => ck_13.val | 2 => ck_14.val | _ => ck_15.val
theorem grp4_3_eq : ∀ r < 4, grp4_3 r = ZS6 (12 + r)
  | 0, _ => by rw [show 12+0 = 12 from rfl]; exact ck_12.property
  | 1, _ => by rw [show 12+1 = 13 from rfl]; exact ck_13.property
  | 2, _ => by rw [show 12+2 = 14 from rfl]; exact ck_14.property
  | 3, _ => by rw [show 12+3 = 15 from rfl]; exact ck_15.property
  | _+4, h => absurd h (by omega)
noncomputable def grp4_4 : ℕ → T6
  | 0 => ck_16.val | 1 => ck_17.val | 2 => ck_18.val | _ => ck_19.val
theorem grp4_4_eq : ∀ r < 4, grp4_4 r = ZS6 (16 + r)
  | 0, _ => by rw [show 16+0 = 16 from rfl]; exact ck_16.property
  | 1, _ => by rw [show 16+1 = 17 from rfl]; exact ck_17.property
  | 2, _ => by rw [show 16+2 = 18 from rfl]; exact ck_18.property
  | 3, _ => by rw [show 16+3 = 19 from rfl]; exact ck_19.property
  | _+4, h => absurd h (by omega)
noncomputable def grp4_5 : ℕ → T6
  | 0 => ck_20.val | 1 => ck_21.val | 2 => ck_22.val | _ => ck_23.val
theorem grp4_5_eq : ∀ r < 4, grp4_5 r = ZS6 (20 + r)
  | 0, _ => by rw [show 20+0 = 20 from rfl]; exact ck_20.property
  | 1, _ => by rw [show 20+1 = 21 from rfl]; exact ck_21.property
  | 2, _ => by rw [show 20+2 = 22 from rfl]; exact ck_22.property
  | 3, _ => by rw [show 20+3 = 23 from rfl]; exact ck_23.property
  | _+4, h => absurd h (by omega)
noncomputable def grp4_6 : ℕ → T6
  | 0 => ck_24.val | 1 => ck_25.val | 2 => ck_26.val | _ => ck_27.val
theorem grp4_6_eq : ∀ r < 4, grp4_6 r = ZS6 (24 + r)
  | 0, _ => by rw [show 24+0 = 24 from rfl]; exact ck_24.property
  | 1, _ => by rw [show 24+1 = 25 from rfl]; exact ck_25.property
  | 2, _ => by rw [show 24+2 = 26 from rfl]; exact ck_26.property
  | 3, _ => by rw [show 24+3 = 27 from rfl]; exact ck_27.property
  | _+4, h => absurd h (by omega)
noncomputable def grp4_7 : ℕ → T6
  | 0 => ck_28.val | 1 => ck_29.val | 2 => ck_30.val | _ => ck_31.val
theorem grp4_7_eq : ∀ r < 4, grp4_7 r = ZS6 (28 + r)
  | 0, _ => by rw [show 28+0 = 28 from rfl]; exact ck_28.property
  | 1, _ => by rw [show 28+1 = 29 from rfl]; exact ck_29.property
  | 2, _ => by rw [show 28+2 = 30 from rfl]; exact ck_30.property
  | 3, _ => by rw [show 28+3 = 31 from rfl]; exact ck_31.property
  | _+4, h => absurd h (by omega)
noncomputable def grp4_8 : ℕ → T6
  | 0 => ck_32.val | 1 => ck_33.val | 2 => ck_34.val | _ => ck_35.val
theorem grp4_8_eq : ∀ r < 4, grp4_8 r = ZS6 (32 + r)
  | 0, _ => by rw [show 32+0 = 32 from rfl]; exact ck_32.property
  | 1, _ => by rw [show 32+1 = 33 from rfl]; exact ck_33.property
  | 2, _ => by rw [show 32+2 = 34 from rfl]; exact ck_34.property
  | 3, _ => by rw [show 32+3 = 35 from rfl]; exact ck_35.property
  | _+4, h => absurd h (by omega)
noncomputable def grp4_9 : ℕ → T6
  | 0 => ck_36.val | 1 => ck_37.val | 2 => ck_38.val | _ => ck_39.val
theorem grp4_9_eq : ∀ r < 4, grp4_9 r = ZS6 (36 + r)
  | 0, _ => by rw [show 36+0 = 36 from rfl]; exact ck_36.property
  | 1, _ => by rw [show 36+1 = 37 from rfl]; exact ck_37.property
  | 2, _ => by rw [show 36+2 = 38 from rfl]; exact ck_38.property
  | 3, _ => by rw [show 36+3 = 39 from rfl]; exact ck_39.property
  | _+4, h => absurd h (by omega)
noncomputable def grp4_10 : ℕ → T6
  | 0 => ck_40.val | 1 => ck_41.val | 2 => ck_42.val | _ => ck_43.val
theorem grp4_10_eq : ∀ r < 4, grp4_10 r = ZS6 (40 + r)
  | 0, _ => by rw [show 40+0 = 40 from rfl]; exact ck_40.property
  | 1, _ => by rw [show 40+1 = 41 from rfl]; exact ck_41.property
  | 2, _ => by rw [show 40+2 = 42 from rfl]; exact ck_42.property
  | 3, _ => by rw [show 40+3 = 43 from rfl]; exact ck_43.property
  | _+4, h => absurd h (by omega)
noncomputable def grp4_11 : ℕ → T6
  | 0 => ck_44.val | 1 => ck_45.val | 2 => ck_46.val | _ => ck_47.val
theorem grp4_11_eq : ∀ r < 4, grp4_11 r = ZS6 (44 + r)
  | 0, _ => by rw [show 44+0 = 44 from rfl]; exact ck_44.property
  | 1, _ => by rw [show 44+1 = 45 from rfl]; exact ck_45.property
  | 2, _ => by rw [show 44+2 = 46 from rfl]; exact ck_46.property
  | 3, _ => by rw [show 44+3 = 47 from rfl]; exact ck_47.property
  | _+4, h => absurd h (by omega)
noncomputable def grp4_12 : ℕ → T6
  | 0 => ck_48.val | 1 => ck_49.val | 2 => ck_50.val | _ => ck_51.val
theorem grp4_12_eq : ∀ r < 4, grp4_12 r = ZS6 (48 + r)
  | 0, _ => by rw [show 48+0 = 48 from rfl]; exact ck_48.property
  | 1, _ => by rw [show 48+1 = 49 from rfl]; exact ck_49.property
  | 2, _ => by rw [show 48+2 = 50 from rfl]; exact ck_50.property
  | 3, _ => by rw [show 48+3 = 51 from rfl]; exact ck_51.property
  | _+4, h => absurd h (by omega)
noncomputable def grp4_13 : ℕ → T6
  | 0 => ck_52.val | 1 => ck_53.val | 2 => ck_54.val | _ => ck_55.val
theorem grp4_13_eq : ∀ r < 4, grp4_13 r = ZS6 (52 + r)
  | 0, _ => by rw [show 52+0 = 52 from rfl]; exact ck_52.property
  | 1, _ => by rw [show 52+1 = 53 from rfl]; exact ck_53.property
  | 2, _ => by rw [show 52+2 = 54 from rfl]; exact ck_54.property
  | 3, _ => by rw [show 52+3 = 55 from rfl]; exact ck_55.property
  | _+4, h => absurd h (by omega)
noncomputable def grp4_14 : ℕ → T6
  | 0 => ck_56.val | 1 => ck_57.val | 2 => ck_58.val | _ => ck_59.val
theorem grp4_14_eq : ∀ r < 4, grp4_14 r = ZS6 (56 + r)
  | 0, _ => by rw [show 56+0 = 56 from rfl]; exact ck_56.property
  | 1, _ => by rw [show 56+1 = 57 from rfl]; exact ck_57.property
  | 2, _ => by rw [show 56+2 = 58 from rfl]; exact ck_58.property
  | 3, _ => by rw [show 56+3 = 59 from rfl]; exact ck_59.property
  | _+4, h => absurd h (by omega)
noncomputable def grp4_15 : ℕ → T6
  | 0 => ck_60.val | 1 => ck_61.val | 2 => ck_62.val | _ => ck_63.val
theorem grp4_15_eq : ∀ r < 4, grp4_15 r = ZS6 (60 + r)
  | 0, _ => by rw [show 60+0 = 60 from rfl]; exact ck_60.property
  | 1, _ => by rw [show 60+1 = 61 from rfl]; exact ck_61.property
  | 2, _ => by rw [show 60+2 = 62 from rfl]; exact ck_62.property
  | 3, _ => by rw [show 60+3 = 63 from rfl]; exact ck_63.property
  | _+4, h => absurd h (by omega)
noncomputable def grp16_0 (k : ℕ) : T6 := match Nat.div k 4 with
  | 0 => grp4_0 (Nat.mod k 4) | 1 => grp4_1 (Nat.mod k 4) | 2 => grp4_2 (Nat.mod k 4) | _ => grp4_3 (Nat.mod k 4)
theorem grp16_0_eq (k : ℕ) (hk : k < 16) : grp16_0 k = ZS6 (0 + k) := by
  unfold grp16_0; rw [KH, Kc]; have hr := Nat.mod_lt k (by decide : 0 < 4); have hdm := (Nat.div_add_mod k 4).symm
  rcases h : k/4 with _ | _ | _ | _ | n
  · change grp4_0 (k % 4) = _; rw [grp4_0_eq (k % 4) hr, show 0 + k % 4 = 0 + k by omega]
  · change grp4_1 (k % 4) = _; rw [grp4_1_eq (k % 4) hr, show 4 + k % 4 = 0 + k by omega]
  · change grp4_2 (k % 4) = _; rw [grp4_2_eq (k % 4) hr, show 8 + k % 4 = 0 + k by omega]
  · change grp4_3 (k % 4) = _; rw [grp4_3_eq (k % 4) hr, show 12 + k % 4 = 0 + k by omega]
  · omega
noncomputable def grp16_1 (k : ℕ) : T6 := match Nat.div k 4 with
  | 0 => grp4_4 (Nat.mod k 4) | 1 => grp4_5 (Nat.mod k 4) | 2 => grp4_6 (Nat.mod k 4) | _ => grp4_7 (Nat.mod k 4)
theorem grp16_1_eq (k : ℕ) (hk : k < 16) : grp16_1 k = ZS6 (16 + k) := by
  unfold grp16_1; rw [KH, Kc]; have hr := Nat.mod_lt k (by decide : 0 < 4); have hdm := (Nat.div_add_mod k 4).symm
  rcases h : k/4 with _ | _ | _ | _ | n
  · change grp4_4 (k % 4) = _; rw [grp4_4_eq (k % 4) hr, show 16 + k % 4 = 16 + k by omega]
  · change grp4_5 (k % 4) = _; rw [grp4_5_eq (k % 4) hr, show 20 + k % 4 = 16 + k by omega]
  · change grp4_6 (k % 4) = _; rw [grp4_6_eq (k % 4) hr, show 24 + k % 4 = 16 + k by omega]
  · change grp4_7 (k % 4) = _; rw [grp4_7_eq (k % 4) hr, show 28 + k % 4 = 16 + k by omega]
  · omega
noncomputable def grp16_2 (k : ℕ) : T6 := match Nat.div k 4 with
  | 0 => grp4_8 (Nat.mod k 4) | 1 => grp4_9 (Nat.mod k 4) | 2 => grp4_10 (Nat.mod k 4) | _ => grp4_11 (Nat.mod k 4)
theorem grp16_2_eq (k : ℕ) (hk : k < 16) : grp16_2 k = ZS6 (32 + k) := by
  unfold grp16_2; rw [KH, Kc]; have hr := Nat.mod_lt k (by decide : 0 < 4); have hdm := (Nat.div_add_mod k 4).symm
  rcases h : k/4 with _ | _ | _ | _ | n
  · change grp4_8 (k % 4) = _; rw [grp4_8_eq (k % 4) hr, show 32 + k % 4 = 32 + k by omega]
  · change grp4_9 (k % 4) = _; rw [grp4_9_eq (k % 4) hr, show 36 + k % 4 = 32 + k by omega]
  · change grp4_10 (k % 4) = _; rw [grp4_10_eq (k % 4) hr, show 40 + k % 4 = 32 + k by omega]
  · change grp4_11 (k % 4) = _; rw [grp4_11_eq (k % 4) hr, show 44 + k % 4 = 32 + k by omega]
  · omega
noncomputable def grp16_3 (k : ℕ) : T6 := match Nat.div k 4 with
  | 0 => grp4_12 (Nat.mod k 4) | 1 => grp4_13 (Nat.mod k 4) | 2 => grp4_14 (Nat.mod k 4) | _ => grp4_15 (Nat.mod k 4)
theorem grp16_3_eq (k : ℕ) (hk : k < 16) : grp16_3 k = ZS6 (48 + k) := by
  unfold grp16_3; rw [KH, Kc]; have hr := Nat.mod_lt k (by decide : 0 < 4); have hdm := (Nat.div_add_mod k 4).symm
  rcases h : k/4 with _ | _ | _ | _ | n
  · change grp4_12 (k % 4) = _; rw [grp4_12_eq (k % 4) hr, show 48 + k % 4 = 48 + k by omega]
  · change grp4_13 (k % 4) = _; rw [grp4_13_eq (k % 4) hr, show 52 + k % 4 = 48 + k by omega]
  · change grp4_14 (k % 4) = _; rw [grp4_14_eq (k % 4) hr, show 56 + k % 4 = 48 + k by omega]
  · change grp4_15 (k % 4) = _; rw [grp4_15_eq (k % 4) hr, show 60 + k % 4 = 48 + k by omega]
  · omega
noncomputable def KS64 (k : ℕ) : T6 := match Nat.div k 16 with
  | 0 => grp16_0 (Nat.mod k 16) | 1 => grp16_1 (Nat.mod k 16) | 2 => grp16_2 (Nat.mod k 16) | _ => grp16_3 (Nat.mod k 16)

theorem KS64_eq (k : ℕ) (hk : k < 64) : KS64 k = ZS6 k := by
  unfold KS64; rw [KH, Kc]; have hr := Nat.mod_lt k (by decide : 0 < 16); have hdm := (Nat.div_add_mod k 16).symm
  rcases h : k/16 with _ | _ | _ | _ | n
  · change grp16_0 (k % 16) = _; rw [grp16_0_eq (k % 16) hr, show 0 + k % 16 = k by omega]
  · change grp16_1 (k % 16) = _; rw [grp16_1_eq (k % 16) hr, show 16 + k % 16 = k by omega]
  · change grp16_2 (k % 16) = _; rw [grp16_2_eq (k % 16) hr, show 32 + k % 16 = k by omega]
  · change grp16_3 (k % 16) = _; rw [grp16_3_eq (k % 16) hr, show 48 + k % 16 = k by omega]
  · omega

noncomputable def j2_6 (sh a b:ℕ) : ℕ := Nat.add a (Nat.shiftLeft b sh)
noncomputable def zaO6 : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, _, f, base => f base
  | d+1, sh, f, base => j2_6 (Nat.shiftLeft sh d) (zaO6 d sh f base) (zaO6 d sh f (Nat.add base (Nat.shiftLeft 1 d)))
noncomputable def Uk6 (sh:ℕ) (f:ℕ → ℕ) : ℕ := zaO6 6 sh f 0
theorem zqG6 (N1 N2:ℕ) (g:ℕ → ℕ) :
    j2_6 (8*N1) (word (2^8) N1 g) (word (2^8) N2 (fun i => g (N1+i))) = word (2^8) (N1+N2) g := by
  unfold j2_6; rw [Zg, ZP, Nat.shiftLeft_eq, pow_mul, Words.split (2^8) N1 N2, Nat.mul_comm _ ((2^8)^N1)]
theorem zqH6 (d N:ℕ) (g f:ℕ → ℕ) :
    ∀ base, (∀ k, base ≤ k → k < base+2^d → f k = word (2^8) N (fun i => g (N*k+i))) →
    zaO6 d (8*N) f base = word (2^8) (2^d*N) (fun i => g (N*base+i)) := by
  induction d with
  | zero => intro base hf; simpa [zaO6] using hf base (by omega) (by omega)
  | succ d ih =>
    intro base hf
    have hL := ih base (fun k h1 h2 => hf k h1 (by rw [pow_succ']; omega))
    have hR := ih (base+2^d) (fun k h1 h2 => hf k (by omega) (by rw [pow_succ']; omega))
    unfold zaO6; rw [Zg, ZP, ZP, Nat.one_shiftLeft, Nat.shiftLeft_eq, hL, hR]
    have hfn : (fun i => g (N*(base+2^d)+i)) = (fun i => g (N*base+(2^d*N+i))) := funext fun i => congrArg g (by ring)
    rw [show 8*N*2^d = 8*(2^d*N) by ring, hfn, zqG6 (2^d*N) (2^d*N) (fun i => g (N*base+i)), show 2^d*N+2^d*N = 2^(d+1)*N by rw [pow_succ']; ring]
theorem zdH6 (N:ℕ) (g f:ℕ → ℕ) (hf : ∀ k < 64, f k = word (2^8) N (fun i => g (N*k+i))) :
    Uk6 (8*N) f = word (2^8) (64*N) g := by
  simpa only [Uk6, Nat.mul_zero, Nat.zero_add, show (2:ℕ)^6 = 64 by decide] using zqH6 6 N g f 0 (fun k _ hk => hf k (by omega))

noncomputable def zqR6 : zk → zk | .node l _ => l | _ => .leaf 0
noncomputable def zsV6 : zk → zk | .node _ r => r | _ => .leaf 0
noncomputable def zww6 : zk → ℕ | .leaf v => v | _ => 0
noncomputable def I2_6 (sh:ℕ) : List Bool → (ℕ → zk) → ℕ
  | [], f => Uk6 sh fun k => zww6 (f k)
  | false :: rest, f => I2_6 sh rest (fun k => zqR6 (f k))
  | true :: rest, f => I2_6 sh rest (fun k => zsV6 (f k))
theorem bz6 (p : List Bool) : VH p (.leaf 0) = 0 := by cases p with | nil => rfl | cons b t => cases b <;> rfl
theorem zoU6 (sh:ℕ) (p:List Bool) (f:ℕ → zk) : I2_6 sh p f = Uk6 sh (fun k => VH p (f k)) := by
  induction p generalizing f with
  | nil => rw [I2_6]; apply congrArg (Uk6 sh); funext k; cases f k <;> rfl
  | cons b p ih => cases b <;> rw [I2_6, ih] <;> apply congrArg (Uk6 sh) <;> funext k <;> cases f k <;> first | rfl | exact bz6 p

def scaleOfNew (q:ℕ) : ℕ := match q with
  | 68 => 2
  | 69 => 2
  | 71 => 4
  | 72 => 1
  | 73 => 4
  | 75 => 2
  | 76 => 2
  | 77 => 4
  | 79 => 4
  | 80 => 2
  | 81 => 4
  | 83 => 4
  | 84 => 1
  | 85 => 4
  | 87 => 4
  | 88 => 2
  | 89 => 4
  | 91 => 4
  | 92 => 2
  | 93 => 4
  | 95 => 4
  | 96 => 2
  | 97 => 4
  | 99 => 4
  | 100 => 2
  | 101 => 4
  | 103 => 4
  | 104 => 2
  | 105 => 2
  | _ => 1
def wordOfNew (q:ℕ) : ℕ := match q with
  | 68 => 1
  | 69 => 2
  | 71 => 5
  | 72 => 0
  | 73 => 5
  | 75 => 1
  | 76 => 1
  | 77 => 4
  | 79 => 3
  | 80 => 1
  | 81 => 3
  | 83 => 4
  | 84 => 0
  | 85 => 5
  | 87 => 5
  | 88 => 1
  | 89 => 4
  | 91 => 3
  | 92 => 2
  | 93 => 3
  | 95 => 4
  | 96 => 1
  | 97 => 5
  | 99 => 5
  | 100 => 2
  | 101 => 4
  | 103 => 3
  | 104 => 2
  | 105 => 2
  | _ => 0
def offOfNew (q:ℕ) : ℕ := match q with
  | 68 => 0
  | 69 => 0
  | 71 => 0
  | 72 => 0
  | 73 => 71
  | 75 => 68
  | 76 => 143
  | 77 => 0
  | 79 => 0
  | 80 => 219
  | 81 => 79
  | 83 => 77
  | 84 => 72
  | 85 => 144
  | 87 => 229
  | 88 => 299
  | 89 => 160
  | 91 => 160
  | 92 => 69
  | 93 => 251
  | 95 => 249
  | 96 => 387
  | 97 => 316
  | 99 => 413
  | 100 => 161
  | 101 => 344
  | 103 => 344
  | 104 => 261
  | 105 => 365
  | _ => 0
noncomputable def scaleOf64 (q:ℕ) : ℕ := if q ≤ 67 then B6f45.BaseSieve.scaleOf q else scaleOfNew q

noncomputable def JoNew (q a k : ℕ) : ℕ :=
  let b := offOfNew q + a
  match wordOfNew q with
  | 0 => VH (Zo 9 b) (KS64 k).t1
  | 1 => VH (Zo 9 b) (KS64 k).t2a
  | 2 => VH (Zo 9 b) (KS64 k).t2b
  | 3 => VH (Zo 9 b) (KS64 k).t4a
  | 4 => VH (Zo 9 b) (KS64 k).t4b
  | 5 => VH (Zo 9 b) (KS64 k).t4c
  | _ => 0

noncomputable def zaVNew (q a : ℕ) : ℕ :=
  match scaleOfNew q with
  | 1 => Uk6 98304 (JoNew q a)
  | 2 => Uk6 49152 (JoNew q a)
  | 4 => Uk6 24576 (JoNew q a)
  | _ => 0

noncomputable def JKNew (q a : ℕ) : ℕ :=
  let p := Zo 9 (offOfNew q + a)
  match wordOfNew q with
  | 0 => I2_6 98304 p (fun k => (KS64 k).t1)
  | 1 => I2_6 49152 p (fun k => (KS64 k).t2a)
  | 2 => I2_6 49152 p (fun k => (KS64 k).t2b)
  | 3 => I2_6 24576 p (fun k => (KS64 k).t4a)
  | 4 => I2_6 24576 p (fun k => (KS64 k).t4b)
  | 5 => I2_6 24576 p (fun k => (KS64 k).t4c)
  | _ => 0

noncomputable def JK64 (q a : ℕ) : ℕ :=
  if q ≤ 67 then B6f45.BaseSieve.JK q a else JKNew q a

theorem Vd6 {q off s0 L a : ℕ} (hq : 0 < q) (ha : a < q)
    {x : ℕ} (zqp : (x >>> (8*off)) % 2^(8*q) = zn q s0 (Z1 s0 L))
    (hL : L/q + 1 ≤ 254) :
    (x >>> (8*(off+a))) % 256 = Ua q s0 L a := by
  have h1 : x >>> (8*(off+a)) = (x >>> (8*off)) >>> (8*a) := by rw [Nat.mul_add, Zk6]
  have hmod_shr : ((x >>> (8*off)) >>> (8*a)) % 256 = (((x >>> (8*off)) % 2^(8*q)) >>> (8*a)) % 256 := by
    set y := x >>> (8*off)
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hdvd : 2^8 ∣ 2^(8*q - 8*a) := Nat.pow_dvd_pow 2 (by omega)
    have h2 : (y % 2^(8*q)) / 2^(8*a) = (y / 2^(8*a)) % 2^(8*q - 8*a) := by
      rw [show 8*q = 8*a + (8*q - 8*a) by omega, pow_add, Nat.mod_mul_right_div_self, Nat.add_sub_cancel_left]
    rw [h2, show (256:ℕ) = 2^8 by decide, Nat.mod_mod_of_dvd _ hdvd]
  rw [h1, hmod_shr, zqp, znM hq hL]
  have YX : ∀ r < q, Ua q s0 L r < 2^8 := fun r _ => (cellCount_le q s0 L r hq).trans_lt (by omega)
  simpa only [ZT, show (2^8:ℕ) = 256 by decide] using Kp 8 q (Ua q s0 L) YX ha

theorem leaf_word_ok {q s off a k N : ℕ} {W : ℕ → ℕ → ℕ} {t : Kf} {tree : zk}
    (hq : 0 < q) (hs : 0 < s) (hsd : s ∣ zw) (ha : a < q) (hoff : off + a < 512)
    (hN : N = 12288 / s) (hgap_cap : (2605 * s) / q + 1 ≤ 254)
    (hlive : ZO t ((List.range 9).map (fun j => (off+a).testBit (8 - j))) = true)
    (hvh : VH ((List.range 9).map (fun j => (off+a).testBit (8 - j))) tree =
      word (2^8) N (fun i => (rowCell s W (N*k+i) >>> (8*(off+a))) % 256))
    (hext : ∀ s0 z, (W s0 z >>> (8*off)) % 2^(8*q) = zn q s0 z) :
    VH (Zo 9 (off+a)) tree =
      word (2^8) (12288/s) (fun i => if (12288/s)*k+i < zw/s then count q B (zc s) 1 a ((12288/s)*k+i) else 0) := by
  subst hN
  change VH ((List.range 9).map (fun j => (off+a).testBit (8 - j))) tree = _
  rw [hvh]
  apply sum_congr rfl; intro i _; dsimp only; refine congrArg (· * (2^8)^i) ?_
  set idx := (12288/s)*k + i
  by_cases hi : idx < zw / s
  · rw [if_pos hi]; unfold rowCell; rw [if_pos hi]
    have hjs : origin + s*idx + s ≤ origin + zw := by
      obtain ⟨m, hm⟩ := hsd
      have : s * (idx + 1) ≤ zw := by rw [hm, Nat.mul_div_cancel_left _ hs] at hi; rw [hm]; exact Nat.mul_le_mul_left s hi
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    have hgap : (eRaw (origin + s*idx + s) - eRaw (origin + s*idx)) / q + 1 ≤ 254 := by
      have hg := eRaw_gap (j:=origin + s*idx) (s:=s) (Nat.le_add_right _ _) hjs
      exact (Nat.add_le_add_right (Nat.div_le_div_right hg) 1).trans hgap_cap
    have hbe := Vd6 (q:=q) (off:=off) (s0:=eRaw (origin + s*idx) + 1) (L:=eRaw (origin + s*idx + s) - eRaw (origin + s*idx)) (a:=a) hq ha (hext _ _) hgap
    rw [hbe, show origin + s*idx + s = origin + s*(idx+1) by ring]
    exact cellCount_eq_count hs ha hi hsd
  · rw [if_neg hi]; unfold rowCell; rw [if_neg hi]; simp

theorem JKNew_eq_zaVNew {q a : ℕ} (hq : EffMod64 q) (h68 : 68 ≤ q) : JKNew q a = zaVNew q a := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (exfalso; omega) | (unfold JKNew zaVNew JoNew scaleOfNew wordOfNew offOfNew; dsimp only; exact zoU6 _ _ _)

theorem JoNew_eq_word {q a k : ℕ} (hq : EffMod64 q) (h68 : 68 ≤ q) (ha : a < q) (hc : a.Coprime q) (hk : k < 64) :
    JoNew q a k = word (2^8) (12288 / scaleOfNew q) (fun i =>
      if (12288 / scaleOfNew q)*k + i < zw / scaleOfNew q then
        count q B (zc (scaleOfNew q)) 1 a ((12288 / scaleOfNew q)*k + i)
      else 0) := by
  have hfb : EZ6 k (KS64 k) := (KS64_eq k hk).symm ▸ znx6 k
  dsimp only [EZ6] at hfb
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W2a (Zo 9 (0+a)) = true := by
      have za : ∀ r : Fin 68, r.val.Coprime 68 → ZO kf_W2a (Zo 9 (0+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=68) (s:=2) (off:=0) (W:=W2a) (t:=kf_W2a) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.1 (0+a) (by omega) hlive) W2a_ext_68
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W2b (Zo 9 (0+a)) = true := by
      have za : ∀ r : Fin 69, r.val.Coprime 69 → ZO kf_W2b (Zo 9 (0+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=69) (s:=2) (off:=0) (W:=W2b) (t:=kf_W2b) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.1 (0+a) (by omega) hlive) W2b_ext_69
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W4c (Zo 9 (0+a)) = true := by
      have za : ∀ r : Fin 71, r.val.Coprime 71 → ZO kf_W4c (Zo 9 (0+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=71) (s:=4) (off:=0) (W:=W4c) (t:=kf_W4c) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.2.2.2 (0+a) (by omega) hlive) W4c_ext_71
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W1 (Zo 9 (0+a)) = true := by
      have za : ∀ r : Fin 72, r.val.Coprime 72 → ZO kf_W1 (Zo 9 (0+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=72) (s:=1) (off:=0) (W:=W1) (t:=kf_W1) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.1 (0+a) (by omega) hlive) W1_ext_72
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W4c (Zo 9 (71+a)) = true := by
      have za : ∀ r : Fin 73, r.val.Coprime 73 → ZO kf_W4c (Zo 9 (71+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=73) (s:=4) (off:=71) (W:=W4c) (t:=kf_W4c) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.2.2.2 (71+a) (by omega) hlive) W4c_ext_73
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W2a (Zo 9 (68+a)) = true := by
      have za : ∀ r : Fin 75, r.val.Coprime 75 → ZO kf_W2a (Zo 9 (68+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=75) (s:=2) (off:=68) (W:=W2a) (t:=kf_W2a) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.1 (68+a) (by omega) hlive) W2a_ext_75
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W2a (Zo 9 (143+a)) = true := by
      have za : ∀ r : Fin 76, r.val.Coprime 76 → ZO kf_W2a (Zo 9 (143+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=76) (s:=2) (off:=143) (W:=W2a) (t:=kf_W2a) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.1 (143+a) (by omega) hlive) W2a_ext_76
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W4b (Zo 9 (0+a)) = true := by
      have za : ∀ r : Fin 77, r.val.Coprime 77 → ZO kf_W4b (Zo 9 (0+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=77) (s:=4) (off:=0) (W:=W4b) (t:=kf_W4b) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.2.2.1 (0+a) (by omega) hlive) W4b_ext_77
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W4a (Zo 9 (0+a)) = true := by
      have za : ∀ r : Fin 79, r.val.Coprime 79 → ZO kf_W4a (Zo 9 (0+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=79) (s:=4) (off:=0) (W:=W4a) (t:=kf_W4a) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.2.1 (0+a) (by omega) hlive) W4a_ext_79
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W2a (Zo 9 (219+a)) = true := by
      have za : ∀ r : Fin 80, r.val.Coprime 80 → ZO kf_W2a (Zo 9 (219+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=80) (s:=2) (off:=219) (W:=W2a) (t:=kf_W2a) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.1 (219+a) (by omega) hlive) W2a_ext_80
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W4a (Zo 9 (79+a)) = true := by
      have za : ∀ r : Fin 81, r.val.Coprime 81 → ZO kf_W4a (Zo 9 (79+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=81) (s:=4) (off:=79) (W:=W4a) (t:=kf_W4a) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.2.1 (79+a) (by omega) hlive) W4a_ext_81
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W4b (Zo 9 (77+a)) = true := by
      have za : ∀ r : Fin 83, r.val.Coprime 83 → ZO kf_W4b (Zo 9 (77+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=83) (s:=4) (off:=77) (W:=W4b) (t:=kf_W4b) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.2.2.1 (77+a) (by omega) hlive) W4b_ext_83
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W1 (Zo 9 (72+a)) = true := by
      have za : ∀ r : Fin 84, r.val.Coprime 84 → ZO kf_W1 (Zo 9 (72+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=84) (s:=1) (off:=72) (W:=W1) (t:=kf_W1) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.1 (72+a) (by omega) hlive) W1_ext_84
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W4c (Zo 9 (144+a)) = true := by
      have za : ∀ r : Fin 85, r.val.Coprime 85 → ZO kf_W4c (Zo 9 (144+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=85) (s:=4) (off:=144) (W:=W4c) (t:=kf_W4c) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.2.2.2 (144+a) (by omega) hlive) W4c_ext_85
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W4c (Zo 9 (229+a)) = true := by
      have za : ∀ r : Fin 87, r.val.Coprime 87 → ZO kf_W4c (Zo 9 (229+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=87) (s:=4) (off:=229) (W:=W4c) (t:=kf_W4c) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.2.2.2 (229+a) (by omega) hlive) W4c_ext_87
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W2a (Zo 9 (299+a)) = true := by
      have za : ∀ r : Fin 88, r.val.Coprime 88 → ZO kf_W2a (Zo 9 (299+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=88) (s:=2) (off:=299) (W:=W2a) (t:=kf_W2a) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.1 (299+a) (by omega) hlive) W2a_ext_88
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W4b (Zo 9 (160+a)) = true := by
      have za : ∀ r : Fin 89, r.val.Coprime 89 → ZO kf_W4b (Zo 9 (160+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=89) (s:=4) (off:=160) (W:=W4b) (t:=kf_W4b) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.2.2.1 (160+a) (by omega) hlive) W4b_ext_89
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W4a (Zo 9 (160+a)) = true := by
      have za : ∀ r : Fin 91, r.val.Coprime 91 → ZO kf_W4a (Zo 9 (160+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=91) (s:=4) (off:=160) (W:=W4a) (t:=kf_W4a) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.2.1 (160+a) (by omega) hlive) W4a_ext_91
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W2b (Zo 9 (69+a)) = true := by
      have za : ∀ r : Fin 92, r.val.Coprime 92 → ZO kf_W2b (Zo 9 (69+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=92) (s:=2) (off:=69) (W:=W2b) (t:=kf_W2b) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.1 (69+a) (by omega) hlive) W2b_ext_92
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W4a (Zo 9 (251+a)) = true := by
      have za : ∀ r : Fin 93, r.val.Coprime 93 → ZO kf_W4a (Zo 9 (251+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=93) (s:=4) (off:=251) (W:=W4a) (t:=kf_W4a) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.2.1 (251+a) (by omega) hlive) W4a_ext_93
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W4b (Zo 9 (249+a)) = true := by
      have za : ∀ r : Fin 95, r.val.Coprime 95 → ZO kf_W4b (Zo 9 (249+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=95) (s:=4) (off:=249) (W:=W4b) (t:=kf_W4b) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.2.2.1 (249+a) (by omega) hlive) W4b_ext_95
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W2a (Zo 9 (387+a)) = true := by
      have za : ∀ r : Fin 96, r.val.Coprime 96 → ZO kf_W2a (Zo 9 (387+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=96) (s:=2) (off:=387) (W:=W2a) (t:=kf_W2a) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.1 (387+a) (by omega) hlive) W2a_ext_96
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W4c (Zo 9 (316+a)) = true := by
      have za : ∀ r : Fin 97, r.val.Coprime 97 → ZO kf_W4c (Zo 9 (316+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=97) (s:=4) (off:=316) (W:=W4c) (t:=kf_W4c) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.2.2.2 (316+a) (by omega) hlive) W4c_ext_97
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W4c (Zo 9 (413+a)) = true := by
      have za : ∀ r : Fin 99, r.val.Coprime 99 → ZO kf_W4c (Zo 9 (413+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=99) (s:=4) (off:=413) (W:=W4c) (t:=kf_W4c) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.2.2.2 (413+a) (by omega) hlive) W4c_ext_99
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W2b (Zo 9 (161+a)) = true := by
      have za : ∀ r : Fin 100, r.val.Coprime 100 → ZO kf_W2b (Zo 9 (161+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=100) (s:=2) (off:=161) (W:=W2b) (t:=kf_W2b) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.1 (161+a) (by omega) hlive) W2b_ext_100
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W4b (Zo 9 (344+a)) = true := by
      have za : ∀ r : Fin 101, r.val.Coprime 101 → ZO kf_W4b (Zo 9 (344+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=101) (s:=4) (off:=344) (W:=W4b) (t:=kf_W4b) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.2.2.1 (344+a) (by omega) hlive) W4b_ext_101
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W4a (Zo 9 (344+a)) = true := by
      have za : ∀ r : Fin 103, r.val.Coprime 103 → ZO kf_W4a (Zo 9 (344+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=103) (s:=4) (off:=344) (W:=W4a) (t:=kf_W4a) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.2.1 (344+a) (by omega) hlive) W4a_ext_103
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W2b (Zo 9 (261+a)) = true := by
      have za : ∀ r : Fin 104, r.val.Coprime 104 → ZO kf_W2b (Zo 9 (261+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=104) (s:=2) (off:=261) (W:=W2b) (t:=kf_W2b) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.1 (261+a) (by omega) hlive) W2b_ext_104
  · unfold JoNew scaleOfNew wordOfNew offOfNew; dsimp only
    have hlive : ZO kf_W2b (Zo 9 (365+a)) = true := by
      have za : ∀ r : Fin 105, r.val.Coprime 105 → ZO kf_W2b (Zo 9 (365+r.val)) = true := by decide +kernel
      exact za ⟨a, ha⟩ hc
    exact leaf_word_ok (q:=105) (s:=2) (off:=365) (W:=W2b) (t:=kf_W2b) (by decide) (by decide) (by decide) ha (by omega) rfl (by decide) hlive (hfb.2.2.1 (365+a) (by omega) hlive) W2b_ext_105

theorem IS_new {q a : ℕ} (hq : EffMod64 q) (h68 : 68 ≤ q) (ha : a < q) (hc : a.Coprime q) :
    JKNew q a = word (2^8) (zw / scaleOfNew q) (count q B (zc (scaleOfNew q)) 1 a) := by
  let g : ℕ → ℕ := fun idx => if idx < zw / scaleOfNew q then count q B (zc (scaleOfNew q)) 1 a idx else 0
  rw [JKNew_eq_zaVNew hq h68]
  have hleaf : ∀ k < 64, JoNew q a k = word (2^8) (12288 / scaleOfNew q) (fun i => g ((12288 / scaleOfNew q)*k + i)) :=
    fun k hk => JoNew_eq_word hq h68 ha hc hk
  have hsc : scaleOfNew q = 1 ∨ scaleOfNew q = 2 ∨ scaleOfNew q = 4 := by
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (exfalso; omega) | decide
  rcases hsc with hs | hs | hs
  · rw [hs, show (12288:ℕ)/1 = 12288 by omega] at hleaf; unfold zaVNew; rw [hs]
    change Uk6 98304 (JoNew q a) = word (2^8) (zw/1) (count q B (zc 1) 1 a)
    rw [show (98304:ℕ) = 8*12288 by omega, zdH6 12288 g (JoNew q a) hleaf]
    simpa only [g, hs] using (Z9 (by decide +kernel : zw/1 ≤ 64*12288) (count q B (zc 1) 1 a)).symm
  · rw [hs, show (12288:ℕ)/2 = 6144 by omega] at hleaf; unfold zaVNew; rw [hs]
    change Uk6 49152 (JoNew q a) = word (2^8) (zw/2) (count q B (zc 2) 1 a)
    rw [show (49152:ℕ) = 8*6144 by omega, zdH6 6144 g (JoNew q a) hleaf]
    simpa only [g, hs] using (Z9 (by decide +kernel : zw/2 ≤ 64*6144) (count q B (zc 2) 1 a)).symm
  · rw [hs, show (12288:ℕ)/4 = 3072 by omega] at hleaf; unfold zaVNew; rw [hs]
    change Uk6 24576 (JoNew q a) = word (2^8) (zw/4) (count q B (zc 4) 1 a)
    rw [show (24576:ℕ) = 8*3072 by omega, zdH6 3072 g (JoNew q a) hleaf]
    simpa only [g, hs] using (Z9 (by decide +kernel : zw/4 ≤ 64*3072) (count q B (zc 4) 1 a)).symm

theorem effMod64_to_old {q : ℕ} (hq : EffMod64 q) (h67 : q ≤ 67) : B6f45.ScanData.EffMod q := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (exfalso; omega) | (unfold B6f45.ScanData.EffMod; decide)

theorem IS64 {q a : ℕ} (hq : EffMod64 q) (ha : a < q) (hc : a.Coprime q) :
    JK64 q a = word (2^8) (zw / scaleOf64 q) (count q B (zc (scaleOf64 q)) 1 a) := by
  unfold JK64 scaleOf64
  by_cases h67 : q ≤ 67
  · rw [if_pos h67, if_pos h67]
    exact B6f45.BaseSieve.IS (effMod64_to_old hq h67) ha hc
  · rw [if_neg h67, if_neg h67]
    exact IS_new hq (by omega) ha hc

theorem Pf64 {q a i : ℕ} (hq : EffMod64 q) (ha : a < q) (hi : i < zw / scaleOf64 q) :
    count q B (zc (scaleOf64 q)) 1 a i < 256 := by
  by_cases h67 : q ≤ 67
  · have hsc : scaleOf64 q = B6f45.BaseSieve.scaleOf q := by unfold scaleOf64; rw [if_pos h67]
    rw [hsc] at hi ⊢
    exact B6f45.ScalarGuard.Pf (effMod64_to_old hq h67) ha hi
  · have hsc : scaleOf64 q = scaleOfNew q := by unfold scaleOf64; rw [if_neg h67]
    rw [hsc] at hi ⊢
    have hprops : 0 < q ∧ 0 < scaleOfNew q ∧ scaleOfNew q ∣ zw ∧ (2605 * scaleOfNew q) / q + 1 < 256 := by
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (exfalso; omega) | decide
    obtain ⟨hqpos, hspos, hsd, hcap⟩ := hprops
    rw [← FoldCore.cellCount_eq_count hspos ha hi hsd]
    have hle := FoldCore.cellCount_le q (eRaw (origin + scaleOfNew q * i) + 1)
      (eRaw (origin + scaleOfNew q * (i + 1)) - eRaw (origin + scaleOfNew q * i)) a hqpos
    have hjs : origin + scaleOfNew q * i + scaleOfNew q ≤ origin + zw := by
      obtain ⟨m, hm⟩ := hsd
      have : scaleOfNew q * (i + 1) ≤ zw := by rw [hm, Nat.mul_div_cancel_left _ hspos] at hi; rw [hm]; exact Nat.mul_le_mul_left _ hi
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    have hgap := FoldCore.eRaw_gap (j:=origin + scaleOfNew q * i) (s:=scaleOfNew q) (Nat.le_add_right _ _) hjs
    have hdiv := Nat.div_le_div_right (c:=q) hgap
    have hidx : origin + scaleOfNew q * (i + 1) = origin + scaleOfNew q * i + scaleOfNew q := by ring
    rw [hidx] at hle ⊢
    exact (hle.trans (Nat.add_le_add_right hdiv 1)).trans_lt hcap



end BaseSieve64

end
