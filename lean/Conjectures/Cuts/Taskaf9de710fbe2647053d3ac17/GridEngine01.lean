import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried14
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.BaseSieveJoin
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.ScalarGuard

noncomputable section

namespace GridCheck64
open Finset B6f45 B6f45.Words B6f45.ShiftPack B6f45.AtomTuples B6f45.BinTransfer
open B6f45.CoarseShort B6f45.Center B6f45.Grid B6f45.NodeBase B6f45.ReqVecs
open B6f45.BaseSieve B6f45.BitCore B6f45.ScalarGuard B6f45.OuterKronecker
open B6f45.Edges B6f45.LogShort B6f45.RegTable B6f45.GridCheck
open ScanData64 AnalyticTail64 Center64 NodeBase64 RegTable64 ReqVecs64 BaseSieve64 ScalarGuard64

-- ============================================================
-- 1. Base sieve unpacking QY64 / Vh64 + ScalarGuard64 bridges
-- ============================================================
noncomputable def QY64 (q d W : ℕ) (res : List ℕ) : List ℕ :=
  zd (zcB d 8 W) fun ms =>
  res.map fun a => zcA 8 W ms (JK64 q a)

theorem Vh64 {q d : ℕ} (hq : EffMod64 q)
    (hL : zw / scaleOf64 q ≤ 2 ^ d) {res : List ℕ}
    (hres : res.all (fun a => Nat.blt a q && Nat.beq (Nat.gcd a q) 1) = true) :
    zS q (scaleOf64 q) (index (zc (scaleOf64 q)) : zf B 1 → ℕ) (zo64 (scaleOf64 q) 1) res
      (QY64 q d (zV (scaleOf64 q)) res) := by
  unfold QY64; rw [zbk]
  have hW : 2 * 8 ≤ zV (scaleOf64 q) := by unfold zV; split_ifs <;> decide
  have hzo : zo64 (scaleOf64 q) 1 = zw / scaleOf64 q := by simp [zo64]
  refine ⟨List.length_map .., fun i hi => ?_⟩
  rw [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  have ha_all := (List.all_eq_true.mp hres) (res[i]) (List.getElem_mem hi)
  obtain ⟨hlt_b, hcop_b⟩ := Bool.and_eq_true_iff.mp ha_all
  have ha_lt : res[i] < q := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hlt_b)
  have ha_cop : (res[i]).Coprime q := Nat.eq_of_beq_eq_true hcop_b
  have hget : res.getD i 0 = res[i] := by simp [List.getD, hi]
  rw [hget, IS64 hq ha_lt ha_cop, Z9 hL,
      zt8 d 8 (zV (scaleOf64 q)) (by decide) hW _ (fun j _ => by
        split_ifs with hj
        · exact Pf64 hq ha_lt hj
        · decide), ← Z9 hL, ← hzo]
  exact zT fun j _ => (It (q := q) (B := B) (bin := zc (scaleOf64 q)) (k := 1) (c := res[i]) (i := j)).symm

theorem zmD64 {q s c sl k L : ℕ} {idx : zf B k → ℕ}
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    (hb : zH s c sl idx) (hL : ∀ i < L, c * i + sl < zo64 s k)
    (hcap : (sl + 1) * Y2_64 s k < 2 ^ zV s) :
    ∀ a i, i < L → zi q B idx a i < 2 ^ zV s := fun a i hi => by
  calc zi q B idx a i
      ≤ ∑ r ∈ range (sl + 1), count 1 B (zc s) k 0 (c * i + r) := zgE hb a i
    _ ≤ ∑ _r ∈ range (sl + 1), Y2_64 s k := Finset.sum_le_sum fun r hr =>
          FY64 hs1 hs4 hk1 hk7 (by have := Finset.mem_range.mp hr; have := hL i hi; omega)
    _ = (sl + 1) * Y2_64 s k := by simp
    _ < 2 ^ zV s := hcap

theorem zmE64 {q s c sl L : ℕ} {idx : zf B 2 → ℕ}
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4)
    (hb : zH s c sl idx) (hL : ∀ i < L, c * i + sl < zo64 s 4)
    (hcap : (sl + 1) * 32767 < 2 ^ zV s) :
    ∀ a i, i < L → zi q B idx a i < 2 ^ zV s := fun a i hi => by
  calc zi q B idx a i
      ≤ ∑ r ∈ range (sl + 1), count 1 B (zc s) 2 0 (c * i + r) := zgE hb a i
    _ ≤ ∑ _r ∈ range (sl + 1), 32767 := Finset.sum_le_sum fun r hr =>
          ztf64 hs1 hs4 (by have := Finset.mem_range.mp hr; have := hL i hi; omega)
    _ = (sl + 1) * 32767 := by simp
    _ < 2 ^ zV s := hcap

theorem zmF64 {q s c sl L : ℕ} {idx : zf B 3 → ℕ}
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4)
    (hb : zH s c sl idx) (hL : ∀ i < L, c * i + sl < zo64 s 6)
    (hcap : (sl + 1) * 1023 < 2 ^ zV s) :
    ∀ a i, i < L → zi q B idx a i < 2 ^ zV s := fun a i hi => by
  calc zi q B idx a i
      ≤ ∑ r ∈ range (sl + 1), count 1 B (zc s) 3 0 (c * i + r) := zgE hb a i
    _ ≤ ∑ _r ∈ range (sl + 1), 1023 := Finset.sum_le_sum fun r hr =>
          ztg64 hs1 hs4 (by have := Finset.mem_range.mp hr; have := hL i hi; omega)
    _ = (sl + 1) * 1023 := by simp
    _ < 2 ^ zV s := hcap

theorem zmG64 {q s c sl L : ℕ} {idx : zf B 4 → ℕ}
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4)
    (hb : zH s c sl idx) (hL : ∀ i < L, c * i + sl < zo64 s 5)
    (hcap : (sl + 1) * 524287 < 2 ^ zV s) :
    ∀ a i, i < L → zi q B idx a i < 2 ^ zV s := fun a i hi => by
  calc zi q B idx a i
      ≤ ∑ r ∈ range (sl + 1), count 1 B (zc s) 4 0 (c * i + r) := zgE hb a i
    _ ≤ ∑ _r ∈ range (sl + 1), 524287 := Finset.sum_le_sum fun r hr =>
          zth64 hs1 hs4 (by have := Finset.mem_range.mp hr; have := hL i hi; omega)
    _ = (sl + 1) * 524287 := by simp
    _ < 2 ^ zV s := hcap

theorem zg64 {q s c sl k L : ℕ} {idx : zf B k → ℕ}
    (hb : zH s c sl idx)
    (za : (Nat.ble 1 c && Nat.ble 1 s && Nat.ble s 4 && Nat.ble 1 k && Nat.ble k 7 &&
             Nat.ble (c * L + sl) (zo64 s k) && Nat.blt ((sl + 1) * Y2_64 s k) (2 ^ zV s)) = true) :
    ∀ a i, i < L → zi q B idx a i < 2 ^ zV s := by
  simp only [Bool.and_eq_true] at za
  obtain ⟨⟨⟨⟨⟨⟨hc1, hs1⟩, hs4⟩, hk1⟩, hk7⟩, hL⟩, Vs⟩ := za
  have hc1' := Nat.le_of_ble_eq_true hc1; have hL' := Nat.le_of_ble_eq_true hL
  exact zmD64 (Nat.le_of_ble_eq_true hs1) (Nat.le_of_ble_eq_true hs4)
    (Nat.le_of_ble_eq_true hk1) (Nat.le_of_ble_eq_true hk7) hb
    (fun i hi => by have : c * (i + 1) ≤ c * L := Nat.mul_le_mul_left c hi; rw [Nat.mul_add, Nat.mul_one] at this; omega)
    (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true Vs))

theorem I0_64 {q s c sl L : ℕ} {idx : zf B 2 → ℕ}
    (hb : zH s c sl idx)
    (za : (Nat.ble 1 c && Nat.ble 1 s && Nat.ble s 4 &&
             Nat.ble (c * L + sl) (zo64 s 4) && Nat.blt ((sl + 1) * 32767) (2 ^ zV s)) = true) :
    ∀ a i, i < L → zi q B idx a i < 2 ^ zV s := by
  simp only [Bool.and_eq_true] at za
  obtain ⟨⟨⟨⟨hc1, hs1⟩, hs4⟩, hL⟩, Vs⟩ := za
  have hc1' := Nat.le_of_ble_eq_true hc1; have hL' := Nat.le_of_ble_eq_true hL
  exact zmE64 (Nat.le_of_ble_eq_true hs1) (Nat.le_of_ble_eq_true hs4) hb
    (fun i hi => by have : c * (i + 1) ≤ c * L := Nat.mul_le_mul_left c hi; rw [Nat.mul_add, Nat.mul_one] at this; omega)
    (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true Vs))

theorem Yn64 {q s c sl L : ℕ} {idx : zf B 3 → ℕ}
    (hb : zH s c sl idx)
    (za : (Nat.ble 1 c && Nat.ble 1 s && Nat.ble s 4 &&
             Nat.ble (c * L + sl) (zo64 s 6) && Nat.blt ((sl + 1) * 1023) (2 ^ zV s)) = true) :
    ∀ a i, i < L → zi q B idx a i < 2 ^ zV s := by
  simp only [Bool.and_eq_true] at za
  obtain ⟨⟨⟨⟨hc1, hs1⟩, hs4⟩, hL⟩, Vs⟩ := za
  have hc1' := Nat.le_of_ble_eq_true hc1; have hL' := Nat.le_of_ble_eq_true hL
  exact zmF64 (Nat.le_of_ble_eq_true hs1) (Nat.le_of_ble_eq_true hs4) hb
    (fun i hi => by have : c * (i + 1) ≤ c * L := Nat.mul_le_mul_left c hi; rw [Nat.mul_add, Nat.mul_one] at this; omega)
    (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true Vs))

theorem VU64 {q s c sl L : ℕ} {idx : zf B 4 → ℕ}
    (hb : zH s c sl idx)
    (za : (Nat.ble 1 c && Nat.ble 1 s && Nat.ble s 4 &&
             Nat.ble (c * L + sl) (zo64 s 5) && Nat.blt ((sl + 1) * 524287) (2 ^ zV s)) = true) :
    ∀ a i, i < L → zi q B idx a i < 2 ^ zV s := by
  simp only [Bool.and_eq_true] at za
  obtain ⟨⟨⟨⟨hc1, hs1⟩, hs4⟩, hL⟩, Vs⟩ := za
  have hc1' := Nat.le_of_ble_eq_true hc1; have hL' := Nat.le_of_ble_eq_true hL
  exact zmG64 (Nat.le_of_ble_eq_true hs1) (Nat.le_of_ble_eq_true hs4) hb
    (fun i hi => by have : c * (i + 1) ≤ c * L := Nat.mul_le_mul_left c hi; rw [Nat.mul_add, Nat.mul_one] at this; omega)
    (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true Vs))

-- ============================================================
-- 2. OuterKronecker dispatch wrappers & zI/zM64 soundness
-- ============================================================
theorem zj64 {x : ℕ} {f : ℕ → Bool} {Q : Prop}
    (h : zb x f = true) (cont : ∀ y, y = x → f y = true → Q) : Q := by
  rw [bindN_eq] at h; exact cont _ rfl h

theorem ze64 {x : List ℕ} {f : List ℕ → Bool} {Q : Prop}
    (h : zd x f = true) (cont : ∀ y, y = x → f y = true → Q) : Q := by
  rw [zbk] at h; exact cont _ rfl h

theorem zN64 {x : List (ℕ × ℕ × ℕ)} {f : List (ℕ × ℕ × ℕ) → Bool} {Q : Prop}
    (h : zF x f = true) (cont : ∀ y, y = x → f y = true → Q) : Q := by
  rw [E1] at h; exact cont _ rfl h

theorem zua64 {x : ℕ × ℕ} {g : ℕ → ℕ → Bool} {Q : Prop} (h : Yq x g = true)
    (cont : ∀ a b, (a, b) = x → g a b = true → Q) : Q := by
  rcases hx : x with ⟨a, b⟩; rw [hx, Kg] at h; exact cont a b hx.symm h

theorem zcC64 {x : ℕ × ℕ × ℕ × ℕ} {g : ℕ → ℕ → ℕ → ℕ → Bool} {Q : Prop} (h : Io x g = true)
    (cont : ∀ a b c d, (a, b, c, d) = x → g a b c d = true → Q) : Q := by
  rcases hx : x with ⟨a, b, c, d⟩; rw [hx, zeq] at h; exact cont a b c d hx.symm h

theorem sqT64 {α : Type} {x : α} : true = true → x = x := fun _ => rfl
theorem sqF64 {P : Prop} : false = true → P := fun h => absurd h Bool.false_ne_true

theorem Yo64 (s ka kb : ℕ) :
    Vl (index (zc s) : zf B ka → ℕ) (index (zc s) : zf B kb → ℕ) = index (zc s) := by
  funext t; unfold Vl index; rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]

theorem Ym64 {k : ℕ} (idx : zf B k → ℕ) : zq 1 idx = idx :=
  funext fun t => Nat.one_mul (idx t)

theorem zt64 {q s k L L' : ℕ} {idx : zf B k → ℕ} {res xs : List ℕ}
    (hx : zS q s idx L res xs) (YX : ∀ a i, i < L → zi q B idx a i < 2 ^ zV s)
    (hle : L' ≤ L) : zS q s idx L' res (zs (zV s) L' xs) :=
  zqF hle YX hx

theorem zK64 {q s k d L L2 : ℕ} {idx : zf B k → ℕ} {res xs : List ℕ}
    (hx : zS q s idx L2 res xs)
    (za : (Nat.beq L2 (2 * L) && Nat.ble (2 * L) (2 ^ (d + 1))) = true)
    (YX : ∀ a i, i < L → zi q B (FO idx) a i < 2 ^ zV s) :
    zS q s (FO idx) L res (zG d (zV s) xs) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp za
  have hL2 := Nat.eq_of_beq_eq_true h1; subst hL2
  exact zqE (Nat.le_of_ble_eq_true h2) YX hx

theorem zmm64 {s M N : ℕ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (hM : M ≤ 255) (hN : N ≤ 255) :
    4 * M * N < 2 ^ zV s := by
  have hW : 26 ≤ zV s := by unfold zV; split_ifs <;> omega
  have h1 : 4 * M * N < 2 ^ 26 := by have : 4 * M * N ≤ 4 * 255 * 255 := by nlinarith
                                     omega
  exact h1.trans_le (Nat.pow_le_pow_right (by decide) hW)

noncomputable def F7_64 (q s W M N La Lb Lc S : ℕ) : Bool :=
  Nat.ble 1 q && Nat.ble 1 s && Nat.ble s 4 && Nat.beq W (zV s) &&
  Nat.ble 1 M && Nat.ble 1 N && Nat.ble M 255 && Nat.ble N 255 &&
  Nat.ble (La + Lb + 1) S && Nat.ble Lc S

theorem zbp64 {q s W M N La Lb Lc S : ℕ} (h : F7_64 q s W M N La Lb Lc S = true) :
    0 < q ∧ 1 ≤ s ∧ s ≤ 4 ∧ W = zV s ∧
    1 ≤ M ∧ 1 ≤ N ∧ M < 256 ∧ N < 256 ∧ 4 * M * N < 2 ^ zV s ∧ La + Lb + 1 ≤ S ∧ Lc ≤ S := by
  unfold F7_64 at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  have hs1 := Nat.le_of_ble_eq_true h2; have hs4 := Nat.le_of_ble_eq_true h3
  have hM := Nat.le_of_ble_eq_true h7; have hN := Nat.le_of_ble_eq_true h8
  exact ⟨Nat.le_of_ble_eq_true h1, hs1, hs4, Nat.eq_of_beq_eq_true h4,
    Nat.le_of_ble_eq_true h5, Nat.le_of_ble_eq_true h6, by omega, by omega,
    zmm64 hs1 hs4 hM hN, Nat.le_of_ble_eq_true h9, Nat.le_of_ble_eq_true h10⟩

theorem YT64 {q s W ka kb La Lb Lc M N S g1 g2 : ℕ} {idxA : zf B ka → ℕ} {idxB : zf B kb → ℕ}
    {isSq : Bool} {res xs ys : List ℕ}
    (hv : JA q M N g1 g2 res = true)
    (hx : zS q s idxA La res xs) (hy : zS q s idxB Lb res ys)
    (hA : ∀ a i, i < La → zi q B idxA a i < 2 ^ zV s)
    (hB : ∀ a i, i < Lb → zi q B idxB a i < 2 ^ zV s)
    (hC : ∀ a i, i < Lc → zi q B (Vl idxA idxB) a i < 2 ^ zV s)
    (hLa : Lc ≤ La ∨ ∀ a i, La ≤ i → zi q B idxA a i = 0)
    (hLb : Lc ≤ Lb ∨ ∀ a i, Lb ≤ i → zi q B idxB a i = 0)
    (hsq : isSq = true → ys = xs) (hc : F7_64 q s W M N La Lb Lc S = true) :
    zS q s (Vl idxA idxB) Lc res (Yp W M N S Lc isSq xs ys) := by
  obtain ⟨h1, _, _, hW, hM1, hN1, hM2, hN2, h4MN, hS, Vv⟩ := zbp64 hc; subst hW
  exact zub h1 hM1 hN1 hM2 hN2 (by nlinarith) hA hB hC hLa hLb hS Vv hsq hv hx hy

theorem VL64 {q s W ka kb La Lb Lc M N S g1 g2 : ℕ} {idxA : zf B ka → ℕ} {idxB : zf B kb → ℕ}
    {isSq : Bool} {res xs ys : List ℕ}
    (hv : JA q (2 * M) N g1 g2 res = true)
    (hx : zS q s idxA La res xs) (hy : zS q s idxB Lb res ys)
    (hA : ∀ a i, i < La → zi q B idxA a i < 2 ^ zV s)
    (hB : ∀ a i, i < Lb → zi q B idxB a i < 2 ^ zV s)
    (hC : ∀ a i, i < Lc → zi q B (Vl idxA idxB) a i < 2 ^ zV s)
    (hLa : Lc ≤ La ∨ ∀ a i, La ≤ i → zi q B idxA a i = 0)
    (hLb : Lc ≤ Lb ∨ ∀ a i, Lb ≤ i → zi q B idxB a i = 0)
    (hsq : isSq = true → ys = xs) (hc : F7_64 q s W M N La Lb Lc S = true) :
    zS q s (Vl idxA idxB) Lc res (Vz W M N S Lc isSq xs ys) := by
  obtain ⟨h1, _, _, hW, hM1, hN1, hM2, hN2, h4MN, hS, Vv⟩ := zbp64 hc; subst hW
  exact zuc h1 hM1 hN1 hM2 hN2 (by nlinarith) hA hB hC hLa hLb hS Vv hsq hv hx hy

theorem Z5_64 {q s W ka kb La Lb Lc M N S h0 g1 g2 : ℕ} {idxA : zf B ka → ℕ} {idxB : zf B kb → ℕ}
    {isSq : Bool} {res xs ys : List ℕ}
    (hv : Ku q M N h0 g1 g2 res = true)
    (hx : zS q s idxA La res xs) (hy : zS q s idxB Lb res ys)
    (hA : ∀ a i, i < La → zi q B idxA a i < 2 ^ zV s)
    (hB : ∀ a i, i < Lb → zi q B idxB a i < 2 ^ zV s)
    (hC : ∀ a i, i < Lc → zi q B (Vl idxA idxB) a i < 2 ^ zV s)
    (hLa : Lc ≤ La ∨ ∀ a i, La ≤ i → zi q B idxA a i = 0)
    (hLb : Lc ≤ Lb ∨ ∀ a i, Lb ≤ i → zi q B idxB a i = 0)
    (hsq : isSq = true → ys = xs) (hc : F7_64 q s W M N La Lb Lc S = true) :
    zS q s (Vl idxA idxB) Lc res (ZZ W M N S Lc isSq xs ys) := by
  obtain ⟨h1, _, _, hW, hM1, hN1, hM2, hN2, h4MN, hS, Vv⟩ := zbp64 hc; subst hW
  exact zue h1 hM1 hN1 hM2 hN2 (by nlinarith) hA hB hC hLa hLb hS Vv hsq hv hx hy

-- Half-bitwidth Karatsuba split multiplication: computes ((x * y) % 2^YV, (x * y) >>> YV)
-- without ever constructing a 2*YV-bit Nat (stays <= YV+5 bits, avoiding LEAN_NAT_MAX_SIZE).
noncomputable def mulSplit (YV Vm H R mH mR x y : ℕ) : ℕ × ℕ :=
  zb (Nat.land x mH) fun x0 =>
  zb (Nat.shiftRight x H) fun x1 =>
  zb (Nat.land y mH) fun y0 =>
  zb (Nat.shiftRight y H) fun y1 =>
  zb (Nat.mul x0 y0) fun p0 =>
  zb (Nat.mul x1 y1) fun p2 =>
  zb (Nat.sub (Nat.sub (Nat.mul (Nat.add x0 x1) (Nat.add y0 y1)) p0) p2) fun p1 =>
  zb (Nat.shiftLeft (Nat.land p1 mR) H) fun midLo =>
  zb (Nat.shiftRight p1 R) fun midHi =>
  let d := Nat.sub R H
  zb (if Nat.beq d 0 then Nat.add p0 midLo
      else Nat.add (Nat.add p0 midLo) (Nat.shiftLeft (Nat.land p2 1) (Nat.mul 2 H))) fun loRaw =>
  zb (Nat.land loRaw Vm) fun lo =>
  zb (Nat.add (Nat.add (Nat.shiftRight loRaw YV) midHi)
      (if Nat.beq d 0 then p2 else Nat.shiftRight p2 1)) fun hi =>
  (lo, hi)

theorem land_two_pow_sub_one (x k : ℕ) : Nat.land x (2 ^ k - 1) = x % 2 ^ k := by
  rw [Qy]; exact Nat.and_two_pow_sub_one_eq_mod x k

theorem mulSplit_spec {YV x y : ℕ} (hYV : 0 < YV) :
    let H := YV / 2
    let R := YV - H
    mulSplit YV (2 ^ YV - 1) H R (2 ^ H - 1) (2 ^ R - 1) x y = ((x * y) % 2 ^ YV, (x * y) >>> YV) := by
  intro H R
  have hHR : H + R = YV := by dsimp only [H, R]; omega
  have hd_cases : R = H ∨ R = H + 1 := by dsimp only [H, R]; omega
  unfold mulSplit
  simp only [bindN_eq, Zg, ZN, Zh, KH, ZP, Qv, land_two_pow_sub_one, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  set x0 := x % 2 ^ H; set x1 := x / 2 ^ H; set y0 := y % 2 ^ H; set y1 := y / 2 ^ H
  set p0 := x0 * y0; set p2 := x1 * y1
  have hx : x = x0 + x1 * 2 ^ H := by rw [Nat.mul_comm]; exact (Nat.mod_add_div x (2 ^ H)).symm
  have hy : y = y0 + y1 * 2 ^ H := by rw [Nat.mul_comm]; exact (Nat.mod_add_div y (2 ^ H)).symm
  have hp1_eq : (x0 + x1) * (y0 + y1) - p0 - p2 = x0 * y1 + x1 * y0 := by
    have : (x0 + x1) * (y0 + y1) = p0 + p2 + (x0 * y1 + x1 * y0) := by dsimp only [p0, p2]; ring
    omega
  set p1 := (x0 + x1) * (y0 + y1) - p0 - p2
  have hxy : x * y = p0 + p1 * 2 ^ H + p2 * 2 ^ (2 * H) := by
    rw [hp1_eq]; conv_lhs => rw [hx, hy]
    have hpow2 : 2 ^ (2 * H) = 2 ^ H * 2 ^ H := by rw [two_mul, pow_add]
    rw [hpow2]; dsimp only [p0, p2]; ring
  have hp1_split : p1 * 2 ^ H = (p1 % 2 ^ R) * 2 ^ H + (p1 / 2 ^ R) * 2 ^ YV := by
    have h1 : p1 = p1 % 2 ^ R + (p1 / 2 ^ R) * 2 ^ R := by rw [Nat.mul_comm]; exact (Nat.mod_add_div p1 (2 ^ R)).symm
    conv_lhs => rw [h1]
    rw [Nat.add_mul, Nat.mul_assoc, ← pow_add, show R + H = YV by omega]
  have h2YV : 0 < 2 ^ YV := Nat.two_pow_pos YV
  have hland1 : Nat.land p2 1 = p2 % 2 := by simpa only [pow_one] using land_two_pow_sub_one p2 1
  rcases hd_cases with hRH | hRH
  · have hd0 : Nat.beq (R - H) 0 = true := by rw [show R - H = 0 by omega]; rfl
    have h2H : 2 * H = YV := by omega
    simp only [hd0, eq_self, ite_true]
    set loRaw := p0 + (p1 % 2 ^ R) * 2 ^ H
    set hi := loRaw / 2 ^ YV + p1 / 2 ^ R + p2
    have htot : x * y = loRaw % 2 ^ YV + hi * 2 ^ YV := by
      rw [hxy, hp1_split, h2H]
      have hlr : loRaw = loRaw % 2 ^ YV + (loRaw / 2 ^ YV) * 2 ^ YV := by
        rw [Nat.mul_comm]; exact (Nat.mod_add_div loRaw (2 ^ YV)).symm
      have hlo : loRaw = p0 + (p1 % 2 ^ R) * 2 ^ H := rfl
      dsimp only [hi]; rw [Nat.add_mul, Nat.add_mul]; linarith
    have hlt : loRaw % 2 ^ YV < 2 ^ YV := Nat.mod_lt _ h2YV
    have hmod : (x * y) % 2 ^ YV = loRaw % 2 ^ YV := by
      rw [htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hdiv : (x * y) / 2 ^ YV = hi := by
      rw [htot, Nat.add_mul_div_right _ _ h2YV, Nat.div_eq_of_lt hlt, Nat.zero_add]
    exact Prod.ext hmod.symm hdiv.symm
  · have hd1 : Nat.beq (R - H) 0 = false := by rw [show R - H = 1 by omega]; rfl
    have h2H1 : 2 * H + 1 = YV := by omega
    simp only [hd1, Bool.false_eq_true, ite_false, hland1, pow_one]
    set loRaw := p0 + (p1 % 2 ^ R) * 2 ^ H + p2 % 2 * 2 ^ (2 * H)
    set hi := loRaw / 2 ^ YV + p1 / 2 ^ R + p2 / 2
    have hp2_split : p2 * 2 ^ (2 * H) = p2 % 2 * 2 ^ (2 * H) + (p2 / 2) * 2 ^ YV := by
      have h1 : p2 = p2 % 2 + (p2 / 2) * 2 := by rw [Nat.mul_comm]; exact (Nat.mod_add_div p2 2).symm
      conv_lhs => rw [h1]
      rw [Nat.add_mul, Nat.mul_assoc, show 2 * 2 ^ (2 * H) = 2 ^ YV by rw [← h2H1, pow_succ, Nat.mul_comm]]
    have htot : x * y = loRaw % 2 ^ YV + hi * 2 ^ YV := by
      rw [hxy, hp1_split, hp2_split]
      have hlr : loRaw = loRaw % 2 ^ YV + (loRaw / 2 ^ YV) * 2 ^ YV := by
        rw [Nat.mul_comm]; exact (Nat.mod_add_div loRaw (2 ^ YV)).symm
      have hlo : loRaw = p0 + (p1 % 2 ^ R) * 2 ^ H + p2 % 2 * 2 ^ (2 * H) := rfl
      dsimp only [hi]; rw [Nat.add_mul, Nat.add_mul]; linarith
    have hlt : loRaw % 2 ^ YV < 2 ^ YV := Nat.mod_lt _ h2YV
    have hmod : (x * y) % 2 ^ YV = loRaw % 2 ^ YV := by
      rw [htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hdiv : (x * y) / 2 ^ YV = hi := by
      rw [htot, Nat.add_mul_div_right _ _ h2YV, Nat.div_eq_of_lt hlt, Nat.zero_add]
    exact Prod.ext hmod.symm hdiv.symm

noncomputable def zdR_split (YV Vm H R mH mR A0 A1 B0 B1 : ℕ) (isSq : Bool) : (ℕ × ℕ) × (ℕ × ℕ) :=
  zb (Nat.add A0 A1) fun sA =>
  zb (if isSq then sA else Nat.add B0 B1) fun sB =>
  let negA := !(Nat.ble A1 A0)
  let negB := if isSq then negA else !(Nat.ble B1 B0)
  zb (if negA then Nat.sub A1 A0 else Nat.sub A0 A1) fun dA =>
  zb (if isSq then dA else if negB then Nat.sub B1 B0 else Nat.sub B0 B1) fun dB =>
  Yq (mulSplit YV Vm H R mH mR sA sB) fun pLo pHi =>
  Yq (mulSplit YV Vm H R mH mR dA dB) fun qLo qHi =>
  zb (Nat.add pLo qLo) fun sLoRaw =>
  zb (Nat.land sLoRaw Vm) fun sLo =>
  zb (Nat.add (Nat.add pHi qHi) (Nat.shiftRight sLoRaw YV)) fun sHi =>
  zb (Nat.add (Nat.shiftRight sLo 1) (Nat.shiftLeft (Nat.land sHi 1) (Nat.sub YV 1))) fun hiLo =>
  zb (Nat.shiftRight sHi 1) fun hiHi =>
  let borrow := !(Nat.ble hiLo pLo)
  zb (if borrow then Nat.add (Nat.add pLo (Nat.sub Vm hiLo)) 1 else Nat.sub pLo hiLo) fun loLo =>
  zb (if borrow then Nat.sub (Nat.sub pHi hiHi) 1 else Nat.sub pHi hiHi) fun loHi =>
  if !isSq && (negA != negB) then ((loLo, loHi), (hiLo, hiHi))
  else ((hiLo, hiHi), (loLo, loHi))

theorem zdR_split_spec {YV A0 A1 B0 B1 : ℕ} {isSq : Bool} (hYV : 0 < YV) :
    let H := YV / 2
    let R := YV - H
    let r := zdR A0 A1 B0 B1 isSq
    zdR_split YV (2 ^ YV - 1) H R (2 ^ H - 1) (2 ^ R - 1) A0 A1 B0 B1 isSq =
      ((r.1 % 2 ^ YV, r.1 >>> YV), (r.2 % 2 ^ YV, r.2 >>> YV)) := by
  intro H R
  have h2YV : 0 < 2 ^ YV := Nat.two_pow_pos YV
  have h2YVm : 2 ^ YV = 2 * 2 ^ (YV - 1) := by
    conv_lhs => rw [show YV = (YV - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have hstep : ∀ (P Q : ℕ), Q ≤ P →
      let pLo := P % 2 ^ YV; let pHi := P / 2 ^ YV
      let qLo := Q % 2 ^ YV; let qHi := Q / 2 ^ YV
      let sLoRaw := pLo + qLo
      let sLo := sLoRaw % 2 ^ YV
      let sHi := pHi + qHi + sLoRaw / 2 ^ YV
      let hiLo := sLo / 2 + (sHi % 2) * 2 ^ (YV - 1)
      let hiHi := sHi / 2
      let hi := (P + Q) / 2
      let lo := P - hi
      let borrow := !(Nat.ble hiLo pLo)
      let loLo := if borrow then pLo + (2 ^ YV - 1 - hiLo) + 1 else pLo - hiLo
      let loHi := if borrow then pHi - hiHi - 1 else pHi - hiHi
      (hiLo, hiHi) = (hi % 2 ^ YV, hi / 2 ^ YV) ∧ (loLo, loHi) = (lo % 2 ^ YV, lo / 2 ^ YV) := by
    intro P Q hQP
    dsimp only
    set pLo := P % 2 ^ YV; set pHi := P / 2 ^ YV
    set qLo := Q % 2 ^ YV; set qHi := Q / 2 ^ YV
    have hP : P = pLo + pHi * 2 ^ YV := by rw [Nat.mul_comm]; exact (Nat.mod_add_div P (2 ^ YV)).symm
    have hQ : Q = qLo + qHi * 2 ^ YV := by rw [Nat.mul_comm]; exact (Nat.mod_add_div Q (2 ^ YV)).symm
    have hpLo_lt : pLo < 2 ^ YV := Nat.mod_lt _ h2YV
    set sLoRaw := pLo + qLo
    set sLo := sLoRaw % 2 ^ YV
    set sHi := pHi + qHi + sLoRaw / 2 ^ YV
    have hsLo_lt : sLo < 2 ^ YV := Nat.mod_lt _ h2YV
    have hPQ : P + Q = sLo + sHi * 2 ^ YV := by
      have hsl : sLoRaw = sLo + (sLoRaw / 2 ^ YV) * 2 ^ YV := by
        rw [Nat.mul_comm]; exact (Nat.mod_add_div sLoRaw (2 ^ YV)).symm
      have hsr : sLoRaw = pLo + qLo := rfl
      dsimp only [sHi]; rw [Nat.add_mul, Nat.add_mul]; linarith
    set hiLo := sLo / 2 + (sHi % 2) * 2 ^ (YV - 1)
    set hiHi := sHi / 2
    have hhiLo_lt : hiLo < 2 ^ YV := by
      have h1 : sLo / 2 < 2 ^ (YV - 1) := by omega
      have h2 : sHi % 2 ≤ 1 := by omega
      dsimp only [hiLo]; nlinarith [Nat.two_pow_pos (YV - 1)]
    have hhi_eq : (P + Q) / 2 = hiLo + hiHi * 2 ^ YV := by
      rw [hPQ, h2YVm, show sHi * (2 * 2 ^ (YV - 1)) = (sHi * 2 ^ (YV - 1)) * 2 by ring,
          Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      have hs : sHi = sHi % 2 + 2 * (sHi / 2) := (Nat.mod_add_div sHi 2).symm
      dsimp only [hiLo, hiHi]
      calc sLo / 2 + sHi * 2 ^ (YV - 1)
          = sLo / 2 + (sHi % 2 + 2 * (sHi / 2)) * 2 ^ (YV - 1) := by conv_lhs => rw [hs]
        _ = sLo / 2 + sHi % 2 * 2 ^ (YV - 1) + sHi / 2 * (2 * 2 ^ (YV - 1)) := by ring
    have hhi_pair : (hiLo, hiHi) = ((P + Q) / 2 % 2 ^ YV, (P + Q) / 2 / 2 ^ YV) := by
      refine Prod.ext ?_ ?_
      · rw [hhi_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hhiLo_lt]
      · rw [hhi_eq, Nat.add_mul_div_right _ _ h2YV, Nat.div_eq_of_lt hhiLo_lt, Nat.zero_add]
    have hhi_le_P : (P + Q) / 2 ≤ P := by omega
    refine ⟨hhi_pair, ?_⟩
    by_cases hble : hiLo ≤ pLo
    · have hb : hiLo.ble pLo = true := Nat.ble_eq.mpr hble
      rw [hb]; simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have hhi_le : hiHi ≤ pHi := by
        by_contra! hgt
        have h1 : (pHi + 1) * 2 ^ YV ≤ hiHi * 2 ^ YV := Nat.mul_le_mul_right _ hgt
        have h2 : hiLo + hiHi * 2 ^ YV ≤ pLo + pHi * 2 ^ YV := by linarith
        linarith
      have hlo_eq : P - (P + Q) / 2 = (pLo - hiLo) + (pHi - hiHi) * 2 ^ YV := by
        have h1 : (pHi - hiHi) * 2 ^ YV + hiHi * 2 ^ YV = pHi * 2 ^ YV := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hhi_le]
        omega
      have hlo_lt : pLo - hiLo < 2 ^ YV := by omega
      refine Prod.ext ?_ ?_
      · rw [hlo_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_lt]
      · rw [hlo_eq, Nat.add_mul_div_right _ _ h2YV, Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
    · have hb : hiLo.ble pLo = false := Bool.eq_false_iff.mpr fun h => hble (Nat.le_of_ble_eq_true h)
      rw [hb]; simp only [Bool.not_false, eq_self, ite_true]
      have hlt : pLo < hiLo := by omega
      have hhi_lt : hiHi < pHi := by
        by_contra! hle
        have h1 : pHi * 2 ^ YV ≤ hiHi * 2 ^ YV := Nat.mul_le_mul_right _ hle
        have h2 : hiLo + hiHi * 2 ^ YV ≤ pLo + pHi * 2 ^ YV := by linarith
        linarith
      have hlo_lt : pLo + (2 ^ YV - 1 - hiLo) + 1 < 2 ^ YV := by omega
      have hlo_eq : P - (P + Q) / 2 = (pLo + (2 ^ YV - 1 - hiLo) + 1) + (pHi - hiHi - 1) * 2 ^ YV := by
        have h1 : (pHi - hiHi - 1) * 2 ^ YV + (hiHi + 1) * 2 ^ YV = pHi * 2 ^ YV := by
          rw [← Nat.add_mul, show pHi - hiHi - 1 + (hiHi + 1) = pHi by omega]
        rw [Nat.add_mul, Nat.one_mul] at h1
        have h2 : (pLo + (2 ^ YV - 1 - hiLo) + 1) + hiLo = pLo + 2 ^ YV := by omega
        omega
      refine Prod.ext ?_ ?_
      · rw [hlo_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_lt]
      · rw [hlo_eq, Nat.add_mul_div_right _ _ h2YV, Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
  have hland1 : ∀ u, Nat.land u 1 = u % 2 := fun u => by simpa only [pow_one] using land_two_pow_sub_one u 1
  have hms : ∀ x y, mulSplit YV (2 ^ YV - 1) H R (2 ^ H - 1) (2 ^ R - 1) x y = ((x * y) % 2 ^ YV, (x * y) / 2 ^ YV) :=
    fun x y => by simpa only [Nat.shiftRight_eq_div_pow] using mulSplit_spec (x := x) (y := y) hYV
  unfold zdR_split zdR
  cases isSq with
  | true =>
    simp only [eq_self, ite_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
      bindN_eq, Zg, ZN, Zh, KH, ZP, Qv, hms, Kg, land_two_pow_sub_one, hland1,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, pow_one]
    have hd_le : (if (!A1.ble A0) = true then A1 - A0 else A0 - A1) ≤ A0 + A1 := by split_ifs <;> omega
    have hQP : (if (!A1.ble A0) = true then A1 - A0 else A0 - A1) * (if (!A1.ble A0) = true then A1 - A0 else A0 - A1) ≤ (A0 + A1) * (A0 + A1) :=
      Nat.mul_le_mul hd_le hd_le
    have hda_eq : (if A1.ble A0 = true then A0 - A1 else A1 - A0) = (if (!A1.ble A0) = true then A1 - A0 else A0 - A1) := by
      cases A1.ble A0 <;> rfl
    rw [hda_eq]
    have hst := hstep ((A0 + A1) * (A0 + A1)) ((if (!A1.ble A0) = true then A1 - A0 else A0 - A1) * (if (!A1.ble A0) = true then A1 - A0 else A0 - A1)) hQP
    exact Prod.ext hst.1 hst.2
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and,
      bindN_eq, Zg, ZN, Zh, KH, ZP, Qv, hms, Kg, land_two_pow_sub_one, hland1,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, pow_one]
    have hdA_le : (if (!A1.ble A0) = true then A1 - A0 else A0 - A1) ≤ A0 + A1 := by split_ifs <;> omega
    have hdB_le : (if (!B1.ble B0) = true then B1 - B0 else B0 - B1) ≤ B0 + B1 := by split_ifs <;> omega
    have hQP : (if (!A1.ble A0) = true then A1 - A0 else A0 - A1) * (if (!B1.ble B0) = true then B1 - B0 else B0 - B1) ≤ (A0 + A1) * (B0 + B1) :=
      Nat.mul_le_mul hdA_le hdB_le
    have hst := hstep ((A0 + A1) * (B0 + B1)) ((if (!A1.ble A0) = true then A1 - A0 else A0 - A1) * (if (!B1.ble B0) = true then B1 - B0 else B0 - B1)) hQP
    by_cases hneg : ((!A1.ble A0) != (!B1.ble B0)) = true
    · simp only [hneg, eq_self, ite_true]
      exact Prod.ext hst.2 hst.1
    · have hf : ((!A1.ble A0) != (!B1.ble B0)) = false := Bool.eq_false_iff.mpr hneg
      simp only [hf, Bool.false_eq_true, ite_false]
      exact Prod.ext hst.1 hst.2

noncomputable def Vz_k (W M N S Lc : ℕ) (isSq : Bool) (xs ys : List ℕ) : List ℕ :=
  let st := Nat.mul S W
  let P := Nat.sub (Nat.mul 2 N) 1
  let YV := Nat.mul (Nat.mul M P) st
  let H := Nat.div YV 2
  let R := Nat.sub YV H
  let nSt := Nat.mul N st
  let ZJ := Nat.mul Lc W
  let blk := Nat.mul M N
  zb (Nat.sub (Nat.shiftLeft 1 YV) 1) fun Vm =>
  zb (Nat.sub (Nat.shiftLeft 1 H) 1) fun mH =>
  zb (Nat.sub (Nat.shiftLeft 1 R) 1) fun mR =>
  zb (Fu st M N) fun J3 =>
  zb (Yi st M N (xs.take blk)) fun A0 =>
  zb (Yi st M N (xs.drop blk)) fun A1 =>
  zb (if isSq then A0 else Yi st M N (ys.take blk)) fun B0 =>
  zb (if isSq then A1 else Yi st M N (ys.drop blk)) fun B1 =>
  match zdR_split YV Vm H R mH mR A0 A1 B0 B1 isSq with
  | ((s01_lo, s01_hi), (cr_lo, cr_hi)) =>
    zb (Nat.add s01_lo cr_hi) fun u0 =>
    zb (Nat.add s01_hi cr_lo) fun u1 =>
    zb (Pj N nSt J3 u0 u0) fun r0 =>
    zb (Pj N nSt J3 u1 u1) fun r1 =>
    zb (Nat.shiftRight Vm (Nat.sub YV ZJ)) fun QF =>
    zF (FT (Nat.mul P st) M YV Vm) fun ms =>
    KL st QF M N ms r0 ++ KL st QF M N ms r1

noncomputable def ZZ_k (W M N S Lc : ℕ) (isSq : Bool) (xs ys : List ℕ) : List ℕ :=
  let st := Nat.mul S W
  let P := Nat.sub (Nat.mul 2 N) 1
  let YV := Nat.mul (Nat.mul M P) st
  let H := Nat.div YV 2
  let R := Nat.sub YV H
  let nSt := Nat.mul N st
  let ZJ := Nat.mul Lc W
  let blk := Nat.mul M N
  zb (Nat.sub (Nat.shiftLeft 1 YV) 1) fun Vm =>
  zb (Nat.sub (Nat.shiftLeft 1 H) 1) fun mH =>
  zb (Nat.sub (Nat.shiftLeft 1 R) 1) fun mR =>
  zb (Fu st M N) fun J3 =>
  zb (Yi st M N (xs.take blk)) fun A0 =>
  zb (Yi st M N (xs.drop blk)) fun A1 =>
  zb (if isSq then A0 else Yi st M N (ys.take blk)) fun B0 =>
  zb (if isSq then A1 else Yi st M N (ys.drop blk)) fun B1 =>
  match zdR_split YV Vm H R mH mR A0 A1 B0 B1 isSq with
  | ((s01_lo, s01_hi), (cr_lo, cr_hi)) =>
    zb (Nat.add s01_lo s01_hi) fun w0 =>
    zb (Nat.add cr_lo cr_hi) fun w1 =>
    zb (Pj N nSt J3 w0 w0) fun r0 =>
    zb (Pj N nSt J3 w1 w1) fun r1 =>
    zb (Nat.shiftRight Vm (Nat.sub YV ZJ)) fun QF =>
    zF (FT (Nat.mul P st) M YV Vm) fun ms =>
    KL st QF M N ms r0 ++ KL st QF M N ms r1

theorem Vz_k_eq_Vz {W M N S Lc : ℕ} {isSq : Bool} {xs ys : List ℕ}
    (hW : 0 < W) (hM : 0 < M) (hN : 0 < N) (hS : 0 < S) :
    Vz_k W M N S Lc isSq xs ys = Vz W M N S Lc isSq xs ys := by
  have hYV : 0 < M * (2 * N - 1) * (S * W) := Nat.mul_pos (Nat.mul_pos hM (by omega)) (Nat.mul_pos hS hW)
  unfold Vz_k Vz
  simp only [bindN_eq, E1, Kg, Zg, ZN, Zh, KH, ZP, Qv, Nat.one_shiftLeft]
  rw [zdR_split_spec hYV]
  simp only [land_two_pow_sub_one]

theorem ZZ_k_eq_ZZ {W M N S Lc : ℕ} {isSq : Bool} {xs ys : List ℕ}
    (hW : 0 < W) (hM : 0 < M) (hN : 0 < N) (hS : 0 < S) :
    ZZ_k W M N S Lc isSq xs ys = ZZ W M N S Lc isSq xs ys := by
  have hYV : 0 < M * (2 * N - 1) * (S * W) := Nat.mul_pos (Nat.mul_pos hM (by omega)) (Nat.mul_pos hS hW)
  unfold ZZ_k ZZ Iv
  simp only [bindN_eq, E1, Kg, Zg, ZN, Zh, KH, ZP, Qv, Nat.one_shiftLeft]
  rw [zdR_split_spec hYV]
  simp only [land_two_pow_sub_one]

theorem VL64_k {q s W ka kb La Lb Lc M N S g1 g2 : ℕ} {idxA : zf B ka → ℕ} {idxB : zf B kb → ℕ}
    {isSq : Bool} {res xs ys : List ℕ}
    (hv : JA q (2 * M) N g1 g2 res = true)
    (hx : zS q s idxA La res xs) (hy : zS q s idxB Lb res ys)
    (hA : ∀ a i, i < La → zi q B idxA a i < 2 ^ zV s)
    (hB : ∀ a i, i < Lb → zi q B idxB a i < 2 ^ zV s)
    (hC : ∀ a i, i < Lc → zi q B (Vl idxA idxB) a i < 2 ^ zV s)
    (hLa : Lc ≤ La ∨ ∀ a i, La ≤ i → zi q B idxA a i = 0)
    (hLb : Lc ≤ Lb ∨ ∀ a i, Lb ≤ i → zi q B idxB a i = 0)
    (hsq : isSq = true → ys = xs) (hc : F7_64 q s W M N La Lb Lc S = true) :
    zS q s (Vl idxA idxB) Lc res (Vz_k W M N S Lc isSq xs ys) := by
  obtain ⟨_, _, _, hW, hM1, hN1, _, _, _, hS, _⟩ := zbp64 hc
  have hWpos : 0 < W := by rw [hW]; unfold zV; split_ifs <;> decide
  rw [Vz_k_eq_Vz hWpos (by omega) (by omega) (by omega)]
  exact VL64 hv hx hy hA hB hC hLa hLb hsq hc

theorem Z5_64_k {q s W ka kb La Lb Lc M N S h0 g1 g2 : ℕ} {idxA : zf B ka → ℕ} {idxB : zf B kb → ℕ}
    {isSq : Bool} {res xs ys : List ℕ}
    (hv : Ku q M N h0 g1 g2 res = true)
    (hx : zS q s idxA La res xs) (hy : zS q s idxB Lb res ys)
    (hA : ∀ a i, i < La → zi q B idxA a i < 2 ^ zV s)
    (hB : ∀ a i, i < Lb → zi q B idxB a i < 2 ^ zV s)
    (hC : ∀ a i, i < Lc → zi q B (Vl idxA idxB) a i < 2 ^ zV s)
    (hLa : Lc ≤ La ∨ ∀ a i, La ≤ i → zi q B idxA a i = 0)
    (hLb : Lc ≤ Lb ∨ ∀ a i, Lb ≤ i → zi q B idxB a i = 0)
    (hsq : isSq = true → ys = xs) (hc : F7_64 q s W M N La Lb Lc S = true) :
    zS q s (Vl idxA idxB) Lc res (ZZ_k W M N S Lc isSq xs ys) := by
  obtain ⟨_, _, _, hW, hM1, hN1, _, _, _, hS, _⟩ := zbp64 hc
  have hWpos : 0 < W := by rw [hW]; unfold zV; split_ifs <;> decide
  rw [ZZ_k_eq_ZZ hWpos (by omega) (by omega) (by omega)]
  exact Z5_64 hv hx hy hA hB hC hLa hLb hsq hc

theorem Ji64 {q s W ka kb La Lb Lc M N S h1 h2 g1 g2 : ℕ} {idxA : zf B ka → ℕ} {idxB : zf B kb → ℕ}
    {isSq : Bool} {res xs ys : List ℕ}
    (hv : EX q M N h1 h2 g1 g2 res = true)
    (hx : zS q s idxA La res xs) (hy : zS q s idxB Lb res ys)
    (hA : ∀ a i, i < La → zi q B idxA a i < 2 ^ zV s)
    (hB : ∀ a i, i < Lb → zi q B idxB a i < 2 ^ zV s)
    (hC : ∀ a i, i < Lc → zi q B (Vl idxA idxB) a i < 2 ^ zV s)
    (hLa : Lc ≤ La ∨ ∀ a i, La ≤ i → zi q B idxA a i = 0)
    (hLb : Lc ≤ Lb ∨ ∀ a i, Lb ≤ i → zi q B idxB a i = 0)
    (hsq : isSq = true → ys = xs) (hc : F7_64 q s W M N La Lb Lc S = true) :
    zS q s (Vl idxA idxB) Lc res (VY W M N S Lc isSq xs ys) := by
  obtain ⟨hq1, _, _, hW, hM1, hN1, hM2, hN2, h4MN, hS, Vv⟩ := zbp64 hc; subst hW
  exact zuf hq1 hM1 hN1 hM2 hN2 h4MN hA hB hC hLa hLb hS Vv hsq hv hx hy

theorem zaU64 {q s W ka kb La Lb Lc M N S g1 g2 : ℕ} {idxA : zf B ka → ℕ} {idxB : zf B kb → ℕ}
    {isSq : Bool} {res xs ys : List ℕ}
    (hv : zeh q M N g1 g2 res = true)
    (hx : zS q s idxA La res xs) (hy : zS q s idxB Lb res ys)
    (hA : ∀ a i, i < La → zi q B idxA a i < 2 ^ zV s)
    (hB : ∀ a i, i < Lb → zi q B idxB a i < 2 ^ zV s)
    (hC : ∀ a i, i < Lc → zi q B (Vl idxA idxB) a i < 2 ^ zV s)
    (hLa : Lc ≤ La ∨ ∀ a i, La ≤ i → zi q B idxA a i = 0)
    (hLb : Lc ≤ Lb ∨ ∀ a i, Lb ≤ i → zi q B idxB a i = 0)
    (hsq : isSq = true → ys = xs) (hc : F7_64 q s W M N La Lb Lc S = true) :
    zS q s (Vl idxA idxB) Lc res (Fq W M N S Lc isSq xs ys) := by
  obtain ⟨hq1, _, _, hW, hM1, hN1, hM2, hN2, h4MN, hS, Vv⟩ := zbp64 hc; subst hW
  exact zud hq1 hM1 hN1 hM2 hN2 h4MN hA hB hC hLa hLb hS Vv hsq hv hx hy

theorem zY64 : zW = 2 ^ (3 * 26) - 1 := by decide +kernel
theorem zZ64 : zX = (2 ^ (3 * 26) - 1) * (2 ^ (3 * 26) - 1) := by decide +kernel
theorem V6_64 : V0 = 2 ^ (3 * 27) - 1 := by decide +kernel
theorem V7_64 : V1 = (2 ^ (3 * 27) - 1) * (2 ^ (3 * 27) - 1) := by decide +kernel

theorem zk7_64 {W P3 L : ℕ} (hW : 0 < W) (hLP : L ≤ 3 * P3)
    (f : ℕ → ℕ) (hf : ∀ i < L, f i < 2 ^ W) :
    let g : ℕ → ℕ := fun i => if i < L then f i else 0
    zf2 W (2 * W) (Nat.mul (zm (3 * W) P3) (Nat.sub (Nat.shiftLeft 1 W) 1)) (word (2 ^ W) L f) =
      (word (2 ^ (3 * W)) P3 (fun t => g (3 * t)),
       word (2 ^ (3 * W)) P3 (fun t => g (3 * t + 1)),
       word (2 ^ (3 * W)) P3 (fun t => g (3 * t + 2))) := by
  intro g
  have hg : ∀ i, g i < 2 ^ W := fun i => by dsimp only [g]; split_ifs with h; exact hf i h; exact Nat.two_pow_pos W
  have hpad : word (2 ^ W) L f = word (2 ^ (3 * W)) P3 (fun t => g (3 * t) + g (3 * t + 1) * 2 ^ W + g (3 * t + 2) * 2 ^ (2 * W)) := by
    rw [Z9 hLP, show 3 * P3 = P3 * 3 by ring, zgc (2 ^ W) 3 P3 g, ← pow_mul, show W * 3 = 3 * W by ring]
    refine zT fun t _ => ?_
    simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.add_zero,
      pow_zero, pow_one, Nat.mul_one, ← pow_mul, show W * 2 = 2 * W by ring, show t * 3 = 3 * t by ring]
    simp only [Nat.mul_zero, pow_zero, Nat.mul_one]
  have hblk_lt : ∀ t < P3, g (3 * t) + g (3 * t + 1) * 2 ^ W + g (3 * t + 2) * 2 ^ (2 * W) < 2 ^ (3 * W) := fun t _ => by
    have h0 := hg (3 * t); have h1 := hg (3 * t + 1); have h2 := hg (3 * t + 2)
    have hp2 : 2 ^ (2 * W) = 2 ^ W * 2 ^ W := by rw [two_mul, pow_add]
    have hp3 : 2 ^ (3 * W) = 2 ^ W * 2 ^ (2 * W) := by rw [← pow_add, show W + 2 * W = 3 * W by omega]
    nlinarith
  have VP : Nat.mul (zm (3 * W) P3) (Nat.sub (Nat.shiftLeft 1 W) 1) =
      word (2 ^ (3 * W)) P3 (fun _ => 2 ^ W - 1) := by
    rw [Zh, ZN, ZP, Nat.one_shiftLeft, QG (3 * W) P3 (by omega), ZQ]
    exact zT fun _ _ => Nat.one_mul _
  unfold zf2; simp only [bindN_eq, Qy, Qv, hpad, VP]
  have hp2 : 2 ^ (2 * W) = 2 ^ W * 2 ^ W := by rw [two_mul, pow_add]
  have h0 := VT (w := 3 * W) (n := P3) (s := 0) (k := W) (by omega) (by omega) _ hblk_lt
  have h1 := VT (w := 3 * W) (n := P3) (s := W) (k := W) (by omega) (by omega) _ hblk_lt
  have h2 := VT (w := 3 * W) (n := P3) (s := 2 * W) (k := W) (by omega) (by omega) _ hblk_lt
  simp only [Nat.shiftRight_zero] at h0
  rw [h0, h1, h2]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine zT fun t _ => ?_
    rw [show g (3 * t) + g (3 * t + 1) * 2 ^ W + g (3 * t + 2) * 2 ^ (2 * W) =
        g (3 * t) + 2 ^ W * (g (3 * t + 1) + g (3 * t + 2) * 2 ^ W) by rw [hp2]; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg _)]
  · refine zT fun t _ => ?_
    rw [Nat.shiftRight_eq_div_pow,
      show g (3 * t) + g (3 * t + 1) * 2 ^ W + g (3 * t + 2) * 2 ^ (2 * W) =
        g (3 * t) + 2 ^ W * (g (3 * t + 1) + g (3 * t + 2) * 2 ^ W) by rw [hp2]; ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos W), Nat.div_eq_of_lt (hg _), Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hg _)]
  · refine zT fun t _ => ?_
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (2 * W)),
      Nat.div_eq_of_lt (by have := hg (3 * t); have := hg (3 * t + 1); rw [hp2]; nlinarith),
      Nat.zero_add, Nat.mod_eq_of_lt (hg _)]

theorem zui64 {W W2 b3m1 J7 Uo P3 L : ℕ} (hW1 : 26 ≤ W) (hW2 : W ≤ 27)
    (I8 : W2 = 2 * W) (hb1 : b3m1 = 2 ^ (3 * W) - 1) (hb2 : J7 = (2 ^ (3 * W) - 1) * (2 ^ (3 * W) - 1))
    (VP : Uo = Nat.mul (zm (3 * W) P3) (Nat.sub (Nat.shiftLeft 1 W) 1))
    (hP3 : P3 ≤ 255268) (hLP : L ≤ 3 * P3)
    (f : ℕ → ℕ) (hf : ∀ i < L, f i < 2 ^ W) :
    ET W W2 b3m1 J7 Uo (word (2 ^ W) L f) = (∑ i ∈ range L, f i, ∑ i ∈ range L, i * f i) := by
  subst I8; subst hb1; subst hb2; subst VP
  let g : ℕ → ℕ := fun i => if i < L then f i else 0
  have hg : ∀ i, g i < 2 ^ W := fun i => by dsimp only [g]; split_ifs with h; exact hf i h; exact Nat.two_pow_pos W
  have hcap0 : ∀ r, ∑ t ∈ range P3, g (3 * t + r) < 2 ^ (3 * W) - 1 := fun r => by
    calc _ ≤ ∑ _t ∈ range P3, 2 ^ W := Finset.sum_le_sum fun t _ => (hg _).le
      _ = P3 * 2 ^ W := by simp
      _ < 2 ^ (3 * W) - 1 := by
        have h1 : P3 * 2 ^ W ≤ 255268 * 2 ^ 27 := Nat.mul_le_mul hP3 (Nat.pow_le_pow_right (by decide) hW2)
        have h2 : 255268 * 2 ^ 27 < 2 ^ (3 * 26) - 1 := by decide +kernel
        have h3 : 2 ^ (3 * 26) - 1 ≤ 2 ^ (3 * W) - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
        omega
  have hcap1 : ∀ r, ∑ t ∈ range P3, t * g (3 * t + r) < 2 ^ (3 * W) - 1 := fun r => by
    calc _ ≤ ∑ _t ∈ range P3, P3 * 2 ^ W := Finset.sum_le_sum fun t ht => Nat.mul_le_mul (Finset.mem_range.mp ht).le (hg _).le
      _ = P3 * (P3 * 2 ^ W) := by simp
      _ < 2 ^ (3 * W) - 1 := by
        have h1 : P3 * (P3 * 2 ^ W) ≤ 255268 * (255268 * 2 ^ 27) :=
          Nat.mul_le_mul hP3 (Nat.mul_le_mul hP3 (Nat.pow_le_pow_right (by decide) hW2))
        have h2 : 255268 * (255268 * 2 ^ 27) < 2 ^ (3 * 26) - 1 := by decide +kernel
        have h3 : 2 ^ (3 * 26) - 1 ≤ 2 ^ (3 * W) - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
        omega
  have hm0 := zaT (w := 3 * W) (L := P3) (by omega) (fun t => g (3 * t)) (hcap0 0) (hcap1 0)
  have hm1 := zaT (w := 3 * W) (L := P3) (by omega) (fun t => g (3 * t + 1)) (hcap0 1) (hcap1 1)
  have hm2 := zaT (w := 3 * W) (L := P3) (by omega) (fun t => g (3 * t + 2)) (hcap0 2) (hcap1 2)
  unfold ET; rw [zgs, zk7_64 (by omega) hLP f hf]
  simp only [bindN_eq, Kc, KH, Zg, Zh]; rw [hm0.1, hm0.2, hm1.1, hm1.2, hm2.1, hm2.2]
  have hsum_split : ∀ (n : ℕ) (h : ℕ → ℕ), ∑ i ∈ range (3 * n), h i =
      (∑ t ∈ range n, h (3 * t)) + (∑ t ∈ range n, h (3 * t + 1)) + (∑ t ∈ range n, h (3 * t + 2)) := by
    intro n h; induction n with
    | zero => simp
    | succ k ih =>
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
  have hpad_sum : ∀ (h : ℕ → ℕ), (∑ i ∈ range L, h i * f i) = ∑ i ∈ range (3 * P3), h i * g i := by
    intro h; rw [show 3 * P3 = L + (3 * P3 - L) by omega, Finset.sum_range_add]
    have hz : ∑ i ∈ range (3 * P3 - L), h (L + i) * g (L + i) = 0 :=
      Finset.sum_eq_zero fun i _ => by dsimp only [g]; rw [if_neg (by omega), Nat.mul_zero]
    rw [hz, Nat.add_zero]; exact Finset.sum_congr rfl fun i hi => by dsimp only [g]; rw [if_pos (Finset.mem_range.mp hi)]
  refine Prod.ext ?_ ?_
  · dsimp only; have h0 := hpad_sum (fun _ => 1); simp only [Nat.one_mul] at h0; rw [h0, hsum_split P3 g]; ring
  · dsimp only; have h1 := hpad_sum (fun i => i); rw [h1, hsum_split P3 (fun i => i * g i)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by ring

theorem zgT64 {W k q0 win : ℕ} (hW : 0 < W) (hk : k ≤ win)
    (f : ℕ → ℕ) (hf : ∀ i < win, f i < 2 ^ W) :
    zdj W k q0 (word (2 ^ W) win f) = (∑ t ∈ range k, f t, ∑ t ∈ range k, (q0 + t) * f t) := by
  unfold zdj; rw [bindN_eq]
  have Fd : Nat.land (word (2 ^ W) win f) (Nat.sub (Nat.shiftLeft 1 (Nat.mul k W)) 1) = word (2 ^ W) k f := by
    rw [show Nat.mul k W = Nat.mul W k from Nat.mul_comm _ _, K5 f hf]
    exact zT fun i hi => by rw [if_pos (by omega)]
  rw [Fd]
  have hgen : ∀ n ≤ k, ∀ s0 s1,
      zbB W q0 (Nat.sub (Nat.shiftLeft 1 W) 1) (word (2 ^ W) k f) n s0 s1 =
        (s0 + ∑ t ∈ range n, f t, s1 + ∑ t ∈ range n, (q0 + t) * f t) := by
    intro n; induction n with
    | zero => intro _ s0 s1; simp [zbB]
    | succ n ih =>
      intro hn s0 s1; unfold zbB
      have hv : Nat.land (Nat.shiftRight (word (2 ^ W) k f) (Nat.mul n W)) (Nat.sub (Nat.shiftLeft 1 W) 1) = f n := by
        have hl := Kp W k f (fun i hi => hf i (by omega)) (by omega : n < k)
        dsimp only [ZT] at hl
        rw [Qy, Qv, ZN, ZP, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, show Nat.mul n W = W * n by rw [Zh]; ring]
        exact hl
      rw [hv, ih (by omega), Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Zg, Zh]; exact Prod.ext (by ring) (by ring)
  simpa using hgen k le_rfl 0 0

theorem zf1_64 {W q0 L win Y4 : ℕ} (VP : Y4 = Nat.sub (Nat.shiftLeft 1 (Nat.mul W win)) 1)
    (f : ℕ → ℕ) (hf : ∀ i < L, f i < 2 ^ W) :
    IN W q0 Y4 (word (2 ^ W) L f) = word (2 ^ W) win (fun p => if q0 + p < L then f (q0 + p) else 0) := by
  subst VP; unfold IN
  rw [EY f hf, K5 _ (fun i hi => hf (q0 + i) (by omega))]
  exact zT fun p _ => by by_cases h : p < L - q0; rw [if_pos h, if_pos (by omega)]; rw [if_neg h, if_neg (by omega)]

theorem zf0_64 {W sh L win Y4 : ℕ} (VP : Y4 = Nat.sub (Nat.shiftLeft 1 (Nat.mul W win)) 1)
    (f : ℕ → ℕ) (hf : ∀ i < L, f i < 2 ^ W) :
    zcy W sh Y4 (word (2 ^ W) L f) = word (2 ^ W) win (fun p => if sh ≤ p ∧ p - sh < L then f (p - sh) else 0) := by
  subst VP; unfold zcy
  rw [Ft f, K5 _ (fun i hi => by split_ifs with h; exact Nat.two_pow_pos W; exact hf (i - sh) (by omega))]
  exact zT fun p _ => by
    by_cases h1 : p < sh + L
    · rw [if_pos h1]; by_cases h2 : p < sh; rw [if_pos h2, if_neg (by omega)]; rw [if_neg h2, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

theorem zum64 {q c k : ℕ} (hc : 1 ≤ c) (idx : zf B k → ℕ) (a q0c : ℕ) :
    (∑ t ∈ range q0c, zi q B idx a t = ∑ i ∈ range (c * q0c), zi q B (zq c idx) a i) ∧
    (c * ∑ t ∈ range q0c, t * zi q B idx a t = ∑ i ∈ range (c * q0c), i * zi q B (zq c idx) a i) := by
  have hsplit : ∀ (g : ℕ → ℕ), ∑ i ∈ range (c * q0c), g i = ∑ t ∈ range q0c, ∑ r ∈ range c, g (t * c + r) := by
    intro g; induction q0c with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]; congr 1; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm]
  constructor
  · rw [hsplit]; refine Finset.sum_congr rfl fun t _ => ?_
    symm; rw [Finset.sum_eq_single 0]
    · rw [Nat.add_zero, KA hc, Nat.mul_mod_left, if_pos rfl, Nat.mul_div_cancel _ (by omega)]
    · intro r hr hne; have hrlt := Finset.mem_range.mp hr
      rw [KA hc, show (t * c + r) % c = r by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt], if_neg hne]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  · rw [hsplit, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
    symm; rw [Finset.sum_eq_single 0]
    · rw [Nat.add_zero, KA hc, Nat.mul_mod_left, if_pos rfl, Nat.mul_div_cancel _ (by omega)]; ring
    · intro r hr hne; have hrlt := Finset.mem_range.mp hr
      rw [KA hc, show (t * c + r) % c = r by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt], if_neg hne, Nat.mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

theorem zrs64 {q s c W W2 b3m1 J7 Uo IG dWin winC IF mq P3 k w Lc qm win : ℕ}
    {idx : zf B k → ℕ} {res cs : List ℕ}
    (hc1 : 1 ≤ c) (hWs : W = zV s) (hW1 : 26 ≤ W) (hW2 : W ≤ 27) (I8 : W2 = 2 * W)
    (hb1 : b3m1 = 2 ^ (3 * W) - 1) (hb2 : J7 = (2 ^ (3 * W) - 1) * (2 ^ (3 * W) - 1))
    (hmask3 : Uo = Nat.mul (zm (3 * W) P3) (Nat.sub (Nat.shiftLeft 1 W) 1))
    (hmaskWin : IG = Nat.sub (Nat.shiftLeft 1 (Nat.mul W win)) 1)
    (hmaskWinC : IF = Nat.sub (Nat.shiftLeft 1 (Nat.mul W winC)) 1)
    (hmq : mq = Nat.sub (Nat.shiftLeft 1 (Nat.mul (qm / c) W)) 1)
    (hP3 : P3 ≤ 255268) (hq0P : qm / c ≤ 3 * P3) (hqmL : qm + w ≤ c * Lc)
    (hwinC_pow : winC ≤ 2 ^ dWin) (hrem_win : qm % c + win ≤ winC * c) (hw_win : w ≤ win)
    (YX : ∀ a i, i < Lc → zi q B idx a i < 2 ^ zV s)
    (hc : zS q s idx Lc res cs) :
    Zt q s k w (zq c idx) (c * Lc) qm win res
      (zI s c W W2 b3m1 J7 Uo IG dWin IF k w qm mq cs) := by
  subst hWs; set W := zV s
  have KE : 0 < W := by omega
  set q0c := qm / c; set rem := qm % c
  have hqm_eq : c * q0c + rem = qm := Nat.div_add_mod qm c
  have hq0c_le : q0c ≤ Lc := Nat.le_of_mul_le_mul_left (by omega : c * q0c ≤ c * Lc) (by omega)
  have hpre_pair : ∀ (a : ℕ) (wkA wk : ℕ) (winA : ℕ) (gA : ℕ → ℕ),
      rem ≤ winA → (∀ j < winA, gA j < 2 ^ W) →
      (∀ j < rem, gA j = if c * q0c + j < c * Lc then zi q B (zq c idx) a (c * q0c + j) else 0) →
      wkA = word (2 ^ W) winA gA →
      wk = word (2 ^ W) win (fun p => if qm + p < c * Lc then zi q B (zq c idx) a (qm + p) else 0) →
      zdi s c W W2 b3m1 J7 Uo k w qm q0c rem mq (word (2 ^ W) Lc (zi q B idx a)) wkA wk =
        (∑ i ∈ range qm, (k * origin + s * i) * zi q B (zq c idx) a i,
         ∑ i ∈ range (qm + w), (k * origin + w * s + s * i) * zi q B (zq c idx) a i) := by
    intro a wkA wk winA gA hremA hgA_fit hgA_eq hwkA hwk
    have hfitF : ∀ i < c * Lc, zi q B (zq c idx) a i < 2 ^ W := fun i hi => by
      rw [KA hc1]; split_ifs
      · exact YX a (i / c) ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [Nat.mul_comm]))
      · exact Nat.two_pow_pos W
    have hmask' : Nat.land (word (2 ^ W) Lc (zi q B idx a)) mq = word (2 ^ W) q0c (zi q B idx a) := by
      rw [hmq, show Nat.mul q0c W = Nat.mul W q0c from Nat.mul_comm _ _, K5 _ (YX a)]
      exact zT fun i hi => by rw [if_pos (by omega)]
    unfold zdi
    rw [Kg, hmask', zui64 hW1 hW2 I8 hb1 hb2 hmask3 hP3 hq0P _ (fun i hi => YX a i (by omega)),
        Kg, hwkA, zgT64 KE hremA gA hgA_fit,
        Kg, hwk, zgT64 KE hw_win _ (fun p _ => by split_ifs with h; exact hfitF _ h; exact Nat.two_pow_pos W)]
    simp only [bindN_eq, Zg, Zh]
    have hrf := zum64 (q := q) hc1 idx a q0c
    have hr0 : ∑ t ∈ range rem, gA t = ∑ t ∈ range rem, zi q B (zq c idx) a (c * q0c + t) :=
      Finset.sum_congr rfl fun t ht => by have ht' := Finset.mem_range.mp ht; rw [hgA_eq t ht', if_pos (by omega)]
    have hr1 : ∑ t ∈ range rem, (c * q0c + t) * gA t = ∑ t ∈ range rem, (c * q0c + t) * zi q B (zq c idx) a (c * q0c + t) :=
      Finset.sum_congr rfl fun t ht => by have ht' := Finset.mem_range.mp ht; rw [hgA_eq t ht', if_pos (by omega)]
    have he0 : ∑ t ∈ range w, (if qm + t < c * Lc then zi q B (zq c idx) a (qm + t) else 0) =
        ∑ t ∈ range w, zi q B (zq c idx) a (qm + t) :=
      Finset.sum_congr rfl fun t ht => by rw [if_pos (by have := Finset.mem_range.mp ht; omega)]
    have he1 : ∑ t ∈ range w, (qm + t) * (if qm + t < c * Lc then zi q B (zq c idx) a (qm + t) else 0) =
        ∑ t ∈ range w, (qm + t) * zi q B (zq c idx) a (qm + t) :=
      Finset.sum_congr rfl fun t ht => by rw [if_pos (by have := Finset.mem_range.mp ht; omega)]
    rw [hrf.1, hrf.2, hr0, hr1, he0, he1,
        ← Finset.sum_range_add (f := zi q B (zq c idx) a),
        ← Finset.sum_range_add (f := fun i => i * zi q B (zq c idx) a i), hqm_eq,
        ← Finset.sum_range_add (f := zi q B (zq c idx) a),
        ← Finset.sum_range_add (f := fun i => i * zi q B (zq c idx) a i)]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · dsimp only; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  unfold zI
  by_cases hc_eq : c = 1
  · subst hc_eq; simp only [Nat.beq_refl, ↓reduceIte]
    refine ⟨by rw [List.length_map, hc.1], fun i hi => ?_⟩
    have hi_cs : i < cs.length := by rw [hc.1]; exact hi
    simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi_cs, Option.map_some, Option.getD_some, bindN_eq, Kg]
    have hcs_i : cs[i] = word (2 ^ W) Lc (zi q B idx (res.getD i 0)) := by
      have h := hc.2 i hi; simpa only [List.getD, List.getElem?_eq_getElem hi_cs, Option.getD_some] using h
    have hwk : IN W qm IG cs[i] =
        word (2 ^ W) win (fun p => if qm + p < 1 * Lc then zi q B (zq 1 idx) (res.getD i 0) (qm + p) else 0) := by
      rw [hcs_i, zf1_64 hmaskWin _ (YX (res.getD i 0))]
      refine zT fun p _ => by simp only [Nat.one_mul, KA (by decide : 1 ≤ 1), Nat.mod_one, ↓reduceIte, Nat.div_one]
    have hrem0 : rem = 0 := Nat.mod_one qm; have hq0c1 : q0c = qm := Nat.div_one qm
    have hpre := hpre_pair (res.getD i 0)
      (word (2 ^ W) win (fun p => if qm + p < 1 * Lc then zi q B (zq 1 idx) (res.getD i 0) (qm + p) else 0))
      (word (2 ^ W) win (fun p => if qm + p < 1 * Lc then zi q B (zq 1 idx) (res.getD i 0) (qm + p) else 0)) win _
      (by rw [hrem0]; exact Nat.zero_le _)
      (fun p _ => by split_ifs with h; rw [KA (by decide : 1 ≤ 1), Nat.mod_one, if_pos rfl, Nat.div_one]; exact YX _ _ (by omega); exact Nat.two_pow_pos W)
      (fun j hj => by rw [hrem0] at hj; omega) rfl rfl
    rw [hrem0, hq0c1] at hpre; rw [hwk, hcs_i, hpre]; rfl
  · have hbn : Nat.beq c 1 = false := Bool.eq_false_iff.mpr fun h => hc_eq (Nat.eq_of_beq_eq_true h)
    rw [hbn, if_neg Bool.false_ne_true, zbk]
    refine ⟨by rw [List.length_map, hc.1], fun i hi => ?_⟩
    have hi_cs : i < cs.length := by rw [hc.1]; exact hi
    simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi_cs, Option.map_some, Option.getD_some, bindN_eq, Kg]
    have hcs_i : cs[i] = word (2 ^ W) Lc (zi q B idx (res.getD i 0)) := by
      have h := hc.2 i hi; simpa only [List.getD, List.getElem?_eq_getElem hi_cs, Option.getD_some] using h
    set a := res.getD i 0
    have hwkC : IN W q0c IF cs[i] =
        word (2 ^ W) (2 ^ dWin) (fun t => if t < winC ∧ q0c + t < Lc then zi q B idx a (q0c + t) else 0) := by
      rw [hcs_i, zf1_64 hmaskWinC _ (YX a), Z9 hwinC_pow]
      exact zT fun t _ => by by_cases h1 : t < winC <;> by_cases h2 : q0c + t < Lc <;> simp [h1, h2]
    let gA : ℕ → ℕ := fun j => if j < winC * c ∧ c * q0c + j < c * Lc then zi q B (zq c idx) a (c * q0c + j) else 0
    have hwkA : VI W (Nat.mul c W) (Q8 dWin W (Nat.mul c W)) (IN W q0c IF cs[i]) = word (2 ^ W) (2 ^ dWin * c) gA := by
      rw [hwkC, Zh, zaG KE hc1 _ (fun t _ => by split_ifs with h; exact YX a _ h.2; exact Nat.two_pow_pos W)]
      refine zT fun j _ => ?_; dsimp only [gA]; rw [KA hc1, Nat.mul_add_mod]
      by_cases Ye : j % c = 0
      · rw [if_pos Ye, if_pos Ye]
        have YW : (c * q0c + j) / c = q0c + j / c := by rw [Nat.mul_add_div (by omega)]
        have hlt1 : j / c < winC ↔ j < winC * c := Nat.div_lt_iff_lt_mul (by omega)
        have hlt2 : q0c + j / c < Lc ↔ c * q0c + j < c * Lc := by
          have hjc : c * (j / c) = j := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero Ye)
          constructor
          · intro h; have : c * (q0c + j / c) < c * Lc := Nat.mul_lt_mul_of_pos_left h (by omega); rw [Nat.mul_add, hjc] at this; exact this
          · intro h; rw [← hjc, ← Nat.mul_add] at h; exact Nat.lt_of_mul_lt_mul_left h
        simp only [YW, hlt1, hlt2]
      · rw [if_neg Ye, if_neg Ye]; split_ifs <;> rfl
    have hgA_fit : ∀ j < 2 ^ dWin * c, gA j < 2 ^ W := fun j _ => by
      dsimp only [gA]; split_ifs with h
      · rw [KA hc1]; split_ifs
        · exact YX a _ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm Lc c]; exact h.2))
        · exact Nat.two_pow_pos W
      · exact Nat.two_pow_pos W
    have hwk : IN W rem IG (VI W (Nat.mul c W) (Q8 dWin W (Nat.mul c W)) (IN W q0c IF cs[i])) =
        word (2 ^ W) win (fun p => if qm + p < c * Lc then zi q B (zq c idx) a (qm + p) else 0) := by
      rw [hwkA, zf1_64 hmaskWin gA hgA_fit]
      refine zT fun p hp => ?_
      have hp1 : rem + p < 2 ^ dWin * c := lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right c hwinC_pow)
      have hp2 : rem + p < winC * c := by omega
      rw [if_pos hp1]; dsimp only [gA]; rw [show c * q0c + (rem + p) = qm + p by omega]
      by_cases hl : qm + p < c * Lc; rw [if_pos ⟨hp2, hl⟩, if_pos hl]; rw [if_neg (fun h => hl h.2), if_neg hl]
    have hremA : rem ≤ 2 ^ dWin * c := le_trans (by omega : rem ≤ winC * c) (Nat.mul_le_mul_right c hwinC_pow)
    have hgA_eq : ∀ j < rem, gA j = if c * q0c + j < c * Lc then zi q B (zq c idx) a (c * q0c + j) else 0 := fun j hj => by
      dsimp only [gA]; have h1 : j < winC * c := by omega
      by_cases h2 : c * q0c + j < c * Lc; rw [if_pos ⟨h1, h2⟩, if_pos h2]; rw [if_neg (fun h => h2 h.2), if_neg h2]
    have hpre := hpre_pair a (word (2 ^ W) (2 ^ dWin * c) gA)
      (word (2 ^ W) win (fun p => if qm + p < c * Lc then zi q B (zq c idx) a (qm + p) else 0))
      (2 ^ dWin * c) gA hremA hgA_fit hgA_eq rfl rfl
    rw [KH, Kc, hwk, hwkA, hcs_i, hpre]; rfl

noncomputable def zgB64 (s c W W2 P3 dWin winC k w Lc qm q0c win : ℕ) : Bool :=
  Nat.ble 1 c && Nat.beq W (zV s) && Nat.ble 26 W && Nat.ble W 27 && Nat.beq W2 (2 * W) &&
  Nat.ble P3 255268 && Nat.ble (qm / c) (3 * P3) && Nat.ble (qm + w) (c * Lc) &&
  Nat.ble winC (2 ^ dWin) && Nat.ble (qm % c + win) (winC * c) && Nat.ble w win && Nat.beq q0c (qm / c)

theorem zM64 {q s c W W2 b3m1 J7 Uo IG dWin winC IF mq P3 k w Lc qm q0c win : ℕ}
    {idx : zf B k → ℕ} {res cs : List ℕ}
    (hb1 : b3m1 = 2 ^ (3 * W) - 1) (hb2 : J7 = (2 ^ (3 * W) - 1) * (2 ^ (3 * W) - 1))
    (hm3 : Uo = Nat.mul (zm (3 * W) P3) (Nat.sub (Nat.shiftLeft 1 W) 1))
    (hmW : IG = mSh W win) (hmWC : IF = mSh W winC) (hmq : mq = mSh q0c W)
    (YX : ∀ a i, i < Lc → zi q B idx a i < 2 ^ zV s)
    (hc : zS q s idx Lc res cs)
    (h : zgB64 s c W W2 P3 dWin winC k w Lc qm q0c win = true) :
    Zt q s k w (zq c idx) (c * Lc) qm win res
      (zI s c W W2 b3m1 J7 Uo IG dWin IF k w qm mq cs) := by
  unfold zgB64 at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  have hq0 : q0c = qm / c := Nat.eq_of_beq_eq_true h12; subst hq0
  exact zrs64 (Nat.le_of_ble_eq_true h1) (Nat.eq_of_beq_eq_true h2)
    (Nat.le_of_ble_eq_true h3) (Nat.le_of_ble_eq_true h4) (Nat.eq_of_beq_eq_true h5)
    hb1 hb2 hm3 hmW hmWC hmq (Nat.le_of_ble_eq_true h6) (Nat.le_of_ble_eq_true h7)
    (Nat.le_of_ble_eq_true h8) (Nat.le_of_ble_eq_true h9) (Nat.le_of_ble_eq_true h10)
    (Nat.le_of_ble_eq_true h11) YX hc


-- ============================================================
-- 3. Upper-bound short-sum bridge (zs1_hi, ztT_hi, zk1_hi)
-- ============================================================
theorem zlT64 (q k c : ℕ) (f : zf B k → ℕ) (S : Finset ℕ) (w : ℕ → ℕ) :
    ∑ i ∈ S, w i * zi q B f c i =
      ∑ t : zf B k, if f t ∈ S ∧ YQ t % q = c % q then w (f t) else 0 := by
  classical
  simp_rw [zi, Finset.mul_sum, mul_ite, mul_one, mul_zero]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hp : YQ t % q = c % q
  · by_cases hm : f t ∈ S
    · rw [if_pos ⟨hm, hp⟩, Finset.sum_eq_single (f t)]
      · rw [if_pos ⟨rfl, hp⟩]
      · intro i _ hne; rw [if_neg (fun h => hne h.1.symm)]
      · intro h; exact absurd hm h
    · rw [if_neg (fun h => hm h.1)]; apply Finset.sum_eq_zero; intro i hi; rw [if_neg (fun ⟨heq, _⟩ => hm (heq ▸ hi))]
  · rw [if_neg (fun h => hp h.2)]; apply Finset.sum_eq_zero; intro i _; rw [if_neg (fun h => hp h.2)]

theorem zs1_hi {s q k sl w c x j : ℕ} {f : zf B k → ℕ}
    (hs : 0 < s) (hB : 1 ≤ B) (hx : 0 < x)
    (hb : zH s 1 sl f) (hw : w = k + sl)
    (jl : (j : ℝ) / 49152 ≤ Real.log (x : ℝ)) (jh : Real.log (x : ℝ) < ((j : ℝ) + 1) / 49152) :
    let mass := ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q), Real.log (n : ℝ) * (K9 B ^ k) n
    (JR s q k w f c j : ℝ) / 49152 ≤ mass ∧ mass ≤ (JN s q k w f c j : ℝ) / 49152 := by
  classical
  subst hw; dsimp only
  rw [zlV q B k x c hB, JR, JN, zlT64, zlT64]
  have tuple_f_log (t : zf B k) :
      ((k * origin + s * f t : ℕ) : ℝ) / 49152 ≤ Real.log (YQ t : ℝ) ∧
      Real.log (YQ t : ℝ) ≤ ((k * origin + (k + sl) * s + s * f t : ℕ) : ℝ) / 49152 := by
    have hh := zee hs t; obtain ⟨h1, h2⟩ := hb t; rw [Nat.one_mul] at h1 h2
    have hloN : k * origin + s * f t ≤ k * origin + s * index (zc s) t := Nat.add_le_add_left (Nat.mul_le_mul_left s h1) _
    have hhiN : k * (origin + s) + s * index (zc s) t ≤ k * origin + (k + sl) * s + s * f t := by
      have : s * index (zc s) t ≤ s * (f t + sl) := Nat.mul_le_mul_left s h2; nlinarith
    have hloR : ((k * origin + s * f t : ℕ) : ℝ) ≤ ((k * origin + s * index (zc s) t : ℕ) : ℝ) := by exact_mod_cast hloN
    have hhiR : ((k * (origin + s) + s * index (zc s) t : ℕ) : ℝ) ≤ ((k * origin + (k + sl) * s + s * f t : ℕ) : ℝ) := by exact_mod_cast hhiN
    exact ⟨by linarith only [hh.1, hloR], by linarith only [hh.2, hhiR]⟩
  have transfer (t : zf B k) :
      (k * origin + (k + sl) * s + s * f t ≤ j → YQ t ≤ x) ∧ (YQ t ≤ x → k * origin + s * f t ≤ j) := by
    have hh := tuple_f_log t; have hp : (0 : ℝ) < YQ t := by exact_mod_cast zd3 t
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    constructor
    · intro H; have hr : ((k * origin + (k + sl) * s + s * f t : ℕ) : ℝ) ≤ j := by exact_mod_cast H
      exact_mod_cast (Real.log_le_log_iff hp hx').1 (by linarith only [hh.2, hr, jl])
    · intro H; have HL := Real.log_le_log hp (show (YQ t : ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr : (j : ℝ) + 1 ≤ ((k * origin + s * f t : ℕ) : ℝ) := by exact_mod_cast (show j + 1 ≤ k * origin + s * f t by omega)
      linarith only [hh.1, HL, jh, hr]
  have hmem_lo (i : ℕ) : i ∈ (if k * origin + (k + sl) * s ≤ j then range ((j - (k * origin + (k + sl) * s)) / s + 1) else ∅) ↔
      k * origin + (k + sl) * s + s * i ≤ j := by
    split_ifs with h
    · simp only [mem_range, Nat.lt_succ_iff]; rw [Nat.le_div_iff_mul_le hs, Nat.mul_comm i s]; omega
    · simp only [notMem_empty, false_iff]; intro hle; exact h (le_trans (Nat.le_add_right _ _) hle)
  have hmem_hi (i : ℕ) : i ∈ (if k * origin ≤ j then range ((j - k * origin) / s + 1) else ∅) ↔
      k * origin + s * i ≤ j := by
    split_ifs with h
    · simp only [mem_range, Nat.lt_succ_iff]; rw [Nat.le_div_iff_mul_le hs, Nat.mul_comm i s]; omega
    · simp only [notMem_empty, false_iff]; intro hle; exact h (le_trans (Nat.le_add_right _ _) hle)
  constructor
  · rw [Nat.cast_sum, Finset.sum_div]; apply Finset.sum_le_sum; intro t _; simp only [hmem_lo]
    by_cases H : k * origin + (k + sl) * s + s * f t ≤ j ∧ YQ t % q = c % q
    · rw [if_pos H, if_pos ⟨(transfer t).1 H.1, H.2⟩]; exact (tuple_f_log t).1
    · rw [if_neg H, Nat.cast_zero, zero_div]; split_ifs; exact Real.log_nonneg (by exact_mod_cast zd3 t); exact le_rfl
  · rw [Nat.cast_sum, Finset.sum_div]; apply Finset.sum_le_sum; intro t _; simp only [hmem_hi]
    by_cases H : YQ t ≤ x ∧ YQ t % q = c % q
    · rw [if_pos H, if_pos ⟨(transfer t).2 H.1, H.2⟩]; exact (tuple_f_log t).2
    · rw [if_neg H]; split_ifs; positivity; simp

theorem ztT64 {s q w4 w5 w6 w7 c x j : ℕ}
    {f4 : zf B 4 → ℕ} {f5 : zf B 5 → ℕ} {f6 : zf B 6 → ℕ} {f7 : zf B 7 → ℕ}
    (hs : 0 < s) (hB : 1 ≤ B) (hx : 0 < x)
    (hb4 : zH s 1 (w4 - 4) f4) (hw4 : 4 ≤ w4) (hb5 : zH s 1 (w5 - 5) f5) (hw5 : 5 ≤ w5)
    (hb6 : zH s 1 (w6 - 6) f6) (hw6 : 6 ≤ w6) (hb7 : zH s 1 (w7 - 7) f7) (hw7 : 7 ≤ w7)
    (jl : (j : ℝ) / 49152 ≤ Real.log (x : ℝ)) (jh : Real.log (x : ℝ) < ((j : ℝ) + 1) / 49152) :
    Boxes.Contains (VX s q w4 w5 w6 w7 f4 f5 f6 f7 c j)
      ((420 * 49152 : ℝ) * ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q), WheelCert.short B n) := by
  let filt := (range (x + 1)).filter (fun n => n % q = c % q)
  let v := fun m : ℕ => ∑ n ∈ filt, Real.log (n : ℝ) * (K9 B ^ (m + 1)) n
  have ZM : (∑ n ∈ filt, WheelCert.short B n) = ∑ m ∈ range 7, ((-1 : ℝ) ^ m / ((m : ℝ) + 1)) * v m := by
    unfold WheelCert.short; simp only [v, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
  rw [ZM, Finset.mul_sum]; apply Boxes.sum_ok; intro m hm; have hlt : m < 7 := mem_range.mp hm
  have hbox_fine (k : ℕ) : Boxes.Contains (EL s q B k c j) (49152 * ∑ n ∈ filt, Real.log (n : ℝ) * (K9 B ^ k) n) := by
    have hr := zs3 (s := s) (q := q) (B := B) (k := k) (c := c) hs hB hx jl jh
    simp only [Boxes.Contains, EL, Int.cast_natCast]; constructor <;> linarith only [hr.1, hr.2]
  have hbox_idx (k w : ℕ) (f : zf B k → ℕ) (hb : zH s 1 (w - k) f) (hw : k ≤ w) :
      Boxes.Contains (FX s q k w f c j) (49152 * ∑ n ∈ filt, Real.log (n : ℝ) * (K9 B ^ k) n) := by
    have hr := zs1_hi (s := s) (q := q) (k := k) (sl := w - k) (w := w) (c := c) (f := f) hs hB hx hb (by omega) jl jh
    simp only [Boxes.Contains, FX, Int.cast_natCast]; constructor <;> linarith only [hr.1, hr.2]
  interval_cases m
  · convert Boxes.times_ok (coeff 0) (hbox_fine 1) using 1; norm_num [coeff, v]; ring
  · convert Boxes.times_ok (coeff 1) (hbox_fine 2) using 1; norm_num [coeff, v]; ring
  · convert Boxes.times_ok (coeff 2) (hbox_fine 3) using 1; norm_num [coeff, v]; ring
  · convert Boxes.times_ok (coeff 3) (hbox_idx 4 w4 f4 hb4 hw4) using 1; norm_num [coeff, v]; ring
  · convert Boxes.times_ok (coeff 4) (hbox_idx 5 w5 f5 hb5 hw5) using 1; norm_num [coeff, v]; ring
  · convert Boxes.times_ok (coeff 5) (hbox_idx 6 w6 f6 hb6 hw6) using 1; norm_num [coeff, v]; ring
  · convert Boxes.times_ok (coeff 6) (hbox_idx 7 w7 f7 hb7 hw7) using 1; norm_num [coeff, v]; ring

theorem zmU64 {j1 j2 : ℕ} (h12 : j1 ≤ j2) (h2 : j2 ≤ 1378559) :
    Tiles.edge j1 ≤ Tiles.edge j2 := by
  have hpos2 : 0 < Tiles.edge j2 := by
    by_contra! h0; have hz : Tiles.edge j2 = 0 := by omega
    by_cases hj : 0 < j2
    · have hgt : Tiles.edge 0 ≤ Tiles.edge j2 := by
        by_contra! hlt
        have hle := (TilesChecked.cutoff h2 (by omega : 0 < Tiles.edge j2 + 1)).mp (by omega)
        have h0' : YP 1 = 0 := by unfold YP; simp
        rw [hz, Nat.zero_add, h0'] at hle; omega
      have he0 : 0 < Tiles.edge 0 := by rw [← edgeFast_eq]; decide +kernel
      omega
    · have : j2 = 0 := by omega
      subst this; exact absurd hz (by rw [← edgeFast_eq]; decide +kernel)
  exact (TilesChecked.cutoff (by omega) hpos2).mpr (h12.trans ((TilesChecked.cutoff h2 hpos2).mp le_rfl))

theorem zk1_hi {s q w4 w5 w6 w7 a j : ℕ}
    {f4 : zf B 4 → ℕ} {f5 : zf B 5 → ℕ} {f6 : zf B 6 → ℕ} {f7 : zf B 7 → ℕ}
    (hs : 0 < s)
    (hb4 : zH s 1 (w4 - 4) f4) (hw4 : 4 ≤ w4) (hb5 : zH s 1 (w5 - 5) f5) (hw5 : 5 ≤ w5)
    (hb6 : zH s 1 (w6 - 6) f6) (hw6 : 6 ≤ w6) (hb7 : zH s 1 (w7 - 7) f7) (hw7 : 7 ≤ w7)
    (hj1 : J0_64 ≤ j) (hj2 : j ≤ 1378559) :
    (420 * (R : ℝ)) * ∑ k ∈ (range (Tiles.edge j + 1)).filter (fun k => k % q = a % q), WheelCert.short B k ≤
      ((VX s q w4 w5 w6 w7 f4 f5 f6 f7 a j).hi : ℝ) := by
  have hbig : 3900000000 ≤ Tiles.edge j :=
    (by rw [← edgeFast_eq]; decide +kernel : 3900000000 ≤ Tiles.edge J0_64).trans (zmU64 hj1 hj2)
  have hlog := Center64.edge_log_tight_39e8 hj2 hbig
  have hlt : Real.log (Tiles.edge j : ℝ) < ((j : ℝ) + 1) / 49152 := by linarith only [hlog.2]
  have hok := ztT64 (q := q) (c := a) hs (by decide : 1 ≤ B) (by omega) hb4 hw4 hb5 hw5 hb6 hw6 hb7 hw7 hlog.1 hlt
  exact (by simpa [Boxes.Contains, R] using hok.2)

theorem zk2_64 (s q w4 w5 w6 w7 : ℕ)
    (f4 : zf B 4 → ℕ) (f5 : zf B 5 → ℕ) (f6 : zf B 6 → ℕ) (f7 : zf B 7 → ℕ) (c j : ℕ) :
    (VX s q w4 w5 w6 w7 f4 f5 f6 f7 c j).hi =
      (420 * (Uf s q B 1 c j : ℤ) + 140 * (Uf s q B 3 c j : ℤ) +
        84 * (JN s q 5 w5 f5 c j : ℤ) + 60 * (JN s q 7 w7 f7 c j : ℤ)) -
      (210 * (Un s q B 2 c j : ℤ) + 105 * (JR s q 4 w4 f4 c j : ℤ) +
        70 * (JR s q 6 w6 f6 c j : ℤ)) := by
  simp only [VX, Boxes.sum, Finset.sum_range_succ, Finset.sum_range_zero, coeff, Boxes.times, EL, FX]
  simp only [show (0 : ℤ) ≤ 420 by decide, show ¬ (0 : ℤ) ≤ -210 by decide,
    show (0 : ℤ) ≤ 140 by decide, show ¬ (0 : ℤ) ≤ -105 by decide,
    show (0 : ℤ) ≤ 84 by decide, show ¬ (0 : ℤ) ≤ -70 by decide,
    show (0 : ℤ) ≤ 60 by decide, ↓reduceIte]
  ring

theorem zi6_64 (s q k c j : ℕ) : Un s q B k c j = JR s q k k (index (zc s)) c j := by
  rw [zdL, JR, show k * (origin + s) = k * origin + k * s by ring]
  refine Finset.sum_congr rfl fun i _ => by rw [It]

theorem ziV_64 (s q k c j : ℕ) : Uf s q B k c j = JN s q k k (index (zc s)) c j := by
  rw [zdD, JN, show k * (origin + s) = k * origin + k * s by ring]
  refine Finset.sum_congr rfl fun i _ => by rw [It]

-- ============================================================
-- 4. J0_64 = 1086720 index definitions & sum identities
-- ============================================================
noncomputable def zl64 (s k w : ℕ) : ℕ := (J0_64 - (k * origin + w * s)) / s
noncomputable def zx64 (s k w : ℕ) (want : Bool) : ℕ :=
  let useHi := if k % 2 = 1 then want else !want
  (J0_64 - Zl s k w useHi) / s
noncomputable def Zn64 (s w7 : ℕ) (want : Bool) : ℕ :=
  (Zl s 7 w7 want - J0_64 + s - 1) / s
noncomputable def K4_64 (s k w : ℕ) (want : Bool) : ℕ :=
  let useHi := if k % 2 = 1 then want else !want
  if k = 7 then Y9 s 7 w want - s * Zn64 s w want
  else Y9 s k w useHi + s * zx64 s k w want

theorem zcV64 {s k c : ℕ} (hc : 1 ≤ c) : zp64 s k ≤ c * L_c64 s k c := by
  unfold L_c64
  have hdm := Nat.div_add_mod (zp64 s k + c - 1) c
  have Ye := Nat.mod_lt (zp64 s k + c - 1) (by omega : 0 < c)
  omega

theorem EM64 {q : ℕ} (hq : EffMod64 q) : 1 ≤ zQ64 q ∧ zQ64 q ≤ 10506 := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem zcu64 {s q k w c j q0 w0 wEff Lf u : ℕ} {f : zf B k → ℕ} {useHi : Bool}
    (ht : Zl s k w useHi ≤ j) (YW : (j - Zl s k w useHi) / s = q0 + u)
    (huL : q0 + u < Lf) (hw0 : w0 = Y9 s k w useHi) (hwe : wEff = w0 + s * q0) :
    (∑ i ∈ range q0, (w0 + s * i) * zi q B f c i) +
    (∑ p ∈ range (u + 1), (wEff + s * p) * (if q0 + p < Lf then zi q B f c (q0 + p) else 0)) =
      if useHi then JN s q k w f c j else JR s q k w f c j := by
  have hr : ∑ p ∈ range (u + 1), (wEff + s * p) * (if q0 + p < Lf then zi q B f c (q0 + p) else 0) =
      ∑ p ∈ range (u + 1), (w0 + s * (q0 + p)) * zi q B f c (q0 + p) := by
    apply Finset.sum_congr rfl; intro p hp; have hp' := Finset.mem_range.mp hp; rw [if_pos (by omega), hwe]; ring
  rw [hr, ← Finset.sum_range_add]
  cases useHi
  · simp only [Bool.false_eq_true, ↓reduceIte, Zl, Y9] at ht YW hw0 ⊢; unfold JR; rw [if_pos ht, YW, Nat.add_assoc, hw0]
  · simp only [↓reduceIte, Zl, Y9] at ht YW hw0 ⊢; unfold JN; rw [if_pos ht, YW, Nat.add_assoc, hw0]

theorem zs2_64 {s q w7 c j sh w0 wEff Lf u : ℕ} {f : zf B 7 → ℕ} {useHi : Bool}
    (hlt_iff : j < Zl s 7 w7 useHi → u < sh)
    (hge_iff : Zl s 7 w7 useHi ≤ j → sh ≤ u ∧ (j - Zl s 7 w7 useHi) / s = u - sh ∧ u - sh < Lf)
    (hw0 : w0 = Y9 s 7 w7 useHi) (hsh_le : s * sh ≤ w0) (hwe : wEff = w0 - s * sh) :
    (∑ p ∈ range (u + 1), (wEff + s * p) * (if sh ≤ p ∧ p - sh < Lf then zi q B f c (p - sh) else 0)) =
      if useHi then JN s q 7 w7 f c j else JR s q 7 w7 f c j := by
  by_cases hj : Zl s 7 w7 useHi ≤ j
  · obtain ⟨hsu, YW, huL⟩ := hge_iff hj
    rw [show u + 1 = sh + (u - sh + 1) by omega, Finset.sum_range_add]
    have hz : ∑ p ∈ range sh, (wEff + s * p) * (if sh ≤ p ∧ p - sh < Lf then zi q B f c (p - sh) else 0) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [if_neg (by have := Finset.mem_range.mp hp; omega), Nat.mul_zero]
    rw [hz, Nat.zero_add]
    have hr : ∑ i ∈ range (u - sh + 1), (wEff + s * (sh + i)) *
        (if sh ≤ sh + i ∧ (sh + i) - sh < Lf then zi q B f c ((sh + i) - sh) else 0) =
        ∑ i ∈ range (u - sh + 1), (w0 + s * i) * zi q B f c i := by
      apply Finset.sum_congr rfl; intro i hi; have hi' := Finset.mem_range.mp hi
      rw [if_pos (by omega), Nat.add_sub_cancel_left, hwe, Nat.mul_add, ← Nat.add_assoc, Nat.sub_add_cancel hsh_le]
    rw [hr]
    cases useHi
    · simp only [Bool.false_eq_true, ↓reduceIte, Zl, Y9] at hj YW hw0 ⊢; unfold JR; rw [if_pos hj, YW, hw0]
    · simp only [↓reduceIte, Zl, Y9] at hj YW hw0 ⊢; unfold JN; rw [if_pos hj, YW, hw0]
  · have hu : u < sh := hlt_iff (by omega)
    have hz : ∑ p ∈ range (u + 1), (wEff + s * p) * (if sh ≤ p ∧ p - sh < Lf then zi q B f c (p - sh) else 0) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [if_neg (by have := Finset.mem_range.mp hp; omega), Nat.mul_zero]
    rw [hz]
    cases useHi
    · simp only [Bool.false_eq_true, ↓reduceIte, Zl] at hj ⊢; unfold JR; rw [if_neg hj, Finset.sum_empty]
    · simp only [↓reduceIte, Zl] at hj ⊢; unfold JN; rw [if_neg hj, Finset.sum_empty]

theorem znA64_hi {q s a j : ℕ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (YW : s ∣ zw) (hj : J0_64 ≤ j) :
    let s10 := ∑ i ∈ range (zo64 s 1), count q B (zc s) 1 a i
    let s11 := ∑ i ∈ range (zo64 s 1), i * count q B (zc s) 1 a i
    (origin * s10 + s * s11) + s * s10 = Uf s q B 1 a j := by
  intro s10 s11
  have hL : zo64 s 1 = zw / s := by simp [zo64]
  rw [zdD]
  have hge : 1 * origin ≤ j := by dsimp only [origin, J0_64] at *; omega
  rw [if_pos hge]
  have hle_r : zo64 s 1 ≤ (j - 1 * origin) / s + 1 := by
    rw [hL]
    have hnum : zw ≤ j - origin := by dsimp only [origin, zw, J0_64] at *; omega
    exact (Nat.div_le_div_right (by simpa using hnum)).trans (Nat.le_succ _)
  have hsum_eq : ∑ i ∈ range ((j - 1 * origin) / s + 1), (1 * (origin + s) + s * i) * count q B (zc s) 1 a i =
      ∑ i ∈ range (zo64 s 1), ((origin + s) + s * i) * count q B (zc s) 1 a i := by
    rw [show (j - 1 * origin) / s + 1 = zo64 s 1 + ((j - 1 * origin) / s + 1 - zo64 s 1) by omega, Finset.sum_range_add]
    have hz : ∑ i ∈ range ((j - 1 * origin) / s + 1 - zo64 s 1),
        (1 * (origin + s) + s * (zo64 s 1 + i)) * count q B (zc s) 1 a (zo64 s 1 + i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [IU (by omega) YW (by rw [hL]; omega), Nat.mul_zero]
    rw [hz, Nat.add_zero]; exact Finset.sum_congr rfl fun i _ => by rw [Nat.one_mul]
  rw [hsum_eq]; dsimp only [s10, s11]
  rw [show origin * (∑ i ∈ range (zo64 s 1), count q B (zc s) 1 a i) +
      s * (∑ i ∈ range (zo64 s 1), i * count q B (zc s) 1 a i) +
      s * (∑ i ∈ range (zo64 s 1), count q B (zc s) 1 a i) =
      (origin + s) * (∑ i ∈ range (zo64 s 1), count q B (zc s) 1 a i) +
      s * (∑ i ∈ range (zo64 s 1), i * count q B (zc s) 1 a i) by ring]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

-- ============================================================
-- 5. Upper-bound-only Kh_hi, Fy_hi, Jr64, EK_hi, F3_hi, EO_hi
-- ============================================================
noncomputable def Kh_hi (N stop ZY : ℕ) : Bool :=
  zb (zm 96 stop) fun zdX =>
  zb (Nat.shiftLeft zdX 95) fun topStop =>
  zb (Nat.mul zdX Zm) fun biasStop =>
  zb (Nat.mul zdX (Nat.add Zm (Nat.shiftLeft 1 92))) fun hiStop =>
  zb (zm 96 N) fun zkf =>
  zb (Nat.shiftLeft zkf 95) fun topAll =>
  zb (VB 96 stop ZY) fun hiM =>
  Nat.beq (Nat.shiftRight ZY (Nat.mul 96 N)) 0 &&
  Nat.beq (Nat.land ZY topAll) 0 &&
  Zq topStop biasStop hiM &&
  Zq topStop hiM hiStop &&
  Zq topAll (Nat.mul (Nat.sub zkf zdX) (Nat.sub (Nat.shiftLeft 1 95) 1)) ZY

theorem Fy_hi {N stop ZY : ℕ} (Zu : stop ≤ N) (hok : Kh_hi N stop ZY = true) :
    ZY = word (2 ^ 96) N (fun i => ZT 96 i ZY) ∧
    (∀ i < N, ZT 96 i ZY < 2 ^ 95) ∧
    (∀ i < stop, Zm ≤ ZT 96 i ZY ∧ ZT 96 i ZY ≤ Zm + 2 ^ 92) ∧
    (∀ i, stop ≤ i → i < N → 2 ^ 95 - 1 ≤ ZT 96 i ZY) := by
  unfold Kh_hi at hok; simp only [bindN_eq, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h3, h4⟩, h8⟩, h9⟩, h10⟩ := hok
  have hhiW := zlX (by decide : 0 < 96) (Nat.eq_of_beq_eq_true h3)
  have htopAll_hi : Nat.shiftLeft (zm 96 N) 95 =
      Nat.mul (zm 96 N) (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub 96 95)) 1) 95) := by
    rw [ZP, Zh, ZP, ZN, ZP, Nat.one_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have hhi95 : ∀ i < N, ZT 96 i ZY < 2 ^ 95 :=
    zi3 (by decide) (by decide) (by rw [← htopAll_hi]; exact Nat.eq_of_beq_eq_true h4)
  have I4 : 2 ^ 95 < 2 ^ 96 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hhiM : VB 96 stop ZY = word (2 ^ 96) stop (fun i => ZT 96 i ZY) := by
    conv_lhs => rw [hhiW]
    rw [IE (by decide) Zu _ (fun i hi => (hhi95 i hi).trans I4)]; exact (Z9 Zu _).symm
  have htopStop : Nat.shiftLeft (zm 96 stop) 95 = zm 96 stop * 2 ^ (96 - 1) := by rw [ZP, Nat.shiftLeft_eq]
  have htopAll : Nat.shiftLeft (zm 96 N) 95 = zm 96 N * 2 ^ (96 - 1) := by rw [ZP, Nat.shiftLeft_eq]
  have hbiasStop : Nat.mul (zm 96 stop) Zm = word (2 ^ 96) stop (fun _ => Zm) := by
    rw [Zh, QG 96 stop (by decide), ZQ]; exact zT fun _ _ => Nat.one_mul _
  have hhiStop : Nat.mul (zm 96 stop) (Nat.add Zm (Nat.shiftLeft 1 92)) =
      word (2 ^ 96) stop (fun _ => Zm + 2 ^ 92) := by
    rw [Zh, Zg, ZP, Nat.one_shiftLeft, QG 96 stop (by decide), ZQ]; exact zT fun _ _ => Nat.one_mul _
  rw [htopStop, hbiasStop, hhiM] at h8
  rw [htopStop, hhiStop, hhiM] at h9
  have h8' := KZ (by decide) (fun _ _ => by decide +kernel) (fun i hi => hhi95 i (hi.trans_le Zu)) h8
  have h9' := KZ (by decide) (fun i hi => hhi95 i (hi.trans_le Zu)) (fun _ _ => by decide +kernel) h9
  have honesDiff : Nat.sub (zm 96 N) (zm 96 stop) = word (2 ^ 96) N (fun i => if i < stop then 0 else 1) := by
    rw [ZN, QG 96 N (by decide), QG 96 stop (by decide), Z9 Zu, J4 _ _ _ _ (fun i _ => by split_ifs <;> omega)]
    exact zT fun i _ => by split_ifs <;> omega
  have hhiTail : Nat.mul (Nat.sub (zm 96 N) (zm 96 stop)) (Nat.sub (Nat.shiftLeft 1 95) 1) =
      word (2 ^ 96) N (fun i => if i < stop then 0 else 2 ^ 95 - 1) := by
    rw [Zh, honesDiff, ZN, ZP, Nat.one_shiftLeft, ZQ]; exact zT fun i _ => by split_ifs <;> simp
  rw [htopAll, hhiTail, hhiW] at h10
  have h10' := KZ (by decide)
    (fun i _ => by split_ifs; exact Nat.two_pow_pos _; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide))
    hhi95 h10
  exact ⟨hhiW, hhi95, fun i hi => ⟨h8' i hi, h9' i hi⟩,
    fun i hsi hi => by have := h10' i hi; rwa [if_neg (by omega)] at this⟩

theorem zgK64 {N stop req96 : ℕ} (Zu : stop ≤ N)
    (hreqW : req96 = word (2 ^ 96) N (fun i => ZT 96 i req96))
    (hreq95 : ∀ i < N, ZT 96 i req96 < 2 ^ 95)
    (hge : ∀ i < stop, Zm ≤ ZT 96 i req96) :
    Nat.sub (VB 96 stop req96) (Nat.mul (zm 96 stop) Zm) =
      word (2 ^ 96) N (fun i => if i < stop then ZT 96 i req96 - Zm else 0) := by
  have I4 : 2 ^ 95 < 2 ^ 96 := Nat.pow_lt_pow_right (by decide) (by decide)
  rw [ZN, Zh, QG 96 stop (by decide), ZQ]; conv_lhs => rw [hreqW]
  rw [IE (by decide) Zu _ (fun i hi => (hreq95 i hi).trans I4),
    ← Z9 Zu, J4 _ _ _ _ (fun i hi => by rw [Nat.one_mul]; exact hge i hi), Z9 Zu]
  exact zT fun i _ => by split_ifs with h; rw [Nat.one_mul]; rfl

theorem zgU64 {N R d M4 r : ℕ} (hR : 2 ≤ R) (hr : r < R)
    (hM4 : M4 ≤ 2 ^ d) (hRM : N ≤ R * M4)
    (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ 96) :
    Nat.land (Nat.shiftRight (word (2 ^ 96) N f) (Nat.mul 96 r))
      (Nat.mul (zm (Nat.mul 96 R) M4) (Nat.sub (Nat.shiftLeft 1 96) 1)) =
      word (2 ^ (96 * R)) (2 ^ d) (fun m => if R * m + r < N then f (R * m + r) else 0) := by
  let g : ℕ → ℕ := fun i => if i < N then f i else 0
  have hg : ∀ i, g i < 2 ^ 96 := fun i => by dsimp only [g]; split_ifs with hi; exact hf i hi; exact Nat.two_pow_pos 96
  have hpad : word (2 ^ 96) N f = word (2 ^ 96) (M4 * R + r) g := by rw [Z9 (by nlinarith : N ≤ M4 * R + r)]
  rw [hpad, EY g (fun i _ => hg i), show M4 * R + r - r = M4 * R by omega, zgc (2 ^ 96) R M4 (fun j => g (r + j)), ← pow_mul]
  have hblk_lt : ∀ m < M4, word (2 ^ 96) R (fun t => g (r + (m * R + t))) < 2 ^ (96 * R) := fun m _ => by
    rw [pow_mul]; exact QD (2 ^ 96) R _ (Nat.two_pow_pos 96) (fun t _ => hg _)
  have VP : Nat.mul (zm (Nat.mul 96 R) M4) (Nat.sub (Nat.shiftLeft 1 96) 1) =
      word (2 ^ (96 * R)) M4 (fun _ => 2 ^ 96 - 1) := by
    rw [Zh, ZN, ZP, Nat.one_shiftLeft, Zh, QG (96 * R) M4 (by omega), ZQ]; exact zT fun _ _ => Nat.one_mul _
  rw [Qy, VP]
  have hshr := VT (w := 96 * R) (n := M4) (s := 0) (k := 96) (by omega) (by omega)
    (fun m => word (2 ^ 96) R (fun t => g (r + (m * R + t)))) hblk_lt
  simp only [Nat.shiftRight_zero] at hshr; rw [hshr]
  have Ye : word (2 ^ (96 * R)) M4 (fun m => word (2 ^ 96) R (fun t => g (r + (m * R + t))) % 2 ^ 96) =
      word (2 ^ (96 * R)) M4 (fun m => if R * m + r < N then f (R * m + r) else 0) := by
    refine zT fun m _ => ?_
    have hsplitR : word (2 ^ 96) R (fun t => g (r + (m * R + t))) =
        g (r + m * R) + 2 ^ 96 * word (2 ^ 96) (R - 1) (fun t => g (r + (m * R + (1 + t)))) := by
      have hR1 : R = 1 + (R - 1) := by omega
      rw [show word (2 ^ 96) R (fun t => g (r + (m * R + t))) = word (2 ^ 96) (1 + (R - 1)) (fun t => g (r + (m * R + t))) by rw [← hR1],
        Words.split (2 ^ 96) 1 (R - 1)]
      simp only [word, Finset.sum_range_one, pow_zero, Nat.mul_one, pow_one, Nat.add_zero]
    rw [hsplitR, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg _), show r + m * R = R * m + r by ring]
  rw [Ye, Z9 hM4]; exact zT fun m _ => by by_cases hm : m < M4; rw [if_pos hm]; rw [if_neg hm, if_neg (by nlinarith)]

theorem zd9_64 {R stop r m : ℕ} (hR : 0 < R) (hr : r < R) :
    m < (stop + (R - 1 - r)) / R ↔ R * m + r < stop := by
  have hmR : (m + 1) * R = R * m + R := by ring
  constructor
  · intro h; have h2 := (Nat.le_div_iff_mul_le hR).mp h; rw [hmR] at h2; omega
  · intro h; exact (Nat.le_div_iff_mul_le hR).mpr (by rw [hmR]; omega)

theorem Jr64 {N R W4 d M4 lenR stop r sS ZY zce zkg diff : ℕ} {ms : List ℕ}
    (hR : 2 ≤ R) (hr : r < R) (hW4 : 96 < W4) (zpP : W4 ≤ 108)
    (Zu : stop ≤ N) (hM4 : M4 ≤ 2 ^ d) (hRM : N ≤ R * M4)
    (hlenR : lenR = (N + (R - 1 - r)) / R) (hlen_le : lenR ≤ M4)
    (hsS1 : 1 ≤ sS)
    (hreqW : ZY = word (2 ^ 96) N (fun i => ZT 96 i ZY))
    (hreq95 : ∀ i < N, ZT 96 i ZY < 2 ^ 95)
    (hreqB : ∀ i < stop, Zm ≤ ZT 96 i ZY ∧ ZT 96 i ZY ≤ Zm + 2 ^ 92)
    (hmask2 : zce = Nat.mul (zm (Nat.mul 96 R) M4) (Nat.sub (Nat.shiftLeft 1 96) 1))
    (honesW4 : zkg = zm W4 lenR) (hms : ms = Vn d (Nat.mul 96 R) W4)
    (hdiff : diff = Nat.sub (VB 96 stop ZY) (Nat.mul (zm 96 stop) Zm)) :
    ∃ tH : ℕ → ℕ,
      V8 R W4 stop r sS zce zkg ms diff = word (2 ^ W4) lenR tH ∧
      (∀ m < lenR, tH m < 2 ^ 93) ∧
      (∀ m < lenR, R * m + r < stop → Zm + sS * tH m ≤ ZT 96 (R * m + r) ZY) ∧
      (∀ m < lenR, stop ≤ R * m + r → tH m = ZI) := by
  subst hmask2; subst honesW4; subst hms; subst hdiff
  let diffFn : ℕ → ℕ := fun i => if i < stop then ZT 96 i ZY - Zm else 0
  have hdiff_le92 : ∀ i < N, diffFn i ≤ 2 ^ 92 := fun i _ => by
    dsimp only [diffFn]; split_ifs with h; have := (hreqB i h).2; omega; exact Nat.zero_le _
  have hdiff_lt96 : ∀ i < N, diffFn i < 2 ^ 96 := fun i hi =>
    lt_of_le_of_lt (hdiff_le92 i hi) (Nat.pow_lt_pow_right (by decide) (by decide))
  set invLo := 2 ^ 84 / sS
  have hinv_le : invLo ≤ 2 ^ 84 := Nat.div_le_self _ _
  have hinv_prod : sS * invLo ≤ 2 ^ 84 := Nat.mul_div_le (2 ^ 84) sS
  set stR := (stop + (R - 1 - r)) / R
  have hstR_le : stR ≤ lenR := by rw [hlenR]; exact Nat.div_le_div_right (by omega)
  have hstR_2d : stR ≤ 2 ^ d := hstR_le.trans (hlen_le.trans hM4)
  unfold V8; simp only [bindN_eq]
  rw [zgK64 Zu hreqW hreq95 (fun i hi => (hreqB i hi).1), zgU64 hR hr hM4 hRM diffFn hdiff_lt96]
  have hinv_eq : Nat.div (Nat.shiftLeft 1 84) sS = invLo := by simp [invLo, KH, Nat.one_shiftLeft]
  have hstR_eq : Nat.div (Nat.add stop (Nat.sub (Nat.sub R 1) r)) R = stR := rfl
  let g1 : ℕ → ℕ := fun m => (if R * m + r < N then diffFn (R * m + r) else 0) * invLo
  have hmul_inv : Nat.mul (word (2 ^ (96 * R)) (2 ^ d) (fun m => if R * m + r < N then diffFn (R * m + r) else 0)) invLo =
      word (2 ^ (96 * R)) (2 ^ d) g1 := by rw [Zh, ZQ]
  rw [hinv_eq, hstR_eq, hmul_inv]
  have hg1_lt : ∀ m < 2 ^ d, g1 m < 2 ^ (96 * R) := fun m _ => by
    dsimp only [g1]
    have h1 : (if R * m + r < N then diffFn (R * m + r) else 0) ≤ 2 ^ 92 := by split_ifs with h; exact hdiff_le92 _ h; exact Nat.zero_le _
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 hinv_le) (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  have hq_le92 : ∀ m < 2 ^ d, g1 m / 2 ^ 84 ≤ 2 ^ 92 := fun m _ => by
    dsimp only [g1]
    have h1 : (if R * m + r < N then diffFn (R * m + r) else 0) ≤ 2 ^ 92 := by split_ifs with h; exact hdiff_le92 _ h; exact Nat.zero_le _
    exact (Nat.div_le_div_right (Nat.mul_le_mul h1 hinv_le)).trans (by rw [Nat.mul_div_cancel _ (Nat.two_pow_pos 84)])
  have zfp : Nat.mul (zm (Nat.mul 96 R) M4) (Nat.sub (Nat.shiftLeft 1 96) 1) =
      word (2 ^ (96 * R)) (2 ^ d) (fun m => if m < M4 then 2 ^ 96 - 1 else 0) := by
    rw [Zh, ZN, ZP, Nat.one_shiftLeft, Zh, QG (96 * R) M4 (by omega), ZQ, Z9 hM4]; exact zT fun m _ => by split_ifs <;> simp
  have hsh_and : Nat.land (Nat.shiftRight (word (2 ^ (96 * R)) (2 ^ d) g1) 84)
      (Nat.mul (zm (Nat.mul 96 R) M4) (Nat.sub (Nat.shiftLeft 1 96) 1)) =
      word (2 ^ (96 * R)) (2 ^ d) (fun m => g1 m / 2 ^ 84) := by
    have hg1_zero : ∀ m, M4 ≤ m → g1 m = 0 := fun m hm => by dsimp only [g1]; rw [if_neg (by nlinarith), Nat.zero_mul]
    have h1 := VT (w := 96 * R) (n := 2 ^ d) (s := 84) (k := 96) (by omega) (by omega) g1 hg1_lt
    have hfit_q : ∀ m < 2 ^ d, g1 m / 2 ^ 84 < 2 ^ 96 := fun m hm => lt_of_le_of_lt (hq_le92 m hm) (Nat.pow_lt_pow_right (by decide) (by decide))
    have hfit_w : ∀ m < 2 ^ d, g1 m / 2 ^ 84 < 2 ^ (96 * R) := fun m hm => (hfit_q m hm).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have h1' : (word (2 ^ (96 * R)) (2 ^ d) g1 >>> 84) &&& word (2 ^ (96 * R)) (2 ^ d) (fun _ => 2 ^ 96 - 1) =
        word (2 ^ (96 * R)) (2 ^ d) (fun m => g1 m / 2 ^ 84) :=
      h1.trans (zT fun m hm => by rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (hfit_q m hm)])
    rw [Qy, Qv, zfp]; apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, QI (by omega) _ hfit_w]
    have htb_m : (word (2 ^ (96 * R)) (2 ^ d) (fun m => if m < M4 then 2 ^ 96 - 1 else 0)).testBit j =
        (decide (j / (96 * R) < M4) && (word (2 ^ (96 * R)) (2 ^ d) (fun _ => 2 ^ 96 - 1)).testBit j) := by
      rw [QI (by omega) _ (fun _ _ => by split_ifs; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide) |>.trans_le (Nat.pow_le_pow_right (by decide) (by omega)); exact Nat.two_pow_pos _),
          QI (by omega) _ (fun _ _ => (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
      by_cases hlt : j / (96 * R) < M4
      · rw [decide_eq_true hlt, decide_eq_true (hlt.trans_le hM4), if_pos hlt]; simp
      · rw [decide_eq_false hlt, if_neg hlt]; simp
    rw [htb_m]
    by_cases hlt : j / (96 * R) < M4
    · rw [decide_eq_true hlt, Bool.true_and, ← Nat.testBit_and, h1', QI (by omega) _ hfit_w]
    · rw [decide_eq_false hlt, Bool.false_and, Bool.and_false]
      by_cases h2 : j / (96 * R) < 2 ^ d
      · rw [decide_eq_true h2, Bool.true_and, hg1_zero _ (by omega), Nat.zero_div, Nat.zero_testBit]
      · rw [decide_eq_false h2, Bool.false_and]
  rw [hsh_and, zfZ, Zh,
    Pd d (96 * R) W4 (by omega) (by omega) (fun m => g1 m / 2 ^ 84)
      (fun m hm => lt_of_le_of_lt (hq_le92 m hm) (Nat.pow_lt_pow_right (by decide) (by omega))),
    IE (by omega) hstR_2d _ (fun m hm => lt_of_le_of_lt (hq_le92 m hm) (Nat.pow_lt_pow_right (by decide) (by omega))),
    ← Z9 hstR_2d, Z9 hstR_le]
  have honesDiff : Nat.mul (Nat.sub (zm W4 lenR) (zm W4 stR)) ZI = word (2 ^ W4) lenR (fun m => if m < stR then 0 else ZI) := by
    rw [Zh, ZN, QG W4 lenR (by omega), QG W4 stR (by omega), Z9 hstR_le, J4 _ _ _ _ (fun m _ => by split_ifs <;> omega), ZQ]
    exact zT fun m _ => by split_ifs <;> simp
  rw [Zg, honesDiff, Z2]
  have hcomb : word (2 ^ W4) lenR (fun m => (if m < stR then g1 m / 2 ^ 84 else 0) + (if m < stR then 0 else ZI)) =
      word (2 ^ W4) lenR (fun m => if m < stR then g1 m / 2 ^ 84 else ZI) := zT fun m _ => by split_ifs <;> omega
  rw [hcomb]; refine ⟨fun m => if m < stR then g1 m / 2 ^ 84 else ZI, rfl, ?_, ?_, ?_⟩
  · intro m hm; dsimp only; split_ifs with hs
    · exact lt_of_le_of_lt (hq_le92 m (hm.trans_le (hlen_le.trans hM4))) (Nat.pow_lt_pow_right (by decide) (by decide))
    · decide +kernel
  · intro m hm hst; dsimp only; have hms : m < stR := (zd9_64 (by omega) hr).mpr hst; rw [if_pos hms]
    have hltN : R * m + r < N := hst.trans_le Zu
    have hd_eq : g1 m = (ZT 96 (R * m + r) ZY - Zm) * invLo := by dsimp only [g1, diffFn]; rw [if_pos hltN, if_pos hst]
    set D := ZT 96 (R * m + r) ZY - Zm; set a := D * invLo / 2 ^ 84
    have h1 : a * 2 ^ 84 ≤ D * invLo := Nat.div_mul_le_self _ _
    have h2 : sS * a * 2 ^ 84 ≤ D * 2 ^ 84 := by
      calc sS * a * 2 ^ 84 = sS * (a * 2 ^ 84) := by ring
        _ ≤ sS * (D * invLo) := Nat.mul_le_mul_left sS h1
        _ = D * (sS * invLo) := by ring
        _ ≤ D * 2 ^ 84 := Nat.mul_le_mul_left D hinv_prod
    have h3 : sS * a ≤ D := Nat.le_of_mul_le_mul_right h2 (Nat.two_pow_pos 84)
    rw [hd_eq]; change Zm + sS * a ≤ ZT 96 (R * m + r) ZY; have hgeB := (hreqB _ hst).1; omega
  · intro m _ hge; dsimp only; have hns : ¬ m < stR := fun h => by have := (zd9_64 (by omega) hr).mp h; omega
    rw [if_neg hns]

theorem EK_hi {q N stop J2 topV ZY : ℕ} (hq : EffMod64 q) (Zu : stop ≤ N)
    (honesV : J2 = zm 96 N) (htopV : topV = Nat.mul J2 (Nat.shiftLeft 1 95))
    (hreq : Kh_hi N stop ZY = true) {sHiFn : ℕ → ℕ}
    (hsHi70 : ∀ i < N, sHiFn i < 2 ^ 70)
    (hhi : ∀ i < stop, Zm + zQ64 q * sHiFn i ≤ ZT 96 i ZY) :
    Zq topV (Nat.add (Nat.mul J2 Zm) (Nat.mul (word (2 ^ 96) N sHiFn) (zQ64 q))) ZY = true := by
  obtain ⟨hhiW, h95, _, htail⟩ := Fy_hi Zu hreq
  have hsS_le : zQ64 q ≤ 10506 := (EM64 hq).2
  have htop : topV = zm 96 N * 2 ^ (96 - 1) := by rw [htopV, honesV, Zh, ZP, Nat.one_shiftLeft]
  have Ug : J2 = word (2 ^ 96) N (fun _ => 1) := honesV.trans (QG 96 N (by decide))
  have hlin : Nat.add (Nat.mul J2 Zm) (Nat.mul (word (2 ^ 96) N sHiFn) (zQ64 q)) =
      word (2 ^ 96) N (fun i => Zm + zQ64 q * sHiFn i) := by
    rw [Zg, Zh, Zh, Ug, ZQ, ZQ, Z2]; exact zT fun i _ => by ring
  have hcap95 : Zm + 10507 * 2 ^ 70 < 2 ^ 95 := by decide +kernel
  have hfit95 : ∀ i < N, Zm + zQ64 q * sHiFn i < 2 ^ (96 - 1) :=
    fun i hi => lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_lt_mul'' (by omega : zQ64 q < 10507) (hsHi70 i hi)).le _) hcap95
  rw [htop, hlin]; conv_lhs => rw [hhiW]
  exact zi4 (by decide) hfit95 h95 fun i hi => by
    by_cases hs : i < stop
    · exact hhi i hs
    · have h1 := hfit95 i hi; have h2 := htail i (by omega) hi; omega

theorem F3_hi {q s st N a w4 w5 w6 w7 : ℕ}
    {f4 : zf B 4 → ℕ} {f5 : zf B 5 → ℕ} {f6 : zf B 6 → ℕ} {f7 : zf B 7 → ℕ}
    {qH pfH tH : ℕ → ℕ}
    (hhi_eq : ∀ i < N, (pfH i : ℤ) = (qH i : ℤ) + (Yc : ℤ) + (VX s q w4 w5 w6 w7 f4 f5 f6 f7 a (J0_64 + st * (i + 1))).hi)
    (hle_hi : ∀ i < N, pfH i ≤ tH i + qH i)
    (zqu : ∀ i < N, tH i ≤ ZI) :
    ∃ sHiFn : ℕ → ℕ,
      (∀ i < N, sHiFn i < 2 ^ 70) ∧
      (∀ i < N, (VX s q w4 w5 w6 w7 f4 f5 f6 f7 a (J0_64 + st * (i + 1))).hi + (Yc : ℤ) ≤ (sHiFn i : ℤ)) ∧
      (∀ i < N, sHiFn i ≤ tH i) := by
  refine ⟨fun i => pfH i - qH i, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have := hle_hi i hi; have := zqu i hi; dsimp only [ZI] at *; omega
  · dsimp only; have := hhi_eq i hi
    by_cases h : qH i ≤ pfH i
    · rw [Int.ofNat_sub h]; omega
    · rw [Nat.sub_eq_zero_of_le (by omega)]; simp only [Nat.cast_zero]; omega
  · exact Nat.sub_le_of_le_add (hle_hi i hi)

theorem EO_hi {q s st N a w4 w5 c4 c5 : ℕ}
    {Z0 : zf B 4 → ℕ} {Z3 : zf B 5 → ℕ} {Z4 : zf B 6 → ℕ} {ZX : zf B 7 → ℕ}
    {sHiFn : ℕ → ℕ}
    (hs : 0 < s) (hJN : J0_64 + st * N ≤ 1378559)
    (hw4 : 4 ≤ w4) (hw5 : 5 ≤ w5)
    (hb4 : zH s c4 (w4 - 4) Z0) (hb5 : zH s c5 (w5 - 5) Z3)
    (hb6 : zH s 4 6 Z4) (hb7 : zH s 4 9 ZX)
    (hsHiZ : ∀ i < N, (VX s q w4 w5 12 16 (zq c4 Z0) (zq c5 Z3) (zq 4 Z4) (zq 4 ZX) a (J0_64 + st * (i + 1))).hi + (Yc : ℤ) ≤ (sHiFn i : ℤ)) :
    ∀ i < N,
      (420 * (R : ℝ)) * ∑ k ∈ (range (Tiles.edge (J0_64 + st * (i + 1)) + 1)).filter (fun k => k % q = a % q), WheelCert.short B k ≤
      (sHiFn i : ℝ) - (Yc : ℝ) := by
  intro i hi
  have hz : ((VX s q w4 w5 12 16 (zq c4 Z0) (zq c5 Z3) (zq 4 Z4) (zq 4 ZX) a (J0_64 + st * (i + 1))).hi : ℝ) + (Yc : ℝ) ≤ (sHiFn i : ℝ) := by
    exact_mod_cast hsHiZ i hi
  have hle : J0_64 + st * (i + 1) ≤ 1378559 := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left st hi) J0_64) hJN
  have hb := zk1_hi (q := q) (a := a) (w6 := 12) (w7 := 16) hs (FN hb4) hw4 (FN hb5) hw5
    (FN hb6) (by decide) (FN hb7) (by decide) (Nat.le_add_right J0_64 _) hle
  linarith only [hz, hb]

theorem Ud64_hi {s c4 c5 w4 w5 j u : ℕ}
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (hc4 : 1 ≤ c4) (hc5 : 1 ≤ c5)
    (hw4 : 4 ≤ w4 ∧ w4 ≤ 6) (hw5 : 5 ≤ w5 ∧ w5 ≤ 12)
    (hj1 : J0_64 ≤ j) (hj2 : j ≤ J0_64 + 2 * zD_64)
    (hdiv2 : s = 2 → (j - J0_64) % 2 = 0) (hdiv4 : s = 4 → (j - J0_64) % 4 = 0)
    (hu : u = (j - J0_64) / s) :
    (Zl s 2 2 false ≤ j ∧ (j - Zl s 2 2 false) / s = zx64 s 2 2 true + u ∧ zx64 s 2 2 true + u < zp64 s 2) ∧
    (Zl s 3 3 true ≤ j ∧ (j - Zl s 3 3 true) / s = zx64 s 3 3 true + u ∧ zx64 s 3 3 true + u < zp64 s 3) ∧
    (Zl s 4 w4 false ≤ j ∧ (j - Zl s 4 w4 false) / s = zx64 s 4 w4 true + u ∧ zx64 s 4 w4 true + u < c4 * L_c64 s 4 c4) ∧
    (Zl s 5 w5 true ≤ j ∧ (j - Zl s 5 w5 true) / s = zx64 s 5 w5 true + u ∧ zx64 s 5 w5 true + u < c5 * L_c64 s 5 c5) ∧
    (Zl s 6 12 false ≤ j ∧ (j - Zl s 6 12 false) / s = zx64 s 6 12 true + u ∧ zx64 s 6 12 true + u < 4 * L_c64 s 6 4) ∧
    (j < Zl s 7 16 true → u < Zn64 s 16 true) ∧
    (Zl s 7 16 true ≤ j → Zn64 s 16 true ≤ u ∧ (j - Zl s 7 16 true) / s = u - Zn64 s 16 true ∧ u - Zn64 s 16 true < 4 * L_c64 s 7 4) := by
  have hL4 := zcV64 (s := s) (k := 4) hc4
  have hL5 := zcV64 (s := s) (k := 5) hc5
  have hL6 := zcV64 (s := s) (k := 6) (by decide : 1 ≤ 4)
  have hL7 := zcV64 (s := s) (k := 7) (by decide : 1 ≤ 4)
  subst hu
  interval_cases s
  all_goals
    simp [Zl, zx64, Zn64, zp64, origin, J0_64, zD_64] at hL4 hL5 hL6 hL7 hdiv2 hdiv4 hj1 hj2 ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, fun h => by omega, fun h => by omega⟩


-- ============================================================
-- 6. Bit-level word helpers + FF64 / FG64 + upper-only UU_hi/zdf_hi/zdg_hi
-- ============================================================
theorem ER64 {W W2 M Yd : ℕ} (hW : 0 < W) (hW2 : W2 = 2 * W)
    (VP : Yd = Nat.mul (zm W2 M) (Nat.sub (Nat.shiftLeft 1 W) 1))
    (f : ℕ → ℕ) (hf : ∀ i < 2 * M, f i < 2 ^ W) :
    QO W Yd (word (2 ^ W) (2 * M) f) =
      (word (2 ^ W2) M (fun r => f (2 * r)), word (2 ^ W2) M (fun r => f (2 * r + 1))) := by
  subst hW2; subst VP
  have hgrp : word (2 ^ W) (2 * M) f = word (2 ^ (2 * W)) M (fun r => f (2 * r) + f (2 * r + 1) * 2 ^ W) := by
    rw [show 2 * M = M * 2 by ring, BitCore.word_pair_group, ← pow_add, show W + W = 2 * W by omega]
  have YX : ∀ r < M, f (2 * r) + f (2 * r + 1) * 2 ^ W < 2 ^ (2 * W) := fun r hr => by
    have h0 := hf (2 * r) (by omega); have h1 := hf (2 * r + 1) (by omega)
    have hp2 : 2 ^ (2 * W) = 2 ^ W * 2 ^ W := by rw [two_mul, pow_add]
    nlinarith
  have VP' : Nat.mul (zm (2 * W) M) (Nat.sub (Nat.shiftLeft 1 W) 1) = word (2 ^ (2 * W)) M (fun _ => 2 ^ W - 1) := by
    rw [Zh, ZN, ZP, Nat.one_shiftLeft, QG (2 * W) M (by omega), ZQ]; exact zT fun _ _ => Nat.one_mul _
  unfold QO; simp only [bindN_eq, Qy, Qv, hgrp, VP']
  have h0 := VT (w := 2 * W) (n := M) (s := 0) (k := W) (by omega) (by omega) _ YX
  have h1 := VT (w := 2 * W) (n := M) (s := W) (k := W) (by omega) (by omega) _ YX
  simp only [Nat.shiftRight_zero] at h0; rw [h0, h1]
  refine Prod.ext (zT fun r hr => ?_) (zT fun r hr => ?_)
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf (2 * r) (by omega))]
  · rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos W),
      Nat.div_eq_of_lt (hf (2 * r) (by omega)), Nat.zero_add, Nat.mod_eq_of_lt (hf (2 * r + 1) (by omega))]

theorem zla64 {Qe P6 L : ℕ}
    (VP : Qe = Nat.mul (zm 48 P6) (Nat.sub (Nat.shiftLeft 1 16) 1))
    (hP6 : P6 ≤ 123344) (hLP : L ≤ 3 * P6) (f : ℕ → ℕ) (hf : ∀ i < L, f i < 2 ^ 8) :
    ET 16 32 zcM zcN Qe (word (2 ^ 16) L f) = (∑ i ∈ range L, f i, ∑ i ∈ range L, i * f i) := by
  subst VP
  have hf16 : ∀ i < L, f i < 2 ^ 16 := fun i hi => (hf i hi).trans (by decide)
  let g : ℕ → ℕ := fun i => if i < L then f i else 0
  have hg : ∀ i, g i < 2 ^ 8 := fun i => by dsimp only [g]; split_ifs with h; exact hf i h; exact Nat.two_pow_pos 8
  have hB1 : zcM = 2 ^ 48 - 1 := by decide +kernel
  have hB2 : zcN = (2 ^ 48 - 1) * (2 ^ 48 - 1) := by decide +kernel
  have hcap0 : ∀ r, ∑ t ∈ range P6, g (3 * t + r) < 2 ^ 48 - 1 := fun r => by
    calc _ ≤ ∑ _t ∈ range P6, 2 ^ 8 := Finset.sum_le_sum fun t _ => (hg _).le
      _ = P6 * 2 ^ 8 := by simp
      _ < 2 ^ 48 - 1 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hP6) (by decide +kernel)
  have hcap1 : ∀ r, ∑ t ∈ range P6, t * g (3 * t + r) < 2 ^ 48 - 1 := fun r => by
    calc _ ≤ ∑ _t ∈ range P6, P6 * 2 ^ 8 := Finset.sum_le_sum fun t ht => Nat.mul_le_mul (Finset.mem_range.mp ht).le (hg _).le
      _ = P6 * (P6 * 2 ^ 8) := by simp
      _ < 2 ^ 48 - 1 := lt_of_le_of_lt (Nat.mul_le_mul hP6 (Nat.mul_le_mul_right _ hP6)) (by decide +kernel)
  have hm0 := zaT (w := 48) (L := P6) (by decide) (fun t => g (3 * t)) (hcap0 0) (hcap1 0)
  have hm1 := zaT (w := 48) (L := P6) (by decide) (fun t => g (3 * t + 1)) (hcap0 1) (hcap1 1)
  have hm2 := zaT (w := 48) (L := P6) (by decide) (fun t => g (3 * t + 2)) (hcap0 2) (hcap1 2)
  unfold ET; rw [zgs, show (32 : ℕ) = 2 * 16 by decide, show (48 : ℕ) = 3 * 16 by decide,
    zk7_64 (W := 16) (P3 := P6) (by decide) hLP f hf16, show 3 * 16 = 48 by decide]
  simp only [bindN_eq, Kc, KH, Zg, Zh, hB1, hB2]; rw [hm0.1, hm0.2, hm1.1, hm1.2, hm2.1, hm2.2]
  have hsum_split : ∀ (n : ℕ) (h : ℕ → ℕ), ∑ i ∈ range (3 * n), h i =
      (∑ t ∈ range n, h (3 * t)) + (∑ t ∈ range n, h (3 * t + 1)) + (∑ t ∈ range n, h (3 * t + 2)) := by
    intro n h; induction n with
    | zero => simp
    | succ k ih =>
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
  have hpad_sum : ∀ (h : ℕ → ℕ), (∑ i ∈ range L, h i * f i) = ∑ i ∈ range (3 * P6), h i * g i := by
    intro h; rw [show 3 * P6 = L + (3 * P6 - L) by omega, Finset.sum_range_add]
    have hz : ∑ i ∈ range (3 * P6 - L), h (L + i) * g (L + i) = 0 :=
      Finset.sum_eq_zero fun i _ => by dsimp only [g]; rw [if_neg (by omega), Nat.mul_zero]
    rw [hz, Nat.add_zero]; exact Finset.sum_congr rfl fun i hi => by dsimp only [g]; rw [if_pos (Finset.mem_range.mp hi)]
  refine Prod.ext ?_ ?_
  · dsimp only; have h0 := hpad_sum (fun _ => 1); simp only [Nat.one_mul] at h0; rw [h0, hsum_split P6 g]; ring
  · dsimp only; have h1 := hpad_sum (fun i => i); rw [h1, hsum_split P6 (fun i => i * g i)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by ring

theorem zf5_64 {Qq Qe M2 P6 L : ℕ}
    (hL : L = 2 * M2) (hMP : M2 ≤ 3 * P6) (hP6 : P6 ≤ 123344)
    (hmask2 : Qq = Nat.mul (zm 16 M2) (Nat.sub (Nat.shiftLeft 1 8) 1))
    (hmask3 : Qe = Nat.mul (zm 48 P6) (Nat.sub (Nat.shiftLeft 1 16) 1))
    (f : ℕ → ℕ) (hf : ∀ i < L, f i < 2 ^ 8) :
    zcD Qq Qe (word (2 ^ 8) L f) = (∑ i ∈ range L, f i, ∑ i ∈ range L, i * f i) := by
  subst hL; unfold zcD
  rw [Kg, ER64 (W := 8) (W2 := 16) (M := M2) (by decide) (by decide) hmask2 f hf,
      Kg, zla64 hmask3 hP6 hMP _ (fun r hr => hf (2 * r) (by omega)),
      Kg, zla64 hmask3 hP6 hMP _ (fun r hr => hf (2 * r + 1) (by omega))]
  simp only [Zg, Zh]
  have hsum2 : ∀ (n : ℕ) (h : ℕ → ℕ), ∑ i ∈ range (2 * n), h i =
      (∑ r ∈ range n, h (2 * r)) + (∑ r ∈ range n, h (2 * r + 1)) := by
    intro n h; induction n with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
  refine Prod.ext (by rw [hsum2 M2 f]) ?_
  rw [hsum2 M2 (fun i => i * f i)]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem K0_64 {W2 N52 k : ℕ} (hk : k ≤ 16) (f : ℕ → ℕ) (hf : ∀ i < 2 * (N52 + 8), f i < 2 ^ W2) :
    Ks W2 (word (2 ^ W2) (N52 + 8) (fun r => f (2 * r))) (word (2 ^ W2) (N52 + 8) (fun r => f (2 * r + 1))) k =
      (word (2 ^ W2) (N52 + 8) (fun r => if 2 * r + k < 2 * (N52 + 8) then f (2 * r + k) else 0),
       word (2 ^ W2) (N52 + 8) (fun r => if 2 * r + 1 + k < 2 * (N52 + 8) then f (2 * r + 1 + k) else 0)) := by
  have hfe : ∀ r < N52 + 8, f (2 * r) < 2 ^ W2 := fun r hr => hf (2 * r) (by omega)
  have hfo : ∀ r < N52 + 8, f (2 * r + 1) < 2 ^ W2 := fun r hr => hf (2 * r + 1) (by omega)
  have hshr_eq (g : ℕ → ℕ) (hg : ∀ r < N52 + 8, g r < 2 ^ W2) (q : ℕ) (hq : q ≤ 8) :
      (if Nat.beq (Nat.mul q W2) 0 then word (2 ^ W2) (N52 + 8) g
       else Nat.shiftRight (word (2 ^ W2) (N52 + 8) g) (Nat.mul q W2)) =
      word (2 ^ W2) (N52 + 8) (fun r => if r + q < N52 + 8 then g (r + q) else 0) := by
    by_cases h0 : Nat.beq (Nat.mul q W2) 0 = true
    · rw [if_pos h0]; have hm0 := Nat.eq_of_beq_eq_true h0; rw [Zh] at hm0
      rcases Nat.mul_eq_zero.mp hm0 with rfl | hW0
      · exact zT fun r hr => by rw [Nat.add_zero, if_pos hr]
      · subst hW0; simp at hg; exact zT fun r hr => by
          have h2 : ∀ t < N52 + 8, g t = 0 := fun t ht => by have := hg t ht; omega
          split_ifs with hs; exact (h2 r hr).trans (h2 _ hs).symm; exact h2 r hr
    · rw [if_neg h0, show Nat.mul q W2 = Nat.mul W2 q from Nat.mul_comm _ _, EY g hg, Z9 (by omega : N52 + 8 - q ≤ N52 + 8)]
      exact zT fun r _ => by by_cases h : r < N52 + 8 - q; rw [if_pos h, if_pos (by omega), Nat.add_comm]; rw [if_neg h, if_neg (by omega)]
  unfold Ks; dsimp only; rw [KH, Kc]
  by_cases hpar : k % 2 = 0
  · rw [show Nat.beq (k % 2) 0 = true from zdU.mpr hpar, if_pos rfl, hshr_eq _ hfe (k / 2) (by omega), hshr_eq _ hfo (k / 2) (by omega)]
    refine Prod.ext (zT fun r _ => ?_) (zT fun r _ => ?_)
    · by_cases h : r + k / 2 < N52 + 8; rw [if_pos h, if_pos (by omega), show 2 * (r + k / 2) = 2 * r + k by omega]; rw [if_neg h, if_neg (by omega)]
    · by_cases h : r + k / 2 < N52 + 8; rw [if_pos h, if_pos (by omega), show 2 * (r + k / 2) + 1 = 2 * r + 1 + k by omega]; rw [if_neg h, if_neg (by omega)]
  · have hbn : Nat.beq (k % 2) 0 = false := Bool.eq_false_iff.mpr (fun h => hpar (Nat.eq_of_beq_eq_true h))
    rw [hbn, if_neg Bool.false_ne_true, hshr_eq _ hfo (k / 2) (by omega),
      show Nat.mul (Nat.add (k / 2) 1) W2 = Nat.mul W2 (k / 2 + 1) by simp only [Zg, Zh]; ring,
      EY _ hfe, Z9 (by omega : N52 + 8 - (k / 2 + 1) ≤ N52 + 8)]
    refine Prod.ext (zT fun r _ => ?_) (zT fun r _ => ?_)
    · by_cases h : r + k / 2 < N52 + 8; rw [if_pos h, if_pos (by omega), show 2 * (r + k / 2) + 1 = 2 * r + k by omega]; rw [if_neg h, if_neg (by omega)]
    · by_cases h : r < N52 + 8 - (k / 2 + 1); rw [if_pos h, if_pos (by omega), show 2 * (k / 2 + 1 + r) = 2 * r + 1 + k by omega]; rw [if_neg h, if_neg (by omega)]

theorem za7_64 {W2 N B0 c2 c3 c4 c5 c6 c7 : ℕ} (hW2 : 0 < W2) (f2 f3 f4 f5 f6 f7 : ℕ → ℕ)
    (hneg : ∀ r < N, 210 * f2 r + 105 * f4 r + 70 * f6 r ≤ B0 + (140 * f3 r + 84 * f5 r + 60 * f7 r)) :
    FZ (Nat.mul (zm W2 N) B0) c2 c3 c4 c5 c6 c7
      (word (2 ^ W2) N f2) (word (2 ^ W2) N f3) (word (2 ^ W2) N f4)
      (word (2 ^ W2) N f5) (word (2 ^ W2) N f6) (word (2 ^ W2) N f7) =
      (word (2 ^ W2) N (fun r => B0 + (140 * f3 r + 84 * f5 r + 60 * f7 r) - (210 * f2 r + 105 * f4 r + 70 * f6 r)),
       word (2 ^ W2) N (fun r => c2 * f2 r + c3 * f3 r + c4 * f4 r + c5 * f5 r + c6 * f6 r + c7 * f7 r)) := by
  unfold FZ; simp only [bindN_eq, Zg, Zh, ZN, QG W2 N hW2, ZQ]
  have Qo : word (2 ^ W2) N (fun r => f3 r * 140) + (word (2 ^ W2) N (fun r => f5 r * 84) + word (2 ^ W2) N (fun r => f7 r * 60)) =
      word (2 ^ W2) N (fun r => 140 * f3 r + 84 * f5 r + 60 * f7 r) := by rw [Z2, Z2]; exact zT fun r _ => by ring
  have hnegW : word (2 ^ W2) N (fun r => f2 r * 210) + (word (2 ^ W2) N (fun r => f4 r * 105) + word (2 ^ W2) N (fun r => f6 r * 70)) =
      word (2 ^ W2) N (fun r => 210 * f2 r + 105 * f4 r + 70 * f6 r) := by rw [Z2, Z2]; exact zT fun r _ => by ring
  have Ug : word (2 ^ W2) N (fun _ => 1 * B0) = word (2 ^ W2) N (fun _ => B0) := zT fun _ _ => Nat.one_mul _
  rw [Qo, hnegW, Ug, Z2, J4 _ _ _ _ hneg]; simp only [Z2]; exact Prod.ext rfl (zT fun r _ => by ring)

theorem EI64 {B0 s Jb u : ℕ} (hB0 : B0 ≤ 2 ^ 35) (hs : s ≤ 4) (hJb : Jb ≤ 1086720) (hu : u < 279296) :
    ZR B0 s Jb u < 2 ^ 75 := by
  dsimp only [ZR]
  calc ∑ p ∈ range (u + 1), B0 * (Jb + s * p)
      ≤ ∑ _p ∈ range (u + 1), 2 ^ 35 * (1086720 + 4 * 279296) := by
        apply Finset.sum_le_sum; intro p hp; have hp' := Finset.mem_range.mp hp
        exact Nat.mul_le_mul hB0 (Nat.add_le_add hJb (Nat.mul_le_mul hs (by omega)))
    _ = (u + 1) * (2 ^ 35 * (1086720 + 4 * 279296)) := by simp
    _ < 2 ^ 75 := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : u + 1 ≤ 279296)) (by decide +kernel)

theorem zex64 {s w4 w5 w6 w7 B0 Jb : ℕ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4)
    (hw4 : 4 ≤ w4) (hw5 : 5 ≤ w5) (hw6 : 6 ≤ w6) (hw7 : 7 ≤ w7)
    (zr : Bool) (p f2 f3 f4 f5 f6 f7 : ℕ)
    (hneg : 210 * f2 + 105 * f4 + 70 * f6 ≤ B0 + (140 * f3 + 84 * f5 + 60 * f7))
    (hlo : Qf s zr * f2 + Qg s zr * f3 + Qh s w4 zr * f4 +
           Qi s w5 zr * f5 + Qj s w6 zr * f6 + Qk s w7 zr * f7 ≤
           (B0 + (140 * f3 + 84 * f5 + 60 * f7) - (210 * f2 + 105 * f4 + 70 * f6)) * (Jb + s * p)) :
    let d0 := B0 + (140 * f3 + 84 * f5 + 60 * f7) - (210 * f2 + 105 * f4 + 70 * f6)
    let sw := Qf s zr * f2 + Qg s zr * f3 + Qh s w4 zr * f4 + Qi s w5 zr * f5 + Qj s w6 zr * f6 + Qk s w7 zr * f7
    ((if !zr then d0 * (Jb + s * p) - sw else d0 * (Jb + s * p) + sw : ℕ) : ℤ) =
      (B0 * (Jb + s * p) : ℤ) +
      (140 * (((Jb : ℤ) - (rOf s 3 : ℤ) + (if zr then (3 * s : ℤ) else -(3 * s : ℤ)) + (s * p : ℤ)) * (f3 : ℤ)) +
       84 * (((Jb : ℤ) - (rOf s 5 : ℤ) + (if zr then (w5 * s : ℤ) else -(w5 * s : ℤ)) + (s * p : ℤ)) * (f5 : ℤ)) +
       60 * (((Jb : ℤ) - (rOf s 7 : ℤ) + (if zr then (w7 * s : ℤ) else -(w7 * s : ℤ)) + (s * p : ℤ)) * (f7 : ℤ))) -
      (210 * (((Jb : ℤ) - (rOf s 2 : ℤ) + (if zr then -(2 * s : ℤ) else (2 * s : ℤ)) + (s * p : ℤ)) * (f2 : ℤ)) +
       105 * (((Jb : ℤ) - (rOf s 4 : ℤ) + (if zr then -(w4 * s : ℤ) else (w4 * s : ℤ)) + (s * p : ℤ)) * (f4 : ℤ)) +
       70 * (((Jb : ℤ) - (rOf s 6 : ℤ) + (if zr then -(w6 * s : ℤ) else (w6 * s : ℤ)) + (s * p : ℤ)) * (f6 : ℤ))) := by
  intro d0 sw
  have hd0Z : (d0 : ℤ) = (B0 : ℤ) + (140 * (f3 : ℤ) + 84 * (f5 : ℤ) + 60 * (f7 : ℤ)) - (210 * (f2 : ℤ) + 105 * (f4 : ℤ) + 70 * (f6 : ℤ)) := by
    dsimp only [d0]; rw [Int.ofNat_sub hneg]; push_cast; ring
  have hr_le : rOf s 2 ≤ 2 * s ∧ rOf s 3 ≤ 3 * s ∧ rOf s 4 ≤ w4 * s ∧ rOf s 5 ≤ w5 * s ∧ rOf s 6 ≤ w6 * s ∧ rOf s 7 ≤ w7 * s := by
    interval_cases s <;> simp only [rOf] <;> omega
  cases zr
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; rw [Int.ofNat_sub hlo]
    dsimp only [sw, Qf, Qg, Qh, Qi, Qj, Qk]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast
    rw [Int.ofNat_sub hr_le.1, Int.ofNat_sub hr_le.2.2.1, Int.ofNat_sub hr_le.2.2.2.2.1, hd0Z]; push_cast; ring
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [sw, Qf, Qg, Qh, Qi, Qj, Qk]; simp only [↓reduceIte]; push_cast
    rw [Int.ofNat_sub hr_le.2.1, Int.ofNat_sub hr_le.2.2.2.1, Int.ofNat_sub hr_le.2.2.2.2.2, hd0Z]; push_cast; ring


end GridCheck64

end
