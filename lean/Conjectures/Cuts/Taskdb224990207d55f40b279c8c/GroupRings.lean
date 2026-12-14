import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Parameters

-- ============================================================================
-- 1. GroupEven: Z/qZ^* iso C_2^r x C_m (and C_2 x C_4 x C_4 for q=80)
-- ============================================================================
namespace Even4AP.GroupEven
open Finset Polynomial PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer

def signBits : ℕ → ℕ
  | 20 => 1
  | 24 => 2
  | 28 => 1
  | 36 => 1
  | 40 => 2
  | 44 => 1
  | 48 => 2
  | 52 => 1
  | 56 => 2
  | 60 => 2
  | 68 => 1
  | 72 => 2
  | 76 => 1
  | 80 => 1
  | 84 => 2
  | 88 => 2
  | 92 => 1
  | 96 => 2
  | 100 => 1
  | 104 => 2
  | _ => 1

def cycm : ℕ → ℕ
  | 20 => 4
  | 24 => 2
  | 28 => 6
  | 36 => 6
  | 40 => 4
  | 44 => 10
  | 48 => 4
  | 52 => 12
  | 56 => 6
  | 60 => 4
  | 68 => 16
  | 72 => 6
  | 76 => 18
  | 80 => 16
  | 84 => 6
  | 88 => 10
  | 92 => 22
  | 96 => 8
  | 100 => 20
  | 104 => 12
  | _ => 1

def signOrder (q : ℕ) : ℕ := 2 ^ signBits q

def size (q : ℕ) : ℕ := signOrder q * cycm q

def gen1 : ℕ → ℕ
  | 20 => 11
  | 24 => 7
  | 28 => 15
  | 36 => 19
  | 40 => 31
  | 44 => 23
  | 48 => 31
  | 52 => 27
  | 56 => 15
  | 60 => 31
  | 68 => 35
  | 72 => 55
  | 76 => 39
  | 80 => 31
  | 84 => 43
  | 88 => 23
  | 92 => 47
  | 96 => 31
  | 100 => 51
  | 104 => 79
  | _ => 1

def gen2 : ℕ → ℕ
  | 20 => 1
  | 24 => 13
  | 28 => 1
  | 36 => 1
  | 40 => 21
  | 44 => 1
  | 48 => 17
  | 52 => 1
  | 56 => 29
  | 60 => 41
  | 68 => 1
  | 72 => 37
  | 76 => 1
  | 80 => 21
  | 84 => 29
  | 88 => 45
  | 92 => 1
  | 96 => 65
  | 100 => 1
  | 104 => 53
  | _ => 1

def genM : ℕ → ℕ
  | 20 => 17
  | 24 => 17
  | 28 => 17
  | 36 => 29
  | 40 => 17
  | 44 => 13
  | 48 => 37
  | 52 => 41
  | 56 => 17
  | 60 => 37
  | 68 => 37
  | 72 => 65
  | 76 => 21
  | 80 => 17
  | 84 => 73
  | 88 => 57
  | 92 => 5
  | 96 => 37
  | 100 => 77
  | 104 => 41
  | _ => 1

def res (q c : ℕ) : ℕ :=
  let s := c / cycm q
  let e := Nat.mod c (cycm q)
  if q = 80 then
    Nat.mod (31 ^ s * 21 ^ (e / 4) * 17 ^ (Nat.mod e 4)) 80
  else
    Nat.mod (gen1 q ^ (Nat.mod s 2) * gen2 q ^ (s / 2) * genM q ^ e) q

def locate (q a : ℕ) : ℕ := ((List.range (size q)).map (res q)).idxOf a

def cls (q n : ℕ) : ℕ := locate q (Nat.mod n q)

def opE (q a b : ℕ) : ℕ :=
  if q = 80 then
    4 * Nat.mod (a / 4 + b / 4) 4 + Nat.mod (a + b) 4
  else
    Nat.mod (a + b) (cycm q)

def subE (q a b : ℕ) : ℕ :=
  if q = 80 then
    4 * Nat.mod (a / 4 + 4 - b / 4) 4 + Nat.mod (Nat.mod a 4 + 4 - Nat.mod b 4) 4
  else
    Nat.mod (a + cycm q - b) (cycm q)

def op (q i j : ℕ) : ℕ :=
  let s := (i / cycm q) ^^^ (j / cycm q)
  let e := opE q (Nat.mod i (cycm q)) (Nat.mod j (cycm q))
  s * cycm q + e

def subClass (q c i : ℕ) : ℕ :=
  let s := (c / cycm q) ^^^ (i / cycm q)
  let e := subE q (Nat.mod c (cycm q)) (Nat.mod i (cycm q))
  s * cycm q + e

theorem size_pos {q : ℕ} (hm : Even4AP.Good20 q) : 0 < size q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem cycm_pos {q : ℕ} (hm : Even4AP.Good20 q) : 0 < cycm q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem q_pos {q : ℕ} (hm : Even4AP.Good20 q) : 0 < q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem res_lt {q : ℕ} (hm : Even4AP.Good20 q) (c : ℕ) : res q c < q := by
  unfold res
  split_ifs with h80
  · subst h80; exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (q_pos hm)

theorem signOrder_le_4 {q : ℕ} (hm : Even4AP.Good20 q) : signOrder q = 2 ∨ signOrder q = 4 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem size_eq_totient {q : ℕ} (hm : Even4AP.Good20 q) : size q = q.totient := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem opE_lt {q a b : ℕ} (hm : Even4AP.Good20 q) : opE q a b < cycm q := by
  unfold opE
  split_ifs with h80
  · subst h80
    change 4 * Nat.mod (a / 4 + b / 4) 4 + Nat.mod (a + b) 4 < 16
    have h1 : Nat.mod (a / 4 + b / 4) 4 < 4 := Nat.mod_lt _ (by decide)
    have h2 : Nat.mod (a + b) 4 < 4 := Nat.mod_lt _ (by decide)
    omega
  · exact Nat.mod_lt _ (cycm_pos hm)

theorem subE_lt {q a b : ℕ} (hm : Even4AP.Good20 q) : subE q a b < cycm q := by
  unfold subE
  split_ifs with h80
  · subst h80
    change 4 * Nat.mod (a / 4 + 4 - b / 4) 4 + Nat.mod (Nat.mod a 4 + 4 - Nat.mod b 4) 4 < 16
    have h1 : Nat.mod (a / 4 + 4 - b / 4) 4 < 4 := Nat.mod_lt _ (by decide)
    have h2 : Nat.mod (Nat.mod a 4 + 4 - Nat.mod b 4) 4 < 4 := Nat.mod_lt _ (by decide)
    omega
  · exact Nat.mod_lt _ (cycm_pos hm)

private theorem xor_lt_2_or_4 {k a b : ℕ} (hk : k = 2 ∨ k = 4) (ha : a < k) (hb : b < k) : a ^^^ b < k := by
  rcases hk with rfl | rfl
  · have : ∀ x y : Fin 2, x.val ^^^ y.val < 2 := by decide
    exact this ⟨a, ha⟩ ⟨b, hb⟩
  · have : ∀ x y : Fin 4, x.val ^^^ y.val < 4 := by decide
    exact this ⟨a, ha⟩ ⟨b, hb⟩

theorem op_lt {q i j : ℕ} (hm : Even4AP.Good20 q) (hi : i < size q) (hj : j < size q) : op q i j < size q := by
  unfold size at hi hj ⊢
  have hsi : i / cycm q < signOrder q := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hsj : j / cycm q < signOrder q := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hs := xor_lt_2_or_4 (signOrder_le_4 hm) hsi hsj
  have he : opE q (Nat.mod i (cycm q)) (Nat.mod j (cycm q)) < cycm q := opE_lt hm
  have h1 : (((i / cycm q) ^^^ (j / cycm q)) + 1) * cycm q ≤ signOrder q * cycm q := Nat.mul_le_mul_right _ hs
  rw [Nat.add_mul, Nat.one_mul] at h1
  unfold op
  dsimp only
  exact (Nat.add_lt_add_left he _).trans_le h1

theorem subClass_lt {q c i : ℕ} (hm : Even4AP.Good20 q) (hc : c < size q) (hi : i < size q) :
    subClass q c i < size q := by
  unfold size at hc hi ⊢
  have hsc : c / cycm q < signOrder q := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hsi : i / cycm q < signOrder q := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hs := xor_lt_2_or_4 (signOrder_le_4 hm) hsc hsi
  have he : subE q (Nat.mod c (cycm q)) (Nat.mod i (cycm q)) < cycm q := subE_lt hm
  have h1 : (((c / cycm q) ^^^ (i / cycm q)) + 1) * cycm q ≤ signOrder q * cycm q := Nat.mul_le_mul_right _ hs
  rw [Nat.add_mul, Nat.one_mul] at h1
  unfold subClass
  dsimp only
  exact (Nat.add_lt_add_left he _).trans_le h1

private theorem opE_iff {q a b c : ℕ} (hm : Even4AP.Good20 q)
    (ha : a < cycm q) (hb : b < cycm q) (hc : c < cycm q) :
    opE q a b = c ↔ b = subE q c a := by
  unfold opE subE
  split_ifs with h80
  · subst h80
    have h16 : ∀ x y z : Fin 16,
        (4 * Nat.mod (x.val / 4 + y.val / 4) 4 + Nat.mod (x.val + y.val) 4 = z.val ↔
         y.val = 4 * Nat.mod (z.val / 4 + 4 - x.val / 4) 4 + Nat.mod (Nat.mod z.val 4 + 4 - Nat.mod x.val 4) 4) := by
      decide +kernel
    exact h16 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
  · have inv : ∀ x y z m : ℕ, x < m → y < m → z < m →
        (Nat.mod (x + y) m = z ↔ y = Nat.mod (z + m - x) m) := by
      intro x y z m hx hy hz
      have step (u : ℕ) (hu : u < m + m) : Nat.mod u m = if u < m then u else u - m := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have e : u = (u - m) + m := by omega
          exact (congrArg (fun t => Nat.mod t m) e).trans ((Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt (by omega)))
      rw [step (x + y) (by omega), step (z + m - x) (by omega)]
      split_ifs <;> omega
    exact inv a b c (cycm q) ha hb hc

theorem op_iff {q i j c : ℕ} (hm : Even4AP.Good20 q)
    (hi : i < size q) (hj : j < size q) (hc : c < size q) :
    op q i j = c ↔ j = subClass q c i := by
  let m := cycm q
  have mp := cycm_pos hm
  unfold size at hi hj hc
  have hsi : i / m < 4 := (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])).trans_le (by rcases signOrder_le_4 hm with h | h <;> omega)
  have hsj : j / m < 4 := (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])).trans_le (by rcases signOrder_le_4 hm with h | h <;> omega)
  have hsc : c / m < 4 := (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])).trans_le (by rcases signOrder_le_4 hm with h | h <;> omega)
  have hxor : ∀ x y z : Fin 4, (x.val ^^^ y.val = z.val ↔ y.val = z.val ^^^ x.val) := by decide
  have hx := hxor ⟨i / m, hsi⟩ ⟨j / m, hsj⟩ ⟨c / m, hsc⟩
  have he := opE_iff hm (Nat.mod_lt i mp) (Nat.mod_lt j mp) (Nat.mod_lt c mp)
  have hop := opE_lt hm (a := Nat.mod i m) (b := Nat.mod j m)
  have hsub := subE_lt hm (a := Nat.mod c m) (b := Nat.mod i m)
  have dm_op : (op q i j) / m = (i / m) ^^^ (j / m) ∧ Nat.mod (op q i j) m = opE q (Nat.mod i m) (Nat.mod j m) := by
    unfold op
    dsimp only
    rw [Nat.add_comm]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_div_right _ _ mp, Nat.div_eq_of_lt hop, Nat.zero_add]
    · exact (Nat.add_mul_mod_self_right (opE q (Nat.mod i m) (Nat.mod j m)) ((i / m) ^^^ (j / m)) m).trans
        (Nat.mod_eq_of_lt hop)
  have dm_sub : (subClass q c i) / m = (c / m) ^^^ (i / m) ∧ Nat.mod (subClass q c i) m = subE q (Nat.mod c m) (Nat.mod i m) := by
    unfold subClass
    dsimp only
    rw [Nat.add_comm]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_div_right _ _ mp, Nat.div_eq_of_lt hsub, Nat.zero_add]
    · exact (Nat.add_mul_mod_self_right (subE q (Nat.mod c m) (Nat.mod i m)) ((c / m) ^^^ (i / m)) m).trans
        (Nat.mod_eq_of_lt hsub)
  constructor
  · intro h
    have d1 : (op q i j) / m = c / m := congrArg (· / m) h
    have m1 : Nat.mod (op q i j) m = Nat.mod c m := congrArg (fun x => Nat.mod x m) h
    rw [dm_op.1] at d1; rw [dm_op.2] at m1
    have sj : j / m = (c / m) ^^^ (i / m) := hx.mp d1
    have mj : Nat.mod j m = subE q (Nat.mod c m) (Nat.mod i m) := he.mp m1
    rw [← dm_sub.1] at sj; rw [← dm_sub.2] at mj
    exact (Nat.div_add_mod j m).symm.trans ((congrArg₂ (fun x y => m * x + y) sj mj).trans (Nat.div_add_mod (subClass q c i) m))
  · intro h
    have d1 : j / m = (subClass q c i) / m := congrArg (· / m) h
    have m1 : Nat.mod j m = Nat.mod (subClass q c i) m := congrArg (fun x => Nat.mod x m) h
    rw [dm_sub.1] at d1; rw [dm_sub.2] at m1
    have sc : (i / m) ^^^ (j / m) = c / m := hx.mpr d1
    have mc : opE q (Nat.mod i m) (Nat.mod j m) = Nat.mod c m := he.mpr m1
    rw [← dm_op.1] at sc; rw [← dm_op.2] at mc
    exact (Nat.div_add_mod (op q i j) m).symm.trans ((congrArg₂ (fun x y => m * x + y) sc mc).trans (Nat.div_add_mod c m))

private theorem res_op_20 : ∀ i j : Fin (size 20), res 20 (op 20 i.val j.val) = Nat.mod (res 20 i.val * res 20 j.val) 20 := by decide +kernel
private theorem res_inj_20 : ∀ i j : Fin (size 20), res 20 i.val = res 20 j.val → i = j := by decide +kernel
private theorem res_surj_20 : ∀ a : Fin 20, a.val.Coprime 20 → locate 20 a.val < size 20 ∧ res 20 (locate 20 a.val) = a.val := by decide +kernel
private theorem res_op_24 : ∀ i j : Fin (size 24), res 24 (op 24 i.val j.val) = Nat.mod (res 24 i.val * res 24 j.val) 24 := by decide +kernel
private theorem res_inj_24 : ∀ i j : Fin (size 24), res 24 i.val = res 24 j.val → i = j := by decide +kernel
private theorem res_surj_24 : ∀ a : Fin 24, a.val.Coprime 24 → locate 24 a.val < size 24 ∧ res 24 (locate 24 a.val) = a.val := by decide +kernel
private theorem res_op_28 : ∀ i j : Fin (size 28), res 28 (op 28 i.val j.val) = Nat.mod (res 28 i.val * res 28 j.val) 28 := by decide +kernel
private theorem res_inj_28 : ∀ i j : Fin (size 28), res 28 i.val = res 28 j.val → i = j := by decide +kernel
private theorem res_surj_28 : ∀ a : Fin 28, a.val.Coprime 28 → locate 28 a.val < size 28 ∧ res 28 (locate 28 a.val) = a.val := by decide +kernel
private theorem res_op_36 : ∀ i j : Fin (size 36), res 36 (op 36 i.val j.val) = Nat.mod (res 36 i.val * res 36 j.val) 36 := by decide +kernel
private theorem res_inj_36 : ∀ i j : Fin (size 36), res 36 i.val = res 36 j.val → i = j := by decide +kernel
private theorem res_surj_36 : ∀ a : Fin 36, a.val.Coprime 36 → locate 36 a.val < size 36 ∧ res 36 (locate 36 a.val) = a.val := by decide +kernel
private theorem res_op_40 : ∀ i j : Fin (size 40), res 40 (op 40 i.val j.val) = Nat.mod (res 40 i.val * res 40 j.val) 40 := by decide +kernel
private theorem res_inj_40 : ∀ i j : Fin (size 40), res 40 i.val = res 40 j.val → i = j := by decide +kernel
private theorem res_surj_40 : ∀ a : Fin 40, a.val.Coprime 40 → locate 40 a.val < size 40 ∧ res 40 (locate 40 a.val) = a.val := by decide +kernel
private theorem res_op_44 : ∀ i j : Fin (size 44), res 44 (op 44 i.val j.val) = Nat.mod (res 44 i.val * res 44 j.val) 44 := by decide +kernel
private theorem res_inj_44 : ∀ i j : Fin (size 44), res 44 i.val = res 44 j.val → i = j := by decide +kernel
private theorem res_surj_44 : ∀ a : Fin 44, a.val.Coprime 44 → locate 44 a.val < size 44 ∧ res 44 (locate 44 a.val) = a.val := by decide +kernel
private theorem res_op_48 : ∀ i j : Fin (size 48), res 48 (op 48 i.val j.val) = Nat.mod (res 48 i.val * res 48 j.val) 48 := by decide +kernel
private theorem res_inj_48 : ∀ i j : Fin (size 48), res 48 i.val = res 48 j.val → i = j := by decide +kernel
private theorem res_surj_48 : ∀ a : Fin 48, a.val.Coprime 48 → locate 48 a.val < size 48 ∧ res 48 (locate 48 a.val) = a.val := by decide +kernel
private theorem res_op_52 : ∀ i j : Fin (size 52), res 52 (op 52 i.val j.val) = Nat.mod (res 52 i.val * res 52 j.val) 52 := by decide +kernel
private theorem res_inj_52 : ∀ i j : Fin (size 52), res 52 i.val = res 52 j.val → i = j := by decide +kernel
private theorem res_surj_52 : ∀ a : Fin 52, a.val.Coprime 52 → locate 52 a.val < size 52 ∧ res 52 (locate 52 a.val) = a.val := by decide +kernel
private theorem res_op_56 : ∀ i j : Fin (size 56), res 56 (op 56 i.val j.val) = Nat.mod (res 56 i.val * res 56 j.val) 56 := by decide +kernel
private theorem res_inj_56 : ∀ i j : Fin (size 56), res 56 i.val = res 56 j.val → i = j := by decide +kernel
private theorem res_surj_56 : ∀ a : Fin 56, a.val.Coprime 56 → locate 56 a.val < size 56 ∧ res 56 (locate 56 a.val) = a.val := by decide +kernel
private theorem res_op_60 : ∀ i j : Fin (size 60), res 60 (op 60 i.val j.val) = Nat.mod (res 60 i.val * res 60 j.val) 60 := by decide +kernel
private theorem res_inj_60 : ∀ i j : Fin (size 60), res 60 i.val = res 60 j.val → i = j := by decide +kernel
private theorem res_surj_60 : ∀ a : Fin 60, a.val.Coprime 60 → locate 60 a.val < size 60 ∧ res 60 (locate 60 a.val) = a.val := by decide +kernel
private theorem res_op_68 : ∀ i j : Fin (size 68), res 68 (op 68 i.val j.val) = Nat.mod (res 68 i.val * res 68 j.val) 68 := by decide +kernel
private theorem res_inj_68 : ∀ i j : Fin (size 68), res 68 i.val = res 68 j.val → i = j := by decide +kernel
private theorem res_surj_68 : ∀ a : Fin 68, a.val.Coprime 68 → locate 68 a.val < size 68 ∧ res 68 (locate 68 a.val) = a.val := by decide +kernel
private theorem res_op_72 : ∀ i j : Fin (size 72), res 72 (op 72 i.val j.val) = Nat.mod (res 72 i.val * res 72 j.val) 72 := by decide +kernel
private theorem res_inj_72 : ∀ i j : Fin (size 72), res 72 i.val = res 72 j.val → i = j := by decide +kernel
private theorem res_surj_72 : ∀ a : Fin 72, a.val.Coprime 72 → locate 72 a.val < size 72 ∧ res 72 (locate 72 a.val) = a.val := by decide +kernel
private theorem res_op_76 : ∀ i j : Fin (size 76), res 76 (op 76 i.val j.val) = Nat.mod (res 76 i.val * res 76 j.val) 76 := by decide +kernel
private theorem res_inj_76 : ∀ i j : Fin (size 76), res 76 i.val = res 76 j.val → i = j := by decide +kernel
private theorem res_surj_76 : ∀ a : Fin 76, a.val.Coprime 76 → locate 76 a.val < size 76 ∧ res 76 (locate 76 a.val) = a.val := by decide +kernel
private theorem res_op_80 : ∀ i j : Fin (size 80), res 80 (op 80 i.val j.val) = Nat.mod (res 80 i.val * res 80 j.val) 80 := by decide +kernel
private theorem res_inj_80 : ∀ i j : Fin (size 80), res 80 i.val = res 80 j.val → i = j := by decide +kernel
private theorem res_surj_80 : ∀ a : Fin 80, a.val.Coprime 80 → locate 80 a.val < size 80 ∧ res 80 (locate 80 a.val) = a.val := by decide +kernel
private theorem res_op_84 : ∀ i j : Fin (size 84), res 84 (op 84 i.val j.val) = Nat.mod (res 84 i.val * res 84 j.val) 84 := by decide +kernel
private theorem res_inj_84 : ∀ i j : Fin (size 84), res 84 i.val = res 84 j.val → i = j := by decide +kernel
private theorem res_surj_84 : ∀ a : Fin 84, a.val.Coprime 84 → locate 84 a.val < size 84 ∧ res 84 (locate 84 a.val) = a.val := by decide +kernel
private theorem res_op_88 : ∀ i j : Fin (size 88), res 88 (op 88 i.val j.val) = Nat.mod (res 88 i.val * res 88 j.val) 88 := by decide +kernel
private theorem res_inj_88 : ∀ i j : Fin (size 88), res 88 i.val = res 88 j.val → i = j := by decide +kernel
private theorem res_surj_88 : ∀ a : Fin 88, a.val.Coprime 88 → locate 88 a.val < size 88 ∧ res 88 (locate 88 a.val) = a.val := by decide +kernel
private theorem res_op_92 : ∀ i j : Fin (size 92), res 92 (op 92 i.val j.val) = Nat.mod (res 92 i.val * res 92 j.val) 92 := by decide +kernel
private theorem res_inj_92 : ∀ i j : Fin (size 92), res 92 i.val = res 92 j.val → i = j := by decide +kernel
private theorem res_surj_92 : ∀ a : Fin 92, a.val.Coprime 92 → locate 92 a.val < size 92 ∧ res 92 (locate 92 a.val) = a.val := by decide +kernel
private theorem res_op_96 : ∀ i j : Fin (size 96), res 96 (op 96 i.val j.val) = Nat.mod (res 96 i.val * res 96 j.val) 96 := by decide +kernel
private theorem res_inj_96 : ∀ i j : Fin (size 96), res 96 i.val = res 96 j.val → i = j := by decide +kernel
private theorem res_surj_96 : ∀ a : Fin 96, a.val.Coprime 96 → locate 96 a.val < size 96 ∧ res 96 (locate 96 a.val) = a.val := by decide +kernel
private theorem res_op_100 : ∀ i j : Fin (size 100), res 100 (op 100 i.val j.val) = Nat.mod (res 100 i.val * res 100 j.val) 100 := by decide +kernel
private theorem res_inj_100 : ∀ i j : Fin (size 100), res 100 i.val = res 100 j.val → i = j := by decide +kernel
private theorem res_surj_100 : ∀ a : Fin 100, a.val.Coprime 100 → locate 100 a.val < size 100 ∧ res 100 (locate 100 a.val) = a.val := by decide +kernel
private theorem res_op_104 : ∀ i j : Fin (size 104), res 104 (op 104 i.val j.val) = Nat.mod (res 104 i.val * res 104 j.val) 104 := by decide +kernel
private theorem res_inj_104 : ∀ i j : Fin (size 104), res 104 i.val = res 104 j.val → i = j := by decide +kernel
private theorem res_surj_104 : ∀ a : Fin 104, a.val.Coprime 104 → locate 104 a.val < size 104 ∧ res 104 (locate 104 a.val) = a.val := by decide +kernel

theorem res_op {q i j : ℕ} (hm : Even4AP.Good20 q) (hi : i < size q) (hj : j < size q) :
    res q (op q i j) = Nat.mod (res q i * res q j) q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact res_op_20 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_24 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_28 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_36 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_40 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_44 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_48 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_52 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_56 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_60 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_68 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_72 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_76 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_80 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_84 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_88 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_92 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_96 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_100 ⟨i, hi⟩ ⟨j, hj⟩
  · exact res_op_104 ⟨i, hi⟩ ⟨j, hj⟩

theorem res_inj {q i j : ℕ} (hm : Even4AP.Good20 q) (hi : i < size q) (hj : j < size q)
    (heq : res q i = res q j) : i = j := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Fin.ext_iff.mp (res_inj_20 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_24 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_28 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_36 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_40 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_44 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_48 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_52 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_56 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_60 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_68 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_72 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_76 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_80 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_84 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_88 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_92 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_96 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_100 ⟨i, hi⟩ ⟨j, hj⟩ heq)
  · exact Fin.ext_iff.mp (res_inj_104 ⟨i, hi⟩ ⟨j, hj⟩ heq)

theorem cls_spec {q n : ℕ} (hm : Even4AP.Good20 q) (hn : n.Coprime q) :
    cls q n < size q ∧ res q (cls q n) = Nat.mod n q := by
  have hc : (Nat.mod n q).Coprime q := by
    change Nat.gcd (Nat.mod n q) q = 1
    exact (Nat.gcd_rec q n).symm.trans ((Nat.gcd_comm q n).trans hn)
  unfold cls
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact res_surj_20 ⟨Nat.mod n 20, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_24 ⟨Nat.mod n 24, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_28 ⟨Nat.mod n 28, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_36 ⟨Nat.mod n 36, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_40 ⟨Nat.mod n 40, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_44 ⟨Nat.mod n 44, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_48 ⟨Nat.mod n 48, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_52 ⟨Nat.mod n 52, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_56 ⟨Nat.mod n 56, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_60 ⟨Nat.mod n 60, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_68 ⟨Nat.mod n 68, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_72 ⟨Nat.mod n 72, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_76 ⟨Nat.mod n 76, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_80 ⟨Nat.mod n 80, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_84 ⟨Nat.mod n 84, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_88 ⟨Nat.mod n 88, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_92 ⟨Nat.mod n 92, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_96 ⟨Nat.mod n 96, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_100 ⟨Nat.mod n 100, Nat.mod_lt n (by decide)⟩ hc
  · exact res_surj_104 ⟨Nat.mod n 104, Nat.mod_lt n (by decide)⟩ hc

theorem cls_mul {q a b : ℕ} (hm : Even4AP.Good20 q) (ha : a.Coprime q) (hb : b.Coprime q) :
    cls q (a * b) = op q (cls q a) (cls q b) := by
  have hsa := cls_spec hm ha
  have hsb := cls_spec hm hb
  have hsab := cls_spec hm (ha.mul_left hb)
  have hop := op_lt hm hsa.1 hsb.1
  apply res_inj hm hsab.1 hop
  rw [hsab.2, res_op hm hsa.1 hsb.1, hsa.2, hsb.2]
  exact Nat.mul_mod a b q

theorem cls_eq_iff {q n c : ℕ} (hm : Even4AP.Good20 q) (hn : n.Coprime q) (hc : c < size q) :
    cls q n = c ↔ Nat.mod n q = res q c := by
  have hs := cls_spec hm hn
  constructor
  · intro h; rw [← h, hs.2]
  · intro h; exact res_inj hm hs.1 hc (hs.2.trans h)

theorem product_unit {q B k : ℕ} (hm : Even4AP.Good20 q) (t : Tuple B k) : (product t).Coprime q := by
  have qd5 : q ∣ LogShort.wheel ^ 5 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold product
  exact Nat.Coprime.prod_left fun i _ => ((t i).prop.2.pow_right 5).coprime_dvd_right qd5

noncomputable def tuplePolyEven (q B : ℕ) (bin : ℕ → ℕ) (k c : ℕ) : ℕ[X] :=
  ∑ t : Tuple B k, if cls q (product t) = c then X ^ index bin t else 0

theorem poly_coeff20 {q : ℕ} (hm : Even4AP.Good20 q) (B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) (hc : c < size q) :
    (tuplePolyEven q B bin k c).coeff i = BinTransfer.count q B bin k (res q c) i := by
  rw [BinTransfer.count_tuples, tuplePolyEven, finsetSum_coeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hiff := cls_eq_iff hm (product_unit hm t) hc
  have hmod : Nat.mod (res q c) q = res q c := Nat.mod_eq_of_lt (res_lt hm c)
  by_cases h : cls q (product t) = c
  · rw [ite_eq_left h, coeff_X_pow]
    by_cases h2 : index bin t = i
    · rw [ite_eq_left h2.symm, ite_eq_left ⟨h2, (hiff.mp h).trans hmod.symm⟩]
    · rw [ite_eq_right (Ne.symm h2), ite_eq_right (fun e => h2 e.1)]
  · rw [ite_eq_right h, coeff_zero, ite_eq_right (fun e => h (hiff.mpr (e.2.trans hmod)))]

theorem poly_add20 {q : ℕ} (hm : Even4AP.Good20 q) (B : ℕ) (bin : ℕ → ℕ) (a b c : ℕ) (hc : c < size q) :
    tuplePolyEven q B bin (a + b) c =
      ∑ d ∈ range (size q), tuplePolyEven q B bin a d * tuplePolyEven q B bin b (subClass q c d) := by
  unfold tuplePolyEven
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom B) a b)
    (fun t : Tuple B (a + b) => (if cls q (product t) = c then X ^ index bin t else 0 : ℕ[X])),
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hu := (cls_spec hm (product_unit hm u)).1
  have hv := (cls_spec hm (product_unit hm v)).1
  have hp : product (Fin.appendEquiv (α := Atom B) a b (u, v)) = product u * product v := by
    unfold product
    rw [Fin.prod_univ_add]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => congrArg value (Fin.append_left _ _ i)
    · exact Finset.prod_congr rfl fun i _ => congrArg value (Fin.append_right _ _ i)
  have hi : index bin (Fin.appendEquiv (α := Atom B) a b (u, v)) = index bin u + index bin v := by
    unfold index
    rw [Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => congrArg (fun a => bin (AtomTuples.value a)) (Fin.append_left _ _ i)
    · exact Finset.sum_congr rfl fun i _ => congrArg (fun a => bin (AtomTuples.value a)) (Fin.append_right _ _ i)
  have hmul : cls q (product (Fin.appendEquiv (α := Atom B) a b (u, v))) = op q (cls q (product u)) (cls q (product v)) := by
    rw [hp, cls_mul hm (product_unit hm u) (product_unit hm v)]
  have key := op_iff hm hu hv hc
  rw [hmul, hi, pow_add]
  rw [Finset.sum_eq_single (cls q (product u))]
  · rw [ite_eq_left rfl]
    by_cases h : op q (cls q (product u)) (cls q (product v)) = c
    · rw [ite_eq_left h, ite_eq_left (key.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun e => h (key.mpr e)), mul_zero]
  · intro d _ hd
    rw [ite_eq_right (Ne.symm hd), zero_mul]
  · intro h
    exact (h (mem_range.mpr hu)).elim

end Even4AP.GroupEven

-- ============================================================================
-- 2. HistBankEven: refMod q in {9, 25, 49} (r = 1 direct reuse)
-- ============================================================================
namespace Even4AP.HistBankEven
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.HistSieve PrimePowerAP.TileEdges PrimePowerAP.HistTile PrimePowerAP.HistBank
open PrimePowerAP.BinTransfer PrimePowerAP.Mesh

def startBinAt20 (q t : ℕ) : ℕ := Even4AP.baseBin q + 256 * t

noncomputable def e20 (q j : ℕ) : ℕ := HistTile.e (Even4AP.refMod q) j

noncomputable def hist20 (q a j : ℕ) : ℕ := BinTransfer.count q bound (logBin (Even4AP.rate q)) 1 a j

theorem rate_eq {q : ℕ} (hm : Even4AP.Good20 q) :
    Even4AP.rate q = Mesh.rate (Even4AP.refMod q) := by
  unfold Even4AP.rate
  have h12 : q ≠ 12 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp [h12]

theorem baseBin_eq {q : ℕ} (hm : Even4AP.Good20 q) :
    Even4AP.baseBin q = Mesh.baseBin (Even4AP.refMod q) := by
  unfold Even4AP.baseBin
  have h12 : q ≠ 12 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp [h12]

theorem capBin_eq {q : ℕ} (hm : Even4AP.Good20 q) :
    Even4AP.capBin q = Mesh.capBin (Even4AP.refMod q) := by
  unfold Even4AP.capBin
  have h12 : q ≠ 12 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp [h12]

theorem startBin_eq {q : ℕ} (hm : Even4AP.Good20 q) :
    Even4AP.startBin q = Mesh.startBin (Even4AP.refMod q) := by
  unfold Even4AP.startBin
  have h12 : q ≠ 12 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp [h12]

theorem baseLength_eq {q : ℕ} (hm : Even4AP.Good20 q) :
    Even4AP.baseLength q = PackedPower.baseLength (Even4AP.refMod q) := by
  unfold Even4AP.baseLength PackedPower.baseLength
  rw [capBin_eq hm, baseBin_eq hm]

theorem e20_mono (q : ℕ) : Monotone (e20 q) := HistTile.e_mono (Even4AP.refMod q)

theorem refMod_le_q {q : ℕ} (hm : Even4AP.Good20 q) : Even4AP.refMod q ≤ q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem gap20 {q : ℕ} (hm : Even4AP.Good20 q) (j : ℕ) : e20 q (j + 1) - e20 q j ≤ 250 * q :=
  (HistTile.gap (Even4AP.refGood20 hm) j).trans (Nat.mul_le_mul_left 250 (refMod_le_q hm))

private theorem count_one_eq (q B : ℕ) (R : ℕ+) (a j : ℕ) :
    BinTransfer.count q B (logBin R) 1 a j =
      ((Ico (ideal R j) (ideal R (j + 1))).filter
        (fun m => 1 < m ∧ m ≤ B ∧ m.Coprime LogShort.wheel ∧ Nat.mod m q = Nat.mod a q)).card := by
  classical
  have char (m : ℕ) (hm0 : 0 < m) :
      logBin R m = j ↔ m ∈ Ico (ideal R j) (ideal R (j + 1)) := by
    rw [mem_Ico, ideal_log hm0, ← not_le, ideal_log hm0]
    omega
  rw [BinTransfer.count_tuples, ← Finset.card_filter]
  apply Finset.card_bij (fun t _ => AtomTuples.value (t 0))
  · intro t ht
    rw [Finset.mem_filter] at ht
    have h0 : (0 : ℕ) < AtomTuples.value (t 0) := Nat.zero_lt_of_lt (t 0).prop.1
    have hidx : AtomTuples.index (logBin R) t = logBin R (AtomTuples.value (t 0)) := by
      simp [AtomTuples.index]
    have hprd : AtomTuples.product t = AtomTuples.value (t 0) := by
      simp [AtomTuples.product]
    refine Finset.mem_filter.mpr ⟨(char _ h0).mp (hidx ▸ ht.2.1), ?_, ?_, ?_, ?_⟩
    · exact (t 0).prop.1
    · exact Nat.lt_succ_iff.mp (t 0).1.isLt
    · exact (t 0).prop.2
    · exact hprd ▸ ht.2.2
  · intro t₁ _ t₂ _ he
    funext i
    rw [Subsingleton.elim i 0]
    exact Subtype.ext (Fin.ext he)
  · intro m hm0
    rw [Finset.mem_filter] at hm0
    obtain ⟨inCell, hm1, hmB, hmw, hmc⟩ := hm0
    let v : AtomTuples.Atom B := ⟨⟨m, Nat.lt_succ_of_le hmB⟩, hm1, hmw⟩
    refine ⟨fun _ => v, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp only [AtomTuples.index, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, v]
      exact (char m (Nat.zero_lt_of_lt hm1)).mpr inCell
    · simp only [AtomTuples.product, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, v]
      exact hmc

theorem hist20_eq {q a j : ℕ} (hm : Even4AP.Good20 q) (ha : a < q)
    (hj : 1 < ideal (Even4AP.rate q) j) :
    hist20 q a j = countCell q (e20 q j) (e20 q (j + 1) - e20 q j) a := by
  unfold hist20 e20 HistTile.e
  rw [← rate_eq hm]
  have hid := ideal_mono (Even4AP.rate q) (Nat.le_succ j)
  rw [count_one_eq q bound (Even4AP.rate q) a j]
  symm
  have char (m : ℕ) : min bound (ideal (Even4AP.rate q) j - 1) < m ∧
      m ≤ min bound (ideal (Even4AP.rate q) (j + 1) - 1) ↔
      ideal (Even4AP.rate q) j ≤ m ∧ m < ideal (Even4AP.rate q) (j + 1) ∧ 1 < m ∧ m ≤ bound := by
    simp only [Nat.min_def]
    split_ifs <;> omega
  let T := (active (min bound (ideal (Even4AP.rate q) j - 1))
      (min bound (ideal (Even4AP.rate q) (j + 1) - 1) - min bound (ideal (Even4AP.rate q) j - 1))).filter
    (fun i => Nat.mod (min bound (ideal (Even4AP.rate q) j - 1) + i + 1) q = a)
  change T.card = _
  have red : Nat.mod a q = a := Nat.mod_eq_of_lt ha
  have hmin : min bound (ideal (Even4AP.rate q) j - 1) ≤ min bound (ideal (Even4AP.rate q) (j + 1) - 1) :=
    min_le_min_left _ (Nat.sub_le_sub_right hid 1)
  apply Finset.card_bij (fun i _ => min bound (ideal (Even4AP.rate q) j - 1) + i + 1)
  · intro i hi
    simp only [T, Finset.mem_filter, active, Finset.mem_range] at hi
    obtain ⟨⟨hl, hc⟩, hr⟩ := hi
    have hlt1 : min bound (ideal (Even4AP.rate q) j - 1) < min bound (ideal (Even4AP.rate q) j - 1) + i + 1 := by omega
    have hle1 : min bound (ideal (Even4AP.rate q) j - 1) + i + 1 ≤ min bound (ideal (Even4AP.rate q) (j + 1) - 1) := by omega
    have hb := (char (min bound (ideal (Even4AP.rate q) j - 1) + i + 1)).mp ⟨hlt1, hle1⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hb.1, hb.2.1⟩, hb.2.2.1, hb.2.2.2, hc, hr.trans red.symm⟩
  · intro i _ k _ eqn; omega
  · intro m hm0
    rw [Finset.mem_filter, Finset.mem_Ico] at hm0
    obtain ⟨⟨hl, hu⟩, h1, hB, hc, hr⟩ := hm0
    have hl' := (char m).mpr ⟨hl, hu, h1, hB⟩
    have hlt := hl'.1
    have hle := hl'.2
    have eqn : min bound (ideal (Even4AP.rate q) j - 1) + (m - (min bound (ideal (Even4AP.rate q) j - 1) + 1)) + 1 = m := by omega
    refine ⟨m - (min bound (ideal (Even4AP.rate q) j - 1) + 1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩, eqn⟩
    · simpa [eqn] using hc
    · simpa [eqn, red] using hr

theorem edge_gt_one20 {q j : ℕ} (hm : Even4AP.Good20 q) (h : Even4AP.baseBin q ≤ j) :
    1 < ideal (Even4AP.rate q) j := by
  have first : 0 < Even4AP.baseBin q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  by_contra! le
  have x := (ideal_log (by decide : 0 < 1)).1 le
  have z : logBin (Even4AP.rate q) 1 = 0 := by simp [logBin]
  omega

theorem fits_bytes20 {q j : ℕ} (hm : Even4AP.Good20 q) (left : Even4AP.baseBin q ≤ j) :
    Fits 8 q (fun a => hist20 q a j) := by
  intro a ha
  change hist20 q a j < 2 ^ 8
  rw [hist20_eq hm ha (edge_gt_one20 hm left)]
  exact (count_cap (GroupEven.q_pos hm) (gap20 hm j) _ _).trans_lt (by decide)

theorem past_cap20 {q a j : ℕ} (hm : Even4AP.Good20 q) (ha : a < q) (h : Even4AP.capBin q < j) :
    hist20 q a j = 0 := by
  have hc := (pin_constants (Even4AP.refGood20 hm)).2.1
  rw [← capBin_eq hm, ← rate_eq hm] at hc
  have n : bound < ideal (Even4AP.rate q) j := by
    by_contra! bad
    have v := (ideal_log (by decide : 0 < bound)).1 bad
    change j ≤ logBin (Even4AP.rate q) 1000000000 at v
    omega
  have m : ideal (Even4AP.rate q) j ≤ ideal (Even4AP.rate q) (j + 1) := ideal_mono _ (Nat.le_succ j)
  have hi : 1 < ideal (Even4AP.rate q) j := (by decide : 1 ≤ bound).trans_lt n
  rw [hist20_eq hm ha hi]
  have ez : e20 q j = e20 q (j + 1) := by unfold e20 HistTile.e; rw [← rate_eq hm]; omega
  rw [ez, Nat.sub_self]
  simp [countCell, active]

structure Block20 (q d t : ℕ) where
  data : ℕ → ℕ → ℕ
  correct : ∀ w, 8 ≤ w → w ≤ 8 * q → ∀ a < q, data w a =
    packed w (256 * 2 ^ d) (fun i => hist20 q a (startBinAt20 q t + i))

noncomputable def join20 {q d t : ℕ} (l : Block20 q d t) (r : Block20 q d (t + 2 ^ d)) :
    Block20 q (d + 1) t where
  data w a := l.data w a + (r.data w a <<< (w * (256 * 2 ^ d)))
  correct w lo hi a ha := by
    let n := 256 * 2 ^ d
    have size : 256 * 2 ^ (d + 1) = n + n := by dsimp [n]; rw [pow_succ]; ring
    have base : startBinAt20 q (t + 2 ^ d) = startBinAt20 q t + n := by
      dsimp [n, startBinAt20]; ring
    have shifted : (fun i => hist20 q a (startBinAt20 q t + n + i)) = fun i => hist20 q a (startBinAt20 q t + (n + i)) := by
      funext i; simp only [Nat.add_assoc]
    rw [l.correct w lo hi a ha, r.correct w lo hi a ha, base, size, Nat.shiftLeft_eq,
      pow_mul, Nat.mul_comm _ ((2 ^ w) ^ n), shifted]
    unfold packed
    exact (Packing.split (2 ^ w) n n (fun i => hist20 q a (startBinAt20 q t + i))).symm

end Even4AP.HistBankEven

-- ============================================================================
-- 3. PackedPowerEven, ScalarLayersEven, ClassProductEven, NodeMomentsEven, SignedRowsEven
-- ============================================================================
namespace Even4AP.PackedPowerEven
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.HistTile PrimePowerAP.BinTransfer PrimePowerAP.AtomTuples PrimePowerAP.Mesh PrimePowerAP.PackedPower
open Even4AP.GroupEven Even4AP.HistBankEven

noncomputable def bin20 (q n : ℕ) := logBin (Even4AP.rate q) n - Even4AP.baseBin q
noncomputable def CP20 (q k c : ℕ) := tuplePolyEven q bound (bin20 q) k c

theorem shifted20 {q B k : ℕ} (hm : Even4AP.Good20 q) (t : Tuple B k) :
    index (bin20 q) t = index (logBin (Even4AP.rate q)) t - k * Even4AP.baseBin q := by
  have hb (i : Fin k) : Even4AP.baseBin q ≤ logBin (Even4AP.rate q) (AtomTuples.value (t i)) := by
    have h1 : Even4AP.baseBin q = logBin (Even4AP.rate q) 43 := by
      rw [rate_eq hm, baseBin_eq hm]
      exact (pin_constants (Even4AP.refGood20 hm)).1.symm
    exact h1.le.trans (PackedPower.logBin_mono (Even4AP.rate q) (by decide : 0 < 43) (atom_lower (t i)))
  unfold index bin20
  have sub_sum : ∀ (s : Finset (Fin k)) (f g : Fin k → ℕ), (∀ i ∈ s, g i ≤ f i) →
      (∑ i ∈ s, (f i - g i)) = (∑ i ∈ s, f i) - ∑ i ∈ s, g i := by
    intro s f g h
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, sum_insert ha, ih (fun i hi => h i (mem_insert_of_mem hi))]
      have ha' := h a (mem_insert_self a s)
      have hs' := Finset.sum_le_sum (fun i hi => h i (mem_insert_of_mem hi))
      omega
  have hl : (∑ i : Fin k, (logBin (Even4AP.rate q) (AtomTuples.value (t i)) - Even4AP.baseBin q)) =
      (∑ i : Fin k, logBin (Even4AP.rate q) (AtomTuples.value (t i))) - ∑ _i : Fin k, Even4AP.baseBin q :=
    sub_sum univ _ _ (fun i _ => hb i)
  simpa [Finset.sum_const, smul_eq_mul] using hl

theorem fine_coeff20 {q k c : ℕ} (hm : Even4AP.Good20 q) (hc : c < size q) (i : ℕ) :
    (CP20 q k c).coeff i = BinTransfer.count q bound (logBin (Even4AP.rate q)) k (res q c) (i + k * Even4AP.baseBin q) := by
  rw [CP20, poly_coeff20 hm _ _ _ _ _ hc, BinTransfer.count_tuples, BinTransfer.count_tuples]
  apply Finset.sum_congr rfl
  intro t _
  have h1 : Even4AP.baseBin q = logBin (Even4AP.rate q) 43 := by
    rw [rate_eq hm, baseBin_eq hm]
    exact (pin_constants (Even4AP.refGood20 hm)).1.symm
  have hlow : k * Even4AP.baseBin q ≤ index (logBin (Even4AP.rate q)) t := by
    calc k * Even4AP.baseBin q = ∑ _i : Fin k, Even4AP.baseBin q := by simp
      _ ≤ ∑ j : Fin k, logBin (Even4AP.rate q) (AtomTuples.value (t j)) := Finset.sum_le_sum fun j _ =>
          h1.le.trans (PackedPower.logBin_mono _ (by decide : 0 < 43) (atom_lower (t j)))
  have hs := shifted20 hm t
  have hiff : (index (bin20 q) t = i ∧ Nat.mod (product t) q = Nat.mod (res q c) q) ↔
      (index (logBin (Even4AP.rate q)) t = i + k * Even4AP.baseBin q ∧ Nat.mod (product t) q = Nat.mod (res q c) q) :=
    ⟨fun ht => ⟨by omega, ht.2⟩, fun ht => ⟨by omega, ht.2⟩⟩
  simp only [hiff]

theorem fine_zero20 {q B k a i : ℕ} (hm : Even4AP.Good20 q) (hi : i < k * Even4AP.baseBin q) :
    BinTransfer.count q B (logBin (Even4AP.rate q)) k a i = 0 := by
  rw [BinTransfer.count_tuples]
  apply Finset.sum_eq_zero
  intro t _
  have h1 : Even4AP.baseBin q = logBin (Even4AP.rate q) 43 := by
    rw [rate_eq hm, baseBin_eq hm]
    exact (pin_constants (Even4AP.refGood20 hm)).1.symm
  have hlow : k * Even4AP.baseBin q ≤ index (logBin (Even4AP.rate q)) t := by
    calc k * Even4AP.baseBin q = ∑ _i : Fin k, Even4AP.baseBin q := by simp
      _ ≤ ∑ j : Fin k, logBin (Even4AP.rate q) (AtomTuples.value (t j)) := Finset.sum_le_sum fun j _ =>
          h1.le.trans (PackedPower.logBin_mono _ (by decide : 0 < 43) (atom_lower (t j)))
  have hne : index (logBin (Even4AP.rate q)) t ≠ i := by omega
  simp [hne]

theorem base_vanish20 {q c : ℕ} (hm : Even4AP.Good20 q) (hc : c < size q) {i : ℕ}
    (hi : Even4AP.baseLength q ≤ i) : (CP20 q 1 c).coeff i = 0 := by
  rw [fine_coeff20 hm hc i, one_mul]
  unfold Even4AP.baseLength at hi
  exact past_cap20 hm (res_lt hm c) (by omega)

theorem scalar_eq_classes20 {q : ℕ} (hm : Even4AP.Good20 q) (k : ℕ) :
    PackedPower.SP (Even4AP.refMod q) k = ∑ c ∈ range (size q), CP20 q k c := by
  unfold PackedPower.SP PackedPower.scalar PackedPower.bin CP20 tuplePolyEven bin20
  rw [rate_eq hm, baseBin_eq hm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_ite_eq (range (size q)) (cls q (product t)) (fun _ => (X ^ index _ t : ℕ[X])),
    ite_eq_left (Finset.mem_range.mpr (cls_spec hm (product_unit hm t)).1)]

theorem class_le_scalar20 {q c : ℕ} (hm : Even4AP.Good20 q) (hc : c < size q) (k i : ℕ) :
    (CP20 q k c).coeff i ≤ (PackedPower.SP (Even4AP.refMod q) k).coeff i := by
  rw [scalar_eq_classes20 hm, Polynomial.finsetSum_coeff]
  exact Finset.single_le_sum (fun d _ => Nat.zero_le ((CP20 q k d).coeff i)) (Finset.mem_range.mpr hc)

theorem byte_fit20 {q c : ℕ} (hm : Even4AP.Good20 q) (hc : c < size q) (i : ℕ) :
    (CP20 q 1 c).coeff i < 2 ^ 8 := by
  rw [fine_coeff20 hm hc i, one_mul]
  exact fits_bytes20 hm (by omega : Even4AP.baseBin q ≤ i + Even4AP.baseBin q) (res q c) (res_lt hm c)

end Even4AP.PackedPowerEven

namespace Even4AP.ScalarLayersEven
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.PackedPower PrimePowerAP.ScalarLayers
open Even4AP.GroupEven Even4AP.HistBankEven Even4AP.PackedPowerEven

theorem span20_le {q a b : ℕ} (h : a ≤ b) : Even4AP.span q b ≤ Even4AP.span q a :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _

structure Input20 (q : ℕ) where
  data : ℕ → ℕ → ℕ
  sound : ∀ w, 8 ≤ w → w ≤ 8 * q → ∀ c < size q, data w c = (CP20 q 1 c).eval (2 ^ w)

noncomputable def of_block20 {q d : ℕ} (hm : Even4AP.Good20 q) (r : Block20 q d 0)
    (length : Even4AP.baseLength q ≤ 256 * 2 ^ d) : Input20 q where
  data w c := r.data w (res q c)
  sound w lo hi c hc := by
    have qa : res q c < q := res_lt hm c
    rw [r.correct _ lo hi _ qa, PackedPower.eval_of_vanish _ _ _ (fun i h => base_vanish20 hm hc (length.trans h))]
    apply pack_congr
    intro i _
    have e := fine_coeff20 (k := 1) hm hc i
    simp only [one_mul, Nat.add_comm i (Even4AP.baseBin q)] at e
    simpa only [hist20, startBinAt20, Nat.mul_zero, Nat.add_zero] using e.symm

structure Rows20 (q k : ℕ) where
  data : ℕ → ℕ
  correct : ∀ c < size q, Exact (Even4AP.width q) (Even4AP.span q k) (CP20 q k c) (data c)

def startWords20 {q : ℕ} (B : Input20 q) :=
  (List.range (size q)).map (fun c => Nat.mul (trim (Even4AP.width q) (Even4AP.span q 1) (B.data (Even4AP.width q) c)) 1)

private theorem read_map20 {n i : ℕ} (f : ℕ → ℕ) (hi : i < n) :
    ClassProduct.read ((List.range n).map f) i = f i := by
  simp [ClassProduct.read, hi]

noncomputable def startRows20 {q : ℕ} (hm : Even4AP.Good20 q) (B : Input20 q)
    (xs : List ℕ) (hx : xs = startWords20 B) : Rows20 q 1 where
  data := ClassProduct.read xs
  correct c hc := by
    rw [hx, startWords20, read_map20 _ hc]
    change trim (Even4AP.width q) (Even4AP.span q 1) (B.data (Even4AP.width q) c) * 1 = _
    have bounds : 8 ≤ Even4AP.width q ∧ Even4AP.width q ≤ 8 * q := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [Nat.mul_one, trim_eq, B.sound _ bounds.1 bounds.2 _ hc]

end Even4AP.ScalarLayersEven

namespace Even4AP.ClassProductEven
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.PackedPower PrimePowerAP.ScalarLayers PrimePowerAP.ClassProduct
open Even4AP.GroupEven Even4AP.PackedPowerEven Even4AP.ScalarLayersEven

theorem first_exact20 {q : ℕ} (hm : Even4AP.Good20 q) (first : Rows20 q 1) (c : ℕ) (hc : c < size q) :
    first.data c = (CP20 q 1 c).eval (2 ^ (Even4AP.width q)) := by
  have he := first.correct c hc
  have hvan : ∀ i, Even4AP.baseLength q ≤ i → (CP20 q 1 c).coeff i = 0 := fun _ hi => base_vanish20 hm hc hi
  have hlt : Even4AP.baseLength q ≤ Even4AP.span q 1 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hw8 : 8 ≤ Even4AP.width q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hpow : 2 ^ 8 ≤ 2 ^ (Even4AP.width q) := Nat.pow_le_pow_right (by decide) hw8
  have fit : ∀ i < Even4AP.baseLength q, (CP20 q 1 c).coeff i < 2 ^ (Even4AP.width q) :=
    fun i _ => (byte_fit20 hm hc i).trans_le hpow
  have heval : (CP20 q 1 c).eval (2 ^ (Even4AP.width q)) < (2 ^ (Even4AP.width q)) ^ (Even4AP.span q 1) := by
    rw [eval_of_vanish _ _ _ hvan]
    exact (word_bound _ _ _ (Nat.two_pow_pos _) fit).trans_le (Nat.pow_le_pow_right (Nat.two_pow_pos _) hlt)
  exact he.trans (Nat.mod_eq_of_lt heval)

end Even4AP.ClassProductEven
