import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Defs
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.SplineData

open scoped BigOperators

namespace TA31D

universe u

/-! ### Generic fixed-width lane packing and folding lemmas -/

def packW (w L : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, f i * (2 ^ w) ^ i

theorem packW_lt {w L : ℕ} {f : ℕ → ℕ} (hf : ∀ i < L, f i < 2 ^ w) :
    packW w L f < 2 ^ (w * L) := by
  rw [pow_mul]
  induction L with
  | zero => simp [packW]
  | succ L ih =>
    unfold packW
    rw [Finset.sum_range_succ]
    have h1 : ∑ i ∈ Finset.range L, f i * (2 ^ w) ^ i < (2 ^ w) ^ L :=
      ih fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have h2 : f L + 1 ≤ 2 ^ w := hf L (Nat.lt_succ_self L)
    calc (∑ i ∈ Finset.range L, f i * (2 ^ w) ^ i) + f L * (2 ^ w) ^ L
        < (2 ^ w) ^ L + f L * (2 ^ w) ^ L := Nat.add_lt_add_right h1 _
      _ = (f L + 1) * (2 ^ w) ^ L := by ring
      _ ≤ (2 ^ w) * (2 ^ w) ^ L := Nat.mul_le_mul_right _ h2
      _ = (2 ^ w) ^ (L + 1) := by rw [pow_succ']

theorem packW_get {w L i : ℕ} {f : ℕ → ℕ} (hi : i < L) (hf : ∀ t < L, f t < 2 ^ w) :
    (packW w L f >>> (w * i)) &&& (2 ^ w - 1) = f i := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have hsplit : packW w L f = packW w i f + f i * 2 ^ (w * i) +
      (∑ t ∈ Finset.Ico (i + 1) L, f t * (2 ^ w) ^ t) := by
    have h1 := (Finset.sum_range_add_sum_Ico (fun t => f t * (2 ^ w) ^ t) (by omega : i + 1 ≤ L)).symm
    unfold packW
    rw [h1, Finset.sum_range_succ, pow_mul]
  have hlo : packW w i f < 2 ^ (w * i) :=
    packW_lt fun t ht => hf t (by omega)
  have hdvd : 2 ^ (w * (i + 1)) ∣ ∑ t ∈ Finset.Ico (i + 1) L, f t * (2 ^ w) ^ t := by
    rw [pow_mul]
    refine Finset.dvd_sum fun t ht => ?_
    exact dvd_mul_of_dvd_right (pow_dvd_pow (2 ^ w) (Finset.mem_Ico.mp ht).1) _
  obtain ⟨q, hq⟩ := hdvd
  have hpow : 2 ^ (w * (i + 1)) = 2 ^ (w * i) * 2 ^ w := by rw [Nat.mul_succ, pow_add]
  rw [hsplit, hq, hpow]
  have hrewrite : packW w i f + f i * 2 ^ (w * i) + 2 ^ (w * i) * 2 ^ w * q =
      packW w i f + (f i + 2 ^ w * q) * 2 ^ (w * i) := by ring
  rw [hrewrite, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf i hi)]

theorem packW_add (w L : ℕ) (f g : ℕ → ℕ) :
    packW w L f + packW w L g = packW w L (fun i => f i + g i) := by
  unfold packW
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem lt_pow_two_of_testBit_eq_false {a n : ℕ} (h : ∀ i ≥ n, a.testBit i = false) : a < 2 ^ n := by
  have h1 : a &&& (2 ^ n - 1) = a := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < n
    · simp [hi]
    · simp [hi, h i (by omega)]
  rw [← h1, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

theorem packW_split {w A B : ℕ} {f : ℕ → ℕ} (hf : ∀ i < A, f i < 2 ^ w) :
    (packW w (A + B) f &&& (2 ^ (w * A) - 1)) = packW w A f ∧
    (packW w (A + B) f >>> (w * A)) = packW w B (fun j => f (A + j)) := by
  have hsplit : packW w (A + B) f =
      packW w A f + packW w B (fun j => f (A + j)) * 2 ^ (w * A) := by
    unfold packW
    rw [Finset.sum_range_add, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_mul]; ring
  have hlo : packW w A f < 2 ^ (w * A) := packW_lt hf
  rw [hsplit, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  constructor
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
  · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]

theorem packW_fold2 {w K : ℕ} {f : ℕ → ℕ} (hf : ∀ i < K, f i < 2 ^ w) :
    (packW w (2 * K) f &&& (2 ^ (w * K) - 1)) + (packW w (2 * K) f >>> (w * K)) =
      packW w K (fun i => f i + f (i + K)) := by
  have h2 : 2 * K = K + K := by omega
  rw [h2]
  obtain ⟨hlo, hhi⟩ := packW_split (B := K) hf
  rw [hlo, hhi, packW_add]
  refine Finset.sum_congr rfl fun i _ => by dsimp only; rw [Nat.add_comm K i]

theorem packW_append {w A B : ℕ} {f g : ℕ → ℕ} :
    packW w A f + (packW w B g <<< (w * A)) =
      packW w (A + B) (fun j => if j < A then f j else g (j - A)) := by
  rw [Nat.shiftLeft_eq]
  unfold packW
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right A B)]
  have h1 : (∑ i ∈ Finset.range A, (if i < A then f i else g (i - A)) * (2 ^ w) ^ i) =
      ∑ i ∈ Finset.range A, f i * (2 ^ w) ^ i :=
    Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
  have h2 : (∑ i ∈ Finset.Ico A (A + B), (if i < A then f i else g (i - A)) * (2 ^ w) ^ i) =
      (∑ j ∈ Finset.range B, g j * (2 ^ w) ^ j) * 2 ^ (w * A) := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun i _ => i - A) ?_ ?_ ?_ ?_
    · intro i hi; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi; exact Finset.mem_range.mpr (by omega)
    · intro i1 h1 i2 h2 he; have := (Finset.mem_Ico.mp h1).1; have := (Finset.mem_Ico.mp h2).1; omega
    · intro j hj; exact ⟨A + j, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
    · intro i hi
      obtain ⟨hA, _⟩ := Finset.mem_Ico.mp hi
      have hnot : ¬ (i < A) := by omega
      simp only [hnot, ite_false]
      rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add,
        show w * (i - A) + w * A = w * i by rw [← Nat.mul_add, Nat.sub_add_cancel hA]]
  rw [h1, h2]

theorem packW_mod_mersenne {w q M : ℕ} {f : ℕ → ℕ} (hq : 0 < q) (hw : 0 < w)
    (hsum : ∀ k < q, (∑ t ∈ Finset.range M, f (k + q * t)) < 2 ^ w - 1) :
    packW w (q * M) f % (2 ^ (w * q) - 1) =
      packW w q (fun k => ∑ t ∈ Finset.range M, f (k + q * t)) := by
  have hmod_pow : ∀ t : ℕ, ((2 ^ w) ^ (q * t)) % (2 ^ (w * q) - 1) = 1 % (2 ^ (w * q) - 1) := by
    intro t
    have hbase : (2 ^ (w * q)) % (2 ^ (w * q) - 1) = 1 % (2 ^ (w * q) - 1) := by
      have hge : 1 ≤ 2 ^ (w * q) := Nat.one_le_pow _ _ (by decide)
      set B := 2 ^ (w * q) - 1
      have hB : 2 ^ (w * q) = B + 1 := by omega
      rw [hB, Nat.add_mod_left]
    rw [← pow_mul, show w * (q * t) = (w * q) * t by ring, pow_mul, Nat.pow_mod, hbase,
        ← Nat.pow_mod, one_pow]
  have hcong : packW w (q * M) f ≡ packW w q (fun k => ∑ t ∈ Finset.range M, f (k + q * t))
      [MOD (2 ^ (w * q) - 1)] := by
    unfold packW
    have hbij : (∑ i ∈ Finset.range (q * M), f i * (2 ^ w) ^ i) =
        ∑ k ∈ Finset.range q, ∑ t ∈ Finset.range M, f (k + q * t) * (2 ^ w) ^ (k + q * t) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun i _ => (i % q, i / q)) ?_ ?_ ?_ ?_
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq),
          Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr (by rw [mul_comm]; exact hi'))⟩
      · intro i1 _ i2 _ he
        have h1 : i1 % q = i2 % q := (Prod.mk.inj he).1
        have h2 : i1 / q = i2 / q := (Prod.mk.inj he).2
        have d1 := Nat.div_add_mod i1 q
        have d2 := Nat.div_add_mod i2 q
        rw [← d1, ← d2, h1, h2]
      · rintro ⟨k, t⟩ hp
        obtain ⟨hk, ht⟩ := Finset.mem_product.mp hp
        have hk' := Finset.mem_range.mp hk
        have ht' := Finset.mem_range.mp ht
        refine ⟨k + q * t, Finset.mem_range.mpr (by nlinarith), ?_⟩
        ext
        · exact by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk']
        · exact by rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hk', Nat.zero_add]
      · intro i _
        have d := Nat.div_add_mod i q
        dsimp only
        rw [show i % q + q * (i / q) = i by omega]
    rw [hbij]
    change (∑ k ∈ Finset.range q, ∑ t ∈ Finset.range M, f (k + q * t) * (2 ^ w) ^ (k + q * t)) %
        (2 ^ (w * q) - 1) =
      (∑ k ∈ Finset.range q, (∑ t ∈ Finset.range M, f (k + q * t)) * (2 ^ w) ^ k) %
        (2 ^ (w * q) - 1)
    have hsum_mod : ∀ (s : Finset ℕ) (g1 g2 : ℕ → ℕ),
        (∀ x ∈ s, g1 x % (2 ^ (w * q) - 1) = g2 x % (2 ^ (w * q) - 1)) →
        (∑ x ∈ s, g1 x) % (2 ^ (w * q) - 1) = (∑ x ∈ s, g2 x) % (2 ^ (w * q) - 1) := by
      intro s g1 g2 h
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Nat.add_mod, Nat.add_mod (g2 a),
          h a (Finset.mem_cons_self _ _), ih (fun x hx => h x (Finset.mem_cons_of_mem hx))]
    refine hsum_mod _ _ _ fun k _ => ?_
    rw [Finset.sum_mul]
    refine hsum_mod _ _ _ fun t _ => ?_
    rw [pow_add, ← mul_assoc, Nat.mul_mod, hmod_pow t, ← Nat.mul_mod, mul_one]
  have hlt : packW w q (fun k => ∑ t ∈ Finset.range M, f (k + q * t)) < 2 ^ (w * q) - 1 := by
    have h2w : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by decide)
    have h2w2 : 2 ≤ 2 ^ w := by
      have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
      simpa using this
    unfold packW
    have h1 : (∑ k ∈ Finset.range q, (∑ t ∈ Finset.range M, f (k + q * t)) * (2 ^ w) ^ k) ≤
        ∑ k ∈ Finset.range q, (2 ^ w - 2) * (2 ^ w) ^ k :=
      Finset.sum_le_sum fun k hk =>
        Nat.mul_le_mul_right _ (by have := hsum k (Finset.mem_range.mp hk); omega)
    have hgeo : ∀ n : ℕ, (∑ k ∈ Finset.range n, (2 ^ w - 1) * (2 ^ w) ^ k) = (2 ^ w) ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ']
        have hpos : 1 ≤ (2 ^ w) ^ n := Nat.one_le_pow _ _ (Nat.pow_pos (by decide : 0 < 2))
        have hmul : (2 ^ w - 1) * (2 ^ w) ^ n + (2 ^ w) ^ n = 2 ^ w * (2 ^ w) ^ n := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2)))]
        omega
    have hstrict : (∑ k ∈ Finset.range q, (2 ^ w - 2) * (2 ^ w) ^ k) <
        ∑ k ∈ Finset.range q, (2 ^ w - 1) * (2 ^ w) ^ k := by
      apply Finset.sum_lt_sum
      · intro k _; exact Nat.mul_le_mul_right _ (by omega)
      · exact ⟨0, Finset.mem_range.mpr hq, by simp; omega⟩
    rw [pow_mul]
    exact lt_of_le_of_lt h1 ((hgeo q) ▸ hstrict)
  exact Eq.trans hcong (Nat.mod_eq_of_lt hlt)

theorem packW_rotL {w q sh : ℕ} {f : ℕ → ℕ} (hsh : sh < q) (hf : ∀ k < q, f k < 2 ^ w) :
    ((packW w q f &&& (2 ^ (w * (q - sh)) - 1)) <<< (w * sh)) +
      (packW w q f >>> (w * (q - sh))) =
      packW w q (fun k => f ((k + q - sh) % q)) := by
  have hqeq : q = (q - sh) + sh := by omega
  have hlo_hi := packW_split (w := w) (A := q - sh) (B := sh) (f := f) (fun i hi => hf i (by omega))
  rw [← hqeq] at hlo_hi
  rw [hlo_hi.1, hlo_hi.2, Nat.shiftLeft_eq]
  unfold packW
  rw [Finset.sum_mul]
  have h1 : (∑ i ∈ Finset.range (q - sh), f i * (2 ^ w) ^ i * 2 ^ (w * sh)) =
      ∑ k ∈ Finset.Ico sh q, f ((k + q - sh) % q) * (2 ^ w) ^ k := by
    refine Finset.sum_bij (fun i _ => i + sh) ?_ ?_ ?_ ?_
    · intro i hi; have hi' := Finset.mem_range.mp hi
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro i1 _ i2 _ he; omega
    · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      exact ⟨k - sh, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi; have hi' := Finset.mem_range.mp hi
      have hmod : (i + sh + q - sh) % q = i := by
        rw [show i + sh + q - sh = i + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, pow_mul, mul_assoc, ← pow_add]
  have h2 : (∑ j ∈ Finset.range sh, f (q - sh + j) * (2 ^ w) ^ j) =
      ∑ k ∈ Finset.range sh, f ((k + q - sh) % q) * (2 ^ w) ^ k := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hmod : (j + q - sh) % q = q - sh + j := by
      rw [show j + q - sh = q - sh + j by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
  rw [h1, h2, Nat.add_comm, Finset.sum_range_add_sum_Ico _ (by omega : sh ≤ q)]


/-! ### Unified 12-Group CRT Fused Engine (v4: shift-add-mod fusion + 2M double-block + packA_128) -/

def invModGo (c m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k => if (c * k) % m = 1 then k else invModGo c m fuel (k + 1)

def invStep (g L : ℕ) : ℕ :=
  if L ≤ 1 then 0 else invModGo (48 / g) L L 1

def bucketsOf (g : ℕ) : List ℕ :=
  if g = 1 then [0]
  else if g = 3 then [1, 2]
  else if g = 4 then [1, 3]
  else if g = 8 then [1, 3, 5, 7]
  else if g = 12 then [1, 5, 7, 11]
  else if g = 16 then [1, 3, 5, 7, 9, 11, 13, 15]
  else if g = 24 then [1, 5, 7, 11, 13, 17, 19, 23]
  else [1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47]

def gOf (q : ℕ) : ℕ := Nat.gcd 48 q
def lOf (q : ℕ) : ℕ := q / Nat.gcd 48 q
def qLanes (q : ℕ) : ℕ := (bucketsOf (gOf q)).length * lOf q

def laneRes (q k : ℕ) : ℕ :=
  let g := gOf q
  let L := lOf q
  ((bucketsOf g).getD (k / L) 0 + 48 * (k % L)) % q

def shQGen (q off s : ℕ) : ℕ :=
  let g := gOf q
  let L := lOf q
  (invStep g L * (val6 0 (4 * s + off) / g)) % L

structure QCtxF where
  g : ℕ
  m : ℕ
  invS : ℕ
  lanes : ℕ
  modM : ℕ
  s00 : ℕ
  s01 : ℕ
  s02 : ℕ
  s03 : ℕ
  s10 : ℕ
  s11 : ℕ
  s12 : ℕ
  s13 : ℕ
  s20 : ℕ
  s21 : ℕ
  s22 : ℕ
  s23 : ℕ
  s30 : ℕ
  s31 : ℕ
  s32 : ℕ
  s33 : ℕ

noncomputable def mkRot2M (P : ℕ) : ℕ × ℕ × ℕ :=
  let M := P / 16
  let sh := 65536 % M
  (16 * sh, 16 * (M - sh), Nat.sub (Nat.shiftLeft 1 (16 * (M - sh))) 1)

noncomputable def forceShift {α : Sort u} (t : ℕ × ℕ × ℕ) (k : ℕ × ℕ × ℕ → α) : α :=
  forceNat t.1 fun a => forceNat t.2.1 fun b => forceNat t.2.2 fun c => k (a, b, c)

theorem forceShift_eq {α : Sort u} (t : ℕ × ℕ × ℕ) (k : ℕ × ℕ × ℕ → α) :
    forceShift t k = k t := by
  rcases t with ⟨a, b, c⟩
  simp [forceShift, forceNat_eq]

noncomputable def mkQCtxF {α : Sort u} (q : ℕ) (k : QCtxF → α) : α :=
  forceNat (gOf q) fun g =>
  forceNat (lOf q) fun m =>
  forceNat (invStep g m) fun invS =>
  forceNat (qLanes q) fun lanes =>
  forceNat (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 m)) 1) fun modM =>
  forceNat (Nat.mul 16 (shQGen q 0 0)) fun s00 => forceNat (Nat.mul 16 (shQGen q 0 1)) fun s01 =>
  forceNat (Nat.mul 16 (shQGen q 0 2)) fun s02 => forceNat (Nat.mul 16 (shQGen q 0 3)) fun s03 =>
  forceNat (Nat.mul 16 (shQGen q 1 0)) fun s10 => forceNat (Nat.mul 16 (shQGen q 1 1)) fun s11 =>
  forceNat (Nat.mul 16 (shQGen q 1 2)) fun s12 => forceNat (Nat.mul 16 (shQGen q 1 3)) fun s13 =>
  forceNat (Nat.mul 16 (shQGen q 2 0)) fun s20 => forceNat (Nat.mul 16 (shQGen q 2 1)) fun s21 =>
  forceNat (Nat.mul 16 (shQGen q 2 2)) fun s22 => forceNat (Nat.mul 16 (shQGen q 2 3)) fun s23 =>
  forceNat (Nat.mul 16 (shQGen q 3 0)) fun s30 => forceNat (Nat.mul 16 (shQGen q 3 1)) fun s31 =>
  forceNat (Nat.mul 16 (shQGen q 3 2)) fun s32 => forceNat (Nat.mul 16 (shQGen q 3 3)) fun s33 =>
    k ⟨g, m, invS, lanes, modM, s00, s01, s02, s03, s10, s11, s12, s13, s20, s21, s22, s23, s30, s31, s32, s33⟩

structure GrpCtx where
  P : ℕ
  m1 : ℕ
  m2 : ℕ
  m4 : ℕ
  m8 : ℕ
  qs : List QCtxF

noncomputable def mkQCtxList {α : Sort u} : List ℕ → (List QCtxF → α) → α
  | [], k => k []
  | q :: rest, k =>
    mkQCtxF q fun qc => mkQCtxList rest fun rs => k (qc :: rs)

noncomputable def mkGrpCtx {α : Sort u} (P : ℕ) (qs : List ℕ) (k : GrpCtx → α) : α :=
  forceNat (Nat.sub (Nat.shiftLeft 1 P) 1) fun m1 =>
  forceNat (Nat.sub (Nat.shiftLeft 1 (Nat.mul 2 P)) 1) fun m2 =>
  forceNat (Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 P)) 1) fun m4 =>
  forceNat (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 P)) 1) fun m8 =>
  mkQCtxList qs fun qcs => k ⟨P, m1, m2, m4, m8, qcs⟩

noncomputable def fold1 (P m1 x : ℕ) : ℕ :=
  Nat.add (Nat.land x m1) (Nat.shiftRight x P)

noncomputable def treeFold2 (P m1 m2 x : ℕ) : ℕ :=
  forceNat (Nat.add (Nat.land x m2) (Nat.shiftRight x (Nat.mul 2 P))) fun x1 =>
    Nat.add (Nat.land x1 m1) (Nat.shiftRight x1 P)

noncomputable def treeFold3 (P m1 m2 m4 x : ℕ) : ℕ :=
  forceNat (Nat.add (Nat.land x m4) (Nat.shiftRight x (Nat.mul 4 P))) fun x1 =>
  forceNat (Nat.add (Nat.land x1 m2) (Nat.shiftRight x1 (Nat.mul 2 P))) fun x2 =>
    Nat.add (Nat.land x2 m1) (Nat.shiftRight x2 P)

noncomputable def treeFold4 (P m1 m2 m4 m8 x : ℕ) : ℕ :=
  forceNat (Nat.add (Nat.land x m8) (Nat.shiftRight x (Nat.mul 8 P))) fun x1 =>
  forceNat (Nat.add (Nat.land x1 m4) (Nat.shiftRight x1 (Nat.mul 4 P))) fun x2 =>
  forceNat (Nat.add (Nat.land x2 m2) (Nat.shiftRight x2 (Nat.mul 2 P))) fun x3 =>
    Nat.add (Nat.land x3 m1) (Nat.shiftRight x3 P)

noncomputable def rot16 (t : ℕ × ℕ × ℕ) (x : ℕ) : ℕ :=
  Nat.add (Nat.shiftLeft (Nat.land x t.2.2) t.1) (Nat.shiftRight x t.2.1)

structure U16 where
  u00 : ℕ
  u01 : ℕ
  u02 : ℕ
  u03 : ℕ
  u10 : ℕ
  u11 : ℕ
  u12 : ℕ
  u13 : ℕ
  u20 : ℕ
  u21 : ℕ
  u22 : ℕ
  u23 : ℕ
  u30 : ℕ
  u31 : ℕ
  u32 : ℕ
  u33 : ℕ

noncomputable def mkU16Tree4 {α : Sort u} (m16 P m1 m2 m4 m8 f0 f1 f2 f3 : ℕ) (k : U16 → α) : α :=
  forceNat (treeFold4 P m1 m2 m4 m8 f0) fun v0 =>
  forceNat (treeFold4 P m1 m2 m4 m8 f1) fun v1 =>
  forceNat (treeFold4 P m1 m2 m4 m8 f2) fun v2 =>
  forceNat (treeFold4 P m1 m2 m4 m8 f3) fun v3 =>
  forceNat (Nat.land v0 m16) fun u00 => forceNat (Nat.land (Nat.shiftRight v0 4) m16) fun u01 =>
  forceNat (Nat.land (Nat.shiftRight v0 8) m16) fun u02 => forceNat (Nat.land (Nat.shiftRight v0 12) m16) fun u03 =>
  forceNat (Nat.land v1 m16) fun u10 => forceNat (Nat.land (Nat.shiftRight v1 4) m16) fun u11 =>
  forceNat (Nat.land (Nat.shiftRight v1 8) m16) fun u12 => forceNat (Nat.land (Nat.shiftRight v1 12) m16) fun u13 =>
  forceNat (Nat.land v2 m16) fun u20 => forceNat (Nat.land (Nat.shiftRight v2 4) m16) fun u21 =>
  forceNat (Nat.land (Nat.shiftRight v2 8) m16) fun u22 => forceNat (Nat.land (Nat.shiftRight v2 12) m16) fun u23 =>
  forceNat (Nat.land v3 m16) fun u30 => forceNat (Nat.land (Nat.shiftRight v3 4) m16) fun u31 =>
  forceNat (Nat.land (Nat.shiftRight v3 8) m16) fun u32 => forceNat (Nat.land (Nat.shiftRight v3 12) m16) fun u33 =>
    k ⟨u00, u01, u02, u03, u10, u11, u12, u13, u20, u21, u22, u23, u30, u31, u32, u33⟩


noncomputable def modU16 {α : Sort u} (modM : ℕ) (u : U16) (k : U16 → α) : α :=
  forceNat (Nat.mod u.u00 modM) fun r00 => forceNat (Nat.mod u.u01 modM) fun r01 =>
  forceNat (Nat.mod u.u02 modM) fun r02 => forceNat (Nat.mod u.u03 modM) fun r03 =>
  forceNat (Nat.mod u.u10 modM) fun r10 => forceNat (Nat.mod u.u11 modM) fun r11 =>
  forceNat (Nat.mod u.u12 modM) fun r12 => forceNat (Nat.mod u.u13 modM) fun r13 =>
  forceNat (Nat.mod u.u20 modM) fun r20 => forceNat (Nat.mod u.u21 modM) fun r21 =>
  forceNat (Nat.mod u.u22 modM) fun r22 => forceNat (Nat.mod u.u23 modM) fun r23 =>
  forceNat (Nat.mod u.u30 modM) fun r30 => forceNat (Nat.mod u.u31 modM) fun r31 =>
  forceNat (Nat.mod u.u32 modM) fun r32 => forceNat (Nat.mod u.u33 modM) fun r33 =>
    k ⟨r00, r01, r02, r03, r10, r11, r12, r13, r20, r21, r22, r23, r30, r31, r32, r33⟩

def modU16Val (modM : ℕ) (u : U16) : U16 :=
  ⟨u.u00 % modM, u.u01 % modM, u.u02 % modM, u.u03 % modM,
   u.u10 % modM, u.u11 % modM, u.u12 % modM, u.u13 % modM,
   u.u20 % modM, u.u21 % modM, u.u22 % modM, u.u23 % modM,
   u.u30 % modM, u.u31 % modM, u.u32 % modM, u.u33 % modM⟩

theorem modU16_eq {α : Sort u} (modM : ℕ) (u : U16) (k : U16 → α) :
    modU16 modM u k = k (modU16Val modM u) := by
  unfold modU16 modU16Val; simp only [forceNat_eq]; rfl

theorem mod_mersenne_dvd {a b x : ℕ} (h : a ∣ b) :
    (x % (2 ^ b - 1)) % (2 ^ a - 1) = x % (2 ^ a - 1) := by
  obtain ⟨k, rfl⟩ := h
  have hdvd : (2 ^ a - 1) ∣ (2 ^ (a * k) - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, pow_add]
      have h1 : 1 ≤ 2 ^ (a * k) := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
      have hsplit : 2 ^ (a * k) * 2 ^ a - 1 = (2 ^ (a * k) - 1) * 2 ^ a + (2 ^ a - 1) := by
        rw [Nat.sub_mul, Nat.one_mul]
        have hge : 2 ^ a ≤ 2 ^ (a * k) * 2 ^ a := Nat.le_mul_of_pos_left _ h1
        omega
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)
  exact Nat.mod_mod_of_dvd x hdvd

noncomputable def addRotU16 {α : Sort u} (t : ℕ × ℕ × ℕ) (a b : U16) (k : U16 → α) : α :=
  forceNat (Nat.add a.u00 (rot16 t b.u00)) fun r00 => forceNat (Nat.add a.u01 (rot16 t b.u01)) fun r01 =>
  forceNat (Nat.add a.u02 (rot16 t b.u02)) fun r02 => forceNat (Nat.add a.u03 (rot16 t b.u03)) fun r03 =>
  forceNat (Nat.add a.u10 (rot16 t b.u10)) fun r10 => forceNat (Nat.add a.u11 (rot16 t b.u11)) fun r11 =>
  forceNat (Nat.add a.u12 (rot16 t b.u12)) fun r12 => forceNat (Nat.add a.u13 (rot16 t b.u13)) fun r13 =>
  forceNat (Nat.add a.u20 (rot16 t b.u20)) fun r20 => forceNat (Nat.add a.u21 (rot16 t b.u21)) fun r21 =>
  forceNat (Nat.add a.u22 (rot16 t b.u22)) fun r22 => forceNat (Nat.add a.u23 (rot16 t b.u23)) fun r23 =>
  forceNat (Nat.add a.u30 (rot16 t b.u30)) fun r30 => forceNat (Nat.add a.u31 (rot16 t b.u31)) fun r31 =>
  forceNat (Nat.add a.u32 (rot16 t b.u32)) fun r32 => forceNat (Nat.add a.u33 (rot16 t b.u33)) fun r33 =>
    k ⟨r00, r01, r02, r03, r10, r11, r12, r13, r20, r21, r22, r23, r30, r31, r32, r33⟩

noncomputable def shAdd2 (s0 s1 a0 a1 : ℕ) : ℕ :=
  Nat.add (Nat.shiftLeft a0 s0) (Nat.shiftLeft a1 s1)

noncomputable def shAdd4 (s0 s1 s2 s3 a0 a1 a2 a3 : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.shiftLeft a0 s0) (Nat.shiftLeft a1 s1))
          (Nat.add (Nat.shiftLeft a2 s2) (Nat.shiftLeft a3 s3))

noncomputable def modSh (shS modM x : ℕ) : ℕ :=
  Nat.mod (Nat.shiftLeft x shS) modM

noncomputable def stage2Fused (qc : QCtxF) (S : ℕ) (u : U16) : ℕ :=
  forceNat (Nat.mul 16 (Nat.mod (Nat.mul qc.invS (Nat.div (Nat.mul 3 S) qc.g)) qc.m)) fun shS =>
  forceNat (Nat.mul 16 qc.m) fun wB =>
  if Nat.beq qc.g 1 then
    forceNat (shAdd4 qc.s00 qc.s01 qc.s02 qc.s03 u.u00 u.u01 u.u02 u.u03) fun e0 =>
    forceNat (shAdd4 qc.s10 qc.s11 qc.s12 qc.s13 u.u10 u.u11 u.u12 u.u13) fun e1 =>
    forceNat (shAdd4 qc.s20 qc.s21 qc.s22 qc.s23 u.u20 u.u21 u.u22 u.u23) fun e2 =>
    forceNat (shAdd4 qc.s30 qc.s31 qc.s32 qc.s33 u.u30 u.u31 u.u32 u.u33) fun e3 =>
      modSh shS qc.modM (Nat.add (Nat.add e0 e1) (Nat.add e2 e3))
  else if Nat.beq qc.g 3 then
    forceNat (shAdd4 qc.s00 qc.s01 qc.s02 qc.s03 u.u00 u.u01 u.u02 u.u03) fun e0 =>
    forceNat (shAdd4 qc.s20 qc.s21 qc.s22 qc.s23 u.u20 u.u21 u.u22 u.u23) fun e2 =>
    forceNat (shAdd4 qc.s10 qc.s11 qc.s12 qc.s13 u.u10 u.u11 u.u12 u.u13) fun e1 =>
    forceNat (shAdd4 qc.s30 qc.s31 qc.s32 qc.s33 u.u30 u.u31 u.u32 u.u33) fun e3 =>
    forceNat (modSh shS qc.modM (Nat.add e0 e2)) fun b0 =>
    forceNat (modSh shS qc.modM (Nat.add e1 e3)) fun b1 =>
      Nat.add b0 (Nat.shiftLeft b1 wB)
  else if Nat.beq qc.g 4 then
    forceNat (shAdd4 qc.s00 qc.s01 qc.s02 qc.s03 u.u00 u.u01 u.u02 u.u03) fun e0 =>
    forceNat (shAdd4 qc.s10 qc.s11 qc.s12 qc.s13 u.u10 u.u11 u.u12 u.u13) fun e1 =>
    forceNat (shAdd4 qc.s20 qc.s21 qc.s22 qc.s23 u.u20 u.u21 u.u22 u.u23) fun e2 =>
    forceNat (shAdd4 qc.s30 qc.s31 qc.s32 qc.s33 u.u30 u.u31 u.u32 u.u33) fun e3 =>
    forceNat (modSh shS qc.modM (Nat.add e0 e1)) fun b0 =>
    forceNat (modSh shS qc.modM (Nat.add e2 e3)) fun b1 =>
      Nat.add b0 (Nat.shiftLeft b1 wB)
  else if Nat.beq qc.g 8 then
    forceNat (modSh shS qc.modM (shAdd4 qc.s00 qc.s11 qc.s02 qc.s13 u.u00 u.u11 u.u02 u.u13)) fun b0 =>
    forceNat (modSh shS qc.modM (shAdd4 qc.s30 qc.s21 qc.s32 qc.s23 u.u30 u.u21 u.u32 u.u23)) fun b1 =>
    forceNat (modSh shS qc.modM (shAdd4 qc.s10 qc.s01 qc.s12 qc.s03 u.u10 u.u01 u.u12 u.u03)) fun b2 =>
    forceNat (modSh shS qc.modM (shAdd4 qc.s20 qc.s31 qc.s22 qc.s33 u.u20 u.u31 u.u22 u.u33)) fun b3 =>
      Nat.add (Nat.add b0 (Nat.shiftLeft b1 wB)) (Nat.shiftLeft (Nat.add b2 (Nat.shiftLeft b3 wB)) (Nat.mul 2 wB))
  else if Nat.beq qc.g 12 then
    forceNat (modSh shS qc.modM (shAdd4 qc.s00 qc.s01 qc.s02 qc.s03 u.u00 u.u01 u.u02 u.u03)) fun b0 =>
    forceNat (modSh shS qc.modM (shAdd4 qc.s10 qc.s11 qc.s12 qc.s13 u.u10 u.u11 u.u12 u.u13)) fun b1 =>
    forceNat (modSh shS qc.modM (shAdd4 qc.s20 qc.s21 qc.s22 qc.s23 u.u20 u.u21 u.u22 u.u23)) fun b2 =>
    forceNat (modSh shS qc.modM (shAdd4 qc.s30 qc.s31 qc.s32 qc.s33 u.u30 u.u31 u.u32 u.u33)) fun b3 =>
      Nat.add (Nat.add b0 (Nat.shiftLeft b1 wB)) (Nat.shiftLeft (Nat.add b2 (Nat.shiftLeft b3 wB)) (Nat.mul 2 wB))
  else if Nat.beq qc.g 16 then
    forceNat (modSh shS qc.modM (shAdd2 qc.s00 qc.s11 u.u00 u.u11)) fun b0 =>
    forceNat (modSh shS qc.modM (shAdd2 qc.s21 qc.s32 u.u21 u.u32)) fun b1 =>
    forceNat (modSh shS qc.modM (shAdd2 qc.s10 qc.s03 u.u10 u.u03)) fun b2 =>
    forceNat (modSh shS qc.modM (shAdd2 qc.s20 qc.s31 u.u20 u.u31)) fun b3 =>
    forceNat (modSh shS qc.modM (shAdd2 qc.s02 qc.s13 u.u02 u.u13)) fun b4 =>
    forceNat (modSh shS qc.modM (shAdd2 qc.s30 qc.s23 u.u30 u.u23)) fun b5 =>
    forceNat (modSh shS qc.modM (shAdd2 qc.s01 qc.s12 u.u01 u.u12)) fun b6 =>
    forceNat (modSh shS qc.modM (shAdd2 qc.s22 qc.s33 u.u22 u.u33)) fun b7 =>
    forceNat (Nat.mul 2 wB) fun w2 =>
    forceNat (Nat.add (Nat.add b0 (Nat.shiftLeft b1 wB)) (Nat.shiftLeft (Nat.add b2 (Nat.shiftLeft b3 wB)) w2)) fun q0 =>
    forceNat (Nat.add (Nat.add b4 (Nat.shiftLeft b5 wB)) (Nat.shiftLeft (Nat.add b6 (Nat.shiftLeft b7 wB)) w2)) fun q1 =>
      Nat.add q0 (Nat.shiftLeft q1 (Nat.mul 4 wB))
  else if Nat.beq qc.g 24 then
    forceNat (modSh shS qc.modM (shAdd2 qc.s00 qc.s02 u.u00 u.u02)) fun b0 =>
    forceNat (modSh shS qc.modM (shAdd2 qc.s10 qc.s12 u.u10 u.u12)) fun b1 =>
    forceNat (modSh shS qc.modM (shAdd2 qc.s20 qc.s22 u.u20 u.u22)) fun b2 =>
    forceNat (modSh shS qc.modM (shAdd2 qc.s30 qc.s32 u.u30 u.u32)) fun b3 =>
    forceNat (modSh shS qc.modM (shAdd2 qc.s01 qc.s03 u.u01 u.u03)) fun b4 =>
    forceNat (modSh shS qc.modM (shAdd2 qc.s11 qc.s13 u.u11 u.u13)) fun b5 =>
    forceNat (modSh shS qc.modM (shAdd2 qc.s21 qc.s23 u.u21 u.u23)) fun b6 =>
    forceNat (modSh shS qc.modM (shAdd2 qc.s31 qc.s33 u.u31 u.u33)) fun b7 =>
    forceNat (Nat.mul 2 wB) fun w2 =>
    forceNat (Nat.add (Nat.add b0 (Nat.shiftLeft b1 wB)) (Nat.shiftLeft (Nat.add b2 (Nat.shiftLeft b3 wB)) w2)) fun q0 =>
    forceNat (Nat.add (Nat.add b4 (Nat.shiftLeft b5 wB)) (Nat.shiftLeft (Nat.add b6 (Nat.shiftLeft b7 wB)) w2)) fun q1 =>
      Nat.add q0 (Nat.shiftLeft q1 (Nat.mul 4 wB))
  else
    forceNat (modSh shS qc.modM (Nat.shiftLeft u.u00 qc.s00)) fun b0 =>
    forceNat (modSh shS qc.modM (Nat.shiftLeft u.u10 qc.s10)) fun b1 =>
    forceNat (modSh shS qc.modM (Nat.shiftLeft u.u20 qc.s20)) fun b2 =>
    forceNat (modSh shS qc.modM (Nat.shiftLeft u.u30 qc.s30)) fun b3 =>
    forceNat (modSh shS qc.modM (Nat.shiftLeft u.u01 qc.s01)) fun b4 =>
    forceNat (modSh shS qc.modM (Nat.shiftLeft u.u11 qc.s11)) fun b5 =>
    forceNat (modSh shS qc.modM (Nat.shiftLeft u.u21 qc.s21)) fun b6 =>
    forceNat (modSh shS qc.modM (Nat.shiftLeft u.u31 qc.s31)) fun b7 =>
    forceNat (modSh shS qc.modM (Nat.shiftLeft u.u02 qc.s02)) fun b8 =>
    forceNat (modSh shS qc.modM (Nat.shiftLeft u.u12 qc.s12)) fun b9 =>
    forceNat (modSh shS qc.modM (Nat.shiftLeft u.u22 qc.s22)) fun b10 =>
    forceNat (modSh shS qc.modM (Nat.shiftLeft u.u32 qc.s32)) fun b11 =>
    forceNat (modSh shS qc.modM (Nat.shiftLeft u.u03 qc.s03)) fun b12 =>
    forceNat (modSh shS qc.modM (Nat.shiftLeft u.u13 qc.s13)) fun b13 =>
    forceNat (modSh shS qc.modM (Nat.shiftLeft u.u23 qc.s23)) fun b14 =>
    forceNat (modSh shS qc.modM (Nat.shiftLeft u.u33 qc.s33)) fun b15 =>
    forceNat (Nat.mul 2 wB) fun w2 =>
    forceNat (Nat.mul 4 wB) fun w4 =>
    forceNat (Nat.add (Nat.add (Nat.add b0 (Nat.shiftLeft b1 wB)) (Nat.shiftLeft (Nat.add b2 (Nat.shiftLeft b3 wB)) w2))
                      (Nat.shiftLeft (Nat.add (Nat.add b4 (Nat.shiftLeft b5 wB)) (Nat.shiftLeft (Nat.add b6 (Nat.shiftLeft b7 wB)) w2)) w4)) fun lo =>
    forceNat (Nat.add (Nat.add (Nat.add b8 (Nat.shiftLeft b9 wB)) (Nat.shiftLeft (Nat.add b10 (Nat.shiftLeft b11 wB)) w2))
                      (Nat.shiftLeft (Nat.add (Nat.add b12 (Nat.shiftLeft b13 wB)) (Nat.shiftLeft (Nat.add b14 (Nat.shiftLeft b15 wB)) w2)) w4)) fun hi =>
      Nat.add lo (Nat.shiftLeft hi (Nat.mul 8 wB))

noncomputable def q8Fused (u : U16) : ℕ :=
  forceNat (Nat.mod (Nat.add (Nat.add u.u00 u.u11) (Nat.add u.u02 u.u13)) 65535) fun b0 =>
  forceNat (Nat.mod (Nat.add (Nat.add u.u30 u.u21) (Nat.add u.u32 u.u23)) 65535) fun b1 =>
  forceNat (Nat.mod (Nat.add (Nat.add u.u10 u.u01) (Nat.add u.u12 u.u03)) 65535) fun b2 =>
  forceNat (Nat.mod (Nat.add (Nat.add u.u20 u.u31) (Nat.add u.u22 u.u33)) 65535) fun b3 =>
    Nat.add (Nat.add b0 (Nat.shiftLeft b1 16)) (Nat.shiftLeft (Nat.add b2 (Nat.shiftLeft b3 16)) 32)

noncomputable def q12Fused (u : U16) : ℕ :=
  forceNat (Nat.mod (Nat.add (Nat.add u.u00 u.u01) (Nat.add u.u02 u.u03)) 65535) fun b0 =>
  forceNat (Nat.mod (Nat.add (Nat.add u.u10 u.u11) (Nat.add u.u12 u.u13)) 65535) fun b1 =>
  forceNat (Nat.mod (Nat.add (Nat.add u.u20 u.u21) (Nat.add u.u22 u.u23)) 65535) fun b2 =>
  forceNat (Nat.mod (Nat.add (Nat.add u.u30 u.u31) (Nat.add u.u32 u.u33)) 65535) fun b3 =>
    Nat.add (Nat.add b0 (Nat.shiftLeft b1 16)) (Nat.shiftLeft (Nat.add b2 (Nat.shiftLeft b3 16)) 32)

noncomputable def q16Fused (u : U16) : ℕ :=
  forceNat (Nat.mod (Nat.add u.u00 u.u11) 65535) fun b0 => forceNat (Nat.mod (Nat.add u.u21 u.u32) 65535) fun b1 =>
  forceNat (Nat.mod (Nat.add u.u10 u.u03) 65535) fun b2 => forceNat (Nat.mod (Nat.add u.u20 u.u31) 65535) fun b3 =>
  forceNat (Nat.mod (Nat.add u.u02 u.u13) 65535) fun b4 => forceNat (Nat.mod (Nat.add u.u30 u.u23) 65535) fun b5 =>
  forceNat (Nat.mod (Nat.add u.u01 u.u12) 65535) fun b6 => forceNat (Nat.mod (Nat.add u.u22 u.u33) 65535) fun b7 =>
  forceNat (Nat.add (Nat.add b0 (Nat.shiftLeft b1 16)) (Nat.shiftLeft (Nat.add b2 (Nat.shiftLeft b3 16)) 32)) fun q0 =>
  forceNat (Nat.add (Nat.add b4 (Nat.shiftLeft b5 16)) (Nat.shiftLeft (Nat.add b6 (Nat.shiftLeft b7 16)) 32)) fun q1 =>
    Nat.add q0 (Nat.shiftLeft q1 64)

noncomputable def q24Fused (u : U16) : ℕ :=
  forceNat (Nat.mod (Nat.add u.u00 u.u02) 65535) fun b0 => forceNat (Nat.mod (Nat.add u.u10 u.u12) 65535) fun b1 =>
  forceNat (Nat.mod (Nat.add u.u20 u.u22) 65535) fun b2 => forceNat (Nat.mod (Nat.add u.u30 u.u32) 65535) fun b3 =>
  forceNat (Nat.mod (Nat.add u.u01 u.u03) 65535) fun b4 => forceNat (Nat.mod (Nat.add u.u11 u.u13) 65535) fun b5 =>
  forceNat (Nat.mod (Nat.add u.u21 u.u23) 65535) fun b6 => forceNat (Nat.mod (Nat.add u.u31 u.u33) 65535) fun b7 =>
  forceNat (Nat.add (Nat.add b0 (Nat.shiftLeft b1 16)) (Nat.shiftLeft (Nat.add b2 (Nat.shiftLeft b3 16)) 32)) fun q0 =>
  forceNat (Nat.add (Nat.add b4 (Nat.shiftLeft b5 16)) (Nat.shiftLeft (Nat.add b6 (Nat.shiftLeft b7 16)) 32)) fun q1 =>
    Nat.add q0 (Nat.shiftLeft q1 64)

noncomputable def q48Fused (u : U16) : ℕ :=
  forceNat (Nat.mod u.u00 65535) fun b0 => forceNat (Nat.mod u.u10 65535) fun b1 =>
  forceNat (Nat.mod u.u20 65535) fun b2 => forceNat (Nat.mod u.u30 65535) fun b3 =>
  forceNat (Nat.mod u.u01 65535) fun b4 => forceNat (Nat.mod u.u11 65535) fun b5 =>
  forceNat (Nat.mod u.u21 65535) fun b6 => forceNat (Nat.mod u.u31 65535) fun b7 =>
  forceNat (Nat.mod u.u02 65535) fun b8 => forceNat (Nat.mod u.u12 65535) fun b9 =>
  forceNat (Nat.mod u.u22 65535) fun b10 => forceNat (Nat.mod u.u32 65535) fun b11 =>
  forceNat (Nat.mod u.u03 65535) fun b12 => forceNat (Nat.mod u.u13 65535) fun b13 =>
  forceNat (Nat.mod u.u23 65535) fun b14 => forceNat (Nat.mod u.u33 65535) fun b15 =>
  forceNat (Nat.add (Nat.add (Nat.add b0 (Nat.shiftLeft b1 16)) (Nat.shiftLeft (Nat.add b2 (Nat.shiftLeft b3 16)) 32))
                    (Nat.shiftLeft (Nat.add (Nat.add b4 (Nat.shiftLeft b5 16)) (Nat.shiftLeft (Nat.add b6 (Nat.shiftLeft b7 16)) 32)) 64)) fun lo =>
  forceNat (Nat.add (Nat.add (Nat.add b8 (Nat.shiftLeft b9 16)) (Nat.shiftLeft (Nat.add b10 (Nat.shiftLeft b11 16)) 32))
                    (Nat.shiftLeft (Nat.add (Nat.add b12 (Nat.shiftLeft b13 16)) (Nat.shiftLeft (Nat.add b14 (Nat.shiftLeft b15 16)) 32)) 64)) fun hi =>
    Nat.add lo (Nat.shiftLeft hi 128)

noncomputable def packQListU (S : ℕ) (u : U16) : List QCtxF → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | qc :: rest, off, acc =>
    forceNat (stage2Fused qc S u) fun r =>
    forceNat (Nat.add acc (Nat.shiftLeft r off)) fun acc' =>
      packQListU S u rest (Nat.add off (Nat.mul 16 qc.lanes)) acc'

noncomputable def packGrpFromV (m16 S : ℕ) (qs : List QCtxF) (v0 v1 v2 v3 : ℕ) : ℕ :=
  forceNat (Nat.land v0 m16) fun u00 => forceNat (Nat.land (Nat.shiftRight v0 4) m16) fun u01 =>
  forceNat (Nat.land (Nat.shiftRight v0 8) m16) fun u02 => forceNat (Nat.land (Nat.shiftRight v0 12) m16) fun u03 =>
  forceNat (Nat.land v1 m16) fun u10 => forceNat (Nat.land (Nat.shiftRight v1 4) m16) fun u11 =>
  forceNat (Nat.land (Nat.shiftRight v1 8) m16) fun u12 => forceNat (Nat.land (Nat.shiftRight v1 12) m16) fun u13 =>
  forceNat (Nat.land v2 m16) fun u20 => forceNat (Nat.land (Nat.shiftRight v2 4) m16) fun u21 =>
  forceNat (Nat.land (Nat.shiftRight v2 8) m16) fun u22 => forceNat (Nat.land (Nat.shiftRight v2 12) m16) fun u23 =>
  forceNat (Nat.land v3 m16) fun u30 => forceNat (Nat.land (Nat.shiftRight v3 4) m16) fun u31 =>
  forceNat (Nat.land (Nat.shiftRight v3 8) m16) fun u32 => forceNat (Nat.land (Nat.shiftRight v3 12) m16) fun u33 =>
    packQListU S ⟨u00, u01, u02, u03, u10, u11, u12, u13, u20, u21, u22, u23, u30, u31, u32, u33⟩ qs 0 0

noncomputable def packGrp16Fold1 (m16 S : ℕ) (gc : GrpCtx) (f0 f1 f2 f3 : ℕ) : ℕ :=
  forceNat (fold1 gc.P gc.m1 f0) fun v0 => forceNat (fold1 gc.P gc.m1 f1) fun v1 =>
  forceNat (fold1 gc.P gc.m1 f2) fun v2 => forceNat (fold1 gc.P gc.m1 f3) fun v3 =>
    packGrpFromV m16 S gc.qs v0 v1 v2 v3

noncomputable def packGrp16Tree2 (m16 S : ℕ) (gc : GrpCtx) (f0 f1 f2 f3 : ℕ) : ℕ :=
  forceNat (treeFold2 gc.P gc.m1 gc.m2 f0) fun v0 => forceNat (treeFold2 gc.P gc.m1 gc.m2 f1) fun v1 =>
  forceNat (treeFold2 gc.P gc.m1 gc.m2 f2) fun v2 => forceNat (treeFold2 gc.P gc.m1 gc.m2 f3) fun v3 =>
    packGrpFromV m16 S gc.qs v0 v1 v2 v3

noncomputable def pop4A (m16 P m1 m2 m4 f : ℕ) : ℕ :=
  forceNat (treeFold3 P m1 m2 m4 f) fun v =>
  forceNat (Nat.add (Nat.add (Nat.land v m16) (Nat.land (Nat.shiftRight v 4) m16))
                    (Nat.add (Nat.land (Nat.shiftRight v 8) m16) (Nat.land (Nat.shiftRight v 12) m16))) fun s =>
    Nat.mod s 65535

noncomputable def packPair_2M (sh : ℕ) (S : ℕ) (gP : GrpCtx) (u2 : U16) : ℕ :=
  match gP.qs with
  | [qa, qb] =>
    forceNat (stage2Fused qa S u2) fun a0 =>
    forceNat (stage2Fused qb S u2) fun a1 =>
      Nat.add a0 (Nat.shiftLeft a1 sh)
  | _ => 0

noncomputable def addRotU16Val (t : ℕ × ℕ × ℕ) (a b : U16) : U16 :=
  ⟨a.u00 + rot16 t b.u00, a.u01 + rot16 t b.u01, a.u02 + rot16 t b.u02, a.u03 + rot16 t b.u03,
   a.u10 + rot16 t b.u10, a.u11 + rot16 t b.u11, a.u12 + rot16 t b.u12, a.u13 + rot16 t b.u13,
   a.u20 + rot16 t b.u20, a.u21 + rot16 t b.u21, a.u22 + rot16 t b.u22, a.u23 + rot16 t b.u23,
   a.u30 + rot16 t b.u30, a.u31 + rot16 t b.u31, a.u32 + rot16 t b.u32, a.u33 + rot16 t b.u33⟩

theorem addRotU16_eq {α : Sort u} (t : ℕ × ℕ × ℕ) (a b : U16) (k : U16 → α) :
    addRotU16 t a b k = k (addRotU16Val t a b) := by
  unfold addRotU16 addRotU16Val; simp only [forceNat_eq]; rfl

def streamF (F W off : ℕ) (m : ℕ) : ℕ :=
  if 4 * m + off < W ∧ F.testBit (4 * m + off) = true then 1 else 0

theorem split4_eq {F W off : ℕ} (hW : W ≤ 1048576) (hW4 : 4 ∣ W) (hoff : off < 4)
    (hF : F < 2 ^ W) :
    ((F >>> off) &&& repK 18 1 4) = packW 4 (W / 4) (streamF F W off) := by
  have hm4_bit : ∀ i, (repK 18 1 4).testBit i = true ↔ i / 4 < 2 ^ 18 ∧ i % 4 = 0 := by
    intro i
    rw [testBit_repK]
    constructor
    · rintro ⟨t, ht, hle, hbit⟩
      have h0 : i - 4 * t = 0 := by
        cases h : i - 4 * t with
        | zero => rfl
        | succ k => rw [h] at hbit; simp [Nat.testBit_succ] at hbit
      have hi : i = 4 * t := by omega
      rw [hi]; exact ⟨by omega, by omega⟩
    · rintro ⟨hlt, hmod⟩
      refine ⟨i / 4, hlt, by omega, ?_⟩
      have : i - 4 * (i / 4) = 0 := by omega
      rw [this]; decide
  have hpack_bit : ∀ i, (packW 4 (W / 4) (streamF F W off)).testBit i = true ↔
      i / 4 < W / 4 ∧ i % 4 = 0 ∧ F.testBit (4 * (i / 4) + off) = true := by
    intro i
    by_cases hlt : i / 4 < W / 4
    · have hget := packW_get (w := 4) (L := W / 4) (i := i / 4) (f := streamF F W off) hlt
        (fun t _ => by unfold streamF; split_ifs <;> decide)
      have htb : (packW 4 (W / 4) (streamF F W off)).testBit i =
          ((packW 4 (W / 4) (streamF F W off) >>> (4 * (i / 4))) &&& (2 ^ 4 - 1)).testBit (i % 4) := by
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true (Nat.mod_lt i (by decide)),
          Bool.and_true, Nat.testBit_shiftRight, Nat.div_add_mod]
      rw [htb, hget]
      unfold streamF
      have hltW : 4 * (i / 4) + off < W := by omega
      by_cases hFb : F.testBit (4 * (i / 4) + off) = true
      · simp only [hltW, hFb, and_self, ite_true, hlt, true_and]
        cases h : i % 4 with
        | zero => simp
        | succ k => simp [Nat.testBit_succ]
      · simp only [hltW, hFb, and_false, ite_false, Nat.zero_testBit, Bool.false_eq_true]
    · have hlt2 : packW 4 (W / 4) (streamF F W off) < 2 ^ (4 * (W / 4)) :=
        packW_lt (fun t _ => by unfold streamF; split_ifs <;> decide)
      have hge : 4 * (W / 4) ≤ i := by omega
      have hf : (packW 4 (W / 4) (streamF F W off)).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by decide) hge))
      rw [hf]; simp [hlt]
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, hm4_bit, hpack_bit]
  constructor
  · rintro ⟨hFb, hlt18, hmod⟩
    have hltW : off + i < W := by
      by_contra hge
      have hfalse : F.testBit (off + i) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hF (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hfalse] at hFb; exact Bool.false_ne_true hFb
    have heq : 4 * (i / 4) + off = off + i := by omega
    exact ⟨by omega, hmod, heq ▸ hFb⟩
  · rintro ⟨hlt, hmod, hFb⟩
    have heq : off + i = 4 * (i / 4) + off := by omega
    exact ⟨heq ▸ hFb, by omega, hmod⟩

def folded4 (F W P off : ℕ) (r : ℕ) : ℕ :=
  ((Finset.range W).filter fun j => F.testBit j = true ∧ j % 4 = off ∧ j % P = 4 * r + off).card

theorem folded4_le {F W P off r : ℕ} (_hP4 : 4 ∣ P) (hP0 : 0 < P) (_hoff : off < 4)
    (_hr : r < P / 4) {M : ℕ} (hWM : W ≤ M * P) :
    folded4 F W P off r ≤ M := by
  unfold folded4
  have hsub : (Finset.range W).filter (fun j => F.testBit j = true ∧ j % 4 = off ∧ j % P = 4 * r + off) ⊆
      (Finset.range M).image (fun k => (4 * r + off) + P * k) := by
    intro j hj
    obtain ⟨hjr, _, _, hmod⟩ := Finset.mem_filter.mp hj
    have hjW := Finset.mem_range.mp hjr
    have hltM : j < P * M := by rw [mul_comm]; omega
    refine Finset.mem_image.mpr ⟨j / P, Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hP0).mpr (by rw [mul_comm]; exact hltM)), ?_⟩
    have hd := Nat.div_add_mod j P
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem sum_streamF_eq_folded4 {F W P off K r : ℕ} (hP4 : 4 ∣ P) (hP0 : 0 < P) (hoff : off < 4)
    (hr : r < P / 4) (hWK : W ≤ K * P) :
    (∑ k ∈ Finset.range K, streamF F W off (r + k * (P / 4))) = folded4 F W P off r := by
  unfold folded4 streamF
  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => 4 * (r + k * (P / 4)) + off) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hkr, hlt, hFb⟩ := Finset.mem_filter.mp hk
    have h4p : 4 * (P / 4) = P := Nat.mul_div_cancel' hP4
    have heq : 4 * (r + k * (P / 4)) + off = (4 * r + off) + P * k := by nlinarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hFb, by omega, ?_⟩
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · intro k1 _ k2 _ he
    have : 0 < P / 4 := Nat.div_pos (Nat.le_of_dvd hP0 hP4) (by decide)
    nlinarith
  · intro j hj
    obtain ⟨hjr, hFb, _, hmod⟩ := Finset.mem_filter.mp hj
    have hjW := Finset.mem_range.mp hjr
    have hltK : j < P * K := by rw [mul_comm]; omega
    have hklt : j / P < K := (Nat.div_lt_iff_lt_mul hP0).mpr (by rw [mul_comm]; exact hltK)
    have h4p : 4 * (P / 4) = P := Nat.mul_div_cancel' hP4
    have hd := Nat.div_add_mod j P
    have heq : 4 * (r + (j / P) * (P / 4)) + off = j := by nlinarith
    exact ⟨j / P, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, by rwa [heq], by rwa [heq]⟩, heq⟩
  · intros; rfl

theorem packW_extend {w L M : ℕ} {f : ℕ → ℕ} (hLM : L ≤ M) (hzero : ∀ i, L ≤ i → i < M → f i = 0) :
    packW w L f = packW w M f := by
  unfold packW
  rw [← Finset.sum_range_add_sum_Ico _ hLM]
  have hz : (∑ i ∈ Finset.Ico L M, f i * (2 ^ w) ^ i) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
    rw [hzero i h1 h2, zero_mul]
  omega

theorem fold1_eq {F W P off : ℕ} (hP4 : 4 ∣ P) (hP0 : 0 < P) (hoff : off < 4)
    (hW4 : 4 ∣ W) (hWP : W ≤ 2 * P) :
    fold1 P (2 ^ P - 1) (packW 4 (W / 4) (streamF F W off)) =
      packW 4 (P / 4) (folded4 F W P off) := by
  have hP4eq : 4 * (P / 4) = P := Nat.mul_div_cancel' hP4
  have hW4le : W / 4 ≤ 2 * (P / 4) := by omega
  have hext : packW 4 (W / 4) (streamF F W off) = packW 4 (2 * (P / 4)) (streamF F W off) := by
    apply packW_extend hW4le
    intro i hi _
    unfold streamF
    have : ¬ (4 * i + off < W) := by omega
    simp [this]
  rw [hext]
  unfold fold1
  change (packW 4 (2 * (P / 4)) (streamF F W off) &&& (2 ^ P - 1)) +
    (packW 4 (2 * (P / 4)) (streamF F W off) >>> P) = _
  have hfold := packW_fold2 (w := 4) (K := P / 4) (f := streamF F W off)
    (fun i _ => by unfold streamF; split_ifs <;> decide)
  rw [hP4eq] at hfold
  rw [hfold]
  unfold packW
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.mp hr
  have hsum := sum_streamF_eq_folded4 (F := F) (K := 2) hP4 hP0 hoff hr' hWP
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at hsum
  dsimp only; rw [hsum]

theorem treeFold2_eq {F W P off : ℕ} (hP4 : 4 ∣ P) (hP0 : 0 < P) (hoff : off < 4)
    (hW4 : 4 ∣ W) (hWP : W ≤ 4 * P) :
    treeFold2 P (2 ^ P - 1) (2 ^ (2 * P) - 1)
      (packW 4 (W / 4) (streamF F W off)) =
      packW 4 (P / 4) (folded4 F W P off) := by
  have hP4eq : 4 * (P / 4) = P := Nat.mul_div_cancel' hP4
  set K := P / 4 with hK
  have hW4le : W / 4 ≤ 4 * K := by omega
  have hext : packW 4 (W / 4) (streamF F W off) = packW 4 (2 * (2 * K)) (streamF F W off) := by
    rw [show 2 * (2 * K) = 4 * K by ring]
    apply packW_extend hW4le
    intro i hi _
    unfold streamF
    have : ¬ (4 * i + off < W) := by omega
    simp [this]
  rw [hext]
  unfold treeFold2; simp only [forceNat_eq]
  have h2 : 2 * P = 4 * (2 * K) := by omega
  have hf1 := packW_fold2 (w := 4) (K := 2 * K) (f := streamF F W off)
    (fun i _ => by unfold streamF; split_ifs <;> decide)
  rw [← h2] at hf1
  change (let x1 := (packW 4 (2 * (2 * K)) (streamF F W off) &&& (2 ^ (2 * P) - 1)) +
      (packW 4 (2 * (2 * K)) (streamF F W off) >>> (2 * P))
    (x1 &&& (2 ^ P - 1)) + (x1 >>> P)) = _
  dsimp only; rw [hf1]
  have hf2 := packW_fold2 (w := 4) (K := K) (f := fun i => streamF F W off i + streamF F W off (i + 2 * K))
    (fun i _ => by unfold streamF; split_ifs <;> decide)
  rw [show 4 * K = P from hP4eq] at hf2
  rw [hf2]
  unfold packW; refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.mp hr
  have hsum := sum_streamF_eq_folded4 (F := F) (K := 4) hP4 hP0 hoff hr' hWP
  rw [← hsum]; dsimp only
  rw [← hP4eq, Nat.mul_div_cancel_left K (by decide : 0 < 4)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have e0 : r + 0 * K = r := by ring
  have e1 : r + 1 * K = r + K := by ring
  have e3 : r + 3 * K = r + K + 2 * K := by ring
  rw [e0, e1, e3]; ring

theorem treeFold3_eq {F W P off : ℕ} (hP4 : 4 ∣ P) (hP0 : 0 < P) (hoff : off < 4)
    (hW4 : 4 ∣ W) (hWP : W ≤ 8 * P) :
    treeFold3 P (2 ^ P - 1) (2 ^ (2 * P) - 1) (2 ^ (4 * P) - 1)
      (packW 4 (W / 4) (streamF F W off)) =
      packW 4 (P / 4) (folded4 F W P off) := by
  have hP4eq : 4 * (P / 4) = P := Nat.mul_div_cancel' hP4
  set K := P / 4 with hK
  have hW4le : W / 4 ≤ 8 * K := by omega
  have hext : packW 4 (W / 4) (streamF F W off) = packW 4 (2 * (4 * K)) (streamF F W off) := by
    rw [show 2 * (4 * K) = 8 * K by ring]
    apply packW_extend hW4le
    intro i hi _
    unfold streamF
    have : ¬ (4 * i + off < W) := by omega
    simp [this]
  rw [hext]
  unfold treeFold3; simp only [forceNat_eq]
  have h4 : 4 * P = 4 * (4 * K) := by omega
  have h2 : 2 * P = 4 * (2 * K) := by omega
  have hf1 := packW_fold2 (w := 4) (K := 4 * K) (f := streamF F W off)
    (fun i _ => by unfold streamF; split_ifs <;> decide)
  rw [← h4] at hf1
  change (let x1 := (packW 4 (2 * (4 * K)) (streamF F W off) &&& (2 ^ (4 * P) - 1)) +
      (packW 4 (2 * (4 * K)) (streamF F W off) >>> (4 * P))
    let x2 := (x1 &&& (2 ^ (2 * P) - 1)) + (x1 >>> (2 * P))
    (x2 &&& (2 ^ P - 1)) + (x2 >>> P)) = _
  dsimp only; rw [hf1]
  have hf2 := packW_fold2 (w := 4) (K := 2 * K) (f := fun i => streamF F W off i + streamF F W off (i + 4 * K))
    (fun i _ => by unfold streamF; split_ifs <;> decide)
  rw [← h2, show 2 * (2 * K) = 4 * K by ring] at hf2
  rw [hf2]
  have hf3 := packW_fold2 (w := 4) (K := K)
    (f := fun i => (streamF F W off i + streamF F W off (i + 4 * K)) +
      (streamF F W off (i + 2 * K) + streamF F W off (i + 2 * K + 4 * K)))
    (fun i _ => by unfold streamF; split_ifs <;> decide)
  conv_lhs => rw [← hP4eq]
  rw [hf3]
  unfold packW; refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.mp hr
  have hsum := sum_streamF_eq_folded4 (F := F) (K := 8) hP4 hP0 hoff hr' hWP
  rw [← hsum]; dsimp only
  rw [← hP4eq, Nat.mul_div_cancel_left K (by decide : 0 < 4)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have e0 : r + 0 * K = r := by ring
  have e1 : r + 1 * K = r + K := by ring
  have e3 : r + 3 * K = r + K + 2 * K := by ring
  have e5 : r + 5 * K = r + K + 4 * K := by ring
  have e6 : r + 6 * K = r + 2 * K + 4 * K := by ring
  have e7 : r + 7 * K = r + K + 2 * K + 4 * K := by ring
  rw [e0, e1, e3, e5, e6, e7]; ring

theorem treeFold4_eq {F W P off : ℕ} (hP4 : 4 ∣ P) (hP0 : 0 < P) (hoff : off < 4)
    (hW4 : 4 ∣ W) (hWP : W ≤ 14 * P) :
    treeFold4 P (2 ^ P - 1) (2 ^ (2 * P) - 1) (2 ^ (4 * P) - 1) (2 ^ (8 * P) - 1)
      (packW 4 (W / 4) (streamF F W off)) =
      packW 4 (P / 4) (folded4 F W P off) := by
  have hP4eq : 4 * (P / 4) = P := Nat.mul_div_cancel' hP4
  set K := P / 4 with hK
  have hW4le : W / 4 ≤ 16 * K := by omega
  have hext : packW 4 (W / 4) (streamF F W off) = packW 4 (2 * (8 * K)) (streamF F W off) := by
    rw [show 2 * (8 * K) = 16 * K by ring]
    apply packW_extend hW4le
    intro i hi _
    unfold streamF
    have : ¬ (4 * i + off < W) := by omega
    simp [this]
  rw [hext]
  unfold treeFold4
  simp only [forceNat_eq]
  have h8 : 8 * P = 4 * (8 * K) := by omega
  have h4 : 4 * P = 4 * (4 * K) := by omega
  have h2 : 2 * P = 4 * (2 * K) := by omega
  have hf1 := packW_fold2 (w := 4) (K := 8 * K) (f := streamF F W off)
    (fun i _ => by unfold streamF; split_ifs <;> decide)
  rw [← h8] at hf1
  change (let x1 := (packW 4 (2 * (8 * K)) (streamF F W off) &&& (2 ^ (8 * P) - 1)) +
      (packW 4 (2 * (8 * K)) (streamF F W off) >>> (8 * P))
    let x2 := (x1 &&& (2 ^ (4 * P) - 1)) + (x1 >>> (4 * P))
    let x3 := (x2 &&& (2 ^ (2 * P) - 1)) + (x2 >>> (2 * P))
    (x3 &&& (2 ^ P - 1)) + (x3 >>> P)) = _
  dsimp only
  rw [hf1]
  have hf2 := packW_fold2 (w := 4) (K := 4 * K) (f := fun i => streamF F W off i + streamF F W off (i + 8 * K))
    (fun i _ => by unfold streamF; split_ifs <;> decide)
  rw [← h4, show 2 * (4 * K) = 8 * K by ring] at hf2
  rw [hf2]
  have hf3 := packW_fold2 (w := 4) (K := 2 * K)
    (f := fun i => (streamF F W off i + streamF F W off (i + 8 * K)) +
      (streamF F W off (i + 4 * K) + streamF F W off (i + 4 * K + 8 * K)))
    (fun i _ => by unfold streamF; split_ifs <;> decide)
  rw [← h2, show 2 * (2 * K) = 4 * K by ring] at hf3
  rw [hf3]
  have hf4 := packW_fold2 (w := 4) (K := K)
    (f := fun i =>
      ((streamF F W off i + streamF F W off (i + 8 * K)) +
        (streamF F W off (i + 4 * K) + streamF F W off (i + 4 * K + 8 * K))) +
      ((streamF F W off (i + 2 * K) + streamF F W off (i + 2 * K + 8 * K)) +
        (streamF F W off (i + 2 * K + 4 * K) + streamF F W off (i + 2 * K + 4 * K + 8 * K))))
    (fun i _ => by unfold streamF; split_ifs <;> decide)
  rw [show 4 * K = P from hP4eq] at hf4 ⊢
  rw [hf4]
  unfold packW
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.mp hr
  have hW16 : W ≤ 16 * P := by omega
  have hsum := sum_streamF_eq_folded4 (F := F) (K := 16) hP4 hP0 hoff hr' hW16
  rw [← hsum]
  dsimp only
  rw [← hP4eq, Nat.mul_div_cancel_left K (by decide : 0 < 4)]
  have hexp : ∀ g : ℕ → ℕ, (∑ k ∈ Finset.range 16, g (r + k * K)) =
      (((g r + g (r + 8 * K)) + (g (r + 4 * K) + g (r + 4 * K + 8 * K))) +
       ((g (r + 2 * K) + g (r + 2 * K + 8 * K)) + (g (r + 2 * K + 4 * K) + g (r + 2 * K + 4 * K + 8 * K)))) +
      (((g (r + K) + g (r + K + 8 * K)) + (g (r + K + 4 * K) + g (r + K + 4 * K + 8 * K))) +
       ((g (r + K + 2 * K) + g (r + K + 2 * K + 8 * K)) + (g (r + K + 2 * K + 4 * K) + g (r + K + 2 * K + 4 * K + 8 * K)))) := by
    intro g
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
    have e0 : r + 0 * K = r := by ring
    have e1 : r + 1 * K = r + K := by ring
    have e3 : r + 3 * K = r + K + 2 * K := by ring
    have e5 : r + 5 * K = r + K + 4 * K := by ring
    have e6 : r + 6 * K = r + 2 * K + 4 * K := by ring
    have e7 : r + 7 * K = r + K + 2 * K + 4 * K := by ring
    have e9 : r + 9 * K = r + K + 8 * K := by ring
    have e10 : r + 10 * K = r + 2 * K + 8 * K := by ring
    have e11 : r + 11 * K = r + K + 2 * K + 8 * K := by ring
    have e12 : r + 12 * K = r + 4 * K + 8 * K := by ring
    have e13 : r + 13 * K = r + K + 4 * K + 8 * K := by ring
    have e14 : r + 14 * K = r + 2 * K + 4 * K + 8 * K := by ring
    have e15 : r + 15 * K = r + K + 2 * K + 4 * K + 8 * K := by ring
    rw [e0, e1, e3, e5, e6, e7, e9, e10, e11, e12, e13, e14, e15]
    ring
  rw [hexp (streamF F W off)]

theorem mask16_sub {P s : ℕ} {g : ℕ → ℕ} (hP16 : 16 ∣ P) (hPle : P ≤ 262144) (hs : s < 4)
    (hg : ∀ r < P / 4, g r < 16) :
    ((packW 4 (P / 4) g >>> (4 * s)) &&& repK 14 15 16) =
      packW 16 (P / 16) (fun m => g (4 * m + s)) := by
  have hm16_bit : ∀ i, (repK 14 15 16).testBit i = true ↔ i / 16 < 2 ^ 14 ∧ i % 16 < 4 := by
    intro i
    rw [testBit_repK]
    constructor
    · rintro ⟨t, ht, hle, hbit⟩
      have hlt4 : i - 16 * t < 4 := by
        by_contra hge
        have : (15 : ℕ).testBit (i - 16 * t) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [this] at hbit; exact Bool.false_ne_true hbit
      have hdiv : i / 16 = t := by omega
      have hmod : i % 16 = i - 16 * t := by omega
      exact ⟨hdiv ▸ ht, hmod ▸ hlt4⟩
    · rintro ⟨hlt, hmod⟩
      refine ⟨i / 16, hlt, by omega, ?_⟩
      have he : i - 16 * (i / 16) = i % 16 := by omega
      rw [he]
      have h15 : (15 : ℕ) = 2 ^ 4 - 1 := rfl
      rw [h15, Nat.testBit_two_pow_sub_one, decide_eq_true hmod]
  have hlt16 : ∀ m < P / 16, g (4 * m + s) < 2 ^ 16 := fun m hm =>
    (hg (4 * m + s) (by omega)).trans (by decide)
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, hm16_bit]
  by_cases hm : i / 16 < P / 16
  · have hget := packW_get (w := 16) (L := P / 16) (i := i / 16) (f := fun m => g (4 * m + s)) hm hlt16
    have htb_rhs : (packW 16 (P / 16) (fun m => g (4 * m + s))).testBit i =
        (g (4 * (i / 16) + s)).testBit (i % 16) := by
      have h1 : (packW 16 (P / 16) (fun m => g (4 * m + s))).testBit i =
          ((packW 16 (P / 16) (fun m => g (4 * m + s)) >>> (16 * (i / 16))) &&& (2 ^ 16 - 1)).testBit (i % 16) := by
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true (Nat.mod_lt i (by decide)),
          Bool.and_true, Nat.testBit_shiftRight, Nat.div_add_mod]
      rw [h1, hget]
    rw [htb_rhs]
    by_cases hmod4 : i % 16 < 4
    · have hrlt : 4 * (i / 16) + s < P / 4 := by omega
      have hgetL := packW_get (w := 4) (L := P / 4) (i := 4 * (i / 16) + s) (f := g) hrlt hg
      have htb_lhs : (packW 4 (P / 4) g).testBit (4 * s + i) = (g (4 * (i / 16) + s)).testBit (i % 16) := by
        have heq : 4 * (4 * (i / 16) + s) + i % 16 = 4 * s + i := by omega
        have h1 : (packW 4 (P / 4) g).testBit (4 * s + i) =
            ((packW 4 (P / 4) g >>> (4 * (4 * (i / 16) + s))) &&& (2 ^ 4 - 1)).testBit (i % 16) := by
          rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hmod4,
            Bool.and_true, Nat.testBit_shiftRight, heq]
        rw [h1, hgetL]
      rw [htb_lhs]
      have hlt16384 : i / 16 < 16384 := by omega
      simp [hlt16384, hmod4]
    · have hfalse : (g (4 * (i / 16) + s)).testBit (i % 16) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (hg (4 * (i / 16) + s) (by omega))
          (Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ i % 16 by omega)))
      rw [hfalse]; simp [hmod4]
  · have hltR : packW 16 (P / 16) (fun m => g (4 * m + s)) < 2 ^ (16 * (P / 16)) := packW_lt hlt16
    have hfR : (packW 16 (P / 16) (fun m => g (4 * m + s))).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hltR (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    have hltL : packW 4 (P / 4) g < 2 ^ (4 * (P / 4)) := packW_lt hg
    have hfL : (packW 4 (P / 4) g).testBit (4 * s + i) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hltL (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    rw [hfR, hfL]; simp

def subCount16 (F W m off s k : ℕ) : ℕ :=
  ((Finset.range W).filter fun j => F.testBit j = true ∧ j % (16 * m) = 16 * k + 4 * s + off).card

theorem subCount16_le {F W m off s k : ℕ} (hm0 : 0 < m) :
    subCount16 F W m off s k ≤ W / (16 * m) + 1 := by
  unfold subCount16
  have h16m : 0 < 16 * m := by omega
  have hsub : (Finset.range W).filter (fun j => F.testBit j = true ∧ j % (16 * m) = 16 * k + 4 * s + off) ⊆
      (Finset.range (W / (16 * m) + 1)).image (fun t => 16 * k + 4 * s + off + (16 * m) * t) := by
    intro j hj
    obtain ⟨hjr, _, hmod⟩ := Finset.mem_filter.mp hj
    have hjW := Finset.mem_range.mp hjr
    refine Finset.mem_image.mpr ⟨j / (16 * m), Finset.mem_range.mpr ?_, ?_⟩
    · have : j / (16 * m) ≤ W / (16 * m) := Nat.div_le_div_right hjW.le
      omega
    · have hd := Nat.div_add_mod j (16 * m)
      omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))


theorem shiftLeft_add_distrib (a b s : ℕ) : (a + b) <<< s = (a <<< s) + (b <<< s) := by
  simp only [Nat.shiftLeft_eq, Nat.add_mul]

theorem shiftLeft_shiftLeft (a s1 s2 : ℕ) : (a <<< s1) <<< s2 = a <<< (s1 + s2) := by
  simp only [Nat.shiftLeft_eq, pow_add, mul_assoc]

theorem subCount16_le_four_fifths {F W S m off s k : ℕ}
    (hm0 : 0 < m) (h5m : m % 5 ≠ 0) (hSe : S % 2 = 0) (hoff : off < 4) (hs : s < 4) (hk : k < m)
    (hF5 : ∀ j < W, F.testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    subCount16 F W m off s k ≤ W / (16 * m) + 1 - W / (80 * m) := by
  set r0 := 16 * k + 4 * s + off
  have hr0 : r0 < 16 * m := by omega
  have hstep_mod : (48 * m) % 5 ≠ 0 := by omega
  have hex5 : ∀ a : ℕ, ∃ t < 5, (a + 48 * m * t) % 5 = 0 := fun a => by
    have ha : a % 5 < 5 := Nat.mod_lt a (by decide)
    have hsm : (48 * m) % 5 < 5 := Nat.mod_lt _ (by decide)
    have hsm_pos : 0 < (48 * m) % 5 := by omega
    have h1 : ∀ a5 < 5, ∀ s5 < 5, 0 < s5 → ∃ t < 5, (a5 + s5 * t) % 5 = 0 := by decide
    obtain ⟨t, ht, h0⟩ := h1 (a % 5) ha ((48 * m) % 5) hsm hsm_pos
    refine ⟨t, ht, ?_⟩
    rw [Nat.add_mod, Nat.mul_mod (48 * m), Nat.mod_eq_of_lt ht, Nat.add_mod_mod]
    exact h0
  set Q := W / (80 * m)
  have hQ80 : 80 * m * Q ≤ W := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self W (80 * m)
  have hbad_ex : ∀ c < Q, ∃ t < 5, F.testBit (r0 + 16 * m * (5 * c + t)) = false := by
    intro c hc
    obtain ⟨t, ht, h50⟩ := hex5 (val6 0 (S + r0 + 80 * m * c))
    refine ⟨t, ht, ?_⟩
    have hjW : r0 + 16 * m * (5 * c + t) < W := by
      have h1 : 5 * c + t + 1 ≤ 5 * Q := by omega
      have h2 : 16 * m * (5 * c + t) + 16 * m ≤ 80 * m * Q := by
        calc 16 * m * (5 * c + t) + 16 * m = 16 * m * (5 * c + t + 1) := by ring
          _ ≤ 16 * m * (5 * Q) := Nat.mul_le_mul_left _ h1
          _ = 80 * m * Q := by ring
      omega
    have hval : val6 0 (S + (r0 + 16 * m * (5 * c + t))) =
        val6 0 (S + r0 + 80 * m * c) + 48 * m * t := by
      unfold val6
      have he1 : (S + (r0 + 16 * m * (5 * c + t))) % 2 = (S + r0 + 80 * m * c) % 2 := by
        have : S + (r0 + 16 * m * (5 * c + t)) = (S + r0 + 80 * m * c) + 2 * (8 * m * t) := by ring
        rw [this, Nat.add_mul_mod_self_left]
      rw [he1]; ring
    have hd5 : 5 ∣ val6 0 (S + (r0 + 16 * m * (5 * c + t))) := by
      rw [hval]; exact Nat.dvd_of_mod_eq_zero h50
    cases htb : F.testBit (r0 + 16 * m * (5 * c + t)) with
    | false => rfl
    | true => exact absurd hd5 (hF5 _ hjW htb)
  choose tf htf_lt htf_false using hbad_ex
  set fbad : ℕ → ℕ := fun c => if hc : c < Q then 5 * c + tf c hc else 0
  set bad : Finset ℕ := (Finset.range Q).image fbad
  have hfbad_inj : Set.InjOn fbad (Finset.range Q : Set ℕ) := by
    intro c1 hc1 c2 hc2 heq
    have hc1' := Finset.mem_range.mp hc1; have hc2' := Finset.mem_range.mp hc2
    simp only [fbad, hc1', hc2', dite_true] at heq
    have h1 := htf_lt c1 hc1'; have h2 := htf_lt c2 hc2'; omega
  have hbad_card : bad.card = Q := by
    rw [Finset.card_image_of_injOn hfbad_inj, Finset.card_range]
  have hbad_sub : bad ⊆ Finset.range (W / (16 * m) + 1) := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    have hc' := Finset.mem_range.mp hc
    simp only [fbad, hc', dite_true, Finset.mem_range]
    have h5Q : 5 * Q ≤ W / (16 * m) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 16 * m)).mpr
      calc 5 * Q * (16 * m) = 80 * m * Q := by ring
        _ ≤ W := hQ80
    have := htf_lt c hc'; omega
  unfold subCount16
  have hsub : ((Finset.range W).filter fun j => F.testBit j = true ∧ j % (16 * m) = 16 * k + 4 * s + off) ⊆
      (Finset.range (W / (16 * m) + 1) \ bad).image (fun t => r0 + 16 * m * t) := by
    intro j hj
    obtain ⟨hjW, hFb, hmod⟩ := Finset.mem_filter.mp hj
    have hjW' := Finset.mem_range.mp hjW
    have hjdiv : j / (16 * m) < W / (16 * m) + 1 :=
      Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hjW'))
    have hjeq : r0 + 16 * m * (j / (16 * m)) = j := by
      have := Nat.div_add_mod j (16 * m); dsimp only [r0]; omega
    refine Finset.mem_image.mpr ⟨j / (16 * m), Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hjdiv, ?_⟩, hjeq⟩
    intro hmem
    obtain ⟨c, hc, hfc⟩ := Finset.mem_image.mp hmem
    have hc' := Finset.mem_range.mp hc
    simp only [fbad, hc', dite_true] at hfc
    have hf := htf_false c hc'
    rw [hfc, hjeq, hFb] at hf; cases hf
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
    rw [Finset.card_sdiff_of_subset hbad_sub, Finset.card_range, hbad_card]))
  exact hcard

theorem subCount16_lt_65535_of_not_dvd5 {F W S m off s k : ℕ}
    (hm0 : 0 < m) (hSe : S % 2 = 0) (hoff : off < 4) (hs : s < 4) (hk : k < m)
    (hW2M : W ≤ 2097152) (hW1M_or : W ≤ 1048576 ∨ 2 ≤ m)
    (hF5 : ∀ j < W, F.testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    subCount16 F W m off s k < 2 ^ 16 - 1 := by
  by_cases hsm : W < 65533 * (16 * m)
  · have hle := subCount16_le (F := F) (W := W) (m := m) (off := off) (s := s) (k := k) hm0
    have hdiv : W / (16 * m) < 65533 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hsm
    omega
  · have hm_le2 : m ≤ 2 := by omega
    have h5m : m % 5 ≠ 0 := by omega
    have h45 := subCount16_le_four_fifths hm0 h5m hSe hoff hs hk hF5
    have h1 : W / (16 * m) ≤ 65536 := by
      rcases hW1M_or with h1M | hm2
      · exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
      · exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
    have h2 : 10000 ≤ W / (80 * m) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    omega

theorem stage2_sub_eq_gen {F W P m off s : ℕ} (hm0 : 0 < m) (hP0 : 0 < P) (h16m : (16 * m) ∣ P)
    (hPle : P ≤ 262144) (hWP : W ≤ 14 * P)
    (hsub : ∀ k < m, subCount16 F W m off s k < 2 ^ 16 - 1)
    (hoff : off < 4) (hs : s < 4) :
    (((packW 4 (P / 4) (folded4 F W P off) >>> (4 * s)) &&& repK 14 15 16) % (2 ^ (16 * m) - 1)) =
      packW 16 m (subCount16 F W m off s) := by
  have hP16 : 16 ∣ P := dvd_trans (dvd_mul_right 16 m) h16m
  have hP4 : 4 ∣ P := dvd_trans (by decide : 4 ∣ 16) hP16
  have hgle : ∀ r < P / 4, folded4 F W P off r < 16 := fun r hr =>
    lt_of_le_of_lt (folded4_le hP4 hP0 hoff hr hWP) (by decide)
  rw [mask16_sub hP16 hPle hs hgle]
  obtain ⟨M, hPM⟩ := h16m
  have hP16M : P / 16 = m * M := by
    rw [hPM, show 16 * m * M = 16 * (m * M) by ring, Nat.mul_div_cancel_left _ (by decide)]
  rw [hP16M]
  have hsum_eq : ∀ k < m,
      (∑ t ∈ Finset.range M, folded4 F W P off (4 * (k + m * t) + s)) = subCount16 F W m off s k := by
    intro k hk
    unfold folded4 subCount16
    rw [← Finset.card_biUnion]
    · congr 1; ext j
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨t, _, hjW, hFb, _, hmodP⟩
        have heq1 : 4 * (4 * (k + m * t) + s) + off = 16 * k + 4 * s + off + (16 * m) * t := by ring
        have hmod16 : j % (16 * m) = (j % P) % (16 * m) := (Nat.mod_mod_of_dvd j ⟨M, hPM⟩).symm
        rw [hmod16, hmodP, heq1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        exact ⟨hjW, hFb, rfl⟩
      · rintro ⟨hjW, hFb, hmod16⟩
        have h16m_pos : 0 < 16 * m := by omega
        have htlt : (j % P) / (16 * m) < M := by
          have hltP : j % P < 16 * m * M := hPM ▸ Nat.mod_lt j hP0
          exact (Nat.div_lt_iff_lt_mul h16m_pos).mpr (by rw [mul_comm]; exact hltP)
        refine ⟨(j % P) / (16 * m), htlt, hjW, hFb, ?_, ?_⟩
        · have : j % 4 = (j % (16 * m)) % 4 := (Nat.mod_mod_of_dvd j (dvd_mul_of_dvd_left (by decide : 4 ∣ 16) m)).symm
          rw [this, hmod16]; omega
        · have hd := Nat.div_add_mod (j % P) (16 * m)
          have hmm : (j % P) % (16 * m) = j % (16 * m) := Nat.mod_mod_of_dvd j ⟨M, hPM⟩
          rw [hmm, hmod16] at hd
          linarith
    · intro t1 _ t2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j h1 h2
      have e1 := (Finset.mem_filter.mp h1).2.2.2
      have e2 := (Finset.mem_filter.mp h2).2.2.2
      have : 16 * m * t1 = 16 * m * t2 := by linarith
      exact hne (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 16 * m) this)
  rw [packW_mod_mersenne hm0 (by decide) (fun k hk => by rw [hsum_eq k hk]; exact hsub k hk)]
  unfold packW
  refine Finset.sum_congr rfl fun k hk => by dsimp only; rw [hsum_eq k (Finset.mem_range.mp hk)]

theorem rot16_packW {m sh : ℕ} {f : ℕ → ℕ} (hsh : sh < m) (hf : ∀ k < m, f k < 2 ^ 16) :
    rot16 (16 * sh, 16 * (m - sh), 2 ^ (16 * (m - sh)) - 1) (packW 16 m f) =
      packW 16 m (fun k => f ((k + m - sh) % m)) := by
  unfold rot16; dsimp only
  change ((packW 16 m f &&& (2 ^ (16 * (m - sh)) - 1)) <<< (16 * sh)) +
      (packW 16 m f >>> (16 * (m - sh))) = _
  have hm_eq : m = (m - sh) + sh := by omega
  have hsp : (packW 16 m f &&& (2 ^ (16 * (m - sh)) - 1)) = packW 16 (m - sh) f ∧
      (packW 16 m f >>> (16 * (m - sh))) = packW 16 sh (fun j => f ((m - sh) + j)) := by
    have h1 := packW_split (w := 16) (A := m - sh) (B := sh) (f := f) (fun i hi => hf i (by omega))
    rwa [← hm_eq] at h1
  rw [hsp.1, hsp.2, Nat.shiftLeft_eq, Nat.add_comm]
  unfold packW
  have h1 : ∑ i ∈ Finset.range sh, f ((m - sh) + i) * (2 ^ 16) ^ i =
      ∑ i ∈ Finset.range sh, f ((i + m - sh) % m) * (2 ^ 16) ^ i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [show i + m - sh = (m - sh) + i by omega, Nat.mod_eq_of_lt (by omega)]
  have h2 : (∑ i ∈ Finset.range (m - sh), f i * (2 ^ 16) ^ i) * 2 ^ (16 * sh) =
      ∑ i ∈ Finset.range (m - sh), f ((sh + i + m - sh) % m) * (2 ^ 16) ^ (sh + i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [show sh + i + m - sh = i + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
      pow_add, pow_mul]; ring
  rw [h1, h2, ← Finset.sum_range_add, show sh + (m - sh) = m by omega]


def survCount (F W S q a : ℕ) : ℕ :=
  ((Finset.range W).filter fun j => F.testBit j = true ∧ val6 0 (S + j) % q = a).card

def laneSurv (F W S q k : ℕ) : ℕ := survCount F W S q (laneRes q k)

def QValidGen (q P W : ℕ) : Prop :=
  let g := gOf q
  let L := lOf q
  (g = 1 ∨ g = 3 ∨ g = 4 ∨ g = 8 ∨ g = 12 ∨ g = 16 ∨ g = 24 ∨ g = 48) ∧
  0 < L ∧ q = g * L ∧ ((48 / g) * invStep g L) % L = 1 % L ∧
  0 < P ∧ (16 * L) ∣ P ∧ P ≤ 262144 ∧ min W 1048576 ≤ 14 * P ∧
  W ≤ 2097152 ∧ (W ≤ 1048576 ∨ 2 ≤ L) ∧
  (W < 65500 * qLanes q ∨ (W ≤ 80000 * qLanes q ∧ L % 5 ≠ 0))

theorem survCount_eq_finset_sum {F W S q g L b k : ℕ}
    (hg_dvd : g ∣ 48) (hg : g = gOf q) (hL : L = lOf q) (hq : q = g * L) (hL0 : 0 < L)
    (hinv : ((48 / g) * invStep g L) % L = 1 % L)
    (h16S : 16 ∣ S) (hb : b < g) (hk : k < L) :
    survCount F W S q ((b + 48 * k) % q) =
      ∑ r ∈ (Finset.range 16).filter (fun r => val6 0 r % g = b),
        subCount16 F W L (r % 4) (r / 4)
          (((k + L - (invStep g L * (3 * S / g)) % L) % L + L - shQGen q (r % 4) (r / 4)) % L) := by
  have hg0 : 0 < g := by omega
  have hSe : S % 2 = 0 := by omega
  have h48g : g * (48 / g) = 48 := Nat.mul_div_cancel' hg_dvd
  have h3Sg : g * (3 * S / g) = 3 * S :=
    Nat.mul_div_cancel' (dvd_trans hg_dvd (by obtain ⟨t, ht⟩ := h16S; exact ⟨t, by omega⟩))
  unfold survCount subCount16
  rw [← Finset.card_biUnion]
  · congr 1; ext j
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hjW, hFb, hmodq⟩
      set r := j % 16
      have hr16 : r < 16 := Nat.mod_lt j (by decide)
      have hval_j : val6 0 (S + j) = 3 * S + val6 0 r + 48 * (j / 16) := by unfold val6; omega
      have hmodg : val6 0 r % g = b := by
        have h1 := congrArg (· % g) hmodq
        have hgd : g ∣ q := ⟨L, hq⟩
        rw [Nat.mod_mod_of_dvd _ hgd, Nat.mod_mod_of_dvd _ hgd, hval_j] at h1
        have h2 : (3 * S + val6 0 r + 48 * (j / 16)) % g = val6 0 r % g := by
          rw [← h3Sg, ← h48g, show g * (3 * S / g) + val6 0 r + g * (48 / g) * (j / 16) =
            val6 0 r + g * (3 * S / g + (48 / g) * (j / 16)) by ring, Nat.add_mul_mod_self_left]
        have h3 : (b + 48 * k) % g = b := by
          rw [← h48g, show b + g * (48 / g) * k = b + g * ((48 / g) * k) by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
        rw [h2, h3] at h1; exact h1
      refine ⟨r, ⟨hr16, hmodg⟩, hjW, hFb, ?_⟩
      have hvr : val6 0 r = b + g * (val6 0 r / g) := by have := Nat.div_add_mod (val6 0 r) g; omega
      have hmul_eq : (g * (3 * S / g + val6 0 r / g + (48 / g) * (j / 16))) % (g * L) =
          (g * ((48 / g) * k)) % (g * L) := by
        have hL1 : val6 0 (S + j) = b + g * (3 * S / g + val6 0 r / g + (48 / g) * (j / 16)) := by
          calc val6 0 (S + j) = 3 * S + val6 0 r + 48 * (j / 16) := hval_j
            _ = g * (3 * S / g) + (b + g * (val6 0 r / g)) + g * (48 / g) * (j / 16) := by rw [h3Sg, h48g, ← hvr]
            _ = b + g * (3 * S / g + val6 0 r / g + (48 / g) * (j / 16)) := by ring
        have hR1 : b + 48 * k = b + g * ((48 / g) * k) := by
          calc b + 48 * k = b + g * (48 / g) * k := by rw [h48g]
            _ = b + g * ((48 / g) * k) := by ring
        rw [hq, hL1, hR1] at hmodq
        have hsub_b : ∀ A B : ℕ, (b + g * A) % (g * L) = (b + g * B) % (g * L) → (g * A) % (g * L) = (g * B) % (g * L) := by
          intro A B hAB
          have h3 : ∀ X : ℕ, (b + g * X) % (g * L) = b + g * (X % L) := fun X => by
            have := Nat.div_add_mod X L
            have hXm : X % L + 1 ≤ L := Nat.mod_lt X hL0
            have hlt : b + g * (X % L) < g * L := by nlinarith
            rw [show b + g * X = (b + g * (X % L)) + (g * L) * (X / L) by nlinarith,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
          rw [h3 A, h3 B] at hAB
          rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]; omega
        exact hsub_b _ _ hmodq
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmul_eq
      have hmodL : (3 * S / g + val6 0 r / g + (48 / g) * (j / 16)) % L = ((48 / g) * k) % L :=
        Nat.eq_of_mul_eq_mul_left hg0 hmul_eq
      have hmul_inv : (invStep g L * (3 * S / g + val6 0 r / g + (48 / g) * (j / 16))) % L =
          (invStep g L * ((48 / g) * k)) % L := by
        rw [Nat.mul_mod, hmodL, ← Nat.mul_mod]
      have hrhs_k : (invStep g L * ((48 / g) * k)) % L = k % L := by
        rw [← Nat.mul_assoc, Nat.mul_comm (invStep g L), Nat.mul_mod, hinv, ← Nat.mul_mod, Nat.one_mul]
      have hr_eq : 4 * (r / 4) + r % 4 = r := Nat.div_add_mod r 4
      have hsh_eq : shQGen q (r % 4) (r / 4) = (invStep g L * (val6 0 r / g)) % L := by
        unfold shQGen; rw [← hg, ← hL, hr_eq]
      have hlhs_j : (invStep g L * (3 * S / g + val6 0 r / g + (48 / g) * (j / 16))) % L =
          ((invStep g L * (3 * S / g)) % L + shQGen q (r % 4) (r / 4) + (j / 16) % L) % L := by
        rw [hsh_eq, mul_add, mul_add]
        have hj_inv : (invStep g L * ((48 / g) * (j / 16))) % L = (j / 16) % L := by
          rw [← Nat.mul_assoc, Nat.mul_comm (invStep g L), Nat.mul_mod, hinv, ← Nat.mul_mod, Nat.one_mul]
        rw [Nat.add_mod, Nat.add_mod (invStep g L * (3 * S / g)), hj_inv, Nat.mod_add_mod]
      rw [hlhs_j, hrhs_k, Nat.mod_eq_of_lt hk] at hmul_inv
      set sS := (invStep g L * (3 * S / g)) % L
      set sR := shQGen q (r % 4) (r / 4)
      have hsS : sS < L := Nat.mod_lt _ hL0
      have hsR : sR < L := by unfold sR shQGen; rw [← hL]; exact Nat.mod_lt _ hL0
      have hjL : (j / 16) % L < L := Nat.mod_lt _ hL0
      have htarget : (j / 16) % L = ((k + L - sS) % L + L - sR) % L := by
        have h2 : (sS + sR + ((k + L - sS) % L + L - sR) % L) % L = k := by
          have ha : (sR + ((k + L - sS) % L + L - sR) % L) % L = (k + L - sS) % L := by
            have hlt : (k + L - sS) % L < L := Nat.mod_lt _ hL0
            rw [Nat.add_mod_mod, show sR + ((k + L - sS) % L + L - sR) = (k + L - sS) % L + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          rw [add_assoc, Nat.add_mod, ha, ← Nat.add_mod,
            show sS + (k + L - sS) = k + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        have h3 : (sS + sR + (j / 16) % L) % L = (sS + sR + ((k + L - sS) % L + L - sR) % L) % L := by
          rw [hmul_inv, h2]
        have h4 : ∀ a x y : ℕ, x < L → y < L → (a + x) % L = (a + y) % L → x = y := fun a x y hx hy h => by
          have : (L - a % L + (a + x)) % L = (L - a % L + (a + y)) % L := by
            rw [Nat.add_mod, h, ← Nat.add_mod]
          have hc : ∀ z, z < L → (L - a % L + (a + z)) % L = z := fun z hz => by
            have haL : a % L < L := Nat.mod_lt a hL0
            have hq_a := Nat.div_add_mod a L
            have heq : L - a % L + (a + z) = z + L * (a / L + 1) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
          rw [hc x hx, hc y hy] at this; exact this
        exact h4 (sS + sR) _ _ hjL (Nat.mod_lt _ hL0) h3
      have hdiv_j : j % (16 * L) = 16 * ((j / 16) % L) + r := by
        have h2 := Nat.div_add_mod j 16
        have h3 := Nat.div_add_mod (j / 16) L
        have h4 : j = (16 * ((j / 16) % L) + r) + (16 * L) * ((j / 16) / L) := by
          have : 16 * (L * ((j / 16) / L)) = (16 * L) * ((j / 16) / L) := by ring
          have : 16 * (j / 16) = 16 * (L * ((j / 16) / L)) + 16 * ((j / 16) % L) := by rw [← Nat.mul_add, h3]
          omega
        have hlt16L : 16 * ((j / 16) % L) + r < 16 * L := by
          have h1 : 16 * ((j / 16) % L) + 16 ≤ 16 * L := by
            rw [show 16 * ((j / 16) % L) + 16 = 16 * ((j / 16) % L + 1) by ring]
            exact Nat.mul_le_mul_left 16 hjL
          omega
        conv_lhs => rw [h4]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt16L]
      rw [hdiv_j, htarget]; omega
    · rintro ⟨r, ⟨hr16, hmodg⟩, hjW, hFb, hmod16L⟩
      refine ⟨hjW, hFb, ?_⟩
      have hr_eq : 4 * (r / 4) + r % 4 = r := Nat.div_add_mod r 4
      set sS := (invStep g L * (3 * S / g)) % L
      set sR := shQGen q (r % 4) (r / 4)
      set tL := ((k + L - sS) % L + L - sR) % L
      have htL : tL < L := Nat.mod_lt _ hL0
      have hsS : sS < L := Nat.mod_lt _ hL0
      have hsR : sR < L := by unfold sR shQGen; rw [← hL]; exact Nat.mod_lt _ hL0
      have hj_r : j % 16 = r := by
        have h1 : j % 16 = (j % (16 * L)) % 16 := (Nat.mod_mod_of_dvd j (dvd_mul_right 16 L)).symm
        rw [h1, hmod16L, show 16 * tL + 4 * (r / 4) + r % 4 = r + 16 * tL by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr16]
      have hj_divL : (j / 16) % L = tL := by
        have h2 := Nat.div_add_mod j 16
        have h3 := Nat.div_add_mod (j / 16) L
        have h4 : j = (16 * ((j / 16) % L) + r) + (16 * L) * ((j / 16) / L) := by
          have : 16 * (L * ((j / 16) / L)) = (16 * L) * ((j / 16) / L) := by ring
          have : 16 * (j / 16) = 16 * (L * ((j / 16) / L)) + 16 * ((j / 16) % L) := by rw [← Nat.mul_add, h3]
          omega
        have hlt16L : 16 * ((j / 16) % L) + r < 16 * L := by
          have h1 : 16 * ((j / 16) % L) + 16 ≤ 16 * L := by
            rw [show 16 * ((j / 16) % L) + 16 = 16 * ((j / 16) % L + 1) by ring]
            exact Nat.mul_le_mul_left 16 (Nat.mod_lt (j / 16) hL0)
          omega
        have h5 : j % (16 * L) = 16 * ((j / 16) % L) + r := by
          conv_lhs => rw [h4]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt16L]
        omega
      have hval_j : val6 0 (S + j) = 3 * S + val6 0 r + 48 * (j / 16) := by unfold val6; omega
      have hvr : val6 0 r = b + g * (val6 0 r / g) := by have := Nat.div_add_mod (val6 0 r) g; omega
      have hL1 : val6 0 (S + j) = b + g * (3 * S / g + val6 0 r / g + (48 / g) * (j / 16)) := by
        calc val6 0 (S + j) = 3 * S + val6 0 r + 48 * (j / 16) := hval_j
          _ = g * (3 * S / g) + (b + g * (val6 0 r / g)) + g * (48 / g) * (j / 16) := by rw [h3Sg, h48g, ← hvr]
          _ = b + g * (3 * S / g + val6 0 r / g + (48 / g) * (j / 16)) := by ring
      have hR1 : b + 48 * k = b + g * ((48 / g) * k) := by
        calc b + 48 * k = b + g * (48 / g) * k := by rw [h48g]
          _ = b + g * ((48 / g) * k) := by ring
      have hsh_eq : sR = (invStep g L * (val6 0 r / g)) % L := by
        unfold sR shQGen; rw [← hg, ← hL, hr_eq]
      have hsum_tL : (sS + sR + tL) % L = k := by
        have ha : (sR + tL) % L = (k + L - sS) % L := by
          dsimp only [tL]
          have hlt : (k + L - sS) % L < L := Nat.mod_lt _ hL0
          rw [Nat.add_mod_mod, show sR + ((k + L - sS) % L + L - sR) = (k + L - sS) % L + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        rw [add_assoc, Nat.add_mod, ha, ← Nat.add_mod,
          show sS + (k + L - sS) = k + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      have hm1 : ((48 / g) * (sS + sR + tL)) % L = ((48 / g) * k) % L := by
        rw [Nat.mul_mod, hsum_tL, ← Nat.mod_eq_of_lt hk, ← Nat.mul_mod, Nat.mod_eq_of_lt hk]
      have hm2 : ∀ z, ((48 / g) * ((invStep g L * z) % L)) % L = z % L := fun z => by
        rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_mod, hinv, ← Nat.mul_mod, Nat.one_mul]
      have hcong : (3 * S / g + val6 0 r / g + (48 / g) * (j / 16)) % L = ((48 / g) * k) % L := by
        have he1 : ((48 / g) * sS) % L = (3 * S / g) % L := hm2 (3 * S / g)
        have he2 : ((48 / g) * sR) % L = (val6 0 r / g) % L := by rw [hsh_eq]; exact hm2 (val6 0 r / g)
        have he3 : ((48 / g) * tL) % L = ((48 / g) * (j / 16)) % L := by rw [← hj_divL, Nat.mul_mod_mod]
        calc (3 * S / g + val6 0 r / g + (48 / g) * (j / 16)) % L
            = (((3 * S / g) % L + (val6 0 r / g) % L) % L + ((48 / g) * (j / 16)) % L) % L := by
              rw [Nat.add_mod, Nat.add_mod (3 * S / g)]
          _ = ((((48 / g) * sS) % L + ((48 / g) * sR) % L) % L + ((48 / g) * tL) % L) % L := by
              rw [he1, he2, he3]
          _ = ((48 / g) * sS + (48 / g) * sR + (48 / g) * tL) % L := by
              rw [← Nat.add_mod ((48 / g) * sS), ← Nat.add_mod]
          _ = ((48 / g) * (sS + sR + tL)) % L := by
              rw [show (48 / g) * sS + (48 / g) * sR + (48 / g) * tL = (48 / g) * (sS + sR + tL) by ring]
          _ = ((48 / g) * k) % L := hm1
      rw [hL1, hR1, hq]
      have hfin : ∀ A B : ℕ, A % L = B % L → (b + g * A) % (g * L) = (b + g * B) % (g * L) := fun A B hAB => by
        have h3 : ∀ X : ℕ, (b + g * X) % (g * L) = b + g * (X % L) := fun X => by
          have hX := Nat.div_add_mod X L
          have hlt : b + g * (X % L) < g * L := by
            have h1 : g * (X % L) + g ≤ g * L := by
              rw [show g * (X % L) + g = g * (X % L + 1) by ring]
              exact Nat.mul_le_mul_left g (Nat.mod_lt X hL0)
            omega
          have hsplit : b + g * X = (b + g * (X % L)) + (g * L) * (X / L) := by
            have h1 : g * X = g * (L * (X / L)) + g * (X % L) := by rw [← Nat.mul_add, hX]
            have h2 : g * (L * (X / L)) = (g * L) * (X / L) := by ring
            omega
          conv_lhs => rw [hsplit]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        rw [h3 A, h3 B, hAB]
      exact hfin _ _ hcong
  · intro r1 hr1 r2 hr2 hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro j h1 h2
    have hr1' := (Finset.mem_filter.mp hr1).1; have hr2' := (Finset.mem_filter.mp hr2).1
    have h16_1 : j % 16 = r1 := by
      have hm := (Finset.mem_filter.mp h1).2.2
      have h1' : j % 16 = (j % (16 * L)) % 16 := (Nat.mod_mod_of_dvd j (dvd_mul_right 16 L)).symm
      have hr1_eq : 4 * (r1 / 4) + r1 % 4 = r1 := Nat.div_add_mod r1 4
      rw [h1', hm, add_assoc, hr1_eq, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hr1')]
    have h16_2 : j % 16 = r2 := by
      have hm := (Finset.mem_filter.mp h2).2.2
      have h2' : j % 16 = (j % (16 * L)) % 16 := (Nat.mod_mod_of_dvd j (dvd_mul_right 16 L)).symm
      have hr2_eq : 4 * (r2 / 4) + r2 % 4 = r2 := Nat.div_add_mod r2 4
      rw [h2', hm, add_assoc, hr2_eq, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hr2')]
    exact hne (h16_1.symm.trans h16_2)

private theorem bucketsOf_lt :
    ∀ g ∈ ([1, 3, 4, 8, 12, 16, 24, 48] : List ℕ),
      ∀ i ∈ List.range (bucketsOf g).length, (bucketsOf g).getD i 0 < g := by decide

private theorem bucketsOf_card :
    ∀ g ∈ ([1, 3, 4, 8, 12, 16, 24, 48] : List ℕ),
      ∀ i ∈ List.range (bucketsOf g).length,
        ((Finset.range 16).filter (fun r => val6 0 r % g = (bucketsOf g).getD i 0)).card *
          (bucketsOf g).length = 16 := by decide


theorem survCount_lt_65535_of_not_dvd5 {F W S P q k : ℕ}
    (hQ : QValidGen q P W) (h16S : 16 ∣ S) (hk : k < qLanes q)
    (hF5 : ∀ j < W, F.testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    laneSurv F W S q k < 2 ^ 16 - 1 := by
  obtain ⟨hg_cases, hL0, hq, hinv, _, _, _, _, _, _, hW_case⟩ := hQ
  set g := gOf q; set L := lOf q
  have hSe : S % 2 = 0 := by omega
  have hg_mem : g ∈ ([1, 3, 4, 8, 12, 16, 24, 48] : List ℕ) := by
    rcases hg_cases with h | h | h | h | h | h | h | h <;> simp [h]
  have hg_dvd : g ∣ 48 := by rcases hg_cases with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hbi : k / L < (bucketsOf g).length := by
    unfold qLanes at hk; change k < (bucketsOf g).length * L at hk
    exact (Nat.div_lt_iff_lt_mul hL0).mpr hk
  have hkm : k % L < L := Nat.mod_lt k hL0
  have hb_lt : (bucketsOf g).getD (k / L) 0 < g :=
    bucketsOf_lt g hg_mem (k / L) (List.mem_range.mpr hbi)
  have hcard_f : ((Finset.range 16).filter (fun r => val6 0 r % g = (bucketsOf g).getD (k / L) 0)).card *
      (bucketsOf g).length = 16 :=
    bucketsOf_card g hg_mem (k / L) (List.mem_range.mpr hbi)
  set C := ((Finset.range 16).filter (fun r => val6 0 r % g = (bucketsOf g).getD (k / L) 0)).card
  have hC16 : C ≤ 16 := (Finset.card_filter_le _ _).trans (by simp)
  have hbg_pos : 0 < (bucketsOf g).length := by
    by_contra h0; have : (bucketsOf g).length = 0 := by omega
    rw [this, Nat.mul_zero] at hcard_f; cases hcard_f
  have hqL_pos : 0 < qLanes q := Nat.mul_pos hbg_pos hL0
  have hCW : C * (W / (16 * L)) ≤ W / qLanes q := by
    apply (Nat.le_div_iff_mul_le hqL_pos).mpr
    have h16L : (W / (16 * L)) * (16 * L) ≤ W := Nat.div_mul_le_self W (16 * L)
    have hqL_eq : qLanes q = (bucketsOf g).length * L := rfl
    calc C * (W / (16 * L)) * qLanes q = (W / (16 * L)) * (C * (bucketsOf g).length * L) := by rw [hqL_eq]; ring
      _ = (W / (16 * L)) * (16 * L) := by rw [hcard_f]
      _ ≤ W := h16L
  unfold laneSurv laneRes; dsimp only
  change survCount F W S q (((bucketsOf g).getD (k / L) 0 + 48 * (k % L)) % q) < 2 ^ 16 - 1
  rw [survCount_eq_finset_sum hg_dvd rfl rfl hq hL0 hinv h16S hb_lt hkm]
  rcases hW_case with hWsm | ⟨hW80, h5L⟩
  · have h1 : ∀ r ∈ (Finset.range 16).filter (fun r => val6 0 r % g = (bucketsOf g).getD (k / L) 0),
        subCount16 F W L (r % 4) (r / 4)
          (((k % L + L - (invStep g L * (3 * S / g)) % L) % L + L - shQGen q (r % 4) (r / 4)) % L) ≤ W / (16 * L) + 1 :=
      fun r _ => subCount16_le hL0
    have hsum_le := Finset.sum_le_card_nsmul _ _ _ h1
    rw [smul_eq_mul] at hsum_le
    have hdiv : W / qLanes q < 65500 := (Nat.div_lt_iff_lt_mul hqL_pos).mpr hWsm
    exact lt_of_le_of_lt hsum_le (by rw [mul_add, mul_one]; change C * (W / (16 * L)) + C < 65535; omega)
  · have h1 : ∀ r ∈ (Finset.range 16).filter (fun r => val6 0 r % g = (bucketsOf g).getD (k / L) 0),
        subCount16 F W L (r % 4) (r / 4)
          (((k % L + L - (invStep g L * (3 * S / g)) % L) % L + L - shQGen q (r % 4) (r / 4)) % L) ≤ W / (16 * L) + 1 - W / (80 * L) :=
      fun r hr => subCount16_le_four_fifths hL0 h5L hSe (Nat.mod_lt r (by decide))
        (by have := Finset.mem_range.mp (Finset.mem_filter.mp hr).1; omega) (Nat.mod_lt _ hL0) hF5
    have hsum_le := Finset.sum_le_card_nsmul _ _ _ h1
    rw [smul_eq_mul] at hsum_le
    have hdiv80 : W / qLanes q ≤ 80000 := (Nat.div_le_iff_le_mul_add_pred hqL_pos).mpr (by omega)
    have h5d : W / (16 * L) ≤ 5 * (W / (80 * L)) + 4 := by
      have : (W / (16 * L)) / 5 = W / (80 * L) := by
        rw [Nat.div_div_eq_div_mul, show 16 * L * 5 = 80 * L by ring]
      have hd := Nat.div_add_mod (W / (16 * L)) 5
      have hm := Nat.mod_lt (W / (16 * L)) (by decide : 0 < 5)
      omega
    have h45 : 5 * (W / (16 * L) + 1 - W / (80 * L)) ≤ 4 * (W / (16 * L)) + 9 := by omega
    have h5s : 5 * (C * (W / (16 * L) + 1 - W / (80 * L))) ≤ 4 * (C * (W / (16 * L))) + 9 * C := by
      calc 5 * (C * (W / (16 * L) + 1 - W / (80 * L))) = C * (5 * (W / (16 * L) + 1 - W / (80 * L))) := by ring
        _ ≤ C * (4 * (W / (16 * L)) + 9) := Nat.mul_le_mul_left C h45
        _ = 4 * (C * (W / (16 * L))) + 9 * C := by ring
    exact lt_of_le_of_lt hsum_le (by change C * (W / (16 * L) + 1 - W / (80 * L)) < 65535; omega)

theorem survCount_lt_65536_of_not_dvd5 {F W S P q k : ℕ}
    (hQ : QValidGen q P W) (h16S : 16 ∣ S) (hk : k < qLanes q)
    (hF5 : ∀ j < W, F.testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    laneSurv F W S q k < 2 ^ 16 :=
  (survCount_lt_65535_of_not_dvd5 hQ h16S hk hF5).trans (by decide)

def qListLanes : List ℕ → ℕ
  | [] => 0
  | q :: rest => qLanes q + qListLanes rest

def qListSurv (F W S : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | q :: rest, j => if j < qLanes q then laneSurv F W S q j else qListSurv F W S rest (j - qLanes q)

def qListQ : List ℕ → ℕ → ℕ
  | [], _ => 0
  | q :: rest, j => if j < qLanes q then q else qListQ rest (j - qLanes q)

def qListOff : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | q :: rest, acc, j => if j < qLanes q then acc else qListOff rest (acc + qLanes q) (j - qLanes q)

theorem qListSurv_eq_laneSurv (F W S : ℕ) (qs : List ℕ) :
    ∀ acc j, j < qListLanes qs →
    qListSurv F W S qs j = laneSurv F W S (qListQ qs j) ((acc + j) - qListOff qs acc j) := by
  induction qs with
  | nil => intro _ j hj; simp [qListLanes] at hj
  | cons q rest ih =>
    intro acc j hj; unfold qListSurv qListQ qListOff
    by_cases h : j < qLanes q
    · simp [h]
    · simp only [h, ite_false]; unfold qListLanes at hj
      have hrec := ih (acc + qLanes q) (j - qLanes q) (by omega)
      rwa [show acc + qLanes q + (j - qLanes q) = acc + j by omega] at hrec

theorem mkQCtxF_lanes (q : ℕ) : (mkQCtxF q id).lanes = qLanes q := by
  unfold mkQCtxF; simp only [forceNat_eq, id_eq]

noncomputable def stdU16 (F W P : ℕ) : U16 :=
  let v0 := packW 4 (P / 4) (folded4 F W P 0)
  let v1 := packW 4 (P / 4) (folded4 F W P 1)
  let v2 := packW 4 (P / 4) (folded4 F W P 2)
  let v3 := packW 4 (P / 4) (folded4 F W P 3)
  let m16 := repK 14 15 16
  ⟨Nat.land v0 m16, Nat.land (Nat.shiftRight v0 4) m16, Nat.land (Nat.shiftRight v0 8) m16, Nat.land (Nat.shiftRight v0 12) m16,
   Nat.land v1 m16, Nat.land (Nat.shiftRight v1 4) m16, Nat.land (Nat.shiftRight v1 8) m16, Nat.land (Nat.shiftRight v1 12) m16,
   Nat.land v2 m16, Nat.land (Nat.shiftRight v2 4) m16, Nat.land (Nat.shiftRight v2 8) m16, Nat.land (Nat.shiftRight v2 12) m16,
   Nat.land v3 m16, Nat.land (Nat.shiftRight v3 4) m16, Nat.land (Nat.shiftRight v3 8) m16, Nat.land (Nat.shiftRight v3 12) m16⟩

theorem mkU16Tree4_eq {α : Sort u} {F W P : ℕ} (hP4 : 4 ∣ P) (hP0 : 0 < P) (hW4 : 4 ∣ W) (hWP : W ≤ 14 * P)
    (k : U16 → α) :
    mkU16Tree4 (repK 14 15 16) P (2 ^ P - 1) (2 ^ (2 * P) - 1) (2 ^ (4 * P) - 1) (2 ^ (8 * P) - 1)
      (packW 4 (W / 4) (streamF F W 0)) (packW 4 (W / 4) (streamF F W 1))
      (packW 4 (W / 4) (streamF F W 2)) (packW 4 (W / 4) (streamF F W 3)) k = k (stdU16 F W P) := by
  unfold mkU16Tree4; simp only [forceNat_eq]
  rw [treeFold4_eq hP4 hP0 (by decide) hW4 hWP, treeFold4_eq hP4 hP0 (by decide) hW4 hWP,
      treeFold4_eq hP4 hP0 (by decide) hW4 hWP, treeFold4_eq hP4 hP0 (by decide) hW4 hWP]
  rfl

theorem pop4A_eq {F S off : ℕ} (hSe : S % 2 = 0) (hoff : off < 4)
    (hF5 : ∀ j < 131072, F.testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    pop4A (repK 14 15 16) 16384 (2 ^ 16384 - 1) (2 ^ (2 * 16384) - 1) (2 ^ (4 * 16384) - 1)
      (packW 4 (131072 / 4) (streamF F 131072 off)) =
      (subCount16 F 131072 1 off 0 0 + subCount16 F 131072 1 off 1 0) +
      (subCount16 F 131072 1 off 2 0 + subCount16 F 131072 1 off 3 0) := by
  unfold pop4A; simp only [forceNat_eq]
  rw [treeFold3_eq (by decide) (by decide) hoff (by decide) (by decide)]
  set v := packW 4 (16384 / 4) (folded4 F 131072 16384 off)
  set m16 := repK 14 15 16
  have hsub : ∀ s < 4, ((v >>> (4 * s)) &&& m16) % 65535 = subCount16 F 131072 1 off s 0 := fun s hs => by
    have hlt : ∀ k < 1, subCount16 F 131072 1 off s k < 2 ^ 16 - 1 := fun k hk =>
      subCount16_lt_65535_of_not_dvd5 (by decide) hSe hoff hs hk (by decide) (Or.inl (by decide)) hF5
    have h := stage2_sub_eq_gen (F := F) (W := 131072) (P := 16384) (m := 1) (off := off) (s := s)
      (by decide) (by decide) (by decide) (by decide) (by decide) hlt hoff hs
    rw [show packW 16 1 (subCount16 F 131072 1 off s) = subCount16 F 131072 1 off s 0 by simp [packW]] at h
    exact h
  have hle : ∀ s < 4, subCount16 F 131072 1 off s 0 ≤ 8193 := fun s _ =>
    (subCount16_le (by decide : 0 < 1)).trans (by decide)
  change ((Nat.land v m16 + Nat.land (v >>> 4) m16) + (Nat.land (v >>> 8) m16 + Nat.land (v >>> 12) m16)) % 65535 = _
  have h0 : Nat.land v m16 % 65535 = subCount16 F 131072 1 off 0 0 := by simpa using hsub 0 (by decide)
  have h1 : Nat.land (v >>> 4) m16 % 65535 = subCount16 F 131072 1 off 1 0 := hsub 1 (by decide)
  have h2 : Nat.land (v >>> 8) m16 % 65535 = subCount16 F 131072 1 off 2 0 := hsub 2 (by decide)
  have h3 : Nat.land (v >>> 12) m16 % 65535 = subCount16 F 131072 1 off 3 0 := hsub 3 (by decide)
  rw [Nat.add_mod, Nat.add_mod (Nat.land v m16), Nat.add_mod (Nat.land (v >>> 8) m16), h0, h1, h2, h3]
  have h01 : subCount16 F 131072 1 off 0 0 + subCount16 F 131072 1 off 1 0 < 65535 := by
    have := hle 0 (by decide); have := hle 1 (by decide); omega
  have h23 : subCount16 F 131072 1 off 2 0 + subCount16 F 131072 1 off 3 0 < 65535 := by
    have := hle 2 (by decide); have := hle 3 (by decide); omega
  have hsum_lt : (subCount16 F 131072 1 off 0 0 + subCount16 F 131072 1 off 1 0) +
      (subCount16 F 131072 1 off 2 0 + subCount16 F 131072 1 off 3 0) < 65535 := by
    have := hle 0 (by decide); have := hle 1 (by decide); have := hle 2 (by decide); have := hle 3 (by decide); omega
  rw [Nat.mod_eq_of_lt h01, Nat.mod_eq_of_lt h23, Nat.mod_eq_of_lt hsum_lt]

theorem packW_qList_cons (F W S q : ℕ) (qs : List ℕ) :
    packW 16 (qListLanes (q :: qs)) (qListSurv F W S (q :: qs)) =
      packW 16 (qLanes q) (laneSurv F W S q) +
        (packW 16 (qListLanes qs) (qListSurv F W S qs) <<< (16 * qLanes q)) :=
  (packW_append (w := 16) (A := qLanes q) (B := qListLanes qs) (f := laneSurv F W S q) (g := qListSurv F W S qs)).symm



/-! ### 12-Group SIMD Layout, Metadata, and State12 Invariant (1,116 classes, 1,224 lanes) -/

def grpQList (g : ℕ) : List ℕ :=
  if g = 0 then [53, 59] else if g = 1 then [61, 67] else if g = 2 then [71, 73]
  else if g = 3 then [79, 83] else if g = 4 then [89, 97] else [101, 103]

def clsGrp (c : ℕ) : ℕ :=
  if c < 110 then 0 else if c < 236 then 1 else if c < 378 then 2 else if c < 538 then 3
  else if c < 722 then 4 else 5

def grpLen (g : ℕ) : ℕ :=
  if g = 0 then 112 else if g = 1 then 128 else if g = 2 then 144 else if g = 3 then 162
  else if g = 4 then 186 else 204

def grpShSeg (g : ℕ) : ℕ :=
  if g = 0 then 7 else if g = 1 then 7 else if g = 2 then 7 else if g = 3 then 7
  else if g = 4 then 7 else 7

def grpW (g : ℕ) : ℕ :=
  if g = 0 then 2097152 else if g = 1 then 2097152 else if g = 2 then 2097152
  else if g = 3 then 2097152 else if g = 4 then 2097152 else 2097152

def grpFirst (g : ℕ) : ℕ :=
  if g = 0 then 1589 else if g = 1 then 1589 else if g = 2 then 1589 else if g = 3 then 1589
  else if g = 4 then 1589 else 1589

def grpLast (g : ℕ) : ℕ :=
  if g = 0 then 15895 else if g = 1 then 15895 else if g = 2 then 15895 else if g = 3 then 15895
  else if g = 4 then 15895 else 15895

def clsQOff (c : ℕ) : ℕ :=
  if c < 52 then 0 else if c < 110 then 53 else if c < 170 then 0 else if c < 236 then 61
  else if c < 306 then 0 else if c < 378 then 71 else if c < 456 then 0 else if c < 538 then 79
  else if c < 626 then 0 else if c < 722 then 89 else if c < 822 then 0 else 101

def clsLaneInQ (c : ℕ) : ℕ :=
  let q := clsQ c
  let a := clsA c
  let g := gOf q
  let L := lOf q
  let bi := (bucketsOf g).idxOf (a % g)
  let b := (bucketsOf g).getD bi 0
  let k := (invStep g L * ((a - b) / g)) % L
  bi * L + k

def clsLane (c : ℕ) : ℕ := clsQOff c + clsLaneInQ c

def laneQ (g j : ℕ) : ℕ := qListQ (grpQList g) j

def laneOff (g j : ℕ) : ℕ := qListOff (grpQList g) 0 j

def ctrOf (c ki : ℕ) : ℕ :=
  let g := clsGrp c
  let L := grpLen g
  let lane := clsLane c
  let sh := clsShSeg c
  let s := ki >>> sh
  let r := ki &&& ((1 <<< sh) - 1)
  let spl := grpSpline g
  let y0 := (spl >>> (32 * (L * s + lane))) &&& 0xffffffff
  let y1 := (spl >>> (32 * (L * (s + 1) + lane))) &&& 0xffffffff
  y0 + (((y1 - y0) * r) >>> sh)

def ctrVal (c ki : ℕ) : ℕ := ctrOf c ki * 4096

/-! ### Generic SIMD Spread (16->128 and 32->128) -/

noncomputable def spreadStep (w h mk x : ℕ) : ℕ :=
  Nat.add (Nat.land x mk) (Nat.shiftLeft (Nat.land (Nat.shiftRight x w) mk) h)

noncomputable def spreadList : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (w, h, mk) :: rest, x =>
    forceNat (spreadStep w h mk x) fun x' => spreadList rest x'

noncomputable def mkSpreadList (w0 h0 : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | k + 1, d =>
    let w := Nat.shiftLeft w0 k
    let h := Nat.shiftLeft h0 k
    let mk := repK (Nat.sub (Nat.sub d 1) k) (allBits w) (Nat.mul 2 h)
    (w, h, mk) :: mkSpreadList w0 h0 k d

noncomputable def forceSpreadList {α : Sort u} : List (ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ) → α) → α
  | [], k => k []
  | (w, h, mk) :: rest, k =>
    forceNat w fun w' => forceNat h fun h' => forceNat mk fun mk' =>
      forceSpreadList rest fun r' => k ((w', h', mk') :: r')

theorem forceSpreadList_eq {α : Sort u} (l : List (ℕ × ℕ × ℕ)) (k : List (ℕ × ℕ × ℕ) → α) :
    forceSpreadList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, h, mk⟩
    simp [forceSpreadList, forceNat_eq, ih]

theorem packW_pair {w N : ℕ} {f : ℕ → ℕ} :
    packW (2 * w) N (fun k => f (2 * k) + f (2 * k + 1) * 2 ^ w) = packW w (2 * N) f := by
  unfold packW
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (2 ^ (2 * w)) ^ N = (2 ^ w) ^ (2 * N) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [Nat.add_mul, h1, Nat.mul_assoc, pow_succ, Nat.mul_comm ((2 ^ w) ^ (2 * N)) (2 ^ w), Nat.add_assoc]

theorem spreadStep_packW {d w h N : ℕ} {f : ℕ → ℕ}
    (hw0 : 0 < w) (hwh : w ≤ h) (hNd : N ≤ 2 ^ d)
    (hf : ∀ i < 2 * N, f i < 2 ^ w) :
    spreadStep w h (repK d (2 ^ w - 1) (2 * h))
      (packW (2 * h) N (fun k => f (2 * k) + f (2 * k + 1) * 2 ^ w)) =
      packW h (2 * N) f := by
  have h2w : ∀ k < N, f (2 * k) + f (2 * k + 1) * 2 ^ w < 2 ^ (2 * h) := by
    intro k hk
    have h0 := hf (2 * k) (by omega)
    have h1 := hf (2 * k + 1) (by omega)
    have hpow : 2 ^ w * 2 ^ w ≤ 2 ^ (2 * h) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    nlinarith
  have h2h0 : 0 < 2 * h := by omega
  have hlo : (packW (2 * h) N (fun k => f (2 * k) + f (2 * k + 1) * 2 ^ w) &&&
      repK d (2 ^ w - 1) (2 * h)) = packW (2 * h) N (fun k => f (2 * k)) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    have hlt_lo : ∀ k < N, f (2 * k) < 2 ^ (2 * h) := fun k hk =>
      lt_of_lt_of_le (hf (2 * k) (by omega)) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    by_cases hk : i / (2 * h) < N
    · have hgetL := packW_get (w := 2 * h) (L := N) hk h2w
      have hgetR := packW_get (w := 2 * h) (L := N) hk hlt_lo
      have htb : ∀ x, x.testBit i = ((x >>> (2 * h * (i / (2 * h)))) &&& (2 ^ (2 * h) - 1)).testBit (i % (2 * h)) := by
        intro x
        rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
        have hltm : i % (2 * h) < 2 * h := Nat.mod_lt i h2h0
        rw [Nat.div_add_mod i (2 * h)]; simp [hltm]
      rw [htb (packW (2 * h) N (fun k => f (2 * k) + f (2 * k + 1) * 2 ^ w)), hgetL,
        htb (packW (2 * h) N (fun k => f (2 * k))), hgetR]
      have hmk : (repK d (2 ^ w - 1) (2 * h)).testBit i = true ↔ i % (2 * h) < w := by
        rw [testBit_repK]
        constructor
        · rintro ⟨t, _, hle, hbit⟩
          rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hbit
          have ht : t = i / (2 * h) :=
            (Nat.div_eq_of_lt_le (Nat.mul_comm (2 * h) t ▸ hle) (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t]; omega)).symm
          subst ht; have := Nat.div_add_mod i (2 * h); omega
        · intro hmod
          refine ⟨i / (2 * h), lt_of_lt_of_le hk hNd, Nat.mul_div_le i (2 * h), ?_⟩
          rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
          have := Nat.div_add_mod i (2 * h); omega
      by_cases hmod : i % (2 * h) < w
      · rw [hmk.mpr hmod, Bool.and_true]
        rw [Nat.add_comm, Nat.mul_comm (f (2 * (i / (2 * h)) + 1)) (2 ^ w),
          Nat.testBit_two_pow_mul_add _ (hf (2 * (i / (2 * h))) (by omega))]
        simp [hmod]
      · have hmkf : (repK d (2 ^ w - 1) (2 * h)).testBit i = false := by
          cases hb : (repK d (2 ^ w - 1) (2 * h)).testBit i with
          | false => rfl
          | true => exact absurd (hmk.mp hb) hmod
        have hfalse : (f (2 * (i / (2 * h)))).testBit (i % (2 * h)) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf (2 * (i / (2 * h))) (by omega))
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        rw [hmkf, hfalse, Bool.and_false]
    · have hge : 2 * h * N ≤ i := by
        have := Nat.mul_le_mul_left (2 * h) (show N ≤ i / (2 * h) by omega)
        have := Nat.mul_div_le i (2 * h); omega
      have hfL : (packW (2 * h) N (fun k => f (2 * k) + f (2 * k + 1) * 2 ^ w)).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (packW_lt h2w) (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
      have hfR : (packW (2 * h) N (fun k => f (2 * k))).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (packW_lt hlt_lo) (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
      rw [hfL, hfR]; simp
  have hhi : ((packW (2 * h) N (fun k => f (2 * k) + f (2 * k + 1) * 2 ^ w) >>> w) &&&
      repK d (2 ^ w - 1) (2 * h)) = packW (2 * h) N (fun k => f (2 * k + 1)) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    have hlt_hi : ∀ k < N, f (2 * k + 1) < 2 ^ (2 * h) := fun k hk =>
      lt_of_lt_of_le (hf (2 * k + 1) (by omega)) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hmk : (repK d (2 ^ w - 1) (2 * h)).testBit i = true ↔
        i / (2 * h) < 2 ^ d ∧ i % (2 * h) < w := by
      rw [testBit_repK]
      constructor
      · rintro ⟨t, ht, hle, hbit⟩
        rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hbit
        have hteq : t = i / (2 * h) :=
          (Nat.div_eq_of_lt_le (Nat.mul_comm (2 * h) t ▸ hle) (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t]; omega)).symm
        subst hteq; have := Nat.div_add_mod i (2 * h); exact ⟨ht, by omega⟩
      · rintro ⟨hdiv, hmod⟩
        refine ⟨i / (2 * h), hdiv, Nat.mul_div_le i (2 * h), ?_⟩
        rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
        have := Nat.div_add_mod i (2 * h); omega
    by_cases hk : i / (2 * h) < N
    · have hgetR := packW_get (w := 2 * h) (L := N) hk hlt_hi
      have htbR : (packW (2 * h) N (fun k => f (2 * k + 1))).testBit i = (f (2 * (i / (2 * h)) + 1)).testBit (i % (2 * h)) := by
        rw [← hgetR, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
        have hltm : i % (2 * h) < 2 * h := Nat.mod_lt i h2h0
        rw [Nat.div_add_mod i (2 * h)]; simp [hltm]
      rw [htbR]
      by_cases hmod : i % (2 * h) < w
      · rw [hmk.mpr ⟨lt_of_lt_of_le hk hNd, hmod⟩, Bool.and_true]
        have hgetL := packW_get (w := 2 * h) (L := N) hk h2w
        have htbL : (packW (2 * h) N (fun k => f (2 * k) + f (2 * k + 1) * 2 ^ w)).testBit (w + i) =
            (f (2 * (i / (2 * h))) + f (2 * (i / (2 * h)) + 1) * 2 ^ w).testBit (w + i % (2 * h)) := by
          rw [← hgetL, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
          have hltm : w + i % (2 * h) < 2 * h := by omega
          have heq : 2 * h * (i / (2 * h)) + (w + i % (2 * h)) = w + i := by
            have := Nat.div_add_mod i (2 * h); omega
          rw [heq]; simp [hltm]
        rw [htbL]
        rw [Nat.add_comm, Nat.mul_comm (f (2 * (i / (2 * h)) + 1)) (2 ^ w),
          Nat.testBit_two_pow_mul_add _ (hf (2 * (i / (2 * h))) (by omega))]
        have hnotlt : ¬ (w + i % (2 * h) < w) := by omega
        simp [hnotlt]
      · have hmkf : (repK d (2 ^ w - 1) (2 * h)).testBit i = false := by
          cases hb : (repK d (2 ^ w - 1) (2 * h)).testBit i with
          | false => rfl
          | true => exact absurd (hmk.mp hb).2 hmod
        have hfalse : (f (2 * (i / (2 * h)) + 1)).testBit (i % (2 * h)) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf (2 * (i / (2 * h)) + 1) (by omega))
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        rw [hmkf, hfalse, Bool.and_false]
    · have hge : 2 * h * N ≤ i := by
        have := Nat.mul_le_mul_left (2 * h) (show N ≤ i / (2 * h) by omega)
        have := Nat.mul_div_le i (2 * h); omega
      have hfL : (packW (2 * h) N (fun k => f (2 * k) + f (2 * k + 1) * 2 ^ w)).testBit (w + i) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (packW_lt h2w) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      have hfR : (packW (2 * h) N (fun k => f (2 * k + 1))).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (packW_lt hlt_hi) (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
      rw [hfL, hfR]; simp
  unfold spreadStep
  change (packW (2 * h) N (fun k => f (2 * k) + f (2 * k + 1) * 2 ^ w) &&& repK d (2 ^ w - 1) (2 * h)) +
    (((packW (2 * h) N (fun k => f (2 * k) + f (2 * k + 1) * 2 ^ w) >>> w) &&& repK d (2 ^ w - 1) (2 * h)) <<< h) = _
  rw [hlo, hhi, Nat.shiftLeft_eq]
  rw [← packW_pair]
  unfold packW
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem packW_add_range {w a b : ℕ} {f : ℕ → ℕ} :
    packW w (a + b) f = packW w a f + packW w b (fun j => f (a + j)) * 2 ^ (w * a) := by
  unfold packW
  rw [Finset.sum_range_add, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add, pow_mul]; ring

theorem spreadList_packW_gen {w0 h0 d : ℕ} {f : ℕ → ℕ}
    (hw0 : 0 < w0) (hwh : w0 ≤ h0) (hf : ∀ i < 2 ^ d, f i < 2 ^ w0) :
    ∀ k ≤ d,
      spreadList (mkSpreadList w0 h0 k d)
        (packW (h0 * 2 ^ k) (2 ^ (d - k)) (fun m => packW w0 (2 ^ k) (fun j => f (2 ^ k * m + j)))) =
      packW h0 (2 ^ d) f := by
  intro k hk
  induction k with
  | zero =>
    simp only [mkSpreadList, spreadList, pow_zero, Nat.mul_one, Nat.sub_zero, Nat.one_mul]
    unfold packW
    refine Finset.sum_congr rfl fun m _ => by simp
  | succ k ih =>
    unfold mkSpreadList spreadList
    rw [forceNat_eq]
    have hw : Nat.shiftLeft w0 k = w0 * 2 ^ k := by
      rw [show Nat.shiftLeft w0 k = w0 <<< k from rfl, Nat.shiftLeft_eq]
    have hh : Nat.shiftLeft h0 k = h0 * 2 ^ k := by
      rw [show Nat.shiftLeft h0 k = h0 <<< k from rfl, Nat.shiftLeft_eq]
    have hmk : allBits (w0 * 2 ^ k) = 2 ^ (w0 * 2 ^ k) - 1 := by
      unfold allBits
      rw [show Nat.shiftLeft 1 (w0 * 2 ^ k) = 1 <<< (w0 * 2 ^ k) from rfl, Nat.shiftLeft_eq, Nat.one_mul]; rfl
    have hblock : ∀ m, packW w0 (2 ^ (k + 1)) (fun j => f (2 ^ (k + 1) * m + j)) =
        packW w0 (2 ^ k) (fun j => f (2 ^ k * (2 * m) + j)) +
        packW w0 (2 ^ k) (fun j => f (2 ^ k * (2 * m + 1) + j)) * 2 ^ (w0 * 2 ^ k) := by
      intro m
      rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ]; omega, packW_add_range]
      congr 1
      · unfold packW; refine Finset.sum_congr rfl fun j _ => by dsimp only; congr 2; ring
      · congr 1; unfold packW; refine Finset.sum_congr rfl fun j _ => by dsimp only; congr 2; ring
    have hlt_blk : ∀ m < 2 * 2 ^ (d - (k + 1)),
        packW w0 (2 ^ k) (fun j => f (2 ^ k * m + j)) < 2 ^ (w0 * 2 ^ k) := by
      intro m hm
      apply packW_lt; intro j hj
      apply hf
      have hpow : 2 ^ k * (2 * 2 ^ (d - (k + 1))) = 2 ^ d := by
        rw [show 2 * 2 ^ (d - (k + 1)) = 2 ^ (d - k) by
          have : d - k = (d - (k + 1)) + 1 := by omega
          rw [this, pow_succ']]
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have h1 : 2 ^ k * m + j < 2 ^ k * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      have h2 : 2 ^ k * (m + 1) ≤ 2 ^ k * (2 * 2 ^ (d - (k + 1))) := Nat.mul_le_mul_left _ (by omega)
      omega
    have h2N : 2 * 2 ^ (d - (k + 1)) = 2 ^ (d - k) := by
      have : d - k = (d - (k + 1)) + 1 := by omega
      rw [this, pow_succ']
    have hmulh : h0 * 2 ^ (k + 1) = 2 * (h0 * 2 ^ k) := by rw [pow_succ]; ring
    have hstep := spreadStep_packW (d := d - 1 - k) (w := w0 * 2 ^ k) (h := h0 * 2 ^ k)
      (N := 2 ^ (d - (k + 1))) (f := fun m => packW w0 (2 ^ k) (fun j => f (2 ^ k * m + j)))
      (by positivity) (Nat.mul_le_mul_right _ hwh)
      (le_of_eq (by congr 1; omega)) hlt_blk
    rw [hw, hh, hmk, hmulh]
    have hfun : (fun m => packW w0 (2 ^ (k + 1)) (fun j => f (2 ^ (k + 1) * m + j))) =
        (fun m => packW w0 (2 ^ k) (fun j => f (2 ^ k * (2 * m) + j)) +
          packW w0 (2 ^ k) (fun j => f (2 ^ k * (2 * m + 1) + j)) * 2 ^ (w0 * 2 ^ k)) :=
      funext hblock
    rw [hfun]
    change spreadList (mkSpreadList w0 h0 k d)
      (spreadStep (w0 * 2 ^ k) (h0 * 2 ^ k) (repK (d - 1 - k) (2 ^ (w0 * 2 ^ k) - 1) (2 * (h0 * 2 ^ k)))
        (packW (2 * (h0 * 2 ^ k)) (2 ^ (d - (k + 1))) _)) = _
    rw [hstep, h2N]
    exact ih (by omega)

theorem spreadList_packW {w0 h0 d L : ℕ} {f : ℕ → ℕ}
    (hw0 : 0 < w0) (hwh : w0 ≤ h0) (hL : L ≤ 2 ^ d)
    (hf : ∀ i < L, f i < 2 ^ w0) :
    spreadList (mkSpreadList w0 h0 d d) (packW w0 L f) = packW h0 L f := by
  let g := fun i => if i < L then f i else 0
  have hpad : ∀ w, packW w L f = packW w (2 ^ d) g := by
    intro w; unfold packW
    rw [← Finset.sum_range_add_sum_Ico _ hL]
    have h1 : ∑ i ∈ Finset.range L, f i * (2 ^ w) ^ i = ∑ i ∈ Finset.range L, g i * (2 ^ w) ^ i :=
      Finset.sum_congr rfl fun i hi => by dsimp [g]; simp [Finset.mem_range.mp hi]
    have h2 : ∑ i ∈ Finset.Ico L (2 ^ d), g i * (2 ^ w) ^ i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hge := (Finset.mem_Ico.mp hi).1
        have hnot : ¬ (i < L) := by omega
        dsimp [g]; simp [hnot]
    rw [h1, h2, Nat.add_zero]
  have hg : ∀ i < 2 ^ d, g i < 2 ^ w0 := by
    intro i _; dsimp [g]; split_ifs with h
    · exact hf i h
    · exact Nat.pow_pos (by decide : 0 < 2)
  rw [hpad w0, hpad h0]
  have hgen := spreadList_packW_gen hw0 hwh hg d le_rfl
  rw [Nat.sub_self, pow_zero] at hgen
  have h1 : packW (h0 * 2 ^ d) 1 (fun m => packW w0 (2 ^ d) (fun j => g (2 ^ d * m + j))) =
      packW w0 (2 ^ d) g := by
    unfold packW; simp
  rwa [h1] at hgen


/-! ### Exact 64+64 lane extraction and State12 invariant -/

def laneLo64 (P j : ℕ) : ℕ := (P >>> (128 * j)) &&& (2 ^ 64 - 1)
def laneD64 (P j : ℕ) : ℕ := (P >>> (128 * j + 64)) &&& (2 ^ 64 - 1)

def Holds (c S lo d : ℕ) : Prop :=
  let s := ∑ k ∈ residuePrefix (clsQ c) (3 * S) (clsA c), roughWeight k
  ((lo : ℝ) / (2 ^ 20 : ℝ)) ≤ s ∧ s ≤ (((lo + d : ℕ) : ℝ) / (2 ^ 20 : ℝ))

def GrpState (g S P : ℕ) : Prop :=
  P < 2 ^ (128 * grpLen g) ∧
  (∀ j < grpLen g, laneLo64 P j ≤ 2 ^ 25 * S ∧ laneD64 P j ≤ 2 ^ 25 * S) ∧
  (∀ c < 924, clsGrp c = g → Holds c S (laneLo64 P (clsLane c)) (laneD64 P (clsLane c)))

structure State6 where
  pA : ℕ
  pB : ℕ
  pC : ℕ
  pD : ℕ
  pE : ℕ
  pF : ℕ

def State6At (S : ℕ) (st : State6) : Prop :=
  GrpState 0 S st.pA ∧ GrpState 1 S st.pB ∧ GrpState 2 S st.pC ∧
  GrpState 3 S st.pD ∧ GrpState 4 S st.pE ∧ GrpState 5 S st.pF

theorem state6At_mk {S pA pB pC pD pE pF : ℕ}
    (hA : GrpState 0 S pA) (hB : GrpState 1 S pB) (hC : GrpState 2 S pC)
    (hD : GrpState 3 S pD) (hE : GrpState 4 S pE) (hF : GrpState 5 S pF) :
    State6At S ⟨pA, pB, pC, pD, pE, pF⟩ :=
  ⟨hA, hB, hC, hD, hE, hF⟩

def RoughAt (c i : ℕ) : Prop :=
  let s := ∑ k ∈ residuePrefix (clsQ c) (clsStep c * i) (clsA c), roughWeight k
  ((ctrVal c (i - clsFirst c) : ℝ) - (clsBand c : ℝ)) ≤ s ∧
    s ≤ ((ctrVal c (i - clsFirst c) : ℝ) + (clsBand c : ℝ))

def RoughRange (t0 t1 : ℕ) : Prop :=
  ∀ c < 924, ∀ i, clsFirst c ≤ i → i ≤ clsLast c →
    t0 * blockLen < clsW c * i → clsW c * i ≤ t1 * blockLen → RoughAt c i

def StepOK (t0 t1 : ℕ) (st1 : State6) : Prop :=
  State6At (t1 * blockLen) st1 ∧ RoughRange t0 t1

/-! ### Compact Coprime-Only Checkpoint Unpackers (96-bit full & parameterized delta) -/

noncomputable def unpack96CopRun (x mask : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, acc => (x, acc)
  | n + 1, j, acc =>
    if Nat.land mask 1 = 0 then
      forceNat (Nat.shiftRight mask 1) fun mask' =>
        unpack96CopRun x mask' n (Nat.add j 1) acc
    else
      let lo := Nat.land x 0x3ffffffffffffff
      let d  := Nat.land (Nat.shiftRight x 58) 0x3fffffffff
      let lane := Nat.add lo (Nat.shiftLeft d 64)
      forceNat (Nat.add acc (Nat.shiftLeft lane (Nat.mul 128 j))) fun acc' =>
      forceNat (Nat.shiftRight x 96) fun x' =>
      forceNat (Nat.shiftRight mask 1) fun mask' =>
        unpack96CopRun x' mask' n (Nat.add j 1) acc'

noncomputable def unpack96CopSegs (x : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | (cnt, mask) :: rest, j, acc =>
    let (x', acc') := unpack96CopRun x mask cnt j acc
    unpack96CopSegs x' rest (Nat.add j cnt) acc'

noncomputable def unpackState96Cop (a b c d e f : ℕ) : State6 :=
  ⟨unpack96CopSegs a [(53, 0x1ffffffffffffe), (59, 0x7fffffffffffffe)] 0 0,
   unpack96CopSegs b [(61, 0x1ffffffffffffffe), (67, 0x7fffffffffffffffe)] 0 0,
   unpack96CopSegs c [(71, 0x7ffffffffffffffffe), (73, 0x1fffffffffffffffffe)] 0 0,
   unpack96CopSegs d [(79, 0x7ffffffffffffffffffe), (83, 0x7fffffffffffffffffffe)] 0 0,
   unpack96CopSegs e [(89, 0x1fffffffffffffffffffffe), (97, 0x1fffffffffffffffffffffffe)] 0 0,
   unpack96CopSegs f [(101, 0x1ffffffffffffffffffffffffe), (103, 0x7ffffffffffffffffffffffffe)] 0 0⟩

noncomputable def deltaCopRun (loM loBits dM stepB x baseLane mask : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, acc => (x, acc)
  | n + 1, j, acc =>
    if Nat.land mask 1 = 0 then
      forceNat (Nat.shiftRight mask 1) fun mask' =>
        deltaCopRun loM loBits dM stepB x baseLane mask' n (Nat.add j 1) acc
    else
      let elo := Nat.land x loM
      let ed  := Nat.land (Nat.shiftRight x loBits) dM
      let lane := Nat.add baseLane (Nat.add elo (Nat.shiftLeft ed 64))
      forceNat (Nat.add acc (Nat.shiftLeft lane (Nat.mul 128 j))) fun acc' =>
      forceNat (Nat.shiftRight x stepB) fun x' =>
      forceNat (Nat.shiftRight mask 1) fun mask' =>
        deltaCopRun loM loBits dM stepB x' baseLane mask' n (Nat.add j 1) acc'

noncomputable def deltaCopSegs (loM loBits dM stepB x : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | (cnt, mask, baseLane) :: rest, j, acc =>
    let (x', acc') := deltaCopRun loM loBits dM stepB x baseLane mask cnt j acc
    deltaCopSegs loM loBits dM stepB x' rest (Nat.add j cnt) acc'

noncomputable def deltaGrpCop (loM loBits dM stepB prev x : ℕ) (segs : List (ℕ × ℕ × ℕ)) : ℕ :=
  Nat.add prev (deltaCopSegs loM loBits dM stepB x segs 0 0)

noncomputable def deltaStateCop (loBits dBits : ℕ) (st : State6)
    (b53 b59 b61 b67 b71 b73 b79 b83 b89 b97 b101 b103 : ℕ)
    (xA xB xC xD xE xF : ℕ) : State6 :=
  let loM := Nat.sub (Nat.shiftLeft 1 loBits) 1
  let dM  := Nat.sub (Nat.shiftLeft 1 dBits) 1
  let stepB := Nat.add loBits dBits
  ⟨deltaGrpCop loM loBits dM stepB st.pA xA [(53, 0x1ffffffffffffe, b53), (59, 0x7fffffffffffffe, b59)],
   deltaGrpCop loM loBits dM stepB st.pB xB [(61, 0x1ffffffffffffffe, b61), (67, 0x7fffffffffffffffe, b67)],
   deltaGrpCop loM loBits dM stepB st.pC xC [(71, 0x7ffffffffffffffffe, b71), (73, 0x1fffffffffffffffffe, b73)],
   deltaGrpCop loM loBits dM stepB st.pD xD [(79, 0x7ffffffffffffffffffe, b79), (83, 0x7fffffffffffffffffffe, b83)],
   deltaGrpCop loM loBits dM stepB st.pE xE [(89, 0x1fffffffffffffffffffffe, b89), (97, 0x1fffffffffffffffffffffffe, b97)],
   deltaGrpCop loM loBits dM stepB st.pF xF [(101, 0x1ffffffffffffffffffffffffe, b101), (103, 0x7ffffffffffffffffffffffffe, b103)]⟩

end TA31D
