import Mathlib
import Conjectures.ArxivProblems.CycleNoMixing.Mann

/-!
# No Parallel Chords Among Odd-Order Cosines

Proves `no_parallel_chords_odd`: for any odd `n ≥ 3`, `a, b, c, d : ZMod n` with
`a ≠ ±b`, `c ≠ ±d`, and `q ∈ ℚ \ {0}`, if
`2 cos(2π a/n) - 2 cos(2π b/n) = q * (2 cos(2π c/n) - 2 cos(2π d/n))`,
then `{±a, ±b} = {±c, ±d}`.

Uses Mann's Theorem (`Mann.lean`) to reduce to `n = 105`, and a fast mod-`211` certificate
separating all `C(53, 2) = 1378` projective 4-tuples over `ZMod 211`.
-/

namespace CycleNoMixing

/-! ### Fast Computable Mod-211 Certificate for `n = 105` -/

/-- Zero-recursion binary modular exponentiation `4 ^ (e % 105) % 211`. -/
def pow4Mod211 (e : ℕ) : ℕ :=
  let m := e % 105
  let r0 := if m % 2 = 1 then 4 else 1
  let r1 := if (m / 2) % 2 = 1 then (r0 * 16) % 211 else r0
  let r2 := if (m / 4) % 2 = 1 then (r1 * 45) % 211 else r1
  let r3 := if (m / 8) % 2 = 1 then (r2 * 126) % 211 else r2
  let r4 := if (m / 16) % 2 = 1 then (r3 * 51) % 211 else r3
  let r5 := if (m / 32) % 2 = 1 then (r4 * 69) % 211 else r4
  if (m / 64) % 2 = 1 then (r5 * 119) % 211 else r5

def cosMod211 (k r : ℕ) : ℕ :=
  (pow4Mod211 (k * r) + pow4Mod211 (k * (105 - r % 105))) % 211

def subMod211 (x y : ℕ) : ℕ := (x + 211 - y % 211) % 211

/-- Zero-recursion modular inverse `x ^ 209 % 211` (`209 = 1 + 16 + 64 + 128`). -/
def invMod211 (x : ℕ) : ℕ :=
  let x1 := x % 211
  let x2 := (x1 * x1) % 211
  let x4 := (x2 * x2) % 211
  let x8 := (x4 * x4) % 211
  let x16 := (x8 * x8) % 211
  let x32 := (x16 * x16) % 211
  let x64 := (x32 * x32) % 211
  let x128 := (x64 * x64) % 211
  (((((x1 * x16) % 211) * x64) % 211) * x128) % 211

/-- Projective normal form of `(cosMod211 k a - cosMod211 k b)_{k ∈ {1,2,4,8}}` mod 211. -/
def projKey211 (a b : ℕ) : ℕ :=
  let c0 := subMod211 (cosMod211 1 a) (cosMod211 1 b)
  let c1 := subMod211 (cosMod211 2 a) (cosMod211 2 b)
  let c2 := subMod211 (cosMod211 4 a) (cosMod211 4 b)
  let c3 := subMod211 (cosMod211 8 a) (cosMod211 8 b)
  let nz := if c0 ≠ 0 then c0 else if c1 ≠ 0 then c1 else if c2 ≠ 0 then c2 else c3
  if nz = 0 then 0 else
    let inv := invMod211 nz
    let d0 := (c0 * inv) % 211
    let d1 := (c1 * inv) % 211
    let d2 := (c2 * inv) % 211
    let d3 := (c3 * inv) % 211
    1 + d0 + 211 * (d1 + 211 * (d2 + 211 * d3))

/-- 6-level binary trie for `O(1)`-depth duplicate-free insertion of all 1,378 keys. -/
inductive KeyTrie : Type
  | leaf (xs : List ℕ)
  | node (l r : KeyTrie)

def KeyTrie.empty : ℕ → KeyTrie
  | 0 => .leaf []
  | d + 1 => .node (.empty d) (.empty d)

def KeyTrie.memList (k : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => (x == k) || memList k xs

def KeyTrie.mem (k bit : ℕ) : KeyTrie → Bool
  | .leaf xs => memList k xs
  | .node l r => if (k / bit) % 2 == 0 then mem k (bit * 2) l else mem k (bit * 2) r

def KeyTrie.insertUnique (k bit : ℕ) : KeyTrie → Option KeyTrie
  | .leaf xs => if memList k xs then none else some (.leaf (k :: xs))
  | .node l r =>
    if (k / bit) % 2 == 0 then
      match insertUnique k (bit * 2) l with
      | none => none
      | some l' => some (.node l' r)
    else
      match insertUnique k (bit * 2) r with
      | none => none
      | some r' => some (.node l r')

def insertRow53 (a : ℕ) : ℕ → KeyTrie → Option KeyTrie
  | 0, t => some t
  | b + 1, t =>
    if a < b + 1 then
      match KeyTrie.insertUnique (projKey211 a (b + 1)) 1 t with
      | none => none
      | some t' => insertRow53 a b t'
    else some t

def insertAll53 : ℕ → KeyTrie → Option KeyTrie
  | 0, t => some t
  | a + 1, t =>
    match insertRow53 a 52 t with
    | none => none
    | some t' => insertAll53 a t'

private lemma prime_211 : Nat.Prime 211 := by norm_num

private lemma four_pow_105_211 : (4 : ZMod 211) ^ 105 = 1 := by decide

private lemma pow4Mod211_eq_zmod_fin :
    ∀ m : Fin 105, ((pow4Mod211 m.val : ℕ) : ZMod 211) = (4 : ZMod 211) ^ m.val := by
  decide

private lemma pow4Mod211_eq_zmod (e : ℕ) :
    ((pow4Mod211 e : ℕ) : ZMod 211) = (4 : ZMod 211) ^ (e % 105) := by
  have h1 : pow4Mod211 e = pow4Mod211 (e % 105) := by
    simp only [pow4Mod211, Nat.mod_mod]
  rw [h1]
  exact pow4Mod211_eq_zmod_fin ⟨e % 105, Nat.mod_lt e (by decide)⟩

private lemma cosMod211_eq_zmod (k r : ℕ) :
    ((cosMod211 k r : ℕ) : ZMod 211) =
      (4 : ZMod 211) ^ ((k * r) % 105) + (4 : ZMod 211) ^ ((k * (105 - r % 105)) % 105) := by
  simp only [cosMod211, ZMod.natCast_mod, Nat.cast_add, pow4Mod211_eq_zmod]

private lemma subMod211_eq_zmod (x y : ℕ) :
    ((subMod211 x y : ℕ) : ZMod 211) = (x : ZMod 211) - (y : ZMod 211) := by
  have hy : y % 211 ≤ 211 := (Nat.mod_lt y (by decide)).le
  have h1 : x + 211 - y % 211 + y % 211 = x + 211 := Nat.sub_add_cancel (by omega)
  have h2 : ((x + 211 - y % 211 + y % 211 : ℕ) : ZMod 211) = ((x + 211 : ℕ) : ZMod 211) :=
    congrArg Nat.cast h1
  simp only [Nat.cast_add, ZMod.natCast_mod] at h2
  have h211 : ((211 : ℕ) : ZMod 211) = 0 := by decide
  rw [h211, add_zero] at h2
  simp only [subMod211, ZMod.natCast_mod]
  exact eq_sub_of_add_eq h2

private lemma invMod211_eq_pow (x : ℕ) :
    ((invMod211 x : ℕ) : ZMod 211) = (x : ZMod 211) ^ 209 := by
  simp only [invMod211, ZMod.natCast_mod, Nat.cast_mul]
  ring

private lemma invMod211_mul {x : ℕ} (hx : x % 211 ≠ 0) :
    ((x : ZMod 211) * ((invMod211 x : ℕ) : ZMod 211)) = 1 := by
  have : Fact (Nat.Prime 211) := ⟨prime_211⟩
  have hne : (x : ZMod 211) ≠ 0 := by
    intro h0
    apply hx
    have hval : ((x : ZMod 211)).val = x % 211 := by rw [ZMod.val_natCast]
    rw [h0, ZMod.val_zero] at hval
    exact hval.symm
  rw [invMod211_eq_pow, ← pow_succ']
  exact ZMod.pow_card_sub_one_eq_one hne

private lemma projKey211_nonzero_all :
    ∀ a : Fin 53, ∀ b : Fin 53, a.val < b.val → projKey211 a.val b.val ≠ 0 := by
  decide

private lemma insertAll53_isSome : (insertAll53 53 (KeyTrie.empty 6)).isSome = true := by
  decide

private lemma KeyTrie.mem_empty (k bit d : ℕ) : KeyTrie.mem k bit (KeyTrie.empty d) = false := by
  induction d generalizing bit with
  | zero => rfl
  | succ d ih =>
    simp only [KeyTrie.empty, KeyTrie.mem]
    split_ifs <;> exact ih (bit * 2)

private lemma KeyTrie.insertUnique_spec (k bit : ℕ) (t t' : KeyTrie)
    (h : KeyTrie.insertUnique k bit t = some t') :
    KeyTrie.mem k bit t = false ∧
      ∀ x : ℕ, KeyTrie.mem x bit t' = ((k == x) || KeyTrie.mem x bit t) := by
  induction t generalizing bit t' with
  | leaf xs =>
    simp only [KeyTrie.insertUnique] at h
    by_cases hm : KeyTrie.memList k xs = true
    · simp [hm] at h
    · have hmf : KeyTrie.memList k xs = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨by simpa [KeyTrie.mem] using hmf, fun x => ?_⟩
      simp [KeyTrie.mem, KeyTrie.memList]
  | node l r ihl ihr =>
    simp only [KeyTrie.insertUnique] at h
    split_ifs at h with hbit
    · cases h1 : KeyTrie.insertUnique k (bit * 2) l with
      | none => simp [h1] at h
      | some l' =>
        simp only [h1, Option.some.injEq] at h
        subst h
        obtain ⟨hnl, hml⟩ := ihl (bit * 2) l' h1
        refine ⟨by simp [KeyTrie.mem, hbit, hnl], fun x => ?_⟩
        simp only [KeyTrie.mem]
        split_ifs with hxbit
        · exact hml x
        · have hkx : (k == x) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; subst heq; exact hxbit hbit
          simp [hkx]
    · cases h1 : KeyTrie.insertUnique k (bit * 2) r with
      | none => simp [h1] at h
      | some r' =>
        simp only [h1, Option.some.injEq] at h
        subst h
        obtain ⟨hnr, hmr⟩ := ihr (bit * 2) r' h1
        refine ⟨by simp [KeyTrie.mem, hbit, hnr], fun x => ?_⟩
        simp only [KeyTrie.mem]
        split_ifs with hxbit
        · have hkx : (k == x) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; subst heq; exact hbit hxbit
          simp [hkx]
        · exact hmr x

private lemma insertRow53_spec (a m : ℕ) (t t' : KeyTrie)
    (h : insertRow53 a m t = some t') :
    (∀ x, KeyTrie.mem x 1 t' = true ↔
      (∃ b, a < b ∧ b ≤ m ∧ x = projKey211 a b) ∨ KeyTrie.mem x 1 t = true) ∧
    (∀ b, a < b → b ≤ m → KeyTrie.mem (projKey211 a b) 1 t = false) ∧
    (∀ b1 b2, a < b1 → b1 ≤ m → a < b2 → b2 ≤ m →
      projKey211 a b1 = projKey211 a b2 → b1 = b2) := by
  induction m generalizing t t' with
  | zero =>
    simp only [insertRow53, Option.some.injEq] at h; subst h
    refine ⟨fun x => by simp, fun b h1 h2 => by omega, fun b1 b2 h1 h2 _ _ _ => by omega⟩
  | succ m ih =>
    simp only [insertRow53] at h
    split_ifs at h with ham
    · cases h1 : KeyTrie.insertUnique (projKey211 a (m + 1)) 1 t with
      | none => simp [h1] at h
      | some tm =>
        simp only [h1] at h
        obtain ⟨hn_new, hmem_new⟩ := KeyTrie.insertUnique_spec _ 1 t tm h1
        obtain ⟨hmem_ih, hnot_ih, hinj_ih⟩ := ih tm t' h
        refine ⟨fun x => ?_, fun b hab hbm => ?_, fun b1 b2 ha1 hb1 ha2 hb2 heq => ?_⟩
        · rw [hmem_ih x, hmem_new x]
          simp only [Bool.or_eq_true, beq_iff_eq]
          constructor
          · rintro (⟨b, h1b, h2b, rfl⟩ | hEq | hmt)
            · exact Or.inl ⟨b, h1b, by omega, rfl⟩
            · exact Or.inl ⟨m + 1, ham, le_rfl, hEq.symm⟩
            · exact Or.inr hmt
          · rintro (⟨b, h1b, h2b, rfl⟩ | hmt)
            · by_cases hbm : b = m + 1
              · subst hbm; exact Or.inr (Or.inl rfl)
              · exact Or.inl ⟨b, h1b, by omega, rfl⟩
            · exact Or.inr (Or.inr hmt)
        · by_cases hbm' : b = m + 1
          · subst hbm'; exact hn_new
          · have h2 := hnot_ih b hab (by omega)
            rw [hmem_new] at h2
            simp only [Bool.or_eq_false_iff] at h2
            exact h2.2
        · by_cases h1m : b1 = m + 1 <;> by_cases h2m : b2 = m + 1
          · rw [h1m, h2m]
          · subst h1m
            have h2 := hnot_ih b2 ha2 (by omega)
            rw [hmem_new, heq, beq_self_eq_true, Bool.true_or] at h2
            cases h2
          · subst h2m
            have h1' := hnot_ih b1 ha1 (by omega)
            rw [hmem_new, ← heq, beq_self_eq_true, Bool.true_or] at h1'
            cases h1'
          · exact hinj_ih b1 b2 ha1 (by omega) ha2 (by omega) heq
    · injection h with ht'; subst ht'
      refine ⟨fun x => ?_, fun b h1 h2 => by omega, fun b1 b2 h1 h2 _ _ _ => by omega⟩
      constructor
      · intro hx; exact Or.inr hx
      · rintro (⟨b, h1, h2, _⟩ | hx)
        · omega
        · exact hx

private lemma insertAll53_spec (n : ℕ) (t t' : KeyTrie)
    (h : insertAll53 n t = some t') :
    (∀ x, KeyTrie.mem x 1 t' = true ↔
      (∃ a b, a < n ∧ a < b ∧ b ≤ 52 ∧ x = projKey211 a b) ∨ KeyTrie.mem x 1 t = true) ∧
    (∀ a b, a < n → a < b → b ≤ 52 → KeyTrie.mem (projKey211 a b) 1 t = false) ∧
    (∀ a1 b1 a2 b2, a1 < n → a1 < b1 → b1 ≤ 52 → a2 < n → a2 < b2 → b2 ≤ 52 →
      projKey211 a1 b1 = projKey211 a2 b2 → a1 = a2 ∧ b1 = b2) := by
  induction n generalizing t t' with
  | zero =>
    simp only [insertAll53, Option.some.injEq] at h; subst h
    refine ⟨fun x => by simp, fun a _ h => by omega, fun a1 _ _ _ h => by omega⟩
  | succ n ih =>
    simp only [insertAll53] at h
    cases h1 : insertRow53 n 52 t with
    | none => simp [h1] at h
    | some tm =>
      simp only [h1] at h
      obtain ⟨hmem_r, hnot_r, hinj_r⟩ := insertRow53_spec n 52 t tm h1
      obtain ⟨hmem_ih, hnot_ih, hinj_ih⟩ := ih tm t' h
      refine ⟨fun x => ?_, fun a b han hab hb52 => ?_,
        fun a1 b1 a2 b2 ha1 hab1 hb1 ha2 hab2 hb2 heq => ?_⟩
      · rw [hmem_ih x, hmem_r x]
        constructor
        · rintro (⟨a, b, ha, hab, hb, rfl⟩ | ⟨b, hnb, hb, rfl⟩ | hmt)
          · exact Or.inl ⟨a, b, by omega, hab, hb, rfl⟩
          · exact Or.inl ⟨n, b, by omega, hnb, hb, rfl⟩
          · exact Or.inr hmt
        · rintro (⟨a, b, ha, hab, hb, rfl⟩ | hmt)
          · by_cases han' : a = n
            · subst han'; exact Or.inr (Or.inl ⟨b, hab, hb, rfl⟩)
            · exact Or.inl ⟨a, b, by omega, hab, hb, rfl⟩
          · exact Or.inr (Or.inr hmt)
      · by_cases han' : a = n
        · subst han'; exact hnot_r b hab hb52
        · have h2 := hnot_ih a b (by omega) hab hb52
          cases hmem : KeyTrie.mem (projKey211 a b) 1 t
          · rfl
          · have htm : KeyTrie.mem (projKey211 a b) 1 tm = true := (hmem_r _).mpr (Or.inr hmem)
            rw [h2] at htm; cases htm
      · by_cases h1n : a1 = n <;> by_cases h2n : a2 = n
        · subst h1n; subst h2n
          exact ⟨rfl, hinj_r b1 b2 hab1 hb1 hab2 hb2 heq⟩
        · subst h1n
          have h2 := hnot_ih a2 b2 (by omega) hab2 hb2
          have htm : KeyTrie.mem (projKey211 a2 b2) 1 tm = true :=
            (hmem_r _).mpr (Or.inl ⟨b1, hab1, hb1, heq.symm⟩)
          rw [h2] at htm; cases htm
        · subst h2n
          have h1' := hnot_ih a1 b1 (by omega) hab1 hb1
          have htm : KeyTrie.mem (projKey211 a1 b1) 1 tm = true :=
            (hmem_r _).mpr (Or.inl ⟨b2, hab2, hb2, heq⟩)
          rw [h1'] at htm; cases htm
        · exact hinj_ih a1 b1 a2 b2 (by omega) hab1 hb1 (by omega) hab2 hb2 heq

private lemma projKey211_inj :
    ∀ a b c d : Fin 53, a.val < b.val → c.val < d.val →
      projKey211 a.val b.val = projKey211 c.val d.val → a = c ∧ b = d := by
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp insertAll53_isSome
  have hinj := (insertAll53_spec 53 (KeyTrie.empty 6) t' ht').2.2
  intro a b c d hab hcd hkeq
  obtain ⟨h1, h2⟩ := hinj a.val b.val c.val d.val a.isLt hab (by omega) c.isLt hcd (by omega) hkeq
  exact ⟨Fin.ext h1, Fin.ext h2⟩

private lemma projKey211_eq_of_smul {a b c d : ℕ} {t : ZMod 211} (ht : t ≠ 0)
    (h0 : ((subMod211 (cosMod211 1 a) (cosMod211 1 b) : ℕ) : ZMod 211) =
        t * ((subMod211 (cosMod211 1 c) (cosMod211 1 d) : ℕ) : ZMod 211))
    (h1 : ((subMod211 (cosMod211 2 a) (cosMod211 2 b) : ℕ) : ZMod 211) =
        t * ((subMod211 (cosMod211 2 c) (cosMod211 2 d) : ℕ) : ZMod 211))
    (h2 : ((subMod211 (cosMod211 4 a) (cosMod211 4 b) : ℕ) : ZMod 211) =
        t * ((subMod211 (cosMod211 4 c) (cosMod211 4 d) : ℕ) : ZMod 211))
    (h3 : ((subMod211 (cosMod211 8 a) (cosMod211 8 b) : ℕ) : ZMod 211) =
        t * ((subMod211 (cosMod211 8 c) (cosMod211 8 d) : ℕ) : ZMod 211)) :
    projKey211 a b = projKey211 c d := by
  have : Fact (Nat.Prime 211) := ⟨prime_211⟩
  set a0 := subMod211 (cosMod211 1 a) (cosMod211 1 b)
  set a1 := subMod211 (cosMod211 2 a) (cosMod211 2 b)
  set a2 := subMod211 (cosMod211 4 a) (cosMod211 4 b)
  set a3 := subMod211 (cosMod211 8 a) (cosMod211 8 b)
  set b0 := subMod211 (cosMod211 1 c) (cosMod211 1 d)
  set b1 := subMod211 (cosMod211 2 c) (cosMod211 2 d)
  set b2 := subMod211 (cosMod211 4 c) (cosMod211 4 d)
  set b3 := subMod211 (cosMod211 8 c) (cosMod211 8 d)
  have hlt : ∀ x y : ℕ, subMod211 x y < 211 := fun x y => Nat.mod_lt _ (by decide)
  have hzero_iff : ∀ u v : ℕ, u < 211 → v < 211 →
      (u : ZMod 211) = t * (v : ZMod 211) → (u = 0 ↔ v = 0) := by
    intro u v hu hv huv
    have hzu : (u : ZMod 211) = 0 ↔ u = 0 := by
      rw [← ZMod.val_eq_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hu]
    have hzv : (v : ZMod 211) = 0 ↔ v = 0 := by
      rw [← ZMod.val_eq_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hv]
    rw [← hzu, ← hzv, huv, mul_eq_zero]
    simp [ht]
  have hz0 := hzero_iff a0 b0 (hlt _ _) (hlt _ _) h0
  have hz1 := hzero_iff a1 b1 (hlt _ _) (hlt _ _) h1
  have hz2 := hzero_iff a2 b2 (hlt _ _) (hlt _ _) h2
  have hz3 := hzero_iff a3 b3 (hlt _ _) (hlt _ _) h3
  let nza := if a0 ≠ 0 then a0 else if a1 ≠ 0 then a1 else if a2 ≠ 0 then a2 else a3
  let nzb := if b0 ≠ 0 then b0 else if b1 ≠ 0 then b1 else if b2 ≠ 0 then b2 else b3
  have hnza_lt : nza < 211 := by dsimp only [nza]; split_ifs <;> exact hlt _ _
  have hnzb_lt : nzb < 211 := by dsimp only [nzb]; split_ifs <;> exact hlt _ _
  have hnz_eq : (nza : ZMod 211) = t * (nzb : ZMod 211) := by
    dsimp only [nza, nzb]
    by_cases c0 : a0 = 0
    · have cb0 : b0 = 0 := hz0.mp c0
      simp only [c0, cb0, ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases c1 : a1 = 0
      · have cb1 : b1 = 0 := hz1.mp c1
        simp only [c1, cb1, not_true_eq_false, ↓reduceIte]
        by_cases c2 : a2 = 0
        · have cb2 : b2 = 0 := hz2.mp c2
          simp only [c2, cb2, not_true_eq_false, ↓reduceIte]
          exact h3
        · have cb2 : b2 ≠ 0 := mt hz2.mpr c2
          simp only [c2, cb2, not_false_eq_true, ↓reduceIte]
          exact h2
      · have cb1 : b1 ≠ 0 := mt hz1.mpr c1
        simp only [c1, cb1, not_false_eq_true, ↓reduceIte]
        exact h1
    · have cb0 : b0 ≠ 0 := mt hz0.mpr c0
      simp only [c0, cb0, ne_eq, not_false_eq_true, ↓reduceIte]
      exact h0
  have hnz0 : nza = 0 ↔ nzb = 0 := hzero_iff nza nzb hnza_lt hnzb_lt hnz_eq
  show (if nza = 0 then 0 else _) = (if nzb = 0 then 0 else _)
  by_cases h0' : nza = 0
  · have h0b : nzb = 0 := hnz0.mp h0'
    simp only [h0', h0b, ↓reduceIte]
  · have h0b : nzb ≠ 0 := mt hnz0.mpr h0'
    simp only [h0', h0b, ↓reduceIte]
    have hnza_mod : nza % 211 ≠ 0 := by rwa [Nat.mod_eq_of_lt hnza_lt]
    have hnzb_mod : nzb % 211 ≠ 0 := by rwa [Nat.mod_eq_of_lt hnzb_lt]
    have hratio : ∀ u v : ℕ, (u : ZMod 211) = t * (v : ZMod 211) →
        (u * invMod211 nza) % 211 = (v * invMod211 nzb) % 211 := by
      intro u v huv
      have hcast : (((u * invMod211 nza) % 211 : ℕ) : ZMod 211) =
          (((v * invMod211 nzb) % 211 : ℕ) : ZMod 211) := by
        rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul]
        have ha_inv := invMod211_mul hnza_mod
        have hb_inv := invMod211_mul hnzb_mod
        have hnzb_ne : (nzb : ZMod 211) ≠ 0 := by
          intro h; apply h0b
          have hv : (nzb : ZMod 211).val = nzb % 211 := by rw [ZMod.val_natCast]
          rw [h, ZMod.val_zero, Nat.mod_eq_of_lt hnzb_lt] at hv; exact hv.symm
        have hnza_ne : (nza : ZMod 211) ≠ 0 := by rw [hnz_eq]; exact mul_ne_zero ht hnzb_ne
        apply mul_left_cancel₀ hnza_ne
        calc (nza : ZMod 211) * ((u : ZMod 211) * (invMod211 nza : ZMod 211))
            = (u : ZMod 211) * ((nza : ZMod 211) * (invMod211 nza : ZMod 211)) := by ring
          _ = (u : ZMod 211) := by rw [ha_inv, mul_one]
          _ = t * (v : ZMod 211) := huv
          _ = t * ((v : ZMod 211) * ((nzb : ZMod 211) * (invMod211 nzb : ZMod 211))) := by
                rw [hb_inv, mul_one]
          _ = (t * (nzb : ZMod 211)) * ((v : ZMod 211) * (invMod211 nzb : ZMod 211)) := by ring
          _ = (nza : ZMod 211) * ((v : ZMod 211) * (invMod211 nzb : ZMod 211)) := by rw [hnz_eq]
      have hl := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))] at hl
      exact hl
    rw [hratio a0 b0 h0, hratio a1 b1 h1, hratio a2 b2 h2, hratio a3 b3 h3]

end CycleNoMixing

noncomputable section

namespace CycleNoMixing

open scoped BigOperators
open Polynomial

/-- Primitive 105th root in `ZMod 211`. -/
private lemma isPrimitiveRoot_four_pow_211 :
    ∀ k ∈ ({1, 2, 4, 8} : Finset ℕ), IsPrimitiveRoot ((4 : ZMod 211) ^ k) 105 := by
  have h4 : IsPrimitiveRoot (4 : ZMod 211) 105 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl => ?_⟩
    -- Check `l % 105 = 0` directly: `4 ^ (l % 105) = 1`, and for all `0 < r < 105`, `4^r ≠ 1` in `ZMod 211`!
    have h4_105 : (4 : ZMod 211) ^ 105 = 1 := by decide
    have hrem : (4 : ZMod 211) ^ (l % 105) = 1 := by
      have hdiv := Nat.div_add_mod l 105
      have h1 : (4 : ZMod 211) ^ l = ((4 : ZMod 211) ^ 105) ^ (l / 105) * (4 : ZMod 211) ^ (l % 105) := by
        rw [← pow_mul, ← pow_add, hdiv]
      rw [h4_105, one_pow, one_mul] at h1
      exact h1.symm.trans hl
    have hno_small : ∀ r : Fin 105, r.val ≠ 0 → (4 : ZMod 211) ^ r.val ≠ 1 := by decide
    have hmod0 : l % 105 = 0 := by
      by_contra hne
      exact hno_small ⟨l % 105, Nat.mod_lt l (by decide)⟩ hne hrem
    exact Nat.dvd_of_mod_eq_zero hmod0
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · simpa using h4
  · exact h4.pow_of_coprime 2 (by decide)
  · exact h4.pow_of_coprime 4 (by decide)
  · exact h4.pow_of_coprime 8 (by decide)

/-- No parallel chords among `{2 cos(2π r / 105) : 0 ≤ r ≤ 52}` over `ℚ`. -/
lemma no_parallel_chords_105 {a b c d : Fin 53} (hab : a.val < b.val) (hcd : c.val < d.val)
    {q : ℚ} (_hq : q ≠ 0) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / 105)
    let x := fun r : ℕ => ζ ^ r + ζ ^ (105 - r)
    x a.val - x b.val = (q : ℂ) * (x c.val - x d.val) → a = c ∧ b = d := by
  intro ζ x heq
  let u : ℤ := q.num
  let v : ℤ := (q.den : ℤ)
  have hv_ne : (v : ℂ) ≠ 0 := by
    simp only [v, Int.cast_natCast]; exact Nat.cast_ne_zero.mpr q.den_nz
  have hcop : IsCoprime u v := Int.isCoprime_iff_nat_coprime.mpr q.reduced
  have hclear : (v : ℂ) * (x a.val - x b.val) = (u : ℂ) * (x c.val - x d.val) := by
    have hq_eq : (q : ℂ) = (u : ℂ) / (v : ℂ) := by
      have h1 : (q : ℚ) = (u : ℚ) / (v : ℚ) := by
        simp only [u, v, Int.cast_natCast]; exact (Rat.num_div_den q).symm
      have h2 := congrArg (Rat.cast (K := ℂ)) h1
      simpa using h2
    rw [hq_eq] at heq
    field_simp [hv_ne] at heq
    linear_combination heq
  let P : Polynomial ℤ :=
    Polynomial.C v * ((Polynomial.X ^ a.val + Polynomial.X ^ (105 - a.val)) -
      (Polynomial.X ^ b.val + Polynomial.X ^ (105 - b.val))) -
    Polynomial.C u * ((Polynomial.X ^ c.val + Polynomial.X ^ (105 - c.val)) -
      (Polynomial.X ^ d.val + Polynomial.X ^ (105 - d.val)))
  have hP_eval : Polynomial.aeval ζ P = 0 := by
    simp only [P, map_sub, map_mul, map_add, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    simp only [eq_intCast]
    exact sub_eq_zero.mpr hclear
  have hprim : IsPrimitiveRoot ζ 105 := Complex.isPrimitiveRoot_exp 105 (by decide)
  have hdvd_rat : Polynomial.cyclotomic 105 ℚ ∣ P.map (algebraMap ℤ ℚ) := by
    have hirr : Irreducible (Polynomial.cyclotomic 105 ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by decide)
    rw [hprim.minpoly_eq_cyclotomic_of_irreducible hirr]
    refine minpoly.dvd ℚ ζ ?_
    rw [Polynomial.aeval_map_algebraMap]
    exact hP_eval
  have hdvd_int : Polynomial.cyclotomic 105 ℤ ∣ P := by
    have hprim_cyc : (Polynomial.cyclotomic 105 ℤ).IsPrimitive :=
      (Polynomial.cyclotomic.monic 105 ℤ).isPrimitive
    have hmap : (Polynomial.cyclotomic 105 ℤ).map (algebraMap ℤ ℚ) = Polynomial.cyclotomic 105 ℚ :=
      Polynomial.map_cyclotomic 105 (algebraMap ℤ ℚ)
    exact (hprim_cyc.dvd_iff_fraction_map_dvd_fraction_map ℚ).mpr (by rwa [hmap])
  have : Fact (Nat.Prime 211) := ⟨prime_211⟩
  have hmod211 : ∀ k ∈ ({1, 2, 4, 8} : Finset ℕ),
      (v : ZMod 211) * ((subMod211 (cosMod211 k a.val) (cosMod211 k b.val) : ℕ) : ZMod 211) =
      (u : ZMod 211) * ((subMod211 (cosMod211 k c.val) (cosMod211 k d.val) : ℕ) : ZMod 211) := by
    intro k hk
    have hprim_k := isPrimitiveRoot_four_pow_211 k hk
    have hcyc0 : Polynomial.eval ((4 : ZMod 211) ^ k) (Polynomial.cyclotomic 105 (ZMod 211)) = 0 :=
      hprim_k.isRoot_cyclotomic (by decide)
    have hP0 : Polynomial.eval ((4 : ZMod 211) ^ k) (P.map (Int.castRingHom (ZMod 211))) = 0 := by
      rcases hdvd_int with ⟨Q, hQ⟩
      rw [hQ, Polynomial.map_mul, Polynomial.map_cyclotomic, Polynomial.eval_mul, hcyc0, zero_mul]
    have h4pow : ∀ r : ℕ, r < 53 →
        ((cosMod211 k r : ℕ) : ZMod 211) =
          ((4 : ZMod 211) ^ k) ^ r + ((4 : ZMod 211) ^ k) ^ (105 - r) := by
      intro r hr
      rw [cosMod211_eq_zmod, Nat.mod_eq_of_lt (by omega : r < 105)]
      have hpow_mod : ∀ e : ℕ, (4 : ZMod 211) ^ (e % 105) = (4 : ZMod 211) ^ e := by
        intro e
        conv_rhs => rw [← Nat.div_add_mod e 105, pow_add, pow_mul, four_pow_105_211, one_pow, one_mul]
      rw [hpow_mod, hpow_mod, ← pow_mul, ← pow_mul]
    rw [subMod211_eq_zmod, subMod211_eq_zmod, h4pow a.val a.isLt, h4pow b.val b.isLt,
      h4pow c.val c.isLt, h4pow d.val d.isLt]
    simp only [P, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at hP0
    simp only [eq_intCast] at hP0
    exact sub_eq_zero.mp hP0
  have huv_not_both : ¬ ((u : ZMod 211) = 0 ∧ (v : ZMod 211) = 0) := by
    rintro ⟨hu0, hv0⟩
    rcases hcop with ⟨s, t, hst⟩
    have h1 := congrArg (Int.castRingHom (ZMod 211)) hst
    simp only [map_add, map_mul, eq_intCast, map_one, hu0, hv0, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  have hv211 : (v : ZMod 211) ≠ 0 := by
    intro hv0
    have hu_ne : (u : ZMod 211) ≠ 0 := fun hu0 => huv_not_both ⟨hu0, hv0⟩
    have hzero : ∀ k ∈ ({1, 2, 4, 8} : Finset ℕ),
        subMod211 (cosMod211 k c.val) (cosMod211 k d.val) = 0 := by
      intro k hk
      have hk0 := hmod211 k hk
      rw [hv0, zero_mul] at hk0
      have hzk : ((subMod211 (cosMod211 k c.val) (cosMod211 k d.val) : ℕ) : ZMod 211) = 0 :=
        (mul_eq_zero.mp hk0.symm).resolve_left hu_ne
      have hlt_s : subMod211 (cosMod211 k c.val) (cosMod211 k d.val) < 211 := Nat.mod_lt _ (by decide)
      have hval := congrArg ZMod.val hzk
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hlt_s] at hval
      exact hval
    have hkey0 : projKey211 c.val d.val = 0 := by
      simp only [projKey211, hzero 1 (by decide), hzero 2 (by decide), hzero 4 (by decide),
        hzero 8 (by decide), ne_eq, not_true_eq_false, ↓reduceIte]
    exact projKey211_nonzero_all c d hcd hkey0
  have hu211 : (u : ZMod 211) ≠ 0 := by
    intro hu0
    have hzero : ∀ k ∈ ({1, 2, 4, 8} : Finset ℕ),
        subMod211 (cosMod211 k a.val) (cosMod211 k b.val) = 0 := by
      intro k hk
      have hk0 := hmod211 k hk
      rw [hu0, zero_mul] at hk0
      have hzk : ((subMod211 (cosMod211 k a.val) (cosMod211 k b.val) : ℕ) : ZMod 211) = 0 :=
        (mul_eq_zero.mp hk0).resolve_left hv211
      have hlt_s : subMod211 (cosMod211 k a.val) (cosMod211 k b.val) < 211 := Nat.mod_lt _ (by decide)
      have hval := congrArg ZMod.val hzk
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hlt_s] at hval
      exact hval
    have hkey0 : projKey211 a.val b.val = 0 := by
      simp only [projKey211, hzero 1 (by decide), hzero 2 (by decide), hzero 4 (by decide),
        hzero 8 (by decide), ne_eq, not_true_eq_false, ↓reduceIte]
    exact projKey211_nonzero_all a b hab hkey0
  let t : ZMod 211 := (u : ZMod 211) / (v : ZMod 211)
  have ht : t ≠ 0 := div_ne_zero hu211 hv211
  have hsmul : ∀ k ∈ ({1, 2, 4, 8} : Finset ℕ),
      ((subMod211 (cosMod211 k a.val) (cosMod211 k b.val) : ℕ) : ZMod 211) =
      t * ((subMod211 (cosMod211 k c.val) (cosMod211 k d.val) : ℕ) : ZMod 211) := by
    intro k hk
    have hk0 := hmod211 k hk
    dsimp only [t]
    apply mul_left_cancel₀ hv211
    calc (v : ZMod 211) * _ = (u : ZMod 211) * _ := hk0
      _ = (v : ZMod 211) * ((u : ZMod 211) / (v : ZMod 211) * _) := by field_simp [hv211]
  have hkeq := projKey211_eq_of_smul ht (hsmul 1 (by decide)) (hsmul 2 (by decide))
    (hsmul 4 (by decide)) (hsmul 8 (by decide))
  exact projKey211_inj a b c d hab hcd hkeq

/-- Helper: if `z ^ n = 1` with `n` odd and `z ^ 2 = 1`, then `z = 1`. -/
private lemma eq_one_of_sq_eq_one_of_odd {z : ℂ} {n : ℕ} (hnodd : Odd n) (hzn : z ^ n = 1)
    (hz2 : z ^ 2 = 1) : z = 1 := by
  have hzne : z ≠ 0 := fun h => by rw [h, zero_pow (by decide : 2 ≠ 0)] at hz2; exact zero_ne_one hz2
  have hcop : Nat.Coprime 2 n := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
    (by rcases hnodd with ⟨k, rfl⟩; omega)
  have hbez : (1 : ℤ) = 2 * Nat.gcdA 2 n + n * Nat.gcdB 2 n := by
    have := Nat.gcd_eq_gcd_ab 2 n; rwa [hcop.gcd_eq_one, Nat.cast_one] at this
  calc z = z ^ (1 : ℤ) := (zpow_one z).symm
    _ = z ^ (2 * Nat.gcdA 2 n + n * Nat.gcdB 2 n) := by rw [← hbez]
    _ = (z ^ (2 : ℤ)) ^ Nat.gcdA 2 n * (z ^ (n : ℤ)) ^ Nat.gcdB 2 n := by
          rw [zpow_add₀ hzne, zpow_mul, zpow_mul]
    _ = 1 := by
      have h2' : z ^ (2 : ℤ) = 1 := by rw [← zpow_natCast] at hz2; exact hz2
      have hn' : z ^ (n : ℤ) = 1 := by rw [← zpow_natCast] at hzn; exact hzn
      rw [h2', hn', one_zpow, one_zpow, mul_one]

/-- Helper for the `(3, 5)` case: if 8 distinct complex numbers `(x1..x8)` are paired as inverses
with `cf` taking values `1, 1, -1, -1, -q0, -q0, q0, q0` (`q0 ≠ 0`), then every fiber of `cf`
has cardinality `≤ 4`! -/
private lemma fiber_card_le_four_of_eight (x1 x2 x3 x4 x5 x6 x7 x8 : ℂ) (q0 : ℚ) (_hq0 : q0 ≠ 0)
    (_hnodup : ([x1, x2, x3, x4, x5, x6, x7, x8] : List ℂ).Nodup)
    (cf : ℂ → ℚ)
    (h1 : cf x1 = 1) (h2 : cf x2 = 1) (h3 : cf x3 = -1) (h4 : cf x4 = -1)
    (h5 : cf x5 = -q0) (h6 : cf x6 = -q0) (h7 : cf x7 = q0) (h8 : cf x8 = q0) (v : ℚ) :
    (({x1, x2, x3, x4, x5, x6, x7, x8} : Finset ℂ).filter (fun z => cf z = v)).card ≤ 4 := by
  let S : Finset ℂ := {x1, x2, x3, x4, x5, x6, x7, x8}
  have hS_eq : S = ({x1, x2} : Finset ℂ) ∪ {x3, x4} ∪ {x5, x6} ∪ {x7, x8} := by
    ext z; simp [S]; tauto
  have hcard_f : ∀ u1 u2 : ℂ, cf u1 = cf u2 →
      (({u1, u2} : Finset ℂ).filter (fun z => cf z = v)).card ≤ if cf u1 = v then 2 else 0 := by
    intro u1 u2 heq
    split_ifs with hv
    · exact le_trans (Finset.card_filter_le _ _) Finset.card_le_two
    · have hempty : ({u1, u2} : Finset ℂ).filter (fun z => cf z = v) = ∅ := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) h
        · exact hv h
        · exact hv (heq.trans h)
      simp [hempty]
  have hf_union : ∀ A B : Finset ℂ,
      ((A ∪ B).filter (fun z => cf z = v)).card ≤
        (A.filter (fun z => cf z = v)).card + (B.filter (fun z => cf z = v)).card := fun A B => by
    rw [Finset.filter_union]; exact Finset.card_union_le _ _
  have hle : (S.filter (fun z => cf z = v)).card ≤
      (if (1 : ℚ) = v then 2 else 0) + (if (-1 : ℚ) = v then 2 else 0) +
      (if (-q0 : ℚ) = v then 2 else 0) + (if (q0 : ℚ) = v then 2 else 0) := by
    rw [hS_eq]
    have c1 := hcard_f x1 x2 (by rw [h1, h2])
    have c2 := hcard_f x3 x4 (by rw [h3, h4])
    have c3 := hcard_f x5 x6 (by rw [h5, h6])
    have c4 := hcard_f x7 x8 (by rw [h7, h8])
    rw [h1] at c1; rw [h3] at c2; rw [h5] at c3; rw [h7] at c4
    have u1 := hf_union (({x1, x2} : Finset ℂ) ∪ {x3, x4} ∪ {x5, x6}) {x7, x8}
    have u2 := hf_union (({x1, x2} : Finset ℂ) ∪ {x3, x4}) {x5, x6}
    have u3 := hf_union ({x1, x2} : Finset ℂ) {x3, x4}
    omega
  have h1m1 : (1 : ℚ) ≠ -1 := by norm_num
  change (S.filter (fun z => cf z = v)).card ≤ 4
  split_ifs at hle <;> first
    | omega
    | (exfalso; exact h1m1 (by linarith))

/-- Evaluate `cf` on each of 8 pairwise distinct elements in `O(1)` heartbeats. -/
private lemma eval_cf_eight (x1 x2 x3 x4 x5 x6 x7 x8 : ℂ) (q0 : ℚ)
    (hnodup : ([x1, x2, x3, x4, x5, x6, x7, x8] : List ℂ).Nodup) :
    let cf : ℂ → ℚ := fun z =>
      (if z = x1 then 1 else 0) + (if z = x2 then 1 else 0) -
      (if z = x3 then 1 else 0) - (if z = x4 then 1 else 0) -
      q0 * (if z = x5 then 1 else 0) - q0 * (if z = x6 then 1 else 0) +
      q0 * (if z = x7 then 1 else 0) + q0 * (if z = x8 then 1 else 0)
    cf x1 = 1 ∧ cf x2 = 1 ∧ cf x3 = -1 ∧ cf x4 = -1 ∧
    cf x5 = -q0 ∧ cf x6 = -q0 ∧ cf x7 = q0 ∧ cf x8 = q0 := by
  intro cf
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnodup
  rcases hnodup with ⟨⟨h12, h13, h14, h15, h16, h17, h18⟩,
    ⟨h23, h24, h25, h26, h27, h28⟩, ⟨h34, h35, h36, h37, h38⟩,
    ⟨h45, h46, h47, h48⟩, ⟨h56, h57, h58⟩, ⟨h67, h68⟩, h78, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [cf, ite_true, h12, h13, h14, h15, h16, h17, h18, ite_false]; ring
  · simp only [cf, ite_true, h12.symm, h23, h24, h25, h26, h27, h28, ite_false]; ring
  · simp only [cf, ite_true, h13.symm, h23.symm, h34, h35, h36, h37, h38, ite_false]; ring
  · simp only [cf, ite_true, h14.symm, h24.symm, h34.symm, h45, h46, h47, h48, ite_false]; ring
  · simp only [cf, ite_true, h15.symm, h25.symm, h35.symm, h45.symm, h56, h57, h58, ite_false]; ring
  · simp only [cf, ite_true, h16.symm, h26.symm, h36.symm, h46.symm, h56.symm, h67, h68, ite_false]; ring
  · simp only [cf, ite_true, h17.symm, h27.symm, h37.symm, h47.symm, h57.symm, h67.symm, h78, ite_false]; ring
  · simp only [cf, ite_true, h18.symm, h28.symm, h38.symm, h48.symm, h58.symm, h68.symm, h78.symm, ite_false]; ring

/-- A fixed-point-free involution on a finite set forces its cardinality to be even. -/
private lemma even_card_of_involution {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hf_mem : ∀ x ∈ S, f x ∈ S) (hf_inv : ∀ x ∈ S, f (f x) = x)
    (hf_ne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hfx : f x ∈ S := hf_mem x hx
      have hne_fx : f x ≠ x := hf_ne x hx
      let T : Finset α := (S.erase x).erase (f x)
      have hT_ssub : T ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        · intro heq; have : x ∈ T := heq ▸ hx
          exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase this)).1 rfl
      have hT_even : Even T.card := by
        refine ih T hT_ssub ?_ ?_ ?_
        · intro y hy
          have hy' := Finset.mem_erase.mp hy
          have hy'' := Finset.mem_erase.mp hy'.2
          refine Finset.mem_erase.mpr ⟨fun h => hy''.1 ?_, Finset.mem_erase.mpr ⟨fun h => hy'.1 ?_, hf_mem y hy''.2⟩⟩
          · have := congrArg f h; rw [hf_inv y hy''.2, hf_inv x hx] at this; exact this
          · have := congrArg f h; rw [hf_inv y hy''.2] at this; exact this
        · intro y hy; exact hf_inv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        · intro y hy; exact hf_ne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have hcard : S.card = T.card + 2 := by
        have hfx' : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne_fx, hfx⟩
        have h1 := Finset.card_erase_add_one hfx'
        have h2 := Finset.card_erase_add_one hx
        dsimp only [T]; omega
      rw [hcard]; rcases hT_even with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] (L : List (Finset α)) (z : α) :
    z ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ A ∈ L, z ∈ A := by
  induction L with
  | nil => simp
  | cons A As ih => simp [ih]

/-- Helper isolating the Mann partition step for an 8-term odd-order chord relation so
each declaration stays far below default heartbeats. -/
private lemma chord_rel_isMinimalVanishing {n : ℕ} (hn_pos : 0 < n) (hnodd : Odd n)
    (x1 x2 x3 x4 x5 x6 x7 x8 : ℂ) (q0 : ℚ) (hq0 : q0 ≠ 0)
    (hx12 : x2 = x1⁻¹) (hx34 : x4 = x3⁻¹) (hx56 : x6 = x5⁻¹) (hx78 : x8 = x7⁻¹)
    (cf : ℂ → ℚ)
    (hcf_def : cf = fun z =>
      (if z = x1 then 1 else 0) + (if z = x2 then 1 else 0) -
      (if z = x3 then 1 else 0) - (if z = x4 then 1 else 0) -
      q0 * (if z = x5 then 1 else 0) - q0 * (if z = x6 then 1 else 0) +
      q0 * (if z = x7 then 1 else 0) + q0 * (if z = x8 then 1 else 0))
    (hcf_inv : ∀ z : ℂ, cf z⁻¹ = cf z)
    (hS_nz : ∀ z ∈ ({x1, x2, x3, x4, x5, x6, x7, x8} : Finset ℂ), cf z ≠ 0)
    (hS_sum : ∑ z ∈ ({x1, x2, x3, x4, x5, x6, x7, x8} : Finset ℂ), (cf z : ℂ) * z = 0)
    (hS_pow : ∀ z ∈ ({x1, x2, x3, x4, x5, x6, x7, x8} : Finset ℂ), z ^ n = 1) :
    IsMinimalVanishing ({x1, x2, x3, x4, x5, x6, x7, x8} : Finset ℂ) cf := by
  classical
  let U : Finset ℂ := {x1, x2, x3, x4, x5, x6, x7, x8}
  have hS_roots : ∀ z ∈ U, IsRootOfUnity z := fun z hz => ⟨n, hn_pos, hS_pow z hz⟩
  have hS_card_le8 : U.card ≤ 8 := by
    dsimp only [U]
    iterate 7 refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    simp
  obtain ⟨P, hPm, hPd, hPu⟩ := partition_minimal_vanishing U cf hS_roots hS_nz hS_sum
  have hP_sum_card : (P.map Finset.card).sum = U.card := by
    have hbi : P.foldr (· ∪ ·) ∅ = U := by
      ext z; rw [mem_foldr_union_iff, ← hPu]
    rw [← hbi]
    clear hbi hPu hPm
    induction P with
    | nil => simp
    | cons A As ih =>
      rw [List.pairwise_cons] at hPd
      have hdisj : Disjoint A (As.foldr (· ∪ ·) ∅) := by
        rw [Finset.disjoint_left]
        intro z hzA hzU
        obtain ⟨B, hB, hzB⟩ := (mem_foldr_union_iff As z).mp hzU
        exact Finset.disjoint_left.mp (hPd.1 B hB) hzA hzB
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, Finset.card_union_of_disjoint hdisj]
      rw [ih hPd.2]
  have hP_card35 : ∀ A ∈ P, A.card = 3 ∨ 5 ≤ A.card := fun A hA =>
    minimal_odd_card_cases (hPm A hA) hnodd (fun z hz => hS_pow z ((hPu z).mpr ⟨A, hA, hz⟩))
  have hP_len1 : P.length = 1 := by
    have hSne : U.Nonempty := ⟨x1, by simp [U]⟩
    have hPne : P ≠ [] := by
      intro hnil; obtain ⟨z, hz⟩ := hSne; have := (hPu z).mp hz; simp [hnil] at this
    by_contra hne1
    have hge2 : 2 ≤ P.length := by
      cases P with
      | nil => exact absurd rfl hPne
      | cons A As =>
        cases As with
        | nil => exact absurd rfl hne1
        | cons B Bs => simp
    rcases P with _ | ⟨A, _ | ⟨B, Cs⟩⟩
    · simp at hge2
    · simp at hge2
    · have hCs : Cs = [] := by
        cases Cs with
        | nil => rfl
        | cons C Ds =>
          have hA := hP_card35 A (by simp); have hB := hP_card35 B (by simp); have hC := hP_card35 C (by simp)
          simp only [List.map_cons, List.sum_cons] at hP_sum_card; omega
      subst hCs
      have hA35 := hP_card35 A (by simp)
      have hB35 := hP_card35 B (by simp)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hP_sum_card
      have hS_inv : ∀ z ∈ U, z⁻¹ ∈ U := fun z hz => by
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl hx12.symm)
        · exact Or.inl (by rw [hx12, inv_inv])
        · exact Or.inr (Or.inr (Or.inr (Or.inl hx34.symm)))
        · exact Or.inr (Or.inr (Or.inl (by rw [hx34, inv_inv])))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx56.symm)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hx56, inv_inv])))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx78.symm))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hx78, inv_inv])))))))
      have h1_not_S : (1 : ℂ) ∉ U := by
        intro h1S
        have hno_fix : ∀ z ∈ U.erase 1, z⁻¹ ≠ z := by
          intro z hz hinv
          have hzS : z ∈ U := Finset.mem_of_mem_erase hz
          have hzne := isRootOfUnity_ne_zero (hS_roots z hzS)
          have hz2 : z ^ 2 = 1 := by rw [sq, ← mul_inv_cancel₀ hzne, hinv]
          exact Finset.ne_of_mem_erase hz (eq_one_of_sq_eq_one_of_odd hnodd (hS_pow z hzS) hz2)
        have heven_erase : Even (U.erase 1).card :=
          even_card_of_involution (U.erase 1) (·⁻¹)
            (fun z hz => Finset.mem_erase.mpr ⟨fun h => Finset.ne_of_mem_erase hz (inv_eq_one.mp h),
              hS_inv z (Finset.mem_of_mem_erase hz)⟩)
            (fun _ _ => inv_inv _) hno_fix
        have hScard_odd : Odd U.card := by
          rw [← Finset.card_erase_add_one h1S]; exact heven_erase.add_one
        rcases hScard_odd with ⟨k, hk⟩; omega
      have heven_fiber : ∀ v : ℚ, Even (U.filter (fun z => cf z = v)).card := by
        intro v
        refine even_card_of_involution (U.filter (fun z => cf z = v)) (·⁻¹)
          (fun z hz => Finset.mem_filter.mpr ⟨hS_inv z (Finset.mem_filter.mp hz).1,
            by rw [hcf_inv, (Finset.mem_filter.mp hz).2]⟩)
          (fun _ _ => inv_inv _) ?_
        intro z hz hinv
        have hzS : z ∈ U := (Finset.mem_filter.mp hz).1
        have hzne := isRootOfUnity_ne_zero (hS_roots z hzS)
        have hz2 : z ^ 2 = 1 := by rw [sq, ← mul_inv_cancel₀ hzne, hinv]
        exact h1_not_S (eq_one_of_sq_eq_one_of_odd hnodd (hS_pow z hzS) hz2 ▸ hzS)
      have hunion : A ∪ B = U := by ext z; rw [hPu]; simp
      have h3_killer : ∀ (C : Finset ℂ), C ∈ ([A, B] : List (Finset ℂ)) → C.card = 3 →
          (∃ z ∈ C, z⁻¹ ∈ C) → False := by
        intro C hC hC3 ⟨z, hzC, hziC⟩
        have hCS : ∀ x ∈ C, x ∈ U := fun x hx => (hPu x).mpr ⟨C, hC, hx⟩
        obtain ⟨_, hrat3, hthird⟩ := minimal_odd_card_three (hPm C hC) hnodd
          (fun x hx => hS_pow x (hCS x hx)) hC3
        have hz1 : z ≠ 1 := fun h => h1_not_S (h ▸ hCS z hzC)
        have hzne : z ≠ 0 := isRootOfUnity_ne_zero (hS_roots z (hCS z hzC))
        have hzi_ne : z ≠ z⁻¹ := by
          intro hinv
          have hz2 : z ^ 2 = 1 := by rw [sq, ← mul_inv_cancel₀ hzne, ← hinv]
          exact hz1 (eq_one_of_sq_eq_one_of_odd hnodd (hS_pow z (hCS z hzC)) hz2)
        have hz3 : z ^ 3 = 1 := by
          have hz6 : (z ^ 3) ^ 2 = 1 := by
            have := hrat3 z hzC z⁻¹ hziC
            rw [div_inv_eq_mul, ← sq, ← pow_mul, mul_comm, pow_mul] at this
            exact this
          have hzn : (z ^ 3) ^ n = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, hS_pow z (hCS z hzC), one_pow]
          exact eq_one_of_sq_eq_one_of_odd hnodd hzn hz6
        have hz_sum : 1 + z + z⁻¹ = 0 := by
          have hfac : (z - 1) * (1 + z + z ^ 2) = z ^ 3 - 1 := by ring
          rw [hz3, sub_self] at hfac
          have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hz1)
          have hinv2 : z⁻¹ = z ^ 2 := by
            apply mul_left_cancel₀ hzne
            rw [mul_inv_cancel₀ hzne, ← pow_succ', hz3]
          rw [hinv2]; exact h0
        have hex_u : ∃ u ∈ C, u ≠ z ∧ u ≠ z⁻¹ := by
          have hcard2 : ({z, z⁻¹} : Finset ℂ).card < C.card := by
            rw [hC3]; exact lt_of_le_of_lt Finset.card_le_two (by decide)
          obtain ⟨u, huC, hunot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hunot
          exact ⟨u, huC, hunot.1, hunot.2⟩
        obtain ⟨u, huC, huz, huzi⟩ := hex_u
        have hu1 : u = 1 := by
          have hu_eq := hthird z hzC z⁻¹ hziC hzi_ne u huC huz huzi
          linear_combination hu_eq - hz_sum
        exact h1_not_S (hu1 ▸ hCS u huC)
      have h3_of_8 : ∀ (C : Finset ℂ), C ∈ ([A, B] : List (Finset ℂ)) → C.card = 3 → U.card = 8 → False := by
        intro C hC hC3 hS8
        have hcfC := (minimal_odd_card_three (hPm C hC) hnodd
          (fun z hz => hS_pow z ((hPu z).mpr ⟨C, hC, hz⟩)) hC3).1
        obtain ⟨zc, hzc⟩ := (hPm C hC).1
        let F := U.filter (fun z => cf z = cf zc)
        have hCF : C ⊆ F := fun z hz =>
          Finset.mem_filter.mpr ⟨(hPu z).mpr ⟨C, hC, hz⟩, hcfC z hz zc hzc⟩
        have hF4 : F.card ≤ 4 := by
          have hU_toFinset : ([x1, x2, x3, x4, x5, x6, x7, x8] : List ℂ).toFinset = U := by
            ext z; simp [U]
          have hlen : ([x1, x2, x3, x4, x5, x6, x7, x8] : List ℂ).dedup.length =
              ([x1, x2, x3, x4, x5, x6, x7, x8] : List ℂ).length := by
            rw [← List.card_toFinset, hU_toFinset, hS8]; rfl
          have hU_nodup : ([x1, x2, x3, x4, x5, x6, x7, x8] : List ℂ).Nodup := by
            rw [← List.dedup_eq_self]
            exact (List.dedup_sublist _).eq_of_length hlen
          have hvals := eval_cf_eight x1 x2 x3 x4 x5 x6 x7 x8 q0 hU_nodup
          rw [← hcf_def] at hvals
          exact fiber_card_le_four_of_eight x1 x2 x3 x4 x5 x6 x7 x8 q0 hq0 hU_nodup cf
            hvals.1 hvals.2.1 hvals.2.2.1 hvals.2.2.2.1 hvals.2.2.2.2.1
            hvals.2.2.2.2.2.1 hvals.2.2.2.2.2.2.1 hvals.2.2.2.2.2.2.2 (cf zc)
        have hCinv_sub : C.image (·⁻¹) ⊆ F := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨z, hzC, rfl⟩
          have hzF := Finset.mem_filter.mp (hCF hzC)
          exact Finset.mem_filter.mpr ⟨hS_inv z hzF.1, by rw [hcf_inv, hzF.2]⟩
        have hCinv_card : (C.image (·⁻¹)).card = 3 := by
          rw [Finset.card_image_of_injective _ inv_injective, hC3]
        have hnot_disj : ¬ Disjoint C (C.image (·⁻¹)) := by
          intro hd
          have h6 : 6 ≤ F.card := by
            calc 6 = C.card + (C.image (·⁻¹)).card := by omega
              _ = (C ∪ C.image (·⁻¹)).card := (Finset.card_union_of_disjoint hd).symm
              _ ≤ F.card := Finset.card_le_card (Finset.union_subset hCF hCinv_sub)
          omega
        rw [Finset.not_disjoint_iff] at hnot_disj
        rcases hnot_disj with ⟨z, hzC, hzi⟩
        rcases Finset.mem_image.mp hzi with ⟨w, hwC, hwz⟩
        exact h3_killer C hC hC3 ⟨w, hwC, hwz ▸ hzC⟩
      rcases hA35 with hA3 | hA5
      · rcases hB35 with hB3 | hB5
        · have hcfA := (minimal_odd_card_three (hPm A (by simp)) hnodd
            (fun z hz => hS_pow z ((hPu z).mpr ⟨A, by simp, hz⟩)) hA3).1
          have hcfB := (minimal_odd_card_three (hPm B (by simp)) hnodd
            (fun z hz => hS_pow z ((hPu z).mpr ⟨B, by simp, hz⟩)) hB3).1
          obtain ⟨za, hza⟩ := (hPm A (by simp)).1
          obtain ⟨zb, hzb⟩ := (hPm B (by simp)).1
          by_cases huv : cf za = cf zb
          · have hsum_cf : ∑ z ∈ U, cf z = 0 := by
              have hsp : ∀ w ∈ U, (∑ z ∈ U, if z = w then (1 : ℚ) else 0) = 1 := fun w hw => by
                rw [Finset.sum_eq_single w] <;> simp [hw]
              have hlin : (∑ z ∈ U, cf z) =
                  (∑ z ∈ U, if z = x1 then (1 : ℚ) else 0) +
                  (∑ z ∈ U, if z = x2 then (1 : ℚ) else 0) -
                  (∑ z ∈ U, if z = x3 then (1 : ℚ) else 0) -
                  (∑ z ∈ U, if z = x4 then (1 : ℚ) else 0) -
                  q0 * (∑ z ∈ U, if z = x5 then (1 : ℚ) else 0) -
                  q0 * (∑ z ∈ U, if z = x6 then (1 : ℚ) else 0) +
                  q0 * (∑ z ∈ U, if z = x7 then (1 : ℚ) else 0) +
                  q0 * (∑ z ∈ U, if z = x8 then (1 : ℚ) else 0) := by
                simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun z _ => by rw [hcf_def]
              rw [hlin, hsp _ (by simp [U]), hsp _ (by simp [U]), hsp _ (by simp [U]),
                hsp _ (by simp [U]), hsp _ (by simp [U]), hsp _ (by simp [U]),
                hsp _ (by simp [U]), hsp _ (by simp [U])]
              ring
            have hconst : ∑ z ∈ U, cf z = (U.card : ℚ) * cf za := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              refine Finset.sum_congr rfl fun z hz => ?_
              rw [← hunion] at hz
              rcases Finset.mem_union.mp hz with h1 | h2
              · exact hcfA z h1 za hza
              · exact (hcfB z h2 zb hzb).trans huv.symm
            rw [hconst, ← hP_sum_card, hA3, hB3] at hsum_cf
            norm_num at hsum_cf
            exact hS_nz za ((hPu za).mpr ⟨A, by simp, hza⟩) hsum_cf
          · have hfib : U.filter (fun z => cf z = cf za) = A := by
              ext z
              simp only [Finset.mem_filter, ← hunion, Finset.mem_union]
              constructor
              · rintro ⟨hA | hB, hcfz⟩
                · exact hA
                · exfalso; exact huv (hcfz.symm.trans (hcfB z hB zb hzb))
              · intro hzA; exact ⟨Or.inl hzA, hcfA z hzA za hza⟩
            have hev := heven_fiber (cf za)
            rw [hfib, hA3] at hev
            rcases hev with ⟨k, hk⟩; omega
        · exact h3_of_8 A (by simp) hA3 (by omega)
      · rcases hB35 with hB3 | hB5
        · exact h3_of_8 B (by simp) hB3 (by omega)
        · omega
  rcases P with _ | ⟨A, _ | _⟩
  · simp at hP_len1
  · have hAS : A = U := by ext z; rw [hPu]; simp
    change IsMinimalVanishing U cf
    exact hAS ▸ hPm A (by simp)
  · simp at hP_len1

/-- Ordered core of `no_parallel_chords_odd`: handles `a0 < b0 < n/2` and `c0 < d0 < n/2`. -/
private lemma no_parallel_chords_odd_ordered {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (hnodd : Odd n)
    (hcos_eq_imp : ∀ r s : ZMod n, 2 * r.val < n → 2 * s.val < n →
      let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
      ζ ^ r.val + (ζ ^ r.val)⁻¹ = ζ ^ s.val + (ζ ^ s.val)⁻¹ → r = s)
    (a0 b0 c0 d0 : ZMod n)
    (hab : a0.val < b0.val) (hb_lt : 2 * b0.val < n)
    (hcd : c0.val < d0.val) (hd_lt : 2 * d0.val < n)
    (q0 : ℚ) (hq0 : q0 ≠ 0) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    (ζ ^ a0.val + (ζ ^ a0.val)⁻¹) - (ζ ^ b0.val + (ζ ^ b0.val)⁻¹) =
      (q0 : ℂ) * ((ζ ^ c0.val + (ζ ^ c0.val)⁻¹) - (ζ ^ d0.val + (ζ ^ d0.val)⁻¹)) →
    a0 = c0 ∧ b0 = d0 := by
  classical
  intro ζ hrel
  have hn_pos : 0 < n := by omega
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  by_contra hne_pair
  have hζ_pow_eq : ∀ r s : ZMod n, 2 * r.val < n → 2 * s.val < n →
      ζ ^ r.val = ζ ^ s.val → r = s := fun r s _ _ h =>
    ZMod.val_injective n (hprim.injOn_pow
      (Finset.mem_coe.mpr (Finset.mem_range.mpr r.val_lt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr s.val_lt)) h)
  have hζ_pow_inv_eq : ∀ r s : ZMod n, 2 * r.val < n → 2 * s.val < n →
      ζ ^ r.val = (ζ ^ s.val)⁻¹ → r = 0 ∧ s = 0 := by
    intro r s hr hs h
    have h1 : ζ ^ (r.val + s.val) = 1 := by
      rw [pow_add, h, inv_mul_cancel₀ (pow_ne_zero _ hζ_ne)]
    have hdvd : n ∣ r.val + s.val := hprim.dvd_of_pow_eq_one _ h1
    have h0 : r.val + s.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    exact ⟨ZMod.val_injective n (by rw [ZMod.val_zero]; omega),
      ZMod.val_injective n (by rw [ZMod.val_zero]; omega)⟩
  have hno_cancel_ac : ¬ (a0 = c0 ∧ q0 = 1) := by
    rintro ⟨rfl, rfl⟩
    simp only [Rat.cast_one, one_mul] at hrel
    exact hne_pair ⟨rfl, hcos_eq_imp b0 d0 hb_lt hd_lt (by linear_combination -hrel)⟩
  have hno_cancel_bd : ¬ (b0 = d0 ∧ q0 = 1) := by
    rintro ⟨rfl, rfl⟩
    simp only [Rat.cast_one, one_mul] at hrel
    exact hne_pair ⟨hcos_eq_imp a0 c0 (by omega) (by omega) (by linear_combination hrel), rfl⟩
  have hno_cancel_ad : ¬ (a0 = d0 ∧ q0 = -1) := by
    rintro ⟨rfl, rfl⟩
    simp only [Rat.cast_neg, Rat.cast_one] at hrel
    have hbc : b0 = c0 := hcos_eq_imp b0 c0 hb_lt (by omega) (by linear_combination -hrel)
    have hbc' := congrArg ZMod.val hbc
    omega
  have hno_cancel_bc : ¬ (b0 = c0 ∧ q0 = -1) := by
    rintro ⟨rfl, rfl⟩
    simp only [Rat.cast_neg, Rat.cast_one] at hrel
    have had : a0 = d0 := hcos_eq_imp a0 d0 (by omega) hd_lt (by linear_combination hrel)
    have had' := congrArg ZMod.val had
    omega
  let cf : ℂ → ℚ := fun z =>
    (if z = ζ ^ a0.val then 1 else 0) + (if z = (ζ ^ a0.val)⁻¹ then 1 else 0) -
    (if z = ζ ^ b0.val then 1 else 0) - (if z = (ζ ^ b0.val)⁻¹ then 1 else 0) -
    q0 * (if z = ζ ^ c0.val then 1 else 0) - q0 * (if z = (ζ ^ c0.val)⁻¹ then 1 else 0) +
    q0 * (if z = ζ ^ d0.val then 1 else 0) + q0 * (if z = (ζ ^ d0.val)⁻¹ then 1 else 0)
  let U : Finset ℂ := {ζ ^ a0.val, (ζ ^ a0.val)⁻¹, ζ ^ b0.val, (ζ ^ b0.val)⁻¹,
    ζ ^ c0.val, (ζ ^ c0.val)⁻¹, ζ ^ d0.val, (ζ ^ d0.val)⁻¹}
  let S : Finset ℂ := U.filter (fun z => cf z ≠ 0)
  have hS_card_le8 : S.card ≤ 8 := by
    calc S.card ≤ U.card := Finset.card_filter_le _ _
      _ ≤ 8 := by
        dsimp only [U]
        iterate 7 refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
        simp
  have hcf_inv : ∀ z : ℂ, cf z⁻¹ = cf z := fun z => by
    have hi : ∀ w : ℂ, z⁻¹ = w ↔ z = w⁻¹ := fun w =>
      ⟨fun h => by rw [← h, inv_inv], fun h => by rw [h, inv_inv]⟩
    simp only [cf, hi, inv_inv]
    ring
  have hcf_nonzero_at : ∀ r : ZMod n, r ∈ ({a0, b0, c0, d0} : Finset (ZMod n)) → cf (ζ ^ r.val) ≠ 0 := by
    intro r hr
    have hlt_r : 2 * r.val < n := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> omega
    have heq1 : ∀ s : ZMod n, 2 * s.val < n → (ζ ^ r.val = ζ ^ s.val ↔ r = s) := fun s hs =>
      ⟨hζ_pow_eq r s hlt_r hs, fun h => by rw [h]⟩
    have heq2 : ∀ s : ZMod n, 2 * s.val < n → (ζ ^ r.val = (ζ ^ s.val)⁻¹ ↔ r = 0 ∧ s = 0) := fun s hs =>
      ⟨hζ_pow_inv_eq r s hlt_r hs, by rintro ⟨rfl, rfl⟩; simp⟩
    have ha_lt : 2 * a0.val < n := by omega
    have hc_lt : 2 * c0.val < n := by omega
    have hb0_ne0 : b0 ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hab; omega
    have hd0_ne0 : d0 ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hcd; omega
    have hab_ne' : a0 ≠ b0 := fun h => by rw [h] at hab; omega
    have hcd_ne' : c0 ≠ d0 := fun h => by rw [h] at hcd; omega
    dsimp only [cf]
    simp only [heq1 a0 ha_lt, heq2 a0 ha_lt, heq1 b0 hb_lt, heq2 b0 hb_lt,
      heq1 c0 hc_lt, heq2 c0 hc_lt, heq1 d0 hd_lt, heq2 d0 hd_lt]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with h | h | h | h <;> rw [h]
    · simp only [ite_true, hab_ne', ite_false, hb0_ne0, and_false, hd0_ne0]
      by_cases hac : a0 = c0
      · subst hac
        simp only [ite_true, hcd_ne', ite_false]
        by_cases ha0 : a0 = 0 <;> simp only [ha0, and_self, ite_true, ite_false]
        · intro h; exact hno_cancel_ac ⟨rfl, by linarith⟩
        · intro h; exact hno_cancel_ac ⟨rfl, by linarith⟩
      · by_cases had : a0 = d0
        · subst had
          simp only [hac, hd0_ne0, false_and, ite_false, ite_true]
          intro h; exact hno_cancel_ad ⟨rfl, by linarith⟩
        · simp only [hac, had, ite_false]
          by_cases ha0 : a0 = 0
          · subst ha0
            have hc0 : c0 ≠ 0 := Ne.symm hac
            simp only [and_self, hc0, and_false, ite_true, ite_false]; norm_num
          · simp only [ha0, false_and, ite_false]; norm_num
    · simp only [ite_true, Ne.symm hab_ne', hb0_ne0, false_and, and_false, ite_false]
      by_cases hbc : b0 = c0
      · subst hbc; simp only [ite_true, hcd_ne', ite_false]
        intro h; exact hno_cancel_bc ⟨rfl, by linarith⟩
      · by_cases hbd : b0 = d0
        · subst hbd; simp only [hbc, ite_true, ite_false]
          intro h; exact hno_cancel_bd ⟨rfl, by linarith⟩
        · simp only [hbc, hbd, ite_false]; norm_num
    · simp only [ite_true, hcd_ne', ite_false, hb0_ne0, hd0_ne0, and_false]
      by_cases hca : c0 = a0
      · subst hca; simp only [ite_true, hab_ne', ite_false]
        by_cases hc0 : c0 = 0 <;> simp only [hc0, and_self, ite_true, ite_false]
        · intro h; exact hno_cancel_ac ⟨rfl, by linarith⟩
        · intro h; exact hno_cancel_ac ⟨rfl, by linarith⟩
      · by_cases hcb : c0 = b0
        · subst hcb; simp only [hca, hb0_ne0, false_and, ite_true, ite_false]
          intro h; exact hno_cancel_bc ⟨rfl, by linarith⟩
        · simp only [hca, hcb, ite_false]
          by_cases hc0 : c0 = 0
          · subst hc0
            have ha0 : a0 ≠ 0 := Ne.symm hca
            simp only [and_self, ha0, and_false, ite_true, ite_false]
            intro h; exact hq0 (by linarith)
          · simp only [hc0, false_and, ite_false]
            intro h; exact hq0 (by linarith)
    · simp only [ite_true, Ne.symm hcd_ne', hd0_ne0, false_and, and_false, ite_false]
      by_cases hda : d0 = a0
      · subst hda; simp only [ite_true, hab_ne', ite_false]
        intro h; exact hno_cancel_ad ⟨rfl, by linarith⟩
      · by_cases hdb : d0 = b0
        · subst hdb; simp only [hda, ite_true, ite_false]
          intro h; exact hno_cancel_bd ⟨rfl, by linarith⟩
        · simp only [hda, hdb, ite_false]
          intro h; exact hq0 (by linarith)
  have hS_eq_U : S = U := by
    refine Finset.filter_true_of_mem fun z hz => ?_
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcf_nonzero_at a0 (by simp)
    · rw [hcf_inv]; exact hcf_nonzero_at a0 (by simp)
    · exact hcf_nonzero_at b0 (by simp)
    · rw [hcf_inv]; exact hcf_nonzero_at b0 (by simp)
    · exact hcf_nonzero_at c0 (by simp)
    · rw [hcf_inv]; exact hcf_nonzero_at c0 (by simp)
    · exact hcf_nonzero_at d0 (by simp)
    · rw [hcf_inv]; exact hcf_nonzero_at d0 (by simp)
  have hS_sum : ∑ z ∈ S, (cf z : ℂ) * z = 0 := by
    rw [hS_eq_U]
    have hsplit : ∀ w : ℂ, w ∈ U →
        (∑ z ∈ U, ((if z = w then (1 : ℚ) else 0 : ℚ) : ℂ) * z) = w := by
      intro w hw
      rw [Finset.sum_eq_single w]
      · simp
      · intro z _ hzw; simp [hzw]
      · intro hnot; exact absurd hw hnot
    have hlin : (∑ z ∈ U, (cf z : ℂ) * z) =
        (∑ z ∈ U, ((if z = ζ ^ a0.val then (1 : ℚ) else 0 : ℚ) : ℂ) * z) +
        (∑ z ∈ U, ((if z = (ζ ^ a0.val)⁻¹ then (1 : ℚ) else 0 : ℚ) : ℂ) * z) -
        (∑ z ∈ U, ((if z = ζ ^ b0.val then (1 : ℚ) else 0 : ℚ) : ℂ) * z) -
        (∑ z ∈ U, ((if z = (ζ ^ b0.val)⁻¹ then (1 : ℚ) else 0 : ℚ) : ℂ) * z) -
        (q0 : ℂ) * (∑ z ∈ U, ((if z = ζ ^ c0.val then (1 : ℚ) else 0 : ℚ) : ℂ) * z) -
        (q0 : ℂ) * (∑ z ∈ U, ((if z = (ζ ^ c0.val)⁻¹ then (1 : ℚ) else 0 : ℚ) : ℂ) * z) +
        (q0 : ℂ) * (∑ z ∈ U, ((if z = ζ ^ d0.val then (1 : ℚ) else 0 : ℚ) : ℂ) * z) +
        (q0 : ℂ) * (∑ z ∈ U, ((if z = (ζ ^ d0.val)⁻¹ then (1 : ℚ) else 0 : ℚ) : ℂ) * z) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [cf, Rat.cast_add, Rat.cast_sub, Rat.cast_mul]; ring
    rw [hlin, hsplit _ (by simp [U]), hsplit _ (by simp [U]), hsplit _ (by simp [U]),
      hsplit _ (by simp [U]), hsplit _ (by simp [U]), hsplit _ (by simp [U]),
      hsplit _ (by simp [U]), hsplit _ (by simp [U])]
    linear_combination hrel
  have hS_pow : ∀ z ∈ S, z ^ n = 1 := by
    intro z hz
    rw [hS_eq_U] at hz
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz
    have hp : ∀ k : ℕ, (ζ ^ k) ^ n = 1 ∧ ((ζ ^ k)⁻¹) ^ n = 1 := fun k => by
      refine ⟨?_, ?_⟩
      · rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
      · rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow, inv_one]
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact (hp _).1 | exact (hp _).2
  have hS_nz : ∀ z ∈ S, cf z ≠ 0 := fun z hz => (Finset.mem_filter.mp hz).2
  have hS_min : IsMinimalVanishing S cf := by
    rw [hS_eq_U] at hS_nz hS_sum hS_pow ⊢
    exact chord_rel_isMinimalVanishing hn_pos hnodd
      (ζ ^ a0.val) (ζ ^ a0.val)⁻¹ (ζ ^ b0.val) (ζ ^ b0.val)⁻¹
      (ζ ^ c0.val) (ζ ^ c0.val)⁻¹ (ζ ^ d0.val) (ζ ^ d0.val)⁻¹
      q0 hq0 rfl rfl rfl rfl cf rfl hcf_inv hS_nz hS_sum hS_pow
  have hratio105 := minimal_odd_card_le_eight_dvd_105 hS_min hnodd hS_pow hS_card_le8
  have hza_mem : ζ ^ a0.val ∈ S := hS_eq_U ▸ Finset.mem_insert_self _ _
  have hzb_mem : ζ ^ b0.val ∈ S :=
    hS_eq_U ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hzbi_mem : (ζ ^ b0.val)⁻¹ ∈ S :=
    hS_eq_U ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hzc_mem : ζ ^ c0.val ∈ S :=
    hS_eq_U ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  have hzd_mem : ζ ^ d0.val ∈ S :=
    hS_eq_U ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))
  have hzb105 : (ζ ^ b0.val) ^ 105 = 1 := by
    have h2 : ((ζ ^ b0.val) ^ 105) ^ 2 = 1 := by
      have h1 := hratio105 (ζ ^ b0.val) hzb_mem (ζ ^ b0.val)⁻¹ hzbi_mem
      rw [div_inv_eq_mul, ← sq, ← pow_mul, mul_comm, pow_mul] at h1
      exact h1
    have hn' : ((ζ ^ b0.val) ^ 105) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hS_pow _ hzb_mem, one_pow]
    exact eq_one_of_sq_eq_one_of_odd hnodd hn' h2
  have hall105 : ∀ z ∈ S, z ^ 105 = 1 := fun z hz => by
    have hr := hratio105 z hz (ζ ^ b0.val) hzb_mem
    rw [div_pow, hzb105, div_one] at hr
    exact hr
  set ζ105 := Complex.exp (2 * Real.pi * Complex.I / 105)
  have hprim105 : IsPrimitiveRoot ζ105 105 := Complex.isPrimitiveRoot_exp 105 (by decide)
  have hto53 : ∀ r : ZMod n, ζ ^ r.val ∈ S →
      ∃ k : Fin 53, ζ ^ r.val + (ζ ^ r.val)⁻¹ = ζ105 ^ k.val + ζ105 ^ (105 - k.val) := by
    intro r hr
    obtain ⟨e, he_lt, he_eq⟩ := hprim105.eq_pow_of_pow_eq_one (hall105 _ hr)
    have hinv105 : ∀ m < 105, (ζ105 ^ m)⁻¹ = ζ105 ^ (105 - m) := fun m hm => by
      by_cases hm0 : m = 0
      · subst hm0; simp [hprim105.pow_eq_one]
      · apply mul_left_cancel₀ (pow_ne_zero m (Complex.exp_ne_zero _))
        rw [mul_inv_cancel₀ (pow_ne_zero m (Complex.exp_ne_zero _)), ← pow_add,
          Nat.add_sub_of_le hm.le, hprim105.pow_eq_one]
    by_cases h53 : e < 53
    · exact ⟨⟨e, h53⟩, by rw [← he_eq, hinv105 e he_lt]⟩
    · refine ⟨⟨105 - e, by omega⟩, ?_⟩
      rw [← he_eq, hinv105 e he_lt, Nat.sub_sub_self he_lt.le, add_comm]
  obtain ⟨ka, hka⟩ := hto53 a0 hza_mem
  obtain ⟨kb, hkb⟩ := hto53 b0 hzb_mem
  obtain ⟨kc, hkc⟩ := hto53 c0 hzc_mem
  obtain ⟨kd, hkd⟩ := hto53 d0 hzd_mem
  rw [hka, hkb, hkc, hkd] at hrel
  have hkab : ka ≠ kb := fun h => by
    have h1 : a0 = b0 := hcos_eq_imp a0 b0 (by omega) hb_lt (by rw [hka, hkb, h])
    have := congrArg ZMod.val h1; omega
  have hkcd : kc ≠ kd := fun h => by
    have h1 : c0 = d0 := hcos_eq_imp c0 d0 (by omega) hd_lt (by rw [hkc, hkd, h])
    have := congrArg ZMod.val h1; omega
  have hres105 : (ka = kc ∧ kb = kd) ∨ (ka = kd ∧ kb = kc) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkab) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkcd) with h2 | h2
    · exact Or.inl (no_parallel_chords_105 h1 h2 hq0 hrel)
    · exact Or.inr (no_parallel_chords_105 h1 h2 (neg_ne_zero.mpr hq0) (by push_cast; linear_combination hrel))
    · obtain ⟨h3, h4⟩ := no_parallel_chords_105 h1 h2 (neg_ne_zero.mpr hq0) (by push_cast; linear_combination -hrel)
      exact Or.inr ⟨h4, h3⟩
    · obtain ⟨h3, h4⟩ := no_parallel_chords_105 h1 h2 hq0 (by linear_combination -hrel)
      exact Or.inl ⟨h4, h3⟩
  rcases hres105 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hac := hcos_eq_imp a0 c0 (by omega) (by omega) (by rw [hka, hkc])
    have hbd := hcos_eq_imp b0 d0 hb_lt hd_lt (by rw [hkb, hkd])
    exact hne_pair ⟨hac, hbd⟩
  · have had := hcos_eq_imp a0 d0 (by omega) hd_lt (by rw [hka, hkd])
    have hbc := hcos_eq_imp b0 c0 hb_lt (by omega) (by rw [hkb, hkc])
    have h1 := congrArg ZMod.val had
    have h2 := congrArg ZMod.val hbc
    omega

/-- **No Parallel Chords Theorem for All Odd `n ≥ 3`:**
For any odd `n ≥ 3`, `a, b, c, d : ZMod n` with `a ≠ ±b`, `c ≠ ±d`, and `q ∈ ℚ \ {0}`, if
`2 cos(2π a/n) - 2 cos(2π b/n) = q * (2 cos(2π c/n) - 2 cos(2π d/n))`,
then `{±a, ±b} = {±c, ±d}`. -/
theorem no_parallel_chords_odd {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (hnodd : Odd n)
    (a b c d : ZMod n) (hab1 : a ≠ b) (hab2 : a ≠ -b) (hcd1 : c ≠ d) (hcd2 : c ≠ -d)
    {q : ℚ} (hq : q ≠ 0)
    (heq : 2 * Real.cos (2 * Real.pi * (a.val : ℝ) / n) - 2 * Real.cos (2 * Real.pi * (b.val : ℝ) / n) =
      (q : ℝ) * (2 * Real.cos (2 * Real.pi * (c.val : ℝ) / n) - 2 * Real.cos (2 * Real.pi * (d.val : ℝ) / n))) :
    ((a = c ∨ a = -c) ∧ (b = d ∨ b = -d)) ∨ ((a = d ∨ a = -d) ∧ (b = c ∨ b = -c)) := by
  classical
  have hn_pos : 0 < n := by omega
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hcos_eq : ∀ r : ZMod n,
      ((2 * Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℝ) : ℂ) = ζ ^ r.val + (ζ ^ r.val)⁻¹ := by
    intro r
    have h1 : ζ ^ r.val = Complex.exp ((2 * Real.pi * (r.val : ℝ) / n : ℝ) * Complex.I) := by
      simp only [ζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h2 : (ζ ^ r.val)⁻¹ = Complex.exp (-((2 * Real.pi * (r.val : ℝ) / n : ℝ) * Complex.I)) := by
      rw [h1, ← Complex.exp_neg]
    rw [h2, h1, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    ring
  let rep : ZMod n → ℕ := fun r => min r.val (n - r.val)
  have hrep_le : ∀ r : ZMod n, 2 * rep r < n := by
    intro r; have hlt := r.val_lt; rcases hnodd with ⟨k, rfl⟩; dsimp only [rep]; omega
  have hrep_cos : ∀ r : ZMod n,
      Real.cos (2 * Real.pi * (rep r : ℝ) / n) = Real.cos (2 * Real.pi * (r.val : ℝ) / n) := by
    intro r
    dsimp only [rep]
    by_cases h : r.val ≤ n - r.val
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h)]
      have hcast : ((n - r.val : ℕ) : ℝ) = (n : ℝ) - (r.val : ℝ) := Nat.cast_sub r.val_lt.le
      rw [hcast]
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have harg : 2 * Real.pi * ((n : ℝ) - r.val) / n = 2 * Real.pi - 2 * Real.pi * r.val / n := by
        field_simp [hn']
      rw [harg, Real.cos_two_pi_sub]
  have hrep_eq_iff : ∀ r s : ZMod n, rep r = rep s ↔ r = s ∨ r = -s := by
    intro r s
    have hrl := r.val_lt; have hsl := s.val_lt
    have hneg_val : ∀ x : ZMod n, (-x).val = if x.val = 0 then 0 else n - x.val := fun x => by
      by_cases hx : x = 0
      · subst hx; simp
      · have hx0 : x.val ≠ 0 := fun h => hx ((ZMod.val_eq_zero x).mp h)
        simp only [hx0, ZMod.neg_val, hx, ↓reduceIte]
    constructor
    · intro h
      have hcases : r.val = s.val ∨ r.val = n - s.val ∨ n - r.val = s.val ∨ n - r.val = n - s.val := by
        dsimp only [rep] at h
        by_cases hr : r.val ≤ n - r.val <;> by_cases hs : s.val ≤ n - s.val
        · rw [min_eq_left hr, min_eq_left hs] at h; exact Or.inl h
        · rw [min_eq_left hr, min_eq_right (by omega)] at h; exact Or.inr (Or.inl h)
        · rw [min_eq_right (by omega), min_eq_left hs] at h; exact Or.inr (Or.inr (Or.inl h))
        · rw [min_eq_right (by omega), min_eq_right (by omega)] at h; exact Or.inr (Or.inr (Or.inr h))
      rcases hcases with h1 | h1 | h1 | h1
      · exact Or.inl (ZMod.val_injective n h1)
      · right; apply ZMod.val_injective n; rw [hneg_val s]
        by_cases hs0 : s.val = 0
        · omega
        · simp only [hs0, ↓reduceIte]; exact h1
      · right; apply ZMod.val_injective n; rw [hneg_val s]
        by_cases hs0 : s.val = 0
        · omega
        · simp only [hs0, ↓reduceIte]; omega
      · exact Or.inl (ZMod.val_injective n (by omega))
    · rintro (rfl | rfl)
      · rfl
      · dsimp only [rep]; rw [hneg_val s]
        split_ifs with hs0
        · simp [hs0]
        · rw [Nat.sub_sub_self hsl.le, min_comm]
  have hcos_inj : ∀ r s : ZMod n,
      Real.cos (2 * Real.pi * (r.val : ℝ) / n) = Real.cos (2 * Real.pi * (s.val : ℝ) / n) →
      rep r = rep s := by
    intro r s hcs
    rw [← hrep_cos r, ← hrep_cos s] at hcs
    have hlt1 : 2 * Real.pi * (rep r : ℝ) / n ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      have h1 : (2 * rep r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hrep_le r).le
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      rw [div_le_iff₀ hn']; nlinarith [Real.pi_pos]
    have hlt2 : 2 * Real.pi * (rep s : ℝ) / n ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      have h1 : (2 * rep s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hrep_le s).le
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      rw [div_le_iff₀ hn']; nlinarith [Real.pi_pos]
    have harg := Real.injOn_cos hlt1 hlt2 hcs
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hre : (rep r : ℝ) = (rep s : ℝ) := by
      field_simp [hn'] at harg
      exact harg
    exact_mod_cast hre
  have hcos_eq_imp : ∀ r s : ZMod n, 2 * r.val < n → 2 * s.val < n →
      ζ ^ r.val + (ζ ^ r.val)⁻¹ = ζ ^ s.val + (ζ ^ s.val)⁻¹ → r = s := by
    intro r s hr hs h
    rw [← hcos_eq r, ← hcos_eq s] at h
    have hreal : Real.cos (2 * Real.pi * (r.val : ℝ) / n) = Real.cos (2 * Real.pi * (s.val : ℝ) / n) := by
      have : 2 * Real.cos (2 * Real.pi * (r.val : ℝ) / n) = 2 * Real.cos (2 * Real.pi * (s.val : ℝ) / n) := by
        exact_mod_cast h
      linarith
    have hrep := hcos_inj r s hreal
    dsimp only [rep] at hrep
    rw [min_eq_left (by omega), min_eq_left (by omega)] at hrep
    exact ZMod.val_injective n hrep
  have hmain := no_parallel_chords_odd_ordered hn3 hnodd hcos_eq_imp
  let mkZ : ℕ → ZMod n := fun k => (k : ZMod n)
  have hmk_val : ∀ r : ZMod n, (mkZ (rep r)).val = rep r := fun r =>
    ZMod.val_natCast_of_lt (by have := hrep_le r; omega)
  have hmk_cos : ∀ r : ZMod n,
      ζ ^ (mkZ (rep r)).val + (ζ ^ (mkZ (rep r)).val)⁻¹ =
        ((2 * Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℝ) : ℂ) := fun r => by
    rw [← hcos_eq (mkZ (rep r)), hmk_val r, hrep_cos r]
  have hab_ne : rep a ≠ rep b := fun h => by
    rcases (hrep_eq_iff a b).mp h with h1 | h1
    · exact hab1 h1
    · exact hab2 h1
  have hcd_ne : rep c ≠ rep d := fun h => by
    rcases (hrep_eq_iff c d).mp h with h1 | h1
    · exact hcd1 h1
    · exact hcd2 h1
  have hce : ((2 * Real.cos (2 * Real.pi * (a.val : ℝ) / n) -
      2 * Real.cos (2 * Real.pi * (b.val : ℝ) / n) : ℝ) : ℂ) =
      (q : ℂ) * ((2 * Real.cos (2 * Real.pi * (c.val : ℝ) / n) -
        2 * Real.cos (2 * Real.pi * (d.val : ℝ) / n) : ℝ) : ℂ) := by
    exact_mod_cast heq
  rw [Complex.ofReal_sub, Complex.ofReal_sub, ← hmk_cos a, ← hmk_cos b, ← hmk_cos c, ← hmk_cos d] at hce
  have hfinish : ∀ x y : ZMod n, mkZ (rep x) = mkZ (rep y) → x = y ∨ x = -y := fun x y h => by
    apply (hrep_eq_iff x y).mp
    have := congrArg ZMod.val h
    rwa [hmk_val x, hmk_val y] at this
  rcases lt_or_gt_of_ne hab_ne with hab_lt | hba_lt <;>
    rcases lt_or_gt_of_ne hcd_ne with hcd_lt | hdc_lt
  · obtain ⟨h1, h2⟩ := hmain (mkZ (rep a)) (mkZ (rep b)) (mkZ (rep c)) (mkZ (rep d))
      (by rw [hmk_val, hmk_val]; exact hab_lt) (by rw [hmk_val]; exact hrep_le b)
      (by rw [hmk_val, hmk_val]; exact hcd_lt) (by rw [hmk_val]; exact hrep_le d)
      q hq hce
    exact Or.inl ⟨hfinish a c h1, hfinish b d h2⟩
  · obtain ⟨h1, h2⟩ := hmain (mkZ (rep a)) (mkZ (rep b)) (mkZ (rep d)) (mkZ (rep c))
      (by rw [hmk_val, hmk_val]; exact hab_lt) (by rw [hmk_val]; exact hrep_le b)
      (by rw [hmk_val, hmk_val]; exact hdc_lt) (by rw [hmk_val]; exact hrep_le c)
      (-q) (neg_ne_zero.mpr hq) (by push_cast; linear_combination hce)
    exact Or.inr ⟨hfinish a d h1, hfinish b c h2⟩
  · obtain ⟨h1, h2⟩ := hmain (mkZ (rep b)) (mkZ (rep a)) (mkZ (rep c)) (mkZ (rep d))
      (by rw [hmk_val, hmk_val]; exact hba_lt) (by rw [hmk_val]; exact hrep_le a)
      (by rw [hmk_val, hmk_val]; exact hcd_lt) (by rw [hmk_val]; exact hrep_le d)
      (-q) (neg_ne_zero.mpr hq) (by push_cast; linear_combination -hce)
    exact Or.inr ⟨hfinish a d h2, hfinish b c h1⟩
  · obtain ⟨h1, h2⟩ := hmain (mkZ (rep b)) (mkZ (rep a)) (mkZ (rep d)) (mkZ (rep c))
      (by rw [hmk_val, hmk_val]; exact hba_lt) (by rw [hmk_val]; exact hrep_le a)
      (by rw [hmk_val, hmk_val]; exact hdc_lt) (by rw [hmk_val]; exact hrep_le c)
      q hq (by linear_combination -hce)
    exact Or.inl ⟨hfinish a c h2, hfinish b d h1⟩

end CycleNoMixing
