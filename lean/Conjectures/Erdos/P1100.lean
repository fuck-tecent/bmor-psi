import Mathlib

/-
ProofMesh collaboration for L-erdos-p1100.
EntID-Ke designed the base-14 borrow construction and verified the divisor-ranking node.
Snow4170 verified the Bertrand subset-order node.
jhlin verified the rational-to-real base-lifting node.
tsui formalized the weight family and submitted its verified revision.
This delivery retains the verified weight-family source and reconstructs the
Bertrand, divisor-ranking, base-lifting and assembly steps locally.
ProofMesh host: https://proofmesh.goldbach.tech
-/

section
namespace T

def P (r : ℕ) : ℕ := if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 4 else 6
def S (r : ℕ) : ℕ := if r = 0 then 8 else if r = 1 then 4 else if r = 2 then 1 else 2
def bprim (T : Finset (Fin 4)) : ℕ := ∑ r ∈ T, P r.val
def bsec (T : Finset (Fin 4)) : ℕ := ∑ r ∈ T, S r.val

def maxrep (d : ℕ) : Finset (Fin 4) :=
  match d with
  | 0 => ∅ | 1 => {0} | 2 => {1} | 3 => {0,1} | 4 => {2} | 5 => {0,2} | 6 => {1,2}
  | 7 => {0,1,2} | 8 => {1,3} | 9 => {0,1,3} | 10 => {2,3} | 11 => {0,2,3} | 12 => {1,2,3}
  | 13 => {0,1,2,3} | _ => ∅

def minrep (d : ℕ) : Finset (Fin 4) :=
  match d with
  | 0 => ∅ | 1 => {0} | 2 => {1} | 3 => {0,1} | 4 => {2} | 5 => {0,2} | 6 => {3}
  | 7 => {0,3} | 8 => {1,3} | 9 => {0,1,3} | 10 => {2,3} | 11 => {0,2,3} | 12 => {1,2,3}
  | 13 => {0,1,2,3} | _ => ∅

def borrow (c t : ℕ) : ℕ := if t < 10 + c then 1 else 0
def uOf (c t : ℕ) : ℕ := (t + 4 - c) % 14
def uFin (c t : ℕ) : Fin 14 := ⟨uOf c t, Nat.mod_lt _ (by omega)⟩
def okD (c : ℕ) : Finset (Fin 14) := if c = 0 then {0, 2, 4, 10} else {0, 1, 2, 3, 4, 5, 11, 12}

theorem bprim_le : ∀ T : Finset (Fin 4), bprim T ≤ 13 := by decide
theorem bsec_le : ∀ T : Finset (Fin 4), bsec T ≤ 15 := by decide
theorem bsec_inj : Function.Injective bsec := by decide
theorem maxrep_prim : ∀ d : Fin 14, bprim (maxrep d.val) = d.val := by decide
theorem minrep_prim : ∀ d : Fin 14, bprim (minrep d.val) = d.val := by decide
theorem maxrep_max : ∀ (d : Fin 14) (T : Finset (Fin 4)),
    bprim T = d.val → bsec T ≤ bsec (maxrep d.val) := by decide
theorem minrep_min : ∀ (d : Fin 14) (T : Finset (Fin 4)),
    bprim T = d.val → bsec (minrep d.val) ≤ bsec T := by decide
theorem okD_iff : ∀ (c : Fin 2) (t : Fin 14),
    Disjoint (maxrep t.val) (minrep (uOf c.val t.val)) ↔ t ∈ okD c.val := by decide
theorem uOf_spec : ∀ (c : Fin 2) (t : Fin 14),
    t.val + 14 * borrow c.val t.val = 10 + uOf c.val t.val + c.val := by decide
theorem okD_b0 : ∀ t : Fin 14, t ∈ okD 0 → borrow 0 t.val = 0 → t.val = 10 := by decide
theorem okD_b1 : ∀ t : Fin 14, t ∈ okD 0 → borrow 0 t.val = 1 → t.val = 0 ∨ t.val = 2 ∨ t.val = 4 := by decide
theorem okD_b2 : ∀ t : Fin 14, t ∈ okD 1 → borrow 1 t.val = 0 → t.val = 11 ∨ t.val = 12 := by decide
theorem okD_b3 : ∀ t : Fin 14, t ∈ okD 1 → borrow 1 t.val = 1 → t.val ≤ 5 := by decide
theorem borrow_le_one (c t : ℕ) : borrow c t ≤ 1 := by
  unfold borrow; split_ifs <;> omega

def Dval (h : ℕ) : ℕ := ∑ j : Fin h, 10 * 14 ^ j.val
def piv (h : ℕ) : Fin (4 * h + 1) := ⟨4 * h, by omega⟩
def primOf (h : ℕ) (i : Fin (4 * h + 1)) : ℕ :=
  if i.val < 4 * h then P (i.val % 4) * 14 ^ (i.val / 4) else Dval h
def secOf (h : ℕ) (i : Fin (4 * h + 1)) : ℕ :=
  if i.val < 4 * h then S (i.val % 4) * 16 ^ (i.val / 4) else 16 ^ h
def wgt (h : ℕ) (i : Fin (4 * h + 1)) : ℕ := 2 * 16 ^ h * primOf h i + secOf h i
def prim (h : ℕ) (X : Finset (Fin (4 * h + 1))) : ℕ := ∑ i ∈ X, primOf h i
def sec (h : ℕ) (X : Finset (Fin (4 * h + 1))) : ℕ := ∑ i ∈ X, secOf h i
def blk (h : ℕ) (X : Finset (Fin (4 * h + 1))) (j : Fin h) : Finset (Fin 4) :=
  (X.filter (fun i => i.val / 4 = j.val)).image (fun i => ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩)

def cons14 {j : ℕ} (t : Fin 14) (T : Fin j → Fin 14) : Fin (j + 1) → Fin 14 :=
  @Fin.cons j (fun _ => Fin 14) t T

def V {h : ℕ} (T : Fin h → Fin 14) : ℕ := ∑ j : Fin h, (T j).val * 14 ^ j.val

def UOf : (j : ℕ) → (Fin j → Fin 14) → ℕ → (Fin j → Fin 14)
  | 0, _, _ => Fin.elim0
  | j + 1, T, c => cons14 (uFin c (T 0).val) (UOf j (Fin.tail T) (borrow c (T 0).val))

def bsOf : (j : ℕ) → (Fin j → Fin 14) → ℕ → ℕ → ℕ
  | 0, _, c, _ => c
  | j + 1, T, c, i => if i = 0 then c else bsOf j (Fin.tail T) (borrow c (T 0).val) (i - 1)

theorem cons14_zero {j : ℕ} (t : Fin 14) (T : Fin j → Fin 14) : cons14 t T 0 = t := by
  simp [cons14]

theorem cons14_succ {j : ℕ} (t : Fin 14) (T : Fin j → Fin 14) (i : Fin j) :
    cons14 t T i.succ = T i := by
  simp [cons14]

theorem cons14_tail {j : ℕ} (t : Fin 14) (T : Fin j → Fin 14) : Fin.tail (cons14 t T) = T := by
  funext i
  simp [cons14, Fin.tail]

theorem cons14_injective {j : ℕ} (t : Fin 14) :
    Function.Injective (cons14 t : (Fin j → Fin 14) → (Fin (j + 1) → Fin 14)) := by
  intro f g hfg
  funext i
  have h := congrFun hfg i.succ
  simpa [cons14_succ] using h

theorem bsOf_zero {j : ℕ} (T : Fin (j + 1) → Fin 14) (c : ℕ) : bsOf (j + 1) T c 0 = c := by
  simp [bsOf]

theorem bsOf_succ {j : ℕ} (T : Fin (j + 1) → Fin 14) (c : ℕ) (i : ℕ) :
    bsOf (j + 1) T c (i + 1) = bsOf j (Fin.tail T) (borrow c (T 0).val) i := by
  simp [bsOf]

def Good : (j : ℕ) → (c : ℕ) → Finset (Fin j → Fin 14)
  | 0, c => if c = 0 then {Fin.elim0} else ∅
  | j + 1, c =>
    (okD c).biUnion (fun t => (Good j (borrow c t.val)).map ⟨cons14 t, cons14_injective t⟩)

def cnt : ℕ → ℕ → ℕ
  | 0, c => if c = 0 then 1 else 0
  | j + 1, c => ∑ t ∈ okD c, cnt j (borrow c t.val)

def emb (h : ℕ) (j : Fin h) (T : Finset (Fin 4)) : Finset (Fin (4 * h + 1)) :=
  T.image (fun r => ⟨4 * j.val + r.val, by omega⟩)

def AOf (h : ℕ) (T : Fin h → Fin 14) : Finset (Fin (4 * h + 1)) :=
  Finset.univ.biUnion (fun j : Fin h => emb h j (maxrep (T j).val))

def BOf (h : ℕ) (T : Fin h → Fin 14) : Finset (Fin (4 * h + 1)) :=
  insert (piv h) (Finset.univ.biUnion (fun j : Fin h => emb h j (minrep (UOf h T 0 j).val)))

theorem lin_decomp {B a b a' b' : ℕ} (hB : 0 < B) (hb : b < B) (hb' : b' < B)
    (h : B * a + b = B * a' + b') : a = a' ∧ b = b' := by
  have hq : ∀ (x y : ℕ), y < B → (B * x + y) / B = x := by
    intro x y hy
    rw [Nat.add_comm, Nat.add_mul_div_left y x hB, Nat.div_eq_of_lt hy, zero_add]
  have ha : a = a' := by
    have hdiv := congrArg (· / B) h
    rw [hq a b hb, hq a' b' hb'] at hdiv
    exact hdiv
  subst ha
  omega

theorem sum_digit_shift {b n : ℕ} (d : Fin (n + 1) → ℕ) :
    (∑ j : Fin (n + 1), d j * b ^ j.val) = b * (∑ j : Fin n, d j.succ * b ^ j.val) + d 0 := by
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  have hsum : (∑ i : Fin n, d i.succ * (b ^ i.val * b)) = ∑ i : Fin n, b * (d i.succ * b ^ i.val) :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  omega

theorem base_inj {b n : ℕ} (hb : 2 ≤ b) {d e : Fin n → ℕ} (hd : ∀ j, d j < b) (he : ∀ j, e j < b)
    (h : ∑ j : Fin n, d j * b ^ j.val = ∑ j : Fin n, e j * b ^ j.val) : d = e := by
  induction n with
  | zero =>
    funext j
    exact Fin.elim0 j
  | succ n ih =>
    rw [sum_digit_shift, sum_digit_shift] at h
    obtain ⟨hS, h0⟩ := lin_decomp (by omega : 0 < b) (hd 0) (he 0) h
    have ih' : (fun j : Fin n => d j.succ) = (fun j : Fin n => e j.succ) :=
      ih (d := fun j => d j.succ) (e := fun j => e j.succ)
        (fun j => hd j.succ) (fun j => he j.succ) hS
    funext j
    revert j
    exact Fin.cases h0 (fun i => congrFun ih' i)

theorem finset_pow_inj {b n : ℕ} (hb : 2 ≤ b) :
    Function.Injective (fun Y : Finset (Fin n) => ∑ i ∈ Y, b ^ i.val) := by
  intro Y Y' h
  dsimp only at h
  have ind : ∀ Z : Finset (Fin n),
      (∑ i ∈ Z, b ^ i.val) = ∑ j : Fin n, (if j ∈ Z then 1 else 0) * b ^ j.val := by
    intro Z
    have h1 : (∑ j : Fin n, (if j ∈ Z then 1 else 0) * b ^ j.val) =
        ∑ j : Fin n, (if j ∈ Z then b ^ j.val else 0) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs <;> simp
    rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  have hd : ∀ j : Fin n, (if j ∈ Y then 1 else 0) < b := by
    intro j
    split_ifs <;> omega
  have he : ∀ j : Fin n, (if j ∈ Y' then 1 else 0) < b := by
    intro j
    split_ifs <;> omega
  have hbe := base_inj hb hd he ((ind Y).symm.trans (h.trans (ind Y')))
  refine Finset.ext (fun j => ?_)
  have hj := congrFun hbe j
  by_cases h1 : j ∈ Y <;> by_cases h2 : j ∈ Y'
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · simp [h1, h2] at hj
  · simp [h1, h2] at hj
  · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

theorem geom_sum_succ (a b n : ℕ) :
    (∑ j : Fin (n + 1), a * b ^ j.val) = b * (∑ j : Fin n, a * b ^ j.val) + a := by
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  have hsum : (∑ i : Fin n, a * (b ^ i.val * b)) = ∑ i : Fin n, b * (a * b ^ i.val) :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  omega

theorem geom15 (h : ℕ) : (∑ j : Fin h, 15 * 16 ^ j.val) + 1 = 16 ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [geom_sum_succ, pow_succ]
    omega

theorem geom13 (h : ℕ) : (∑ j : Fin h, 13 * 14 ^ j.val) + 1 = 14 ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [geom_sum_succ, pow_succ]
    omega

theorem sum_wgt (h : ℕ) (X : Finset (Fin (4 * h + 1))) :
    X.sum (wgt h) = 2 * 16 ^ h * prim h X + sec h X := by
  unfold prim sec
  have hw : X.sum (wgt h) = ∑ i ∈ X, (2 * 16 ^ h * primOf h i + secOf h i) := rfl
  rw [hw, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem p3_primOf_lt {h : ℕ} (i : Fin (4 * h + 1)) (hi : i.val < 4 * h) :
    primOf h i = P (i.val % 4) * 14 ^ (i.val / 4) := by
  simp [primOf, hi]

theorem p3_secOf_lt {h : ℕ} (i : Fin (4 * h + 1)) (hi : i.val < 4 * h) :
    secOf h i = S (i.val % 4) * 16 ^ (i.val / 4) := by
  simp [secOf, hi]

theorem p3_primOf_piv (h : ℕ) : primOf h (piv h) = Dval h := by
  simp [primOf, piv]

theorem p3_secOf_piv (h : ℕ) : secOf h (piv h) = 16 ^ h := by
  simp [secOf, piv]

theorem p3_mem_blk {h : ℕ} (X : Finset (Fin (4 * h + 1))) (j : Fin h) (r : Fin 4) :
    r ∈ blk h X j ↔ ∃ i ∈ X, i.val / 4 = j.val ∧ i.val % 4 = r.val := by
  simp only [blk, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨i, ⟨hiX, hdiv⟩, hmod⟩
    exact ⟨i, hiX, hdiv, congrArg Fin.val hmod⟩
  · rintro ⟨i, hiX, hdiv, hmod⟩
    exact ⟨i, ⟨hiX, hdiv⟩, Fin.ext hmod⟩

theorem p3_sum_fib_prim (h : ℕ) (X : Finset (Fin (4 * h + 1))) (j : Fin h) :
    ∑ i ∈ X.filter (fun i => i.val / 4 = j.val), primOf h i = bprim (blk h X j) * 14 ^ j.val := by
  have hfib : ∀ i ∈ X.filter (fun i => i.val / 4 = j.val), i.val < 4 * h := by
    intro i hi
    have hj := (Finset.mem_filter.mp hi).2
    have := j.isLt
    omega
  have h1 : ∑ i ∈ X.filter (fun i => i.val / 4 = j.val), primOf h i
      = ∑ i ∈ X.filter (fun i => i.val / 4 = j.val), P (i.val % 4) * 14 ^ j.val := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [p3_primOf_lt i (hfib i hi), (Finset.mem_filter.mp hi).2]
  have hinj : Set.InjOn (fun i : Fin (4 * h + 1) => (⟨i.val % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4))
      (X.filter (fun i => i.val / 4 = j.val)) := by
    intro i hi i' hi' hgg
    have hj := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    have hj' := (Finset.mem_filter.mp (Finset.mem_coe.mp hi')).2
    have hmod : i.val % 4 = i'.val % 4 := congrArg Fin.val hgg
    exact Fin.ext (by omega)
  have h2 : bprim (blk h X j) = ∑ i ∈ X.filter (fun i => i.val / 4 = j.val), P (i.val % 4) := by
    rw [bprim, blk, Finset.sum_image hinj]
  rw [h1, ← Finset.sum_mul, h2]

theorem p3_sum_fib_sec (h : ℕ) (X : Finset (Fin (4 * h + 1))) (j : Fin h) :
    ∑ i ∈ X.filter (fun i => i.val / 4 = j.val), secOf h i = bsec (blk h X j) * 16 ^ j.val := by
  have hfib : ∀ i ∈ X.filter (fun i => i.val / 4 = j.val), i.val < 4 * h := by
    intro i hi
    have hj := (Finset.mem_filter.mp hi).2
    have := j.isLt
    omega
  have h1 : ∑ i ∈ X.filter (fun i => i.val / 4 = j.val), secOf h i
      = ∑ i ∈ X.filter (fun i => i.val / 4 = j.val), S (i.val % 4) * 16 ^ j.val := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [p3_secOf_lt i (hfib i hi), (Finset.mem_filter.mp hi).2]
  have hinj : Set.InjOn (fun i : Fin (4 * h + 1) => (⟨i.val % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4))
      (X.filter (fun i => i.val / 4 = j.val)) := by
    intro i hi i' hi' hgg
    have hj := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    have hj' := (Finset.mem_filter.mp (Finset.mem_coe.mp hi')).2
    have hmod : i.val % 4 = i'.val % 4 := congrArg Fin.val hgg
    exact Fin.ext (by omega)
  have h2 : bsec (blk h X j) = ∑ i ∈ X.filter (fun i => i.val / 4 = j.val), S (i.val % 4) := by
    rw [bsec, blk, Finset.sum_image hinj]
  rw [h1, ← Finset.sum_mul, h2]

theorem p3_fib_eq (h : ℕ) (X : Finset (Fin (4 * h + 1))) :
    X.filter (fun i => i.val < 4 * h) =
      (Finset.univ : Finset (Fin h)).biUnion (fun j => X.filter (fun i => i.val / 4 = j.val)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hiX, hlt⟩
    exact ⟨⟨i.val / 4, by omega⟩, hiX, rfl⟩
  · rintro ⟨j, hiX, hj⟩
    exact ⟨hiX, by omega⟩

theorem p3_fib_disj (h : ℕ) (X : Finset (Fin (4 * h + 1))) :
    (↑(Finset.univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint
      (fun j => X.filter (fun i => i.val / 4 = j.val)) := by
  intro j _ j' _ hjj'
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro i hi hi'
  have hj := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hi').2
  exact hjj' (Fin.ext (hj.symm.trans hj'))

theorem p3_prim_piv (h : ℕ) (X : Finset (Fin (4 * h + 1))) :
    ∑ i ∈ X.filter (fun i => ¬ i.val < 4 * h), primOf h i =
      if piv h ∈ X then Dval h else 0 := by
  rw [Finset.sum_filter]
  have hcongr : ∑ i ∈ X, (if ¬ i.val < 4 * h then primOf h i else 0)
      = ∑ i ∈ X, (if i = piv h then Dval h else 0) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hlt : i.val < 4 * h
    · have hne : i ≠ piv h := by
        intro he
        have : (piv h).val < 4 * h := by
          rw [← he]; exact hlt
        simp [piv] at this
      have hnn : ¬ ¬ (i.val < 4 * h) := fun hh => hh hlt
      rw [ite_eq_right hnn, ite_eq_right hne]
    · have heq : i = piv h := by
        apply Fin.ext
        simp only [piv]
        omega
      rw [ite_eq_left hlt, ite_eq_left heq, heq, p3_primOf_piv]
  rw [hcongr, Finset.sum_ite_eq']

theorem p3_sec_piv (h : ℕ) (X : Finset (Fin (4 * h + 1))) :
    ∑ i ∈ X.filter (fun i => ¬ i.val < 4 * h), secOf h i =
      if piv h ∈ X then 16 ^ h else 0 := by
  rw [Finset.sum_filter]
  have hcongr : ∑ i ∈ X, (if ¬ i.val < 4 * h then secOf h i else 0)
      = ∑ i ∈ X, (if i = piv h then 16 ^ h else 0) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hlt : i.val < 4 * h
    · have hne : i ≠ piv h := by
        intro he
        have : (piv h).val < 4 * h := by
          rw [← he]; exact hlt
        simp [piv] at this
      have hnn : ¬ ¬ (i.val < 4 * h) := fun hh => hh hlt
      rw [ite_eq_right hnn, ite_eq_right hne]
    · have heq : i = piv h := by
        apply Fin.ext
        simp only [piv]
        omega
      rw [ite_eq_left hlt, ite_eq_left heq, heq, p3_secOf_piv]
  rw [hcongr, Finset.sum_ite_eq']

theorem prim_eq (h : ℕ) (X : Finset (Fin (4 * h + 1))) :
    prim h X = (∑ j : Fin h, bprim (blk h X j) * 14 ^ j.val) +
      (if piv h ∈ X then Dval h else 0) := by
  unfold prim
  rw [← Finset.sum_filter_add_sum_filter_not X (fun i => i.val < 4 * h) (primOf h),
      p3_prim_piv, p3_fib_eq, Finset.sum_biUnion (p3_fib_disj h X)]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => p3_sum_fib_prim h X j)

theorem sec_eq (h : ℕ) (X : Finset (Fin (4 * h + 1))) :
    sec h X = (∑ j : Fin h, bsec (blk h X j) * 16 ^ j.val) +
      (if piv h ∈ X then 16 ^ h else 0) := by
  unfold sec
  rw [← Finset.sum_filter_add_sum_filter_not X (fun i => i.val < 4 * h) (secOf h),
      p3_sec_piv, p3_fib_eq, Finset.sum_biUnion (p3_fib_disj h X)]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => p3_sum_fib_sec h X j)

theorem sec_lt (h : ℕ) (X : Finset (Fin (4 * h + 1))) : sec h X < 2 * 16 ^ h := by
  rw [sec_eq]
  have hle : ∑ j : Fin h, bsec (blk h X j) * 16 ^ j.val ≤ ∑ j : Fin h, 15 * 16 ^ j.val :=
    Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (bsec_le _))
  have hg := geom15 h
  have hpow : 1 ≤ 16 ^ h := Nat.one_le_pow h 16 (by omega)
  split_ifs
  · omega
  · omega

theorem wgt_pos (h : ℕ) (i : Fin (4 * h + 1)) : 0 < wgt h i := by
  unfold wgt
  by_cases hlt : i.val < 4 * h
  · have h1 : 0 < primOf h i := by
      rw [p3_primOf_lt i hlt]
      exact Nat.mul_pos (by unfold P; split_ifs <;> omega) (Nat.pow_pos (by omega))
    exact Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) h1) _
  · have h1 : 0 < secOf h i := by
      unfold secOf
      rw [ite_eq_right hlt]
      exact Nat.pow_pos (by omega)
    exact Nat.add_pos_right _ h1

theorem sum_wgt_inj (h : ℕ) :
    Function.Injective (fun X : Finset (Fin (4 * h + 1)) => X.sum (wgt h)) := by
  intro X X' hXX'
  change X.sum (wgt h) = X'.sum (wgt h) at hXX'
  rw [sum_wgt, sum_wgt] at hXX'
  have hB : 0 < 2 * 16 ^ h := by positivity
  obtain ⟨_, hsec⟩ := lin_decomp hB (sec_lt h X) (sec_lt h X') hXX'
  have hpiv : ∀ Y : Finset (Fin (4 * h + 1)), piv h ∈ Y ↔ 16 ^ h ≤ sec h Y := by
    intro Y
    rw [sec_eq]
    have hle : ∑ j : Fin h, bsec (blk h Y j) * 16 ^ j.val ≤ ∑ j : Fin h, 15 * 16 ^ j.val :=
      Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (bsec_le _))
    have hg := geom15 h
    have hpow : 1 ≤ 16 ^ h := Nat.one_le_pow h 16 (by omega)
    constructor
    · intro hY
      rw [ite_eq_left hY]
      omega
    · intro hY
      by_contra hY'
      rw [ite_eq_right hY'] at hY
      omega
  have hpivX : piv h ∈ X ↔ piv h ∈ X' := by
    rw [hpiv X, hpiv X', hsec]
  have hsum : ∑ j : Fin h, bsec (blk h X j) * 16 ^ j.val =
      ∑ j : Fin h, bsec (blk h X' j) * 16 ^ j.val := by
    rw [sec_eq, sec_eq] at hsec
    by_cases hX : piv h ∈ X
    · have hX' : piv h ∈ X' := hpivX.mp hX
      rw [ite_eq_left hX, ite_eq_left hX'] at hsec
      omega
    · have hX' : piv h ∉ X' := fun hh => hX (hpivX.mpr hh)
      rw [ite_eq_right hX, ite_eq_right hX'] at hsec
      omega
  have hd := base_inj (b := 16) (n := h) (by omega)
    (fun j => Nat.lt_of_le_of_lt (bsec_le _) (by omega))
    (fun j => Nat.lt_of_le_of_lt (bsec_le _) (by omega)) hsum
  have hblk : ∀ j : Fin h, blk h X j = blk h X' j := fun j => bsec_inj (congrFun hd j)
  ext i
  by_cases hlt : i.val < 4 * h
  · have hmem : ∀ Y : Finset (Fin (4 * h + 1)),
        i ∈ Y ↔ (⟨i.val % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) ∈ blk h Y ⟨i.val / 4, by omega⟩ := by
      intro Y
      rw [p3_mem_blk]
      constructor
      · intro hi
        exact ⟨i, hi, rfl, rfl⟩
      · rintro ⟨i', hi', hdiv, hmod⟩
        simp only at hdiv hmod
        have heq : i' = i := Fin.ext (by omega)
        rwa [heq] at hi'
    rw [hmem X, hmem X', hblk ⟨i.val / 4, by omega⟩]
  · have heq : i = piv h := by
      apply Fin.ext
      simp only [piv]
      omega
    rw [heq]
    exact hpivX

theorem V_zero : V (Fin.elim0 : Fin 0 → Fin 14) = 0 := by
  simp [V]

theorem V_tail {j : ℕ} (T : Fin (j + 1) → Fin 14) : V T = (T 0).val + 14 * V (Fin.tail T) := by
  unfold V
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one]
  have h1 : ∀ i : Fin j, (T i.succ).val * 14 ^ i.succ.val = 14 * ((Fin.tail T i).val * 14 ^ i.val) := by
    intro i
    simp only [Fin.val_succ, pow_succ']
    change (T i.succ).val * (14 * 14 ^ i.val) = 14 * ((T i.succ).val * 14 ^ i.val)
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum]

theorem V_cons {j : ℕ} (t : Fin 14) (T : Fin j → Fin 14) :
    V (cons14 t T) = t.val + 14 * V T := by
  unfold V
  rw [Fin.sum_univ_succ]
  simp only [cons14_zero, Fin.val_zero, pow_zero, mul_one]
  have h1 : ∀ i : Fin j, (cons14 t T i.succ).val * 14 ^ i.succ.val = 14 * ((T i).val * 14 ^ i.val) := by
    intro i
    simp only [cons14_succ, Fin.val_succ, pow_succ']
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum]

theorem Dval_succ (j : ℕ) : Dval (j + 1) = 10 + 14 * Dval j := by
  unfold Dval
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one]
  have h1 : ∀ i : Fin j, 10 * 14 ^ i.succ.val = 14 * (10 * 14 ^ i.val) := by
    intro i
    simp only [Fin.val_succ, pow_succ']
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum]

theorem bsOf_le_one (j : ℕ) (T : Fin j → Fin 14) (c : ℕ) (hc : c ≤ 1) (i : ℕ) :
    bsOf j T c i ≤ 1 := by
  induction j generalizing c i with
  | zero =>
    simp only [bsOf]
    exact hc
  | succ j ih =>
    cases i with
    | zero =>
      rw [bsOf_zero]
      exact hc
    | succ i =>
      rw [bsOf_succ]
      apply ih (c := borrow c (T 0).val) (T := Fin.tail T)
      exact borrow_le_one c (T 0).val

theorem UOf_val (h : ℕ) (T : Fin h → Fin 14) (c : ℕ) (j : Fin h) :
    (UOf h T c j).val = uOf (bsOf h T c j.val) (T j).val := by
  induction h generalizing c with
  | zero =>
    rcases j with ⟨j, hj⟩
    omega
  | succ h ih =>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · have h0 : UOf (h + 1) T c 0 = uFin c (T 0).val := cons14_zero _ _
      rw [h0, Fin.val_zero, bsOf_zero]
      rfl
    · have h1 : UOf (h + 1) T c i.succ = UOf h (Fin.tail T) (borrow c (T 0).val) i :=
        cons14_succ _ _ i
      have h2 : bsOf (h + 1) T c i.succ.val = bsOf h (Fin.tail T) (borrow c (T 0).val) i.val := by
        rw [Fin.val_succ, bsOf_succ]
      rw [h1, h2]
      apply ih

theorem V_UOf (j : ℕ) (T : Fin j → Fin 14) (c : ℕ) (hc : c ≤ 1) :
    V T + bsOf j T c j * 14 ^ j = Dval j + V (UOf j T c) + c := by
  induction j generalizing c with
  | zero =>
    have hV : V T = 0 := by simp [V]
    have hU : V (UOf 0 T c) = 0 := by simp [V, UOf]
    have hD : Dval 0 = 0 := by simp [Dval]
    have hB : bsOf 0 T c 0 = c := rfl
    rw [hV, hU, hD, hB]
    simp
  | succ j ih =>
    let t := (T 0).val
    let T' := Fin.tail T
    let c' := borrow c t
    have hT' : V T = t + 14 * V T' := V_tail T
    have hB : bsOf (j + 1) T c (j + 1) = bsOf j T' c' j := bsOf_succ T c j
    have hD : Dval (j + 1) = 10 + 14 * Dval j := Dval_succ j
    have hU : V (UOf (j + 1) T c) = uOf c t + 14 * V (UOf j T' c') :=
      V_cons (uFin c t) (UOf j T' c')
    have hIH : V T' + bsOf j T' c' j * 14 ^ j = Dval j + V (UOf j T' c') + c' := by
      apply ih (c := c') (T := T')
      exact borrow_le_one c t
    have hspec : t + 14 * c' = 10 + uOf c t + c :=
      uOf_spec ⟨c, by omega⟩ ⟨t, (T 0).isLt⟩
    rw [hT', hB, hD, hU, pow_succ']
    calc t + 14 * V T' + bsOf j T' c' j * (14 * 14 ^ j)
        = t + 14 * (V T' + bsOf j T' c' j * 14 ^ j) := by ring
      _ = t + 14 * (Dval j + V (UOf j T' c') + c') := by rw [hIH]
      _ = (t + 14 * c') + 14 * Dval j + 14 * V (UOf j T' c') := by ring
      _ = 10 + uOf c t + c + 14 * Dval j + 14 * V (UOf j T' c') := by rw [hspec]
      _ = 10 + 14 * Dval j + (uOf c t + 14 * V (UOf j T' c')) + c := by ring

theorem cons14_map_disjoint {j : ℕ} (t t' : Fin 14) (hne : t ≠ t')
    (s s' : Finset (Fin j → Fin 14)) :
    Disjoint (s.map ⟨cons14 t, cons14_injective t⟩)
      (s'.map ⟨cons14 t', cons14_injective t'⟩) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hx'
  apply hne
  have h0 := congrFun hb 0
  simpa [cons14_zero] using h0.symm

theorem card_good (j c : ℕ) : (Good j c).card = cnt j c := by
  induction j generalizing c with
  | zero =>
    simp only [Good, cnt]
    split_ifs <;> simp
  | succ j ih =>
    simp only [Good, cnt]
    rw [Finset.card_biUnion]
    · simp only [Finset.card_map]
      exact Finset.sum_congr rfl (fun t _ => ih (borrow c t.val))
    · intro t _ t' _ hne
      exact cons14_map_disjoint t t' hne _ _

theorem good_sum_okD0 (f : Fin 14 → ℕ) : ∑ t ∈ okD 0, f t = f 0 + f 2 + f 4 + f 10 := by
  simp [okD]
  omega

theorem good_sum_okD1 (f : Fin 14 → ℕ) :
    ∑ t ∈ okD 1, f t = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 11 + f 12 := by
  simp [okD]
  omega

theorem cnt_step0 (j : ℕ) : cnt (j + 1) 0 = 3 * cnt j 1 + cnt j 0 := by
  rw [cnt, good_sum_okD0]
  have a0 : borrow 0 (0 : Fin 14).val = 1 := by decide
  have a2 : borrow 0 (2 : Fin 14).val = 1 := by decide
  have a4 : borrow 0 (4 : Fin 14).val = 1 := by decide
  have a10 : borrow 0 (10 : Fin 14).val = 0 := by decide
  rw [a0, a2, a4, a10]
  omega

theorem cnt_step1 (j : ℕ) : cnt (j + 1) 1 = 6 * cnt j 1 + 2 * cnt j 0 := by
  rw [cnt, good_sum_okD1]
  have a0 : borrow 1 (0 : Fin 14).val = 1 := by decide
  have a1 : borrow 1 (1 : Fin 14).val = 1 := by decide
  have a2 : borrow 1 (2 : Fin 14).val = 1 := by decide
  have a3 : borrow 1 (3 : Fin 14).val = 1 := by decide
  have a4 : borrow 1 (4 : Fin 14).val = 1 := by decide
  have a5 : borrow 1 (5 : Fin 14).val = 1 := by decide
  have a11 : borrow 1 (11 : Fin 14).val = 0 := by decide
  have a12 : borrow 1 (12 : Fin 14).val = 0 := by decide
  rw [a0, a1, a2, a3, a4, a5, a11, a12]
  omega

theorem cnt_succ_closed (j : ℕ) : cnt (j + 1) 0 = 7 ^ j ∧ cnt (j + 1) 1 = 2 * 7 ^ j := by
  induction j with
  | zero =>
    have a : cnt 0 0 = 1 := by simp [cnt]
    have b : cnt 0 1 = 0 := by simp [cnt]
    rw [cnt_step0, cnt_step1, a, b]
    decide
  | succ j ih =>
    obtain ⟨h0, h1⟩ := ih
    constructor
    · rw [cnt_step0, h0, h1, pow_succ]; ring
    · rw [cnt_step1, h0, h1, pow_succ]; ring

theorem cnt_closed (j : ℕ) (hj : 1 ≤ j) : cnt j 0 = 7 ^ (j - 1) ∧ cnt j 1 = 2 * 7 ^ (j - 1) := by
  obtain ⟨h0, h1⟩ := cnt_succ_closed (j - 1)
  have e : j - 1 + 1 = j := by omega
  rw [e] at h0 h1
  exact ⟨h0, h1⟩

theorem good_card (h : ℕ) (hh : 1 ≤ h) : (Good h 0).card = 7 ^ (h - 1) := by
  rw [card_good, (cnt_closed h hh).1]

theorem good_spec (h : ℕ) (c : ℕ) (hc : c ≤ 1) (T : Fin h → Fin 14) (hT : T ∈ Good h c) :
    bsOf h T c h = 0 ∧ ∀ j : Fin h, (T j) ∈ okD (bsOf h T c j.val) := by
  induction h generalizing c with
  | zero =>
    simp only [Good] at hT
    split_ifs at hT with h0
    · subst h0
      refine ⟨?_, fun j => Fin.elim0 j⟩
      simp [bsOf]
    · simp at hT
  | succ h ih =>
    simp only [Good] at hT
    obtain ⟨t, ht, hfib⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨T', hTg, hTeq⟩ := Finset.mem_map.mp hfib
    have hTeq' : T = cons14 t T' := by simpa using hTeq.symm
    subst hTeq'
    have hc' : borrow c t.val ≤ 1 := borrow_le_one c t.val
    obtain ⟨hfin, hall⟩ := ih (borrow c t.val) hc' T' hTg
    refine ⟨?_, ?_⟩
    · rw [bsOf_succ, cons14_tail, cons14_zero]
      exact hfin
    · intro j
      refine Fin.cases ?_ ?_ j
      · rw [cons14_zero, Fin.val_zero, bsOf_zero]
        exact ht
      · intro i
        rw [cons14_succ, Fin.val_succ, bsOf_succ, cons14_tail, cons14_zero]
        exact hall i

theorem good_disj (h : ℕ) (c : ℕ) (hc : c ≤ 1) (T : Fin h → Fin 14) (hT : T ∈ Good h c)
    (j : Fin h) : Disjoint (maxrep (T j).val) (minrep (UOf h T c j).val) := by
  obtain ⟨_, hall⟩ := good_spec h c hc T hT
  have hb : bsOf h T c j.val < 2 := by
    have := bsOf_le_one h T c hc j.val
    omega
  rw [UOf_val]
  exact (okD_iff ⟨bsOf h T c j.val, hb⟩ (T j)).mpr (hall j)

theorem p6_mem_emb {h : ℕ} (j : Fin h) (S : Finset (Fin 4)) (i : Fin (4 * h + 1)) :
    i ∈ emb h j S ↔ i.val / 4 = j.val ∧
      (⟨i.val % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) ∈ S := by
  simp only [emb, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr4 : r.val < 4 := r.isLt
    refine ⟨by dsimp; omega, ?_⟩
    have he : (⟨(4 * j.val + r.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = r := by
      apply Fin.ext; dsimp; omega
    rw [he]; exact hr
  · rintro ⟨hdiv, hr⟩
    refine ⟨⟨i.val % 4, Nat.mod_lt _ (by omega)⟩, hr, ?_⟩
    apply Fin.ext; dsimp; omega

theorem p6_blk_biUnion {h : ℕ} (F : Fin h → Finset (Fin 4)) (j : Fin h) :
    blk h (Finset.univ.biUnion (fun j' => emb h j' (F j'))) j = F j := by
  ext r
  rw [p3_mem_blk]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, p6_mem_emb]
  constructor
  · rintro ⟨i, ⟨j', hdiv', hr'⟩, hdiv, hmod⟩
    have hjj' : j' = j := Fin.ext (hdiv'.symm.trans hdiv)
    subst hjj'
    have he : (⟨i.val % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = r := Fin.ext hmod
    rwa [he] at hr'
  · intro hr
    have hr4 : r.val < 4 := r.isLt
    refine ⟨⟨4 * j.val + r.val, by omega⟩, ⟨j, by dsimp; omega, ?_⟩, by dsimp; omega, ?_⟩
    · have he : (⟨(4 * j.val + r.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = r := by
        apply Fin.ext; dsimp; omega
      rw [he]; exact hr
    · dsimp; omega

theorem p6_blk_AOf (h : ℕ) (T : Fin h → Fin 14) (j : Fin h) :
    blk h (AOf h T) j = maxrep (T j).val :=
  p6_blk_biUnion (fun j' => maxrep (T j').val) j

theorem p6_blk_insert (h : ℕ) (a : Fin (4 * h + 1)) (s : Finset (Fin (4 * h + 1))) (j : Fin h)
    (ha : a.val / 4 ≠ j.val) : blk h (insert a s) j = blk h s j := by
  unfold blk
  rw [Finset.filter_insert, ite_eq_right ha]

theorem p6_piv_div (h : ℕ) (j : Fin h) : (piv h).val / 4 ≠ j.val := by
  have hv : (piv h).val = 4 * h := rfl
  rw [hv]
  have hj : j.val < h := j.isLt
  omega

theorem p6_blk_BOf (h : ℕ) (T : Fin h → Fin 14) (j : Fin h) :
    blk h (BOf h T) j = minrep (UOf h T 0 j).val := by
  unfold BOf
  rw [p6_blk_insert h (piv h) _ j (p6_piv_div h j)]
  exact p6_blk_biUnion (fun j' => minrep (UOf h T 0 j').val) j

theorem p6_piv_not_mem_AOf (h : ℕ) (T : Fin h → Fin 14) : piv h ∉ AOf h T := by
  simp only [AOf, Finset.mem_biUnion, Finset.mem_univ, true_and, p6_mem_emb]
  rintro ⟨j, hdiv, _⟩
  exact p6_piv_div h j hdiv

theorem p6_piv_mem_BOf (h : ℕ) (T : Fin h → Fin 14) : piv h ∈ BOf h T :=
  Finset.mem_insert_self _ _

theorem prim_AOf (h : ℕ) (T : Fin h → Fin 14) : prim h (AOf h T) = V T := by
  rw [prim_eq]
  simp only [p6_blk_AOf, p6_piv_not_mem_AOf, ite_false, add_zero]
  unfold V
  exact Finset.sum_congr rfl (fun j _ => by rw [maxrep_prim (T j)])

theorem sec_AOf (h : ℕ) (T : Fin h → Fin 14) :
    sec h (AOf h T) = ∑ j : Fin h, bsec (maxrep (T j).val) * 16 ^ j.val := by
  rw [sec_eq]
  simp only [p6_blk_AOf, p6_piv_not_mem_AOf, ite_false, add_zero]

theorem prim_BOf (h : ℕ) (T : Fin h → Fin 14) :
    prim h (BOf h T) = Dval h + V (UOf h T 0) := by
  rw [prim_eq]
  simp only [p6_blk_BOf, p6_piv_mem_BOf, ite_true]
  have hsum : ∑ j : Fin h, bprim (minrep (UOf h T 0 j).val) * 14 ^ j.val = V (UOf h T 0) := by
    unfold V
    exact Finset.sum_congr rfl (fun j _ => by rw [minrep_prim (UOf h T 0 j)])
  omega

theorem sec_BOf (h : ℕ) (T : Fin h → Fin 14) :
    sec h (BOf h T) = 16 ^ h + ∑ j : Fin h, bsec (minrep (UOf h T 0 j).val) * 16 ^ j.val := by
  rw [sec_eq]
  simp only [p6_blk_BOf, p6_piv_mem_BOf, ite_true]
  omega

theorem sec_AOf_lt (h : ℕ) (T : Fin h → Fin 14) : sec h (AOf h T) < 16 ^ h := by
  rw [sec_AOf]
  have hle : ∑ j : Fin h, bsec (maxrep (T j).val) * 16 ^ j.val ≤ ∑ j : Fin h, 15 * 16 ^ j.val :=
    Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (bsec_le _))
  have hg := geom15 h
  omega

theorem sec_BOf_lt (h : ℕ) (T : Fin h → Fin 14) : sec h (BOf h T) < 2 * 16 ^ h :=
  sec_lt h (BOf h T)

theorem AOf_BOf_disjoint (h : ℕ) (T : Fin h → Fin 14) (hT : T ∈ Good h 0) :
    Disjoint (AOf h T) (BOf h T) := by
  rw [Finset.disjoint_left]
  intro i hi hB
  simp only [AOf, BOf, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
    p6_mem_emb] at hi hB
  rcases hi with ⟨j, hdiv, hr⟩
  rcases hB with rfl | ⟨j', hdiv', hr'⟩
  · exact p6_piv_div h j hdiv
  · have hjj : j' = j := Fin.ext (hdiv'.symm.trans hdiv)
    rw [hjj] at hr'
    exact Finset.disjoint_left.mp (good_disj h 0 (by omega) T hT j) hr hr'

theorem p6_V_UOf (h : ℕ) (T : Fin h → Fin 14) (hT : T ∈ Good h 0) :
    V T = Dval h + V (UOf h T 0) := by
  have h1 := V_UOf h T 0 (by omega)
  rw [(good_spec h 0 (by omega) T hT).1, zero_mul] at h1
  omega

theorem AOf_lt_BOf (h : ℕ) (T : Fin h → Fin 14) (hT : T ∈ Good h 0) :
    (AOf h T).sum (wgt h) < (BOf h T).sum (wgt h) := by
  have hV : V T = Dval h + V (UOf h T 0) := p6_V_UOf h T hT
  have hA : (AOf h T).sum (wgt h) = 2 * 16 ^ h * (Dval h + V (UOf h T 0)) + sec h (AOf h T) := by
    rw [sum_wgt, prim_AOf, hV]
  have hB : (BOf h T).sum (wgt h) = 2 * 16 ^ h * (Dval h + V (UOf h T 0)) + sec h (BOf h T) := by
    rw [sum_wgt, prim_BOf]
  have h1 : sec h (AOf h T) < 16 ^ h := sec_AOf_lt h T
  have h2 := sec_BOf h T
  rw [hA, hB]
  omega

theorem AOf_inj (h : ℕ) : Function.Injective (AOf h) := by
  intro T T' hTT'
  have hV : V T = V T' := by
    calc V T = prim h (AOf h T) := (prim_AOf h T).symm
      _ = prim h (AOf h T') := by rw [hTT']
      _ = V T' := prim_AOf h T'
  have hV' : (∑ j : Fin h, (T j).val * 14 ^ j.val) = ∑ j : Fin h, (T' j).val * 14 ^ j.val := hV
  have hd := base_inj (b := 14) (n := h) (by omega)
    (fun j => (T j).isLt) (fun j => (T' j).isLt) hV'
  funext j
  exact Fin.ext (congrFun hd j)

theorem adjacency (h : ℕ) (T : Fin h → Fin 14) (hT : T ∈ Good h 0) (X : Finset (Fin (4 * h + 1))) :
    (AOf h T).sum (wgt h) < X.sum (wgt h) → (BOf h T).sum (wgt h) ≤ X.sum (wgt h) := by
  intro hlt
  have hV : V T = Dval h + V (UOf h T 0) := p6_V_UOf h T hT
  have hPA : prim h (AOf h T) = Dval h + V (UOf h T 0) := (prim_AOf h T).trans hV
  have hPB : prim h (BOf h T) = Dval h + V (UOf h T 0) := prim_BOf h T
  rw [sum_wgt, sum_wgt] at hlt
  rw [sum_wgt, sum_wgt, hPB]
  rw [hPA] at hlt
  have hsA : sec h (AOf h T) < 16 ^ h := sec_AOf_lt h T
  have hsB : sec h (BOf h T) < 2 * 16 ^ h := sec_BOf_lt h T
  have hsX : sec h X < 2 * 16 ^ h := sec_lt h X
  by_cases h1 : prim h X < Dval h + V (UOf h T 0)
  · exfalso
    have hmul : 2 * 16 ^ h * prim h X + 2 * 16 ^ h ≤
        2 * 16 ^ h * (Dval h + V (UOf h T 0)) := by
      calc 2 * 16 ^ h * prim h X + 2 * 16 ^ h = 2 * 16 ^ h * (prim h X + 1) := by ring
        _ ≤ 2 * 16 ^ h * (Dval h + V (UOf h T 0)) := Nat.mul_le_mul_left _ (by omega)
    omega
  · by_cases h2 : Dval h + V (UOf h T 0) < prim h X
    · have hmul : 2 * 16 ^ h * (Dval h + V (UOf h T 0)) + 2 * 16 ^ h ≤
          2 * 16 ^ h * prim h X := by
        calc 2 * 16 ^ h * (Dval h + V (UOf h T 0)) + 2 * 16 ^ h
            = 2 * 16 ^ h * (Dval h + V (UOf h T 0) + 1) := by ring
          _ ≤ 2 * 16 ^ h * prim h X := Nat.mul_le_mul_left _ (by omega)
      omega
    · have hpeq : prim h X = Dval h + V (UOf h T 0) := by omega
      rw [hpeq] at hlt ⊢
      by_cases hpiv : piv h ∈ X
      · have hprimX := prim_eq h X
        rw [ite_eq_left hpiv] at hprimX
        have hpeq' : prim h X = V T := by rw [hpeq, hV]
        have hsum : ∑ j : Fin h, bprim (blk h X j) * 14 ^ j.val = V (UOf h T 0) := by omega
        have hsum' : (∑ j : Fin h, bprim (blk h X j) * 14 ^ j.val) =
            ∑ j : Fin h, (UOf h T 0 j).val * 14 ^ j.val := hsum
        have hd := base_inj (b := 14) (n := h) (by omega)
          (fun j => Nat.lt_of_le_of_lt (bprim_le _) (by omega))
          (fun j => (UOf h T 0 j).isLt) hsum'
        have hsec : ∀ j : Fin h, bsec (minrep (UOf h T 0 j).val) ≤ bsec (blk h X j) :=
          fun j => minrep_min (UOf h T 0 j) (blk h X j) (congrFun hd j)
        have hle : ∑ j : Fin h, bsec (minrep (UOf h T 0 j).val) * 16 ^ j.val ≤
            ∑ j : Fin h, bsec (blk h X j) * 16 ^ j.val :=
          Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (hsec j))
        have hsecX := sec_eq h X
        rw [ite_eq_left hpiv] at hsecX
        have hsecB := sec_BOf h T
        omega
      · have hprimX := prim_eq h X
        rw [ite_eq_right hpiv, add_zero] at hprimX
        have hpeq' : prim h X = V T := by rw [hpeq, hV]
        have hsum : ∑ j : Fin h, bprim (blk h X j) * 14 ^ j.val = V T := by omega
        have hsum' : (∑ j : Fin h, bprim (blk h X j) * 14 ^ j.val) =
            ∑ j : Fin h, (T j).val * 14 ^ j.val := hsum
        have hd := base_inj (b := 14) (n := h) (by omega)
          (fun j => Nat.lt_of_le_of_lt (bprim_le _) (by omega))
          (fun j => (T j).isLt) hsum'
        have hsec : ∀ j : Fin h, bsec (blk h X j) ≤ bsec (maxrep (T j).val) :=
          fun j => maxrep_max (T j) (blk h X j) (congrFun hd j)
        have hle : ∑ j : Fin h, bsec (blk h X j) * 16 ^ j.val ≤
            ∑ j : Fin h, bsec (maxrep (T j).val) * 16 ^ j.val :=
          Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (hsec j))
        have hsecX := sec_eq h X
        rw [ite_eq_right hpiv, add_zero] at hsecX
        have hsecA := sec_AOf h T
        omega

theorem core (h : ℕ) (hh : 2 ≤ h) :
    ∃ (w : Fin (4 * h + 1) → ℕ) (F G : Fin (7 ^ (h - 1)) → Finset (Fin (4 * h + 1))),
      (∀ i, 0 < w i) ∧ Function.Injective (fun X : Finset (Fin (4 * h + 1)) => X.sum w) ∧
      Function.Injective F ∧ ∀ i, Disjoint (F i) (G i) ∧ (F i).sum w < (G i).sum w ∧
        ∀ X : Finset (Fin (4 * h + 1)), (F i).sum w < X.sum w → (G i).sum w ≤ X.sum w := by
  have hcard : (Good h 0).card = 7 ^ (h - 1) := good_card h (by omega)
  let e : ↥(Good h 0) ≃ Fin (7 ^ (h - 1)) := Finset.equivFinOfCardEq hcard
  refine ⟨wgt h, fun i => AOf h (e.symm i).val, fun i => BOf h (e.symm i).val,
    wgt_pos h, sum_wgt_inj h, ?_, ?_⟩
  · intro i j hij
    have hT : (e.symm i).val = (e.symm j).val := AOf_inj h hij
    exact e.symm.injective (Subtype.ext hT)
  · intro i
    have hT : (e.symm i).val ∈ Good h 0 := (e.symm i).property
    exact ⟨AOf_BOf_disjoint h _ hT, AOf_lt_BOf h _ hT, adjacency h _ hT⟩

theorem pad {k₀ k m : ℕ} (hk : k₀ ≤ k) (w : Fin k₀ → ℕ) (F G : Fin m → Finset (Fin k₀))
    (hw : ∀ i, 0 < w i)
    (hinj : Function.Injective (fun X : Finset (Fin k₀) => X.sum w))
    (hF : Function.Injective F)
    (hFG : ∀ i, Disjoint (F i) (G i))
    (hlt : ∀ i, (F i).sum w < (G i).sum w)
    (hadj : ∀ (i : Fin m) (X : Finset (Fin k₀)), (F i).sum w < X.sum w → (G i).sum w ≤ X.sum w) :
    ∃ (w' : Fin k → ℕ) (F' G' : Fin m → Finset (Fin k)),
      (∀ i, 0 < w' i) ∧ Function.Injective (fun X : Finset (Fin k) => X.sum w') ∧
      Function.Injective F' ∧ ∀ i, Disjoint (F' i) (G' i) ∧ (F' i).sum w' < (G' i).sum w' ∧
        ∀ X : Finset (Fin k), (F' i).sum w' < X.sum w' → (G' i).sum w' ≤ X.sum w' := by
  let B : ℕ := (∑ i : Fin k₀, w i) + 1
  have hB : 0 < B := Nat.succ_pos _
  let w' : Fin k → ℕ := fun i => if h : i.val < k₀ then w ⟨i.val, h⟩ else B * 2 ^ (i.val - k₀)
  let e : Fin k₀ ↪ Fin k :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by
      have hv := congrArg (fun x : Fin k => x.val) h
      dsimp at hv
      exact hv)⟩
  let e₂ : Fin (k - k₀) ↪ Fin k :=
    ⟨fun j => ⟨j.val + k₀, by omega⟩, fun a b h => Fin.ext (by
      have hv := congrArg (fun x : Fin k => x.val) h
      dsimp at hv
      omega)⟩
  let F' : Fin m → Finset (Fin k) := fun i => (F i).map e
  let G' : Fin m → Finset (Fin k) := fun i => (G i).map e
  have hwe : ∀ j : Fin k₀, w' (e j) = w j := by
    intro j
    change (if h : j.val < k₀ then w ⟨j.val, h⟩ else B * 2 ^ (j.val - k₀)) = w j
    rw [dite_eq_left j.isLt]
  have hw₂ : ∀ j : Fin (k - k₀), w' (e₂ j) = B * 2 ^ j.val := by
    intro j
    change (if h : j.val + k₀ < k₀ then w ⟨j.val + k₀, h⟩ else B * 2 ^ (j.val + k₀ - k₀)) =
      B * 2 ^ j.val
    rw [dite_eq_right (by omega)]
    have hsub : j.val + k₀ - k₀ = j.val := by omega
    rw [hsub]
  have hsumF : ∀ i, (F' i).sum w' = (F i).sum w := by
    intro i
    dsimp only [F']
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun j _ => hwe j)
  have hsumG : ∀ i, (G' i).sum w' = (G i).sum w := by
    intro i
    dsimp only [G']
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun j _ => hwe j)
  let loOf : Finset (Fin k) → Finset (Fin k₀) := fun X => Finset.univ.filter (fun j => e j ∈ X)
  let hiOf : Finset (Fin k) → Finset (Fin (k - k₀)) := fun X => Finset.univ.filter (fun j => e₂ j ∈ X)
  have hmem_lo : ∀ (X : Finset (Fin k)) (j : Fin k₀), j ∈ loOf X ↔ e j ∈ X := by
    intro X j
    change j ∈ Finset.univ.filter (fun j : Fin k₀ => e j ∈ X) ↔ e j ∈ X
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ j, h⟩⟩
  have hmem_hi : ∀ (X : Finset (Fin k)) (j : Fin (k - k₀)), j ∈ hiOf X ↔ e₂ j ∈ X := by
    intro X j
    change j ∈ Finset.univ.filter (fun j : Fin (k - k₀) => e₂ j ∈ X) ↔ e₂ j ∈ X
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ j, h⟩⟩
  have hfilt_lo : ∀ X : Finset (Fin k),
      X.filter (fun i : Fin k => i.val < k₀) = (loOf X).map e := by
    intro X
    ext x
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨hx, hlt⟩
      exact ⟨⟨x.val, hlt⟩, (hmem_lo X _).mpr hx, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(hmem_lo X a).mp ha, a.isLt⟩
  have hfilt_hi : ∀ X : Finset (Fin k),
      X.filter (fun i : Fin k => ¬ i.val < k₀) = (hiOf X).map e₂ := by
    intro X
    ext x
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨hx, hlt⟩
      have heq : e₂ ⟨x.val - k₀, by omega⟩ = x := by
        apply Fin.ext
        have hv : (e₂ ⟨x.val - k₀, by omega⟩ : Fin k).val = x.val - k₀ + k₀ := rfl
        omega
      refine ⟨⟨x.val - k₀, by omega⟩, ?_, heq⟩
      rw [hmem_hi, heq]
      exact hx
    · rintro ⟨a, ha, rfl⟩
      refine ⟨(hmem_hi X a).mp ha, ?_⟩
      show ¬ (a.val + k₀ < k₀)
      omega
  have hdecomp : ∀ X : Finset (Fin k),
      X.sum w' = (loOf X).sum w + B * (hiOf X).sum (fun j => 2 ^ j.val) := by
    intro X
    rw [← Finset.sum_filter_add_sum_filter_not X (fun i : Fin k => i.val < k₀) w']
    rw [hfilt_lo X, hfilt_hi X, Finset.sum_map, Finset.sum_map]
    simp only [hwe, hw₂]
    rw [← Finset.mul_sum]
  refine ⟨w', F', G', ?_, ?_, ?_, ?_⟩
  · intro i
    change 0 < (if h : i.val < k₀ then w ⟨i.val, h⟩ else B * 2 ^ (i.val - k₀))
    split_ifs with h
    · exact hw ⟨i.val, h⟩
    · exact Nat.mul_pos hB (Nat.pow_pos (by omega))
  · intro X X' hXX'
    have hEq : (loOf X).sum w + B * (hiOf X).sum (fun j => 2 ^ j.val) =
        (loOf X').sum w + B * (hiOf X').sum (fun j => 2 ^ j.val) := by
      rw [← hdecomp X, ← hdecomp X']
      exact hXX'
    have hlo_lt : (loOf X).sum w < B := by
      have h1 : (loOf X).sum w ≤ ∑ i : Fin k₀, w i :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      calc (loOf X).sum w ≤ ∑ i : Fin k₀, w i := h1
        _ < (∑ i : Fin k₀, w i) + 1 := Nat.lt_succ_self _
        _ = B := rfl
    have hlo_lt' : (loOf X').sum w < B := by
      have h1 : (loOf X').sum w ≤ ∑ i : Fin k₀, w i :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      calc (loOf X').sum w ≤ ∑ i : Fin k₀, w i := h1
        _ < (∑ i : Fin k₀, w i) + 1 := Nat.lt_succ_self _
        _ = B := rfl
    have hEq' : B * (hiOf X).sum (fun j => 2 ^ j.val) + (loOf X).sum w =
        B * (hiOf X').sum (fun j => 2 ^ j.val) + (loOf X').sum w :=
      (Nat.add_comm _ _).trans (hEq.trans (Nat.add_comm _ _))
    obtain ⟨hpad, hbase⟩ := lin_decomp hB hlo_lt hlo_lt' hEq'
    have hlo_eq : loOf X = loOf X' := hinj hbase
    have hhi_eq : hiOf X = hiOf X' := finset_pow_inj (b := 2) (by omega) hpad
    have hX : X = (loOf X).map e ∪ (hiOf X).map e₂ := by
      rw [← hfilt_lo X, ← hfilt_hi X, Finset.filter_union_filter_not_eq]
    have hX' : X' = (loOf X').map e ∪ (hiOf X').map e₂ := by
      rw [← hfilt_lo X', ← hfilt_hi X', Finset.filter_union_filter_not_eq]
    rw [hX, hX', hlo_eq, hhi_eq]
  · intro i i' h
    exact hF (Finset.map_injective e h)
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx hy
      simp only [F', G', Finset.mem_map] at hx hy
      obtain ⟨a, ha, hax⟩ := hx
      obtain ⟨b, hb, hbx⟩ := hy
      have hab : a = b := e.injective (hax.trans hbx.symm)
      subst hab
      exact Finset.disjoint_left.mp (hFG i) ha hb
    · rw [hsumF i, hsumG i]
      exact hlt i
    · intro X hX
      by_cases h : ∃ j ∈ X, k₀ ≤ j.val
      · obtain ⟨j, hj, hjk⟩ := h
        have h1 : w' j ≤ X.sum w' := Finset.single_le_sum (fun x _ => Nat.zero_le (w' x)) hj
        have h2 : B ≤ w' j := by
          change B ≤ (if h' : j.val < k₀ then w ⟨j.val, h'⟩ else B * 2 ^ (j.val - k₀))
          rw [dite_eq_right (by omega)]
          exact Nat.le_mul_of_pos_right B (Nat.pow_pos (by omega))
        have h3 : (G i).sum w < B := by
          have h3' : (G i).sum w ≤ ∑ x : Fin k₀, w x :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          calc (G i).sum w ≤ ∑ x : Fin k₀, w x := h3'
            _ < (∑ x : Fin k₀, w x) + 1 := Nat.lt_succ_self _
            _ = B := rfl
        have h5 : (G' i).sum w' = (G i).sum w := hsumG i
        omega
      · have h' : ∀ j ∈ X, j.val < k₀ := by
          intro j hj
          by_contra hlt
          exact h ⟨j, hj, Nat.le_of_not_lt hlt⟩
        have hXf : X = X.filter (fun i : Fin k => i.val < k₀) := by
          ext x
          simp only [Finset.mem_filter]
          exact ⟨fun hx => ⟨hx, h' x hx⟩, fun hx => hx.1⟩
        have hXsum : X.sum w' = (loOf X).sum w := by
          calc X.sum w' = (X.filter (fun i : Fin k => i.val < k₀)).sum w' :=
                congrArg (fun s : Finset (Fin k) => s.sum w') hXf
            _ = ((loOf X).map e).sum w' := by rw [hfilt_lo X]
            _ = (loOf X).sum w := by
                rw [Finset.sum_map]
                exact Finset.sum_congr rfl (fun j _ => hwe j)
        have h1 : (F i).sum w < (loOf X).sum w := by
          rw [hsumF i] at hX
          omega
        have h2 := hadj i (loOf X) h1
        rw [hsumG i, hXsum]
        exact h2

theorem goal : (
  ∀ k : ℕ, 9 ≤ k → let m := 7 ^ ((k - 1) / 4 - 1)
    ∃ (w : Fin k → ℕ) (F G : Fin m → Finset (Fin k)),
      (∀ i, 0 < w i) ∧ Function.Injective (fun S : Finset (Fin k) => S.sum w) ∧
      Function.Injective F ∧ ∀ i, Disjoint (F i) (G i) ∧ (F i).sum w < (G i).sum w ∧
        ∀ S : Finset (Fin k), (F i).sum w < S.sum w → (G i).sum w ≤ S.sum w
) := by
  intro k hk
  dsimp only
  set h := (k - 1) / 4
  have hh : 2 ≤ h := by omega
  have hk0 : 4 * h + 1 ≤ k := by omega
  obtain ⟨w, F, G, hw, hinj, hF, hFG⟩ := core h hh
  obtain ⟨w', F', G', hw', hinj', hF', hFG'⟩ :=
    pad hk0 w F G hw hinj hF (fun i => (hFG i).1) (fun i => (hFG i).2.1)
      (fun i X hX => (hFG i).2.2 X hX)
  exact ⟨w', F', G', hw', hinj', hF', hFG'⟩

end T
end

namespace P1100Handoff

noncomputable def tauPerp (n : ℕ) : ℕ :=
  letI := Classical.propDecidable
  (Finset.univ.filter fun i : Fin (n.divisors.card - 1) =>
    Nat.Coprime (Nat.nth (fun x => x ∣ n) i.val) (Nat.nth (fun x => x ∣ n) (i.val + 1))).card

noncomputable def g (k : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ n : ℕ, Squarefree n ∧ n.primeFactors.card = k ∧ tauPerp n = t}

def WeightFamily : Prop :=
  ∀ k : ℕ, 9 ≤ k → let m := 7 ^ ((k - 1) / 4 - 1)
    ∃ (w : Fin k → ℕ) (F G : Fin m → Finset (Fin k)),
      (∀ i, 0 < w i) ∧ Function.Injective (fun S : Finset (Fin k) => S.sum w) ∧
      Function.Injective F ∧ ∀ i, Disjoint (F i) (G i) ∧ (F i).sum w < (G i).sum w ∧
        ∀ S : Finset (Fin k), (F i).sum w < S.sum w → (G i).sum w ≤ S.sum w

def BertrandSubsetOrder : Prop :=
  ∀ (k : ℕ) (w : Fin k → ℕ), (∀ i, 0 < w i) →
    Function.Injective (fun S : Finset (Fin k) => S.sum w) →
    ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ Function.Injective p ∧
      ∀ S T : Finset (Fin k), S.sum w < T.sum w → S.prod p < T.prod p

def PrimeProductGapsToRank : Prop :=
  ∀ (k m : ℕ) (p : Fin k → ℕ) (F G : Fin m → Finset (Fin k)),
    (∀ i, (p i).Prime) → Function.Injective p → Function.Injective F →
    (∀ i, Disjoint (F i) (G i) ∧ (F i).prod p < (G i).prod p ∧
      ∀ S : Finset (Fin k), (F i).prod p < S.prod p → (G i).prod p ≤ S.prod p) →
    m ≤ g k

def RationalBase : Prop :=
  ∃ q : ℚ, 0 < q ∧ q + 1 < q ^ 2 ∧
    ∀ᶠ k : ℕ in Filter.atTop, (q : ℝ) ^ k < (g k : ℝ)

def Root : Prop :=
  ∃ r : ℝ, (1 + Real.sqrt 5) / 2 < r ∧ ∀ᶠ k : ℕ in Filter.atTop, r ^ k < (g k : ℝ)

private theorem eventually_pow_lt_count :
    ∀ᶠ k : ℕ in Filter.atTop, (13 / 8 : ℝ) ^ k < (7 : ℝ) ^ ((k - 1) / 4 - 1) := by
  let q : ℝ := 13 / 8
  let a : ℝ := q ^ 4 / 7
  have hq : 1 ≤ q := by norm_num [q]
  have ha0 : 0 ≤ a := by norm_num [a, q]
  have ha1 : a < 1 := by norm_num [a, q]
  have hq8 : 0 < q ^ 8 := by positivity
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hq8) ha1
  filter_upwards [Filter.eventually_ge_atTop (4 * D + 9)] with k hk
  let d := (k - 1) / 4 - 1
  have hd : D ≤ d := by dsimp [d]; omega
  have hkd : k ≤ 8 + 4 * d := by dsimp [d]; omega
  have had : a ^ d < (q ^ 8)⁻¹ :=
    (pow_le_pow_of_le_one ha0 ha1.le hd).trans_lt hD
  have hsmall : q ^ 8 * a ^ d < 1 := by
    simpa only [mul_inv_cancel₀ hq8.ne'] using mul_lt_mul_of_pos_left had hq8
  have h7 : 0 < (7 : ℝ) ^ d := by positivity
  calc
    q ^ k ≤ q ^ (8 + 4 * d) := pow_le_pow_right₀ hq hkd
    _ = q ^ 8 * (q ^ 4) ^ d := by rw [pow_add, pow_mul]
    _ = (q ^ 8 * a ^ d) * 7 ^ d := by rw [mul_assoc, ← mul_pow, show a * 7 = q ^ 4 by simp [a]]
    _ < 7 ^ d := by simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall h7

theorem rational_base_above_phi (weights : WeightFamily) (bertrand : BertrandSubsetOrder)
    (rank : PrimeProductGapsToRank) : RationalBase := by
  refine ⟨13 / 8, by norm_num, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 9, eventually_pow_lt_count] with k hk hpow
  let m : ℕ := 7 ^ ((k - 1) / 4 - 1)
  obtain ⟨w, F, G, hw, hinj, hF, hFG⟩ := weights k hk
  obtain ⟨p, hp, hpinj, horder⟩ := bertrand k w hw hinj
  have hm : m ≤ g k := rank k m p F G hp hpinj hF (by
    intro i
    obtain ⟨hdisj, hlt, hgap⟩ := hFG i
    refine ⟨hdisj, horder _ _ hlt, ?_⟩
    intro S hprod
    have hsum : (F i).sum w < S.sum w := by
      rcases lt_trichotomy ((F i).sum w) (S.sum w) with h | h | h
      · exact h
      · rw [hinj h] at hprod
        exact (lt_irrefl _ hprod).elim
      · exact ((horder _ _ h).not_gt hprod).elim
    rcases (hgap S hsum).lt_or_eq with h | h
    · exact (horder _ _ h).le
    · rw [hinj h])
  have hcast : (m : ℝ) ≤ (g k : ℝ) := by exact_mod_cast hm
  have hpow' : (13 / 8 : ℝ) ^ k < (m : ℝ) := by simpa [m] using hpow
  simpa using hpow'.trans_le hcast

theorem compose (weights : WeightFamily) (bertrand : BertrandSubsetOrder)
    (rank : PrimeProductGapsToRank) (lift : RationalBase → Root) : Root :=
  lift (rational_base_above_phi weights bertrand rank)


private theorem bertrandSubsetOrder : BertrandSubsetOrder := by
  classical
  intro k w hw hinj
  let B : ℕ := 2 ^ k + 1
  have h2 : 0 < 2 ^ k := by positivity
  have hB : 1 < B := by dsimp [B]; omega
  choose p hp hlo hhi using fun i : Fin k =>
    Nat.exists_prime_lt_and_le_two_mul (B ^ w i) (pow_ne_zero _ (by omega))
  have horder (S T : Finset (Fin k)) (hst : S.sum w < T.sum w) :
      S.prod p < T.prod p := by
    calc
      S.prod p ≤ ∏ i ∈ S, 2 * B ^ w i :=
        Finset.prod_le_prod fun i _ => hhi i
      _ = 2 ^ S.card * B ^ S.sum w := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      _ ≤ 2 ^ k * B ^ S.sum w :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega)
          (by simpa using Finset.card_le_univ S))
      _ < B ^ (S.sum w + 1) := by
        rw [pow_succ']
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
      _ ≤ B ^ T.sum w := Nat.pow_le_pow_right (by omega) (by omega)
      _ = ∏ i ∈ T, B ^ w i := (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ T.prod p := Finset.prod_le_prod fun i _ => (hlo i).le
  refine ⟨p, hp, ?_, horder⟩
  intro i j heq
  have hwEq : w i = w j := by
    rcases lt_trichotomy (w i) (w j) with h | h | h
    · have h' := horder {i} {j} (by simpa using h)
      simp [heq] at h'
    · exact h
    · have h' := horder {j} {i} (by simpa using h)
      simp [heq] at h'
  have hi : ({i} : Finset (Fin k)) = {j} := hinj (by simpa using hwEq)
  simpa using hi

private theorem squarefreeDivisorsBound {n : ℕ} (hn : Squarefree n) :
    n.divisors.card ≤ 2 ^ n.primeFactors.card := by
  classical
  have hsub : n.divisors ⊆ n.primeFactors.powerset.image (fun S => S.prod id) := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    exact Finset.mem_image.mpr
      ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn.ne_zero),
        Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd hdvd)⟩
  calc
    n.divisors.card ≤ _ := Finset.card_le_card hsub
    _ ≤ n.primeFactors.powerset.card := Finset.card_image_le
    _ = _ := Finset.card_powerset _

private theorem tauPerpLeG {n k : ℕ} (hn : Squarefree n) (hk : n.primeFactors.card = k) :
    tauPerp n ≤ g k := by
  apply le_csSup
  · refine ⟨2 ^ k, ?_⟩
    rintro t ⟨d, hd, hdk, rfl⟩
    have hbound : tauPerp d ≤ d.divisors.card - 1 := by
      unfold tauPerp
      let adjacent : Fin (d.divisors.card - 1) → Prop := fun i =>
        Nat.Coprime (Nat.nth (fun x => x ∣ d) i.val) (Nat.nth (fun x => x ∣ d) (i.val + 1))
      calc
        _ ≤ (Finset.univ : Finset (Fin (d.divisors.card - 1))).card :=
          @Finset.card_filter_le _ Finset.univ adjacent (fun i => Classical.propDecidable (adjacent i))
        _ = _ := by simp
    exact hbound.trans ((Nat.sub_le _ _).trans (hdk ▸ squarefreeDivisorsBound hd))
  · exact ⟨n, hn, hk, rfl⟩

private theorem primeProductGapsToRank : PrimeProductGapsToRank := by
  classical
  intro k m p F G hp hpinj hF hgap
  let E : Finset (Fin k) → ℕ := fun S => S.prod p
  let n : ℕ := E Finset.univ
  have hpf (S : Finset (Fin k)) : (E S).primeFactors = S.image p := by
    have himage : (S.image p).prod id = E S := Finset.prod_image (fun _ _ _ _ h => hpinj h)
    rw [← himage]
    exact Nat.primeFactors_prod (fun j hj => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
      exact hp i)
  have hn : Squarefree n := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i _ j _ hij
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hp i) (hp j)).mpr (hpinj.ne hij))
    · exact fun i _ => (hp i).squarefree
  have hncard : n.primeFactors.card = k := by
    simp [n, hpf, Finset.card_image_of_injective _ hpinj]
  have hEinj : Function.Injective E := by
    intro S T hst
    have hi : S.image p = T.image p := by rw [← hpf S, ← hpf T, hst]
    ext i
    simpa only [Finset.mem_image, hpinj.eq_iff, exists_eq_right] using
      show p i ∈ S.image p ↔ p i ∈ T.image p from hi ▸ Iff.rfl
  have hEdvd (S : Finset (Fin k)) : E S ∣ n :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  have hdvdE (d : ℕ) (hd : d ∣ n) : ∃ S, E S = d := by
    let S : Finset (Fin k) := Finset.univ.filter fun i => p i ∈ d.primeFactors
    have himg : S.image p = d.primeFactors := by
      ext q
      constructor
      · intro hq
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
        exact (Finset.mem_filter.mp hi).2
      · intro hq
        have hq' := Nat.primeFactors_mono hd hn.ne_zero hq
        rw [show n = E Finset.univ from rfl, hpf] at hq'
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq'
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
    refine ⟨S, ?_⟩
    have hprod : (S.image p).prod id = E S := Finset.prod_image (fun _ _ _ _ h => hpinj h)
    rw [← hprod, himg]
    exact Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd hd)
  let D : ℕ → Prop := fun d => d ∣ n
  have hD : (Set.ofPred D).Finite := (n.divisors.finite_toSet).subset
    (fun _ hx => Nat.mem_divisors.mpr ⟨hx, hn.ne_zero⟩)
  have hDcard : hD.toFinset.card = n.divisors.card := by
    congr 1
    ext d
    simp [D, Nat.mem_divisors, hn.ne_zero]
  have hrank (i : Fin m) : ∃ j : ℕ, j < n.divisors.card - 1 ∧
      Nat.nth D j = E (F i) ∧ Nat.nth D (j + 1) = E (G i) := by
    have hFmem : D (E (F i)) := hEdvd _
    have hGmem : D (E (G i)) := hEdvd _
    obtain ⟨a, ha, hFa⟩ := Nat.exists_lt_card_nth_eq (p := D) hFmem
    obtain ⟨b, hb, hGb⟩ := Nat.exists_lt_card_nth_eq (p := D) hGmem
    have hab : a < b := by
      apply Nat.lt_of_nth_lt_nth_of_lt_card hD _ (ha hD)
      rw [hFa, hGb]
      exact (hgap i).2.1
    have hab' : b = a + 1 := by
      by_contra hne
      have hlt : a + 1 < b := by omega
      have hx := Nat.nth_mem_of_lt_card hD (hlt.trans (hb hD))
      obtain ⟨S, hS⟩ := hdvdE _ hx
      have hxlo := Nat.nth_lt_nth_of_lt_card hD (Nat.lt_succ_self a) (hlt.trans (hb hD))
      have hxhi := Nat.nth_lt_nth_of_lt_card hD hlt (hb hD)
      rw [hFa, ← hS] at hxlo
      rw [hGb, ← hS] at hxhi
      exact (hgap i).2.2 S hxlo |>.not_gt hxhi
    have hbCard := hb hD
    exact ⟨a, by omega, hFa, hab' ▸ hGb⟩
  choose j hj hFa hGb using hrank
  let adjacent : Fin (n.divisors.card - 1) → Prop := fun i =>
    Nat.Coprime (Nat.nth D i.val) (Nat.nth D (i.val + 1))
  let C := @Finset.filter _ adjacent (fun i => Classical.propDecidable (adjacent i)) Finset.univ
  have hcop (i : Fin m) : Nat.Coprime (E (F i)) (E (G i)) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro a ha
    apply Nat.coprime_prod_right_iff.mpr
    intro b hb
    apply (Nat.coprime_primes (hp a) (hp b)).mpr
    intro heq
    obtain rfl := hpinj heq
    exact Finset.disjoint_left.mp (hgap i).1 ha hb
  let f : Fin m → C := fun i =>
    ⟨⟨j i, hj i⟩, (@Finset.mem_filter _ adjacent (fun x => Classical.propDecidable (adjacent x)) _ _).mpr
      ⟨Finset.mem_univ _, by
      change Nat.Coprime (Nat.nth D (j i)) (Nat.nth D (j i + 1))
      rw [hFa i, hGb i]
      exact hcop i⟩⟩
  have hfinj : Function.Injective f := by
    intro a b heq
    have hidx : j a = j b := congrArg (fun i : C => i.val.val) heq
    apply hF
    apply hEinj
    rw [← hFa a, ← hFa b, hidx]
  have hcount : m ≤ tauPerp n := by
    change m ≤ C.card
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f hfinj
  exact hcount.trans (tauPerpLeG hn hncard)

private theorem rationalBaseLift : RationalBase → Root := by
  rintro ⟨q, hq, hpoly, hevent⟩
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpolyR : (q : ℝ) + 1 < (q : ℝ) ^ 2 := by exact_mod_cast hpoly
  have hq1 : (1 : ℝ) < (q : ℝ) := by
    by_contra! h
    nlinarith [mul_nonneg hqR.le (sub_nonneg.mpr h)]
  have hs : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨q, ?_, hevent⟩
  by_contra! h
  have hle : 2 * (q : ℝ) - 1 ≤ Real.sqrt 5 := by linarith
  have hpos : 0 ≤ Real.sqrt 5 + (2 * (q : ℝ) - 1) := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) hpos]

theorem complete : Root :=
  compose T.goal bertrandSubsetOrder primeProductGapsToRank rationalBaseLift

end P1100Handoff

theorem Conjectures.Erdos.P1100 :
(
letI := Classical.propDecidable;
let tauPerp (n : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (n.divisors.card - 1) =>
    Nat.Coprime (Nat.nth (fun x => x ∣ n) i.val) (Nat.nth (fun x => x ∣ n) (i.val + 1))).card;
let g (k : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ n : ℕ, Squarefree n ∧ n.primeFactors.card = k ∧ tauPerp n = t};
∃ r : ℝ, (1 + Real.sqrt 5) / 2 < r ∧ ∀ᶠ k : ℕ in Filter.atTop, r ^ k < (g k : ℝ)
) :=
  P1100Handoff.complete
