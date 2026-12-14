import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.AlgebraCyclicB

namespace PrimeAP.FactorCyclo3
open Finset Polynomial PrimePowerAP PrimePowerAP.ClassProduct PrimePowerAP.IntegerMixer
open PrimeAP.Group3 PrimeAP.Cyclo3

-- ============================================================================
-- Karatsuba polynomial multiplication mod (size q * 2^bits) for primDiv 23, 40
-- ============================================================================

def kaddM (M x y : ℕ) : ℕ :=
  force3 (Nat.add x y) fun s => if M ≤ s then Nat.sub s M else s

def ksubM (M x y : ℕ) : ℕ :=
  if y ≤ x then Nat.sub x y else Nat.sub (Nat.add x M) y

def kzipAddRaw : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => force3 (Nat.add x y) fun s => s :: kzipAddRaw xs ys

def kzipAddM (M : ℕ) : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => force3 (kaddM M x y) fun s => s :: kzipAddM M xs ys

def kzipSubM (M : ℕ) : List ℕ → List ℕ → List ℕ
  | [], [] => []
  | xs, [] => xs
  | [], y :: ys => force3 (ksubM M 0 y) fun s => s :: kzipSubM M [] ys
  | x :: xs, y :: ys => force3 (ksubM M x y) fun s => s :: kzipSubM M xs ys

def kaddShiftM (M : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => kzipAddM M xs ys
  | k + 1, [], ys => 0 :: kaddShiftM M k [] ys
  | k + 1, x :: xs, ys => x :: kaddShiftM M k xs ys

def karatGo (bits c M : ℕ) (sq : Bool) : ℕ → List ℕ → List ℕ → List ℕ
  | _, [], _ => []
  | _, _, [] => []
  | _, [a0], [b0] => [mulResidue3 bits c a0 b0]
  | _, [a0, a1], [b0, b1] =>
    force3 (mulResidue3 bits c a0 b0) fun p0 =>
    force3 (mulResidue3 bits c a1 b1) fun p2 =>
    force3 (Nat.add a0 a1) fun sa =>
    force3 (if sq then sa else Nat.add b0 b1) fun sb =>
    force3 (mulResidue3 bits c sa sb) fun pm =>
    force3 (ksubM M (ksubM M pm p0) p2) fun p1 =>
      [p0, p1, p2]
  | _, [a0, a1, a2], [b0, b1, b2] =>
    force3 (mulResidue3 bits c a0 b0) fun p0 =>
    force3 (mulResidue3 bits c a1 b1) fun p1 =>
    force3 (mulResidue3 bits c a2 b2) fun p2 =>
    force3 (Nat.add a0 a1) fun sa01 =>
    force3 (if sq then sa01 else Nat.add b0 b1) fun sb01 =>
    force3 (mulResidue3 bits c sa01 sb01) fun q01 =>
    force3 (Nat.add a0 a2) fun sa02 =>
    force3 (if sq then sa02 else Nat.add b0 b2) fun sb02 =>
    force3 (mulResidue3 bits c sa02 sb02) fun q02 =>
    force3 (Nat.add a1 a2) fun sa12 =>
    force3 (if sq then sa12 else Nat.add b1 b2) fun sb12 =>
    force3 (mulResidue3 bits c sa12 sb12) fun q12 =>
    force3 (ksubM M (ksubM M q01 p0) p1) fun c1 =>
    force3 (kaddM M (ksubM M (ksubM M q02 p0) p2) p1) fun c2 =>
    force3 (ksubM M (ksubM M q12 p1) p2) fun c3 =>
      [p0, c1, c2, c3, p2]
  | 0, _, _ => []
  | fuel + 1, xs, ys =>
    let n := xs.length
    let m := (n + 1) / 2
    let a0 := xs.take m
    let a1 := xs.drop m
    let b0 := ys.take m
    let b1 := ys.drop m
    let p0 := karatGo bits c M sq fuel a0 b0
    let p2 := karatGo bits c M sq fuel a1 b1
    let sa := kzipAddRaw a0 a1
    let sb := if sq then sa else kzipAddRaw b0 b1
    let pm := karatGo bits c M sq fuel sa sb
    let mid := kzipSubM M (kzipSubM M pm p0) p2
    kaddShiftM M (2 * m) (kaddShiftM M m p0 mid) p2

def modPhi23 (M : ℕ) (cs : List ℕ) : List ℕ :=
  let c22 := IntegerMachine.read cs 22
  collectForce (fun r =>
    force3 (kaddM M (IntegerMachine.read cs r) (IntegerMachine.read cs (r + 23))) fun s =>
      ksubM M s c22) 22 []

def modPhi40 (M : ℕ) (cs : List ℕ) : List ℕ :=
  collectForce (fun r =>
    let a := IntegerMachine.read cs r
    let b := IntegerMachine.read cs (16 + Nat.mod r 4)
    let c := IntegerMachine.read cs (20 + r)
    let ab := if Nat.beq (Nat.mod (r / 4) 2) 1 then kaddM M a b else ksubM M a b
    force3 ab fun s => ksubM M s c) 16 []

def cut3 (m bits x : ℕ) : ℕ :=
  let M := Nat.shiftLeft m bits
  if Nat.blt x M then x else Nat.mod x M

theorem cut3_eq (m bits x : ℕ) : cut3 m bits x = FactorMachine.cut m bits x := by
  unfold cut3 FactorMachine.cut
  dsimp only
  change (if Nat.blt x (m <<< bits) then x else x % (m <<< bits)) =
    if x >>> bits < m then x else IntegerMachine.residue bits m x
  rw [Nat.shiftLeft_eq, residue_eq_mod, Nat.shiftRight_eq_div_pow]
  by_cases h : x < m * 2 ^ bits
  · have hb : Nat.blt x (m * 2 ^ bits) = true := Nat.blt_eq.mpr h
    have hd : x / 2 ^ bits < m := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos bits)).mpr h
    simp only [hb, ite_true, hd]
  · have hb : Nat.blt x (m * 2 ^ bits) = false := by
      cases hblt : Nat.blt x (m * 2 ^ bits) with
      | false => rfl
      | true => exact (h (Nat.blt_eq.mp hblt)).elim
    have hd : ¬ x / 2 ^ bits < m := fun hlt => h ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos bits)).mp hlt)
    simp only [hb, Bool.false_eq_true, ite_false, hd]

def diff3 (m bits a b : ℕ) : ℕ :=
  if Nat.ble b a then
    cut3 m bits (Nat.sub a b)
  else
    force3 (cut3 m bits (Nat.sub b a)) fun r =>
      if Nat.beq r 0 then 0 else Nat.sub (Nat.shiftLeft m bits) r

theorem diff3_eq (m bits a b : ℕ) : diff3 m bits a b = TraceMachine.difference m bits a b := by
  unfold diff3 TraceMachine.difference
  by_cases h : b ≤ a
  · have hb : Nat.ble b a = true := Nat.ble_eq.mpr h
    simp only [hb, ite_true, h, cut3_eq]
  · have hb : Nat.ble b a = false := by
      cases hble : Nat.ble b a with
      | false => rfl
      | true => exact (h (Nat.ble_eq.mp hble)).elim
    simp only [hb, Bool.false_eq_true, ite_false, h, force3_eq, IntegerMachine.force_eq, cut3_eq]
    by_cases hr : FactorMachine.cut m bits (Nat.sub b a) = 0
    · simp only [hr, ite_true]; rfl
    · have hbeq : Nat.beq (FactorMachine.cut m bits (Nat.sub b a)) 0 = false := by
        cases hq : Nat.beq (FactorMachine.cut m bits (Nat.sub b a)) 0 with
        | false => rfl
        | true => exact (hr (Nat.eq_of_beq_eq_true hq)).elim
      simp only [hbeq, Bool.false_eq_true, ite_false, hr]

def totient3 : ℕ → ℕ
  | 1 => 1 | 3 => 2 | 4 => 2 | 5 => 4 | 7 => 6 | 8 => 4 | 9 => 6
  | 11 => 10 | 12 => 4 | 15 => 8 | 16 => 8 | 20 => 8 | 21 => 12
  | 23 => 22 | 28 => 12 | 36 => 12 | 40 => 16
  | n => n.totient

theorem totient3_eq {d : ℕ} (hd : PrimDiv3 d) : totient3 d = d.totient := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

def initCoordFast3 (q d r : ℕ) (c1 : ℕ → ℕ) : ℕ :=
  match initCoordAux d r c1 (size q) 0 0 with
  | (p, n) => diff3 (size q) (bits3 q 1) p n

theorem initCoordFast3_eq (q d r : ℕ) (c1 : ℕ → ℕ) :
    initCoordFast3 q d r c1 = initCoord3 q d r c1 := by
  unfold initCoordFast3 initCoord3
  cases initCoordAux d r c1 (size q) 0 0 with
  | mk p n => exact diff3_eq _ _ _ _

def initLayerFast3 (q : ℕ) (c1 : ℕ → ℕ) (d : ℕ) : List ℕ :=
  collectForce (fun r => initCoordFast3 q d r c1) (totient3 (primDiv d)) []

theorem initLayerFast3_eq {q d : ℕ} (hm : Good q) (hd : d ∣ size q) (c1 : ℕ → ℕ) :
    initLayerFast3 q c1 d = initLayer3 q c1 d := by
  unfold initLayerFast3 initLayer3
  rw [totient3_eq (primDiv_spec hm hd).1]
  have hfn : (fun r => initCoordFast3 q d r c1) = (fun r => initCoord3 q d r c1) := by
    funext r; exact initCoordFast3_eq q d r c1
  rw [hfn]

def mulLayerKarat23 (q k : ℕ) (sq : Bool) (u v : ℕ → ℕ) : List ℕ :=
  let bits := bits3 q k
  let c := size q
  let M := Nat.shiftLeft c bits
  let xc := collectForce (fun i => cut3 c bits (u i)) 22 []
  let yc := if sq then xc else collectForce (fun i => cut3 c bits (v i)) 22 []
  modPhi23 M (karatGo bits c M sq 3 xc yc)

def mulLayerKarat40 (q k : ℕ) (sq : Bool) (u v : ℕ → ℕ) : List ℕ :=
  let bits := bits3 q k
  let c := size q
  let M := Nat.shiftLeft c bits
  let xc := collectForce (fun i => cut3 c bits (u i)) 16 []
  let yc := if sq then xc else collectForce (fun i => cut3 c bits (v i)) 16 []
  modPhi40 M (karatGo bits c M sq 3 xc yc)

private theorem kaddM_lt {M x y : ℕ} (hx : x < M) (hy : y < M) : kaddM M x y < M := by
  unfold kaddM; rw [force3_eq]
  change (if M ≤ x + y then x + y - M else x + y) < M
  split_ifs <;> omega

private theorem kaddM_mod (M x y : ℕ) :
    (kaddM M x y : ℤ) ≡ (x : ℤ) + (y : ℤ) [ZMOD (M : ℤ)] := by
  unfold kaddM; rw [force3_eq]
  change ((if M ≤ x + y then x + y - M else x + y : ℕ) : ℤ) ≡ (x : ℤ) + (y : ℤ) [ZMOD (M : ℤ)]
  split_ifs with h
  · rw [Nat.cast_sub h, Nat.cast_add]
    exact Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
  · rw [Nat.cast_add]

private theorem ksubM_lt {M x y : ℕ} (hx : x < M) (hy : y < M) : ksubM M x y < M := by
  unfold ksubM
  change (if y ≤ x then x - y else x + M - y) < M
  split_ifs <;> omega

private theorem ksubM_mod {M x y : ℕ} (hy : y ≤ x + M) :
    (ksubM M x y : ℤ) ≡ (x : ℤ) - (y : ℤ) [ZMOD (M : ℤ)] := by
  unfold ksubM
  change ((if y ≤ x then x - y else x + M - y : ℕ) : ℤ) ≡ (x : ℤ) - (y : ℤ) [ZMOD (M : ℤ)]
  split_ifs with h
  · rw [Nat.cast_sub h]
  · rw [Nat.cast_sub hy, Nat.cast_add]
    exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩

private theorem kmulM_lt {bits c : ℕ} (hc : 0 < c) (x y : ℕ) :
    mulResidue3 bits c x y < c * 2 ^ bits := by
  rw [mulResidue3_eq, residue_eq_mod]
  exact Nat.mod_lt _ (Nat.mul_pos hc (Nat.two_pow_pos bits))

private theorem kmulM_mod (bits c x y : ℕ) :
    (mulResidue3 bits c x y : ℤ) ≡ (x : ℤ) * (y : ℤ) [ZMOD ((c * 2 ^ bits : ℕ) : ℤ)] := by
  rw [mulResidue3_eq, residue_eq_mod, ← Nat.cast_mul]
  exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq (x * y) (c * 2 ^ bits))

private theorem read_lt_of_all {M : ℕ} (hM : 0 < M) {xs : List ℕ} (hxs : ∀ x ∈ xs, x < M) (i : ℕ) :
    IntegerMachine.read xs i < M := by
  unfold IntegerMachine.read
  cases h : xs[i]? with
  | none => exact hM
  | some v => exact hxs v (List.mem_of_getElem? h)

private theorem read_eq_zero_of_ge {xs : List ℕ} {i : ℕ} (hi : xs.length ≤ i) :
    IntegerMachine.read xs i = 0 := by
  unfold IntegerMachine.read
  rw [List.getElem?_eq_none hi]
  rfl

private noncomputable def listPoly : List ℕ → ℤ[X]
  | [] => 0
  | x :: xs => C (x : ℤ) + X * listPoly xs

private theorem listPoly_coeff (xs : List ℕ) (i : ℕ) :
    (listPoly xs).coeff i = (IntegerMachine.read xs i : ℤ) := by
  induction xs generalizing i with
  | nil => simp [listPoly, IntegerMachine.read]
  | cons x xs ih =>
    cases i with
    | zero => simp [listPoly, IntegerMachine.read]
    | succ i => simp [listPoly, IntegerMachine.read, Polynomial.coeff_X_mul, ih]

private def PolyModEq (M : ℕ) (p q : ℤ[X]) : Prop :=
  ∀ i, p.coeff i ≡ q.coeff i [ZMOD (M : ℤ)]

private theorem pme_refl (M : ℕ) (p : ℤ[X]) : PolyModEq M p p := fun _ => Int.ModEq.rfl
private theorem pme_symm {M : ℕ} {p q : ℤ[X]} (h : PolyModEq M p q) : PolyModEq M q p :=
  fun i => (h i).symm
private theorem pme_trans {M : ℕ} {p q r : ℤ[X]} (h1 : PolyModEq M p q) (h2 : PolyModEq M q r) :
    PolyModEq M p r := fun i => (h1 i).trans (h2 i)
private theorem pme_add {M : ℕ} {p1 q1 p2 q2 : ℤ[X]} (h1 : PolyModEq M p1 q1) (h2 : PolyModEq M p2 q2) :
    PolyModEq M (p1 + p2) (q1 + q2) := fun i => by
  simp only [Polynomial.coeff_add]; exact (h1 i).add (h2 i)
private theorem pme_sub {M : ℕ} {p1 q1 p2 q2 : ℤ[X]} (h1 : PolyModEq M p1 q1) (h2 : PolyModEq M p2 q2) :
    PolyModEq M (p1 - p2) (q1 - q2) := fun i => by
  simp only [Polynomial.coeff_sub]; exact (h1 i).sub (h2 i)
private theorem pme_X_mul {M : ℕ} {p q : ℤ[X]} (h : PolyModEq M p q) :
    PolyModEq M (X * p) (X * q) := fun i => by
  cases i with
  | zero => simp
  | succ i => simp only [Polynomial.coeff_X_mul]; exact h i
private theorem pme_X_pow_mul {M : ℕ} (k : ℕ) {p q : ℤ[X]} (h : PolyModEq M p q) :
    PolyModEq M (X ^ k * p) (X ^ k * q) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ', mul_assoc, mul_assoc]; exact pme_X_mul ih
private theorem pme_C_add_X_mul {M : ℕ} {a b : ℤ} {p q : ℤ[X]}
    (hab : a ≡ b [ZMOD (M : ℤ)]) (hpq : PolyModEq M p q) :
    PolyModEq M (C a + X * p) (C b + X * q) := fun i => by
  cases i with
  | zero => simpa using hab
  | succ i => simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]; exact hpq i

private theorem listPoly_take_drop (xs : List ℕ) (m : ℕ) :
    listPoly xs = listPoly (xs.take m) + X ^ m * listPoly (xs.drop m) := by
  induction m generalizing xs with
  | zero => simp [listPoly]
  | succ m ih =>
    cases xs with
    | nil => simp [listPoly]
    | cons x xs =>
      simp only [List.take_succ_cons, List.drop_succ_cons, listPoly]
      rw [ih xs, pow_succ']
      ring

private theorem kzipAddRaw_spec (xs ys : List ℕ) :
    (kzipAddRaw xs ys).length = max xs.length ys.length ∧
    listPoly (kzipAddRaw xs ys) = listPoly xs + listPoly ys := by
  induction xs generalizing ys with
  | nil => simp [kzipAddRaw, listPoly]
  | cons x xs ih =>
    cases ys with
    | nil => simp [kzipAddRaw, listPoly]
    | cons y ys =>
      obtain ⟨hl, hp⟩ := ih ys
      rw [kzipAddRaw, force3_eq]
      refine ⟨by simp [hl, Nat.succ_max_succ], ?_⟩
      simp only [listPoly, hp]
      change C ((x + y : ℕ) : ℤ) + X * (listPoly xs + listPoly ys) = _
      rw [Nat.cast_add, map_add]; ring

private theorem kzipAddM_spec (M : ℕ) (xs ys : List ℕ)
    (hx : ∀ x ∈ xs, x < M) (hy : ∀ y ∈ ys, y < M) :
    (∀ z ∈ kzipAddM M xs ys, z < M) ∧
    PolyModEq M (listPoly (kzipAddM M xs ys)) (listPoly xs + listPoly ys) := by
  induction xs generalizing ys with
  | nil =>
    refine ⟨hy, ?_⟩
    simp only [kzipAddM, listPoly, zero_add]
    exact pme_refl M _
  | cons x xs ih =>
    cases ys with
    | nil =>
      refine ⟨hx, ?_⟩
      simp only [kzipAddM, listPoly, add_zero]
      exact pme_refl M _
    | cons y ys =>
      have hx0 : x < M := hx x List.mem_cons_self
      have hy0 : y < M := hy y List.mem_cons_self
      obtain ⟨hlt, hp⟩ := ih ys (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun b hb => hy b (List.mem_cons_of_mem _ hb))
      rw [kzipAddM, force3_eq]
      refine ⟨fun z hz => ?_, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hmem
        · exact kaddM_lt hx0 hy0
        · exact hlt z hmem
      · simp only [listPoly]
        have hrhs : (C (x : ℤ) + X * listPoly xs) + (C (y : ℤ) + X * listPoly ys) =
            C ((x : ℤ) + (y : ℤ)) + X * (listPoly xs + listPoly ys) := by rw [map_add]; ring
        rw [hrhs]
        exact pme_C_add_X_mul (kaddM_mod M x y) hp

private theorem kzipSubM_spec (M : ℕ) (hM : 0 < M) (xs ys : List ℕ)
    (hx : ∀ x ∈ xs, x < M) (hy : ∀ y ∈ ys, y < M) :
    (∀ z ∈ kzipSubM M xs ys, z < M) ∧
    PolyModEq M (listPoly (kzipSubM M xs ys)) (listPoly xs - listPoly ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil =>
      refine ⟨fun _ h => by simp [kzipSubM] at h, ?_⟩
      simp only [kzipSubM, listPoly, sub_self]
      exact pme_refl M _
    | cons y ys ihy =>
      have hy0 : y < M := hy y List.mem_cons_self
      obtain ⟨hlt, hp⟩ := ihy (fun b hb => hy b (List.mem_cons_of_mem _ hb))
      rw [kzipSubM, force3_eq]
      refine ⟨fun z hz => ?_, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hmem
        · exact ksubM_lt hM hy0
        · exact hlt z hmem
      · simp only [listPoly] at hp ⊢
        have hrhs : (0 : ℤ[X]) - (C (y : ℤ) + X * listPoly ys) =
            C ((0 : ℤ) - (y : ℤ)) + X * (0 - listPoly ys) := by rw [map_sub, map_zero]; ring
        rw [hrhs]
        exact pme_C_add_X_mul (ksubM_mod (by omega)) hp
  | cons x xs ih =>
    cases ys with
    | nil =>
      refine ⟨hx, ?_⟩
      simp only [kzipSubM, listPoly, sub_zero]
      exact pme_refl M _
    | cons y ys =>
      have hx0 : x < M := hx x List.mem_cons_self
      have hy0 : y < M := hy y List.mem_cons_self
      obtain ⟨hlt, hp⟩ := ih ys (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun b hb => hy b (List.mem_cons_of_mem _ hb))
      rw [kzipSubM, force3_eq]
      refine ⟨fun z hz => ?_, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hmem
        · exact ksubM_lt hx0 hy0
        · exact hlt z hmem
      · simp only [listPoly]
        have hrhs : (C (x : ℤ) + X * listPoly xs) - (C (y : ℤ) + X * listPoly ys) =
            C ((x : ℤ) - (y : ℤ)) + X * (listPoly xs - listPoly ys) := by rw [map_sub]; ring
        rw [hrhs]
        exact pme_C_add_X_mul (ksubM_mod (by omega)) hp

private theorem kaddShiftM_spec (M : ℕ) (hM : 0 < M) (k : ℕ) (xs ys : List ℕ)
    (hx : ∀ x ∈ xs, x < M) (hy : ∀ y ∈ ys, y < M) :
    (∀ z ∈ kaddShiftM M k xs ys, z < M) ∧
    PolyModEq M (listPoly (kaddShiftM M k xs ys)) (listPoly xs + X ^ k * listPoly ys) := by
  induction k generalizing xs with
  | zero =>
    simpa [kaddShiftM] using kzipAddM_spec M xs ys hx hy
  | succ k ih =>
    cases xs with
    | nil =>
      obtain ⟨hlt, hp⟩ := ih [] (fun _ h => by simp at h)
      refine ⟨fun z hz => ?_, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hmem
        · exact hM
        · exact hlt z hmem
      · simp only [kaddShiftM, listPoly, Nat.cast_zero, map_zero, zero_add] at hp ⊢
        rw [pow_succ', mul_assoc]
        exact pme_X_mul hp
    | cons x xs =>
      have hx0 : x < M := hx x List.mem_cons_self
      obtain ⟨hlt, hp⟩ := ih xs (fun a ha => hx a (List.mem_cons_of_mem _ ha))
      refine ⟨fun z hz => ?_, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hmem
        · exact hx0
        · exact hlt z hmem
      · simp only [kaddShiftM, listPoly]
        have hrhs : (C (x : ℤ) + X * listPoly xs) + X ^ (k + 1) * listPoly ys =
            C (x : ℤ) + X * (listPoly xs + X ^ k * listPoly ys) := by rw [pow_succ']; ring
        rw [hrhs]
        exact pme_C_add_X_mul Int.ModEq.rfl hp

private theorem karat2_spec (bits c : ℕ) (hc : 0 < c) (sq : Bool) (a0 a1 b0 b1 : ℕ)
    (hsame : sq = true → a0 = b0 ∧ a1 = b1) :
    let M := Nat.shiftLeft c bits
    let res := karatGo bits c M sq 0 [a0, a1] [b0, b1]
    (∀ z ∈ res, z < c * 2 ^ bits) ∧
    PolyModEq (c * 2 ^ bits) (listPoly res) (listPoly [a0, a1] * listPoly [b0, b1]) := by
  dsimp only
  have hMeq : Nat.shiftLeft c bits = c * 2 ^ bits := Nat.shiftLeft_eq c bits
  rw [karatGo, force3_eq, force3_eq, force3_eq, force3_eq, force3_eq, force3_eq, hMeq]
  set M := c * 2 ^ bits
  have hsb : (if sq = true then Nat.add a0 a1 else Nat.add b0 b1) = Nat.add b0 b1 := by
    cases sq with
    | false => rfl
    | true => obtain ⟨rfl, rfl⟩ := hsame rfl; rfl
  rw [hsb]
  set p0 := mulResidue3 bits c a0 b0
  set p2 := mulResidue3 bits c a1 b1
  set pm := mulResidue3 bits c (Nat.add a0 a1) (Nat.add b0 b1)
  have hp0lt : p0 < M := kmulM_lt hc a0 b0
  have hp2lt : p2 < M := kmulM_lt hc a1 b1
  have hpmlt : pm < M := kmulM_lt hc _ _
  have hp0m : (p0 : ℤ) ≡ (a0 : ℤ) * (b0 : ℤ) [ZMOD (M : ℤ)] := kmulM_mod bits c a0 b0
  have hp2m : (p2 : ℤ) ≡ (a1 : ℤ) * (b1 : ℤ) [ZMOD (M : ℤ)] := kmulM_mod bits c a1 b1
  have hpmm : (pm : ℤ) ≡ ((a0 : ℤ) + (a1 : ℤ)) * ((b0 : ℤ) + (b1 : ℤ)) [ZMOD (M : ℤ)] := by
    have h := kmulM_mod bits c (Nat.add a0 a1) (Nat.add b0 b1)
    change (pm : ℤ) ≡ ((a0 + a1 : ℕ) : ℤ) * ((b0 + b1 : ℕ) : ℤ) [ZMOD (M : ℤ)] at h
    rw [Nat.cast_add, Nat.cast_add] at h
    exact h
  have hp1lt : ksubM M (ksubM M pm p0) p2 < M := ksubM_lt (ksubM_lt hpmlt hp0lt) hp2lt
  have hp1m : (ksubM M (ksubM M pm p0) p2 : ℤ) ≡ (a0 : ℤ) * (b1 : ℤ) + (a1 : ℤ) * (b0 : ℤ) [ZMOD (M : ℤ)] := by
    have h1 := ksubM_mod (M := M) (x := ksubM M pm p0) (y := p2) (by omega)
    have h2 := ksubM_mod (M := M) (x := pm) (y := p0) (by omega)
    have h3 : (pm : ℤ) - (p0 : ℤ) - (p2 : ℤ) ≡
        ((a0 : ℤ) + (a1 : ℤ)) * ((b0 : ℤ) + (b1 : ℤ)) - (a0 : ℤ) * (b0 : ℤ) - (a1 : ℤ) * (b1 : ℤ) [ZMOD (M : ℤ)] :=
      (hpmm.sub hp0m).sub hp2m
    have hring : ((a0 : ℤ) + (a1 : ℤ)) * ((b0 : ℤ) + (b1 : ℤ)) - (a0 : ℤ) * (b0 : ℤ) - (a1 : ℤ) * (b1 : ℤ) =
        (a0 : ℤ) * (b1 : ℤ) + (a1 : ℤ) * (b0 : ℤ) := by ring
    exact h1.trans ((h2.sub Int.ModEq.rfl).trans (hring ▸ h3))
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  · have hprod : listPoly [a0, a1] * listPoly [b0, b1] =
        C ((a0 : ℤ) * (b0 : ℤ)) + X * (C ((a0 : ℤ) * (b1 : ℤ) + (a1 : ℤ) * (b0 : ℤ)) +
          X * (C ((a1 : ℤ) * (b1 : ℤ)) + X * 0)) := by
      simp only [listPoly, map_mul, map_add]; ring
    rw [hprod]
    simp only [listPoly]
    exact pme_C_add_X_mul hp0m (pme_C_add_X_mul hp1m (pme_C_add_X_mul hp2m (pme_refl M 0)))

private theorem karat3_spec (bits c : ℕ) (hc : 0 < c) (sq : Bool) (a0 a1 a2 b0 b1 b2 : ℕ)
    (hsame : sq = true → a0 = b0 ∧ a1 = b1 ∧ a2 = b2) :
    let M := Nat.shiftLeft c bits
    let res := karatGo bits c M sq 0 [a0, a1, a2] [b0, b1, b2]
    (∀ z ∈ res, z < c * 2 ^ bits) ∧
    PolyModEq (c * 2 ^ bits) (listPoly res) (listPoly [a0, a1, a2] * listPoly [b0, b1, b2]) := by
  dsimp only
  have hMeq : Nat.shiftLeft c bits = c * 2 ^ bits := Nat.shiftLeft_eq c bits
  rw [karatGo]
  simp only [force3_eq, hMeq]
  set M := c * 2 ^ bits
  have hsb01 : (if sq = true then Nat.add a0 a1 else Nat.add b0 b1) = Nat.add b0 b1 := by
    cases sq with | false => rfl | true => obtain ⟨rfl, rfl, _⟩ := hsame rfl; rfl
  have hsb02 : (if sq = true then Nat.add a0 a2 else Nat.add b0 b2) = Nat.add b0 b2 := by
    cases sq with | false => rfl | true => obtain ⟨rfl, _, rfl⟩ := hsame rfl; rfl
  have hsb12 : (if sq = true then Nat.add a1 a2 else Nat.add b1 b2) = Nat.add b1 b2 := by
    cases sq with | false => rfl | true => obtain ⟨_, rfl, rfl⟩ := hsame rfl; rfl
  rw [hsb01, hsb02, hsb12]
  set p0 := mulResidue3 bits c a0 b0
  set p1 := mulResidue3 bits c a1 b1
  set p2 := mulResidue3 bits c a2 b2
  set q01 := mulResidue3 bits c (Nat.add a0 a1) (Nat.add b0 b1)
  set q02 := mulResidue3 bits c (Nat.add a0 a2) (Nat.add b0 b2)
  set q12 := mulResidue3 bits c (Nat.add a1 a2) (Nat.add b1 b2)
  have hp0lt : p0 < M := kmulM_lt hc _ _
  have hp1lt : p1 < M := kmulM_lt hc _ _
  have hp2lt : p2 < M := kmulM_lt hc _ _
  have hq01lt : q01 < M := kmulM_lt hc _ _
  have hq02lt : q02 < M := kmulM_lt hc _ _
  have hq12lt : q12 < M := kmulM_lt hc _ _
  have hp0m : (p0 : ℤ) ≡ (a0 : ℤ) * (b0 : ℤ) [ZMOD (M : ℤ)] := kmulM_mod bits c a0 b0
  have hp1m : (p1 : ℤ) ≡ (a1 : ℤ) * (b1 : ℤ) [ZMOD (M : ℤ)] := kmulM_mod bits c a1 b1
  have hp2m : (p2 : ℤ) ≡ (a2 : ℤ) * (b2 : ℤ) [ZMOD (M : ℤ)] := kmulM_mod bits c a2 b2
  have hq01m : (q01 : ℤ) ≡ ((a0 : ℤ) + (a1 : ℤ)) * ((b0 : ℤ) + (b1 : ℤ)) [ZMOD (M : ℤ)] := by
    have h := kmulM_mod bits c (Nat.add a0 a1) (Nat.add b0 b1)
    change (q01 : ℤ) ≡ ((a0 + a1 : ℕ) : ℤ) * ((b0 + b1 : ℕ) : ℤ) [ZMOD (M : ℤ)] at h
    rw [Nat.cast_add, Nat.cast_add] at h; exact h
  have hq02m : (q02 : ℤ) ≡ ((a0 : ℤ) + (a2 : ℤ)) * ((b0 : ℤ) + (b2 : ℤ)) [ZMOD (M : ℤ)] := by
    have h := kmulM_mod bits c (Nat.add a0 a2) (Nat.add b0 b2)
    change (q02 : ℤ) ≡ ((a0 + a2 : ℕ) : ℤ) * ((b0 + b2 : ℕ) : ℤ) [ZMOD (M : ℤ)] at h
    rw [Nat.cast_add, Nat.cast_add] at h; exact h
  have hq12m : (q12 : ℤ) ≡ ((a1 : ℤ) + (a2 : ℤ)) * ((b1 : ℤ) + (b2 : ℤ)) [ZMOD (M : ℤ)] := by
    have h := kmulM_mod bits c (Nat.add a1 a2) (Nat.add b1 b2)
    change (q12 : ℤ) ≡ ((a1 + a2 : ℕ) : ℤ) * ((b1 + b2 : ℕ) : ℤ) [ZMOD (M : ℤ)] at h
    rw [Nat.cast_add, Nat.cast_add] at h; exact h
  have hc1lt : ksubM M (ksubM M q01 p0) p1 < M := ksubM_lt (ksubM_lt hq01lt hp0lt) hp1lt
  have hc2lt : kaddM M (ksubM M (ksubM M q02 p0) p2) p1 < M :=
    kaddM_lt (ksubM_lt (ksubM_lt hq02lt hp0lt) hp2lt) hp1lt
  have hc3lt : ksubM M (ksubM M q12 p1) p2 < M := ksubM_lt (ksubM_lt hq12lt hp1lt) hp2lt
  have hc1m : (ksubM M (ksubM M q01 p0) p1 : ℤ) ≡ (a0 : ℤ) * (b1 : ℤ) + (a1 : ℤ) * (b0 : ℤ) [ZMOD (M : ℤ)] := by
    have h1 := ksubM_mod (M := M) (x := ksubM M q01 p0) (y := p1) (by omega)
    have h2 := ksubM_mod (M := M) (x := q01) (y := p0) (by omega)
    have h3 := (hq01m.sub hp0m).sub hp1m
    have hring : ((a0 : ℤ) + (a1 : ℤ)) * ((b0 : ℤ) + (b1 : ℤ)) - (a0 : ℤ) * (b0 : ℤ) - (a1 : ℤ) * (b1 : ℤ) =
        (a0 : ℤ) * (b1 : ℤ) + (a1 : ℤ) * (b0 : ℤ) := by ring
    exact h1.trans ((h2.sub Int.ModEq.rfl).trans (hring ▸ h3))
  have hc2m : (kaddM M (ksubM M (ksubM M q02 p0) p2) p1 : ℤ) ≡
      (a0 : ℤ) * (b2 : ℤ) + (a1 : ℤ) * (b1 : ℤ) + (a2 : ℤ) * (b0 : ℤ) [ZMOD (M : ℤ)] := by
    have h0 := kaddM_mod M (ksubM M (ksubM M q02 p0) p2) p1
    have h1 := ksubM_mod (M := M) (x := ksubM M q02 p0) (y := p2) (by omega)
    have h2 := ksubM_mod (M := M) (x := q02) (y := p0) (by omega)
    have h3 := ((hq02m.sub hp0m).sub hp2m).add hp1m
    have hring : ((a0 : ℤ) + (a2 : ℤ)) * ((b0 : ℤ) + (b2 : ℤ)) - (a0 : ℤ) * (b0 : ℤ) - (a2 : ℤ) * (b2 : ℤ) +
        (a1 : ℤ) * (b1 : ℤ) = (a0 : ℤ) * (b2 : ℤ) + (a1 : ℤ) * (b1 : ℤ) + (a2 : ℤ) * (b0 : ℤ) := by ring
    exact h0.trans (((h1.trans (h2.sub Int.ModEq.rfl)).add Int.ModEq.rfl).trans (hring ▸ h3))
  have hc3m : (ksubM M (ksubM M q12 p1) p2 : ℤ) ≡ (a1 : ℤ) * (b2 : ℤ) + (a2 : ℤ) * (b1 : ℤ) [ZMOD (M : ℤ)] := by
    have h1 := ksubM_mod (M := M) (x := ksubM M q12 p1) (y := p2) (by omega)
    have h2 := ksubM_mod (M := M) (x := q12) (y := p1) (by omega)
    have h3 := (hq12m.sub hp1m).sub hp2m
    have hring : ((a1 : ℤ) + (a2 : ℤ)) * ((b1 : ℤ) + (b2 : ℤ)) - (a1 : ℤ) * (b1 : ℤ) - (a2 : ℤ) * (b2 : ℤ) =
        (a1 : ℤ) * (b2 : ℤ) + (a2 : ℤ) * (b1 : ℤ) := by ring
    exact h1.trans ((h2.sub Int.ModEq.rfl).trans (hring ▸ h3))
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hprod : listPoly [a0, a1, a2] * listPoly [b0, b1, b2] =
        C ((a0 : ℤ) * (b0 : ℤ)) + X * (C ((a0 : ℤ) * (b1 : ℤ) + (a1 : ℤ) * (b0 : ℤ)) +
          X * (C ((a0 : ℤ) * (b2 : ℤ) + (a1 : ℤ) * (b1 : ℤ) + (a2 : ℤ) * (b0 : ℤ)) +
            X * (C ((a1 : ℤ) * (b2 : ℤ) + (a2 : ℤ) * (b1 : ℤ)) +
              X * (C ((a2 : ℤ) * (b2 : ℤ)) + X * 0)))) := by
      simp only [listPoly, map_mul, map_add]; ring
    rw [hprod]
    simp only [listPoly]
    exact pme_C_add_X_mul hp0m (pme_C_add_X_mul hc1m (pme_C_add_X_mul hc2m (pme_C_add_X_mul hc3m
      (pme_C_add_X_mul hp2m (pme_refl M 0)))))

private theorem karatGo_spec (bits c : ℕ) (hc : 0 < c) (sq : Bool) :
    ∀ (fuel : ℕ) (xs ys : List ℕ),
      (sq = true → xs = ys) → xs.length = ys.length → xs.length ≤ 3 * 2 ^ fuel →
      (∀ z ∈ karatGo bits c (Nat.shiftLeft c bits) sq fuel xs ys, z < c * 2 ^ bits) ∧
      PolyModEq (c * 2 ^ bits) (listPoly (karatGo bits c (Nat.shiftLeft c bits) sq fuel xs ys))
        (listPoly xs * listPoly ys) := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs ys hsame hlen hle
    have hle3 : xs.length ≤ 3 := by simpa using hle
    match xs, ys with
    | [], [] =>
      refine ⟨fun _ h => by simp [karatGo] at h, ?_⟩
      simp only [karatGo, listPoly, mul_zero]; exact pme_refl _ _
    | [a0], [b0] =>
      refine ⟨fun z hz => by simp [karatGo] at hz; subst hz; exact kmulM_lt hc a0 b0, ?_⟩
      intro i; cases i with
      | zero => simp only [karatGo, listPoly, mul_zero, add_zero, ← map_mul, Polynomial.coeff_C_zero]; exact kmulM_mod bits c a0 b0
      | succ i => simp [karatGo, listPoly]
    | [a0, a1], [b0, b1] =>
      exact karat2_spec bits c hc sq a0 a1 b0 b1 (fun h => by
        have heq := hsame h; injection heq with h0 ht; injection ht with h1 _; exact ⟨h0, h1⟩)
    | [a0, a1, a2], [b0, b1, b2] =>
      exact karat3_spec bits c hc sq a0 a1 a2 b0 b1 b2 (fun h => by
        have heq := hsame h
        injection heq with h0 ht1; injection ht1 with h1 ht2; injection ht2 with h2 _
        exact ⟨h0, h1, h2⟩)
    | _ :: _ :: _ :: _ :: _, _ => simp at hle3; omega
    | [], _ :: _ => simp at hlen
    | _ :: _, [] => simp at hlen
    | [_], _ :: _ :: _ => simp at hlen
    | _ :: _ :: _, [_] => simp at hlen
    | [_, _], _ :: _ :: _ :: _ => simp at hlen
    | _ :: _ :: _ :: _, [_, _] => simp at hlen
  | succ fuel ih =>
    intro xs ys hsame hlen hle
    match xs, ys with
    | [], [] =>
      refine ⟨fun _ h => by simp [karatGo] at h, ?_⟩
      simp only [karatGo, listPoly, mul_zero]; exact pme_refl _ _
    | [a0], [b0] =>
      refine ⟨fun z hz => by simp [karatGo] at hz; subst hz; exact kmulM_lt hc a0 b0, ?_⟩
      intro i; cases i with
      | zero => simp only [karatGo, listPoly, mul_zero, add_zero, ← map_mul, Polynomial.coeff_C_zero]; exact kmulM_mod bits c a0 b0
      | succ i => simp [karatGo, listPoly]
    | [a0, a1], [b0, b1] =>
      exact karat2_spec bits c hc sq a0 a1 b0 b1 (fun h => by
        have heq := hsame h; injection heq with h0 ht; injection ht with h1 _; exact ⟨h0, h1⟩)
    | [a0, a1, a2], [b0, b1, b2] =>
      exact karat3_spec bits c hc sq a0 a1 a2 b0 b1 b2 (fun h => by
        have heq := hsame h
        injection heq with h0 ht1; injection ht1 with h1 ht2; injection ht2 with h2 _
        exact ⟨h0, h1, h2⟩)
    | [], _ :: _ => simp at hlen
    | _ :: _, [] => simp at hlen
    | [_], _ :: _ :: _ => simp at hlen
    | _ :: _ :: _, [_] => simp at hlen
    | [_, _], _ :: _ :: _ :: _ => simp at hlen
    | _ :: _ :: _ :: _, [_, _] => simp at hlen
    | x0 :: x1 :: x2 :: x3 :: xr, y0 :: y1 :: y2 :: y3 :: yr =>
      set xs := x0 :: x1 :: x2 :: x3 :: xr
      set ys := y0 :: y1 :: y2 :: y3 :: yr
      have hMeq : Nat.shiftLeft c bits = c * 2 ^ bits := Nat.shiftLeft_eq c bits
      have hMpos : 0 < c * 2 ^ bits := Nat.mul_pos hc (Nat.two_pow_pos bits)
      set m := (xs.length + 1) / 2
      have hm_le : m ≤ 3 * 2 ^ fuel := by
        have hpow : 3 * 2 ^ (fuel + 1) = 6 * 2 ^ fuel := by rw [pow_succ]; ring
        omega
      have hlen0 : (xs.take m).length = (ys.take m).length := by simp [List.length_take, hlen]
      have hlen1 : (xs.drop m).length = (ys.drop m).length := by simp [List.length_drop, hlen]
      have hle0 : (xs.take m).length ≤ 3 * 2 ^ fuel := by simp [List.length_take]; omega
      have hle1 : (xs.drop m).length ≤ 3 * 2 ^ fuel := by simp [List.length_drop]; omega
      have hsame0 : sq = true → xs.take m = ys.take m := fun h => by rw [hsame h]
      have hsame1 : sq = true → xs.drop m = ys.drop m := fun h => by rw [hsame h]
      have hsa := kzipAddRaw_spec (xs.take m) (xs.drop m)
      have hsb_raw := kzipAddRaw_spec (ys.take m) (ys.drop m)
      have hsb_eq : (if sq = true then kzipAddRaw (xs.take m) (xs.drop m) else kzipAddRaw (ys.take m) (ys.drop m)) =
          kzipAddRaw (ys.take m) (ys.drop m) := by
        cases sq with
        | false => rfl
        | true => have hxy : xs = ys := hsame rfl; simp only [ite_true, hxy]
      have hlenm : (kzipAddRaw (xs.take m) (xs.drop m)).length = (kzipAddRaw (ys.take m) (ys.drop m)).length := by
        rw [hsa.1, hsb_raw.1, hlen0, hlen1]
      have hlem : (kzipAddRaw (xs.take m) (xs.drop m)).length ≤ 3 * 2 ^ fuel := by
        rw [hsa.1]; exact max_le hle0 hle1
      have hsamem : sq = true → kzipAddRaw (xs.take m) (xs.drop m) = kzipAddRaw (ys.take m) (ys.drop m) :=
        fun h => by rw [hsame h]
      obtain ⟨hp0lt, hp0m⟩ := ih (xs.take m) (ys.take m) hsame0 hlen0 hle0
      obtain ⟨hp2lt, hp2m⟩ := ih (xs.drop m) (ys.drop m) hsame1 hlen1 hle1
      obtain ⟨hpmlt, hpmm⟩ := ih (kzipAddRaw (xs.take m) (xs.drop m)) (kzipAddRaw (ys.take m) (ys.drop m))
        hsamem hlenm hlem
      unfold karatGo
      dsimp only
      rw [hsb_eq]
      change (∀ z ∈ kaddShiftM (Nat.shiftLeft c bits) (2 * m)
          (kaddShiftM (Nat.shiftLeft c bits) m _ (kzipSubM (Nat.shiftLeft c bits) (kzipSubM (Nat.shiftLeft c bits) _ _) _)) _, _) ∧
        PolyModEq (c * 2 ^ bits) (listPoly (kaddShiftM (Nat.shiftLeft c bits) (2 * m)
          (kaddShiftM (Nat.shiftLeft c bits) m _ (kzipSubM (Nat.shiftLeft c bits) (kzipSubM (Nat.shiftLeft c bits) _ _) _)) _)) _
      have hsub1 := kzipSubM_spec (c * 2 ^ bits) hMpos _ _ hpmlt hp0lt
      have hsub2 := kzipSubM_spec (c * 2 ^ bits) hMpos _ _ hsub1.1 hp2lt
      have hsh1 := kaddShiftM_spec (c * 2 ^ bits) hMpos m _ _ hp0lt hsub2.1
      have hsh2 := kaddShiftM_spec (c * 2 ^ bits) hMpos (2 * m) _ _ hsh1.1 hp2lt
      refine ⟨by simpa only [hMeq] using hsh2.1, ?_⟩
      have hcomb : PolyModEq (c * 2 ^ bits)
          (listPoly (kaddShiftM (c * 2 ^ bits) (2 * m)
            (kaddShiftM (c * 2 ^ bits) m (karatGo bits c (Nat.shiftLeft c bits) sq fuel (xs.take m) (ys.take m))
              (kzipSubM (c * 2 ^ bits) (kzipSubM (c * 2 ^ bits)
                (karatGo bits c (Nat.shiftLeft c bits) sq fuel (kzipAddRaw (xs.take m) (xs.drop m)) (kzipAddRaw (ys.take m) (ys.drop m)))
                (karatGo bits c (Nat.shiftLeft c bits) sq fuel (xs.take m) (ys.take m)))
                (karatGo bits c (Nat.shiftLeft c bits) sq fuel (xs.drop m) (ys.drop m))))
            (karatGo bits c (Nat.shiftLeft c bits) sq fuel (xs.drop m) (ys.drop m))))
          (listPoly (xs.take m) * listPoly (ys.take m) +
            X ^ m * ((listPoly (xs.take m) + listPoly (xs.drop m)) * (listPoly (ys.take m) + listPoly (ys.drop m)) -
              listPoly (xs.take m) * listPoly (ys.take m) - listPoly (xs.drop m) * listPoly (ys.drop m)) +
            X ^ (2 * m) * (listPoly (xs.drop m) * listPoly (ys.drop m))) := by
        have hmid : PolyModEq (c * 2 ^ bits)
            (listPoly (kzipSubM (c * 2 ^ bits) (kzipSubM (c * 2 ^ bits)
              (karatGo bits c (Nat.shiftLeft c bits) sq fuel (kzipAddRaw (xs.take m) (xs.drop m)) (kzipAddRaw (ys.take m) (ys.drop m)))
              (karatGo bits c (Nat.shiftLeft c bits) sq fuel (xs.take m) (ys.take m)))
              (karatGo bits c (Nat.shiftLeft c bits) sq fuel (xs.drop m) (ys.drop m))))
            ((listPoly (xs.take m) + listPoly (xs.drop m)) * (listPoly (ys.take m) + listPoly (ys.drop m)) -
              listPoly (xs.take m) * listPoly (ys.take m) - listPoly (xs.drop m) * listPoly (ys.drop m)) := by
          rw [← hsa.2, ← hsb_raw.2]
          exact pme_trans hsub2.2 (pme_sub (pme_trans hsub1.2 (pme_sub hpmm hp0m)) hp2m)
        exact pme_trans hsh2.2 (pme_add (pme_trans hsh1.2 (pme_add hp0m (pme_X_pow_mul m hmid))) (pme_X_pow_mul (2 * m) hp2m))
      have hring : listPoly (xs.take m) * listPoly (ys.take m) +
          X ^ m * ((listPoly (xs.take m) + listPoly (xs.drop m)) * (listPoly (ys.take m) + listPoly (ys.drop m)) -
            listPoly (xs.take m) * listPoly (ys.take m) - listPoly (xs.drop m) * listPoly (ys.drop m)) +
          X ^ (2 * m) * (listPoly (xs.drop m) * listPoly (ys.drop m)) =
          listPoly xs * listPoly ys := by
        rw [listPoly_take_drop xs m, listPoly_take_drop ys m, Nat.two_mul, pow_add]; ring
      rw [hring] at hcomb
      simpa only [hMeq] using hcomb

private theorem collectForce_length (f : ℕ → ℕ) :
    ∀ (n : ℕ) (acc : List ℕ), (collectForce f n acc).length = n + acc.length
  | 0, _ => by simp [collectForce]
  | k + 1, acc => by
    rw [collectForce, force3_eq, collectForce_length f k]
    simp; omega

private theorem double_sum_eq_coeff_sum (h N : ℕ) (hN : 2 * h ≤ N) (xs ys : List ℕ)
    (hx : xs.length = h) (hy : ys.length = h) (g : ℕ → ℤ) :
    (∑ i ∈ range h, ∑ j ∈ range h, g (i + j) * (IntegerMachine.read xs i : ℤ) * (IntegerMachine.read ys j : ℤ)) =
      ∑ k ∈ range N, g k * (listPoly xs * listPoly ys).coeff k := by
  have h1 : (∑ i ∈ range h, ∑ j ∈ range h, g (i + j) * (IntegerMachine.read xs i : ℤ) * (IntegerMachine.read ys j : ℤ)) =
      ∑ ij ∈ range h ×ˢ range h, g (ij.1 + ij.2) * ((IntegerMachine.read xs ij.1 : ℤ) * (IntegerMachine.read ys ij.2 : ℤ)) := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have hmaps : ∀ ij ∈ range h ×ˢ range h, ij.1 + ij.2 ∈ range N := by
    intro ij hij
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl; intro k _
  rw [Polynomial.coeff_mul, Finset.mul_sum]
  have hfib : (∑ ij ∈ (range h ×ˢ range h).filter (fun ij => ij.1 + ij.2 = k),
      g (ij.1 + ij.2) * ((IntegerMachine.read xs ij.1 : ℤ) * (IntegerMachine.read ys ij.2 : ℤ))) =
      ∑ ij ∈ (range h ×ˢ range h).filter (fun ij => ij.1 + ij.2 = k),
        g k * ((listPoly xs).coeff ij.1 * (listPoly ys).coeff ij.2) := by
    apply Finset.sum_congr rfl; intro ij hij
    rw [Finset.mem_filter] at hij
    rw [hij.2, listPoly_coeff, listPoly_coeff]
  rw [hfib]
  apply Finset.sum_subset
  · intro ij hij
    rw [Finset.mem_filter] at hij
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hij.2
  · intro ij hij hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hnot
    have hout : h ≤ ij.1 ∨ h ≤ ij.2 := by omega
    rw [listPoly_coeff, listPoly_coeff]
    rcases hout with h1 | h2
    · rw [read_eq_zero_of_ge (xs := xs) (hx.symm ▸ h1)]; simp
    · rw [read_eq_zero_of_ge (xs := ys) (hy.symm ▸ h2)]; simp

private theorem baseCoord3_23_eq :
    ∀ r : Fin 22, ∀ k : Fin 45,
      baseCoord3 23 r.val k.val =
        (if k.val = r.val then 1 else 0) +
        (if k.val = r.val + 23 then 1 else 0) -
        (if k.val = 22 then 1 else 0) := by decide +kernel

private theorem baseCoord3_40_eq :
    ∀ r : Fin 16, ∀ k : Fin 36,
      baseCoord3 40 r.val k.val =
        (if k.val = r.val then 1 else 0) +
        (if Nat.beq (Nat.mod (r.val / 4) 2) 1 then 1 else -1) * (if k.val = 16 + Nat.mod r.val 4 then 1 else 0) -
        (if k.val = 20 + r.val then 1 else 0) := by decide +kernel

private theorem cut_mod_period (c bits x : ℕ) :
    (FactorMachine.cut c bits x : ℤ) ≡ (x : ℤ) [ZMOD ((c * 2 ^ bits : ℕ) : ℤ)] := by
  unfold FactorMachine.cut
  split_ifs
  · exact Int.ModEq.rfl
  · rw [residue_eq_mod]
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq x (c * 2 ^ bits))

private theorem modPhi23_mod {M : ℕ} (hM : 0 < M) (cs : List ℕ) (hcslt : ∀ z ∈ cs, z < M)
    (r : ℕ) (hr22 : r < 22) :
    (IntegerMachine.read (modPhi23 M cs) r : ℤ) ≡
      ∑ k ∈ range 45, baseCoord3 23 r k * (IntegerMachine.read cs k : ℤ) [ZMOD (M : ℤ)] := by
  rw [modPhi23, read_collectForce _ 22 r hr22, force3_eq]
  have hrlt2 : IntegerMachine.read cs 22 < M := read_lt_of_all hM hcslt 22
  have hsub := ksubM_mod (M := M) (x := kaddM M (IntegerMachine.read cs r) (IntegerMachine.read cs (r + 23)))
    (y := IntegerMachine.read cs 22) (by omega)
  have hadd := kaddM_mod M (IntegerMachine.read cs r) (IntegerMachine.read cs (r + 23))
  have hmod1 : (ksubM M (kaddM M (IntegerMachine.read cs r) (IntegerMachine.read cs (r + 23))) (IntegerMachine.read cs 22) : ℤ) ≡
      (IntegerMachine.read cs r : ℤ) + (IntegerMachine.read cs (r + 23) : ℤ) - (IntegerMachine.read cs 22 : ℤ) [ZMOD (M : ℤ)] :=
    hsub.trans (hadd.sub Int.ModEq.rfl)
  have hsum_cs : (IntegerMachine.read cs r : ℤ) + (IntegerMachine.read cs (r + 23) : ℤ) - (IntegerMachine.read cs 22 : ℤ) =
      ∑ k ∈ range 45, baseCoord3 23 r k * (IntegerMachine.read cs k : ℤ) := by
    have hrew : (∑ k ∈ range 45, baseCoord3 23 r k * (IntegerMachine.read cs k : ℤ)) =
        ∑ k ∈ range 45, ((if k = r then (1 : ℤ) else 0) * (IntegerMachine.read cs k : ℤ) +
          (if k = r + 23 then (1 : ℤ) else 0) * (IntegerMachine.read cs k : ℤ) -
          (if k = 22 then (1 : ℤ) else 0) * (IntegerMachine.read cs k : ℤ)) := by
      apply Finset.sum_congr rfl; intro k hk
      rw [baseCoord3_23_eq ⟨r, hr22⟩ ⟨k, Finset.mem_range.mp hk⟩]; ring
    rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range]
    rw [ite_eq_left (by omega : r < 45), ite_eq_left (by omega : r + 23 < 45), ite_eq_left (by decide : 22 < 45)]
  exact hsum_cs ▸ hmod1

private theorem modPhi40_mod {M : ℕ} (hM : 0 < M) (cs : List ℕ) (hcslt : ∀ z ∈ cs, z < M)
    (r : ℕ) (hr16 : r < 16) :
    (IntegerMachine.read (modPhi40 M cs) r : ℤ) ≡
      ∑ k ∈ range 36, baseCoord3 40 r k * (IntegerMachine.read cs k : ℤ) [ZMOD (M : ℤ)] := by
  rw [modPhi40, read_collectForce _ 16 r hr16, force3_eq]
  have hrlt1 : IntegerMachine.read cs (16 + Nat.mod r 4) < M := read_lt_of_all hM hcslt (16 + Nat.mod r 4)
  have hrlt2 : IntegerMachine.read cs (20 + r) < M := read_lt_of_all hM hcslt (20 + r)
  have hab : ((if Nat.beq (Nat.mod (r / 4) 2) 1 then kaddM M (IntegerMachine.read cs r) (IntegerMachine.read cs (16 + Nat.mod r 4))
      else ksubM M (IntegerMachine.read cs r) (IntegerMachine.read cs (16 + Nat.mod r 4)) : ℕ) : ℤ) ≡
      (IntegerMachine.read cs r : ℤ) + (if Nat.beq (Nat.mod (r / 4) 2) 1 then (1 : ℤ) else -1) *
        (IntegerMachine.read cs (16 + Nat.mod r 4) : ℤ) [ZMOD (M : ℤ)] := by
    cases hb4 : Nat.beq (Nat.mod (r / 4) 2) 1 with
    | true => simp only [ite_true, one_mul]; exact kaddM_mod M _ _
    | false => simp only [Bool.false_eq_true, ite_false, neg_one_mul, ← sub_eq_add_neg]; exact ksubM_mod (by omega)
  have hsub := ksubM_mod (M := M)
    (x := if Nat.beq (Nat.mod (r / 4) 2) 1 then kaddM M (IntegerMachine.read cs r) (IntegerMachine.read cs (16 + Nat.mod r 4))
      else ksubM M (IntegerMachine.read cs r) (IntegerMachine.read cs (16 + Nat.mod r 4)))
    (y := IntegerMachine.read cs (20 + r)) (by omega)
  have hmod1 : (ksubM M (if Nat.beq (Nat.mod (r / 4) 2) 1 then kaddM M (IntegerMachine.read cs r) (IntegerMachine.read cs (16 + Nat.mod r 4))
      else ksubM M (IntegerMachine.read cs r) (IntegerMachine.read cs (16 + Nat.mod r 4))) (IntegerMachine.read cs (20 + r)) : ℤ) ≡
      (IntegerMachine.read cs r : ℤ) + (if Nat.beq (Nat.mod (r / 4) 2) 1 then (1 : ℤ) else -1) *
        (IntegerMachine.read cs (16 + Nat.mod r 4) : ℤ) - (IntegerMachine.read cs (20 + r) : ℤ) [ZMOD (M : ℤ)] :=
    hsub.trans (hab.sub Int.ModEq.rfl)
  have hsum_cs : (IntegerMachine.read cs r : ℤ) + (if Nat.beq (Nat.mod (r / 4) 2) 1 then (1 : ℤ) else -1) *
      (IntegerMachine.read cs (16 + Nat.mod r 4) : ℤ) - (IntegerMachine.read cs (20 + r) : ℤ) =
      ∑ k ∈ range 36, baseCoord3 40 r k * (IntegerMachine.read cs k : ℤ) := by
    have hrew : (∑ k ∈ range 36, baseCoord3 40 r k * (IntegerMachine.read cs k : ℤ)) =
        ∑ k ∈ range 36, ((if k = r then (1 : ℤ) else 0) * (IntegerMachine.read cs k : ℤ) +
          (if Nat.beq (Nat.mod (r / 4) 2) 1 then (1 : ℤ) else -1) *
            ((if k = 16 + Nat.mod r 4 then (1 : ℤ) else 0) * (IntegerMachine.read cs k : ℤ)) -
          (if k = 20 + r then (1 : ℤ) else 0) * (IntegerMachine.read cs k : ℤ)) := by
      apply Finset.sum_congr rfl; intro k hk
      rw [baseCoord3_40_eq ⟨r, hr16⟩ ⟨k, Finset.mem_range.mp hk⟩]; ring
    rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range]
    have hmod4 : Nat.mod r 4 < 4 := Nat.mod_lt r (by decide)
    rw [ite_eq_left (by omega : r < 36), ite_eq_left (by omega : 16 + Nat.mod r 4 < 36),
      ite_eq_left (by omega : 20 + r < 36)]
  exact hsum_cs ▸ hmod1

private theorem cut3_mod_period (c bits x : ℕ) :
    (cut3 c bits x : ℤ) ≡ (x : ℤ) [ZMOD ((c * 2 ^ bits : ℕ) : ℤ)] := by
  rw [cut3_eq]; exact cut_mod_period c bits x

private theorem karat23_core {q d a b : ℕ} (hm : Good q) (hd : d ∣ size q)
    (hp : primDiv d = 23) (ha : 1 ≤ a) (hb : 1 ≤ b) (sq : Bool)
    (u v : ℕ → ℕ) (same : sq = true → u = v)
    (hu : ∀ r < (primDiv d).totient, (u r : ℤ) ≡ evaluation3 (table3 hm hd) a r [ZMOD (period3 q a : ℤ)])
    (hv : ∀ r < (primDiv d).totient, (v r : ℤ) ≡ evaluation3 (table3 hm hd) b r [ZMOD (period3 q b : ℤ)])
    (bits c n fuel : ℕ) (hbits : bits = bits3 q (a + b)) (hc : c = size q) (hn : n = 22) (hfuel : fuel = 3)
    (xc yc cs : List ℕ)
    (hxc : xc = collectForce (fun i => cut3 c bits (u i)) n [])
    (hyc : yc = if sq then xc else collectForce (fun i => cut3 c bits (v i)) n [])
    (hcs : cs = karatGo bits c (Nat.shiftLeft c bits) sq fuel xc yc) :
    DivOK3 hm hd (a + b) (modPhi23 (Nat.shiftLeft c bits) cs) := by
  have htot : (primDiv d).totient = 22 := by rw [hp]; exact Nat.totient_prime (by decide)
  intro r hr
  have hr22 : r < 22 := htot ▸ hr
  set M := c * 2 ^ bits
  have hcpos : 0 < c := hc ▸ size_pos hm
  have hMpos : 0 < M := Nat.mul_pos hcpos (Nat.two_pow_pos bits)
  have hMper : M = period3 q (a + b) := by dsimp [M]; rw [hc, hbits]; rfl
  have hMeq : Nat.shiftLeft c bits = M := Nat.shiftLeft_eq c bits
  have hyc_full : yc = collectForce (fun i => cut3 c bits (v i)) n [] := by
    rw [hyc]
    cases sq with
    | false => rfl
    | true => simp only [ite_true, hxc, same rfl]
  have hxc_len : xc.length = 22 := by rw [hxc, collectForce_length, hn]; rfl
  have hyc_len : yc.length = 22 := by rw [hyc_full, collectForce_length, hn]; rfl
  have hle_fuel : xc.length ≤ 3 * 2 ^ fuel := by rw [hxc_len, hfuel]; decide
  obtain ⟨hcslt, hcsm⟩ := hcs ▸ karatGo_spec bits c hcpos sq fuel xc yc
    (fun h => by rw [hxc, hyc_full, same h]) (hxc_len.trans hyc_len.symm) hle_fuel
  rw [hMeq]
  have hmod1 := modPhi23_mod hMpos cs hcslt r hr22
  have hmod2 : (∑ k ∈ range 45, baseCoord3 23 r k * (IntegerMachine.read cs k : ℤ)) ≡
      ∑ k ∈ range 45, baseCoord3 23 r k * (listPoly xc * listPoly yc).coeff k [ZMOD (M : ℤ)] :=
    Int.ModEq.sum fun k _ => Int.ModEq.mul_left _ (by rw [← listPoly_coeff cs k]; exact hcsm k)
  have hdbl := double_sum_eq_coeff_sum 22 45 (by decide) xc yc hxc_len hyc_len (baseCoord3 23 r)
  have hcoord : (∑ i ∈ range 22, ∑ j ∈ range 22,
      baseCoord3 23 r (i + j) * (IntegerMachine.read xc i : ℤ) * (IntegerMachine.read yc j : ℤ)) ≡
      evaluation3 (table3 hm hd) (a + b) r [ZMOD (M : ℤ)] := by
    rw [← eval3_add hm (table3 hm hd) hr a b]
    unfold IntegerMixer.coordinate
    rw [htot, hp]
    refine Int.ModEq.sum fun i hi => Int.ModEq.sum fun j hj => ?_
    have hi22 : i < 22 := Finset.mem_range.mp hi
    have hj22 : j < 22 := Finset.mem_range.mp hj
    have hxi : (IntegerMachine.read xc i : ℤ) ≡ evaluation3 (table3 hm hd) a i [ZMOD (M : ℤ)] := by
      rw [hxc, read_collectForce _ n i (hn.symm ▸ hi22)]
      have hred := reduced_valid3 (k := a + b) hm hd ha (by omega) u hu i (htot.symm ▸ hi22)
      rw [← hMper] at hred
      exact (cut3_mod_period c bits (u i)).trans hred
    have hyj : (IntegerMachine.read yc j : ℤ) ≡ evaluation3 (table3 hm hd) b j [ZMOD (M : ℤ)] := by
      rw [hyc_full, read_collectForce _ n j (hn.symm ▸ hj22)]
      have hred := reduced_valid3 (k := a + b) hm hd hb (by omega) v hv j (htot.symm ▸ hj22)
      rw [← hMper] at hred
      exact (cut3_mod_period c bits (v j)).trans hred
    have hcomm : baseCoord3 23 r (i + j) * (IntegerMachine.read xc i : ℤ) * (IntegerMachine.read yc j : ℤ) =
        (IntegerMachine.read xc i : ℤ) * (IntegerMachine.read yc j : ℤ) * baseCoord3 23 r (i + j) := by ring
    rw [hcomm]
    exact (hxi.mul hyj).mul_right _
  rw [← hMper]
  exact hmod1.trans (hmod2.trans (hdbl ▸ hcoord))

theorem mulLayerKarat23_divOK {q d a b : ℕ} (hm : Good q) (hd : d ∣ size q)
    (hp : primDiv d = 23) (ha : 1 ≤ a) (hb : 1 ≤ b) (sq : Bool)
    (u v : ℕ → ℕ) (same : sq = true → u = v)
    (hu : ∀ r < (primDiv d).totient, (u r : ℤ) ≡ evaluation3 (table3 hm hd) a r [ZMOD (period3 q a : ℤ)])
    (hv : ∀ r < (primDiv d).totient, (v r : ℤ) ≡ evaluation3 (table3 hm hd) b r [ZMOD (period3 q b : ℤ)]) :
    DivOK3 hm hd (a + b) (mulLayerKarat23 q (a + b) sq u v) :=
  karat23_core hm hd hp ha hb sq u v same hu hv _ _ _ _ rfl rfl rfl rfl _ _ _ rfl rfl rfl

private theorem karat40_core {q d a b : ℕ} (hm : Good q) (hd : d ∣ size q)
    (hp : primDiv d = 40) (ha : 1 ≤ a) (hb : 1 ≤ b) (sq : Bool)
    (u v : ℕ → ℕ) (same : sq = true → u = v)
    (hu : ∀ r < (primDiv d).totient, (u r : ℤ) ≡ evaluation3 (table3 hm hd) a r [ZMOD (period3 q a : ℤ)])
    (hv : ∀ r < (primDiv d).totient, (v r : ℤ) ≡ evaluation3 (table3 hm hd) b r [ZMOD (period3 q b : ℤ)])
    (bits c n fuel : ℕ) (hbits : bits = bits3 q (a + b)) (hc : c = size q) (hn : n = 16) (hfuel : fuel = 3)
    (xc yc cs : List ℕ)
    (hxc : xc = collectForce (fun i => cut3 c bits (u i)) n [])
    (hyc : yc = if sq then xc else collectForce (fun i => cut3 c bits (v i)) n [])
    (hcs : cs = karatGo bits c (Nat.shiftLeft c bits) sq fuel xc yc) :
    DivOK3 hm hd (a + b) (modPhi40 (Nat.shiftLeft c bits) cs) := by
  have htot : (primDiv d).totient = 16 := by rw [hp]; decide +kernel
  intro r hr
  have hr16 : r < 16 := htot ▸ hr
  set M := c * 2 ^ bits
  have hcpos : 0 < c := hc ▸ size_pos hm
  have hMpos : 0 < M := Nat.mul_pos hcpos (Nat.two_pow_pos bits)
  have hMper : M = period3 q (a + b) := by dsimp [M]; rw [hc, hbits]; rfl
  have hMeq : Nat.shiftLeft c bits = M := Nat.shiftLeft_eq c bits
  have hyc_full : yc = collectForce (fun i => cut3 c bits (v i)) n [] := by
    rw [hyc]
    cases sq with
    | false => rfl
    | true => simp only [ite_true, hxc, same rfl]
  have hxc_len : xc.length = 16 := by rw [hxc, collectForce_length, hn]; rfl
  have hyc_len : yc.length = 16 := by rw [hyc_full, collectForce_length, hn]; rfl
  have hle_fuel : xc.length ≤ 3 * 2 ^ fuel := by rw [hxc_len, hfuel]; decide
  obtain ⟨hcslt, hcsm⟩ := hcs ▸ karatGo_spec bits c hcpos sq fuel xc yc
    (fun h => by rw [hxc, hyc_full, same h]) (hxc_len.trans hyc_len.symm) hle_fuel
  rw [hMeq]
  have hmod1 := modPhi40_mod hMpos cs hcslt r hr16
  have hmod2 : (∑ k ∈ range 36, baseCoord3 40 r k * (IntegerMachine.read cs k : ℤ)) ≡
      ∑ k ∈ range 36, baseCoord3 40 r k * (listPoly xc * listPoly yc).coeff k [ZMOD (M : ℤ)] :=
    Int.ModEq.sum fun k _ => Int.ModEq.mul_left _ (by rw [← listPoly_coeff cs k]; exact hcsm k)
  have hdbl := double_sum_eq_coeff_sum 16 36 (by decide) xc yc hxc_len hyc_len (baseCoord3 40 r)
  have hcoord : (∑ i ∈ range 16, ∑ j ∈ range 16,
      baseCoord3 40 r (i + j) * (IntegerMachine.read xc i : ℤ) * (IntegerMachine.read yc j : ℤ)) ≡
      evaluation3 (table3 hm hd) (a + b) r [ZMOD (M : ℤ)] := by
    rw [← eval3_add hm (table3 hm hd) hr a b]
    unfold IntegerMixer.coordinate
    rw [htot, hp]
    refine Int.ModEq.sum fun i hi => Int.ModEq.sum fun j hj => ?_
    have hi16 : i < 16 := Finset.mem_range.mp hi
    have hj16 : j < 16 := Finset.mem_range.mp hj
    have hxi : (IntegerMachine.read xc i : ℤ) ≡ evaluation3 (table3 hm hd) a i [ZMOD (M : ℤ)] := by
      rw [hxc, read_collectForce _ n i (hn.symm ▸ hi16)]
      have hred := reduced_valid3 (k := a + b) hm hd ha (by omega) u hu i (htot.symm ▸ hi16)
      rw [← hMper] at hred
      exact (cut3_mod_period c bits (u i)).trans hred
    have hyj : (IntegerMachine.read yc j : ℤ) ≡ evaluation3 (table3 hm hd) b j [ZMOD (M : ℤ)] := by
      rw [hyc_full, read_collectForce _ n j (hn.symm ▸ hj16)]
      have hred := reduced_valid3 (k := a + b) hm hd hb (by omega) v hv j (htot.symm ▸ hj16)
      rw [← hMper] at hred
      exact (cut3_mod_period c bits (v j)).trans hred
    have hcomm : baseCoord3 40 r (i + j) * (IntegerMachine.read xc i : ℤ) * (IntegerMachine.read yc j : ℤ) =
        (IntegerMachine.read xc i : ℤ) * (IntegerMachine.read yc j : ℤ) * baseCoord3 40 r (i + j) := by ring
    rw [hcomm]
    exact (hxi.mul hyj).mul_right _
  rw [← hMper]
  exact hmod1.trans (hmod2.trans (hdbl ▸ hcoord))

theorem mulLayerKarat40_divOK {q d a b : ℕ} (hm : Good q) (hd : d ∣ size q)
    (hp : primDiv d = 40) (ha : 1 ≤ a) (hb : 1 ≤ b) (sq : Bool)
    (u v : ℕ → ℕ) (same : sq = true → u = v)
    (hu : ∀ r < (primDiv d).totient, (u r : ℤ) ≡ evaluation3 (table3 hm hd) a r [ZMOD (period3 q a : ℤ)])
    (hv : ∀ r < (primDiv d).totient, (v r : ℤ) ≡ evaluation3 (table3 hm hd) b r [ZMOD (period3 q b : ℤ)]) :
    DivOK3 hm hd (a + b) (mulLayerKarat40 q (a + b) sq u v) :=
  karat40_core hm hd hp ha hb sq u v same hu hv _ _ _ _ rfl rfl rfl rfl _ _ _ rfl rfl rfl

end PrimeAP.FactorCyclo3
