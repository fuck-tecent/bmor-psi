import Conjectures.Cuts.Refute50dedb139308a54a51ea6c26.ResidueVerifier

section
namespace OeisA113258.BookCheck
open PackedCompute

abbrev TimedBook := List (Nat × List (Nat × Nat))

def toBook (tb : TimedBook) : Book :=
  tb.map fun e => (e.1, e.2.map Prod.fst)

def filterQsRev (n0 : Nat) : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], acc => acc
  | (q, exp) :: xs, acc =>
    match Nat.ble n0 exp with
    | true => filterQsRev n0 xs ((q, exp) :: acc)
    | false => filterQsRev n0 xs acc

def pruneRev (n0 : Nat) : TimedBook → TimedBook → TimedBook
  | [], acc => acc
  | (p, qs) :: rest, acc =>
    match Nat.ble p n0 with
    | true => pruneRev n0 rest acc
    | false =>
      match (filterQsRev n0 qs []).reverse with
      | [] => pruneRev n0 rest ((p, []) :: acc)
      | x :: xs => pruneRev n0 rest ((p, x :: xs) :: acc)

def pruneBook (tb : TimedBook) (n0 : Nat) : TimedBook :=
  (pruneRev n0 tb []).reverse

private theorem filterQsRev_eq (n0 : Nat) : ∀ l acc,
    filterQsRev n0 l acc = (l.filter (fun x => Nat.ble n0 x.2)).reverse ++ acc
  | [], acc => rfl
  | (q, exp) :: xs, acc => by
    unfold filterQsRev
    cases hb : Nat.ble n0 exp <;> simp [filterQsRev_eq, hb, List.reverse_cons, List.append_assoc]

private theorem pruneRev_eq (n0 : Nat) : ∀ tb acc,
    pruneRev n0 tb acc =
      ((tb.filter (fun e => !(Nat.ble e.1 n0))).map fun e =>
        (e.1, e.2.filter (fun x => Nat.ble n0 x.2))).reverse ++ acc
  | [], acc => rfl
  | (p, qs) :: rest, acc => by
    unfold pruneRev
    cases hp : Nat.ble p n0 with
    | true => simp [pruneRev_eq, hp]
    | false =>
      have hfq : (filterQsRev n0 qs []).reverse = qs.filter (fun x => Nat.ble n0 x.2) := by
        rw [filterQsRev_eq, List.append_nil, List.reverse_reverse]
      cases hq : (filterQsRev n0 qs []).reverse with
      | nil =>
        dsimp only
        rw [pruneRev_eq]
        simp [hp, List.reverse_cons, List.append_assoc, ← hfq, hq]
      | cons x xs =>
        dsimp only
        rw [pruneRev_eq]
        simp [hp, List.reverse_cons, List.append_assoc, ← hfq, hq]

theorem pruneBook_eq (tb : TimedBook) (n0 : Nat) :
    pruneBook tb n0 =
      (tb.filter (fun e => !(Nat.ble e.1 n0))).map fun e =>
        (e.1, e.2.filter (fun x => Nat.ble n0 x.2)) := by
  unfold pruneBook
  rw [pruneRev_eq, List.append_nil, List.reverse_reverse]

def listProdAcc : Nat → List Nat → Nat
  | acc, [] => acc
  | acc, q :: qs =>
    match Nat.beq (Nat.mod acc q) 0 with
    | true => listProdAcc acc qs
    | false =>
      match Nat.mul acc q with
      | 0 => listProdAcc 0 qs
      | v + 1 => listProdAcc (v + 1) qs

def bookModulus (b : Book) : Nat :=
  listProdAcc 1 (b.flatMap Prod.snd)

def validBookNoMod (book : Book) : Bool :=
  book.all (fun e => e.2.all (fun q => gcdPrime q && decide (e.1 ∣ q - 1)))

private theorem dvd_listProdAcc : ∀ (acc : Nat) (l : List Nat), acc ∣ listProdAcc acc l
  | acc, [] => dvd_refl acc
  | acc, q :: qs => by
    unfold listProdAcc
    cases Nat.beq (Nat.mod acc q) 0 with
    | true => exact dvd_listProdAcc acc qs
    | false =>
      cases hm : Nat.mul acc q with
      | zero =>
        have hmul : acc * q = 0 := hm
        have h0 : acc ∣ 0 := dvd_zero acc
        exact dvd_trans h0 (dvd_listProdAcc 0 qs)
      | succ v =>
        have hmul : acc * q = v + 1 := hm
        exact dvd_trans (hmul ▸ Nat.dvd_mul_right acc q) (dvd_listProdAcc (v + 1) qs)

private theorem mem_dvd_listProdAcc : ∀ {acc q : Nat} {l : List Nat}, q ∈ l → q ∣ listProdAcc acc l
  | acc, q, [], h => by cases h
  | acc, q, x :: xs, h => by
    unfold listProdAcc
    rcases List.mem_cons.mp h with rfl | h'
    · cases hb : Nat.beq (Nat.mod acc q) 0 with
      | true => exact dvd_trans (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)) (dvd_listProdAcc acc xs)
      | false =>
        cases hm : Nat.mul acc q with
        | zero => exact dvd_trans (dvd_zero q) (dvd_listProdAcc 0 xs)
        | succ v =>
          have hmul : acc * q = v + 1 := hm
          exact dvd_trans (hmul ▸ Nat.dvd_mul_left q acc) (dvd_listProdAcc (v + 1) xs)
    · cases Nat.beq (Nat.mod acc x) 0 with
      | true => exact mem_dvd_listProdAcc h'
      | false =>
        cases Nat.mul acc x with
        | zero => exact mem_dvd_listProdAcc h'
        | succ v => exact mem_dvd_listProdAcc h'

private theorem listProdAcc_dvd_of_forall : ∀ (acc : Nat) (l : List Nat) {M : Nat},
    acc ∣ M → (∀ q ∈ l, q.Prime ∧ q ∣ M) → listProdAcc acc l ∣ M
  | acc, [], M, hacc, _ => hacc
  | acc, q :: qs, M, hacc, h => by
    unfold listProdAcc
    obtain ⟨hq, hqM⟩ := h q List.mem_cons_self
    have hqs := fun x hx => h x (List.mem_cons_of_mem q hx)
    cases hb : Nat.beq (Nat.mod acc q) 0 with
    | true => exact listProdAcc_dvd_of_forall acc qs hacc hqs
    | false =>
      have hndvd : ¬ q ∣ acc := fun hd => by
        have : Nat.mod acc q = 0 := Nat.mod_eq_zero_of_dvd hd
        rw [this] at hb; cases hb
      have hmul : acc * q ∣ M :=
        Nat.mul_comm q acc ▸ (hq.coprime_iff_not_dvd.mpr hndvd).mul_dvd_of_dvd_of_dvd hqM hacc
      cases hm : Nat.mul acc q with
      | zero => exact listProdAcc_dvd_of_forall 0 qs (hm ▸ hmul) hqs
      | succ v => exact listProdAcc_dvd_of_forall (v + 1) qs (hm ▸ hmul) hqs

theorem validBook_of_noMod {book : Book} (h : validBookNoMod book = true) :
    validBook (bookModulus book) book = true := by
  rw [validBook, List.all_eq_true]
  intro e he
  rw [List.all_eq_true]
  intro q hq
  have hw := List.all_eq_true.mp (List.all_eq_true.mp h e he) q hq
  rw [Bool.and_eq_true, gcdPrime_iff, decide_eq_true_eq] at hw
  exact decide_eq_true ⟨hw.1, hw.2, mem_dvd_listProdAcc (List.mem_flatMap.mpr ⟨e, he, hq⟩)⟩

theorem mem_toBook_prune {tb : TimedBook} {n0 : Nat} {e : Nat × List Nat}
    (he : e ∈ toBook (pruneBook tb n0)) :
    ∃ e' ∈ tb, e'.1 = e.1 ∧ ∀ q ∈ e.2, q ∈ e'.2.map Prod.fst := by
  rw [toBook, pruneBook_eq, List.mem_map] at he
  obtain ⟨⟨p, l⟩, h1, rfl⟩ := he
  rw [List.mem_map] at h1
  obtain ⟨e', h2, h3⟩ := h1
  have he' : e' ∈ tb := (List.mem_filter.mp h2).1
  have hp : e'.1 = p := congrArg Prod.fst h3
  have hl : e'.2.filter (fun x => Nat.ble n0 x.2) = l := congrArg Prod.snd h3
  refine ⟨e', he', hp, fun q hq => ?_⟩
  rw [← hl, List.mem_map] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  exact List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, rfl⟩

theorem validBookNoMod_prune {tb : TimedBook} (n0 : Nat)
    (h : validBookNoMod (toBook tb) = true) : validBookNoMod (toBook (pruneBook tb n0)) = true := by
  rw [validBookNoMod, List.all_eq_true] at h ⊢
  intro e he
  obtain ⟨e', he', hp, hsub⟩ := mem_toBook_prune he
  have h' := List.all_eq_true.mp (h (e'.1, e'.2.map Prod.fst) (List.mem_map.mpr ⟨e', he', rfl⟩))
  rw [List.all_eq_true]
  intro q hq
  rw [← hp]
  exact h' q (hsub q hq)

theorem bookModulus_prune_dvd {tb : TimedBook} (n0 : Nat)
    (h : validBookNoMod (toBook tb) = true) :
    bookModulus (toBook (pruneBook tb n0)) ∣ bookModulus (toBook tb) := by
  apply listProdAcc_dvd_of_forall 1 _ (one_dvd _)
  intro q hq
  obtain ⟨e, he, hqe⟩ := List.mem_flatMap.mp hq
  obtain ⟨e', he', _, hsub⟩ := mem_toBook_prune he
  have hmem' : (e'.1, e'.2.map Prod.fst) ∈ toBook tb := List.mem_map.mpr ⟨e', he', rfl⟩
  have hq' : q ∈ e'.2.map Prod.fst := hsub q hqe
  rw [validBookNoMod] at h
  have hw := List.all_eq_true.mp (List.all_eq_true.mp h _ hmem') q hq'
  rw [Bool.and_eq_true, gcdPrime_iff] at hw
  exact ⟨hw.1, mem_dvd_listProdAcc (List.mem_flatMap.mpr ⟨_, hmem', hq'⟩)⟩

theorem mem_prune_keys {tb : TimedBook} {n0 p : Nat}
    (hmem : p ∈ (toBook tb).map Prod.fst) (hle : n0 + 1 ≤ p) :
    p ∈ (toBook (pruneBook tb n0)).map Prod.fst := by
  simp only [toBook, pruneBook_eq, List.map_map] at hmem ⊢
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
  refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, rfl⟩
  have hble : Nat.ble e.1 n0 = false := by
    rw [Bool.eq_false_iff]; intro hlt; rw [Nat.ble_eq] at hlt; dsimp only [Function.comp_def] at hle; omega
  simp [hble]

def p8 (m b e : Nat) : Nat :=
  match Nat.blt e 8 with
  | true => Nat.mod (Nat.pow b e) m
  | false =>
    Nat.mod (Nat.mul (Nat.mod (Nat.pow (Nat.mod (Nat.pow b (Nat.div e 8)) m) 8) m)
      (Nat.mod (Nat.pow b (Nat.mod e 8)) m)) m

def fastPow (m b e : Nat) : Nat :=
  match Nat.blt e 64 with
  | true => p8 m b e
  | false =>
    match Nat.blt e 512 with
    | true =>
      Nat.mod (Nat.mul (Nat.mod (Nat.pow (p8 m b (Nat.div e 8)) 8) m)
        (Nat.mod (Nat.pow b (Nat.mod e 8)) m)) m
    | false =>
      Nat.mod (Nat.mul (Nat.mod (Nat.pow (Nat.mod (Nat.mul
        (Nat.mod (Nat.pow (p8 m b (Nat.div e 64)) 8) m)
        (Nat.mod (Nat.pow b (Nat.mod (Nat.div e 8) 8)) m)) m) 8) m)
        (Nat.mod (Nat.pow b (Nat.mod e 8)) m)) m

private theorem pow8_step (m b a c : Nat) :
    (((b ^ a % m) ^ 8 % m) * (b ^ c % m)) % m = b ^ (8 * a + c) % m := by
  rw [← Nat.pow_mod, ← Nat.mul_mod, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm a 8]

theorem p8_eq (m b e : Nat) : p8 m b e = b ^ e % m := by
  unfold p8
  cases Nat.blt e 8
  · change (((b ^ (e / 8) % m) ^ 8 % m) * (b ^ (e % 8) % m)) % m = _
    rw [pow8_step]; congr 2; omega
  · rfl

theorem fastPow_eq (m b e : Nat) : fastPow m b e = b ^ e % m := by
  unfold fastPow
  cases Nat.blt e 64
  · cases Nat.blt e 512
    · change (((((p8 m b (e / 64)) ^ 8 % m * (b ^ ((e / 8) % 8) % m)) % m) ^ 8 % m) * (b ^ (e % 8) % m)) % m = _
      rw [p8_eq, pow8_step, pow8_step]; congr 2; omega
    · change (((p8 m b (e / 8)) ^ 8 % m) * (b ^ (e % 8) % m)) % m = _
      rw [p8_eq, pow8_step]; congr 2; omega
  · exact p8_eq m b e

def fastGoodResidue (p r q : Nat) : Bool :=
  match Nat.mod r q with
  | 0 => false
  | t + 1 => !(Nat.beq (fastPow q (t + 1) (Nat.div (Nat.sub q 1) p)) 1)

theorem fastGoodResidue_eq (p r q : Nat) : fastGoodResidue p r q = goodResidue p r q := by
  unfold fastGoodResidue goodResidue
  cases hm : Nat.mod r q with
  | zero => change false = (decide (r % q ≠ 0) && _); rw [show r % q = 0 from hm]; simp
  | succ t =>
    dsimp only
    rw [fastPow_eq, PackedCompute.power_eq]
    change (!(Nat.beq ((t + 1) ^ ((q - 1) / p) % q) 1)) =
      (decide (r % q ≠ 0) && decide ((r % q) ^ ((q - 1) / p) % q ≠ 1))
    rw [show r % q = t + 1 from hm]
    simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
    cases hb : Nat.beq ((t + 1) ^ ((q - 1) / p) % q) 1 with
    | true => have h1 := Nat.eq_of_beq_eq_true hb; simp [h1]
    | false =>
      have hne1 : (t + 1) ^ ((q - 1) / p) % q ≠ 1 := fun h => by rw [h] at hb; cases hb
      simp [hne1]

def rowOk (b : Book) (n r : Nat) : Bool :=
  b.all (fun e => (Nat.blt n 9 || Nat.blt e.1 n) || e.2.any (fastGoodResidue e.1 r))

def rowOkTimed (tb : TimedBook) (n r : Nat) : Bool :=
  tb.all (fun e => (Nat.blt n 9 || Nat.blt e.1 n) || e.2.any (fun x => fastGoodResidue e.1 r x.1))

theorem rowOkTimed_eq (tb : TimedBook) (n r : Nat) : rowOkTimed tb n r = rowOk (toBook tb) n r := by
  simp [rowOkTimed, rowOk, toBook, List.all_map, List.any_map, Function.comp_def]

theorem witness_of_rowOk {M n p r : ℕ} {book : Book} {f : ℕ → ℕ}
    (hrow : rowOk book n r = true) (hvalid : validBook M book = true)
    (hres : f n % M = r) (hmem : p ∈ book.map Prod.fst) (h9 : 9 ≤ n) (hnp : n ≤ p) :
    ∃ q : ℕ, q.Prime ∧ p ∣ q - 1 ∧ (f n : ZMod q) ≠ 0 ∧ (f n : ZMod q) ^ ((q - 1) / p) ≠ 1 := by
  obtain ⟨⟨p', qs⟩, he, hep⟩ := List.mem_map.mp hmem
  change p' = p at hep; subst p'
  have h1 := List.all_eq_true.mp hrow _ he
  have hskip1 : Nat.blt n 9 = false := by
    rw [Bool.eq_false_iff]; intro hlt; rw [Nat.blt_eq] at hlt; omega
  have hskip2 : Nat.blt p n = false := by
    rw [Bool.eq_false_iff]; intro hlt; rw [Nat.blt_eq] at hlt; omega
  have hgood : qs.any (fastGoodResidue p r) = true := by simpa [hskip1, hskip2] using h1
  obtain ⟨q, hq, hg⟩ := List.any_eq_true.mp hgood
  rw [fastGoodResidue_eq] at hg
  obtain ⟨hprime, hd, hqM⟩ := validBook_entry hvalid he hq
  let t := r % q
  have ht : t = f n % q := by dsimp [t]; rw [← hres, Nat.mod_mod_of_dvd _ hqM]
  change (decide (t ≠ 0) && decide (PackedCompute.power q t ((q - 1) / p) ≠ 1)) = true at hg
  rw [Bool.and_eq_true] at hg
  have not0 : t ≠ 0 := of_decide_eq_true hg.1
  have not1 : t ^ ((q - 1) / p) % q ≠ 1 := by rw [← PackedCompute.power_eq]; exact of_decide_eq_true hg.2
  have cast_t : (t : ZMod q) = f n := by rw [ht, ZMod.natCast_mod]
  refine ⟨q, hprime, hd, fun hz => not0 (ht.trans (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz))), fun hz => ?_⟩
  let _ : Fact (1 < q) := ⟨hprime.one_lt⟩
  rw [← cast_t, ← Nat.cast_pow] at hz
  exact not1 (by simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val hz)

def updateSumRev (m : Nat) : Nat → List Nat → Nat → List Nat → Nat × List Nat
  | _, [], s, acc => (s, acc)
  | j, b :: bs, s, acc =>
    match fastPow m b j with
    | 0 => updateSumRev m (Nat.add j 1) bs s (0 :: acc)
    | v + 1 =>
      match Nat.add s (v + 1) with
      | 0 => updateSumRev m (Nat.add j 1) bs 0 ((v + 1) :: acc)
      | s' + 1 => updateSumRev m (Nat.add j 1) bs (s' + 1) ((v + 1) :: acc)

private theorem updateSumRev_eq (m : Nat) : ∀ j l s acc,
    updateSumRev m j l s acc = (s + (update m j l).sum, (update m j l).reverse ++ acc)
  | _, [], s, acc => by simp [updateSumRev, update]
  | j, b :: bs, s, acc => by
    unfold updateSumRev
    have hfp : fastPow m b j = power m b j := by rw [fastPow_eq, power_eq]
    cases hv : fastPow m b j with
    | zero =>
      dsimp only
      rw [updateSumRev_eq, update, ← hfp, hv]
      simp [List.sum_cons, List.reverse_cons, List.append_assoc]
    | succ v =>
      dsimp only
      rw [updateSumRev_eq, update, ← hfp, hv]
      change (s + (v + 1) + (update m (j + 1) bs).sum, (update m (j + 1) bs).reverse ++ (v + 1) :: acc) = _
      simp [List.sum_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc]

def stepRow (m nextN : Nat) (st : State) : Nat × State :=
  match Nat.mod (Nat.mul st.1 nextN) m with
  | 0 =>
    match updateSumRev m 2 st.2 0 [] with
    | (s, rev) =>
      match Nat.mod s m with
      | 0 => (0, (0, 0 :: rev.reverse))
      | r + 1 => (r + 1, (0, 0 :: rev.reverse))
  | fac + 1 =>
    match updateSumRev m 2 st.2 (fac + 1) [] with
    | (s, rev) =>
      match Nat.mod s m with
      | 0 => (0, (fac + 1, (fac + 1) :: rev.reverse))
      | r + 1 => (r + 1, (fac + 1, (fac + 1) :: rev.reverse))

theorem stepRow_eq (m nextN : Nat) (st : State) :
    stepRow m nextN st = ((step m nextN st).2.sum % m, step m nextN st) := by
  unfold stepRow step
  cases hf : Nat.mod (Nat.mul st.1 nextN) m with
  | zero =>
    dsimp only
    simp only [updateSumRev_eq, List.append_nil, List.reverse_reverse, Nat.zero_add,
      show st.1 * nextN % m = 0 from hf, List.sum_cons]
    cases hr : Nat.mod (update m 2 st.2).sum m with
    | zero => exact Prod.ext (Eq.symm hr) rfl
    | succ r => exact Prod.ext (Eq.symm hr) rfl
  | succ fac =>
    dsimp only
    simp only [updateSumRev_eq, List.append_nil, List.reverse_reverse,
      show st.1 * nextN % m = fac + 1 from hf, List.sum_cons]
    cases hr : Nat.mod (fac + 1 + (update m 2 st.2).sum) m with
    | zero => exact Prod.ext (Eq.symm hr) rfl
    | succ r => exact Prod.ext (Eq.symm hr) rfl

def reduceListRev (m : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc =>
    match Nat.mod x m with
    | 0 => reduceListRev m xs (0 :: acc)
    | v + 1 => reduceListRev m xs ((v + 1) :: acc)

private theorem reduceListRev_eq (m : Nat) : ∀ l acc,
    reduceListRev m l acc = (l.map (· % m)).reverse ++ acc
  | [], acc => rfl
  | x :: xs, acc => by
    unfold reduceListRev
    cases hx : Nat.mod x m with
    | zero => dsimp only; rw [reduceListRev_eq]; change _ = (x % m :: xs.map (· % m)).reverse ++ acc; rw [show x % m = 0 from hx]; simp [List.reverse_cons, List.append_assoc]
    | succ v => dsimp only; rw [reduceListRev_eq]; change _ = (x % m :: xs.map (· % m)).reverse ++ acc; rw [show x % m = v + 1 from hx]; simp [List.reverse_cons, List.append_assoc]

def reduceStateStrict (m : Nat) (st : State) : State :=
  match Nat.mod st.1 m with
  | 0 => (0, (reduceListRev m st.2 []).reverse)
  | f + 1 => (f + 1, (reduceListRev m st.2 []).reverse)

theorem reduceStateStrict_eq (m : Nat) (st : State) : reduceStateStrict m st = reduceState m st := by
  unfold reduceStateStrict reduceState
  rw [reduceListRev_eq, List.append_nil, List.reverse_reverse]
  cases hf : Nat.mod st.1 m with
  | zero => exact Prod.ext (Eq.symm hf) rfl
  | succ f => exact Prod.ext (Eq.symm hf) rfl

def advance (m : Nat) : Nat → Nat → State → State
  | 0, _, s => s
  | k + 1, n, s =>
    match stepRow m (Nat.add n 1) s with
    | (_, s') => advance m k (Nat.add n 1) s'

theorem advance_eq (m : Nat) : ∀ k n, advance m k n (state m n) = state m (n + k)
  | 0, n => rfl
  | k + 1, n => by
    simp only [advance, stepRow_eq]
    change advance m k (n + 1) (state m (n + 1)) = state m (n + (k + 1))
    rw [advance_eq m k (n + 1), Nat.add_assoc, Nat.add_comm 1 k]

def runRows (b : Book) (m : Nat) : Nat → Nat → State → Option State
  | 0, _, s => some s
  | k + 1, n, s =>
    match stepRow m (Nat.add n 1) s with
    | (r, s') =>
      match rowOk b (Nat.add n 1) r with
      | true => runRows b m k (Nat.add n 1) s'
      | false => none

def runRowsTimed (tb : TimedBook) (m : Nat) : Nat → Nat → State → Option State
  | 0, _, s => some s
  | k + 1, n, s =>
    match stepRow m (Nat.add n 1) s with
    | (r, s') =>
      match rowOkTimed tb (Nat.add n 1) r with
      | true => runRowsTimed tb m k (Nat.add n 1) s'
      | false => none

theorem runRowsTimed_eq (tb : TimedBook) (m : Nat) : ∀ k n s,
    runRowsTimed tb m k n s = runRows (toBook tb) m k n s
  | 0, _, _ => rfl
  | k + 1, n, s => by
    unfold runRowsTimed runRows
    cases stepRow m (Nat.add n 1) s with
    | mk r s' =>
      dsimp only
      rw [rowOkTimed_eq]
      cases rowOk (toBook tb) (Nat.add n 1) r <;> [rfl; exact runRowsTimed_eq tb m k (Nat.add n 1) s']

theorem runRows_sound (b : Book) (m : Nat) (hval : validBook m b = true) :
    ∀ k n s', runRows b m k n (state m n) = some s' →
      state m (n + k) = s' ∧
      ∀ j p, n + 1 ≤ j → j ≤ n + k → 9 ≤ j → j ≤ p → p ∈ b.map Prod.fst →
        ∃ q : ℕ, q.Prime ∧ p ∣ q - 1 ∧ (seq j : ZMod q) ≠ 0 ∧ (seq j : ZMod q) ^ ((q - 1) / p) ≠ 1
  | 0, n, s', h => by
    simp only [runRows, Option.some.injEq] at h
    exact ⟨h, fun j _ h1 h2 => by omega⟩
  | k + 1, n, s', h => by
    simp only [runRows, stepRow_eq] at h
    change (match rowOk b (n + 1) ((state m (n + 1)).2.sum % m) with
      | true => runRows b m k (n + 1) (state m (n + 1))
      | false => none) = some s' at h
    cases hrow : rowOk b (n + 1) ((state m (n + 1)).2.sum % m) with
    | false => rw [hrow] at h; cases h
    | true =>
      rw [hrow] at h
      have hrec := runRows_sound b m hval k (n + 1) s' h
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrec.1, fun j p hj1 hj2 h9 hjp hp => ?_⟩
      by_cases hjeq : j = n + 1
      · subst hjeq
        exact witness_of_rowOk hrow hval (state_sum m (n + 1)).symm hp h9 hjp
      · exact hrec.2 j p (by omega) (by omega) h9 hjp hp

end OeisA113258.BookCheck
end


section
namespace OeisA113258.Interval9To100
open PackedCompute BookCheck

def b0 : Book := [(11,[23,67]),(13,[53]),(17,[103,137]),(19,[191]),(23,[47]),(29,[59,233]),(31,[311]),(37,[149,223]),(41,[83,739]),(43,[173,431]),(47,[283,659]),(53,[107]),(59,[709]),(61,[367]),(67,[269]),(71,[569,853]),(73,[293]),(79,[317,1423]),(83,[167]),(89,[179,1069]),(97,[389]),(101,[607]),(103,[619]),(107,[643,857]),(109,[1091]),(113,[227,1583]),(127,[509,2287]),(131,[263,787]),(137,[823]),(139,[557]),(149,[1193]),(151,[907]),(157,[1571,3769]),(163,[653,2609]),(167,[2339,5011]),(173,[347,1039]),(179,[359,1433]),(181,[1087,1811]),(191,[383,2293]),(193,[773,1931])]
def b1 : Book := [(197,[3547]),(199,[797,2389]),(211,[2111]),(223,[2677,6691]),(227,[5449,5903]),(229,[2749]),(233,[467]),(239,[479]),(241,[1447]),(251,[503]),(257,[1543]),(263,[1579]),(269,[2153]),(271,[1627]),(277,[1109,1663]),(281,[563]),(283,[1699]),(293,[587]),(307,[1229]),(311,[1867]),(313,[1879]),(317,[8243]),(331,[1987]),(337,[3371]),(347,[2083]),(349,[3491]),(353,[4943]),(359,[719]),(367,[2203]),(373,[1493,2239]),(379,[4549]),(383,[4597]),(389,[9337]),(397,[2383]),(401,[3209]),(409,[1637]),(419,[839,5867]),(421,[4211]),(431,[863]),(433,[1733])]
def b2 : Book := [(439,[4391]),(443,[887]),(449,[3593]),(457,[13711]),(461,[2767]),(463,[5557]),(467,[2803]),(479,[3833,5749]),(487,[1949,4871]),(491,[983]),(499,[1997]),(503,[3019]),(509,[1019]),(521,[16673]),(523,[5231,6277]),(541,[9739]),(547,[5471]),(557,[3343]),(563,[7883]),(569,[6829,10243]),(571,[5711]),(577,[2309]),(587,[8219]),(593,[1187]),(599,[4793]),(601,[3607]),(607,[3643]),(613,[6131]),(617,[4937]),(619,[2477]),(631,[6311,7573]),(641,[1283]),(643,[7717]),(647,[9059]),(653,[1307]),(659,[1319]),(661,[3967,7933]),(673,[2693]),(677,[5417,9479]),(683,[1367])]
def b3 : Book := [(691,[6911]),(701,[12619,21031]),(709,[2837]),(719,[1439]),(727,[2909]),(733,[7331]),(739,[2957]),(743,[1487]),(751,[4507]),(757,[12113]),(761,[1523]),(769,[7691]),(773,[4639]),(787,[4723]),(797,[4783]),(809,[1619,6473]),(811,[8111]),(821,[6569]),(823,[8231,19753]),(827,[11579]),(829,[8291]),(839,[10069,25171]),(853,[3413]),(857,[6857]),(859,[18899]),(863,[5179]),(877,[14033]),(881,[15859]),(883,[3533]),(887,[5323]),(907,[5443]),(911,[1823]),(919,[3677]),(929,[7433]),(937,[5623]),(941,[5647]),(947,[5683]),(953,[1907]),(967,[15473]),(971,[5827])]
def b4 : Book := [(977,[7817]),(983,[13763]),(991,[17839]),(997,[3989]),(1009,[10091]),(1013,[2027]),(1019,[2039]),(1021,[10211]),(1031,[2063]),(1033,[4133]),(1039,[4157]),(1049,[2099]),(1051,[12613]),(1061,[6367]),(1063,[4253]),(1069,[10691]),(1087,[4349]),(1091,[6547]),(1093,[4373]),(1097,[15359]),(1103,[2207]),(1109,[13309]),(1117,[6703]),(1123,[4493]),(1129,[4517]),(1151,[6907]),(1153,[25367]),(1163,[37217]),(1171,[7027]),(1181,[14173]),(1187,[9497]),(1193,[7159]),(1201,[7207]),(1213,[14557]),(1217,[29209]),(1223,[2447]),(1229,[2459]),(1231,[19697]),(1237,[19793]),(1249,[12491])]
def b5 : Book := [(1259,[17627]),(1277,[25541]),(1279,[12791]),(1283,[7699]),(1289,[2579,10313]),(1291,[12911]),(1297,[5189]),(1301,[26021]),(1303,[20849]),(1307,[10457]),(1319,[23743]),(1321,[7927]),(1327,[5309]),(1361,[8167]),(1367,[10937]),(1373,[16477]),(1381,[8287]),(1399,[25183]),(1409,[2819]),(1423,[5693,8539]),(1427,[8563]),(1429,[5717]),(1433,[8599]),(1439,[2879]),(1447,[34729]),(1451,[2903]),(1453,[5813]),(1459,[14591]),(1471,[23537]),(1481,[2963]),(1483,[14831]),(1487,[8923]),(1489,[14891]),(1493,[20903]),(1499,[2999]),(1511,[3023]),(1523,[21323]),(1531,[9187]),(1543,[6173]),(1549,[6197])]
def b6 : Book := [(1553,[9319]),(1559,[3119]),(1567,[6269]),(1571,[12569]),(1579,[6317]),(1583,[3167]),(1597,[6389]),(1601,[3203]),(1607,[9643]),(1609,[16091]),(1613,[9679]),(1619,[12953]),(1621,[29179]),(1627,[29287]),(1637,[62207]),(1657,[26513]),(1663,[6653]),(1667,[13337]),(1669,[16691]),(1693,[10159]),(1697,[13577]),(1699,[20389]),(1709,[20509]),(1721,[34421]),(1723,[17231]),(1733,[3467,10399]),(1741,[38303]),(1747,[17471]),(1753,[7013]),(1759,[31663]),(1777,[7109]),(1783,[21397]),(1787,[10723]),(1789,[17891,32203]),(1801,[21613]),(1811,[3623]),(1823,[10939]),(1831,[10987]),(1847,[11083]),(1861,[74441])]
def b7 : Book := [(1867,[18671]),(1871,[14969]),(1873,[11239]),(1877,[15017]),(1879,[7517,22549]),(1889,[3779]),(1901,[3803,68437]),(1907,[11443]),(1913,[26783,38261]),(1931,[3863]),(1933,[23197]),(1949,[35083]),(1951,[42923]),(1973,[3947]),(1979,[39581]),(1987,[7949]),(1993,[11959]),(1997,[87869]),(1999,[19991]),(2003,[4007]),(2011,[24133]),(2017,[8069]),(2027,[12163]),(2029,[8117]),(2039,[4079]),(2053,[94439]),(2063,[4127]),(2069,[4139,16553]),(2081,[12487]),(2083,[33329]),(2087,[37567]),(2089,[45959]),(2099,[25189]),(2111,[16889]),(2113,[25357]),(2129,[4259]),(2131,[59669]),(2137,[12823]),(2141,[4283]),(2143,[8573])]
def b8 : Book := [(2153,[12919]),(2161,[12967]),(2179,[47939]),(2203,[13219]),(2207,[17657]),(2213,[26557]),(2221,[13327]),(2237,[31319]),(2239,[22391]),(2243,[71777]),(2251,[22511]),(2267,[45341]),(2269,[22691]),(2273,[4547]),(2281,[13687]),(2287,[13723]),(2293,[9173]),(2297,[32159]),(2309,[32327]),(2311,[27733]),(2333,[13999]),(2339,[4679]),(2341,[42139]),(2347,[14083]),(2351,[4703]),(2357,[14143]),(2371,[52163]),(2377,[42787]),(2381,[28573]),(2383,[9533]),(2389,[28669,43003]),(2393,[4787]),(2399,[4799]),(2411,[19289]),(2417,[14503]),(2423,[29077]),(2437,[9749]),(2441,[48821]),(2447,[14683]),(2459,[4919])]
def b9 : Book := [(2467,[24671]),(2473,[39569]),(2477,[34679]),(2503,[25031]),(2521,[30253]),(2531,[15187]),(2539,[25391]),(2543,[5087]),(2549,[5099]),(2551,[15307]),(2557,[46027]),(2579,[30949]),(2591,[46639]),(2593,[15559]),(2609,[20873]),(2617,[26171]),(2621,[15727]),(2633,[94789]),(2647,[10589]),(2657,[37199]),(2659,[26591]),(2663,[31957]),(2671,[26711]),(2677,[10709]),(2683,[10733,42929]),(2687,[37619]),(2689,[26891]),(2693,[5387]),(2699,[5399]),(2707,[43313]),(2711,[16267]),(2713,[10853]),(2719,[27191]),(2729,[32749]),(2731,[60083]),(2741,[5483]),(2749,[82471]),(2753,[5507]),(2767,[11069,16603]),(2777,[55541])]
def b10 : Book := [(2789,[33469]),(2791,[16747]),(2797,[44753]),(2801,[22409]),(2803,[11213]),(2819,[5639,33829]),(2833,[33997]),(2837,[22697]),(2843,[90977]),(2851,[17107]),(2857,[28571]),(2861,[17167]),(2879,[34549]),(2887,[11549]),(2897,[17383]),(2903,[5807,17419]),(2909,[52363]),(2917,[70009]),(2927,[23417]),(2939,[5879]),(2953,[11813]),(2957,[41399]),(2963,[5927]),(2969,[5939]),(2971,[17827]),(2999,[23993]),(3001,[30011]),(3011,[96353]),(3019,[36229]),(3023,[6047]),(3037,[12149]),(3041,[24329]),(3049,[12197]),(3061,[18367]),(3067,[12269]),(3079,[73897]),(3083,[36997]),(3089,[55603,61781]),(3109,[12437]),(3119,[24953,74857])]
def b11 : Book := [(3121,[49937]),(3137,[25097]),(3163,[12653]),(3167,[114013]),(3169,[95071]),(3181,[19087]),(3187,[50993,57367]),(3191,[95731]),(3203,[19219]),(3209,[25673]),(3217,[51473]),(3221,[38653]),(3229,[12917]),(3251,[19507]),(3253,[32531,110603]),(3257,[19543,45599]),(3259,[13037]),(3271,[71963]),(3299,[6599]),(3301,[52817,59419]),(3307,[13229]),(3313,[99391]),(3319,[33191]),(3323,[39877]),(3329,[6659]),(3331,[33311]),(3343,[73547]),(3347,[26777]),(3359,[6719]),(3361,[53777]),(3371,[60679]),(3373,[80953]),(3389,[6779]),(3391,[20347]),(3407,[20443]),(3413,[6827]),(3433,[20599]),(3449,[6899]),(3457,[13829]),(3461,[27689])]
def b12 : Book := [(3463,[34631]),(3467,[27737]),(3469,[13877]),(3491,[6983]),(3499,[13997]),(3511,[21067]),(3517,[35171]),(3527,[21163]),(3529,[35291]),(3533,[42397]),(3539,[7079]),(3541,[21247]),(3547,[21283]),(3557,[85369]),(3559,[35591]),(3571,[42853]),(3581,[21487]),(3583,[21499]),(3593,[7187]),(3607,[57713]),(3613,[36131]),(3617,[72341]),(3623,[7247]),(3631,[21787]),(3637,[14549]),(3643,[21859]),(3659,[73181]),(3671,[22027,44053]),(3673,[22039]),(3677,[22063]),(3691,[22147,44293]),(3697,[88729]),(3701,[74021]),(3709,[66763]),(3719,[29753]),(3727,[89449]),(3733,[44797]),(3739,[14957]),(3761,[7523,22567]),(3767,[30137])]
def b13 : Book := [(3769,[15077]),(3779,[7559]),(3793,[15173]),(3797,[22783]),(3803,[7607]),(3821,[7643]),(3823,[38231]),(3833,[229981]),(3847,[61553]),(3851,[7703]),(3853,[15413]),(3863,[7727]),(3877,[108557]),(3881,[46573]),(3889,[38891]),(3907,[15629]),(3911,[7823]),(3917,[31337]),(3919,[39191]),(3923,[23539]),(3929,[47149]),(3931,[62897]),(3943,[15773]),(3947,[55259]),(3967,[39671,63473]),(3989,[47869]),(4001,[24007]),(4003,[24019]),(4007,[24043]),(4013,[48157]),(4019,[8039]),(4021,[72379]),(4027,[64433]),(4049,[48589]),(4051,[64817]),(4057,[16229]),(4073,[8147]),(4079,[32633]),(4091,[24547]),(4093,[49117])]
def b14 : Book := [(4099,[73783]),(4111,[49333]),(4127,[24763]),(4129,[49549]),(4133,[24799]),(4139,[33113]),(4153,[24919]),(4157,[24943]),(4159,[91499]),(4177,[41771]),(4201,[67217]),(4211,[8423]),(4217,[25303]),(4219,[168761]),(4229,[59207]),(4231,[50773]),(4241,[25447]),(4243,[101833,127291]),(4253,[85061]),(4259,[51109]),(4261,[42611]),(4271,[8543]),(4273,[17093]),(4283,[85661]),(4289,[34313]),(4297,[17189]),(4327,[43271]),(4337,[60719]),(4339,[43391]),(4349,[8699]),(4357,[78427]),(4363,[69809]),(4373,[8747]),(4391,[8783]),(4397,[61559]),(4409,[8819]),(4421,[79579]),(4423,[26539]),(4441,[26647]),(4447,[17789])]
def b15 : Book := [(4451,[89021]),(4457,[115883]),(4463,[62483]),(4481,[8963]),(4483,[98627]),(4493,[26959]),(4507,[27043]),(4513,[45131]),(4517,[27103]),(4519,[18077]),(4523,[54277]),(4547,[27283]),(4549,[45491]),(4561,[27367]),(4567,[18269]),(4583,[119159]),(4591,[128549]),(4597,[27583]),(4603,[18413]),(4621,[101663]),(4637,[27823]),(4639,[102059]),(4643,[55717]),(4649,[111577]),(4651,[46511]),(4657,[27943]),(4663,[74609]),(4673,[65423]),(4679,[56149]),(4691,[37529]),(4703,[28219]),(4721,[84979]),(4723,[160583]),(4729,[18917]),(4733,[9467,123059]),(4751,[95021]),(4759,[19037]),(4783,[57397]),(4787,[28723]),(4789,[19157])]
def b16 : Book := [(4793,[9587]),(4799,[38393]),(4801,[28807]),(4813,[28879]),(4817,[125243]),(4831,[48311]),(4861,[29167]),(4871,[9743]),(4877,[68279]),(4889,[39113]),(4903,[49031]),(4909,[58909]),(4919,[9839]),(4931,[29587]),(4933,[29599]),(4937,[69119]),(4943,[9887]),(4951,[89119]),(4957,[89227]),(4967,[29803]),(4969,[59629]),(4973,[69623]),(4987,[19949]),(4993,[19973]),(4999,[19997]),(5003,[10007]),(5009,[90163]),(5011,[50111]),(5021,[40169]),(5023,[30139]),(5039,[10079]),(5051,[10103]),(5059,[50591]),(5077,[81233]),(5081,[10163]),(5087,[40697]),(5099,[71387]),(5101,[112223]),(5107,[30643]),(5113,[51131])]
def b17 : Book := [(5119,[20477,92143]),(5147,[41177]),(5153,[61837]),(5167,[186013]),(5171,[10343]),(5179,[20717]),(5189,[41513]),(5197,[20789]),(5209,[93763]),(5227,[397253,407707]),(5231,[10463]),(5233,[115127]),(5237,[41897]),(5261,[31567]),(5273,[63277]),(5279,[10559]),(5281,[31687]),(5297,[74159]),(5303,[10607]),(5309,[42473]),(5323,[53231]),(5333,[10667,63997]),(5347,[32083]),(5351,[107021]),(5381,[43049]),(5387,[32323]),(5393,[32359]),(5399,[10799]),(5407,[32443]),(5413,[32479]),(5417,[32503]),(5419,[65029]),(5431,[32587,54311]),(5437,[54371]),(5441,[10883]),(5443,[21773]),(5449,[185267]),(5471,[98479]),(5477,[76679]),(5479,[120539])]
def b18 : Book := [(5483,[109661]),(5501,[11003]),(5503,[22013]),(5507,[132169,165211]),(5519,[77267]),(5521,[88337]),(5527,[22109]),(5531,[44249]),(5557,[22229]),(5563,[55631]),(5569,[22277]),(5573,[66877]),(5581,[33487]),(5591,[33547]),(5623,[33739]),(5639,[11279]),(5641,[327179]),(5647,[90353]),(5651,[101719]),(5653,[22613]),(5657,[147083]),(5659,[22637]),(5669,[79367]),(5683,[136393]),(5689,[56891]),(5693,[34159]),(5701,[125423]),(5711,[11423]),(5717,[34303]),(5737,[160637]),(5741,[11483]),(5743,[22973]),(5749,[103483]),(5779,[23117]),(5783,[80963]),(5791,[34747]),(5801,[34807]),(5807,[34843]),(5813,[209269]),(5821,[58211])]
def b19 : Book := [(5827,[34963]),(5839,[23357]),(5843,[35059]),(5849,[11699]),(5851,[35107]),(5857,[163997]),(5861,[46889,105499]),(5867,[82139]),(5869,[70429]),(5879,[70549]),(5881,[70573]),(5897,[82559]),(5903,[11807]),(5923,[130307]),(5927,[47417]),(5939,[47513]),(5953,[23813]),(5981,[215317]),(5987,[35923])]
def book : Book := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19

def checkInterval : Bool :=
  match bookModulus book with
  | 0 => false
  | m + 1 =>
    let s0 := advance (m + 1) 8 0 (1 % (m + 1), [])
    (runRows book (m + 1) 92 8 s0).isSome

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allCells : checkInterval = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validNoMod : validBookNoMod book = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem keysByGcd : book.map Prod.fst = gcdPrimeKeys 9 6000 := by decide +kernel

theorem certificates_up_to_100 (n p : ℕ) (hn : 9 ≤ n) (h100 : n ≤ 100)
    (hp : p.Prime) (hnp : n ≤ p) (h6 : p < 6000) :
    ∃ q : ℕ, q.Prime ∧ p ∣ q-1 ∧ (seq n : ZMod q) ≠ 0 ∧
      (seq n : ZMod q)^((q-1)/p) ≠ 1 := by
  have hchk := allCells
  unfold checkInterval at hchk
  cases hm : bookModulus book with
  | zero => rw [hm] at hchk; cases hchk
  | succ m =>
    rw [hm] at hchk
    dsimp only at hchk
    have hs0 : advance (m + 1) 8 0 (1 % (m + 1), []) = state (m + 1) 8 := by
      simpa [state] using advance_eq (m + 1) 8 0
    rw [hs0, Option.isSome_iff_exists] at hchk
    obtain ⟨s', hs'⟩ := hchk
    have hkey : p ∈ book.map Prod.fst := by
      rw [keysByGcd, gcdPrimeKeys_eq, mem_primeKeys]
      exact ⟨by omega, h6, hp⟩
    exact (runRows_sound book (m + 1) (hm ▸ validBook_of_noMod validNoMod) 92 8 s' hs').2
      n p (by omega) (by omega) hn hnp hkey

end OeisA113258.Interval9To100
end

section
namespace OeisA113258

/- Unconditionally exclude every exponent with a prime factor below 6000
for all indices 5 through 100. -/
theorem no_perfect_power_through_100_of_small_factor {n b e p : ℕ}
    (hn : 5 ≤ n) (h100 : n ≤ 100) (he : 2 ≤ e) (hp : p.Prime)
    (hd : p ∣ e) (h6 : p < 6000) : a n ≠ b^e := by
  intro heq
  by_cases hs : n ≤ 8
  · exact ne_power_five_to_eight hn hs he heq
  have hnp := exponent_factors_ge_index hn hp hd he heq
  obtain ⟨j, hj⟩ := hd
  have hpow : a n = (b^j)^p := by rw [heq, hj, ← pow_mul, Nat.mul_comm p j]
  obtain ⟨q, hq, hpq, hz, hw⟩ :=
    Interval9To100.certificates_up_to_100 n p (by omega) h100 hp hnp h6
  exact exclude_power_by_witness (t := a n) hq hpq hz hw _ hpow

/- At every index from 5 to 100, the stated special case of Laurent's
Corollary 2 alone suffices to exclude all nontrivial powers. -/
end OeisA113258
end
