import Conjectures.Cuts.Refute50dedb139308a54a51ea6c26.PowerGap

section
namespace OeisA113258.PackedCompute

/- Bounded local exponents use natural-number powers directly. Larger exponents split in base 8. -/
def powerAux (m b : Nat) : Nat → Nat → Nat
  | 0,e => b^e % m
  | k+1,e =>
    if e < 8 then b^e % m else
      let t := powerAux m b k (e/8)
      ((t^8 % m) * (b^(e % 8) % m)) % m

def power (m b e : Nat) : Nat :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow b (Nat.div e 16)) m) 16)
    (Nat.pow b (Nat.mod e 16))) m

def update (m : Nat) : Nat → List Nat → List Nat
  | _,[] => []
  | j,b::bs => power m b j :: update m (j+1) bs

/- From the terms and n! at n, produce their new values at n+1. -/
def step (m nextN : Nat) (st : Nat × List Nat) : Nat × List Nat :=
  let factorial := st.1 * nextN % m
  (factorial, factorial :: update m 2 st.2)

def state (m : Nat) : Nat → Nat × List Nat
  | 0 => (1 % m, [])
  | n+1 => step m (n+1) (state m n)

/- Check a whole interval using the triangular recurrence exactly once per row. -/
def replay (m : Nat) : Nat → Nat × List Nat → List Nat → Bool
  | _, _, [] => true
  | n, st, r::rs =>
    let next := step m (n+1) st
    next.2.sum % m == r && replay m (n+1) next rs

end OeisA113258.PackedCompute
end

section
namespace OeisA113258.BookCheck

abbrev Book := List (Nat × List Nat)

def goodResidue (p r q : Nat) : Bool :=
  let t := r % q
  decide (t ≠ 0) && decide (PackedCompute.power q t ((q-1)/p) ≠ 1)

def cells (p : Nat) (qs : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | n, r::rs =>
    (decide (n < 9 ∨ p < n) || qs.any (goodResidue p r)) && cells p qs (n+1) rs

def checked (start : Nat) (rs : List Nat) (book : Book) : Bool :=
  book.all (fun entry => cells entry.1 entry.2 start rs)

end OeisA113258.BookCheck

namespace OeisA113258.BookCheck
theorem checked_append (n : Nat) (rs : List Nat) (b c : Book) :
    checked n rs (b++c) = (checked n rs b && checked n rs c) := by
  simp [checked]
end OeisA113258.BookCheck
end

section
namespace OeisA113258.BookCheck

/- Small, executable primality test for the prime moduli and exponent keys. -/
def primeTrial (q : Nat) : Bool :=
  decide (2 ≤ q) && (List.range (q.sqrt+1)).all (fun d => decide (d < 2 ∨ q % d ≠ 0))

/- Prime exponent keys in the half-open interval [lo, hi). -/
def primeKeys (lo hi : Nat) : List Nat :=
  (List.range' lo (hi-lo)).filter primeTrial

/- Arithmetic conditions on the entries of a packed witness table. -/
def fastValidBook (M : Nat) (book : Book) : Bool :=
  book.all (fun e => e.2.all (fun q => primeTrial q && decide (e.1 ∣ q-1 ∧ q ∣ M)))

end OeisA113258.BookCheck
end

section
/- Soundness of the packed residue-table verifier. -/

namespace OeisA113258.BookCheck

/- Check each modulus for primality, exponent compatibility and divisibility of
the common modulus used to compute all residues at once. -/
def validBook (M : ℕ) (book : Book) : Bool :=
  book.all (fun e => e.2.all (fun q => decide (q.Prime ∧ e.1 ∣ q-1 ∧ q ∣ M)))

theorem validBook_entry {M : ℕ} {book : Book} (h : validBook M book = true)
    {e : ℕ × List ℕ} (he : e ∈ book) {q : ℕ} (hq : q ∈ e.2) :
    q.Prime ∧ e.1 ∣ q-1 ∧ q ∣ M := by
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h e he) q hq
  simpa using h'

private lemma PackedBookSound_cells_have_witness {p : ℕ} {qs : List ℕ} :
    ∀ (rs : List ℕ) (start i : ℕ) (hi : i < rs.length),
    cells p qs start rs = true → 9 ≤ start+i → start+i ≤ p →
    ∃ q ∈ qs, goodResidue p rs[i] q = true := by
  intro rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    intro start i hi hc hlo hle
    rw [cells, Bool.and_eq_true] at hc
    rcases i with _ | i
    · simp only [Nat.add_zero] at hlo hle
      have hskip : ¬ (start < 9 ∨ p < start) := by omega
      have hgood : qs.any (goodResidue p r) = true := by simpa [hskip] using hc.1
      exact List.any_eq_true.mp hgood
    · have hi' : i < rs.length := by simpa using hi
      exact ih (start+1) i hi' hc.2 (by omega) (by omega)

/- Turn an accepted block into the modular witness for an arbitrary sequence
whose residues agree with the packed entries. -/
theorem witness_of_checked
    (hpow : ∀ m b e, PackedCompute.power m b e = b^e % m)
    {M start n p : ℕ} {book : Book} {rs : List ℕ} {f : ℕ → ℕ}
    (hcheck : checked start rs book = true) (hvalid : validBook M book = true)
    (hres : ∀ i : Fin rs.length, f (start+i.val) % M = rs[i.val])
    (hmem : p ∈ book.map Prod.fst) (hs : start ≤ n) (hne : n < start+rs.length)
    (h9 : 9 ≤ n) (hnp : n ≤ p) :
    ∃ q : ℕ, q.Prime ∧ p ∣ q-1 ∧ (f n : ZMod q) ≠ 0 ∧
      (f n : ZMod q)^((q-1)/p) ≠ 1 := by
  obtain ⟨e, he, hep⟩ := List.mem_map.mp hmem
  rcases e with ⟨p',qs⟩
  change p' = p at hep
  subst p'
  have hc : cells p qs start rs = true := List.all_eq_true.mp hcheck _ he
  have hi : n-start < rs.length := by omega
  have hn : start + (n-start) = n := by omega
  obtain ⟨q, hq, hg⟩ := PackedBookSound_cells_have_witness rs start (n-start) hi hc (by omega) (by omega)
  obtain ⟨hprime, hd, hqM⟩ := validBook_entry hvalid he hq
  have heq := hres ⟨n-start,hi⟩
  change f (start+(n-start)) % M = rs[n-start] at heq
  rw [hn] at heq
  let t := rs[n-start] % q
  have ht : t = f n % q := by
    dsimp [t]
    rw [← heq, Nat.mod_mod_of_dvd _ hqM]
  change (decide (t ≠ 0) && decide (PackedCompute.power q t ((q-1)/p) ≠ 1)) = true at hg
  rw [Bool.and_eq_true] at hg
  obtain ⟨ht0, ht1⟩ := hg
  have not0 : t ≠ 0 := of_decide_eq_true ht0
  have not1 : t^((q-1)/p) % q ≠ 1 := by
    rw [← hpow]
    exact of_decide_eq_true ht1
  have cast_t : (t:ZMod q) = f n := by rw [ht,ZMod.natCast_mod]
  refine ⟨q,hprime,hd,?_,?_⟩
  · intro hz
    exact not0 (ht.trans (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)))
  · intro hz
    let _ : Fact (1 < q) := ⟨hprime.one_lt⟩
    rw [← cast_t, ← Nat.cast_pow] at hz
    exact not1 (by simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val hz)

end OeisA113258.BookCheck
end

section
namespace OeisA113258.BookCheck

theorem primeTrial_iff {q : ℕ} : primeTrial q = true ↔ q.Prime := by
  rw [primeTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2,h⟩
    refine ⟨h2, ?_⟩
    intro d hd hq hdvd
    have hr := of_decide_eq_true (h d (List.mem_range.mpr (by omega)))
    exact (hr.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2,h⟩
    refine ⟨h2, ?_⟩
    intro d hd
    rw [decide_eq_true_eq]
    by_cases hsmall : d<2
    · exact Or.inl hsmall
    · exact Or.inr (fun hz => h d (by omega) (by have := List.mem_range.mp hd; omega)
          (Nat.dvd_of_mod_eq_zero hz))

theorem mem_primeKeys {lo hi p : ℕ} :
    p ∈ primeKeys lo hi ↔ lo ≤ p ∧ p < hi ∧ p.Prime := by
  simp only [primeKeys, List.mem_filter, List.mem_range'_1, primeTrial_iff]
  constructor
  · rintro ⟨⟨hle,hlt⟩,hprime⟩
    exact ⟨hle, by omega, hprime⟩
  · rintro ⟨hle,hlt,hprime⟩
    exact ⟨⟨hle,by omega⟩,hprime⟩

theorem validBook_of_fast {M : ℕ} {book : Book} (h : fastValidBook M book = true) :
    validBook M book = true := by
  rw [validBook, List.all_eq_true]
  intro e he
  rw [List.all_eq_true]
  intro q hq
  have hw := List.all_eq_true.mp (List.all_eq_true.mp h e he) q hq
  simpa only [Bool.and_eq_true, primeTrial_iff, decide_eq_true_eq] using hw

end OeisA113258.BookCheck
end


section
namespace OeisA113258.PackedCompute

def seq (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (i+1).factorial ^ (n-i).factorial

theorem powerAux_eq (m b : ℕ) (k e : ℕ) : powerAux m b k e = b^e % m := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [powerAux]
    split
    · rfl
    · rw [ih]
      dsimp only
      rw [← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add]
      congr 2
      omega

theorem power_eq (m b e : ℕ) : power m b e = b^e % m := by
  change (((b^(e/16) % m)^16 * b^(e % 16)) % m) = _
  calc
    _ = (((b^(e/16))^16 % m) * (b^(e % 16) % m)) % m := by
      rw [Nat.mul_mod _ _ m, ← Nat.pow_mod]
    _ = ((b^(e/16))^16 * b^(e % 16)) % m := (Nat.mul_mod _ _ _).symm
    _ = _ := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 2
      omega

theorem update_ofFn (m j : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    update m j (List.ofFn f) = List.ofFn (fun i => power m (f i) (j+i.val)) := by
  induction n generalizing j with
  | zero => simp [update]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [update, Fin.val_zero, Nat.add_zero, List.cons.injEq, true_and]
    rw [ih]
    congr 1
    funext i
    simp only [Fin.val_succ]
    congr 1
    omega

theorem state_eq (m n : ℕ) : state m n =
    (n.factorial % m,List.ofFn (fun i : Fin n => (n-i.val).factorial^(i.val+1).factorial % m)) := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    rw [state, ih, step]
    simp only
    rw [Nat.factorial_succ, Nat.mod_mul_mod, Nat.mul_comm n.factorial, update_ofFn, List.ofFn_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.zero_add, Nat.factorial_one, pow_one,
      Prod.mk.injEq, List.cons.injEq, true_and, Nat.factorial_succ n]
    congr 1
    funext i
    rw [power_eq, ← Nat.pow_mod, ← pow_mul]
    simp only [Fin.val_succ, Nat.add_sub_add_right]
    congr 2
    rw [Nat.factorial_succ (i.val+1), Nat.mul_comm]
    congr 1
    omega

theorem state_sum (m n : ℕ) : (state m n).2.sum % m = seq n % m := by
  rw [state_eq, List.sum_ofFn, ← Finset.sum_nat_mod]
  unfold seq
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  calc
    _ = ∑ i : Fin n, ((Fin.rev i).val+1).factorial ^ (n-(Fin.rev i).val).factorial := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_rev]
      congr 2 <;> omega
    _ = _ := Equiv.sum_comp Fin.revPerm (fun i : Fin n => (i.val+1).factorial ^ (n-i.val).factorial)

theorem replay_sound {m start : ℕ} {rs : List ℕ}
    (hr : replay m start (state m start) rs = true) :
    ∀ i : Fin rs.length, seq (start+i.val+1) % m = rs[i] := by
  induction rs generalizing start with
  | nil => intro i; exact Fin.elim0 i
  | cons r rs ih =>
    change ((_ == r) && _) = true at hr
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp hr
    have h0 := (state_sum m (start+1)).symm.trans (beq_iff_eq.mp head)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h0
    · have h := ih (start := start+1) tail j
      simpa [Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm] using h

end OeisA113258.PackedCompute
end

section
namespace OeisA113258.PackedCompute
abbrev State := Nat × List Nat

def reduceState (m : Nat) (s : State) : State := (s.1 % m, s.2.map (· % m))

/- Check the residue emitted at each index and the full state passed to the next chunk. -/
def checkpoint (m : Nat) (last : State) : Nat → State → List Nat → Bool
  | _, s, [] => s == last
  | n, s, r::rs =>
    let t := step m (n+1) s
    t.2.sum % m == r && checkpoint m last (n+1) t rs

end OeisA113258.PackedCompute
end

section
/- # One-pass packed residual trace and its equivalent checkpoint verifier -/
namespace OeisA113258.Compact
open PackedCompute

/- Compute all residues of a certified block and its outgoing state together.
The block is traversed once when its result is materialized. -/
noncomputable def blockResult (m : Nat) : Nat → Nat → State → List Nat × State
  | 0,_,s => ([],s)
  | k+1,n,s =>
    let t := step m (n+1) s
    let tail := blockResult m k (n+1) t
    (t.2.sum % m :: tail.1, tail.2)

/- The computed residues and outgoing state always pass the existing
checkpoint verifier, for every modulus, number of steps, and incoming state. -/
theorem blockResult_spec (m k n : Nat) (s : State) :
    (blockResult m k n s).1.length = k ∧
    checkpoint m (blockResult m k n s).2 n s (blockResult m k n s).1 = true := by
  induction k generalizing n s with
  | zero => simp [blockResult,checkpoint]
  | succ k ih =>
    obtain ⟨hlen,hrun⟩ := ih (n+1) (step m (n+1) s)
    simp only [blockResult,List.length_cons, hlen,checkpoint,beq_self_eq_true,Bool.true_and,hrun,and_self]

/- Project the proof attached to a materialized result into the exact two
hypotheses used by both the initial and subsequent initial segment-chain blocks. -/
theorem verified_block {m k n : Nat} {s : State} {v : List Nat × State}
    (h : blockResult m k n s = v) :
    v.1.length = k ∧ checkpoint m v.2 n s v.1 = true := by
  rw [← h]
  exact blockResult_spec m k n s

end OeisA113258.Compact
end

section
namespace OeisA113258.PackedCompute

theorem checkpoint_sound {m n : Nat} {last : State} {rs : List Nat}
    (h : checkpoint m last n (state m n) rs = true) :
    replay m n (state m n) rs = true ∧ state m (n + rs.length) = last := by
  induction rs generalizing n with
  | nil => exact ⟨rfl,by simpa using (beq_iff_eq.mp h)⟩
  | cons r rs ih =>
    change ((_ == r) && _) = true at h
    obtain ⟨hhead,htail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hr,hend⟩ := ih (n:=n+1) htail
    constructor
    · exact Bool.and_eq_true_iff.mpr ⟨hhead,hr⟩
    · simpa [Nat.add_assoc,Nat.add_comm 1] using hend

theorem reduceState_correct {m k : Nat} (h : k ∣ m) (n : Nat) :
    reduceState k (state m n) = state k n := by
  rw [state_eq,state_eq,reduceState]
  simp only [Nat.mod_mod_of_dvd _ h, List.map_ofFn, Function.comp_def]

end OeisA113258.PackedCompute
end

section
namespace OeisA113258.BookCheck

/- The factorials are literal integers so that all trial checks share them. -/
def fac80 : Nat := 0x71864253b6affa79c2ea1bc52a6a1d446ca57e6ffc4196e88af1b894823817f63f40c910e81fcc940000000000000000000
def fac1024 : Nat := 0x2022f598887b1b677793eea7338140b96edd924fcab3a183421f3dcfe257e91fdb9fbda6fdc765c78087e0afb0469ee9dc04e88b57dbc8a8850c431640a70a5553f274cf95cf31ef50ff773bb46b4f14badbef976885d017edb30ca9d17100464466d8e2c424c4eb35a8ad96698ab9da18c5941a808585b16d700ea60fe4742b55d151d2fa72fb5314bf93374f6ba357b7e7b81928b2fcef3b564380dc3bd2d0d3580a28d5aead0d707cdd521cb09f953e45849e4ea04445db770f4473bfd62494ba215e1370df02adb30f0aec0dc9adccc96284cf6d8ffed1dd2833033d53dbb87f602c4c286f1c03b25795d45d8fd8d989a47ec52b856055b878c7329f655f487052c38bcd4a790b30277c68153bcb18a167e393143051e069b23b51d05cb8b0040c7086c76707d0d69400443d00223aaa1c24dc6aa22eeb60f1402efea0babf3f916fe20dfeca617d4a72b2818db64445eb896f589524c9803c6b97c05803e5333357ef9281627249eba91582c91ef846f3f0a84b92a079c62b33dd2419af649fbcc579686ae8fb54746b82b83fc3402833941f035b655216b02bb7a0b42ba292f70af8fd3c6922a2c065dd523c7723b37f1bba4f2411f9d917091b4c99c676242826777b15c868fa3e528596e5ce1ebe1634565a393a60c8d7daaa16b1bd7679f6f5e923569eefc0fbcea6da292fef18f19bc4b6306fc70161c9f19b75c55710ddd3a2d4edfa892b7184e2a601bf85b047b9b256a8338739e257ee896dadbfa43e08360591f78cd6a3d40e8c04beebd2e22f357d2fcf22ec25cb48ed2cee17f7a638ce99a83b6db18a25e6418e162c55479577a5b781703c46174b9b929095e732845329dde20b46d0ec7e74e90aff69906f485a24d40bae6190296d0218ce544d19db6fcdc55a624493b698ecbb01751e1a1ad46d2cf590df06e631bb6048680bd616f3e4d80b5c562d5660cf611154ad88ef87290d24ba9e89eebc2fd3cce8560a034f23134f9813c48debd014e2ccda5d947ecf35e2f40464199f5fa75900d1a2c47c50d1982caea69002fb8057c97f6eec6e1040202741885d11ad136965f70bbaa24ee85dd09dace0b2bc1008b3180a501be1e791f016fbf750ce18f1a4352b2caf0f01fa1d7020ea70f9bb3cdfce1b26b73172809e1dfa5ef33f4c89a3f6e4219d024f29cf91ecf25ae7620cdd6453351bf2e64e97212b56d7bdeb9c7fa700468ab881cda84380998f47e46a537948431b47f258fd092c739d207eeb3b91fe231adab484d6161b750c2cd6f77f650f76a8deac564d2da13a26650ee9aa992797601b1629d7ac4e540699eeb66183724dede658673e0a3b3b5c06a3c741c1c4aa746d7458000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/- A single gcd with k! detects compositeness when sqrt(q) ≤ k < q. -/
def gcdPrime (q : Nat) : Bool :=
  if q ≤ 80 then primeTrial q
  else if q.sqrt ≤ 80 then decide (Nat.gcd q fac80 = 1)
  else if q ≤ 1024 then primeTrial q
  else if q.sqrt ≤ 1024 then decide (Nat.gcd q fac1024 = 1)
  else primeTrial q

def gcdPrimeKeys (lo hi : Nat) := (List.range' lo (hi-lo)).filter gcdPrime
def gcdValidBook (M : Nat) (book : Book) :=
  book.all (fun e => e.2.all (fun q => gcdPrime q && decide (e.1 ∣ q-1 ∧ q ∣ M)))

end OeisA113258.BookCheck
end
section
namespace OeisA113258.BookCheck

private theorem GcdPrimeSound_prime_of_coprime_factorial {q k : ℕ} (h2 : 2 ≤ q) (hk : k < q)
    (hs : q.sqrt ≤ k) : Nat.gcd q k.factorial = 1 ↔ q.Prime := by
  constructor
  · intro hc
    refine Nat.prime_def_le_sqrt.mpr ⟨h2, ?_⟩
    intro d hd hds hdq
    have hfac : d ∣ k.factorial := Nat.dvd_factorial (by omega) (hds.trans hs)
    have h := Nat.dvd_gcd hdq hfac
    rw [hc, Nat.dvd_one] at h
    omega
  · intro hp
    change q.Coprime k.factorial
    exact hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hk) (hp.dvd_factorial.mp h))

set_option maxRecDepth 10000 in
private theorem GcdPrimeSound_fac80_eq : fac80 = Nat.factorial 80 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem GcdPrimeSound_fac1024_eq : fac1024 = Nat.factorial 1024 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gcdPrime_iff {q : ℕ} : gcdPrime q = true ↔ q.Prime := by
  unfold gcdPrime
  split
  · exact primeTrial_iff
  split
  · rw [decide_eq_true_eq, GcdPrimeSound_fac80_eq]
    exact GcdPrimeSound_prime_of_coprime_factorial (by omega) (by omega) (by assumption)
  split
  · exact primeTrial_iff
  split
  · rw [decide_eq_true_eq, GcdPrimeSound_fac1024_eq]
    exact GcdPrimeSound_prime_of_coprime_factorial (by omega) (by omega) (by assumption)
  · exact primeTrial_iff

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gcdPrime_eq : gcdPrime = primeTrial := by
  funext q
  exact Bool.eq_iff_iff.mpr (gcdPrime_iff.trans primeTrial_iff.symm)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gcdPrimeKeys_eq (lo hi : ℕ) : gcdPrimeKeys lo hi = primeKeys lo hi := by
  simp only [gcdPrimeKeys, primeKeys, gcdPrime_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gcdValidBook_eq (M : ℕ) (book : Book) : gcdValidBook M book = fastValidBook M book := by
  simp only [gcdValidBook, fastValidBook, gcdPrime_eq]

end OeisA113258.BookCheck
end
