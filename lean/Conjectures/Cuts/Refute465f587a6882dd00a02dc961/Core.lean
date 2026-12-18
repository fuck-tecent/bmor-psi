import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    if e = 0 then acc % m
    else
      let acc' := if e % 2 = 1 then (acc * b) % m else acc
      powModAux m fuel ((b * b) % m) (e / 2) acc'

def powMod (b e m : ℕ) : ℕ :=
  powModAux m 16 (b % m) e (1 % m)

lemma powModAux_spec (m : ℕ) :
    ∀ fuel b e acc : ℕ, e < 2 ^ fuel →
      powModAux m fuel b e acc = (acc * b ^ e) % m
  | 0, b, e, acc, he => by
    have h0 : e = 0 := by omega
    subst h0
    simp [powModAux]
  | fuel + 1, b, e, acc, he => by
    unfold powModAux
    split_ifs with h0 hodd
    · subst h0
      simp
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      rw [powModAux_spec m fuel ((b * b) % m) (e / 2) ((acc * b) % m) hlt]
      have hed : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [hed]
      rw [pow_succ, pow_mul, ← mul_assoc]
      have h1 : ((acc * b) % m * ((b * b) % m) ^ (e / 2)) % m =
          (acc * b * (b * b) ^ (e / 2)) % m := by
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      rw [h1]
      have h2 : acc * b * (b * b) ^ (e / 2) = acc * (b ^ 2) ^ (e / 2) * b := by ring
      rw [h2]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      rw [powModAux_spec m fuel ((b * b) % m) (e / 2) acc hlt]
      have hed : e = 2 * (e / 2) := by omega
      conv_rhs => rw [hed]
      rw [pow_mul]
      have h1 : (acc * ((b * b) % m) ^ (e / 2)) % m =
          (acc * (b * b) ^ (e / 2)) % m := by
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      rw [h1]
      have h2 : acc * (b * b) ^ (e / 2) = acc * (b ^ 2) ^ (e / 2) := by ring
      rw [h2]

lemma powMod_spec (b e m : ℕ) (he : e < 65536) :
    powMod b e m = b ^ e % m := by
  unfold powMod
  have hlt : e < 2 ^ 16 := by omega
  rw [powModAux_spec m 16 (b % m) e (1 % m) hlt]
  rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

def smallBoundExp (k e : ℕ) : ℕ :=
  if k < 10 then min e 32
  else if k < 1000 then min e 5
  else min e 3

lemma smallBoundExp_le (k e : ℕ) : smallBoundExp k e ≤ e := by
  unfold smallBoundExp
  split_ifs
  · exact Nat.min_le_left e 32
  · exact Nat.min_le_left e 5
  · exact Nat.min_le_left e 3

def checkFactor (k e p : ℕ) : Bool :=
  decide (1 < p) && decide (e < 65536) &&
  decide ((powMod (k + 1) e p + k) % p = 0) &&
  decide (p < (k + 1) ^ (smallBoundExp k e) + k)

lemma not_prime_of_checkFactor (k e p : ℕ) (h : checkFactor k e p = true) :
    ¬ Nat.Prime ((k + 1) ^ e + k) := by
  unfold checkFactor at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp1, he⟩, hmod⟩, hlt⟩ := h
  have hdvd : p ∣ (k + 1) ^ e + k := by
    rw [Nat.dvd_iff_mod_eq_zero]
    rw [Nat.add_mod, powMod_spec (k + 1) e p he, Nat.mod_mod, ← Nat.add_mod] at hmod
    exact hmod
  have hpow : (k + 1) ^ smallBoundExp k e ≤ (k + 1) ^ e :=
    Nat.pow_le_pow_right (Nat.succ_pos k) (smallBoundExp_le k e)
  have hlt' : p < (k + 1) ^ e + k := lt_of_lt_of_le hlt (Nat.add_le_add_right hpow k)
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd p hdvd with rfl | hself
  · omega
  · omega

def step10 (m acc b : ℕ) : ℕ :=
  let x := (acc * acc) % m
  let x := (x * x) % m
  let x := (x * x) % m
  let x := (x * x) % m
  let x := (x * x) % m
  let x := (x * x) % m
  let x := (x * x) % m
  let x := (x * x) % m
  let x := (x * x) % m
  let x := (x * x) % m
  (x * 2 ^ b) % m

private lemma sq_mod_eq (m x : ℕ) : (x * x) % m = x ^ 2 % m := by
  rw [sq]

private lemma sq_mod_chain (m x k : ℕ) :
    ((x ^ k % m) * (x ^ k % m)) % m = x ^ (2 * k) % m := by
  rw [← Nat.mul_mod, ← pow_add, two_mul]

lemma step10_spec (m acc b : ℕ) :
    step10 m acc b = (acc ^ 1024 * 2 ^ b) % m := by
  unfold step10
  dsimp only
  have h1 : (acc * acc) % m = acc ^ 2 % m := sq_mod_eq m acc
  rw [h1]
  rw [sq_mod_chain m acc 2]
  rw [sq_mod_chain m acc 4]
  rw [sq_mod_chain m acc 8]
  rw [sq_mod_chain m acc 16]
  rw [sq_mod_chain m acc 32]
  rw [sq_mod_chain m acc 64]
  rw [sq_mod_chain m acc 128]
  rw [sq_mod_chain m acc 256]
  rw [sq_mod_chain m acc 512]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

def step60 (m acc w : ℕ) : ℕ :=
  let acc := step10 m acc (w / 0x4000000000000)
  let acc := step10 m acc ((w / 0x10000000000) % 1024)
  let acc := step10 m acc ((w / 0x40000000) % 1024)
  let acc := step10 m acc ((w / 0x100000) % 1024)
  let acc := step10 m acc ((w / 0x400) % 1024)
  step10 m acc (w % 1024)

private lemma step10_pow2 (m k b : ℕ) :
    step10 m (2 ^ k % m) b = 2 ^ (1024 * k + b) % m := by
  rw [step10_spec, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
  rw [← pow_mul, mul_comm k 1024, ← pow_add]

lemma step60_pow2 (m k w : ℕ) :
    step60 m (2 ^ k % m) w = 2 ^ (0x1000000000000000 * k + w) % m := by
  unfold step60
  dsimp only
  rw [step10_pow2, step10_pow2, step10_pow2, step10_pow2, step10_pow2, step10_pow2]
  congr 2
  omega

def pow2Mod60 (m : ℕ) : ℕ → ℕ → Option ℕ
  | 0, e => if e = 0 then some (1 % m) else none
  | fuel + 1, e =>
    if e = 0 then some (1 % m)
    else
      match pow2Mod60 m fuel (e / 0x1000000000000000) with
      | none => none
      | some acc => some (step60 m acc (e % 0x1000000000000000))

lemma pow2Mod60_spec (m : ℕ) :
    ∀ fuel e r : ℕ, pow2Mod60 m fuel e = some r → r = 2 ^ e % m
  | 0, e, r, h => by
    unfold pow2Mod60 at h
    split_ifs at h with h0
    · subst h0
      simp only [Option.some.injEq] at h
      simpa using h.symm
  | fuel + 1, e, r, h => by
    unfold pow2Mod60 at h
    split_ifs at h with h0
    · subst h0
      simp only [Option.some.injEq] at h
      simpa using h.symm
    · cases hrec : pow2Mod60 m fuel (e / 0x1000000000000000) with
      | none =>
        rw [hrec] at h
        simp at h
      | some acc =>
        rw [hrec] at h
        simp only [Option.some.injEq] at h
        have hacc := pow2Mod60_spec m fuel (e / 0x1000000000000000) acc hrec
        subst hacc
        rw [step60_pow2 m (e / 0x1000000000000000) (e % 0x1000000000000000)] at h
        have hed : 0x1000000000000000 * (e / 0x1000000000000000) + e % 0x1000000000000000 = e :=
          Nat.div_add_mod e 0x1000000000000000
        rw [hed] at h
        exact h.symm

def checkFermat (k e : ℕ) : Bool :=
  let m := (k + 1) ^ e + k
  match pow2Mod60 m 700 (m - 1) with
  | some r => decide (2 < m) && decide (r ≠ 1)
  | none => false

lemma not_prime_of_checkFermat (k e : ℕ) (h : checkFermat k e = true) :
    ¬ Nat.Prime ((k + 1) ^ e + k) := by
  unfold checkFermat at h
  dsimp only at h
  set m := (k + 1) ^ e + k
  cases hrec : pow2Mod60 m 700 (m - 1) with
  | none =>
    rw [hrec] at h
    simp at h
  | some r =>
    rw [hrec] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hm2, hr1⟩ := h
    have hr := pow2Mod60_spec m 700 (m - 1) r hrec
    intro hprime
    have hndvd : ¬ m ∣ 2 := fun hd => by
      have := Nat.le_of_dvd (by decide) hd
      omega
    have hcop : Nat.Coprime 2 m := (hprime.coprime_iff_not_dvd.mpr hndvd).symm
    have hflt : 2 ^ m.totient ≡ 1 [MOD m] := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hprime] at hflt
    have hmod1 : 2 ^ (m - 1) % m = 1 := by
      have hlt : 1 < m := by omega
      change 2 ^ (m - 1) % m = 1 % m at hflt
      rw [hflt, Nat.mod_eq_of_lt hlt]
    rw [hmod1] at hr
    exact hr1 hr

def smallPrimes67 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

def isPrimeSmall (p : ℕ) : Bool :=
  decide (1 < p) && smallPrimes67.all (fun q => decide (p = q) || decide (p % q ≠ 0))

private lemma prime_of_no_small_divisor (p : ℕ) (hp1 : 1 < p) (hp_lt : p < 4761)
    (hdiv : ∀ q ∈ smallPrimes67, p = q ∨ p % q ≠ 0) : Nat.Prime p := by
  rw [Nat.prime_def_lt']
  refine ⟨hp1, fun d hd2 hdlt hdvd => ?_⟩
  let q := Nat.minFac p
  have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hq_le : q * q ≤ p := by
    have h1 : q ≤ d := Nat.minFac_le_of_dvd hd2 hdvd
    have h2 : q ≤ p / d := Nat.minFac_le_of_dvd (by
      have hpos : 0 < p / d := Nat.div_pos (le_of_lt hdlt) (by omega)
      have hne1 : p / d ≠ 1 := by
        intro h1'
        have := Nat.mul_div_cancel' hdvd
        rw [h1', mul_one] at this
        omega
      omega) (Nat.div_dvd_of_dvd hdvd)
    calc q * q ≤ d * (p / d) := Nat.mul_le_mul h1 h2
      _ = p := Nat.mul_div_cancel' hdvd
  have hq_lt69 : q < 69 := by
    by_contra hge
    have h69 : 69 * 69 ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hq_mem : q ∈ smallPrimes67 := by
    have hq_all : ∀ x : ℕ, x < 69 → Nat.Prime x → x ∈ smallPrimes67 := by
      decide +kernel
    exact hq_all q hq_lt69 hq_prime
  rcases hdiv q hq_mem with hpeq | hmod
  · have : d < q := by omega
    have hle : q ≤ d := Nat.minFac_le_of_dvd hd2 hdvd
    omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hq_dvd)

lemma prime_of_isPrimeSmall (p : ℕ) (h : isPrimeSmall p = true) (hlt : p < 4761) :
    Nat.Prime p := by
  unfold isPrimeSmall at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  exact prime_of_no_small_divisor p h.1 hlt h.2

def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, a) :: rest => p ^ a * prodPow rest

def totProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, a) :: rest => p ^ (a - 1) * (p - 1) * totProd rest

def validFacAux : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | prev, (p, a) :: rest =>
    decide (prev < p) && decide (p < 4761) && isPrimeSmall p && decide (0 < a) &&
    validFacAux p rest

def validFac (m : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  validFacAux 0 L && decide (prodPow L = m)

private lemma coprime_prodPow_of_validFacAux (prev : ℕ) :
    ∀ L : List (ℕ × ℕ), validFacAux prev L = true →
      ∀ q : ℕ, Nat.Prime q → q ≤ prev → Nat.Coprime q (prodPow L)
  | [], _, _, _, _ => Nat.coprime_one_right _
  | (p, a) :: rest, h, q, hq, hqle => by
    unfold validFacAux at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hprev, hplt⟩, hp_sm⟩, _⟩, hrest⟩ := h
    have hp : Nat.Prime p := prime_of_isPrimeSmall p hp_sm hplt
    have hne : q ≠ p := by omega
    have hcop1 : Nat.Coprime q p := (hq.coprime_iff_not_dvd).mpr fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)
    have hcop2 : Nat.Coprime q (p ^ a) := hcop1.pow_right a
    have hcop3 : Nat.Coprime q (prodPow rest) :=
      coprime_prodPow_of_validFacAux p rest hrest q hq (by omega)
    exact hcop2.mul_right hcop3

private lemma totient_prodPow_of_validFacAux (prev : ℕ) :
    ∀ L : List (ℕ × ℕ), validFacAux prev L = true →
      (prodPow L).totient = totProd L
  | [], _ => by simp [prodPow, totProd]
  | (p, a) :: rest, h => by
    unfold validFacAux at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_, hplt⟩, hp_sm⟩, ha⟩, hrest⟩ := h
    have hp : Nat.Prime p := prime_of_isPrimeSmall p hp_sm hplt
    have hcop : Nat.Coprime p (prodPow rest) :=
      coprime_prodPow_of_validFacAux p rest hrest p hp (le_refl p)
    have hcop_pow : Nat.Coprime (p ^ a) (prodPow rest) := hcop.pow_left a
    simp only [prodPow, totProd]
    rw [Nat.totient_mul hcop_pow, Nat.totient_prime_pow hp ha,
        totient_prodPow_of_validFacAux p rest hrest]

lemma totient_of_validFac (m : ℕ) (L : List (ℕ × ℕ)) (h : validFac m L = true) :
    m.totient = totProd L := by
  unfold validFac at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← h.2]
  exact totient_prodPow_of_validFacAux 0 L h.1

def checkFactorList (xs : List (ℕ × ℕ × ℕ)) : Bool :=
  xs.all (fun t => checkFactor t.1 t.2.1 t.2.2)

lemma all_not_prime_of_checkFactorList (xs : List (ℕ × ℕ × ℕ))
    (h : checkFactorList xs = true) :
    ∀ t ∈ xs.map (fun x => (x.1, x.2.1)), ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) := by
  unfold checkFactorList at h
  rw [List.all_eq_true] at h
  intro t ht
  rw [List.mem_map] at ht
  obtain ⟨⟨k, e, p⟩, hmem, rfl⟩ := ht
  exact not_prime_of_checkFactor k e p (h (k, e, p) hmem)

def checkFermatList (xs : List (ℕ × ℕ)) : Bool :=
  xs.all (fun t => checkFermat t.1 t.2)

lemma all_not_prime_of_checkFermatList (xs : List (ℕ × ℕ))
    (h : checkFermatList xs = true) :
    ∀ t ∈ xs, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) := by
  unfold checkFermatList at h
  rw [List.all_eq_true] at h
  intro ⟨k, e⟩ hmem
  exact not_prime_of_checkFermat k e (h (k, e) hmem)

lemma all_not_prime_nil :
    ∀ t ∈ ([] : List (ℕ × ℕ)), ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  fun _ h => absurd h List.not_mem_nil

lemma all_not_prime_cons {k e : ℕ} {xs : List (ℕ × ℕ)}
    (h1 : checkFermat k e = true)
    (h2 : ∀ t ∈ xs, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1)) :
    ∀ t ∈ (k, e) :: xs, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | htail
  · exact not_prime_of_checkFermat k e h1
  · exact h2 t htail

def mergeSorted : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x.1 ≤ y.1 then x :: mergeSorted xs (y :: ys)
    else y :: mergeSorted (x :: xs) ys

lemma mem_mergeSorted :
    ∀ xs ys : List (ℕ × ℕ), ∀ t, t ∈ mergeSorted xs ys → t ∈ xs ∨ t ∈ ys
  | [], ys, _, h => by simp only [mergeSorted] at h; exact Or.inr h
  | x :: xs, [], _, h => by simp only [mergeSorted] at h; exact Or.inl h
  | x :: xs, y :: ys, t, h => by
    unfold mergeSorted at h
    split_ifs at h with hle
    · simp only [List.mem_cons] at h
      rcases h with rfl | htail
      · exact Or.inl List.mem_cons_self
      · rcases mem_mergeSorted xs (y :: ys) t htail with hl | hr
        · exact Or.inl (List.mem_cons_of_mem x hl)
        · exact Or.inr hr
    · simp only [List.mem_cons] at h
      rcases h with rfl | htail
      · exact Or.inr List.mem_cons_self
      · rcases mem_mergeSorted (x :: xs) ys t htail with hl | hr
        · exact Or.inl hl
        · exact Or.inr (List.mem_cons_of_mem y hr)

lemma all_not_prime_mergeSorted {xs ys : List (ℕ × ℕ)}
    (hx : ∀ t ∈ xs, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1))
    (hy : ∀ t ∈ ys, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1)) :
    ∀ t ∈ mergeSorted xs ys, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) := by
  intro t ht
  rcases mem_mergeSorted xs ys t ht with hl | hr
  · exact hx t hl
  · exact hy t hr

def verifyAligned (hi : ℕ) : ℕ → List (ℕ × ℕ) → List (List (ℕ × ℕ)) → Bool
  | k, [], [] => decide (k = hi)
  | k, (k', e) :: ms, L :: fs =>
    decide (k' = k) && validFac (4722 - k) L && decide (totProd L = e) &&
    verifyAligned hi (k + 1) ms fs
  | _, _, _ => false

lemma not_prime_range_of_verifyAligned (hi : ℕ) :
    ∀ (k0 : ℕ) (ms : List (ℕ × ℕ)) (fs : List (List (ℕ × ℕ))),
      verifyAligned hi k0 ms fs = true →
      (∀ t ∈ ms, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1)) →
      ∀ k : ℕ, k0 ≤ k → k < hi → ¬ Nat.Prime ((k + 1) ^ (4722 - k).totient + k)
  | k0, [], [], h, _, k, hk0, hk1 => by
    unfold verifyAligned at h
    simp only [decide_eq_true_eq] at h
    omega
  | k0, [], _ :: _, h, _, _, _, _ => by
    unfold verifyAligned at h
    simp at h
  | k0, _ :: _, [], h, _, _, _, _ => by
    unfold verifyAligned at h
    simp at h
  | k0, (k', e) :: ms, L :: fs, h, hall, k, hk0, hk1 => by
    unfold verifyAligned at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hk', hfac⟩, htot⟩, hrest⟩ := h
    by_cases heq : k = k0
    · subst heq
      have h1 : (4722 - k).totient = e := by
        rw [totient_of_validFac (4722 - k) L hfac, htot]
      rw [h1, ← hk']
      exact hall (k', e) List.mem_cons_self
    · exact not_prime_range_of_verifyAligned hi (k0 + 1) ms fs hrest
        (fun t ht => hall t (List.mem_cons_of_mem (k', e) ht)) k (by omega) hk1

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
