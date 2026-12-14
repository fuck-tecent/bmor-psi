import Mathlib

-- Source: prime-certificates, upper-pratt-table-bit-budget.
-- Independent table construction using Mathlib's Lucas primality criterion.
namespace PrattTable

private abbrev Row := ℕ × ℕ × List ℕ
private def fieldBits (n : ℕ) := 2*n.size+1
private def bits (r : Row) := fieldBits r.1 + fieldBits r.2.1 +
    fieldBits r.2.2.length + (r.2.2.map fieldBits).sum

private def Step (seen : List ℕ) (r : Row) :=
  let p := r.1
  let a := r.2.1
  let qs := r.2.2
  r = (2,0,[]) ∨
    (2 < p ∧ 0 < a ∧ a < p ∧ qs.prod = p-1 ∧ a^(p-1) % p = 1 ∧
      ∀ q ∈ qs, q ∈ seen ∧ a^((p-1)/q) % p ≠ 1)

private def Good (T : List Row) := ∀ i r, T[i]? = some r → Step ((T.take i).map Prod.fst) r
private def Valid (T : List Row) (n : ℕ) := T.getLast?.map Prod.fst = some n ∧ Good T

private theorem powMod {p : ℕ} (hp : 1 < p) (a k : ℕ) :
    (a : ZMod p)^k = 1 ↔ a^k % p = 1 := by
  let : Fact (1 < p) := ⟨hp⟩
  rw [← Nat.cast_pow]
  constructor
  · intro h
    simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val h
  · intro h
    rw [← ZMod.natCast_mod, h, Nat.cast_one]

private theorem last_mem {T : List Row} {n : ℕ} (h : Valid T n) : n ∈ T.map Prod.fst := by
  have h' := h.1
  cases he : T.getLast? with
  | none => simp [he] at h'
  | some r =>
    simp only [he, Option.map_some, Option.some.injEq] at h'
    exact List.mem_map.mpr ⟨r, List.mem_of_getLast? he, h'⟩

private theorem prime_row {T : List Row} (ht : Good T) (i : ℕ) (r : Row)
    (hi : T[i]? = some r) : r.1.Prime := by
  induction i using Nat.strong_induction_on generalizing r with
  | ind i ih =>
    rcases ht i r hi with hr | ⟨hp, _, _, he, hpow, hd⟩
    · rw [hr]
      exact Nat.prime_two
    have hp' : 1 < r.1 := by omega
    refine lucas_primality r.1 r.2.1 ((powMod hp' _ _).mpr hpow) ?_
    intro q hq hdiv
    rw [← he] at hdiv
    have hm : q ∈ r.2.2 := by
      apply mem_list_primes_of_dvd_prod hq.prime _ hdiv
      intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (hd x hx).1
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hs
      rw [List.getElem_take] at heq
      rw [List.length_take] at hj
      exact (ih j (by omega) s ((List.getElem?_eq_getElem (by omega)).trans
        (congrArg some heq))).prime
    exact mt (powMod hp' _ _).mp (hd q hm).2

private theorem sound (T : List Row) (n : ℕ) (h : Valid T n) : n.Prime := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (last_mem h)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  exact prime_row h.2 i _ (List.getElem?_eq_getElem hi)

private theorem extend {T U : List Row} (ht : Good T)
    (hu : ∀ i r, U[i]? = some r → Step ((T ++ U.take i).map Prod.fst) r) :
    Good (T ++ U) := by
  intro i r hr
  rcases lt_or_ge i T.length with hi | hi
  · rw [List.getElem?_append_left hi] at hr
    rw [List.take_append_of_le_length hi.le]
    exact ht _ _ hr
  · rw [List.getElem?_append_right hi] at hr
    rw [List.take_append, List.take_of_length_le hi]
    exact hu _ _ hr

private theorem combine {T U : List Row} (ht : Good T) (hu : Good U) : Good (T ++ U) := by
  apply extend ht
  intro i r hr
  rw [List.map_append]
  rcases hu i r hr with h | ⟨hp, ha, hb, he, hw, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨hp, ha, hb, he, hw,
      fun q hq => ⟨List.mem_append.mpr (Or.inr (hd q hq).1), (hd q hq).2⟩⟩

private theorem snoc {T : List Row} (ht : Good T) (r : Row)
    (hr : Step (T.map Prod.fst) r) : Valid (T ++ [r]) r.1 := by
  refine ⟨by simp, extend ht ?_⟩
  intro i r' h
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst r'
    simpa using hr
  | succ i => simp at h

private theorem collect (L : ℕ) (qs : List ℕ)
    (h : ∀ q ∈ qs, ∃ T, Valid T q ∧ (T.map bits).sum ≤ 64*L*Nat.log 2 q) :
    ∃ T, Good T ∧ (∀ q ∈ qs, q ∈ T.map Prod.fst) ∧
      (T.map bits).sum ≤ 64*L*(qs.map (Nat.log 2)).sum := by
  induction qs with
  | nil => exact ⟨[], by simp [Good]⟩
  | cons q qs ih =>
    obtain ⟨T, ht, hcost⟩ := h q List.mem_cons_self
    obtain ⟨U, hu, hseen, hc⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨T ++ U, combine ht.2 hu, ?_, ?_⟩
    · intro x hx
      rw [List.map_append, List.mem_append]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl (last_mem ht)
      · exact Or.inr (hseen _ hx)
    · rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add hcost hc

private theorem factors_bound (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) :
    2 ^ (qs.map (Nat.log 2)).sum ≤ qs.prod ∧
    qs.length ≤ (qs.map (Nat.log 2)).sum ∧
    (qs.map fieldBits).sum ≤ 5*(qs.map (Nat.log 2)).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨hp, hl, hc⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hq := h q List.mem_cons_self
    have hpos := Nat.log_pos (by decide : 1 < 2) hq.two_le
    have hsize := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q)
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.prod_cons, pow_add]
    refine ⟨Nat.mul_le_mul (Nat.pow_log_le_self 2 hq.ne_zero) hp, by omega, ?_⟩
    change 2*q.size+1 + _ ≤ _
    omega

private theorem row_budget {p a : ℕ} (hp : 2 ≤ p) (ha : a < p) (qs : List ℕ)
    (h : ∀ q ∈ qs, q.Prime) (he : qs.prod = p-1) :
    (qs.map (Nat.log 2)).sum ≤ Nat.log 2 p ∧ bits (p,a,qs) ≤ 64*Nat.log 2 p := by
  obtain ⟨hpow, hl, hc⟩ := factors_bound qs h
  have hs := Nat.le_log_of_pow_le (by decide : 1 < 2) (hpow.trans (show qs.prod ≤ p by omega))
  have hsl := hl.trans (hs.trans (Nat.log_le_self 2 p))
  have hp' := Nat.log_pos (by decide : 1 < 2) hp
  have hsize := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p)
  have ha' := Nat.size_le_size ha.le
  have hl' := Nat.size_le_size hsl
  refine ⟨hs, ?_⟩
  change 2*p.size+1+(2*a.size+1)+(2*qs.length.size+1)+(qs.map fieldBits).sum ≤ _
  omega

private theorem log_drop {p q : ℕ} (hp : p.Prime) (h3 : 3 < p) (hq : q.Prime)
    (hd : q ∣ p-1) : Nat.log 2 q < Nat.log 2 p := by
  have hne : p-1 ≠ q := by
    have := hp.eq_two_or_odd
    have := hq.eq_two_or_odd
    omega
  obtain ⟨k, hk⟩ := hd
  have hk' : 2 ≤ k := by
    by_contra! hsmall
    interval_cases k <;> simp_all
    omega
  have hle := Nat.mul_le_mul_left q hk'
  have hlog := Nat.log_mono_right (b := 2) (show q*2 ≤ p by omega)
  rwa [Nat.log_mul_base (by decide) hq.ne_zero] at hlog

private theorem witness {p : ℕ} (hp : p.Prime) :
    ∃ a : ℕ, 0 < a ∧ a < p ∧ a^(p-1) % p = 1 ∧
      ∀ q ∈ (p-1).primeFactorsList, a^((p-1)/q) % p ≠ 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨x, hx, hd⟩ := reverse_lucas_primality p hp
  have hw : x.val^(p-1) % p = 1 := (powMod hp.one_lt _ _).mp (by rwa [ZMod.natCast_zmod_val])
  refine ⟨x.val, ?_, ZMod.val_lt x, hw, ?_⟩
  · by_contra! h
    have hn := hp.one_lt
    rw [Nat.eq_zero_of_le_zero h, zero_pow (by omega : p-1 ≠ 0), Nat.zero_mod] at hw
    contradiction
  · intro q hq hm
    have h := (powMod hp.one_lt _ _).mpr hm
    rw [ZMod.natCast_zmod_val] at h
    exact hd q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq) h

private theorem two : Valid [(2,0,[])] 2 :=
  snoc (T := []) (by simp [Good]) (2,0,[]) (Or.inl rfl)

private theorem budget (p : ℕ) (hp : p.Prime) :
    ∃ T, Valid T p ∧ (T.map bits).sum ≤ 64*(Nat.log 2 p)^2 := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases h2 : p = 2
    · subst p
      exact ⟨_, two, by decide⟩
    by_cases h3 : p = 3
    · subst p
      exact ⟨_, snoc two.2 (3,2,[2]) (by simp [Step]), by decide⟩
    have hp2 := hp.two_le
    have hp3 : 3 < p := by omega
    let qs := (p-1).primeFactorsList
    have he : qs.prod = p-1 := Nat.prod_primeFactorsList (by omega)
    have hpr : ∀ q ∈ qs, q.Prime := fun _ hq => Nat.prime_of_mem_primeFactorsList hq
    let L := Nat.log 2 p
    have hpos : 0 < L := Nat.log_pos (by decide) hp2
    have child : ∀ q ∈ qs, ∃ T, Valid T q ∧ (T.map bits).sum ≤ 64*(L-1)*Nat.log 2 q := by
      intro q hq
      have hdiv := Nat.dvd_of_mem_primeFactorsList hq
      have hle := Nat.le_of_dvd (by omega : 0 < p-1) hdiv
      obtain ⟨T, ht, hc⟩ := ih q (by omega) (hpr q hq)
      have hlt : Nat.log 2 q < L := log_drop hp hp3 (hpr q hq) hdiv
      refine ⟨T, ht, hc.trans ?_⟩
      rw [sq, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 (by omega))
    obtain ⟨T, ht, hseen, hcost⟩ := collect (L-1) qs child
    obtain ⟨a, ha, hb, hw, hd⟩ := witness hp
    have hr : Step (T.map Prod.fst) (p,a,qs) :=
      Or.inr ⟨by change 2 < p; omega, ha, hb, he, hw, fun q hq => ⟨hseen q hq, hd q hq⟩⟩
    obtain ⟨hs, hc⟩ := row_budget hp2 hb qs hpr he
    refine ⟨_, snoc ht _ hr, ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    calc
      _ ≤ 64*(L-1)*L + 64*L :=
        Nat.add_le_add (hcost.trans (Nat.mul_le_mul_left _ hs)) hc
      _ = 64*L^2 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hk, Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring

private theorem complete (n : ℕ) (hn : n.Prime) :
    ∃ T, Valid T n ∧ (T.map bits).sum ≤ 64*n.size^2 := by
  obtain ⟨T, ht, hc⟩ := budget n hn
  have h := Nat.log_lt_of_lt_pow hn.ne_zero (Nat.lt_size_self n)
  exact ⟨T, ht, hc.trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left h.le 2))⟩

end PrattTable

theorem Conjectures.PrimeCertificates.UpperPrattTableBitBudget : (by
  classical
  exact
    let Row := ℕ × ℕ × List ℕ
    let fieldBits := fun n : ℕ => 2*n.size+1
    let bits := fun (r : Row) => fieldBits r.1 + fieldBits r.2.1 +
      fieldBits r.2.2.length + (r.2.2.map fieldBits).sum
    let valid := fun (T : List Row) (n : ℕ) =>
      (T.getLast?.map Prod.fst = some n) ∧
      ∀ (i : ℕ) (r : Row), T[i]? = some r →
        let p := r.1
        let a := r.2.1
        let qs := r.2.2
        r = (2,0,[]) ∨
        (2 < p ∧ 0 < a ∧ a < p ∧ qs.prod = p-1 ∧ a^(p-1) % p = 1 ∧
          ∀ q ∈ qs, q ∈ (T.take i).map Prod.fst ∧ a^((p-1)/q) % p ≠ 1)
    (∀ T n, valid T n → n.Prime) ∧
    ∀ n : ℕ, n.Prime → ∃ T, valid T n ∧ (T.map bits).sum ≤ 64*n.size^2) := by
  exact ⟨PrattTable.sound, PrattTable.complete⟩
