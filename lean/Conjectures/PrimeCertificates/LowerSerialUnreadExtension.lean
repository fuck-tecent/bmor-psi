import Mathlib

-- Any successful computation of t steps has at most t - 1 input reads.
-- Append the bits of p to themselves, obtaining a proper multiple of p.
namespace SerialSuffix
private abbrev Bits := List Bool
private abbrev Code (k : ℕ) := Fin (k+1) → Fin 8 × Bool × (Option Bool → Fin (k+1))

private def execute {k : ℕ} (P : Code k) (t : ℕ) :=
  Nat.rec (motive := fun _ => Fin (k+1) → Bits → Bits → Bits → Bits → Bits →
          Option (Bool × Bits))
        (fun _ _ _ _ _ _ => none)
        (fun _ recStep pc x y a b o =>
          let ins := P pc
          let bit := ins.2.1
          let jump := ins.2.2
          let go := recStep (jump none)
          match ins.1.val with
          | 0 => if false && !y.isEmpty then none else some (bit,o.reverse)
          | 1 => recStep (jump x.head?) x.tail y a b o
          | 2 => if false && y.isEmpty then none else recStep (jump y.head?) x y.tail a b o
          | 3 => go x y (bit::a) b o
          | 4 => recStep (jump a.head?) x y a.tail b o
          | 5 => go x y a (bit::b) o
          | 6 => recStep (jump b.head?) x y a b.tail o
          | _ => go x y a b (bit::o)) t

private theorem suffix {k : ℕ} (P : Code k) (t : ℕ) (pc : Fin (k+1))
    (x y a b o r : Bits) (ht : t ≤ x.length + 1) :
    execute P t pc (x ++ r) y a b o = execute P t pc x y a b o := by
  induction t generalizing pc x y a b o with
  | zero => rfl
  | succ t ih =>
    have h : t ≤ x.length := by omega
    have hh : t ≤ x.length + 1 := by omega
    have read : ∀ j : Option Bool → Fin (k+1),
        execute P t (j (x ++ r).head?) (x ++ r).tail y a b o =
        execute P t (j x.head?) x.tail y a b o := by
      intro j
      cases x with
      | nil =>
        have hz : t = 0 := Nat.eq_zero_of_le_zero h
        subst t
        rfl
      | cons z xs => exact ih _ xs _ _ _ _ h
    unfold execute at ih read ⊢
    dsimp only
    split
    all_goals first | rfl | exact read _ | exact ih _ _ _ _ _ _ hh

private theorem join (n m : ℕ) (hm : m ≠ 0) :
    (n + 2^n.size * m).bits = n.bits ++ m.bits := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
    have hn : Nat.bit b n ≠ 0 := by simpa [Nat.bit_eq_zero_iff]
    have he : Nat.bit b n + 2^(Nat.bit b n).size * m =
        Nat.bit b (n + 2^n.size * m) := by
      rw [Nat.size_bit hn, pow_succ]
      cases b <;> simp [Nat.bit] <;> ring
    rw [he, Nat.bits_append_bit _ _ (fun hz => ((by positivity : 0 < n + 2^n.size * m).ne' hz).elim),
      Nat.bits_append_bit _ _ h, ih, List.cons_append]

end SerialSuffix

open SerialSuffix

theorem Conjectures.PrimeCertificates.LowerSerialUnreadExtension : (by
  classical
  exact
    let Bits := List Bool
    let Code := fun k : ℕ => Fin (k+1) → Fin 8 × Bool × (Option Bool → Fin (k+1))
    let run := fun (k : ℕ) (P : Code k) (coins : Bool) (n : ℕ) (w : Bits) (t : ℕ) =>
      let loop := Nat.rec (motive := fun _ => Fin (k+1) → Bits → Bits → Bits → Bits → Bits →
          Option (Bool × Bits))
        (fun _ _ _ _ _ _ => none)
        (fun _ recStep pc x y a b o =>
          let ins := P pc
          let bit := ins.2.1
          let jump := ins.2.2
          let go := recStep (jump none)
          match ins.1.val with
          | 0 => if coins && !y.isEmpty then none else some (bit,o.reverse)
          | 1 => recStep (jump x.head?) x.tail y a b o
          | 2 => if coins && y.isEmpty then none else recStep (jump y.head?) x y.tail a b o
          | 3 => go x y (bit::a) b o
          | 4 => recStep (jump a.head?) x y a.tail b o
          | 5 => go x y a (bit::b) o
          | 6 => recStep (jump b.head?) x y a b.tail o
          | _ => go x y a b (bit::o)) t
      loop 0 n.bits w [] [] []
    ∀ (h : ℕ) (ver : Code h),
      (∀ (n : ℕ) (c : Bits) (t : ℕ) (o : Bits),
        run h ver false n c t = some (true,o) → n.Prime) →
      ∀ (p : ℕ) (c : Bits) (t : ℕ) (o : Bits),
        run h ver false p c t = some (true,o) → p.size + 2 ≤ t) := by
  intro Bits Code run h ver sound p c t o accept
  by_contra! bad
  have hp := sound p c t o accept
  have ht : t ≤ p.bits.length + 1 := by rw [Nat.size_eq_bits_len]; omega
  have hh : run h ver false (p + 2^p.size * p) c t = some (true,o) := by
    change execute ver t 0 (p + 2^p.size * p).bits c [] [] [] = _
    rw [join p p hp.ne_zero, suffix _ _ _ _ _ _ _ _ _ ht]
    exact accept
  have hq := sound _ _ _ _ hh
  have dv : p ∣ p + 2^p.size * p := dvd_add dvd_rfl (dvd_mul_left _ _)
  have he := (Nat.dvd_prime hq).mp dv
  have : 0 < 2^p.size * p := Nat.mul_pos (by positivity) hp.pos
  exact he.elim hp.ne_one (by omega)
