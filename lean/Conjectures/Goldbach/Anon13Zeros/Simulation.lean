import Mathlib
import Conjectures.Goldbach.Anon13Eventual.ApPrimInt
import Conjectures.Goldbach.Anon13Eventual.ApPrimNat

namespace Anon13Zeros

open AP.Q

abbrev Input := List ℤ × List ℤ
abbrev Output := List ℕ × List (ℕ × ℕ)

def period (order : ℕ) := (Finset.Icc 1 (2 * order.factorial ^ 2)).lcm id

theorem period_pos (order : ℕ) : 0 < period order := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro idx hidx
  exact Nat.ne_of_gt (Finset.mem_Icc.mp hidx).1

theorem pr_gcd : Primrec₂ Nat.gcd := by
  have hp : PrimrecRel fun pair : ℕ × ℕ => fun div : ℕ =>
      pair.1 % div = 0 ∧ pair.2 % div = 0 :=
    PrimrecPred.and
      (Primrec.eq.comp (pr_mod.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) (.const 0))
      (Primrec.eq.comp (pr_mod.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) (.const 0))
  refine (Primrec.nat_findGreatest (pr_add.comp Primrec.fst Primrec.snd) hp).of_eq ?_
  rintro ⟨left,right⟩
  dsimp
  rw [Nat.findGreatest_eq_iff]
  simp only [← Nat.dvd_iff_mod_eq_zero]
  refine ⟨?_, fun _ => ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩, ?_⟩
  · by_cases hz : left = 0
    · simp [hz]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.gcd_dvd_left _ _)).trans
      (Nat.le_add_right _ _)
  · intro div hgt hle hd
    by_cases hz : left = 0
    · simp [hz] at hle hgt
      omega
    exact hgt.not_ge (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hz))
      (Nat.dvd_gcd hd.1 hd.2))

theorem pr_period : Primrec period := by
  have hstep : Primrec₂ (fun idx acc : ℕ => Nat.lcm (idx+1) acc) :=
    (pr_div.comp (pr_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
      (pr_gcd.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)).to₂
  have hall : Primrec fun top : ℕ => (Finset.Icc 1 top).lcm id := by
    refine (Primrec.nat_rec₁ 1 hstep).of_eq ?_
    intro top
    induction top with
    | zero => simp
    | succ top ih =>
      have hset : Finset.Icc 1 (top+1) = insert (top+1) (Finset.Icc 1 top) := by
        ext idx
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hset, Finset.lcm_insert, ← ih]
      rfl
  exact hall.comp (pr_mul.comp (.const 2) (pr_pow.comp pr_fact (.const 2)))

def size (values : List ℤ) : ℕ := values.foldr (fun val acc => max val.natAbs acc) 2

theorem size_spec (values : List ℤ) :
    2 ≤ size values ∧ ∀ idx, (values.getD idx 0).natAbs ≤ size values := by
  induction values with
  | nil => simp [size, List.getD]
  | cons val rest ih =>
    change 2 ≤ max val.natAbs (size rest) ∧ _
    refine ⟨le_max_of_le_right ih.1, ?_⟩
    rintro (_ | idx)
    · exact le_max_left _ _
    exact le_max_of_le_right (ih.2 idx)

theorem pr_size : Primrec size := by
  have habs : Primrec Int.natAbs := by
    refine (pr_div.comp (Primrec.succ.comp Primrec.encode) (.const 2)).of_eq ?_
    rintro (idx | idx)
    · change (2 * idx + 1) / 2 = idx
      omega
    · change (2 * idx + 1 + 1) / 2 = idx + 1
      omega
  exact Primrec.list_foldr Primrec.id (.const 2)
    (pr_max.comp (habs.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂

def magnitude (data : Input) := max (size data.1) (size data.2)

def dot (coeffs : List ℤ) (stage : ℕ × List ℤ) :=
  ∑ idx ∈ Finset.range coeffs.length, coeffs.getD idx 0 * stage.2.getD (stage.1+idx) 0

theorem pr_dot : Primrec₂ dot := by
  have hterm : Primrec₂ fun data : List ℤ × ℕ × List ℤ => fun idx : ℕ =>
      data.1.getD idx 0 * data.2.2.getD (data.2.1 + idx) 0 :=
    (pr_zmul.comp
      ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (pr_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))).to₂
  have hsum : Primrec₂ fun data : List ℤ × ℕ × List ℤ => fun count : ℕ =>
      ∑ idx ∈ Finset.range count, data.1.getD idx 0 * data.2.2.getD (data.2.1 + idx) 0 := by
    refine (Primrec.nat_rec (.const (0 : ℤ))
      (pr_zadd.comp (Primrec.snd.comp Primrec.snd)
        (hterm.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂).of_eq ?_
    intro data count
    induction count with
    | zero => simp
    | succ count ih => rw [Finset.sum_range_succ, ← ih]
  exact (hsum.comp Primrec.id (Primrec.list_length.comp Primrec.fst)).to₂

def simulate (data : Input) (steps : ℕ) : List ℤ :=
  Nat.rec (motive := fun _ => List ℤ) data.2
    (fun idx vals => vals ++ [dot data.1 (idx,vals)]) steps

theorem pr_simulate : Primrec₂ simulate :=
  Primrec.nat_rec Primrec.snd (Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd)
    (pr_dot.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂

theorem simulate_spec (coeffs initial : List ℤ) (seq : ℕ → ℤ)
    (hlen : initial.length = coeffs.length)
    (hinit : ∀ idx < coeffs.length, seq idx = initial.getD idx 0)
    (hrec : ∀ step, seq (step + coeffs.length) = ∑ idx ∈ Finset.range coeffs.length,
      coeffs.getD idx 0 * seq (step+idx)) (steps : ℕ) :
    let vals := simulate (coeffs, initial) steps
    vals.length = steps + coeffs.length ∧
      ∀ idx < steps + coeffs.length, vals.getD idx 0 = seq idx := by
  induction steps with
  | zero => simpa [simulate, hlen] using (show ∀ idx < coeffs.length,
        initial.getD idx 0 = seq idx from fun idx hi => (hinit idx hi).symm)
  | succ steps ih =>
    let vals := simulate (coeffs,initial) steps
    have hlen' : vals.length = steps + coeffs.length := ih.1
    have hnext : dot coeffs (steps,vals) = seq (steps + coeffs.length) := by
      rw [hrec]
      exact Finset.sum_congr rfl fun idx hi => congrArg (coeffs.getD idx 0 * ·)
        (ih.2 _ (Nat.add_lt_add_left (Finset.mem_range.mp hi) _))
    change (vals ++ [dot coeffs (steps,vals)]).length = _ ∧
      ∀ idx < steps.succ + coeffs.length, (vals ++ [dot coeffs (steps,vals)]).getD idx 0 = seq idx
    rw [hnext, List.length_append, hlen', List.length_singleton]
    refine ⟨by omega, ?_⟩
    intro idx hi
    by_cases hlt : idx < vals.length
    · rw [List.getD_append _ _ _ _ hlt]
      exact ih.2 idx (by omega)
    rw [List.getD_append_right _ _ _ _ (by omega), show idx = steps + coeffs.length by omega,
      hlen', Nat.sub_self]
    rfl

end Anon13Zeros
