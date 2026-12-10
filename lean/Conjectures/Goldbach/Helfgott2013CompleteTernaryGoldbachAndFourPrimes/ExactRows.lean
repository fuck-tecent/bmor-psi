import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.PairCore

namespace ExactBinary

def wheel : Nat := 100280245065

def offsets (lo : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, a, code =>
    if code = 0 then [] else
    if Nat.gcd (lo - (2*a+3)) wheel = 1 then
      let rest := offsets lo fuel (a+1) (code >>> 1)
      if code.testBit 0 then a :: rest else rest
    else offsets lo fuel (a+1) code



theorem cover_hit {bits i : Nat} {xs : List Nat} {acc : Nat}
    (h : (cover bits xs acc).testBit i = true) :
    acc.testBit i = true ∨ ∃ a ∈ xs, bits.testBit (a+i) = true := by
  induction xs generalizing acc with
  | nil => exact .inl h
  | cons a xs ih =>
    change (cover bits xs (acc ||| (bits >>> a))).testBit i = true at h
    rcases ih h with hit | ⟨b, hb, hit⟩
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at hit
      rcases hit with hit | hit
      · exact .inl hit
      · exact .inr ⟨a, List.mem_cons_self, hit⟩
    · exact .inr ⟨b, List.mem_cons_of_mem _ hb, hit⟩

def row (bits m d width lo code : Nat) : Bool :=
  let xs := offsets lo 8192 0 code
  let ps := xs.map (fun a => lo - (2*a+3))
  ps.all (fun p => decide (2 ≤ p ∧ p < (d+1)^2)) &&
    decide (Nat.gcd ps.prod m = 1) &&
    decide ((cover bits xs 0 &&& FourPrime.lowMask width) = FourPrime.lowMask width)

def Covered (lo hi : Nat) : Prop :=
  ∀ n : Nat, Even n → lo ≤ n → n < hi → FourPrime.Pair n

def ValidProduct (m d : Nat) : Prop :=
  ∀ x : Nat, Nat.Coprime x m → Nat.Coprime x (Nat.factorialBinarySplitting d)

theorem valid_from_mod (m d e : Nat)
    (h : Nat.powMod m e (Nat.factorialBinarySplitting d) = 0) : ValidProduct m d := by
  intro x hx
  apply (hx.pow_right e).of_dvd_right
  apply Nat.dvd_of_mod_eq_zero
  rwa [← Nat.powMod_def]

theorem row_sound {bits m d width lo code : Nat}
    (hs : ∀ i : Nat, bits.testBit i = true → (2*i+3).Prime)
    (hm : ValidProduct m d)
    (hr : row bits m d width lo code = true) (hl : lo % 2 = 0) :
    Covered lo (lo+2*width) := by
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hg := Nat.coprime_iff_gcd_eq_one.mpr hr.1.2
  have hp := FourPrime.primes_of_coprime (hm _ hg)
    (fun p h => of_decide_eq_true (List.all_eq_true.mp hr.1.1 p h))
  intro n hn hlow hhigh
  let j := (n-lo)/2
  have he := Nat.even_iff.mp hn
  have hj : j < width := by dsimp [j]; omega
  have eq : n = lo+2*j := by dsimp [j]; omega
  have hb := congrArg (fun z : Nat => z.testBit j) hr.2
  simp only [Nat.testBit_and, FourPrime.low_bit, hj, decide_true, Bool.and_true] at hb
  rcases cover_hit hb with h0 | ⟨a, ha, hq⟩
  · simp at h0
  · have hprime := hp _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    have hpos := hprime.two_le
    exact ⟨_, _, hprime, hs _ hq, by omega⟩

def run (bits m d width : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | lo, x :: xs => row bits m d width lo x && run bits m d width (lo+2*width) xs

theorem join {a b c : Nat} (h : Covered a b) (g : Covered b c) : Covered a c := by
  intro n he hl hu
  rcases lt_or_ge n b with hnb | hnb
  · exact h n he hl hnb
  · exact g n he hnb hu

theorem run_sound {bits m d width lo : Nat} {xs : List Nat}
    (hs : ∀ i : Nat, bits.testBit i = true → (2*i+3).Prime)
    (hm : ValidProduct m d)
    (hr : run bits m d width lo xs = true) (hl : lo % 2 = 0) :
    Covered lo (lo+2*width*xs.length) := by
  induction xs generalizing lo with
  | nil => intro n _ hl' hu; simp at hu; omega
  | cons x xs ih =>
    rw [run, Bool.and_eq_true] at hr
    have h := join (row_sound hs hm hr.1 hl) (ih hr.2 (by omega))
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm]
    exact h

end ExactBinary
