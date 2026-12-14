import Mathlib

set_option maxHeartbeats 2400000 in
theorem Conjectures.Goldbach.Tp18DyadicFactor : (by
  classical
  exact
    ∀ c d : ℤ, 0 < c → 0 < d → Int.gcd c d = 1 →
    let S := fun (m : ℕ) (a : ℤ) =>
      (((Finset.range m) ×ˢ (Finset.range m)).filter (fun x =>
        Nat.Coprime x.1 m ∧ Int.ModEq (m : ℤ) (c*x.1^2 + d*x.2^2) a)).card
    let w := fun (m : ℕ) (a : ℤ) => if Int.gcd a m = 1 then (S m a : ℚ) else 0
    let R := fun (m : ℕ) (a : ℤ) => w m a / (∑ x ∈ Finset.range m, w m x)
    let G := fun (m : ℕ) (j : Bool) (N : ℤ) =>
      (m : ℚ) * ∑ a ∈ Finset.range m, R m a *
        (if j then R m (N-a) else if Int.gcd (N-a) m = 1 then 1/(Nat.totient m : ℚ) else 0)
    let I := fun (a b : ℤ) => if Int.ModEq 8 a b then (1 : ℚ) else 0
    let r := fun a : ℤ => if Even c then I a (c+d)
      else (I a c + I a (c + if Odd d then 4 else d))/2
    ∀ N : ℤ, G 8 false N = (if Even N then 2 else 0) ∧
      G 8 true N = 8 * ∑ a ∈ Finset.range 8, r a * r (N-a)) := by
  classical
  intro c d hc hd hcd S w R G I r N
  have unit8 (a : ℤ) : Int.gcd a 8 = 1 ↔ a % 2 = 1 := by
    change Nat.Coprime a.natAbs (2^3) ↔ _
    rw [Nat.coprime_pow_right_iff (by decide), Nat.coprime_two_right, Nat.odd_iff]
    omega
  have mass (b : ℤ) : ∑ a ∈ Finset.range 8, I a b = 1 := by
    have h : (b % 8).toNat ∈ Finset.range 8 := by simp; omega
    rw [← ite_eq_left h (α := ℚ) (t := 1) (e := 0)]
    rw [← Finset.sum_ite_eq' _ _ (fun _ => (1 : ℚ))]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [Finset.mem_range] at ha
    have he : Int.ModEq 8 (a : ℤ) b ↔ a = (b % 8).toNat := by unfold Int.ModEq; omega
    simp only [I, he]
  have count (a : ℤ) : (S 8 a : ℚ) =
      8 * I a c + 16 * I a (c+d) + 8 * I a (c+d*4) := by
    have reduce (x y : ℕ) :
        (if Nat.Coprime x 8 ∧ Int.ModEq 8 (c*(x : ℤ)^2 + d*(y : ℤ)^2) a then (1 : ℚ) else 0) =
        (if Nat.Coprime x 8 then I a (c*((x : ℤ)^2 % 8)+d*((y : ℤ)^2 % 8)) else 0) := by
      have hm (t : ℤ) : Int.ModEq 8 t (t % 8) := by unfold Int.ModEq; omega
      have hh := ((hm ((x : ℤ)^2)).mul_left c).add ((hm ((y : ℤ)^2)).mul_left d)
      have he : Int.ModEq 8 (c*(x : ℤ)^2 + d*(y : ℤ)^2) a ↔
          Int.ModEq 8 a (c*((x : ℤ)^2 % 8)+d*((y : ℤ)^2 % 8)) :=
        ⟨fun h => h.symm.trans hh, fun h => hh.trans h.symm⟩
      simp only [he, I, ite_and]
    unfold S
    rw [← Finset.sum_boole, Finset.sum_product]
    simp only [show (↑(8 : ℕ) : ℤ) = 8 by rfl, reduce]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat]
    simp +decide only [ite_false, ite_true]
    norm_num
    <;> ring
  have total : ∑ a ∈ Finset.range 8, r a = 1 := by
    by_cases h : Even c <;> simp [r, h, ← Finset.sum_div, Finset.sum_add_distrib, mass] <;> norm_num
  let K : ℚ := if Even c ∨ Odd d then 16 else 32
  have hk : K ≠ 0 := by unfold K; split <;> norm_num
  have weight (a : ℤ) : w 8 a = K * r a := by
    have gate (b : ℤ) : (if a % 2 = 1 then I a b else 0) =
        if b % 2 = 1 then I a b else 0 := by
      unfold I Int.ModEq
      split_ifs <;> first | rfl | omega
    have shift (b : ℤ) (h : d*4 % 8 = b % 8) : I a (c+d*4) = I a (c+b) := by
      have he : Int.ModEq 8 a (c+d*4) ↔ Int.ModEq 8 a (c+b) := by unfold Int.ModEq; omega
      simp only [I, he]
    have cop : c % 2 = 1 ∨ d % 2 = 1 := by
      by_contra hn
      have bad : 2 ∣ Int.gcd c d := Int.dvd_gcd (by norm_num; omega) (by norm_num; omega)
      omega
    simp only [w, Nat.cast_ofNat, unit8, count, r, K, Int.even_iff, Int.odd_iff]
    have eq : (if a % 2 = 1 then 8 * I a c + 16 * I a (c+d) + 8 * I a (c+d*4) else 0) =
        8 * (if a % 2 = 1 then I a c else 0) +
        16 * (if a % 2 = 1 then I a (c+d) else 0) +
        8 * (if a % 2 = 1 then I a (c+d*4) else 0) := by split <;> ring
    rw [eq, gate, gate, gate]
    by_cases ho : d % 2 = 1
    · rw [shift 4 (by omega)]
      split_ifs <;> first | ring1 | omega
    · rw [shift 0 (by omega), add_zero]
      split_ifs <;> first | ring1 | omega
  have law (a : ℤ) : R 8 a = r a := by
    simp only [R, weight, ← Finset.mul_sum, total, mul_one]
    field_simp
  have ht : Nat.totient 8 = 4 := by decide
  constructor
  · have term (a : ℤ) : R 8 a * (if Int.gcd (N-a) 8 = 1 then (1:ℚ)/4 else 0) =
        r a * (if Even N then 1/4 else 0) := by
      by_cases h : a % 2 = 1
      · have he : Int.gcd (N-a) 8 = 1 ↔ Even N := by rw [unit8, Int.even_iff]; omega
        simp only [law, he]
      · rw [← law]
        simp [R, w, unit8, h]
    simp only [G, Bool.false_eq_true, ite_false, ht, Nat.cast_ofNat, term, ← Finset.sum_mul, total]
    split <;> norm_num
  · simp only [G, ite_true, law, Nat.cast_ofNat]


