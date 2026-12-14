import Mathlib

open Finset

private theorem crtSum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n)
    {f g h : ℕ → ℚ}
    (H : ∀ x y z, Nat.ModEq m x y → Nat.ModEq n x z → f x = g y * h z) :
    ∑ x ∈ range (m*n), f x = (∑ y ∈ range m, g y) * ∑ z ∈ range n, h z := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_bij (fun x _ => (x % m, x % n)) ?_ ?_ ?_ ?_
  · exact fun x _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x hm), mem_range.mpr (Nat.mod_lt x hn)⟩
  · intro x hx y hy e
    exact ((Nat.modEq_and_modEq_iff_modEq_mul (a := x) (b := y) co).mp
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩).eq_of_lt_of_lt
        (mem_range.mp hx) (mem_range.mp hy)
  · rintro ⟨y,z⟩ hyz
    simp only [mem_product, mem_range] at hyz
    refine ⟨_, mem_range.mpr (Nat.chineseRemainder_lt_mul co y z hm.ne' hn.ne'), ?_⟩
    have h := (Nat.chineseRemainder co y z).property
    exact Prod.ext ((show _ % m = y % m from h.1).trans (Nat.mod_eq_of_lt hyz.1)) ((show _ % n = z % n from h.2).trans (Nat.mod_eq_of_lt hyz.2))
  · exact fun x _ => H x _ _ (Nat.mod_mod x m).symm (Nat.mod_mod x n).symm

private theorem gcdCong {m a b : ℤ} (h : Int.ModEq m a b) : Int.gcd a m = Int.gcd b m := by
  rw [← Int.gcd_emod a m, ← Int.gcd_emod b m, show a % m = b % m from h]

private theorem quadCong {k x y u v : ℕ} {a b : ℤ} (c d : ℤ)
    (hx : Nat.ModEq k x u) (hy : Nat.ModEq k y v) (ha : Int.ModEq k a b) :
    Int.ModEq k (c*x^2+d*y^2) a ↔ Int.ModEq k (c*u^2+d*v^2) b := by
  have e := ((Int.natCast_modEq_iff.mpr hx).pow 2 |>.mul_left c).add
    ((Int.natCast_modEq_iff.mpr hy).pow 2 |>.mul_left d)
  exact ⟨fun h => e.symm.trans (h.trans ha), fun h => e.trans (h.trans ha.symm)⟩

set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.Tp18Crt : (
by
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
    ∀ (m n : ℕ), 0 < m → 0 < n → Nat.Coprime m n → ∀ (j : Bool) (N : ℤ),
      G (m*n) j N = G m j N * G n j N
) := by
  classical
  intro c d _ _ _ S w R G m n hm hn co j N
  have unitSplit (a b e : ℤ) (hb : Int.ModEq m a b) (he : Int.ModEq n a e) :
      Int.gcd a ↑(m*n) = 1 ↔ Int.gcd b m = 1 ∧ Int.gcd e n = 1 := by
    rw [← gcdCong hb, ← gcdCong he]
    simp only [Int.gcd_eq_natAbs, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one,
      Nat.coprime_mul_iff_right]
  have sw (a b e : ℤ) (hb : Int.ModEq m a b) (he : Int.ModEq n a e) :
      w (m*n) a = w m b * w n e := by
    dsimp only [w]
    simp only [unitSplit a b e hb he]
    by_cases B : Int.gcd b m = 1
    · by_cases E : Int.gcd e n = 1
      · simp only [B, E, and_self, ite_true]
        dsimp only [S]
        simp only [← sum_boole, sum_product]
        apply crtSum hm hn co
        intro x u p xu xp
        apply crtSum hm hn co
        intro y v q yv yq
        have co' : (m : ℤ).natAbs.Coprime (n : ℤ).natAbs := by simpa using co
        simp only [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul co',
          quadCong c d xu yv hb, quadCong c d xp yq he, Nat.coprime_mul_iff_right,
          Nat.coprime_iff_gcd_eq_one, xu.gcd_eq, xp.gcd_eq]
        simp only [ite_and, ite_mul, mul_ite, zero_mul, mul_zero, one_mul]
        split_ifs <;> rfl
      · simp [E]
    · simp [B]
  have den : (∑ x ∈ range (m*n), w (m*n) x) =
      (∑ y ∈ range m, w m y) * ∑ z ∈ range n, w n z :=
    crtSum hm hn co fun _ _ _ h k =>
      sw _ _ _ (Int.natCast_modEq_iff.mpr h) (Int.natCast_modEq_iff.mpr k)
  have sr (a b e : ℤ) (hb : Int.ModEq m a b) (he : Int.ModEq n a e) :
      R (m*n) a = R m b * R n e := by
    dsimp only [R]
    rw [den, sw a b e hb he, div_mul_div_comm]
  dsimp only [G]
  rw [Nat.cast_mul, mul_mul_mul_comm (m : ℚ) _ (n : ℚ) _]
  congr 1
  apply crtSum hm hn co
  intro x y z h k
  have i := Int.natCast_modEq_iff.mpr h
  have l := Int.natCast_modEq_iff.mpr k
  have t := (Int.ModEq.refl N).sub i
  have u := (Int.ModEq.refl N).sub l
  rw [sr _ _ _ i l, mul_mul_mul_comm (R m y) _ (R n z) _]
  congr 1
  cases j
  · simp only [Bool.false_eq_true, ite_false, unitSplit _ _ _ t u]
    simp only [Nat.totient_mul co,
      Nat.cast_mul, ite_and, ite_mul, mul_ite, zero_mul, mul_zero, div_mul_div_comm, one_mul]
    <;> split_ifs <;> rfl
  · exact sr _ _ _ t u
