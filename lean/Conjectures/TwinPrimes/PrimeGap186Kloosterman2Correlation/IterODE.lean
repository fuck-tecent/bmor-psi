import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.IterCore
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.JDisk

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.IterODE.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! The logarithmic differential equation for an ordered product. -/

noncomputable section
namespace Dwork.Birch.Iter
open Finset JDisk

section Finite
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
variable {N D E F : Matrix ι ι R} {u v : ℕ}

/-- Finite rows suffice to compose the bidiagonal intertwining identities. -/
private def Intertwines (u : ℕ) (N D E : Matrix ι ι R) (X : ℕ → ℕ → Matrix ι ι R) :=
  ∀ i j, X i j * K N j + X i (j + 1) * D =
    (u : R) • (K N i * X i j + if i = 0 then 0 else E * X (i - 1) j)

private lemma one_row {P B C : Matrix ι ι R} {i j n : ℕ} (hn : j + n = u * i)
    (h : P * N + B = (u : R) • (N * P + C) + (n : R) • P) :
    P * K N j + B = (u : R) • (K N i * P + C) := by
  rw [K, K, mul_add, add_assoc, h, add_mul, add_assoc, smul_add _ ((i : Matrix ι ι R) * P),
    ← nsmul_eq_mul i P, ← Nat.cast_smul_eq_nsmul R, smul_smul, ← Nat.cast_mul, ← hn,
    Nat.cast_add, add_smul, ← nsmul_eq_mul' P j, ← Nat.cast_smul_eq_nsmul R]
  rw [add_assoc, add_comm ((u : R) • (N * P + C))]

private lemma next_row (X Y : ℕ → Matrix ι ι R) (E : Matrix ι ι R) (l : ℕ)
    (hX : X (l + 1) = 0) :
    (∑ k ∈ range (l + 1), X k * (if k = 0 then 0 else E * Y (k - 1))) =
    ∑ k ∈ range (l + 1), X (k + 1) * E * Y k := by
  rw [sum_range_succ', sum_range_succ _ l]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, mul_zero, hX,
    zero_mul, add_zero, mul_assoc]

private def compose (u : ℕ) (X Y : ℕ → ℕ → Matrix ι ι R) (i j : ℕ) :=
  ∑ k ∈ range (u * i + 1), X i k * Y k j

private lemma lower_row {X Y : ℕ → ℕ → Matrix ι ι R}
    (hx : ∀ i k, u * i < k → X i k = 0) (i j : ℕ) :
    (∑ k ∈ range (u * i + 1), (if i = 0 then 0 else F * X (i - 1) k) * Y k j) =
      if i = 0 then 0 else F * compose u X Y (i - 1) j := by
  split_ifs with hi
  · simp
  rw [compose, mul_sum]
  simp only [mul_assoc]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.sub_le i 1))))
  intro k _ hk
  have hle := not_lt.mp (mt mem_range.mpr hk)
  rw [hx _ _ hle, zero_mul, mul_zero]

private lemma compose_step {X Y : ℕ → ℕ → Matrix ι ι R}
    (hx : ∀ i k, u * i < k → X i k = 0)
    (ha : Intertwines u N E F X) (hb : Intertwines v N D E Y) :
    Intertwines (v * u) N D F (compose u X Y) := by
  intro i j
  unfold Intertwines at ha hb
  let L := range (u * i + 1)
  calc
    _ = ∑ k ∈ L, X i k * (Y k j * K N j + Y k (j+1) * D) := by
      simp only [compose, L, sum_mul, mul_add, sum_add_distrib, mul_assoc]
    _ = (v : R) • ∑ k ∈ L, X i k *
        (K N k * Y k j + if k = 0 then 0 else E * Y (k - 1) j) := by
      simp only [hb, mul_smul_comm, smul_sum]
    _ = (v : R) • ∑ k ∈ L, (X i k * K N k + X i (k+1) * E) * Y k j := by
      simp only [mul_add, add_mul, sum_add_distrib]
      rw [next_row (X i) (fun k => Y k j) E (u*i) (hx _ _ (Nat.lt_succ_self _))]
      simp only [mul_assoc, L]
    _ = (v : R) • (u : R) • ∑ k ∈ L,
        (K N i * X i k + if i = 0 then 0 else F * X (i-1) k) * Y k j := by
      simp only [ha, smul_mul_assoc, smul_sum]
    _ = _ := by
      rw [smul_smul, ← Nat.cast_mul]
      simp only [add_mul, sum_add_distrib]
      rw [lower_row (Y := Y) (F := F) hx i j]
      simp only [compose, mul_sum, L, mul_assoc]

private lemma zero_step (D N : Matrix ι ι R) :
    Intertwines 1 N D D (fun i j => if i = j then 1 else 0) := by
  intro i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0
    · simp [hi]
    simp [hi, show i - 1 ≠ i by omega]
  by_cases he : i = j + 1
  · subst i
    simp
  by_cases hi : i = 0
  · subst i
    simp [hij]
  simp [hi, hij, he, show i - 1 ≠ j by omega]

end Finite

variable {p : ℕ} [Fact p.Prime] {m : ℕ → Matrix I9 I9 (TateDisk p (rc p))}
    {a b : ℂ_[p]}

private lemma step_one (hm : Step m a b) (s : ℂ_[p]) (hs : ‖s‖ ≤ 1) :
    Intertwines p N9 (atD a b s) (atD a b (s ^ p)) (T m s hs 1) := by
  intro i j
  by_cases hj : j ≤ p * i
  · have hs1 : T m s hs 1 i (j + 1) * atD a b s =
        if 0 < p * i - j then atS m s hs (p * i - j - 1) * atD a b s else 0 := by
      rw [T_one, Nat.sub_sub]
      split_ifs <;> first | rfl | omega | simp
    have hs2 : (if i = 0 then 0 else atD a b (s ^ p) * T m s hs 1 (i - 1) j) =
        if p ≤ p * i - j then atD a b (s ^ p) * atS m s hs (p * i - j - p) else 0 := by
      have hp := (Fact.out : p.Prime).pos
      by_cases hi : i = 0
      · subst i
        simp [hp.ne']
      have hpi := Nat.mul_le_mul_left p (show 1 ≤ i by omega)
      rw [ite_eq_right hi, T_one, Nat.mul_sub, Nat.mul_one, Nat.sub_sub, Nat.sub_sub,
        Nat.add_comm p j]
      split_ifs <;> first | rfl | omega | simp
    rw [hs1, hs2, T_one, ite_eq_left hj]
    exact one_row (by omega) (hm s hs (p * i - j))
  have he : ¬ j ≤ p * (i - 1) :=
    fun h => hj (h.trans (Nat.mul_le_mul_left p (Nat.sub_le i 1)))
  simp [T_one, hj, he, show ¬j + 1 ≤ p * i by omega]

theorem T_step (hm : Step m a b) (s : ℂ_[p]) (hs : ‖s‖ ≤ 1) (r i j : ℕ) :
    T m s hs r i j * K N9 j + T m s hs r i (j + 1) * atD a b s =
    ((p ^ r : ℕ) : ℂ_[p]) • (K N9 i * T m s hs r i j +
      if i = 0 then 0 else atD a b (s ^ (p ^ r)) * T m s hs r (i - 1) j) := by
  suffices Intertwines (p ^ r) N9 (atD a b s) (atD a b (s ^ (p ^ r))) (T m s hs r) from this i j
  clear i j
  induction r with
  | zero =>
    have hT : T m s hs 0 = fun i j => if i = j then 1 else 0 := funext fun i => funext (T_zero m s hs i)
    rw [pow_zero, pow_one, hT]
    exact zero_step _ _
  | succ r ih =>
    let t := s ^ (p ^ r)
    have ht : ‖t‖ ≤ 1 := norm_pow_le s hs _
    have htri : ∀ i k, p * i < k → T m t ht 1 i k = 0 := by
      intro i k hk
      rw [T_one, ite_eq_right (not_le.mpr hk)]
    have hcomp : T m s hs (r + 1) = compose p (T m t ht 1) (T m s hs r) := by
      funext i j
      rw [compose, T_succ]
      refine sum_congr rfl fun k hk => ?_
      rw [T_one, ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hk))]
    rw [hcomp, pow_succ, pow_mul]
    exact compose_step htri (step_one hm t ht) ih

end Dwork.Birch.Iter
