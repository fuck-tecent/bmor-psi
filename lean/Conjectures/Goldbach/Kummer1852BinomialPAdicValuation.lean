import Mathlib.NumberTheory.Padics.PadicVal.Basic

theorem Conjectures.Goldbach.Kummer1852BinomialPAdicValuation : (letI := Classical.propDecidable;
∀ (p m n : ℕ), Nat.Prime p →
  padicValNat p (Nat.choose (m + n) m) =
    Finset.sum (Finset.Icc 1 (Nat.log p (m + n) + 1)) (fun k =>
      (m + n) / p ^ k - m / p ^ k - n / p ^ k)) := by
  intro p m n hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hnb : Nat.log p (n + m) < Nat.log p (m + n) + 2 := by
    rw [Nat.add_comm n m]
    omega
  have hfin : Finset.Ico 1 (Nat.log p (m + n) + 2) =
      Finset.Icc 1 (Nat.log p (m + n) + 1) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hK := multiplicity_choose' (p := p) (n := n) (k := m)
    (b := Nat.log p (m + n) + 2) hnb
  have hv := Nat.padicValNat_def (p := p) (n := Nat.choose (m + n) m)
  rw [hv]
  rw [show Nat.choose (m + n) m = Nat.choose (n + m) m from by
    rw [Nat.add_comm m n]]
  rw [hK]
  rw [hfin]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _hk
  have hq : 0 < p ^ k := Nat.pow_pos hp.pos
  have Hd := Nat.add_div (a := m) (b := n) (c := p ^ k) hq
  rw [Hd]
  rw [Nat.add_assoc]
  have h1 : (m / p ^ k + (n / p ^ k +
        if p ^ k ≤ m % p ^ k + n % p ^ k then 1 else 0)) - m / p ^ k =
      n / p ^ k + (if p ^ k ≤ m % p ^ k + n % p ^ k then 1 else 0) :=
    Nat.sub_eq_of_eq_add (Nat.add_comm _ _)
  rw [h1, Nat.add_sub_cancel_left]
