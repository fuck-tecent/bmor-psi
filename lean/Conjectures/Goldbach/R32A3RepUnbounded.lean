import Mathlib

theorem Conjectures.Goldbach.R32A3RepUnbounded : (by
    classical
    have A3 : ℕ → Prop := fun n => ∃ (k : ℕ) (f : ℕ → ℕ),
      (∀ i, f i ≤ 1) ∧ (∀ i, k ≤ i → f i = 0) ∧ n = ∑ i ∈ Finset.range k, f i * 3 ^ i
    have r3 : ℕ → ℕ := fun n =>
      ((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter (fun x : ℕ × ℕ =>
        A3 x.1 ∧ A3 x.2 ∧ x.1 + x.2 = n ∧ x.1 ≤ x.2)).card
    exact ∀ m : ℕ, ∃ n : ℕ, 2 ^ m ≤ r3 n) := by
  classical
  let A (x : ℕ) : Prop := ∃ (k : ℕ) (f : ℕ → ℕ),
    (∀ i, f i ≤ 1) ∧ (∀ i, k ≤ i → f i = 0) ∧
    x = ∑ i ∈ Finset.range k, f i * 3^i
  let reps (n : ℕ) := ((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter (fun x : ℕ × ℕ =>
    A x.1 ∧ A x.2 ∧ x.1+x.2 = n ∧ x.1 ≤ x.2))
  change ∀ m : ℕ, ∃ n : ℕ, 2^m ≤ (reps n).card
  intro m
  let k := 2^m
  let R := Finset.range (k+1)
  let val (T : Finset ℕ) := ∑ i ∈ T, (3:ℕ)^i
  let n := val R
  have good (T : Finset ℕ) (hT : T ⊆ R) : A (val T) := by
    refine ⟨k+1, fun i => if i ∈ T then 1 else 0, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ T <;> simp [hi]
    · intro i hi
      have hout : i ∉ T := by
        intro h
        have hlt := Finset.mem_range.mp (hT h)
        omega
      simp [hout]
    · have eq : R.filter (fun i => i ∈ T) = T := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun h => ⟨hT h, h⟩⟩
      change val T = ∑ i ∈ R, (if i ∈ T then 1 else 0) * (3:ℕ)^i
      simp only [ite_mul, Nat.one_mul, Nat.zero_mul]
      rw [← Finset.sum_filter, eq]
  let pair (t : ℕ) := ((3:ℕ)^t, val (R.erase t))
  have inj : Function.Injective pair := by
    intro i j h
    have he : (3:ℕ)^i = 3^j := congrArg Prod.fst h
    exact Nat.pow_right_injective (by decide : 2 ≤ 3) he
  have hits : Set.MapsTo pair ((Finset.range k : Finset ℕ) : Set ℕ) (reps n : Set (ℕ × ℕ)) := by
    intro t ht
    have htk : t < k := Finset.mem_range.mp ht
    have htR : t ∈ R := Finset.mem_range.mpr (by omega)
    have hkR : k ∈ R.erase t := Finset.mem_erase.mpr
      ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have ha : A ((3:ℕ)^t) := by
      simpa only [val, Finset.sum_singleton] using
        good ({t} : Finset ℕ) (Finset.singleton_subset_iff.mpr htR)
    have hb := good (R.erase t) (Finset.erase_subset t R)
    have hs : (3:ℕ)^t + val (R.erase t) = n :=
      Finset.add_sum_erase R (fun i => (3:ℕ)^i) htR
    have hlarge : (3:ℕ)^k ≤ val (R.erase t) :=
      Finset.single_le_sum (fun i _ => Nat.zero_le ((3:ℕ)^i)) hkR
    have hsmall : (3:ℕ)^t ≤ 3^k := Nat.pow_le_pow_right (by decide) htk.le
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ha, hb, hs, hsmall.trans hlarge⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (show (3:ℕ)^t ≤ n by omega)⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (show val (R.erase t) ≤ n by omega)⟩
  refine ⟨n, ?_⟩
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn pair hits inj.injOn
