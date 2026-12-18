import Mathlib

namespace Conjectures.Goldbach.MultihomogeneousKroneckerZeroTestSoundness_aux

theorem unpack {W A B x y : ℕ}
    (hxy : (x : ℤ) - y ≤ W) (hyx : (y : ℤ) - x ≤ W)
    (he : (W + 1) * A + x = (W + 1) * B + y) : A = B ∧ x = y := by
  have hab : A = B := by
    rcases lt_trichotomy A B with h | h | h
    · have hh := Nat.mul_le_mul_left (W + 1) h
      rw [Nat.mul_succ] at hh
      omega
    · exact h
    · have hh := Nat.mul_le_mul_left (W + 1) h
      rw [Nat.mul_succ] at hh
      omega
  rw [hab] at he
  exact ⟨hab, Nat.add_left_cancel he⟩

variable {n : ℕ}

theorem stepSum (k : Fin n) (W : ℕ) (u : Fin n → ℕ) (a : Fin n →₀ ℕ) :
    (∑ i : Fin n, (W * u i + (if k.val = i.val then 1 else 0)) * a i) =
      W * (∑ i, u i * a i) + a k := by
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    simp [show k.val ≠ i.val from fun h => hi (Fin.ext h.symm)]

theorem triangular (k : Fin n) (v : Fin n → ℤ) (a b : Fin n →₀ ℕ)
    (hv : v k ≠ 0)
    (hz : (∑ i : Fin n with i ≤ k, v i * ((a i : ℤ) - b i)) = 0)
    (h : ∀ i : Fin n, i.val < k.val → a i = b i) : a k = b k := by
  rw [Finset.sum_eq_single_of_mem k (by simp)] at hz
  · exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hv)
  · intro i hi hne
    have lt : i < k := lt_of_le_of_ne (Finset.mem_filter.mp hi).2 hne
    simp [h i lt]

theorem zeroTest (P : MvPolynomial (Fin n) ℤ) (B : ℕ) (u : Fin n → ℕ)
    (hc : ∀ d, (P.coeff d).natAbs ≤ B)
    (hinj : ∀ a ∈ P.support, ∀ b ∈ P.support,
      (∑ i, u i * a i) = (∑ i, u i * b i) → a = b)
    (he : MvPolynomial.eval (fun i => ((B + 1 : ℕ) : ℤ) ^ u i) P = 0) :
    P = 0 := by
  classical
  by_contra hp
  let e := fun d : Fin n →₀ ℕ => ∑ i, u i * d i
  let q : ℤ := ↑(B + 1 : ℕ)
  have hq : q ≠ 0 := by dsimp [q]; positivity
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image P.support e
    (Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hp))
  rw [MvPolynomial.eval_eq'] at he
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum] at he
  change ∑ d ∈ P.support, P.coeff d * q ^ e d = 0 at he
  rw [← Finset.sum_erase_add _ _ ha] at he
  have hd : q ^ (e a + 1) ∣ P.coeff a * q ^ e a := by
    rw [eq_neg_of_add_eq_zero_right he]
    apply dvd_neg.mpr
    apply Finset.dvd_sum
    intro b hb
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    have lt : e a < e b :=
      lt_of_le_of_ne (hmin b hb) (fun eq => hne (hinj a ha b hb eq).symm)
    exact dvd_mul_of_dvd_right (pow_dvd_pow q lt) _
  rw [pow_succ, mul_comm (P.coeff a), mul_dvd_mul_iff_left (pow_ne_zero _ hq)] at hd
  apply MvPolynomial.mem_support_iff.mp ha
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa only [q, Int.natAbs_natCast] using Nat.lt_succ_of_le (hc a))

end Conjectures.Goldbach.MultihomogeneousKroneckerZeroTestSoundness_aux

open Conjectures.Goldbach.MultihomogeneousKroneckerZeroTestSoundness_aux

theorem Conjectures.Goldbach.MultihomogeneousKroneckerZeroTestSoundness : (∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ) (B : ℕ) (W : Fin n → ℕ)
  (skip : Fin n → Bool) (w : Fin n → Fin n → ℤ),
  (∀ d : Fin n →₀ ℕ, (P.coeff d).natAbs ≤ B) →
  (∀ a ∈ P.support, ∀ b ∈ P.support, ∀ k : Fin n, (a k : ℤ) - (b k : ℤ) ≤ (W k : ℤ)) →
  (∀ k : Fin n, skip k = true →
    w k k ≠ 0 ∧
    ∀ a ∈ P.support, ∀ b ∈ P.support,
      (Finset.univ.filter (fun i : Fin n => i ≤ k)).sum (fun i => w k i * ((a i : ℤ) - (b i : ℤ))) = 0) →
  let wt : ℕ → Fin n → ℕ :=
    Nat.rec (fun _ => 0) (fun k prev =>
      if h : k < n then
        if skip ⟨k, h⟩ = true then prev
        else fun i => (W ⟨k, h⟩ + 1) * prev i + (if k = i.1 then 1 else 0)
      else prev)
  (∀ a ∈ P.support, ∀ b ∈ P.support,
    (Finset.univ : Finset (Fin n)).sum (fun i => wt n i * a i) =
      (Finset.univ : Finset (Fin n)).sum (fun i => wt n i * b i) → a = b) ∧
  (MvPolynomial.eval (fun i : Fin n => ((B + 1 : ℕ) : ℤ) ^ wt n i) P = 0 →
    P = 0 ∧ ∀ (R : Type) [CommRing R] (v : Fin n → R),
      MvPolynomial.eval₂ (Int.castRingHom R) v P = 0)) := by
  intro n P B W skip w hc hw hs wt
  have inj : ∀ a ∈ P.support, ∀ b ∈ P.support,
      (∑ i, wt n i * a i) = (∑ i, wt n i * b i) → a = b := by
    intro a ha b hb eq
    have recover (m : ℕ) (hm : m ≤ n)
        (he : (∑ i, wt m i * a i) = (∑ i, wt m i * b i)) :
        ∀ i : Fin n, i.val < m → a i = b i := by
      induction m with
      | zero => intro i hi; omega
      | succ k ih =>
        have hk : k < n := hm
        let j : Fin n := ⟨k, hk⟩
        have recStep : wt (k+1) =
            (if h : k < n then
              if skip ⟨k,h⟩ = true then wt k
              else fun i => (W ⟨k,h⟩ + 1) * wt k i + (if k = i.val then 1 else 0)
            else wt k) := rfl
        rw [dite_eq_left hk] at recStep
        have both : (∑ i, wt k i * a i) = (∑ i, wt k i * b i) ∧ a j = b j := by
          by_cases hj : skip j = true
          · have hstep : wt (k+1) = wt k := by
              exact recStep.trans (ite_eq_left hj)
            rw [hstep] at he
            obtain ⟨hn, hz⟩ := hs j hj
            exact ⟨he, triangular j (w j) a b hn (hz a ha b hb) (ih hk.le he)⟩
          · have hstep : wt (k+1) = fun i =>
                (W j + 1) * wt k i + (if j.val = i.val then 1 else 0) := by
              exact recStep.trans (ite_eq_right hj)
            rw [hstep, stepSum j, stepSum j] at he
            exact unpack (hw a ha b hb j) (hw b hb a ha j) he
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
        · exact ih hk.le both.1 i h
        · have hij : i = j := Fin.ext h
          exact hij.symm ▸ both.2
    ext i
    exact recover n le_rfl eq i i.isLt
  refine ⟨inj, fun he => ?_⟩
  have hp := zeroTest P B (wt n) hc inj he
  refine ⟨hp, ?_⟩
  intro R _ v
  simp [hp]
