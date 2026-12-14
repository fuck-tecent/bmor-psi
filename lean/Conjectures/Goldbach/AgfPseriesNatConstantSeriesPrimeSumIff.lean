import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Irreducible.Defs
import Mathlib.Data.Nat.Prime.Defs

open PowerSeries

private theorem constant_of_sum {g h : PowerSeries ℕ} {n : ℕ} (he : g + h = C n) :
    g = C (constantCoeff g) := by
  ext i
  by_cases hi : i = 0
  · simp [hi]
  have h0 := congrArg (coeff i) he
  rw [map_add, coeff_C_of_ne_zero hi] at h0
  rw [coeff_C_of_ne_zero hi]
  omega

private theorem eleven : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 11 := by
  rintro ⟨p, q, hp, hq, he⟩
  rcases hp.eq_two_or_odd with h|h
  · have : q = 9 := by omega
    subst q; exact (by decide : ¬ Nat.Prime 9) hq
  rcases hq.eq_two_or_odd with h'|h'
  · have : p = 9 := by omega
    subst p; exact (by decide : ¬ Nat.Prime 9) hp
  omega

open PowerSeries in
private theorem nat_irred (a : ℕ) : Irreducible ((PowerSeries.C a : PowerSeries ℕ) + PowerSeries.X) := by
  have hlin : coeff 1 (C a + X : PowerSeries ℕ) = 1 := by
    rw [map_add, coeff_C_of_ne_zero one_ne_zero, coeff_one_X, zero_add]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_right_inv
    have h0 := congrArg (constantCoeff (R := ℕ)) hg
    rw [map_mul, map_one] at h0
    have h1 := congrArg (coeff 1 (R := ℕ)) hg
    rw [coeff_one_mul, hlin, one_mul, Nat.eq_one_of_mul_eq_one_left h0,
      coeff_one, ite_eq_right one_ne_zero] at h1
    omega
  · intro u v huv
    have aux (f g : PowerSeries ℕ) (hfg : C a + X = f * g)
        (h : coeff 1 g * constantCoeff f = 1) : IsUnit f := by
      suffices hEq : f = 1 by rw [hEq]; exact isUnit_one
      apply PowerSeries.ext
      intro n
      by_cases hn : n = 0
      · rw [hn, coeff_zero_one, coeff_zero_eq_constantCoeff]
        exact Nat.eq_one_of_mul_eq_one_left h
      have hle : coeff n f * coeff 1 g ≤ coeff (n+1) (f*g) := by
        rw [coeff_mul]
        exact Finset.single_le_sum
          (f := fun p : ℕ × ℕ => coeff p.1 f * coeff p.2 g)
          (fun _ _ => Nat.zero_le _) (show (n,1) ∈ Finset.antidiagonal (n+1) from
            Finset.mem_antidiagonal.mpr rfl)
      rw [Nat.eq_one_of_mul_eq_one_right h, mul_one, ← hfg, map_add,
        coeff_C_of_ne_zero (Nat.succ_ne_zero n), coeff_X, ite_eq_right (by omega), zero_add] at hle
      rw [coeff_one, ite_eq_right hn]
      exact Nat.eq_zero_of_le_zero hle
    rw [huv, coeff_one_mul] at hlin
    have cases : coeff 1 u * constantCoeff v = 1 ∨ coeff 1 v * constantCoeff u = 1 := by omega
    rcases cases with hu | hv
    · exact Or.inr (aux v u (huv.trans (mul_comm _ _)) hu)
    · exact Or.inl (aux u v huv hv)

private theorem irred_C_iff (p : ℕ) : Irreducible (C p : PowerSeries ℕ) ↔ p.Prime := by
  rw [← Nat.irreducible_iff_nat_prime]
  constructor
  · intro hs
    constructor
    · exact fun hp => hs.not_isUnit (hp.map C)
    · intro a b hab
      have hm : C p = C a * C b := by rw [hab, map_mul]
      rcases hs.isUnit_or_isUnit hm with ha | hb
      · exact Or.inl (by simpa only [constantCoeff_C] using ha.map constantCoeff)
      · exact Or.inr (by simpa only [constantCoeff_C] using hb.map constantCoeff)
  · intro hp
    constructor
    · intro hs
      exact hp.not_isUnit (by simpa only [constantCoeff_C] using hs.map constantCoeff)
    · intro f g hfg
      have aux (u v : PowerSeries ℕ) (h : C p = u * v)
          (hu : IsUnit (constantCoeff u)) : IsUnit u := by
        have hv : coeff 0 v ≠ 0 := by
          rw [coeff_zero_eq_constantCoeff]
          intro hv0
          apply hp.ne_zero
          have h0 := congrArg (constantCoeff (R := ℕ)) h
          rwa [constantCoeff_C, map_mul, hv0, mul_zero] at h0
        suffices he : u = C (constantCoeff u) by rw [he]; exact hu.map C
        apply PowerSeries.ext
        intro n
        by_cases hn : n = 0
        · rw [hn, coeff_zero_eq_constantCoeff, constantCoeff_C]
        have hle : coeff n u * coeff 0 v ≤ coeff n (u * v) := by
          rw [coeff_mul]
          exact Finset.single_le_sum
            (f := fun i : ℕ × ℕ => coeff i.1 u * coeff i.2 v)
            (fun _ _ => Nat.zero_le _) (show (n, 0) ∈ Finset.antidiagonal n from
              Finset.mem_antidiagonal.mpr rfl)
        rw [← h, coeff_C_of_ne_zero hn] at hle
        rw [coeff_C_of_ne_zero hn]
        exact (mul_eq_zero.mp (Nat.eq_zero_of_le_zero hle)).resolve_right hv
      have h0 := congrArg (constantCoeff (R := ℕ)) hfg
      rw [constantCoeff_C, map_mul] at h0
      rcases hp.isUnit_or_isUnit h0 with hf | hg
      · exact Or.inl (aux f g hfg hf)
      · exact Or.inr (aux g f (hfg.trans (mul_comm _ _)) hg)

theorem Conjectures.Goldbach.AgfPseriesNatConstantSeriesPrimeSumIff : (by
  classical
  exact
    (∀ n : ℕ,
      (∃ g h : PowerSeries ℕ, Irreducible g ∧ Irreducible h ∧ g + h = (PowerSeries.C n : PowerSeries ℕ)) ↔
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)) ∧
    (¬ ∃ g h : PowerSeries ℕ, Irreducible g ∧ Irreducible h ∧ g + h = (PowerSeries.C 11 : PowerSeries ℕ)) ∧
    (∃ g h : PowerSeries ℕ, Irreducible g ∧ Irreducible h ∧
      g + h = (PowerSeries.C 11 : PowerSeries ℕ) + (PowerSeries.C 2 : PowerSeries ℕ) * PowerSeries.X)) := by
  have hs (n : ℕ) :
      (∃ g h : PowerSeries ℕ, Irreducible g ∧ Irreducible h ∧ g + h = C n) ↔
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) := by
    constructor
    · rintro ⟨g, h, hg, hh, he⟩
      refine ⟨constantCoeff g, constantCoeff h, (irred_C_iff _).mp ?_,
        (irred_C_iff _).mp ?_, ?_⟩
      · rwa [← constant_of_sum he]
      · rwa [← constant_of_sum ((add_comm h g).trans he)]
      · simpa only [map_add, constantCoeff_C] using congrArg constantCoeff he
    · rintro ⟨p, q, hp, hq, rfl⟩
      exact ⟨C p, C q, (irred_C_iff _).mpr hp, (irred_C_iff _).mpr hq, (map_add C p q).symm⟩
  refine ⟨hs, fun h => eleven ((hs 11).mp h), C 11 + X, C 0 + X,
    nat_irred 11, nat_irred 0, ?_⟩
  simp only [map_zero, map_ofNat]
  ring
