import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

private lemma conic_card (p : ℕ) [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    [DecidablePred (fun uv : ZMod p × ZMod p => uv.2 ^ 2 = uv.1 * (uv.1 + 1))] :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun uv => uv.2 ^ 2 = uv.1 * (uv.1 + 1))).card = p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [h4]
    exact mul_ne_zero h2ne h2ne
  have hTcard : ((Finset.univ : Finset (ZMod p)).erase 0).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card]
  rw [← hTcard]
  refine Finset.card_bij (fun uv _ => 2 * uv.1 + 1 - 2 * uv.2) ?_ ?_ ?_
  · intro a ha
    have hrel : a.2 ^ 2 = a.1 * (a.1 + 1) := (Finset.mem_filter.mp ha).2
    have hprod : (2 * a.1 + 1 - 2 * a.2) * (2 * a.1 + 1 + 2 * a.2) = 1 := by
      have hdiff : (2 * a.1 + 1 - 2 * a.2) * (2 * a.1 + 1 + 2 * a.2) - 1 =
          4 * (a.1 * (a.1 + 1) - a.2 ^ 2) := by ring
      rw [hrel, sub_self, mul_zero] at hdiff
      exact sub_eq_zero.mp hdiff
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hzero
    rw [hzero, zero_mul] at hprod
    exact zero_ne_one hprod
  · intro a₁ ha₁ a₂ ha₂ heq
    have hrel₁ : a₁.2 ^ 2 = a₁.1 * (a₁.1 + 1) := (Finset.mem_filter.mp ha₁).2
    have hrel₂ : a₂.2 ^ 2 = a₂.1 * (a₂.1 + 1) := (Finset.mem_filter.mp ha₂).2
    have hprod₁ : (2 * a₁.1 + 1 - 2 * a₁.2) * (2 * a₁.1 + 1 + 2 * a₁.2) = 1 := by
      have hdiff : (2 * a₁.1 + 1 - 2 * a₁.2) * (2 * a₁.1 + 1 + 2 * a₁.2) - 1 =
          4 * (a₁.1 * (a₁.1 + 1) - a₁.2 ^ 2) := by ring
      rw [hrel₁, sub_self, mul_zero] at hdiff
      exact sub_eq_zero.mp hdiff
    have hprod₂ : (2 * a₂.1 + 1 - 2 * a₂.2) * (2 * a₂.1 + 1 + 2 * a₂.2) = 1 := by
      have hdiff : (2 * a₂.1 + 1 - 2 * a₂.2) * (2 * a₂.1 + 1 + 2 * a₂.2) - 1 =
          4 * (a₂.1 * (a₂.1 + 1) - a₂.2 ^ 2) := by ring
      rw [hrel₂, sub_self, mul_zero] at hdiff
      exact sub_eq_zero.mp hdiff
    have hxne : 2 * a₁.1 + 1 - 2 * a₁.2 ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at hprod₁
      exact zero_ne_one hprod₁
    have hmul_eq : (2 * a₁.1 + 1 - 2 * a₁.2) * (2 * a₁.1 + 1 + 2 * a₁.2) =
        (2 * a₁.1 + 1 - 2 * a₁.2) * (2 * a₂.1 + 1 + 2 * a₂.2) := by
      rw [hprod₁, heq, hprod₂]
    have heq_plus : 2 * a₁.1 + 1 + 2 * a₁.2 = 2 * a₂.1 + 1 + 2 * a₂.2 :=
      mul_left_cancel₀ hxne hmul_eq
    have hu4 : 4 * (a₁.1 - a₂.1) = 0 := by
      calc 4 * (a₁.1 - a₂.1)
          = ((2 * a₁.1 + 1 - 2 * a₁.2) + (2 * a₁.1 + 1 + 2 * a₁.2)) -
            ((2 * a₂.1 + 1 - 2 * a₂.2) + (2 * a₂.1 + 1 + 2 * a₂.2)) := by ring
        _ = 0 := by rw [heq, heq_plus, sub_self]
    have hv4 : 4 * (a₁.2 - a₂.2) = 0 := by
      calc 4 * (a₁.2 - a₂.2)
          = ((2 * a₁.1 + 1 + 2 * a₁.2) - (2 * a₁.1 + 1 - 2 * a₁.2)) -
            ((2 * a₂.1 + 1 + 2 * a₂.2) - (2 * a₂.1 + 1 - 2 * a₂.2)) := by ring
        _ = 0 := by rw [heq, heq_plus, sub_self]
    have hu : a₁.1 = a₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp hu4).resolve_left h4ne)
    have hv : a₁.2 = a₂.2 := sub_eq_zero.mp ((mul_eq_zero.mp hv4).resolve_left h4ne)
    exact Prod.ext hu hv
  · intro b hb
    have hbne : b ≠ 0 := (Finset.mem_erase.mp hb).1
    let u : ZMod p := (b + b⁻¹ - 2) / 4
    let v : ZMod p := (b⁻¹ - b) / 4
    have hv_eq : v ^ 2 = u * (u + 1) := by
      dsimp only [u, v]
      field_simp [hbne, h4ne]
      ring
    have hmap : 2 * u + 1 - 2 * v = b := by
      dsimp only [u, v]
      field_simp [hbne, h4ne]
      ring
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_eq⟩, hmap⟩

private lemma exists_square_neg_one_mod_eight (p : ℕ) [NeZero p] (hp : p.Prime)
    (hp3 : 3 ≤ p) (hp8 : p % 8 = 1) :
    ∃ zeta : ZMod p, zeta ^ 2 = -1 ∧ IsSquare zeta := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    have h1 : orderOf g = Nat.card (ZMod p)ˣ := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
  let m : ℕ := (p - 1) / 8
  have hm8 : 8 * m = p - 1 := by omega
  have hmpos : 0 < m := by omega
  let eta : (ZMod p)ˣ := g ^ m
  have heta8 : eta ^ (8 : ℕ) = 1 := by
    dsimp only [eta]
    rw [← pow_mul, mul_comm m 8, hm8, ← hord, pow_orderOf_eq_one]
  have heta4_ne : eta ^ (4 : ℕ) ≠ 1 := by
    intro h4
    dsimp only [eta] at h4
    rw [← pow_mul] at h4
    have hdvd : orderOf g ∣ m * 4 := orderOf_dvd_iff_pow_eq_one.mpr h4
    rw [hord, ← hm8] at hdvd
    have hle : 8 * m ≤ m * 4 := Nat.le_of_dvd (by omega) hdvd
    omega
  let x : ZMod p := (eta : ZMod p)
  have hx8 : x ^ (8 : ℕ) = 1 := by
    dsimp only [x]
    rw [← Units.val_pow_eq_pow_val, heta8, Units.val_one]
  have hx4_ne : x ^ (4 : ℕ) ≠ 1 := by
    intro h4
    apply heta4_ne
    apply Units.ext
    simpa [x, Units.val_pow_eq_pow_val] using h4
  have hx4_sq : (x ^ (4 : ℕ)) ^ (2 : ℕ) = 1 := by
    calc (x ^ (4 : ℕ)) ^ (2 : ℕ) = x ^ (8 : ℕ) := by ring
      _ = 1 := hx8
  have hx4 : x ^ (4 : ℕ) = -1 := (sq_eq_one_iff.mp hx4_sq).resolve_left hx4_ne
  refine ⟨x ^ (2 : ℕ), ?_, ⟨x, by ring⟩⟩
  calc (x ^ (2 : ℕ)) ^ (2 : ℕ) = x ^ (4 : ℕ) := by ring
    _ = -1 := hx4

theorem Conjectures.Goldbach.Ms04GaussianUnitCompatibilityAndModpConic : (letI := Classical.propDecidable;
(∀ (zeta : ℂ) (k : ℤ),
  zeta ^ (4 : ℕ) = 1 →
  let w : ℂ := zeta * (Complex.I ^ k)
  w ^ (4 : ℕ) = 1 ∧
  (Finset.range 4).sum (fun j => w ^ j) = (if w = 1 then 4 else 0)) ∧
(∀ (p : ℕ) [NeZero p],
  p.Prime → 3 ≤ p →
  (((Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun uv => uv.2 ^ 2 = uv.1 * (uv.1 + 1))).card = p - 1) ∧
  (p % 8 = 1 → ∃ zeta : ZMod p, zeta ^ 2 = -1 ∧ IsSquare zeta))) := by
  letI := Classical.propDecidable
  constructor
  · intro zeta k hzeta
    intro w
    have hI4 : (Complex.I : ℂ) ^ (4 : ℕ) = 1 := by
      calc (Complex.I : ℂ) ^ (4 : ℕ) = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by ring
    have hIk4 : (Complex.I ^ k) ^ (4 : ℕ) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm k ((4 : ℕ) : ℤ), zpow_mul, zpow_natCast, hI4,
        one_zpow]
    have hw4 : w ^ (4 : ℕ) = 1 := by
      dsimp only [w]
      rw [mul_pow, hzeta, hIk4, one_mul]
    refine ⟨hw4, ?_⟩
    have hsum : (Finset.range 4).sum (fun j => w ^ j) = 1 + w + w ^ 2 + w ^ 3 := by
      simp [Finset.sum_range_succ]
    rw [hsum]
    split_ifs with hw1
    · rw [hw1]
      norm_num
    · have hmul : (w - 1) * (1 + w + w ^ 2 + w ^ 3) = 0 := by
        have h1 : (w - 1) * (1 + w + w ^ 2 + w ^ 3) = w ^ (4 : ℕ) - 1 := by ring
        rw [h1, hw4, sub_self]
      rcases mul_eq_zero.mp hmul with h0 | h0
      · exact False.elim (hw1 (sub_eq_zero.mp h0))
      · exact h0
  · intro p _ hp hp3
    exact ⟨conic_card p hp hp3, exists_square_neg_one_mod_eight p hp hp3⟩
