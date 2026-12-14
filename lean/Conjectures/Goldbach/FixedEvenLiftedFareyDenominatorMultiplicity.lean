import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card

open Finset

theorem Conjectures.Goldbach.FixedEvenLiftedFareyDenominatorMultiplicity : (by
  classical
  exact ∀ D q a : ℕ, 0 < D → 0 < q → a < q → a.Coprime q →
    let d := fun k : ℕ => D*q / Nat.gcd (a+k*q) (D*q)
    (∀ k < D, d k / Nat.gcd (d k) D = q) ∧
    (∀ v : ℕ, ((Finset.range D).filter (fun k => d k = v)).card ≤ Nat.gcd v D)) := by
  classical
  intro D q a hD hq _ ha d
  let g (k : ℕ) := Nat.gcd (a+k*q) (D*q)
  have hgpos (k : ℕ) : 0 < g k := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hD hq)
  have hgc (k : ℕ) : (g k).Coprime q :=
    ((Nat.coprime_add_mul_right_left a q k).mpr ha).coprime_dvd_left (Nat.gcd_dvd_left _ _)
  have hgD (k : ℕ) : g k ∣ D := (hgc k).dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _)
  have hprod (k : ℕ) : d k * g k = D*q := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hd (k : ℕ) : d k = (D/g k)*q := by
    apply Nat.eq_of_mul_eq_mul_right (hgpos k)
    rw [hprod, mul_right_comm (D/g k), Nat.div_mul_cancel (hgD k)]
  have hgd (k : ℕ) : Nat.gcd (d k) D = D/g k := by
    rw [hd]
    calc
      _ = Nat.gcd ((D/g k)*q) ((D/g k)*g k) :=
        congrArg (Nat.gcd ((D/g k)*q)) (Nat.div_mul_cancel (hgD k)).symm
      _ = D/g k := by rw [Nat.gcd_mul_left, (hgc k).symm.gcd_eq_one, mul_one]
  refine ⟨fun k _ => ?_, fun v => ?_⟩
  · rw [hgd, hd, Nat.mul_div_cancel_left _ (Nat.div_pos
      (Nat.le_of_dvd hD (hgD k)) (hgpos k))]
  · let S := (range D).filter fun k => d k = v
    change S.card ≤ Nat.gcd v D
    by_cases hn : S.Nonempty
    · obtain ⟨k₀,hk₀⟩ := hn
      have hd₀ : d k₀ = v := (mem_filter.mp hk₀).2
      have hv : 0 < v := by
        rw [← hd₀, hd]
        exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hD (hgD k₀)) (hgpos k₀)) hq
      have hg (k : ℕ) (hk : k ∈ S) : g k = g k₀ := by
        have he : d k = v := (mem_filter.mp hk).2
        have eq₁ := hprod k
        have eq₂ := hprod k₀
        rw [he] at eq₁
        rw [hd₀] at eq₂
        exact Nat.eq_of_mul_eq_mul_left hv (eq₁.trans eq₂.symm)
      rw [← hd₀, hgd, ← card_range (D/g k₀)]
      refine card_le_card_of_injOn (fun k => k/g k₀) ?_ ?_
      · intro k hk
        apply mem_range.mpr
        apply (Nat.div_lt_iff_lt_mul (hgpos k₀)).2
        rw [Nat.div_mul_cancel (hgD k₀)]
        exact mem_range.mp (mem_filter.mp hk).1
      · intro k hk l hl he
        have h₁ : g k₀ ∣ a+k*q := hg k hk ▸ Nat.gcd_dvd_left (a+k*q) (D*q)
        have h₂ : g k₀ ∣ a+l*q := hg l hl ▸ Nat.gcd_dvd_left (a+l*q) (D*q)
        have hm₁ : Nat.ModEq (g k₀) (a+k*q) 0 := Nat.modEq_zero_iff_dvd.mpr h₁
        have hm₂ : Nat.ModEq (g k₀) (a+l*q) 0 := Nat.modEq_zero_iff_dvd.mpr h₂
        have hm := Nat.ModEq.add_left_cancel' a (hm₁.trans hm₂.symm)
        have hkl := Nat.ModEq.cancel_right_of_coprime (hgc k₀).gcd_eq_one hm
        exact Nat.ext_div_modEq he hkl
    · simp [not_nonempty_iff_eq_empty.mp hn]
