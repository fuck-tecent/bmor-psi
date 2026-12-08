import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Embedding
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace Conjectures.Goldbach.KcTargetCor112LowerBoundAux

theorem blocks (L : Finset ℕ) (T k : ℕ) (hcard : L.card ≤ T * k) :
    ∃ B : Fin T → Finset ℕ, (∀ i, B i ⊆ L ∧ (B i).card ≤ k) ∧
      ∀ a ∈ L, ∃ i, a ∈ B i := by
  classical
  let e : L ↪ Fin T × Fin k :=
    (L.equivFin.toEmbedding.trans (Fin.castLEEmb hcard)).trans finProdFinEquiv.symm.toEmbedding
  let B (i : Fin T) := L.filter fun a => ∃ ha : a ∈ L, (e ⟨a, ha⟩).1 = i
  have hmem {i : Fin T} {a : ℕ} (ha : a ∈ B i) :
      ∃ h : a ∈ L, (e ⟨a, h⟩).1 = i := (Finset.mem_filter.mp ha).2
  refine ⟨B, ?_, ?_⟩
  · intro i
    refine ⟨Finset.filter_subset _ _, ?_⟩
    let inc (a : B i) : L := ⟨a.val, (Finset.mem_filter.mp a.property).1⟩
    let snd (a : B i) := (e (inc a)).2
    have hinj : Function.Injective snd := by
      intro a b hab
      have ha : (e (inc a)).1 = i := (hmem a.property).choose_spec
      have hb : (e (inc b)).1 = i := (hmem b.property).choose_spec
      have heq : inc a = inc b := e.injective (Prod.ext (ha.trans hb.symm) hab)
      exact Subtype.ext (congrArg (fun x : L => x.val) heq)
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective snd hinj
  · intro a ha
    exact ⟨(e ⟨a, ha⟩).1, Finset.mem_filter.mpr ⟨ha, ha, rfl⟩⟩

theorem prod_le_half {X C : ℝ} {B : Finset ℕ} (hX : 16 ≤ X) (hC : 0 < C)
    (hsize : ∀ a ∈ B, (a : ℝ) ≤ (Real.log X) ^ C)
    (hcard : B.card ≤ ⌊Real.log (X / 2) / (C * Real.log (Real.log X))⌋₊) :
    ((∏ a ∈ B, a : ℕ) : ℝ) ≤ X / 2 := by
  have hx : 0 < X := by linarith
  have hl : 1 < Real.log X :=
    (Real.lt_log_iff_exp_lt hx).2 (Real.exp_one_lt_three.trans (by linarith))
  have hl0 : 0 < Real.log X := by linarith
  have hd : 0 < C * Real.log (Real.log X) := mul_pos hC (Real.log_pos hl)
  have hq : 0 ≤ Real.log (X / 2) / (C * Real.log (Real.log X)) :=
    div_nonneg (Real.log_nonneg (by linarith)) hd.le
  have hmul := (le_div_iff₀ hd).1 ((Nat.cast_le.mpr hcard).trans (Nat.floor_le hq))
  have hpow : ((Real.log X) ^ C) ^ B.card ≤ X / 2 := by
    apply (Real.log_le_log_iff (pow_pos (Real.rpow_pos_of_pos hl0 _) _) (by positivity)).1
    rwa [Real.log_pow, Real.log_rpow hl0]
  apply le_trans _ hpow
  rw [Nat.cast_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hsize

theorem block_witness {X : ℝ} {B : Finset ℕ} (hX : 16 ≤ X)
    (hc : ∀ a ∈ B, 1 < a ∧ ¬ a.Prime)
    (hprod : ((∏ a ∈ B, a : ℕ) : ℝ) ≤ X / 2) :
    ∃ N : ℕ, (Even N ∧ X ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * X) ∧
      ∀ a ∈ B, ∀ (p : ℕ) (q : ℤ), p.Prime →
        (N : ℤ) ≠ (p : ℤ) + (a : ℤ) * q := by
  let P : ℕ := ∏ a ∈ B, a
  let D := 2 * P
  have hP : 0 < P := Finset.prod_pos fun a ha => lt_trans Nat.zero_lt_one (hc a ha).1
  have hDr : 0 < (D : ℝ) := by exact_mod_cast (show 0 < 2 * P by omega)
  have hDx : (D : ℝ) ≤ X := by
    change (P : ℝ) ≤ X / 2 at hprod
    simpa [D] using (show 2 * (P : ℝ) ≤ X by linarith)
  let T : ℕ := ⌈X / (D : ℝ)⌉₊
  have hlo : X ≤ (T : ℝ) * D := (div_le_iff₀ hDr).mp (Nat.le_ceil _)
  have hhi : (T : ℝ) * D < X + D := by
    apply (lt_div_iff₀ hDr).mp
    rw [add_div, div_self hDr.ne']
    exact Nat.ceil_lt_add_one (div_nonneg (by linarith) hDr.le)
  refine ⟨D * T, ⟨⟨P * T, by dsimp [D]; ring⟩, ?_, ?_⟩, ?_⟩
  · simpa only [Nat.cast_mul, mul_comm] using hlo
  · rw [Nat.cast_mul, mul_comm]
    linarith only [hhi, hDx]
  · intro a ha p q hp heq
    have haP : a ∣ P := Finset.dvd_prod_of_mem id ha
    have haN : a ∣ D * T := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right haP 2) T
    have hz : (a : ℤ) ∣ ((D * T : ℕ) : ℤ) := by exact_mod_cast haN
    rw [heq] at hz
    have hapz : (a : ℤ) ∣ (p : ℤ) := (dvd_add_left (dvd_mul_right _ _)).mp hz
    have hap : a ∣ p := by exact_mod_cast hapz
    rcases hp.eq_one_or_self_of_dvd a hap with h | h
    · have := (hc a ha).1
      omega
    · exact (hc a ha).2 (h ▸ hp)

end Conjectures.Goldbach.KcTargetCor112LowerBoundAux

theorem Conjectures.Goldbach.KcTargetCor112LowerBound : (∀ (X : ℝ), 16 ≤ X → ∀ (C : ℝ), 0 < C → ∀ (T : ℕ), 1 ≤ T → ∀ Ls : Finset ℕ,
  (∀ a ∈ Ls, 1 < a ∧ ¬ Nat.Prime a ∧ (a : ℝ) ≤ (Real.log X) ^ C) →
  (∀ Ts : Finset ℕ, (∀ N ∈ Ts, Even N ∧ (X : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * X) → Ts.card ≤ T →
    ∃ a ∈ Ls, ∀ N ∈ Ts, ∃ (p : ℕ) (q : ℤ), Nat.Prime p ∧ (N : ℤ) = (p : ℤ) + (a : ℤ) * q) →
  (Ls.card : ℝ) > (T : ℝ) * (Nat.floor (Real.log (X / 2) / (C * Real.log (Real.log X))) : ℝ)) := by
  classical
  intro X hX C hC T _ Ls hLs hcover
  let k : ℕ := Nat.floor (Real.log (X / 2) / (C * Real.log (Real.log X)))
  change (T : ℝ) * (k : ℝ) < (Ls.card : ℝ)
  by_contra! hsmall
  have hcard : Ls.card ≤ T * k := by exact_mod_cast hsmall
  obtain ⟨B, hB, hpartition⟩ := Conjectures.Goldbach.KcTargetCor112LowerBoundAux.blocks Ls T k hcard
  have hw (i : Fin T) : ∃ N : ℕ, (Even N ∧ X ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * X) ∧
      ∀ a ∈ B i, ∀ (p : ℕ) (q : ℤ), p.Prime → (N : ℤ) ≠ (p : ℤ) + (a : ℤ) * q := by
    have hsub := (hB i).1
    apply Conjectures.Goldbach.KcTargetCor112LowerBoundAux.block_witness hX
    · exact fun a ha => ⟨(hLs a (hsub ha)).1, (hLs a (hsub ha)).2.1⟩
    · exact Conjectures.Goldbach.KcTargetCor112LowerBoundAux.prod_le_half hX hC (fun a ha => (hLs a (hsub ha)).2.2) (hB i).2
  let n (i : Fin T) := (hw i).choose
  let Ts : Finset ℕ := Finset.univ.image n
  have hgood (N : ℕ) (hN : N ∈ Ts) : Even N ∧ X ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * X := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hN
    exact (hw i).choose_spec.1
  have hcount : Ts.card ≤ T := by
    calc
      Ts.card ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_image_le
      _ = T := by simp
  obtain ⟨a, ha, hall⟩ := hcover Ts hgood hcount
  obtain ⟨i, hai⟩ := hpartition a ha
  have hmem : n i ∈ Ts := Finset.mem_image_of_mem n (Finset.mem_univ i)
  obtain ⟨p, q, hp, heq⟩ := hall (n i) hmem
  exact (hw i).choose_spec.2 a hai p q hp heq
