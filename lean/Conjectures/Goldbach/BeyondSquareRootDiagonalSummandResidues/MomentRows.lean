import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentForms
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentBase
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.NineFubini
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.LocalFiber
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RectMixed

/- This module applies the mixed weights estimate to every subfamily of
   the 48 rows, with one bound independent of the particular subfamily. -/
namespace GBDiag.MF
noncomputable section

open Finset GreenTao
open scoped BigOperators

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def mask (e : σ → Row) : Finset σ := univ.filter fun i => plusOne (e i)

def weight (W V a b Z : ℕ) (h g s z₁ z₂ z₃ x t t' : ℤ) (r : Row) : ℝ :=
  (if plusOne r then 1 else 0) + nu (wh W V r) Z
    (addr W V a b h g s z₁ z₂ z₃ x t t' r)

def support (w₀ Z : ℕ) := (range (Z + 1)).filter fun p => p.Prime ∧ w₀ < p

theorem support_mem {p w₀ Z : ℕ} (hp : p ∈ support w₀ Z) : p.Prime ∧ w₀ < p :=
  (mem_filter.mp hp).2

def degree (h g : ℤ) (p : ℕ) : ℕ := if (p:ℤ) ∣ h*g*(h+g)*(h-g) then 1 else 2

def defect (Pr : Finset ℕ) (h g : ℤ) : ℝ :=
  (∏ p ∈ Pr, (1 + (36 : ℝ)^48 / (p:ℝ)^(degree h g p : ℕ))) - 1

def cost (w₀ Z M : ℕ) (h g : ℤ) : ℝ :=
  2^48 * (defect (support w₀ Z) h g + 2^9 * (Z:ℝ)^240 / M)

theorem defect_nonneg (Pr : Finset ℕ) (h g : ℤ) : 0 ≤ defect Pr h g := by
  apply sub_nonneg.mpr
  exact Finset.one_le_prod₀ fun p _ => le_add_of_nonneg_right (by positivity)

structure Context (w₀ w c Z M N₁ N₂ H : ℕ) : Prop where
  ww : w₀ ≤ w
  cop : ∀ p : ℕ, p.Prime → w₀ < p → ¬ p ∣ c
  Zpos : 1 ≤ Z
  Mpos : 1 ≤ M
  l₁ : M ≤ N₁
  l₂ : M ≤ N₂
  lH : M ≤ H

def rect (N₁ N₂ H : ℕ) (S : Finset ℤ) : Fin 9 → Finset ℤ :=
  ![seg N₁, seg N₁, seg N₂, seg N₂, seg N₂, seg N₂, seg H, S, S]

theorem rect_ok {N₁ N₂ H M : ℕ} {S : Finset ℤ} (hl : M ≤ N₁) (hr : M ≤ N₂)
    (hH : M ≤ H) (hS : ∃ a b : ℤ, S = Icc a b) (hM : M ≤ S.card) :
    (∀ i, ∃ a b : ℤ, rect N₁ N₂ H S i = Icc a b) ∧ (∀ i, M ≤ (rect N₁ N₂ H S i).card) := by
  have length (n : ℕ) : (seg n).card = n := by simp [seg, Int.card_Icc]
  constructor
  · intro i
    fin_cases i <;> first | exact hS | exact ⟨1, _, rfl⟩
  · intro i
    fin_cases i <;> simp [rect, length, hl, hr, hH, hM]

private theorem wh_nonzero {p W V : ℕ} (i : Row) (hp : ¬ p ∣ wh W V i) :
    (match i with | .inl _ => (W : ZMod p) | .inr _ => (V : ZMod p)) ≠ 0 := by
  cases i <;> simpa [wh, ZMod.natCast_eq_zero_iff] using hp

private theorem single {p W V : ℕ} [Fact p.Prime] (a b c : ℕ) (h g s : ℤ)
    (i : Row) (hp : ¬ p ∣ wh W V i) :
    ((univ.filter (fun z => form (F := ZMod p) W V a b c h g s i z = 0)).card : ℝ) /
      (p:ℝ)^Fintype.card (Fin 9) = 1 / p := by
  obtain ⟨k,hk⟩ := pivot (W := (W : ZMod p)) (V := V) c h g s i (wh_nonzero i hp)
  exact localFiber_one _ k _ hk (increment _ _ _ _ _ _ _ _ _ k)

private theorem double {p W V c : ℕ} [Fact p.Prime] (a b : ℕ) (h g s : ℤ)
    (hc : ¬ p ∣ c) (hV : ¬ p ∣ V) (hd : 2 ≤ degree h g p)
    (i j : Row) (hij : i ≠ j) (hi : ¬ p ∣ wh W V i) (hj : ¬ p ∣ wh W V j) :
    ((univ.filter fun z => form (F := ZMod p) W V a b c h g s i z = 0 ∧
      form (F := ZMod p) W V a b c h g s j z = 0).card : ℝ) /
      (p:ℝ)^Fintype.card (Fin 9) ≤ 1 / (p:ℝ)^2 := by
  have hdet : ((h * g * (h+g) * (h-g) : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro he
    simp [degree, he] at hd
  push_cast at hdet
  obtain ⟨k,l,hkl,hmin⟩ := rank_two (W := (W : ZMod p)) (V := V) (c := c)
    s i j (wh_nonzero i hi) (wh_nonzero j hj)
    (by simpa [ZMod.natCast_eq_zero_iff] using hV)
    (by simpa [ZMod.natCast_eq_zero_iff] using hc) hdet hij
  exact le_of_eq (localFiber_two _ _ k l hkl _ _ _ _ hmin
    (increment _ _ _ _ _ _ _ _ i k) (increment _ _ _ _ _ _ _ _ i l)
    (increment _ _ _ _ _ _ _ _ j k) (increment _ _ _ _ _ _ _ _ j l))

private theorem trunc_le {d n w₀ Z M : ℕ} (h g : ℤ) (hd : d ≤ n) (hn : n ≤ 48)
    (hZ : 1 ≤ Z) :
    (2:ℝ)^d * ((∏ p ∈ support w₀ Z, (1 + (36:ℝ)^n / (p:ℝ)^(degree h g p : ℕ)) - 1) +
      2^Fintype.card (Fin 9) * (Z:ℝ)^(5*n) / M) ≤ cost w₀ Z M h g := by
  unfold cost
  apply mul_le_mul
  · exact pow_le_pow_right₀ (by norm_num) (hd.trans hn)
  · apply add_le_add
    · unfold defect
      apply sub_le_sub_right
      apply Finset.prod_le_prod₀
      · intros
        positivity
      · intros
        exact add_le_add le_rfl (div_le_div_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hn) (by positivity))
    · rw [Fintype.card_fin]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hZ)
          (show 5*n ≤ 240 by omega)) (by positivity)) (by positivity)
  · refine add_nonneg (sub_nonneg.mpr ?_) (by positivity)
    exact one_le_prod₀ (fun _ _ => le_add_of_nonneg_right (by positivity))
  · positivity

variable {w₀ w c Z M N₁ N₂ H : ℕ}

omit [Fintype σ] [DecidableEq σ] in
private theorem cover (hw : w₀ ≤ w) (e : σ → Row) :
    ∀ i, ∀ d ∈ selbergSupp (wh (gtW w) (gtW w₀) (e i)) Z,
      ∀ p, p.Prime → p ∣ d → p ∈ support w₀ Z := by
  apply primeCover
  intro i p hp hpZ hnd
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpZ), hp, ?_⟩
  by_contra! hle
  apply hnd
  cases e i with
  | inl r => exact (TZPS.prime_dvd_primorial_iff hp).mpr (hle.trans hw)
  | inr r => exact (TZPS.prime_dvd_primorial_iff hp).mpr hle

theorem rows_bound (ctx : Context w₀ w c Z M N₁ N₂ H)
    (a b : ℕ) (h g s : ℤ) (S : Finset ℤ)
    (hS : ∃ l u : ℤ, S = Icc l u) (hM : M ≤ S.card)
    (e : σ → Row) (he : Function.Injective e) (hn : Fintype.card σ ≤ 48) :
    |zAv N₁ N₂ H c (fun i j k x => 𝔼 t ∈ S, 𝔼 t' ∈ S,
      ∏ r, weight (gtW w) (gtW w₀) a b Z h g s i j k x t t' (e r)) -
        2 ^ (mask e).card| ≤ cost w₀ Z M h g := by
  obtain ⟨hI,hl⟩ := rect_ok ctx.l₁ ctx.l₂ ctx.lH hS hM
  have hh := rectMixed (fun r => wh (gtW w) (gtW w₀) (e r)) Z M ctx.Zpos ctx.Mpos
    (rect N₁ N₂ H S) hI hl (support w₀ Z) (fun _ hp => (support_mem hp).1) (cover ctx.ww e)
    (fun i => form (F := ℤ) (gtW w) (gtW w₀) a b c h g s (e i))
    (fun p i => form (F := ZMod p) (gtW w) (gtW w₀) a b c h g s (e i))
    (fun p _ i => cast_form p (gtW w) (gtW w₀) a b c h g s (e i)) (degree h g)
    (fun p _ => by unfold degree; split <;> decide)
    (by
      intro p hp _ i hi
      let : Fact p.Prime := ⟨(support_mem hp).1⟩
      exact single a b c h g s (e i) hi)
    (by
      intro p hp _ hd i j hij hi hj
      obtain ⟨hpp,hgt⟩ := support_mem hp
      let : Fact p.Prime := ⟨hpp⟩
      exact double a b h g s (ctx.cop p hpp hgt)
        (show ¬ p ∣ gtW w₀ from fun he' => not_le.mpr hgt ((TZPS.prime_dvd_primorial_iff hpp).mp he'))
        hd (e i) (e j) (he.ne hij) hi hj) (mask e)
  refine le_trans ?_ (trunc_le (d := (mask e).card) h g (card_le_univ _) hn ctx.Zpos)
  rw [nineFubini] at hh
  have hm (r : σ) : r ∈ mask e ↔ plusOne (e r) := by simp [mask]
  simp only [hm] at hh
  exact hh

end
end GBDiag.MF
