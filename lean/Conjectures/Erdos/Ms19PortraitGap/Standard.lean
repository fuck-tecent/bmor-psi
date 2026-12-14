import Conjectures.Erdos.Ms19PortraitGap.Marked
import Conjectures.Erdos.Ms19VojtaProductCount.Contexts

/-!
Use a single search depth d. A counterexample must have height larger
than d and violate the inequality with slope D - 1 + 1/d.
No computation of the joint field or of exact preperiods is needed.
-/

noncomputable section

namespace Portrait
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Product (Context)
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta.Transfer.StandardArithmetic


def parameter (a : Context) := a.x 1 - a.x 0 * a.x 0

def eligible (D m n : ℕ) : Prop :=
  0 < D ∧ 0 < n ∧ (D+D+1+1 ≤ n ∨
    (D+D+1+1+1 ≤ m+n ∧ (n = 1+1 → D+D+1+1+1+1 ≤ m+n)))

lemma eligible_iff (D m n : ℕ) : eligible D m n ↔ 1 ≤ D ∧ Long D m n := by
  unfold eligible Long
  split_ifs <;> omega

def violates (a : Context) (b : ℕ × ℕ × ℕ) (d : ℕ) : Prop :=
  let D := b.1
  let m := b.2.1
  let n := b.2.2
  let H := height (parameter a)
  let Δ := Real.log |(NumberField.discr a.K : ℝ)| / (Module.finrank ℚ a.K : ℝ)
  Module.finrank ℚ a.K ≤ D ∧ eligible D m n ∧
  (∀ i : ℕ, a.x (i+1) = a.x i * a.x i + parameter a) ∧
  a.x (m+n) = a.x m ∧
  (∀ i j : ℕ, i < m+n → j < m+n → a.x i = a.x j → i = j) ∧
  (d : ℝ) < H ∧ (d : ℝ) * (Δ + H) < H + (d : ℝ) * ((D : ℝ) * H)

lemma depth_down (H Δ B : ℝ) (d e : ℕ) (h : d ≤ e) (hu : (e : ℝ) < H)
    (hv : (e : ℝ) * (Δ + H) < H + (e : ℝ) * (B * H)) :
    (d : ℝ) * (Δ + H) < H + (d : ℝ) * (B * H) := by
  by_cases hp : 0 ≤ Δ + H - B * H
  · have h' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) hp
    linarith only [hv,h']
  have h' := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) d) (le_of_not_ge hp)
  linarith only [h',hu,Nat.cast_nonneg (α := ℝ) e]

theorem violates_anti (a : Context) (b : ℕ × ℕ × ℕ) (d e : ℕ) (h : d ≤ e)
    (he : violates a b e) : violates a b d := by
  obtain ⟨hf,hl,hs,hr,hi,hu,hv⟩ := he
  exact ⟨hf,hl,hs,hr,hi,(Nat.cast_le.mpr h).trans_lt hu,depth_down _ _ _ d e h hu hv⟩

theorem estimate {H Δ : ℝ} {D u : ℕ} (hu : 0 < u) (hH : 0 ≤ H) (hΔ : 0 ≤ Δ)
    (h : (u : ℝ) < H → ¬ (u : ℝ) * (Δ + H) < H + (u : ℝ) * ((D : ℝ) * H)) :
    ((D : ℝ)-1+1/(u : ℝ))*H ≤ Δ + ((D*u : ℕ) : ℝ) := by
  have hp : 0 < (u : ℝ) := by exact_mod_cast hu
  rw [Nat.cast_mul]
  rcases lt_or_ge (u : ℝ) H with he|he
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_of_mul_le_mul_left _ hp
    have hl := not_lt.mp (h he)
    field_simp
    linarith only [hl]
  · have h1 : 1 ≤ (u : ℝ) := by exact_mod_cast hu
    have hc : (D : ℝ)-1+1/(u : ℝ) ≤ D :=
      by linarith only [(div_le_one hp).mpr h1]
    exact le_add_of_nonneg_of_le hΔ (mul_le_mul hc he hH (Nat.cast_nonneg D))

theorem standard_gap {D m n u : ℕ} (hu : 0 < u) (hd : 1 ≤ D) (hl : Long D m n)
    (ok : ∀ a, ¬violates a (D,m,n) u)
    (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K ≤ D) (c z : K)
    (hr : it c z (m+n) = it c z m) (hi : Set.InjOn (it c z) (Set.Iio (m+n))) :
    let e := (Module.finrank ℚ K : ℝ)
    ((D : ℝ)-1+1/(u : ℝ)) * (Height.logHeight₁ c / e) ≤
      Real.log |(NumberField.discr K : ℝ)| / e + ((D*u : ℕ) : ℝ) := by
  let a : Context := ⟨K,it c z,0⟩
  have ep : parameter a = (show a.K from c) := by
    change it c z 1 - it c z 0 * it c z 0 = c
    rw [it_succ,pow_two,add_sub_cancel_left]
  have es (i : ℕ) : a.x (i+1) = a.x i * a.x i + parameter a := by
    rw [ep]
    exact (it_succ c z i).trans (by rw [pow_two])
  have hΔ : 0 ≤ Real.log |(NumberField.discr K : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K))
  dsimp only
  apply estimate hu (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))
    (div_nonneg hΔ (Nat.cast_nonneg _))
  intro hp hf
  apply ok a
  refine ⟨hK,(eligible_iff D m n).mpr ⟨hd,hl⟩,es,hr,fun i j h k => hi h k,?_⟩
  rw [ep,height_eq]
  exact ⟨hp,hf⟩

end Portrait
end
