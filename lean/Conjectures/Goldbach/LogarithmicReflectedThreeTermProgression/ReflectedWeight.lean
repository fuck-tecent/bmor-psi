import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DecoupleLiftDefs
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.WinFactor

/-! Two admissible tests for the reflected correlation. In the second
orientation the test carries the indicator of the original center set. -/

noncomputable section
namespace ShortAP.RefJoin
open Finset Directional Decouple
open scoped BigOperators

variable {q X C a b N₀ d r s : ℕ} {E : Finset ℕ} {ν : ℤ → ℝ}
  {A : Vec d → Fin r → ℤ} {B : Vec d → Fin s → ℤ}

def partner (X : ℕ) (A : Vec d → Fin r → ℤ) (B : Vec d → Fin s → ℤ)
    (ν : ℤ → ℝ) (e : Bool) (mask : Vec d → Prop) [DecidablePred mask]
    (keep : ℤ → Prop) [DecidablePred keep] (l : Vec d) (y : ℤ) : ℝ :=
  if mask l ∧ keep y then (if e then ν y else 1) *
    (∏ i, f X (y - (W X : ℤ) * A l i)) * (∏ i, f X (y - (W X : ℤ) * B l i))
  else 0

theorem nice_negate {l : Vec d} (hn : nice A B l) : nice (-A) (-B) l := by
  unfold nice at *
  have he : Sum.elim (fun _ : Unit => (0 : ℤ)) (Sum.elim ((-A) l) ((-B) l)) =
      Neg.neg ∘ Sum.elim (fun _ : Unit => (0 : ℤ)) (Sum.elim (A l) (B l)) := by
    funext x
    rcases x with x | (x | x) <;> simp
  rw [he]
  exact neg_injective.comp hn

theorem Z_pos (hs : Sample X C q a b N₀ E) (hH : 100 * H X ≤ X) : 0 < Z X := by
  have hq := hs.prime.pos
  have hw : 0 < W X := primorial_pos _
  have hx := (show 0 < 100 * H X from Nat.mul_pos (by decide)
    (lt_of_lt_of_le (by positivity) hs.upper)).trans_le hH
  unfold Z
  positivity

private theorem shifted_dom (hs : Sample X C q a b N₀ E) (hH : 100 * H X ≤ X)
    (hν : Sieve X ν) {y : ℤ} (hy : (X : ℤ) ≤ 4*y ∧ 10*y ≤ 19*(X : ℤ))
    {u : ℤ} (hu : |u| ≤ 10*(q : ℤ)) :
    0 ≤ f X (y - (W X : ℤ)*u) ∧ f X (y - (W X : ℤ)*u) ≤ ν (y - (W X : ℤ)*u) := by
  have hw : |(W X : ℤ) * u| ≤ 10 * q * (W X : ℤ) := by
    rw [abs_mul, Int.abs_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  have hp : 20 * (q : ℤ) * W X ≤ H X := by exact_mod_cast hs.upper
  have hH' : 100 * (H X : ℤ) ≤ X := by exact_mod_cast hH
  obtain ⟨hn, hh⟩ := abs_le.mp hw
  obtain ⟨hl, hr⟩ := hy
  have hx := hν.2 (y - (W X : ℤ)*u) (by linarith) (by linarith)
  exact ⟨hx.1, hx.2.1⟩

private theorem prod_dom (hs : Sample X C q a b N₀ E) (hH : 100 * H X ≤ X)
    (hν : Sieve X ν) {y : ℤ} (hy : (X : ℤ) ≤ 4*y ∧ 10*y ≤ 19*(X : ℤ))
    {u : Fin r → ℤ} (hu : ∀ i, |u i| ≤ 10*(q : ℤ)) :
    0 ≤ (∏ i, f X (y - (W X : ℤ) * u i)) ∧
      (∏ i, f X (y - (W X : ℤ) * u i)) ≤ ∏ i, ν (y - (W X : ℤ) * u i) := by
  have h i := shifted_dom hs hH hν hy (hu i)
  exact ⟨prod_nonneg (fun i _ => (h i).1),
    prod_le_prod₀ (fun i _ => (h i).1) (fun i _ => (h i).2)⟩

theorem partner_bound {J Y : Finset ℤ} {E' : Finset ℤ} {ε : ℝ}
    (hs : Sample X C q a b N₀ E) (hH : 100 * H X ≤ X)
    (hν : Sieve X ν) (he : Reflected q X A B ν E' J Y ε)
    (hy : ∀ y ∈ Y, (X : ℤ) ≤ 4*y ∧ 10*y ≤ 19*(X : ℤ))
    (hA : ∀ l ∈ box d q, ∀ i, |A l i| ≤ 10 * (q : ℤ))
    (hB : ∀ l ∈ box d q, ∀ i, |B l i| ≤ 10 * (q : ℤ))
    (e : Bool) (mask : Vec d → Prop) [DecidablePred mask]
    (hn : ∀ l ∈ box d q, mask l → nice A B l)
    (keep : ℤ → Prop) [DecidablePred keep] :
    |(𝔼 l ∈ box d q, 𝔼 N ∈ E',
      (∑ x ∈ J, target A B (W X) ν (f X) l x *
        partner X A B ν e mask keep l (N-x)) / Z X)| ≤ ε := by
  apply he e
  · intro l hl y _ h
    apply hn l hl
    by_contra hm
    exact h (by simp [partner, hm])
  intro l hl y hY
  obtain ⟨ha, ha'⟩ := prod_dom hs hH hν (hy y hY) (hA l hl)
  obtain ⟨hb, hb'⟩ := prod_dom hs hH hν (hy y hY) (hB l hl)
  have hc : 0 ≤ (if e then ν y else 1) := by
    split
    · have hz := shifted_dom hs hH hν (hy y hY) (u := 0) (by simp)
      simpa only [mul_zero, sub_zero] using hz.1.trans hz.2
    · exact zero_le_one
  unfold partner
  split
  · exact ⟨mul_nonneg (mul_nonneg hc ha) hb, mul_le_mul
      (mul_le_mul_of_nonneg_left ha' hc) hb' hb (mul_nonneg hc (ha.trans ha'))⟩
  · exact ⟨le_rfl, mul_nonneg (mul_nonneg hc (ha.trans ha')) (hb.trans hb')⟩

end ShortAP.RefJoin
