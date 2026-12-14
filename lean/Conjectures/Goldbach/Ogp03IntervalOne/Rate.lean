import Mathlib
import Conjectures.Goldbach.Ogp03IntervalOne.Windows
import Conjectures.Goldbach.Anon03Single.AsAtypical

open Finset Filter Topology ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace Ogp

open ASingle

def requireAt (both : Bool) (P Q : Prop) : Prop := if both then P ∧ Q else P ∨ Q

lemma requireAt.swap {both : Bool} {P Q : Prop} (h : requireAt both P Q) :
    requireAt both Q P := by
  cases both <;> simp only [requireAt,Bool.false_eq_true,↓reduceIte] at * <;> tauto

lemma requireAt.map {both : Bool} {P Q R S : Prop} (h : requireAt both P Q)
    (p : P → R) (q : Q → S) : requireAt both R S := by
  cases both <;> simp only [requireAt,Bool.false_eq_true,↓reduceIte] at * <;> tauto

def Rate (both : Bool) (r : ℝ) : Prop :=
  ∀ {ε B D : ℝ}, 0 < ε → ε < 1/2 → 0 < B → 0 < D →
  ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ)
  ∀ a T q b h : ℕ, 1 ≤ a → a+T+h ≤ H → (H:ℝ)/L^D ≤ T →
    1 ≤ h → h ∣ H → (h:ℝ) ≤ L^B → 1 ≤ q → (q:ℝ) ≤ L^B →
    ∀ (f g : ℕ → ℂ), Bdd f → Bdd g →
    requireAt both (Matches (bigZ ε H) f) (Matches (bigZ ε H) g) →
    ‖∑ n ∈ (Ico a (a+T)).filter (fun n => n % q = b % q), f n * g (n+h)‖ ≤
      5 * ((T:ℝ)/q*L^(-r+ε))

lemma pay {H L D B T q r ε : ℝ}
    (hL : 1 ≤ L) (hH : 0 ≤ H) (ht : H / L^D ≤ T)
    (hq : 0 < q) (hQ : q ≤ L^B) (hr : r ≤ 1) (he : 0 < ε) :
    H / L^(D+B+1) ≤ T/q * L^(-r+ε) := by
  have hl := zero_lt_one.trans_le hL
  calc
    _ = H / L^D / L^B * L^(-(1:ℝ)) := by
      rw [Real.rpow_add hl, Real.rpow_add hl, Real.rpow_neg hl.le,div_div,← div_eq_mul_inv,div_div]
    _ ≤ T / q * L^(-r+ε) := by
      have htt : 0 ≤ T := (div_nonneg hH (by positivity)).trans ht
      exact mul_le_mul ((div_le_div_of_nonneg_right ht (by positivity)).trans
        (div_le_div_of_nonneg_left htt hq hQ))
        (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by positivity) (by positivity)

lemma trivial_prod (S : Finset ℕ) {f g : ℕ → ℂ} (hf : Bdd f) (hg : Bdd g) (h : ℕ) :
    ‖∑ n ∈ S, f n * g (n+h)‖ ≤ (S.card:ℝ) := by
  calc
    _ ≤ ∑ n ∈ S, ‖f n * g (n+h)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ S, (1:ℝ) := by
      refine sum_le_sum fun n _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (by positivity) (hf.bd _)).trans (hg.bd _)
    _ = _ := by simp

lemma shift_card (P : ℕ → Prop) [DecidablePred P] (a T q b h : ℕ) :
    ((Ico a (a+T)).filter fun n => n % q = b % q ∧ P (n+h)).card ≤
      ((Ico (a+h) (a+h+T)).filter fun n => n % q = (b+h) % q ∧ P n).card := by
  refine card_le_card_of_injOn (fun n => n+h) ?_ ?_
  · intro n hn
    obtain ⟨hn,hb,hp⟩ := mem_filter.mp (Finset.mem_coe.mp hn)
    have hn' := mem_Ico.mp hn
    exact Finset.mem_coe.mpr (mem_filter.mpr
      ⟨mem_Ico.mpr ⟨by dsimp; omega,by dsimp; omega⟩,(show n ≡ b [MOD q] from hb).add_right h,hp⟩)
  · exact fun _ _ _ _ he => Nat.add_right_cancel he

theorem rate_one : Rate false (1/2) := by
  intro ε B D he he' hB hD
  have he1 : ε < 1 := by linarith
  obtain ⟨k,k',_,_,hp⟩ := progress he he1 hB (show 0 < D+B+1 by positivity)
  filter_upwards [hp,ASingle.atypical he he1 hB hD k,ASingle.atypical he he1 hB hD k',
    shift_below he he1 hB, log_up.eventually_ge_atTop 1]
    with H hp hb hb' hz hl L a T q b h ha hend ht hh hd hh' hq hq' f g hf hg hm
  let E := (T:ℝ) / q * L^(-(1/2:ℝ)+ε)
  have hl' : 1 ≤ L := hl
  have hl0 := zero_le_one.trans hl'
  have e0 : 0 ≤ E := by unfold E; positivity
  have heq : (H:ℝ) / L^(D+B+1) ≤ E :=
    pay hl' (by positivity) ht (Nat.cast_pos.mpr hq) hq' (by norm_num) he
  have he' : (T:ℝ) / q * L^(-(1/2:ℝ)+ε/2) ≤ E :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl' (by linarith)) (by positivity)
  have hhz := (hz h hh hd hh').1
  have hw := hp a T q b h ha hend hh hd hh' hq hq'
  let S := (Ico a (a+T)).filter (fun n => n % q = b % q)
  change ‖∑ n ∈ S, f n * g (n+h)‖ ≤ 5*E
  change Matches _ f ∨ Matches _ g at hm
  rcases hm with hm|hm
  · let P := fun n => Typical ε H k' (n+h)
    have hm₁ : ‖∑ n ∈ S.filter P, f n * g (n+h)‖ ≤ 2*E :=
      (hw f g (factors hf hm hhz) hg).2.trans (mul_le_mul_of_nonneg_left heq (by norm_num))
    have hm₂ : ‖∑ n ∈ S.filter (fun n => ¬ P n), f n * g (n+h)‖ ≤ E := by
      refine (trivial_prod _ hf hg h).trans ?_
      unfold S
      rw [filter_filter]
      exact (Nat.cast_le.mpr (shift_card (fun n => ¬ Typical ε H k' n) a T q b h)).trans
        ((hb' (a+h) T q (b+h) hq hq' ht (by omega)).trans he')
    rw [← sum_filter_add_sum_filter_not _ P]
    exact (norm_add_le _ _).trans (by linarith)
  · let P := Typical ε H k
    have hm₁ : ‖∑ n ∈ S.filter P, f n * g (n+h)‖ ≤ 2*E :=
      (hw g f (factors hg hm hhz) hf).1.trans (mul_le_mul_of_nonneg_left heq (by norm_num))
    have hm₂ : ‖∑ n ∈ S.filter (fun n => ¬ P n), f n * g (n+h)‖ ≤ E := by
      refine (trivial_prod _ hf hg h).trans ?_
      unfold S
      rw [filter_filter]
      exact (hb a T q b hq hq' ht (by omega)).trans he'
    rw [← sum_filter_add_sum_filter_not _ P]
    exact (norm_add_le _ _).trans (by linarith)

end Ogp
end
