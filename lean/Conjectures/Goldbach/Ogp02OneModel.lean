import Mathlib
import Conjectures.Goldbach.Ogp02OneModel.Descent
import Conjectures.Goldbach.Ogp02OneModel.Model

noncomputable section
namespace SingleApprox
open Finset OGPWindow Conjectures.Goldbach.Ogp07.L4

lemma decay {K : ℝ} (hk : 1 ≤ K) (s : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (X : ℕ) (f : ℕ → ℂ), 16 ≤ X → 2 ≤ s →
      Pair (fun n => f n / 2) → AP X f K →
      U s X f ≤ 2 * Real.exp 1 * Real.exp (-c * Real.log (Real.log X)) := by
  obtain ⟨D,hd,hdet⟩ := detect (max 2 s) (le_max_left _ _)
  let T := 1000000 * (Real.log K + D)
  have hlk := Real.log_nonneg hk
  have ht : 0 < T := by unfold T; positivity
  refine ⟨T⁻¹, inv_pos.mpr ht, ?_⟩
  intro X f hx hs hf hap
  rw [max_eq_right hs] at hdet
  let a := fun n => f n / 2
  rw [scale_U, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases eq_or_lt_of_le (U_nonneg s X a) with hz|hu
  · exact hz.symm.le.trans (Real.exp_pos _).le
  have hh := height_one hu (U_le_one (by omega : 1 ≤ X) hf)
  have hxR : (16:ℝ) ≤ X := by exact_mod_cast hx
  have hxp : (0:ℝ) < X := by linarith
  have hp : 0 < K := by linarith
  have hy : 0 < calY X := by linarith [(y_bounds hx).1]
  have hll : Real.log (Real.log X) ≤ T * height (U s X a) := by
    have hh0 : 0 ≤ height (U s X a) := by linarith
    have hi := hdet X a hx hf _ hu le_rfl
    rw [Real.rpow_one] at hi
    unfold T
    rcases hi with hlow|hbig
    · exact hlow.trans (mul_le_mul_of_nonneg_right (by linarith) hh0)
    obtain ⟨u,d,k,hu',hd',hk',hend,hsum⟩ := hbig
    have hle := hap u d k hu' hd' hk' hend
    have he : (X:ℝ)/Real.exp (D * height (U s X a)) ≤ K*X/calY X := by
      apply hsum.trans
      unfold a
      rw [← sum_div, norm_div, Complex.norm_ofNat]
      exact (div_le_self (norm_nonneg _) (by norm_num)).trans hle
    have hbound : calY X ≤ K * Real.exp (D * height (U s X a)) := by
      apply le_of_mul_le_mul_left _ hxp
      rw [← mul_assoc, mul_comm (X:ℝ) K]
      exact (div_le_div_iff₀ (Real.exp_pos _) hy).mp he
    have hlog := Real.log_le_log hy hbound
    rw [calY, Real.log_rpow (by linarith [log_one hxR] : 0 < Real.log X),
      Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    linarith only [hlog, le_mul_of_one_le_right hlk hh]
  have hfin := (inv_mul_le_iff₀ ht).mpr hll
  rw [← Real.log_le_iff_le_exp hu]
  unfold height at hfin
  linarith

end SingleApprox

open SingleApprox

theorem Conjectures.Goldbach.Ogp02OneModel : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    let U := fun (s X : ℕ) (f : ℕ → ℂ) =>
      let I := Finset.Icc (1 : ℤ) (X : ℤ)
      let J := Finset.Icc (-(X : ℤ)) (X : ℤ)
      let V := (Finset.univ : Finset (Fin s)).powerset
      let F := fun (x : ℤ × (Fin s → ℤ)) (S : Finset (Fin s)) => x.1 + ∑ i ∈ S, x.2 i
      let Q := (I ×ˢ (Fintype.piFinset (fun _ : Fin s => J))).filter (fun x => ∀ S ∈ V, F x S ∈ I)
      (‖∑ x ∈ Q, ∏ S ∈ V, (if Even S.card then f (F x S).toNat else star (f (F x S).toNat))‖ / Q.card) ^ (1/(2:ℝ)^s : ℝ)
    let model := fun (X : ℕ) (f g : ℕ → ℂ) =>
      let Y := Real.log X ^ (1/1000000 : ℝ)
      (∀ n : ℕ, g n = 0) ∨ ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 2*Y ∧ ∃ (χ : DirichletCharacter ℂ q) (c : ℂ) (t : ℝ),
        ‖c‖ ≤ 1 ∧ |t| ≤ 2*Y^10 ∧ ∀ d k : ℕ, 0 < d → 0 < k →
        (∀ p ∈ d.primeFactors, (p : ℝ) ≤ 4*Y) → (∀ p ∈ k.primeFactors, 4*Y < (p : ℝ)) →
        g (d*k) = f d * c * χ k * Complex.exp (Complex.I * t * Real.log k)
    ∃ K : ℝ, 0 < K ∧ ∃ E C c : ℕ → ℝ, (∀ s, 1 ≤ E s ∧ 0 < C s ∧ 0 < c s) ∧
    ∀ (X : ℕ) (f : ℕ → ℂ), 16 ≤ X → B f → f 1 = 1 →
    ∃ g : ℕ → ℂ, model X f g ∧
    (∀ u d k : ℕ, 1 ≤ u → 0 < d → 0 < k → u+(k-1)*d ≤ X →
     ‖∑ i ∈ Finset.range k, (f (u+i*d) - g (u+i*d))‖ ≤ K*X/Real.log X^(1/1000000 : ℝ)) ∧
    ∀ s : ℕ, 2 ≤ s → U s X (fun n => f n - g n) ≤ C s * Real.exp (-c s*(Real.log (Real.log X))^(1/E s))) := by
  intro _ _ _
  obtain ⟨K,hk,hm⟩ := uniform_model
  choose c hc hd using decay hk
  refine ⟨K,by linarith,fun _ => 1,fun _ => 2 * Real.exp 1,c,
    fun s => ⟨le_rfl, by positivity, hc s⟩, ?_⟩
  intro X f hx hf h1
  obtain ⟨g,hg,hap,hpair⟩ := hm X f hx hf h1
  refine ⟨g,hg,hap,?_⟩
  intro s hs
  simp only [div_one, Real.rpow_one]
  exact hd s X (fun n => f n - g n) hx hs hpair hap
