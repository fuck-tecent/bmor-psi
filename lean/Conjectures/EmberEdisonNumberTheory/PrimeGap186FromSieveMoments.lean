import Conjectures.EmberEdisonNumberTheory.SieveMomentExpansion
import Conjectures.EmberEdisonNumberTheory.WeightedPrimeGap186

/-
SPDX-License-Identifier: Apache-2.0
Uses the archived Maynard second-moment expansion and weighted detection for the OpenAI 40-tuple.
-/

theorem Conjectures.EmberEdisonNumberTheory.PrimeGap186FromSieveMoments :
    (let H : Finset ℕ :=
      {0, 2, 6, 12, 20, 26, 30, 32, 36, 42, 48, 50, 56, 60, 68, 72, 78, 86, 90, 92,
    98, 102, 110, 116, 120, 126, 132, 138, 140, 146, 152, 156, 158, 162,
    168, 170, 176, 180, 182, 186};
    ∀ (h : Fin 40 → ℕ), Function.Injective h → Finset.univ.image h = H →
      (∀ N : ℕ, ∃ (T : Finset ℕ) (D : Finset (Fin 40 → ℕ))
          (lam : (Fin 40 → ℕ) → ℝ) (u : ℕ → ℝ),
        (∀ n ∈ T, N ≤ n ∧ 0 ≤ u n) ∧
        let A : ℕ → ℝ := fun n =>
          (D.filter (fun d => ∀ i : Fin 40, d i ∣ n + h i)).sum lam
        let R : Fin 40 → ℝ := fun j =>
          D.sum (fun d => D.sum (fun e => lam d * lam e *
            T.sum (fun n => if (n + h j).Prime ∧
              (∀ i : Fin 40, Nat.lcm (d i) (e i) ∣ n + h i)
              then u n else 0)))
        T.sum (fun n => u n * (A n) ^ 2) < Finset.univ.sum R) →
      ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q - p ≤ 186 ∧
        ∀ r : ℕ, p < r → r < q → ¬ r.Prime) := by
  intro H h hinj hH hpositive
  apply Conjectures.EmberEdisonNumberTheory.WeightedPrimeGap186
  intro N
  obtain ⟨T, D, lam, u, hu, hmoment⟩ := hpositive N
  let W : ℕ → ℝ := fun n =>
    u n * ((D.filter (fun d => ∀ i : Fin 40, d i ∣ n + h i)).sum lam) ^ 2
  let R : Fin 40 → ℝ := fun j =>
    D.sum (fun d => D.sum (fun e => lam d * lam e *
      T.sum (fun n => if (n + h j).Prime ∧
        (∀ i : Fin 40, Nat.lcm (d i) (e i) ∣ n + h i)
        then u n else 0)))
  change T.sum W < Finset.univ.sum R at hmoment
  have hexp (j : Fin 40) :
      T.sum (fun n => if (n + h j).Prime then W n else 0) = R j :=
    Conjectures.EmberEdisonNumberTheory.SieveMomentExpansion 40 T h j u D lam
  have hcount (n : ℕ) :
      ((Finset.univ : Finset (Fin 40)).sum
        (fun j => if (n + h j).Prime then W n else 0)) =
        ((H.filter (fun a => (n + a).Prime)).card : ℝ) * W n := by
    have hcard : (H.filter (fun a => (n + a).Prime)).card =
        ((Finset.univ : Finset (Fin 40)).filter (fun j => (n + h j).Prime)).card := by
      rw [← hH, Finset.filter_image, Finset.card_image_of_injective _ hinj]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
  have hsum : Finset.univ.sum R =
      T.sum (fun n => ((H.filter (fun a => (n + a).Prime)).card : ℝ) * W n) := by
    calc
      Finset.univ.sum R =
          Finset.univ.sum (fun j : Fin 40 => T.sum (fun n => if (n + h j).Prime then W n else 0)) :=
        Finset.sum_congr rfl (fun j _ => (hexp j).symm)
      _ = T.sum (fun n => Finset.univ.sum (fun j : Fin 40 =>
            if (n + h j).Prime then W n else 0)) :=
        Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun n _ => hcount n)
  refine ⟨T, W, (fun n hn => ⟨(hu n hn).1, mul_nonneg (hu n hn).2 (sq_nonneg _)⟩), ?_⟩
  change 0 < T.sum (fun n => (((H.filter (fun a => (n + a).Prime)).card : ℝ) - 1) * W n)
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [← hsum]
  exact sub_pos.mpr hmoment
