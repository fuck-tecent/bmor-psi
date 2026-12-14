import Mathlib
open Finset
namespace BdhMarkovCount
lemma finite_markov {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (t : ℝ) (ht : 0 ≤ t) :
    ((s.filter (fun a => t ≤ |f a|)).card:ℝ)*t^2 ≤ ∑ a ∈ s, (f a)^2 := by
  classical
  calc
    _ = ∑ a ∈ s.filter (fun a => t ≤ |f a|), t^2 := by simp
    _ ≤ ∑ a ∈ s.filter (fun a => t ≤ |f a|), (f a)^2 := by
      apply sum_le_sum
      intro a ha
      have h := pow_le_pow_left₀ ht (mem_filter.mp ha).2 2
      simpa only [sq_abs] using h
    _ ≤ ∑ a ∈ s, (f a)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => sq_nonneg _)
end BdhMarkovCount

theorem Conjectures.Goldbach.ExploreBdhVarianceMarkovBadModulusCount : (letI := Classical.propDecidable;
∀ (X Q_max : ℕ) (C η : ℝ) (E : ℕ → ℕ → ℝ),
  16 ≤ X → 1 ≤ Q_max → 0 ≤ C → 0 < η →
  (∑ q ∈ Finset.Icc 1 Q_max,
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), (E q a) ^ 2) ≤
    C * (X : ℝ) * (Q_max : ℝ) * Real.log (X : ℝ) →
  (∑ q ∈ Finset.Icc 1 Q_max,
    (((Finset.Icc 1 q).filter (fun a : ℕ =>
      Nat.Coprime a q ∧ η * (X : ℝ) / (Q_max : ℝ) ≤ |E q a|)).card : ℝ)) ≤
    (C / (η ^ 2)) * (((Q_max : ℝ) ^ 3) * Real.log (X : ℝ) / (X : ℝ))) := by
  classical
  intro X Q C eta E hX hQ hC heta hvar
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hq : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  let t : ℝ := eta*(X:ℝ)/(Q:ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hsingle (q : ℕ) :
      (((Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q ∧ t ≤ |E q a|)).card:ℝ)*t^2 ≤
      ∑ a ∈ (Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), (E q a)^2 := by
    simpa only [Finset.filter_filter] using
      BdhMarkovCount.finite_markov ((Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q)) (E q) t ht.le
  have hsum :
      (∑ q ∈ Icc 1 Q, (((Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q ∧ t ≤ |E q a|)).card:ℝ))*t^2 ≤
      C*(X:ℝ)*(Q:ℝ)*Real.log (X:ℝ) := by
    rw [Finset.sum_mul]
    apply (sum_le_sum (fun q _ => hsingle q)).trans
    convert hvar using 1 <;> congr 1
    funext q
    congr 1
    ext a
    simp
  have hb := (le_div_iff₀ (sq_pos_of_pos ht)).mpr hsum
  calc
    _ ≤ (C*(X:ℝ)*(Q:ℝ)*Real.log (X:ℝ))/t^2 := by
      convert hb using 1 <;> congr 1
      funext q
      congr 1
      congr 1
      ext a
      simp [t]
    _ = _ := by
      dsimp only [t]
      field_simp [hx.ne', hq.ne', heta.ne']
      <;> ring

