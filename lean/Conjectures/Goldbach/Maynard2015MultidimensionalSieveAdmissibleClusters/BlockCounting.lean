import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace MaynardClusters
lemma admissible_of_subset {K : ℕ} (H : Finset ℕ)
    (hadm : ∀ p : ℕ, p.Prime → (H.image (fun h => h % p)).card < p)
    (h : Fin K → ℕ) (hH : ∀ i, h i ∈ H) :
    ∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i, ¬p ∣ r + h i := by
  classical
  intro p hp
  obtain ⟨a, ha, hna⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (H.image (fun h => h % p)).card < (Finset.range p).card by simpa using hadm p hp)
  have hap : a < p := Finset.mem_range.mp ha
  refine ⟨p-a, ?_⟩
  intro i hi
  have hz : (p-a+h i) % p = 0 := Nat.mod_eq_zero_of_dvd hi
  have haeq : p-a+h i+a = p+h i := by omega
  have hsum : Nat.ModEq p (p-a+h i+a) (0+a) :=
    Nat.ModEq.add_right a hz
  rw [haeq] at hsum
  have heq : h i % p = a := by
    simpa only [Nat.ModEq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hap] using hsum
  apply hna
  exact Finset.mem_image.mpr ⟨h i, hH i, heq⟩

lemma factorial_admissible (k : ℕ) (_hk : 1 ≤ k) :
    let H := (Finset.range k).image (fun n => n * k.factorial)
    H.card = k ∧ ∀ p : ℕ, p.Prime → (H.image (fun h => h % p)).card < p := by
  classical
  dsimp
  constructor
  · rw [Finset.card_image_of_injective]
    · exact Finset.card_range k
    · intro a b hab
      exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) hab
  · intro p hp
    by_cases hpk : p ≤ k
    · have hs : (((Finset.range k).image (fun n => n * k.factorial)).image (fun h => h % p)) ⊆ {0} := by
        intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        have hd : p ∣ n * k.factorial := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hpk) n
        simpa using Nat.mod_eq_zero_of_dvd hd
      exact lt_of_le_of_lt (by simpa using Finset.card_le_card hs) hp.one_lt
    · calc
        _ ≤ ((Finset.range k).image (fun n => n * k.factorial)).card := Finset.card_image_le
        _ ≤ (Finset.range k).card := Finset.card_image_le
        _ < p := by simpa using (lt_of_not_ge hpk)
end MaynardClusters

namespace MaynardClusters

lemma hit_count_le (R : ℕ) (k : Fin R → ℕ) (H : Finset ℕ)
    (h : (Σ r : Fin R, Fin (k r)) → ℕ)
    (hinj : Function.Injective h) (hmem : ∀ s, h s ∈ H) (n : ℕ) :
    (Finset.univ.filter (fun r : Fin R => ∃ j : Fin (k r), (n + h ⟨r,j⟩).Prime)).card ≤
      (H.filter (fun t => (n+t).Prime)).card := by
  classical
  let S := Finset.univ.filter (fun r : Fin R => ∃ j : Fin (k r), (n + h ⟨r,j⟩).Prime)
  let P := H.filter (fun t => (n+t).Prime)
  have hex (r : ↥S) : ∃ j : Fin (k r.val), (n + h ⟨r.val,j⟩).Prime :=
    (Finset.mem_filter.mp r.property).2
  let f : ↥S → ↥P := fun r =>
    ⟨h ⟨r.val, Classical.choose (hex r)⟩,
      Finset.mem_filter.mpr ⟨hmem _, Classical.choose_spec (hex r)⟩⟩
  apply Finset.card_le_card_of_injective (f := f)
  intro r s hrs
  have heq : h ⟨r.val, Classical.choose (hex r)⟩ =
      h ⟨s.val, Classical.choose (hex s)⟩ := congrArg Subtype.val hrs
  have hi := hinj heq
  exact Subtype.ext (congrArg Sigma.fst hi)

end MaynardClusters

open Finset BigOperators
namespace MaynardClusters

open Classical in
theorem exists_many_hits (R m : ℕ) (A : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (ht : ∑ n ∈ A, w n = 1)
    (P : Fin R → ℕ → Prop) (δ : ℝ)
    (hlower : ∀ r, δ ≤ ∑ n ∈ A.filter (P r), w n)
    (hgap : (m : ℝ) < (R : ℝ) * δ) :
    ∃ n ∈ A, m + 1 ≤ ((Finset.univ : Finset (Fin R)).filter (fun r => P r n)).card := by
  classical
  by_contra h
  push Not at h
  have hcard : ∀ n ∈ A,
      (((Finset.univ : Finset (Fin R)).filter (fun r => P r n)).card : ℝ) ≤ m := by
    intro n hn
    exact_mod_cast (Nat.le_of_lt_succ (h n hn))
  have hsum : (R : ℝ) * δ ≤
      ∑ r : Fin R, ∑ n ∈ A.filter (P r), w n := by
    calc (R : ℝ) * δ = ∑ r : Fin R, δ := by simp
      _ ≤ _ := Finset.sum_le_sum (fun r _ => hlower r)
  have hswap : (∑ r : Fin R, ∑ n ∈ A.filter (P r), w n) =
      ∑ n ∈ A, (((Finset.univ : Finset (Fin R)).filter (fun r => P r n)).card : ℝ) * w n := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    rw [← Finset.sum_filter]
    simp
  rw [hswap] at hsum
  have hu : (∑ n ∈ A,
      (((Finset.univ : Finset (Fin R)).filter (fun r => P r n)).card : ℝ) * w n) ≤ m := by
    calc _ ≤ ∑ n ∈ A, (m : ℝ) * w n :=
        Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_right (hcard n hn) (hw n))
      _ = m := by rw [← Finset.mul_sum, ht, mul_one]
  linarith
end MaynardClusters

open Finset BigOperators

namespace MaynardClusters

open Classical in
theorem of_block_measure (k : ℕ → ℕ)
    (hmeasure : ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℕ, 1 ≤ R →
      ∀ h : (Σ r : Fin R, Fin (k r.val)) → ℕ,
        Function.Injective h →
        (∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ i : Fin (Fintype.card (Σ r : Fin R, Fin (k r.val))),
          ¬ p ∣ z + (h ∘ (Fintype.equivFin _).symm) i) →
        ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧ ∃ w : ℕ → ℝ,
          (∀ n, 0 ≤ w n) ∧ (∑ n ∈ Finset.Icc X (2*X), w n) = 1 ∧
          ∀ r : Fin R, δ ≤ ∑ n ∈ (Finset.Icc X (2*X)).filter
            (fun n => ∃ j : Fin (k r.val), (n + h ⟨r,j⟩).Prime), w n) :
    (letI := Classical.propDecidable;
∀ m : ℕ, 1 ≤ m →
  ∃ k₀ : ℕ, m + 1 ≤ k₀ ∧
    ∀ H : Finset ℕ,
      k₀ ≤ H.card →
      (∀ p : ℕ, p.Prime → ((H.image (fun h : ℕ => h % p)).card < p)) →
      ∀ N₀ : ℕ,
        ∃ n : ℕ, N₀ ≤ n ∧
          m + 1 ≤ ((H.filter (fun h : ℕ => (n + h).Prime)).card)) := by
  classical
  obtain ⟨δ, hδ, hblocks⟩ := hmeasure
  intro m hm
  obtain ⟨R, hR⟩ := exists_nat_gt ((m : ℝ) / δ)
  have hgap : (m : ℝ) < (R : ℝ) * δ := (div_lt_iff₀ hδ).mp hR
  have hRpos : 1 ≤ R := by
    by_contra! h
    have hz : R = 0 := by omega
    simp [hz] at hgap
    exact (not_lt_of_ge (Nat.cast_nonneg m)) hgap
  let I := Σ r : Fin R, Fin (k r.val)
  refine ⟨max (m+1) (Fintype.card I), le_max_left _ _, ?_⟩
  intro H hsize hadm B
  have hc : Fintype.card I ≤ H.card := (le_max_right _ _).trans hsize
  obtain ⟨emb, hem⟩ := Function.Embedding.exists_of_card_le_finset hc
  have hmem (s : I) : emb s ∈ H := hem ⟨s, rfl⟩
  have ha := admissible_of_subset H (by
    convert hadm using 0; congr!) (emb ∘ (Fintype.equivFin I).symm)
    (fun i => hmem _)
  obtain ⟨X, hBX, w, hw, ht, hδr⟩ := hblocks R hRpos emb emb.injective ha B
  let P (r : Fin R) (n : ℕ) := ∃ j : Fin (k r.val), (n + emb ⟨r,j⟩).Prime
  obtain ⟨n, hn, hmany⟩ := exists_many_hits R m (Finset.Icc X (2*X)) w hw ht P δ (by
    dsimp [P]
    convert hδr using 0; congr!) hgap
  refine ⟨n, hBX.trans (Finset.mem_Icc.mp hn).1, hmany.trans ?_⟩
  dsimp [P]
  convert hit_count_le R (fun r => k r.val) H emb emb.injective hmem n using 0; congr!

end MaynardClusters
