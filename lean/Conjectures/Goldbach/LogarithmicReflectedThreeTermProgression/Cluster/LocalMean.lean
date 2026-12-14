import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Poly

/- Derived from FixedDiameterClusterPowerExceptions.LocalMean in the same project. -/

/-!
Complete means of products of local Ramanujan factors. At least two
occupied slots permit dropping all but a chosen pair in absolute value.
Their two exceptional residues coincide only at a divisor of V. The
argument works for any number of slots.
-/

namespace FixedCluster.Corr

open Finset

noncomputable section

def localBound (V p : ℕ) : ℝ :=
  3 * (1 / ((p : ℝ) - 1))^2 + (if p ∣ V then 1 / ((p : ℝ) - 1) else 0)

theorem localBound_nonneg (V : ℕ) {p : ℕ} (hp : 2 ≤ p) : 0 ≤ localBound V p := by
  have h : 0 < (p : ℝ) - 1 := by
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  unfold localBound
  split <;> positivity

private theorem one_root_sum {p r : ℕ} (hp : 2 ≤ p) (hr : r < p) :
    (∑ n ∈ range p, if n = r then (-1 : ℝ) else 1 / ((p : ℝ) - 1)) = 0 := by
  let a := 1 / ((p : ℝ) - 1)
  have he : (∑ n ∈ range p, if n = r then (-1 : ℝ) else a) =
      ∑ n ∈ range p, (a - (if n = r then (1 + a) else 0)) := by
    refine sum_congr rfl fun n _ => ?_
    split <;> ring
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  rw [he, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite_eq',
    ite_eq_left (mem_range.mpr hr)]
  dsimp [a]
  field_simp
  ring

theorem local_mean {ι : Type} {p V : ℕ} (hp : 2 ≤ p) {S : Finset ι} (hS : S.Nonempty)
    (h : ι → ℕ) (hh : ∀ i ∈ S, h i < p)
    (hV : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → h i = h j → p ∣ V)
    (f : ι → ℕ → ℝ) (hf : ∀ i ∈ S, ∀ n < p, f i n =
      if n = h i then -1 else 1 / ((p : ℝ) - 1)) :
    |∑ n ∈ range p, ∏ i ∈ S, f i n| ≤ (p : ℝ) * localBound V p := by
  classical
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  let a := 1 / ((p : ℝ) - 1)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := (div_le_iff₀ hp1).mpr (by linarith)
  by_cases hcard : S.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hcard
    have he : (∑ n ∈ range p, ∏ j ∈ ({i} : Finset ι), f j n) = 0 := by
      refine Eq.trans ?_ (one_root_sum hp (hh i (mem_singleton_self _)))
      exact sum_congr rfl fun n hn => by
        rw [prod_singleton, hf i (mem_singleton_self _) n (mem_range.mp hn)]
    rw [he, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (localBound_nonneg V hp)
  have h2 : 1 < S.card := by have := card_pos.mpr hS; omega
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp h2
  have hfi (k : ι) (hk : k ∈ S) (n : ℕ) (hn : n ∈ range p) : |f k n| ≤ 1 := by
    rw [hf k hk n (mem_range.mp hn)]
    change |if n = h k then (-1 : ℝ) else a| ≤ 1
    split
    · norm_num
    · rwa [abs_of_nonneg ha]
  have hsub : ({i,j} : Finset ι) ⊆ S := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hpair (n : ℕ) (hn : n ∈ range p) :
      |∏ k ∈ S, f k n| ≤
        a^2 + (if n = h i then a else 0) + (if n = h j then a else 0) +
        (if n = h i then (if p ∣ V then (1 : ℝ) else 0) else 0) := by
    rw [← Finset.prod_sdiff hsub, abs_mul, Finset.prod_pair hij, abs_mul]
    refine le_trans (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_) ?_
    · rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun k hk => hfi k (mem_sdiff.mp hk).1 n hn)
    rw [hf i hi n (mem_range.mp hn), hf j hj n (mem_range.mp hn)]
    change |if n = h i then -1 else a| * |if n = h j then -1 else a| ≤ _
    by_cases hi' : n = h i <;> by_cases hj' : n = h j
    · have hd := hV i hi j hj hij (hi'.symm.trans hj')
      simp only [ite_eq_left hi', ite_eq_left hj', ite_eq_left hd, abs_neg, abs_one]
      nlinarith [sq_nonneg a]
    · simp only [ite_eq_left hi', ite_eq_right hj', abs_neg, abs_one, abs_of_nonneg ha]
      split <;> nlinarith [sq_nonneg a]
    · simp only [ite_eq_right hi', ite_eq_left hj', abs_neg, abs_one, abs_of_nonneg ha]
      nlinarith [sq_nonneg a]
    · simp only [ite_eq_right hi', ite_eq_right hj', abs_of_nonneg ha]
      nlinarith [sq_nonneg a]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ((Finset.sum_le_sum hpair).trans ?_)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite_eq',
    ite_eq_left (mem_range.mpr (hh i hi)), ite_eq_left (mem_range.mpr (hh j hj))]
  have ha2 : 1 ≤ (p : ℝ) * a := by
    dsimp [a]
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hp1).mpr (by linarith)
  have h3 := mul_le_mul_of_nonneg_right ha2 ha
  unfold localBound
  change _ ≤ (p : ℝ) * (3*a^2 + if p ∣ V then a else 0)
  split <;> nlinarith only [ha2,h3]
private def residue (p : ℕ) (z : ℤ) : ℕ := (z % (p : ℤ)).toNat

private theorem residue_cast {p : ℕ} (hp : 2 ≤ p) (z : ℤ) :
    (residue p z : ℤ) = z % (p : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem residue_lt {p : ℕ} (hp : 2 ≤ p) (z : ℤ) : residue p z < p := by
  have h : (residue p z : ℤ) < p := by
    rw [residue_cast hp]
    exact Int.emod_lt_of_pos _ (by omega)
  exact_mod_cast h

private theorem rp_at {p n : ℕ} (hp : 2 ≤ p) (hn : n < p) (z : ℤ) :
    rp p ((n : ℤ) - z) = if n = residue p z then -1 else 1 / ((p : ℝ) - 1) := by
  have he : (p : ℤ) ∣ (n : ℤ) - z ↔ n = residue p z := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (by omega) (by omega), ← residue_cast hp]
    exact Int.natCast_inj
  simp only [rp, he]
  split
  · have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hpos : 0 < (p : ℝ) - 1 := by linarith
    rw [div_eq_iff hpos.ne']
    ring
  · rw [sub_zero]

theorem local_rp_mean_empty {ι : Type} {p : ℕ} (hp : 2 ≤ p) (h : ι → ℤ) :
    (∑ n ∈ range p, ∏ i ∈ (∅ : Finset ι), rp p ((n : ℤ) - h i)) / (p : ℝ) = 1 := by
  have hne : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  simp [hne]

theorem local_rp_sum {p : ℕ} (hp : 2 ≤ p) (z : ℤ) :
    (∑ n ∈ range p, rp p ((n : ℤ) - z)) = 0 := by
  refine Eq.trans ?_ (one_root_sum hp (residue_lt hp z))
  exact sum_congr rfl fun _ hn => rp_at hp (mem_range.mp hn) z

theorem local_rp_mean_singleton {ι : Type} {p : ℕ} (hp : 2 ≤ p) (h : ι → ℤ) (i : ι) :
    (∑ n ∈ range p, ∏ j ∈ ({i} : Finset ι), rp p ((n : ℤ) - h j)) / (p : ℝ) = 0 := by
  simp only [prod_singleton, local_rp_sum hp, zero_div]

theorem local_rp_mean {ι : Type} {p V : ℕ} (hp : 2 ≤ p) {S : Finset ι} (hS : S.Nonempty)
    (h : ι → ℤ) (hV : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (p : ℤ) ∣ h i - h j → p ∣ V) :
    |(∑ n ∈ range p, ∏ i ∈ S, rp p ((n : ℤ) - h i)) / (p : ℝ)| ≤ localBound V p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [abs_div,abs_of_pos hp',div_le_iff₀ hp',mul_comm]
  refine local_mean hp hS (fun i => residue p (h i)) (fun i _ => residue_lt hp (h i)) ?_
    (fun i n => rp p ((n : ℤ) - h i)) (fun i _ _ hn => rp_at hp hn (h i))
  intro i hi j hj hij he
  apply hV i hi j hj hij
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← residue_cast hp, ← residue_cast hp]
  exact congrArg (fun r : ℕ => (r : ℤ)) he

theorem local_rp_distinct {ι : Type} {p : ℕ} (hp : 2 ≤ p) {S : Finset ι} (hS : S.Nonempty)
    (h : ι → ℤ) (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ (p : ℤ) ∣ h i - h j) :
    |(∑ n ∈ range p, ∏ i ∈ S, rp p ((n : ℤ) - h i)) / (p : ℝ)| ≤
      3 / ((p : ℝ) - 1)^2 := by
  have hx : ¬p ∣ 1 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    omega
  refine (local_rp_mean (V := 1) hp hS h (fun i hi j hj hij he =>
    (hd i hi j hj hij he).elim)).trans ?_
  simp [localBound, hx, div_eq_mul_inv]

theorem local_rp_any {ι : Type} {p : ℕ} (hp : 2 ≤ p) {S : Finset ι} (hS : S.Nonempty)
    (h : ι → ℤ) :
    |(∑ n ∈ range p, ∏ i ∈ S, rp p ((n : ℤ) - h i)) / (p : ℝ)| ≤
      4 / ((p : ℝ) - 1) := by
  refine (local_rp_mean (V := 0) hp hS h (fun _ _ _ _ _ _ => dvd_zero _)).trans ?_
  rw [localBound, ite_eq_left (dvd_zero p)]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < (p : ℝ) - 1 := by linarith
  field_simp
  linarith

end
end FixedCluster.Corr
