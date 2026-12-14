import Conjectures.Goldbach.Ogp12ErdosDistinct.LongRows
import Conjectures.Goldbach.Ogp12ErdosDistinct.DiskMass

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

def closeFraction (U D t : ℝ) : Prop :=
  ∃ u : ℕ, 1 ≤ u ∧ (u : ℝ) ≤ U ∧ ∃ a : ℤ, |t - a / (u : ℝ)| ≤ D

lemma closeFraction_of_mul {U D t : ℝ} {m a : ℤ} (hm : 0 < m) (hu : (m : ℝ) ≤ U)
    (he : |(m : ℝ) * t - a| ≤ D) : closeFraction U D t := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  have hm'' : (0 : ℝ) < m := by linarith
  have heq : (m.toNat : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg hm.le
  refine ⟨m.toNat, by omega, heq.trans_le hu, a, ?_⟩
  rw [heq, sub_div' hm''.ne', abs_div, abs_of_pos hm'', mul_comm t]
  exact (div_le_self (abs_nonneg _) hm').trans he

lemma closeFraction_pair {U D x y : ℝ} (hx : closeFraction U D x) (hy : closeFraction U D y) :
    ∃ u : ℕ, 1 ≤ u ∧ (u : ℝ) ≤ U ^ 2 ∧ ∃ a b : ℤ,
      |x - a / (u : ℝ)| ≤ D ∧ |y - b / (u : ℝ)| ≤ D := by
  obtain ⟨m, hm, hm', a, ha⟩ := hx
  obtain ⟨n, hn, hn', b, hb⟩ := hy
  refine ⟨m * n, Nat.mul_pos hm hn, ?_, a * n, b * m, ?_, ?_⟩
  · rw [sq, Nat.cast_mul]; exact mul_le_mul hm' hn' (by positivity) ((Nat.cast_nonneg _).trans hm')
  · push_cast; rw [mul_div_mul_right _ _ (by positivity : (n : ℝ) ≠ 0)]; exact ha
  · push_cast; rw [mul_comm (m : ℝ), mul_div_mul_right _ _ (by positivity : (m : ℝ) ≠ 0)]; exact hb

lemma quadratic_cluster {Q : Finset ℕ} {R V M E t : ℝ} (hr : 0 < R) (hv : 0 < V)
    (hm : 1 ≤ M) (hvm : V ≤ M) (he : 0 ≤ E) (hsmall : 98304 * M ^ 5 * E ≤ 1)
    (hrange : ∀ q ∈ Q, R / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ R) (hc : V * R ≤ M * Q.card)
    (hw : ∀ q ∈ Q, ∃ d a : ℤ, 0 < d ∧ (d : ℝ) ≤ V ∧ |d * ((q : ℝ) ^ 2 * t) - a| ≤ E) :
    closeFraction (1024 * M ^ 5) (36864 * M ^ 5 * E / R ^ 2) t := by
  have hm' := hv.trans_le hvm
  have hM := one_le_pow₀ (n := 5) hm
  choose! d a hd hd' ha using hw
  have hi : ((Q.image d).card : ℝ) ≤ V := by
    have hsub : Q.image d ⊆ Icc (1 : ℤ) ⌊V⌋ := by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
      exact mem_Icc.mpr ⟨hd q hq, Int.le_floor.mpr (hd' q hq)⟩
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [Int.card_Icc, add_sub_cancel_right]
    have hn : (0 : ℤ) ≤ ⌊V⌋ := Int.floor_nonneg.mpr hv.le
    have hcast : (⌊V⌋.toNat : ℝ) = (⌊V⌋ : ℤ) := by exact_mod_cast Int.toNat_of_nonneg hn
    rw [hcast]; exact Int.floor_le _
  obtain ⟨z, hz⟩ := dense_fiber d hr hm' hv hi hc
  let F := Q.filter fun q => d q = z
  have hF : F.Nonempty := by
    by_contra! h
    change R ≤ M * F.card at hz
    rw [h, card_empty, Nat.cast_zero, mul_zero] at hz; linarith
  obtain ⟨q, hq⟩ := hF
  obtain ⟨hq', hqz⟩ := mem_filter.mp hq
  have hzp : 0 < z := hqz ▸ hd q hq'
  have hzu : (z : ℝ) ≤ M := by rw [← hqz]; exact (hd' q hq').trans hvm
  have hs : F ⊆ Q := filter_subset _ _
  rcases le_or_gt R (32 * M ^ 2) with hlow | hhigh
  · have hqpos : (0 : ℝ) < q := by linarith [(hrange q hq').1]
    have hqpos' := Nat.cast_pos.mp hqpos
    refine closeFraction_of_mul (m := z * (q : ℤ) ^ 2) (a := a q) (by positivity) ?_ ?_
    · push_cast
      rw [show 1024 * M ^ 5 = M * (32 * M ^ 2) ^ 2 by ring]
      exact mul_le_mul hzu (pow_le_pow_left₀ hqpos.le ((hrange q hq').2.trans hlow) 2) (sq_nonneg _) hm'.le
    · have he' := ha q hq'
      rw [hqz] at he'
      push_cast; rw [mul_assoc]
      refine he'.trans ((le_div_iff₀ (by positivity)).mpr ?_)
      rw [mul_comm E]
      apply mul_le_mul_of_nonneg_right _ he
      have h₁ := pow_le_pow_left₀ hr.le hlow 2
      have h₂ := pow_le_pow_right₀ hm (by decide : 4 ≤ (5 : ℕ))
      linarith only [h₁, h₂, hM]
  · let S := F.image (fun q : ℕ => (q : ℤ))
    have hS : S.card = F.card := card_image_of_injective _ Nat.cast_injective
    have hr' (i : ℤ) (hi : i ∈ S) : R / 2 ≤ (i : ℝ) ∧ (i : ℝ) ≤ R := by
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hi
      rw [Int.cast_natCast]; exact hrange _ (hs hn)
    have hE (i : ℤ) (hi : i ∈ S) : |(z * t) * (i : ℝ) ^ 2 - a i.toNat| ≤ E := by
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hi
      rw [Int.cast_natCast, Int.toNat_natCast, ← (mem_filter.mp hn).2, mul_assoc, mul_comm t]
      exact ha _ (hs hn)
    obtain ⟨m, b, hmp, hmu, hb⟩ := quadratic_inverse hm hhigh he hsmall hr'
      (by rw [hS]; exact hz) (fun i => a i.toNat) hE
    refine closeFraction_of_mul (m := m * z) (a := b) (by positivity) ?_ ?_
    · rw [Int.cast_mul]
      refine (mul_le_mul hmu hzu (by positivity) (by positivity)).trans ?_
      linarith only [pow_le_pow_right₀ hm (by decide : 4 ≤ (5 : ℕ)), hM]
    · rw [Int.cast_mul, mul_assoc, le_div_iff₀ (by positivity), mul_comm]; exact hb

def longCluster (q : ℕ) (N P D t v : ℝ) : Prop :=
  ∃ s : ℕ, s.Coprime q ∧ ∃ S : Finset (ℤ × ℤ),
    (∀ i ∈ S, ∀ j ∈ S, |(i.1 : ℝ) - j.1| ≤ q * N) ∧
    (∀ i ∈ S, ∀ j ∈ S, |(i.2 : ℝ) - j.2| ≤ q * N) ∧
    (∀ i ∈ S, Int.ModEq q (i.1 ^ 2 + i.2 ^ 2) s) ∧
    tau q ^ 3 * q * (N + 1) * N ≤ P * S.card ∧
    ∀ i ∈ S, NearInteger D (q * (t * i.1 + v * i.2))

theorem long_covering {Q : Finset ℕ} {N R P M D E t v : ℝ}
    (hr : 0 < R) (hp : 1 ≤ P) (hn : 4 * P < N) (hm : 2 * P ≤ M)
    (hd : 0 ≤ D) (hpe : 64 * P ^ 2 * D ≤ 1) (he : 24 * P ^ 2 * D ≤ N * E)
    (hsmall : 98304 * M ^ 5 * E ≤ 1)
    (hrange : ∀ q ∈ Q, R / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ R) (hc : 2 * P * R ≤ M * Q.card)
    (hw : ∀ q ∈ Q, longCluster q N P D t v) :
    ∃ u : ℕ, 1 ≤ u ∧ (u : ℝ) ≤ (1024 * M ^ 5) ^ 2 ∧ ∃ a b : ℤ,
      |t - a / (u : ℝ)| ≤ 36864 * M ^ 5 * E / R ^ 2 ∧
      |v - b / (u : ℝ)| ≤ 36864 * M ^ 5 * E / R ^ 2 := by
  have hn' : 0 < N := by linarith
  have he' : 0 ≤ E := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 24 * P ^ 2 * D).trans he) hn'
  have hq (q : ℕ) (h : q ∈ Q) : 0 < q := Nat.cast_pos.mp (by linarith [(hrange q h).1] : (0 : ℝ) < q)
  have h (x : ℝ) := quadratic_cluster (t := x) hr (by linarith : 0 < 2 * P) (by linarith : 1 ≤ M)
    hm he' hsmall hrange hc
  apply closeFraction_pair
  · apply h t
    intro q hq'
    obtain ⟨s, hs, S, hx, hy, hmod, hcard, hnear⟩ := hw q hq'
    obtain ⟨d, a, hd, hd', ha⟩ := long_row_inverse S Prod.fst Prod.snd (hq q hq') hs hp hn hd hpe
      (fun _ _ _ _ h => h) hx hy hmod hcard hnear
    exact ⟨d, a, hd, hd', (mul_le_mul_iff_right₀ hn').mp (ha.trans he)⟩
  · apply h v
    intro q hq'
    obtain ⟨s, hs, S, hx, hy, hmod, hcard, hnear⟩ := hw q hq'
    obtain ⟨d, a, hd, hd', ha⟩ := long_row_inverse S Prod.snd Prod.fst (t := v) (v := t)
      (hq q hq') hs hp hn hd hpe (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      hy hx (fun i hi => by rw [add_comm]; exact hmod i hi) hcard
      (fun i hi => by rw [add_comm]; exact hnear i hi)
    exact ⟨d, a, hd, hd', (mul_le_mul_iff_right₀ hn').mp (ha.trans he)⟩

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
