import Mathlib

/- Derived from FixedDiameterClusterPowerExceptions.Wheel in the same project. -/

/-!
# Local shifts for the primorial wheel

Every prime p removes at most 2K residue classes. At p ≤ 2K the
translations vanish, so at least one class survives for an even target.
Replacing the prime factors of the resulting loss by all integers gives
a factorial quotient, bounded by a power of the wheel cutoff.
-/

namespace FixedCluster

open Finset

private def wheelBlocked (K p a : ℕ) : Finset (ZMod p) :=
  ((range K).image fun j => -((↑((2*K).factorial*j) : ZMod p))) ∪
  ((range K).image fun j => (a : ZMod p) - ↑((2*K).factorial*j))

def wheelShifts (K D a : ℕ) : Finset ℕ :=
  (range (primorial D)).filter fun b =>
    ∀ p ∈ Nat.primesLE D, (b : ZMod p) ∉ wheelBlocked K p a

theorem wheelShifts_lt {K D a b : ℕ} (hb : b ∈ wheelShifts K D a) : b < primorial D :=
  mem_range.mp (mem_filter.mp hb).1

private theorem wheel_dvd {p D : ℕ} (hp : p ∈ Nat.primesLE D) : p ∣ primorial D := by
  rw [← primeFactors_primorial] at hp
  exact (Nat.mem_primeFactors.mp hp).2.1

private theorem wheel_unit {D : ℕ} (z : ZMod (primorial D))
    (hz : ∀ p, ∀ hp : p ∈ Nat.primesLE D,
      ZMod.castHom (wheel_dvd hp) (ZMod p) z ≠ 0) :
    IsUnit z := by
  let : NeZero (primorial D) := ⟨primorial_ne_zero D⟩
  rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime]
  refine Nat.coprime_of_dvd fun p hp hpd hW => ?_
  have hm : p ∈ Nat.primesLE D := by
    rw [← primeFactors_primorial]
    exact Nat.mem_primeFactors.mpr ⟨hp, hW, primorial_ne_zero D⟩
  apply hz p hm
  rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hpd

theorem wheelShifts_spec {K D a b j : ℕ} (hb : b ∈ wheelShifts K D a) (hj : j < K) :
    b < primorial D ∧ Nat.Coprime (b + (2*K).factorial*j) (primorial D) ∧
    IsUnit ((a : ZMod (primorial D)) - ↑(b + (2*K).factorial*j)) := by
  refine ⟨wheelShifts_lt hb, ?_, ?_⟩
  · rw [← ZMod.isUnit_iff_coprime]
    refine wheel_unit _ fun p hp he => (mem_filter.mp hb).2 p hp ?_
    rw [map_natCast, Nat.cast_add] at he
    exact mem_union.mpr (.inl (mem_image.mpr ⟨j, mem_range.mpr hj,
      (eq_neg_of_add_eq_zero_left he).symm⟩))
  · refine wheel_unit _ fun p hp he => (mem_filter.mp hb).2 p hp ?_
    rw [map_sub, map_natCast, map_natCast, Nat.cast_add, sub_eq_zero] at he
    exact mem_union.mpr (.inr (mem_image.mpr ⟨j, mem_range.mpr hj, sub_eq_iff_eq_add.mpr he⟩))

theorem wheelShifts_coprime {K D a b j N n : ℕ} (hb : b ∈ wheelShifts K D a)
    (hj : j < K) (hN : N % primorial D = a % primorial D) (hn : n % primorial D = b)
    (hle : n + (2*K).factorial*j ≤ N) :
    Nat.Coprime (n + (2*K).factorial*j) (primorial D) ∧
    Nat.Coprime (N - (n + (2*K).factorial*j)) (primorial D) := by
  obtain ⟨_, h₁, h₂⟩ := wheelShifts_spec hb hj
  have hn' : (n : ZMod (primorial D)) = b := by
    rw [← hn, ZMod.natCast_mod]
  have hN' : (N : ZMod (primorial D)) = a :=
    (ZMod.natCast_eq_natCast_iff N a (primorial D)).mpr hN
  rw [← ZMod.isUnit_iff_coprime] at h₁
  rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, Nat.cast_sub hle, Nat.cast_add,
    hn', hN', ← Nat.cast_add]
  exact ⟨h₁, h₂⟩

private theorem wheel_local_count (K a p : ℕ) [NeZero p] (ha : Even a) (hp : p.Prime) :
    max 1 (p - 2*K) ≤ (univ \ wheelBlocked K p a).card := by
  have hcard : (wheelBlocked K p a).card ≤ 2*K := by
    unfold wheelBlocked
    refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    rw [card_range, two_mul]
  rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
  by_cases hsmall : p ≤ 2*K
  · have hs : wheelBlocked K p a ⊆ ({0} ∪ {(a : ZMod p)} : Finset (ZMod p)) := by
      have he (j : ℕ) : (↑((2*K).factorial*j) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr
          (dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hsmall) _)
      intro x hx
      rcases mem_union.mp hx with h | h
      · obtain ⟨j, _, rfl⟩ := mem_image.mp h
        simp [he]
      · obtain ⟨j, _, rfl⟩ := mem_image.mp h
        simp [he]
    have h2 := hp.two_le
    by_cases hp2 : p = 2
    · have he : (a : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (hp2.symm ▸ even_iff_two_dvd.mp ha)
      rw [he, union_idempotent] at hs
      have h := card_le_card hs
      rw [card_singleton] at h
      omega
    · have h := (card_le_card hs).trans (card_union_le _ _)
      rw [card_singleton, card_singleton] at h
      omega
  · omega

private theorem wheel_prime_step {D : ℕ} (hp : (D + 1).Prime) :
    Nat.Coprime (primorial D) (D + 1) ∧ primorial (D + 1) = primorial D * (D + 1) := by
  have hnot : D + 1 ∉ Nat.primesLE D := fun h =>
    (Nat.not_succ_le_self D) (Nat.mem_primesLE.mp h).1
  constructor
  · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    apply hnot
    rw [← primeFactors_primorial]
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, primorial_ne_zero D⟩
  · rw [primorial_eq_prod_primesLE, Nat.primesLE_succ, ite_eq_left hp, prod_insert hnot,
      ← primorial_eq_prod_primesLE, Nat.mul_comm]

private theorem wheel_other_step {D : ℕ} (hp : ¬(D + 1).Prime) :
    primorial (D + 1) = primorial D := by
  rw [primorial_eq_prod_primesLE, Nat.primesLE_succ, ite_eq_right hp, ← primorial_eq_prod_primesLE]

private theorem wheel_extend (K D a : ℕ) (ha : Even a) (hp : (D + 1).Prime) :
    (wheelShifts K D a).card * max 1 (D + 1 - 2*K) ≤ (wheelShifts K (D + 1) a).card := by
  obtain ⟨hcop, hw⟩ := wheel_prime_step hp
  let : NeZero (primorial D) := ⟨primorial_ne_zero D⟩
  let e := ZMod.chineseRemainder hcop
  let f := fun w : ℕ × ZMod (D + 1) => (e.symm ((w.1 : ZMod (primorial D)), w.2)).val
  have hf (w : ℕ × ZMod (D + 1)) :
      (f w : ZMod (primorial D)) = w.1 ∧ (f w : ZMod (D + 1)) = w.2 := by
    have h : e (↑(f w)) = ((w.1 : ZMod (primorial D)), w.2) := by
      simp only [f, ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  refine (Nat.mul_le_mul_left _ (wheel_local_count K a (D+1) ha hp)).trans ?_
  rw [← card_product]
  apply card_le_card_of_injOn f
  · intro w hw'
    obtain ⟨hb, hl⟩ := mem_product.mp hw'
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · rw [hw]
      exact ZMod.val_lt _
    · rw [Nat.primesLE_succ, ite_eq_left hp]
      intro p hq
      rcases mem_insert.mp hq with rfl | hq
      · rw [(hf w).2]
        exact (mem_sdiff.mp hl).2
      · have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp (hf w).1
        rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm.of_dvd (wheel_dvd hq))]
        exact (mem_filter.mp hb).2 p hq
  · intro w hw' z hz he
    have h1 := (hf w).1.symm.trans ((congrArg (fun n : ℕ => (n : ZMod (primorial D))) he).trans
      (hf z).1)
    have h2 := (hf w).2.symm.trans ((congrArg (fun n : ℕ => (n : ZMod (D + 1))) he).trans
      (hf z).2)
    apply Prod.ext _ h2
    have hl := congrArg ZMod.val h1
    rw [ZMod.val_cast_of_lt (wheelShifts_lt (mem_product.mp hw').1),
      ZMod.val_cast_of_lt (wheelShifts_lt (mem_product.mp hz).1)] at hl
    exact hl

private theorem factorial_loss (D K : ℕ) :
    (D + 1 - 2*K).factorial = max 1 (D + 1 - 2*K) * (D - 2*K).factorial := by
  by_cases h : D < 2*K
  · rw [show D + 1 - 2*K = 0 by omega, show D - 2*K = 0 by omega]
    simp
  · rw [show D + 1 - 2*K = D - 2*K + 1 by omega, max_eq_right (by omega), Nat.factorial_succ]

private theorem wheel_factorial (K D a : ℕ) (ha : Even a) :
    primorial D * (D - 2*K).factorial ≤ (wheelShifts K D a).card * D.factorial := by
  induction D with
  | zero => simp [wheelShifts, Nat.primesLE]
  | succ D ih =>
    rw [factorial_loss, Nat.factorial_succ]
    by_cases hp : (D+1).Prime
    · rw [(wheel_prime_step hp).2]
      calc
        _ = primorial D * (D - 2*K).factorial * max 1 (D + 1 - 2*K) * (D + 1) := by ring
        _ ≤ (wheelShifts K D a).card * D.factorial * max 1 (D + 1 - 2*K) * (D + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ih)
        _ = (wheelShifts K D a).card * max 1 (D + 1 - 2*K) * ((D+1) * D.factorial) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (wheel_extend K D a ha hp)
    · have he : wheelShifts K (D+1) a = wheelShifts K D a := by
        simp only [wheelShifts, wheel_other_step hp, Nat.primesLE_succ, ite_eq_right hp]
      rw [wheel_other_step hp, he]
      calc
        _ = primorial D * (D - 2*K).factorial * max 1 (D+1-2*K) := by ring
        _ ≤ (wheelShifts K D a).card * D.factorial * (D+1) := Nat.mul_le_mul ih (by omega)
        _ = _ := by ring

theorem wheelShifts_card (K D a : ℕ) (ha : Even a) :
    primorial D ≤ (wheelShifts K D a).card * (1 + D)^(2*K) := by
  have hdesc : D.factorial = (D - 2*K).factorial * D.descFactorial (min (2*K) D) := by
    rw [show D - 2*K = D - min (2*K) D by omega]
    exact (Nat.factorial_mul_descFactorial (min_le_right _ _)).symm
  have hb : D.descFactorial (min (2*K) D) ≤ (1+D)^(2*K) :=
    (Nat.descFactorial_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega : D ≤ 1 + D) _).trans
      (Nat.pow_le_pow_right (by omega : 0 < 1 + D) (min_le_left _ _)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos (D-2*K))
  refine (wheel_factorial K D a ha).trans ?_
  rw [hdesc, Nat.mul_comm (D-2*K).factorial, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)

theorem wheelShifts_card_log {K D a X : ℕ} (ha : Even a) (hD : D ≤ Nat.log 2 X) :
    primorial D ≤ (wheelShifts K D a).card * (1 + Nat.log 2 X)^(2*K) :=
  (wheelShifts_card K D a ha).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hD 1) _))

private theorem wheel_totient (D : ℕ) :
    primorial D ≤ Nat.totient (primorial D) * max 1 D := by
  induction D with
  | zero => simp
  | succ D ih =>
    by_cases hp : (D+1).Prime
    · obtain ⟨hcop, hw⟩ := wheel_prime_step hp
      have hD := hp.two_le
      rw [max_eq_right (by omega : 1 ≤ D)] at ih
      rw [hw, Nat.totient_mul hcop, Nat.totient_prime hp, Nat.add_sub_cancel,
        max_eq_right (by omega)]
      exact Nat.mul_le_mul_right _ ih
    · rw [wheel_other_step hp]
      exact ih.trans (Nat.mul_le_mul_left _ (by omega))

theorem primorial_ratio_le (D : ℕ) :
    (primorial D : ℝ) / (Nat.totient (primorial D) : ℝ) ≤ D + 1 := by
  have pos := Nat.totient_pos.mpr (primorial_pos D)
  rw [div_le_iff₀ (by exact_mod_cast pos : 0 < (Nat.totient (primorial D) : ℝ)), mul_comm]
  exact_mod_cast (wheel_totient D).trans
    (Nat.mul_le_mul_left _ (by omega : max 1 D ≤ D + 1))

theorem primorial_ratio_le_log {D X : ℕ} (hD : (D : ℝ) ≤ Real.log X / 100000)
    (hX : 2 ≤ Real.log X) :
    (primorial D : ℝ) / (Nat.totient (primorial D) : ℝ) ≤ Real.log X :=
  (primorial_ratio_le D).trans (by linarith)

end FixedCluster
