import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27FirstBV
import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27FirstAbel

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25FirstShift.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

namespace Q27.First

open Finset GoldbachRoughFifth
open scoped Classical
noncomputable section

def wt (P : Params) (q j n : ℕ) : ℝ :=
  if (n:ZMod q) = j then θ (P.c + P.D*n) else 0

def leftEnd (P : Params) (s : ℕ) : ℕ := (P.c + P.D*s).toNat

def residue (P : Params) (q j : ℕ) : ZMod (P.D*q) :=
  ((P.c + P.D*j : ℤ) : ZMod (P.D*q))

lemma endEq (P : Params) (s : ℕ) (hb : 0 < leftEnd P s) :
    (leftEnd P s:ℤ) = P.c + (P.D:ℤ)*s := by
  unfold leftEnd at *
  omega

lemma convertEq (P : Params) (q j n : ℕ) :
    ((P.c + (P.D:ℤ)*n:ℤ) : ZMod (P.D*q)) = residue P q j ↔ (n:ZMod q) = j := by
  have hd : (0:ℤ) < P.D := by exact_mod_cast P.hD
  unfold residue
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  rw [show P.c + (P.D:ℤ)*j - (P.c + (P.D:ℤ)*n) = (P.D:ℤ)*((j:ℤ)-n) by ring,
    mul_dvd_mul_iff_left hd.ne', ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp

lemma massAP (P : Params) (s k q j : ℕ) [NeZero (P.D*q)] (hb : 0 < leftEnd P s) :
    mass (wt P q j) s k = bvAPMass bvPrimeWeight (leftEnd P s)
      (leftEnd P s + P.D*k) (P.D*q) (residue P q j).val := by
  have h0 := endEq P s hb
  have hd : (0:ℤ) < P.D := by exact_mod_cast P.hD
  have hlo (n : ℕ) (hn : n ∈ Ioc s (s+k)) :
      (leftEnd P s:ℤ) < P.c + (P.D:ℤ)*n ∧
      P.c + (P.D:ℤ)*n ≤ (↑(leftEnd P s + P.D*k:ℕ):ℤ) := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    have hl' : (s:ℤ) < n := by exact_mod_cast hl
    have hu' : (n:ℤ) ≤ s + (k:ℤ) := by exact_mod_cast hu
    push_cast
    rw [h0]
    constructor <;> nlinarith
  have he (n : ℕ) (hn : n ∈ Ioc s (s+k)) : (leftEnd P n:ℤ) = P.c + (P.D:ℤ)*n := by
    unfold leftEnd
    exact Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans (hlo n hn).1.le)
  have hc (m : ℕ) : m % (P.D*q) = (residue P q j).val % (P.D*q) ↔
      ((m:ℤ) : ZMod (P.D*q)) = residue P q j := by
    rw [Int.cast_natCast]
    change Nat.ModEq (P.D*q) m (residue P q j).val ↔ _
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  unfold mass wt bvAPMass
  rw [← sum_filter]
  refine sum_bij (fun n _ => leftEnd P n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨ht,hj⟩ := mem_filter.mp hn
    apply mem_filter.mpr
    constructor
    · obtain ⟨h1,h2⟩ := hlo n ht
      have := he n ht
      exact mem_Ioc.mpr (by omega)
    · rw [hc, he n ht, convertEq]
      exact hj
  · intro m hm n hn hh
    have h1 := he m (mem_filter.mp hm).1
    have h2 := he n (mem_filter.mp hn).1
    have hmn : (P.D:ℤ)*m = (P.D:ℤ)*n := by omega
    exact_mod_cast mul_left_cancel₀ hd.ne' hmn
  · intro p hp
    obtain ⟨hp',hres⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hp'
    rw [hc] at hres
    have hdiv : (P.D:ℤ) ∣ (p:ℤ)-P.c := by
      have hh := hres.symm
      unfold residue at hh
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hh
      push_cast at hh
      have h1 := (dvd_mul_right (P.D:ℤ) (q:ℤ)).trans hh
      convert dvd_add h1 (dvd_mul_right (P.D:ℤ) (j:ℤ)) using 1
      ring
    obtain ⟨n,hn⟩ := hdiv
    have hl' : (P.D:ℤ)*s < (P.D:ℤ)*n := by omega
    have hu' : (P.D:ℤ)*n ≤ (P.D:ℤ)*(s+k) := by
      rw [mul_add]
      have hut : (p:ℤ) ≤ leftEnd P s + (P.D:ℤ)*k := by exact_mod_cast hu
      omega
    have h1 := (mul_lt_mul_iff_right₀ hd).mp hl'
    have h2 := (mul_le_mul_iff_right₀ hd).mp hu'
    have hm : n.toNat ∈ Ioc s (s+k) := mem_Ioc.mpr (by omega)
    have hpn : P.c + (P.D:ℤ)*(n.toNat:ℤ) = p := by rw [Int.toNat_of_nonneg (by omega)]; omega
    refine ⟨n.toNat, mem_filter.mpr ⟨hm, ?_⟩, by have := he n.toNat hm; omega⟩
    rw [← convertEq, hpn]
    exact hres
  · intro n hn
    have h1 := he n (mem_filter.mp hn).1
    unfold θ bvPrimeWeight
    rw [show P.c + P.D*n = (leftEnd P n:ℤ) by exact h1.symm]
    simp

lemma nonunit_zero (x y q : ℕ) (a : ZMod q) [NeZero q]
    (hx : q ≤ x) (ha : ¬ IsUnit a) :
    bvAPMass bvPrimeWeight x y q a.val = 0 := by
  apply sum_eq_zero
  intro m hm
  obtain ⟨hm,he⟩ := mem_filter.mp hm
  have hqm := hx.trans_lt (mem_Ioc.mp hm).1
  have hm' : ¬ m.Prime := by
    intro hprime
    apply ha
    have he' : (m:ZMod q) = a := by
      have h := (ZMod.natCast_eq_natCast_iff m a.val q).mpr he
      rwa [ZMod.natCast_zmod_val] at h
    rw [← he', ZMod.isUnit_iff_coprime, hprime.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (NeZero.pos _) hqm
  simp [bvPrimeWeight, hm']

end

noncomputable def density (P : Params) (q j : ℕ) : ℝ :=
  if IsUnit (residue P q j) then (P.D:ℝ)/(P.D*q).totient else 0

lemma density_bound (P : Params) (q j : ℕ) (hq : 0 < q) :
    |density P q j| ≤ (P.D:ℝ) := by
  unfold density
  split
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos P.hD hq))
  · simp

lemma classErr (P : Params) (s k q j T V : ℕ) (hq : 0 < q) (hqm : P.D*q ≤ T)
    (ht : T ≤ leftEnd P s) (hu : leftEnd P s + P.D*k ≤ V*T^2)
    (hr : (↑(P.D*q:ℕ):ℝ) ≤ (T:ℝ)^(1/4:ℝ)) (A : ℝ) (ha : 0 ≤ A)
    (hBV : ∀ u r n : ℕ, r < u → Nat.Coprime r u → (u:ℝ) ≤ (T:ℝ)^(1/4:ℝ) →
      T ≤ n → n ≤ V*T^2 →
        |bvAPMass bvPrimeWeight 0 n u r - (n : ℝ) / u.totient| ≤ A) :
    |mass (wt P q j) s k - (k:ℝ) * density P q j| ≤ 2*A := by
  have hpos := Nat.mul_pos P.hD hq
  have : NeZero (P.D*q) := ⟨hpos.ne'⟩
  rw [massAP P s k q j (by omega), density]
  split
  next h =>
    have hcop : Nat.Coprime (residue P q j).val (P.D*q) := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact h
    have hrlt := (residue P q j).val_lt
    have hHi := hBV _ _ _ hrlt hcop hr (by omega) hu
    have hLo := hBV _ _ _ hrlt hcop hr ht (by omega)
    rw [bvAPMass_prefix_difference bvPrimeWeight (by omega)]
    rw [show (k:ℝ) * ((P.D : ℝ) / (P.D*q).totient) =
        (↑(leftEnd P s + P.D*k:ℕ):ℝ) / (P.D*q).totient -
        (leftEnd P s:ℝ) / (P.D*q).totient by push_cast; ring]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add hHi hLo).trans_eq (two_mul A).symm)
  next h =>
    rw [nonunit_zero _ _ _ _ (hqm.trans ht) h]
    simpa using (show 0 ≤ 2*A by positivity)

end Q27.First
