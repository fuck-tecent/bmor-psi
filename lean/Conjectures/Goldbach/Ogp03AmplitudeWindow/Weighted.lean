import Mathlib
import Conjectures.Goldbach.Ogp03AmplitudeWindow.CRT
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Bonferroni

open private ADouble.main_sieve ADouble.sum_by_size from Conjectures.Goldbach.Anon03Double.Brun
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Ogp.Amp

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Double.Brun.
Use alternating bounds for real divisibility penalties.
-/

def Good (P : Finset ℕ) (d e : ℕ → ℝ) (q h : ℕ) : Prop :=
  ∀ p ∈ P, p.Prime ∧ q.Coprime p ∧ ¬ p ∣ h ∧ (0 ≤ d p ∧ d p ≤ 1) ∧ (0 ≤ e p ∧ e p ≤ 1)

lemma loc_bd {P : Finset ℕ} {d e : ℕ → ℝ} {q h : ℕ} (hg : Good P d e q h)
    (n p : ℕ) (hp : p ∈ P) : 0 ≤ loc d e h n p ∧ loc d e h n p ≤ 1 := by
  obtain ⟨_,_,hn,hd,he⟩ := hg p hp
  unfold loc
  by_cases hpn : p ∣ n
  · have hn' : ¬ p ∣ n+h := fun hh => hn ((Nat.dvd_add_right hpn).mp hh)
    simpa only [ite_eq_left hpn,ite_eq_right hn',add_zero] using hd
  · by_cases hh : p ∣ n+h
    · simpa only [ite_eq_left hh,ite_eq_right hpn,zero_add] using he
    simp [hpn,hh]

lemma density_bd {P : Finset ℕ} {d e : ℕ → ℝ} {q h : ℕ} (hg : Good P d e q h)
    (p : ℕ) (hp : p ∈ P) : 0 ≤ density d e p ∧ density d e p ≤ 2/(p:ℝ) ∧ 2/(p:ℝ) ≤ 1 := by
  obtain ⟨hp',_,_,⟨hd,hd'⟩,he,he'⟩ := hg p hp
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp'.two_le
  unfold density
  exact ⟨by positivity,div_le_div_of_nonneg_right (by linarith) (by positivity),
    (div_le_one (by linarith : (0:ℝ) < p)).mpr hh⟩

theorem weighted {q : ℕ} (hq : 0 < q) (a T b r h : ℕ) (P : Finset ℕ) (d e : ℕ → ℝ)
    (hP : Good P d e q h)
    (hr : 5 * (∑ p ∈ P, density d e p) ≤ (2 * r : ℝ)) :
    (∑ n ∈ ap a T q b, ∏ p ∈ P, (1 - loc d e h n p)) ≤
      2 * ((T : ℝ) / q) * Real.exp (-(∑ p ∈ P, density d e p)) +
        ∑ m ∈ range (2 * r + 1), ((2*P.card:ℕ) : ℝ) ^ m := by
  let S := ap a T q b
  let E := P.powerset.filter (fun D => D.card ≤ 2 * r)
  let f := density d e
  have hmain := ADouble.main_sieve P r f (fun p hp => (density_bd hP p hp).1)
    (fun p hp => (density_bd hP p hp).2.1.trans (density_bd hP p hp).2.2) hr
  have herr : (∑ D ∈ E, (2 : ℝ)^D.card) ≤ ∑ m ∈ range (2 * r + 1), ((2*P.card:ℕ) : ℝ) ^ m := by
    rw [ADouble.sum_by_size P (2 * r) (fun d => (2 : ℝ)^d)]
    refine sum_le_sum fun m _ => ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_pow P.card m) (by positivity)

  have upper : (∑ n ∈ S, ∏ p ∈ P, (1-loc d e h n p)) ≤
      ∑ D ∈ E, (-1:ℝ)^D.card * count a T q b h d e D := by
    refine (sum_le_sum (s:=S) (fun n _ => (alternate P (loc d e h n) (loc_bd hP n) r).1)).trans ?_
    unfold trunc
    rw [sum_comm]
    exact le_of_eq (sum_congr rfl fun D _ => (mul_sum ..).symm)
  refine upper.trans ?_
  calc
    _ ≤ (T : ℝ) / q * (∑ D ∈ E, (-1 : ℝ) ^ D.card * ∏ p ∈ D, f p) +
        (∑ D ∈ E, (2 : ℝ)^D.card) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun D hD => ?_
      have hsub := mem_powerset.mp (mem_filter.mp hD).1
      have hc := count_hits hq a T b h D d e (fun p hp => by
        obtain ⟨hh,hc,_,⟨hd,hd'⟩,he⟩ := hP p (hsub hp)
        exact ⟨hh,hc,hd,hd',he⟩)
      let c := count a T q b h d e D
      let z := (T : ℝ) / q * ∏ p ∈ D, f p
      have hs : |(-1 : ℝ) ^ D.card * (c - z)| ≤ (2:ℝ)^D.card := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hc
      change (-1 : ℝ) ^ D.card * c ≤ (T : ℝ) / q * ((-1 : ℝ) ^ D.card * ∏ p ∈ D, f p) + 2^D.card
      rw [mul_left_comm]
      change (-1 : ℝ) ^ D.card * c ≤ (-1 : ℝ) ^ D.card * z + 2^D.card
      linarith only [(abs_le.mp hs).2]
    _ ≤ (T : ℝ) / q * (2 * Real.exp (-(∑ p ∈ P, f p))) +
        ∑ m ∈ range (2 * r + 1), ((2*P.card:ℕ) : ℝ) ^ m := by
      have hmul := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ (T : ℝ) / q)
      linarith only [hmul, herr]
    _ = _ := by rw [mul_left_comm, ← mul_assoc]

end Ogp.Amp
