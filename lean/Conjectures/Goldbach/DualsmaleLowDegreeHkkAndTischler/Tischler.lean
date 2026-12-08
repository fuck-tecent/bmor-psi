import Conjectures.Goldbach.DualsmaleLowDegreeHkkAndTischler.DiskRigidity
import Conjectures.Goldbach.DualsmaleLowDegreeHkkAndTischler.ExactCriticalValue

open scoped BigOperators
open Polynomial DualSmale

namespace DualSmaleHkk

private noncomputable def derivativeFromCrits {n : ℕ} (ζ : Fin n → ℂ) : ℂ[X] :=
  ∏ j : Fin n, ((1 : ℂ[X]) - C (ζ j)⁻¹ * X)

private noncomputable def polynomialFromCrits {n : ℕ} (ζ : Fin n → ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), C ((derivativeFromCrits ζ).coeff j / ((j + 1 : ℕ) : ℂ)) *
      X ^ (j + 1)

private theorem derivativeFromCrits_expansion {n : ℕ} (ζ : Fin n → ℂ) :
    derivativeFromCrits ζ =
      ∑ m ∈ Finset.range (n + 1),
        C ((-1 : ℂ) ^ m * elemSym n (fun i => (ζ i)⁻¹) m) * X ^ m := by
  apply Polynomial.funext
  intro z
  change (evalRingHom z) (derivativeFromCrits ζ) = (evalRingHom z) _
  simp only [derivativeFromCrits, map_prod, map_sum, map_sub, map_one,
    map_mul, map_pow, coe_evalRingHom, eval_C, eval_X]
  exact prod_one_sub_eq_sum_elemSym n (fun i => (ζ i)⁻¹) z

private theorem polynomialFromCrits_eq {n : ℕ} (ζ : Fin n → ℂ) :
    polynomialFromCrits ζ = polyFromInvCrits (n + 1) (fun j => (ζ j)⁻¹) := by
  unfold polynomialFromCrits polyFromInvCrits
  apply Finset.sum_congr rfl
  intro m hm
  have h : (derivativeFromCrits ζ).coeff m = (-1 : ℂ) ^ m * elemSym n (fun j => (ζ j)⁻¹) m := by
    rw [derivativeFromCrits_expansion]
    change (lcoeff ℂ m) (∑ j ∈ Finset.range (n + 1), _) = _
    rw [map_sum, Finset.sum_eq_single_of_mem m hm]
    · rw [lcoeff_apply, coeff_C_mul_X_pow]
      simp
    · intro k _ hk
      rw [lcoeff_apply, coeff_C_mul_X_pow]
      simp [Ne.symm hk]
  change C ((derivativeFromCrits ζ).coeff m / ((m + 1 : ℕ) : ℂ)) * X ^ (m + 1) =
    C (((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * elemSym n (fun j => (ζ j)⁻¹) m) *
      X ^ (m + 1)
  rw [h]
  congr 2
  ring

private noncomputable def q {n : ℕ} (ζ : Fin n → ℂ) (k : Fin n) : ℂ :=
  ((n + 1 : ℕ) : ℂ) * (polynomialFromCrits ζ).eval (ζ k) / ζ k

private theorem q_eq_quotient {n : ℕ} (ζ : Fin n → ℂ) (k : Fin n) (hk : ζ k ≠ 0) :
    q ζ k = ((n + 1 : ℕ) : ℂ) * dualSmaleQuotient (n + 1) (fun j => (ζ j)⁻¹) k := by
  rw [q, polynomialFromCrits_eq, mul_div_assoc]
  congr 1
  simpa only [inv_inv] using
    (eval_div_eq_dualSmaleQuotient (n := n + 1) (fun j => (ζ j)⁻¹) k (inv_ne_zero hk))

private def moveLast {n : ℕ} (hn : 1 ≤ n) (k : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap k ⟨n - 1, by omega⟩

private noncomputable def normalized {n : ℕ} (hn : 1 ≤ n) (ζ : Fin n → ℂ) (k : Fin n)
    (i : Fin (n - 1)) : ℂ :=
  ζ k / ζ (moveLast hn k ⟨i.val, by have := i.isLt; omega⟩)

private theorem q_eq_sym {n : ℕ} (hn : 1 ≤ n) (ζ : Fin n → ℂ) (k : Fin n) (hk : ζ k ≠ 0) :
    q ζ k = symMultiaffine (n - 1) (hkkCoeff n) (normalized hn ζ k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [q_eq_quotient ζ k hk, ← scaled_P1Form hn]
  congr 1
  rw [dualSmaleQuotient_eq_P1Form_swap (n := m + 2) (by omega) _ k (inv_ne_zero hk)]
  simp only [normalized, moveLast, inv_div_inv]
  rfl

private theorem norm_normalized_le {n : ℕ} (hn : 1 ≤ n) (ζ : Fin n → ℂ)
    (hζ : ∀ j, ζ j ≠ 0) (k : Fin n) (hmin : ∀ j, ‖ζ k‖ ≤ ‖ζ j‖) :
    ∀ i, ‖normalized hn ζ k i‖ ≤ 1 := by
  intro i
  rw [normalized, norm_div]
  exact (div_le_one (norm_pos_iff.mpr (hζ _))).mpr (hmin _)

private theorem q_of_constant {n : ℕ} (hn : 1 ≤ n) (ζ : Fin n → ℂ)
    (hζ : ∀ j, ζ j ≠ 0) (heq : ∀ i j, ζ i = ζ j) (k : Fin n) : q ζ k = 1 := by
  rw [q_eq_sym hn ζ k (hζ k), show normalized hn ζ k = fun _ => 1 from ?_,
    diagonal_hkk hn, g_one hn]
  funext i
  unfold normalized
  rw [heq k _, div_self (hζ _)]

private theorem all_norms_eq {n : ℕ} (hn : 1 ≤ n) (ζ : Fin n → ℂ)
    (hζ : ∀ j, ζ j ≠ 0) (k : Fin n) (hz : ∀ i, ‖normalized hn ζ k i‖ = 1) :
    ∀ j, ‖ζ j‖ = ‖ζ k‖ := by
  intro j
  let r := (moveLast hn k).symm j
  have hj : moveLast hn k r = j := Equiv.apply_symm_apply _ _
  by_cases he : r.val = n - 1
  · have hr : r = ⟨n - 1, by omega⟩ := Fin.ext he
    rw [hr, moveLast, Equiv.swap_apply_right] at hj
    rw [← hj]
  · let i : Fin (n - 1) := ⟨r.val, by have := r.isLt; omega⟩
    have h := hz i
    change ‖ζ k / ζ (moveLast hn k r)‖ = 1 at h
    rw [hj, norm_div, div_eq_iff (norm_ne_zero_iff.mpr (hζ j)), one_mul] at h
    exact h.symm

private theorem strict_uniqueness {n : ℕ} (hn : 1 ≤ n) (ζ : Fin n → ℂ)
    (hζ : ∀ j, ζ j ≠ 0) (k : Fin n)
    (hnorm : ∀ j, ‖ζ j‖ = ‖ζ k‖) (hq : ∀ j, ‖q ζ j‖ ≤ 1) :
    ∀ i j, ζ i = ζ j := by
  have hR : 0 < ‖ζ k‖ := norm_pos_iff.mpr (hζ k)
  have h := DualSmaleMultiscale.equal_modulus_strict_uniqueness (n := n + 1)
    (by omega) (fun i => (ζ i)⁻¹) hR
    (fun i => by simp [norm_inv, hnorm i, one_div])
    (fun i => by
      have hh := hq i
      rw [q_eq_quotient ζ i (hζ i), norm_mul, Complex.norm_natCast] at hh
      exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hh))
  exact fun i j => inv_injective (h i j)

set_option maxHeartbeats 1200000 in
theorem secondConjunct :
    ∀ (n : ℕ) (ζ : Fin n → ℂ), 1 ≤ n → n ≤ 6 → (∀ j : Fin n, ζ j ≠ 0) →
      let P' : Polynomial ℂ := Finset.prod Finset.univ (fun j : Fin n =>
        (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X)
      let P : Polynomial ℂ := Finset.sum (Finset.range (n + 1)) (fun m =>
        Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1))
      let v : Fin n → ℂ := fun k => ((n + 1 : ℕ) : ℂ) * P.eval (ζ k) / ζ k
      (∀ k : Fin n, (∀ j : Fin n, ‖ζ k‖ ≤ ‖ζ j‖) → 1 ≤ ‖v k‖) ∧
        ((∀ k : Fin n, ‖v k‖ ≤ 1) ↔ (∀ i j : Fin n, ζ i = ζ j)) := by
  intro n ζ hn hn6 hζ
  change (∀ k, (∀ j, ‖ζ k‖ ≤ ‖ζ j‖) → 1 ≤ ‖q ζ k‖) ∧
    ((∀ k, ‖q ζ k‖ ≤ 1) ↔ ∀ i j, ζ i = ζ j)
  by_cases h1 : n = 1
  · subst n
    have heq (i j : Fin 1) : ζ i = ζ j := congrArg ζ (Subsingleton.elim i j)
    refine ⟨fun k _ => ?_, fun _ => heq, fun _ k => ?_⟩ <;>
      simp [q_of_constant (by decide) ζ hζ heq]
  have hn2 : 2 ≤ n := by omega
  have collapse (k : Fin n) (hmin : ∀ j, ‖ζ k‖ ≤ ‖ζ j‖) : ∃ b : ℂ,
      ‖b‖ ≤ 1 ∧ q ζ k = g n b := by
    obtain ⟨b, hb, he⟩ := grace_walsh_szego_unitDisk (n - 1) (by omega)
      (hkkCoeff n) (normalized hn ζ k) (norm_normalized_le hn ζ hζ k hmin)
    exact ⟨b, hb, (q_eq_sym hn ζ k (hζ k)).trans (he.trans (diagonal_hkk hn b))⟩
  refine ⟨fun k hmin => ?_, ?_, fun heq k => ?_⟩
  · obtain ⟨b, hb, he⟩ := collapse k hmin
    rw [he]
    exact g_disk hn hn6 hb
  · intro hq
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun i : Fin n => ‖ζ i‖) hne
    have hmin (j : Fin n) : ‖ζ k‖ ≤ ‖ζ j‖ := hk j (Finset.mem_univ j)
    obtain ⟨b, hb, he⟩ := collapse k hmin
    have hb_eq : ‖g n b‖ = 1 := le_antisymm (he ▸ hq k) (g_disk hn hn6 hb)
    have hz_eq := equality_polarization hn2 hn6 (norm_normalized_le hn ζ hζ k hmin) hb
      ((q_eq_sym hn ζ k (hζ k)).symm.trans he) hb_eq
    have hnorm := all_norms_eq hn ζ hζ k (fun i => by
      rw [hz_eq i]
      exact g_norm_one_boundary hn2 hn6 hb hb_eq)
    exact strict_uniqueness hn ζ hζ k hnorm hq
  · simp [q_of_constant hn ζ hζ heq k]

end DualSmaleHkk
