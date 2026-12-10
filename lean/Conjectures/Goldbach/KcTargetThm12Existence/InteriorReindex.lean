import Conjectures.Goldbach.KcTargetThm12Existence.InteriorTypeDefs

/- Adapted from zicanc, KcTargetThm12Asymptotic, verified at d0eb482f7 (Apache-2.0). -/


/-!
The two Type I sums of the identity as sums over the multipliers and the cofactors.

For a fixed modulus `h` and a fixed multiplier `a` the map `g ↦ (N - h * g) / a` is a bijection
between the `g` with `h * g` in the middle range and `a ∣ N - h * g`, and the cofactors `n` in
the range `[nlo, nhi]` with `h ∣ N - a * n`; its inverse is `n ↦ (N - a * n) / h`.
-/

namespace KcSieveInterior

open Finset

variable {ζ : ℝ}

/-- Undoing the two exact divisions: if `a ∣ N - h * g` and `n = (N - h * g) / a`,
then `(N - a * n) / h = g`. -/
theorem reindex_inv (N a h g : ℕ) (hh : 0 < h) (hle : h * g ≤ N) (hd : a ∣ N - h * g) :
    (N - a * ((N - h * g) / a)) / h = g := by
  rw [Nat.mul_div_cancel' hd, Nat.sub_sub_self hle]
  exact Nat.mul_div_cancel_left g hh

/-- The map `g ↦ (N - h * g) / a` sends the first index set into the second one. -/
theorem reindex_mem_fwd (N u v a h g : ℕ) (hv : v < N) (ha : 0 < a)
    (hug : u ≤ h * g) (hgv : h * g ≤ v) (hd : a ∣ N - h * g) :
    ((N - v + (a - 1)) / a ≤ (N - h * g) / a ∧ (N - h * g) / a ≤ (N - u) / a) ∧
      h ∣ N - a * ((N - h * g) / a) := by
  obtain ⟨n, hn⟩ := hd
  have hq : (N - h * g) / a = n := by
    rw [hn]
    exact Nat.mul_div_cancel_left n ha
  have hback : N - a * n = h * g := by omega
  rw [hq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Nat.div_le_iff_le_mul_add_pred ha]
    omega
  · rw [Nat.le_div_iff_mul_le ha, Nat.mul_comm n a]
    omega
  · rw [hback]
    exact Nat.dvd_mul_right h g

/-- The map `n ↦ (N - a * n) / h` sends the second index set into the first one. -/
theorem reindex_mem_bwd (N u v a h n : ℕ) (hu : 1 ≤ u) (hv : v < N) (ha : 0 < a) (hh : 0 < h)
    (hlo : (N - v + (a - 1)) / a ≤ n) (hhi : n ≤ (N - u) / a) (hd : h ∣ N - a * n) :
    (1 ≤ (N - a * n) / h ∧ (N - a * n) / h ≤ N) ∧
      (u ≤ h * ((N - a * n) / h) ∧ h * ((N - a * n) / h) ≤ v) ∧
        a ∣ N - h * ((N - a * n) / h) := by
  rw [Nat.div_le_iff_le_mul_add_pred ha] at hlo
  rw [Nat.le_div_iff_mul_le ha, Nat.mul_comm n a] at hhi
  obtain ⟨g, hg⟩ := hd
  have hq : (N - a * n) / h = g := by
    rw [hg]
    exact Nat.mul_div_cancel_left g hh
  have hg0 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · rw [h0, Nat.mul_zero] at hg
      omega
    · exact h0
  have hgle : g ≤ h * g := Nat.le_mul_of_pos_left g hh
  have hback : N - h * g = a * n := by omega
  rw [hq]
  refine ⟨⟨hg0, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · omega
  · omega
  · omega
  · rw [hback]
    exact Nat.dvd_mul_right a n

/-- The change of variables for a fixed modulus `h` and a fixed multiplier `a`. -/
theorem reindex_core (N u v a h : ℕ) (c w : ℕ → ℂ) (hu : 1 ≤ u) (hv : v < N)
    (ha : 0 < a) (hh : 0 < h) :
    ∑ g ∈ Finset.Icc 1 N,
        (if (u ≤ h * g ∧ h * g ≤ v) ∧ a ∣ N - h * g then w g * c ((N - h * g) / a) else 0) =
      ∑ n ∈ Finset.Icc ((N - v + (a - 1)) / a) ((N - u) / a),
        (if h ∣ N - a * n then w ((N - a * n) / h) * c n else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun g => (N - h * g) / a) (fun n => (N - a * n) / h) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter, Finset.mem_Icc] at hg
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact reindex_mem_fwd N u v a h g hv ha hg.2.1.1 hg.2.1.2 hg.2.2
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact reindex_mem_bwd N u v a h n hu hv ha hh hn.1.1 hn.1.2 hn.2
  · intro g hg
    rw [Finset.mem_filter, Finset.mem_Icc] at hg
    have hle : h * g ≤ N := le_trans hg.2.1.2 (le_of_lt hv)
    exact reindex_inv N a h g hh hle hg.2.2
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hhi : n ≤ (N - u) / a := hn.1.2
    rw [Nat.le_div_iff_mul_le ha, Nat.mul_comm n a] at hhi
    have hle : a * n ≤ N := le_trans hhi (Nat.sub_le N u)
    exact reindex_inv N h a n ha hle hn.2
  · intro g hg
    rw [Finset.mem_filter, Finset.mem_Icc] at hg
    have hle : h * g ≤ N := le_trans hg.2.1.2 (le_of_lt hv)
    have h1 : (N - a * ((N - h * g) / a)) / h = g := reindex_inv N a h g hh hle hg.2.2
    exact (congrArg (fun t => w t * c ((N - h * g) / a)) h1).symm

/-- A multiple of a value of `Fc` as a sum over the multipliers, with indicators. -/
theorem reindex_Fc (ε η : ℝ) (N k : ℕ) (c : ℕ → ℂ) (x : ℂ) (m : ℕ) :
    x * Fc ε η N k c m = (1 / ((Vn ε N k : ℝ) : ℂ)) *
      ∑ a ∈ Aset ε N k,
        (if (u0 η N ≤ m ∧ m ≤ v0 η N) ∧ a ∣ N - m then x * c ((N - m) / a) else 0) := by
  unfold Fc
  rw [Gf_eq, Finset.sum_filter]
  by_cases hm : u0 η N ≤ m ∧ m ≤ v0 η N
  · rw [ite_eq_left hm, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hd : a ∣ N - m
    · rw [ite_eq_left hd, ite_eq_left (And.intro hm hd)]
    · have hnd : ¬ ((u0 η N ≤ m ∧ m ≤ v0 η N) ∧ a ∣ N - m) := fun h => hd h.2
      rw [ite_eq_right hd, ite_eq_right hnd, mul_zero]
  · have hz : ∀ a ∈ Aset ε N k,
        (if (u0 η N ≤ m ∧ m ≤ v0 η N) ∧ a ∣ N - m then x * c ((N - m) / a) else 0) = 0 := by
      intro a _
      have hnd : ¬ ((u0 η N ≤ m ∧ m ≤ v0 η N) ∧ a ∣ N - m) := fun h => hm h.1
      rw [ite_eq_right hnd]
    rw [ite_eq_right hm, mul_zero, Finset.sum_eq_zero hz, mul_zero]

/-- The sum over the cofactor `g` of a weight times `Fc` at the multiples of a fixed modulus `h`,
as a sum over the multipliers `a` and the cofactors `n` of `a`. -/
theorem reindex_main (ε η : ℝ) (N k : ℕ) (c : ℕ → ℂ) (hu : 1 ≤ u0 η N) (hv : v0 η N < N)
    (h : ℕ) (hh : 0 < h) (w : ℕ → ℂ) :
    ∑ g ∈ Finset.Icc 1 N, w g * Fc ε η N k c (h * g) =
      (1 / ((Vn ε N k : ℝ) : ℂ)) * ∑ a ∈ Aset ε N k,
        ∑ n ∈ Finset.Icc (nlo η N a) (nhi η N a),
          (if h ∣ N - a * n then w ((N - a * n) / h) * c n else 0) := by
  have h1 : ∀ g ∈ Finset.Icc 1 N, w g * Fc ε η N k c (h * g) =
      (1 / ((Vn ε N k : ℝ) : ℂ)) * ∑ a ∈ Aset ε N k,
        (if (u0 η N ≤ h * g ∧ h * g ≤ v0 η N) ∧ a ∣ N - h * g then
          w g * c ((N - h * g) / a) else 0) :=
    fun g _ => reindex_Fc ε η N k c (w g) (h * g)
  have h2 : ∀ a ∈ Aset ε N k,
      ∑ g ∈ Finset.Icc 1 N,
        (if (u0 η N ≤ h * g ∧ h * g ≤ v0 η N) ∧ a ∣ N - h * g then
          w g * c ((N - h * g) / a) else 0) =
      ∑ n ∈ Finset.Icc (nlo η N a) (nhi η N a),
        (if h ∣ N - a * n then w ((N - a * n) / h) * c n else 0) :=
    fun a ha => reindex_core N (u0 η N) (v0 η N) a h c w hu hv (Aset_pos ha) hh
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl h2]

theorem T1_reindex (ε η : ℝ) (N k : ℕ) (c : ℕ → ℂ) (hu : 1 ≤ u0 η N) (hv : v0 η N < N) :
    T1 ζ N (Fc ε η N k c) = (1 / ((Vn ε N k : ℝ) : ℂ)) *
      ∑ a ∈ Aset ε N k, ∑ d ∈ Finset.Icc 1 (D0 N), nu (zz ζ N) d * S1 ζ η N a d c := by
  have h1 : ∀ d ∈ Finset.Icc 1 (D0 N),
      ∑ g ∈ Finset.Icc 1 N,
        nu (zz ζ N) d * Rz (zz ζ N) g * ((Real.log (g : ℝ)) : ℂ) * Fc ε η N k c (d * g) =
      (1 / ((Vn ε N k : ℝ) : ℂ)) * ∑ a ∈ Aset ε N k, nu (zz ζ N) d * S1 ζ η N a d c := by
    intro d hd
    have hd1 : 0 < d := (Finset.mem_Icc.mp hd).1
    have key : ∑ g ∈ Finset.Icc 1 N,
          Rz (zz ζ N) g * ((Real.log (g : ℝ)) : ℂ) * Fc ε η N k c (d * g) =
        (1 / ((Vn ε N k : ℝ) : ℂ)) * ∑ a ∈ Aset ε N k, S1 ζ η N a d c :=
      reindex_main ε η N k c hu hv d hd1 (fun g => Rz (zz ζ N) g * ((Real.log (g : ℝ)) : ℂ))
    have hfac : ∑ g ∈ Finset.Icc 1 N,
          nu (zz ζ N) d * Rz (zz ζ N) g * ((Real.log (g : ℝ)) : ℂ) * Fc ε η N k c (d * g) =
        nu (zz ζ N) d * ∑ g ∈ Finset.Icc 1 N,
          Rz (zz ζ N) g * ((Real.log (g : ℝ)) : ℂ) * Fc ε η N k c (d * g) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      ring
    rw [hfac, key, mul_left_comm, Finset.mul_sum]
  unfold T1
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]

theorem T2_reindex (ε η : ℝ) (N k : ℕ) (c : ℕ → ℂ) (hu : 1 ≤ u0 η N) (hv : v0 η N < N) :
    T2 ζ N (Fc ε η N k c) = (1 / ((Vn ε N k : ℝ) : ℂ)) *
      ∑ a ∈ Aset ε N k, ∑ d ∈ Finset.Icc 1 (D0 N), ∑ ℓ ∈ Finset.Icc 1 (R0 N),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ) *
          Rz (zz ζ N) (d * ℓ) * S2 ζ η N a (d * ℓ) c := by
  have h1 : ∀ d ∈ Finset.Icc 1 (D0 N), ∀ ℓ ∈ Finset.Icc 1 (R0 N),
      ∑ g ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ) *
          Rz (zz ζ N) (d * ℓ) * Rz (zz ζ N) g * Fc ε η N k c (d * ℓ * g) =
      (1 / ((Vn ε N k : ℝ) : ℂ)) * ∑ a ∈ Aset ε N k,
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ) *
          Rz (zz ζ N) (d * ℓ) * S2 ζ η N a (d * ℓ) c := by
    intro d hd ℓ hl
    have hd1 : 0 < d := (Finset.mem_Icc.mp hd).1
    have hl1 : 0 < ℓ := (Finset.mem_Icc.mp hl).1
    have key : ∑ g ∈ Finset.Icc 1 N, Rz (zz ζ N) g * Fc ε η N k c (d * ℓ * g) =
        (1 / ((Vn ε N k : ℝ) : ℂ)) * ∑ a ∈ Aset ε N k, S2 ζ η N a (d * ℓ) c :=
      reindex_main ε η N k c hu hv (d * ℓ) (Nat.mul_pos hd1 hl1) (fun g => Rz (zz ζ N) g)
    have hfac : ∑ g ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ) *
              Rz (zz ζ N) (d * ℓ) * Rz (zz ζ N) g * Fc ε η N k c (d * ℓ * g) =
        (((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ) * Rz (zz ζ N) (d * ℓ)) *
          ∑ g ∈ Finset.Icc 1 N, Rz (zz ζ N) g * Fc ε η N k c (d * ℓ * g) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      ring
    rw [hfac, key, mul_left_comm, Finset.mul_sum]
  have h2 : ∀ d ∈ Finset.Icc 1 (D0 N),
      ∑ ℓ ∈ Finset.Icc 1 (R0 N), ∑ g ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ) *
          Rz (zz ζ N) (d * ℓ) * Rz (zz ζ N) g * Fc ε η N k c (d * ℓ * g) =
      (1 / ((Vn ε N k : ℝ) : ℂ)) * ∑ a ∈ Aset ε N k, ∑ ℓ ∈ Finset.Icc 1 (R0 N),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ) *
          Rz (zz ζ N) (d * ℓ) * S2 ζ η N a (d * ℓ) c := by
    intro d hd
    rw [Finset.sum_congr rfl (h1 d hd), ← Finset.mul_sum, Finset.sum_comm]
  unfold T2
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, Finset.sum_comm]

end KcSieveInterior
