import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P085

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.SL14.
Source SHA256 a7b689f73ac094e732506b30fe574e514e6300a48ca0746f30cbe3457cf7b753; Git blob 54645080a72d193ff016193767f730d10068cbfb.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! MinBadShift, part SL14: the lemmas of KcThm26.BadB in KcTargetThm26BilinearV2/Minor/Bad/L14.lean
(origin/main) that depend on `H`, forked as in SBase (scale `X`, shift `N : ℤ`, mark range `Bd`).
Inside one fibre the determinant is `-N j₁` for either sign of `N`. -/

namespace KcThm26.BadB.Sh

open scoped BigOperators

variable {ι ζ T K δ : ℝ} {Λ : ℕ → ℝ}
variable {X : ℝ} {N : ℤ} {Bd : ℕ}

-- Inside one fiber the determinant is -N * j1.
theorem L2b_det (N : ℤ) (α x y x' y' : ℕ) (hH : N ≠ 0)
    (h : N ∣ (y : ℤ) - (α : ℤ) * (x : ℤ)) (h' : N ∣ (y' : ℤ) - (α : ℤ) * (x' : ℤ)) :
    (x : ℤ) * (y' : ℤ) - (y : ℤ) * (x' : ℤ) =
      -(N * ((((y : ℤ) - (α : ℤ) * (x : ℤ)) / N) * (x' : ℤ) -
        (x : ℤ) * (((y' : ℤ) - (α : ℤ) * (x' : ℤ)) / N))) := by
  have e1 := Int.mul_ediv_cancel' h
  have e2 := Int.mul_ediv_cancel' h'
  linear_combination (x' : ℤ) * e1 - (x : ℤ) * e2

theorem L2_dvd_J1 {d : ℕ} {detv J1 : ℤ} (hdH : Nat.Coprime d N.natAbs)
    (hdet : detv = -(N * J1)) (hd : (d : ℤ) ∣ detv) : (d : ℤ) ∣ J1 := by
  rw [hdet, dvd_neg] at hd
  exact Int.dvd_of_dvd_mul_right_of_gcd_one hd (by rw [Int.gcd_eq_natAbs]; simpa using hdH)

theorem L2_core (N : ℤ) (α D Y M x y c x' y' c' : ℕ) (hH : N ≠ 0) (hY1 : 1 ≤ Y)
    (hx1 : D * Y * M ≤ x) (hx2 : x ≤ 16 * D * Y * M)
    (hx'1 : D * Y * M ≤ x') (hx'2 : x' ≤ 16 * D * Y * M) (hx0 : x ≠ 0)
    (hfib : N ∣ (y : ℤ) - (α : ℤ) * (x : ℤ))
    (hgcd : Int.gcd (x : ℤ) (((y : ℤ) - (α : ℤ) * (x : ℤ)) / N) = 1)
    (hfib' : N ∣ (y' : ℤ) - (α : ℤ) * (x' : ℤ))
    (hgcd' : Int.gcd (x' : ℤ) (((y' : ℤ) - (α : ℤ) * (x' : ℤ)) / N) = 1)
    (hc0 : c ≠ 0) (hcH : Nat.Coprime c N.natAbs) (hc'x' : c' ∣ x') (hsq' : Squarefree c')
    (hd2D : Nat.gcd c c' < 2 * D)
    (hddet : ((Nat.gcd c c' : ℕ) : ℤ) ∣ (x : ℤ) * (y' : ℤ) - (y : ℤ) * (x' : ℤ))
    (hψ : |((((x : ℤ) * (y' : ℤ) - (y : ℤ) * (x' : ℤ)) / ((Nat.gcd c c' : ℕ) : ℤ) : ℤ) : ℝ) /
      ((N : ℝ) * (Y : ℝ))| < 5) :
    let tp := tupleOf N α ((x, y), c) ((x', y'), c')
    let j₁ : ℤ := ((c / tp.1 : ℕ) : ℤ) * tp.2.2.1
    let x0 : ℕ := ((((y : ℤ) - (α : ℤ) * (x : ℤ)) / N : ZMod x)⁻¹).val
    tp.2.2.1 ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)) ∧
    tp.2.2.2 ∈ Finset.Icc (-((16 + 10 * D * Y : ℕ) : ℤ)) ((16 + 10 * D * Y : ℕ) : ℤ) ∧
    Nat.Coprime tp.2.1 c ∧
    (∀ p ∈ tp.2.1.primeFactors, ¬ ((p : ℤ) ∣ tp.2.2.2 ∧ (p : ℤ) ∣ j₁)) ∧
    (tp.2.1 : ℤ) ∣ tp.2.2.2 * (x : ℤ) + j₁ * (x0 : ℤ) ∧
    (1 : ℝ) / 16 ≤ (tp.2.2.2 : ℝ) + (j₁ : ℝ) * ((x0 : ℝ) / (x : ℝ)) ∧
    (tp.2.2.2 : ℝ) + (j₁ : ℝ) * ((x0 : ℝ) / (x : ℝ)) ≤ 16 := by
  intro tp j₁ x0
  set zz : ℤ := ((y : ℤ) - (α : ℤ) * (x : ℤ)) / N with hzz
  set zz' : ℤ := ((y' : ℤ) - (α : ℤ) * (x' : ℤ)) / N with hzz'
  set d : ℕ := Nat.gcd c c' with hd
  set z₀ : ℤ := (zz * (x0 : ℤ) - 1) / (x : ℤ) with hz₀
  set J1 : ℤ := zz * (x' : ℤ) - (x : ℤ) * zz' with hJ1
  set J0 : ℤ := (x0 : ℤ) * zz' - z₀ * (x' : ℤ) with hJ0
  obtain ⟨hx₀0, hx₀lt, -, -, hid⟩ := L2a_coords x zz (by omega) hgcd
  have hX : (x' : ℤ) = J0 * (x : ℤ) + J1 * (x0 : ℤ) := (hid (x' : ℤ) zz').1
  have hZ : zz' = J0 * zz + J1 * z₀ := (hid (x' : ℤ) zz').2
  have hx0nn : (0 : ℤ) ≤ (x0 : ℤ) := hx₀0
  have hx0lt : (x0 : ℤ) < (x : ℤ) := hx₀lt
  have hdet : (x : ℤ) * (y' : ℤ) - (y : ℤ) * (x' : ℤ) = -(N * J1) :=
    L2b_det N α x y x' y' hH hfib hfib'
  have hdc : d ∣ c := Nat.gcd_dvd_left c c'
  have hdc' : d ∣ c' := Nat.gcd_dvd_right c c'
  have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h => hc0 (Nat.eq_zero_of_gcd_eq_zero_left h))
  have hdH : Nat.Coprime d N.natAbs := Nat.Coprime.coprime_dvd_left hdc hcH
  have hdJ1 : (d : ℤ) ∣ J1 := L2_dvd_J1 hdH hdet hddet
  have htp : tp = (c / d, c' / d, J1 / (d : ℤ), J0) := rfl
  have hj₁ : j₁ = J1 := by
    show ((c / (c / d) : ℕ) : ℤ) * (J1 / (d : ℤ)) = J1
    rw [Nat.div_div_self hdc hc0]
    exact Int.mul_ediv_cancel' hdJ1
  rw [hj₁, htp]
  dsimp only
  clear_value tp j₁ x0 z₀ J0 J1 zz zz' d
  set m : ℤ := J1 / (d : ℤ) with hm
  have hJ1m : J1 = (d : ℤ) * m := (Int.mul_ediv_cancel' hdJ1).symm
  have hdiv : -(N * ((d : ℤ) * m)) / (d : ℤ) = -(N * m) := by
    rw [show -(N * ((d : ℤ) * m)) = (d : ℤ) * (-(N * m)) by ring]
    exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hdpos.ne')
  rw [hdet, hJ1m, hdiv] at hψ
  have hHpos : (N : ℝ) ≠ 0 := by exact_mod_cast hH
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hreal : (((-(N * m)) : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ)) = -((m : ℝ) / (Y : ℝ)) := by
    push_cast
    field_simp
  rw [hreal, abs_neg, abs_div, abs_of_pos hYpos, div_lt_iff₀ hYpos] at hψ
  have hmabs : |m| < 5 * (Y : ℤ) := by
    have h : ((|m| : ℤ) : ℝ) < ((5 * (Y : ℤ) : ℤ) : ℝ) := by
      rw [Int.cast_abs]; push_cast; exact hψ
    exact_mod_cast h
  obtain ⟨hm1, hm2⟩ := abs_lt.mp hmabs
  have hJ1abs : |J1| ≤ 10 * (D : ℤ) * (Y : ℤ) := by
    rw [hJ1m, abs_mul, Nat.abs_cast]
    have h1 : (d : ℤ) ≤ 2 * (D : ℤ) := by exact_mod_cast hd2D.le
    calc (d : ℤ) * |m| ≤ (2 * (D : ℤ)) * (5 * (Y : ℤ)) :=
          mul_le_mul h1 hmabs.le (abs_nonneg m) (by positivity)
      _ = 10 * (D : ℤ) * (Y : ℤ) := by ring
  have hxx' : (x' : ℤ) ≤ 16 * (x : ℤ) := by
    have h : x' ≤ 16 * x :=
      calc x' ≤ 16 * D * Y * M := hx'2
        _ = 16 * (D * Y * M) := by ring
        _ ≤ 16 * x := Nat.mul_le_mul_left 16 hx1
    exact_mod_cast h
  have hx'x : (x : ℤ) ≤ 16 * (x' : ℤ) := by
    have h : x ≤ 16 * x' :=
      calc x ≤ 16 * D * Y * M := hx2
        _ = 16 * (D * Y * M) := by ring
        _ ≤ 16 * x' := Nat.mul_le_mul_left 16 hx'1
    exact_mod_cast h
  have hxpos : (0 : ℤ) < (x : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hx0
  have hx'nn : (0 : ℤ) ≤ (x' : ℤ) := Nat.cast_nonneg _
  have hA : J1 * (x0 : ℤ) ≤ |J1| * (x0 : ℤ) := mul_le_mul_of_nonneg_right (le_abs_self J1) hx0nn
  have hB : -J1 * (x0 : ℤ) ≤ |J1| * (x0 : ℤ) := mul_le_mul_of_nonneg_right (neg_le_abs J1) hx0nn
  have hC : |J1| * (x0 : ℤ) ≤ (10 * (D : ℤ) * (Y : ℤ)) * (x : ℤ) :=
    mul_le_mul hJ1abs hx0lt.le hx0nn (by positivity)
  have hJ0up : J0 * (x : ℤ) ≤ (16 + 10 * (D : ℤ) * (Y : ℤ)) * (x : ℤ) := by linarith
  have hJ0lo : (-(16 + 10 * (D : ℤ) * (Y : ℤ))) * (x : ℤ) ≤ J0 * (x : ℤ) := by linarith
  have hJ0up' := le_of_mul_le_mul_right hJ0up hxpos
  have hJ0lo' := le_of_mul_le_mul_right hJ0lo hxpos
  have hc'eq : d * (c' / d) = c' := Nat.mul_div_cancel' hdc'
  have hceq : d * (c / d) = c := Nat.mul_div_cancel' hdc
  have hXr : (x' : ℝ) = (J0 : ℝ) * (x : ℝ) + (J1 : ℝ) * (x0 : ℝ) := by
    have h := congrArg (fun t : ℤ => (t : ℝ)) hX
    push_cast at h
    exact h
  have hxr : (0 : ℝ) < (x : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hx0
  have hval : (J0 : ℝ) + (J1 : ℝ) * ((x0 : ℝ) / (x : ℝ)) = (x' : ℝ) / (x : ℝ) := by
    rw [hXr]; field_simp
  have hxx'r : (x' : ℝ) ≤ 16 * (x : ℝ) := by exact_mod_cast hxx'
  have hx'xr : (x : ℝ) ≤ 16 * (x' : ℝ) := by exact_mod_cast hx'x
  refine ⟨Finset.mem_Icc.mpr ⟨hm1.le, hm2.le⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · have h1 : Nat.Coprime d (c' / d) := Nat.coprime_of_squarefree_mul (by rw [hc'eq]; exact hsq')
    have h2 : Nat.Coprime (c / d) (c' / d) := by
      rw [hd]; exact Nat.coprime_div_gcd_div_gcd (by rw [← hd]; exact hdpos)
    have h3 : Nat.Coprime (c' / d) (d * (c / d)) := Nat.Coprime.mul_right h1.symm h2.symm
    rw [hceq] at h3
    exact h3
  · intro p hp ⟨hp0, hp1⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpx' : (p : ℤ) ∣ (x' : ℤ) := by
      rw [hX]; exact dvd_add (dvd_mul_of_dvd_left hp0 _) (dvd_mul_of_dvd_left hp1 _)
    have hpz' : (p : ℤ) ∣ zz' := by
      rw [hZ]; exact dvd_add (dvd_mul_of_dvd_left hp0 _) (dvd_mul_of_dvd_left hp1 _)
    have h := Int.dvd_gcd hpx' hpz'
    rw [hgcd'] at h
    exact hpp.one_lt.ne' (Nat.dvd_one.mp h)
  · rw [← hX]
    exact Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.div_dvd_of_dvd hdc') hc'x')
  · rw [hval, le_div_iff₀ hxr]; linarith
  · rw [hval, div_le_iff₀ hxr]; linarith

theorem L2_inj_core (N : ℤ) (α x y c x₁ y₁ c₁ x₂ y₂ c₂ : ℕ) (hH : N ≠ 0) (hx0 : x ≠ 0)
    (hgcd : Int.gcd (x : ℤ) (((y : ℤ) - (α : ℤ) * (x : ℤ)) / N) = 1)
    (hc0 : c ≠ 0) (hcH : Nat.Coprime c N.natAbs)
    (hfib : N ∣ (y : ℤ) - (α : ℤ) * (x : ℤ))
    (hfib₁ : N ∣ (y₁ : ℤ) - (α : ℤ) * (x₁ : ℤ))
    (hfib₂ : N ∣ (y₂ : ℤ) - (α : ℤ) * (x₂ : ℤ))
    (hddet₁ : ((Nat.gcd c c₁ : ℕ) : ℤ) ∣ (x : ℤ) * (y₁ : ℤ) - (y : ℤ) * (x₁ : ℤ))
    (hddet₂ : ((Nat.gcd c c₂ : ℕ) : ℤ) ∣ (x : ℤ) * (y₂ : ℤ) - (y : ℤ) * (x₂ : ℤ))
    (heq : tupleOf N α ((x, y), c) ((x₁, y₁), c₁) = tupleOf N α ((x, y), c) ((x₂, y₂), c₂)) :
    ((x₁, y₁), c₁) = ((x₂, y₂), c₂) := by
  set zz : ℤ := ((y : ℤ) - (α : ℤ) * (x : ℤ)) / N with hzz
  set zz₁ : ℤ := ((y₁ : ℤ) - (α : ℤ) * (x₁ : ℤ)) / N with hzz₁
  set zz₂ : ℤ := ((y₂ : ℤ) - (α : ℤ) * (x₂ : ℤ)) / N with hzz₂
  set x0 : ℕ := ((zz : ZMod x)⁻¹).val with hx0def
  set z₀ : ℤ := (zz * (x0 : ℤ) - 1) / (x : ℤ) with hz₀
  set d₁ : ℕ := Nat.gcd c c₁ with hd₁
  set d₂ : ℕ := Nat.gcd c c₂ with hd₂
  set J1₁ : ℤ := zz * (x₁ : ℤ) - (x : ℤ) * zz₁ with hJ1₁
  set J1₂ : ℤ := zz * (x₂ : ℤ) - (x : ℤ) * zz₂ with hJ1₂
  set J0₁ : ℤ := (x0 : ℤ) * zz₁ - z₀ * (x₁ : ℤ) with hJ0₁
  set J0₂ : ℤ := (x0 : ℤ) * zz₂ - z₀ * (x₂ : ℤ) with hJ0₂
  have ht₁ : tupleOf N α ((x, y), c) ((x₁, y₁), c₁) = (c / d₁, c₁ / d₁, J1₁ / (d₁ : ℤ), J0₁) :=
    rfl
  have ht₂ : tupleOf N α ((x, y), c) ((x₂, y₂), c₂) = (c / d₂, c₂ / d₂, J1₂ / (d₂ : ℤ), J0₂) :=
    rfl
  rw [ht₁, ht₂, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at heq
  obtain ⟨hb, ha, hm, hj0⟩ := heq
  have hd₁c : d₁ ∣ c := Nat.gcd_dvd_left c c₁
  have hd₂c : d₂ ∣ c := Nat.gcd_dvd_left c c₂
  have hd₁c₁ : d₁ ∣ c₁ := Nat.gcd_dvd_right c c₁
  have hd₂c₂ : d₂ ∣ c₂ := Nat.gcd_dvd_right c c₂
  have hdd : d₁ = d₂ := by
    have e₁ := Nat.div_div_self hd₁c hc0
    have e₂ := Nat.div_div_self hd₂c hc0
    rw [hb] at e₁
    exact e₁.symm.trans e₂
  have hc12 : c₁ = c₂ := by
    calc c₁ = d₁ * (c₁ / d₁) := (Nat.mul_div_cancel' hd₁c₁).symm
      _ = d₂ * (c₂ / d₂) := by rw [ha, hdd]
      _ = c₂ := Nat.mul_div_cancel' hd₂c₂
  have hdet₁ : (x : ℤ) * (y₁ : ℤ) - (y : ℤ) * (x₁ : ℤ) = -(N * J1₁) :=
    L2b_det N α x y x₁ y₁ hH hfib hfib₁
  have hdet₂ : (x : ℤ) * (y₂ : ℤ) - (y : ℤ) * (x₂ : ℤ) = -(N * J1₂) :=
    L2b_det N α x y x₂ y₂ hH hfib hfib₂
  have hdJ₁ : (d₁ : ℤ) ∣ J1₁ :=
    L2_dvd_J1 (Nat.Coprime.coprime_dvd_left hd₁c hcH) hdet₁ hddet₁
  have hdJ₂ : (d₂ : ℤ) ∣ J1₂ :=
    L2_dvd_J1 (Nat.Coprime.coprime_dvd_left hd₂c hcH) hdet₂ hddet₂
  have hJ12 : J1₁ = J1₂ := by
    calc J1₁ = (d₁ : ℤ) * (J1₁ / (d₁ : ℤ)) := (Int.mul_ediv_cancel' hdJ₁).symm
      _ = (d₂ : ℤ) * (J1₂ / (d₂ : ℤ)) := by rw [hm, hdd]
      _ = J1₂ := Int.mul_ediv_cancel' hdJ₂
  obtain ⟨-, -, -, -, hid⟩ := L2a_coords x zz (by omega) hgcd
  have hX₁ : (x₁ : ℤ) = J0₁ * (x : ℤ) + J1₁ * (x0 : ℤ) := (hid (x₁ : ℤ) zz₁).1
  have hZ₁ : zz₁ = J0₁ * zz + J1₁ * z₀ := (hid (x₁ : ℤ) zz₁).2
  have hX₂ : (x₂ : ℤ) = J0₂ * (x : ℤ) + J1₂ * (x0 : ℤ) := (hid (x₂ : ℤ) zz₂).1
  have hZ₂ : zz₂ = J0₂ * zz + J1₂ * z₀ := (hid (x₂ : ℤ) zz₂).2
  have e₁ : N * zz₁ = (y₁ : ℤ) - (α : ℤ) * (x₁ : ℤ) := Int.mul_ediv_cancel' hfib₁
  have e₂ : N * zz₂ = (y₂ : ℤ) - (α : ℤ) * (x₂ : ℤ) := Int.mul_ediv_cancel' hfib₂
  clear_value J0₁ J0₂ J1₁ J1₂ d₁ d₂ z₀ x0 zz zz₁ zz₂
  have hx12i : (x₁ : ℤ) = (x₂ : ℤ) := by rw [hX₁, hX₂, hj0, hJ12]
  have hz12 : zz₁ = zz₂ := by rw [hZ₁, hZ₂, hj0, hJ12]
  have hx12 : x₁ = x₂ := by exact_mod_cast hx12i
  have hy12i : (y₁ : ℤ) = (y₂ : ℤ) := by
    rw [hz12] at e₁
    rw [hx12i] at e₁
    linarith
  have hy12 : y₁ = y₂ := by exact_mod_cast hy12i
  rw [hx12, hy12, hc12]

open Classical in
theorem L2c_tuple_props {k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ X) (hN : N ≠ 0) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hM1 : 1 ≤ M)
    (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0) :
    let L := Real.log X
    let z := Real.exp (L ^ ζ)
    let J := ⌊L ^ ι⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 Bd).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
    let I_N := Finset.Ioc N₁ N₂
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if N ∣ t then
        ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      N ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N) = 1
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
      (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
    let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
    let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
      ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
    let goodState := fun (c : ℕ) (r : ℝ) =>
      (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
      (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := Λ i_star
        let Z_set := (Finset.Icc 1 Bd).filter (isProdOn (I.erase i_star))
        let T_set := (Finset.Icc 1 Bd).filter (isProdOn (Jp \ I))
        let V_out := ∏ j ∈ Jp \ I, V_j j
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range N.natAbs) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    MHs X k Λ Jp T K →
    ∀ α : ℕ, ∀ u ∈ S_fiber α, ∀ u' ∈ S_fiber α, K_T u u' ≠ 0 →
      let tp := tupleOf N α u u'
      let j₁ : ℤ := ((u.2 / tp.1 : ℕ) : ℤ) * tp.2.2.1
      tp.1 ∈ Bset u.2 ∧ tp.2.1 ∈ A_Y ∧
      tp.2.2.1 ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)) ∧
      tp.2.2.2 ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ) ∧
      Nat.Coprime tp.2.1 u.2 ∧
      (∀ p ∈ tp.2.1.primeFactors, ¬ ((p : ℤ) ∣ tp.2.2.2 ∧ (p : ℤ) ∣ j₁)) ∧
      (tp.2.1 : ℤ) ∣ tp.2.2.2 * (u.1.1 : ℤ) + j₁ * (x0f α u.1 : ℤ) ∧
      (1 : ℝ) / 16 ≤ (tp.2.2.2 : ℝ) + (j₁ : ℝ) * r_fib α u.1 ∧
      (tp.2.2.2 : ℝ) + (j₁ : ℝ) * r_fib α u.1 ≤ 16 := by
  intro L z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
    hJp α u hu u' hu' hK tp j₁
  have hJc : Jp.card = k := hJp.card
  obtain ⟨huB, ⟨hfib, hgcd⟩, -, hx0, -, hcP⟩ := L2_memS hu
  obtain ⟨hu'B, ⟨hfib', hgcd'⟩, hc'x', -, -, hc'P⟩ := L2_memS hu'
  obtain ⟨hsq, hcH, -⟩ := prodCard_props (m := J + 1) (c := u.2) hH hk hJp.sp2 hJp.lo hJc hcP
  obtain ⟨hsq', -, -⟩ := prodCard_props (m := J + 1) (c := u'.2) hH hk hJp.sp2 hJp.lo hJc hc'P
  have hK' := hK
  simp only [K_T] at hK'
  rw [ite_ne_right_iff] at hK'
  obtain ⟨⟨hb, ha, hdD, hd2D, hddet⟩, hK2⟩ := hK'
  have hK3 := right_ne_zero_of_mul hK2
  simp only [H_min] at hK3
  rw [ite_ne_right_iff] at hK3
  obtain ⟨-, hK4⟩ := hK3
  have hK5 := left_ne_zero_of_mul hK4
  rw [Complex.ofReal_ne_zero] at hK5
  have hψ5 : |((((u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)) /
      ((Nat.gcd u.2 u'.2 : ℕ) : ℤ) : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ))| < 5 := by
    by_contra hcon
    exact hK5 (hψ0 _ (not_lt.mp hcon))
  obtain ⟨hxI, -⟩ := Finset.mem_product.mp huB
  obtain ⟨hx'I, -⟩ := Finset.mem_product.mp hu'B
  obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hxI
  obtain ⟨hx'1, hx'2⟩ := Finset.mem_Icc.mp hx'I
  have hc0 : u.2 ≠ 0 := hsq.ne_zero
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := L2_core N α D Y M u.1.1 u.1.2 u.2 u'.1.1 u'.1.2 u'.2
    hN hY1 hx1 hx2 hx'1 hx'2 hx0 hfib hgcd hfib' hgcd' hc0 hcH hc'x'
    hsq' hd2D hddet hψ5
  refine ⟨?_, ha, h1, h2, h3, h4, h5, h6, h7⟩
  have hdc : Nat.gcd u.2 u'.2 ∣ u.2 := Nat.gcd_dvd_left _ _
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdc, hc0⟩, hb, ?_, ?_⟩
  · show D ≤ u.2 / (u.2 / Nat.gcd u.2 u'.2)
    rw [Nat.div_div_self hdc hc0]
    exact hdD
  · show u.2 / (u.2 / Nat.gcd u.2 u'.2) < 2 * D
    rw [Nat.div_div_self hdc hc0]
    exact hd2D

open Classical in
theorem L2d_tuple_inj {k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ X) (hN : N ≠ 0) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hM1 : 1 ≤ M) :
    let L := Real.log X
    let z := Real.exp (L ^ ζ)
    let J := ⌊L ^ ι⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 Bd).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
    let I_N := Finset.Ioc N₁ N₂
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if N ∣ t then
        ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      N ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N) = 1
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
      (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
    let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
    let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
      ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
    let goodState := fun (c : ℕ) (r : ℝ) =>
      (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
      (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := Λ i_star
        let Z_set := (Finset.Icc 1 Bd).filter (isProdOn (I.erase i_star))
        let T_set := (Finset.Icc 1 Bd).filter (isProdOn (Jp \ I))
        let V_out := ∏ j ∈ Jp \ I, V_j j
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range N.natAbs) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    MHs X k Λ Jp T K →
    ∀ α : ℕ, ∀ u ∈ S_fiber α, ∀ u₁ ∈ S_fiber α, ∀ u₂ ∈ S_fiber α,
      K_T u u₁ ≠ 0 → K_T u u₂ ≠ 0 → tupleOf N α u u₁ = tupleOf N α u u₂ → u₁ = u₂ := by
  intro L z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
    hJp α u hu u₁ hu₁ u₂ hu₂ hK₁ hK₂ heq
  have hJc : Jp.card = k := hJp.card
  obtain ⟨-, ⟨hfib, hgcd⟩, -, hx0, -, hcP⟩ := L2_memS hu
  obtain ⟨-, ⟨hfib₁, -⟩, -, -, -, -⟩ := L2_memS hu₁
  obtain ⟨-, ⟨hfib₂, -⟩, -, -, -, -⟩ := L2_memS hu₂
  obtain ⟨hsq, hcH, -⟩ := prodCard_props (m := J + 1) (c := u.2) hH hk hJp.sp2 hJp.lo hJc hcP
  have hK₁' := hK₁
  simp only [K_T] at hK₁'
  rw [ite_ne_right_iff] at hK₁'
  obtain ⟨⟨-, -, -, -, hddet₁⟩, -⟩ := hK₁'
  have hK₂' := hK₂
  simp only [K_T] at hK₂'
  rw [ite_ne_right_iff] at hK₂'
  obtain ⟨⟨-, -, -, -, hddet₂⟩, -⟩ := hK₂'
  exact L2_inj_core N α u.1.1 u.1.2 u.2 u₁.1.1 u₁.1.2 u₁.2 u₂.1.1 u₂.1.2 u₂.2
    hN hx0 hgcd hsq.ne_zero hcH hfib hfib₁ hfib₂ hddet₁ hddet₂ heq

/-! Region L3 -/

-- The minor-arc kernel at a general t, bounded by the diagonal indicator plus the
-- major-arc volume 16 L^(3 A0) / Y.
theorem L3_core {Y : ℕ} {L A₀ : ℝ} {ψ : ℝ → ℝ} (hH : N ≠ 0) (hY : 1 ≤ Y)
    (hL : 1 ≤ L) (hA₀ : 0 < A₀) (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) (t : ℤ) (a b : ℕ) :
    ‖(if N ∣ t then
        ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict
            (Set.Icc (0 : ℝ) 1 \ {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
              ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
                Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}))
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0)‖ ≤
      (if t = N * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0) +
        16 * L ^ (3 * A₀) / (Y : ℝ) := by
  have hL0 : 0 ≤ L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hP1 : 1 ≤ L ^ A₀ := Real.one_le_rpow hL hA₀.le
  have hδ : 0 ≤ 2 * L ^ A₀ / (Y : ℝ) := by positivity
  obtain ⟨hMmeas, hMsub, hMvol⟩ :=
    major_arc_measurable_and_vol ⌊L ^ A₀⌋₊ (2 * L ^ A₀ / (Y : ℝ)) hδ
  have hQ0 : (0 : ℝ) ≤ (⌊L ^ A₀⌋₊ : ℝ) := Nat.cast_nonneg _
  have hQ : (⌊L ^ A₀⌋₊ : ℝ) ≤ L ^ A₀ := Nat.floor_le (by linarith)
  have hV0 : 0 ≤ (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) * (2 * (2 * L ^ A₀ / (Y : ℝ))) := by
    positivity
  have hR0 : 0 ≤ 16 * L ^ (3 * A₀) / (Y : ℝ) := by positivity
  have hVle : (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) * (2 * (2 * L ^ A₀ / (Y : ℝ))) ≤
      16 * L ^ (3 * A₀) / (Y : ℝ) := by
    have h3 : L ^ (3 * A₀) = (L ^ A₀) ^ 3 := by
      rw [show (3 : ℝ) * A₀ = A₀ * ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hL0,
        Real.rpow_natCast]
    rw [h3]
    have e1 : (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) * (2 * (2 * L ^ A₀ / (Y : ℝ))) =
        ((⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) * (4 * L ^ A₀)) / (Y : ℝ) := by ring
    rw [e1]
    apply div_le_div_of_nonneg_right _ hYpos.le
    have hA : (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) ≤ L ^ A₀ * (4 * L ^ A₀) :=
      mul_le_mul hQ (by linarith) (by positivity) (by linarith)
    have hB := mul_le_mul_of_nonneg_right hA (show 0 ≤ 4 * L ^ A₀ by linarith)
    nlinarith [hB]
  by_cases hHt : N ∣ t
  swap
  · rw [ite_eq_right hHt, norm_zero]
    exact add_nonneg (by split_ifs <;> norm_num) hR0
  rw [ite_eq_left hHt]
  obtain ⟨w, rfl⟩ := hHt
  have hH0 : N ≠ 0 := hH
  rw [Int.mul_ediv_cancel_left _ hH0]
  refine le_trans (L3_split_bound hMmeas hMsub hV0 hMvol _ (hψ01 _).1 (hψ01 _).2
    (w - (b : ℤ) + (a : ℤ))) ?_
  apply add_le_add _ hVle
  apply L3_ite_le
  intro h1
  rw [show w = (b : ℤ) - (a : ℤ) by linarith]

-- Kernel coefficient times the minor-arc kernel at t = detv / d, bounded by kb.
theorem L3_kernel_aux {Y J k D d a b : ℕ} {L A₀ V : ℝ} {η ψ : ℝ → ℝ} (hH : N ≠ 0)
    (hY : 1 ≤ Y) (hL : 1 ≤ L) (hA₀ : 0 < A₀) (hV : 0 < V) (hD : D ≤ d) (hd1 : 1 ≤ d)
    (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    (detv j₁ : ℤ) (hdet : detv = -(N * j₁)) (hdvd : (d : ℤ) ∣ detv) :
    ‖(((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
        (if N ∣ detv / (d : ℤ) then
          ((ψ (((detv / (d : ℤ) : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
            MeasureTheory.integral (MeasureTheory.volume.restrict
              (Set.Icc (0 : ℝ) 1 \ {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
                ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
                  Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}))
              (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                (((detv / (d : ℤ) / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
        else 0)‖ ≤
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if j₁ / (d : ℤ) = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) +
          16 * L ^ (3 * A₀) / (Y : ℝ)) := by
  have hJV : 0 < ((J + 1 : ℝ) ^ k) * V := by positivity
  have hc0 : 0 ≤ (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hDd : (D : ℝ) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hdpos]; exact_mod_cast hD
  have hDd0 : 0 ≤ (D : ℝ) / (d : ℝ) := by positivity
  have hcoef0 : 0 ≤ (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
      η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hc0 hDd0) (hη01 _).1) (hη01 _).1
  have hcoef1 : (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
      η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) ≤ (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) := by
    have a1 := mul_le_mul_of_nonneg_left hDd hc0
    have a2 := mul_le_mul a1 (hη01 ((a : ℝ) / (Y : ℝ))).2 (hη01 _).1
      (by rw [mul_one]; exact hc0)
    have a3 := mul_le_mul a2 (hη01 ((b : ℝ) / (Y : ℝ))).2 (hη01 _).1
      (by rw [mul_one, mul_one]; exact hc0)
    simpa only [mul_one] using a3
  have hHm := L3_core (ψ := ψ) hH hY hL hA₀ hψ01 (detv / (d : ℤ)) a b
  have hR : (if detv / (d : ℤ) = N * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0) ≤
      (if j₁ / (d : ℤ) = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) := by
    apply L3_ite_le
    intro ht
    have hH0 : N ≠ 0 := hH
    have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hdd : (d : ℤ) * (detv / (d : ℤ)) = detv := Int.mul_ediv_cancel' hdvd
    rw [ht, hdet] at hdd
    have hj : j₁ = (d : ℤ) * ((a : ℤ) - (b : ℤ)) := by
      have h0 : N * (j₁ - (d : ℤ) * ((a : ℤ) - (b : ℤ))) = 0 := by
        linear_combination hdd
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hH0
      · linarith
    rw [hj, Int.mul_ediv_cancel_left _ hd0]
  have hcast : (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) =
      Complex.ofReal ((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
  rw [hcast, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcoef0]
  calc _ ≤ (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if detv / (d : ℤ) = N * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0) +
          16 * L ^ (3 * A₀) / (Y : ℝ)) :=
        mul_le_mul hcoef1 hHm (norm_nonneg _) hc0
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hR]) hc0

-- Summing the kernel bound over the window |m| ≤ 5Y, using (10 Y + 1) / Y ≤ 11.
theorem L3_sum_aux {Y J k : ℕ} {L A₀ V : ℝ} (hY : 1 ≤ Y) (hL : 0 ≤ L) (hV : 0 < V)
    (b a : ℕ) :
    ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)),
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ)) ≤
      (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) := by
  have hJV : 0 < ((J + 1 : ℝ) ^ k) * V := by positivity
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hY1' : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hLp : 0 ≤ L ^ (3 * A₀) := Real.rpow_nonneg hL _
  have hcard : ((Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ))).card : ℝ) = 10 * (Y : ℝ) + 1 := by
    rw [Int.card_Icc]
    have h : (5 * (Y : ℤ) + 1 - -(5 * (Y : ℤ))).toNat = 10 * Y + 1 := by omega
    rw [h]; norm_num
  have hind : (∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)),
      (if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0)) ≤ 1 := by
    rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  have hg : (10 * (Y : ℝ) + 1) * (16 * L ^ (3 * A₀) / (Y : ℝ)) ≤ 176 * L ^ (3 * A₀) := by
    rw [mul_div_assoc', div_le_iff₀ hYpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hY1') hLp]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
    div_eq_mul_one_div (1 + 176 * L ^ (3 * A₀)), mul_comm (1 + 176 * L ^ (3 * A₀))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

open Classical in
theorem L3b_KT_le_kb {k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ X) (hN : N ≠ 0) (hk : 1 ≤ k) (hA₀ : 0 < A₀) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hM1 : 1 ≤ M)
    (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) :
    let L := Real.log X
    let z := Real.exp (L ^ ζ)
    let J := ⌊L ^ ι⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 Bd).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
    let I_N := Finset.Ioc N₁ N₂
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if N ∣ t then
        ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      N ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N) = 1
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
      (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
    let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
    let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
      ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
    let goodState := fun (c : ℕ) (r : ℝ) =>
      (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
      (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := Λ i_star
        let Z_set := (Finset.Icc 1 Bd).filter (isProdOn (I.erase i_star))
        let T_set := (Finset.Icc 1 Bd).filter (isProdOn (Jp \ I))
        let V_out := ∏ j ∈ Jp \ I, V_j j
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range N.natAbs) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    MHs X k Λ Jp T K → 0 < V →
    ∀ α : ℕ, ∀ u ∈ S_fiber α, ∀ u' ∈ S_fiber α,
      ‖K_T u u'‖ ≤ kb (tupleOf N α u u').1 (tupleOf N α u u').2.1 (tupleOf N α u u').2.2.1 := by
  intro L z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
    hJp hV α u hu u' hu'
  have hL1 : (1 : ℝ) ≤ L := (one_lt_log_of_four_le hH).le
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hfib : ∀ w ∈ S_fiber α, N ∣ (w.1.2 : ℤ) - (α : ℤ) * (w.1.1 : ℤ) := by
    intro w hw
    simp only [S_fiber, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hw
    obtain ⟨v, ⟨_, hv1, _⟩, c, _, rfl⟩ := hw
    exact hv1
  have e1 : N * (((u.1.2 : ℤ) - (α : ℤ) * (u.1.1 : ℤ)) / N) =
      (u.1.2 : ℤ) - (α : ℤ) * (u.1.1 : ℤ) := Int.mul_ediv_cancel' (hfib u hu)
  have e2 : N * (((u'.1.2 : ℤ) - (α : ℤ) * (u'.1.1 : ℤ)) / N) =
      (u'.1.2 : ℤ) - (α : ℤ) * (u'.1.1 : ℤ) := Int.mul_ediv_cancel' (hfib u' hu')
  have hdet : (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ) =
      -(N * ((((u.1.2 : ℤ) - (α : ℤ) * (u.1.1 : ℤ)) / N) * (u'.1.1 : ℤ) -
        (u.1.1 : ℤ) * (((u'.1.2 : ℤ) - (α : ℤ) * (u'.1.1 : ℤ)) / N))) := by
    linear_combination (u'.1.1 : ℤ) * e1 - (u.1.1 : ℤ) * e2
  show ‖K_T u u'‖ ≤ kb (u.2 / Nat.gcd u.2 u'.2) (u'.2 / Nat.gcd u.2 u'.2)
    (((((u.1.2 : ℤ) - (α : ℤ) * (u.1.1 : ℤ)) / N) * (u'.1.1 : ℤ) -
        (u.1.1 : ℤ) * (((u'.1.2 : ℤ) - (α : ℤ) * (u'.1.1 : ℤ)) / N)) /
      ((Nat.gcd u.2 u'.2 : ℕ) : ℤ))
  simp only [K_T]
  split_ifs with hc
  · obtain ⟨_, _, hDd, _, hddvd⟩ := hc
    exact L3_kernel_aux (by omega) hY1 hL1 hA₀ hV hDd (le_trans hD1 hDd) hη01 hψ01 _ _
      hdet hddvd
  · rw [norm_zero]
    exact mul_nonneg (by positivity) (add_nonneg (by split_ifs <;> norm_num)
      (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hL0 _)) hYpos.le))

open Classical in
theorem L3c_sum_kb {k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hA₀ : 0 < A₀) (hH : 4 ≤ X) (hY1 : 1 ≤ Y) :
    let L := Real.log X
    let z := Real.exp (L ^ ζ)
    let J := ⌊L ^ ι⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 Bd).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
    let I_N := Finset.Ioc N₁ N₂
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if N ∣ t then
        ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      N ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N) = 1
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
      (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
    let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
    let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
      ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
    let goodState := fun (c : ℕ) (r : ℝ) =>
      (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
      (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := Λ i_star
        let Z_set := (Finset.Icc 1 Bd).filter (isProdOn (I.erase i_star))
        let T_set := (Finset.Icc 1 Bd).filter (isProdOn (Jp \ I))
        let V_out := ∏ j ∈ Jp \ I, V_j j
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range N.natAbs) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    0 < V → ∀ b a : ℕ,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), kb b a m ≤
        (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) := by
  intro L z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
    hV b a
  have hL0 : (0 : ℝ) ≤ L := (one_lt_log_of_four_le hH).le.trans' zero_le_one
  exact L3_sum_aux hY1 hL0 hV b a

/-! Region L4 -/

-- Abstract form of the reindexing: per base point, bound the row by the injective image of
-- the tuple map, then swap the base-point sums inside the tuple sums.
open Classical in
theorem L4_abstract
    (S : ℕ → Finset ((ℕ × ℕ) × ℕ)) (BD : Finset (ℕ × ℕ)) (Cs : Finset ℕ)
    (Bs : ℕ → Finset ℕ) (AY : Finset ℕ) (Im Ij : Finset ℤ)
    (kb : ℕ → ℕ → ℤ → ℝ) (P : ℕ → ℕ → ℤ → ℤ → ℕ × (ℕ × ℕ) → Prop)
    (Nc : ℕ → ℕ → ℤ → ℤ → ℕ)
    (K : (ℕ × ℕ) × ℕ → (ℕ × ℕ) × ℕ → ℂ)
    (tup : ℕ → (ℕ × ℕ) × ℕ → (ℕ × ℕ) × ℕ → ℕ × ℕ × ℤ × ℤ)
    (w : ℕ → (ℕ × ℕ) × ℕ → ℝ)
    (hS : ∀ α ∈ Finset.range N.natAbs, ∀ u ∈ S α, u.1 ∈ BD ∧ u.2 ∈ Cs)
    (hw1 : ∀ α u, w α u ≤ 1)
    (hkb : ∀ b a m, 0 ≤ kb b a m)
    (hK : ∀ α ∈ Finset.range N.natAbs, ∀ u ∈ S α, ∀ u' ∈ S α,
      ‖K u u'‖ ≤ kb (tup α u u').1 (tup α u u').2.1 (tup α u u').2.2.1)
    (hinj : ∀ α ∈ Finset.range N.natAbs, ∀ u ∈ S α, ∀ u₁ ∈ S α, ∀ u₂ ∈ S α,
      K u u₁ ≠ 0 → K u u₂ ≠ 0 → tup α u u₁ = tup α u u₂ → u₁ = u₂)
    (hprops : ∀ α ∈ Finset.range N.natAbs, ∀ u ∈ S α, w α u ≠ 0 → ∀ u' ∈ S α, K u u' ≠ 0 →
      (tup α u u').1 ∈ Bs u.2 ∧ (tup α u u').2.1 ∈ AY ∧ (tup α u u').2.2.1 ∈ Im ∧
      (tup α u u').2.2.2 ∈ Ij ∧
      P u.2 (tup α u u').2.1 (((u.2 / (tup α u u').1 : ℕ) : ℤ) * (tup α u u').2.2.1)
        (tup α u u').2.2.2 (α, u.1))
    (hNc : ∀ c a j₁ j₀, ∀ T : Finset (ℕ × (ℕ × ℕ)), T ⊆ Finset.range N.natAbs ×ˢ BD →
      (∀ t ∈ T, P c a j₁ j₀ t) → T.card ≤ Nc c a j₁ j₀) :
    ∑ α ∈ Finset.range N.natAbs, ∑ u ∈ S α, w α u * ∑ u' ∈ S α, ‖K u u'‖ ≤
      ∑ c ∈ Cs, ∑ b ∈ Bs c, ∑ a ∈ AY, ∑ m ∈ Im, ∑ j₀ ∈ Ij,
        kb b a m * (Nc c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → (ℕ × ℕ) × ℕ → ℝ, F = fun α u =>
      ∑ b ∈ Bs u.2, ∑ a ∈ AY, ∑ m ∈ Im, ∑ j₀ ∈ Ij,
        kb b a m * (if P u.2 a (((u.2 / b : ℕ) : ℤ) * m) j₀ (α, u.1) then (1 : ℝ) else 0) :=
    ⟨_, rfl⟩
  have hF0 : ∀ α u, 0 ≤ F α u := by
    intro α u
    rw [hF]
    apply Finset.sum_nonneg; intro b _
    apply Finset.sum_nonneg; intro a _
    apply Finset.sum_nonneg; intro m _
    apply Finset.sum_nonneg; intro j₀ _
    apply mul_nonneg (hkb b a m)
    split_ifs <;> norm_num
  -- one base point
  have hA : ∀ α ∈ Finset.range N.natAbs, ∀ u ∈ S α, w α u * ∑ u' ∈ S α, ‖K u u'‖ ≤ F α u := by
    intro α hα u hu
    by_cases hw : w α u = 0
    · rw [hw, zero_mul]; exact hF0 α u
    have hsum0 : 0 ≤ ∑ u' ∈ S α, ‖K u u'‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    calc w α u * ∑ u' ∈ S α, ‖K u u'‖ ≤ ∑ u' ∈ S α, ‖K u u'‖ :=
          mul_le_of_le_one_left hsum0 (hw1 α u)
      _ = ∑ u' ∈ (S α).filter (fun u' => K u u' ≠ 0), ‖K u u'‖ := by
          refine (Finset.sum_filter_of_ne ?_).symm
          intro u' _ h h'
          exact h (by rw [h', norm_zero])
      _ ≤ ∑ u' ∈ (S α).filter (fun u' => K u u' ≠ 0),
            kb (tup α u u').1 (tup α u u').2.1 (tup α u u').2.2.1 := by
          apply Finset.sum_le_sum
          intro u' hu'
          exact hK α hα u hu u' (Finset.mem_filter.mp hu').1
      _ = ∑ t ∈ ((S α).filter (fun u' => K u u' ≠ 0)).image (tup α u),
            kb t.1 t.2.1 t.2.2.1 := by
          rw [Finset.sum_image]
          intro u₁ hu₁ u₂ hu₂ h
          rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
          exact hinj α hα u hu u₁ hu₁.1 u₂ hu₂.1 hu₁.2 hu₂.2 h
      _ = ∑ t ∈ ((S α).filter (fun u' => K u u' ≠ 0)).image (tup α u),
            kb t.1 t.2.1 t.2.2.1 *
              (if P u.2 t.2.1 (((u.2 / t.1 : ℕ) : ℤ) * t.2.2.1) t.2.2.2 (α, u.1)
                then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro t ht
          obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp ht
          rw [Finset.mem_filter] at hu'
          have hP := (hprops α hα u hu hw u' hu'.1 hu'.2).2.2.2.2
          simp only [hP, ↓reduceIte, mul_one]
      _ ≤ ∑ t ∈ Bs u.2 ×ˢ (AY ×ˢ (Im ×ˢ Ij)),
            kb t.1 t.2.1 t.2.2.1 *
              (if P u.2 t.2.1 (((u.2 / t.1 : ℕ) : ℤ) * t.2.2.1) t.2.2.2 (α, u.1)
                then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro t ht
            obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp ht
            rw [Finset.mem_filter] at hu'
            obtain ⟨h1, h2, h3, h4, -⟩ := hprops α hα u hu hw u' hu'.1 hu'.2
            simp only [Finset.mem_product]
            exact ⟨h1, h2, h3, h4⟩
          · intro t _ _
            apply mul_nonneg (hkb _ _ _)
            split_ifs <;> norm_num
      _ = F α u := by
          rw [hF]
          simp only [Finset.sum_product]
  -- all base points
  calc ∑ α ∈ Finset.range N.natAbs, ∑ u ∈ S α, w α u * ∑ u' ∈ S α, ‖K u u'‖
      ≤ ∑ α ∈ Finset.range N.natAbs, ∑ u ∈ S α, F α u := by
        apply Finset.sum_le_sum; intro α hα
        apply Finset.sum_le_sum; intro u hu
        exact hA α hα u hu
    _ ≤ ∑ α ∈ Finset.range N.natAbs, ∑ u ∈ BD ×ˢ Cs, F α u := by
        apply Finset.sum_le_sum; intro α hα
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro u hu
          obtain ⟨h1, h2⟩ := hS α hα u hu
          exact Finset.mem_product.mpr ⟨h1, h2⟩
        · intro u _ _; exact hF0 α u
    _ = ∑ t ∈ Finset.range N.natAbs ×ˢ BD, ∑ c ∈ Cs, F t.1 (t.2, c) := by
        simp only [Finset.sum_product]
    _ = ∑ c ∈ Cs, ∑ b ∈ Bs c, ∑ a ∈ AY, ∑ m ∈ Im, ∑ j₀ ∈ Ij,
          kb b a m * ∑ t ∈ Finset.range N.natAbs ×ˢ BD,
            (if P c a (((c / b : ℕ) : ℤ) * m) j₀ t then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        simp only [hF, Prod.mk.eta]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j₀ _
        rw [Finset.mul_sum]
    _ ≤ _ := by
        apply Finset.sum_le_sum; intro c _
        apply Finset.sum_le_sum; intro b _
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro m _
        apply Finset.sum_le_sum; intro j₀ _
        apply mul_le_mul_of_nonneg_left _ (hkb b a m)
        rw [Finset.sum_boole]
        exact_mod_cast hNc c a _ j₀ _ (Finset.filter_subset _ _)
          (fun t ht => (Finset.mem_filter.mp ht).2)

open Classical in
theorem L4_reindex {k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ X) (hN : N ≠ 0) (hk : 1 ≤ k) (hA₀ : 0 < A₀) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hM1 : 1 ≤ M)
    (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) :
    let L := Real.log X
    let z := Real.exp (L ^ ζ)
    let J := ⌊L ^ ι⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 Bd).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
    let I_N := Finset.Ioc N₁ N₂
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if N ∣ t then
        ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      N ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N) = 1
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
      (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
    let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
    let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
      ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
    let goodState := fun (c : ℕ) (r : ℝ) =>
      (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
      (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := Λ i_star
        let Z_set := (Finset.Icc 1 Bd).filter (isProdOn (I.erase i_star))
        let T_set := (Finset.Icc 1 Bd).filter (isProdOn (Jp \ I))
        let V_out := ∏ j ∈ Jp \ I, V_j j
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range N.natAbs) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    MHs X k Λ Jp T K → 0 < V →
    ∀ w : ℕ → ((ℕ × ℕ) × ℕ) → ℝ, (∀ α u, 0 ≤ w α u) → (∀ α u, w α u ≤ 1) →
      (∀ α u, w α u ≠ 0 →
        (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N ∧ ¬ goodState u.2 (r_fib α u.1)) →
      κ_J * ∑ α ∈ Finset.range N.natAbs, ∑ u ∈ S_fiber α, w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖ ≤ RS := by
  intro L z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS _NBc
    hJp hV w _hw0 hw1 hwp
  have h2c := L2c_tuple_props (X := X) (N := N) (Bd := Bd) (ι := ι) (ζ := ζ) (A₀ := A₀) (η := η) (ψ := ψ) (Jp := Jp) (M := M)
    (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (G := G) hH hN hk hY1 hD1 hM1 hψ0 hJp
  have h2d := L2d_tuple_inj (X := X) (N := N) (Bd := Bd) (ι := ι) (ζ := ζ) (A₀ := A₀) (η := η) (ψ := ψ) (Jp := Jp) (M := M)
    (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (G := G) hH hN hk hY1 hD1 hM1 hJp
  have h3b := L3b_KT_le_kb (X := X) (N := N) (Bd := Bd) (ι := ι) (ζ := ζ) (A₀ := A₀) (η := η) (ψ := ψ) (Jp := Jp) (M := M)
    (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (G := G) hH hN hk hA₀ hY1 hD1 hM1
    hη01 hψ0 hψ01 hJp hV
  have hmem : ∀ α : ℕ, ∀ u ∈ S_fiber α,
      u.1 ∈ B_D ∧ inFiber α u.1 ∧ u.2 ∣ u.1.1 ∧ u.2 ∈ C_set := by
    intro α u hu
    simp only [S_fiber, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Nat.mem_divisors] at hu
    obtain ⟨v, ⟨hvB, hvF⟩, c, ⟨⟨hcv, hv0⟩, hc8, hcP⟩, rfl⟩ := hu
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · exact absurd (Nat.eq_zero_of_zero_dvd (h ▸ hcv)) hv0
      · exact h
    refine ⟨hvB, hvF, hcv, ?_⟩
    simp only [C_set, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hc1, hc8⟩, hcP⟩
  have hκ : 0 ≤ κ_J := by
    simp only [κ_J]
    exact div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hV.le _)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  show κ_J * _ ≤ κ_J * _
  refine mul_le_mul_of_nonneg_left ?_ hκ
  refine L4_abstract S_fiber B_D C_set Bset A_Y (Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)))
    (Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)) kb
    (fun c a j₁ j₀ t => inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)
    Ncount K_T (tupleOf N) w ?_ hw1 ?_ ?_ ?_ ?_ ?_
  · intro α _ u hu
    exact ⟨(hmem α u hu).1, (hmem α u hu).2.2.2⟩
  · intro b a m
    simp only [kb]
    apply mul_nonneg
    · apply div_nonneg zero_le_one
      exact mul_nonneg (pow_nonneg (by positivity) _) hV.le
    · apply add_nonneg
      · split_ifs <;> norm_num
      · exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hL _)) (Nat.cast_nonneg _)
  · intro α _ u hu u' hu'
    exact h3b α u hu u' hu'
  · intro α _ u hu u₁ hu₁ u₂ hu₂ h1 h2 he
    exact h2d α u hu u₁ hu₁ u₂ hu₂ h1 h2 he
  · intro α _ u hu hw u' hu' hK
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h2c α u hu u' hu' hK
    obtain ⟨_, hF, hdvd, _⟩ := hmem α u hu
    exact ⟨h1, h2, h3, h4, hF, hdvd, (hwp α u hw).2.2, h5, h6, h7, h8, h9⟩
  · intro c a j₁ j₀ T hT hP
    exact Finset.card_le_card (fun t ht => Finset.mem_filter.mpr ⟨hT ht, hP t ht⟩)

end KcThm26.BadB.Sh

end SourcePart001

