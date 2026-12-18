import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators ComplexConjugate

private lemma tls_phase (m : ℕ) [NeZero m] (z : ℤ) (a b : ℕ) :
    Complex.exp (Complex.I * ((2 * Real.pi * (z : ℝ) * ((a : ℝ) - (b : ℝ)) / (m : ℝ) : ℝ) : ℂ)) =
      ZMod.stdAddChar ((z : ZMod m) * ((a : ZMod m) - (b : ZMod m))) := by
  have he : (z : ZMod m) * ((a : ZMod m) - (b : ZMod m)) =
      ((z * ((a : ℤ) - (b : ℤ)) : ℤ) : ZMod m) := by
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  rw [he, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private lemma tls_orthog (m : ℕ) [NeZero m] (c : ZMod m) (b : Fin m) :
    (∑ a : Fin m, ZMod.stdAddChar (c * ((a.val : ZMod m) - (b.val : ZMod m)))) =
      if c = 0 then (m : ℂ) else 0 := by
  classical
  let e : Fin m ≃ ZMod m :=
    { toFun := fun a => (a.val : ZMod m)
      invFun := fun a => ⟨a.val, ZMod.val_lt a⟩
      left_inv := fun a => Fin.ext (ZMod.val_natCast_of_lt a.isLt)
      right_inv := fun a => by simpa only [ZMod.cast_id] using (ZMod.natCast_val (R := ZMod m) a) }
  calc
    _ = ∑ a : ZMod m, ZMod.stdAddChar (c * a) := by
      exact Fintype.sum_equiv (e.trans (Equiv.subRight (b.val : ZMod m))) _ _ (fun _ => rfl)
    _ = _ := by
      split_ifs with h
      · simp [h, ZMod.card]
      · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m h)

private lemma tls_gauss (m : ℕ) [NeZero m] (c : ZMod m) :
    (∑ a : Fin m, ∑ b : Fin m, (1 / (m : ℂ)) ^ 2 *
      ZMod.stdAddChar (c * ((a.val : ZMod m) - (b.val : ZMod m)))) =
      if c = 0 then (1 : ℂ) else 0 := by
  classical
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, tls_orthog]
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  split_ifs with h
  · simp [Finset.sum_const, nsmul_eq_mul]
    field_simp
  · simp

private lemma tls_project (m r : ℕ) (c d : ZMod m) [NeZero m] :
    ZMod.stdAddChar (c * d) *
      ((‖(1 / (m : ℂ)) * ∑ t : Fin r, ZMod.stdAddChar ((t.val : ZMod m) * d)‖ ^ 2 : ℝ) : ℂ) =
      ∑ t : Fin r, ∑ s : Fin r, (1 / (m : ℂ)) ^ 2 *
        ZMod.stdAddChar ((c + (t.val : ZMod m) - (s.val : ZMod m)) * d) := by
  calc
    _ = (1 / (m : ℂ)) ^ 2 * (ZMod.stdAddChar (c * d) *
      ((∑ t : Fin r, ZMod.stdAddChar ((t.val : ZMod m) * d)) *
        (∑ s : Fin r, ZMod.stdAddChar (-((s.val : ZMod m) * d))))) := by
      rw [Complex.sq_norm, ← Complex.mul_conj]
      simp only [map_mul, map_div₀, map_one, map_natCast, map_sum, ← AddChar.map_neg_eq_conj]
      ring
    _ = _ := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      rw [sub_mul, add_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring

private lemma tls_swap (m r : ℕ) (F : Fin m → Fin m → Fin r → Fin r → ℂ) :
    (∑ a, ∑ b, ∑ t, ∑ s, F a b t s) = ∑ t, ∑ s, ∑ a, ∑ b, F a b t s := by
  calc
    _ = ∑ a, ∑ t, ∑ b, ∑ s, F a b t s :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ t, ∑ a, ∑ b, ∑ s, F a b t s := Finset.sum_comm
    _ = ∑ t, ∑ a, ∑ s, ∑ b, F a b t s :=
      Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun t _ => Finset.sum_comm

private lemma tls_auxCount (m r j0 : ℕ) (hm : 0 < m) (hr : r ≤ m) (hj : j0 < m) :
    (∑ t : Fin r, ∑ s : Fin r,
      if ((j0 : ZMod m) + (t.val : ZMod m) - (s.val : ZMod m)) = 0 then (1 : ℂ) else 0)
    = ((r-j0 + (r-(m-j0)) : ℕ) : ℂ) := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  have hts (t s : Fin r) :
      (j0 : ZMod m) + (t.val : ZMod m) - (s.val : ZMod m) = 0 ↔
        (t.val + j0) % m = s.val := by
    rw [sub_eq_zero, add_comm, ← Nat.cast_add]
    constructor
    · intro h
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (show s.val < m by omega)] using
        congrArg ZMod.val h
    · intro h
      rw [← h, ZMod.natCast_mod]
  simp_rw [hts]
  have hrow (t : Fin r) : (∑ s : Fin r, if (t.val + j0) % m = s.val then (1:ℂ) else 0) =
      if (t.val + j0) % m < r then (1:ℂ) else 0 := by
    calc
      _ = ∑ u ∈ Finset.range r, (if (t.val + j0) % m = u then (1:ℂ) else 0) :=
        Fin.sum_univ_eq_sum_range (fun u => if (t.val + j0) % m = u then (1:ℂ) else 0) r
      _ = _ := by simp
  rw [Finset.sum_congr rfl (fun t _ => hrow t)]
  rw [Fin.sum_univ_eq_sum_range (fun t => if (t + j0) % m < r then (1:ℂ) else 0)]
  have ht (t : ℕ) (hlt : t < r) :
      (if (t + j0) % m < r then (1:ℂ) else 0) =
        (if t < r-j0 then 1 else 0) + (if m-j0 ≤ t then 1 else 0) := by
    by_cases h : t+j0 < m
    · rw [Nat.mod_eq_of_lt h, ite_eq_right (by omega : ¬m-j0 ≤ t), add_zero]
      have heq : t+j0 < r ↔ t < r-j0 := by omega
      simp only [heq]
    · have h₂ : (t + j0) % m = t + j0 - m := by
        rw [Nat.mod_eq_sub_mod (by omega : m ≤ t+j0)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h₂, ite_eq_left (by omega : t + j0 - m < r), ite_eq_right (by omega : ¬ t < r-j0),
        ite_eq_left (by omega : m-j0 ≤ t), zero_add]
  rw [Finset.sum_congr rfl (fun t ht' => ht t (Finset.mem_range.mp ht')) , Finset.sum_add_distrib]
  rw [Nat.cast_add]
  congr 1
  · have he : (Finset.range r).filter (fun t => t < r-j0) = Finset.range (r-j0) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp [he]
  · have he : (Finset.range r).filter (fun t => m ≤ t+j0) = Finset.Ico (m-j0) r := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    simp [he]


theorem Conjectures.TriangleLogSaving.K022 : (∀ (m r : ℕ) (j : ℤ),
  1 ≤ m → r ≤ m →
  let P : Fin m → Fin m → ℂ := fun a b =>
    (1 / (m : ℂ)) * ∑ t : Fin r,
      Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((a.1 : ℝ) - (b.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))
  let j0 : ℕ := Int.toNat (j % (m : ℤ))
  ((r : ℝ) : ℂ) -
    (∑ a : Fin m, ∑ b : Fin m,
      Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) * ((a.1 : ℝ) - (b.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ)) *
        ((‖P a b‖ ^ 2 : ℝ) : ℂ))
    = (((min (min r (m - r)) (min j0 (m - j0)) : ℕ) : ℝ) : ℂ)) := by
  classical
  intro m r j hm hr P j0
  have hmpos : 0 < m := hm
  let _ : NeZero m := ⟨by omega⟩
  have hj0mod : (j0 : ℤ) = j % (m : ℤ) := by
    dsimp [j0]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hj : j0 < m := by
    have hj' := Int.emod_lt_of_pos j (show 0 < (m : ℤ) by exact_mod_cast hmpos)
    omega
  have hj0 : (j0 : ZMod m) = (j : ZMod m) := by
    rw [← Int.cast_natCast, hj0mod, ZMod.intCast_mod]
  change ((r : ℝ) : ℂ) - _ = _
  have hsum : (∑ a : Fin m, ∑ b : Fin m,
      Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) * ((a.1 : ℝ) - (b.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ)) *
      ((‖P a b‖ ^ 2 : ℝ) : ℂ)) = ((r-j0 + (r-(m-j0)) : ℕ) : ℂ) := by
    calc
      _ = ∑ a : Fin m, ∑ b : Fin m, ∑ t : Fin r, ∑ s : Fin r,
          (1 / (m : ℂ)) ^ 2 * ZMod.stdAddChar
            (((j : ZMod m) + (t.val : ZMod m) - (s.val : ZMod m)) *
              ((a.val : ZMod m) - (b.val : ZMod m))) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        dsimp only [P]
        have ht (t : Fin r) : 
            Complex.exp (Complex.I * ((2 * Real.pi * (t.val : ℝ) *
              ((a.val : ℝ) - (b.val : ℝ)) / (m : ℝ) : ℝ) : ℂ)) =
            ZMod.stdAddChar ((t.val : ZMod m) * ((a.val : ZMod m) - (b.val : ZMod m))) := by
          simpa only [Int.cast_natCast] using tls_phase m (t.val : ℤ) a.val b.val
        simp_rw [tls_phase m j a.val b.val, ht]
        exact tls_project m r (j : ZMod m) ((a.val : ZMod m) - (b.val : ZMod m))
      _ = ∑ t : Fin r, ∑ s : Fin r,
          if (j0 : ZMod m) + (t.val : ZMod m) - (s.val : ZMod m) = 0 then (1 : ℂ) else 0 := by
        rw [tls_swap]
        simp_rw [tls_gauss, hj0]
      _ = _ := tls_auxCount m r j0 hmpos hr hj
  rw [hsum]
  have hnat : r = r-j0 + (r-(m-j0)) + min (min r (m-r)) (min j0 (m-j0)) := by omega
  push_cast
  exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (hnat.trans (Nat.add_comm _ _)))

