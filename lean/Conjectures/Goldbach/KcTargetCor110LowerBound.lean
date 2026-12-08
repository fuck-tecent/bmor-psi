import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Positivity

namespace Conjectures.Goldbach.KcTargetCor110LowerBoundAux

theorem window {X : ℝ} {D m : ℕ} (hD : 0 < D)
    (hDX : (D : ℝ) * ((m : ℝ) + 1) ≤ X) :
    ∃ T : ℕ, ∀ t ∈ Finset.Icc T (T + m),
      X ≤ ((D * t : ℕ) : ℝ) ∧ ((D * t : ℕ) : ℝ) ≤ 2 * X := by
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hX : 0 ≤ X :=
    (mul_nonneg hDr.le (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)).trans hDX
  let T : ℕ := ⌈X / (D : ℝ)⌉₊
  have hlo : X ≤ (T : ℝ) * D := (div_le_iff₀ hDr).mp (Nat.le_ceil _)
  have hhi : (T : ℝ) * D < X + D := by
    apply (lt_div_iff₀ hDr).mp
    rw [add_div, div_self hDr.ne']
    exact Nat.ceil_lt_add_one (div_nonneg hX hDr.le)
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨htl, htu⟩ := Finset.mem_Icc.mp ht
  have hl : (T : ℝ) ≤ t := by exact_mod_cast htl
  have hu : (t : ℝ) ≤ T + (m : ℝ) := by exact_mod_cast htu
  rw [Nat.cast_mul]
  constructor
  · simpa only [mul_comm] using (hlo.trans (mul_le_mul_of_nonneg_right hl hDr.le))
  · nlinarith [mul_le_mul_of_nonneg_right hu hDr.le]

theorem first_obstruction {X : ℝ} {Ls : Finset ℕ} (hX : 16 ≤ X)
    (hcomp : ∀ a ∈ Ls, 1 < a ∧ ¬ a.Prime)
    (hcover : ∀ N : ℕ, X ≤ (N : ℝ) → (N : ℝ) ≤ 2 * X → Even N →
      ∃ (p : ℕ) (q : ℤ) (a : ℕ), a ∈ Ls ∧ Nat.Prime p ∧
        (N : ℤ) = (p : ℤ) + (a : ℤ) * q) :
    X < 2 * ((∏ a ∈ Ls, a : ℕ) : ℝ) ∧ Ls.Nonempty := by
  let P : ℕ := ∏ a ∈ Ls, a
  have hP : 0 < P := Finset.prod_pos fun a ha => lt_trans Nat.zero_lt_one (hcomp a ha).1
  have hlt : X < 2 * (P : ℝ) := by
    by_contra! h
    have hwin : ((2 * P : ℕ) : ℝ) * ((0 : ℝ) + 1) ≤ X := by simpa using h
    obtain ⟨T, hT⟩ := window (D := 2 * P) (m := 0) (by omega) hwin
    obtain ⟨hlo, hhi⟩ := hT T (by simp)
    have heven : Even (2 * P * T) := ⟨P * T, by ring⟩
    obtain ⟨p, q, a, ha, hp, heq⟩ := hcover _ hlo hhi heven
    have haP : a ∣ P := Finset.dvd_prod_of_mem id ha
    have haN : a ∣ 2 * P * T := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right haP 2) T
    have hz : (a : ℤ) ∣ ((2 * P * T : ℕ) : ℤ) := by exact_mod_cast haN
    rw [heq] at hz
    have hapz : (a : ℤ) ∣ (p : ℤ) := (dvd_add_left (dvd_mul_right _ _)).mp hz
    have hap : a ∣ p := by exact_mod_cast hapz
    rcases hp.eq_one_or_self_of_dvd a hap with h | h
    · have := (hcomp a ha).1
      omega
    · exact (hcomp a ha).2 (h ▸ hp)
  refine ⟨hlt, ?_⟩
  by_contra h
  have he : Ls = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have hsmall : X < 2 := by simpa [P, he] using hlt
  linarith

private theorem cancel_hit {r p u : ℕ} {v t q : ℤ}
    (hr : r.Prime) (hp : p.Prime)
    (h : (r : ℤ) * v * t = (p : ℤ) + (r : ℤ) * u * q) :
    v * t = 1 + (u : ℤ) * q := by
  have hd : (r : ℤ) ∣ (p : ℤ) := ⟨v * t - u * q, by linear_combination -h⟩
  have hdn : r ∣ p := by exact_mod_cast hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hp).1 hdn
  have he : (r : ℤ) * (v * t) = (r : ℤ) * (1 + (u : ℤ) * q) := by
    linear_combination h
  exact mul_left_cancel₀ (by exact_mod_cast hr.ne_zero) he

private theorem hit_unique {Ls : Finset ℕ} {a T x y px py : ℕ} {qx qy : ℤ}
    (ha : a ∈ Ls) (hac : 1 < a ∧ ¬ a.Prime)
    (hx : x ∈ Finset.Icc T (T + Ls.card)) (hy : y ∈ Finset.Icc T (T + Ls.card))
    (hpx : px.Prime) (hpy : py.Prime)
    (ex : (((2 * (∏ b ∈ Ls, b.minFac) * primorial Ls.card) * x : ℕ) : ℤ) =
      (px : ℤ) + (a : ℤ) * qx)
    (ey : (((2 * (∏ b ∈ Ls, b.minFac) * primorial Ls.card) * y : ℕ) : ℤ) =
      (py : ℤ) + (a : ℤ) * qy) : x = y := by
  let r := a.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega : a ≠ 1)
  obtain ⟨u, hau⟩ : r ∣ a := Nat.minFac_dvd a
  have hu : 1 < u := by
    by_contra! h
    rcases (by omega : u = 0 ∨ u = 1) with h0 | h1
    · rw [h0, mul_zero] at hau
      omega
    · rw [h1, mul_one] at hau
      exact hac.2 (hau ▸ hr)
  obtain ⟨B, hB⟩ : r ∣ ∏ b ∈ Ls, b.minFac := Finset.dvd_prod_of_mem Nat.minFac ha
  let v : ℤ := 2 * (B : ℤ) * (primorial Ls.card : ℕ)
  have scaled (t p : ℕ) (q : ℤ) (hp : p.Prime)
      (h : (((2 * (∏ b ∈ Ls, b.minFac) * primorial Ls.card) * t : ℕ) : ℤ) =
        (p : ℤ) + (a : ℤ) * q) : v * t = 1 + (u : ℤ) * q := by
    apply cancel_hit hr hp
    rw [hB] at h
    have hza : (a : ℤ) = (r : ℤ) * u := by exact_mod_cast hau
    rw [hza] at h
    push_cast at h
    dsimp [v]
    linear_combination h
  have h1 := scaled x px qx hpx ex
  have h2 := scaled y py qy hpy ey
  have hlarge : Ls.card < u := by
    by_contra! hsmall
    let s := u.minFac
    have hsp : s.Prime := Nat.minFac_prime (by omega : u ≠ 1)
    have hsP : s ∣ primorial Ls.card :=
      hsp.dvd_primorial_iff.2 ((Nat.minFac_le (by omega : 0 < u)).trans hsmall)
    have hdP : (s : ℤ) ∣ (primorial Ls.card : ℕ) := by exact_mod_cast hsP
    have hdv : (s : ℤ) ∣ v := dvd_mul_of_dvd_right hdP _
    have hdu : (s : ℤ) ∣ (u : ℤ) := by exact_mod_cast Nat.minFac_dvd u
    have hd := dvd_sub (dvd_mul_of_dvd_left hdv (x : ℤ)) (dvd_mul_of_dvd_left hdu qx)
    rw [show v * x - (u : ℤ) * qx = 1 by linarith only [h1]] at hd
    exact hsp.not_dvd_one (by exact_mod_cast hd)
  have heq : Nat.ModEq u x y := Nat.modEq_iff_dvd.2
    ⟨(x : ℤ) * qy - (y : ℤ) * qx, by linear_combination (x : ℤ) * h2 - (y : ℤ) * h1⟩
  apply heq.eq_of_abs_lt
  have ⟨hx0, hx1⟩ := Finset.mem_Icc.1 hx
  have ⟨hy0, hy1⟩ := Finset.mem_Icc.1 hy
  rw [abs_lt]
  constructor <;> omega

theorem interval_hole (Ls : Finset ℕ) (hc : ∀ a ∈ Ls, 1 < a ∧ ¬ a.Prime) (T : ℕ) :
    ∃ t ∈ Finset.Icc T (T + Ls.card), ∀ a ∈ Ls, ∀ p : ℕ, p.Prime → ∀ q : ℤ,
      (((2 * (∏ b ∈ Ls, b.minFac) * primorial Ls.card) * t : ℕ) : ℤ) ≠
        (p : ℤ) + (a : ℤ) * q := by
  classical
  by_contra hn
  let I := Finset.Icc T (T + Ls.card)
  let hit (t a : ℕ) := ∃ p : ℕ, p.Prime ∧ ∃ q : ℤ,
    (((2 * (∏ b ∈ Ls, b.minFac) * primorial Ls.card) * t : ℕ) : ℤ) =
      (p : ℤ) + (a : ℤ) * q
  have hrep (t : ℕ) (ht : t ∈ I) : ∃ a ∈ Ls, hit t a := by
    by_contra hnone
    apply hn
    refine ⟨t, ht, ?_⟩
    intro a ha p hp q hq
    exact hnone ⟨a, ha, p, hp, q, hq⟩
  let f (t : ℕ) := if ht : t ∈ I then (hrep t ht).choose else 0
  have hf (t : ℕ) (ht : t ∈ I) : f t ∈ Ls ∧ hit t (f t) := by
    simpa only [f, dite_eq_left ht] using (hrep t ht).choose_spec
  have hcard : Ls.card < I.card := by
    rw [show I.card = T + Ls.card + 1 - T by exact Nat.card_Icc _ _]
    omega
  obtain ⟨x, hx, y, hy, hne, hsame⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun t ht => (hf t ht).1)
  obtain ⟨px, hpx, qx, ex⟩ := (hf x hx).2
  have hyhit := (hf y hy).2
  rw [← hsame] at hyhit
  obtain ⟨py, hpy, qy, ey⟩ := hyhit
  exact hne (hit_unique (hf x hx).1 (hc _ (hf x hx).1) hx hy hpx hpy ex ey)

theorem multiplier_budget (m F : ℕ) (hm : 0 < m) :
    (2 * F * primorial m) * (m + 1) ≤ 32 ^ m * F := by
  have ht : m < 2 ^ m := Nat.lt_two_pow_self
  have h2 : 2 ≤ 2 ^ m := by omega
  have hlast : m + 1 ≤ 2 ^ m := by omega
  have hfactor : 2 * primorial m * (m + 1) ≤ 32 ^ m := calc
    2 * primorial m * (m + 1) ≤ (2 ^ m * 4 ^ m) * 2 ^ m :=
      Nat.mul_le_mul (Nat.mul_le_mul h2 (primorial_le_four_pow m)) hlast
    _ = (2 * 4 * 2) ^ m := by rw [mul_pow, mul_pow]
    _ ≤ 32 ^ m := Nat.pow_le_pow_left (by decide) m
  calc
    (2 * F * primorial m) * (m + 1) = (2 * primorial m * (m + 1)) * F := by ac_rfl
    _ ≤ 32 ^ m * F := Nat.mul_le_mul_right F hfactor

theorem one_le_log32 : (1 : ℝ) ≤ Real.log 32 :=
  ((Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 32)).2
    (Real.exp_one_lt_three.trans (by norm_num))).le

theorem finish_bounds {X C : ℝ} {m : ℕ} (hX : 16 ≤ X) (hC : 0 < C)
    (hfirst : X / 2 < ((Real.log X) ^ C) ^ m)
    (hsecond : X ≤ (32 : ℝ) ^ m * ((Real.log X) ^ (C / 2)) ^ m) :
    Real.log (X / 2) / (C * Real.log (Real.log X)) < (m : ℝ) ∧
    Real.log X / (C / 2 * Real.log (Real.log X) + Real.log 32) ≤ (m : ℝ) := by
  have hx : 0 < X := by linarith
  have hl : 1 < Real.log X :=
    (Real.lt_log_iff_exp_lt hx).2 (Real.exp_one_lt_three.trans (by linarith))
  have hl0 : 0 < Real.log X := by linarith
  have hll : 0 < Real.log (Real.log X) := Real.log_pos hl
  have h32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
  constructor
  · apply (div_lt_iff₀ (mul_pos hC hll)).2
    have h := Real.log_lt_log (by positivity : 0 < X / 2) hfirst
    rwa [Real.log_pow, Real.log_rpow hl0] at h
  · apply (div_le_iff₀ (add_pos (mul_pos (half_pos hC) hll) h32)).2
    have h := Real.log_le_log hx hsecond
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow hl0] at h
    linarith only [h]

theorem minFac_bound {X C : ℝ} {a : ℕ} (hX : 16 ≤ X) (ha : 1 < a)
    (hp : ¬ a.Prime) (hsize : (a : ℝ) ≤ (Real.log X) ^ C) :
    (a.minFac : ℝ) ≤ (Real.log X) ^ (C / 2) := by
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hsq : (a.minFac : ℝ) ^ 2 ≤ (a : ℝ) := by
    exact_mod_cast Nat.minFac_sq_le_self (by omega : 0 < a) hp
  have hrw : (Real.log X ^ (C / 2)) ^ (2 : ℕ) = Real.log X ^ C := by
    rw [← Real.rpow_mul_natCast hl.le]
    congr 1
    push_cast
    ring
  have hright : 0 ≤ Real.log X ^ (C / 2) := (Real.rpow_pos_of_pos hl _).le
  exact (sq_le_sq₀ (Nat.cast_nonneg _) hright).mp (hsq.trans (hsize.trans_eq hrw.symm))

theorem prod_minFac_bound {X C : ℝ} {Ls : Finset ℕ} (hX : 16 ≤ X)
    (hLs : ∀ a ∈ Ls, 1 < a ∧ ¬ a.Prime ∧ (a : ℝ) ≤ (Real.log X) ^ C) :
    ((∏ a ∈ Ls, a.minFac : ℕ) : ℝ) ≤ ((Real.log X) ^ (C / 2)) ^ Ls.card := by
  rw [Nat.cast_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    (fun a ha => minFac_bound hX (hLs a ha).1 (hLs a ha).2.1 (hLs a ha).2.2)

theorem prod_bound {X C : ℝ} {Ls : Finset ℕ}
    (hLs : ∀ a ∈ Ls, 1 < a ∧ ¬ a.Prime ∧ (a : ℝ) ≤ (Real.log X) ^ C) :
    ((∏ a ∈ Ls, a : ℕ) : ℝ) ≤ ((Real.log X) ^ C) ^ Ls.card := by
  rw [Nat.cast_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun a ha => (hLs a ha).2.2)

end Conjectures.Goldbach.KcTargetCor110LowerBoundAux

theorem Conjectures.Goldbach.KcTargetCor110LowerBound : (∃ K : ℝ, 1 ≤ K ∧ ∀ (X C : ℝ), 16 ≤ X → 0 < C →
  ∀ Ls : Finset ℕ, (∀ a ∈ Ls, 1 < a ∧ ¬ a.Prime ∧ (a : ℝ) ≤ (Real.log X) ^ C) →
    (∀ N : ℕ, (X : ℝ) ≤ (N : ℝ) → (N : ℝ) ≤ 2 * X → Even N →
      ∃ (p : ℕ) (q : ℤ) (a : ℕ), a ∈ Ls ∧ Nat.Prime p ∧ (N : ℤ) = (p : ℤ) + (a : ℤ) * q) →
    Real.log (X / 2) / (C * Real.log (Real.log X)) < (Ls.card : ℝ) ∧
    (Real.log X) / (C / 2 * Real.log (Real.log X) + K) ≤ (Ls.card : ℝ)) := by
  refine ⟨Real.log 32, Conjectures.Goldbach.KcTargetCor110LowerBoundAux.one_le_log32, ?_⟩
  intro X C hX hC Ls hLs hcover
  have hc (a) (ha : a ∈ Ls) : 1 < a ∧ ¬ a.Prime :=
    ⟨(hLs a ha).1, (hLs a ha).2.1⟩
  obtain ⟨hprod, hne⟩ := Conjectures.Goldbach.KcTargetCor110LowerBoundAux.first_obstruction hX hc hcover
  have hfirst := Conjectures.Goldbach.KcTargetCor110LowerBoundAux.prod_bound hLs
  apply Conjectures.Goldbach.KcTargetCor110LowerBoundAux.finish_bounds hX hC (by linarith only [hprod, hfirst])
  let F : ℕ := ∏ a ∈ Ls, a.minFac
  let D := 2 * F * primorial Ls.card
  have hF : 0 < F := Finset.prod_pos fun a _ => Nat.minFac_pos a
  have hD : 0 < D := mul_pos (mul_pos (by decide) hF) (primorial_pos _)
  have hgap : X < (D : ℝ) * ((Ls.card : ℝ) + 1) := by
    by_contra! hsmall
    obtain ⟨T, hwin⟩ := Conjectures.Goldbach.KcTargetCor110LowerBoundAux.window (m := Ls.card) hD hsmall
    obtain ⟨t, ht, hhole⟩ := Conjectures.Goldbach.KcTargetCor110LowerBoundAux.interval_hole Ls hc T
    obtain ⟨hlo, hhi⟩ := hwin t ht
    have heven : Even (D * t) := ⟨F * primorial Ls.card * t, by dsimp [D]; ring⟩
    obtain ⟨p, q, a, ha, hp, heq⟩ := hcover _ hlo hhi heven
    exact hhole a ha p hp q heq
  have hbudget : (D : ℝ) * ((Ls.card : ℝ) + 1) ≤ (32 : ℝ) ^ Ls.card * (F : ℝ) := by
    exact_mod_cast Conjectures.Goldbach.KcTargetCor110LowerBoundAux.multiplier_budget Ls.card F (Finset.card_pos.mpr hne)
  exact (hgap.le.trans hbudget).trans
    (mul_le_mul_of_nonneg_left (Conjectures.Goldbach.KcTargetCor110LowerBoundAux.prod_minFac_bound hX hLs) (by positivity))
