import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomLayers
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCoef

/-!
Finite Fourier expansion of a centered arc. The central coefficient is
the rounding discrepancy of the two endpoints, of absolute value at most
one. At nonzero frequencies we use the existing weighted interval bound.
-/

noncomputable section
open Finset
namespace Dwork.Tau.Mean.Geom.Trapezoid

variable {M s : ℝ} {q : ℕ} [NeZero q]

def radius (q : ℕ) (M s : ℝ) : ℕ := ⌊(q:ℝ) * s / M⌋₊

omit [NeZero q] in
private lemma radius_lt (hM : 16 ≤ M) (hs : s ∈ Set.Icc (3:ℝ) 5) (hq : 0 < q) :
    2 * radius q M s < q := by
  have hm : 0 < M := by linarith
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hs' : 0 < s := by linarith [hs.1]
  have hh : ((radius q M s:ℕ) : ℝ) ≤ q * s / M := Nat.floor_le (by positivity)
  have hh' : 2 * ((radius q M s:ℕ):ℝ) < q := by
    have hx := (le_div_iff₀ hm).mp hh
    apply lt_of_mul_lt_mul_right _ hm.le
    nlinarith [hs.2]
  exact_mod_cast hh'

private lemma layer_criterion (hM : 16 ≤ M) (hs : s ∈ Set.Icc (3:ℝ) 5) (u : ZMod q) :
    M * |(u.val:ℝ)/q - round ((u.val:ℝ)/q)| ≤ s ↔
      min u.val (q-u.val) ≤ radius q M s := by
  have hm : 0 < M := by linarith
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hs' : 0 < s := by linarith [hs.1]
  rw [abs_sub_round_div_natCast_eq, Nat.mod_eq_of_lt u.val_lt, radius,
    Nat.le_floor_iff (by positivity), le_div_iff₀ hm, ← mul_div_assoc, div_le_iff₀ hq]
  rw [mul_comm M, mul_comm s]

private lemma rep_unique {x y : ℕ} (hx : x ∈ Ioc 0 q) (hy : y ∈ Ioc 0 q)
    (he : (x:ZMod q) = (y:ZMod q)) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff'] at he
  rw [mem_Ioc] at hx hy
  rcases hx.2.eq_or_lt with rfl|hx'
  · rw [Nat.mod_self] at he
    rcases hy.2.eq_or_lt with rfl|hy'
    · rfl
    rw [Nat.mod_eq_of_lt hy'] at he
    omega
  rw [Nat.mod_eq_of_lt hx'] at he
  rcases hy.2.eq_or_lt with rfl|hy'
  · rw [Nat.mod_self] at he
    omega
  rwa [Nat.mod_eq_of_lt hy'] at he

private lemma count_interval {a b : ℕ} (hb : b ≤ q) (u : ZMod q)
    {n : ℕ} (hn : n ∈ Ioc 0 q) (he : (n:ZMod q) = u) :
    ((Ioc a b).filter fun j : ℕ => (j:ZMod q) = u).card =
      if a < n ∧ n ≤ b then 1 else 0 := by
  have hset : ((Ioc a b).filter fun j : ℕ => (j:ZMod q) = u) =
      if a < n ∧ n ≤ b then {n} else ∅ := by
    ext j
    have h' : j ∈ Ioc a b → ((j:ZMod q) = u ↔ j = n) := by
      intro hj
      constructor
      · intro hz
        apply rep_unique _ hn (hz.trans he.symm)
        rw [mem_Ioc] at *
        omega
      · exact fun h => h ▸ he
    rw [mem_filter]
    split <;> simp only [mem_singleton, notMem_empty]
    · constructor
      · exact fun h => (h' h.1).mp h.2
      · rintro rfl; exact ⟨mem_Ioc.mpr (by assumption), he⟩
    · apply iff_false_intro; intro h
      obtain rfl := (h' h.1).mp h.2
      exact absurd (mem_Ioc.mp h.1) (by assumption)
  rw [hset]
  split <;> simp

private lemma arc_count {m : ℕ} (hm : 2*m < q) (u : ZMod q) :
    ((Ioc 0 m).filter fun j : ℕ => (j:ZMod q) = u).card +
      ((Ioc (q - m - 1) q).filter fun j : ℕ => (j:ZMod q) = u).card =
      if min u.val (q - u.val) ≤ m then 1 else 0 := by
  let n := if u.val = 0 then q else u.val
  have hv := u.val_lt
  have hn : n ∈ Ioc 0 q := by
    rw [mem_Ioc]
    unfold n
    split <;> omega
  have he : (n:ZMod q) = u := by
    unfold n
    split
    · rename_i h
      rw [ZMod.natCast_self]
      exact (ZMod.val_injective q (by simpa using h.symm))
    · exact ZMod.natCast_zmod_val _
  rw [count_interval (by omega : m ≤ q) u hn he, count_interval le_rfl u hn he]
  unfold n
  split_ifs <;> omega

def spectrum (M s : ℝ) (t : ZMod q) : ℂ :=
  let m := radius q M s
  coef (Ioc 0 m) t + coef (Ioc (q-m-1) q) t -
    if t = 0 then (q:ℂ) * (((2/M)*s:ℝ):ℂ) else 0

theorem spectrum_inversion (hM : 16 ≤ M) (hs : s ∈ Set.Icc (3:ℝ) 5) (u : ZMod q) :
    (layer M s u:ℂ) = (q:ℂ)⁻¹ * ∑ t : ZMod q, spectrum M s t * phase (u*t) := by
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hx := arc_count (radius_lt hM hs (NeZero.pos q)) u
  simp only [spectrum, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, sum_coef_phase,
    ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, mul_zero, phase_zero, mul_one,
    ← mul_add, ← mul_sub, inv_mul_cancel_left₀ hq]
  rw [← Nat.cast_add, hx]
  simp only [layer, layer_criterion hM hs]
  split <;> push_cast <;> rfl

private lemma spectrum_zero (hM : 16 ≤ M) (hs : s ∈ Set.Icc (3:ℝ) 5) :
    ‖spectrum M s (0:ZMod q)‖ ≤ 1 := by
  have hp : 0 < M := by linarith
  have hs' : 0 < s := by linarith [hs.1]
  have hm := radius_lt hM hs (NeZero.pos q)
  let m := radius q M s
  have hc : q - (q - m - 1) = m + 1 := by unfold m; omega
  have hl : (m:ℝ) ≤ q * s / M := Nat.floor_le (by positivity)
  have hu : q * s / M < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have he : spectrum M s (0:ZMod q) = ((m + (m+1) - q*((2/M)*s):ℝ):ℂ) := by
    simp only [spectrum, m, coef_zero, Nat.card_Ioc, tsub_zero, ite_true, hc]
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  have hq : (q:ℝ) * (2/M*s) = 2*(q*s/M) := by ring
  rw [hq, abs_le]
  constructor <;> linarith

theorem spectrum_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q] {M s : ℝ}, 16 ≤ M → s ∈ Set.Icc (3:ℝ) 5 →
      (∑ t : ZMod q, ‖spectrum M s t‖ * (t.val.gcd q:ℝ)) ≤ C * (q:ℝ)^ε * q := by
  obtain ⟨C,hC,hcoef⟩ := sum_norm_coef_gcd ε hε
  refine ⟨3*C, by linarith, ?_⟩
  intro q hq M s hM hs
  let m := radius q M s
  let S := (univ : Finset (ZMod q)).erase 0
  have hin : (∑ t ∈ S, ‖spectrum M s t‖ * (t.val.gcd q:ℝ)) ≤
      C * (q:ℝ)^ε * q + C * (q:ℝ)^ε * q := by
    refine le_trans ?_ (add_le_add (hcoef q 0 m) (hcoef q (q-m-1) q))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro t ht
    rw [← add_mul]
    have ht' := (mem_erase.mp ht).1
    simp only [spectrum, ite_eq_right ht', sub_zero]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Nat.cast_nonneg _)
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have h2 : 1 ≤ C * (q:ℝ)^ε := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow h1 hε.le)
  have hz : ‖spectrum M s (0:ZMod q)‖ * ((0:ZMod q).val.gcd q:ℝ) ≤ C * (q:ℝ)^ε * q := by
    rw [ZMod.val_zero, Nat.gcd_zero_left]
    exact mul_le_mul_of_nonneg_right ((spectrum_zero hM hs).trans h2) (by positivity)
  rw [← add_sum_erase _ _ (mem_univ (0:ZMod q))]
  exact (add_le_add hz hin).trans_eq (by ring)

end Dwork.Tau.Mean.Geom.Trapezoid
