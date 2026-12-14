import Conjectures.Erdos.P943.Part052

/-
Erdős 943. Subpower growth for ordered sums of two positive powerful integers.

Peilin Liu, Divisors in intervals of small relative length, December 2026.
Proof and formalization of the application by Peilin Liu with OpenAI Codex.
Source, credits and Apache License, Version 2.0
https://github.com/peilinliu66-dev/jsp-000737-lean/tree/169e1368586f65b0a468dc5e55f40328df5132d7
https://github.com/peilinliu66-dev/jsp-000737-lean/blob/169e1368586f65b0a468dc5e55f40328df5132d7/LICENSE
https://github.com/peilinliu66-dev/number-theory-notes/blob/dce003841dc79c101c60f68a4664398a731421d0/JSP-000737.md

Joint radical theorem and arithmetic foundations by OpenAI.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
Part of the arithmetic dependencies uses the 4.36.0 port at
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/4c30c74f242f249bc362662202547678ec81e5d3/lean/Conjectures/Goldbach/OaiDec12B01AbcVariantsLtConstantMul

Copyright 2025 and 2026 The Formal Conjectures Authors for the formulations and definitions.
https://github.com/google-deepmind/formal-conjectures/tree/80b5e122847483703fb0590189ef3d101a9f1f76/FormalConjectures/ErdosProblems
Licensed under the Apache License, Version 2.0
https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS basis, without warranties or conditions of any kind.

The mathematical sources include the JSP737 and JSP784 applications.
Changes in this version include a self-contained regrouping for 4.36.0,
explicit instances, direct proofs in place of extensions, and an ordered
count restricted to positive summands. This removes both zero endpoints.
The map from the frozen range to the antidiagonal keeps its first coordinate
and so is injective. The accumulated constant is absorbed into the
remaining seventh of the exponent.
-/

-- JSP784.Factors
namespace Nat
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n
abbrev Powerful : ℕ → Prop := (2).Full
end Nat
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos943
open NumberField OAI.NumberTheory.Transcendence.Arith
def away (n a : ℕ) : ℕ := ∏ p ∈ a.primeFactors with ¬p ∣ n, p
def remPart (n a : ℕ) : ℕ := a / (away n a)^2
lemma away_sq {g n a : ℕ} (ha : 0 < a) (hg : g ∣ n) (hp : (g*a).Powerful)
    (hn : 0 < n) : (away n a)^2 ∣ a := by
  have hg' : 0 < g := Nat.pos_of_dvd_of_pos hg hn
  unfold away
  rw [← Finset.prod_pow]
  refine dvd_trans ?_ (Nat.prod_primeFactors_pow_factorization ha.ne').symm.dvd
  apply dvd_trans (b := ∏ p ∈ a.primeFactors with ¬p ∣ n, p ^ a.factorization p)
  · apply Finset.prod_dvd_prod_of_dvd
    intro p h
    obtain ⟨hpa, hpn⟩ := mem_filter.mp h
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hpa
    have hc : p.Coprime g := hpp.coprime_iff_not_dvd.mpr (fun h => hpn (h.trans hg))
    have hpa' := hp p (Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans (dvd_mul_left _ _),
      by positivity⟩)
    exact pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization ha.ne').mp
      ((hc.pow_left 2).dvd_of_dvd_mul_left hpa'))
  · exact Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
lemma unit_away {n a : ℕ} (ha : 0 < a) {w : FinPlace ℚ} (hn : w.abv (n : ℚ) = 1)
    (hw : w.abv (away n a : ℚ) = 1) : w.abv (a : ℚ) = 1 := by
  have h (j : ℕ) : w.abv (j : ℚ) = 1 ↔ ¬ w.resPrime.val ∣ j := by
    simpa [w.natCast_mem] using w.abv_eq_one_iff (j : 𝓞 ℚ)
  apply (h _).mpr
  intro hd
  apply (h _).mp hw
  exact dvd_prod_of_mem (fun i => i) (mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨w.resPrime.property, hd, ha.ne'⟩, (h _).mp hn⟩)
lemma height_ratio {a m : ℕ} (ha : a ≤ m) (hm : 0 < m) (hc : a.Coprime m) :
    height ((a : ℚ)/m) = log m := by
  have hcm : (a : ℤ).natAbs.Coprime (m : ℤ).natAbs := by simpa
  have hm' : (0 : ℤ) < m := by positivity
  have hnum := Rat.num_div_eq_of_coprime hm' hcm
  have hden := Rat.den_div_eq_of_coprime hm' hcm
  push_cast at hnum hden
  have hden' : ((a : ℚ)/m).den = m := by exact_mod_cast hden
  rw [height_eq, Module.finrank_self, Rat.logHeight₁_eq_log_max, hnum, hden']
  simp [max_eq_right ha]
structure Pair (n g m a b : ℕ) : Prop where
  pos : 0 < a
  pos' : 0 < b
  sum : a + b = m
  cop : a.Coprime b
  pow : (g*a).Powerful
  pow' : (g*b).Powerful
  scale : g*m = n
lemma Pair.split {n g m a b : ℕ} (h : Pair n g m a b) (hn : 0 < n) :
    remPart n a * (away n a)^2 = a := by
  have hg : g ∣ n := ⟨m, h.scale.symm⟩
  exact Nat.div_mul_cancel (away_sq h.pos hg h.pow hn)
lemma Pair.flip {n g m a b : ℕ} (h : Pair n g m a b) : Pair n g m b a :=
  ⟨h.pos', h.pos, (Nat.add_comm _ _).trans h.sum, h.cop.symm, h.pow', h.pow, h.scale⟩
lemma Pair.cop_m {n g m a b : ℕ} (h : Pair n g m a b) : a.Coprime m :=
  h.sum ▸ Nat.coprime_self_add_right.mpr h.cop
lemma Pair.positive {n g m a b : ℕ} (h : Pair n g m a b) (hn : 0 < n) :
    0 < remPart n a ∧ 0 < away n a := by
  have hp : 0 < remPart n a * (away n a)^2 := by rw [h.split hn]; exact h.pos
  constructor <;> apply Nat.pos_of_ne_zero <;> intro he <;> simp [he] at hp
end Erdos943
end

-- JSP784.Roots
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos943
private lemma split_congruence {m x y : ℕ} (hm : 0 < m) (h : x^2 ≡ y^2 [MOD m]) :
    x ≡ y [MOD (m / Nat.gcd m (x+y))] := by
  let d := Nat.gcd m (x+y)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hm
  have hd₁ : d ∣ m := Nat.gcd_dvd_left _ _
  have hd₂ : d ∣ x+y := Nat.gcd_dvd_right _ _
  have hmul : (x+y)*x ≡ (x+y)*y [MOD m] := by
    rw [show (x+y)*x = x^2 + x*y by ring, show (x+y)*y = y^2 + x*y by ring]
    exact h.add (Nat.ModEq.refl _)
  have hmul' : d * ((x+y)/d*x) ≡ d * ((x+y)/d*y) [MOD d*(m/d)] := by
    rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' hd₁, Nat.mul_div_cancel' hd₂]
    exact hmul
  exact Nat.ModEq.cancel_left_of_coprime
    (Nat.coprime_div_gcd_div_gcd (m := m) (n := x+y) hd).gcd_eq_one
    (Nat.ModEq.mul_left_cancel' hd.ne' hmul')
lemma double_mod {m x y z : ℕ} (hm : 0 < m) (hy : y.Coprime m)
    (hx : x^2 ≡ y^2 [MOD m]) (hz : z^2 ≡ y^2 [MOD m])
    (he : Nat.gcd m (x+y) = Nat.gcd m (z+y)) :
    2*x ≡ 2*z [MOD m] := by
  let d := Nat.gcd m (x+y)
  have hd₁ : d ∣ m := Nat.gcd_dvd_left _ _
  have hd₂ : d ∣ x+y := Nat.gcd_dvd_right _ _
  have hd₃ : d ∣ z+y := by unfold d; rw [he]; exact Nat.gcd_dvd_right _ _
  have hxz : x ≡ z [MOD d] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl y) ((Nat.modEq_zero_iff_dvd.mpr hd₂).trans
      (Nat.modEq_zero_iff_dvd.mpr hd₃).symm)
  have hD : x ≡ y [MOD m/d] := split_congruence hm hx
  have hD' : z ≡ y [MOD m/d] := by
    unfold d
    rw [he]
    exact split_congruence hm hz
  have hD₀ : x ≡ z [MOD m/d] := hD.trans hD'.symm
  have h1 : (x+y)*x ≡ (x+y)*z [MOD m] := by
    obtain ⟨u, hu⟩ := hd₂
    have hh := (hD₀.mul_left u).mul_left' d
    rw [Nat.mul_div_cancel' hd₁, ← mul_assoc, ← mul_assoc, ← hu] at hh
    exact hh
  have h2 : y*x + x*z ≡ x*x + y*z [MOD m] := by
    rw [Nat.modEq_iff_dvd] at hxz hD ⊢
    have hp : (m : ℤ) ∣ ((z : ℤ) - x) * ((y : ℤ) - x) := by
      have := mul_dvd_mul hxz hD
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hd₁] at this
      exact this
    push_cast
    convert hp using 1
    ring
  apply Nat.ModEq.cancel_left_of_coprime hy.symm.gcd_eq_one
  rw [Nat.modEq_iff_dvd] at h1 h2 ⊢
  push_cast at h1 h2 ⊢
  convert dvd_add h1 h2 using 1
  ring
lemma root_count {m : ℕ} (hm : 0 < m) (T : Finset ℕ)
    (ht : ∀ x ∈ T, x < m ∧ x.Coprime m)
    (h : ∀ x ∈ T, ∀ y ∈ T, x^2 ≡ y^2 [MOD m]) :
    T.card ≤ 2 * m.divisors.card := by
  by_cases hT : T.Nonempty
  · obtain ⟨y, hy⟩ := hT
    let f := fun x : ℕ => (2*x/m, Nat.gcd m (x+y))
    have hf : Set.MapsTo f (↑T : Set ℕ) (↑(range 2 ×ˢ m.divisors) : Set (ℕ × ℕ)) := by
      intro x hx
      exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr
        (Nat.mul_lt_mul_of_pos_left (ht x hx).1 (by decide))),
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hm.ne'⟩⟩
    have hi : Set.InjOn f ↑T := by
      intro x hx z hz he
      have hdiv : 2*x/m = 2*z/m := congrArg Prod.fst he
      have heq : Nat.gcd m (x+y) = Nat.gcd m (z+y) := congrArg Prod.snd he
      have hmod : 2*x % m = 2*z % m :=
        double_mod hm (ht y hy).2 (h x hx y hy) (h z hz y hy) heq
      have hx' := Nat.mod_add_div (2*x) m
      rw [hmod, hdiv, Nat.mod_add_div] at hx'
      omega
    simpa only [card_product, card_range] using card_le_card_of_injOn f hf hi
  · simp [not_nonempty_iff_eq_empty.mp hT]
def slope (m x y : ℕ) : ℕ := ((x : ZMod m) * (y : ZMod m)⁻¹).val
lemma slope_spec {m x y : ℕ} (hm : 0 < m) (hx : x.Coprime m) (hy : y.Coprime m) :
    slope m x y < m ∧ (slope m x y).Coprime m ∧ slope m x y * y ≡ x [MOD m] := by
  letI : NeZero m := ⟨hm.ne'⟩
  have hs : slope m x y * y ≡ x [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
    unfold slope
    rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (y : ZMod m),
      ZMod.coe_mul_inv_eq_one _ hy, mul_one]
  have hcop : (slope m x y * y).Coprime m := hs.gcd_eq.trans hx.gcd_eq_one
  exact ⟨ZMod.val_lt _, hcop.of_dvd_left (dvd_mul_right _ _), hs⟩
lemma slope_eq {m s t x y : ℕ} (hm : 0 < m)
    (hs : s*x^2 + t*y^2 = m) (hx : x.Coprime m) (hy : y.Coprime m) :
    s * (slope m x y)^2 + t ≡ 0 [MOD m] := by
  apply Nat.ModEq.cancel_right_of_coprime (hy.pow_left 2).symm.gcd_eq_one
  rw [zero_mul, add_mul, mul_assoc, ← mul_pow]
  apply Nat.ModEq.trans (((slope_spec hm hx hy).2.2.pow 2).mul_left s |>.add
    (Nat.ModEq.refl (t*y^2)))
  rw [hs]
  exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
lemma small_cross {x y m : ℕ} (hx : x^2 < m) (hy : y^2 < m) : x * y < m := by
  nlinarith [sq_nonneg ((x:ℤ) - y)]
lemma slope_unique {m x y u v : ℕ} (hm : 0 < m)
    (hx : x.Coprime m) (hy : y.Coprime m) (hu : u.Coprime m) (hv : v.Coprime m)
    (hx' : x^2 < m) (hy' : y^2 < m) (hu' : u^2 < m) (hv' : v^2 < m)
    (h : slope m x y = slope m u v) : x * v = u * y := by
  have h₁ := (slope_spec hm hx hy).2.2.mul_right v
  have h₂ := (slope_spec hm hu hv).2.2.mul_right y
  rw [h, mul_right_comm] at h₁
  exact (h₁.symm.trans h₂).eq_of_lt_of_lt (small_cross hx' hv') (small_cross hu' hy')
end Erdos943
end

-- JSP784.Savings
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos943
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Unbounded (cost)
open ShortDivisors
lemma saving {n g m a b : ℕ} (hn : 0 < n) (h : Pair n g m a b) {δ : ℝ}
    (he : (n : ℝ) ^ δ < (remPart n a : ℝ) ∨ (n : ℝ) ^ δ < (remPart n b : ℝ)) :
    log ((away n a * away n b : ℕ) : ℝ) ≤ log m - δ / 2 * log n := by
  obtain ⟨hp, hx⟩ := h.positive hn
  obtain ⟨hq, hy⟩ := h.flip.positive hn
  have hm : 0 < m := h.sum ▸ Nat.add_pos_left h.pos _
  have ha : (remPart n a : ℝ) * (away n a : ℝ)^2 ≤ (m:ℝ) := by
    exact_mod_cast (h.split hn).le.trans (by have := h.sum; omega)
  have hb : (remPart n b : ℝ) * (away n b : ℝ)^2 ≤ (m:ℝ) := by
    exact_mod_cast (h.flip.split hn).le.trans (by have := h.sum; omega)
  have h₁ := Real.log_le_log (by positivity) ha
  have h₂ := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h₁ h₂
  have hs : (n : ℝ) ^ δ ≤ (remPart n a : ℝ) * remPart n b := by
    rcases he with hl|hl
    · exact hl.le.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hq))
    · exact hl.le.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hp))
  have h₃ := Real.log_le_log (by positivity) hs
  rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity)] at h₃
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  norm_num at h₁ h₂
  linarith
theorem exceptional (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ n g m : ℕ, 0 < n → ∀ S : Finset ℕ,
      (∀ a ∈ S, Pair n g m a (m-a) ∧
        ((n : ℝ)^δ < remPart n a ∨ (n : ℝ)^δ < remPart n (m-a))) → S.card ≤ B := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / δ)
  have hk' : 0 < (k : ℝ) * (δ / 2 - δ / 4) - 1 := by
    linarith [(div_lt_iff₀ hδ).mp hk]
  obtain ⟨P, hp, hc⟩ := jointRadicalBound (Fin k) (δ / 4) (by positivity)
  obtain ⟨C, huv⟩ := hc 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (C * cost 1 ℚ / (k * (δ / 2 - δ / 4) - 1)))
  refine ⟨max N P.totalDegree, ?_⟩
  intro n g m hn S hS
  by_cases hem : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hem]
  obtain ⟨u, hu⟩ := hem
  have hu' := (hS u hu).1
  have hm : 0 < m := by have := hu'.sum; have := hu'.pos; omega
  have hmn : m ∣ n := hu'.scale ▸ dvd_mul_left _ _
  have hmle := Nat.le_of_dvd hn hmn
  have hlt (a) (ha : a ∈ S) : a < m := by have := (hS a ha).1.pos'; omega
  by_cases hnN : n < N
  · have hsub : S ⊆ range N := fun d hd => mem_range.mpr ((hlt d hd).trans (hmle.trans_lt hnN))
    exact (card_le_card hsub).trans (by simp)
  refine le_trans ?_ (le_max_right _ _)
  by_contra! hcard
  let T := S.image (fun a : ℕ => (a : ℚ)/m)
  have ht : T.card = S.card := by
    apply card_image_of_injOn
    intro d _ e _ he
    exact_mod_cast (div_left_inj' (by positivity : (m : ℚ) ≠ 0)).mp he
  obtain ⟨z, hz, hzP⟩ := avoid hp T (by omega)
  choose a ha he using (fun i => mem_image.mp (hz i))
  let b := fun i => m - a i
  have hh (i) : Pair n g m (a i) (b i) := (hS _ (ha i)).1
  have hz₀ (i) : z i ≠ 0 := by
    rw [← he i]
    have := (hh i).pos
    positivity
  have hz₁ (i) : z i ≠ 1 := by
    rw [← he i]
    exact ((div_lt_one (by positivity)).mpr (by exact_mod_cast hlt _ (ha i))).ne
  have hs : (∑ i, height (z i)) = k * log m := by
    have h (i) : height (z i) = log m := by
      rw [← he i, height_ratio (hlt _ (ha i)).le hm (hh i).cop_m]
    simp [h]
  let D (i) := away n (a i) * away n (b i)
  let M := n * ∏ i, D i
  have hd (i) : 0 < D i := Nat.mul_pos ((hh i).positive hn).2 ((hh i).flip.positive hn).2
  have hM : 0 < M := Nat.mul_pos hn (prod_pos fun i _ => hd i)
  have hgood (w : FinPlace ℚ) (hw : w.abv (M : ℚ) = 1) (i) :
      w.abv (z i) = 1 ∧ w.abv (1 - z i) = 1 := by
    have hw₀ := unit_of_dvd w hw (show n ∣ M from dvd_mul_right _ _)
    have hw₁ := unit_of_dvd w hw₀ hmn
    have hD : D i ∣ M := (dvd_prod_of_mem D (mem_univ i)).trans (dvd_mul_left _ _)
    have hwa := unit_away (hh i).pos hw₀ (unit_of_dvd w hw ((dvd_mul_right _ _).trans hD))
    have hwb := unit_away (hh i).pos' hw₀ (unit_of_dvd w hw ((dvd_mul_left _ _).trans hD))
    rw [← he i]
    have heq : 1 - (a i : ℚ) / m = (b i : ℚ) / m := by
      rw [one_sub_div (by positivity), show b i = m - a i from rfl, Nat.cast_sub (hlt _ (ha i)).le]
    rw [heq, map_div₀, map_div₀, hwa, hwb, hw₁, div_one]
    exact ⟨rfl,rfl⟩
  have hrad := radical_le z hz₀ hz₁ hM hgood
  have hp' : ∀ i ∈ (univ : Finset (Fin k)), (D i : ℝ) ≠ 0 :=
    fun i _ => by exact_mod_cast (hd i).ne'
  unfold M at hrad
  rw [Nat.cast_mul, Nat.cast_prod, Real.log_mul (by positivity) (prod_ne_zero_iff.mpr hp'),
    Real.log_prod hp'] at hrad
  have hsave : ∑ i, log (D i : ℝ) ≤ k * (log m - δ / 2 * log n) := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => saving hn (hh i) (hS _ (ha i)).2)
  have hl := huv ℚ z hzP hz₀ hz₁
  rw [hs] at hl
  have hlarge : C * cost 1 ℚ < (log n) * (k * (δ / 2 - δ / 4) - 1) := by
    rw [← div_lt_iff₀ hk', Real.lt_log_iff_exp_lt (by positivity)]
    exact hN.trans_le (by exact_mod_cast le_of_not_gt hnN)
  have hlog := Real.log_le_log (show (0:ℝ) < m by positivity)
    (show (m:ℝ) ≤ n by exact_mod_cast hmle)
  linarith only [hlarge, hl, hrad, hsave,
    mul_le_mul_of_nonneg_left hlog (show 0 ≤ k * δ by positivity)]
end Erdos943
end

-- JSP784.Count
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos943
lemma Pair.facts {n g m a b : ℕ} (hn : 0 < n) (h : Pair n g m a b) :
    (away n a).Coprime m ∧ (remPart n a).Coprime m ∧ (away n a)^2 < m := by
  have hd : (away n a)^2 ∣ a := ⟨remPart n a, by rw [mul_comm, h.split hn]⟩
  have hd' : remPart n a ∣ a := ⟨_, (h.split hn).symm⟩
  refine ⟨h.cop_m.of_dvd_left ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd),
    h.cop_m.of_dvd_left hd', (Nat.le_of_dvd h.pos hd).trans_lt ?_⟩
  have := h.pos'
  have := h.sum
  omega
private def label (n m a : ℕ) : ℕ := slope m (away n a) (away n (m-a))
private lemma label_data {n g m a : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : Pair n g m a (m-a)) :
    label n m a < m ∧ (label n m a).Coprime m ∧
    remPart n a * (label n m a)^2 + remPart n (m-a) ≡ 0 [MOD m] := by
  have ha := (h.facts hn).1
  have hb := (h.flip.facts hn).1
  have hs := slope_spec hm ha hb
  refine ⟨hs.1, hs.2.1, slope_eq hm ?_ ha hb⟩
  rw [h.split hn, h.flip.split hn, h.sum]
private lemma same_label {n g m a b : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ha : Pair n g m a (m-a)) (hb : Pair n g m b (m-b))
    (hs : remPart n a = remPart n b) (ht : remPart n (m-a) = remPart n (m-b))
    (hl : label n m a = label n m b) : a = b := by
  have h₁ := ha.facts hn
  have h₂ := ha.flip.facts hn
  have h₃ := hb.facts hn
  have h₄ := hb.flip.facts hn
  have hcross := slope_unique hm h₁.1 h₂.1 h₃.1 h₄.1 h₁.2.2 h₂.2.2 h₃.2.2 h₄.2.2 hl
  have h₅ : a * (m-b) = b * (m-a) := by
    calc
      _ = (remPart n a * (away n a)^2) * (remPart n (m-b) * (away n (m-b))^2) := by
        rw [ha.split hn, hb.flip.split hn]
      _ = remPart n a * remPart n (m-b) * (away n a * away n (m-b))^2 := by ring
      _ = (remPart n b * (away n b)^2) * (remPart n (m-a) * (away n (m-a))^2) := by
        rw [hcross, hs, ht]; ring
      _ = _ := by rw [hb.split hn, ha.flip.split hn]
  apply Nat.eq_of_mul_eq_mul_right hm
  calc
    a*m = a*b + a*(m-b) := by rw [← mul_add, hb.sum]
    _ = b*m := by rw [h₅, mul_comm a b, ← mul_add, ha.sum]
private lemma fixed_count {n g m s t : ℕ} (hn : 0 < n) (hm : 0 < m) {S : Finset ℕ}
    (h : ∀ a ∈ S, Pair n g m a (m-a) ∧ remPart n a = s ∧ remPart n (m-a) = t) :
    S.card ≤ 2 * m.divisors.card := by
  have hi : Set.InjOn (label n m) ↑S := by
    intro a ha b hb
    obtain ⟨ha', has, hat⟩ := h a ha
    obtain ⟨hb', hbs, hbt⟩ := h b hb
    exact same_label hn hm ha' hb' (has.trans hbs.symm) (hat.trans hbt.symm)
  rw [← card_image_of_injOn hi]
  apply root_count hm
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have he := label_data hn hm (h a ha).1
    exact ⟨he.1, he.2.1⟩
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  obtain ⟨ha', has, hat⟩ := h a ha
  obtain ⟨hb', hbs, hbt⟩ := h b hb
  have hx' := (label_data hn hm ha').2.2
  have hy' := (label_data hn hm hb').2.2
  rw [← has] at hbs
  rw [← hat] at hbt
  rw [hbs, hbt] at hy'
  exact Nat.ModEq.cancel_left_of_coprime (ha'.facts hn).2.1.symm.gcd_eq_one
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (hx'.trans hy'.symm))
theorem primitive_count (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ n g m : ℕ, 0 < n → 0 < m → ∀ S : Finset ℕ,
      (∀ a ∈ S, Pair n g m a (m-a)) →
      S.card ≤ B + (2 * m.divisors.card) * (⌊(n : ℝ)^δ⌋₊ + 1)^2 := by
  obtain ⟨B, hB⟩ := exceptional δ hδ
  refine ⟨B, ?_⟩
  intro n g m hn hm S hS
  let p (a : ℕ) := (n : ℝ)^δ < remPart n a ∨ (n : ℝ)^δ < remPart n (m-a)
  have he : (S.filter p).card ≤ B := by
    apply hB n g m hn
    intro a ha
    exact ⟨hS _ (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  rw [← card_filter_add_card_filter_not (s := S) p]
  apply Nat.add_le_add he
  let R := range (⌊(n : ℝ)^δ⌋₊ + 1)
  let f (a : ℕ) := (remPart n a, remPart n (m-a))
  have hmaps : ∀ a ∈ S.filter (fun a => ¬p a), f a ∈ R ×ˢ R := by
    intro a ha
    obtain ⟨ha₁, ha₂⟩ := not_or.mp (mem_filter.mp ha).2
    exact mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_not_gt ha₁))),
       mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_not_gt ha₂)))⟩
  rw [show (⌊(n : ℝ)^δ⌋₊ + 1)^2 = (R ×ˢ R).card by simp [R, sq]]
  apply card_le_mul_card_image_of_maps_to hmaps
  intro st _
  refine fixed_count (s := st.1) (t := st.2) (g := g) hn hm ?_
  intro a ha
  obtain ⟨ha₁, ha₂⟩ := mem_filter.mp ha
  exact ⟨hS _ (mem_filter.mp ha₁).1, congrArg Prod.fst ha₂, congrArg Prod.snd ha₂⟩
end Erdos943
end

-- JSP784.Tau
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos943
theorem tau_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ) ≤ K * ((n : ℝ) ^ δ)^2 := by
  obtain ⟨B, hB⟩ := ShortDivisors.short_interval δ hδ
  refine ⟨(B + 1 : ℝ) * (2/δ + 1), by positivity, ?_⟩
  intro n hn
  let x := (n : ℝ)^δ
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 ≤ x := Real.one_le_rpow hn' hδ.le
  have hxp : 0 < x := zero_lt_one.trans_le hx
  let f := fun d : ℕ => ⌊log d * (2*x)⌋₊
  let R := range (f n + 1)
  have hmaps (a) (ha : a ∈ n.divisors) : f a ∈ R := by
    have hd := (Nat.mem_divisors.mp ha).1
    have hap := Nat.pos_of_dvd_of_pos hd hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_right
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_of_dvd hn hd)) (by positivity))))
  have hg : 1/(2*x) ≤ log (1 + (n:ℝ)^(-δ)) := by
    rw [Real.rpow_neg (by positivity)]
    have ht : 0 < x⁻¹ := by positivity
    have hle : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + x⁻¹ by positivity)
    apply le_trans _ h
    rw [show 1/(2*x) = x⁻¹ / 2 by ring, le_sub_comm, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  have hc : n.divisors.card ≤ B * (f n + 1) := by
    rw [← card_range (f n+1)]
    apply card_le_mul_card_image_of_maps_to hmaps
    intro i _
    apply hB n hn (exp (i / (2*x))) (exp_pos _)
    intro d hd
    obtain ⟨hdiv, he⟩ := mem_filter.mp hd
    have hd' := (Nat.mem_divisors.mp hdiv).1
    have hdp := Nat.pos_of_dvd_of_pos hd' hn
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hdp
    have hd0 : 0 < (d:ℝ) := by positivity
    subst i
    refine ⟨hd', ?_, ?_⟩
    · rw [← Real.le_log_iff_exp_le hd0, div_le_iff₀ (by positivity)]
      exact Nat.floor_le (mul_nonneg (Real.log_nonneg hd1) (by positivity))
    · rw [← Real.log_le_log_iff hd0 (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_exp]
      refine le_trans ?_ (add_le_add_right hg _)
      rw [← add_div, le_div_iff₀ (by positivity)]
      exact (Nat.lt_floor_add_one _).le
  have hc' : (n.divisors.card : ℝ) ≤ (B:ℝ) * ((f n : ℝ) + 1) := by exact_mod_cast hc
  have hlog := Real.log_le_sub_one_of_pos hxp
  change log ((n : ℝ)^δ) ≤ x - 1 at hlog
  rw [Real.log_rpow (by positivity)] at hlog
  have h₁ : (f n : ℝ) ≤ log n * (2*x) := Nat.floor_le
    (mul_nonneg (Real.log_nonneg hn') (by positivity))
  have h₂ : log n * (2*x) ≤ 2/δ * x^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_right hlog hxp.le]
  have h₃ : (f n : ℝ) + 1 ≤ (2/δ + 1) * x^2 := by
    nlinarith [h₁.trans h₂, one_le_pow₀ hx (n := 2)]
  rw [mul_assoc]
  exact hc'.trans (mul_le_mul (by linarith) h₃ (by positivity) (by positivity))
end Erdos943
end

-- JSP784.Total
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos943
open Nat
def good (n : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter fun p => 0 < p.1 ∧ 0 < p.2 ∧ Powerful p.1 ∧ Powerful p.2
private lemma primitive {n g : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ good n) (hg : Nat.gcd p.1 p.2 = g) :
    Pair n g (n/g) (p.1/g) (n/g - p.1/g) := by
  obtain ⟨hm, h₁, h₂, ha, hb⟩ := mem_filter.mp hp
  have he : p.1 + p.2 = n := mem_antidiagonal.mp hm
  have ha' : g ∣ p.1 := hg ▸ Nat.gcd_dvd_left p.1 p.2
  have hb' : g ∣ p.2 := hg ▸ Nat.gcd_dvd_right p.1 p.2
  have hg' : 0 < g := Nat.pos_of_dvd_of_pos ha' h₁
  have hgn : g ∣ n := he ▸ dvd_add ha' hb'
  have hsum : p.1/g + p.2/g = n/g := by rw [← Nat.add_div_of_dvd_right ha', he]
  rw [show n/g - p.1/g = p.2/g by rw [← hsum, Nat.add_sub_cancel_left]]
  refine ⟨Nat.div_pos (Nat.le_of_dvd h₁ ha') hg', Nat.div_pos (Nat.le_of_dvd h₂ hb') hg',
    hsum, ?_, ?_, ?_, Nat.mul_div_cancel' hgn⟩
  · subst g
    exact Nat.coprime_div_gcd_div_gcd hg'
  · rwa [Nat.mul_div_cancel' ha']
  · rwa [Nat.mul_div_cancel' hb']
theorem total_count (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ n : ℕ, 0 < n →
      (good n).card ≤ (B + (2 * n.divisors.card) * (⌊(n : ℝ)^δ⌋₊ + 1)^2) *
        n.divisors.card := by
  obtain ⟨B, hB⟩ := primitive_count δ hδ
  refine ⟨B, fun n hn => ?_⟩
  let f := fun p : ℕ × ℕ => Nat.gcd p.1 p.2
  have hmaps : ∀ p ∈ good n, f p ∈ n.divisors := by
    intro p hp
    have he := mem_antidiagonal.mp (mem_filter.mp hp).1
    exact Nat.mem_divisors.mpr ⟨he ▸ dvd_add (Nat.gcd_dvd_left p.1 p.2)
      (Nat.gcd_dvd_right p.1 p.2), hn.ne'⟩
  apply card_le_mul_card_image_of_maps_to hmaps
  intro g hg
  have hd := (Nat.mem_divisors.mp hg).1
  have hg' := Nat.pos_of_dvd_of_pos hd hn
  have hm : 0 < n/g := Nat.div_pos (Nat.le_of_dvd hn hd) hg'
  let S := (good n).filter fun p => f p = g
  let F := fun p : ℕ × ℕ => p.1/g
  have hdata (p) (hp : p ∈ S) : p.1 + p.2 = n ∧ g ∣ p.1 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    exact ⟨mem_antidiagonal.mp (mem_filter.mp h₁).1, h₂ ▸ Nat.gcd_dvd_left p.1 p.2⟩
  have hi : Set.InjOn F ↑S := by
    intro p hp q hq hh
    obtain ⟨he, hd₁⟩ := hdata p hp
    obtain ⟨he', hd₂⟩ := hdata q hq
    have heq : p.1 = q.1 := by
      change p.1/g = q.1/g at hh
      rw [← Nat.mul_div_cancel' hd₁, hh, Nat.mul_div_cancel' hd₂]
    exact Prod.ext heq (by omega)
  change S.card ≤ _
  rw [← Finset.card_image_of_injOn hi]
  have hc := hB n g (n/g) hn hm (S.image F) (by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    exact primitive (mem_filter.mp hp).1 (mem_filter.mp hp).2)
  exact hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Finset.card_le_card (Nat.divisors_subset_of_dvd hn.ne' (Nat.div_dvd_of_dvd hd))))) _)
end Erdos943
end

-- JSP784
noncomputable section
open Nat Filter Real
open scoped Classical
namespace Erdos943
private lemma estimate {x t k a b : ℝ} (hx : 1 ≤ x) (hk : 0 < k) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ k * x^2) (ha : 0 ≤ a) (ha' : a ≤ x + 1) :
    (b + 2*t*a^2)*t ≤ (b*k + 8*k^2)*x^6 := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have ha'' : a^2 ≤ (2*x)^2 := pow_le_pow_left₀ ha (by linarith) 2
  calc
    _ ≤ (b + 2*(k*x^2)*(2*x)^2)*(k*x^2) := by
      gcongr
    _ = b*k*x^2 + 8*k^2*x^6 := by ring
    _ ≤ b*k*x^6 + 8*k^2*x^6 := by
      have h₁ : x^2 ≤ x^6 := pow_le_pow_right₀ hx (by decide)
      gcongr
    _ = _ := by ring
theorem subpower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((good n).card : ℝ) ≤ (n : ℝ)^ε := by
  let δ := ε/7
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨B, hB⟩ := total_count δ hδ
  obtain ⟨K, hK, ht⟩ := tau_bound δ hδ
  let c : ℝ := B*K + 8*K^2
  have hl : Tendsto (fun n : ℕ => (n : ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hl.eventually (eventually_ge_atTop c)] with n hn hlarge
  have hn' : 0 < n := hn
  have hnR : 0 < (n : ℝ) := by positivity
  let x := (n : ℝ)^δ
  have hx : 1 ≤ x := one_le_rpow (by exact_mod_cast hn) hδ.le
  have hq := Nat.cast_le (α := ℝ) |>.mpr (hB n hn')
  push_cast at hq
  refine hq.trans ((estimate hx hK (by positivity) (by positivity) (ht n hn') (by positivity)
    (add_le_add_left (Nat.floor_le (by positivity)) 1)).trans ?_)
  calc
    c * x^6 ≤ x * x^6 := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = x^7 := by ring
    _ = (n : ℝ)^ε := by
      unfold x
      rw [← Real.rpow_mul_natCast hnR.le]
      congr 1
      unfold δ
      norm_num
end Erdos943
end

-- Frozen positive ordered count
open Filter

theorem Conjectures.Erdos.P943 :
(
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let powerful (a : ℕ) := 0 < a ∧ ∀ p ∈ a.primeFactors, p^2 ∣ a;
let rep (n : ℕ) := ((Finset.range (n+1)).filter (fun a => powerful a ∧ powerful (n-a))).card;
∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (rep n : ℝ) ≤ (n : ℝ)^ε
) := by
  classical
  intro powerful rep ε hε
  filter_upwards [Erdos943.subpower ε hε] with n hn
  apply le_trans _ hn
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun a : ℕ => (a, n - a))
  · intro a ha
    have hmem := (@Finset.mem_filter ℕ (fun a => powerful a ∧ powerful (n-a))
      (fun _ => Classical.propDecidable _) (Finset.range (n+1)) a).mp ha
    obtain ⟨har, ⟨ha₀, ha'⟩, ⟨hb₀, hb'⟩⟩ := hmem
    have hle : a ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp har)
    exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hle),
      ha₀, hb₀, ha', hb'⟩
  · intro a _ b _ he
    exact congrArg Prod.fst he
