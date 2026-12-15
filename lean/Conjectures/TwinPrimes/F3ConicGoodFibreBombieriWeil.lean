import Mathlib
import Conjectures.Goldbach.TgfqtLong.Stepanov
import Conjectures.TwinPrimes.F3ConicDerivativeSurjectivityAndPellet
import Conjectures.TwinPrimes.FqtBezoutUnitsAndProgressionAvg
import Conjectures.TwinPrimes.FqtPelletDerivativeFiber

/-!
# Exponential cancellation on individual good characteristic-three fibres

The good-fibre conditions are those of nap, fq-char3-two-point-chowla,
revision 9247f3c8, Proposition 3.2. Two simplifications are useful here.
Repeated prime powers are retained as bounded local weights in the same bins
as the small simple primes, so no preliminary residue partition is needed.
After differencing those bins, a coset-square estimate reduces the final
short box to complete pure quadratic correlations. Thus the verified
Stepanov bound suffices, without a mixed character sum theorem.

The proof uses the verified FqtPellet resultant and discriminant formulas,
the ConicFiber derivative coordinates, and TgfqtLongProof.Stepanov.
-/

/-!
# Completion of a quadratic character sum on a short additive box

For an injected finite additive group H in a finite field K the coset-square
identity majorizes a single incomplete square by a sum of complete correlations.
This avoids mixed additive/multiplicative character sums altogether.
-/
namespace ConicGoodFibre
open Finset

section Group
variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

theorem coset_square (φ : H →+ G) (hi : Function.Injective φ) (f : G → ℝ) :
    (∑ u : H, f (φ u)) ^ 2 ≤ ∑ u : H, ∑ x : G, f x * f (x + φ u) := by
  classical
  let A : G → ℝ := fun x => ∑ u : H, f (x + φ u)
  have hA (x : G) (u : H) : A (x + φ u) = A x := by
    simp only [A, add_assoc, ← map_add]
    exact Equiv.sum_comp (Equiv.addLeft u) (fun v => f (x + φ v))
  have h0 (u : H) : A (φ u) = ∑ v : H, f (φ v) := by
    simpa [A] using hA 0 u
  have ho (u : H) : (∑ x : G, f (x + φ u) * A (x + φ u)) = ∑ x : G, f x * A x :=
    Equiv.sum_comp (Equiv.addRight (φ u)) (fun x => f x * A x)
  have hp : (0 : ℝ) < Fintype.card H := by positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ∑ x ∈ univ.image φ, (A x) ^ 2 := by
      rw [sum_image hi.injOn]
      simp only [h0, sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ x : G, (A x) ^ 2 := sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
    _ = ∑ u : H, ∑ x : G, f (x + φ u) * A (x + φ u) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp_rw [hA, ← sum_mul, sq]
      rfl
    _ = _ := by
      simp only [ho, sum_const, card_univ, nsmul_eq_mul]
      congr 1
      rw [sum_comm (s := univ) (t := (univ : Finset G))]
      simp only [A, mul_sum]

end Group

section Quadratic
variable {K H : Type*} [Field K] [Fintype K] [DecidableEq K] [AddCommGroup H] [Fintype H]

noncomputable def qProd (s : Finset K) (x : K) : ℝ :=
  (quadraticChar K (∏ y ∈ s, (x - y)) : ℝ)

theorem qProd_abs_le_one (s : Finset K) (x : K) : |qProd s x| ≤ 1 := by
  by_cases hz : ∏ y ∈ s, (x - y) = 0
  · simp [qProd, hz]
  rcases quadraticChar_dichotomy hz with h | h <;> simp [qProd, h]

def diffSet (s : Finset K) : Finset K := (s ×ˢ s).image (fun p => p.1 - p.2)

omit [Fintype K] in
theorem diffSet_card (s : Finset K) : (diffSet s).card ≤ s.card ^ 2 := by
  unfold diffSet
  exact card_image_le.trans (by rw [card_product, sq])

omit [Fintype K] in
theorem disjoint_shift (s : Finset K) (u : K) (hu : u ∉ diffSet s) :
    Disjoint s (s.image (· - u)) := by
  apply disjoint_left.mpr
  intro y hy hy'
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy'
  exact hu (mem_image.mpr ⟨(z, z - u), mem_product.mpr ⟨hz, hy⟩, by simp⟩)

theorem qProd_shift (s : Finset K) (u : K) (hu : u ∉ diffSet s) (x : K) :
    qProd s x * qProd s (x + u) = qProd (s ∪ s.image (· - u)) x := by
  have hi : Function.Injective (fun y : K => y - u) := fun _ _ h => sub_left_inj.mp h
  unfold qProd
  rw [prod_union (disjoint_shift s u hu), prod_image hi.injOn, map_mul, Int.cast_mul]
  simp_rw [sub_sub_eq_add_sub]

theorem qProd_corr (hK : ringChar K ≠ 2) (s : Finset K) (hs : s.Nonempty) (u : K) :
    (∑ x : K, qProd s x * qProd s (x + u)) ≤
      (if u ∈ diffSet s then (Fintype.card K : ℝ) else 0) +
        32 * (s.card : ℝ) * Real.sqrt (Fintype.card K) := by
  by_cases hu : u ∈ diffSet s
  · rw [ite_eq_left hu]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ ∑ _ : K, (1 : ℝ) := by
        refine sum_le_sum fun x _ => (le_abs_self _).trans ?_
        rw [abs_mul]
        simpa using mul_le_mul (qProd_abs_le_one s x) (qProd_abs_le_one s (x + u))
          (abs_nonneg _) zero_le_one
      _ = _ := by simp
  · rw [ite_eq_right hu, zero_add]
    simp_rw [qProd_shift s u hu]
    let t := s ∪ s.image (· - u)
    have ht : t.Nonempty := hs.mono subset_union_left
    have htc : t.card ≤ s.card + s.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have htc' : (t.card : ℝ) ≤ (s.card : ℝ) + s.card := by exact_mod_cast htc
    have hw := TgfqtLongProof.Stepanov.FiniteField.abs_sum_quadraticChar_prod_sub_le hK ht
    refine (le_abs_self _).trans (hw.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

theorem quadratic_short_box (hK : ringChar K ≠ 2) (s : Finset K) (hs : s.Nonempty)
    (φ : H →+ K) (hi : Function.Injective φ) :
    (∑ u : H, qProd s (φ u)) ^ 2 ≤
      (s.card : ℝ)^2 * Fintype.card K +
      Fintype.card H * (32 * (s.card : ℝ) * Real.sqrt (Fintype.card K)) := by
  classical
  let bad := univ.filter (fun u : H => φ u ∈ diffSet s)
  have hb : bad.card ≤ s.card ^ 2 := by
    rw [← card_image_of_injective bad hi]
    refine (card_le_card ?_).trans (diffSet_card s)
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hu).2
  refine (coset_square φ hi (qProd s)).trans ?_
  refine (sum_le_sum fun u _ => qProd_corr hK s hs (φ u)).trans ?_
  rw [sum_add_distrib, ← sum_filter]
  simp only [sum_const, nsmul_eq_mul, card_univ]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hb)
    (Nat.cast_nonneg _)) _
end Quadratic
end ConicGoodFibre

/-!
# Repeated van der Corput for periodic weights on a short box

A single shift group U is used for every bin. The exceptional shifts are
counted inductively: at each step, at most |S|^2 shifts collide, where S
is the set of simple roots up to that point.
-/
namespace ConicGoodFibre
open Finset
open scoped BigOperators

section VdC
variable {G U : Type*} [AddCommGroup G] [AddCommGroup U] [Fintype G] [Fintype U]

theorem avg_periodic_shift (φ : U →+ G) (g f : G → ℝ)
    (hp : ∀ (x : G) (u : U), g (x + φ u) = g x) :
    (𝔼 x : G, g x * f x) = 𝔼 x : G, g x * 𝔼 u : U, f (x + φ u) := by
  simp_rw [mul_expect]
  rw [expect_comm]
  symm
  have h (u : U) : (𝔼 x : G, g x * f (x + φ u)) = 𝔼 x : G, g x * f x := by
    refine Fintype.expect_equiv (Equiv.addRight (φ u)) _ _ fun x => ?_
    change g x * f (x + φ u) = g (x + φ u) * f (x + φ u)
    rw [hp]
  simp_rw [h, Fintype.expect_const]

theorem vdc_step (φ : U →+ G) (g f : G → ℝ)
    (hg : ∀ x, |g x| ≤ 1) (hp : ∀ (x : G) (u : U), g (x + φ u) = g x) :
    |𝔼 x : G, g x * f x| ^ 2 ≤ 𝔼 u : U, |𝔼 x : G, f x * f (x + φ u)| := by
  let A (x : G) := 𝔼 u : U, f (x + φ u)
  have hA (x : G) (u : U) : A (x + φ u) = A x := by
    simp only [A, add_assoc, ← map_add]
    exact Fintype.expect_equiv (Equiv.addLeft u) _ _ (fun _ => rfl)
  have hG : (𝔼 x : G, g x ^ 2) ≤ 1 := by
    refine expect_le univ_nonempty fun x _ => ?_
    simpa using pow_le_pow_left₀ (abs_nonneg (g x)) (hg x) 2
  have he : (𝔼 x : G, A x ^ 2) = 𝔼 u : U, 𝔼 x : G, f x * f (x + φ u) := by
    calc
      _ = 𝔼 x : G, A x * f x := by
        rw [avg_periodic_shift φ A f hA]
        simp only [A, sq]
      _ = 𝔼 x : G, f x * A x := expect_congr rfl fun x _ => mul_comm _ _
      _ = _ := by simp only [A, mul_expect]; rw [expect_comm]
  rw [sq_abs, avg_periodic_shift φ g f hp]
  refine (expect_mul_sq_le_sq_mul_sq univ g A).trans ?_
  have hnn : 0 ≤ 𝔼 x : G, A x ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  refine (mul_le_mul_of_nonneg_right hG hnn).trans ?_
  rw [one_mul, he]
  exact expect_le_expect fun _ _ => le_abs_self _

end VdC

section Bins
variable {G K : Type*} [AddCommGroup G] [Field K]

inductive ByBins (U : Type*) [AddCommGroup U] (ψ : G →+ K) : ℕ → (G → ℝ) → Prop
  | nil : ByBins U ψ 0 (fun _ => 1)
  | cons {j : ℕ} {g f : G → ℝ} (φ : U →+ G) (hi : Function.Injective (ψ.comp φ))
      (hg : ∀ x, |g x| ≤ 1) (hp : ∀ (x : G) (u : U), g (x + φ u) = g x)
      (hf : ByBins U ψ j f) : ByBins U ψ (j+1) (fun x => g x * f x)

variable {U : Type*} [AddCommGroup U] {ψ : G →+ K} {j : ℕ} {f : G → ℝ}

theorem ByBins.abs_le (h : ByBins U ψ j f) (x : G) : |f x| ≤ 1 := by
  induction h with
  | nil => simp
  | cons φ hi hg hp hf ih =>
    rw [abs_mul]
    simpa using mul_le_mul (hg x) ih (abs_nonneg _) zero_le_one

theorem ByBins.diff (h : ByBins U ψ j f) (t : G) :
    ByBins U ψ j (fun x => f x * f (x + t)) := by
  induction h with
  | nil => simpa using (ByBins.nil (U:=U) (ψ:=ψ))
  | @cons i g f φ hi hg hp hf ih =>
    have hgp (x : G) : |g x * g (x + t)| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul (hg x) (hg (x + t)) (abs_nonneg _) zero_le_one
    have hper (x : G) (u : U) : g (x + φ u) * g (x + φ u + t) = g x * g (x + t) := by
      rw [hp, add_right_comm x (φ u) t, hp]
    convert ByBins.cons (g := fun x => g x * g (x + t)) φ hi hgp hper ih using 1
    funext x
    ring

end Bins

section Iteration
variable {G U K : Type*} [AddCommGroup G] [AddCommGroup U] [Field K]
variable [Fintype G] [Fintype U] [Fintype K] [DecidableEq K]

theorem complete_cost {D : ℕ} {w u : ℝ} (hw : 1 ≤ w) (hu : w^2 ≤ u) :
    ((D : ℝ)^2 + 32 * D) / u ≤ (((D : ℝ) + 32) / w)^2 := by
  have hp : 0 < w := lt_of_lt_of_le zero_lt_one hw
  rw [div_pow]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hu).trans
    (div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) D]) (sq_nonneg w))

theorem shift_cost {d D : ℕ} {w u : ℝ} (hd : d ≤ D) (hw : 1 ≤ w) (hu : w^2 ≤ u) :
    (d : ℝ)^2 / u + ((D : ℝ) + 32) / w^2 ≤ (((D : ℝ) + 32) / w)^2 := by
  have hp : 0 < w := lt_of_lt_of_le zero_lt_one hw
  have hle : (d : ℝ) ≤ D := by exact_mod_cast hd
  calc
    _ ≤ (D : ℝ)^2 / w^2 + ((D : ℝ) + 32) / w^2 := by
        gcongr
    _ ≤ _ := by
      rw [← add_div, div_pow]
      exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) D]) (sq_nonneg _)

omit [Fintype K] in
theorem collision_cost (φ : U →+ K) (hi : Function.Injective φ) (s : Finset K) :
    (𝔼 u : U, if φ u ∈ diffSet s then (1 : ℝ) else 0) ≤
      (s.card : ℝ)^2 / Fintype.card U := by
  classical
  let bad := univ.filter (fun u : U => φ u ∈ diffSet s)
  have hb : bad.card ≤ s.card ^ 2 := by
    rw [← card_image_of_injective bad hi]
    refine (card_le_card ?_).trans (diffSet_card s)
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hu).2
  rw [expect_eq_sum_div_card, ← sum_filter, sum_const]
  simp only [nsmul_eq_mul, mul_one, card_univ]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)

/-- If the image of ψ is large enough for completion and the shifts in
    every bin range over U injectively modulo ψ, all bins can be removed
    at the cost of j successive square roots. -/
theorem by_bins_bound (ψ : G →+ K) (D : ℕ)
    (hfinal : ∀ s : Finset K, s.Nonempty → s.card ≤ D →
      |𝔼 x : G, qProd s (ψ x)| ^ 2 ≤ ((D : ℝ)^2 + 32 * D) / Fintype.card U)
    (j : ℕ) (f : G → ℝ) (h : ByBins U ψ j f)
    (s : Finset K) (hs : s.Nonempty) (hsD : s.card * 2^j ≤ D)
    (w : ℝ) (hw : 1 ≤ w) (hu : w^(2^(j+1) : ℕ) ≤ Fintype.card U) :
    |𝔼 x : G, f x * qProd s (ψ x)| ≤ ((D : ℝ) + 32) / w := by
  induction j generalizing f s w with
  | zero =>
    cases h
    simp only [pow_zero, mul_one] at hsD
    simp only [one_mul]
    apply le_of_sq_le_sq _ (by positivity)
    exact (hfinal s hs hsD).trans (complete_cost hw (by simpa using hu))
  | succ j ih =>
    cases h with
    | @cons _ g f φ hi hg hp hf =>
      have hsq : 1 ≤ w ^ 2 := one_le_pow₀ hw
      have hroom : w ^ 2 ≤ (Fintype.card U : ℝ) := by
        refine (pow_le_pow_right₀ hw ?_).trans hu
        have h1 : 1 ≤ 2^(j+1) := Nat.one_le_two_pow
        rw [pow_succ]
        omega
      have hsmall : s.card ≤ D := (Nat.le_mul_of_pos_right _ (by positivity)).trans hsD
      let R (x : G) := f x * qProd s (ψ x)
      have hR (x : G) : |R x| ≤ 1 := by
        dsimp only [R]
        rw [abs_mul]
        simpa using mul_le_mul (hf.abs_le x) (qProd_abs_le_one s (ψ x))
          (abs_nonneg _) zero_le_one
      have hpoint (u : U) :
          |𝔼 x : G, R x * R (x + φ u)| ≤
            (if (ψ.comp φ) u ∈ diffSet s then (1 : ℝ) else 0) + ((D : ℝ) + 32) / w^2 := by
        by_cases hb : (ψ.comp φ) u ∈ diffSet s
        · rw [ite_eq_left hb]
          refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
          refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun x _ => ?_)
          rw [abs_mul]
          simpa using mul_le_mul (hR x) (hR (x + φ u)) (abs_nonneg _) zero_le_one
        rw [ite_eq_right hb, zero_add]
        let t := s ∪ s.image (· - ψ (φ u))
        have ht : t.Nonempty := hs.mono subset_union_left
        have htc : t.card ≤ s.card + s.card :=
          (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
        have htD : t.card * 2^j ≤ D := by
          refine (Nat.mul_le_mul_right _ htc).trans ?_
          rw [← two_mul, mul_right_comm, mul_comm (2 : ℕ), ← pow_succ, mul_comm]
          exact hsD
        have heq (x : G) :
            R x * R (x + φ u) = (f x * f (x + φ u)) * qProd t (ψ x) := by
          dsimp only [R, t]
          rw [map_add, mul_mul_mul_comm, qProd_shift s (ψ (φ u)) hb]
        simp_rw [heq]
        apply ih _ (hf.diff (φ u)) _ ht htD _ hsq
        rw [← pow_mul, ← pow_succ']
        exact hu
      apply le_of_sq_le_sq _ (by positivity)
      simp only [mul_assoc]
      refine (vdc_step φ g R hg hp).trans ?_
      refine (expect_le_expect fun u _ => hpoint u).trans ?_
      rw [expect_add_distrib, Fintype.expect_const]
      exact (add_le_add_left (collision_cost _ hi s) _).trans (shift_cost hsmall hw hroom)

end Iteration
end ConicGoodFibre

namespace ConicGoodFibre

open Finset
open scoped BigOperators

lemma short_arithmetic {q b u d D a : ℝ}
    (hq : 0 ≤ q) (hb : 0 < b) (hu : 1 ≤ u) (hd : 0 ≤ d) (hD : d ≤ D)
    (hroom : Real.sqrt q * u ≤ b)
    (ha : a^2 ≤ d^2 * q + b * (32 * d * Real.sqrt q)) :
    |a / b| ^ 2 ≤ (D ^ 2 + 32 * D) / u := by
  have hD' := hd.trans hD
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have hq' : q * u ≤ b ^ 2 := by
    calc
      _ ≤ q * u^2 := by gcongr; nlinarith
      _ = (Real.sqrt q * u) ^ 2 := by rw [mul_pow, Real.sq_sqrt hq]
      _ ≤ _ := by gcongr
  rw [sq_abs, div_pow, div_le_div_iff₀ (sq_pos_of_pos hb) hu']
  calc
    _ ≤ (d^2 * q + b * (32 * d * Real.sqrt q)) * u :=
      mul_le_mul_of_nonneg_right ha hu'.le
    _ = d^2 * (q*u) + (32*d*b) * (Real.sqrt q * u) := by ring
    _ ≤ D^2 * b^2 + (32*D*b) * b := by gcongr
    _ = _ := by ring

section
variable {G A K : Type*} [AddCommGroup G] [AddCommGroup A] [Field K]
variable [Fintype G] [Fintype A] [Fintype K] [DecidableEq K]

omit [DecidableEq K] [Fintype K] in
theorem coset_average (ψ : G →+ K) (e : A →+ G) (f : K → ℝ) :
    (𝔼 x : G, f (ψ x)) = 𝔼 x : G, 𝔼 a : A, f (ψ x + ψ (e a)) := by
  rw [expect_comm]
  have h (a : A) : (𝔼 x : G, f (ψ x + ψ (e a))) = 𝔼 x : G, f (ψ x) := by
    simp_rw [← map_add]
    exact Fintype.expect_equiv (Equiv.addRight (e a)) _ _ (fun _ => rfl)
  simp_rw [h, Fintype.expect_const]

theorem avg_box_bound (hK : ringChar K ≠ 2)
    (ψ : G →+ K) (e : A →+ G) (hi : Function.Injective (ψ.comp e))
    (D : ℕ) (u : ℝ) (hu : 1 ≤ u)
    (hroom : Real.sqrt (Fintype.card K) * u ≤ Fintype.card A)
    (s : Finset K) (hs : s.Nonempty) (hsD : s.card ≤ D) :
    |𝔼 x : G, qProd s (ψ x)| ^ 2 ≤ ((D : ℝ)^2 + 32 * D) / u := by
  have hp : 0 < u := zero_lt_one.trans_le hu
  let B := ((D : ℝ)^2 + 32 * D) / u
  have hB : 0 ≤ B := by unfold B; positivity
  have hinner (x : G) :
      |𝔼 a : A, qProd s (ψ x + ψ (e a))| ≤ Real.sqrt B := by
    let t := s.image (· - ψ x)
    have ht : t.Nonempty := hs.image _
    have hinj : Function.Injective (fun y : K => y - ψ x) := by
      intro a b h
      simpa using congrArg (fun z => z + ψ x) h
    have hc : t.card = s.card := card_image_of_injective _ hinj
    have hv (a : A) : qProd s (ψ x + ψ (e a)) = qProd t ((ψ.comp e) a) := by
      unfold qProd
      rw [show t = s.image (· - ψ x) from rfl, prod_image hinj.injOn]
      simp only [AddMonoidHom.comp_apply, sub_sub_eq_add_sub, add_comm (ψ x)]
    simp_rw [hv]
    apply Real.le_sqrt_of_sq_le
    rw [expect_eq_sum_div_card, card_univ]
    apply short_arithmetic (d := (t.card : ℝ)) (Nat.cast_nonneg _) (by positivity) hu
      (Nat.cast_nonneg _) (by exact_mod_cast hc.le.trans hsD) hroom
    exact quadratic_short_box hK _ ht _ hi
  rw [coset_average ψ e (qProd s)]
  have hh := (abs_expect_le _ _).trans (expect_le univ_nonempty (fun x _ => hinner x))
  exact (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans_eq (Real.sq_sqrt hB)

end
end ConicGoodFibre

/-!
# Greedy packing with fixed capacity

The proof selects a large singleton or a maximal subcollection of light
terms in each step. At most one bin is under half full. No ordering or
coprimality condition between bins is needed.
-/
namespace ConicGoodFibre
open Finset
open scoped BigOperators

theorem choose_batch {I : Type*} [DecidableEq I] (s : Finset I) (d : I → ℕ) (a j : ℕ)
    (hsmall : ∀ i ∈ s, 0 < d i ∧ d i ≤ a)
    (hmass : 2 * ∑ i ∈ s, d i ≤ (j+1)*a) :
    ∃ b ⊆ s, ∑ i ∈ b, d i ≤ a ∧ 2 * ∑ i ∈ s \ b, d i ≤ j*a := by
  by_cases hfull : ∑ i ∈ s, d i ≤ a
  · exact ⟨s, Subset.rfl, hfull, by simp⟩
  have finish (b : Finset I) (hb : b ⊆ s) (hl : a ≤ 2 * ∑ i ∈ b, d i) :
      2 * ∑ i ∈ s \ b, d i ≤ j*a := by
    have he := sum_sdiff hb (f := d)
    rw [Nat.succ_mul j a] at hmass
    omega
  by_cases hbig : ∃ i ∈ s, a ≤ 2 * d i
  · obtain ⟨i,hi,ha⟩ := hbig
    have hb : {i} ⊆ s := singleton_subset_iff.mpr hi
    exact ⟨{i},hb, by simpa using (hsmall i hi).2,finish _ hb (by simpa using ha)⟩
  let T := s.powerset.filter fun b => (∑ i ∈ b, d i) ≤ a
  have hT : T.Nonempty := ⟨∅, by simp [T]⟩
  obtain ⟨b,hb,hmax⟩ := T.exists_max_image (fun b => ∑ i ∈ b, d i) hT
  obtain ⟨hb',ha⟩ := mem_filter.mp hb
  have hbs := mem_powerset.mp hb'
  refine ⟨b,hbs,ha,finish _ hbs ?_⟩
  by_contra! hlt
  have hns : ¬ s ⊆ b := by
    intro h
    exact hfull ((sum_le_sum_of_subset h).trans ha)
  obtain ⟨i,hi,hnb⟩ := not_subset.mp hns
  have hd := (hsmall i hi).1
  have hi' : ¬ a ≤ 2*d i := fun h => hbig ⟨i,hi,h⟩
  have hins : insert i b ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hi,hbs⟩), ?_⟩
    rw [sum_insert hnb]
    omega
  have h := hmax _ hins
  rw [sum_insert hnb] at h
  omega

theorem pack_periodic {I G U K : Type*} [AddCommGroup G] [AddCommGroup U] [Field K]
    (ψ : G →+ K) (s : Finset I) (d : I → ℕ) (a j : ℕ) (g : I → G → ℝ)
    (hsmall : ∀ i ∈ s, 0 < d i ∧ d i ≤ a)
    (hmass : 2 * ∑ i ∈ s, d i ≤ j*a)
    (habs : ∀ i ∈ s, ∀ x : G, |g i x| ≤ 1)
    (hshift : ∀ b ⊆ s, ∑ i ∈ b, d i ≤ a → ∃ φ : U →+ G,
      Function.Injective (ψ.comp φ) ∧ ∀ i ∈ b, ∀ x u, g i (x + φ u) = g i x) :
    ByBins U ψ j (fun x => ∏ i ∈ s, g i x) := by
  classical
  induction j generalizing s with
  | zero =>
    have he : s = ∅ := by
      by_contra h
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
      have hd := (hsmall i hi).1
      have hl := single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) hi
      rw [zero_mul] at hmass
      omega
    simpa [he] using (ByBins.nil (U:=U) (ψ:=ψ))
  | succ j ih =>
    obtain ⟨b,hb,hba,hr⟩ := choose_batch s d a j hsmall hmass
    obtain ⟨φ,hi,hφ⟩ := hshift b hb hba
    have hf := ih (s \ b) (fun i h => hsmall i (sdiff_subset h)) hr
      (fun i h => habs i (sdiff_subset h)) (fun t ht => hshift t (ht.trans sdiff_subset))
    have hg (x : G) : |∏ i ∈ b, g i x| ≤ 1 := by
      rw [abs_prod]
      exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i h => habs i (hb h) x)).trans
        (prod_const_one.le)
    have hp (x : G) (u : U) : (∏ i ∈ b, g i (x + φ u)) = ∏ i ∈ b, g i x :=
      prod_congr rfl (fun i h => hφ i h x u)
    have he : (fun x => ∏ i ∈ s, g i x) =
        (fun x => (∏ i ∈ b, g i x) * (∏ i ∈ s \ b, g i x)) := by
      funext x
      rw [mul_comm, prod_sdiff hb]
    rw [he]
    exact ByBins.cons (g := fun x => ∏ i ∈ b, g i x) φ hi hg hp hf

end ConicGoodFibre

namespace ConicGoodFibre
open ConicFiber FqtPellet Polynomial Finset
open scoped BigOperators
noncomputable section

abbrev Vec (m : ℕ) := Fin m → F

def toPoly (m : ℕ) : Vec m →+ P where
  toFun := pol m
  map_zero' := by simp [pol]
  map_add' := by intros; simp [pol, add_mul, sum_add_distrib]

def scaleBox (B : P) (k m : ℕ) : Vec k →+ Vec m where
  toFun u i := (B * pol k u).coeff i.val
  map_zero' := by ext; simp [pol]
  map_add' := by
    intro u v
    ext i
    have h : pol k (u + v) = pol k u + pol k v := (toPoly k).map_add u v
    simp only [h, mul_add, coeff_add, Pi.add_apply]

lemma scale_pol (B : P) {k m : ℕ} (h : B.natDegree + k ≤ m) (u : Vec k) :
    pol m (scaleBox B k m u) = B * pol k u := by
  ext i
  by_cases hi : i < m
  · exact coef m _ ⟨i,hi⟩
  rw [low_iff.mp (low_pol _ _) i (not_lt.mp hi)]
  rcases low_pol k u with hu|hu
  · simp [hu]
  exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by omega))).symm

def boxEval (p : P) (m : ℕ) : Vec m →+ AdjoinRoot p :=
  (AdjoinRoot.mk p).toAddMonoidHom.comp (toPoly m)

lemma scale_injective {p B : P} {k m : ℕ} (hp : Irreducible p) (hB : ¬p ∣ B)
    (hk : k ≤ p.natDegree) (hm : B.natDegree + k ≤ m) :
    Function.Injective ((boxEval p m).comp (scaleBox B k m)) := by
  intro u v huv
  change AdjoinRoot.mk p (pol m (scaleBox B k m u)) =
    AdjoinRoot.mk p (pol m (scaleBox B k m v)) at huv
  rw [scale_pol B hm, scale_pol B hm, AdjoinRoot.mk_eq_mk, ← mul_sub] at huv
  have hdiv := (hp.coprime_iff_not_dvd.mpr hB).dvd_of_dvd_mul_left huv
  apply inj_pol k
  apply sub_eq_zero.mp
  by_contra hn
  exact (not_le_of_gt ((low_sub (low_pol k u) (low_pol k v)).resolve_left hn))
    (hk.trans (natDegree_le_of_dvd hdiv hn))

lemma char_box {p : P} [Fact (Irreducible p)] [Fintype (AdjoinRoot p)]
    [DecidableEq (AdjoinRoot p)] (m : ℕ) (x : Vec m) (c : P) :
    qProd {-AdjoinRoot.mk p c} (boxEval p m x) = (FqtPellet.eta p (pol m x + c) : ℝ) := by
  rw [qProd, prod_singleton, sub_neg_eq_add, quadraticChar_apply]
  apply congrArg (fun z : ℤ => (z : ℝ))
  change ((quadraticCharFun (AdjoinRoot p)
    (AdjoinRoot.mk p (pol m x) + AdjoinRoot.mk p c)) : ℤ) = _
  rw [← map_add]
  unfold FqtPellet.eta quadraticCharFun
  congr 2

lemma vec_card (k : ℕ) : Fintype.card (Vec k) = 3^k := by
  simp [Vec, F, ZMod.card]

lemma size_room {d H m : ℕ} (hl : 2*H ≤ d) (hu : d+2*H ≤ 2*m) :
    Real.sqrt ((3 : ℝ)^d) * (3:ℝ)^H ≤ (3 : ℝ)^(min m d) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_add, ← pow_mul]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
  omega

theorem polynomial_bins {I : Type*} (s : Finset I) (Q : I → P) (g : I → P → ℝ)
    {p : P} (hp : p.Monic) (hir : Irreducible p) (c : P) (H m a : ℕ)
    (hl : 2*H ≤ p.natDegree) (hu : p.natDegree+2*H ≤ 2*m) (ha : a+H ≤ m)
    (hsmall : ∀ i ∈ s, 0 < (Q i).natDegree ∧ (Q i).natDegree ≤ a)
    (hmass : 2 * ∑ i ∈ s, (Q i).natDegree ≤ 14*a)
    (hnd : ∀ i ∈ s, ¬p ∣ Q i)
    (habs : ∀ i ∈ s, ∀ x : P, |g i x| ≤ 1)
    (hper : ∀ i ∈ s, ∀ x y : P, Q i ∣ y → g i (x + y) = g i x)
    (w : ℝ) (hw : 1 ≤ w) (hW : w^(2^15 : ℕ) ≤ (3 : ℝ)^H) :
    |𝔼 x : Vec m, (∏ i ∈ s, g i (pol m x)) * (FqtPellet.eta p (pol m x + c) : ℝ)| ≤
      ((2:ℝ)^14 + 32) / w := by
  classical
  let : Fact (Irreducible p) := ⟨hir⟩
  have : Module.Finite F (AdjoinRoot p) := hp.finite_adjoinRoot
  have : Finite (AdjoinRoot p) := Module.finite_of_finite F
  let : Fintype (AdjoinRoot p) := Fintype.ofFinite _
  let : DecidableEq (AdjoinRoot p) := Classical.decEq _
  let : CharP (AdjoinRoot p) 3 :=
    charP_of_injective_algebraMap (algebraMap F (AdjoinRoot p)).injective _
  have hfield : ringChar (AdjoinRoot p) ≠ 2 := by
    rw [ringChar.eq _ 3]
    decide
  have hcard : Fintype.card (AdjoinRoot p) = 3^p.natDegree := by
    rw [Module.card_eq_pow_finrank (K:=F), PowerBasis.finrank (AdjoinRoot.powerBasis' hp),
      AdjoinRoot.powerBasis'_dim, ZMod.card]
  have hbins : ByBins (Vec H) (boxEval p m) 14 (fun x => ∏ i ∈ s, g i (pol m x)) := by
    apply pack_periodic (boxEval p m) s (fun i => (Q i).natDegree) a 14
      (fun i x => g i (pol m x)) hsmall hmass (fun i hi x => habs i hi _)
    intro b hb hba
    let B := ∏ i ∈ b, Q i
    have hn : ¬ p ∣ B := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hir).not_dvd_finsetProd
      (fun i hi => hnd i (hb hi))
    have hm : B.natDegree + H ≤ m :=
      (Nat.add_le_add_right ((natDegree_prod_le _ _).trans hba) _).trans ha
    refine ⟨scaleBox B H m, scale_injective hir hn (by omega) hm, ?_⟩
    intro i hi x u
    have he : pol m (x + scaleBox B H m u) = pol m x + pol m (scaleBox B H m u) :=
      (toPoly m).map_add _ _
    rw [he, scale_pol B hm]
    exact hper i (hb hi) _ _ (dvd_mul_of_dvd_left (dvd_prod_of_mem Q hi) _)
  let L := min m p.natDegree
  let e := scaleBox 1 L m
  have hi : Function.Injective ((boxEval p m).comp e) :=
    scale_injective hir (fun h => hir.not_isUnit (isUnit_of_dvd_one h)) (min_le_right _ _)
      (by simp [L])
  have hroom : Real.sqrt (Fintype.card (AdjoinRoot p)) * Fintype.card (Vec H) ≤
      (Fintype.card (Vec L) : ℝ) := by
    rw [hcard, vec_card, vec_card, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
    norm_num only [Nat.cast_ofNat]
    exact size_room hl hu
  have hone : (1 : ℝ) ≤ Fintype.card (Vec H) := by exact_mod_cast Fintype.card_pos
  have hf := avg_box_bound hfield (boxEval p m) e hi (2^14) _ hone hroom
  have hw' : w^(2^(14+1) : ℕ) ≤ (Fintype.card (Vec H) : ℝ) := by
    rw [vec_card, Nat.cast_pow, Nat.cast_ofNat]
    exact hW
  have h := by_bins_bound _ (2^14) hf _ _ hbins {-AdjoinRoot.mk p c}
    (singleton_nonempty _) (by simp) w hw hw'
  simp only [char_box, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end
end ConicGoodFibre

namespace ConicGoodFibre
open ConicFiber FqtPellet Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped BigOperators Classical
noncomputable section

def IsMu (μ : P → ℤ) : Prop :=
  ∀ f : P, (f = 0 → μ f = 0) ∧ (f ≠ 0 →
    (Squarefree f → μ f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
    (¬ Squarefree f → μ f = 0))

lemma mu_eq (μ : P → ℤ) (hm : IsMu μ) (f : P) : μ f = FqtPellet.mu f := by
  by_cases hf : f = 0
  · rw [(hm f).1 hf, hf]
    simp [FqtPellet.mu]
  by_cases hs : Squarefree f
  · have hpf : primes f = (UniqueFactorizationMonoid.normalizedFactors f).toFinset := by
      ext p
      rw [mem_primes_iff hf, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf]
      tauto
    have hnd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf).mp hs
    rw [((hm f).2 hf).1 hs, FqtPellet.mu, ite_eq_left hs, hpf, Multiset.toFinset_card_of_nodup hnd]
  rw [((hm f).2 hf).2 hs, FqtPellet.mu, ite_eq_right hs]

lemma odd_three : Odd (Fintype.card F) := by
  rw [ZMod.card]
  exact ⟨1,rfl⟩

lemma mu_abs (f : P) : |(FqtPellet.mu f : ℝ)| ≤ 1 := by
  unfold FqtPellet.mu
  split_ifs <;> simp [abs_pow]

lemma eta_abs (q f : P) : |(FqtPellet.eta q f : ℝ)| ≤ 1 := by
  unfold FqtPellet.eta quadraticCharFun
  split_ifs <;> norm_num

lemma eta_per (q c x y : P) (h : q ∣ y) :
    FqtPellet.eta q (x + y + c) = FqtPellet.eta q (x + c) := by
  have he : Ideal.Quotient.mk (Ideal.span {q}) y = 0 := AdjoinRoot.mk_eq_zero.mpr h
  unfold FqtPellet.eta
  rw [map_add, map_add, he, add_zero, ← map_add]

lemma mu_coprime {g f : P} (hg : g.Monic) (hf : f.Monic) (hc : IsCoprime g f) :
    FqtPellet.mu (g*f) = FqtPellet.mu g * FqtPellet.mu f := by
  rw [pellet odd_three _ (hg.mul hf), pellet odd_three _ hg, pellet odd_three _ hf,
    discr_mul hg hf, natDegree_mul hg.ne_zero hf.ne_zero, map_mul, map_mul,
    quadraticChar_sq_one' (resultant_ne_zero g f hc), mul_one, pow_add]
  ring

lemma wronskian {g a π A : P} (hA : g*A = π^2) :
    g^2 * (A * derivative a - derivative A * a) = π * derivative (π * (g*a)) := by
  calc
    _ = (g*A) * derivative (g*a) - derivative (g*A) * (g*a) := by
      rw [derivative_mul, derivative_mul]
      ring
    _ = _ := by
      have h3 : (3:P) = 0 := by exact_mod_cast CharP.cast_eq_zero P 3
      simp only [hA, sq, derivative_mul]
      linear_combination -π * derivative π * (g*a) * h3

lemma weight_preserve {g π D C q : P} (hdiv : g ∣ π) (he : g^2 * D = π * C)
    (hq : Irreducible q) (hn : ¬q ∣ π) (k : ℕ) : q^k ∣ D ↔ q^k ∣ C := by
  have hπ := hq.coprime_iff_not_dvd.mpr hn
  have hg : IsCoprime (q^k) (g^2) := (hπ.of_isCoprime_of_dvd_right hdiv).pow
  have hp : IsCoprime (q^k) π := hπ.pow_left
  rw [← hg.dvd_mul_left_iff, he, hp.dvd_mul_left_iff]

lemma avoid_preserve {g π A D C : P} (hg : g ≠ 0) (hdiv : g ∣ π) (hA : g*A = π^2)
    (he : g^2 * D = π * C) (hD : D ≠ 0) (hC : C ≠ 0) :
    avoid D A = avoid C π := by
  have hπA : π ∣ A := by
    obtain ⟨b,hb⟩ := hdiv
    refine ⟨b, ?_⟩
    apply mul_left_cancel₀ hg
    rw [hA, hb]
    ring
  ext q
  simp only [avoid, mem_sel, mem_primes_iff hD, mem_primes_iff hC]
  constructor
  · rintro ⟨⟨hm,hi,hd⟩,hn⟩
    have hq : ¬q ∣ π := fun h => hn (h.trans hπA)
    have hw : q ∣ D ↔ q ∣ C := by simpa using weight_preserve hdiv he hi hq 1
    exact ⟨⟨hm,hi,hw.mp hd⟩,hq⟩
  · rintro ⟨⟨hm,hi,hd⟩,hn⟩
    have hq : ¬q ∣ A := fun h => hn ((hi.squarefree.dvd_pow_iff_dvd
      (by decide : 2 ≠ 0)).mp (h.trans ⟨g, by rw [← hA, mul_comm]⟩))
    have hw : q ∣ D ↔ q ∣ C := by simpa using weight_preserve hdiv he hi hn 1
    exact ⟨⟨hm,hi,hw.mpr hd⟩,hq⟩

lemma ord_preserve {g π A D C q : P} (hdiv : g ∣ π) (he : g^2 * D = π * C)
    (hD : D ≠ 0) (hC : C ≠ 0) (ha : avoid D A = avoid C π)
    (hq : q ∈ avoid C π) : ord q D = ord q C := by
  obtain ⟨hqc,hn⟩ := mem_sel.mp hq
  obtain ⟨hm,hi,_⟩ := (mem_primes_iff hC).mp hqc
  have hqd : q ∈ primes D := (mem_sel.mp (show q ∈ avoid D A by rwa [ha])).1
  rw [ord_vp hD hqd, ord_vp hC hqc]
  have hw (k : ℕ) : k ≤ vp q D ↔ k ≤ vp q C := by
    rw [← pow_dvd_iff_le_vp hm hi hD, ← pow_dvd_iff_le_vp hm hi hC]
    exact weight_preserve hdiv he hi hn k
  exact le_antisymm ((hw _).mp le_rfl) ((hw _).mpr le_rfl)

def localConstant (a A D : P) : ℤ :=
  (-1)^a.natDegree * quadraticChar F
    (((-1:F)^(a.natDegree*(a.natDegree-1)/2 + a.natDegree*D.natDegree) *
      D.leadingCoeff^a.natDegree) / a.resultant A) *
  (∏ q ∈ primes D, FqtPellet.eta q (base A a q) ^ ord q D)

lemma localConstant_abs (a A D : P) : |(localConstant a A D : ℝ)| ≤ 1 := by
  have hchi (x : F) : |(quadraticChar F x : ℝ)| ≤ 1 := by
    rw [quadraticChar_apply]
    unfold quadraticCharFun
    split_ifs <;> norm_num
  simp only [localConstant, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_neg, Int.cast_one,
    abs_mul, abs_prod, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  apply le_trans _ (show (1:ℝ)*1 ≤ 1 by norm_num)
  apply mul_le_mul (hchi _) _ (prod_nonneg (fun _ _ => by positivity)) zero_le_one
  refine le_trans ?_ (prod_const_one (s := primes D)).le
  refine prod_le_prod₀ (fun _ _ => by positivity) fun q _ => ?_
  simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (eta_abs q (base A a q)) (ord q D)

lemma low_cube {π x : P} {m n : ℕ} (hx : Low m x)
    (hm : m = (n - 2*π.natDegree + 2)/3) :
    Low n (π^2 * x^3) := by
  rcases hx with rfl|hx
  · exact .inl (by simp)
  right
  refine lt_of_le_of_lt natDegree_mul_le ?_
  rw [natDegree_pow, natDegree_pow]
  omega

lemma wronskian_shift (a A x : P) :
    A * derivative (a + A*x^3) - derivative A * (a + A*x^3) =
      A * derivative a - derivative A * a := by
  rw [derivative_add, derivative_mul, derivative_pow,
    (CharP.cast_eq_zero_iff F 3 3).mpr (dvd_refl _), map_zero]
  ring

lemma row_local {a A D : P} (hA : A.Monic) (ha : IsCoprime a A)
    (hd : D = A * derivative a - derivative A * a) (hD : D ≠ 0) (c : P → P)
    (hc : good D A 0 a c) (x : P) (hf : (a + A*x^3).Monic)
    (hn : (a + A*x^3).natDegree = a.natDegree) :
    FqtPellet.mu (a + A*x^3) = localConstant a A D *
      ∏ q ∈ avoid D A, FqtPellet.eta q (x + c q) ^ ord q D := by
  have hr := deriv_nonzero (r:=0) (s:=x) odd_three hA ha
  dsimp only at hr
  rw [zero_add, ringChar.eq F 3, wronskian_shift, ← hd, mul_zero, add_zero, hn] at hr
  exact hr hf rfl hD c hc

lemma gcd_quotient_coprime {π f g a A : P}
    (hg : g = GCDMonoid.gcd f (π^2)) (hg0 : g ≠ 0) (ha : g*a = f) (hA : g*A = π^2) :
    IsCoprime a A := by
  apply IsRelPrime.isCoprime
  intro d hda hdA
  have h : g*d ∣ g := by
    conv_rhs => rw [hg]
    apply GCDMonoid.dvd_gcd
    · rw [← ha]
      exact mul_dvd_mul_left g hda
    · rw [← hA]
      exact mul_dvd_mul_left g hdA
  apply isUnit_of_dvd_one
  exact (mul_dvd_mul_iff_left hg0).mp (by rwa [mul_one])

theorem row_decomp {π f C : P} (hπ : π.Monic) (hf : f.Monic)
    (hC : C ≠ 0) (he : C = derivative (π*f))
    (m : ℕ) (hm : m = (f.natDegree - 2*π.natDegree + 2)/3) :
    ∃ (a₀ : ℝ) (c : P → P), |a₀| ≤ 1 ∧ ∀ x : P, Low m x →
      (FqtPellet.mu (f + π^2*x^3) : ℝ) =
        a₀ * ∏ q ∈ avoid C π, (FqtPellet.eta q (x + c q) : ℝ)^ord q C := by
  let g := GCDMonoid.gcd f (π^2)
  have hg0 : g ≠ 0 := gcd_ne_zero_of_left hf.ne_zero
  have hg : g.Monic := (normalize_eq_self_iff_monic hg0).mp (NormalizedGCDMonoid.normalize_gcd _ _)
  obtain ⟨a,haf⟩ := (show g ∣ f from gcd_dvd_left _ _)
  obtain ⟨A,hAπ⟩ := (show g ∣ π^2 from gcd_dvd_right _ _)
  have hmul (x : P) : f + π^2*x^3 = g*(a+A*x^3) := by
    rw [haf, hAπ, mul_add, mul_assoc]
  by_cases hsq : Squarefree g
  · have hdiv : g ∣ π := (hsq.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp ⟨A,hAπ⟩
    have hgA : g ∣ A := by
      apply (mul_dvd_mul_iff_left hg0).mp
      rw [← sq, ← hAπ]
      exact pow_dvd_pow_of_dvd hdiv _
    have hma : a.Monic := hg.of_mul_monic_left (by rwa [← haf])
    have hmA : A.Monic := hg.of_mul_monic_left (by rw [← hAπ]; exact hπ.pow _)
    have hcop : IsCoprime a A := gcd_quotient_coprime rfl hg0 haf.symm hAπ.symm
    let D := A * derivative a - derivative A * a
    have hrel : g^2 * D = π * C := by
      rw [he, haf]
      exact wronskian hAπ.symm
    have hD : D ≠ 0 := fun hz => (mul_ne_zero hπ.ne_zero hC) (by rw [← hrel, hz, mul_zero])
    have hav := avoid_preserve hg0 hdiv hAπ.symm hrel hD hC
    obtain ⟨c,hc⟩ := good_exists hD A 0 a
    refine ⟨(FqtPellet.mu g : ℝ) * (localConstant a A D : ℝ),c,?_,?_⟩
    · rw [abs_mul]
      simpa using mul_le_mul (mu_abs g) (localConstant_abs a A D) (abs_nonneg _) zero_le_one
    intro x hx
    have hfx : (f + π^2*x^3).Monic ∧ (f + π^2*x^3).natDegree = f.natDegree := by
      rw [add_comm]
      exact mem_mon_iff.mp (shift_mon (mem_mon_iff.mpr ⟨hf,rfl⟩) (low_cube hx hm))
    rw [hmul] at hfx ⊢
    have hax : (a + A*x^3).Monic := hg.of_mul_monic_left hfx.1
    have hdeg : (a + A*x^3).natDegree = a.natDegree := by
      have ht := hfx.2
      rw [haf, natDegree_mul hg0 hax.ne_zero, natDegree_mul hg0 hma.ne_zero] at ht
      exact Nat.add_left_cancel ht
    have hcp : IsCoprime g (a + A*x^3) :=
      ((hcop.add_mul_left_left _).of_isCoprime_of_dvd_right hgA).symm
    rw [mu_coprime hg hax hcp, row_local hmA hcop rfl hD c hc x hax hdeg, hav,
      Int.cast_mul, Int.cast_mul, Int.cast_prod, ← mul_assoc]
    congr 1
    refine prod_congr rfl fun q hq => ?_
    rw [Int.cast_pow, ord_preserve hdiv hrel hD hC hav hq]
  · refine ⟨0, fun _ => 0, by simp, ?_⟩
    intro x _
    have hns : ¬ Squarefree (f + π^2*x^3) := fun h =>
      hsq (Squarefree.squarefree_of_dvd ⟨a+A*x^3,hmul x⟩ h)
    simp [FqtPellet.mu, hns]

end
end ConicGoodFibre

noncomputable section
namespace ConicGoodFibre
open ConicFiber Polynomial Finset UniqueFactorizationMonoid

def monicPoly (n : ℕ) (x : Fin n → F) : P := X ^ n + pol n x

def repDeg (N : ℕ) (U : P) : ℕ :=
  ∑ d ∈ Finset.range (N + 1),
    d * (@Finset.filter (Fin d → ZMod 3)
      (fun c => Irreducible (monicPoly d c) ∧ (monicPoly d c) ^ 2 ∣ U)
      (Classical.decPred _) Finset.univ).card

def bigSimpleDeg (N a : ℕ) (U : P) : ℕ :=
  ∑ d ∈ Finset.range (N + 1),
    if a < d then
      d * (@Finset.filter (Fin d → ZMod 3)
        (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ U ∧ ¬((monicPoly d c) ^ 2 ∣ U))
        (Classical.decPred _) Finset.univ).card
    else 0

lemma monicPoly_monic_degree (d : ℕ) (c : Fin d → F) :
    (monicPoly d c).Monic ∧ (monicPoly d c).natDegree = d := by
  have hdeg : (pol d c).degree < (X ^ d : P).degree := by
    rw [degree_X_pow, degree_lt_iff_coeff_zero]
    exact low_iff.mp (low_pol d c)
  exact ⟨(monic_X_pow d).add_of_left hdeg,
    (natDegree_add_eq_left_of_degree_lt hdeg).trans (natDegree_X_pow d)⟩

lemma monicPoly_inj (d : ℕ) : Function.Injective (monicPoly d) := by
  intro c e h
  exact inj_pol d (add_left_cancel h)

lemma monicPoly_repr {d : ℕ} {q : P} (hm : q.Monic) (hd : q.natDegree = d) :
    ∃ c : Fin d → F, monicPoly d c = q := by
  have hh : Low d (q - X ^ d) := by
    apply low_iff.mpr
    intro i hi
    rw [coeff_sub, coeff_X_pow]
    rcases hi.eq_or_lt with h | h
    · rw [ite_eq_left h.symm, ← h, ← hd, hm.coeff_natDegree, sub_self]
    · rw [ite_eq_right (ne_of_gt h), coeff_eq_zero_of_natDegree_lt (hd ▸ h), sub_zero]
  obtain ⟨c,hc⟩ := repr_low hh
  refine ⟨c, ?_⟩
  rw [monicPoly, ← hc, add_sub_cancel]

def ps (U : P) : Finset P := (normalizedFactors U).toFinset

lemma mem_ps {U q : P} (hU : U ≠ 0) :
    q ∈ ps U ↔ Irreducible q ∧ q.Monic ∧ q ∣ U :=
  Multiset.mem_toFinset.trans (Polynomial.mem_normalizedFactors_iff hU)

lemma mem_cf {α : Type} {p : α → Prop} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p (Classical.decPred _) s ↔ x ∈ s ∧ p x :=
  @mem_filter _ _ (Classical.decPred _) _ _

def primeDeg (U : P) (f : P → Prop) : ℕ :=
  ∑ q ∈ @Finset.filter P f (Classical.decPred _) (ps U), q.natDegree

lemma deg_by_card (N : ℕ) (U : P) (f : P → Prop) (hU : U ≠ 0) (hN : U.natDegree ≤ N) :
    primeDeg U f = ∑ d ∈ range (N+1),
      d * (@Finset.filter _ (fun c : Fin d → F => Irreducible (monicPoly d c) ∧
        monicPoly d c ∣ U ∧ f (monicPoly d c)) (Classical.decPred _) univ).card := by
  classical
  unfold primeDeg
  let T := @Finset.filter P f (Classical.decPred _) (ps U)
  change ∑ q ∈ T, q.natDegree = _
  have ht : ∀ q ∈ T, q.natDegree ∈ range (N+1) := by
    intro q hq
    have hd := (mem_ps hU).mp (mem_filter.mp hq).1
    exact mem_range.mpr ((Polynomial.natDegree_le_of_dvd hd.2.2 hU).trans hN |>.trans_lt (by omega))
  rw [← sum_fiberwise_of_maps_to' ht (fun d => d)]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  symm
  apply card_bij (fun c _ => monicPoly d c)
  · intro c hc
    obtain ⟨_, hi, hdiv, hf⟩ := mem_cf.mp hc
    have hmd := monicPoly_monic_degree d c
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_ps hU).mpr ⟨hi,hmd.1,hdiv⟩,hf⟩,hmd.2⟩
  · intro c _ e _
    exact monicPoly_inj d (a₁ := c) (a₂ := e)
  · intro q hq
    obtain ⟨ht', hd⟩ := mem_filter.mp hq
    obtain ⟨hp, hf⟩ := mem_filter.mp ht'
    obtain ⟨hi,hm,hdv⟩ := (mem_ps hU).mp hp
    obtain ⟨c,rfl⟩ := monicPoly_repr hm hd
    exact ⟨c, mem_cf.mpr ⟨mem_univ _,hi,hdv,hf⟩, rfl⟩

lemma repDeg_eq (N : ℕ) (U : P) (hU : U ≠ 0) (hN : U.natDegree ≤ N) :
    repDeg N U = primeDeg U (fun q => q^2 ∣ U) := by
  rw [deg_by_card N U _ hU hN, repDeg]
  refine sum_congr rfl fun d _ => congrArg (fun c : ℕ => d*c) ?_
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h, h2⟩
    exact ⟨h, (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h2, h2⟩
  · rintro ⟨h, _, h2⟩
    exact ⟨h, h2⟩

lemma bigSimpleDeg_eq (N a : ℕ) (U : P) (hU : U ≠ 0) (hN : U.natDegree ≤ N) :
    bigSimpleDeg N a U = primeDeg U (fun q => a < q.natDegree ∧ ¬ q^2 ∣ U) := by
  rw [deg_by_card N U _ hU hN, bigSimpleDeg]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : a < d
  · rw [ite_eq_left hd]
    congr 2
    ext c
    simp [mem_filter, (monicPoly_monic_degree d c).2, hd]
  · rw [ite_eq_right hd]
    have he : (@Finset.filter _ (fun c : Fin d → F => Irreducible (monicPoly d c) ∧
          monicPoly d c ∣ U ∧ (a < (monicPoly d c).natDegree ∧ ¬ (monicPoly d c)^2 ∣ U))
          (Classical.decPred _) univ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      exact hd ((monicPoly_monic_degree d c).2 ▸ (mem_cf.mp hc).2.2.2.1)
    rw [he, card_empty, mul_zero]

lemma one_le_primeDeg {U q : P} (f : P → Prop) (hq : q ∈ ps U) (hf : f q) :
    q.natDegree ≤ primeDeg U f := by
  classical
  exact single_le_sum (f := Polynomial.natDegree) (fun _ _ => by omega) (mem_filter.mpr ⟨hq,hf⟩)

lemma two_le_primeDeg {U p q : P} (f : P → Prop) (hp : p ∈ ps U) (hq : q ∈ ps U)
    (hfp : f p) (hfq : f q) (hne : p ≠ q) :
    p.natDegree + q.natDegree ≤ primeDeg U f := by
  classical
  let T := @Finset.filter P f (Classical.decPred _) (ps U)
  have hS : {p,q} ⊆ T := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hp,hfp⟩
    · rw [mem_singleton] at hx
      exact mem_filter.mpr ⟨hx ▸ hq,hx ▸ hfq⟩
  have he := sum_le_sum_of_subset_of_nonneg (f := Polynomial.natDegree) hS (fun _ _ _ => Nat.zero_le _)
  simpa [sum_insert, hne, primeDeg, T] using he

lemma rep_one {N : ℕ} {U q : P} (hU : U ≠ 0) (hN : U.natDegree ≤ N)
    (hm : q.Monic) (hi : Irreducible q) (hd : q^2 ∣ U) :
    q.natDegree ≤ repDeg N U := by
  rw [repDeg_eq N U hU hN]
  exact one_le_primeDeg _ ((mem_ps hU).mpr ⟨hi,hm,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd⟩) hd

lemma simple_one {N a : ℕ} {U q : P} (hU : U ≠ 0) (hN : U.natDegree ≤ N)
    (hm : q.Monic) (hi : Irreducible q) (hd : q ∣ U) (hs : ¬q^2 ∣ U) (hb : a < q.natDegree) :
    q.natDegree ≤ bigSimpleDeg N a U := by
  rw [bigSimpleDeg_eq N a U hU hN]
  exact one_le_primeDeg _ ((mem_ps hU).mpr ⟨hi,hm,hd⟩) ⟨hb,hs⟩

lemma simple_two {N a : ℕ} {U p q : P} (hU : U ≠ 0) (hN : U.natDegree ≤ N)
    (hp : p.Monic ∧ Irreducible p ∧ p ∣ U ∧ ¬p^2 ∣ U ∧ a < p.natDegree)
    (hq : q.Monic ∧ Irreducible q ∧ q ∣ U ∧ ¬q^2 ∣ U ∧ a < q.natDegree)
    (hne : p ≠ q) :
    p.natDegree + q.natDegree ≤ bigSimpleDeg N a U := by
  rw [bigSimpleDeg_eq N a U hU hN]
  exact two_le_primeDeg _ ((mem_ps hU).mpr ⟨hp.2.1,hp.1,hp.2.2.1⟩)
    ((mem_ps hU).mpr ⟨hq.2.1,hq.1,hq.2.2.1⟩) ⟨hp.2.2.2.2,hp.2.2.2.1⟩
    ⟨hq.2.2.2.2,hq.2.2.2.1⟩ hne

lemma not_repeat_of_large {N a H : ℕ} {U q : P} (hU : U ≠ 0) (hN : U.natDegree ≤ N)
    (ha : H ≤ a) (hr : repDeg N U ≤ H) (hm : q.Monic) (hi : Irreducible q)
    (hq : a < q.natDegree) : ¬q^2 ∣ U := by
  intro hd
  have he := rep_one hU hN hm hi hd
  omega

lemma giant_controls (N a H : ℕ) (U V p : P) (hU : U ≠ 0) (hV : V ≠ 0)
    (hNu : U.natDegree ≤ N) (hNv : V.natDegree ≤ N) (hha : H ≤ a)
    (hu : repDeg N U ≤ H) (hv : repDeg N V ≤ H)
    (hbudget : bigSimpleDeg N a U + bigSimpleDeg N a V < 2*a)
    (hm : p.Monic) (hi : Irreducible p) (hd : p ∣ U) (ha : a < p.natDegree) :
    p.natDegree ≤ 2*a ∧ ¬p^2 ∣ U ∧ ¬p ∣ V ∧
      ∀ q : P, q.Monic → Irreducible q → (q ∣ U ∨ q ∣ V) → q ≠ p → q.natDegree ≤ a := by
  have hs := not_repeat_of_large hU hNu hha hu hm hi ha
  have hp := simple_one hU hNu hm hi hd hs ha
  refine ⟨by omega, hs, ?_, ?_⟩
  · intro h
    have he := simple_one hV hNv hm hi h (not_repeat_of_large hV hNv hha hv hm hi ha) ha
    omega
  · intro q hqm hqi hqd hne
    by_contra! hq
    rcases hqd with h | h
    · have he := simple_two hU hNu (p := p) (q := q) ⟨hm,hi,hd,hs,ha⟩
        ⟨hqm,hqi,h,not_repeat_of_large hU hNu hha hu hqm hqi hq,hq⟩ hne.symm
      omega
    · have he := simple_one hV hNv hqm hqi h
        (not_repeat_of_large hV hNv hha hv hqm hqi hq) hq
      omega

theorem select_prime (N a H : ℕ) (b : ℝ) (C₀ C₁ : P)
    (h0 : C₀ ≠ 0) (h1 : C₁ ≠ 0) (hd0 : C₀.natDegree = N) (hd1 : C₁.natDegree = N)
    (hsmall : 2*H ≤ a) (_hpos : 0 < H)
    (hdiff : C₀ ≠ C₁) (hdifdeg : (C₁ - C₀).natDegree < 2*H)
    (hb : b < 2*(a:ℝ)) (hrep0 : repDeg N C₀ ≤ H) (hrep1 : repDeg N C₁ ≤ H)
    (hbig : (bigSimpleDeg N a C₀:ℝ) + (bigSimpleDeg N a C₁:ℝ) ≤ b)
    (hanchor : ∃ p : P, p.Monic ∧ Irreducible p ∧ p ∣ C₀ ∧ ¬p^2 ∣ C₀ ∧ 2*H ≤ p.natDegree) :
    ∃ p : P, p.Monic ∧ Irreducible p ∧ 2*H ≤ p.natDegree ∧ p.natDegree ≤ 2*a ∧
      ((p ∣ C₀ ∧ ¬p^2 ∣ C₀ ∧ ¬p ∣ C₁) ∨ (p ∣ C₁ ∧ ¬p^2 ∣ C₁ ∧ ¬p ∣ C₀)) ∧
      ∀ q : P, q.Monic → Irreducible q → (q ∣ C₀ ∨ q ∣ C₁) → q ≠ p → q.natDegree ≤ a := by
  have hbudget : bigSimpleDeg N a C₀ + bigSimpleDeg N a C₁ < 2*a := by
    exact_mod_cast hbig.trans_lt hb
  by_cases he : ∃ p : P, p.Monic ∧ Irreducible p ∧ (p ∣ C₀ ∨ p ∣ C₁) ∧ a < p.natDegree
  · obtain ⟨p,hm,hi,hd,ha⟩ := he
    rcases hd with h | h
    · obtain ⟨hs,h2,hn,ho⟩ := giant_controls N a H C₀ C₁ p h0 h1 hd0.le hd1.le
        (by omega) hrep0 hrep1 hbudget hm hi h ha
      exact ⟨p,hm,hi,by omega, hs, Or.inl ⟨h,h2,hn⟩, ho⟩
    · have hbudget' : bigSimpleDeg N a C₁ + bigSimpleDeg N a C₀ < 2*a := by omega
      obtain ⟨hs,h2,hn,ho⟩ := giant_controls N a H C₁ C₀ p h1 h0 hd1.le hd0.le
        (by omega) hrep1 hrep0 hbudget' hm hi h ha
      exact ⟨p,hm,hi,by omega, hs, Or.inr ⟨h,h2,hn⟩, fun q hqm hqi hqd hqn => ho q hqm hqi hqd.symm hqn⟩
  · have hall (p : P) (hm : p.Monic) (hi : Irreducible p) (hd : p ∣ C₀ ∨ p ∣ C₁) :
        p.natDegree ≤ a := by
      by_contra! h
      exact he ⟨p,hm,hi,hd,h⟩
    obtain ⟨p,hm,hi,hd,h2,hp⟩ := hanchor
    have hh := hall p hm hi (Or.inl hd)
    have hn : ¬p ∣ C₁ := by
      intro h
      have hdeg := Polynomial.natDegree_le_of_dvd (dvd_sub h hd) (sub_ne_zero.mpr hdiff.symm)
      omega
    exact ⟨p,hm,hi,hp,by omega,Or.inl ⟨hd,h2,hn⟩, fun q hqm hqi hqd _ => hall q hqm hqi hqd⟩


end ConicGoodFibre
end

namespace ConicGoodFibre
open ConicFiber Polynomial Finset
open scoped BigOperators Classical

private lemma fibre_coordinates {n r : ℕ} {π : P}
    (hr : π.natDegree = r) (c : Fin n → F)
    (x : Fin ((n - 2*r + 2)/3) → F) :
    ∃ d : Fin n → F, pol n d = pol n c + π^2 * pol _ x ^ 3 := by
  have hlow : Low n (π^2 * pol _ x ^ 3) := by
    rcases low_pol _ x with hx | hx
    · simp [hx, Low]
    right
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_pow, natDegree_pow, hr]
    omega
  have hadd : Low n (pol n c + π^2 * pol _ x ^ 3) := by
    apply low_iff.mpr
    intro i hi
    rw [coeff_add, low_iff.mp (low_pol n c) i hi, low_iff.mp hlow i hi, add_zero]
  obtain ⟨d,hd⟩ := repr_low hadd
  exact ⟨d,hd.symm⟩

private lemma fibre_sum {n r : ℕ} {π C₀ : P} (hπ : π.Monic)
    (hr : π.natDegree = r) (hs : Squarefree π) (c : Fin n → F) (hc : out π n c = C₀)
    (W : P → ℝ) :
    (∑ d ∈ (univ : Finset (Fin n → F)).filter (fun d => out π n d = C₀),
      W (X^n + pol n d)) =
    ∑ x : Fin ((n - 2 * r + 2) / 3) → F, W (X^n + pol n c + π ^ 2 * pol _ x ^ 3) := by
  choose d hd using fibre_coordinates hr c
  symm
  refine Finset.sum_bij (fun x _ => d x) ?_ ?_ ?_ ?_
  · intro x _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hder : derivative (π * pol n (d x)) = derivative (π * pol n c) :=
      (ker hπ hr hs _ _ (low_pol _ _) (low_pol _ _)).mpr
        ⟨x, by rw [hd, add_sub_cancel_left]⟩
    rw [← hc, out, out, mul_add, mul_add, map_add, map_add, hder]
  · intro x _ y _ hxy
    have h := (hd x).symm.trans ((congrArg (pol n) hxy).trans (hd y))
    exact inj_pol _ (cube_inj (mul_left_cancel₀ (pow_ne_zero 2 hπ.ne_zero) (add_left_cancel h)))
  · intro b hb
    have h := out_eq (((mem_filter.mp hb).2).trans hc.symm)
    obtain ⟨x,hx⟩ := (ker hπ hr hs _ _ (low_pol _ _) (low_pol _ _)).mp h
    refine ⟨x,mem_univ _,inj_pol _ ?_⟩
    rw [hd, ← hx, add_sub_cancel]
  · intro x _
    rw [hd, add_assoc]

theorem vectorize (π C₀ : P) (n r : ℕ) (hp : π.Monic) (hr : π.natDegree = r)
    (hs : Squarefree π) (hn : 2*r < n) (hu : Good (n+r) C₀) (G : P → ℝ) :
    ∃ f : P, f.Monic ∧ f.natDegree = n ∧ derivative (π*f) = C₀ ∧
      (((3:ℝ)^((n-2*r+2)/3))⁻¹ * ∑ c ∈ @Finset.filter (Fin n → ZMod 3)
        (fun c => derivative (π * (X^n + pol n c)) = C₀) (Classical.decPred _) Finset.univ,
        G (X^n + pol n c)) =
        𝔼 x : Fin ((n-2*r+2)/3) → F, G (f + π^2 * pol _ x ^ 3) := by
  obtain ⟨c,hc⟩ := onto hn hp hr hs C₀ hu
  refine ⟨X ^ n + pol n c, ?_, ?_, hc, ?_⟩
  · apply monic_X_pow_add
    by_cases h : pol n c = 0
    · simp [h]
    rw [degree_eq_natDegree h]
    exact WithBot.coe_lt_coe.mpr ((low_pol n c).resolve_left h)
  · by_cases h : pol n c = 0
    · simp [h]
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa using (low_pol n c).resolve_left h
  · have ef : @Finset.filter (Fin n → ZMod 3)
        (fun d => derivative (π * (X^n + pol n d)) = C₀) (Classical.decPred _) Finset.univ =
        (univ : Finset (Fin n → F)).filter (fun d => out π n d = C₀) :=
      Finset.filter_congr_decidable _ _ _
    rw [ef, fibre_sum hp hr hs c hc G, Fintype.expect_eq_sum_div_card, div_eq_mul_inv, mul_comm]
    simp only [Fintype.card_fun, Fintype.card_fin, F, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]

end ConicGoodFibre

namespace ConicGoodFibre
open ConicFiber FqtPellet Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped BigOperators Classical
noncomputable section

lemma avoid_degree {C : P} (π : P) (hC : C ≠ 0) :
    (∑ q ∈ avoid C π, q.natDegree) ≤ C.natDegree := by
  have hm := monic_normalize hC
  have hs : avoid C π ⊆ primes (normalize C) := by
    intro q hq
    obtain ⟨hmq,hiq,hd⟩ := (mem_primes_iff hC).mp (mem_sel.mp hq).1
    exact (mem_primes_iff hm.ne_zero).mpr ⟨hmq,hiq,dvd_normalize_iff.mpr hd⟩
  calc
    _ ≤ ∑ q ∈ primes (normalize C), q.natDegree := sum_le_sum_of_subset hs
    _ ≤ ∑ q ∈ primes (normalize C), vp q (normalize C) * q.natDegree := by
      refine sum_le_sum fun q hq => ?_
      exact Nat.le_mul_of_pos_left _ (vp_pos_of_mem_primes hm.ne_zero hq)
    _ = C.natDegree := sum_vp_mul_natDegree _ _ hm natDegree_normalize

lemma simple_ord {p C : P} (hC : C ≠ 0) (hm : p.Monic) (hi : Irreducible p)
    (hd : p ∣ C) (hs : ¬ p^2 ∣ C) : ord p C = 1 := by
  have hp := (mem_primes_iff hC).mpr ⟨hm,hi,hd⟩
  rw [ord_vp hC hp]
  have hl := vp_pos_of_mem_primes hC hp
  rw [pow_dvd_iff_le_vp hm hi hC] at hs
  omega

def residueWeight (C : P) (c : P → P) (q x : P) : ℝ :=
  (FqtPellet.eta q (x + c q) : ℝ)^ord q C

lemma residueWeight_abs (C : P) (c : P → P) (q x : P) : |residueWeight C c q x| ≤ 1 := by
  rw [residueWeight, abs_pow]
  simpa using pow_le_pow_left₀ (abs_nonneg _) (eta_abs q (x + c q)) (ord q C)

lemma residueWeight_per (C : P) (c : P → P) (q x y : P) (hy : q ∣ y) :
    residueWeight C c q (x+y) = residueWeight C c q x := by
  simp only [residueWeight, eta_per q (c q) x y hy]

theorem pair_weights {π p C D : P} (hC : C ≠ 0) (hD : D ≠ 0)
    (hp : p.Monic) (hir : Irreducible p) (hπ : ¬p ∣ π)
    (hc : p ∣ C) (hs : ¬p^2 ∣ C) (hd : ¬p ∣ D)
    (c d : P → P) (H m a : ℕ)
    (hl : 2*H ≤ p.natDegree) (hu : p.natDegree+2*H ≤ 2*m) (ha : a+H ≤ m)
    (hmass : 2 * (C.natDegree + D.natDegree) ≤ 14*a)
    (hsmall : ∀ q : P, q.Monic → Irreducible q → (q ∣ C ∨ q ∣ D) → q ≠ p → q.natDegree ≤ a)
    (w : ℝ) (hw : 1 ≤ w) (hW : w^(2^15 : ℕ) ≤ (3 : ℝ)^H) :
    |𝔼 x : Vec m, (∏ q ∈ avoid C π, residueWeight C c q (pol m x)) *
      (∏ q ∈ avoid D π, residueWeight D d q (pol m x))| ≤ ((2:ℝ)^14 + 32) / w := by
  let S := (avoid C π).erase p
  let T := avoid D π
  let s := S.disjSum T
  let Q : P ⊕ P → P := Sum.elim id id
  let g : P ⊕ P → P → ℝ := Sum.elim (residueWeight C c) (residueWeight D d)
  have hmem (i : P ⊕ P) (hi : i ∈ s) : (Q i).Monic ∧ Irreducible (Q i) ∧
      ((Q i) ∣ C ∨ (Q i) ∣ D) ∧ (Q i) ≠ p := by
    rcases mem_disjSum.mp hi with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
    · obtain ⟨hne,hqa⟩ := mem_erase.mp hq
      obtain ⟨hm,hqir,hdiv⟩ := (mem_primes_iff hC).mp (mem_sel.mp hqa).1
      exact ⟨hm,hqir,Or.inl hdiv,hne⟩
    · obtain ⟨hm,hqir,hdiv⟩ := (mem_primes_iff hD).mp (mem_sel.mp hq).1
      exact ⟨hm,hqir,Or.inr hdiv,fun he => hd ((show q = p from he) ▸ hdiv)⟩
  have hsize (i) (hi : i ∈ s) : 0 < (Q i).natDegree ∧ (Q i).natDegree ≤ a := by
    obtain ⟨hm,hi',hdiv,hne⟩ := hmem i hi
    exact ⟨irreducible_natDegree_pos hi', hsmall _ hm hi' hdiv hne⟩
  have hnd (i) (hi : i ∈ s) : ¬p ∣ Q i := by
    obtain ⟨hm,hi',_,hne⟩ := hmem i hi
    intro hdv
    exact hne (monic_eq_of_irreducible_dvd_pow hm hi' hp hir (a:=1) (by simpa using hdv)).symm
  have hwt : 2 * ∑ i ∈ s, (Q i).natDegree ≤ 14*a := by
    have hS : (∑ q ∈ S, q.natDegree) ≤ C.natDegree :=
      (sum_le_sum_of_subset (erase_subset p _)).trans (avoid_degree π hC)
    apply le_trans _ hmass
    apply Nat.mul_le_mul_left
    rw [show s = S.disjSum T from rfl, sum_disjSum]
    exact Nat.add_le_add hS (avoid_degree π hD)
  have hg (i) (_ : i ∈ s) (x : P) : |g i x| ≤ 1 := by
    cases i <;> exact residueWeight_abs _ _ _ _
  have hper (i) (_ : i ∈ s) (x y : P) (hy : Q i ∣ y) : g i (x + y) = g i x := by
    cases i <;> exact residueWeight_per _ _ _ _ _ hy
  have hpm : p ∈ avoid C π := mem_sel.mpr ⟨(mem_primes_iff hC).mpr ⟨hp,hir,hc⟩,hπ⟩
  have he (x : P) :
      (∏ q ∈ avoid C π, residueWeight C c q x) * (∏ q ∈ avoid D π, residueWeight D d q x) =
      (∏ i ∈ s, g i x) * (FqtPellet.eta p (x + c p) : ℝ) := by
    have h1 : residueWeight C c p x = (FqtPellet.eta p (x + c p) : ℝ) := by
      rw [residueWeight, simple_ord hC hp hir hc hs, pow_one]
    rw [← prod_erase_mul _ _ hpm, h1, show s = S.disjSum T from rfl, prod_disjSum]
    exact mul_right_comm _ _ _
  simp_rw [he]
  exact polynomial_bins s Q g hp hir (c p) H m a hl hu ha hsize hwt hnd hg hper w hw hW

theorem pair_cancel {π p C D f g : P} (hπ : π.Monic)
    (hf : f.Monic) (hg : g.Monic) (hC : C ≠ 0) (hD : D ≠ 0)
    (heC : C = derivative (π*f)) (heD : D = derivative (π*g))
    (hp : p.Monic) (hir : Irreducible p) (hnp : ¬p ∣ π)
    (hsel : (p ∣ C ∧ ¬p^2 ∣ C ∧ ¬p ∣ D) ∨ (p ∣ D ∧ ¬p^2 ∣ D ∧ ¬p ∣ C))
    (H m a : ℕ) (hm : m = (f.natDegree - 2*π.natDegree + 2)/3)
    (hm' : m = (g.natDegree - 2*π.natDegree + 2)/3)
    (hl : 2*H ≤ p.natDegree) (hu : p.natDegree+2*H ≤ 2*m) (ha : a+H ≤ m)
    (hmass : 2 * (C.natDegree + D.natDegree) ≤ 14*a)
    (hsmall : ∀ q : P, q.Monic → Irreducible q → (q ∣ C ∨ q ∣ D) → q ≠ p → q.natDegree ≤ a)
    (w : ℝ) (hw : 1 ≤ w) (hW : w^(2^15 : ℕ) ≤ (3 : ℝ)^H) :
    |𝔼 x : Vec m, (FqtPellet.mu (f + π^2 * pol m x ^ 3) : ℝ) *
      (FqtPellet.mu (g + π^2 * pol m x ^ 3) : ℝ)| ≤ ((2:ℝ)^14 + 32) / w := by
  obtain ⟨α,c,hα,hc⟩ := row_decomp hπ hf hC heC m hm
  obtain ⟨β,d,hβ,hd⟩ := row_decomp hπ hg hD heD m hm'
  let A (x : Vec m) := ∏ q ∈ avoid C π, residueWeight C c q (pol m x)
  let B (x : Vec m) := ∏ q ∈ avoid D π, residueWeight D d q (pol m x)
  have hwt : |𝔼 x : Vec m, A x * B x| ≤ ((2:ℝ)^14 + 32) / w := by
    rcases hsel with ⟨hdv,hs,hn⟩|⟨hdv,hs,hn⟩
    · exact pair_weights hC hD hp hir hnp hdv hs hn c d H m a hl hu ha hmass hsmall w hw hW
    · simp_rw [mul_comm (A _) (B _)]
      rw [add_comm C.natDegree] at hmass
      exact pair_weights hD hC hp hir hnp hdv hs hn d c H m a hl hu ha hmass
        (fun q hmq hiq hh => hsmall q hmq hiq hh.symm) w hw hW
  have he (x : Vec m) :
      (FqtPellet.mu (f + π^2 * pol m x ^ 3) : ℝ) * (FqtPellet.mu (g + π^2 * pol m x ^ 3) : ℝ) =
        (α*β) * (A x * B x) := by
    rw [hc _ (low_pol m x), hd _ (low_pol m x)]
    exact mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  rw [← mul_expect, abs_mul, abs_mul]
  have hab : |α| * |β| ≤ 1 := by
    simpa using mul_le_mul hα hβ (abs_nonneg _) zero_le_one
  exact (mul_le_of_le_one_left (abs_nonneg _) hab).trans hwt

end
end ConicGoodFibre

namespace ConicGoodFibre
open ConicFiber Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped BigOperators

theorem core_bound (μ : P → ℤ) (hμ : IsMu μ)
    (n r m H a : ℕ) (b w : ℝ) (h π C₀ : P)
    (hm : m = (n - 2*r + 2)/3) (hn : 2*r + h.natDegree < n)
    (hshift : r+h.natDegree < 2*H) (hH : 0 < H) (hHa : 2*H ≤ a)
    (hanc : ((2*H:ℕ):ℝ) ≤ (9:ℝ)/100*n) (hmass : 4*(n+r-1) ≤ 14*a) (ha : a+H ≤ m)
    (hb : b < 2*(a:ℝ)) (hw : 1 ≤ w) (hW : w^(2^15 : ℕ) ≤ (3:ℝ)^H)
    (hk : ¬3 ∣ n + r) (hπ : π.Monic) (hr : π.natDegree = r)
    (hs : Squarefree π) (hd : derivative (π*h) ≠ 0) (hu : Good (n+r) C₀)
    (hr0 : repDeg (n+r-1) C₀ ≤ H)
    (hr1 : repDeg (n+r-1) (C₀ + derivative (π*h)) ≤ H)
    (hbig : (bigSimpleDeg (n+r-1) a C₀ : ℝ) +
      (bigSimpleDeg (n+r-1) a (C₀ + derivative (π*h)) : ℝ) ≤ b)
    (hanchor : ∃ p : P, p.Monic ∧ Irreducible p ∧ p ∣ C₀ ∧ ¬p^2 ∣ C₀ ∧
      (9:ℝ)/100*n ≤ p.natDegree) :
    |((3:ℝ)^m)⁻¹ * ∑ c ∈ @Finset.filter (Fin n → ZMod 3)
        (fun c => derivative (π * monicPoly n c) = C₀)
        (Classical.decPred _) Finset.univ,
          (μ (monicPoly n c) : ℝ) * (μ (monicPoly n c + h) : ℝ)| ≤ ((2:ℝ)^14 + 32)/w := by
  let C₁ := C₀ + derivative (π*h)
  obtain ⟨h0,hd0,h1,hd1,_⟩ := pert hr hk hn hu
  have hdiff : C₀ ≠ C₁ := fun he => hd (add_left_cancel (show C₀ + derivative (π*h) =
    C₀ + 0 by rw [add_zero]; exact he.symm))
  have hdifdeg : (C₁ - C₀).natDegree < 2*H := by
    rw [show C₁ = C₀ + derivative (π*h) from rfl, add_sub_cancel_left]
    refine lt_of_le_of_lt (natDegree_derivative_le _) ?_
    exact lt_of_le_of_lt ((Nat.sub_le _ _).trans (natDegree_mul_le (p:=π) (q:=h))) (by rwa [hr])
  have hanchor' : ∃ p : P, p.Monic ∧ Irreducible p ∧ p ∣ C₀ ∧ ¬p^2 ∣ C₀ ∧
      2*H ≤ p.natDegree := by
    obtain ⟨p,pm,pi,pd,ps,pa⟩ := hanchor
    exact ⟨p,pm,pi,pd,ps,by exact_mod_cast hanc.trans pa⟩
  obtain ⟨p,hp,hir,hl,hup,hsel,hsmall⟩ := select_prime (n+r-1) a H b C₀ C₁
    h0 h1 hd0 hd1 hHa hH hdiff hdifdeg hb hr0 hr1 hbig hanchor'
  have hnp : ¬ p ∣ π := fun hdiv => by
    have hle := natDegree_le_of_dvd hdiv hπ.ne_zero
    omega
  let G (f : P) : ℝ := (μ f : ℝ) * (μ (f+h) : ℝ)
  obtain ⟨f,hf,hfn,hef,hvec⟩ := vectorize π C₀ n r hπ hr hs (by omega) hu G
  have hfg : (f + h).Monic ∧ (f + h).natDegree = n := by
    rw [add_comm]
    exact mem_mon_iff.mp (FqtPellet.shift_mon (mem_mon_iff.mpr ⟨hf,hfn⟩) (.inr (by omega)))
  have heD : C₁ = derivative (π * (f+h)) := by
    rw [mul_add, map_add, hef]
  have hcap : 2 * (C₀.natDegree + C₁.natDegree) ≤ 14*a := by
    dsimp only [C₁]
    rw [hd0,hd1]
    omega
  have hpair := pair_cancel hπ hf hfg.1 h0 h1 hef.symm heD hp hir hnp hsel H m a
    (by rw [hfn,hr,hm]) (by rw [hfg.2,hr,hm]) hl (by omega) ha hcap hsmall w hw hW
  rw [← hm] at hvec
  have he (x : Vec m) :
      G (f + π^2 * pol m x ^ 3) =
      (FqtPellet.mu (f + π^2 * pol m x ^ 3) : ℝ) *
        (FqtPellet.mu (f+h + π^2 * pol m x ^ 3) : ℝ) := by
    unfold G
    rw [mu_eq μ hμ, mu_eq μ hμ, add_right_comm f _ h]
  simp_rw [he] at hvec
  exact (congrArg abs hvec).le.trans hpair

end ConicGoodFibre

namespace ConicGoodFibre

private theorem numerical_rate_aux {D n : ℕ} (hD : 0 < D) (hn : D ≤ n) :
    let c := (1 : ℝ) / ((2:ℝ)^16 * D)
    let w := (3:ℝ) ^ (c * n)
    0 < c ∧ 1 ≤ w ∧ w^(2^15 : ℕ) ≤ (3:ℝ)^(n/D) ∧
    ((2:ℝ)^14 + 32) / w = ((2:ℝ)^14 + 32) * (3:ℝ)^(-c * n) := by
  intro c w
  have hhalf : n ≤ 2 * (n/D) * D := by
    have h := Nat.div_add_mod n D
    have hm := Nat.mod_lt n hD
    have h₁ : 1 ≤ n / D := (Nat.le_div_iff_mul_le hD).mpr (by simpa)
    have hd : D ≤ D * (n / D) := Nat.le_mul_of_pos_right _ h₁
    rw [mul_assoc, mul_comm (n/D)]
    omega
  have hd : 0 < (D:ℝ) := by positivity
  have hc : 0 < c := by unfold c; positivity
  refine ⟨hc, Real.one_le_rpow (by norm_num) (by positivity), ?_, ?_⟩
  · unfold w
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3),
      ← Real.rpow_natCast (3:ℝ) (n / D)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold c
    have hreal : (n:ℝ) ≤ 2 * (↑(n/D : ℕ):ℝ) * D := by exact_mod_cast hhalf
    norm_num
    field_simp
    linarith
  · unfold w
    rw [neg_mul, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3), div_eq_mul_inv]

theorem numerical (C d : ℕ) (hC : 1 ≤ C) :
    ∃ (cBW : ℝ) (n₀ : ℕ), 0 < cBW ∧
      ∀ n r : ℕ, n₀ ≤ n →
        (r = n / (10^32 * (C+1)) ∨ r = n / (10^32 * (C+1)) + 1) →
        let m : ℕ := (n - 2*r + 2)/3
        let H : ℕ := n / (10^32 * (C+1))
        let a : ℕ := m - 3*H
        let b : ℝ := (2*a:ℝ) - (n:ℝ) / ((10^32 * (C+1) : ℕ) : ℝ)
        2*r + d < n ∧ r+d < 2*H ∧ 0 < H ∧ 2*H ≤ a ∧
        ((2*H:ℕ):ℝ) ≤ (9:ℝ)/100*n ∧ 4*(n+r-1) ≤ 14*a ∧ a+H ≤ m ∧
        b < 2*(a:ℝ) ∧ ∃ w : ℝ, 1 ≤ w ∧ w^(2^15 : ℕ) ≤ (3:ℝ)^H ∧
          ((2:ℝ)^14+32)/w ≤ ((2:ℝ)^14+32)*(3:ℝ)^(-cBW*(n:ℝ)) := by
  let D : ℕ := 10^32 * (C+1)
  have hD : 1000 ≤ D := by unfold D; omega
  have hp : 0 < D := by omega
  let c := (1 : ℝ) / ((2:ℝ)^16 * D)
  refine ⟨c, D*(d+5), by unfold c; positivity, ?_⟩
  intro n r hn hr m H a b
  change r = H ∨ r = H + 1 at hr
  have h₁ : d+5 ≤ H := (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])
  have h₂ : 1000*H ≤ n := (Nat.mul_le_mul_right H hD).trans (Nat.mul_div_le _ _)
  have h₃ : D ≤ n := (Nat.le_mul_of_pos_right _ (by omega : 0 < d+5)).trans hn
  obtain ⟨_,hw,hu,hf⟩ := numerical_rate_aux hp h₃
  refine ⟨by omega,by omega,by omega,by omega,?_,by omega,by omega,?_,
      (3:ℝ)^(c*n),hw,hu,hf.le⟩
  · have hreal : 1000 * (H : ℝ) ≤ (n : ℝ) := by exact_mod_cast h₂
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) H]
  · have hn' : 0 < n := hp.trans_le h₃
    exact sub_lt_self _ (show 0 < (n : ℝ)/D by positivity)

end ConicGoodFibre

theorem Conjectures.TwinPrimes.F3ConicGoodFibreBombieriWeil : (
  let poly : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => Polynomial.X ^ k + poly k c;
  ∀ (mu : Polynomial (ZMod 3) → ℤ),
    (∀ f : Polynomial (ZMod 3),
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0))) →
  ∀ (C : ℕ) (h : Polynomial (ZMod 3)), 1 ≤ C → h ≠ 0 →
    ∃ (cBW ABW : ℝ) (n₀ : ℕ), 0 < cBW ∧ 0 < ABW ∧
      ∀ (n r : ℕ), n₀ ≤ n →
        (r = n / (10 ^ 32 * (C + 1)) ∨ r = n / (10 ^ 32 * (C + 1)) + 1) →
        ¬(3 ∣ n + r) →
        let N : ℕ := n + r - 1;
        let m : ℕ := (n - 2 * r + 2) / 3;
        let H : ℕ := n / (10 ^ 32 * (C + 1));
        let a : ℕ := m - 3 * H;
        let b : ℝ := (2 * a : ℝ) - (n : ℝ) / ((10 ^ 32 * (C + 1) : ℕ) : ℝ);
        let isV : Polynomial (ZMod 3) → Prop :=
          fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
        let isA : Polynomial (ZMod 3) → Prop :=
          fun U => isV (U - Polynomial.derivative (Polynomial.X ^ (n + r)));
        let repDeg : Polynomial (ZMod 3) → ℕ := fun U =>
          ∑ d ∈ Finset.range (N + 1),
            d * (@Finset.filter (Fin d → ZMod 3)
              (fun c => Irreducible (monicPoly d c) ∧ (monicPoly d c) ^ 2 ∣ U)
              (Classical.decPred _) Finset.univ).card;
        let bigSimpleDeg : Polynomial (ZMod 3) → ℕ := fun U =>
          ∑ d ∈ Finset.range (N + 1),
            if a < d then
              d * (@Finset.filter (Fin d → ZMod 3)
                (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ U ∧ ¬((monicPoly d c) ^ 2 ∣ U))
                (Classical.decPred _) Finset.univ).card
            else 0;
        ∀ (π C₀ : Polynomial (ZMod 3)),
          π.Monic → π.natDegree = r → Squarefree π →
          Polynomial.derivative (π * h) ≠ 0 → isA C₀ →
          let C₁ : Polynomial (ZMod 3) := C₀ + Polynomial.derivative (π * h);
          repDeg C₀ ≤ H → repDeg C₁ ≤ H →
          (bigSimpleDeg C₀ : ℝ) + (bigSimpleDeg C₁ : ℝ) ≤ b →
          (∃ p : Polynomial (ZMod 3), p.Monic ∧ Irreducible p ∧ p ∣ C₀ ∧ ¬(p ^ 2 ∣ C₀) ∧
            (9 : ℝ) / 100 * (n : ℝ) ≤ (p.natDegree : ℝ)) →
          |((3 : ℝ) ^ m)⁻¹ * ∑ c ∈ @Finset.filter (Fin n → ZMod 3)
              (fun c => Polynomial.derivative (π * monicPoly n c) = C₀)
              (Classical.decPred _) Finset.univ,
              (mu (monicPoly n c) : ℝ) * (mu (monicPoly n c + h) : ℝ)|
            ≤ ABW * (3 : ℝ) ^ (-cBW * (n : ℝ))
) := by
  intro _poly _monic μ hμ C h hC _hh
  obtain ⟨c,n₀,hc,hnum⟩ := ConicGoodFibre.numerical C h.natDegree hC
  refine ⟨c, (2:ℝ)^14 + 32, n₀, hc, by positivity, ?_⟩
  intro n r hn hr hk N m H a b _isV _isA _rep _big π C₀ hπ hdeg hs hd hu C₁ hr0 hr1 hbig hanchor
  obtain ⟨hn',hshift,hH,hHa,hanc,hmass,ha,hb,w,hw,hW,hout⟩ := hnum n r hn hr
  exact (ConicGoodFibre.core_bound μ hμ n r m H a b w h π C₀ rfl hn' hshift hH hHa
    hanc hmass ha hb hw hW hk hπ hdeg hs hd hu hr0 hr1 hbig hanchor).trans hout
