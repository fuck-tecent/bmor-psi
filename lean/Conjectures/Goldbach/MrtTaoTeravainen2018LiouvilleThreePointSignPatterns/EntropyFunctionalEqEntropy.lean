import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.EntropyFunctionalEqBase

/-!
# Information-Theoretic Tools for Tao-Teravainen (2018)

Self-contained information-theoretic lemmas (pure Mathlib plus EntropyFunctionalEqBase, no Main):
- Section 1: Hoeffding MGF lemma and CRT product MGF bound on dyadic prime bands,
- Section 2: Conditional Donsker-Varadhan entropy inequality and quadratic optimization,
- Section 3: CRT pair bijection and shift equivariance / continuity of conditional entropy.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real Tao2016Chowla

noncomputable section

/-! ### Section 1: Hoeffding MGF lemma and CRT product MGF bound -/

/-- Scalar Hoeffding inequality: for `θ ∈ [0, 1]` and all `s : ℝ`,
`(1 - θ) * exp (-θ * s) + θ * exp ((1 - θ) * s) ≤ exp (s^2 / 8)`. -/
lemma scalar_hoeffding_aux {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (s : ℝ) :
    (1 - θ) * Real.exp (-θ * s) + θ * Real.exp ((1 - θ) * s) ≤ Real.exp (s ^ 2 / 8) := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos
  · simp only [sub_zero, one_mul, neg_zero, zero_mul, Real.exp_zero, add_zero]
    exact Real.one_le_exp (by positivity)
  rcases eq_or_lt_of_le hθ1 with rfl | hθlt
  · simp only [sub_self, zero_mul, one_mul, Real.exp_zero, zero_add]
    exact Real.one_le_exp (by positivity)
  have h1θ : 0 < 1 - θ := by linarith
  let h : ℝ → ℝ := fun u => (1 - θ) + θ * Real.exp u
  have hh_pos : ∀ u : ℝ, 0 < h u := fun u => by dsimp [h]; positivity
  let g : ℝ → ℝ := fun u => u ^ 2 / 8 + θ * u - Real.log (h u)
  let g' : ℝ → ℝ := fun u => u / 4 + θ - (θ * Real.exp u) / h u
  let g'' : ℝ → ℝ := fun u => 1 / 4 - ((1 - θ) * (θ * Real.exp u)) / (h u) ^ 2
  have hg0 : g 0 = 0 := by dsimp [g, h]; norm_num
  have hg'0 : g' 0 = 0 := by dsimp [g', h]; norm_num
  have hdh : ∀ u : ℝ, HasDerivAt h (θ * Real.exp u) u := fun u => by
    have h1 := ((Real.hasDerivAt_exp u).const_mul θ).const_add (1 - θ)
    simpa [h] using h1
  have hd1 : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u => by
    have h1 : HasDerivAt (fun x => x ^ 2 / 8) (u / 4) u := by
      have hp := ((hasDerivAt_id u).pow 2).div_const (8 : ℝ)
      convert hp using 1
      · funext x; simp
      · simp; ring
    have h2 : HasDerivAt (fun x => θ * x) θ u := by
      simpa using (hasDerivAt_id u).const_mul θ
    have h3 : HasDerivAt (fun x => Real.log (h x)) ((θ * Real.exp u) / h u) u :=
      (hdh u).log (hh_pos u).ne'
    exact (h1.add h2).sub h3
  have hd2 : ∀ u : ℝ, HasDerivAt g' (g'' u) u := fun u => by
    have h1 : HasDerivAt (fun x => x / 4 + θ) (1 / 4) u := by
      simpa using ((hasDerivAt_id u).div_const (4 : ℝ)).add_const θ
    have hnum : HasDerivAt (fun x => θ * Real.exp x) (θ * Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_mul θ
    have hq := hnum.div (hdh u) (hh_pos u).ne'
    convert h1.sub hq using 1
    dsimp [g'', h]
    have hne : (1 - θ) + θ * Real.exp u ≠ 0 := (hh_pos u).ne'
    field_simp [hne]; ring
  have hg''_nn : ∀ u : ℝ, 0 ≤ g'' u := fun u => by
    dsimp [g'', h]
    have hsq : 0 < ((1 - θ) + θ * Real.exp u) ^ 2 := sq_pos_of_pos (hh_pos u)
    rw [sub_nonneg, div_le_iff₀ hsq]
    nlinarith [sq_nonneg ((1 - θ) - θ * Real.exp u)]
  have hg'_mono : Monotone g' := monotone_of_deriv_nonneg
    (fun u => (hd2 u).differentiableAt)
    (fun u => by rw [(hd2 u).deriv]; exact hg''_nn u)
  have hgs_nn : 0 ≤ g s := by
    rcases le_total 0 s with hs0 | hs0
    · have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hd1 u).continuousAt.continuousWithinAt)
        (fun u _ => (hd1 u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hd1 u).deriv, ← hg'0]
          exact hg'_mono (le_of_lt (by simpa [interior_Ici] using hu)))
      have := hmono (Set.mem_Ici.mpr le_rfl) hs0 hs0
      linarith [hg0]
    · have hanti : AntitoneOn g (Set.Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun u _ => (hd1 u).continuousAt.continuousWithinAt)
        (fun u _ => (hd1 u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hd1 u).deriv, ← hg'0]
          exact hg'_mono (le_of_lt (by simpa [interior_Iic] using hu)))
      have := hanti hs0 (Set.mem_Iic.mpr le_rfl) hs0
      linarith [hg0]
  have hlhs_eq :
      (1 - θ) * Real.exp (-θ * s) + θ * Real.exp ((1 - θ) * s) =
        Real.exp (-θ * s) * h s := by
    dsimp [h]
    rw [mul_add, mul_comm (Real.exp (-θ * s)) (1 - θ), ← mul_assoc,
      mul_comm (Real.exp (-θ * s)) θ, mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hlhs_eq, ← Real.exp_log (hh_pos s), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  dsimp [g] at hgs_nn
  linarith

/-- Hoeffding MGF lemma for a zero-mean function on `Fin p` bounded in `[a, b]`. -/
lemma hoeffding_mgf_fin {p : ℕ} (hp : 1 ≤ p) (g : Fin p → ℝ) {a b : ℝ} (hab : a < b)
    (hmean : ∑ r : Fin p, g r = 0) (hrange : ∀ r : Fin p, a ≤ g r ∧ g r ≤ b) (t : ℝ) :
    (p : ℝ)⁻¹ * ∑ r : Fin p, Real.exp (t * g r) ≤ Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hr0 : Fin p := ⟨0, by omega⟩
  have ha_le0 : a ≤ 0 := by
    by_contra hlt; push Not at hlt
    have hpos : 0 < ∑ r : Fin p, g r :=
      Finset.sum_pos (fun r _ => lt_of_lt_of_le hlt (hrange r).1) ⟨hr0, Finset.mem_univ hr0⟩
    linarith
  have hb_ge0 : 0 ≤ b := by
    by_contra hlt; push Not at hlt
    have hneg : ∑ r : Fin p, g r < 0 :=
      Finset.sum_neg (fun r _ => lt_of_le_of_lt (hrange r).2 hlt) ⟨hr0, Finset.mem_univ hr0⟩
    linarith
  have hconv : ∀ r : Fin p,
      Real.exp (t * g r) ≤
        ((b - g r) / (b - a)) * Real.exp (t * a) +
        ((g r - a) / (b - a)) * Real.exp (t * b) := by
    intro r
    have hα : 0 ≤ (b - g r) / (b - a) := div_nonneg (sub_nonneg.mpr (hrange r).2) hba_pos.le
    have hβ : 0 ≤ (g r - a) / (b - a) := div_nonneg (sub_nonneg.mpr (hrange r).1) hba_pos.le
    have hsum1 : (b - g r) / (b - a) + (g r - a) / (b - a) = 1 := by
      field_simp [hba_pos.ne']; ring
    have hcomb : ((b - g r) / (b - a)) * (t * a) + ((g r - a) / (b - a)) * (t * b) = t * g r := by
      field_simp [hba_pos.ne']; ring
    have hc := convexOn_exp.2 (Set.mem_univ (t * a)) (Set.mem_univ (t * b)) hα hβ hsum1
    simpa only [smul_eq_mul, hcomb] using hc
  have hsum_le :
      (p : ℝ)⁻¹ * ∑ r : Fin p, Real.exp (t * g r) ≤
        (b / (b - a)) * Real.exp (t * a) + ((-a) / (b - a)) * Real.exp (t * b) := by
    calc
      (p : ℝ)⁻¹ * ∑ r : Fin p, Real.exp (t * g r)
        ≤ (p : ℝ)⁻¹ * ∑ r : Fin p,
            (((b - g r) / (b - a)) * Real.exp (t * a) +
              ((g r - a) / (b - a)) * Real.exp (t * b)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hconv r) (inv_nonneg.mpr hp_pos.le)
      _ = (b / (b - a)) * Real.exp (t * a) + ((-a) / (b - a)) * Real.exp (t * b) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            ← Finset.sum_div, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, nsmul_eq_mul, hmean]
          field_simp [hp_pos.ne', hba_pos.ne']; ring
  let θ : ℝ := (-a) / (b - a)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hba_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hba_pos).mpr (by linarith)
  have h1θ : 1 - θ = b / (b - a) := by dsimp [θ]; field_simp [hba_pos.ne']; ring
  have hta : -θ * (t * (b - a)) = t * a := by dsimp [θ]; field_simp [hba_pos.ne']
  have htb : (1 - θ) * (t * (b - a)) = t * b := by rw [h1θ]; field_simp [hba_pos.ne']
  have hsq : (t * (b - a)) ^ 2 / 8 = t ^ 2 * (b - a) ^ 2 / 8 := by ring
  refine hsum_le.trans ?_
  rw [← h1θ, ← hta, ← htb, ← hsq]
  exact scalar_hoeffding_aux hθ0 hθ1 (t * (b - a))

/-- CRT bijection `Fin (∏ p ∈ dyadicPrimes m, p) ≃ ∀ p : ↥(dyadicPrimes m), Fin p.1`. -/
lemma crt_equiv_dyadic (m : ℕ) :
    ∃ e : Fin (∏ p ∈ dyadicPrimes m, p) ≃ ∀ p : ↥(dyadicPrimes m), Fin p.1,
      ∀ (z : Fin (∏ p ∈ dyadicPrimes m, p)) (p : ↥(dyadicPrimes m)),
        (e z p).1 = z.1 % p.1 := by
  let P := dyadicPrimes m
  let Q := ∏ p ∈ P, p
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (mem_dyadicPrimes.mp hp).2.2
  let f : Fin Q → (∀ p : ↥P, Fin p.1) := fun z p => ⟨z.1 % p.1, Nat.mod_lt z.1 (hP p.1 p.2).pos⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hdiv : ∀ p ∈ P, p ∣ Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) := by
      intro p hp
      have hp_eq : x.1 % p = y.1 % p := congrArg Fin.val (congrFun hxy ⟨p, hp⟩)
      have hmod : (x.1 : ℤ) ≡ (y.1 : ℤ) [ZMOD (p : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast hp_eq
      exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp hmod.symm)
    have hQdiv : Q ∣ Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) :=
      Finset.prod_primes_dvd _ (fun p hp => (hP p hp).prime) hdiv
    have hlt : Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) < Q := by
      have hx := x.2; have hy := y.2; omega
    have h0 := Nat.eq_zero_of_dvd_of_lt hQdiv hlt
    exact Fin.ext (by omega)
  have hcard : Fintype.card (Fin Q) = Fintype.card (∀ p : ↥P, Fin p.1) := by
    simp only [Fintype.card_fin, Fintype.card_pi]
    exact (Finset.prod_attach P (fun p => p)).symm
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩),
    fun _ _ => rfl⟩

/-- Uniform CRT product Hoeffding MGF bound over a subset `S ⊆ dyadicPrimes m`. -/
lemma crt_uniform_prod_mgf_le {m : ℕ} (S : Finset ℕ) (hS : S ⊆ dyadicPrimes m)
    (W : ∀ p : ↥(dyadicPrimes m), Fin p.1 → ℝ)
    (hzero : ∀ p : ↥(dyadicPrimes m), p.1 ∉ S → ∀ r, W p r = 0)
    (hmean : ∀ p : ↥(dyadicPrimes m), p.1 ∈ S → ∑ r : Fin p.1, W p r = 0)
    (hwidth : ∀ p : ↥(dyadicPrimes m), p.1 ∈ S → ∃ lo : ℝ, ∀ r : Fin p.1, lo ≤ W p r ∧ W p r ≤ lo + 2)
    (t : ℝ) :
    let Q := ∏ p ∈ dyadicPrimes m, p
    (Q : ℝ)⁻¹ * ∑ z : Fin Q,
        Real.exp (t * ∑ p : ↥(dyadicPrimes m),
          W p ⟨z.1 % p.1, Nat.mod_lt z.1 (mem_dyadicPrimes.mp p.2).2.2.pos⟩) ≤
      Real.exp (t ^ 2 / 2 * (S.card : ℝ)) := by
  intro Q
  obtain ⟨e, he⟩ := crt_equiv_dyadic m
  have hsum_eq :
      ∑ z : Fin Q, Real.exp (t * ∑ p : ↥(dyadicPrimes m),
          W p ⟨z.1 % p.1, Nat.mod_lt z.1 (mem_dyadicPrimes.mp p.2).2.2.pos⟩) =
        ∏ p : ↥(dyadicPrimes m), ∑ r : Fin p.1, Real.exp (t * W p r) := by
    have h1 := Fintype.sum_equiv e
      (fun z : Fin Q => Real.exp (t * ∑ p : ↥(dyadicPrimes m),
        W p ⟨z.1 % p.1, Nat.mod_lt z.1 (mem_dyadicPrimes.mp p.2).2.2.pos⟩))
      (fun u : ∀ p : ↥(dyadicPrimes m), Fin p.1 =>
        ∏ p : ↥(dyadicPrimes m), Real.exp (t * W p (u p)))
      (fun z => by
        rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun p _ => ?_
        have harg : (⟨z.1 % p.1, Nat.mod_lt z.1 (mem_dyadicPrimes.mp p.2).2.2.pos⟩ : Fin p.1) = e z p :=
          Fin.ext (he z p).symm
        rw [harg])
    rw [h1]
    exact (Fintype.prod_sum (fun p r => Real.exp (t * W p r))).symm
  have hQ_prod : (Q : ℝ)⁻¹ = ∏ p : ↥(dyadicPrimes m), ((p.1 : ℝ)⁻¹) := by
    dsimp [Q]
    rw [← Finset.prod_attach (dyadicPrimes m) (fun p => p), Nat.cast_prod,
      Finset.prod_inv_distrib]
  rw [hsum_eq, hQ_prod, ← Finset.prod_mul_distrib]
  have hterm : ∀ p : ↥(dyadicPrimes m),
      (p.1 : ℝ)⁻¹ * ∑ r : Fin p.1, Real.exp (t * W p r) ≤
        Real.exp (if p.1 ∈ S then t ^ 2 / 2 else 0) := by
    intro p
    have hp_prime := (mem_dyadicPrimes.mp p.2).2.2
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp_prime.pos
    by_cases hpS : p.1 ∈ S
    · rw [ite_eq_left hpS]
      obtain ⟨lo, hlo⟩ := hwidth p hpS
      have hmgf := hoeffding_mgf_fin (a := lo) (b := lo + 2) hp_prime.pos (W p) (by linarith)
        (hmean p hpS) hlo t
      have hsimp : t ^ 2 * (lo + 2 - lo) ^ 2 / 8 = t ^ 2 / 2 := by ring
      rwa [hsimp] at hmgf
    · rw [ite_eq_right hpS, Real.exp_zero]
      have h0 : ∀ r : Fin p.1, Real.exp (t * W p r) = 1 := fun r => by rw [hzero p hpS r]; simp
      simp_rw [h0]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hp_pos.ne']
  have hprod_le :
      ∏ p : ↥(dyadicPrimes m), ((p.1 : ℝ)⁻¹ * ∑ r : Fin p.1, Real.exp (t * W p r)) ≤
        ∏ p : ↥(dyadicPrimes m), Real.exp (if p.1 ∈ S then t ^ 2 / 2 else 0) := by
    gcongr with p _
    exact hterm p
  calc
    ∏ p : ↥(dyadicPrimes m), ((p.1 : ℝ)⁻¹ * ∑ r : Fin p.1, Real.exp (t * W p r))
      ≤ ∏ p : ↥(dyadicPrimes m), Real.exp (if p.1 ∈ S then t ^ 2 / 2 else 0) := hprod_le
    _ = Real.exp (∑ p : ↥(dyadicPrimes m), if p.1 ∈ S then t ^ 2 / 2 else 0) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (t ^ 2 / 2 * (S.card : ℝ)) := by
        congr 1
        rw [Finset.univ_eq_attach, Finset.sum_attach (dyadicPrimes m) (fun p => if p ∈ S then t ^ 2 / 2 else 0),
          ← Finset.sum_filter]
        have hfilt : (dyadicPrimes m).filter (fun p => p ∈ S) = S := by
          ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Section 2: Conditional Donsker-Varadhan inequality and quadratic optimization -/

/-- Conditional Donsker-Varadhan entropy inequality on weighted finite sample spaces. -/
lemma cond_donsker_varadhan {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Nonempty γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (hsum : ∑ n ∈ Ω, w n = 1)
    (X : ℕ → α) (Y : ℕ → β) (Z : ℕ → γ) (F : γ → α → ℝ) {B : ℝ}
    (hmgf : ∀ a : α, Real.log ((Fintype.card γ : ℝ)⁻¹ * ∑ c : γ, Real.exp (F c a)) ≤ B) :
    ∑ n ∈ Ω, w n * F (Z n) (X n) ≤
      (Real.log (Fintype.card γ : ℝ) - rvCondEnt Ω w Z (fun n => (X n, Y n))) + B := by
  have hγ_pos : (0 : ℝ) < (Fintype.card γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let XY : ℕ → α × β := fun n => (X n, Y n)
  let p : γ × (α × β) → ℝ := push Ω w (fun n => (Z n, XY n))
  let pXY : α × β → ℝ := push Ω w XY
  let part : α → ℝ := fun a => ∑ c : γ, Real.exp (F c a)
  have hpart_pos : ∀ a : α, 0 < part a := fun a =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  let q : γ × (α × β) → ℝ := fun cab => pXY cab.2 * Real.exp (F cab.1 cab.2.1) / part cab.2.1
  have hkl_nn : 0 ≤ klDiv Finset.univ p q := by
    refine klDiv_nonneg _ _ _ (fun _ _ => push_nonneg Ω w hw _ _)
      (fun cab _ => div_nonneg (mul_nonneg (push_nonneg Ω w hw _ _) (Real.exp_pos _).le)
        (hpart_pos cab.2.1).le) ?_ ?_
    · have hsq : ∑ cab : γ × (α × β), q cab = 1 := by
        rw [Fintype.sum_prod_type_right]
        have h1 : ∀ ab : α × β, ∑ c : γ, q (c, ab) = pXY ab := fun ab => by
          dsimp [q]
          rw [← Finset.sum_div, ← Finset.mul_sum]
          exact mul_div_cancel_right₀ _ (hpart_pos ab.1).ne'
        simp_rw [h1]
        dsimp [pXY]; rw [sum_push, hsum]
      have hsp : ∑ cab : γ × (α × β), p cab = 1 := by dsimp [p]; rw [sum_push, hsum]
      linarith
    · intro cab _ hq0
      dsimp [q] at hq0
      have hne : Real.exp (F cab.1 cab.2.1) / part cab.2.1 ≠ 0 :=
        div_ne_zero (Real.exp_pos _).ne' (hpart_pos cab.2.1).ne'
      have hmul : pXY cab.2 * (Real.exp (F cab.1 cab.2.1) / part cab.2.1) = 0 := by
        simpa [mul_div_assoc] using hq0
      have hpXY0 : pXY cab.2 = 0 := (mul_eq_zero.mp hmul).resolve_right hne
      exact push_pair_eq_zero_of_snd Ω w hw Z XY hpXY0
  have hkl_eq :
      klDiv Finset.univ p q =
        -rvCondEnt Ω w Z XY - (∑ n ∈ Ω, w n * F (Z n) (X n)) +
          ∑ ab : α × β, pXY ab * Real.log (part ab.1) := by
    unfold klDiv rvCondEnt rvEnt shannonEnt
    have hterm : ∀ cab : γ × (α × β),
        p cab * Real.log (p cab / q cab) =
          p cab * Real.log (p cab) - p cab * Real.log (pXY cab.2) -
          p cab * F cab.1 cab.2.1 + p cab * Real.log (part cab.2.1) := by
      rintro ⟨c, ⟨a, b⟩⟩
      rcases eq_or_lt_of_le (push_nonneg Ω w hw (fun n => (Z n, XY n)) (c, (a, b))) with h0 | hpos
      · have h0' : p (c, (a, b)) = 0 := h0.symm
        simp [h0']
      · have hpXY_ne : pXY (a, b) ≠ 0 :=
          fun h => hpos.ne' (push_pair_eq_zero_of_snd Ω w hw Z XY h)
        have hexp_ne : Real.exp (F c a) ≠ 0 := (Real.exp_pos _).ne'
        have hpa_ne : part a ≠ 0 := (hpart_pos a).ne'
        dsimp [q]
        rw [Real.log_div hpos.ne' (div_ne_zero (mul_ne_zero hpXY_ne hexp_ne) hpa_ne),
          Real.log_div (mul_ne_zero hpXY_ne hexp_ne) hpa_ne,
          Real.log_mul hpXY_ne hexp_ne, Real.log_exp]
        ring
    rw [Finset.sum_congr rfl fun cab _ => hterm cab]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ cab : γ × (α × β), p cab * Real.log (pXY cab.2) =
        ∑ ab : α × β, pXY ab * Real.log (pXY ab) := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun ab _ => ?_
      dsimp only; rw [← Finset.sum_mul, sum_push_pair_snd]
    have h2 : ∑ cab : γ × (α × β), p cab * Real.log (part cab.2.1) =
        ∑ ab : α × β, pXY ab * Real.log (part ab.1) := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun ab _ => ?_
      dsimp only; rw [← Finset.sum_mul, sum_push_pair_snd]
    have h3 : ∑ cab : γ × (α × β), p cab * F cab.1 cab.2.1 =
        ∑ n ∈ Ω, w n * F (Z n) (X n) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Ω)
        (t := (Finset.univ : Finset (γ × (α × β))))
        (g := fun n => (Z n, XY n)) (f := fun n => w n * F (Z n) (X n))
        (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun cab _ => ?_
      dsimp [p, push]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have heq := (Finset.mem_filter.mp hn).2
      have hZ : Z n = cab.1 := congrArg Prod.fst heq
      have hX : X n = cab.2.1 := congrArg (Prod.fst ∘ Prod.snd) heq
      rw [hZ, hX]
    rw [h1, h2, h3]
    change (∑ x, p x * Real.log (p x)) - (∑ ab, pXY ab * Real.log (pXY ab)) -
      (∑ n ∈ Ω, w n * F (Z n) (X n)) + (∑ ab, pXY ab * Real.log (part ab.1)) = _
    ring
  have hlog_part : ∀ a : α, Real.log (part a) ≤ Real.log (Fintype.card γ : ℝ) + B := by
    intro a
    have hrew : Real.log ((Fintype.card γ : ℝ)⁻¹ * part a) =
        -Real.log (Fintype.card γ : ℝ) + Real.log (part a) := by
      rw [Real.log_mul (inv_ne_zero hγ_pos.ne') (hpart_pos a).ne', Real.log_inv]
    have hle := hmgf a
    change Real.log ((Fintype.card γ : ℝ)⁻¹ * part a) ≤ B at hle
    linarith
  have hpart_sum : ∑ ab : α × β, pXY ab * Real.log (part ab.1) ≤
      Real.log (Fintype.card γ : ℝ) + B := by
    calc
      ∑ ab : α × β, pXY ab * Real.log (part ab.1)
        ≤ ∑ ab : α × β, pXY ab * (Real.log (Fintype.card γ : ℝ) + B) :=
          Finset.sum_le_sum fun ab _ =>
            mul_le_mul_of_nonneg_left (hlog_part ab.1) (push_nonneg Ω w hw XY ab)
      _ = Real.log (Fintype.card γ : ℝ) + B := by
          rw [← Finset.sum_mul]; dsimp [pXY]; rw [sum_push, hsum, one_mul]
  linarith

/-- Quadratic optimization: if `t * E ≤ D + t^2 / 2 * C` for all `t > 0`, then `E ≤ sqrt (2 * C * D)`. -/
lemma opt_quad_bound {E D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → t * E ≤ D + t ^ 2 / 2 * C) :
    E ≤ Real.sqrt (2 * C * D) := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · suffices hE0 : E ≤ 0 by exact hE0.trans (Real.sqrt_nonneg _)
    by_contra hlt; push Not at hlt
    have ht : 0 < (D + 1) / E := div_pos (by linarith) hlt
    have h1 := h ((D + 1) / E) ht
    have hcancel : (D + 1) / E * E = D + 1 := div_mul_cancel₀ _ hlt.ne'
    linarith
  rcases eq_or_lt_of_le hD with rfl | hDpos
  · suffices hE0 : E ≤ 0 by exact hE0.trans (Real.sqrt_nonneg _)
    by_contra hlt; push Not at hlt
    have ht : 0 < E / C := div_pos hlt hCpos
    have h1 := h (E / C) ht
    have h2 : (E / C) ^ 2 / 2 * C = E ^ 2 / (2 * C) := by field_simp [hCpos.ne']
    have h3 : (E / C) * E = E ^ 2 / C := by ring
    rw [zero_add, h2, h3] at h1
    have h4 : 0 < E ^ 2 / (2 * C) := by positivity
    have h5 : E ^ 2 / C = 2 * (E ^ 2 / (2 * C)) := by ring
    linarith
  let t : ℝ := Real.sqrt (2 * D / C)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = 2 * D / C := Real.sq_sqrt (by positivity)
  have h1 := h t ht_pos
  rw [ht_sq] at h1
  have h2 : 2 * D / C / 2 * C = D := by field_simp [hCpos.ne']
  rw [h2] at h1
  have h3 : E ≤ 2 * D / t := (le_div_iff₀ ht_pos).mpr (by linarith)
  have h4 : 2 * D / t = Real.sqrt (2 * C * D) := by
    rw [div_eq_iff ht_pos.ne']
    have hmul : Real.sqrt (2 * C * D) * t = Real.sqrt ((2 * C * D) * (2 * D / C)) :=
      (Real.sqrt_mul (by positivity) _).symm
    have hsimp : (2 * C * D) * (2 * D / C) = (2 * D) ^ 2 := by field_simp [hCpos.ne']
    rw [hmul, hsimp, Real.sqrt_sq (by positivity)]
  linarith

/-! ### Section 3: CRT pair bijection and shift equivariance of conditional entropy -/

/-- CRT pair bijection `Fin (M * N) ≃ Fin M × Fin N` for coprime `M, N ≥ 1`. -/
lemma crt_pair_equiv {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hcop : Nat.Coprime M N) :
    ∃ e : Fin (M * N) ≃ Fin M × Fin N,
      ∀ n : ℕ, e ⟨n % (M * N), Nat.mod_lt n (by nlinarith)⟩ =
        (⟨n % M, Nat.mod_lt n (by omega)⟩, ⟨n % N, Nat.mod_lt n (by omega)⟩) := by
  let f : Fin (M * N) → Fin M × Fin N :=
    fun x => (⟨x.1 % M, Nat.mod_lt x.1 (by omega)⟩, ⟨x.1 % N, Nat.mod_lt x.1 (by omega)⟩)
  have hinj : Function.Injective f := by
    intro x y hxy
    have hM_eq : x.1 % M = y.1 % M := congrArg (Fin.val ∘ Prod.fst) hxy
    have hN_eq : x.1 % N = y.1 % N := congrArg (Fin.val ∘ Prod.snd) hxy
    have hMdvd : M ∣ Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) := by
      have hmod : (x.1 : ℤ) ≡ (y.1 : ℤ) [ZMOD (M : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast hM_eq
      exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp hmod.symm)
    have hNdvd : N ∣ Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) := by
      have hmod : (x.1 : ℤ) ≡ (y.1 : ℤ) [ZMOD (N : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast hN_eq
      exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp hmod.symm)
    have hMNdvd : M * N ∣ Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) :=
      hcop.mul_dvd_of_dvd_of_dvd hMdvd hNdvd
    have hlt : Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) < M * N := by
      have hx := x.2; have hy := y.2; omega
    have h0 := Nat.eq_zero_of_dvd_of_lt hMNdvd hlt
    exact Fin.ext (by omega)
  have hcard : Fintype.card (Fin (M * N)) = Fintype.card (Fin M × Fin N) := by
    simp [Fintype.card_prod]
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩), ?_⟩
  intro n
  apply Prod.ext <;> apply Fin.ext
  · exact Nat.mod_mod_of_dvd n (dvd_mul_right M N)
  · exact Nat.mod_mod_of_dvd n (dvd_mul_left N M)

lemma rvCondEnt_eq_of_equiv_left {α α' β : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [DecidableEq α] [DecidableEq α'] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) (e : α ≃ α') :
    rvCondEnt Ω w (fun n => e (X n)) Y = rvCondEnt Ω w X Y := by
  unfold rvCondEnt
  have h1 := rvEnt_eq_of_equiv Ω w (fun n => (X n, Y n)) (e.prodCongr (Equiv.refl β))
  change rvEnt Ω w (fun n => (e.prodCongr (Equiv.refl β)) (X n, Y n)) - rvEnt Ω w Y = _
  rw [h1]

lemma rvCondEnt_eq_of_equiv_right {α β β' : Type*}
    [Fintype α] [Fintype β] [Fintype β'] [DecidableEq α] [DecidableEq β] [DecidableEq β']
    (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) (e : β ≃ β') :
    rvCondEnt Ω w X (fun n => e (Y n)) = rvCondEnt Ω w X Y := by
  unfold rvCondEnt
  have h1 := rvEnt_eq_of_equiv Ω w (fun n => (X n, Y n)) ((Equiv.refl α).prodCongr e)
  have h2 := rvEnt_eq_of_equiv Ω w Y e
  change rvEnt Ω w (fun n => ((Equiv.refl α).prodCongr e) (X n, Y n)) -
    rvEnt Ω w (fun n => e (Y n)) = _
  rw [h1, h2]

/-- Shift equivariance of conditioning on `n % M`. -/
lemma rvCondEnt_mod_shift {M r : ℕ} (hM : 1 ≤ M) {α : Type*} [Fintype α] [DecidableEq α]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) :
    rvCondEnt Ω w (fun n => X (n + r)) (fun n => (⟨n % M, Nat.mod_lt n (by omega)⟩ : Fin M)) =
      rvCondEnt Ω w (fun n => X (n + r))
        (fun n => (⟨(n + r) % M, Nat.mod_lt _ (by omega)⟩ : Fin M)) := by
  let σ : Fin M ≃ Fin M :=
    { toFun := fun x => ⟨(x.1 + r) % M, Nat.mod_lt _ (by omega)⟩
      invFun := fun y => ⟨(y.1 + (M - r % M)) % M, Nat.mod_lt _ (by omega)⟩
      left_inv := fun x => by
        apply Fin.ext; dsimp only
        have hr : r % M < M := Nat.mod_lt r (by omega)
        have hx : x.1 < M := x.2
        rw [Nat.mod_add_mod]
        have h2 : x.1 + r + (M - r % M) = x.1 + M * (r / M + 1) := by
          have hdiv := Nat.div_add_mod r M; rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      right_inv := fun y => by
        apply Fin.ext; dsimp only
        have hr : r % M < M := Nat.mod_lt r (by omega)
        have hy : y.1 < M := y.2
        rw [Nat.mod_add_mod]
        have h2 : y.1 + (M - r % M) + r = y.1 + M * (r / M + 1) := by
          have hdiv := Nat.div_add_mod r M; rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy] }
  have hcomp :
      (fun n => (⟨(n + r) % M, Nat.mod_lt _ (by omega)⟩ : Fin M)) =
        (fun n => σ ⟨n % M, Nat.mod_lt n (by omega)⟩) := by
    funext n; apply Fin.ext; dsimp [σ]; exact (Nat.mod_add_mod n M r).symm
  rw [hcomp]
  exact (rvCondEnt_eq_of_equiv_right Ω w _ _ σ).symm

/-- Shift continuity of conditional entropy on `(A, N]`. -/
lemma rvCondEnt_shift_diff_Ioc {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A N r : ℕ} (hA : 1 ≤ A) (hAN : A < N) (X : ℕ → α) (Y : ℕ → β) :
    |rvCondEnt (Finset.Ioc A N) (logWIoc A N) (fun n => X (n + r)) (fun n => Y (n + r)) -
      rvCondEnt (Finset.Ioc A N) (logWIoc A N) X Y| ≤
      2 * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) + (Fintype.card β : ℝ)) *
        Real.sqrt (3 * (r : ℝ) / ((A : ℝ) * logHIoc A N)) := by
  have hXY := rvEnt_shift_diff_Ioc (r := r) hA hAN (fun n => (X n, Y n))
  have hY := rvEnt_shift_diff_Ioc (r := r) hA hAN Y
  rw [Fintype.card_prod, Nat.cast_mul] at hXY
  have hrew :
      rvCondEnt (Finset.Ioc A N) (logWIoc A N) (fun n => X (n + r)) (fun n => Y (n + r)) -
        rvCondEnt (Finset.Ioc A N) (logWIoc A N) X Y =
      (rvEnt (Finset.Ioc A N) (logWIoc A N) (fun n => (X (n + r), Y (n + r))) -
        rvEnt (Finset.Ioc A N) (logWIoc A N) (fun n => (X n, Y n))) -
      (rvEnt (Finset.Ioc A N) (logWIoc A N) (fun n => Y (n + r)) -
        rvEnt (Finset.Ioc A N) (logWIoc A N) Y) := by
    unfold rvCondEnt; ring
  rw [hrew]
  have htri := abs_sub
    (rvEnt (Finset.Ioc A N) (logWIoc A N) (fun n => (X (n + r), Y (n + r))) -
      rvEnt (Finset.Ioc A N) (logWIoc A N) (fun n => (X n, Y n)))
    (rvEnt (Finset.Ioc A N) (logWIoc A N) (fun n => Y (n + r)) -
      rvEnt (Finset.Ioc A N) (logWIoc A N) Y)
  linarith

end

end MrtTt2018
