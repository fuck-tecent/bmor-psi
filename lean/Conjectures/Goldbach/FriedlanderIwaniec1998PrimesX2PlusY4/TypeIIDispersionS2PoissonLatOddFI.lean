import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS2PoissonLatCoreFI

/-!
# Type II Dispersion `S₂`: Odd-Prime Sheared Sublattice Decomposition (FI 1998)

Constructs the exact odd-prime signed sheared sublattice decomposition `latListOddP P₀ S z₁ z₂ p`
for every odd prime `p ∈ relPrimesS2 P₀ S z₁ z₂` and proves `latListOddP_spec`:
1. Exact indicator identity for `validBOddP P₀ S z₁ z₂ p`.
2. Exact density identity matching `localS2Factor P₀ S z₁ z₂ p / p^e`.
3. Length bound `≤ (if p ∈ S ∨ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm * z₂.norm) then p ^ 2 else 1) * (e + 1) ^ 3`.
4. Exact sheared-lattice invariants (`a₂₂`, `det`, `E`, `g`, dual congruence, and `p ∣ E` divisibility).
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Odd-Prime Local Predicate and Helpers -/

/-- Exact local `p`-adic validity predicate on `(b₁, b₂) ∈ ℤ × ℤ` matching `localS2Factor`. -/
def validBOddP (P₀ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) (p : ℕ) (b₁ b₂ : ℤ) : Prop :=
  let e := padicValNat p (gCross z₁ z₂).natAbs
  let req : ℤ := ((p ^ (e + if p ∈ S then 1 else 0) : ℕ) : ℤ)
  (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ (p : ℤ) ∣ b₁) ∧
  (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ (p : ℤ) ∣ b₂) ∧
  req ∣ (b₁ ^ 2 * z₂.re - b₂ ^ 2 * z₁.re) ∧
  req ∣ (b₁ ^ 2 * z₂.im - b₂ ^ 2 * z₁.im)

/-- `p^(padicValNat p n) ∣ n` and `¬ p^(padicValNat p n + 1) ∣ n` for prime `p` and `n ≠ 0`. -/
lemma pow_padicValNat_dvd_and_not_dvd {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ^ padicValNat p n ∣ n ∧ ¬ p ^ (padicValNat p n + 1) ∣ n := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hval : padicValNat p n = n.factorization p := by
    rw [Nat.factorization_def n hp, ← padicValNat_def']
  rw [hval]
  refine ⟨Nat.ordProj_dvd n p, fun h => ?_⟩
  have hle := (hp.pow_dvd_iff_le_factorization hn).mp h
  omega

/-- Coprimality between `p ^ r` and an integer `a` not divisible by prime `p`. -/
private lemma isCoprime_pow_of_not_dvd {p r : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    IsCoprime ((p ^ r : ℕ) : ℤ) a := by
  have hnotN : ¬ p ∣ a.natAbs := fun h => ha (Int.ofNat_dvd_left.mpr h)
  have hcopN : Nat.Coprime (p ^ r) a.natAbs := (hp.coprime_iff_not_dvd.mpr hnotN).pow_left r
  rw [Int.isCoprime_iff_gcd_eq_one]
  change Nat.gcd ((p ^ r : ℕ) : ℤ).natAbs a.natAbs = 1
  simpa using hcopN.gcd_eq_one

/-- For primitive `z₁, z₂` and prime `p ∣ gCross z₁ z₂`, choosing the coordinate not divisible by `p`
gives `p ∤ c₁` and `p ∤ c₂`, and reduces the 2-component congruence mod `p^r` (`r ≤ e`) to 1 component. -/
private lemma good_coord_props {p e : ℕ} (hp : p.Prime) {z₁ z₂ : GaussianInt}
    (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂)
    (he_dvd : ((p ^ e : ℕ) : ℤ) ∣ gCross z₁ z₂) (he1 : 1 ≤ e) :
    let c₁ : ℤ := if (p : ℤ) ∣ z₁.re then z₁.im else z₁.re
    let c₂ : ℤ := if (p : ℤ) ∣ z₁.re then z₂.im else z₂.re
    (¬ (p : ℤ) ∣ c₁) ∧ (¬ (p : ℤ) ∣ c₂) ∧
    (∀ (r : ℕ) (x y : ℤ), r ≤ e →
      ((((p ^ r : ℕ) : ℤ) ∣ (x * z₂.re - y * z₁.re) ∧
        ((p ^ r : ℕ) : ℤ) ∣ (x * z₂.im - y * z₁.im)) ↔
       ((p ^ r : ℕ) : ℤ) ∣ (x * c₂ - y * c₁))) ∧
    (∀ (r : ℕ) (x y : ℤ), r ≤ e →
      ((((p ^ r : ℕ) : ℤ) ∣ (x * z₁.re - y * z₂.re) ∧
        ((p ^ r : ℕ) : ℤ) ∣ (x * z₁.im - y * z₂.im)) ↔
       ((p ^ r : ℕ) : ℤ) ∣ (x * c₁ - y * c₂))) ∧
    ((¬ ((p ^ (e + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂) →
      ∀ (x y : ℤ),
        ((((p ^ (e + 1) : ℕ) : ℤ) ∣ (x * z₂.re - y * z₁.re) ∧
          ((p ^ (e + 1) : ℕ) : ℤ) ∣ (x * z₂.im - y * z₁.im)) ↔
         ((p : ℤ) ∣ x ∧ ((p ^ (e + 1) : ℕ) : ℤ) ∣ (x * c₂ - y * c₁)))) := by
  have hp_dvd_Δ : (p : ℤ) ∣ gCross z₁ z₂ :=
    dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)) he_dvd
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hprim_not_both : ∀ z : GaussianInt, IsPrimitive z → ¬ ((p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im) := by
    intro z hz ⟨h1, h2⟩
    have h1N : p ∣ z.re.natAbs := Int.ofNat_dvd_left.mp h1
    have h2N : p ∣ z.im.natAbs := Int.ofNat_dvd_left.mp h2
    have hg : p ∣ Int.gcd z.re z.im := Nat.dvd_gcd h1N h2N
    rw [hz] at hg
    exact hp.not_dvd_one hg
  have hnot_c1 : ¬ (p : ℤ) ∣ (if (p : ℤ) ∣ z₁.re then z₁.im else z₁.re) := by
    split_ifs with h
    · intro hi; exact hprim_not_both z₁ hz₁ ⟨h, hi⟩
    · exact h
  have hnot_c2 : ¬ (p : ℤ) ∣ (if (p : ℤ) ∣ z₁.re then z₂.im else z₂.re) := by
    split_ifs with h
    · intro hi
      have h1i : ¬ (p : ℤ) ∣ z₁.im := fun h' => hprim_not_both z₁ hz₁ ⟨h, h'⟩
      have hd : (p : ℤ) ∣ z₁.im * z₂.re := by
        have hEq : z₁.im * z₂.re = z₁.re * z₂.im - gCross z₁ z₂ := by unfold gCross; ring
        rw [hEq]; exact dvd_sub (dvd_mul_of_dvd_left h _) hp_dvd_Δ
      rcases hpZ.dvd_or_dvd hd with h' | h2r
      · exact h1i h'
      · exact hprim_not_both z₂ hz₂ ⟨h2r, hi⟩
    · intro h2r
      have h2i : ¬ (p : ℤ) ∣ z₂.im := fun h' => hprim_not_both z₂ hz₂ ⟨h2r, h'⟩
      have hd : (p : ℤ) ∣ z₁.re * z₂.im := by
        have hEq : z₁.re * z₂.im = gCross z₁ z₂ + z₁.im * z₂.re := by unfold gCross; ring
        rw [hEq]; exact dvd_add hp_dvd_Δ (dvd_mul_of_dvd_right h2r _)
      rcases hpZ.dvd_or_dvd hd with h1r | h'
      · exact h h1r
      · exact h2i h'
  have hid_im : ∀ x y : ℤ,
      z₁.re * (x * z₂.im - y * z₁.im) - z₁.im * (x * z₂.re - y * z₁.re) = x * gCross z₁ z₂ := by
    intro x y; unfold gCross; ring
  have hid_re : ∀ x y : ℤ,
      z₁.im * (x * z₂.re - y * z₁.re) - z₁.re * (x * z₂.im - y * z₁.im) = -(x * gCross z₁ z₂) := by
    intro x y; unfold gCross; ring
  have hid_im' : ∀ x y : ℤ,
      z₁.re * (x * z₁.im - y * z₂.im) - z₁.im * (x * z₁.re - y * z₂.re) = -(y * gCross z₁ z₂) := by
    intro x y; unfold gCross; ring
  have hid_re' : ∀ x y : ℤ,
      z₁.im * (x * z₁.re - y * z₂.re) - z₁.re * (x * z₁.im - y * z₂.im) = y * gCross z₁ z₂ := by
    intro x y; unfold gCross; ring
  refine ⟨hnot_c1, hnot_c2, ?_, ?_, ?_⟩
  · intro r x y hr
    have hpr_Δ : ((p ^ r : ℕ) : ℤ) ∣ gCross z₁ z₂ :=
      dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p hr) he_dvd
    by_cases hre : (p : ℤ) ∣ z₁.re
    · simp only [hre, ↓reduceIte]
      have hni : ¬ (p : ℤ) ∣ z₁.im := fun hi => hprim_not_both z₁ hz₁ ⟨hre, hi⟩
      have hcop := isCoprime_pow_of_not_dvd (r := r) hp hni
      constructor
      · exact fun h => h.2
      · intro him
        refine ⟨?_, him⟩
        have hmul : ((p ^ r : ℕ) : ℤ) ∣ z₁.im * (x * z₂.re - y * z₁.re) := by
          have hEq : z₁.im * (x * z₂.re - y * z₁.re) =
              z₁.re * (x * z₂.im - y * z₁.im) - x * gCross z₁ z₂ := by
            linarith [hid_re x y]
          rw [hEq]; exact dvd_sub (dvd_mul_of_dvd_right him _) (dvd_mul_of_dvd_right hpr_Δ _)
        exact hcop.dvd_of_dvd_mul_left hmul
    · simp only [hre, ↓reduceIte]
      have hcop := isCoprime_pow_of_not_dvd (r := r) hp hre
      constructor
      · exact fun h => h.1
      · intro hre_d
        refine ⟨hre_d, ?_⟩
        have hmul : ((p ^ r : ℕ) : ℤ) ∣ z₁.re * (x * z₂.im - y * z₁.im) := by
          have hEq : z₁.re * (x * z₂.im - y * z₁.im) =
              z₁.im * (x * z₂.re - y * z₁.re) + x * gCross z₁ z₂ := by
            linarith [hid_im x y]
          rw [hEq]; exact dvd_add (dvd_mul_of_dvd_right hre_d _) (dvd_mul_of_dvd_right hpr_Δ _)
        exact hcop.dvd_of_dvd_mul_left hmul
  · intro r x y hr
    have hpr_Δ : ((p ^ r : ℕ) : ℤ) ∣ gCross z₁ z₂ :=
      dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p hr) he_dvd
    by_cases hre : (p : ℤ) ∣ z₁.re
    · simp only [hre, ↓reduceIte]
      have hni : ¬ (p : ℤ) ∣ z₁.im := fun hi => hprim_not_both z₁ hz₁ ⟨hre, hi⟩
      have hcop := isCoprime_pow_of_not_dvd (r := r) hp hni
      constructor
      · exact fun h => h.2
      · intro him
        refine ⟨?_, him⟩
        have hmul : ((p ^ r : ℕ) : ℤ) ∣ z₁.im * (x * z₁.re - y * z₂.re) := by
          have hEq : z₁.im * (x * z₁.re - y * z₂.re) =
              z₁.re * (x * z₁.im - y * z₂.im) + y * gCross z₁ z₂ := by
            linarith [hid_re' x y]
          rw [hEq]; exact dvd_add (dvd_mul_of_dvd_right him _) (dvd_mul_of_dvd_right hpr_Δ _)
        exact hcop.dvd_of_dvd_mul_left hmul
    · simp only [hre, ↓reduceIte]
      have hcop := isCoprime_pow_of_not_dvd (r := r) hp hre
      constructor
      · exact fun h => h.1
      · intro hre_d
        refine ⟨hre_d, ?_⟩
        have hmul : ((p ^ r : ℕ) : ℤ) ∣ z₁.re * (x * z₁.im - y * z₂.im) := by
          have hEq : z₁.re * (x * z₁.im - y * z₂.im) =
              z₁.im * (x * z₁.re - y * z₂.re) - y * gCross z₁ z₂ := by
            linarith [hid_im' x y]
          rw [hEq]; exact dvd_sub (dvd_mul_of_dvd_right hre_d _) (dvd_mul_of_dvd_right hpr_Δ _)
        exact hcop.dvd_of_dvd_mul_left hmul
  · intro hnot_ep1 x y
    have hpx_of_ep1 : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (x * gCross z₁ z₂) → (p : ℤ) ∣ x := by
      intro hd
      by_contra hnx
      have hcop := isCoprime_pow_of_not_dvd (r := e + 1) hp hnx
      exact hnot_ep1 (hcop.dvd_of_dvd_mul_left hd)
    have hep1_of_px : (p : ℤ) ∣ x → ((p ^ (e + 1) : ℕ) : ℤ) ∣ (x * gCross z₁ z₂) := by
      intro hx
      have hmul := mul_dvd_mul hx he_dvd
      convert hmul using 1; rw [pow_succ]; push_cast; ring
    by_cases hre : (p : ℤ) ∣ z₁.re
    · simp only [hre, ↓reduceIte]
      have hni : ¬ (p : ℤ) ∣ z₁.im := fun hi => hprim_not_both z₁ hz₁ ⟨hre, hi⟩
      have hcop := isCoprime_pow_of_not_dvd (r := e + 1) hp hni
      constructor
      · rintro ⟨hdre, hdim⟩
        refine ⟨hpx_of_ep1 ?_, hdim⟩
        have hEq : x * gCross z₁ z₂ =
            z₁.re * (x * z₂.im - y * z₁.im) - z₁.im * (x * z₂.re - y * z₁.re) := (hid_im x y).symm
        rw [hEq]; exact dvd_sub (dvd_mul_of_dvd_right hdim _) (dvd_mul_of_dvd_right hdre _)
      · rintro ⟨hx, hdim⟩
        refine ⟨?_, hdim⟩
        have hmul : ((p ^ (e + 1) : ℕ) : ℤ) ∣ z₁.im * (x * z₂.re - y * z₁.re) := by
          have hEq : z₁.im * (x * z₂.re - y * z₁.re) =
              z₁.re * (x * z₂.im - y * z₁.im) - x * gCross z₁ z₂ := by linarith [hid_re x y]
          rw [hEq]; exact dvd_sub (dvd_mul_of_dvd_right hdim _) (hep1_of_px hx)
        exact hcop.dvd_of_dvd_mul_left hmul
    · simp only [hre, ↓reduceIte]
      have hcop := isCoprime_pow_of_not_dvd (r := e + 1) hp hre
      constructor
      · rintro ⟨hdre, hdim⟩
        refine ⟨hpx_of_ep1 ?_, hdre⟩
        have hEq : x * gCross z₁ z₂ =
            z₁.re * (x * z₂.im - y * z₁.im) - z₁.im * (x * z₂.re - y * z₁.re) := (hid_im x y).symm
        rw [hEq]; exact dvd_sub (dvd_mul_of_dvd_right hdim _) (dvd_mul_of_dvd_right hdre _)
      · rintro ⟨hx, hdre⟩
        refine ⟨hdre, ?_⟩
        have hmul : ((p ^ (e + 1) : ℕ) : ℤ) ∣ z₁.re * (x * z₂.im - y * z₁.im) := by
          have hEq : z₁.re * (x * z₂.im - y * z₁.im) =
              z₁.im * (x * z₂.re - y * z₁.re) + x * gCross z₁ z₂ := by linarith [hid_im x y]
          rw [hEq]; exact dvd_add (dvd_mul_of_dvd_right hdre _) (hep1_of_px hx)
        exact hcop.dvd_of_dvd_mul_left hmul

/-- For odd prime `p`, `r ≥ 1`, and `c₁, c₂` not divisible by `p`, the congruence
`μ² c₁ ≡ c₂ (mod p^r)` has at most `2` solutions `μ ∈ [0, p^r)`. -/
private lemma card_quad_roots_le_two {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {c₁ c₂ : ℤ} (hc1 : ¬ (p : ℤ) ∣ c₁) (hc2 : ¬ (p : ℤ) ∣ c₂) :
    ((Finset.range (p ^ r)).filter (fun μ : ℕ => ((p ^ r : ℕ) : ℤ) ∣ ((μ : ℤ) ^ 2 * c₁ - c₂))).card ≤ 2 := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hcop1 := isCoprime_pow_of_not_dvd (r := r) hp hc1
  obtain ⟨kp, inv1, hbez⟩ := hcop1
  -- `kp * p^r + inv1 * c₁ = 1`
  set c : ZMod (p ^ r) := ((c₂ * inv1 : ℤ) : ZMod (p ^ r))
  have hc_unit : ¬ p ∣ c.val := by
    rw [p_dvd_zmod_val_iff hr]
    intro h0
    have hdvd : p ∣ p ^ r := dvd_pow_self p (by omega : r ≠ 0)
    have hcast : ZMod.castHom hdvd (ZMod p) c = ((c₂ * inv1 : ℤ) : ZMod p) := by
      dsimp only [c]; rw [map_intCast]
    rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd h0 with h2 | hinv
    · exact hc2 h2
    · have hp_pr : (p : ℤ) ∣ ((p ^ r : ℕ) : ℤ) := by exact_mod_cast hdvd
      have h1 : (p : ℤ) ∣ 1 := by
        rw [← hbez]; exact dvd_add (dvd_mul_of_dvd_right hp_pr _) (dvd_mul_of_dvd_left hinv _)
      exact hpZ.not_dvd_one h1
  have hsq_le : sqCountMod (p ^ r) c ≤ 2 := by
    have hEq := sqCountMod_unit_eq_one_add_jacobi hp hodd hr hc_unit
    haveI : Fact p.Prime := ⟨hp⟩
    have hj : jacobiSym (c.val : ℤ) p ≤ 1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      unfold legendreSym
      rw [quadraticChar_apply]
      unfold quadraticCharFun
      split_ifs <;> omega
    omega
  refine le_trans ?_ hsq_le
  unfold sqCountMod
  refine Finset.card_le_card_of_injOn (fun μ : ℕ => (μ : ZMod (p ^ r))) ?_ ?_
  · intro μ hμ
    rcases Finset.mem_filter.mp hμ with ⟨_, hdvd⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hd2 : ((p ^ r : ℕ) : ℤ) ∣ ((μ : ℤ) ^ 2 - c₂ * inv1) := by
      have hcomb := dvd_add (dvd_mul_of_dvd_left hdvd inv1)
        (show ((p ^ r : ℕ) : ℤ) ∣ ((p ^ r : ℕ) : ℤ) * (kp * (μ : ℤ) ^ 2) from dvd_mul_right _ _)
      convert hcomb using 1
      linear_combination -(μ : ℤ) ^ 2 * hbez
    have hz : (((μ : ℤ) ^ 2 - c₂ * inv1 : ℤ) : ZMod (p ^ r)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd2
    have hz' : ((μ : ZMod (p ^ r)) ^ 2 - c) = 0 := by
      dsimp only [c]
      rwa [Int.cast_sub, Int.cast_pow, Int.cast_natCast] at hz
    rw [sub_eq_zero, sq] at hz'
    exact hz'
  · intro μ₁ hμ₁ μ₂ hμ₂ heq
    dsimp only at heq
    have hlt1 : μ₁ < p ^ r := Finset.mem_range.mp (Finset.mem_filter.mp hμ₁).1
    have hlt2 : μ₂ < p ^ r := Finset.mem_range.mp (Finset.mem_filter.mp hμ₂).1
    have h1 : (μ₁ : ZMod (p ^ r)).val = μ₁ := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
    have h2 : (μ₂ : ZMod (p ^ r)).val = μ₂ := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]
    rw [← h1, ← h2, heq]

/-! ### Section 2: Core Quadratic Congruence Sheared Decomposition `quadCongList` -/

/-- Sheared sublattice decomposition of `p^e ∣ (b₁^2 c₂ - b₂^2 c₁)` (optionally restricted to `p ∤ b₁`
when `onlyJ0 = true`). -/
private noncomputable def quadCongList (p e : ℕ) (c₁ c₂ : ℤ) (onlyJ0 : Bool) : List SignedShearedLat :=
  if hp0 : 1 ≤ p then
    let js : List ℕ := if onlyJ0 then [0] else (Finset.range ((e + 1) / 2)).toList
    let mainList : List SignedShearedLat := js.flatMap fun j =>
      let r := e - 2 * j
      let roots := ((Finset.range (p ^ r)).filter (fun μ : ℕ =>
        ((p ^ r : ℕ) : ℤ) ∣ ((μ : ℤ) ^ 2 * c₁ - c₂))).toList
      roots.flatMap fun (μ : ℕ) =>
        [ { sgn := 1, u₀ := 0, v₀ := 0, a₁₁ := p ^ j, μ := (μ : ℤ), q := p ^ (e - 2 * j),
            E := 1, g := p ^ j,
            ha₁₁ := Nat.one_le_pow _ p hp0, hq := Nat.one_le_pow _ p hp0,
            hE := le_rfl, hg := Nat.one_le_pow _ p hp0 },
          { sgn := -1, u₀ := 0, v₀ := 0, a₁₁ := p ^ (j + 1), μ := (μ : ℤ), q := p ^ (e - 2 * j - 1),
            E := p, g := p ^ j,
            ha₁₁ := Nat.one_le_pow _ p hp0, hq := Nat.one_le_pow _ p hp0,
            hE := hp0, hg := Nat.one_le_pow _ p hp0 } ]
    let termList : List SignedShearedLat :=
      if onlyJ0 then []
      else
        [ { sgn := 1, u₀ := 0, v₀ := 0, a₁₁ := p ^ ((e + 1) / 2), μ := 0, q := 1,
            E := if Even e then 1 else p, g := p ^ (e / 2),
            ha₁₁ := Nat.one_le_pow _ p hp0, hq := le_rfl,
            hE := by split_ifs <;> omega, hg := Nat.one_le_pow _ p hp0 } ]
    mainList ++ termList
  else []

/-- Exact specification of `quadCongList p e c₁ c₂ onlyJ0` for odd prime `p`, `e ≥ 1`, `p ∤ c₁`, `p ∤ c₂`. -/
private lemma quadCongList_spec {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e)
    {c₁ c₂ : ℤ} (hc1 : ¬ (p : ℤ) ∣ c₁) (hc2 : ¬ (p : ℤ) ∣ c₂) (onlyJ0 : Bool) :
    let L := quadCongList p e c₁ c₂ onlyJ0
    L.length ≤ 4 * ((e + 1) / 2) + 1 ∧
    (∀ b₁ b₂ : ℤ,
      (L.map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum =
      if (((p ^ e : ℕ) : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) ∧ (onlyJ0 = false ∨ ¬ (p : ℤ) ∣ b₁))
      then (1 : ℝ) else 0) ∧
    (∀ Λ ∈ L,
      (Λ.sgn = 1 ∨ Λ.sgn = -1) ∧
      Λ.u₀ = 0 ∧ Λ.v₀ = 0 ∧
      Λ.a₂₂ ∣ p ^ e ∧
      (Λ.E = 1 ∨ Λ.E = p) ∧
      Λ.E * Λ.g ^ 2 ∣ p ^ e ∧
      Λ.g * Λ.a₂₂ = p ^ e ∧
      Λ.E * p ^ e = Λ.det ∧
      (Λ.E = p → ∀ n : ℤ × ℤ,
        (p : ℤ) ∣ (Λ.pt n).1 ∧ (p : ℤ) ∣ (Λ.pt n).2 ∧
        ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((Λ.pt n).1 ^ 2 * c₂ - (Λ.pt n).2 ^ 2 * c₁)) ∧
      (∀ m₁ m₂ : ℤ,
        ((p ^ e : ℕ) : ℤ) ∣ ((Λ.E * Λ.g ^ 2 : ℕ) : ℤ) *
          (((Λ.q : ℤ) * m₁ - Λ.μ * m₂) ^ 2 * c₁ - m₂ ^ 2 * c₂))) := by
  have hp0 : 1 ≤ p := hp.one_le
  have hp_pos : 0 < p := hp.pos
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  set js : List ℕ := if onlyJ0 then [0] else (Finset.range ((e + 1) / 2)).toList
  let mkRoots (j : ℕ) : Finset ℕ :=
    (Finset.range (p ^ (e - 2 * j))).filter (fun μ : ℕ =>
      ((p ^ (e - 2 * j) : ℕ) : ℤ) ∣ ((μ : ℤ) ^ 2 * c₁ - c₂))
  let lat1 (j μ : ℕ) : SignedShearedLat :=
    { sgn := 1, u₀ := 0, v₀ := 0, a₁₁ := p ^ j, μ := (μ : ℤ), q := p ^ (e - 2 * j),
      E := 1, g := p ^ j,
      ha₁₁ := Nat.one_le_pow _ p hp0, hq := Nat.one_le_pow _ p hp0,
      hE := le_rfl, hg := Nat.one_le_pow _ p hp0 }
  let lat2 (j μ : ℕ) : SignedShearedLat :=
    { sgn := -1, u₀ := 0, v₀ := 0, a₁₁ := p ^ (j + 1), μ := (μ : ℤ), q := p ^ (e - 2 * j - 1),
      E := p, g := p ^ j,
      ha₁₁ := Nat.one_le_pow _ p hp0, hq := Nat.one_le_pow _ p hp0,
      hE := hp0, hg := Nat.one_le_pow _ p hp0 }
  let latT : SignedShearedLat :=
    { sgn := 1, u₀ := 0, v₀ := 0, a₁₁ := p ^ ((e + 1) / 2), μ := 0, q := 1,
      E := if Even e then 1 else p, g := p ^ (e / 2),
      ha₁₁ := Nat.one_le_pow _ p hp0, hq := le_rfl,
      hE := by split_ifs <;> omega, hg := Nat.one_le_pow _ p hp0 }
  let mainList : List SignedShearedLat :=
    js.flatMap fun j => (mkRoots j).toList.flatMap fun μ => [lat1 j μ, lat2 j μ]
  let termList : List SignedShearedLat := if onlyJ0 then [] else [latT]
  have hL_eq : quadCongList p e c₁ c₂ onlyJ0 = mainList ++ termList := by
    unfold quadCongList; rw [dif_pos hp0]
  have hjs_lt : ∀ j ∈ js, 2 * j < e := by
    intro j hj
    dsimp only [js] at hj
    cases onlyJ0
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_toList, Finset.mem_range] at hj
      omega
    · simp only [↓reduceIte, List.mem_singleton] at hj
      omega
  have hjs_len : js.length ≤ (e + 1) / 2 := by
    dsimp only [js]
    cases onlyJ0
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.length_toList, Finset.card_range, le_refl]
    · simp only [↓reduceIte, List.length_singleton]; omega
  have hroots_card : ∀ j ∈ js, (mkRoots j).card ≤ 2 := fun j hj => by
    have h2j := hjs_lt j hj
    exact card_quad_roots_le_two hp hodd (by omega : 1 ≤ e - 2 * j) hc1 hc2
  dsimp only
  rw [hL_eq]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Length bound
    rw [List.length_append]
    have hterm_le : termList.length ≤ 1 := by
      dsimp only [termList]; cases onlyJ0 <;> simp
    have hmain_le : mainList.length ≤ 4 * js.length := by
      dsimp only [mainList]
      rw [List.length_flatMap]
      have h1 : ∀ j ∈ js, ((mkRoots j).toList.flatMap (fun μ => [lat1 j μ, lat2 j μ])).length ≤ 4 := by
        intro j hj
        rw [List.length_flatMap]
        have hlen : ((mkRoots j).toList.map (fun μ => [lat1 j μ, lat2 j μ].length)).sum =
            2 * (mkRoots j).card := by
          simp only [List.length_cons, List.length_nil]
          rw [List.map_const', List.sum_replicate, smul_eq_mul, Finset.length_toList, mul_comm]
        rw [hlen]
        have := hroots_card j hj
        omega
      calc (js.map fun j => ((mkRoots j).toList.flatMap fun μ => [lat1 j μ, lat2 j μ]).length).sum
          ≤ (js.map fun _ => 4).sum := by
            have hle_list : ∀ (l : List ℕ) (f : ℕ → ℕ), (∀ x ∈ l, f x ≤ 4) →
                (l.map f).sum ≤ (l.map fun _ => 4).sum := by
              intro l f hf
              induction l with
              | nil => simp
              | cons a t ih =>
                simp only [List.map_cons, List.sum_cons]
                have ha := hf a (List.mem_cons_self ..)
                have ht := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
                omega
            exact hle_list js _ h1
        _ = 4 * js.length := by rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    omega
  · -- Part 2: Exact indicator sum
    intro b₁ b₂
    rw [List.map_append, List.sum_append]
    -- Compute contribution of each `j ∈ js`
    have hpair_sum : ∀ j ∈ js,
        (((mkRoots j).toList.flatMap fun μ => [lat1 j μ, lat2 j μ]).map
          (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum =
        if (((p ^ j : ℕ) : ℤ) ∣ b₁ ∧ ¬ ((p ^ (j + 1) : ℕ) : ℤ) ∣ b₁) then
          ∑ μ ∈ mkRoots j, if ((p ^ (e - j) : ℕ) : ℤ) ∣ (b₂ - (μ : ℤ) * b₁) then (1 : ℝ) else 0
        else 0 := by
      intro j hj
      have h2j := hjs_lt j hj
      have hsum_fm : ∀ (l : List ℕ) (f : ℕ → List ℝ), (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
        intro l f; induction l with
        | nil => simp
        | cons a t ih => simp [ih]
      rw [List.map_flatMap, hsum_fm]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      change ∑ μ ∈ mkRoots j, _ = _
      have ha22_1 : (lat1 j 0).a₂₂ = p ^ (e - j) := by
        unfold SignedShearedLat.a₂₂ lat1; dsimp only; rw [← pow_add]; congr 1; omega
      have ha22_2 : (lat2 j 0).a₂₂ = p ^ (e - j) := by
        unfold SignedShearedLat.a₂₂ lat2; dsimp only; rw [← pow_add]; congr 1; omega
      have hterm : ∀ μ ∈ mkRoots j,
          (([lat1 j μ, lat2 j μ].map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum) =
          if (((p ^ j : ℕ) : ℤ) ∣ b₁ ∧ ¬ ((p ^ (j + 1) : ℕ) : ℤ) ∣ b₁) then
            if ((p ^ (e - j) : ℕ) : ℤ) ∣ (b₂ - (μ : ℤ) * b₁) then (1 : ℝ) else 0
          else 0 := by
        intro μ _
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hmem1 : (lat1 j μ).mem b₁ b₂ ↔
            (((p ^ j : ℕ) : ℤ) ∣ b₁ ∧ ((p ^ (e - j) : ℕ) : ℤ) ∣ (b₂ - (μ : ℤ) * b₁)) := by
          unfold SignedShearedLat.mem SignedShearedLat.a₂₂ lat1; dsimp only
          rw [show p ^ j * p ^ (e - 2 * j) = p ^ (e - j) by rw [← pow_add]; congr 1; omega]
          simp only [sub_zero]
        have hmem2 : (lat2 j μ).mem b₁ b₂ ↔
            (((p ^ (j + 1) : ℕ) : ℤ) ∣ b₁ ∧ ((p ^ (e - j) : ℕ) : ℤ) ∣ (b₂ - (μ : ℤ) * b₁)) := by
          unfold SignedShearedLat.mem SignedShearedLat.a₂₂ lat2; dsimp only
          rw [show p ^ (j + 1) * p ^ (e - 2 * j - 1) = p ^ (e - j) by rw [← pow_add]; congr 1; omega]
          simp only [sub_zero]
        have hdvd_step : ((p ^ (j + 1) : ℕ) : ℤ) ∣ b₁ → ((p ^ j : ℕ) : ℤ) ∣ b₁ :=
          fun h => dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (Nat.le_succ j)) h
        change (1 : ℝ) * (if (lat1 j μ).mem b₁ b₂ then 1 else 0) +
               (-1 : ℝ) * (if (lat2 j μ).mem b₁ b₂ then 1 else 0) = _
        simp only [hmem1, hmem2]
        by_cases h1 : ((p ^ j : ℕ) : ℤ) ∣ b₁
        · by_cases h2 : ((p ^ (j + 1) : ℕ) : ℤ) ∣ b₁
          · by_cases h3 : ((p ^ (e - j) : ℕ) : ℤ) ∣ (b₂ - (μ : ℤ) * b₁)
            · rw [if_pos ⟨h1, h3⟩, if_pos ⟨h2, h3⟩, if_neg (fun h => h.2 h2)]; ring
            · rw [if_neg (fun h => h3 h.2), if_neg (fun h => h3 h.2), if_neg (fun h => h.2 h2)]; ring
          · by_cases h3 : ((p ^ (e - j) : ℕ) : ℤ) ∣ (b₂ - (μ : ℤ) * b₁)
            · rw [if_pos ⟨h1, h3⟩, if_neg (fun h => h2 h.1), if_pos ⟨h1, h2⟩, if_pos h3]; ring
            · rw [if_neg (fun h => h3 h.2), if_neg (fun h => h2 h.1), if_pos ⟨h1, h2⟩, if_neg h3]; ring
        · have h2 : ¬ ((p ^ (j + 1) : ℕ) : ℤ) ∣ b₁ := fun h => h1 (hdvd_step h)
          rw [if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1), if_neg (fun h => h1 h.1)]; ring
      rw [Finset.sum_congr rfl hterm]
      split_ifs with hcond
      · rfl
      · simp
    -- Evaluate the root sum for `j` with `p^j ∥ b₁` and `2*j < e`
    have hroot_sum_eval : ∀ j : ℕ, 2 * j < e →
        (((p ^ j : ℕ) : ℤ) ∣ b₁ ∧ ¬ ((p ^ (j + 1) : ℕ) : ℤ) ∣ b₁) →
        (∑ μ ∈ mkRoots j, if ((p ^ (e - j) : ℕ) : ℤ) ∣ (b₂ - (μ : ℤ) * b₁) then (1 : ℝ) else 0) =
        if ((p ^ e : ℕ) : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) then (1 : ℝ) else 0 := by
      intro j h2j ⟨hdj, hndj1⟩
      obtain ⟨u₁, hu1⟩ := hdj
      have hnu1 : ¬ (p : ℤ) ∣ u₁ := by
        intro ⟨t, ht⟩; apply hndj1; refine ⟨t, ?_⟩
        rw [hu1, ht, pow_succ]; push_cast; ring
      have hcop_u1 := isCoprime_pow_of_not_dvd (r := e - 2 * j) hp hnu1
      -- Any two roots matching `b₂ - μ b₁ ≡ 0 (mod p^(e-j))` must be equal
      have huniq : ∀ μ₁ ∈ mkRoots j, ∀ μ₂ ∈ mkRoots j,
          ((p ^ (e - j) : ℕ) : ℤ) ∣ (b₂ - (μ₁ : ℤ) * b₁) →
          ((p ^ (e - j) : ℕ) : ℤ) ∣ (b₂ - (μ₂ : ℤ) * b₁) → μ₁ = μ₂ := by
        intro μ₁ hμ₁ μ₂ hμ₂ h1 h2
        have hlt1 : μ₁ < p ^ (e - 2 * j) := Finset.mem_range.mp (Finset.mem_filter.mp hμ₁).1
        have hlt2 : μ₂ < p ^ (e - 2 * j) := Finset.mem_range.mp (Finset.mem_filter.mp hμ₂).1
        have hdiff : ((p ^ (e - j) : ℕ) : ℤ) ∣ (((μ₂ : ℤ) - (μ₁ : ℤ)) * b₁) := by
          have := dvd_sub h1 h2; convert this using 1; ring
        rw [hu1, show e - j = j + (e - 2 * j) by omega, pow_add] at hdiff
        push_cast at hdiff
        have hdiff' : ((p ^ (e - 2 * j) : ℕ) : ℤ) ∣ (((μ₂ : ℤ) - (μ₁ : ℤ)) * u₁) := by
          have hmul : ((p ^ j : ℕ) : ℤ) * ((p ^ (e - 2 * j) : ℕ) : ℤ) ∣
              ((p ^ j : ℕ) : ℤ) * (((μ₂ : ℤ) - (μ₁ : ℤ)) * u₁) := by
            have hL : ((p ^ j : ℕ) : ℤ) * ((p ^ (e - 2 * j) : ℕ) : ℤ) = ((p : ℤ) ^ j * (p : ℤ) ^ (e - 2 * j)) := by
              push_cast; rfl
            have hR : ((p ^ j : ℕ) : ℤ) * (((μ₂ : ℤ) - (μ₁ : ℤ)) * u₁) =
                ((μ₂ : ℤ) - (μ₁ : ℤ)) * (((p ^ j : ℕ) : ℤ) * u₁) := by ring
            rw [hL, hR]; exact hdiff
          have hpj_ne : ((p ^ j : ℕ) : ℤ) ≠ 0 := by positivity
          exact (mul_dvd_mul_iff_left hpj_ne).mp hmul
        have hdiff'' : ((p ^ (e - 2 * j) : ℕ) : ℤ) ∣ ((μ₂ : ℤ) - (μ₁ : ℤ)) :=
          hcop_u1.dvd_of_dvd_mul_right hdiff'
        obtain ⟨q, hq⟩ := hdiff''
        have h1Z : (μ₁ : ℤ) < ((p ^ (e - 2 * j) : ℕ) : ℤ) := by exact_mod_cast hlt1
        have h2Z : (μ₂ : ℤ) < ((p ^ (e - 2 * j) : ℕ) : ℤ) := by exact_mod_cast hlt2
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq; omega
      by_cases hcong : ((p ^ e : ℕ) : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁)
      · rw [if_pos hcong]
        -- Show `p^j ∣ b₂`
        have hdj2 : ((p ^ j : ℕ) : ℤ) ∣ b₂ := by
          by_cases hj0 : j = 0
          · subst hj0; simp
          · have h2j_dvd_e : ((p ^ (2 * j) : ℕ) : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) :=
              dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : 2 * j ≤ e)) hcong
            have h2j_b1 : ((p ^ (2 * j) : ℕ) : ℤ) ∣ b₁ ^ 2 := by
              rw [hu1, mul_pow]; refine ⟨u₁ ^ 2, ?_⟩
              rw [show 2 * j = j * 2 by ring, pow_mul]; push_cast; ring
            have h2j_b2c1 : ((p ^ (2 * j) : ℕ) : ℤ) ∣ b₂ ^ 2 * c₁ := by
              have := dvd_sub (dvd_mul_of_dvd_left h2j_b1 c₂) h2j_dvd_e
              convert this using 1; ring
            have h2j_b2 : ((p ^ (2 * j) : ℕ) : ℤ) ∣ b₂ ^ 2 :=
              (isCoprime_pow_of_not_dvd (r := 2 * j) hp hc1).dvd_of_dvd_mul_right h2j_b2c1
            have hN : p ^ (2 * j) ∣ b₂.natAbs ^ 2 := by
              rw [← Int.natAbs_pow]; exact Int.ofNat_dvd_left.mp h2j_b2
            have hN2 : (p ^ j) ^ 2 ∣ b₂.natAbs ^ 2 := by
              rwa [← pow_mul, mul_comm]
            exact Int.ofNat_dvd_left.mpr ((Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hN2)
        obtain ⟨u₂, hu2⟩ := hdj2
        have ⟨kp, invu, hbez⟩ := hcop_u1
        set μ0 : ℕ := ((u₂ * invu) % ((p ^ (e - 2 * j) : ℕ) : ℤ)).toNat
        have hμ0_nn : 0 ≤ (u₂ * invu) % ((p ^ (e - 2 * j) : ℕ) : ℤ) := Int.emod_nonneg _ (by positivity)
        have hμ0_lt : μ0 < p ^ (e - 2 * j) := by
          have hlt := Int.emod_lt_of_pos (u₂ * invu) (by positivity : (0 : ℤ) < ((p ^ (e - 2 * j) : ℕ) : ℤ))
          have hc : (μ0 : ℤ) = (u₂ * invu) % ((p ^ (e - 2 * j) : ℕ) : ℤ) := Int.toNat_of_nonneg hμ0_nn
          have hltZ : (μ0 : ℤ) < ((p ^ (e - 2 * j) : ℕ) : ℤ) := by linarith
          exact_mod_cast hltZ
        have hμ0_rel : ((p ^ (e - 2 * j) : ℕ) : ℤ) ∣ (u₂ - (μ0 : ℤ) * u₁) := by
          have h1 : ((p ^ (e - 2 * j) : ℕ) : ℤ) ∣ ((μ0 : ℤ) - u₂ * invu) := by
            have hc : (μ0 : ℤ) = (u₂ * invu) % ((p ^ (e - 2 * j) : ℕ) : ℤ) := Int.toNat_of_nonneg hμ0_nn
            rw [hc]; exact ⟨-((u₂ * invu) / ((p ^ (e - 2 * j) : ℕ) : ℤ)), by
              have := Int.emod_add_mul_ediv (u₂ * invu) ((p ^ (e - 2 * j) : ℕ) : ℤ); linarith⟩
          have hcomb := dvd_sub
            (show ((p ^ (e - 2 * j) : ℕ) : ℤ) ∣ ((p ^ (e - 2 * j) : ℕ) : ℤ) * (kp * u₂) from dvd_mul_right _ _)
            (dvd_mul_of_dvd_left h1 u₁)
          convert hcomb using 1; linear_combination -u₂ * hbez
        have hμ0_b : ((p ^ (e - j) : ℕ) : ℤ) ∣ (b₂ - (μ0 : ℤ) * b₁) := by
          have hmul := mul_dvd_mul (dvd_refl ((p ^ j : ℕ) : ℤ)) hμ0_rel
          have hL : ((p ^ j : ℕ) : ℤ) * ((p ^ (e - 2 * j) : ℕ) : ℤ) = ((p ^ (e - j) : ℕ) : ℤ) := by
            rw [← Nat.cast_mul, ← pow_add, show j + (e - 2 * j) = e - j by omega]
          have hR : ((p ^ j : ℕ) : ℤ) * (u₂ - (μ0 : ℤ) * u₁) = b₂ - (μ0 : ℤ) * b₁ := by
            rw [hu1, hu2]; ring
          rwa [hL, hR] at hmul
        have hμ0_mem : μ0 ∈ mkRoots j := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hμ0_lt, ?_⟩
          have hcong_u : ((p ^ (e - 2 * j) : ℕ) : ℤ) ∣ (u₁ ^ 2 * c₂ - u₂ ^ 2 * c₁) := by
            have hmul : ((p ^ (2 * j) : ℕ) : ℤ) * ((p ^ (e - 2 * j) : ℕ) : ℤ) ∣
                ((p ^ (2 * j) : ℕ) : ℤ) * (u₁ ^ 2 * c₂ - u₂ ^ 2 * c₁) := by
              have hL : ((p ^ (2 * j) : ℕ) : ℤ) * ((p ^ (e - 2 * j) : ℕ) : ℤ) = ((p ^ e : ℕ) : ℤ) := by
                rw [← Nat.cast_mul, ← pow_add, show 2 * j + (e - 2 * j) = e by omega]
              have hR : ((p ^ (2 * j) : ℕ) : ℤ) * (u₁ ^ 2 * c₂ - u₂ ^ 2 * c₁) = b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁ := by
                rw [hu1, hu2, show 2 * j = j * 2 by ring, pow_mul]; push_cast; ring
              rwa [hL, hR]
            exact (mul_dvd_mul_iff_left (by positivity : ((p ^ (2 * j) : ℕ) : ℤ) ≠ 0)).mp hmul
          have hsq_diff : ((p ^ (e - 2 * j) : ℕ) : ℤ) ∣ (u₂ ^ 2 - ((μ0 : ℤ) * u₁) ^ 2) := by
            have h1 := dvd_mul_of_dvd_left hμ0_rel (u₂ + (μ0 : ℤ) * u₁)
            have hR : (u₂ - (μ0 : ℤ) * u₁) * (u₂ + (μ0 : ℤ) * u₁) = u₂ ^ 2 - ((μ0 : ℤ) * u₁) ^ 2 := by ring
            rwa [hR] at h1
          have hu1_sq : ((p ^ (e - 2 * j) : ℕ) : ℤ) ∣ (u₁ ^ 2 * ((μ0 : ℤ) ^ 2 * c₁ - c₂)) := by
            have hcomb := dvd_sub (dvd_mul_of_dvd_left hsq_diff c₁) (dvd_neg.mpr hcong_u)
            have hR : (u₂ ^ 2 - ((μ0 : ℤ) * u₁) ^ 2) * c₁ - -(u₁ ^ 2 * c₂ - u₂ ^ 2 * c₁) =
                -(u₁ ^ 2 * ((μ0 : ℤ) ^ 2 * c₁ - c₂)) := by ring
            rw [hR] at hcomb
            exact dvd_neg.mp hcomb
          have hcop_sq : IsCoprime ((p ^ (e - 2 * j) : ℕ) : ℤ) (u₁ ^ 2) := hcop_u1.pow_right
          exact hcop_sq.dvd_of_dvd_mul_left hu1_sq
        rw [Finset.sum_eq_single μ0]
        · rw [if_pos hμ0_b]
        · intro μ hμ hne; rw [if_neg (fun h => hne (huniq μ hμ μ0 hμ0_mem h hμ0_b))]
        · intro h; exact absurd hμ0_mem h
      · rw [if_neg hcong]
        refine Finset.sum_eq_zero fun μ hμ => ?_
        rw [if_neg]; intro hdiv
        apply hcong
        have hroot := (Finset.mem_filter.mp hμ).2
        obtain ⟨t, ht⟩ := hdiv
        have hb2_eq : b₂ = (μ : ℤ) * b₁ + ((p ^ (e - j) : ℕ) : ℤ) * t := by linarith
        have hEq : b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁ =
            -(b₁ ^ 2 * ((μ : ℤ) ^ 2 * c₁ - c₂)) -
            2 * (μ : ℤ) * b₁ * ((p ^ (e - j) : ℕ) : ℤ) * t * c₁ -
            ((p ^ (e - j) : ℕ) : ℤ) ^ 2 * t ^ 2 * c₁ := by rw [hb2_eq]; ring
        rw [hEq]
        have hd1 : ((p ^ e : ℕ) : ℤ) ∣ (b₁ ^ 2 * ((μ : ℤ) ^ 2 * c₁ - c₂)) := by
          have hb1_2j : ((p ^ (2 * j) : ℕ) : ℤ) ∣ b₁ ^ 2 := by
            rw [hu1, mul_pow]; refine ⟨u₁ ^ 2, ?_⟩
            rw [show 2 * j = j * 2 by ring, pow_mul]; push_cast; ring
          have hmul := mul_dvd_mul hb1_2j hroot
          convert hmul using 1; rw [← Nat.cast_mul, ← pow_add, show 2 * j + (e - 2 * j) = e by omega]
        have hd2 : ((p ^ e : ℕ) : ℤ) ∣ (2 * (μ : ℤ) * b₁ * ((p ^ (e - j) : ℕ) : ℤ) * t * c₁) := by
          rw [hu1]
          refine ⟨2 * (μ : ℤ) * u₁ * t * c₁, ?_⟩
          have hpow : ((p ^ j : ℕ) : ℤ) * ((p ^ (e - j) : ℕ) : ℤ) = ((p ^ e : ℕ) : ℤ) := by
            rw [← Nat.cast_mul, ← pow_add, show j + (e - j) = e by omega]
          calc 2 * (μ : ℤ) * (((p ^ j : ℕ) : ℤ) * u₁) * ((p ^ (e - j) : ℕ) : ℤ) * t * c₁
              = (((p ^ j : ℕ) : ℤ) * ((p ^ (e - j) : ℕ) : ℤ)) * (2 * (μ : ℤ) * u₁ * t * c₁) := by ring
            _ = ((p ^ e : ℕ) : ℤ) * (2 * (μ : ℤ) * u₁ * t * c₁) := by rw [hpow]
        have hd3 : ((p ^ e : ℕ) : ℤ) ∣ (((p ^ (e - j) : ℕ) : ℤ) ^ 2 * t ^ 2 * c₁) := by
          have h2ej : e ≤ 2 * (e - j) := by omega
          have hpow : ((p ^ e : ℕ) : ℤ) ∣ ((p ^ (e - j) : ℕ) : ℤ) ^ 2 := by
            have : p ^ e ∣ (p ^ (e - j)) ^ 2 := by rw [← pow_mul, mul_comm]; exact Nat.pow_dvd_pow p h2ej
            exact_mod_cast this
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow _) _
        exact dvd_sub (dvd_sub (dvd_neg.mpr hd1) hd2) hd3
    -- Now combine `mainList` and `termList`!
    have hmain_eq : (mainList.map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum =
        (js.map fun j =>
          if (((p ^ j : ℕ) : ℤ) ∣ b₁ ∧ ¬ ((p ^ (j + 1) : ℕ) : ℤ) ∣ b₁) then
            if ((p ^ e : ℕ) : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) then (1 : ℝ) else 0
          else 0).sum := by
      dsimp only [mainList]
      have hsum_fm : ∀ (l : List ℕ) (f : ℕ → List ℝ), (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
        intro l f; induction l with
        | nil => simp
        | cons a t ih => simp [ih]
      rw [List.map_flatMap, hsum_fm]
      congr 1
      refine List.map_congr_left fun j hj => ?_
      rw [hpair_sum j hj]
      by_cases hcond : ((p ^ j : ℕ) : ℤ) ∣ b₁ ∧ ¬ ((p ^ (j + 1) : ℕ) : ℤ) ∣ b₁
      · rw [if_pos hcond, if_pos hcond]; exact hroot_sum_eval j (hjs_lt j hj) hcond
      · rw [if_neg hcond, if_neg hcond]
    rw [hmain_eq]
    have hterm_eq : (termList.map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum =
        if (onlyJ0 = false ∧ ((p ^ ((e + 1) / 2) : ℕ) : ℤ) ∣ b₁ ∧ ((p ^ ((e + 1) / 2) : ℕ) : ℤ) ∣ b₂)
        then (1 : ℝ) else 0 := by
      dsimp only [termList]
      cases onlyJ0
      · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, true_and]
        have hmemT : latT.mem b₁ b₂ ↔
            (((p ^ ((e + 1) / 2) : ℕ) : ℤ) ∣ b₁ ∧ ((p ^ ((e + 1) / 2) : ℕ) : ℤ) ∣ b₂) := by
          unfold SignedShearedLat.mem SignedShearedLat.a₂₂ latT; dsimp only
          simp only [mul_one, sub_zero, zero_mul]
        change (1 : ℝ) * (if latT.mem b₁ b₂ then 1 else 0) = _
        rw [one_mul]; simp only [hmemT]
      · simp
    rw [hterm_eq]
    -- Case split on `onlyJ0`
    cases onlyJ0
    · -- `onlyJ0 = false`: `js = (Finset.range ((e + 1) / 2)).toList`
      have hjs_sum : (js.map fun j =>
          if (((p ^ j : ℕ) : ℤ) ∣ b₁ ∧ ¬ ((p ^ (j + 1) : ℕ) : ℤ) ∣ b₁) then
            if ((p ^ e : ℕ) : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) then (1 : ℝ) else 0
          else 0).sum =
        ∑ j ∈ Finset.range ((e + 1) / 2),
          if (((p ^ j : ℕ) : ℤ) ∣ b₁ ∧ ¬ ((p ^ (j + 1) : ℕ) : ℤ) ∣ b₁) then
            if ((p ^ e : ℕ) : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) then (1 : ℝ) else 0
          else 0 := by
        dsimp only [js]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hjs_sum]
      simp only [true_and, true_or, and_true]
      by_cases hhi : ((p ^ ((e + 1) / 2) : ℕ) : ℤ) ∣ b₁
      · -- Every `j < (e+1)/2` has `j + 1 ≤ (e+1)/2`, so `p^(j+1) ∣ b₁`, hence `mainList` sum = 0!
        have hzero : (∑ j ∈ Finset.range ((e + 1) / 2),
            if (((p ^ j : ℕ) : ℤ) ∣ b₁ ∧ ¬ ((p ^ (j + 1) : ℕ) : ℤ) ∣ b₁) then
              if ((p ^ e : ℕ) : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) then (1 : ℝ) else 0
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj_lt : j < (e + 1) / 2 := Finset.mem_range.mp hj
          have hd : ((p ^ (j + 1) : ℕ) : ℤ) ∣ b₁ :=
            dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : j + 1 ≤ (e + 1) / 2)) hhi
          rw [if_neg (fun h => h.2 hd)]
        rw [hzero, zero_add]
        -- Show `(p^((e+1)/2) ∣ b₂) ↔ (p^e ∣ b₁^2 c₂ - b₂^2 c₁)` when `p^((e+1)/2) ∣ b₁`!
        have h2ce : e ≤ 2 * ((e + 1) / 2) := by omega
        have hb1_e : ((p ^ e : ℕ) : ℤ) ∣ b₁ ^ 2 := by
          obtain ⟨t, ht⟩ := hhi
          have hpow : ((p ^ e : ℕ) : ℤ) ∣ ((p ^ ((e + 1) / 2) : ℕ) : ℤ) ^ 2 := by
            have : p ^ e ∣ (p ^ ((e + 1) / 2)) ^ 2 := by
              rw [← pow_mul, mul_comm]; exact Nat.pow_dvd_pow p h2ce
            exact_mod_cast this
          rw [ht, mul_pow]; exact dvd_mul_of_dvd_left hpow _
        have hiff_b2 : ((p ^ ((e + 1) / 2) : ℕ) : ℤ) ∣ b₂ ↔ ((p ^ e : ℕ) : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) := by
          constructor
          · intro hb2
            have hb2_e : ((p ^ e : ℕ) : ℤ) ∣ b₂ ^ 2 := by
              obtain ⟨t, ht⟩ := hb2
              have hpow : ((p ^ e : ℕ) : ℤ) ∣ ((p ^ ((e + 1) / 2) : ℕ) : ℤ) ^ 2 := by
                have : p ^ e ∣ (p ^ ((e + 1) / 2)) ^ 2 := by
                  rw [← pow_mul, mul_comm]; exact Nat.pow_dvd_pow p h2ce
                exact_mod_cast this
              rw [ht, mul_pow]; exact dvd_mul_of_dvd_left hpow _
            exact dvd_sub (dvd_mul_of_dvd_left hb1_e _) (dvd_mul_of_dvd_left hb2_e _)
          · intro hcong
            have hb2c : ((p ^ e : ℕ) : ℤ) ∣ b₂ ^ 2 * c₁ := by
              have := dvd_sub (dvd_mul_of_dvd_left hb1_e c₂) hcong
              convert this using 1; ring
            have hb2_sq : ((p ^ e : ℕ) : ℤ) ∣ b₂ ^ 2 :=
              (isCoprime_pow_of_not_dvd (r := e) hp hc1).dvd_of_dvd_mul_right hb2c
            by_cases hb2_0 : b₂ = 0
            · subst hb2_0; exact dvd_zero _
            · have hb2N : b₂.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb2_0
              haveI : Fact p.Prime := ⟨hp⟩
              have hdN : p ^ e ∣ b₂.natAbs ^ 2 := by
                rw [← Int.natAbs_pow]; exact Int.ofNat_dvd_left.mp hb2_sq
              have hv : e ≤ (b₂.natAbs ^ 2).factorization p :=
                (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hb2N)).mp hdN
              rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hv
              have hv2 : (e + 1) / 2 ≤ b₂.natAbs.factorization p := by omega
              exact Int.ofNat_dvd_left.mpr ((hp.pow_dvd_iff_le_factorization hb2N).mpr hv2)
        simp only [hhi, true_and, hiff_b2]
      · -- `¬ p^((e+1)/2) ∣ b₁`: so `b₁ ≠ 0` and `j₀ := padicValNat p b₁.natAbs < (e+1)/2`!
        have hT0 : (if (((p ^ ((e + 1) / 2) : ℕ) : ℤ) ∣ b₁ ∧ ((p ^ ((e + 1) / 2) : ℕ) : ℤ) ∣ b₂)
            then (1 : ℝ) else 0) = 0 := if_neg (fun h => hhi h.1)
        rw [hT0, add_zero]
        have hb1_ne : b₁ ≠ 0 := by intro h0; subst h0; exact hhi (dvd_zero _)
        have hb1N : b₁.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb1_ne
        set j₀ := padicValNat p b₁.natAbs
        have ⟨hd_j0N, hnd_j0N⟩ := pow_padicValNat_dvd_and_not_dvd hp hb1N
        have hd_j0 : ((p ^ j₀ : ℕ) : ℤ) ∣ b₁ := Int.ofNat_dvd_left.mpr hd_j0N
        have hnd_j0 : ¬ ((p ^ (j₀ + 1) : ℕ) : ℤ) ∣ b₁ := fun h => hnd_j0N (Int.ofNat_dvd_left.mp h)
        have hj0_lt : j₀ < (e + 1) / 2 := by
          by_contra hge
          apply hhi
          exact dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : (e + 1) / 2 ≤ j₀)) hd_j0
        rw [Finset.sum_eq_single j₀]
        · rw [if_pos ⟨hd_j0, hnd_j0⟩]
        · intro j _ hne
          rw [if_neg]; rintro ⟨hdj, hndj1⟩
          by_cases hlt : j < j₀
          · exact hndj1 (dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : j + 1 ≤ j₀)) hd_j0)
          · have hgt : j₀ + 1 ≤ j := by omega
            exact hnd_j0 (dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p hgt) hdj)
        · intro h; exact absurd (Finset.mem_range.mpr hj0_lt) h
    · -- `onlyJ0 = true`: `js = [0]`, `termList = []`
      dsimp only [js]
      simp only [↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        pow_zero, Nat.cast_one, one_dvd, true_and, pow_one, Bool.true_eq_false, false_or, false_and]
      by_cases hnp : ¬ (p : ℤ) ∣ b₁
      · by_cases hcong : ((p ^ e : ℕ) : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) <;> simp [hnp, hcong]
      · simp [hnp]
  · -- Part 3: Per-lattice invariants
    intro Λ hΛ
    rcases List.mem_append.mp hΛ with hmain | hterm
    · dsimp only [mainList] at hmain
      rcases List.mem_flatMap.mp hmain with ⟨j, hj, h2⟩
      rcases List.mem_flatMap.mp h2 with ⟨μ, hμ, h3⟩
      have h2j := hjs_lt j hj
      have hroot : ((p ^ (e - 2 * j) : ℕ) : ℤ) ∣ ((μ : ℤ) ^ 2 * c₁ - c₂) :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp hμ)).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl
      · -- `lat1 j μ`: `sgn = 1, a₁₁ = p^j, q = p^(e-2j), E = 1, g = p^j`
        have ha22 : (lat1 j μ).a₂₂ = p ^ (e - j) := by
          unfold SignedShearedLat.a₂₂ lat1; dsimp only; rw [← pow_add]; congr 1; omega
        refine ⟨Or.inl rfl, rfl, rfl, ?_, Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ha22]; exact Nat.pow_dvd_pow p (by omega)
        · dsimp only [lat1]; rw [one_mul, ← pow_mul, mul_comm]; exact Nat.pow_dvd_pow p (by omega)
        · rw [ha22]; dsimp only [lat1]; rw [← pow_add]; congr 1; omega
        · unfold SignedShearedLat.det; rw [ha22]; dsimp only [lat1]; rw [one_mul, ← pow_add]; congr 1; omega
        · intro h1p; exfalso; exact hp.ne_one h1p.symm
        · intro m₁ m₂
          dsimp only [lat1]
          set h₁ : ℤ := ((p ^ (e - 2 * j) : ℕ) : ℤ) * m₁ - (μ : ℤ) * m₂
          have hsq : ((p ^ (e - 2 * j) : ℕ) : ℤ) ∣ (h₁ ^ 2 - (μ : ℤ) ^ 2 * m₂ ^ 2) := by
            dsimp only [h₁]
            refine ⟨((p ^ (e - 2 * j) : ℕ) : ℤ) * m₁ ^ 2 - 2 * m₁ * (μ : ℤ) * m₂, ?_⟩; ring
          have hdq : ((p ^ (e - 2 * j) : ℕ) : ℤ) ∣ (h₁ ^ 2 * c₁ - m₂ ^ 2 * c₂) := by
            have hcomb := dvd_add (dvd_mul_of_dvd_left hsq c₁) (dvd_mul_of_dvd_right hroot (m₂ ^ 2))
            convert hcomb using 1; ring
          have hmul := mul_dvd_mul (dvd_refl ((1 * (p ^ j) ^ 2 : ℕ) : ℤ)) hdq
          have hL : ((1 * (p ^ j) ^ 2 : ℕ) : ℤ) * ((p ^ (e - 2 * j) : ℕ) : ℤ) = ((p ^ e : ℕ) : ℤ) := by
            rw [← Nat.cast_mul, one_mul, ← pow_mul, mul_comm j 2, ← pow_add, show 2 * j + (e - 2 * j) = e by omega]
          rwa [hL] at hmul
      · -- `lat2 j μ`: `sgn = -1, a₁₁ = p^(j+1), q = p^(e-2j-1), E = p, g = p^j`
        have ha22 : (lat2 j μ).a₂₂ = p ^ (e - j) := by
          unfold SignedShearedLat.a₂₂ lat2; dsimp only; rw [← pow_add]; congr 1; omega
        refine ⟨Or.inr rfl, rfl, rfl, ?_, Or.inr rfl, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ha22]; exact Nat.pow_dvd_pow p (by omega)
        · dsimp only [lat2]
          rw [← pow_mul, mul_comm j 2, ← pow_succ']
          exact Nat.pow_dvd_pow p (by omega)
        · rw [ha22]; dsimp only [lat2]; rw [← pow_add]; congr 1; omega
        · unfold SignedShearedLat.det; rw [ha22]; dsimp only [lat2]
          rw [← pow_add, ← pow_succ']; congr 1; omega
        · intro _ n
          unfold SignedShearedLat.pt SignedShearedLat.a₂₁ SignedShearedLat.a₂₂ lat2; dsimp only
          rw [show p ^ (j + 1) * p ^ (e - 2 * j - 1) = p ^ (e - j) by rw [← pow_add]; congr 1; omega]
          simp only [zero_add]
          set b₁ : ℤ := ((p ^ (j + 1) : ℕ) : ℤ) * n.1
          set b₂ : ℤ := ((p ^ (j + 1) : ℕ) : ℤ) * (μ : ℤ) * n.1 + ((p ^ (e - j) : ℕ) : ℤ) * n.2
          have hp_b1 : (p : ℤ) ∣ b₁ :=
            dvd_mul_of_dvd_left (by exact_mod_cast dvd_pow_self p (by omega : j + 1 ≠ 0)) _
          have hp_b2 : (p : ℤ) ∣ b₂ :=
            dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (by exact_mod_cast dvd_pow_self p (by omega : j + 1 ≠ 0)) _) _)
              (dvd_mul_of_dvd_left (by exact_mod_cast dvd_pow_self p (by omega : e - j ≠ 0)) _)
          refine ⟨hp_b1, hp_b2, ?_⟩
          have hb2_eq : b₂ = (μ : ℤ) * b₁ + ((p ^ (e - j) : ℕ) : ℤ) * n.2 := by dsimp only [b₁, b₂]; ring
          have hEq : b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁ =
              -(b₁ ^ 2 * ((μ : ℤ) ^ 2 * c₁ - c₂)) -
              2 * (μ : ℤ) * b₁ * ((p ^ (e - j) : ℕ) : ℤ) * n.2 * c₁ -
              ((p ^ (e - j) : ℕ) : ℤ) ^ 2 * n.2 ^ 2 * c₁ := by rw [hb2_eq]; ring
          rw [hEq]
          have hd1 : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (b₁ ^ 2 * ((μ : ℤ) ^ 2 * c₁ - c₂)) := by
            have hb1_sq : ((p ^ (2 * j + 2) : ℕ) : ℤ) ∣ b₁ ^ 2 := by
              dsimp only [b₁]; rw [mul_pow]; refine ⟨n.1 ^ 2, ?_⟩
              rw [show 2 * j + 2 = (j + 1) * 2 by ring, pow_mul]; push_cast; ring
            have hmul := mul_dvd_mul hb1_sq hroot
            have hpow : p ^ (e + 1) ∣ p ^ (2 * j + 2) * p ^ (e - 2 * j) := by
              rw [← pow_add]; exact Nat.pow_dvd_pow p (by omega)
            exact dvd_trans (by exact_mod_cast hpow) hmul
          have hd2 : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (2 * (μ : ℤ) * b₁ * ((p ^ (e - j) : ℕ) : ℤ) * n.2 * c₁) := by
            dsimp only [b₁]
            refine ⟨2 * (μ : ℤ) * n.1 * n.2 * c₁, ?_⟩
            have hpow : ((p ^ (j + 1) : ℕ) : ℤ) * ((p ^ (e - j) : ℕ) : ℤ) = ((p ^ (e + 1) : ℕ) : ℤ) := by
              rw [← Nat.cast_mul, ← pow_add, show j + 1 + (e - j) = e + 1 by omega]
            calc 2 * (μ : ℤ) * (((p ^ (j + 1) : ℕ) : ℤ) * n.1) * ((p ^ (e - j) : ℕ) : ℤ) * n.2 * c₁
                = (((p ^ (j + 1) : ℕ) : ℤ) * ((p ^ (e - j) : ℕ) : ℤ)) * (2 * (μ : ℤ) * n.1 * n.2 * c₁) := by ring
              _ = ((p ^ (e + 1) : ℕ) : ℤ) * (2 * (μ : ℤ) * n.1 * n.2 * c₁) := by rw [hpow]
          have hd3 : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (((p ^ (e - j) : ℕ) : ℤ) ^ 2 * n.2 ^ 2 * c₁) := by
            have hpow : p ^ (e + 1) ∣ (p ^ (e - j)) ^ 2 := by
              rw [← pow_mul, mul_comm]; exact Nat.pow_dvd_pow p (by omega)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by exact_mod_cast hpow) _) _
          exact dvd_sub (dvd_sub (dvd_neg.mpr hd1) hd2) hd3
        · intro m₁ m₂
          dsimp only [lat2]
          set h₁ : ℤ := ((p ^ (e - 2 * j - 1) : ℕ) : ℤ) * m₁ - (μ : ℤ) * m₂
          have hroot' : ((p ^ (e - 2 * j - 1) : ℕ) : ℤ) ∣ ((μ : ℤ) ^ 2 * c₁ - c₂) :=
            dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : e - 2 * j - 1 ≤ e - 2 * j)) hroot
          have hsq : ((p ^ (e - 2 * j - 1) : ℕ) : ℤ) ∣ (h₁ ^ 2 - (μ : ℤ) ^ 2 * m₂ ^ 2) := by
            dsimp only [h₁]
            refine ⟨((p ^ (e - 2 * j - 1) : ℕ) : ℤ) * m₁ ^ 2 - 2 * m₁ * (μ : ℤ) * m₂, ?_⟩; ring
          have hdq : ((p ^ (e - 2 * j - 1) : ℕ) : ℤ) ∣ (h₁ ^ 2 * c₁ - m₂ ^ 2 * c₂) := by
            have hcomb := dvd_add (dvd_mul_of_dvd_left hsq c₁) (dvd_mul_of_dvd_right hroot' (m₂ ^ 2))
            convert hcomb using 1; ring
          have hmul := mul_dvd_mul (dvd_refl ((p * (p ^ j) ^ 2 : ℕ) : ℤ)) hdq
          convert hmul using 1
          rw [← pow_mul, mul_comm j 2, ← pow_succ', ← Nat.cast_mul, ← pow_add,
              show 2 * j + 1 + (e - 2 * j - 1) = e by omega]
    · -- Terminal lattice `latT`
      dsimp only [termList] at hterm
      cases onlyJ0
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hterm
        subst hterm
        have ha22 : latT.a₂₂ = p ^ ((e + 1) / 2) := by
          unfold SignedShearedLat.a₂₂ latT; dsimp only; exact mul_one _
        have hEg2 : latT.E * latT.g ^ 2 = p ^ e := by
          dsimp only [latT]
          by_cases hev : Even e
          · rw [if_pos hev, one_mul, ← pow_mul, mul_comm]
            rcases hev with ⟨t, rfl⟩; congr 1; omega
          · rw [if_neg hev, ← pow_mul, mul_comm (e / 2) 2, ← pow_succ']
            have hodd_e : Odd e := Nat.not_even_iff_odd.mp hev
            rcases hodd_e with ⟨t, rfl⟩; congr 1; omega
        refine ⟨Or.inl rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ha22]; exact Nat.pow_dvd_pow p (by omega)
        · dsimp only [latT]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        · rw [hEg2]
        · rw [ha22]; dsimp only [latT]; rw [← pow_add]; congr 1; omega
        · unfold SignedShearedLat.det; rw [ha22]; dsimp only [latT]
          by_cases hev : Even e
          · rw [if_pos hev, one_mul, ← pow_add]
            rcases hev with ⟨t, rfl⟩; congr 1; omega
          · rw [if_neg hev, ← pow_add, ← pow_succ']
            have hodd_e : Odd e := Nat.not_even_iff_odd.mp hev
            rcases hodd_e with ⟨t, rfl⟩; congr 1; omega
        · intro hEp n
          have hodd_e : ¬ Even e := by
            intro hev; dsimp only [latT] at hEp; rw [if_pos hev] at hEp; exact hp.ne_one hEp.symm
          have h2ce : e + 1 ≤ 2 * ((e + 1) / 2) := by
            rcases Nat.not_even_iff_odd.mp hodd_e with ⟨t, rfl⟩; omega
          unfold SignedShearedLat.pt SignedShearedLat.a₂₁ SignedShearedLat.a₂₂ latT; dsimp only
          simp only [mul_one, mul_zero, zero_mul, zero_add]
          have hp_div : (p : ℤ) ∣ ((p ^ ((e + 1) / 2) : ℕ) : ℤ) := by
            exact_mod_cast dvd_pow_self p (by omega : (e + 1) / 2 ≠ 0)
          have hep1_sq : ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((p ^ ((e + 1) / 2) : ℕ) : ℤ) ^ 2 := by
            have : p ^ (e + 1) ∣ (p ^ ((e + 1) / 2)) ^ 2 := by
              rw [← pow_mul, mul_comm]; exact Nat.pow_dvd_pow p h2ce
            exact_mod_cast this
          refine ⟨dvd_mul_of_dvd_left hp_div _, dvd_mul_of_dvd_left hp_div _, ?_⟩
          rw [mul_pow, mul_pow]
          exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hep1_sq _) _)
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hep1_sq _) _)
        · intro m₁ m₂
          rw [hEg2]; exact dvd_mul_right _ _
      · simp at hterm

/-! ### Section 3: Universal Odd-Prime Sheared Sublattice List `latListOddP` -/

/-- Exact odd-prime sheared sublattice decomposition for `validBOddP P₀ S z₁ z₂ p`. -/
noncomputable def latListOddP (P₀ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) (p : ℕ) :
    List SignedShearedLat :=
  if hp0 : 1 ≤ p then
    let e := padicValNat p (gCross z₁ z₂).natAbs
    let bad : Bool := decide ((p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm))
    if e = 0 then
      if p ∈ S then
        if bad then []
        else
          [ { sgn := 1, u₀ := 0, v₀ := 0, a₁₁ := p, μ := 0, q := 1, E := 1, g := 1,
              ha₁₁ := hp0, hq := le_rfl, hE := le_rfl, hg := le_rfl } ]
      else
        ((Finset.range p ×ˢ Finset.range p).filter (fun bb : ℕ × ℕ =>
          validBOddP P₀ S z₁ z₂ p (bb.1 : ℤ) (bb.2 : ℤ))).toList.map fun bb =>
          { sgn := 1, u₀ := (bb.1 : ℤ), v₀ := (bb.2 : ℤ), a₁₁ := p, μ := 0, q := 1, E := 1, g := 1,
            ha₁₁ := hp0, hq := le_rfl, hE := le_rfl, hg := le_rfl }
    else
      let c₁ : ℤ := if (p : ℤ) ∣ z₁.re then z₁.im else z₁.re
      let c₂ : ℤ := if (p : ℤ) ∣ z₁.re then z₂.im else z₂.re
      if p ∈ S then
        if bad then []
        else if e = 1 then
          [ { sgn := 1, u₀ := 0, v₀ := 0, a₁₁ := p, μ := 0, q := 1, E := 1, g := 1,
              ha₁₁ := hp0, hq := le_rfl, hE := le_rfl, hg := le_rfl } ]
        else
          (quadCongList p (e - 1) c₁ c₂ false).map fun Λ =>
            { sgn := Λ.sgn, u₀ := 0, v₀ := 0, a₁₁ := p * Λ.a₁₁, μ := Λ.μ, q := Λ.q,
              E := 1, g := if Λ.E = 1 then Λ.g else p * Λ.g,
              ha₁₁ := Nat.mul_pos hp0 Λ.ha₁₁, hq := Λ.hq, hE := le_rfl,
              hg := by split_ifs; exact Λ.hg; exact Nat.mul_pos hp0 Λ.hg }
      else
        quadCongList p e c₁ c₂ bad
  else []

/-- Master odd-prime sheared sublattice decomposition theorem for any odd prime `p ∈ relPrimesS2`. -/
theorem latListOddP_spec {P₀ : ℕ} {S : Finset ℕ} {z₁ z₂ : GaussianInt} {p : ℕ}
    (hp : p.Prime) (hodd : Odd p)
    (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂) (hΔ : gCross z₁ z₂ ≠ 0)
    (hp_rel : p ∈ relPrimesS2 P₀ S z₁ z₂) :
    let e := padicValNat p (gCross z₁ z₂).natAbs
    let isBadP : Prop := p ∈ S ∨ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm * z₂.norm)
    let L := latListOddP P₀ S z₁ z₂ p
    L.length ≤ (if isBadP then p ^ 2 else 1) * (e + 1) ^ 3 ∧
    (∀ b₁ b₂ : ℤ,
      (L.map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum =
      if validBOddP P₀ S z₁ z₂ p b₁ b₂ then (1 : ℝ) else 0) ∧
    (L.map (fun Λ => (Λ.sgn : ℝ) / (Λ.det : ℝ))).sum =
      localS2Factor P₀ S z₁ z₂ p / ((p : ℝ) ^ e) ∧
    (∀ Λ ∈ L,
      (Λ.sgn = 1 ∨ Λ.sgn = -1) ∧
      Λ.a₂₂ ∣ p ^ (e + 1) ∧
      (Λ.E = 1 ∨ Λ.E = p) ∧
      Λ.E * Λ.g ^ 2 ∣ p ^ e ∧
      Λ.g * Λ.a₂₂ ≤ (if isBadP then p else 1) * p ^ e ∧
      p ^ e ≤ Λ.g * Λ.a₂₂ ∧
      Λ.E * p ^ e ≤ Λ.det ∧
      (Λ.E = p → p ∉ S ∧ ∀ n : ℤ × ℤ,
        (p : ℤ) ∣ (Λ.pt n).1 ∧ (p : ℤ) ∣ (Λ.pt n).2 ∧
        ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((Λ.pt n).1 ^ 2 * z₂.re - (Λ.pt n).2 ^ 2 * z₁.re) ∧
        ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((Λ.pt n).1 ^ 2 * z₂.im - (Λ.pt n).2 ^ 2 * z₁.im)) ∧
      (∀ m₁ m₂ : ℤ,
        ((p ^ e : ℕ) : ℤ) ∣ (((if p ∈ S then p else 1) * Λ.E * Λ.g ^ 2 : ℕ) : ℤ) *
          (((Λ.q : ℤ) * m₁ - Λ.μ * m₂) ^ 2 * z₁.re - m₂ ^ 2 * z₂.re) ∧
        ((p ^ e : ℕ) : ℤ) ∣ (((if p ∈ S then p else 1) * Λ.E * Λ.g ^ 2 : ℕ) : ℤ) *
          (((Λ.q : ℤ) * m₁ - Λ.μ * m₂) ^ 2 * z₁.im - m₂ ^ 2 * z₂.im))) := by
  have hp0 : 1 ≤ p := hp.one_le
  have hp_pos : 0 < p := hp.pos
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  set e := padicValNat p (gCross z₁ z₂).natAbs
  set isBadP : Prop := p ∈ S ∨ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm * z₂.norm)
  set L := latListOddP P₀ S z₁ z₂ p
  have hΔN : (gCross z₁ z₂).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  obtain ⟨hpe_dvdN, hpep1_ndvdN⟩ := pow_padicValNat_dvd_and_not_dvd hp hΔN
  have hpe_dvd : ((p ^ e : ℕ) : ℤ) ∣ gCross z₁ z₂ := Int.ofNat_dvd_left.mpr hpe_dvdN
  have hpep1_ndvd : ¬ ((p ^ (e + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂ :=
    fun h => hpep1_ndvdN (Int.ofNat_dvd_left.mp h)
  -- Helper: density automatically follows from indicator identity + `a₂₂ ∣ p^(e+1)`!
  have hdensity_of :
      (∀ b₁ b₂ : ℤ,
        (L.map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum =
        if validBOddP P₀ S z₁ z₂ p b₁ b₂ then (1 : ℝ) else 0) →
      (∀ Λ ∈ L, Λ.a₂₂ ∣ p ^ (e + 1)) →
      (L.map (fun Λ => (Λ.sgn : ℝ) / (Λ.det : ℝ))).sum =
        localS2Factor P₀ S z₁ z₂ p / ((p : ℝ) ^ e) := by
    intro hind ha22_div
    have hsum := SignedShearedLat.sum_density_eq_card_div_sq
      (M := p ^ (e + 1)) (Nat.one_le_pow _ p hp0) (validBOddP P₀ S z₁ z₂ p) L ha22_div
      (fun b₁ b₂ => (hind b₁ b₂).symm)
    rw [hsum]
    unfold localS2Factor
    rw [dif_pos hp_pos]
    dsimp only
    have hfilt : (Finset.range (p ^ (e + 1)) ×ˢ Finset.range (p ^ (e + 1))).filter
        (fun bb : ℕ × ℕ => validBOddP P₀ S z₁ z₂ p (bb.1 : ℤ) (bb.2 : ℤ)) =
      (Finset.range (p ^ (e + 1)) ×ˢ Finset.range (p ^ (e + 1))).filter (fun bb =>
        (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ p ∣ bb.1) ∧
        (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ p ∣ bb.2) ∧
        ((p ^ (e + if p ∈ S then 1 else 0) : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
        ((p ^ (e + if p ∈ S then 1 else 0) : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im)) := by
      ext ⟨b₁, b₂⟩
      simp only [Finset.mem_filter, validBOddP, Int.ofNat_dvd]
      rfl
    rw [hfilt]
    have hp_ne : (p : ℝ) ≠ 0 := by positivity
    push_cast
    rw [div_div, ← pow_add, ← pow_mul]
    congr 2; omega
  -- Helper: `4 * ((e + 1) / 2) + 1 ≤ (e + 1) ^ 3` for `e ≥ 1`
  have hlen_cube : ∀ n : ℕ, 1 ≤ n → 4 * ((n + 1) / 2) + 1 ≤ (n + 1) ^ 3 := by
    intro n hn
    have h0 : 2 ≤ n + 1 := by omega
    have h1 : 4 * ((n + 1) / 2) + 1 ≤ 2 * (n + 1) + 1 := by omega
    have hsq : 4 ≤ (n + 1) ^ 2 := by nlinarith
    have h2 : 2 * (n + 1) + 1 ≤ (n + 1) ^ 3 := by nlinarith
    omega
  -- Now prove length, indicator, and invariants, then derive density automatically via `hdensity_of`!
  suffices hmain :
      L.length ≤ (if isBadP then p ^ 2 else 1) * (e + 1) ^ 3 ∧
      (∀ b₁ b₂ : ℤ,
        (L.map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum =
        if validBOddP P₀ S z₁ z₂ p b₁ b₂ then (1 : ℝ) else 0) ∧
      (∀ Λ ∈ L,
        (Λ.sgn = 1 ∨ Λ.sgn = -1) ∧
        Λ.a₂₂ ∣ p ^ (e + 1) ∧
        (Λ.E = 1 ∨ Λ.E = p) ∧
        Λ.E * Λ.g ^ 2 ∣ p ^ e ∧
        Λ.g * Λ.a₂₂ ≤ (if isBadP then p else 1) * p ^ e ∧
        p ^ e ≤ Λ.g * Λ.a₂₂ ∧
        Λ.E * p ^ e ≤ Λ.det ∧
        (Λ.E = p → p ∉ S ∧ ∀ n : ℤ × ℤ,
          (p : ℤ) ∣ (Λ.pt n).1 ∧ (p : ℤ) ∣ (Λ.pt n).2 ∧
          ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((Λ.pt n).1 ^ 2 * z₂.re - (Λ.pt n).2 ^ 2 * z₁.re) ∧
          ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((Λ.pt n).1 ^ 2 * z₂.im - (Λ.pt n).2 ^ 2 * z₁.im)) ∧
        (∀ m₁ m₂ : ℤ,
          ((p ^ e : ℕ) : ℤ) ∣ (((if p ∈ S then p else 1) * Λ.E * Λ.g ^ 2 : ℕ) : ℤ) *
            (((Λ.q : ℤ) * m₁ - Λ.μ * m₂) ^ 2 * z₁.re - m₂ ^ 2 * z₂.re) ∧
          ((p ^ e : ℕ) : ℤ) ∣ (((if p ∈ S then p else 1) * Λ.E * Λ.g ^ 2 : ℕ) : ℤ) *
            (((Λ.q : ℤ) * m₁ - Λ.μ * m₂) ^ 2 * z₁.im - m₂ ^ 2 * z₂.im))) by
    exact ⟨hmain.1, hmain.2.1, hdensity_of hmain.2.1 (fun Λ hΛ => (hmain.2.2 Λ hΛ).2.1), hmain.2.2⟩
  -- Case split on `e = 0` vs `e ≥ 1`
  by_cases he0 : e = 0
  · -- Case 1: `e = 0`, so `p ∤ gCross z₁ z₂`. Since `p ∈ relPrimesS2`, `isBadP` MUST hold!
    have hp_ndvd_Δ : ¬ (p : ℤ) ∣ gCross z₁ z₂ := by
      intro hd; apply hpep1_ndvd; rwa [he0, zero_add, pow_one]
    have hisBad : isBadP := by
      unfold relPrimesS2 at hp_rel
      simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primeFactors] at hp_rel
      rcases hp_rel with (hpS | ⟨⟨_, hdivN, _⟩, _, hpP0⟩) | ⟨⟨_, hdivΔ, _⟩, _⟩
      · exact Or.inl hpS
      · refine Or.inr ⟨hpP0, ?_⟩
        have hd : (p : ℤ) ∣ ((z₁.norm.natAbs * z₂.norm.natAbs : ℕ) : ℤ) := by exact_mod_cast hdivN
        rw [Nat.cast_mul] at hd
        have hd' : (p : ℤ) ∣ (z₁.norm * z₂.norm).natAbs := by
          rwa [Int.natAbs_mul, Nat.cast_mul]
        exact Int.ofNat_dvd_left.mpr (Int.ofNat_dvd.mp hd')
      · exfalso; exact hp_ndvd_Δ (Int.ofNat_dvd_left.mpr hdivΔ)
    by_cases hpS : p ∈ S
    · -- Subcase 1a: `e = 0`, `p ∈ S` (`req = p`)
      have hbad_iff : ((p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm)) ↔
          decide ((p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm)) = true := by
        simp
      -- `p ∣ (b₁^2 z₂ - b₂^2 z₁)` ↔ `p ∣ b₁ ∧ p ∣ b₂` (since `p ∤ Δ`)
      have hcong_iff : ∀ b₁ b₂ : ℤ,
          ((p : ℤ) ∣ (b₁ ^ 2 * z₂.re - b₂ ^ 2 * z₁.re) ∧ (p : ℤ) ∣ (b₁ ^ 2 * z₂.im - b₂ ^ 2 * z₁.im)) ↔
          ((p : ℤ) ∣ b₁ ∧ (p : ℤ) ∣ b₂) := by
        intro b₁ b₂
        constructor
        · rintro ⟨hr, hi⟩
          have h1 : (p : ℤ) ∣ (b₁ ^ 2 * gCross z₁ z₂) := by
            have hEq : b₁ ^ 2 * gCross z₁ z₂ =
                z₁.re * (b₁ ^ 2 * z₂.im - b₂ ^ 2 * z₁.im) - z₁.im * (b₁ ^ 2 * z₂.re - b₂ ^ 2 * z₁.re) := by
              unfold gCross; ring
            rw [hEq]; exact dvd_sub (dvd_mul_of_dvd_right hi _) (dvd_mul_of_dvd_right hr _)
          have h2 : (p : ℤ) ∣ (b₂ ^ 2 * gCross z₁ z₂) := by
            have hEq : b₂ ^ 2 * gCross z₁ z₂ =
                z₂.re * (b₁ ^ 2 * z₂.im - b₂ ^ 2 * z₁.im) - z₂.im * (b₁ ^ 2 * z₂.re - b₂ ^ 2 * z₁.re) := by
              unfold gCross; ring
            rw [hEq]; exact dvd_sub (dvd_mul_of_dvd_right hi _) (dvd_mul_of_dvd_right hr _)
          have hb1sq : (p : ℤ) ∣ b₁ ^ 2 := (hpZ.dvd_or_dvd h1).resolve_right hp_ndvd_Δ
          have hb2sq : (p : ℤ) ∣ b₂ ^ 2 := (hpZ.dvd_or_dvd h2).resolve_right hp_ndvd_Δ
          exact ⟨hpZ.dvd_of_dvd_pow hb1sq, hpZ.dvd_of_dvd_pow hb2sq⟩
        · rintro ⟨h1, h2⟩
          exact ⟨dvd_sub (dvd_mul_of_dvd_left (dvd_pow h1 (by norm_num)) _)
                         (dvd_mul_of_dvd_left (dvd_pow h2 (by norm_num)) _),
                 dvd_sub (dvd_mul_of_dvd_left (dvd_pow h1 (by norm_num)) _)
                         (dvd_mul_of_dvd_left (dvd_pow h2 (by norm_num)) _)⟩
      by_cases hbad : (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm)
      · have hL_nil : L = [] := by
          dsimp only [L]; unfold latListOddP
          rw [dif_pos hp0, if_pos he0, if_pos hpS]; simp [hbad]
        rw [hL_nil]
        refine ⟨by simp, fun b₁ b₂ => ?_, fun _ h => by simp at h⟩
        simp only [List.map_nil, List.sum_nil]
        symm; rw [if_neg]; intro hv
        unfold validBOddP at hv; dsimp only at hv
        change (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ (p : ℤ) ∣ b₁) ∧
          (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ (p : ℤ) ∣ b₂) ∧
          ((p ^ (e + if p ∈ S then 1 else 0) : ℕ) : ℤ) ∣ _ ∧
          ((p ^ (e + if p ∈ S then 1 else 0) : ℕ) : ℤ) ∣ _ at hv
        rw [he0, if_pos hpS, zero_add, pow_one] at hv
        obtain ⟨hb1, hb2⟩ := (hcong_iff b₁ b₂).mp ⟨hv.2.2.1, hv.2.2.2⟩
        rcases hbad with h1 | h2
        · rcases hv.1 with h' | h'; exact h' h1; exact h' hb1
        · rcases hv.2.1 with h' | h'; exact h' h2; exact h' hb2
      · push_neg at hbad
        set Λ0 : SignedShearedLat :=
          { sgn := 1, u₀ := 0, v₀ := 0, a₁₁ := p, μ := 0, q := 1, E := 1, g := 1,
            ha₁₁ := hp0, hq := le_rfl, hE := le_rfl, hg := le_rfl }
        have hL_sing : L = [Λ0] := by
          dsimp only [L]; unfold latListOddP
          rw [dif_pos hp0, if_pos he0, if_pos hpS]
          have hdec : decide ((p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm)) = false := by
            simp only [decide_eq_false_iff_not, not_or]; exact ⟨fun h => hbad.1 h.1 h.2, fun h => hbad.2 h.1 h.2⟩
          simp [hdec, Λ0]
        rw [hL_sing]
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.length_singleton, if_pos hisBad, he0, zero_add, one_pow, mul_one]
          nlinarith
        · intro b₁ b₂
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hmem : Λ0.mem b₁ b₂ ↔ validBOddP P₀ S z₁ z₂ p b₁ b₂ := by
            unfold SignedShearedLat.mem SignedShearedLat.a₂₂ Λ0 validBOddP; dsimp only
            change _ ↔ (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ (p : ℤ) ∣ b₁) ∧
              (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ (p : ℤ) ∣ b₂) ∧
              ((p ^ (e + if p ∈ S then 1 else 0) : ℕ) : ℤ) ∣ _ ∧
              ((p ^ (e + if p ∈ S then 1 else 0) : ℕ) : ℤ) ∣ _
            rw [he0, if_pos hpS, zero_add, pow_one]
            simp only [mul_one, sub_zero, zero_mul]
            rw [← hcong_iff b₁ b₂]
            have hnb1 : ¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) := fun h => hbad.1 h.1 h.2
            have hnb2 : ¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) := fun h => hbad.2 h.1 h.2
            simp only [hnb1, hnb2, not_false_eq_true, true_or, true_and]
          change (1 : ℝ) * (if Λ0.mem b₁ b₂ then 1 else 0) = _
          rw [one_mul]; simp only [hmem]
        · intro Λ hΛ; simp only [List.mem_singleton] at hΛ; subst hΛ
          refine ⟨Or.inl rfl, ?_, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · unfold SignedShearedLat.a₂₂ Λ0; dsimp only; rw [he0, zero_add, pow_one, mul_one]
          · dsimp only [Λ0]; rw [he0]; simp
          · unfold SignedShearedLat.a₂₂ Λ0; dsimp only; rw [if_pos hisBad, he0]; simp
          · unfold SignedShearedLat.a₂₂ Λ0; dsimp only; rw [he0]; simp; exact hp0
          · unfold SignedShearedLat.det SignedShearedLat.a₂₂ Λ0; dsimp only; rw [he0]; simp; nlinarith
          · intro h1p; exfalso; exact hp.ne_one h1p.symm
          · intro m₁ m₂; rw [he0, pow_zero, Nat.cast_one]; exact ⟨one_dvd _, one_dvd _⟩
    · -- Subcase 1b: `e = 0`, `p ∉ S` (`req = 1`)
      set B0 := (Finset.range p ×ˢ Finset.range p).filter (fun bb : ℕ × ℕ =>
        validBOddP P₀ S z₁ z₂ p (bb.1 : ℤ) (bb.2 : ℤ))
      have hL_eq : L = B0.toList.map (fun bb : ℕ × ℕ =>
          SignedShearedLat.mk 1 (bb.1 : ℤ) (bb.2 : ℤ) p 0 1 1 1 hp0 le_rfl le_rfl le_rfl) := by
        dsimp only [L]; unfold latListOddP
        rw [dif_pos hp0, if_pos he0, if_neg hpS]
      rw [hL_eq]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.length_map, Finset.length_toList, if_pos hisBad, he0, zero_add, one_pow, mul_one]
        calc B0.card ≤ (Finset.range p ×ˢ Finset.range p).card := Finset.card_filter_le _ _
          _ = p ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]
      · intro b₁ b₂
        rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        change ∑ bb ∈ B0, _ = _
        have hper : ∀ x₁ x₂ y₁ y₂ : ℤ, (p : ℤ) ∣ (x₁ - y₁) → (p : ℤ) ∣ (x₂ - y₂) →
            (validBOddP P₀ S z₁ z₂ p x₁ x₂ ↔ validBOddP P₀ S z₁ z₂ p y₁ y₂) := by
          intro x₁ x₂ y₁ y₂ h1 h2
          unfold validBOddP; dsimp only
          change ((¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ (p : ℤ) ∣ x₁) ∧
            (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ (p : ℤ) ∣ x₂) ∧
            ((p ^ (e + if p ∈ S then 1 else 0) : ℕ) : ℤ) ∣ _ ∧
            ((p ^ (e + if p ∈ S then 1 else 0) : ℕ) : ℤ) ∣ _) ↔
            ((¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ (p : ℤ) ∣ y₁) ∧
            (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ (p : ℤ) ∣ y₂) ∧
            ((p ^ (e + if p ∈ S then 1 else 0) : ℕ) : ℤ) ∣ _ ∧
            ((p ^ (e + if p ∈ S then 1 else 0) : ℕ) : ℤ) ∣ _)
          rw [he0, if_neg hpS, add_zero, pow_zero, Nat.cast_one]
          have hd1 : (p : ℤ) ∣ x₁ ↔ (p : ℤ) ∣ y₁ := by
            constructor
            · intro hx; have := dvd_sub hx h1; convert this using 1; ring
            · intro hy; have := dvd_add hy h1; convert this using 1; ring
          have hd2 : (p : ℤ) ∣ x₂ ↔ (p : ℤ) ∣ y₂ := by
            constructor
            · intro hx; have := dvd_sub hx h2; convert this using 1; ring
            · intro hy; have := dvd_add hy h2; convert this using 1; ring
          simp only [hd1, hd2, one_dvd, and_true]
        set r₁ : ℕ := (b₁ % (p : ℤ)).toNat
        set r₂ : ℕ := (b₂ % (p : ℤ)).toNat
        have hr1_nn : 0 ≤ b₁ % (p : ℤ) := Int.emod_nonneg _ (by positivity)
        have hr2_nn : 0 ≤ b₂ % (p : ℤ) := Int.emod_nonneg _ (by positivity)
        have hr1_lt : r₁ < p := by
          have hlt := Int.emod_lt_of_pos b₁ (by positivity : (0 : ℤ) < (p : ℤ))
          have hc : (r₁ : ℤ) = b₁ % (p : ℤ) := Int.toNat_of_nonneg hr1_nn
          have : (r₁ : ℤ) < (p : ℤ) := by linarith
          exact_mod_cast this
        have hr2_lt : r₂ < p := by
          have hlt := Int.emod_lt_of_pos b₂ (by positivity : (0 : ℤ) < (p : ℤ))
          have hc : (r₂ : ℤ) = b₂ % (p : ℤ) := Int.toNat_of_nonneg hr2_nn
          have : (r₂ : ℤ) < (p : ℤ) := by linarith
          exact_mod_cast this
        have hd1 : (p : ℤ) ∣ (b₁ - (r₁ : ℤ)) := by
          have hc : (r₁ : ℤ) = b₁ % (p : ℤ) := Int.toNat_of_nonneg hr1_nn
          rw [hc]; exact ⟨b₁ / (p : ℤ), by have := Int.emod_add_mul_ediv b₁ (p : ℤ); linarith⟩
        have hd2 : (p : ℤ) ∣ (b₂ - (r₂ : ℤ)) := by
          have hc : (r₂ : ℤ) = b₂ % (p : ℤ) := Int.toNat_of_nonneg hr2_nn
          rw [hc]; exact ⟨b₂ / (p : ℤ), by have := Int.emod_add_mul_ediv b₂ (p : ℤ); linarith⟩
        have hmem_iff : ∀ bb ∈ B0,
            (SignedShearedLat.mk 1 (bb.1 : ℤ) (bb.2 : ℤ) p 0 1 1 1 hp0 le_rfl le_rfl le_rfl).mem b₁ b₂ ↔
            bb = (r₁, r₂) := by
          intro bb hbb
          have hlt := Finset.mem_product.mp (Finset.mem_filter.mp hbb).1
          have hb1_lt : bb.1 < p := Finset.mem_range.mp hlt.1
          have hb2_lt : bb.2 < p := Finset.mem_range.mp hlt.2
          unfold SignedShearedLat.mem SignedShearedLat.a₂₂; dsimp only
          simp only [mul_one, zero_mul, sub_zero]
          constructor
          · rintro ⟨h1, h2⟩
            have hd1' : (p : ℤ) ∣ ((r₁ : ℤ) - (bb.1 : ℤ)) := by
              have := dvd_sub h1 hd1; convert this using 1; ring
            have hd2' : (p : ℤ) ∣ ((r₂ : ℤ) - (bb.2 : ℤ)) := by
              have := dvd_sub h2 hd2; convert this using 1; ring
            obtain ⟨q1, hq1⟩ := hd1'; obtain ⟨q2, hq2⟩ := hd2'
            have hq10 : q1 = 0 := by nlinarith
            have hq20 : q2 = 0 := by nlinarith
            rw [hq10, mul_zero] at hq1; rw [hq20, mul_zero] at hq2
            exact Prod.ext (by omega) (by omega)
          · rintro rfl; exact ⟨hd1, hd2⟩
        rw [hper b₁ b₂ (r₁ : ℤ) (r₂ : ℤ) hd1 hd2]
        by_cases hval : validBOddP P₀ S z₁ z₂ p (r₁ : ℤ) (r₂ : ℤ)
        · have hmem : (r₁, r₂) ∈ B0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr1_lt, Finset.mem_range.mpr hr2_lt⟩, hval⟩
          rw [if_pos hval, Finset.sum_eq_single (r₁, r₂)]
          · simp only [Function.comp, Int.cast_one, one_mul]
            rw [if_pos ((hmem_iff (r₁, r₂) hmem).mpr rfl)]
          · intro bb hbb hne
            simp only [Function.comp, Int.cast_one, one_mul]
            rw [if_neg (fun h => hne ((hmem_iff bb hbb).mp h))]
          · intro h; exact absurd hmem h
        · rw [if_neg hval]
          refine Finset.sum_eq_zero fun bb hbb => ?_
          simp only [Function.comp, Int.cast_one, one_mul]
          rw [if_neg]; intro h
          have heq := (hmem_iff bb hbb).mp h
          rw [heq] at hbb
          exact hval (Finset.mem_filter.mp hbb).2
      · intro Λ hΛ
        rcases List.mem_map.mp hΛ with ⟨bb, _, rfl⟩
        refine ⟨Or.inl rfl, ?_, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold SignedShearedLat.a₂₂; dsimp only; rw [he0, zero_add, pow_one, mul_one]
        · rw [he0]; simp
        · unfold SignedShearedLat.a₂₂; dsimp only; rw [if_pos hisBad, he0]; simp
        · unfold SignedShearedLat.a₂₂; dsimp only; rw [he0]; simp; exact hp0
        · unfold SignedShearedLat.det SignedShearedLat.a₂₂; dsimp only; rw [he0]; simp; nlinarith
        · intro h1p; exfalso; exact hp.ne_one h1p.symm
        · intro m₁ m₂; rw [he0, pow_zero, Nat.cast_one]; exact ⟨one_dvd _, one_dvd _⟩
  · -- Case 2: `1 ≤ e`, so `p ∣ gCross z₁ z₂`!
    have he1 : 1 ≤ e := Nat.pos_of_ne_zero he0
    set c₁ : ℤ := if (p : ℤ) ∣ z₁.re then z₁.im else z₁.re
    set c₂ : ℤ := if (p : ℤ) ∣ z₁.re then z₂.im else z₂.re
    obtain ⟨hc1, hc2, hred21, hred12, hred_ep1⟩ := good_coord_props hp hz₁ hz₂ hpe_dvd he1
    have hpb_iff : ∀ b₁ b₂ : ℤ, (p : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) → ((p : ℤ) ∣ b₁ ↔ (p : ℤ) ∣ b₂) := by
      intro b₁ b₂ hd
      constructor
      · intro h1
        have h2c : (p : ℤ) ∣ b₂ ^ 2 * c₁ := by
          have hd1 := dvd_sub (dvd_mul_of_dvd_left (dvd_pow (n := 2) h1 (by norm_num)) c₂) hd
          have hEq : b₁ ^ 2 * c₂ - (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) = b₂ ^ 2 * c₁ := by ring
          rwa [hEq] at hd1
        exact hpZ.dvd_of_dvd_pow ((hpZ.dvd_or_dvd h2c).resolve_right hc1)
      · intro h2
        have h1c : (p : ℤ) ∣ b₁ ^ 2 * c₂ := by
          have hd1 := dvd_add hd (dvd_mul_of_dvd_left (dvd_pow (n := 2) h2 (by norm_num)) c₁)
          have hEq : (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) + b₂ ^ 2 * c₁ = b₁ ^ 2 * c₂ := by ring
          rwa [hEq] at hd1
        exact hpZ.dvd_of_dvd_pow ((hpZ.dvd_or_dvd h1c).resolve_right hc2)
    by_cases hpS : p ∈ S
    · -- Subcase 2a: `1 ≤ e`, `p ∈ S` (`req = p^(e+1)`)
      have hisBad : isBadP := Or.inl hpS
      by_cases hbad : (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm)
      · have hL_nil : L = [] := by
          dsimp only [L]; unfold latListOddP
          rw [dif_pos hp0, if_neg he0, if_pos hpS]; simp [hbad]
        rw [hL_nil]
        refine ⟨by simp, fun b₁ b₂ => ?_, fun _ h => by simp at h⟩
        simp only [List.map_nil, List.sum_nil]
        symm; rw [if_neg]; intro hv
        unfold validBOddP at hv; dsimp only at hv
        rw [if_pos hpS] at hv
        obtain ⟨hb1sq, hcc⟩ := (hred_ep1 hpep1_ndvd (b₁ ^ 2) (b₂ ^ 2)).mp ⟨hv.2.2.1, hv.2.2.2⟩
        have hb1 : (p : ℤ) ∣ b₁ := hpZ.dvd_of_dvd_pow hb1sq
        have hcc1 : (p : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) :=
          dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : e + 1 ≠ 0)) hcc
        have hb2 : (p : ℤ) ∣ b₂ := (hpb_iff b₁ b₂ hcc1).mp hb1
        rcases hbad with h1 | h2
        · rcases hv.1 with h' | h'; exact h' h1; exact h' hb1
        · rcases hv.2.1 with h' | h'; exact h' h2; exact h' hb2
      · push_neg at hbad
        have hdec_bad : decide ((p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm)) = false := by
          simp only [decide_eq_false_iff_not, not_or]; exact ⟨fun h => hbad.1 h.1 h.2, fun h => hbad.2 h.1 h.2⟩
        have hval_S_iff : ∀ b₁ b₂ : ℤ,
            validBOddP P₀ S z₁ z₂ p b₁ b₂ ↔
            ((p : ℤ) ∣ b₁ ∧ (p : ℤ) ∣ b₂ ∧
              ((p ^ (e - 1) : ℕ) : ℤ) ∣ ((b₁ / (p : ℤ)) ^ 2 * c₂ - (b₂ / (p : ℤ)) ^ 2 * c₁)) := by
          intro b₁ b₂
          unfold validBOddP; dsimp only
          rw [if_pos hpS]
          have hnb1 : ¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) := fun h => hbad.1 h.1 h.2
          have hnb2 : ¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) := fun h => hbad.2 h.1 h.2
          simp only [hnb1, hnb2, not_false_eq_true, true_or, true_and]
          rw [hred_ep1 hpep1_ndvd (b₁ ^ 2) (b₂ ^ 2)]
          constructor
          · rintro ⟨hb1sq, hcc⟩
            have hb1 : (p : ℤ) ∣ b₁ := hpZ.dvd_of_dvd_pow hb1sq
            have hcc1 : (p : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) :=
              dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : e + 1 ≠ 0)) hcc
            have hb2 : (p : ℤ) ∣ b₂ := (hpb_iff b₁ b₂ hcc1).mp hb1
            refine ⟨hb1, hb2, ?_⟩
            have hb1_eq : (p : ℤ) * (b₁ / (p : ℤ)) = b₁ := Int.mul_ediv_cancel' hb1
            have hb2_eq : (p : ℤ) * (b₂ / (p : ℤ)) = b₂ := Int.mul_ediv_cancel' hb2
            have hmul : ((p ^ 2 : ℕ) : ℤ) * ((p ^ (e - 1) : ℕ) : ℤ) ∣
                ((p ^ 2 : ℕ) : ℤ) * ((b₁ / (p : ℤ)) ^ 2 * c₂ - (b₂ / (p : ℤ)) ^ 2 * c₁) := by
              have hL : ((p ^ 2 : ℕ) : ℤ) * ((p ^ (e - 1) : ℕ) : ℤ) = ((p ^ (e + 1) : ℕ) : ℤ) := by
                rw [← Nat.cast_mul, ← pow_add, show 2 + (e - 1) = e + 1 by omega]
              have hR : ((p ^ 2 : ℕ) : ℤ) * ((b₁ / (p : ℤ)) ^ 2 * c₂ - (b₂ / (p : ℤ)) ^ 2 * c₁) =
                  b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁ := by
                conv_rhs => rw [← hb1_eq, ← hb2_eq]
                push_cast; ring
              rwa [hL, hR]
            exact (mul_dvd_mul_iff_left (by positivity : ((p ^ 2 : ℕ) : ℤ) ≠ 0)).mp hmul
          · rintro ⟨hb1, hb2, hcc⟩
            refine ⟨dvd_pow hb1 (by norm_num), ?_⟩
            have hb1_eq : (p : ℤ) * (b₁ / (p : ℤ)) = b₁ := Int.mul_ediv_cancel' hb1
            have hb2_eq : (p : ℤ) * (b₂ / (p : ℤ)) = b₂ := Int.mul_ediv_cancel' hb2
            have hmul := mul_dvd_mul (dvd_refl ((p ^ 2 : ℕ) : ℤ)) hcc
            have hL : ((p ^ 2 : ℕ) : ℤ) * ((p ^ (e - 1) : ℕ) : ℤ) = ((p ^ (e + 1) : ℕ) : ℤ) := by
              rw [← Nat.cast_mul, ← pow_add, show 2 + (e - 1) = e + 1 by omega]
            have hR : ((p ^ 2 : ℕ) : ℤ) * ((b₁ / (p : ℤ)) ^ 2 * c₂ - (b₂ / (p : ℤ)) ^ 2 * c₁) =
                b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁ := by
              conv_rhs => rw [← hb1_eq, ← hb2_eq]
              push_cast; ring
            rwa [hL, hR] at hmul
        by_cases he_eq1 : e = 1
        · -- Subcase 2a-i: `e = 1, p ∈ S, ¬ bad`
          set Λ0 : SignedShearedLat :=
            { sgn := 1, u₀ := 0, v₀ := 0, a₁₁ := p, μ := 0, q := 1, E := 1, g := 1,
              ha₁₁ := hp0, hq := le_rfl, hE := le_rfl, hg := le_rfl }
          have hL_sing : L = [Λ0] := by
            dsimp only [L]; unfold latListOddP
            rw [dif_pos hp0, if_neg he0, if_pos hpS]
            change (if decide _ = true then _ else if e = 1 then _ else _) = _
            rw [hdec_bad, if_neg (by decide), if_pos he_eq1]
          rw [hL_sing]
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.length_singleton, if_pos hisBad, he_eq1]; nlinarith
          · intro b₁ b₂
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have hmem : Λ0.mem b₁ b₂ ↔ validBOddP P₀ S z₁ z₂ p b₁ b₂ := by
              rw [hval_S_iff, he_eq1]; unfold SignedShearedLat.mem SignedShearedLat.a₂₂ Λ0; dsimp only
              simp only [mul_one, sub_zero, zero_mul, Nat.sub_self, pow_zero, Nat.cast_one, one_dvd, and_true]
            change (1 : ℝ) * (if Λ0.mem b₁ b₂ then 1 else 0) = _
            rw [one_mul]; simp only [hmem]
          · intro Λ hΛ; simp only [List.mem_singleton] at hΛ; subst hΛ
            refine ⟨Or.inl rfl, ?_, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · unfold SignedShearedLat.a₂₂ Λ0; dsimp only; rw [he_eq1, mul_one]; exact dvd_pow_self p (by norm_num)
            · dsimp only [Λ0]; rw [he_eq1]; simp
            · unfold SignedShearedLat.a₂₂ Λ0; dsimp only; rw [if_pos hisBad, he_eq1]; simp; nlinarith
            · unfold SignedShearedLat.a₂₂ Λ0; dsimp only; rw [he_eq1]; simp
            · unfold SignedShearedLat.det SignedShearedLat.a₂₂ Λ0; dsimp only; rw [he_eq1]; simp; nlinarith
            · intro h1p; exfalso; exact hp.ne_one h1p.symm
            · intro m₁ m₂; dsimp only [Λ0]; rw [if_pos hpS, he_eq1, pow_one, mul_one, one_pow, mul_one]
              exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
        · -- Subcase 2a-ii: `2 ≤ e, p ∈ S, ¬ bad` — scale `quadCongList p (e - 1) c₁ c₂ false` by `p`!
          have he2 : 2 ≤ e := by omega
          have he'1 : 1 ≤ e - 1 := by omega
          obtain ⟨hlen', hind', hinv'⟩ := quadCongList_spec hp hodd he'1 hc1 hc2 false
          let scaleP (Λ : SignedShearedLat) : SignedShearedLat :=
            { sgn := Λ.sgn, u₀ := 0, v₀ := 0, a₁₁ := p * Λ.a₁₁, μ := Λ.μ, q := Λ.q,
              E := 1, g := if Λ.E = 1 then Λ.g else p * Λ.g,
              ha₁₁ := Nat.mul_pos hp0 Λ.ha₁₁, hq := Λ.hq, hE := le_rfl,
              hg := by split_ifs; exact Λ.hg; exact Nat.mul_pos hp0 Λ.hg }
          have hL_eq : L = (quadCongList p (e - 1) c₁ c₂ false).map scaleP := by
            dsimp only [L]; unfold latListOddP
            rw [dif_pos hp0, if_neg he0, if_pos hpS]
            change (if decide _ = true then _ else if e = 1 then _ else _) = _
            rw [hdec_bad, if_neg (by decide), if_neg he_eq1]
          rw [hL_eq]
          refine ⟨?_, ?_, ?_⟩
          · rw [List.length_map, if_pos hisBad]
            have h1 : 4 * (((e - 1) + 1) / 2) + 1 ≤ (e + 1) ^ 3 := by
              calc 4 * (((e - 1) + 1) / 2) + 1 ≤ 4 * ((e + 1) / 2) + 1 := by omega
                _ ≤ (e + 1) ^ 3 := hlen_cube e he1
            have hp2 : 1 ≤ p ^ 2 := by nlinarith
            calc (quadCongList p (e - 1) c₁ c₂ false).length ≤ (e + 1) ^ 3 := le_trans hlen' h1
              _ = 1 * (e + 1) ^ 3 := (one_mul _).symm
              _ ≤ p ^ 2 * (e + 1) ^ 3 := Nat.mul_le_mul_right _ hp2
          · intro b₁ b₂
            rw [hval_S_iff, List.map_map]
            by_cases hdivp : (p : ℤ) ∣ b₁ ∧ (p : ℤ) ∣ b₂
            · rcases hdivp with ⟨hb1, hb2⟩
              have hEq1 : (p : ℤ) * (b₁ / (p : ℤ)) = b₁ := Int.mul_ediv_cancel' hb1
              have hEq2 : (p : ℤ) * (b₂ / (p : ℤ)) = b₂ := Int.mul_ediv_cancel' hb2
              have hmap : ((quadCongList p (e - 1) c₁ c₂ false).map
                  ((fun Λ : SignedShearedLat => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0) ∘ scaleP)) =
                ((quadCongList p (e - 1) c₁ c₂ false).map
                  (fun Λ : SignedShearedLat => (Λ.sgn : ℝ) * if Λ.mem (b₁ / (p : ℤ)) (b₂ / (p : ℤ)) then (1 : ℝ) else 0)) := by
                refine List.map_congr_left fun Λ hΛ => ?_
                obtain ⟨_, hu0, hv0, _⟩ := hinv' Λ hΛ
                dsimp only [Function.comp]
                have hmem : (scaleP Λ).mem b₁ b₂ ↔ Λ.mem (b₁ / (p : ℤ)) (b₂ / (p : ℤ)) := by
                  unfold SignedShearedLat.mem SignedShearedLat.a₂₂ scaleP; dsimp only
                  rw [hu0, hv0]; simp only [sub_zero]
                  have ha22_eq : ((p * Λ.a₁₁ * Λ.q : ℕ) : ℤ) = (p : ℤ) * ((Λ.a₁₁ * Λ.q : ℕ) : ℤ) := by
                    rw [mul_assoc]; push_cast; rfl
                  have hsub_eq : b₂ - Λ.μ * b₁ = (p : ℤ) * (b₂ / (p : ℤ) - Λ.μ * (b₁ / (p : ℤ))) := by
                    conv_lhs => rw [← hEq1, ← hEq2]
                    ring
                  have hpne : (p : ℤ) ≠ 0 := by positivity
                  refine and_congr ?_ ?_
                  · rw [Nat.cast_mul]; conv_lhs => rw [← hEq1]
                    exact mul_dvd_mul_iff_left hpne
                  · rw [ha22_eq, hsub_eq]; exact mul_dvd_mul_iff_left hpne
                change (Λ.sgn : ℝ) * (if (scaleP Λ).mem b₁ b₂ then 1 else 0) = _
                simp only [hmem]
              rw [hmap, hind' (b₁ / (p : ℤ)) (b₂ / (p : ℤ))]
              dsimp only [c₁, c₂]
              simp only [hb1, hb2, true_and, true_or, and_true]
            · rw [if_neg (fun h => hdivp ⟨h.1, h.2.1⟩)]
              have hzero : ∀ Λ ∈ quadCongList p (e - 1) c₁ c₂ false, ¬ (scaleP Λ).mem b₁ b₂ := by
                intro Λ _ hmem
                unfold SignedShearedLat.mem SignedShearedLat.a₂₂ scaleP at hmem; dsimp only at hmem
                simp only [sub_zero] at hmem
                have hb1 : (p : ℤ) ∣ b₁ := dvd_trans (dvd_mul_right (p : ℤ) _) (by simpa [Nat.cast_mul] using hmem.1)
                have hsub : (p : ℤ) ∣ (b₂ - Λ.μ * b₁) := by
                  have h1 : (p : ℤ) ∣ ((p * Λ.a₁₁ * Λ.q : ℕ) : ℤ) := by
                    rw [mul_assoc]; exact_mod_cast dvd_mul_right p (Λ.a₁₁ * Λ.q)
                  exact dvd_trans h1 hmem.2
                have hb2 : (p : ℤ) ∣ b₂ := by
                  have hd := dvd_add hsub (dvd_mul_of_dvd_right hb1 Λ.μ)
                  have hEq : b₂ - Λ.μ * b₁ + Λ.μ * b₁ = b₂ := by ring
                  rwa [hEq] at hd
                exact hdivp ⟨hb1, hb2⟩
              have hmap0 : ((quadCongList p (e - 1) c₁ c₂ false).map
                  ((fun Λ : SignedShearedLat => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0) ∘ scaleP)) =
                ((quadCongList p (e - 1) c₁ c₂ false).map fun _ => (0 : ℝ)) := by
                refine List.map_congr_left fun Λ hΛ => ?_
                dsimp only [Function.comp]; rw [if_neg (hzero Λ hΛ), mul_zero]
              rw [hmap0, List.map_const', List.sum_replicate, smul_zero]
          · intro Λ hΛ
            rcases List.mem_map.mp hΛ with ⟨Λ', hΛ', rfl⟩
            obtain ⟨hsgn', _, _, ha22', hE', hEg2', hga22', hdet', _, hdual'⟩ := hinv' Λ' hΛ'
            have ha22_eq : (scaleP Λ').a₂₂ = p * Λ'.a₂₂ := by
              unfold SignedShearedLat.a₂₂ scaleP; dsimp only; ring
            have hdet_eq : (scaleP Λ').det = p ^ 2 * Λ'.det := by
              unfold SignedShearedLat.det; rw [ha22_eq]; dsimp only [scaleP]; ring
            have hpe_eq : p * p ^ (e - 1) = p ^ e := by rw [← pow_succ', Nat.sub_add_cancel he1]
            refine ⟨hsgn', ?_, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [ha22_eq]
              have hmul : p * Λ'.a₂₂ ∣ p ^ e := by
                have h1 := Nat.mul_dvd_mul_left p ha22'; rwa [hpe_eq] at h1
              exact dvd_trans hmul (Nat.pow_dvd_pow p (Nat.le_succ e))
            · dsimp only [scaleP]; rw [one_mul]
              rcases hE' with hE1 | hEp
              · rw [if_pos hE1]; rw [hE1, one_mul] at hEg2'
                exact dvd_trans hEg2' (Nat.pow_dvd_pow p (Nat.sub_le e 1))
              · rw [if_neg (by rw [hEp]; exact hp.ne_one)]
                rw [hEp] at hEg2'
                have hmul := Nat.mul_dvd_mul_left p hEg2'
                rw [hpe_eq] at hmul
                have hEq : p * (p * Λ'.g ^ 2) = (p * Λ'.g) ^ 2 := by ring
                rwa [hEq] at hmul
            · rw [ha22_eq, if_pos hisBad]; dsimp only [scaleP]
              split_ifs
              · calc Λ'.g * (p * Λ'.a₂₂) = p * (Λ'.g * Λ'.a₂₂) := by ring
                  _ = p * p ^ (e - 1) := by rw [hga22']
                  _ = p ^ e := hpe_eq
                  _ ≤ p * p ^ e := Nat.le_mul_of_pos_left _ hp_pos
              · exact le_of_eq (calc p * Λ'.g * (p * Λ'.a₂₂) = p * (p * (Λ'.g * Λ'.a₂₂)) := by ring
                  _ = p * (p * p ^ (e - 1)) := by rw [hga22']
                  _ = p * p ^ e := by rw [hpe_eq])
            · rw [ha22_eq]; dsimp only [scaleP]
              split_ifs
              · exact le_of_eq (calc p ^ e = p * p ^ (e - 1) := hpe_eq.symm
                  _ = p * (Λ'.g * Λ'.a₂₂) := by rw [hga22']
                  _ = Λ'.g * (p * Λ'.a₂₂) := by ring)
              · calc p ^ e = p * p ^ (e - 1) := hpe_eq.symm
                  _ = p * (Λ'.g * Λ'.a₂₂) := by rw [hga22']
                  _ ≤ p * (p * (Λ'.g * Λ'.a₂₂)) := Nat.le_mul_of_pos_left _ hp_pos
                  _ = p * Λ'.g * (p * Λ'.a₂₂) := by ring
            · rw [hdet_eq]; dsimp only [scaleP]; rw [one_mul, ← hdet']
              calc p ^ e = p * p ^ (e - 1) := hpe_eq.symm
                _ ≤ p * (p * (Λ'.E * p ^ (e - 1))) := by
                  have h1 : 1 ≤ Λ'.E := Λ'.hE
                  have h2 : p ^ (e - 1) ≤ Λ'.E * p ^ (e - 1) := Nat.le_mul_of_pos_left _ h1
                  have h3 : p ^ (e - 1) ≤ p * (Λ'.E * p ^ (e - 1)) := le_trans h2 (Nat.le_mul_of_pos_left _ hp_pos)
                  exact Nat.mul_le_mul_left p h3
                _ = p ^ 2 * (Λ'.E * p ^ (e - 1)) := by ring
            · intro h1p; exfalso; exact hp.ne_one h1p.symm
            · intro m₁ m₂
              have hd := hdual' m₁ m₂
              have hred := (hred12 (e - 1) (((Λ'.q : ℤ) * m₁ - Λ'.μ * m₂) ^ 2) (m₂ ^ 2) (Nat.sub_le e 1))
              have hmul_c : ((p ^ e : ℕ) : ℤ) ∣ (((if p ∈ S then p else 1) * (scaleP Λ').E * (scaleP Λ').g ^ 2 : ℕ) : ℤ) *
                  (((Λ'.q : ℤ) * m₁ - Λ'.μ * m₂) ^ 2 * c₁ - m₂ ^ 2 * c₂) := by
                rw [if_pos hpS]; dsimp only [scaleP]; rw [mul_one]
                have hdiv_coef : p * (Λ'.E * Λ'.g ^ 2) ∣ p * (if Λ'.E = 1 then Λ'.g else p * Λ'.g) ^ 2 := by
                  rcases hE' with hE1 | hEp
                  · rw [if_pos hE1, hE1, one_mul]
                  · rw [if_neg (by rw [hEp]; exact hp.ne_one), hEp]
                    refine ⟨p, ?_⟩; ring
                have hd2 := mul_dvd_mul (dvd_refl (p : ℤ)) hd
                have hpeZ : (p : ℤ) * ((p ^ (e - 1) : ℕ) : ℤ) = ((p ^ e : ℕ) : ℤ) := by
                  rw [← Nat.cast_mul, hpe_eq]
                rw [hpeZ, ← mul_assoc, ← Nat.cast_mul] at hd2
                exact dvd_trans hd2 (mul_dvd_mul_right (by exact_mod_cast hdiv_coef) _)
              have hred_e := (hred12 e
                ((((if p ∈ S then p else 1) * (scaleP Λ').E * (scaleP Λ').g ^ 2 : ℕ) : ℤ) *
                  ((Λ'.q : ℤ) * m₁ - Λ'.μ * m₂) ^ 2)
                ((((if p ∈ S then p else 1) * (scaleP Λ').E * (scaleP Λ').g ^ 2 : ℕ) : ℤ) * m₂ ^ 2)
                le_rfl)
              have hrew : ∀ a b : ℤ,
                  ((((if p ∈ S then p else 1) * (scaleP Λ').E * (scaleP Λ').g ^ 2 : ℕ) : ℤ) *
                    (((Λ'.q : ℤ) * m₁ - Λ'.μ * m₂) ^ 2 * a - m₂ ^ 2 * b)) =
                  ((((if p ∈ S then p else 1) * (scaleP Λ').E * (scaleP Λ').g ^ 2 : ℕ) : ℤ) *
                    ((Λ'.q : ℤ) * m₁ - Λ'.μ * m₂) ^ 2) * a -
                  ((((if p ∈ S then p else 1) * (scaleP Λ').E * (scaleP Λ').g ^ 2 : ℕ) : ℤ) * m₂ ^ 2) * b :=
                fun a b => by ring
              rw [hrew z₁.re z₂.re, hrew z₁.im z₂.im]
              rw [hred_e]
              rw [← hrew c₁ c₂]
              exact hmul_c
    · -- Subcase 2b: `1 ≤ e`, `p ∉ S` (`req = p^e`) — direct `quadCongList p e c₁ c₂ bad`!
      set bad : Bool := decide ((p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm))
      obtain ⟨hlen, hind, hinv⟩ := quadCongList_spec hp hodd he1 hc1 hc2 bad
      have hL_eq : L = quadCongList p e c₁ c₂ bad := by
        dsimp only [L]; unfold latListOddP
        rw [dif_pos hp0, if_neg he0, if_neg hpS]
      rw [hL_eq]
      refine ⟨?_, ?_, ?_⟩
      · have h1 : 4 * ((e + 1) / 2) + 1 ≤ (e + 1) ^ 3 := hlen_cube e he1
        have h2 : 1 ≤ (if isBadP then p ^ 2 else 1) := by split_ifs; nlinarith; exact le_rfl
        calc (quadCongList p e c₁ c₂ bad).length ≤ (e + 1) ^ 3 := le_trans hlen h1
          _ = 1 * (e + 1) ^ 3 := (one_mul _).symm
          _ ≤ (if isBadP then p ^ 2 else 1) * (e + 1) ^ 3 := Nat.mul_le_mul_right _ h2
      · intro b₁ b₂
        rw [hind b₁ b₂]
        have hiff : (((p ^ e : ℕ) : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) ∧ (bad = false ∨ ¬ (p : ℤ) ∣ b₁)) ↔
            validBOddP P₀ S z₁ z₂ p b₁ b₂ := by
          unfold validBOddP; dsimp only
          rw [if_neg hpS, add_zero]
          rw [hred21 e (b₁ ^ 2) (b₂ ^ 2) le_rfl]
          constructor
          · rintro ⟨hcc, hbad_ok⟩
            have hcc1 : (p : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) :=
              dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)) hcc
            refine ⟨?_, ?_, hcc⟩
            · rcases hbad_ok with hbf | hnb1
              · left; intro h1; simp only [bad, decide_eq_false_iff_not, not_or] at hbf; exact hbf.1 h1
              · exact Or.inr hnb1
            · rcases hbad_ok with hbf | hnb1
              · left; intro h2; simp only [bad, decide_eq_false_iff_not, not_or] at hbf; exact hbf.2 h2
              · exact Or.inr (fun h2 => hnb1 ((hpb_iff b₁ b₂ hcc1).mpr h2))
          · rintro ⟨h1, h2, hcc⟩
            have hcc1 : (p : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) :=
              dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)) hcc
            refine ⟨hcc, ?_⟩
            by_cases hbt : bad = true
            · right
              simp only [bad, decide_eq_true_eq] at hbt
              rcases hbt with hb1 | hb2
              · rcases h1 with h' | h'; exact absurd hb1 h'; exact h'
              · rcases h2 with h' | h'; exact absurd hb2 h'; exact fun h => h' ((hpb_iff b₁ b₂ hcc1).mp h)
            · left; cases hb : bad
              · rfl
              · exact absurd hb hbt
        by_cases hcond : ((p ^ e : ℕ) : ℤ) ∣ (b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁) ∧ (bad = false ∨ ¬ (p : ℤ) ∣ b₁)
        · rw [if_pos hcond, if_pos (hiff.mp hcond)]
        · rw [if_neg hcond, if_neg (fun h => hcond (hiff.mpr h))]
      · intro Λ hΛ
        obtain ⟨hsgn, _, _, ha22, hE, hEg2, hga22, hdet, hE_pt, hdual⟩ := hinv Λ hΛ
        refine ⟨hsgn, dvd_trans ha22 (Nat.pow_dvd_pow p (Nat.le_succ e)), hE, hEg2, ?_, ?_, hdet.le, ?_, ?_⟩
        · rw [hga22]
          have h1 : 1 ≤ (if isBadP then p else 1) := by split_ifs <;> omega
          calc p ^ e = 1 * p ^ e := (one_mul _).symm
            _ ≤ (if isBadP then p else 1) * p ^ e := Nat.mul_le_mul_right _ h1
        · rw [hga22]
        · intro hEp
          refine ⟨hpS, fun n => ?_⟩
          obtain ⟨hp1, hp2, hcc⟩ := hE_pt hEp n
          refine ⟨hp1, hp2, ?_⟩
          exact (hred_ep1 hpep1_ndvd ((Λ.pt n).1 ^ 2) ((Λ.pt n).2 ^ 2)).mpr
            ⟨dvd_pow hp1 (by norm_num), hcc⟩
        · intro m₁ m₂
          rw [if_neg hpS, one_mul]
          have hd := hdual m₁ m₂
          have hred_e := hred12 e
            (((Λ.E * Λ.g ^ 2 : ℕ) : ℤ) * ((Λ.q : ℤ) * m₁ - Λ.μ * m₂) ^ 2)
            (((Λ.E * Λ.g ^ 2 : ℕ) : ℤ) * m₂ ^ 2) le_rfl
          have hrew : ∀ a b : ℤ,
              (((Λ.E * Λ.g ^ 2 : ℕ) : ℤ) * (((Λ.q : ℤ) * m₁ - Λ.μ * m₂) ^ 2 * a - m₂ ^ 2 * b)) =
              (((Λ.E * Λ.g ^ 2 : ℕ) : ℤ) * ((Λ.q : ℤ) * m₁ - Λ.μ * m₂) ^ 2) * a -
              (((Λ.E * Λ.g ^ 2 : ℕ) : ℤ) * m₂ ^ 2) * b := fun a b => by ring
          rw [hrew z₁.re z₂.re, hrew z₁.im z₂.im, hred_e, ← hrew c₁ c₂]
          exact hd

/-- Every point of every lattice in `quadCongList p e c₁ c₂ onlyJ0` satisfies `p^e ∣ (b₁^2 c₂ - b₂^2 c₁)`. -/
private lemma quadCongList_pt_dvd_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (c₁ c₂ : ℤ) (onlyJ0 : Bool) :
    ∀ Λ ∈ quadCongList p e c₁ c₂ onlyJ0, ∀ n : ℤ × ℤ,
      ((p ^ e : ℕ) : ℤ) ∣ ((Λ.pt n).1 ^ 2 * c₂ - (Λ.pt n).2 ^ 2 * c₁) := by
  have hp0 : 1 ≤ p := hp.one_le
  intro Λ hΛ n
  unfold quadCongList at hΛ
  rw [dif_pos hp0] at hΛ
  rcases List.mem_append.mp hΛ with hmain | hterm
  · rcases List.mem_flatMap.mp hmain with ⟨j, hj, h2⟩
    have h2j : 2 * j < e := by
      cases onlyJ0
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_toList, Finset.mem_range] at hj; omega
      · simp only [↓reduceIte, List.mem_singleton] at hj; omega
    rcases List.mem_flatMap.mp h2 with ⟨μ, hμ, h3⟩
    have hroot : ((p ^ (e - 2 * j) : ℕ) : ℤ) ∣ ((μ : ℤ) ^ 2 * c₁ - c₂) :=
      (Finset.mem_filter.mp (Finset.mem_toList.mp hμ)).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl
    · unfold SignedShearedLat.pt SignedShearedLat.a₂₁ SignedShearedLat.a₂₂; dsimp only
      rw [show p ^ j * p ^ (e - 2 * j) = p ^ (e - j) by rw [← pow_add]; congr 1; omega]
      simp only [zero_add]
      set b₁ : ℤ := ((p ^ j : ℕ) : ℤ) * n.1
      set b₂ : ℤ := ((p ^ j : ℕ) : ℤ) * (μ : ℤ) * n.1 + ((p ^ (e - j) : ℕ) : ℤ) * n.2
      have hb2_eq : b₂ = (μ : ℤ) * b₁ + ((p ^ (e - j) : ℕ) : ℤ) * n.2 := by dsimp only [b₁, b₂]; ring
      have hEq : b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁ =
          -(b₁ ^ 2 * ((μ : ℤ) ^ 2 * c₁ - c₂)) -
          2 * (μ : ℤ) * b₁ * ((p ^ (e - j) : ℕ) : ℤ) * n.2 * c₁ -
          ((p ^ (e - j) : ℕ) : ℤ) ^ 2 * n.2 ^ 2 * c₁ := by rw [hb2_eq]; ring
      rw [hEq]
      have hd1 : ((p ^ e : ℕ) : ℤ) ∣ (b₁ ^ 2 * ((μ : ℤ) ^ 2 * c₁ - c₂)) := by
        have hb1_sq : ((p ^ (2 * j) : ℕ) : ℤ) ∣ b₁ ^ 2 := by
          dsimp only [b₁]; rw [mul_pow]; refine ⟨n.1 ^ 2, ?_⟩
          rw [show 2 * j = j * 2 by ring, pow_mul]; push_cast; ring
        have hmul := mul_dvd_mul hb1_sq hroot
        have hL : ((p ^ (2 * j) : ℕ) : ℤ) * ((p ^ (e - 2 * j) : ℕ) : ℤ) = ((p ^ e : ℕ) : ℤ) := by
          rw [← Nat.cast_mul, ← pow_add, show 2 * j + (e - 2 * j) = e by omega]
        rwa [hL] at hmul
      have hd2 : ((p ^ e : ℕ) : ℤ) ∣ (2 * (μ : ℤ) * b₁ * ((p ^ (e - j) : ℕ) : ℤ) * n.2 * c₁) := by
        dsimp only [b₁]
        refine ⟨2 * (μ : ℤ) * n.1 * n.2 * c₁, ?_⟩
        have hpow : ((p ^ j : ℕ) : ℤ) * ((p ^ (e - j) : ℕ) : ℤ) = ((p ^ e : ℕ) : ℤ) := by
          rw [← Nat.cast_mul, ← pow_add, show j + (e - j) = e by omega]
        calc 2 * (μ : ℤ) * (((p ^ j : ℕ) : ℤ) * n.1) * ((p ^ (e - j) : ℕ) : ℤ) * n.2 * c₁
            = (((p ^ j : ℕ) : ℤ) * ((p ^ (e - j) : ℕ) : ℤ)) * (2 * (μ : ℤ) * n.1 * n.2 * c₁) := by ring
          _ = ((p ^ e : ℕ) : ℤ) * (2 * (μ : ℤ) * n.1 * n.2 * c₁) := by rw [hpow]
      have hd3 : ((p ^ e : ℕ) : ℤ) ∣ (((p ^ (e - j) : ℕ) : ℤ) ^ 2 * n.2 ^ 2 * c₁) := by
        have hpow : p ^ e ∣ (p ^ (e - j)) ^ 2 := by
          rw [← pow_mul, mul_comm]; exact Nat.pow_dvd_pow p (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by exact_mod_cast hpow) _) _
      exact dvd_sub (dvd_sub (dvd_neg.mpr hd1) hd2) hd3
    · unfold SignedShearedLat.pt SignedShearedLat.a₂₁ SignedShearedLat.a₂₂; dsimp only
      rw [show p ^ (j + 1) * p ^ (e - 2 * j - 1) = p ^ (e - j) by rw [← pow_add]; congr 1; omega]
      simp only [zero_add]
      set b₁ : ℤ := ((p ^ (j + 1) : ℕ) : ℤ) * n.1
      set b₂ : ℤ := ((p ^ (j + 1) : ℕ) : ℤ) * (μ : ℤ) * n.1 + ((p ^ (e - j) : ℕ) : ℤ) * n.2
      have hb2_eq : b₂ = (μ : ℤ) * b₁ + ((p ^ (e - j) : ℕ) : ℤ) * n.2 := by dsimp only [b₁, b₂]; ring
      have hEq : b₁ ^ 2 * c₂ - b₂ ^ 2 * c₁ =
          -(b₁ ^ 2 * ((μ : ℤ) ^ 2 * c₁ - c₂)) -
          2 * (μ : ℤ) * b₁ * ((p ^ (e - j) : ℕ) : ℤ) * n.2 * c₁ -
          ((p ^ (e - j) : ℕ) : ℤ) ^ 2 * n.2 ^ 2 * c₁ := by rw [hb2_eq]; ring
      rw [hEq]
      have hd1 : ((p ^ e : ℕ) : ℤ) ∣ (b₁ ^ 2 * ((μ : ℤ) ^ 2 * c₁ - c₂)) := by
        have hb1_sq : ((p ^ (2 * j + 2) : ℕ) : ℤ) ∣ b₁ ^ 2 := by
          dsimp only [b₁]; rw [mul_pow]; refine ⟨n.1 ^ 2, ?_⟩
          rw [show 2 * j + 2 = (j + 1) * 2 by ring, pow_mul]; push_cast; ring
        have hmul := mul_dvd_mul hb1_sq hroot
        have hpow : p ^ e ∣ p ^ (2 * j + 2) * p ^ (e - 2 * j) := by
          rw [← pow_add]; exact Nat.pow_dvd_pow p (by omega)
        exact dvd_trans (by exact_mod_cast hpow) hmul
      have hd2 : ((p ^ e : ℕ) : ℤ) ∣ (2 * (μ : ℤ) * b₁ * ((p ^ (e - j) : ℕ) : ℤ) * n.2 * c₁) := by
        dsimp only [b₁]
        have hpow : p ^ e ∣ p ^ (j + 1) * p ^ (e - j) := by
          rw [← pow_add]; exact Nat.pow_dvd_pow p (by omega)
        have h1 : ((p ^ e : ℕ) : ℤ) ∣ ((p ^ (j + 1) : ℕ) : ℤ) * ((p ^ (e - j) : ℕ) : ℤ) := by
          rw [← Nat.cast_mul]; exact_mod_cast hpow
        have h2 := dvd_mul_of_dvd_left h1 (2 * (μ : ℤ) * n.1 * n.2 * c₁)
        have hEq2 : (((p ^ (j + 1) : ℕ) : ℤ) * ((p ^ (e - j) : ℕ) : ℤ)) * (2 * (μ : ℤ) * n.1 * n.2 * c₁) =
            2 * (μ : ℤ) * (((p ^ (j + 1) : ℕ) : ℤ) * n.1) * ((p ^ (e - j) : ℕ) : ℤ) * n.2 * c₁ := by ring
        rwa [hEq2] at h2
      have hd3 : ((p ^ e : ℕ) : ℤ) ∣ (((p ^ (e - j) : ℕ) : ℤ) ^ 2 * n.2 ^ 2 * c₁) := by
        have hpow : p ^ e ∣ (p ^ (e - j)) ^ 2 := by
          rw [← pow_mul, mul_comm]; exact Nat.pow_dvd_pow p (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by exact_mod_cast hpow) _) _
      exact dvd_sub (dvd_sub (dvd_neg.mpr hd1) hd2) hd3
  · cases onlyJ0
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hterm
      subst hterm
      unfold SignedShearedLat.pt SignedShearedLat.a₂₁ SignedShearedLat.a₂₂; dsimp only
      simp only [mul_one, mul_zero, zero_mul, zero_add]
      have hpow : ((p ^ e : ℕ) : ℤ) ∣ ((p ^ ((e + 1) / 2) : ℕ) : ℤ) ^ 2 := by
        have : p ^ e ∣ (p ^ ((e + 1) / 2)) ^ 2 := by
          rw [← pow_mul, mul_comm]; exact Nat.pow_dvd_pow p (by omega)
        exact_mod_cast this
      rw [mul_pow, mul_pow]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow _) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow _) _)
    · simp at hterm

/-- Every point of every lattice in `latListOddP P₀ S z₁ z₂ p` satisfies
`p^e ∣ (b₁^2 z₂.re - b₂^2 z₁.re)` and `p^e ∣ (b₁^2 z₂.im - b₂^2 z₁.im)`. -/
theorem latListOddP_pt_dvd_pow {P₀ : ℕ} {S : Finset ℕ} {z₁ z₂ : GaussianInt} {p : ℕ}
    (hp : p.Prime) (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂) (hΔ : gCross z₁ z₂ ≠ 0) :
    let e := padicValNat p (gCross z₁ z₂).natAbs
    ∀ Λ ∈ latListOddP P₀ S z₁ z₂ p, ∀ n : ℤ × ℤ,
      ((p ^ e : ℕ) : ℤ) ∣ ((Λ.pt n).1 ^ 2 * z₂.re - (Λ.pt n).2 ^ 2 * z₁.re) ∧
      ((p ^ e : ℕ) : ℤ) ∣ ((Λ.pt n).1 ^ 2 * z₂.im - (Λ.pt n).2 ^ 2 * z₁.im) := by
  have hp0 : 1 ≤ p := hp.one_le
  set e := padicValNat p (gCross z₁ z₂).natAbs
  dsimp only
  intro Λ hΛ n
  by_cases he0 : e = 0
  · rw [he0, pow_zero, Nat.cast_one]; exact ⟨one_dvd _, one_dvd _⟩
  · have he1 : 1 ≤ e := Nat.pos_of_ne_zero he0
    have hΔN : (gCross z₁ z₂).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
    have hpe_dvd : ((p ^ e : ℕ) : ℤ) ∣ gCross z₁ z₂ :=
      Int.ofNat_dvd_left.mpr (pow_padicValNat_dvd_and_not_dvd hp hΔN).1
    obtain ⟨_, _, hred21, _, _⟩ := good_coord_props hp hz₁ hz₂ hpe_dvd he1
    rw [hred21 e ((Λ.pt n).1 ^ 2) ((Λ.pt n).2 ^ 2) le_rfl]
    unfold latListOddP at hΛ
    rw [dif_pos hp0, if_neg he0] at hΛ
    dsimp only at hΛ
    by_cases hpS : p ∈ S
    · rw [if_pos hpS] at hΛ
      by_cases hbad : decide ((p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm)) = true
      · rw [if_pos hbad] at hΛ; simp at hΛ
      · rw [if_neg hbad] at hΛ
        by_cases he_eq1 : e = 1
        · rw [if_pos he_eq1, List.mem_singleton] at hΛ; subst hΛ
          unfold SignedShearedLat.pt SignedShearedLat.a₂₁ SignedShearedLat.a₂₂; dsimp only
          simp only [mul_one, mul_zero, zero_mul, zero_add]
          rw [he_eq1, pow_one, mul_pow, mul_pow]
          have hp2 : (p : ℤ) ∣ (p : ℤ) ^ 2 := dvd_pow_self _ (by norm_num)
          exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2 _) _)
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2 _) _)
        · rw [if_neg he_eq1] at hΛ
          rcases List.mem_map.mp hΛ with ⟨Λ', hΛ', rfl⟩
          have hd' := quadCongList_pt_dvd_pow hp (by omega : 1 ≤ e - 1)
            (if (p : ℤ) ∣ z₁.re then z₁.im else z₁.re)
            (if (p : ℤ) ∣ z₁.re then z₂.im else z₂.re) false Λ' hΛ' n
          -- Since `Λ'.u₀ = 0, Λ'.v₀ = 0`, `pt` scales by `p`!
          have hu0v0 : Λ'.u₀ = 0 ∧ Λ'.v₀ = 0 := by
            unfold quadCongList at hΛ'; rw [dif_pos hp0] at hΛ'
            rcases List.mem_append.mp hΛ' with h1 | h2
            · rcases List.mem_flatMap.mp h1 with ⟨_, _, h1'⟩
              rcases List.mem_flatMap.mp h1' with ⟨_, _, h1''⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h1''
              rcases h1'' with rfl | rfl <;> exact ⟨rfl, rfl⟩
            · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h2
              subst h2; exact ⟨rfl, rfl⟩
          have hpt1 : ((SignedShearedLat.mk Λ'.sgn 0 0 (p * Λ'.a₁₁) Λ'.μ Λ'.q 1
              (if Λ'.E = 1 then Λ'.g else p * Λ'.g) (Nat.mul_pos hp0 Λ'.ha₁₁) Λ'.hq le_rfl
              (by split_ifs; exact Λ'.hg; exact Nat.mul_pos hp0 Λ'.hg)).pt n).1 = (p : ℤ) * (Λ'.pt n).1 := by
            unfold SignedShearedLat.pt; dsimp only; rw [hu0v0.1]; push_cast; ring
          have hpt2 : ((SignedShearedLat.mk Λ'.sgn 0 0 (p * Λ'.a₁₁) Λ'.μ Λ'.q 1
              (if Λ'.E = 1 then Λ'.g else p * Λ'.g) (Nat.mul_pos hp0 Λ'.ha₁₁) Λ'.hq le_rfl
              (by split_ifs; exact Λ'.hg; exact Nat.mul_pos hp0 Λ'.hg)).pt n).2 = (p : ℤ) * (Λ'.pt n).2 := by
            unfold SignedShearedLat.pt SignedShearedLat.a₂₁ SignedShearedLat.a₂₂; dsimp only
            rw [hu0v0.2]; push_cast; ring
          rw [hpt1, hpt2]
          have hmul := mul_dvd_mul (dvd_refl ((p ^ 2 : ℕ) : ℤ)) hd'
          have hpow : p ^ e ∣ p ^ 2 * p ^ (e - 1) := by
            rw [← pow_add]; exact Nat.pow_dvd_pow p (by omega)
          have hEq : ((p ^ 2 : ℕ) : ℤ) * ((Λ'.pt n).1 ^ 2 * (if (p : ℤ) ∣ z₁.re then z₂.im else z₂.re) -
              (Λ'.pt n).2 ^ 2 * (if (p : ℤ) ∣ z₁.re then z₁.im else z₁.re)) =
              ((p : ℤ) * (Λ'.pt n).1) ^ 2 * (if (p : ℤ) ∣ z₁.re then z₂.im else z₂.re) -
              ((p : ℤ) * (Λ'.pt n).2) ^ 2 * (if (p : ℤ) ∣ z₁.re then z₁.im else z₁.re) := by
            push_cast; ring
          rw [hEq] at hmul
          exact dvd_trans (by rw [← Nat.cast_mul]; exact_mod_cast hpow) hmul
    · rw [if_neg hpS] at hΛ
      exact quadCongList_pt_dvd_pow hp he1 _ _ _ Λ hΛ n

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
