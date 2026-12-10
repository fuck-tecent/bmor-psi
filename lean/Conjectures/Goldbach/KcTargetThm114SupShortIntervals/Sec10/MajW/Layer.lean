import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Base

/-! KTM: the abstract layer bound (the place of (c′) and Step 6 in the proof of Proposition 10.10).

* `dual_ls`: a dual large sieve over the characters modulo `Q` for sums over a set `A` on which
  distinct characters are almost orthogonal (`|Σ_{b ∈ A} χ(b) conj ψ(b)| ≤ ε`):
  `Σ_{χ ∈ T} |Σ_b w(b) χ(b)|² ≤ |A| (|A| + ε |T|)` for `|w| ≤ 1`.  Hence, if every `χ ∈ T` has
  `|B(χ)|² > ρ₂ ≥ 2|A|ε`, then `Σ_{χ ∈ T} |B(χ)|² ≤ 2|A|²` (`dual_ls_big`).
* `layer_split`: on those characters the sum over `I` is small (`M+`), on the others the sum over
  `A` is; the second part is the mean value of the product `ch I u · ch J v` (`pair_mult`).
* `pair_mult`, `count_mult`: `fiber_pair_bound` and `fiber_count_bound` of
  KcTargetThm26BilinearV2/Major/Base.lean without condition (c): at most `X / Q + 1` products in
  one residue class. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace KcSec10.MajW

/-! ## Products in residue classes -/

theorem prod_reps (S : Finset (ℕ × ℕ)) (x : ℕ) (hx : 0 < x) :
    ((S.filter fun p => p.1 * p.2 = x).card) ≤ x.divisors.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    have he := (Finset.mem_filter.mp hp).2
    exact Nat.mem_divisors.mpr ⟨⟨p.2, he.symm⟩, hx.ne'⟩
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' he
    change a = a' at he
    subst a'
    have hp₁ := (Finset.mem_filter.mp hp).2
    have hp₂ := (Finset.mem_filter.mp hp').2
    change a * b = x at hp₁
    change a * b' = x at hp₂
    have ha : 0 < a := by
      apply Nat.pos_of_ne_zero
      intro ha
      have h : 0 = x := by simpa [ha] using hp₁
      exact hx.ne' h.symm
    exact Prod.ext rfl (Nat.mul_left_cancel ha (hp₁.trans hp₂.symm))

/-- A residue-type map has fibres of size at most `X / R + 1` on `[1, X]`. -/
theorem fiber_card_le (R X : ℕ) (hR : 0 < R) (k : ℕ → ℕ)
    (hk : ∀ x x', k x = k x' → x % R = x' % R) (y : ℕ) :
    (((Icc 1 X).filter (fun x => k x = y)).card : ℝ) ≤ (X : ℝ) / R + 1 := by
  have hinj : Set.InjOn (fun x => x / R) ↑((Icc 1 X).filter (fun x => k x = y)) := by
    intro x hx x' hx' h
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hx').2
    have hm := hk x x' (h1.trans h2.symm)
    simp only at h
    rw [← Nat.div_add_mod x R, ← Nat.div_add_mod x' R, h, hm]
  have hmaps : ∀ x ∈ (Icc 1 X).filter (fun x => k x = y), x / R ∈ range (X / R + 1) := by
    intro x hx
    have := (mem_Icc.mp (mem_filter.mp hx).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right this))
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [card_range] at hc
  have h1 : ((X / R + 1 : ℕ) : ℝ) ≤ (X : ℝ) / R + 1 := by
    push_cast
    have := Nat.cast_div_le (α := ℝ) (m := X) (n := R)
    linarith
  exact (by exact_mod_cast hc : (((Icc 1 X).filter (fun x => k x = y)).card : ℝ) ≤
    ((X / R + 1 : ℕ) : ℝ)).trans h1

/-- The energy of products `p.1 * p.2 ∈ [1, X]` sorted by a map `k` with fibres of size `≤ μ`. -/
theorem prod_energy_mult (Q X : ℕ) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (k : ℕ → ℕ)
    (V μ : ℝ) (hV : 0 ≤ V) (hc : ∀ p ∈ S, ‖c p‖ ≤ V)
    (hprod : ∀ p ∈ S, 1 ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ X)
    (hk : ∀ x, k x < Q) (hfib : ∀ y, (((Icc 1 X).filter (fun x => k x = y)).card : ℝ) ≤ μ) :
    (∑ y ∈ range Q, ‖∑ p ∈ S, if k (p.1 * p.2) = y then c p else 0‖ ^ 2) ≤
      μ * (V ^ 2 * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) := by
  set G : ℕ → ℂ := fun x => ∑ p ∈ S.filter (fun p => p.1 * p.2 = x), c p with hG
  have hGb : ∀ x ∈ Icc 1 X, ‖G x‖ ^ 2 ≤ V ^ 2 * (x.divisors.card : ℝ) ^ 2 := by
    intro x hx
    have hx0 : 0 < x := (mem_Icc.mp hx).1
    have : ‖G x‖ ≤ (x.divisors.card : ℝ) * V := by
      calc ‖G x‖ ≤ ∑ p ∈ S.filter (fun p => p.1 * p.2 = x), ‖c p‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ S.filter (fun p => p.1 * p.2 = x), V :=
          sum_le_sum fun p hp => hc p (mem_filter.mp hp).1
        _ = ((S.filter fun p => p.1 * p.2 = x).card : ℝ) * V := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast prod_reps S x hx0) hV
    calc ‖G x‖ ^ 2 ≤ ((x.divisors.card : ℝ) * V) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = _ := by ring
  have hy : ∀ y, (∑ p ∈ S, if k (p.1 * p.2) = y then c p else 0) =
      ∑ x ∈ (Icc 1 X).filter (fun x => k x = y), G x := by
    intro y
    rw [← Finset.sum_filter]
    have hmaps : ∀ p ∈ S.filter (fun p => k (p.1 * p.2) = y),
        p.1 * p.2 ∈ (Icc 1 X).filter (fun x => k x = y) := by
      intro p hp
      obtain ⟨hpS, hpk⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hprod p hpS).1, (hprod p hpS).2⟩, hpk⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun x hx => ?_
    rw [hG, Finset.filter_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨hpS, _, hpx⟩; exact ⟨hpS, hpx⟩
    · rintro ⟨hpS, hpx⟩; exact ⟨hpS, by rw [hpx]; exact (mem_filter.mp hx).2, hpx⟩
  have hstep : ∀ y, ‖∑ p ∈ S, if k (p.1 * p.2) = y then c p else 0‖ ^ 2 ≤
      μ * ∑ x ∈ (Icc 1 X).filter (fun x => k x = y), V ^ 2 * (x.divisors.card : ℝ) ^ 2 := by
    intro y
    rw [hy]
    refine (KcMaj.fiber_sum_sq_le _ G).trans ?_
    have h0 : 0 ≤ ∑ x ∈ (Icc 1 X).filter (fun x => k x = y), ‖G x‖ ^ 2 := by positivity
    calc (((Icc 1 X).filter (fun x => k x = y)).card : ℝ) *
          ∑ x ∈ (Icc 1 X).filter (fun x => k x = y), ‖G x‖ ^ 2
        ≤ μ * ∑ x ∈ (Icc 1 X).filter (fun x => k x = y), ‖G x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hfib y) h0
      _ ≤ _ := by
          have hμ : 0 ≤ μ := le_trans (by positivity) (hfib 0)
          exact mul_le_mul_of_nonneg_left
            (sum_le_sum fun x hx => hGb x (mem_filter.mp hx).1) hμ
  have hμ : 0 ≤ μ := le_trans (by positivity) (hfib 0)
  calc _ ≤ ∑ y ∈ range Q, μ * ∑ x ∈ (Icc 1 X).filter (fun x => k x = y),
        V ^ 2 * (x.divisors.card : ℝ) ^ 2 := sum_le_sum fun y _ => hstep y
    _ = μ * ∑ x ∈ Icc 1 X, V ^ 2 * (x.divisors.card : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_fiberwise_of_maps_to (fun x _ => mem_range.mpr (hk x)) _
    _ = _ := by simp only [Finset.mul_sum]

/-- `fiber_pair_bound` without `m l < Q`. -/
theorem pair_mult (Q X : ℕ) [NeZero Q] (I J : Finset ℕ) (u v : ℕ → ℂ)
    (U V : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) (hu : ∀ m ∈ I, ‖u m‖ ≤ U) (hv : ∀ l ∈ J, ‖v l‖ ≤ V)
    (hmn : ∀ m ∈ I, ∀ l ∈ J, 1 ≤ m * l ∧ m * l ≤ X) :
    (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q, ‖KcMaj.ch Q I u χ * KcMaj.ch Q J v χ‖ ^ 2 ≤
      ((X : ℝ) / Q + 1) * ((U * V) ^ 2 * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  let S := I ×ˢ J
  let k : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  let c : ℕ × ℕ → ℂ := fun p => u p.1 * v p.2
  have hχ (χ : DirichletCharacter ℂ Q) :
      KcMaj.ch Q I u χ * KcMaj.ch Q J v χ = ∑ p ∈ S, c p * χ (k p : ZMod Q) := by
    simp only [S, k, c, KcMaj.ch, Finset.sum_product, Nat.cast_mul, map_mul]
    rw [Finset.sum_mul_sum I J]
    exact Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun l hl => by ring
  simp_rw [hχ]
  rw [KcMaj.fiber_parseval S k c]
  let T := S.filter (fun p => (k p).Coprime Q)
  have hy (y : ℕ) : (∑ p ∈ S, if (k p).Coprime Q ∧ k p % Q = y then c p else 0) =
      ∑ p ∈ T, if k p % Q = y then c p else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact KcMaj.fiber_ite_and (c p)
  simp_rw [hy]
  refine prod_energy_mult Q X T c (fun x => x % Q) (U * V) _ (by positivity) ?_ ?_ ?_ ?_
  · intro p hp
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    dsimp only [c]
    rw [norm_mul]
    exact mul_le_mul (hu p.1 hp'.1) (hv p.2 hp'.2) (norm_nonneg _) hU
  · intro p hp
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact hmn p.1 hp'.1 p.2 hp'.2
  · intro x
    exact Nat.mod_lt x hQ
  · intro y
    exact fiber_card_le Q X hQ (fun x => x % Q) (fun x x' h => h) y

/-- `fiber_count_bound` without `m n < R`. -/
theorem count_mult (R X : ℕ) (A I J : Finset ℕ)
    (hR : 0 < R) (hA : ∀ b ∈ A, b.Coprime R)
    (hmn : ∀ m ∈ I, ∀ n ∈ J, 1 ≤ m * n ∧ m * n ≤ X) :
    KcMaj.eng R A I J (fun _ _ _ => 1) ≤
      (A.card : ℝ) ^ 2 * (((X : ℝ) / R + 1) * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) := by
  let F : ℕ → ℕ → ℂ := fun b y =>
    ∑ m ∈ I, ∑ n ∈ J, if b * m * n % R = y then 1 else 0
  let D : ℝ := ((X : ℝ) / R + 1) * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2
  have hfixed (b : ℕ) (hb : b ∈ A) : (∑ y ∈ range R, ‖F b y‖ ^ 2) ≤ D := by
    have hprod : ∀ p ∈ I ×ˢ J, 1 ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ X := by
      intro p hp
      have h₁ := Finset.mem_product.mp hp
      exact hmn p.1 h₁.1 p.2 h₁.2
    have hinj : ∀ x x', b * x % R = b * x' % R → x % R = x' % R := by
      intro x x' h
      have hxy : (b : ZMod R) * (x : ZMod R) = (b : ZMod R) * (x' : ZMod R) := by
        simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff' (b*x) (b*x') R).2 h
      have hu : IsUnit (b : ZMod R) := (ZMod.isUnit_iff_coprime _ _).2 (hA b hb)
      exact (ZMod.natCast_eq_natCast_iff' x x' R).mp (hu.mul_right_injective hxy)
    have H := prod_energy_mult R X (I ×ˢ J) (fun _ => 1) (fun x => b * x % R)
      1 ((X : ℝ) / R + 1) zero_le_one (fun _ _ => by rw [norm_one]) hprod
      (fun x => Nat.mod_lt _ hR) (fun y => fiber_card_le R X hR _ hinj y)
    simpa only [Finset.sum_product, one_pow, one_mul, F, D, mul_assoc] using H
  change (∑ y ∈ range R, ‖∑ b ∈ A, F b y‖ ^ 2) ≤ (A.card : ℝ) ^ 2 * D
  calc
    _ ≤ ∑ y ∈ range R, (A.card : ℝ) * ∑ b ∈ A, ‖F b y‖ ^ 2 :=
      Finset.sum_le_sum fun y hy => KcMaj.fiber_sum_sq_le A (fun b => F b y)
    _ = (A.card : ℝ) * ∑ b ∈ A, ∑ y ∈ range R, ‖F b y‖ ^ 2 := by
      simp only [← Finset.mul_sum]
      rw [Finset.sum_comm (s := range R) (t := A)]
    _ ≤ (A.card : ℝ) * ∑ b ∈ A, D :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfixed) (by positivity)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-! ## The dual large sieve -/

section Dual

variable {Q : ℕ} [NeZero Q]

theorem dual_ls (A : Finset ℕ) (w : ℕ → ℂ) (hw : ∀ b ∈ A, ‖w b‖ ≤ 1) (ε : ℝ) (hε : 0 ≤ ε)
    (hoff : ∀ χ ψ : DirichletCharacter ℂ Q, χ ≠ ψ →
      ‖∑ b ∈ A, χ (b : ZMod Q) * star (ψ (b : ZMod Q))‖ ≤ ε)
    (T : Finset (DirichletCharacter ℂ Q)) :
    (∑ χ ∈ T, ‖KcMaj.ch Q A w χ‖ ^ 2) ≤ (A.card : ℝ) * ((A.card : ℝ) + ε * T.card) := by
  set S2 := ∑ χ ∈ T, ‖KcMaj.ch Q A w χ‖ ^ 2 with hS2
  set Z : ℕ → ℂ := fun b => ∑ χ ∈ T, star (KcMaj.ch Q A w χ) * χ (b : ZMod Q) with hZ
  have hS0 : 0 ≤ S2 := by positivity
  have hAc : (0 : ℝ) ≤ A.card := by positivity
  -- S2 as a sum over A
  have h1 : (S2 : ℂ) = ∑ b ∈ A, w b * Z b := by
    rw [hS2]; push_cast
    simp only [hZ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun χ _ => ?_
    rw [← Complex.conj_mul', KcMaj.ch, Finset.mul_sum, Complex.star_def]
    refine sum_congr rfl fun b _ => ?_
    ring
  have h2 : S2 ≤ ∑ b ∈ A, ‖Z b‖ := by
    have : ‖(S2 : ℂ)‖ ≤ ∑ b ∈ A, ‖Z b‖ := by
      rw [h1]
      refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
      rw [norm_mul]
      calc ‖w b‖ * ‖Z b‖ ≤ 1 * ‖Z b‖ := mul_le_mul_of_nonneg_right (hw b hb) (norm_nonneg _)
        _ = ‖Z b‖ := one_mul _
    rwa [Complex.norm_real, Real.norm_of_nonneg hS0] at this
  have h3 : (∑ b ∈ A, ‖Z b‖) ^ 2 ≤ (A.card : ℝ) * ∑ b ∈ A, ‖Z b‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun b => ‖Z b‖)
  -- the Gram bound
  have hgram : ∀ χ ψ : DirichletCharacter ℂ Q,
      ‖∑ b ∈ A, χ (b : ZMod Q) * star (ψ (b : ZMod Q))‖ ≤
        (if χ = ψ then (A.card : ℝ) else 0) + ε := by
    intro χ ψ
    by_cases h : χ = ψ
    · subst h
      rw [if_pos rfl]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ b ∈ A, ‖χ (b : ZMod Q) * star (χ (b : ZMod Q))‖ ≤ ∑ b ∈ A, (1 : ℝ) :=
            sum_le_sum fun b _ => by
              rw [norm_mul, norm_star]
              have := DirichletCharacter.norm_le_one χ (b : ZMod Q)
              nlinarith [norm_nonneg (χ (b : ZMod Q))]
        _ = A.card := by simp
        _ ≤ _ := by linarith
    · rw [if_neg h, zero_add]; exact hoff χ ψ h
  have h4 : (∑ b ∈ A, ‖Z b‖ ^ 2) ≤ (A.card : ℝ) * S2 + ε * (∑ χ ∈ T, ‖KcMaj.ch Q A w χ‖) ^ 2 := by
    have hexp : ((∑ b ∈ A, ‖Z b‖ ^ 2 : ℝ) : ℂ) =
        ∑ χ ∈ T, ∑ ψ ∈ T, star (KcMaj.ch Q A w ψ) * KcMaj.ch Q A w χ *
          ∑ b ∈ A, ψ (b : ZMod Q) * star (χ (b : ZMod Q)) := by
      push_cast
      simp only [← Complex.mul_conj', hZ, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun χ _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun ψ _ => ?_
      refine sum_congr rfl fun b _ => ?_
      simp only [map_mul, Complex.star_def, Complex.conj_conj]
      ring
    have hle : (∑ b ∈ A, ‖Z b‖ ^ 2) ≤ ∑ χ ∈ T, ∑ ψ ∈ T, ‖KcMaj.ch Q A w ψ‖ *
        ‖KcMaj.ch Q A w χ‖ * ((if ψ = χ then (A.card : ℝ) else 0) + ε) := by
      have hnn : 0 ≤ ∑ b ∈ A, ‖Z b‖ ^ 2 := by positivity
      have := congrArg (fun z : ℂ => ‖z‖) hexp
      simp only [Complex.norm_real, Real.norm_of_nonneg hnn] at this
      rw [this]
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => (norm_sum_le _ _).trans
        (sum_le_sum fun ψ _ => ?_))
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (hgram ψ χ) (by positivity)
    refine hle.trans (le_of_eq ?_)
    have e1 : ∀ χ ∈ T, (∑ ψ ∈ T, ‖KcMaj.ch Q A w ψ‖ * ‖KcMaj.ch Q A w χ‖ *
        ((if ψ = χ then (A.card : ℝ) else 0) + ε)) =
        (A.card : ℝ) * ‖KcMaj.ch Q A w χ‖ ^ 2 +
          ε * ‖KcMaj.ch Q A w χ‖ * ∑ ψ ∈ T, ‖KcMaj.ch Q A w ψ‖ := by
      intro χ hχ
      rw [Finset.sum_congr rfl (fun ψ _ => show ‖KcMaj.ch Q A w ψ‖ * ‖KcMaj.ch Q A w χ‖ *
          ((if ψ = χ then (A.card : ℝ) else 0) + ε) =
          (if ψ = χ then ‖KcMaj.ch Q A w ψ‖ * ‖KcMaj.ch Q A w χ‖ * (A.card : ℝ) else 0) +
            ε * ‖KcMaj.ch Q A w χ‖ * ‖KcMaj.ch Q A w ψ‖ by split_ifs <;> ring)]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' T χ, if_pos hχ, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, hS2]
    congr 1
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun χ _ => by ring
  have h5 : (∑ χ ∈ T, ‖KcMaj.ch Q A w χ‖) ^ 2 ≤ (T.card : ℝ) * S2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ))
      (fun χ => ‖KcMaj.ch Q A w χ‖)
  have h6 : S2 ^ 2 ≤ (A.card : ℝ) * ((A.card : ℝ) + ε * T.card) * S2 := by
    calc S2 ^ 2 ≤ (∑ b ∈ A, ‖Z b‖) ^ 2 := pow_le_pow_left₀ hS0 h2 2
      _ ≤ (A.card : ℝ) * ∑ b ∈ A, ‖Z b‖ ^ 2 := h3
      _ ≤ (A.card : ℝ) * ((A.card : ℝ) * S2 + ε * ((T.card : ℝ) * S2)) := by
          refine mul_le_mul_of_nonneg_left (h4.trans ?_) hAc
          linarith [mul_le_mul_of_nonneg_left h5 hε]
      _ = _ := by ring
  rcases hS0.lt_or_eq with hpos | hzero
  · have := (mul_le_mul_iff_left₀ hpos).mp (by nlinarith [h6] :
      S2 * S2 ≤ ((A.card : ℝ) * ((A.card : ℝ) + ε * T.card)) * S2)
    exact this
  · rw [← hzero]; positivity

theorem dual_ls_big (A : Finset ℕ) (w : ℕ → ℂ) (hw : ∀ b ∈ A, ‖w b‖ ≤ 1) (ε ρ2 : ℝ) (hε : 0 ≤ ε)
    (hoff : ∀ χ ψ : DirichletCharacter ℂ Q, χ ≠ ψ →
      ‖∑ b ∈ A, χ (b : ZMod Q) * star (ψ (b : ZMod Q))‖ ≤ ε)
    (hρ : 2 * (A.card : ℝ) * ε ≤ ρ2)
    (T : Finset (DirichletCharacter ℂ Q)) (hT : ∀ χ ∈ T, ρ2 < ‖KcMaj.ch Q A w χ‖ ^ 2) :
    (∑ χ ∈ T, ‖KcMaj.ch Q A w χ‖ ^ 2) ≤ 2 * (A.card : ℝ) ^ 2 := by
  have h := dual_ls A w hw ε hε hoff T
  have hlow : (T.card : ℝ) * ρ2 ≤ ∑ χ ∈ T, ‖KcMaj.ch Q A w χ‖ ^ 2 := by
    have := Finset.sum_le_sum (fun χ hχ => (hT χ hχ).le)
    simpa [mul_comm] using this
  have hTc : (0 : ℝ) ≤ T.card := by positivity
  have h2 : (A.card : ℝ) * (ε * T.card) ≤ (T.card : ℝ) * ρ2 / 2 := by nlinarith
  nlinarith

end Dual

/-! ## One layer -/

theorem layer_split {Q : ℕ} [NeZero Q] (A I J : Finset ℕ) (w u v : ℕ → ℂ)
    (hw : ∀ b ∈ A, ‖w b‖ ≤ 1) (ε ρ2 U₁ Vt Pair : ℝ) (hε : 0 ≤ ε) (hρ0 : 0 ≤ ρ2)
    (hoff : ∀ χ ψ : DirichletCharacter ℂ Q, χ ≠ ψ →
      ‖∑ b ∈ A, χ (b : ZMod Q) * star (ψ (b : ZMod Q))‖ ≤ ε)
    (hρ : 2 * (A.card : ℝ) * ε ≤ ρ2)
    (hU : ∀ χ : DirichletCharacter ℂ Q, ‖KcMaj.ch Q I u χ‖ ≤ U₁)
    (hV : ∀ χ : DirichletCharacter ℂ Q, ‖KcMaj.ch Q J v χ‖ ≤ Vt)
    (hPair : (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
      ‖KcMaj.ch Q I u χ * KcMaj.ch Q J v χ‖ ^ 2 ≤ Pair) :
    KcMaj.layer Q A I J w u v ≤
      (Q.totient : ℝ)⁻¹ * (2 * (A.card : ℝ) ^ 2 * (U₁ * Vt) ^ 2) + ρ2 * Pair := by
  have hφ : (0 : ℝ) ≤ (Q.totient : ℝ)⁻¹ := by positivity
  have hU0 : 0 ≤ U₁ := (norm_nonneg _).trans (hU 1)
  have hV0 : 0 ≤ Vt := (norm_nonneg _).trans (hV 1)
  set B := fun χ : DirichletCharacter ℂ Q => KcMaj.ch Q A w χ
  set P := fun χ : DirichletCharacter ℂ Q => KcMaj.ch Q I u χ * KcMaj.ch Q J v χ
  set T := (Finset.univ : Finset (DirichletCharacter ℂ Q)).filter (fun χ => ρ2 < ‖B χ‖ ^ 2)
  have hsplit : (∑ χ : DirichletCharacter ℂ Q, ‖B χ * KcMaj.ch Q I u χ * KcMaj.ch Q J v χ‖ ^ 2) =
      (∑ χ ∈ T, ‖B χ‖ ^ 2 * ‖P χ‖ ^ 2) +
        ∑ χ ∈ (Finset.univ.filter (fun χ => ¬ ρ2 < ‖B χ‖ ^ 2)), ‖B χ‖ ^ 2 * ‖P χ‖ ^ 2 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    refine sum_congr rfl fun χ _ => ?_
    simp only [P, mul_assoc, norm_mul, mul_pow]
  have hbig : (∑ χ ∈ T, ‖B χ‖ ^ 2 * ‖P χ‖ ^ 2) ≤ 2 * (A.card : ℝ) ^ 2 * (U₁ * Vt) ^ 2 := by
    have hP : ∀ χ, ‖P χ‖ ^ 2 ≤ (U₁ * Vt) ^ 2 := by
      intro χ
      simp only [P, norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hU χ) (hV χ) (norm_nonneg _) hU0) 2
    calc (∑ χ ∈ T, ‖B χ‖ ^ 2 * ‖P χ‖ ^ 2) ≤ ∑ χ ∈ T, ‖B χ‖ ^ 2 * (U₁ * Vt) ^ 2 :=
          sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left (hP χ) (by positivity)
      _ = (∑ χ ∈ T, ‖B χ‖ ^ 2) * (U₁ * Vt) ^ 2 := by rw [Finset.sum_mul]
      _ ≤ 2 * (A.card : ℝ) ^ 2 * (U₁ * Vt) ^ 2 :=
          mul_le_mul_of_nonneg_right (dual_ls_big A w hw ε ρ2 hε hoff hρ T
            (fun χ hχ => (mem_filter.mp hχ).2)) (by positivity)
  have hsmall : (∑ χ ∈ (Finset.univ.filter (fun χ => ¬ ρ2 < ‖B χ‖ ^ 2)), ‖B χ‖ ^ 2 * ‖P χ‖ ^ 2) ≤
      ρ2 * ∑ χ : DirichletCharacter ℂ Q, ‖P χ‖ ^ 2 := by
    calc _ ≤ ∑ χ ∈ (Finset.univ.filter (fun χ => ¬ ρ2 < ‖B χ‖ ^ 2)), ρ2 * ‖P χ‖ ^ 2 :=
          sum_le_sum fun χ hχ => mul_le_mul_of_nonneg_right
            (not_lt.mp (mem_filter.mp hχ).2) (by positivity)
      _ ≤ ∑ χ : DirichletCharacter ℂ Q, ρ2 * ‖P χ‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by rw [Finset.mul_sum]
  unfold KcMaj.layer
  rw [hsplit, mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left hbig hφ) ?_
  calc (Q.totient : ℝ)⁻¹ * (∑ χ ∈ (Finset.univ.filter (fun χ => ¬ ρ2 < ‖B χ‖ ^ 2)),
        ‖B χ‖ ^ 2 * ‖P χ‖ ^ 2) ≤ (Q.totient : ℝ)⁻¹ * (ρ2 * ∑ χ : DirichletCharacter ℂ Q, ‖P χ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsmall hφ
    _ = ρ2 * ((Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q, ‖P χ‖ ^ 2) := by ring
    _ ≤ ρ2 * Pair := mul_le_mul_of_nonneg_left hPair hρ0

end KcSec10.MajW
