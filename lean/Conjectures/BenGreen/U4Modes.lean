import Mathlib
import Conjectures.BenGreen.U4Modes.Triangle

namespace U4ModesAux

noncomputable section

open scoped BigOperators

section QuotientAndLifting

open scoped Classical

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def W_fn (f : V p n → ℂ) (m ξ : V p n) : ℂ :=
  ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, f ((2 : ℕ) • m - x) * star (f x) * e p (2 * dot ξ (x - m))

def F_fn (f : V p n → ℂ) (ξ : V p n) : ℂ :=
  ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, f x * e p (-dot ξ x)

lemma norm_W_fn_le {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (m ξ : V p n) :
    ‖W_fn f m ξ‖ ≤ 1 := by
  simp only [W_fn, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have h1 : ‖∑ x : V p n, f ((2 : ℕ) • m - x) * star (f x) * e p (2 * dot ξ (x - m))‖ ≤
      (p : ℝ) ^ n := by
    calc
      ‖∑ x : V p n, f ((2 : ℕ) • m - x) * star (f x) * e p (2 * dot ξ (x - m))‖
          ≤ ∑ x : V p n, ‖f ((2 : ℕ) • m - x) * star (f x) * e p (2 * dot ξ (x - m))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _ : V p n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [norm_mul, norm_mul, norm_star, norm_e, mul_one]
            calc
              ‖f ((2 : ℕ) • m - x)‖ * ‖f x‖ ≤ 1 * 1 :=
                mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
      _ = (p : ℝ) ^ n := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_V_real]
  have hN : (0 : ℝ) < (p : ℝ) ^ n := p_pow_pos
  calc
    ((p : ℝ) ^ n)⁻¹ * ‖∑ x : V p n, f ((2 : ℕ) • m - x) * star (f x) * e p (2 * dot ξ (x - m))‖
        ≤ ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hN))
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hN)

lemma fourier_inv_V (f : V p n → ℂ) (x : V p n) :
    ∑ ξ : V p n, F_fn f ξ * e p (dot ξ x) = f x := by
  simp only [F_fn]
  have hN : ((p : ℂ) ^ n) ≠ 0 := p_pow_ne_zero_C
  have h1 : ∀ ξ : V p n,
      (((p : ℂ) ^ n)⁻¹ * ∑ y : V p n, f y * e p (-dot ξ y)) * e p (dot ξ x) =
      ((p : ℂ) ^ n)⁻¹ * ∑ y : V p n, f y * e p (dot (x - y) ξ) := fun ξ => by
    rw [mul_assoc, Finset.sum_mul]
    refine congrArg (((p : ℂ) ^ n)⁻¹ * ·) (Finset.sum_congr rfl fun y _ => ?_)
    have hd : dot (x - y) ξ = -dot ξ y + dot ξ x := by
      rw [dot_sub_left, dot_comm x ξ, dot_comm y ξ]; ring
    rw [hd, e_add]; ring
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner :
      ∑ y : V p n, ∑ ξ : V p n, f y * e p (dot (x - y) ξ) = f x * (p : ℂ) ^ n := by
    have hcongr :
        ∑ y : V p n, ∑ ξ : V p n, f y * e p (dot (x - y) ξ) =
          ∑ y : V p n, if y = x then f y * (p : ℂ) ^ n else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum, sum_e_dot (x - y)]
      by_cases hyx : y = x
      · subst hyx; simp
      · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
        simp only [hyx, hne, ite_false, mul_zero]
    rw [hcongr, Finset.sum_ite_eq']; simp
  rw [hinner]
  field_simp [hN]

lemma parseval_V (f : V p n → ℂ) :
    ∑ ξ : V p n, ‖F_fn f ξ‖ ^ 2 = ((p : ℝ) ^ n)⁻¹ * ∑ x : V p n, ‖f x‖ ^ 2 := by
  let S_dot : SymBilin p (V p n) :=
    { B := dot
      map_add_left := dot_add_left
      smul_left := fun c x y => dot_smul_left x y c
      symm := dot_comm
      nondeg := fun x hx => by
        have hex : ∃ i : Fin n, x i ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hx; ext i; exact hall i
        rcases hex with ⟨i, hi⟩
        refine ⟨Pi.single i 1, ?_⟩
        simp [dot, Pi.single_apply, hi] }
  have h := parseval_R S_dot f
  have hF : ghat S_dot f = F_fn f := by
    ext ξ; simp [ghat, F_fn, avgRC, S_dot]
  rw [hF] at h
  simpa [avgRR, card_V_real] using h

lemma parseval_W_fn (hp5 : 5 ≤ p) (f : V p n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (m : V p n) :
    ∑ ξ : V p n, ‖W_fn f m ξ‖ ^ 2 ≤ 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  let g : V p n → ℂ := fun y => f ((2 : ℕ) • m - (m - (2 : ZMod p)⁻¹ • y)) *
    star (f (m - (2 : ZMod p)⁻¹ • y))
  have hW_eq : ∀ ξ : V p n, W_fn f m ξ = F_fn g ξ := by
    intro ξ
    simp only [W_fn, F_fn]
    refine congrArg (((p : ℂ) ^ n)⁻¹ * ·) ?_
    let eqv : V p n ≃ V p n :=
      { toFun := fun x => (-2 : ZMod p) • (x - m)
        invFun := fun y => m - (2 : ZMod p)⁻¹ • y
        left_inv := fun x => by
          dsimp only
          rw [neg_smul, smul_neg, sub_neg_eq_add, smul_smul, inv_mul_cancel₀ h2, one_smul]
          abel
        right_inv := fun y => by
          dsimp only
          have : m - (2 : ZMod p)⁻¹ • y - m = -((2 : ZMod p)⁻¹ • y) := by abel
          rw [this, smul_neg, neg_smul, neg_neg, smul_smul, mul_inv_cancel₀ h2, one_smul] }
    exact Fintype.sum_equiv eqv _ _ fun x => by
      simp only [eqv, Equiv.coe_fn_mk, g]
      have hinv : m - (2 : ZMod p)⁻¹ • ((-2 : ZMod p) • (x - m)) = x := by
        rw [neg_smul, smul_neg, sub_neg_eq_add, smul_smul, inv_mul_cancel₀ h2, one_smul]; abel
      rw [hinv]
      have hd : 2 * dot ξ (x - m) = -dot ξ ((-2 : ZMod p) • (x - m)) := by
        rw [dot_smul_right]; ring
      rw [hd]
  simp_rw [hW_eq]
  rw [parseval_V g]
  have hN : (0 : ℝ) < (p : ℝ) ^ n := p_pow_pos
  have hsum : ∑ y : V p n, ‖g y‖ ^ 2 ≤ (p : ℝ) ^ n := by
    calc
      ∑ y : V p n, ‖g y‖ ^ 2 ≤ ∑ _ : V p n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have hg1 : ‖g y‖ ≤ 1 := by
          simp only [g, norm_mul, norm_star]
          calc
            ‖f _‖ * ‖f _‖ ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have h0 := norm_nonneg (g y)
        nlinarith
      _ = (p : ℝ) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_V_real]
  calc
    ((p : ℝ) ^ n)⁻¹ * ∑ y : V p n, ‖g y‖ ^ 2 ≤ ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hN))
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hN)

lemma W_fn_fourier_V (f : V p n → ℂ) (m ξ : V p n) :
    W_fn f m ξ = ∑ η : V p n, F_fn f (ξ + η) * star (F_fn f (ξ - η)) * e p (2 * dot η m) := by
  have hN : ((p : ℂ) ^ n) ≠ 0 := p_pow_ne_zero_C
  simp only [W_fn]
  have hexp : ∀ x : V p n,
      f ((2 : ℕ) • m - x) * star (f x) * e p (2 * dot ξ (x - m)) =
        ∑ α : V p n, ∑ β : V p n,
          F_fn f α * star (F_fn f β) * e p (2 * dot (α - ξ) m) *
          e p (dot ((2 : ZMod p) • ξ - α - β) x) := by
    intro x
    conv_lhs => rw [← fourier_inv_V f ((2 : ℕ) • m - x), ← fourier_inv_V f x]
    rw [star_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [star_mul', ← e_neg]
    have hd : dot α ((2 : ℕ) • m - x) + (-dot β x) + 2 * dot ξ (x - m) =
        2 * dot (α - ξ) m + dot ((2 : ZMod p) • ξ - α - β) x := by
      rw [dot_sub_right, two_nsmul_eq_smul p, dot_smul_right, dot_sub_right,
        dot_sub_left, dot_sub_left, dot_sub_left, dot_smul_left]
      ring
    calc
      F_fn f α * e p (dot α ((2 : ℕ) • m - x)) * (star (F_fn f β) * e p (-dot β x)) *
          e p (2 * dot ξ (x - m))
          = F_fn f α * star (F_fn f β) *
              (e p (dot α ((2 : ℕ) • m - x)) * e p (-dot β x) * e p (2 * dot ξ (x - m))) := by ring
      _ = F_fn f α * star (F_fn f β) *
              (e p (2 * dot (α - ξ) m) * e p (dot ((2 : ZMod p) • ξ - α - β) x)) := by
            rw [← e_add, ← e_add, hd, e_add]
      _ = _ := by ring
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hα : ∀ α : V p n,
      ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, ∑ β : V p n,
        F_fn f α * star (F_fn f β) * e p (2 * dot (α - ξ) m) *
          e p (dot ((2 : ZMod p) • ξ - α - β) x) =
      F_fn f α * star (F_fn f ((2 : ZMod p) • ξ - α)) * e p (2 * dot (α - ξ) m) := by
    intro α
    rw [Finset.sum_comm]
    have hcongr :
        ∑ β : V p n, ∑ x : V p n,
          F_fn f α * star (F_fn f β) * e p (2 * dot (α - ξ) m) *
            e p (dot ((2 : ZMod p) • ξ - α - β) x) =
        ∑ β : V p n, if β = (2 : ZMod p) • ξ - α then
          F_fn f α * star (F_fn f β) * e p (2 * dot (α - ξ) m) * (p : ℂ) ^ n else 0 := by
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← Finset.mul_sum, sum_e_dot ((2 : ZMod p) • ξ - α - β)]
      by_cases hβ : β = (2 : ZMod p) • ξ - α
      · subst hβ; simp
      · have hne : (2 : ZMod p) • ξ - α - β ≠ 0 := by
          intro h0; apply hβ
          exact (sub_eq_zero.mp h0).symm
        simp only [hβ, hne, ite_false, mul_zero]
    rw [hcongr, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    field_simp [hN]
  simp_rw [hα]
  exact (Fintype.sum_equiv (Equiv.addLeft ξ) _ _ fun η => by
    change F_fn f (ξ + η) * star (F_fn f (ξ - η)) * e p (2 * dot η m) =
      F_fn f (ξ + η) * star (F_fn f ((2 : ZMod p) • ξ - (ξ + η))) * e p (2 * dot (ξ + η - ξ) m)
    have h1 : ξ + η - ξ = η := by abel
    have h2' : (2 : ZMod p) • ξ - (ξ + η) = ξ - η := by
      rw [← two_nsmul_eq_smul p, two_nsmul]; abel
    rw [h1, h2']).symm

/-! ### Quotient Structure for a Symmetric Linear Map D -/

def secD (D : V p n →ₗ[ZMod p] V p n) (y : LinearMap.range D) : V p n :=
  Classical.choose y.2

lemma D_secD (D : V p n →ₗ[ZMod p] V p n) (y : LinearMap.range D) :
    D (secD D y) = y.1 :=
  Classical.choose_spec y.2

def equivRK (D : V p n →ₗ[ZMod p] V p n) :
    (LinearMap.range D) × (LinearMap.ker D) ≃ V p n where
  toFun := fun q => secD D q.1 + q.2.1
  invFun := fun v =>
    (⟨D v, ⟨v, rfl⟩⟩,
     ⟨v - secD D ⟨D v, ⟨v, rfl⟩⟩, by
       rw [LinearMap.mem_ker, map_sub, D_secD, sub_self]⟩)
  left_inv := fun q => by
    dsimp only
    have hDq : D (secD D q.1 + q.2.1) = q.1.1 := by
      rw [map_add, D_secD, LinearMap.mem_ker.mp q.2.2, add_zero]
    have h1 : (⟨D (secD D q.1 + q.2.1), ⟨secD D q.1 + q.2.1, rfl⟩⟩ : LinearMap.range D) = q.1 :=
      Subtype.ext hDq
    refine Prod.ext h1 ?_
    apply Subtype.ext
    simp only [h1]
    abel
  right_inv := fun v => by dsimp only; abel

lemma card_range_mul_ker (D : V p n →ₗ[ZMod p] V p n) :
    Fintype.card (LinearMap.range D) * Fintype.card (LinearMap.ker D) = p ^ n := by
  have h := Fintype.card_congr (equivRK D)
  rw [Fintype.card_prod, card_V] at h
  exact h

lemma range_ker_orth {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x)
    (y : LinearMap.range D) (k : LinearMap.ker D) :
    dot y.1 k.1 = 0 := by
  rw [← D_secD D y, hDsym, LinearMap.mem_ker.mp k.2, dot_zero_left]

lemma sum_submodule {β : Type*} [AddCommMonoid β]
    (R : Submodule (ZMod p) (V p n)) [Fintype R] (f : V p n → β) :
    ∑ x ∈ Finset.univ.filter (fun a : V p n => a ∈ R), f x = ∑ x : R, f x.1 := by
  refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
    (fun _ _ => rfl)

lemma ker_perp_iff_mem_range {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x) (α : V p n) :
    (∀ k : LinearMap.ker D, dot α k.1 = 0) ↔ α ∈ LinearMap.range D := by
  let R := LinearMap.range D
  let K := LinearMap.ker D
  let Kperp : Finset (V p n) := Finset.univ.filter (fun β => ∀ k : K, dot β k.1 = 0)
  let Rfin : Finset (V p n) := Finset.univ.filter (fun β => β ∈ R)
  have hsub : Rfin ⊆ Kperp := by
    intro β hβ
    rw [Finset.mem_filter] at hβ ⊢
    exact ⟨Finset.mem_univ _, fun k => range_ker_orth hDsym ⟨β, hβ.2⟩ k⟩
  have hRfin_card : Rfin.card = Fintype.card R := by
    rw [Fintype.card_subtype]
  have hsum_orth : ∀ β : V p n, ∑ k : K, e p (dot β k.1) =
      if β ∈ Kperp then (Fintype.card K : ℂ) else 0 := by
    intro β
    by_cases hβ : β ∈ Kperp
    · simp only [hβ, ite_true]
      have hall := (Finset.mem_filter.mp hβ).2
      simp [hall]
    · simp only [hβ, ite_false]
      let Lβ : K →+ ZMod p :=
        { toFun := fun k => dot β k.1
          map_zero' := dot_zero_right β
          map_add' := fun k₁ k₂ => dot_add_right β k₁.1 k₂.1 }
      have hLβ : Lβ ≠ 0 := by
        intro h0
        apply hβ
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun k => ?_⟩
        have hLk : Lβ k = 0 := by rw [h0]; rfl
        exact hLk
      change ∑ k : K, e p (Lβ k) = 0
      exact sum_e_addHom hLβ
  have hKperp_card : Kperp.card * Fintype.card K = p ^ n := by
    have hC : (Kperp.card : ℂ) * (Fintype.card K : ℂ) = (p : ℂ) ^ n := by
      calc
        (Kperp.card : ℂ) * (Fintype.card K : ℂ)
            = ∑ β : V p n, if β ∈ Kperp then (Fintype.card K : ℂ) else 0 := by
              simp [Finset.sum_ite_mem]
        _ = ∑ β : V p n, ∑ k : K, e p (dot β k.1) :=
              Finset.sum_congr rfl fun β _ => (hsum_orth β).symm
        _ = ∑ k : K, ∑ β : V p n, e p (dot k.1 β) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun β _ => by rw [dot_comm]
        _ = ∑ k : K, if k = (0 : K) then (p : ℂ) ^ n else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [sum_e_dot k.1]
              by_cases hk : k = 0
              · subst hk; simp
              · have hne : k.1 ≠ 0 := fun h0 => hk (Subtype.ext h0)
                simp only [hk, hne, ite_false]
        _ = (p : ℂ) ^ n := by rw [Finset.sum_ite_eq']; simp
    exact_mod_cast hC
  have hcard_eq : Rfin.card = Kperp.card := by
    have h1 : Rfin.card * Fintype.card K = Kperp.card * Fintype.card K := by
      rw [hRfin_card, card_range_mul_ker D, hKperp_card]
    exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := K)) h1
  have hfin_eq : Rfin = Kperp := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  have hm : α ∈ Kperp ↔ α ∈ Rfin := by rw [hfin_eq]
  simp only [Kperp, Rfin, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  exact hm

def BinvD (D : V p n →ₗ[ZMod p] V p n) (y ξ : LinearMap.range D) : ZMod p :=
  dot y.1 (secD D ξ)

lemma BinvD_eq_dot {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x)
    (y : LinearMap.range D) (v : V p n) (ξ : LinearMap.range D) (hv : D v = ξ.1) :
    BinvD D y ξ = dot y.1 v := by
  have hk : v - secD D ξ ∈ LinearMap.ker D := by
    rw [LinearMap.mem_ker, map_sub, hv, D_secD, sub_self]
  have horth := range_ker_orth hDsym y ⟨v - secD D ξ, hk⟩
  rw [dot_sub_right] at horth
  simp only [BinvD]
  linear_combination -horth

lemma BinvD_symm {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x) (y ξ : LinearMap.range D) :
    BinvD D y ξ = BinvD D ξ y := by
  simp only [BinvD]
  rw [← D_secD D y, hDsym, D_secD D ξ]

def symBilinD {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x) : SymBilin p (LinearMap.range D) where
  B := BinvD D
  map_add_left := fun x y z => dot_add_left x.1 y.1 (secD D z)
  smul_left := fun c x y => dot_smul_left x.1 (secD D y) c
  symm := BinvD_symm hDsym
  nondeg := fun ξ hξ => by
    have hne : ξ.1 ≠ 0 := fun h0 => hξ (Subtype.ext h0)
    have hex : ∃ i : Fin n, ξ.1 i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne; ext i; exact hall i
    rcases hex with ⟨i, hi⟩
    let v : V p n := Pi.single i 1
    let y : LinearMap.range D := ⟨D v, ⟨v, rfl⟩⟩
    refine ⟨y, ?_⟩
    rw [BinvD_eq_dot hDsym ξ v y rfl]
    simpa [dot, v, Pi.single_apply] using hi

/-! ### Kernel Averaging and Quotient Function G -/

def kerAvg (D : V p n →ₗ[ZMod p] V p n) (f : V p n → ℂ) (x : V p n) : ℂ :=
  (Fintype.card (LinearMap.ker D) : ℂ)⁻¹ * ∑ k : LinearMap.ker D, f (x + k.1)

lemma norm_kerAvg_le (D : V p n →ₗ[ZMod p] V p n) {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (x : V p n) : ‖kerAvg D f x‖ ≤ 1 := by
  have hK_pos : (0 : ℝ) < (Fintype.card (LinearMap.ker D) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := LinearMap.ker D)
  simp only [kerAvg, norm_mul, norm_inv, Complex.norm_natCast]
  have hs : ‖∑ k : LinearMap.ker D, f (x + k.1)‖ ≤ (Fintype.card (LinearMap.ker D) : ℝ) := by
    calc
      ‖∑ k : LinearMap.ker D, f (x + k.1)‖ ≤ ∑ k : LinearMap.ker D, ‖f (x + k.1)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ : LinearMap.ker D, (1 : ℝ) := Finset.sum_le_sum fun k _ => hf _
      _ = (Fintype.card (LinearMap.ker D) : ℝ) := by simp
  calc
    (Fintype.card (LinearMap.ker D) : ℝ)⁻¹ * ‖∑ k : LinearMap.ker D, f (x + k.1)‖
        ≤ (Fintype.card (LinearMap.ker D) : ℝ)⁻¹ * (Fintype.card (LinearMap.ker D) : ℝ) :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (le_of_lt hK_pos))
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hK_pos)

lemma F_fn_kerAvg {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x) (f : V p n → ℂ) (α : V p n) :
    F_fn (kerAvg D f) α = if α ∈ LinearMap.range D then F_fn f α else 0 := by
  have hK_ne_C : (Fintype.card (LinearMap.ker D) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := LinearMap.ker D)
  have hcalc : F_fn (kerAvg D f) α =
      ((Fintype.card (LinearMap.ker D) : ℂ)⁻¹ *
        ∑ k : LinearMap.ker D, e p (dot α k.1)) * F_fn f α := by
    simp only [F_fn, kerAvg]
    have h1 : ∀ x : V p n,
        ((Fintype.card (LinearMap.ker D) : ℂ)⁻¹ *
          ∑ k : LinearMap.ker D, f (x + k.1)) * e p (-dot α x) =
        (Fintype.card (LinearMap.ker D) : ℂ)⁻¹ *
          ∑ k : LinearMap.ker D, f (x + k.1) * e p (-dot α x) := fun x => by
      rw [mul_assoc, Finset.sum_mul]
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hshift : ∀ k : LinearMap.ker D,
        ∑ x : V p n, f (x + k.1) * e p (-dot α x) =
        e p (dot α k.1) * ∑ y : V p n, f y * e p (-dot α y) := fun k => by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.addRight k.1) _ _ fun x => by
        change f (x + k.1) * e p (-dot α x) =
          e p (dot α k.1) * (f (x + k.1) * e p (-dot α (x + k.1)))
        rw [dot_add_right]
        have hd : dot α k.1 + -(dot α x + dot α k.1) = -dot α x := by ring
        calc
          f (x + k.1) * e p (-dot α x)
              = f (x + k.1) * (e p (dot α k.1) * e p (-(dot α x + dot α k.1))) := by
                rw [← e_add, hd]
          _ = _ := by ring
    simp_rw [hshift]
    rw [← Finset.sum_mul]
    ring
  rw [hcalc]
  by_cases hα : α ∈ LinearMap.range D
  · simp only [hα, ite_true]
    have hall : ∀ k : LinearMap.ker D, dot α k.1 = 0 := (ker_perp_iff_mem_range hDsym α).mpr hα
    have hs : ∑ k : LinearMap.ker D, e p (dot α k.1) = (Fintype.card (LinearMap.ker D) : ℂ) := by
      simp [hall]
    rw [hs, inv_mul_cancel₀ hK_ne_C, one_mul]
  · simp only [hα, ite_false]
    have hnotall : ¬ ∀ k : LinearMap.ker D, dot α k.1 = 0 :=
      fun hall => hα ((ker_perp_iff_mem_range hDsym α).mp hall)
    let Lα : LinearMap.ker D →+ ZMod p :=
      { toFun := fun k => dot α k.1
        map_zero' := dot_zero_right α
        map_add' := fun k₁ k₂ => dot_add_right α k₁.1 k₂.1 }
    have hLα : Lα ≠ 0 := by
      intro h0
      apply hnotall
      intro k
      have hLk : Lα k = 0 := by rw [h0]; rfl
      exact hLk
    have hs : ∑ k : LinearMap.ker D, e p (dot α k.1) = 0 := by
      change ∑ k : LinearMap.ker D, e p (Lα k) = 0
      exact sum_e_addHom hLα
    rw [hs, mul_zero, zero_mul]

lemma corr_kerAvg {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x) (f : V p n → ℂ) :
    ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, kerAvg D f x * e p (-(dot (D x) x / 2)) =
    ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, f x * e p (-(dot (D x) x / 2)) := by
  have hK_ne_C : (Fintype.card (LinearMap.ker D) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := LinearMap.ker D)
  have hq_inv : ∀ (x : V p n) (k : LinearMap.ker D),
      dot (D (x + k.1)) (x + k.1) = dot (D x) x := fun x k => by
    have hDk : D k.1 = 0 := LinearMap.mem_ker.mp k.2
    rw [map_add, hDk, add_zero, dot_add_right, hDsym x k.1, hDk, dot_zero_left, add_zero]
  simp only [kerAvg]
  have h1 : ∀ x : V p n,
      ((Fintype.card (LinearMap.ker D) : ℂ)⁻¹ *
        ∑ k : LinearMap.ker D, f (x + k.1)) * e p (-(dot (D x) x / 2)) =
      (Fintype.card (LinearMap.ker D) : ℂ)⁻¹ * ∑ k : LinearMap.ker D,
        f (x + k.1) * e p (-(dot (D (x + k.1)) (x + k.1) / 2)) := fun x => by
    rw [mul_assoc, Finset.sum_mul]
    exact congrArg ((Fintype.card (LinearMap.ker D) : ℂ)⁻¹ * ·)
      (Finset.sum_congr rfl fun k _ => by rw [hq_inv x k])
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hshift : ∀ k : LinearMap.ker D,
      ∑ x : V p n, f (x + k.1) * e p (-(dot (D (x + k.1)) (x + k.1) / 2)) =
      ∑ y : V p n, f y * e p (-(dot (D y) y / 2)) := fun k =>
    Fintype.sum_equiv (Equiv.addRight k.1) _ _ (fun _ => rfl)
  simp_rw [hshift]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hK_ne_C]

def G_fn (D : V p n →ₗ[ZMod p] V p n) (f : V p n → ℂ) (ξ : LinearMap.range D) : ℂ :=
  ((Real.sqrt (Fintype.card (LinearMap.range D) : ℝ) : ℝ) : ℂ) *
    F_fn (kerAvg D f) ξ.1 * e p (BinvD D ξ ξ / 2)

lemma norm_G_fn {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x) (f : V p n → ℂ) (ξ : LinearMap.range D) :
    ‖G_fn D f ξ‖ = Real.sqrt (Fintype.card (LinearMap.range D) : ℝ) * ‖F_fn f ξ.1‖ := by
  simp only [G_fn, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), norm_e, mul_one, F_fn_kerAvg hDsym, ξ.2, ite_true]

lemma avgRR_G_fn_sq_le_one {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x) {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    avgRR (fun ξ : LinearMap.range D => ‖G_fn D f ξ‖ ^ 2) ≤ 1 := by
  have hM_pos : (0 : ℝ) < (Fintype.card (LinearMap.range D) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := LinearMap.range D)
  have hN_pos : (0 : ℝ) < (p : ℝ) ^ n := p_pow_pos
  have hsumG : avgRR (fun ξ : LinearMap.range D => ‖G_fn D f ξ‖ ^ 2) =
      ∑ ξ : V p n, ‖F_fn (kerAvg D f) ξ‖ ^ 2 := by
    have h1 : avgRR (fun ξ : LinearMap.range D => ‖G_fn D f ξ‖ ^ 2) =
        ∑ ξ : LinearMap.range D, ‖F_fn (kerAvg D f) ξ.1‖ ^ 2 := by
      simp only [avgRR, G_fn]
      have hterm : ∀ ξ : LinearMap.range D,
          ‖((Real.sqrt (Fintype.card (LinearMap.range D) : ℝ) : ℝ) : ℂ) *
              F_fn (kerAvg D f) ξ.1 * e p (BinvD D ξ ξ / 2)‖ ^ 2 =
          (Fintype.card (LinearMap.range D) : ℝ) * ‖F_fn (kerAvg D f) ξ.1‖ ^ 2 := fun ξ => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), norm_e, mul_one, mul_pow,
          Real.sq_sqrt (le_of_lt hM_pos)]
      simp_rw [hterm]
      rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hM_pos), one_mul]
    rw [h1]
    have h2 : ∑ ξ : V p n, ‖F_fn (kerAvg D f) ξ‖ ^ 2 =
        ∑ ξ : V p n, if ξ ∈ LinearMap.range D then ‖F_fn (kerAvg D f) ξ‖ ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      by_cases hξ : ξ ∈ LinearMap.range D
      · simp only [hξ, ite_true]
      · simp only [hξ, ite_false, F_fn_kerAvg hDsym f ξ, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0)]
    rw [h2, ← Finset.sum_filter, sum_submodule (LinearMap.range D)]
  rw [hsumG, parseval_V (kerAvg D f)]
  have hsum_h : ∑ x : V p n, ‖kerAvg D f x‖ ^ 2 ≤ (p : ℝ) ^ n := by
    calc
      ∑ x : V p n, ‖kerAvg D f x‖ ^ 2 ≤ ∑ _ : V p n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h0 := norm_nonneg (kerAvg D f x)
        have h1 := norm_kerAvg_le D hf x
        nlinarith
      _ = (p : ℝ) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_V_real]
  calc
    ((p : ℝ) ^ n)⁻¹ * ∑ x : V p n, ‖kerAvg D f x‖ ^ 2 ≤ ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hsum_h (inv_nonneg.mpr (le_of_lt hN_pos))
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hN_pos)

lemma gauss_sum_norm_sq (hp5 : 5 ≤ p) {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x) :
    ‖((p : ℂ) ^ n)⁻¹ * ∑ z : V p n, e p (-(dot (D z) z / 2))‖ ^ 2 =
      (Fintype.card (LinearMap.range D) : ℝ)⁻¹ := by
  let R := LinearMap.range D
  let K := LinearMap.ker D
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h2mul : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
  have hM_ne_C : (Fintype.card R : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := R)
  have hK_ne_C : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
  let γ : ℂ := ((p : ℂ) ^ n)⁻¹ * ∑ z : V p n, e p (-(dot (D z) z / 2))
  have hC : γ * star γ = (((Fintype.card R : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp only [γ]
    have hstarN : star (((p : ℂ) ^ n)⁻¹) = ((p : ℂ) ^ n)⁻¹ := by simp
    rw [star_mul', hstarN, star_sum]
    have hprod :
        (∑ x : V p n, e p (-(dot (D x) x / 2))) *
          (∑ z : V p n, star (e p (-(dot (D z) z / 2)))) =
        ∑ z : V p n, ∑ x : V p n, e p (-(dot (D x) x / 2) + dot (D z) z / 2) := by
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [← e_neg, neg_neg, ← e_add]
    have h1 :
        (((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, e p (-(dot (D x) x / 2))) *
          (((p : ℂ) ^ n)⁻¹ * ∑ z : V p n, star (e p (-(dot (D z) z / 2)))) =
        ((p : ℂ) ^ n)⁻¹ * (((p : ℂ) ^ n)⁻¹ *
          ∑ z : V p n, ∑ x : V p n, e p (-(dot (D x) x / 2) + dot (D z) z / 2)) := by
      rw [← hprod]; ring
    have h2' :
        ∑ z : V p n, ∑ x : V p n, e p (-(dot (D x) x / 2) + dot (D z) z / 2) =
        ∑ w : V p n, e p (-(dot (D w) w / 2)) * ∑ z : V p n, e p (dot (-(D w)) z) := by
      have hsh : ∀ z : V p n,
          ∑ x : V p n, e p (-(dot (D x) x / 2) + dot (D z) z / 2) =
          ∑ w : V p n, e p (-(dot (D w) w / 2)) * e p (dot (-(D w)) z) := fun z =>
        (Fintype.sum_equiv (Equiv.addLeft z) _ _ fun w => by
          change e p (-(dot (D w) w / 2)) * e p (dot (-(D w)) z) =
            e p (-(dot (D (z + w)) (z + w) / 2) + dot (D z) z / 2)
          rw [← e_add]
          refine congrArg (e p) ?_
          rw [map_add, dot_add_left, dot_add_right, dot_add_right, hDsym z w, dot_neg_left]
          have hdiv : ∀ a : ZMod p, a / 2 = a * (2 : ZMod p)⁻¹ := fun _ => rfl
          simp only [hdiv]
          linear_combination (dot (D w) z) * h2mul).symm
      simp_rw [hsh]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => by rw [← Finset.mul_sum]
    have h3 :
        ∑ w : V p n, e p (-(dot (D w) w / 2)) * ∑ z : V p n, e p (dot (-(D w)) z) =
          (Fintype.card K : ℂ) * (p : ℂ) ^ n := by
      have hcongr :
          ∑ w : V p n, e p (-(dot (D w) w / 2)) * ∑ z : V p n, e p (dot (-(D w)) z) =
            ∑ w : V p n, if w ∈ K then (p : ℂ) ^ n else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [sum_e_dot (-(D w))]
        by_cases hw : w ∈ K
        · have hDw : D w = 0 := LinearMap.mem_ker.mp hw
          simp [hw, hDw, dot_zero_left]
        · have hne : -(D w) ≠ 0 := fun h0 => hw (LinearMap.mem_ker.mpr (neg_eq_zero.mp h0))
          simp only [hw, hne, ite_false, mul_zero]
      rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun w : V p n => w ∈ K)).card = Fintype.card K := by
        rw [Fintype.card_subtype]
      rw [hcard]
    rw [h1, h2', h3]
    have hcardC : (Fintype.card R : ℂ) * (Fintype.card K : ℂ) = (p : ℂ) ^ n := by
      exact_mod_cast card_range_mul_ker D
    push_cast
    rw [← hcardC]
    field_simp [hM_ne_C, hK_ne_C]
  have hre := congrArg Complex.re hC
  rw [mul_star_self_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

lemma corr_kerAvg_eq_G_fn (hp5 : 5 ≤ p) {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x) (f : V p n → ℂ) :
    ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, kerAvg D f x * e p (-(dot (D x) x / 2)) =
      (((p : ℂ) ^ n)⁻¹ * ∑ z : V p n, e p (-(dot (D z) z / 2))) *
        ((Real.sqrt (Fintype.card (LinearMap.range D) : ℝ) : ℝ) : ℂ) *
        avgRC (G_fn D f) := by
  let R := LinearMap.range D
  let h := kerAvg D f
  let γ : ℂ := ((p : ℂ) ^ n)⁻¹ * ∑ z : V p n, e p (-(dot (D z) z / 2))
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h2mul : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
  have hM_pos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos (α := R)
  have hM_ne_C : (Fintype.card R : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := R)
  have h1 :
      ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, h x * e p (-(dot (D x) x / 2)) =
        ∑ ξ : R, F_fn h ξ.1 * (((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, e p (dot ξ.1 x - dot (D x) x / 2)) := by
    have hexp : ∀ x : V p n,
        h x * e p (-(dot (D x) x / 2)) =
          ∑ ξ : R, F_fn h ξ.1 * e p (dot ξ.1 x - dot (D x) x / 2) := fun x => by
      conv_lhs => rw [← fourier_inv_V h x]
      have hsub : ∑ α : V p n, F_fn h α * e p (dot α x) =
          ∑ ξ : R, F_fn h ξ.1 * e p (dot ξ.1 x) := by
        have hite : ∑ α : V p n, F_fn h α * e p (dot α x) =
            ∑ α : V p n, if α ∈ LinearMap.range D then F_fn h α * e p (dot α x) else 0 := by
          refine Finset.sum_congr rfl fun α _ => ?_
          by_cases hα : α ∈ LinearMap.range D
          · simp only [hα, ite_true]
          · simp only [hα, ite_false, h, F_fn_kerAvg hDsym f α, zero_mul]
        rw [hite, ← Finset.sum_filter, sum_submodule (LinearMap.range D)]
      rw [hsub, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ξ _ => by rw [mul_assoc, ← e_add, sub_eq_add_neg]
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => by rw [← Finset.mul_sum]; ring
  have h2' : ∀ ξ : R,
      ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, e p (dot ξ.1 x - dot (D x) x / 2) =
        e p (BinvD D ξ ξ / 2) * γ := fun ξ => by
    simp only [γ]
    have hsh := (Fintype.sum_equiv (Equiv.addRight (secD D ξ))
      (fun z : V p n => e p (BinvD D ξ ξ / 2) * e p (-(dot (D z) z / 2)))
      (fun x : V p n => e p (dot ξ.1 x - dot (D x) x / 2))
      fun z => by
        change e p (BinvD D ξ ξ / 2) * e p (-(dot (D z) z / 2)) =
          e p (dot ξ.1 (z + secD D ξ) - dot (D (z + secD D ξ)) (z + secD D ξ) / 2)
        rw [← e_add]
        refine congrArg (e p) ?_
        simp only [BinvD]
        rw [map_add, D_secD, dot_add_left, dot_add_right, dot_add_right,
          hDsym z (secD D ξ), D_secD]
        have hdiv : ∀ a : ZMod p, a / 2 = a * (2 : ZMod p)⁻¹ := fun _ => rfl
        simp only [hdiv]
        linear_combination (dot ξ.1 z + dot ξ.1 (secD D ξ)) * h2mul).symm
    rw [hsh, ← Finset.mul_sum]; ring
  rw [h1]
  simp_rw [h2']
  simp only [avgRC, G_fn]
  have hsqM : ((Real.sqrt (Fintype.card R : ℝ) : ℝ) : ℂ) *
      ((Real.sqrt (Fintype.card R : ℝ) : ℝ) : ℂ) = (Fintype.card R : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hM_pos)]
    simp
  have hpull :
      ∑ ξ : R, ((Real.sqrt (Fintype.card R : ℝ) : ℝ) : ℂ) * F_fn h ξ.1 * e p (BinvD D ξ ξ / 2) =
      ((Real.sqrt (Fintype.card R : ℝ) : ℝ) : ℂ) * ∑ ξ : R, F_fn h ξ.1 * e p (BinvD D ξ ξ / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => by ring
  have hlhs :
      ∑ ξ : R, F_fn h ξ.1 * (e p (BinvD D ξ ξ / 2) * γ) =
      γ * ∑ ξ : R, F_fn h ξ.1 * e p (BinvD D ξ ξ / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => by ring
  rw [hlhs, hpull]
  have hcancel :
      ((Real.sqrt (Fintype.card R : ℝ) : ℝ) : ℂ) *
        ((Fintype.card R : ℂ)⁻¹ * ((Real.sqrt (Fintype.card R : ℝ) : ℝ) : ℂ)) = 1 := by
    calc
      ((Real.sqrt (Fintype.card R : ℝ) : ℝ) : ℂ) *
          ((Fintype.card R : ℂ)⁻¹ * ((Real.sqrt (Fintype.card R : ℝ) : ℝ) : ℂ))
          = (((Real.sqrt (Fintype.card R : ℝ) : ℝ) : ℂ) *
              ((Real.sqrt (Fintype.card R : ℝ) : ℝ) : ℂ)) * (Fintype.card R : ℂ)⁻¹ := by ring
      _ = (Fintype.card R : ℂ) * (Fintype.card R : ℂ)⁻¹ := by rw [hsqM]
      _ = 1 := mul_inv_cancel₀ hM_ne_C
  calc
    γ * ∑ ξ : R, F_fn h ξ.1 * e p (BinvD D ξ ξ / 2)
        = γ * (1 * ∑ ξ : R, F_fn h ξ.1 * e p (BinvD D ξ ξ / 2)) := by rw [one_mul]
    _ = γ * ((((Real.sqrt (Fintype.card R : ℝ) : ℝ) : ℂ) *
          ((Fintype.card R : ℂ)⁻¹ * ((Real.sqrt (Fintype.card R : ℝ) : ℝ) : ℂ))) *
          ∑ ξ : R, F_fn h ξ.1 * e p (BinvD D ξ ξ / 2)) := by rw [hcancel]
    _ = _ := by ring

lemma norm_avgRC_G_fn_ge (hp5 : 5 ≤ p) {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x) (f : V p n → ℂ) (t : ℝ)
    (ht_hyp : t ≤ ‖((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, f x * e p (-(dot (D x) x / 2))‖) :
    t ≤ ‖avgRC (G_fn D f)‖ := by
  let R := LinearMap.range D
  have hM_pos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos (α := R)
  let γ : ℂ := ((p : ℂ) ^ n)⁻¹ * ∑ z : V p n, e p (-(dot (D z) z / 2))
  have hγ_norm : ‖γ‖ = (Real.sqrt (Fintype.card R : ℝ))⁻¹ := by
    have hsq : ‖γ‖ ^ 2 = ((Real.sqrt (Fintype.card R : ℝ))⁻¹) ^ 2 := by
      rw [gauss_sum_norm_sq hp5 hDsym, inv_pow, Real.sq_sqrt (le_of_lt hM_pos)]
    have h0 : 0 ≤ ‖γ‖ := norm_nonneg _
    have h0' : 0 ≤ (Real.sqrt (Fintype.card R : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    nlinarith
  rw [← corr_kerAvg hDsym f, corr_kerAvg_eq_G_fn hp5 hDsym f] at ht_hyp
  rw [norm_mul, norm_mul, hγ_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hM_pos)), one_mul] at ht_hyp
  exact ht_hyp

lemma BinvD_quad_ident (hp5 : 5 ≤ p) {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x) (y ξ η : LinearMap.range D) :
    BinvD D (ξ + η) (ξ + η) / 2 + -(BinvD D (ξ - η) (ξ - η) / 2) +
      2 * BinvD D (y - ξ) η = 2 * BinvD D y η := by
  have h2mul : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_zmod hp5)
  let SB := symBilinD hDsym
  change SB.B (ξ + η) (ξ + η) / 2 + -(SB.B (ξ - η) (ξ - η) / 2) + 2 * SB.B (y - ξ) η =
    2 * SB.B y η
  rw [SB.map_add_left, SB.add_right, SB.add_right, SB.sub_left, SB.sub_right, SB.sub_right,
    SB.sub_left, SB.symm η ξ]
  have hdiv : ∀ a : ZMod p, a / 2 = a * (2 : ZMod p)⁻¹ := fun _ => rfl
  simp only [hdiv]
  linear_combination (2 * SB.B ξ η) * h2mul

lemma W_fn_kerAvg_fourier_range {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x) (f : V p n → ℂ)
    (y ξ : LinearMap.range D) :
    W_fn (kerAvg D f) (secD D y) ξ.1 =
      ∑ η : LinearMap.range D,
        F_fn (kerAvg D f) (ξ + η).1 * star (F_fn (kerAvg D f) (ξ - η).1) *
          e p (2 * BinvD D y η) := by
  let h := kerAvg D f
  rw [W_fn_fourier_V h (secD D y) ξ.1]
  have hite :
      ∑ η : V p n, F_fn h (ξ.1 + η) * star (F_fn h (ξ.1 - η)) * e p (2 * dot η (secD D y)) =
      ∑ η : V p n, if η ∈ LinearMap.range D then
        F_fn h (ξ.1 + η) * star (F_fn h (ξ.1 - η)) * e p (2 * dot η (secD D y)) else 0 := by
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases hη : η ∈ LinearMap.range D
    · simp only [hη, ite_true]
    · have hnotin : ξ.1 + η ∉ LinearMap.range D := fun hmem => hη (by
        have := (LinearMap.range D).sub_mem hmem ξ.2
        simpa using this)
      simp only [hη, ite_false, h, F_fn_kerAvg hDsym f (ξ.1 + η), hnotin, zero_mul]
  rw [hite, ← Finset.sum_filter, sum_submodule (LinearMap.range D)]
  exact Finset.sum_congr rfl fun η _ => by rw [BinvD_symm hDsym y η]; rfl

lemma W_fn_kerAvg_eq_wignerB (hp5 : 5 ≤ p) {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x) (f : V p n → ℂ)
    (y ξ : LinearMap.range D) :
    W_fn (kerAvg D f) (secD D y) ξ.1 = wignerB (symBilinD hDsym) (G_fn D f) ξ (ξ - y) := by
  have hM_pos : (0 : ℝ) < (Fintype.card (LinearMap.range D) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := LinearMap.range D)
  have hM_ne_C : (Fintype.card (LinearMap.range D) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := LinearMap.range D)
  rw [W_fn_kerAvg_fourier_range hDsym f y ξ]
  simp only [wignerB, avgRC]
  have heqv := Fintype.sum_equiv (Equiv.subLeft ξ)
    (fun η : LinearMap.range D =>
      G_fn D f (ξ + η) * star (G_fn D f (ξ - η)) * e p (2 * BinvD D (y - ξ) η))
    (fun x : LinearMap.range D =>
      G_fn D f ((2 : ℕ) • ξ - x) * star (G_fn D f x) * e p (2 * (symBilinD hDsym).B (ξ - y) (x - ξ)))
    fun η => by
      change G_fn D f (ξ + η) * star (G_fn D f (ξ - η)) * e p (2 * BinvD D (y - ξ) η) =
        G_fn D f ((2 : ℕ) • ξ - (ξ - η)) * star (G_fn D f (ξ - η)) *
        e p (2 * (symBilinD hDsym).B (ξ - y) (ξ - η - ξ))
      have h1 : (2 : ℕ) • ξ - (ξ - η) = ξ + η := by rw [two_nsmul]; abel
      have h2' : ξ - η - ξ = -η := by abel
      rw [h1, h2']
      have hneg : (symBilinD hDsym).B (ξ - y) (-η) = BinvD D (y - ξ) η := by
        change (symBilinD hDsym).B (ξ - y) (-η) = (symBilinD hDsym).B (y - ξ) η
        rw [(symBilinD hDsym).neg_right, ← (symBilinD hDsym).neg_left, neg_sub]
      rw [hneg]
  rw [← heqv, Finset.mul_sum]
  let sM : ℂ := ((Real.sqrt (Fintype.card (LinearMap.range D) : ℝ) : ℝ) : ℂ)
  have hsqM : sM * sM = (Fintype.card (LinearMap.range D) : ℂ) := by
    simp only [sM]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hM_pos)]
    simp
  have hstar_sM : star sM = sM := by simp [sM]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hG1 : G_fn D f (ξ + η) =
      sM * F_fn (kerAvg D f) (ξ + η).1 * e p (BinvD D (ξ + η) (ξ + η) / 2) := rfl
  have hG2 : star (G_fn D f (ξ - η)) =
      e p (-(BinvD D (ξ - η) (ξ - η) / 2)) * (star (F_fn (kerAvg D f) (ξ - η).1) * sM) := by
    change star (sM * F_fn (kerAvg D f) (ξ - η).1 * e p (BinvD D (ξ - η) (ξ - η) / 2)) = _
    rw [star_mul', star_mul', hstar_sM, ← e_neg]; ring
  rw [hG1, hG2]
  have hquad := BinvD_quad_ident hp5 hDsym y ξ η
  have hmul_inv : (Fintype.card (LinearMap.range D) : ℂ)⁻¹ * (sM * sM) = 1 := by
    rw [hsqM, inv_mul_cancel₀ hM_ne_C]
  calc
    F_fn (kerAvg D f) (ξ + η).1 * star (F_fn (kerAvg D f) (ξ - η).1) * e p (2 * BinvD D y η)
        = ((Fintype.card (LinearMap.range D) : ℂ)⁻¹ * (sM * sM)) *
            (F_fn (kerAvg D f) (ξ + η).1 * star (F_fn (kerAvg D f) (ξ - η).1) *
              e p (2 * BinvD D y η)) := by rw [hmul_inv, one_mul]
    _ = (Fintype.card (LinearMap.range D) : ℂ)⁻¹ *
          (sM * F_fn (kerAvg D f) (ξ + η).1 * e p (BinvD D (ξ + η) (ξ + η) / 2) *
            (e p (-(BinvD D (ξ - η) (ξ - η) / 2)) * (star (F_fn (kerAvg D f) (ξ - η).1) * sM)) *
            e p (2 * BinvD D (y - ξ) η)) := by
          rw [← hquad, e_add, e_add]; ring

lemma W_fn_kerAvg_fiber (hp5 : 5 ≤ p) {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x) (f : V p n → ℂ)
    (y ξ : LinearMap.range D) :
    W_fn (kerAvg D f) (secD D y) ξ.1 =
      (Fintype.card (LinearMap.ker D) : ℂ)⁻¹ *
        ∑ k : LinearMap.ker D, W_fn f (secD D y + k.1) ξ.1 := by
  let K := LinearMap.ker D
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h2mul : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
  have hK_ne_C : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
  have hstarK : star ((Fintype.card K : ℂ)⁻¹) = (Fintype.card K : ℂ)⁻¹ := by simp
  simp only [W_fn, kerAvg]
  have h1 :
      ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n,
        ((Fintype.card K : ℂ)⁻¹ * ∑ k₁ : K, f ((2 : ℕ) • secD D y - x + k₁.1)) *
        star ((Fintype.card K : ℂ)⁻¹ * ∑ k₂ : K, f (x + k₂.1)) *
        e p (2 * dot ξ.1 (x - secD D y)) =
      (Fintype.card K : ℂ)⁻¹ * ((Fintype.card K : ℂ)⁻¹ *
        ∑ k₂ : K, ∑ k₁ : K,
          ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n,
            f ((2 : ℕ) • secD D y - x + k₁.1) * star (f (x + k₂.1)) *
            e p (2 * dot ξ.1 (x - secD D y))) := by
    have hpt : ∀ x : V p n,
        ((Fintype.card K : ℂ)⁻¹ * ∑ k₁ : K, f ((2 : ℕ) • secD D y - x + k₁.1)) *
        star ((Fintype.card K : ℂ)⁻¹ * ∑ k₂ : K, f (x + k₂.1)) *
        e p (2 * dot ξ.1 (x - secD D y)) =
        (Fintype.card K : ℂ)⁻¹ * ((Fintype.card K : ℂ)⁻¹ *
          ∑ k₂ : K, ∑ k₁ : K,
            f ((2 : ℕ) • secD D y - x + k₁.1) * star (f (x + k₂.1)) *
            e p (2 * dot ξ.1 (x - secD D y))) := fun x => by
      rw [star_mul', hstarK, star_sum]
      have hprod :
          (∑ k₁ : K, f ((2 : ℕ) • secD D y - x + k₁.1)) *
            (∑ k₂ : K, star (f (x + k₂.1))) * e p (2 * dot ξ.1 (x - secD D y)) =
          ∑ k₂ : K, ∑ k₁ : K,
            f ((2 : ℕ) • secD D y - x + k₁.1) * star (f (x + k₂.1)) *
            e p (2 * dot ξ.1 (x - secD D y)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        have hstep : ∀ k₁ : K,
            f ((2 : ℕ) • secD D y - x + k₁.1) * (∑ k₂ : K, star (f (x + k₂.1))) *
              e p (2 * dot ξ.1 (x - secD D y)) =
            ∑ k₂ : K, f ((2 : ℕ) • secD D y - x + k₁.1) * star (f (x + k₂.1)) *
              e p (2 * dot ξ.1 (x - secD D y)) := fun k₁ => by
          rw [Finset.mul_sum, Finset.sum_mul]
        simp_rw [hstep]
        rw [Finset.sum_comm]
      rw [← hprod]; ring
    simp_rw [hpt]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have hswap2 :
        ∑ k₂ : K, ∑ x : V p n, ∑ k₁ : K,
          f ((2 : ℕ) • secD D y - x + k₁.1) * star (f (x + k₂.1)) *
          e p (2 * dot ξ.1 (x - secD D y)) =
        ∑ k₂ : K, ∑ k₁ : K, ∑ x : V p n,
          f ((2 : ℕ) • secD D y - x + k₁.1) * star (f (x + k₂.1)) *
          e p (2 * dot ξ.1 (x - secD D y)) :=
      Finset.sum_congr rfl fun k₂ _ => Finset.sum_comm
    rw [hswap2]
    have hpull :
        ∑ k₂ : K, ∑ k₁ : K, ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n,
          f ((2 : ℕ) • secD D y - x + k₁.1) * star (f (x + k₂.1)) *
          e p (2 * dot ξ.1 (x - secD D y)) =
        ((p : ℂ) ^ n)⁻¹ * ∑ k₂ : K, ∑ k₁ : K, ∑ x : V p n,
          f ((2 : ℕ) • secD D y - x + k₁.1) * star (f (x + k₂.1)) *
          e p (2 * dot ξ.1 (x - secD D y)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k₂ _ => (Finset.mul_sum _ _ _).symm
    rw [hpull]; ring
  rw [h1]
  have hinner : ∀ k₁ k₂ : K,
      ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n,
        f ((2 : ℕ) • secD D y - x + k₁.1) * star (f (x + k₂.1)) *
        e p (2 * dot ξ.1 (x - secD D y)) =
      ((p : ℂ) ^ n)⁻¹ * ∑ x' : V p n,
        f ((2 : ℕ) • (secD D y + ((2 : ZMod p)⁻¹ • (k₁ + k₂)).1) - x') * star (f x') *
        e p (2 * dot ξ.1 (x' - (secD D y + ((2 : ZMod p)⁻¹ • (k₁ + k₂)).1))) := by
    intro k₁ k₂
    refine congrArg (((p : ℂ) ^ n)⁻¹ * ·) ?_
    let kmid : K := (2 : ZMod p)⁻¹ • (k₁ + k₂)
    have hkmid : (2 : ℕ) • kmid.1 = k₁.1 + k₂.1 := by
      have : (2 : ℕ) • kmid = k₁ + k₂ := by
        simp only [kmid, two_nsmul_eq_smul p, smul_smul, h2mul, one_smul]
      exact congrArg Subtype.val this
    exact Fintype.sum_equiv (Equiv.addRight k₂.1) _ _ fun x => by
      change f ((2 : ℕ) • secD D y - x + k₁.1) * star (f (x + k₂.1)) *
          e p (2 * dot ξ.1 (x - secD D y)) =
        f ((2 : ℕ) • (secD D y + kmid.1) - (x + k₂.1)) * star (f (x + k₂.1)) *
          e p (2 * dot ξ.1 (x + k₂.1 - (secD D y + kmid.1)))
      have harg : (2 : ℕ) • (secD D y + kmid.1) - (x + k₂.1) =
          (2 : ℕ) • secD D y - x + k₁.1 := by
        rw [smul_add, hkmid]; abel
      have hdot : dot ξ.1 (x + k₂.1 - (secD D y + kmid.1)) = dot ξ.1 (x - secD D y) := by
        have : x + k₂.1 - (secD D y + kmid.1) = (x - secD D y) + (k₂.1 - kmid.1) := by abel
        rw [this, dot_add_right, dot_sub_right ξ.1 k₂.1 kmid.1, range_ker_orth hDsym ξ k₂,
          range_ker_orth hDsym ξ kmid, sub_self, add_zero]
      rw [harg, hdot]
  simp_rw [hinner]
  have hsum_k₁ : ∀ k₂ : K,
      ∑ k₁ : K, ((p : ℂ) ^ n)⁻¹ * ∑ x' : V p n,
        f ((2 : ℕ) • (secD D y + ((2 : ZMod p)⁻¹ • (k₁ + k₂)).1) - x') * star (f x') *
        e p (2 * dot ξ.1 (x' - (secD D y + ((2 : ZMod p)⁻¹ • (k₁ + k₂)).1))) =
      ∑ k : K, ((p : ℂ) ^ n)⁻¹ * ∑ x' : V p n,
        f ((2 : ℕ) • (secD D y + k.1) - x') * star (f x') *
        e p (2 * dot ξ.1 (x' - (secD D y + k.1))) := by
    intro k₂
    let eqvK : K ≃ K :=
      { toFun := fun k₁ => (2 : ZMod p)⁻¹ • (k₁ + k₂)
        invFun := fun k => (2 : ZMod p) • k - k₂
        left_inv := fun k₁ => by
          dsimp only
          rw [smul_smul, h2mul, one_smul, add_sub_cancel_right]
        right_inv := fun k => by
          dsimp only
          rw [sub_add_cancel, smul_smul, inv_mul_cancel₀ h2, one_smul] }
    exact Fintype.sum_equiv eqvK _ _ (fun _ => rfl)
  simp_rw [hsum_k₁]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc ((Fintype.card K : ℂ)⁻¹), mul_comm ((Fintype.card K : ℂ)⁻¹),
    ← mul_assoc, mul_assoc ((Fintype.card K : ℂ)⁻¹), inv_mul_cancel₀ hK_ne_C, mul_one]

lemma fiber_good_card (hp5 : 5 ≤ p) {D : V p n →ₗ[ZMod p] V p n}
    (hDsym : ∀ x y, dot (D x) y = dot (D y) x) {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (y ξ : LinearMap.range D) (hle : b ≤ ‖W_fn (kerAvg D f) (secD D y) ξ.1‖) :
    (b / 2) * (Fintype.card (LinearMap.ker D) : ℝ) ≤
      ((Finset.univ.filter (fun k : LinearMap.ker D =>
        b / 2 ≤ ‖W_fn f (secD D y + k.1) ξ.1‖)).card : ℝ) := by
  let K := LinearMap.ker D
  let u := b / 2
  have hu_nonneg : 0 ≤ u := by simp only [u]; linarith
  have hK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  let Gset := Finset.univ.filter (fun k : K => u ≤ ‖W_fn f (secD D y + k.1) ξ.1‖)
  have havg_le : b ≤ (Fintype.card K : ℝ)⁻¹ * ∑ k : K, ‖W_fn f (secD D y + k.1) ξ.1‖ := by
    rw [W_fn_kerAvg_fiber hp5 hDsym f y ξ, norm_mul, norm_inv, Complex.norm_natCast] at hle
    exact le_trans hle
      (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (le_of_lt hK_pos)))
  have hsum_le : ∑ k : K, ‖W_fn f (secD D y + k.1) ξ.1‖ ≤
      (Gset.card : ℝ) + u * (Fintype.card K : ℝ) := by
    have hpt : ∀ k : K, ‖W_fn f (secD D y + k.1) ξ.1‖ ≤ (if k ∈ Gset then (1 : ℝ) else 0) + u := by
      intro k
      by_cases hk : k ∈ Gset
      · simp only [hk, ite_true]
        linarith [norm_W_fn_le hf (secD D y + k.1) ξ.1]
      · simp only [hk, ite_false, zero_add]
        have hnot : ¬ u ≤ ‖W_fn f (secD D y + k.1) ξ.1‖ := by simpa [Gset] using hk
        linarith
    calc
      ∑ k : K, ‖W_fn f (secD D y + k.1) ξ.1‖
          ≤ ∑ k : K, ((if k ∈ Gset then (1 : ℝ) else 0) + u) := Finset.sum_le_sum fun k _ => hpt k
      _ = (Gset.card : ℝ) + u * (Fintype.card K : ℝ) := by
          rw [Finset.sum_add_distrib]
          simp [Finset.sum_ite_mem, mul_comm]
  have hmulK := mul_le_mul_of_nonneg_left havg_le (le_of_lt hK_pos)
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hK_pos), one_mul] at hmulK
  have hb2u : b = 2 * u := by simp only [u]; ring
  rw [hb2u] at hmulK
  change u * (Fintype.card K : ℝ) ≤ (Gset.card : ℝ)
  linarith

/-! ### Main Zero-Linear-Phase Theorem -/

lemma modes_zero_linear (hp5 : 5 ≤ p) (f : V p n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (t : ℝ) (ht : 0 < t)
    (D : V p n →ₗ[ZMod p] V p n) (hDsym : ∀ x y, dot (D x) y = dot (D y) x)
    (ht_hyp : t ≤ ‖((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, f x * e p (-(dot (D x) x / 2))‖) :
    let b := t ^ 8 / 8
    let ρ := t ^ 16 / 4
    let u := b / 2
    let good := fun z : Fin 3 → V p n => ∃ ξ : Fin 3 → V p n,
      (∀ i, u ≤ ‖W_fn f (z i) (ξ i)‖) ∧
      b ≤ Real.sqrt ((p : ℝ) ^ (Module.finrank (ZMod p) (LinearMap.range D))) *
        ‖F_fn f (ξ 0 + ξ 1 - ξ 2)‖
    ρ * u ^ 9 * ((p : ℝ) ^ n) ^ 3 ≤ ((Finset.univ.filter good).card : ℝ) := by
  intro b ρ u good
  have hN_pos : (0 : ℝ) < (p : ℝ) ^ n := p_pow_pos
  have hb_nonneg : 0 ≤ b := by positivity
  have ht_le1 : t ≤ 1 := by
    have hle : ‖((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, f x * e p (-(dot (D x) x / 2))‖ ≤ 1 := by
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      have hs : ‖∑ x : V p n, f x * e p (-(dot (D x) x / 2))‖ ≤ (p : ℝ) ^ n := by
        calc
          ‖∑ x : V p n, f x * e p (-(dot (D x) x / 2))‖
              ≤ ∑ x : V p n, ‖f x * e p (-(dot (D x) x / 2))‖ := norm_sum_le _ _
          _ ≤ ∑ _ : V p n, (1 : ℝ) :=
              Finset.sum_le_sum fun x _ => by rw [norm_mul, norm_e, mul_one]; exact hf x
          _ = (p : ℝ) ^ n := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_V_real]
      calc
        ((p : ℝ) ^ n)⁻¹ * ‖∑ x : V p n, f x * e p (-(dot (D x) x / 2))‖
            ≤ ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (le_of_lt hN_pos))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hN_pos)
    linarith
  have hu_pos : 0 < u := by positivity
  have hu_le1 : u ≤ 1 := by
    have h1 : t ^ 8 ≤ 1 := pow_le_one₀ (le_of_lt ht) ht_le1
    simp only [u, b]; linarith
  let R := LinearMap.range D
  let K := LinearMap.ker D
  let SB := symBilinD hDsym
  let h := kerAvg D f
  let G := G_fn D f
  let M_real : ℝ := (Fintype.card R : ℝ)
  have hcard_R_pow : Fintype.card R = p ^ Module.finrank (ZMod p) R := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod p) (V := R)
  have hG2 : avgRR (fun ξ : R => ‖G ξ‖ ^ 2) ≤ 1 := avgRR_G_fn_sq_le_one hDsym hf
  have htG : t ≤ ‖avgRC G‖ := norm_avgRC_G_fn_ge hp5 hDsym f t ht_hyp
  have htri := abstract_triangle_theorem hp5 SB G hG2 t ht htG
  let goodξ := fun q : R × R × R =>
    b ≤ ‖wignerB SB G q.1 0‖ ∧ b ≤ ‖wignerB SB G q.2.1 0‖ ∧
    (∃ η : R, b ≤ ‖wignerB SB G q.2.2 η‖) ∧ b ≤ ‖G (q.1 + q.2.1 - q.2.2)‖
  let Sξ : Finset (R × R × R) := Finset.univ.filter goodξ
  have hSξ_card : ρ * M_real ^ 3 ≤ (Sξ.card : ℝ) := htri
  let pickY2 : R → R := fun ξ₂ =>
    if hex : ∃ η : R, b ≤ ‖wignerB SB G ξ₂ η‖ then ξ₂ - Classical.choose hex else 0
  have hpickY2 : ∀ ξ₂ : R, (∃ η : R, b ≤ ‖wignerB SB G ξ₂ η‖) →
      b ≤ ‖W_fn h (secD D (pickY2 ξ₂)) ξ₂.1‖ := by
    intro ξ₂ hex
    simp only [pickY2, hex, ↓reduceDIte]
    rw [W_fn_kerAvg_eq_wignerB hp5 hDsym f (ξ₂ - Classical.choose hex) ξ₂]
    have hsub : ξ₂ - (ξ₂ - Classical.choose hex) = Classical.choose hex := by abel
    rw [hsub]
    exact Classical.choose_spec hex
  let Φmap : R × R × R → R × R × R := fun q => (q.1, q.2.1, pickY2 q.2.2)
  let Sy : Finset (R × R × R) := Sξ.image Φmap
  have hSy_wit : ∀ y ∈ Sy, ∃ ξ : R × R × R,
      b ≤ ‖W_fn h (secD D y.1) ξ.1.1‖ ∧
      b ≤ ‖W_fn h (secD D y.2.1) ξ.2.1.1‖ ∧
      b ≤ ‖W_fn h (secD D y.2.2) ξ.2.2.1‖ ∧
      b ≤ ‖G (ξ.1 + ξ.2.1 - ξ.2.2)‖ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    have hgq := (Finset.mem_filter.mp hq).2
    refine ⟨q, ?_, ?_, hpickY2 q.2.2 hgq.2.2.1, hgq.2.2.2⟩
    · simp only [Φmap]
      rw [W_fn_kerAvg_eq_wignerB hp5 hDsym f q.1 q.1, sub_self]; exact hgq.1
    · simp only [Φmap]
      rw [W_fn_kerAvg_eq_wignerB hp5 hDsym f q.2.1 q.2.1, sub_self]; exact hgq.2.1
  have hmult : ∀ y ∈ Sy,
      b ^ 2 * ((Sξ.filter (fun q => Φmap q = y)).card : ℝ) ≤ 1 := by
    intro y _
    let pre := Sξ.filter (fun q => Φmap q = y)
    have hpre_le : (pre.card : ℝ) ≤
        ((Finset.univ.filter (fun ξ₂ : V p n => b ≤ ‖W_fn h (secD D y.2.2) ξ₂‖)).card : ℝ) := by
      have hinj : Set.InjOn (fun q : R × R × R => q.2.2.1) (pre : Set (R × R × R)) := by
        intro q₁ hq₁ q₂ hq₂ heq
        have h12 : Φmap q₁ = Φmap q₂ :=
          (Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm
        have hq1 : q₁.1 = q₂.1 := by simpa [Φmap] using congrArg Prod.fst h12
        have hq21 : q₁.2.1 = q₂.2.1 := by simpa [Φmap] using congrArg (fun p' => p'.2.1) h12
        exact Prod.ext hq1 (Prod.ext hq21 (Subtype.ext heq))
      have hmaps : ∀ q ∈ pre,
          q.2.2.1 ∈ Finset.univ.filter (fun ξ₂ : V p n => b ≤ ‖W_fn h (secD D y.2.2) ξ₂‖) := by
        intro q hq
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hqS := (Finset.mem_filter.mp hq).1
        have hqy := (Finset.mem_filter.mp hq).2
        have hy22 : pickY2 q.2.2 = y.2.2 := by simpa [Φmap] using congrArg (fun p' => p'.2.2) hqy
        rw [← hy22]
        exact hpickY2 q.2.2 ((Finset.mem_filter.mp hqS).2.2.2.1)
      exact_mod_cast Finset.card_le_card_of_injOn (fun q : R × R × R => q.2.2.1) hmaps hinj
    have hparseval_y2 := parseval_W_fn hp5 h (norm_kerAvg_le D hf) (secD D y.2.2)
    have hb2_le :
        b ^ 2 * ((Finset.univ.filter (fun ξ₂ : V p n => b ≤ ‖W_fn h (secD D y.2.2) ξ₂‖)).card : ℝ) ≤
        ∑ ξ₂ : V p n, ‖W_fn h (secD D y.2.2) ξ₂‖ ^ 2 := by
      have hsum :
          b ^ 2 * ((Finset.univ.filter (fun ξ₂ : V p n => b ≤ ‖W_fn h (secD D y.2.2) ξ₂‖)).card : ℝ) =
          ∑ _ ∈ Finset.univ.filter (fun ξ₂ : V p n => b ≤ ‖W_fn h (secD D y.2.2) ξ₂‖), b ^ 2 := by
        simp [mul_comm]
      rw [hsum]
      calc
        ∑ _ ∈ Finset.univ.filter (fun ξ₂ : V p n => b ≤ ‖W_fn h (secD D y.2.2) ξ₂‖), b ^ 2
            ≤ ∑ ξ₂ ∈ Finset.univ.filter (fun ξ₂ : V p n => b ≤ ‖W_fn h (secD D y.2.2) ξ₂‖),
                ‖W_fn h (secD D y.2.2) ξ₂‖ ^ 2 := by
              refine Finset.sum_le_sum fun ξ₂ hξ₂ => ?_
              exact pow_le_pow_left₀ hb_nonneg (Finset.mem_filter.mp hξ₂).2 2
        _ ≤ ∑ ξ₂ : V p n, ‖W_fn h (secD D y.2.2) ξ₂‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have h0 : 0 ≤ b ^ 2 := sq_nonneg b
    nlinarith
  have hSy_card : b ^ 2 * ρ * M_real ^ 3 ≤ (Sy.card : ℝ) := by
    have hpart : (Sξ.card : ℝ) = ∑ y ∈ Sy, ((Sξ.filter (fun q => Φmap q = y)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := Φmap) (s := Sξ) (t := Sy)
        (fun q hq => Finset.mem_image_of_mem Φmap hq)
    have hmul : b ^ 2 * (Sξ.card : ℝ) ≤ (Sy.card : ℝ) := by
      rw [hpart, Finset.mul_sum]
      calc
        ∑ y ∈ Sy, b ^ 2 * ((Sξ.filter (fun q => Φmap q = y)).card : ℝ)
            ≤ ∑ _ ∈ Sy, (1 : ℝ) := Finset.sum_le_sum fun y hy => hmult y hy
        _ = (Sy.card : ℝ) := by simp
    have hb2_pos : 0 ≤ b ^ 2 := sq_nonneg b
    nlinarith
  let goodK3 : (R × R × R) → Finset (K × K × K) := fun y =>
    if hy : y ∈ Sy then
      let ξ := Classical.choose (hSy_wit y hy)
      let G0 := Finset.univ.filter (fun k : K => u ≤ ‖W_fn f (secD D y.1 + k.1) ξ.1.1‖)
      let G1 := Finset.univ.filter (fun k : K => u ≤ ‖W_fn f (secD D y.2.1 + k.1) ξ.2.1.1‖)
      let G2 := Finset.univ.filter (fun k : K => u ≤ ‖W_fn f (secD D y.2.2 + k.1) ξ.2.2.1‖)
      G0 ×ˢ (G1 ×ˢ G2)
    else ∅
  have hgoodK3_card : ∀ y ∈ Sy, (u * (Fintype.card K : ℝ)) ^ 3 ≤ ((goodK3 y).card : ℝ) := by
    intro y hy
    simp only [goodK3, hy, ↓reduceDIte, Finset.card_product, Nat.cast_mul]
    let ξ := Classical.choose (hSy_wit y hy)
    have hspec := Classical.choose_spec (hSy_wit y hy)
    have hc0 := fiber_good_card hp5 hDsym hf hb_nonneg y.1 ξ.1 hspec.1
    have hc1 := fiber_good_card hp5 hDsym hf hb_nonneg y.2.1 ξ.2.1 hspec.2.1
    have hc2 := fiber_good_card hp5 hDsym hf hb_nonneg y.2.2 ξ.2.2 hspec.2.2.1
    have h0 : 0 ≤ u * (Fintype.card K : ℝ) := by positivity
    calc
      (u * (Fintype.card K : ℝ)) ^ 3
          = (u * (Fintype.card K : ℝ)) * ((u * (Fintype.card K : ℝ)) * (u * (Fintype.card K : ℝ))) := by ring
      _ ≤ _ := mul_le_mul hc0 (mul_le_mul hc1 hc2 h0 (Nat.cast_nonneg _)) (mul_nonneg h0 h0) (Nat.cast_nonneg _)
  let lifted : Finset (Sigma fun _ : R × R × R => K × K × K) := Sy.sigma goodK3
  let toFin3 : (Sigma fun _ : R × R × R => K × K × K) → (Fin 3 → V p n) := fun q =>
    ![equivRK D (q.1.1, q.2.1), equivRK D (q.1.2.1, q.2.2.1), equivRK D (q.1.2.2, q.2.2.2)]
  have htoFin3_inj : Function.Injective toFin3 := by
    rintro ⟨⟨y0, y1, y2⟩, ⟨k0, k1, k2⟩⟩ ⟨⟨y0', y1', y2'⟩, ⟨k0', k1', k2'⟩⟩ hq
    have p0 := (equivRK D).injective (congrFun hq 0)
    have p1 := (equivRK D).injective (congrFun hq 1)
    have p2 := (equivRK D).injective (congrFun hq 2)
    rcases Prod.mk.inj p0 with ⟨hy0, hk0⟩
    rcases Prod.mk.inj p1 with ⟨hy1, hk1⟩
    rcases Prod.mk.inj p2 with ⟨hy2, hk2⟩
    subst hy0; subst hy1; subst hy2; subst hk0; subst hk1; subst hk2; rfl
  have hmaps_good : ∀ q ∈ lifted, toFin3 q ∈ Finset.univ.filter good := by
    rintro ⟨y, k⟩ hq
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_sigma] at hq
    rcases hq with ⟨hy, hk⟩
    simp only [goodK3, hy, ↓reduceDIte, Finset.mem_product, Finset.mem_filter] at hk
    let ξ := Classical.choose (hSy_wit y hy)
    have hspec := Classical.choose_spec (hSy_wit y hy)
    refine ⟨![ξ.1.1, ξ.2.1.1, ξ.2.2.1], ?_, ?_⟩
    · rintro ⟨i, hi⟩
      rcases i with _ | _ | _ | i
      · exact hk.1.2
      · exact hk.2.1.2
      · exact hk.2.2.2
      · omega
    · have hsumξ : (![ξ.1.1, ξ.2.1.1, ξ.2.2.1] : Fin 3 → V p n) 0 +
          (![ξ.1.1, ξ.2.1.1, ξ.2.2.1] : Fin 3 → V p n) 1 -
          (![ξ.1.1, ξ.2.1.1, ξ.2.2.1] : Fin 3 → V p n) 2 = (ξ.1 + ξ.2.1 - ξ.2.2).1 := rfl
      rw [hsumξ]
      have hGeq : Real.sqrt ((p : ℝ) ^ Module.finrank (ZMod p) (LinearMap.range D)) *
          ‖F_fn f (ξ.1 + ξ.2.1 - ξ.2.2).1‖ = ‖G (ξ.1 + ξ.2.1 - ξ.2.2)‖ := by
        rw [norm_G_fn hDsym f]
        have hpow : (p : ℝ) ^ Module.finrank (ZMod p) (LinearMap.range D) =
            (Fintype.card (LinearMap.range D) : ℝ) := by exact_mod_cast hcard_R_pow.symm
        rw [hpow]
      rw [hGeq]
      exact hspec.2.2.2
  have hcard_ge : (lifted.card : ℝ) ≤ ((Finset.univ.filter good).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn toFin3 hmaps_good htoFin3_inj.injOn
  have hlifted_card : (Sy.card : ℝ) * (u * (Fintype.card K : ℝ)) ^ 3 ≤ (lifted.card : ℝ) := by
    have hcard_sig : (lifted.card : ℝ) = ∑ y ∈ Sy, ((goodK3 y).card : ℝ) := by
      simp only [lifted, Finset.card_sigma, Nat.cast_sum]
    rw [hcard_sig]
    calc
      (Sy.card : ℝ) * (u * (Fintype.card K : ℝ)) ^ 3
          = ∑ _ ∈ Sy, (u * (Fintype.card K : ℝ)) ^ 3 := by simp
      _ ≤ ∑ y ∈ Sy, ((goodK3 y).card : ℝ) := Finset.sum_le_sum fun y hy => hgoodK3_card y hy
  have hMK : M_real * (Fintype.card K : ℝ) = (p : ℝ) ^ n := by
    simp only [M_real, K]
    exact_mod_cast card_range_mul_ker D
  have hchain :
      b ^ 2 * ρ * u ^ 3 * ((p : ℝ) ^ n) ^ 3 ≤ ((Finset.univ.filter good).card : ℝ) := by
    calc
      b ^ 2 * ρ * u ^ 3 * ((p : ℝ) ^ n) ^ 3
          = (b ^ 2 * ρ * M_real ^ 3) * (u * (Fintype.card K : ℝ)) ^ 3 := by
            rw [← hMK]; ring
      _ ≤ (Sy.card : ℝ) * (u * (Fintype.card K : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_right hSy_card (by positivity)
      _ ≤ (lifted.card : ℝ) := hlifted_card
      _ ≤ ((Finset.univ.filter good).card : ℝ) := hcard_ge
  have hb2_ge : u ^ 6 ≤ b ^ 2 := by
    have hb2u : b = 2 * u := by simp only [u]; ring
    rw [hb2u]
    have hu4 : u ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hu_pos) hu_le1
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith
  have hfinal : ρ * u ^ 9 * ((p : ℝ) ^ n) ^ 3 ≤ b ^ 2 * ρ * u ^ 3 * ((p : ℝ) ^ n) ^ 3 := by
    have hfac : 0 ≤ ρ * u ^ 3 * ((p : ℝ) ^ n) ^ 3 := by positivity
    calc
      ρ * u ^ 9 * ((p : ℝ) ^ n) ^ 3 = u ^ 6 * (ρ * u ^ 3 * ((p : ℝ) ^ n) ^ 3) := by ring
      _ ≤ b ^ 2 * (ρ * u ^ 3 * ((p : ℝ) ^ n) ^ 3) := mul_le_mul_of_nonneg_right hb2_ge hfac
      _ = b ^ 2 * ρ * u ^ 3 * ((p : ℝ) ^ n) ^ 3 := by ring
  linarith

end QuotientAndLifting

end

end U4ModesAux

theorem Conjectures.BenGreen.U4Modes : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    let dot := fun (a x : V) => ∑ i, a i * x i
    let e := fun z : ZMod p => (ZMod.stdAddChar z : ℂ)
    let W := fun m ξ : V => ((p : ℂ)^n)⁻¹ * ∑ x : V, f (2 • m - x) * star (f x) * e (2 * dot ξ (x - m))
    let F := fun ξ : V => ((p : ℂ)^n)⁻¹ * ∑ x : V, f x * e (-dot ξ x)
    ∀ t : ℝ, 0 < t →
    ∀ (D : V →ₗ[ZMod p] V) (a : V), (∀ x y, dot (D x) y = dot (D y) x) →
    t ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * e (-(dot (D x) x / 2 + dot a x))‖ →
    let b := t^8 / 8
    let ρ := t^16 / 4
    let u := b / 2
    let good := fun z : Fin 3 → V => ∃ ξ : Fin 3 → V, (∀ i, u ≤ ‖W (z i) (ξ i)‖) ∧
      b ≤ Real.sqrt ((p : ℝ)^(Module.finrank (ZMod p) (LinearMap.range D))) * ‖F (ξ 0 + ξ 1 - ξ 2)‖
    ρ * u^9 * N^3 ≤ ((Finset.univ.filter good).card : ℝ)) := by
  classical
  intro p _ hp5 n V N f hf dot e W F t ht D a hDsym ht_hyp b ρ u good
  let g : V → ℂ := fun x => f x * U4ModesAux.e p (-U4ModesAux.dot a x)
  have hg : ∀ x : V, ‖g x‖ ≤ 1 := fun x => by
    simp only [g, norm_mul, U4ModesAux.norm_e, mul_one]
    exact hf x
  have hgt : t ≤ ‖((p : ℂ) ^ n)⁻¹ * ∑ x : V, g x * U4ModesAux.e p (-(U4ModesAux.dot (D x) x / 2))‖ := by
    have heq :
        (∑ x : V, g x * U4ModesAux.e p (-(U4ModesAux.dot (D x) x / 2))) =
        (∑ x : V, f x * e (-(dot (D x) x / 2 + dot a x))) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      change f x * U4ModesAux.e p (-U4ModesAux.dot a x) *
          U4ModesAux.e p (-(U4ModesAux.dot (D x) x / 2)) =
        f x * U4ModesAux.e p (-(U4ModesAux.dot (D x) x / 2 + U4ModesAux.dot a x))
      rw [mul_assoc, ← U4ModesAux.e_add]
      refine congrArg (f x * U4ModesAux.e p ·) ?_
      ring
    rw [heq]
    exact ht_hyp
  have hmain := U4ModesAux.modes_zero_linear hp5 g hg t ht D hDsym hgt
  have hWg : ∀ (m η : V), U4ModesAux.W_fn g m η = W m (η + a) := fun m η => by
    change ((p : ℂ) ^ n)⁻¹ * ∑ x : V,
        g ((2 : ℕ) • m - x) * star (g x) * U4ModesAux.e p (2 * U4ModesAux.dot η (x - m)) =
      ((p : ℂ) ^ n)⁻¹ * ∑ x : V,
        f ((2 : ℕ) • m - x) * star (f x) * U4ModesAux.e p (2 * U4ModesAux.dot (η + a) (x - m))
    refine congrArg (((p : ℂ) ^ n)⁻¹ * ·) (Finset.sum_congr rfl fun x _ => ?_)
    simp only [g, star_mul', ← U4ModesAux.e_neg, neg_neg]
    have hd : -U4ModesAux.dot a ((2 : ℕ) • m - x) + U4ModesAux.dot a x +
        2 * U4ModesAux.dot η (x - m) = 2 * U4ModesAux.dot (η + a) (x - m) := by
      rw [U4ModesAux.dot_sub_right, U4ModesAux.two_nsmul_eq_smul p, U4ModesAux.dot_smul_right,
        U4ModesAux.dot_add_left, U4ModesAux.dot_sub_right, U4ModesAux.dot_sub_right]
      ring
    calc
      f ((2 : ℕ) • m - x) * U4ModesAux.e p (-U4ModesAux.dot a ((2 : ℕ) • m - x)) *
          (star (f x) * U4ModesAux.e p (U4ModesAux.dot a x)) *
          U4ModesAux.e p (2 * U4ModesAux.dot η (x - m))
          = f ((2 : ℕ) • m - x) * star (f x) *
              (U4ModesAux.e p (-U4ModesAux.dot a ((2 : ℕ) • m - x)) *
               U4ModesAux.e p (U4ModesAux.dot a x) *
               U4ModesAux.e p (2 * U4ModesAux.dot η (x - m))) := by ring
      _ = f ((2 : ℕ) • m - x) * star (f x) *
              U4ModesAux.e p (2 * U4ModesAux.dot (η + a) (x - m)) := by
            rw [← U4ModesAux.e_add, ← U4ModesAux.e_add, hd]
  have hFg : ∀ (η : V), U4ModesAux.F_fn g η = F (η + a) := fun η => by
    change ((p : ℂ) ^ n)⁻¹ * ∑ x : V, g x * U4ModesAux.e p (-U4ModesAux.dot η x) =
      ((p : ℂ) ^ n)⁻¹ * ∑ x : V, f x * U4ModesAux.e p (-U4ModesAux.dot (η + a) x)
    refine congrArg (((p : ℂ) ^ n)⁻¹ * ·) (Finset.sum_congr rfl fun x _ => ?_)
    simp only [g]
    rw [mul_assoc, ← U4ModesAux.e_add]
    refine congrArg (f x * U4ModesAux.e p ·) ?_
    rw [U4ModesAux.dot_add_left]; ring
  have hgood_iff : ∀ z : Fin 3 → V,
      (∃ η : Fin 3 → V, (∀ i, u ≤ ‖U4ModesAux.W_fn g (z i) (η i)‖) ∧
        b ≤ Real.sqrt ((p : ℝ) ^ (Module.finrank (ZMod p) (LinearMap.range D))) *
          ‖U4ModesAux.F_fn g (η 0 + η 1 - η 2)‖) →
      good z := by
    rintro z ⟨η, hWη, hFη⟩
    refine ⟨fun i => η i + a, fun i => ?_, ?_⟩
    · rw [← hWg (z i) (η i)]; exact hWη i
    · have hsum : (η 0 + a) + (η 1 + a) - (η 2 + a) = (η 0 + η 1 - η 2) + a := by abel
      rw [hsum, ← hFg (η 0 + η 1 - η 2)]
      exact hFη
  have hsub :
      Finset.univ.filter (fun z : Fin 3 → V =>
        ∃ η : Fin 3 → V, (∀ i, u ≤ ‖U4ModesAux.W_fn g (z i) (η i)‖) ∧
          b ≤ Real.sqrt ((p : ℝ) ^ (Module.finrank (ZMod p) (LinearMap.range D))) *
            ‖U4ModesAux.F_fn g (η 0 + η 1 - η 2)‖) ⊆
      Finset.univ.filter good := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ _, hgood_iff z hz.2⟩
  have hcard :
      ((Finset.univ.filter (fun z : Fin 3 → V =>
        ∃ η : Fin 3 → V, (∀ i, u ≤ ‖U4ModesAux.W_fn g (z i) (η i)‖) ∧
          b ≤ Real.sqrt ((p : ℝ) ^ (Module.finrank (ZMod p) (LinearMap.range D))) *
            ‖U4ModesAux.F_fn g (η 0 + η 1 - η 2)‖)).card : ℝ) ≤
      ((Finset.univ.filter good).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans hmain hcard
