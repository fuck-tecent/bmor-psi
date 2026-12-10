import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.SumProductFromRudnev

open Finset BigOperators

noncomputable section

/-- Rudnev (2018) 3D point-plane incidence statement over prime fields. -/
def RudnevStatement : Prop :=
  ∃ C_R : ℝ, 0 < C_R ∧
    ∀ (p : ℕ) [NeZero p] [Fact (Nat.Prime p)]
      (P : Finset (ZMod p × ZMod p × ZMod p))
      (Planes : Finset (ZMod p × ZMod p × ZMod p × ZMod p)) (k : ℕ),
      2 < p → P.card ≤ Planes.card → P.card ≤ p ^ 2 →
      (∀ π ∈ Planes, (π.1 ≠ 0 ∨ π.2.1 ≠ 0 ∨ π.2.2.1 ≠ 0)) →
      (∀ π₁ ∈ Planes, ∀ π₂ ∈ Planes, π₁ ≠ π₂ →
        ¬∃ t : ZMod p, t ≠ 0 ∧ π₁ = (t * π₂.1, t * π₂.2.1, t * π₂.2.2.1, t * π₂.2.2.2)) →
      (∀ x₀ v : ZMod p × ZMod p × ZMod p, (v.1 ≠ 0 ∨ v.2.1 ≠ 0 ∨ v.2.2 ≠ 0) →
        (P.filter (fun x => ∃ t : ZMod p, x = (x₀.1 + t * v.1, x₀.2.1 + t * v.2.1, x₀.2.2 + t * v.2.2))).card ≤ k) →
      ((((P ×ˢ Planes).filter (fun z =>
        z.2.1 * z.1.1 + z.2.2.1 * z.1.2.1 + z.2.2.2.1 * z.1.2.2 = z.2.2.2.2)).card : ℝ) ≤
        C_R * ((P.card : ℝ) * (Planes.card : ℝ) / (p : ℝ) +
          Real.sqrt (P.card : ℝ) * (Planes.card : ℝ) + (k : ℝ) * (Planes.card : ℝ)))

private def psi (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp ((((2 * Real.pi * ((x.val : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I)

private lemma psi_zero (p : ℕ) [NeZero p] : psi p (0 : ZMod p) = 1 := by
  unfold psi
  simp

private lemma psi_add (p : ℕ) [NeZero p] (x y : ZMod p) :
    psi p (x + y) = psi p x * psi p y := by
  unfold psi
  rw [← Complex.exp_add]
  have hval : ((x + y).val : ℕ) + p * ((x.val + y.val) / p) = x.val + y.val := by
    rw [ZMod.val_add]
    have hdiv := Nat.mod_add_div (x.val + y.val) p
    linarith
  have hvalR : (((x + y).val : ℕ) : ℝ) = ((x.val : ℕ) : ℝ) + ((y.val : ℕ) : ℝ) -
      (p : ℝ) * (((x.val + y.val) / p : ℕ) : ℝ) := by
    have hcast : ((((x + y).val : ℕ) : ℝ)) + (p : ℝ) * (((x.val + y.val) / p : ℕ) : ℝ) =
        ((x.val : ℕ) : ℝ) + ((y.val : ℕ) : ℝ) := by
      exact_mod_cast hval
    linarith
  set k : ℕ := (x.val + y.val) / p
  have harg : ((((2 * Real.pi * (((x + y).val : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) =
      ((((2 * Real.pi * ((x.val : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I +
       (((2 * Real.pi * ((y.val : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) +
      (-((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) := by
    rw [hvalR]
    push_cast
    have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    field_simp [hpne]
    ring
  rw [harg, Complex.exp_add]
  have hper : Complex.exp (-((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) = 1 := by
    rw [Complex.exp_neg]
    have h1 : Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using Complex.exp_nat_mul_two_pi_mul_I k
    rw [h1, inv_one]
  rw [hper, mul_one]

private lemma psi_neg (p : ℕ) [NeZero p] (x : ZMod p) :
    star (psi p x) = psi p (-x) := by
  have hmul : psi p x * psi p (-x) = 1 := by
    rw [← psi_add, add_neg_cancel, psi_zero]
  have hnorm : ‖psi p x‖ = 1 := by
    unfold psi
    exact Complex.norm_exp_ofReal_mul_I _
  have hstar : psi p x * star (psi p x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hne : psi p x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  exact mul_left_cancel₀ hne (hstar.trans hmul.symm)

private lemma sum_psi_eq_zero {p : ℕ} [NeZero p] {d : ZMod p} (hd : d ≠ 0) :
    ∑ t : ZMod p, psi p (t * d) = 0 := by
  have hvalpos : 0 < d.val := by
    by_contra h0
    have hdv : d.val = 0 := by omega
    exact hd ((ZMod.val_eq_zero d).mp hdv)
  have hvallt : d.val < p := ZMod.val_lt d
  have hne1 : psi p d ≠ 1 := by
    unfold psi
    intro heq
    set θ : ℝ := 2 * Real.pi * ((d.val : ℕ) : ℝ) / (p : ℝ)
    have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
    have hθ0 : 0 < θ := by
      dsimp [θ]
      have hdpos : (0 : ℝ) < ((d.val : ℕ) : ℝ) := Nat.cast_pos.mpr hvalpos
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      positivity
    have hθ2pi : θ < 2 * Real.pi := by
      dsimp [θ]
      rw [div_lt_iff₀ hppos]
      have hdlt : ((d.val : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hvallt
      nlinarith [Real.pi_pos]
    have hcos : Real.cos θ = 1 := by
      have hre := congrArg Complex.re heq
      rw [Complex.exp_ofReal_mul_I_re] at hre
      simpa using hre
    have hlt1 : Real.cos θ < 1 := by
      by_cases hle : θ ≤ Real.pi
      · have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ0.le, hle⟩ hθ0
        simpa [Real.cos_zero] using this
      · push Not at hle
        have hsub0 : 0 < 2 * Real.pi - θ := by linarith
        have hsubpi : 2 * Real.pi - θ ≤ Real.pi := by linarith
        have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hsub0.le, hsubpi⟩ hsub0
        rw [Real.cos_two_pi_sub, Real.cos_zero] at this
        exact this
    linarith
  have hshift : psi p d * ∑ t : ZMod p, psi p (t * d) = ∑ t : ZMod p, psi p (t * d) := by
    rw [Finset.mul_sum]
    have hre : ∑ t : ZMod p, psi p d * psi p (t * d) = ∑ t : ZMod p, psi p ((t + 1) * d) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← psi_add]
      congr 1
      ring
    rw [hre]
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun _ => rfl
  have hsub : (psi p d - 1) * ∑ t : ZMod p, psi p (t * d) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

private lemma ortho_indicator (p : ℕ) [NeZero p] (d : ZMod p) :
    ∑ t : ZMod p, psi p (t * d) = if d = 0 then (p : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp [psi_zero, ZMod.card]
  · exact sum_psi_eq_zero h

private lemma parseval_indicator (p : ℕ) [NeZero p] (B : Finset (ZMod p)) :
    ∑ t : ZMod p, ‖∑ x ∈ B, psi p (t * x)‖ ^ 2 = (p : ℝ) * (B.card : ℝ) := by
  have hC : (∑ t : ZMod p, (‖∑ x ∈ B, psi p (t * x)‖ ^ 2 : ℂ)) = (p : ℂ) * (B.card : ℂ) := by
    have hterm : ∀ t : ZMod p,
        (‖∑ x ∈ B, psi p (t * x)‖ ^ 2 : ℂ) =
          ∑ x ∈ B, ∑ y ∈ B, psi p (t * (x - y)) := by
      intro t
      have hsq : (‖∑ x ∈ B, psi p (t * x)‖ ^ 2 : ℂ) =
          (∑ x ∈ B, psi p (t * x)) * star (∑ x ∈ B, psi p (t * x)) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      rw [hsq, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [psi_neg, ← psi_add]
      congr 1
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap : ∀ x ∈ B, ∑ t : ZMod p, ∑ y ∈ B, psi p (t * (x - y)) =
        ∑ y ∈ B, ∑ t : ZMod p, psi p (t * (x - y)) := by
      intro x _
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl hswap]
    have hinner : ∀ x ∈ B, ∑ y ∈ B, ∑ t : ZMod p, psi p (t * (x - y)) = (p : ℂ) := by
      intro x hx
      rw [Finset.sum_eq_single x]
      · simp [psi_zero, ZMod.card]
      · intro y _ hne
        exact sum_psi_eq_zero (sub_ne_zero.mpr (Ne.symm hne))
      · intro hmem
        exact absurd hx hmem
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact_mod_cast hC

private lemma parseval_indicator_neg (p : ℕ) [NeZero p] (B : Finset (ZMod p)) :
    ∑ t : ZMod p, ‖∑ x ∈ B, psi p (-(t * x))‖ ^ 2 = (p : ℝ) * (B.card : ℝ) := by
  have h : ∀ t : ZMod p, ‖∑ x ∈ B, psi p (-(t * x))‖ ^ 2 = ‖∑ x ∈ B, psi p ((-t) * x)‖ ^ 2 := by
    intro t
    congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    ring
  simp_rw [h]
  have hbij : ∑ t : ZMod p, ‖∑ x ∈ B, psi p ((-t) * x)‖ ^ 2 =
      ∑ t : ZMod p, ‖∑ x ∈ B, psi p (t * x)‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun _ => rfl
  rw [hbij]
  exact parseval_indicator p B

private lemma bilinear_exp_sum_bound (p : ℕ) [NeZero p] [Fact (Nat.Prime p)]
    (M A' : Finset (ZMod p)) (h0 : (0 : ZMod p) ∉ A') {t : ZMod p} (ht : t ≠ 0) :
    ‖∑ a ∈ A', ∑ m ∈ M, psi p (t * m * a⁻¹)‖ ≤
      Real.sqrt ((p : ℝ) * (A'.card : ℝ) * (M.card : ℝ)) := by
  have hcs : ‖∑ a ∈ A', ∑ m ∈ M, psi p (t * m * a⁻¹)‖ ^ 2 ≤
      (A'.card : ℝ) * ∑ a ∈ A', ‖∑ m ∈ M, psi p (t * m * a⁻¹)‖ ^ 2 := by
    have h1 : ‖∑ a ∈ A', ∑ m ∈ M, psi p (t * m * a⁻¹)‖ ≤
        ∑ a ∈ A', ‖∑ m ∈ M, psi p (t * m * a⁻¹)‖ := norm_sum_le _ _
    have h2 : (∑ a ∈ A', (1 : ℝ) * ‖∑ m ∈ M, psi p (t * m * a⁻¹)‖) ^ 2 ≤
        (∑ _a ∈ A', (1 : ℝ) ^ 2) * ∑ a ∈ A', ‖∑ m ∈ M, psi p (t * m * a⁻¹)‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq A' _ _
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hinj : Set.InjOn (fun a : ZMod p => t * a⁻¹) (A' : Set (ZMod p)) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have ha₁0 : a₁ ≠ 0 := fun h => h0 (h ▸ ha₁)
    have ha₂0 : a₂ ≠ 0 := fun h => h0 (h ▸ ha₂)
    have hinv : a₁⁻¹ = a₂⁻¹ := mul_left_cancel₀ ht heq
    simpa [inv_inv] using congrArg Inv.inv hinv
  have hsum_le : ∑ a ∈ A', ‖∑ m ∈ M, psi p (t * m * a⁻¹)‖ ^ 2 ≤
      (p : ℝ) * (M.card : ℝ) := by
    have hrew : ∑ a ∈ A', ‖∑ m ∈ M, psi p (t * m * a⁻¹)‖ ^ 2 =
        ∑ y ∈ A'.image (fun a => t * a⁻¹), ‖∑ m ∈ M, psi p (y * m)‖ ^ 2 := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      ring
    rw [hrew]
    calc
      ∑ y ∈ A'.image (fun a => t * a⁻¹), ‖∑ m ∈ M, psi p (y * m)‖ ^ 2
          ≤ ∑ y : ZMod p, ‖∑ m ∈ M, psi p (y * m)‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = (p : ℝ) * (M.card : ℝ) := parseval_indicator p M
  have hsq : ‖∑ a ∈ A', ∑ m ∈ M, psi p (t * m * a⁻¹)‖ ^ 2 ≤
      (p : ℝ) * (A'.card : ℝ) * (M.card : ℝ) := by
    calc
      ‖∑ a ∈ A', ∑ m ∈ M, psi p (t * m * a⁻¹)‖ ^ 2
          ≤ (A'.card : ℝ) * ((p : ℝ) * (M.card : ℝ)) :=
            hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
      _ = (p : ℝ) * (A'.card : ℝ) * (M.card : ℝ) := by ring
  exact Real.le_sqrt_of_sq_le hsq

/-- Garaev (2007) large-set sum-product inequality over `ZMod p`. -/
theorem garaev_sum_product (p : ℕ) [NeZero p] [Fact (Nat.Prime p)]
    (A' : Finset (ZMod p)) (h0 : (0 : ZMod p) ∉ A') :
    let S := (A' ×ˢ A').image (fun z => z.1 + z.2)
    let M := (A' ×ˢ A').image (fun z => z.1 * z.2)
    min ((p : ℝ) * (A'.card : ℝ) / 2) ((A'.card : ℝ) ^ 4 / (4 * (p : ℝ))) ≤
      (M.card : ℝ) * (S.card : ℝ) := by
  intro S M
  by_cases hA0 : A'.card = 0
  · simp [hA0]
    positivity
  have hApos : (0 : ℝ) < (A'.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  let Jset := (M ×ˢ (A' ×ˢ (A' ×ˢ S))).filter (fun z =>
    z.1 * z.2.1⁻¹ + z.2.2.1 = z.2.2.2)
  have hJ_lower : (A'.card : ℝ) ^ 3 ≤ (Jset.card : ℝ) := by
    let f : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p × ZMod p :=
      fun z => (z.1 * z.2.1, z.2.1, z.2.2, z.1 + z.2.2)
    have hmaps : (A' ×ˢ (A' ×ˢ A')).image f ⊆ Jset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨⟨x, a, b⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨hx, hab⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨ha,
        Finset.mem_product.mpr ⟨hb, ?_⟩⟩⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨(x, a), Finset.mem_product.mpr ⟨hx, ha⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(x, b), Finset.mem_product.mpr ⟨hx, hb⟩, rfl⟩
      · dsimp [f]
        rw [mul_assoc, mul_inv_cancel₀ ha0, mul_one]
    have hinj : Set.InjOn f (↑(A' ×ˢ (A' ×ˢ A'))) := by
      rintro ⟨x₁, a₁, b₁⟩ h₁ ⟨x₂, a₂, b₂⟩ h₂ heq
      have ha₁ : a₁ ∈ A' := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_coe.mp h₁)).2).1
      have ha₁0 : a₁ ≠ 0 := fun h => h0 (h ▸ ha₁)
      have h1 : x₁ * a₁ = x₂ * a₂ := congrArg Prod.fst heq
      have h2 : a₁ = a₂ := congrArg (fun u => u.2.1) heq
      have h3 : b₁ = b₂ := congrArg (fun u => u.2.2.1) heq
      subst h2; subst h3
      have hx : x₁ = x₂ := mul_right_cancel₀ ha₁0 h1
      subst hx
      rfl
    have hcard : (A'.card) ^ 3 ≤ Jset.card := by
      calc
        A'.card ^ 3 = (A' ×ˢ (A' ×ˢ A')).card := by
          rw [Finset.card_product, Finset.card_product]; ring
        _ = ((A' ×ˢ (A' ×ˢ A')).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Jset.card := Finset.card_le_card hmaps
    exact_mod_cast hcard
  have hJ_fourier : ((p : ℂ) * (Jset.card : ℂ)) =
      ∑ t : ZMod p, (∑ a ∈ A', ∑ m ∈ M, psi p (t * m * a⁻¹)) *
        (∑ b ∈ A', psi p (t * b)) * (∑ s ∈ S, psi p (-(t * s))) := by
    have h1 : ((p : ℂ) * (Jset.card : ℂ)) =
        ∑ z ∈ M ×ˢ (A' ×ˢ (A' ×ˢ S)),
          ∑ t : ZMod p, psi p (t * (z.1 * z.2.1⁻¹ + z.2.2.1 - z.2.2.2)) := by
      simp_rw [ortho_indicator]
      rw [← Finset.sum_filter]
      have hfilt : (M ×ˢ (A' ×ˢ (A' ×ˢ S))).filter (fun z =>
          z.1 * z.2.1⁻¹ + z.2.2.1 - z.2.2.2 = 0) = Jset := by
        ext z
        simp [Jset, sub_eq_zero]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    rw [Finset.sum_comm]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum (s := A'), Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← psi_add, ← psi_add]
    congr 1
    ring
  let F : ZMod p → ℂ := fun t =>
    (∑ a ∈ A', ∑ m ∈ M, psi p (t * m * a⁻¹)) *
      (∑ b ∈ A', psi p (t * b)) * (∑ s ∈ S, psi p (-(t * s)))
  have hF0 : F 0 = ((A'.card : ℂ) * (M.card : ℂ) * (A'.card : ℂ) * (S.card : ℂ)) := by
    dsimp [F]
    simp [psi_zero]
  have hJ_split : (p : ℝ) * (Jset.card : ℝ) ≤
      (M.card : ℝ) * (S.card : ℝ) * (A'.card : ℝ) ^ 2 +
      ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖F t‖ := by
    have hnorm : (p : ℝ) * (Jset.card : ℝ) = ‖(p : ℂ) * (Jset.card : ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    rw [hnorm, hJ_fourier]
    have hsplit : ∑ t : ZMod p, F t = F 0 + ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, F t :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))).symm
    change ‖∑ t : ZMod p, F t‖ ≤ _
    rw [hsplit]
    calc
      ‖F 0 + ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, F t‖
          ≤ ‖F 0‖ + ‖∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, F t‖ := norm_add_le _ _
      _ ≤ ‖F 0‖ + ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖F t‖ := by
            exact add_le_add le_rfl (norm_sum_le _ _)
      _ = (M.card : ℝ) * (S.card : ℝ) * (A'.card : ℝ) ^ 2 +
            ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖F t‖ := by
            rw [hF0]
            simp only [norm_mul, Complex.norm_natCast]
            ring
  have htail : ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖F t‖ ≤
      (p : ℝ) * Real.sqrt ((p : ℝ) * (M.card : ℝ) * (S.card : ℝ)) * (A'.card : ℝ) := by
    have hstep1 : ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖F t‖ ≤
        Real.sqrt ((p : ℝ) * (A'.card : ℝ) * (M.card : ℝ)) *
        ∑ t : ZMod p, ‖∑ b ∈ A', psi p (t * b)‖ * ‖∑ s ∈ S, psi p (-(t * s))‖ := by
      calc
        ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖F t‖
            ≤ ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0,
                Real.sqrt ((p : ℝ) * (A'.card : ℝ) * (M.card : ℝ)) *
                (‖∑ b ∈ A', psi p (t * b)‖ * ‖∑ s ∈ S, psi p (-(t * s))‖) := by
              refine Finset.sum_le_sum fun t ht => ?_
              have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
              dsimp [F]
              rw [norm_mul, norm_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_right (bilinear_exp_sum_bound p M A' h0 ht0) (by positivity)
        _ = Real.sqrt ((p : ℝ) * (A'.card : ℝ) * (M.card : ℝ)) *
              ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0,
                ‖∑ b ∈ A', psi p (t * b)‖ * ‖∑ s ∈ S, psi p (-(t * s))‖ := by
              rw [← Finset.mul_sum]
        _ ≤ Real.sqrt ((p : ℝ) * (A'.card : ℝ) * (M.card : ℝ)) *
              ∑ t : ZMod p, ‖∑ b ∈ A', psi p (t * b)‖ * ‖∑ s ∈ S, psi p (-(t * s))‖ := by
              apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
              exact Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    have hcs : ∑ t : ZMod p, ‖∑ b ∈ A', psi p (t * b)‖ * ‖∑ s ∈ S, psi p (-(t * s))‖ ≤
        (p : ℝ) * Real.sqrt ((A'.card : ℝ) * (S.card : ℝ)) := by
      have hsq : (∑ t : ZMod p, ‖∑ b ∈ A', psi p (t * b)‖ * ‖∑ s ∈ S, psi p (-(t * s))‖) ^ 2 ≤
          ((p : ℝ) * (A'.card : ℝ)) * ((p : ℝ) * (S.card : ℝ)) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p))
          (fun t => ‖∑ b ∈ A', psi p (t * b)‖) (fun t => ‖∑ s ∈ S, psi p (-(t * s))‖)
        rw [parseval_indicator p A', parseval_indicator_neg p S] at h
        exact h
      have hsq' : (∑ t : ZMod p, ‖∑ b ∈ A', psi p (t * b)‖ * ‖∑ s ∈ S, psi p (-(t * s))‖) ^ 2 ≤
          ((p : ℝ) * Real.sqrt ((A'.card : ℝ) * (S.card : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      have hrhs0 : 0 ≤ (p : ℝ) * Real.sqrt ((A'.card : ℝ) * (S.card : ℝ)) := by positivity
      exact le_of_sq_le_sq hsq' hrhs0
    calc
      ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖F t‖
          ≤ Real.sqrt ((p : ℝ) * (A'.card : ℝ) * (M.card : ℝ)) *
              ((p : ℝ) * Real.sqrt ((A'.card : ℝ) * (S.card : ℝ))) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _))
      _ = (p : ℝ) * (Real.sqrt ((p : ℝ) * (A'.card : ℝ) * (M.card : ℝ)) *
            Real.sqrt ((A'.card : ℝ) * (S.card : ℝ))) := by ring
      _ = (p : ℝ) * Real.sqrt (((p : ℝ) * (M.card : ℝ) * (S.card : ℝ)) * (A'.card : ℝ) ^ 2) := by
            rw [← Real.sqrt_mul (by positivity)]
            congr 2
            ring
      _ = (p : ℝ) * (Real.sqrt ((p : ℝ) * (M.card : ℝ) * (S.card : ℝ)) * (A'.card : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hApos.le]
      _ = (p : ℝ) * Real.sqrt ((p : ℝ) * (M.card : ℝ) * (S.card : ℝ)) * (A'.card : ℝ) := by ring
  have hmaster : (p : ℝ) * (A'.card : ℝ) ^ 3 ≤
      (M.card : ℝ) * (S.card : ℝ) * (A'.card : ℝ) ^ 2 +
      (p : ℝ) * Real.sqrt ((p : ℝ) * (M.card : ℝ) * (S.card : ℝ)) * (A'.card : ℝ) := by
    calc
      (p : ℝ) * (A'.card : ℝ) ^ 3 ≤ (p : ℝ) * (Jset.card : ℝ) :=
        mul_le_mul_of_nonneg_left hJ_lower hppos.le
      _ ≤ _ := hJ_split.trans (add_le_add le_rfl htail)
  by_cases hcase : (p : ℝ) * (A'.card : ℝ) ^ 3 / 2 ≤
      (M.card : ℝ) * (S.card : ℝ) * (A'.card : ℝ) ^ 2
  · apply min_le_of_left_le
    have hA2 : (0 : ℝ) < (A'.card : ℝ) ^ 2 := sq_pos_of_pos hApos
    nlinarith
  · apply min_le_of_right_le
    have h2 : (p : ℝ) * (A'.card : ℝ) ^ 3 / 2 ≤
        (p : ℝ) * Real.sqrt ((p : ℝ) * (M.card : ℝ) * (S.card : ℝ)) * (A'.card : ℝ) := by
      linarith
    have h3 : (A'.card : ℝ) ^ 2 / 2 ≤ Real.sqrt ((p : ℝ) * (M.card : ℝ) * (S.card : ℝ)) := by
      have hpA : (0 : ℝ) < (p : ℝ) * (A'.card : ℝ) := mul_pos hppos hApos
      nlinarith
    have h4 : ((A'.card : ℝ) ^ 2 / 2) ^ 2 ≤ (p : ℝ) * (M.card : ℝ) * (S.card : ℝ) := by
      have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (A'.card : ℝ) ^ 2 / 2) h3 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (p : ℝ))]
    nlinarith

/-- Roche-Newton--Rudnev--Shkredov (2016) deduction of small-set sum-product from Rudnev. -/
theorem rrs_from_rudnev (hRud : RudnevStatement) :
    ∃ c_rrs : ℝ, 0 < c_rrs ∧
      ∀ (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (A' : Finset (ZMod p)),
        2 < p → (0 : ZMod p) ∉ A' → 1 ≤ A'.card →
        (A'.card : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 8) →
        let S := (A' ×ˢ A').image (fun z => z.1 + z.2)
        let M := (A' ×ˢ A').image (fun z => z.1 * z.2)
        c_rrs * (A'.card : ℝ) ^ ((6 : ℝ) / 5) ≤ max (S.card : ℝ) (M.card : ℝ) := by
  obtain ⟨C_R, hCR, hR⟩ := hRud
  refine ⟨min 1 ((3 * C_R) ^ (-(2 : ℝ) / 5)), by positivity, ?_⟩
  intro p _ _ A' hp2 h0 hA1 hAp S M
  have hApos : (0 : ℝ) < (A'.card : ℝ) := by exact_mod_cast (show 0 < A'.card by omega)
  have hA1R : (1 : ℝ) ≤ (A'.card : ℝ) := by exact_mod_cast hA1
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  by_cases hMbig : (A'.card : ℝ) ^ ((6 : ℝ) / 5) < (M.card : ℝ)
  · have hc1 : min 1 ((3 * C_R) ^ (-(2 : ℝ) / 5)) ≤ 1 := min_le_left _ _
    calc
      min 1 ((3 * C_R) ^ (-(2 : ℝ) / 5)) * (A'.card : ℝ) ^ ((6 : ℝ) / 5)
          ≤ 1 * (A'.card : ℝ) ^ ((6 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ ≤ (M.card : ℝ) := by linarith
      _ ≤ max (S.card : ℝ) (M.card : ℝ) := le_max_right _ _
  push Not at hMbig
  have hA_le_M : A'.card ≤ M.card := by
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (show 0 < A'.card by omega)
    have ha₀0 : a₀ ≠ 0 := fun h => h0 (h ▸ ha₀)
    have hinj : Set.InjOn (fun x : ZMod p => a₀ * x) (A' : Set (ZMod p)) :=
      fun _ _ _ _ heq => mul_left_cancel₀ ha₀0 heq
    have hsub : A'.image (fun x => a₀ * x) ⊆ M := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact Finset.mem_image.mpr ⟨(a₀, x), Finset.mem_product.mpr ⟨ha₀, hx⟩, rfl⟩
    calc
      A'.card = (A'.image (fun x => a₀ * x)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ M.card := Finset.card_le_card hsub
  have hA_le_S : A'.card ≤ S.card := by
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (show 0 < A'.card by omega)
    have hinj : Set.InjOn (fun x : ZMod p => a₀ + x) (A' : Set (ZMod p)) :=
      fun _ _ _ _ heq => add_left_cancel heq
    have hsub : A'.image (fun x => a₀ + x) ⊆ S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact Finset.mem_image.mpr ⟨(a₀, x), Finset.mem_product.mpr ⟨ha₀, hx⟩, rfl⟩
    calc
      A'.card = (A'.image (fun x => a₀ + x)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hMpos : (0 : ℝ) < (M.card : ℝ) := lt_of_lt_of_le hApos (by exact_mod_cast hA_le_M)
  have hSpos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le hApos (by exact_mod_cast hA_le_S)
  let Ainv : Finset (ZMod p) := A'.image (fun x => x⁻¹)
  have hAinv_card : Ainv.card = A'.card := by
    apply Finset.card_image_of_injOn
    intro x _ y _ heq
    simpa [inv_inv] using congrArg Inv.inv heq
  let P : Finset (ZMod p × ZMod p × ZMod p) := M ×ˢ (Ainv ×ˢ A')
  let planeMap : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p × ZMod p :=
    fun z => (z.1, -z.2.1, (1 : ZMod p), z.2.2)
  let Planes : Finset (ZMod p × ZMod p × ZMod p × ZMod p) := (Ainv ×ˢ (M ×ˢ A')).image planeMap
  have hplane_inj : Set.InjOn planeMap (↑(Ainv ×ˢ (M ×ˢ A'))) := by
    rintro ⟨u₁, v₁, w₁⟩ _ ⟨u₂, v₂, w₂⟩ _ heq
    dsimp [planeMap] at heq
    have h1 : u₁ = u₂ := congrArg Prod.fst heq
    have h2 : -v₁ = -v₂ := congrArg (fun x => x.2.1) heq
    have h3 : w₁ = w₂ := congrArg (fun x => x.2.2.2) heq
    have h2' : v₁ = v₂ := neg_injective h2
    subst h1; subst h2'; subst h3
    rfl
  have hP_card : P.card = M.card * A'.card ^ 2 := by
    simp only [P, Finset.card_product, hAinv_card]
    ring
  have hPl_card : Planes.card = M.card * A'.card ^ 2 := by
    rw [Finset.card_image_of_injOn hplane_inj]
    simp only [Finset.card_product, hAinv_card]
    ring
  have hP_le_p2 : P.card ≤ p ^ 2 := by
    have hPR : (P.card : ℝ) ≤ (p : ℝ) ^ 2 := by
      rw [hP_card]
      push_cast
      calc
        (M.card : ℝ) * (A'.card : ℝ) ^ 2
            ≤ (A'.card : ℝ) ^ ((6 : ℝ) / 5) * (A'.card : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hMbig (by positivity)
        _ = (A'.card : ℝ) ^ ((16 : ℝ) / 5) := by
              rw [← Real.rpow_natCast (A'.card : ℝ) 2, ← Real.rpow_add hApos]
              norm_num
        _ ≤ ((p : ℝ) ^ ((5 : ℝ) / 8)) ^ ((16 : ℝ) / 5) :=
              Real.rpow_le_rpow hApos.le hAp (by norm_num)
        _ = (p : ℝ) ^ 2 := by
              rw [← Real.rpow_mul hppos.le]
              norm_num
    exact_mod_cast hPR
  have hPl_nz : ∀ π ∈ Planes, (π.1 ≠ 0 ∨ π.2.1 ≠ 0 ∨ π.2.2.1 ≠ 0) := by
    intro π hπ
    rcases Finset.mem_image.mp hπ with ⟨z, _, rfl⟩
    right; right
    exact one_ne_zero
  have hPl_nonprop : ∀ π₁ ∈ Planes, ∀ π₂ ∈ Planes, π₁ ≠ π₂ →
      ¬∃ t : ZMod p, t ≠ 0 ∧ π₁ = (t * π₂.1, t * π₂.2.1, t * π₂.2.2.1, t * π₂.2.2.2) := by
    intro π₁ h₁ π₂ h₂ hne ⟨t, _, heq⟩
    rcases Finset.mem_image.mp h₁ with ⟨z₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨z₂, _, rfl⟩
    have h3 : (1 : ZMod p) = t * 1 := congrArg (fun x => x.2.2.1) heq
    rw [mul_one] at h3
    subst h3
    apply hne
    simpa [planeMap] using heq
  have hcol : ∀ x₀ v : ZMod p × ZMod p × ZMod p, (v.1 ≠ 0 ∨ v.2.1 ≠ 0 ∨ v.2.2 ≠ 0) →
      (P.filter (fun x => ∃ t : ZMod p, x = (x₀.1 + t * v.1, x₀.2.1 + t * v.2.1, x₀.2.2 + t * v.2.2))).card ≤
        M.card := by
    intro x₀ v hv
    rcases hv with hv1 | hv2 | hv3
    · have hinj : Set.InjOn (fun x : ZMod p × ZMod p × ZMod p => x.1) (↑(P.filter (fun x =>
          ∃ t : ZMod p, x = (x₀.1 + t * v.1, x₀.2.1 + t * v.2.1, x₀.2.2 + t * v.2.2)))) := by
        intro x₁ h₁ x₂ h₂ heq
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2 with ⟨t₁, ht₁⟩
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2 with ⟨t₂, ht₂⟩
        rw [ht₁, ht₂] at heq ⊢
        have ht : t₁ = t₂ := mul_right_cancel₀ hv1 (add_left_cancel heq)
        subst ht
        rfl
      have hsub : (P.filter (fun x => ∃ t : ZMod p,
          x = (x₀.1 + t * v.1, x₀.2.1 + t * v.2.1, x₀.2.2 + t * v.2.2))).image Prod.fst ⊆ M := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
      calc
        _ = ((P.filter _).image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ M.card := Finset.card_le_card hsub
    · have hinj : Set.InjOn (fun x : ZMod p × ZMod p × ZMod p => x.2.1) (↑(P.filter (fun x =>
          ∃ t : ZMod p, x = (x₀.1 + t * v.1, x₀.2.1 + t * v.2.1, x₀.2.2 + t * v.2.2)))) := by
        intro x₁ h₁ x₂ h₂ heq
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2 with ⟨t₁, ht₁⟩
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2 with ⟨t₂, ht₂⟩
        rw [ht₁, ht₂] at heq ⊢
        have ht : t₁ = t₂ := mul_right_cancel₀ hv2 (add_left_cancel heq)
        subst ht
        rfl
      have hsub : (P.filter (fun x => ∃ t : ZMod p,
          x = (x₀.1 + t * v.1, x₀.2.1 + t * v.2.1, x₀.2.2 + t * v.2.2))).image (fun x => x.2.1) ⊆ Ainv := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2).1
      calc
        _ = ((P.filter _).image (fun x => x.2.1)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Ainv.card := Finset.card_le_card hsub
        _ = A'.card := hAinv_card
        _ ≤ M.card := hA_le_M
    · have hinj : Set.InjOn (fun x : ZMod p × ZMod p × ZMod p => x.2.2) (↑(P.filter (fun x =>
          ∃ t : ZMod p, x = (x₀.1 + t * v.1, x₀.2.1 + t * v.2.1, x₀.2.2 + t * v.2.2)))) := by
        intro x₁ h₁ x₂ h₂ heq
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2 with ⟨t₁, ht₁⟩
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2 with ⟨t₂, ht₂⟩
        rw [ht₁, ht₂] at heq ⊢
        have ht : t₁ = t₂ := mul_right_cancel₀ hv3 (add_left_cancel heq)
        subst ht
        rfl
      have hsub : (P.filter (fun x => ∃ t : ZMod p,
          x = (x₀.1 + t * v.1, x₀.2.1 + t * v.2.1, x₀.2.2 + t * v.2.2))).image (fun x => x.2.2) ⊆ A' := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2).2
      calc
        _ = ((P.filter _).image (fun x => x.2.2)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ A'.card := Finset.card_le_card hsub
        _ ≤ M.card := hA_le_M
  have hInc_upper := hR p P Planes M.card hp2 (by rw [hP_card, hPl_card]) hP_le_p2 hPl_nz hPl_nonprop hcol
  -- Lower bound on incidences via Cauchy-Schwarz over s ∈ S
  let Tset : Finset (ZMod p × ZMod p × ZMod p) := M ×ˢ (Ainv ×ˢ A')
  let r : ZMod p → ℕ := fun s => (Tset.filter (fun w => w.2.1 * w.1 + w.2.2 = s)).card
  have hsum_r : A'.card ^ 3 ≤ ∑ s ∈ S, r s := by
    let g : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p :=
      fun z => (z.1 * z.2.1, z.2.1⁻¹, z.2.2)
    have hinj : Set.InjOn g (↑(A' ×ˢ (A' ×ˢ A'))) := by
      rintro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ heq
      have hb₁ : b₁ ∈ A' := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_coe.mp h₁)).2).1
      have hb₁0 : b₁ ≠ 0 := fun h => h0 (h ▸ hb₁)
      have h1 : a₁ * b₁ = a₂ * b₂ := congrArg Prod.fst heq
      have h2 : b₁⁻¹ = b₂⁻¹ := congrArg (fun x => x.2.1) heq
      have h3 : c₁ = c₂ := congrArg (fun x => x.2.2) heq
      have h2' : b₁ = b₂ := by simpa [inv_inv] using congrArg Inv.inv h2
      subst h2'; subst h3
      have ha : a₁ = a₂ := mul_right_cancel₀ hb₁0 h1
      subst ha
      rfl
    have hsub : (A' ×ˢ (A' ×ˢ A')).image g ⊆ Tset.filter (fun w => w.2.1 * w.1 + w.2.2 ∈ S) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨⟨a, b, c⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨ha, hbc⟩
      rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
      have hb0 : b ≠ 0 := fun h => h0 (h ▸ hb)
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, hc⟩⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
      · dsimp [g]
        have hval : b⁻¹ * (a * b) + c = a + c := by
          rw [mul_comm a b, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
        rw [hval]
        exact Finset.mem_image.mpr ⟨(a, c), Finset.mem_product.mpr ⟨ha, hc⟩, rfl⟩
    have hfib : (Tset.filter (fun w => w.2.1 * w.1 + w.2.2 ∈ S)).card = ∑ s ∈ S, r s := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun w => w.2.1 * w.1 + w.2.2) (t := S)]
      · refine Finset.sum_congr rfl fun s hs => ?_
        congr 1
        ext w
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hwT, _⟩, hws⟩
          exact ⟨hwT, hws⟩
        · rintro ⟨hwT, hws⟩
          exact ⟨⟨hwT, hws ▸ hs⟩, hws⟩
      · intro w hw
        exact (Finset.mem_filter.mp hw).2
    calc
      A'.card ^ 3 = (A' ×ˢ (A' ×ˢ A')).card := by
        rw [Finset.card_product, Finset.card_product]; ring
      _ = ((A' ×ˢ (A' ×ˢ A')).image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Tset.filter (fun w => w.2.1 * w.1 + w.2.2 ∈ S)).card := Finset.card_le_card hsub
      _ = ∑ s ∈ S, r s := hfib
  have hInc_ge_sq : ∑ s ∈ S, (r s) ^ 2 ≤
      ((P ×ˢ Planes).filter (fun z =>
        z.2.1 * z.1.1 + z.2.2.1 * z.1.2.1 + z.2.2.2.1 * z.1.2.2 = z.2.2.2.2)).card := by
    let pairs := (Tset ×ˢ Tset).filter (fun w =>
      w.1.2.1 * w.1.1 + w.1.2.2 = w.2.2.1 * w.2.1 + w.2.2.2 ∧ w.1.2.1 * w.1.1 + w.1.2.2 ∈ S)
    have hpairs_eq : pairs.card = ∑ s ∈ S, (r s) ^ 2 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun w => w.1.2.1 * w.1.1 + w.1.2.2) (t := S)]
      · refine Finset.sum_congr rfl fun s hs => ?_
        have heq : pairs.filter (fun w => w.1.2.1 * w.1.1 + w.1.2.2 = s) =
            (Tset.filter (fun w => w.2.1 * w.1 + w.2.2 = s)) ×ˢ
            (Tset.filter (fun w => w.2.1 * w.1 + w.2.2 = s)) := by
          ext ⟨w₁, w₂⟩
          simp only [pairs, Finset.mem_filter, Finset.mem_product]
          constructor
          · rintro ⟨⟨⟨hw₁, hw₂⟩, h1, _⟩, h2⟩
            exact ⟨⟨hw₁, h2⟩, ⟨hw₂, h1.symm.trans h2⟩⟩
          · rintro ⟨⟨hw₁, h1⟩, ⟨hw₂, h2⟩⟩
            exact ⟨⟨⟨hw₁, hw₂⟩, h1.trans h2.symm, h1.symm ▸ hs⟩, h1⟩
        rw [heq, Finset.card_product, sq]
      · intro w hw
        exact (Finset.mem_filter.mp hw).2.2
    rw [← hpairs_eq]
    let phi : (ZMod p × ZMod p × ZMod p) × (ZMod p × ZMod p × ZMod p) →
        (ZMod p × ZMod p × ZMod p) × (ZMod p × ZMod p × ZMod p × ZMod p) :=
      fun w => ((w.1.1, w.2.2.1, w.1.2.2), planeMap (w.1.2.1, w.2.1, w.2.2.2))
    have hinj : Set.InjOn phi (pairs : Set _) := by
      rintro ⟨⟨m₁, b₁, c₁⟩, ⟨m₂, b₂, c₂⟩⟩ _ ⟨⟨m₁', b₁', c₁'⟩, ⟨m₂', b₂', c₂'⟩⟩ _ heq
      dsimp [phi, planeMap] at heq
      have h1 : m₁ = m₁' := congrArg (fun x => x.1.1) heq
      have h2 : b₂ = b₂' := congrArg (fun x => x.1.2.1) heq
      have h3 : c₁ = c₁' := congrArg (fun x => x.1.2.2) heq
      have h4 : b₁ = b₁' := congrArg (fun x => x.2.1) heq
      have h5 : -m₂ = -m₂' := congrArg (fun x => x.2.2.1) heq
      have h6 : c₂ = c₂' := congrArg (fun x => x.2.2.2.2) heq
      have h5' : m₂ = m₂' := neg_injective h5
      subst h1; subst h2; subst h3; subst h4; subst h5'; subst h6
      rfl
    have hsub : pairs.image phi ⊆ (P ×ˢ Planes).filter (fun z =>
        z.2.1 * z.1.1 + z.2.2.1 * z.1.2.1 + z.2.2.2.1 * z.1.2.2 = z.2.2.2.2) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨⟨m₁, b₁, c₁⟩, ⟨m₂, b₂, c₂⟩⟩, hmem, rfl⟩
      rcases Finset.mem_filter.mp hmem with ⟨hprod, heq, _⟩
      rcases Finset.mem_product.mp hprod with ⟨hw₁, hw₂⟩
      rcases Finset.mem_product.mp hw₁ with ⟨hm₁, hbc₁⟩
      rcases Finset.mem_product.mp hbc₁ with ⟨hb₁, hc₁⟩
      rcases Finset.mem_product.mp hw₂ with ⟨hm₂, hbc₂⟩
      rcases Finset.mem_product.mp hbc₂ with ⟨hb₂, hc₂⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_product.mpr ⟨hm₁, Finset.mem_product.mpr ⟨hb₂, hc₁⟩⟩
      · exact Finset.mem_image.mpr ⟨(b₁, m₂, c₂),
          Finset.mem_product.mpr ⟨hb₁, Finset.mem_product.mpr ⟨hm₂, hc₂⟩⟩, rfl⟩
      · dsimp [phi, planeMap]
        dsimp only at heq
        linear_combination heq
    calc
      pairs.card = (pairs.image phi).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hcs_inc : (A'.card : ℝ) ^ 6 / (S.card : ℝ) ≤
      (((P ×ˢ Planes).filter (fun z =>
        z.2.1 * z.1.1 + z.2.2.1 * z.1.2.1 + z.2.2.2.1 * z.1.2.2 = z.2.2.2.2)).card : ℝ) := by
    rw [div_le_iff₀ hSpos]
    have hsumR : (A'.card : ℝ) ^ 3 ≤ ∑ s ∈ S, (r s : ℝ) := by exact_mod_cast hsum_r
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun s => (r s : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hsq
    have hincR : ∑ s ∈ S, (r s : ℝ) ^ 2 ≤
        (((P ×ˢ Planes).filter (fun z =>
          z.2.1 * z.1.1 + z.2.2.1 * z.1.2.1 + z.2.2.2.1 * z.1.2.2 = z.2.2.2.2)).card : ℝ) := by
      exact_mod_cast hInc_ge_sq
    calc
      (A'.card : ℝ) ^ 6 = ((A'.card : ℝ) ^ 3) ^ 2 := by ring
      _ ≤ (∑ s ∈ S, (r s : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hsumR 2
      _ ≤ (S.card : ℝ) * ∑ s ∈ S, (r s : ℝ) ^ 2 := hsq
      _ ≤ (S.card : ℝ) * _ := mul_le_mul_of_nonneg_left hincR hSpos.le
      _ = _ * (S.card : ℝ) := by ring
  -- Combine hcs_inc and hInc_upper; bound all three RHS terms by M^(3/2) * A'^3
  have hP_r : (P.card : ℝ) = (M.card : ℝ) * (A'.card : ℝ) ^ 2 := by
    rw [hP_card]; push_cast; rfl
  have hPl_r : (Planes.card : ℝ) = (M.card : ℝ) * (A'.card : ℝ) ^ 2 := by
    rw [hPl_card]; push_cast; rfl
  have hsqrtP : Real.sqrt (P.card : ℝ) * (Planes.card : ℝ) =
      (M.card : ℝ) ^ ((3 : ℝ) / 2) * (A'.card : ℝ) ^ 3 := by
    rw [hP_r, hPl_r, Real.sqrt_mul hMpos.le, Real.sqrt_sq hApos.le, Real.sqrt_eq_rpow]
    have hM32 : (M.card : ℝ) ^ ((1 : ℝ) / 2) * (M.card : ℝ) = (M.card : ℝ) ^ ((3 : ℝ) / 2) := by
      conv_lhs => rhs; rw [← Real.rpow_one (M.card : ℝ)]
      rw [← Real.rpow_add hMpos]
      norm_num
    calc
      (M.card : ℝ) ^ ((1 : ℝ) / 2) * (A'.card : ℝ) * ((M.card : ℝ) * (A'.card : ℝ) ^ 2)
          = ((M.card : ℝ) ^ ((1 : ℝ) / 2) * (M.card : ℝ)) * (A'.card : ℝ) ^ 3 := by ring
      _ = (M.card : ℝ) ^ ((3 : ℝ) / 2) * (A'.card : ℝ) ^ 3 := by rw [hM32]
  have hp_ge : (A'.card : ℝ) ^ ((8 : ℝ) / 5) ≤ (p : ℝ) := by
    have h := Real.rpow_le_rpow hApos.le hAp (by norm_num : (0 : ℝ) ≤ (8 : ℝ) / 5)
    rwa [← Real.rpow_mul hppos.le, show ((5 : ℝ) / 8) * ((8 : ℝ) / 5) = 1 by norm_num,
      Real.rpow_one] at h
  have hMhalf : (M.card : ℝ) ^ ((1 : ℝ) / 2) ≤ (A'.card : ℝ) ^ ((3 : ℝ) / 5) := by
    have h := Real.rpow_le_rpow hMpos.le hMbig (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
    rwa [← Real.rpow_mul hApos.le, show ((6 : ℝ) / 5) * ((1 : ℝ) / 2) = (3 : ℝ) / 5 by norm_num] at h
  have hterm1 : (P.card : ℝ) * (Planes.card : ℝ) / (p : ℝ) ≤
      (M.card : ℝ) ^ ((3 : ℝ) / 2) * (A'.card : ℝ) ^ 3 := by
    rw [hP_r, hPl_r, div_le_iff₀ hppos]
    have hM2 : (M.card : ℝ) * (M.card : ℝ) = (M.card : ℝ) ^ ((3 : ℝ) / 2) * (M.card : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hMpos, show ((3 : ℝ) / 2) + ((1 : ℝ) / 2) = (2 : ℕ) by norm_num,
        Real.rpow_natCast, sq]
    have hAexp : (A'.card : ℝ) ^ 4 = (A'.card : ℝ) ^ ((3 : ℝ) / 5) * (A'.card : ℝ) ^ 3 * (A'.card : ℝ) ^ ((2 : ℝ) / 5) := by
      rw [← Real.rpow_natCast (A'.card : ℝ) 4, ← Real.rpow_natCast (A'.card : ℝ) 3,
        ← Real.rpow_add hApos, ← Real.rpow_add hApos]
      norm_num
    have hA85 : (A'.card : ℝ) ^ ((3 : ℝ) / 5) * (A'.card : ℝ) ^ 3 * (A'.card : ℝ) ^ ((2 : ℝ) / 5) ≤
        (A'.card : ℝ) ^ 3 * (A'.card : ℝ) ^ ((8 : ℝ) / 5) := by
      have heq : (A'.card : ℝ) ^ ((3 : ℝ) / 5) * (A'.card : ℝ) ^ 3 * (A'.card : ℝ) ^ ((2 : ℝ) / 5) =
          (A'.card : ℝ) ^ 3 * (A'.card : ℝ) ^ ((5 : ℝ) / 5) := by
        calc
          _ = (A'.card : ℝ) ^ 3 * ((A'.card : ℝ) ^ ((3 : ℝ) / 5) * (A'.card : ℝ) ^ ((2 : ℝ) / 5)) := by ring
          _ = (A'.card : ℝ) ^ 3 * (A'.card : ℝ) ^ ((5 : ℝ) / 5) := by
                rw [← Real.rpow_add hApos]; norm_num
      rw [heq]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA1R (by norm_num)) (by positivity)
    calc
      (M.card : ℝ) * (A'.card : ℝ) ^ 2 * ((M.card : ℝ) * (A'.card : ℝ) ^ 2)
          = ((M.card : ℝ) * (M.card : ℝ)) * (A'.card : ℝ) ^ 4 := by ring
      _ = (M.card : ℝ) ^ ((3 : ℝ) / 2) * (M.card : ℝ) ^ ((1 : ℝ) / 2) * (A'.card : ℝ) ^ 4 := by rw [hM2]
      _ ≤ (M.card : ℝ) ^ ((3 : ℝ) / 2) * (A'.card : ℝ) ^ ((3 : ℝ) / 5) * (A'.card : ℝ) ^ 4 := by
            gcongr
      _ = (M.card : ℝ) ^ ((3 : ℝ) / 2) * ((A'.card : ℝ) ^ 3 * (A'.card : ℝ) ^ ((8 : ℝ) / 5)) := by
            have h4 : (A'.card : ℝ) ^ ((3 : ℝ) / 5) * (A'.card : ℝ) ^ 4 =
                (A'.card : ℝ) ^ 3 * (A'.card : ℝ) ^ ((8 : ℝ) / 5) := by
              rw [← Real.rpow_natCast (A'.card : ℝ) 4, ← Real.rpow_natCast (A'.card : ℝ) 3,
                ← Real.rpow_add hApos, ← Real.rpow_add hApos]
              norm_num
            rw [mul_assoc, h4]
      _ ≤ (M.card : ℝ) ^ ((3 : ℝ) / 2) * ((A'.card : ℝ) ^ 3 * (p : ℝ)) := by gcongr
      _ = (M.card : ℝ) ^ ((3 : ℝ) / 2) * (A'.card : ℝ) ^ 3 * (p : ℝ) := by ring
  have hterm3 : (M.card : ℝ) * (Planes.card : ℝ) ≤
      (M.card : ℝ) ^ ((3 : ℝ) / 2) * (A'.card : ℝ) ^ 3 := by
    rw [hPl_r]
    have hM2 : (M.card : ℝ) * (M.card : ℝ) = (M.card : ℝ) ^ ((3 : ℝ) / 2) * (M.card : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hMpos, show ((3 : ℝ) / 2) + ((1 : ℝ) / 2) = (2 : ℕ) by norm_num,
        Real.rpow_natCast, sq]
    have hA23 : (A'.card : ℝ) ^ ((3 : ℝ) / 5) * (A'.card : ℝ) ^ 2 ≤ (A'.card : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast (A'.card : ℝ) 2, ← Real.rpow_natCast (A'.card : ℝ) 3,
        ← Real.rpow_add hApos]
      exact Real.rpow_le_rpow_of_exponent_le hA1R (by norm_num)
    calc
      (M.card : ℝ) * ((M.card : ℝ) * (A'.card : ℝ) ^ 2)
          = (M.card : ℝ) ^ ((3 : ℝ) / 2) * ((M.card : ℝ) ^ ((1 : ℝ) / 2) * (A'.card : ℝ) ^ 2) := by
            rw [← mul_assoc, hM2]; ring
      _ ≤ (M.card : ℝ) ^ ((3 : ℝ) / 2) * ((A'.card : ℝ) ^ ((3 : ℝ) / 5) * (A'.card : ℝ) ^ 2) := by gcongr
      _ ≤ (M.card : ℝ) ^ ((3 : ℝ) / 2) * (A'.card : ℝ) ^ 3 := by gcongr
  have hbound : (A'.card : ℝ) ^ 6 / (S.card : ℝ) ≤
      (3 * C_R) * ((M.card : ℝ) ^ ((3 : ℝ) / 2) * (A'.card : ℝ) ^ 3) := by
    calc
      (A'.card : ℝ) ^ 6 / (S.card : ℝ)
          ≤ C_R * ((P.card : ℝ) * (Planes.card : ℝ) / (p : ℝ) +
              Real.sqrt (P.card : ℝ) * (Planes.card : ℝ) + (M.card : ℝ) * (Planes.card : ℝ)) :=
            hcs_inc.trans hInc_upper
      _ ≤ C_R * ((M.card : ℝ) ^ ((3 : ℝ) / 2) * (A'.card : ℝ) ^ 3 +
              (M.card : ℝ) ^ ((3 : ℝ) / 2) * (A'.card : ℝ) ^ 3 +
              (M.card : ℝ) ^ ((3 : ℝ) / 2) * (A'.card : ℝ) ^ 3) := by
            rw [hsqrtP]
            exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hterm1 le_rfl) hterm3) hCR.le
      _ = (3 * C_R) * ((M.card : ℝ) ^ ((3 : ℝ) / 2) * (A'.card : ℝ) ^ 3) := by ring
  let Z : ℝ := max (S.card : ℝ) (M.card : ℝ)
  have hZpos : 0 < Z := lt_of_lt_of_le hSpos (le_max_left _ _)
  have hS_le_Z : (S.card : ℝ) ≤ Z := le_max_left _ _
  have hM_le_Z : (M.card : ℝ) ≤ Z := le_max_right _ _
  have hZ52 : (A'.card : ℝ) ^ 3 ≤ (3 * C_R) * Z ^ ((5 : ℝ) / 2) := by
    have h1 : (A'.card : ℝ) ^ 6 ≤ (3 * C_R) * ((S.card : ℝ) * (M.card : ℝ) ^ ((3 : ℝ) / 2)) * (A'.card : ℝ) ^ 3 := by
      have h' := (div_le_iff₀ hSpos).mp hbound
      linarith
    have h2 : (A'.card : ℝ) ^ 3 ≤ (3 * C_R) * ((S.card : ℝ) * (M.card : ℝ) ^ ((3 : ℝ) / 2)) := by
      have hA3 : (0 : ℝ) < (A'.card : ℝ) ^ 3 := by positivity
      nlinarith
    have h3 : (S.card : ℝ) * (M.card : ℝ) ^ ((3 : ℝ) / 2) ≤ Z ^ ((5 : ℝ) / 2) := by
      calc
        (S.card : ℝ) * (M.card : ℝ) ^ ((3 : ℝ) / 2)
            ≤ Z * Z ^ ((3 : ℝ) / 2) :=
              mul_le_mul hS_le_Z (Real.rpow_le_rpow hMpos.le hM_le_Z (by norm_num)) (by positivity) hZpos.le
        _ = Z ^ ((5 : ℝ) / 2) := by
              conv_lhs => lhs; rw [← Real.rpow_one Z]
              rw [← Real.rpow_add hZpos]
              norm_num
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hdiv : (3 * C_R) ^ (-1 : ℝ) * (A'.card : ℝ) ^ 3 ≤ Z ^ ((5 : ℝ) / 2) := by
    rw [Real.rpow_neg_one]
    have h3C : 0 < 3 * C_R := by positivity
    rw [← div_eq_inv_mul, div_le_iff₀' h3C]
    exact hZ52
  have h3Cpos : 0 < 3 * C_R := mul_pos (by norm_num) hCR
  have hdiv0 : 0 ≤ (3 * C_R) ^ (-1 : ℝ) * (A'.card : ℝ) ^ 3 :=
    mul_nonneg (Real.rpow_nonneg h3Cpos.le _) (pow_nonneg hApos.le 3)
  have hpow := Real.rpow_le_rpow hdiv0 hdiv (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 5)
  rw [Real.mul_rpow (Real.rpow_nonneg h3Cpos.le _) (pow_nonneg hApos.le 3),
    ← Real.rpow_mul h3Cpos.le, ← Real.rpow_mul hZpos.le,
    ← Real.rpow_natCast (A'.card : ℝ) 3, ← Real.rpow_mul hApos.le] at hpow
  have hexp1 : (-1 : ℝ) * ((2 : ℝ) / 5) = -(2 : ℝ) / 5 := by norm_num
  have hexp2 : ((3 : ℕ) : ℝ) * ((2 : ℝ) / 5) = (6 : ℝ) / 5 := by norm_num
  have hexp3 : ((5 : ℝ) / 2) * ((2 : ℝ) / 5) = 1 := by norm_num
  rw [hexp1, hexp2, hexp3, Real.rpow_one] at hpow
  have hmin : min 1 ((3 * C_R) ^ (-(2 : ℝ) / 5)) ≤ (3 * C_R) ^ (-(2 : ℝ) / 5) := min_le_right _ _
  calc
    min 1 ((3 * C_R) ^ (-(2 : ℝ) / 5)) * (A'.card : ℝ) ^ ((6 : ℝ) / 5)
        ≤ (3 * C_R) ^ (-(2 : ℝ) / 5) * (A'.card : ℝ) ^ ((6 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right hmin (Real.rpow_nonneg hApos.le _)
    _ ≤ Z := hpow

/-- Bourgain--Glibichuk--Konyagin (2006) prime-field sum-product theorem from Rudnev. -/
theorem bgk_from_rudnev (hRud : RudnevStatement) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (A : Finset (ZMod p)),
        1 ≤ A.card → (A.card : ℝ) ≤ (p : ℝ) ^ (1 - δ) →
        C * (A.card : ℝ) ^ (1 + ε) ≤
          max (((A ×ˢ A).image (fun z => z.1 + z.2)).card : ℝ)
              (((A ×ˢ A).image (fun z => z.1 * z.2)).card : ℝ) := by
  obtain ⟨c_rrs, hc_rrs, hrrs⟩ := rrs_from_rudnev hRud
  intro δ hδ0 hδ1
  let ε : ℝ := min ((1 : ℝ) / 5) (δ / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε15 : ε ≤ (1 : ℝ) / 5 := min_le_left _ _
  have hεδ : ε ≤ δ / 2 := min_le_right _ _
  let C : ℝ := min ((4 : ℝ) ^ (-ε)) (min (c_rrs * ((4 : ℝ) / 5) ^ ((6 : ℝ) / 5))
    ((1 / 2 : ℝ) * ((4 : ℝ) / 5) ^ ((6 : ℝ) / 5)))
  have hC0 : 0 < C := by positivity
  refine ⟨ε, C, hε0, hC0, ?_⟩
  intro p _ hp A hA1 hAp
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (show 0 < A.card by omega)
  have hA1R : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA1
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hA_le_sum : A.card ≤ ((A ×ˢ A).image (fun z => z.1 + z.2)).card := by
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have hinj : Set.InjOn (fun x : ZMod p => a₀ + x) (A : Set (ZMod p)) :=
      fun _ _ _ _ heq => add_left_cancel heq
    have hsub : A.image (fun x => a₀ + x) ⊆ (A ×ˢ A).image (fun z => z.1 + z.2) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact Finset.mem_image.mpr ⟨(a₀, x), Finset.mem_product.mpr ⟨ha₀, hx⟩, rfl⟩
    calc
      A.card = (A.image (fun x => a₀ + x)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  by_cases hAsmall : A.card ≤ 4
  · have hC1 : C ≤ (4 : ℝ) ^ (-ε) := min_le_left _ _
    have hA4 : (A.card : ℝ) ≤ 4 := by exact_mod_cast hAsmall
    have hpow : (A.card : ℝ) ^ (1 + ε) ≤ (4 : ℝ) ^ ε * (A.card : ℝ) := by
      rw [Real.rpow_add hApos, Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hApos.le hA4 hε0.le) hApos.le
    calc
      C * (A.card : ℝ) ^ (1 + ε)
          ≤ (4 : ℝ) ^ (-ε) * ((4 : ℝ) ^ ε * (A.card : ℝ)) :=
            mul_le_mul hC1 hpow (by positivity) (by positivity)
      _ = ((4 : ℝ) ^ (-ε) * (4 : ℝ) ^ ε) * (A.card : ℝ) := by ring
      _ = (A.card : ℝ) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ (((A ×ˢ A).image (fun z => z.1 + z.2)).card : ℝ) := by exact_mod_cast hA_le_sum
      _ ≤ max _ _ := le_max_left _ _
  have hA5 : 5 ≤ A.card := by omega
  have hp2 : 2 < p := by
    by_contra hle
    have hp_le : p ≤ 2 := by omega
    have hcard_le : A.card ≤ p := by
      calc A.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ A
        _ = p := ZMod.card p
    omega
  let A' : Finset (ZMod p) := A.erase 0
  have h0 : (0 : ZMod p) ∉ A' := Finset.notMem_erase 0 A
  have hA'_ge : A.card - 1 ≤ A'.card := Finset.pred_card_le_card_erase
  have hA'4 : 4 ≤ A'.card := by omega
  have hA'pos : (0 : ℝ) < (A'.card : ℝ) := by exact_mod_cast (show 0 < A'.card by omega)
  have hA'1R : (1 : ℝ) ≤ (A'.card : ℝ) := by exact_mod_cast (show 1 ≤ A'.card by omega)
  have hA'_ratio : ((4 : ℝ) / 5) * (A.card : ℝ) ≤ (A'.card : ℝ) := by
    have h1 : (A.card : ℝ) - 1 ≤ (A'.card : ℝ) := by
      have h2 : A.card ≤ A'.card + 1 := by omega
      have h3 : (A.card : ℝ) ≤ (A'.card : ℝ) + 1 := by exact_mod_cast h2
      linarith
    have h5 : (5 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA5
    linarith
  have hA'_le_A : (A'.card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.erase_subset 0 A)
  let S' := (A' ×ˢ A').image (fun z => z.1 + z.2)
  let M' := (A' ×ˢ A').image (fun z => z.1 * z.2)
  have hS'_le : (S'.card : ℝ) ≤ (((A ×ˢ A).image (fun z => z.1 + z.2)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.image_subset_image
      (Finset.product_subset_product (Finset.erase_subset 0 A) (Finset.erase_subset 0 A)))
  have hM'_le : (M'.card : ℝ) ≤ (((A ×ˢ A).image (fun z => z.1 * z.2)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.image_subset_image
      (Finset.product_subset_product (Finset.erase_subset 0 A) (Finset.erase_subset 0 A)))
  have hmax_le : max (S'.card : ℝ) (M'.card : ℝ) ≤
      max (((A ×ˢ A).image (fun z => z.1 + z.2)).card : ℝ)
          (((A ×ˢ A).image (fun z => z.1 * z.2)).card : ℝ) :=
    max_le_max hS'_le hM'_le
  by_cases hsmall : (A'.card : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 8)
  · have h1 := hrrs p A' hp2 h0 (by omega) hsmall
    have hC2 : C ≤ c_rrs * ((4 : ℝ) / 5) ^ ((6 : ℝ) / 5) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hexp : (A.card : ℝ) ^ (1 + ε) ≤ (A.card : ℝ) ^ ((6 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le hA1R (by linarith)
    have hrat : ((4 : ℝ) / 5) ^ ((6 : ℝ) / 5) * (A.card : ℝ) ^ ((6 : ℝ) / 5) ≤
        (A'.card : ℝ) ^ ((6 : ℝ) / 5) := by
      rw [← Real.mul_rpow (by norm_num) hApos.le]
      exact Real.rpow_le_rpow (by positivity) hA'_ratio (by norm_num)
    calc
      C * (A.card : ℝ) ^ (1 + ε)
          ≤ (c_rrs * ((4 : ℝ) / 5) ^ ((6 : ℝ) / 5)) * (A.card : ℝ) ^ ((6 : ℝ) / 5) :=
            mul_le_mul hC2 hexp (by positivity) (by positivity)
      _ = c_rrs * (((4 : ℝ) / 5) ^ ((6 : ℝ) / 5) * (A.card : ℝ) ^ ((6 : ℝ) / 5)) := by ring
      _ ≤ c_rrs * (A'.card : ℝ) ^ ((6 : ℝ) / 5) := mul_le_mul_of_nonneg_left hrat hc_rrs.le
      _ ≤ max (S'.card : ℝ) (M'.card : ℝ) := h1
      _ ≤ _ := hmax_le
  · push Not at hsmall
    have hg := garaev_sum_product p A' h0
    let Z' : ℝ := max (S'.card : ℝ) (M'.card : ℝ)
    have hZ'0 : 0 ≤ Z' := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
    have hMS_le : (M'.card : ℝ) * (S'.card : ℝ) ≤ Z' ^ 2 := by
      rw [sq]
      exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (Nat.cast_nonneg _) hZ'0
    have hmin_le : min ((p : ℝ) * (A'.card : ℝ) / 2) ((A'.card : ℝ) ^ 4 / (4 * (p : ℝ))) ≤ Z' ^ 2 :=
      hg.trans hMS_le
    have hC3 : C ≤ (1 / 2 : ℝ) * ((4 : ℝ) / 5) ^ ((6 : ℝ) / 5) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hC3_eps : C ≤ (1 / 2 : ℝ) * ((4 : ℝ) / 5) ^ (1 + ε) := by
      refine hC3.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have hZ'_ge : (1 / 2 : ℝ) * (A'.card : ℝ) ^ (1 + ε) ≤ Z' := by
      by_cases hbr : (p : ℝ) * (A'.card : ℝ) / 2 ≤ (A'.card : ℝ) ^ 4 / (4 * (p : ℝ))
      · rw [min_eq_left hbr] at hmin_le
        have hA'p : (A'.card : ℝ) ≤ (p : ℝ) ^ (1 - δ) := hA'_le_A.trans hAp
        have hp_lb : (A'.card : ℝ) ^ (1 + δ) ≤ (p : ℝ) := by
          have h1 : (A'.card : ℝ) ^ ((1 : ℝ) / (1 - δ)) ≤ (p : ℝ) := by
            have h := Real.rpow_le_rpow hA'pos.le hA'p (div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ 1 - δ))
            rwa [← Real.rpow_mul hppos.le, mul_one_div_cancel (by linarith : 1 - δ ≠ 0),
              Real.rpow_one] at h
          have hexp : 1 + δ ≤ 1 / (1 - δ) := by
            rw [le_div_iff₀ (by linarith : 0 < 1 - δ)]
            nlinarith
          exact (Real.rpow_le_rpow_of_exponent_le hA'1R hexp).trans h1
        have hsq : ((1 / 2 : ℝ) * (A'.card : ℝ) ^ (1 + ε)) ^ 2 ≤ Z' ^ 2 := by
          calc
            ((1 / 2 : ℝ) * (A'.card : ℝ) ^ (1 + ε)) ^ 2
                = (1 / 4 : ℝ) * ((A'.card : ℝ) ^ (1 + ε)) ^ 2 := by ring
            _ = (1 / 4 : ℝ) * (A'.card : ℝ) ^ (2 + 2 * ε) := by
                  rw [← Real.rpow_natCast ((A'.card : ℝ) ^ (1 + ε)) 2,
                    ← Real.rpow_mul hA'pos.le]
                  congr 2; ring
            _ ≤ (1 / 2 : ℝ) * (A'.card : ℝ) ^ (2 + δ) := by
                  exact mul_le_mul (by norm_num)
                    (Real.rpow_le_rpow_of_exponent_le hA'1R (by linarith))
                    (Real.rpow_nonneg hA'pos.le _) (by norm_num)
            _ = (A'.card : ℝ) ^ (1 + δ) * (A'.card : ℝ) / 2 := by
                  rw [show (2 : ℝ) + δ = (1 + δ) + 1 by ring, Real.rpow_add hA'pos, Real.rpow_one]
                  ring
            _ ≤ (p : ℝ) * (A'.card : ℝ) / 2 := by gcongr
            _ ≤ Z' ^ 2 := hmin_le
        exact le_of_sq_le_sq hsq hZ'0
      · push Not at hbr
        rw [min_eq_right hbr.le] at hmin_le
        have hp_ub : (p : ℝ) ≤ (A'.card : ℝ) ^ ((8 : ℝ) / 5) := by
          have h := Real.rpow_le_rpow (Real.rpow_nonneg hppos.le _) hsmall.le
            (by norm_num : (0 : ℝ) ≤ (8 : ℝ) / 5)
          rwa [← Real.rpow_mul hppos.le, show ((5 : ℝ) / 8) * ((8 : ℝ) / 5) = 1 by norm_num,
            Real.rpow_one] at h
        have hsq : ((1 / 2 : ℝ) * (A'.card : ℝ) ^ (1 + ε)) ^ 2 ≤ Z' ^ 2 := by
          calc
            ((1 / 2 : ℝ) * (A'.card : ℝ) ^ (1 + ε)) ^ 2
                = (1 / 4 : ℝ) * (A'.card : ℝ) ^ (2 + 2 * ε) := by
                  rw [mul_pow, ← Real.rpow_natCast ((A'.card : ℝ) ^ (1 + ε)) 2,
                    ← Real.rpow_mul hA'pos.le]
                  norm_num; ring_nf
            _ ≤ (1 / 4 : ℝ) * (A'.card : ℝ) ^ ((12 : ℝ) / 5) := by
                  exact mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hA'1R (by linarith)) (by norm_num)
            _ = (A'.card : ℝ) ^ 4 / (4 * (A'.card : ℝ) ^ ((8 : ℝ) / 5)) := by
                  have hden : 0 < 4 * (A'.card : ℝ) ^ ((8 : ℝ) / 5) :=
                    mul_pos (by norm_num) (Real.rpow_pos_of_pos hA'pos _)
                  rw [eq_div_iff hden.ne', ← Real.rpow_natCast (A'.card : ℝ) 4]
                  calc
                    (1 / 4 : ℝ) * (A'.card : ℝ) ^ ((12 : ℝ) / 5) * (4 * (A'.card : ℝ) ^ ((8 : ℝ) / 5))
                        = (A'.card : ℝ) ^ ((12 : ℝ) / 5) * (A'.card : ℝ) ^ ((8 : ℝ) / 5) := by ring
                    _ = (A'.card : ℝ) ^ ((4 : ℕ) : ℝ) := by rw [← Real.rpow_add hA'pos]; norm_num
            _ ≤ (A'.card : ℝ) ^ 4 / (4 * (p : ℝ)) := by
                  exact div_le_div_of_nonneg_left (pow_nonneg hA'pos.le 4)
                    (mul_pos (by norm_num) hppos)
                    (mul_le_mul_of_nonneg_left hp_ub (by norm_num))
            _ ≤ Z' ^ 2 := hmin_le
        exact le_of_sq_le_sq hsq hZ'0
    have hrat : ((4 : ℝ) / 5) ^ (1 + ε) * (A.card : ℝ) ^ (1 + ε) ≤ (A'.card : ℝ) ^ (1 + ε) := by
      rw [← Real.mul_rpow (by norm_num) hApos.le]
      exact Real.rpow_le_rpow (mul_nonneg (by norm_num) hApos.le) hA'_ratio (by linarith)
    calc
      C * (A.card : ℝ) ^ (1 + ε)
          ≤ ((1 / 2 : ℝ) * ((4 : ℝ) / 5) ^ (1 + ε)) * (A.card : ℝ) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_right hC3_eps (Real.rpow_nonneg hApos.le _)
      _ = (1 / 2 : ℝ) * (((4 : ℝ) / 5) ^ (1 + ε) * (A.card : ℝ) ^ (1 + ε)) := by ring
      _ ≤ (1 / 2 : ℝ) * (A'.card : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_left hrat (by norm_num)
      _ ≤ Z' := hZ'_ge
      _ ≤ _ := hmax_le

end

end Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.SumProductFromRudnev
