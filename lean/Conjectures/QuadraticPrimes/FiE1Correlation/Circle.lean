import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace FiE1CircleParamProof

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma exists_sq_add_sq {p : ℕ} [Fact p.Prime] (s : ZMod p) :
    ∃ w : ZMod p × ZMod p, w.1 ^ 2 + w.2 ^ 2 = s := by
  let S₁ : Finset (ZMod p) := Finset.univ.image (fun u : ZMod p => u ^ 2)
  let S₂ : Finset (ZMod p) := S₁.image (fun y : ZMod p => s - y)
  have h0mem : (0 : ZMod p) ∈ S₁ := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by ring⟩
  have hfib : ∀ y ∈ S₁, (Finset.univ.filter (fun u : ZMod p => u ^ 2 = y)).card ≤
      if y = 0 then 1 else 2 := by
    intro y hy
    split_ifs with hy0
    · subst hy0
      have hsub : Finset.univ.filter (fun u : ZMod p => u ^ 2 = 0) ⊆ ({0} : Finset (ZMod p)) := by
        intro u hu
        have hsq : u ^ 2 = 0 := (Finset.mem_filter.mp hu).2
        have : u = 0 := mul_self_eq_zero.mp (by simpa [sq] using hsq)
        simp [this]
      exact (Finset.card_le_card hsub).trans (by simp)
    · obtain ⟨u₀, _, hu₀⟩ := Finset.mem_image.mp hy
      have hsub : Finset.univ.filter (fun u : ZMod p => u ^ 2 = y) ⊆
          ({u₀, -u₀} : Finset (ZMod p)) := by
        intro u hu
        have hsq : u ^ 2 = u₀ ^ 2 := ((Finset.mem_filter.mp hu).2).trans hu₀.symm
        have hfac : (u - u₀) * (u + u₀) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · have : u = u₀ := sub_eq_zero.mp h1
          simp [this]
        · have : u = -u₀ := eq_neg_of_add_eq_zero_left h2
          simp [this]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hcard_univ : Fintype.card (ZMod p) ≤ 2 * S₁.card - 1 := by
    have hsum : (Finset.univ : Finset (ZMod p)).card =
        ∑ y ∈ S₁, (Finset.univ.filter (fun u : ZMod p => u ^ 2 = y)).card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun u : ZMod p => u ^ 2)
        (fun u _ => Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)]
    have hle : (Finset.univ : Finset (ZMod p)).card ≤ ∑ y ∈ S₁, (if y = 0 then 1 else 2) := by
      rw [hsum]
      exact Finset.sum_le_sum hfib
    have hsplit : (∑ y ∈ S₁, if y = 0 then 1 else 2) = 1 + 2 * (S₁.card - 1) := by
      rw [← Finset.add_sum_erase _ _ h0mem]
      simp only [ite_true]
      have hrest : (∑ y ∈ S₁.erase 0, if y = 0 then 1 else 2) = ∑ _y ∈ S₁.erase 0, 2 := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have hne : y ≠ 0 := (Finset.mem_erase.mp hy).1
        simp [hne]
      rw [hrest, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0mem]
      ring
    have hS1pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, h0mem⟩
    rw [Finset.card_univ] at hle
    rw [hsplit] at hle
    omega
  have hS2card : S₂.card = S₁.card := Finset.card_image_of_injective S₁ (sub_right_injective)
  have hnotdisj : ¬ Disjoint S₁ S₂ := by
    intro hdisj
    have hu : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
    have hle : (S₁ ∪ S₂).card ≤ Fintype.card (ZMod p) := by
      simpa using Finset.card_le_univ (S₁ ∪ S₂)
    have hS1pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, h0mem⟩
    omega
  obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnotdisj
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz1
  obtain ⟨y, hy1, hy2⟩ := Finset.mem_image.mp hz2
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy1
  refine ⟨(u, v), ?_⟩
  linear_combination -hy2

private lemma abs_quadraticChar_le_one {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    |quadraticChar (ZMod p) x| ≤ 1 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hsq : quadraticChar (ZMod p) x ^ 2 = 1 := quadraticChar_sq_one hx
    rw [abs_le]
    constructor <;> nlinarith

private lemma card_sq_eq_neg_one_le_two {p : ℕ} [Fact p.Prime] :
    (Finset.univ.filter (fun t : ZMod p => 1 + t ^ 2 = 0)).card ≤ 2 := by
  set B := Finset.univ.filter (fun t : ZMod p => 1 + t ^ 2 = 0)
  by_cases hne : B.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have h0 : 1 + t₀ ^ 2 = 0 := (Finset.mem_filter.mp ht₀).2
    have hsub : B ⊆ ({t₀, -t₀} : Finset (ZMod p)) := by
      intro t ht
      have h1 : 1 + t ^ 2 = 0 := (Finset.mem_filter.mp ht).2
      have hfac : (t - t₀) * (t + t₀) = 0 := by linear_combination h1 - h0
      rcases mul_eq_zero.mp hfac with ha | hb
      · simp [sub_eq_zero.mp ha]
      · simp [eq_neg_of_add_eq_zero_left hb]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

end FiE1CircleParamProof

theorem FiE1CircleHelper.circleParam : (∀ (p : ℕ) [Fact p.Prime], 2 < p →
let V := ZMod p × ZMod p
let N := fun x : V => x.1^2 + x.2^2
∀ a : ZMod p, a ≠ 0 →
let b := fun x : V => a / N x
let T : Polynomial (ZMod p) := Polynomial.X
let H := 1 + T^2
let R := fun (w : V) => Polynomial.C w.1 * (1-T^2) - Polynomial.C (2*w.2)*T
let S := fun (w : V) => Polynomial.C w.2 * (1-T^2) + Polynomial.C (2*w.1)*T
let G := fun (s : ZMod p) (w x : V) =>
  Polynomial.C (4*b x*a/s) * H^2 -
    (Polynomial.C (N x+s-b x-a/s)*H - Polynomial.C (2*x.1)*R w - Polynomial.C (2*x.2)*S w)^2
let D := fun (x z : V) => 4*b x*b z - (N (x-z)-b x-b z)^2
let χ := quadraticChar (ZMod p)
∀ s : ZMod p, s ≠ 0 → ∃ w : V, N w = s ∧ ∀ x y : V, N x ≠ 0 → N y ≠ 0 →
  |(∑ z ∈ Finset.univ.filter (fun z : V => N z = s), χ (D x z * D y z)) -
    (∑ t : ZMod p, χ ((G s w x * G s w y).eval t))| ≤ (3 : ℤ)) := by
  intro p hp hp2 V N a ha b T H R S G D χ s hs
  have h2 : (2 : ZMod p) ≠ 0 := FiE1CircleParamProof.two_ne_zero_zmod hp2
  obtain ⟨w, hw⟩ := FiE1CircleParamProof.exists_sq_add_sq s
  refine ⟨w, hw, fun x y hx hy => ?_⟩
  let φ : ZMod p → V := fun t =>
    ((w.1 * (1 - t ^ 2) - 2 * w.2 * t) / (1 + t ^ 2),
     (w.2 * (1 - t ^ 2) + 2 * w.1 * t) / (1 + t ^ 2))
  let ψ : V → ZMod p := fun z =>
    (w.1 * z.2 - w.2 * z.1) / (s + w.1 * z.1 + w.2 * z.2)
  let C : Finset V := Finset.univ.filter (fun z : V => N z = s)
  let A : Finset (ZMod p) := Finset.univ.filter (fun t : ZMod p => 1 + t ^ 2 ≠ 0)
  let B : Finset (ZMod p) := Finset.univ.filter (fun t : ZMod p => 1 + t ^ 2 = 0)
  have hnegw_mem : (-w) ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (-w.1) ^ 2 + (-w.2) ^ 2 = s
    linear_combination hw
  have hφ_norm : ∀ t : ZMod p, 1 + t ^ 2 ≠ 0 → N (φ t) = s := by
    intro t ht
    change ((w.1 * (1 - t ^ 2) - 2 * w.2 * t) / (1 + t ^ 2)) ^ 2 +
      ((w.2 * (1 - t ^ 2) + 2 * w.1 * t) / (1 + t ^ 2)) ^ 2 = s
    field_simp
    linear_combination (1 + t ^ 2) ^ 2 * hw
  have hφ_ne : ∀ t : ZMod p, 1 + t ^ 2 ≠ 0 → φ t ≠ -w := by
    intro t ht heq
    have h1 : (w.1 * (1 - t ^ 2) - 2 * w.2 * t) / (1 + t ^ 2) = -w.1 := congrArg Prod.fst heq
    have h2' : (w.2 * (1 - t ^ 2) + 2 * w.1 * t) / (1 + t ^ 2) = -w.2 := congrArg Prod.snd heq
    have h1' : 2 * (w.1 - w.2 * t) = 0 := by
      have := (div_eq_iff ht).mp h1
      linear_combination this
    have h2'' : 2 * (w.2 + w.1 * t) = 0 := by
      have := (div_eq_iff ht).mp h2'
      linear_combination this
    have ha1 : w.1 - w.2 * t = 0 := (mul_eq_zero.mp h1').resolve_left h2
    have ha2 : w.2 + w.1 * t = 0 := (mul_eq_zero.mp h2'').resolve_left h2
    have hw1 : w.1 * (1 + t ^ 2) = 0 := by linear_combination ha1 + t * ha2
    have hw2 : w.2 * (1 + t ^ 2) = 0 := by linear_combination ha2 - t * ha1
    have h01 : w.1 = 0 := (mul_eq_zero.mp hw1).resolve_right ht
    have h02 : w.2 = 0 := (mul_eq_zero.mp hw2).resolve_right ht
    apply hs
    have : w.1 ^ 2 + w.2 ^ 2 = s := hw
    rw [h01, h02] at this
    simpa using this.symm
  have hdenom_ne : ∀ z ∈ C.erase (-w), s + w.1 * z.1 + w.2 * z.2 ≠ 0 := by
    intro z hz hzero
    have hzne : z ≠ -w := (Finset.mem_erase.mp hz).1
    have hzn : z.1 ^ 2 + z.2 ^ 2 = s := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
    have hdet2 : (w.1 * z.2 - w.2 * z.1) ^ 2 = 0 := by
      linear_combination (w.1 ^ 2 + w.2 ^ 2) * hzn + s * hw
        - (w.1 * z.1 + w.2 * z.2 - s) * hzero
    have hdet : w.1 * z.2 - w.2 * z.1 = 0 := mul_self_eq_zero.mp (by simpa [sq] using hdet2)
    have hcz1 : s * (z.1 + w.1) = 0 := by
      linear_combination -z.1 * hw + w.1 * hzero - w.2 * hdet
    have hcz2 : s * (z.2 + w.2) = 0 := by
      linear_combination -z.2 * hw + w.2 * hzero + w.1 * hdet
    have hz1 : z.1 = -w.1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hcz1).resolve_left hs)
    have hz2 : z.2 = -w.2 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hcz2).resolve_left hs)
    exact hzne (Prod.ext hz1 hz2)
  have h1p_eq : ∀ z ∈ C.erase (-w), 1 + (ψ z) ^ 2 = 2 * s / (s + w.1 * z.1 + w.2 * z.2) := by
    intro z hz
    have hdn : s + w.1 * z.1 + w.2 * z.2 ≠ 0 := hdenom_ne z hz
    have hzn : z.1 ^ 2 + z.2 ^ 2 = s := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
    have hsq : (w.1 * z.1 + w.2 * z.2) ^ 2 + (w.1 * z.2 - w.2 * z.1) ^ 2 = s ^ 2 := by
      linear_combination (w.1 ^ 2 + w.2 ^ 2) * hzn + s * hw
    dsimp only [ψ]
    rw [div_pow, one_add_div (pow_ne_zero 2 hdn), div_eq_div_iff (pow_ne_zero 2 hdn) hdn]
    linear_combination (s + w.1 * z.1 + w.2 * z.2) * hsq
  have h1m_eq : ∀ z ∈ C.erase (-w),
      1 - (ψ z) ^ 2 = 2 * (w.1 * z.1 + w.2 * z.2) / (s + w.1 * z.1 + w.2 * z.2) := by
    intro z hz
    have hdn : s + w.1 * z.1 + w.2 * z.2 ≠ 0 := hdenom_ne z hz
    have hzn : z.1 ^ 2 + z.2 ^ 2 = s := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
    have hsq : (w.1 * z.1 + w.2 * z.2) ^ 2 + (w.1 * z.2 - w.2 * z.1) ^ 2 = s ^ 2 := by
      linear_combination (w.1 ^ 2 + w.2 ^ 2) * hzn + s * hw
    dsimp only [ψ]
    rw [div_pow, one_sub_div (pow_ne_zero 2 hdn), div_eq_div_iff (pow_ne_zero 2 hdn) hdn]
    linear_combination -(s + w.1 * z.1 + w.2 * z.2) * hsq
  have hψ_mem : ∀ z ∈ C.erase (-w), ψ z ∈ A := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [h1p_eq z hz]
    exact div_ne_zero (mul_ne_zero h2 hs) (hdenom_ne z hz)
  have hψ_φ : ∀ t ∈ A, ψ (φ t) = t := by
    intro t ht
    have ht0 : 1 + t ^ 2 ≠ 0 := (Finset.mem_filter.mp ht).2
    have hdn : s + w.1 * (φ t).1 + w.2 * (φ t).2 = 2 * s / (1 + t ^ 2) := by
      dsimp only [φ]
      field_simp
      linear_combination (1 - t ^ 2) * hw
    have hnum : w.1 * (φ t).2 - w.2 * (φ t).1 = 2 * s * t / (1 + t ^ 2) := by
      dsimp only [φ]
      field_simp
      linear_combination 2 * t * hw
    dsimp only [ψ]
    rw [hnum, hdn]
    have h2s : (2 : ZMod p) * s ≠ 0 := mul_ne_zero h2 hs
    field_simp
  have hφ_ψ : ∀ z ∈ C.erase (-w), φ (ψ z) = z := by
    intro z hz
    have hdn : s + w.1 * z.1 + w.2 * z.2 ≠ 0 := hdenom_ne z hz
    have h1p := h1p_eq z hz
    have h1m := h1m_eq z hz
    have h2s : (2 : ZMod p) * s ≠ 0 := mul_ne_zero h2 hs
    have hcos : (1 - (ψ z) ^ 2) / (1 + (ψ z) ^ 2) = (w.1 * z.1 + w.2 * z.2) / s := by
      rw [h1m, h1p]
      field_simp
    have hsin : (2 * ψ z) / (1 + (ψ z) ^ 2) = (w.1 * z.2 - w.2 * z.1) / s := by
      rw [h1p]
      dsimp only [ψ]
      field_simp
      exact mul_div_cancel_right₀ _ (by intro h; apply hdn; linear_combination h)
    ext
    · dsimp only [φ]
      have hrew : (w.1 * (1 - ψ z ^ 2) - 2 * w.2 * ψ z) / (1 + ψ z ^ 2) =
          w.1 * ((1 - ψ z ^ 2) / (1 + ψ z ^ 2)) - w.2 * ((2 * ψ z) / (1 + ψ z ^ 2)) := by
        ring
      rw [hrew, hcos, hsin]
      field_simp
      linear_combination z.1 * hw
    · dsimp only [φ]
      have hrew : (w.2 * (1 - ψ z ^ 2) + 2 * w.1 * ψ z) / (1 + ψ z ^ 2) =
          w.2 * ((1 - ψ z ^ 2) / (1 + ψ z ^ 2)) + w.1 * ((2 * ψ z) / (1 + ψ z ^ 2)) := by
        ring
      rw [hrew, hcos, hsin]
      field_simp
      linear_combination z.2 * hw
  have hG_eval : ∀ (u : V) (t : ZMod p), 1 + t ^ 2 ≠ 0 →
      (G s w u).eval t = (1 + t ^ 2) ^ 2 * D u (φ t) := by
    intro u t ht
    have hnt : N (φ t) = s := hφ_norm t ht
    have hbt : b (φ t) = a / s := by simp only [b, hnt]
    have hND : N (u - φ t) = N u + s - 2 * u.1 * (φ t).1 - 2 * u.2 * (φ t).2 := by
      have hsub : N (u - φ t) = (u.1 - (φ t).1) ^ 2 + (u.2 - (φ t).2) ^ 2 := rfl
      have hn1 : (φ t).1 ^ 2 + (φ t).2 ^ 2 = s := hnt
      have hnu : N u = u.1 ^ 2 + u.2 ^ 2 := rfl
      linear_combination hsub - hnu + hn1
    have hGe : (G s w u).eval t =
        (4 * b u * a / s) * (1 + t ^ 2) ^ 2 -
          ((N u + s - b u - a / s) * (1 + t ^ 2) -
            2 * u.1 * (w.1 * (1 - t ^ 2) - 2 * w.2 * t) -
            2 * u.2 * (w.2 * (1 - t ^ 2) + 2 * w.1 * t)) ^ 2 := by
      simp only [G, H, R, S, T, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    rw [hGe]
    dsimp only [D]
    rw [hbt, hND]
    dsimp only [φ]
    field_simp
    ring
  have hchi_eq : ∀ t ∈ A, χ ((G s w x * G s w y).eval t) = χ (D x (φ t) * D y (φ t)) := by
    intro t ht
    have ht0 : 1 + t ^ 2 ≠ 0 := (Finset.mem_filter.mp ht).2
    rw [Polynomial.eval_mul, hG_eval x t ht0, hG_eval y t ht0]
    have hfac : ((1 + t ^ 2) ^ 2 * D x (φ t)) * ((1 + t ^ 2) ^ 2 * D y (φ t)) =
        ((1 + t ^ 2) ^ 2) ^ 2 * (D x (φ t) * D y (φ t)) := by ring
    rw [hfac, map_mul, quadraticChar_sq_one' (pow_ne_zero 2 ht0), one_mul]
  have hsum_eq : (∑ z ∈ C.erase (-w), χ (D x z * D y z)) =
      ∑ t ∈ A, χ ((G s w x * G s w y).eval t) := by
    symm
    refine Finset.sum_nbij φ ?_ ?_ ?_ ?_
    · intro t ht
      have ht0 : 1 + t ^ 2 ≠ 0 := (Finset.mem_filter.mp ht).2
      exact Finset.mem_erase.mpr ⟨hφ_ne t ht0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_norm t ht0⟩⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := hψ_φ t₁ ht₁
      have h2' := hψ_φ t₂ ht₂
      rw [heq] at h1
      exact h1.symm.trans h2'
    · intro z hz
      exact ⟨ψ z, hψ_mem z hz, hφ_ψ z hz⟩
    · intro t ht
      exact hchi_eq t ht
  have hCsplit : (∑ z ∈ C, χ (D x z * D y z)) =
      χ (D x (-w) * D y (-w)) + ∑ z ∈ C.erase (-w), χ (D x z * D y z) :=
    (Finset.add_sum_erase C (fun z => χ (D x z * D y z)) hnegw_mem).symm
  have hTsplit : (∑ t : ZMod p, χ ((G s w x * G s w y).eval t)) =
      (∑ t ∈ A, χ ((G s w x * G s w y).eval t)) + (∑ t ∈ B, χ ((G s w x * G s w y).eval t)) := by
    have hsp := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ZMod p)))
      (p := fun t : ZMod p => 1 + t ^ 2 ≠ 0) (f := fun t => χ ((G s w x * G s w y).eval t))
    have hB : Finset.univ.filter (fun t : ZMod p => ¬ (1 + t ^ 2 ≠ 0)) = B := by
      ext t
      simp [B]
    rw [hB] at hsp
    exact hsp.symm
  have hdiff : (∑ z ∈ C, χ (D x z * D y z)) - (∑ t : ZMod p, χ ((G s w x * G s w y).eval t)) =
      χ (D x (-w) * D y (-w)) - ∑ t ∈ B, χ ((G s w x * G s w y).eval t) := by
    rw [hCsplit, hTsplit, hsum_eq]
    ring
  rw [hdiff]
  have h1 : |χ (D x (-w) * D y (-w))| ≤ 1 := FiE1CircleParamProof.abs_quadraticChar_le_one _
  have hBsum : |∑ t ∈ B, χ ((G s w x * G s w y).eval t)| ≤ (B.card : ℤ) := by
    calc |∑ t ∈ B, χ ((G s w x * G s w y).eval t)|
        ≤ ∑ t ∈ B, |χ ((G s w x * G s w y).eval t)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ B, (1 : ℤ) := Finset.sum_le_sum fun t _ =>
          FiE1CircleParamProof.abs_quadraticChar_le_one _
      _ = (B.card : ℤ) := by simp
  have hBcard : (B.card : ℤ) ≤ 2 := by
    exact_mod_cast FiE1CircleParamProof.card_sq_eq_neg_one_le_two (p := p)
  have htri : |χ (D x (-w) * D y (-w)) - ∑ t ∈ B, χ ((G s w x * G s w y).eval t)| ≤
      |χ (D x (-w) * D y (-w))| + |∑ t ∈ B, χ ((G s w x * G s w y).eval t)| :=
    abs_sub _ _
  linarith
