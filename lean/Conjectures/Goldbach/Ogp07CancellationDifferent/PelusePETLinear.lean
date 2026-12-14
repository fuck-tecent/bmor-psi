import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseGCS

open scoped BigOperators Classical

namespace Conjectures.Goldbach.Ogp07.Peluse

/-!
# Analytic PET Engine: `vdc_sum_step`, `linear_averages_box`, and `peluse_pet_box`

Turns the purely algebraic `PetPath` reduction from `PelusePET` into an unconditional
quantitative box-norm bound (KKL Proposition 4.2 / Peluse Proposition 3.4) with:
- ZERO `max |Q_i| ≤ C' N` hypothesis;
- ZERO popularity-principle or good/bad parameter splitting (exact additive-error form);
- Explicit `IsPureMultilinearHomog (d! * c_top) (d - 1)` direction polynomials `c_k(h)`.
-/

/-! ## Section 1: Support-Bounded Functions (`SuppBounded`) and Elementary Helpers -/

/-- A function `f : ℤ → ℂ` is 1-bounded and supported on a finite set of size at most `N`. -/
def SuppBounded (N : ℕ) (f : ℤ → ℂ) : Prop :=
  (∀ x : ℤ, ‖f x‖ ≤ 1) ∧ ∃ B : Finset ℤ, B.card ≤ N ∧ SupportedOn B f

lemma suppBounded_shift {N : ℕ} {f : ℤ → ℂ} (c : ℤ) (hf : SuppBounded N f) :
    SuppBounded N (fun x => f (x + c)) := by
  rcases hf with ⟨hbdd, B, hcard, hsupp⟩
  refine ⟨fun x => hbdd (x + c), B.image (fun y => y - c), Finset.card_image_le.trans hcard, ?_⟩
  intro x hx
  apply hsupp
  intro hmem
  exact hx (Finset.mem_image.mpr ⟨x + c, hmem, by ring⟩)

lemma suppBounded_star {N : ℕ} {f : ℤ → ℂ} (hf : SuppBounded N f) :
    SuppBounded N (fun x => star (f x)) := by
  rcases hf with ⟨hbdd, B, hcard, hsupp⟩
  refine ⟨fun x => by rw [norm_star]; exact hbdd x, B, hcard, ?_⟩
  intro x hx
  dsimp only
  rw [hsupp x hx, star_zero]

lemma suppBounded_mul {N : ℕ} {f g : ℤ → ℂ} (hf : SuppBounded N f) (hg : ∀ x, ‖g x‖ ≤ 1) :
    SuppBounded N (fun x => f x * g x) := by
  rcases hf with ⟨hbdd, B, hcard, hsupp⟩
  refine ⟨fun x => ?_, B, hcard, fun x hx => by dsimp only; rw [hsupp x hx, zero_mul]⟩
  rw [norm_mul]
  calc ‖f x‖ * ‖g x‖ ≤ 1 * 1 := mul_le_mul (hbdd x) (hg x) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma suppBounded_delta1 {N : ℕ} {f : ℤ → ℂ} (a : ℤ) (hf : SuppBounded N f) :
    SuppBounded N (delta1 a f) :=
  suppBounded_mul hf fun x => by rw [norm_star]; exact hf.1 (x + a)

lemma norm_finset_prod_le_one {α : Type*} (S : Finset α) (g : α → ℂ) (hg : ∀ i ∈ S, ‖g i‖ ≤ 1) :
    ‖∏ i ∈ S, g i‖ ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, norm_mul]
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    calc ‖g a‖ * ‖∏ i ∈ s, g i‖ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma suppBounded_finset_prod {α : Type*} {N : ℕ} (S : Finset α) (g : α → ℤ → ℂ)
    (hbdd : ∀ i ∈ S, ∀ x, ‖g i x‖ ≤ 1) (hex : ∃ i₀ ∈ S, SuppBounded N (g i₀)) :
    SuppBounded N (fun x => ∏ i ∈ S, g i x) := by
  rcases hex with ⟨i₀, hi₀, _, B, hcard, hsupp⟩
  refine ⟨fun x => norm_finset_prod_le_one S (fun i => g i x) (fun i hi => hbdd i hi x),
    B, hcard, fun x hx => Finset.prod_eq_zero hi₀ (hsupp x hx)⟩

lemma norm_tsum_le_of_suppBounded {N : ℕ} {f : ℤ → ℂ} (hf : SuppBounded N f) :
    ‖∑' x : ℤ, f x‖ ≤ (N : ℝ) := by
  rcases hf with ⟨hbdd, B, hcard, hsupp⟩
  rw [tsum_eq_sum (s := B) hsupp]
  calc ‖∑ x ∈ B, f x‖ ≤ ∑ x ∈ B, ‖f x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ B, (1 : ℝ) := Finset.sum_le_sum fun x _ => hbdd x
    _ = (B.card : ℝ) := by simp
    _ ≤ (N : ℝ) := by exact_mod_cast hcard

/-- Elementary power-splitting inequality: `(u + v) ^ (2 ^ k) ≤ 2 ^ (2 ^ k) * (u ^ (2 ^ k) + v ^ (2 ^ k))`. -/
lemma pow_two_add_le (k : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ (2 ^ k) ≤ (2 : ℝ) ^ (2 ^ k) * (u ^ (2 ^ k) + v ^ (2 ^ k)) := by
  induction k generalizing u v with
  | zero =>
    simp only [pow_zero, pow_one]
    linarith
  | succ k ih =>
    have hsq : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
    have hpow_eq : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hpow_eq, pow_mul, pow_mul, pow_mul, pow_mul]
    calc ((u + v) ^ 2) ^ (2 ^ k)
        ≤ (2 * (u ^ 2 + v ^ 2)) ^ (2 ^ k) :=
          pow_le_pow_left₀ (sq_nonneg _) hsq (2 ^ k)
      _ = (2 : ℝ) ^ (2 ^ k) * (u ^ 2 + v ^ 2) ^ (2 ^ k) := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ (2 ^ k) * ((2 : ℝ) ^ (2 ^ k) * ((u ^ 2) ^ (2 ^ k) + (v ^ 2) ^ (2 ^ k))) :=
          mul_le_mul_of_nonneg_left (ih (sq_nonneg u) (sq_nonneg v)) (by positivity)
      _ = ((2 : ℝ) ^ 2) ^ (2 ^ k) * ((u ^ 2) ^ (2 ^ k) + (v ^ 2) ^ (2 ^ k)) := by
          rw [← mul_assoc, ← mul_pow]; norm_num

/-- Fejér-to-uniform upper bound on `[-H, H]`: `(1/H²) ∑_{h₁,h₂ ∈ [1,H]} G(h₁ - h₂) ≤ (3/(2H+1)) ∑_{a ∈ [-H,H]} G a`. -/
lemma fejer_sum_le_three_unifSymm {H : ℕ} (hH : 1 ≤ H) (G : ℤ → ℝ) (hG : ∀ a, 0 ≤ G a) :
    ((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H, G (h₁ - h₂) ≤
      3 * (((2 * H + 1 : ℕ) : ℝ)⁻¹ * ∑ a ∈ Finset.Icc (-(H : ℤ)) H, G a) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2Hpos : (0 : ℝ) < ((2 * H + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmaps : ∀ p ∈ Finset.Icc (1 : ℤ) H ×ˢ Finset.Icc (1 : ℤ) H,
      p.1 - p.2 ∈ Finset.Icc (-(H : ℤ)) H := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc]; omega
  have hfib : ∀ a ∈ Finset.Icc (-(H : ℤ)) H,
      ((Finset.Icc (1 : ℤ) H ×ˢ Finset.Icc (1 : ℤ) H).filter (fun p => p.1 - p.2 = a)).card ≤ H := by
    intro a _
    have hinj : Set.InjOn (fun p : ℤ × ℤ => p.2)
        (((Finset.Icc (1 : ℤ) H ×ˢ Finset.Icc (1 : ℤ) H).filter (fun p => p.1 - p.2 = a)) : Set (ℤ × ℤ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      ext <;> omega
    have hsub : ((Finset.Icc (1 : ℤ) H ×ˢ Finset.Icc (1 : ℤ) H).filter (fun p => p.1 - p.2 = a)).image
        (fun p : ℤ × ℤ => p.2) ⊆ Finset.Icc (1 : ℤ) H := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hcardH : (Finset.Icc (1 : ℤ) H).card = H := by rw [Int.card_Icc]; omega
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans_eq hcardH
  have hsum_le :
      ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H, G (h₁ - h₂) ≤
      (H : ℝ) * ∑ a ∈ Finset.Icc (-(H : ℤ)) H, G a := by
    rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => p.1 - p.2) hmaps,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have hconst :
        ∑ p ∈ (Finset.Icc (1 : ℤ) H ×ˢ Finset.Icc (1 : ℤ) H).filter (fun p => p.1 - p.2 = a), G (p.1 - p.2) =
        (((Finset.Icc (1 : ℤ) H ×ˢ Finset.Icc (1 : ℤ) H).filter (fun p => p.1 - p.2 = a)).card : ℝ) * G a := by
      rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib a ha) (hG a)
  have h1 : ((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H, G (h₁ - h₂) ≤
      (H : ℝ)⁻¹ * ∑ a ∈ Finset.Icc (-(H : ℤ)) H, G a := by
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans (le_of_eq ?_)
    have hHne : (H : ℝ) ≠ 0 := ne_of_gt hHpos
    field_simp
  refine h1.trans ?_
  have hsum_nn : 0 ≤ ∑ a ∈ Finset.Icc (-(H : ℤ)) H, G a := Finset.sum_nonneg fun a _ => hG a
  have hcoef : (H : ℝ)⁻¹ ≤ 3 * ((2 * H + 1 : ℕ) : ℝ)⁻¹ := by
    have hle : ((2 * H + 1 : ℕ) : ℝ) ≤ 3 * (H : ℝ) := by
      have : 2 * H + 1 ≤ 3 * H := by omega
      exact_mod_cast this
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hHpos h2Hpos]
    linarith
  calc (H : ℝ)⁻¹ * ∑ a ∈ Finset.Icc (-(H : ℤ)) H, G a
      ≤ (3 * ((2 * H + 1 : ℕ) : ℝ)⁻¹) * ∑ a ∈ Finset.Icc (-(H : ℤ)) H, G a :=
        mul_le_mul_of_nonneg_right hcoef hsum_nn
    _ = 3 * (((2 * H + 1 : ℕ) : ℝ)⁻¹ * ∑ a ∈ Finset.Icc (-(H : ℤ)) H, G a) := by ring

/-! ## Section 2: `boxPow` Shift-Invariance and `Fin.cons` Fejér Identity -/

lemma delta1_comm (a b : ℤ) (f : ℤ → ℂ) (x : ℤ) :
    delta1 a (delta1 b f) x = delta1 b (delta1 a f) x := by
  simp only [delta1, star_mul', star_star]
  have hadd : x + a + b = x + b + a := by ring
  rw [hadd]; ring

lemma delta1_deltaVec_comm {s : ℕ} (a : ℤ) (v : Fin s → ℤ) (f : ℤ → ℂ) (x : ℤ) :
    delta1 a (deltaVec v f) x = deltaVec v (delta1 a f) x := by
  induction s generalizing f x with
  | zero => rfl
  | succ s ih =>
    simp only [deltaVec]
    have hfun : delta1 a (deltaVec (Fin.tail v) f) = deltaVec (Fin.tail v) (delta1 a f) :=
      funext fun y => ih (Fin.tail v) f y
    rw [delta1_comm, hfun]

lemma deltaVec_shift {s : ℕ} (v : Fin s → ℤ) (f : ℤ → ℂ) (c x : ℤ) :
    deltaVec v (fun y => f (y + c)) x = deltaVec v f (x + c) := by
  induction s generalizing f x with
  | zero => rfl
  | succ s ih =>
    simp only [deltaVec, delta1, ih]
    have hadd : x + v 0 + c = x + c + v 0 := by ring
    rw [hadd]

lemma boxPow_shift {s : ℕ} (ν : Fin s → DirWeight) (f : ℤ → ℂ) (c : ℤ) :
    boxPow ν (fun y => f (y + c)) = boxPow ν f := by
  rw [boxPow_eq_fejer, boxPow_eq_fejer]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  simp_rw [deltaVec_shift]
  exact Equiv.tsum_eq (Equiv.addRight c) (deltaVec v f)

lemma boxPowR_shift {s : ℕ} (ν : Fin s → DirWeight) (f : ℤ → ℂ) (c : ℤ) :
    boxPowR ν (fun y => f (y + c)) = boxPowR ν f := by
  unfold boxPowR; rw [boxPow_shift]

/-- Evaluating a weighted sum against `(DirWeight.unifIcc 1 M).scale α |> DirWeight.fejer`. -/
lemma sum_fejer_unifIcc_scale (M : ℕ) (hM : 1 ≤ M) (α : ℤ) (g : ℤ → ℂ) :
    let μ := ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α).fejer
    ∑ a ∈ μ.supp, (μ.w a : ℂ) * g a =
      ((M : ℂ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) M, ∑ h₂ ∈ Finset.Icc (1 : ℤ) M,
        g (α * (h₁ - h₂)) := by
  intro μ
  have hcardM : (Finset.Icc (1 : ℤ) M).card = M := by rw [Int.card_Icc]; omega
  have h1 : ∑ a ∈ μ.supp, (μ.w a : ℂ) * g a =
      ∑ x ∈ ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α).supp,
      ∑ y ∈ ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α).supp,
        ((((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α).w x : ℂ) *
         (((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α).w y : ℂ)) * g (x - y) :=
    DirWeight.sum_sub _ _ g
  rw [h1]
  have h2 :
      ∑ x ∈ ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α).supp,
      ∑ y ∈ ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α).supp,
        ((((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α).w x : ℂ) *
         (((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α).w y : ℂ)) * g (x - y) =
      ∑ h₁ ∈ Finset.Icc (1 : ℤ) M, ∑ h₂ ∈ Finset.Icc (1 : ℤ) M,
        ((((DirWeight.unifIcc 1 (M : ℤ) (by omega)).w h₁ : ℂ) *
          ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).w h₂ : ℂ))) * g (α * h₁ - α * h₂) := by
    have hinner : ∀ x : ℤ,
        ∑ y ∈ ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α).supp,
          ((((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α).w x : ℂ) *
           (((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α).w y : ℂ)) * g (x - y) =
        (((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α).w x : ℂ) *
          ∑ h₂ ∈ Finset.Icc (1 : ℤ) M,
            ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).w h₂ : ℂ) * g (x - α * h₂) := by
      intro x
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      exact (DirWeight.unifIcc 1 (M : ℤ) (by omega)).sum_map (fun y => α * y) (fun z => g (x - z))
    rw [Finset.sum_congr rfl fun x _ => hinner x]
    have houter := (DirWeight.unifIcc 1 (M : ℤ) (by omega)).sum_map (fun h₁ => α * h₁)
      (fun x => ∑ h₂ ∈ Finset.Icc (1 : ℤ) M,
        ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).w h₂ : ℂ) * g (x - α * h₂))
    change ∑ z ∈ ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).map (fun h₁ => α * h₁)).supp,
        (((DirWeight.unifIcc 1 (M : ℤ) (by omega)).map (fun h₁ => α * h₁)).w z : ℂ) *
          ∑ h₂ ∈ Finset.Icc (1 : ℤ) M,
            ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).w h₂ : ℂ) * g (z - α * h₂) = _
    rw [houter]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₂ _ => by ring
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
  have hw1 : (DirWeight.unifIcc 1 (M : ℤ) (by omega)).w h₁ = (1 : ℝ) / (M : ℝ) := by
    simp only [DirWeight.unifIcc, DirWeight.unif, eq_true hh₁, ↓reduceIte, hcardM]
  have hw2 : (DirWeight.unifIcc 1 (M : ℤ) (by omega)).w h₂ = (1 : ℝ) / (M : ℝ) := by
    simp only [DirWeight.unifIcc, DirWeight.unif, eq_true hh₂, ↓reduceIte, hcardM]
  rw [hw1, hw2]
  have hsub : α * h₁ - α * h₂ = α * (h₁ - h₂) := by ring
  rw [hsub]
  push_cast; ring

/-- Base `s = 1` Fejér identity for `boxPowR` along `(unifIcc 1 M).scale α`. -/
lemma boxPowR_one_unifIcc_scale (M : ℕ) (hM : 1 ≤ M) (α : ℤ) (f : ℤ → ℂ) :
    boxPowR (fun _ : Fin 1 => (DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α) f =
      ((M : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) M, ∑ h₂ ∈ Finset.Icc (1 : ℤ) M,
        (∑' x : ℤ, delta1 (α * (h₁ - h₂)) f x).re := by
  unfold boxPowR
  have hC : boxPow (fun _ : Fin 1 => (DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α) f =
      ((M : ℂ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) M, ∑ h₂ ∈ Finset.Icc (1 : ℤ) M,
        ∑' x : ℤ, delta1 (α * (h₁ - h₂)) f x := by
    rw [boxPow_eq_fejer]
    let μ := ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α).fejer
    let E1 : (Fin 1 → ℤ) ≃ ℤ :=
      { toFun := fun v => v 0
        invFun := fun a _ => a
        left_inv := fun v => by ext i; fin_cases i; rfl
        right_inv := fun _ => rfl }
    have hpi1 : Fintype.piFinset (fun _ : Fin 1 => μ.supp) = μ.supp.map E1.symm.toEmbedding := by
      ext v
      simp only [Fintype.mem_piFinset, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hv; exact ⟨v 0, hv 0, by ext i; fin_cases i; rfl⟩
      · rintro ⟨a, ha, rfl⟩ i; fin_cases i; exact ha
    rw [hpi1, Finset.sum_map]
    have hrew : ∀ a ∈ μ.supp,
        ((∏ i : Fin 1, μ.w (E1.symm.toEmbedding a i) : ℝ) : ℂ) *
          ∑' x : ℤ, deltaVec (E1.symm.toEmbedding a) f x =
        (μ.w a : ℂ) * ∑' x : ℤ, delta1 a f x := by
      intro a _
      dsimp only [Equiv.toEmbedding_apply, E1, Equiv.coe_fn_symm_mk]
      rw [Fin.prod_univ_one]
      congr 1
    rw [Finset.sum_congr rfl hrew]
    exact sum_fejer_unifIcc_scale M hM α (fun a => ∑' x : ℤ, delta1 a f x)
  rw [hC]
  have hcast : ((M : ℂ) ^ 2)⁻¹ = ((((M : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  exact Finset.sum_congr rfl fun h₁ _ => Complex.re_sum _ _

/-- Inductive `Fin.cons` Fejér identity for `boxPowR` along `(unifIcc 1 M).scale α`. -/
lemma boxPowR_cons_unifIcc_scale {s : ℕ} (M : ℕ) (hM : 1 ≤ M) (α : ℤ) (ν : Fin s → DirWeight)
    (f : ℤ → ℂ) :
    boxPowR (Fin.cons (α := fun _ => DirWeight) ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α) ν) f =
      ((M : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) M, ∑ h₂ ∈ Finset.Icc (1 : ℤ) M,
        boxPowR ν (delta1 (α * (h₁ - h₂)) f) := by
  unfold boxPowR
  have hC : boxPow (Fin.cons (α := fun _ => DirWeight) ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α) ν) f =
      ((M : ℂ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) M, ∑ h₂ ∈ Finset.Icc (1 : ℤ) M,
        boxPow ν (delta1 (α * (h₁ - h₂)) f) := by
    rw [boxPow_eq_fejer]
    let μ₀ := ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α).fejer
    let E : (Fin (s + 1) → ℤ) ≃ ℤ × (Fin s → ℤ) :=
      { toFun := fun v => (v 0, Fin.tail v)
        invFun := fun p => Fin.cons (α := fun _ => ℤ) p.1 p.2
        left_inv := fun v => Fin.cons_self_tail v
        right_inv := fun ⟨a, w⟩ => by ext <;> simp [Fin.tail_cons] }
    have hpi : Fintype.piFinset (fun i : Fin (s + 1) =>
          (Fin.cons (α := fun _ => DirWeight) ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α) ν i).fejer.supp) =
        (μ₀.supp ×ˢ Fintype.piFinset (fun i : Fin s => (ν i).fejer.supp)).map E.symm.toEmbedding := by
      ext v
      simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply]
      constructor
      · intro hv
        refine ⟨(v 0, Fin.tail v), ⟨hv 0, fun i => hv i.succ⟩, Fin.cons_self_tail v⟩
      · rintro ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩ i
        dsimp only [E, Equiv.coe_fn_symm_mk, μ₀] at ha ⊢
        cases i using Fin.cases with
        | zero => simpa using ha
        | succ j => simpa using hw j
    rw [hpi, Finset.sum_map, Finset.sum_product]
    have hsplit : ∀ a ∈ μ₀.supp,
        ∑ w ∈ Fintype.piFinset (fun i : Fin s => (ν i).fejer.supp),
          ((∏ i : Fin (s + 1),
            (Fin.cons (α := fun _ => DirWeight) ((DirWeight.unifIcc 1 (M : ℤ) (by omega)).scale α) ν i).fejer.w
              (E.symm.toEmbedding (a, w) i) : ℝ) : ℂ) *
            ∑' x : ℤ, deltaVec (E.symm.toEmbedding (a, w)) f x =
        (μ₀.w a : ℂ) * boxPow ν (delta1 a f) := by
      intro a _
      rw [boxPow_eq_fejer, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [Equiv.toEmbedding_apply, E, Equiv.coe_fn_symm_mk]
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Complex.ofReal_mul, mul_assoc]
      congr 2
      refine tsum_congr fun x => ?_
      simp only [deltaVec, Fin.cons_zero, Fin.tail_cons]
      exact delta1_deltaVec_comm a w f x
    rw [Finset.sum_congr rfl hsplit]
    exact sum_fejer_unifIcc_scale M hM α (fun a => boxPow ν (delta1 a f))
  rw [hC]
  have hcast : ((M : ℂ) ^ 2)⁻¹ = ((((M : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  exact Finset.sum_congr rfl fun h₁ _ => Complex.re_sum _ _

/-! ## Section 3: Universal 1-Step van der Corput Lemma (`vdc_sum_step`) -/

private lemma vdc_sum_step_cs_vdc {N M H : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hH : 1 ≤ H) (hHM : H ≤ M)
    {f₀ : ℤ → ℂ} (hf₀ : SuppBounded N f₀)
    {F : ℤ → ℤ → ℂ} (hF : ∀ z : ℤ, SuppBounded N (F z)) :
    let filt : ℤ → Finset ℤ := fun a => (Finset.Icc (1 : ℤ) M).filter (fun z => 1 ≤ z + a ∧ z + a ≤ M)
    ‖∑' x : ℤ, f₀ x * ((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x)‖ ^ 2 ≤
      (N : ℝ) * (2 * (((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
        (((M : ℂ)⁻¹ * ∑ z ∈ filt (h₁ - h₂), ∑' x : ℤ, F z x * star (F (z + (h₁ - h₂)) x)).re))) := by
  intro filt
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hf₀ with ⟨hf₀_bdd, B₀, hB₀_card, hB₀_supp⟩
  choose hF_bdd hF_supp_ex using hF
  choose Bz hBz_card hBz_supp using hF_supp_ex
  let Ball : Finset ℤ := B₀ ∪ (Finset.Icc (1 : ℤ) M).biUnion Bz
  have hB₀_sub : B₀ ⊆ Ball := Finset.subset_union_left
  have hBz_sub : ∀ z ∈ Finset.Icc (1 : ℤ) M, Bz z ⊆ Ball := fun z hz =>
    (Finset.subset_biUnion_of_mem Bz hz).trans Finset.subset_union_right
  have htsum0 : ∑' x : ℤ, f₀ x * ((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x) =
      ∑ x ∈ B₀, f₀ x * ((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x) :=
    tsum_eq_sum fun x hx => by rw [hB₀_supp x hx, zero_mul]
  have hcs_x :
      ‖∑' x : ℤ, f₀ x * ((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x)‖ ^ 2 ≤
      (N : ℝ) * ∑ x ∈ Ball, ‖(M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x‖ ^ 2 := by
    rw [htsum0]
    have hcs := norm_sum_mul_sq_le B₀ (fun _ => 1) (fun _ _ => zero_le_one)
      (fun x => (M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x) (fun x => star (f₀ x))
    have hrew : ∑ x ∈ B₀, ((1 : ℝ) : ℂ) * (((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x) *
        star (star (f₀ x))) =
        ∑ x ∈ B₀, f₀ x * ((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x) :=
      Finset.sum_congr rfl fun x _ => by rw [Complex.ofReal_one, one_mul, star_star, mul_comm]
    rw [hrew] at hcs
    have hB₀_sum : ∑ x ∈ B₀, (1 : ℝ) * ‖star (f₀ x)‖ ^ 2 ≤ (N : ℝ) := by
      calc ∑ x ∈ B₀, (1 : ℝ) * ‖star (f₀ x)‖ ^ 2
          ≤ ∑ _x ∈ B₀, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            rw [one_mul, norm_star]; nlinarith [hf₀_bdd x, norm_nonneg (f₀ x)]
        _ = (B₀.card : ℝ) := by simp
        _ ≤ (N : ℝ) := by exact_mod_cast hB₀_card
    have hB₀_sub_sum : ∑ x ∈ B₀, (1 : ℝ) * ‖(M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x‖ ^ 2 ≤
        ∑ x ∈ Ball, ‖(M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x‖ ^ 2 := by
      simp_rw [one_mul]
      exact Finset.sum_le_sum_of_subset_of_nonneg hB₀_sub fun _ _ _ => sq_nonneg _
    calc ‖∑ x ∈ B₀, f₀ x * ((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x)‖ ^ 2
        ≤ (∑ x ∈ B₀, (1 : ℝ) * ‖(M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x‖ ^ 2) *
            (∑ x ∈ B₀, (1 : ℝ) * ‖star (f₀ x)‖ ^ 2) := hcs
      _ ≤ (∑ x ∈ Ball, ‖(M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x‖ ^ 2) * (N : ℝ) :=
          mul_le_mul hB₀_sub_sum hB₀_sum (Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_one (sq_nonneg _))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (N : ℝ) * ∑ x ∈ Ball, ‖(M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x‖ ^ 2 := mul_comm _ _
  have hvdc_ball :
      ∑ x ∈ Ball, ‖(M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x‖ ^ 2 ≤
      2 * (((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
        (((M : ℂ)⁻¹ * ∑ z ∈ filt (h₁ - h₂), ∑' x : ℤ, F z x * star (F (z + (h₁ - h₂)) x)).re)) := by
    have hpt : ∀ x ∈ Ball,
        ‖(M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x‖ ^ 2 ≤
        (((M + H : ℕ) : ℝ) / (M : ℝ)) * (((H : ℝ) ^ 2)⁻¹ *
          ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
            (((M : ℂ)⁻¹ * ∑ z ∈ filt (h₁ - h₂), F z x * star (F (z + (h₁ - h₂)) x)).re)) := by
      intro x _
      have hv := vdc_ineq hM hH (fun z => F z x)
      rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
      have hre_pull :
          (∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
            ((H : ℂ)⁻¹) * ∑ z ∈ filt (h₁ - h₂), F z x * star (F (z + (h₁ - h₂)) x)).re =
          (H : ℝ)⁻¹ * (M : ℝ) * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
            (((M : ℂ)⁻¹ * ∑ z ∈ filt (h₁ - h₂), F z x * star (F (z + (h₁ - h₂)) x)).re) := by
        rw [Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        have hHcast : ((H : ℂ)⁻¹) = (((H : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        have hMcast : ((M : ℂ)⁻¹) = (((M : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [hHcast, Complex.re_ofReal_mul, hMcast, Complex.re_ofReal_mul]
        have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
        field_simp
      change ‖∑ y ∈ Finset.Icc (1 : ℤ) M, F y x‖ ^ 2 ≤
        ((M + H : ℕ) : ℝ) * (H : ℝ)⁻¹ *
          (∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
            ((H : ℂ)⁻¹) * ∑ z ∈ filt (h₁ - h₂), F z x * star (F (z + (h₁ - h₂)) x)).re at hv
      rw [hre_pull] at hv
      have hmul := mul_le_mul_of_nonneg_left hv (sq_nonneg ((M : ℝ)⁻¹))
      refine hmul.trans (le_of_eq ?_)
      have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
      have hHne : (H : ℝ) ≠ 0 := ne_of_gt hHpos
      field_simp
    have hsum1 := Finset.sum_le_sum hpt
    have hnn_inner : 0 ≤ ∑ x ∈ Ball, (((H : ℝ) ^ 2)⁻¹ *
        ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
          (((M : ℂ)⁻¹ * ∑ z ∈ filt (h₁ - h₂), F z x * star (F (z + (h₁ - h₂)) x)).re)) := by
      have hpos_c : 0 < ((M + H : ℕ) : ℝ) / (M : ℝ) := by positivity
      have h0 : 0 ≤ ∑ x ∈ Ball, ‖(M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [← Finset.mul_sum] at hsum1
      nlinarith
    have hle2 : ((M + H : ℕ) : ℝ) / (M : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hMpos]
      have : M + H ≤ 2 * M := by omega
      exact_mod_cast this
    rw [← Finset.mul_sum] at hsum1
    have hsum2 : ∑ x ∈ Ball, ‖(M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x‖ ^ 2 ≤
        2 * ∑ x ∈ Ball, (((H : ℝ) ^ 2)⁻¹ *
          ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
            (((M : ℂ)⁻¹ * ∑ z ∈ filt (h₁ - h₂), F z x * star (F (z + (h₁ - h₂)) x)).re)) :=
      hsum1.trans (mul_le_mul_of_nonneg_right hle2 hnn_inner)
    refine hsum2.trans (le_of_eq ?_)
    congr 1
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [← Complex.re_sum]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzI : z ∈ Finset.Icc (1 : ℤ) M := (Finset.mem_filter.mp hz).1
    symm
    refine tsum_eq_sum fun x hx => ?_
    have hxBz : x ∉ Bz z := fun h => hx (hBz_sub z hzI h)
    rw [hBz_supp z x hxBz, zero_mul]
  exact hcs_x.trans (mul_le_mul_of_nonneg_left hvdc_ball hNpos.le)

private lemma vdc_sum_step_ext {N M H : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hH : 1 ≤ H)
    {F : ℤ → ℤ → ℂ} (hF : ∀ z : ℤ, SuppBounded N (F z)) :
    let filt : ℤ → Finset ℤ := fun a => (Finset.Icc (1 : ℤ) M).filter (fun z => 1 ≤ z + a ∧ z + a ≤ M)
    ((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
        (((M : ℂ)⁻¹ * ∑ z ∈ filt (h₁ - h₂), ∑' x : ℤ, F z x * star (F (z + (h₁ - h₂)) x)).re) ≤
      ((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
        (((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, ∑' x : ℤ, F z x * star (F (z + (h₁ - h₂)) x)).re) +
      (N : ℝ) * ((H : ℝ) / (M : ℝ)) := by
  intro filt
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hext : ∀ h₁ ∈ Finset.Icc (1 : ℤ) H, ∀ h₂ ∈ Finset.Icc (1 : ℤ) H,
      (((M : ℂ)⁻¹ * ∑ z ∈ filt (h₁ - h₂), ∑' x : ℤ, F z x * star (F (z + (h₁ - h₂)) x)).re) ≤
      (((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, ∑' x : ℤ, F z x * star (F (z + (h₁ - h₂)) x)).re) +
      (N : ℝ) * ((H : ℝ) / (M : ℝ)) := by
    intro h₁ hh₁ h₂ hh₂
    rw [Finset.mem_Icc] at hh₁ hh₂
    let a : ℤ := h₁ - h₂
    let bad := (Finset.Icc (1 : ℤ) M).filter (fun z => ¬ (1 ≤ z + a ∧ z + a ≤ M))
    have hsplit : ∑ z ∈ Finset.Icc (1 : ℤ) M, ∑' x : ℤ, F z x * star (F (z + a) x) =
        (∑ z ∈ filt a, ∑' x : ℤ, F z x * star (F (z + a) x)) +
        (∑ z ∈ bad, ∑' x : ℤ, F z x * star (F (z + a) x)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hdiff_re :
        (((M : ℂ)⁻¹ * ∑ z ∈ filt a, ∑' x : ℤ, F z x * star (F (z + a) x)).re) -
        (((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, ∑' x : ℤ, F z x * star (F (z + a) x)).re) =
        -(((M : ℂ)⁻¹ * ∑ z ∈ bad, ∑' x : ℤ, F z x * star (F (z + a) x)).re) := by
      rw [hsplit, mul_add, Complex.add_re]; ring
    have hbad_card : bad.card ≤ H := by
      by_cases ha0 : 0 ≤ a
      · have hsub : bad ⊆ Finset.Icc (M - a + 1) M := by
          intro z hz; simp only [bad, Finset.mem_filter, Finset.mem_Icc] at hz ⊢; omega
        exact (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
      · have hsub : bad ⊆ Finset.Icc (1 : ℤ) (-a) := by
          intro z hz; simp only [bad, Finset.mem_filter, Finset.mem_Icc] at hz ⊢; omega
        exact (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
    have hbad_norm : ‖((M : ℂ)⁻¹) * ∑ z ∈ bad, ∑' x : ℤ, F z x * star (F (z + a) x)‖ ≤
        (N : ℝ) * ((H : ℝ) / (M : ℝ)) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (M : ℝ)⁻¹ * ‖∑ z ∈ bad, ∑' x : ℤ, F z x * star (F (z + a) x)‖
          ≤ (M : ℝ)⁻¹ * ∑ z ∈ bad, ‖∑' x : ℤ, F z x * star (F (z + a) x)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hMpos.le)
        _ ≤ (M : ℝ)⁻¹ * ∑ _z ∈ bad, (N : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (inv_nonneg.mpr hMpos.le)
            exact norm_tsum_le_of_suppBounded
              (suppBounded_mul (hF z) fun x => by rw [norm_star]; exact (hF (z + a)).1 x)
        _ = (M : ℝ)⁻¹ * ((bad.card : ℝ) * (N : ℝ)) := by simp
        _ ≤ (M : ℝ)⁻¹ * ((H : ℝ) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card) hNpos.le)
              (inv_nonneg.mpr hMpos.le)
        _ = (N : ℝ) * ((H : ℝ) / (M : ℝ)) := by ring
    have hle_abs : -(((M : ℂ)⁻¹ * ∑ z ∈ bad, ∑' x : ℤ, F z x * star (F (z + a) x)).re) ≤
        ‖((M : ℂ)⁻¹) * ∑ z ∈ bad, ∑' x : ℤ, F z x * star (F (z + a) x)‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    linarith
  have hcardH : (Finset.Icc (1 : ℤ) H).card = H := by rw [Int.card_Icc]; omega
  set Sfull : ℝ := ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
    (((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, ∑' x : ℤ, F z x * star (F (z + (h₁ - h₂)) x)).re)
  have h1 :
      ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
        (((M : ℂ)⁻¹ * ∑ z ∈ filt (h₁ - h₂), ∑' x : ℤ, F z x * star (F (z + (h₁ - h₂)) x)).re) ≤
      Sfull + (H : ℝ) ^ 2 * ((N : ℝ) * ((H : ℝ) / (M : ℝ))) := by
    calc ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H, _
        ≤ ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
            ((((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, ∑' x : ℤ, F z x * star (F (z + (h₁ - h₂)) x)).re) +
              (N : ℝ) * ((H : ℝ) / (M : ℝ))) :=
          Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => hext h₁ hh₁ h₂ hh₂
      _ = Sfull + (H : ℝ) ^ 2 * ((N : ℝ) * ((H : ℝ) / (M : ℝ))) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, hcardH, nsmul_eq_mul]; ring
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((H : ℝ) ^ 2)⁻¹)
  refine hmul.trans (le_of_eq ?_)
  have hHne : (H : ℝ) ≠ 0 := ne_of_gt hHpos
  field_simp

private lemma vdc_alg {N H M S : ℝ} (hN : N ≠ 0) :
    (N⁻¹) ^ 2 * (N * (2 * ((H ^ 2)⁻¹ * S + N * (H / M)))) =
    2 * ((H ^ 2)⁻¹ * (N⁻¹ * S)) + 2 * (H / M) := by
  field_simp

/-- Shared 1-step Cauchy–Schwarz + van der Corput reduction with ZERO `max |Q_i|` bound. -/
lemma vdc_sum_step {N M H : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hH : 1 ≤ H) (hHM : H ≤ M)
    {f₀ : ℤ → ℂ} (hf₀ : SuppBounded N f₀)
    {F : ℤ → ℤ → ℂ} (hF : ∀ z : ℤ, SuppBounded N (F z)) :
    ((N : ℝ)⁻¹ * ‖∑' x : ℤ, f₀ x * ((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x)‖) ^ 2 ≤
      2 * (((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
        (N : ℝ)⁻¹ * (((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M,
          ∑' x : ℤ, F z x * star (F (z + (h₁ - h₂)) x)).re)) +
      2 * ((H : ℝ) / (M : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := vdc_sum_step_cs_vdc hN hM hH hHM hf₀ hF
  have h2 := vdc_sum_step_ext hN hM hH hF
  let Sfull : ℝ := ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
    (((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, ∑' x : ℤ, F z x * star (F (z + (h₁ - h₂)) x)).re)
  have hcomb :
      ‖∑' x : ℤ, f₀ x * ((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x)‖ ^ 2 ≤
      (N : ℝ) * (2 * (((H : ℝ) ^ 2)⁻¹ * Sfull + (N : ℝ) * ((H : ℝ) / (M : ℝ)))) :=
    h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 zero_le_two) hNpos.le)
  rw [mul_pow]
  have hmulN := mul_le_mul_of_nonneg_left hcomb (sq_nonneg ((N : ℝ)⁻¹))
  have hrhs_eq :
      2 * (((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
        (N : ℝ)⁻¹ * (((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M,
          ∑' x : ℤ, F z x * star (F (z + (h₁ - h₂)) x)).re)) + 2 * ((H : ℝ) / (M : ℝ)) =
      2 * (((H : ℝ) ^ 2)⁻¹ * ((N : ℝ)⁻¹ * Sfull)) + 2 * ((H : ℝ) / (M : ℝ)) := by
    refine congrArg (fun T => 2 * (((H : ℝ) ^ 2)⁻¹ * T) + 2 * ((H : ℝ) / (M : ℝ))) ?_
    dsimp only [Sfull]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h₁ _ => (Finset.mul_sum _ _ _).symm
  rw [hrhs_eq]
  exact hmulN.trans (le_of_eq (vdc_alg (ne_of_gt hNpos)))

/-- Forward-conjugated variant of `vdc_sum_step` (puts `F (z + a)` un-conjugated, `F z` conjugated). -/
lemma vdc_sum_step_fwd {N M H : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hH : 1 ≤ H) (hHM : H ≤ M)
    {f₀ : ℤ → ℂ} (hf₀ : SuppBounded N f₀)
    {F : ℤ → ℤ → ℂ} (hF : ∀ z : ℤ, SuppBounded N (F z)) :
    ((N : ℝ)⁻¹ * ‖∑' x : ℤ, f₀ x * ((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, F z x)‖) ^ 2 ≤
      2 * (((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
        (N : ℝ)⁻¹ * (((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M,
          ∑' x : ℤ, F (z + (h₁ - h₂)) x * star (F z x)).re)) +
      2 * ((H : ℝ) / (M : ℝ)) := by
  have h := vdc_sum_step hN hM hH hHM hf₀ hF
  refine h.trans (le_of_eq ?_)
  refine congrArg (fun S => 2 * (((H : ℝ) ^ 2)⁻¹ * S) + 2 * ((H : ℝ) / (M : ℝ))) ?_
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
  refine congrArg (fun r => (N : ℝ)⁻¹ * r) ?_
  have hconj :
      (starRingEnd ℂ) ((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, ∑' x : ℤ, F z x * star (F (z + (h₁ - h₂)) x)) =
      (M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M, ∑' x : ℤ, F (z + (h₁ - h₂)) x * star (F z x) := by
    rw [map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rcases hF z with ⟨_, B, _, hsupp⟩
    have h1 : ∑' x : ℤ, F z x * star (F (z + (h₁ - h₂)) x) =
        ∑ x ∈ B, F z x * star (F (z + (h₁ - h₂)) x) :=
      tsum_eq_sum fun x hx => by rw [hsupp x hx, zero_mul]
    have h2 : ∑' x : ℤ, F (z + (h₁ - h₂)) x * star (F z x) =
        ∑ x ∈ B, F (z + (h₁ - h₂)) x * star (F z x) :=
      tsum_eq_sum fun x hx => by rw [hsupp x hx, star_zero, mul_zero]
    rw [h1, h2, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, ← Complex.star_def, star_star, mul_comm]
  rw [← Complex.conj_re, hconj]

/-! ## Section 4: Linear Averages Controlled by Box Norms (`linear_averages_box`) -/

/-- Explicit direction vector `(α 0, α 0 - α 1, ..., α 0 - α (s-1))` for `linear_averages_box`. -/
def linBoxDir {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℤ) : Fin s → ℤ :=
  fun j => if j.val = 0 then α ⟨0, hs⟩ else α ⟨0, hs⟩ - α j

/-- Explicit multiplicative constant `C_m` for `linear_averages_box` (`s = m + 1`). -/
def linBoxC : ℕ → ℝ
  | 0 => 2
  | m + 1 => (4 : ℝ) ^ (2 ^ (m + 1)) * linBoxC m

/-- Explicit additive error constant `D_m` for `linear_averages_box` (`s = m + 1`). -/
def linBoxD : ℕ → ℝ
  | 0 => 2
  | m + 1 => (4 : ℝ) ^ (2 ^ (m + 1)) * (linBoxD m + 1)

lemma linBoxC_pos : ∀ m : ℕ, 0 < linBoxC m
  | 0 => by unfold linBoxC; norm_num
  | m + 1 => by unfold linBoxC; exact mul_pos (by positivity) (linBoxC_pos m)

lemma linBoxD_pos : ∀ m : ℕ, 0 < linBoxD m
  | 0 => by unfold linBoxD; norm_num
  | m + 1 => by unfold linBoxD; exact mul_pos (by positivity) (by linarith [linBoxD_pos m])

private lemma linear_avg_step_rew (m : ℕ) {N K : ℕ} (α : Fin (m + 2) → ℤ)
    {f : Fin (m + 2) → ℤ → ℂ} (hf : ∀ j : Fin (m + 2), SuppBounded N (f j)) (a : ℤ) :
    let lastIdx : Fin (m + 2) := Fin.last (m + 1)
    let α' : Fin (m + 1) → ℤ := fun j => α j.castSucc - α lastIdx
    let f₀' : ℤ → ℂ := delta1 (α lastIdx * a) (f lastIdx)
    let f' : Fin (m + 1) → ℤ → ℂ := fun j => delta1 (α j.castSucc * a) (f j.castSucc)
    ((K : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) K,
      ∑' x : ℤ, (∏ j : Fin (m + 2), f j (x + α j * z)) *
        star (∏ j : Fin (m + 2), f j (x + α j * (z + a)))) =
    ∑' x : ℤ, f₀' x * ((K : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) K,
      ∏ j : Fin (m + 1), f' j (x + α' j * z)) := by
  intro lastIdx α' f₀' f'
  have hterm : ∀ z : ℤ,
      (∑' x : ℤ, (∏ j : Fin (m + 2), f j (x + α j * z)) *
        star (∏ j : Fin (m + 2), f j (x + α j * (z + a)))) =
      ∑' x : ℤ, f₀' x * ∏ j : Fin (m + 1), f' j (x + α' j * z) := by
    intro z
    have hpt : ∀ x : ℤ,
        (∏ j : Fin (m + 2), f j (x + α j * z)) *
          star (∏ j : Fin (m + 2), f j (x + α j * (z + a))) =
        f₀' (x + α lastIdx * z) *
          ∏ j : Fin (m + 1), f' j ((x + α lastIdx * z) + α' j * z) := by
      intro x
      rw [star_prod, ← Finset.prod_mul_distrib, Fin.prod_univ_castSucc, mul_comm]
      congr 1
      · simp only [f₀', delta1]
        have hadd : x + α lastIdx * (z + a) = x + α lastIdx * z + α lastIdx * a := by ring
        rw [hadd]
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp only [f', α', delta1]
        have h1 : x + α lastIdx * z + (α j.castSucc - α lastIdx) * z = x + α j.castSucc * z := by ring
        have h2 : x + α j.castSucc * (z + a) = x + α j.castSucc * z + α j.castSucc * a := by ring
        rw [h1, h2]
    simp_rw [hpt]
    exact Equiv.tsum_eq (Equiv.addRight (α lastIdx * z))
      (fun y => f₀' y * ∏ j : Fin (m + 1), f' j (y + α' j * z))
  simp_rw [hterm]
  rcases suppBounded_delta1 (α lastIdx * a) (hf lastIdx) with ⟨_, B, _, hBsupp⟩
  have htsum_rhs :
      (∑' x : ℤ, f₀' x * ((K : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) K,
        ∏ j : Fin (m + 1), f' j (x + α' j * z))) =
      ∑ x ∈ B, f₀' x * ((K : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) K,
        ∏ j : Fin (m + 1), f' j (x + α' j * z)) :=
    tsum_eq_sum fun x hx => by dsimp only [f₀']; rw [hBsupp x hx, zero_mul]
  have htsum_lhs : ∀ z ∈ Finset.Icc (1 : ℤ) K,
      (∑' x : ℤ, f₀' x * ∏ j : Fin (m + 1), f' j (x + α' j * z)) =
      ∑ x ∈ B, f₀' x * ∏ j : Fin (m + 1), f' j (x + α' j * z) := fun z _ =>
    tsum_eq_sum fun x hx => by dsimp only [f₀']; rw [hBsupp x hx, zero_mul]
  rw [htsum_rhs, Finset.sum_congr rfl htsum_lhs, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]; ring

private lemma boxPowR_cons_linBoxDir_eq (m L : ℕ) (hL : 1 ≤ L) (α : Fin (m + 2) → ℤ) (g : ℤ → ℂ) :
    let α' : Fin (m + 1) → ℤ := fun j => α j.castSucc - α (Fin.last (m + 1))
    let ν' : Fin (m + 1) → DirWeight := fun j =>
      (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale (linBoxDir (Nat.succ_pos m) α' j)
    boxPowR (Fin.cons (α := fun _ => DirWeight)
      ((DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale (α 0)) ν') g =
    boxPowR (fun j : Fin (m + 2) =>
      (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale (linBoxDir (Nat.succ_pos (m + 1)) α j)) g := by
  intro α' ν'
  let e : Fin (m + 2) ≃ Fin (m + 2) :=
    { toFun := fun i =>
        if h0 : i.val = 0 then ⟨0, by omega⟩
        else if h1 : i.val = 1 then Fin.last (m + 1)
        else ⟨i.val - 1, by omega⟩
      invFun := fun k =>
        if h0 : k.val = 0 then ⟨0, by omega⟩
        else if hlast : k.val = m + 1 then ⟨1, by omega⟩
        else ⟨k.val + 1, by omega⟩
      left_inv := fun i => by
        ext
        by_cases h0 : i.val = 0
        · simp [h0]
        · by_cases h1 : i.val = 1
          · simp [h1]
          · have hlt : i.val - 1 ≠ 0 := by omega
            have hne : i.val - 1 ≠ m + 1 := by omega
            simp [h0, h1, hlt, hne]; omega
      right_inv := fun k => by
        ext
        by_cases h0 : k.val = 0
        · simp [h0]
        · by_cases hlast : k.val = m + 1
          · simp [hlast]
          · simp [h0, hlast] }
  have hcomp : (Fin.cons (α := fun _ => DirWeight)
        ((DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale (α 0)) ν') =
      (fun j : Fin (m + 2) =>
        (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale (linBoxDir (Nat.succ_pos (m + 1)) α j)) ∘ e := by
    ext i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Function.comp_apply, e, Equiv.coe_fn_mk, Fin.val_zero, ↓reduceDIte,
        linBoxDir, ↓reduceIte]
      rfl
    | succ j =>
      simp only [Fin.cons_succ, ν', Function.comp_apply]
      congr 1
      by_cases hj0 : j.val = 0
      · have hj_eq : j = 0 := Fin.ext hj0
        have heval : e j.succ = Fin.last (m + 1) := by
          ext; dsimp only [e, Equiv.coe_fn_mk]
          have h0 : j.succ.val ≠ 0 := by simp
          have h1 : j.succ.val = 1 := by simp [hj0]
          simp only [eq_false h0, eq_true h1, ↓reduceDIte]
        rw [heval]
        simp only [linBoxDir, eq_true hj0, ↓reduceIte, Fin.val_last, Nat.succ_ne_zero, α']
        have h00 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).castSucc = (⟨0, Nat.succ_pos (m + 1)⟩ : Fin (m + 2)) := by
          ext; rfl
        rw [h00]
      · have heval : e j.succ = j.castSucc := by
          apply Fin.ext
          dsimp only [e, Equiv.coe_fn_mk]
          have h0 : j.val + 1 ≠ 0 := by omega
          have h1 : j.val + 1 ≠ 1 := by omega
          simp only [Fin.val_succ, eq_false h0, eq_false h1, ↓reduceDIte, add_tsub_cancel_right, Fin.val_castSucc]
        rw [heval]
        have hcj0 : j.castSucc.val ≠ 0 := by simpa using hj0
        simp only [linBoxDir, eq_false hj0, eq_false hcj0, ↓reduceIte, α']
        have h00 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).castSucc = (⟨0, Nat.succ_pos (m + 1)⟩ : Fin (m + 2)) := by
          ext; rfl
        rw [h00]; ring
  unfold boxPowR
  rw [hcomp, boxPow_perm]

private lemma pow_split_two (k : ℕ) {a e : ℝ} (ha : 0 ≤ a) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    (2 * a + 2 * e) ^ (2 ^ k) ≤ (4 : ℝ) ^ (2 ^ k) * (a ^ (2 ^ k) + e) := by
  have hp_pos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have h1 := pow_two_add_le k (mul_nonneg zero_le_two ha) (mul_nonneg zero_le_two he0)
  have h4 : (2 : ℝ) ^ (2 ^ k) * (2 : ℝ) ^ (2 ^ k) = (4 : ℝ) ^ (2 ^ k) := by rw [← mul_pow]; norm_num
  have hε : e ^ (2 ^ k) ≤ e := pow_le_of_le_one he0 he1 (by omega)
  calc (2 * a + 2 * e) ^ (2 ^ k)
      ≤ (2 : ℝ) ^ (2 ^ k) * ((2 * a) ^ (2 ^ k) + (2 * e) ^ (2 ^ k)) := h1
    _ = (4 : ℝ) ^ (2 ^ k) * (a ^ (2 ^ k) + e ^ (2 ^ k)) := by
        rw [mul_pow (2 : ℝ) a (2 ^ k), mul_pow (2 : ℝ) e (2 ^ k), ← mul_add, ← mul_assoc, h4]
    _ ≤ (4 : ℝ) ^ (2 ^ k) * (a ^ (2 ^ k) + e) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hε) (by positivity)

private lemma linear_avg_step_bound (m : ℕ) {N K L : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hL : 1 ≤ L) (hLK : L ≤ K)
    (α : Fin (m + 2) → ℤ)
    {f₀ : ℤ → ℂ} (hf₀ : SuppBounded N f₀)
    {f : Fin (m + 2) → ℤ → ℂ} (hf : ∀ j : Fin (m + 2), SuppBounded N (f j)) :
    let lastIdx : Fin (m + 2) := Fin.last (m + 1)
    let α' : Fin (m + 1) → ℤ := fun j => α j.castSucc - α lastIdx
    let f₀' : ℤ → ℤ → ℂ := fun a => delta1 (α lastIdx * a) (f lastIdx)
    let f' : ℤ → Fin (m + 1) → ℤ → ℂ := fun a j => delta1 (α j.castSucc * a) (f j.castSucc)
    let Y : ℤ → ℝ := fun a => (N : ℝ)⁻¹ *
      ‖∑' x : ℤ, f₀' a x * ((K : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) K,
        ∏ j : Fin (m + 1), f' a j (x + α' j * z))‖
    ((N : ℝ)⁻¹ * ‖∑' x : ℤ, f₀ x * ((K : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) K,
      ∏ j : Fin (m + 2), f j (x + α j * z))‖) ^ 2 ≤
    2 * (((L : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) L, ∑ h₂ ∈ Finset.Icc (1 : ℤ) L,
      Y (h₁ - h₂)) + 2 * ((L : ℝ) / (K : ℝ)) := by
  intro lastIdx α' f₀' f' Y
  let F : ℤ → ℤ → ℂ := fun z x => ∏ j : Fin (m + 2), f j (x + α j * z)
  have hF : ∀ z : ℤ, SuppBounded N (F z) := fun z =>
    suppBounded_finset_prod Finset.univ (fun j x => f j (x + α j * z))
      (fun j _ x => (hf j).1 _) ⟨0, Finset.mem_univ _, suppBounded_shift _ (hf 0)⟩
  have hv := vdc_sum_step hN hK hL hLK hf₀ hF
  have hterm_le : ∀ h₁ ∈ Finset.Icc (1 : ℤ) L, ∀ h₂ ∈ Finset.Icc (1 : ℤ) L,
      (N : ℝ)⁻¹ * (((K : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) K,
        ∑' x : ℤ, F z x * star (F (z + (h₁ - h₂)) x)).re) ≤ Y (h₁ - h₂) := by
    intro h₁ _ h₂ _
    change (N : ℝ)⁻¹ * (((K : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) K,
      ∑' x : ℤ, (∏ j : Fin (m + 2), f j (x + α j * z)) *
        star (∏ j : Fin (m + 2), f j (x + α j * (z + (h₁ - h₂))))).re) ≤ Y (h₁ - h₂)
    rw [linear_avg_step_rew m α hf (h₁ - h₂)]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hsum_le :
      (∑ h₁ ∈ Finset.Icc (1 : ℤ) L, ∑ h₂ ∈ Finset.Icc (1 : ℤ) L,
        (N : ℝ)⁻¹ * (((K : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) K,
          ∑' x : ℤ, F z x * star (F (z + (h₁ - h₂)) x)).re)) ≤
      ∑ h₁ ∈ Finset.Icc (1 : ℤ) L, ∑ h₂ ∈ Finset.Icc (1 : ℤ) L, Y (h₁ - h₂) :=
    Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => hterm_le h₁ hh₁ h₂ hh₂
  have hrhs_le := add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ ((L : ℝ) ^ 2)⁻¹)) zero_le_two)
    (le_refl (2 * ((L : ℝ) / (K : ℝ))))
  exact hv.trans hrhs_le

/-- **KKL Lemma 4.3 (Additive-Error Form)**: Any linear progression average of length `m + 1`
    is controlled by the `(m + 1)`-fold box norm of `f 0` along `linBoxDir` plus `linBoxD m * (L / K)`. -/
lemma linear_averages_box (m : ℕ) {N K L : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hL : 1 ≤ L) (hLK : L ≤ K)
    (α : Fin (m + 1) → ℤ)
    {f₀ : ℤ → ℂ} (hf₀ : SuppBounded N f₀)
    {f : Fin (m + 1) → ℤ → ℂ} (hf : ∀ j : Fin (m + 1), SuppBounded N (f j)) :
    ((N : ℝ)⁻¹ * ‖∑' x : ℤ, f₀ x * ((K : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) K,
        ∏ j : Fin (m + 1), f j (x + α j * z))‖) ^ (2 ^ (m + 1)) ≤
      linBoxC m * ((N : ℝ)⁻¹ *
        boxPowR (fun j : Fin (m + 1) =>
          (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale (linBoxDir (Nat.succ_pos m) α j)) (f 0)) +
      linBoxD m * ((L : ℝ) / (K : ℝ)) := by
  induction m generalizing f₀ with
  | zero =>
    have hF : ∀ z : ℤ, SuppBounded N (fun x => ∏ j : Fin 1, f j (x + α j * z)) := fun z => by
      have heq : (fun x : ℤ => ∏ j : Fin 1, f j (x + α j * z)) = fun x => f 0 (x + α 0 * z) := by
        ext x; exact Fin.prod_univ_one _
      rw [heq]; exact suppBounded_shift _ (hf 0)
    have hv := vdc_sum_step hN hK hL hLK hf₀ hF
    have hKne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcardK : (Finset.Icc (1 : ℤ) K).card = K := by rw [Int.card_Icc]; omega
    have hinner : ∀ h₁ h₂ : ℤ,
        ((K : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) K,
          ∑' x : ℤ, (∏ j : Fin 1, f j (x + α j * z)) *
            star (∏ j : Fin 1, f j (x + α j * (z + (h₁ - h₂))))) =
        ∑' x : ℤ, delta1 (α 0 * (h₁ - h₂)) (f 0) x := by
      intro h₁ h₂
      have hconst : ∀ z ∈ Finset.Icc (1 : ℤ) K,
          (∑' x : ℤ, (∏ j : Fin 1, f j (x + α j * z)) *
            star (∏ j : Fin 1, f j (x + α j * (z + (h₁ - h₂))))) =
          ∑' x : ℤ, delta1 (α 0 * (h₁ - h₂)) (f 0) x := by
        intro z _
        have hpt : ∀ x : ℤ,
            (∏ j : Fin 1, f j (x + α j * z)) * star (∏ j : Fin 1, f j (x + α j * (z + (h₁ - h₂)))) =
            delta1 (α 0 * (h₁ - h₂)) (f 0) (x + α 0 * z) := by
          intro x
          simp only [Fin.prod_univ_one, delta1]
          have hadd : x + α 0 * (z + (h₁ - h₂)) = x + α 0 * z + α 0 * (h₁ - h₂) := by ring
          rw [hadd]
        simp_rw [hpt]
        exact Equiv.tsum_eq (Equiv.addRight (α 0 * z)) (delta1 (α 0 * (h₁ - h₂)) (f 0))
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcardK, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hKne, one_mul]
    simp_rw [hinner] at hv
    have hdir : (fun j : Fin 1 => (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale
          (linBoxDir (Nat.succ_pos 0) α j)) =
        (fun _ : Fin 1 => (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale (α 0)) := by
      ext j; fin_cases j; simp [linBoxDir]
    rw [hdir, boxPowR_one_unifIcc_scale L hL (α 0) (f 0)]
    simp only [linBoxC, linBoxD]
    refine hv.trans (le_of_eq ?_)
    simp_rw [← Finset.mul_sum]
    ring
  | succ m ih =>
    let lastIdx : Fin (m + 2) := Fin.last (m + 1)
    let α' : Fin (m + 1) → ℤ := fun j => α j.castSucc - α lastIdx
    let f₀' : ℤ → ℤ → ℂ := fun a => delta1 (α lastIdx * a) (f lastIdx)
    let f' : ℤ → Fin (m + 1) → ℤ → ℂ := fun a j => delta1 (α j.castSucc * a) (f j.castSucc)
    let Y : ℤ → ℝ := fun a => (N : ℝ)⁻¹ *
      ‖∑' x : ℤ, f₀' a x * ((K : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) K,
        ∏ j : Fin (m + 1), f' a j (x + α' j * z))‖
    have hY_nn : ∀ a, 0 ≤ Y a := fun _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _)
    set lhs : ℝ := (N : ℝ)⁻¹ * ‖∑' x : ℤ, f₀ x * ((K : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) K,
        ∏ j : Fin (m + 2), f j (x + α j * z))‖
    set avg : ℝ := ((L : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) L, ∑ h₂ ∈ Finset.Icc (1 : ℤ) L, Y (h₁ - h₂)
    set eps : ℝ := (L : ℝ) / (K : ℝ)
    have hstep_le : lhs ^ 2 ≤ 2 * avg + 2 * eps := linear_avg_step_bound m hN hK hL hLK α hf₀ hf
    let p : ℕ := 2 ^ (m + 1)
    have hpow_eq : 2 ^ (m + 2) = 2 * p := by dsimp only [p]; ring
    rw [hpow_eq, pow_mul]
    have havg_nn : 0 ≤ avg :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hY_nn _)
    have hLK_nn : 0 ≤ eps := by positivity
    have hLK_le1 : eps ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hLK
    have hpow_split : (2 * avg + 2 * eps) ^ p ≤ (4 : ℝ) ^ p * (avg ^ p + eps) :=
      pow_split_two (m + 1) havg_nn hLK_nn hLK_le1
    have hjensen : avg ^ p ≤
        ((L : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) L, ∑ h₂ ∈ Finset.Icc (1 : ℤ) L, Y (h₁ - h₂) ^ p := by
      let S := Finset.Icc (1 : ℤ) L ×ˢ Finset.Icc (1 : ℤ) L
      have hcardS : (S.card : ℝ) = (L : ℝ) ^ 2 := by
        have hLcard : (Finset.Icc (1 : ℤ) L).card = L := by rw [Int.card_Icc]; omega
        have : S.card = L * L := by simp [S, Finset.card_product, hLcard]
        rw [sq]; exact_mod_cast this
      have hprob : ∑ _q ∈ S, ((L : ℝ) ^ 2)⁻¹ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardS, mul_inv_cancel₀ (by positivity)]
      have hj := sum_mul_pow_le_of_prob S (fun _ => ((L : ℝ) ^ 2)⁻¹) (fun _ _ => by positivity)
        hprob (fun q => Y (q.1 - q.2)) (fun q _ => hY_nn _) p
      simpa [avg, S, Finset.sum_product, ← Finset.mul_sum] using hj
    let ν' : Fin (m + 1) → DirWeight := fun j =>
      (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale (linBoxDir (Nat.succ_pos m) α' j)
    have hih_avg :
        ((L : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) L, ∑ h₂ ∈ Finset.Icc (1 : ℤ) L, Y (h₁ - h₂) ^ p ≤
        linBoxC m * ((N : ℝ)⁻¹ *
          boxPowR (fun j : Fin (m + 2) =>
            (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale (linBoxDir (Nat.succ_pos (m + 1)) α j)) (f 0)) +
        linBoxD m * eps := by
      have hpt_ih : ∀ h₁ ∈ Finset.Icc (1 : ℤ) L, ∀ h₂ ∈ Finset.Icc (1 : ℤ) L,
          Y (h₁ - h₂) ^ p ≤
            linBoxC m * ((N : ℝ)⁻¹ * boxPowR ν' (delta1 (α 0 * (h₁ - h₂)) (f 0))) +
            linBoxD m * eps := fun h₁ _ h₂ _ =>
        ih α' (suppBounded_delta1 _ (hf lastIdx)) (fun j => suppBounded_delta1 _ (hf j.castSucc))
      have hcardL : (Finset.Icc (1 : ℤ) L).card = L := by rw [Int.card_Icc]; omega
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc ((L : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) L, ∑ h₂ ∈ Finset.Icc (1 : ℤ) L, Y (h₁ - h₂) ^ p
          ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) L, ∑ h₂ ∈ Finset.Icc (1 : ℤ) L,
              (linBoxC m * ((N : ℝ)⁻¹ * boxPowR ν' (delta1 (α 0 * (h₁ - h₂)) (f 0))) +
               linBoxD m * eps) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => hpt_ih h₁ hh₁ h₂ hh₂)
              (by positivity)
        _ = linBoxC m * ((N : ℝ)⁻¹ * (((L : ℝ) ^ 2)⁻¹ *
              ∑ h₁ ∈ Finset.Icc (1 : ℤ) L, ∑ h₂ ∈ Finset.Icc (1 : ℤ) L,
                boxPowR ν' (delta1 (α 0 * (h₁ - h₂)) (f 0)))) +
            linBoxD m * eps := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcardL, nsmul_eq_mul]
            field_simp
        _ = linBoxC m * ((N : ℝ)⁻¹ *
              boxPowR (Fin.cons (α := fun _ => DirWeight)
                ((DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale (α 0)) ν') (f 0)) +
            linBoxD m * eps := by
            rw [boxPowR_cons_unifIcc_scale L hL (α 0) ν' (f 0)]
        _ = _ := by rw [boxPowR_cons_linBoxDir_eq m L hL α (f 0)]
    have hfinal := (pow_le_pow_left₀ (sq_nonneg lhs) hstep_le p).trans (hpow_split.trans
      (mul_le_mul_of_nonneg_left (add_le_add (hjensen.trans hih_avg) (le_refl eps)) (by positivity)))
    refine hfinal.trans (le_of_eq ?_)
    simp only [linBoxC, linBoxD, p]
    ring

end Conjectures.Goldbach.Ogp07.Peluse
