import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part009
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part010
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part014
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part015
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part017

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace Jsp000881

theorem integralRows_triangle_gowers_bound {p : ℕ} [Fact p.Prime] {θ : PlaneIndex} {z : ℤ}
    (hz : 100 ≤ z) (hθ : ParameterBox θ z) (hp : determinantBound z < (p : ℤ))
    (i j₁ j₂ : Fin 6) (js : List (Fin 6)) (hlen : js.length = 3)
    (hpair : j₁ ≠ j₂) (hi : i ∉ j₁ :: j₂ :: js)
    (f : ZMod p → ℂ) (g : Fin 6 → ZMod p → ℂ)
    {B G : ℝ} (hB : 0 < B) (hg : ∀ j u, ‖g j u‖ ≤ B)
    (hG : 0 ≤ G) (hf : gowersCubeMoment 5 f ≤ G ^ 32)
    {E F : Finset (ZMod p)} (hE : E.Nonempty) (hF : F.Nonempty) (s t : ZMod p) :
    ‖meanC (fun x : ZMod p × ZMod p =>
      triangleCutoff E (x.1 - s) * triangleCutoff F (x.2 - t) *
        (f ((integralRowMod θ p i).eval x.1 x.2) *
          ((j₁ :: j₂ :: js).map fun j => g j ((integralRowMod θ p j).eval x.1 x.2)).prod))‖ ≤
      B ^ 5 * G := by
  let w : Fin 6 → BoundedAffineWeight (ZMod p) := fun j =>
    ⟨integralRowDirection hz hθ hp j, (integralRowMod θ p j).constant,
      fun u => g j u / (B : ℂ), fun u => by
        rw [norm_div, Complex.norm_of_nonneg hB.le]
        exact (div_le_iff₀ hB).mpr (by simpa only [one_mul] using hg j u)⟩
  have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have heval (j : Fin 6) (x : ZMod p × ZMod p) :
      (w j).eval x = g j ((integralRowMod θ p j).eval x.1 x.2) / (B : ℂ) := by
    simp only [w, BoundedAffineWeight.eval, integralRowDirection_eval]
  have hprod (L : List (Fin 6)) (x : ZMod p × ZMod p) :
      affineWeightProduct x (L.map w) =
        (L.map fun j => g j ((integralRowMod θ p j).eval x.1 x.2)).prod / (B : ℂ) ^ L.length := by
    induction L with
    | nil => simp [affineWeightProduct]
    | cons j L ih =>
      simp only [List.map_cons, List.prod_cons, affineWeightProduct, heval, ih, List.length_cons, pow_succ']
      rw [div_mul_div_comm]
  have hdet1 : (w j₁).dir.a * (w j₂).dir.b - (w j₁).dir.b * (w j₂).dir.a ≠ 0 :=
    integralRowDirection_independent hz hθ hp hpair
  have hdet2 : ∀ v ∈ w j₁ :: w j₂ :: js.map w,
      v.dir.a * (integralRowDirection hz hθ hp i).b -
        v.dir.b * (integralRowDirection hz hθ hp i).a ≠ 0 := by
    intro v hv
    change v ∈ (j₁ :: j₂ :: js).map w at hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact integralRowDirection_independent hz hθ hp (fun h : j = i => hi (h ▸ hj))
  have htarget (x : ZMod p × ZMod p) :
      f (linearRow (integralRowDirection hz hθ hp i).a (integralRowDirection hz hθ hp i).b x +
        (integralRowMod θ p i).constant) = f ((integralRowMod θ p i).eval x.1 x.2) := by
    rw [integralRowDirection_eval]
  let M := fun x : ZMod p × ZMod p =>
    triangleCutoff E (x.1 - s) * triangleCutoff F (x.2 - t) *
      (f ((integralRowMod θ p i).eval x.1 x.2) * affineWeightProduct x ((j₁ :: j₂ :: js).map w))
  have hbound : ‖meanC M‖ ≤ G := by
    unfold M
    simpa only [htarget, List.map_cons] using
      prime_triangle_weights_gowers_bound (w j₁) (w j₂) (js.map w) (by simpa using hlen) hdet1
        (integralRowDirection hz hθ hp i) (integralRowMod θ p i).constant f hdet2 hE hF s t hG hf
  have heq (x : ZMod p × ZMod p) :
      triangleCutoff E (x.1 - s) * triangleCutoff F (x.2 - t) *
        (f ((integralRowMod θ p i).eval x.1 x.2) *
          ((j₁ :: j₂ :: js).map fun j => g j ((integralRowMod θ p j).eval x.1 x.2)).prod) =
        (B : ℂ) ^ 5 * M x := by
    dsimp only [M]
    rw [hprod, show (j₁ :: j₂ :: js).length = 5 by simp [hlen]]
    field_simp [hBc] <;> ring
  simp_rw [heq, meanC_mul_left, norm_mul, norm_pow, Complex.norm_of_nonneg hB.le]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

end Jsp000881

end

section
namespace Jsp000881

def sideMaskRadius (l : ℤ) : ℕ := ((l - 1) / 2).toNat

def sideMaskCenter (s l : ℤ) : ℤ := s + (sideMaskRadius l : ℤ)

def sideMaskCoreStart (s l : ℤ) : ℤ := sideMaskCenter s l - (sideMaskRadius l : ℤ) / 2

def sideMaskCoreLength (l : ℤ) : ℤ := 2 * ((sideMaskRadius l : ℤ) / 2) + 1

noncomputable def sideMask (p : ℕ) (s l : ℤ) (z : ZMod p) : ℂ :=
  triangleCutoff (triangleInterval p (sideMaskRadius l)) (z - (sideMaskCenter s l : ZMod p))

theorem sideMaskRadius_cast {l : ℤ} (hl : 1 ≤ l) :
    (sideMaskRadius l : ℤ) = (l - 1) / 2 := by
  unfold sideMaskRadius
  exact Int.toNat_of_nonneg (by omega)

theorem sideMaskRadius_lt_length {l : ℤ} (hl : 1 ≤ l) : (sideMaskRadius l : ℤ) < l := by
  rw [sideMaskRadius_cast hl]
  omega

theorem sideMaskCore_Ico (s l : ℤ) :
    interval (sideMaskCoreStart s l) (sideMaskCoreLength l) =
      Finset.Ico (sideMaskCenter s l - (sideMaskRadius l : ℤ) / 2)
        (sideMaskCenter s l + (sideMaskRadius l : ℤ) / 2 + 1) := by
  unfold interval sideMaskCoreStart sideMaskCoreLength
  congr 1
  ring

theorem sideMaskCoreLength_nonneg (l : ℤ) : 0 ≤ sideMaskCoreLength l := by
  unfold sideMaskCoreLength
  have hM : (0 : ℤ) ≤ (sideMaskRadius l : ℤ) := Nat.cast_nonneg _
  omega

theorem sideMaskCore_card (s l : ℤ) :
    ((interval (sideMaskCoreStart s l) (sideMaskCoreLength l)).card : ℝ) =
      (sideMaskCoreLength l : ℝ) :=
  card_interval _ _ (sideMaskCoreLength_nonneg l)

theorem sideMaskCoreLength_ge_quarter {l : ℤ} (hl : 8 ≤ l) : l ≤ 4 * sideMaskCoreLength l := by
  unfold sideMaskCoreLength
  rw [sideMaskRadius_cast (by omega : 1 ≤ l)]
  omega

theorem sideMaskCoreLength_le_length {l : ℤ} (hl : 1 ≤ l) : sideMaskCoreLength l ≤ l := by
  unfold sideMaskCoreLength
  rw [sideMaskRadius_cast hl]
  omega

theorem sideMaskCoreLength_real_ge_quarter {l : ℤ} (hl : 8 ≤ l) :
    (l : ℝ) / 4 ≤ (sideMaskCoreLength l : ℝ) := by
  have h : (l : ℝ) ≤ 4 * (sideMaskCoreLength l : ℝ) := by
    exact_mod_cast sideMaskCoreLength_ge_quarter hl
  linarith only [h]

private theorem center_add_mem_side {s l t : ℤ} (hl : 1 ≤ l)
    (ht : |t| ≤ (sideMaskRadius l : ℤ)) : sideMaskCenter s l + t ∈ interval s l := by
  have hr := sideMaskRadius_cast hl
  obtain ⟨hlo, hhi⟩ := abs_le.mp ht
  unfold interval sideMaskCenter
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

private theorem mem_sideMaskCore_abs {s l x : ℤ}
    (hx : x ∈ interval (sideMaskCoreStart s l) (sideMaskCoreLength l)) :
    2 * |x - sideMaskCenter s l| ≤ (sideMaskRadius l : ℤ) := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
  unfold sideMaskCoreStart at hlo hhi
  unfold sideMaskCoreLength at hhi
  have h : |x - sideMaskCenter s l| ≤ (sideMaskRadius l : ℤ) / 2 :=
    abs_le.mpr ⟨by omega, by omega⟩
  have h₂ := mul_le_mul_of_nonneg_left h (by decide : (0 : ℤ) ≤ 2)
  omega

theorem sideMaskCore_subset_side {s l : ℤ} (hl : 1 ≤ l) :
    interval (sideMaskCoreStart s l) (sideMaskCoreLength l) ⊆ interval s l := by
  intro x hx
  have hbound := mem_sideMaskCore_abs hx
  have hm : (0 : ℤ) ≤ (sideMaskRadius l : ℤ) := Nat.cast_nonneg _
  have hy := center_add_mem_side (s := s) hl (show |x - sideMaskCenter s l| ≤ (sideMaskRadius l : ℤ) by omega)
  rw [show sideMaskCenter s l + (x - sideMaskCenter s l) = x by ring] at hy
  exact hy

theorem sideMask_re_bounds (p : ℕ) (s l : ℤ) (z : ZMod p) :
    0 ≤ (sideMask p s l z).re ∧ (sideMask p s l z).re ≤ 1 :=
  triangleCutoff_re_bounds _ _

private theorem cutoff_eq_ofReal_re {K : Type*} [Add K] (E : Finset K) (t : K) :
    triangleCutoff E t = ((triangleCutoff E t).re : ℂ) := by
  rw [triangleCutoff_re_eq]
  unfold triangleCutoff
  push_cast <;> rfl

theorem sideMask_eq_ofReal_re (p : ℕ) (s l : ℤ) (z : ZMod p) :
    sideMask p s l z = ((sideMask p s l z).re : ℂ) :=
  cutoff_eq_ofReal_re _ _

theorem sideMask_re_ge_half_of_mem_core {p : ℕ} {s l x : ℤ} (hp : sideMaskRadius l < p)
    (hx : x ∈ interval (sideMaskCoreStart s l) (sideMaskCoreLength l)) :
    (1 : ℝ) / 2 ≤ (sideMask p s l (x : ZMod p)).re := by
  simpa only [sideMask, Int.cast_sub] using
    triangleInterval_re_ge_half hp (x - sideMaskCenter s l) (mem_sideMaskCore_abs hx)

theorem sideMask_support {p : ℕ} {s l : ℤ} (hl : 1 ≤ l) {z : ZMod p}
    (h : sideMask p s l z ≠ 0) : ∃ x ∈ interval s l, z = (x : ZMod p) := by
  obtain ⟨t, ht, he⟩ := triangleInterval_translate_support
    (p := p) (M := sideMaskRadius l) (c := (sideMaskCenter s l : ZMod p)) h
  exact ⟨sideMaskCenter s l + t, center_add_mem_side hl ht, by simpa only [Int.cast_add] using he⟩

end Jsp000881

end

section
namespace Jsp000881

open scoped BigOperators

export PrimeUniformity (residueSlice_discrepancy)

theorem pair_residue_discrepancy (start₁ len₁ start₂ len₂ : ℤ) {p : ℕ} (hp : 0 < p)
    (h₁ : 0 ≤ len₁) (h₂ : 0 ≤ len₂) (r : ZMod p × ZMod p) :
    |(((residueSlice start₁ len₁ r.1).product (residueSlice start₂ len₂ r.2)).card : ℝ) -
      (len₁ : ℝ) / (p : ℝ) * ((len₂ : ℝ) / (p : ℝ))| ≤
        (len₁ : ℝ) / (p : ℝ) + (len₂ : ℝ) / (p : ℝ) + 1 := by
  let a : ℝ := (len₁ : ℝ) / (p : ℝ)
  let b : ℝ := (len₂ : ℝ) / (p : ℝ)
  let x : ℝ := (residueSlice start₁ len₁ r.1).card
  let y : ℝ := (residueSlice start₂ len₂ r.2).card
  have ha : 0 ≤ a := div_nonneg (by exact_mod_cast h₁) (by exact_mod_cast hp.le)
  have hb : 0 ≤ b := div_nonneg (by exact_mod_cast h₂) (by exact_mod_cast hp.le)
  have hx : |x - a| ≤ 1 := residueSlice_discrepancy start₁ len₁ hp h₁ r.1
  have hy : |y - b| ≤ 1 := residueSlice_discrepancy start₂ len₂ hp h₂ r.2
  simp only [Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul]
  change |x * y - a * b| ≤ a + b + 1
  rw [show x * y - a * b = (a * (y - b) + b * (x - a)) + (x - a) * (y - b) by ring]
  calc
    _ ≤ |a * (y - b) + b * (x - a)| + |(x - a) * (y - b)| := abs_add_le _ _
    _ ≤ (|a * (y - b)| + |b * (x - a)|) + |(x - a) * (y - b)| :=
      (add_le_add) (abs_add_le _ _) le_rfl
    _ ≤ _ := by
      simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      have h₁' := mul_le_mul_of_nonneg_left hy ha
      have h₂' := mul_le_mul_of_nonneg_left hx hb
      have h₃' := mul_le_mul hx hy (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      linarith only [h₁', h₂', h₃']

noncomputable def rectangleWithResidues {p : ℕ} (start₁ len₁ start₂ len₂ : ℤ)
    (R : Finset (ZMod p × ZMod p)) : Finset (ℤ × ℤ) :=
  ((interval start₁ len₁).product (interval start₂ len₂)).filter
    fun nm => ((nm.1 : ZMod p), (nm.2 : ZMod p)) ∈ R

private theorem card_rectangleWithResidues {p : ℕ} (start₁ len₁ start₂ len₂ : ℤ)
    (R : Finset (ZMod p × ZMod p)) :
    (rectangleWithResidues start₁ len₁ start₂ len₂ R).card =
      ∑ r ∈ R, ((residueSlice start₁ len₁ r.1).product (residueSlice start₂ len₂ r.2)).card := by
  classical
  let f := fun nm : ℤ × ℤ => ((nm.1 : ZMod p), (nm.2 : ZMod p))
  have hf : ∀ nm ∈ rectangleWithResidues start₁ len₁ start₂ len₂ R, f nm ∈ R := by
    intro nm hnm
    unfold rectangleWithResidues at hnm
    exact (Finset.mem_filter.mp hnm).2
  rw [Finset.card_eq_sum_card_fiberwise hf]
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨r₁, r₂⟩ := r
  congr 1
  ext x
  simp only [rectangleWithResidues, residueSlice, Finset.product_eq_sprod,
    Finset.mem_filter, Finset.mem_product,
    f, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨hx₁, hx₂⟩, _⟩, h₁, h₂⟩
    exact ⟨⟨hx₁, h₁⟩, hx₂, h₂⟩
  · rintro ⟨⟨hx₁, h₁⟩, hx₂, h₂⟩
    exact ⟨⟨⟨hx₁, hx₂⟩, by rwa [h₁, h₂]⟩, h₁, h₂⟩

theorem rectangleWithResidues_discrepancy {p : ℕ} (hp : 0 < p)
    (start₁ len₁ start₂ len₂ : ℤ) (h₁ : 0 ≤ len₁) (h₂ : 0 ≤ len₂)
    (R : Finset (ZMod p × ZMod p)) :
    |((rectangleWithResidues start₁ len₁ start₂ len₂ R).card : ℝ) -
      (R.card : ℝ) * ((len₁ : ℝ) / (p : ℝ) * ((len₂ : ℝ) / (p : ℝ)))| ≤
      (R.card : ℝ) * ((len₁ : ℝ) / (p : ℝ) + (len₂ : ℝ) / (p : ℝ) + 1) := by
  let main := (len₁ : ℝ) / (p : ℝ) * ((len₂ : ℝ) / (p : ℝ))
  let err := (len₁ : ℝ) / (p : ℝ) + (len₂ : ℝ) / (p : ℝ) + 1
  let card := fun r : ZMod p × ZMod p =>
    (((residueSlice start₁ len₁ r.1).product (residueSlice start₂ len₂ r.2)).card : ℝ)
  have hC : ((rectangleWithResidues start₁ len₁ start₂ len₂ R).card : ℝ) = ∑ r ∈ R, card r :=
    by
      dsimp only [card]
      rw [← Nat.cast_sum]
      exact_mod_cast (card_rectangleWithResidues start₁ len₁ start₂ len₂ R)
  have hmain : (R.card : ℝ) * main = ∑ _r ∈ R, main := by rw [Finset.sum_const, nsmul_eq_mul]
  change |((rectangleWithResidues start₁ len₁ start₂ len₂ R).card : ℝ) -
    (R.card : ℝ) * main| ≤ (R.card : ℝ) * err
  rw [hC, hmain, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ R, |card r - main| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, err := Finset.sum_le_sum fun r _ =>
      pair_residue_discrepancy start₁ len₁ start₂ len₂ hp h₁ h₂ r
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

def residuePairCRT {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m * n) × ZMod (m * n)) ≃ ((ZMod m × ZMod m) × (ZMod n × ZMod n)) :=
  ((ZMod.chineseRemainder h).toEquiv.prodCongr (ZMod.chineseRemainder h).toEquiv).trans
    (Equiv.prodProdProdComm _ _ _ _)

theorem residuePairCRT_intCast {m n : ℕ} (h : m.Coprime n) (a b : ℤ) :
    residuePairCRT h ((a : ZMod (m * n)), (b : ZMod (m * n))) =
      (((a : ZMod m), (b : ZMod m)), ((a : ZMod n), (b : ZMod n))) := by
  simp only [residuePairCRT, Equiv.trans_apply, Equiv.prodCongr_apply]
  change (Equiv.prodProdProdComm _ _ _ _)
    ((ZMod.chineseRemainder h) (a : ZMod (m * n)),
      (ZMod.chineseRemainder h) (b : ZMod (m * n))) = _
  rw [map_intCast, map_intCast]
  rfl

def liftResiduePairs {m n : ℕ} (h : m.Coprime n)
    (A : Finset (ZMod m × ZMod m)) (B : Finset (ZMod n × ZMod n)) :
    Finset (ZMod (m * n) × ZMod (m * n)) :=
  (A.product B).map (residuePairCRT h).symm.toEmbedding

theorem card_liftResiduePairs {m n : ℕ} (h : m.Coprime n)
    (A : Finset (ZMod m × ZMod m)) (B : Finset (ZMod n × ZMod n)) :
    (liftResiduePairs h A B).card = A.card * B.card := by
  rw [liftResiduePairs, Finset.card_map, Finset.product_eq_sprod, Finset.card_product]

theorem mem_liftResiduePairs {m n : ℕ} (h : m.Coprime n)
    (A : Finset (ZMod m × ZMod m)) (B : Finset (ZMod n × ZMod n)) (a b : ℤ) :
    ((a : ZMod (m * n)), (b : ZMod (m * n))) ∈ liftResiduePairs h A B ↔
    ((a : ZMod m), (b : ZMod m)) ∈ A ∧ ((a : ZMod n), (b : ZMod n)) ∈ B := by
  rw [liftResiduePairs, Finset.product_eq_sprod, Finset.mem_map]
  constructor
  · rintro ⟨v, hv, he⟩
    have hres := congrArg (residuePairCRT h) he
    change residuePairCRT h ((residuePairCRT h).symm v) =
      residuePairCRT h ((a : ZMod (m * n)), (b : ZMod (m * n))) at hres
    rw [Equiv.apply_symm_apply, residuePairCRT_intCast] at hres
    subst v
    exact Finset.mem_product.mp hv
  · intro hAB
    refine ⟨(((a : ZMod m), (b : ZMod m)), ((a : ZMod n), (b : ZMod n))),
      Finset.mem_product.mpr hAB, ?_⟩
    change (residuePairCRT h).symm _ = _
    rw [← residuePairCRT_intCast h a b, Equiv.symm_apply_apply]

end Jsp000881

end
