import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.Edges
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.BigOperators.Fin

/- Adapted from @zhengjieji, Seven, 20 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 15, degree eight and five positions. -/
open Seven

-- WedgeWords
section
open scoped BigOperators ComplexConjugate Classical
namespace Fifteen
noncomputable section

abbrev WedgeMode (L : Type*) := L → Fin 5 × Fin 5

variable {L R Γ : Type*} [Fintype L] [AddCommGroup R] [AddCommGroup Γ]
  {k : ℕ} [NeZero k]

def wedgeEdge (d : WedgeMode L) (l : L) : Fin 5 × Fin 5 :=
  if (d l).1 ≠ (d l).2 then d l else (0,1)

def wedgeHits (d : WedgeMode L) : Finset L :=
  Finset.univ.filter fun l => (d l).1 ≠ (d l).2

def wedgeSlots (k : ℕ) [NeZero k] (d : WedgeMode L) (l : L) : Finset (Fin k) :=
  if (d l).1 ≠ (d l).2 then Finset.univ else {0}

def wedgeWord (x : L → Fin 5 → Fin 5 → Fin k → R) (d : WedgeMode L) (a : L → Fin k) :=
  ∑ l, x l (wedgeEdge d l).1 (wedgeEdge d l).2 (a l)

def wedgeWords (x : L → Fin 5 → Fin 5 → Fin k → R) (d : WedgeMode L) : Finset R :=
  (Fintype.piFinset (wedgeSlots k d)).image (wedgeWord x d)

def WedgeInj (x : L → Fin 5 → Fin 5 → Fin k → R) : Prop :=
  ∀ d : WedgeMode L, (∀ l, (d l).1 ≠ (d l).2) →
    Function.Injective (fun a : L → Fin k => ∑ l, x l (d l).1 (d l).2 (a l))

omit [NeZero k] in
lemma WedgeInj.word {x : L → Fin 5 → Fin 5 → Fin k → R} (hx : WedgeInj x)
    (d : WedgeMode L) : Function.Injective (wedgeWord x d) := by
  apply hx (wedgeEdge d)
  intro l
  unfold wedgeEdge
  split
  · assumption
  · decide

lemma wedge_mode_card : Fintype.card (WedgeMode L) = 25 ^ Fintype.card L := by
  simp [WedgeMode, Fintype.card_prod]

lemma wedge_card {x : L → Fin 5 → Fin 5 → Fin k → R} (hx : WedgeInj x)
    (d : WedgeMode L) : (wedgeWords x d).card = k ^ (wedgeHits d).card := by
  rw [wedgeWords, Finset.card_image_of_injective _ (hx.word d), Fintype.card_piFinset,
    ← Finset.prod_const, wedgeHits, Finset.prod_filter]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases h : (d l).1 ≠ (d l).2 <;> simp [wedgeSlots, h]

omit [Fintype L] in
private lemma wedge_char_sum (ξ : AddChar Γ ℂ) (y : L → Γ) (s : Finset L) :
    ξ (∑ l ∈ s, y l) = ∏ l ∈ s, ξ (y l) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.sum_insert hl, AddChar.map_add_eq_mul, ih, Finset.prod_insert hl]

def wedgeSymbol (π : R →+ Γ) (W : Finset R) (ξ : AddChar Γ ℂ) : ℂ :=
  𝔼 w ∈ W, ξ (π w)

theorem wedge_symbol_prod (π : R →+ Γ) (ξ : AddChar Γ ℂ)
    {x : L → Fin 5 → Fin 5 → Fin k → R} (hx : WedgeInj x) (d : WedgeMode L) :
    wedgeSymbol π (wedgeWords x d) ξ =
      ∏ l, 𝔼 a ∈ wedgeSlots k d l, ξ (π (x l (wedgeEdge d l).1 (wedgeEdge d l).2 a)) := by
  simp only [wedgeSymbol, Finset.expect_eq_sum_div_card]
  rw [wedgeWords, Finset.card_image_of_injective _ (hx.word d), Finset.sum_image
    (hx.word d).injOn, Fintype.card_piFinset, Nat.cast_prod, Finset.prod_div_distrib,
    Finset.prod_univ_sum]
  simp only [wedgeWord, map_sum, wedge_char_sum]

theorem wedge_witness [Nonempty L] [Fintype Γ] (π : R →+ Γ) (ξ : AddChar Γ ℂ)
    {x : L → Fin 5 → Fin 5 → Fin k → R} (hx : WedgeInj x)
    (A : L → SixArray)
    (hA : ∀ l i j, i ≠ j → ‖A l i j‖ = ‖𝔼 a, ξ (π (x l i j a))‖)
    (hgram : ∀ l, cost6 (A l) ≤ 1)
    {γ t : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (ht : t ≤ cost6 (fun i j => 𝔼 l, A l i j)) :
    ∃ d : WedgeMode L, (t - 5 * γ) * Fintype.card L ≤ ((wedgeHits d).card : ℝ) ∧
      γ ^ Fintype.card L ≤ ‖wedgeSymbol π (wedgeWords x d) ξ‖ := by
  have he (l : L) : ∃ p : Fin 5 × Fin 5,
      if p.1 ≠ p.2 then γ ≤ ‖A l p.1 p.2‖ else cost6 (A l) ≤ 5 * γ := by
    by_cases h : ∃ i j, i ≠ j ∧ γ ≤ ‖A l i j‖
    · obtain ⟨i,j,hij,ha⟩ := h
      exact ⟨(i,j), ite_eq_left hij |>.symm ▸ ha⟩
    · push Not at h
      refine ⟨(0,0), ?_⟩
      simpa using cost6_le_five _ hγ (fun i j hij => (h i j hij).le)
  choose d hd using he
  refine ⟨d, ?_, ?_⟩
  · have hu (l : L) : cost6 (A l) ≤ 5*γ + if (d l).1 ≠ (d l).2 then 1 else 0 := by
      split
      · linarith [hgram l]
      · rename_i h
        simpa only [ite_eq_right h, add_zero] using hd l
    have h := ht.trans (cost6_avg Finset.univ A)
    rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (by positivity)] at h
    have hj := h.trans (Finset.sum_le_sum (fun l _ => hu l))
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ] at hj
    unfold wedgeHits
    linarith
  · rw [wedge_symbol_prod π ξ hx d, norm_prod]
    have hg : γ ^ Fintype.card L = ∏ _l : L, γ := by simp
    rw [hg]
    refine Finset.prod_le_prod₀ (fun _ _ => hγ) fun l _ => ?_
    by_cases h : (d l).1 ≠ (d l).2
    · have h₁ := hd l
      rw [ite_eq_left h, hA l _ _ h] at h₁
      simpa only [wedgeSlots, wedgeEdge, ite_eq_left h] using h₁
    · simpa only [wedgeSlots, ite_eq_right h, Finset.expect_singleton, AddChar.norm_apply]
        using hγ'

variable [Fintype Γ]

def wedgeInv (F : AddChar Γ ℂ → ℂ) (y : Γ) : ℂ := 𝔼 ξ, F ξ * ξ (-y)

theorem wedge_inv_fourier (f : Γ → ℂ) (y : Γ) :
    wedgeInv (fiberFourier f) y = f y := by
  simp only [wedgeInv, fiberFourier, Finset.sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
  rw [Finset.expect_sum_comm]
  simp_rw [← Finset.mul_expect, AddChar.expect_apply_eq_ite, ← sub_eq_add_neg, sub_eq_zero]
  simp

theorem wedge_fourier_inv (F : AddChar Γ ℂ → ℂ) (χ : AddChar Γ ℂ) :
    fiberFourier (wedgeInv F) χ = F χ := by
  have h (ξ : AddChar Γ ℂ) (y : Γ) :
      F ξ * ξ (-y) * χ y = F ξ * (χ - ξ) y := by
    rw [AddChar.sub_apply]
    ring
  simp only [fiberFourier, wedgeInv, Finset.expect_mul, h]
  rw [← Finset.expect_sum_comm, Fintype.expect_eq_sum_div_card]
  simp_rw [← Finset.mul_sum, AddChar.sum_eq_ite, sub_eq_zero]
  simp [div_eq_mul_inv, Fintype.card_ne_zero]

theorem wedge_inv_convolution (π : R →+ Γ) (W : Finset R)
    (F : AddChar Γ ℂ → ℂ) (y : Γ) :
    wedgeInv (fun ξ => wedgeSymbol π W ξ * F ξ) y =
      𝔼 w ∈ W, wedgeInv F (y - π w) := by
  simp only [wedgeInv, wedgeSymbol, Finset.expect_mul]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun w _ => Finset.expect_congr rfl fun ξ _ => ?_
  rw [neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

theorem wedge_decompose {D : Type*} [Fintype D] [Nonempty D]
    (π : R →+ Γ) (W : D → Finset R) (f : Γ → ℂ) {b : ℝ} (hb : 0 < b)
    (hmode : ∀ ξ, fiberFourier f ξ ≠ 0 → ∃ d, b ≤ ‖wedgeSymbol π (W d) ξ‖) :
    ∃ g : D → Γ → ℂ, (∀ y, f y = ∑ d, 𝔼 w ∈ W d, g d (y - π w)) ∧
      (∑ d, ∑ y, ‖g d y‖ ^ 2) ≤ (∑ y, ‖f y‖ ^ 2) / b ^ 2 := by
  have hm (ξ : AddChar Γ ℂ) : ∃ d, fiberFourier f ξ ≠ 0 → b ≤ ‖wedgeSymbol π (W d) ξ‖ := by
    by_cases hf : fiberFourier f ξ = 0
    · exact ⟨Classical.arbitrary D, fun h => (h hf).elim⟩
    obtain ⟨d,hd⟩ := hmode ξ hf
    exact ⟨d, fun _ => hd⟩
  choose mode hmode' using hm
  let G (d : D) (ξ : AddChar Γ ℂ) := if d = mode ξ then
    fiberFourier f ξ / wedgeSymbol π (W d) ξ else 0
  have he (ξ : AddChar Γ ℂ) :
      ∑ d, wedgeSymbol π (W d) ξ * G d ξ = fiberFourier f ξ := by
    simp only [G, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hf : fiberFourier f ξ = 0
    · simp [hf]
    have hp := hb.trans_le (hmode' ξ hf)
    exact mul_div_cancel₀ _ (norm_pos_iff.mp hp)
  have hu (ξ : AddChar Γ ℂ) : ∑ d, ‖G d ξ‖ ^ 2 ≤ ‖fiberFourier f ξ‖ ^ 2 / b ^ 2 := by
    rw [Finset.sum_eq_single (mode ξ)]
    · simp only [G, ite_true, norm_div, div_pow]
      by_cases hf : fiberFourier f ξ = 0
      · simp [hf]
      have hs := hmode' ξ hf
      gcongr
    · intro d _ hd
      simp [G, hd]
    · simp
  refine ⟨fun d => wedgeInv (G d), ?_, ?_⟩
  · intro y
    simp_rw [← wedge_inv_convolution, wedgeInv, ← Finset.expect_sum_comm,
      ← Finset.sum_mul, he]
    exact (wedge_inv_fourier f y).symm
  · simp_rw [← fiber_fourier_parseval, wedge_fourier_inv]
    rw [← Finset.expect_sum_comm, Finset.expect_div]
    exact Finset.expect_le_expect fun ξ _ => hu ξ

def wedgeKeep (x : L → Fin 5 → Fin 5 → Fin k → R) (a : ℝ) (d : WedgeMode L) :
    Finset R :=
  if a * Fintype.card L ≤ ((wedgeHits d).card : ℝ) then wedgeWords x d else ∅

theorem wedge_factor [Nonempty L] (π : R →+ Γ)
    {x : L → Fin 5 → Fin 5 → Fin k → R} (hx : WedgeInj x)
    (A : AddChar Γ ℂ → L → SixArray)
    (hA : ∀ ξ l i j, i ≠ j → ‖A ξ l i j‖ = ‖𝔼 a, ξ (π (x l i j a))‖)
    (hgram : ∀ ξ l, cost6 (A ξ l) ≤ 1)
    {γ t : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (f : Γ → ℂ) (hf : ∀ ξ, fiberFourier f ξ ≠ 0 →
      t ≤ cost6 (fun i j => 𝔼 l, A ξ l i j)) :
    ∃ g : WedgeMode L → Γ → ℂ,
      (∀ y, f y = ∑ d, 𝔼 w ∈ wedgeKeep x (t-5*γ) d, g d (y - π w)) ∧
      (∑ d, ∑ y, ‖g d y‖ ^ 2) ≤ (∑ y, ‖f y‖ ^ 2) / (γ ^ Fintype.card L) ^ 2 := by
  refine wedge_decompose π _ f (pow_pos hγ _) ?_
  intro ξ he
  obtain ⟨d,hd,hb⟩ := wedge_witness π ξ hx (A ξ) (hA ξ) (hgram ξ) hγ.le hγ' (hf ξ he)
  exact ⟨d, by simpa only [wedgeKeep, ite_eq_left hd] using hb⟩

section Edge

variable {B : Type*} [CommRing B]

def wedgeLabel (a : Fin 5 → B) (u : L → Fin k → B) (l : L) (i j : Fin 5)
    (q : Fin k) : B := (a j - a i) * (u l q - 1)

def wedgeLayer (π : B →+ Γ) (z g : B) (a : Fin 5 → B)
    (u : L → Fin k → B) (ξ : AddChar Γ ℂ) (l : L) : SixArray :=
  fun i j => 𝔼 q, ξ (π (displacement z a i j (g * u l q)))

def wedgeAxis (π : B →+ Γ) (z g : B) : B →+ Γ where
  toFun w := π (z * g * w)
  map_zero' := by simp
  map_add' _ _ := by rw [mul_add, map_add]

omit [Fintype L] [NeZero k] in
lemma wedge_layer_norm (π : B →+ Γ) (z g : B) (a : Fin 5 → B)
    (u : L → Fin k → B) (ξ : AddChar Γ ℂ) (l : L) (i j : Fin 5) :
    ‖wedgeLayer π z g a u ξ l i j‖ =
      ‖𝔼 q, ξ (wedgeAxis π z g (wedgeLabel a u l i j q))‖ := by
  have he (q : Fin k) : π (displacement z a i j (g * u l q)) =
      π (displacement z a i j g) + wedgeAxis π z g (wedgeLabel a u l i j q) := by
    change _ = _ + π (z * g * ((a j - a i) * (u l q - 1)))
    rw [← map_add]
    unfold displacement
    congr 1
    ring
  simp only [wedgeLayer, he, AddChar.map_add_eq_mul, ← Finset.mul_expect,
    norm_mul, AddChar.norm_apply, one_mul]

omit [Fintype L] in
lemma wedge_layer_gram (π : B →+ Γ) (z g : B) (a : Fin 5 → B)
    (u : L → Fin k → B) (ξ : AddChar Γ ℂ) (l : L) :
    cost6 (wedgeLayer π z g a u ξ l) ≤ 1 := by
  have h (q : Fin k) :
      cost6 (fun i j => ξ (π (displacement z a i j (g * u l q)))) ≤ 1 := by
    have he : edgeSymbol π z a {g * u l q} ξ =
        fun i j => ξ (π (displacement z a i j (g * u l q))) := by
      funext i j
      rw [edgeSymbol, Finset.expect_singleton]
    rw [← he]
    exact cost6_edge_le_one π z a (Finset.singleton_nonempty (g * u l q)) ξ
  refine (cost6_avg Finset.univ
    (fun q i j => ξ (π (displacement z a i j (g * u l q))))).trans ?_
  refine (Finset.expect_le_expect fun q _ => h q).trans ?_
  rw [Finset.expect_const Finset.univ_nonempty]

end Edge

section Patch
variable {D : Type*} [Fintype D] [Nonempty D] {V U : Finset R}

def wedgeBasis (V U : Finset R) (W : D → Finset R) (v : V) (p : D × U) : ℝ :=
  if (v:R) - (p.2:R) ∈ W p.1 then ((W p.1).card * Real.sqrt (Fintype.card D))⁻¹ else 0

omit [Nonempty D] in
lemma wedgeBasis_nonneg (W : D → Finset R) (v : V) (p : D × U) :
    0 ≤ wedgeBasis V U W v p := by
  unfold wedgeBasis
  split <;> positivity

omit [AddCommGroup R] in
private lemma wedge_filter_le (T : Finset R) (W : Finset R) (a : T → R)
    (ha : Function.Injective a) :
    ((Finset.univ : Finset T).filter fun v => a v ∈ W).card ≤ W.card := by
  rw [← Finset.card_image_of_injective _ ha]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
  exact (Finset.mem_filter.mp hv).2

lemma wedgeBasis_row (W : D → Finset R) (v : V) :
    ∑ p, wedgeBasis V U W v p ≤ Real.sqrt (Fintype.card D) := by
  have hc : 0 < Real.sqrt (Fintype.card D) := by positivity
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _d : D, (Real.sqrt (Fintype.card D))⁻¹ := by
      refine Finset.sum_le_sum fun d _ => ?_
      simp only [wedgeBasis, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hn := wedge_filter_le U (W d) (fun u => (v:R) - (u:R)) (by
        intro i j h
        exact Subtype.ext (sub_right_inj.mp h))
      apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity))
      by_cases h : (W d).card = 0
      · simp [h]
      have hp : 0 < ((W d).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      exact le_of_eq (by field_simp)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← div_eq_mul_inv,
        div_eq_iff hc.ne', ← sq, Real.sq_sqrt (by positivity)]

lemma wedgeBasis_col (W : D → Finset R) (p : D × U) :
    ∑ v, wedgeBasis V U W v p ≤ (Real.sqrt (Fintype.card D))⁻¹ := by
  simp only [wedgeBasis, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hn := wedge_filter_le V (W p.1) (fun v => (v:R) - (p.2:R)) (by
    intro i j h
    exact Subtype.ext (sub_left_inj.mp h))
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity))
  by_cases h : (W p.1).card = 0
  · simp [h]
  have hp : 0 < ((W p.1).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  exact le_of_eq (by field_simp)

lemma wedgeBasis_row_sq (W : D → Finset R) (v : V) {r : ℝ} (hr : 0 ≤ r)
    (hW : ∀ d, (W d).Nonempty → ((W d).card : ℝ)⁻¹ ≤ r) :
    ∑ p, (wedgeBasis V U W v p) ^ 2 ≤ r := by
  let c := Real.sqrt (Fintype.card D)
  have hc : 0 < c := by unfold c; positivity
  have he (p : D × U) : wedgeBasis V U W v p ≤ r / c := by
    unfold wedgeBasis
    split
    · rename_i h
      rw [mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hW p.1 ⟨_,h⟩) (inv_nonneg.mpr hc.le)
    · positivity
  calc
    _ ≤ ∑ p, (r/c) * wedgeBasis V U W v p :=
      Finset.sum_le_sum fun p _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (he p) (wedgeBasis_nonneg W v p)
    _ ≤ (r/c)*c := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (wedgeBasis_row W v) (by positivity)
    _ = _ := div_mul_cancel₀ _ hc.ne'

lemma wedgeBasis_contract (W : D → Finset R) (h : D × U → ℂ) :
    ∑ v, ‖∑ p, (wedgeBasis V U W v p : ℂ) * h p‖ ^ 2 ≤ ∑ p, ‖h p‖ ^ 2 := by
  let E := wedgeBasis V U W
  let c := Real.sqrt (Fintype.card D)
  have hc : 0 < c := by unfold c; positivity
  have hn (v : V) (p : D × U) : 0 ≤ E v p := wedgeBasis_nonneg W v p
  have he (v : V) :
      ‖∑ p, (E v p : ℂ) * h p‖ ^ 2 ≤ c * ∑ p, E v p * ‖h p‖ ^ 2 := by
    have ht : ‖∑ p, (E v p : ℂ) * h p‖ ≤ ∑ p, E v p * ‖h p‖ := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn _ _)] using
        norm_sum_le (Finset.univ : Finset (D × U)) (fun p => (E v p : ℂ) * h p)
    refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
    apply le_trans (b := (∑ p, E v p) * ∑ p, E v p * ‖h p‖ ^ 2)
    · refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun p _ => hn v p) (fun p _ => mul_nonneg (hn v p) (sq_nonneg _)) ?_
      intro p _
      rw [mul_pow, sq (E v p), mul_assoc]
    · exact mul_le_mul_of_nonneg_right (wedgeBasis_row W v) (Finset.sum_nonneg
        fun p _ => mul_nonneg (hn v p) (sq_nonneg _))
  refine (Finset.sum_le_sum (fun v _ => he v)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  apply mul_le_of_le_one_left (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (wedgeBasis_col W p) hc.le).trans
    (mul_inv_cancel₀ hc.ne').le

def wedgeInput (U : Finset R) (π : R →+ Γ) (g : D → Γ → ℂ) (x : Γ) (p : D × U) :=
  (Real.sqrt (Fintype.card D) : ℂ) * g p.1 (x + π p.2.val)

omit [Fintype Γ] in
lemma wedgeBasis_apply (π : R →+ Γ) (W : D → Finset R)
    (hU : ∀ v ∈ V, ∀ d, ∀ w ∈ W d, v - w ∈ U)
    (g : D → Γ → ℂ) (x : Γ) (v : V) :
    ∑ p, (wedgeBasis V U W v p : ℂ) * wedgeInput U π g x p =
      ∑ d, 𝔼 w ∈ W d, g d (x + π v.val - π w) := by
  have hc : 0 < Real.sqrt (Fintype.card D) := by positivity
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.expect_eq_sum_div_card, Finset.sum_div]
  simp only [wedgeBasis, wedgeInput, apply_ite Complex.ofReal, Complex.ofReal_zero,
    ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => v.val - (p:R)) ?_ ?_ ?_ ?_
  · exact fun p hp => (Finset.mem_filter.mp hp).2
  · intro p _ q _ h
    exact Subtype.ext (sub_right_inj.mp h)
  · intro w hw
    refine ⟨⟨v.val-w,hU _ v.property d w hw⟩, ?_, sub_sub_cancel _ _⟩
    simpa using hw
  · intro p _
    rw [map_sub, sub_sub_eq_add_sub, add_right_comm x, add_sub_cancel_right]
    rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast]
    have hn : (Real.sqrt (Fintype.card D) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [mul_inv, mul_assoc, ← mul_assoc (Real.sqrt (Fintype.card D) : ℂ)⁻¹,
      inv_mul_cancel₀ hn, one_mul, div_eq_mul_inv, mul_comm]

omit [Nonempty D] in
lemma wedgeInput_energy (U : Finset R) (π : R →+ Γ) (g : D → Γ → ℂ) :
    (∑ x, ∑ p, ‖wedgeInput U π g x p‖ ^ 2) =
      (Fintype.card D : ℝ) * U.card * ∑ d, ∑ y, ‖g d y‖ ^ 2 := by
  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have he (p : U) :
      ∑ x, ‖wedgeInput U π g x (d,p)‖ ^ 2 =
        (Fintype.card D : ℝ) * ∑ y, ‖g d y‖ ^ 2 := by
    simp only [wedgeInput, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.addRight (π p.val)) fun y => ‖g d y‖ ^ 2
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

theorem wedge_row_bound {x : L → Fin 5 → Fin 5 → Fin k → R} (hx : WedgeInj x)
    (a : ℝ) (v : V) :
    ∑ p, (wedgeBasis V U (wedgeKeep x a) v p) ^ 2 ≤
      ((k:ℝ)^Fintype.card L)^(-a) := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  apply wedgeBasis_row_sq _ _ (by positivity)
  intro d hne
  unfold wedgeKeep at hne ⊢
  split
  · rename_i h
    rw [wedge_card hx, Nat.cast_pow, Real.rpow_neg (by positivity),
      ← Real.rpow_natCast_mul (by positivity), mul_comm ((Fintype.card L):ℝ),
      ← Real.rpow_natCast (k:ℝ) (wedgeHits d).card]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hk h)
  · rename_i h
    simp [h] at hne

theorem wedge_patch [Nonempty L] (π : R →+ Γ)
    {x : L → Fin 5 → Fin 5 → Fin k → R} (hx : WedgeInj x)
    (A : AddChar Γ ℂ → L → SixArray)
    (hA : ∀ ξ l i j, i ≠ j → ‖A ξ l i j‖ = ‖𝔼 a, ξ (π (x l i j a))‖)
    (hgram : ∀ ξ l, cost6 (A ξ l) ≤ 1)
    {γ t : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hU : ∀ v ∈ V, ∀ d, ∀ w ∈ wedgeWords x d, v - w ∈ U)
    (f : Γ → ℂ) (hf : ∀ ξ, fiberFourier f ξ ≠ 0 →
      t ≤ cost6 (fun i j => 𝔼 l, A ξ l i j)) :
    ∃ H : Γ → WedgeMode L × U → ℂ,
      (∀ y, ∀ v : V, f (y + π v.val) =
        ∑ p, (wedgeBasis V U (wedgeKeep x (t-5*γ)) v p : ℂ) * H y p) ∧
      (∑ y, ∑ p, ‖H y p‖ ^ 2) ≤
        (36/γ^2)^Fintype.card L * U.card * (∑ y, ‖f y‖ ^ 2) := by
  obtain ⟨g,hg,he⟩ := wedge_factor π hx A hA hgram hγ hγ' f hf
  have hu : ∀ v ∈ V, ∀ d, ∀ w ∈ wedgeKeep x (t-5*γ) d, v - w ∈ U := by
    intro v hv d w hw
    apply hU v hv d w
    unfold wedgeKeep at hw
    split at hw
    · exact hw
    · simp at hw
  refine ⟨wedgeInput U π g, fun y v => ?_, ?_⟩
  · rw [wedgeBasis_apply π _ hu, hg]
  · rw [wedgeInput_energy, wedge_mode_card, Nat.cast_pow, Nat.cast_ofNat]
    apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm (Fintype.card L) 2]
    apply le_trans _ (le_of_eq (show ((36:ℝ) ^ Fintype.card L) * U.card * ((∑ y, ‖f y‖ ^ 2) / (γ ^ (2 * Fintype.card L))) = _ by ring))
    gcongr <;> norm_num

theorem wedge_actual [Nonempty L] {B : Type*} [CommRing B] (π : B →+ Γ)
    (z g : B) (a : Fin 5 → B) {u : L → Fin k → B} (hx : WedgeInj (wedgeLabel a u))
    {γ t : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    {V U : Finset B} (hU : ∀ v ∈ V, ∀ d, ∀ w ∈ wedgeWords (wedgeLabel a u) d, v - w ∈ U)
    (f : Γ → ℂ) (hf : ∀ ξ, fiberFourier f ξ ≠ 0 →
      t ≤ cost6 (fun i j => 𝔼 l, wedgeLayer π z g a u ξ l i j)) :
    ∃ H : Γ → WedgeMode L × U → ℂ,
      (∀ y, ∀ v : V, f (y + π (z*g*v.val)) =
        ∑ p, (wedgeBasis V U (wedgeKeep (wedgeLabel a u) (t-5*γ)) v p : ℂ) * H y p) ∧
      (∑ y, ∑ p, ‖H y p‖ ^ 2) ≤
        (36/γ^2)^Fintype.card L * U.card * (∑ y, ‖f y‖ ^ 2) :=
  wedge_patch (wedgeAxis π z g) hx (wedgeLayer π z g a u)
    (fun ξ l i j _ => wedge_layer_norm π z g a u ξ l i j)
    (wedge_layer_gram π z g a u) hγ hγ' hU f hf

end Patch

end
end Fifteen
end

-- WedgeWalk
section
open scoped BigOperators Classical
open Finset
namespace Fifteen
noncomputable section

/-- A symmetric nonnegative matrix, with bounded entries and substochastic rows. -/
structure WalkKernel (V : Type*) [Fintype V] where
  K : V → V → ℝ
  r : ℝ
  pos : 0 < r
  small : r ≤ 1
  nn : ∀ x y, 0 ≤ K x y
  cap : ∀ x y, K x y ≤ r
  sym : ∀ x y, K x y = K y x
  row : ∀ x, ∑ y, K x y ≤ 1

variable {V A E Q : Type*} [Fintype V]

namespace WalkKernel
variable (K : WalkKernel V)

def ratio (x y : V) := K.K x y / K.r
lemma ratio_nn (x y : V) : 0 ≤ K.ratio x y := div_nonneg (K.nn _ _) K.pos.le
lemma ratio_le (x y : V) : K.ratio x y ≤ 1 := (div_le_one K.pos).mpr (K.cap _ _)
lemma ratio_row (x : V) : ∑ y, K.ratio x y ≤ K.r⁻¹ := by
  rw [← one_div]
  simp only [ratio, ← sum_div]
  exact div_le_div_of_nonneg_right (K.row x) K.pos.le
lemma ratio_sym (x y : V) : K.ratio x y = K.ratio y x := by rw [ratio, ratio, K.sym]

end WalkKernel

namespace WedgeWalk
variable [Fintype E] [Fintype A] [DecidableEq A]

omit [Fintype A] [Fintype V] in
private lemma flip_flip (u : A) :
    Function.Involutive (fun p : (A → V) × V => (Function.update p.1 u p.2, p.1 u)) := by
  rintro ⟨f,v⟩
  simp

lemma sum_update (u : A) (G : (A → V) → ℝ) :
    (Fintype.card V:ℝ) * ∑ f, G f = ∑ f, ∑ v, G (Function.update f u v) := by
  let e := (flip_flip (V := V) u).toPerm
  have he := Equiv.sum_comp e (fun p : (A → V) × V => G p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  symm
  exact he.trans (by simp [← mul_sum])

variable (p q : E → A) (K : E → WalkKernel V)

def edges (S : Finset A) := univ.filter fun e => p e ∈ S ∧ q e ∈ S

def value (S : Finset A) (f : A → V) : ℝ :=
  ∏ e ∈ edges p q S, (K e).ratio (f (p e)) (f (q e))

omit [Fintype A] in
lemma value_nn (S : Finset A) (f : A → V) : 0 ≤ value p q K S f :=
  prod_nonneg fun e _ => (K e).ratio_nn _ _

omit [Fintype A] in
lemma value_le (S : Finset A) (f : A → V) : value p q K S f ≤ 1 :=
  prod_le_one₀ (fun e _ => (K e).ratio_nn _ _) fun e _ => (K e).ratio_le _ _

omit [Fintype A] in
lemma value_update (S : Finset A) {u : A} (hu : u ∉ S) (f : A → V) (v : V) :
    value p q K S (Function.update f u v) = value p q K S f := by
  refine prod_congr rfl fun e he => ?_
  obtain ⟨hp,hq⟩ := (mem_filter.mp he).2
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hp hu),
    Function.update_of_ne (ne_of_mem_of_not_mem hq hu)]

def Across (e : E) (x u : A) :=
  (p e = x ∧ q e = u) ∨ (p e = u ∧ q e = x)

omit [Fintype A] in
lemma value_step {S : Finset A} {u : A} (hu : u ∉ S) {x : A} (hx : x ∈ S)
    {e : E} (he : Across p q e x u) (f : A → V) (v : V) :
    value p q K (insert u S) (Function.update f u v) ≤
      (K e).ratio (f x) v * value p q K S f := by
  have h₁ : e ∉ edges p q S := by
    rcases he with ⟨he₁,he₂⟩|⟨he₁,he₂⟩ <;> simp [edges, he₁,he₂,hu]
  have h₂ : insert e (edges p q S) ⊆ edges p q (insert u S) := by
    refine insert_subset ?_ ?_
    · rcases he with ⟨he₁,he₂⟩|⟨he₁,he₂⟩ <;> simp [edges,he₁,he₂,hx]
    intro i hi
    obtain ⟨hp,hq⟩ := (mem_filter.mp hi).2
    simp [edges,hp,hq]
  let F (a : A) := Function.update f u v a
  have h₃ := prod_le_prod_of_subset_of_le_one₀
    (f := fun i => (K i).ratio (F (p i)) (F (q i))) h₂
    (fun i _ => (K i).ratio_nn _ _) (fun i _ _ => (K i).ratio_le _ _)
  refine h₃.trans_eq ?_
  rw [prod_insert h₁, ← value_update p q K S hu f v]
  congr 1
  have hxu := ne_of_mem_of_not_mem hx hu
  rcases he with ⟨he₁,he₂⟩|⟨he₁,he₂⟩
  · simp [F,he₁,he₂,hxu]
  · simp [F,he₁,he₂,hxu, (K e).ratio_sym v (f x)]

def mass (S : Finset A) : ℝ :=
  (Fintype.card V:ℝ)^S.card * ∑ f, value p q K S f

lemma mass_step {S : Finset A} {u : A} (hu : u ∉ S) {x : A} (hx : x ∈ S)
    {e : E} (he : Across p q e x u) :
    mass p q K (insert u S) ≤ (K e).r⁻¹ * mass p q K S := by
  rw [mass, mass, card_insert_of_notMem hu, pow_succ, mul_assoc, sum_update u,
    mul_left_comm (K e).r⁻¹, mul_sum _ _ (K e).r⁻¹]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun f _ => ?_) (by positivity)
  refine (sum_le_sum fun v _ => value_step p q K hu hx he f v).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right ((K e).ratio_row _) (value_nn p q K S f)

def Grows (q₀ : A → Q) (a : ℝ) : Prop :=
  ∀ S : Finset A, S.Nonempty → S ≠ univ → ∃ x ∈ S, ∃ u, u ∉ S ∧
    ∃ e, Across p q e x u ∧ (a ≤ (K e).r ∨ q₀ u ∉ S.image q₀)

lemma mass_bound [Nonempty A] {b a : ℝ} (hb : 0 < b) (hab : b ≤ a)
    (hmin : ∀ e, b ≤ (K e).r)
    (q₀ : A → Q) (hg : Grows p q K q₀ a) :
    mass p q K univ ≤ (Fintype.card V:ℝ) * (Fintype.card (A → V):ℝ) * b *
      (a⁻¹ ^ Fintype.card A) * (a/b)^((univ.image q₀).card) := by
  have ha : 0 < a := hb.trans_le hab
  have hr : 1 ≤ a/b := (one_le_div hb).mpr hab
  let c := (Fintype.card V:ℝ) * (Fintype.card (A → V):ℝ) * b
  have hc : 0 ≤ c := by unfold c; positivity
  let Good (S : Finset A) := S.Nonempty ∧
    mass p q K S ≤ c * (a⁻¹ ^ S.card) * (a/b)^(S.image q₀).card
  have hs : (univ.filter Good).Nonempty := by
    let u := Classical.arbitrary A
    refine ⟨{u}, mem_filter.mpr ⟨mem_univ _, singleton_nonempty _, ?_⟩⟩
    rw [mass, image_singleton, card_singleton, card_singleton, pow_one, pow_one, pow_one]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun f _ => value_le p q K {u} f))
      (Nat.cast_nonneg _)).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    unfold c
    field_simp
  obtain ⟨S,hS,hmax⟩ := exists_max_image _ card hs
  obtain ⟨hs₀,hS'⟩ := (mem_filter.mp hS).2
  by_cases ht : S = univ
  · subst S
    rw [card_univ] at hS'
    exact hS'
  obtain ⟨x,hx,u,hu,e,he,hc'⟩ := hg S hs₀ ht
  have hnext : Good (insert u S) := by
    refine ⟨insert_nonempty .., (mass_step p q K hu hx he).trans ?_⟩
    refine (mul_le_mul_of_nonneg_left hS' (inv_nonneg.mpr (K e).pos.le)).trans ?_
    rw [card_insert_of_notMem hu, pow_succ, image_insert]
    rcases hc' with h|h
    · have hi := inv_anti₀ ha h
      have hj := pow_le_pow_right₀ hr
        (card_le_card (subset_insert (q₀ u) (S.image q₀)))
      calc
        _ ≤ a⁻¹ * (c * (a⁻¹ ^ S.card) * (a/b)^(insert (q₀ u) (S.image q₀)).card) :=
          mul_le_mul hi (mul_le_mul_of_nonneg_left hj (by positivity))
            (by positivity) (by positivity)
        _ = _ := by ring
    · rw [card_insert_of_notMem h, pow_succ]
      exact (mul_le_mul_of_nonneg_right (inv_anti₀ hb (hmin e))
        (by positivity)).trans_eq (by field_simp)
  have hbad := hmax _ (mem_filter.mpr ⟨mem_univ _,hnext⟩)
  rw [card_insert_of_notMem hu] at hbad
  omega

theorem weighted_bound [Nonempty A] [Nonempty V] {b a : ℝ} (hb : 0 < b)
    (hab : b ≤ a) (ha : a ≤ 1) (hmin : ∀ e, b ≤ (K e).r)
    (q₀ : A → Q) (hg : Grows p q K q₀ a) {r s : ℕ}
    (hr : Fintype.card A ≤ r) (hs : (univ.image q₀).card ≤ s) :
    ∑ f : A → V, ∏ e, (K e).K (f (p e)) (f (q e)) ≤
      Fintype.card V * b * (a⁻¹ ^ r) * (a/b)^s * ∏ e, (K e).r := by
  have ha' := hb.trans_le hab
  have hn : (0:ℝ) < Fintype.card (A → V) := by positivity
  have hc : (Fintype.card V:ℝ)^Fintype.card A = (Fintype.card (A → V):ℝ) := by
    rw [Fintype.card_fun,Nat.cast_pow]
  have h := mass_bound p q K hb hab hmin q₀ hg
  rw [mass, card_univ, hc] at h
  have h' : ∑ f, value p q K univ f ≤ Fintype.card V * b *
      (a⁻¹ ^ r) * (a/b)^s := by
    apply le_of_mul_le_mul_left _ hn
    refine h.trans ?_
    rw [mul_comm (Fintype.card V:ℝ) (Fintype.card (A → V):ℝ),
      mul_assoc (Fintype.card (A → V):ℝ) _ b,
      mul_assoc (Fintype.card (A → V):ℝ), mul_assoc (Fintype.card (A → V):ℝ)]
    have hu : 1 ≤ a⁻¹ := (one_le_inv₀ ha').mpr ha
    have hv : 1 ≤ a/b := (one_le_div hb).mpr hab
    gcongr
  have hprod : 0 ≤ ∏ e, (K e).r := prod_nonneg fun e _ => (K e).pos.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h' hprod)
  rw [sum_mul]
  refine le_of_eq (sum_congr rfl fun f _ => ?_)
  have hu : edges p q univ = univ := by simp [edges]
  rw [value, hu, ← prod_mul_distrib]
  exact prod_congr rfl fun e _ => (div_mul_cancel₀ _ (K e).pos.ne').symm

def Connected : Prop :=
  ∀ S : Finset A, S.Nonempty → S ≠ univ →
    ∃ x ∈ S, ∃ u, u ∉ S ∧ ∃ e, Across p q e x u

/-- Two vertices receive the same key exactly when no cut stable on the
first color separates them. Parallel edges remain individually indexed. -/
def key (I : Finset E) (x : A) : Set (Finset A) :=
  {S | (∀ e ∈ I, p e ∈ S ↔ q e ∈ S) ∧ x ∈ S}

omit [Fintype A] [Fintype E] [DecidableEq A] in
lemma key_eq (I : Finset E) {e : E} (he : e ∈ I) :
    key p q I (p e) = key p q I (q e) := by
  ext S
  exact ⟨fun h => ⟨h.1,(h.1 e he).mp h.2⟩, fun h => ⟨h.1,(h.1 e he).mpr h.2⟩⟩

omit [DecidableEq A] in
lemma key_grows (I : Finset E) (hc : Connected p q) {a : ℝ}
    (hi : ∀ e ∈ I, a ≤ (K e).r) : Grows p q K (key p q I) a := by
  intro S hs hn
  by_cases ht : ∀ e ∈ I, p e ∈ S ↔ q e ∈ S
  · obtain ⟨x,hx,u,hu,e,he⟩ := hc S hs hn
    refine ⟨x,hx,u,hu,e,he,Or.inr ?_⟩
    intro hh
    obtain ⟨v,hv,heq⟩ := mem_image.mp hh
    have hu' : S ∈ key p q I u := heq ▸ (show S ∈ key p q I v from ⟨ht,hv⟩)
    exact hu hu'.2
  push Not at ht
  obtain ⟨e,he,hh⟩ := ht
  rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨p e,h₁,q e,h₂,e,Or.inl ⟨rfl,rfl⟩,Or.inl (hi e he)⟩
  · exact ⟨q e,h₂,p e,h₁,e,Or.inr ⟨rfl,rfl⟩,Or.inl (hi e he)⟩

abbrev Slot (n : ℕ) := Bool × Fin n

variable {n : ℕ}

def next (e : Slot n) : Slot n :=
  if e.1 then (false,finRotate n e.2) else (true,e.2)

def paired (l : Slot n → A) : Prop :=
  ∀ e, ∃ e', e ≠ e' ∧ l e = l e'

def linked (l : Slot n → A) : Prop :=
  ∀ i : Fin n, ∃ j : Fin n, i ≠ j ∧ ∃ b c : Bool, l (b,i) = l (c,j)

def red (n : ℕ) : Finset (Slot n) := univ.filter (fun e => e.1 = false)

omit [DecidableEq A] in
lemma slot_connected [NeZero n] {l : Slot n → A} (hl : Function.Surjective l) :
    Connected l (l ∘ next) := by
  intro S hs hn
  by_contra hh
  have ht (e : Slot n) : l e ∈ S ↔ l (next e) ∈ S := by
    constructor
    · intro h
      by_contra h'
      exact hh ⟨_,h,_,h',e,Or.inl ⟨rfl,rfl⟩⟩
    intro h
    by_contra h'
    exact hh ⟨_,h,_,h',e,Or.inr ⟨rfl,rfl⟩⟩
  have hu (i : Fin n) : l (false,i) ∈ S ↔ l (true,i) ∈ S := ht (false,i)
  have hv (i : Fin n) : l (true,i) ∈ S ↔ l (false,finRotate n i) ∈ S := ht (true,i)
  obtain ⟨x,hx⟩ := hs
  obtain ⟨⟨b,i⟩,rfl⟩ := hl x
  have h₀ : l (false,i) ∈ S := by
    cases b
    · exact hx
    · exact (hu i).mpr hx
  have h₁ (m : ℕ) : l (false,(finRotate n)^[m] i) ∈ S := by
    induction m with
    | zero => exact h₀
    | succ m ih =>
      rw [Function.iterate_succ', Function.comp_apply]
      exact (hv _).mp ((hu _).mp ih)
  apply hn
  apply eq_univ_of_forall
  intro a
  obtain ⟨⟨b,j⟩,rfl⟩ := hl a
  have h₂ : l (false,j) ∈ S := by
    have h := h₁ (j-i).val
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel] at h
    exact h
  cases b
  · exact h₂
  · exact (hu j).mp h₂

omit [Fintype A] in
lemma twice_image {l : E → A} (hl : ∀ e, ∃ e', e ≠ e' ∧ l e = l e') :
    2 * (univ.image l).card ≤ Fintype.card E := by
  have h (x : A) (hx : x ∈ univ.image l) :
      2 ≤ (univ.filter fun i => l i = x).card := by
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    obtain ⟨e',he,he'⟩ := hl e
    exact one_lt_card.mpr ⟨e,by simp,e',by simp [he'],he⟩
  have hu := sum_le_sum h
  rw [sum_const, smul_eq_mul, mul_comm, sum_card_fiberwise_eq_card_filter] at hu
  exact hu.trans (card_filter_le _ _)

omit [DecidableEq A] in
lemma key_card {l : Slot n → A} (hl : Function.Surjective l) (ht : linked l) :
    2 * (univ.image (key l (l ∘ next) (red n))).card ≤ n := by
  let c := key l (l ∘ next) (red n)
  let f (i : Fin n) := c (l (false,i))
  have he (i : Fin n) (b : Bool) : f i = c (l (b,i)) := by
    cases b
    · rfl
    · exact key_eq l (l ∘ next) (red n) (e := (false,i)) (by simp [red])
  have hsub : univ.image c ⊆ univ.image f := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨b,i⟩,rfl⟩ := hl y
    exact mem_image.mpr ⟨i,mem_univ _,he i b⟩
  refine (Nat.mul_le_mul_left 2 (card_le_card hsub)).trans ?_
  refine le_trans ?_ (Fintype.card_fin n).le
  apply twice_image
  intro i
  obtain ⟨j,hij,b,b',heq⟩ := ht i
  exact ⟨j,hij,(he i b).trans ((congrArg c heq).trans (he j b').symm)⟩

def color (I J : WalkKernel V) (e : Slot n) := if e.1 then J else I

def weight (I J : WalkKernel V) (l : Slot n → V) :=
  ∏ e, (color I J e).K (l e) (l (next e))

lemma weight_nn (I J : WalkKernel V) (l : Slot n → V) : 0 ≤ weight I J l :=
  prod_nonneg fun _ _ => WalkKernel.nn _ _ _

lemma weight_eq (I J : WalkKernel V) (l : Slot n → V) :
    weight I J l = ∏ i, (I.K (l (false,i)) (l (true,i)) *
      J.K (l (true,i)) (l (false,finRotate n i))) := by
  rw [weight, Fintype.prod_prod_type, Fintype.prod_bool, prod_mul_distrib, mul_comm]
  rfl

lemma color_prod (I J : WalkKernel V) :
    ∏ e : Slot n, (color I J e).r = I.r ^ n * J.r ^ n := by
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp [color, mul_comm]

lemma color_min {I J : WalkKernel V} (h : J.r ≤ I.r) (e : Slot n) :
    J.r ≤ (color I J e).r := by unfold color; split <;> simp [h]

lemma paired_card {l : Slot n → A} (hl : Function.Surjective l) (ht : paired l) :
    Fintype.card A ≤ n := by
  have h := twice_image ht
  have hu : univ.image l = univ := eq_univ_of_forall fun x => by
    obtain ⟨y,rfl⟩ := hl x
    exact mem_image_of_mem _ (mem_univ y)
  rw [hu,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  omega

variable [Nonempty V] [Nonempty A]

lemma direct [NeZero n] {l : Slot n → A} (hl : Function.Surjective l)
    (ht : paired l) {I J : WalkKernel V} (h : J.r ≤ I.r) :
    ∑ f : A → V, weight I J (f ∘ l) ≤ Fintype.card V * J.r * I.r ^ n := by
  have hc := slot_connected hl
  have hr := paired_card hl ht
  have hs : (univ.image (key l (l ∘ next) ∅)).card ≤ n :=
    card_image_le.trans (by simpa)
  have hg := key_grows l (l ∘ next) (color I J) ∅ hc
    (a := I.r) (by simp)
  refine (weighted_bound l (l ∘ next) (color I J) J.pos h I.small
    (color_min h) _ hg hr hs).trans_eq ?_
  rw [color_prod, div_pow, inv_pow]
  have ha := I.pos
  have hb := J.pos
  field_simp

lemma centered {s : ℕ} [NeZero s] {l : Slot (2*s) → A}
    (hl : Function.Surjective l) (ht : paired l) (hu : linked l)
    {I J : WalkKernel V} (h : J.r ≤ I.r) :
    ∑ f : A → V, weight I J (f ∘ l) ≤ Fintype.card V * J.r * (I.r * J.r) ^ s := by
  have hc := slot_connected hl
  have hr := paired_card hl ht
  have hs := key_card hl hu
  have hg := key_grows l (l ∘ next) (color I J) (red (2*s)) hc
    (a := I.r) (by intro e he; simp [color,(mem_filter.mp he).2])
  refine (weighted_bound l (l ∘ next) (color I J) J.pos h I.small
    (color_min h) _ hg hr (s := s) (Nat.le_of_mul_le_mul_left hs (by decide : 0 < 2))).trans_eq ?_
  rw [color_prod, div_pow, inv_pow, two_mul, pow_add, pow_add, mul_pow]
  have ha := I.pos
  have hb := J.pos
  field_simp

lemma whole [NeZero n] {I J : WalkKernel V} (h : J.r ≤ I.r) :
    ∑ f : Slot n → V, weight I J f ≤ Fintype.card V * J.r := by
  have hc := slot_connected (Function.surjective_id (α := Slot n))
  have hs : (univ.image (key id (id ∘ next) (red n))).card ≤ n := by
    have he (i : Fin n) : key id (id ∘ next) (red n) (false,i) =
        key id (id ∘ next) (red n) (true,i) :=
      key_eq id (id ∘ next) (red n) (e := (false,i)) (by simp [red])
    refine le_trans (b := (univ.image (fun i : Fin n =>
      key id (id ∘ next) (red n) (false,i))).card) (card_le_card ?_)
      (card_image_le.trans (by simp))
    intro u hu
    obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨i,mem_univ _,by cases b; rfl; exact he i⟩
  have hg := key_grows id (id ∘ next) (color I J) (red n) hc
    (a := I.r) (by intro e he; simp [color,(mem_filter.mp he).2])
  refine (weighted_bound id (id ∘ next) (color I J) J.pos h I.small
    (color_min h) _ hg (r := 2*n) (by simp [Slot]) hs).trans_eq ?_
  rw [color_prod, div_pow, inv_pow, two_mul, pow_add]
  have ha := I.pos
  have hb := J.pos
  field_simp

def regular (square : Bool) (l : Slot n → A) : Prop :=
  paired l ∧ (square = true → linked l)

def costFactor (n : ℕ) : ℝ := Fintype.card (Slot n → Slot n)

def rep [NeZero n] (f : Slot n → V) : Slot n → Slot n :=
  fun i => Function.invFun f (f i)

abbrev Colors (c : Slot n → Slot n) := ↥(univ.image c)

def labels (c : Slot n → Slot n) (e : Slot n) : Colors c :=
  ⟨c e,mem_image_of_mem _ (mem_univ _)⟩

lemma labels_surj (c : Slot n → Slot n) : Function.Surjective (labels c) := by
  rintro ⟨i,hi⟩
  obtain ⟨e,_,rfl⟩ := mem_image.mp hi
  exact ⟨e,rfl⟩

omit [Fintype V] [Nonempty V] in
lemma regular_labels [NeZero n] (f : Slot n → V) {b : Bool}
    (hf : regular b f) : regular b (labels (rep f)) := by
  have he (i j : Slot n) (h : f i = f j) :
      labels (rep f) i = labels (rep f) j :=
    Subtype.ext (congrArg (Function.invFun f) h)
  constructor
  · intro i
    obtain ⟨j,hij,h⟩ := hf.1 i
    exact ⟨j,hij,he _ _ h⟩
  · intro h i
    obtain ⟨j,hij,b,c,heq⟩ := hf.2 h i
    exact ⟨j,hij,b,c,he _ _ heq⟩

omit [Nonempty V] in
lemma pattern_sum [NeZero n] (I J : WalkKernel V) {b : Bool}
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ c : Slot n → Slot n, regular b (labels c) →
      ∑ g : Colors c → V, weight I J (g ∘ labels c) ≤ B) :
    ∑ f ∈ univ.filter (regular (n := n) b), weight I J f ≤ costFactor n * B := by
  let T := univ.filter (regular (n := n) (A := V) b)
  have hr : ∀ f ∈ T, rep f ∈ (univ : Finset (Slot n → Slot n)) :=
    fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hr]
  have he : costFactor n * B = ∑ _c : Slot n → Slot n, B := by
    rw [sum_const, card_univ, nsmul_eq_mul, costFactor]
  rw [he]
  refine sum_le_sum fun c _ => ?_
  let U := T.filter fun f => rep f = c
  change ∑ f ∈ U, weight I J f ≤ B
  by_cases hU : U.Nonempty
  · obtain ⟨f,hf⟩ := hU
    obtain ⟨hf',hc⟩ := mem_filter.mp hf
    have hh := regular_labels f (mem_filter.mp hf').2
    rw [hc] at hh
    let G (f : Slot n → V) (x : Colors c) := f x.val
    have hg (f : Slot n → V) (hf : f ∈ U) : G f ∘ labels c = f := by
      funext i
      change f (c i) = f i
      rw [← (mem_filter.mp hf).2]
      exact Function.apply_invFun_apply
    have hi : Set.InjOn G (↑U : Set (Slot n → V)) := by
      intro f hf g hg' heq
      exact (hg f hf).symm.trans ((congrArg (· ∘ labels c) heq).trans (hg g hg'))
    refine le_trans ?_ (hbound c hh)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (U.image G))
      (fun _ _ _ => weight_nn _ _ _))
    rw [sum_image hi]
    exact le_of_eq (sum_congr rfl (fun f hf => by rw [hg f hf]))
  · rw [not_nonempty_iff_eq_empty.mp hU, sum_empty]
    exact hB

theorem paired_sum [NeZero n] {I J : WalkKernel V} (h : J.r ≤ I.r) :
    ∑ f ∈ univ.filter (regular (n := n) false), weight I J f ≤
      costFactor n * (Fintype.card V * J.r * I.r ^ n) := by
  have hi := I.pos
  have hj := J.pos
  refine pattern_sum I J (by positivity) fun c hc => ?_
  letI : Nonempty (Colors c) := ⟨labels c (Classical.arbitrary _)⟩
  exact direct (labels_surj c) hc.1 h

theorem linked_sum {s : ℕ} [NeZero s] {I J : WalkKernel V} (h : J.r ≤ I.r) :
    ∑ f ∈ univ.filter (regular (n := 2*s) true), weight I J f ≤
      costFactor (2*s) * (Fintype.card V * J.r * (I.r * J.r) ^ s) := by
  have hi := I.pos
  have hj := J.pos
  refine pattern_sum I J (by positivity) fun c hc => ?_
  letI : Nonempty (Colors c) := ⟨labels c (Classical.arbitrary _)⟩
  exact centered (labels_surj c) hc.1 (hc.2 rfl) h

theorem score [NeZero n] {I J : WalkKernel V} (h : J.r ≤ I.r)
    {C ε B : ℝ} (hC : 0 ≤ C) (he : 0 ≤ ε)
    (M : (Slot n → V) → ℝ) {b : Bool}
    (hm : ∀ f, regular b f → M f ≤ C)
    (he' : ∀ f, ¬regular b f → M f ≤ ε)
    (hs : ∑ f ∈ univ.filter (regular (n := n) b), weight I J f ≤ costFactor n * B) :
    ∑ f, weight I J f * M f ≤ C * (costFactor n * B) + ε * (Fintype.card V * J.r) := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hs hC)
    (mul_le_mul_of_nonneg_left (whole (n := n) h) he))
  rw [mul_sum, mul_sum, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun f _ => ?_
  by_cases hf : regular b f
  · rw [ite_eq_left hf, mul_comm (weight I J f)]
    exact (mul_le_mul_of_nonneg_right (hm f hf) (weight_nn _ _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg he (weight_nn _ _ _)))
  · rw [ite_eq_right hf, zero_add, mul_comm (weight I J f)]
    exact mul_le_mul_of_nonneg_right (he' f hf) (weight_nn _ _ _)

def model (b : Bool) (X Y : V → ℝ) (f : Slot n → V) :=
  ∏ i : Fin n, (X (f (false,i)) * X (f (true,i)) -
    if b = true ∧ f (false,i) = f (true,i) then Y (f (false,i)) else 0)

omit [Nonempty V] [Fintype V] in
lemma model_apply (X Y : V → ℝ) (f : Slot n → V) :
    model false X Y f = ∏ i : Fin n, (X (f (false,i)) * X (f (true,i))) := by
  simp [model]

theorem score_direct [NeZero n] {I J : WalkKernel V} (h : J.r ≤ I.r)
    {C ε : ℝ} (hC : 0 ≤ C) (he : 0 ≤ ε)
    (M : (Slot n → V) → ℝ) (hm : ∀ f, regular false f → M f ≤ C)
    (he' : ∀ f, ¬regular false f → M f ≤ ε) :
    ∑ f, weight I J f * M f ≤
      C * (costFactor n * (Fintype.card V * J.r * I.r ^ n)) + ε * (Fintype.card V * J.r) :=
  score h hC he M hm he' (paired_sum h)

theorem score_square {s : ℕ} [NeZero s] {I J : WalkKernel V} (h : J.r ≤ I.r)
    {C ε : ℝ} (hC : 0 ≤ C) (he : 0 ≤ ε)
    (M : (Slot (2*s) → V) → ℝ) (hm : ∀ f, regular true f → M f ≤ C)
    (he' : ∀ f, ¬regular true f → M f ≤ ε) :
    ∑ f, weight I J f * M f ≤
      C * (costFactor (2*s) * (Fintype.card V * J.r * (I.r * J.r) ^ s)) +
      ε * (Fintype.card V * J.r) :=
  score h hC he M hm he' (linked_sum h)

end WedgeWalk
end
end Fifteen
end

-- WedgeTrace
section
open scoped Matrix.Norms.L2Operator ComplexOrder Classical BigOperators
open Matrix Finset
namespace Fifteen
noncomputable section
namespace WedgeWalk

variable {V U T : Type*} [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]

theorem hermitian_trace_bound [Nonempty V] {A : Matrix V V ℂ}
    (h : A.IsHermitian) (s : ℕ) (hp : ∀ i, 0 ≤ h.eigenvalues i ^ s) :
    ‖A‖ ^ s ≤ (Matrix.trace (A^s)).re := by
  let u : V → ℂ := fun i => h.eigenvalues i
  have he : ‖A‖ = ‖u‖ := by
    conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    rfl
  have ht : (Matrix.trace (A^s)).re = ∑ i, h.eigenvalues i ^ s := by
    conv_lhs =>
      rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
        Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
    simp
    exact sum_congr rfl fun i _ => by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun i => ‖u i‖) univ_nonempty
  have hm : ‖u‖ ≤ ‖u i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun j => hi j (mem_univ _)
  rw [he,ht]
  refine (pow_le_pow_left₀ (norm_nonneg _) hm s).trans ?_
  rw [show ‖u i‖ = |h.eigenvalues i| by simp [u], ← abs_pow, abs_of_nonneg (hp i)]
  exact single_le_sum (fun j _ => hp j) (mem_univ i)

omit [DecidableEq U] in
theorem trace_gram [Nonempty V] (A : Matrix U V ℂ) (s : ℕ) :
    ‖A‖ ^ (2*s) ≤ (Matrix.trace ((Aᴴ * A)^s)).re := by
  have h := posSemidef_conjTranspose_mul_self A
  rw [pow_mul, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self]
  exact hermitian_trace_bound h.1 s (fun i => pow_nonneg (h.eigenvalues_nonneg i) _)

theorem trace_even [Nonempty V] {A : Matrix V V ℂ} (h : A.IsHermitian) (s : ℕ) :
    ‖A‖ ^ (2*s) ≤ (Matrix.trace (A^(2*s))).re := by
  apply hermitian_trace_bound h
  intro i
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem path_pow (A : Matrix V V ℂ) (n : ℕ) (x y : V) :
    (A^(n+1)) x y = ∑ z : Fin n → V,
      ∏ i : Fin (n+1), A (@Fin.cons n (fun _ => V) x z i) (@Fin.snoc n (fun _ => V) z y i) := by
  induction n generalizing x with
  | zero => simp [Fin.snoc_zero]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => V)),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [ih, Finset.mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [Fin.consEquiv_apply]
    dsimp only
    rw [← Fin.cons_snoc_eq_snoc_cons]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

theorem trace_cycle (A : Matrix V V ℂ) (n : ℕ) [NeZero n] :
    Matrix.trace (A^n) = ∑ z : Fin n → V, ∏ i, A (z i) (z (finRotate n i)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [Matrix.trace, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => V)),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply,path_pow]
  simp only [Fin.consEquiv_apply,Fin.snoc_eq_cons_rotate]

def slotEquiv (n : ℕ) (V : Type*) : (Fin n → V) × (Fin n → V) ≃ (Slot n → V) where
  toFun p e := if e.1 then p.2 e.2 else p.1 e.2
  invFun f := (fun i => f (false,i),fun i => f (true,i))
  left_inv _ := rfl
  right_inv f := by funext e; rcases e with ⟨b,i⟩; cases b <;> rfl

theorem trace_alternating (A B : Matrix V V ℂ) (n : ℕ) [NeZero n] :
    Matrix.trace ((A*B)^n) = ∑ f : Slot n → V, ∏ i,
      (A (f (false,i)) (f (true,i)) * B (f (true,i)) (f (false,finRotate n i))) := by
  rw [trace_cycle (A*B) n, ← Equiv.sum_comp (slotEquiv n V), Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [Matrix.mul_apply, Fintype.prod_sum]
  rfl

def core (I : WalkKernel V) (b : Bool) (X Y : V → ℝ) : Matrix V V ℂ :=
  Matrix.of fun x y => ((I.K x y * (X x * X y - if b = true ∧ x = y then Y x else 0) : ℝ) : ℂ)

def km (I : WalkKernel V) : Matrix V V ℂ :=
  Matrix.of fun x y => (I.K x y : ℂ)

lemma core_hermitian (I : WalkKernel V) (b : Bool) (X Y : V → ℝ) :
    (core I b X Y).IsHermitian := by
  ext x y
  by_cases he : x = y
  · subst y
    simp [core]
  simp [core,he,Ne.symm he,I.sym y x,mul_comm]

theorem trace_walk (I J : WalkKernel V) (b : Bool) (X Y : V → ℝ) (n : ℕ) [NeZero n] :
    (Matrix.trace ((core I b X Y * km J)^n)).re =
      ∑ f : Slot n → V, weight I J f * model b X Y f := by
  rw [trace_alternating, Complex.re_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [weight_eq, model, ← prod_mul_distrib]
  conv_rhs => rw [← Complex.ofReal_re (∏ i : Fin n, _), Complex.ofReal_prod]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  simp only [core,km,of_apply,Complex.ofReal_mul]
  ac_rfl

def diagX (X : V → ℝ) : Matrix V V ℂ := diagonal fun i => (X i : ℂ)

def patchOp (E : Matrix V U ℂ) (F : Matrix V T ℂ) (X : V → ℝ) :=
  Eᴴ * diagX X * F

def correction (I : WalkKernel V) (F : Matrix V T ℂ) (Y : V → ℝ) :=
  Fᴴ * diagX (fun v => I.K v v * Y v) * F

def patchCenter (I : WalkKernel V) (F : Matrix V T ℂ) (X Y : V → ℝ) :=
  Fᴴ * core I true X Y * F

omit [Fintype V] in
lemma diagX_star (X : V → ℝ) : (diagX X)ᴴ = diagX X := by
  ext i j
  by_cases h : i = j
  · subst j; simp [diagX]
  simp [diagX,h,Ne.symm h]

lemma core_false (I : WalkKernel V) (X Y : V → ℝ) :
    core I false X Y = diagX X * km I * diagX X := by
  ext i j
  rw [diagX, Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp [core,km]
  ring

lemma core_true (I : WalkKernel V) (X Y : V → ℝ) :
    core I true X Y = core I false X Y - diagX (fun v => I.K v v * Y v) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [core,diagX]
    ring
  simp [core,diagX,h]

omit [DecidableEq U] [DecidableEq T] [Fintype T] in
lemma patchOp_sq {I : WalkKernel V} {E : Matrix V U ℂ}
    (hE : E * Eᴴ = km I) (F : Matrix V T ℂ) (X Y : V → ℝ) :
    (patchOp E F X)ᴴ * patchOp E F X = Fᴴ * core I false X Y * F := by
  rw [core_false, ← hE, patchOp]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    diagX_star, Matrix.mul_assoc]

omit [DecidableEq U] [DecidableEq T] [Fintype T] in
lemma patchCenter_eq {I : WalkKernel V} {E : Matrix V U ℂ}
    (hE : E * Eᴴ = km I) (F : Matrix V T ℂ) (X Y : V → ℝ) :
    patchCenter I F X Y =
      (patchOp E F X)ᴴ * patchOp E F X - correction I F Y := by
  rw [patchCenter,core_true,Matrix.mul_sub,Matrix.sub_mul,patchOp_sq hE F X Y]
  rfl

lemma trace_on_patch {J : WalkKernel V} {F : Matrix V T ℂ}
    (hF : F * Fᴴ = km J) (I : WalkKernel V)
    (b : Bool) (X Y : V → ℝ) (s : ℕ) [NeZero s] :
    (Matrix.trace ((Fᴴ * core I b X Y * F)^s)).re =
      ∑ f : Slot s → V, weight I J f * model b X Y f := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_pow_comm_of_ne_zero _ _ (NeZero.ne s),
    Matrix.mul_assoc, hF, trace_walk]

omit [DecidableEq U] in
theorem direct_norm [Nonempty T] {I J : WalkKernel V} {E : Matrix V U ℂ}
    {F : Matrix V T ℂ} (hE : E * Eᴴ = km I) (hF : F * Fᴴ = km J)
    (X Y : V → ℝ) (s : ℕ) [NeZero s] :
    ‖patchOp E F X‖ ^ (2*s) ≤
      ∑ f : Slot s → V, weight I J f * model false X Y f := by
  exact (trace_gram (patchOp E F X) s).trans_eq (by
    rw [patchOp_sq hE F X Y,trace_on_patch hF])

theorem square_norm [Nonempty T] {J : WalkKernel V}
    {F : Matrix V T ℂ} (hF : F * Fᴴ = km J) (I : WalkKernel V)
    (X Y : V → ℝ) (s : ℕ) [NeZero s] :
    ‖patchCenter I F X Y‖ ^ (2*s) ≤
      ∑ f : Slot (2*s) → V, weight I J f * model true X Y f := by
  exact (trace_even (isHermitian_conjTranspose_mul_mul F (core_hermitian I true X Y)) s).trans_eq
    (trace_on_patch hF I true X Y (2*s))

lemma correction_bound (I : WalkKernel V) {F : Matrix V T ℂ} (hF : ‖F‖ ≤ 1)
    (Y : V → ℝ) {B : ℝ} (hb : 0 ≤ B) (hY : ∀ v, |Y v| ≤ B) :
    ‖correction I F Y‖ ≤ I.r * B := by
  have hi := I.pos
  have hdiag : ‖diagX (fun v => I.K v v * Y v)‖ ≤ I.r*B := by
    rw [diagX,l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs,abs_mul,abs_of_nonneg (I.nn i i)]
    exact mul_le_mul (I.cap i i) (hY i) (abs_nonneg _) hi.le
  unfold correction
  refine (l2_opNorm_mul _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) hF).trans ?_
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_left (norm_nonneg _) hF).trans hdiag

omit [DecidableEq U] in
theorem center_ineq {I : WalkKernel V} {E : Matrix V U ℂ}
    {F : Matrix V T ℂ} (hE : E * Eᴴ = km I) (hF : ‖F‖ ≤ 1)
    (X Y : V → ℝ) {B : ℝ} (hb : 0 ≤ B) (hY : ∀ v, |Y v| ≤ B) :
    ‖patchOp E F X‖ ^ 2 - I.r * B ≤ ‖patchCenter I F X Y‖ := by
  have h := correction_bound I hF Y hb hY
  have hu := norm_sub_le_norm_sub_add_norm_sub
    ((patchOp E F X)ᴴ * patchOp E F X) (correction I F Y) 0
  rw [sub_zero, sub_zero, ← patchCenter_eq hE, Matrix.l2_opNorm_conjTranspose_mul_self] at hu
  rw [sq]
  linarith

variable {Ω : Type*} {s : ℕ} [NeZero s]

def models (b : Bool) (S : Finset Ω) (β : Ω → ℝ) (X Y : Ω → V → ℝ)
    {n : ℕ} (f : Slot n → V) : ℝ := ∑ x ∈ S, β x * model b (X x) (Y x) f

omit [DecidableEq V] in
lemma model_transfer {n : ℕ} (b : Bool) (I J : WalkKernel V) (S : Finset Ω)
    (β : Ω → ℝ) (X Y : Ω → V → ℝ) (A : Ω → ℝ)
    (hb : ∀ x ∈ S, 0 ≤ β x)
    (hA : ∀ x ∈ S, A x ≤
      ∑ f : Slot n → V, weight I J f * model b (X x) (Y x) f) :
    ∑ x ∈ S, β x * A x ≤ ∑ f : Slot n → V, weight I J f * models b S β X Y f := by
  refine (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hA x hx) (hb x hx)).trans_eq ?_
  simp only [models,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun f _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

omit [NeZero s] in
lemma tail_markov (S : Finset Ω) (β : Ω → ℝ)
    (hb : ∀ x ∈ S, 0 ≤ β x) (A : Ω → ℝ)
    (p : Ω → Prop) [DecidablePred p] {δ : ℝ} (hd : 0 ≤ δ)
    (hA : ∀ x ∈ S, p x → δ ≤ A x) :
    (∑ x ∈ S.filter p, β x) * δ^(2*s) ≤ ∑ x ∈ S, β x * A x ^ (2*s) := by
  rw [sum_mul]
  refine (sum_le_sum (s := S.filter p) (g := fun x => β x * A x ^ (2*s))
    (fun x hx => ?_)).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  · obtain ⟨hx,hp⟩ := mem_filter.mp hx
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd (hA x hx hp) _) (hb x hx)
  · intro x hx _
    rw [pow_mul]
    exact mul_nonneg (hb x hx) (pow_nonneg (sq_nonneg _) _)

variable [Nonempty V] [Nonempty T] {I J : WalkKernel V} {E : Matrix V U ℂ}
  {F : Matrix V T ℂ} {C ε δ B : ℝ}

omit [DecidableEq U] in
theorem direct_tail (h : J.r ≤ I.r)
    (hE : E * Eᴴ = km I) (hF : F * Fᴴ = km J)
    (S : Finset Ω) (β : Ω → ℝ) (X Y : Ω → V → ℝ)
    (hb : ∀ x ∈ S, 0 ≤ β x)
    (hC : 0 ≤ C) (he : 0 ≤ ε)
    (hm : ∀ f : Slot s → V, regular false f → models false S β X Y f ≤ C)
    (he' : ∀ f : Slot s → V, ¬regular false f → models false S β X Y f ≤ ε)
    (hd : 0 ≤ δ) :
    (∑ x ∈ S.filter (fun x => δ ≤ ‖patchOp E F (X x)‖), β x) * δ^(2*s) ≤
      C * (costFactor s * (Fintype.card V * J.r * I.r ^ s)) + ε * (Fintype.card V * J.r) := by
  refine (tail_markov S β hb (fun x => ‖patchOp E F (X x)‖) _ hd
    (fun _ _ hp => hp)).trans ?_
  exact (model_transfer false I J S β X Y _ hb (fun x _ =>
    direct_norm hE hF (X x) (Y x) s)).trans (score_direct h hC he _ hm he')

omit [DecidableEq U] in
theorem square_tail (h : J.r ≤ I.r)
    (hE : E * Eᴴ = km I) (hF : F * Fᴴ = km J) (hf : ‖F‖ ≤ 1)
    (S : Finset Ω) (β : Ω → ℝ) (X Y : Ω → V → ℝ)
    (hb : ∀ x ∈ S, 0 ≤ β x)
    (hC : 0 ≤ C) (he : 0 ≤ ε) (hB : 0 ≤ B) (hY : ∀ x ∈ S, ∀ v, |Y x v| ≤ B)
    (hm : ∀ f : Slot (2*s) → V, regular true f → models true S β X Y f ≤ C)
    (he' : ∀ f : Slot (2*s) → V, ¬regular true f → models true S β X Y f ≤ ε)
    (hd : 0 ≤ δ) (hd' : I.r * B ≤ δ^2) :
    (∑ x ∈ S.filter (fun x => δ ≤ ‖patchOp E F (X x)‖), β x) *
      (δ^2 - I.r * B)^(2*s) ≤
      C * (costFactor (2*s) * (Fintype.card V * J.r * (I.r * J.r) ^ s)) +
      ε * (Fintype.card V * J.r) := by
  refine (tail_markov S β hb (fun x => ‖patchCenter I F (X x) (Y x)‖)
    _ (sub_nonneg.mpr hd') ?_).trans ?_
  · intro x hx hp
    exact (sub_le_sub (pow_le_pow_left₀ hd hp 2) (le_refl _)).trans
      (center_ineq hE hf (X x) (Y x) hB (hY x hx))
  · exact (model_transfer true I J S β X Y _ hb (fun x _ =>
      square_norm hF I (X x) (Y x) s)).trans (score_square h hC he _ hm he')

end WedgeWalk
end
end Fifteen
end
