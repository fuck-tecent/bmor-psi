import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110
import Conjectures.Goldbach.KcOmegaSatheTarget.HypH

/-!
# Bridge for Proposition 11.10: the sets `A_J` of a chain (KOA)

The combinatorial part (`A_J` equals `chainA` of the enumerated chain) is KOP's;
the admissibility (`AdmA`) uses the short Mertens sum of KcTargetLem105MertensShort.
-/

namespace KcSatheTarget

namespace Bridge

noncomputable section

open Finset Filter
open scoped BigOperators Classical

/-! ## marks -/

/-- the defining property of the marks of the `i`-th interval -/
def IsMark (lam0 : ℝ) (N i p : ℕ) : Prop :=
  Nat.Prime p ∧ Real.exp (2 ^ (i - 1) * lam0) < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (2 ^ i * lam0) ∧ ¬ p ∣ N

lemma mem_markP (lam0 : ℝ) (N i p : ℕ) : p ∈ markP lam0 N i ↔ IsMark lam0 N i p := by
  unfold markP IsMark
  rw [Finset.mem_filter, Finset.mem_range, Int.natCast_dvd_natCast]
  push_cast
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h1, h2, h3, h4⟩
    have := Nat.le_floor h3
    omega

lemma mem_chainP (N : ℕ) (lam0 : ℝ) {k : ℕ} (J : Fin k → ℕ) (i : Fin k) (p : ℕ)
    (hN : Real.exp (2 ^ J i * lam0) ≤ (N:ℝ)) :
    p ∈ chainP N lam0 J i ↔ IsMark lam0 N (J i) p := by
  unfold chainP IsMark
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨_, h1, h2, h3, h4⟩; exact ⟨h1, h3, h4, h2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1.one_lt.le, ?_⟩, h1, h4, h2, h3⟩
    exact_mod_cast h3.trans hN

lemma isMark_disj {lam0 : ℝ} (hl : 0 ≤ lam0) {N i j p : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (h1 : IsMark lam0 N i p) (h2 : IsMark lam0 N j p) : False := by
  have a1 := h1.2.2.1
  have a2 := h2.2.1
  have hpow : (2:ℝ) ^ i ≤ (2:ℝ) ^ (j - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have : Real.exp (2 ^ i * lam0) ≤ Real.exp (2 ^ (j - 1) * lam0) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow hl)
  linarith

lemma isMark_eq_index {lam0 : ℝ} (hl : 0 ≤ lam0) {N i j p : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h1 : IsMark lam0 N i p) (h2 : IsMark lam0 N j p) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (isMark_disj hl hi h h1 h2).elim
  · exact h
  · exact (isMark_disj hl hj h h2 h1).elim

/-! ## products of marks -/

lemma mem_AJ (lam0 : ℝ) (N : ℕ) (J : Finset ℕ) (a : ℕ) :
    a ∈ AJ lam0 N J ↔ ∃ f : J → ℕ, (∀ j : J, IsMark lam0 N (j:ℕ) (f j)) ∧ ∏ j : J, f j = a := by
  unfold AJ
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [Fintype.mem_piFinset] at hf
    exact ⟨f, fun j => (mem_markP _ _ _ _).mp (hf j), rfl⟩
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    exact fun j => (mem_markP _ _ _ _).mpr (hf j)

section prod

variable {lam0 : ℝ} {N : ℕ} {J : Finset ℕ} (f : J → ℕ)

lemma inj_of_marks (hl : 0 ≤ lam0) (hJ : ∀ j ∈ J, 1 ≤ j) (hf : ∀ j : J, IsMark lam0 N (j:ℕ) (f j)) :
    Function.Injective f := by
  intro x y hxy
  have h1 := hf x
  rw [hxy] at h1
  exact Subtype.ext (isMark_eq_index hl (hJ _ x.2) (hJ _ y.2) h1 (hf y))

lemma prod_eq_image (hl : 0 ≤ lam0) (hJ : ∀ j ∈ J, 1 ≤ j) (hf : ∀ j : J, IsMark lam0 N (j:ℕ) (f j)) :
    ∏ j : J, f j = ∏ p ∈ Finset.univ.image f, p := by
  rw [Finset.prod_image (fun x _ y _ h => inj_of_marks f hl hJ hf h)]

lemma primeFactors_prod_marks (hl : 0 ≤ lam0) (hJ : ∀ j ∈ J, 1 ≤ j)
    (hf : ∀ j : J, IsMark lam0 N (j:ℕ) (f j)) :
    (∏ j : J, f j).primeFactors = Finset.univ.image f := by
  rw [prod_eq_image f hl hJ hf]
  apply Nat.primeFactors_prod
  intro p hp
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
  exact (hf j).1

lemma squarefree_prod_marks (hl : 0 ≤ lam0) (hJ : ∀ j ∈ J, 1 ≤ j)
    (hf : ∀ j : J, IsMark lam0 N (j:ℕ) (f j)) : Squarefree (∏ j : J, f j) := by
  rw [prod_eq_image f hl hJ hf]
  have hs : ∀ p ∈ Finset.univ.image f, p.Prime := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact (hf j).1
  have h := Nat.squarefree_prod_primeFactors (∏ p ∈ Finset.univ.image f, p)
  rwa [Nat.primeFactors_prod hs] at h

lemma coprime_prod_marks (hf : ∀ j : J, IsMark lam0 N (j:ℕ) (f j)) : Nat.Coprime (∏ j : J, f j) N := by
  apply Nat.Coprime.prod_left
  intro j _
  exact (Nat.Prime.coprime_iff_not_dvd (hf j).1).mpr (hf j).2.2.2

lemma pos_prod_marks (hf : ∀ j : J, IsMark lam0 N (j:ℕ) (f j)) : 1 ≤ ∏ j : J, f j := by
  apply Nat.one_le_iff_ne_zero.mpr
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact (hf j).1.ne_zero

end prod

/-! ## `A_J` and `chainA` -/

lemma sum_image_le {α β : Type*} [DecidableEq β] (s : Finset α) (φ : α → β) (g : β → ℝ)
    (hg : ∀ y, 0 ≤ g y) : ∑ y ∈ s.image φ, g y ≤ ∑ x ∈ s, g (φ x) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image φ) (g := φ)
    (fun x hx => Finset.mem_image_of_mem φ hx)]
  apply Finset.sum_le_sum
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hmem : x ∈ s.filter (fun x' => φ x' = φ x) := Finset.mem_filter.mpr ⟨hx, rfl⟩
  calc g (φ x) = g (φ x) := rfl
    _ ≤ ∑ x' ∈ s.filter (fun x' => φ x' = φ x), g (φ x') :=
        Finset.single_le_sum (f := fun x' => g (φ x')) (fun x' _ => hg _) hmem

section chain

variable {lam0 : ℝ} {N k : ℕ} {J : Finset ℕ} (hcard : J.card = k)

/-- the chain as a function on `Fin k` -/
def Jf (hcard : J.card = k) : Fin k → ℕ := fun i => ((J.orderIsoOfFin hcard) i : ℕ)

lemma Jf_symm (j : J) : Jf hcard ((J.orderIsoOfFin hcard).symm j) = j := by
  unfold Jf
  simp

lemma AJ_sub_chainA (hl : 0 ≤ lam0) (hJ : ∀ j ∈ J, 1 ≤ j)
    (hN : ∀ j ∈ J, Real.exp (2 ^ j * lam0) ≤ (N:ℝ)) (a : ℕ) (ha1 : 1 ≤ a) (haN : a ≤ N)
    (ha : a ∈ AJ lam0 N J) : a ∈ chainA N lam0 (Jf hcard) := by
  obtain ⟨f, hf, rfl⟩ := (mem_AJ _ _ _ _).mp ha
  unfold chainA
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨ha1, haN⟩, squarefree_prod_marks f hl hJ hf, ?_, ?_⟩
  · rw [primeFactors_prod_marks f hl hJ hf, Finset.card_image_of_injective _ (inj_of_marks f hl hJ hf),
      Finset.card_univ, Fintype.card_coe, hcard]
  · intro t
    rw [Finset.card_eq_one]
    refine ⟨f ((J.orderIsoOfFin hcard) t), ?_⟩
    ext x
    rw [Finset.mem_filter, primeFactors_prod_marks f hl hJ hf, Finset.mem_singleton,
      Finset.mem_image]
    have hJt : Jf hcard t ∈ J := ((J.orderIsoOfFin hcard) t).2
    rw [mem_chainP N lam0 (Jf hcard) t x (hN _ hJt)]
    constructor
    · rintro ⟨⟨j, _, rfl⟩, hm⟩
      have := isMark_eq_index hl (hJ _ j.2) (hJ _ hJt) (hf j) hm
      congr 1
      exact Subtype.ext this
    · rintro rfl
      exact ⟨⟨_, Finset.mem_univ _, rfl⟩, hf _⟩

lemma chainA_sub_AJ (hl : 0 ≤ lam0) (hJ : ∀ j ∈ J, 1 ≤ j)
    (hN : ∀ j ∈ J, Real.exp (2 ^ j * lam0) ≤ (N:ℝ)) (a : ℕ)
    (ha : a ∈ chainA N lam0 (Jf hcard)) : a ∈ AJ lam0 N J := by
  unfold chainA at ha
  rw [Finset.mem_filter] at ha
  obtain ⟨_, hsq, hk, hone⟩ := ha
  have hex : ∀ t : Fin k, ∃ ℓ, a.primeFactors.filter (fun ℓ => ℓ ∈ chainP N lam0 (Jf hcard) t) = {ℓ} :=
    fun t => Finset.card_eq_one.mp (hone t)
  choose g hg using hex
  have hgmem : ∀ t, g t ∈ a.primeFactors ∧ IsMark lam0 N (Jf hcard t) (g t) := by
    intro t
    have h1 : g t ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ chainP N lam0 (Jf hcard) t) := by
      rw [hg t]; exact Finset.mem_singleton_self _
    rw [Finset.mem_filter] at h1
    have hJt : Jf hcard t ∈ J := ((J.orderIsoOfFin hcard) t).2
    exact ⟨h1.1, (mem_chainP N lam0 (Jf hcard) t _ (hN _ hJt)).mp h1.2⟩
  set f : J → ℕ := fun j => g ((J.orderIsoOfFin hcard).symm j) with hfdef
  have hf : ∀ j : J, IsMark lam0 N (j:ℕ) (f j) := by
    intro j
    have := (hgmem ((J.orderIsoOfFin hcard).symm j)).2
    rwa [Jf_symm hcard j] at this
  rw [mem_AJ]
  refine ⟨f, hf, ?_⟩
  have himg : Finset.univ.image f = a.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hgmem _).1
    · rw [hk, Finset.card_image_of_injective _ (inj_of_marks f hl hJ hf), Finset.card_univ,
        Fintype.card_coe, hcard]
  rw [prod_eq_image f hl hJ hf, himg, Nat.prod_primeFactors_of_squarefree hsq]

end chain

/-! ## The short Mertens sum over one interval -/

lemma mertens_err_quarter (Cm : ℝ) (hCm : 0 < Cm) :
    ∃ Y₀ : ℝ, 3 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y →
      Cm * y ^ (max ((1 + 1 / 2 : ℝ) / 2) (5 / 6) - 1) * (Real.log y) ^ 2 ≤ 1 / 4 := by
  have hmax : max ((1 + 1 / 2 : ℝ) / 2) (5 / 6) - 1 = -(1 / 6) := by
    rw [max_eq_right (by norm_num)]
    norm_num
  have ho := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 6)
  have hb := ho.bound (by positivity : (0 : ℝ) < 1 / (4 * Cm))
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp hb
  refine ⟨max Y₁ 3, le_max_right _ _, fun y hy => ?_⟩
  have hy3 : 3 ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := by linarith
  have h1 := hY₁ y (le_trans (le_max_left _ _) hy)
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 _),
    abs_of_nonneg (Real.rpow_nonneg hy0.le _)] at h1
  rw [hmax]
  have hsq : Real.log y ^ 2 = Real.log y ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [hsq]
  have hprod : y ^ (-(1 / 6) : ℝ) * y ^ (1 / 6 : ℝ) = 1 := by
    rw [← Real.rpow_add hy0]
    norm_num
  calc Cm * y ^ (-(1 / 6) : ℝ) * Real.log y ^ (2 : ℝ)
      ≤ Cm * y ^ (-(1 / 6) : ℝ) * (1 / (4 * Cm) * y ^ (1 / 6 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left h1
        positivity
    _ = 1 / 4 * (y ^ (-(1 / 6) : ℝ) * y ^ (1 / 6 : ℝ)) := by
        field_simp
    _ = 1 / 4 := by rw [hprod, mul_one]

/-- `Σ_{p ∈ markP j} 1/p ≤ 1` once `exp(2^(j-1) λ0)` is large. -/
lemma markP_recip_le_one : ∃ Y₀ : ℝ, 3 ≤ Y₀ ∧ ∀ (lam0 : ℝ) (N j : ℕ), 1 ≤ j →
    Y₀ ≤ Real.exp (((2:ℕ) ^ (j - 1) : ℝ) * lam0) →
    (∑ p ∈ markP lam0 N j, (1:ℝ) / (p:ℝ)) ≤ 1 := by
  obtain ⟨Cm, hCm, hMert⟩ :=
    Conjectures.Goldbach.KcTargetLem105MertensShort (1 / 2) (by norm_num) nonvanish_half
  obtain ⟨Y₀, hY₀3, hY₀⟩ := mertens_err_quarter Cm hCm
  refine ⟨Y₀, hY₀3, fun lam0 N j hj hy => ?_⟩
  set y := Real.exp (((2:ℕ) ^ (j - 1) : ℝ) * lam0) with hydef
  have hy3 : 3 ≤ y := le_trans hY₀3 hy
  have hy2 : y ^ 2 = Real.exp (((2:ℕ) ^ j : ℝ) * lam0) := by
    rw [hydef, ← Real.exp_nat_mul]
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring
  have hsub : markP lam0 N j ⊆ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter
      (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)) := by
    intro p hp
    have hm := (mem_markP lam0 N j p).mp hp
    obtain ⟨h1, h2, h3, _⟩ := hm
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨h1.one_lt.le, Nat.le_floor ?_⟩, h1, ?_⟩
    · rw [hy2]; push_cast at h3 ⊢; exact h3
    · rw [hydef]; push_cast at h2 ⊢; exact h2
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => by positivity : ∀ p ∈ _, p ∉ markP lam0 N j → (0:ℝ) ≤ 1 / (p:ℝ))
  have hM := (abs_le.mp (hMert y hy3)).2
  have hE := hY₀ y hy
  have hlog2 := Real.log_two_lt_d9
  linarith

/-! ## Admissibility of `A_J` -/

lemma prod_recip_le_one (lam0 : ℝ) (N : ℕ) (J : Finset ℕ)
    (h : ∀ j ∈ J, (∑ p ∈ markP lam0 N j, (1:ℝ) / (p:ℝ)) ≤ 1) :
    (∑ a ∈ AJ lam0 N J, (1:ℝ) / (a:ℝ)) ≤ 1 := by
  unfold AJ
  refine (sum_image_le _ _ (fun x : ℕ => (1:ℝ) / (x:ℝ)) (fun y => by positivity)).trans ?_
  have heq : (∑ f ∈ Fintype.piFinset (fun j : J => markP lam0 N j),
      (1:ℝ) / (((∏ j : J, f j : ℕ)) : ℝ)) =
      ∏ j : J, ∑ p ∈ markP lam0 N j, (1:ℝ) / (p:ℝ) := by
    rw [Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro f _
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [heq]
  apply Finset.prod_le_one₀
  · intro j _; exact Finset.sum_nonneg (fun p _ => by positivity)
  · intro j _; exact h j j.2

end

end Bridge

open Bridge Finset Filter
open scoped BigOperators Classical

/-- `A_J` of a chain of the system `λ0 = B* log L`, `B = BOf`: admissible and satisfying
Hypothesis H (Lemma 11.7(ii)), via `A_J = chainA`. -/
theorem bridge_AJ : ∀ A : ℝ, 1 ≤ A → ∃ k : ℕ, 1 ≤ k ∧ ∀ lam : ℝ, 0 < lam → lam ≤ 1/4 →
    ∃ B₂ : ℝ, 4 ≤ B₂ ∧ ∀ Bs : ℝ, B₂ ≤ Bs → ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → ∀ J ∈ chains k (BOf Bs N),
      AdmA (99/100) N (AJ (lam0Of Bs N) N J) ∧
      HypHT (99/100) (lam/11) A η N (AJ (lam0Of Bs N) N J) := by
  intro A hA
  obtain ⟨k, hk1, hk⟩ := hypHT_chain A hA
  refine ⟨k, hk1, fun lam hl0 hl1 => ?_⟩
  obtain ⟨B₂, hB₂, hB⟩ := hk lam hl0 hl1
  refine ⟨B₂, hB₂, fun Bs hBs η hη0 hη1 => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hB η hη0 hη1
  obtain ⟨Y₀, hY₀3, hY₀⟩ := markP_recip_le_one
  have htend : Tendsto (fun N : ℕ => Real.log (Real.log (N:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (htend.eventually (eventually_ge_atTop (Y₀ / 4)))
  refine ⟨max N₁ N₂, fun N hN J hJc => ?_⟩
  have hLL : Y₀ / 4 ≤ Real.log (Real.log (N:ℝ)) := hN₂ N (le_of_max_le_right hN)
  set L := Real.log (N:ℝ) with hLdef
  set lam0 := lam0Of Bs N with hlam0def
  set B := BOf Bs N with hBdef
  have hlogL : 3 / 4 ≤ Real.log L := by linarith
  have hL1 : 1 ≤ L := by
    by_contra h
    push_neg at h
    have : Real.log L ≤ 0 := by
      exact Real.log_nonpos (Real.log_natCast_nonneg N) h.le
    linarith
  have hL0 : 0 < L := by linarith
  have hN0 : (0:ℝ) < N := by
    by_contra h
    push_neg at h
    have : (N:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
    rw [hLdef, this, Real.log_zero] at hL1
    linarith
  have hexpL : Real.exp L = (N:ℝ) := Real.exp_log hN0
  have hBs4 : 4 ≤ Bs := hB₂.trans hBs
  have hlam0 : lam0 = Bs * Real.log L := rfl
  have hlam0Y : Y₀ ≤ lam0 := by rw [hlam0]; nlinarith
  have hlam0_1 : 1 ≤ lam0 := by linarith
  have hlam0_0 : 0 ≤ lam0 := by linarith
  -- the chain
  obtain ⟨hJsub, hJsp⟩ := Finset.mem_filter.mp hJc
  obtain ⟨hJIcc, hcard⟩ := Finset.mem_powersetCard.mp hJsub
  have hJ : ∀ j ∈ J, 1 ≤ j ∧ j ≤ B := fun j hj => Finset.mem_Icc.mp (hJIcc hj)
  have hkB : k ≤ B := by
    have := Finset.card_le_card hJIcc
    rw [hcard, Nat.card_Icc] at this
    omega
  have hB1 : 1 ≤ B := le_trans hk1 hkB
  -- 2^B λ0 ≤ L^(1/100)
  have hQ0 : 0 < L ^ ((1:ℝ)/100) / lam0 := by positivity
  have hlamB : (2:ℝ) ^ B * lam0 ≤ L ^ ((1:ℝ)/100) := by
    have hfl : (B:ℝ) ≤ Real.log (L ^ ((1:ℝ)/100) / lam0) / Real.log 2 := by
      have hpos : 0 < Real.log (L ^ ((1:ℝ)/100) / lam0) / Real.log 2 := by
        by_contra hc
        push_neg at hc
        have : B = 0 := by
          rw [hBdef]; unfold BOf
          exact Nat.floor_eq_zero.mpr (lt_of_le_of_lt hc one_pos)
        omega
      exact Nat.floor_le hpos.le
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hl2] at hfl
    have h2B : (2:ℝ) ^ B ≤ L ^ ((1:ℝ)/100) / lam0 := by
      rw [← Real.exp_log (by positivity : (0:ℝ) < 2 ^ B), ← Real.exp_log hQ0, Real.log_pow]
      exact Real.exp_le_exp.mpr hfl
    rwa [le_div_iff₀ (by linarith)] at h2B
  have hL100 : L ^ ((1:ℝ)/100) ≤ L := by
    calc L ^ ((1:ℝ)/100) ≤ L ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one L
  -- every mark interval lies below exp(L^(1/100)) ≤ N
  have hjexp : ∀ j ∈ J, Real.exp (2 ^ j * lam0) ≤ Real.exp (L ^ ((1:ℝ)/100)) := by
    intro j hj
    apply Real.exp_le_exp.mpr
    refine le_trans ?_ hlamB
    apply mul_le_mul_of_nonneg_right _ hlam0_0
    exact pow_le_pow_right₀ (by norm_num) (hJ j hj).2
  have hjN : ∀ j ∈ J, Real.exp (2 ^ j * lam0) ≤ (N:ℝ) := by
    intro j hj
    refine (hjexp j hj).trans ?_
    rw [← hexpL]; exact Real.exp_le_exp.mpr hL100
  have hJ1 : ∀ j ∈ J, 1 ≤ j := fun j hj => (hJ j hj).1
  -- products are at most N
  have hprodN : ∀ a ∈ AJ lam0 N J, a ≤ N := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := (mem_AJ _ _ _ _).mp ha
    have h1 : ((∏ j : J, f j : ℕ) : ℝ) ≤ Real.exp (L ^ ((1:ℝ)/100)) ^ k := by
      push_cast
      calc ∏ j : J, ((f j : ℕ) : ℝ) ≤ ∏ _j : J, Real.exp (L ^ ((1:ℝ)/100)) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity)
              (fun j _ => (hf j).2.2.1.trans (hjexp j j.2))
        _ = Real.exp (L ^ ((1:ℝ)/100)) ^ k := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcard]
    have hkL : (k:ℝ) ≤ L ^ ((1:ℝ)/100) := by
      have hB2 : (B:ℝ) ≤ (2:ℝ) ^ B := by
        exact_mod_cast (Nat.lt_two_pow_self).le
      have : (2:ℝ) ^ B ≤ (2:ℝ) ^ B * lam0 := le_mul_of_one_le_right (by positivity) hlam0_1
      have hk' : (k:ℝ) ≤ B := by exact_mod_cast hkB
      linarith
    have h2 : Real.exp (L ^ ((1:ℝ)/100)) ^ k ≤ (N:ℝ) := by
      rw [← Real.exp_nat_mul, ← hexpL]
      apply Real.exp_le_exp.mpr
      have h50 : L ^ ((1:ℝ)/100) * L ^ ((1:ℝ)/100) ≤ L := by
        rw [← Real.rpow_add hL0]
        calc L ^ ((1:ℝ)/100 + 1/100) ≤ L ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          _ = L := Real.rpow_one L
      have := mul_le_mul_of_nonneg_right hkL (by positivity : (0:ℝ) ≤ L ^ ((1:ℝ)/100))
      linarith
    exact_mod_cast h1.trans h2
  -- A_J = chainA
  have hAeq : AJ lam0 N J = chainA N lam0 (Jf hcard) := by
    ext a
    constructor
    · intro ha
      obtain ⟨f, hf, rfl⟩ := (mem_AJ _ _ _ _).mp ha
      exact AJ_sub_chainA hcard hlam0_0 hJ1 hjN _ (pos_prod_marks f hf)
        (hprodN _ ha) ha
    · exact chainA_sub_AJ hcard hlam0_0 hJ1 hjN a
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- the multipliers
    intro a ha
    obtain ⟨f, hf, rfl⟩ := (mem_AJ _ _ _ _).mp ha
    refine ⟨pos_prod_marks f hf, squarefree_prod_marks f hlam0_0 hJ1 hf,
      coprime_prod_marks f hf, ?_⟩
    intro p hp
    rw [primeFactors_prod_marks f hlam0_0 hJ1 hf] at hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_, hlo, hhi, _⟩ := hf j
    constructor
    · refine lt_of_le_of_lt ?_ hlo
      have hj1 : (1:ℝ) ≤ 2 ^ ((j:ℕ) - 1) := one_le_pow₀ (by norm_num)
      have hlogL0 : 0 ≤ Real.log L := by linarith
      have : Real.log L ≤ 2 ^ ((j:ℕ) - 1) * lam0 := by
        rw [hlam0]; nlinarith
      calc L = Real.exp (Real.log L) := (Real.exp_log hL0).symm
        _ ≤ Real.exp (2 ^ ((j:ℕ) - 1) * lam0) := Real.exp_le_exp.mpr this
    · refine hhi.trans ((hjexp j j.2).trans ?_)
      unfold zcut
      apply Real.exp_le_exp.mpr
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  · -- Σ 1/a ≤ 1
    apply prod_recip_le_one
    intro j hj
    apply hY₀ lam0 N j (hJ1 j hj)
    have hj1 : (1:ℝ) ≤ ((2:ℕ) ^ (j - 1) : ℕ) := by exact_mod_cast Nat.one_le_two_pow
    have : lam0 ≤ ((2:ℕ) ^ (j - 1) : ℕ) * lam0 := le_mul_of_one_le_left hlam0_0 hj1
    calc Y₀ ≤ lam0 := hlam0Y
      _ ≤ lam0 + 1 := by linarith
      _ ≤ Real.exp lam0 := by linarith [Real.add_one_le_exp lam0]
      _ ≤ _ := by push_cast at this ⊢; exact Real.exp_le_exp.mpr this
  · -- Hypothesis H
    rw [hAeq]
    have hlam0B : B₂ * Real.log (Real.log (N:ℝ)) ≤ lam0 := by
      rw [hlam0]
      have : 0 ≤ Real.log L := by linarith
      exact mul_le_mul_of_nonneg_right hBs this
    refine hN₁ N (le_of_max_le_left hN) lam0 B (Jf hcard) hlam0B hlamB ?_ ?_
    · intro i
      exact hJ _ ((J.orderIsoOfFin hcard) i).2
    · intro i j hij
      have hlt : Jf hcard i < Jf hcard j := by
        unfold Jf
        have : i < j := by
          rw [Fin.lt_def]; omega
        exact_mod_cast (J.orderIsoOfFin hcard).strictMono this
      have hmi := ((J.orderIsoOfFin hcard) i).2
      have hmj := ((J.orderIsoOfFin hcard) j).2
      have hsp := hJsp _ hmi _ hmj (ne_of_lt hlt)
      unfold Jf at hlt ⊢
      omega

end KcSatheTarget
