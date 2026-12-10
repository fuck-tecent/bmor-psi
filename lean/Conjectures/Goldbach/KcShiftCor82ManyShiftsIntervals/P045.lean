import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P019

/- Original component Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Struct.
Source SHA256 cbc1f964acf23d4e8e26be2c9819dc3276941b61ea04e6b145aa3ee0a304f603; Git blob c30db9f2135f1f95bd7959dab098501d6ee24fe9.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/- B-Maj, structure of the set A: every element of A is a product of one mark from each
interval, uniquely. Hypothesis P then bounds character sums over A in an interval
(the paper, Section 4, Step 5(c), with the trivial weight). The lemmas lam_ge_first and
lam_mono are copies of the ones in KcTargetThm26BilinearV2.VLower (by TV). -/

noncomputable section
open Finset
open scoped Classical

namespace KcMaj

theorem lam_ge_first {k : ℕ} {lam : ℕ → ℝ} (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    ∀ j, 1 ≤ j → j ≤ k → lam 1 ≤ lam j := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; exact le_refl _
    · have h1 := ih h0 (by omega)
      have h2 := hsep j h0 (by omega)
      linarith

theorem lam_mono {k : ℕ} {lam : ℕ → ℝ} (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    ∀ d j, 1 ≤ j → j + d ≤ k → lam j ≤ lam (j + d) := by
  intro d
  induction d with
  | zero => intro j _ _; exact le_refl _
  | succ d ih =>
    intro j hj hjd
    have h1 := ih j hj (by omega)
    have h2 := lam_ge_first hpos hsep (j + d) (by omega) (by omega)
    have h3 := hsep (j + d) (by omega) (by omega)
    show lam j ≤ lam (j + d + 1)
    linarith

/-- Products of one element from each `P i`. -/
def InP {k : ℕ} (P : Fin k → Finset ℕ) (a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1

section Generic
variable {k : ℕ} (P : Fin k → Finset ℕ)

theorem inj_of_mem (hdis : ∀ i j, i ≠ j → ∀ p ∈ P i, p ∉ P j)
    {f : Fin k → ℕ} (hf : ∀ i, f i ∈ P i) : Function.Injective f := by
  intro i j h
  by_contra hij
  exact hdis i j hij (f i) (hf i) (by rw [h]; exact hf j)

theorem prod_eq_image (hdis : ∀ i j, i ≠ j → ∀ p ∈ P i, p ∉ P j)
    {f : Fin k → ℕ} (hf : ∀ i, f i ∈ P i) :
    ∏ i, f i = ∏ p ∈ univ.image f, p := by
  rw [prod_image (fun i _ j _ h => inj_of_mem P hdis hf h)]

theorem primeFactors_prod_f (hpr : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdis : ∀ i j, i ≠ j → ∀ p ∈ P i, p ∉ P j)
    {f : Fin k → ℕ} (hf : ∀ i, f i ∈ P i) :
    (∏ i, f i).primeFactors = univ.image f := by
  rw [prod_eq_image P hdis hf]
  exact Nat.primeFactors_prod (fun p hp => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact hpr i _ (hf i))

theorem inP_prod (hpr : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdis : ∀ i j, i ≠ j → ∀ p ∈ P i, p ∉ P j)
    {f : Fin k → ℕ} (hf : ∀ i, f i ∈ P i) : InP P (∏ i, f i) := by
  have hinj := inj_of_mem P hdis hf
  refine ⟨?_, ?_, ?_⟩
  · rw [prod_eq_image P hdis hf]
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp p' hp' hne => ?_)
      (fun p hp => ?_)
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      obtain ⟨j, _, rfl⟩ := mem_image.mp hp'
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hpr i _ (hf i)) (hpr j _ (hf j))).mpr hne)
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact (hpr i _ (hf i)).prime.squarefree
  · rw [primeFactors_prod_f P hpr hdis hf, card_image_of_injective _ hinj, card_univ,
      Fintype.card_fin]
  · intro i
    rw [primeFactors_prod_f P hpr hdis hf, card_eq_one]
    refine ⟨f i, ?_⟩
    ext p
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      by_contra hne
      have hij : j ≠ i := fun h => hne (by rw [h])
      exact hdis j i hij _ (hf j) hj
    · rintro rfl
      exact ⟨⟨i, rfl⟩, hf i⟩

theorem exists_of_inP (hdis : ∀ i j, i ≠ j → ∀ p ∈ P i, p ∉ P j)
    {a : ℕ} (ha : InP P a) : ∃ f : Fin k → ℕ, (∀ i, f i ∈ P i) ∧ a = ∏ i, f i := by
  obtain ⟨hsq, hcard, hone⟩ := ha
  choose f hf using fun i => card_eq_one.mp (hone i)
  have hmem : ∀ i, f i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i) := fun i => by
    rw [hf i]; exact mem_singleton_self _
  have hfP : ∀ i, f i ∈ P i := fun i => (mem_filter.mp (hmem i)).2
  refine ⟨f, hfP, ?_⟩
  have hsub : univ.image f ⊆ a.primeFactors := fun p hp => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp (hmem i)).1
  have heq : univ.image f = a.primeFactors := eq_of_subset_of_card_le hsub (by
    rw [hcard, card_image_of_injective _ (inj_of_mem P hdis hfP), card_univ, Fintype.card_fin])
  rw [prod_eq_image P hdis hfP, heq, Nat.prod_primeFactors_of_squarefree hsq]

theorem prod_inj (hpr : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdis : ∀ i j, i ≠ j → ∀ p ∈ P i, p ∉ P j)
    {f g : Fin k → ℕ} (hf : ∀ i, f i ∈ P i) (hg : ∀ i, g i ∈ P i)
    (h : ∏ i, f i = ∏ i, g i) : f = g := by
  have him : univ.image f = univ.image g := by
    rw [← primeFactors_prod_f P hpr hdis hf, ← primeFactors_prod_f P hpr hdis hg, h]
  funext i
  have hi : f i ∈ univ.image g := him ▸ mem_image_of_mem f (mem_univ i)
  obtain ⟨j, _, hj⟩ := mem_image.mp hi
  by_cases hij : j = i
  · rw [← hj, hij]
  · exact absurd (show f i ∈ P j by rw [← hj]; exact hg j) (hdis i j (Ne.symm hij) _ (hf i))

theorem sum_inP (hpr : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdis : ∀ i j, i ≠ j → ∀ p ∈ P i, p ∉ P j)
    (S : Finset ℕ) (F : ℕ → ℂ) :
    ∑ b ∈ S.filter (InP P), F b =
      ∑ f ∈ (Fintype.piFinset P).filter (fun f => ∏ i, f i ∈ S), F (∏ i, f i) := by
  symm
  refine Finset.sum_nbij (fun f => ∏ i, f i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro f hf
    obtain ⟨h1, h2⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨h2, inP_prod P hpr hdis (Fintype.mem_piFinset.mp h1)⟩
  · intro f hf g hg h
    rw [Finset.mem_coe] at hf hg
    exact prod_inj P hpr hdis (Fintype.mem_piFinset.mp (mem_filter.mp hf).1)
      (Fintype.mem_piFinset.mp (mem_filter.mp hg).1) h
  · intro b hb
    rw [Finset.mem_coe] at hb
    obtain ⟨hbS, hbA⟩ := mem_filter.mp hb
    obtain ⟨f, hf, rfl⟩ := exists_of_inP P hdis hbA
    exact ⟨f, Finset.mem_coe.mpr (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hf, hbS⟩), rfl⟩

theorem prod_le_of_inP (hdis : ∀ i j, i ≠ j → ∀ p ∈ P i, p ∉ P j) (B : ℕ)
    (hB : ∀ i, ∀ p ∈ P i, p ≤ B) {a : ℕ} (ha : InP P a) : a ≤ B ^ k := by
  obtain ⟨f, hf, rfl⟩ := exists_of_inP P hdis ha
  have h := Finset.prod_le_pow_card (univ : Finset (Fin k)) f B (fun i _ => hB i _ (hf i))
  simpa using h

end Generic

theorem sum_piFinset_succ {k : ℕ} (P : Fin (k + 1) → Finset ℕ) (G : (Fin (k + 1) → ℕ) → ℂ) :
    ∑ f ∈ Fintype.piFinset P, G f =
      ∑ p ∈ P 0, ∑ g ∈ Fintype.piFinset (fun i : Fin k => P i.succ),
        G (Fin.cons p g : Fin (k + 1) → ℕ) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun f => (f 0, Fin.tail f))
    (fun x => (Fin.cons x.1 x.2 : Fin (k + 1) → ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [Fin.mem_piFinset_iff_zero_tail] at hf
    exact mem_product.mpr hf
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    rw [Fin.mem_piFinset_iff_zero_tail]
    refine ⟨by simpa using h1, ?_⟩
    rw [Fin.tail_cons]
    exact h2
  · intro f _
    simp
  · intro x _
    simp
  · intro f _
    simp

/-- Sum of `n ↦ ⌊v / n⌋` over a set of positive integers. -/
theorem sum_div_le (S : Finset ℕ) (h0 : 0 ∉ S) (v : ℕ) :
    (∑ n ∈ S, ((v / n : ℕ) : ℝ)) ≤ (v : ℝ) * (1 + Real.log v) := by
  have h1 : (∑ n ∈ S, ((v / n : ℕ) : ℝ)) = ∑ n ∈ S.filter (fun n => n ≤ v), ((v / n : ℕ) : ℝ) := by
    rw [Finset.sum_filter_of_ne]
    intro n _ hn
    by_contra hlt
    exact hn (by rw [Nat.div_eq_of_lt (by omega)]; simp)
  rw [h1]
  have h2 : S.filter (fun n => n ≤ v) ⊆ Icc 1 v := by
    intro n hn
    obtain ⟨hnS, hnv⟩ := mem_filter.mp hn
    have : n ≠ 0 := fun h => h0 (h ▸ hnS)
    exact mem_Icc.mpr ⟨by omega, hnv⟩
  calc
    _ ≤ ∑ n ∈ Icc 1 v, ((v / n : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg h2 (fun _ _ _ => by positivity)
    _ ≤ ∑ n ∈ Icc 1 v, (v : ℝ) * (n : ℝ)⁻¹ :=
      Finset.sum_le_sum fun n _ => by rw [← div_eq_mul_inv]; exact Nat.cast_div_le
    _ = (v : ℝ) * (harmonic v : ℝ) := by
      rw [← Finset.mul_sum, harmonic_eq_sum_Icc]
      push_cast
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log v) (by positivity)

section PrimeSums

variable {N : ℕ} {A₀ A₁ lam₁ : ℝ} {κ : ℕ}

theorem block (hN : 1 ≤ N) (hP : KcThm26.HypP N A₀ A₁ lam₁) (hκ : 1 ≤ κ)
    (hκL : (κ : ℝ) ≤ Real.log N ^ A₀) [NeZero (N * κ)]
    (χ : DirichletCharacter ℂ (N * κ)) (hχ : χ ≠ 1) (P₀ : ℝ)
    (h1 : Real.exp lam₁ / 2 ≤ P₀) (h2 : P₀ ≤ Real.exp (2 * lam₁)) (u v : ℕ)
    (hu : P₀ ≤ u) (hv : (v : ℝ) < 2 * P₀) :
    ‖∑ p ∈ (Icc u v).filter Nat.Prime, χ (p : ZMod (N * κ))‖ ≤
      P₀ * Real.log N ^ (-A₁) := by
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h := hP κ hκ hκL χ hχ 0 (by simpa using Real.rpow_nonneg hL A₁) P₀ h1 h2 u v hu hv
  simpa using h

theorem dyadic (hN : 1 ≤ N) (hP : KcThm26.HypP N A₀ A₁ lam₁) (hκ : 1 ≤ κ)
    (hκL : (κ : ℝ) ≤ Real.log N ^ A₀) [NeZero (N * κ)]
    (χ : DirichletCharacter ℂ (N * κ)) (hχ : χ ≠ 1) (n : ℕ) :
    ∀ s e : ℕ, Real.exp lam₁ / 2 ≤ s → (e : ℝ) ≤ Real.exp (2 * lam₁) → e < 2 ^ n * s →
      ‖∑ p ∈ (Icc s e).filter Nat.Prime, χ (p : ZMod (N * κ))‖ ≤
        n * ((e : ℝ) * Real.log N ^ (-A₁)) := by
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hLA : 0 ≤ Real.log (N : ℝ) ^ (-A₁) := Real.rpow_nonneg hL _
  induction n with
  | zero =>
    intro s e _ _ he
    rw [pow_zero, one_mul] at he
    rw [Icc_eq_empty (by omega)]
    simp
  | succ n ih =>
    intro s e hs he hes
    have hs0 : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs
    have hs1 : 1 ≤ s := by exact_mod_cast hs0
    by_cases hse : e < s
    · rw [Icc_eq_empty (by omega)]
      simp only [filter_empty, sum_empty, norm_zero]
      positivity
    have hse' : (s : ℝ) ≤ e := by exact_mod_cast (not_lt.mp hse)
    by_cases h2 : e < 2 * s
    · refine (block hN hP hκ hκL χ hχ s hs (hse'.trans he) s e le_rfl
        (by exact_mod_cast h2)).trans ?_
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      calc
        (s : ℝ) * Real.log N ^ (-A₁) ≤ 1 * ((e : ℝ) * Real.log N ^ (-A₁)) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hse' hLA
        _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)
    · have hsplit : (Icc s e).filter Nat.Prime =
          (Icc s (2 * s - 1)).filter Nat.Prime ∪ (Icc (2 * s) e).filter Nat.Prime := by
        ext p
        by_cases hp : Nat.Prime p <;> simp [hp]; omega
      have hdisj : Disjoint ((Icc s (2 * s - 1)).filter Nat.Prime)
          ((Icc (2 * s) e).filter Nat.Prime) :=
        Finset.disjoint_left.mpr (fun p h1 h2 => by
          simp only [mem_filter, mem_Icc] at h1 h2
          omega)
      rw [hsplit, sum_union hdisj]
      have hA := block hN hP hκ hκL χ hχ s hs
        (le_trans (by push_cast; linarith) ((show ((2 * s : ℕ) : ℝ) ≤ e by exact_mod_cast not_lt.mp h2).trans he))
        s (2 * s - 1) le_rfl (by
          have : ((2 * s - 1 : ℕ) : ℝ) = 2 * s - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [this]; linarith)
      have hB := ih (2 * s) e (by push_cast; linarith) he (by rw [pow_succ] at hes; linarith)
      calc
        _ ≤ ‖∑ p ∈ (Icc s (2 * s - 1)).filter Nat.Prime, χ (p : ZMod (N * κ))‖ +
            ‖∑ p ∈ (Icc (2 * s) e).filter Nat.Prime, χ (p : ZMod (N * κ))‖ := norm_add_le _ _
        _ ≤ (s : ℝ) * Real.log N ^ (-A₁) + n * ((e : ℝ) * Real.log N ^ (-A₁)) := add_le_add hA hB
        _ ≤ _ := by
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right hse' hLA]

/-- The sum over marks of the first interval with `u₀ ≤ p G ≤ v₀`. -/
theorem mark_sum (hN : 1 ≤ N) (hP : KcThm26.HypP N A₀ A₁ lam₁) (hκ : 1 ≤ κ)
    (hκL : (κ : ℝ) ≤ Real.log N ^ A₀) [NeZero (N * κ)]
    (χ : DirichletCharacter ℂ (N * κ)) (hχ : χ ≠ 1)
    (hlam : 0 ≤ lam₁) (hN2 : Real.exp (2 * lam₁) ≤ N)
    (G u₀ v₀ : ℕ) (hG : 1 ≤ G) (hu : 1 ≤ u₀) (huv : v₀ ≤ 4 * u₀) :
    ‖∑ p ∈ ((Icc 1 N).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
        Real.exp lam₁ < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam₁))).filter
          (fun p => u₀ ≤ p * G ∧ p * G ≤ v₀), χ (p : ZMod (N * κ))‖ ≤
      3 * (((v₀ / G : ℕ) : ℝ) * Real.log N ^ (-A₁)) := by
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hLA : 0 ≤ Real.log (N : ℝ) ^ (-A₁) := Real.rpow_nonneg hL _
  have hG0 : 0 < G := hG
  set s := max ((u₀ - 1) / G + 1) (⌊Real.exp lam₁⌋₊ + 1) with hs
  set e := min (v₀ / G) ⌊Real.exp (2 * lam₁)⌋₊ with he
  have he0 : (0 : ℝ) ≤ Real.exp (2 * lam₁) := (Real.exp_pos _).le
  have hsub : ((Icc 1 N).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
        Real.exp lam₁ < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam₁))).filter
          (fun p => u₀ ≤ p * G ∧ p * G ≤ v₀) ⊆ (Icc s e).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp
    obtain ⟨⟨⟨h1, h2⟩, hpr, _, h3, h4⟩, h5, h6⟩ := hp
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨max_le ?_ ?_, le_min ?_ ?_⟩, hpr⟩
    · have : (u₀ - 1) / G < p := (Nat.div_lt_iff_lt_mul hG0).mpr (by omega)
      omega
    · have : ⌊Real.exp lam₁⌋₊ < p := (Nat.floor_lt (Real.exp_pos _).le).mpr h3
      omega
    · exact (Nat.le_div_iff_mul_le hG0).mpr h6
    · exact (Nat.le_floor_iff he0).mpr h4
  have hzero : ∀ x ∈ (Icc s e).filter Nat.Prime,
      x ∉ ((Icc 1 N).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
        Real.exp lam₁ < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam₁))).filter
          (fun p => u₀ ≤ p * G ∧ p * G ≤ v₀) → χ (x : ZMod (N * κ)) = 0 := by
    intro x hx hx'
    obtain ⟨hxI, hxp⟩ := mem_filter.mp hx
    obtain ⟨hsx, hxe⟩ := mem_Icc.mp hxI
    have hx1 : ⌊Real.exp lam₁⌋₊ + 1 ≤ x := (le_max_right _ _).trans hsx
    have hx2 : (u₀ - 1) / G + 1 ≤ x := (le_max_left _ _).trans hsx
    have hx3 : x ≤ v₀ / G := hxe.trans (min_le_left _ _)
    have hx4 : x ≤ ⌊Real.exp (2 * lam₁)⌋₊ := hxe.trans (min_le_right _ _)
    have hxexp : Real.exp lam₁ < x := by
      have := Nat.lt_floor_add_one (Real.exp lam₁)
      have h' : ((⌊Real.exp lam₁⌋₊ + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast hx1
      push_cast at h'
      linarith
    have hxexp2 : (x : ℝ) ≤ Real.exp (2 * lam₁) := (Nat.le_floor_iff he0).mp hx4
    have hxN : x ≤ N := by
      have : (x : ℝ) ≤ N := hxexp2.trans hN2
      exact_mod_cast this
    have hxu : u₀ ≤ x * G := by
      have := Nat.lt_mul_div_succ (u₀ - 1) hG0
      have h' : G * ((u₀ - 1) / G + 1) ≤ G * x := Nat.mul_le_mul_left G hx2
      rw [mul_comm x G]
      omega
    have hxv : x * G ≤ v₀ := (Nat.le_div_iff_mul_le hG0).mp hx3
    by_cases hxd : x ∣ N
    · apply MulChar.map_nonunit
      rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd hxp, not_not]
      exact hxd.trans (dvd_mul_right N κ)
    · exfalso
      apply hx'
      simp only [mem_filter, mem_Icc]
      exact ⟨⟨⟨hxp.one_lt.le, hxN⟩, hxp, hxd, hxexp, hxexp2⟩, hxu, hxv⟩
  rw [Finset.sum_subset hsub hzero]
  by_cases hse : e < s
  · rw [Icc_eq_empty (by omega)]
    simp only [filter_empty, sum_empty, norm_zero]
    positivity
  have hs1 : (Real.exp lam₁ / 2 : ℝ) ≤ s := by
    have h1 := Nat.lt_floor_add_one (Real.exp lam₁)
    have h2 : ((⌊Real.exp lam₁⌋₊ + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast le_max_right _ _
    push_cast at h2
    linarith [Real.exp_pos lam₁]
  have he1 : (e : ℝ) ≤ Real.exp (2 * lam₁) :=
    (Nat.le_floor_iff he0).mp (min_le_right _ _)
  have hes : e < 2 ^ 3 * s := by
    have h1 : e ≤ v₀ / G := min_le_left _ _
    have h2 : (u₀ - 1) / G + 1 ≤ s := le_max_left _ _
    have h3 := Nat.lt_mul_div_succ (u₀ - 1) hG0
    have h4 : v₀ / G ≤ 4 * ((u₀ - 1) / G + 1) := by
      apply Nat.div_le_of_le_mul
      have h5 : u₀ ≤ G * ((u₀ - 1) / G + 1) := by omega
      calc v₀ ≤ 4 * u₀ := huv
        _ ≤ 4 * (G * ((u₀ - 1) / G + 1)) := Nat.mul_le_mul_left 4 h5
        _ = G * (4 * ((u₀ - 1) / G + 1)) := by ring
    omega
  refine (dyadic hN hP hκ hκL χ hχ 3 s e hs1 he1 hes).trans ?_
  have : (e : ℝ) ≤ ((v₀ / G : ℕ) : ℝ) := by exact_mod_cast (min_le_left _ _ : e ≤ v₀ / G)
  push_cast
  gcongr

end PrimeSums

section Family

theorem mark_prime {N k : ℕ} {lam : ℕ → ℝ} (i : Fin k) (p : ℕ)
    (hp : p ∈ KcThm26.markSet N k lam i) : p.Prime :=
  (mem_filter.mp hp).2.1

theorem mark_le {N k : ℕ} {lam : ℕ → ℝ} (i : Fin k) (p : ℕ)
    (hp : p ∈ KcThm26.markSet N k lam i) : p ≤ N :=
  (mem_Icc.mp (mem_filter.mp hp).1).2

theorem mark_disj {N k : ℕ} {lam : ℕ → ℝ} (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    ∀ i j : Fin k, i ≠ j → ∀ p ∈ KcThm26.markSet N k lam i, p ∉ KcThm26.markSet N k lam j := by
  have key : ∀ i j : Fin k, (i : ℕ) < j → ∀ p ∈ KcThm26.markSet N k lam i,
      p ∈ KcThm26.markSet N k lam j → False := by
    intro i j hij p hi hj
    have hi' := (mem_filter.mp hi).2.2.2.2
    have hj' := (mem_filter.mp hj).2.2.2.1
    have hj0 : (j : ℕ) < k := j.isLt
    have h1 := lam_mono hpos hsep ((j : ℕ) - ((i : ℕ) + 1)) ((i : ℕ) + 1) (by omega) (by omega)
    rw [show (i : ℕ) + 1 + ((j : ℕ) - ((i : ℕ) + 1)) = j by omega] at h1
    have h2 := hsep j (by omega) hj0
    have h3 := lam_ge_first hpos hsep ((i : ℕ) + 1) (by omega) (by omega)
    have h4 : 2 * lam ((i : ℕ) + 1) ≤ lam ((j : ℕ) + 1) := by linarith
    have h5 := Real.exp_le_exp.mpr h4
    linarith
  intro i j hij p hi hj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key i j h p hi hj
  · exact key j i h p hj hi

theorem mark_zero {N k : ℕ} {lam : ℕ → ℝ} :
    KcThm26.markSet N (k + 1) lam 0 = (Icc 1 N).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
        Real.exp (lam 1) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam 1)) := by
  unfold KcThm26.markSet
  exact Finset.filter_congr (fun ℓ _ => by simp)

/-- Character sums over `A ∩ [u₀, v₀]` (Step 5(c) of the paper, trivial weight). -/
theorem asum {A₀ A₁ : ℝ} {N : ℕ} {κ k' : ℕ} {lam : ℕ → ℝ} (hN : 1 ≤ N)
    (hpos : 0 < lam 1) (hsep : ∀ i : ℕ, 1 ≤ i → i < k' + 1 → 7 * lam i ≤ lam (i + 1))
    (hP : KcThm26.HypP N A₀ A₁ (lam 1)) (hκ : 1 ≤ κ)
    (hκL : (κ : ℝ) ≤ Real.log N ^ A₀) [NeZero (N * κ)]
    (χ : DirichletCharacter ℂ (N * κ)) (hχ : χ ≠ 1) (hN2 : Real.exp (2 * lam 1) ≤ N)
    (u₀ v₀ : ℕ) (hu : 1 ≤ u₀) (huv : v₀ ≤ 4 * u₀) :
    ‖∑ b ∈ (Icc u₀ v₀).filter (KcThm26.InA N (k' + 1) lam), χ (b : ZMod (N * κ))‖ ≤
      3 * Real.log N ^ (-A₁) * ((v₀ : ℝ) * (1 + Real.log v₀)) := by
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hLA : 0 ≤ Real.log (N : ℝ) ^ (-A₁) := Real.rpow_nonneg hL _
  set P := KcThm26.markSet N (k' + 1) lam with hPdef
  have hpr : ∀ i, ∀ p ∈ P i, p.Prime := fun i p hp => mark_prime i p hp
  have hdis := mark_disj (N := N) hpos hsep
  let P' : Fin k' → Finset ℕ := fun i => P i.succ
  have hpr' : ∀ i, ∀ p ∈ P' i, p.Prime := fun i p hp => hpr i.succ p hp
  have hdis' : ∀ i j, i ≠ j → ∀ p ∈ P' i, p ∉ P' j := fun i j hij p hp =>
    hdis i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) p hp
  have hfilt : (Icc u₀ v₀).filter (KcThm26.InA N (k' + 1) lam) = (Icc u₀ v₀).filter (InP P) :=
    Finset.filter_congr (fun b _ => Iff.rfl)
  rw [hfilt, sum_inP P hpr hdis, Finset.sum_filter, sum_piFinset_succ]
  simp only [Fin.prod_cons]
  rw [Finset.sum_comm]
  have hG : ∀ g ∈ Fintype.piFinset P', 1 ≤ ∏ i, g i := by
    intro g hg
    have hg' := Fintype.mem_piFinset.mp hg
    exact Finset.one_le_prod' (fun i _ => (hpr' i _ (hg' i)).one_lt.le)
  have hinner : ∀ g ∈ Fintype.piFinset P',
      ‖∑ p ∈ P 0, (if p * ∏ i, g i ∈ Icc u₀ v₀ then χ (((p * ∏ i, g i : ℕ)) : ZMod (N * κ))
          else 0)‖ ≤ 3 * ((((v₀ / ∏ i, g i) : ℕ) : ℝ) * Real.log N ^ (-A₁)) := by
    intro g hg
    have he : (∑ p ∈ P 0, (if p * ∏ i, g i ∈ Icc u₀ v₀ then
        χ (((p * ∏ i, g i : ℕ)) : ZMod (N * κ)) else 0)) =
        χ ((∏ i, g i : ℕ) : ZMod (N * κ)) *
          ∑ p ∈ (P 0).filter (fun p => u₀ ≤ p * ∏ i, g i ∧ p * ∏ i, g i ≤ v₀),
            χ (p : ZMod (N * κ)) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [mem_Icc]
      split_ifs
      · rw [Nat.cast_mul, map_mul, mul_comm]
      · rw [mul_zero]
    rw [he, norm_mul]
    have hm := mark_sum hN hP hκ hκL χ hχ hpos.le hN2 (∏ i, g i) u₀ v₀ (hG g hg) hu huv
    rw [← mark_zero] at hm
    calc
      _ ≤ 1 * ‖∑ p ∈ (P 0).filter (fun p => u₀ ≤ p * ∏ i, g i ∧ p * ∏ i, g i ≤ v₀),
            χ (p : ZMod (N * κ))‖ :=
        mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hm
  calc
    _ ≤ ∑ g ∈ Fintype.piFinset P', ‖∑ p ∈ P 0, (if p * ∏ i, g i ∈ Icc u₀ v₀ then
          χ (((p * ∏ i, g i : ℕ)) : ZMod (N * κ)) else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ g ∈ Fintype.piFinset P', 3 * ((((v₀ / ∏ i, g i) : ℕ) : ℝ) * Real.log N ^ (-A₁)) :=
      Finset.sum_le_sum hinner
    _ = 3 * Real.log N ^ (-A₁) * ∑ g ∈ Fintype.piFinset P', (((v₀ / ∏ i, g i) : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hinj : Set.InjOn (fun g : Fin k' → ℕ => ∏ i, g i) (Fintype.piFinset P') := by
        intro f hf g hg h
        exact prod_inj P' hpr' hdis' (Fintype.mem_piFinset.mp hf) (Fintype.mem_piFinset.mp hg) h
      rw [← Finset.sum_image (f := fun n => ((v₀ / n : ℕ) : ℝ)) hinj]
      refine sum_div_le _ ?_ v₀
      intro h0
      obtain ⟨g, hg, hg0⟩ := mem_image.mp h0
      have := hG g hg
      omega

end Family

end KcMaj

end
end SourcePart001

