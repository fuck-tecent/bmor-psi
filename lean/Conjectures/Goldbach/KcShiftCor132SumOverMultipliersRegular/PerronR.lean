import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.AssembleSigma
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Perron
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeII
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.SigmaPrimes
import Conjectures.Goldbach.KcShiftLem126FirstCoefficientRegularV2
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.RegDefs

/-!
# Regular-shift Theorem 2.3 assembly, Perron step, and Type II bound

Proves:
* `KcShiftReg.thm23R_assemble : SquareRStmt → Prop33RStmt → Prop34RStmt → Thm23RStmt`
* `KcShiftReg.cor62R_of_thm23 : Thm23RStmt → Cor62RStmt` (via `KcShiftLem126FirstCoefficientRegularV2`)
* `KcShiftReg.typeIIR_of_cor62 : Cor62RStmt → TypeIIRStmt`
-/

noncomputable section

open scoped BigOperators
open Finset Complex

namespace KcShiftReg

open KcShiftTII KcShiftTII.HA KcShiftTII.F KcShiftP71 KcShiftP71.T2

/-! ## Structure helpers for `markSetR`, `InAR`, `AsetR`, `VmassR` -/

section StructR

open Classical

private def prR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (a : ℕ) (i : Fin k) : ℕ :=
  ∑ p ∈ a.primeFactors.filter (fun p => p ∈ markSetR x N k lam i), p

private lemma markSetR_disjoint_adm {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam)
    {i j : Fin k} (hij : i ≠ j) :
    Disjoint (markSetR x N k lam i) (markSetR x N k lam j) := by
  rw [markSetR_eq_filter, markSetR_eq_filter]
  exact (KcShiftTII.F.markSet_disjoint (x := x) (N := N) h hij).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma filterR_eq_singleton {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {a : ℕ}
    (ha : InAR x N k lam a) (i : Fin k) :
    a.primeFactors.filter (fun p => p ∈ markSetR x N k lam i) = {prR x N k lam a i} := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (ha.2.2 i)
  rw [hy]
  simp [prR, hy]

private lemma prR_mem_primeFactors {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {a : ℕ}
    (ha : InAR x N k lam a) (i : Fin k) :
    prR x N k lam a i ∈ a.primeFactors := by
  have h := filterR_eq_singleton ha i
  have : prR x N k lam a i ∈ a.primeFactors.filter (fun p => p ∈ markSetR x N k lam i) := by
    rw [h]; exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.mp this).1

private lemma prR_mem_markSetR {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {a : ℕ}
    (ha : InAR x N k lam a) (i : Fin k) :
    prR x N k lam a i ∈ markSetR x N k lam i := by
  have h := filterR_eq_singleton ha i
  have : prR x N k lam a i ∈ a.primeFactors.filter (fun p => p ∈ markSetR x N k lam i) := by
    rw [h]; exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.mp this).2

private lemma prR_injective {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) {a : ℕ}
    (ha : InAR x N k lam a) : Function.Injective (prR x N k lam a) := by
  intro i j hij
  by_contra hne
  have h1 := prR_mem_markSetR ha i
  have h2 := prR_mem_markSetR ha j
  rw [hij] at h1
  exact Finset.disjoint_left.mp (markSetR_disjoint_adm (x := x) (N := N) h hne) h1 h2

private lemma primeFactors_eq_imageR {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam)
    {a : ℕ} (ha : InAR x N k lam a) :
    a.primeFactors = Finset.univ.image (prR x N k lam a) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact prR_mem_primeFactors ha i
  · rw [ha.2.1, Finset.card_image_of_injective _ (prR_injective h ha), Finset.card_univ,
      Fintype.card_fin]

private lemma eq_prod_prR {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) {a : ℕ}
    (ha : InAR x N k lam a) : a = ∏ i : Fin k, prR x N k lam a i := by
  have h1 := Nat.prod_primeFactors_of_squarefree ha.1
  rw [primeFactors_eq_imageR h ha,
    Finset.prod_image (fun i _ j _ hij => prR_injective h ha hij)] at h1
  exact h1.symm

private lemma prRVec_injOn {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) :
    Set.InjOn (fun a => fun i : Fin k => prR x N k lam a i) {a | InAR x N k lam a} := by
  intro a ha b hb hab
  have hab' : ∀ i, prR x N k lam a i = prR x N k lam b i := fun i => congrFun hab i
  rw [eq_prod_prR h ha, eq_prod_prR h hb]
  exact Finset.prod_congr rfl fun i _ => hab' i

private lemma sum_inv_le_VR {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) (S : Finset ℕ)
    (hS : ∀ a ∈ S, InAR x N k lam a) :
    ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤ VmassR x N k lam := by
  have e : ∀ a ∈ S, (1 : ℝ) / (a : ℝ) = ∏ i : Fin k, (1 : ℝ) / (prR x N k lam a i : ℝ) := by
    intro a ha
    conv_lhs => rw [eq_prod_prR h (hS a ha)]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [Finset.sum_congr rfl e]
  unfold VmassR
  rw [Finset.prod_univ_sum]
  have hinj : Set.InjOn (fun a => fun i : Fin k => prR x N k lam a i) (S : Set ℕ) :=
    fun a ha b hb hab => prRVec_injOn h (hS a ha) (hS b hb) hab
  rw [← Finset.sum_image (f := fun y : Fin k → ℕ => ∏ i : Fin k, (1 : ℝ) / (y i : ℝ)) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hy
    rw [Fintype.mem_piFinset]
    intro i
    exact prR_mem_markSetR (hS a haS) i
  · intro y _ _
    exact Finset.prod_nonneg fun i _ => by positivity

private lemma inv_VR_sum_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) :
    ‖(1 / (VmassR x N k lam : ℂ))‖ * ∑ a' ∈ AsetR x N k lam, (1 : ℝ) / (a' : ℝ) ≤ 1 := by
  rcases (AsetR x N k lam).eq_empty_or_nonempty with hA | hA
  · rw [hA, Finset.sum_empty, mul_zero]; exact zero_le_one
  have hmem : ∀ a' ∈ AsetR x N k lam, 1 ≤ a' ∧ InAR x N k lam a' := by
    intro a' ha'
    have h1 := Finset.mem_filter.mp ha'
    exact ⟨(Finset.mem_Icc.mp h1.1).1, h1.2⟩
  have hS := sum_inv_le_VR h (AsetR x N k lam) (fun a' ha' => (hmem a' ha').2)
  have hpos : 0 < ∑ a' ∈ AsetR x N k lam, (1 : ℝ) / (a' : ℝ) := by
    apply Finset.sum_pos _ hA
    intro a' ha'
    have : (1 : ℝ) ≤ a' := by exact_mod_cast (hmem a' ha').1
    positivity
  have hV : 0 < VmassR x N k lam := lt_of_lt_of_le hpos hS
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV, one_div,
    inv_mul_le_iff₀ hV]
  linarith

private lemma inv_VR_card_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) :
    ‖(1 / (VmassR x N k lam : ℂ))‖ * ((AsetR x N k lam).card : ℝ) ≤
      Real.exp (4 * (k : ℝ) * lam k) := by
  rcases (AsetR x N k lam).eq_empty_or_nonempty with hA | hA
  · rw [hA, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
  have hmem : ∀ a' ∈ AsetR x N k lam, 1 ≤ a' ∧ InAR x N k lam a' := by
    intro a' ha'
    have h1 := Finset.mem_filter.mp ha'
    exact ⟨(Finset.mem_Icc.mp h1.1).1, h1.2⟩
  have hInA : ∀ a' ∈ AsetR x N k lam, InA x N k lam a' := fun a' ha' =>
    ((inAR_iff_inA_coprime (fun i j hij => KcShiftTII.F.markSet_disjoint (x := x) (N := N) h hij)
      (hmem a' ha').1).mp (hmem a' ha').2).1
  obtain ⟨a₀, ha₀⟩ := hA
  have hS := sum_inv_le_VR h {a₀} (fun a' ha' => by
    rw [Finset.mem_singleton] at ha'; rw [ha']; exact (hmem a₀ ha₀).2)
  rw [Finset.sum_singleton] at hS
  have ha₀1 : (1 : ℝ) ≤ a₀ := by exact_mod_cast (hmem a₀ ha₀).1
  have hV : 0 < VmassR x N k lam := lt_of_lt_of_le (by positivity) hS
  have hVinv : 1 / VmassR x N k lam ≤ a₀ := by
    rw [div_le_iff₀ hV]
    rw [div_le_iff₀ (by linarith)] at hS
    linarith
  have hE : (a₀ : ℝ) ≤ Real.exp (2 * (k : ℝ) * lam k) := le_exp_top h (hInA a₀ ha₀)
  have hcard : ((AsetR x N k lam).card : ℝ) ≤ Real.exp (2 * (k : ℝ) * lam k) := by
    have hsub : AsetR x N k lam ⊆ Finset.Icc 1 ⌊Real.exp (2 * (k : ℝ) * lam k)⌋₊ := by
      intro a' ha'
      rw [Finset.mem_Icc]
      refine ⟨(hmem a' ha').1, Nat.le_floor (le_exp_top h (hInA a' ha'))⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    calc ((AsetR x N k lam).card : ℝ) ≤ (⌊Real.exp (2 * (k : ℝ) * lam k)⌋₊ : ℝ) := by
          exact_mod_cast h1
      _ ≤ _ := Nat.floor_le (by positivity)
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV]
  calc 1 / VmassR x N k lam * ((AsetR x N k lam).card : ℝ) ≤
        Real.exp (2 * (k : ℝ) * lam k) * Real.exp (2 * (k : ℝ) * lam k) :=
        mul_le_mul (le_trans hVinv hE) hcard (by positivity) (by positivity)
    _ = Real.exp (4 * (k : ℝ) * lam k) := by rw [← Real.exp_add]; ring_nf

end StructR

/-! ## Theorem 2.3 assembly -/

/-- Regular-shift Theorem 2.3 assembled from Cauchy--Schwarz, major arcs, and minor arcs. -/
theorem thm23R_assemble (hsq : SquareRStmt) (hmaj : Prop33RStmt) (hmin : Prop34RStmt) :
    Thm23RStmt := by
  intro θ θ₂ ζ ι ϱ C E t k hPR
  have hPR' := hPR
  obtain ⟨hθ0, hθh, hθ₂0, hθ₂h, hθ₂ζ, hζ1, _, _, _, _, hC, _, _, hk, _, _, _⟩ := hPR'
  have hB36 := (paramHypR_facts hPR).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB₀ : 2 ≤ B0R θ ι C E t k := by linarith
  obtain ⟨x₁, hx₁, hS⟩ := hsq θ θ₂ ζ C (B0R θ ι C E t k) k hθ0 hθh hθ₂0 hθ₂h hθ₂ζ hζ1 hC hB₀ hk
  obtain ⟨C3, hC3, x₃, _, h3⟩ := hmaj θ θ₂ ζ ι ϱ C E t k hPR bump0 cutoff0 isBump_bump0
    isCutoff_cutoff0
  obtain ⟨C4, hC4, x₄, _, h4⟩ := hmin θ θ₂ ζ ι ϱ C E t k hPR bump0 cutoff0 isBump_bump0
    isCutoff_cutoff0
  refine ⟨Real.sqrt 5 * Real.sqrt (C3 + C4), by positivity, max x₁ (max x₃ x₄),
    le_trans hx₁ (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : x₄ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  intro N hN hNbd lam M₁ M₂ a b c₂ d₂ α βc hD hM h hh c hc ς hς hcς
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  set L := Real.log x with hLdef
  set K : ℝ := (C3 + C4) * L ^ (-E) with hK
  have hK0 : 0 ≤ K := by positivity
  have hQ : ∀ j : ℕ, (AYR x N k lam (2 ^ j)).Nonempty →
      QYR x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc (2 ^ j) ≤
        K * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j := by
    intro j hne
    have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have e3 := h3 x hx3 N hN hNbd lam M₁ M₂ a b c₂ d₂ α βc hD hM h hh (2 ^ j) hY1 hne
    have e4 := h4 x hx4 N hN hNbd lam M₁ M₂ a b c₂ d₂ α βc hD h hh (2 ^ j) hY1 hne
    set Q := QYR x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc (2 ^ j)
    set Qm := QmajYR x N k lam bump0 cutoff0 (A0R t) h (Finset.Ioc a b)
      (Finset.Ioc c₂ d₂) α βc (2 ^ j)
    have h1 : Q ≤ ‖((Q : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self Q
    have h2 : ‖((Q : ℝ) : ℂ)‖ ≤ ‖((Q : ℝ) : ℂ) - Qm‖ + ‖Qm‖ := by
      have := norm_add_le (((Q : ℝ) : ℂ) - Qm) Qm
      simpa using this
    push_cast at e3 e4
    have : K * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j =
        C4 * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j * L ^ (-E) +
        C3 * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j * L ^ (-E) := by
      rw [hK]; ring
    rw [this]; linarith
  have hmain := hS x hx1 N hN hNbd lam M₁ M₂ a b c₂ d₂ α βc hD h hh c hc ς hς hcς K hK0 hQ
  refine le_trans hmain (le_of_eq ?_)
  have hsK : Real.sqrt K = Real.sqrt (C3 + C4) * L ^ (-(E / 2)) := by
    rw [hK, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (L ^ (-E)),
      ← Real.rpow_mul hLpos.le]
    congr 2; ring
  rw [hsK]; ring

/-! ## Corollary 6.2 Perron transfer -/

open Classical in
set_option maxHeartbeats 8000000 in
/-- Regular-shift Perron transfer from Theorem 2.3 using `KcShiftLem126FirstCoefficientRegularV2`. -/
theorem cor62R_of_thm23 (hT23 : Thm23RStmt) : Cor62RStmt := by
  intro θ θ₂ ζ ι ϱ C E t k hPR
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ := hT23 θ θ₂ ζ ι ϱ C E t k hPR
  have hPR' := hPR
  obtain ⟨hθ0, hθh, hθ₂0, hθ₂h, hθ₂ζ, hζ1, hζ56, _, _, _, hC, hE, _, hk, _, _, _⟩ := hPR'
  have hfacts := paramHypR_facts hPR
  have hδ : 0 < deltaR θ := hfacts.2.2.1
  have hdVe : deltaR θ < VexpR θ := hfacts.2.2.2.2.2.2.2.2.1
  have hA₀1 : 1 < A0R t := hfacts.2.2.2.2.2.2.2.2.2.2.2.1
  have hEs : 0 < EsR E t := hfacts.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB36 : 36 ≤ B0R θ ι C E t k := hfacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB₀ : 0 < B0R θ ι C E t k := by linarith
  have hA₁ : 0 < EsR E t + 10 * A0R t + 4 * C + 10 := by linarith
  obtain ⟨x₁, hx₁, h126⟩ := Conjectures.Goldbach.KcShiftLem126FirstCoefficientRegularV2
    ζ (A0R t) (deltaR θ) (EsR E t + 10 * A0R t + 4 * C + 10)
    hζ56 hζ1 (by linarith) hδ hA₁
  obtain ⟨L₀, hL₀⟩ := ev_bounds (2 * C + E + 6) (C + E / 2 + 1) (deltaR θ) θ₂ ζ 1 (4 * (k : ℝ))
    (by positivity) hδ hθ₂0 hθ₂ζ (by linarith) (by positivity)
  refine ⟨(2 * C + E + 6 + 4) * C₀ + 1, by positivity, max (max x₀ x₁) (Real.exp L₀),
    le_trans hx₀ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx N hN hNbd hnb lam hfam M₁ M₂ a b hM₁δ hM₂V hX1 hX2 ha hb u v huv βc hβ hβs c hc ς hς hςc
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp L₀ ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₀ hxx₀
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hLL₀ : L₀ ≤ Real.log x := by
    rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨e98, _, eZ, eθ, eexp⟩ := hL₀ (Real.log x) hLL₀
  have hfam' := hfam
  obtain ⟨hlam1, hlamk, hlam7⟩ := hfam'
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9
    linarith
  have hexpL : Real.exp L = x := Real.exp_log hxpos
  have hB₀L : B0R θ ι C E t k ≤ B0R θ ι C E t k * Real.log L :=
    le_mul_of_one_le_right hB₀.le hlogL
  have hadm : Adm k lam := ⟨by linarith, hlam7⟩
  have hS1 : 1 ≤ Sbound k lam := by
    unfold Sbound
    have h1 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := by
      apply Finset.sum_nonneg
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact (lam_pos hadm i hi.1 hi.2).le
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 := div_nonneg h1 h2.le
    linarith
  by_cases hab : a ≤ b
  swap
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]
    have : 0 ≤ ς + 1 / L := by positivity
    have : 0 ≤ Sbound k lam := by linarith
    have : 0 ≤ Real.log L := by linarith
    positivity
  have hxδ : 1 ≤ x ^ (deltaR θ) := Real.one_le_rpow hx1 hδ.le
  have hM₂δ : x ^ (deltaR θ) ≤ (M₂ : ℝ) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hx1 hdVe.le) hM₂V
  have hM₁r : (1 : ℝ) ≤ M₁ := le_trans hxδ hM₁δ
  have hM₂r : (1 : ℝ) ≤ M₂ := le_trans hxδ hM₂δ
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast hM₁r
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast hM₂r
  have hM₁x : (M₁ : ℝ) ≤ x := by nlinarith
  have hN35 : (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) :=
    le_trans hNbd (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hcop : ∀ a' ∈ AsetR x N k lam, ∀ m : ℕ, (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) →
      Nat.Coprime m a' := by
    intro a' ha' m hm
    rcases hm with h1 | h1
    · rw [h1]; exact Nat.coprime_one_left a'
    · have ha'1 : 1 ≤ a' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
      have hAR : InAR x N k lam a' := (Finset.mem_filter.mp ha').2
      have hA : InA x N k lam a' :=
        ((inAR_iff_inA_coprime (fun i j hij => KcShiftTII.F.markSet_disjoint (x := x) (N := N)
          hadm hij) ha'1).mp hAR).1
      apply coprime_of_rough hadm hA
      have : Real.exp (2 * lam k) ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr (by linarith)
      linarith
  set Z : ℝ := 2 * C + E + 6 with hZ
  have hZ4 : 4 ≤ Z := by rw [hZ]; linarith
  set T : ℝ := L ^ Z with hT
  set ℓ : ℝ := L + 10 with hℓ
  set Λ₀ : ℝ := 2 + Real.log (max 1 (T * ℓ)) with hΛ₀
  have hTL : L ≤ T := by
    rw [hT]
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ Z := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hT4 : 4 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hℓ0 : 0 < ℓ := by rw [hℓ]; linarith
  have hTℓ1 : 1 ≤ T * ℓ := by nlinarith
  have hmaxTℓ : max 1 (T * ℓ) = T * ℓ := max_eq_right hTℓ1
  have hlogT : Real.log T = Z * Real.log L := Real.log_rpow hL0 Z
  have hlogℓ : Real.log ℓ ≤ 1 + Real.log L := by
    have h2L : ℓ ≤ 2 * L := by rw [hℓ]; linarith
    have := Real.log_le_log hℓ0 h2L
    rw [Real.log_mul (by norm_num) hL0.ne'] at this
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have hΛ₀le : Λ₀ ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀, hmaxTℓ, Real.log_mul hT0.ne' hℓ0.ne', hlogT]
    nlinarith
  have hΛ₀L : Λ₀ ≤ L := le_trans hΛ₀le eZ
  have hΛ₀0 : 0 ≤ Λ₀ := by
    rw [hΛ₀]
    have := Real.log_nonneg (le_max_left 1 (T * ℓ))
    linarith
  have hTx3 : T ≤ x ^ 3 := by
    rw [hT, Real.rpow_def_of_pos hL0, ← hexpL, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : Z * Real.log L ≤ L := le_trans (by nlinarith) eZ
    push_cast; nlinarith
  have hsqrtT : Real.sqrt T = L ^ (Z / 2) := by
    rw [Real.sqrt_eq_rpow, hT, ← Real.rpow_mul hL0.le]; ring_nf
  have hv0 : ∀ y, 0 ≤ v y := fun y => le_trans (huv y).1.le (huv y).2.1
  have hα : ∀ y, 0 < (⌈u y⌉₊ : ℝ) - 1 / 2 := by
    intro y
    have h1 : 1 ≤ ⌈u y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : (1 : ℝ) ≤ ⌈u y⌉₊ := by exact_mod_cast h1
    linarith
  have hβ0 : ∀ y, 0 < (⌊v y⌋₊ : ℝ) + 1 / 2 := fun y => by positivity
  have hαβ : ∀ y, (⌈u y⌉₊ : ℝ) - 1 / 2 ≤ (⌊v y⌋₊ : ℝ) + 1 / 2 := by
    intro y
    have h1 : ⌈u y⌉₊ ≤ ⌈v y⌉₊ := Nat.ceil_mono (huv y).2.1
    have h2 := Nat.ceil_le_floor_add_one (v y)
    have h3 : (⌈u y⌉₊ : ℝ) ≤ (⌊v y⌋₊ : ℝ) + 1 := by exact_mod_cast le_trans h1 h2
    linarith
  have hℓαβ : ∀ y, Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) - Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) ≤ ℓ := by
    intro y
    have hfl : (⌊v y⌋₊ : ℝ) ≤ 5 * x := le_trans (Nat.floor_le (hv0 y)) (huv y).2.2
    have h1 : Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) ≤ Real.log (6 * x) :=
      Real.log_le_log (hβ0 y) (by linarith)
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
    have h6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num); linarith
    have hc1 : (1 : ℝ) ≤ ⌈u y⌉₊ := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : Real.log (1 / 2) ≤ Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h3 : Real.log (1 / 2) = - Real.log 2 := by rw [one_div, Real.log_inv]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    rw [hℓ]
    linarith
  set ν : ℕ → ℂ := fun m =>
    if (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs
    then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0 with hν
  set Vc : ℂ := 1 / (VmassR x N k lam : ℂ) with hVc
  set F : (ℕ × ℕ) × ℕ → ℂ := fun i => ν i.1.1 * (βc i.1.2 * Vc *
    (if 0 < ((i.1.1 * i.1.2 : ℕ) : ℤ) - N ∧ i.2 ∣ (((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat
      then c ((((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat / i.2) else 0)) with hFdef
  set s := (Finset.Ioc a b ×ˢ (Finset.Ioc M₂ (2 * M₂)).filter
    (fun n => Nat.Coprime n N.natAbs)) ×ˢ AsetR x N k lam with hs
  set B : ℝ := C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * ς with hBdef
  have hLC : 1 ≤ L ^ C := Real.one_le_rpow hL1 hC.le
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    have := Real.rpow_nonneg hL0.le (-(E / 2))
    have : (0 : ℝ) ≤ (M₁ : ℝ) * M₂ := by positivity
    have : 0 ≤ Sbound k lam := by linarith
    exact mul_nonneg (by positivity) hς
  have hLHS := lhs_eq a b M₂ (fun n => Nat.Coprime n N.natAbs) (AsetR x N k lam) ν βc c Vc N u v hv0
  refine le_trans (le_of_eq (congrArg norm hLHS)) ?_
  have hB : ∀ t' : ℝ, |t'| ≤ T → ∀ h : ℕ → ℂ, (∀ y, ‖h y‖ ≤ 1) →
      ‖∑ i ∈ s, h i.2 * F i * ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t' : ℂ))‖ ≤ B := by
    intro t' ht' h hh
    have htx : |t'| ≤ x ^ 3 := le_trans ht' hTx3
    refine le_trans (le_of_eq (congrArg norm (hB_eq a b M₂ (fun n => Nat.Coprime n N.natAbs)
      (AsetR x N k lam) ν βc c h Vc N t'))) ?_
    set αt : ℕ → ℂ := fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t' : ℂ)) else 0
    set βt : ℕ → ℂ := fun n => if Nat.Coprime n N.natAbs then βc n * (n : ℂ) ^ (I * (t' : ℂ)) else 0
    have hdata : TIIDataR x N k lam (B0R θ ι C E t k) θ θ₂ C ζ M₁ M₂ a b M₂ (2 * M₂) αt βt := by
      refine ⟨hfam, hM₁δ, hM₂V, hX1, hX2, ha, hab, hb, le_rfl, by omega, le_rfl, ?_, ?_, ?_, ?_⟩
      · intro m
        dsimp only [αt]
        split_ifs with hm
        · rw [norm_mul, norm_natCpow_le m (by omega) t', mul_one]
          have : ‖ν m‖ ≤ 1 := by simp only [hν]; exact norm_nu_le _ m
          linarith
        · rw [norm_zero]; linarith
      · intro n
        dsimp only [βt]
        split_ifs with hn
        · by_cases hn0 : n = 0
          · rw [hβs n (fun h' => absurd h'.1 (by omega)), zero_mul, norm_zero]; linarith
          · rw [norm_mul, norm_natCpow_le n (by omega) t', mul_one]; exact hβ n
        · rw [norm_zero]; linarith
      · intro m hm
        dsimp only [αt]
        split_ifs with h1
        · have : ν m = 0 := by
            simp only [hν]
            rw [ite_eq_right (fun h2 => hm ⟨by omega, by omega, h2.1, h2.2⟩)]
          rw [this, zero_mul]
        · rfl
      · intro n hn
        dsimp only [βt]
        split_ifs with h1
        · have hβ0' : βc n = 0 := hβs n (fun h2 => hn ⟨h2.1, h2.2.1, h2.2.2.2, h2.2.2.1⟩)
          rw [hβ0', zero_mul]
        · rfl
    have hcond : CondMStarR x N (A0R t) (EsR E t + 10 * A0R t + 4 * C + 10) M₁ αt := by
      intro q _ ξ hq u' v' hu' hv' τ hτ
      have key := h126 x hxx₁ N hN hN35 hnb M₁ hM₁δ hM₁x (max u' a) (min v' b)
        (le_max_of_le_left hu') (min_le_of_left_le hv') 0 le_rfl zero_le_one t' htx q ξ hq τ hτ
      rw [← hLdef] at key
      refine le_trans (le_of_eq (congrArg norm ?_)) key
      have hset : Finset.Ioc (max u' a) (min v' b) =
          (Finset.Ioc u' v').filter (fun m => a < m ∧ m ≤ b) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_filter, max_lt_iff, le_min_iff]; omega
      rw [hset, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_Ioc] at hm
      dsimp only [αt]
      by_cases habm : a < m ∧ m ≤ b
      · rw [ite_eq_left habm, ite_eq_left habm]
        have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        rw [Real.rpow_zero, Complex.ofReal_one, mul_one]
        have hexp : (-((0 : ℝ) : ℂ) + I * ((t' + τ : ℝ) : ℂ)) =
            I * (t' : ℂ) + I * (τ : ℂ) := by push_cast; ring
        rw [hexp, Complex.cpow_add _ _ hm0]
        simp only [hν]
        by_cases hr : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) <;>
          by_cases hc' : Nat.Coprime m N.natAbs <;> (simp [hr, hc']; try ring)
      · rw [ite_eq_right habm, ite_eq_right habm]; ring
    exact hmain x hxx₀ N hN hNbd lam M₁ M₂ a b M₂ (2 * M₂) αt βt hdata hcond h hh c hc ς hς hςc
  have hmem : ∀ i ∈ s, a < i.1.1 ∧ i.1.1 ≤ b ∧ M₂ < i.1.2 ∧ i.1.2 ≤ 2 * M₂ := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2.1.1, hi.1.2.1.2⟩
  have hvpos : ∀ i ∈ s, 0 < (fun i : (ℕ × ℕ) × ℕ => i.1.1 * i.1.2) i := by
    intro i hi
    obtain ⟨h1, -, h3, -⟩ := hmem i hi
    exact Nat.mul_pos (by omega) (by omega)
  have hPW := perron_weighted s (fun i => i.1.1 * i.1.2) (fun i => i.2) F
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hαβ ℓ hℓ0 hℓαβ
    hvpos (fun i _ => half_ne_sub _ _) (fun i _ => half_ne_add _ _) T B hT0 hB
  refine le_trans hPW ?_
  have hF : ∀ i ∈ s, ‖F i‖ ≤ if Nat.Coprime i.1.1 i.2 ∧
      (i.2 : ℤ) ∣ ((i.1.1 * i.1.2 : ℕ) : ℤ) - N then L ^ C * ‖Vc‖ else 0 := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩, hnP⟩, ha'⟩ := hi
    simp only [hFdef]
    have hW0 : 0 ≤ L ^ C * ‖Vc‖ := by positivity
    by_cases hνm : (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs
    · by_cases hQ : 0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat
      · have hdv : (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := by
          have e := Int.toNat_of_nonneg hQ.1.le
          rw [← e]; exact Int.natCast_dvd_natCast.mpr hQ.2
        rw [ite_eq_left hQ, ite_eq_left ⟨hcop a' ha' m hνm.1, hdv⟩, norm_mul, norm_mul, norm_mul]
        have h1 : ‖ν m‖ ≤ 1 := by simp only [hν]; exact norm_nu_le _ m
        have h2 := hβ n
        have h3 := hc ((((m * n : ℕ) : ℤ) - N).toNat / a')
        have h4 : 0 ≤ ‖Vc‖ := norm_nonneg _
        calc ‖ν m‖ * (‖βc n‖ * ‖Vc‖ * ‖c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖) ≤
            1 * (L ^ C * ‖Vc‖ * 1) := by
              apply mul_le_mul h1 _ (by positivity) zero_le_one
              apply mul_le_mul (mul_le_mul_of_nonneg_right h2 h4) h3 (norm_nonneg _)
              positivity
          _ = L ^ C * ‖Vc‖ := by ring
      · rw [ite_eq_right hQ, mul_zero, mul_zero, norm_zero]
        split_ifs
        · exact hW0
        · exact le_rfl
    · have : ν m = 0 := by simp only [hν]; rw [ite_eq_right hνm]
      rw [this, zero_mul, norm_zero]
      split_ifs
      · exact hW0
      · exact le_rfl
  have hApos : ∀ a' ∈ AsetR x N k lam, 0 < a' := by
    intro a' ha'
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1
    omega
  have hErr := err_total M₁ M₂ a b hM₁1 ha hb N
    ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs)) (AsetR x N k lam)
    (Finset.filter_subset _ _) hApos F (L ^ C * ‖Vc‖) (by positivity) hF T Λ₀ hT4 hΛ₀0
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hβ0
  refine le_trans (add_le_add le_rfl hErr) ?_
  have hsum : ∑ a' ∈ AsetR x N k lam, (((M₁ : ℝ) * M₂) *
      (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' + M₁ * (1 / Real.sqrt T + 2 * Λ₀)) =
      ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) *
        ∑ a' ∈ AsetR x N k lam, (1 : ℝ) / a' +
      ((AsetR x N k lam).card : ℝ) * (M₁ * (1 / Real.sqrt T + 2 * Λ₀)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro a' _; ring
  rw [hsum]
  have hW1 := inv_VR_sum_le (x := x) (N := N) hadm
  have hW2 := inv_VR_card_le (x := x) (N := N) hadm
  have hsTpos : 0 < L ^ (Z / 2) := Real.rpow_pos_of_pos hL0 _
  have hsT1 : 1 ≤ L ^ (Z / 2) := Real.one_le_rpow hL1 (by positivity)
  set K1 : ℝ := 1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T) with hK1
  set K2 : ℝ := 1 / Real.sqrt T + 2 * Λ₀ with hK2
  have hK1le : K1 ≤ 49 * L / L ^ (Z / 2) := by
    rw [hK1, hsqrtT]
    have : 1 + 48 * Λ₀ ≤ 49 * L := by linarith
    calc 1 / L ^ (Z / 2) + 48 * Λ₀ * (1 / L ^ (Z / 2)) = (1 + 48 * Λ₀) / L ^ (Z / 2) := by ring
      _ ≤ 49 * L / L ^ (Z / 2) := by gcongr
  have hK2le : K2 ≤ 3 * L := by
    rw [hK2, hsqrtT]
    have : 1 / L ^ (Z / 2) ≤ 1 := by rw [div_le_one hsTpos]; exact hsT1
    linarith
  have hK1pos : 0 ≤ K1 := by rw [hK1]; positivity
  have hK2pos : 0 ≤ K2 := by rw [hK2]; positivity
  set X : ℝ := (M₁ : ℝ) * M₂ with hX
  have hX0 : 0 ≤ X := by positivity
  have hM₁0 : (0 : ℝ) ≤ M₁ := by positivity
  set R : ℝ := L ^ (-(E / 2)) with hRdef
  have hR0 : 0 < R := Real.rpow_pos_of_pos hL0 _
  have hLC0 : 0 ≤ L ^ C := by positivity
  have hE1 : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ AsetR x N k lam, (1 : ℝ) / a' +
      ((AsetR x N k lam).card : ℝ) * (M₁ * K2)) ≤
      L ^ C * (X * K1 * 1) + L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) := by
    have e : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ AsetR x N k lam, (1 : ℝ) / a' +
        ((AsetR x N k lam).card : ℝ) * (M₁ * K2)) =
        L ^ C * (X * K1 * (‖Vc‖ * ∑ a' ∈ AsetR x N k lam, (1 : ℝ) / a')) +
        L ^ C * ((‖Vc‖ * ((AsetR x N k lam).card : ℝ)) * (M₁ * K2)) := by ring
    rw [e]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW1 (mul_nonneg hX0 hK1pos)) hLC0)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW2 (mul_nonneg hM₁0 hK2pos)) hLC0)
  have hpow1 : L ^ C * L * L * L = R * L ^ (Z / 2) := by
    rw [hRdef, ← Real.rpow_add hL0]
    have e1 : L ^ C * L * L * L = L ^ (C + 1 + 1 + 1) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    rw [e1]; congr 1; rw [hZ]; ring
  have hq : L ^ C * L / L ^ (Z / 2) = R / (L * L) := by
    rw [div_eq_div_iff hsTpos.ne' (by positivity), ← hpow1]; ring
  have hT1 : L ^ C * (X * K1 * 1) ≤ X * R / (2 * L) := by
    calc L ^ C * (X * K1 * 1) ≤ L ^ C * (X * (49 * L / L ^ (Z / 2))) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK1le hX0) hLC0
      _ = 49 * X * (L ^ C * L / L ^ (Z / 2)) := by ring
      _ = 49 * X * (R / (L * L)) := by rw [hq]
      _ = X * R / L * (49 / L) := by field_simp
      _ ≤ X * R / L * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ hL0]; linarith
      _ = X * R / (2 * L) := by field_simp
  have hexpk : Real.exp (4 * (k : ℝ) * lam k) ≤ Real.exp (4 * (k : ℝ) * L ^ θ₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlamk (by positivity))
  have hM₁exp : (M₁ : ℝ) * Real.exp (deltaR θ * L) ≤ X := by
    have h1 : x ^ (deltaR θ) = Real.exp (deltaR θ * L) := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
    rw [hX, ← h1]
    exact mul_le_mul_of_nonneg_left hM₂δ hM₁0
  have hq2 : 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) ≤ Real.exp (deltaR θ * L) * R := by
    have e1 : L ^ (C + E / 2 + 1 + 1) = (L ^ C * L * L) * L ^ (E / 2) := by
      rw [show C + E / 2 + 1 + 1 = (C + 1 + 1) + E / 2 by ring, Real.rpow_add hL0,
        Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    have e2 : L ^ (E / 2) * R = 1 := by
      rw [hRdef, ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
    have h3 := mul_le_mul_of_nonneg_right eexp hR0.le
    rw [e1] at h3
    calc 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) =
        6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R := by
          rw [show 6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R =
            6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * (L ^ (E / 2) * R) by ring, e2,
            mul_one]
      _ ≤ Real.exp (deltaR θ * L) * R := h3
  have hT2 : L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤ X * R / (2 * L) := by
    calc L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤
        L ^ C * (Real.exp (4 * (k : ℝ) * L ^ θ₂) * (M₁ * (3 * L))) := by
          apply mul_le_mul_of_nonneg_left _ hLC0
          exact mul_le_mul hexpk (mul_le_mul_of_nonneg_left hK2le hM₁0) (by positivity)
            (by positivity)
      _ = (6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂)) * M₁ / (2 * L) := by
          field_simp; ring
      _ ≤ (Real.exp (deltaR θ * L) * R) * M₁ / (2 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hq2 hM₁0
      _ = ((M₁ : ℝ) * Real.exp (deltaR θ * L)) * R / (2 * L) := by ring
      _ ≤ X * R / (2 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hM₁exp hR0.le
  have hΛ1 : 1 + Real.log (max 1 (T * ℓ)) ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀] at hΛ₀le; linarith only [hΛ₀le]
  have hSL : 1 ≤ Sbound k lam * Real.log L :=
    le_trans (by norm_num : (1 : ℝ) ≤ 1 * 1)
      (mul_le_mul hS1 hlogL zero_le_one (by linarith only [hS1]))
  have hXR : X * R ≤ Sbound k lam * X * R * Real.log L := by
    have h0 : 0 ≤ X * R := mul_nonneg hX0 hR0.le
    calc X * R = (X * R) * 1 := (mul_one _).symm
      _ ≤ (X * R) * (Sbound k lam * Real.log L) := mul_le_mul_of_nonneg_left hSL h0
      _ = Sbound k lam * X * R * Real.log L := by ring
  calc (1 + Real.log (max 1 (T * ℓ))) * B + L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ AsetR x N k lam,
        (1 : ℝ) / a' + ((AsetR x N k lam).card : ℝ) * (M₁ * K2)) ≤
      (Z + 4) * Real.log L * B + (X * R / (2 * L) + X * R / (2 * L)) :=
        (add_le_add (mul_le_mul_of_nonneg_right hΛ1 hB0) (le_trans hE1 (add_le_add hT1 hT2)))
    _ ≤ ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L := by
        have hS0 : 0 ≤ Sbound k lam := by linarith only [hS1]
        have hl0 : (0 : ℝ) ≤ Real.log L := by linarith only [hlogL]
        have hiL : (0 : ℝ) ≤ 1 / L := by positivity
        have n1 : 0 ≤ (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (by linarith only [hZ4]) hC₀.le) hS0) hX0) hR0.le) hiL) hl0
        have n2 : 0 ≤ Sbound k lam * X * R * ς * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hS0 hX0) hR0.le) hς) hl0
        have h2 : X * R / (2 * L) + X * R / (2 * L) = X * R * (1 / L) := by field_simp; ring
        have hXR' := mul_le_mul_of_nonneg_right hXR hiL
        have expand : ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L =
            (Z + 4) * Real.log L * (C₀ * Sbound k lam * X * R * ς) +
            (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L +
            Sbound k lam * X * R * ς * Real.log L +
            Sbound k lam * X * R * Real.log L * (1 / L) := by ring
        rw [hBdef, expand, h2]
        linarith only [hXR', n1, n2]

/-! ## Type II part of Proposition 7.1 -/

section TypeIIRHelpers

open Classical

private lemma markSetR_eq_71R {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ}
    (hF : Family x k lam B θ₂) (hB : 0 < B) (hL : 1 < Real.log x)
    (h5 : Real.exp (2 * lam k) ≤ 5 * x) (i : Fin k) :
    markSetR x N k lam i = markSet71R N k lam i := by
  have hik : lam ((i : ℕ) + 1) ≤ lam k :=
    HA.lam_mono hF hB hL _ _ (by omega) (by omega) le_rfl
  have hexp : Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp (2 * lam k) :=
    Real.exp_le_exp.mpr (by linarith)
  ext ℓ
  simp only [markSetR, markSet71R, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, hp, hlo, hhi, hnd⟩
    refine ⟨⟨h1, ?_⟩, hp, hlo, hhi, hnd⟩
    have : (ℓ : ℝ) ≤ (Nat.ceil (Real.exp (2 * lam k)) : ℝ) :=
      le_trans (le_trans hhi hexp) (Nat.le_ceil _)
    exact_mod_cast this
  · rintro ⟨⟨h1, _⟩, hp, hlo, hhi, hnd⟩
    refine ⟨⟨h1, ?_⟩, hp, hlo, hhi, hnd⟩
    have : ℓ ≤ Nat.floor (5 * x) := Nat.le_floor (le_trans (le_trans hhi hexp) h5)
    omega

private lemma VmassR_eq_71R {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ}
    (hF : Family x k lam B θ₂) (hB : 0 < B) (hL : 1 < Real.log x)
    (h5 : Real.exp (2 * lam k) ≤ 5 * x) :
    VmassR x N k lam = Vmass71R N k lam := by
  unfold VmassR Vmass71R
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [markSetR_eq_71R hF hB hL h5 i]

private lemma InAR_iff_71R {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ}
    (hF : Family x k lam B θ₂) (hB : 0 < B) (hL : 1 < Real.log x)
    (h5 : Real.exp (2 * lam k) ≤ 5 * x) (a : ℕ) :
    InAR x N k lam a ↔ InA71R N k lam a := by
  have hfe : ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ markSetR x N k lam i)).card =
      (a.primeFactors.filter (fun ℓ => ℓ ∈ markSet71R N k lam i)).card := by
    intro i
    congr 1
    ext ℓ
    simp only [Finset.mem_filter, markSetR_eq_71R hF hB hL h5 i]
  unfold InAR InA71R
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun i => by rw [← hfe i]; exact h3 i⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun i => by rw [hfe i]; exact h3 i⟩

private lemma AsetR_eq_71R {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ}
    (hF : Family x k lam B θ₂) (hB : 0 < B) (hL : 1 < Real.log x) (hk : 1 ≤ k)
    (h5 : Real.exp (2 * lam k) ≤ 5 * x)
    (h5' : Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ 5 * x) :
    AsetR x N k lam = Aset71R N k lam := by
  ext a
  simp only [AsetR, Aset71R, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, hAR⟩
    have hA : InA x N k lam a :=
      ((inAR_iff_inA_coprime (fun i j hij => HA.markSet_disjoint hF hB hL hij) h1).mp hAR).1
    have hb := (InA_exp_bounds hF hB hL hk hA).2
    refine ⟨⟨h1, ?_⟩, (InAR_iff_71R (N := N) hF hB hL h5 a).mp hAR⟩
    have : (a : ℝ) ≤ (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)) : ℝ) :=
      le_trans hb (Nat.le_ceil _)
    exact_mod_cast this
  · rintro ⟨⟨h1, _⟩, hA71⟩
    have hAR := (InAR_iff_71R (N := N) hF hB hL h5 a).mpr hA71
    have hA : InA x N k lam a :=
      ((inAR_iff_inA_coprime (fun i j hij => HA.markSet_disjoint hF hB hL hij) h1).mp hAR).1
    have hb := (InA_exp_bounds hF hB hL hk hA).2
    refine ⟨⟨h1, ?_⟩, hAR⟩
    have : a ≤ Nat.floor (5 * x) := Nat.le_floor (le_trans hb h5')
    omega

private lemma F71R_zero_of_lt {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ} {u v : ℕ → ℝ}
    (hWJ : WJ71R x N k lam W u v) {n : ℕ} (hn : x < (n : ℝ)) :
    F71R x N k lam W u v n = 0 := by
  unfold F71R
  rw [Finset.sum_eq_zero, mul_zero]
  intro a ha
  refine Finset.sum_eq_zero fun q _ => ite_eq_right ?_
  rintro ⟨_, _, _, h⟩
  have := (hWJ.2.2 a ha).2.2
  linarith

private lemma F71R_zero_of_small {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ} {u v : ℕ → ℝ}
    (hWJ : WJ71R x N k lam W u v) {n : ℕ} (hn : (n : ℝ) < 4 * x ^ (3 / 4 : ℝ)) :
    F71R x N k lam W u v n = 0 := by
  unfold F71R
  rw [Finset.sum_eq_zero, mul_zero]
  intro a ha
  refine Finset.sum_eq_zero fun q _ => ite_eq_right ?_
  rintro ⟨_, _, h, _⟩
  have := (hWJ.2.2 a ha).1
  linarith

private lemma F71R_cplx {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ} {u v u' v' : ℕ → ℝ}
    (hWJ : WJ71R x N k lam W u v) (hAset : AsetR x N k lam = Aset71R N k lam)
    (hV : VmassR x N k lam = Vmass71R N k lam)
    (hu' : ∀ a ∈ Aset71R N k lam, u' a = u a) (hv' : ∀ a ∈ Aset71R N k lam, v' a = v a) (n : ℕ) :
    ((F71R x N k lam W u v n : ℝ) : ℂ) = (1 / (VmassR x N k lam : ℂ)) *
      ∑ a' ∈ (AsetR x N k lam).filter (fun a' => 0 < (n : ℤ) - N ∧
          a' ∣ ((n : ℤ) - N).toNat ∧ u' a' ≤ (n : ℝ) ∧ (n : ℝ) ≤ v' a'),
        cP W (((n : ℤ) - N).toNat / a') := by
  unfold F71R
  rw [hV, hAset, Finset.sum_filter]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  rw [← Complex.ofReal_sum, sum_q_eq a n ha1 (fun _ h => le_trans h (hWJ.2.2 a ha).2.2),
    hu' a ha, hv' a ha]
  unfold cP
  split_ifs <;> simp

private lemma F71R_coprime {x θ θ₂ B : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ}
    {u v : ℕ → ℝ} (hx : 1 ≤ x) (hθh : θ < 1 / 2) (hNbd : (N.natAbs : ℝ) ≤ x ^ θ)
    (hF : Family x k lam B θ₂) (hB : 0 < B) (hL : 1 < Real.log x) (hk : 1 ≤ k)
    (hAset : AsetR x N k lam = Aset71R N k lam) (hWJ : WJ71R x N k lam W u v)
    (ha_le : ∀ a ∈ Aset71R N k lam, (a : ℝ) ≤ x ^ (deltaR θ / 4))
    {n : ℕ} (hFn : F71R x N k lam W u v n ≠ 0) :
    Nat.Coprime n N.natAbs := by
  unfold F71R at hFn
  obtain ⟨a, ha, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hFn)
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hc : Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a := by
    by_contra h
    exact hq (ite_eq_right h)
  have haR : a ∈ AsetR x N k lam := hAset ▸ ha
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp haR).1).1
  have hAR : InAR x N k lam a := (Finset.mem_filter.mp haR).2
  have ha_cop : Nat.Coprime a N.natAbs :=
    coprime_of_inAR (fun i j hij => markSetR_disjoint hF hB hL hij) hAR ha1
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set p := (Nat.gcd n N.natAbs).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpn : p ∣ n := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hpN : p ∣ N.natAbs := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  have hpN_z : (p : ℤ) ∣ N := Int.natCast_dvd.mpr hpN
  have hpaq_z : (p : ℤ) ∣ ((a * q : ℕ) : ℤ) := by
    push_cast
    rw [hc.2.1]
    exact dvd_sub (Int.natCast_dvd_natCast.mpr hpn) hpN_z
  have hpaq : p ∣ a * q := Int.natCast_dvd_natCast.mp hpaq_z
  have hpa : ¬ p ∣ a := by
    intro hd
    have h1 := Nat.dvd_gcd hd hpN
    rw [ha_cop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hpq : p ∣ q := (hp.dvd_mul.mp hpaq).resolve_left hpa
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hc.1).mp hpq
  have hNpos : 0 < N.natAbs := by
    rcases Nat.eq_zero_or_pos N.natAbs with h0 | h0
    · rw [h0] at hne
      have : (Nat.gcd n 0) = n := Nat.gcd_zero_right n
      have hx34 : 0 < 4 * x ^ (3 / 4 : ℝ) := by positivity
      have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le hx34 (le_trans (hWJ.2.2 a ha).1 hc.2.2.1)
      have hN0 : N = 0 := Int.natAbs_eq_zero.mp h0
      have : (a : ℤ) * (q : ℤ) = (n : ℤ) := by rw [hc.2.1, hN0, sub_zero]
      have hnaq : n = a * q := by exact_mod_cast this.symm
      -- `N = 0` contradicts `ha_cop` since `a ≥ 2` (`k ≥ 1`)
      have ha2 : 2 ≤ a := by
        by_contra h2
        have hcard := hAR.2.1
        interval_cases a
        simp at hcard; omega
      rw [h0, Nat.coprime_zero_right] at ha_cop
      omega
    · exact h0
  have hqle : (q : ℝ) ≤ x ^ θ := by
    have h1 : q ≤ N.natAbs := heq ▸ Nat.le_of_dvd hNpos hpN
    exact le_trans (by exact_mod_cast h1) hNbd
  have hale := ha_le a ha
  have hx0 : 0 < x := by linarith
  have haq_up : (a : ℝ) * (q : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
    calc (a : ℝ) * (q : ℝ) ≤ x ^ (deltaR θ / 4) * x ^ θ :=
          mul_le_mul hale hqle (Nat.cast_nonneg _) (by positivity)
      _ = x ^ (deltaR θ / 4 + θ) := (Real.rpow_add hx0 _ _).symm
      _ ≤ x ^ (3 / 4 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hx
          unfold deltaR m0R; linarith
  have haq_eq : (a : ℝ) * (q : ℝ) = (n : ℝ) - (N : ℝ) := by
    have h := congr_arg (Int.cast (R := ℝ)) hc.2.1
    push_cast at h
    exact h
  have hNle : (N : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
    have h1 : (N : ℝ) ≤ (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]; exact le_abs_self _
    have h2 : x ^ θ ≤ x ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    linarith
  have hu := (hWJ.2.2 a ha).1
  have hx34pos : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  linarith

private lemma F71R_nonneg_and_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ}
    {u v : ℕ → ℝ} (hadm : Adm k lam) (hWJ : WJ71R x N k lam W u v)
    (hAset : AsetR x N k lam = Aset71R N k lam) (hV : VmassR x N k lam = Vmass71R N k lam)
    (n : ℕ) :
    0 ≤ F71R x N k lam W u v n ∧ F71R x N k lam W u v n ≤ Real.exp (4 * (k : ℝ) * lam k) := by
  have hV0 : 0 ≤ Vmass71R N k lam := by
    unfold Vmass71R
    exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hsum_nn : 0 ≤ ∑ a ∈ Aset71R N k lam, ∑ q ∈ rng x N,
      if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
      then W (q : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun q _ => by
      split_ifs
      · exact (hWJ.1 _).1
      · exact le_rfl
  refine ⟨mul_nonneg (by positivity) hsum_nn, ?_⟩
  have hinner : ∀ a ∈ Aset71R N k lam,
      (∑ q ∈ rng x N,
        if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
        then W (q : ℝ) else 0) ≤ 1 := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    rw [sum_q_eq a n ha1 (fun _ h => le_trans h (hWJ.2.2 a ha).2.2)]
    split_ifs
    · exact (hWJ.1 _).2
    · exact zero_le_one
    · exact zero_le_one
  have hsum_le : (∑ a ∈ Aset71R N k lam, ∑ q ∈ rng x N,
      if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
      then W (q : ℝ) else 0) ≤ ((AsetR x N k lam).card : ℝ) := by
    rw [hAset]
    calc _ ≤ ∑ _a ∈ Aset71R N k lam, (1 : ℝ) := Finset.sum_le_sum hinner
      _ = ((Aset71R N k lam).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold F71R
  rw [← hV]
  have hinv_eq : (1 / VmassR x N k lam) = ‖(1 / (VmassR x N k lam : ℂ))‖ := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hV ▸ hV0)]
  calc (1 / VmassR x N k lam) * ∑ a ∈ Aset71R N k lam, ∑ q ∈ rng x N,
        (if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
          then W (q : ℝ) else 0)
      ≤ (1 / VmassR x N k lam) * ((AsetR x N k lam).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one (hV ▸ hV0))
    _ = ‖(1 / (VmassR x N k lam : ℂ))‖ * ((AsetR x N k lam).card : ℝ) := by rw [hinv_eq]
    _ ≤ Real.exp (4 * (k : ℝ) * lam k) := inv_VR_card_le hadm

private lemma double_le_two (c₁ c₂ A : ℝ) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hA : 1 ≤ A) (I : ℕ) :
    ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range I,
      (if (c₁ * 2 ^ i) * (c₂ * 2 ^ j) ≤ A then (c₁ * 2 ^ i) * (c₂ * 2 ^ j) else 0) ≤
      2 * A * (2 * Real.log A + 1) := by
  have hinner : ∀ i, ∑ j ∈ Finset.range I,
      (if (c₁ * 2 ^ i) * (c₂ * 2 ^ j) ≤ A then (c₁ * 2 ^ i) * (c₂ * 2 ^ j) else 0) ≤
      if (2 : ℝ) ^ i ≤ A then 2 * A else 0 := by
    intro i
    split_ifs with hi
    · have := geom_le (c₁ * 2 ^ i * c₂) A (by positivity) (by linarith) I
      refine le_trans (le_of_eq ?_) this
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show c₁ * 2 ^ i * (c₂ * 2 ^ j) = c₁ * 2 ^ i * c₂ * 2 ^ j by ring]
    · refine le_of_eq (Finset.sum_eq_zero fun j _ => ite_eq_right ?_)
      intro h
      apply hi
      have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have h2 : (0 : ℝ) < 2 ^ i := by positivity
      have h3 : 1 ≤ c₂ * 2 ^ j := by nlinarith
      have h4 : (2 : ℝ) ^ i ≤ c₁ * 2 ^ i := by nlinarith
      have h5 : c₁ * 2 ^ i ≤ (c₁ * 2 ^ i) * (c₂ * 2 ^ j) :=
        le_mul_of_one_le_right (by positivity) h3
      linarith
  calc _ ≤ ∑ i ∈ Finset.range I, (if (2 : ℝ) ^ i ≤ A then 2 * A else 0) :=
        Finset.sum_le_sum fun i _ => hinner i
    _ = (((Finset.range I).filter (fun i => (2 : ℝ) ^ i ≤ A)).card : ℝ) * (2 * A) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.log A + 1) * (2 * A) :=
        mul_le_mul_of_nonneg_right (count_le A hA I) (by linarith)
    _ = 2 * A * (2 * Real.log A + 1) := by ring

private lemma block_eqR {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ} {u v u' v' : ℕ → ℝ}
    (hx0 : 0 ≤ x) (hWJ : WJ71R x N k lam W u v)
    (hAset : AsetR x N k lam = Aset71R N k lam)
    (hV : VmassR x N k lam = Vmass71R N k lam)
    (hu' : ∀ a ∈ Aset71R N k lam, u' a = u a) (hv' : ∀ a ∈ Aset71R N k lam, v' a = v a)
    (hFcop : ∀ n : ℕ, F71R x N k lam W u v n ≠ 0 → Nat.Coprime n N.natAbs)
    {z Vc L C : ℝ} (M₂ a b : ℕ) :
    (∑ m ∈ Finset.Ioc a b,
      (if (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs
        then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
        betaR x N z Vc L C M₂ n * (1 / (VmassR x N k lam : ℂ)) *
          ∑ a' ∈ (AsetR x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
              a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧ u' a' ≤ ((m * n : ℕ) : ℝ) ∧
              ((m * n : ℕ) : ℝ) ≤ v' a'),
            cP W ((((m * n : ℕ) : ℤ) - N).toNat / a')) =
      ((L ^ (C - 1) * ∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
        nuz z d * cV Vc r * Rz z r * F71R x N k lam W u v (d * r) : ℝ) : ℂ) := by
  have hRHS : ((L ^ (C - 1) * ∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
        nuz z d * cV Vc r * Rz z r * F71R x N k lam W u v (d * r) : ℝ) : ℂ) =
      ∑ m ∈ Finset.Ioc a b, ((nuz z m : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        ((L ^ (C - 1) * (cV Vc n * Rz z n * F71R x N k lam W u v (m * n)) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hRHS]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
  by_cases hmc : Nat.Coprime m N.natAbs
  · have hν : (if (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs
        then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) = ((nuz z m : ℝ) : ℂ) := by
      unfold nuz Rz
      by_cases hr : m = 1 ∨ z < (m.minFac : ℝ) <;> simp [hr, hmc]
    rw [hν, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    by_cases hnc : Nat.Coprime n N.natAbs
    · rw [ite_eq_left hnc]
      by_cases hr : (n = 1 ∨ z < (n.minFac : ℝ)) ∧ n ≤ Nat.floor x
      · have hb : betaR x N z Vc L C M₂ n = ((L ^ (C - 1) * cV Vc n : ℝ) : ℂ) := by
          unfold betaR; rw [ite_eq_left ⟨hn1, hn2, hnc, hr.1, hr.2⟩]
        have hRz : Rz z n = 1 := by unfold Rz; rw [ite_eq_left hr.1]
        rw [hb, hRz, mul_assoc, ← F71R_cplx hWJ hAset hV hu' hv' (m * n)]
        push_cast; ring
      · have hb : betaR x N z Vc L C M₂ n = 0 := by
          unfold betaR; rw [ite_eq_right]; intro h; exact hr ⟨h.2.2.2.1, h.2.2.2.2⟩
        have hR0 : cV Vc n * Rz z n * F71R x N k lam W u v (m * n) = 0 := by
          by_cases hro : n = 1 ∨ z < (n.minFac : ℝ)
          · have hgt : Nat.floor x < n := by by_contra h; exact hr ⟨hro, by omega⟩
            have hxn : x < (n : ℝ) := (Nat.floor_lt hx0).mp hgt
            have hmn : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
              push_cast
              exact le_mul_of_one_le_left (Nat.cast_nonneg n) (by exact_mod_cast hm1)
            rw [F71R_zero_of_lt hWJ (lt_of_lt_of_le hxn hmn), mul_zero]
          · have : Rz z n = 0 := by unfold Rz; rw [ite_eq_right hro]
            rw [this, mul_zero, zero_mul]
        rw [hR0, mul_zero, Complex.ofReal_zero, hb, zero_mul, zero_mul]
    · rw [ite_eq_right hnc]
      have hF0 : F71R x N k lam W u v (m * n) = 0 := by
        by_contra hne
        exact hnc (Nat.coprime_mul_iff_left.mp (hFcop (m * n) hne)).2
      rw [hF0, mul_zero, mul_zero, Complex.ofReal_zero]
  · rw [ite_eq_right (fun h => hmc h.2), zero_mul]
    symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun n _ => ?_)
    have hF0 : F71R x N k lam W u v (m * n) = 0 := by
      by_contra hne
      exact hmc (Nat.coprime_mul_iff_left.mp (hFcop (m * n) hne)).1
    rw [hF0, mul_zero, mul_zero, Complex.ofReal_zero]

end TypeIIRHelpers

set_option maxHeartbeats 4000000 in
/-- Regular-shift Type II part of Proposition 7.1 from `Cor62RStmt`. -/
theorem typeIIR_of_cor62 (hC62 : Cor62RStmt) : TypeIIRStmt := by
  classical
  intro θ θ₂ ζ ι ϱ C E t k hPR
  have hPR' := hPR
  obtain ⟨hθ0, hθh, hθ₂0, hθ₂h, hθ₂ζ, hζ1, hζ56, _, _, _, hC, hE, _, hk, _, _, _⟩ := hPR'
  have hfacts := paramHypR_facts hPR
  have hδ : 0 < deltaR θ := hfacts.2.2.1
  have hδ16 : deltaR θ < 1 / 16 := hfacts.2.2.2.1
  have hdVe : deltaR θ < VexpR θ := hfacts.2.2.2.2.2.2.2.2.1
  have hVe_lt : VexpR θ < 1 / 2 := by
    have := hfacts.2.2.2.2.2.2.2.1
    linarith
  have hB36 : 36 ≤ B0R θ ι C E t k := hfacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBp : 0 < B0R θ ι C E t k := by linarith
  obtain ⟨C₀, hC₀, x₀, _, hmain⟩ := hC62 θ θ₂ ζ ι ϱ C E t k hPR
  obtain ⟨x₁, hx₁, hx₁'⟩ := x_large_reg (θ := θ) (θ₂ := θ₂) (ζ := ζ) (k := k)
    hθ0 hθh hθ₂0 hθ₂h hθ₂ζ hk
  obtain ⟨x₂, _, hsig'⟩ := KcShiftP71.sigma_primes
  obtain ⟨L₃, hL₃⟩ := ev_bounds 1 (C + E / 2) (deltaR θ) θ₂ ζ 1 (4 * (k : ℝ))
    zero_le_one hδ hθ₂0 hθ₂ζ (by linarith) (by positivity)
  refine ⟨18 * C₀ + 2, by positivity, max (max x₀ x₁) (max x₂ (Real.exp L₃)),
    le_trans hx₁ (le_trans (le_max_right _ _) (le_max_left _ _)), fun x hx => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxe₃ : Real.exp L₃ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hL20, hL30, _, hLk, hdel, _⟩ := hx₁' x hxx₁
  have hx3 : 3 ≤ x := le_trans hx₁ hxx₁
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by linarith
  have hLpos : 0 < L := by linarith
  have hlogL1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have := Real.exp_one_lt_d9; linarith
  have hLL₃ : L₃ ≤ L := by rw [hLdef, ← Real.log_exp L₃]; exact Real.log_le_log (Real.exp_pos _) hxe₃
  have hexp_strip := (hL₃ L hLL₃).2.2.2.2
  intro N hN _ hNbd hnb lam hFam W u v hWJ
  have hFl : Family x k lam (B0R θ ι C E t k) θ₂ := hFam
  have hadm : Adm k lam := ⟨lam_one_pos hFl hBp hL1, hFam.2.2⟩
  have hθ0' : 0 ≤ L ^ θ₂ := by positivity
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlamk : lam k ≤ L ^ θ₂ := hFam.2.1
  have h5 : Real.exp (2 * lam k) ≤ 5 * x := by
    have : 2 * lam k ≤ L := by have := le_mul_of_one_le_left hθ0' hkR; linarith
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hsuml : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * L ^ θ₂ := by
    calc ∑ i ∈ Finset.Icc 1 k, lam i ≤ ∑ _i ∈ Finset.Icc 1 k, L ^ θ₂ :=
          Finset.sum_le_sum fun i hi => le_trans (HA.lam_mono hFl hBp hL1 i k
            (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 le_rfl) hlamk
      _ = (k : ℝ) * L ^ θ₂ := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hsuml0 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := Finset.sum_nonneg fun i hi =>
    le_trans (lam_one_pos hFl hBp hL1).le (lam_one_le hFl hBp hL1 i (Finset.mem_Icc.mp hi).1
      (Finset.mem_Icc.mp hi).2)
  have h5' : Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ 5 * x := by
    have : 2 * ∑ i ∈ Finset.Icc 1 k, lam i ≤ L := by
      have := mul_nonneg (show (0 : ℝ) ≤ k by positivity) hθ0'; linarith
    calc Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hAset := AsetR_eq_71R (N := N) hFl hBp hL1 hk h5 h5'
  have hVeq := VmassR_eq_71R (N := N) hFl hBp hL1 h5
  have ha_le : ∀ a ∈ Aset71R N k lam, (a : ℝ) ≤ x ^ (deltaR θ / 4) := by
    intro a ha
    have haR : a ∈ AsetR x N k lam := hAset ▸ ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp haR).1).1
    have hA : InA x N k lam a :=
      ((inAR_iff_inA_coprime (fun i j hij => HA.markSet_disjoint hFl hBp hL1 hij) ha1).mp
        (Finset.mem_filter.mp haR).2).1
    have hb := (InA_exp_bounds hFl hBp hL1 hk hA).2
    have h1 : 2 * ∑ i ∈ Finset.Icc 1 k, lam i ≤ 3 * (k : ℝ) * L ^ θ₂ := by
      have := mul_nonneg (show (0 : ℝ) ≤ k by positivity) hθ0'; linarith
    exact le_trans hb (le_trans (Real.exp_le_exp.mpr h1) hdel)
  have hFcop : ∀ n : ℕ, F71R x N k lam W u v n ≠ 0 → Nat.Coprime n N.natAbs := fun n hn =>
    F71R_coprime hx1 hθh hNbd hFl hBp hL1 hk hAset hWJ ha_le hn
  set S := Sbound k lam with hSdef
  have hS1 : 1 ≤ S := by
    rw [hSdef]; unfold Sbound
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := div_nonneg hsuml0 this.le
    linarith
  have hS0 : 0 ≤ S := by linarith
  set z := Real.exp (L ^ ζ) with hzdef
  set U : ℝ := x ^ (deltaR θ) with hUdef
  set V : ℝ := x ^ (VexpR θ) with hVdef
  set M0U := Nat.ceil U with hM0U
  set M0V := Nat.ceil V with hM0V
  have hU1 : 1 ≤ U := Real.one_le_rpow hx1 hδ.le
  have hV1 : 1 ≤ V := Real.one_le_rpow hx1 (by linarith)
  have hUV : U ≤ V := Real.rpow_le_rpow_of_exponent_le hx1 hdVe.le
  have hM0U_ge : U ≤ (M0U : ℝ) := Nat.le_ceil U
  have hM0V_ge : V ≤ (M0V : ℝ) := Nat.le_ceil V
  have hM0U1 : 1 ≤ M0U := by exact_mod_cast le_trans hU1 hM0U_ge
  have hM0V1 : 1 ≤ M0V := by exact_mod_cast le_trans hV1 hM0V_ge
  set X := Nat.floor x with hX
  have hXU : X ≤ M0U * 2 ^ X :=
    le_trans (Nat.lt_two_pow_self).le (Nat.le_mul_of_pos_left _ (by omega))
  have hXV : X ≤ M0V * 2 ^ X :=
    le_trans (Nat.lt_two_pow_self).le (Nat.le_mul_of_pos_left _ (by omega))
  set F := F71R x N k lam W u v with hFdef
  have hFbig : ∀ n : ℕ, x < (n : ℝ) → F n = 0 := fun n h => F71R_zero_of_lt hWJ h
  have hFsmall : ∀ n : ℕ, (n : ℝ) < 4 * x ^ (3 / 4 : ℝ) → F n = 0 :=
    fun n h => F71R_zero_of_small hWJ h
  set term : ℕ → ℕ → ℝ := fun d r => nuz z d * cV V r * Rz z r * F (d * r) with hterm
  set SU := (Finset.Icc 1 X).filter (fun d : ℕ => U < (d : ℝ)) with hSU
  set SV := (Finset.Icc 1 X).filter (fun r : ℕ => V < (r : ℝ)) with hSV
  have hsubU : Finset.Ioc M0U X ⊆ SU := by
    intro d hd
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hd
    rw [hSU, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, h2⟩, lt_of_le_of_lt hM0U_ge (by exact_mod_cast h1)⟩
  have hsubV : Finset.Ioc M0V X ⊆ SV := by
    intro r hr
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hr
    rw [hSV, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, h2⟩, lt_of_le_of_lt hM0V_ge (by exact_mod_cast h1)⟩
  have hsdiffU : SU \ Finset.Ioc M0U X ⊆ {M0U} := by
    intro d hd
    rw [Finset.mem_sdiff, hSU, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hd
    rw [Finset.mem_singleton]
    have hge : M0U ≤ d := Nat.ceil_le.mpr hd.1.2.le
    omega
  have hsdiffV : SV \ Finset.Ioc M0V X ⊆ {M0V} := by
    intro r hr
    rw [Finset.mem_sdiff, hSV, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hr
    rw [Finset.mem_singleton]
    have hge : M0V ≤ r := Nat.ceil_le.mpr hr.1.2.le
    omega
  -- Split `T3` into dyadic core `Ioc M0U X × Ioc M0V X` + two single-line boundary strips
  have hT3_split : T3 X z U V F =
      (∑ d ∈ Finset.Ioc M0U X, ∑ r ∈ Finset.Ioc M0V X, term d r) +
      (∑ d ∈ SU \ Finset.Ioc M0U X, ∑ r ∈ SV, term d r) +
      (∑ d ∈ Finset.Ioc M0U X, ∑ r ∈ SV \ Finset.Ioc M0V X, term d r) := by
    unfold T3
    rw [← hSU, ← hSV]
    have h1 : ∑ d ∈ SU, ∑ r ∈ SV, term d r =
        (∑ d ∈ Finset.Ioc M0U X, ∑ r ∈ SV, term d r) +
        (∑ d ∈ SU \ Finset.Ioc M0U X, ∑ r ∈ SV, term d r) := by
      rw [← Finset.sum_sdiff hsubU]; ring
    have h2 : ∑ d ∈ Finset.Ioc M0U X, ∑ r ∈ SV, term d r =
        (∑ d ∈ Finset.Ioc M0U X, ∑ r ∈ Finset.Ioc M0V X, term d r) +
        (∑ d ∈ Finset.Ioc M0U X, ∑ r ∈ SV \ Finset.Ioc M0V X, term d r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_sdiff hsubV]; ring
    rw [h1, h2]; ring
  -- Bound a single-line boundary strip
  have hterm_bd : ∀ d r : ℕ, 1 ≤ d → 1 ≤ r → r ≤ X → d ≤ X →
      |term d r| ≤ if ((d * r : ℕ) : ℝ) ≤ x then L * Real.exp (4 * (k : ℝ) * L ^ θ₂) else 0 := by
    intro d r hd1 hr1 hrX _
    by_cases hle : ((d * r : ℕ) : ℝ) ≤ x
    · rw [ite_eq_left hle]
      have hRz0 : |Rz z r| ≤ 1 := by unfold Rz; split_ifs <;> norm_num
      have hnu0 : |nuz z d| ≤ 1 := by
        unfold nuz Rz
        have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> rw [h] <;> norm_num
        split_ifs
        · simpa using hμ
        · simp
      have hcv0 := cV_nonneg V r
      have hcvL : cV V r ≤ L := le_trans (cV_le_log V r)
        (Real.log_le_log (by exact_mod_cast hr1) (le_trans (by exact_mod_cast hrX) (Nat.floor_le hxpos.le)))
      have hFbd := F71R_nonneg_and_le hadm hWJ hAset hVeq (d * r)
      rw [← hFdef] at hFbd
      have hexpk : Real.exp (4 * (k : ℝ) * lam k) ≤ Real.exp (4 * (k : ℝ) * L ^ θ₂) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlamk (by positivity))
      simp only [hterm, abs_mul, abs_of_nonneg hcv0, abs_of_nonneg hFbd.1]
      calc |nuz z d| * cV V r * |Rz z r| * F (d * r)
          ≤ 1 * L * 1 * Real.exp (4 * (k : ℝ) * L ^ θ₂) := by
            have h1 : |nuz z d| * cV V r ≤ 1 * L := mul_le_mul hnu0 hcvL hcv0 zero_le_one
            have h2 : |nuz z d| * cV V r * |Rz z r| ≤ 1 * L * 1 :=
              mul_le_mul h1 hRz0 (abs_nonneg _) (by positivity)
            exact mul_le_mul h2 (le_trans hFbd.2 hexpk) hFbd.1 (by positivity)
        _ = L * Real.exp (4 * (k : ℝ) * L ^ θ₂) := by ring
    · rw [ite_eq_right hle]
      simp only [hterm, hFbig _ (lt_of_not_ge hle), mul_zero, abs_zero, le_rfl]
  have hstrip_val : (x / U) * (L * Real.exp (4 * (k : ℝ) * L ^ θ₂)) ≤
      x * L ^ (3 / 2 - C - E / 2) := by
    have hUeq : U = Real.exp (deltaR θ * L) := by
      rw [hUdef, Real.rpow_def_of_pos hxpos, mul_comm]
    have hUpos : 0 < U := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hUpos]
    have hLpow : L * L ^ (C + E / 2) = L ^ (C + E / 2 + 1) := by
      rw [mul_comm, Real.rpow_add_one hLpos.ne']
    have hLrel : L ^ (3 / 2 - C - E / 2) * L ^ (C + E / 2) = L ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have hL32 : (1 : ℝ) ≤ L ^ (3 / 2 : ℝ) := Real.one_le_rpow hL1.le (by norm_num)
    have hstep : L * Real.exp (4 * (k : ℝ) * L ^ θ₂) ≤ L ^ (3 / 2 - C - E / 2) * U := by
      have hposC : 0 < L ^ (C + E / 2) := Real.rpow_pos_of_pos hLpos _
      rw [← mul_le_mul_iff_left₀ hposC]
      calc L * Real.exp (4 * (k : ℝ) * L ^ θ₂) * L ^ (C + E / 2)
          = L ^ (C + E / 2 + 1) * Real.exp (4 * (k : ℝ) * L ^ θ₂) := by rw [← hLpow]; ring
        _ ≤ 6 * L ^ (C + E / 2 + 1) * Real.exp (4 * (k : ℝ) * L ^ θ₂) := by
            have : 0 ≤ L ^ (C + E / 2 + 1) * Real.exp (4 * (k : ℝ) * L ^ θ₂) := by positivity
            linarith
        _ ≤ Real.exp (deltaR θ * L) := hexp_strip
        _ = 1 * U := by rw [← hUeq, one_mul]
        _ ≤ L ^ (3 / 2 : ℝ) * U := mul_le_mul_of_nonneg_right hL32 hUpos.le
        _ = L ^ (3 / 2 - C - E / 2) * U * L ^ (C + E / 2) := by rw [← hLrel]; ring
    calc x * (L * Real.exp (4 * (k : ℝ) * L ^ θ₂))
        ≤ x * (L ^ (3 / 2 - C - E / 2) * U) := mul_le_mul_of_nonneg_left hstep hxpos.le
      _ = x * L ^ (3 / 2 - C - E / 2) * U := by ring
  have hStrip1 : |∑ d ∈ SU \ Finset.Ioc M0U X, ∑ r ∈ SV, term d r| ≤
      x * L ^ (3 / 2 - C - E / 2) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hsub : ∀ d ∈ SU \ Finset.Ioc M0U X, |∑ r ∈ SV, term d r| ≤
        (x / U) * (L * Real.exp (4 * (k : ℝ) * L ^ θ₂)) := by
      intro d hd
      have hdM : d = M0U := Finset.mem_singleton.mp (hsdiffU hd)
      have hdS : d ∈ Finset.Icc 1 X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).1
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hsum_le : ∑ r ∈ SV, |term d r| ≤
          ∑ r ∈ SV, if ((d * r : ℕ) : ℝ) ≤ x then L * Real.exp (4 * (k : ℝ) * L ^ θ₂) else 0 :=
        Finset.sum_le_sum fun r hr => by
          have hrS := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
          exact hterm_bd d r (Finset.mem_Icc.mp hdS).1 hrS.1 hrS.2 (Finset.mem_Icc.mp hdS).2
      refine le_trans hsum_le ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hfilt : SV.filter (fun r => ((d * r : ℕ) : ℝ) ≤ x) ⊆ Finset.Icc 1 (Nat.floor (x / U)) := by
        intro r hr
        rw [Finset.mem_filter, hSV, Finset.mem_filter, Finset.mem_Icc] at hr
        rw [Finset.mem_Icc]
        refine ⟨hr.1.1.1, Nat.le_floor ?_⟩
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < U)]
        have h1 : (U : ℝ) * (r : ℝ) ≤ (d : ℝ) * (r : ℝ) :=
          mul_le_mul_of_nonneg_right (hdM ▸ hM0U_ge) (Nat.cast_nonneg _)
        have h2 : (d : ℝ) * (r : ℝ) ≤ x := by exact_mod_cast hr.2
        linarith
      have hc := Finset.card_le_card hfilt
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
      exact le_trans (by exact_mod_cast hc) (Nat.floor_le (by positivity))
    have hc1 : ((SU \ Finset.Ioc M0U X).card : ℝ) ≤ 1 := by
      have := Finset.card_le_card hsdiffU
      rw [Finset.card_singleton] at this
      exact_mod_cast this
    calc ∑ d ∈ SU \ Finset.Ioc M0U X, |∑ r ∈ SV, term d r|
        ≤ ∑ _d ∈ SU \ Finset.Ioc M0U X, ((x / U) * (L * Real.exp (4 * (k : ℝ) * L ^ θ₂))) :=
          Finset.sum_le_sum hsub
      _ = ((SU \ Finset.Ioc M0U X).card : ℝ) * ((x / U) * (L * Real.exp (4 * (k : ℝ) * L ^ θ₂))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * ((x / U) * (L * Real.exp (4 * (k : ℝ) * L ^ θ₂))) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ ≤ x * L ^ (3 / 2 - C - E / 2) := by rw [one_mul]; exact hstrip_val
  have hStrip2 : |∑ d ∈ Finset.Ioc M0U X, ∑ r ∈ SV \ Finset.Ioc M0V X, term d r| ≤
      x * L ^ (3 / 2 - C - E / 2) := by
    rw [Finset.sum_comm]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hsub : ∀ r ∈ SV \ Finset.Ioc M0V X, |∑ d ∈ Finset.Ioc M0U X, term d r| ≤
        (x / U) * (L * Real.exp (4 * (k : ℝ) * L ^ θ₂)) := by
      intro r hr
      have hrM : r = M0V := Finset.mem_singleton.mp (hsdiffV hr)
      have hrS : r ∈ Finset.Icc 1 X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hsum_le : ∑ d ∈ Finset.Ioc M0U X, |term d r| ≤
          ∑ d ∈ Finset.Ioc M0U X,
            if ((d * r : ℕ) : ℝ) ≤ x then L * Real.exp (4 * (k : ℝ) * L ^ θ₂) else 0 :=
        Finset.sum_le_sum fun d hd => by
          have hd1 := Finset.mem_Ioc.mp hd
          exact hterm_bd d r (by omega) (Finset.mem_Icc.mp hrS).1 (Finset.mem_Icc.mp hrS).2 hd1.2
      refine le_trans hsum_le ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hfilt : (Finset.Ioc M0U X).filter (fun d => ((d * r : ℕ) : ℝ) ≤ x) ⊆
          Finset.Icc 1 (Nat.floor (x / U)) := by
        intro d hd
        rw [Finset.mem_filter, Finset.mem_Ioc] at hd
        rw [Finset.mem_Icc]
        refine ⟨by omega, Nat.le_floor ?_⟩
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < U)]
        have h1 : (d : ℝ) * U ≤ (d : ℝ) * (r : ℝ) :=
          mul_le_mul_of_nonneg_left (le_trans hUV (hrM ▸ hM0V_ge)) (Nat.cast_nonneg _)
        have h2 : (d : ℝ) * (r : ℝ) ≤ x := by exact_mod_cast hd.2
        linarith
      have hc := Finset.card_le_card hfilt
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
      exact le_trans (by exact_mod_cast hc) (Nat.floor_le (by positivity))
    have hc1 : ((SV \ Finset.Ioc M0V X).card : ℝ) ≤ 1 := by
      have := Finset.card_le_card hsdiffV
      rw [Finset.card_singleton] at this
      exact_mod_cast this
    calc ∑ r ∈ SV \ Finset.Ioc M0V X, |∑ d ∈ Finset.Ioc M0U X, term d r|
        ≤ ∑ _r ∈ SV \ Finset.Ioc M0V X, ((x / U) * (L * Real.exp (4 * (k : ℝ) * L ^ θ₂))) :=
          Finset.sum_le_sum hsub
      _ = ((SV \ Finset.Ioc M0V X).card : ℝ) * ((x / U) * (L * Real.exp (4 * (k : ℝ) * L ^ θ₂))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * ((x / U) * (L * Real.exp (4 * (k : ℝ) * L ^ θ₂))) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ ≤ x * L ^ (3 / 2 - C - E / 2) := by rw [one_mul]; exact hstrip_val
  -- Dyadic decomposition of the core sum
  have hzero : ∀ d r : ℕ, 1 ≤ d → 1 ≤ r → (X < d ∨ X < r) → term d r = 0 := by
    intro d r hd hr h
    simp only [hterm, hFbig _ (prod_gt hxpos.le hX hd hr h), mul_zero]
  have hCore_eq : ∑ d ∈ Finset.Ioc M0U X, ∑ r ∈ Finset.Ioc M0V X, term d r =
      ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
        ∑ d ∈ Finset.Ioc (M0U * 2 ^ i) (2 * (M0U * 2 ^ i)),
          ∑ r ∈ Finset.Ioc (M0V * 2 ^ j) (2 * (M0V * 2 ^ j)), term d r := by
    have hsub1 : Finset.Ioc M0U X ⊆ Finset.Ioc M0U (M0U * 2 ^ X) := Finset.Ioc_subset_Ioc_right hXU
    have hsub2 : Finset.Ioc M0V X ⊆ Finset.Ioc M0V (M0V * 2 ^ X) := Finset.Ioc_subset_Ioc_right hXV
    have e1 : ∑ d ∈ Finset.Ioc M0U X, ∑ r ∈ Finset.Ioc M0V X, term d r =
        ∑ d ∈ Finset.Ioc M0U (M0U * 2 ^ X), ∑ r ∈ Finset.Ioc M0V (M0V * 2 ^ X), term d r := by
      rw [Finset.sum_subset hsub1]
      · refine Finset.sum_congr rfl fun d hd => ?_
        refine Finset.sum_subset hsub2 fun r hr hnr => ?_
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
        have : X < r := by
          by_contra h
          exact hnr (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hr).1, by omega⟩)
        exact hzero d r hd1 hr1 (Or.inr this)
      · intro d hd hnd
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have : X < d := by
          by_contra h
          exact hnd (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hd).1, by omega⟩)
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
        exact hzero d r hd1 hr1 (Or.inl this)
    rw [e1, dyadic_sum M0U _ X]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hin : ∀ d, ∑ r ∈ Finset.Ioc M0V (M0V * 2 ^ X), term d r =
        ∑ j ∈ Finset.range X, ∑ r ∈ Finset.Ioc (M0V * 2 ^ j) (2 * (M0V * 2 ^ j)), term d r :=
      fun d => dyadic_sum M0V (fun r => term d r) X
    simp only [hin]
    exact Finset.sum_comm
  set Kc : ℝ := 3 * C₀ * S * L ^ (1 / 2 - C - E / 2) * Real.log L with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hpair : ∀ i j : ℕ, |∑ d ∈ Finset.Ioc (M0U * 2 ^ i) (2 * (M0U * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (M0V * 2 ^ j) (2 * (M0V * 2 ^ j)), term d r| ≤
      Kc * (if ((M0U : ℝ) * 2 ^ i) * ((M0V : ℝ) * 2 ^ j) ≤ x
        then ((M0U : ℝ) * 2 ^ i) * ((M0V : ℝ) * 2 ^ j) else 0) := by
    intro i j
    set M₁ := M0U * 2 ^ i with hM₁
    set M₂ := M0V * 2 ^ j with hM₂
    have hM₁R : ((M₁ : ℕ) : ℝ) = (M0U : ℝ) * 2 ^ i := by rw [hM₁]; push_cast; ring
    have hM₂R : ((M₂ : ℕ) : ℝ) = (M0V : ℝ) * 2 ^ j := by rw [hM₂]; push_cast; ring
    rw [← hM₁R, ← hM₂R]
    have hM₁ge : (M0U : ℝ) ≤ (M₁ : ℝ) := by rw [hM₁R]; exact M_ge M0U i
    have hM₂ge : (M0V : ℝ) ≤ (M₂ : ℝ) := by rw [hM₂R]; exact M_ge M0V j
    have hbox : ∀ d ∈ Finset.Ioc M₁ (2 * M₁), ∀ r ∈ Finset.Ioc M₂ (2 * M₂),
        (M₁ : ℝ) * (M₂ : ℝ) < ((d * r : ℕ) : ℝ) ∧
          ((d * r : ℕ) : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := fun d hd r hr => box_bounds hd hr
    by_cases hbig : (M₁ : ℝ) * (M₂ : ℝ) ≤ x
    swap
    · rw [ite_eq_right hbig, mul_zero]
      refine le_of_eq ?_
      rw [abs_eq_zero]
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      simp only [hterm, hFbig _ (lt_trans (not_le.mp hbig) (hbox d hd r hr).1), mul_zero]
    rw [ite_eq_left hbig]
    by_cases hsmall : x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ)
    swap
    · refine le_trans (le_of_eq ?_) (by positivity)
      rw [abs_eq_zero]
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      dsimp only [term]
      rw [hFsmall (d * r) (by linarith only [(hbox d hd r hr).2, not_le.mp hsmall]), mul_zero]
    set u' : ℕ → ℝ := fun a => if a ∈ Aset71R N k lam then u a else 1 with hu'
    set v' : ℕ → ℝ := fun a => if a ∈ Aset71R N k lam then v a else 1 with hv'
    have hx34 : 0 < x ^ (3 / 4 : ℝ) := by positivity
    have huv : ∀ a', 0 < u' a' ∧ u' a' ≤ v' a' ∧ v' a' ≤ 5 * x := by
      intro a'
      simp only [hu', hv']
      split_ifs with ha
      · obtain ⟨h1, h2, h3⟩ := hWJ.2.2 a' ha
        exact ⟨by linarith, h2, by linarith⟩
      · exact ⟨one_pos, le_rfl, by linarith⟩
    have hβ : ∀ n, ‖betaR x N z V L C M₂ n‖ ≤ L ^ C := by
      intro n
      unfold betaR
      split_ifs with hn
      · rw [Complex.norm_real, Real.norm_eq_abs]
        have hn1 : 1 ≤ n := by omega
        have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.2.2.2.2) (Nat.floor_le hxpos.le)
        have hcv0 := cV_nonneg V n
        have hcv : cV V n ≤ L := le_trans (cV_le_log V n)
          (Real.log_le_log (by exact_mod_cast hn1) hnx)
        have hLC : 0 ≤ L ^ (C - 1) := by positivity
        rw [abs_of_nonneg (mul_nonneg hLC hcv0)]
        calc L ^ (C - 1) * cV V n ≤ L ^ (C - 1) * L := mul_le_mul_of_nonneg_left hcv hLC
          _ = L ^ C := by rw [Real.rpow_sub_one hLpos.ne']; field_simp
      · simp; positivity
    have hβs : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
        (n = 1 ∨ z < (n.minFac : ℝ))) → betaR x N z V L C M₂ n = 0 := by
      intro n hn
      unfold betaR
      rw [ite_eq_right]
      intro h
      exact hn ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    have hc : ∀ w, ‖cP W w‖ ≤ 1 := by
      intro w; unfold cP; split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hWJ.1 w).1]; exact (hWJ.1 w).2
      · simp
    have hς : 0 ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by positivity
    have hcς := hsig' x hxx₂ W hWJ.1
    have hb := hmain x hxx₀ N hN hNbd hnb lam hFl M₁ M₂ M₁ (2 * M₁)
      (le_trans hM0U_ge hM₁ge) (le_trans hM0V_ge hM₂ge) hsmall hbig le_rfl le_rfl
      u' v' huv (betaR x N z V L C M₂) hβ hβs (cP W) hc _ hς hcς
    rw [block_eqR hxpos.le hWJ hAset hVeq (fun a ha => by simp [hu', ha])
      (fun a ha => by simp [hv', ha]) hFcop M₂ M₁ (2 * M₁), Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at hb
    have hLinv : 1 / L ≤ L ^ (-(1 / 2 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL1.le (by norm_num)
    have hR : C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) *
        (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) * Real.log L ≤
        L ^ (C - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by
      have e : L ^ (C - 1) * L ^ (1 / 2 - C - E / 2) = L ^ (-(E / 2)) * L ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      have hpos : 0 ≤ C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L := by
        positivity
      calc C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) *
            (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) * Real.log L
          = (C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L) *
            (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) := by ring
        _ ≤ (C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L) *
            (3 * L ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (by linarith) hpos
        _ = 3 * C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log L *
            (L ^ (-(E / 2)) * L ^ (-(1 / 2 : ℝ))) := by ring
        _ = L ^ (C - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by rw [← e, hKc]; ring
    have hLC : 0 < L ^ (C - 1) := Real.rpow_pos_of_pos hLpos _
    exact le_of_mul_le_mul_left (le_trans hb hR) hLC
  have hCore : |∑ d ∈ Finset.Ioc M0U X, ∑ r ∈ Finset.Ioc M0V X, term d r| ≤
      18 * C₀ * Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L := by
    rw [hCore_eq]
    have hsum := double_le_two (M0U : ℝ) (M0V : ℝ) x (by exact_mod_cast hM0U1)
      (by exact_mod_cast hM0V1) hx1 X
    calc |∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
          ∑ d ∈ Finset.Ioc (M0U * 2 ^ i) (2 * (M0U * 2 ^ i)),
            ∑ r ∈ Finset.Ioc (M0V * 2 ^ j) (2 * (M0V * 2 ^ j)), term d r|
        ≤ ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X, Kc *
            (if ((M0U : ℝ) * 2 ^ i) * ((M0V : ℝ) * 2 ^ j) ≤ x
              then ((M0U : ℝ) * 2 ^ i) * ((M0V : ℝ) * 2 ^ j) else 0) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
          exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hpair i j)
      _ = Kc * ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
            (if ((M0U : ℝ) * 2 ^ i) * ((M0V : ℝ) * 2 ^ j) ≤ x
              then ((M0U : ℝ) * 2 ^ i) * ((M0V : ℝ) * 2 ^ j) else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ ≤ Kc * (2 * x * (2 * L + 1)) := mul_le_mul_of_nonneg_left hsum hKc0
      _ ≤ Kc * (6 * x * L) := by
          apply mul_le_mul_of_nonneg_left _ hKc0
          have : 2 * x * (2 * L + 1) ≤ 2 * x * (3 * L) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
      _ = 18 * C₀ * Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L := by
          have e : L ^ (1 / 2 - C - E / 2) * L = L ^ (3 / 2 - C - E / 2) := by
            rw [← Real.rpow_add_one hLpos.ne']; congr 1; ring
          rw [hKc, ← e, hSdef]
          unfold Sbound Scl71
          ring
  have hScl : 1 ≤ Scl71 k lam * Real.log L := by
    have : Scl71 k lam = S := by unfold Scl71; rw [hSdef]; unfold Sbound; rfl
    rw [this]
    exact le_trans (by norm_num : (1 : ℝ) ≤ 1 * 1) (mul_le_mul hS1 hlogL1 zero_le_one hS0)
  have hStrip_both : 2 * (x * L ^ (3 / 2 - C - E / 2)) ≤
      2 * Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L := by
    have h0 : 0 ≤ 2 * (x * L ^ (3 / 2 - C - E / 2)) := by positivity
    calc 2 * (x * L ^ (3 / 2 - C - E / 2))
        = 2 * (x * L ^ (3 / 2 - C - E / 2)) * 1 := (mul_one _).symm
      _ ≤ 2 * (x * L ^ (3 / 2 - C - E / 2)) * (Scl71 k lam * Real.log L) :=
          mul_le_mul_of_nonneg_left hScl h0
      _ = 2 * Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L := by ring
  rw [hT3_split]
  have htri : ∀ a1 a2 a3 : ℝ, |a1 + a2 + a3| ≤ |a1| + |a2| + |a3| := fun a1 a2 a3 => by
    linarith only [abs_add_le (a1 + a2) a3, abs_add_le a1 a2]
  calc |(∑ d ∈ Finset.Ioc M0U X, ∑ r ∈ Finset.Ioc M0V X, term d r) +
          (∑ d ∈ SU \ Finset.Ioc M0U X, ∑ r ∈ SV, term d r) +
          (∑ d ∈ Finset.Ioc M0U X, ∑ r ∈ SV \ Finset.Ioc M0V X, term d r)|
      ≤ |∑ d ∈ Finset.Ioc M0U X, ∑ r ∈ Finset.Ioc M0V X, term d r| +
          |∑ d ∈ SU \ Finset.Ioc M0U X, ∑ r ∈ SV, term d r| +
          |∑ d ∈ Finset.Ioc M0U X, ∑ r ∈ SV \ Finset.Ioc M0V X, term d r| := htri _ _ _
    _ ≤ 18 * C₀ * Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L +
          x * L ^ (3 / 2 - C - E / 2) + x * L ^ (3 / 2 - C - E / 2) := by
        exact add_le_add (add_le_add hCore hStrip1) hStrip2
    _ ≤ (18 * C₀ + 2) * Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L := by
        linarith only [hStrip_both]

end KcShiftReg
