import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Common
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.WeilStepanov

/- Expansion of the two-variable moment gives a sum of squared complete character sums. The tuples with no singleton entry contribute the diagonal term. -/

namespace Fkm2014

open Finset

/- The counting argument adapts BurgessAux.card_bad_tuples_le by jinyouzhi, revision 62bfb2f61. -/
private lemma moment_bad_card {α : Type*} [DecidableEq α] (r : ℕ) (I : Finset α)
    (hr : 1 ≤ r) :
    let Bad := (Fintype.piFinset fun _ : Fin (2 * r) => I).filter fun w =>
      ∀ i : Fin (2 * r), ∃ j : Fin (2 * r), j ≠ i ∧ w j = w i
    Bad.card ≤ r ^ (2 * r) * I.card ^ r := by
  classical
  intro Bad
  let Dom := (Fintype.piFinset fun _ : Fin r => I) ×ˢ
    (Finset.univ : Finset (Fin (2 * r) → Fin r))
  let compFn : ((Fin r → α) × (Fin (2 * r) → Fin r)) → (Fin (2 * r) → α) :=
    fun p => p.1 ∘ p.2
  have hsub : Bad ⊆ Dom.image compFn := by
    intro w hw
    have hw_mem := Finset.mem_filter.mp hw
    have hw_pi := Fintype.mem_piFinset.mp hw_mem.1
    have hw_pair := hw_mem.2
    let Img : Finset α := Finset.univ.image w
    have hImg_ne : Img.Nonempty := ⟨w ⟨0, by omega⟩, Finset.mem_image_of_mem w (Finset.mem_univ _)⟩
    have hImg_card : Img.card ≤ r := by
      have hfib : ∀ y ∈ Img, 2 ≤ (Finset.univ.filter fun i : Fin (2 * r) => w i = y).card := by
        intro y hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨j, hji, hwij⟩ := hw_pair i
        have hpair_sub : ({i, j} : Finset (Fin (2 * r))) ⊆
            Finset.univ.filter fun k : Fin (2 * r) => w k = w i := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hk with rfl | rfl
          · rfl
          · exact hwij
        have h2 : ({i, j} : Finset (Fin (2 * r))).card = 2 := Finset.card_pair hji.symm
        exact h2.symm.le.trans (Finset.card_le_card hpair_sub)
      have hsum_le : 2 * Img.card ≤ 2 * r := by
        calc
          2 * Img.card = ∑ _y ∈ Img, 2 := by simp [mul_comm]
          _ ≤ ∑ y ∈ Img, (Finset.univ.filter fun i : Fin (2 * r) => w i = y).card :=
              Finset.sum_le_sum hfib
          _ = (Finset.univ : Finset (Fin (2 * r))).card := by
              rw [← Finset.card_eq_sum_card_fiberwise (f := w) (t := Img)
                (fun i _ => Finset.mem_image_of_mem w (Finset.mem_univ i))]
          _ = 2 * r := by simp
      omega
    let eImg := Img.equivFin
    let w0 := w ⟨0, by omega⟩
    let vals : Fin r → α := fun k =>
      if hk : (k : ℕ) < Img.card then (eImg.symm ⟨k, hk⟩).1 else w0
    have hvals_mem : vals ∈ Fintype.piFinset fun _ : Fin r => I := by
      rw [Fintype.mem_piFinset]
      intro k
      dsimp [vals]
      split_ifs with hk
      · have hmem : (eImg.symm ⟨k, hk⟩).1 ∈ Img := (eImg.symm ⟨k, hk⟩).2
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        rw [← hi]; exact hw_pi i
      · exact hw_pi ⟨0, by omega⟩
    let idx : Fin (2 * r) → Fin r := fun i =>
      ⟨(eImg ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i)⟩ : ℕ),
        (eImg ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i)⟩).2.trans_le hImg_card⟩
    rw [Finset.mem_image]
    refine ⟨(vals, idx), Finset.mem_product.mpr ⟨hvals_mem, Finset.mem_univ _⟩, ?_⟩
    funext i
    dsimp [compFn, vals, idx]
    have hlt : (eImg ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i)⟩ : ℕ) < Img.card :=
      (eImg ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i)⟩).2
    simp only [hlt, ite_true, Equiv.symm_apply_apply]
  calc
    Bad.card ≤ (Dom.image compFn).card := Finset.card_le_card hsub
    _ ≤ Dom.card := Finset.card_image_le
    _ = (Fintype.piFinset fun _ : Fin r => I).card *
          (Finset.univ : Finset (Fin (2 * r) → Fin r)).card := Finset.card_product _ _
    _ = I.card ^ r * r ^ (2 * r) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    _ = r ^ (2 * r) * I.card ^ r := mul_comm _ _


private lemma moment_qr_abs {p : ℕ} [Fact p.Prime] (x : ZMod p) : |qr p x| ≤ 1 := by
  by_cases h : x = 0
  · simp [qr, h]
  rcases quadraticChar_dichotomy h with h₁ | h₂
  · simp [qr, h₁]
  · simp [qr, h₂]

lemma qrCorrelation_singleton_sharp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] (h3 : 3 ≤ p) (w : ι → ZMod p)
    (i : ι) (hi : ∀ j, j ≠ i → w j ≠ w i) :
    |∑ x : ZMod p, ∏ j, qr p (x + w j)| ≤ ((Fintype.card ι : ℝ) - 1) * Real.sqrt p := by
  classical
  let χ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 := by
    have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hchar
    intro hc
    have he := congrArg (fun z : DirichletCharacter ℂ p => z (a : ZMod p)) hc
    have hf : (-1 : ℂ) = 1 := by
      simpa [χ, MulChar.ringHomComp_apply, ha, MulChar.one_apply a.isUnit] using he
    norm_num at hf
  let roots := fun j => -w j
  let A := univ.image roots
  let e (a : ZMod p) := (univ.filter (fun j : ι => roots j = a)).card
  have hm : roots i ∈ A := mem_image_of_mem roots (mem_univ i)
  have hsingle : univ.filter (fun j : ι => roots j = roots i) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      by_contra hj
      exact hi j hj (neg_inj.mp h)
    · rintro rfl
      rfl
  have hbad : ¬ ∀ a ∈ A, orderOf χ ∣ e a := by
    intro hall
    have h := hall _ hm
    simp [e, hsingle] at h
    exact hχ h
  have pc (x : ZMod p) : (∏ j, (x + w j)) = ∏ a ∈ A, (x - a) ^ e a := by
    have ex (j : ι) : x + w j = x - roots j := by simp [roots]
    simp_rw [ex]
    rw [← prod_fiberwise_of_maps_to (g := roots) (fun j _ => mem_image_of_mem roots (mem_univ j))]
    apply prod_congr rfl
    intro a _
    calc
      _ = ∏ _j ∈ univ.filter (fun j : ι => roots j = a), (x - a) :=
        prod_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2])
      _ = _ := by rw [prod_const]
  have hc (x : ZMod p) : (((∏ j, qr p (x + w j)) : ℝ) : ℂ) =
      χ (∏ a ∈ A, (x - a) ^ e a) := by
    rw [← pc, map_prod, Complex.ofReal_prod]
    simp [qr, χ, MulChar.ringHomComp_apply]
  have hs : ((∑ x : ZMod p, ∏ j, qr p (x + w j) : ℝ) : ℂ) =
      ∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ e a) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl (fun x _ => hc x)
  have hwe := Weil.weil_poly_char_sum (Fact.out : p.Prime) hχ ⟨_, hm⟩ e hbad
  rw [← hs, Complex.norm_real, Real.norm_eq_abs] at hwe
  apply hwe.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hcard : A.card ≤ Fintype.card ι := card_image_le.trans_eq card_univ
  have hcast : (A.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  linarith

lemma qrCorrelation_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] (h3 : 3 ≤ p) (w : ι → ZMod p)
    (i : ι) (hi : ∀ j, j ≠ i → w j ≠ w i) :
    |∑ x : ZMod p, ∏ j, qr p (x + w j)| ≤ (Fintype.card ι : ℝ) * Real.sqrt p := by
  apply (qrCorrelation_singleton_sharp h3 w i hi).trans
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

private lemma moment_sum_identity {p r : ℕ} [Fact p.Prime] (B : Finset (ZMod p)) :
    ∑ x : ZMod p, ∑ y : ZMod p, |∑ s ∈ B, qr p (x+s)*qr p (y+s)| ^ (2*r) =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin (2*r) => B),
        (∑ x : ZMod p, ∏ i, qr p (x+w i)) ^ 2 := by
  classical
  let W := Fintype.piFinset (fun _ : Fin (2*r) => B)
  let F := fun (x : ZMod p) (w : Fin (2*r) → ZMod p) => ∏ i, qr p (x+w i)
  have expand (x y : ZMod p) : |∑ s ∈ B, qr p (x+s)*qr p (y+s)|^(2*r) =
      ∑ w ∈ W, F x w * F y w := by
    rw [pow_abs_two_mul, sum_pow']
    exact sum_congr rfl (fun w _ => prod_mul_distrib)
  simp_rw [expand]
  calc
    ∑ x : ZMod p, ∑ y : ZMod p, ∑ w ∈ W, F x w * F y w =
        ∑ x : ZMod p, ∑ w ∈ W, ∑ y : ZMod p, F x w * F y w :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ w ∈ W, ∑ x : ZMod p, ∑ y : ZMod p, F x w * F y w := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro w _
      rw [pow_two, sum_mul_sum]

lemma qrPairMoment {p r : ℕ} [Fact p.Prime] (h3 : 3 ≤ p)
    (hr : 1 ≤ r) (B : Finset (ZMod p)) :
    ∑ x : ZMod p, ∑ y : ZMod p, |∑ s ∈ B, qr p (x+s)*qr p (y+s)| ^ (2*r) ≤
      (r : ℝ)^(2*r) * (B.card : ℝ)^r * (p : ℝ)^2 +
        ((2*r : ℕ) : ℝ)^2 * (B.card : ℝ)^(2*r) * p := by
  classical
  let W := Fintype.piFinset (fun _ : Fin (2*r) => B)
  let e := fun w : Fin (2*r) → ZMod p => ∀ i, ∃ j, j ≠ i ∧ w j = w i
  let C := fun w : Fin (2*r) → ZMod p => ∑ x : ZMod p, ∏ i, qr p (x+w i)
  have triv w : |C w| ≤ p := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _x : ZMod p, (1 : ℝ) := by
        apply sum_le_sum
        intro x _
        rw [abs_prod]
        exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => moment_qr_abs _)
      _ = _ := by simp [ZMod.card]
  have good w (h : ¬ e w) : |C w| ≤ (2*r : ℕ) * Real.sqrt (p : ℝ) := by
    dsimp only [e] at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    simpa only [Fintype.card_fin, C] using qrCorrelation_singleton h3 w i hi
  have hterm w : C w ^ 2 ≤ (if e w then (p : ℝ)^2 else 0) +
      ((2*r : ℕ) : ℝ)^2 * p := by
    by_cases h : e w
    · rw [ite_eq_left h]
      have hh := pow_le_pow_left₀ (abs_nonneg _) (triv w) 2
      rw [sq_abs] at hh
      exact hh.trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right h, zero_add]
      have hh := pow_le_pow_left₀ (abs_nonneg _) (good w h) 2
      simpa only [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)] using hh
  have hbad : ((W.filter e).card : ℝ) ≤ (r : ℝ)^(2*r) * (B.card : ℝ)^r := by
    exact_mod_cast moment_bad_card r B hr
  have hW : W.card = B.card ^ (2*r) := by
    simp [W, Fintype.card_piFinset]
  rw [moment_sum_identity]
  change (∑ w ∈ W, C w ^ 2) ≤ _
  calc
    _ ≤ ∑ w ∈ W, ((if e w then (p : ℝ)^2 else 0) + ((2*r : ℕ) : ℝ)^2 * p) :=
      sum_le_sum (fun w _ => hterm w)
    _ = ((W.filter e).card : ℝ)*(p : ℝ)^2 +
        (B.card : ℝ)^(2*r)*(((2*r : ℕ) : ℝ)^2 * p) := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, hW]
      simp only [nsmul_eq_mul, Nat.cast_pow]
    _ ≤ _ := by
      rw [show ((2*r : ℕ) : ℝ)^2 * (B.card : ℝ)^(2*r) * p =
        (B.card : ℝ)^(2*r)*(((2*r : ℕ) : ℝ)^2*p) by ring]
      gcongr

lemma qrPairSixth : ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime],
    3 ≤ p → ∀ B : Finset (ZMod p),
    ∑ x : ZMod p, ∑ y : ZMod p, |∑ s ∈ B, qr p (x+s)*qr p (y+s)|^6 ≤
      C * ((p : ℝ)^2 * (B.card : ℝ)^3 + (p : ℝ)*(B.card : ℝ)^6) := by
  refine ⟨729, by norm_num, ?_⟩
  intro p hp h3 B
  have hh := qrPairMoment (r := 3) h3 (by decide) B
  norm_num at hh
  nlinarith only [hh, mul_nonneg (Nat.cast_nonneg p : 0 ≤ (p : ℝ))
    (pow_nonneg (Nat.cast_nonneg B.card : 0 ≤ (B.card : ℝ)) 6)]

end Fkm2014
