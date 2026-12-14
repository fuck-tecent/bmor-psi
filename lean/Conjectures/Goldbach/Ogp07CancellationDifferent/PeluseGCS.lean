import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseBoxNorms

open scoped BigOperators Classical

namespace Conjectures.Goldbach.Ogp07.Peluse

private lemma sum_piFinset_prod_univ {α : Type*} : ∀ {s : ℕ} (S : Fin s → Finset α) (g : Fin s → α → ℝ),
    ∑ h ∈ Fintype.piFinset S, ∏ i : Fin s, g i (h i) = ∏ i : Fin s, ∑ a ∈ S i, g i a
  | 0, S, g => by
    have hpi0 : Fintype.piFinset S = {Fin.elim0} := by
      ext v; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
    rw [hpi0, Finset.sum_singleton, Fin.prod_univ_zero, Fin.prod_univ_zero]
  | k + 1, S, g => by
    let E : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
      { toFun := fun v => (v 0, Fin.tail v)
        invFun := fun p => Fin.cons (α := fun _ => α) p.1 p.2
        left_inv := fun v => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨a, t⟩ => by ext <;> rfl }
    have hpi : Fintype.piFinset S =
        (S 0 ×ˢ Fintype.piFinset (fun i : Fin k => S i.succ)).map E.symm.toEmbedding := by
      ext v
      simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply]
      constructor
      · intro hv; exact ⟨E v, ⟨hv 0, fun i => hv i.succ⟩, E.symm_apply_apply v⟩
      · rintro ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ i
        cases i using Fin.cases with
        | zero => exact ha
        | succ j => exact ht j
    rw [hpi, Finset.sum_map, Finset.sum_product, Fin.prod_univ_succ,
      ← sum_piFinset_prod_univ (fun i => S i.succ) (fun i => g i.succ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [Equiv.toEmbedding_apply, E, Equiv.coe_fn_symm_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    exact mul_le_mul hfga (ih hfs fun i hi => hfg i (Finset.mem_insert_of_mem hi)) hprod_nn (hfa.trans hfga)

/-- General finite-product Gowers–Cauchy–Schwarz (`Peluse Lemma 2.2`), probability-weighted. -/
lemma gcs_general {α : Type*} : ∀ {s : ℕ}, 1 ≤ s →
    ∀ (X : Fin s → Finset α) (w : Fin s → α → ℝ),
      (∀ i x, 0 ≤ w i x) →
      (∀ i, ∑ x ∈ X i, w i x = 1) →
      ∀ (f : (Fin s → α) → ℂ) (g : Fin s → (Fin s → α) → ℂ),
        (∀ i v, ‖g i v‖ ≤ 1) →
        (∀ i v₁ v₂, (∀ j, j ≠ i → v₁ j = v₂ j) → g i v₁ = g i v₂) →
        ‖∑ v ∈ Fintype.piFinset X, ((∏ i, w i (v i) : ℝ) : ℂ) * (f v * ∏ i, g i v)‖ ^ (2 ^ s) ≤
          (∑ v₀ ∈ Fintype.piFinset X, ∑ v₁ ∈ Fintype.piFinset X,
            ((∏ i, w i (v₀ i) * w i (v₁ i) : ℝ) : ℂ) *
              ∏ ω : Fin s → Bool,
                conjPow (boolWeight ω) (f (fun i => if ω i then v₁ i else v₀ i))).re := by
  intro s hs
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
  induction k with
  | zero =>
    intro X w hw hsum f g hg hg_ind
    let e : (Fin 1 → α) ≃ α := Equiv.funUnique (Fin 1) α
    have hpi : Fintype.piFinset X = (X 0).map e.symm.toEmbedding := by
      ext v
      simp only [Fintype.mem_piFinset, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hv; exact ⟨v 0, hv 0, by ext i; fin_cases i; rfl⟩
      · rintro ⟨a, ha, rfl⟩ i; fin_cases i; exact ha
    have he0 : ∀ a : α, e.symm a 0 = a := fun _ => rfl
    rw [hpi, Finset.sum_map, Finset.sum_map]
    simp_rw [Finset.sum_map, Equiv.toEmbedding_apply]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, he0]
    -- `g 0` is constant on `Fin 1 → α`!
    by_cases hne : (X 0).Nonempty
    · obtain ⟨a₀, _⟩ := hne
      let c : ℂ := g 0 (e.symm a₀)
      have hc_eq : ∀ a : α, g 0 (e.symm a) = c := fun a =>
        hg_ind 0 (e.symm a) (e.symm a₀) (fun j hj => absurd (Fin.ext (by omega)) hj)
      have hc_le : ‖c‖ ≤ 1 := hg 0 (e.symm a₀)
      simp_rw [hc_eq]
      have hlhs : ∑ a ∈ X 0, ((w 0 a : ℝ) : ℂ) * (f (e.symm a) * c) =
          c * ∑ a ∈ X 0, ((w 0 a : ℝ) : ℂ) * f (e.symm a) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have h2eq : (2 : ℕ) ^ (0 + 1) = 2 := by norm_num
      rw [hlhs, norm_mul, h2eq, mul_pow]
      have hpow1 : ‖c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c]
      have hsq : ‖∑ a ∈ X 0, ((w 0 a : ℝ) : ℂ) * f (e.symm a)‖ ^ 2 =
          ((∑ a ∈ X 0, ((w 0 a : ℝ) : ℂ) * f (e.symm a)) *
            star (∑ b ∈ X 0, ((w 0 b : ℝ) : ℂ) * f (e.symm b))).re := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hrhs :
          (∑ a ∈ X 0, ∑ b ∈ X 0, ((w 0 a * w 0 b : ℝ) : ℂ) *
            ∏ ω : Fin 1 → Bool, conjPow (boolWeight ω) (f (fun i => if ω i then e.symm b i else e.symm a i))) =
          (∑ a ∈ X 0, ((w 0 a : ℝ) : ℂ) * f (e.symm a)) *
            star (∑ b ∈ X 0, ((w 0 b : ℝ) : ℂ) * f (e.symm b)) := by
        rw [Complex.star_def, map_sum (starRingEnd ℂ), Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hprod2 : ∏ ω : Fin 1 → Bool,
            conjPow (boolWeight ω) (f (fun i => if ω i then e.symm b i else e.symm a i)) =
            f (e.symm a) * star (f (e.symm b)) := by
          let eB : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
          rw [← Equiv.prod_comp eB.symm, Fintype.prod_bool]
          conv_lhs => rw [mul_comm]
          have hbf : boolWeight (eB.symm false) = 0 := by unfold boolWeight; simp [eB]
          have hbt : boolWeight (eB.symm true) = 1 := by unfold boolWeight; simp [eB]
          have h1 : (fun i : Fin 1 => if eB.symm false i then e.symm b i else e.symm a i) = e.symm a := by
            ext i; fin_cases i; simp [eB, e]
          have h2 : (fun i : Fin 1 => if eB.symm true i then e.symm b i else e.symm a i) = e.symm b := by
            ext i; fin_cases i; simp [eB, e]
          rw [hbf, hbt, h1, h2, conjPow_zero, conjPow_one]
        rw [hprod2, Complex.ofReal_mul, map_mul, Complex.conj_ofReal, ← Complex.star_def]
        ring
      rw [hrhs, ← hsq]
      calc ‖c‖ ^ 2 * ‖∑ a ∈ X 0, ((w 0 a : ℝ) : ℂ) * f (e.symm a)‖ ^ 2
          ≤ 1 * ‖∑ a ∈ X 0, ((w 0 a : ℝ) : ℂ) * f (e.symm a)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hpow1 (sq_nonneg _)
        _ = ‖∑ a ∈ X 0, ((w 0 a : ℝ) : ℂ) * f (e.symm a)‖ ^ 2 := one_mul _
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have := hsum 0
      rw [hne, Finset.sum_empty] at this
      linarith
  | succ k ih =>
    intro X w hw hsum f g hg hg_ind
    let E : (Fin (k + 2) → α) ≃ α × (Fin (k + 1) → α) :=
      { toFun := fun v => (v 0, Fin.tail v)
        invFun := fun p => Fin.cons (α := fun _ => α) p.1 p.2
        left_inv := fun v => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨a, t⟩ => by ext <;> rfl }
    have hpi : Fintype.piFinset X =
        (X 0 ×ˢ Fintype.piFinset (fun i : Fin (k + 1) => X i.succ)).map E.symm.toEmbedding := by
      ext v
      simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply]
      constructor
      · intro hv; exact ⟨E v, ⟨hv 0, fun i => hv i.succ⟩, E.symm_apply_apply v⟩
      · rintro ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ i
        cases i using Fin.cases with
        | zero => exact ha
        | succ j => exact ht j
    have hne0 : (X 0).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := hsum 0
      rw [h, Finset.sum_empty] at this
      linarith
    obtain ⟨a₀, _⟩ := hne0
    let Ptail := Fintype.piFinset (fun i : Fin (k + 1) => X i.succ)
    have hPsum : ∑ t ∈ Ptail, ∏ i : Fin (k + 1), w i.succ (t i) = 1 := by
      rw [sum_piFinset_prod_univ]
      exact Finset.prod_eq_one fun i _ => hsum i.succ
    -- Factor out `g 0 (Fin.cons a₀ t)` (independent of `a`), then CS in `t`
    have hlhs_rew :
        ∑ v ∈ Fintype.piFinset X, ((∏ i, w i (v i) : ℝ) : ℂ) * (f v * ∏ i, g i v) =
        ∑ t ∈ Ptail, ((∏ i : Fin (k + 1), w i.succ (t i) : ℝ) : ℂ) *
          (g 0 (Fin.cons (α := fun _ => α) a₀ t) *
            ∑ a ∈ X 0, ((w 0 a : ℝ) : ℂ) *
              (f (Fin.cons (α := fun _ => α) a t) * ∏ i : Fin (k + 1), g i.succ (Fin.cons (α := fun _ => α) a t))) := by
      rw [hpi, Finset.sum_map, Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [Equiv.toEmbedding_apply, E, Equiv.coe_fn_symm_mk]
      conv_lhs =>
        rw [Fin.prod_univ_succ (f := fun i => w i _)]
        arg 2
        rw [Fin.prod_univ_succ (f := fun i => g i _)]
      simp only [Fin.cons_zero, Fin.cons_succ, Complex.ofReal_mul]
      have hg0 : g 0 (Fin.cons (α := fun _ => α) a t) = g 0 (Fin.cons (α := fun _ => α) a₀ t) :=
        hg_ind 0 (Fin.cons (α := fun _ => α) a t) (Fin.cons (α := fun _ => α) a₀ t) fun j hj => by
          cases j using Fin.cases with
          | zero => exact absurd rfl hj
          | succ r => rfl
      rw [hg0]
      ring
    -- CS in `t`, dropping `‖g 0‖ ≤ 1`, then expand square over `a, b ∈ X 0`
    have hcs1 :
        ‖∑ v ∈ Fintype.piFinset X, ((∏ i, w i (v i) : ℝ) : ℂ) * (f v * ∏ i, g i v)‖ ^ 2 ≤
        ∑ a ∈ X 0, ∑ b ∈ X 0, (w 0 a * w 0 b) *
          ‖∑ t ∈ Ptail, ((∏ i : Fin (k + 1), w i.succ (t i) : ℝ) : ℂ) *
            ((f (Fin.cons a t) * star (f (Fin.cons b t))) *
              ∏ i : Fin (k + 1), (g i.succ (Fin.cons a t) * star (g i.succ (Fin.cons b t))))‖ := by
      rw [hlhs_rew]
      have h1 := norm_sum_sq_le_of_prob Ptail
        (fun t => ∏ i : Fin (k + 1), w i.succ (t i))
        (fun t _ => Finset.prod_nonneg fun i _ => hw i.succ (t i))
        hPsum
        (fun t => g 0 (Fin.cons a₀ t) *
          ∑ a ∈ X 0, ((w 0 a : ℝ) : ℂ) *
            (f (Fin.cons a t) * ∏ i : Fin (k + 1), g i.succ (Fin.cons a t)))
      have h2 : ∑ t ∈ Ptail, (∏ i : Fin (k + 1), w i.succ (t i)) *
          ‖g 0 (Fin.cons a₀ t) *
            ∑ a ∈ X 0, ((w 0 a : ℝ) : ℂ) *
              (f (Fin.cons a t) * ∏ i : Fin (k + 1), g i.succ (Fin.cons a t))‖ ^ 2 ≤
          ∑ t ∈ Ptail, (∏ i : Fin (k + 1), w i.succ (t i)) *
            ‖∑ a ∈ X 0, ((w 0 a : ℝ) : ℂ) *
              (f (Fin.cons a t) * ∏ i : Fin (k + 1), g i.succ (Fin.cons a t))‖ ^ 2 := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [norm_mul, mul_pow]
        have hgn : ‖g 0 (Fin.cons a₀ t)‖ ^ 2 ≤ 1 := by
          have := hg 0 (Fin.cons a₀ t); nlinarith [norm_nonneg (g 0 (Fin.cons a₀ t))]
        have hwn : 0 ≤ ∏ i : Fin (k + 1), w i.succ (t i) :=
          Finset.prod_nonneg fun i _ => hw i.succ (t i)
        refine mul_le_mul_of_nonneg_left ?_ hwn
        calc ‖g 0 (Fin.cons a₀ t)‖ ^ 2 * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hgn (sq_nonneg _)
          _ = _ := one_mul _
      have h3 : (∑ t ∈ Ptail, (∏ i : Fin (k + 1), w i.succ (t i)) *
            ‖∑ a ∈ X 0, ((w 0 a : ℝ) : ℂ) *
              (f (Fin.cons a t) * ∏ i : Fin (k + 1), g i.succ (Fin.cons a t))‖ ^ 2) =
          (∑ a ∈ X 0, ∑ b ∈ X 0, ((w 0 a * w 0 b : ℝ) : ℂ) *
            ∑ t ∈ Ptail, ((∏ i : Fin (k + 1), w i.succ (t i) : ℝ) : ℂ) *
              ((f (Fin.cons a t) * star (f (Fin.cons b t))) *
                ∏ i : Fin (k + 1), (g i.succ (Fin.cons a t) * star (g i.succ (Fin.cons b t))))).re := by
        have hpt : ∀ t : Fin (k + 1) → α,
            ((‖∑ a ∈ X 0, ((w 0 a : ℝ) : ℂ) *
                (f (Fin.cons a t) * ∏ i : Fin (k + 1), g i.succ (Fin.cons a t))‖ ^ 2 : ℝ) : ℂ) =
            ∑ a ∈ X 0, ∑ b ∈ X 0, ((w 0 a * w 0 b : ℝ) : ℂ) *
              ((f (Fin.cons a t) * star (f (Fin.cons b t))) *
                ∏ i : Fin (k + 1), (g i.succ (Fin.cons a t) * star (g i.succ (Fin.cons b t)))) := by
          intro t
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
            map_sum (starRingEnd ℂ), Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.prod_mul_distrib, map_mul, map_mul, map_prod (starRingEnd ℂ), Complex.conj_ofReal]
          simp only [Complex.ofReal_mul, ← Complex.star_def]
          ring
        have htot :
            ((∑ t ∈ Ptail, (∏ i : Fin (k + 1), w i.succ (t i)) *
              ‖∑ a ∈ X 0, ((w 0 a : ℝ) : ℂ) *
                (f (Fin.cons a t) * ∏ i : Fin (k + 1), g i.succ (Fin.cons a t))‖ ^ 2 : ℝ) : ℂ) =
            ∑ a ∈ X 0, ∑ b ∈ X 0, ((w 0 a * w 0 b : ℝ) : ℂ) *
              ∑ t ∈ Ptail, ((∏ i : Fin (k + 1), w i.succ (t i) : ℝ) : ℂ) *
                ((f (Fin.cons a t) * star (f (Fin.cons b t))) *
                  ∏ i : Fin (k + 1), (g i.succ (Fin.cons a t) * star (g i.succ (Fin.cons b t)))) := by
          rw [Complex.ofReal_sum]
          simp_rw [Complex.ofReal_mul, hpt, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun t _ => by rw [Complex.ofReal_mul]; ring
        rw [← htot, Complex.ofReal_re]
      refine h1.trans (h2.trans ?_)
      rw [h3]
      calc (∑ a ∈ X 0, ∑ b ∈ X 0, ((w 0 a * w 0 b : ℝ) : ℂ) * _).re
          = ∑ a ∈ X 0, ∑ b ∈ X 0, (w 0 a * w 0 b) *
              (∑ t ∈ Ptail, ((∏ i : Fin (k + 1), w i.succ (t i) : ℝ) : ℂ) *
                ((f (Fin.cons a t) * star (f (Fin.cons b t))) *
                  ∏ i : Fin (k + 1), (g i.succ (Fin.cons a t) * star (g i.succ (Fin.cons b t))))).re := by
            simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero]
        _ ≤ ∑ a ∈ X 0, ∑ b ∈ X 0, (w 0 a * w 0 b) *
              ‖∑ t ∈ Ptail, ((∏ i : Fin (k + 1), w i.succ (t i) : ℝ) : ℂ) *
                ((f (Fin.cons a t) * star (f (Fin.cons b t))) *
                  ∏ i : Fin (k + 1), (g i.succ (Fin.cons a t) * star (g i.succ (Fin.cons b t))))‖ :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (mul_nonneg (hw 0 a) (hw 0 b))
    -- Raise both sides of `hcs1` to `2 ^ (k + 1)`, apply Jensen in `(a, b)`, then IH!
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    rw [hpow, pow_mul]
    have hstep2 : (‖∑ v ∈ Fintype.piFinset X, ((∏ i, w i (v i) : ℝ) : ℂ) * (f v * ∏ i, g i v)‖ ^ 2) ^ (2 ^ (k + 1)) ≤
        ∑ a ∈ X 0, ∑ b ∈ X 0, (w 0 a * w 0 b) *
          ‖∑ t ∈ Ptail, ((∏ i : Fin (k + 1), w i.succ (t i) : ℝ) : ℂ) *
            ((f (Fin.cons a t) * star (f (Fin.cons b t))) *
              ∏ i : Fin (k + 1), (g i.succ (Fin.cons a t) * star (g i.succ (Fin.cons b t))))‖ ^ (2 ^ (k + 1)) := by
      refine (pow_le_pow_left₀ (sq_nonneg _) hcs1 (2 ^ (k + 1))).trans ?_
      rw [← Finset.sum_product']
      have hj := sum_mul_pow_le_of_prob (X 0 ×ˢ X 0)
        (fun p => w 0 p.1 * w 0 p.2)
        (fun p _ => mul_nonneg (hw 0 p.1) (hw 0 p.2))
        (by rw [Finset.sum_product, ← Finset.sum_mul_sum, hsum 0, mul_one])
        (fun p => ‖∑ t ∈ Ptail, ((∏ i : Fin (k + 1), w i.succ (t i) : ℝ) : ℂ) *
          ((f (Fin.cons p.1 t) * star (f (Fin.cons p.2 t))) *
            ∏ i : Fin (k + 1), (g i.succ (Fin.cons p.1 t) * star (g i.succ (Fin.cons p.2 t))))‖)
        (fun _ _ => norm_nonneg _) (2 ^ (k + 1))
      rw [← Finset.sum_product']
      exact hj
    refine hstep2.trans ?_
    have hih : ∀ a b : α,
        ‖∑ t ∈ Ptail, ((∏ i : Fin (k + 1), w i.succ (t i) : ℝ) : ℂ) *
          ((f (Fin.cons a t) * star (f (Fin.cons b t))) *
            ∏ i : Fin (k + 1), (g i.succ (Fin.cons a t) * star (g i.succ (Fin.cons b t))))‖ ^ (2 ^ (k + 1)) ≤
        (∑ t₀ ∈ Ptail, ∑ t₁ ∈ Ptail,
          ((∏ i : Fin (k + 1), w i.succ (t₀ i) * w i.succ (t₁ i) : ℝ) : ℂ) *
            ∏ ω : Fin (k + 1) → Bool,
              conjPow (boolWeight ω)
                (f (Fin.cons a (fun i => if ω i then t₁ i else t₀ i)) *
                 star (f (Fin.cons b (fun i => if ω i then t₁ i else t₀ i))))).re := by
      intro a b
      refine ih (by omega : 1 ≤ k + 1) (fun i => X i.succ) (fun i => w i.succ) (fun i => hw i.succ) (fun i => hsum i.succ)
        (fun t => f (Fin.cons a t) * star (f (Fin.cons b t)))
        (fun i t => g i.succ (Fin.cons a t) * star (g i.succ (Fin.cons b t)))
        (fun i t => by
          rw [norm_mul, norm_star]
          have h1 := hg i.succ (Fin.cons a t)
          have h2 := hg i.succ (Fin.cons b t)
          nlinarith [norm_nonneg (g i.succ (Fin.cons a t)), norm_nonneg (g i.succ (Fin.cons b t))])
        (fun i t₁ t₂ hEq => by
          have ha : g i.succ (Fin.cons a t₁) = g i.succ (Fin.cons a t₂) :=
            hg_ind i.succ (Fin.cons a t₁) (Fin.cons a t₂) fun j hj => by
              cases j using Fin.cases with
              | zero => rfl
              | succ r => exact hEq r (fun hr => hj (congrArg Fin.succ hr))
          have hb : g i.succ (Fin.cons b t₁) = g i.succ (Fin.cons b t₂) :=
            hg_ind i.succ (Fin.cons b t₁) (Fin.cons b t₂) fun j hj => by
              cases j using Fin.cases with
              | zero => rfl
              | succ r => exact hEq r (fun hr => hj (congrArg Fin.succ hr))
          rw [ha, hb])
    have hsum_le :
        ∑ a ∈ X 0, ∑ b ∈ X 0, (w 0 a * w 0 b) *
          ‖∑ t ∈ Ptail, ((∏ i : Fin (k + 1), w i.succ (t i) : ℝ) : ℂ) *
            ((f (Fin.cons a t) * star (f (Fin.cons b t))) *
              ∏ i : Fin (k + 1), (g i.succ (Fin.cons a t) * star (g i.succ (Fin.cons b t))))‖ ^ (2 ^ (k + 1)) ≤
        ∑ a ∈ X 0, ∑ b ∈ X 0, (w 0 a * w 0 b) *
          (∑ t₀ ∈ Ptail, ∑ t₁ ∈ Ptail,
            ((∏ i : Fin (k + 1), w i.succ (t₀ i) * w i.succ (t₁ i) : ℝ) : ℂ) *
              ∏ ω : Fin (k + 1) → Bool,
                conjPow (boolWeight ω)
                  (f (Fin.cons a (fun i => if ω i then t₁ i else t₀ i)) *
                   star (f (Fin.cons b (fun i => if ω i then t₁ i else t₀ i))))).re :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (hih a b) (mul_nonneg (hw 0 a) (hw 0 b))
    refine hsum_le.trans (le_of_eq ?_)
    -- Match RHS algebraically!
    rw [hpi, Finset.sum_map]
    simp_rw [Finset.sum_map, Finset.sum_product]
    conv_rhs =>
      arg 1; arg 2; ext a
      rw [Finset.sum_comm]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₀ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    dsimp only [Equiv.toEmbedding_apply, E, Equiv.coe_fn_symm_mk]
    conv_rhs =>
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    -- Show the two `∏ ω` products are identical!
    have hprod_eq :
        ∏ ω : Fin (k + 1) → Bool,
          conjPow (boolWeight ω)
            (f (Fin.cons (α := fun _ => α) a (fun i => if ω i then t₁ i else t₀ i)) *
             star (f (Fin.cons (α := fun _ => α) b (fun i => if ω i then t₁ i else t₀ i)))) =
        ∏ ω : Fin (k + 2) → Bool,
          conjPow (boolWeight ω)
            (f (fun i => if ω i then Fin.cons (α := fun _ => α) b t₁ i else Fin.cons (α := fun _ => α) a t₀ i)) := by
      let EB : (Fin (k + 2) → Bool) ≃ Bool × (Fin (k + 1) → Bool) :=
        { toFun := fun ω => (ω 0, Fin.tail ω)
          invFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
          left_inv := fun ω => by ext i; cases i using Fin.cases <;> rfl
          right_inv := fun ⟨c, τ⟩ => by ext <;> rfl }
      rw [← Equiv.prod_comp EB.symm, Fintype.prod_prod_type, Fintype.prod_bool]
      conv_rhs => rw [mul_comm]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun τ _ => ?_
      dsimp only [EB, Equiv.coe_fn_symm_mk]
      rw [conjPow_mul, ← conjPow_one, ← conjPow_add]
      have hw0 : boolWeight (Fin.cons (α := fun _ => Bool) false τ) = boolWeight τ := by
        unfold boolWeight
        refine Finset.card_bij
          (fun i (hi : i ∈ Finset.univ.filter (fun i : Fin (k + 2) => Fin.cons (α := fun _ => Bool) false τ i = true)) =>
            i.pred (by
              intro h0
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, Fin.cons_zero,
                Bool.false_eq_true] at hi)) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          cases i using Fin.cases with
          | zero => simp at hi
          | succ j => simpa using hi
        · intro i₁ hi₁ i₂ hi₂ heq
          cases i₁ using Fin.cases with
          | zero => simp at hi₁
          | succ j₁ =>
            cases i₂ using Fin.cases with
            | zero => simp at hi₂
            | succ j₂ => simp only [Fin.pred_succ] at heq; rw [heq]
        · intro j hj; refine ⟨j.succ, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; simpa using hj
      have hw1 : boolWeight (Fin.cons (α := fun _ => Bool) true τ) = boolWeight τ + 1 := by
        unfold boolWeight
        have h0 : (0 : Fin (k + 2)) ∈ Finset.univ.filter (fun i : Fin (k + 2) => Fin.cons (α := fun _ => Bool) true τ i = true) := by simp
        rw [← Finset.card_erase_add_one h0]; congr 1
        refine Finset.card_bij
          (fun i (hi : i ∈ (Finset.univ.filter (fun i : Fin (k + 2) => Fin.cons (α := fun _ => Bool) true τ i = true)).erase 0) =>
            i.pred (Finset.ne_of_mem_erase hi)) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          cases i using Fin.cases with
          | zero => exact absurd rfl hi.1
          | succ j => simpa using hi.2
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_erase] at hi₁ hi₂
          cases i₁ using Fin.cases with
          | zero => exact absurd rfl hi₁.1
          | succ j₁ =>
            cases i₂ using Fin.cases with
            | zero => exact absurd rfl hi₂.1
            | succ j₂ => simp only [Fin.pred_succ] at heq; rw [heq]
        · intro j hj; refine ⟨j.succ, ?_, by simp⟩
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨Fin.succ_ne_zero j, by simpa using hj⟩
      have ha_eq : (fun i : Fin (k + 2) => if Fin.cons (α := fun _ => Bool) false τ i then Fin.cons (α := fun _ => α) b t₁ i else Fin.cons (α := fun _ => α) a t₀ i) =
          Fin.cons (α := fun _ => α) a (fun i => if τ i then t₁ i else t₀ i) := by
        ext i; cases i using Fin.cases <;> simp
      have hb_eq : (fun i : Fin (k + 2) => if Fin.cons (α := fun _ => Bool) true τ i then Fin.cons (α := fun _ => α) b t₁ i else Fin.cons (α := fun _ => α) a t₀ i) =
          Fin.cons (α := fun _ => α) b (fun i => if τ i then t₁ i else t₀ i) := by
        ext i; cases i using Fin.cases <;> simp
      rw [hw0, hw1, ha_eq, hb_eq]
    rw [hprod_eq]
    ring

private lemma boxInner_perm_eq {k : ℕ} (e : Fin (k + 1) ≃ Fin (k + 1))
    (μ : Fin (k + 1) → DirWeight) (u : (Fin (k + 1) → Bool) → ℤ → ℂ) :
    boxInner μ u = boxInner (μ ∘ e) (fun ω => u (ω ∘ e.symm)) := by
  unfold boxInner
  let Ev : (Fin (k + 1) → ℤ) ≃ (Fin (k + 1) → ℤ) :=
    { toFun := fun v => v ∘ e
      invFun := fun v => v ∘ e.symm
      left_inv := fun v => by ext i; simp
      right_inv := fun v => by ext i; simp }
  have hpi : Fintype.piFinset (fun i => ((μ ∘ e) i).supp) =
      (Fintype.piFinset (fun i => (μ i).supp)).map Ev.toEmbedding := by
    ext v
    simp only [Fintype.mem_piFinset, Finset.mem_map, Equiv.toEmbedding_apply, Function.comp_apply]
    constructor
    · intro hv; exact ⟨Ev.symm v, fun i => by simpa [Ev] using hv (e.symm i), Ev.apply_symm_apply v⟩
    · rintro ⟨w, hw, rfl⟩ i; exact hw (e i)
  rw [hpi, Finset.sum_map]
  simp_rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  dsimp only [Equiv.toEmbedding_apply, Ev, Equiv.coe_fn_mk, Function.comp_apply]
  rw [Equiv.prod_comp e (fun i => (μ i).w (h i) * (μ i).w (h' i))]
  congr 1
  refine tsum_congr fun x => ?_
  let EB : (Fin (k + 1) → Bool) ≃ (Fin (k + 1) → Bool) :=
    { toFun := fun ω => ω ∘ e.symm
      invFun := fun ω => ω ∘ e
      left_inv := fun ω => by ext i; simp
      right_inv := fun ω => by ext i; simp }
  rw [← Equiv.prod_comp EB]
  refine Finset.prod_congr rfl fun ω _ => ?_
  have hbw : boolWeight (EB ω) = boolWeight ω := by
    unfold boolWeight
    refine Finset.card_bij (fun i _ => e.symm i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, EB] at hi ⊢; exact hi
    · intro i₁ _ i₂ _ h12; exact e.symm.injective h12
    · intro j hj; refine ⟨e j, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, EB] at hj ⊢; simpa using hj
  have hsum_e : ∑ i : Fin (k + 1), (if (EB ω) i then h' i else h i) =
      ∑ i : Fin (k + 1), (if ω i then h' (e i) else h (e i)) := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [EB, Equiv.coe_fn_mk, Function.comp_apply, Equiv.symm_apply_apply]
  rw [hbw, hsum_e]
  rfl

private noncomputable def boxSplitA {k : ℕ} (μ' : Fin (k + 1) → DirWeight)
    (U : Bool → (Fin k → Bool) → ℤ → ℂ) (b : Bool) (ht ht' : Fin k → ℤ) (x : ℤ) : ℂ :=
  ∑ a ∈ (μ' 0).supp, ((μ' 0).w a : ℂ) *
    ∏ τ : Fin k → Bool,
      conjPow (boolWeight τ)
        (U b τ (x + a + ∑ i : Fin k, if τ i then ht' i else ht i))

private lemma boxSplitA_supp {k : ℕ} {B : Finset ℤ} (μ' : Fin (k + 1) → DirWeight)
    (U : Bool → (Fin k → Bool) → ℤ → ℂ) (hU : ∀ b τ, SupportedOn B (U b τ))
    (b : Bool) (ht ht' : Fin k → ℤ) :
    SupportedOn (((B ×ˢ (μ' 0).supp).image (fun p => p.1 - p.2)).image (fun y => y - ∑ i : Fin k, ht i))
      (boxSplitA μ' U b ht ht') := by
  intro x hx
  refine Finset.sum_eq_zero fun a ha => ?_
  have hnot : x + a + ∑ i : Fin k, ht i ∉ B := by
    intro hB
    apply hx
    have h1 : x + ∑ i : Fin k, ht i ∈ (B ×ˢ (μ' 0).supp).image (fun p => p.1 - p.2) :=
      Finset.mem_image.mpr ⟨(x + a + ∑ i : Fin k, ht i, a), Finset.mem_product.mpr ⟨hB, ha⟩, by ring⟩
    exact Finset.mem_image.mpr ⟨x + ∑ i : Fin k, ht i, h1, by ring⟩
  have hz : ∏ τ : Fin k → Bool,
      conjPow (boolWeight τ) (U b τ (x + a + ∑ i : Fin k, if τ i then ht' i else ht i)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) ?_
    have hbw0 : boolWeight (fun _ : Fin k => false) = 0 := by unfold boolWeight; simp
    simp only [hbw0, conjPow_zero, Bool.false_eq_true, ↓reduceIte]
    exact hU b (fun _ => false) _ hnot
  rw [hz, mul_zero]

private lemma boxInner_split_zero {k : ℕ} {B : Finset ℤ} (μ' : Fin (k + 1) → DirWeight)
    (u : (Fin (k + 1) → Bool) → ℤ → ℂ) (hu : ∀ ω, SupportedOn B (u ω)) :
    let Ptail := Fintype.piFinset (fun i : Fin k => (μ' i.succ).supp)
    let wTail : (Fin k → ℤ) → (Fin k → ℤ) → ℝ := fun ht ht' =>
      ∏ i : Fin k, (μ' i.succ).w (ht i) * (μ' i.succ).w (ht' i)
    let U : Bool → (Fin k → Bool) → ℤ → ℂ := fun b τ => u (Fin.cons (α := fun _ => Bool) b τ)
    boxInner μ' u =
      ∑ ht ∈ Ptail, ∑ ht' ∈ Ptail, ((wTail ht ht' : ℝ) : ℂ) *
        ∑' x : ℤ, boxSplitA μ' U false ht ht' x * star (boxSplitA μ' U true ht ht' x) := by
  intro Ptail wTail U
  unfold boxInner
  let E0 : (Fin (k + 1) → ℤ) ≃ ℤ × (Fin k → ℤ) :=
    { toFun := fun v => (v 0, Fin.tail v)
      invFun := fun p => Fin.cons (α := fun _ => ℤ) p.1 p.2
      left_inv := fun v => by ext i; cases i using Fin.cases <;> rfl
      right_inv := fun ⟨a, t⟩ => by ext <;> rfl }
  have hpi : Fintype.piFinset (fun i : Fin (k + 1) => (μ' i).supp) =
      ((μ' 0).supp ×ˢ Ptail).map E0.symm.toEmbedding := by
    ext v
    simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply, Ptail]
    constructor
    · intro hv; exact ⟨E0 v, ⟨hv 0, fun i => hv i.succ⟩, E0.symm_apply_apply v⟩
    · rintro ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ i
      cases i using Fin.cases with
      | zero => exact ha
      | succ j => exact ht j
  rw [hpi, Finset.sum_map]
  simp_rw [Finset.sum_map, Finset.sum_product]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext ht
    arg 2; ext a
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext ht
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ht _ => Finset.sum_congr rfl fun ht' _ => ?_
  have hterm_eq : ∀ a a' x : ℤ,
      ∏ ω : Fin (k + 1) → Bool,
        conjPow (boolWeight ω) (u ω (x + ∑ i : Fin (k + 1), if ω i then Fin.cons (α := fun _ => ℤ) a' ht' i else Fin.cons (α := fun _ => ℤ) a ht i)) =
      (∏ τ : Fin k → Bool, conjPow (boolWeight τ) (U false τ (x + a + ∑ i : Fin k, if τ i then ht' i else ht i))) *
      star (∏ τ : Fin k → Bool, conjPow (boolWeight τ) (U true τ (x + a' + ∑ i : Fin k, if τ i then ht' i else ht i))) := by
    intro a a' x
    let EB : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
      { toFun := fun ω => (ω 0, Fin.tail ω)
        invFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
        left_inv := fun ω => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨c, τ⟩ => by ext <;> rfl }
    rw [← Equiv.prod_comp EB.symm, Fintype.prod_prod_type, Fintype.prod_bool]
    conv_lhs => rw [mul_comm]
    rw [Complex.star_def, map_prod (starRingEnd ℂ)]
    simp_rw [← Complex.star_def]
    congr 1
    · refine Finset.prod_congr rfl fun τ _ => ?_
      dsimp only [EB, Equiv.coe_fn_symm_mk, U]
      have hw0 : boolWeight (Fin.cons (α := fun _ => Bool) false τ) = boolWeight τ := by
        unfold boolWeight
        refine Finset.card_bij
          (fun i (hi : i ∈ Finset.univ.filter (fun i : Fin (k + 1) => Fin.cons (α := fun _ => Bool) false τ i = true)) =>
            i.pred (by
              intro h0
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, Fin.cons_zero,
                Bool.false_eq_true] at hi)) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          cases i using Fin.cases with
          | zero => simp at hi
          | succ j => simpa using hi
        · intro i₁ hi₁ i₂ hi₂ heq
          cases i₁ using Fin.cases with
          | zero => simp at hi₁
          | succ j₁ =>
            cases i₂ using Fin.cases with
            | zero => simp at hi₂
            | succ j₂ => simp only [Fin.pred_succ] at heq; rw [heq]
        · intro j hj; refine ⟨j.succ, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; simpa using hj
      have hs0 : x + ∑ i : Fin (k + 1), (if Fin.cons (α := fun _ => Bool) false τ i then Fin.cons (α := fun _ => ℤ) a' ht' i else Fin.cons (α := fun _ => ℤ) a ht i) =
          x + a + ∑ i : Fin k, (if τ i then ht' i else ht i) := by
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, Fin.cons_succ]; ring
      rw [hw0, hs0]
    · refine Finset.prod_congr rfl fun τ _ => ?_
      dsimp only [EB, Equiv.coe_fn_symm_mk, U]
      have hw1 : boolWeight (Fin.cons (α := fun _ => Bool) true τ) = boolWeight τ + 1 := by
        unfold boolWeight
        have h0 : (0 : Fin (k + 1)) ∈ Finset.univ.filter (fun i : Fin (k + 1) => Fin.cons (α := fun _ => Bool) true τ i = true) := by simp
        rw [← Finset.card_erase_add_one h0]; congr 1
        refine Finset.card_bij
          (fun i (hi : i ∈ (Finset.univ.filter (fun i : Fin (k + 1) => Fin.cons (α := fun _ => Bool) true τ i = true)).erase 0) =>
            i.pred (Finset.ne_of_mem_erase hi)) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          cases i using Fin.cases with
          | zero => exact absurd rfl hi.1
          | succ j => simpa using hi.2
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_erase] at hi₁ hi₂
          cases i₁ using Fin.cases with
          | zero => exact absurd rfl hi₁.1
          | succ j₁ =>
            cases i₂ using Fin.cases with
            | zero => exact absurd rfl hi₂.1
            | succ j₂ => simp only [Fin.pred_succ] at heq; rw [heq]
        · intro j hj; refine ⟨j.succ, ?_, by simp⟩
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨Fin.succ_ne_zero j, by simpa using hj⟩
      have hs1 : x + ∑ i : Fin (k + 1), (if Fin.cons (α := fun _ => Bool) true τ i then Fin.cons (α := fun _ => ℤ) a' ht' i else Fin.cons (α := fun _ => ℤ) a ht i) =
          x + a' + ∑ i : Fin k, (if τ i then ht' i else ht i) := by
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, ↓reduceIte, Fin.cons_succ]; ring
      rw [hw1, hs1, ← conjPow_star]
  have hsumm : ∀ a a' : ℤ, Summable (fun x : ℤ =>
      ((μ' 0).w a : ℂ) * ((μ' 0).w a' : ℂ) *
        ((∏ τ : Fin k → Bool, conjPow (boolWeight τ) (U false τ (x + a + ∑ i : Fin k, if τ i then ht' i else ht i))) *
         star (∏ τ : Fin k → Bool, conjPow (boolWeight τ) (U true τ (x + a' + ∑ i : Fin k, if τ i then ht' i else ht i))))) := by
    intro a a'
    refine summable_of_ne_finset_zero (s := B.image (fun y => y - (a + ∑ i : Fin k, ht i))) fun x hx => ?_
    have hnot : x + a + ∑ i : Fin k, ht i ∉ B := fun hB =>
      hx (Finset.mem_image.mpr ⟨x + a + ∑ i : Fin k, ht i, hB, by ring⟩)
    have hz : ∏ τ : Fin k → Bool,
        conjPow (boolWeight τ) (U false τ (x + a + ∑ i : Fin k, if τ i then ht' i else ht i)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) ?_
      have hbw0 : boolWeight (fun _ : Fin k => false) = 0 := by unfold boolWeight; simp
      simp only [hbw0, conjPow_zero, Bool.false_eq_true, ↓reduceIte]
      exact hu (Fin.cons (α := fun _ => Bool) false (fun _ => false)) _ hnot
    rw [hz, zero_mul, mul_zero]
  have hlhs_w :
      ∑ a ∈ (μ' 0).supp, ∑ a' ∈ (μ' 0).supp,
        ((∏ i : Fin (k + 1), (μ' i).w (E0.symm.toEmbedding (a, ht) i) * (μ' i).w (E0.symm.toEmbedding (a', ht') i) : ℝ) : ℂ) *
          ∑' x : ℤ, ∏ ω : Fin (k + 1) → Bool,
            conjPow (boolWeight ω) (u ω (x + ∑ i : Fin (k + 1), if ω i then E0.symm.toEmbedding (a', ht') i else E0.symm.toEmbedding (a, ht) i)) =
      ((wTail ht ht' : ℝ) : ℂ) *
        ∑ a ∈ (μ' 0).supp, ∑ a' ∈ (μ' 0).supp,
          ∑' x : ℤ, ((μ' 0).w a : ℂ) * ((μ' 0).w a' : ℂ) *
            ((∏ τ : Fin k → Bool, conjPow (boolWeight τ) (U false τ (x + a + ∑ i : Fin k, if τ i then ht' i else ht i))) *
             star (∏ τ : Fin k → Bool, conjPow (boolWeight τ) (U true τ (x + a' + ∑ i : Fin k, if τ i then ht' i else ht i)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    dsimp only [Equiv.toEmbedding_apply, E0, Equiv.coe_fn_symm_mk]
    simp_rw [hterm_eq, tsum_mul_left]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Complex.ofReal_mul, wTail]
    ring
  rw [hlhs_w]
  congr 1
  have hinner : ∀ a : ℤ,
      ∑ a' ∈ (μ' 0).supp, ∑' x : ℤ, ((μ' 0).w a : ℂ) * ((μ' 0).w a' : ℂ) *
        ((∏ τ : Fin k → Bool, conjPow (boolWeight τ) (U false τ (x + a + ∑ i : Fin k, if τ i then ht' i else ht i))) *
         star (∏ τ : Fin k → Bool, conjPow (boolWeight τ) (U true τ (x + a' + ∑ i : Fin k, if τ i then ht' i else ht i)))) =
      ∑' x : ℤ, ∑ a' ∈ (μ' 0).supp, ((μ' 0).w a : ℂ) * ((μ' 0).w a' : ℂ) *
        ((∏ τ : Fin k → Bool, conjPow (boolWeight τ) (U false τ (x + a + ∑ i : Fin k, if τ i then ht' i else ht i))) *
         star (∏ τ : Fin k → Bool, conjPow (boolWeight τ) (U true τ (x + a' + ∑ i : Fin k, if τ i then ht' i else ht i)))) :=
    fun a => (Summable.tsum_finsetSum (fun a' _ => hsumm a a')).symm
  simp_rw [hinner]
  rw [← Summable.tsum_finsetSum (fun a _ => summable_sum fun a' _ => hsumm a a')]
  refine tsum_congr fun x => ?_
  dsimp only [boxSplitA]
  rw [Complex.star_def, map_sum (starRingEnd ℂ), Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.star_def]
  ring

private lemma boxInner_coord_cs {s : ℕ} (hs : 1 ≤ s) {B : Finset ℤ} (μ : Fin s → DirWeight)
    (j₀ : Fin s) (g : (Fin s → Bool) → ℤ → ℂ) (hg : ∀ ω, SupportedOn B (g ω)) :
    let g₀ : (Fin s → Bool) → ℤ → ℂ := fun ω => g (Function.update ω j₀ false)
    let g₁ : (Fin s → Bool) → ℤ → ℂ := fun ω => g (Function.update ω j₀ true)
    ‖boxInner μ g‖ ^ 2 ≤ (boxInner μ g₀).re * (boxInner μ g₁).re ∧
      0 ≤ (boxInner μ g₀).re ∧ 0 ≤ (boxInner μ g₁).re := by
  obtain ⟨k, hk⟩ : ∃ k, s = k + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
  subst hk
  let e : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap 0 j₀
  let μ' : Fin (k + 1) → DirWeight := μ ∘ e
  let g' : (Fin (k + 1) → Bool) → ℤ → ℂ := fun ω => g (ω ∘ e.symm)
  let U : Bool → (Fin k → Bool) → ℤ → ℂ := fun b τ => g' (Fin.cons (α := fun _ => Bool) b τ)
  have hU_supp : ∀ b τ, SupportedOn B (U b τ) := fun _ _ => hg _
  have hg0_eq : (fun ω => g (Function.update (ω ∘ e.symm) j₀ false)) =
      fun ω => U false (Fin.tail ω) := by
    ext ω x
    dsimp only [U, g']
    refine congrArg (fun v => g v x) ?_
    ext i
    by_cases hi : i = j₀
    · subst hi; simp [e]
    · simp only [Function.update_of_ne hi, Function.comp_apply]
      have hne0 : e.symm i ≠ 0 := by
        intro h0; apply hi
        have := congrArg e h0
        simpa [e] using this
      cases hq : e.symm i using Fin.cases with
      | zero => exact absurd hq hne0
      | succ r => simp [Fin.tail]
  have hg1_eq : (fun ω => g (Function.update (ω ∘ e.symm) j₀ true)) =
      fun ω => U true (Fin.tail ω) := by
    ext ω x
    dsimp only [U, g']
    refine congrArg (fun v => g v x) ?_
    ext i
    by_cases hi : i = j₀
    · subst hi; simp [e]
    · simp only [Function.update_of_ne hi, Function.comp_apply]
      have hne0 : e.symm i ≠ 0 := by
        intro h0; apply hi
        have := congrArg e h0
        simpa [e] using this
      cases hq : e.symm i using Fin.cases with
      | zero => exact absurd hq hne0
      | succ r => simp [Fin.tail]
  dsimp only
  rw [boxInner_perm_eq e μ g,
    boxInner_perm_eq e μ (fun ω => g (Function.update ω j₀ false)),
    boxInner_perm_eq e μ (fun ω => g (Function.update ω j₀ true))]
  rw [hg0_eq, hg1_eq]
  rw [boxInner_split_zero μ' g' (fun _ => hg _),
    boxInner_split_zero μ' (fun ω => U false (Fin.tail ω)) (fun _ => hU_supp _ _),
    boxInner_split_zero μ' (fun ω => U true (Fin.tail ω)) (fun _ => hU_supp _ _)]
  let Ptail := Fintype.piFinset (fun i : Fin k => (μ' i.succ).supp)
  let wTail : (Fin k → ℤ) → (Fin k → ℤ) → ℝ := fun ht ht' =>
    ∏ i : Fin k, (μ' i.succ).w (ht i) * (μ' i.succ).w (ht' i)
  let Sx : Finset ℤ :=
    (((B ×ˢ (μ' 0).supp).image (fun p => p.1 - p.2)) ×ˢ Ptail).image (fun p => p.1 - ∑ i : Fin k, p.2 i)
  have hSx : ∀ b ht ht', ht ∈ Ptail → SupportedOn Sx (boxSplitA μ' U b ht ht') := by
    intro b ht ht' hht x hx
    refine boxSplitA_supp μ' U hU_supp b ht ht' x fun hmem => hx ?_
    rcases Finset.mem_image.mp hmem with ⟨y, hy, rfl⟩
    exact Finset.mem_image.mpr ⟨(y, ht), Finset.mem_product.mpr ⟨hy, hht⟩, rfl⟩
  have htsum_eq : ∀ b₁ b₂ ht ht', ht ∈ Ptail →
      ∑' x : ℤ, boxSplitA μ' U b₁ ht ht' x * star (boxSplitA μ' U b₂ ht ht' x) =
      ∑ x ∈ Sx, boxSplitA μ' U b₁ ht ht' x * star (boxSplitA μ' U b₂ ht ht' x) := by
    intro b₁ b₂ ht ht' hht
    refine tsum_eq_sum fun x hx => ?_
    rw [hSx b₁ ht ht' hht x hx, zero_mul]
  have hA_const : ∀ (b₀ : Bool) (b : Bool) ht ht' x,
      boxSplitA μ' (fun b' τ => U b₀ (Fin.tail (Fin.cons (α := fun _ => Bool) b' τ))) b ht ht' x =
      boxSplitA μ' U b₀ ht ht' x := by
    intro b₀ b ht ht' x
    simp only [Fin.tail_cons]
    rfl
  dsimp only
  simp_rw [hA_const]
  let Dom := (Ptail ×ˢ Ptail) ×ˢ Sx
  have hlhs_fin :
      ∑ ht ∈ Ptail, ∑ ht' ∈ Ptail, ((wTail ht ht' : ℝ) : ℂ) *
        ∑' x : ℤ, boxSplitA μ' U false ht ht' x * star (boxSplitA μ' U true ht ht' x) =
      ∑ p ∈ Dom, ((wTail p.1.1 p.1.2 : ℝ) : ℂ) *
        (boxSplitA μ' U false p.1.1 p.1.2 p.2 * star (boxSplitA μ' U true p.1.1 p.1.2 p.2)) := by
    dsimp only [Dom]
    rw [Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun ht hht => Finset.sum_congr rfl fun ht' _ => ?_
    rw [htsum_eq false true ht ht' hht, Finset.mul_sum]
  have hdiag_fin : ∀ b₀ : Bool,
      (∑ ht ∈ Ptail, ∑ ht' ∈ Ptail, ((wTail ht ht' : ℝ) : ℂ) *
        ∑' x : ℤ, boxSplitA μ' U b₀ ht ht' x * star (boxSplitA μ' U b₀ ht ht' x)).re =
      ∑ p ∈ Dom, wTail p.1.1 p.1.2 * ‖boxSplitA μ' U b₀ p.1.1 p.1.2 p.2‖ ^ 2 := by
    intro b₀
    have hfin :
        ∑ ht ∈ Ptail, ∑ ht' ∈ Ptail, ((wTail ht ht' : ℝ) : ℂ) *
          ∑' x : ℤ, boxSplitA μ' U b₀ ht ht' x * star (boxSplitA μ' U b₀ ht ht' x) =
        ((∑ p ∈ Dom, wTail p.1.1 p.1.2 * ‖boxSplitA μ' U b₀ p.1.1 p.1.2 p.2‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [Dom]
      rw [Complex.ofReal_sum, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun ht hht => Finset.sum_congr rfl fun ht' _ => ?_
      rw [htsum_eq b₀ b₀ ht ht' hht, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
    rw [hfin, Complex.ofReal_re]
  rw [hlhs_fin, hdiag_fin false, hdiag_fin true]
  have hw_nn : ∀ p ∈ Dom, 0 ≤ wTail p.1.1 p.1.2 := fun p _ =>
    Finset.prod_nonneg fun i _ => mul_nonneg ((μ' i.succ).nonneg _) ((μ' i.succ).nonneg _)
  have hcs_main := norm_sum_mul_sq_le Dom (fun p => wTail p.1.1 p.1.2) hw_nn
    (fun p => boxSplitA μ' U false p.1.1 p.1.2 p.2) (fun p => boxSplitA μ' U true p.1.1 p.1.2 p.2)
  exact ⟨hcs_main,
    Finset.sum_nonneg fun p hp => mul_nonneg (hw_nn p hp) (sq_nonneg _),
    Finset.sum_nonneg fun p hp => mul_nonneg (hw_nn p hp) (sq_nonneg _)⟩

/-- Box-inner-product Gowers–Cauchy–Schwarz (`Peluse Lemma 2.3` / `KKL eq. (802)`). -/
lemma boxInner_le_gcs {s : ℕ} (hs : 1 ≤ s) {B : Finset ℤ} (μ : Fin s → DirWeight)
    (f : (Fin s → Bool) → ℤ → ℂ) (hf : ∀ ω, SupportedOn B (f ω)) :
    ‖boxInner μ f‖ ^ (2 ^ s) ≤ ∏ ω : Fin s → Bool, boxPowR μ (f ω) := by
  have hcoord := fun (j₀ : Fin s) (g : (Fin s → Bool) → ℤ → ℂ) (hg : ∀ ω, SupportedOn B (g ω)) =>
    boxInner_coord_cs hs μ j₀ g hg
  -- Iterate `hcoord` over `t = 0, 1, ..., s` coordinates using `‖boxInner‖`!
  suffices hiter : ∀ (t : ℕ) (ht : t ≤ s),
      ‖boxInner μ f‖ ^ (2 ^ t) ≤
        ∏ τ : Fin t → Bool,
          ‖boxInner μ (fun ω => f (fun i => if h : i.val < t then τ ⟨i.val, h⟩ else ω i))‖ by
    have hfull := hiter s le_rfl
    refine hfull.trans (le_of_eq ?_)
    refine Finset.prod_congr rfl fun τ _ => ?_
    have hconst : (fun ω : Fin s → Bool => f (fun i : Fin s => if h : i.val < s then τ ⟨i.val, h⟩ else ω i)) =
        fun _ => f τ := by
      ext ω x; exact congrArg (fun v => f v x) (funext fun i => by simp [i.isLt])
    rw [hconst, boxInner_const]
    have ⟨hreal, hnn⟩ := boxPow_real_nonneg hs μ (hf τ)
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg hnn]
  intro t ht
  induction t with
  | zero =>
    have h0 : ∏ τ : Fin 0 → Bool,
        ‖boxInner μ (fun ω => f (fun i => if h : i.val < 0 then τ ⟨i.val, h⟩ else ω i))‖ =
        ‖boxInner μ f‖ := by
      simp only [Finset.univ_unique, Finset.prod_singleton, Nat.not_lt_zero, ↓reduceDIte]
    rw [pow_zero, pow_one, h0]
  | succ t ih =>
    have ht' : t ≤ s := Nat.le_of_succ_le ht
    have hprev := ih ht'
    have hsq : ‖boxInner μ f‖ ^ (2 ^ (t + 1)) ≤
        ∏ τ : Fin t → Bool,
          ‖boxInner μ (fun ω => f (fun i => if h : i.val < t then τ ⟨i.val, h⟩ else ω i))‖ ^ 2 := by
      rw [pow_succ, pow_mul, Finset.prod_pow]
      exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hprev 2
    refine hsq.trans ?_
    let j₀ : Fin s := ⟨t, ht⟩
    let E : (Fin (t + 1) → Bool) ≃ Bool × (Fin t → Bool) :=
      { toFun := fun σ => (σ (Fin.last t), fun i => σ (Fin.castSucc i))
        invFun := fun p => Fin.snoc p.2 p.1
        left_inv := fun σ => by
          ext i; cases i using Fin.lastCases with
          | last => simp [Fin.snoc_last]
          | cast j => simp [Fin.snoc_castSucc]
        right_inv := fun ⟨b, τ⟩ => by
          ext i
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc] }
    rw [← Equiv.prod_comp E.symm, Fintype.prod_prod_type, Fintype.prod_bool]
    conv_rhs => rw [mul_comm]
    rw [← Finset.prod_mul_distrib]
    refine prod_le_prod_nonneg _ _ _ (fun _ _ => sq_nonneg _) fun τ _ => ?_
    let g : (Fin s → Bool) → ℤ → ℂ :=
      fun ω => f (fun i => if h : i.val < t then τ ⟨i.val, h⟩ else ω i)
    have ⟨hcs, hnn0, hnn1⟩ := hcoord j₀ g (fun ω => hf _)
    have hup0 : (fun ω => g (Function.update ω j₀ false)) =
        (fun ω => f (fun i => if h : i.val < t + 1 then E.symm (false, τ) ⟨i.val, h⟩ else ω i)) := by
      ext ω x
      dsimp only [g, E, Equiv.coe_fn_symm_mk]
      refine congrArg (fun v => f v x) ?_
      ext i
      by_cases hlt : i.val < t
      · have hlt1 : i.val < t + 1 := by omega
        have hcast : (⟨i.val, hlt1⟩ : Fin (t + 1)) = Fin.castSucc ⟨i.val, hlt⟩ := rfl
        simp only [eq_true hlt, eq_true hlt1, ↓reduceDIte, hcast, Fin.snoc_castSucc]
      · by_cases heq : i.val = t
        · have hi : i = j₀ := Fin.ext heq
          subst hi
          have hnot : ¬ (j₀.val < t) := by dsimp only [j₀]; omega
          have hlt1 : j₀.val < t + 1 := by dsimp only [j₀]; omega
          have hlast : (⟨j₀.val, hlt1⟩ : Fin (t + 1)) = Fin.last t := Fin.ext rfl
          simp only [eq_false hnot, eq_true hlt1, ↓reduceDIte, Function.update_self, hlast, Fin.snoc_last]
        · have hne : i ≠ j₀ := fun h => heq (congrArg Fin.val h)
          have hnot1 : ¬ (i.val < t + 1) := by omega
          simp only [eq_false hlt, eq_false hnot1, ↓reduceDIte, Function.update_of_ne hne]
    have hup1 : (fun ω => g (Function.update ω j₀ true)) =
        (fun ω => f (fun i => if h : i.val < t + 1 then E.symm (true, τ) ⟨i.val, h⟩ else ω i)) := by
      ext ω x
      dsimp only [g, E, Equiv.coe_fn_symm_mk]
      refine congrArg (fun v => f v x) ?_
      ext i
      by_cases hlt : i.val < t
      · have hlt1 : i.val < t + 1 := by omega
        have hcast : (⟨i.val, hlt1⟩ : Fin (t + 1)) = Fin.castSucc ⟨i.val, hlt⟩ := rfl
        simp only [eq_true hlt, eq_true hlt1, ↓reduceDIte, hcast, Fin.snoc_castSucc]
      · by_cases heq : i.val = t
        · have hi : i = j₀ := Fin.ext heq
          subst hi
          have hnot : ¬ (j₀.val < t) := by dsimp only [j₀]; omega
          have hlt1 : j₀.val < t + 1 := by dsimp only [j₀]; omega
          have hlast : (⟨j₀.val, hlt1⟩ : Fin (t + 1)) = Fin.last t := Fin.ext rfl
          simp only [eq_false hnot, eq_true hlt1, ↓reduceDIte, Function.update_self, hlast, Fin.snoc_last]
        · have hne : i ≠ j₀ := fun h => heq (congrArg Fin.val h)
          have hnot1 : ¬ (i.val < t + 1) := by omega
          simp only [eq_false hlt, eq_false hnot1, ↓reduceDIte, Function.update_of_ne hne]
    rw [hup0] at hcs hnn0
    rw [hup1] at hcs hnn1
    exact hcs.trans (mul_le_mul (Complex.re_le_norm _) (Complex.re_le_norm _) hnn1 (norm_nonneg _))

/-! ## Section 6: van der Corput's Inequality (`Peluse Lemma 4.1`) -/

/-- van der Corput's inequality on `Finset.Icc 1 M` with step `1 ≤ H ≤ M`. -/
lemma vdc_ineq {M H : ℕ} (hM : 1 ≤ M) (hH : 1 ≤ H) (g : ℤ → ℂ) :
    ‖∑ y ∈ Finset.Icc (1 : ℤ) M, g y‖ ^ 2 ≤
      (((M + H : ℕ) : ℝ) * (H : ℝ)⁻¹) *
        (∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
          ((H : ℝ)⁻¹ : ℂ) *
            ∑ y ∈ (Finset.Icc (1 : ℤ) M).filter (fun y => 1 ≤ y + (h₁ - h₂) ∧ y + (h₁ - h₂) ≤ M),
              g y * star (g (y + (h₁ - h₂)))).re := by
  let g₀ : ℤ → ℂ := fun y => if 1 ≤ y ∧ y ≤ M then g y else 0
  have hsum_shift : ∀ h ∈ Finset.Icc (1 : ℤ) H,
      ∑ y ∈ Finset.Icc (1 : ℤ) M, g y = ∑ u ∈ Finset.Icc (2 : ℤ) (M + H), g₀ (u - h) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    have hbij : ∑ y ∈ Finset.Icc (1 : ℤ) M, g y =
        ∑ u ∈ Finset.Icc (1 + h) (M + h), g₀ (u - h) := by
      refine Finset.sum_bij (fun y _ => y + h) ?_ ?_ ?_ ?_
      · intro y hy; rw [Finset.mem_Icc] at hy ⊢; omega
      · intro y₁ _ y₂ _ heq; omega
      · intro u hu; rw [Finset.mem_Icc] at hu
        refine ⟨u - h, Finset.mem_Icc.mpr (by omega), by ring⟩
      · intro y hy; rw [Finset.mem_Icc] at hy
        simp only [g₀, add_sub_cancel_right, eq_true hy.1, eq_true hy.2, and_self, ↓reduceIte]
    rw [hbij]
    refine Finset.sum_subset (fun u hu => by rw [Finset.mem_Icc] at hu ⊢; omega) fun u _ hu => ?_
    rw [Finset.mem_Icc] at hu
    have hnot : ¬ (1 ≤ u - h ∧ u - h ≤ M) := by omega
    simp only [g₀, eq_false hnot, ↓reduceIte]
  have havg : ((H : ℂ) * ∑ y ∈ Finset.Icc (1 : ℤ) M, g y) =
      ∑ u ∈ Finset.Icc (2 : ℤ) (M + H), ∑ h ∈ Finset.Icc (1 : ℤ) H, g₀ (u - h) := by
    rw [Finset.sum_comm]
    have hcardH : (Finset.Icc (1 : ℤ) H).card = H := by
      rw [Int.card_Icc]; omega
    calc (H : ℂ) * ∑ y ∈ Finset.Icc (1 : ℤ) M, g y
        = ∑ h ∈ Finset.Icc (1 : ℤ) H, ∑ y ∈ Finset.Icc (1 : ℤ) M, g y := by
            rw [Finset.sum_const, hcardH, nsmul_eq_mul]
      _ = ∑ h ∈ Finset.Icc (1 : ℤ) H, ∑ u ∈ Finset.Icc (2 : ℤ) (M + H), g₀ (u - h) :=
            Finset.sum_congr rfl fun h hh => hsum_shift h hh
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcardU : ((Finset.Icc (2 : ℤ) (M + H)).card : ℝ) ≤ ((M + H : ℕ) : ℝ) := by
    have : (Finset.Icc (2 : ℤ) (M + H)).card ≤ M + H := by
      rw [Int.card_Icc]; omega
    exact_mod_cast this
  -- Apply CS over `u ∈ Icc 2 (M + H)`!
  have hcs := norm_sum_mul_sq_le (Finset.Icc (2 : ℤ) (M + H)) (fun _ => 1) (fun _ _ => zero_le_one)
    (fun u => ∑ h ∈ Finset.Icc (1 : ℤ) H, g₀ (u - h)) (fun _ => 1)
  simp only [Complex.ofReal_one, one_mul, star_one, mul_one, norm_one, one_pow,
    Finset.sum_const, nsmul_eq_mul] at hcs
  have hcs' : (H : ℝ) ^ 2 * ‖∑ y ∈ Finset.Icc (1 : ℤ) M, g y‖ ^ 2 ≤
      ((M + H : ℕ) : ℝ) * ∑ u ∈ Finset.Icc (2 : ℤ) (M + H),
        ‖∑ h ∈ Finset.Icc (1 : ℤ) H, g₀ (u - h)‖ ^ 2 := by
    have hnorm : ‖(H : ℂ) * ∑ y ∈ Finset.Icc (1 : ℤ) M, g y‖ ^ 2 =
        (H : ℝ) ^ 2 * ‖∑ y ∈ Finset.Icc (1 : ℤ) M, g y‖ ^ 2 := by
      rw [norm_mul, Complex.norm_natCast, mul_pow]
    rw [← hnorm, havg]
    calc ‖∑ u ∈ Finset.Icc (2 : ℤ) (M + H), ∑ h ∈ Finset.Icc (1 : ℤ) H, g₀ (u - h)‖ ^ 2
        ≤ (∑ u ∈ Finset.Icc (2 : ℤ) (M + H), ‖∑ h ∈ Finset.Icc (1 : ℤ) H, g₀ (u - h)‖ ^ 2) *
            ((Finset.Icc (2 : ℤ) (M + H)).card : ℝ) := hcs
      _ = ((Finset.Icc (2 : ℤ) (M + H)).card : ℝ) *
            ∑ u ∈ Finset.Icc (2 : ℤ) (M + H), ‖∑ h ∈ Finset.Icc (1 : ℤ) H, g₀ (u - h)‖ ^ 2 :=
            mul_comm _ _
      _ ≤ ((M + H : ℕ) : ℝ) *
            ∑ u ∈ Finset.Icc (2 : ℤ) (M + H), ‖∑ h ∈ Finset.Icc (1 : ℤ) H, g₀ (u - h)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcardU (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Expand `∑ u, ‖∑ h, g₀ (u - h)‖²` and shift `y = u - h₂`!
  have hexp :
      ∑ u ∈ Finset.Icc (2 : ℤ) (M + H), ‖∑ h ∈ Finset.Icc (1 : ℤ) H, g₀ (u - h)‖ ^ 2 =
      (∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
        ∑ y ∈ (Finset.Icc (1 : ℤ) M).filter (fun y => 1 ≤ y + (h₁ - h₂) ∧ y + (h₁ - h₂) ≤ M),
          g y * star (g (y + (h₁ - h₂)))).re := by
    have hC :
        ((∑ u ∈ Finset.Icc (2 : ℤ) (M + H), ‖∑ h ∈ Finset.Icc (1 : ℤ) H, g₀ (u - h)‖ ^ 2 : ℝ) : ℂ) =
        ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
          ∑ y ∈ (Finset.Icc (1 : ℤ) M).filter (fun y => 1 ≤ y + (h₁ - h₂) ∧ y + (h₁ - h₂) ≤ M),
            g y * star (g (y + (h₁ - h₂))) := by
      rw [Complex.ofReal_sum]
      have hsq : ∀ u : ℤ,
          ((‖∑ h ∈ Finset.Icc (1 : ℤ) H, g₀ (u - h)‖ ^ 2 : ℝ) : ℂ) =
          ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
            g₀ (u - h₁) * star (g₀ (u - h₂)) := by
        intro u
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
          map_sum (starRingEnd ℂ), Finset.sum_mul_sum]
        simp_rw [← Complex.star_def]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext h₁; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₁ hh₁ => Finset.sum_congr rfl fun h₂ hh₂ => ?_
      rw [Finset.mem_Icc] at hh₁ hh₂
      -- Reindex `y = u - h₁`, so `u = y + h₁` and `u - h₂ = y + (h₁ - h₂)`
      have hsub :
          ∑ u ∈ Finset.Icc (2 : ℤ) (M + H), g₀ (u - h₁) * star (g₀ (u - h₂)) =
          ∑ u ∈ (Finset.Icc (2 : ℤ) (M + H)).filter (fun u =>
            (1 ≤ u - h₁ ∧ u - h₁ ≤ M) ∧ (1 ≤ u - h₂ ∧ u - h₂ ≤ M)),
            g (u - h₁) * star (g (u - h₂)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases h1 : 1 ≤ u - h₁ ∧ u - h₁ ≤ M
        · by_cases h2 : 1 ≤ u - h₂ ∧ u - h₂ ≤ M
          · simp only [g₀, eq_true h1, eq_true h2, and_self, ↓reduceIte]
          · simp only [g₀, eq_true h1, eq_false h2, and_false, ↓reduceIte, star_zero, mul_zero]
        · simp only [g₀, eq_false h1, false_and, ↓reduceIte, zero_mul]
      rw [hsub]
      refine Finset.sum_bij (fun u _ => u - h₁) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
        refine ⟨hu.2.1, ?_⟩
        have heq : u - h₁ + (h₁ - h₂) = u - h₂ := by ring
        rw [heq]; exact hu.2.2
      · intro u₁ _ u₂ _ heq; omega
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_Icc] at hy
        refine ⟨y + h₁, ?_, by ring⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
        have heq : y + h₁ - h₂ = y + (h₁ - h₂) := by ring
        rw [heq]; exact hy.2
      · intro u _
        have heq : u - h₁ + (h₁ - h₂) = u - h₂ := by ring
        rw [heq]
    rw [← hC, Complex.ofReal_re]
  -- Divide by `H ^ 2`
  have hdiv : ‖∑ y ∈ Finset.Icc (1 : ℤ) M, g y‖ ^ 2 ≤
      (((M + H : ℕ) : ℝ) * (H : ℝ)⁻¹) *
        ((H : ℝ)⁻¹ * (∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
          ∑ y ∈ (Finset.Icc (1 : ℤ) M).filter (fun y => 1 ≤ y + (h₁ - h₂) ∧ y + (h₁ - h₂) ≤ M),
            g y * star (g (y + (h₁ - h₂)))).re) := by
    rw [hexp] at hcs'
    have hH2 : (0 : ℝ) < (H : ℝ) ^ 2 := sq_pos_of_pos hHpos
    have hle := (le_div_iff₀' hH2).mpr hcs'
    calc ‖∑ y ∈ Finset.Icc (1 : ℤ) M, g y‖ ^ 2
        ≤ (((M + H : ℕ) : ℝ) * _) / (H : ℝ) ^ 2 := hle
      _ = (((M + H : ℕ) : ℝ) * (H : ℝ)⁻¹) * ((H : ℝ)⁻¹ * _) := by field_simp
  refine hdiv.trans (le_of_eq ?_)
  congr 1
  have hC_pull :
      ((((H : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
          ∑ y ∈ (Finset.Icc (1 : ℤ) M).filter (fun y => 1 ≤ y + (h₁ - h₂) ∧ y + (h₁ - h₂) ≤ M),
            g y * star (g (y + (h₁ - h₂)))).re =
      (∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
        ((H : ℝ)⁻¹ : ℂ) *
          ∑ y ∈ (Finset.Icc (1 : ℤ) M).filter (fun y => 1 ≤ y + (h₁ - h₂) ∧ y + (h₁ - h₂) ≤ M),
            g y * star (g (y + (h₁ - h₂)))).re := by
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [← hC_pull, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end Conjectures.Goldbach.Ogp07.Peluse


