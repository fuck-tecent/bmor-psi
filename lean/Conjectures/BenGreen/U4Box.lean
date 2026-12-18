import Mathlib

namespace BenGreenU4BoxAux

noncomputable section

open Finset BigOperators

/-! ### Part 1: Full-box difference count -/

private lemma pop_box_ge {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (n : ℕ)
    (v : Fin n → ZMod p) :
    let V := Fin n → ZMod p
    let q := (p : ℝ) - 1
    let D := Finset.univ.filter (fun x : V => ∀ i, x i ≠ 0)
    (q - 1) ^ n ≤ ((D.filter (fun x => x - v ∈ D)).card : ℝ) := by
  classical
  intro V q D
  let C : Fin n → Finset (ZMod p) := fun i => (Finset.univ.erase (0 : ZMod p)).erase (v i)
  have hfilter : D.filter (fun x => x - v ∈ D) = Fintype.piFinset C := by
    ext x
    simp only [D, C, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_erase,
      Pi.sub_apply, sub_ne_zero, and_true]
    constructor
    · intro ⟨h1, h2⟩ i
      exact ⟨h2 i, h1 i⟩
    · intro h
      exact ⟨fun i => (h i).2, fun i => (h i).1⟩
  have hcard_coord : ∀ i : Fin n, p - 2 ≤ (C i).card := by
    intro i
    have h1 : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    have h2 : (Finset.univ.erase (0 : ZMod p)).card - 1 ≤ (C i).card := by
      dsimp only [C]
      by_cases hv : v i ∈ Finset.univ.erase (0 : ZMod p)
      · rw [card_erase_of_mem hv]
      · rw [erase_eq_of_notMem hv]
        exact Nat.sub_le _ _
    omega
  have hcard : (p - 2) ^ n ≤ (D.filter (fun x => x - v ∈ D)).card := by
    rw [hfilter, Fintype.card_piFinset]
    calc (p - 2) ^ n = ∏ _i : Fin n, (p - 2) := by simp
      _ ≤ ∏ i : Fin n, (C i).card := by
        gcongr with i _
        exact hcard_coord i
  have hcast : ((p - 2 : ℕ) : ℝ) = q - 1 := by
    dsimp only [q]
    rw [Nat.cast_sub hp]
    norm_num
    ring
  calc (q - 1) ^ n = (((p - 2 : ℕ) ^ n : ℕ) : ℝ) := by rw [Nat.cast_pow, hcast]
    _ ≤ ((D.filter (fun x => x - v ∈ D)).card : ℝ) := by exact_mod_cast hcard

/-! ### Part 2: Elementary scalar inequalities and Parseval on `ZMod p` -/

private lemma phi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x * Real.log x - x + 1 := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · have h1 : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h1
    have h2 : x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 hx
    have h3 : x * (x⁻¹ - 1) = 1 - x := by field_simp [hpos.ne']
    linarith

private lemma hellinger_le_phi {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x - 1) ^ 2 ≤ x * Real.log x - x + 1 := by
  set t := Real.sqrt x with ht_def
  have ht0 : 0 ≤ t := Real.sqrt_nonneg x
  have ht2 : t ^ 2 = x := Real.sq_sqrt hx
  have hlog : x * Real.log x = 2 * t ^ 2 * Real.log t := by
    rw [← ht2, Real.log_pow]
    push_cast
    ring
  have hdiff : x * Real.log x - x + 1 - (t - 1) ^ 2 = 2 * t * (t * Real.log t - t + 1) := by
    rw [hlog, ← ht2]
    ring
  have hphi : 0 ≤ t * Real.log t - t + 1 := phi_nonneg ht0
  have hmul : 0 ≤ 2 * t * (t * Real.log t - t + 1) := by positivity
  linarith

private lemma sq_sub_one_le_nine_phi {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    (x - 1) ^ 2 ≤ 9 * (x * Real.log x - x + 1) := by
  have hsq : Real.sqrt x ≤ 2 := by
    have : Real.sqrt x ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using this
  have hpos : 0 ≤ Real.sqrt x + 1 := by positivity
  have hfac : x - 1 = (Real.sqrt x - 1) * (Real.sqrt x + 1) := by
    have : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0
    nlinarith
  have h1 : (x - 1) ^ 2 ≤ 9 * (Real.sqrt x - 1) ^ 2 := by
    rw [hfac, mul_pow]
    have h9 : (Real.sqrt x + 1) ^ 2 ≤ 9 := by nlinarith
    nlinarith [sq_nonneg (Real.sqrt x - 1)]
  linarith [hellinger_le_phi hx0]

private lemma sub_one_le_six_phi {x : ℝ} (hx2 : 2 ≤ x) :
    x - 1 ≤ 6 * (x * Real.log x - x + 1) := by
  have hx0 : 0 ≤ x := by linarith
  have hsq : 7 / 5 ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have ht2 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0
  have h1 : x - 1 ≤ 6 * (Real.sqrt x - 1) ^ 2 := by
    have hfac : 6 * (Real.sqrt x - 1) ^ 2 - (x - 1) =
        (Real.sqrt x - 1) * (5 * Real.sqrt x - 7) := by nlinarith
    have hprod : 0 ≤ (Real.sqrt x - 1) * (5 * Real.sqrt x - 7) := by nlinarith
    linarith
  linarith [hellinger_le_phi hx0]

private lemma norm_stdAddChar {p : ℕ} [NeZero p] (x : ZMod p) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private lemma conj_stdAddChar {p : ℕ} [NeZero p] (x : ZMod p) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply]
  have hneg : ZMod.toCircle (-x) = (ZMod.toCircle x)⁻¹ := AddChar.map_neg_eq_inv ZMod.toCircle x
  rw [hneg, Circle.coe_inv_eq_conj]

private lemma sum_stdAddChar_mul {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    ∑ t : ZMod p, ZMod.stdAddChar (-(t * x)) = if x = 0 then (p : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [ZMod.card]
  · simp only [hx, ite_false]
    have hbij : Function.Bijective (fun t : ZMod p => -(t * x)) := by
      refine (Finite.injective_iff_bijective).mp ?_
      intro t₁ t₂ h
      have h' : t₁ * x = t₂ * x := neg_injective h
      exact mul_right_cancel₀ hx h'
    rw [Fintype.sum_bijective (fun t : ZMod p => -(t * x)) hbij _ _ (fun _ => rfl)]
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have hne : (ZMod.stdAddChar (N := p)) ≠ 1 := by
      intro h1
      have h0 : ZMod.stdAddChar (1 : ZMod p) = ZMod.stdAddChar (0 : ZMod p) := by
        rw [h1]; rfl
      have h10 : (1 : ZMod p) = 0 := ZMod.injective_stdAddChar h0
      have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
      exact one_ne_zero h10
    exact AddChar.sum_eq_zero_of_ne_one hne

private lemma sum_stdAddChar_erase_zero {p : ℕ} [Fact p.Prime] {s : ZMod p} (hs : s ≠ 0) :
    ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, ZMod.stdAddChar (-(s * a)) = -1 := by
  have hsum : ∑ a : ZMod p, ZMod.stdAddChar (-(s * a)) = 0 := by
    have h := sum_stdAddChar_mul s
    simp only [hs, ite_false] at h
    convert h using 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm]
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))] at hsum
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

private lemma parseval_zmod {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ s : ZMod p, ‖∑ a : ZMod p, (g a : ℂ) * ZMod.stdAddChar (-(s * a))‖ ^ 2 =
      (p : ℝ) * ∑ a : ZMod p, (g a) ^ 2 := by
  have hcomplex :
      ((∑ s : ZMod p, ‖∑ a : ZMod p, (g a : ℂ) * ZMod.stdAddChar (-(s * a))‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ a : ZMod p, (g a) ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
    have hnorm : ∀ s : ZMod p,
        (‖∑ a : ZMod p, (g a : ℂ) * ZMod.stdAddChar (-(s * a))‖ : ℂ) ^ 2 =
          (∑ a : ZMod p, (g a : ℂ) * ZMod.stdAddChar (-(s * a))) *
          (∑ b : ZMod p, (g b : ℂ) * ZMod.stdAddChar (s * b)) := by
      intro s
      set z : ℂ := ∑ a : ZMod p, (g a : ℂ) * ZMod.stdAddChar (-(s * a))
      have h1 : (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1]
      refine congr_arg (z * ·) ?_
      dsimp only [z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, Complex.conj_ofReal, conj_stdAddChar, neg_neg]
    calc ∑ s : ZMod p, (‖∑ a : ZMod p, (g a : ℂ) * ZMod.stdAddChar (-(s * a))‖ : ℂ) ^ 2
        = ∑ s : ZMod p, (∑ a : ZMod p, (g a : ℂ) * ZMod.stdAddChar (-(s * a))) *
            (∑ b : ZMod p, (g b : ℂ) * ZMod.stdAddChar (s * b)) :=
          Finset.sum_congr rfl fun s _ => hnorm s
      _ = ∑ s : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p,
            (g a : ℂ) * (g b : ℂ) * ZMod.stdAddChar (-(s * (a - b))) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hexp : -(s * (a - b)) = -(s * a) + s * b := by ring
          rw [hexp, AddChar.map_add_eq_mul]
          ring
      _ = ∑ a : ZMod p, ∑ b : ZMod p,
            (g a : ℂ) * (g b : ℂ) * ∑ s : ZMod p, ZMod.stdAddChar (-(s * (a - b))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
      _ = (p : ℂ) * ∑ a : ZMod p, (g a : ℂ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · rw [sub_self, sum_stdAddChar_mul]
            simp only [ite_true]
            ring
          · intro b _ hba
            have hab : a - b ≠ 0 := sub_ne_zero.mpr hba.symm
            rw [sum_stdAddChar_mul]
            simp [hab]
          · intro ha; exact absurd (mem_univ a) ha
  exact Complex.ofReal_injective hcomplex

/-! ### Part 3: Polynomial reduction and grid nonvanishing count -/

private lemma card_nonzeros_grid_ge {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    ∀ {k : ℕ} (R : MvPolynomial (Fin k) (ZMod p)),
      R ≠ 0 →
      (∀ s ∈ R.support, ∀ i : Fin k, s i < A.card) →
      ∃ d : Fin k → ℕ,
        (∀ i, d i < A.card) ∧
        (∑ i : Fin k, d i) ≤ R.totalDegree ∧
        (∏ i : Fin k, (A.card - d i)) ≤
          ((Fintype.piFinset (fun _ : Fin k => A)).filter
            (fun u => MvPolynomial.eval u R ≠ 0)).card
  | 0, R, hRne, _ => by
    refine ⟨Fin.elim0, fun i => i.elim0, by simp, ?_⟩
    have hRconst : R = MvPolynomial.C (R.coeff 0) := by
      ext s
      have hs : s = 0 := by ext i; exact i.elim0
      subst hs
      simp
    have hcne : R.coeff 0 ≠ 0 := by
      intro hc
      apply hRne
      rw [hRconst, hc, map_zero]
    have hmem : (Fin.elim0 : Fin 0 → ZMod p) ∈
        (Fintype.piFinset (fun _ : Fin 0 => A)).filter
          (fun u => MvPolynomial.eval u R ≠ 0) := by
      simp only [mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => i.elim0, ?_⟩
      rw [hRconst, MvPolynomial.eval_C]
      exact hcne
    simpa using Finset.card_pos.mpr ⟨Fin.elim0, hmem⟩
  | k + 1, R, hRne, hdeg => by
    classical
    let Q : Polynomial (MvPolynomial (Fin k) (ZMod p)) := MvPolynomial.finSuccEquiv (ZMod p) k R
    have hQne : Q ≠ 0 := by
      intro h0
      exact hRne ((MvPolynomial.finSuccEquiv (ZMod p) k).injective (by rw [map_zero]; exact h0))
    set r := Q.natDegree with hr_def
    let R_lead : MvPolynomial (Fin k) (ZMod p) := Q.coeff r
    have hRlead_ne : R_lead ≠ 0 := by
      dsimp only [R_lead, hr_def]
      exact Polynomial.leadingCoeff_ne_zero.mpr hQne
    have hRlead_supp : R_lead.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
      exact hRlead_ne
    have hr_lt : r < A.card := by
      obtain ⟨s', hs'⟩ := hRlead_supp
      have hcons : s'.cons r ∈ R.support := MvPolynomial.mem_support_coeff_finSuccEquiv.mp hs'
      have h0 := hdeg (s'.cons r) hcons 0
      simpa [Finsupp.cons_zero] using h0
    have hRlead_deg : ∀ s' ∈ R_lead.support, ∀ i : Fin k, s' i < A.card := by
      intro s' hs' i
      have hcons : s'.cons r ∈ R.support := MvPolynomial.mem_support_coeff_finSuccEquiv.mp hs'
      have hi := hdeg (s'.cons r) hcons i.succ
      simpa [Finsupp.cons_succ] using hi
    have htot : R_lead.totalDegree + r ≤ R.totalDegree :=
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le R r hRlead_ne
    obtain ⟨d', hd'_lt, hd'_sum, hd'_card⟩ := card_nonzeros_grid_ge A R_lead hRlead_ne hRlead_deg
    refine ⟨Fin.cons r d', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hr_lt hd'_lt i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      let G' := (Fintype.piFinset (fun _ : Fin k => A)).filter
          (fun u' => MvPolynomial.eval u' R_lead ≠ 0)
      let G := (Fintype.piFinset (fun _ : Fin (k + 1) => A)).filter
          (fun u => MvPolynomial.eval u R ≠ 0)
      let fiber : (Fin k → ZMod p) → Finset (ZMod p) :=
        fun u' => A.filter (fun t => MvPolynomial.eval (Fin.cons t u' : Fin (k + 1) → ZMod p) R ≠ 0)
      have hfiber_ge : ∀ u' ∈ G', A.card - r ≤ (fiber u').card := by
        intro u' hu'
        have hu'_ne : MvPolynomial.eval u' R_lead ≠ 0 := (mem_filter.mp hu').2
        let q : Polynomial (ZMod p) := Polynomial.map (MvPolynomial.eval u') Q
        have hq_coeff_r : q.coeff r = MvPolynomial.eval u' R_lead := by
          simp [q, R_lead, Polynomial.coeff_map]
        have hq_ne : q ≠ 0 := by
          intro h0
          rw [h0, Polynomial.coeff_zero] at hq_coeff_r
          exact hu'_ne hq_coeff_r.symm
        have hq_deg : q.natDegree ≤ r := Polynomial.natDegree_map_le
        have hzeros_sub :
            A.filter (fun t => MvPolynomial.eval (Fin.cons t u' : Fin (k + 1) → ZMod p) R = 0) ⊆
              q.roots.toFinset := by
          intro t ht
          have ht_eq : MvPolynomial.eval (Fin.cons t u' : Fin (k + 1) → ZMod p) R = 0 :=
            (mem_filter.mp ht).2
          rw [MvPolynomial.eval_eq_eval_mv_eval'] at ht_eq
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
          exact ht_eq
        have hzeros_card :
            (A.filter (fun t => MvPolynomial.eval (Fin.cons t u' : Fin (k + 1) → ZMod p) R = 0)).card
              ≤ r := by
          calc (A.filter (fun t => MvPolynomial.eval (Fin.cons t u' : Fin (k + 1) → ZMod p) R = 0)).card
              ≤ q.roots.toFinset.card := card_le_card hzeros_sub
            _ ≤ q.roots.card := Multiset.toFinset_card_le _
            _ ≤ q.natDegree := Polynomial.card_roots' q
            _ ≤ r := hq_deg
        have hpart : (fiber u').card +
            (A.filter (fun t => MvPolynomial.eval (Fin.cons t u' : Fin (k + 1) → ZMod p) R = 0)).card
              = A.card := by
          have := Finset.card_filter_add_card_filter_not
            (s := A) (p := fun t => MvPolynomial.eval (Fin.cons t u' : Fin (k + 1) → ZMod p) R ≠ 0)
          simpa only [fiber, not_not] using this
        omega
      let consFun : (Fin k → ZMod p) → ZMod p → (Fin (k + 1) → ZMod p) :=
        fun u' t => Fin.cons t u'
      let S_img : Finset (Fin (k + 1) → ZMod p) :=
        G'.biUnion (fun u' => (fiber u').image (consFun u'))
      have hsub : S_img ⊆ G := by
        intro u hu
        simp only [S_img, mem_biUnion, mem_image] at hu
        obtain ⟨u', hu', t, ht, rfl⟩ := hu
        have hu'_grid : ∀ i : Fin k, u' i ∈ A := Fintype.mem_piFinset.mp (mem_filter.mp hu').1
        have htA : t ∈ A := (mem_filter.mp ht).1
        have htne : MvPolynomial.eval (consFun u' t) R ≠ 0 := (mem_filter.mp ht).2
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, htne⟩
        intro i
        exact Fin.cases htA hu'_grid i
      have hdisj : Set.PairwiseDisjoint (G' : Set (Fin k → ZMod p))
          (fun u' => (fiber u').image (consFun u')) := by
        intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        obtain ⟨t₁, _, rfl⟩ := mem_image.mp hu₁
        obtain ⟨t₂, _, heq⟩ := mem_image.mp hu₂
        have : u₁ = u₂ := by
          ext i
          have := congr_fun heq i.succ
          simpa [consFun] using this.symm
        exact hne this
      have hcard_img : S_img.card = ∑ u' ∈ G', (fiber u').card := by
        rw [Finset.card_biUnion hdisj]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.card_image_of_injective]
        intro t₁ t₂ h
        have := congr_fun h 0
        simpa [consFun] using this
      calc (A.card - r) * ∏ i : Fin k, (A.card - d' i)
          ≤ (A.card - r) * G'.card := Nat.mul_le_mul_left _ hd'_card
        _ = ∑ _u' ∈ G', (A.card - r) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u' ∈ G', (fiber u').card := Finset.sum_le_sum hfiber_ge
        _ = S_img.card := hcard_img.symm
        _ ≤ G.card := card_le_card hsub

private def redPoly (p k : ℕ) (P : MvPolynomial (Fin k) (ZMod p)) :
    MvPolynomial (Fin k) (ZMod p) :=
  ∑ s ∈ P.support,
    MvPolynomial.monomial (s.mapRange (fun e => e % (p - 1)) (Nat.zero_mod (p - 1))) (P.coeff s)

private lemma eval_redPoly {p : ℕ} [Fact p.Prime] {k : ℕ}
    (P : MvPolynomial (Fin k) (ZMod p)) {u : Fin k → ZMod p} (hu : ∀ i, u i ≠ 0) :
    MvPolynomial.eval u (redPoly p k P) = MvPolynomial.eval u P := by
  unfold redPoly
  rw [map_sum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.eval_monomial]
  congr 1
  have hprod : ∀ i : Fin k, u i ^ (s i % (p - 1)) = u i ^ (s i) := by
    intro i
    have hpow : u i ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one (hu i)
    conv_rhs => rw [← Nat.div_add_mod (s i) (p - 1), pow_add, pow_mul, hpow, one_pow, one_mul]
  calc (s.mapRange (fun e => e % (p - 1)) (Nat.zero_mod (p - 1))).prod (fun i e => u i ^ e)
      = ∏ i : Fin k, u i ^ (s i % (p - 1)) := by
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          simp [Finsupp.mapRange_apply]
    _ = ∏ i : Fin k, u i ^ (s i) := Finset.prod_congr rfl (fun i _ => hprod i)

private lemma redPoly_support_spec {p : ℕ} (hp : 2 ≤ p) {k : ℕ}
    (P : MvPolynomial (Fin k) (ZMod p)) :
    (∀ s' ∈ (redPoly p k P).support, ∀ i : Fin k, s' i < p - 1) ∧
    (redPoly p k P).totalDegree ≤ P.totalDegree := by
  classical
  have hsub : (redPoly p k P).support ⊆
      P.support.image (fun s => s.mapRange (fun e => e % (p - 1)) (Nat.zero_mod (p - 1))) := by
    intro s' hs'
    unfold redPoly at hs'
    have hmem := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs')
    obtain ⟨s, hs, hs'm⟩ := hmem
    have heq : s' = s.mapRange (fun e => e % (p - 1)) (Nat.zero_mod (p - 1)) :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs'm)
    exact mem_image.mpr ⟨s, hs, heq.symm⟩
  constructor
  · intro s' hs' i
    obtain ⟨s, _, rfl⟩ := mem_image.mp (hsub hs')
    simp only [Finsupp.mapRange_apply]
    exact Nat.mod_lt _ (by omega)
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun s' hs' => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.mp (hsub hs')
    calc (s.mapRange (fun e => e % (p - 1)) (Nat.zero_mod (p - 1))).sum (fun _ e => e)
        = ∑ i : Fin k, (s i % (p - 1)) := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            simp [Finsupp.mapRange_apply]
      _ ≤ ∑ i : Fin k, s i := Finset.sum_le_sum (fun i _ => Nat.mod_le _ _)
      _ = s.sum (fun _ e => e) := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs

private lemma entropy_loss_le_of_nonzeros {p : ℕ} (hp : 3 ≤ p) {k m cardS : ℕ}
    (d : Fin k → ℕ) (hd_lt : ∀ i, d i < p - 1) (hd_sum : ∑ i : Fin k, d i ≤ m)
    (hcard : ∏ i : Fin k, (p - 1 - d i) ≤ cardS) :
    let q := (p : ℝ) - 1
    (k : ℝ) * Real.log q - Real.log (cardS : ℝ) ≤ (m : ℝ) * Real.log q / (q - 1) := by
  intro q
  have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq2 : (2 : ℝ) ≤ q := by dsimp only [q]; linarith
  have hq_pos : 0 < q := by linarith
  have hqm1_pos : 0 < q - 1 := by linarith
  have hlog_coord : ∀ i : Fin k,
      (1 - (d i : ℝ) / (q - 1)) * Real.log q ≤ Real.log ((p - 1 - d i : ℕ) : ℝ) := by
    intro i
    have hdi_le : d i ≤ p - 2 := by have := hd_lt i; omega
    have hdi_le_r : (d i : ℝ) ≤ q - 1 := by
      dsimp only [q]
      have : ((d i : ℕ) : ℝ) ≤ ((p - 2 : ℕ) : ℝ) := by exact_mod_cast hdi_le
      rw [Nat.cast_sub (by omega : 2 ≤ p)] at this
      norm_num at this
      linarith
    have hlam_nonneg : 0 ≤ (d i : ℝ) / (q - 1) := by positivity
    have hlam_le_one : (d i : ℝ) / (q - 1) ≤ 1 := (div_le_one hqm1_pos).mpr hdi_le_r
    have hw1 : 0 ≤ 1 - (d i : ℝ) / (q - 1) := by linarith
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hlam_nonneg (le_of_lt hq_pos)
      zero_le_one (by ring)
    rw [Real.one_rpow, mul_one] at hamgm
    have hrhs : (1 - (d i : ℝ) / (q - 1)) * q + (d i : ℝ) / (q - 1) * 1 =
        ((p - 1 - d i : ℕ) : ℝ) := by
      have hsub : ((p - 1 - d i : ℕ) : ℝ) = q - (d i : ℝ) := by
        dsimp only [q]
        have h1 : d i ≤ p - 1 := le_of_lt (hd_lt i)
        rw [Nat.cast_sub h1, Nat.cast_sub (by omega : 1 ≤ p)]
        norm_num
      rw [hsub]
      field_simp [hqm1_pos.ne']
      ring
    rw [hrhs] at hamgm
    have hpow_pos : 0 < q ^ (1 - (d i : ℝ) / (q - 1)) := Real.rpow_pos_of_pos hq_pos _
    have hlog_le := Real.log_le_log hpow_pos hamgm
    rwa [Real.log_rpow hq_pos] at hlog_le
  have hprod_pos : 0 < ((∏ i : Fin k, (p - 1 - d i) : ℕ) : ℝ) := by
    have : 0 < ∏ i : Fin k, (p - 1 - d i) :=
      Finset.prod_pos fun i _ => Nat.sub_pos_of_lt (hd_lt i)
    exact_mod_cast this
  have hsum_log :
      ∑ i : Fin k, Real.log ((p - 1 - d i : ℕ) : ℝ) ≤ Real.log (cardS : ℝ) := by
    rw [← Real.log_prod (fun i _ => by
      have : 0 < p - 1 - d i := Nat.sub_pos_of_lt (hd_lt i)
      exact_mod_cast this.ne')]
    have hcast_prod : (∏ i : Fin k, ((p - 1 - d i : ℕ) : ℝ)) =
        ((∏ i : Fin k, (p - 1 - d i) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
    rw [hcast_prod]
    exact Real.log_le_log hprod_pos (by exact_mod_cast hcard)
  have hsum_lhs :
      ∑ i : Fin k, (1 - (d i : ℝ) / (q - 1)) * Real.log q =
        (k : ℝ) * Real.log q - (∑ i : Fin k, (d i : ℝ)) * Real.log q / (q - 1) := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div]
    ring
  have h1 : (k : ℝ) * Real.log q - (∑ i : Fin k, (d i : ℝ)) * Real.log q / (q - 1) ≤
      Real.log (cardS : ℝ) := by
    rw [← hsum_lhs]
    exact le_trans (Finset.sum_le_sum fun i _ => hlog_coord i) hsum_log
  have hsum_le_m : (∑ i : Fin k, (d i : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hd_sum
  have hlogq_nonneg : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have h2 : (∑ i : Fin k, (d i : ℝ)) * Real.log q / (q - 1) ≤ (m : ℝ) * Real.log q / (q - 1) := by
    gcongr
  linarith

/-! ### Part 4: Entropy subadditivity and KL-to-Fourier bound on coordinate lines -/

private lemma sum_prod_piFinset {α : Type*} [DecidableEq α] {k : ℕ}
    (A : Finset α) (f : Fin k → α → ℝ) :
    ∑ u ∈ Fintype.piFinset (fun _ : Fin k => A), ∏ i : Fin k, f i (u i) =
      ∏ i : Fin k, ∑ a ∈ A, f i a := by
  classical
  have hbij :
      ∑ u ∈ Fintype.piFinset (fun _ : Fin k => A), ∏ i : Fin k, f i (u i) =
        ∑ u : Fin k → A, ∏ i : Fin k, f i (u i).1 := by
    refine (Finset.sum_bij (fun (u : Fin k → A) _ => fun i => (u i).1) ?_ ?_ ?_ ?_).symm
    · intro u _
      exact Fintype.mem_piFinset.mpr fun i => (u i).2
    · intro u₁ _ u₂ _ h
      ext i
      exact congr_fun h i
    · intro u hu
      exact ⟨fun i => ⟨u i, Fintype.mem_piFinset.mp hu i⟩, mem_univ _, rfl⟩
    · intro u _; rfl
  rw [hbij]
  have hps := Fintype.prod_sum (fun (i : Fin k) (a : A) => f i a.1)
  rw [← hps]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact Finset.sum_attach A (fun a => f i a)

private lemma marg_sum_eq_one {p : ℕ} [Fact p.Prime] {k : ℕ}
    (S' : Finset (Fin k → ZMod p)) (hS'ne : S'.Nonempty)
    (hS'A : ∀ u ∈ S', ∀ i : Fin k, u i ≠ 0) (i : Fin k) :
    ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      ((S'.filter (fun u => u i = a)).card : ℝ) / (S'.card : ℝ) = 1 := by
  classical
  have hS'_pos : (0 : ℝ) < (S'.card : ℝ) := by exact_mod_cast hS'ne.card_pos
  rw [← Finset.sum_div]
  have hcard_sum :
      ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, (S'.filter (fun u => u i = a)).card =
        S'.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp only [mem_biUnion, mem_erase, mem_univ, and_true, mem_filter]
      constructor
      · rintro ⟨_, _, hu, _⟩; exact hu
      · intro hu; exact ⟨u i, hS'A u hu i, hu, rfl⟩
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [← Nat.cast_sum, hcard_sum, div_self hS'_pos.ne']

private lemma kl_eq_phi_sum {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p)
    (marg : ZMod p → ℝ) (hmarg_sum : ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, marg a = 1) :
    let A : Finset (ZMod p) := Finset.univ.erase 0
    let q : ℝ := (p : ℝ) - 1
    ∑ a ∈ A, marg a * Real.log (q * marg a) =
      q⁻¹ * ∑ a ∈ A, (q * marg a * Real.log (q * marg a) - q * marg a + 1) := by
  intro A q
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hAcard : (A.card : ℝ) = q := by
    dsimp only [A, q]
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, Nat.cast_sub (by omega : 1 ≤ p)]
    norm_num
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    hAcard, ← Finset.mul_sum, hmarg_sum, mul_one, sub_add_cancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  field_simp [hq_pos.ne']

private lemma sum_kl_le_entropy_loss {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p) {k : ℕ}
    (S' : Finset (Fin k → ZMod p)) (hS'ne : S'.Nonempty)
    (hS'A : ∀ u ∈ S', ∀ i : Fin k, u i ≠ 0) :
    let A : Finset (ZMod p) := Finset.univ.erase 0
    let q : ℝ := (p : ℝ) - 1
    let marg : Fin k → ZMod p → ℝ :=
      fun i a => ((S'.filter (fun u => u i = a)).card : ℝ) / (S'.card : ℝ)
    ∑ i : Fin k, ∑ a ∈ A, marg i a * Real.log (q * marg i a) ≤
      (k : ℝ) * Real.log q - Real.log (S'.card : ℝ) := by
  classical
  intro A q marg
  have hS'_pos : (0 : ℝ) < (S'.card : ℝ) := by exact_mod_cast hS'ne.card_pos
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hmarg_nonneg : ∀ i a, 0 ≤ marg i a := fun i a => by dsimp only [marg]; positivity
  have hmarg_sum : ∀ i : Fin k, ∑ a ∈ A, marg i a = 1 := fun i => marg_sum_eq_one S' hS'ne hS'A i
  have hmarg_pos_of_mem : ∀ u ∈ S', ∀ i : Fin k, 0 < marg i (u i) := by
    intro u hu i
    dsimp only [marg]
    have hpos : 0 < (S'.filter (fun v => v i = u i)).card :=
      Finset.card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
    exact div_pos (by exact_mod_cast hpos) hS'_pos
  let Q : (Fin k → ZMod p) → ℝ := fun u => ∏ i : Fin k, marg i (u i)
  have hQ_sum_le : ∑ u ∈ S', Q u ≤ 1 := by
    have hsub : S' ⊆ Fintype.piFinset (fun _ : Fin k => A) := by
      intro u hu
      exact Fintype.mem_piFinset.mpr fun i => mem_erase.mpr ⟨hS'A u hu i, mem_univ _⟩
    calc ∑ u ∈ S', Q u
        ≤ ∑ u ∈ Fintype.piFinset (fun _ : Fin k => A), Q u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun u _ _ => Finset.prod_nonneg fun i _ => hmarg_nonneg i (u i))
      _ = ∏ i : Fin k, ∑ a ∈ A, marg i a := sum_prod_piFinset A marg
      _ = 1 := by simp [hmarg_sum]
  have hgibbs : ∑ u ∈ S', Real.log ((S'.card : ℝ) * Q u) ≤ 0 := by
    calc ∑ u ∈ S', Real.log ((S'.card : ℝ) * Q u)
        ≤ ∑ u ∈ S', ((S'.card : ℝ) * Q u - 1) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hQpos : 0 < Q u := Finset.prod_pos fun i _ => hmarg_pos_of_mem u hu i
          exact Real.log_le_sub_one_of_pos (mul_pos hS'_pos hQpos)
      _ = (S'.card : ℝ) * (∑ u ∈ S', Q u) - (S'.card : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (S'.card : ℝ) * 1 - (S'.card : ℝ) := by nlinarith
      _ = 0 := by ring
  have hexpand :
      ∑ u ∈ S', Real.log ((S'.card : ℝ) * Q u) =
        (S'.card : ℝ) * (Real.log (S'.card : ℝ) +
          ∑ i : Fin k, ∑ a ∈ A, marg i a * Real.log (marg i a)) := by
    have hterm : ∀ u ∈ S', Real.log ((S'.card : ℝ) * Q u) =
        Real.log (S'.card : ℝ) + ∑ i : Fin k, Real.log (marg i (u i)) := by
      intro u hu
      have hQpos : 0 < Q u := Finset.prod_pos fun i _ => hmarg_pos_of_mem u hu i
      rw [Real.log_mul hS'_pos.ne' hQpos.ne',
        Real.log_prod (fun i _ => (hmarg_pos_of_mem u hu i).ne')]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_comm, mul_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hgroup : ∑ u ∈ S', Real.log (marg i (u i)) =
        ∑ a ∈ A, ((S'.filter (fun u => u i = a)).card : ℝ) * Real.log (marg i a) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u i) (t := A)
        (fun u hu => mem_erase.mpr ⟨hS'A u hu i, mem_univ _⟩)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_congr rfl (fun u hu => by rw [(mem_filter.mp hu).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hgroup, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [marg]
    field_simp [hS'_pos.ne']
  have hneg : Real.log (S'.card : ℝ) +
      ∑ i : Fin k, ∑ a ∈ A, marg i a * Real.log (marg i a) ≤ 0 := by
    rw [hexpand] at hgibbs
    nlinarith
  have hkl_eq :
      ∑ i : Fin k, ∑ a ∈ A, marg i a * Real.log (q * marg i a) =
        (k : ℝ) * Real.log q + ∑ i : Fin k, ∑ a ∈ A, marg i a * Real.log (marg i a) := by
    have hinner : ∀ i : Fin k,
        ∑ a ∈ A, marg i a * Real.log (q * marg i a) =
          Real.log q + ∑ a ∈ A, marg i a * Real.log (marg i a) := by
      intro i
      have hterm : ∀ a ∈ A,
          marg i a * Real.log (q * marg i a) =
            marg i a * Real.log q + marg i a * Real.log (marg i a) := by
        intro a _
        rcases eq_or_lt_of_le (hmarg_nonneg i a) with h0 | hpos
        · rw [← h0]; simp
        · rw [Real.log_mul hq_pos.ne' hpos.ne']; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hmarg_sum i,
        one_mul]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hkl_eq]
  linarith

private lemma line_bad_freqs_bound {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (marg : ZMod p → ℝ) (hmarg_nonneg : ∀ a, 0 ≤ marg a)
    (hmarg_sum : ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, marg a = 1)
    {r : ℕ} (hr : 1 ≤ r) :
    let A : Finset (ZMod p) := Finset.univ.erase 0
    let q : ℝ := (p : ℝ) - 1
    let kl : ℝ := ∑ a ∈ A, marg a * Real.log (q * marg a)
    let Fline : ZMod p → ℂ := fun s => ∑ a ∈ A, (marg a : ℂ) * ZMod.stdAddChar (-(s * a))
    kl ≤ 1 / (576 * (r : ℝ) * q) →
    ∃ B_i : Finset (ZMod p),
      (B_i.card : ℝ) ≤ q / (2 * (r : ℝ)) ∧
      ∀ s ∈ A, s ∉ B_i → (2 * q)⁻¹ ≤ ‖Fline s‖ := by
  classical
  intro A q kl Fline hkl
  have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq2 : (2 : ℝ) ≤ q := by dsimp only [q]; linarith
  have hq_pos : 0 < q := by linarith
  have hkl_phi :
      kl = q⁻¹ * ∑ a ∈ A, (q * marg a * Real.log (q * marg a) - q * marg a + 1) :=
    kl_eq_phi_sum (by omega : 2 ≤ p) marg hmarg_sum
  have hkl_nonneg : 0 ≤ kl := by
    rw [hkl_phi]
    exact mul_nonneg (inv_nonneg.mpr hq_pos.le)
      (Finset.sum_nonneg fun a _ => phi_nonneg (mul_nonneg hq_pos.le (hmarg_nonneg a)))
  let g1 : ZMod p → ℝ := fun a =>
    if a ∈ A ∧ q * marg a ≤ 2 then marg a - q⁻¹ else 0
  let g2 : ZMod p → ℝ := fun a =>
    if a ∈ A ∧ 2 < q * marg a then marg a - q⁻¹ else 0
  let hat : (ZMod p → ℝ) → ZMod p → ℂ :=
    fun g s => ∑ a : ZMod p, (g a : ℂ) * ZMod.stdAddChar (-(s * a))
  have hdecomp : ∀ s ∈ A, Fline s + (q⁻¹ : ℂ) = hat g1 s + hat g2 s := by
    intro s hs
    have hsne : s ≠ 0 := (mem_erase.mp hs).1
    dsimp only [Fline]
    have h1 : (q⁻¹ : ℂ) = -∑ a ∈ A, (q⁻¹ : ℂ) * ZMod.stdAddChar (-(s * a)) := by
      rw [← Finset.mul_sum, sum_stdAddChar_erase_zero hsne]
      ring
    rw [h1, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    dsimp only [hat]
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    have hzero : ((g1 0 : ℂ) * ZMod.stdAddChar (-(s * 0)) +
        (g2 0 : ℂ) * ZMod.stdAddChar (-(s * 0))) = 0 := by
      simp [g1, g2, A]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haA : a ∈ A := ha
    by_cases hle : q * marg a ≤ 2
    · have hnot : ¬ (2 < q * marg a) := not_lt.mpr hle
      have hg1 : g1 a = marg a - q⁻¹ := by simp [g1, haA, hle]
      have hg2 : g2 a = 0 := by simp [g2, haA, hnot]
      rw [hg1, hg2]
      push_cast
      ring
    · have hlt : 2 < q * marg a := lt_of_not_ge hle
      have hg1 : g1 a = 0 := by simp [g1, haA, hle]
      have hg2 : g2 a = marg a - q⁻¹ := by simp [g2, haA, hlt]
      rw [hg1, hg2]
      push_cast
      ring
  have hhat2 : ∀ s : ZMod p, ‖hat g2 s‖ ≤ 1 / (4 * q) := by
    intro s
    have hnorm_le : ‖hat g2 s‖ ≤ ∑ a : ZMod p, |g2 a| := by
      calc ‖hat g2 s‖
          ≤ ∑ a : ZMod p, ‖(g2 a : ℂ) * ZMod.stdAddChar (-(s * a))‖ := norm_sum_le _ _
        _ = ∑ a : ZMod p, |g2 a| := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_stdAddChar, mul_one]
    have hsum_g2 : ∑ a : ZMod p, |g2 a| ≤ 6 * kl := by
      rw [hkl_phi]
      calc ∑ a : ZMod p, |g2 a|
          = ∑ a ∈ A, |g2 a| := by
              rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
              simp [g2, A]
        _ ≤ ∑ a ∈ A, 6 * q⁻¹ * (q * marg a * Real.log (q * marg a) - q * marg a + 1) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have haA : a ∈ A := ha
              by_cases hgt : 2 < q * marg a
              · have hg2 : g2 a = marg a - q⁻¹ := by simp [g2, haA, hgt]
                rw [hg2]
                have hpos_diff : 0 ≤ marg a - q⁻¹ := by
                  rw [sub_nonneg]
                  exact (inv_le_iff_one_le_mul₀' hq_pos).mpr (by linarith)
                rw [abs_of_nonneg hpos_diff]
                have h6 := sub_one_le_six_phi (le_of_lt hgt)
                have hdiv : marg a - q⁻¹ = q⁻¹ * (q * marg a - 1) := by
                  field_simp [hq_pos.ne']
                rw [hdiv]
                have := mul_le_mul_of_nonneg_left h6 (inv_nonneg.mpr hq_pos.le)
                linarith
              · have hg2 : g2 a = 0 := by simp [g2, haA, hgt]
                rw [hg2, abs_zero]
                have hphi := phi_nonneg (mul_nonneg hq_pos.le (hmarg_nonneg a))
                positivity
        _ = 6 * (q⁻¹ * ∑ a ∈ A, (q * marg a * Real.log (q * marg a) - q * marg a + 1)) := by
              rw [← Finset.mul_sum]; ring
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h576 : 1 / (576 * (r : ℝ) * q) ≤ 1 / (24 * q) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have h6eq : 6 * (1 / (24 * q)) = 1 / (4 * q) := by field_simp [hq_pos.ne']; ring
    linarith
  have hhat1_L2 : ∑ s ∈ A, ‖hat g1 s‖ ^ 2 ≤ 18 * kl := by
    have hle_all : ∑ s ∈ A, ‖hat g1 s‖ ^ 2 ≤ ∑ s : ZMod p, ‖hat g1 s‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _)
    rw [parseval_zmod g1] at hle_all
    have hp_le_2q : (p : ℝ) ≤ 2 * q := by dsimp only [q]; linarith
    have hsum_g1 : ∑ a : ZMod p, (g1 a) ^ 2 ≤ 9 * q⁻¹ * kl := by
      rw [hkl_phi]
      calc ∑ a : ZMod p, (g1 a) ^ 2
          = ∑ a ∈ A, (g1 a) ^ 2 := by
              rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
              simp [g1, A]
        _ ≤ ∑ a ∈ A, 9 * (q⁻¹) ^ 2 * (q * marg a * Real.log (q * marg a) - q * marg a + 1) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have haA : a ∈ A := ha
              by_cases hle : q * marg a ≤ 2
              · have hg1 : g1 a = marg a - q⁻¹ := by simp [g1, haA, hle]
                rw [hg1]
                have h9 := sq_sub_one_le_nine_phi (mul_nonneg hq_pos.le (hmarg_nonneg a)) hle
                have hdiv : (marg a - q⁻¹) ^ 2 = (q⁻¹) ^ 2 * (q * marg a - 1) ^ 2 := by
                  field_simp [hq_pos.ne']
                rw [hdiv]
                have := mul_le_mul_of_nonneg_left h9 (sq_nonneg (q⁻¹))
                linarith
              · have hg1 : g1 a = 0 := by simp [g1, haA, hle]
                rw [hg1, zero_pow (by norm_num)]
                have hphi := phi_nonneg (mul_nonneg hq_pos.le (hmarg_nonneg a))
                positivity
        _ = 9 * q⁻¹ * (q⁻¹ * ∑ a ∈ A, (q * marg a * Real.log (q * marg a) - q * marg a + 1)) := by
              rw [← Finset.mul_sum]; ring
    have hsq_le : (p : ℝ) * ∑ a : ZMod p, (g1 a) ^ 2 ≤ 18 * kl := by
      calc (p : ℝ) * ∑ a : ZMod p, (g1 a) ^ 2
          ≤ (p : ℝ) * (9 * q⁻¹ * kl) := mul_le_mul_of_nonneg_left hsum_g1 (by positivity)
        _ = (p : ℝ) * q⁻¹ * (9 * kl) := by ring
        _ ≤ (2 * q) * q⁻¹ * (9 * kl) := by
            have h9kl : 0 ≤ 9 * kl := by linarith
            gcongr
        _ = 18 * kl := by field_simp [hq_pos.ne']; ring
    linarith
  let B_i : Finset (ZMod p) := A.filter (fun s => 1 / (4 * q) < ‖hat g1 s‖)
  refine ⟨B_i, ?_, ?_⟩
  · have hmarkov : (B_i.card : ℝ) * (1 / (4 * q)) ^ 2 ≤ ∑ s ∈ A, ‖hat g1 s‖ ^ 2 := by
      calc (B_i.card : ℝ) * (1 / (4 * q)) ^ 2
          = ∑ _s ∈ B_i, (1 / (4 * q)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ B_i, ‖hat g1 s‖ ^ 2 := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hlt : 1 / (4 * q) < ‖hat g1 s‖ := (mem_filter.mp hs).2
            have hpos4 : (0 : ℝ) < 1 / (4 * q) := by positivity
            nlinarith [norm_nonneg (hat g1 s)]
        _ ≤ ∑ s ∈ A, ‖hat g1 s‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have h1 : (B_i.card : ℝ) * (1 / (4 * q)) ^ 2 ≤ 18 * (1 / (576 * (r : ℝ) * q)) := by
      have := mul_le_mul_of_nonneg_left hkl (by norm_num : (0 : ℝ) ≤ 18)
      linarith
    have h16 : (16 * q ^ 2) * (1 / (4 * q)) ^ 2 = 1 := by field_simp [hq_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 * q ^ 2)
    have h2 : (B_i.card : ℝ) ≤ (16 * q ^ 2) * (18 * (1 / (576 * (r : ℝ) * q))) := by
      calc (B_i.card : ℝ) = (B_i.card : ℝ) * ((16 * q ^ 2) * (1 / (4 * q)) ^ 2) := by rw [h16, mul_one]
        _ = (16 * q ^ 2) * ((B_i.card : ℝ) * (1 / (4 * q)) ^ 2) := by ring
        _ ≤ (16 * q ^ 2) * (18 * (1 / (576 * (r : ℝ) * q))) := hmul
    have heq : (16 * q ^ 2) * (18 * (1 / (576 * (r : ℝ) * q))) = q / (2 * (r : ℝ)) := by
      field_simp [hq_pos.ne', hr_pos.ne']
      ring
    linarith
  · intro s hsA hnotB
    have hhat1_le : ‖hat g1 s‖ ≤ 1 / (4 * q) := by
      by_contra hgt
      push Not at hgt
      exact hnotB (mem_filter.mpr ⟨hsA, hgt⟩)
    have hdiff_le : ‖Fline s + (q⁻¹ : ℂ)‖ ≤ 1 / (2 * q) := by
      rw [hdecomp s hsA]
      calc ‖hat g1 s + hat g2 s‖
          ≤ ‖hat g1 s‖ + ‖hat g2 s‖ := norm_add_le _ _
        _ ≤ 1 / (4 * q) + 1 / (4 * q) := add_le_add hhat1_le (hhat2 s)
        _ = 1 / (2 * q) := by field_simp [hq_pos.ne']; ring
    have hrev : ‖(q⁻¹ : ℂ)‖ - ‖Fline s‖ ≤ ‖Fline s + (q⁻¹ : ℂ)‖ := by
      have := norm_sub_norm_le (q⁻¹ : ℂ) (-Fline s)
      rw [norm_neg, sub_neg_eq_add, add_comm] at this
      exact this
    have hnorm_qinv : ‖(q⁻¹ : ℂ)‖ = q⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
    rw [hnorm_qinv] at hrev
    have hq_inv : (2 * q)⁻¹ = q⁻¹ - 1 / (2 * q) := by field_simp [hq_pos.ne']; ring
    linarith

private lemma good_coord_line_bound {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {k r : ℕ} (hr : 1 ≤ r)
    (S' : Finset (Fin k → ZMod p)) (hS'ne : S'.Nonempty)
    (hS'A : ∀ u ∈ S', ∀ i : Fin k, u i ≠ 0)
    (c : Fin r → ZMod p) (hc : ∀ j, c j ≠ 0)
    (i : Fin k) :
    let A : Finset (ZMod p) := Finset.univ.erase 0
    let q : ℝ := (p : ℝ) - 1
    let marg : ZMod p → ℝ := fun a => ((S'.filter (fun u => u i = a)).card : ℝ) / (S'.card : ℝ)
    let kl : ℝ := ∑ a ∈ A, marg a * Real.log (q * marg a)
    let F' : (Fin k → ZMod p) → ℂ :=
      fun w => (S'.card : ℂ)⁻¹ * ∑ u ∈ S', ZMod.stdAddChar (-(∑ α, w α * u α))
    kl ≤ 1 / (576 * (r : ℝ) * q) →
    q / (2 * (2 * q) ^ (2 * r)) ≤
      ∑ t ∈ A, ∏ j : Fin r, ‖F' (c j • (t • Pi.single i 1))‖ ^ 2 := by
  classical
  intro A q marg kl F' hkl
  have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq2 : (2 : ℝ) ≤ q := by dsimp only [q]; linarith
  have hq_pos : 0 < q := by linarith
  have hAcard : (A.card : ℝ) = q := by
    dsimp only [A, q]
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, Nat.cast_sub (by omega : 1 ≤ p)]
    norm_num
  have hmarg_nonneg : ∀ a, 0 ≤ marg a := fun a => by dsimp only [marg]; positivity
  have hmarg_sum : ∑ a ∈ A, marg a = 1 := marg_sum_eq_one S' hS'ne hS'A i
  have hF'_axis : ∀ s : ZMod p,
      F' (s • Pi.single i 1) = ∑ a ∈ A, (marg a : ℂ) * ZMod.stdAddChar (-(s * a)) := by
    intro s
    dsimp only [F', marg]
    have hdot : ∀ u : Fin k → ZMod p,
        (∑ α : Fin k, (s • Pi.single i (1 : ZMod p)) α * u α) = s * u i := by
      intro u
      rw [Finset.sum_eq_single i]
      · simp
      · intro α _ hα
        simp [Pi.single_eq_of_ne hα]
      · intro hi; exact absurd (mem_univ i) hi
    simp_rw [hdot]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u i) (t := A)
      (fun u hu => mem_erase.mpr ⟨hS'A u hu i, mem_univ _⟩)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl (fun u hu => by rw [(mem_filter.mp hu).2]),
      Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨B_i, hBi_card, hB_lb⟩ := line_bad_freqs_bound hp marg hmarg_nonneg hmarg_sum hr hkl
  let T_i : Finset (ZMod p) := A.filter (fun t => ∀ j : Fin r, c j * t ∉ B_i)
  have hTi_card : q / 2 ≤ (T_i.card : ℝ) := by
    let bad_t : Finset (ZMod p) := Finset.univ.biUnion (fun j : Fin r =>
      A.filter (fun t => c j * t ∈ B_i))
    have hcompl : A \ bad_t ⊆ T_i := by
      intro t ht
      rw [mem_sdiff] at ht
      refine mem_filter.mpr ⟨ht.1, fun j hj => ht.2 ?_⟩
      exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨ht.1, hj⟩⟩
    have hbad_le : (bad_t.card : ℝ) ≤ (r : ℝ) * (B_i.card : ℝ) := by
      have hnat : bad_t.card ≤ ∑ j : Fin r, (A.filter (fun t => c j * t ∈ B_i)).card :=
        Finset.card_biUnion_le
      have hslice : ∀ j : Fin r, (A.filter (fun t => c j * t ∈ B_i)).card ≤ B_i.card := by
        intro j
        have hinj : Set.InjOn (fun t : ZMod p => c j * t)
            (A.filter (fun t => c j * t ∈ B_i)) := by
          intro t₁ _ t₂ _ h
          exact mul_left_cancel₀ (hc j) h
        calc (A.filter (fun t => c j * t ∈ B_i)).card
            = ((A.filter (fun t => c j * t ∈ B_i)).image (fun t => c j * t)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ B_i.card := card_le_card (by
              intro s hs
              obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
              exact (mem_filter.mp ht).2)
      have hnat2 : bad_t.card ≤ r * B_i.card := by
        calc bad_t.card ≤ ∑ _j : Fin r, B_i.card :=
              le_trans hnat (Finset.sum_le_sum fun j _ => hslice j)
          _ = r * B_i.card := by simp
      exact_mod_cast hnat2
    have hA_le : A.card ≤ T_i.card + bad_t.card := by
      have h1 : A.card - bad_t.card ≤ (A \ bad_t).card := Finset.le_card_sdiff bad_t A
      have h2 : (A \ bad_t).card ≤ T_i.card := card_le_card hcompl
      omega
    have hA_le_r : q ≤ (T_i.card : ℝ) + (bad_t.card : ℝ) := by
      rw [← hAcard]
      exact_mod_cast hA_le
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hrBi : (r : ℝ) * (B_i.card : ℝ) ≤ q / 2 := by
      have := mul_le_mul_of_nonneg_left hBi_card hr_pos.le
      have heq : (r : ℝ) * (q / (2 * (r : ℝ))) = q / 2 := by field_simp [hr_pos.ne']
      linarith
    linarith
  have hpt : ∀ t ∈ T_i, ∀ j : Fin r, (2 * q)⁻¹ ≤ ‖F' (c j • (t • Pi.single i 1))‖ := by
    intro t ht j
    have htA : t ∈ A := (mem_filter.mp ht).1
    have htne : t ≠ 0 := (mem_erase.mp htA).1
    have hcj_t_A : c j * t ∈ A := mem_erase.mpr ⟨mul_ne_zero (hc j) htne, mem_univ _⟩
    have hnotB : c j * t ∉ B_i := (mem_filter.mp ht).2 j
    rw [smul_smul, hF'_axis (c j * t)]
    exact hB_lb (c j * t) hcj_t_A hnotB
  calc q / (2 * (2 * q) ^ (2 * r))
      = (q / 2) * ((2 * q)⁻¹ ^ 2) ^ r := by
          rw [inv_pow, inv_pow, ← pow_mul, div_eq_mul_inv, mul_inv, div_eq_mul_inv, mul_assoc]
    _ ≤ (T_i.card : ℝ) * ((2 * q)⁻¹ ^ 2) ^ r := by
          exact mul_le_mul_of_nonneg_right hTi_card (by positivity)
    _ = ∑ _t ∈ T_i, ∏ _j : Fin r, ((2 * q)⁻¹) ^ 2 := by
          simp [Finset.sum_const, Finset.prod_const]
    _ ≤ ∑ t ∈ T_i, ∏ j : Fin r, ‖F' (c j • (t • Pi.single i 1))‖ ^ 2 := by
          refine Finset.sum_le_sum fun t ht => ?_
          gcongr with j _
          exact hpt t ht j
    _ ≤ ∑ t ∈ A, ∏ j : Fin r, ‖F' (c j • (t • Pi.single i 1))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _)

/-! ### Part 5: Free coordinates for an injective linear map -/

private lemma exists_free_coords {p : ℕ} [Fact p.Prime] {n k : ℕ}
    (L : (Fin k → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)) (hL : Function.Injective L) :
    k ≤ n ∧
    ∃ (I : Finset (Fin n)) (eI : Fin k ≃ I) (T : (Fin k → ZMod p) ≃ₗ[ZMod p] (Fin k → ZMod p)),
      I.card = k ∧ ∀ y α, T y α = L y (eI α).1 := by
  classical
  have hkn : k ≤ n := by
    have h := LinearMap.finrank_le_finrank_of_injective hL
    simpa [Module.finrank_fin_fun] using h
  refine ⟨hkn, ?_⟩
  let v : Fin n → (Fin k → ZMod p) := fun i j => L (Pi.single j 1) i
  have hL_dot : ∀ (y : Fin k → ZMod p) (i : Fin n), L y i = ∑ j : Fin k, v i j * y j := by
    intro y i
    have hy : y = ∑ j : Fin k, y j • Pi.single j (1 : ZMod p) := by
      ext m
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, v]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  let U : Submodule (ZMod p) (Fin k → ZMod p) := Submodule.span (ZMod p) (Set.range v)
  have hU_top : U = ⊤ := by
    let Ψ : (Fin k → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) U :=
      { toFun := fun y =>
          { toFun := fun w => ∑ j : Fin k, w.1 j * y j
            map_add' := fun w₁ w₂ => by
              simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c w => by
              simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                mul_assoc, Finset.mul_sum] }
        map_add' := fun y₁ y₂ => by
          ext w
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, mul_add,
            Finset.sum_add_distrib]
        map_smul' := fun c y => by
          ext w
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      apply hL
      rw [map_zero]
      ext i
      rw [hL_dot y i]
      have hvi : v i ∈ U := Submodule.subset_span ⟨i, rfl⟩
      have h0 := LinearMap.congr_fun hy ⟨v i, hvi⟩
      simpa [Ψ] using h0
    have hfr_le : Module.finrank (ZMod p) (Fin k → ZMod p) ≤
        Module.finrank (ZMod p) (Module.Dual (ZMod p) U) :=
      LinearMap.finrank_le_finrank_of_injective hΨ_inj
    have hfr_dual : Module.finrank (ZMod p) (Module.Dual (ZMod p) U) = Module.finrank (ZMod p) U :=
      Subspace.dual_finrank_eq
    have hfr_U_le : Module.finrank (ZMod p) U ≤ Module.finrank (ZMod p) (Fin k → ZMod p) :=
      Submodule.finrank_le U
    exact Submodule.eq_top_of_finrank_eq (le_antisymm hfr_U_le (by omega))
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent (ZMod p) (Set.range v)
  have hs_top : Submodule.span (ZMod p) s = ⊤ := hs_span.trans hU_top
  let B : Module.Basis s (ZMod p) (Fin k → ZMod p) :=
    Module.Basis.mk hs_indep (by rw [Subtype.range_coe, hs_top])
  have : Fintype s := Fintype.ofFinite s
  have hs_card : Fintype.card s = k := by
    have h1 := Module.finrank_eq_card_basis B
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let chooseIdx : s → Fin n := fun x => Classical.choose (hs_sub x.2)
  have hchoose_spec : ∀ x : s, v (chooseIdx x) = x.1 := fun x => Classical.choose_spec (hs_sub x.2)
  have hchoose_inj : Function.Injective chooseIdx := by
    intro x₁ x₂ h
    apply Subtype.ext
    rw [← hchoose_spec x₁, ← hchoose_spec x₂, h]
  let I : Finset (Fin n) := Finset.univ.image chooseIdx
  have hI_card : I.card = k := by
    rw [Finset.card_image_of_injective _ hchoose_inj, Finset.card_univ, hs_card]
  let eI : Fin k ≃ I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI_card])).symm
  let Tlin : (Fin k → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p) :=
    { toFun := fun y α => L y (eI α).1
      map_add' := fun y₁ y₂ => by ext α; simp
      map_smul' := fun c y => by ext α; simp }
  have hT_inj : Function.Injective Tlin := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hvan_s : ∀ w ∈ s, ∑ j : Fin k, w j * y j = 0 := by
      intro w hw
      have hi_mem : chooseIdx ⟨w, hw⟩ ∈ I := mem_image.mpr ⟨⟨w, hw⟩, mem_univ _, rfl⟩
      let α : Fin k := eI.symm ⟨chooseIdx ⟨w, hw⟩, hi_mem⟩
      have hα : (eI α).1 = chooseIdx ⟨w, hw⟩ := by simp [α]
      have h0 : L y (chooseIdx ⟨w, hw⟩) = 0 := by
        rw [← hα]
        exact congr_fun hy α
      rw [hL_dot y _, hchoose_spec ⟨w, hw⟩] at h0
      exact h0
    let φ : (Fin k → ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun w => ∑ j : Fin k, w j * y j
        map_add' := fun w₁ w₂ => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c w => by simp [mul_assoc, Finset.mul_sum] }
    have hker : s ⊆ LinearMap.ker φ := fun w hw => hvan_s w hw
    have hker_top : LinearMap.ker φ = ⊤ := by
      rw [eq_top_iff, ← hs_top]
      exact Submodule.span_le.mpr hker
    ext j
    have hj : φ (Pi.single j 1) = 0 := by
      have : Pi.single j (1 : ZMod p) ∈ LinearMap.ker φ := by rw [hker_top]; trivial
      exact this
    simpa [φ, Pi.single_apply] using hj
  have hT_bij : Function.Bijective Tlin := Finite.injective_iff_bijective.mp hT_inj
  exact ⟨I, eI, LinearEquiv.ofBijective Tlin hT_bij, hI_card, fun _ _ => rfl⟩

/-! ### Part 6: Reparametrization to punctured grid and main affine slice bound -/

private lemma reparam_to_grid {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {n k r : ℕ}
    (a : Fin n → ZMod p)
    (L : (Fin k → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)) (hL : Function.Injective L)
    (hSne : (Finset.univ.filter (fun y : Fin k → ZMod p =>
      a + L y ∈ Finset.univ.filter (fun x : Fin n → ZMod p => ∀ i, x i ≠ 0))).Nonempty)
    (c : Fin r → ZMod p) :
    let V := Fin n → ZMod p
    let q := (p : ℝ) - 1
    let D := Finset.univ.filter (fun x : V => ∀ i, x i ≠ 0)
    let Y := Fin k → ZMod p
    let S := Finset.univ.filter (fun y : Y => a + L y ∈ D)
    let F := fun z : Y => (S.card : ℂ)⁻¹ * ∑ y ∈ S, ZMod.stdAddChar (-(∑ i, z i * y i))
    k ≤ n ∧
    ∃ S' : Finset Y,
      S'.Nonempty ∧
      (∀ u ∈ S', ∀ α : Fin k, u α ≠ 0) ∧
      (k : ℝ) * Real.log q - Real.log (S'.card : ℝ) ≤
        ((n - k : ℕ) : ℝ) * Real.log q / (q - 1) ∧
      (let F' : Y → ℂ := fun w => (S'.card : ℂ)⁻¹ * ∑ u ∈ S', ZMod.stdAddChar (-(∑ α, w α * u α))
       ∑ z ∈ (Finset.univ : Finset Y).erase 0, ∏ j : Fin r, ‖F (c j • z)‖ ^ 2 =
         ∑ w ∈ (Finset.univ : Finset Y).erase 0, ∏ j : Fin r, ‖F' (c j • w)‖ ^ 2) := by
  classical
  intro V q D Y S F
  obtain ⟨hkn, I, eI, T, hI_card, hT_spec⟩ := exists_free_coords L hL
  refine ⟨hkn, ?_⟩
  let A : Finset (ZMod p) := Finset.univ.erase 0
  have hAcard : A.card = p - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  let y₀ : Y := T.symm (fun α => -a (eI α).1)
  let Φ : Y → Y := fun u => T.symm u + y₀
  let Ψ : Y → Y := fun y => fun α => a (eI α).1 + T y α
  have hΦΨ : ∀ y : Y, Φ (Ψ y) = y := by
    intro y
    dsimp only [Φ, Ψ, y₀]
    have hsplit : (fun α => a (eI α).1 + T y α) = (fun α => a (eI α).1) + T y := rfl
    rw [hsplit, map_add, T.symm_apply_apply]
    have hneg : T.symm (fun α => -a (eI α).1) = -T.symm (fun α => a (eI α).1) := by
      have : (fun α => -a (eI α).1) = -(fun α => a (eI α).1) := rfl
      rw [this, map_neg]
    rw [hneg]
    abel
  have hΨΦ : ∀ u : Y, Ψ (Φ u) = u := by
    intro u
    ext α
    dsimp only [Φ, Ψ, y₀]
    rw [map_add, T.apply_symm_apply, T.apply_symm_apply]
    simp
  let S' : Finset Y := Finset.univ.filter (fun u : Y => a + L (Φ u) ∈ D)
  have hS'_card : S'.card = S.card := by
    refine Finset.card_bij (fun u _ => Φ u) ?_ ?_ ?_
    · intro u hu
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    · intro u₁ _ u₂ _ h
      have := congr_arg Ψ h
      rwa [hΨΦ, hΨΦ] at this
    · intro y hy
      refine ⟨Ψ y, mem_filter.mpr ⟨mem_univ _, ?_⟩, hΦΨ y⟩
      rw [hΦΨ y]
      exact (mem_filter.mp hy).2
  have hS'ne : S'.Nonempty := Finset.card_pos.mp (by rw [hS'_card]; exact hSne.card_pos)
  have hcoord_I : ∀ (u : Y) (α : Fin k), (a + L (Φ u)) (eI α).1 = u α := by
    intro u α
    have := congr_fun (hΨΦ u) α
    dsimp only [Ψ] at this
    rw [hT_spec] at this
    simpa [Pi.add_apply] using this
  have hS'A : ∀ u ∈ S', ∀ α : Fin k, u α ≠ 0 := by
    intro u hu α
    have hD := (mem_filter.mp (mem_filter.mp hu).2).2 (eI α).1
    rwa [hcoord_I u α] at hD
  refine ⟨S', hS'ne, hS'A, ?_, ?_⟩
  · -- Polynomial nonvanishing bound on A^k
    let J : Finset (Fin n) := Finset.univ \ I
    have hJ_card : J.card = n - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI_card]
    let ell : Fin n → MvPolynomial (Fin k) (ZMod p) := fun j =>
      MvPolynomial.C (a j + L y₀ j) +
        ∑ α : Fin k, MvPolynomial.C (L (T.symm (Pi.single α 1)) j) * MvPolynomial.X α
    have hell_eval : ∀ (j : Fin n) (u : Y),
        MvPolynomial.eval u (ell j) = (a + L (Φ u)) j := by
      intro j u
      dsimp only [ell, Φ]
      rw [map_add, MvPolynomial.eval_C, map_sum, Pi.add_apply, map_add, Pi.add_apply]
      have hu : u = ∑ α : Fin k, u α • Pi.single α (1 : ZMod p) := by
        ext β; simp [Finset.sum_apply, Pi.single_apply]
      have hLu : L (T.symm u) j = ∑ α : Fin k, L (T.symm (Pi.single α 1)) j * u α := by
        conv_lhs => rw [hu, map_sum, map_sum]
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun α _ => mul_comm _ _
      rw [hLu]
      have hsum_eval :
          ∑ α : Fin k, MvPolynomial.eval u
            (MvPolynomial.C (L (T.symm (Pi.single α 1)) j) * MvPolynomial.X α) =
          ∑ α : Fin k, L (T.symm (Pi.single α 1)) j * u α := by
        refine Finset.sum_congr rfl fun α _ => by simp
      rw [hsum_eval]
      ring
    have hell_deg : ∀ j : Fin n, (ell j).totalDegree ≤ 1 := by
      intro j
      dsimp only [ell]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · simp only [MvPolynomial.totalDegree_C, Nat.zero_le]
      · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun α _ => ?_)
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        simp
    let P : MvPolynomial (Fin k) (ZMod p) := ∏ j ∈ J, ell j
    have hP_deg : P.totalDegree ≤ n - k := by
      calc P.totalDegree ≤ ∑ j ∈ J, (ell j).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _j ∈ J, 1 := Finset.sum_le_sum fun j _ => hell_deg j
        _ = J.card := by simp
        _ = n - k := hJ_card
    let R : MvPolynomial (Fin k) (ZMod p) := redPoly p k P
    have hS'_eq_grid :
        S' = (Fintype.piFinset (fun _ : Fin k => A)).filter
          (fun u => MvPolynomial.eval u R ≠ 0) := by
      ext u
      simp only [S', D, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        have huA : ∀ α : Fin k, u α ≠ 0 := fun α => by
          have := h (eI α).1
          rwa [hcoord_I u α] at this
        refine ⟨Fintype.mem_piFinset.mpr fun α => mem_erase.mpr ⟨huA α, mem_univ _⟩, ?_⟩
        rw [eval_redPoly P huA]
        dsimp only [P]
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun j _ => by
          rw [hell_eval j u]; exact h j
      · rintro ⟨huGrid, hRne⟩ i
        have huA : ∀ α : Fin k, u α ≠ 0 := fun α =>
          (mem_erase.mp (Fintype.mem_piFinset.mp huGrid α)).1
        by_cases hi : i ∈ I
        · let α := eI.symm ⟨i, hi⟩
          have hα : (eI α).1 = i := by simp [α]
          rw [← hα, hcoord_I u α]
          exact huA α
        · have hiJ : i ∈ J := mem_sdiff.mpr ⟨mem_univ i, hi⟩
          rw [eval_redPoly P huA] at hRne
          dsimp only [P] at hRne
          rw [map_prod] at hRne
          have := Finset.prod_ne_zero_iff.mp hRne i hiJ
          rwa [hell_eval i u] at this
    have hRne : R ≠ 0 := by
      obtain ⟨u₀, hu₀⟩ := hS'ne
      rw [hS'_eq_grid] at hu₀
      intro h0
      have hne := (mem_filter.mp hu₀).2
      rw [h0, map_zero] at hne
      exact hne rfl
    obtain ⟨hR_supp, hR_deg⟩ := redPoly_support_spec (by omega : 2 ≤ p) P
    have hR_supp' : ∀ s ∈ R.support, ∀ α : Fin k, s α < A.card := fun s hs α => by
      rw [hAcard]; exact hR_supp s hs α
    obtain ⟨d, hd_lt, hd_sum, hd_card⟩ := card_nonzeros_grid_ge A R hRne hR_supp'
    have hd_lt' : ∀ α, d α < p - 1 := fun α => by rw [← hAcard]; exact hd_lt α
    have hd_sum' : ∑ α : Fin k, d α ≤ n - k := le_trans hd_sum (le_trans hR_deg hP_deg)
    have hd_card' : ∏ α : Fin k, (p - 1 - d α) ≤ S'.card := by
      rw [hS'_eq_grid, ← hAcard]
      exact hd_card
    exact entropy_loss_le_of_nonzeros hp3 d hd_lt' hd_sum' hd_card'
  · -- Adjoint invariance of Fourier sum
    intro F'
    let adj : (Fin k → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p) :=
      { toFun := fun z α => ∑ i : Fin k, z i * (T.symm (Pi.single α 1)) i
        map_add' := fun z₁ z₂ => by
          ext α
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun s z => by
          ext α
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring }
    have hadj_dot : ∀ z u : Fin k → ZMod p,
        ∑ α : Fin k, adj z α * u α = ∑ i : Fin k, z i * (T.symm u) i := by
      intro z u
      have hu : u = ∑ α : Fin k, u α • Pi.single α (1 : ZMod p) := by
        ext β; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, adj, LinearMap.coe_mk,
        AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => by ring
    have hadj_inj : Function.Injective adj := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      ext i
      have h0 := hadj_dot z (T (Pi.single i 1))
      rw [hz, T.symm_apply_apply] at h0
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h0
      have hsingle : ∑ j : Fin k, z j * (Pi.single i (1 : ZMod p) : Fin k → ZMod p) j = z i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hi; exact absurd (mem_univ i) hi
      rw [hsingle] at h0
      exact h0.symm
    have hadj_bij : Function.Bijective adj := Finite.injective_iff_bijective.mp hadj_inj
    have hnorm_F_eq : ∀ z : Fin k → ZMod p, ‖F z‖ = ‖F' (adj z)‖ := by
      intro z
      dsimp only [F, F']
      rw [hS'_card]
      have hsum : ∑ y ∈ S, ZMod.stdAddChar (-(∑ i, z i * y i)) =
          ZMod.stdAddChar (-(∑ i, z i * y₀ i)) *
            ∑ u ∈ S', ZMod.stdAddChar (-(∑ α, adj z α * u α)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun y _ => Ψ y) ?_ ?_ ?_ ?_
        · intro y hy
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [hΦΨ y]
          exact (mem_filter.mp hy).2
        · intro y₁ _ y₂ _ h
          have := congr_arg Φ h
          rwa [hΦΨ, hΦΨ] at this
        · intro u hu
          exact ⟨Φ u, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩, hΨΦ u⟩
        · intro y _
          rw [← AddChar.map_add_eq_mul]
          congr 1
          rw [hadj_dot z (Ψ y)]
          have hy : T.symm (Ψ y) + y₀ = y := hΦΨ y
          have hdot : ∑ i, z i * y i = (∑ i, z i * (T.symm (Ψ y)) i) + ∑ i, z i * y₀ i := by
            conv_lhs => rw [← hy]
            have hadd : ∀ i, (T.symm (Ψ y) + y₀) i = (T.symm (Ψ y)) i + y₀ i := fun _ => rfl
            simp_rw [hadd, mul_add]
            exact Finset.sum_add_distrib
          rw [hdot]
          ring
      rw [hsum, ← mul_assoc, mul_comm ((S.card : ℂ)⁻¹), mul_assoc, norm_mul, norm_stdAddChar,
        one_mul]
    refine Finset.sum_bij (fun z _ => adj z) ?_ ?_ ?_ ?_
    · intro z hz
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      intro h0
      exact (mem_erase.mp hz).1 (hadj_inj (by rw [h0, map_zero]))
    · intro z₁ _ z₂ _ h
      exact hadj_inj h
    · intro w hw
      obtain ⟨z, rfl⟩ := hadj_bij.2 w
      refine ⟨z, mem_erase.mpr ⟨?_, mem_univ _⟩, rfl⟩
      intro h0
      rw [h0, map_zero] at hw
      exact (mem_erase.mp hw).1 rfl
    · intro z _
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hnorm_F_eq (c j • z), map_smul]

private lemma affine_slice_fourier_lb {B : ℝ} {r : ℕ} (hB : 0 ≤ B) (hr : 1 ≤ r)
    {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hpB : B * (1 + 1152 * (r : ℝ) * Real.log ((p : ℝ) - 1)) / ((p : ℝ) - 1) ≤ 1 / 4)
    {b : ℝ} (_hb : 0 ≤ b) {n : ℕ}
    (hn : b * (1 + 1152 * (r : ℝ) * Real.log ((p : ℝ) - 1)) ≤ (n : ℝ) / 4)
    (k : ℕ)
    (hcodim : ((n - k : ℕ) : ℝ) ≤ B * (n : ℝ) * Real.log ((p : ℝ) / ((p : ℝ) - 1)) + b)
    (a : Fin n → ZMod p)
    (L : (Fin k → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
    (hL : Function.Injective L)
    (hSne : (Finset.univ.filter (fun y : Fin k → ZMod p =>
      a + L y ∈ Finset.univ.filter (fun x : Fin n → ZMod p => ∀ i, x i ≠ 0))).Nonempty)
    (c : Fin r → ZMod p) (hc : ∀ j, c j ≠ 0) :
    let V := Fin n → ZMod p
    let q := (p : ℝ) - 1
    let D := Finset.univ.filter (fun x : V => ∀ i, x i ≠ 0)
    let Y := Fin k → ZMod p
    let S := Finset.univ.filter (fun y : Y => a + L y ∈ D)
    let F := fun z : Y => (S.card : ℂ)⁻¹ * ∑ y ∈ S, ZMod.stdAddChar (-(∑ i, z i * y i))
    (n : ℝ) * q / (4 * (2 * q) ^ (2 * r)) ≤
      ∑ z ∈ (Finset.univ : Finset Y).erase 0, ∏ j, ‖F (c j • z)‖ ^ 2 := by
  classical
  intro V q D Y S F
  have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hq2 : (2 : ℝ) ≤ q := by dsimp only [q]; linarith
  have hq_pos : 0 < q := by linarith
  have hqm1_pos : 0 < q - 1 := by linarith
  obtain ⟨hkn, S', hS'ne, hS'A, hent_loss, hsum_eq⟩ := reparam_to_grid hp3 a L hL hSne c
  let F' : Y → ℂ := fun w => (S'.card : ℂ)⁻¹ * ∑ u ∈ S', ZMod.stdAddChar (-(∑ α, w α * u α))
  rw [hsum_eq]
  let A : Finset (ZMod p) := Finset.univ.erase 0
  let marg : Fin k → ZMod p → ℝ :=
    fun i a => ((S'.filter (fun u => u i = a)).card : ℝ) / (S'.card : ℝ)
  let kl : Fin k → ℝ := fun i => ∑ a ∈ A, marg i a * Real.log (q * marg i a)
  have hsum_kl : ∑ i : Fin k, kl i ≤ ((n - k : ℕ) : ℝ) * Real.log q / (q - 1) :=
    le_trans (sum_kl_le_entropy_loss (by omega : 2 ≤ p) S' hS'ne hS'A) hent_loss
  have hkl_nonneg : ∀ i : Fin k, 0 ≤ kl i := by
    intro i
    have hmarg_nonneg : ∀ a, 0 ≤ marg i a := fun a => by dsimp only [marg]; positivity
    have hmarg_sum : ∑ a ∈ A, marg i a = 1 := marg_sum_eq_one S' hS'ne hS'A i
    dsimp only [kl]
    rw [kl_eq_phi_sum (by omega : 2 ≤ p) (marg i) hmarg_sum]
    exact mul_nonneg (inv_nonneg.mpr hq_pos.le)
      (Finset.sum_nonneg fun a _ => phi_nonneg (mul_nonneg hq_pos.le (hmarg_nonneg a)))
  let G : Finset (Fin k) := Finset.univ.filter (fun i => kl i ≤ 1 / (576 * (r : ℝ) * q))
  let badG : Finset (Fin k) := Finset.univ.filter (fun i => 1 / (576 * (r : ℝ) * q) < kl i)
  have hbadG_card : (badG.card : ℝ) ≤
      576 * (r : ℝ) * q * (((n - k : ℕ) : ℝ) * Real.log q / (q - 1)) := by
    have hmarkov : (badG.card : ℝ) * (1 / (576 * (r : ℝ) * q)) ≤ ∑ i : Fin k, kl i := by
      calc (badG.card : ℝ) * (1 / (576 * (r : ℝ) * q))
          = ∑ _i ∈ badG, 1 / (576 * (r : ℝ) * q) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ badG, kl i := Finset.sum_le_sum fun i hi => le_of_lt (mem_filter.mp hi).2
        _ ≤ ∑ i : Fin k, kl i :=
            Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hkl_nonneg i)
    have hle := le_trans hmarkov hsum_kl
    have hpos : (0 : ℝ) < 576 * (r : ℝ) * q := by
      have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      positivity
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    have hcancel : (576 * (r : ℝ) * q) * ((badG.card : ℝ) * (1 / (576 * (r : ℝ) * q))) =
        (badG.card : ℝ) := by field_simp [hpos.ne']
    linarith
  have hG_add_badG : G.card + badG.card = k := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k)))
      (p := fun i => kl i ≤ 1 / (576 * (r : ℝ) * q))
    simpa only [G, badG, not_le, Finset.card_univ, Fintype.card_fin] using h
  have hG_ge : (n : ℝ) / 2 ≤ (G.card : ℝ) := by
    have hm_le : ((n - k : ℕ) : ℝ) ≤ B * (n : ℝ) / q + b := by
      have hlog_le : Real.log ((p : ℝ) / q) ≤ 1 / q := by
        have hpq : (p : ℝ) / q = 1 + 1 / q := by
          have hqp : (p : ℝ) = q + 1 := by dsimp only [q]; ring
          rw [hqp]
          field_simp [hq_pos.ne']
        have hpos : 0 < (p : ℝ) / q := by positivity
        have := Real.log_le_sub_one_of_pos hpos
        linarith
      have hBn : 0 ≤ B * (n : ℝ) := by positivity
      have hmul : B * (n : ℝ) * Real.log ((p : ℝ) / q) ≤ B * (n : ℝ) * (1 / q) :=
        mul_le_mul_of_nonneg_left hlog_le hBn
      have hdiv : B * (n : ℝ) * (1 / q) = B * (n : ℝ) / q := by ring
      have hcodim' : ((n - k : ℕ) : ℝ) ≤ B * (n : ℝ) * Real.log ((p : ℝ) / q) + b := hcodim
      linarith
    have hq_ratio : q / (q - 1) ≤ 2 := by
      rw [div_le_iff₀ hqm1_pos]
      linarith
    have hlogq_nonneg : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
    have hfac : 1 + 576 * (r : ℝ) * q * Real.log q / (q - 1) ≤
        1 + 1152 * (r : ℝ) * Real.log q := by
      have h1 : 576 * (r : ℝ) * q * Real.log q / (q - 1) =
          (576 * (r : ℝ) * Real.log q) * (q / (q - 1)) := by ring
      rw [h1]
      have : (576 * (r : ℝ) * Real.log q) * (q / (q - 1)) ≤
          (576 * (r : ℝ) * Real.log q) * 2 :=
        mul_le_mul_of_nonneg_left hq_ratio (by positivity)
      linarith
    have hloss_tot : ((n - k : ℕ) : ℝ) + (badG.card : ℝ) ≤ (n : ℝ) / 2 := by
      have h1 : ((n - k : ℕ) : ℝ) + (badG.card : ℝ) ≤
          ((n - k : ℕ) : ℝ) * (1 + 576 * (r : ℝ) * q * Real.log q / (q - 1)) := by
        have : 576 * (r : ℝ) * q * (((n - k : ℕ) : ℝ) * Real.log q / (q - 1)) =
            ((n - k : ℕ) : ℝ) * (576 * (r : ℝ) * q * Real.log q / (q - 1)) := by ring
        linarith
      have h2 : ((n - k : ℕ) : ℝ) * (1 + 576 * (r : ℝ) * q * Real.log q / (q - 1)) ≤
          (B * (n : ℝ) / q + b) * (1 + 1152 * (r : ℝ) * Real.log q) := by
        have hm_nonneg : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by positivity
        have hfac_pos : 0 ≤ 1 + 1152 * (r : ℝ) * Real.log q := by positivity
        calc ((n - k : ℕ) : ℝ) * (1 + 576 * (r : ℝ) * q * Real.log q / (q - 1))
            ≤ ((n - k : ℕ) : ℝ) * (1 + 1152 * (r : ℝ) * Real.log q) :=
              mul_le_mul_of_nonneg_left hfac hm_nonneg
          _ ≤ (B * (n : ℝ) / q + b) * (1 + 1152 * (r : ℝ) * Real.log q) :=
              mul_le_mul_of_nonneg_right hm_le hfac_pos
      have h3 : (B * (n : ℝ) / q) * (1 + 1152 * (r : ℝ) * Real.log q) ≤ (n : ℝ) / 4 := by
        have heq : (B * (n : ℝ) / q) * (1 + 1152 * (r : ℝ) * Real.log q) =
            (n : ℝ) * (B * (1 + 1152 * (r : ℝ) * Real.log q) / q) := by ring
        rw [heq]
        have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
        have hpB' : B * (1 + 1152 * (r : ℝ) * Real.log q) / q ≤ 1 / 4 := hpB
        have := mul_le_mul_of_nonneg_left hpB' hn_nonneg
        linarith
      have hn' : b * (1 + 1152 * (r : ℝ) * Real.log q) ≤ (n : ℝ) / 4 := hn
      linarith
    have hnk_eq : ((n - k : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by
      have : (n - k) + k = n := Nat.sub_add_cancel hkn
      exact_mod_cast this
    have hGk_eq : (G.card : ℝ) + (badG.card : ℝ) = (k : ℝ) := by exact_mod_cast hG_add_badG
    linarith
  let axisMap : Fin k × ZMod p → (Fin k → ZMod p) := fun p' => p'.2 • Pi.single p'.1 1
  have haxis_mem : ∀ p' ∈ G ×ˢ A, axisMap p' ∈ (Finset.univ : Finset Y).erase 0 := by
    intro ⟨i, t⟩ hmem
    have ht : t ≠ 0 := (mem_erase.mp (mem_product.mp hmem).2).1
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro h0
    have h0i : (axisMap (i, t)) i = (0 : Fin k → ZMod p) i := congr_fun h0 i
    dsimp only [axisMap] at h0i
    rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at h0i
    exact ht h0i
  have haxis_inj : Set.InjOn axisMap ((G ×ˢ A : Finset (Fin k × ZMod p)) : Set (Fin k × ZMod p)) := by
    intro ⟨i₁, t₁⟩ h₁ ⟨i₂, t₂⟩ h₂ heq
    have h₁' : i₁ ∈ G ∧ t₁ ∈ A := mem_product.mp (Finset.mem_coe.mp h₁)
    have ht₁ : t₁ ≠ 0 := (mem_erase.mp h₁'.2).1
    have hi : i₁ = i₂ := by
      by_contra hne
      have h0i : (axisMap (i₁, t₁)) i₁ = (axisMap (i₂, t₂)) i₁ := congr_fun heq i₁
      dsimp only [axisMap] at h0i
      rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        Pi.smul_apply, Pi.single_eq_of_ne hne, smul_eq_mul, mul_zero] at h0i
      exact ht₁ h0i
    subst hi
    have ht : t₁ = t₂ := by
      have h0i : (axisMap (i₁, t₁)) i₁ = (axisMap (i₁, t₂)) i₁ := congr_fun heq i₁
      dsimp only [axisMap] at h0i
      simpa only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] using h0i
    rw [ht]
  have hline_sum :
      ∑ i ∈ G, ∑ t ∈ A, ∏ j : Fin r, ‖F' (c j • (t • Pi.single i 1))‖ ^ 2 ≤
        ∑ w ∈ (Finset.univ : Finset Y).erase 0, ∏ j : Fin r, ‖F' (c j • w)‖ ^ 2 := by
    rw [← Finset.sum_product']
    calc ∑ p' ∈ G ×ˢ A, ∏ j : Fin r, ‖F' (c j • axisMap p')‖ ^ 2
        = ∑ w ∈ (G ×ˢ A).image axisMap, ∏ j : Fin r, ‖F' (c j • w)‖ ^ 2 :=
          (Finset.sum_image (f := fun w : Fin k → ZMod p => ∏ j : Fin r, ‖F' (c j • w)‖ ^ 2)
            haxis_inj).symm
      _ ≤ ∑ w ∈ (Finset.univ : Finset Y).erase 0, ∏ j : Fin r, ‖F' (c j • w)‖ ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _)
          intro w hw
          obtain ⟨p', hp', rfl⟩ := mem_image.mp hw
          exact haxis_mem p' hp'
  have hG_lb :
      (G.card : ℝ) * (q / (2 * (2 * q) ^ (2 * r))) ≤
        ∑ i ∈ G, ∑ t ∈ A, ∏ j : Fin r, ‖F' (c j • (t • Pi.single i 1))‖ ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    exact good_coord_line_bound hp3 hr S' hS'ne hS'A c hc i (mem_filter.mp hi).2
  have hfinal : (n : ℝ) * q / (4 * (2 * q) ^ (2 * r)) ≤
      (G.card : ℝ) * (q / (2 * (2 * q) ^ (2 * r))) := by
    have hcoeff_nonneg : 0 ≤ q / (2 * (2 * q) ^ (2 * r)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hG_ge hcoeff_nonneg
    have heq : ((n : ℝ) / 2) * (q / (2 * (2 * q) ^ (2 * r))) =
        (n : ℝ) * q / (4 * (2 * q) ^ (2 * r)) := by ring
    linarith
  linarith

private lemma exists_p0_bound {B : ℝ} {r : ℕ} (hB : 0 ≤ B) (hr : 1 ≤ r) :
    ∃ p₀ : ℕ, 3 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p →
      B * (1 + 1152 * (r : ℝ) * Real.log ((p : ℝ) - 1)) / ((p : ℝ) - 1) ≤ 1 / 4 := by
  let p₀ : ℕ := max 3 (Nat.ceil ((9220 * B * (r : ℝ)) ^ 2) + 1)
  refine ⟨p₀, le_max_left _ _, fun p hp => ?_⟩
  have hp3 : 3 ≤ p := le_trans (le_max_left _ _) hp
  have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  set q : ℝ := (p : ℝ) - 1 with hq_def
  have hq2 : (2 : ℝ) ≤ q := by dsimp only [q]; linarith
  have hq_pos : 0 < q := by linarith
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have h1_le_sq : 1 ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog_le : Real.log q ≤ 2 * Real.sqrt q := by
    have h1 : Real.log (Real.sqrt q) ≤ Real.sqrt q - 1 := Real.log_le_sub_one_of_pos hsq_pos
    have h2 : Real.log q = 2 * Real.log (Real.sqrt q) := by
      conv_lhs => rw [← Real.sq_sqrt hq_pos.le, Real.log_pow]
      push_cast
      ring
    linarith
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnum_le : 1 + 1152 * (r : ℝ) * Real.log q ≤ 2305 * (r : ℝ) * Real.sqrt q := by
    have h1 : 1152 * (r : ℝ) * Real.log q ≤ 1152 * (r : ℝ) * (2 * Real.sqrt q) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    nlinarith
  have hq_ge : (9220 * B * (r : ℝ)) ^ 2 ≤ q := by
    have hp_ge : Nat.ceil ((9220 * B * (r : ℝ)) ^ 2) + 1 ≤ p :=
      le_trans (le_max_right _ _) hp
    have hceil : (9220 * B * (r : ℝ)) ^ 2 ≤ (Nat.ceil ((9220 * B * (r : ℝ)) ^ 2) : ℝ) :=
      Nat.le_ceil _
    have hnat : ((Nat.ceil ((9220 * B * (r : ℝ)) ^ 2) : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by
      exact_mod_cast hp_ge
    dsimp only [q]
    linarith
  have hsq_ge : 9220 * B * (r : ℝ) ≤ Real.sqrt q := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 9220 * B * (r : ℝ))]
    exact Real.sqrt_le_sqrt hq_ge
  have hfrac : B * (1 + 1152 * (r : ℝ) * Real.log q) / q ≤ (2305 * B * (r : ℝ)) / Real.sqrt q := by
    have h1 : B * (1 + 1152 * (r : ℝ) * Real.log q) ≤ B * (2305 * (r : ℝ) * Real.sqrt q) :=
      mul_le_mul_of_nonneg_left hnum_le hB
    have h2 : B * (1 + 1152 * (r : ℝ) * Real.log q) / q ≤
        B * (2305 * (r : ℝ) * Real.sqrt q) / q := div_le_div_of_nonneg_right h1 hq_pos.le
    have h3 : B * (2305 * (r : ℝ) * Real.sqrt q) / q = (2305 * B * (r : ℝ)) / Real.sqrt q := by
      have hsq2 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq_pos.le
      rw [div_eq_div_iff hq_pos.ne' hsq_pos.ne']
      calc B * (2305 * (r : ℝ) * Real.sqrt q) * Real.sqrt q
          = 2305 * B * (r : ℝ) * (Real.sqrt q * Real.sqrt q) := by ring
        _ = 2305 * B * (r : ℝ) * q := by rw [hsq2]
    linarith
  have hfinal : (2305 * B * (r : ℝ)) / Real.sqrt q ≤ 1 / 4 := by
    rw [div_le_iff₀ hsq_pos]
    linarith
  linarith

end

end BenGreenU4BoxAux

theorem Conjectures.BenGreen.U4Box : (by
  classical
  exact
    ∀ (B : ℝ) (r : ℕ), 0 ≤ B → 1 ≤ r →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → ∀ b : ℝ, 0 ≤ b →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    let V := Fin n → ZMod p
    let q := (p : ℝ) - 1
    let D := Finset.univ.filter (fun x : V => ∀ i, x i ≠ 0)
    let pop := fun (D : Finset V) (v : V) => ((D.filter (fun x => x - v ∈ D)).card : ℝ)
    (∀ v, (q-1)^n ≤ pop D v) ∧
    (∀ k : ℕ, ((n-k : ℕ) : ℝ) ≤ B*n*Real.log (p/q)+b →
    let Y := Fin k → ZMod p
    ∀ (a : V) (L : Y →ₗ[ZMod p] V), Function.Injective L →
    let S := Finset.univ.filter (fun y : Y => a + L y ∈ D)
    S.Nonempty →
    let F := fun z : Y => (S.card : ℂ)⁻¹ * ∑ y ∈ S, ZMod.stdAddChar (-(∑ i, z i * y i))
    ∀ c : Fin r → ZMod p, (∀ j, c j ≠ 0) →
     (n : ℝ)*q / (4*(2*q)^(2*r)) ≤ ∑ z ∈ (Finset.univ : Finset Y).erase 0, ∏ j, ‖F (c j • z)‖^2)) := by
  classical
  intro B r hB hr
  obtain ⟨p₀, hp₀3, hp₀B⟩ := BenGreenU4BoxAux.exists_p0_bound hB hr
  refine ⟨p₀, fun p _ hp b hb => ?_⟩
  have hp3 : 3 ≤ p := le_trans hp₀3 hp
  let M : ℕ := Nat.ceil (4 * b * (1 + 1152 * (r : ℝ) * Real.log ((p : ℝ) - 1)))
  refine ⟨M + 1, fun n hn => ?_⟩
  dsimp only
  constructor
  · intro v
    exact BenGreenU4BoxAux.pop_box_ge (by omega : 2 ≤ p) n v
  · intro k hcodim a L hL hSne c hc
    have hn_bound : b * (1 + 1152 * (r : ℝ) * Real.log ((p : ℝ) - 1)) ≤ (n : ℝ) / 4 := by
      have h1 : 4 * b * (1 + 1152 * (r : ℝ) * Real.log ((p : ℝ) - 1)) ≤ (M : ℝ) := Nat.le_ceil _
      have h2 : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact BenGreenU4BoxAux.affine_slice_fourier_lb hB hr hp3 (hp₀B p hp) hb hn_bound
      k hcodim a L hL hSne c hc
