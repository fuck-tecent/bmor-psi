import Mathlib
import Main
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P009
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge

/- Original component Conjectures.Goldbach.KcShiftLem114FewCharacterFrequency.
Source SHA256 c21d208a22bd0f50688d4b2260ec485623f67722869054cbe3c67df09874c4b6; Git blob eefd2a69b65ef3e72739d3fa0a8c58165887b73d.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
Karalis-Cleveland, few character-frequency pairs with a large Dirichlet polynomial (Lemma 11.4 / Lemma 14.3).
Moment method: the n-th power of the marking polynomial is a Dirichlet polynomial whose coefficients are
controlled in l2 by a divisor count, then the hybrid mean value theorem and Chebyshev. The lower bound for the
normalising product uses an explicit short Mertens estimate (RH is a theorem in this library); in the range
log x <= 5/2 the statement follows from the trivial bound, and 5/2 < log x < 64 is excluded by the family conditions.
-/

namespace KcFew

section Generic

variable {k : ℕ} (Pf : Fin k → Finset ℕ)

/-- the prime of `b` in the class `i` (product over a singleton, so no choice is needed) -/
def sel (b : ℕ) (i : Fin k) : ℕ := ∏ ℓ ∈ b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i), ℓ

def Adm (b : ℕ) : Prop :=
  Squarefree b ∧ b.primeFactors.card = k ∧ ∀ i : Fin k, (b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)).card = 1

def Lev (u n : ℕ) : Prop := u ≠ 0 ∧ ∀ i : Fin k, (u.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)).card ≤ n

variable {Pf}

theorem sel_mem {b : ℕ} (hb : Adm Pf b) (i : Fin k) :
    sel Pf b i ∈ Pf i ∧ sel Pf b i ∈ b.primeFactors := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hb.2.2 i)
  have hs : sel Pf b i = p := by
    unfold sel; rw [hp, Finset.prod_singleton]
  have hmem : p ∈ b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i) := by rw [hp]; exact Finset.mem_singleton_self p
  rw [hs]
  exact ⟨(Finset.mem_filter.mp hmem).2, (Finset.mem_filter.mp hmem).1⟩

theorem prod_sel (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pf i) (Pf j)) {b : ℕ} (hb : Adm Pf b) :
    ∏ i : Fin k, sel Pf b i = b := by
  have hpd : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i => b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.disjoint_left.mp (hdisj i j hij)) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2
  have hsub : (Finset.univ : Finset (Fin k)).biUnion (fun i => b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i))
      ⊆ b.primeFactors := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hi).1
  have hcard : ((Finset.univ : Finset (Fin k)).biUnion
      (fun i => b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i))).card = k := by
    rw [Finset.card_biUnion hpd]
    simp [hb.2.2]
  have heq : (Finset.univ : Finset (Fin k)).biUnion (fun i => b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i))
      = b.primeFactors :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hb.2.1])
  have h1 : ∏ p ∈ b.primeFactors, p = b := Nat.prod_primeFactors_of_squarefree hb.1
  calc ∏ i : Fin k, sel Pf b i
      = ∏ p ∈ (Finset.univ : Finset (Fin k)).biUnion
          (fun i => b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)), p := by
        rw [Finset.prod_biUnion hpd]; rfl
    _ = b := by rw [heq, h1]

theorem sel_inj (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pf i) (Pf j)) {b b' : ℕ}
    (hb : Adm Pf b) (hb' : Adm Pf b') (h : sel Pf b = sel Pf b') : b = b' := by
  rw [← prod_sel hdisj hb, ← prod_sel hdisj hb', h]

theorem sum_inv_le (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pf i) (Pf j)) (A : Finset ℕ)
    (hA : ∀ b ∈ A, Adm Pf b) :
    ∑ b ∈ A, (1 : ℝ) / (b : ℝ) ≤ ∏ i : Fin k, ∑ ℓ ∈ Pf i, (1 : ℝ) / (ℓ : ℝ) := by
  classical
  rw [Finset.prod_univ_sum]
  have h1 : ∑ b ∈ A, (1 : ℝ) / (b : ℝ) = ∑ b ∈ A, ∏ i : Fin k, (1 : ℝ) / ((sel Pf b i : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod, prod_sel hdisj (hA b hb)]
  have hinj : Set.InjOn (sel Pf) (↑A : Set ℕ) := by
    intro b hb b' hb' h
    exact sel_inj hdisj (hA b hb) (hA b' hb') h
  have h2 : ∑ b ∈ A, ∏ i : Fin k, (1 : ℝ) / ((sel Pf b i : ℕ) : ℝ)
      = ∑ f ∈ A.image (sel Pf), ∏ i : Fin k, (1 : ℝ) / ((f i : ℕ) : ℝ) := by
    rw [Finset.sum_image hinj]
  rw [h1, h2]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro f hf
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
    rw [Fintype.mem_piFinset]
    intro i
    exact (sel_mem (hA b hb) i).1
  · intro f _ _
    apply Finset.prod_nonneg
    intro i _
    positivity

theorem card_dvd_le (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pf i) (Pf j)) (A : Finset ℕ)
    (hA : ∀ b ∈ A, Adm Pf b) (u n : ℕ) (hu : Lev Pf u n) :
    (A.filter (fun b => b ∣ u)).card ≤ n ^ k := by
  classical
  have h1 : (A.filter (fun b => b ∣ u)).card ≤
      (Fintype.piFinset (fun i : Fin k => u.primeFactors.filter (fun ℓ => ℓ ∈ Pf i))).card := by
    apply Finset.card_le_card_of_injOn (sel Pf)
    · intro b hb
      have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      have hs := sel_mem (hA b hb'.1) i
      rw [Finset.mem_filter]
      refine ⟨?_, hs.1⟩
      have hp := Nat.mem_primeFactors.mp hs.2
      exact Nat.mem_primeFactors.mpr ⟨hp.1, dvd_trans hp.2.1 hb'.2, hu.1⟩
    · intro b hb b' hb' h
      have hbm := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      have hbm' := Finset.mem_filter.mp (Finset.mem_coe.mp hb')
      exact sel_inj hdisj (hA b hbm.1) (hA b' hbm'.1) h
  rw [Fintype.card_piFinset] at h1
  have h2 : ∏ i : Fin k, (u.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)).card ≤ n ^ k := by
    have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin k))
      (fun i => (u.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)).card) n (fun i _ => hu.2 i)
    simpa using this
  exact h1.trans h2

theorem lev_one : Lev Pf 1 0 := by
  refine ⟨one_ne_zero, ?_⟩
  intro i
  simp

theorem lev_mul {u n b : ℕ} (hu : Lev Pf u n) (hb : Adm Pf b) : Lev Pf (u * b) (n + 1) := by
  have hb0 : b ≠ 0 := hb.1.ne_zero
  refine ⟨mul_ne_zero hu.1 hb0, ?_⟩
  intro i
  rw [Nat.primeFactors_mul hu.1 hb0, Finset.filter_union]
  calc ((u.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)) ∪ (b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i))).card
      ≤ (u.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)).card + (b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)).card :=
        Finset.card_union_le _ _
    _ ≤ n + 1 := by rw [hb.2.2 i]; exact Nat.add_le_add_right (hu.2 i) 1


/-- iterated Dirichlet convolution of `h` -/
noncomputable def cn (h : ℕ → ℂ) : ℕ → (ℕ → ℂ)
  | 0 => LSeries.delta
  | (n + 1) => LSeries.convolution (cn h n) h

theorem cn_zero (h : ℕ → ℂ) (u : ℕ) : cn h 0 u = if u = 1 then 1 else 0 := by
  show LSeries.delta u = _
  rfl

theorem cn_succ (h : ℕ → ℂ) (n u : ℕ) :
    cn h (n + 1) u = ∑ p ∈ u.divisorsAntidiagonal, cn h n p.1 * h p.2 := by
  show LSeries.convolution (cn h n) h u = _
  rw [LSeries.convolution_def]

theorem cn_lev (A : Finset ℕ) (hA : ∀ b ∈ A, Adm Pf b) (h : ℕ → ℂ) (hsupp : ∀ b, h b ≠ 0 → b ∈ A)
    (W : ℝ) (hW1 : 1 ≤ W) (hbW : ∀ b, h b ≠ 0 → (b : ℝ) ≤ W) :
    ∀ n u : ℕ, cn h n u ≠ 0 → Lev Pf u n ∧ 1 ≤ u ∧ (u : ℝ) ≤ W ^ n := by
  intro n
  induction n with
  | zero =>
    intro u hu
    rw [cn_zero] at hu
    have hu1 : u = 1 := by
      by_contra hne
      simp only [hne, ite_false] at hu
      exact hu rfl
    subst hu1
    exact ⟨lev_one, le_refl _, by simp⟩
  | succ n ih =>
    intro u hu
    rw [cn_succ] at hu
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    have hp' := Nat.mem_divisorsAntidiagonal.mp hp
    have h1 : cn h n p.1 ≠ 0 := left_ne_zero_of_mul hne
    have h2 : h p.2 ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨hl, h1le, hle⟩ := ih p.1 h1
    have hlev := lev_mul hl (hA _ (hsupp _ h2))
    rw [hp'.1] at hlev
    refine ⟨hlev, Nat.one_le_iff_ne_zero.mpr hp'.2, ?_⟩
    have hcast : (u : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by
      rw [← hp'.1]; push_cast; ring
    rw [hcast, pow_succ]
    exact mul_le_mul hle (hbW _ h2) (Nat.cast_nonneg _) (pow_nonneg (by linarith) n)

theorem cn_point (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pf i) (Pf j)) (A : Finset ℕ)
    (hA : ∀ b ∈ A, Adm Pf b) (h : ℕ → ℂ) (hsupp : ∀ b, h b ≠ 0 → b ∈ A)
    (W : ℝ) (hW1 : 1 ≤ W) (hbW : ∀ b, h b ≠ 0 → (b : ℝ) ≤ W) (n u : ℕ) :
    ‖cn h (n + 1) u‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ k *
      ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by
  classical
  have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ k *
      ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by positivity
  by_cases h0 : cn h (n + 1) u = 0
  · rw [h0, norm_zero]; simpa using hnn
  have hlev := (cn_lev A hA h hsupp W hW1 hbW (n + 1) u h0).1
  set D := u.divisorsAntidiagonal.filter (fun p => p.2 ∈ A) with hD
  have hsum : cn h (n + 1) u = ∑ p ∈ D, cn h n p.1 * h p.2 := by
    rw [cn_succ, hD, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.2 ∈ A
    · simp only [hp, ite_true]
    · simp only [hp, ite_false]
      have : h p.2 = 0 := by
        by_contra hne
        exact hp (hsupp _ hne)
      rw [this, mul_zero]
  have hcard : D.card ≤ (n + 1) ^ k := by
    have h1 : D.card ≤ (A.filter (fun b => b ∣ u)).card := by
      apply Finset.card_le_card_of_injOn (fun p => p.2)
      · intro p hp
        have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        have hpa := Nat.mem_divisorsAntidiagonal.mp hp'.1
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨hp'.2, Dvd.intro_left _ hpa.1⟩
      · intro p hp p' hp' heq
        have hpm := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
        have hpm' := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).1
        have heq' : p.2 = p'.2 := heq
        have hp2 : p.2 ≠ 0 := by
          intro hz
          rw [hz, mul_zero] at hpm
          exact hpm.2 hpm.1.symm
        have h1 : p.1 * p.2 = p'.1 * p.2 := by rw [hpm.1, heq', hpm'.1]
        have h2 : p.1 = p'.1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp2) h1
        exact Prod.ext h2 heq'
    exact h1.trans (card_dvd_le hdisj A hA u (n + 1) hlev)
  have hcardR : (D.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast hcard
  have hsub : ∑ p ∈ D, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 ≤
      ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro p _ _
    positivity
  have hsn : 0 ≤ ∑ p ∈ D, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by positivity
  calc ‖cn h (n + 1) u‖ ^ 2 = ‖∑ p ∈ D, cn h n p.1 * h p.2‖ ^ 2 := by rw [hsum]
    _ ≤ (∑ p ∈ D, ‖cn h n p.1 * h p.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (D.card : ℝ) * ∑ p ∈ D, ‖cn h n p.1 * h p.2‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = (D.card : ℝ) * ∑ p ∈ D, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by
        congr 1
        apply Finset.sum_congr rfl
        intro p _
        rw [norm_mul, mul_pow]
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ k * ∑ p ∈ D, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcardR hsn
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ k * ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsub (by positivity)

theorem cn_l2 (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pf i) (Pf j)) (A : Finset ℕ)
    (hA : ∀ b ∈ A, Adm Pf b) (h : ℕ → ℂ) (hsupp : ∀ b, h b ≠ 0 → b ∈ A)
    (W : ℝ) (hW1 : 1 ≤ W) (hbW : ∀ b, h b ≠ 0 → (b : ℝ) ≤ W)
    (Γ : ℝ) (hΓ : ∀ F : Finset ℕ, ∑ b ∈ F, ‖h b‖ ^ 2 ≤ Γ) :
    ∀ n : ℕ, ∀ F : Finset ℕ, ∑ u ∈ F, ‖cn h n u‖ ^ 2 ≤ ((n.factorial : ℝ)) ^ k * Γ ^ n := by
  classical
  have hΓ0 : 0 ≤ Γ := by simpa using hΓ ∅
  intro n
  induction n with
  | zero =>
    intro F
    have h1 : ∑ u ∈ F, ‖cn h 0 u‖ ^ 2 ≤ ∑ u ∈ F, (if u = 1 then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro u _
      rw [cn_zero]
      by_cases hu : u = 1
      · simp [hu]
      · simp [hu]
    have h2 : ∑ u ∈ F, (if u = 1 then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    simpa using h1.trans h2
  | succ n ih =>
    intro F
    have hpt : ∀ u ∈ F, ‖cn h (n + 1) u‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ k *
        ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 :=
      fun u _ => cn_point hdisj A hA h hsupp W hW1 hbW n u
    have hpd : (↑F : Set ℕ).PairwiseDisjoint (fun u : ℕ => u.divisorsAntidiagonal) := by
      intro u _ u' _ huu
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hp'
      have h1 := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have h2 := (Nat.mem_divisorsAntidiagonal.mp hp').1
      exact huu (h1.symm.trans h2)
    set R := F.biUnion (fun u : ℕ => u.divisorsAntidiagonal) with hR
    have hdouble : ∑ u ∈ F, ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2
        = ∑ p ∈ R, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by
      rw [hR, Finset.sum_biUnion hpd]
    have hprod : ∑ p ∈ R, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 ≤
        ∑ p ∈ (R.image Prod.fst) ×ˢ (R.image Prod.snd), ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rw [Finset.mem_product]
        exact ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
      · intro p _ _
        positivity
    have hsplit : ∑ p ∈ (R.image Prod.fst) ×ˢ (R.image Prod.snd), ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2
        = (∑ a ∈ R.image Prod.fst, ‖cn h n a‖ ^ 2) * (∑ b ∈ R.image Prod.snd, ‖h b‖ ^ 2) := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
    have hI := ih (R.image Prod.fst)
    have hG := hΓ (R.image Prod.snd)
    have hfa : 0 ≤ ((n.factorial : ℝ)) ^ k * Γ ^ n := by positivity
    have hsn : 0 ≤ ∑ b ∈ R.image Prod.snd, ‖h b‖ ^ 2 := by positivity
    have hmain : ∑ u ∈ F, ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 ≤
        ((n.factorial : ℝ)) ^ k * Γ ^ n * Γ := by
      rw [hdouble]
      refine hprod.trans ?_
      rw [hsplit]
      exact mul_le_mul hI hG hsn hfa
    calc ∑ u ∈ F, ‖cn h (n + 1) u‖ ^ 2
        ≤ ∑ u ∈ F, ((n + 1 : ℕ) : ℝ) ^ k *
            ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := Finset.sum_le_sum hpt
      _ = ((n + 1 : ℕ) : ℝ) ^ k *
            ∑ u ∈ F, ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ k * (((n.factorial : ℝ)) ^ k * Γ ^ n * Γ) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = (((n + 1).factorial : ℝ)) ^ k * Γ ^ (n + 1) := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ]; ring


theorem cn_supp_nat (h : ℕ → ℂ) (m : ℕ) (hm : ∀ b, h b ≠ 0 → b ∈ Finset.Icc 1 m) :
    ∀ n u : ℕ, cn h n u ≠ 0 → u ∈ Finset.Icc 1 (m ^ n) := by
  intro n
  induction n with
  | zero =>
    intro u hu
    rw [cn_zero] at hu
    have hu1 : u = 1 := by
      by_contra hne
      simp only [hne, ite_false] at hu
      exact hu rfl
    subst hu1
    simp
  | succ n ih =>
    intro u hu
    rw [cn_succ] at hu
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    have hp' := Nat.mem_divisorsAntidiagonal.mp hp
    have h1 := Finset.mem_Icc.mp (ih p.1 (left_ne_zero_of_mul hne))
    have h2 := Finset.mem_Icc.mp (hm p.2 (right_ne_zero_of_mul hne))
    rw [Finset.mem_Icc, ← hp'.1, pow_succ]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (by rw [hp'.1]; exact hp'.2), Nat.mul_le_mul h1.2 h2.2⟩

theorem LSeries_fin (f : ℕ → ℂ) (M : ℕ) (hf : ∀ u, f u ≠ 0 → u ∈ Finset.Icc 1 M) (τ : ℝ) :
    LSeriesSummable f (-(Complex.I * (τ : ℂ))) ∧
    LSeries f (-(Complex.I * (τ : ℂ))) =
      ∑ u ∈ Finset.Icc 1 M, f u * (u : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  have hz : ∀ u, u ∉ Finset.Icc 1 M → LSeries.term f (-(Complex.I * (τ : ℂ))) u = 0 := by
    intro u hu
    have h0 : f u = 0 := by
      by_contra hne
      exact hu (hf u hne)
    rw [LSeries.term_def]
    split_ifs
    · rfl
    · rw [h0, zero_div]
  constructor
  · exact summable_of_ne_finset_zero hz
  · unfold LSeries
    rw [tsum_eq_sum hz]
    apply Finset.sum_congr rfl
    intro u hu
    have hu0 : u ≠ 0 := by
      have := (Finset.mem_Icc.mp hu).1
      omega
    rw [LSeries.term_of_ne_zero hu0, Complex.cpow_neg, div_inv_eq_mul]

theorem pow_identity (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (h : ℕ → ℂ) (m : ℕ)
    (hm : ∀ b, h b ≠ 0 → b ∈ Finset.Icc 1 m) (τ : ℝ) :
    ∀ n : ℕ, LSeries (fun u : ℕ => ψ (u : ZMod q) * cn h n u) (-(Complex.I * (τ : ℂ))) =
      (LSeries (fun u : ℕ => ψ (u : ZMod q) * h u) (-(Complex.I * (τ : ℂ)))) ^ n := by
  intro n
  induction n with
  | zero =>
    have h1 : (fun u : ℕ => ψ (u : ZMod q) * cn h 0 u) = LSeries.delta := by
      funext u
      rw [cn_zero]
      by_cases hu : u = 1
      · subst hu
        simp [LSeries.delta]
      · simp [LSeries.delta, hu]
    rw [h1, pow_zero]
    exact congrFun LSeries_delta _
  | succ n ih =>
    have h1 : (fun u : ℕ => ψ (u : ZMod q) * cn h (n + 1) u) =
        LSeries.convolution (fun u : ℕ => ψ (u : ZMod q) * cn h n u) (fun u : ℕ => ψ (u : ZMod q) * h u) := by
      have := DirichletCharacter.mul_convolution_distrib ψ (cn h n) h
      exact this.symm
    have hs1 : LSeriesSummable (fun u : ℕ => ψ (u : ZMod q) * cn h n u) (-(Complex.I * (τ : ℂ))) := by
      refine (LSeries_fin _ (m ^ n) ?_ τ).1
      intro u hu
      exact cn_supp_nat h m hm n u (right_ne_zero_of_mul hu)
    have hs2 : LSeriesSummable (fun u : ℕ => ψ (u : ZMod q) * h u) (-(Complex.I * (τ : ℂ))) := by
      refine (LSeries_fin _ m ?_ τ).1
      intro u hu
      exact hm u (right_ne_zero_of_mul hu)
    rw [h1, LSeries_convolution' hs1 hs2, ih, pow_succ]

/-- The n-th power of a twisted Dirichlet polynomial with coefficients `h` is the twisted
Dirichlet polynomial with coefficients `cn h n`. -/
theorem pow_poly (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (h : ℕ → ℂ) (m : ℕ)
    (hm : ∀ b, h b ≠ 0 → b ∈ Finset.Icc 1 m) (τ : ℝ) (n M : ℕ)
    (hM : ∀ u, cn h n u ≠ 0 → u ∈ Finset.Icc 1 M) :
    (∑ b ∈ Finset.Icc 1 m, (ψ (b : ZMod q) * h b) * (b : ℂ) ^ (Complex.I * (τ : ℂ))) ^ n =
      ∑ u ∈ Finset.Icc 1 M, cn h n u * ψ (u : ZMod q) * (u : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  have h1 := (LSeries_fin (fun u : ℕ => ψ (u : ZMod q) * h u) m
    (fun u hu => hm u (right_ne_zero_of_mul hu)) τ).2
  have h2 := (LSeries_fin (fun u : ℕ => ψ (u : ZMod q) * cn h n u) M
    (fun u hu => hM u (right_ne_zero_of_mul hu)) τ).2
  rw [← h1, ← pow_identity q ψ h m hm τ n, h2]
  apply Finset.sum_congr rfl
  intro u _
  ring


theorem cont_poly (c : ℕ → ℂ) (M : ℕ) :
    Continuous (fun τ : ℝ => ∑ u ∈ Finset.Icc 1 M, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))) := by
  apply continuous_finsetSum
  intro u hu
  have hu0 : (u : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hu).1
    exact Nat.cast_ne_zero.mpr (by omega)
  exact continuous_const.mul
    ((continuous_const.mul Complex.continuous_ofReal).const_cpow (Or.inl hu0))

theorem cheb (a b : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ τ, 0 ≤ f τ) (S : Set ℝ)
    (hS : MeasurableSet S) (hSJ : S ⊆ Set.Icc a b) (h1 : ∀ τ ∈ S, 1 ≤ f τ) :
    MeasureTheory.volume.real S ≤ ∫ τ in Set.Icc a b, f τ := by
  have hint : MeasureTheory.IntegrableOn f (Set.Icc a b) := hf.continuousOn.integrableOn_Icc
  have hSfin : MeasureTheory.volume S < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono hSJ) measure_Icc_lt_top
  have e1 : MeasureTheory.volume.real S = ∫ _τ in S, (1 : ℝ) := by
    rw [MeasureTheory.setIntegral_const]; simp
  rw [e1]
  calc ∫ _τ in S, (1 : ℝ) ≤ ∫ τ in S, f τ :=
        MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const hSfin.ne)
          (hint.mono_set hSJ) hS h1
    _ ≤ ∫ τ in Set.Icc a b, f τ :=
        MeasureTheory.setIntegral_mono_set hint (Filter.Eventually.of_forall hf0)
          (Filter.Eventually.of_forall hSJ)

set_option maxHeartbeats 2000000 in
theorem moment_bound (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pf i) (Pf j)) (A : Finset ℕ)
    (hA : ∀ b ∈ A, Adm Pf b) (m : ℕ) (hAm : ∀ b ∈ A, b ∈ Finset.Icc 1 m)
    (h : ℕ → ℂ) (hsupp : ∀ b, h b ≠ 0 → b ∈ A) (W : ℝ) (hW1 : 1 ≤ W)
    (hbW : ∀ b, h b ≠ 0 → (b : ℝ) ≤ W)
    (Γ : ℝ) (hΓ : ∀ F : Finset ℕ, ∑ b ∈ F, ‖h b‖ ^ 2 ≤ Γ)
    (q : ℕ) [NeZero q] (ρ : ℝ) (hρ : 0 < ρ) (T₀ T : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    ∑ ψ : DirichletCharacter ℂ q, MeasureTheory.volume.real (Set.Icc T₀ (T₀ + T) ∩
        {τ : ℝ | ρ < ‖∑ b ∈ Finset.Icc 1 m, (ψ (b : ZMod q) * h b) * (b : ℂ) ^ (Complex.I * (τ : ℂ))‖})
      ≤ ((ρ ^ 2)⁻¹) ^ n * (16 * (Nat.totient q : ℝ) * (T + W ^ n / (q : ℝ)) *
          (((n.factorial : ℝ)) ^ k * Γ ^ n)) := by
  classical
  have hU1 : 1 ≤ W ^ n := one_le_pow₀ hW1
  have hsuppM : ∀ u, cn h n u ≠ 0 → u ∈ Finset.Icc 1 (Nat.floor (W ^ n)) := by
    intro u hu
    obtain ⟨-, h1, h2⟩ := cn_lev A hA h hsupp W hW1 hbW n u hu
    exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩
  have hm : ∀ b, h b ≠ 0 → b ∈ Finset.Icc 1 m := fun b hb => hAm b (hsupp b hb)
  have hpow : ∀ (ψ : DirichletCharacter ℂ q) (τ : ℝ),
      (∑ b ∈ Finset.Icc 1 m, (ψ (b : ZMod q) * h b) * (b : ℂ) ^ (Complex.I * (τ : ℂ))) ^ n =
      ∑ u ∈ Finset.Icc 1 (Nat.floor (W ^ n)), cn h n u * ψ (u : ZMod q) * (u : ℂ) ^ (Complex.I * (τ : ℂ)) :=
    fun ψ τ => pow_poly q ψ h m hm τ n _ hsuppM
  obtain ⟨hmv, -⟩ := Conjectures.Goldbach.KcShiftLem113HybridMeanValue q T₀ T (W ^ n) hT hU1 (cn h n)
  have hl2 := cn_l2 hdisj A hA h hsupp W hW1 hbW Γ hΓ n (Finset.Icc 1 (Nat.floor (W ^ n)))
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hcheb : ∀ ψ : DirichletCharacter ℂ q, MeasureTheory.volume.real (Set.Icc T₀ (T₀ + T) ∩
        {τ : ℝ | ρ < ‖∑ b ∈ Finset.Icc 1 m, (ψ (b : ZMod q) * h b) * (b : ℂ) ^ (Complex.I * (τ : ℂ))‖})
      ≤ ((ρ ^ 2)⁻¹) ^ n * ∫ τ in Set.Icc T₀ (T₀ + T),
        ‖∑ u ∈ Finset.Icc 1 (Nat.floor (W ^ n)), cn h n u * ψ (u : ZMod q) * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 := by
    intro ψ
    have hc1 : Continuous (fun τ : ℝ =>
        ∑ b ∈ Finset.Icc 1 m, (ψ (b : ZMod q) * h b) * (b : ℂ) ^ (Complex.I * (τ : ℂ))) :=
      cont_poly (fun b => ψ (b : ZMod q) * h b) m
    have hc2 : Continuous (fun τ : ℝ =>
        ∑ u ∈ Finset.Icc 1 (Nat.floor (W ^ n)), cn h n u * ψ (u : ZMod q) * (u : ℂ) ^ (Complex.I * (τ : ℂ))) :=
      cont_poly (fun u => cn h n u * ψ (u : ZMod q)) _
    rw [← MeasureTheory.integral_const_mul]
    apply cheb
    · exact continuous_const.mul ((continuous_norm.comp hc2).pow 2)
    · intro τ; positivity
    · exact measurableSet_Icc.inter (isOpen_lt continuous_const (continuous_norm.comp hc1)).measurableSet
    · exact Set.inter_subset_left
    · intro τ hτ
      have hlt : ρ < ‖∑ b ∈ Finset.Icc 1 m, (ψ (b : ZMod q) * h b) * (b : ℂ) ^ (Complex.I * (τ : ℂ))‖ := hτ.2
      rw [← hpow ψ τ, norm_pow, ← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]
      apply one_le_pow₀
      rw [inv_mul_eq_div, le_div_iff₀ hρ2, one_mul]
      exact pow_le_pow_left₀ hρ.le hlt.le 2
  have hκ : 0 ≤ ((ρ ^ 2)⁻¹) ^ n := by positivity
  have hfac : 0 ≤ 16 * (Nat.totient q : ℝ) * (T + W ^ n / (q : ℝ)) := by positivity
  calc ∑ ψ : DirichletCharacter ℂ q, MeasureTheory.volume.real (Set.Icc T₀ (T₀ + T) ∩
        {τ : ℝ | ρ < ‖∑ b ∈ Finset.Icc 1 m, (ψ (b : ZMod q) * h b) * (b : ℂ) ^ (Complex.I * (τ : ℂ))‖})
      ≤ ∑ ψ : DirichletCharacter ℂ q, ((ρ ^ 2)⁻¹) ^ n * ∫ τ in Set.Icc T₀ (T₀ + T),
        ‖∑ u ∈ Finset.Icc 1 (Nat.floor (W ^ n)), cn h n u * ψ (u : ZMod q) * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 :=
        Finset.sum_le_sum (fun ψ _ => hcheb ψ)
    _ = ((ρ ^ 2)⁻¹) ^ n * ∑ ψ : DirichletCharacter ℂ q, ∫ τ in Set.Icc T₀ (T₀ + T),
        ‖∑ u ∈ Finset.Icc 1 (Nat.floor (W ^ n)), cn h n u * ψ (u : ZMod q) * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ ((ρ ^ 2)⁻¹) ^ n * (16 * (Nat.totient q : ℝ) * (T + W ^ n / (q : ℝ)) *
          ∑ u ∈ Finset.Icc 1 (Nat.floor (W ^ n)), ‖cn h n u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmv hκ
    _ ≤ ((ρ ^ 2)⁻¹) ^ n * (16 * (Nat.totient q : ℝ) * (T + W ^ n / (q : ℝ)) *
          (((n.factorial : ℝ)) ^ k * Γ ^ n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2 hfac) hκ


theorem gamma_bound (A : Finset ℕ) (Vv Y : ℝ) (hV : 0 < Vv) (hY : 0 < Y)
    (hsumA : ∑ b ∈ A, (1 : ℝ) / (b : ℝ) ≤ Vv) (h : ℕ → ℂ) (hsupp : ∀ b, h b ≠ 0 → b ∈ A)
    (hb : ∀ b, h b ≠ 0 → Y ≤ (b : ℝ) ∧ ‖h b‖ ≤ 4 / (Vv * (b : ℝ))) :
    ∀ F : Finset ℕ, ∑ b ∈ F, ‖h b‖ ^ 2 ≤ 16 / (Vv * Y) := by
  classical
  intro F
  have hc : 0 ≤ 16 / (Vv ^ 2 * Y) := by positivity
  have hpt : ∀ b ∈ F, ‖h b‖ ^ 2 ≤ if b ∈ A then 16 / (Vv ^ 2 * Y) * ((1 : ℝ) / (b : ℝ)) else 0 := by
    intro b _
    by_cases h0 : h b = 0
    · rw [h0, norm_zero]
      split_ifs
      · have : (0 : ℝ) ≤ (1 : ℝ) / (b : ℝ) := by positivity
        have := mul_nonneg hc this
        simpa using this
      · simp
    · have hbA := hsupp b h0
      obtain ⟨hYb, hn⟩ := hb b h0
      have hb0 : 0 < (b : ℝ) := lt_of_lt_of_le hY hYb
      simp only [hbA, ite_true]
      have h1 : ‖h b‖ ^ 2 ≤ (4 / (Vv * (b : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      have h2 : (4 / (Vv * (b : ℝ))) ^ 2 ≤ 16 / (Vv ^ 2 * Y) * ((1 : ℝ) / (b : ℝ)) := by
        have e1 : (4 / (Vv * (b : ℝ))) ^ 2 = 16 / (Vv ^ 2 * ((b : ℝ) * (b : ℝ))) := by
          field_simp; ring
        have e2 : 16 / (Vv ^ 2 * Y) * ((1 : ℝ) / (b : ℝ)) = 16 / (Vv ^ 2 * (Y * (b : ℝ))) := by
          field_simp
        rw [e1, e2]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYb hb0.le) (by positivity)
      exact h1.trans h2
  calc ∑ b ∈ F, ‖h b‖ ^ 2
      ≤ ∑ b ∈ F, (if b ∈ A then 16 / (Vv ^ 2 * Y) * ((1 : ℝ) / (b : ℝ)) else 0) := Finset.sum_le_sum hpt
    _ = ∑ b ∈ F.filter (fun b => b ∈ A), 16 / (Vv ^ 2 * Y) * ((1 : ℝ) / (b : ℝ)) := by
        rw [Finset.sum_filter]
    _ ≤ ∑ b ∈ A, 16 / (Vv ^ 2 * Y) * ((1 : ℝ) / (b : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro b hb'
          exact (Finset.mem_filter.mp hb').2
        · intro b _ _
          have : (0 : ℝ) ≤ (1 : ℝ) / (b : ℝ) := by positivity
          exact mul_nonneg hc this
    _ = 16 / (Vv ^ 2 * Y) * ∑ b ∈ A, (1 : ℝ) / (b : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 16 / (Vv ^ 2 * Y) * Vv := mul_le_mul_of_nonneg_left hsumA hc
    _ = 16 / (Vv * Y) := by field_simp

theorem final_numerics (k n : ℕ) (Y Vv ρ T x : ℝ) (q : ℕ) (hq : 1 ≤ q) (hY : 0 < Y)
    (hV : (1 / 2 : ℝ) ^ k ≤ Vv) (hρ : 0 < ρ) (hT : 0 ≤ T) (hT2 : T ≤ 4 * x ^ 2)
    (hn1 : (4 * Y) ^ n ≤ (q : ℝ) * x ^ 2) (hn2 : (q : ℝ) * x ^ 2 < (4 * Y) ^ (n + 1)) :
    ((ρ ^ 2)⁻¹) ^ n * (16 * (Nat.totient q : ℝ) * (T + (4 * Y) ^ n / (q : ℝ)) *
        (((n.factorial : ℝ)) ^ k * (16 / (Vv * Y)) ^ n)) ≤
      320 * Y * (2 ^ ((k : ℝ) + 6) * ρ ^ (-2 : ℝ)) ^ n * ((n.factorial : ℝ) ^ k) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hVpos : 0 < Vv := lt_of_lt_of_le (by positivity) hV
  have hφ : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hφ0 : (0 : ℝ) ≤ (Nat.totient q : ℝ) := Nat.cast_nonneg _
  have hdiv : (4 * Y) ^ n / (q : ℝ) ≤ x ^ 2 := by
    rw [div_le_iff₀ hq0]; linarith
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hpow0 : 0 < (4 * Y) ^ n := by positivity
  have h1 : 16 * (Nat.totient q : ℝ) * (T + (4 * Y) ^ n / (q : ℝ)) ≤ 320 * Y * (4 * Y) ^ n := by
    have h2 : T + (4 * Y) ^ n / (q : ℝ) ≤ 5 * x ^ 2 := by linarith
    have h3 : 0 ≤ T + (4 * Y) ^ n / (q : ℝ) := by positivity
    have h4 : (Nat.totient q : ℝ) * (T + (4 * Y) ^ n / (q : ℝ)) ≤ (q : ℝ) * (5 * x ^ 2) :=
      mul_le_mul hφ h2 h3 hq0.le
    have h5 : (4 * Y) ^ (n + 1) = 4 * Y * (4 * Y) ^ n := by rw [pow_succ]; ring
    nlinarith
  have hfac : 0 ≤ ((n.factorial : ℝ)) ^ k := by positivity
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hrpow : ρ ^ (-2 : ℝ) = (ρ ^ 2)⁻¹ := by
    rw [Real.rpow_neg hρ.le, Real.rpow_two]
  have h2k : (2 : ℝ) ^ ((k : ℝ) + 6) = 2 ^ k * 64 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    have : (2 : ℝ) ^ (6 : ℝ) = 64 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [this]
  have hinv : 1 / Vv ≤ 2 ^ k := by
    rw [div_le_iff₀ hVpos]
    have : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ k := by positivity
    nlinarith
  have hbase : (ρ ^ 2)⁻¹ * (4 * Y) * (16 / (Vv * Y)) ≤ 2 ^ ((k : ℝ) + 6) * ρ ^ (-2 : ℝ) := by
    rw [hrpow, h2k]
    have e : (ρ ^ 2)⁻¹ * (4 * Y) * (16 / (Vv * Y)) = (ρ ^ 2)⁻¹ * (64 * (1 / Vv)) := by
      field_simp; ring
    rw [e]
    have hinvρ : 0 ≤ (ρ ^ 2)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hinv hinvρ]
  have hbase0 : 0 ≤ (ρ ^ 2)⁻¹ * (4 * Y) * (16 / (Vv * Y)) := by positivity
  have hpown : ((ρ ^ 2)⁻¹ * (4 * Y) * (16 / (Vv * Y))) ^ n ≤ (2 ^ ((k : ℝ) + 6) * ρ ^ (-2 : ℝ)) ^ n :=
    pow_le_pow_left₀ hbase0 hbase n
  have hκ : 0 ≤ ((ρ ^ 2)⁻¹) ^ n := by positivity
  have hΓn : 0 ≤ (16 / (Vv * Y)) ^ n := by positivity
  calc ((ρ ^ 2)⁻¹) ^ n * (16 * (Nat.totient q : ℝ) * (T + (4 * Y) ^ n / (q : ℝ)) *
        (((n.factorial : ℝ)) ^ k * (16 / (Vv * Y)) ^ n))
      ≤ ((ρ ^ 2)⁻¹) ^ n * (320 * Y * (4 * Y) ^ n * (((n.factorial : ℝ)) ^ k * (16 / (Vv * Y)) ^ n)) := by
        apply mul_le_mul_of_nonneg_left _ hκ
        exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hfac hΓn)
    _ = 320 * Y * ((ρ ^ 2)⁻¹ * (4 * Y) * (16 / (Vv * Y))) ^ n * ((n.factorial : ℝ)) ^ k := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ 320 * Y * (2 ^ ((k : ℝ) + 6) * ρ ^ (-2 : ℝ)) ^ n * ((n.factorial : ℝ) ^ k) := by
        apply mul_le_mul_of_nonneg_right _ hfac
        exact mul_le_mul_of_nonneg_left hpown (by positivity)

end Generic

noncomputable def P (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs))

def inA (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P k θ₂ x lam N i)).card = 1)

noncomputable def V (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) : ℝ :=
  ∏ i : Fin k, ∑ ℓ ∈ P k θ₂ x lam N i, (1 : ℝ) / (ℓ : ℝ)

noncomputable def Aset (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) : Finset ℕ :=
  @Finset.filter ℕ (inA k θ₂ x lam N) (Classical.decPred (inA k θ₂ x lam N)) (Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂))))

noncomputable def Bg (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (g : ℕ → ℂ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) : ℂ :=
  (1 / (V k θ₂ x lam N : ℂ)) * ∑ b ∈ Aset k θ₂ x lam N, g b * χ (b : ZMod q) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ)

def fam (k : ℕ) (B θ₂ x : ℝ) (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) : Prop :=
  B * Real.log (Real.log x) ≤ lam 1 ∧ lam k ≤ (Real.log x) ^ θ₂ ∧ (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) ∧ (1 / 4) * (Real.log x) ^ B ≤ Y ∧ Y ≤ Real.exp (3 * (Real.log x) ^ θ₂) ∧ (∀ b : ℕ, ‖g b‖ ≤ 4) ∧ (∀ b : ℕ, ¬ (Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y) → g b = 0)

noncomputable def meas (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (g : ℕ → ℂ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ₁ T₀ T : ℝ) : ℝ :=
  MeasureTheory.volume.real (Set.Icc T₀ (T₀ + T) ∩ {τ : ℝ | ρ₁ < ‖Bg k θ₂ x lam N g q χ τ‖})

/-! ### Region MID (about 100 lines): fam is contradictory for 5/2 < log x < 64.
fam gives 2 log L ≤ B log L ≤ lam 1 ≤ lam k ≤ L ^ θ₂ ≤ sqrt L, and 2 log L > sqrt L on [5/2, 64]. -/

theorem one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem lam_sep (k : ℕ) (B θ₂ x : ℝ) (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) (hB : 2 ≤ B) (hx : 3 ≤ x)
    (hfam : fam k B θ₂ x lam Y g) :
    ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ k → 2 * lam i < lam j := by
  obtain ⟨h1, -, h3, -⟩ := hfam
  have hL : 1 < Real.log x :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hx)
  have hlam1 : 0 < lam 1 := by
    have : 0 < Real.log (Real.log x) := Real.log_pos hL
    nlinarith
  have hpos : ∀ i : ℕ, 1 ≤ i → i ≤ k → 0 < lam i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; exact hlam1
    | succ n hn ih =>
      intro hnk
      have := ih (by omega)
      have h7 := h3 n hn (by omega)
      linarith
  intro i j hi hij
  induction j, hij using Nat.le_induction with
  | base =>
    intro hjk
    have := hpos i hi (by omega)
    have h7 := h3 i hi (by omega)
    linarith
  | succ n hn ih =>
    intro hnk
    have h2 := ih (by omega)
    have hp := hpos n (by omega) (by omega)
    have h7 := h3 n (by omega) (by omega)
    linarith

theorem P_disjoint (k : ℕ) (B θ₂ x : ℝ) (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) (N : ℤ) (hB : 2 ≤ B)
    (hx : 3 ≤ x) (hfam : fam k B θ₂ x lam Y g) :
    ∀ i j : Fin k, i ≠ j → Disjoint (P k θ₂ x lam N i) (P k θ₂ x lam N j) := by
  have hsep := lam_sep k B θ₂ x lam Y g hB hx hfam
  have key : ∀ i j : Fin k, i < j → Disjoint (P k θ₂ x lam N i) (P k θ₂ x lam N j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    have hijn : (i : ℕ) < (j : ℕ) := hij
    have hjk : (j : ℕ) < k := j.isLt
    have hlt : 2 * lam ((i : ℕ) + 1) < lam ((j : ℕ) + 1) :=
      hsep _ _ (by omega) (by omega) (by omega)
    have hexp : Real.exp (2 * lam ((i : ℕ) + 1)) < Real.exp (lam ((j : ℕ) + 1)) :=
      Real.exp_lt_exp.mpr hlt
    linarith [h1'.2.2.1, h2'.2.1]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

set_option maxHeartbeats 2000000 in
/-- Region MOMENT. -/
theorem core1_of_V (θ₂ B : ℝ) (hθ : 0 < θ₂) (hθ2 : θ₂ < 1 / 2) (hB : 2 ≤ B) (k : ℕ) (hk : 1 ≤ k)
    (x : ℝ) (hx : 3 ≤ x) (N : ℤ) (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x)
    (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) (hfam : fam k B θ₂ x lam Y g)
    (q : ℕ) [NeZero q] (hq : 1 ≤ q) (ω₀ : DirichletCharacter ℂ q)
    (n₁ : ℕ) (hn1 : (4 * Y) ^ n₁ ≤ (q : ℝ) * x ^ 2) (hn2 : (q : ℝ) * x ^ 2 < (4 * Y) ^ (n₁ + 1))
    (ρ₁ : ℝ) (hρ : 0 < ρ₁) (T₀ T : ℝ) (hT : 0 ≤ T) (hT2 : T ≤ 4 * x ^ 2)
    (hV : (1 / 2 : ℝ) ^ k ≤ V k θ₂ x lam N) :
    (∑ ψ : DirichletCharacter ℂ q, meas k θ₂ x lam N g q (ψ * ω₀) ρ₁ T₀ T) ≤
      320 * Y * (2 ^ ((k : ℝ) + 6) * ρ₁ ^ (-2 : ℝ)) ^ n₁ * ((Nat.factorial n₁ : ℝ) ^ k) := by
  classical
  have hdisj := P_disjoint k B θ₂ x lam Y g N hB hx hfam
  have hAadm : ∀ b ∈ Aset k θ₂ x lam N, Adm (P k θ₂ x lam N) b :=
    fun b hb => (Finset.mem_filter.mp hb).2
  have hAm : ∀ b ∈ Aset k θ₂ x lam N,
      b ∈ Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂))) :=
    fun b hb => (Finset.mem_filter.mp hb).1
  have hVpos : 0 < V k θ₂ x lam N := lt_of_lt_of_le (by positivity) hV
  obtain ⟨-, -, -, hY1, -, hg4, hgsupp⟩ := hfam
  have hL1 : 1 < Real.log x :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hx)
  have hLB : 1 ≤ (Real.log x) ^ B := Real.one_le_rpow hL1.le (by linarith)
  have hY0 : 0 < Y := by linarith
  have hW1 : 1 ≤ 4 * Y := by linarith
  have hsumA : ∑ b ∈ Aset k θ₂ x lam N, (1 : ℝ) / (b : ℝ) ≤ V k θ₂ x lam N :=
    sum_inv_le hdisj _ hAadm
  -- the coefficients
  set h : ℕ → ℂ := fun b => if b ∈ Aset k θ₂ x lam N then
    g b * ω₀ (b : ZMod q) / (((V k θ₂ x lam N : ℝ) : ℂ) * (b : ℂ)) else 0 with hh
  have hsupp : ∀ b, h b ≠ 0 → b ∈ Aset k θ₂ x lam N := by
    intro b hb
    by_contra hne
    apply hb
    simp only [hh, hne, ite_false]
  have hgne : ∀ b, h b ≠ 0 → g b ≠ 0 := by
    intro b hb hg0
    apply hb
    simp only [hh, hg0, zero_mul, zero_div, ite_self]
  have hrange : ∀ b, h b ≠ 0 → Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y := by
    intro b hb
    by_contra hne
    exact hgne b hb (hgsupp b hne)
  have hnorm : ∀ b, h b ≠ 0 → ‖h b‖ ≤ 4 / (V k θ₂ x lam N * (b : ℝ)) := by
    intro b hb
    have hbA := hsupp b hb
    have hb0 : 0 < (b : ℝ) := lt_of_lt_of_le hY0 (hrange b hb).1
    have e : h b = g b * ω₀ (b : ZMod q) / (((V k θ₂ x lam N : ℝ) : ℂ) * (b : ℂ)) := by
      simp only [hh, hbA, ite_true]
    rw [e, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg hVpos.le]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc ‖g b‖ * ‖ω₀ (b : ZMod q)‖ ≤ 4 * 1 :=
          mul_le_mul (hg4 b) (ω₀.norm_le_one _) (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have hΓ := gamma_bound (Aset k θ₂ x lam N) (V k θ₂ x lam N) Y hVpos hY0 hsumA h hsupp
    (fun b hb => ⟨(hrange b hb).1, hnorm b hb⟩)
  have hBg : ∀ (ψ : DirichletCharacter ℂ q) (τ : ℝ), Bg k θ₂ x lam N g q (ψ * ω₀) τ =
      ∑ b ∈ Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂))),
        (ψ (b : ZMod q) * h b) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) := by
    intro ψ τ
    have hsub : ∑ b ∈ Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂))),
        (ψ (b : ZMod q) * h b) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) =
        ∑ b ∈ Aset k θ₂ x lam N, (ψ (b : ZMod q) * h b) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) := by
      symm
      apply Finset.sum_subset (fun b hb => hAm b hb)
      intro b _ hbA
      have : h b = 0 := by
        by_contra hne
        exact hbA (hsupp b hne)
      rw [this, mul_zero, zero_mul]
    rw [hsub]
    unfold Bg
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have e : h b = g b * ω₀ (b : ZMod q) / (((V k θ₂ x lam N : ℝ) : ℂ) * (b : ℂ)) := by
      simp only [hh, hb, ite_true]
    rw [e, MulChar.mul_apply]
    ring
  have hmb := moment_bound hdisj (Aset k θ₂ x lam N) hAadm _ hAm h hsupp (4 * Y) hW1
    (fun b hb => (hrange b hb).2) (16 / (V k θ₂ x lam N * Y)) hΓ q ρ₁ hρ T₀ T hT n₁
  have hmeas : ∀ ψ : DirichletCharacter ℂ q, meas k θ₂ x lam N g q (ψ * ω₀) ρ₁ T₀ T =
      MeasureTheory.volume.real (Set.Icc T₀ (T₀ + T) ∩
        {τ : ℝ | ρ₁ < ‖∑ b ∈ Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂))),
          (ψ (b : ZMod q) * h b) * (b : ℂ) ^ (Complex.I * (τ : ℂ))‖}) := by
    intro ψ
    unfold meas
    simp only [hBg]
  rw [Finset.sum_congr rfl (fun ψ _ => hmeas ψ)]
  exact hmb.trans (final_numerics k n₁ Y (V k θ₂ x lam N) ρ₁ T x q hq hY0 hV hρ hT hT2 hn1 hn2)

/-- RH for the Riemann zeta function, from the library theorem. -/
theorem zeta_ne_zero_right (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro h0
  by_cases h1 : s.re < 1
  · have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = 0 := by
      rw [DirichletCharacter.LFunction_modOne_eq]; exact h0
    have := LFunction_eq_zero_re 1 (1 : DirichletCharacter ℂ 1) s (by linarith) h1 hL
    linarith
  · exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h1) h0

/-- log r ≤ log 2 * (r/2)^n for r ≥ 2 when n log 2 ≥ 1. -/
theorem log_scale (r : ℝ) (hr : 2 ≤ r) (n : ℕ) (hn : 1 ≤ (n : ℝ) * Real.log 2) :
    Real.log r ≤ Real.log 2 * (r / 2) ^ n := by
  have hu : 1 ≤ r / 2 := by linarith
  have hu0 : 0 < r / 2 := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn0 : 0 < (n : ℝ) := by
    by_contra h
    have : (n : ℝ) ≤ 0 := not_lt.mp h
    nlinarith
  have h1 : Real.log r = Real.log 2 + Real.log (r / 2) := by
    rw [Real.log_div (by linarith) (by norm_num)]; ring
  have h2 : (n : ℝ) * Real.log (r / 2) ≤ (r / 2) ^ n - 1 := by
    have := Real.log_le_sub_one_of_pos (pow_pos hu0 n)
    rw [Real.log_pow] at this
    exact this
  have h3 : 0 ≤ (r / 2) ^ n - 1 := by
    have := one_le_pow₀ hu (n := n)
    linarith
  have h4 : Real.log (r / 2) ≤ Real.log 2 * ((r / 2) ^ n - 1) := by
    have h5 : (n : ℝ) * Real.log (r / 2) ≤ (n : ℝ) * (Real.log 2 * ((r / 2) ^ n - 1)) := by
      have : (r / 2) ^ n - 1 ≤ ((n : ℝ) * Real.log 2) * ((r / 2) ^ n - 1) := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_left h5 hn0
  rw [h1]
  nlinarith

/-- The explicit Chebyshev bound |θ(t) - t| ≤ 0.13 t for t ≥ 4096 (under RH, a theorem here). -/
theorem theta_close (t : ℝ) (ht : 4096 ≤ t) :
    |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ 13 / 100 * t := by
  have ht0 : 0 < t := by linarith
  have h3 := Conjectures.Goldbach.ExplicitPsiSubTheta t (by linarith)
  dsimp only at h3
  obtain ⟨hps0, hth0⟩ := h3
  have hsch := Conjectures.Goldbach.RhSchoenfeldPsi zeta_ne_zero_right t (by linarith)
  set θ : ℝ := ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ) with hθ
  set ψ : ℝ := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n with hψ
  have hkey : |θ - t| ≤ Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t
      + Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) := by
    have h1 : |θ - t| ≤ |θ - ψ| + |ψ - t| := by
      have : θ - t = (θ - ψ) + (ψ - t) := by ring
      rw [this]; exact abs_add_le _ _
    have h2 : |θ - ψ| = ψ - θ := by
      rw [abs_sub_comm, abs_of_nonneg hps0]
    linarith
  -- the twelfth root
  set r : ℝ := t ^ (1 / 12 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos ht0 _
  have hr12 : r ^ 12 = t := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hr4 : t ^ (1 / 3 : ℝ) = r ^ 4 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hr6 : Real.sqrt t = r ^ 6 := by
    have : t = (r ^ 6) ^ 2 := by rw [← hr12]; ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hr2 : 2 ≤ r := by
    by_contra h
    have hlt : r < 2 := not_le.mp h
    have : r ^ 12 < 2 ^ 12 := pow_lt_pow_left₀ hlt hr0.le (by norm_num)
    rw [hr12] at this
    norm_num at this
    linarith
  have hlogt : Real.log t = 12 * Real.log r := by
    rw [← hr12, Real.log_pow]; norm_num
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hl2 : 0 < Real.log 2 := by linarith
  have hlog8 := log_scale r hr2 8 (by norm_num; linarith)
  have hlog3 := log_scale r hr2 3 (by norm_num; linarith)
  have hlogr0 : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hr6' : (64 : ℝ) ≤ r ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hr2 6
    norm_num at this
    linarith
  have hr6pos : 0 < r ^ 6 := by positivity
  -- (a)
  have ha : Real.log 4 * Real.sqrt t ≤ 217 / 10000 * t := by
    rw [hr6, ← hr12, hlog4]
    have : r ^ 12 = r ^ 6 * r ^ 6 := by ring
    rw [this]
    nlinarith
  -- (b)
  have hb : 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤ 65 / 1000 * t := by
    rw [hr4, hlogt, ← hr12]
    have h8 : (r / 2) ^ 8 = r ^ 8 / 256 := by rw [div_pow]; norm_num
    rw [h8] at hlog8
    have hr8 : 0 < r ^ 8 := by positivity
    have hr4pos : 0 < r ^ 4 := by positivity
    have e : r ^ 12 = r ^ 4 * r ^ 8 := by ring
    rw [e]
    have h1 : Real.log r ≤ 0.6931471808 * (r ^ 8 / 256) := by
      have : Real.log 2 * (r ^ 8 / 256) ≤ 0.6931471808 * (r ^ 8 / 256) :=
        mul_le_mul_of_nonneg_right hl2b.le (by positivity)
      linarith
    have h2 : 2 * r ^ 4 * (12 * Real.log r) ≤ 2 * r ^ 4 * (12 * (0.6931471808 * (r ^ 8 / 256))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 2 * r ^ 4 * (12 * (0.6931471808 * (r ^ 8 / 256))) ≤ 65 / 1000 * (r ^ 4 * r ^ 8) := by
      have : 0 ≤ r ^ 4 * r ^ 8 := by positivity
      nlinarith
    linarith
  -- (c)
  have hc : Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) ≤ 431 / 10000 * t := by
    rw [hr6, hlogt, ← hr12]
    have h3' : (r / 2) ^ 3 = r ^ 3 / 8 := by rw [div_pow]; norm_num
    rw [h3'] at hlog3
    have hr3 : 0 < r ^ 3 := by positivity
    have h1 : Real.log r ≤ 0.6931471808 * (r ^ 3 / 8) := by
      have : Real.log 2 * (r ^ 3 / 8) ≤ 0.6931471808 * (r ^ 3 / 8) :=
        mul_le_mul_of_nonneg_right hl2b.le (by positivity)
      linarith
    have h2 : (Real.log r) ^ 2 ≤ (0.6931471808 * (r ^ 3 / 8)) ^ 2 :=
      pow_le_pow_left₀ hlogr0 h1 2
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpos : (0 : ℝ) < 8 * Real.pi := by positivity
    rw [div_le_iff₀ hpos]
    have e : r ^ 12 = r ^ 6 * r ^ 6 := by ring
    have e3 : (r ^ 3) ^ 2 = r ^ 6 := by ring
    have h4 : r ^ 6 * (12 * Real.log r) ^ 2 ≤ r ^ 6 * (144 * (0.6931471808 * (r ^ 3 / 8)) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hr6pos.le
      nlinarith
    have h5 : r ^ 6 * (144 * (0.6931471808 * (r ^ 3 / 8)) ^ 2) = 144 * 0.6931471808 ^ 2 / 64 * (r ^ 6 * r ^ 6) := by
      rw [mul_pow, div_pow, e3]; ring
    have h6 : 144 * 0.6931471808 ^ 2 / 64 * (r ^ 6 * r ^ 6) ≤ 431 / 10000 * (r ^ 6 * r ^ 6) * (8 * 3.14) := by
      have : 0 ≤ r ^ 6 * r ^ 6 := by positivity
      nlinarith
    have h7 : 431 / 10000 * (r ^ 6 * r ^ 6) * (8 * 3.14) ≤ 431 / 10000 * (r ^ 6 * r ^ 6) * (8 * Real.pi) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    rw [e]
    linarith
  linarith


/-- Short Mertens sum over (y, y^2] with an explicit error, for y ≥ 4096. -/
theorem window_half (y : ℝ) (hy : 4096 ≤ y) :
    Real.log 2 - 13 / 100 * (1 + 5 / (2 * Real.log y)) ≤
      ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have hy0 : 0 < y := by linarith
  have hy1 : 1 < y := by linarith
  have hyx : y ≤ y ^ 2 := by nlinarith
  have hly : 0 < Real.log y := Real.log_pos hy1
  have hE : ContinuousOn (fun t : ℝ => 13 / 100 * t) (Set.Icc y (y ^ 2)) :=
    (continuous_const.mul continuous_id).continuousOn
  have hbound : ∀ t ∈ Set.Icc y (y ^ 2),
      |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤
        (fun t : ℝ => 13 / 100 * t) t :=
    fun t ht => theta_close t (by linarith [ht.1])
  have hbridge := Conjectures.Goldbach.MertensAbelBridge y (y ^ 2) (fun t : ℝ => 13 / 100 * t)
    (by linarith) hyx hE hbound
  have hlog2 : Real.log (y ^ 2) = 2 * Real.log y := by rw [Real.log_pow]; norm_num
  have hmain : Real.log (Real.log (y ^ 2)) - Real.log (Real.log y) = Real.log 2 := by
    rw [hlog2, Real.log_mul (by norm_num) hly.ne']; ring
  rw [hmain] at hbridge
  have hb1 : 13 / 100 * y ^ 2 / (y ^ 2 * Real.log (y ^ 2)) = 13 / 100 / (2 * Real.log y) := by
    rw [hlog2]; field_simp
  have hb2 : 13 / 100 * y / (y * Real.log y) = 13 / 100 / Real.log y := by
    field_simp
  -- the integral
  have hsub : Set.Icc y (y ^ 2) ⊆ ({0}ᶜ : Set ℝ) := by
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [ht.1]
  have hcl : ContinuousOn Real.log (Set.Icc y (y ^ 2)) := Real.continuousOn_log.mono hsub
  have hfc : ContinuousOn (fun t : ℝ => 13 / 100 * t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
      (Set.Icc y (y ^ 2)) := by
    apply ContinuousOn.div
    · exact ((continuousOn_const.mul continuousOn_id).mul (hcl.add continuousOn_const))
    · exact (continuousOn_id.pow 2).mul (hcl.pow 2)
    · intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      exact mul_ne_zero (pow_ne_zero 2 ht0.ne') (pow_ne_zero 2 hlt.ne')
  have hgc : ContinuousOn (fun t : ℝ => 13 / 100 * (1 / Real.log y + 1 / (Real.log y) ^ 2) * t⁻¹)
      (Set.Icc y (y ^ 2)) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ continuousOn_id
    intro t ht
    have : 0 < t := by linarith [ht.1]
    exact this.ne'
  have huIcc : Set.uIcc y (y ^ 2) = Set.Icc y (y ^ 2) := Set.uIcc_of_le hyx
  have hint : ∫ t in y..y ^ 2, 13 / 100 * t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) ≤
      13 / 100 * (1 + 1 / Real.log y) := by
    have h1 : ∫ t in y..y ^ 2, 13 / 100 * t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) ≤
        ∫ t in y..y ^ 2, 13 / 100 * (1 / Real.log y + 1 / (Real.log y) ^ 2) * t⁻¹ := by
      apply intervalIntegral.integral_mono_on hyx
      · exact ContinuousOn.intervalIntegrable (by rw [huIcc]; exact hfc)
      · exact ContinuousOn.intervalIntegrable (by rw [huIcc]; exact hgc)
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hlt : Real.log y ≤ Real.log t := Real.log_le_log hy0 ht.1
        have hlt0 : 0 < Real.log t := by linarith
        have e1 : 13 / 100 * t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) =
            13 / 100 * (1 / Real.log t + 1 / (Real.log t) ^ 2) * t⁻¹ := by
          field_simp
        rw [e1]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have h2 : 1 / Real.log t ≤ 1 / Real.log y := one_div_le_one_div_of_le hly hlt
        have h3 : 1 / (Real.log t) ^ 2 ≤ 1 / (Real.log y) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hly.le hlt 2)
        linarith
    have h2 : ∫ t in y..y ^ 2, 13 / 100 * (1 / Real.log y + 1 / (Real.log y) ^ 2) * t⁻¹ =
        13 / 100 * (1 + 1 / Real.log y) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hy0 (by positivity)]
      have : y ^ 2 / y = y := by field_simp
      rw [this]
      field_simp
    linarith
  have habs := (abs_le.mp hbridge).1
  have hsum : 13 / 100 / (2 * Real.log y) + 13 / 100 / Real.log y + 13 / 100 * (1 + 1 / Real.log y)
      = 13 / 100 * (1 + 5 / (2 * Real.log y)) := by
    field_simp; ring
  rw [hb1, hb2] at habs
  linarith

theorem exp_eight : Real.exp 8 ≤ 4096 := by
  have h1 : Real.exp 8 = (Real.exp 1) ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have h3 : (Real.exp 1) ^ 8 ≤ (2.7182818286 : ℝ) ^ 8 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le h2 8
  have h4 : (2.7182818286 : ℝ) ^ 8 ≤ 4096 := by norm_num
  rw [h1]; linarith

/-- The primes above y dividing a fixed integer n ≤ exp L contribute very little. -/
theorem dvd_part (y L : ℝ) (hL : 64 ≤ L) (hyL : L ^ 2 ≤ y) (n : ℕ) (hn : n ≠ 0)
    (hnx : (n : ℝ) ≤ Real.exp L) (Q : Finset ℕ) (hQ : ∀ ℓ ∈ Q, Nat.Prime ℓ ∧ y < (ℓ : ℝ)) :
    ∑ ℓ ∈ Q.filter (fun ℓ => ℓ ∣ n), (1 : ℝ) / (ℓ : ℝ) ≤ 1 / 512 := by
  classical
  set D := Q.filter (fun ℓ => ℓ ∣ n) with hD
  have hy : 4096 ≤ y := by nlinarith
  have hy0 : 0 < y := by linarith
  have hdvd : ∏ ℓ ∈ D, ℓ ∣ n := by
    apply Finset.prod_primes_dvd
    · intro a ha
      exact (hQ a (Finset.mem_filter.mp ha).1).1.prime
    · intro a ha
      exact (Finset.mem_filter.mp ha).2
  have hle : ∏ ℓ ∈ D, ℓ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have hleR : ((∏ ℓ ∈ D, ℓ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
  have hpow : y ^ D.card ≤ ((∏ ℓ ∈ D, ℓ : ℕ) : ℝ) := by
    rw [Nat.cast_prod, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => hy0.le)
      (fun i hi => (hQ i (Finset.mem_filter.mp hi).1).2.le)
  have h8 : (Real.exp 8) ^ D.card ≤ y ^ D.card :=
    pow_le_pow_left₀ (Real.exp_pos 8).le (exp_eight.trans hy) _
  have hexp : Real.exp ((D.card : ℝ) * 8) ≤ Real.exp L := by
    rw [Real.exp_nat_mul]
    exact h8.trans (hpow.trans (hleR.trans hnx))
  have hcard : (D.card : ℝ) * 8 ≤ L := Real.exp_le_exp.mp hexp
  have hterm : ∀ ℓ ∈ D, (1 : ℝ) / (ℓ : ℝ) ≤ 1 / y := by
    intro ℓ hℓ
    exact one_div_le_one_div_of_le hy0 (hQ ℓ (Finset.mem_filter.mp hℓ).1).2.le
  have hsum : ∑ ℓ ∈ D, (1 : ℝ) / (ℓ : ℝ) ≤ (D.card : ℝ) * (1 / y) := by
    have := Finset.sum_le_card_nsmul D (fun ℓ => (1 : ℝ) / (ℓ : ℝ)) (1 / y) hterm
    simpa [nsmul_eq_mul] using this
  have hfin : (D.card : ℝ) * (1 / y) ≤ 1 / 512 := by
    rw [mul_one_div, div_le_div_iff₀ hy0 (by norm_num)]
    nlinarith
  linarith


theorem lam_pos_mono (k : ℕ) (B θ₂ x : ℝ) (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) (hB : 2 ≤ B) (hx : 3 ≤ x)
    (hfam : fam k B θ₂ x lam Y g) :
    (∀ i : ℕ, 1 ≤ i → i ≤ k → 0 < lam i) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ k → lam i ≤ lam j) := by
  obtain ⟨h1, -, h3, -⟩ := hfam
  have hL : 1 < Real.log x :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hx)
  have hlam1 : 0 < lam 1 := by
    have : 0 < Real.log (Real.log x) := Real.log_pos hL
    nlinarith
  have hpos : ∀ i : ℕ, 1 ≤ i → i ≤ k → 0 < lam i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; exact hlam1
    | succ n hn ih =>
      intro hnk
      have := ih (by omega)
      have h7 := h3 n hn (by omega)
      linarith
  refine ⟨hpos, ?_⟩
  intro i j hi hij
  induction j, hij using Nat.le_induction with
  | base => intro _; exact le_refl _
  | succ n hn ih =>
    intro hnk
    have h2 := ih (by omega)
    have hp := hpos n (by omega) (by omega)
    have h7 := h3 n (by omega) (by omega)
    linarith

set_option maxHeartbeats 1000000 in
/-- Region MERTENS. -/
theorem V_ge_of_big (θ₂ B : ℝ) (hθ : 0 < θ₂) (hθ2 : θ₂ < 1 / 2) (hB : 2 ≤ B) (k : ℕ) (hk : 1 ≤ k)
    (x : ℝ) (hx : 3 ≤ x) (N : ℤ) (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x)
    (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) (hfam : fam k B θ₂ x lam Y g) (hL : 64 ≤ Real.log x) :
    (1 / 2 : ℝ) ^ k ≤ V k θ₂ x lam N := by
  classical
  have hpm := lam_pos_mono k B θ₂ x lam Y g hB hx hfam
  obtain ⟨h1, h2, -⟩ := hfam
  have hx0 : 0 < x := by linarith
  have hlogL : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  have key : ∀ i : Fin k, (1 / 2 : ℝ) ≤ ∑ ℓ ∈ P k θ₂ x lam N i, (1 : ℝ) / (ℓ : ℝ) := by
    intro i
    have hi1 : 1 ≤ (i : ℕ) + 1 := by omega
    have hik : (i : ℕ) + 1 ≤ k := i.isLt
    have hlam_lo : 2 * Real.log (Real.log x) ≤ lam ((i : ℕ) + 1) := by
      have := hpm.2 1 ((i : ℕ) + 1) (le_refl 1) hi1 hik
      nlinarith
    have hlam_hi : lam ((i : ℕ) + 1) ≤ (Real.log x) ^ θ₂ :=
      le_trans (hpm.2 _ k hi1 hik (le_refl k)) h2
    have hyL : (Real.log x) ^ 2 ≤ Real.exp (lam ((i : ℕ) + 1)) := by
      have : Real.exp (2 * Real.log (Real.log x)) = (Real.log x) ^ 2 := by
        rw [two_mul, Real.exp_add, Real.exp_log (by linarith)]; ring
      rw [← this]; exact Real.exp_le_exp.mpr hlam_lo
    have hy4096 : 4096 ≤ Real.exp (lam ((i : ℕ) + 1)) := by nlinarith
    have hlogy : Real.log (Real.exp (lam ((i : ℕ) + 1))) = lam ((i : ℕ) + 1) := Real.log_exp _
    have hlogy8 : 8 ≤ lam ((i : ℕ) + 1) := by
      have h64 : Real.log 64 ≤ Real.log (Real.log x) := Real.log_le_log (by norm_num) hL
      have e64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
        rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      linarith
    have hy2 : (Real.exp (lam ((i : ℕ) + 1))) ^ 2 = Real.exp (2 * lam ((i : ℕ) + 1)) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hwin := window_half (Real.exp (lam ((i : ℕ) + 1))) hy4096
    rw [hlogy] at hwin
    have hQprop : ∀ ℓ ∈ (Finset.Ioc ⌊Real.exp (lam ((i : ℕ) + 1))⌋₊
        ⌊(Real.exp (lam ((i : ℕ) + 1))) ^ 2⌋₊).filter Nat.Prime,
        Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) := by
      intro ℓ hℓ
      have h := Finset.mem_filter.mp hℓ
      exact ⟨h.2, Nat.lt_of_floor_lt (Finset.mem_Ioc.mp h.1).1⟩
    have hNabs : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
    have hNexp : (N.natAbs : ℝ) ≤ Real.exp (Real.log x) := by rw [Real.exp_log hx0]; exact hNx
    have hdv := dvd_part (Real.exp (lam ((i : ℕ) + 1))) (Real.log x) hL hyL N.natAbs hNabs hNexp _ hQprop
    have hsubset : ((Finset.Ioc ⌊Real.exp (lam ((i : ℕ) + 1))⌋₊
        ⌊(Real.exp (lam ((i : ℕ) + 1))) ^ 2⌋₊).filter Nat.Prime).filter (fun ℓ => ¬ ℓ ∣ N.natAbs)
        ⊆ P k θ₂ x lam N i := by
      intro ℓ hℓ
      have h := Finset.mem_filter.mp hℓ
      have hq := Finset.mem_filter.mp h.1
      have hioc := Finset.mem_Ioc.mp hq.1
      have hylt : Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) := Nat.lt_of_floor_lt hioc.1
      have hle : (ℓ : ℝ) ≤ (Real.exp (lam ((i : ℕ) + 1))) ^ 2 :=
        le_trans (Nat.cast_le.mpr hioc.2) (Nat.floor_le (by positivity))
      unfold P
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hq.2.one_lt.le, ?_⟩, hq.2, hylt, by rw [← hy2]; exact hle, h.2⟩
      apply Nat.le_floor
      calc (ℓ : ℝ) ≤ (Real.exp (lam ((i : ℕ) + 1))) ^ 2 := hle
        _ = Real.exp (2 * lam ((i : ℕ) + 1)) := hy2
        _ ≤ Real.exp (2 * (Real.log x) ^ θ₂) := Real.exp_le_exp.mpr (by linarith)
    have hsplit := Finset.sum_filter_add_sum_filter_not ((Finset.Ioc ⌊Real.exp (lam ((i : ℕ) + 1))⌋₊
        ⌊(Real.exp (lam ((i : ℕ) + 1))) ^ 2⌋₊).filter Nat.Prime) (fun ℓ => ℓ ∣ N.natAbs)
        (fun ℓ => (1 : ℝ) / (ℓ : ℝ))
    have hmono : ∑ ℓ ∈ ((Finset.Ioc ⌊Real.exp (lam ((i : ℕ) + 1))⌋₊
        ⌊(Real.exp (lam ((i : ℕ) + 1))) ^ 2⌋₊).filter Nat.Prime).filter (fun ℓ => ¬ ℓ ∣ N.natAbs),
        (1 : ℝ) / (ℓ : ℝ) ≤ ∑ ℓ ∈ P k θ₂ x lam N i, (1 : ℝ) / (ℓ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
    have hnum : (1 / 2 : ℝ) + 1 / 512 ≤
        Real.log 2 - 13 / 100 * (1 + 5 / (2 * lam ((i : ℕ) + 1))) := by
      have h5 : 5 / (2 * lam ((i : ℕ) + 1)) ≤ 5 / 16 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      have := Real.log_two_gt_d9
      nlinarith
    linarith
  unfold V
  calc (1 / 2 : ℝ) ^ k = ∏ _i : Fin k, (1 / 2 : ℝ) := by simp
    _ ≤ ∏ i : Fin k, ∑ ℓ ∈ P k θ₂ x lam N i, (1 : ℝ) / (ℓ : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => key i)


theorem pow_fact_bound : ∀ n : ℕ, (9 / 2 : ℝ) ^ n ≤ 20 * (n.factorial : ℝ) := by
  have big : ∀ n : ℕ, 4 ≤ n → (9 / 2 : ℝ) ^ n ≤ 20 * (n.factorial : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [Nat.factorial]
    | succ m hm ih =>
      have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hfac : (0 : ℝ) ≤ 20 * (m.factorial : ℝ) := by positivity
      calc (9 / 2 : ℝ) ^ (m + 1) = (9 / 2 : ℝ) ^ m * (9 / 2) := pow_succ _ _
        _ ≤ (20 * (m.factorial : ℝ)) * (9 / 2) := mul_le_mul_of_nonneg_right ih (by norm_num)
        _ ≤ (20 * (m.factorial : ℝ)) * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hfac
        _ = 20 * (((m + 1).factorial : ℕ) : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
  intro n
  by_cases hn : 4 ≤ n
  · exact big n hn
  · have hlt : n < 4 := not_le.mp hn
    interval_cases n <;> norm_num [Nat.factorial]

theorem exp_16_5 : Real.exp (16 / 5) < 25 := by
  by_contra h
  have h25 : (25 : ℝ) ≤ Real.exp (16 / 5) := not_lt.mp h
  have h1 : (25 : ℝ) ^ 5 ≤ (Real.exp (16 / 5)) ^ 5 := pow_le_pow_left₀ (by norm_num) h25 5
  have h2 : (Real.exp (16 / 5)) ^ 5 = (Real.exp 1) ^ 16 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h3 : (Real.exp 1) ^ 16 ≤ (2.7182818286 : ℝ) ^ 16 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 16
  have h4 : (2.7182818286 : ℝ) ^ 16 < 25 ^ 5 := by norm_num
  rw [h2] at h1
  linarith

theorem exp_8_5 : Real.exp (8 / 5) < 5 := by
  by_contra h
  have h5 : (5 : ℝ) ≤ Real.exp (8 / 5) := not_lt.mp h
  have h1 : (5 : ℝ) ^ 5 ≤ (Real.exp (8 / 5)) ^ 5 := pow_le_pow_left₀ (by norm_num) h5 5
  have h2 : (Real.exp (8 / 5)) ^ 5 = (Real.exp 1) ^ 8 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h3 : (Real.exp 1) ^ 8 ≤ (2.7182818286 : ℝ) ^ 8 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 8
  have h4 : (2.7182818286 : ℝ) ^ 8 < 5 ^ 5 := by norm_num
  rw [h2] at h1
  linarith

theorem exp_three : Real.exp 3 ≤ 21 := by
  have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : (Real.exp 1) ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
  have h4 : (2.7182818286 : ℝ) ^ 3 ≤ 21 := by norm_num
  rw [h1]; linarith

/-- The trivial bound for the measure sum. -/
theorem triv_bound (q : ℕ) [NeZero q] (F : DirichletCharacter ℂ q → ℝ → ℂ) (Bmax ρ T₀ T : ℝ)
    (hT : 0 ≤ T) (hB : ∀ ψ τ, ‖F ψ τ‖ ≤ Bmax) :
    ∑ ψ : DirichletCharacter ℂ q, MeasureTheory.volume.real
        (Set.Icc T₀ (T₀ + T) ∩ {τ : ℝ | ρ < ‖F ψ τ‖}) ≤
      if ρ < Bmax then (Nat.totient q : ℝ) * T else 0 := by
  by_cases hρ : ρ < Bmax
  · rw [if_pos hρ]
    have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    have h1 : ∀ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), MeasureTheory.volume.real
        (Set.Icc T₀ (T₀ + T) ∩ {τ : ℝ | ρ < ‖F ψ τ‖}) ≤ T := by
      intro ψ _
      have hfin : MeasureTheory.volume (Set.Icc T₀ (T₀ + T)) ≠ ⊤ := measure_Icc_lt_top.ne
      have := MeasureTheory.measureReal_mono (μ := MeasureTheory.volume)
        (Set.inter_subset_left : Set.Icc T₀ (T₀ + T) ∩ {τ : ℝ | ρ < ‖F ψ τ‖} ⊆ Set.Icc T₀ (T₀ + T)) hfin
      rw [Real.volume_real_Icc_of_le (by linarith)] at this
      linarith
    have h2 := Finset.sum_le_card_nsmul _ _ T h1
    rw [hcard, nsmul_eq_mul] at h2
    exact h2
  · rw [if_neg hρ]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro ψ _
    have hempty : Set.Icc T₀ (T₀ + T) ∩ {τ : ℝ | ρ < ‖F ψ τ‖} = ∅ := by
      ext τ
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and,
        not_lt]
      intro _
      exact (hB ψ τ).trans (not_lt.mp hρ)
    rw [hempty]
    simp

theorem V_nonneg (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) : 0 ≤ V k θ₂ x lam N := by
  unfold V
  apply Finset.prod_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro ℓ _
  positivity

theorem Bg_norm_le (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (Y : ℝ) (g : ℕ → ℂ)
    (hg4 : ∀ b : ℕ, ‖g b‖ ≤ 4) (hgsupp : ∀ b : ℕ, ¬ (Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y) → g b = 0)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    ‖Bg k θ₂ x lam N g q χ τ‖ ≤
      4 * (∑ b ∈ (Aset k θ₂ x lam N).filter (fun b : ℕ => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y),
        (1 : ℝ) / (b : ℝ)) / V k θ₂ x lam N := by
  classical
  have hV := V_nonneg k θ₂ x lam N
  unfold Bg
  rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hV]
  have hterm : ∀ b ∈ Aset k θ₂ x lam N,
      ‖g b * χ (b : ZMod q) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ)‖ ≤
        if (Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y) then 4 * ((1 : ℝ) / (b : ℝ)) else 0 := by
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    by_cases hr : (Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y)
    · rw [if_pos hr, norm_div, norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega),
        Complex.norm_natCast]
      have hre : (Complex.I * (τ : ℂ)).re = 0 := by simp
      rw [hre, Real.rpow_zero, mul_one]
      have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
      rw [mul_one_div]
      apply div_le_div_of_nonneg_right _ hb0.le
      calc ‖g b‖ * ‖χ (b : ZMod q)‖ ≤ 4 * 1 :=
            mul_le_mul (hg4 b) (χ.norm_le_one _) (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    · rw [if_neg hr, hgsupp b hr]
      simp
  have hsum : ‖∑ b ∈ Aset k θ₂ x lam N,
      g b * χ (b : ZMod q) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ)‖ ≤
      4 * ∑ b ∈ (Aset k θ₂ x lam N).filter (fun b : ℕ => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y),
        (1 : ℝ) / (b : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
  calc 1 / V k θ₂ x lam N * ‖∑ b ∈ Aset k θ₂ x lam N,
        g b * χ (b : ZMod q) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ)‖
      ≤ 1 / V k θ₂ x lam N * (4 * ∑ b ∈ (Aset k θ₂ x lam N).filter
          (fun b : ℕ => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y), (1 : ℝ) / (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * (∑ b ∈ (Aset k θ₂ x lam N).filter (fun b : ℕ => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y),
        (1 : ℝ) / (b : ℝ)) / V k θ₂ x lam N := by ring


theorem rpow_theta_le (L θ₂ : ℝ) (hL1 : 1 < L) (hL : L ≤ 5 / 2) (hθ2 : θ₂ < 1 / 2) :
    L ^ θ₂ ≤ 8 / 5 := by
  have h1 : L ^ θ₂ ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1.le hθ2.le
  have h2 : L ^ (1 / 2 : ℝ) = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
  have h3 : Real.sqrt L ≤ 8 / 5 := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith
  linarith

theorem V_zero_small (θ₂ B : ℝ) (hθ2 : θ₂ < 1 / 2) (hB : 2 ≤ B) (k : ℕ) (hk2 : 2 ≤ k)
    (x : ℝ) (hx : 3 ≤ x) (N : ℤ) (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) (hfam : fam k B θ₂ x lam Y g)
    (hL : Real.log x ≤ 5 / 2) : V k θ₂ x lam N = 0 := by
  have hpm := lam_pos_mono k B θ₂ x lam Y g hB hx hfam
  obtain ⟨-, h2, h3, -⟩ := hfam
  have hL1 : 1 < Real.log x :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hx)
  have h7 := h3 1 (le_refl 1) (by omega)
  have h2k := hpm.2 2 k (by norm_num) hk2 (le_refl k)
  have hth := rpow_theta_le (Real.log x) θ₂ hL1 hL hθ2
  have hlam1 : 2 * lam 1 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hexp : Real.exp (2 * lam 1) < 2 := by
    have := Real.exp_lt_exp.mpr hlam1
    rwa [Real.exp_log (by norm_num)] at this
  unfold V
  apply Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
  apply Finset.sum_eq_zero
  intro ℓ hℓ
  exfalso
  have h := (Finset.mem_filter.mp hℓ).2
  have hle : (ℓ : ℝ) ≤ Real.exp (2 * lam 1) := h.2.2.1
  have hp2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h.1.two_le
  linarith

theorem primes_10_24 : ∀ b : ℕ, 10 ≤ b → b ≤ 24 → Nat.Prime b →
    b ∈ ({11, 13, 17, 19, 23} : Finset ℕ) := by
  intro b h1 h2 hp
  interval_cases b <;> first | decide | (exfalso; revert hp; decide)

set_option maxHeartbeats 2000000 in
theorem claimC (θ₂ B : ℝ) (hθ2 : θ₂ < 1 / 2) (hB : 2 ≤ B) (x : ℝ) (hx : 3 ≤ x) (N : ℤ) (hN : N ≠ 0)
    (hNx : (N.natAbs : ℝ) ≤ x) (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) (hfam : fam 1 B θ₂ x lam Y g)
    (hL : Real.log x ≤ 5 / 2) :
    Y * (∑ b ∈ (Aset 1 θ₂ x lam N).filter (fun b : ℕ => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y),
      (1 : ℝ) / (b : ℝ)) ^ 2 ≤ 9 * (V 1 θ₂ x lam N) ^ 2 := by
  classical
  obtain ⟨-, h2, -, hY1, -, -, -⟩ := hfam
  have hL1 : 1 < Real.log x :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hx)
  have hx0 : 0 < x := by linarith
  have hlam : lam 1 ≤ 8 / 5 := le_trans h2 (rpow_theta_le (Real.log x) θ₂ hL1 hL hθ2)
  have hV : V 1 θ₂ x lam N = ∑ ℓ ∈ P 1 θ₂ x lam N 0, (1 : ℝ) / (ℓ : ℝ) := by
    unfold V; exact Fin.prod_univ_one _
  have hdisj : ∀ i j : Fin 1, i ≠ j → Disjoint (P 1 θ₂ x lam N i) (P 1 θ₂ x lam N j) :=
    fun i j hij => absurd (Subsingleton.elim i j) hij
  have hAP : ∀ b ∈ Aset 1 θ₂ x lam N, b ∈ P 1 θ₂ x lam N 0 := by
    intro b hb
    have hadm : Adm (P 1 θ₂ x lam N) b := (Finset.mem_filter.mp hb).2
    have h1 := prod_sel hdisj hadm
    rw [Fin.prod_univ_one] at h1
    have h3 := (sel_mem hadm 0).1
    rw [h1] at h3
    exact h3
  set S := (Aset 1 θ₂ x lam N).filter (fun b : ℕ => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y) with hS
  have hSP : S ⊆ P 1 θ₂ x lam N 0 := fun b hb => hAP b (Finset.mem_filter.mp hb).1
  set VS : ℝ := ∑ b ∈ S, (1 : ℝ) / (b : ℝ) with hVS
  have hVSnn : 0 ≤ VS := Finset.sum_nonneg (fun _ _ => by positivity)
  have hVSV : VS ≤ V 1 θ₂ x lam N := by
    rw [hV]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSP (fun _ _ _ => by positivity)
  have hsq : VS ^ 2 ≤ (V 1 θ₂ x lam N) ^ 2 := pow_le_pow_left₀ hVSnn hVSV 2
  by_cases hY9 : Y ≤ 9
  · nlinarith [sq_nonneg VS]
  have hY9' : 9 < Y := not_le.mp hY9
  have hPprop : ∀ ℓ ∈ P 1 θ₂ x lam N 0, ℓ ≤ Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂)) ∧
      Nat.Prime ℓ ∧ Real.exp (lam 1) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam 1) ∧
      ¬ (ℓ ∣ N.natAbs) := by
    intro ℓ hℓ
    have h := Finset.mem_filter.mp hℓ
    exact ⟨(Finset.mem_Icc.mp h.1).2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hexp2 : Real.exp (2 * lam 1) < 25 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_16_5
  have hexp1 : Real.exp (lam 1) < 5 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr hlam) exp_8_5
  have hS5 : S ⊆ ({11, 13, 17, 19, 23} : Finset ℕ) := by
    intro b hb
    have hbP := hPprop b (hSP hb)
    have hbY : Y ≤ (b : ℝ) := (Finset.mem_filter.mp hb).2.1
    have h10 : 10 ≤ b := by
      have : (9 : ℝ) < (b : ℝ) := by linarith
      have : 9 < b := by exact_mod_cast this
      omega
    have h24 : b ≤ 24 := by
      have : (b : ℝ) < 25 := lt_of_le_of_lt hbP.2.2.2.1 hexp2
      have : b < 25 := by exact_mod_cast this
      omega
    exact primes_10_24 b h10 h24 hbP.2.1
  have hcard : S.card ≤ 5 := (Finset.card_le_card hS5).trans (by decide)
  have hY0 : 0 < Y := by linarith
  have hVS5 : Y * VS ≤ 5 := by
    have hterm : ∀ b ∈ S, (1 : ℝ) / (b : ℝ) ≤ 1 / Y := by
      intro b hb
      exact one_div_le_one_div_of_le hY0 (Finset.mem_filter.mp hb).2.1
    have h1 := Finset.sum_le_card_nsmul S (fun b => (1 : ℝ) / (b : ℝ)) (1 / Y) hterm
    rw [nsmul_eq_mul] at h1
    have h2 : (S.card : ℝ) ≤ 5 := by exact_mod_cast hcard
    have h3 : Y * VS ≤ Y * ((S.card : ℝ) * (1 / Y)) := mul_le_mul_of_nonneg_left h1 hY0.le
    have h4 : Y * ((S.card : ℝ) * (1 / Y)) = (S.card : ℝ) := by field_simp
    linarith
  by_cases hSe : S = ∅
  · have : VS = 0 := by rw [hVS, hSe]; simp
    rw [this]
    have : 0 ≤ (V 1 θ₂ x lam N) ^ 2 := sq_nonneg _
    nlinarith
  obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
  have hb₀P := hPprop b₀ (hSP hb₀)
  have hb₀11 : 11 ≤ b₀ := by
    have := hS5 hb₀
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega
  have hb₀R : (11 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb₀11
  have hmem : ∀ p : ℕ, Nat.Prime p → 5 ≤ p → p ≤ 7 → ¬ (p ∣ N.natAbs) → p ∈ P 1 θ₂ x lam N 0 := by
    intro p hp h5 h7 hnd
    unfold P
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h5
    have hp7 : (p : ℝ) ≤ 7 := by exact_mod_cast h7
    refine ⟨⟨by omega, le_trans (by omega) hb₀P.1⟩, hp, ?_, ?_, hnd⟩
    · show Real.exp (lam 1) < (p : ℝ)
      linarith
    · show (p : ℝ) ≤ Real.exp (2 * lam 1)
      linarith [hb₀P.2.2.2.1]
  have hnot : ¬ (5 ∣ N.natAbs ∧ 7 ∣ N.natAbs) := by
    rintro ⟨h5, h7⟩
    have h35 : 5 * 7 ∣ N.natAbs := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h5 h7
    have hpos : 0 < N.natAbs := Int.natAbs_pos.mpr hN
    have hle : 35 ≤ N.natAbs := Nat.le_of_dvd hpos h35
    have hleR : (35 : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast hle
    have hxe : x ≤ Real.exp 3 := by
      rw [← Real.exp_log hx0]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith [exp_three]
  have hex : ∃ ℓ₀ : ℕ, ℓ₀ ∈ P 1 θ₂ x lam N 0 ∧ ℓ₀ ≤ 7 ∧ 0 < ℓ₀ := by
    by_cases h5 : 5 ∣ N.natAbs
    · have h7 : ¬ (7 ∣ N.natAbs) := fun h7 => hnot ⟨h5, h7⟩
      exact ⟨7, hmem 7 (by norm_num) (by norm_num) (le_refl 7) h7, le_refl 7, by norm_num⟩
    · exact ⟨5, hmem 5 (by norm_num) (le_refl 5) (by norm_num) h5, by norm_num, by norm_num⟩
  obtain ⟨ℓ₀, hℓ₀P, hℓ₀7, hℓ₀0⟩ := hex
  have hℓ₀S : ℓ₀ ∉ S := by
    intro h
    have hYl : Y ≤ (ℓ₀ : ℝ) := (Finset.mem_filter.mp h).2.1
    have : (ℓ₀ : ℝ) ≤ 7 := by exact_mod_cast hℓ₀7
    linarith
  have hVlow : VS + 1 / 7 ≤ V 1 θ₂ x lam N := by
    rw [hV]
    have hsub : insert ℓ₀ S ⊆ P 1 θ₂ x lam N 0 := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hℓ₀P
      · exact hSP hb
    have h1 : ∑ b ∈ insert ℓ₀ S, (1 : ℝ) / (b : ℝ) ≤ ∑ ℓ ∈ P 1 θ₂ x lam N 0, (1 : ℝ) / (ℓ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    rw [Finset.sum_insert hℓ₀S] at h1
    have h2 : (1 : ℝ) / 7 ≤ 1 / (ℓ₀ : ℝ) := by
      apply one_div_le_one_div_of_le (by exact_mod_cast hℓ₀0)
      exact_mod_cast hℓ₀7
    linarith
  have e1 : 5 * VS ≤ 9 * (VS + 1 / 7) ^ 2 := by nlinarith [sq_nonneg (VS - 17 / 126)]
  have e2 : (VS + 1 / 7) ^ 2 ≤ (V 1 θ₂ x lam N) ^ 2 := pow_le_pow_left₀ (by positivity) hVlow 2
  have e3 : Y * VS ^ 2 ≤ 5 * VS := by
    have := mul_le_mul_of_nonneg_right hVS5 hVSnn
    nlinarith
  linarith

set_option maxHeartbeats 2000000 in
/-- Region SMALL. -/
theorem core1_small (θ₂ B : ℝ) (hθ : 0 < θ₂) (hθ2 : θ₂ < 1 / 2) (hB : 2 ≤ B) (k : ℕ) (hk : 1 ≤ k)
    (x : ℝ) (hx : 3 ≤ x) (N : ℤ) (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x)
    (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) (hfam : fam k B θ₂ x lam Y g)
    (q : ℕ) [NeZero q] (hq : 1 ≤ q) (ω₀ : DirichletCharacter ℂ q)
    (n₁ : ℕ) (hn1 : (4 * Y) ^ n₁ ≤ (q : ℝ) * x ^ 2) (hn2 : (q : ℝ) * x ^ 2 < (4 * Y) ^ (n₁ + 1))
    (ρ₁ : ℝ) (hρ : 0 < ρ₁) (T₀ T : ℝ) (hT : 0 ≤ T) (hT2 : T ≤ 4 * x ^ 2)
    (hL : Real.log x ≤ 5 / 2) :
    (∑ ψ : DirichletCharacter ℂ q, meas k θ₂ x lam N g q (ψ * ω₀) ρ₁ T₀ T) ≤
      320 * Y * (2 ^ ((k : ℝ) + 6) * ρ₁ ^ (-2 : ℝ)) ^ n₁ * ((Nat.factorial n₁ : ℝ) ^ k) := by
  classical
  have hfam' := hfam
  obtain ⟨-, -, -, hY1, -, hg4, hgsupp⟩ := hfam
  have hL1 : 1 < Real.log x :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hx)
  have hLB : 1 ≤ (Real.log x) ^ B := Real.one_le_rpow hL1.le (by linarith)
  have hY0 : 0 < Y := by linarith
  have hRHS : 0 ≤ 320 * Y * (2 ^ ((k : ℝ) + 6) * ρ₁ ^ (-2 : ℝ)) ^ n₁ * ((Nat.factorial n₁ : ℝ) ^ k) := by
    have h0 : 0 ≤ (2 : ℝ) ^ ((k : ℝ) + 6) * ρ₁ ^ (-2 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hρ.le _)
    positivity
  have htriv := triv_bound q (fun ψ τ => Bg k θ₂ x lam N g q (ψ * ω₀) τ)
    (4 * (∑ b ∈ (Aset k θ₂ x lam N).filter (fun b : ℕ => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y),
      (1 : ℝ) / (b : ℝ)) / V k θ₂ x lam N) ρ₁ T₀ T hT
    (fun ψ τ => Bg_norm_le k θ₂ x lam N Y g hg4 hgsupp q (ψ * ω₀) τ)
  have hmeas : (∑ ψ : DirichletCharacter ℂ q, meas k θ₂ x lam N g q (ψ * ω₀) ρ₁ T₀ T) =
      ∑ ψ : DirichletCharacter ℂ q, MeasureTheory.volume.real
        (Set.Icc T₀ (T₀ + T) ∩ {τ : ℝ | ρ₁ < ‖(fun ψ τ => Bg k θ₂ x lam N g q (ψ * ω₀) τ) ψ τ‖}) := rfl
  rw [hmeas]
  by_cases hlt : ρ₁ < 4 * (∑ b ∈ (Aset k θ₂ x lam N).filter
      (fun b : ℕ => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y), (1 : ℝ) / (b : ℝ)) / V k θ₂ x lam N
  swap
  · rw [if_neg hlt] at htriv
    exact le_trans htriv hRHS
  rw [if_pos hlt] at htriv
  have hVnn := V_nonneg k θ₂ x lam N
  have hVpos : 0 < V k θ₂ x lam N := by
    by_contra h
    have h0 : V k θ₂ x lam N = 0 := le_antisymm (not_lt.mp h) hVnn
    rw [h0, div_zero] at hlt
    linarith
  have hk1 : k = 1 := by
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    have := V_zero_small θ₂ B hθ2 hB k hk2 x hx N lam Y g hfam' hL
    linarith
  subst hk1
  have hC := claimC θ₂ B hθ2 hB x hx N hN hNx lam Y g hfam' hL
  have hVSnn : 0 ≤ ∑ b ∈ (Aset 1 θ₂ x lam N).filter
      (fun b : ℕ => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y), (1 : ℝ) / (b : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hφ : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have h1 : (Nat.totient q : ℝ) * T ≤ 16 * Y * (4 * Y) ^ n₁ := by
    have h2 : (Nat.totient q : ℝ) * T ≤ (q : ℝ) * (4 * x ^ 2) := mul_le_mul hφ hT2 hT hq0.le
    have h5 : (4 * Y) ^ (n₁ + 1) = 4 * Y * (4 * Y) ^ n₁ := by rw [pow_succ]; ring
    nlinarith
  have hρ2 : 0 < ρ₁ ^ 2 := by positivity
  have ha : Y * ρ₁ ^ 2 / 32 ≤ 9 / 2 := by
    have h2 : ρ₁ * V 1 θ₂ x lam N ≤ 4 * ∑ b ∈ (Aset 1 θ₂ x lam N).filter
        (fun b : ℕ => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y), (1 : ℝ) / (b : ℝ) := by
      rw [lt_div_iff₀ hVpos] at hlt; linarith
    have h3 : (ρ₁ * V 1 θ₂ x lam N) ^ 2 ≤ (4 * ∑ b ∈ (Aset 1 θ₂ x lam N).filter
        (fun b : ℕ => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y), (1 : ℝ) / (b : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have h4 : Y * ρ₁ ^ 2 * (V 1 θ₂ x lam N) ^ 2 ≤ 144 * (V 1 θ₂ x lam N) ^ 2 := by
      have h6 : Y * (ρ₁ * V 1 θ₂ x lam N) ^ 2 ≤ Y * (4 * ∑ b ∈ (Aset 1 θ₂ x lam N).filter
          (fun b : ℕ => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y), (1 : ℝ) / (b : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left h3 hY0.le
      nlinarith
    have h5 : Y * ρ₁ ^ 2 ≤ 144 := le_of_mul_le_mul_right h4 (by positivity)
    linarith
  have ha0 : 0 ≤ Y * ρ₁ ^ 2 / 32 := by positivity
  have hpow : (Y * ρ₁ ^ 2 / 32) ^ n₁ ≤ 20 * (n₁.factorial : ℝ) :=
    (pow_le_pow_left₀ ha0 ha n₁).trans (pow_fact_bound n₁)
  have hrpow : ρ₁ ^ (-2 : ℝ) = (ρ₁ ^ 2)⁻¹ := by
    rw [Real.rpow_neg hρ.le, Real.rpow_two]
  have h2k : (2 : ℝ) ^ (((1 : ℕ) : ℝ) + 6) = 128 := by
    rw [show (((1 : ℕ) : ℝ) + 6) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hsplit : (4 * Y) ^ n₁ = (Y * ρ₁ ^ 2 / 32) ^ n₁ * (128 * (ρ₁ ^ 2)⁻¹) ^ n₁ := by
    rw [← mul_pow]
    congr 1
    field_simp
    ring
  have hbase : 0 ≤ (128 * (ρ₁ ^ 2)⁻¹) ^ n₁ := by positivity
  calc ∑ ψ : DirichletCharacter ℂ q, MeasureTheory.volume.real
        (Set.Icc T₀ (T₀ + T) ∩ {τ : ℝ | ρ₁ < ‖(fun ψ τ => Bg 1 θ₂ x lam N g q (ψ * ω₀) τ) ψ τ‖})
      ≤ (Nat.totient q : ℝ) * T := htriv
    _ ≤ 16 * Y * (4 * Y) ^ n₁ := h1
    _ = 16 * Y * ((Y * ρ₁ ^ 2 / 32) ^ n₁ * (128 * (ρ₁ ^ 2)⁻¹) ^ n₁) := by rw [hsplit]
    _ ≤ 16 * Y * ((20 * (n₁.factorial : ℝ)) * (128 * (ρ₁ ^ 2)⁻¹) ^ n₁) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hpow hbase
    _ = 320 * Y * (2 ^ (((1 : ℕ) : ℝ) + 6) * ρ₁ ^ (-2 : ℝ)) ^ n₁ * ((Nat.factorial n₁ : ℝ) ^ 1) := by
        rw [h2k, hrpow]; ring

theorem log_three_halves : (3 / 8 + 1 / 100 : ℝ) < Real.log (3 / 2) := by
  have h1 : Real.log ((3 / 2 : ℝ) ^ 7) = 7 * Real.log (3 / 2) := by
    rw [Real.log_pow]; norm_num
  have h2 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log (16 : ℝ) ≤ Real.log ((3 / 2 : ℝ) ^ 7) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h4 := Real.log_two_gt_d9
  linarith

/-- 4 log s > s on [3/2, 8] (concavity of the logarithm). -/
theorem four_log_gt (s : ℝ) (h1 : 3 / 2 ≤ s) (h2 : s ≤ 8) : s < 4 * Real.log s := by
  have hc := strictConcaveOn_log_Ioi.concaveOn
  set μ : ℝ := (s - 3 / 2) / (13 / 2) with hμ
  have hμ0 : 0 ≤ μ := by rw [hμ]; apply div_nonneg <;> linarith
  have hμ1 : μ ≤ 1 := by rw [hμ, div_le_one (by norm_num)]; linarith
  have hs : (1 - μ) * (3 / 2) + μ * 8 = s := by rw [hμ]; ring
  have h := hc.2 (show (3 / 2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (8 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (by linarith : 0 ≤ 1 - μ) hμ0 (by ring : (1 - μ) + μ = 1)
  simp only [smul_eq_mul] at h
  rw [hs] at h
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_gt_d9
  have hl32 := log_three_halves
  rw [h8] at h
  have e1 : (1 - μ) * (3 / 8 + 1 / 100) ≤ (1 - μ) * Real.log (3 / 2) :=
    mul_le_mul_of_nonneg_left hl32.le (by linarith)
  have e2 : μ * (3 * 0.6931471803) ≤ μ * (3 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hμ0
  linarith

/-- Region MID: fam is contradictory for 5/2 < log x < 64. -/
theorem mid_impossible (θ₂ B : ℝ) (hθ : 0 < θ₂) (hθ2 : θ₂ < 1 / 2) (hB : 2 ≤ B) (k : ℕ) (hk : 1 ≤ k)
    (x : ℝ) (hx : 3 ≤ x) (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) (hfam : fam k B θ₂ x lam Y g) :
    Real.log x ≤ 5 / 2 ∨ 64 ≤ Real.log x := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  have hL52 : 5 / 2 < Real.log x := not_le.mp hc1
  have hL64 : Real.log x < 64 := not_le.mp hc2
  set L : ℝ := Real.log x with hL
  have hL1 : 1 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  obtain ⟨h1, h2, h3, -⟩ := hfam
  have hlam1 : 2 * Real.log L ≤ lam 1 := by nlinarith
  have hmono : ∀ i : ℕ, 1 ≤ i → i ≤ k → lam 1 ≤ lam i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; exact le_refl _
    | succ n hn ih =>
      intro hnk
      have ih' := ih (by omega)
      have h7 := h3 n hn (by omega)
      have hpos : 0 < lam 1 := by linarith
      linarith
  have hlamk : lam 1 ≤ lam k := hmono k hk (le_refl _)
  have hsq : L ^ θ₂ ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le hθ2.le
  have hmain : 2 * Real.log L ≤ Real.sqrt L := by linarith
  set s : ℝ := Real.sqrt L with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hss : s ^ 2 = L := Real.sq_sqrt (by linarith)
  have hs1 : 3 / 2 ≤ s := by
    by_contra h
    have : s < 3 / 2 := not_le.mp h
    nlinarith
  have hs2 : s ≤ 8 := by
    by_contra h
    have : 8 < s := not_le.mp h
    nlinarith
  have hlog : Real.log L = 2 * Real.log s := by
    rw [← hss, Real.log_pow]; norm_num
  have := four_log_gt s hs1 hs2
  linarith

theorem exp_six : (320 : ℝ) ≤ Real.exp 6 := by
  have h1 : Real.exp 6 = (Real.exp 1) ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h3 : (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h2 6
  rw [h1]
  have h4 : (320 : ℝ) ≤ (2.7 : ℝ) ^ 6 := by norm_num
  linarith

theorem small_terms (B θ₂ L : ℝ) (hB : 2 ≤ B) (hθ : 0 < θ₂) (hθ2 : θ₂ < 1 / 2) (hL : (3 * B + 3) ^ 2 ≤ L) :
    B * (6 + 3 * L ^ θ₂) ≤ L := by
  have hL1 : 1 ≤ L := by nlinarith
  set s : ℝ := Real.sqrt L with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = L := Real.sq_sqrt (by linarith)
  have hsB : 3 * B + 3 ≤ s := by
    by_contra h
    have h' : s < 3 * B + 3 := not_le.mp h
    have : s ^ 2 < (3 * B + 3) ^ 2 := by nlinarith
    linarith
  have hpow : L ^ θ₂ ≤ s := by
    rw [hs, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hθ2.le
  have h1 : B * (6 + 3 * L ^ θ₂) ≤ B * (6 + 3 * s) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : B * (6 + 3 * s) ≤ s ^ 2 := by nlinarith
  linarith

theorem two_rpow_le (k : ℕ) (L : ℝ) (hL0 : 0 < L) (h : 2 * ((k : ℝ) + 6) ≤ Real.log L) :
    (2 : ℝ) ^ ((k : ℝ) + 6) ≤ Real.exp (Real.log L / 2) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hk : (0 : ℝ) ≤ (k : ℝ) + 6 := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Region ASYM: pure real analysis. -/
theorem asym (a : ℕ) (ha : 3 ≤ a) (θ₂ B : ℝ) (hθ : 0 < θ₂) (hθ2 : θ₂ < 1 / 2) (hB : 2 ≤ B) (k : ℕ) (hk : 1 ≤ k)
    (D₁ : ℝ) (hD : 0 < D₁) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ Y : ℝ, (1 / 4) * (Real.log x) ^ B ≤ Y →
      Y ≤ Real.exp (3 * (Real.log x) ^ θ₂) → ∀ Q : ℝ, Q ≤ x ^ a → ∀ n₁ : ℕ, (4 * Y) ^ n₁ ≤ Q →
        320 * Y * (2 ^ ((k : ℝ) + 6) * ((Real.log x) ^ (-D₁)) ^ (-2 : ℝ)) ^ n₁ * ((Nat.factorial n₁ : ℝ) ^ k) ≤
          x ^ (((a : ℝ) * (2 * D₁ + (k : ℝ) + 1) + 1) / B) := by
  set L₀ : ℝ := max ((3 * B + 3) ^ 2) (Real.exp (2 * ((k : ℝ) + 6) + (a : ℝ))) with hL₀
  have hL₀81 : (81 : ℝ) ≤ L₀ := le_trans (by nlinarith) (le_max_left _ _)
  refine ⟨Real.exp L₀, by linarith [Real.add_one_le_exp L₀], ?_⟩
  intro x hx Y hY1 hY2 Q hQ n₁ hn
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hLL₀ : L₀ ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  generalize hLdef : Real.log x = L at *
  have hL81 : (3 * B + 3) ^ 2 ≤ L := le_trans (le_max_left _ _) hLL₀
  have hLexp : Real.exp (2 * ((k : ℝ) + 6) + (a : ℝ)) ≤ L := le_trans (le_max_right _ _) hLL₀
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hlogL : 2 * ((k : ℝ) + 6) + (a : ℝ) ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; exact hLexp
  have ha0 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlogLpos : 0 < Real.log L := by linarith
  have hB0 : 0 < B := by linarith
  -- 4Y ≥ L^B
  have hLBpos : 0 < L ^ B := Real.rpow_pos_of_pos hL0 B
  have hLB : L ^ B ≤ 4 * Y := by linarith
  have hY0 : 0 < Y := by linarith
  -- key logarithmic inequality
  have hkey : (n₁ : ℝ) * (B * Real.log L) ≤ (a : ℝ) * L := by
    have h1 : (L ^ B) ^ n₁ ≤ x ^ a :=
      le_trans (le_trans (pow_le_pow_left₀ hLBpos.le hLB n₁) hn) hQ
    have h2 : Real.log ((L ^ B) ^ n₁) ≤ Real.log (x ^ a) :=
      Real.log_le_log (pow_pos hLBpos n₁) h1
    rw [Real.log_pow, Real.log_pow, Real.log_rpow hL0, hLdef] at h2
    exact h2
  have hnlog : (n₁ : ℝ) * Real.log L ≤ (a : ℝ) * L / B := by
    rw [le_div_iff₀ hB0]
    nlinarith
  have hnL : (n₁ : ℝ) ≤ L := by
    have h1 : (a : ℝ) ≤ B * Real.log L := by nlinarith
    have h2 : (n₁ : ℝ) * (a : ℝ) ≤ (n₁ : ℝ) * (B * Real.log L) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n₁)
    have h3 : (n₁ : ℝ) * (a : ℝ) ≤ L * (a : ℝ) := by linarith
    exact le_of_mul_le_mul_right h3 (by linarith)
  -- factorial
  have hfac : ((Nat.factorial n₁ : ℝ)) ^ k ≤ Real.exp ((k : ℝ) * ((n₁ : ℝ) * Real.log L)) := by
    have h1 : (Nat.factorial n₁ : ℝ) ≤ (n₁ : ℝ) ^ n₁ := by exact_mod_cast Nat.factorial_le_pow n₁
    have h2 : (n₁ : ℝ) ^ n₁ ≤ L ^ n₁ := pow_le_pow_left₀ (Nat.cast_nonneg n₁) hnL n₁
    have h3 : L ^ n₁ = Real.exp ((n₁ : ℝ) * Real.log L) := by
      rw [Real.exp_nat_mul, Real.exp_log hL0]
    have h4 : (Nat.factorial n₁ : ℝ) ≤ Real.exp ((n₁ : ℝ) * Real.log L) := by
      rw [← h3]; exact h1.trans h2
    calc ((Nat.factorial n₁ : ℝ)) ^ k ≤ (Real.exp ((n₁ : ℝ) * Real.log L)) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h4 k
      _ = Real.exp ((k : ℝ) * ((n₁ : ℝ) * Real.log L)) := by rw [← Real.exp_nat_mul]
  -- the base
  have hbase0 : 0 ≤ (2 : ℝ) ^ ((k : ℝ) + 6) * (L ^ (-D₁)) ^ (-2 : ℝ) := by positivity
  have hbase : (2 : ℝ) ^ ((k : ℝ) + 6) * (L ^ (-D₁)) ^ (-2 : ℝ) ≤
      Real.exp ((1 / 2 + 2 * D₁) * Real.log L) := by
    have h1 := two_rpow_le k L hL0 (by linarith)
    have h2 : (L ^ (-D₁)) ^ (-2 : ℝ) = Real.exp (2 * D₁ * Real.log L) := by
      rw [← Real.rpow_mul hL0.le, Real.rpow_def_of_pos hL0]
      congr 1; ring
    rw [h2]
    calc (2 : ℝ) ^ ((k : ℝ) + 6) * Real.exp (2 * D₁ * Real.log L)
        ≤ Real.exp (Real.log L / 2) * Real.exp (2 * D₁ * Real.log L) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((1 / 2 + 2 * D₁) * Real.log L) := by
          rw [← Real.exp_add]; congr 1; ring
  have hbasen : ((2 : ℝ) ^ ((k : ℝ) + 6) * (L ^ (-D₁)) ^ (-2 : ℝ)) ^ n₁ ≤
      Real.exp ((1 / 2 + 2 * D₁) * ((n₁ : ℝ) * Real.log L)) := by
    calc ((2 : ℝ) ^ ((k : ℝ) + 6) * (L ^ (-D₁)) ^ (-2 : ℝ)) ^ n₁
        ≤ (Real.exp ((1 / 2 + 2 * D₁) * Real.log L)) ^ n₁ := pow_le_pow_left₀ hbase0 hbase n₁
      _ = Real.exp ((1 / 2 + 2 * D₁) * ((n₁ : ℝ) * Real.log L)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have h320 : 320 * Y ≤ Real.exp (6 + 3 * L ^ θ₂) := by
    rw [Real.exp_add]
    exact mul_le_mul exp_six hY2 hY0.le (Real.exp_pos _).le
  have hsmall := small_terms B θ₂ L hB hθ hθ2 hL81
  -- assemble
  have hprod : 320 * Y * ((2 : ℝ) ^ ((k : ℝ) + 6) * (L ^ (-D₁)) ^ (-2 : ℝ)) ^ n₁ *
      ((Nat.factorial n₁ : ℝ) ^ k) ≤
      Real.exp (6 + 3 * L ^ θ₂) * Real.exp ((1 / 2 + 2 * D₁) * ((n₁ : ℝ) * Real.log L)) *
        Real.exp ((k : ℝ) * ((n₁ : ℝ) * Real.log L)) := by
    apply mul_le_mul _ hfac (by positivity) (by positivity)
    exact mul_le_mul h320 hbasen (by positivity) (Real.exp_pos _).le
  have hexp : Real.exp (6 + 3 * L ^ θ₂) * Real.exp ((1 / 2 + 2 * D₁) * ((n₁ : ℝ) * Real.log L)) *
        Real.exp ((k : ℝ) * ((n₁ : ℝ) * Real.log L)) ≤
      x ^ (((a : ℝ) * (2 * D₁ + (k : ℝ) + 1) + 1) / B) := by
    rw [Real.rpow_def_of_pos hx0, hLdef, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hc : 0 ≤ 1 / 2 + 2 * D₁ + (k : ℝ) := by positivity
    have h1 : (1 / 2 + 2 * D₁ + (k : ℝ)) * ((n₁ : ℝ) * Real.log L) ≤
        (1 / 2 + 2 * D₁ + (k : ℝ)) * ((a : ℝ) * L / B) := mul_le_mul_of_nonneg_left hnlog hc
    have h2 : 6 + 3 * L ^ θ₂ ≤ L / B := by
      rw [le_div_iff₀ hB0]; linarith
    have h3 : L * (((a : ℝ) * (2 * D₁ + (k : ℝ) + 1) + 1) / B) =
        (1 / 2 + 2 * D₁ + (k : ℝ)) * ((a : ℝ) * L / B) + ((a : ℝ) / 2 + 1) * (L / B) := by
      field_simp; ring
    have h4 : L / B ≤ ((a : ℝ) / 2 + 1) * (L / B) := by
      have : 0 ≤ L / B := by positivity
      nlinarith
    rw [h3]
    linarith
  exact hprod.trans hexp

/-! ### Assembly (complete) -/

/-- Part (1) of Lem143. -/
theorem core1 (θ₂ B : ℝ) (hθ : 0 < θ₂) (hθ2 : θ₂ < 1 / 2) (hB : 2 ≤ B) (k : ℕ) (hk : 1 ≤ k)
    (x : ℝ) (hx : 3 ≤ x) (N : ℤ) (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x)
    (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) (hfam : fam k B θ₂ x lam Y g)
    (q : ℕ) [NeZero q] (hq : 1 ≤ q) (ω₀ : DirichletCharacter ℂ q)
    (n₁ : ℕ) (hn1 : (4 * Y) ^ n₁ ≤ (q : ℝ) * x ^ 2) (hn2 : (q : ℝ) * x ^ 2 < (4 * Y) ^ (n₁ + 1))
    (ρ₁ : ℝ) (hρ : 0 < ρ₁) (T₀ T : ℝ) (hT : 0 ≤ T) (hT2 : T ≤ 4 * x ^ 2) :
    (∑ ψ : DirichletCharacter ℂ q, meas k θ₂ x lam N g q (ψ * ω₀) ρ₁ T₀ T) ≤
      320 * Y * (2 ^ ((k : ℝ) + 6) * ρ₁ ^ (-2 : ℝ)) ^ n₁ * ((Nat.factorial n₁ : ℝ) ^ k) := by
  rcases mid_impossible θ₂ B hθ hθ2 hB k hk x hx lam Y g hfam with hL | hL
  · exact core1_small θ₂ B hθ hθ2 hB k hk x hx N hN hNx lam Y g hfam q hq ω₀ n₁ hn1 hn2 ρ₁ hρ T₀ T hT hT2 hL
  · exact core1_of_V θ₂ B hθ hθ2 hB k hk x hx N hN hNx lam Y g hfam q hq ω₀ n₁ hn1 hn2 ρ₁ hρ T₀ T hT hT2
      (V_ge_of_big θ₂ B hθ hθ2 hB k hk x hx N hN hNx lam Y g hfam hL)

/-- Common asymptotic part: q x^2 ≤ x^a, exponent (a (2 D₁ + k + 1) + 1) / B. -/
theorem core2 (a : ℕ) (ha : 3 ≤ a) (θ₂ B : ℝ) (hθ : 0 < θ₂) (hθ2 : θ₂ < 1 / 2) (hB : 2 ≤ B) (k : ℕ) (hk : 1 ≤ k)
    (D₁ : ℝ) (hD : 0 < D₁) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x →
      ∀ lam : ℕ → ℝ, ∀ Y : ℝ, ∀ g : ℕ → ℂ, fam k B θ₂ x lam Y g →
        ∀ (q : ℕ) [NeZero q], 1 ≤ q → (q : ℝ) * x ^ 2 ≤ x ^ a → ∀ ω₀ : DirichletCharacter ℂ q,
          ∀ n₁ : ℕ, (4 * Y) ^ n₁ ≤ (q : ℝ) * x ^ 2 → (q : ℝ) * x ^ 2 < (4 * Y) ^ (n₁ + 1) →
            ∀ T₀ T : ℝ, 0 ≤ T → T ≤ 4 * x ^ 2 →
              (∑ ψ : DirichletCharacter ℂ q, meas k θ₂ x lam N g q (ψ * ω₀) ((Real.log x) ^ (-D₁)) T₀ T) ≤
                x ^ (((a : ℝ) * (2 * D₁ + (k : ℝ) + 1) + 1) / B) := by
  obtain ⟨x₀, hx₀, h⟩ := asym a ha θ₂ B hθ hθ2 hB k hk D₁ hD
  refine ⟨x₀, hx₀, ?_⟩
  intro x hx N hN hNx lam Y g hfam q _ hq hqa ω₀ n₁ hn1 hn2 T₀ T hT hT2
  have hx3 : (3 : ℝ) ≤ x := le_trans hx₀ hx
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hρ : 0 < (Real.log x) ^ (-D₁) := Real.rpow_pos_of_pos hL _
  have h1 := core1 θ₂ B hθ hθ2 hB k hk x hx3 N hN hNx lam Y g hfam q hq ω₀ n₁ hn1 hn2
    ((Real.log x) ^ (-D₁)) hρ T₀ T hT hT2
  exact le_trans h1 (h x hx Y hfam.2.2.2.1 hfam.2.2.2.2.1 ((q : ℝ) * x ^ 2) hqa n₁ hn1)

end KcFew

theorem Conjectures.Goldbach.KcShiftLem114FewCharacterFrequency : (let P := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (i : Fin k) => (Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs)); let inA := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (a : ℕ) => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P k θ₂ x lam N i)).card = 1); let V := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) => ∏ i : Fin k, ∑ ℓ ∈ P k θ₂ x lam N i, (1 : ℝ) / (ℓ : ℝ); let Aset := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) => @Finset.filter ℕ (inA k θ₂ x lam N) (Classical.decPred (inA k θ₂ x lam N)) (Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂)))); let Bg := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (g : ℕ → ℂ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) => (1 / (V k θ₂ x lam N : ℂ)) * ∑ b ∈ Aset k θ₂ x lam N, g b * χ (b : ZMod q) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ); let fam := fun (k : ℕ) (B θ₂ x : ℝ) (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) => B * Real.log (Real.log x) ≤ lam 1 ∧ lam k ≤ (Real.log x) ^ θ₂ ∧ (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) ∧ (1 / 4) * (Real.log x) ^ B ≤ Y ∧ Y ≤ Real.exp (3 * (Real.log x) ^ θ₂) ∧ (∀ b : ℕ, ‖g b‖ ≤ 4) ∧ (∀ b : ℕ, ¬ (Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y) → g b = 0); let meas := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (g : ℕ → ℂ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ₁ T₀ T : ℝ) => MeasureTheory.volume.real (Set.Icc T₀ (T₀ + T) ∩ {τ : ℝ | ρ₁ < ‖Bg k θ₂ x lam N g q χ τ‖}); ∀ (θ₂ B : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → 2 ≤ B →
  ∀ k : ℕ, 1 ≤ k →
    (∀ x : ℝ, 3 ≤ x → ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
      ∀ lam : ℕ → ℝ, ∀ Y : ℝ, ∀ g : ℕ → ℂ, fam k B θ₂ x lam Y g →
        ∀ (q : ℕ) [NeZero q], 1 ≤ q → (q : ℝ) ≤ x → ∀ ω₀ : DirichletCharacter ℂ q,
          ∀ n₁ : ℕ, (4 * Y) ^ n₁ ≤ (q : ℝ) * x ^ 2 → (q : ℝ) * x ^ 2 < (4 * Y) ^ (n₁ + 1) →
            ∀ ρ₁ : ℝ, 0 < ρ₁ → ∀ T₀ T : ℝ, 0 ≤ T → T ≤ 4 * x ^ 2 →
              (∑ ψ : DirichletCharacter ℂ q, meas k θ₂ x lam N g q (ψ * ω₀) ρ₁ T₀ T) ≤ 320 * Y * (2 ^ ((k : ℝ) + 6) * ρ₁ ^ (-2 : ℝ)) ^ n₁ * ((Nat.factorial n₁ : ℝ) ^ k)) ∧
    (∀ D₁ : ℝ, 0 < D₁ → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
      ∀ lam : ℕ → ℝ, ∀ Y : ℝ, ∀ g : ℕ → ℂ, fam k B θ₂ x lam Y g →
        ∀ (q : ℕ) [NeZero q], 1 ≤ q → (q : ℝ) ≤ x → ∀ ω₀ : DirichletCharacter ℂ q,
          ∀ n₁ : ℕ, (4 * Y) ^ n₁ ≤ (q : ℝ) * x ^ 2 → (q : ℝ) * x ^ 2 < (4 * Y) ^ (n₁ + 1) →
            ∀ T₀ T : ℝ, 0 ≤ T → T ≤ 4 * x ^ 2 →
              (∑ ψ : DirichletCharacter ℂ q, meas k θ₂ x lam N g q (ψ * ω₀) ((Real.log x) ^ (-D₁)) T₀ T) ≤ x ^ ((6 * D₁ + 3 * (k : ℝ) + 4) / B))) := by
  intro P inA V Aset Bg fam meas θ₂ B hθ hθ2 hB k hk
  refine ⟨?_, ?_⟩
  · intro x hx N hN hNx lam Y g hfam q _ hq _hqx ω₀ n₁ hn1 hn2 ρ₁ hρ T₀ T hT hT2
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hNx' : (N.natAbs : ℝ) ≤ x := by
      refine le_trans hNx ?_
      calc x ^ (3 / 5 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x
    exact KcFew.core1 θ₂ B hθ hθ2 hB k hk x hx N hN hNx' lam Y g hfam q hq ω₀ n₁ hn1 hn2 ρ₁ hρ T₀ T hT hT2
  · intro D₁ hD
    obtain ⟨x₀, hx₀, h⟩ := KcFew.core2 3 (by norm_num) θ₂ B hθ hθ2 hB k hk D₁ hD
    refine ⟨x₀, hx₀, ?_⟩
    intro x hx N hN hNx lam Y g hfam q _ hq hqx ω₀ n₁ hn1 hn2 T₀ T hT hT2
    have hx3 : (3 : ℝ) ≤ x := le_trans hx₀ hx
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hNx' : (N.natAbs : ℝ) ≤ x := by
      refine le_trans hNx ?_
      calc x ^ (3 / 5 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x
    have hqa : (q : ℝ) * x ^ 2 ≤ x ^ 3 := by
      have h2 : (0 : ℝ) ≤ x ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hqx h2]
    have key := h x hx N hN hNx' lam Y g hfam q hq hqa ω₀ n₁ hn1 hn2 T₀ T hT hT2
    have he : (((3 : ℕ) : ℝ) * (2 * D₁ + (k : ℝ) + 1) + 1) / B = (6 * D₁ + 3 * (k : ℝ) + 4) / B := by
      push_cast; ring
    rw [he] at key
    exact key

end SourcePart001

