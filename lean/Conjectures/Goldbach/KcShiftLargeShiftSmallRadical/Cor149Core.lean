import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.KcShiftLem72MultiplierMass
import Conjectures.Goldbach.QuarticSquareSlice

open scoped BigOperators
open Finset

namespace KcShiftCor149Proof

private theorem sum_abs_of_subset_sums {ι : Type*} (s : Finset ι) (e : ι → ℝ) (B : ℝ)
    (h : ∀ t ⊆ s, |∑ i ∈ t, e i| ≤ B) :
    ∑ i ∈ s, |e i| ≤ 2 * B := by
  classical
  let pos := s.filter (fun i => 0 ≤ e i)
  let neg := s.filter (fun i => ¬ 0 ≤ e i)
  have hsplit : pos ∪ neg = s := by
    ext i
    simp only [pos, neg, mem_union, mem_filter]
    tauto
  have hdis : Disjoint pos neg := by
    refine Finset.disjoint_left.mpr ?_
    intro i hp hn
    exact (mem_filter.mp hn).2 (mem_filter.mp hp).2
  calc
    _ = (∑ i ∈ pos, e i) - ∑ i ∈ neg, e i := by
      rw [← hsplit, sum_union hdis, sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      · exact sum_congr rfl fun i hi => abs_of_nonneg (mem_filter.mp hi).2
      · exact sum_congr rfl fun i hi => abs_of_nonpos (le_of_not_ge (mem_filter.mp hi).2)
    _ ≤ 2 * B := by
      have hpos := (abs_le.mp (h pos (filter_subset _ _))).2
      have hneg := (abs_le.mp (h neg (filter_subset _ _))).1
      linarith

private noncomputable def theta (y : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ)

private noncomputable def intervalTheta (Y l r : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
    if q.Prime ∧ l ≤ (q : ℝ) ∧ (q : ℝ) ≤ r then Real.log (q : ℝ) else 0

private theorem interval_theta_bounds {Y l r : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ Y) :
    0 ≤ intervalTheta Y l r - (theta r - theta l) ∧
      intervalTheta Y l r - (theta r - theta l) ≤ Real.log (max Y 1) := by
  classical
  let T (y : ℝ) := (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime
  let J := (Finset.range (⌊Y⌋₊ + 1)).filter
    (fun q : ℕ => q.Prime ∧ l ≤ (q : ℝ) ∧ (q : ℝ) ≤ r)
  let E := J.filter (fun q : ℕ => (q : ℝ) = l)
  have hsub : T l ⊆ T r := by
    intro q hq
    obtain ⟨hrange, hp⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hrange).1,
      (mem_Icc.mp hrange).2.trans (Nat.floor_mono hlr)⟩, hp⟩
  have hd : Disjoint (T r \ T l) E := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq he
    obtain ⟨hqJ, hql⟩ := mem_filter.mp he
    have hp := (mem_filter.mp hqJ).2.1
    apply (mem_sdiff.mp hq).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hql.le⟩, hp⟩
  have hu : (T r \ T l) ∪ E = J := by
    ext q
    constructor
    · intro hq
      rcases mem_union.mp hq with hq | he
      · obtain ⟨ht, hnt⟩ := mem_sdiff.mp hq
        obtain ⟨hrr, hp⟩ := mem_filter.mp ht
        have hqr : (q : ℝ) ≤ r := (Nat.le_floor_iff (hl.trans hlr)).mp
          (mem_Icc.mp hrr).2
        have hql : l < (q : ℝ) := by
          by_contra! hh
          exact hnt (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hh⟩, hp⟩)
        exact mem_filter.mpr ⟨mem_range_succ_iff.mpr (Nat.le_floor (hqr.trans hr)),
          hp, hql.le, hqr⟩
      · exact (mem_filter.mp he).1
    · intro hq
      obtain ⟨_, hp, hql, hqr⟩ := mem_filter.mp hq
      rcases lt_or_eq_of_le hql with hlt | he
      · apply mem_union_left
        apply mem_sdiff.mpr
        refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hqr⟩, hp⟩, ?_⟩
        intro hb
        exact (not_le_of_gt hlt) ((Nat.le_floor_iff hl).mp (mem_Icc.mp (mem_filter.mp hb).1).2)
      · exact mem_union_right _ (mem_filter.mpr ⟨hq, he.symm⟩)
  have hdecomp : intervalTheta Y l r - (theta r - theta l) =
      ∑ q ∈ E, Real.log (q : ℝ) := by
    unfold intervalTheta theta
    rw [← sum_filter]
    change (∑ q ∈ J, Real.log (q : ℝ)) -
      ((∑ q ∈ T r, Real.log (q : ℝ)) - ∑ q ∈ T l, Real.log (q : ℝ)) = _
    rw [← hu, sum_union hd]
    linarith [Finset.sum_sdiff (f := fun q : ℕ => Real.log (q : ℝ)) hsub]
  rw [hdecomp]
  have hlog (q : ℕ) (hq : q ∈ E) : 0 ≤ Real.log (q : ℝ) ∧
      Real.log (q : ℝ) ≤ Real.log (max Y 1) := by
    obtain ⟨_, hprime, _, hqr⟩ := mem_filter.mp (mem_filter.mp hq).1
    have h2 : (1 : ℝ) < q := by exact_mod_cast hprime.one_lt
    exact ⟨Real.log_nonneg h2.le, Real.log_le_log (by linarith)
      ((hqr.trans hr).trans (le_max_left _ _))⟩
  have hcard : E.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro q hq p hp
    have hq' := (mem_filter.mp hq).2
    have hp' := (mem_filter.mp hp).2
    exact_mod_cast hq'.trans hp'.symm
  refine ⟨Finset.sum_nonneg (fun q hq => (hlog q hq).1), ?_⟩
  calc
    _ ≤ ∑ _q ∈ E, Real.log (max Y 1) := sum_le_sum fun q hq => (hlog q hq).2
    _ = (E.card : ℝ) * Real.log (max Y 1) := by simp
    _ ≤ _ := by
      have hℝ : (E.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      simpa using mul_le_mul_of_nonneg_right hℝ (Real.log_nonneg (le_max_right _ _))

private theorem interval_theta_error {Y l r E : ℝ} (hY : 1 ≤ Y)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ Y)
    (hel : |theta l - l| ≤ E) (her : |theta r - r| ≤ E) :
    |intervalTheta Y l r - (r - l)| ≤ Real.log Y + 2 * E := by
  obtain ⟨hz, hb⟩ := interval_theta_bounds hl hlr hr
  rw [max_eq_left hY] at hb
  calc
    _ = |(intervalTheta Y l r - (theta r - theta l)) +
        ((theta r - r) - (theta l - l))| := by congr 1; ring
    _ ≤ |intervalTheta Y l r - (theta r - theta l)| +
        |(theta r - r) - (theta l - l)| := abs_add_le _ _
    _ ≤ Real.log Y + 2 * E := by
      rw [abs_of_nonneg hz]
      have hsplit : |(theta r - r) - (theta l - l)| ≤ |theta r - r| + |theta l - l| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (theta r - r) (-(theta l - l))
      linarith

private noncomputable def windowWeight (Y t : ℝ) : ℝ :=
  Real.log (max 1 (min Y t)) / Real.log Y

private theorem windowWeight_bounds {Y : ℝ} (hY : 1 < Y) (t : ℝ) :
    0 ≤ windowWeight Y t ∧ windowWeight Y t ≤ 1 := by
  unfold windowWeight
  have hlog := Real.log_pos hY
  refine ⟨div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog.le,
    (div_le_iff₀ hlog).mpr ?_⟩
  rw [one_mul]
  exact Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
    (max_le hY.le (min_le_left _ _))

private theorem windowWeight_mono {Y : ℝ} (hY : 1 < Y) :
    Monotone (windowWeight Y) := by
  intro s t hst
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg hY.le)
  exact Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
    (max_le_max le_rfl (min_le_min le_rfl hst))

private theorem unnormalize_sum {Y : ℝ} (hY : 1 < Y)
    (Q : Finset ℕ) (hit : ℕ → Prop) [DecidablePred hit] (f : ℕ → ℝ)
    (hQ : ∀ q ∈ Q, hit q → 1 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Y) :
    Real.log Y * (∑ q ∈ Q, if hit q then f q * windowWeight Y (q : ℝ) else 0) =
      ∑ q ∈ Q, if hit q then f q * Real.log (q : ℝ) else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hitq : hit q
  · obtain ⟨h₁, h₂⟩ := hQ q hq hitq
    simp only [ite_eq_left hitq, windowWeight, min_eq_right h₂, max_eq_right h₁]
    field_simp [(Real.log_pos hY).ne']
  · simp [hitq]

private theorem shifted_theta_eq {Y u v : ℝ} {a : ℕ} {N : ℤ}
    (ha : 0 < a) :
    (∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
      if (q.Prime ∧ u ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
        (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v) then Real.log (q : ℝ) else 0) =
      intervalTheta Y ((u - N) / a) ((v - N) / a) := by
  unfold intervalTheta
  apply Finset.sum_congr rfl
  intro q _
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hlo : (u - (N : ℝ)) / (a : ℝ) ≤ (q : ℝ) ↔
      u ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) := by
    rw [div_le_iff₀ ha', mul_comm (q : ℝ) (a : ℝ), sub_le_iff_le_add]
  have hhi : (q : ℝ) ≤ (v - (N : ℝ)) / (a : ℝ) ↔
      (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v := by
    rw [le_div_iff₀ ha', mul_comm (q : ℝ) (a : ℝ), le_sub_iff_add_le]
  simp only [hlo, hhi]

private noncomputable def windowSum (Q : Finset ℕ) (w : ℕ → ℝ) (u v : ℝ) : ℝ :=
  ∑ p ∈ Q, if u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v then w p else 0

private theorem cutoff_bound (Q : Finset ℕ) (w : ℕ → ℝ) {u v b D : ℝ}
    (hD : 0 ≤ D) (hw : ∀ p ∈ Q, 0 ≤ w p ∧ w p ≤ D) :
    |windowSum Q w u v - windowSum Q w (max b u) (max b v)|
      ≤ ((⌊b⌋₊ : ℝ) + 1) * D := by
  classical
  unfold windowSum
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hpoint (p : ℕ) (hp : p ∈ Q) :
      |(if u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v then w p else 0) -
       (if max b u ≤ (p : ℝ) ∧ (p : ℝ) ≤ max b v then w p else 0)| ≤
        if (p : ℝ) ≤ b then D else 0 := by
    by_cases hle : (p : ℝ) ≤ b
    · rw [ite_eq_left hle]
      have hw' := hw p hp
      split_ifs <;> simp_all only [sub_self, abs_zero, sub_zero, zero_sub, abs_neg,
        abs_of_nonneg]
    · have hbp := lt_of_not_ge hle
      simp [max_le_iff, le_max_iff, hbp.le, hle]
  refine (sum_le_sum hpoint).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc : (Q.filter (fun p : ℕ => (p : ℝ) ≤ b)).card ≤ ⌊b⌋₊ + 1 := by
    rw [← card_range (⌊b⌋₊ + 1)]
    apply card_le_card
    intro p hp
    exact mem_range_succ_iff.mpr (Nat.le_floor (mem_filter.mp hp).2)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD

private theorem interval_length_cutoff {u v b : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hb : 0 ≤ b) :
    |(v - u) - (max b v - max b u)| ≤ b := by
  rcases le_or_gt b u with h₁ | h₁
  · simp [max_eq_right h₁, max_eq_right (h₁.trans huv), hb]
  · rw [max_eq_left h₁.le]
    rcases le_or_gt b v with h₂ | h₂
    · rw [max_eq_right h₂, abs_le]
      constructor <;> linarith
    · rw [max_eq_left h₂.le, abs_le]
      constructor <;> linarith

private theorem noninteger_point {b x : ℝ} (hgap : b + 2 ≤ x) :
    ∃ t : ℝ, b ≤ t ∧ t ≤ x ∧ ∀ n : ℤ, (n : ℝ) ≠ t := by
  let t : ℝ := (⌊x⌋ : ℝ) - 1 / 2
  refine ⟨t, ?_, ?_, ?_⟩
  · have hx := Int.lt_floor_add_one x
    dsimp [t]
    linarith
  · exact (sub_le_self _ (by norm_num)).trans (Int.floor_le x)
  · intro n hn
    have hi : ((2 * n + 1 : ℤ) : ℝ) = ((2 * ⌊x⌋ : ℤ) : ℝ) := by
      push_cast
      dsimp [t] at hn
      linarith
    have hz : (2 * n + 1 : ℤ) = 2 * ⌊x⌋ := by exact_mod_cast hi
    omega

private theorem sum_abs_from_cutoff {ι : Type*} (s : Finset ι)
    (err : ι → ℝ → ℝ → ℝ) (loss : ι → ℝ) {u v : ι → ℝ} {b x B : ℝ}
    (hgap : b + 2 ≤ x) (hx : ∀ a ∈ s, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x)
    (hzero : ∀ a ∈ s, ∀ t : ℝ, (∀ n : ℤ, (n : ℝ) ≠ t) → err a t t = 0)
    (hcut : ∀ a ∈ s, |err a (u a) (v a) - err a (max b (u a)) (max b (v a))| ≤ loss a)
    (hsigned : ∀ u' v' : ι → ℝ, (∀ a ∈ s, b ≤ u' a ∧ u' a ≤ v' a ∧ v' a ≤ x) →
      |∑ a ∈ s, err a (u' a) (v' a)| ≤ B) :
    ∑ a ∈ s, |err a (u a) (v a)| ≤ 2 * B + ∑ a ∈ s, loss a := by
  classical
  obtain ⟨t, hbt, htx, hnt⟩ := noninteger_point hgap
  let e (a : ι) := err a (max b (u a)) (max b (v a))
  have hsub (T : Finset ι) (hTs : T ⊆ s) : |∑ a ∈ T, e a| ≤ B := by
    let u' (a : ι) := if a ∈ T then max b (u a) else t
    let v' (a : ι) := if a ∈ T then max b (v a) else t
    have hw : ∀ a ∈ s, b ≤ u' a ∧ u' a ≤ v' a ∧ v' a ≤ x := by
      intro a ha
      by_cases hm : a ∈ T
      · simp only [u', v', ite_eq_left hm]
        exact ⟨le_max_left _ _, max_le_max le_rfl (hx a ha).2.1,
          max_le (by linarith) (hx a ha).2.2⟩
      · simpa [u', v', hm] using And.intro hbt htx
    have hT : s.filter (fun a => a ∈ T) = T := by
      ext a
      simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨hTs h, h⟩⟩
    have hid : (∑ a ∈ s, err a (u' a) (v' a)) = ∑ a ∈ T, e a := by
      rw [← hT, sum_filter]
      apply sum_congr rfl
      intro a ha
      by_cases hm : a ∈ T
      · simp [u', v', e, hm]
      · simp [u', v', hm, hzero a ha t hnt]
    simpa only [hid] using hsigned u' v' hw
  have habs := sum_abs_of_subset_sums s e B hsub
  calc
    _ ≤ ∑ a ∈ s, (|e a| + loss a) := sum_le_sum fun a ha => by
      have hsplit := abs_add_le (err a (u a) (v a) - e a) (e a)
      rw [sub_add_cancel] at hsplit
      exact hsplit.trans (by linarith [hcut a ha])
    _ ≤ _ := by rw [sum_add_distrib]; linarith

private theorem sum_window_growth {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (lam : ℕ → ℝ) (hkM : lam k ≤ M)
    (hstep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    (∑ i ∈ Finset.Icc 1 k, lam i) ≤ (k : ℝ) * M := by
  have hb (i : ℕ) (hi : i ≤ k) : 1 ≤ i → lam i ≤ M := by
    induction hi using Nat.decreasingInduction with
    | self => exact fun _ => hkM
    | of_succ j hj ih =>
      intro hi1
      have hstep' := hstep j hi1 hj
      have hv := ih (by omega)
      linarith
  calc
    _ ≤ ∑ _i ∈ Finset.Icc 1 k, M := sum_le_sum fun i hi =>
      hb i (mem_Icc.mp hi).2 (mem_Icc.mp hi).1
    _ = _ := by simp [Nat.card_Icc]

private noncomputable def primePairCoeff (Y : ℝ) (N : ℤ) (a p : ℕ) : ℝ :=
  ∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
    if p.Prime ∧ q.Prime ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)
    then Real.log (p : ℝ) * Real.log (q : ℝ) else 0

private theorem primePairCoeff_bounds {Y : ℝ} (hY : 1 ≤ Y) (N : ℤ) {a p : ℕ}
    (ha : 0 < a) (hpY : (p : ℝ) ≤ Y) :
    0 ≤ primePairCoeff Y N a p ∧ primePairCoeff Y N a p ≤ (Real.log Y) ^ 2 := by
  classical
  let T := (Finset.range (⌊Y⌋₊ + 1)).filter (fun q : ℕ =>
    p.Prime ∧ q.Prime ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
  have hT : T.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro q hq r hr
    have hq' := (mem_filter.mp hq).2.2.2
    have hr' := (mem_filter.mp hr).2.2.2
    have he := mul_left_cancel₀ (show (a : ℤ) ≠ 0 by exact_mod_cast ha.ne')
      (hq'.symm.trans hr')
    exact_mod_cast he
  have hnorm (q : ℕ) (hq : q ∈ T) :
      0 ≤ Real.log (p : ℝ) * Real.log (q : ℝ) ∧
        Real.log (p : ℝ) * Real.log (q : ℝ) ≤ (Real.log Y) ^ 2 := by
    obtain ⟨hqr, hprime, qprime, _⟩ := mem_filter.mp hq
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast qprime.one_lt.le
    have hqY := ((Nat.le_floor_iff (zero_le_one.trans hY)).mp (mem_range_succ_iff.mp hqr))
    have hq0 := Real.log_nonneg hq1
    refine ⟨mul_nonneg (Real.log_nonneg hp) hq0, ?_⟩
    rw [pow_two]
    exact mul_le_mul (Real.log_le_log (zero_lt_one.trans_le hp) hpY)
      (Real.log_le_log (zero_lt_one.trans_le hq1) hqY) hq0 (Real.log_nonneg hY)
  unfold primePairCoeff
  rw [← sum_filter]
  change 0 ≤ (∑ q ∈ T, _) ∧ (∑ q ∈ T, _) ≤ _
  refine ⟨sum_nonneg fun q hq => (hnorm q hq).1, ?_⟩
  calc
    _ ≤ ∑ _q ∈ T, (Real.log Y) ^ 2 := sum_le_sum fun q hq => (hnorm q hq).2
    _ = (T.card : ℝ) * (Real.log Y) ^ 2 := by simp
    _ ≤ _ := by
      have hc : (T.card : ℝ) ≤ 1 := by exact_mod_cast hT
      simpa using mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.log Y))

private theorem primePair_as_window (Y : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) :
    (∑ p ∈ Finset.range (⌊Y⌋₊ + 1), ∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
      if p.Prime ∧ q.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧
        (p : ℤ) - N = (a : ℤ) * (q : ℤ)
      then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) =
      windowSum (Finset.range (⌊Y⌋₊ + 1)) (primePairCoeff Y N a) u v := by
  classical
  unfold windowSum primePairCoeff
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v
  · simp [h.1, h.2]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro q _
    apply ite_eq_right
    intro hh
    exact h ⟨hh.2.2.1, hh.2.2.2.1⟩

private theorem primePair_zero_at_noninteger (Y t : ℝ) (N : ℤ) (a : ℕ)
    (ht : ∀ n : ℤ, (n : ℝ) ≠ t) :
    windowSum (Finset.range (⌊Y⌋₊ + 1)) (primePairCoeff Y N a) t t = 0 := by
  unfold windowSum
  apply sum_eq_zero
  intro p _
  apply ite_eq_right
  intro h
  exact ht p (by exact_mod_cast le_antisymm h.2 h.1)

private theorem pair_weights_scale {Y : ℝ} (hY : 1 < Y) (N : ℤ) (a : ℕ)
    (u v : ℝ) :
    Real.log Y * (∑ p ∈ Finset.range (⌊Y⌋₊ + 1), ∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
      if p.Prime ∧ q.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧
        (p : ℤ) - N = (a : ℤ) * (q : ℤ)
      then Real.log (p : ℝ) * windowWeight Y (q : ℝ) else 0) =
      windowSum (Finset.range (⌊Y⌋₊ + 1)) (primePairCoeff Y N a) u v := by
  classical
  rw [← primePair_as_window, Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  apply unnormalize_sum hY
  intro q hq hp
  exact ⟨by exact_mod_cast hp.2.1.one_lt.le,
    (Nat.le_floor_iff (by linarith)).mp (mem_range_succ_iff.mp hq)⟩

private theorem prime_weights_scale {Y : ℝ} (hY : 1 < Y) (N : ℤ) {a : ℕ}
    (ha : 0 < a) (u v : ℝ) :
    Real.log Y * (∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
      if q.Prime ∧ u ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v
      then windowWeight Y (q : ℝ) else 0) =
      intervalTheta Y ((u - N) / a) ((v - N) / a) := by
  classical
  rw [← shifted_theta_eq ha]
  have h := unnormalize_sum hY (Finset.range (⌊Y⌋₊ + 1))
    (fun q => q.Prime ∧ u ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v)
    (fun _ => 1)
    (fun q hq hp => ⟨by exact_mod_cast hp.1.one_lt.le,
      (Nat.le_floor_iff (by linarith)).mp (mem_range_succ_iff.mp hq)⟩)
  simpa only [one_mul] using h

private noncomputable def pairCount (Y : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) : ℝ :=
  windowSum (Finset.range (⌊Y⌋₊ + 1)) (primePairCoeff Y N a) u v

private noncomputable def pairedTheta (Y : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) : ℝ :=
  intervalTheta Y ((u - N) / a) ((v - N) / a)

private noncomputable def weightedPairs (Y : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (⌊Y⌋₊ + 1), ∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
    if p.Prime ∧ q.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧
      (p : ℤ) - N = (a : ℤ) * (q : ℤ)
    then Real.log (p : ℝ) * windowWeight Y (q : ℝ) else 0

private noncomputable def weightedMain (Y : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
    if q.Prime ∧ u ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v
    then windowWeight Y (q : ℝ) else 0

private theorem scaled_estimate {s : Finset ℕ} {Y : ℝ} (hY : 1 < Y) (N : ℤ)
    (S u v : ℕ → ℝ) {G : ℝ} (ha : ∀ a ∈ s, 0 < a)
    (h : |(∑ a ∈ s, weightedPairs Y N a (u a) (v a)) -
      ∑ a ∈ s, S a * weightedMain Y N a (u a) (v a)| ≤ G) :
    |∑ a ∈ s, (pairCount Y N a (u a) (v a) - S a * pairedTheta Y N a (u a) (v a))|
      ≤ Real.log Y * G := by
  have hid : Real.log Y * ((∑ a ∈ s, weightedPairs Y N a (u a) (v a)) -
      ∑ a ∈ s, S a * weightedMain Y N a (u a) (v a)) =
      ∑ a ∈ s, (pairCount Y N a (u a) (v a) - S a * pairedTheta Y N a (u a) (v a)) := by
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro a ha'
    have hleft := pair_weights_scale hY N a (u a) (v a)
    have hright := prime_weights_scale hY N (ha a ha') (u a) (v a)
    change Real.log Y * weightedPairs Y N a (u a) (v a) = _ at hleft
    change Real.log Y * weightedMain Y N a (u a) (v a) = _ at hright
    rw [hleft, mul_left_comm (Real.log Y), hright]
    rfl
  rw [← hid, abs_mul, abs_of_nonneg (Real.log_pos hY).le]
  exact mul_le_mul_of_nonneg_left h (Real.log_pos hY).le

private theorem abs_error_of_scaled_estimateX (s : Finset ℕ) (N : ℤ) (S : ℕ → ℝ)
    {Y b₀ c x M Z R : ℝ} (hY : 1 ≤ Y) (hb₀ : 0 ≤ b₀) (hc : 0 ≤ c)
    (hgap : max b₀ c + 2 ≤ x)
    (ha : ∀ a ∈ s, 0 < a) (hS : ∀ a ∈ s, |S a| ≤ M)
    (hpoint : ∀ a ∈ s, ∀ u v : ℝ, max b₀ c ≤ u → u ≤ v → v ≤ x →
      0 ≤ (u - N) / a ∧ (v - N) / a ≤ Y ∧
      |theta ((u - N) / a) - (u - N) / a| ≤ Z ∧ |theta ((v - N) / a) - (v - N) / a| ≤ Z)
    (hscaled : ∀ u v : ℕ → ℝ, (∀ a ∈ s, max b₀ c ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
      |∑ a ∈ s, (pairCount Y N a (u a) (v a) - S a * pairedTheta Y N a (u a) (v a))| ≤ R) :
    ∀ u v : ℕ → ℝ, (∀ a ∈ s, c ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
      (∑ a ∈ s, |pairCount Y N a (u a) (v a) - S a * (v a - u a) / (a : ℝ)|) ≤
        2 * (R + (s.card : ℝ) * (M * (Real.log Y + 2 * Z))) +
          (s.card : ℝ) * (((⌊b₀⌋₊ : ℝ) + 1) * (Real.log Y) ^ 2 + M * b₀) := by
  intro u v huv
  let b := max b₀ c
  let err (a : ℕ) (u v : ℝ) := pairCount Y N a u v - S a * (v - u) / (a : ℝ)
  let loss := ((⌊b₀⌋₊ : ℝ) + 1) * (Real.log Y) ^ 2 + M * b₀
  let R' := R + (s.card : ℝ) * (M * (Real.log Y + 2 * Z))
  have hzero : ∀ a ∈ s, ∀ t : ℝ, (∀ n : ℤ, (n : ℝ) ≠ t) → err a t t = 0 := by
    intro a _ t ht
    simp [err, pairCount, primePair_zero_at_noninteger Y t N a ht]
  have hcut : ∀ a ∈ s, |err a (u a) (v a) - err a (max b (u a)) (max b (v a))| ≤ loss := by
    intro a ha'
    have hcu : c ≤ u a := (huv a ha').1
    have hcv : c ≤ v a := hcu.trans (huv a ha').2.1
    have hbu : max b (u a) = max b₀ (u a) := by
      dsimp only [b]; rw [max_assoc, max_eq_right hcu]
    have hbv : max b (v a) = max b₀ (v a) := by
      dsimp only [b]; rw [max_assoc, max_eq_right hcv]
    rw [hbu, hbv]
    let d := (v a - u a) - (max b₀ (v a) - max b₀ (u a))
    let w := pairCount Y N a (u a) (v a) - pairCount Y N a (max b₀ (u a)) (max b₀ (v a))
    have hyd : |d| ≤ b₀ := interval_length_cutoff (hc.trans hcu) (huv a ha').2.1 hb₀
    have hyw : |w| ≤ ((⌊b₀⌋₊ : ℝ) + 1) * (Real.log Y) ^ 2 := by
      apply cutoff_bound _ _ (sq_nonneg _)
      intro p hp
      exact primePairCoeff_bounds hY N (ha a ha')
        ((Nat.le_floor_iff (by linarith)).mp (mem_range_succ_iff.mp hp))
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha a ha'
    have hs : |S a * d / (a : ℝ)| ≤ M * b₀ := by
      rw [abs_div, abs_mul, abs_of_nonneg (zero_le_one.trans ha1)]
      calc
        _ ≤ |S a| * |d| := div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ha1
        _ ≤ M * b₀ := mul_le_mul (hS a ha') hyd (abs_nonneg _) ((abs_nonneg _).trans (hS a ha'))
    have hid : err a (u a) (v a) - err a (max b₀ (u a)) (max b₀ (v a)) =
        w - S a * d / (a : ℝ) := by dsimp [err, w, d]; ring
    rw [hid]
    have htri : |w - S a * d / (a : ℝ)| ≤ |w| + |S a * d / (a : ℝ)| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le w (-(S a * d / (a : ℝ)))
    exact htri.trans (add_le_add hyw hs)
  have hsigned : ∀ u' v' : ℕ → ℝ, (∀ a ∈ s, b ≤ u' a ∧ u' a ≤ v' a ∧ v' a ≤ x) →
      |∑ a ∈ s, err a (u' a) (v' a)| ≤ R' := by
    intro u' v' hu'
    let eW (a : ℕ) := pairCount Y N a (u' a) (v' a) - S a * pairedTheta Y N a (u' a) (v' a)
    let eT (a : ℕ) := S a * (pairedTheta Y N a (u' a) (v' a) - (v' a - u' a) / (a : ℝ))
    have hsum : (∑ a ∈ s, err a (u' a) (v' a)) = (∑ a ∈ s, eW a) + ∑ a ∈ s, eT a := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      dsimp [err, eW, eT]
      ring
    have hT : |∑ a ∈ s, eT a| ≤ (s.card : ℝ) * (M * (Real.log Y + 2 * Z)) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _a ∈ s, M * (Real.log Y + 2 * Z) := sum_le_sum fun a ha' => by
          obtain ⟨hlo, hhi, hx1, hx2⟩ :=
            hpoint a ha' (u' a) (v' a) (hu' a ha').1 (hu' a ha').2.1 (hu' a ha').2.2
          have hdiv : (u' a - (N : ℝ)) / (a : ℝ) ≤ (v' a - (N : ℝ)) / (a : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [(hu' a ha').2.1]) (Nat.cast_nonneg _)
          have hid : (v' a - (N : ℝ)) / (a : ℝ) - (u' a - (N : ℝ)) / (a : ℝ) =
              (v' a - u' a) / (a : ℝ) := by ring
          have h := interval_theta_error hY hlo hdiv hhi hx1 hx2
          rw [hid] at h
          dsimp [eT, pairedTheta]
          rw [abs_mul]
          exact mul_le_mul (hS a ha') h (abs_nonneg _) ((abs_nonneg _).trans (hS a ha'))
        _ = _ := by simp
    rw [hsum]
    exact (abs_add_le _ _).trans (add_le_add (hscaled u' v' hu') hT)
  have h := sum_abs_from_cutoff s err (fun _ => loss) hgap
    (fun a ha' => ⟨hc.trans (huv a ha').1, (huv a ha').2.1, (huv a ha').2.2⟩)
    hzero hcut hsigned
  simpa [err, R', loss, mul_add] using h

private theorem short_window_error (s : Finset ℕ) (N : ℤ) (S : ℕ → ℝ)
    {Y x M : ℝ} (hY : 1 ≤ Y) (hx : 3 ≤ x) (hM : 0 ≤ M)
    (ha : ∀ a ∈ s, 0 < a) (hS : ∀ a ∈ s, |S a| ≤ M)
    {u v : ℕ → ℝ} (hshort : ∀ a ∈ s, x - 2 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) :
    (∑ a ∈ s, |pairCount Y N a (u a) (v a) - S a * (v a - u a) / (a : ℝ)|) ≤
      (s.card : ℝ) * (3 * (Real.log Y) ^ 2 + 2 * M) := by
  classical
  have hterm : ∀ a ∈ s,
      |pairCount Y N a (u a) (v a) - S a * (v a - u a) / (a : ℝ)| ≤
        3 * (Real.log Y) ^ 2 + 2 * M := by
    intro a ha'
    obtain ⟨hu1, huv, hv1⟩ := hshort a ha'
    have hpc_nonneg : 0 ≤ pairCount Y N a (u a) (v a) := by
      unfold pairCount windowSum
      refine sum_nonneg fun p hp => ?_
      split_ifs
      · exact (primePairCoeff_bounds hY N (ha a ha')
          ((Nat.le_floor_iff (by linarith)).mp (mem_range_succ_iff.mp hp))).1
      · exact le_rfl
    have hpc_le : pairCount Y N a (u a) (v a) ≤ 3 * (Real.log Y) ^ 2 := by
      unfold pairCount windowSum
      rw [← sum_filter]
      let T := (Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a)
      have hTsub : T ⊆ Finset.Icc ⌊x - 2⌋₊ ⌊x⌋₊ := by
        intro p hp
        obtain ⟨_, hp1, hp2⟩ := mem_filter.mp hp
        refine mem_Icc.mpr ⟨?_, Nat.le_floor (hp2.trans hv1)⟩
        exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ x - 2)).trans (hu1.trans hp1)
      have hfl2 : ⌊x - 2⌋₊ + 2 = ⌊x⌋₊ := by
        have e : x - 2 + (2 : ℕ) = x := by push_cast; ring
        rw [← Nat.floor_add_natCast (by linarith : 0 ≤ x - 2) 2, e]
      have hcard : T.card ≤ 3 := by
        have h1 := card_le_card hTsub
        rw [Nat.card_Icc] at h1
        omega
      calc ∑ p ∈ T, primePairCoeff Y N a p
          ≤ ∑ _p ∈ T, (Real.log Y) ^ 2 := sum_le_sum fun p hp =>
            (primePairCoeff_bounds hY N (ha a ha')
              ((Nat.le_floor_iff (by linarith)).mp (mem_range_succ_iff.mp (mem_filter.mp hp).1))).2
        _ = (T.card : ℝ) * (Real.log Y) ^ 2 := by simp
        _ ≤ 3 * (Real.log Y) ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
    have hdiff : |S a * (v a - u a) / (a : ℝ)| ≤ 2 * M := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha a ha'
      have hvu : |v a - u a| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
      rw [abs_div, abs_mul, abs_of_nonneg (zero_le_one.trans ha1)]
      calc |S a| * |v a - u a| / (a : ℝ)
          ≤ |S a| * |v a - u a| := div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ha1
        _ ≤ M * 2 := mul_le_mul (hS a ha') hvu (abs_nonneg _) hM
        _ = 2 * M := by ring
    have htri : |pairCount Y N a (u a) (v a) - S a * (v a - u a) / (a : ℝ)| ≤
        |pairCount Y N a (u a) (v a)| + |S a * (v a - u a) / (a : ℝ)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (pairCount Y N a (u a) (v a)) (-(S a * (v a - u a) / (a : ℝ)))
    rw [abs_of_nonneg hpc_nonneg] at htri
    linarith
  calc ∑ a ∈ s, |pairCount Y N a (u a) (v a) - S a * (v a - u a) / (a : ℝ)|
      ≤ ∑ _a ∈ s, (3 * (Real.log Y) ^ 2 + 2 * M) := sum_le_sum hterm
    _ = (s.card : ℝ) * (3 * (Real.log Y) ^ 2 + 2 * M) := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem power_absorbed_by_log_error (A r : ℝ) (hr : r < 1) :
    ∀ᶠ x : ℝ in Filter.atTop, x ^ r ≤ x * Real.log x ^ (-A) := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop A (sub_pos.mpr hr)).bound
    (show (0 : ℝ) < 1 by norm_num), Filter.eventually_gt_atTop (1 : ℝ)] with x h hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hp : Real.log x ^ A ≤ x ^ (1 - r) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using h
  rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hl A)]
  calc
    _ ≤ x ^ r * x ^ (1 - r) := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [← Real.rpow_add hx0, show r + (1 - r) = 1 by ring, Real.rpow_one]

private theorem log_sq_eventually (r d : ℝ) (hr : 0 < r) (hd : 0 < d) :
    ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ 2 ≤ d * x ^ r := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 hr).bound hd,
    Filter.eventually_ge_atTop (1 : ℝ)] with x hx h1
  simpa only [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log x)),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) _)] using hx

private theorem eventually_theta_power
    (hEstimate : ∀ y : ℝ, (73.2 : ℝ) ≤ y → |theta y - y| ≤
      Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) + Real.log 4 * Real.sqrt y +
      2 * y ^ (1 / 3 : ℝ) * Real.log y) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ y : ℝ, T ≤ y → |theta y - y| ≤ y ^ (3 / 4 : ℝ) := by
  have hlog := log_sq_eventually (1 / 4) (1 / 10) (by norm_num) (by norm_num)
  have ht : ∀ᶠ y : ℝ in Filter.atTop, (73.2 : ℝ) ≤ y ∧ |theta y - y| ≤ y ^ (3 / 4 : ℝ) := by
    filter_upwards [hlog, Filter.eventually_ge_atTop (73.2 : ℝ),
      Filter.eventually_ge_atTop (Real.exp 1)] with y hpow h73 hexp
    have h1 : 1 ≤ y := by linarith
    have hy : 0 < y := by linarith
    have hL : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy).mpr hexp
    have hL2 : 1 ≤ (Real.log y) ^ 2 := by nlinarith
    have hLy : Real.log y ≤ (Real.log y) ^ 2 := by nlinarith
    have hlog4 : Real.log 4 ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      norm_num at h
      exact h
    have h13 : y ^ (1 / 3 : ℝ) ≤ Real.sqrt y := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have hpi : (1 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    let J := Real.sqrt y * (Real.log y) ^ 2
    have hb₁ : J / (8 * Real.pi) ≤ J := div_le_self (by dsimp [J]; positivity) hpi
    have hb₂ : Real.log 4 * Real.sqrt y ≤ 3 * J := by
      exact mul_le_mul hlog4 (show Real.sqrt y ≤ J by
        dsimp [J]; exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hL2)
        (Real.sqrt_nonneg _) (by norm_num)
    have hb₃ : 2 * y ^ (1 / 3 : ℝ) * Real.log y ≤ 2 * J := by
      dsimp [J]
      calc
        _ = 2 * (y ^ (1 / 3 : ℝ) * Real.log y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul h13 hLy (by linarith) (Real.sqrt_nonneg _)) (by norm_num)
    refine ⟨h73, (hEstimate y h73).trans ?_⟩
    have hle : 6 * J ≤ y ^ (3 / 4 : ℝ) := by
      calc
        _ ≤ 10 * J := mul_le_mul_of_nonneg_right (by norm_num) (by dsimp [J]; positivity)
        _ ≤ Real.sqrt y * y ^ (1 / 4 : ℝ) := by
          dsimp [J]
          calc
            _ = Real.sqrt y * (10 * (Real.log y) ^ 2) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
    dsimp [J] at hb₁ hb₂ hb₃ hle
    linarith
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ht
  exact ⟨max 1 T, le_max_left _ _, fun y hy => (hT y ((le_max_right _ _).trans hy)).2⟩

private theorem theta_input (y : ℝ) (hy : (73.2 : ℝ) ≤ y) : |theta y - y| ≤
    Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) + Real.log 4 * Real.sqrt y +
      2 * y ^ (1 / 3 : ℝ) * Real.log y := by
  have hz (z : ℂ) (hz : 1 / 2 < z.re) (hz₁ : z ≠ 1) : riemannZeta z ≠ 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      (LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) z hz (Or.inr hz₁))
  let ψ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n
  have hψ : |ψ - y| ≤ Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) :=
    Conjectures.Goldbach.RhSchoenfeldPsi hz y hy
  have hpow := Conjectures.Goldbach.ExplicitPsiSubTheta y (by linarith)
  change 0 ≤ ψ - theta y ∧ ψ - theta y ≤ Real.log 4 * Real.sqrt y + 2 * y ^ (1 / 3 : ℝ) * Real.log y at hpow
  have hgap : |theta y - ψ| ≤ Real.log 4 * Real.sqrt y + 2 * y ^ (1 / 3 : ℝ) * Real.log y := by
    rw [abs_of_nonpos (show theta y - ψ ≤ 0 by linarith [hpow.1])]
    linarith only [hpow.2]
  exact (abs_sub_le (theta y) ψ y).trans (by linarith only [hgap, hψ])

private theorem local_prime_factor_bound (p : ℕ) :
    0 ≤ (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ∧
    (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤ 2 := by
  split_ifs with hp
  · have hp' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    refine ⟨div_nonneg (by linarith) (by linarith), (div_le_iff₀ (by linarith)).mpr ?_⟩
    linarith
  · norm_num

private theorem factor_product_bound (a k : ℕ) (hc : a.primeFactors.card = k) (S : ℝ) :
    |S * ∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1|
      ≤ |S| * (2 : ℝ) ^ k := by
  rw [abs_mul, abs_of_nonneg (prod_nonneg fun p _ => (local_prime_factor_bound p).1)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∏ _p ∈ a.primeFactors, (2 : ℝ) :=
      prod_le_prod₀ (fun p _ => (local_prime_factor_bound p).1)
        (fun p _ => (local_prime_factor_bound p).2)
    _ = _ := by rw [prod_const, hc]

private theorem twin_tprod_bounds :
    (1 / 2 : ℝ) ≤ (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) ∧
    (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) ≤ 1 := by
  refine ⟨KcLem72Hunt.twin_convergence.2, ?_⟩
  have hprod : HasProd KcLem72Hunt.twin (∏' p : ℕ, KcLem72Hunt.twin p) :=
    KcLem72Hunt.twin_convergence.1.hasProd
  exact le_of_tendsto hprod (Filter.Eventually.of_forall fun s =>
    Finset.prod_le_one₀ (fun p _ => (KcLem72Hunt.twin_unit p).1)
      (fun p _ => (KcLem72Hunt.twin_unit p).2))

private theorem prod_primeFactors_le_divisors (m : ℕ) (hm : m ≠ 0) :
    (∏ p ∈ m.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤
      (m.divisors.card : ℝ) := by
  have h1 : (∏ p ∈ m.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤
      (2 : ℝ) ^ m.primeFactors.card := by
    calc _ ≤ ∏ _p ∈ m.primeFactors, (2 : ℝ) :=
          prod_le_prod₀ (fun p _ => (local_prime_factor_bound p).1)
            (fun p _ => (local_prime_factor_bound p).2)
      _ = (2 : ℝ) ^ m.primeFactors.card := by rw [prod_const]
  have hcard : 2 ^ m.primeFactors.card ≤ m.divisors.card := by
    rw [← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn (fun S : Finset ℕ => ∏ p ∈ S, p) ?_ ?_
    · intro S hS
      have hsub : S ⊆ m.primeFactors := Finset.mem_powerset.mp hS
      refine Nat.mem_divisors.mpr ⟨?_, hm⟩
      exact (Finset.prod_dvd_prod_of_subset S m.primeFactors id hsub).trans
        (Nat.prod_primeFactors_dvd m)
    · intro S hS T hT heq
      have hSp : ∀ p ∈ S, p.Prime := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
      have hTp : ∀ p ∈ T, p.Prime := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
      have eS : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod hSp
      have eT : (∏ p ∈ T, p).primeFactors = T := Nat.primeFactors_prod hTp
      dsimp only at heq
      rw [← eS, ← eT, heq]
  exact h1.trans (by exact_mod_cast hcard)

private theorem ser_abs_le_uniform {x Cτ : ℝ} (_hx : 1 ≤ x) (hCτ : 0 < Cτ)
    (hτ : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ (1 / 32 : ℝ))
    {N : ℤ} (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x) :
    |2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)| ≤
      2 * Cτ * x ^ (1 / 32 : ℝ) := by
  have htw := twin_tprod_bounds
  have htw0 : 0 ≤ ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
    linarith only [htw.1]
  have hp0 : 0 ≤ ∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 :=
    prod_nonneg fun p _ => (local_prime_factor_bound p).1
  rw [abs_of_nonneg (by positivity)]
  have hprod := (prod_primeFactors_le_divisors N.natAbs (Int.natAbs_ne_zero.mpr hN)).trans
    ((hτ N.natAbs).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hNx (by norm_num)) hCτ.le))
  calc 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
      ≤ 2 * 1 * (Cτ * x ^ (1 / 32 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left htw.2 (by norm_num)) hprod hp0 (by norm_num)
    _ = 2 * Cτ * x ^ (1 / 32 : ℝ) := by ring

private theorem family_size {s : Finset ℕ} {x G : ℝ} (hx : 1 ≤ x)
    (hG : 2 * G ≤ Real.log x / 16)
    (hs : s ⊆ Finset.Icc 1 ⌈Real.exp (2 * G)⌉₊) :
    (s.card : ℝ) ≤ 2 * x ^ (1 / 16 : ℝ) ∧ ∀ a ∈ s, 0 < a ∧ (a : ℝ) ≤ 2 * x ^ (1 / 16 : ℝ) := by
  have hE : Real.exp (2 * G) ≤ x ^ (1 / 16 : ℝ) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hx)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hc : (⌈Real.exp (2 * G)⌉₊ : ℝ) ≤ 2 * x ^ (1 / 16 : ℝ) := by
    have he := Nat.ceil_lt_add_one (Real.exp_nonneg (2 * G))
    linarith [Real.one_le_rpow hx (show (0 : ℝ) ≤ 1 / 16 by norm_num)]
  have hcard := card_le_card hs
  rw [Nat.card_Icc] at hcard
  have hcard' : s.card ≤ ⌈Real.exp (2 * G)⌉₊ := by omega
  exact ⟨(show (s.card : ℝ) ≤ ⌈Real.exp (2 * G)⌉₊ from by exact_mod_cast hcard').trans hc,
    fun a ha => ⟨(mem_Icc.mp (hs ha)).1,
      (show (a : ℝ) ≤ ⌈Real.exp (2 * G)⌉₊ from by exact_mod_cast (mem_Icc.mp (hs ha)).2).trans hc⟩⟩

private theorem interval_argumentsX {x T : ℝ} {N : ℤ} {a : ℕ} (hx : 1 ≤ x) (hT : 1 ≤ T)
    (hTx : T ≤ x ^ (1 / 2 : ℝ)) (hNx : (N.natAbs : ℝ) ≤ x / 1000) (ha : 0 < a)
    (haU : (a : ℝ) ≤ 2 * x ^ (1 / 16 : ℝ))
    (hθ : ∀ y : ℝ, T ≤ y → |theta y - y| ≤ y ^ (3 / 4 : ℝ))
    {u v : ℝ} (hu : max (4 * x ^ (3 / 4 : ℝ)) (1000 * (N.natAbs : ℝ)) ≤ u)
    (huv : u ≤ v) (hv : v ≤ x) :
    0 ≤ (u - N) / a ∧ (v - N) / a ≤ x + N.natAbs ∧
    |theta ((u - N) / a) - (u - N) / a| ≤ 2 * x ^ (3 / 4 : ℝ) ∧
    |theta ((v - N) / a) - (v - N) / a| ≤ 2 * x ^ (3 / 4 : ℝ) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by linarith
  have habs : |(N : ℝ)| = N.natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hN_hi : (N : ℝ) ≤ N.natAbs := by rw [← habs]; exact le_abs_self _
  have hN_lo : -(N : ℝ) ≤ N.natAbs := by rw [← habs]; exact neg_le_abs _
  have hu1 : 4 * x ^ (3 / 4 : ℝ) ≤ u := (le_max_left _ _).trans hu
  have hu2 : 1000 * (N.natAbs : ℝ) ≤ u := (le_max_right _ _).trans hu
  have hTlo : T ≤ (u - (N : ℝ)) / (a : ℝ) := by
    apply (le_div_iff₀ ha0).mpr
    calc
      T * (a : ℝ) ≤ x ^ (1 / 2 : ℝ) * (2 * x ^ (1 / 16 : ℝ)) :=
        mul_le_mul hTx haU ha0.le (by positivity)
      _ = 2 * x ^ (9 / 16 : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hx0, show (1 / 2 : ℝ) + 1 / 16 = 9 / 16 by norm_num]
      _ ≤ 2 * x ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by norm_num)
      _ ≤ u - (N : ℝ) := by linarith
  have hd : (u - (N : ℝ)) / (a : ℝ) ≤ (v - (N : ℝ)) / (a : ℝ) :=
    div_le_div_of_nonneg_right (sub_le_sub_right huv _) ha0.le
  have hhi : (v - (N : ℝ)) / (a : ℝ) ≤ x + (N.natAbs : ℝ) := by
    apply (div_le_iff₀ ha0).mpr
    exact (show v - (N : ℝ) ≤ x + (N.natAbs : ℝ) by linarith).trans
      (le_mul_of_one_le_right (by positivity) ha1)
  have hbnd : (x + (N.natAbs : ℝ)) ^ (3 / 4 : ℝ) ≤ 2 * x ^ (3 / 4 : ℝ) := by
    calc
      (x + (N.natAbs : ℝ)) ^ (3 / 4 : ℝ) ≤ (2 * x) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (3 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 2 * x ^ (3 / 4 : ℝ) := by
        have h2 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
          simpa only [Real.rpow_one] using
            (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
              (show (3 / 4 : ℝ) ≤ 1 by norm_num))
        exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
  have ht0 : 0 ≤ T := by linarith
  refine ⟨ht0.trans hTlo, hhi, (hθ _ hTlo).trans ?_, (hθ _ (hTlo.trans hd)).trans ?_⟩
  · exact (Real.rpow_le_rpow (ht0.trans hTlo) (hd.trans hhi) (by norm_num)).trans hbnd
  · exact (Real.rpow_le_rpow ((ht0.trans hTlo).trans hd) hhi (by norm_num)).trans hbnd

private theorem log_scale_budget {x Y L S e A C : ℝ} (hx : 0 ≤ x) (hL : 1 ≤ L)
    (hS : 0 ≤ S) (hC : 0 ≤ C) (hlogY : Real.log Y ≤ 2 * L) :
    Real.log Y * (C * (S * x * L ^ (e - 1) * Real.log L + x * L ^ (-(A + 1)))) ≤
      2 * C * (S * x * L ^ e * Real.log L + x * L ^ (-A)) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hlogL := Real.log_nonneg hL
  have hpow (z : ℝ) : L * L ^ z = L ^ (1 + z) := by
    rw [Real.rpow_add hL0, Real.rpow_one]
  calc
    _ ≤ (2 * L) * (C * (S * x * L ^ (e - 1) * Real.log L + x * L ^ (-(A + 1)))) :=
      mul_le_mul_of_nonneg_right hlogY (by positivity)
    _ = (2 * C) * (S * x * (L * L ^ (e - 1)) * Real.log L + x * (L * L ^ (-(A + 1)))) := by ring
    _ = _ := by
      rw [hpow, hpow, show (1 : ℝ) + (e - 1) = e by ring, show (1 : ℝ) + (-(A + 1)) = -A by ring]

private theorem auxiliary_error_budget {x Y n M : ℝ} (hx : 1 ≤ x) (hY : 1 ≤ Y)
    (hL : 1 ≤ Real.log x) (hlogY : Real.log Y ≤ 2 * Real.log x)
    (hL2 : (Real.log x) ^ 2 ≤ x ^ (1 / 16 : ℝ))
    (hn0 : 0 ≤ n) (hn : n ≤ 2 * x ^ (1 / 16 : ℝ)) (hM : 0 ≤ M) :
    2 * (n * (M * (Real.log Y + 2 * (2 * x ^ (3 / 4 : ℝ))))) +
      n * (((⌊4 * x ^ (3 / 4 : ℝ)⌋₊ : ℝ) + 1) * (Real.log Y) ^ 2 + M * (4 * x ^ (3 / 4 : ℝ)))
      ≤ (40 + 32 * M) * x ^ (7 / 8 : ℝ) := by
  let X := x ^ (1 / 16 : ℝ)
  let V := x ^ (3 / 4 : ℝ)
  have hX : 1 ≤ X := Real.one_le_rpow hx (by norm_num)
  have hV : 1 ≤ V := Real.one_le_rpow hx (by norm_num)
  have hXV : X ≤ V := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  have hL_le : Real.log x ≤ X := by
    exact (show Real.log x ≤ (Real.log x) ^ 2 by nlinarith).trans hL2
  have hlog : Real.log Y ≤ 2 * V := by linarith
  have hlog0 := Real.log_nonneg hY
  have hlogSq : (Real.log Y) ^ 2 ≤ 4 * X := by
    calc
      _ ≤ (2 * Real.log x) ^ 2 := pow_le_pow_left₀ hlog0 hlogY _
      _ = 4 * (Real.log x) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL2 (by norm_num)
  have hceil : (⌊4 * V⌋₊ : ℝ) + 1 ≤ 5 * V := by
    linarith [Nat.floor_le (show 0 ≤ 4 * V by positivity)]
  have hshort : ((⌊4 * V⌋₊ : ℝ) + 1) * (Real.log Y) ^ 2 ≤ 20 * (V * X) := by
    calc
      _ ≤ (5 * V) * (4 * X) := mul_le_mul hceil hlogSq (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hvx : V ≤ V * X := le_mul_of_one_le_right hV0 hX
  have ht : M * (Real.log Y + 2 * (2 * V)) ≤ (6 * M) * (V * X) := by
    calc
      _ ≤ M * (6 * V) := mul_le_mul_of_nonneg_left (by linarith) hM
      _ = (6 * M) * V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hvx (by positivity)
  have hm : M * (4 * V) ≤ (4 * M) * (V * X) := by
    rw [← mul_assoc, mul_comm M 4]
    exact mul_le_mul_of_nonneg_left hvx (by positivity)
  have hId : X * (V * X) = x ^ (7 / 8 : ℝ) := by
    dsimp [X, V]
    rw [← Real.rpow_add (zero_lt_one.trans_le hx), ← Real.rpow_add (zero_lt_one.trans_le hx)]
    congr 1; norm_num
  change 2 * (n * (M * (Real.log Y + 2 * (2 * V)))) +
    n * (((⌊4 * V⌋₊ : ℝ) + 1) * (Real.log Y) ^ 2 + M * (4 * V)) ≤ _
  calc
    _ ≤ 2 * (n * ((6 * M) * (V * X))) + n * (20 * (V * X) + (4 * M) * (V * X)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hn0) (by norm_num))
        (mul_le_mul_of_nonneg_left (add_le_add hshort hm) hn0)
    _ = n * ((20 + 16 * M) * (V * X)) := by ring
    _ ≤ (2 * X) * ((20 + 16 * M) * (V * X)) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (40 + 32 * M) * (X * (V * X)) := by ring
    _ = _ := by rw [hId]

private theorem eventually_parametersX (k : ℕ) {θ : ℝ} (hθ : θ ≤ 1 / 2) (T Kaux A : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      3 ≤ x ∧ 1 ≤ Real.log x ∧ 2 * (k : ℝ) * (Real.log x) ^ θ ≤ Real.log x / 16 ∧
      (Real.log x) ^ 2 ≤ x ^ (1 / 16 : ℝ) ∧ 6 ≤ x ^ (1 / 4 : ℝ) ∧
      T ≤ x ^ (1 / 2 : ℝ) ∧ Kaux * x ^ (29 / 32 : ℝ) ≤ x * (Real.log x) ^ (-A) := by
  have hg : ∀ᶠ x : ℝ in Filter.atTop, max 1 ((32 * (k : ℝ)) ^ 2) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop _)
  have hq : ∀ᶠ x : ℝ in Filter.atTop, 6 ≤ x ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually (Filter.eventually_ge_atTop _)
  have hh : ∀ᶠ x : ℝ in Filter.atTop, T ≤ x ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually (Filter.eventually_ge_atTop _)
  have hK : ∀ᶠ x : ℝ in Filter.atTop, Kaux ≤ x ^ (1 / 32 : ℝ) :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 32 by norm_num)).eventually (Filter.eventually_ge_atTop _)
  filter_upwards [Filter.eventually_ge_atTop (3 : ℝ), hg,
    log_sq_eventually (1 / 16) 1 (by norm_num) (by norm_num), hq, hh, hK,
    power_absorbed_by_log_error A (15 / 16) (by norm_num)]
    with x hx hL hL2 hquarter hhalf hK' htail
  have h1 := (le_max_left _ _).trans hL
  have hk2 := (le_max_right _ _).trans hL
  have hkS : 32 * (k : ℝ) ≤ Real.sqrt (Real.log x) := Real.le_sqrt_of_sq_le hk2
  have hs : (Real.log x) ^ θ ≤ Real.sqrt (Real.log x) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1 hθ
  refine ⟨hx, h1, ?_, by simpa only [one_mul] using hL2, hquarter, hhalf, ?_⟩
  · calc
      _ ≤ 2 * (k : ℝ) * Real.sqrt (Real.log x) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (32 * (k : ℝ)) * Real.sqrt (Real.log x) / 16 := by ring
      _ ≤ Real.sqrt (Real.log x) * Real.sqrt (Real.log x) / 16 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkS (Real.sqrt_nonneg _)) (by norm_num)
      _ = _ := by rw [← pow_two, Real.sq_sqrt (by linarith)]
  · calc Kaux * x ^ (29 / 32 : ℝ)
        ≤ x ^ (1 / 32 : ℝ) * x ^ (29 / 32 : ℝ) :=
          mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg (by linarith) _)
      _ = x ^ (15 / 16 : ℝ) := by
          rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
      _ ≤ x * (Real.log x) ^ (-A) := htail

private theorem squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hpp : p.Prime := hs p (mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hpp (hs q (mem_insert_of_mem hq))).mpr fun h => hp (h ▸ hq)
    exact (Nat.squarefree_mul hcop).mpr ⟨hpp.squarefree, ih fun q hq => hs q (mem_insert_of_mem hq)⟩

private theorem prod_primeFactors_eq_of_squarefree {a : ℕ} (ha : Squarefree a) :
    ∏ p ∈ a.primeFactors, p = a := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hfac : ∀ p ∈ a.primeFactors, a.factorization p = 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have h1 : 1 ≤ a.factorization p :=
      (hpp.dvd_iff_one_le_factorization ha0).mp (Nat.dvd_of_mem_primeFactors hp)
    have h2 : a.factorization p ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ a.factorization p := by omega
      have hdvd : p ^ 2 ∣ a := (hpp.pow_dvd_iff_le_factorization ha0).mpr hge2
      rw [pow_two] at hdvd
      exact hpp.ne_one (Nat.isUnit_iff.mp (ha p hdvd))
    omega
  calc ∏ p ∈ a.primeFactors, p
      = ∏ p ∈ a.primeFactors, p ^ (a.factorization p) :=
        Finset.prod_congr rfl fun p hp => by rw [hfac p hp, pow_one]
    _ = a.factorization.prod (· ^ ·) := by
        rw [Finsupp.prod, Nat.support_factorization]
    _ = a := Nat.prod_factorization_pow_eq_self ha0

private theorem multiplier_massX {k : ℕ} (hk : 1 ≤ k) :
    ∃ C_m : ℝ, 0 < C_m ∧ ∃ x_m : ℝ, 3 ≤ x_m ∧ ∀ x : ℝ, x_m ≤ x →
      let L := Real.log x;
      let Ser := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
      let Sa := fun (N : ℤ) (a : ℕ) => Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
      ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x →
      ∀ B₀ : ℝ, 1000 ≤ B₀ →
      ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 →
        (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
        let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter
          (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
            (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs));
        let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
          ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
        let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
        (|∑ a ∈ Aset, Sa N a / (a : ℝ) - (Real.log 2) ^ k * Ser N| ≤
            C_m * (Real.log 2) ^ k * Ser N / Real.log L ∧
          (2 : ℝ) ^ (-(k : ℝ)) ≤ ∑ a ∈ Aset, Sa N a / (a : ℝ) ∧
          ∑ a ∈ Aset, Sa N a / (a : ℝ) ≤ 2 * Ser N) := by
  classical
  obtain ⟨D, hD, hband⟩ := KcLem72Hunt.band_bound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set D' : ℝ := D + 4 with hD'def
  have hD' : 0 < D' := by positivity
  refine ⟨(k : ℝ) * 2 ^ k * D' / (Real.log 2) ^ k,
    div_pos (mul_pos (mul_pos hk0 (by positivity)) hD') (pow_pos hlog2 k),
    Real.exp (Real.exp (6 * D' + 100)), ?_, ?_⟩
  · have h1 := Real.add_one_le_exp (Real.exp (6 * D' + 100))
    have h2 := Real.add_one_le_exp (6 * D' + 100)
    linarith
  intro x hx L Ser Sa N hN hNx B₀ hB₀ lam hlam1 hstep P inA Aset
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hLA : Real.exp (6 * D' + 100) ≤ L := by
    rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hx0]; exact hx
  have hL10 : 10 ≤ L := by
    have := Real.add_one_le_exp (6 * D' + 100); linarith
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlL : 6 * D' + 100 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; exact hLA
  have hlL0 : 0 < Real.log L := by linarith
  have he1 : D' / Real.log L ≤ 1 / 6 := by rw [div_le_iff₀ hlL0]; linarith
  have hS1 : 1 ≤ Ser N := by
    have hT := KcLem72Hunt.twin_convergence.2
    unfold KcLem72Hunt.twin at hT
    have hf : 1 ≤ ∏ p ∈ N.natAbs.primeFactors,
        (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
      apply Finset.one_le_prod₀
      intro p _
      split_ifs with h
      · have hh : 2 < (p : ℝ) := by exact_mod_cast h
        rw [le_div_iff₀ (by linarith)]; linarith
      · exact le_rfl
    have hm := mul_le_mul hT hf (by norm_num) (by linarith)
    simp only [Ser]
    linarith only [hm]
  have hlam1_ge : 1000 * Real.log L ≤ lam 1 :=
    (mul_le_mul_of_nonneg_right hB₀ hlL0.le).trans hlam1
  have hlam_ge : ∀ i : ℕ, 1 ≤ i → i ≤ k → lam 1 ≤ lam i := by
    intro i hi1 hik
    induction i with
    | zero => omega
    | succ j ih =>
      by_cases hj : j = 0
      · subst hj; exact le_rfl
      · have := ih (by omega) (by omega)
        have hs := hstep j (by omega) (by omega)
        linarith
  have hlam_mono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ k → lam i ≤ lam j := by
    intro i j hi hij hjk
    induction j with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hm := ih (by omega) (by omega)
        have h1m := hlam_ge m (by omega) (by omega)
        have hs := hstep m (by omega) (by omega)
        linarith
  have hlam_gap : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ k → 2 * lam i < lam j := by
    intro i j hi hij hjk
    have h1 := hstep i hi (by omega)
    have h2 := hlam_mono (i + 1) j (by omega) (by omega) hjk
    have h3 := hlam_ge i hi (by omega)
    linarith
  have hmemP : ∀ (i : Fin k) (p : ℕ), p ∈ P i ↔
      Nat.Prime p ∧ Real.exp (lam ((i : ℕ) + 1)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (p ∣ N.natAbs) := by
    intro i p
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · exact And.right
    · intro h
      refine ⟨⟨h.1.one_le, ?_⟩, h⟩
      have hle : Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp (2 * lam k) :=
        Real.exp_le_exp.mpr (by linarith [hlam_mono ((i : ℕ) + 1) k (by omega) (by omega) le_rfl])
      exact Nat.cast_le.mp ((h.2.2.1.trans hle).trans (Nat.le_ceil _))
  have hprime : ∀ i, ∀ p ∈ P i, p.Prime := fun i p hp => ((hmemP i p).mp hp).1
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi := (hmemP i p).mp hpi
    have hj := (hmemP j p).mp hpj
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ (j : ℕ)) with hlt | hlt
    · have hg := Real.exp_lt_exp.mpr (hlam_gap ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega) (by omega))
      linarith [hi.2.2.1, hj.2.1]
    · have hg := Real.exp_lt_exp.mpr (hlam_gap ((j : ℕ) + 1) ((i : ℕ) + 1) (by omega) (by omega) (by omega))
      linarith [hj.2.2.1, hi.2.1]
  have hsum_fin : (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) = 2 * ∑ i ∈ Finset.Icc 1 k, lam i := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij (fun i : Fin k => (i : ℕ) + 1)
      (fun i _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun i _ j _ h => by dsimp only at h; exact Fin.ext (by omega))
      (fun n hn => ⟨⟨n - 1, by have := Finset.mem_Icc.mp hn; omega⟩,
        Finset.mem_univ _, by dsimp only; have := Finset.mem_Icc.mp hn; omega⟩)
      (fun _ _ => rfl)
  have hAset : Aset = (Fintype.piFinset P).image (fun f => ∏ i, f i) := by
    ext a
    simp only [Aset, inA, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Fintype.mem_piFinset]
    constructor
    · rintro ⟨_, hsq, hcard, hfilt⟩
      have hex : ∀ i : Fin k, ∃ p, a.primeFactors.filter (fun ℓ => ℓ ∈ P i) = {p} :=
        fun i => Finset.card_eq_one.mp (hfilt i)
      choose f hf using hex
      have hfmem : ∀ i : Fin k, f i ∈ a.primeFactors ∧ f i ∈ P i := fun i => by
        have : f i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i) := by rw [hf i]; exact mem_singleton_self _
        exact Finset.mem_filter.mp this
      have hinj : Function.Injective f := KcLem72Hunt.pi_injective P hdisj f (fun i => (hfmem i).2)
      have hsub : Finset.univ.image f ⊆ a.primeFactors := by
        intro p hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact (hfmem i).1
      have heqpf : Finset.univ.image f = a.primeFactors := by
        refine Finset.eq_of_subset_of_card_le hsub ?_
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard]
      refine ⟨f, fun i => (hfmem i).2, ?_⟩
      calc ∏ i, f i = ∏ p ∈ Finset.univ.image f, p :=
            (Finset.prod_image (f := fun p : ℕ => p) fun x _ y _ h => hinj h).symm
        _ = ∏ p ∈ a.primeFactors, p := by rw [heqpf]
        _ = a := prod_primeFactors_eq_of_squarefree hsq
    · rintro ⟨f, hf, rfl⟩
      have hinj : Function.Injective f := KcLem72Hunt.pi_injective P hdisj f hf
      have hpf : (∏ i, f i).primeFactors = Finset.univ.image f :=
        KcLem72Hunt.primeFactors_prod_fin f hinj (fun i => hprime i _ (hf i))
      have hsq : Squarefree (∏ i, f i) := by
        rw [show (∏ i, f i) = ∏ p ∈ Finset.univ.image f, p from
          (Finset.prod_image (f := fun p : ℕ => p) fun x _ y _ h => hinj h).symm]
        refine squarefree_prod_primes fun p hp => ?_
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact hprime i _ (hf i)
      have h1le : 1 ≤ ∏ i, f i :=
        Finset.one_le_prod fun i _ => (hprime i _ (hf i)).one_le
      have hle_ub : ((∏ i, f i : ℕ) : ℝ) ≤ Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) := by
        rw [Nat.cast_prod, ← hsum_fin, Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
          (fun i _ => ((hmemP i (f i)).mp (hf i)).2.2.1)
      refine ⟨⟨h1le, Nat.cast_le.mp (hle_ub.trans (Nat.le_ceil _))⟩, hsq, ?_, ?_⟩
      · rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      · intro i
        have hfeq : (∏ j, f j).primeFactors.filter (fun ℓ => ℓ ∈ P i) = {f i} := by
          ext p
          rw [hpf, Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨j, _, rfl⟩, hpPi⟩
            by_cases hji : j = i
            · rw [hji]
            · exfalso; exact Finset.disjoint_left.mp (hdisj j i hji) (hf j) hpPi
          · rintro rfl
            exact ⟨⟨i, Finset.mem_univ i, rfl⟩, hf i⟩
        rw [hfeq, Finset.card_singleton]
  have hpf2 : ∀ a ∈ (Fintype.piFinset P).image (fun f => ∏ i, f i), ∀ p ∈ a.primeFactors, 2 < p := by
    intro a ha p hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    have hf' := Fintype.mem_piFinset.mp hf
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hpd
    have hfi := (hmemP i (f i)).mp (hf' i)
    have heq : p = f i := (Nat.prime_dvd_prime_iff_eq hpp hfi.1).mp hi
    have h2 : (2 : ℝ) < Real.exp (lam ((i : ℕ) + 1)) := by
      have h1 := Real.add_one_le_exp (lam ((i : ℕ) + 1))
      have h2 := hlam_ge ((i : ℕ) + 1) (by omega) (by omega)
      linarith
    have h2p : (2 : ℝ) < p := by rw [heq]; linarith [hfi.2.1]
    exact_mod_cast h2p
  have hsumeq : ∑ a ∈ Aset, Sa N a / (a : ℝ) = Ser N * ∏ i : Fin k,
      ∑ p ∈ P i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    rw [hAset]
    have h1 : ∀ a ∈ (Fintype.piFinset P).image (fun f => ∏ i, f i),
        Sa N a / (a : ℝ) = Ser N * ((1 / (a : ℝ)) *
          ∏ p ∈ a.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
      intro a ha
      have hc : ∏ p ∈ a.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
          ∏ p ∈ a.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
        Finset.prod_congr rfl fun p hp => ite_eq_left (hpf2 a ha p hp)
      simp only [Sa]; rw [hc]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, KcLem72Hunt.sum_image_prod P hprime hdisj]
  have hcard_pf : (N.natAbs.primeFactors.card : ℝ) ≤ 2 * L := by
    have h2pow : 2 ^ N.natAbs.primeFactors.card ≤ N.natAbs := by
      have hle1 : ∏ p ∈ N.natAbs.primeFactors, p ≤ N.natAbs :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)) (Nat.prod_primeFactors_dvd N.natAbs)
      have hle2 : 2 ^ N.natAbs.primeFactors.card ≤ ∏ p ∈ N.natAbs.primeFactors, p := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      exact hle2.trans hle1
    have h2r : (2 : ℝ) ^ N.natAbs.primeFactors.card ≤ x := le_trans (by exact_mod_cast h2pow) hNx
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ N.natAbs.primeFactors.card) h2r
    rw [Real.log_pow] at hlog
    change (N.natAbs.primeFactors.card : ℝ) * Real.log 2 ≤ L at hlog
    have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [hlog, hlog2_lo, Nat.cast_nonneg (α := ℝ) N.natAbs.primeFactors.card]
  have hσ : ∀ i : Fin k,
      |(∑ p ∈ P i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) - Real.log 2| ≤
        D' / Real.log L := by
    intro i
    set y : ℝ := Real.exp (lam ((i : ℕ) + 1)) with hydef
    have hli : 1000 * Real.log L ≤ lam ((i : ℕ) + 1) :=
      hlam1_ge.trans (hlam_ge ((i : ℕ) + 1) (by omega) (by omega))
    have hy4 : 4 ≤ y := by
      have h1 := Real.add_one_le_exp (lam ((i : ℕ) + 1))
      rw [hydef]; linarith
    have hyL3 : L ^ 3 ≤ y := by
      have h1 : Real.exp (3 * Real.log L) = L ^ 3 := by
        rw [show (3 : ℝ) * Real.log L = ((3 : ℕ) : ℝ) * Real.log L by norm_num,
          Real.exp_nat_mul, Real.exp_log hL0]
      rw [← h1, hydef]
      exact Real.exp_le_exp.mpr (by linarith)
    have hysq : y ^ 2 = Real.exp (2 * lam ((i : ℕ) + 1)) := by
      rw [hydef, ← Real.exp_nat_mul]; push_cast; rfl
    set Pfull : Finset ℕ := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter
      (fun ℓ => Nat.Prime ℓ ∧ y < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ y ^ 2)
    have hmemFull : ∀ p : ℕ, p ∈ Pfull ↔ Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y ^ 2 := by
      intro p
      simp only [Pfull, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · exact And.right
      · intro h
        refine ⟨⟨h.1.one_le, ?_⟩, h⟩
        have hle : y ^ 2 ≤ Real.exp (2 * lam k) := by
          rw [hysq]
          exact Real.exp_le_exp.mpr (by linarith [hlam_mono ((i : ℕ) + 1) k (by omega) (by omega) le_rfl])
        exact Nat.cast_le.mp ((h.2.2.trans hle).trans (Nat.le_ceil _))
    have hsubP : P i ⊆ Pfull := by
      intro p hp
      have h := (hmemP i p).mp hp
      exact (hmemFull p).mpr ⟨h.1, h.2.1, by rw [hysq]; exact h.2.2.1⟩
    have hdiff_sub : Pfull \ P i ⊆ N.natAbs.primeFactors := by
      intro p hp
      obtain ⟨hf, hnp⟩ := Finset.mem_sdiff.mp hp
      have h := (hmemFull p).mp hf
      have hdvd : p ∣ N.natAbs := by
        by_contra hnd
        exact hnp ((hmemP i p).mpr ⟨h.1, h.2.1, by rw [← hysq]; exact h.2.2, hnd⟩)
      exact Nat.mem_primeFactors.mpr ⟨h.1, hdvd, Int.natAbs_ne_zero.mpr hN⟩
    have hband_i : |(∑ p ∈ Pfull, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) - Real.log 2| ≤
        D / Real.log L := by
      have hb := hband y hy4 Pfull hmemFull
      rw [hydef, Real.log_exp] at hb
      exact hb.trans (div_le_div_of_nonneg_left hD.le hlL0 (by linarith))
    have hrem : 0 ≤ ∑ p ∈ Pfull \ P i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) ∧
        ∑ p ∈ Pfull \ P i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 4 / Real.log L := by
      have hpt : ∀ p ∈ Pfull \ P i,
          0 ≤ (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) ∧
          (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 2 / L ^ 3 := by
        intro p hp
        have h := (hmemFull p).mp (Finset.mem_sdiff.mp hp).1
        have hp4 : 4 < (p : ℝ) := lt_of_le_of_lt hy4 h.2.1
        have hp1 : 0 ≤ (p : ℝ) - 1 := by linarith only [hp4]
        have hp2 : 0 ≤ (p : ℝ) - 2 := by linarith only [hp4]
        have hfac : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := by
          rw [div_le_iff₀ (by linarith only [hp4])]; linarith only [hp4]
        have hinv : 1 / (p : ℝ) ≤ 1 / L ^ 3 :=
          one_div_le_one_div_of_le (by positivity) (hyL3.trans h.2.1.le)
        refine ⟨by positivity, ?_⟩
        calc (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))
            ≤ (1 / L ^ 3) * 2 := mul_le_mul hinv hfac (div_nonneg hp1 hp2) (by positivity)
          _ = 2 / L ^ 3 := by ring
      refine ⟨Finset.sum_nonneg fun p hp => (hpt p hp).1, ?_⟩
      calc ∑ p ∈ Pfull \ P i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))
          ≤ ∑ _p ∈ Pfull \ P i, (2 / L ^ 3) := Finset.sum_le_sum fun p hp => (hpt p hp).2
        _ = ((Pfull \ P i).card : ℝ) * (2 / L ^ 3) := by simp
        _ ≤ (2 * L) * (2 / L ^ 3) := by
            have hcle : ((Pfull \ P i).card : ℝ) ≤ 2 * L :=
              (Nat.cast_le.mpr (Finset.card_le_card hdiff_sub)).trans hcard_pf
            exact mul_le_mul_of_nonneg_right hcle (by positivity)
        _ = 4 / L ^ 2 := by field_simp; ring
        _ ≤ 4 / Real.log L := by
            apply div_le_div_of_nonneg_left (by norm_num) hlL0
            have hlogL_le : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith only [hL1])
            nlinarith only [hlogL_le, hL1]
    have hsplit : ∑ p ∈ P i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) =
        (∑ p ∈ Pfull, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) -
        ∑ p ∈ Pfull \ P i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      have := Finset.sum_sdiff hsubP (f := fun p : ℕ => (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)))
      linarith
    rw [hsplit]
    have hD'div : D' / Real.log L = D / Real.log L + 4 / Real.log L := by rw [hD'def]; ring
    rw [hD'div]
    rw [abs_le] at hband_i ⊢
    constructor <;> linarith [hband_i.1, hband_i.2, hrem.1, hrem.2]
  have ht := KcLem72Hunt.tail_bounds hk
    (fun i : Fin k => ∑ p ∈ P i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)))
    (Ser N) D' (Real.log L) hS1 hD' hlL0 he1 hσ
  rw [hsumeq]
  exact ⟨ht.1, ht.2⟩

set_option maxHeartbeats 400000 in
theorem assembled_cor149
    (hWeighted : (let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ; 
∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 5 / 6 ≤ ζ → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E →
    let F := E + 4 * C - 2 * ζ;
    F > 0 →
    ∀ k : ℕ, 1 ≤ k →
      2 * F < ι * (k : ℝ) → F + ϱ < ι * (k : ℝ) →
        let δ := 1 / 20;
      let t := F + min 1 ((1 / 2) * min ((1 / 2) * (ι * (k : ℝ)) - F) (ι * (k : ℝ) - ϱ - F));
      let A₀ := t + 1;
      let c₀ := 2 * (k : ℝ) + 3 * A₀ + 1;
      let Es := E + 9 * A₀ + 1;
      let D₁ := (Es + 2 * A₀ + 4 * C + 3) / 2;
        let B₀ := max (max (50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A₀ + 3)) (200 * (2 * t + 2 * c₀ + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20))) (1000 * (8 * D₁ + 4 * (k : ℝ) + 5));
      ∀ A : ℝ, 0 < A →
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
          let L := Real.log x;
          let Ser := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          let Sa := fun (N : ℤ) (a : ℕ) => Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x / 1000 → ¬ bad x ζ A₀ N.natAbs →
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
              let Scl := (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3;
            ∀ W : ℝ → ℝ, (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) → (∀ s t : ℝ, s ≤ t → W s ≤ W t) →
              ∀ u v : ℕ → ℝ, (∀ a ∈ Aset, max (4 * x ^ (3 / 4 : ℝ)) (1000 * (N.natAbs : ℝ)) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
                |(∑ a ∈ Aset, ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * W (q : ℝ) else 0) - (∑ a ∈ Aset, Sa N a * ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) then W (q : ℝ) else 0)| ≤ C₀ * (Scl * x * L ^ (3 / 2 - C - E / 2) * Real.log L + x * L ^ (-A)))) :
    (let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ; 
∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 5 / 6 ≤ ζ → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E →
    let F := E + 4 * C - 2 * ζ;
    F > 0 →
    ∀ k : ℕ, 1 ≤ k →
      2 * F < ι * (k : ℝ) → F + ϱ < ι * (k : ℝ) →
        let δ := 1 / 20;
      let t := F + min 1 ((1 / 2) * min ((1 / 2) * (ι * (k : ℝ)) - F) (ι * (k : ℝ) - ϱ - F));
      let A₀ := t + 1;
      let c₀ := 2 * (k : ℝ) + 3 * A₀ + 1;
      let Es := E + 9 * A₀ + 1;
      let D₁ := (Es + 2 * A₀ + 4 * C + 3) / 2;
        let B₀ := max (max (50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A₀ + 3)) (200 * (2 * t + 2 * c₀ + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20))) (1000 * (8 * D₁ + 4 * (k : ℝ) + 5));
      ∀ A : ℝ, 0 < A →
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
          let L := Real.log x;
          let Ser := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          let Sa := fun (N : ℤ) (a : ℕ) => Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          let Rw := fun (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) => ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * Real.log (q : ℝ) else 0;
          ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x / 1000 → ¬ bad x ζ A₀ N.natAbs →
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
              let Scl := (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3;
            (∀ u v : ℕ → ℝ, (∀ a ∈ Aset, 1000 * (N.natAbs : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
              (∑ a ∈ Aset, |Rw x N a (u a) (v a) - Sa N a * (v a - u a) / (a : ℝ)| ≤ C₀ * (Scl * x * L ^ (5 / 2 - C - E / 2) * Real.log L + x * L ^ (-A)))) ∧
            (|∑ a ∈ Aset, Sa N a / (a : ℝ) - (Real.log 2) ^ k * Ser N| ≤ C₀ * (Real.log 2) ^ k * Ser N / Real.log L ∧
             (2 : ℝ) ^ (-(k : ℝ)) ≤ ∑ a ∈ Aset, Sa N a / (a : ℝ) ∧ ∑ a ∈ Aset, Sa N a / (a : ℝ) ≤ 2 * Ser N)) := by
  classical
  intro bad θ₂ ζ ι ϱ hθ₂ hθ₂half hζ₀ hζ₁ hζ56 hi hρ₀ hρ₁ C E hC hE F hF k hk h2F hFϱ δ t A₀ c₀ Es D₁ B₀ A hA
  obtain ⟨Cw, hCw, xw, hxw, hw⟩ := hWeighted θ₂ ζ ι ϱ hθ₂ hθ₂half hζ₀ hζ₁ hζ56
    hi hρ₀ hρ₁ C E hC hE hF k hk h2F hFϱ (A + 1) (by linarith)
  obtain ⟨Cm, hCm, xm, hxm, hmass⟩ := multiplier_massX hk
  obtain ⟨Cτ, hCτ, hτ⟩ := Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (1 / 32) (by norm_num)
  obtain ⟨T, hT, hTheta⟩ := eventually_theta_power theta_input
  let Kaux : ℝ := 40 + 64 * (2 : ℝ) ^ k * Cτ
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (eventually_parametersX k hθ₂half.le T Kaux A)
  have hB₀_ge : 1000 ≤ B₀ := by
    have ht0 : 0 ≤ t := by
      dsimp [t]
      have hm : 0 ≤ min ((1 / 2) * (ι * (k : ℝ)) - F) (ι * (k : ℝ) - ϱ - F) :=
        le_min (by linarith) (by linarith)
      exact add_nonneg hF.le (le_min (by norm_num) (by linarith))
    have hA₀1 : 1 ≤ A₀ := by dsimp [A₀]; linarith
    have hEs0 : 0 ≤ Es := by dsimp [Es]; linarith
    have hD₁0 : 0 ≤ D₁ := by dsimp [D₁]; linarith
    have h1000 : 1000 ≤ 1000 * (8 * D₁ + 4 * (k : ℝ) + 5) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    exact h1000.trans (le_max_right _ _)
  refine ⟨max (4 * Cw + 1) Cm, lt_of_lt_of_le (by linarith) (le_max_left _ _),
    max (max xw xm) x₁, hxw.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro x hx L Ser Sa Rw N hN hEven hNx1000 hnb windows hWindow1 hWindowk hWindowstep P inA Aset Scl
  have hxw' : xw ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hxm' : xm ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx₁' : x₁ ≤ x := (le_max_right _ _).trans hx
  obtain ⟨hx3, hL, hWindowbound, hL2, hquarter, hTx, htail⟩ := hx₁ x hx₁'
  change 1 ≤ L at hL
  change 2 * (k : ℝ) * L ^ θ₂ ≤ L / 16 at hWindowbound
  change L ^ 2 ≤ x ^ (1 / 16 : ℝ) at hL2
  change Kaux * x ^ (29 / 32 : ℝ) ≤ x * L ^ (-A) at htail
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hNx : (N.natAbs : ℝ) ≤ x := by linarith
  refine ⟨?_, ?_⟩
  · -- Part 1: uniform-in-N weighted sum over intervals in [1000 |N|, x]
    intro u v huv
    let Y := x + (N.natAbs : ℝ)
    let b₀ := 4 * x ^ (3 / 4 : ℝ)
    let c := 1000 * (N.natAbs : ℝ)
    let B := Scl * x * L ^ (5 / 2 - C - E / 2) * Real.log L + x * L ^ (-A)
    have hb₀ : 0 ≤ b₀ := by dsimp [b₀]; positivity
    have hc0 : 0 ≤ c := by dsimp [c]; positivity
    have hb₀2 : b₀ + 2 ≤ x := by
      have hp : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
        rw [← Real.rpow_add hx0, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
      have h6 : 6 * x ^ (3 / 4 : ℝ) ≤ x := by
        calc 6 * x ^ (3 / 4 : ℝ) = x ^ (3 / 4 : ℝ) * 6 := mul_comm _ _
          _ ≤ x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hquarter (Real.rpow_nonneg hx0.le _)
          _ = x := hp
      have h1 : 1 ≤ x ^ (3 / 4 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      dsimp [b₀]; linarith
    have hY : 1 < Y := by dsimp [Y]; linarith [Nat.cast_nonneg (α := ℝ) N.natAbs]
    have hlogY : Real.log Y ≤ 2 * L := by
      have hy : Y ≤ x ^ 2 := by dsimp [Y]; nlinarith only [hNx, hx3]
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        (Real.log_le_log (zero_lt_one.trans hY) hy)
    have hsum := sum_window_growth (Real.rpow_nonneg (zero_le_one.trans hL) θ₂)
      windows hWindowk hWindowstep
    have hsum' : 2 * (∑ i ∈ Finset.Icc 1 k, windows i) ≤ Real.log x / 16 := by linarith
    have hs : Aset ⊆ Finset.Icc 1 ⌈Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, windows i)⌉₊ :=
      Finset.filter_subset _ _
    obtain ⟨hcard, ha⟩ := family_size hx1 hsum' hs
    let Mx : ℝ := (2 * Cτ * x ^ (1 / 32 : ℝ)) * (2 : ℝ) ^ k
    have hMx : 0 ≤ Mx := by dsimp [Mx]; positivity
    have hSer_le : |Ser N| ≤ 2 * Cτ * x ^ (1 / 32 : ℝ) :=
      ser_abs_le_uniform hx1 hCτ hτ hN hNx
    have hS : ∀ a ∈ Aset, |Sa N a| ≤ Mx := by
      intro a ha'
      have hacard : a.primeFactors.card = k := (Finset.mem_filter.mp ha').2.2.1
      exact (factor_product_bound a k hacard (Ser N)).trans
        (mul_le_mul_of_nonneg_right hSer_le (by positivity))
    have hstart : 0 ≤ windows 1 :=
      (mul_nonneg (by linarith : (0 : ℝ) ≤ B₀) (Real.log_nonneg hL)).trans hWindow1
    have hWindownonneg (i : ℕ) : 1 ≤ i → i ≤ k → 0 ≤ windows i := by
      induction i with
      | zero => omega
      | succ i ih =>
        intro _ hi'
        by_cases hi0 : i = 0
        · simpa [hi0] using hstart
        · exact (mul_nonneg (by norm_num) (ih (by omega) (by omega))).trans
            (hWindowstep i (by omega) (by omega))
    have hScl : 0 ≤ Scl := by
      dsimp [Scl]
      have hn : 0 ≤ ∑ i ∈ Finset.Icc 1 k, windows i := sum_nonneg fun i hi' =>
        hWindownonneg i (mem_Icc.mp hi').1 (mem_Icc.mp hi').2
      positivity
    have hB0 : 0 ≤ B := by
      dsimp [B]
      have hLogL := Real.log_nonneg hL
      positivity
    have hBtail : x * L ^ (-A) ≤ B := by
      dsimp [B]
      have hLogL := Real.log_nonneg hL
      have hn : 0 ≤ Scl * x * L ^ (5 / 2 - C - E / 2) * Real.log L := by positivity
      linarith
    have haux_to_tail : (40 + 32 * Mx) * x ^ (7 / 8 : ℝ) ≤ B := by
      have hpow1 : x ^ (7 / 8 : ℝ) ≤ x ^ (29 / 32 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have hpow2 : x ^ (1 / 32 : ℝ) * x ^ (7 / 8 : ℝ) = x ^ (29 / 32 : ℝ) := by
        rw [← Real.rpow_add hx0]; congr 1; norm_num
      have h40 : 40 * x ^ (7 / 8 : ℝ) ≤ 40 * x ^ (29 / 32 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow1 (by norm_num)
      have hle : (40 + 32 * Mx) * x ^ (7 / 8 : ℝ) ≤ Kaux * x ^ (29 / 32 : ℝ) := by
        have he1 : (40 + 32 * Mx) * x ^ (7 / 8 : ℝ) =
            40 * x ^ (7 / 8 : ℝ) + 64 * (2 : ℝ) ^ k * Cτ * x ^ (29 / 32 : ℝ) := by
          dsimp only [Mx]
          calc (40 + 32 * (2 * Cτ * x ^ (1 / 32 : ℝ) * (2 : ℝ) ^ k)) * x ^ (7 / 8 : ℝ)
              = 40 * x ^ (7 / 8 : ℝ) + 64 * (2 : ℝ) ^ k * Cτ * (x ^ (1 / 32 : ℝ) * x ^ (7 / 8 : ℝ)) := by ring
            _ = 40 * x ^ (7 / 8 : ℝ) + 64 * (2 : ℝ) ^ k * Cτ * x ^ (29 / 32 : ℝ) := by rw [hpow2]
        have he2 : Kaux * x ^ (29 / 32 : ℝ) =
            40 * x ^ (29 / 32 : ℝ) + 64 * (2 : ℝ) ^ k * Cτ * x ^ (29 / 32 : ℝ) := by
          dsimp only [Kaux]; ring
        linarith only [h40, he1, he2]
      exact hle.trans (htail.trans hBtail)
    have hRw (a : ℕ) (r s : ℝ) : Rw x N a r s = pairCount Y N a r s :=
      primePair_as_window Y N a r s
    suffices hmain1 : ∑ a ∈ Aset, |Rw x N a (u a) (v a) - Sa N a * (v a - u a) / (a : ℝ)| ≤
        (4 * Cw + 1) * B by
      exact hmain1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB0)
    by_cases hcap : c ≤ x - 2
    · have hgap : max b₀ c + 2 ≤ x := by
        rw [← max_add_add_right]; exact max_le hb₀2 (by linarith only [hcap])
      have hscaled : ∀ u' v' : ℕ → ℝ, (∀ a ∈ Aset, max b₀ c ≤ u' a ∧ u' a ≤ v' a ∧ v' a ≤ x) →
          |∑ a ∈ Aset, (pairCount Y N a (u' a) (v' a) -
            Sa N a * pairedTheta Y N a (u' a) (v' a))| ≤ 2 * Cw * B := by
        intro u' v' huv'
        have h := hw x hxw' N hN hEven hNx1000 hnb windows hWindow1 hWindowk hWindowstep
          (windowWeight Y) (windowWeight_bounds hY) (fun _ _ h => windowWeight_mono hY h) u' v' huv'
        change |(∑ a ∈ Aset, weightedPairs Y N a (u' a) (v' a)) -
          ∑ a ∈ Aset, Sa N a * weightedMain Y N a (u' a) (v' a)| ≤
            Cw * (Scl * x * L ^ (3 / 2 - C - E / 2) * Real.log L + x * L ^ (-(A + 1))) at h
        have hsc := scaled_estimate hY N (Sa N) u' v' (fun a ha' => (ha a ha').1) h
        have hB' := log_scale_budget (e := (5 / 2 - C - E / 2 : ℝ)) (A := A)
          hx0.le hL hScl hCw.le hlogY
        rw [show (5 / 2 - C - E / 2 : ℝ) - 1 = 3 / 2 - C - E / 2 by ring] at hB'
        exact hsc.trans hB'
      have haux := auxiliary_error_budget hx1 hY.le hL hlogY hL2
        (Nat.cast_nonneg (α := ℝ) Aset.card) hcard hMx
      have hu := abs_error_of_scaled_estimateX Aset N (Sa N) hY.le hb₀ hc0 hgap
        (fun a ha' => (ha a ha').1) hS
        (fun a ha' _ _ => interval_argumentsX hx1 hT hTx hNx1000 (ha a ha').1 (ha a ha').2 hTheta)
        hscaled u v huv
      calc ∑ a ∈ Aset, |Rw x N a (u a) (v a) - Sa N a * (v a - u a) / (a : ℝ)|
          = ∑ a ∈ Aset, |pairCount Y N a (u a) (v a) - Sa N a * (v a - u a) / (a : ℝ)| := by
            simp only [hRw]
        _ ≤ 2 * (2 * Cw * B + (Aset.card : ℝ) * (Mx * (Real.log Y + 2 * (2 * x ^ (3 / 4 : ℝ))))) +
              (Aset.card : ℝ) * (((⌊b₀⌋₊ : ℝ) + 1) * (Real.log Y) ^ 2 + Mx * b₀) := hu
        _ ≤ 4 * Cw * B + (40 + 32 * Mx) * x ^ (7 / 8 : ℝ) := by dsimp [b₀] at hu ⊢; linarith
        _ ≤ 4 * Cw * B + B := by linarith only [haux_to_tail]
        _ = (4 * Cw + 1) * B := by ring
    · -- Edge case: x - 2 < 1000 |N| <= u a <= v a <= x
      have hshort : ∀ a ∈ Aset, x - 2 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x := fun a ha' =>
        ⟨by linarith [(huv a ha').1], (huv a ha').2.1, (huv a ha').2.2⟩
      have hse := short_window_error Aset N (Sa N) hY.le hx3 hMx
        (fun a ha' => (ha a ha').1) hS hshort
      have hlogSq : (Real.log Y) ^ 2 ≤ 4 * x ^ (1 / 16 : ℝ) := by
        calc (Real.log Y) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg hY.le) hlogY 2
          _ = 4 * L ^ 2 := by ring
          _ ≤ 4 * x ^ (1 / 16 : ℝ) := mul_le_mul_of_nonneg_left hL2 (by norm_num)
      have hx16_ge : 1 ≤ x ^ (1 / 16 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      have hx_le : x ^ (1 / 8 : ℝ) ≤ x ^ (7 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have hx16_sq : x ^ (1 / 16 : ℝ) * x ^ (1 / 16 : ℝ) = x ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hx0]; congr 1; norm_num
      have hbd : (Aset.card : ℝ) * (3 * (Real.log Y) ^ 2 + 2 * Mx) ≤
          (40 + 32 * Mx) * x ^ (7 / 8 : ℝ) := by
        calc (Aset.card : ℝ) * (3 * (Real.log Y) ^ 2 + 2 * Mx)
            ≤ (2 * x ^ (1 / 16 : ℝ)) * (3 * (4 * x ^ (1 / 16 : ℝ)) + 2 * Mx * x ^ (1 / 16 : ℝ)) := by
              refine mul_le_mul hcard ?_ (by positivity) (by positivity)
              have h1 : 3 * (Real.log Y) ^ 2 ≤ 3 * (4 * x ^ (1 / 16 : ℝ)) :=
                mul_le_mul_of_nonneg_left hlogSq (by norm_num)
              have h2 : 2 * Mx ≤ 2 * Mx * x ^ (1 / 16 : ℝ) :=
                le_mul_of_one_le_right (by positivity) hx16_ge
              linarith
          _ = (24 + 4 * Mx) * (x ^ (1 / 16 : ℝ) * x ^ (1 / 16 : ℝ)) := by ring
          _ = (24 + 4 * Mx) * x ^ (1 / 8 : ℝ) := by rw [hx16_sq]
          _ ≤ (40 + 32 * Mx) * x ^ (7 / 8 : ℝ) :=
              mul_le_mul (by linarith) hx_le (Real.rpow_nonneg hx0.le _) (by positivity)
      calc ∑ a ∈ Aset, |Rw x N a (u a) (v a) - Sa N a * (v a - u a) / (a : ℝ)|
          = ∑ a ∈ Aset, |pairCount Y N a (u a) (v a) - Sa N a * (v a - u a) / (a : ℝ)| := by
            simp only [hRw]
        _ ≤ (Aset.card : ℝ) * (3 * (Real.log Y) ^ 2 + 2 * Mx) := hse
        _ ≤ (40 + 32 * Mx) * x ^ (7 / 8 : ℝ) := hbd
        _ ≤ B := haux_to_tail
        _ ≤ (4 * Cw + 1) * B := by nlinarith only [hCw, hB0]
  · -- Part 2: uniform-in-N multiplier mass estimate
    have hm := hmass x hxm' N hN hNx B₀ hB₀_ge windows hWindow1 hWindowstep
    refine ⟨hm.1.trans ?_, hm.2⟩
    have hSer0 : 0 ≤ Ser N := by
      have htw := twin_tprod_bounds
      have htw0 : 0 ≤ ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
        linarith only [htw.1]
      have hp0 : 0 ≤ ∏ p ∈ N.natAbs.primeFactors,
          if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 :=
        prod_nonneg fun p _ => (local_prime_factor_bound p).1
      dsimp [Ser]; positivity
    have hlog2_0 : 0 ≤ (Real.log 2) ^ k := pow_nonneg (Real.log_nonneg (by norm_num)) k
    have hlL0 : 0 ≤ Real.log L := Real.log_nonneg hL
    have hnum : Cm * (Real.log 2) ^ k * Ser N ≤ max (4 * Cw + 1) Cm * (Real.log 2) ^ k * Ser N := by
      have h1 := mul_le_mul_of_nonneg_right (le_max_right (4 * Cw + 1) Cm) hlog2_0
      exact mul_le_mul_of_nonneg_right h1 hSer0
    exact div_le_div_of_nonneg_right hnum hlL0

end KcShiftCor149Proof
