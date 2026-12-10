import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Struct

/-! Lemma 10.18 (covering the windows).  Owner KPC (for KTb).

The window of a multiplier `a` is `Q_a = [(N - (T a).2)/a, (N - (T a).1)/a]`.  A maximal subfamily
of `U` with pairwise disjoint windows gives the centres; the count uses the Lebesgue measure of a
union of disjoint closed intervals. -/

namespace KcSec10.Bil

open Finset
open Classical

/-- Disjoint closed intervals of length at least `δ` inside `[A, B]`: their number times `δ` is
at most `B - A`. -/
theorem card_mul_le_of_disjoint {ι : Type*} (S : Finset ι) (lo hi : ι → ℝ) (δ A B : ℝ)
    (hAB : A ≤ B) (hlen : ∀ i ∈ S, δ ≤ hi i - lo i) (hsub : ∀ i ∈ S, A ≤ lo i ∧ hi i ≤ B)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → min (hi i) (hi j) < max (lo i) (lo j)) :
    (S.card : ℝ) * δ ≤ B - A := by
  have hdisj : Set.PairwiseDisjoint (↑S) (fun i => Set.Icc (lo i) (hi i)) := by
    intro i hi' j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have h := hd i hi' j hj hij
    simp only [Set.mem_Icc] at hx1 hx2
    have h1 : max (lo i) (lo j) ≤ x := max_le hx1.1 hx2.1
    have h2 : x ≤ min (hi i) (hi j) := le_min hx1.2 hx2.2
    linarith
  have hU := MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume) hdisj
    (fun i _ => measurableSet_Icc)
  have hsubset : (⋃ i ∈ S, Set.Icc (lo i) (hi i)) ⊆ Set.Icc A B :=
    Set.iUnion₂_subset (fun i hi' => Set.Icc_subset_Icc (hsub i hi').1 (hsub i hi').2)
  have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsubset
  rw [hU, Real.volume_Icc] at hle
  simp only [Real.volume_Icc] at hle
  have h2 : ∑ _i ∈ S, ENNReal.ofReal δ ≤ ∑ i ∈ S, ENNReal.ofReal (hi i - lo i) :=
    Finset.sum_le_sum (fun i hi' => ENNReal.ofReal_le_ofReal (hlen i hi'))
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  by_cases hδ : 0 ≤ δ
  · have h3 : (S.card : ENNReal) * ENNReal.ofReal δ = ENNReal.ofReal ((S.card : ℝ) * δ) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [h3] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp (le_trans h2 hle)
  · push Not at hδ
    have : (S.card : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hδ.le
    linarith

theorem windowsMeet_comm (N : ℕ) (T : ℕ → ℝ × ℝ) (a b : ℕ) :
    KcThm114.WindowsMeet N T a b ↔ KcThm114.WindowsMeet N T b a := by
  unfold KcThm114.WindowsMeet
  rw [max_comm, min_comm]

theorem varpi_nonneg (N k : ℕ) (lam : ℕ → ℝ)
    (hV : ∀ i : Fin k, 0 < ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)) (a : ℕ) :
    0 ≤ KcThm114.varpi N k lam a := by
  unfold KcThm114.varpi
  exact Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun p _ => by
    have := hV i; positivity))

set_option maxHeartbeats 2000000 in
/-- Lemma 10.18. -/
theorem window_cover (N k : ℕ) (lam : ℕ → ℝ) (hadm : Adm k lam)
    (hV : ∀ i : Fin k, 0 < ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ))
    (Pm l : ℝ) (hl : 0 < l) (hPm : Pm ≤ (N : ℝ)) (T : ℕ → ℝ × ℝ) (Y : ℕ)
    (hT : ∀ a ∈ KcThm26.AY N k lam Y, Pm ≤ (T a).1 ∧ (T a).2 ≤ (N : ℝ) ∧ (T a).2 - (T a).1 = l)
    (hY : 1 ≤ Y) (U : Finset ℕ) (hU : U ⊆ KcThm26.AY N k lam Y) :
    ∃ zs : Finset ℝ,
      (∀ a ∈ U, ∃ z ∈ zs, z ≤ ((N : ℝ) - (T a).2) / a ∧ ((N : ℝ) - (T a).1) / a ≤ z + 3 * l / Y) ∧
      (zs.card : ℝ) ≤ 4 * ((N : ℝ) - Pm) / l + 1 ∧
      (∀ ν : ℝ, 0 < ν → (∀ a ∈ U, ν < KcThm114.nuY N k lam T Y a) → (zs.card : ℝ) * ν ≤ 6) := by
  set A := KcThm26.AY N k lam Y with hAdef
  set lo : ℕ → ℝ := fun a => ((N : ℝ) - (T a).2) / a with hlo
  set hi : ℕ → ℝ := fun a => ((N : ℝ) - (T a).1) / a with hhi
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  set q : ℝ := l / Y with hq
  have hq0 : 0 < q := by positivity
  have hmeet : ∀ a b, KcThm114.WindowsMeet N T a b ↔ max (lo a) (lo b) ≤ min (hi a) (hi b) :=
    fun a b => Iff.rfl
  have hA : ∀ a ∈ A, (Y : ℝ) ≤ a ∧ (a : ℝ) ≤ 4 * Y ∧ KcThm26.InA N k lam a := by
    intro a ha
    rw [hAdef, KcThm26.AY, Finset.mem_filter, Finset.mem_Icc] at ha
    refine ⟨by exact_mod_cast ha.1.1, by exact_mod_cast ha.1.2, ha.2⟩
  have hapos : ∀ a ∈ A, (0 : ℝ) < a := fun a ha => lt_of_lt_of_le hY0 (hA a ha).1
  have hlen : ∀ a ∈ A, hi a - lo a = l / a := by
    intro a ha
    simp only [hlo, hhi]
    rw [← sub_div]
    congr 1
    linarith [(hT a ha).2.2]
  have hlen1 : ∀ a ∈ A, q / 4 ≤ hi a - lo a := by
    intro a ha
    rw [hlen a ha, hq, div_div]
    exact div_le_div_of_nonneg_left hl.le (hapos a ha) (by linarith [(hA a ha).2.1])
  have hlen2 : ∀ a ∈ A, hi a - lo a ≤ q := by
    intro a ha
    rw [hlen a ha, hq]
    exact div_le_div_of_nonneg_left hl.le hY0 (hA a ha).1
  -- a maximal subfamily with pairwise disjoint windows
  set fam := @Finset.filter _
    (fun S : Finset ℕ => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ KcThm114.WindowsMeet N T i j)
    (Classical.decPred _) U.powerset with hfam
  have hfam0 : (∅ : Finset ℕ) ∈ fam := by
    simp only [hfam, Finset.mem_filter]
    exact ⟨Finset.empty_mem_powerset _, fun i hi' => absurd hi' (Finset.notMem_empty i)⟩
  obtain ⟨S, hSfam, hSmax⟩ := Finset.exists_max_image fam Finset.card ⟨∅, hfam0⟩
  have hSfam' := hSfam
  simp only [hfam, Finset.mem_filter] at hSfam'
  obtain ⟨hSU', hSd⟩ := hSfam'
  have hSU : S ⊆ U := Finset.mem_powerset.mp hSU'
  have hSA : S ⊆ A := hSU.trans hU
  have hcover : ∀ a ∈ U, ∃ i ∈ S, KcThm114.WindowsMeet N T a i := by
    intro a ha
    by_contra hno
    push Not at hno
    have haS : a ∉ S := by
      intro haS
      apply hno a haS
      rw [hmeet, max_self, min_self]
      have := hlen1 a (hU ha)
      linarith
    have hins : insert a S ∈ fam := by
      simp only [hfam, Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha hSU), ?_⟩
      intro i hi' j hj hij
      rcases Finset.mem_insert.mp hi' with hia | hiS
      · rcases Finset.mem_insert.mp hj with hja | hjS
        · exact absurd (hia.trans hja.symm) hij
        · rw [hia]; exact hno j hjS
      · rcases Finset.mem_insert.mp hj with hja | hjS
        · rw [hja, windowsMeet_comm]; exact hno i hiS
        · exact hSd i hiS j hjS hij
    have := hSmax _ hins
    rw [Finset.card_insert_of_notMem haS] at this
    omega
  have hdS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → min (hi i) (hi j) < max (lo i) (lo j) := by
    intro i hi' j hj hij
    have := hSd i hi' j hj hij
    rw [hmeet] at this
    exact lt_of_not_ge this
  set zs := S.image (fun i => (lo i + hi i) / 2 - 3 / 2 * q) with hzs
  have hzc : zs.card ≤ S.card := Finset.card_image_le
  have hzcR : (zs.card : ℝ) ≤ S.card := by exact_mod_cast hzc
  have h3q : 3 * l / Y = 3 * q := by rw [hq]; ring
  refine ⟨zs, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hiS, hm⟩ := hcover a ha
    refine ⟨_, Finset.mem_image_of_mem _ hiS, ?_, ?_⟩
    · rw [hmeet] at hm
      have m1 : lo i ≤ hi a := le_trans (le_max_right _ _) (le_trans hm (min_le_left _ _))
      have la1 := hlen2 a (hU ha)
      have li1 := hlen2 i (hSA hiS)
      have li0 := hlen1 i (hSA hiS)
      show (lo i + hi i) / 2 - 3 / 2 * q ≤ lo a
      linarith
    · rw [hmeet] at hm
      have m2 : lo a ≤ hi i := le_trans (le_max_left _ _) (le_trans hm (min_le_right _ _))
      have la1 := hlen2 a (hU ha)
      have li1 := hlen2 i (hSA hiS)
      have li0 := hlen1 i (hSA hiS)
      rw [h3q]
      show hi a ≤ (lo i + hi i) / 2 - 3 / 2 * q + 3 * q
      linarith
  · have hNP : 0 ≤ (N : ℝ) - Pm := by linarith
    have hc := card_mul_le_of_disjoint S lo hi (q / 4) 0 (((N : ℝ) - Pm) / Y)
      (by positivity) (fun i hi' => hlen1 i (hSA hi'))
      (fun i hi' => by
        have hiA := hSA hi'
        obtain ⟨h1, h2, _⟩ := hT i hiA
        have hp := hapos i hiA
        refine ⟨div_nonneg (by linarith) hp.le, ?_⟩
        show ((N : ℝ) - (T i).1) / i ≤ ((N : ℝ) - Pm) / Y
        calc ((N : ℝ) - (T i).1) / i ≤ ((N : ℝ) - Pm) / i :=
              div_le_div_of_nonneg_right (by linarith) hp.le
          _ ≤ ((N : ℝ) - Pm) / Y := div_le_div_of_nonneg_left hNP hY0 (hA i hiA).1)
      hdS
    rw [sub_zero] at hc
    have hS4 : (S.card : ℝ) ≤ 4 * ((N : ℝ) - Pm) / l := by
      rw [hq] at hc
      rw [le_div_iff₀ hl]
      have e : (S.card : ℝ) * (l / Y / 4) = (S.card : ℝ) * l / (4 * Y) := by ring
      rw [e, div_le_div_iff₀ (by positivity) hY0] at hc
      nlinarith
    linarith
  · intro ν hν hνU
    -- at most six chosen windows meet a given window
    have hsix : ∀ b ∈ A, (S.filter (fun i => KcThm114.WindowsMeet N T i b)).card ≤ 6 := by
      intro b hb
      set M := S.filter (fun i => KcThm114.WindowsMeet N T i b) with hM
      set Cin := M.filter (fun i => lo b ≤ lo i ∧ hi i ≤ hi b) with hCin
      set L1 := M.filter (fun i => lo i ≤ lo b ∧ lo b ≤ hi i) with hL1
      set R1 := M.filter (fun i => lo i ≤ hi b ∧ hi b ≤ hi i) with hR1
      have hMsub : M ⊆ Cin ∪ L1 ∪ R1 := by
        intro i hi'
        have hm := (Finset.mem_filter.mp hi').2
        rw [hmeet] at hm
        have a1 : lo i ≤ hi b := le_trans (le_max_left _ _) (le_trans hm (min_le_right _ _))
        have a2 : lo b ≤ hi i := le_trans (le_max_right _ _) (le_trans hm (min_le_left _ _))
        simp only [Finset.mem_union, hCin, hL1, hR1, Finset.mem_filter]
        by_cases c1 : lo b ≤ lo i
        · by_cases c2 : hi i ≤ hi b
          · exact Or.inl (Or.inl ⟨hi', c1, c2⟩)
          · push Not at c2
            exact Or.inr ⟨hi', a1, c2.le⟩
        · push Not at c1
          exact Or.inl (Or.inr ⟨hi', c1.le, a2⟩)
      have hone : ∀ x : ℝ, ((M.filter (fun i => lo i ≤ x ∧ x ≤ hi i)).card ≤ 1) := by
        intro x
        rw [Finset.card_le_one]
        intro i hi' j hj
        by_contra hij
        obtain ⟨hiM, hi1, hi2⟩ := Finset.mem_filter.mp hi'
        obtain ⟨hjM, hj1, hj2⟩ := Finset.mem_filter.mp hj
        have hiS := (Finset.mem_filter.mp hiM).1
        have hjS := (Finset.mem_filter.mp hjM).1
        have := hdS i hiS j hjS hij
        have b1 : max (lo i) (lo j) ≤ x := max_le hi1 hj1
        have b2 : x ≤ min (hi i) (hi j) := le_min hi2 hj2
        linarith
      have hL1c : L1.card ≤ 1 := hone (lo b)
      have hR1c : R1.card ≤ 1 := hone (hi b)
      have hCc : Cin.card ≤ 4 := by
        have hc := card_mul_le_of_disjoint Cin lo hi (q / 4) (lo b) (hi b)
          (by have := hlen1 b hb; linarith)
          (fun i hi' => hlen1 i (hSA (Finset.mem_filter.mp (Finset.mem_filter.mp hi').1).1))
          (fun i hi' => (Finset.mem_filter.mp hi').2)
          (fun i hi' j hj hij => hdS i (Finset.mem_filter.mp (Finset.mem_filter.mp hi').1).1
            j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1 hij)
        have hb2 := hlen2 b hb
        have h4 : (Cin.card : ℝ) ≤ 4 := by
          by_contra h
          push Not at h
          have : 4 * (q / 4) < (Cin.card : ℝ) * (q / 4) :=
            mul_lt_mul_of_pos_right h (by positivity)
          linarith
        exact_mod_cast h4
      calc M.card ≤ (Cin ∪ L1 ∪ R1).card := Finset.card_le_card hMsub
        _ ≤ (Cin ∪ L1).card + R1.card := Finset.card_union_le _ _
        _ ≤ Cin.card + L1.card + R1.card := by
            have := Finset.card_union_le Cin L1; omega
        _ ≤ 6 := by omega
    have hsum1 : (S.card : ℝ) * ν ≤ ∑ i ∈ S, KcThm114.nuY N k lam T Y i := by
      calc (S.card : ℝ) * ν = ∑ _i ∈ S, ν := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i hi' => (hνU i (hSU hi')).le)
    have hswap : ∑ i ∈ S, KcThm114.nuY N k lam T Y i =
        ∑ b ∈ A, ((S.filter (fun i => KcThm114.WindowsMeet N T i b)).card : ℝ) *
          KcThm114.varpi N k lam b := by
      unfold KcThm114.nuY
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hvar := sum_varpi_le_one hadm A (fun a ha => (hA a ha).2.2) hV
    have hsum2 : ∑ b ∈ A, ((S.filter (fun i => KcThm114.WindowsMeet N T i b)).card : ℝ) *
        KcThm114.varpi N k lam b ≤ ∑ b ∈ A, 6 * KcThm114.varpi N k lam b := by
      refine Finset.sum_le_sum (fun b hb => ?_)
      have h6 : ((S.filter (fun i => KcThm114.WindowsMeet N T i b)).card : ℝ) ≤ 6 := by
        exact_mod_cast hsix b hb
      exact mul_le_mul_of_nonneg_right h6 (varpi_nonneg N k lam hV b)
    rw [← Finset.mul_sum] at hsum2
    calc (zs.card : ℝ) * ν ≤ (S.card : ℝ) * ν := mul_le_mul_of_nonneg_right hzcR hν.le
      _ ≤ ∑ i ∈ S, KcThm114.nuY N k lam T Y i := hsum1
      _ ≤ 6 * ∑ b ∈ A, KcThm114.varpi N k lam b := by rw [hswap]; exact hsum2
      _ ≤ 6 := by linarith

end KcSec10.Bil
