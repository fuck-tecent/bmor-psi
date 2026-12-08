import Mathlib
import Conjectures.Goldbach.ArcMajorFloor

namespace Erdos614Proof

open scoped BigOperators Classical
open Real Filter

def NoFiveMinDegTwo {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∀ s : Finset (Fin n), s.card = 5 →
    ∃ v ∈ s, (s.filter (fun w => H.Adj v w)).card ≤ 1

def HasFiveMaxDegThree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ s : Finset (Fin n), s.card = 5 →
    ∃ v ∈ s, 3 ≤ (s.filter (fun w => G.Adj v w)).card

private lemma card_filter_deg_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n))
    (hs : s.card = 5) (v : Fin n) (hv : v ∈ s)
    (d1 : DecidablePred (fun w => G.Adj v w)) (d2 : DecidablePred (fun w => Gᶜ.Adj v w)) :
    (@Finset.filter _ _ d1 s).card + (@Finset.filter _ _ d2 s).card = 4 := by
  have hdisj : Disjoint (@Finset.filter _ _ d1 s) (@Finset.filter _ _ d2 s) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_filter] at hw1 hw2
    exact hw2.2.2 hw1.2
  have hunion : (@Finset.filter _ _ d1 s) ∪ (@Finset.filter _ _ d2 s) = s.erase v := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, SimpleGraph.compl_adj]
    constructor
    · rintro (⟨hws, hadj⟩ | ⟨hws, hne, _⟩)
      · exact ⟨(G.ne_of_adj hadj).symm, hws⟩
      · exact ⟨hne.symm, hws⟩
    · rintro ⟨hne, hws⟩
      by_cases hadj : G.Adj v w
      · exact Or.inl ⟨hws, hadj⟩
      · exact Or.inr ⟨hws, hne.symm, hadj⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hv, hs]

private lemma filter_card_congr_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (d1 d2 : DecidablePred p) :
    (@Finset.filter α p d1 s).card = (@Finset.filter α p d2 s).card := by
  congr 1; ext x; simp

lemma compl_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    HasFiveMaxDegThree G ↔ NoFiveMinDegTwo Gᶜ := by
  constructor <;> intro h s hs
  · obtain ⟨v, hv, h3⟩ := h s hs
    refine ⟨v, hv, ?_⟩
    have hsum := card_filter_deg_add_compl G s hs v hv (Classical.decPred _) (Classical.decPred _)
    rw [filter_card_congr_dec s _ _ (Classical.decPred _)] at h3 ⊢
    omega
  · obtain ⟨v, hv, h1⟩ := h s hs
    refine ⟨v, hv, ?_⟩
    have hsum := card_filter_deg_add_compl G s hs v hv (Classical.decPred _) (Classical.decPred _)
    rw [filter_card_congr_dec s _ _ (Classical.decPred _)] at h1 ⊢
    omega

lemma card_edgeFinset_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = n.choose 2 := by
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [SimpleGraph.mem_edgeFinset] at he1 he2
    revert he1 he2
    refine Sym2.ind (fun u v h1 h2 => ?_) e
    exact h2.2 h1
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e
    simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
    refine Sym2.ind (fun u v => ?_) e
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj, SimpleGraph.top_adj]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact G.ne_of_adj h
      · exact hne
    · intro hne
      by_cases h : G.Adj u v
      · exact Or.inl h
      · exact Or.inr ⟨hne, h⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

lemma top_hasFiveMaxDegThree (n : ℕ) : HasFiveMaxDegThree (⊤ : SimpleGraph (Fin n)) := by
  intro s hs
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := hne
  refine ⟨v, hv, ?_⟩
  have hcard : ∀ (d : DecidablePred (fun w => (⊤ : SimpleGraph (Fin n)).Adj v w)),
      (@Finset.filter _ _ d s).card = 4 := by
    intro d
    have heq : @Finset.filter _ _ d s = s.erase v := by
      ext w; simp [Finset.mem_filter, Finset.mem_erase, SimpleGraph.top_adj, ne_comm, and_comm]
    rw [heq, Finset.card_erase_of_mem hv, hs]
  rw [hcard]; omega

-- ============================================================
-- Part 2a: Unconditional short-interval odd prime via Siegel-Walfisz (ArcMajorFloor)
-- ============================================================

private noncomputable def thetaI (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)

private lemma classMass_one_eq_thetaI (N : ℕ) :
    GoldbachMajorArc.classMass (N + 1) 1 0 = thetaI (N : ℝ) := by
  unfold GoldbachMajorArc.classMass thetaI
  rw [Nat.floor_natCast]
  simp only [Nat.mod_one, Finset.filter_true]
  rw [Finset.sum_filter]
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [GoldbachMajorArc.primeWeight, Nat.not_prime_zero, ite_false, zero_add]

lemma exists_odd_prime_in_short_interval (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ Y : ℝ, ∀ y : ℝ, Y ≤ y →
      ∃ q : ℕ, q.Prime ∧ Odd q ∧ (1 - δ) * y < (q : ℝ) ∧ (q : ℝ) ≤ y := by
  obtain ⟨M, hM, x₀, hx₀, hprog⟩ :=
    GoldbachMajorArc.prime_progression_error 1 1 (by norm_num) (by norm_num)
  let X₀ : ℝ := max (max (max (x₀ + 2) 200) (Real.exp (max 1 (12 * M / δ)) + 2))
    (max (12 / δ + 2) ((192 / δ) ^ 4 + 2))
  have htheta_err : ∀ z : ℝ, X₀ ≤ z → |thetaI z - z| ≤ (δ / 4) * z := by
    intro z hz
    have hz_x0 : x₀ + 2 ≤ z := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hz
    have hz_200 : 200 ≤ z := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hz
    have hz_exp : Real.exp (max 1 (12 * M / δ)) + 2 ≤ z := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
    have hz_12 : 12 / δ + 2 ≤ z := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz
    have hz_192 : (192 / δ) ^ 4 + 2 ≤ z := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz
    have hz0 : 0 < z := by linarith
    set N : ℕ := ⌊z⌋₊
    have hNz_le : (N : ℝ) ≤ z := Nat.floor_le hz0.le
    have hz_lt_N1 : z < (N : ℝ) + 1 := Nat.lt_floor_add_one z
    have hN_x0 : x₀ ≤ (N : ℝ) := by linarith
    have hN_200 : (100 : ℝ) ≤ (N : ℝ) := by linarith
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
    have hN_exp : Real.exp (max 1 (12 * M / δ)) ≤ (N : ℝ) := by linarith
    have hlog_ge : max 1 (12 * M / δ) ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hN_exp
      rwa [Real.log_exp] at h
    have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlog_ge
    have hlogM : 12 * M / δ ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hlog_ge
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    have hprogN := hprog N 1 0 hN_x0 (by norm_num)
      (by simpa [Real.rpow_one] using hlog1) (by norm_num) (Nat.coprime_one_right 0)
    rw [classMass_one_eq_thetaI, Nat.totient_one, Nat.cast_one, div_one, Real.log_one, mul_zero, add_zero,
      Real.rpow_neg_one] at hprogN
    have htheta_eq : thetaI z = thetaI (N : ℝ) := by
      unfold thetaI; rw [Nat.floor_natCast]
    have hterm1 : M * (N : ℝ) * (Real.log (N : ℝ))⁻¹ ≤ (δ / 12) * z := by
      have h1 : M * 12 ≤ δ * Real.log (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlogM hδ0.le
        field_simp at this
        linarith
      have h2 : M / Real.log (N : ℝ) ≤ δ / 12 := by
        rw [div_le_div_iff₀ hlog_pos (by norm_num)]
        linarith
      calc M * (N : ℝ) * (Real.log (N : ℝ))⁻¹
          = (M / Real.log (N : ℝ)) * (N : ℝ) := by ring
        _ ≤ (δ / 12) * (N : ℝ) := mul_le_mul_of_nonneg_right h2 hN0.le
        _ ≤ (δ / 12) * z := mul_le_mul_of_nonneg_left hNz_le (by positivity)
    have hterm2 : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (δ / 12) * z := by
      have hlog_ub : Real.log (N : ℝ) ≤ 8 * (N : ℝ) ^ (1 / 8 : ℝ) := by
        have h := Real.log_le_rpow_div hN0.le (show (0 : ℝ) < 1 / 8 by norm_num)
        linarith
      have hsq : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have hmul : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ 16 * (N : ℝ) ^ (3 / 4 : ℝ) := by
        rw [hsq]
        have h58 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) = (N : ℝ) ^ (5 / 8 : ℝ) := by
          rw [← Real.rpow_add hN0]; norm_num
        have hle34 : (N : ℝ) ^ (5 / 8 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        have h1 : 2 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) ≤
            2 * (N : ℝ) ^ (1 / 2 : ℝ) * (8 * (N : ℝ) ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_ub (by positivity)
        calc 2 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ)
            ≤ 16 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) := by linarith
          _ = 16 * (N : ℝ) ^ (5 / 8 : ℝ) := by rw [h58]
          _ ≤ 16 * (N : ℝ) ^ (3 / 4 : ℝ) := by linarith
      have hN14 : 192 / δ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have hbase : (192 / δ) ^ 4 ≤ (N : ℝ) := by linarith
        have hnn : 0 ≤ 192 / δ := by positivity
        calc 192 / δ = ((192 / δ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
          _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      have h16 : 16 * (N : ℝ) ^ (3 / 4 : ℝ) ≤ (δ / 12) * (N : ℝ) := by
        have h1 : 16 ≤ (δ / 12) * (N : ℝ) ^ (1 / 4 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hN14 hδ0.le
          field_simp at this
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN0.le (3 / 4 : ℝ))
        have h3 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) := by
          rw [← Real.rpow_add hN0]; norm_num
        nlinarith
      calc 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
          ≤ 16 * (N : ℝ) ^ (3 / 4 : ℝ) := hmul
        _ ≤ (δ / 12) * (N : ℝ) := h16
        _ ≤ (δ / 12) * z := mul_le_mul_of_nonneg_left hNz_le (by positivity)
    have hterm3 : (1 : ℝ) ≤ (δ / 12) * z := by
      have h1 : 12 / δ ≤ z := by linarith
      have := mul_le_mul_of_nonneg_left h1 hδ0.le
      field_simp at this
      linarith
    have htri : |thetaI z - z| ≤ |thetaI (N : ℝ) - (N : ℝ)| + |(N : ℝ) - z| := by
      rw [htheta_eq]
      exact abs_sub_le (thetaI (N : ℝ)) (N : ℝ) z
    have hNz_abs : |(N : ℝ) - z| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  refine ⟨max 200 (2 * X₀), fun y hy => ?_⟩
  have hy200 : 200 ≤ y := le_trans (le_max_left _ _) hy
  have hyX : 2 * X₀ ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := by linarith
  have hX0_pos : 0 ≤ X₀ := by
    have : (200 : ℝ) ≤ X₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    linarith
  set x : ℝ := (1 - δ) * y
  have hx_ge : X₀ ≤ x := by nlinarith
  have hy_ge : X₀ ≤ y := by linarith
  have hxy : x ≤ y := by nlinarith
  have hx0 : 0 < x := by nlinarith
  have hty := (abs_le.mp (htheta_err y hy_ge)).1
  have htx := (abs_le.mp (htheta_err x hx_ge)).2
  have hgap : thetaI x < thetaI y := by
    have hyx : y - x = δ * y := by simp only [x]; ring
    nlinarith
  by_contra hno
  push Not at hno
  have hsub : (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqI, hqp⟩
    rcases Finset.mem_Icc.mp hqI with ⟨hq1, hqy⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, ?_⟩, hqp⟩
    by_contra hqx
    have hlt : ⌊x⌋₊ < q := Nat.lt_of_not_ge hqx
    have hxq : x < (q : ℝ) := by
      have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hlt
      linarith
    have hqyR : (q : ℝ) ≤ y := (by exact_mod_cast hqy : (q : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le hy0.le)
    have hq2 : q ≠ 2 := by
      intro h2; subst h2; norm_num at hxq; nlinarith
    have hqodd : Odd q := hqp.odd_of_ne_two hq2
    exact absurd hqyR (not_le.mpr (hno q hqp hqodd hxq))
  have hle : thetaI y ≤ thetaI x := by
    unfold thetaI
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro q hq _
    exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hq).2.one_lt.le)
  linarith

-- ============================================================
-- Part 2b: Explicit Quotient-Free Bipartite Furedi Graph H_q
-- ============================================================

section Furedi

variable (q : ℕ) [hq : Fact q.Prime]

private def halfSet : Finset (ZMod q × ZMod q) :=
  Finset.univ.filter fun p =>
    (1 ≤ p.1.val ∧ p.1.val ≤ (q - 1) / 2) ∨
    (p.1 = 0 ∧ 1 ≤ p.2.val ∧ p.2.val ≤ (q - 1) / 2)

private lemma mem_halfSet_ne_zero {p : ZMod q × ZMod q} (hp : p ∈ halfSet q) : p ≠ (0, 0) := by
  simp only [halfSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  intro h0
  rw [h0] at hp
  simp only [ZMod.val_zero] at hp
  omega

private lemma val_neg_eq {q : ℕ} [NeZero q] (a : ZMod q) (ha : a ≠ 0) :
    (-a).val = q - a.val := by
  have hcast : (((-a).val + a.val : ℕ) : ZMod q) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel]
  have hdvd : q ∣ (-a).val + a.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  rcases hdvd with ⟨k, hk⟩
  have h1 : (-a).val < q := ZMod.val_lt (-a)
  have h2 : a.val < q := ZMod.val_lt a
  have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha ((ZMod.val_eq_zero a).mp h))
  have hk1 : k = 1 := by nlinarith
  rw [hk1, mul_one] at hk
  omega

private lemma neg_not_mem_halfSet (hodd : Odd q) {p : ZMod q × ZMod q} (hp : p ∈ halfSet q) :
    (-p) ∉ halfSet q := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hq2 : 2 < q := by
    have h1 := hq.out.two_le
    rcases hodd with ⟨m, hm⟩
    omega
  simp only [halfSet, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_neg, Prod.snd_neg] at hp ⊢
  rcases hp with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩
  · have ha0 : p.1 ≠ 0 := by intro h; rw [h, ZMod.val_zero] at h1; omega
    have hneg : (-p.1).val = q - p.1.val := val_neg_eq p.1 ha0
    have hneg0 : -p.1 ≠ 0 := neg_ne_zero.mpr ha0
    rintro (⟨_, hle⟩ | ⟨heq, _, _⟩)
    · rw [hneg] at hle; rcases hodd with ⟨m, hm⟩; omega
    · exact hneg0 heq
  · have hb0 : p.2 ≠ 0 := by intro h; rw [h, ZMod.val_zero] at h1; omega
    have hneg : (-p.2).val = q - p.2.val := val_neg_eq p.2 hb0
    rintro (⟨hge, _⟩ | ⟨_, _, hle⟩)
    · rw [h0, neg_zero, ZMod.val_zero] at hge; omega
    · rw [hneg] at hle; rcases hodd with ⟨m, hm⟩; omega

private lemma mem_halfSet_or_neg (hodd : Odd q) {p : ZMod q × ZMod q} (hp : p ≠ (0, 0)) :
    p ∈ halfSet q ∨ (-p) ∈ halfSet q := by
  have hqpos : 0 < q := hq.out.pos
  have : NeZero q := ⟨hq.out.ne_zero⟩
  simp only [halfSet, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_neg, Prod.snd_neg]
  by_cases ha : p.1 = 0
  · have hb : p.2 ≠ 0 := fun h => hp (Prod.ext ha h)
    have hb_pos : 1 ≤ p.2.val := by
      have : p.2.val ≠ 0 := fun h => hb ((ZMod.val_eq_zero p.2).mp h)
      omega
    have hb_lt : p.2.val < q := ZMod.val_lt p.2
    by_cases hle : p.2.val ≤ (q - 1) / 2
    · exact Or.inl (Or.inr ⟨ha, hb_pos, hle⟩)
    · right; right
      rw [ha, neg_zero, val_neg_eq p.2 hb]
      rcases hodd with ⟨m, hm⟩
      refine ⟨rfl, by omega, by omega⟩
  · have ha_pos : 1 ≤ p.1.val := by
      have : p.1.val ≠ 0 := fun h => ha ((ZMod.val_eq_zero p.1).mp h)
      omega
    have ha_lt : p.1.val < q := ZMod.val_lt p.1
    by_cases hle : p.1.val ≤ (q - 1) / 2
    · exact Or.inl (Or.inl ⟨ha_pos, hle⟩)
    · right; left
      rw [val_neg_eq p.1 ha]
      rcases hodd with ⟨m, hm⟩
      exact ⟨by omega, by omega⟩

private lemma card_halfSet (hodd : Odd q) : 2 * (halfSet q).card = q ^ 2 - 1 := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  let negSet : Finset (ZMod q × ZMod q) := (halfSet q).image (fun p => -p)
  have hdisj : Disjoint (halfSet q) negSet := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp2
    rcases hp2 with ⟨r, hr, rfl⟩
    exact neg_not_mem_halfSet q hodd hr hp1
  have hcard_neg : negSet.card = (halfSet q).card :=
    Finset.card_image_of_injective _ neg_injective
  have hunion : halfSet q ∪ negSet = Finset.univ.erase (0, 0) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, negSet]
    constructor
    · rintro (hp | ⟨r, hr, rfl⟩)
      · exact mem_halfSet_ne_zero q hp
      · exact neg_ne_zero.mpr (mem_halfSet_ne_zero q hr)
    · intro hp0
      rcases mem_halfSet_or_neg q hodd hp0 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨-p, h, neg_neg p⟩
  have htot : (halfSet q).card + negSet.card = q ^ 2 - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
  omega

private def furediBip : SimpleGraph (halfSet q ⊕ halfSet q) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inr b => a.1.1 * b.1.1 + a.1.2 * b.1.2 = 1 ∨ a.1.1 * b.1.1 + a.1.2 * b.1.2 = -1
    | Sum.inr b, Sum.inl a => a.1.1 * b.1.1 + a.1.2 * b.1.2 = 1 ∨ a.1.1 * b.1.1 + a.1.2 * b.1.2 = -1
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

private lemma furediBip_deg_left (hodd : Odd q) (a : halfSet q) :
    ((Finset.univ : Finset (halfSet q)).filter (fun b =>
      a.1.1 * b.1.1 + a.1.2 * b.1.2 = 1 ∨ a.1.1 * b.1.1 + a.1.2 * b.1.2 = -1)).card = q := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hneg1_ne : (1 : ZMod q) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by linear_combination h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
    have hq2 := hq.out.two_le
    rcases hodd with ⟨m, hm⟩
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  -- Bijection between solutions of a.1*x + a.2*y = 1 in (ZMod q)^2 and our filtered set
  let L : Finset (ZMod q × ZMod q) :=
    Finset.univ.filter (fun p => a.1.1 * p.1 + a.1.2 * p.2 = 1)
  have hL_card : L.card = q := by
    have ha0 : a.1 ≠ (0, 0) := mem_halfSet_ne_zero q a.2
    by_cases h1 : a.1.1 ≠ 0
    · let e : ZMod q → ZMod q × ZMod q := fun y => (a.1.1⁻¹ * (1 - a.1.2 * y), y)
      have he_inj : Function.Injective e := fun y1 y2 h => (Prod.mk.inj h).2
      have hL_eq : L = Finset.univ.image e := by
        ext ⟨x, y⟩
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, e]
        constructor
        · intro h
          refine ⟨y, ?_⟩
          refine Prod.ext ?_ rfl
          have hmul : a.1.1 * x = 1 - a.1.2 * y := by linear_combination h
          calc a.1.1⁻¹ * (1 - a.1.2 * y) = a.1.1⁻¹ * (a.1.1 * x) := by rw [hmul]
            _ = (a.1.1⁻¹ * a.1.1) * x := by ring
            _ = x := by rw [inv_mul_cancel₀ h1, one_mul]
        · rintro ⟨y', hy'⟩
          rcases Prod.mk.inj hy' with ⟨rfl, rfl⟩
          calc a.1.1 * (a.1.1⁻¹ * (1 - a.1.2 * y')) + a.1.2 * y'
              = (a.1.1 * a.1.1⁻¹) * (1 - a.1.2 * y') + a.1.2 * y' := by ring
            _ = 1 := by rw [mul_inv_cancel₀ h1]; ring
      rw [hL_eq, Finset.card_image_of_injective _ he_inj, Finset.card_univ, ZMod.card]
    · push Not at h1
      have h2 : a.1.2 ≠ 0 := fun h => ha0 (Prod.ext h1 h)
      let e : ZMod q → ZMod q × ZMod q := fun x => (x, a.1.2⁻¹)
      have he_inj : Function.Injective e := fun x1 x2 h => (Prod.mk.inj h).1
      have hL_eq : L = Finset.univ.image e := by
        ext ⟨x, y⟩
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, e, h1, zero_mul, zero_add]
        constructor
        · intro h
          refine ⟨x, Prod.ext rfl ?_⟩
          calc a.1.2⁻¹ = a.1.2⁻¹ * (a.1.2 * y) := by rw [h, mul_one]
            _ = (a.1.2⁻¹ * a.1.2) * y := by ring
            _ = y := by rw [inv_mul_cancel₀ h2, one_mul]
        · rintro ⟨x', hx'⟩
          rcases Prod.mk.inj hx' with ⟨rfl, rfl⟩
          exact mul_inv_cancel₀ h2
      rw [hL_eq, Finset.card_image_of_injective _ he_inj, Finset.card_univ, ZMod.card]
  -- Now establish card equality with L via Finset.card_bij
  refine Eq.trans (Eq.symm ?_) hL_card
  refine Finset.card_bij
    (fun p hp =>
      if h : p ∈ halfSet q then ⟨p, h⟩
      else ⟨-p, (mem_halfSet_or_neg q hodd (by
        intro h0
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [h0] at hp; simp at hp)).resolve_left h⟩)
    ?_ ?_ ?_
  · intro p hp
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact Or.inl hp
    · right
      change a.1.1 * (-p.1) + a.1.2 * (-p.2) = -1
      linear_combination -hp
  · intro p1 hp1 p2 hp2 heq
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    split_ifs at heq with h1 h2 h2
    · exact congrArg Subtype.val heq
    · have hneg : p1 = -p2 := congrArg Subtype.val heq
      have hcontra : (1 : ZMod q) = -1 := by
        calc (1 : ZMod q) = a.1.1 * p1.1 + a.1.2 * p1.2 := hp1.symm
          _ = a.1.1 * (-p2.1) + a.1.2 * (-p2.2) := by rw [hneg]; rfl
          _ = -(a.1.1 * p2.1 + a.1.2 * p2.2) := by ring
          _ = -1 := by rw [hp2]
      exact absurd hcontra hneg1_ne
    · have hneg : -p1 = p2 := congrArg Subtype.val heq
      have hcontra : (1 : ZMod q) = -1 := by
        calc (1 : ZMod q) = a.1.1 * p2.1 + a.1.2 * p2.2 := hp2.symm
          _ = a.1.1 * (-p1.1) + a.1.2 * (-p1.2) := by rw [← hneg]; rfl
          _ = -(a.1.1 * p1.1 + a.1.2 * p1.2) := by ring
          _ = -1 := by rw [hp1]
      exact absurd hcontra hneg1_ne
    · exact neg_injective (congrArg Subtype.val heq)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rcases hb with h1 | h2
    · refine ⟨b.1, by simp [L, h1], ?_⟩
      simp [b.2]
    · refine ⟨-b.1, ?_, ?_⟩
      · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_neg, Prod.snd_neg]
        linear_combination -h2
      · have hnot : -b.1 ∉ halfSet q := neg_not_mem_halfSet q hodd b.2
        simp [hnot]

private lemma furediBip_common_le_two (hodd : Odd q) (a₁ a₂ : halfSet q) (hne : a₁ ≠ a₂) :
    ((Finset.univ : Finset (halfSet q)).filter (fun b =>
      (a₁.1.1 * b.1.1 + a₁.1.2 * b.1.2 = 1 ∨ a₁.1.1 * b.1.1 + a₁.1.2 * b.1.2 = -1) ∧
      (a₂.1.1 * b.1.1 + a₂.1.2 * b.1.2 = 1 ∨ a₂.1.1 * b.1.1 + a₂.1.2 * b.1.2 = -1))).card ≤ 2 := by
  let S := (Finset.univ : Finset (halfSet q)).filter (fun b =>
      (a₁.1.1 * b.1.1 + a₁.1.2 * b.1.2 = 1 ∨ a₁.1.1 * b.1.1 + a₁.1.2 * b.1.2 = -1) ∧
      (a₂.1.1 * b.1.1 + a₂.1.2 * b.1.2 = 1 ∨ a₂.1.1 * b.1.1 + a₂.1.2 * b.1.2 = -1))
  -- Map each b in S to s_1 * s_2 in {1, -1} (a 2-element Finset)!
  -- Wait: if det == 0, S is empty; if det != 0, b is uniquely determined up to ±1 by s_1 * s_2!
  -- So the map b ↦ (a₁·b) * (a₂·b) ∈ {1, -1} is INJECTIVE on S!
  let det : ZMod q := a₁.1.1 * a₂.1.2 - a₁.1.2 * a₂.1.1
  by_cases hdet : det = 0
  · have hemp : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rcases hb with ⟨h1, h2⟩
      set s1 : ZMod q := a₁.1.1 * b.1.1 + a₁.1.2 * b.1.2
      set s2 : ZMod q := a₂.1.1 * b.1.1 + a₂.1.2 * b.1.2
      have hratio1 : a₁.1.1 * s2 = a₂.1.1 * s1 := by
        dsimp only [s1, s2, det] at *; linear_combination b.1.2 * hdet
      have hratio2 : a₁.1.2 * s2 = a₂.1.2 * s1 := by
        dsimp only [s1, s2, det] at *; linear_combination -b.1.1 * hdet
      have hs1_sq : s1 ^ 2 = 1 := by rcases h1 with h | h <;> rw [h] <;> ring
      have hs2_sq : s2 ^ 2 = 1 := by rcases h2 with h | h <;> rw [h] <;> ring
      have hpm : s1 * s2 = 1 ∨ s1 * s2 = -1 := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simp
      rcases hpm with hpos | hneg
      · have heq : a₁.1 = a₂.1 := by
          apply Prod.ext
          · calc a₁.1.1 = a₁.1.1 * (s1 * s2) := by rw [hpos, mul_one]
              _ = s1 * (a₁.1.1 * s2) := by ring
              _ = s1 * (a₂.1.1 * s1) := by rw [hratio1]
              _ = a₂.1.1 * s1 ^ 2 := by ring
              _ = a₂.1.1 := by rw [hs1_sq, mul_one]
          · calc a₁.1.2 = a₁.1.2 * (s1 * s2) := by rw [hpos, mul_one]
              _ = s1 * (a₁.1.2 * s2) := by ring
              _ = s1 * (a₂.1.2 * s1) := by rw [hratio2]
              _ = a₂.1.2 * s1 ^ 2 := by ring
              _ = a₂.1.2 := by rw [hs1_sq, mul_one]
        exact hne (Subtype.ext heq)
      · have heq : -a₁.1 = a₂.1 := by
          apply Prod.ext
          · change -a₁.1.1 = a₂.1.1
            calc -a₁.1.1 = a₁.1.1 * (s1 * s2) := by rw [hneg]; ring
              _ = s1 * (a₁.1.1 * s2) := by ring
              _ = s1 * (a₂.1.1 * s1) := by rw [hratio1]
              _ = a₂.1.1 * s1 ^ 2 := by ring
              _ = a₂.1.1 := by rw [hs1_sq, mul_one]
          · change -a₁.1.2 = a₂.1.2
            calc -a₁.1.2 = a₁.1.2 * (s1 * s2) := by rw [hneg]; ring
              _ = s1 * (a₁.1.2 * s2) := by ring
              _ = s1 * (a₂.1.2 * s1) := by rw [hratio2]
              _ = a₂.1.2 * s1 ^ 2 := by ring
              _ = a₂.1.2 := by rw [hs1_sq, mul_one]
        have hmem : -a₁.1 ∈ halfSet q := by rw [heq]; exact a₂.2
        exact neg_not_mem_halfSet q hodd a₁.2 hmem
    change S.card ≤ 2
    rw [hemp]; simp
  · -- det ≠ 0: map b ↦ (a₁·b) * (a₂·b) injects S into {1, -1}!
    let f : halfSet q → ZMod q := fun b =>
      (a₁.1.1 * b.1.1 + a₁.1.2 * b.1.2) * (a₂.1.1 * b.1.1 + a₂.1.2 * b.1.2)
    have hsub : S.image f ⊆ ({1, -1} : Finset (ZMod q)) := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨b, hb, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [f, Finset.mem_insert, Finset.mem_singleton]
      rcases hb.1 with h1 | h1 <;> rcases hb.2 with h2 | h2 <;> rw [h1, h2] <;> simp
    have hinj : Set.InjOn f S := by
      intro b₁ hb₁ b₂ hb₂ hfeq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      set s1 := a₁.1.1 * b₁.1.1 + a₁.1.2 * b₁.1.2
      set t1 := a₂.1.1 * b₁.1.1 + a₂.1.2 * b₁.1.2
      set s2 := a₁.1.1 * b₂.1.1 + a₁.1.2 * b₂.1.2
      set t2 := a₂.1.1 * b₂.1.1 + a₂.1.2 * b₂.1.2
      have hst : s1 * t1 = s2 * t2 := hfeq
      have hs1 : s1 = 1 ∨ s1 = -1 := hb₁.1
      have hs2 : s2 = 1 ∨ s2 = -1 := hb₂.1
      have hcase : (s1 = s2 ∧ t1 = t2) ∨ (s1 = -s2 ∧ t1 = -t2) := by
        rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2
        · left; refine ⟨by rw [h1, h2], ?_⟩; rw [h1, h2] at hst; simpa using hst
        · right; refine ⟨by rw [h1, h2, neg_neg], ?_⟩; rw [h1, h2] at hst; linear_combination hst
        · right; refine ⟨by rw [h1, h2], ?_⟩; rw [h1, h2] at hst; linear_combination -hst
        · left; refine ⟨by rw [h1, h2], ?_⟩; rw [h1, h2] at hst; linear_combination -hst
      rcases hcase with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · have hdx : det * (b₁.1.1 - b₂.1.1) = 0 := by
          dsimp only [det, s1, t1, s2, t2] at *; linear_combination a₂.1.2 * hs - a₁.1.2 * ht
        have hdy : det * (b₁.1.2 - b₂.1.2) = 0 := by
          dsimp only [det, s1, t1, s2, t2] at *; linear_combination -a₂.1.1 * hs + a₁.1.1 * ht
        have hx : b₁.1.1 = b₂.1.1 := sub_eq_zero.mp ((mul_eq_zero.mp hdx).resolve_left hdet)
        have hy : b₁.1.2 = b₂.1.2 := sub_eq_zero.mp ((mul_eq_zero.mp hdy).resolve_left hdet)
        exact Subtype.ext (Prod.ext hx hy)
      · have hdx : det * (b₁.1.1 + b₂.1.1) = 0 := by
          dsimp only [det, s1, t1, s2, t2] at *; linear_combination a₂.1.2 * hs - a₁.1.2 * ht
        have hdy : det * (b₁.1.2 + b₂.1.2) = 0 := by
          dsimp only [det, s1, t1, s2, t2] at *; linear_combination -a₂.1.1 * hs + a₁.1.1 * ht
        have hx : b₁.1.1 = -b₂.1.1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hdx).resolve_left hdet)
        have hy : b₁.1.2 = -b₂.1.2 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hdy).resolve_left hdet)
        have hneg : b₁.1 = -b₂.1 := Prod.ext hx hy
        have hmem : -b₂.1 ∈ halfSet q := by rw [← hneg]; exact b₁.2
        exact absurd hmem (neg_not_mem_halfSet q hodd b₂.2)
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ({1, -1} : Finset (ZMod q)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two


private lemma furediBip_card_edges (hodd : Odd q) :
    (furediBip q).edgeFinset.card = (q ^ 3 - q) / 2 := by
  have hdegL : ∀ a : halfSet q, (furediBip q).degree (Sum.inl a) = q := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (furediBip q).neighborFinset (Sum.inl a) =
        ((Finset.univ : Finset (halfSet q)).filter (fun b =>
          a.1.1 * b.1.1 + a.1.2 * b.1.2 = 1 ∨ a.1.1 * b.1.1 + a.1.2 * b.1.2 = -1)).image Sum.inr := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases u with
      | inl x => simp [furediBip]
      | inr b => simp [furediBip]
    rw [hbij, Finset.card_image_of_injective _ Sum.inr_injective]
    exact furediBip_deg_left q hodd a
  have hdegR : ∀ b : halfSet q, (furediBip q).degree (Sum.inr b) = q := by
    intro b
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (furediBip q).neighborFinset (Sum.inr b) =
        ((Finset.univ : Finset (halfSet q)).filter (fun a =>
          b.1.1 * a.1.1 + b.1.2 * a.1.2 = 1 ∨ b.1.1 * a.1.1 + b.1.2 * a.1.2 = -1)).image Sum.inl := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases u with
      | inl a =>
        simp only [furediBip, Sum.inl.injEq, exists_eq_right]
        rw [mul_comm a.1.1 b.1.1, mul_comm a.1.2 b.1.2]
      | inr x => simp [furediBip]
    rw [hbij, Finset.card_image_of_injective _ Sum.inl_injective]
    exact furediBip_deg_left q hodd b
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (furediBip q)
  rw [Fintype.sum_sum_type] at hsum
  simp only [hdegL, hdegR, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hsum
  have hcard := card_halfSet q hodd
  have hmul : (halfSet q).card * q + (halfSet q).card * q = q ^ 3 - q := by
    have h1 : (halfSet q).card * q + (halfSet q).card * q = (2 * (halfSet q).card) * q := by ring
    rw [h1, hcard, Nat.sub_mul, one_mul]
    have hq3 : q ^ 2 * q = q ^ 3 := by ring
    rw [hq3]
  omega

private lemma furediBip_noFive (hodd : Odd q) :
    ∀ s : Finset (halfSet q ⊕ halfSet q), s.card = 5 →
      ∃ v ∈ s, (s.filter (fun w => (furediBip q).Adj v w)).card ≤ 1 := by
  intro s hs
  let sL := s.filter (fun u => u.isLeft)
  let sR := s.filter (fun u => u.isRight)
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [Finset.mem_filter] at h1 h2
    cases u <;> simp at h1 h2
  have hunion : sL ∪ sR = s := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, sL, sR]
    cases u <;> simp
  have hsum : sL.card + sR.card = 5 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hs]
  have haux : ∀ (s1 s2 : Finset (halfSet q ⊕ halfSet q))
      (h1sub : s1 ⊆ s) (h2sub : s2 ⊆ s)
      (h1le : s1.card ≤ 2) (h2ge : 3 ≤ s2.card)
      (hnb : ∀ v ∈ s2, s.filter (fun w => (furediBip q).Adj v w) ⊆ s1)
      (hcom : ∀ v₁ ∈ s1, ∀ v₂ ∈ s1, v₁ ≠ v₂ →
        (s2.filter (fun w => (furediBip q).Adj v₁ w ∧ (furediBip q).Adj v₂ w)).card ≤ 2),
      ∃ v ∈ s, (s.filter (fun w => (furediBip q).Adj v w)).card ≤ 1 := by
    intro s1 s2 h1sub h2sub h1le h2ge hnb hcom
    by_cases hle1 : s1.card ≤ 1
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < s2.card)
      exact ⟨v, h2sub hv, (Finset.card_le_card (hnb v hv)).trans hle1⟩
    · have hcard2 : s1.card = 2 := by omega
      obtain ⟨v₁, v₂, hne, hs1eq⟩ := Finset.card_eq_two.mp hcard2
      by_contra hno
      push Not at hno
      have hall : s2 ⊆ s2.filter (fun w => (furediBip q).Adj v₁ w ∧ (furediBip q).Adj v₂ w) := by
        intro w hw
        rw [Finset.mem_filter]
        refine ⟨hw, ?_⟩
        have hgt1 : 1 < (s.filter (fun u => (furediBip q).Adj w u)).card := hno w (h2sub hw)
        have hsub : s.filter (fun u => (furediBip q).Adj w u) ⊆ s1 := hnb w hw
        have heq : s.filter (fun u => (furediBip q).Adj w u) = s1 :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hv1 : v₁ ∈ s.filter (fun u => (furediBip q).Adj w u) := by rw [heq, hs1eq]; simp
        have hv2 : v₂ ∈ s.filter (fun u => (furediBip q).Adj w u) := by rw [heq, hs1eq]; simp
        rw [Finset.mem_filter] at hv1 hv2
        exact ⟨hv1.2.symm, hv2.2.symm⟩
      have hle2 := hcom v₁ (by rw [hs1eq]; simp) v₂ (by rw [hs1eq]; simp) hne
      have h3le := Finset.card_le_card hall
      omega
  by_cases hL : sL.card ≤ 2
  · refine haux sL sR (Finset.filter_subset _ _) (Finset.filter_subset _ _) hL (by omega) ?_ ?_
    · intro v hv w hw
      rw [Finset.mem_filter] at hv hw ⊢
      refine ⟨hw.1, ?_⟩
      cases v <;> cases w <;> simp [furediBip] at hv hw ⊢
    · intro v₁ hv₁ v₂ hv₂ hne
      rw [Finset.mem_filter] at hv₁ hv₂
      cases v₁ with
      | inr _ => simp at hv₁
      | inl a₁ =>
        cases v₂ with
        | inr _ => simp at hv₂
        | inl a₂ =>
          have ha : a₁ ≠ a₂ := fun h => hne (congrArg Sum.inl h)
          let T := (Finset.univ : Finset (halfSet q)).filter (fun b =>
            (a₁.1.1 * b.1.1 + a₁.1.2 * b.1.2 = 1 ∨ a₁.1.1 * b.1.1 + a₁.1.2 * b.1.2 = -1) ∧
            (a₂.1.1 * b.1.1 + a₂.1.2 * b.1.2 = 1 ∨ a₂.1.1 * b.1.1 + a₂.1.2 * b.1.2 = -1))
          have hsub : sR.filter (fun w => (furediBip q).Adj (Sum.inl a₁) w ∧ (furediBip q).Adj (Sum.inl a₂) w) ⊆
              T.image Sum.inr := by
            intro w hw
            rw [Finset.mem_filter] at hw
            cases w with
            | inl _ => simp [furediBip] at hw
            | inr b =>
              rw [Finset.mem_image]
              exact ⟨b, by simp [T, furediBip] at hw ⊢; exact hw.2, rfl⟩
          calc (sR.filter _).card ≤ (T.image Sum.inr).card := Finset.card_le_card hsub
            _ = T.card := Finset.card_image_of_injective _ Sum.inr_injective
            _ ≤ 2 := furediBip_common_le_two q hodd a₁ a₂ ha
  · refine haux sR sL (Finset.filter_subset _ _) (Finset.filter_subset _ _) (by omega) (by omega) ?_ ?_
    · intro v hv w hw
      rw [Finset.mem_filter] at hv hw ⊢
      refine ⟨hw.1, ?_⟩
      cases v <;> cases w <;> simp [furediBip] at hv hw ⊢
    · intro v₁ hv₁ v₂ hv₂ hne
      rw [Finset.mem_filter] at hv₁ hv₂
      cases v₁ with
      | inl _ => simp at hv₁
      | inr b₁ =>
        cases v₂ with
        | inl _ => simp at hv₂
        | inr b₂ =>
          have hb : b₁ ≠ b₂ := fun h => hne (congrArg Sum.inr h)
          let T' := (Finset.univ : Finset (halfSet q)).filter (fun a =>
            (b₁.1.1 * a.1.1 + b₁.1.2 * a.1.2 = 1 ∨ b₁.1.1 * a.1.1 + b₁.1.2 * a.1.2 = -1) ∧
            (b₂.1.1 * a.1.1 + b₂.1.2 * a.1.2 = 1 ∨ b₂.1.1 * a.1.1 + b₂.1.2 * a.1.2 = -1))
          have hsub : sL.filter (fun w => (furediBip q).Adj (Sum.inr b₁) w ∧ (furediBip q).Adj (Sum.inr b₂) w) ⊆
              T'.image Sum.inl := by
            intro w hw
            rw [Finset.mem_filter] at hw
            cases w with
            | inr _ => simp [furediBip] at hw
            | inl a =>
              rw [Finset.mem_image]
              refine ⟨a, ?_, rfl⟩
              simp only [T', Finset.mem_filter, Finset.mem_univ, true_and]
              have h1 := hw.2.1
              have h2 := hw.2.2
              simp only [furediBip] at h1 h2
              rw [mul_comm a.1.1 b₁.1.1, mul_comm a.1.2 b₁.1.2] at h1
              rw [mul_comm a.1.1 b₂.1.1, mul_comm a.1.2 b₂.1.2] at h2
              exact ⟨h1, h2⟩
          calc (sL.filter _).card ≤ (T'.image Sum.inl).card := Finset.card_le_card hsub
            _ = T'.card := Finset.card_image_of_injective _ Sum.inl_injective
            _ ≤ 2 := furediBip_common_le_two q hodd b₁ b₂ hb

lemma exists_good_graph_furedi (hodd : Odd q) (n : ℕ) (hqn : q ^ 2 - 1 ≤ n) :
    ∃ H : SimpleGraph (Fin n), NoFiveMinDegTwo H ∧ H.edgeFinset.card = (q ^ 3 - q) / 2 := by
  have hcardV : Fintype.card (halfSet q ⊕ halfSet q) = q ^ 2 - 1 := by
    rw [Fintype.card_sum, Fintype.card_coe]
    have := card_halfSet q hodd
    omega
  let e : (halfSet q ⊕ halfSet q) ≃ Fin (q ^ 2 - 1) := Fintype.equivFinOfCardEq hcardV
  let emb : (halfSet q ⊕ halfSet q) ↪ Fin n :=
    e.toEmbedding.trans ⟨Fin.castLE hqn, Fin.castLE_injective hqn⟩
  let H : SimpleGraph (Fin n) :=
    { Adj := fun u v => ∃ a b : halfSet q ⊕ halfSet q, emb a = u ∧ emb b = v ∧ (furediBip q).Adj a b
      symm := ⟨fun u v ⟨a, b, ha, hb, hadj⟩ => ⟨b, a, hb, ha, hadj.symm⟩⟩
      loopless := ⟨fun u ⟨a, b, ha, hb, hadj⟩ => (furediBip q).loopless.irrefl a (by
        have : a = b := emb.injective (ha.trans hb.symm)
        rwa [← this] at hadj)⟩ }
  refine ⟨H, ?_, ?_⟩
  · intro s hs
    by_cases hall : ∀ v ∈ s, ∃ a : halfSet q ⊕ halfSet q, emb a = v
    · let s' : Finset (halfSet q ⊕ halfSet q) := Finset.univ.filter (fun a => emb a ∈ s)
      have himg : s'.image emb = s := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, s']
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hv; obtain ⟨a, rfl⟩ := hall v hv; exact ⟨a, hv, rfl⟩
      have hs'card : s'.card = 5 := by
        rw [← Finset.card_image_of_injective s' emb.injective, himg, hs]
      obtain ⟨a, ha, hdeg⟩ := furediBip_noFive q hodd s' hs'card
      refine ⟨emb a, (Finset.mem_filter.mp ha).2, ?_⟩
      have hcard_eq : ∀ d : DecidablePred (fun w => H.Adj (emb a) w),
          (@Finset.filter (Fin n) (fun w => H.Adj (emb a) w) d s).card =
          (s'.filter (fun b => (furediBip q).Adj a b)).card := by
        intro d
        rw [← Finset.card_image_of_injective _ emb.injective]
        congr 1
        ext w
        simp only [Finset.mem_filter, Finset.mem_image, s', Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hw, ⟨a', b', ha', hb', hadj⟩⟩
          have haeq : a' = a := emb.injective ha'
          rw [haeq] at hadj
          exact ⟨b', ⟨by rwa [hb'], hadj⟩, hb'⟩
        · rintro ⟨b', ⟨hb', hadj⟩, rfl⟩
          exact ⟨hb', ⟨a, b', rfl, rfl, hadj⟩⟩
      rw [hcard_eq]
      exact hdeg
    · push Not at hall
      obtain ⟨v, hv, hnot⟩ := hall
      refine ⟨v, hv, ?_⟩
      have hempty : ∀ d : DecidablePred (fun w => H.Adj v w),
          @Finset.filter (Fin n) (fun w => H.Adj v w) d s = ∅ := by
        intro d
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [Finset.mem_filter] at hw
        rcases hw.2 with ⟨a, _, ha, _, _⟩
        exact hnot a ha
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le 1
  · rw [← furediBip_card_edges q hodd,
      ← Finset.card_image_of_injective _ (Sym2.map.injective emb.injective)]
    congr 1
    ext e'
    refine Sym2.ind (fun u v => ?_) e'
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image]
    constructor
    · rintro ⟨a, b, rfl, rfl, hadj⟩
      exact ⟨s(a, b), hadj, rfl⟩
    · rintro ⟨e0, he0, heq⟩
      revert he0 heq
      refine Sym2.ind (fun a b hadj heq => ?_) e0
      change s(emb a, emb b) = s(u, v) at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a, b, rfl, rfl, hadj⟩
      · exact ⟨b, a, rfl, rfl, hadj.symm⟩

end Furedi

-- ============================================================
-- Part 1: Unconditional Upper Bound e(H) <= (1/2 + eps) n^(3/2)
-- ============================================================

section UpperBound

private lemma contradict_of_five {n : ℕ} {H : SimpleGraph (Fin n)} (hH : NoFiveMinDegTwo H)
    (s : Finset (Fin n)) (hs : s.card = 5)
    (hdeg : ∀ v ∈ s, ∃ u ∈ s, ∃ w ∈ s, u ≠ w ∧ H.Adj v u ∧ H.Adj v w) : False := by
  obtain ⟨v, hv, hle1⟩ := hH s hs
  obtain ⟨u, hu, w, hw, hne, hvu, hvw⟩ := hdeg v hv
  have hsub : ({u, w} : Finset (Fin n)) ⊆ s.filter (fun x => H.Adj v x) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter]
    rcases hx with rfl | rfl
    · exact ⟨hu, hvu⟩
    · exact ⟨hw, hvw⟩
  have h2 : 2 ≤ (s.filter (fun x => H.Adj v x)).card := by
    calc 2 = ({u, w} : Finset (Fin n)).card := (Finset.card_pair hne).symm
      _ ≤ (s.filter (fun x => H.Adj v x)).card := Finset.card_le_card hsub
  omega

private def triGraph {n : ℕ} (H : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := H.Adj u v ∧ ∃ w : Fin n, H.Adj u w ∧ H.Adj v w
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨w, h1, h2⟩ := h.2; ⟨w, h2, h1⟩⟩⟩
  loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩

private lemma exists_exit_edge {n : ℕ} (T : SimpleGraph (Fin n)) (A : Finset (Fin n))
    {v y : Fin n} (hv : v ∈ A) (hy : y ∉ A) (hreach : T.Reachable v y) :
    ∃ a ∈ A, ∃ b ∉ A, T.Adj a b := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact absurd hv hy
  | @cons u w z hadj p ih =>
    by_cases hw : w ∈ A
    · exact ih hw hy
    · exact ⟨u, hv, w, hw, hadj⟩

private lemma triGraph_reachable_card_le_four {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : NoFiveMinDegTwo H) (v : Fin n) :
    (Finset.univ.filter (fun u => (triGraph H).Reachable v u)).card ≤ 4 := by
  set T := triGraph H
  set R := Finset.univ.filter (fun u => T.Reachable v u)
  by_contra hgt
  have hge5 : 5 ≤ R.card := by omega
  have hvR : v ∈ R := by simp [R]
  have hne_v : (R.erase v).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvR]; omega)
  obtain ⟨y0, hy0⟩ := hne_v
  rw [Finset.mem_erase] at hy0
  have hy0R : T.Reachable v y0 := (Finset.mem_filter.mp hy0.2).2
  obtain ⟨v', hv', a, ha_not, hva⟩ := exists_exit_edge T {v} (Finset.mem_singleton_self v)
    (by simp [hy0.1]) hy0R
  rw [Finset.mem_singleton] at hv'
  rw [hv'] at hva
  obtain ⟨hvaH, b, hvbH, habH⟩ := hva
  have hne_va : v ≠ a := H.ne_of_adj hvaH
  have hne_vb : v ≠ b := H.ne_of_adj hvbH
  have hne_ab : a ≠ b := H.ne_of_adj habH
  let t0 : Finset (Fin n) := {v, a, b}
  have ht0_card : t0.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_va, hne_vb]), Finset.card_pair hne_ab]
  have ht0_deg : ∀ x ∈ t0, ∃ p ∈ t0, ∃ q ∈ t0, p ≠ q ∧ H.Adj x p ∧ H.Adj x q := by
    intro x hx
    simp only [t0, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨a, by simp [t0], b, by simp [t0], hne_ab, hvaH, hvbH⟩
    · exact ⟨v, by simp [t0], b, by simp [t0], hne_vb, hvaH.symm, habH⟩
    · exact ⟨v, by simp [t0], a, by simp [t0], hne_va, hvbH.symm, habH.symm⟩
  have hex1 : (R \ t0).Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_sdiff_add_card_inter R t0
    have hle : (R ∩ t0).card ≤ t0.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨y1, hy1⟩ := hex1
  rw [Finset.mem_sdiff] at hy1
  obtain ⟨x, hx_t0, y, hy_not, hxyT⟩ := exists_exit_edge T t0 (by simp [t0]) hy1.2 (Finset.mem_filter.mp hy1.1).2
  obtain ⟨hxyH, z, hxzH, hyzH⟩ := hxyT
  have hne_xy : x ≠ y := H.ne_of_adj hxyH
  have hne_xz : x ≠ z := H.ne_of_adj hxzH
  have hne_yz : y ≠ z := H.ne_of_adj hyzH
  by_cases hz : z ∈ t0
  · let S : Finset (Fin n) := insert y t0
    have hS_card : S.card = 4 := by rw [Finset.card_insert_of_notMem hy_not, ht0_card]
    have hS_deg : ∀ q ∈ S, ∃ p1 ∈ S, ∃ p2 ∈ S, p1 ≠ p2 ∧ H.Adj q p1 ∧ H.Adj q p2 := by
      intro q hq
      rw [Finset.mem_insert] at hq
      rcases hq with rfl | hqt
      · exact ⟨x, Finset.mem_insert_of_mem hx_t0, z, Finset.mem_insert_of_mem hz,
          hne_xz, hxyH.symm, hyzH⟩
      · obtain ⟨p1, hp1, p2, hp2, hne, h1, h2⟩ := ht0_deg q hqt
        exact ⟨p1, Finset.mem_insert_of_mem hp1, p2, Finset.mem_insert_of_mem hp2, hne, h1, h2⟩
    have hex2 : (R \ S).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.card_sdiff_add_card_inter R S
      have hle : (R ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨y2, hy2⟩ := hex2
    rw [Finset.mem_sdiff] at hy2
    obtain ⟨u, huS, w, hw_not, huwT⟩ := exists_exit_edge T S
      (Finset.mem_insert_of_mem (by simp [t0])) hy2.2 (Finset.mem_filter.mp hy2.1).2
    obtain ⟨huwH, r, hurH, hwrH⟩ := huwT
    have hne_ur : u ≠ r := H.ne_of_adj hurH
    have hne_wr : w ≠ r := H.ne_of_adj hwrH
    have hne_uw : u ≠ w := H.ne_of_adj huwH
    by_cases hr : r ∈ S
    · apply contradict_of_five hH (insert w S) (by rw [Finset.card_insert_of_notMem hw_not, hS_card])
      intro q hq
      rw [Finset.mem_insert] at hq
      rcases hq with rfl | hqS
      · exact ⟨u, Finset.mem_insert_of_mem huS, r, Finset.mem_insert_of_mem hr,
          hne_ur, huwH.symm, hwrH⟩
      · obtain ⟨p1, hp1, p2, hp2, hne, h1, h2⟩ := hS_deg q hqS
        exact ⟨p1, Finset.mem_insert_of_mem hp1, p2, Finset.mem_insert_of_mem hp2, hne, h1, h2⟩
    · have htri : ∃ t : Finset (Fin n), t ⊆ S ∧ t.card = 3 ∧ u ∈ t ∧
          ∀ q ∈ t, ∃ p1 ∈ t, ∃ p2 ∈ t, p1 ≠ p2 ∧ H.Adj q p1 ∧ H.Adj q p2 := by
        rw [Finset.mem_insert] at huS
        rcases huS with rfl | hut
        · refine ⟨{x, u, z}, ?_, ?_, by simp, ?_⟩
          · intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with hq | hq | hq
            · rw [hq]; exact Finset.mem_insert_of_mem hx_t0
            · rw [hq]; exact Finset.mem_insert_self u t0
            · rw [hq]; exact Finset.mem_insert_of_mem hz
          · rw [Finset.card_insert_of_notMem (by simp [hne_xy, hne_xz]), Finset.card_pair hne_yz]
          · intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with hq | hq | hq
            · rw [hq]; exact ⟨u, by simp, z, by simp, hne_yz, hxyH, hxzH⟩
            · rw [hq]; exact ⟨x, by simp, z, by simp, hne_xz, hxyH.symm, hyzH⟩
            · rw [hq]; exact ⟨x, by simp, u, by simp, hne_xy, hxzH.symm, hyzH.symm⟩
        · exact ⟨t0, Finset.subset_insert y t0, ht0_card, hut, ht0_deg⟩
      obtain ⟨t, htS, ht3, hut, htdeg⟩ := htri
      have hw_not_t : w ∉ t := fun h => hw_not (htS h)
      have hr_not_t : r ∉ t := fun h => hr (htS h)
      apply contradict_of_five hH (insert w (insert r t))
        (by rw [Finset.card_insert_of_notMem (by simp [hne_wr, hw_not_t]),
                Finset.card_insert_of_notMem hr_not_t, ht3])
      intro q hq
      simp only [Finset.mem_insert] at hq
      rcases hq with rfl | rfl | hqt
      · exact ⟨u, by simp [hut], r, by simp, hne_ur, huwH.symm, hwrH⟩
      · exact ⟨u, by simp [hut], w, by simp, hne_uw, hurH.symm, hwrH.symm⟩
      · obtain ⟨p1, hp1, p2, hp2, hne, h1, h2⟩ := htdeg q hqt
        exact ⟨p1, by simp [hp1], p2, by simp [hp2], hne, h1, h2⟩
  · apply contradict_of_five hH (insert y (insert z t0))
      (by rw [Finset.card_insert_of_notMem (by simp [hne_yz, hy_not]),
              Finset.card_insert_of_notMem hz, ht0_card])
    intro q hq
    simp only [Finset.mem_insert] at hq
    rcases hq with rfl | rfl | hqt
    · exact ⟨x, by simp [hx_t0], z, by simp, hne_xz, hxyH.symm, hyzH⟩
    · exact ⟨x, by simp [hx_t0], y, by simp, hne_xy, hxzH.symm, hyzH.symm⟩
    · obtain ⟨p1, hp1, p2, hp2, hne, h1, h2⟩ := ht0_deg q hqt
      exact ⟨p1, by simp [hp1], p2, by simp [hp2], hne, h1, h2⟩

private lemma triGraph_edges_le {n : ℕ} {H : SimpleGraph (Fin n)} (hH : NoFiveMinDegTwo H) :
    (triGraph H).edgeFinset.card ≤ 2 * n := by
  have hdeg : ∀ v : Fin n, (triGraph H).degree v ≤ 3 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    set R := Finset.univ.filter (fun u => (triGraph H).Reachable v u)
    have hsub : (triGraph H).neighborFinset v ⊆ R.erase v := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      rw [Finset.mem_erase, Finset.mem_filter]
      exact ⟨((triGraph H).ne_of_adj hu).symm, Finset.mem_univ u, SimpleGraph.Adj.reachable hu⟩
    have hvR : v ∈ R := by simp [R]
    have h4 : R.card ≤ 4 := by convert triGraph_reachable_card_le_four hH v
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hvR] at hle
    omega
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (triGraph H)
  have hbd : ∑ v : Fin n, (triGraph H).degree v ≤ ∑ _v : Fin n, 3 :=
    Finset.sum_le_sum fun v _ => hdeg v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hbd
  omega

private def triFreePart {n : ℕ} (H : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := H.Adj u v ∧ ¬ (triGraph H).Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ht => h.2 ht.symm⟩⟩
  loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩

private lemma triFreePart_noFive {n : ℕ} {H : SimpleGraph (Fin n)} (hH : NoFiveMinDegTwo H) :
    NoFiveMinDegTwo (triFreePart H) := by
  intro s hs
  obtain ⟨v, hv, hle⟩ := hH s hs
  refine ⟨v, hv, ?_⟩
  have hsub : s.filter (fun w => (triFreePart H).Adj v w) ⊆ s.filter (fun w => H.Adj v w) := by
    intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1⟩
  refine (Finset.card_le_card hsub).trans ?_
  convert hle using 2

private lemma triFreePart_tri_free {n : ℕ} (H : SimpleGraph (Fin n)) {u v w : Fin n}
    (h1 : (triFreePart H).Adj u v) (h2 : (triFreePart H).Adj v w) : ¬ (triFreePart H).Adj u w := by
  intro h3
  exact h1.2 ⟨h1.1, w, h3.1, h2.1⟩

private lemma card_edges_triFreePart_add {n : ℕ} (H : SimpleGraph (Fin n)) :
    (triFreePart H).edgeFinset.card + (triGraph H).edgeFinset.card = H.edgeFinset.card := by
  have hdisj : Disjoint (triFreePart H).edgeFinset (triGraph H).edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [SimpleGraph.mem_edgeFinset] at he1 he2
    revert he1 he2
    refine Sym2.ind (fun u v h1 h2 => h1.2 h2) e
  have hunion : (triFreePart H).edgeFinset ∪ (triGraph H).edgeFinset = H.edgeFinset := by
    ext e
    simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
    refine Sym2.ind (fun u v => ?_) e
    simp only [SimpleGraph.mem_edgeSet, triFreePart]
    constructor
    · rintro (h | h); exact h.1; exact h.1
    · intro h
      by_cases ht : (triGraph H).Adj u v
      · exact Or.inr ht
      · exact Or.inl ⟨h, ht⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma common_neighbors_le_two {n : ℕ} {H : SimpleGraph (Fin n)} (hH : NoFiveMinDegTwo H)
    {u v : Fin n} (hne : u ≠ v) :
    (H.neighborFinset u ∩ H.neighborFinset v).card ≤ 2 := by
  by_contra hgt
  have h2lt : 2 < (H.neighborFinset u ∩ H.neighborFinset v).card := by omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h2lt
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx hy hz
  have hux : u ≠ x := H.ne_of_adj hx.1
  have huy : u ≠ y := H.ne_of_adj hy.1
  have huz : u ≠ z := H.ne_of_adj hz.1
  have hvx : v ≠ x := H.ne_of_adj hx.2
  have hvy : v ≠ y := H.ne_of_adj hy.2
  have hvz : v ≠ z := H.ne_of_adj hz.2
  let s : Finset (Fin n) := {u, v, x, y, z}
  have hs5 : s.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hne, hux, huy, huz]),
        Finset.card_insert_of_notMem (by simp [hvx, hvy, hvz]),
        Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_pair hyz]
  apply contradict_of_five hH s hs5
  intro q hq
  simp only [s, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨x, by simp [s], y, by simp [s], hxy, hx.1, hy.1⟩
  · exact ⟨x, by simp [s], y, by simp [s], hxy, hx.2, hy.2⟩
  · exact ⟨u, by simp [s], v, by simp [s], hne, hx.1.symm, hx.2.symm⟩
  · exact ⟨u, by simp [s], v, by simp [s], hne, hy.1.symm, hy.2.symm⟩
  · exact ⟨u, by simp [s], v, by simp [s], hne, hz.1.symm, hz.2.symm⟩

private lemma upper_bound_triFree {n : ℕ} {H : SimpleGraph (Fin n)} (hH : NoFiveMinDegTwo H)
    (htri : ∀ u v w : Fin n, H.Adj u v → H.Adj v w → ¬ H.Adj u w) :
    let e : ℝ := (H.edgeFinset.card : ℝ)
    8 * e ^ 3 ≤ 2 * (n : ℝ) ^ 3 * e + 2 * (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 2 * e := by
  intro e
  let N2 : Fin n → Finset (Fin n) := fun v =>
    Finset.univ.filter (fun w => w ≠ v ∧ ¬ H.Adj v w ∧ ∃ x, H.Adj v x ∧ H.Adj x w)
  let fv : Fin n → ℕ := fun v => ∑ x ∈ H.neighborFinset v, (H.degree x - 1)
  have hStepA : ∀ v : Fin n, fv v ≤ 2 * (N2 v).card := by
    intro v
    let P := (H.neighborFinset v).sigma (fun x => (H.neighborFinset x).erase v)
    have hPcard : P.card = fv v := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [SimpleGraph.mem_neighborFinset] at hx
      have hvx : v ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset H x v).2 (hx.symm)
      rw [Finset.card_erase_of_mem hvx, SimpleGraph.card_neighborFinset_eq_degree]
    have hmap : ∀ p ∈ P, p.2 ∈ N2 v := by
      intro p hp
      rw [Finset.mem_sigma, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset] at hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hp.2.1, ?_, p.1, hp.1, hp.2.2⟩
      exact htri v p.1 p.2 hp.1 hp.2.2
    have hfib : ∀ w ∈ N2 v, (P.filter (fun p => p.2 = w)).card ≤ 2 := by
      intro w hw
      rw [Finset.mem_filter] at hw
      have hsub : (P.filter (fun p => p.2 = w)).image Sigma.fst ⊆ H.neighborFinset v ∩ H.neighborFinset w := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨⟨x', w'⟩, hmem, rfl⟩
        rw [Finset.mem_filter] at hmem
        rcases hmem with ⟨hmem1, hweq⟩
        dsimp only at hweq
        subst hweq
        rw [Finset.mem_sigma, SimpleGraph.mem_neighborFinset,
          Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hmem1
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact ⟨hmem1.1, hmem1.2.2.symm⟩
      have hinj : Set.InjOn Sigma.fst (P.filter (fun p => p.2 = w) : Set ((_ : Fin n) × Fin n)) := by
        rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hfst
        rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
        dsimp only at hfst h1 h2
        subst hfst
        rw [h1.2, h2.2]
      calc (P.filter (fun p => p.2 = w)).card
          = ((P.filter (fun p => p.2 = w)).image Sigma.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (H.neighborFinset v ∩ H.neighborFinset w).card := Finset.card_le_card hsub
        _ ≤ 2 := common_neighbors_le_two hH hw.2.1.symm
    rw [← hPcard]
    calc P.card = ∑ w ∈ N2 v, (P.filter (fun p => p.2 = w)).card := by
          rw [← Finset.card_eq_sum_card_fiberwise (fun p hp => hmap p hp)]
      _ ≤ ∑ _w ∈ N2 v, 2 := Finset.sum_le_sum hfib
      _ = 2 * (N2 v).card := by simp [mul_comm]
  have hStepB : ∀ u v : Fin n, H.Adj u v → fv u + fv v ≤ 2 * n := by
    intro u v huv
    have hdisj : Disjoint (N2 u) (N2 v) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      rw [Finset.mem_filter] at hwu hwv
      obtain ⟨_, hwu_ne, hwu_nadj, x, hux, hxw⟩ := hwu
      obtain ⟨_, hwv_ne, hwv_nadj, y, hvy, hyw⟩ := hwv
      have huv_ne : u ≠ v := H.ne_of_adj huv
      have hux_ne : u ≠ x := H.ne_of_adj hux
      have hxw_ne : x ≠ w := H.ne_of_adj hxw
      have hvx_ne : v ≠ x := fun h => hwv_nadj (by rwa [h])
      have hvy_ne : v ≠ y := H.ne_of_adj hvy
      have hyw_ne : y ≠ w := H.ne_of_adj hyw
      have huy_ne : u ≠ y := fun h => hwu_nadj (by rwa [h])
      have hxy_ne : x ≠ y := fun h => htri u x v hux (by rw [h]; exact hvy.symm) huv
      let s : Finset (Fin n) := {u, v, x, y, w}
      have hs5 : s.card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [huv_ne, hux_ne, huy_ne, hwu_ne.symm]),
            Finset.card_insert_of_notMem (by simp [hvx_ne, hvy_ne, hwv_ne.symm]),
            Finset.card_insert_of_notMem (by simp [hxy_ne, hxw_ne]),
            Finset.card_pair hyw_ne]
      apply contradict_of_five hH s hs5
      intro q hq
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨v, by simp [s], x, by simp [s], hvx_ne, huv, hux⟩
      · exact ⟨u, by simp [s], y, by simp [s], huy_ne, huv.symm, hvy⟩
      · exact ⟨u, by simp [s], w, by simp [s], hwu_ne.symm, hux.symm, hxw⟩
      · exact ⟨v, by simp [s], w, by simp [s], hwv_ne.symm, hvy.symm, hyw⟩
      · exact ⟨x, by simp [s], y, by simp [s], hxy_ne, hxw.symm, hyw.symm⟩
    have hcard_union : (N2 u).card + (N2 v).card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc (N2 u ∪ N2 v).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    have hA1 := hStepA u
    have hA2 := hStepA v
    omega
  let Edir : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter (fun p => H.Adj p.1 p.2)
  let embU : Fin n → (Fin n ↪ Fin n × Fin n) := fun u =>
    ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩
  have hbi : Edir = Finset.univ.biUnion (fun u => (H.neighborFinset u).map (embU u)) := by
    ext ⟨u, v⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, Finset.mem_map, SimpleGraph.mem_neighborFinset]
    constructor
    · intro h
      exact ⟨u, v, h, rfl⟩
    · rintro ⟨a, b, h, hab⟩
      have h1 : a = u := (Prod.mk.inj hab).1
      have h2 : b = v := (Prod.mk.inj hab).2
      subst h1; subst h2; exact h
  have hdisj_bi : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun u => (H.neighborFinset u).map (embU u)) := by
    intro u1 _ u2 _ hne
    change Disjoint ((H.neighborFinset u1).map (embU u1)) ((H.neighborFinset u2).map (embU u2))
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map, embU] at hp1 hp2
    rcases hp1 with ⟨v1, _, rfl⟩
    rcases hp2 with ⟨v2, _, h⟩
    exact hne (Prod.mk.inj h).1.symm
  have hEdir_card : Edir.card = 2 * H.edgeFinset.card := by
    rw [hbi, Finset.card_biUnion hdisj_bi]
    simp_rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
    exact SimpleGraph.sum_degrees_eq_twice_card_edges H
  have hsum_Edir : ∀ (g : Fin n × Fin n → ℝ),
      ∑ p ∈ Edir, g p = ∑ u : Fin n, ∑ v ∈ H.neighborFinset u, g (u, v) := by
    intro g
    rw [hbi, Finset.sum_biUnion hdisj_bi]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_map]; rfl
  have hStepC : (∑ p ∈ Edir, (H.degree p.1 : ℝ) * (H.degree p.2 : ℝ)) ≤
      2 * (n : ℝ) * e + ∑ u : Fin n, (H.degree u : ℝ) ^ 2 := by
    have hsym : (∑ p ∈ Edir, (fv p.2 : ℝ)) = ∑ p ∈ Edir, (fv p.1 : ℝ) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Edir, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        exact hp.symm
      · intro p1 _ p2 _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [Edir, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        exact hp.symm
      · intro _ _; rfl
    have hsumB : (∑ p ∈ Edir, ((fv p.1 : ℝ) + (fv p.2 : ℝ))) ≤ 2 * (n : ℝ) * (Edir.card : ℝ) := by
      calc ∑ p ∈ Edir, ((fv p.1 : ℝ) + (fv p.2 : ℝ))
          ≤ ∑ _p ∈ Edir, (2 * (n : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hadj : H.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
            exact_mod_cast hStepB p.1 p.2 hadj
        _ = 2 * (n : ℝ) * (Edir.card : ℝ) := by simp [mul_comm]
    rw [Finset.sum_add_distrib, hsym] at hsumB
    have hle_ufv : (∑ u : Fin n, (H.degree u : ℝ) * (fv u : ℝ)) ≤ 2 * (n : ℝ) * e := by
      have h1 : (∑ p ∈ Edir, (fv p.1 : ℝ)) = ∑ u : Fin n, (H.degree u : ℝ) * (fv u : ℝ) := by
        rw [hsum_Edir]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only
        rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      have hE : (Edir.card : ℝ) = 2 * e := by dsimp only [e]; exact_mod_cast hEdir_card
      rw [h1, hE] at hsumB
      linarith
    have hexpand : (∑ u : Fin n, (H.degree u : ℝ) * (fv u : ℝ)) =
        (∑ p ∈ Edir, (H.degree p.1 : ℝ) * (H.degree p.2 : ℝ)) - ∑ u : Fin n, (H.degree u : ℝ) ^ 2 := by
      rw [hsum_Edir]
      have hinner : ∀ u : Fin n, (H.degree u : ℝ) * (fv u : ℝ) =
          (∑ x ∈ H.neighborFinset u, (H.degree u : ℝ) * (H.degree x : ℝ)) - (H.degree u : ℝ) ^ 2 := by
        intro u
        have hfvR : (fv u : ℝ) = ∑ x ∈ H.neighborFinset u, ((H.degree x : ℝ) - 1) := by
          dsimp only [fv]
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [SimpleGraph.mem_neighborFinset] at hx
          have h1 : 1 ≤ H.degree x := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset H x u).2 (hx.symm)⟩
          rw [Nat.cast_sub h1, Nat.cast_one]
        rw [hfvR, Finset.mul_sum]
        simp_rw [mul_sub, mul_one]
        rw [Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
          nsmul_eq_mul, ← sq]
      simp_rw [hinner, Finset.sum_sub_distrib]
    linarith
  have hStepD : (∑ u : Fin n, (H.degree u : ℝ) ^ 2) ≤ 2 * (n : ℝ) ^ 2 + 2 * e := by
    let offDiag : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2)
    let T3 := Finset.univ.sigma (fun u : Fin n =>
      (H.neighborFinset u ×ˢ H.neighborFinset u).filter (fun p => p.1 ≠ p.2))
    have hT3_left : T3.card = ∑ u : Fin n, H.degree u * (H.degree u - 1) := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun u _ => ?_
      have heq : (H.neighborFinset u ×ˢ H.neighborFinset u).filter (fun p => p.1 ≠ p.2) =
          (H.neighborFinset u).offDiag := by
        ext ⟨a, b⟩; simp [Finset.mem_offDiag, and_assoc]
      rw [heq, Finset.offDiag_card, SimpleGraph.card_neighborFinset_eq_degree]
      cases h : H.degree u with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; rw [mul_add, mul_one, Nat.add_sub_cancel]
    have hT3_right : T3.card ≤ 2 * n ^ 2 := by
      have hmap : ∀ t ∈ T3, t.2 ∈ offDiag := by
        intro t ht
        rw [Finset.mem_sigma, Finset.mem_filter] at ht
        simp [offDiag, ht.2.2]
      have hfib : ∀ p ∈ offDiag, (T3.filter (fun t => t.2 = p)).card ≤ 2 := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hsub : (T3.filter (fun t => t.2 = p)).image Sigma.fst ⊆
            H.neighborFinset p.1 ∩ H.neighborFinset p.2 := by
          intro u hu
          rw [Finset.mem_image] at hu
          rcases hu with ⟨⟨u', p'⟩, hmem, rfl⟩
          rw [Finset.mem_filter] at hmem
          rcases hmem with ⟨hmem1, hpeq⟩
          dsimp only at hpeq
          subst hpeq
          rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
            SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hmem1
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
          exact ⟨hmem1.2.1.1.symm, hmem1.2.1.2.symm⟩
        have hinj : Set.InjOn Sigma.fst (T3.filter (fun t => t.2 = p) : Set ((_ : Fin n) × (Fin n × Fin n))) := by
          rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hfst
          rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
          dsimp only at hfst h1 h2
          subst hfst
          rw [h1.2, h2.2]
        calc (T3.filter (fun t => t.2 = p)).card
            = ((T3.filter (fun t => t.2 = p)).image Sigma.fst).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (H.neighborFinset p.1 ∩ H.neighborFinset p.2).card := Finset.card_le_card hsub
          _ ≤ 2 := common_neighbors_le_two hH hp.2
      calc T3.card = ∑ p ∈ offDiag, (T3.filter (fun t => t.2 = p)).card := by
            rw [← Finset.card_eq_sum_card_fiberwise (fun t ht => hmap t ht)]
        _ ≤ ∑ _p ∈ offDiag, 2 := Finset.sum_le_sum hfib
        _ = 2 * offDiag.card := by simp [mul_comm]
        _ ≤ 2 * n ^ 2 := by
            have hoff : offDiag.card ≤ n ^ 2 := by
              calc offDiag.card ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).card :=
                    Finset.card_filter_le _ _
                _ = n ^ 2 := by simp [sq]
            omega
    have hnat : (∑ u : Fin n, H.degree u * H.degree u) ≤ 2 * n ^ 2 + 2 * H.edgeFinset.card := by
      have h1 : ∀ u : Fin n, H.degree u * H.degree u = H.degree u * (H.degree u - 1) + H.degree u := by
        intro u
        cases H.degree u with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; ring
      simp_rw [h1, Finset.sum_add_distrib]
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges H]
      omega
    have hcast : ((∑ u : Fin n, H.degree u * H.degree u : ℕ) : ℝ) ≤ ((2 * n ^ 2 + 2 * H.edgeFinset.card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    dsimp only [e]
    simpa only [sq] using hcast
  by_cases he0 : H.edgeFinset.card = 0
  · have hzero : e = 0 := by simp [e, he0]
    simp only [hzero, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_add, add_zero]
    positivity
  · have hepos : (0 : ℝ) < e := by
      dsimp only [e]; exact_mod_cast Nat.pos_of_ne_zero he0
    have hdpos : ∀ p ∈ Edir, (0 : ℝ) < (H.degree p.1 : ℝ) ∧ (0 : ℝ) < (H.degree p.2 : ℝ) := by
      intro p hp
      have hadj : H.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
      have h1 : 0 < H.degree p.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨p.2, (SimpleGraph.mem_neighborFinset H p.1 p.2).2 hadj⟩
      have h2 : 0 < H.degree p.2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨p.1, (SimpleGraph.mem_neighborFinset H p.2 p.1).2 (hadj.symm)⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hInv : (∑ p ∈ Edir, 1 / Real.sqrt ((H.degree p.1 : ℝ) * (H.degree p.2 : ℝ))) ≤ (n : ℝ) := by
      have hpt : ∀ p ∈ Edir, 1 / Real.sqrt ((H.degree p.1 : ℝ) * (H.degree p.2 : ℝ)) ≤
          (1 / (H.degree p.1 : ℝ) + 1 / (H.degree p.2 : ℝ)) / 2 := by
        intro p hp
        obtain ⟨h1, h2⟩ := hdpos p hp
        set a := 1 / Real.sqrt (H.degree p.1 : ℝ)
        set b := 1 / Real.sqrt (H.degree p.2 : ℝ)
        have ha : a ^ 2 = 1 / (H.degree p.1 : ℝ) := by
          dsimp only [a]; rw [div_pow, one_pow, Real.sq_sqrt h1.le]
        have hb : b ^ 2 = 1 / (H.degree p.2 : ℝ) := by
          dsimp only [b]; rw [div_pow, one_pow, Real.sq_sqrt h2.le]
        have hab : a * b = 1 / Real.sqrt ((H.degree p.1 : ℝ) * (H.degree p.2 : ℝ)) := by
          dsimp only [a, b]; rw [Real.sqrt_mul h1.le]; ring
        have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg _
        linarith
      have hsym_inv : (∑ p ∈ Edir, 1 / (H.degree p.2 : ℝ)) = ∑ p ∈ Edir, 1 / (H.degree p.1 : ℝ) := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Edir, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
          exact hp.symm
        · intro p1 _ p2 _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro p hp
          refine ⟨(p.2, p.1), ?_, rfl⟩
          simp only [Edir, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
          exact hp.symm
        · intro _ _; rfl
      have hsum_inv : (∑ p ∈ Edir, 1 / (H.degree p.1 : ℝ)) ≤ (n : ℝ) := by
        rw [hsum_Edir]
        calc ∑ u : Fin n, ∑ _v ∈ H.neighborFinset u, (1 / (H.degree u : ℝ))
            = ∑ u : Fin n, (H.degree u : ℝ) * (1 / (H.degree u : ℝ)) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
          _ ≤ ∑ _u : Fin n, (1 : ℝ) := by
              refine Finset.sum_le_sum fun u _ => ?_
              by_cases hd0 : H.degree u = 0
              · simp [hd0]
              · have hpos : (H.degree u : ℝ) ≠ 0 := by exact_mod_cast hd0
                rw [mul_one_div_cancel hpos]
          _ = (n : ℝ) := by simp
      calc ∑ p ∈ Edir, 1 / Real.sqrt ((H.degree p.1 : ℝ) * (H.degree p.2 : ℝ))
          ≤ ∑ p ∈ Edir, (1 / (H.degree p.1 : ℝ) + 1 / (H.degree p.2 : ℝ)) / 2 := Finset.sum_le_sum hpt
        _ = ((∑ p ∈ Edir, 1 / (H.degree p.1 : ℝ)) + (∑ p ∈ Edir, 1 / (H.degree p.2 : ℝ))) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ = ∑ p ∈ Edir, 1 / (H.degree p.1 : ℝ) := by rw [hsym_inv]; ring
        _ ≤ (n : ℝ) := hsum_inv
    set S1 := ∑ p ∈ Edir, Real.sqrt ((H.degree p.1 : ℝ) * (H.degree p.2 : ℝ))
    set S2 := ∑ p ∈ Edir, (H.degree p.1 : ℝ) * (H.degree p.2 : ℝ)
    have hCS1 : (Edir.card : ℝ) ^ 2 ≤ S1 * (n : ℝ) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Edir
        (fun p => Real.sqrt (Real.sqrt ((H.degree p.1 : ℝ) * (H.degree p.2 : ℝ))))
        (fun p => 1 / Real.sqrt (Real.sqrt ((H.degree p.1 : ℝ) * (H.degree p.2 : ℝ))))
      have hlhs : (∑ p ∈ Edir,
          Real.sqrt (Real.sqrt ((H.degree p.1 : ℝ) * (H.degree p.2 : ℝ))) *
          (1 / Real.sqrt (Real.sqrt ((H.degree p.1 : ℝ) * (H.degree p.2 : ℝ))))) = (Edir.card : ℝ) := by
        calc _ = ∑ _p ∈ Edir, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              obtain ⟨h1, h2⟩ := hdpos p hp
              have hpos : 0 < Real.sqrt (Real.sqrt ((H.degree p.1 : ℝ) * (H.degree p.2 : ℝ))) :=
                Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (mul_pos h1 h2))
              exact mul_one_div_cancel hpos.ne'
          _ = (Edir.card : ℝ) := by simp
      have hr1 : (∑ p ∈ Edir, (Real.sqrt (Real.sqrt ((H.degree p.1 : ℝ) * (H.degree p.2 : ℝ)))) ^ 2) = S1 := by
        refine Finset.sum_congr rfl fun p _ => Real.sq_sqrt (Real.sqrt_nonneg _)
      have hr2 : (∑ p ∈ Edir, (1 / Real.sqrt (Real.sqrt ((H.degree p.1 : ℝ) * (H.degree p.2 : ℝ)))) ^ 2) =
          ∑ p ∈ Edir, 1 / Real.sqrt ((H.degree p.1 : ℝ) * (H.degree p.2 : ℝ)) := by
        refine Finset.sum_congr rfl fun p _ => by rw [div_pow, one_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      rw [hlhs, hr1, hr2] at hcs
      have hS1nn : 0 ≤ S1 := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      exact hcs.trans (mul_le_mul_of_nonneg_left hInv hS1nn)
    have hCS2 : S1 ^ 2 ≤ S2 * (Edir.card : ℝ) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Edir
        (fun p => Real.sqrt ((H.degree p.1 : ℝ) * (H.degree p.2 : ℝ)))
        (fun _ => (1 : ℝ))
      have hr1 : (∑ p ∈ Edir, (Real.sqrt ((H.degree p.1 : ℝ) * (H.degree p.2 : ℝ))) ^ 2) = S2 := by
        refine Finset.sum_congr rfl fun p _ => Real.sq_sqrt (by positivity)
      simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
      rw [hr1] at hcs
      exact hcs
    have hBR : (2 * e) ^ 3 ≤ (n : ℝ) ^ 2 * S2 := by
      have h4 : (Edir.card : ℝ) ^ 4 ≤ (S2 * (Edir.card : ℝ)) * (n : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (sq_nonneg _) hCS1 2
        calc (Edir.card : ℝ) ^ 4 = ((Edir.card : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ (S1 * (n : ℝ)) ^ 2 := hsq
          _ = S1 ^ 2 * (n : ℝ) ^ 2 := by ring
          _ ≤ (S2 * (Edir.card : ℝ)) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hCS2 (sq_nonneg _)
      have hE : (Edir.card : ℝ) = 2 * e := by dsimp only [e]; exact_mod_cast hEdir_card
      rw [hE] at h4
      have h2e : 0 < 2 * e := by linarith
      have h4' : (2 * e) * (2 * e) ^ 3 ≤ (2 * e) * ((n : ℝ) ^ 2 * S2) := by linarith
      exact le_of_mul_le_mul_left h4' h2e
    have hS2bd : S2 ≤ 2 * (n : ℝ) * e + 2 * (n : ℝ) ^ 2 + 2 * e := by linarith [hStepC, hStepD]
    have hfinal := hBR.trans (mul_le_mul_of_nonneg_left hS2bd (sq_nonneg (n : ℝ)))
    linarith [show (2 * e) ^ 3 = 8 * e ^ 3 by ring,
      show (n : ℝ) ^ 2 * (2 * (n : ℝ) * e + 2 * (n : ℝ) ^ 2 + 2 * e) =
        2 * (n : ℝ) ^ 3 * e + 2 * (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 2 * e by ring]

lemma upper_bound_all (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n), NoFiveMinDegTwo H →
      (H.edgeFinset.card : ℝ) ≤ (1 / 2 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  refine Filter.eventually_atTop.mpr ⟨⌈max 16 ((16 / ε) ^ 2)⌉₊ + 1, fun n hn H hH => ?_⟩
  have hnR : max 16 ((16 / ε) ^ 2) < (n : ℝ) := by
    have h1 : (⌈max 16 ((16 / ε) ^ 2)⌉₊ : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact lt_of_le_of_lt (Nat.le_ceil _) h1
  have hn16 : (16 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hnR
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hsqn : 16 / ε < Real.sqrt (n : ℝ) := by
    have h1 : (16 / ε) ^ 2 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hnR
    have hnn : 0 ≤ 16 / ε := by positivity
    calc 16 / ε = Real.sqrt ((16 / ε) ^ 2) := (Real.sqrt_sq hnn).symm
      _ < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) h1
  have hpow32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hT_le : ((triGraph H).edgeFinset.card : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast triGraph_edges_le hH
  have h2n : 2 * (n : ℝ) ≤ (ε / 2) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have h1 : 16 < ε * Real.sqrt (n : ℝ) := by
      have := mul_lt_mul_of_pos_left hsqn hε
      field_simp at this
      linarith
    nlinarith
  set H' := triFreePart H
  set e' : ℝ := (H'.edgeFinset.card : ℝ)
  have hadd : (H.edgeFinset.card : ℝ) = e' + ((triGraph H).edgeFinset.card : ℝ) := by
    dsimp only [e', H']
    exact_mod_cast (card_edges_triFreePart_add H).symm
  have hcube : 8 * e' ^ 3 ≤ 2 * (n : ℝ) ^ 3 * e' + 2 * (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 2 * e' :=
    upper_bound_triFree (triFreePart_noFive hH) (fun _ _ _ h1 h2 => triFreePart_tri_free H h1 h2)
  have he'_le : e' ≤ (1 / 2 + ε / 2) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    by_contra hgt
    push Not at hgt
    have he'pos : 0 < e' := lt_trans (by positivity) hgt
    have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
    have hsq_gt4 : (4 : ℝ) < Real.sqrt (n : ℝ) := by
      calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have h_e2 : (2 + 4 * ε) * (n : ℝ) ^ 3 < 8 * e' ^ 2 := by
      have h1 : ((1 / 2 + ε / 2) * ((n : ℝ) * Real.sqrt (n : ℝ))) ^ 2 < e' ^ 2 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      have h2 : ((1 / 2 + ε / 2) * ((n : ℝ) * Real.sqrt (n : ℝ))) ^ 2 =
          (1 / 4 + ε / 2 + ε ^ 2 / 4) * (n : ℝ) ^ 3 := by
        calc _ = (1 / 4 + ε / 2 + ε ^ 2 / 4) * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) ^ 2 := by ring
          _ = (1 / 4 + ε / 2 + ε ^ 2 / 4) * (n : ℝ) ^ 3 := by rw [hsq_n]; ring
      nlinarith [sq_nonneg ε, pow_pos hn0 3]
    have h_half : (1 / 2) * ((n : ℝ) * Real.sqrt (n : ℝ)) < e' := by nlinarith
    have h_n4 : 2 * (n : ℝ) ^ 4 < 4 * (n : ℝ) ^ 3 / Real.sqrt (n : ℝ) * e' := by
      have h1 : 2 * (n : ℝ) ^ 4 = 4 * (n : ℝ) ^ 3 / Real.sqrt (n : ℝ) * ((1 / 2) * ((n : ℝ) * Real.sqrt (n : ℝ))) := by
        have hsqne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
        field_simp
        ring
      rw [h1]
      exact mul_lt_mul_of_pos_left h_half (by positivity)
    have h_term1 : 4 * (n : ℝ) ^ 3 / Real.sqrt (n : ℝ) < (ε / 4) * (n : ℝ) ^ 3 := by
      have h1 : 4 / Real.sqrt (n : ℝ) < ε / 4 := by
        rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hn0) (by norm_num)]
        have := mul_lt_mul_of_pos_left hsqn hε
        field_simp at this
        linarith
      have h_mul := mul_lt_mul_of_pos_right h1 (pow_pos hn0 3)
      linarith [show 4 / Real.sqrt (n : ℝ) * (n : ℝ) ^ 3 = 4 * (n : ℝ) ^ 3 / Real.sqrt (n : ℝ) by ring]
    have h_term2 : 2 * (n : ℝ) ^ 2 < (ε / 2) * (n : ℝ) ^ 3 := by
      have h1 : 2 < (ε / 2) * (n : ℝ) := by
        have h16 : 16 < ε * Real.sqrt (n : ℝ) := by
          have := mul_lt_mul_of_pos_left hsqn hε
          field_simp at this
          linarith
        nlinarith [hsq_gt4, hsq_n]
      have h_mul := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hn0)
      linarith [show (ε / 2) * (n : ℝ) * (n : ℝ) ^ 2 = (ε / 2) * (n : ℝ) ^ 3 by ring]
    have h_rhs : 2 * (n : ℝ) ^ 3 * e' + 2 * (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 2 * e' <
        (2 + 4 * ε) * (n : ℝ) ^ 3 * e' := by
      have h_n4' : 2 * (n : ℝ) ^ 4 < (ε / 4) * (n : ℝ) ^ 3 * e' :=
        lt_trans h_n4 (mul_lt_mul_of_pos_right h_term1 he'pos)
      have h_t2' : 2 * (n : ℝ) ^ 2 * e' < (ε / 2) * (n : ℝ) ^ 3 * e' :=
        mul_lt_mul_of_pos_right h_term2 he'pos
      nlinarith [pow_pos hn0 3]
    have h_lhs : (2 + 4 * ε) * (n : ℝ) ^ 3 * e' < 8 * e' ^ 3 := by
      have := mul_lt_mul_of_pos_right h_e2 he'pos
      linarith
    linarith
  rw [hpow32, hadd]
  linarith

end UpperBound

private lemma edgeFinset_card_congr {n : ℕ} (G : SimpleGraph (Fin n))
    (i1 i2 : Fintype G.edgeSet) :
    (@SimpleGraph.edgeFinset _ G i1).card = (@SimpleGraph.edgeFinset _ G i2).card := by
  rw [Subsingleton.elim i1 i2]

private lemma main_aux
    (dEdge : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Fintype G.edgeSet)
    (dAdj : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n), DecidablePred (fun w => G.Adj v w)) :
    let f (n k : ℕ) : ℕ :=
      sInf {m : ℕ | ∃ G : SimpleGraph (Fin n), (@SimpleGraph.edgeFinset _ G (dEdge n G)).card = m ∧
        ∀ s : Finset (Fin n), s.card = k + 2 →
          ∃ v ∈ s, k ≤ (@Finset.filter (Fin n) (fun w => G.Adj v w) (dAdj n G v) s).card};
    ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      (c - ε) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n.choose 2 : ℝ) - (f n 3 : ℝ) ∧
      (n.choose 2 : ℝ) - (f n 3 : ℝ) ≤ (c + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hdEdge : dEdge = fun (n : ℕ) (G : SimpleGraph (Fin n)) => G.fintypeEdgeSet := by
    funext n G; exact Subsingleton.elim _ _
  have hdAdj : dAdj = fun (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n) =>
      Classical.decPred (fun w => G.Adj v w) := by
    funext n G v w; exact Subsingleton.elim _ _
  subst hdEdge
  subst hdAdj
  intro f
  refine ⟨(1 : ℝ) / 2, by norm_num, fun ε hε => ?_⟩
  set δ : ℝ := min (1 / 4) (ε / 4)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨Y, hY⟩ := exists_odd_prime_in_short_interval δ hδ0 hδ1
  have hlow : ∀ᶠ n : ℕ in atTop,
      ((1 : ℝ) / 2 - ε) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n.choose 2 : ℝ) - (f n 3 : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨⌈max (max Y 200) (4 / ε)⌉₊ ^ 2 + 1, fun n hn => ?_⟩
    set M := max (max Y 200) (4 / ε)
    have hMn : M < Real.sqrt (n : ℝ) := by
      have h1 : (⌈M⌉₊ : ℝ) ^ 2 < (n : ℝ) := by exact_mod_cast hn
      have hM0 : 0 ≤ M := le_trans (by norm_num) (le_trans (le_max_right Y 200) (le_max_left _ _))
      have h2 : M ^ 2 < (n : ℝ) := lt_of_le_of_lt (pow_le_pow_left₀ hM0 (Nat.le_ceil M) 2) h1
      calc M = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM0).symm
        _ < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) h2
    have hYle : Y ≤ Real.sqrt (n : ℝ) := le_trans (le_trans (le_max_left Y 200) (le_max_left _ _)) hMn.le
    have h200 : 200 ≤ Real.sqrt (n : ℝ) := le_trans (le_trans (le_max_right Y 200) (le_max_left _ _)) hMn.le
    have h4e : 4 / ε < Real.sqrt (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hMn
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have : (200 : ℝ) ^ 2 ≤ (n : ℝ) := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 200) h200 2
        rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at this
      linarith
    obtain ⟨q, hqp, hqodd, hqlo, hqhi⟩ := hY (Real.sqrt (n : ℝ)) hYle
    have : Fact q.Prime := ⟨hqp⟩
    have hqn : q ^ 2 - 1 ≤ n := by
      have hsq : (q : ℝ) ^ 2 ≤ (n : ℝ) := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg q) hqhi 2
        rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at this
      have hq2n : q ^ 2 ≤ n := by exact_mod_cast hsq
      omega
    obtain ⟨H, hHgood, hHcard⟩ := exists_good_graph_furedi q hqodd n hqn
    have hGgood : HasFiveMaxDegThree Hᶜ := (compl_iff Hᶜ).mpr (by simpa using hHgood)
    have hf_le : f n 3 ≤ Hᶜ.edgeFinset.card := by
      apply Nat.sInf_le
      refine ⟨Hᶜ, edgeFinset_card_congr Hᶜ _ _, fun s hs => ?_⟩
      obtain ⟨v, hv, h3⟩ := hGgood s hs
      refine ⟨v, hv, ?_⟩
      rwa [filter_card_congr_dec s (fun w => Hᶜ.Adj v w) (Classical.decPred _) _]
    have hsum_e : Hᶜ.edgeFinset.card + H.edgeFinset.card = n.choose 2 := by
      have := card_edgeFinset_add_compl H
      omega
    have hge_nat : H.edgeFinset.card ≤ n.choose 2 - f n 3 := by omega
    have hfn_le : f n 3 ≤ n.choose 2 := by omega
    have hdiff_ge : ((q ^ 3 - q) / 2 : ℝ) ≤ (n.choose 2 : ℝ) - (f n 3 : ℝ) := by
      have hge_q : (q ^ 3 - q) / 2 ≤ n.choose 2 - f n 3 := by omega
      have h1 : (((q ^ 3 - q) / 2 : ℕ) : ℝ) ≤ ((n.choose 2 - f n 3 : ℕ) : ℝ) := by
        exact_mod_cast hge_q
      rw [Nat.cast_sub hfn_le] at h1
      have hqle : q ≤ q ^ 3 := by
        have hq1 : 1 ≤ q := hqp.one_lt.le
        calc q = q * 1 := (mul_one q).symm
          _ ≤ q * (q * q) := Nat.mul_le_mul_left q (Nat.mul_le_mul hq1 hq1)
          _ = q ^ 3 := by ring
      have heven : 2 ∣ q ^ 3 - q := by
        rcases hqodd with ⟨m, rfl⟩
        refine ⟨4 * m ^ 3 + 6 * m ^ 2 + 2 * m, ?_⟩
        have hsum : 2 * (4 * m ^ 3 + 6 * m ^ 2 + 2 * m) + (2 * m + 1) = (2 * m + 1) ^ 3 := by ring
        omega
      have hdiv : (((q ^ 3 - q) / 2 : ℕ) : ℝ) = ((q ^ 3 - q : ℕ) : ℝ) / 2 := by
        rw [Nat.cast_div heven (by norm_num)]; norm_num
      rw [hdiv, Nat.cast_sub hqle, Nat.cast_pow] at h1
      linarith
    have hpow32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hq3_ge : (1 - δ) ^ 3 * ((n : ℝ) * Real.sqrt (n : ℝ)) < (q : ℝ) ^ 3 := by
      have h1 := pow_lt_pow_left₀ hqlo (by nlinarith) (show 3 ≠ 0 by norm_num)
      have h2 : ((1 - δ) * Real.sqrt (n : ℝ)) ^ 3 = (1 - δ) ^ 3 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        have hsq := Real.sq_sqrt hn0.le
        calc _ = (1 - δ) ^ 3 * (Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by ring
          _ = (1 - δ) ^ 3 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq]
      linarith
    have h1md3 : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by nlinarith [sq_nonneg δ]
    have hδ_le : δ ≤ ε / 4 := min_le_right _ _
    have hq_small : (q : ℝ) ≤ (ε / 2) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      have h1 : 4 < ε * Real.sqrt (n : ℝ) := by
        have := mul_lt_mul_of_pos_left h4e hε
        field_simp at this
        linarith
      have h2 : (1 : ℝ) ≤ (ε / 2) * (n : ℝ) := by
        have hsq_n := Real.sq_sqrt hn0.le
        nlinarith [h200, hsq_n]
      nlinarith
    rw [hpow32]
    nlinarith [mul_pos hn0 (Real.sqrt_pos.mpr hn0)]
  have hup_raw := upper_bound_all ε hε
  filter_upwards [hlow, hup_raw] with n hlo hup
  refine ⟨hlo, ?_⟩
  have hne : {m : ℕ | ∃ G : SimpleGraph (Fin n), G.edgeFinset.card = m ∧
      ∀ s : Finset (Fin n), s.card = 5 →
        ∃ v ∈ s, 3 ≤ (@Finset.filter (Fin n) (fun w => G.Adj v w) (Classical.decPred _) s).card}.Nonempty := by
    refine ⟨n.choose 2, ⊤, ?_, fun s hs => ?_⟩
    · rw [edgeFinset_card_congr ⊤ _ (⊤ : SimpleGraph (Fin n)).fintypeEdgeSet,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    · obtain ⟨v, hv, h3⟩ := top_hasFiveMaxDegThree n s hs
      refine ⟨v, hv, ?_⟩
      rwa [filter_card_congr_dec s (fun w => (⊤ : SimpleGraph (Fin n)).Adj v w) (Classical.decPred _) _]
  obtain ⟨G, hGcard, hGprop⟩ := Nat.sInf_mem hne
  have hGgood : HasFiveMaxDegThree G := fun s hs => by
    obtain ⟨v, hv, h3⟩ := hGprop s hs
    refine ⟨v, hv, ?_⟩
    rwa [← filter_card_congr_dec s (fun w => G.Adj v w) (Classical.decPred _) _]
  have hHgood : NoFiveMinDegTwo Gᶜ := (compl_iff G).mp hGgood
  have hsum_e : G.edgeFinset.card + Gᶜ.edgeFinset.card = n.choose 2 := card_edgeFinset_add_compl G
  have hsubR : (n.choose 2 : ℝ) - (f n 3 : ℝ) = (Gᶜ.edgeFinset.card : ℝ) := by
    have : (G.edgeFinset.card : ℝ) + (Gᶜ.edgeFinset.card : ℝ) = (n.choose 2 : ℝ) := by
      exact_mod_cast hsum_e
    have hfeq : (f n 3 : ℝ) = (G.edgeFinset.card : ℝ) := by exact_mod_cast hGcard.symm
    linarith
  rw [hsubR]
  refine (le_of_eq ?_).trans (hup Gᶜ hHgood)
  exact_mod_cast edgeFinset_card_congr Gᶜ _ _

end Erdos614Proof

theorem Conjectures.Erdos.P614 : (
letI := Classical.propDecidable;
let f (n k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin n), G.edgeFinset.card = m ∧
    ∀ s : Finset (Fin n), s.card = k + 2 →
      ∃ v ∈ s, k ≤ (s.filter (fun w => G.Adj v w)).card};
∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
  (c - ε) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n.choose 2 : ℝ) - (f n 3 : ℝ) ∧
  (n.choose 2 : ℝ) - (f n 3 : ℝ) ≤ (c + ε) * (n : ℝ) ^ ((3 : ℝ) / 2)
) := Erdos614Proof.main_aux (fun _ _ => _) (fun _ _ _ => _)
