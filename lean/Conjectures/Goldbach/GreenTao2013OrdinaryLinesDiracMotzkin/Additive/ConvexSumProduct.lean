import Mathlib

open scoped Pointwise
namespace Conjectures.Goldbach.GreenTao2013.Additive
private lemma strictConvex_slope_lt {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    {a b c : ℝ} (ha : a ∈ s) (hc : c ∈ s) (hab : a < b) (hbc : b < c) :
    (f b - f a) * (c - b) < (f c - f b) * (b - a) := by
  have hca : 0 < c - a := by linarith
  have hw1 : 0 < (c - b) / (c - a) := div_pos (by linarith) hca; have hw2 : 0 < (b - a) / (c - a) := div_pos (by linarith) hca
  have hsum : (c - b) / (c - a) + (b - a) / (c - a) = 1 := by field_simp; ring
  have hcomb : ((c - b) / (c - a)) • a + ((b - a) / (c - a)) • c = b := by simp only [smul_eq_mul]; field_simp; ring
  have hlt := hf.2 ha hc (ne_of_lt (lt_trans hab hbc)) hw1 hw2 hsum
  rw [hcomb] at hlt
  simp only [smul_eq_mul] at hlt
  have hmul := (mul_lt_mul_iff_of_pos_right hca).mpr hlt
  have h1 : ((c - b) / (c - a) * f a + (b - a) / (c - a) * f c) * (c - a) = (c - b) * f a + (b - a) * f c := by field_simp
  rw [h1] at hmul; linarith
private lemma card_add_sub_le_cube {A : Finset ℝ} (hA : A.Nonempty) :
    ((A + A - A).card : ℝ) * (A.card : ℝ) ^ 2 ≤ ((A - A).card : ℝ) ^ 3 := by
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA A 2 1
  rw [two_nsmul, one_nsmul] at hpr
  have hR : ((A + A - A).card : ℝ) ≤ (((A - A).card : ℝ) / (A.card : ℝ)) ^ 3 * (A.card : ℝ) := by
    have hcast := (NNRat.cast_le (K := ℝ)).mpr hpr
    simpa [Nat.cast_pow, NNRat.cast_div] using hcast
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  rw [div_pow] at hR
  have hmul := mul_le_mul_of_nonneg_right hR (sq_nonneg (A.card : ℝ))
  have heq : ((A - A).card : ℝ) ^ 3 / (A.card : ℝ) ^ 3 * (A.card : ℝ) * (A.card : ℝ) ^ 2 = ((A - A).card : ℝ) ^ 3 := by field_simp
  rwa [heq] at hmul
private lemma sum_pairs_ge_sqrt {P : Finset (ℕ × ℕ)} (hP : 8 ≤ P.card) :
    ((P.card : ℝ) ^ 3) / 18 ≤ ((∑ p ∈ P, (p.1 + p.2) : ℕ) : ℝ) ^ 2 := by
  let N := P.card; let K := Nat.sqrt (N / 2)
  have hK2 : K * K ≤ N / 2 := Nat.sqrt_le (N / 2); have hK_ge2 : 2 ≤ K := Nat.le_sqrt.mpr (by omega)
  have hK1_gt : N / 2 < (K + 1) * (K + 1) := Nat.lt_succ_sqrt (N / 2)
  let Psmall := P.filter (fun p => p.1 + p.2 < K); let Pbig := P.filter (fun p => K ≤ p.1 + p.2)
  have hsmall_le : Psmall.card ≤ K * K := by
    have hsub : Psmall ⊆ Finset.range K ×ˢ Finset.range K := fun p hp => by
      simp only [Psmall, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
    simpa [Finset.card_product, Finset.card_range] using Finset.card_le_card hsub
  have hpart : Psmall.card + Pbig.card = N := by
    have h := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => p.1 + p.2 < K)
    simpa only [Psmall, Pbig, not_lt] using h
  have hbig_ge : N - N / 2 ≤ Pbig.card := by omega
  have hsum_ge : Pbig.card * K ≤ ∑ p ∈ P, (p.1 + p.2) := by
    calc Pbig.card * K = ∑ _p ∈ Pbig, K := by simp
      _ ≤ ∑ p ∈ Pbig, (p.1 + p.2) := Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p ∈ P, (p.1 + p.2) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h1 : (N : ℝ) / 2 ≤ Pbig.card := by
    have hnat : N ≤ 2 * Pbig.card := by omega
    have hR : (N : ℝ) ≤ 2 * Pbig.card := by exact_mod_cast hnat
    linarith
  have h2 : (N : ℝ) / 2 ≤ (9 / 4 : ℝ) * (K : ℝ) ^ 2 := by
    have hnat : N / 2 + 1 ≤ (K + 1) * (K + 1) := hK1_gt
    have hnat2 : N ≤ 2 * ((K + 1) * (K + 1)) := by omega
    have hR : (N : ℝ) ≤ 2 * ((K : ℝ) + 1) ^ 2 := by exact_mod_cast (by simpa [sq] using hnat2)
    have hK2R : (2 : ℝ) ≤ K := by exact_mod_cast hK_ge2
    nlinarith only [hR, hK2R]
  have hsumR : (Pbig.card : ℝ) * K ≤ ((∑ p ∈ P, (p.1 + p.2) : ℕ) : ℝ) := by exact_mod_cast hsum_ge
  have h3 : ((N : ℝ) / 2) * K ≤ ((∑ p ∈ P, (p.1 + p.2) : ℕ) : ℝ) := (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans hsumR; have hsq : (((N : ℝ) / 2) * K) ^ 2 ≤ ((∑ p ∈ P, (p.1 + p.2) : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have h4 : (N : ℝ) ^ 3 / 18 ≤ ((N : ℝ) / 2 * K) ^ 2 := by
    have hN2 : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
    nlinarith only [h2, hN2]
  linarith only [h4, hsq]
private lemma convex_inc_triple_sumset {s : Set ℝ} {f : ℝ → ℝ} {Y : Finset ℝ}
    (hf : StrictConvexOn ℝ s f) (hYs : (Y : Set ℝ) ⊆ s)
    (hinc : ∀ a ∈ Y, ∀ b ∈ Y, a < b → f a < f b) (hY : 9 ≤ Y.card) :
    ((Y.card - 1 : ℕ) : ℝ) ^ 3 / 18 ≤ (((Y + Y - Y).card : ℝ) + ((Y.image f + Y.image f - Y.image f).card : ℝ)) ^ 2 := by
  classical
  let m := Y.card; let N := m - 1
  have hN8 : 8 ≤ N := by omega
  let z := Y.orderEmbOfFin rfl
  have hz_mem : ∀ i : Fin m, z i ∈ Y := fun i => Finset.orderEmbOfFin_mem Y rfl i
  let dx : ℕ → ℝ := fun i => if h : i + 1 < m then z ⟨i + 1, h⟩ - z ⟨i, by omega⟩ else 0
  let dy : ℕ → ℝ := fun i => if h : i + 1 < m then f (z ⟨i + 1, h⟩) - f (z ⟨i, by omega⟩) else 0
  have hdx_pos : ∀ i < N, 0 < dx i := fun i hi => by
    have h : i + 1 < m := by omega
    simp only [dx, h, ↓reduceDIte]; exact sub_pos.mpr (z.strictMono (Fin.mk_lt_mk.mpr (by omega)))
  have hdy_pos : ∀ i < N, 0 < dy i := fun i hi => by
    have h : i + 1 < m := by omega
    simp only [dy, h, ↓reduceDIte]
    exact sub_pos.mpr (hinc _ (hz_mem _) _ (hz_mem _) (z.strictMono (Fin.mk_lt_mk.mpr (by omega))))
  have hslope_mono : ∀ i j, i < j → j < N → dy i / dx i < dy j / dx j := by
    intro i j hij hj
    have hstep : ∀ k, k + 1 < N → dy k / dx k < dy (k + 1) / dx (k + 1) := fun k hk => by
      have hk1 : k + 1 < m := by omega
      have hk2 : k + 2 < m := by omega
      have hlt1 : z ⟨k, by omega⟩ < z ⟨k + 1, hk1⟩ := z.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hlt2 : z ⟨k + 1, hk1⟩ < z ⟨k + 2, hk2⟩ := z.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hsl := strictConvex_slope_lt hf (hYs (hz_mem ⟨k, by omega⟩)) (hYs (hz_mem ⟨k + 2, hk2⟩)) hlt1 hlt2
      simp only [dx, dy, hk1, hk2, ↓reduceDIte]
      rw [div_lt_div_iff₀ (sub_pos.mpr hlt1) (sub_pos.mpr hlt2)]; exact hsl
    have hind : ∀ d, i + d + 1 < N → dy i / dx i < dy (i + d + 1) / dx (i + d + 1) := by
      intro d; induction d with
      | zero => exact fun h => hstep i h
      | succ d ih => intro h; exact lt_trans (ih (by omega)) (hstep (i + d + 1) h)
    have heq : j = i + (j - i - 1) + 1 := by omega
    rw [heq]; exact hind (j - i - 1) (by omega)
  let X := (Finset.range N).image dx; let Z := (Finset.range N).image dy; let u : ℕ → ℕ := fun i => (X.filter (fun d => d < dx i)).card
  let v : ℕ → ℕ := fun i => (Z.filter (fun e => e < dy i)).card
  have huv_inj : Set.InjOn (fun i => (u i, v i)) (Finset.range N : Set ℕ) := by
    intro i hi j hj heq; simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    simp only [Prod.mk.injEq] at heq
    have hdx_eq : dx i = dx j := by
      rcases lt_trichotomy (dx i) (dx j) with hlt | h | hgt
      · have hss : X.filter (fun d => d < dx i) ⊂ X.filter (fun d => d < dx j) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨fun d hd => by simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, lt_trans hd.2 hlt⟩,
            fun h => by
              have hmem : dx i ∈ X.filter (fun d => d < dx j) := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi), hlt⟩
              rw [← h, Finset.mem_filter] at hmem; exact lt_irrefl _ hmem.2⟩
        exact absurd heq.1 (ne_of_lt (Finset.card_lt_card hss))
      · exact h
      · have hss : X.filter (fun d => d < dx j) ⊂ X.filter (fun d => d < dx i) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨fun d hd => by simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, lt_trans hd.2 hgt⟩,
            fun h => by
              have hmem : dx j ∈ X.filter (fun d => d < dx i) := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj), hgt⟩
              rw [← h, Finset.mem_filter] at hmem; exact lt_irrefl _ hmem.2⟩
        exact absurd heq.1 (ne_of_gt (Finset.card_lt_card hss))
    have hdy_eq : dy i = dy j := by
      rcases lt_trichotomy (dy i) (dy j) with hlt | h | hgt
      · have hss : Z.filter (fun e => e < dy i) ⊂ Z.filter (fun e => e < dy j) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨fun e he => by simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1, lt_trans he.2 hlt⟩,
            fun h => by
              have hmem : dy i ∈ Z.filter (fun e => e < dy j) := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi), hlt⟩
              rw [← h, Finset.mem_filter] at hmem; exact lt_irrefl _ hmem.2⟩
        exact absurd heq.2 (ne_of_lt (Finset.card_lt_card hss))
      · exact h
      · have hss : Z.filter (fun e => e < dy j) ⊂ Z.filter (fun e => e < dy i) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨fun e he => by simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1, lt_trans he.2 hgt⟩,
            fun h => by
              have hmem : dy j ∈ Z.filter (fun e => e < dy i) := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj), hgt⟩
              rw [← h, Finset.mem_filter] at hmem; exact lt_irrefl _ hmem.2⟩
        exact absurd heq.2 (ne_of_gt (Finset.card_lt_card hss))
    rcases lt_trichotomy i j with hlt | h | hgt
    · exact absurd (by rw [hdx_eq, hdy_eq]) (ne_of_lt (hslope_mono i j hlt hj))
    · exact h
    · exact absurd (by rw [hdx_eq, hdy_eq]) (ne_of_gt (hslope_mono j i hgt hi))
  have hsum_u : ∑ i ∈ Finset.range N, u i ≤ (Y + Y - Y).card := by
    let seg : ℕ → Finset ℝ := fun i => if h : i < m then (X.filter (fun d => d < dx i)).image (z ⟨i, h⟩ + ·) else ∅
    have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) seg := by
      intro i hi j hj hne; simp only [Function.onFun, Finset.disjoint_left]; intro w hw1 hw2
      simp only [Finset.mem_coe, Finset.mem_range] at hi hj
      have him : i < m := (by omega); have hjm : j < m := (by omega); have hi1 : i + 1 < m := (by omega); have hj1 : j + 1 < m := (by omega)
      simp only [seg, him, hjm, ↓reduceDIte, Finset.mem_image, Finset.mem_filter] at hw1 hw2
      obtain ⟨d1, ⟨hd1X, hd1lt⟩, rfl⟩ := hw1; obtain ⟨d2, ⟨hd2X, hd2lt⟩, heq⟩ := hw2
      obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp hd1X; obtain ⟨k2, hk2, rfl⟩ := Finset.mem_image.mp hd2X
      have hd1p := hdx_pos k1 (Finset.mem_range.mp hk1); have hd2p := hdx_pos k2 (Finset.mem_range.mp hk2)
      simp only [dx, hi1, hj1, ↓reduceDIte] at hd1lt hd2lt
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : z ⟨i + 1, hi1⟩ ≤ z ⟨j, hjm⟩ := z.monotone (Fin.mk_le_mk.mpr (by omega)); linarith
      · have hle : z ⟨j + 1, hj1⟩ ≤ z ⟨i, him⟩ := z.monotone (Fin.mk_le_mk.mpr (by omega)); linarith
    have hsub : (Finset.range N).biUnion seg ⊆ Y + Y - Y := fun w hw => by
      obtain ⟨i, hi, hwi⟩ := Finset.mem_biUnion.mp hw; have hiN := Finset.mem_range.mp hi
      have him : i < m := by omega
      simp only [seg, him, ↓reduceDIte, Finset.mem_image, Finset.mem_filter] at hwi
      obtain ⟨d, ⟨hdX, _⟩, rfl⟩ := hwi; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hdX
      have hk1 : k + 1 < m := by have := Finset.mem_range.mp hk; omega
      simp only [dx, hk1, ↓reduceDIte]
      rw [show z ⟨i, him⟩ + (z ⟨k + 1, hk1⟩ - z ⟨k, by omega⟩) = (z ⟨i, him⟩ + z ⟨k + 1, hk1⟩) - z ⟨k, by omega⟩ by ring]; exact Finset.sub_mem_sub (Finset.mem_add.mpr ⟨_, hz_mem _, _, hz_mem _, rfl⟩) (hz_mem _)
    have hcard := Finset.card_le_card hsub; rw [Finset.card_biUnion hdisj] at hcard
    refine le_trans ?_ hcard; refine Finset.sum_le_sum fun i hi => ?_
    have him : i < m := by have := Finset.mem_range.mp hi; omega
    simp only [seg, him, ↓reduceDIte, u, Finset.card_image_of_injective _ (add_right_injective _)]; exact le_rfl
  have hsum_v : ∑ i ∈ Finset.range N, v i ≤ (Y.image f + Y.image f - Y.image f).card := by
    let seg : ℕ → Finset ℝ := fun i => if h : i < m then (Z.filter (fun e => e < dy i)).image (f (z ⟨i, h⟩) + ·) else ∅
    have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) seg := by
      intro i hi j hj hne; simp only [Function.onFun, Finset.disjoint_left]; intro w hw1 hw2
      simp only [Finset.mem_coe, Finset.mem_range] at hi hj
      have him : i < m := (by omega); have hjm : j < m := (by omega); have hi1 : i + 1 < m := (by omega); have hj1 : j + 1 < m := (by omega)
      simp only [seg, him, hjm, ↓reduceDIte, Finset.mem_image, Finset.mem_filter] at hw1 hw2
      obtain ⟨e1, ⟨he1Z, he1lt⟩, rfl⟩ := hw1; obtain ⟨e2, ⟨he2Z, he2lt⟩, heq⟩ := hw2
      obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp he1Z; obtain ⟨k2, hk2, rfl⟩ := Finset.mem_image.mp he2Z
      have he1p := hdy_pos k1 (Finset.mem_range.mp hk1); have he2p := hdy_pos k2 (Finset.mem_range.mp hk2)
      simp only [dy, hi1, hj1, ↓reduceDIte] at he1lt he2lt
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : f (z ⟨i + 1, hi1⟩) ≤ f (z ⟨j, hjm⟩) := by
          rcases lt_or_eq_of_le (show i + 1 ≤ j by omega) with h1 | h1
          · exact le_of_lt (hinc _ (hz_mem _) _ (hz_mem _) (z.strictMono (Fin.mk_lt_mk.mpr h1)))
          · simp [h1]
        linarith
      · have hle : f (z ⟨j + 1, hj1⟩) ≤ f (z ⟨i, him⟩) := by
          rcases lt_or_eq_of_le (show j + 1 ≤ i by omega) with h1 | h1
          · exact le_of_lt (hinc _ (hz_mem _) _ (hz_mem _) (z.strictMono (Fin.mk_lt_mk.mpr h1)))
          · simp [h1]
        linarith
    have hsub : (Finset.range N).biUnion seg ⊆ Y.image f + Y.image f - Y.image f := fun w hw => by
      obtain ⟨i, hi, hwi⟩ := Finset.mem_biUnion.mp hw; have hiN := Finset.mem_range.mp hi
      have him : i < m := by omega
      simp only [seg, him, ↓reduceDIte, Finset.mem_image, Finset.mem_filter] at hwi
      obtain ⟨e, ⟨heZ, _⟩, rfl⟩ := hwi; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp heZ
      have hk1 : k + 1 < m := by have := Finset.mem_range.mp hk; omega
      simp only [dy, hk1, ↓reduceDIte]
      rw [show f (z ⟨i, him⟩) + (f (z ⟨k + 1, hk1⟩) - f (z ⟨k, by omega⟩)) = (f (z ⟨i, him⟩) + f (z ⟨k + 1, hk1⟩)) - f (z ⟨k, by omega⟩) by ring]
      exact Finset.sub_mem_sub (Finset.mem_add.mpr ⟨_, Finset.mem_image_of_mem _ (hz_mem _), _, Finset.mem_image_of_mem _ (hz_mem _), rfl⟩)
        (Finset.mem_image_of_mem _ (hz_mem _))
    have hcard := Finset.card_le_card hsub; rw [Finset.card_biUnion hdisj] at hcard
    refine le_trans ?_ hcard; refine Finset.sum_le_sum fun i hi => ?_
    have him : i < m := by have := Finset.mem_range.mp hi; omega
    simp only [seg, him, ↓reduceDIte, v, Finset.card_image_of_injective _ (add_right_injective _)]; exact le_rfl
  let P := (Finset.range N).image (fun i => (u i, v i))
  have hPc : P.card = N := by rw [Finset.card_image_of_injOn huv_inj, Finset.card_range]
  have hPsum : ∑ p ∈ P, (p.1 + p.2) = ∑ i ∈ Finset.range N, (u i + v i) := Finset.sum_image (fun _ h1 _ h2 h => huv_inj h1 h2 h); have hge := sum_pairs_ge_sqrt (by rw [hPc]; exact hN8)
  rw [hPc, hPsum, Finset.sum_add_distrib] at hge
  have hle : ((∑ i ∈ Finset.range N, u i + ∑ i ∈ Finset.range N, v i : ℕ) : ℝ) ≤
      ((Y + Y - Y).card : ℝ) + ((Y.image f + Y.image f - Y.image f).card : ℝ) := by
    exact_mod_cast (Nat.add_le_add hsum_u hsum_v)
  exact hge.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2)
private lemma convex_inc_diff_sixth {s : Set ℝ} {f : ℝ → ℝ} {Y : Finset ℝ}
    (hf : StrictConvexOn ℝ s f) (hYs : (Y : Set ℝ) ⊆ s)
    (hinc : ∀ a ∈ Y, ∀ b ∈ Y, a < b → f a < f b) (hY : 9 ≤ Y.card) :
    ((Y.card : ℝ) ^ 4 * ((Y.card - 1 : ℕ) : ℝ) ^ 3) / 72 ≤ (max ((Y - Y).card : ℝ) ((Y.image f - Y.image f).card : ℝ)) ^ 6 := by
  have hYne : Y.Nonempty := Finset.card_pos.mp (by omega); have hYfne : (Y.image f).Nonempty := hYne.image f
  have hYfc : (Y.image f).card = Y.card := Finset.card_image_of_injOn fun a ha b hb h => by
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact absurd h (ne_of_lt (hinc a ha b hb h1))
    · exact h1
    · exact absurd h (ne_of_gt (hinc b hb a ha h1))
  let M := max ((Y - Y).card : ℝ) ((Y.image f - Y.image f).card : ℝ)
  have h1 : ((Y + Y - Y).card : ℝ) * (Y.card : ℝ) ^ 2 ≤ M ^ 3 := (card_add_sub_le_cube hYne).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_left _ _) 3)
  have h2 : ((Y.image f + Y.image f - Y.image f).card : ℝ) * (Y.card : ℝ) ^ 2 ≤ M ^ 3 := by rw [← hYfc]; exact (card_add_sub_le_cube hYfne).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) 3)
  have h3 : (((Y + Y - Y).card : ℝ) + ((Y.image f + Y.image f - Y.image f).card : ℝ)) * (Y.card : ℝ) ^ 2 ≤ 2 * M ^ 3 := by linarith
  have hsq := pow_le_pow_left₀ (by positivity) h3 2; have htr := convex_inc_triple_sumset hf hYs hinc hY
  have hmul := mul_le_mul_of_nonneg_right htr (by positivity : (0 : ℝ) ≤ ((Y.card : ℝ) ^ 2) ^ 2)
  have heq1 : (((Y + Y - Y).card : ℝ) + ((Y.image f + Y.image f - Y.image f).card : ℝ)) ^ 2 * ((Y.card : ℝ) ^ 2) ^ 2 = ((((Y + Y - Y).card : ℝ) + ((Y.image f + Y.image f - Y.image f).card : ℝ)) * (Y.card : ℝ) ^ 2) ^ 2 := by ring
  rw [heq1] at hmul
  have hfin := hmul.trans hsq
  have heq2 : (2 * M ^ 3) ^ 2 = 4 * M ^ 6 := by ring
  have heq3 : ((Y.card - 1 : ℕ) : ℝ) ^ 3 / 18 * ((Y.card : ℝ) ^ 2) ^ 2 = ((Y.card : ℝ) ^ 4 * ((Y.card - 1 : ℕ) : ℝ) ^ 3) / 18 := by ring
  linarith only [hfin, heq2, heq3]

theorem convex_diff_sixth_power {s : Set ℝ} {f : ℝ → ℝ} {Y : Finset ℝ}
    (hf : StrictConvexOn ℝ s f) (hYs : (Y : Set ℝ) ⊆ s) :
    ((1 / 10 : ℝ) ^ 6) * (Y.card : ℝ) ^ 7 ≤
      (max ((Finset.image₂ (· - ·) Y Y).card : ℝ)
        ((Finset.image₂ (· - ·) (Y.image f) (Y.image f)).card : ℝ)) ^ 6 := by
  classical
  have hsub_eq : ∀ A : Finset ℝ, Finset.image₂ (· - ·) A A = A - A := fun _ => rfl
  rw [hsub_eq, hsub_eq]
  let M := max ((Y - Y).card : ℝ) ((Y.image f - Y.image f).card : ℝ)
  by_cases hsmall : Y.card < 20
  · by_cases h0 : Y.card = 0
    · rw [h0]; norm_num
    · obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hYle : Y.card ≤ (Y - Y).card := Finset.card_le_card_of_injOn (· - y0)
        (fun y hy => Finset.sub_mem_sub hy hy0) (fun _ _ _ _ h => sub_left_injective h)
      have hMge : (Y.card : ℝ) ≤ M := (Nat.cast_le.mpr hYle).trans (le_max_left _ _); have hM6 : (Y.card : ℝ) ^ 6 ≤ M ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hMge 6
      have hYlt : (Y.card : ℝ) ≤ 20 := by exact_mod_cast le_of_lt hsmall
      have h1 : (1 / 10 : ℝ) ^ 6 * (Y.card : ℝ) ≤ 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg (α := ℝ) Y.card) 6)
      have heq : (1 / 10 : ℝ) ^ 6 * (Y.card : ℝ) * (Y.card : ℝ) ^ 6 = (1 / 10 : ℝ) ^ 6 * (Y.card : ℝ) ^ 7 := by ring
      linarith only [h2, heq, hM6]
  · push Not at hsmall
    let n := Y.card; let y := Y.orderEmbOfFin rfl
    have hYne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    obtain ⟨k, _, hk_min⟩ := Finset.exists_min_image Finset.univ (fun i : Fin n => f (y i)) hYne
    let Yright := (Finset.univ.filter (fun i : Fin n => k < i)).image y; let Yleft := (Finset.univ.filter (fun i : Fin n => i < k)).image y
    have hYr_c : Yright.card = n - 1 - k.val := by
      rw [Finset.card_image_of_injective _ y.injective]
      have hbij : (Finset.univ.filter (fun i : Fin n => k < i)).card = (Finset.Ioo k.val n).card := by
        refine Finset.card_bij (fun i _ => i.val) (fun i hi => by rw [Finset.mem_filter] at hi; exact Finset.mem_Ioo.mpr ⟨hi.2, i.isLt⟩)
          (fun _ _ _ _ h => Fin.ext h) (fun j hj => by rw [Finset.mem_Ioo] at hj; exact ⟨⟨j, hj.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩, rfl⟩)
      rw [hbij, Nat.card_Ioo]; omega
    have hYl_c : Yleft.card = k.val := by
      rw [Finset.card_image_of_injective _ y.injective]
      have hbij : (Finset.univ.filter (fun i : Fin n => i < k)).card = (Finset.range k.val).card := by
        refine Finset.card_bij (fun i _ => i.val) (fun i hi => by rw [Finset.mem_filter] at hi; exact Finset.mem_range.mpr hi.2)
          (fun _ _ _ _ h => Fin.ext h) (fun j hj => by rw [Finset.mem_range] at hj; exact ⟨⟨j, lt_trans hj k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    have hYr_sub : Yright ⊆ Y := fun w hw => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact Finset.orderEmbOfFin_mem Y rfl i
    have hYl_sub : Yleft ⊆ Y := fun w hw => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact Finset.orderEmbOfFin_mem Y rfl i
    have hscale : ∀ {m : ℕ}, (n - 1) / 2 ≤ m → ((1 / 10 : ℝ) ^ 6) * (n : ℝ) ^ 7 ≤ ((m : ℝ) ^ 4 * ((m - 1 : ℕ) : ℝ) ^ 3) / 72 := by
      intro m hm
      have hm1 : 2 * n ≤ 5 * m := by omega
      have hm2 : 2 * n ≤ 5 * (m - 1) := by omega
      have hR1 : (2 / 5 : ℝ) * n ≤ m := by have h : 2 * (n : ℝ) ≤ 5 * m := (by exact_mod_cast hm1); linarith
      have hR2 : (2 / 5 : ℝ) * n ≤ ((m - 1 : ℕ) : ℝ) := by have h : 2 * (n : ℝ) ≤ 5 * ((m - 1 : ℕ) : ℝ) := (by exact_mod_cast hm2); linarith
      have hp1 := pow_le_pow_left₀ (by positivity) hR1 4; have hp2 := pow_le_pow_left₀ (by positivity) hR2 3
      have hmul := mul_le_mul hp1 hp2 (by positivity) (by positivity)
      have heq : ((2 / 5 : ℝ) * n) ^ 4 * ((2 / 5 : ℝ) * n) ^ 3 = (128 / 78125 : ℝ) * (n : ℝ) ^ 7 := by ring
      rw [heq] at hmul; have hnn : 0 ≤ (n : ℝ) ^ 7 := (by positivity); nlinarith only [hmul, hnn]
    by_cases hside : (n - 1) / 2 ≤ Yright.card
    · have hinc : ∀ a ∈ Yright, ∀ b ∈ Yright, a < b → f a < f b := fun a ha b hb hab => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have hki : y k < y i := y.strictMono (Finset.mem_filter.mp hi).2; have hsl := strictConvex_slope_lt hf (hYs (Finset.orderEmbOfFin_mem Y rfl k)) (hYs (Finset.orderEmbOfFin_mem Y rfl j)) hki hab
        have hmin := hk_min i (Finset.mem_univ i); nlinarith only [hsl, hmin, hki, hab]
      have h6 := convex_inc_diff_sixth hf (Set.Subset.trans (Finset.coe_subset.mpr hYr_sub) hYs) hinc (by omega)
      have hMle : max ((Yright - Yright).card : ℝ) ((Yright.image f - Yright.image f).card : ℝ) ≤ M :=
        max_le_max (Nat.cast_le.mpr (Finset.card_le_card (Finset.sub_subset_sub hYr_sub hYr_sub)))
          (Nat.cast_le.mpr (Finset.card_le_card (Finset.sub_subset_sub (Finset.image_subset_image hYr_sub) (Finset.image_subset_image hYr_sub))))
      exact (hscale hside).trans (h6.trans (pow_le_pow_left₀ (by positivity) hMle 6))
    · have hsideL : (n - 1) / 2 ≤ Yleft.card := by omega
      let Yneg := Yleft.image (fun x => -x); let g : ℝ → ℝ := fun x => f (-x)
      have hg_conv : StrictConvexOn ℝ ((fun x : ℝ => -x) ⁻¹' s) g := by
        refine ⟨fun x hx y hy a b ha hb hab => ?_, fun x hx y hy hne a b ha hb hab => ?_⟩
        · simp only [Set.mem_preimage] at hx hy ⊢
          rw [show -(a • x + b • y) = a • (-x) + b • (-y) by simp [smul_eq_mul]; ring]; exact hf.1 hx hy ha hb hab
        · simp only [g, Set.mem_preimage] at hx hy ⊢
          rw [show -(a • x + b • y) = a • (-x) + b • (-y) by simp [smul_eq_mul]; ring]; exact hf.2 hx hy (fun h => hne (neg_injective h)) ha hb hab
      have hYneg_s : (Yneg : Set ℝ) ⊆ (fun x : ℝ => -x) ⁻¹' s := fun w hw => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw); simp only [Set.mem_preimage, neg_neg]; exact hYs (hYl_sub hx)
      have hinc : ∀ a ∈ Yneg, ∀ b ∈ Yneg, a < b → g a < g b := fun a ha b hb hab => by
        obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx2
        have hlt1 : y j < y i := by linarith
        have hlt2 : y i < y k := y.strictMono (Finset.mem_filter.mp hi).2; have hsl := strictConvex_slope_lt hf (hYs (Finset.orderEmbOfFin_mem Y rfl j)) (hYs (Finset.orderEmbOfFin_mem Y rfl k)) hlt1 hlt2
        have hmin := hk_min i (Finset.mem_univ i); simp only [g, neg_neg]; nlinarith only [hsl, hmin, hlt1, hlt2]
      have hYnc : Yneg.card = Yleft.card := Finset.card_image_of_injective _ neg_injective; have h6 := convex_inc_diff_sixth hg_conv hYneg_s hinc (by omega)
      have hdiff1 : (Yneg - Yneg).card ≤ (Y - Y).card := by
        have heq : Yneg - Yneg = (Yleft - Yleft).image (fun x => -x) := by
          ext w; simp only [Yneg, Finset.mem_sub, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by ring⟩
          · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩; exact ⟨-a, ⟨a, ha, rfl⟩, -b, ⟨b, hb, rfl⟩, by ring⟩
        rw [heq, Finset.card_image_of_injective _ neg_injective]; exact Finset.card_le_card (Finset.sub_subset_sub hYl_sub hYl_sub)
      have hdiff2 : (Yneg.image g - Yneg.image g).card ≤ (Y.image f - Y.image f).card := by
        have heq : Yneg.image g = Yleft.image f := by ext w; simp only [Yneg, g, Finset.mem_image]; exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨a, ha, by simpa using h⟩, fun ⟨a, ha, h⟩ => ⟨-a, ⟨a, ha, rfl⟩, by simpa using h⟩⟩
        rw [heq]; exact Finset.card_le_card (Finset.sub_subset_sub (Finset.image_subset_image hYl_sub) (Finset.image_subset_image hYl_sub))
      have hMle : max ((Yneg - Yneg).card : ℝ) ((Yneg.image g - Yneg.image g).card : ℝ) ≤ M := max_le_max (Nat.cast_le.mpr hdiff1) (Nat.cast_le.mpr hdiff2)
      rw [hYnc] at h6; exact (hscale hsideL).trans (h6.trans (pow_le_pow_left₀ (by positivity) hMle 6))

theorem elekes_nathanson_ruzsa {s : Set ℝ} {f : ℝ → ℝ} {Y : Finset ℝ}
    (hf : StrictConvexOn ℝ s f) (hYs : (Y : Set ℝ) ⊆ s) :
    (1 / 10 : ℝ) * (Y.card : ℝ) ^ ((7 : ℝ) / 6) ≤
      max ((Finset.image₂ (· - ·) Y Y).card : ℝ)
        ((Finset.image₂ (· - ·) (Y.image f) (Y.image f)).card : ℝ) := by
  have h6 := convex_diff_sixth_power hf hYs
  let M := max ((Finset.image₂ (· - ·) Y Y).card : ℝ) ((Finset.image₂ (· - ·) (Y.image f) (Y.image f)).card : ℝ)
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hL0 : 0 ≤ (1 / 10 : ℝ) * (Y.card : ℝ) ^ ((7 : ℝ) / 6) := by positivity
  have hpow : ((1 / 10 : ℝ) * (Y.card : ℝ) ^ ((7 : ℝ) / 6)) ^ 6 ≤ M ^ 6 := by rw [mul_pow, ← Real.rpow_natCast ((Y.card : ℝ) ^ ((7 : ℝ) / 6)) 6, ← Real.rpow_mul (Nat.cast_nonneg _)]; simpa only [show ((7 : ℝ) / 6) * ((6 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h6
  exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) hM0 hpow

theorem elekes_nathanson_ruzsa_concave {s : Set ℝ} {f : ℝ → ℝ} {Y : Finset ℝ}
    (hf : StrictConcaveOn ℝ s f) (hYs : (Y : Set ℝ) ⊆ s) :
    (1 / 10 : ℝ) * (Y.card : ℝ) ^ ((7 : ℝ) / 6) ≤
      max ((Finset.image₂ (· - ·) Y Y).card : ℝ)
        ((Finset.image₂ (· - ·) (Y.image f) (Y.image f)).card : ℝ) := by
  have h := elekes_nathanson_ruzsa hf.neg hYs
  have heq : (Finset.image₂ (· - ·) (Y.image (-f)) (Y.image (-f))).card =
      (Finset.image₂ (· - ·) (Y.image f) (Y.image f)).card := by
    have himg : Finset.image₂ (· - ·) (Y.image (-f)) (Y.image (-f)) =
        (Finset.image₂ (· - ·) (Y.image f) (Y.image f)).image (fun x => -x) := by
      ext w; simp only [Finset.mem_image₂, Finset.mem_image, Pi.neg_apply]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨f a - f b, ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩; exact ⟨-f a, ⟨a, ha, rfl⟩, -f b, ⟨b, hb, rfl⟩, by ring⟩
    rw [himg, Finset.card_image_of_injective _ neg_injective]
  rwa [heq] at h

end Conjectures.Goldbach.GreenTao2013.Additive
