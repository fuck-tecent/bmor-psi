import Mathlib
import Conjectures.Goldbach.SzemerediTrotter1983PointLineIncidences

open Finset

namespace Beck1983Proof

private noncomputable def lineOf (P : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) : Finset (ℝ × ℝ) :=
  letI := Classical.propDecidable
  P.filter (fun r => (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1))

private lemma mem_lineOf {P : Finset (ℝ × ℝ)} {p q r : ℝ × ℝ} :
    r ∈ lineOf P p q ↔ r ∈ P ∧ (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1) := by
  classical
  simp [lineOf]

private lemma lineOf_eq_of_mem {P : Finset (ℝ × ℝ)} {p q r s : ℝ × ℝ}
    (hpq : p ≠ q) (hrs : r ≠ s) (hr : r ∈ lineOf P p q) (hs : s ∈ lineOf P p q) :
    lineOf P r s = lineOf P p q := by
  have hr' := (mem_lineOf.mp hr).2
  have hs' := (mem_lineOf.mp hs).2
  ext t
  simp only [mem_lineOf, and_congr_right_iff]
  intro _
  constructor
  · intro hts
    by_cases hdx : q.1 - p.1 = 0
    · have hdy : q.2 - p.2 ≠ 0 := by
        intro h
        apply hpq
        exact Prod.ext (by linarith) (by linarith)
      have hrx : r.1 = p.1 := by
        have h0 : (q.2 - p.2) * (r.1 - p.1) = 0 := by rw [hdx, zero_mul] at hr'; exact hr'.symm
        linarith [(mul_eq_zero.mp h0).resolve_left hdy]
      have hsx : s.1 = p.1 := by
        have h0 : (q.2 - p.2) * (s.1 - p.1) = 0 := by rw [hdx, zero_mul] at hs'; exact hs'.symm
        linarith [(mul_eq_zero.mp h0).resolve_left hdy]
      have hsry : s.2 - r.2 ≠ 0 := by
        intro h
        apply hrs
        exact Prod.ext (by linarith) (by linarith)
      have htx : t.1 = p.1 := by
        have h0 : (s.2 - r.2) * (t.1 - p.1) = 0 := by
          rw [hsx, hrx, sub_self, zero_mul] at hts
          exact hts.symm
        linarith [(mul_eq_zero.mp h0).resolve_left hsry]
      rw [hdx, zero_mul, htx, sub_self, mul_zero]
    · have hsr : (s.2 - r.2) * (q.1 - p.1) = (q.2 - p.2) * (s.1 - r.1) := by
        linear_combination hs' - hr'
      have hsrx : s.1 - r.1 ≠ 0 := by
        intro h
        have hsy : s.2 - r.2 = 0 := by
          have : (s.2 - r.2) * (q.1 - p.1) = 0 := by rw [hsr, h, mul_zero]
          exact (mul_eq_zero.mp this).resolve_right hdx
        apply hrs
        exact Prod.ext (by linarith) (by linarith)
      have h3 : (s.1 - r.1) * ((q.1 - p.1) * (t.2 - p.2) - (q.2 - p.2) * (t.1 - p.1)) = 0 := by
        linear_combination (q.1 - p.1) * hts + (t.1 - r.1) * hsr + (s.1 - r.1) * hr'
      have h4 := (mul_eq_zero.mp h3).resolve_left hsrx
      linarith
  · intro ht
    by_cases hdx : q.1 - p.1 = 0
    · have hdy : q.2 - p.2 ≠ 0 := by
        intro h
        apply hpq
        exact Prod.ext (by linarith) (by linarith)
      have hrx : r.1 = p.1 := by
        have h0 : (q.2 - p.2) * (r.1 - p.1) = 0 := by rw [hdx, zero_mul] at hr'; exact hr'.symm
        linarith [(mul_eq_zero.mp h0).resolve_left hdy]
      have hsx : s.1 = p.1 := by
        have h0 : (q.2 - p.2) * (s.1 - p.1) = 0 := by rw [hdx, zero_mul] at hs'; exact hs'.symm
        linarith [(mul_eq_zero.mp h0).resolve_left hdy]
      have htx : t.1 = p.1 := by
        have h0 : (q.2 - p.2) * (t.1 - p.1) = 0 := by rw [hdx, zero_mul] at ht; exact ht.symm
        linarith [(mul_eq_zero.mp h0).resolve_left hdy]
      rw [hsx, hrx, htx, sub_self, zero_mul, mul_zero]
    · have hsr : (s.2 - r.2) * (q.1 - p.1) = (q.2 - p.2) * (s.1 - r.1) := by
        linear_combination hs' - hr'
      have h3 : (q.1 - p.1) * ((s.1 - r.1) * (t.2 - r.2) - (s.2 - r.2) * (t.1 - r.1)) = 0 := by
        linear_combination (s.1 - r.1) * ht - (t.1 - r.1) * hsr - (s.1 - r.1) * hr'
      have h4 := (mul_eq_zero.mp h3).resolve_left hdx
      linarith

private lemma lineOf_classification {P : Finset (ℝ × ℝ)} {p q : ℝ × ℝ} (hpq : p ≠ q) :
    (∃ x0 : ℝ, lineOf P p q = P.filter (fun r => r.1 = x0)) ∨
    (∃ mb : ℝ × ℝ, lineOf P p q = P.filter (fun r => r.2 = mb.1 * r.1 + mb.2)) := by
  classical
  by_cases hdx : q.1 - p.1 = 0
  · left
    refine ⟨p.1, ?_⟩
    have hdy : q.2 - p.2 ≠ 0 := by
      intro h
      apply hpq
      exact Prod.ext (by linarith) (by linarith)
    ext r
    simp only [mem_lineOf, mem_filter, and_congr_right_iff]
    intro _
    rw [hdx, zero_mul]
    constructor
    · intro h
      have h0 : r.1 - p.1 = 0 := (mul_eq_zero.mp h.symm).resolve_left hdy
      linarith
    · intro h
      rw [h, sub_self, mul_zero]
  · right
    let m : ℝ := (q.2 - p.2) / (q.1 - p.1)
    let b : ℝ := p.2 - m * p.1
    refine ⟨(m, b), ?_⟩
    ext r
    simp only [mem_lineOf, mem_filter, and_congr_right_iff]
    intro _
    have hmb : m * r.1 + b - p.2 = m * (r.1 - p.1) := by dsimp [b]; ring
    constructor
    · intro h
      have h1 : r.2 - p.2 = m * (r.1 - p.1) := by
        dsimp [m]
        field_simp [hdx]
        linarith
      linarith
    · intro h
      have h1 : r.2 - p.2 = m * (r.1 - p.1) := by linarith
      rw [h1]
      dsimp [m]
      field_simp [hdx]

private lemma card_vert_rich_le {P : Finset (ℝ × ℝ)} {S : Finset (Finset (ℝ × ℝ))} {k : ℝ}
    (hk : 0 < k)
    (hvert : ∀ L ∈ S, ∃ x0 : ℝ, L = P.filter (fun r => r.1 = x0))
    (hrich : ∀ L ∈ S, k ≤ (L.card : ℝ)) :
    (S.card : ℝ) ≤ (P.card : ℝ) / k := by
  classical
  have hdisj : Set.PairwiseDisjoint (S : Set (Finset (ℝ × ℝ))) id := by
    intro L1 hL1 L2 hL2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr1 hr2
    simp only [id_eq] at hr1 hr2
    obtain ⟨x1, hx1⟩ := hvert L1 hL1
    obtain ⟨x2, hx2⟩ := hvert L2 hL2
    have hr1' : r ∈ P.filter (fun t => t.1 = x1) := by rw [← hx1]; exact hr1
    have hr2' : r ∈ P.filter (fun t => t.1 = x2) := by rw [← hx2]; exact hr2
    have h1 : r.1 = x1 := (mem_filter.mp hr1').2
    have h2 : r.1 = x2 := (mem_filter.mp hr2').2
    apply hne
    rw [hx1, hx2, ← h1, h2]
  have hsub : S.biUnion id ⊆ P := by
    intro r hr
    obtain ⟨L, hL, hrL⟩ := mem_biUnion.mp hr
    simp only [id_eq] at hrL
    obtain ⟨x0, hx0⟩ := hvert L hL
    have hrL' : r ∈ P.filter (fun t => t.1 = x0) := by rw [← hx0]; exact hrL
    exact (mem_filter.mp hrL').1
  have hsum_le : ∑ L ∈ S, L.card ≤ P.card := by
    have hbi := Finset.card_biUnion hdisj
    simp only [id_eq] at hbi
    rw [← hbi]
    exact Finset.card_le_card hsub
  have hmul : (S.card : ℝ) * k ≤ (P.card : ℝ) := by
    calc
      (S.card : ℝ) * k = ∑ _L ∈ S, k := by simp
      _ ≤ ∑ L ∈ S, (L.card : ℝ) := Finset.sum_le_sum hrich
      _ = ((∑ L ∈ S, L.card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (P.card : ℝ) := by exact_mod_cast hsum_le
  exact (le_div_iff₀ hk).mpr hmul

private lemma card_nonvert_rich_le {P : Finset (ℝ × ℝ)} {S : Finset (Finset (ℝ × ℝ))}
    {C1 k : ℝ} (hC1 : 1 ≤ C1) (hk : 2 * C1 ≤ k)
    (hST : ∀ Q L : Finset (ℝ × ℝ),
      (((Q.product L).filter (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2)).card : ℝ) ≤
        C1 * (((Q.card : ℝ) ^ ((2 : ℝ) / 3)) * ((L.card : ℝ) ^ ((2 : ℝ) / 3)) +
          (Q.card : ℝ) + (L.card : ℝ)))
    (hnv : ∀ L ∈ S, ∃ mb : ℝ × ℝ, L = P.filter (fun r => r.2 = mb.1 * r.1 + mb.2))
    (hrich : ∀ L ∈ S, k ≤ (L.card : ℝ)) :
    (S.card : ℝ) ≤ 64 * C1 ^ 3 * (P.card : ℝ) ^ 2 / k ^ 3 + 4 * C1 * (P.card : ℝ) / k := by
  classical
  have hkpos : 0 < k := by linarith
  let phi : Finset (ℝ × ℝ) → ℝ × ℝ := fun L =>
    if h : ∃ mb : ℝ × ℝ, L = P.filter (fun r => r.2 = mb.1 * r.1 + mb.2)
    then Classical.choose h else (0, 0)
  have hphi_eq : ∀ L ∈ S, L = P.filter (fun r => r.2 = (phi L).1 * r.1 + (phi L).2) := by
    intro L hL
    have hex := hnv L hL
    have hval : phi L = Classical.choose hex := by
      dsimp only [phi]
      split_ifs
      rfl
    ext r
    conv_lhs => rw [Classical.choose_spec hex]
    simp only [mem_filter, hval]
  have hphi_inj : Set.InjOn phi (S : Set (Finset (ℝ × ℝ))) := by
    intro L1 hL1 L2 hL2 heq
    ext r
    conv_lhs => rw [hphi_eq L1 hL1]
    conv_rhs => rw [hphi_eq L2 hL2]
    simp only [mem_filter, heq]
  let Lset : Finset (ℝ × ℝ) := S.image phi
  have hLcard : Lset.card = S.card := Finset.card_image_of_injOn hphi_inj
  have hinc_eq : ∑ L ∈ S, L.card =
      ((P.product Lset).filter (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2)).card := by
    have h1 : ((P.product Lset).filter (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2)).card =
        ∑ mb ∈ Lset, (P.filter (fun r => r.2 = mb.1 * r.1 + mb.2)).card := by
      have hbi : (P.product Lset).filter (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2) =
          Lset.biUnion (fun mb => (P.filter (fun r => r.2 = mb.1 * r.1 + mb.2)).map
            ⟨fun r => (r, mb), fun r1 r2 h => (Prod.mk.inj h).1⟩) := by
        ext ⟨r, mb⟩
        simp only [mem_filter, mem_biUnion, mem_map]
        constructor
        · rintro ⟨hmem, heq⟩
          obtain ⟨hrP, hmbL⟩ := Finset.mem_product.mp hmem
          exact ⟨mb, hmbL, r, ⟨hrP, heq⟩, rfl⟩
        · rintro ⟨mb', hmb'L, r', ⟨hr'P, heq⟩, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          exact ⟨Finset.mem_product.mpr ⟨hr'P, hmb'L⟩, heq⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl ?_
        intro mb _
        exact Finset.card_map _
      · intro mb1 _ mb2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨r1, _, h1⟩ := mem_map.mp hx1
        obtain ⟨r2, _, h2⟩ := mem_map.mp hx2
        have h12 : (r1, mb1) = (r2, mb2) := h1.trans h2.symm
        exact hne (Prod.mk.inj h12).2
    rw [h1, Finset.sum_image (fun a ha b hb h => hphi_inj ha hb h)]
    refine Finset.sum_congr rfl ?_
    intro L hL
    rw [← hphi_eq L hL]
  have hinc_ge : k * (S.card : ℝ) ≤
      (((P.product Lset).filter (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2)).card : ℝ) := by
    rw [← hinc_eq]
    calc
      k * (S.card : ℝ) = ∑ _L ∈ S, k := by simp [mul_comm]
      _ ≤ ∑ L ∈ S, (L.card : ℝ) := Finset.sum_le_sum hrich
      _ = ((∑ L ∈ S, L.card : ℕ) : ℝ) := by push_cast; rfl
  have hST_S : k * (S.card : ℝ) ≤
      C1 * (((P.card : ℝ) ^ ((2 : ℝ) / 3)) * ((S.card : ℝ) ^ ((2 : ℝ) / 3)) +
        (P.card : ℝ) + (S.card : ℝ)) := by
    have h := hST P Lset
    rw [hLcard] at h
    exact le_trans hinc_ge h
  set m : ℝ := (S.card : ℝ)
  set n : ℝ := (P.card : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hhalf : (k / 2) * m ≤ C1 * (n ^ ((2 : ℝ) / 3) * m ^ ((2 : ℝ) / 3)) + C1 * n := by
    nlinarith
  have hcase : (k / 4) * m ≤ C1 * (n ^ ((2 : ℝ) / 3) * m ^ ((2 : ℝ) / 3)) ∨
      (k / 4) * m ≤ C1 * n := by
    by_contra hboth
    push Not at hboth
    linarith
  rcases hcase with hfirst | hsecond
  · have hm_le : m ≤ 64 * C1 ^ 3 * n ^ 2 / k ^ 3 := by
      have hcube : ((k / 4) * m) ^ 3 ≤ (C1 * (n ^ ((2 : ℝ) / 3) * m ^ ((2 : ℝ) / 3))) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hfirst 3
      have hrpow_n : (n ^ ((2 : ℝ) / 3)) ^ 3 = n ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
        norm_num
      have hrpow_m : (m ^ ((2 : ℝ) / 3)) ^ 3 = m ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]
        norm_num
      have hsimp : (k ^ 3 / 64) * m ^ 3 ≤ C1 ^ 3 * n ^ 2 * m ^ 2 := by
        have hl : ((k / 4) * m) ^ 3 = (k ^ 3 / 64) * m ^ 3 := by ring
        have hr : (C1 * (n ^ ((2 : ℝ) / 3) * m ^ ((2 : ℝ) / 3))) ^ 3 =
            C1 ^ 3 * n ^ 2 * m ^ 2 := by
          calc
            (C1 * (n ^ ((2 : ℝ) / 3) * m ^ ((2 : ℝ) / 3))) ^ 3
                = C1 ^ 3 * (n ^ ((2 : ℝ) / 3)) ^ 3 * (m ^ ((2 : ℝ) / 3)) ^ 3 := by ring
            _ = C1 ^ 3 * n ^ 2 * m ^ 2 := by rw [hrpow_n, hrpow_m]
        linarith
      by_cases hm_zero : m = 0
      · rw [hm_zero]; positivity
      · have hm_pos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm_zero)
        have hstep : (k ^ 3 / 64) * m ≤ C1 ^ 3 * n ^ 2 := by
          have hm2 : 0 < m ^ 2 := by positivity
          nlinarith
        rw [le_div_iff₀ (by positivity)]
        linarith
    have hnonneg : 0 ≤ 4 * C1 * n / k := by positivity
    linarith
  · have hm_le : m ≤ 4 * C1 * n / k := by
      rw [le_div_iff₀ hkpos]
      linarith
    have hnonneg : 0 ≤ 64 * C1 ^ 3 * n ^ 2 / k ^ 3 := by positivity
    linarith

private lemma card_all_rich_le {P : Finset (ℝ × ℝ)} {S : Finset (Finset (ℝ × ℝ))}
    {C1 k : ℝ} (hC1 : 1 ≤ C1) (hk : 2 * C1 ≤ k)
    (hST : ∀ Q L : Finset (ℝ × ℝ),
      (((Q.product L).filter (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2)).card : ℝ) ≤
        C1 * (((Q.card : ℝ) ^ ((2 : ℝ) / 3)) * ((L.card : ℝ) ^ ((2 : ℝ) / 3)) +
          (Q.card : ℝ) + (L.card : ℝ)))
    (hlines : ∀ L ∈ S, ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ L = lineOf P p q)
    (hrich : ∀ L ∈ S, k ≤ (L.card : ℝ)) :
    (S.card : ℝ) ≤ 64 * C1 ^ 3 * (P.card : ℝ) ^ 2 / k ^ 3 + 5 * C1 * (P.card : ℝ) / k := by
  classical
  let Sv := S.filter (fun L => ∃ x0 : ℝ, L = P.filter (fun r => r.1 = x0))
  let Snv := S.filter (fun L => ¬ ∃ x0 : ℝ, L = P.filter (fun r => r.1 = x0))
  have hpart : S.card = Sv.card + Snv.card := by
    have h := Finset.sum_filter_add_sum_filter_not S
      (fun L => ∃ x0 : ℝ, L = P.filter (fun r => r.1 = x0)) (fun _ => (1 : ℕ))
    simpa [Sv, Snv] using h.symm
  have hv_le : (Sv.card : ℝ) ≤ (P.card : ℝ) / k :=
    card_vert_rich_le (by linarith) (fun L hL => (mem_filter.mp hL).2)
      (fun L hL => hrich L (mem_filter.mp hL).1)
  have hnv_prop : ∀ L ∈ Snv, ∃ mb : ℝ × ℝ, L = P.filter (fun r => r.2 = mb.1 * r.1 + mb.2) := by
    intro L hL
    obtain ⟨hLS, hnotv⟩ := mem_filter.mp hL
    obtain ⟨p, _, q, _, hpq, rfl⟩ := hlines L hLS
    exact (lineOf_classification hpq).resolve_left hnotv
  have hnv_le : (Snv.card : ℝ) ≤
      64 * C1 ^ 3 * (P.card : ℝ) ^ 2 / k ^ 3 + 4 * C1 * (P.card : ℝ) / k :=
    card_nonvert_rich_le hC1 hk hST hnv_prop (fun L hL => hrich L (mem_filter.mp hL).1)
  have hkpos : 0 < k := by linarith
  have h1 : (P.card : ℝ) / k ≤ C1 * (P.card : ℝ) / k := by
    apply div_le_div_of_nonneg_right _ hkpos.le
    nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
  have hcast : (S.card : ℝ) = (Sv.card : ℝ) + (Snv.card : ℝ) := by exact_mod_cast hpart
  have hsum5 : C1 * (P.card : ℝ) / k + 4 * C1 * (P.card : ℝ) / k = 5 * C1 * (P.card : ℝ) / k := by
    ring
  linarith

private lemma sum_two_pow_inv_le (N : ℕ) :
    ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
  have hgeom : (∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j)) * (1 - 1 / 2) =
      1 - (1 / 2 : ℝ) ^ N := by
    have h := geom_sum_mul_neg (1 / 2 : ℝ) N
    linarith
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma sum_two_pow_le (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j) ≤ 2 * (2 : ℝ) ^ J := by
  have h := geom_sum_mul (2 : ℝ) (J + 1)
  have hpow : (2 : ℝ) ^ (J + 1) = 2 * (2 : ℝ) ^ J := by ring
  linarith

private lemma beck_of_st
    (hST0 :
      (letI := Classical.propDecidable;
      ∃ C : ℝ, 0 < C ∧
        ∀ P L : Finset (ℝ × ℝ),
          (((P.product L).filter (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2)).card : ℝ) ≤
            C * (((P.card : ℝ) ^ ((2 : ℝ) / 3)) * ((L.card : ℝ) ^ ((2 : ℝ) / 3)) +
              (P.card : ℝ) + (L.card : ℝ)))) :
    (letI := Classical.propDecidable;
    ∃ c : ℝ, 0 < c ∧
      ∀ P : Finset (ℝ × ℝ), 2 ≤ P.card →
        let lineOf (p q : ℝ × ℝ) : Finset (ℝ × ℝ) :=
          P.filter (fun r => (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1));
        (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ c * (P.card : ℝ) ≤ ((lineOf p q).card : ℝ)) ∨
        c * ((P.card : ℝ) ^ 2) ≤ ((P.offDiag.image (fun pq => lineOf pq.1 pq.2)).card : ℝ)) := by
  classical
  obtain ⟨C, hC_pos, hST_raw⟩ := hST0
  let C1 : ℝ := max C 4
  have hC1_ge4 : 4 ≤ C1 := le_max_right C 4
  have hC1_ge1 : 1 ≤ C1 := by linarith
  have hC1_pos : 0 < C1 := by linarith
  have hST : ∀ Q L : Finset (ℝ × ℝ),
      (((Q.product L).filter (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2)).card : ℝ) ≤
        C1 * (((Q.card : ℝ) ^ ((2 : ℝ) / 3)) * ((L.card : ℝ) ^ ((2 : ℝ) / 3)) +
          (Q.card : ℝ) + (L.card : ℝ)) := by
    intro Q L
    have h1 := hST_raw Q L
    have hnn : 0 ≤ ((Q.card : ℝ) ^ ((2 : ℝ) / 3)) * ((L.card : ℝ) ^ ((2 : ℝ) / 3)) +
        (Q.card : ℝ) + (L.card : ℝ) := by positivity
    calc
      _ ≤ C * _ := h1
      _ ≤ C1 * _ := mul_le_mul_of_nonneg_right (le_max_left C 4) hnn
  let K0 : ℝ := 4096 * C1 ^ 3
  have hK0_pos : 0 < K0 := by dsimp [K0]; positivity
  have hK0_ge : 2 * C1 ≤ K0 := by
    dsimp [K0]
    have : 1 ≤ C1 ^ 2 := by nlinarith
    nlinarith
  let c : ℝ := 1 / (4 * K0 ^ 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_small : 40 * C1 * c ≤ 1 / 8 := by
    dsimp [c, K0]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hC1_2 : 16 ≤ C1 ^ 2 := by nlinarith
    have hC1_5 : 1024 ≤ C1 ^ 5 := by nlinarith
    nlinarith
  refine ⟨c, hc_pos, ?_⟩
  intro P hP2
  dsimp only
  have hgoal_iff :
      ((∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ c * (P.card : ℝ) ≤ ((lineOf P p q).card : ℝ)) ∨
        c * ((P.card : ℝ) ^ 2) ≤ ((P.offDiag.image (fun pq => lineOf P pq.1 pq.2)).card : ℝ)) →
      ((∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ c * (P.card : ℝ) ≤
          ((@Finset.filter (ℝ × ℝ) (fun r => (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1))
            (fun a => Classical.propDecidable _) P).card : ℝ)) ∨
        c * ((P.card : ℝ) ^ 2) ≤
          ((@Finset.image ((ℝ × ℝ) × ℝ × ℝ) (Finset (ℝ × ℝ))
            (fun a b => Classical.propDecidable (a = b))
            (fun pq => @Finset.filter (ℝ × ℝ)
              (fun r => (pq.2.1 - pq.1.1) * (r.2 - pq.1.2) = (pq.2.2 - pq.1.2) * (r.1 - pq.1.1))
              (fun a => Classical.propDecidable _) P) P.offDiag).card : ℝ)) := by
    have hfeq : ∀ p q : ℝ × ℝ,
        @Finset.filter (ℝ × ℝ) (fun r => (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1))
          (fun a => Classical.propDecidable _) P = lineOf P p q := by
      intro p q
      ext r
      simp [mem_lineOf]
    have hieq :
        @Finset.image ((ℝ × ℝ) × ℝ × ℝ) (Finset (ℝ × ℝ))
          (fun a b => Classical.propDecidable (a = b))
          (fun pq => @Finset.filter (ℝ × ℝ)
            (fun r => (pq.2.1 - pq.1.1) * (r.2 - pq.1.2) = (pq.2.2 - pq.1.2) * (r.1 - pq.1.1))
            (fun a => Classical.propDecidable _) P) P.offDiag =
        P.offDiag.image (fun pq => lineOf P pq.1 pq.2) := by
      ext L
      simp only [Finset.mem_image, hfeq]
    intro h
    rcases h with ⟨p, hp, q, hq, hne, hc⟩ | hr
    · left
      exact ⟨p, hp, q, hq, hne, by rwa [hfeq]⟩
    · right
      rwa [hieq]
  apply hgoal_iff
  by_cases hleft : ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ c * (P.card : ℝ) ≤ ((lineOf P p q).card : ℝ)
  · exact Or.inl hleft
  right
  push Not at hleft
  let Lines : Finset (Finset (ℝ × ℝ)) := P.offDiag.image (fun pq => lineOf P pq.1 pq.2)
  have hLines_spec : ∀ L ∈ Lines, ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ L = lineOf P p q := by
    intro L hL
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hL
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hpq
    exact ⟨p, hp, q, hq, hne, rfl⟩
  have hLines_lt : ∀ L ∈ Lines, (L.card : ℝ) < c * (P.card : ℝ) := by
    intro L hL
    obtain ⟨p, hp, q, hq, hne, rfl⟩ := hLines_spec L hL
    exact hleft p hp q hq hne
  -- Partition P.offDiag by lineOf
  have hoff_eq : P.offDiag.card = ∑ L ∈ Lines, L.offDiag.card := by
    have hbi : P.offDiag = Lines.biUnion (fun L => L.offDiag) := by
      ext ⟨p, q⟩
      simp only [mem_offDiag, mem_biUnion]
      constructor
      · rintro ⟨hp, hq, hne⟩
        refine ⟨lineOf P p q, mem_image.mpr ⟨(p, q), mem_offDiag.mpr ⟨hp, hq, hne⟩, rfl⟩, ?_⟩
        refine ⟨mem_lineOf.mpr ⟨hp, by ring⟩, mem_lineOf.mpr ⟨hq, by ring⟩, hne⟩
      · rintro ⟨L, hL, hpL, hqL, hne⟩
        obtain ⟨r, _, s, _, hrs, rfl⟩ := hLines_spec L hL
        exact ⟨(mem_lineOf.mp hpL).1, (mem_lineOf.mp hqL).1, hne⟩
    rw [hbi, Finset.card_biUnion]
    intro L1 hL1 L2 hL2 hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    obtain ⟨hp1, hq1, hpq⟩ := mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := mem_offDiag.mp h2
    obtain ⟨r1, _, s1, _, hrs1, rfl⟩ := hLines_spec L1 hL1
    obtain ⟨r2, _, s2, _, hrs2, rfl⟩ := hLines_spec L2 hL2
    have e1 := lineOf_eq_of_mem hrs1 hpq hp1 hq1
    have e2 := lineOf_eq_of_mem hrs2 hpq hp2 hq2
    exact hne (by rw [← e1, e2])
  have hpair_ge : ((P.card : ℝ) ^ 2) / 2 ≤ ∑ L ∈ Lines, ((L.card : ℝ) ^ 2) := by
    have hcard_off : P.offDiag.card = P.card * (P.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    have hLoff : ∀ L ∈ Lines, L.offDiag.card ≤ L.card ^ 2 := by
      intro L _
      rw [Finset.offDiag_card, sq]
      exact Nat.sub_le _ _
    have hnat : P.card * (P.card - 1) ≤ ∑ L ∈ Lines, L.card ^ 2 := by
      rw [← hcard_off, hoff_eq]
      exact Finset.sum_le_sum hLoff
    have hreal : (P.card : ℝ) * ((P.card : ℝ) - 1) ≤ ∑ L ∈ Lines, (L.card : ℝ) ^ 2 := by
      have h1 : ((P.card * (P.card - 1) : ℕ) : ℝ) ≤ ((∑ L ∈ Lines, L.card ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ P.card), Nat.cast_one] at h1
      simpa [Nat.cast_sum, Nat.cast_pow] using h1
    have hn2 : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP2
    nlinarith
  -- Split Lines into poor (|L| < K0) and rich (K0 <= |L|)
  let Poor := Lines.filter (fun L => (L.card : ℝ) < K0)
  let Rich := Lines.filter (fun L => K0 ≤ (L.card : ℝ))
  have hsplit : ∑ L ∈ Lines, (L.card : ℝ) ^ 2 =
      ∑ L ∈ Poor, (L.card : ℝ) ^ 2 + ∑ L ∈ Rich, (L.card : ℝ) ^ 2 := by
    have h := Finset.sum_filter_add_sum_filter_not Lines (fun L => (L.card : ℝ) < K0)
      (fun L => (L.card : ℝ) ^ 2)
    have hR : Lines.filter (fun L => ¬ (L.card : ℝ) < K0) = Rich := by
      ext L; simp [Rich, not_lt]
    rw [← hR]
    exact h.symm
  have hpoor_le : ∑ L ∈ Poor, (L.card : ℝ) ^ 2 ≤ K0 ^ 2 * (Lines.card : ℝ) := by
    calc
      ∑ L ∈ Poor, (L.card : ℝ) ^ 2
          ≤ ∑ _L ∈ Poor, K0 ^ 2 := by
              apply Finset.sum_le_sum
              intro L hL
              have hlt := (mem_filter.mp hL).2
              exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le 2
      _ = (Poor.card : ℝ) * K0 ^ 2 := by simp
      _ ≤ (Lines.card : ℝ) * K0 ^ 2 := by
            gcongr
            exact Finset.filter_subset _ _
      _ = K0 ^ 2 * (Lines.card : ℝ) := by ring
  -- Bound Rich sum by (1/4) * n^2 using dyadic shells
  have hrich_le : ∑ L ∈ Rich, (L.card : ℝ) ^ 2 ≤ ((P.card : ℝ) ^ 2) / 4 := by
    by_cases hRich_empty : Rich = ∅
    · rw [hRich_empty, Finset.sum_empty]
      positivity
    · have hne_rich : Rich.Nonempty := Finset.nonempty_iff_ne_empty.mpr hRich_empty
      obtain ⟨L0, hL0⟩ := hne_rich
      have hK0_lt_cn : K0 < c * (P.card : ℝ) :=
        lt_of_le_of_lt (mem_filter.mp hL0).2 (hLines_lt L0 (mem_filter.mp hL0).1)
      let Jset := (Finset.range (P.card + 1)).filter (fun j => (2 : ℝ) ^ j * K0 < c * (P.card : ℝ))
      have h0_mem : 0 ∈ Jset := by
        simp only [Jset, mem_filter, mem_range, pow_zero, one_mul]
        exact ⟨Nat.succ_pos _, hK0_lt_cn⟩
      let J : ℕ := Jset.max' ⟨0, h0_mem⟩
      have hJ_mem : J ∈ Jset := Finset.max'_mem Jset ⟨0, h0_mem⟩
      have hJ_lt : (2 : ℝ) ^ J * K0 < c * (P.card : ℝ) := (mem_filter.mp hJ_mem).2
      let shell : ℕ → Finset (Finset (ℝ × ℝ)) := fun j =>
        Rich.filter (fun L => (2 : ℝ) ^ j * K0 ≤ (L.card : ℝ) ∧
          (L.card : ℝ) < (2 : ℝ) ^ (j + 1) * K0)
      have hcover : Rich ⊆ (Finset.range (J + 1)).biUnion shell := by
        intro L hL
        have hL_ge : K0 ≤ (L.card : ℝ) := (mem_filter.mp hL).2
        have hL_lt_cn : (L.card : ℝ) < c * (P.card : ℝ) := hLines_lt L (mem_filter.mp hL).1
        have hL_le_n : (L.card : ℝ) ≤ (P.card : ℝ) := by
          obtain ⟨p, _, q, _, _, rfl⟩ := hLines_spec L (mem_filter.mp hL).1
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        let S_L := (Finset.range (P.card + 1)).filter (fun j => (2 : ℝ) ^ j * K0 ≤ (L.card : ℝ))
        have h0L : 0 ∈ S_L := by
          simp only [S_L, mem_filter, mem_range, pow_zero, one_mul]
          exact ⟨Nat.succ_pos _, hL_ge⟩
        let jL := S_L.max' ⟨0, h0L⟩
        have hjL_mem : jL ∈ S_L := Finset.max'_mem S_L ⟨0, h0L⟩
        have hjL_le : (2 : ℝ) ^ jL * K0 ≤ (L.card : ℝ) := (mem_filter.mp hjL_mem).2
        have hjL_in_Jset : jL ∈ Jset := by
          simp only [Jset, mem_filter, mem_range]
          exact ⟨(mem_range.mp (mem_filter.mp hjL_mem).1), lt_of_le_of_lt hjL_le hL_lt_cn⟩
        have hjL_le_J : jL ≤ J := Finset.le_max' Jset jL hjL_in_Jset
        have hjL_lt_n : jL < P.card := by
          by_contra hge
          push Not at hge
          have h2n : (P.card : ℝ) < (2 : ℝ) ^ P.card := by
            exact_mod_cast Nat.lt_two_pow_self (n := P.card)
          have h2j : (2 : ℝ) ^ P.card ≤ (2 : ℝ) ^ jL :=
            pow_le_pow_right₀ (by norm_num) hge
          have hK1 : (1 : ℝ) ≤ K0 := by dsimp [K0]; nlinarith
          nlinarith
        have hjL_next : (L.card : ℝ) < (2 : ℝ) ^ (jL + 1) * K0 := by
          by_contra hge
          push Not at hge
          have hmem_succ : jL + 1 ∈ S_L := by
            simp only [S_L, mem_filter, mem_range]
            exact ⟨by omega, hge⟩
          have hle := Finset.le_max' S_L (jL + 1) hmem_succ
          omega
        refine mem_biUnion.mpr ⟨jL, mem_range.mpr (by omega), ?_⟩
        exact mem_filter.mpr ⟨hL, hjL_le, hjL_next⟩
      have hshell_disj : Set.PairwiseDisjoint (Finset.range (J + 1) : Set ℕ) shell := by
        intro j1 _ j2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro L h1 h2
        have hb1 := (mem_filter.mp h1).2
        have hb2 := (mem_filter.mp h2).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpow : (2 : ℝ) ^ (j1 + 1) ≤ (2 : ℝ) ^ j2 :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
        · have hpow : (2 : ℝ) ^ (j2 + 1) ≤ (2 : ℝ) ^ j1 :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
      have hsum_shells : ∑ L ∈ Rich, (L.card : ℝ) ^ 2 ≤
          ∑ j ∈ Finset.range (J + 1), ∑ L ∈ shell j, (L.card : ℝ) ^ 2 := by
        calc
          ∑ L ∈ Rich, (L.card : ℝ) ^ 2
              ≤ ∑ L ∈ (Finset.range (J + 1)).biUnion shell, (L.card : ℝ) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => sq_nonneg _)
          _ = ∑ j ∈ Finset.range (J + 1), ∑ L ∈ shell j, (L.card : ℝ) ^ 2 :=
                Finset.sum_biUnion hshell_disj
      have hshell_bound : ∀ j ∈ Finset.range (J + 1),
          ∑ L ∈ shell j, (L.card : ℝ) ^ 2 ≤
            (256 * C1 ^ 3 / K0) * ((1 / 2 : ℝ) ^ j) * (P.card : ℝ) ^ 2 +
            20 * C1 * (P.card : ℝ) * K0 * ((2 : ℝ) ^ j) := by
        intro j _
        let kj : ℝ := (2 : ℝ) ^ j * K0
        have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hkj_ge : 2 * C1 ≤ kj := by dsimp [kj]; nlinarith
        have hkj_pos : 0 < kj := by linarith
        have hcard_j : (shell j).card ≤
            64 * C1 ^ 3 * (P.card : ℝ) ^ 2 / kj ^ 3 + 5 * C1 * (P.card : ℝ) / kj :=
          card_all_rich_le hC1_ge1 hkj_ge hST
            (fun L hL => hLines_spec L (mem_filter.mp (mem_filter.mp hL).1).1)
            (fun L hL => (mem_filter.mp hL).2.1)
        have hsq_le : ∑ L ∈ shell j, (L.card : ℝ) ^ 2 ≤ 4 * kj ^ 2 * ((shell j).card : ℝ) := by
          calc
            ∑ L ∈ shell j, (L.card : ℝ) ^ 2
                ≤ ∑ _L ∈ shell j, (2 * kj) ^ 2 := by
                    apply Finset.sum_le_sum
                    intro L hL
                    have hlt : (L.card : ℝ) < 2 * kj := by
                      have h := (mem_filter.mp hL).2.2
                      dsimp [kj]
                      linarith [show (2 : ℝ) ^ (j + 1) * K0 = 2 * ((2 : ℝ) ^ j * K0) by ring]
                    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le 2
            _ = 4 * kj ^ 2 * ((shell j).card : ℝ) := by simp; ring
        have hmul := mul_le_mul_of_nonneg_left hcard_j (show (0 : ℝ) ≤ 4 * kj ^ 2 by positivity)
        have heq : 4 * kj ^ 2 * (64 * C1 ^ 3 * (P.card : ℝ) ^ 2 / kj ^ 3 +
              5 * C1 * (P.card : ℝ) / kj) =
            (256 * C1 ^ 3 / K0) * ((1 / 2 : ℝ) ^ j) * (P.card : ℝ) ^ 2 +
            20 * C1 * (P.card : ℝ) * K0 * ((2 : ℝ) ^ j) := by
          dsimp [kj]
          have h2ne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
          have hKne : K0 ≠ 0 := hK0_pos.ne'
          rw [one_div, inv_pow]
          field_simp [h2ne, hKne]
          ring
        linarith
      calc
        ∑ L ∈ Rich, (L.card : ℝ) ^ 2
            ≤ ∑ j ∈ Finset.range (J + 1),
                ((256 * C1 ^ 3 / K0) * ((1 / 2 : ℝ) ^ j) * (P.card : ℝ) ^ 2 +
                  20 * C1 * (P.card : ℝ) * K0 * ((2 : ℝ) ^ j)) :=
              le_trans hsum_shells (Finset.sum_le_sum hshell_bound)
        _ = (256 * C1 ^ 3 / K0) * (P.card : ℝ) ^ 2 *
              (∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ j) +
            20 * C1 * (P.card : ℝ) * K0 * (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j) := by
              rw [Finset.sum_add_distrib]
              congr 1
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl ?_
                intro j _
                ring
              · rw [Finset.mul_sum]
        _ ≤ (256 * C1 ^ 3 / K0) * (P.card : ℝ) ^ 2 * 2 +
            20 * C1 * (P.card : ℝ) * K0 * (2 * (2 : ℝ) ^ J) := by
              gcongr
              · exact sum_two_pow_inv_le (J + 1)
              · exact sum_two_pow_le J
        _ = (512 * C1 ^ 3 / K0) * (P.card : ℝ) ^ 2 +
            40 * C1 * (P.card : ℝ) * ((2 : ℝ) ^ J * K0) := by ring
        _ ≤ (1 / 8 : ℝ) * (P.card : ℝ) ^ 2 +
            40 * C1 * (P.card : ℝ) * (c * (P.card : ℝ)) := by
              have h1 : 512 * C1 ^ 3 / K0 = 1 / 8 := by
                dsimp [K0]
                have hC3 : C1 ^ 3 ≠ 0 := by positivity
                field_simp [hC3]
                norm_num
              rw [h1]
              gcongr
        _ = (1 / 8 + 40 * C1 * c) * (P.card : ℝ) ^ 2 := by ring
        _ ≤ (1 / 4 : ℝ) * (P.card : ℝ) ^ 2 := by nlinarith [sq_nonneg (P.card : ℝ)]
        _ = ((P.card : ℝ) ^ 2) / 4 := by ring
  have hmain : ((P.card : ℝ) ^ 2) / 4 ≤ K0 ^ 2 * (Lines.card : ℝ) := by linarith
  have hdiv : c * (P.card : ℝ) ^ 2 ≤ (Lines.card : ℝ) := by
    dsimp [c]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  exact hdiv

end Beck1983Proof

theorem Conjectures.Goldbach.Beck1983TwoExtremesPointLineTheorem : (letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧
  ∀ P : Finset (ℝ × ℝ), 2 ≤ P.card →
    let lineOf (p q : ℝ × ℝ) : Finset (ℝ × ℝ) :=
      P.filter (fun r => (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1));
    (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ c * (P.card : ℝ) ≤ ((lineOf p q).card : ℝ)) ∨
    c * ((P.card : ℝ) ^ 2) ≤ ((P.offDiag.image (fun pq => lineOf pq.1 pq.2)).card : ℝ)) :=
  Beck1983Proof.beck_of_st Conjectures.Goldbach.SzemerediTrotter1983PointLineIncidences
