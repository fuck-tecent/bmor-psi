import Mathlib

open scoped Pointwise BigOperators RealInnerProductSpace

namespace FreimanRuzsa1994

/-! ### Section 1: Pluennecke-Ruzsa and sumset helpers -/

private lemma add_eq_image_product (A B : Finset ℤ) :
    (A.product B).image (fun x : ℤ × ℤ => x.1 + x.2) = A + B := by
  ext x
  simp only [Finset.mem_image, Finset.mem_add]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨a, (Finset.mem_product.mp hab).1, b, (Finset.mem_product.mp hab).2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

private lemma sum_fin_mem_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : ∀ {m : ℕ} (f : Fin m → G), (∀ i, f i ∈ A) → (∑ i : Fin m, f i) ∈ m • A
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    rw [Fin.sum_univ_succ, succ_nsmul']
    exact Finset.add_mem_add (hf 0) (sum_fin_mem_nsmul A (fun i => f i.succ) (fun i => hf i.succ))

private lemma mem_two_nsmul_sub_two_nsmul_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (x : G) :
    x ∈ 2 • B - 2 • B ↔ ∃ b1 ∈ B, ∃ b2 ∈ B, ∃ b3 ∈ B, ∃ b4 ∈ B, b1 + b2 - b3 - b4 = x := by
  simp only [two_nsmul, Finset.mem_sub, Finset.mem_add]
  constructor
  · rintro ⟨u, ⟨b1, hb1, b2, hb2, rfl⟩, v, ⟨b3, hb3, b4, hb4, rfl⟩, rfl⟩
    exact ⟨b1, hb1, b2, hb2, b3, hb3, b4, hb4, by abel⟩
  · rintro ⟨b1, hb1, b2, hb2, b3, hb3, b4, hb4, rfl⟩
    exact ⟨b1 + b2, ⟨b1, hb1, b2, hb2, rfl⟩, b3 + b4, ⟨b3, hb3, b4, hb4, rfl⟩, by abel⟩

private lemma pluennecke_ruzsa_real {A : Finset ℤ} (hA : A.Nonempty) {K : ℝ}
    (hdbl : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) (m n : ℕ) :
    (((m • A - n • A).card : ℕ) : ℝ) ≤ K ^ (m + n) * (A.card : ℝ) := by
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A m n
  have hprR : (((m • A - n • A).card : ℕ) : ℝ) ≤
      (((A + A).card : ℝ) / (A.card : ℝ)) ^ (m + n) * (A.card : ℝ) := by
    have hcast := (NNRat.cast_le (K := ℝ)).mpr hpr
    simpa only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using hcast
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hdiv : ((A + A).card : ℝ) / (A.card : ℝ) ≤ K := (div_le_iff₀ hApos).mpr hdbl
  have hpow : (((A + A).card : ℝ) / (A.card : ℝ)) ^ (m + n) ≤ K ^ (m + n) :=
    pow_le_pow_left₀ (by positivity) hdiv (m + n)
  exact hprR.trans (mul_le_mul_of_nonneg_right hpow hApos.le)

private lemma add_two_sub_two_subset (A : Finset ℤ) :
    A + (2 • A - 2 • A) ⊆ 3 • A - 2 • A := by
  intro x hx
  rcases Finset.mem_add.mp hx with ⟨a, ha, y, hy, rfl⟩
  rcases Finset.mem_sub.mp hy with ⟨u, hu, v, hv, rfl⟩
  refine Finset.mem_sub.mpr ⟨a + u, ?_, v, hv, by abel⟩
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul']
  exact Finset.add_mem_add ha hu

/-! ### Section 2: Ruzsa modeling lemma -/

private lemma card_filter_dvd_le_div (q N : ℕ) [NeZero q] (hN : 0 < N) :
    ((Finset.univ.erase (0 : ZMod q)).filter (fun u : ZMod q => N ∣ u.val)).card ≤
      (q - 1) / N := by
  have hcard : (Finset.Icc 1 ((q - 1) / N)).card = (q - 1) / N := by
    simp [Nat.card_Icc]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun u : ZMod q => u.val / N) ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true] at hu
    rcases hu with ⟨hu0, hdvd⟩
    have hval_pos : 0 < u.val := by
      rcases Nat.eq_zero_or_pos u.val with h0 | hpos
      · exfalso
        exact hu0 ((ZMod.val_eq_zero u).mp h0)
      · exact hpos
    have hval_le : u.val ≤ q - 1 := by
      have hlt := ZMod.val_lt u
      omega
    have hdiv_pos : 1 ≤ u.val / N := by
      rcases hdvd with ⟨k, hk⟩
      have hkpos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        rw [hk0', mul_zero] at hk
        omega
      rw [hk, Nat.mul_div_cancel_left k hN]
      omega
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hdiv_pos, Nat.div_le_div_right hval_le⟩)
  · intro u hu v hv heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true] at hu hv
    have hu_eq : u.val = N * (u.val / N) := (Nat.mul_div_cancel' hu.2).symm
    have hv_eq : v.val = N * (v.val / N) := (Nat.mul_div_cancel' hv.2).symm
    have hval : u.val = v.val := by rw [hu_eq, hv_eq, heq]
    exact ZMod.val_injective q hval

private lemma card_filter_sub_dvd_le_div (q N : ℕ) [NeZero q] (hN : 0 < N) :
    ((Finset.univ.erase (0 : ZMod q)).filter (fun u : ZMod q => N ∣ (q - u.val))).card ≤
      (q - 1) / N := by
  have hneg : ∀ u : ZMod q, u ≠ 0 → (-u).val = q - u.val := by
    intro u hu
    rw [ZMod.neg_val]
    simp [hu]
  have hbi : ((Finset.univ.erase (0 : ZMod q)).filter (fun u : ZMod q => N ∣ (q - u.val))).card =
      ((Finset.univ.erase (0 : ZMod q)).filter (fun u : ZMod q => N ∣ u.val)).card := by
    refine Finset.card_bij (fun u _ => -u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
      refine ⟨neg_ne_zero.mpr hu.1, ?_⟩
      rw [hneg u hu.1]
      exact hu.2
    · intro u _ v _ huv
      exact neg_injective huv
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hu
      refine ⟨-u, ?_, neg_neg u⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨neg_ne_zero.mpr hu.1, ?_⟩
      rw [hneg u hu.1]
      have hlt : u.val < q := ZMod.val_lt u
      have hpos : 0 < u.val := Nat.pos_of_ne_zero (fun h0 => hu.1 ((ZMod.val_eq_zero u).mp h0))
      have hsub : q - (q - u.val) = u.val := by omega
      rw [hsub]
      exact hu.2
  rw [hbi]
  exact card_filter_dvd_le_div q N hN

private lemma int_mul_eq_zero_or_neg_one {q : ℕ} (hq : 0 < q) {Δ : ℤ} {r : ℕ} {k : ℤ}
    (h1 : -(q : ℤ) < Δ) (h2 : Δ < (q : ℤ)) (hr : r < q) (hk : Δ - (r : ℤ) = (q : ℤ) * k) :
    k = 0 ∨ k = -1 := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
  have hrZ : (r : ℤ) < (q : ℤ) := Nat.cast_lt.mpr hr
  have hr0 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
  have hlo : -2 * (q : ℤ) < (q : ℤ) * k := by linarith
  have hhi : (q : ℤ) * k < (q : ℤ) := by linarith
  have hk1 : -2 < k := by nlinarith
  have hk2 : k < 1 := by nlinarith
  omega

private lemma ruzsa_modeling_8 (A : Finset ℤ) (hA : A.Nonempty) :
    let S : Finset ℤ := 8 • A - 8 • A
    let N : ℕ := 2 * S.card
    0 < N ∧
    ∃ A' : Finset ℤ, A' ⊆ A ∧ A.card ≤ 8 * A'.card ∧
      ∃ φ : ℤ → ZMod N,
        ∀ a b : Fin 8 → ℤ, (∀ i, a i ∈ A') → (∀ i, b i ∈ A') →
          ((∑ i : Fin 8, a i = ∑ i : Fin 8, b i) ↔ (∑ i : Fin 8, φ (a i) = ∑ i : Fin 8, φ (b i))) := by
  intro S N
  have h0S : (0 : ℤ) ∈ S := by
    rcases hA with ⟨a0, ha0⟩
    have h8 : (∑ _ : Fin 8, a0) ∈ 8 • A := sum_fin_mem_nsmul A (fun _ => a0) (fun _ => ha0)
    exact Finset.mem_sub.mpr ⟨∑ _ : Fin 8, a0, h8, ∑ _ : Fin 8, a0, h8, sub_self _⟩
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0S⟩
  have hNpos : 0 < N := by dsimp [N]; omega
  refine ⟨hNpos, ?_⟩
  let M : ℕ := S.sup Int.natAbs + 1
  obtain ⟨q, hqM, hq_prime⟩ := Nat.exists_infinite_primes M
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_pos : 0 < q := hq_prime.pos
  have hq_gt : ∀ d ∈ S, d.natAbs < q := by
    intro d hd
    have hle : d.natAbs ≤ S.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hd
    omega
  have h_zmod_zero : ∀ d ∈ S, (d : ZMod q) = 0 → d = 0 := by
    intro d hd hdz
    have hdvd : (q : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d q).mp hdz
    have hdvdN : q ∣ d.natAbs := Int.natCast_dvd.mp hdvd
    have hlt := hq_gt d hd
    have h0 : d.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvdN hlt
    exact Int.natAbs_eq_zero.mp h0
  let U : Finset (ZMod q) := Finset.univ.erase 0
  have hU_card : U.card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  let badFor : ℤ → Finset (ZMod q) := fun d =>
    U.filter (fun t => N ∣ (t * (d : ZMod q)).val ∨ N ∣ (q - (t * (d : ZMod q)).val))
  have hbad_d : ∀ d ∈ S.erase 0, (badFor d).card ≤ 2 * ((q - 1) / N) := by
    intro d hd
    have hdS : d ∈ S := Finset.mem_of_mem_erase hd
    have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
    have hdq : (d : ZMod q) ≠ 0 := fun h => hd0 (h_zmod_zero d hdS h)
    have hbij : (badFor d).card =
        (U.filter (fun u : ZMod q => N ∣ u.val ∨ N ∣ (q - u.val))).card := by
      refine Finset.card_bij (fun t _ => t * (d : ZMod q)) ?_ ?_ ?_
      · intro t ht
        simp only [badFor, Finset.mem_filter, U, Finset.mem_erase, Finset.mem_univ,
          and_true] at ht ⊢
        exact ⟨mul_ne_zero ht.1 hdq, ht.2⟩
      · intro t1 _ t2 _ h12
        exact mul_right_cancel₀ hdq h12
      · intro u hu
        simp only [Finset.mem_filter, U, Finset.mem_erase, Finset.mem_univ, and_true] at hu
        refine ⟨u * (d : ZMod q)⁻¹, ?_, by rw [mul_assoc, inv_mul_cancel₀ hdq, mul_one]⟩
        simp only [badFor, Finset.mem_filter, U, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨mul_ne_zero hu.1 (inv_ne_zero hdq), ?_⟩
        rw [mul_assoc, inv_mul_cancel₀ hdq, mul_one]
        exact hu.2
    rw [hbij]
    have hsub : U.filter (fun u : ZMod q => N ∣ u.val ∨ N ∣ (q - u.val)) ⊆
        U.filter (fun u : ZMod q => N ∣ u.val) ∪
          U.filter (fun u : ZMod q => N ∣ (q - u.val)) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_union] at hu ⊢
      rcases hu.2 with h1 | h2
      · left; exact ⟨hu.1, h1⟩
      · right; exact ⟨hu.1, h2⟩
    have h1 := card_filter_dvd_le_div q N hNpos
    have h2 := card_filter_sub_dvd_le_div q N hNpos
    calc (U.filter (fun u : ZMod q => N ∣ u.val ∨ N ∣ (q - u.val))).card
        ≤ (U.filter (fun u : ZMod q => N ∣ u.val) ∪
            U.filter (fun u : ZMod q => N ∣ (q - u.val))).card := Finset.card_le_card hsub
      _ ≤ (U.filter (fun u : ZMod q => N ∣ u.val)).card +
            (U.filter (fun u : ZMod q => N ∣ (q - u.val))).card := Finset.card_union_le _ _
      _ ≤ (q - 1) / N + (q - 1) / N := Nat.add_le_add h1 h2
      _ = 2 * ((q - 1) / N) := by omega
  let badAll : Finset (ZMod q) := (S.erase 0).biUnion badFor
  have hbadAll_le : badAll.card ≤ (S.card - 1) * (2 * ((q - 1) / N)) := by
    calc badAll.card
        ≤ ∑ d ∈ S.erase 0, (badFor d).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S.erase 0, (2 * ((q - 1) / N)) := Finset.sum_le_sum hbad_d
      _ = (S.erase 0).card * (2 * ((q - 1) / N)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (S.card - 1) * (2 * ((q - 1) / N)) := by rw [Finset.card_erase_of_mem h0S]
  have hbadAll_lt : badAll.card < U.card := by
    rw [hU_card]
    have hq1 : 1 ≤ q - 1 := by
      have h2 := hq_prime.two_le
      omega
    have hmul : N * badAll.card < N * (q - 1) := by
      calc N * badAll.card
          ≤ N * ((S.card - 1) * (2 * ((q - 1) / N))) := Nat.mul_le_mul_left N hbadAll_le
        _ = (S.card - 1) * 2 * (N * ((q - 1) / N)) := by ring
        _ ≤ (S.card - 1) * 2 * (q - 1) :=
            Nat.mul_le_mul_left _ (Nat.mul_div_le (q - 1) N)
        _ < (2 * S.card) * (q - 1) := by
            have hltS : (S.card - 1) * 2 < 2 * S.card := by omega
            exact Nat.mul_lt_mul_of_pos_right hltS hq1
        _ = N * (q - 1) := rfl
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hgood_nonempty : (U \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : U ⊆ badAll := Finset.sdiff_eq_empty_iff_subset.mp hempty
    exact absurd (Finset.card_le_card hsub) (not_le.mpr hbadAll_lt)
  obtain ⟨t, ht⟩ := hgood_nonempty
  have htU : t ∈ U := (Finset.mem_sdiff.mp ht).1
  have htNotBad : t ∉ badAll := (Finset.mem_sdiff.mp ht).2
  have ht_good : ∀ d ∈ S.erase 0,
      ¬ (N ∣ (t * (d : ZMod q)).val) ∧ ¬ (N ∣ (q - (t * (d : ZMod q)).val)) := by
    intro d hd
    have hnot : t ∉ badFor d := fun hmem =>
      htNotBad (Finset.mem_biUnion.mpr ⟨d, hd, hmem⟩)
    simp only [badFor, Finset.mem_filter, htU, true_and, not_or] at hnot
    exact hnot
  let f : ℤ → ℕ := fun a => (t * (a : ZMod q)).val
  let bucket : ℤ → Fin 8 := fun a =>
    ⟨(8 * f a) / q, by
      have hlt : f a < q := ZMod.val_lt _
      have h8 : 8 * f a < 8 * q := by omega
      exact (Nat.div_lt_iff_lt_mul hq_pos).mpr h8⟩
  have hsum_buckets : ∑ j : Fin 8, (A.filter (fun a => bucket a = j)).card = A.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, ha, _⟩ => ha, fun ha => ⟨bucket a, ha, rfl⟩⟩
    · intro j1 _ j2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_filter] at ha1 ha2
      exact hne (ha1.2.symm.trans ha2.2)
  obtain ⟨j0, _, hj0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 8))
    (fun j => (A.filter (fun a => bucket a = j)).card) Finset.univ_nonempty
  let A' : Finset ℤ := A.filter (fun a => bucket a = j0)
  have hA'_sub : A' ⊆ A := Finset.filter_subset _ _
  have hA'_card : A.card ≤ 8 * A'.card := by
    calc A.card = ∑ j : Fin 8, (A.filter (fun a => bucket a = j)).card := hsum_buckets.symm
      _ ≤ ∑ _ : Fin 8, A'.card := Finset.sum_le_sum (fun j _ => hj0_max j (Finset.mem_univ j))
      _ = 8 * A'.card := by simp [A']
  refine ⟨A', hA'_sub, hA'_card, fun a => (f a : ZMod N), ?_⟩
  intro a b ha hb
  have hbound : ∀ g : Fin 8 → ℤ, (∀ i, g i ∈ A') →
      j0.val * q ≤ (∑ i : Fin 8, f (g i)) ∧ (∑ i : Fin 8, f (g i)) < (j0.val + 1) * q := by
    intro g hg
    have hlow : ∀ i : Fin 8, j0.val * q ≤ 8 * f (g i) := by
      intro i
      have hbi : (8 * f (g i)) / q = j0.val := by
        have hm := (Finset.mem_filter.mp (hg i)).2
        exact congrArg Fin.val hm
      rw [← hbi]
      exact Nat.div_mul_le_self (8 * f (g i)) q
    have hhi : ∀ i : Fin 8, 8 * f (g i) < (j0.val + 1) * q := by
      intro i
      have hbi : (8 * f (g i)) / q = j0.val := by
        have hm := (Finset.mem_filter.mp (hg i)).2
        exact congrArg Fin.val hm
      have hlt := Nat.lt_mul_div_succ (8 * f (g i)) hq_pos
      rw [hbi] at hlt
      linarith
    have hsum_low : ∑ _ : Fin 8, (j0.val * q) ≤ ∑ i : Fin 8, (8 * f (g i)) :=
      Finset.sum_le_sum (fun i _ => hlow i)
    have hsum_hi : ∑ i : Fin 8, (8 * f (g i)) < ∑ _ : Fin 8, ((j0.val + 1) * q) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hhi i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Finset.mul_sum] at hsum_low hsum_hi
    omega
  have ha_bd := hbound a ha
  have hb_bd := hbound b hb
  set X : ℕ := ∑ i : Fin 8, f (a i)
  set Y : ℕ := ∑ i : Fin 8, f (b i)
  set Δ : ℤ := (X : ℤ) - (Y : ℤ)
  set d : ℤ := (∑ i : Fin 8, a i) - (∑ i : Fin 8, b i)
  have hdS : d ∈ S := by
    refine Finset.mem_sub.mpr ⟨∑ i : Fin 8, a i,
      sum_fin_mem_nsmul A a (fun i => hA'_sub (ha i)),
      ∑ i : Fin 8, b i,
      sum_fin_mem_nsmul A b (fun i => hA'_sub (hb i)), rfl⟩
  have hXY_zmod : (Δ : ZMod q) = t * (d : ZMod q) := by
    have hX : (X : ZMod q) = t * ((∑ i : Fin 8, a i : ℤ) : ZMod q) := by
      simp only [X, f, Nat.cast_sum, ZMod.natCast_zmod_val, Int.cast_sum, Finset.mul_sum]
    have hY : (Y : ZMod q) = t * ((∑ i : Fin 8, b i : ℤ) : ZMod q) := by
      simp only [Y, f, Nat.cast_sum, ZMod.natCast_zmod_val, Int.cast_sum, Finset.mul_sum]
    simp only [Δ, d, Int.cast_sub, Int.cast_natCast, hX, hY, mul_sub]
  have hXY_range : -(q : ℤ) < Δ ∧ Δ < (q : ℤ) := by
    have ha1 : (j0.val * q : ℤ) ≤ (X : ℤ) := by exact_mod_cast ha_bd.1
    have ha2 : (X : ℤ) < ((j0.val + 1) * q : ℤ) := by exact_mod_cast ha_bd.2
    have hb1 : (j0.val * q : ℤ) ≤ (Y : ℤ) := by exact_mod_cast hb_bd.1
    have hb2 : (Y : ℤ) < ((j0.val + 1) * q : ℤ) := by exact_mod_cast hb_bd.2
    constructor <;> linarith
  constructor
  · intro heq
    have hd0 : d = 0 := sub_eq_zero.mpr heq
    have hΔ0 : (Δ : ZMod q) = 0 := by rw [hXY_zmod, hd0]; simp
    have hdvd : (q : ℤ) ∣ Δ := (ZMod.intCast_zmod_eq_zero_iff_dvd Δ q).mp hΔ0
    rcases hdvd with ⟨k, hk⟩
    have hqZ : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq_pos
    have hk0 : k = 0 := by nlinarith
    have hΔeq0 : Δ = 0 := by rw [hk, hk0, mul_zero]
    have hXY_eq : X = Y := by
      have : (X : ℤ) = (Y : ℤ) := sub_eq_zero.mp hΔeq0
      exact_mod_cast this
    calc ∑ i : Fin 8, ((f (a i) : ℕ) : ZMod N)
        = ((X : ℕ) : ZMod N) := by simp [X]
      _ = ((Y : ℕ) : ZMod N) := by rw [hXY_eq]
      _ = ∑ i : Fin 8, ((f (b i) : ℕ) : ZMod N) := by simp [Y]
  · intro hmod
    have hΔ_N : (Δ : ZMod N) = 0 := by
      have h1 : ((X : ℕ) : ZMod N) = ((Y : ℕ) : ZMod N) := by
        simpa [X, Y, Nat.cast_sum] using hmod
      simp only [Δ, Int.cast_sub, Int.cast_natCast, h1, sub_self]
    have hNdvd : (N : ℤ) ∣ Δ := (ZMod.intCast_zmod_eq_zero_iff_dvd Δ N).mp hΔ_N
    by_contra hne
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
    have hd_er : d ∈ S.erase 0 := Finset.mem_erase.mpr ⟨hd0, hdS⟩
    have hgood := ht_good d hd_er
    set r : ℕ := (t * (d : ZMod q)).val
    have hr_lt : r < q := ZMod.val_lt _
    have hr_mod : ((Δ - (r : ℤ) : ℤ) : ZMod q) = 0 := by
      rw [Int.cast_sub, hXY_zmod, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
    have hqdvd : (q : ℤ) ∣ (Δ - (r : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (Δ - (r : ℤ)) q).mp hr_mod
    rcases hqdvd with ⟨k, hk⟩
    have hkq := int_mul_eq_zero_or_neg_one hq_pos hXY_range.1 hXY_range.2 hr_lt hk
    rcases hkq with rfl | rfl
    · have hEq : Δ = (r : ℤ) := by linarith
      rw [hEq] at hNdvd
      exact hgood.1 (Int.natCast_dvd_natCast.mp hNdvd)
    · have hEq : -Δ = ((q - r : ℕ) : ℤ) := by
        have hr_le : r ≤ q := hr_lt.le
        have hcast : ((q - r : ℕ) : ℤ) = (q : ℤ) - (r : ℤ) := Nat.cast_sub hr_le
        linarith
      have hNdvd' : (N : ℤ) ∣ (-Δ) := dvd_neg.mpr hNdvd
      rw [hEq] at hNdvd'
      exact hgood.2 (Int.natCast_dvd_natCast.mp hNdvd')

private lemma freiman8_induces_freiman2_diff {N : ℕ} {A' : Finset ℤ} {φ : ℤ → ZMod N}
    (hφ : ∀ a b : Fin 8 → ℤ, (∀ i, a i ∈ A') → (∀ i, b i ∈ A') →
      ((∑ i : Fin 8, a i = ∑ i : Fin 8, b i) ↔ (∑ i : Fin 8, φ (a i) = ∑ i : Fin 8, φ (b i)))) :
    let B : Finset (ZMod N) := A'.image φ
    B.card = A'.card ∧
    ∃ ψ : ZMod N → ℤ,
      (∀ y ∈ 2 • B - 2 • B, ψ y ∈ 2 • A' - 2 • A') ∧
      Set.InjOn ψ (↑(2 • B - 2 • B) : Set (ZMod N)) ∧
      (∀ x ∈ 2 • B - 2 • B, ∀ y ∈ 2 • B - 2 • B, ∀ z ∈ 2 • B - 2 • B, ∀ w ∈ 2 • B - 2 • B,
        x + y = z + w → ψ x + ψ y = ψ z + ψ w) := by
  intro B
  have hφ_inj : Set.InjOn φ (A' : Set ℤ) := by
    intro a1 ha1 a2 ha2 heq
    have h8 := (hφ (fun _ => a1) (fun _ => a2) (fun _ => ha1) (fun _ => ha2)).mpr (by
      simp [heq])
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h8
    omega
  have hBcard : B.card = A'.card := Finset.card_image_of_injOn hφ_inj
  have h_exists_pre : ∀ y ∈ 2 • B - 2 • B,
      ∃ a1 ∈ A', ∃ a2 ∈ A', ∃ a3 ∈ A', ∃ a4 ∈ A',
        φ a1 + φ a2 - φ a3 - φ a4 = y := by
    intro y hy
    rcases (mem_two_nsmul_sub_two_nsmul_iff B y).mp hy with
      ⟨b1, hb1, b2, hb2, b3, hb3, b4, hb4, rfl⟩
    rcases Finset.mem_image.mp hb1 with ⟨a1, ha1, rfl⟩
    rcases Finset.mem_image.mp hb2 with ⟨a2, ha2, rfl⟩
    rcases Finset.mem_image.mp hb3 with ⟨a3, ha3, rfl⟩
    rcases Finset.mem_image.mp hb4 with ⟨a4, ha4, rfl⟩
    exact ⟨a1, ha1, a2, ha2, a3, ha3, a4, ha4, rfl⟩
  let ψ : ZMod N → ℤ := fun y =>
    if hy : y ∈ 2 • B - 2 • B then
      let h := h_exists_pre y hy
      h.choose + h.choose_spec.2.choose - h.choose_spec.2.choose_spec.2.choose -
        h.choose_spec.2.choose_spec.2.choose_spec.2.choose
    else 0
  have hψ_eq : ∀ y (hy : y ∈ 2 • B - 2 • B),
      ∃ a1 ∈ A', ∃ a2 ∈ A', ∃ a3 ∈ A', ∃ a4 ∈ A',
        φ a1 + φ a2 - φ a3 - φ a4 = y ∧ a1 + a2 - a3 - a4 = ψ y := by
    intro y hy
    have hval : ψ y =
        (h_exists_pre y hy).choose + (h_exists_pre y hy).choose_spec.2.choose -
          (h_exists_pre y hy).choose_spec.2.choose_spec.2.choose -
          (h_exists_pre y hy).choose_spec.2.choose_spec.2.choose_spec.2.choose := by
      simp [ψ, hy]
    rw [hval]
    set h := h_exists_pre y hy
    exact ⟨h.choose, h.choose_spec.1,
      h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1,
      h.choose_spec.2.choose_spec.2.choose, h.choose_spec.2.choose_spec.2.choose_spec.1,
      h.choose_spec.2.choose_spec.2.choose_spec.2.choose,
      h.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.1,
      h.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.2, rfl⟩
  refine ⟨hBcard, ψ, ?_, ?_, ?_⟩
  · intro y hy
    rcases hψ_eq y hy with ⟨a1, ha1, a2, ha2, a3, ha3, a4, ha4, _, hval⟩
    rw [← hval]
    exact (mem_two_nsmul_sub_two_nsmul_iff A' _).mpr ⟨a1, ha1, a2, ha2, a3, ha3, a4, ha4, rfl⟩
  · intro y1 hy1 y2 hy2 hEq
    have hy1' : y1 ∈ 2 • B - 2 • B := Finset.mem_coe.mp hy1
    have hy2' : y2 ∈ 2 • B - 2 • B := Finset.mem_coe.mp hy2
    rcases hψ_eq y1 hy1' with ⟨a1, ha1, a2, ha2, a3, ha3, a4, ha4, hy1_eq, hψ1⟩
    rcases hψ_eq y2 hy2' with ⟨b1, hb1, b2, hb2, b3, hb3, b4, hb4, hy2_eq, hψ2⟩
    have hsumZ' :
        ∑ i : Fin 8, (![a1, a2, b3, b4, a1, a1, a1, a1] : Fin 8 → ℤ) i =
        ∑ i : Fin 8, (![b1, b2, a3, a4, a1, a1, a1, a1] : Fin 8 → ℤ) i := by
      simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      omega
    have hsumM' := (hφ ![a1, a2, b3, b4, a1, a1, a1, a1] ![b1, b2, a3, a4, a1, a1, a1, a1]
      (by intro i; fin_cases i <;> assumption)
      (by intro i; fin_cases i <;> assumption)).mp hsumZ'
    simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hsumM'
    rw [← hy1_eq, ← hy2_eq]
    linear_combination hsumM'
  · intro x hx y hy z hz w hw hxyzw
    rcases hψ_eq x hx with ⟨x1, hx1, x2, hx2, x3, hx3, x4, hx4, hx_eq, hψx⟩
    rcases hψ_eq y hy with ⟨y1, hy1, y2, hy2, y3, hy3, y4, hy4, hy_eq, hψy⟩
    rcases hψ_eq z hz with ⟨z1, hz1, z2, hz2, z3, hz3, z4, hz4, hz_eq, hψz⟩
    rcases hψ_eq w hw with ⟨w1, hw1, w2, hw2, w3, hw3, w4, hw4, hw_eq, hψw⟩
    let u : Fin 8 → ℤ := ![x1, x2, y1, y2, z3, z4, w3, w4]
    let v : Fin 8 → ℤ := ![z1, z2, w1, w2, x3, x4, y3, y4]
    have hu : ∀ i, u i ∈ A' := by intro i; fin_cases i <;> assumption
    have hv : ∀ i, v i ∈ A' := by intro i; fin_cases i <;> assumption
    have hsumM : ∑ i : Fin 8, φ (u i) = ∑ i : Fin 8, φ (v i) := by
      simp only [u, v, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [← hx_eq, ← hy_eq, ← hz_eq, ← hw_eq] at hxyzw
      linear_combination hxyzw
    have hsumZ := (hφ u v hu hv).mpr hsumM
    simp only [u, v, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hsumZ
    omega

/-! ### Section 3: Bogolyubov lemma on ZMod N -/

private lemma sum_stdAddChar_mul {N : ℕ} [NeZero N] (t : ZMod N) :
    ∑ r : ZMod N, ZMod.stdAddChar (r * t) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with ht
  · subst ht
    simp only [mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · have hprim := ZMod.isPrimitive_stdAddChar N ht
    have h1 := AddChar.sum_eq_zero_of_ne_one hprim
    have h2 : ∀ r : ZMod N, ZMod.stdAddChar (r * t) = (ZMod.stdAddChar.mulShift t) r := by
      intro r
      simp [AddChar.mulShift_apply, mul_comm]
    simp_rw [h2]
    exact h1

private lemma conj_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change starRingEnd ℂ ((ZMod.toCircle x : Circle) : ℂ) = ((ZMod.toCircle (-x) : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private lemma norm_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  change ‖((ZMod.toCircle x : Circle) : ℂ)‖ = 1
  exact Circle.norm_coe _

private lemma re_stdAddChar_ge_neg_one {N : ℕ} [NeZero N] (x : ZMod N) :
    -1 ≤ (ZMod.stdAddChar x).re := by
  have h1 : |(ZMod.stdAddChar x).re| ≤ ‖ZMod.stdAddChar x‖ := Complex.abs_re_le_norm _
  rw [norm_stdAddChar] at h1
  exact (abs_le.mp h1).1

private lemma re_stdAddChar_nonneg_of_close_int {N : ℕ} [NeZero N] (r : ZMod N) (x m : ℤ)
    (h : |((r.val : ℝ) * (x : ℝ)) / (N : ℝ) - (m : ℝ)| ≤ 1 / 4) :
    0 ≤ (ZMod.stdAddChar (-(r * (x : ZMod N)))).re := by
  set k : ℤ := -((r.val : ℤ) * x)
  have hcast : -(r * (x : ZMod N)) = (k : ZMod N) := by
    simp only [k, Int.cast_neg, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]
  set θ : ℝ := 2 * Real.pi * (((r.val : ℝ) * (x : ℝ)) / (N : ℝ))
  have hexp : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ)) =
      (((-θ : ℝ) : ℂ) * Complex.I) := by
    simp only [k, θ]
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  set δ : ℝ := 2 * Real.pi * (((r.val : ℝ) * (x : ℝ)) / (N : ℝ) - (m : ℝ))
  have hθ : θ = δ + (m : ℝ) * (2 * Real.pi) := by
    simp only [θ, δ]
    ring
  rw [hθ, Real.cos_add_int_mul_two_pi]
  apply Real.cos_nonneg_of_mem_Icc
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs := abs_le.mp h
  constructor <;> nlinarith

private lemma bogolyubov_zmod {N : ℕ} [NeZero N] (B : Finset (ZMod N)) (hB : B.Nonempty) :
    ∃ R : Finset (ZMod N),
      (R.card : ℝ) ≤ 2 * ((N : ℝ) / (B.card : ℝ)) ^ 2 ∧
      ∀ x : ℤ,
        (∀ r ∈ R, ∃ m : ℤ, |((r.val : ℝ) * (x : ℝ)) / (N : ℝ) - (m : ℝ)| ≤ 1 / 4) →
        (x : ZMod N) ∈ 2 • B - 2 • B := by
  let fhat : ZMod N → ℂ := fun r => ∑ b ∈ B, ZMod.stdAddChar (r * b)
  have hfhat0 : fhat 0 = (B.card : ℂ) := by
    simp [fhat]
  have hnorm0 : ‖fhat 0‖ = (B.card : ℝ) := by
    rw [hfhat0, Complex.norm_natCast]
  have hparseval : ∑ r : ZMod N, ‖fhat r‖ ^ 2 = (N : ℝ) * (B.card : ℝ) := by
    have hC : ∑ r : ZMod N, fhat r * starRingEnd ℂ (fhat r) = (N : ℂ) * (B.card : ℂ) := by
      have hexp : ∀ r : ZMod N, fhat r * starRingEnd ℂ (fhat r) =
          ∑ b1 ∈ B, ∑ b2 ∈ B, ZMod.stdAddChar (r * (b2 - b1)) := by
        intro r
        simp only [fhat, map_sum, conj_stdAddChar, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hswap : ∀ b1 ∈ B, ∑ r : ZMod N, ∑ b2 ∈ B, ZMod.stdAddChar (r * (b2 - b1)) =
          ∑ b2 ∈ B, ∑ r : ZMod N, ZMod.stdAddChar (r * (b2 - b1)) := fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hswap]
      simp_rw [sum_stdAddChar_mul, sub_eq_zero]
      have hinner : ∀ b1 ∈ B, (∑ b2 ∈ B, if b2 = b1 then (N : ℂ) else 0) = (N : ℂ) := by
        intro b1 hb1
        simp [hb1]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hre := congrArg Complex.re hC
    have hlhs : (∑ r : ZMod N, fhat r * starRingEnd ℂ (fhat r)).re =
        ∑ r : ZMod N, ‖fhat r‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [RCLike.mul_conj]
      norm_cast
    rw [hlhs] at hre
    simpa using hre
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  let thresh : ℝ := (B.card : ℝ) ^ 3 / (2 * (N : ℝ))
  have hthresh_pos : 0 < thresh := by positivity
  let R : Finset (ZMod N) := Finset.univ.filter (fun r => r ≠ 0 ∧ thresh < ‖fhat r‖ ^ 2)
  have hR_card : (R.card : ℝ) ≤ 2 * ((N : ℝ) / (B.card : ℝ)) ^ 2 := by
    have h1 : (R.card : ℝ) * thresh ≤ ∑ r ∈ R, ‖fhat r‖ ^ 2 := by
      calc (R.card : ℝ) * thresh = ∑ _ ∈ R, thresh := by simp
        _ ≤ ∑ r ∈ R, ‖fhat r‖ ^ 2 := Finset.sum_le_sum (fun r hr => (Finset.mem_filter.mp hr).2.2.le)
    have h2 : ∑ r ∈ R, ‖fhat r‖ ^ 2 ≤ ∑ r : ZMod N, ‖fhat r‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun r => sq_nonneg _)
    have h3 : (R.card : ℝ) * thresh ≤ (N : ℝ) * (B.card : ℝ) := h1.trans (h2.trans hparseval.le)
    rw [show thresh = (B.card : ℝ) ^ 3 / (2 * (N : ℝ)) from rfl] at h3
    have h4 : (R.card : ℝ) * (B.card : ℝ) ^ 3 ≤ (N : ℝ) * (B.card : ℝ) * (2 * (N : ℝ)) := by
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))).mp (by
        simpa [mul_div_assoc] using h3)
    have h5 : (R.card : ℝ) * (B.card : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 := by
      nlinarith
    rw [div_pow, ← mul_div_assoc]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (B.card : ℝ) ^ 2)).mpr h5
  refine ⟨R, hR_card, ?_⟩
  intro x hx
  set y : ZMod N := (x : ZMod N)
  let B4 : Finset (ZMod N × ZMod N × ZMod N × ZMod N) := B ×ˢ (B ×ˢ (B ×ˢ B))
  let rep : ℕ :=
    (B4.filter (fun q => q.2.2.2 + q.2.2.1 - q.2.1 - q.1 = y)).card
  have hrep_eq : (N : ℝ) * (rep : ℝ) =
      ∑ r : ZMod N, ‖fhat r‖ ^ 4 * (ZMod.stdAddChar (-(r * y))).re := by
    have hC : ∑ r : ZMod N,
        ((‖fhat r‖ ^ 4 : ℝ) : ℂ) * ZMod.stdAddChar (-(r * y)) = (N : ℂ) * (rep : ℂ) := by
      have hterm : ∀ r : ZMod N,
          ((‖fhat r‖ ^ 4 : ℝ) : ℂ) * ZMod.stdAddChar (-(r * y)) =
          ∑ b1 ∈ B, ∑ b2 ∈ B, ∑ b3 ∈ B, ∑ b4 ∈ B,
            ZMod.stdAddChar (r * (b4 + b3 - b2 - b1 - y)) := by
        intro r
        have h4 : ((‖fhat r‖ ^ 4 : ℝ) : ℂ) =
            fhat r * fhat r * starRingEnd ℂ (fhat r) * starRingEnd ℂ (fhat r) := by
          have h2 : ((‖fhat r‖ ^ 2 : ℝ) : ℂ) = fhat r * starRingEnd ℂ (fhat r) := by
            rw [RCLike.mul_conj]
            norm_cast
          calc ((‖fhat r‖ ^ 4 : ℝ) : ℂ) = (((‖fhat r‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by push_cast; ring
            _ = (fhat r * starRingEnd ℂ (fhat r)) ^ 2 := by rw [h2]
            _ = fhat r * fhat r * starRingEnd ℂ (fhat r) * starRingEnd ℂ (fhat r) := by ring
        rw [h4]
        simp only [fhat, map_sum, conj_stdAddChar, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ =>
          Finset.sum_congr rfl fun b3 _ => Finset.sum_congr rfl fun b4 _ => ?_
        simp only [← AddChar.map_add_eq_mul]
        congr 1
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hs1 : ∀ b1 ∈ B,
          ∑ r : ZMod N, ∑ b2 ∈ B, ∑ b3 ∈ B, ∑ b4 ∈ B,
            ZMod.stdAddChar (r * (b4 + b3 - b2 - b1 - y)) =
          ∑ b2 ∈ B, ∑ b3 ∈ B, ∑ b4 ∈ B,
            ∑ r : ZMod N, ZMod.stdAddChar (r * (b4 + b3 - b2 - b1 - y)) := by
        intro b1 _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b2 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b3 _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hs1]
      simp_rw [sum_stdAddChar_mul, sub_eq_zero]
      have hcard_eq :
          ∑ b1 ∈ B, ∑ b2 ∈ B, ∑ b3 ∈ B, ∑ b4 ∈ B,
            (if b4 + b3 - b2 - b1 = y then (N : ℂ) else 0) =
          (N : ℂ) * (rep : ℂ) := by
        simp only [rep, B4, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero, Finset.sum_product]
      exact hcard_eq
    have hre := congrArg Complex.re hC
    rw [Complex.re_sum] at hre
    have hlhs : ∑ r : ZMod N,
        (((‖fhat r‖ ^ 4 : ℝ) : ℂ) * ZMod.stdAddChar (-(r * y))).re =
        ∑ r : ZMod N, ‖fhat r‖ ^ 4 * (ZMod.stdAddChar (-(r * y))).re := by
      refine Finset.sum_congr rfl fun r _ => Complex.re_ofReal_mul _ _
    rw [hlhs] at hre
    simpa using hre.symm
  let S_rest : Finset (ZMod N) := (Finset.univ.erase 0) \ R
  have hsplit : ∑ r : ZMod N, ‖fhat r‖ ^ 4 * (ZMod.stdAddChar (-(r * y))).re =
      ‖fhat 0‖ ^ 4 * (ZMod.stdAddChar (-(0 * y))).re +
      (∑ r ∈ R, ‖fhat r‖ ^ 4 * (ZMod.stdAddChar (-(r * y))).re) +
      (∑ r ∈ S_rest, ‖fhat r‖ ^ 4 * (ZMod.stdAddChar (-(r * y))).re) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod N))]
    have hRsub : R ⊆ Finset.univ.erase (0 : ZMod N) := by
      intro r hr
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hr).2.1, Finset.mem_univ r⟩
    have hunion : R ∪ S_rest = Finset.univ.erase (0 : ZMod N) := Finset.union_sdiff_of_subset hRsub
    have hdisj : Disjoint R S_rest := disjoint_sdiff_self_right
    rw [← hunion, Finset.sum_union hdisj, add_assoc]
  have hterm0 : ‖fhat 0‖ ^ 4 * (ZMod.stdAddChar (-(0 * y))).re = (B.card : ℝ) ^ 4 := by
    simp [hnorm0]
  have htermR : 0 ≤ ∑ r ∈ R, ‖fhat r‖ ^ 4 * (ZMod.stdAddChar (-(r * y))).re := by
    refine Finset.sum_nonneg fun r hr => mul_nonneg (by positivity) ?_
    rcases hx r hr with ⟨m, hm⟩
    exact re_stdAddChar_nonneg_of_close_int r x m hm
  have htermRest : -((B.card : ℝ) ^ 4 / 2) ≤
      ∑ r ∈ S_rest, ‖fhat r‖ ^ 4 * (ZMod.stdAddChar (-(r * y))).re := by
    have h1 : -(∑ r ∈ S_rest, ‖fhat r‖ ^ 4) ≤
        ∑ r ∈ S_rest, ‖fhat r‖ ^ 4 * (ZMod.stdAddChar (-(r * y))).re := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      have hge := re_stdAddChar_ge_neg_one (-(r * y))
      nlinarith [pow_nonneg (norm_nonneg (fhat r)) 4]
    have h2 : ∑ r ∈ S_rest, ‖fhat r‖ ^ 4 ≤ thresh * ∑ r ∈ S_rest, ‖fhat r‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr0 : r ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hr).1).1
      have hrNotR : r ∉ R := (Finset.mem_sdiff.mp hr).2
      have hle : ‖fhat r‖ ^ 2 ≤ thresh := by
        by_contra hgt
        push Not at hgt
        exact hrNotR (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0, hgt⟩)
      have hpow : ‖fhat r‖ ^ 4 = ‖fhat r‖ ^ 2 * ‖fhat r‖ ^ 2 := by ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have h3 : ∑ r ∈ S_rest, ‖fhat r‖ ^ 2 ≤ (N : ℝ) * (B.card : ℝ) := by
      rw [← hparseval]
      exact Finset.sum_le_univ_sum_of_nonneg (fun r => sq_nonneg _)
    have h4 : thresh * ∑ r ∈ S_rest, ‖fhat r‖ ^ 2 ≤ (B.card : ℝ) ^ 4 / 2 := by
      calc thresh * ∑ r ∈ S_rest, ‖fhat r‖ ^ 2
          ≤ thresh * ((N : ℝ) * (B.card : ℝ)) := mul_le_mul_of_nonneg_left h3 hthresh_pos.le
        _ = (B.card : ℝ) ^ 4 / 2 := by
            simp only [thresh]
            field_simp [hNpos.ne']
    linarith
  have hrep_pos : 0 < rep := by
    have hposR : 0 < (N : ℝ) * (rep : ℝ) := by
      rw [hrep_eq, hsplit, hterm0]
      have hB4 : 0 < (B.card : ℝ) ^ 4 := by positivity
      linarith
    have hrepR : (0 : ℝ) < (rep : ℝ) := by nlinarith
    exact Nat.cast_pos.mp hrepR
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hrep_pos
  simp only [B4, Finset.mem_filter, Finset.mem_product] at hq
  exact (mem_two_nsmul_sub_two_nsmul_iff B y).mpr
    ⟨q.2.2.2, hq.1.2.2.2, q.2.2.1, hq.1.2.2.1, q.2.1, hq.1.2.1, q.1, hq.1.1, hq.2⟩

/-! ### Section 4a: Hermite-KZ lattice basis reduction -/

private lemma nat_tri_succ (n : ℕ) : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  rcases n with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    have heven : 2 ∣ (k + 1) * k := (Nat.even_mul_pred_self (k + 1)).two_dvd
    have heven2 : 2 ∣ (k + 1 + 1) * (k + 1) := by
      have : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [this]
      exact dvd_add heven (dvd_mul_right 2 _)
    have h1 : 2 * (k + 1 + (k + 1) * k / 2) = (k + 1 + 1) * (k + 1) := by
      have hm := Nat.mul_div_cancel' heven
      linarith
    have h2 : 2 * ((k + 1 + 1) * (k + 1) / 2) = (k + 1 + 1) * (k + 1) := Nat.mul_div_cancel' heven2
    omega

private lemma linearIndependent_of_det_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) (v : Fin n → E) (hdet : b.det v ≠ 0) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmv : (b.toMatrix v).mulVec g = 0 := by
    ext i
    have h1 : b.equivFun (∑ j : Fin n, g j • v j) i = 0 := by
      rw [hg, map_zero, Pi.zero_apply]
    rw [map_sum, Finset.sum_apply] at h1
    simpa [Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, mul_comm] using h1
  have hisUnit : IsUnit (b.toMatrix v).det :=
    isUnit_iff_ne_zero.mpr (by simpa [Module.Basis.det_apply] using hdet)
  have hinv := congrArg ((b.toMatrix v)⁻¹.mulVec) hmv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hisUnit, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv
  intro i
  exact congrFun hinv i

private lemma mem_span_int_range_iff {E : Type*} [AddCommGroup E] {m : ℕ}
    (a : Fin m → E) (u : E) :
    u ∈ Submodule.span ℤ (Set.range a) ↔ ∃ z : Fin m → ℤ, ∑ j : Fin m, z j • a j = u := by
  constructor
  · intro hu
    rcases (Finsupp.mem_span_range_iff_exists_finsupp (R := ℤ)).mp hu with ⟨c, rfl⟩
    exact ⟨fun j => c j, (Finsupp.sum_fintype c (fun i x => x • a i) (fun _ => zero_smul _ _)).symm⟩
  · rintro ⟨z, rfl⟩
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ (z j) (Submodule.subset_span (Set.mem_range_self j))

private lemma exists_shortest_lattice_vec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) (a : Fin (n + 1) → E) (ha : LinearIndependent ℝ a) :
    ∃ v0 ∈ Submodule.span ℤ (Set.range a),
      v0 ≠ 0 ∧ ∀ u ∈ Submodule.span ℤ (Set.range a), u ≠ 0 → ‖v0‖ ≤ ‖u‖ := by
  classical
  let ba : Module.Basis (Fin (n + 1)) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank ha (by simp [hn])
  have hba : ∀ j, ba j = a j := fun j => by simp [ba]
  let Lc : E →L[ℝ] (Fin (n + 1) → ℝ) := ba.equivFun.toLinearMap.toContinuousLinearMap
  let B : ℤ := Int.ceil (‖Lc‖ * ‖a 0‖) + 1
  let box : Finset (Fin (n + 1) → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-B) B)
  let evalZ : (Fin (n + 1) → ℤ) → E := fun z => ∑ j : Fin (n + 1), z j • a j
  have hrepr : ∀ (z : Fin (n + 1) → ℤ) (j : Fin (n + 1)), Lc (evalZ z) j = (z j : ℝ) := by
    intro z j
    have hev : evalZ z = ∑ i : Fin (n + 1), (z i : ℝ) • ba i := by
      simp only [evalZ, hba, Int.cast_smul_eq_zsmul]
    change ba.equivFun (evalZ z) j = (z j : ℝ)
    rw [hev, map_sum, Finset.sum_apply]
    simp [Finsupp.single_apply]
  have hbox_mem : ∀ z : Fin (n + 1) → ℤ, ‖evalZ z‖ ≤ ‖a 0‖ → z ∈ box := by
    intro z hz
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hnorm1 : |(z j : ℝ)| ≤ ‖Lc (evalZ z)‖ := by
      rw [← hrepr z j, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (Lc (evalZ z)) j
    have hnorm2 : ‖Lc (evalZ z)‖ ≤ ‖Lc‖ * ‖evalZ z‖ := Lc.le_opNorm (evalZ z)
    have hnorm3 : ‖Lc‖ * ‖evalZ z‖ ≤ ‖Lc‖ * ‖a 0‖ :=
      mul_le_mul_of_nonneg_left hz (norm_nonneg Lc)
    have hB : ‖Lc‖ * ‖a 0‖ ≤ (B : ℝ) := by
      have hceil : ‖Lc‖ * ‖a 0‖ ≤ (Int.ceil (‖Lc‖ * ‖a 0‖) : ℝ) := Int.le_ceil _
      have hBcast : (B : ℝ) = (Int.ceil (‖Lc‖ * ‖a 0‖) : ℝ) + 1 := by simp [B]
      linarith
    have habs : |(z j : ℝ)| ≤ (B : ℝ) := hnorm1.trans (hnorm2.trans (hnorm3.trans hB))
    rcases abs_le.mp habs with ⟨hlo, hhi⟩
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  let S_short : Finset E := (box.image evalZ).erase 0
  have ha0_mem : a 0 ∈ S_short := by
    refine Finset.mem_erase.mpr ⟨ha.ne_zero 0, Finset.mem_image.mpr ?_⟩
    refine ⟨Pi.single 0 (1 : ℤ), hbox_mem _ ?_, ?_⟩
    · have heq : evalZ (Pi.single 0 (1 : ℤ)) = a 0 := by
        simp [evalZ]
      rw [heq]
    · simp [evalZ]
  obtain ⟨v0, hv0_mem, hv0_min⟩ :=
    Finset.exists_min_image S_short (fun u => ‖u‖) ⟨a 0, ha0_mem⟩
  have hv0_ne : v0 ≠ 0 := (Finset.mem_erase.mp hv0_mem).1
  have hv0_span : v0 ∈ Submodule.span ℤ (Set.range a) := by
    rcases Finset.mem_image.mp (Finset.mem_erase.mp hv0_mem).2 with ⟨z, _, rfl⟩
    exact (mem_span_int_range_iff a _).mpr ⟨z, rfl⟩
  refine ⟨v0, hv0_span, hv0_ne, ?_⟩
  intro u hu hu0
  by_cases hle : ‖u‖ ≤ ‖a 0‖
  · rcases (mem_span_int_range_iff a u).mp hu with ⟨z, rfl⟩
    have hu_short : evalZ z ∈ S_short :=
      Finset.mem_erase.mpr ⟨hu0, Finset.mem_image.mpr ⟨z, hbox_mem z hle, rfl⟩⟩
    exact hv0_min (evalZ z) hu_short
  · have hle0 : ‖v0‖ ≤ ‖a 0‖ := hv0_min (a 0) ha0_mem
    linarith

private theorem hermite_kz_reduction :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (_hn : Module.finrank ℝ E = n)
      (e : OrthonormalBasis (Fin n) ℝ E)
      (a : Fin n → E) (_ha : LinearIndependent ℝ a),
    ∃ v : Fin n → E,
      LinearIndependent ℝ v ∧
      (∀ i, v i ∈ Submodule.span ℤ (Set.range a)) ∧
      (∏ i : Fin n, ‖v i‖) ≤ (2 : ℝ) ^ (n * (n - 1) / 2) * |e.toBasis.det a|
  | 0, E, _, _, _, _, e, a, _ => by
      refine ⟨Fin.elim0, linearIndependent_empty_type, fun i => Fin.elim0 i, ?_⟩
      simp
  | n + 1, E, _, _, _, hn, e, a, ha => by
      classical
      let Λ : Submodule ℤ E := Submodule.span ℤ (Set.range a)
      obtain ⟨v0, hv0_mem, hv0_ne, hv0_min⟩ := exists_shortest_lattice_vec hn a ha
      have hv0_pos : 0 < ‖v0‖ := norm_pos_iff.mpr hv0_ne
      have hv0_sq_ne : ‖v0‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv0_pos.ne'
      let V : Submodule ℝ E := (Submodule.span ℝ ({v0} : Set E))ᗮ
      have hV_mem_iff : ∀ x : E, x ∈ V ↔ ⟪x, v0⟫ = 0 := by
        intro x
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hV_dim : Module.finrank ℝ V = n := by
        have hsum : Module.finrank ℝ (Submodule.span ℝ ({v0} : Set E)) + Module.finrank ℝ V =
            Module.finrank ℝ E :=
          Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v0} : Set E))
        have h1 : Module.finrank ℝ (Submodule.span ℝ ({v0} : Set E)) = 1 :=
          finrank_span_singleton hv0_ne
        omega
      let π : E →ₗ[ℝ] V :=
        { toFun := fun x => ⟨x - (⟪x, v0⟫ / ‖v0‖ ^ 2) • v0, by
            rw [hV_mem_iff, inner_sub_left, inner_smul_left]
            simp only [conj_trivial, real_inner_self_eq_norm_sq]
            field_simp [hv0_sq_ne]
            ring⟩
          map_add' := fun x y => by
            ext
            simp only [Submodule.coe_add, inner_add_left, add_div, add_smul]
            abel
          map_smul' := fun c x => by
            ext
            simp only [RingHom.id_apply, SetLike.val_smul, inner_smul_left, conj_trivial,
              mul_div_assoc, smul_sub, smul_smul] }
      have hπ_coe : ∀ x : E, (π x : E) = x - (⟪x, v0⟫ / ‖v0‖ ^ 2) • v0 := fun _ => rfl
      have hπ_v0 : π v0 = 0 := by
        ext
        simp only [hπ_coe, Submodule.coe_zero, real_inner_self_eq_norm_sq,
          div_self hv0_sq_ne, one_smul, sub_self]
      have hπ_ortho : ∀ x : E, ⟪(π x : E), v0⟫ = 0 := fun x => (hV_mem_iff _).mp (π x).2
      have hπ_pyth : ∀ x : E,
          ‖x‖ ^ 2 = ‖π x‖ ^ 2 + (⟪x, v0⟫ / ‖v0‖ ^ 2) ^ 2 * ‖v0‖ ^ 2 := by
        intro x
        set t : ℝ := ⟪x, v0⟫ / ‖v0‖ ^ 2
        have hx : x = (π x : E) + t • v0 := by simp [hπ_coe, t]
        conv_lhs => rw [hx]
        rw [norm_add_sq_real, inner_smul_right, hπ_ortho x, mul_zero, mul_zero, add_zero,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rfl
      have hπ_inner : ∀ (w : V) (x : E), ⟪(w : E), x⟫ = ⟪w, π x⟫ := by
        intro w x
        have hwv : ⟪(w : E), v0⟫ = 0 := (hV_mem_iff _).mp w.2
        change ⟪(w : E), x⟫ = ⟪(w : E), (π x : E)⟫
        rw [hπ_coe, inner_sub_right, inner_smul_right, hwv, mul_zero, sub_zero]
      have hlift_short : ∀ u ∈ Λ,
          ∃ k : ℤ,
            π (u - k • v0) = π u ∧
            ‖u - k • v0‖ ^ 2 ≤ ‖π u‖ ^ 2 + (1 / 4 : ℝ) * ‖v0‖ ^ 2 := by
        intro u _hu
        set t : ℝ := ⟪u, v0⟫ / ‖v0‖ ^ 2
        let k : ℤ := round t
        refine ⟨k, ?_, ?_⟩
        · have hk : π (u - k • v0) = π u - (k : ℝ) • π v0 := by
            rw [map_sub, ← Int.cast_smul_eq_zsmul ℝ k v0, map_smul]
          rw [hk, hπ_v0, smul_zero, sub_zero]
        · have hinner_sub : ⟪u - k • v0, v0⟫ / ‖v0‖ ^ 2 = t - (k : ℝ) := by
            rw [inner_sub_left, ← Int.cast_smul_eq_zsmul ℝ k v0, inner_smul_left]
            simp only [conj_trivial, real_inner_self_eq_norm_sq, t]
            field_simp [hv0_sq_ne]
          have hpyth := hπ_pyth (u - k • v0)
          have hπeq : π (u - k • v0) = π u := by
            rw [map_sub, ← Int.cast_smul_eq_zsmul ℝ k v0, map_smul, hπ_v0, smul_zero, sub_zero]
          rw [hπeq, hinner_sub] at hpyth
          have habs : |t - (k : ℝ)| ≤ 1 / 2 := abs_sub_round t
          have hsq : (t - (k : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp habs]
          nlinarith [sq_nonneg ‖v0‖]
      have hker_π : ∀ u ∈ Λ, π u = 0 → ∃ k : ℤ, u = k • v0 := by
        intro u hu hπ0
        obtain ⟨k, _, hle⟩ := hlift_short u hu
        rw [hπ0, norm_zero] at hle
        have hlt : ‖u - k • v0‖ < ‖v0‖ := by
          have hsq_lt : ‖u - k • v0‖ ^ 2 < ‖v0‖ ^ 2 := by nlinarith [sq_pos_of_pos hv0_pos]
          nlinarith [norm_nonneg (u - k • v0)]
        have hmem_sub : u - k • v0 ∈ Λ := Submodule.sub_mem Λ hu (Submodule.smul_mem Λ k hv0_mem)
        have hzero : u - k • v0 = 0 := by
          by_contra hne
          exact not_le_of_gt hlt (hv0_min _ hmem_sub hne)
        exact ⟨k, sub_eq_zero.mp hzero⟩
      have hlift_bound : ∀ u ∈ Λ, π u ≠ 0 →
          ∃ u' ∈ Λ, π u' = π u ∧ ‖u'‖ ≤ 2 * ‖π u‖ := by
        intro u hu hπne
        obtain ⟨k, hπeq, hle⟩ := hlift_short u hu
        let u' : E := u - k • v0
        have hu'_mem : u' ∈ Λ := Submodule.sub_mem Λ hu (Submodule.smul_mem Λ k hv0_mem)
        have hu'_ne : u' ≠ 0 := by
          intro h0
          apply hπne
          rw [← hπeq]
          simp [u', h0]
        have hmin_sq : ‖v0‖ ^ 2 ≤ ‖u'‖ ^ 2 := by
          have h1 := hv0_min u' hu'_mem hu'_ne
          nlinarith [norm_nonneg v0, norm_nonneg u']
        have hπ_lb : (3 / 4 : ℝ) * ‖v0‖ ^ 2 ≤ ‖π u‖ ^ 2 := by linarith
        have hu'_sq : ‖u'‖ ^ 2 ≤ (2 * ‖π u‖) ^ 2 := by nlinarith
        refine ⟨u', hu'_mem, hπeq, ?_⟩
        nlinarith [norm_nonneg u', norm_nonneg (π u)]
      have ha_Z : LinearIndependent ℤ a := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hgR : ∑ i : Fin (n + 1), (g i : ℝ) • a i = 0 := by
          simpa only [Int.cast_smul_eq_zsmul] using hg
        have h0 := Fintype.linearIndependent_iff.mp ha (fun i => (g i : ℝ)) hgR
        intro i
        exact_mod_cast h0 i
      let bΛ : Module.Basis (Fin (n + 1)) ℤ Λ :=
        Module.Basis.span ha_Z
      have hbΛ_coe : ∀ j : Fin (n + 1), ((bΛ j : Λ) : E) = a j := fun j =>
        Module.Basis.coe_span_apply ha_Z j
      have : Module.Finite ℤ Λ := Module.Finite.of_basis bΛ
      let πZ : Λ →ₗ[ℤ] V := (π.restrictScalars ℤ).comp Λ.subtype
      let Λbar : Submodule ℤ V := LinearMap.range πZ
      have : Module.Finite ℤ Λbar := by
        change Module.Finite ℤ (LinearMap.range πZ)
        infer_instance
      have : Module.IsTorsionFree ℤ Λbar := by
        refine Module.IsTorsionFree.of_smul_eq_zero ?_
        intro z w hzw
        by_cases hz : z = 0
        · left; exact hz
        · right
          ext
          have hzw' : (z : ℝ) • ((w : V) : E) = 0 := by
            have h1 : ((z • w : Λbar) : V) = 0 := congrArg Subtype.val hzw
            have h2 : (((z • w : Λbar) : V) : E) = 0 := congrArg Subtype.val h1
            simpa [Int.cast_smul_eq_zsmul] using h2
          have hzR : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz
          have h0 : ((w : V) : E) = 0 := (smul_eq_zero.mp hzw').resolve_left hzR
          exact congrArg Subtype.val (Subtype.ext h0)
      have : Module.Free ℤ Λbar := Module.free_of_finite_type_torsion_free'
      let ι := Module.Free.ChooseBasisIndex ℤ Λbar
      have : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ Λbar
      let m : ℕ := Fintype.card ι
      let bbar0 : Module.Basis (Fin m) ℤ Λbar :=
        (Module.Free.chooseBasis ℤ Λbar).reindex (Fintype.equivFin ι)
      have hsurj : ∀ i : Fin m, ∃ u : Λ, πZ.rangeRestrict u = bbar0 i := by
        intro i
        rcases (bbar0 i).2 with ⟨u, hu⟩
        exact ⟨u, Subtype.ext hu⟩
      let b_lift0 : Fin m → Λ := fun i => (hsurj i).choose
      have hb_lift0 : ∀ i : Fin m, πZ.rangeRestrict (b_lift0 i) = bbar0 i :=
        fun i => (hsurj i).choose_spec
      let v0Λ : Λ := ⟨v0, hv0_mem⟩
      let b_all0 : Fin (m + 1) → Λ := Fin.cons v0Λ b_lift0
      have hb_all0_ind : LinearIndependent ℤ b_all0 := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hmap := congrArg πZ.rangeRestrict hg
        rw [map_zero, Fin.sum_univ_succ, map_add, map_smul, map_sum] at hmap
        have hv0_ker : πZ.rangeRestrict v0Λ = 0 := by
          ext
          exact congrArg Subtype.val hπ_v0
        simp only [b_all0, Fin.cons_zero, Fin.cons_succ, hv0_ker, smul_zero, zero_add,
          map_smul, hb_lift0] at hmap
        have hsucc0 : ∀ i : Fin m, g i.succ = 0 :=
          Fintype.linearIndependent_iff.mp bbar0.linearIndependent (fun i => g i.succ) hmap
        rw [Fin.sum_univ_succ] at hg
        have hrest0 : ∑ i : Fin m, g i.succ • b_all0 i.succ = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hsucc0 i, zero_smul]
        rw [hrest0, add_zero] at hg
        have hg0_E : (g 0 : ℝ) • v0 = 0 := by
          have h1 : ((g 0 • v0Λ : Λ) : E) = 0 := congrArg Subtype.val hg
          simpa [v0Λ, Int.cast_smul_eq_zsmul] using h1
        have hg0 : g 0 = 0 := by
          have h1 := (smul_eq_zero.mp hg0_E).resolve_right hv0_ne
          exact_mod_cast h1
        intro i
        refine Fin.cases hg0 hsucc0 i
      have hb_all0_span : ⊤ ≤ Submodule.span ℤ (Set.range b_all0) := by
        intro u _
        let c : Fin m → ℤ := fun i => bbar0.repr (πZ.rangeRestrict u) i
        have hrepr_u : πZ.rangeRestrict u = ∑ i : Fin m, c i • bbar0 i := by
          exact (bbar0.sum_repr (πZ.rangeRestrict u)).symm
        let diff : Λ := u - ∑ i : Fin m, c i • b_lift0 i
        have hπ_diff : π (diff : E) = 0 := by
          have h1 : πZ.rangeRestrict diff = 0 := by
            simp only [diff, map_sub, map_sum, map_smul, hb_lift0, ← hrepr_u, sub_self]
          exact congrArg Subtype.val h1
        obtain ⟨k, hk⟩ := hker_π (diff : E) diff.2 hπ_diff
        have hu_eq : u = k • v0Λ + ∑ i : Fin m, c i • b_lift0 i := by
          ext
          have hdiff_coe : (diff : E) = (u : E) - ∑ i : Fin m, c i • ((b_lift0 i : Λ) : E) := by
            simp [diff]
          rw [hk] at hdiff_coe
          simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, v0Λ]
          exact (eq_sub_iff_add_eq.mp hdiff_coe).symm
        rw [hu_eq]
        refine Submodule.add_mem _
          (Submodule.smul_mem _ k (Submodule.subset_span (Set.mem_range_self 0))) ?_
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ (c i) (Submodule.subset_span (Set.mem_range_self i.succ))
      let b_all_basis0 : Module.Basis (Fin (m + 1)) ℤ Λ :=
        Module.Basis.mk hb_all0_ind hb_all0_span
      have hm_eq : m = n := by
        have h1 : Module.finrank ℤ Λ = n + 1 := by
          rw [Module.finrank_eq_card_basis bΛ, Fintype.card_fin]
        have h2 : Module.finrank ℤ Λ = m + 1 := by
          rw [Module.finrank_eq_card_basis b_all_basis0, Fintype.card_fin]
        omega
      let bbar : Module.Basis (Fin n) ℤ Λbar := bbar0.reindex (finCongr hm_eq)
      let b_all_basis : Module.Basis (Fin (n + 1)) ℤ Λ :=
        b_all_basis0.reindex (finCongr (congrArg Nat.succ hm_eq))
      let b : Fin (n + 1) → E := fun j => ((b_all_basis j : Λ) : E)
      have hb0 : b 0 = v0 := by
        dsimp only [b, b_all_basis]
        rw [Module.Basis.reindex_apply]
        have h0 : (finCongr (congrArg Nat.succ hm_eq)).symm 0 = 0 := by ext; rfl
        rw [h0]
        simp [b_all_basis0, b_all0, v0Λ]
      let a' : Fin n → V := fun i => (bbar i : V)
      have hπ_b_succ : ∀ i : Fin n, π (b i.succ) = a' i := by
        intro i
        set j : Fin m := (finCongr hm_eq).symm i
        have hidx : (finCongr (congrArg Nat.succ hm_eq)).symm i.succ = j.succ := by
          ext; rfl
        have hb_eq : b i.succ = ((b_lift0 j : Λ) : E) := by
          dsimp only [b, b_all_basis]
          rw [Module.Basis.reindex_apply, hidx]
          simp [b_all_basis0, b_all0]
        have ha'_eq : a' i = (bbar0 j : V) := by
          dsimp only [a', bbar]
          rw [Module.Basis.reindex_apply]
        rw [hb_eq, ha'_eq]
        exact congrArg Subtype.val (hb_lift0 j)
      have ha'_span : Submodule.span ℤ (Set.range a') = Λbar := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact (bbar i).2
        · intro y hy
          have hsum := bbar.sum_repr ⟨y, hy⟩
          have hcoe : ∑ i : Fin n, bbar.repr ⟨y, hy⟩ i • a' i = y := by
            have h1 : ((∑ i : Fin n, bbar.repr ⟨y, hy⟩ i • bbar i : Λbar) : V) = y :=
              congrArg Subtype.val hsum
            rw [Submodule.coe_sum] at h1
            exact h1
          rw [← hcoe]
          exact Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
      let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := bΛ.toMatrix b_all_basis
      let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := b_all_basis.toMatrix bΛ
      have hPQ : P * Q = 1 := by
        simp [P, Q]
      have hPdet_abs : |((P.det : ℤ) : ℝ)| = 1 := by
        have hmul : P.det * Q.det = 1 := by
          rw [← Matrix.det_mul, hPQ, Matrix.det_one]
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h1, _⟩ | ⟨h1, _⟩
        · simp [h1]
        · simp [h1]
      have htoMat_eq : e.toBasis.toMatrix b =
          e.toBasis.toMatrix a * (Int.castRingHom ℝ).mapMatrix P := by
        ext i j
        rw [Matrix.mul_apply, Module.Basis.toMatrix_apply]
        have hbj : b j = ∑ k : Fin (n + 1), (P k j : ℝ) • a k := by
          have hsum := (bΛ.sum_repr (b_all_basis j)).symm
          have hcoe := congrArg Subtype.val hsum
          simp only [Submodule.coe_sum, SetLike.val_smul, hbΛ_coe] at hcoe
          simpa [b, P, Module.Basis.toMatrix_apply, Int.cast_smul_eq_zsmul] using hcoe
        change e.toBasis.equivFun (b j) i = _
        rw [hbj, map_sum, Finset.sum_apply]
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
          Matrix.map_apply, Int.coe_castRingHom, Module.Basis.toMatrix_apply,
          Module.Basis.equivFun_apply, mul_comm]
      have hdet_ba : |e.toBasis.det b| = |e.toBasis.det a| := by
        rw [Module.Basis.det_apply, htoMat_eq, Matrix.det_mul,
          ← RingHom.map_det (Int.castRingHom ℝ), abs_mul, ← Module.Basis.det_apply]
        simp only [Int.coe_castRingHom, hPdet_abs, mul_one]
      have hb_ind_R : LinearIndependent ℝ b := by
        refine linearIndependent_of_det_ne_zero e.toBasis b ?_
        intro h0
        have h1 : |e.toBasis.det a| = 0 := by rw [← hdet_ba, h0, abs_zero]
        have ha_det_ne : e.toBasis.det a ≠ 0 := by
          let ba : Module.Basis (Fin (n + 1)) ℝ E :=
            basisOfLinearIndependentOfCardEqFinrank ha (by simp [hn])
          have hba_eq : ⇑ba = a := by ext j; simp [ba]
          have hmul1 : e.toBasis.toMatrix a * ba.toMatrix e.toBasis = 1 := by
            rw [← hba_eq, Module.Basis.toMatrix_mul_toMatrix_flip]
          have hdet1 : (e.toBasis.toMatrix a).det * (ba.toMatrix e.toBasis).det = 1 := by
            rw [← Matrix.det_mul, hmul1, Matrix.det_one]
          rw [Module.Basis.det_apply]
          intro hdet0
          rw [hdet0, zero_mul] at hdet1
          exact zero_ne_one hdet1
        exact ha_det_ne (abs_eq_zero.mp h1)
      have ha'_ind_R : LinearIndependent ℝ a' := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsum_ker : π (∑ i : Fin n, g i • b i.succ) = 0 := by
          rw [map_sum]
          simp only [map_smul, hπ_b_succ, hg]
        set c0 : ℝ := ⟪∑ i : Fin n, g i • b i.succ, v0⟫ / ‖v0‖ ^ 2
        have hlin : (-c0) • b 0 + ∑ i : Fin n, g i • b i.succ = 0 := by
          have h1 : (π (∑ i : Fin n, g i • b i.succ) : E) = 0 := congrArg Subtype.val hsum_ker
          rw [hπ_coe] at h1
          rw [hb0, neg_smul, neg_add_eq_sub]
          exact h1
        let gAll : Fin (n + 1) → ℝ := Fin.cons (-c0) g
        have hgAll : ∑ j : Fin (n + 1), gAll j • b j = 0 := by
          rw [Fin.sum_univ_succ]
          simpa [gAll] using hlin
        have h0 := Fintype.linearIndependent_iff.mp hb_ind_R gAll hgAll
        intro i
        simpa [gAll] using h0 i.succ
      let eV : OrthonormalBasis (Fin n) ℝ V :=
        (stdOrthonormalBasis ℝ V).reindex (finCongr hV_dim)
      let e'_fun : Fin (n + 1) → E := Fin.cons ((‖v0‖⁻¹) • v0) (fun i => (eV i : E))
      have he'_ortho : Orthonormal ℝ e'_fun := by
        rw [orthonormal_iff_ite]
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [e'_fun, Fin.cons_zero, inner_smul_left, inner_smul_right, conj_trivial,
            real_inner_self_eq_norm_sq, ite_true]
          field_simp [hv0_pos.ne']
        · simp only [e'_fun, Fin.cons_zero, Fin.cons_succ, inner_smul_left, conj_trivial]
          have h0 : ⟪(eV j' : E), v0⟫ = 0 := (hV_mem_iff _).mp (eV j').2
          rw [real_inner_comm, h0, mul_zero]
          exact (ite_eq_right_iff.mpr fun h => absurd h.symm (Fin.succ_ne_zero j')).symm
        · simp only [e'_fun, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ite_false,
            inner_smul_right]
          have h0 : ⟪(eV i' : E), v0⟫ = 0 := (hV_mem_iff _).mp (eV i').2
          rw [h0, mul_zero]
        · simp only [e'_fun, Fin.cons_succ, Fin.succ_inj]
          exact orthonormal_iff_ite.mp eV.orthonormal i' j'
      let be' : Module.Basis (Fin (n + 1)) ℝ E :=
        basisOfLinearIndependentOfCardEqFinrank he'_ortho.linearIndependent (by simp [hn])
      have hbe'_eq : ⇑be' = e'_fun := by ext j; simp [be']
      let e' : OrthonormalBasis (Fin (n + 1)) ℝ E :=
        be'.toOrthonormalBasis (by rwa [hbe'_eq])
      have he'_apply : ∀ j : Fin (n + 1), e' j = e'_fun j := by
        intro j
        simp [e', be']
      have hdet_ee' : |e.toBasis.det b| = |e'.toBasis.det b| := by
        have h1 : e.toBasis.det b = e.toBasis.det e' * e'.toBasis.det b := by
          rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply,
            ← Matrix.det_mul, ← e'.coe_toBasis, Module.Basis.toMatrix_mul_toMatrix]
        rw [h1, abs_mul]
        have hnorm1 : |e.toBasis.det e'| = 1 := by
          simpa only [Real.norm_eq_abs] using
            OrthonormalBasis.det_to_matrix_orthonormalBasis e e'
        rw [hnorm1, one_mul]
      have hdet_decomp : |e'.toBasis.det b| = ‖v0‖ * |eV.toBasis.det a'| := by
        rw [Module.Basis.det_apply, Matrix.det_succ_column_zero]
        set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := e'.toBasis.toMatrix b
        have hM_entry : ∀ i j : Fin (n + 1), M i j = ⟪e' i, b j⟫ := by
          intro i j
          simp only [M, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
            OrthonormalBasis.repr_apply_apply]
        have hM00 : M 0 0 = ‖v0‖ := by
          rw [hM_entry, he'_apply, hb0]
          simp only [e'_fun, Fin.cons_zero, inner_smul_left, conj_trivial,
            real_inner_self_eq_norm_sq]
          field_simp [hv0_pos.ne']
        have hM_col0 : ∀ i : Fin n, M i.succ 0 = 0 := by
          intro i
          rw [hM_entry, he'_apply, hb0]
          simp only [e'_fun, Fin.cons_succ]
          exact (hV_mem_iff _).mp (eV i).2
        have hM_sub : M.submatrix (0 : Fin (n + 1)).succAbove Fin.succ = eV.toBasis.toMatrix a' := by
          ext i j
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hM_entry, he'_apply,
            e'_fun, Fin.cons_succ, Module.Basis.toMatrix_apply,
            OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
          rw [hπ_inner (eV i) (b j.succ), hπ_b_succ j]
        rw [Fin.sum_univ_succ]
        have htail : ∑ i : Fin n,
            (-1 : ℝ) ^ (i.succ : ℕ) * M i.succ 0 * (M.submatrix i.succ.succAbove Fin.succ).det = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [hM_col0 i]
        rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, hM00, hM_sub,
          ← Module.Basis.det_apply, abs_mul, abs_of_pos hv0_pos]
      have hdet_all : |e.toBasis.det a| = ‖v0‖ * |eV.toBasis.det a'| := by
        rw [← hdet_ba, hdet_ee', hdet_decomp]
      obtain ⟨w, hw_ind, hw_span, hw_prod⟩ := hermite_kz_reduction n hV_dim eV a' ha'_ind_R
      have hw_lift : ∀ i : Fin n, ∃ u' ∈ Λ, π u' = w i ∧ ‖u'‖ ≤ 2 * ‖w i‖ := by
        intro i
        have hwi_bar : w i ∈ Λbar := by
          rw [← ha'_span]
          exact hw_span i
        rcases hwi_bar with ⟨⟨u, hu⟩, hπu⟩
        have hπu_eq : π u = w i := hπu
        have hπu_ne : π u ≠ 0 := by
          rw [hπu_eq]
          exact hw_ind.ne_zero i
        obtain ⟨u', hu'_mem, hπu', hnorm⟩ := hlift_bound u hu hπu_ne
        exact ⟨u', hu'_mem, hπu'.trans hπu_eq, by rwa [hπu_eq] at hnorm⟩
      let v_lift : Fin n → E := fun i => (hw_lift i).choose
      have hv_lift_mem : ∀ i, v_lift i ∈ Λ := fun i => (hw_lift i).choose_spec.1
      have hv_lift_π : ∀ i, π (v_lift i) = w i := fun i => (hw_lift i).choose_spec.2.1
      have hv_lift_norm : ∀ i, ‖v_lift i‖ ≤ 2 * ‖w i‖ := fun i => (hw_lift i).choose_spec.2.2
      let v : Fin (n + 1) → E := Fin.cons v0 v_lift
      have hv_ind : LinearIndependent ℝ v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hπg := congrArg π hg
        rw [map_zero, Fin.sum_univ_succ, map_add, map_smul, map_sum] at hπg
        simp only [v, Fin.cons_zero, Fin.cons_succ, hπ_v0, smul_zero, zero_add,
          map_smul, hv_lift_π] at hπg
        have hsucc0 : ∀ i : Fin n, g i.succ = 0 :=
          Fintype.linearIndependent_iff.mp hw_ind (fun i => g i.succ) hπg
        rw [Fin.sum_univ_succ] at hg
        have hrest0 : ∑ i : Fin n, g i.succ • v i.succ = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hsucc0 i, zero_smul]
        rw [hrest0, add_zero] at hg
        have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hv0_ne
        intro i
        exact Fin.cases hg0 hsucc0 i
      have hv_mem : ∀ i, v i ∈ Λ := fun i => Fin.cases hv0_mem hv_lift_mem i
      refine ⟨v, hv_ind, hv_mem, ?_⟩
      calc ∏ i : Fin (n + 1), ‖v i‖
          = ‖v0‖ * ∏ i : Fin n, ‖v_lift i‖ := by simp [v, Fin.prod_univ_succ]
        _ ≤ ‖v0‖ * ∏ i : Fin n, (2 * ‖w i‖) := by
            apply mul_le_mul_of_nonneg_left _ hv0_pos.le
            gcongr with i _
            exact hv_lift_norm i
        _ = (2 : ℝ) ^ n * (‖v0‖ * ∏ i : Fin n, ‖w i‖) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring
        _ ≤ (2 : ℝ) ^ n * (‖v0‖ * ((2 : ℝ) ^ (n * (n - 1) / 2) * |eV.toBasis.det a'|)) := by
            gcongr
        _ = (2 : ℝ) ^ (n + n * (n - 1) / 2) * (‖v0‖ * |eV.toBasis.det a'|) := by
            rw [pow_add]
            ring
        _ = (2 : ℝ) ^ ((n + 1) * n / 2) * |e.toBasis.det a| := by
            rw [nat_tri_succ, hdet_all]

/-! ### Section 4b: Large proper GAP inside a Bohr set in ZMod N -/

private lemma ofLp_sum_smul_real {n : ℕ} (c : Fin n → ℝ) (v : Fin n → EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    (∑ k : Fin n, c k • v k).ofLp j = ∑ k : Fin n, c k * (v k).ofLp j := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

private lemma ofLp_sum_zsmul {n : ℕ} (z : Fin n → ℤ) (v : Fin n → EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    (∑ k : Fin n, z k • v k).ofLp j = ∑ k : Fin n, (z k : ℝ) * (v k).ofLp j := by
  have h1 : (∑ k : Fin n, z k • v k) = ∑ k : Fin n, (z k : ℝ) • v k := by
    refine Finset.sum_congr rfl fun k _ => (Int.cast_smul_eq_zsmul ℝ (z k) (v k)).symm
  rw [h1]
  exact ofLp_sum_smul_real (fun k => (z k : ℝ)) v j

private lemma bohr_contains_large_proper_gap {N : ℕ} [NeZero N] (R : Finset (ZMod N)) :
    let d0 : ℕ := R.card
    let n : ℕ := d0 + 1
    ∃ g : Fin n → ℤ, ∃ L : Fin n → ℕ,
      (∀ k, 1 ≤ L k) ∧
      (∀ c : Fin n → ℕ, (∀ k, c k < L k) →
        ∀ r ∈ R, ∃ m : ℤ,
          |((r.val : ℝ) * ((∑ k : Fin n, (c k : ℤ) * g k : ℤ) : ℝ)) / (N : ℝ) - (m : ℝ)| ≤ 1 / 4) ∧
      (∀ c1 c2 : Fin n → ℕ, (∀ k, c1 k < L k) → (∀ k, c2 k < L k) →
        (((∑ k : Fin n, (c1 k : ℤ) * g k : ℤ) : ZMod N) =
         ((∑ k : Fin n, (c2 k : ℤ) * g k : ℤ) : ZMod N)) → c1 = c2) ∧
      (N : ℝ) / ((2 * (n : ℝ)) ^ n * (2 : ℝ) ^ (n * (n - 1) / 2) * 2 * (4 : ℝ) ^ d0) ≤
        ((∏ k : Fin n, L k : ℕ) : ℝ) := by
  intro d0 n
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let rEnum : Fin d0 → ZMod N := fun i => (R.equivFin.symm i).1
  have hrEnum_mem : ∀ r ∈ R, ∃ i : Fin d0, rEnum i = r := by
    intro r hr
    refine ⟨R.equivFin ⟨r, hr⟩, ?_⟩
    simp [rEnum]
  let E := EuclideanSpace ℝ (Fin n)
  let e : OrthonormalBasis (Fin n) ℝ E := EuclideanSpace.basisFun (Fin n) ℝ
  let a0 : E := WithLp.toLp 2 (Fin.cons (2 / (N : ℝ)) (fun i : Fin d0 => 4 * ((rEnum i).val : ℝ) / (N : ℝ)))
  let aSucc : Fin d0 → E := fun j =>
    WithLp.toLp 2 (Fin.cons (0 : ℝ) (fun i : Fin d0 => if i = j then (-4 : ℝ) else 0))
  let a : Fin n → E := Fin.cons a0 aSucc
  have hMat_det : e.toBasis.det a = (2 / (N : ℝ)) * (-4 : ℝ) ^ d0 := by
    rw [Module.Basis.det_apply, Matrix.det_succ_row_zero]
    set M : Matrix (Fin n) (Fin n) ℝ := e.toBasis.toMatrix a
    have hM_entry : ∀ i j : Fin n, M i j = (a j).ofLp i := by
      intro i j
      simp only [M, e, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
      rfl
    have hM00 : M 0 0 = 2 / (N : ℝ) := by
      rw [hM_entry]
      simp [a, a0]
    have hM0_succ : ∀ j : Fin d0, M 0 j.succ = 0 := by
      intro j
      rw [hM_entry]
      simp [a, aSucc]
    have hM_sub : M.submatrix Fin.succ (0 : Fin n).succAbove =
        Matrix.diagonal (fun _ : Fin d0 => (-4 : ℝ)) := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hM_entry, a, Fin.cons_succ,
        aSucc, Matrix.diagonal_apply]
    rw [Fin.sum_univ_succ]
    have htail : ∑ j : Fin d0,
        (-1 : ℝ) ^ (j.succ : ℕ) * M 0 j.succ * (M.submatrix Fin.succ j.succ.succAbove).det = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hM0_succ j]
    rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, hM00, hM_sub, Matrix.det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hMat_det_abs : |e.toBasis.det a| = 2 * (4 : ℝ) ^ d0 / (N : ℝ) := by
    rw [hMat_det, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hNR,
      abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  have ha_ind : LinearIndependent ℝ a := by
    refine linearIndependent_of_det_ne_zero e.toBasis a ?_
    rw [hMat_det]
    apply mul_ne_zero
    · exact div_ne_zero (by norm_num) hNR.ne'
    · exact pow_ne_zero d0 (by norm_num)
  have hfinrank : Module.finrank ℝ E = n := by simp [E]
  obtain ⟨v, hv_ind, hv_span, hv_prod⟩ := hermite_kz_reduction n hfinrank e a ha_ind
  have hv_coeffs : ∀ k : Fin n, ∃ z : Fin n → ℤ, ∑ j : Fin n, z j • a j = v k :=
    fun k => (mem_span_int_range_iff a (v k)).mp (hv_span k)
  let Z : Fin n → Fin n → ℤ := fun k => (hv_coeffs k).choose
  have hZ : ∀ k : Fin n, ∑ j : Fin n, Z k j • a j = v k := fun k => (hv_coeffs k).choose_spec
  let g : Fin n → ℤ := fun k => Z k 0
  let mCoeff : Fin n → Fin d0 → ℤ := fun k i => Z k i.succ
  have hv_coord0 : ∀ k : Fin n, (v k).ofLp 0 = 2 * (g k : ℝ) / (N : ℝ) := by
    intro k
    rw [← hZ k, ofLp_sum_zsmul, Fin.sum_univ_succ]
    have hrest : ∑ j : Fin d0, (Z k j.succ : ℝ) * (a j.succ).ofLp 0 = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [a, aSucc]
    rw [hrest, add_zero]
    simp [a, a0, g]
    ring
  have hv_coord_succ : ∀ (k : Fin n) (i : Fin d0),
      (v k).ofLp i.succ = 4 * (((rEnum i).val : ℝ) * (g k : ℝ) / (N : ℝ) - (mCoeff k i : ℝ)) := by
    intro k i
    rw [← hZ k, ofLp_sum_zsmul, Fin.sum_univ_succ]
    have hrest : ∑ j : Fin d0, (Z k j.succ : ℝ) * (a j.succ).ofLp i.succ =
        (mCoeff k i : ℝ) * (-4 : ℝ) := by
      have hterm : ∀ j : Fin d0, (Z k j.succ : ℝ) * (a j.succ).ofLp i.succ =
          if i = j then (Z k j.succ : ℝ) * (-4 : ℝ) else 0 := by
        intro j
        by_cases hij : i = j <;> simp [a, aSucc, hij]
      simp_rw [hterm]
      simp [mCoeff]
    rw [hrest]
    simp only [a, Fin.cons_zero, a0, Fin.cons_succ, g]
    ring
  have hv_norm_pos : ∀ k : Fin n, 0 < ‖v k‖ := fun k => norm_pos_iff.mpr (hv_ind.ne_zero k)
  let L : Fin n → ℕ := fun k => Nat.floor (1 / (2 * (n : ℝ) * ‖v k‖)) + 1
  have hL_ge : ∀ k : Fin n, 1 ≤ L k := fun k => Nat.le_add_left 1 _
  have hnorm_sum_le : ∀ c : Fin n → ℕ, (∀ k, c k < L k) →
      ‖∑ k : Fin n, (c k : ℝ) • v k‖ ≤ 1 / 2 := by
    intro c hc
    have hterm : ∀ k : Fin n, ‖(c k : ℝ) • v k‖ ≤ 1 / (2 * (n : ℝ)) := by
      intro k
      rw [norm_smul, Real.norm_natCast]
      have hck_le : c k ≤ Nat.floor (1 / (2 * (n : ℝ) * ‖v k‖)) := by
        have hlt := hc k
        dsimp only [L] at hlt
        omega
      have hck_R : (c k : ℝ) ≤ 1 / (2 * (n : ℝ) * ‖v k‖) :=
        (Nat.cast_le.mpr hck_le).trans (Nat.floor_le (by positivity))
      have hpos := hv_norm_pos k
      calc (c k : ℝ) * ‖v k‖
          ≤ (1 / (2 * (n : ℝ) * ‖v k‖)) * ‖v k‖ := mul_le_mul_of_nonneg_right hck_R hpos.le
        _ = 1 / (2 * (n : ℝ)) := by field_simp [hpos.ne']
    calc ‖∑ k : Fin n, (c k : ℝ) • v k‖
        ≤ ∑ k : Fin n, ‖(c k : ℝ) • v k‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, (1 / (2 * (n : ℝ))) := Finset.sum_le_sum fun k _ => hterm k
      _ = (n : ℝ) * (1 / (2 * (n : ℝ))) := by simp
      _ = 1 / 2 := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d0)
          field_simp [hn0]
  have hcoord_le_norm : ∀ (y : E) (j : Fin n), |(y.ofLp j)| ≤ ‖y‖ := by
    intro y j
    have h1 := PiLp.norm_apply_le y j
    simpa only [Real.norm_eq_abs] using h1
  refine ⟨g, L, hL_ge, ?_, ?_, ?_⟩
  · intro c hc r hr
    obtain ⟨i, rfl⟩ := hrEnum_mem r hr
    let y : E := ∑ k : Fin n, (c k : ℝ) • v k
    let m : ℤ := ∑ k : Fin n, (c k : ℤ) * mCoeff k i
    refine ⟨m, ?_⟩
    have hy_i : y.ofLp i.succ =
        4 * (((rEnum i).val : ℝ) * ((∑ k : Fin n, (c k : ℤ) * g k : ℤ) : ℝ) / (N : ℝ) - (m : ℝ)) := by
      rw [show y.ofLp i.succ = ∑ k : Fin n, (c k : ℝ) * (v k).ofLp i.succ from
        ofLp_sum_smul_real (fun k => (c k : ℝ)) v i.succ]
      simp_rw [hv_coord_succ]
      simp only [m, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum, Finset.sum_div,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hle : |y.ofLp i.succ| ≤ 1 / 2 := (hcoord_le_norm y i.succ).trans (hnorm_sum_le c hc)
    rw [hy_i, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hle
    linarith
  · intro c1 c2 hc1 hc2 hmod
    let y1 : E := ∑ k : Fin n, (c1 k : ℝ) • v k
    let y2 : E := ∑ k : Fin n, (c2 k : ℝ) • v k
    let x1 : ℤ := ∑ k : Fin n, (c1 k : ℤ) * g k
    let x2 : ℤ := ∑ k : Fin n, (c2 k : ℤ) * g k
    have hy1_0 : y1.ofLp 0 = 2 * (x1 : ℝ) / (N : ℝ) := by
      rw [show y1.ofLp 0 = ∑ k : Fin n, (c1 k : ℝ) * (v k).ofLp 0 from
        ofLp_sum_smul_real (fun k => (c1 k : ℝ)) v 0]
      simp_rw [hv_coord0]
      simp only [x1, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hy2_0 : y2.ofLp 0 = 2 * (x2 : ℝ) / (N : ℝ) := by
      rw [show y2.ofLp 0 = ∑ k : Fin n, (c2 k : ℝ) * (v k).ofLp 0 from
        ofLp_sum_smul_real (fun k => (c2 k : ℝ)) v 0]
      simp_rw [hv_coord0]
      simp only [x2, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hx1_bd : |(x1 : ℝ)| ≤ (N : ℝ) / 4 := by
      have hle : |y1.ofLp 0| ≤ 1 / 2 := (hcoord_le_norm y1 0).trans (hnorm_sum_le c1 hc1)
      rw [hy1_0, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hNR] at hle
      have h2 := (div_le_iff₀ hNR).mp hle
      linarith
    have hx2_bd : |(x2 : ℝ)| ≤ (N : ℝ) / 4 := by
      have hle : |y2.ofLp 0| ≤ 1 / 2 := (hcoord_le_norm y2 0).trans (hnorm_sum_le c2 hc2)
      rw [hy2_0, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hNR] at hle
      have h2 := (div_le_iff₀ hNR).mp hle
      linarith
    have hx_eq : x1 = x2 := by
      have hsub0 : ((x1 - x2 : ℤ) : ZMod N) = 0 := by
        rw [Int.cast_sub, sub_eq_zero]
        exact hmod
      have hdvd : (N : ℤ) ∣ (x1 - x2) := (ZMod.intCast_zmod_eq_zero_iff_dvd (x1 - x2) N).mp hsub0
      rcases hdvd with ⟨q, hq⟩
      have hdiff_lt : |((x1 - x2 : ℤ) : ℝ)| < (N : ℝ) := by
        have htri : |(x1 : ℝ) - (x2 : ℝ)| ≤ |(x1 : ℝ)| + |(x2 : ℝ)| := abs_sub _ _
        push_cast
        linarith
      rw [hq, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hNR] at hdiff_lt
      have hq_abs : |(q : ℝ)| < 1 := by nlinarith
      have hq_int : q = 0 := by
        rcases abs_lt.mp hq_abs with ⟨hlo, hhi⟩
        have hloZ : (-1 : ℤ) < q := by exact_mod_cast hlo
        have hhiZ : q < (1 : ℤ) := by exact_mod_cast hhi
        omega
      rw [hq_int, mul_zero] at hq
      exact sub_eq_zero.mp hq
    have hy_eq : y1 = y2 := by
      ext j
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [hy1_0, hy2_0, hx_eq]
      · let m1 : ℤ := ∑ k : Fin n, (c1 k : ℤ) * mCoeff k i
        let m2 : ℤ := ∑ k : Fin n, (c2 k : ℤ) * mCoeff k i
        have hy1_i : y1.ofLp i.succ =
            4 * (((rEnum i).val : ℝ) * (x1 : ℝ) / (N : ℝ) - (m1 : ℝ)) := by
          rw [show y1.ofLp i.succ = ∑ k : Fin n, (c1 k : ℝ) * (v k).ofLp i.succ from
            ofLp_sum_smul_real (fun k => (c1 k : ℝ)) v i.succ]
          simp_rw [hv_coord_succ]
          simp only [x1, m1, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum,
            Finset.sum_div, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        have hy2_i : y2.ofLp i.succ =
            4 * (((rEnum i).val : ℝ) * (x2 : ℝ) / (N : ℝ) - (m2 : ℝ)) := by
          rw [show y2.ofLp i.succ = ∑ k : Fin n, (c2 k : ℝ) * (v k).ofLp i.succ from
            ofLp_sum_smul_real (fun k => (c2 k : ℝ)) v i.succ]
          simp_rw [hv_coord_succ]
          simp only [x2, m2, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum,
            Finset.sum_div, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        have hdiff : y1.ofLp i.succ - y2.ofLp i.succ = 4 * ((m2 - m1 : ℤ) : ℝ) := by
          rw [hy1_i, hy2_i, hx_eq]
          push_cast
          ring
        have hle1 : |y1.ofLp i.succ| ≤ 1 / 2 := (hcoord_le_norm y1 i.succ).trans (hnorm_sum_le c1 hc1)
        have hle2 : |y2.ofLp i.succ| ≤ 1 / 2 := (hcoord_le_norm y2 i.succ).trans (hnorm_sum_le c2 hc2)
        have hdiff_le : |y1.ofLp i.succ - y2.ofLp i.succ| ≤ 1 := by
          have htri := abs_sub (y1.ofLp i.succ) (y2.ofLp i.succ)
          linarith
        rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hdiff_le
        have hm_eq : m2 = m1 := by
          have habs : |((m2 - m1 : ℤ) : ℝ)| < 1 := by linarith
          rcases abs_lt.mp habs with ⟨hlo, hhi⟩
          have hloZ : (-1 : ℤ) < m2 - m1 := by exact_mod_cast hlo
          have hhiZ : m2 - m1 < (1 : ℤ) := by exact_mod_cast hhi
          omega
        rw [hy1_i, hy2_i, hx_eq, hm_eq]
    have hsub0 : ∑ k : Fin n, ((c1 k : ℝ) - (c2 k : ℝ)) • v k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hy_eq
    have h0 := Fintype.linearIndependent_iff.mp hv_ind (fun k => (c1 k : ℝ) - (c2 k : ℝ)) hsub0
    funext k
    have hk : (c1 k : ℝ) = (c2 k : ℝ) := sub_eq_zero.mp (h0 k)
    exact_mod_cast hk
  · have hLk_lb : ∀ k : Fin n, 1 / (2 * (n : ℝ) * ‖v k‖) ≤ (L k : ℝ) := by
      intro k
      have hlt : 1 / (2 * (n : ℝ) * ‖v k‖) < (Nat.floor (1 / (2 * (n : ℝ) * ‖v k‖)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hcast : (L k : ℝ) = (Nat.floor (1 / (2 * (n : ℝ) * ‖v k‖)) : ℝ) + 1 := by
        simp [L]
      linarith
    have hprod_pos : 0 < ∏ k : Fin n, ‖v k‖ := Finset.prod_pos fun k _ => hv_norm_pos k
    have hden_pos : 0 < (2 * (n : ℝ)) ^ n * (2 : ℝ) ^ (n * (n - 1) / 2) * 2 * (4 : ℝ) ^ d0 := by
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d0)
      positivity
    have hprod_lb : 1 / ((2 * (n : ℝ)) ^ n * ∏ k : Fin n, ‖v k‖) ≤ ((∏ k : Fin n, L k : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      calc 1 / ((2 * (n : ℝ)) ^ n * ∏ k : Fin n, ‖v k‖)
          = ∏ k : Fin n, (1 / (2 * (n : ℝ) * ‖v k‖)) := by
              rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_mul_distrib,
                Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ k : Fin n, (L k : ℝ) := by
              gcongr with k _
              exact hLk_lb k
    have hbound_prod : (2 * (n : ℝ)) ^ n * ∏ k : Fin n, ‖v k‖ ≤
        (2 * (n : ℝ)) ^ n * (2 : ℝ) ^ (n * (n - 1) / 2) * 2 * (4 : ℝ) ^ d0 / (N : ℝ) := by
      rw [hMat_det_abs] at hv_prod
      calc (2 * (n : ℝ)) ^ n * ∏ k : Fin n, ‖v k‖
          ≤ (2 * (n : ℝ)) ^ n * ((2 : ℝ) ^ (n * (n - 1) / 2) * (2 * (4 : ℝ) ^ d0 / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hv_prod (by positivity)
        _ = (2 * (n : ℝ)) ^ n * (2 : ℝ) ^ (n * (n - 1) / 2) * 2 * (4 : ℝ) ^ d0 / (N : ℝ) := by
            ring
    have hinv : (N : ℝ) / ((2 * (n : ℝ)) ^ n * (2 : ℝ) ^ (n * (n - 1) / 2) * 2 * (4 : ℝ) ^ d0) ≤
        1 / ((2 * (n : ℝ)) ^ n * ∏ k : Fin n, ‖v k‖) := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      rw [one_mul]
      have hmul := (le_div_iff₀ hNR).mp hbound_prod
      linarith
    exact hinv.trans hprod_lb

/-! ### Section 5: Freiman pullback, Ruzsa covering, and final assembly -/

private lemma pullback_gap_freiman2 {N n : ℕ} {S : Finset (ZMod N)} {ψ : ZMod N → ℤ}
    (hψ : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x + y = z + w → ψ x + ψ y = ψ z + ψ w)
    (g : Fin n → ℤ) (L : Fin n → ℕ) (hL : ∀ k, 1 ≤ L k)
    (hmem : ∀ c : Fin n → ℕ, (∀ k, c k < L k) →
      ((∑ k : Fin n, (c k : ℤ) * g k : ℤ) : ZMod N) ∈ S) :
    let w : Fin n → ℤ := fun k => if 1 < L k then ψ (g k : ZMod N) - ψ 0 else 0
    ∀ c : Fin n → ℕ, (∀ k, c k < L k) →
      ψ ((∑ k : Fin n, (c k : ℤ) * g k : ℤ) : ZMod N) =
        ψ 0 + ∑ k : Fin n, (c k : ℤ) * w k := by
  intro w
  suffices h : ∀ s : ℕ, ∀ c : Fin n → ℕ, (∑ k : Fin n, c k = s) → (∀ k, c k < L k) →
      ψ ((∑ k : Fin n, (c k : ℤ) * g k : ℤ) : ZMod N) =
        ψ 0 + ∑ k : Fin n, (c k : ℤ) * w k by
    intro c hc
    exact h (∑ k : Fin n, c k) c rfl hc
  intro s
  induction s with
  | zero =>
      intro c hs _
      have hc0 : ∀ k : Fin n, c k = 0 := by
        intro k
        have hle := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        omega
      simp [hc0]
  | succ s ih =>
      intro c hs hc
      have hpos_ex : ∃ k0 : Fin n, 0 < c k0 := by
        by_contra hall
        push Not at hall
        have h0 : ∑ k : Fin n, c k = 0 := Finset.sum_eq_zero fun k _ => Nat.le_zero.mp (hall k)
        omega
      obtain ⟨k0, hk0⟩ := hpos_ex
      have h1Lt : 1 < L k0 := by
        have := hc k0
        omega
      let c' : Fin n → ℕ := Function.update c k0 (c k0 - 1)
      have hc' : ∀ k, c' k < L k := by
        intro k
        by_cases hk : k = k0
        · subst hk
          have := hc k
          simp [c']
          omega
        · simp [c', hk, hc k]
      have hs' : ∑ k : Fin n, c' k = s := by
        have h1 : ∑ k : Fin n, c' k + c k0 = ∑ k : Fin n, c k + c' k0 := by
          rw [← Finset.add_sum_erase _ c' (Finset.mem_univ k0),
            ← Finset.add_sum_erase _ c (Finset.mem_univ k0)]
          have heq : ∑ k ∈ Finset.univ.erase k0, c' k = ∑ k ∈ Finset.univ.erase k0, c k :=
            Finset.sum_congr rfl fun k hk => by simp [c', (Finset.mem_erase.mp hk).1]
          rw [heq]
          ring
        have hc'k0 : c' k0 = c k0 - 1 := by simp [c']
        omega
      have h0S : (0 : ZMod N) ∈ S := by
        have h0c : ∀ k : Fin n, (0 : ℕ) < L k := fun k => Nat.lt_of_lt_of_le Nat.zero_lt_one (hL k)
        simpa using hmem (fun _ => 0) h0c
      have hgk0S : (g k0 : ZMod N) ∈ S := by
        let e0 : Fin n → ℕ := Pi.single k0 1
        have he0 : ∀ k, e0 k < L k := by
          intro k
          by_cases hk : k = k0
          · subst hk; simp [e0, h1Lt]
          · simp [e0, hk]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one (hL k)
        have hm := hmem e0 he0
        have hsum_e0 : (∑ k : Fin n, (e0 k : ℤ) * g k : ℤ) = g k0 := by
          simp [e0, Pi.single_apply]
        rwa [hsum_e0] at hm
      set u : ZMod N := ((∑ k : Fin n, (c' k : ℤ) * g k : ℤ) : ZMod N)
      have huS : u ∈ S := hmem c' hc'
      have hsum_step : (∑ k : Fin n, (c k : ℤ) * g k : ℤ) =
          (∑ k : Fin n, (c' k : ℤ) * g k : ℤ) + g k0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
          ← Finset.add_sum_erase _ (fun k => (c' k : ℤ) * g k) (Finset.mem_univ k0)]
        have heq : ∑ k ∈ Finset.univ.erase k0, (c' k : ℤ) * g k =
            ∑ k ∈ Finset.univ.erase k0, (c k : ℤ) * g k :=
          Finset.sum_congr rfl fun k hk => by simp [c', (Finset.mem_erase.mp hk).1]
        rw [heq]
        have hc'k0 : (c' k0 : ℤ) = (c k0 : ℤ) - 1 := by
          simp only [c', Function.update_self]
          omega
        rw [hc'k0]
        ring
      have hsum_cast : ((∑ k : Fin n, (c k : ℤ) * g k : ℤ) : ZMod N) = u + (g k0 : ZMod N) := by
        rw [hsum_step, Int.cast_add]
      have hstepS : u + (g k0 : ZMod N) ∈ S := by
        rw [← hsum_cast]
        exact hmem c hc
      have hfreim := hψ (u + (g k0 : ZMod N)) hstepS 0 h0S u huS (g k0 : ZMod N) hgk0S (by ring)
      have hih := ih c' hs' hc'
      have hwk0 : w k0 = ψ (g k0 : ZMod N) - ψ 0 := by simp [w, h1Lt]
      have hsum_w : ∑ k : Fin n, (c k : ℤ) * w k =
          (∑ k : Fin n, (c' k : ℤ) * w k) + w k0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
          ← Finset.add_sum_erase _ (fun k => (c' k : ℤ) * w k) (Finset.mem_univ k0)]
        have heq : ∑ k ∈ Finset.univ.erase k0, (c' k : ℤ) * w k =
            ∑ k ∈ Finset.univ.erase k0, (c k : ℤ) * w k :=
          Finset.sum_congr rfl fun k hk => by simp [c', (Finset.mem_erase.mp hk).1]
        rw [heq]
        have hc'k0 : (c' k0 : ℤ) = (c k0 : ℤ) - 1 := by
          simp only [c', Function.update_self]
          omega
        rw [hc'k0]
        ring
      rw [hsum_cast, hsum_w]
      linarith

private lemma gap_combine_and_pad {n m d : ℕ} (hnm : n + m ≤ d)
    (A : Finset ℤ) (xP : ℤ) (w : Fin n → ℤ) (L : Fin n → ℕ) (hL : ∀ k, 1 ≤ L k)
    (F : Finset ℤ) (hFcard : F.card = m)
    (hcov : ∀ a ∈ A, ∃ fx ∈ F, ∃ c1 c2 : Fin n → ℕ,
      (∀ k, c1 k < L k) ∧ (∀ k, c2 k < L k) ∧
      a = fx + ((xP + ∑ k : Fin n, (c1 k : ℤ) * w k) - (xP + ∑ k : Fin n, (c2 k : ℤ) * w k))) :
    ∃ x0 : ℤ, ∃ v : Fin d → ℤ, ∃ Ltot : Fin d → ℕ,
      (∀ i : Fin d, 1 ≤ Ltot i) ∧
      (∏ i : Fin d, Ltot i) = (∏ k : Fin n, (2 * L k - 1)) * 2 ^ m ∧
      ∀ a ∈ A, ∃ c : Fin d → ℕ,
        (∀ i : Fin d, c i < Ltot i) ∧
        a = x0 + ∑ i : Fin d, (c i : ℤ) * v i := by
  let fEnum : Fin m → ℤ := fun j => (F.equivFin.symm (finCongr hFcard.symm j)).1
  have hfEnum_mem : ∀ x ∈ F, ∃ j : Fin m, fEnum j = x := by
    intro x hx
    refine ⟨finCongr hFcard (F.equivFin ⟨x, hx⟩), ?_⟩
    simp [fEnum]
  let x0 : ℤ := - ∑ k : Fin n, ((L k - 1 : ℕ) : ℤ) * w k
  let v : Fin d → ℤ := fun i =>
    if h1 : i.val < n then w ⟨i.val, h1⟩
    else if h2 : i.val - n < m then fEnum ⟨i.val - n, h2⟩
    else 0
  let Ltot : Fin d → ℕ := fun i =>
    if h1 : i.val < n then 2 * L ⟨i.val, h1⟩ - 1
    else if _ : i.val - n < m then 2
    else 1
  let S1 : Finset (Fin d) := Finset.univ.filter (fun i => i.val < n)
  let S2 : Finset (Fin d) := Finset.univ.filter (fun i => ¬ i.val < n ∧ i.val - n < m)
  let S3 : Finset (Fin d) := Finset.univ.filter (fun i => ¬ i.val < n ∧ ¬ i.val - n < m)
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S1, S2, Finset.mem_filter] at hi1 hi2
    exact hi2.2.1 hi1.2
  have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro i hi12 hi3
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter] at hi12 hi3
    rcases hi12 with h1 | h2
    · exact hi3.2.1 h1.2
    · exact hi3.2.2 h2.2.2
  have hunion : S1 ∪ S2 ∪ S3 = Finset.univ := by
    ext i
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    by_cases h1 : i.val < n
    · left; left; exact h1
    · by_cases h2 : i.val - n < m
      · left; right; exact ⟨h1, h2⟩
      · right; exact ⟨h1, h2⟩
  have hLtot_ge : ∀ i : Fin d, 1 ≤ Ltot i := by
    intro i
    dsimp only [Ltot]
    split_ifs with h1 _
    · have := hL ⟨i.val, h1⟩; omega
    · omega
    · omega
  have hprod_Ltot : (∏ i : Fin d, Ltot i) = (∏ k : Fin n, (2 * L k - 1)) * 2 ^ m := by
    rw [← hunion, Finset.prod_union hdisj12_3, Finset.prod_union hdisj12]
    have hS3 : ∏ i ∈ S3, Ltot i = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp only [S3, Finset.mem_filter] at hi
      simp [Ltot, hi.2.1, hi.2.2]
    have hS1 : ∏ i ∈ S1, Ltot i = ∏ k : Fin n, (2 * L k - 1) := by
      refine Finset.prod_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 _ i2 _ heq
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq)
      · intro k _
        have hkd : k.val < d := by omega
        refine ⟨⟨k.val, hkd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
      · intro i hi
        have h1 : i.val < n := (Finset.mem_filter.mp hi).2
        simp [Ltot, h1]
    have hS2 : ∏ i ∈ S2, Ltot i = 2 ^ m := by
      have hcardS2 : S2.card = m := by
        rw [← Fintype.card_fin m]
        refine Finset.card_bij
          (fun i hi => (⟨i.val - n, (Finset.mem_filter.mp hi).2.2⟩ : Fin m)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i1 hi1 i2 hi2 heq
          have h1 := (Finset.mem_filter.mp hi1).2.1
          have h2 := (Finset.mem_filter.mp hi2).2.1
          have hv := congrArg (Fin.val : Fin m → ℕ) heq
          dsimp only at hv
          exact Fin.ext (by omega)
        · intro j _
          have hjd : n + j.val < d := by omega
          refine ⟨⟨n + j.val, hjd⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · dsimp only; omega
            · dsimp only; have := j.2; omega
          · ext; dsimp only; omega
      calc ∏ i ∈ S2, Ltot i = ∏ _ ∈ S2, (2 : ℕ) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have h1 := (Finset.mem_filter.mp hi).2
            simp [Ltot, h1.1, h1.2]
        _ = 2 ^ S2.card := Finset.prod_const 2
        _ = 2 ^ m := by rw [hcardS2]
    rw [hS1, hS2, hS3, mul_one]
  refine ⟨x0, v, Ltot, hLtot_ge, hprod_Ltot, ?_⟩
  intro a ha
  rcases hcov a ha with ⟨fx, hfx, c1, c2, hc1, hc2, rfl⟩
  rcases hfEnum_mem fx hfx with ⟨j0, rfl⟩
  let c : Fin d → ℕ := fun i =>
    if h1 : i.val < n then c1 ⟨i.val, h1⟩ + (L ⟨i.val, h1⟩ - 1) - c2 ⟨i.val, h1⟩
    else if h2 : i.val - n < m then if (⟨i.val - n, h2⟩ : Fin m) = j0 then 1 else 0
    else 0
  refine ⟨c, ?_, ?_⟩
  · intro i
    dsimp only [c, Ltot]
    split_ifs with h1 h2 _
    · have h1a := hc1 ⟨i.val, h1⟩
      have h2a := hc2 ⟨i.val, h1⟩
      have hge := hL ⟨i.val, h1⟩
      omega
    · omega
    · omega
    · omega
  · have hS3 : ∑ i ∈ S3, (c i : ℤ) * v i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [S3, Finset.mem_filter] at hi
      simp [c, v, hi.2.1, hi.2.2]
    have hS1 : ∑ i ∈ S1, (c i : ℤ) * v i =
        ∑ k : Fin n, ((c1 k : ℤ) + ((L k - 1 : ℕ) : ℤ) - (c2 k : ℤ)) * w k := by
      refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 _ i2 _ heq
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq)
      · intro k _
        have hkd : k.val < d := by omega
        refine ⟨⟨k.val, hkd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
      · intro i hi
        have h1 : i.val < n := (Finset.mem_filter.mp hi).2
        simp only [c, v, h1, ↓reduceDIte]
        have hle : c2 ⟨i.val, h1⟩ ≤ c1 ⟨i.val, h1⟩ + (L ⟨i.val, h1⟩ - 1) := by
          have := hc2 ⟨i.val, h1⟩
          omega
        congr 1
        omega
    have hS2 : ∑ i ∈ S2, (c i : ℤ) * v i = fEnum j0 := by
      have hbij : ∑ i ∈ S2, (c i : ℤ) * v i =
          ∑ j : Fin m, (if j = j0 then (1 : ℤ) else 0) * fEnum j := by
        refine Finset.sum_bij
          (fun i hi => (⟨i.val - n, (Finset.mem_filter.mp hi).2.2⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i1 hi1 i2 hi2 heq
          have h1 := (Finset.mem_filter.mp hi1).2.1
          have h2 := (Finset.mem_filter.mp hi2).2.1
          have hv := congrArg (Fin.val : Fin m → ℕ) heq
          dsimp only at hv
          exact Fin.ext (by omega)
        · intro j _
          have hjd : n + j.val < d := by omega
          refine ⟨⟨n + j.val, hjd⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · dsimp only; omega
            · dsimp only; have := j.2; omega
          · ext; dsimp only; omega
        · intro i hi
          have h1 := (Finset.mem_filter.mp hi).2.1
          have h2 := (Finset.mem_filter.mp hi).2.2
          simp only [c, v, h1, h2, ↓reduceDIte]
          split_ifs <;> simp
      rw [hbij]
      simp
    rw [← hunion, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12, hS1, hS2, hS3, add_zero]
    have hS1_expand :
        ∑ k : Fin n, ((c1 k : ℤ) + ((L k - 1 : ℕ) : ℤ) - (c2 k : ℤ)) * w k =
        (∑ k : Fin n, (c1 k : ℤ) * w k) + (∑ k : Fin n, ((L k - 1 : ℕ) : ℤ) * w k) -
          (∑ k : Fin n, (c2 k : ℤ) * w k) := by
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hS1_expand]
    dsimp only [x0]
    ring

private lemma freiman_ruzsa_core :
    ∀ K : ℝ, 1 ≤ K →
      ∃ d : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ A : Finset ℤ, A.Nonempty →
          ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →
          ∃ x0 : ℤ, ∃ v : Fin d → ℤ, ∃ L : Fin d → ℕ,
            (∀ i : Fin d, 1 ≤ L i) ∧
            ((Finset.prod Finset.univ L : ℕ) : ℝ) ≤ C * (A.card : ℝ) ∧
            ∀ a ∈ A, ∃ c : Fin d → ℕ,
              (∀ i : Fin d, c i < L i) ∧
              a = x0 + Finset.sum Finset.univ (fun i : Fin d => (c i : ℤ) * v i) := by
  intro K hK
  have hKpos : 0 < K := by linarith
  let Dmax : ℕ := Nat.floor (512 * K ^ 32)
  let Nmax : ℕ := Dmax + 1
  let M0 : ℝ := (2 * (Nmax : ℝ)) ^ Nmax * (2 : ℝ) ^ (Nmax * (Nmax - 1) / 2) * 2 * (4 : ℝ) ^ Dmax
  have hM0_pos : 0 < M0 := by
    have hNmax_pos : (0 : ℝ) < (Nmax : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos Dmax)
    positivity
  let M1 : ℕ := Nat.floor (K ^ 5 * M0)
  let d : ℕ := Nmax + M1
  let C : ℝ := (2 : ℝ) ^ Nmax * K ^ 4 * (2 : ℝ) ^ M1
  have hC_pos : 0 < C := by positivity
  refine ⟨d, C, hC_pos, ?_⟩
  intro A hA hdbl
  let S8 : Finset ℤ := 8 • A - 8 • A
  let N : ℕ := 2 * S8.card
  obtain ⟨hNpos, A', hA'_sub, hA'_card, φ, hφ⟩ := ruzsa_modeling_8 A hA
  have : NeZero N := ⟨hNpos.ne'⟩
  have hA'_ne : A'.Nonempty := by
    have hpos : 0 < A'.card := by
      have h1 := hA.card_pos
      omega
    exact Finset.card_pos.mp hpos
  let B : Finset (ZMod N) := A'.image φ
  obtain ⟨hBcard, ψ, hψ_mem, hψ_inj, hψ_f2⟩ := freiman8_induces_freiman2_diff hφ
  have hB_ne : B.Nonempty := by
    rw [← Finset.card_pos, hBcard]
    exact hA'_ne.card_pos
  obtain ⟨R, hR_card, hR_bohr⟩ := bogolyubov_zmod B hB_ne
  have hS8_le : (S8.card : ℝ) ≤ K ^ 16 * (A.card : ℝ) := by
    simpa [S8] using pluennecke_ruzsa_real hA hdbl 8 8
  have hN_le : (N : ℝ) ≤ 2 * K ^ 16 * (A.card : ℝ) := by
    have : (N : ℝ) = 2 * (S8.card : ℝ) := by simp [N]
    linarith
  have hN_ge_A : (A.card : ℝ) ≤ (N : ℝ) := by
    have hA_le_S8 : A.card ≤ S8.card := by
      rcases hA with ⟨a0, ha0⟩
      refine Finset.card_le_card_of_injOn (fun a => a - a0) ?_ ?_
      · intro a ha
        have h1 : a + ∑ _ : Fin 7, a0 ∈ 8 • A := by
          have : a + ∑ _ : Fin 7, a0 = ∑ i : Fin 8, (Fin.cons a (fun _ : Fin 7 => a0)) i := by
            rw [Fin.sum_univ_succ]
            rfl
          rw [this]
          exact sum_fin_mem_nsmul A _ (fun i => Fin.cases ha (fun _ => ha0) i)
        have h2 : ∑ _ : Fin 8, a0 ∈ 8 • A :=
          sum_fin_mem_nsmul A (fun _ => a0) (fun _ => ha0)
        have hsub : (a + ∑ _ : Fin 7, a0) - ∑ _ : Fin 8, a0 = a - a0 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        exact Finset.mem_coe.mpr (Finset.mem_sub.mpr ⟨_, h1, _, h2, hsub⟩)
      · intro a1 _ a2 _ h
        dsimp only at h
        omega
    have : A.card ≤ N := by dsimp [N]; omega
    exact Nat.cast_le.mpr this
  have hB_ge : (A.card : ℝ) ≤ 8 * (B.card : ℝ) := by
    have : A.card ≤ 8 * B.card := by rw [hBcard]; exact hA'_card
    exact_mod_cast this
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  have hdiv_NB : (N : ℝ) / (B.card : ℝ) ≤ 16 * K ^ 16 := by
    rw [div_le_iff₀ hBpos]
    have hK16 : 0 ≤ K ^ 16 := by positivity
    nlinarith
  have hd0_le : R.card ≤ Dmax := by
    have hR_R : (R.card : ℝ) ≤ 512 * K ^ 32 := by
      have hsq : ((N : ℝ) / (B.card : ℝ)) ^ 2 ≤ (16 * K ^ 16) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiv_NB 2
      have h512 : 2 * (16 * K ^ 16) ^ 2 = 512 * K ^ 32 := by ring
      linarith
    exact Nat.le_floor hR_R
  let d0 : ℕ := R.card
  let n : ℕ := d0 + 1
  obtain ⟨g, L, hL_ge, hgap_bohr, hgap_inj, hgap_vol⟩ := bohr_contains_large_proper_gap R
  have hn_le : n ≤ Nmax := Nat.add_le_add_right hd0_le 1
  have hM0_mono :
      (2 * (n : ℝ)) ^ n * (2 : ℝ) ^ (n * (n - 1) / 2) * 2 * (4 : ℝ) ^ d0 ≤ M0 := by
    have h1 : (2 * (n : ℝ)) ^ n ≤ (2 * (Nmax : ℝ)) ^ Nmax := by
      have hbase : 1 ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos d0
        linarith
      have hbase_le : 2 * (n : ℝ) ≤ 2 * (Nmax : ℝ) := by
        have : (n : ℝ) ≤ (Nmax : ℝ) := Nat.cast_le.mpr hn_le
        linarith
      calc (2 * (n : ℝ)) ^ n ≤ (2 * (Nmax : ℝ)) ^ n :=
            pow_le_pow_left₀ (by positivity) hbase_le n
        _ ≤ (2 * (Nmax : ℝ)) ^ Nmax :=
            pow_le_pow_right₀ (hbase.trans hbase_le) hn_le
    have h2 : (2 : ℝ) ^ (n * (n - 1) / 2) ≤ (2 : ℝ) ^ (Nmax * (Nmax - 1) / 2) := by
      apply pow_le_pow_right₀ (by norm_num)
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul hn_le (Nat.sub_le_sub_right hn_le 1)
    have h3 : (4 : ℝ) ^ d0 ≤ (4 : ℝ) ^ Dmax := pow_le_pow_right₀ (by norm_num) hd0_le
    dsimp only [M0]
    gcongr
  have hprodL_ge : (A.card : ℝ) / M0 ≤ ((∏ k : Fin n, L k : ℕ) : ℝ) := by
    have hden_pos : 0 < (2 * (n : ℝ)) ^ n * (2 : ℝ) ^ (n * (n - 1) / 2) * 2 * (4 : ℝ) ^ d0 := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d0)
      positivity
    have h1 : (A.card : ℝ) / M0 ≤ (N : ℝ) / M0 := div_le_div_of_nonneg_right hN_ge_A hM0_pos.le
    have h2 : (N : ℝ) / M0 ≤
        (N : ℝ) / ((2 * (n : ℝ)) ^ n * (2 : ℝ) ^ (n * (n - 1) / 2) * 2 * (4 : ℝ) ^ d0) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) hden_pos hM0_mono
    exact h1.trans (h2.trans hgap_vol)
  have hgap_mem_2B : ∀ c : Fin n → ℕ, (∀ k, c k < L k) →
      ((∑ k : Fin n, (c k : ℤ) * g k : ℤ) : ZMod N) ∈ 2 • B - 2 • B := by
    intro c hc
    exact hR_bohr (∑ k : Fin n, (c k : ℤ) * g k) (hgap_bohr c hc)
  let boxL : Finset (Fin n → ℕ) := Fintype.piFinset (fun k => Finset.range (L k))
  let mapB : (Fin n → ℕ) → ZMod N := fun c => ((∑ k : Fin n, (c k : ℤ) * g k : ℤ) : ZMod N)
  let P_B : Finset (ZMod N) := boxL.image mapB
  have hP_B_sub : P_B ⊆ 2 • B - 2 • B := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    rw [Fintype.mem_piFinset] at hc
    exact hgap_mem_2B c (fun k => Finset.mem_range.mp (hc k))
  have hP_B_card : P_B.card = ∏ k : Fin n, L k := by
    rw [Finset.card_image_of_injOn]
    · simp [boxL, Fintype.card_piFinset]
    · intro c1 hc1 c2 hc2 heq
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hc1 hc2
      exact hgap_inj c1 c2 (fun k => Finset.mem_range.mp (hc1 k))
        (fun k => Finset.mem_range.mp (hc2 k)) heq
  let P_A : Finset ℤ := P_B.image ψ
  have hP_A_card : P_A.card = ∏ k : Fin n, L k := by
    rw [Finset.card_image_of_injOn (hψ_inj.mono (Finset.coe_subset.mpr hP_B_sub)), hP_B_card]
  have hP_A_sub : P_A ⊆ 2 • A - 2 • A := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    have hy' : ψ y ∈ 2 • A' - 2 • A' := hψ_mem y (hP_B_sub hy)
    have hsub2 : 2 • A' - 2 • A' ⊆ 2 • A - 2 • A := by
      simp only [two_nsmul]
      exact Finset.sub_subset_sub (Finset.add_subset_add hA'_sub hA'_sub)
        (Finset.add_subset_add hA'_sub hA'_sub)
    exact hsub2 hy'
  have hP_A_ne : P_A.Nonempty := by
    rw [← Finset.card_pos, hP_A_card]
    exact Finset.prod_pos fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hL_ge k)
  let w : Fin n → ℤ := fun k => if 1 < L k then ψ (g k : ZMod N) - ψ 0 else 0
  have hpull : ∀ c : Fin n → ℕ, (∀ k, c k < L k) →
      ψ (mapB c) = ψ 0 + ∑ k : Fin n, (c k : ℤ) * w k :=
    pullback_gap_freiman2 hψ_f2 g L hL_ge hgap_mem_2B
  have hP_A_form : ∀ z ∈ P_A, ∃ c : Fin n → ℕ,
      (∀ k, c k < L k) ∧ z = ψ 0 + ∑ k : Fin n, (c k : ℤ) * w k := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    rw [Fintype.mem_piFinset] at hc
    have hc' : ∀ k, c k < L k := fun k => Finset.mem_range.mp (hc k)
    exact ⟨c, hc', hpull c hc'⟩
  have hAP_le : ((A + P_A).card : ℝ) ≤ (K ^ 5 * M0) * (P_A.card : ℝ) := by
    have hsub : A + P_A ⊆ 3 • A - 2 • A :=
      (Finset.add_subset_add_left hP_A_sub).trans (add_two_sub_two_subset A)
    have h1 : ((A + P_A).card : ℝ) ≤ ((3 • A - 2 • A).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have h2 : ((3 • A - 2 • A).card : ℝ) ≤ K ^ 5 * (A.card : ℝ) :=
      pluennecke_ruzsa_real hA hdbl 3 2
    have h3 : (A.card : ℝ) ≤ M0 * (P_A.card : ℝ) := by
      rw [hP_A_card, mul_comm]
      exact (div_le_iff₀ hM0_pos).mp hprodL_ge
    calc ((A + P_A).card : ℝ) ≤ K ^ 5 * (A.card : ℝ) := h1.trans h2
      _ ≤ K ^ 5 * (M0 * (P_A.card : ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (K ^ 5 * M0) * (P_A.card : ℝ) := by ring
  obtain ⟨F, _hFA, hF_card_R, hA_cov⟩ := Finset.ruzsa_covering_add hP_A_ne hAP_le
  have hm_le : F.card ≤ M1 := Nat.le_floor hF_card_R
  have hnm_le_d : n + F.card ≤ d := Nat.add_le_add hn_le hm_le
  have hcov_expanded : ∀ a ∈ A, ∃ fx ∈ F, ∃ c1 c2 : Fin n → ℕ,
      (∀ k, c1 k < L k) ∧ (∀ k, c2 k < L k) ∧
      a = fx + ((ψ 0 + ∑ k : Fin n, (c1 k : ℤ) * w k) - (ψ 0 + ∑ k : Fin n, (c2 k : ℤ) * w k)) := by
    intro a ha
    rcases Finset.mem_add.mp (hA_cov ha) with ⟨fx, hfx, diff, hdiff, rfl⟩
    rcases Finset.mem_sub.mp hdiff with ⟨z1, hz1, z2, hz2, rfl⟩
    rcases hP_A_form z1 hz1 with ⟨c1, hc1, rfl⟩
    rcases hP_A_form z2 hz2 with ⟨c2, hc2, rfl⟩
    exact ⟨fx, hfx, c1, c2, hc1, hc2, rfl⟩
  obtain ⟨x0, v, Ltot, hLtot_ge, hprod_Ltot, hrep⟩ :=
    gap_combine_and_pad hnm_le_d A (ψ 0) w L hL_ge F rfl hcov_expanded
  have hvol_le : ((Finset.prod Finset.univ Ltot : ℕ) : ℝ) ≤ C * (A.card : ℝ) := by
    have h1 : ∏ k : Fin n, (2 * L k - 1) ≤ 2 ^ n * ∏ k : Fin n, L k := by
      calc ∏ k : Fin n, (2 * L k - 1)
          ≤ ∏ k : Fin n, (2 * L k) := by
            gcongr with k _
            exact Nat.sub_le _ _
        _ = 2 ^ n * ∏ k : Fin n, L k := by rw [Finset.prod_mul_distrib, Finset.prod_const]; simp
    have hPA_le_2A : (P_A.card : ℝ) ≤ K ^ 4 * (A.card : ℝ) := by
      have h1' : (P_A.card : ℝ) ≤ ((2 • A - 2 • A).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hP_A_sub)
      exact h1'.trans (pluennecke_ruzsa_real hA hdbl 2 2)
    rw [hprod_Ltot, Nat.cast_mul, Nat.cast_pow]
    have h1R : ((∏ k : Fin n, (2 * L k - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * (P_A.card : ℝ) := by
      rw [hP_A_card]
      exact_mod_cast h1
    have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ Nmax := pow_le_pow_right₀ (by norm_num) hn_le
    have h2m : (2 : ℝ) ^ F.card ≤ (2 : ℝ) ^ M1 := pow_le_pow_right₀ (by norm_num) hm_le
    calc ((∏ k : Fin n, (2 * L k - 1) : ℕ) : ℝ) * (2 : ℝ) ^ F.card
        ≤ ((2 : ℝ) ^ n * (P_A.card : ℝ)) * (2 : ℝ) ^ F.card := by gcongr
      _ ≤ ((2 : ℝ) ^ Nmax * (K ^ 4 * (A.card : ℝ))) * (2 : ℝ) ^ M1 := by gcongr
      _ = C * (A.card : ℝ) := by dsimp only [C]; ring
  exact ⟨x0, v, Ltot, hLtot_ge, hvol_le, hrep⟩

end FreimanRuzsa1994

theorem Conjectures.Goldbach.Freiman1966Ruzsa1994SmallDoublingGapStructure : (letI := Classical.propDecidable;
∀ K : ℝ, 1 ≤ K →
  ∃ d : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ A : Finset ℤ, A.Nonempty →
      (((A.product A).image (fun x : ℤ × ℤ => x.1 + x.2)).card : ℝ) ≤ K * (A.card : ℝ) →
      ∃ x0 : ℤ, ∃ v : Fin d → ℤ, ∃ L : Fin d → ℕ,
        (∀ i : Fin d, 1 ≤ L i) ∧
        ((Finset.prod Finset.univ L : ℕ) : ℝ) ≤ C * (A.card : ℝ) ∧
        ∀ a ∈ A, ∃ c : Fin d → ℕ,
          (∀ i : Fin d, c i < L i) ∧
          a = x0 + Finset.sum Finset.univ (fun i : Fin d => (c i : ℤ) * v i)) := by
  intro K hK
  obtain ⟨d, C, hC, hcore⟩ := FreimanRuzsa1994.freiman_ruzsa_core K hK
  refine ⟨d, C, hC, fun A hA hdbl => hcore A hA ?_⟩
  have hcard : (A + A).card =
      (@Finset.image (ℤ × ℤ) ℤ (Classical.decEq ℤ) (fun x : ℤ × ℤ => x.1 + x.2) (A.product A)).card := by
    rw [← FreimanRuzsa1994.add_eq_image_product]
    congr 1
    ext x
    simp only [Finset.mem_image]
  rw [hcard]
  exact hdbl
