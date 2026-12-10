import Mathlib

open Finset
open scoped BigOperators Pointwise

namespace GoldbachBSG

-- The energy bound gives a dense graph with few distinct edge sums.
private lemma popular_sums (A : Finset ℤ) (hA : A.Nonempty) (K : ℝ) (hK : 1 ≤ K)
    (hE : (A.card : ℝ) ^ 3 / K ≤ (((A.product A).product (A.product A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card) :
    ∃ S : Finset ℤ, (S.card : ℝ) ≤ (2 * K) * A.card ∧
      (A.card : ℝ) ^ 2 / (2 * K) ≤ ∑ b ∈ A, ((A.filter (fun a => a + b ∈ S)).card : ℝ) := by
  classical
  let n : ℝ := A.card
  let t : ℝ := n / (2 * K)
  let f : ℤ × ℤ → ℤ := fun q => q.1 + q.2
  let r : ℤ → ℝ := fun s => ((A.product A).filter (fun q => f q = s)).card
  let S := (A + A).filter (fun s => t ≤ r s)
  have hn : 0 < n := by
    unfold n
    exact_mod_cast hA.card_pos
  have hKpos : 0 < K := by linarith
  have hr : ∀ s, r s ≤ n := by
    intro s
    unfold r n
    exact_mod_cast (card_le_card_of_injOn Prod.fst
      (s := (A.product A).filter (fun q => f q = s)) (t := A)
      (fun _ h => (mem_product.mp (mem_filter.mp h).1).1) (by
        rintro ⟨a, b⟩ h ⟨a', b'⟩ h' he
        have h₁ := (mem_filter.mp h).2
        have h₂ := (mem_filter.mp h').2
        dsimp [f] at h₁ h₂ he
        exact Prod.ext he (by omega)))
  have htotal : ∑ s ∈ A + A, r s = n ^ 2 := by
    have h := card_eq_sum_card_fiberwise
      (s := A.product A) (t := A + A) (f := f) (fun q h => by
        obtain ⟨h₁, h₂⟩ := mem_product.mp h
        exact add_mem_add h₁ h₂)
    unfold r n
    exact_mod_cast (by simpa [sq, card_product] using h.symm)
  have hm : ∑ s ∈ S, r s ≤ n ^ 2 := by
    rw [← htotal]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hsmall : (S.card : ℝ) * t ≤ n ^ 2 := by
    calc
      _ = ∑ s ∈ S, t := by simp
      _ ≤ ∑ s ∈ S, r s := sum_le_sum (fun _ h => (mem_filter.mp h).2)
      _ ≤ _ := hm
  have hsize : (S.card : ℝ) ≤ (2 * K) * n := by
    apply (mul_le_mul_iff_right₀ hn).mp
    dsimp [t] at hsmall
    have h := (div_le_iff₀ (show 0 < 2 * K by positivity)).mp
      (show (S.card : ℝ) * n / (2 * K) ≤ n ^ 2 by simpa only [mul_div_assoc] using hsmall)
    nlinarith only [h]
  have henergy : n ^ 3 / K ≤ ∑ s ∈ A + A, r s ^ 2 := by
    have h : (((A.product A).product (A.product A)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
        ∑ s ∈ A + A, ((A.product A).filter (fun q => f q = s)).card ^ 2 :=
      (addEnergy_eq_card_filter A A).symm.trans (addEnergy_eq_sum_sq' A A)
    exact hE.trans (by
      unfold r
      exact_mod_cast h.le)
  have hbound : (∑ s ∈ A + A, r s ^ 2) ≤ t * n ^ 2 + n * ∑ s ∈ S, r s := by
    calc
      _ ≤ ∑ s ∈ A + A, (t * r s + if t ≤ r s then n * r s else 0) := by
        apply sum_le_sum
        intro s _
        have hp : 0 ≤ r s := by unfold r; positivity
        split_ifs with hs
        · have h := mul_le_mul_of_nonneg_right (hr s) hp
          have ht : 0 ≤ t * r s := by unfold t; positivity
          nlinarith only [h, ht]
        · simpa [sq] using mul_le_mul_of_nonneg_right (le_of_not_ge hs) hp
      _ = _ := by rw [sum_add_distrib, ← mul_sum, htotal, ← sum_filter, ← mul_sum]
  have hmass : n ^ 2 / (2 * K) ≤ ∑ s ∈ S, r s := by
    apply (mul_le_mul_iff_right₀ hn).mp
    have h1 : t * n ^ 2 = n ^ 3 / (2 * K) := by unfold t; ring
    have h2 : n ^ 3 / K = 2 * (n ^ 3 / (2 * K)) := by field_simp
    have h3 : n * (n ^ 2 / (2 * K)) = n ^ 3 / (2 * K) := by ring
    rw [h3]
    linarith [henergy, hbound, h1, h2]
  refine ⟨S, hsize, hmass.trans_eq ?_⟩
  unfold r
  norm_cast
  rw [sum_card_fiberwise_eq_card_filter]
  simp_rw [card_eq_sum_ones]
  exact sum_finset_product_right _ A (fun b => A.filter (fun a => a + b ∈ S))
    (f := fun _ => (1 : ℕ)) (fun p => by simp [f, and_left_comm, and_assoc])

-- Count ordered pairs with a prescribed difference over disjoint fibers.
private lemma difference_fiber_bound (S T : Finset ℤ) (t : ℝ)
    (h : ∀ d ∈ T, t ≤ ((S.filter (fun s => s - d ∈ S)).card : ℝ)) :
    t * (T.card : ℝ) ≤ (S.card : ℝ)^2 := by
  let P := S.product S
  let f : ℤ × ℤ → ℤ := fun p => p.1 - p.2
  have hf (d : ℤ) : (S.filter (fun s => s - d ∈ S)).card ≤
      (P.filter (fun p => f p = d)).card := by
    apply card_le_card_of_injOn (fun s => (s, s - d))
    · intro s hs
      obtain ⟨hs, hsd⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hs, hsd⟩, by dsimp [f]; omega⟩
    · intro s _ u _ he
      exact congrArg Prod.fst he
  calc
    t * (T.card : ℝ) = ∑ d ∈ T, t := by simp [mul_comm]
    _ ≤ ∑ d ∈ T, ((P.filter (fun p => f p = d)).card : ℝ) :=
      sum_le_sum fun d hd => (h d hd).trans (by exact_mod_cast hf d)
    _ = ((P.filter (fun p => f p ∈ T)).card : ℝ) := by
      exact_mod_cast sum_card_fiberwise_eq_card_filter P T f
    _ ≤ (S.card : ℝ)^2 := by
      rw [pow_two, ← Nat.cast_mul, ← card_product]
      exact_mod_cast card_filter_le P (fun p => f p ∈ T)

private noncomputable def popularDiff (S : Finset ℤ) (t : ℝ) : Finset ℤ := by
  classical
  exact (S - S).filter (fun d => t ≤ ((S.filter (fun s => s - d ∈ S)).card : ℝ))

private lemma popularDiff_card (S : Finset ℤ) (t : ℝ) :
    t * ((popularDiff S t).card : ℝ) ≤ (S.card : ℝ)^2 := by
  classical
  exact difference_fiber_bound S _ t fun d hd => (mem_filter.mp hd).2

private lemma common_neighbors_le (A S : Finset ℤ) (t : ℝ) (ht : 0 ≤ t) (x y : ℤ)
    (h : x-y ∉ popularDiff S t) :
    ((A.filter (fun b => x+b ∈ S ∧ y+b ∈ S)).card : ℝ) ≤ t := by
  classical
  let U := A.filter (fun b => x+b ∈ S ∧ y+b ∈ S)
  change (U.card : ℝ) ≤ t
  by_contra! hU
  have hnon : U.Nonempty := card_pos.mp (by exact_mod_cast ht.trans_lt hU)
  obtain ⟨b, hb⟩ := hnon
  obtain ⟨hxb, hyb⟩ := (mem_filter.mp hb).2
  have hc : U.card ≤ (S.filter (fun s => s - (x-y) ∈ S)).card := by
    apply card_le_card_of_injOn (fun b => x+b)
    · intro a ha
      obtain ⟨hxa, hya⟩ := (mem_filter.mp ha).2
      refine mem_filter.mpr ⟨hxa, ?_⟩
      change x + a - (x - y) ∈ S
      rwa [show x + a - (x - y) = y + a by omega]
    · intro a _ a' _ he
      change x + a = x + a' at he
      omega
  apply h
  exact mem_filter.mpr
    ⟨mem_sub.mpr ⟨x+b, hxb, y+b, hyb, by omega⟩, hU.le.trans (by exact_mod_cast hc)⟩

private lemma difference_card (B D : Finset ℤ)
    (h : ∀ x ∈ B, ∀ y ∈ B, ∃ U : Finset ℤ, (B.card : ℝ)/2 ≤ (U.card : ℝ) ∧
      ∀ z ∈ U, x-z ∈ D ∧ y-z ∈ D) :
    ((B-B).card : ℝ) * ((B.card : ℝ)/2) ≤ (D.card : ℝ)^2 := by
  rw [mul_comm]
  apply difference_fiber_bound
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
  obtain ⟨U, hU, hmem⟩ := h x hx y hy
  refine hU.trans ?_
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z => x-z)
  · intro z hz
    obtain ⟨hxz, hyz⟩ := hmem z hz
    refine mem_filter.mpr ⟨hxz, ?_⟩
    change x - z - (x - y) ∈ D
    rwa [show x - z - (x - y) = y - z by omega]
  · intro z _ z' _ he
    change x - z = x - z' at he
    omega

-- Penalize pairs whose difference lies outside D, then prune the chosen neighborhood.
private lemma dense_neighborhood (A : Finset ℤ) (hA : A.Nonempty) (S : Finset ℤ)
    (h : ℝ) (hh : 0 < h)
    (hd : 2 * h * (A.card : ℝ) ≤ ∑ b ∈ A, ((A.filter (fun a => a + b ∈ S)).card : ℝ))
    (D : Finset ℤ)
    (hbad : ∀ x ∈ A, ∀ y ∈ A, x - y ∉ D →
      ((A.filter (fun b => x + b ∈ S ∧ y + b ∈ S)).card : ℝ) ≤ h ^ 2 / (8 * (A.card : ℝ))) :
    ∃ B : Finset ℤ, B ⊆ A ∧ h / 2 ≤ (B.card : ℝ) ∧
      ∀ x ∈ B, ∀ y ∈ B, ∃ U : Finset ℤ, (B.card : ℝ) / 2 ≤ (U.card : ℝ) ∧
        ∀ z ∈ U, x - z ∈ D ∧ y - z ∈ D := by
  classical
  let N (b : ℤ) := A.filter fun a => a + b ∈ S
  let bad (V : Finset ℤ) (x : ℤ) := V.filter fun y => x - y ∉ D
  let q (b : ℤ) : ℝ := ∑ x ∈ N b, ((bad (N b) x).card : ℝ)
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  -- Count bad pairs by the number of neighborhoods containing them.
  have hq (b : ℤ) : q b = ∑ x ∈ A, ∑ y ∈ A,
      if x - y ∉ D then if x + b ∈ S ∧ y + b ∈ S then (1 : ℝ) else 0 else 0 := by
    dsimp [q, bad, N]
    simp_rw [natCast_card_filter, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x + b ∈ S
    · simp only [hx, ite_true, true_and]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : y + b ∈ S <;> by_cases hxy : x - y ∈ D <;> simp [hy, hxy]
    · simp only [hx, ite_false, false_and]
      simp
  have hqtotal : ∑ b ∈ A, q b ≤ h ^ 2 * (A.card : ℝ) / 8 := by
    simp only [hq]
    rw [sum_comm]
    calc
      _ = ∑ x ∈ A, ∑ y ∈ A, ∑ b ∈ A,
          if x - y ∉ D then if x + b ∈ S ∧ y + b ∈ S then (1 : ℝ) else 0 else 0 :=
        sum_congr rfl fun x _ => sum_comm
      _ ≤ ∑ _x ∈ A, ∑ _y ∈ A, h ^ 2 / (8 * (A.card : ℝ)) := by
        refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
        by_cases hxy : x - y ∈ D
        · simp only [hxy, not_true_eq_false, ite_false, sum_const_zero]
          positivity
        · simpa [hxy] using hbad x hx y hy hxy
      _ = _ := by
        simp only [sum_const, nsmul_eq_mul]
        field_simp
  -- Average a weighted difference of the neighborhood size and bad-pair count.
  have htotal : (A.card : ℝ) * h ^ 2 ≤ ∑ b ∈ A, (h * (N b).card - 8 * q b) := by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    change 2 * h * (A.card : ℝ) ≤ ∑ b ∈ A, ((N b).card : ℝ) at hd
    nlinarith [mul_le_mul_of_nonneg_left hd hh.le]
  obtain ⟨b, _, hb⟩ : ∃ b ∈ A, h ^ 2 ≤ h * (N b).card - 8 * q b := by
    by_contra! hc
    have hlt := sum_lt_sum_of_nonempty hA hc
    simp only [sum_const, nsmul_eq_mul] at hlt
    linarith
  let V := N b
  have hqnonneg : 0 ≤ q b :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hV : h ≤ (V.card : ℝ) := by
    have hm : h * h ≤ h * (V.card : ℝ) := by nlinarith
    exact le_of_mul_le_mul_left hm hh
  have hqV : 8 * q b ≤ (V.card : ℝ) ^ 2 := calc
    _ ≤ h * (V.card : ℝ) := by nlinarith [sq_nonneg h]
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hV (Nat.cast_nonneg _)
  -- Remove vertices with too many bad partners in the chosen neighborhood.
  let good (x : ℤ) := ((bad V x).card : ℝ) ≤ (V.card : ℝ) / 4
  let B := V.filter good
  let C := V.filter fun x => ¬good x
  have hmarkov : (C.card : ℝ) * ((V.card : ℝ) / 4) ≤ q b := calc
    _ = ∑ _x ∈ C, ((V.card : ℝ) / 4) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ C, ((bad V x).card : ℝ) := by
      refine sum_le_sum fun x hx => ?_
      exact (lt_of_not_ge (mem_filter.mp hx).2).le
    _ ≤ q b := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have hC : (C.card : ℝ) ≤ (V.card : ℝ) / 2 := by
    have hv : 0 < (V.card : ℝ) := hh.trans_le hV
    have hm : (C.card : ℝ) * (V.card : ℝ) ≤ ((V.card : ℝ) / 2) * (V.card : ℝ) := by
      linarith only [hmarkov, hqV]
    exact le_of_mul_le_mul_right hm hv
  have hparts : (B.card : ℝ) + C.card = V.card := by
    exact_mod_cast card_filter_add_card_filter_not good
  have hBV : B ⊆ V := filter_subset _ _
  refine ⟨B, hBV.trans (filter_subset _ _), by linarith, ?_⟩
  intro x hx y hy
  let W := bad V x ∪ bad V y
  have hWV : W ⊆ V := union_subset (filter_subset _ _) (filter_subset _ _)
  have hW : (W.card : ℝ) ≤ (bad V x).card + (bad V y).card := by
    exact_mod_cast card_union_le (bad V x) (bad V y)
  have hpart : ((V \ W).card : ℝ) + W.card = V.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hWV
  have hBcard : (B.card : ℝ) ≤ V.card := by exact_mod_cast card_le_card hBV
  have hxgood : ((bad V x).card : ℝ) ≤ (V.card : ℝ) / 4 := (mem_filter.mp hx).2
  have hygood : ((bad V y).card : ℝ) ≤ (V.card : ℝ) / 4 := (mem_filter.mp hy).2
  refine ⟨V \ W, by linarith, ?_⟩
  intro z hz
  obtain ⟨hzV, hzW⟩ := mem_sdiff.mp hz
  simpa [W, bad, hzV, not_or] using hzW

private lemma doubling_from_counts (B : Finset ℤ) (n T d : ℝ) (hn : 0 < n)
    (hT : 0 < T) (hd : 0 ≤ d)
    (hB : n / (4 * T) ≤ (B.card : ℝ))
    (hdiff : ((B - B).card : ℝ) * ((B.card : ℝ) / 2) ≤ d ^ 2)
    (hcount : n / (32 * T ^ 2) * d ≤ (T * n) ^ 2) :
    (((B.product B).image (fun p : ℤ × ℤ => p.1 + p.2)).card : ℝ) ≤
      (2 : ℝ) ^ 30 * T ^ 20 * B.card := by
  have hb : 0 < (B.card : ℝ) := (by positivity : 0 < n / (4 * T)).trans_le hB
  have hnB : n ≤ 4 * T * B.card := by
    simpa [mul_comm] using (div_le_iff₀ (by positivity : 0 < 4 * T)).1 hB
  have hdn : d ≤ 32 * T ^ 4 * n := by
    apply le_of_mul_le_mul_left _ hn
    calc
      n * d ≤ (T * n) ^ 2 * (32 * T ^ 2) :=
        (div_le_iff₀ (by positivity)).1 (by simpa only [div_mul_eq_mul_div] using hcount)
      _ = _ := by ring
  have hdB : d ≤ 128 * T ^ 5 * B.card := calc
    d ≤ 32 * T ^ 4 * n := hdn
    _ ≤ 32 * T ^ 4 * (4 * T * B.card) := by gcongr
    _ = _ := by ring
  have hcard : ((B - B).card : ℝ) ≤ 32768 * T ^ 10 * B.card := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (B.card : ℝ) / 2)
    calc
      _ ≤ d ^ 2 := hdiff
      _ ≤ (128 * T ^ 5 * B.card) ^ 2 := by gcongr
      _ = _ := by ring
  change ((B + B).card : ℝ) ≤ _
  apply le_of_mul_le_mul_right _ hb
  calc
    _ ≤ ((B - B).card : ℝ) ^ 2 := by
      rw [pow_two]
      exact_mod_cast ruzsa_triangle_inequality_add_sub_sub B B B
    _ ≤ (32768 * T ^ 10 * B.card) ^ 2 := by gcongr
    _ = _ := by ring

end GoldbachBSG

open GoldbachBSG in
theorem Conjectures.Goldbach.BalogSzemeredi1994Gowers1998AdditiveEnergyStructure : (letI := Classical.propDecidable;
∃ c1 C1 C2 C3 : ℝ, 0 < c1 ∧ 0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧
  ∀ A : Finset ℤ, A.Nonempty →
    ∀ K : ℝ, 1 ≤ K →
      ((A.card : ℝ) ^ 3) / K ≤
        (((A.product A).product (A.product A)).filter (fun q =>
          q.1.1 + q.1.2 = q.2.1 + q.2.2)).card →
      ∃ A' : Finset ℤ, A' ⊆ A ∧
        c1 * (K ^ (-C1)) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
        (((A'.product A').image (fun x : ℤ × ℤ => x.1 + x.2)).card : ℝ) ≤
          C2 * (K ^ C3) * (A'.card : ℝ)) := by
  classical
  refine ⟨1 / 8, 1, (2 : ℝ) ^ 50, 20, by positivity, by positivity, by positivity,
    by positivity, ?_⟩
  intro A hA K hK hE
  rw [Finset.filter_congr_decidable] at hE
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨S, hS, hG⟩ := popular_sums A hA K hK hE
  let n : ℝ := A.card
  let T : ℝ := 2 * K
  let h : ℝ := n / (2 * T)
  let t : ℝ := n / (32 * T ^ 2)
  let D := popularDiff S t
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hA.card_pos
  have hT : 0 < T := by dsimp [T]; positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hG' : 2 * h * n ≤ ∑ b ∈ A, ((A.filter (fun a => a + b ∈ S)).card : ℝ) := by
    calc
      2 * h * n = n ^ 2 / T := by dsimp [h]; field_simp
      _ ≤ _ := hG
  have hbad (x y : ℤ) (hxy : x - y ∉ D) :
      ((A.filter (fun b => x + b ∈ S ∧ y + b ∈ S)).card : ℝ) ≤ h ^ 2 / (8 * n) := by
    calc
      _ ≤ t := common_neighbors_le A S t ht x y hxy
      _ = _ := by dsimp [t, h]; field_simp; ring
  obtain ⟨B, hBA, hB, hcommon⟩ :=
    dense_neighborhood A hA S h hh hG' D (fun x _ y _ => hbad x y)
  have hB' : n / (4 * T) ≤ (B.card : ℝ) := by
    convert hB using 1
    dsimp [h]
    rw [div_div]
    ring
  refine ⟨B, hBA, ?_, ?_⟩
  · rw [Real.rpow_neg hKpos.le, Real.rpow_one]
    convert hB' using 1
    dsimp [T, n]
    field_simp
    ring
  · have hD : t * (D.card : ℝ) ≤ (T * n) ^ 2 :=
      (popularDiff_card S t).trans (by gcongr)
    have hbnd := doubling_from_counts B n T (D.card : ℝ) hn hT (by positivity) hB'
      (difference_card B D hcommon) hD
    rw [show (fun a b : ℤ => Classical.propDecidable (a = b)) = Int.instDecidableEq from
      Subsingleton.elim _ _]
    refine hbnd.trans_eq ?_
    change (2 : ℝ) ^ 30 * T ^ 20 * B.card = (2 : ℝ) ^ 50 * K ^ ((20 : ℕ) : ℝ) * B.card
    rw [Real.rpow_natCast]
    dsimp [T]
    ring
