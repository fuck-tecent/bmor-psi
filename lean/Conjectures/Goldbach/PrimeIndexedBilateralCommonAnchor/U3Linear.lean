import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.U3InverseEnergy
import Conjectures.Goldbach.KcDeviationExceptionFifthLog.Model
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.BohrAndFourierComplexity
import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.U3InverseBsg

/-!
# Explicit polynomial bounds for the Balog–Szemerédi–Gowers step

The general group argument below adapts the proof in
`Conjectures/Goldbach/BalogSzemeredi1994Gowers1998AdditiveEnergyStructure.lean`.
We work directly in the product group, so the graph energy in
`MrtTt2018.bsg_graph_step` needs no integer lift or carry correction.
-/

open Finset
open scoped Pointwise

namespace BilateralAnchor

section BsgGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

-- The energy bound gives a dense graph with few distinct edge sums.
private lemma popular_sums (A : Finset G) (hA : A.Nonempty) (K : ℝ) (hK : 1 ≤ K)
    (hE : (A.card : ℝ) ^ 3 / K ≤ (((A.product A).product (A.product A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card) :
    ∃ S : Finset G, (S.card : ℝ) ≤ (2 * K) * A.card ∧
      (A.card : ℝ) ^ 2 / (2 * K) ≤ ∑ b ∈ A, ((A.filter (fun a => a + b ∈ S)).card : ℝ) := by
  classical
  let n : ℝ := A.card
  let t : ℝ := n / (2 * K)
  let f : G × G → G := fun q => q.1 + q.2
  let r : G → ℝ := fun s => ((A.product A).filter (fun q => f q = s)).card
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
        exact Prod.ext he (by subst a'; exact add_left_cancel (h₁.trans h₂.symm))))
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
private lemma difference_fiber_bound (S T : Finset G) (t : ℝ)
    (h : ∀ d ∈ T, t ≤ ((S.filter (fun s => s - d ∈ S)).card : ℝ)) :
    t * (T.card : ℝ) ≤ (S.card : ℝ)^2 := by
  let P := S.product S
  let f : G × G → G := fun p => p.1 - p.2
  have hf (d : G) : (S.filter (fun s => s - d ∈ S)).card ≤
      (P.filter (fun p => f p = d)).card := by
    apply card_le_card_of_injOn (fun s => (s, s - d))
    · intro s hs
      obtain ⟨hs, hsd⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hs, hsd⟩, by dsimp [f]; abel⟩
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

private noncomputable def popularDiff (S : Finset G) (t : ℝ) : Finset G := by
  classical
  exact (S - S).filter (fun d => t ≤ ((S.filter (fun s => s - d ∈ S)).card : ℝ))

private lemma popularDiff_card (S : Finset G) (t : ℝ) :
    t * ((popularDiff S t).card : ℝ) ≤ (S.card : ℝ)^2 := by
  classical
  exact difference_fiber_bound S _ t fun d hd => (mem_filter.mp hd).2

private lemma common_neighbors_le (A S : Finset G) (t : ℝ) (ht : 0 ≤ t) (x y : G)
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
      rwa [show x + a - (x - y) = y + a by abel]
    · intro a _ a' _ he
      change x + a = x + a' at he
      exact add_left_cancel he
  apply h
  exact mem_filter.mpr
    ⟨mem_sub.mpr ⟨x+b, hxb, y+b, hyb, by abel⟩, hU.le.trans (by exact_mod_cast hc)⟩

private lemma difference_card (B D : Finset G)
    (h : ∀ x ∈ B, ∀ y ∈ B, ∃ U : Finset G, (B.card : ℝ)/2 ≤ (U.card : ℝ) ∧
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
    rwa [show x - z - (x - y) = y - z by abel]
  · intro z _ z' _ he
    change x - z = x - z' at he
    exact sub_right_injective he

-- Penalize pairs whose difference lies outside D, then prune the chosen neighborhood.
private lemma dense_neighborhood (A : Finset G) (hA : A.Nonempty) (S : Finset G)
    (h : ℝ) (hh : 0 < h)
    (hd : 2 * h * (A.card : ℝ) ≤ ∑ b ∈ A, ((A.filter (fun a => a + b ∈ S)).card : ℝ))
    (D : Finset G)
    (hbad : ∀ x ∈ A, ∀ y ∈ A, x - y ∉ D →
      ((A.filter (fun b => x + b ∈ S ∧ y + b ∈ S)).card : ℝ) ≤ h ^ 2 / (8 * (A.card : ℝ))) :
    ∃ B : Finset G, B ⊆ A ∧ h / 2 ≤ (B.card : ℝ) ∧
      ∀ x ∈ B, ∀ y ∈ B, ∃ U : Finset G, (B.card : ℝ) / 2 ≤ (U.card : ℝ) ∧
        ∀ z ∈ U, x - z ∈ D ∧ y - z ∈ D := by
  classical
  let N (b : G) := A.filter fun a => a + b ∈ S
  let bad (V : Finset G) (x : G) := V.filter fun y => x - y ∉ D
  let q (b : G) : ℝ := ∑ x ∈ N b, ((bad (N b) x).card : ℝ)
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  -- Count bad pairs by the number of neighborhoods containing them.
  have hq (b : G) : q b = ∑ x ∈ A, ∑ y ∈ A,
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
  let good (x : G) := ((bad V x).card : ℝ) ≤ (V.card : ℝ) / 4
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

private lemma doubling_from_counts (B : Finset G) (n T d : ℝ) (hn : 0 < n)
    (hT : 0 < T) (hd : 0 ≤ d)
    (hB : n / (4 * T) ≤ (B.card : ℝ))
    (hdiff : ((B - B).card : ℝ) * ((B.card : ℝ) / 2) ≤ d ^ 2)
    (hcount : n / (32 * T ^ 2) * d ≤ (T * n) ^ 2) :
    (((B.product B).image (fun p : G × G => p.1 + p.2)).card : ℝ) ≤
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


/-- A quantitative BSG bound in an additive commutative group. -/
theorem bsg_group_poly (A : Finset G) (hA : A.Nonempty) (K : ℝ) (hK : 1 ≤ K)
    (hE : (A.card : ℝ) ^ 3 / K ≤ (addEnergy A A : ℝ)) :
    ∃ B : Finset G, B ⊆ A ∧ (A.card : ℝ) / (8 * K) ≤ (B.card : ℝ) ∧
      ((B + B).card : ℝ) ≤ (2 : ℝ) ^ 50 * K ^ 20 * (B.card : ℝ) := by
  classical
  rw [addEnergy_eq_card_filter] at hE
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
  have hbad (x y : G) (hxy : x - y ∉ D) :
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
  · convert hB' using 1
    dsimp [T, n]
    ring
  · have hD : t * (D.card : ℝ) ≤ (T * n) ^ 2 :=
      (popularDiff_card S t).trans (by gcongr)
    have hbnd := doubling_from_counts B n T (D.card : ℝ) hn hT (by positivity) hB'
      (difference_card B D hcommon) hD
    refine hbnd.trans_eq ?_
    dsimp [T]
    ring

end BsgGroup

private theorem bsg_graph_energy {P : ℕ} (H : Finset (ZMod P)) (ξ : ZMod P → ZMod P) :
    let Γ := H.image (fun h => (h, ξ h))
    MrtTt2018.graphAddEnergy H ξ ≤ addEnergy Γ Γ := by
  let g := fun h => (h, ξ h)
  let Γ := H.image g
  have hg {h : ZMod P} (hh : h ∈ H) : g h ∈ Γ := mem_image_of_mem g hh
  change MrtTt2018.graphAddEnergy H ξ ≤ addEnergy Γ Γ
  rw [addEnergy_eq_card_filter]
  unfold MrtTt2018.graphAddEnergy
  apply card_le_card_of_injOn (fun q : (ZMod P × ZMod P) × (ZMod P × ZMod P) =>
    ((g q.1.1, g q.1.2), (g q.2.1, g q.2.2)))
  · intro q hq
    obtain ⟨hq', h₁, h₂⟩ := mem_filter.mp hq
    obtain ⟨h₃, h₄⟩ := mem_product.mp hq'
    obtain ⟨ha, hb⟩ := mem_product.mp h₃
    obtain ⟨hc, hd⟩ := mem_product.mp h₄
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hg ha, hg hb⟩,
      mem_product.mpr ⟨hg hc, hg hd⟩⟩, Prod.ext h₁ h₂⟩
  · intro q _ q' _ he
    exact congrArg (fun z => ((z.1.1.1, z.1.2.1), (z.2.1.1, z.2.2.1))) he

/-- The constants are uniform in the density parameter. We apply the group
bound with K = 16 / δ^32 to the graph obtained from the U³ energy step. -/
theorem bsg_graph_poly {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) {P : ℕ} [NeZero P]
    (H : Finset (ZMod P)) (ξ : ZMod P → ZMod P)
    (hH : (δ ^ 8 / 2) * (P : ℝ) ≤ (H.card : ℝ))
    (hE : (δ ^ 32 / 16) * (P : ℝ) ^ 3 ≤ (MrtTt2018.graphAddEnergy H ξ : ℝ)) :
    ∃ H₁ : Finset (ZMod P), H₁ ⊆ H ∧ (δ ^ 40 / 256) * (P : ℝ) ≤ (H₁.card : ℝ) ∧
      ((H₁.image (fun h => (h, ξ h)) + H₁.image (fun h => (h, ξ h))).card : ℝ) ≤
        ((2 : ℝ) ^ 130 / δ ^ 640) * ((H₁.image (fun h => (h, ξ h))).card : ℝ) := by
  let g := fun h => (h, ξ h)
  let Γ := H.image g
  let K := 16 / δ ^ 32
  have hK : 1 ≤ K := (one_le_div (by positivity)).mpr (by
    exact (pow_le_pow_left₀ hδ.le h1 32).trans (by norm_num))
  have hg : Function.Injective g := fun _ _ he => congrArg Prod.fst he
  have hΓ : Γ.card = H.card := card_image_of_injective H hg
  have hne : Γ.Nonempty := by
    apply card_pos.mp
    rw [hΓ]
    have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
    exact Nat.cast_pos.mp ((by positivity : 0 < (δ ^ 8 / 2) * (P : ℝ)).trans_le hH)
  have hle : (H.card : ℝ) ≤ P := by
    exact_mod_cast (card_le_univ H).trans_eq (ZMod.card P)
  have hΓE : (Γ.card : ℝ) ^ 3 / K ≤ (addEnergy Γ Γ : ℝ) := by
    rw [hΓ, show K = 16 / δ ^ 32 from rfl, div_div_eq_mul_div]
    calc
      _ = δ ^ 32 / 16 * (H.card : ℝ) ^ 3 := by ring
      _ ≤ δ ^ 32 / 16 * (P : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _) (by positivity)
      _ ≤ _ := hE.trans (Nat.cast_le.mpr (bsg_graph_energy H ξ))
  obtain ⟨B, hB, hcard, hdbl⟩ := bsg_group_poly Γ hne K hK hΓE
  let H₁ := H.filter (fun h => g h ∈ B)
  have he : H₁.image g = B := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hx).2
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (hB hz)
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hz⟩, rfl⟩
  refine ⟨H₁, filter_subset _ _, ?_, ?_⟩
  · rw [← card_image_of_injective H₁ hg, he]
    refine le_trans ?_ hcard
    rw [hΓ]
    calc
      _ = (δ ^ 8 / 2 * (P : ℝ)) / (8 * K) := by
        unfold K
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_right hH (by positivity)
  · change ((H₁.image g + H₁.image g).card : ℝ) ≤
      ((2 : ℝ) ^ 130 / δ ^ 640) * ((H₁.image g).card : ℝ)
    rw [he]
    have hconst : (2 : ℝ) ^ 50 * K ^ 20 = (2 : ℝ) ^ 130 / δ ^ 640 := by
      unfold K
      rw [div_pow, ← pow_mul, ← mul_div_assoc]
      norm_num
    rwa [← hconst]

end BilateralAnchor

open Finset
open scoped Pointwise

namespace BilateralAnchor

open MrtTt2018

private lemma torus_double (t : ℝ) (ht : torusDist t ≤ 1 / 4) :
    torusDist (t + t) = 2 * torusDist t := by
  let u := 2 * (t - (round t : ℝ))
  have hu : |u| = 2 * torusDist t := by
    unfold u torusDist
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs : |u| ≤ 1 / 2 := by linarith
  rw [← torusDist_sub_int (t + t) (2 * round t)]
  rw [show t + t - (↑(2 * round t : ℤ) : ℝ) = u by unfold u; push_cast; ring, ← hu]
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h] at hs ⊢
    exact torusDist_of_nonneg_of_le_half h hs
  · rw [abs_of_neg h] at hs ⊢
    rw [← torusDist_neg]
    exact torusDist_of_nonneg_of_le_half (by linarith) hs

private lemma torus_zmod_double {P : ℕ} [NeZero P] (z : ZMod P)
    (hz : torusDist (z.val / (P : ℝ)) ≤ 1 / 4) :
    torusDist ((2 * z).val / (P : ℝ)) = 2 * torusDist (z.val / (P : ℝ)) := by
  obtain ⟨k, hk⟩ := zmod_val_add_div_sub P z z
  rw [two_mul, hk, torusDist_add_int]
  exact torus_double _ hz

/-- Dyadic multiples impose a smaller radius using only linearly many copies
of the original frequency set. -/
theorem dyadic_bohr {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (m : ℕ) :
    ∃ T : Finset (ZMod P), T.card ≤ S.card * (m + 1) ∧
      ∀ u ∈ BohrSet T (1 / 4), ∀ s ∈ S,
        (2 : ℝ)^m * ‖ZMod.toAddCircle (s * u)‖ ≤ 1 / 4 := by
  let T := (S ×ˢ range (m + 1)).image (fun p => (2 : ZMod P)^p.2 * p.1)
  refine ⟨T, card_image_le.trans (by rw [card_product, card_range]), ?_⟩
  intro u hu s hs
  let z := fun i : ℕ => (2 : ZMod P)^i * s * u
  have hz (i : ℕ) (hi : i ≤ m) : torusDist ((z i).val / (P : ℝ)) ≤ 1 / 4 :=
    mem_bohrSet.mp hu ((2 : ZMod P)^i * s)
      (mem_image.mpr ⟨(s, i), mem_product.mpr ⟨hs, mem_range.mpr (by omega)⟩, rfl⟩)
  have hi (i : ℕ) (him : i ≤ m) :
      torusDist ((z i).val / (P : ℝ)) = (2 : ℝ)^i * ‖ZMod.toAddCircle (s * u)‖ := by
    induction i with
    | zero =>
      simp only [z, pow_zero, one_mul, ZMod.toAddCircle_apply, UnitAddCircle.norm_eq, torusDist]
    | succ i ih =>
      have he : z (i + 1) = 2 * z i := by unfold z; rw [pow_succ']; ring
      rw [he, torus_zmod_double _ (hz i (by omega)), ih (by omega), pow_succ' (2 : ℝ), mul_assoc]
  rw [← hi m le_rfl]
  exact hz m le_rfl

private lemma dyadic_depth (L ρ : ℝ) (hL : 1 ≤ L) (hρ : 0 < ρ)
    (hlog : Real.log (3 / ρ) ≤ 4 * 10 ^ 18 * L) :
    ∃ m : ℕ, (m : ℝ) + 1 ≤ 10 ^ 19 * L ∧ 1 / 4 < 2^m * ρ := by
  have hL' : 0 < L := by linarith
  let m := ⌈8 * 10 ^ 18 * L⌉₊
  have hceil : 8 * 10 ^ 18 * L ≤ (m : ℝ) := Nat.le_ceil _
  have hup : (m : ℝ) < 8 * 10 ^ 18 * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have htwo : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  refine ⟨m, by linarith, ?_⟩
  have hr : 3 / ρ ≤ (2 : ℝ)^m := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) m)]
  exact lt_of_lt_of_le (by norm_num : (1 : ℝ) / 4 < 3) ((div_le_iff₀ hρ).mp hr)

private lemma dyadic_rank (L : ℝ) (hL : 1 ≤ L) {m s t : ℕ}
    (hs : (s : ℝ) ≤ 10 ^ 14 * L ^ 4) (hm : (m : ℝ) + 1 ≤ 10 ^ 19 * L)
    (ht : t ≤ s * (m + 1)) :
    (t : ℝ) ≤ 10 ^ 33 * L ^ 5 := by
  calc
    _ ≤ (s : ℝ) * (m + 1) := by exact_mod_cast ht
    _ ≤ (10 ^ 14 * L ^ 4) * (10 ^ 19 * L) := by gcongr
    _ = _ := by ring

open KcFifthModel.Auto

/-- A fixed-radius version of the quantitative Bogolyubov theorem. The extra
logarithmic factor comes from including dyadic multiples of every frequency. -/
theorem quantitative_bogolyubov {P : ℕ} [NeZero P] (A : Finset (ZMod P))
    (hA : A.Nonempty) :
    let α := (A.card : ℝ) / P
    ∃ S : Finset (ZMod P), (S.card : ℝ) ≤ 10 ^ 33 * (1 + Real.log (1 / α)) ^ 5 ∧
      MrtTt2018.BohrSet S (1 / 4) ⊆ 2 • A - 2 • A := by
  let α := (A.card : ℝ) / P
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hα : 0 < α := div_pos (Nat.cast_pos.mpr hA.card_pos) hP
  have hα1 : α ≤ 1 := by
    apply (div_le_one hP).mpr
    exact_mod_cast (show A.card ≤ P by simpa only [ZMod.card] using card_le_univ A)
  have hL := bogolyubovLog_one_le hα hα1
  obtain ⟨S, hs, hsub⟩ := bogolyubov_bohr_containment A hA
  have hρ := (bogolyubov_radius_bounds hα hα1 S.card hs).1
  have hlog := bogolyubov_radius_log_bound hα hα1 S.card hs
  obtain ⟨m, hm, hr⟩ := dyadic_depth _ _ hL hρ hlog
  obtain ⟨T, ht, hT⟩ := dyadic_bohr S m
  refine ⟨T, dyadic_rank _ hL hs hm ht, ?_⟩
  intro u hu
  apply hsub
  refine (mem_bogolyubovBohrSet _ _ _).mpr fun s hs' => ?_
  exact lt_of_mul_lt_mul_left ((hT u hu s hs').trans_lt hr) (by positivity)

end BilateralAnchor

open Finset
open scoped Pointwise

namespace BilateralAnchor

/-- Translating a vertical fiber by the points of a graph gives disjoint copies.
Plünnecke–Ruzsa bounds their union using one additional summand. -/
theorem graph_fiber_card_n {P : ℕ} [NeZero P] (H : Finset (ZMod P))
    (ξ : ZMod P → ZMod P) (hH : H.Nonempty) {K : ℝ}
    (hdbl : ((H.image (fun h => (h, ξ h)) + H.image (fun h => (h, ξ h))).card : ℝ) ≤
      K * ((H.image (fun h => (h, ξ h))).card : ℝ)) (n : ℕ) :
    let Γ := H.image (fun h => (h, ξ h))
    ((univ.filter (fun z : ZMod P => ((0 : ZMod P), z) ∈ n • Γ - n • Γ)).card : ℝ) ≤
      K ^ (n + 1 + n) := by
  let Γ := H.image (fun h => (h, ξ h))
  let F := univ.filter (fun z : ZMod P => ((0 : ZMod P), z) ∈ n • Γ - n • Γ)
  have hg : Γ.card = H.card :=
    card_image_of_injective H (fun _ _ h => (Prod.mk.injEq ..).mp h |>.1)
  have hpos : (0 : ℝ) < Γ.card := Nat.cast_pos.mpr (hg ▸ hH.card_pos)
  have hinj : F.card * Γ.card ≤ ((n + 1) • Γ - n • Γ).card := by
    rw [hg, ← card_product]
    apply card_le_card_of_injOn (fun p : ZMod P × ZMod P => (p.2, p.1 + ξ p.2))
    · intro p hp
      obtain ⟨hf, hh⟩ := mem_product.mp hp
      obtain ⟨x, hx, y, hy, he⟩ := mem_sub.mp (mem_filter.mp hf).2
      have hmem : (p.2, ξ p.2) ∈ Γ := mem_image.mpr ⟨p.2, hh, rfl⟩
      rw [succ_nsmul]
      refine mem_sub.mpr ⟨x + (p.2, ξ p.2), add_mem_add hx hmem, y, hy, ?_⟩
      rw [add_sub_right_comm, he, Prod.mk_add_mk, zero_add]
    · rintro ⟨x, u⟩ _ ⟨y, v⟩ _ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, h⟩ := he
      exact Prod.ext (add_right_cancel h) rfl
  have hpr := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add
    (show Γ.Nonempty from hH.image _) Γ (n + 1) n
  have hpr' := (NNRat.cast_le (K := ℝ)).mpr hpr
  simp only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] at hpr'
  have hratio : ((Γ + Γ).card : ℝ) / Γ.card ≤ K := (div_le_iff₀ hpos).mpr hdbl
  apply le_of_mul_le_mul_right _ hpos
  calc
    (F.card : ℝ) * Γ.card ≤ (((n + 1) • Γ - n • Γ).card : ℝ) := by exact_mod_cast hinj
    _ ≤ _ := hpr'.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hratio (n + 1 + n)) hpos.le)

theorem graph_fiber_card {P : ℕ} [NeZero P] (H : Finset (ZMod P))
    (ξ : ZMod P → ZMod P) (hH : H.Nonempty) {K : ℝ}
    (hdbl : ((H.image (fun h => (h, ξ h)) + H.image (fun h => (h, ξ h))).card : ℝ) ≤
      K * ((H.image (fun h => (h, ξ h))).card : ℝ)) :
    let Γ := H.image (fun h => (h, ξ h))
    ((univ.filter (fun z : ZMod P => ((0 : ZMod P), z) ∈ 8 • Γ - 8 • Γ)).card : ℝ) ≤
      K ^ 17 :=
  graph_fiber_card_n H ξ hH hdbl 8

end BilateralAnchor

open Finset
open scoped Pointwise
namespace BilateralAnchor

/-- Choose a dilation that sends all nonzero members of the forbidden set
outside the symmetric interval of radius `8 * w`. -/
private theorem vertical_dilate {P : ℕ} [Fact P.Prime] (F : Finset (ZMod P))
    (K w : ℕ) (hK : F.card ≤ K) (hw : 32 * K * w ≤ P - 1) :
    ∃ a : ZMod P, ∀ y ∈ F, ∀ n : ℤ, -(8 * (w : ℤ)) ≤ n → n ≤ 8 * (w : ℤ) →
      a * y = (n : ZMod P) → y = 0 := by
  let J := (Icc (-(8 * (w : ℤ))) (8 * (w : ℤ))).erase 0
  have hj : J.card = 16 * w := by
    unfold J
    rw [card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩), Int.card_Icc]
    omega
  let bad := insert 0 ((F ×ˢ J).image (fun p => (p.2 : ZMod P) / p.1))
  have hbad : bad.card < (univ : Finset (ZMod P)).card := by
    rw [card_univ, ZMod.card]
    have hp : 2 ≤ P := (Fact.out : P.Prime).two_le
    calc
      bad.card ≤ (F ×ˢ J).card + 1 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
      _ = F.card * (16 * w) + 1 := by rw [card_product, hj]
      _ ≤ K * (16 * w) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) _
      _ < P := by
        rw [show 32 * K * w = 2 * (K * (16 * w)) by ring] at hw
        omega
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card hbad
  refine ⟨a, ?_⟩
  intro y hy n hlo hhi he
  by_contra hne
  have ha0 : a ≠ 0 := fun h => ha (mem_insert.mpr (Or.inl h))
  have hn : n ≠ 0 := by
    rintro rfl
    exact mul_ne_zero ha0 hne (by simpa using he)
  have hmem : n ∈ J := mem_erase.mpr ⟨hn, mem_Icc.mpr ⟨hlo, hhi⟩⟩
  apply ha
  exact mem_insert_of_mem (mem_image.mpr ⟨(y,n), mem_product.mpr ⟨hy, hmem⟩,
    (div_eq_iff hne).mpr he.symm⟩)

private theorem vertical_sum {P : ℕ} [Fact P.Prime] (Γ : Finset (ZMod P × ZMod P))
    (a b : ZMod P) (w : ℕ)
    (hΓ : ∀ z ∈ Γ, ∃ n : ℕ, n ≤ w ∧ a * z.2 = b + n)
    (k : ℕ) : ∀ z ∈ k • Γ, ∃ n : ℕ, n ≤ k * w ∧ a * z.2 = k • b + n := by
  induction k with
  | zero =>
    intro z hz
    rw [zero_smul, mem_zero] at hz
    subst z
    exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    intro z hz
    rw [succ_nsmul] at hz
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
    obtain ⟨m, hm, he⟩ := ih u hu
    obtain ⟨n, hn, hf⟩ := hΓ v hv
    refine ⟨m+n, by rw [Nat.succ_mul]; exact Nat.add_le_add hm hn, ?_⟩
    rw [Prod.snd_add, mul_add, he, hf, Nat.cast_add, succ_nsmul]
    abel

/-- Separate a prescribed set of vertical differences using one dilation and
at most `32 * K` intervals. No lower bound on the ratio `P / K` is needed. -/
theorem vertical_separate {P : ℕ} [Fact P.Prime] (F H : Finset (ZMod P))
    (ξ : ZMod P → ZMod P) (K : ℕ) (h0 : 0 ∈ F) (hK : F.card ≤ K) :
    ∃ H₂ ⊆ H, H.card ≤ 32 * K * H₂.card ∧
      let Γ₂ := H₂.image (fun h => (h, ξ h))
      ∀ z ∈ 8 • Γ₂ - 8 • Γ₂, z.2 ∈ F → z.2 = 0 := by
  have hk : 0 < K := (card_pos.mpr ⟨0, h0⟩).trans_le hK
  let w := (P - 1) / (32 * K)
  have hw : 32 * K * w ≤ P - 1 := Nat.mul_div_le _ _
  have hP : P ≤ 32 * K * (w + 1) := by
    have h : P - 1 < 32 * K * (w + 1) := Nat.lt_mul_div_succ _ (by positivity)
    omega
  obtain ⟨a, ha⟩ := vertical_dilate F K w hK hw
  let bucket := fun h => (a * ξ h).val / (w + 1)
  have hmap : ∀ h ∈ H, bucket h ∈ range (32 * K) := by
    intro h _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.succ_pos w)).mpr
      ((ZMod.val_lt _).trans_le hP))
  obtain ⟨j, _, hj⟩ := exists_max_image (range (32 * K))
    (fun i => (H.filter (fun h => bucket h = i)).card)
    ⟨0, mem_range.mpr (by positivity)⟩
  let H₂ := H.filter (fun h => bucket h = j)
  have hcard : H.card ≤ 32 * K * H₂.card := by
    calc
      _ = ∑ i ∈ range (32 * K), (H.filter (fun h => bucket h = i)).card :=
        card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _i ∈ range (32 * K), H₂.card := sum_le_sum hj
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  refine ⟨H₂, filter_subset _ _, hcard, ?_⟩
  let Γ₂ := H₂.image (fun h => (h, ξ h))
  let b : ZMod P := ((w + 1) * j : ℕ)
  have hΓ : ∀ z ∈ Γ₂, ∃ n : ℕ, n ≤ w ∧ a * z.2 = b + n := by
    intro z hz
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hz
    let u := (a * ξ h).val
    have hb : u / (w+1) = j := (mem_filter.mp hh).2
    refine ⟨u % (w+1), Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos w)), ?_⟩
    have hdiv := Nat.div_add_mod u (w+1)
    rw [hb] at hdiv
    change a * ξ h = (((w+1)*j : ℕ) : ZMod P) + ↑(u % (w+1))
    rw [← Nat.cast_add, hdiv, ZMod.natCast_zmod_val]
  change ∀ z ∈ 8 • Γ₂ - 8 • Γ₂, z.2 ∈ F → z.2 = 0
  intro z hz hy
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hz
  obtain ⟨m, hm, he⟩ := vertical_sum Γ₂ a b w hΓ 8 u hu
  obtain ⟨n, hn, hf⟩ := vertical_sum Γ₂ a b w hΓ 8 v hv
  refine ha _ hy ((m : ℤ) - n) (by omega) (by omega) ?_
  rw [Prod.snd_sub, mul_sub, he, hf, add_sub_add_left_eq_sub]
  push_cast
  rfl

end BilateralAnchor

open Finset
open scoped Pointwise
namespace BilateralAnchor

/-- Refine a graph of small doubling to eliminate every nonzero vertical
difference of two eightfold sums, losing a polynomial factor in the size. -/
theorem refine_graph {P : ℕ} [Fact P.Prime] (H : Finset (ZMod P))
    (ξ : ZMod P → ZMod P) (hH : H.Nonempty) {K : ℝ}
    (hdbl : ((H.image (fun h => (h, ξ h)) + H.image (fun h => (h, ξ h))).card : ℝ) ≤
      K * ((H.image (fun h => (h, ξ h))).card : ℝ)) :
    ∃ A ⊆ H, A.Nonempty ∧ H.card ≤ 32 * ⌈K ^ 17⌉₊ * A.card ∧
      let Γ := A.image (fun h => (h, ξ h))
      ∀ y : ZMod P, ((0 : ZMod P), y) ∈ 8 • Γ - 8 • Γ → y = 0 := by
  let G := H.image (fun h => (h, ξ h))
  let F := univ.filter (fun y : ZMod P => ((0 : ZMod P), y) ∈ 8 • G - 8 • G)
  have hG : G.Nonempty := hH.image _
  have h0 : (0 : ZMod P) ∈ F := by
    obtain ⟨z, hz⟩ := (show (8 • G).Nonempty from hG.nsmul)
    exact mem_filter.mpr ⟨mem_univ _, mem_sub.mpr ⟨z, hz, z, hz, sub_self _⟩⟩
  have hF : F.card ≤ ⌈K ^ 17⌉₊ := by
    have hreal : (F.card : ℝ) ≤ K ^ 17 := graph_fiber_card H ξ hH hdbl
    exact_mod_cast hreal.trans (Nat.le_ceil _)
  obtain ⟨A, hA, hcard, hsep⟩ := vertical_separate F H ξ _ h0 hF
  have hne : A.Nonempty :=
    card_pos.mp (Nat.pos_of_mul_pos_left (hH.card_pos.trans_le hcard))
  refine ⟨A, hA, hne, hcard, ?_⟩
  let Γ := A.image (fun h => (h, ξ h))
  have hsub : 8 • Γ ⊆ 8 • G := by
    suffices aux : ∀ n : ℕ, n • Γ ⊆ n • G from aux 8
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul]
      exact add_subset_add ih (image_subset_image hA)
  change ∀ y : ZMod P, ((0 : ZMod P), y) ∈ 8 • Γ - 8 • Γ → y = 0
  intro y hy
  exact hsep (0, y) hy (mem_filter.mpr ⟨mem_univ _, sub_subset_sub hsub hsub hy⟩)

end BilateralAnchor

namespace BilateralAnchor

noncomputable def linearDensity (δ : ℝ) :=
  δ^40 / 256 / (32 * (⌈((2 : ℝ)^130 / δ^640)^17⌉₊ : ℝ))

noncomputable def linearCost (δ : ℝ) :=
  (10 : ℝ)^60 * (1 + Real.log (1 / δ)) ^ 5

private theorem linearDensity_log {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    0 < linearDensity δ ∧ linearDensity δ ≤ 1 ∧
      1 + Real.log (1 / linearDensity δ) ≤ 12000 * (1 + Real.log (1 / δ)) := by
  let X := ((2 : ℝ)^130 / δ^640)^17
  have hX : 1 ≤ X := by
    apply one_le_pow₀
    exact (one_le_div (by positivity : 0 < δ^640)).mpr
      ((pow_le_one₀ hδ.le h1).trans (one_le_pow₀ (by norm_num)))
  have hc : 1 ≤ (⌈X⌉₊ : ℝ) := hX.trans (Nat.le_ceil _)
  have hc0 : 0 < (⌈X⌉₊ : ℝ) := zero_lt_one.trans_le hc
  have hd : 0 < linearDensity δ := by
    change 0 < δ^40 / 256 / (32 * (⌈X⌉₊ : ℝ))
    positivity
  have hle : linearDensity δ ≤ 1 := by
    change δ^40 / 256 / (32 * (⌈X⌉₊ : ℝ)) ≤ 1
    apply (div_le_one (by positivity)).mpr
    linarith [pow_le_one₀ hδ.le h1 (n := 40)]
  have hclog : Real.log ⌈X⌉₊ ≤ Real.log 2 +
      17 * (130 * Real.log 2 - 640 * Real.log δ) := by
    calc
      _ ≤ Real.log (2 * X) := Real.log_le_log hc0
        (Nat.ceil_le_two_mul (by linarith : (2 : ℝ)⁻¹ ≤ X))
      _ = _ := by
        rw [Real.log_mul (by norm_num) (by linarith : X ≠ 0)]
        unfold X
        rw [Real.log_pow, Real.log_div (by positivity) (by positivity),
          Real.log_pow, Real.log_pow]
        push_cast
        rfl
  refine ⟨hd, hle, ?_⟩
  rw [one_div, Real.log_inv, one_div, Real.log_inv]
  change 1 + -Real.log (δ^40 / 256 / (32 * (⌈X⌉₊ : ℝ))) ≤ _
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by norm_num),
    Real.log_pow, Real.log_mul (by norm_num) hc0.ne']
  push_cast
  linarith only [hclog, Real.log_nonpos hδ.le h1,
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 256),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32)]

theorem linear_bounds {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    0 < linearDensity δ ∧ 1 ≤ linearCost δ ∧
      10 ^ 33 * (1 + Real.log (1 / linearDensity δ)) ^ 5 ≤ linearCost δ ∧
      Real.exp (-(linearCost δ)) ≤ linearDensity δ * δ ^ 16 / 4 := by
  obtain ⟨hd, hle, hlog⟩ := linearDensity_log hδ h1
  have hl : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr h1)
  have hl' : 0 ≤ Real.log (1 / linearDensity δ) :=
    Real.log_nonneg ((one_le_div hd).mpr hle)
  have hcost : 20000 * (1 + Real.log (1 / δ)) ≤ linearCost δ := by
    unfold linearCost
    refine mul_le_mul (by norm_num) ?_ (by positivity) (by positivity)
    simpa only [pow_one] using pow_le_pow_right₀
      (show 1 ≤ 1 + Real.log (1 / δ) by linarith) (by decide : 1 ≤ 5)
  refine ⟨hd, by linarith, ?_, ?_⟩
  · calc
      _ ≤ (10 : ℝ)^33 * (12000 * (1 + Real.log (1 / δ))) ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog _) (by positivity)
      _ = ((10 : ℝ)^33 * 12000^5) * (1 + Real.log (1 / δ)) ^ 5 := by
        rw [mul_pow, mul_assoc]
      _ ≤ linearCost δ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
    rw [Real.log_exp, Real.log_div (by positivity) (by norm_num), Real.log_mul hd.ne'
      (by positivity), Real.log_pow]
    push_cast
    rw [one_div, Real.log_inv, one_div, Real.log_inv] at hlog
    rw [one_div, Real.log_inv] at hcost hl
    linarith only [hlog, hl, hcost, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

end BilateralAnchor

open Finset MrtTt2018
open scoped Pointwise
namespace BilateralAnchor

/-- A thin vertical fibre gives an additive lift on the entire difference set.
Only six copies on each side are needed in the additivity check. -/
theorem lift_graph {P : ℕ} [NeZero P] (A : Finset (ZMod P))
    (ξ : ZMod P → ZMod P) (hA : A.Nonempty)
    (hvert : let Γ := A.image (fun x => (x, ξ x))
             ∀ y : ZMod P, ((0 : ZMod P), y) ∈ 8 • Γ - 8 • Γ → y = 0) :
    ∃ M : ZMod P → ZMod P, M 0 = 0 ∧
      (∀ x ∈ A, ∀ y ∈ A, M (x - y) = ξ x - ξ y) ∧
      ∀ x ∈ 2 • A - 2 • A, ∀ y ∈ 2 • A - 2 • A, x + y ∈ 2 • A - 2 • A →
         M (x + y) = M x + M y := by
  classical
  let Γ := A.image (fun x => (x, ξ x))
  have hΓ : Γ.Nonempty := hA.image _
  let π : (ZMod P × ZMod P) →+ ZMod P := AddMonoidHom.fst _ _
  have hπ : Γ.image π = A := by
    rw [show Γ = _ from rfl, image_image]
    exact image_id
  have hex : ∀ x : ZMod P, ∃ y, x ∈ 2 • A - 2 • A → (x, y) ∈ 2 • Γ - 2 • Γ := by
    intro x
    by_cases hx : x ∈ 2 • A - 2 • A
    · rw [← hπ, ← image_nsmul_sub_addHom] at hx
      obtain ⟨⟨u, v⟩, huv, hu⟩ := mem_image.mp hx
      change u = x at hu
      exact ⟨v, fun _ => hu ▸ huv⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose M hM using hex
  have uniq : ∀ x ∈ 2 • A - 2 • A, ∀ y : ZMod P, (x, y) ∈ 4 • Γ - 4 • Γ → M x = y := by
    intro x hx y hy
    have h := nsmul_sub_sub_subset Γ 2 2 4 4 (sub_mem_sub (hM x hx) hy)
    have hz := nsmul_sub_nsmul_mono hΓ (show 2 + 4 ≤ 8 by decide) h
    change (x - x, M x - y) ∈ 8 • Γ - 8 • Γ at hz
    rw [sub_self] at hz
    exact sub_eq_zero.mp (hvert _ hz)
  have hdiff : ∀ x ∈ A, ∀ y ∈ A, M (x - y) = ξ x - ξ y := by
    intro x hx y hy
    apply uniq
    · apply nsmul_sub_nsmul_mono hA (show 1 ≤ 2 by decide)
      rw [one_nsmul]
      exact sub_mem_sub hx hy
    · apply nsmul_sub_nsmul_mono hΓ (show 1 ≤ 4 by decide)
      rw [one_nsmul]
      change (x, ξ x) - (y, ξ y) ∈ Γ - Γ
      exact sub_mem_sub (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  obtain ⟨a, ha⟩ := hA
  refine ⟨M, by simpa only [sub_self] using hdiff a ha a ha, hdiff, ?_⟩
  intro x hx y hy hxy
  apply uniq _ hxy
  exact nsmul_sub_add_subset Γ 2 2 2 2 (add_mem_add (hM x hx) (hM y hy))

end BilateralAnchor

open Finset MrtTt2018
open scoped Pointwise
namespace BilateralAnchor

/-- A translate of B meets A at least as often as the global density predicts. -/
private theorem dense_translate {P : ℕ} [NeZero P] (A B : Finset (ZMod P))
    {α : ℝ} (ha : α * P ≤ (A.card : ℝ)) :
    ∃ D ⊆ A, α * B.card ≤ (D.card : ℝ) ∧
      ∀ x ∈ D, ∀ y ∈ D, x - y ∈ B - B := by
  let D := fun t : ZMod P => A.filter fun a => a - t ∈ B
  have hsum : ∑ t, (D t).card = A.card * B.card := by
    simp only [D, card_filter]
    rw [sum_comm]
    have hs (a : ZMod P) : (∑ t : ZMod P, if a - t ∈ B then 1 else 0) = B.card := by
      rw [Fintype.sum_equiv (Equiv.subLeft a) (fun t => if a - t ∈ B then (1 : ℕ) else 0) (fun b => if b ∈ B then 1 else 0)
        (fun _ => rfl), ← card_filter]
      simp
    simp_rw [hs]
    simp
  obtain ⟨t, -, ht⟩ := exists_max_image univ (fun t => (D t).card) (univ_nonempty)
  refine ⟨D t, filter_subset _ _, ?_, ?_⟩
  · have h : A.card * B.card ≤ P * (D t).card := by
      rw [← hsum]
      exact (sum_le_sum ht).trans_eq (by simp [ZMod.card P])
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos P) : (0 : ℝ) < P)
    rw [← mul_assoc, mul_comm (P : ℝ) α]
    exact (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans (by exact_mod_cast h)
  · intro x hx y hy
    rw [show x - y = (x - t) - (y - t) by abel]
    exact sub_mem_sub (mem_filter.mp hx).2 (mem_filter.mp hy).2

private theorem correlation_shift {P : ℕ} [NeZero P] {f : ZMod P → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (D B : Finset (ZMod P)) (hd : 0 < (D.card : ℝ))
    (ξ M : ZMod P → ZMod P) (hB : ∀ x ∈ D, ∀ y ∈ D, x - y ∈ B)
    (hM : ∀ x ∈ D, ∀ y ∈ D, M (x - y) = ξ x - ξ y)
    {δ : ℝ} (hξ : ∀ x ∈ D, δ ^ 8 / 2 ≤ ‖dft P (diffOp x f) (ξ x)‖ ^ 2) :
    D.card * (δ ^ 16 / 4) ≤ ∑ z ∈ B, ‖dft P (diffOp z f) (M z)‖ ^ 2 := by
  have hp : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hc := avg_dft_sq_le_double_sum hf D ξ
  rw [mul_pow] at hc
  have hc' := le_of_mul_le_mul_left hc (pow_pos (inv_pos.mpr hp) _)
  have hdft : D.card * (δ ^ 8 / 2) ≤ ∑ x ∈ D, ‖dft P (diffOp x f) (ξ x)‖ ^ 2 := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hξ
  let R := fun z => ‖dft P (diffOp z f) (M z)‖ ^ 2
  have row (x : ZMod P) (hx : x ∈ D) :
      ∑ y ∈ D, ‖dft P (diffOp (y - x) f) (ξ y - ξ x)‖ ^ 2 ≤ ∑ z ∈ B, R z := by
    have hi : D.image (· - x) ⊆ B := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact hB y hy x hx
    calc
      _ = ∑ z ∈ D.image (· - x), R z := by
        rw [sum_image (fun _ _ _ _ he => sub_left_inj.mp he)]
        exact sum_congr rfl fun y hy => by dsimp [R]; rw [hM y hy x hx]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hi fun _ _ _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ hd
  rw [show ↑D.card * (↑D.card * (δ ^ 16 / 4)) = (↑D.card * (δ ^ 8 / 2)) ^ 2 by ring]
  exact (pow_le_pow_left₀ (by positivity) hdft 2).trans
    (hc'.trans ((sum_le_sum row).trans_eq (by rw [sum_const, nsmul_eq_mul])))

/-- The Bohr set need not be nested in the difference set.
The hypothesis on M is required only on differences from A. -/
theorem lift_correlation {P : ℕ} [NeZero P] {f : ZMod P → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (A : Finset (ZMod P)) {α : ℝ} (hα : 0 < α) (ha : α * P ≤ (A.card : ℝ))
    (ξ M : ZMod P → ZMod P) (hM : ∀ x ∈ A, ∀ y ∈ A, M (x - y) = ξ x - ξ y)
    {δ : ℝ} (hξ : ∀ x ∈ A, δ ^ 8 / 2 ≤ ‖dft P (diffOp x f) (ξ x)‖ ^ 2)
    (S : Finset (ZMod P)) (ρ : ℝ) (hρ : 0 < ρ) :
    (α * δ ^ 16 / 4) / (4 : ℝ) ^ S.card ≤
      ((BohrSet S ρ).card : ℝ)⁻¹ * ∑ z ∈ BohrSet S ρ, ‖dft P (diffOp z f) (M z)‖ ^ 2 := by
  obtain ⟨D, hD, hcard, hsub⟩ := dense_translate A (BohrSet S (ρ / 2)) ha
  have hd := lt_of_lt_of_le (mul_pos hα (Nat.cast_pos.mpr (bohrSet_card_pos S (by linarith)))) hcard
  have hB : ∀ x ∈ D, ∀ y ∈ D, x - y ∈ BohrSet S ρ := by
    intro x hx y hy
    obtain ⟨u, hu, v, hv, he⟩ := mem_sub.mp (hsub x hx y hy)
    rw [← he]
    have h := sub_mem_bohrSet hu hv
    rwa [show ρ / 2 + ρ / 2 = ρ by ring] at h
  have hcorr := correlation_shift hf D _ hd ξ M hB
    (fun x hx y hy => hM x (hD hx) y (hD hy)) (fun x hx => hξ x (hD hx))
  have hpos : 0 < ((BohrSet S ρ).card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S hρ.le)
  have hdouble := bohrSet_card_double S (r := ρ / 2) (by linarith)
  rw [show 2 * (ρ / 2) = ρ by ring] at hdouble
  rw [← div_eq_inv_mul, le_div_iff₀ hpos]
  refine le_trans ?_ hcorr
  have hratio : (BohrSet S ρ).card / (4 : ℝ)^S.card ≤ ((BohrSet S (ρ / 2)).card : ℝ) :=
    (div_le_iff₀' (by positivity)).mpr hdouble
  calc
    _ = α * (((BohrSet S ρ).card : ℝ) / (4 : ℝ) ^ S.card) * (δ ^ 16 / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hratio hα.le).trans hcard) (by positivity)

end BilateralAnchor

namespace BilateralAnchor

open Finset MrtTt2018
open scoped Pointwise

theorem linearize_u3 {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) {P : ℕ} [NeZero P]
    (hp : P.Prime) (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ^ 8 ≤ u3NormPow8 f) :
    ∃ (S : Finset (ZMod P)) (M : ZMod P → ZMod P),
      (S.card : ℝ) ≤ linearCost δ ∧ IsLocAdd S (1 / 4) M ∧ M 0 = 0 ∧
      (∀ x ∈ BohrSet S (1 / 4), M (-x) = -M x) ∧
      ∀ (T : Finset (ZMod P)) (ρ : ℝ), 0 < ρ →
        Real.exp (-linearCost δ) / (4 : ℝ) ^ T.card ≤
          ((BohrSet T ρ).card : ℝ)⁻¹ *
            ∑ z ∈ BohrSet T ρ, ‖dft P (diffOp z f) (M z)‖ ^ 2 := by
  have : Fact P.Prime := ⟨hp⟩
  have hP : 0 < (P : ℝ) := Nat.cast_pos.mpr hp.pos
  obtain ⟨H, ξ, hH, hξ, he⟩ := u3_inverse_energy_step hδ f hf hu
  obtain ⟨B, hb, hcard, hdbl⟩ := bsg_graph_poly hδ h1 H ξ hH he
  have hB : B.Nonempty := card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (by positivity) hcard))
  obtain ⟨A, ha, hA, hsize, hv⟩ := refine_graph B ξ hB hdbl
  obtain ⟨M, hm0, hdiff, hadd⟩ := lift_graph A ξ hA hv
  obtain ⟨S, hrank, hS⟩ := quantitative_bogolyubov A hA
  obtain ⟨hpos, -, hcost, hcor⟩ := linear_bounds hδ h1
  have hden : linearDensity δ * P ≤ (A.card : ℝ) := by
    unfold linearDensity
    rw [div_mul_eq_mul_div]
    have hK : 0 < ⌈((2 : ℝ)^130 / δ^640)^17⌉₊ := Nat.ceil_pos.mpr (by positivity)
    rw [div_le_iff₀' (by positivity)]
    exact hcard.trans (by exact_mod_cast hsize)
  have hr : (S.card : ℝ) ≤ linearCost δ := by
    have hlow := (le_div_iff₀ hP).mpr hden
    have hupp : (A.card : ℝ) / P ≤ 1 := by
      rw [div_le_one hP]
      exact_mod_cast (show A.card ≤ P by simpa only [ZMod.card] using card_le_univ A)
    have hmid := hpos.trans_le hlow
    have hlog := Real.log_le_log (one_div_pos.mpr hmid) (one_div_le_one_div_of_le hpos hlow)
    have h0 := Real.log_nonneg ((one_le_div hmid).mpr hupp)
    exact hrank.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [h0]) (add_le_add_right hlog 1) 5)
      (by positivity)).trans hcost)
  have hM : IsLocAdd S (1 / 4) M := fun x hx y hy hxy => hadd x (hS hx) y (hS hy) (hS hxy)
  refine ⟨S, M, hr, hM, hm0, ?_, ?_⟩
  · intro x hx
    have h := hM x hx (-x) (neg_mem_bohrSet hx)
      (by rw [add_neg_cancel]; exact zero_mem_bohrSet S (by norm_num))
    rw [add_neg_cancel, hm0] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  · intro T ρ hρ
    exact (div_le_div_of_nonneg_right hcor (by positivity)).trans
      (lift_correlation hf A hpos hden ξ M hdiff (fun x hx => hξ x (hb (ha hx))) T ρ hρ)

end BilateralAnchor
