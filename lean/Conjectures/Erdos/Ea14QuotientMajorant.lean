import Mathlib
open Finset
open scoped Pointwise
namespace FoldEA

variable {G : Type} [CommGroup G] [Finite G]

lemma recover {α : Type} [PartialOrder α] [LocallyFiniteOrder α] [Fintype α]
    [DecidableEq α] [DecidableLE α] (f : α → ℂ) (H : α) :
    (∑ A : α, if A ≤ H then (∑ B : α, if B ≤ A then IncidenceAlgebra.mu ℂ B A * f B else 0) else 0) = f H := by
  classical
  have eq (A : α) : (if A ≤ H then (∑ B : α, if B ≤ A then IncidenceAlgebra.mu ℂ B A * f B else 0) else 0) =
      ∑ B : α, if B ≤ A ∧ A ≤ H then IncidenceAlgebra.mu ℂ B A * f B else 0 := by
    by_cases h : A ≤ H <;> simp [h]
  simp_rw [eq]
  rw [sum_comm]
  have row (B : α) : (∑ A : α, if B ≤ A ∧ A ≤ H then IncidenceAlgebra.mu ℂ B A * f B else 0) =
      if B = H then f B else 0 := by
    rw [← sum_filter, show univ.filter (fun A => B ≤ A ∧ A ≤ H) = Icc B H by ext; simp,
      ← sum_mul, IncidenceAlgebra.sum_Icc_mu_right]
    split <;> simp
  simp_rw [row]
  simp

lemma prodBound (H B : Subgroup G) : Nat.card ↥(H ⊔ B) ≤ Nat.card H * Nat.card B := by
  let φ : H × B → ↥(H ⊔ B) := fun x =>
    ⟨x.1.val * x.2.val, (H ⊔ B : Subgroup G).mul_mem
      ((show H ≤ H ⊔ B from le_sup_left) x.1.property)
      ((show B ≤ H ⊔ B from le_sup_right) x.2.property)⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_surjective φ
  intro x
  have hx : x.val ∈ (↑(H ⊔ B) : Set G) := x.property
  rw [Subgroup.coe_mul_of_left_le_normalizer_right H B Subgroup.le_normalizer_of_normal] at hx
  obtain ⟨a, ha, b, hb, hab⟩ := hx
  exact ⟨(⟨a,ha⟩,⟨b,hb⟩), Subtype.ext hab⟩


lemma primeSub {K : Type} [Group K] [Finite K] {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card K) :
    ∃ B : Subgroup K, Nat.card B = p := by
  have : Fact p.Prime := ⟨hp⟩
  simpa using Sylow.exists_subgroup_card_pow_prime (G := K) p (n := 1) (by simpa using hd)

lemma window (T : ℝ) (H : Subgroup G) (ht : H ≠ ⊤) (hs : (Nat.card H : ℝ) ≤ T)
    (hm : ∀ A : Subgroup G, (Nat.card A : ℝ) ≤ T → Nat.card A ≤ Nat.card H) :
    (∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ T^2 < (p : ℝ)) ∨
    ∃ A : Subgroup G, T < (Nat.card A : ℝ) ∧ (Nat.card A : ℝ) ≤ T^2 := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show H.index ≠ 1 from mt Subgroup.index_eq_one.mp ht)
  have hg : p ∣ Nat.card G := by rw [← H.index_mul_card]; exact dvd_mul_of_dvd_left hd _
  by_cases hbig : T^2 < (p : ℝ)
  · exact Or.inl ⟨p, hp, hg, hbig⟩
  right
  by_cases hmid : T < (p : ℝ)
  · obtain ⟨B,hB⟩ := primeSub hp hg
    exact ⟨B, by rwa [hB], by rw [hB];exact le_of_not_gt hbig⟩
  rw [Subgroup.index_eq_card] at hd
  obtain ⟨B,hB⟩ := primeSub hp hd
  let A := B.comap (QuotientGroup.mk' H)
  have hi : A.index = B.index := B.index_comap_of_surjective (QuotientGroup.mk'_surjective H)
  have hc : Nat.card A = p * Nat.card H := by
    apply Nat.eq_of_mul_eq_mul_right B.index_pos
    calc
      Nat.card A * B.index = Nat.card G := by rw [← hi, A.card_mul_index]
      _ = p * Nat.card H * B.index := by
        rw [mul_right_comm, ← hB, B.card_mul_index, ← H.index_eq_card, H.index_mul_card]
  refine ⟨A, lt_of_not_ge fun h => ?_, ?_⟩
  · have hl := hm A h
    rw [hc] at hl
    exact (lt_irrefl _ ((show Nat.card H < p * Nat.card H by
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.card_pos (α := H))).trans_le hl))
  · rw [hc, Nat.cast_mul, sq]
    exact mul_le_mul (le_of_not_gt hmid) hs (by positivity) (by exact le_trans (by positivity) hs)


open scoped Classical in
lemma charge [Fintype (Subgroup G)] (T : ℝ) (hT : 1 ≤ T) (H : Subgroup G)
    (hs : (Nat.card H : ℝ) ≤ T)
    (hm : ∀ A : Subgroup G, (Nat.card A : ℝ) ≤ T → Nat.card A ≤ Nat.card H)
    (a : Subgroup G → ℂ) :
    ‖(∑ B : Subgroup G, if B ≤ H then a B else 0) -
      (∑ B : Subgroup G, if (Nat.card B : ℝ) ≤ T then a B else 0)‖ ≤
      ∑ A : Subgroup G, ∑ B : Subgroup G,
        if T < (Nat.card A : ℝ) ∧ (Nat.card A : ℝ) ≤ T^2 then
          (if B ≤ A then ‖a B‖ else 0) else 0 := by
  rw [← sum_sub_distrib, sum_comm (f := fun A B : Subgroup G =>
    if T < (Nat.card A : ℝ) ∧ (Nat.card A : ℝ) ≤ T^2 then
          (if B ≤ A then ‖a B‖ else 0) else 0)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun B _ => ?_)
  by_cases hB : B ≤ H
  · have h : (Nat.card B : ℝ) ≤ T := le_trans (by exact_mod_cast Subgroup.card_le_of_le hB) hs
    rw [ite_eq_left hB, ite_eq_left h, sub_self, norm_zero]
    exact sum_nonneg fun A _ => by split_ifs <;> simp
  rw [ite_eq_right hB]
  by_cases h : (Nat.card B : ℝ) ≤ T
  · have hwin : T < (Nat.card ↥(H ⊔ B) : ℝ) ∧ (Nat.card ↥(H ⊔ B) : ℝ) ≤ T^2 := by
      constructor
      · exact lt_of_not_ge fun hle =>
          (Subgroup.card_lt_of_lt (show H < H ⊔ B from lt_of_le_not_ge le_sup_left
            (fun hh => hB (le_sup_right.trans hh)))).not_ge (hm _ hle)
      · rw [sq]
        exact le_trans (show (Nat.card ↥(H ⊔ B) : ℝ) ≤ (Nat.card H : ℝ) * Nat.card B by
          exact_mod_cast prodBound H B) (mul_le_mul hs h (by positivity) (by linarith))
    rw [ite_eq_left h, zero_sub, norm_neg]
    apply le_trans _ (single_le_sum (fun A _ => by split_ifs <;> simp) (mem_univ (H ⊔ B)))
    rw [ite_eq_left hwin, ite_eq_left (show B ≤ H ⊔ B from le_sup_right)]
  · rw [ite_eq_right h, sub_self, norm_zero]
    exact sum_nonneg fun A _ => by split_ifs <;> simp


open scoped Classical in
lemma constant [Fintype (Subgroup G)] (T : ℝ) (H : Subgroup G)
    (hs : (Nat.card H : ℝ) ≤ T)
    (hm : ∀ A : Subgroup G, (Nat.card A : ℝ) ≤ T → Nat.card A ≤ Nat.card H)
    (f : Subgroup G → ℂ) (hf : ∀ B, ‖f B‖ ≤ 1) :
    ‖f ⊤ - f H‖ ≤
      (if ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ T^2 < (p : ℝ) then (2 : ℝ) else 0) +
      ∑ A : Subgroup G, if T < (Nat.card A : ℝ) ∧ (Nat.card A : ℝ) ≤ T^2 then (2 : ℝ) else 0 := by
  by_cases ht : H = ⊤
  · rw [ht, sub_self, norm_zero]
    exact add_nonneg (by split <;> norm_num) (sum_nonneg fun _ _ => by split <;> norm_num)
  have hb : ‖f ⊤ - f H‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hf ⊤, hf H])
  apply hb.trans
  rcases window T H ht hs hm with h|⟨A,hA⟩
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by split <;> norm_num)
  · apply le_add_of_nonneg_of_le (by split <;> norm_num)
    apply le_trans _ (single_le_sum (fun _ _ => by split <;> norm_num) (mem_univ A))
    rw [ite_eq_left hA]

end FoldEA

set_option maxHeartbeats 650000 in



theorem Conjectures.Erdos.Ea14QuotientMajorant : (by
  classical
  exact
    ∀ (G : Type) [CommGroup G] [Finite G],
    letI := Fintype.ofFinite (Subgroup G)
    letI : LocallyFiniteOrder (Subgroup G) :=
      LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
    ∀ f : Subgroup G → ℂ,
    let a := fun A : Subgroup G => ∑ B : Subgroup G, if B ≤ A then
      IncidenceAlgebra.mu ℂ B A * f B else 0
    (∀ B, ‖f B‖ ≤ 1) →
    ∀ T : ℝ, 1 ≤ T →
    ‖f ⊤ - ∑ B : Subgroup G, if (Nat.card B : ℝ) ≤ T then a B else 0‖ ≤
      (if ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ T^2 < (p : ℝ) then (2 : ℝ) else 0) +
      ∑ A : Subgroup G, if T < (Nat.card A : ℝ) ∧ (Nat.card A : ℝ) ≤ T^2 then
        2 + ∑ B : Subgroup G, if B ≤ A then ‖a B‖ else 0
      else 0) := by
  classical
  intro G _ _ f a hf T hT
  let := Fintype.ofFinite (Subgroup G)
  let : LocallyFiniteOrder (Subgroup G) :=
    LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  let S := (univ : Finset (Subgroup G)).filter fun B : Subgroup G => (Nat.card B : ℝ) ≤ T
  have hne : S.Nonempty := ⟨⊥, mem_filter.mpr ⟨mem_univ _, by simpa using hT⟩⟩
  obtain ⟨H, hH, hmax⟩ := S.exists_max_image (fun B : Subgroup G => Nat.card B) hne
  have hs := (mem_filter.mp hH).2
  have hm (B : Subgroup G) (h : (Nat.card B : ℝ) ≤ T) : Nat.card B ≤ Nat.card H :=
    hmax B (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hc := FoldEA.charge T hT H hs hm a
  have hr : (∑ B : Subgroup G, if B ≤ H then a B else 0) = f H := FoldEA.recover f H
  rw [hr] at hc
  rw [show f ⊤ - (∑ B : Subgroup G, if (Nat.card B : ℝ) ≤ T then a B else 0) =
    (f ⊤ - f H) + (f H - (∑ B : Subgroup G, if (Nat.card B : ℝ) ≤ T then a B else 0)) by abel]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (FoldEA.constant T H hs hm f hf) hc).trans ?_
  rw [add_assoc, ← sum_add_distrib]
  refine le_of_eq (congrArg (_ + ·) (sum_congr rfl fun A _ => ?_))
  by_cases hw : T < (Nat.card A : ℝ) ∧ (Nat.card A : ℝ) ≤ T^2 <;> simp [hw]
