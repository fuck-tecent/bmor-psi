import Conjectures.Cuts.Refute280c13264ade189b489321f9.Integral

/-
Copyright 2026 The Formal Conjectures Authors and Mira Leung.

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/-
Adapted to Mathlib 4.36 and split into modules for the platform.
Source: https://github.com/miraleung/formal-conjectures-proofs/tree/c1c94d8ad5cf4b2b9718d0fc8488249825257322/arxiv-1701-08900-second-moment
Formalization by Mira Leung, following Tohid Atashbar's disproof.
Original disproof and verification: https://hexagonmath.org/abs/2611.01507v1
-/

namespace StableMarketCounterexample

open Filter MeasureTheory Finset
open scoped Topology BigOperators Nat

lemma card_perm_lt_finset {m : ℕ} (u : Fin m) (B : Finset (Fin m)) (hu : u ∉ B) :
    (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
      (fun π ↦ ∀ b ∈ B, π u < π b)).card : ℝ) / (m.factorial : ℝ) =
      1 / (B.card + 1 : ℝ) := by
  classical
  let S : Finset (Fin m) := insert u B
  let F : Fin m → Finset (Equiv.Perm (Fin m)) := fun x ↦
    Finset.univ.filter (fun π ↦ ∀ y ∈ S, y ≠ x → π x < π y)
  have hFu : F u = Finset.univ.filter (fun π ↦ ∀ b ∈ B, π u < π b) := by
    ext π
    simp only [F, S, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h b hb
      exact h b (Or.inr hb) (fun heq ↦ hu (heq ▸ hb))
    · rintro h y (rfl | hb) hne
      · exact (hne rfl).elim
      · exact h y hb
  have hdisj : (S : Set (Fin m)).PairwiseDisjoint F := by
    intro x hx y hy hxy
    show Disjoint (F x) (F y)
    rw [Finset.disjoint_left]
    intro π hπx hπy
    simp only [F, mem_filter, mem_univ, true_and] at hπx hπy
    exact lt_asymm (hπx y hy hxy.symm) (hπy x hx hxy)
  have hcov : S.biUnion F = Finset.univ := by
    ext π
    simp only [mem_biUnion, mem_univ, iff_true]
    have hne : S.Nonempty := ⟨u, mem_insert_self u B⟩
    obtain ⟨x, hxS, hmin⟩ := S.exists_min_image π hne
    refine ⟨x, hxS, ?_⟩
    simp only [F, mem_filter, mem_univ, true_and]
    intro y hyS hyx
    exact lt_of_le_of_ne (hmin y hyS) (fun heq ↦ hyx (π.injective heq).symm)
  have hcard_eq : ∀ x ∈ S, (F x).card = (F u).card := by
    intro x hx
    let sw := Equiv.swap u x
    refine Finset.card_bij (fun π _ ↦ π * sw) ?_ ?_ ?_
    · intro π hπ
      simp only [F, mem_filter, mem_univ, true_and] at hπ ⊢
      intro y hyS hyu
      have hswy : sw y ∈ S := by
        by_cases h1 : y = u
        · exact (hyu h1).elim
        · by_cases h2 : y = x
          · subst h2; simp [sw, S]
          · simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2, hyS]
      have hswne : sw y ≠ x := by
        intro heq
        have : y = u := by
          have := congrArg sw heq
          simpa [sw] using this
        exact hyu this
      simpa [sw, Equiv.Perm.mul_apply] using hπ (sw y) hswy hswne
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro π hπ
      refine ⟨π * sw, ?_, by simp [sw, mul_assoc]⟩
      simp only [F, mem_filter, mem_univ, true_and] at hπ ⊢
      intro y hyS hyx
      have hswy : sw y ∈ S := by
        by_cases h1 : y = u
        · subst h1; simpa [sw] using hx
        · by_cases h2 : y = x
          · exact (hyx h2).elim
          · simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2, hyS]
      have hswne : sw y ≠ u := by
        intro heq
        have : y = x := by
          have := congrArg sw heq
          simpa [sw] using this
        exact hyx this
      simpa [sw, Equiv.Perm.mul_apply] using hπ (sw y) hswy hswne
  have htot : S.card * (F u).card = m.factorial := by
    have h1 := Finset.card_biUnion hdisj
    rw [hcov, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul] at h1
    exact h1.symm
  rw [← hFu]
  have hScard : S.card = B.card + 1 := Finset.card_insert_of_notMem hu
  have htotR : (B.card + 1 : ℝ) * ((F u).card : ℝ) = (m.factorial : ℝ) := by
    have : (B.card + 1) * (F u).card = m.factorial := hScard ▸ htot
    exact_mod_cast this
  have hmne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hbne : (B.card + 1 : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hmne hbne, one_mul, mul_comm, htotR]

lemma card_perm_lt_lt_finset {m : ℕ} {u v : Fin m} (huv : u ≠ v)
    (B : Finset (Fin m)) (hu : u ∉ B) (hv : v ∉ B) :
    (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
      (fun π ↦ π u < π v ∧ ∀ b ∈ B, π v < π b)).card : ℝ) / (m.factorial : ℝ) =
      1 / ((B.card + 1 : ℝ) * (B.card + 2 : ℝ)) := by
  classical
  let S : Finset (Fin m) := insert u (insert v B)
  have huS : u ∈ S := mem_insert_self u _
  have hvS : v ∈ S := mem_insert_of_mem (mem_insert_self v B)
  have hScard : S.card = B.card + 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hv]
    simp [huv, hu]
  let G : Fin m × Fin m → Finset (Equiv.Perm (Fin m)) := fun p ↦
    Finset.univ.filter (fun π ↦ π p.1 < π p.2 ∧ ∀ z ∈ S, z ≠ p.1 → z ≠ p.2 → π p.2 < π z)
  have hGuv : G (u, v) =
      Finset.univ.filter (fun π ↦ π u < π v ∧ ∀ b ∈ B, π v < π b) := by
    ext π
    simp only [G, S, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun b hb ↦ h2 b (Or.inr (Or.inr hb))
        (fun heq ↦ hu (heq ▸ hb)) (fun heq ↦ hv (heq ▸ hb))⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro z (rfl | rfl | hb) hz1 hz2
      · exact (hz1 rfl).elim
      · exact (hz2 rfl).elim
      · exact h2 z hb
  have hdisj : (S.offDiag : Set (Fin m × Fin m)).PairwiseDisjoint G := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_offDiag] at hp hq
    show Disjoint (G p) (G q)
    rw [Finset.disjoint_left]
    intro π hπp hπq
    simp only [G, mem_filter, mem_univ, true_and] at hπp hπq
    have hmin_p : ∀ z ∈ S, z ≠ p.1 → π p.1 < π z := by
      intro z hz hzp1
      by_cases hzp2 : z = p.2
      · exact hzp2 ▸ hπp.1
      · exact hπp.1.trans (hπp.2 z hz hzp1 hzp2)
    have hmin_q : ∀ z ∈ S, z ≠ q.1 → π q.1 < π z := by
      intro z hz hzq1
      by_cases hzq2 : z = q.2
      · exact hzq2 ▸ hπq.1
      · exact hπq.1.trans (hπq.2 z hz hzq1 hzq2)
    have h1 : p.1 = q.1 := by
      by_contra hne
      exact lt_asymm (hmin_p q.1 hq.1 (Ne.symm hne)) (hmin_q p.1 hp.1 hne)
    have h2 : p.2 = q.2 := by
      by_contra hne
      exact lt_asymm (hπp.2 q.2 hq.2.1 (h1 ▸ hq.2.2.symm) (Ne.symm hne))
        (hπq.2 p.2 hp.2.1 (h1 ▸ hp.2.2.symm) hne)
    exact hpq (Prod.ext h1 h2)
  have hcov : S.offDiag.biUnion G = Finset.univ := by
    ext π
    simp only [mem_biUnion, mem_univ, iff_true]
    obtain ⟨x, hxS, hmin1⟩ := S.exists_min_image π ⟨u, huS⟩
    have hne2 : (S.erase x).Nonempty := by
      by_cases hxu : x = u
      · exact ⟨v, mem_erase.mpr ⟨hxu ▸ huv.symm, hvS⟩⟩
      · exact ⟨u, mem_erase.mpr ⟨Ne.symm hxu, huS⟩⟩
    obtain ⟨y, hyE, hmin2⟩ := (S.erase x).exists_min_image π hne2
    have hyS : y ∈ S := mem_of_mem_erase hyE
    have hxy : x ≠ y := (ne_of_mem_erase hyE).symm
    refine ⟨(x, y), Finset.mem_offDiag.mpr ⟨hxS, hyS, hxy⟩, ?_⟩
    simp only [G, mem_filter, mem_univ, true_and]
    refine ⟨lt_of_le_of_ne (hmin1 y hyS) (fun h ↦ hxy (π.injective h)), ?_⟩
    intro z hzS hzx hzy
    exact lt_of_le_of_ne (hmin2 z (mem_erase.mpr ⟨hzx, hzS⟩))
      (fun h ↦ hzy (π.injective h).symm)
  have hcard_eq : ∀ p ∈ S.offDiag, (G p).card = (G (u, v)).card := by
    rintro ⟨x, y⟩ hp
    rw [Finset.mem_offDiag] at hp
    rcases hp with ⟨hxS, hyS, hxy⟩
    let τ₁ := Equiv.swap u x
    let v' := τ₁ v
    have hv'S : v' ∈ S := by
      by_cases h1 : v = u
      · exact (huv h1.symm).elim
      · by_cases h2 : v = x
        · simp [v', τ₁, h2, huS]
        · simp [v', τ₁, Equiv.swap_apply_of_ne_of_ne h1 h2, hvS]
    have hv'x : v' ≠ x := by
      intro h
      have : v = u := τ₁.injective (by simp [v', τ₁, h])
      exact huv this.symm
    let τ₂ := Equiv.swap v' y
    let τ : Equiv.Perm (Fin m) := τ₂ * τ₁
    have hτu : τ u = x := by
      simp [τ, τ₁, τ₂, Equiv.swap_apply_of_ne_of_ne hv'x.symm hxy]
    have hτv : τ v = y := by simp [τ, v', τ₂]
    have hτS : ∀ z, τ z ∈ S ↔ z ∈ S := by
      have h1 : ∀ z, τ₁ z ∈ S ↔ z ∈ S := fun z ↦ by
        by_cases hzu : z = u
        · simp [τ₁, hzu, huS, hxS]
        · by_cases hzx : z = x
          · simp [τ₁, hzx, huS, hxS]
          · simp [τ₁, Equiv.swap_apply_of_ne_of_ne hzu hzx]
      have h2 : ∀ z, τ₂ z ∈ S ↔ z ∈ S := fun z ↦ by
        by_cases hzv : z = v'
        · simp [τ₂, hzv, hv'S, hyS]
        · by_cases hzy : z = y
          · simp [τ₂, hzy, hv'S, hyS]
          · simp [τ₂, Equiv.swap_apply_of_ne_of_ne hzv hzy]
      intro z; exact (h2 (τ₁ z)).trans (h1 z)
    refine Finset.card_bij (fun π _ ↦ π * τ) ?_ ?_ ?_
    · intro π hπ
      simp only [G, mem_filter, mem_univ, true_and] at hπ ⊢
      refine ⟨by simpa [Equiv.Perm.mul_apply, hτu, hτv] using hπ.1, ?_⟩
      intro z hzS hzu hzv
      have h1 : τ z ≠ x := fun h ↦ hzu (τ.injective (h.trans hτu.symm))
      have h2 : τ z ≠ y := fun h ↦ hzv (τ.injective (h.trans hτv.symm))
      simpa [Equiv.Perm.mul_apply, hτv] using hπ.2 (τ z) ((hτS z).mpr hzS) h1 h2
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro π hπ
      refine ⟨π * τ⁻¹, ?_, by simp⟩
      simp only [G, mem_filter, mem_univ, true_and] at hπ ⊢
      have hτiu : τ⁻¹ x = u := by rw [← hτu]; simp
      have hτiv : τ⁻¹ y = v := by rw [← hτv]; simp
      refine ⟨by simpa [Equiv.Perm.mul_apply, hτiu, hτiv] using hπ.1, ?_⟩
      intro z hzS hzx hzy
      have hz'S : τ⁻¹ z ∈ S := (hτS (τ⁻¹ z)).mp (by simpa using hzS)
      have h1 : τ⁻¹ z ≠ u := fun h ↦ hzx (τ⁻¹.injective (h.trans hτiu.symm))
      have h2 : τ⁻¹ z ≠ v := fun h ↦ hzy (τ⁻¹.injective (h.trans hτiv.symm))
      simpa [Equiv.Perm.mul_apply, hτiv] using hπ.2 (τ⁻¹ z) hz'S h1 h2
  have htot : S.offDiag.card * (G (u, v)).card = m.factorial := by
    have h1 := Finset.card_biUnion hdisj
    rw [hcov, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul] at h1
    exact h1.symm
  have hoff : S.offDiag.card = (B.card + 1) * (B.card + 2) := by
    rw [Finset.offDiag_card, hScard]
    have h1 : (B.card + 2) * (B.card + 2) = (B.card + 1) * (B.card + 2) + (B.card + 2) := by ring
    omega
  rw [← hGuv]
  have htotR : ((B.card + 1 : ℝ) * (B.card + 2 : ℝ)) * ((G (u, v)).card : ℝ) =
      (m.factorial : ℝ) := by
    have : (B.card + 1) * (B.card + 2) * (G (u, v)).card = m.factorial := hoff ▸ htot
    exact_mod_cast this
  have hmne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hbne : (B.card + 1 : ℝ) * (B.card + 2 : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hmne hbne, one_mul, mul_comm, htotR]

lemma card_perm_lt_set_eq {n : ℕ} (j : Fin n) (S : Finset (Fin n)) (hj : j ∉ S) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun τ ↦ Finset.univ.filter (fun i ↦ τ i < τ j) = S)).card =
      S.card.factorial * (n - 1 - S.card).factorial := by
  classical
  have hn : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  let k := S.card
  have hSsub : S ⊆ Finset.univ.erase j := fun x hx ↦ mem_erase.mpr ⟨fun h ↦ hj (h ▸ hx), mem_univ x⟩
  have hk_le : k ≤ n - 1 := by
    have := Finset.card_le_card hSsub
    rw [Finset.card_erase_of_mem (mem_univ j), Finset.card_univ, Fintype.card_fin] at this
    exact this
  let F : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) := fun T ↦
    Finset.univ.filter (fun τ ↦ Finset.univ.filter (fun i ↦ τ i < τ j) = T)
  let r : Fin n := ⟨k, by omega⟩
  let R : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun τ ↦ τ j = r)
  have hRcard : n * R.card = n.factorial := by
    let Q : Fin n → Finset (Equiv.Perm (Fin n)) := fun y ↦
      Finset.univ.filter (fun τ ↦ τ j = y)
    have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint Q := by
      intro x _ y _ hxy
      show Disjoint (Q x) (Q y)
      rw [Finset.disjoint_left]
      intro τ h1 h2
      simp only [Q, mem_filter, mem_univ, true_and] at h1 h2
      exact hxy (h1.symm.trans h2)
    have hcov : Finset.univ.biUnion Q = Finset.univ := by
      ext τ; simp [Q]
    have hqeq : ∀ y ∈ (Finset.univ : Finset (Fin n)), (Q y).card = R.card := by
      intro y _
      refine Finset.card_bij (fun τ _ ↦ Equiv.swap y r * τ) ?_ ?_ ?_
      · intro τ hτ
        simp only [Q, R, mem_filter, mem_univ, true_and] at hτ ⊢
        simp [Equiv.Perm.mul_apply, hτ]
      · intro τ₁ _ τ₂ _ h; exact mul_left_cancel h
      · intro τ hτ
        refine ⟨Equiv.swap y r * τ, ?_, by simp [← mul_assoc]⟩
        simp only [Q, R, mem_filter, mem_univ, true_and] at hτ ⊢
        simp [Equiv.Perm.mul_apply, hτ]
    have h1 := Finset.card_biUnion hdisj
    rw [hcov, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Finset.sum_congr rfl hqeq, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  have hRfact : R.card = (n - 1).factorial := by
    have hnf : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ m => exact Nat.factorial_succ m
    rw [hnf] at hRcard
    exact Nat.eq_of_mul_eq_mul_left (by omega) hRcard
  have hcard_lt : ∀ τ : Equiv.Perm (Fin n),
      (Finset.univ.filter (fun i ↦ τ i < τ j)).card = (τ j).val := by
    intro τ
    have hbij : (Finset.univ.filter (fun i ↦ τ i < τ j)).card =
        (Finset.univ.filter (fun y : Fin n ↦ y < τ j)).card := by
      refine Finset.card_bij (fun i _ ↦ τ i) ?_ ?_ ?_
      · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi
      · intro i₁ _ i₂ _ h; exact τ.injective h
      · intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        exact ⟨τ.symm y, by simp [hy], τ.apply_symm_apply y⟩
    rw [hbij]
    have hfin : Finset.univ.filter (fun y : Fin n ↦ y < τ j) = Finset.Iio (τ j) := by
      ext y; simp
    rw [hfin, Fin.card_Iio]
  let P := (Finset.univ.erase j).powersetCard k
  have hPdisj : (P : Set (Finset (Fin n))).PairwiseDisjoint F := by
    intro T₁ _ T₂ _ hne
    show Disjoint (F T₁) (F T₂)
    rw [Finset.disjoint_left]
    intro τ h1 h2
    simp only [F, mem_filter, mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  have hPcov : P.biUnion F = R := by
    ext τ
    simp only [P, F, R, mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨T, ⟨_, hTk⟩, hT⟩
      apply Fin.ext
      rw [← hcard_lt τ, hT, hTk]
    · intro hτj
      refine ⟨Finset.univ.filter (fun i ↦ τ i < τ j), ⟨?_, ?_⟩, rfl⟩
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        exact mem_erase.mpr ⟨fun heq ↦ lt_irrefl _ (heq ▸ hi), mem_univ i⟩
      · rw [hcard_lt τ, hτj]
  have hFeq : ∀ T ∈ P, (F T).card = (F S).card := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hjT : j ∉ T := fun h ↦ (mem_erase.mp (hT.1 h)).1 rfl
    have hcomp_card : (Finset.univ.erase j \ T).card = (Finset.univ.erase j \ S).card := by
      rw [Finset.card_sdiff_of_subset hT.1, Finset.card_sdiff_of_subset hSsub, hT.2]
    let e₁ : {x // x ∈ T} ≃ {x // x ∈ S} :=
      Fintype.equivOfCardEq (by simp [hT.2, k])
    let e₂ : {x // x ∈ Finset.univ.erase j \ T} ≃ {x // x ∈ Finset.univ.erase j \ S} :=
      Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hcomp_card)
    let σfun : Fin n → Fin n := fun x ↦
      if hx : x = j then j
      else if hxT : x ∈ T then (e₁ ⟨x, hxT⟩).val
      else (e₂ ⟨x, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx, mem_univ x⟩, hxT⟩⟩).val
    let σinv : Fin n → Fin n := fun y ↦
      if hy : y = j then j
      else if hyS : y ∈ S then (e₁.symm ⟨y, hyS⟩).val
      else (e₂.symm ⟨y, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hy, mem_univ y⟩, hyS⟩⟩).val
    have hσ_left : Function.LeftInverse σinv σfun := by
      intro x
      by_cases hxj : x = j
      · simp [σfun, σinv, hxj]
      · by_cases hxT : x ∈ T
        · have hm : (e₁ ⟨x, hxT⟩).val ∈ S := (e₁ ⟨x, hxT⟩).property
          have hnej : (e₁ ⟨x, hxT⟩).val ≠ j := fun h ↦ hj (h ▸ hm)
          simp [σfun, σinv, hxj, hxT, hnej, hm]
        · let p : {z // z ∈ Finset.univ.erase j \ T} :=
            ⟨x, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxj, mem_univ x⟩, hxT⟩⟩
          have hm : (e₂ p).val ∈ Finset.univ.erase j \ S := (e₂ p).property
          have hnej : (e₂ p).val ≠ j := (mem_erase.mp (mem_sdiff.mp hm).1).1
          have hnotS : (e₂ p).val ∉ S := (mem_sdiff.mp hm).2
          simp [σfun, σinv, hxj, hxT, hnej, hnotS, p]
    have hσ_right : Function.RightInverse σinv σfun := by
      intro y
      by_cases hyj : y = j
      · simp [σfun, σinv, hyj]
      · by_cases hyS : y ∈ S
        · have hm : (e₁.symm ⟨y, hyS⟩).val ∈ T := (e₁.symm ⟨y, hyS⟩).property
          have hnej : (e₁.symm ⟨y, hyS⟩).val ≠ j := fun h ↦ hjT (h ▸ hm)
          simp [σfun, σinv, hyj, hyS, hnej, hm]
        · let p : {z // z ∈ Finset.univ.erase j \ S} :=
            ⟨y, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyj, mem_univ y⟩, hyS⟩⟩
          have hm : (e₂.symm p).val ∈ Finset.univ.erase j \ T := (e₂.symm p).property
          have hnej : (e₂.symm p).val ≠ j := (mem_erase.mp (mem_sdiff.mp hm).1).1
          have hnotT : (e₂.symm p).val ∉ T := (mem_sdiff.mp hm).2
          simp [σfun, σinv, hyj, hyS, hnej, hnotT, p]
    let σ : Equiv.Perm (Fin n) := ⟨σfun, σinv, hσ_left, hσ_right⟩
    have hσj : σ j = j := by simp [σ, σfun]
    have hσT : ∀ x, σ x ∈ S ↔ x ∈ T := by
      intro x
      by_cases hxj : x = j
      · simp [hxj, hσj, hj, hjT]
      · by_cases hxT : x ∈ T
        · simp [σ, σfun, hxj, hxT, (e₁ ⟨x, hxT⟩).property]
        · let p : {z // z ∈ Finset.univ.erase j \ T} :=
            ⟨x, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxj, mem_univ x⟩, hxT⟩⟩
          have hnotS : (e₂ p).val ∉ S := (mem_sdiff.mp (e₂ p).property).2
          simp [σ, σfun, hxj, hxT, hnotS, p]
    refine Finset.card_bij (fun τ _ ↦ τ * σ⁻¹) ?_ ?_ ?_
    · intro τ hτ
      simp only [F, mem_filter, mem_univ, true_and] at hτ ⊢
      ext y
      have hσij : σ⁻¹ j = j := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hσj.symm
      rw [Finset.mem_filter]
      simp only [mem_univ, true_and, Equiv.Perm.mul_apply, hσij]
      have hmem : σ⁻¹ y ∈ T ↔ y ∈ S := by
        simpa using (hσT (σ⁻¹ y)).symm
      rw [← hmem, ← hτ]
      simp
    · intro τ₁ _ τ₂ _ h; exact mul_right_cancel h
    · intro τ hτ
      refine ⟨τ * σ, ?_, by simp [mul_assoc]⟩
      simp only [F, mem_filter, mem_univ, true_and] at hτ ⊢
      ext x
      simp only [mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply, hσj]
      rw [← hσT x, ← hτ]
      simp
  have htot := Finset.card_biUnion hPdisj
  rw [hPcov, hRfact, Finset.sum_congr rfl hFeq, Finset.sum_const, smul_eq_mul] at htot
  have hPcard : P.card = (n - 1).choose k := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  rw [hPcard] at htot
  have hchoose := Nat.choose_mul_factorial_mul_factorial hk_le
  have hch_pos : 0 < (n - 1).choose k := Nat.choose_pos hk_le
  have hmul : (n - 1).choose k * (F S).card =
      (n - 1).choose k * (k.factorial * (n - 1 - k).factorial) := by
    rw [← htot, ← hchoose, mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left hch_pos hmul

lemma worker_expectation_unmoved {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    (∑ τ : Equiv.Perm (Fin n),
        ∏ i ∈ Finset.univ.erase j, if τ i < τ j then 1 - x i else 1) / (n.factorial : ℝ) =
      ∫ t in (0 : ℝ)..1, ∏ i ∈ Finset.univ.erase j, (1 - x i * t) := by
  classical
  have hprod_eq : ∀ t : ℝ,
      ∏ i ∈ Finset.univ.erase j, (1 - x i * t) =
        ∑ S ∈ (Finset.univ.erase j).powerset,
          (∏ i ∈ S, (1 - x i)) * (t ^ S.card * (1 - t) ^ (n - 1 - S.card)) := by
    intro t
    have h1 : ∀ i ∈ Finset.univ.erase j, 1 - x i * t = t * (1 - x i) + (1 - t) := by
      intro i _; ring
    rw [Finset.prod_congr rfl h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mem_powerset] at hS
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
    have hsdiff : (Finset.univ.erase j \ S).card = n - 1 - S.card := by
      rw [Finset.card_sdiff_of_subset hS, Finset.card_erase_of_mem (mem_univ j),
        Finset.card_univ, Fintype.card_fin]
    rw [hsdiff]; ring
  have hrhs :
      ∫ t in (0 : ℝ)..1, ∏ i ∈ Finset.univ.erase j, (1 - x i * t) =
        ∑ S ∈ (Finset.univ.erase j).powerset,
          (∏ i ∈ S, (1 - x i)) *
            ((S.card.factorial * (n - 1 - S.card).factorial : ℝ) / (n.factorial : ℝ)) := by
    simp_rw [hprod_eq]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [intervalIntegral.integral_const_mul, beta_integral_unit]
      rw [Finset.mem_powerset] at hS
      have hcard_le : S.card ≤ n - 1 := by
        have := Finset.card_le_card hS
        rwa [Finset.card_erase_of_mem (mem_univ j), Finset.card_univ, Fintype.card_fin] at this
      have hn1 : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hadd : S.card + (n - 1 - S.card) + 1 = n := by omega
      rw [hadd]
    · intro S _
      apply Continuous.intervalIntegrable
      fun_prop
  rw [hrhs]
  have hgroup :
      ∑ τ : Equiv.Perm (Fin n),
          ∏ i ∈ Finset.univ.erase j, (if τ i < τ j then 1 - x i else 1) =
        ∑ S ∈ (Finset.univ.erase j).powerset,
          (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun τ ↦ Finset.univ.filter (fun i ↦ τ i < τ j) = S)).card : ℝ) *
            ∏ i ∈ S, (1 - x i) := by
    have hterm : ∀ τ : Equiv.Perm (Fin n),
        ∏ i ∈ Finset.univ.erase j, (if τ i < τ j then 1 - x i else 1) =
          ∏ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (1 - x i) := by
      intro τ
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      congr 1; ext i
      simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ lt_irrefl _ (heq ▸ h), h⟩⟩
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun τ : Equiv.Perm (Fin n) ↦ Finset.univ.filter (fun i ↦ τ i < τ j))
      (t := (Finset.univ.erase j).powerset)]
    · refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_congr rfl (fun τ hτ ↦ by rw [(mem_filter.mp hτ).2]),
        Finset.sum_const, nsmul_eq_mul]
    · intro τ _
      rw [Finset.mem_powerset]
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      exact mem_erase.mpr ⟨fun heq ↦ lt_irrefl _ (heq ▸ hi), mem_univ i⟩
  rw [hgroup, Finset.sum_div]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hjS : j ∉ S := fun h ↦ (mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
  rw [card_perm_lt_set_eq j S hjS]
  push_cast
  ring

lemma worker_expectation_moved {n : ℕ} {u v : Fin n} (huv : u ≠ v) (x : Fin n → ℝ) :
    (∑ τ : Equiv.Perm (Fin n),
        if τ u < τ v then
          ∏ i ∈ (Finset.univ.erase v).erase u, if τ i < τ v then 1 - x i else 1
        else 0) / (n.factorial : ℝ) =
      ∫ t in (0 : ℝ)..1, t * ∏ i ∈ (Finset.univ.erase v).erase u, (1 - x i * t) := by
  classical
  let E : Finset (Fin n) := (Finset.univ.erase v).erase u
  have hu_mem : u ∈ Finset.univ.erase v := mem_erase.mpr ⟨huv, mem_univ u⟩
  have hEcard : E.card = n - 2 := by
    rw [Finset.card_erase_of_mem hu_mem, Finset.card_erase_of_mem (mem_univ v),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hn2 : 2 ≤ n := by
    have : 2 ≤ Fintype.card (Fin n) := by
      have hpair : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
      exact hpair ▸ Finset.card_le_univ _
    simpa using this
  have hprod_eq : ∀ t : ℝ,
      t * ∏ i ∈ E, (1 - x i * t) =
        ∑ S ∈ E.powerset,
          (∏ i ∈ S, (1 - x i)) * (t ^ (S.card + 1) * (1 - t) ^ (n - 2 - S.card)) := by
    intro t
    have h1 : ∀ i ∈ E, 1 - x i * t = t * (1 - x i) + (1 - t) := by
      intro i _; ring
    rw [Finset.prod_congr rfl h1, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mem_powerset] at hS
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
    have hsdiff : (E \ S).card = n - 2 - S.card := by
      rw [Finset.card_sdiff_of_subset hS, hEcard]
    rw [hsdiff, pow_succ]; ring
  have hrhs :
      ∫ t in (0 : ℝ)..1, t * ∏ i ∈ E, (1 - x i * t) =
        ∑ S ∈ E.powerset,
          (∏ i ∈ S, (1 - x i)) *
            (((S.card + 1).factorial * (n - 2 - S.card).factorial : ℝ) / (n.factorial : ℝ)) := by
    simp_rw [hprod_eq]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [intervalIntegral.integral_const_mul, beta_integral_unit]
      rw [Finset.mem_powerset] at hS
      have hcard_le : S.card ≤ n - 2 := hEcard ▸ Finset.card_le_card hS
      have hadd : S.card + 1 + (n - 2 - S.card) + 1 = n := by omega
      rw [hadd]
    · intro S _
      apply Continuous.intervalIntegrable
      fun_prop
  rw [hrhs]
  have hgroup :
      ∑ τ : Equiv.Perm (Fin n),
          (if τ u < τ v then ∏ i ∈ E, (if τ i < τ v then 1 - x i else 1) else 0) =
        ∑ S ∈ E.powerset,
          (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun τ ↦ Finset.univ.filter (fun i ↦ τ i < τ v) = insert u S)).card : ℝ) *
            ∏ i ∈ S, (1 - x i) := by
    rw [← Finset.sum_filter]
    have hterm : ∀ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ u < τ v),
        ∏ i ∈ E, (if τ i < τ v then 1 - x i else 1) =
          ∏ i ∈ (Finset.univ.filter (fun i ↦ τ i < τ v)).erase u, (1 - x i) := by
      intro τ _
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      congr 1; ext i
      simp only [E, mem_filter, mem_erase, mem_univ, and_true, true_and]
      constructor
      · rintro ⟨⟨hiu, _⟩, hlt⟩; exact ⟨hiu, hlt⟩
      · rintro ⟨hiu, hlt⟩
        exact ⟨⟨hiu, fun heq ↦ lt_irrefl _ (heq ▸ hlt)⟩, hlt⟩
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun τ : Equiv.Perm (Fin n) ↦ (Finset.univ.filter (fun i ↦ τ i < τ v)).erase u)
      (t := E.powerset)]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      have huS : u ∉ S := fun h ↦ (mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
      have hfil :
          (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ u < τ v)).filter
            (fun τ ↦ (Finset.univ.filter (fun i ↦ τ i < τ v)).erase u = S) =
          Finset.univ.filter
            (fun τ ↦ Finset.univ.filter (fun i ↦ τ i < τ v) = insert u S) := by
        ext τ
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hlt, herase⟩
          have hu_in : u ∈ Finset.univ.filter (fun i ↦ τ i < τ v) := by simpa using hlt
          rw [← herase, Finset.insert_erase hu_in]
        · intro heq
          have hu_in : u ∈ Finset.univ.filter (fun i ↦ τ i < τ v) := by
            rw [heq]; exact mem_insert_self u S
          refine ⟨by simpa using hu_in, ?_⟩
          rw [heq, Finset.erase_insert huS]
      rw [Finset.sum_congr rfl (fun τ hτ ↦ by rw [(mem_filter.mp hτ).2]),
        Finset.sum_const, nsmul_eq_mul, hfil]
    · intro τ _
      rw [Finset.mem_powerset]
      intro i hi
      simp only [E, mem_erase, mem_filter, mem_univ, true_and, and_true] at hi ⊢
      exact ⟨hi.1, fun heq ↦ lt_irrefl _ (heq ▸ hi.2)⟩
  rw [hgroup, Finset.sum_div]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have huS : u ∉ S := fun h ↦ (mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
  have hvS : v ∉ insert u S := by
    simp only [mem_insert, not_or]
    exact ⟨huv.symm, fun h ↦ (mem_erase.mp (mem_of_mem_erase (Finset.mem_powerset.mp hS h))).1 rfl⟩
  rw [card_perm_lt_set_eq v (insert u S) hvS, Finset.card_insert_of_notMem huS]
  have hsub : n - 1 - (S.card + 1) = n - 2 - S.card := by omega
  rw [hsub]
  push_cast
  ring

/- ### Module 3b: First Moment Integral Identity -/

def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Ioc (0 : ℝ) 1)

lemma integral_unitCube_prod {n : ℕ} (f : Fin n → ℝ → ℝ) :
    ∫ x in unitCube n, ∏ i, f i (x i) = ∏ i, ∫ t in (0 : ℝ)..1, f i t := by
  have hmeas : (volume : Measure (Fin n → ℝ)).restrict (unitCube n) =
      Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 1)) :=
    Measure.restrict_pi_pi (fun _ : Fin n ↦ (volume : Measure ℝ)) _
  rw [hmeas, integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

noncomputable def A0 {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∏ i ∈ Finset.univ.erase j, (1 - x i * t)

noncomputable def A1 {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∫ t in (0 : ℝ)..1, t * ∏ i ∈ Finset.univ.erase j, (1 - x i * t)

noncomputable def integrandJ {n : ℕ} (D : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  (∏ i ∈ D, x i) * (∏ i, (1 - x i)) * (∏ j, if j ∈ D then A1 x j else A0 x j)

noncomputable def Jval {n : ℕ} (D : Finset (Fin n)) : ℝ :=
  ∫ x in unitCube n, integrandJ D x

lemma integrableOn_unitCube_of_continuous {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) : IntegrableOn f (unitCube n) volume := by
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  exact (hf.continuousOn.integrableOn_compact hcomp).mono_set
    (Set.pi_mono (fun _ _ ↦ Set.Ioc_subset_Icc_self))

lemma integral_uniformProfile {n m : ℕ} (f : StableMarriage.Unbalanced.Profile n m → ℝ) :
    ∫ p, f p ∂(StableMarriage.Unbalanced.uniformProfile n m) =
      (∑ p : StableMarriage.Unbalanced.Profile n m, f p) /
        (Fintype.card (StableMarriage.Unbalanced.Profile n m) : ℝ) := by
  have : IsFiniteMeasure (StableMarriage.Unbalanced.uniformProfile n m) := by
    constructor
    rw [StableMarriage.Unbalanced.uniformProfile, Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.card_univ]
    exact ENNReal.div_lt_top (by simp) (by simp)
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  have hreal : ∀ p : StableMarriage.Unbalanced.Profile n m,
      (StableMarriage.Unbalanced.uniformProfile n m).real {p} =
        1 / (Fintype.card (StableMarriage.Unbalanced.Profile n m) : ℝ) := by
    intro p
    rw [Measure.real, StableMarriage.Unbalanced.uniformProfile,
      Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ p)]
    simp only [Finset.card_univ,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  simp_rw [hreal, smul_eq_mul, one_div]
  rw [← Finset.mul_sum, div_eq_inv_mul]

lemma card_profile (n m : ℕ) :
    Fintype.card (StableMarriage.Unbalanced.Profile n m) =
      m.factorial ^ n * n.factorial ^ m := by
  let e : StableMarriage.Unbalanced.Profile n m ≃
      (Fin n → Equiv.Perm (Fin m)) × (Fin m → Equiv.Perm (Fin n)) :=
    { toFun := fun p ↦ (p.firmRank, p.workerRank)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

lemma sum_profile {n m : ℕ} (f : StableMarriage.Unbalanced.Profile n m → ℝ) :
    ∑ p : StableMarriage.Unbalanced.Profile n m, f p =
      ∑ w : Fin m → Equiv.Perm (Fin n), ∑ r : Fin n → Equiv.Perm (Fin m), f ⟨r, w⟩ := by
  let e : (Fin m → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin m)) ≃
      StableMarriage.Unbalanced.Profile n m :=
    { toFun := fun q ↦ ⟨q.2, q.1⟩
      invFun := fun p ↦ (p.workerRank, p.firmRank)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

def M0 (n : ℕ) : StableMarriage.Unbalanced.Matching n (n + 1) :=
  Fin.castSuccEmb

def relabelWorkers {n m : ℕ} (e : Equiv.Perm (Fin m)) :
    StableMarriage.Unbalanced.Profile n m ≃ StableMarriage.Unbalanced.Profile n m where
  toFun p := ⟨fun i ↦ p.firmRank i * e⁻¹, fun j ↦ p.workerRank (e⁻¹ j)⟩
  invFun p := ⟨fun i ↦ p.firmRank i * e, fun j ↦ p.workerRank (e j)⟩
  left_inv p := by cases p; simp [mul_assoc]
  right_inv p := by cases p; simp [mul_assoc]

lemma isStable_relabelWorkers {n m : ℕ} (e : Equiv.Perm (Fin m))
    (p : StableMarriage.Unbalanced.Profile n m) (μ : StableMarriage.Unbalanced.Matching n m) :
    StableMarriage.Unbalanced.IsStable (relabelWorkers e p) (μ.trans e.toEmbedding) ↔
      StableMarriage.Unbalanced.IsStable p μ := by
  constructor
  · intro hs i j hb
    apply hs i (e j)
    refine ⟨fun h ↦ hb.1 (e.injective h), ?_, ?_⟩
    · simpa [relabelWorkers, Equiv.Perm.mul_apply] using hb.2.1
    · intro k hk
      have hkj : μ k = j := e.injective hk
      simpa [relabelWorkers] using hb.2.2 k hkj
  · intro hs i j hb
    apply hs i (e⁻¹ j)
    refine ⟨fun h ↦ hb.1 (by simpa using congrArg e h), ?_, ?_⟩
    · simpa [relabelWorkers, Equiv.Perm.mul_apply] using hb.2.1
    · intro k hk
      have hkj : (μ.trans e.toEmbedding) k = j := by simpa using congrArg e hk
      simpa [relabelWorkers] using hb.2.2 k hkj

lemma exists_perm_comp_M0 {n : ℕ} (μ : StableMarriage.Unbalanced.Matching n (n + 1)) :
    ∃ e : Equiv.Perm (Fin (n + 1)), (M0 n).trans e.toEmbedding = μ := by
  classical
  have hcard_img : (Finset.univ.image μ).card = n := by
    rw [Finset.card_image_of_injective _ μ.injective, Finset.card_univ, Fintype.card_fin]
  have hcompl : (Finset.univ \ Finset.univ.image μ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hcard_img]
    omega
  obtain ⟨u, hu⟩ := hcompl
  have hu_not : ∀ i : Fin n, μ i ≠ u := by
    intro i heq
    have : u ∈ Finset.univ.image μ := mem_image.mpr ⟨i, mem_univ i, heq⟩
    exact (mem_sdiff.mp hu).2 this
  let g : Fin (n + 1) → Fin (n + 1) := Fin.lastCases u μ
  have hg_inj : Function.Injective g := by
    intro a b
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · intro _; rfl
      · intro hab
        simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact (hu_not j hab.symm).elim
    · refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · intro hab
        simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact (hu_not i hab).elim
      · intro hab
        simp only [g, Fin.lastCases_castSucc] at hab
        exact congrArg Fin.castSucc (μ.injective hab)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), ?_⟩
  ext i
  simp [M0, g]

lemma card_matching_succ (n : ℕ) :
    Fintype.card (StableMarriage.Unbalanced.Matching n (n + 1)) = (n + 1).factorial := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have h := Nat.descFactorial_eq_div (n := n + 1) (k := n) (Nat.le_succ n)
  simp only [Nat.add_sub_cancel_left, Nat.factorial_one, Nat.div_one] at h
  exact h

open Classical in
lemma card_stable_eq_M0 {n : ℕ} (μ : StableMarriage.Unbalanced.Matching n (n + 1)) :
    ((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
        (fun p ↦ StableMarriage.Unbalanced.IsStable p μ)).card =
      ((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
        (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n))).card := by
  obtain ⟨e, rfl⟩ := exists_perm_comp_M0 μ
  refine Finset.card_bij (fun p _ ↦ (relabelWorkers e).symm p) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact (isStable_relabelWorkers e ((relabelWorkers e).symm p) (M0 n)).mp (by simpa using hp)
  · intro p₁ _ p₂ _ h; exact (relabelWorkers e).symm.injective h
  · intro p hp
    refine ⟨relabelWorkers e p, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact (isStable_relabelWorkers e p (M0 n)).mpr hp

lemma isStable_M0_iff {n : ℕ} (r : Fin n → Equiv.Perm (Fin (n + 1)))
    (w : Fin (n + 1) → Equiv.Perm (Fin n)) :
    StableMarriage.Unbalanced.IsStable ⟨r, w⟩ (M0 n) ↔
      ∀ i : Fin n, ∀ b ∈ insert (Fin.last n)
        (((Finset.univ.erase i).filter (fun j ↦ w j.castSucc i < w j.castSucc j)).image
          Fin.castSucc),
        r i i.castSucc < r i b := by
  constructor
  · intro hs i b hb
    rcases mem_insert.mp hb with rfl | hb'
    · by_contra hle
      have hlt : r i (Fin.last n) < r i i.castSucc :=
        lt_of_le_of_ne (not_lt.mp hle) (fun heq ↦ Fin.castSucc_ne_last i ((r i).injective heq).symm)
      apply hs i (Fin.last n)
      refine ⟨Fin.castSucc_ne_last i, hlt, ?_⟩
      intro k hk; exact (Fin.castSucc_ne_last k hk).elim
    · rcases mem_image.mp hb' with ⟨j, hj, rfl⟩
      simp only [mem_filter, mem_erase, mem_univ, and_true] at hj
      by_contra hle
      have hlt : r i j.castSucc < r i i.castSucc :=
        lt_of_le_of_ne (not_lt.mp hle)
          (fun heq ↦ hj.1 (Fin.castSucc_injective n ((r i).injective heq)))
      apply hs i j.castSucc
      refine ⟨fun h ↦ hj.1 (Fin.castSucc_injective n h.symm), hlt, ?_⟩
      intro k hk
      have hkj : k = j := Fin.castSucc_injective n hk
      exact hkj ▸ hj.2
  · intro h i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rintro ⟨_, hlt_f, _⟩
      exact lt_asymm hlt_f (h i (Fin.last n) (mem_insert_self _ _))
    · rintro ⟨hne, hlt_f, hlt_w⟩
      have hki : k ≠ i := fun heq ↦ hne (congrArg Fin.castSucc heq.symm)
      have hwk : w k.castSucc i < w k.castSucc k := hlt_w k rfl
      have hmem : k.castSucc ∈ insert (Fin.last n)
          (((Finset.univ.erase i).filter (fun j ↦ w j.castSucc i < w j.castSucc j)).image
            Fin.castSucc) :=
        mem_insert_of_mem (mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_erase.mpr ⟨hki, mem_univ k⟩, hwk⟩,
          rfl⟩)
      exact lt_asymm hlt_f (h i k.castSucc hmem)

open Classical in
lemma prob_isStable_M0 (n : ℕ) :
    (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
        (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n))).card : ℝ) /
        (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) =
      Jval (∅ : Finset (Fin n)) := by
  classical
  have hcard_sum :
      (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
          (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n))).card : ℝ) =
        ∑ p : StableMarriage.Unbalanced.Profile n (n + 1),
          if StableMarriage.Unbalanced.IsStable p (M0 n) then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [hcard_sum, sum_profile, card_profile]
  let B0 : (Fin (n + 1) → Equiv.Perm (Fin n)) → Fin n → Finset (Fin (n + 1)) := fun w i ↦
    insert (Fin.last n)
      (((Finset.univ.erase i).filter (fun j ↦ w j.castSucc i < w j.castSucc j)).image Fin.castSucc)
  have hB0_not : ∀ w i, i.castSucc ∉ B0 w i := by
    intro w i hmem
    rcases mem_insert.mp hmem with hlast | himg
    · exact Fin.castSucc_ne_last i hlast
    · rcases mem_image.mp himg with ⟨j, hj, heq⟩
      exact (mem_erase.mp (mem_filter.mp hj).1).1 (Fin.castSucc_injective n heq)
  have hB0_card : ∀ w i,
      (B0 w i).card =
        1 + ((Finset.univ.erase i).filter (fun j ↦ w j.castSucc i < w j.castSucc j)).card := by
    intro w i
    have hnot : Fin.last n ∉
        ((Finset.univ.erase i).filter (fun j ↦ w j.castSucc i < w j.castSucc j)).image
          Fin.castSucc := by
      intro hmem
      rcases mem_image.mp hmem with ⟨j, _, heq⟩
      exact Fin.castSucc_ne_last j heq
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (Fin.castSucc_injective n), Nat.add_comm]
  have hinner : ∀ w : Fin (n + 1) → Equiv.Perm (Fin n),
      (∑ r : Fin n → Equiv.Perm (Fin (n + 1)),
          if StableMarriage.Unbalanced.IsStable ⟨r, w⟩ (M0 n) then (1 : ℝ) else 0) /
          (((n + 1).factorial : ℝ) ^ n) =
        ∫ x in unitCube n,
          (∏ i : Fin n, (1 - x i)) *
            ∏ j : Fin n, ∏ i ∈ Finset.univ.erase j,
              if w j.castSucc i < w j.castSucc j then 1 - x i else 1 := by
    intro w
    have hfact_r :
        (∑ r : Fin n → Equiv.Perm (Fin (n + 1)),
            if StableMarriage.Unbalanced.IsStable ⟨r, w⟩ (M0 n) then (1 : ℝ) else 0) =
          ∏ i : Fin n,
            (((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
              (fun π ↦ ∀ b ∈ B0 w i, π i.castSucc < π b)).card : ℝ) := by
      have hterm : ∀ r : Fin n → Equiv.Perm (Fin (n + 1)),
          (if StableMarriage.Unbalanced.IsStable ⟨r, w⟩ (M0 n) then (1 : ℝ) else 0) =
            ∏ i : Fin n, if ∀ b ∈ B0 w i, r i i.castSucc < r i b then (1 : ℝ) else 0 := by
        intro r
        by_cases h : StableMarriage.Unbalanced.IsStable { firmRank := r, workerRank := w } (M0 n)
        · rw [ite_eq_left h]
          rw [isStable_M0_iff] at h
          exact (Finset.prod_eq_one fun i _ ↦ ite_eq_left (h i)).symm
        · rw [ite_eq_right h]
          rw [isStable_M0_iff] at h
          push Not at h
          rcases h with ⟨i, b, hb, hlt⟩
          symm
          exact Finset.prod_eq_zero (mem_univ i)
            (by rw [ite_eq_right]; push Not; exact ⟨b, hb, hlt⟩)
      simp_rw [hterm]
      symm
      have hcard_i : ∀ i : Fin n,
          (((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
              (fun π ↦ ∀ b ∈ B0 w i, π i.castSucc < π b)).card : ℝ) =
            ∑ π : Equiv.Perm (Fin (n + 1)),
              if ∀ b ∈ B0 w i, π i.castSucc < π b then (1 : ℝ) else 0 :=
        fun i ↦ by simp [Finset.sum_boole]
      simp_rw [hcard_i]
      exact Fintype.prod_sum _
    rw [hfact_r]
    have hpow : (((n + 1).factorial : ℝ) ^ n) = ∏ _i : Fin n, ((n + 1).factorial : ℝ) := by
      simp
    rw [hpow, ← Finset.prod_div_distrib]
    have hstep :
        ∏ i : Fin n,
            (((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
              (fun π ↦ ∀ b ∈ B0 w i, π i.castSucc < π b)).card : ℝ) /
              ((n + 1).factorial : ℝ) =
          ∏ i : Fin n, ∫ t in (0 : ℝ)..1, (1 - t) ^ (B0 w i).card := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [card_perm_lt_finset i.castSucc (B0 w i) (hB0_not w i), integral_one_sub_pow]
    rw [hstep, ← integral_unitCube_prod (fun i t ↦ (1 - t) ^ (B0 w i).card)]
    congr 1; ext x
    have hpow_i : ∀ i : Fin n,
        (1 - x i) ^ (B0 w i).card =
          (1 - x i) * ∏ j ∈ Finset.univ.erase i,
            if w j.castSucc i < w j.castSucc j then 1 - x i else 1 := by
      intro i
      rw [hB0_card w i, pow_add, pow_one, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
    simp_rw [hpow_i]
    rw [Finset.prod_mul_distrib]
    congr 1
    have hswap :
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
            if w j.castSucc i < w j.castSucc j then 1 - x i else 1) =
          ∏ j : Fin n, ∏ i ∈ Finset.univ.erase j,
            if w j.castSucc i < w j.castSucc j then 1 - x i else 1 := by
      have h1 : ∀ i : Fin n,
          (∏ j ∈ Finset.univ.erase i, if w j.castSucc i < w j.castSucc j then 1 - x i else 1) =
            ∏ j : Fin n, if i ≠ j then
              (if w j.castSucc i < w j.castSucc j then 1 - x i else 1) else 1 := by
        intro i
        symm
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
        ext j; simp [ne_comm]
      have h2 : ∀ j : Fin n,
          (∏ i ∈ Finset.univ.erase j, if w j.castSucc i < w j.castSucc j then 1 - x i else 1) =
            ∏ i : Fin n, if i ≠ j then
              (if w j.castSucc i < w j.castSucc j then 1 - x i else 1) else 1 := by
        intro j
        symm
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
        ext i; simp
      simp_rw [h1, h2]
      exact Finset.prod_comm
    exact hswap
  have hcast :
      (((n + 1).factorial ^ n * n.factorial ^ (n + 1) : ℕ) : ℝ) =
        (((n + 1).factorial : ℝ) ^ n) * ((n.factorial : ℝ) ^ (n + 1)) := by
    push_cast; rfl
  rw [hcast, ← div_div, Finset.sum_div]
  simp_rw [hinner]
  rw [← integral_finsetSum]
  · rw [← integral_div]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x _ ↦ ?_
    simp only [integrandJ, Finset.prod_empty, one_mul, Finset.notMem_empty, ↓reduceIte]
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    have hsplit :
        (∏ j : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
            Fin.lastCases (1 : ℝ)
              (fun k ↦ ∏ i ∈ Finset.univ.erase k, if τ i < τ k then 1 - x i else 1) j) =
          (∑ w : Fin (n + 1) → Equiv.Perm (Fin n),
            ∏ j : Fin n, ∏ i ∈ Finset.univ.erase j,
              if w j.castSucc i < w j.castSucc j then 1 - x i else 1) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Fin.prod_univ_castSucc]
      simp
    rw [← hsplit, Fin.prod_univ_castSucc]
    have hlast : (∑ _τ : Equiv.Perm (Fin n), (1 : ℝ)) = (n.factorial : ℝ) := by
      simp [Fintype.card_perm]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, hlast, pow_succ]
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [mul_div_mul_right _ _ hnf]
    have hpow_n : ((n.factorial : ℝ) ^ n) = ∏ _k : Fin n, (n.factorial : ℝ) := by simp
    rw [hpow_n, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact worker_expectation_unmoved k x
  · intro w _
    refine integrableOn_unitCube_of_continuous ?_
    have hfirst : Continuous (fun x : Fin n → ℝ ↦ ∏ i : Fin n, (1 - x i)) :=
      continuous_finsetProd Finset.univ fun i _ ↦
        (continuous_const.sub (continuous_apply i) :
          Continuous (fun x : Fin n → ℝ ↦ 1 - x i))
    refine hfirst.mul ?_
    refine continuous_finsetProd _ fun j _ ↦ continuous_finsetProd _ fun i _ ↦ ?_
    split_ifs
    · exact continuous_const.sub (continuous_apply i)
    · exact continuous_const

lemma expectedNumStableMatchings_eq_Jval (n : ℕ) :
    StableMarriage.Unbalanced.expectedNumStableMatchings n (n + 1) =
      ((n + 1).factorial : ℝ) * Jval (∅ : Finset (Fin n)) := by
  classical
  rw [StableMarriage.Unbalanced.expectedNumStableMatchings, integral_uniformProfile]
  have hsum :
      ∑ p : StableMarriage.Unbalanced.Profile n (n + 1),
          (StableMarriage.Unbalanced.numStableMatchings p : ℝ) =
        ∑ μ : StableMarriage.Unbalanced.Matching n (n + 1),
          (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
            (fun p ↦ StableMarriage.Unbalanced.IsStable p μ)).card : ℝ) := by
    have hnum : ∀ p : StableMarriage.Unbalanced.Profile n (n + 1),
        (StableMarriage.Unbalanced.numStableMatchings p : ℝ) =
          ∑ μ : StableMarriage.Unbalanced.Matching n (n + 1),
            if StableMarriage.Unbalanced.IsStable p μ then (1 : ℝ) else 0 := by
      intro p
      simp only [StableMarriage.Unbalanced.numStableMatchings, Fintype.card_subtype,
        Finset.sum_boole]
    simp_rw [hnum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp [Finset.sum_boole]
  rw [hsum]
  have hconst : ∀ μ ∈ (Finset.univ : Finset (StableMarriage.Unbalanced.Matching n (n + 1))),
      (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
          (fun p ↦ StableMarriage.Unbalanced.IsStable p μ)).card : ℝ) =
        (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
          (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n))).card : ℝ) := by
    intro μ _; exact_mod_cast card_stable_eq_M0 μ
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    card_matching_succ, mul_div_assoc, prob_isStable_M0]

end StableMarketCounterexample
