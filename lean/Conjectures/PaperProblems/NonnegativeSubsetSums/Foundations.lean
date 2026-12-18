import Mathlib
/-!
# Proof of the Manickam-Miklos-Singhi Conjecture (1988)

Public formalization of the Manickam-Miklos-Singhi conjecture for all `n >= 4k, k >= 1`.

Prior work:
* N. Manickam and D. Miklos (1988), On the number of nonnegative subsums
  of a nonnegative sum, Colloq. Math. Soc. Janos Bolyai 52, 385-392.
* N. Manickam and N. M. Singhi (1988), First distribution invariants and EKR theorems,
  J. Combin. Theory Ser. A 48, 91-103.
* L. Fan and Y. Chen (2026), A proof of the Manickam-Miklos-Singhi conjecture,
  arXiv:2611.41040v1.

This formalization follows the spectral-averaging and moment-exchange framework of
Fan and Chen (2026), extended self-containedly to `k in {2, 3, 4, 5, 6}` via a
strengthened Lemma 2.2 bound, polynomial Holder / concave quadratic certificates,
and a two-box exact Bernstein certificate for Lemma A.1.
-/

/- Adapted from the Apache-2.0 formalization by ChimdinduDenalexOrakwue.
https://lefttosolve.com/p/ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture -/

namespace MMSProof

open Finset BigOperators

/- ### Section 1: Basic definitions, symmetry, divisible case, reduction, k = 1, 2 -/

/-- Sum of weights `x` on a subset `S`. -/
noncomputable def ssum {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, x i

/-- Family of `k`-element subsets of `Fin n`. -/
def kSets (n k : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powersetCard k

/-- Family of `k`-element subsets with nonnegative sum. -/
noncomputable def nonnegSets {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : Finset (Finset (Fin n)) :=
  (kSets n k).filter (fun S => 0 ≤ ssum x S)

lemma card_kSets (n k : ℕ) : (kSets n k).card = n.choose k := by
  simp [kSets, Finset.card_powersetCard, Fintype.card_fin]

lemma ssum_map_equiv {n : ℕ} (x : Fin n → ℝ) (e : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    ssum (x ∘ e) S = ssum x (S.map e.toEmbedding) := by
  simp [ssum, Finset.sum_map]

lemma nonnegSets_card_comp_equiv {n k : ℕ} (x : Fin n → ℝ) (e : Fin n ≃ Fin n) :
    (nonnegSets (x ∘ e) k).card = (nonnegSets x k).card := by
  refine Finset.card_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    refine ⟨⟨Finset.subset_univ _, by simp [hS.1.2]⟩, ?_⟩
    simpa [ssum_map_equiv] using hS.2
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective e.toEmbedding h
  · intro T hT
    simp only [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hT
    refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
    · simp only [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by simp [hT.1.2]⟩, ?_⟩
      have hss : ssum (x ∘ e) (T.map e.symm.toEmbedding) = ssum x T := by
        simp [ssum, Finset.sum_map]
      rw [hss]
      exact hT.2
    · ext i
      simp

lemma exists_antitone_perm {n : ℕ} (x : Fin n → ℝ) :
    ∃ e : Fin n ≃ Fin n, Antitone (x ∘ e) := by
  refine ⟨Tuple.sort (fun i => -x i), ?_⟩
  intro i j hij
  have h := Tuple.monotone_sort (fun i => -x i) hij
  simp only [Function.comp_apply] at h ⊢
  linarith

/-- Any two `k`-element subsets of `Fin n` are mapped to each other by a permutation. -/
lemma exists_perm_map_eq {n k : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = k) (hT : T.card = k) :
    ∃ σ : Equiv.Perm (Fin n), S.map σ.toEmbedding = T := by
  have h1 : Fintype.card S = Fintype.card T := by simp [hS, hT]
  have h2 : Fintype.card (Sᶜ : Finset (Fin n)) = Fintype.card (Tᶜ : Finset (Fin n)) := by
    simp [hS, hT]
  obtain ⟨e1⟩ := Fintype.truncEquivOfCardEq h1
  obtain ⟨e2⟩ := Fintype.truncEquivOfCardEq h2
  classical
  let σfun : Fin n → Fin n := fun i =>
    if hi : i ∈ S then (e1 ⟨i, hi⟩).1 else (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1
  let σinv : Fin n → Fin n := fun j =>
    if hj : j ∈ T then (e1.symm ⟨j, hj⟩).1 else (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
  have hleft : Function.LeftInverse σinv σfun := by
    intro i
    by_cases hi : i ∈ S
    · have hmem : (e1 ⟨i, hi⟩).1 ∈ T := (e1 ⟨i, hi⟩).2
      simp [σfun, σinv, hi, hmem]
    · have hmem : (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ T :=
        Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2
      simp [σfun, σinv, hi, hmem]
  have hright : Function.RightInverse σinv σfun := by
    intro j
    by_cases hj : j ∈ T
    · have hmem : (e1.symm ⟨j, hj⟩).1 ∈ S := (e1.symm ⟨j, hj⟩).2
      simp [σfun, σinv, hj, hmem]
    · have hmem : (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ S :=
        Finset.mem_compl.mp (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
      simp [σfun, σinv, hj, hmem]
  refine ⟨⟨σfun, σinv, hleft, hright⟩, ?_⟩
  ext j
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp [σfun, hi]
  · intro hj
    refine ⟨(e1.symm ⟨j, hj⟩).1, (e1.symm ⟨j, hj⟩).2, ?_⟩
    simp [σfun, (e1.symm ⟨j, hj⟩).2]

/-- Divisible case (Lemma 4.1): if `k ∣ n` and `∑ x ≥ 0`, then `C(n-1, k-1) ≤ |G|`. -/
lemma mms_of_dvd {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hdvd : k ∣ n)
    (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i) :
    (n - 1).choose (k - 1) ≤ (nonnegSets x k).card := by
  classical
  obtain ⟨m, rfl⟩ := hdvd
  have hm : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    subst this
    omega
  let blk (π : Equiv.Perm (Fin (k * m))) (j : Fin m) : Finset (Fin (k * m)) :=
    (univ : Finset (Fin k)).image (fun r => π ⟨j.val * k + r.val, by
      have hj := j.isLt
      have hr := r.isLt
      nlinarith⟩)
  have hblk_card : ∀ π j, (blk π j).card = k := by
    intro π j
    rw [Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ h
      have h' := π.injective h
      have hv : j.val * k + r₁.val = j.val * k + r₂.val := congrArg Fin.val h'
      exact Fin.ext (by omega)
  have hblk_mem : ∀ π j, blk π j ∈ kSets (k * m) k := by
    intro π j
    simp [kSets, Finset.mem_powersetCard, hblk_card]
  have hblk_disj : ∀ π, Pairwise (fun j₁ j₂ : Fin m => Disjoint (blk π j₁) (blk π j₂)) := by
    intro π j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [blk, Finset.mem_image, Finset.mem_univ, true_and] at ha₁ ha₂
    obtain ⟨r₁, rfl⟩ := ha₁
    obtain ⟨r₂, hr₂⟩ := ha₂
    have hv : j₂.val * k + r₂.val = j₁.val * k + r₁.val := congrArg Fin.val (π.injective hr₂)
    have hr₁ := r₁.isLt
    have hr₂' := r₂.isLt
    have hj : j₂.val = j₁.val := by nlinarith
    exact hne (Fin.ext hj.symm)
  have hblk_union : ∀ π, (univ : Finset (Fin m)).biUnion (blk π) = univ := by
    intro π
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, blk, Finset.mem_image, iff_true]
    let p := π.symm a
    have hp := p.isLt
    refine ⟨⟨p.val / k, Nat.div_lt_of_lt_mul (by linarith)⟩, ⟨p.val % k, Nat.mod_lt _ (by omega)⟩, ?_⟩
    have heq : (⟨p.val / k * k + p.val % k, by
        have := Nat.div_add_mod' p.val k; omega⟩ : Fin (k * m)) = p := by
      ext
      have := Nat.div_add_mod' p.val k
      omega
    rw [heq]
    simp [p]
  have hex_good : ∀ π : Equiv.Perm (Fin (k * m)), ∃ j : Fin m, blk π j ∈ nonnegSets x k := by
    intro π
    by_contra hall
    push Not at hall
    have hneg : ∀ j : Fin m, ssum x (blk π j) < 0 := by
      intro j
      have hnj := hall j
      simp only [nonnegSets, Finset.mem_filter, hblk_mem π j, true_and, not_le] at hnj
      exact hnj
    have hsum_neg : ∑ j : Fin m, ssum x (blk π j) < 0 := by
      apply Finset.sum_neg (fun j _ => hneg j)
      have : NeZero m := ⟨by omega⟩
      exact Finset.univ_nonempty
    have hsum_eq : ∑ j : Fin m, ssum x (blk π j) = ∑ i, x i := by
      simp only [ssum]
      rw [← Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hblk_disj π hne), hblk_union π]
    linarith
  let fiber (j : Fin m) (S : Finset (Fin (k * m))) : Finset (Equiv.Perm (Fin (k * m))) :=
    univ.filter (fun π => blk π j = S)
  have hfiber_eq : ∀ j (S T : Finset (Fin (k * m))),
      S ∈ kSets (k * m) k → T ∈ kSets (k * m) k → (fiber j S).card = (fiber j T).card := by
    intro j S T hS hT
    simp only [kSets, Finset.mem_powersetCard] at hS hT
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq hS.2 hT.2
    refine Finset.card_bij (fun π _ => σ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rw [← hσ, ← hπ]
      ext a
      simp only [blk, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨π _, ⟨r, rfl⟩, rfl⟩
      · rintro ⟨b, ⟨r, rfl⟩, rfl⟩
        exact ⟨r, rfl⟩
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro π hπ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      refine ⟨σ⁻¹ * π, ?_, by simp⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmap : (blk (σ⁻¹ * π) j).map σ.toEmbedding = T := by
        rw [← hπ]
        ext a
        simp only [blk, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
          Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
        constructor
        · rintro ⟨b, ⟨r, rfl⟩, rfl⟩
          exact ⟨r, by simp⟩
        · rintro ⟨r, rfl⟩
          exact ⟨(σ⁻¹) (π _), ⟨r, rfl⟩, by simp⟩
      exact Finset.map_injective σ.toEmbedding (hmap.trans hσ.symm)
  let j0 : Fin m := ⟨0, by omega⟩
  let S0 : Finset (Fin (k * m)) := blk 1 j0
  have hS0 : S0 ∈ kSets (k * m) k := hblk_mem 1 j0
  have hfiber_sum : ∀ j : Fin m,
      Fintype.card (Equiv.Perm (Fin (k * m))) = (k * m).choose k * (fiber j S0).card := by
    intro j
    calc Fintype.card (Equiv.Perm (Fin (k * m)))
        = (univ : Finset (Equiv.Perm (Fin (k * m)))).card := rfl
      _ = ∑ S ∈ kSets (k * m) k, (fiber j S).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext π
            simp only [Finset.mem_univ, Finset.mem_biUnion, fiber, Finset.mem_filter, true_and,
              true_iff]
            exact ⟨blk π j, hblk_mem π j, rfl⟩
          · intro S₁ _ S₂ _ hne
            change Disjoint (fiber j S₁) (fiber j S₂)
            rw [Finset.disjoint_left]
            intro π h₁ h₂
            simp only [fiber, Finset.mem_filter] at h₁ h₂
            exact hne (h₁.2.symm.trans h₂.2)
      _ = ∑ _S ∈ kSets (k * m) k, (fiber j S0).card := by
          refine Finset.sum_congr rfl (fun S hS => hfiber_eq j S S0 hS hS0)
      _ = (kSets (k * m) k).card * (fiber j S0).card := by simp
      _ = (k * m).choose k * (fiber j S0).card := by rw [card_kSets]
  have hcount_lb : Fintype.card (Equiv.Perm (Fin (k * m))) ≤
      ∑ j : Fin m, ∑ S ∈ nonnegSets x k, (fiber j S).card := by
    calc Fintype.card (Equiv.Perm (Fin (k * m)))
        = ∑ _π : Equiv.Perm (Fin (k * m)), 1 := by simp
      _ ≤ ∑ π : Equiv.Perm (Fin (k * m)),
            ∑ j : Fin m, if blk π j ∈ nonnegSets x k then 1 else 0 := by
          refine Finset.sum_le_sum (fun π _ => ?_)
          obtain ⟨j, hj⟩ := hex_good π
          calc 1 = (if blk π j ∈ nonnegSets x k then 1 else 0) := by simp [hj]
            _ ≤ ∑ j' : Fin m, if blk π j' ∈ nonnegSets x k then 1 else 0 :=
                Finset.single_le_sum (f := fun j' => if blk π j' ∈ nonnegSets x k then 1 else 0)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ = ∑ j : Fin m, ∑ π : Equiv.Perm (Fin (k * m)),
            if blk π j ∈ nonnegSets x k then 1 else 0 := Finset.sum_comm
      _ = ∑ j : Fin m, ∑ S ∈ nonnegSets x k, (fiber j S).card := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp only [fiber, Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun π _ => ?_)
          by_cases hmem : blk π j ∈ nonnegSets x k
          · rw [if_pos hmem, Finset.sum_eq_single (blk π j)]
            · simp
            · intro S _ hne; simp [hne.symm]
            · intro habs; exact absurd hmem habs
          · rw [if_neg hmem]
            symm
            refine Finset.sum_eq_zero (fun S hS => ?_)
            have hne : blk π j ≠ S := fun h => hmem (h ▸ hS)
            simp [hne]
  have hcount_eq : ∑ j : Fin m, ∑ S ∈ nonnegSets x k, (fiber j S).card =
      ∑ j : Fin m, (nonnegSets x k).card * (fiber j S0).card := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    calc ∑ S ∈ nonnegSets x k, (fiber j S).card
        = ∑ _S ∈ nonnegSets x k, (fiber j S0).card := by
            refine Finset.sum_congr rfl (fun S hS => ?_)
            exact hfiber_eq j S S0 (Finset.mem_filter.mp hS).1 hS0
      _ = (nonnegSets x k).card * (fiber j S0).card := by simp
  rw [hcount_eq] at hcount_lb
  have hmul : (k * m).choose k * Fintype.card (Equiv.Perm (Fin (k * m))) ≤
      m * (nonnegSets x k).card * Fintype.card (Equiv.Perm (Fin (k * m))) := by
    calc (k * m).choose k * Fintype.card (Equiv.Perm (Fin (k * m)))
        ≤ (k * m).choose k * ∑ j : Fin m, (nonnegSets x k).card * (fiber j S0).card :=
          Nat.mul_le_mul_left _ hcount_lb
      _ = ∑ j : Fin m, (nonnegSets x k).card * ((k * m).choose k * (fiber j S0).card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = ∑ _j : Fin m, (nonnegSets x k).card * Fintype.card (Equiv.Perm (Fin (k * m))) := by
          refine Finset.sum_congr rfl (fun j _ => by rw [← hfiber_sum j])
      _ = m * (nonnegSets x k).card * Fintype.card (Equiv.Perm (Fin (k * m))) := by
          simp [mul_assoc]
  have hperm_pos : 0 < Fintype.card (Equiv.Perm (Fin (k * m))) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.factorial_pos _
  have hchoose_le : (k * m).choose k ≤ m * (nonnegSets x k).card :=
    Nat.le_of_mul_le_mul_right hmul hperm_pos
  have hid : (k * m) * (k * m - 1).choose (k - 1) = k * (k * m).choose k := by
    have := Nat.add_one_mul_choose_eq (k * m - 1) (k - 1)
    have h1 : k * m - 1 + 1 = k * m := by omega
    have h2 : k - 1 + 1 = k := by omega
    rw [h1, h2] at this
    linarith
  have hfin : (k * m) * (k * m - 1).choose (k - 1) ≤ (k * m) * (nonnegSets x k).card := by
    calc (k * m) * (k * m - 1).choose (k - 1)
        = k * (k * m).choose k := hid
      _ ≤ k * (m * (nonnegSets x k).card) := Nat.mul_le_mul_left k hchoose_le
      _ = (k * m) * (nonnegSets x k).card := by ring
  exact Nat.le_of_mul_le_mul_left hfin (by omega)

/-- Disjoint-pair reduction (`n - k → n`): if every `(n-k)`-weight list with nonnegative sum has
at least `C(n - k - 1, k - 1)` nonnegative `k`-sums, then the same holds for `n` weights. -/
lemma mms_step_sub {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (hprev : ∀ y : Fin (n - k) → ℝ, 0 ≤ ∑ i, y i →
      (n - k - 1).choose (k - 1) ≤ (nonnegSets y k).card)
    (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i) :
    (n - 1).choose (k - 1) ≤ (nonnegSets x k).card := by
  classical
  let negSets := (kSets n k).filter (fun S => ssum x S < 0)
  have hpart : (nonnegSets x k).card + negSets.card = n.choose k := by
    have h1 : nonnegSets x k ∪ negSets = kSets n k := by
      ext S
      simp only [Finset.mem_union, nonnegSets, negSets, Finset.mem_filter]
      constructor
      · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
      · intro hS
        rcases le_or_gt 0 (ssum x S) with h | h
        · exact Or.inl ⟨hS, h⟩
        · exact Or.inr ⟨hS, h⟩
    have h2 : Disjoint (nonnegSets x k) negSets := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      simp only [nonnegSets, negSets, Finset.mem_filter] at h1 h2
      linarith
    rw [← Finset.card_union_of_disjoint h2, h1, card_kSets]
  have hlb : negSets.card * (n - k - 1).choose (k - 1) ≤
      ∑ U ∈ negSets, ((nonnegSets x k).filter (fun V => Disjoint U V)).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun U hU => ?_)
    simp only [negSets, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hU
    have hUc_card : (Uᶜ : Finset (Fin n)).card = n - k := by
      rw [Finset.card_compl, Fintype.card_fin, hU.1.2]
    have hcard_eq : Fintype.card (Fin (n - k)) = Fintype.card (Uᶜ : Finset (Fin n)) := by
      simp [hU.1.2]
    obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard_eq
    let y : Fin (n - k) → ℝ := fun i => x (e i).1
    have hy_sum : 0 ≤ ∑ i, y i := by
      have h1 : ∑ i : Fin (n - k), x (e i).1 = ∑ j ∈ (Uᶜ : Finset (Fin n)), x j := by
        rw [← Finset.sum_attach (Uᶜ : Finset (Fin n))]
        exact Fintype.sum_equiv e (fun i => x (e i).1) (fun j => x j.1) (fun _ => rfl)
      have h2 : ∑ j ∈ U, x j + ∑ j ∈ (Uᶜ : Finset (Fin n)), x j = ∑ j, x j :=
        Finset.sum_add_sum_compl U x
      have hneg : ∑ j ∈ U, x j < 0 := hU.2
      linarith
    have hstep := hprev y hy_sum
    refine hstep.trans ?_
    refine Finset.card_le_card_of_injOn (fun A => A.image (fun i => (e i).1)) ?_ ?_
    · intro A hA
      rw [Finset.mem_coe] at hA ⊢
      simp only [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
      have hinj : Function.Injective (fun i : Fin (n - k) => (e i).1) :=
        Subtype.val_injective.comp e.injective
      refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ hinj, hA.1.2]
      · simp only [ssum] at hA ⊢
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        exact hA.2
      · rw [Finset.disjoint_right]
        intro a ha
        simp only [Finset.mem_image] at ha
        obtain ⟨i, _, rfl⟩ := ha
        exact Finset.mem_compl.mp (e i).2
    · intro A₁ _ A₂ _ h
      have hinj : Function.Injective (fun i : Fin (n - k) => (e i).1) :=
        Subtype.val_injective.comp e.injective
      exact Finset.image_injective hinj h
  have hub : ∑ U ∈ negSets, ((nonnegSets x k).filter (fun V => Disjoint U V)).card ≤
      (nonnegSets x k).card * (n - k).choose k := by
    calc ∑ U ∈ negSets, ((nonnegSets x k).filter (fun V => Disjoint U V)).card
        = ∑ U ∈ negSets, ∑ V ∈ nonnegSets x k, if Disjoint U V then 1 else 0 := by
            simp only [Finset.card_filter]
      _ = ∑ V ∈ nonnegSets x k, ∑ U ∈ negSets, if Disjoint U V then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ V ∈ nonnegSets x k, (n - k).choose k := by
          refine Finset.sum_le_sum (fun V hV => ?_)
          simp only [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hV
          rw [← Finset.card_filter]
          have hsub : negSets.filter (fun U => Disjoint U V) ⊆ (Vᶜ : Finset (Fin n)).powersetCard k := by
            intro U hU
            simp only [negSets, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
            refine ⟨?_, hU.1.1.2⟩
            intro a ha
            exact Finset.mem_compl.mpr (Finset.disjoint_left.mp hU.2 ha)
          calc (negSets.filter (fun U => Disjoint U V)).card
              ≤ ((Vᶜ : Finset (Fin n)).powersetCard k).card := Finset.card_le_card hsub
            _ = (Vᶜ : Finset (Fin n)).card.choose k := Finset.card_powersetCard _ _
            _ = (n - k).choose k := by rw [Finset.card_compl, Fintype.card_fin, hV.1.2]
      _ = (nonnegSets x k).card * (n - k).choose k := by simp
  have hcomb : negSets.card * (n - k - 1).choose (k - 1) ≤ (nonnegSets x k).card * (n - k).choose k :=
    hlb.trans hub
  have hid1 : (n - k) * (n - k - 1).choose (k - 1) = k * (n - k).choose k := by
    have := Nat.add_one_mul_choose_eq (n - k - 1) (k - 1)
    have h1 : n - k - 1 + 1 = n - k := by omega
    have h2 : k - 1 + 1 = k := by omega
    rw [h1, h2] at this
    linarith
  have hid2 : n * (n - 1).choose (k - 1) = k * n.choose k := by
    have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    have h1 : n - 1 + 1 = n := by omega
    have h2 : k - 1 + 1 = k := by omega
    rw [h1, h2] at this
    linarith
  have hpos : 0 < (n - k - 1).choose (k - 1) :=
    Nat.choose_pos (by omega)
  have hmul : k * negSets.card * (n - k - 1).choose (k - 1) ≤
      (n - k) * (nonnegSets x k).card * (n - k - 1).choose (k - 1) := by
    calc k * negSets.card * (n - k - 1).choose (k - 1)
        = k * (negSets.card * (n - k - 1).choose (k - 1)) := by ring
      _ ≤ k * ((nonnegSets x k).card * (n - k).choose k) := Nat.mul_le_mul_left k hcomb
      _ = (nonnegSets x k).card * (k * (n - k).choose k) := by ring
      _ = (nonnegSets x k).card * ((n - k) * (n - k - 1).choose (k - 1)) := by rw [hid1]
      _ = (n - k) * (nonnegSets x k).card * (n - k - 1).choose (k - 1) := by ring
  have hlin : k * negSets.card ≤ (n - k) * (nonnegSets x k).card :=
    Nat.le_of_mul_le_mul_right hmul hpos
  have hfinal : n * (n - 1).choose (k - 1) ≤ n * (nonnegSets x k).card := by
    calc n * (n - 1).choose (k - 1)
        = k * n.choose k := hid2
      _ = k * ((nonnegSets x k).card + negSets.card) := by rw [hpart]
      _ = k * (nonnegSets x k).card + k * negSets.card := by ring
      _ ≤ k * (nonnegSets x k).card + (n - k) * (nonnegSets x k).card := Nat.add_le_add_left hlin _
      _ = (k + (n - k)) * (nonnegSets x k).card := by ring
      _ = n * (nonnegSets x k).card := by rw [Nat.add_sub_of_le (by omega)]
  exact Nat.le_of_mul_le_mul_left hfinal (by omega)

/-- Case `k = 1`. -/
lemma mms_k1 {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i) :
    (n - 1).choose 0 ≤ (nonnegSets x 1).card := by
  rw [Nat.choose_zero_right]
  have hne : (univ : Finset (Fin n)).Nonempty := by
    have : NeZero n := ⟨by omega⟩
    exact Finset.univ_nonempty
  obtain ⟨i, hi⟩ : ∃ i, 0 ≤ x i := by
    by_contra h
    push Not at h
    have := Finset.sum_neg (fun i _ => h i) hne
    linarith
  refine Finset.card_pos.mpr ⟨{i}, ?_⟩
  rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨⟨Finset.subset_univ _, Finset.card_singleton i⟩, by simpa [ssum] using hi⟩

/-- Elementary direct proof for `k = 2` and `n ≥ 6`. -/
lemma mms_k2 {n : ℕ} (hn : 6 ≤ n) (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i) :
    (n - 1).choose 1 ≤ (nonnegSets x 2).card := by
  rw [Nat.choose_one_right]
  obtain ⟨e, he⟩ := exists_antitone_perm x
  rw [← nonnegSets_card_comp_equiv x e]
  set y := x ∘ e
  have : NeZero n := ⟨by omega⟩
  have hy_sum : 0 ≤ ∑ i, y i := by
    have : ∑ i, y i = ∑ i, x i := Fintype.sum_equiv e _ _ (fun _ => rfl)
    linarith
  have hy_anti : Antitone y := he
  let P := (univ : Finset (Fin n)).filter (fun i => 0 ≤ y i)
  let Q := (univ : Finset (Fin n)).filter (fun i => y i < 0)
  have hPQ_disj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [P, Q, Finset.mem_filter] at h1 h2
    linarith
  have hPQ_union : P ∪ Q = univ := by
    ext i
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt 0 (y i)
  have hPQ_card : P.card + Q.card = n := by
    rw [← Finset.card_union_of_disjoint hPQ_disj, hPQ_union, Finset.card_univ, Fintype.card_fin]
  have hsum_PQ : ∑ i ∈ P, y i + ∑ i ∈ Q, y i = ∑ i, y i := by
    rw [← Finset.sum_union hPQ_disj, hPQ_union]
  let i0 : Fin n := ⟨0, by omega⟩
  have h0_mem : i0 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hlt
    push Not at hlt
    have hall : ∀ i : Fin n, y i < 0 := fun i => lt_of_le_of_lt (hy_anti (Fin.zero_le i)) hlt
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨i0, Finset.mem_univ _⟩
    have := Finset.sum_neg (fun i _ => hall i) hne
    linarith
  have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr ⟨i0, h0_mem⟩
  let S1_good := ((univ : Finset (Fin n)).erase i0).filter (fun j => 0 ≤ y i0 + y j)
  let S1_bad := ((univ : Finset (Fin n)).erase i0).filter (fun j => y i0 + y j < 0)
  have hS1_part : S1_good.card + S1_bad.card = n - 1 := by
    have hd : Disjoint S1_good S1_bad := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [S1_good, S1_bad, Finset.mem_filter] at h1 h2; linarith
    have hu : S1_good ∪ S1_bad = (univ : Finset (Fin n)).erase i0 := by
      ext j; simp only [S1_good, S1_bad, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_or_gt 0 (y i0 + y j) with hle | hlt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hlt⟩
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  let fam1 := S1_good.image (fun j => ({i0, j} : Finset (Fin n)))
  let fam2 := (P.erase i0).powersetCard 2
  have hfam1_sub : fam1 ⊆ nonnegSets y 2 := by
    intro S hS
    simp only [fam1, Finset.mem_image] at hS
    obtain ⟨j, hj, rfl⟩ := hS
    simp only [S1_good, Finset.mem_filter, Finset.mem_erase] at hj
    rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, Finset.card_pair hj.1.1.symm⟩, ?_⟩
    simp only [ssum]
    rw [Finset.sum_pair hj.1.1.symm]
    exact hj.2
  have hfam2_sub : fam2 ⊆ nonnegSets y 2 := by
    intro S hS
    simp only [fam2, Finset.mem_powersetCard] at hS
    rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, hS.2⟩, ?_⟩
    refine Finset.sum_nonneg (fun j hj => ?_)
    have hjP := Finset.mem_of_mem_erase (hS.1 hj)
    exact (Finset.mem_filter.mp hjP).2
  have hfam12_disj : Disjoint fam1 fam2 := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [fam1, Finset.mem_image] at h1
    obtain ⟨j, _, rfl⟩ := h1
    simp only [fam2, Finset.mem_powersetCard] at h2
    have := h2.1 (Finset.mem_insert_self i0 {j})
    exact (Finset.mem_erase.mp this).1 rfl
  have hfam1_card : fam1.card = S1_good.card := by
    refine Finset.card_image_of_injOn (fun j₁ hj₁ j₂ hj₂ heq => ?_)
    rw [Finset.mem_coe] at hj₁ hj₂
    simp only [S1_good, Finset.mem_filter, Finset.mem_erase] at hj₁ hj₂
    have hmem : j₁ ∈ ({i0, j₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left hj₁.1.1
  have hfam2_card : fam2.card = (P.card - 1).choose 2 := by
    simp [fam2, Finset.card_powersetCard, Finset.card_erase_of_mem h0_mem]
  by_cases hbad0 : S1_bad.card = 0
  · have h1 : n - 1 ≤ fam1.card := by omega
    exact h1.trans (Finset.card_le_card hfam1_sub)
  have hbad_sub_Q : S1_bad ⊆ Q := by
    intro j hj
    simp only [S1_bad, Finset.mem_filter] at hj
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
    have h0 : 0 ≤ y i0 := (Finset.mem_filter.mp h0_mem).2
    linarith
  have hy0_pos : 0 < y i0 := by
    by_contra hle
    push Not at hle
    have hy0_eq : y i0 = 0 := le_antisymm hle (Finset.mem_filter.mp h0_mem).2
    have hP0 : ∀ i ∈ P, y i = 0 := fun i hi =>
      le_antisymm (hy0_eq ▸ hy_anti (Fin.zero_le i)) (Finset.mem_filter.mp hi).2
    have hsumP : ∑ i ∈ P, y i = 0 := Finset.sum_eq_zero hP0
    have hQne : Q.Nonempty := by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad0)
      exact ⟨j, hbad_sub_Q hj⟩
    have hsumQ : ∑ i ∈ Q, y i < 0 := Finset.sum_neg (fun i hi => (Finset.mem_filter.mp hi).2) hQne
    linarith
  have hbad_lt_P : S1_bad.card < P.card := by
    have h1 : (S1_bad.card : ℝ) * y i0 < ∑ j ∈ S1_bad, (-y j) := by
      have hne : S1_bad.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad0)
      calc (S1_bad.card : ℝ) * y i0 = ∑ _j ∈ S1_bad, y i0 := by simp
        _ < ∑ j ∈ S1_bad, (-y j) := by
            refine Finset.sum_lt_sum_of_nonempty hne (fun j hj => ?_)
            have := (Finset.mem_filter.mp hj).2
            linarith
    have h2 : ∑ j ∈ S1_bad, (-y j) ≤ ∑ j ∈ Q, (-y j) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hbad_sub_Q (fun j hj _ => ?_)
      have := (Finset.mem_filter.mp hj).2
      linarith
    have h3 : ∑ j ∈ Q, (-y j) ≤ ∑ i ∈ P, y i := by
      rw [Finset.sum_neg_distrib]
      linarith
    have h4 : ∑ i ∈ P, y i ≤ (P.card : ℝ) * y i0 := by
      calc ∑ i ∈ P, y i ≤ ∑ _i ∈ P, y i0 := Finset.sum_le_sum (fun i _ => hy_anti (Fin.zero_le i))
        _ = (P.card : ℝ) * y i0 := by simp
    have hlt : (S1_bad.card : ℝ) * y i0 < (P.card : ℝ) * y i0 := by linarith
    have hlt' : (S1_bad.card : ℝ) < (P.card : ℝ) := by nlinarith
    exact_mod_cast hlt'
  by_cases hcover : S1_bad.card ≤ (P.card - 1).choose 2
  · have htot : n - 1 ≤ (fam1 ∪ fam2).card := by
      rw [Finset.card_union_of_disjoint hfam12_disj, hfam1_card, hfam2_card]
      omega
    exact htot.trans (Finset.card_le_card (Finset.union_subset hfam1_sub hfam2_sub))
  have hP_le3 : P.card ≤ 3 := by
    by_contra h4
    push Not at h4
    set r := P.card - 1
    have hr : 3 ≤ r := by omega
    have hr1 : 2 ≤ r - 1 := by omega
    have h2 : r.choose 2 * 2 = r * (r - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self r).two_dvd
    have : r ≤ r.choose 2 := by nlinarith
    omega
  have hS1_eq : S1_bad.card = P.card - 1 := by
    rcases (show P.card = 2 ∨ P.card = 3 by omega) with hP2 | hP3
    · omega
    · rw [hP3] at hcover
      norm_num at hcover
      omega
  have hP_ge2 : 2 ≤ P.card := by omega
  let i1 : Fin n := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hi1_mem : i1 ∈ P := by
    by_contra hnot
    have hsub : P ⊆ {i0} := by
      intro j hj
      simp only [Finset.mem_singleton]
      by_contra hne
      have hge : i1 ≤ j := by
        change 1 ≤ j.val
        have : j.val ≠ 0 := fun h => hne (Fin.ext h)
        omega
      have hlt : y i1 < 0 := by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot
      have hj0 : 0 ≤ y j := (Finset.mem_filter.mp hj).2
      have := hy_anti hge
      linarith
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hQS_pos : 0 < (Q \ S1_bad).card := by
    have := Finset.card_sdiff_add_card_eq_card hbad_sub_Q
    omega
  obtain ⟨jstar, hjstar_mem⟩ := Finset.card_pos.mp hQS_pos
  have hjstar_Q : jstar ∈ Q := (Finset.mem_sdiff.mp hjstar_mem).1
  have hjstar_not_P : jstar ∉ P := Finset.disjoint_right.mp hPQ_disj hjstar_Q
  have hne_i1_jstar : i1 ≠ jstar := fun h => hjstar_not_P (h ▸ hi1_mem)
  have hne_i0_jstar : i0 ≠ jstar := fun h => hjstar_not_P (h ▸ h0_mem)
  have hjstar_good : 0 ≤ y i1 + y jstar := by
    have hS1_gt : (S1_bad.card : ℝ) * y i0 < ∑ j ∈ S1_bad, (-y j) := by
      have hne : S1_bad.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad0)
      calc (S1_bad.card : ℝ) * y i0 = ∑ _j ∈ S1_bad, y i0 := by simp
        _ < ∑ j ∈ S1_bad, (-y j) := Finset.sum_lt_sum_of_nonempty hne (fun j hj => by
            have := (Finset.mem_filter.mp hj).2; linarith)
    have hQ_split : ∑ j ∈ Q, (-y j) = ∑ j ∈ S1_bad, (-y j) + ∑ j ∈ Q \ S1_bad, (-y j) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hbad_sub_Q]
    have hrem_ge : -y jstar ≤ ∑ j ∈ Q \ S1_bad, (-y j) := by
      refine Finset.single_le_sum (f := fun j => -y j) (fun j hj => ?_) hjstar_mem
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
      linarith
    have hsum_le : ∑ j ∈ Q, (-y j) ≤ ∑ i ∈ P, y i := by
      rw [Finset.sum_neg_distrib]; linarith
    rcases (show P.card = 2 ∨ P.card = 3 by omega) with hP2 | hP3
    · have hP_eq : P = {i0, i1} := by
        have hsub : ({i0, i1} : Finset (Fin n)) ⊆ P := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne01, hP2])).symm
      have hsumP : ∑ i ∈ P, y i = y i0 + y i1 := by rw [hP_eq, Finset.sum_pair hne01]
      have hbad1 : S1_bad.card = 1 := by omega
      rw [hbad1] at hS1_gt
      simp only [Nat.cast_one, one_mul] at hS1_gt
      linarith
    · let i2 : Fin n := ⟨2, by omega⟩
      have hne02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
      have hne12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      have hi2_mem : i2 ∈ P := by
        by_contra hnot
        have hsub : P ⊆ {i0, i1} := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hne
          push Not at hne
          have hge : i2 ≤ j := by
            change 2 ≤ j.val
            have h0' : j.val ≠ 0 := fun h => hne.1 (Fin.ext h)
            have h1' : j.val ≠ 1 := fun h => hne.2 (Fin.ext h)
            omega
          have hlt : y i2 < 0 := by
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            exact hnot
          have hj0 : 0 ≤ y j := (Finset.mem_filter.mp hj).2
          have := hy_anti hge
          linarith
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne01] at this
        omega
      have hP_eq : P = {i0, i1, i2} := by
        have hsub : ({i0, i1, i2} : Finset (Fin n)) ⊆ P := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> assumption
        have hcard3 : ({i0, i1, i2} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hne12]
          simp [hne01, hne02]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, hP3])).symm
      have hsumP : ∑ i ∈ P, y i = y i0 + y i1 + y i2 := by
        rw [hP_eq, Finset.sum_insert, Finset.sum_pair hne12]
        · ring
        · simp [hne01, hne02]
      have hbad2 : S1_bad.card = 2 := by omega
      rw [hbad2] at hS1_gt
      have hy2_le_y0 : y i2 ≤ y i0 := hy_anti (Fin.zero_le i2)
      simp only [Nat.cast_ofNat] at hS1_gt
      linarith
  let extra : Finset (Fin n) := {i1, jstar}
  have hextra_mem : extra ∈ nonnegSets y 2 := by
    rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, Finset.card_pair hne_i1_jstar⟩, ?_⟩
    simp only [ssum, extra]
    rw [Finset.sum_pair hne_i1_jstar]
    exact hjstar_good
  have hextra_not1 : extra ∉ fam1 := by
    intro h
    simp only [fam1, Finset.mem_image] at h
    obtain ⟨j, _, heq⟩ := h
    have hi0_in : i0 ∈ extra := heq ▸ Finset.mem_insert_self i0 {j}
    simp only [extra, Finset.mem_insert, Finset.mem_singleton] at hi0_in
    rcases hi0_in with h1 | h2
    · exact hne01 h1
    · exact hne_i0_jstar h2
  have hextra_not2 : extra ∉ fam2 := by
    intro h
    simp only [fam2, Finset.mem_powersetCard] at h
    have hj_in : jstar ∈ P.erase i0 := h.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self jstar))
    exact hjstar_not_P (Finset.mem_of_mem_erase hj_in)
  have hextra_not : extra ∉ fam1 ∪ fam2 := by
    simp [Finset.mem_union, hextra_not1, hextra_not2]
  have hsub : insert extra (fam1 ∪ fam2) ⊆ nonnegSets y 2 :=
    Finset.insert_subset_iff.mpr ⟨hextra_mem, Finset.union_subset hfam1_sub hfam2_sub⟩
  have hcard_ins : (insert extra (fam1 ∪ fam2)).card = fam1.card + fam2.card + 1 := by
    rw [Finset.card_insert_of_notMem hextra_not, Finset.card_union_of_disjoint hfam12_disj]
  have hfin : n - 1 ≤ (insert extra (fam1 ∪ fam2)).card := by
    rw [hcard_ins, hfam1_card, hfam2_card]
    rcases (show P.card = 2 ∨ P.card = 3 by omega) with hP2 | hP3
    · rw [hP2] at hS1_eq ⊢; omega
    · rw [hP3] at hS1_eq ⊢; norm_num at hS1_eq ⊢; omega
  exact hfin.trans (Finset.card_le_card hsub)

end MMSProof
