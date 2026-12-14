import Mathlib

namespace Kemnitz
open Finset

section CW
variable {p : ℕ} [Fact p.Prime]

lemma card_support_eq {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Finset σ) :
    ((univ : Finset (σ → ZMod p)).filter (fun x => univ.filter (fun i => x i ≠ 0) = S)).card
      = (p - 1) ^ S.card := by
  have h : (univ : Finset (σ → ZMod p)).filter (fun x => univ.filter (fun i => x i ≠ 0) = S)
      = Fintype.piFinset (fun i => if i ∈ S then (univ : Finset (ZMod p)).erase 0 else {0}) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · have := (h i).mpr hi
        simp [hi, this]
      · have := (h i).not.mpr hi
        simp only [hi, ite_false, mem_singleton]
        exact not_not.mp this
    · intro h i
      have := h i
      by_cases hi : i ∈ S
      · simp only [hi, ite_true, mem_erase, mem_univ, and_true] at this
        simp [hi, this]
      · simp only [hi, ite_false, mem_singleton] at this
        simp [hi, this]
  rw [h, Fintype.card_piFinset]
  have h2 : ∀ i, ((if i ∈ S then (univ : Finset (ZMod p)).erase 0 else {0}).card)
      = if i ∈ S then (p - 1) else 1 := by
    intro i
    split_ifs
    · rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    · simp
  simp_rw [h2]
  rw [Fintype.prod_ite_mem, prod_const]

lemma cw_core {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] (c : κ → σ → ZMod p)
    (h : Fintype.card κ * (p - 1) < Fintype.card σ) :
    ∑ S : Finset σ, (if ∀ k, ∑ i ∈ S, c k i = 0 then (-1 : ZMod p) ^ S.card else 0) = 0 := by
  have hp := (Fact.out : p.Prime)
  let F : κ → MvPolynomial σ (ZMod p) := fun k =>
    ∑ i, MvPolynomial.C (c k i) * MvPolynomial.X i ^ (p - 1)
  have hdeg : ∀ k, (F k).totalDegree ≤ p - 1 := by
    intro k
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add]
  have hsum : ∑ k, (F k).totalDegree < Fintype.card σ := by
    refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ _ (fun k _ => hdeg k)) ?_
    simpa using h
  have hcw := char_dvd_card_solutions_of_fintype_sum_lt p hsum
  have heval : ∀ (x : σ → ZMod p) k,
      MvPolynomial.eval x (F k) = ∑ i ∈ univ.filter (fun i => x i ≠ 0), c k i := by
    intro x k
    simp only [F, map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x i = 0
    · simp [hx, (Nat.sub_pos_of_lt hp.one_lt).ne']
    · simp [hx, ZMod.pow_card_sub_one_eq_one hx]
  rw [Fintype.card_subtype] at hcw
  have hcount : ((univ : Finset (σ → ZMod p)).filter
        (fun x => ∀ k, MvPolynomial.eval x (F k) = 0)).card
      = ∑ S : Finset σ, (if ∀ k, ∑ i ∈ S, c k i = 0 then (p - 1) ^ S.card else 0) := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun x : σ → ZMod p => univ.filter (fun i => x i ≠ 0)) (t := univ)
      (fun _ _ => by simp)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.filter_filter]
    split_ifs with hS
    · rw [← card_support_eq (p := p) S]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro hx
        refine ⟨fun k => ?_, hx⟩
        rw [heval, hx]
        exact hS k
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      apply hS
      intro k
      rw [← hx.2, ← heval]
      exact hx.1 k
  have hz : ((∑ S : Finset σ,
      (if ∀ k, ∑ i ∈ S, c k i = 0 then (p - 1) ^ S.card else 0) : ℕ) : ZMod p) = 0 := by
    rw [← hcount]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hcw
  rw [Nat.cast_sum] at hz
  refine Eq.trans (Finset.sum_congr rfl fun S _ => ?_) hz
  have h1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.one_lt.le]
    simp
  split_ifs <;> simp [h1]

lemma sum_powerset_map {α β M : Type*} [AddCommMonoid M] (e : α ↪ β) (J : Finset α)
    (H : Finset β → M) :
    ∑ T ∈ (J.map e).powerset, H T = ∑ S ∈ J.powerset, H (S.map e) := by
  have h : (J.map e).powerset = J.powerset.map (Finset.mapEmbedding e).toEmbedding := by
    ext T
    simp only [mem_powerset, mem_map, Finset.subset_map_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
  rw [h, Finset.sum_map]
  rfl

lemma cw_finset {ι κ : Type*} [Fintype κ] (J : Finset ι) (c : κ → ι → ZMod p)
    (h : Fintype.card κ * (p - 1) < J.card) :
    ∑ S ∈ J.powerset, (if ∀ k, ∑ i ∈ S, c k i = 0 then (-1 : ZMod p) ^ S.card else 0) = 0 := by
  classical
  have h1 := cw_core (p := p) (σ := J) (fun k i => c k i.1) (by simpa using h)
  have h2 := sum_powerset_map (Function.Embedding.subtype (· ∈ J)) J.attach
    (fun S => if ∀ k, ∑ i ∈ S, c k i = 0 then (-1 : ZMod p) ^ S.card else 0)
  rw [Finset.attach_map_val] at h2
  rw [h2, ← Finset.univ_eq_attach, Finset.powerset_univ]
  refine Eq.trans (Finset.sum_congr rfl fun S _ => ?_) h1
  simp [Finset.sum_map]

variable {ι : Type*}

lemma signed_plain (f : ι → ZMod p × ZMod p) (J : Finset ι) (h : 3 * (p - 1) < J.card) :
    ∑ S ∈ J.powerset, (if (S.card : ZMod p) = 0 ∧ ∑ i ∈ S, f i = 0
      then (-1 : ZMod p) ^ S.card else 0) = 0 := by
  have h1 := cw_finset (p := p) J (fun (k : Fin 3) i => ![1, (f i).1, (f i).2] k)
    (by simpa using h)
  refine Eq.trans (sum_congr rfl fun S _ => ?_) h1
  have hiff : ((S.card : ZMod p) = 0 ∧ ∑ i ∈ S, f i = 0) ↔
      ∀ k : Fin 3, ∑ i ∈ S, ![1, (f i).1, (f i).2] k = 0 := by
    simp [Fin.forall_fin_succ, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  split_ifs with hA hB hB
  · rfl
  · exact absurd (hiff.mp hA) hB
  · exact absurd (hiff.mpr hB) hA
  · rfl

lemma signed_ext (f : ι → ZMod p × ZMod p) (J : Finset ι) (h : 3 * (p - 1) < J.card + 1) :
    ∑ S ∈ J.powerset, (if (S.card : ZMod p) = 0 ∧ ∑ i ∈ S, f i = 0
      then (-1 : ZMod p) ^ S.card else 0)
    + ∑ S ∈ J.powerset, (if ((S.card + 1 : ℕ) : ZMod p) = 0 ∧ ∑ i ∈ S, f i = 0
      then (-1 : ZMod p) ^ (S.card + 1) else 0) = 0 := by
  classical
  have hnone : (none : Option ι) ∉ J.map Function.Embedding.some := by simp
  have h1 := signed_plain (p := p) (fun o : Option ι => o.elim 0 f)
    (insert none (J.map Function.Embedding.some))
    (by rw [card_insert_of_notMem hnone, card_map]; exact h)
  rw [Finset.sum_powerset_insert hnone, sum_powerset_map, sum_powerset_map] at h1
  refine Eq.trans ?_ h1
  congr 1
  · refine sum_congr rfl fun S _ => ?_
    simp [Finset.sum_map]
  · refine sum_congr rfl fun S hS => ?_
    have hn : (none : Option ι) ∉ S.map Function.Embedding.some := by simp
    rw [card_insert_of_notMem hn, sum_insert hn]
    simp [Finset.sum_map]

end CW

section Count
variable {p : ℕ} [Fact p.Prime] {ι : Type*}

/-- number of zero-sum `k`-subsets of `J` -/
def zc (f : ι → ZMod p × ZMod p) (J : Finset ι) (k : ℕ) : ℕ :=
  ((J.powersetCard k).filter (fun S => ∑ i ∈ S, f i = 0)).card

lemma zc_zero (f : ι → ZMod p × ZMod p) (J : Finset ι) : zc f J 0 = 1 := by
  unfold zc
  rw [powersetCard_zero, filter_singleton]
  simp

lemma zc_eq_zero_of_lt (f : ι → ZMod p × ZMod p) (J : Finset ι) {k : ℕ} (h : J.card < k) :
    zc f J k = 0 := by
  simp [zc, Finset.powersetCard_eq_empty.mpr h]

lemma zc_mono (f : ι → ZMod p × ZMod p) {J J' : Finset ι} (h : J ⊆ J') (k : ℕ) :
    zc f J k ≤ zc f J' k :=
  card_le_card (filter_subset_filter _ (powersetCard_mono h))

lemma zc_pos_iff (f : ι → ZMod p × ZMod p) (J : Finset ι) (k : ℕ) :
    0 < zc f J k ↔ ∃ S ⊆ J, S.card = k ∧ ∑ i ∈ S, f i = 0 := by
  unfold zc
  rw [Finset.card_pos]
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨h1, h2⟩ := mem_filter.mp hS
    obtain ⟨h3, h4⟩ := mem_powersetCard.mp h1
    exact ⟨S, h3, h4, h2⟩
  · rintro ⟨S, h3, h4, h2⟩
    exact ⟨S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h3, h4⟩, h2⟩⟩

lemma zc_eq_filter [DecidableEq ι] (f : ι → ZMod p × ZMod p) {J X : Finset ι} (hJX : J ⊆ X)
    (k : ℕ) :
    zc f J k = (((X.powersetCard k).filter (fun S => ∑ i ∈ S, f i = 0)).filter
      (fun S => S ⊆ J)).card := by
  unfold zc
  congr 1
  ext S
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨⟨h1.trans hJX, h2⟩, h3⟩, h1⟩
  · rintro ⟨⟨⟨_, h2⟩, h3⟩, h4⟩
    exact ⟨⟨h4, h2⟩, h3⟩

lemma signed_to_count (hodd : Odd p) (f : ι → ZMod p × ZMod p) (J : Finset ι) (r : ℕ)
    (h : J.card + r < 4 * p) :
    ∑ S ∈ J.powerset, (if ((S.card + r : ℕ) : ZMod p) = 0 ∧ ∑ i ∈ S, f i = 0
      then (-1 : ZMod p) ^ (S.card + r) else 0)
    = ∑ j ∈ range 4, (-1 : ZMod p) ^ j *
        (((J.powerset.filter (fun S => S.card + r = j * p ∧ ∑ i ∈ S, f i = 0)).card : ℕ) :
          ZMod p) := by
  have hp := (Fact.out : p.Prime)
  have hmaps : ∀ S ∈ J.powerset, (S.card + r) / p ∈ range 4 := by
    intro S hS
    rw [mem_range, Nat.div_lt_iff_lt_mul hp.pos]
    have := card_le_card (mem_powerset.mp hS)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.filter_filter]
  have hset : J.powerset.filter (fun S => (S.card + r) / p = j ∧
        (((S.card + r : ℕ) : ZMod p) = 0 ∧ ∑ i ∈ S, f i = 0))
      = J.powerset.filter (fun S => S.card + r = j * p ∧ ∑ i ∈ S, f i = 0) := by
    refine filter_congr fun S _ => ?_
    rw [ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by rw [← h1, Nat.div_mul_cancel h2], h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨by rw [h1, Nat.mul_div_cancel _ hp.pos], by rw [h1]; exact dvd_mul_left _ _, h3⟩
  rw [hset, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [(mem_filter.mp hS).2.1, mul_comm j p, pow_mul, hodd.neg_one_pow]
  simp

lemma count_eq_zc (f : ι → ZMod p × ZMod p) (J : Finset ι) (r j : ℕ) (h : r ≤ j * p) :
    (J.powerset.filter (fun S => S.card + r = j * p ∧ ∑ i ∈ S, f i = 0)).card
      = zc f J (j * p - r) := by
  unfold zc
  congr 1
  ext S
  simp only [mem_filter, mem_powerset, mem_powersetCard]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, by omega, h3⟩

lemma plain_form (hodd : Odd p) (f : ι → ZMod p × ZMod p) (J : Finset ι)
    (h1 : 3 * (p - 1) < J.card) (h2 : J.card < 4 * p) :
    (1 : ZMod p) - zc f J p + zc f J (2 * p) - zc f J (3 * p) = 0 := by
  have h := signed_plain f J h1
  have h' := signed_to_count hodd f J 0 (by omega)
  simp only [add_zero] at h'
  rw [h'] at h
  have e := fun j => count_eq_zc f J 0 j (Nat.zero_le _)
  simp only [add_zero, Nat.sub_zero] at e
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, e, zero_mul, zc_zero, one_mul,
    Nat.cast_one] at h
  linear_combination h

lemma ext_form (hodd : Odd p) (f : ι → ZMod p × ZMod p) (J : Finset ι)
    (h1 : 3 * (p - 1) < J.card + 1) (h2 : J.card + 1 < 4 * p) :
    ((1 : ZMod p) - zc f J p + zc f J (2 * p) - zc f J (3 * p))
     + (- (zc f J (p - 1) : ZMod p) + zc f J (2 * p - 1) - zc f J (3 * p - 1)) = 0 := by
  have hp := (Fact.out : p.Prime)
  have h := signed_ext f J h1
  have h' := signed_to_count hodd f J 0 (by omega)
  simp only [add_zero] at h'
  have h'' := signed_to_count hodd f J 1 h2
  rw [h', h''] at h
  have e := fun j => count_eq_zc f J 0 j (Nat.zero_le _)
  simp only [add_zero, Nat.sub_zero] at e
  have e0 : (J.powerset.filter (fun S => S.card + 1 = 0 ∧ ∑ i ∈ S, f i = 0)).card = 0 := by
    simp
  have e1 := count_eq_zc f J 1 1 (by have := hp.pos; omega)
  rw [one_mul] at e1
  have e2 := count_eq_zc f J 1 2 (by have := hp.pos; omega)
  have e3 := count_eq_zc f J 1 3 (by have := hp.pos; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, e, e0, e1, e2, e3, zero_mul, zc_zero,
    one_mul, Nat.cast_one, Nat.cast_zero] at h
  linear_combination h

lemma cor_two (hodd : Odd p) (f : ι → ZMod p × ZMod p) (J : Finset ι)
    (h1 : 3 * p - 2 ≤ J.card) (h2 : J.card ≤ 3 * p - 1) :
    (1 : ZMod p) - zc f J p + zc f J (2 * p) = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have h := plain_form hodd f J (by omega) (by omega)
  rw [zc_eq_zero_of_lt f J (k := 3 * p) (by omega)] at h
  simpa using h

lemma cor_four (hodd : Odd p) (f : ι → ZMod p × ZMod p) (J : Finset ι) (hJ : J.card = 3 * p)
    (hs : ∑ i ∈ J, f i = 0) : ∃ S ⊆ J, S.card = p ∧ ∑ i ∈ S, f i = 0 := by
  classical
  have hp := (Fact.out : p.Prime)
  have hne : J.Nonempty := by
    rw [← card_pos]
    have := hp.pos
    omega
  obtain ⟨x, hx⟩ := hne
  have hc : (J.erase x).card = 3 * p - 1 := by rw [card_erase_of_mem hx, hJ]
  have h2 := cor_two hodd f (J.erase x) (by omega) (by omega)
  by_cases h : zc f (J.erase x) p = 0
  · rw [h] at h2
    have h3 : zc f (J.erase x) (2 * p) ≠ 0 := by
      intro h0
      rw [h0] at h2
      simp at h2
    obtain ⟨S, hS, hSc, hSs⟩ := (zc_pos_iff f _ _).mp (Nat.pos_of_ne_zero h3)
    have hSJ : S ⊆ J := hS.trans (erase_subset _ _)
    refine ⟨J \ S, sdiff_subset, ?_, ?_⟩
    · rw [card_sdiff_of_subset hSJ, hJ, hSc]
      omega
    · have h4 := Finset.sum_sdiff hSJ (f := f)
      rw [hSs, hs, add_zero] at h4
      exact h4
  · obtain ⟨S, hS, hSc, hSs⟩ := (zc_pos_iff f _ _).mp (Nat.pos_of_ne_zero h)
    exact ⟨S, hS.trans (erase_subset _ _), hSc, hSs⟩

lemma dc {α β : Type*} (s : Finset α) (t : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    ∑ a ∈ s, (t.filter (fun b => R a b)).card = ∑ b ∈ t, (s.filter (fun a => R a b)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

lemma card_supersets {α : Type*} [DecidableEq α] (X S : Finset α) (hS : S ⊆ X) (m : ℕ)
    (hm : S.card ≤ m) :
    ((X.powersetCard m).filter (fun J => S ⊆ J)).card
      = (X.card - S.card).choose (m - S.card) := by
  rw [← card_sdiff_of_subset hS, ← card_powersetCard]
  refine card_nbij' (fun J => J \ S) (fun T => T ∪ S) ?_ ?_ ?_ ?_
  · intro J hJ
    obtain ⟨hJ1, hJ2⟩ := mem_filter.mp (mem_coe.mp hJ)
    obtain ⟨hJ3, hJ4⟩ := mem_powersetCard.mp hJ1
    refine mem_coe.mpr (mem_powersetCard.mpr ⟨sdiff_subset_sdiff hJ3 (le_refl S), ?_⟩)
    rw [card_sdiff_of_subset hJ2, hJ4]
  · intro T hT
    obtain ⟨hT1, hT2⟩ := mem_powersetCard.mp (mem_coe.mp hT)
    have hd : Disjoint T S := disjoint_of_subset_left hT1 sdiff_disjoint
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset (hT1.trans sdiff_subset) hS, ?_⟩, subset_union_right⟩)
    rw [card_union_of_disjoint hd, hT2]
    omega
  · intro J hJ
    obtain ⟨_, hJ2⟩ := mem_filter.mp (mem_coe.mp hJ)
    exact sdiff_union_of_subset hJ2
  · intro T hT
    obtain ⟨hT1, _⟩ := mem_powersetCard.mp (mem_coe.mp hT)
    have hd : Disjoint T S := disjoint_of_subset_left hT1 sdiff_disjoint
    exact union_sdiff_cancel_right hd

lemma sum_zc (f : ι → ZMod p × ZMod p) (X : Finset ι) (m k : ℕ) (hk : k ≤ m) :
    ∑ J ∈ X.powersetCard m, zc f J k = (X.card - k).choose (m - k) * zc f X k := by
  classical
  rw [sum_congr rfl (fun J hJ => zc_eq_filter f (mem_powersetCard.mp hJ).1 k), dc]
  have h2 : ∀ S ∈ (X.powersetCard k).filter (fun S => ∑ i ∈ S, f i = 0),
      ((X.powersetCard m).filter (fun J => S ⊆ J)).card = (X.card - k).choose (m - k) := by
    intro S hS
    obtain ⟨h3, h4⟩ := mem_powersetCard.mp (mem_filter.mp hS).1
    rw [card_supersets X S h3 m (by omega), h4]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  rfl

lemma lucas_cast (n k a b r s : ℕ) (hn : r + p * a = n) (hr : r < p) (hk : s + p * b = k)
    (hs : s < p) : ((n.choose k : ℕ) : ZMod p) = ((r.choose s * a.choose b : ℕ) : ZMod p) := by
  have hp := (Fact.out : p.Prime)
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hp.pos).mpr ⟨hn, hr⟩
  obtain ⟨h3, h4⟩ := (Nat.div_mod_unique hp.pos).mpr ⟨hk, hs⟩
  rw [h1, h2, h3, h4] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

lemma cor_five (hodd : Odd p) (f : ι → ZMod p × ZMod p) (X : Finset ι)
    (hX : X.card = 4 * p - 3) :
    (3 : ZMod p) - 2 * zc f X (p - 1) - 2 * zc f X p + zc f X (2 * p - 1) + zc f X (2 * p)
      = 0 := by
  have hp := (Fact.out : p.Prime)
  have hp3 : 3 ≤ p := by
    rcases hodd with ⟨t, ht⟩
    have := hp.two_le
    omega
  have hI : ∀ J ∈ X.powersetCard (3 * p - 3),
      (1 : ZMod p) - zc f J (p - 1) - zc f J p + zc f J (2 * p - 1) + zc f J (2 * p) = 0 := by
    intro J hJ
    have hc := (mem_powersetCard.mp hJ).2
    have h := ext_form hodd f J (by omega) (by omega)
    rw [zc_eq_zero_of_lt f J (k := 3 * p) (by omega),
      zc_eq_zero_of_lt f J (k := 3 * p - 1) (by omega)] at h
    push_cast at h
    linear_combination h
  have hsum := Finset.sum_eq_zero hI
  simp only [sum_add_distrib, sum_sub_distrib, ← Nat.cast_sum] at hsum
  rw [sum_zc f X _ _ (by omega : p - 1 ≤ 3 * p - 3), sum_zc f X _ _ (by omega : p ≤ 3 * p - 3),
    sum_zc f X _ _ (by omega : 2 * p - 1 ≤ 3 * p - 3),
    sum_zc f X _ _ (by omega : 2 * p ≤ 3 * p - 3)] at hsum
  simp only [sum_const, card_powersetCard, nsmul_eq_mul, mul_one, hX] at hsum
  have c0 := lucas_cast (p := p) (4 * p - 3) (3 * p - 3) 3 2 (p - 3) (p - 3)
    (by omega) (by omega) (by omega) (by omega)
  have c1 := lucas_cast (p := p) (4 * p - 3 - (p - 1)) (3 * p - 3 - (p - 1)) 2 1 (p - 2) (p - 2)
    (by omega) (by omega) (by omega) (by omega)
  have c2 := lucas_cast (p := p) (4 * p - 3 - p) (3 * p - 3 - p) 2 1 (p - 3) (p - 3)
    (by omega) (by omega) (by omega) (by omega)
  have c3 := lucas_cast (p := p) (4 * p - 3 - (2 * p - 1)) (3 * p - 3 - (2 * p - 1)) 1 0
    (p - 2) (p - 2) (by omega) (by omega) (by omega) (by omega)
  have c4 := lucas_cast (p := p) (4 * p - 3 - 2 * p) (3 * p - 3 - 2 * p) 1 0 (p - 3) (p - 3)
    (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.choose_self, one_mul] at c0 c1 c2 c3 c4
  norm_num [Nat.choose] at c0 c1 c2 c3 c4
  push_cast at hsum
  rw [c0, c1, c2, c3, c4] at hsum
  linear_combination hsum

lemma cor_six (hodd : Odd p) (f : ι → ZMod p × ZMod p) (X : Finset ι)
    (hX : X.card = 4 * p - 3) (h0 : zc f X p = 0) :
    (zc f X (p - 1) : ZMod p) = zc f X (3 * p - 1) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hp3 : 3 ≤ p := by
    rcases hodd with ⟨t, ht⟩
    have := hp.two_le
    omega
  obtain ⟨A, hA⟩ : ∃ A, A = (X.powersetCard (p - 1)).filter (fun S => ∑ i ∈ S, f i = 0) :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (X.powersetCard (3 * p - 1)).filter (fun S => ∑ i ∈ S, f i = 0) :=
    ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (X.powersetCard (2 * p)).filter (fun S => ∑ i ∈ S, f i = 0) :=
    ⟨_, rfl⟩
  have memA : ∀ a, a ∈ A ↔ (a ⊆ X ∧ a.card = p - 1) ∧ ∑ i ∈ a, f i = 0 := by
    intro a
    rw [hA, mem_filter, mem_powersetCard]
  have memB : ∀ b, b ∈ B ↔ (b ⊆ X ∧ b.card = 3 * p - 1) ∧ ∑ i ∈ b, f i = 0 := by
    intro b
    rw [hB, mem_filter, mem_powersetCard]
  have memC : ∀ c, c ∈ C ↔ (c ⊆ X ∧ c.card = 2 * p) ∧ ∑ i ∈ c, f i = 0 := by
    intro c
    rw [hC, mem_filter, mem_powersetCard]
  have key : ∑ a ∈ A, zc f (X \ a) (2 * p) = ∑ b ∈ B, zc f b (2 * p) := by
    have hL : ∑ a ∈ A, zc f (X \ a) (2 * p) = ∑ a ∈ A, (C.filter (fun c => c ⊆ X \ a)).card :=
      sum_congr rfl fun a _ => by
        rw [hC]
        exact zc_eq_filter f (sdiff_subset : X \ a ⊆ X) (2 * p)
    have hR : ∑ b ∈ B, zc f b (2 * p) = ∑ b ∈ B, (C.filter (fun c => c ⊆ b)).card :=
      sum_congr rfl fun b hb => by
        rw [hC]
        exact zc_eq_filter f ((memB b).mp hb).1.1 (2 * p)
    rw [hL, hR, dc A C (fun a c => c ⊆ X \ a), dc B C (fun b c => c ⊆ b)]
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨⟨hc1, hc2⟩, hc3⟩ := (memC c).mp hc
    refine card_nbij' (fun a => a ∪ c) (fun b => b \ c) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha1, ha2⟩ := mem_filter.mp (mem_coe.mp ha)
      obtain ⟨⟨ha3, ha4⟩, ha5⟩ := (memA a).mp ha1
      have hd : Disjoint a c := (Finset.subset_sdiff.mp ha2).2.symm
      refine mem_coe.mpr (mem_filter.mpr ⟨(memB _).mpr ⟨⟨union_subset ha3 hc1, ?_⟩, ?_⟩,
        subset_union_right⟩)
      · rw [card_union_of_disjoint hd, ha4, hc2]
        omega
      · rw [sum_union hd, ha5, hc3, add_zero]
    · intro b hb
      obtain ⟨hb1, hb2⟩ := mem_filter.mp (mem_coe.mp hb)
      obtain ⟨⟨hb3, hb4⟩, hb5⟩ := (memB b).mp hb1
      refine mem_coe.mpr (mem_filter.mpr ⟨(memA _).mpr ⟨⟨sdiff_subset.trans hb3, ?_⟩, ?_⟩, ?_⟩)
      · rw [card_sdiff_of_subset hb2, hb4, hc2]
        omega
      · have h4 := Finset.sum_sdiff hb2 (f := f)
        rw [hc3, hb5, add_zero] at h4
        exact h4
      · exact Finset.subset_sdiff.mpr ⟨hc1, disjoint_sdiff⟩
    · intro a ha
      obtain ⟨_, ha2⟩ := mem_filter.mp (mem_coe.mp ha)
      have hd : Disjoint a c := (Finset.subset_sdiff.mp ha2).2.symm
      exact union_sdiff_cancel_right hd
    · intro b hb
      obtain ⟨_, hb2⟩ := mem_filter.mp (mem_coe.mp hb)
      exact sdiff_union_of_subset hb2
  have hA' : ∀ a ∈ A, ((zc f (X \ a) (2 * p) : ℕ) : ZMod p) = -1 := by
    intro a ha
    obtain ⟨⟨ha3, ha4⟩, _⟩ := (memA a).mp ha
    have hc : (X \ a).card = 3 * p - 2 := by
      rw [card_sdiff_of_subset ha3, hX, ha4]
      omega
    have h2 := cor_two hodd f (X \ a) (by omega) (by omega)
    have h3 : zc f (X \ a) p = 0 :=
      Nat.eq_zero_of_le_zero (h0 ▸ zc_mono f (sdiff_subset : X \ a ⊆ X) p)
    rw [h3] at h2
    push_cast at h2
    linear_combination h2
  have hB' : ∀ b ∈ B, ((zc f b (2 * p) : ℕ) : ZMod p) = -1 := by
    intro b hb
    obtain ⟨⟨hb3, hb4⟩, _⟩ := (memB b).mp hb
    have h2 := cor_two hodd f b (by omega) (by omega)
    have h3 : zc f b p = 0 := Nat.eq_zero_of_le_zero (h0 ▸ zc_mono f hb3 p)
    rw [h3] at h2
    push_cast at h2
    linear_combination h2
  have h5 := congrArg (Nat.cast : ℕ → ZMod p) key
  rw [Nat.cast_sum, Nat.cast_sum, sum_congr rfl hA', sum_congr rfl hB'] at h5
  simp only [sum_const, nsmul_eq_mul, mul_neg, mul_one] at h5
  have h6 : zc f X (p - 1) = A.card := by rw [hA]; rfl
  have h7 : zc f X (3 * p - 1) = B.card := by rw [hB]; rfl
  rw [h6, h7]
  exact neg_injective h5

lemma odd_prime_case (hodd : Odd p) (f : ι → ZMod p × ZMod p) (X : Finset ι)
    (hX : X.card = 4 * p - 3) : ∃ S ⊆ X, S.card = p ∧ ∑ i ∈ S, f i = 0 := by
  have hp := (Fact.out : p.Prime)
  have hp3 : 3 ≤ p := by
    rcases hodd with ⟨t, ht⟩
    have := hp.two_le
    omega
  by_contra hcon
  have h0 : zc f X p = 0 := by
    by_contra h
    exact hcon ((zc_pos_iff f X p).mp (Nat.pos_of_ne_zero h))
  have h3p : zc f X (3 * p) = 0 := by
    by_contra h
    obtain ⟨T, hT, hTc, hTs⟩ := (zc_pos_iff f X (3 * p)).mp (Nat.pos_of_ne_zero h)
    obtain ⟨S, hS, hSc, hSs⟩ := cor_four hodd f T hTc hTs
    exact hcon ⟨S, hS.trans hT, hSc, hSs⟩
  have e2 := ext_form hodd f X (by omega) (by omega)
  have e5 := cor_five hodd f X hX
  have e6 := cor_six hodd f X hX h0
  rw [h0, h3p] at e2
  rw [h0] at e5
  push_cast at e2 e5
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination e5 - e2 + e6
  have h3 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have h4 := Nat.le_of_dvd (by norm_num) h3
  omega

end Count

lemma two_case {ι : Type*} (f : ι → ZMod 2 × ZMod 2) (X : Finset ι) (hX : 5 ≤ X.card) :
    ∃ S ⊆ X, S.card = 2 ∧ ∑ i ∈ S, f i = 0 := by
  classical
  have hcard : (univ : Finset (ZMod 2 × ZMod 2)).card < X.card := by
    have h4 : (univ : Finset (ZMod 2 × ZMod 2)).card = 4 := by decide
    omega
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := f) (fun _ _ => mem_univ _)
  refine ⟨{x, y}, ?_, card_pair_eq_two_iff.mpr hxy, ?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hx
    · rw [mem_singleton.mp hz]
      exact hy
  · rw [sum_pair hxy, hf]
    have h : ∀ v : ZMod 2 × ZMod 2, v + v = 0 := by decide
    exact h _

/-- the Kemnitz property for `n` -/
def K (n : ℕ) : Prop :=
  ∀ (ι : Type) (X : Finset ι) (P : ι → ℤ × ℤ), 4 * n - 3 ≤ X.card →
    ∃ I : Finset ι, I ⊆ X ∧ I.card = n ∧ ((n : ℤ) ∣ ∑ i ∈ I, (P i).1) ∧
      ((n : ℤ) ∣ ∑ i ∈ I, (P i).2)

lemma K_zero : K 0 := by
  intro ι X P _
  exact ⟨∅, empty_subset _, card_empty, by simp, by simp⟩

lemma K_one : K 1 := by
  intro ι X P hX
  have hne : X.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨x, hx⟩ := hne
  exact ⟨{x}, singleton_subset_iff.mpr hx, card_singleton x, by simp, by simp⟩

lemma K_prime (p : ℕ) (hp : p.Prime) : K p := by
  intro ι X P hX
  have hfact : Fact p.Prime := ⟨hp⟩
  obtain ⟨f, hf⟩ : ∃ f : ι → ZMod p × ZMod p,
      f = fun i => (((P i).1 : ZMod p), ((P i).2 : ZMod p)) := ⟨_, rfl⟩
  have key : ∃ S ⊆ X, S.card = p ∧ ∑ i ∈ S, f i = 0 := by
    rcases hp.eq_two_or_odd' with h2 | hodd
    · subst h2
      exact two_case f X (by omega)
    · obtain ⟨X', hX', hc⟩ := Finset.exists_subset_card_eq hX
      obtain ⟨S, hS, h1, h2⟩ := odd_prime_case hodd f X' hc
      exact ⟨S, hS.trans hX', h1, h2⟩
  obtain ⟨S, hS, hc, hs⟩ := key
  refine ⟨S, hS, hc, ?_, ?_⟩
  · have h1 := congrArg Prod.fst hs
    rw [Prod.fst_sum, hf] at h1
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h1
  · have h1 := congrArg Prod.snd hs
    rw [Prod.snd_sum, hf] at h1
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h1

lemma K_mul (a b : ℕ) (ha : K a) (hb : K b) : K (a * b) := by
  classical
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · rw [zero_mul]
    exact K_zero
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rw [mul_zero]
    exact K_zero
  intro ι X P hX
  have hfam : ∀ m : ℕ, m ≤ 4 * b - 3 → ∃ F : Finset (Finset ι), F.card = m ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧
      ∀ A ∈ F, A ⊆ X ∧ A.card = a ∧ ((a : ℤ) ∣ ∑ i ∈ A, (P i).1) ∧
        ((a : ℤ) ∣ ∑ i ∈ A, (P i).2) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨∅, card_empty, by simp, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨F, hFc, hFd, hFp⟩ := ih (by omega)
      have hU : (F.biUnion id).card ≤ m * a := by
        refine (card_biUnion_le).trans ?_
        rw [← hFc, ← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun A hA => (hFp A hA).2.1.le
      have hrest : 4 * a - 3 ≤ (X \ F.biUnion id).card := by
        have h1 := le_card_sdiff (F.biUnion id) X
        have hm' : m + 4 ≤ 4 * b := by omega
        have h2 : m * a + 4 * a ≤ 4 * (a * b) :=
          calc m * a + 4 * a = (m + 4) * a := by ring
            _ ≤ 4 * b * a := Nat.mul_le_mul_right a hm'
            _ = 4 * (a * b) := by ring
        have harith : ∀ x u ab ma a4 : ℕ, 4 * ab - 3 ≤ x → u ≤ ma → ma + a4 ≤ 4 * ab →
            a4 - 3 ≤ x - u := by
          intro x u ab ma a4 e1 e2 e3
          omega
        exact (harith _ _ _ _ _ hX hU h2).trans h1
      obtain ⟨S, hS, hSc, hS1, hS2⟩ := ha ι (X \ F.biUnion id) P hrest
      have hSd : ∀ A ∈ F, Disjoint S A := by
        intro A hA
        refine disjoint_of_subset_left hS (disjoint_of_subset_right ?_ sdiff_disjoint)
        exact subset_biUnion_of_mem id hA
      have hSF : S ∉ F := by
        intro hSF
        have h1 := hSd S hSF
        rw [disjoint_self] at h1
        have h2 : S = ∅ := h1
        rw [h2, card_empty] at hSc
        omega
      refine ⟨insert S F, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hSF, hFc]
      · intro A hA B hB hAB
        rcases mem_insert.mp hA with hAS | hA'
        · rcases mem_insert.mp hB with hBS | hB'
          · exact absurd (hAS.trans hBS.symm) hAB
          · rw [hAS]
            exact hSd B hB'
        · rcases mem_insert.mp hB with hBS | hB'
          · rw [hBS]
            exact (hSd A hA').symm
          · exact hFd A hA' B hB' hAB
      · intro A hA
        rcases mem_insert.mp hA with hAS | hA'
        · rw [hAS]
          exact ⟨hS.trans sdiff_subset, hSc, hS1, hS2⟩
        · exact hFp A hA'
  obtain ⟨F, hFc, hFd, hFp⟩ := hfam (4 * b - 3) le_rfl
  obtain ⟨G, hG, hGc, hG1, hG2⟩ := hb (Finset ι) F
    (fun A => ((∑ i ∈ A, (P i).1) / (a : ℤ), (∑ i ∈ A, (P i).2) / (a : ℤ))) hFc.ge
  have hGd : (G : Set (Finset ι)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    exact hFd A (hG hA) B (hG hB) hAB
  refine ⟨G.biUnion id, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
    exact (hFp A (hG hA)).1 hxA
  · have h1 : ∑ u ∈ G, (id u).card = ∑ _u ∈ G, a :=
      sum_congr rfl fun A hA => (hFp A (hG hA)).2.1
    rw [card_biUnion hGd, h1, sum_const, hGc, smul_eq_mul, mul_comm]
  · rw [sum_biUnion hGd]
    have h1 : ∀ A ∈ G, ∑ i ∈ id A, (P i).1 = (a : ℤ) * ((∑ i ∈ A, (P i).1) / (a : ℤ)) := by
      intro A hA
      exact (Int.mul_ediv_cancel' (hFp A (hG hA)).2.2.1).symm
    rw [sum_congr rfl h1, ← mul_sum]
    push_cast
    exact mul_dvd_mul_left _ hG1
  · rw [sum_biUnion hGd]
    have h1 : ∀ A ∈ G, ∑ i ∈ id A, (P i).2 = (a : ℤ) * ((∑ i ∈ A, (P i).2) / (a : ℤ)) := by
      intro A hA
      exact (Int.mul_ediv_cancel' (hFp A (hG hA)).2.2.2).symm
    rw [sum_congr rfl h1, ← mul_sum]
    push_cast
    exact mul_dvd_mul_left _ hG2

lemma K_all (n : ℕ) : K n :=
  Nat.recOnMul (motive := fun n => K n) K_zero K_one K_prime K_mul n

end Kemnitz

theorem Conjectures.Goldbach.Reiher2007KemnitzConjectureLatticePoints : (
letI := Classical.propDecidable;
∀ (n : ℕ), 1 ≤ n →
  ∀ (P : Fin (4 * n - 3) → ℤ × ℤ),
    ∃ I : Finset (Fin (4 * n - 3)),
      I.card = n ∧
      ((n : ℤ) ∣ Finset.sum I (fun i => (P i).1)) ∧
      ((n : ℤ) ∣ Finset.sum I (fun i => (P i).2))
) := by
  intro n _ P
  obtain ⟨I, _, h1, h2, h3⟩ := Kemnitz.K_all n (Fin (4 * n - 3)) Finset.univ P (by simp)
  exact ⟨I, h1, h2, h3⟩
