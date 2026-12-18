import Conjectures.Erdos.P82.Part028

section SourcePacketCorrect
namespace Bounty.Regular82.Packet
open scoped Classical BigOperators
open Finset
noncomputable section
variable {P : Type} {A : P → ℕ → Prop} {S T : Finset P} {m M D : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gap_series (h : ∀ i ∈ S, Gap A i m) :
    ∃ a : ℕ, ∀ k ≤ S.card, Can A S (a + m * k) := by
  have hx : ∀ i, ∃ a, i ∈ S → (A i a ∧ A i (a + m)) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨a, ha⟩ := h i hi
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hi' => (hi hi').elim⟩
  choose x hx using hx
  refine ⟨∑ i ∈ S, x i, ?_⟩
  intro k hk
  obtain ⟨R, hr, rfl⟩ := exists_subset_card_eq hk
  refine ⟨fun i => x i + (if i ∈ R then m else 0), ?_, ?_⟩
  · intro i hi
    dsimp only
    split
    · exact (hx i hi).2
    · simpa using (hx i hi).1
  · rw [sum_add_distrib, ← sum_filter, show S.filter (· ∈ R) = R from by
      ext i; simp [and_iff_right_of_imp (show i ∈ R → i ∈ S from fun hi => hr hi)]]
    simp [mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residue_series (hm : 0 < m) (hM : m ≤ M) (_hD : 0 < D)
    (hbound : ∀ i ∈ T, ∀ t, A i t → t ≤ D)
    (h : ∀ d : ℕ, 2 ≤ d → d ≤ m → m ≤ (T.filter (Varies A d)).card)
    (hS : S.card = (M + 1) * D) (hgap : ∀ i ∈ S, Gap A i m)
    (hdisj : Disjoint S T) :
    ∃ R ⊆ T, R.card ≤ M ∧ ∃ a, ∀ k ≤ D, Can A (S ∪ R) (a + k) := by
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨R, hr, hcard, ha⟩ := full_reach (A := A) hm h
  obtain ⟨a, hser⟩ := gap_series hgap
  refine ⟨R, hr, hcard.trans hM, a + M * D, ?_⟩
  intro k hk
  have hmem : ((M * D + k : ℕ) : ZMod m) ∈ reach m A R := by rw [ha]; simp
  obtain ⟨t, ht, he⟩ := mem_reach.mp hmem
  have hle : t ≤ M * D := (ht.le (fun i hi => hbound i (hr hi))).trans
    (Nat.mul_le_mul_right _ (hcard.trans hM))
  have hdiv : m ∣ M * D + k - t := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), he, sub_self]
  obtain ⟨z, hz⟩ := hdiv
  have hz' : z ≤ S.card := by
    rw [hS, add_mul, one_mul]
    have : z ≤ m * z := by simpa using Nat.mul_le_mul_right z hm
    omega
  have hx := (hser z hz').union ht (disjoint_of_subset_right hr hdisj)
  rwa [show a + M * D + k = a + m * z + t by omega]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Short (A : P → ℕ → Prop) (M : ℕ) (i : P) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ Gap A i m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cap (M D : ℕ) : ℕ := (M + 1) * D + M
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem correction (hD : 0 < D) (hbound : ∀ i ∈ T, ∀ t, A i t → t ≤ D)
    (hs : (M+1) * ((M+1)*D) ≤ (T.filter (Short A M)).card)
    (hv : ∀ d : ℕ, 2 ≤ d → d ≤ M → cap M D ≤ (T.filter (Varies A d)).card) :
    ∃ R ⊆ T, R.card ≤ cap M D ∧ ∃ a, ∀ k ≤ D, Can A R (a + k) := by
  let U := T.filter (Short A M)
  have hx : ∀ i, ∃ m : ℕ, i ∈ U → 0 < m ∧ m ≤ M ∧ Gap A i m := by
    intro i
    by_cases hi : i ∈ U
    · obtain ⟨m, h⟩ := (mem_filter.mp hi).2
      exact ⟨m, fun _ => h⟩
    · exact ⟨0, fun hi' => (hi hi').elim⟩
  choose f hf using hx
  have hmap : ∀ i ∈ U, f i ∈ range (M + 1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hf i hi).2.1)
  obtain ⟨m, hm, hcard⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hmap
    (nonempty_range_iff.mpr (by omega))
    (show (range (M + 1)).card * ((M + 1)*D) ≤ U.card by rwa [card_range])
  obtain ⟨S, hsub, hsc⟩ := exists_subset_card_eq hcard
  have hgap : ∀ i ∈ S, 0 < m ∧ m ≤ M ∧ Gap A i m := by
    intro i hi
    obtain ⟨hi', he⟩ := mem_filter.mp (hsub hi)
    rw [← he]
    exact hf i hi'
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by rw [hsc]; positivity)
  have hpos := (hgap i hi).1
  have hle := (hgap i hi).2.1
  have hst : S ⊆ T := hsub.trans ((filter_subset _ _).trans (filter_subset _ _))
  have hrest : ∀ d : ℕ, 2 ≤ d → d ≤ m → m ≤ ((T \ S).filter (Varies A d)).card := by
    intro d hd hd'
    have h := hv d hd (hd'.trans hle)
    unfold cap at h
    have hh : (T \ S).filter (Varies A d) = T.filter (Varies A d) \ S := by
      ext j; simp; tauto
    rw [hh]
    have hco := card_le_card_sdiff_add_card (s := T.filter (Varies A d)) (t := S)
    omega
  obtain ⟨R, hr, hrc, ha⟩ := residue_series hpos hle hD
    (fun i hi => hbound i (mem_sdiff.mp hi).1) hrest hsc
    (fun j hj => (hgap j hj).2.2) disjoint_sdiff
  refine ⟨S ∪ R, union_subset hst (hr.trans sdiff_subset), ?_, ha⟩
  exact (card_union_le _ _).trans (by unfold cap; omega)
end
end Bounty.Regular82.Packet
end SourcePacketCorrect
section SourcePacketReserve
namespace Bounty.Regular82.Packet
open scoped Classical BigOperators
open Finset
noncomputable section
variable {P : Type} {A : P → ℕ → Prop} {S : Finset P} {k D : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cover (lo hi : P → ℕ)
    (hl : ∀ i ∈ S, A i (lo i)) (hh : ∀ i ∈ S, A i (hi i))
    (hD : ∀ i ∈ S, hi i ≤ D)
    (hle : ∑ i ∈ S, lo i ≤ k) (hge : k ≤ ∑ i ∈ S, hi i) :
    ∃ t, Can A S t ∧ t ≤ k ∧ k ≤ t + D := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    simp only [sum_empty] at hge
    exact ⟨0, Can.empty, by omega, by omega⟩
  | @insert i T hnot ih =>
    rw [sum_insert hnot] at hle hge
    by_cases hb : k < hi i + ∑ j ∈ T, lo j
    · have h := hD i (mem_insert_self _ _)
      refine ⟨_, ⟨lo, hl, rfl⟩, ?_, ?_⟩ <;> rw [sum_insert hnot] <;> omega
    · obtain ⟨t, ht, hk, htop⟩ := ih (k := k - hi i)
        (fun j hj => hl j (mem_insert_of_mem hj))
        (fun j hj => hh j (mem_insert_of_mem hj))
        (fun j hj => hD j (mem_insert_of_mem hj)) (by omega) (by omega)
      exact ⟨_, ht.insert hnot (hh i (mem_insert_self _ _)), by omega, by omega⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chunk (f : P → ℕ) (hD : ∀ i ∈ S, f i ≤ D)
    (hf : k ≤ ∑ i ∈ S, f i) :
    ∃ T ⊆ S, k ≤ ∑ i ∈ T, f i ∧ ∑ i ∈ T, f i ≤ k + D := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, hf, by simp⟩
  | @insert i T hn ih =>
    by_cases h : k ≤ ∑ j ∈ T, f j
    · obtain ⟨R, hr, he⟩ := ih (fun j hj => hD j (mem_insert_of_mem hj)) h
      exact ⟨R, hr.trans (subset_insert _ _), he⟩
    · refine ⟨_, subset_rfl, hf, ?_⟩
      rw [sum_insert hn]
      have := hD i (mem_insert_self _ _)
      omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cheap_chunk (f : P → ℕ) (c : P → ℝ) {b : ℝ} (hc : ∀ i, 0 ≤ c i)
    (hD : ∀ i, f i ≤ D) {K : ℕ} (hK : 0 < K)
    (hf : K * (k + D) ≤ ∑ i ∈ S, f i) (hb : ∑ i ∈ S, c i ≤ K * b) :
    ∃ T ⊆ S, k ≤ ∑ i ∈ T, f i ∧ ∑ i ∈ T, c i ≤ b := by
  induction K generalizing S with
  | zero => omega
  | succ K ih =>
    rw [Nat.succ_mul] at hf
    rw [Nat.cast_succ, add_mul, one_mul] at hb
    obtain ⟨T, ht, hm, he⟩ := chunk (S := S) (k := k) f (fun i _ => hD i) (by omega)
    by_cases h : ∑ i ∈ T, c i ≤ b
    · exact ⟨T, ht, hm, h⟩
    have hrest : ∑ i ∈ S \ T, c i ≤ K * b := by rw [sum_sdiff_eq_sub ht]; linarith
    have hpos : 0 < K := by
      by_contra! hn
      have heq : K = 0 := by omega
      rw [heq, Nat.cast_zero, zero_mul] at hb
      have := sum_le_sum_of_subset_of_nonneg ht (f := c) (fun i _ _ => hc i)
      linarith
    have hremain : K * (k + D) ≤ ∑ i ∈ S \ T, f i := by
      have := sum_sdiff (f := f) ht
      omega
    obtain ⟨R, hr, hall⟩ := ih hpos hremain hrest
    exact ⟨R, hr.trans sdiff_subset, hall⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cheap_count (c : P → ℝ) {b : ℝ} (hc : ∀ i, 0 ≤ c i) {K : ℕ}
    (hb : ∑ i ∈ S, c i ≤ K * b) (hb' : 0 ≤ b)
    (Q : ℕ) (L : ℕ) (p : P → Prop)
    (hp : L + K * Q ≤ (S.filter p).card) :
    L ≤ ((S.filter fun i => (Q : ℝ) * c i ≤ b).filter p).card := by
  let T := S.filter p
  let R := (S.filter fun i => (Q : ℝ) * c i ≤ b).filter p
  have hsub : R ⊆ T := fun i hi => by
    obtain ⟨h, hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,hp⟩
  by_contra! h
  change R.card < L at h
  change L + K * Q ≤ T.card at hp
  have hcard : K * Q < (T \ R).card := by rw [card_sdiff_of_subset hsub]; omega
  have hne : (T \ R).Nonempty := card_pos.mp (by omega)
  have hcost : ∑ _i ∈ T \ R, b < ∑ i ∈ T \ R, (Q : ℝ) * c i := by
    apply sum_lt_sum_of_nonempty hne
    intro i hi
    obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
    obtain ⟨his, hip⟩ := mem_filter.mp hi
    exact lt_of_not_ge fun hh => hn (mem_filter.mpr ⟨mem_filter.mpr ⟨his, hh⟩, hip⟩)
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hcost
  have hbound := sum_le_sum_of_subset_of_nonneg
    (show T \ R ⊆ S from sdiff_subset.trans (filter_subset _ _)) (f := c) (fun i _ _ => hc i)
  have hle : (K : ℝ) * Q ≤ (T \ R).card := by exact_mod_cast hcard.le
  have hq := mul_le_mul_of_nonneg_left (hbound.trans hb) (Nat.cast_nonneg (α := ℝ) Q)
  linarith [mul_le_mul_of_nonneg_right hle hb']
end
end Bounty.Regular82.Packet
end SourcePacketReserve
section SourcePacketAdjust
namespace Bounty.Regular82.Packet
open scoped Classical BigOperators
open Finset
noncomputable section
variable {P : Type} [Fintype P] {A : P → ℕ → Prop} {S C : Finset P} {D M K : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Enough (A : P → ℕ → Prop) (M D K : ℕ) : Prop :=
  (M+1)*((M+1)*D) + K * cap M D ≤ (univ.filter (Short A M)).card ∧
  ∀ d, 2 ≤ d → d ≤ M → cap M D + K * cap M D ≤ (univ.filter (Varies A d)).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def quota (r : P → ℕ) (M D : ℕ) : ℕ := 2 * ∑ i, r i + cap M D * D
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_correction (c : P → ℝ) {b : ℝ} (hc : ∀ i, 0 ≤ c i)
    (hb : ∑ i, c i ≤ K * b) (hb' : 0 ≤ b) (hD : 0 < D)
    (hbound : ∀ i, ∀ t, A i t → t ≤ D) (hen : Enough A M D K) :
    ∃ C : Finset P, C.card ≤ cap M D ∧ ∑ i ∈ C, c i ≤ b ∧
      ∃ a, ∀ k ≤ D, Can A C (a + k) := by
  let Q := cap M D
  let T := univ.filter fun i => (Q : ℝ) * c i ≤ b
  obtain ⟨C, hc', hcard, ha⟩ := correction hD
    (T := T) (A := A) (M := M) (fun i _ => hbound i)
    (cheap_count c hc hb hb' Q _ _ hen.1)
    (fun d hd hd' => cheap_count c hc hb hb' Q _ _ (hen.2 d hd hd'))
  refine ⟨C, hcard, ?_, ha⟩
  have hpos : 0 < Q := by unfold Q cap; positivity
  have hcost := sum_le_sum (s := C) fun i hi => (mem_filter.mp (hc' hi)).2
  rw [← mul_sum, sum_const, nsmul_eq_mul] at hcost
  apply le_of_mul_le_mul_left _ (show 0 < (Q : ℝ) by positivity)
  exact hcost.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hb')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fill_reserve (h r x y lo hi : P → ℕ) (a : ℕ)
    (hy : ∀ i, x i ≤ y i + r i ∧ y i ≤ x i + r i)
    (hx : ∀ i, x i ≤ h i)
    (hlo : ∀ i, A i (lo i) ∧ lo i ≤ r i)
    (hhi : ∀ i, A i (hi i) ∧ h i ≤ hi i + r i)
    (hbound : ∀ i, ∀ t, A i t → t ≤ h i) (hD : ∀ i, h i ≤ D)
    (hcs : C ⊆ S) (hcap : C.card ≤ cap M D)
    (ha : ∀ k ≤ D, Can A C (a + k))
    (hone : quota r M D ≤ ∑ i ∈ S, x i)
    (hzero : quota r M D ≤ ∑ i ∈ S, (h i - x i)) :
    ∃ z : P → ℕ, (∀ i ∈ S, A i (z i)) ∧
      (∑ i ∈ S, z i) + (∑ i ∈ univ \ S, y i) = ∑ i, x i := by
  let U := S \ C
  let V := univ \ S
  let R := ∑ i, r i
  have hru : ∑ i ∈ U, r i ≤ R := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hrv : ∑ i ∈ V, r i ≤ R := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hlow : ∑ i ∈ U, lo i ≤ R :=
    (sum_le_sum (fun i _ => (hlo i).2)).trans hru
  have hhigh : ∑ i ∈ U, h i ≤ (∑ i ∈ U, hi i) + R := by
    have hu := sum_le_sum (s := U) (fun i _ => (hhi i).2)
    rw [sum_add_distrib] at hu
    omega
  have hdev1 := sum_le_sum (s := V) (fun i _ => (hy i).1)
  have hdev2 := sum_le_sum (s := V) (fun i _ => (hy i).2)
  rw [sum_add_distrib] at hdev1 hdev2
  have hcsize : ∑ i ∈ C, h i ≤ cap M D * D := by
    have hp := sum_le_sum (s := C) (fun i _ => hD i)
    rw [sum_const, smul_eq_mul] at hp
    exact hp.trans (Nat.mul_le_mul_right _ hcap)
  have hac : a ≤ cap M D * D :=
    ((ha 0 (Nat.zero_le _)).le (fun i _ t ht => (hbound i t ht).trans (hD i))).trans
      (Nat.mul_le_mul_right _ hcap)
  have hs1 : ∑ i ∈ V, x i + ∑ i ∈ S, x i = ∑ i, x i := sum_sdiff (subset_univ S)
  have hs2 : ∑ i ∈ U, h i + ∑ i ∈ C, h i = ∑ i ∈ S, h i := sum_sdiff hcs
  have hs3 : ∑ i ∈ S, (h i - x i) + ∑ i ∈ S, x i = ∑ i ∈ S, h i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hx i)
  change 2 * R + cap M D * D ≤ _ at hone hzero
  let k := (∑ i, x i) - (∑ i ∈ V, y i) - a
  have hk : (∑ i ∈ U, lo i) + a + (∑ i ∈ V, y i) ≤ ∑ i, x i := by omega
  have hle : ∑ i ∈ U, lo i ≤ k := by unfold k; omega
  have hge : k ≤ ∑ i ∈ U, hi i := by unfold k; omega
  obtain ⟨t, ht, ht1, ht2⟩ := cover lo hi (A := A) (fun i _ => (hlo i).1)
    (fun i _ => (hhi i).1) (fun i _ => (hbound i _ (hhi i).1).trans (hD i)) hle hge
  have hz := ht.union (ha (k - t) (by omega)) sdiff_disjoint
  rw [show U ∪ C = S from sdiff_union_of_subset hcs] at hz
  obtain ⟨z, hz, he⟩ := hz
  exact ⟨z, hz, by rw [he]; change t + (a + (k - t)) + (∑ i ∈ V, y i) = _; unfold k at *; omega⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cheap_union (c : P → ℝ) (hc : ∀ i, 0 ≤ c i) (S T : Finset P) :
    ∑ i ∈ S ∪ T, c i ≤ ∑ i ∈ S, c i + ∑ i ∈ T, c i := by
  have h : (∑ i ∈ S ∪ T, c i) + ∑ i ∈ S ∩ T, c i = ∑ i ∈ S, c i + ∑ i ∈ T, c i := sum_union_inter
  have hp := sum_nonneg (s := S ∩ T) (fun i _ => hc i)
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adjust (h r x y lo hi : P → ℕ) (c : P → ℝ) {b : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hb : ∑ i, c i ≤ K * b) (hb' : 0 ≤ b)
    (hK : 0 < K) (hD : 0 < D) (hd : ∀ i, h i ≤ D)
    (hy : ∀ i, x i ≤ y i + r i ∧ y i ≤ x i + r i)
    (hx : ∀ i, x i ≤ h i)
    (hlo : ∀ i, A i (lo i) ∧ lo i ≤ r i)
    (hhi : ∀ i, A i (hi i) ∧ h i ≤ hi i + r i)
    (hbound : ∀ i, ∀ t, A i t → t ≤ h i)
    (hen : Enough A M D K)
    (hone : K * (quota r M D + D) ≤ ∑ i, x i)
    (hzero : K * (quota r M D + D) ≤ ∑ i, (h i - x i)) :
    ∃ (S : Finset P) (z : P → ℕ), (∑ i ∈ S, c i) ≤ 3*b ∧ (∀ i ∈ S, A i (z i)) ∧
      (∑ i ∈ S, z i) + (∑ i ∈ univ \ S, y i) = ∑ i, x i := by
  obtain ⟨C, hcap, hcost, a, ha⟩ := small_correction c hc hb hb' hD
    (fun i t ht => (hbound i t ht).trans (hd i)) hen
  obtain ⟨U, _, hu, hcu⟩ := cheap_chunk x c hc (fun i => (hx i).trans (hd i)) hK hone hb
  obtain ⟨V, _, hv, hcv⟩ := cheap_chunk (fun i => h i - x i) c hc
    (fun i => (Nat.sub_le _ _).trans (hd i)) hK hzero hb
  let S := C ∪ (U ∪ V)
  have hcost' : ∑ i ∈ S, c i ≤ 3*b := by
    unfold S
    linarith [cheap_union c hc C (U ∪ V), cheap_union c hc U V]
  have hsub : U ⊆ S := subset_union_left.trans subset_union_right
  have hsub' : V ⊆ S := subset_union_right.trans subset_union_right
  have hone' := hu.trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
  have hzero' := hv.trans (sum_le_sum_of_subset_of_nonneg hsub' (fun _ _ _ => Nat.zero_le _))
  obtain ⟨z, hz⟩ := fill_reserve h r x y lo hi a hy hx hlo hhi hbound hd
    (show C ⊆ S from subset_union_left) hcap ha hone' hzero'
  exact ⟨S, z, hcost', hz⟩
end
end Bounty.Regular82.Packet
end SourcePacketAdjust
section SourceDirectScaleReserve
namespace Bounty.Regular82.DirectScale
open Filter Finset Packet
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def copies (D d : ℕ) := D * d^5
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def length (D s d : ℕ) := (4*d+2*s)*copies D d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def reserve (β : ℝ) : ℕ := ⌈8/β⌉₊
variable {β θ : ℝ} {M K d H D s : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reserve_bounds (hb : 0 < β) (hu : β ≤ 1) :
    0 < reserve β ∧ 1 ≤ (reserve β:ℝ) * (β/8) ∧
    4 * (reserve β:ℝ) * (β/100*β/100) ≤ β := by
  have hl : 8 / β ≤ (reserve β:ℝ) := Nat.le_ceil _
  have hr : (reserve β:ℝ) < 8 / β + 1 := Nat.ceil_lt_add_one (by positivity)
  have h := (div_le_iff₀ hb).mp hl
  have h' : (reserve β:ℝ)*β ≤ 9 := by
    have ht := mul_lt_mul_of_pos_right hr hb
    rw [add_mul,div_mul_cancel₀ _ hb.ne'] at ht
    linarith only [ht,hu]
  exact ⟨by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 8/β) hl),
    by linarith only [h], by linarith only [mul_le_mul_of_nonneg_right h' hb.le,hb]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def need (M K : ℕ) := 2*(M+1)*(M+1)+(K+1)*(3*M+2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem many_copies (hd : 1 ≤ d) (h : 2 * need M K ≤ d) (hD : 1 ≤ D)
    {h₀ q : ℕ} (hr : copies D d ≤ q*h₀) (hh : h₀ ≤ 2*d) :
    (M+1)*((M+1)*(2*d)) + K * cap M (2*d) ≤ q ∧
    cap M (2*d) + K * cap M (2*d) ≤ q := by
  have hn : need M K * d ≤ q := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*d by omega)
    calc
      _ = 2 * need M K * d^2 := by ring
      _ ≤ d * d^2 := Nat.mul_le_mul_right _ h
      _ = d^3 := by ring
      _ ≤ d^5 := Nat.pow_le_pow_right hd (by decide)
      _ ≤ copies D d := by simpa [copies] using Nat.mul_le_mul_right (d^5) hD
      _ ≤ q*h₀ := hr
      _ ≤ q*(2*d) := Nat.mul_le_mul_left _ hh
  have hc : cap M (2*d) ≤ (3*M+2)*d := by
    unfold cap
    nlinarith only [Nat.mul_le_mul_left M hd]
  have hkc := Nat.mul_le_mul_left K hc
  unfold need at hn
  constructor
  · nlinarith only [hn,hkc,Nat.zero_le ((3*M+2)*d)]
  · nlinarith only [hn,hkc,hc,Nat.zero_le (2*(M+1)*(M+1)*d)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem length_bounds (hD : 1 ≤ D) (hd : 1 ≤ d) :
    d^2 ≤ d^3 ∧ d^3 ≤ length D s d ∧ 0 < length D s d := by
  have h₁ := Nat.pow_le_pow_right hd (show 3 ≤ 5 by decide)
  have h₂ : 1 * d^5 ≤ D * d^5 := Nat.mul_le_mul_right _ hD
  have h₃ := Nat.mul_le_mul_right (copies D d) (show 1 ≤ 4*d+2*s by omega)
  unfold length copies at *
  refine ⟨Nat.pow_le_pow_right hd (by decide), by omega, ?_⟩
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reserve_margin {P : Type} [Fintype P] (r a : P → ℕ)
    (hβ : 0 < β) (hu : β ≤ 1) (hd : 1 ≤ d) (hH : d^3 ≤ H)
    (hl : 2*(reserve β:ℝ)*(6*M+6)/β ≤ d)
    (ht : ∑ i, a i = H)
    (hr : ∀ i, (r i:ℝ) ≤ β/100*β/100*(a i:ℝ)) :
    (reserve β:ℝ) * (quota r M (2*d) + ((2*d:ℕ):ℝ)) ≤ β * H := by
  have h₀ := (reserve_bounds hβ hu).2.2
  have hs : (↑(∑ i, r i):ℝ) ≤ β/100*β/100*(H:ℝ) := by
    rw [← ht, Nat.cast_sum, Nat.cast_sum, mul_sum]
    exact sum_le_sum fun i _ => hr i
  have hs' : 4 * (reserve β:ℝ)*↑(∑ i, r i) ≤ β*H := by
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (reserve β)),
      mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α:=ℝ) H)]
  have hc : cap M (2*d)*(2*d)+2*d ≤ (6*M+6)*d^2 := by
    have hm := Nat.mul_le_mul_left M hd
    unfold cap
    nlinarith only [Nat.mul_le_mul_right d hm, Nat.mul_le_mul_right d hd]
  have hc' : ((cap M (2*d):ℝ) * (2*d) + 2*d) ≤ (6*M+6)*(d:ℝ)^2 := by exact_mod_cast hc
  have hp := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (α:=ℝ) (reserve β))
  have hq := mul_le_mul_of_nonneg_right ((div_le_iff₀ hβ).mp hl) (sq_nonneg (d:ℝ))
  have hH' : (d:ℝ)^3 ≤ H := by exact_mod_cast hH
  unfold quota
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hs', hp, hq, mul_le_mul_of_nonneg_left hH' hβ.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reserve_large (M : ℕ) (hβ : 0 < β) (hθ : 0 < θ) :
    ∀ᶠ d : ℕ in atTop,
    1 ≤ d ∧ 2 * need M (reserve β) ≤ d ∧
      2*(reserve β:ℝ)*(6*M+6)/β ≤ d ∧
      ∀ H : ℕ, d^3 ≤ H → 100 ≤ θ*H := by
  filter_upwards [eventually_ge_atTop (1:ℕ), eventually_ge_atTop (2 * need M (reserve β)),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2*(reserve β:ℝ)*(6*M+6)/β)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (100/θ))] with d hd hN hR h
  refine ⟨hd,hN,hR,?_⟩
  intro H hH
  have hdH : d ≤ H := (Nat.le_self_pow (by decide : 3 ≠ 0) d).trans hH
  rw [mul_comm]
  exact (div_le_iff₀ hθ).mp (h.trans (by exact_mod_cast hdH))
end
end Bounty.Regular82.DirectScale
end SourceDirectScaleReserve
section SourceDirectScaleCosts
namespace Bounty.Regular82.DirectScale
open Filter Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def loss (ρ B D : ℝ) := B + (D+1) * (log 2 + -log ρ) + 1
variable {ρ B D θ β : ℝ} {d J H : ℝ → ℕ} {W : ℝ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loss_bounds (hρ : 0 < ρ) (hr : ρ ≤ 1) (hb : 0 ≤ B) (hd : 0 ≤ D) :
    0 < loss ρ B D ∧ ¬(1 ≤ exp (-(loss ρ B D))) ∧
    ∀ h : ℕ, (h:ℝ) ≤ D →
    (2:ℝ)^h * exp (-(loss ρ B D)) < ρ^h/2 ∧
    (2:ℝ)^h * exp (-(loss ρ B D)) ≤ exp (-B) := by
  have hl := Real.log_nonpos hρ.le hr
  have hh := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hg : 0 ≤ log 2 + -log ρ := by linarith only [hl,hh]
  have hp : 0 < loss ρ B D := by unfold loss; positivity
  refine ⟨hp,not_le_of_gt (exp_lt_one_iff.mpr (by linarith only [hp])),?_⟩
  intro h h'
  have hl' := mul_le_mul_of_nonneg_right h' hg
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (neg_nonneg.mpr hl)
  have lhs : (2:ℝ)^h * exp (-(loss ρ B D)) = exp (h*log 2 - loss ρ B D) := by
    rw [sub_eq_add_neg,exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
  have rhs : ρ^h/2 = exp (h*log ρ - log 2) := by
    rw [exp_sub,exp_nat_mul,exp_log hρ,exp_log (by norm_num : (0:ℝ)<2)]
  rw [lhs,rhs,exp_lt_exp,exp_le_exp]
  unfold loss
  constructor <;> linarith only [hl',hn,hl,hb,hg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loss_tiny (hρ : 0 < ρ) (hr : ρ ≤ 1) (hw : Tiny W)
    {F : ℝ → ℝ} (hf : Tiny F) : Tiny (fun L => loss ρ (W L) (F L)) := by
  have h1 := Tiny.const (show (0:ℝ) ≤ 1 by norm_num)
  have hl := Real.log_nonpos hρ.le hr
  have hh := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  exact (hw.add ((hf.add h1).mul
    (Tiny.const (show 0 ≤ log 2 + -log ρ by linarith only [hl,hh])))).add h1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem length_tiny (hd : Tiny (fun L => (d L:ℝ))) (a s : ℕ) :
    Tiny (fun L => (length a s (d L):ℝ)) := by
  unfold length copies
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  exact (((Tiny.const (by norm_num : (0:ℝ) ≤ 4)).mul hd).add
    (Tiny.const (show 0 ≤ 2*(s:ℝ) by positivity))).mul
      ((Tiny.const (Nat.cast_nonneg a)).mul (hd.pow 5))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget_tiny (hβ : 0 < β) (hh : Tiny (fun L => (H L:ℝ))) :
    Tiny (fun L => budget (H L) β) := by
  unfold budget
  simp only [div_eq_mul_inv,Real.sqrt_eq_rpow]
  exact (((Tiny.const (by norm_num : (0:ℝ) ≤ 2)).mul hh).mul
    (Tiny.const (inv_nonneg.mpr hβ.le))).add
      (hh.rpow (by norm_num : (0:ℝ) < 1 * 2⁻¹))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rate_tiny (hθ : 0 < θ) (hj : Tiny (fun L => (J L:ℝ)))
    (hh : Tiny (fun L => (H L:ℝ))) :
    Tiny (fun L => (rate θ (J L) (H L))⁻¹) := by
  unfold rate
  simp only [inv_div]
  simp only [div_eq_mul_inv]
  exact ((((Tiny.const (by norm_num : (0:ℝ) ≤ 1000)).mul hj).mul hh).mul
    (Tiny.const (inv_nonneg.mpr hθ.le)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tolerance_tiny (hθ : 0 < θ) (hj : Tiny (fun L => (J L:ℝ))) :
    Tiny (fun L => (tolerance θ (J L))⁻¹) := by
  unfold tolerance
  simp only [inv_div]
  simp only [div_eq_mul_inv]
  exact (((Tiny.const (by norm_num : (0:ℝ) ≤ 1000)).mul hj).mul
    (Tiny.const (inv_nonneg.mpr hθ.le)))
end
end Bounty.Regular82.DirectScale
end SourceDirectScaleCosts
section SourceDirectScaleTail
namespace Bounty.Regular82.DirectScale
open Real Filter
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tailCycles (L l : ℝ) : ℕ := 2 * (⌈(log L)^2/l⌉₊ + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def correction (K : ℝ) (H T : ℕ) : ℕ := ⌈K + (H:ℝ)*T⌉₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bank (E Q T H : ℕ) : ℕ := 100*(4*E*Q*T + H*T + 10)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_even (L l : ℝ) : Even (tailCycles L l) := even_two_mul _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_lower {l : ℝ} (L : ℝ) :
    2 * ((log L)^2/l) + 2 ≤ (tailCycles L l : ℝ) := by
  unfold tailCycles
  push_cast
  linarith only [Nat.le_ceil ((log L)^2/l)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_large {l : ℝ → ℝ} (hl : ∀ᶠ L in atTop, 0 < l L ∧ l L ≤ 1)
    (C : ℝ) : ∀ᶠ L in atTop, C ≤ (tailCycles L (l L) : ℝ) := by
  filter_upwards [hl,Real.tendsto_log_atTop.eventually (eventually_ge_atTop C),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with L h hc h1
  have h₂ := div_le_div_of_nonneg_left (sq_nonneg (log L)) h.1 h.2
  rw [div_one] at h₂
  nlinarith only [hc,h1,h₂,tail_lower (l:=l L) L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_rows {A : ℝ} (hA : 0 < A) :
    ∀ᶠ L in atTop, ∀ l : ℝ, 0 < l →
    2*(log (2000*(original A L:ℝ))/l)+1 ≤ (tailCycles L l:ℝ) := by
  filter_upwards [original_bounds hA,eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (log (2000*(A+1)))),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ))] with L hk hl h1 h2
  intro l h
  have hk' : 0 < (original A L:ℝ) := one_pos.trans_le hk.2.2
  have ht : log (2000*(original A L:ℝ)) ≤ (log L)^2 := by
    apply (Real.log_le_log (by positivity : 0 < 2000*(original A L:ℝ))
      (show 2000*(original A L:ℝ) ≤ 2000*(A+1)*L by linarith only [hk.2.1])).trans
    rw [Real.log_mul (by positivity) hl.ne']
    nlinarith only [h1,h2]
  linarith only [div_le_div_of_nonneg_right ht h.le,tail_lower (l:=l) L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_tiny {l : ℝ → ℝ} (hl : Tiny (fun L => (l L)⁻¹)) :
    Tiny (fun L => (tailCycles L (l L):ℝ)) := by
  unfold tailCycles
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,div_eq_mul_inv]
  exact (Tiny.const (by norm_num : (0:ℝ) ≤ 2)).mul
    (((Tiny.log.pow 2).mul hl).ceil.add (Tiny.const (by norm_num : (0:ℝ) ≤ 1)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bank_tiny {K : ℝ → ℝ} {H Q T : ℝ → ℕ}
    (hk : Tiny K) (hh : Tiny (fun L => (H L:ℝ)))
    (hq : Tiny (fun L => (Q L:ℝ))) (ht : Tiny (fun L => (T L:ℝ))) :
    Tiny (fun L => (bank (correction (K L) (H L) (T L)) (Q L) (T L) (H L):ℝ)) := by
  have he := (hk.add (hh.mul ht)).ceil
  unfold bank correction
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  exact (Tiny.const (by norm_num : (0:ℝ) ≤ 100)).mul
    ((((((Tiny.const (by norm_num : (0:ℝ) ≤ 4)).mul he).mul hq).mul ht).add (hh.mul ht)).add
      (Tiny.const (by norm_num : (0:ℝ) ≤ 10)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bank_conditions {K : ℝ} (H Q T : ℕ) (hK : 0 < K) :
    let E := correction K H T
    let f := bank E Q T H
    0 < E ∧ K + (H:ℝ)*T ≤ E ∧
      4 ∣ f ∧ 0 < 3*f ∧ 100*(4*E*Q*T+H*T+10) ≤ f := by
  intro E f
  have hl : K+(H:ℝ)*T ≤ E := Nat.le_ceil _
  have he : 0 < (E:ℝ) := lt_of_lt_of_le (by positivity) hl
  exact ⟨by exact_mod_cast he,hl,dvd_mul_of_dvd_left (by decide : 4 ∣ 100) _,
    by unfold f bank; positivity, le_rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem control_sizes {A : ℝ} (hA : 0 < A) {F Q T : ℝ → ℕ}
    (hf : Tiny (fun L => (F L:ℝ))) (hq : Tiny (fun L => (Q L:ℝ)))
    (ht : Tiny (fun L => (T L:ℝ))) :
    ∀ᶠ L in atTop, 3 * (F L:ℝ) ≤ (original A L:ℝ) ^ (1/128:ℝ) ∧
      (Q L:ℝ) * T L + 2 ≤ (original A L:ℝ) ^ (1/128:ℝ) := by
  exact (((Tiny.const (by norm_num : (0:ℝ) ≤ 3)).mul hf).original_le hA
    (by norm_num : (0:ℝ)<1/128)).and
      (((hq.mul ht).add (Tiny.const (by norm_num : (0:ℝ) ≤ 2))).original_le hA
        (by norm_num : (0:ℝ)<1/128))
end
end Bounty.Regular82.DirectScale
end SourceDirectScaleTail
section SourceDirectScaleSchedule
namespace Bounty.Regular82.DirectScale
open Filter Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Scheduled (k H J Q R T E f : ℕ) (θ β C : ℝ) : Prop where
  ready : Ready k J H R T f θ C
  even : Even R
  rows : 2 * (log (2000 * (k:ℝ)) / rate θ J H) + 1 ≤ R
  pieces : 2 * triangles θ ≤ R*J
  slack : budget H β + H ≤ θ*H*(↑(R*J):ℝ)
  correction_pos : 0 < E
  correction_size : budget H β + H*(↑(R*J):ℝ) ≤ E
  divisible : 4 ∣ f
  bank_size : 100*(4*E*Q*(R*J)+H*(R*J)+10) ≤ f
  bank_pos : 0 < 3*f
  bank_small : 3*(f:ℝ) ≤ (k:ℝ)^(1/128:ℝ)
  labels_small : (Q:ℝ)*(↑(R*J):ℝ)+2 ≤ (k:ℝ)^(1/128:ℝ)
variable {k H J Q R T E f : ℕ} {θ β C : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Scheduled.tail_count (p : Scheduled k H J Q R T E f θ β C) :
    T*J - (T-R)*J = R*J ∧ (T-R)*J + 2*triangles θ ≤ T*J ∧ Even (R*J) := by
  have h : (T-R)*J + R*J = T*J := by rw [← Nat.add_mul,Nat.sub_add_cancel p.ready.tail]
  have h' := p.pieces
  exact ⟨by omega,by omega,p.even.mul_right _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scheduled_eventually {A : ℝ} (hA : 0 < A) (hθ : 0 < θ) (ht : θ ≤ 1)
    (hb : 0 < β) (hC : 0 < C) {J H Q : ℝ → ℕ} {Z : ℝ → ℝ}
    (hJ : Small J) (hH : Small H) (hq : Small Q) (hz : Tiny Z)
    (hj : ∀ᶠ L in atTop, 0 < J L) (hh : ∀ᶠ L in atTop, 0 < H L)
    (hm : ∀ᶠ L in atTop, 100 ≤ θ * H L)
    (hz' : ∀ᶠ L in atTop, 0 < Z L) :
    ∀ᶠ L in atTop, ∃ R T E f : ℕ,
      Scheduled (original A L) (H L) (J L) (Q L) R T E f θ β C ∧
      (1 + H L * (original A L:ℝ))^(T*J L*J L) ≤ exp ((Z L)⁻¹*L) := by
  let l := fun L => rate θ (J L) (H L)
  let K := fun L => budget (H L) β
  let R := fun L => tailCycles L (l L)
  let Y := fun L => R L * J L
  let E := fun L => correction (K L) (H L) (Y L)
  let F := fun L => bank (E L) (Q L) (Y L) (H L)
  have hl : ∀ᶠ L in atTop, 0 < l L ∧ l L ≤ 1 := by
    filter_upwards [hj,hh] with L hj' hh'
    have h₁ : 1 ≤ (J L:ℝ) := by exact_mod_cast hj'
    have h₂ : 1 ≤ (H L:ℝ) := by exact_mod_cast hh'
    have hs := potential_window hθ ht h₁ h₂
    exact ⟨hs.1, (le_mul_of_one_le_right hs.1.le h₂).trans hs.2.2.1⟩
  have hR : Small R := tail_tiny (rate_tiny hθ hJ.tiny hH.tiny)
  have hY : Small Y := hR.mul hJ
  have hF : Small F := bank_tiny (budget_tiny hb hH.tiny) hH.tiny hq.tiny hY.tiny
  have hp := tail_large hl ((↑(2*triangles θ):ℝ))
  have hs := tail_large hl ((2/β+2)/θ)
  have hReady := ready_eventually hA hθ ht hC hJ hH hF hR hj hh hm
  filter_upwards [hp,hs,hl,hReady,tail_rows hA,control_sizes hA hF.tiny hq.tiny hY.tiny,
      message_bound hA hJ hH hj hh hz hz'] with L hp' hs' hl' hready hr hc hmsg
  have hle : R L ≤ Y L := by
    unfold Y
    simpa using Nat.mul_le_mul_left (R L) hready.owners
  have he : 2 * triangles θ ≤ R L := by exact_mod_cast hp'
  have hH' := hready.group_size
  have hK : 0 < K L := by unfold K budget; positivity
  have hθY : 2/β+2 ≤ θ*(Y L:ℝ) := by
    rw [mul_comm, ← div_le_iff₀ hθ]
    exact hs'.trans (by exact_mod_cast hle)
  have h1 := tail_slack hb (show 1 ≤ (H L:ℝ) by exact_mod_cast hH') hθY
  obtain ⟨h2,h3,h4,h5,h6⟩ := bank_conditions (H L) (Q L) (Y L) hK
  exact ⟨R L,cycles (original A L) (J L) (H L),E L,F L,
    ⟨hready,tail_even _ _,hr _ hl'.1,he.trans hle,h1,h2,h3,h4,h6,h5,hc.1,hc.2⟩,hmsg⟩
end
end Bounty.Regular82.DirectScale
end SourceDirectScaleSchedule
section SourceDirectScaleMarks
namespace Bounty.Regular82.DirectScale
open Real Filter
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def denominator (z H w : ℝ) := z * H * (w+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def blocks (A r : ℝ) : ℕ := ⌈4*(A+1)*r⌉₊
variable {A z H w γ L κ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mark_cost (hz : 0 < z) (hh : 0 < H) (hw : 0 ≤ w) :
    0 < denominator z H w ∧
    H * (denominator z H w)⁻¹ * w ≤ z⁻¹ ∧
    H * (denominator z H w)⁻¹ * log 2 ≤ z⁻¹ := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold denominator
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    linarith only [hw]
  · field_simp
    linarith only [hl,hw]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_floor {m h : ℕ} (hz : 0 < z) (hh : 0 < H) (hw : 0 ≤ w)
    (hl : 0 ≤ L) (hm : (m:ℝ) ≤ (denominator z H w)⁻¹ * L) (hh' : (h:ℝ) ≤ H) :
    exp (-(z⁻¹ * L)) ≤ (exp (-w))^(h*m) ∧
      (2:ℝ)^(h*m) ≤ exp (z⁻¹*L) := by
  obtain ⟨hd,h₁,h₂⟩ := mark_cost hz hh hw
  have hmh := mul_le_mul hh' hm (by positivity) hh.le
  have h1 := mul_le_mul_of_nonneg_right hmh hw
  have h2 := mul_le_mul_of_nonneg_right hmh (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  constructor
  · rw [← exp_nat_mul,exp_le_exp,Nat.cast_mul]
    linarith only [h1,mul_le_mul_of_nonneg_right h₁ hl]
  · rw [← exp_log (show (0:ℝ) < 2 by norm_num), ← exp_nat_mul,exp_le_exp,Nat.cast_mul]
    linarith only [h2,mul_le_mul_of_nonneg_right h₂ hl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blocks_charge {r : ℝ} (ha : 0 < A) (hr : 0 < r) (hl : 1 ≤ L) :
    0 < blocks A r ∧ 4 * (original A L:ℝ) ≤ blocks A r * (r⁻¹ * L) := by
  have hl' : 0 < L := by linarith only [hl]
  have hr' : 4*(A+1)*r ≤ (blocks A r:ℝ) := Nat.le_ceil _
  have hu : (original A L:ℝ) < A*L+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 4*(A+1)*r) hr'),?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ r⁻¹*L))
  rw [← mul_assoc,mul_assoc (4 * _),mul_inv_cancel₀ hr.ne',mul_one]
  linarith only [hl,hu]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blocks_tiny {Z F W : ℝ → ℝ} (ha : 0 < A)
    (hz : Tiny Z) (hf : Tiny F) (hw : Tiny W) :
    Tiny (fun L => (blocks A (denominator (Z L) (F L) (W L)) : ℝ)) :=
  ((Tiny.const (by positivity : 0 ≤ 4*(A+1))).mul
    ((hz.mul hf).mul (hw.add (Tiny.const (by norm_num : (0:ℝ) ≤ 1))))).ceil
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tagCount (H : ℕ) (b u : ℝ) : ℕ :=
  H + ⌈8 * (H + (H:ℝ)^3) * b * u⌉₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tagCost {h : ℕ} {b ε : ℝ} (hh : 0 < h) (hb : 0 ≤ b) (he : 0 < ε) :
    h ≤ tagCount h b ε⁻¹ ∧
    (h:ℝ)*(b/tagCount h b ε⁻¹) +
      h*(h*(h*(b/tagCount h b ε⁻¹))) < ε/4 := by
  have hl : h ≤ tagCount h b ε⁻¹ := Nat.le_add_right _ _
  have hq : 0 < (tagCount h b ε⁻¹:ℝ) := by exact_mod_cast hh.trans_le hl
  have hb' : 8*(h+(h:ℝ)^3)*b*ε⁻¹ ≤ (tagCount h b ε⁻¹:ℝ) := by
    unfold tagCount
    rw [Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (by positivity))
  rw [← div_eq_mul_inv, div_le_iff₀ he] at hb'
  refine ⟨hl, ?_⟩
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
    ← add_div, div_lt_iff₀ hq]
  linarith only [hb',mul_pos hq he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tags_tiny {F : ℝ → ℕ} {B U : ℝ → ℝ}
    (hf : Tiny (fun L => (F L:ℝ))) (hb : Tiny B) (hu : Tiny U) :
    Tiny (fun L => (tagCount (F L) (B L) (U L):ℝ)) := by
  unfold tagCount
  simp only [Nat.cast_add]
  exact hf.add ((((Tiny.const (by norm_num : (0:ℝ) ≤ 8)).mul
    (hf.add (hf.pow 3))).mul hb).mul hu).ceil
end
end Bounty.Regular82.DirectScale
end SourceDirectScaleMarks
section SourceDirectScaleGlobal
namespace Bounty.Regular82.DirectScale
open Filter Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tagFactor (H ε : ℝ) := 2 * H^2 * (H+1) * (100 * ε⁻¹)^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tagFactor_tiny {H e : ℝ → ℝ} (hh : Tiny H)
    (he : Tiny (fun L => (e L)⁻¹)) :
    Tiny (fun L => tagFactor (H L) (e L)) :=
  (((Tiny.const (by norm_num : (0:ℝ) ≤ 2)).mul (hh.pow 2)).mul
    (hh.add (Tiny.const (by norm_num : (0:ℝ) ≤ 1)))).mul
      (((Tiny.const (by norm_num : (0:ℝ) ≤ 100)).mul he).pow 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tagFactor_bound {d H : ℕ} {ε Q : ℝ}
    (hd : 2*d ≤ H) (he : 0 < ε) (hq : 0 < Q) :
    let κ := ε/100
    (2*d+1 : ℝ)/κ * (4*d/(κ*Q)) ≤ tagFactor H ε/Q ∧
    (2*d+1 : ℝ)/κ * (2*(Nat.choose (2*d) 2 : ℝ)/(κ*Q)) ≤ tagFactor H ε/Q := by
  intro κ
  have hd' : 2*(d:ℝ) ≤ H := by exact_mod_cast hd
  have hc : (Nat.choose (2*d) 2 : ℝ) ≤ (H:ℝ)^2 := by
    exact_mod_cast (Nat.choose_le_pow (2*d) 2).trans (Nat.pow_le_pow_left hd 2)
  have h1 : 2*(d:ℝ) ≤ (H:ℝ)^2 :=
    hd'.trans (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) H)
  have hk : 0 < κ := by unfold κ; positivity
  have aux (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ (H:ℝ)^2) :
      (2*d+1 : ℝ)/κ * (2*x/(κ*Q)) ≤ tagFactor H ε/Q := by
    calc
      _ ≤ ((H:ℝ)+1)/κ * (2*(H:ℝ)^2/(κ*Q)) := by gcongr
      _ = _ := by unfold tagFactor κ; field_simp
  refine ⟨?_, aux _ (by positivity) hc⟩
  simpa only [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num] using aux (2*d) (by positivity) h1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Choices (L ρ τ C w : ℝ) (k H J Q R T E f : ℕ) : Prop where
  schedule : Scheduled k H J Q R T E f (ρ/100) (ρ/10) C
  charge : 4*(k:ℝ) ≤ J * ((denominator (4096*τ⁻¹) H w)⁻¹*L)
  cost : 0 < denominator (4096*τ⁻¹) H w
  tags : H ≤ Q
  repeats :
    let ε := tolerance (ρ/100) J
    let b := tagFactor H ε
    (H:ℝ)*(b/Q) + H*(H*(H*(b/Q))) < ε/4
  messages : (1 + H*(k:ℝ))^(T*J*J) ≤ exp ((τ/4096)*L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choices {A ρ C : ℝ} {H : ℝ → ℕ} {τ W : ℝ → ℝ}
    (ha : 0 < A) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hc : 0 < C)
    (ht : ∀ᶠ L in atTop, 0 < τ L) (ht' : Tiny (fun L => (τ L)⁻¹))
    (hh : Small H) (hm : ∀ᶠ L in atTop, 100 ≤ ρ/100 * H L) (hw : Tiny W) :
    ∀ᶠ L in atTop, ∃ J Q R T E f : ℕ,
      Choices L ρ (τ L) C (W L) (original A L) (H L) J Q R T E f := by
  let Z := fun L => 4096*(τ L)⁻¹
  let r := fun L => denominator (Z L) (H L) (W L)
  let J := fun L => blocks A (r L)
  let e := fun L => tolerance (ρ/100) (J L)
  let b := fun L => tagFactor (H L) (e L)
  let Q := fun L => tagCount (H L) (b L) (e L)⁻¹
  have hθ : 0 < ρ/100 := by positivity
  have hθ' : ρ/100 ≤ 1 := by linarith only [hr']
  have hz : Tiny Z := (Tiny.const (show (0:ℝ) ≤ 4096 by norm_num)).mul ht'
  have hz' : ∀ᶠ L in atTop, 0 < Z L := by
    filter_upwards [ht] with L h
    unfold Z
    positivity
  have hH : ∀ᶠ L in atTop, 0 < H L := by
    filter_upwards [hm] with L h
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at h
    norm_num at h
  have hd : ∀ᶠ L in atTop, 0 < r L := by
    filter_upwards [hz',hH,hw 1 one_pos] with L h₁ h₂ h₃
    exact (mark_cost h₁ (by positivity : 0 < (H L:ℝ)) h₃.1).1
  have hJ : Small J := blocks_tiny ha hz hh.tiny hw
  have hj : ∀ᶠ L in atTop, 0 < J L := by
    filter_upwards [hd,eventually_ge_atTop (1:ℝ)] with L h₁ h₂
    exact (blocks_charge ha h₁ h₂).1
  have he : Tiny (fun L => (e L)⁻¹) := tolerance_tiny hθ hJ.tiny
  have hb : Tiny b := tagFactor_tiny hh.tiny he
  have hq : Small Q := tags_tiny hh.tiny hb he
  have hsch := scheduled_eventually ha hθ hθ' (show 0 < ρ/10 by positivity) hc hJ
    hh hq hz hj hH hm hz'
  filter_upwards [hsch,hd,hj,hH,hb 1 one_pos,eventually_ge_atTop (1:ℝ)]
    with L hsch hd hj hH hb hL
  obtain ⟨R,T,E,f,hs,hmsg⟩ := hsch
  have he' : 0 < e L := by unfold e tolerance; positivity
  obtain ⟨h₁,h₂⟩ := tagCost hH hb.1 he'
  have hid : (Z L)⁻¹ = τ L / 4096 := by unfold Z; rw [mul_inv_rev,inv_inv,div_eq_mul_inv]
  rw [hid] at hmsg
  exact ⟨J L,Q L,R,T,E,f,hs,(blocks_charge ha hd hL).2,hd,h₁,h₂,hmsg⟩
end
end Bounty.Regular82.DirectScale
end SourceDirectScaleGlobal
section SourceControlPlace
namespace Bounty.Regular82.Control
open scoped Classical
open Finset Update
noncomputable section
variable {V U Q Z X T P : Type} [Fintype P] {c : T → Bool} {g m E : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def zipTags (tag : U → (Z ↪ Q)) : U × Z ↪ U × Q where
  toFun i := (i.1, tag i.1 i.2)
  inj' := by
    rintro ⟨u,z⟩ ⟨v,y⟩ h
    change (u,tag u z) = (v,tag v y) at h
    obtain ⟨hu,hz⟩ := Prod.mk.inj h
    subst v
    exact congrArg (fun z => (u,z)) ((tag u).injective hz)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem balanced_colors (U Q Z : Type) [Fintype U] [Fintype Z]
    (he : Even (Fintype.card U)) :
    ∃ c : U × Q → Bool, ∀ tag : U → (Z ↪ Q), Balanced c (zipTags tag)
      (Fintype.card U / 2 * Fintype.card Z) := by
  obtain ⟨k,hk⟩ := he
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq (show k ≤ (Finset.card (univ : Finset U)) by
    rw [card_univ,hk]; omega)
  have hb (b : Bool) : (∑ i, if decide (i ∈ S) = b then (1 : ℤ) else 0) = k := by
    cases b
    · have h : (Finset.card (univ.filter (fun i => i ∉ S))) = k := by
        have h' := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ S)
        simp only [filter_mem_eq_inter, univ_inter, card_univ, hs, hk] at h'
        omega
      calc
        _ = ∑ i, if i ∉ S then (1 : ℤ) else 0 := by
          apply sum_congr rfl
          intro i _
          by_cases hi : i ∈ S <;> simp [hi]
        _ = _ := by rw [sum_boole, h]
    · simp [hs]
  refine ⟨fun i => decide (i.1 ∈ S), ?_⟩
  intro tag b
  rw [Fintype.sum_prod_type]
  change (∑ i, ∑ _ : Z, if decide (i ∈ S) = b then (1 : ℤ) else 0) = _
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hb,
    show Fintype.card U / 2 = k by omega]
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def words (B : Bank T P c g m E) : T ⊕ Bool → P × Variant → Prop :=
  Sum.elim B.word fun b _ => b = true
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Supports (G : SimpleGraph V) (R : Finset V) (B : Bank T P c g m E)
    (a : P × Variant ↪ V) (M : T ⊕ Bool → Finset V) : Prop where
  vertices : ∀ u, a u ∈ R
  graph : ∀ u v, G.Adj (a u) (a v) ↔ B.graph.Adj u v
  subset : ∀ t, M t ⊆ R
  disjoint : Pairwise (Function.onFun Disjoint M)
  outside : ∀ t, ∀ y ∈ M t, ∀ u, a u ≠ y ∧ (G.Adj (a u) y ↔ words B t u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TagPools.supported {G : SimpleGraph V} {R : Finset V} {B : Bank T P c g m E}
    {ρ size error : ℝ} (h : TagPools G R B.graph (words B) ρ size error) :
    ∃ a M p, Supports G R B a M ∧
      (∀ s t, (Finset.card (M s)) = (Finset.card (M t))) ∧ (∀ t, size ≤ ((Finset.card (M t)) : ℝ)) ∧
      ρ / 2 ≤ p ∧ p ≤ 1 - ρ / 2 ∧
      ∀ s t, ∀ x ∈ M s, |links G (M t) x - p * (Finset.card (M t))| ≤ error * (Finset.card (M t)) := by
  obtain ⟨a,M,p,ha,hg,hr,hc,hs,hdis,hout,hp⟩ := h
  exact ⟨a,M,p,⟨ha,hg,hr,hdis,hout⟩,hc,hs,hp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Supports.placed [Fintype X] [Fintype Z]
    {N B : ℕ} {G : SimpleGraph V} {R : Finset V}
    {c : ↥(tails N B) × Q → Bool}
    {bank : Bank (↥(tails N B) × Q) P c g m E}
    {a : P × Variant ↪ V} {M : (↥(tails N B) × Q) ⊕ Bool → Finset V}
    (h : Supports G R bank a M) (x : X → V) (w : Fin N → Z → V) (full : X → Bool)
    (tag : ↥(tails N B) → (Z ↪ Q)) (hc : Balanced c (zipTags tag) g)
    (hx : ∀ i, x i ∈ M (.inr (full i)))
    (hb : ∀ i : Fin N, i.val < B → ∀ z, w i z ∈ M (.inr false))
    (ht : ∀ i : ↥(tails N B), ∀ z, w i.val z ∈ M (.inl (i,tag i z)))
    (hxi : Function.Injective x) (hwi : ∀ i : Fin N, i.val < B → Function.Injective (w i))
    (hwx : ∀ i : Fin N, i.val < B → ∀ z j, w i z ≠ x j)
    (hww : ∀ i j : Fin N, i < j → j.val < B → ∀ z z', w j z ≠ w i z') :
    Placed G x w B bank a full ∧ ∀ i, labels B x w i ∈ R := by
  let K : NonTail X Z N B ⊕ Tail Z N B → (↥(tails N B) × Q) ⊕ Bool :=
    Sum.elim (fun y => .inr (marked B N Z full y)) (fun i => .inl (zipTags tag i))
  have hm (i) : labels B x w i ∈ M (K i) := by
    rcases i with (y|⟨i,z⟩)|⟨i,z⟩
    · exact hx y
    · exact hb i.val (mem_filter.mp i.property).2 z
    · exact ht i z
  have hkey (i j) (heq : labels B x w i = labels B x w j) : K i = K j := by
    by_contra hn
    exact disjoint_left.mp (h.disjoint hn) (hm i) (heq.symm ▸ hm j)
  refine ⟨⟨?_, fun i u => (h.outside _ _ (hm i) u).1.symm, ?_, zipTags tag, hc, ?_⟩,
    fun i => h.subset _ (hm i)⟩
  · intro i j heq
    have hk := hkey i j heq
    rcases i with i|i <;> rcases j with j|j
    · rcases i with y|⟨i,z⟩ <;> rcases j with y'|⟨j,z'⟩
      · exact congrArg Sum.inl (congrArg Sum.inl (hxi heq))
      · exact False.elim (hwx j.val (mem_filter.mp j.property).2 z' y heq.symm)
      · exact False.elim (hwx i.val (mem_filter.mp i.property).2 z y' heq)
      · have hi : i.val.val < B := (mem_filter.mp i.property).2
        have hj : j.val.val < B := (mem_filter.mp j.property).2
        rcases lt_trichotomy i.val j.val with hlt|he|hgt
        · exact False.elim (hww _ _ hlt hj z' z heq.symm)
        · have hh := Subtype.ext he
          subst j
          have hh' : z = z' := hwi _ hi heq
          subst z'
          rfl
        · exact False.elim (hww _ _ hgt hi z z' heq)
    · cases hk
    · cases hk
    · exact congrArg Sum.inr ((zipTags tag).injective (Sum.inl.inj hk))
  · intro y u
    rw [G.adj_comm]
    exact (h.outside _ _ (hm (.inl y)) u).2
  · intro z u
    rw [G.adj_comm]
    exact (h.outside _ _ (hm (.inr z)) u).2
end
end Bounty.Regular82.Control
end SourceControlPlace
section SourceControlScale
namespace Bounty.Regular82.Control
open Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Scale (n x l : ℕ) (ρ σ size error : ℝ) where
  j : ℕ
  a : ℕ
  r : ℝ
  u : ℝ
  δ : ℝ
  η : ℝ
  hj : 0 < j
  ha : 0 < a
  h1 : 1 ≤ (ρ / 2)^(j*x) * n
  hb : (n : ℝ) ^ (1 - σ) ≤ (ρ / 2)^(j*x) * n
  hex : 2 ^ (j*x) * (n : ℝ) ^ (1 / 5 : ℝ) < (ρ / 2)^(j*x) * n
  hc : (l : ℝ)^j * a ≤ (ρ / 2)^(j*x) * n
  hr : 0 < r
  hu : 0 < u
  hu' : u ≤ 1
  hη : 0 < η
  hη' : 4 * η * l ≤ 1
  he : 2 * (l : ℝ) * (1 / r + j * u^2 + 1) ≤ j * u * δ
  hd : 2 * r + δ ≤ η^2
  hs : 2 * (l : ℝ) * size * exp (1 / r) ≤ (l : ℝ)^j * a
  hs' : 1 ≤ r * size
  hs1 : (n : ℝ) ^ (1 - σ) ≤ size
  hs2 : (n : ℝ) ^ (1 / 5 : ℝ) < size
  herr : 12 * η * l ≤ error
  herr' : error ≤ ρ / 2
end
end Bounty.Regular82.Control
end SourceControlScale
section SourceControlAssembly
namespace Bounty.Regular82.Control
open scoped Classical
open Finset
noncomputable section
variable {V X A : Type} [Fintype X] [Fintype A] {ρ σ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def traces (G : SimpleGraph V) (R : Finset V) (s : Finset X) (e : X → V)
    (w : X → Bool) : Finset V :=
  R.filter fun y => ∀ x ∈ s, e x ≠ y ∧ (G.Adj (e x) y ↔ w x = true)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def exceptional (G : SimpleGraph V) (R S : Finset V) (ρ : ℝ) :=
  R.filter fun x => (degIn G S x : ℝ) < ρ * (Finset.card S) ∨ ((Finset.card S) : ℝ) - degIn G S x < ρ * (Finset.card S)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem few_exceptional (G : SimpleGraph V) (R S : Finset V)
    (hR : Pool.Rich5 G R ρ σ) (hs : S ⊆ R) (hb : ((Finset.card R) : ℝ) ^ (1 - σ) ≤ (Finset.card S)) :
    ((Finset.card (exceptional G R S ρ)) : ℝ) ≤ ((Finset.card R) : ℝ) ^ (1 / 5 : ℝ) := by
  specialize hR S (show (S : Set V) ⊆ R from fun _ hx => hs hx)
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset] at hR
  rw [← Set.ncard_coe_finset]
  have h : (exceptional G R S ρ : Set V) = {x | x ∈ (R : Set V) ∧
      ((degIn G S x : ℝ) < ρ * (Finset.card S) ∨ ((Finset.card S) : ℝ) - degIn G S x < ρ * (Finset.card S))} := by
    ext x
    simp [exceptional]
  rw [h]
  exact hR hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split_size (G : SimpleGraph V) (R S : Finset V) (b : Bool) (x : V)
    (hx : x ∈ R) (h : x ∉ exceptional G R S ρ) :
    ρ * (Finset.card S) - 1 ≤ ((Finset.card ((S.filter fun y => G.Adj x y ↔ b = true).erase x)) : ℝ) := by
  simp only [exceptional, mem_filter, hx, true_and, not_or, not_lt] at h
  have he : degIn G S x = (Finset.card (S.filter (G.Adj x))) := by
    rw [degIn, ← Set.ncard_coe_finset]
    congr 1
    ext y
    simp
  rw [he] at h
  have hk (W : Finset V) : ((Finset.card W) : ℝ) - 1 ≤ (Finset.card (W.erase x)) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show (Finset.card W) ≤ (Finset.card (W.erase x)) + 1 by
      by_cases h' : x ∈ W
      · rw [card_erase_of_mem h']; omega
      · rw [erase_eq_of_notMem h']; omega)
  refine le_trans ?_ (hk _)
  cases b
  · simp
    have hb : ((Finset.card (S.filter (G.Adj x))) : ℝ) + (Finset.card (S.filter fun y => ¬ G.Adj x y)) = (Finset.card S) :=
      by exact_mod_cast card_filter_add_card_filter_not (s := S) (G.Adj x)
    linarith
  · simpa using h.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def capacity (R : Finset V) (ρ : ℝ) (k : ℕ) : ℝ := (ρ / 2)^k * (Finset.card R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem embed_step (G : SimpleGraph V) (R : Finset V)
    (s : Finset X) (e : X → V)
    (a : X) (ha : a ∉ s) (v : V) (hv : v ∈ R)
    (hs : ∀ w, capacity R ρ (Finset.card s) ≤ (Finset.card (traces G R s e w)))
    (h1 : 1 ≤ capacity R ρ (Finset.card (insert a s))) (hr : 0 < ρ)
    (he : ∀ w, v ∉ exceptional G R (traces G R s e w) ρ) :
    ∀ w, capacity R ρ (Finset.card (insert a s)) ≤
      (Finset.card (traces G R (insert a s) (Function.update e a v) w)) := by
  intro w
  let S := traces G R s e w
  let W := (S.filter fun y => G.Adj v y ↔ w a = true).erase v
  have hw : W ⊆ traces G R (insert a s) (Function.update e a v) w := by
    intro y hy
    obtain ⟨hyv, hys⟩ := mem_erase.mp hy
    obtain ⟨hyS, hadj⟩ := mem_filter.mp hys
    obtain ⟨hyR, ht⟩ := mem_filter.mp hyS
    refine mem_filter.mpr ⟨hyR, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with hja|hj
    · subst j
      rw [Function.update_self]
      exact ⟨Ne.symm hyv, hadj⟩
    · rw [Function.update_of_ne (show j ≠ a from fun h => ha (h ▸ hj))]
      exact ht j hj
  refine le_trans ?_ (show ((Finset.card W) : ℝ) ≤ _ by exact_mod_cast card_le_card hw)
  refine le_trans ?_ (split_size G R S (w a) v hv (he w))
  have hk : capacity R ρ (Finset.card (insert a s)) = ρ / 2 * capacity R ρ (Finset.card s) := by
    rw [capacity, card_insert_of_notMem ha, pow_succ, capacity]
    ring
  change _ ≤ ρ * (Finset.card (traces G R s e w)) - 1
  linarith only [hk, h1, mul_le_mul_of_nonneg_left (hs w) hr.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_embed_aux [Nonempty V] (G : SimpleGraph V) (R : Finset V)
    (H : SimpleGraph X) (hR : Pool.Rich5 G R ρ σ) (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (h1 : 1 ≤ capacity R ρ (Fintype.card X))
    (hb : ((Finset.card R) : ℝ) ^ (1 - σ) ≤ capacity R ρ (Fintype.card X))
    (hex : 2 ^ Fintype.card X * ((Finset.card R) : ℝ) ^ (1 / 5 : ℝ) < capacity R ρ (Fintype.card X))
    (s : Finset X) :
    ∃ e : X → V, Set.InjOn e s ∧ (∀ x ∈ s, e x ∈ R) ∧
      (∀ x ∈ s, ∀ y ∈ s, G.Adj (e x) (e y) ↔ H.Adj x y) ∧
      ∀ w, capacity R ρ (Finset.card s) ≤ (Finset.card (traces G R s e w)) := by
  have hcap (s : Finset X) : capacity R ρ (Fintype.card X) ≤ capacity R ρ (Finset.card s) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) (by linarith)
      (card_le_univ s)) (Nat.cast_nonneg _)
  induction s using Finset.induction_on with
  | empty =>
    let v := Classical.choice (inferInstance : Nonempty V)
    exact ⟨fun _ => v, by simp, by simp, by simp, fun _ => by simp [traces, capacity]⟩
  | @insert a s ha ih =>
    obtain ⟨e, hi, he, hg, hs⟩ := ih
    let bad (w : X → Bool) := exceptional G R (traces G R s e w) ρ
    have hex' : ((Finset.card (univ.biUnion bad)) : ℝ) < capacity R ρ (Finset.card s) := by
      calc
        _ ≤ ∑ w, ((Finset.card (bad w)) : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ _ : X → Bool, ((Finset.card R) : ℝ) ^ (1 / 5 : ℝ) := by
          apply sum_le_sum
          intro w _
          exact few_exceptional G R _ hR (filter_subset _ _) (hb.trans ((hcap _).trans (hs w)))
        _ = _ := by simp
        _ < _ := hex.trans_le (hcap _)
    let spec (x : X) := decide (H.Adj x a)
    obtain ⟨v, hv, hne⟩ := exists_mem_notMem_of_card_lt_card
      (show (Finset.card (univ.biUnion bad)) < (Finset.card (traces G R s e spec)) by exact_mod_cast hex'.trans_le (hs spec))
    obtain ⟨hvR, hv⟩ := mem_filter.mp hv
    have hc (x : X) (hx : x ∈ s) : e x ≠ v ∧ (G.Adj (e x) v ↔ H.Adj x a) := by
      simpa [spec] using hv x hx
    have hge (x : X) (hx : x ∈ s) : Function.update e a v x = e x :=
      Function.update_of_ne (show x ≠ a from fun h => ha (h ▸ hx)) _ _
    refine ⟨Function.update e a v, ?_, ?_, ?_,
      embed_step G R s e a ha v hvR hs (h1.trans (hcap _)) hr
        (fun w h => hne (mem_biUnion.mpr ⟨w, mem_univ _, h⟩))⟩
    · intro x hx y hy h
      rcases mem_insert.mp hx with rfl|hxx <;> rcases mem_insert.mp hy with rfl|hyy
      · rfl
      · rw [Function.update_self, hge _ hyy] at h
        exact False.elim ((hc _ hyy).1 h.symm)
      · rw [Function.update_self, hge _ hxx] at h
        exact False.elim ((hc _ hxx).1 h)
      · exact hi hxx hyy (by rwa [hge _ hxx, hge _ hyy] at h)
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · simpa using hvR
      · rw [hge _ hx]
        exact he _ hx
    · intro x hx y hy
      rcases mem_insert.mp hx with rfl|hxx <;> rcases mem_insert.mp hy with rfl|hyy
      · simp
      · rw [Function.update_self, hge _ hyy, G.adj_comm, H.adj_comm]
        exact (hc _ hyy).2
      · rw [Function.update_self, hge _ hxx]
        exact (hc _ hxx).2
      · rw [hge _ hxx, hge _ hyy]
        exact hg _ hxx _ hyy
end
end Bounty.Regular82.Control
namespace Bounty.Regular82.Control
open scoped Classical
open Finset Real
noncomputable section
variable {J L A : Type} [Fintype J] [Fintype L] [Fintype A]
  {u R : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Trials (J L A : Type) := (J → L) × A
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_coord (hu : 0 < u) (hu' : u ≤ 1) (f : L → ℝ)
    (h : ∀ t, |f t| ≤ 1) (hz : ∑ t, f t = 0) :
    (∑ t, exp (u * f t)) ≤ Fintype.card L * exp (u^2) := by
  calc
    _ ≤ ∑ t, (exp (u^2) + u * f t) := by
      apply sum_le_sum
      intro t _
      have hb : |u * f t| ≤ u := by
        rw [abs_mul, abs_of_pos hu]
        exact mul_le_of_le_one_right hu.le (h t)
      have h1 := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (hb.trans hu'))
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at h2
      linarith [add_one_le_exp (u^2)]
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hz]; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_trials (A : Type) [Fintype A] (hu : 0 < u) (hu' : u ≤ 1)
    (f : J → L → ℝ) (h : ∀ j t, |f j t| ≤ 1) (hz : ∀ j, ∑ t, f j t = 0) :
    (∑ y : Trials J L A, exp (u * ∑ j, f j (y.1 j))) ≤
      Fintype.card (Trials J L A) * exp (Fintype.card J * u^2) := by
  have h' : (∑ y : J → L, exp (u * ∑ j, f j (y j))) ≤
      (Fintype.card L * exp (u^2)) ^ Fintype.card J := by
    simp_rw [mul_sum, exp_sum]
    rw [← Fintype.prod_sum (fun j t => exp (u * f j t))]
    simpa using prod_le_prod₀ (s := univ) (fun j _ => sum_nonneg
        (fun t _ => (exp_pos (u * f j t)).le))
      (fun j _ => exp_coord hu hu' (f j) (h j) (hz j))
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) (Fintype.card A))).trans ?_
  simp [Trials, mul_pow, Real.exp_nat_mul, mul_assoc, mul_comm, mul_left_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_test (hu : 0 < u) (hu' : u ≤ 1) (hR : 0 ≤ R)
    (U S : Finset (Trials J L A)) (hS : S ⊆ U)
    (hU : Fintype.card (Trials J L A) * exp (Fintype.card J * u^2) ≤ (Finset.card U) * exp R)
    (f : J → L → ℝ) (h : ∀ j t, |f j t| ≤ 1) (hz : ∀ j, ∑ t, f j t = 0) :
    u * (∑ j, ∑ y ∈ S, f j (y.1 j)) ≤ (R + 1) * (Finset.card U) := by
  let F (y : Trials J L A) := u * ∑ j, f j (y.1 j)
  have hexp : (∑ y ∈ S, exp (F y - R)) ≤ (Finset.card U) := by
    simp_rw [exp_sub, ← sum_div]
    apply (div_le_iff₀ (exp_pos _)).mpr
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun y _ _ => (exp_pos (F y)).le)).trans ((exp_trials A hu hu' f h hz).trans hU)
  have hpoint : (∑ y ∈ S, F y) ≤ ∑ y ∈ S, (exp (F y - R) + R) := by
    exact sum_le_sum (fun y _ => by linarith [add_one_le_exp (F y - R)])
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hpoint
  rw [sum_comm, mul_sum]
  have hn : ((Finset.card S) : ℝ) ≤ (Finset.card U) := by exact_mod_cast card_le_card hS
  change (∑ y ∈ S, F y) ≤ _
  linarith [mul_le_mul_of_nonneg_right hn hR]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fibre (S : Finset (Trials J L A)) (j : J) (t : L) :=
  S.filter (fun y => y.1 j = t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def deviation (S : Finset (Trials J L A)) (j : J) (t : L) : ℝ :=
  |((Finset.card (fibre S j t)) : ℝ) - (Finset.card S) / (Fintype.card L : ℝ)|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trial_deviation [Nonempty L] (hu : 0 < u) (hu' : u ≤ 1) (hR : 0 ≤ R)
    (U S : Finset (Trials J L A)) (hS : S ⊆ U)
    (hU : Fintype.card (Trials J L A) * exp (Fintype.card J * u^2) ≤ (Finset.card U) * exp R)
    (t : L) : u * (∑ j, deviation S j t) ≤ (R + 1) * (Finset.card U) := by
  let l := (Fintype.card L : ℝ)
  have hl : 1 ≤ l := by unfold l; exact_mod_cast (show 1 ≤ Fintype.card L from Fintype.card_pos)
  have hl' : 0 < l := by linarith
  let d (j : J) := ((Finset.card (fibre S j t)) : ℝ) - (Finset.card S) / l
  let b (j : J) : ℝ := if 0 ≤ d j then 1 else -1
  let f (j : J) (v : L) := b j * ((if v = t then (1 : ℝ) else 0) - 1 / l)
  have hb (j : J) : |b j| = 1 := by unfold b; split <;> simp
  have hf (j : J) (v : L) : |f j v| ≤ 1 := by
    unfold f
    rw [abs_mul, hb, one_mul]
    have h0 : 0 < 1 / l := by positivity
    have h1 : 1 / l ≤ 1 := one_div_le_one_div_of_le (by norm_num) hl |>.trans (by norm_num)
    rw [abs_le]
    split <;> constructor <;> linarith
  have hz (j : J) : ∑ v, f j v = 0 := by
    unfold f
    rw [← mul_sum, sum_sub_distrib]
    simp [← show l = (Fintype.card L : ℝ) from rfl, hl'.ne']
  have he (j : J) : deviation S j t = ∑ y ∈ S, f j (y.1 j) := by
    unfold f
    rw [← mul_sum, sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul]
    change |d j| = b j * (((Finset.card (fibre S j t)) : ℝ) - (Finset.card S) * (1 / l))
    rw [← mul_div_assoc, mul_one]
    change |d j| = b j * d j
    unfold b
    split
    · rw [one_mul, abs_of_nonneg ‹_›]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge ‹_›)]
  simp_rw [he]
  exact sum_test hu hu' hR U S hS hU f hf hz
end
end Bounty.Regular82.Control
namespace Bounty.Regular82.Control
open scoped Classical
open Finset Real
noncomputable section
variable {J L A : Type} [Fintype J] [Fintype L] [Fintype A] [Nonempty L]
  {u R r η δ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def loss (G : SimpleGraph (Trials J L A)) (U : Finset (Trials J L A)) (j : J)
    (x : Trials J L A) : ℝ :=
  ∑ t, (deviation U j t + deviation (nbr G U x) j t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loss_bound (hu : 0 < u) (hu' : u ≤ 1) (hR : 0 ≤ R)
    (G : SimpleGraph (Trials J L A)) (U : Finset (Trials J L A))
    (hU : Fintype.card (Trials J L A) * exp (Fintype.card J * u^2) ≤ (Finset.card U) * exp R)
    (x : Trials J L A) :
    u * (∑ j, loss G U j x) ≤ Fintype.card L * (2 * (R + 1) * (Finset.card U)) := by
  unfold loss
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ _ : L, (2 * (R + 1) * (Finset.card U)) := by
      apply sum_le_sum
      intro t _
      rw [sum_add_distrib, mul_add]
      have h := trial_deviation hu hu' hR U U (Subset.refl _) hU t
      have h' := trial_deviation hu hu' hR U (nbr G U x) (filter_subset _ _) hU t
      linarith
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cost (G : SimpleGraph (Trials J L A)) (U : Finset (Trials J L A)) (j : J)
    (x : Trials J L A) : ℝ := loss G U j x + |links G U x - density G U * (Finset.card U)|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pick_trial [Nonempty J] (hu : 0 < u) (hu' : u ≤ 1) (hR : 0 ≤ R)
    (G : SimpleGraph (Trials J L A)) (U : Finset (Trials J L A))
    (hU : Fintype.card (Trials J L A) * exp (Fintype.card J * u^2) ≤ (Finset.card U) * exp R)
    (hd : (∑ x ∈ U, |links G U x - density G U * (Finset.card U)|) ≤ (1 + r * (Finset.card U)) * (Finset.card U))
    (he : 2 * Fintype.card L * (R + 1) ≤ Fintype.card J * u * δ)
    (hc : (1 + r * (Finset.card U)) * (Finset.card U) + δ * (Finset.card U)^2 ≤ η^2 * (Finset.card U)^2) :
    ∃ j, (∑ x ∈ U, cost G U j x) ≤ η^2 * (Finset.card U)^2 := by
  obtain ⟨j, _, hj⟩ := exists_min_image (univ : Finset J) (fun j => ∑ x ∈ U, loss G U j x)
    univ_nonempty
  have hmin : (Fintype.card J : ℝ) * (∑ x ∈ U, loss G U j x) ≤ ∑ i, ∑ x ∈ U, loss G U i x := by
    simpa using sum_le_sum hj
  have hsum : u * (∑ i, ∑ x ∈ U, loss G U i x) ≤
      ((Finset.card U) : ℝ) * (Fintype.card L * (2 * (R + 1) * (Finset.card U))) := by
    rw [sum_comm, mul_sum]
    simpa using sum_le_sum (s := U) (fun x _ => loss_bound hu hu' hR G U hU x)
  have hl : (∑ x ∈ U, loss G U j x) ≤ δ * (Finset.card U)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < u * Fintype.card J by positivity)
    linarith only [mul_le_mul_of_nonneg_left hmin hu.le, hsum,
      mul_le_mul_of_nonneg_right he (sq_nonneg ((Finset.card U) : ℝ))]
  refine ⟨j, ?_⟩
  unfold cost
  rw [sum_add_distrib]
  linarith
omit [Fintype J] [Fintype A] [Nonempty L] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loss_le_cost (G : SimpleGraph (Trials J L A)) (U : Finset (Trials J L A))
    (j : J) (x : Trials J L A) (t : L) :
    deviation U j t + deviation (nbr G U x) j t + |links G U x - density G U * (Finset.card U)| ≤
      cost G U j x := by
  apply add_le_add _ le_rfl
  apply single_le_sum (f := fun t => deviation U j t + deviation (nbr G U x) j t)
    (fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_univ t)
omit [Fintype J] [Fintype A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_bounds (G : SimpleGraph (Trials J L A)) (U : Finset (Trials J L A))
    (j : J) (x : Trials J L A) (t : L) :
    |((Finset.card (fibre U j t)) : ℝ) - (Finset.card U) / (Fintype.card L : ℝ)| ≤ cost G U j x ∧
    |links G (fibre U j t) x - density G U * ((Finset.card U) / (Fintype.card L : ℝ))| ≤ cost G U j x := by
  have hs := loss_le_cost G U j x t
  have he : nbr G (fibre U j t) x = fibre (nbr G U x) j t := by
    ext y
    simp [fibre, nbr, and_left_comm, and_comm]
  have hl : 1 ≤ (Fintype.card L : ℝ) :=
    by exact_mod_cast (show 1 ≤ Fintype.card L from Fintype.card_pos)
  have hv : |(links G U x - density G U * (Finset.card U)) / (Fintype.card L : ℝ)| ≤
      |links G U x - density G U * (Finset.card U)| := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card L))]
    exact div_le_self (abs_nonneg _) hl
  constructor
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans hs)
  · have he' : links G (fibre U j t) x = ((Finset.card (fibre (nbr G U x) j t)) : ℝ) := by rw [links, he]
    have hh : links G (fibre U j t) x - density G U * ((Finset.card U) / (Fintype.card L : ℝ)) =
        (((Finset.card (fibre (nbr G U x) j t)) : ℝ) - (Finset.card (nbr G U x)) / (Fintype.card L : ℝ)) +
        (links G U x - density G U * (Finset.card U)) / (Fintype.card L : ℝ) := by
      rw [he']
      unfold links
      ring
    rw [hh]
    apply (abs_add_le _ _).trans
    unfold deviation at hs
    linarith [abs_nonneg (((Finset.card (fibre U j t)) : ℝ) - (Finset.card U) / (Fintype.card L : ℝ))]
end
end Bounty.Regular82.Control
namespace Bounty.Regular82.Control
open scoped Classical
open Finset Real
noncomputable section
variable {V : Type} {η : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trim_links (G : SimpleGraph V) (S T : Finset V) (h : S ⊆ T) (x : V) :
    0 ≤ links G T x - links G S x ∧ links G T x - links G S x ≤ ((Finset.card T) : ℝ) - (Finset.card S) := by
  have he : links G T x - links G S x = links G (T \ S) x := by
    rw [links_sum, links_sum, links_sum, sub_eq_iff_eq_add]
    exact (sum_sdiff h).symm
  have hc : ((Finset.card (T \ S)) : ℝ) = (Finset.card T) - ((Finset.card S) : ℝ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast card_sdiff_add_card_eq_card h
  rw [he, ← hc]
  exact links_bounds G _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_bad (U : Finset V) (hU : U.Nonempty) (c : V → ℝ) (hc : ∀ x, 0 ≤ c x)
    (hs : (∑ x ∈ U, c x) ≤ η^2 * (Finset.card U)^2) (hη : 0 < η) :
    ((Finset.card (U.filter (fun x => η * (Finset.card U) < c x))) : ℝ) ≤ η * (Finset.card U) := by
  let W := U.filter (fun x => η * (Finset.card U) < c x)
  have hn : 0 < ((Finset.card U) : ℝ) := by exact_mod_cast card_pos.mpr hU
  have h : ((Finset.card W) : ℝ) * (η * (Finset.card U)) ≤ η^2 * (Finset.card U)^2 := by
    calc
      _ = ∑ _ ∈ W, η * (Finset.card U) := by simp
      _ ≤ ∑ x ∈ W, c x := sum_le_sum (fun x hx => (mem_filter.mp hx).2.le)
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun x _ _ => hc x)).trans hs
  change ((Finset.card W) : ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (mul_pos hη hn)
  linarith
variable {J L A : Type} [Fintype J] [Fintype L] [Fintype A] [Nonempty L]
omit [Fintype A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trim_fibres (G : SimpleGraph (Trials J L A)) (U : Finset (Trials J L A))
    (hU : U.Nonempty) (j : J) (hc : (∑ x ∈ U, cost G U j x) ≤ η^2 * (Finset.card U)^2)
    (hη : 0 < η) (hη' : 4 * η * Fintype.card L ≤ 1) :
    ∃ Q : L → Finset (Trials J L A),
      (∀ t, Q t ⊆ fibre U j t) ∧
      (∀ s t, (Finset.card (Q s)) = (Finset.card (Q t))) ∧
      (∀ t, ((Finset.card U) : ℝ) ≤ 2 * Fintype.card L * (Finset.card (Q t))) ∧
      ∀ s t, ∀ x ∈ Q s,
        |links G (Q t) x - density G U * (Finset.card (Q t))| ≤ 12 * η * Fintype.card L * (Finset.card (Q t)) := by
  have hn : 0 < ((Finset.card U) : ℝ) := by exact_mod_cast card_pos.mpr hU
  let l := (Fintype.card L : ℝ)
  have hl : 1 ≤ l := by unfold l; exact_mod_cast (show 1 ≤ Fintype.card L from Fintype.card_pos)
  have hl' : 0 < l := by linarith
  have he : η < 1 := by
    change 4 * η * l ≤ 1 at hη'
    nlinarith
  let B := U.filter fun x => η * (Finset.card U) < cost G U j x
  have hb : ((Finset.card B) : ℝ) ≤ η * (Finset.card U) :=
    small_bad U hU _ (fun x => add_nonneg (sum_nonneg
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))) (abs_nonneg _)) hc hη
  have hgood (x) (hx : x ∈ U) (hx' : x ∉ B) : cost G U j x ≤ η * (Finset.card U) :=
    le_of_not_gt (fun h => hx' (mem_filter.mpr ⟨hx,h⟩))
  have hlt : (Finset.card B) < (Finset.card U) := by exact_mod_cast hb.trans_lt (mul_lt_of_lt_one_left hn he)
  obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card hlt
  have ht (t : L) : |((Finset.card (fibre U j t)) : ℝ) - (Finset.card U) / l| ≤ η * (Finset.card U) :=
    (cost_bounds G U j x t).1.trans (hgood x hx hx')
  let F (t : L) := fibre U j t \ B
  obtain ⟨i, _, hi⟩ := exists_min_image (univ : Finset L) (fun t => (Finset.card (F t))) univ_nonempty
  choose Q hQ hcard using (fun t => exists_subset_card_eq (hi t (mem_univ t)))
  have hsub (t) : Q t ⊆ fibre U j t := (hQ t).trans sdiff_subset
  have hmin (t) : (Finset.card U) / l - 2 * η * (Finset.card U) ≤ ((Finset.card (Q t)) : ℝ) := by
    rw [hcard]
    have h : ((Finset.card (fibre U j i)) : ℝ) ≤ (Finset.card (F i)) + ((Finset.card B) : ℝ) :=
      by unfold F; exact_mod_cast card_le_card_sdiff_add_card
    linarith [(abs_le.mp (ht i)).1]
  have hsize (t) : ((Finset.card U) : ℝ) ≤ 2 * l * (Finset.card (Q t)) := by
    have hs := mul_le_mul_of_nonneg_right (hmin t) hl'.le
    rw [sub_mul, div_mul_cancel₀ _ hl'.ne'] at hs
    change 4 * η * l ≤ 1 at hη'
    linarith only [hs, mul_le_mul_of_nonneg_right hη' hn.le]
  refine ⟨Q, hsub, fun s t => (hcard s).trans (hcard t).symm, hsize, ?_⟩
  intro s t y hy
  have hy' := mem_sdiff.mp (hQ s hy)
  have hyc := hgood y (mem_filter.mp hy'.1).1 hy'.2
  have hd := abs_le.mp ((cost_bounds G U j y t).2.trans hyc)
  have hz : ((Finset.card (Q t)) : ℝ) ≤ (Finset.card (fibre U j t)) := by exact_mod_cast card_le_card (hsub t)
  have hcut := trim_links G _ _ (hsub t) y
  have hp := density_bounds G U
  have hupper := (abs_le.mp (ht t)).2
  have hdiff : |(Finset.card U) / l - ((Finset.card (Q t)) : ℝ)| ≤ 2 * η * (Finset.card U) :=
    abs_le.mpr ⟨by nlinarith [mul_pos hη hn], by linarith [hmin t]⟩
  have hprod : |density G U * ((Finset.card U) / l - ((Finset.card (Q t)) : ℝ))| ≤ 2 * η * (Finset.card U) := by
    rw [abs_mul, abs_of_nonneg hp.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans hdiff
  change _ ≤ 12 * η * l * (Finset.card (Q t))
  change -_ ≤ links G (fibre U j t) y - density G U * ((Finset.card U) / l) ∧ _ at hd
  have hmul := mul_le_mul_of_nonneg_left (hsize t) hη.le
  rw [abs_le] at hprod ⊢
  unfold l at *
  constructor <;> linarith [hmin t]
end
end Bounty.Regular82.Control
namespace Bounty.Regular82.Control
open scoped Classical
open Finset
noncomputable section
variable {V X I J L A : Type} [Nonempty V] [Fintype X] [Fintype I]
  [Fintype J] [Fintype L] [Fintype A] {ρ σ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem allocate (D : I → Finset V) (h : ∀ i, Fintype.card I ≤ (Finset.card (D i))) :
    ∃ a : I ↪ V, ∀ i, a i ∈ D i := by
  have hb (s : Finset I) : ∃ f : I → V, Set.InjOn f s ∧ ∀ i ∈ s, f i ∈ D i := by
    induction s using Finset.induction_on with
    | empty =>
      let v := Classical.choice (inferInstance : Nonempty V)
      exact ⟨fun _ => v, by simp, by simp⟩
    | @insert x s hx ih =>
      obtain ⟨f, hi, hf⟩ := ih
      have hs : (Finset.card (s.image f)) < (Finset.card (D x)) := by
        have hh := card_le_univ (insert x s)
        rw [card_insert_of_notMem hx] at hh
        exact card_image_le.trans_lt ((show (Finset.card s) < Fintype.card I from hh).trans_le (h x))
      obtain ⟨v,hv,hw⟩ := exists_mem_notMem_of_card_lt_card hs
      have hne (i) (hs : i ∈ s) : f i ≠ v := fun he => hw (mem_image.mpr ⟨i,hs,he⟩)
      have hge (i) (hs : i ∈ s) : Function.update f x v i = f i :=
        Function.update_of_ne (show i ≠ x from fun h => hx (h ▸ hs)) _ _
      refine ⟨Function.update f x v, ?_, ?_⟩
      · intro a ha b hb he
        rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
        · rfl
        · rw [Function.update_self, hge _ hb'] at he
          exact False.elim (hne _ hb' he.symm)
        · rw [Function.update_self, hge _ ha'] at he
          exact False.elim (hne _ ha' he)
        · exact hi ha' hb' (by rwa [hge _ ha', hge _ hb'] at he)
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi'
        · simpa using hv
        · rw [hge _ hi']
          exact hf _ hi'
  obtain ⟨f, hi, hf⟩ := hb univ
  exact ⟨⟨f, fun _ _ he => hi (mem_univ _) (mem_univ _) he⟩, fun i => hf i (mem_univ _)⟩
omit [Nonempty V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unpack_traces {G : SimpleGraph V} {R : Finset V} {s : Finset X} {f : X → V}
    {w : X → Bool} {y : V} (h : y ∈ traces G R s f w) :
    y ∈ R ∧ ∀ x ∈ s, f x ≠ y ∧ (G.Adj (f x) y ↔ w x = true) := mem_filter.mp h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trial_labels (G : SimpleGraph V) (R : Finset V)
    (H : SimpleGraph X) (w : L → X → Prop)
    (hR : Pool.Rich5 G R ρ σ) (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (h1 : 1 ≤ capacity R ρ (Fintype.card (J × X)))
    (hb : ((Finset.card R) : ℝ) ^ (1 - σ) ≤ capacity R ρ (Fintype.card (J × X)))
    (hex : 2 ^ Fintype.card (J × X) * ((Finset.card R) : ℝ) ^ (1 / 5 : ℝ) <
      capacity R ρ (Fintype.card (J × X)))
    (hc : (Fintype.card (Trials J L A) : ℝ) ≤ capacity R ρ (Fintype.card (J × X))) :
    ∃ (e : J × X ↪ V) (a : Trials J L A ↪ V),
      (∀ i, e i ∈ R) ∧
      (∀ j x y, G.Adj (e (j,x)) (e (j,y)) ↔ H.Adj x y) ∧
      (∀ y, a y ∈ R) ∧
      ∀ y j x, e (j,x) ≠ a y ∧ (G.Adj (e (j,x)) (a y) ↔ w (y.1 j) x) := by
  obtain ⟨f,hi,hf,hg,hs⟩ := rich_embed_aux G R (H.comap (Prod.snd : J × X → X)) hR
    hr hr' h1 hb hex univ
  let spec (y : Trials J L A) (i : J × X) := decide (w (y.1 i.1) i.2)
  have hd (y : Trials J L A) :
      Fintype.card (Trials J L A) ≤ (Finset.card (traces G R univ f (spec y))) := by
    rw [card_univ] at hs
    exact_mod_cast hc.trans (hs (spec y))
  obtain ⟨a,ha⟩ := allocate _ hd
  refine ⟨⟨f, fun _ _ he => hi (mem_univ _) (mem_univ _) he⟩, a, fun i => hf _ (mem_univ i),
      fun j x y => hg (j,x) (mem_univ _) (j,y) (mem_univ _),
      fun y => (unpack_traces (ha y)).1, ?_⟩
  intro y j x
  change f (j,x) ≠ a y ∧ (G.Adj (f (j,x)) (a y) ↔ w (y.1 j) x)
  simpa [spec] using (unpack_traces (ha y)).2 (j,x) (mem_univ _)
end
end Bounty.Regular82.Control
namespace Bounty.Regular82.Control
open scoped Classical
open Finset Real
noncomputable section
variable {V X I J L A : Type} {ρ σ size error : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_interval (G : SimpleGraph V) (R Q : Finset V)
    (hR : Pool.Rich5 G R ρ σ) (hq : Q ⊆ R) (hs : size ≤ ((Finset.card Q) : ℝ))
    (h1 : ((Finset.card R) : ℝ) ^ (1 - σ) ≤ size)
    (h2 : ((Finset.card R) : ℝ) ^ (1 / 5 : ℝ) < size)
    (p : ℝ) (hp : ∀ x ∈ Q, |links G Q x - p * (Finset.card Q)| ≤ error * (Finset.card Q))
    (he : error ≤ ρ / 2) :
    ρ / 2 ≤ p ∧ p ≤ 1 - ρ / 2 := by
  have hc := (few_exceptional G R Q hR hq (h1.trans hs)).trans_lt (h2.trans_le hs)
  obtain ⟨x,hx,hgood⟩ := exists_mem_notMem_of_card_lt_card
    (show (Finset.card (exceptional G R Q ρ)) < (Finset.card Q) by exact_mod_cast hc)
  have hn : 0 < ((Finset.card Q) : ℝ) := by exact_mod_cast card_pos.mpr (show Q.Nonempty from ⟨x,hx⟩)
  have hd : links G Q x = degIn G Q x := by
    unfold links nbr degIn
    rw [← Set.ncard_coe_finset]
    congr 2
    ext y
    simp
  simp only [exceptional, mem_filter, hq hx, true_and, not_or, not_lt, ← hd] at hgood
  have hh := (abs_le.mp (hp x hx))
  have he' := mul_le_mul_of_nonneg_right he hn.le
  constructor <;> apply le_of_mul_le_mul_right _ hn <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem image_links (G : SimpleGraph V) (a : I ↪ V) (S : Finset I) (x : I) :
    links G (S.image a) (a x) = links (G.comap a) S x := by
  rw [links_sum, links_sum, sum_image a.injective.injOn]
  rfl
variable [Fintype J] [Fintype L] [Fintype A] [Nonempty L]
omit [Fintype J] [Fintype L] [Fintype A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transfer_tag_pools
    (G : SimpleGraph V) (R : Finset V) (H : SimpleGraph X) (w : L → X → Prop)
    (hR : Pool.Rich5 G R ρ σ)
    (h1 : ((Finset.card R) : ℝ) ^ (1 - σ) ≤ size)
    (h2 : ((Finset.card R) : ℝ) ^ (1 / 5 : ℝ) < size)
    (he : error ≤ ρ / 2)
    (e : J × X ↪ V) (a : Trials J L A ↪ V)
    (her : ∀ i, e i ∈ R) (hg : ∀ j x y, G.Adj (e (j,x)) (e (j,y)) ↔ H.Adj x y)
    (ha : ∀ y, a y ∈ R)
    (ht : ∀ y j x, e (j,x) ≠ a y ∧ (G.Adj (e (j,x)) (a y) ↔ w (y.1 j) x))
    (U : Finset (Trials J L A)) (j : J) (Q : L → Finset (Trials J L A)) (p : ℝ)
    (hq : ∀ t, Q t ⊆ fibre U j t)
    (hcard : ∀ s t, (Finset.card (Q s)) = (Finset.card (Q t)))
    (hs : ∀ t, size ≤ ((Finset.card (Q t)) : ℝ))
    (hd : ∀ s t, ∀ x ∈ Q s,
      |links (G.comap a) (Q t) x - p * (Finset.card (Q t))| ≤ error * (Finset.card (Q t))) :
    TagPools G R H w ρ size error := by
  let M : L → Finset V := fun t => (Q t).image a
  have hr (t) : M t ⊆ R := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact ha x
  have hc (t) : (Finset.card (M t)) = (Finset.card (Q t)) := card_image_of_injective _ a.injective
  have hs' (t) : size ≤ ((Finset.card (M t)) : ℝ) := by rw [hc]; exact hs _
  have hdeg (s t) (x) (hx : x ∈ M s) :
      |links G (M t) x - p * (Finset.card (M t))| ≤ error * (Finset.card (M t)) := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [hc, show links G (M t) (a y) = _ from image_links G a (Q t) y]
    exact hd s t _ hy
  let t₀ := Classical.choice (inferInstance : Nonempty L)
  have hp := rich_interval G R _ hR (hr t₀) (hs' t₀) h1 h2 p (hdeg t₀ t₀) he
  refine ⟨⟨fun x => e (j,x), fun _ _ h => congrArg Prod.snd (e.injective h)⟩,
    M, p, fun x => her _, hg j, hr, fun s t => by rw [hc, hc, hcard s t],
    hs', ?_, ?_, hp.1, hp.2, hdeg⟩
  · intro s t hst
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,heq⟩ := mem_image.mp hz'
    have := a.injective heq
    subst y
    exact hst ((mem_filter.mp (hq s hx)).2.symm.trans (mem_filter.mp (hq t hy)).2)
  · intro t y hy x
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have h := ht z j x
    rw [(mem_filter.mp (hq t hz)).2] at h
    exact h
variable [Nonempty J] [Nonempty A]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trial_trim {n x : ℕ} (G' : SimpleGraph (Trials J L A))
    (b : Scale n x (Fintype.card L) ρ σ size error)
    (hj : Fintype.card J = b.j) (ha : Fintype.card A = b.a) :
    ∃ (U : Finset (Trials J L A)) (j : J) (Q : L → Finset (Trials J L A)),
      (∀ t, Q t ⊆ fibre U j t) ∧
      (∀ s t, (Q s).card = (Q t).card) ∧
      (∀ t, size ≤ ((Q t).card : ℝ)) ∧
      ∀ s t, ∀ x ∈ Q s,
        |links G' (Q t) x - density G' U * (Q t).card| ≤ error * (Q t).card := by
  have hc : (Fintype.card (Trials J L A) : ℝ) = (Fintype.card L : ℝ)^b.j * b.a := by
    simp [Trials, hj, ha]
  obtain ⟨U, hn, hU, hd⟩ := dense_subset G' b.hr
  have hs : 2 * (Fintype.card L : ℝ) * size ≤ (Finset.card U) := by
    apply le_of_mul_le_mul_right _ (exp_pos (1 / b.r))
    rw [hc] at hU
    exact b.hs.trans hU
  have hl : 1 ≤ (Fintype.card L : ℝ) :=
    by exact_mod_cast (show 1 ≤ Fintype.card L from Fintype.card_pos)
  have hs0 : 0 < size := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (1/5 : ℝ)) b.hs2
  have hs' : size ≤ ((Finset.card U) : ℝ) :=
    (le_mul_of_one_le_left hs0.le (by linarith : 1 ≤ 2 * (Fintype.card L : ℝ))).trans hs
  have hnum : 1 ≤ b.r * (Finset.card U) := b.hs'.trans (mul_le_mul_of_nonneg_left hs' b.hr.le)
  have hcost : (1 + b.r * (Finset.card U)) * (Finset.card U) + b.δ * (Finset.card U)^2 ≤ b.η^2 * (Finset.card U)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg ((Finset.card U)) : (0 : ℝ) ≤ (Finset.card U)),
      mul_le_mul_of_nonneg_right b.hd (sq_nonneg ((Finset.card U) : ℝ))]
  let D := 1 / b.r + Fintype.card J * b.u ^ 2
  have hD : 0 ≤ D := add_nonneg (by have := b.hr; positivity) (by positivity)
  have hmass : Fintype.card (Trials J L A) * exp (Fintype.card J * b.u ^ 2) ≤ (Finset.card U) * exp D := by
    rw [show exp D = _ from exp_add _ _, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hU (exp_pos _).le
  obtain ⟨j,hj'⟩ := pick_trial b.hu b.hu' hD G' U hmass hd (δ := b.δ)
    (by unfold D; rw [hj]; exact b.he) hcost
  obtain ⟨Q,hq,hcard,hsize,hdeg⟩ := trim_fibres G' U hn j hj' b.hη b.hη'
  refine ⟨U, j, Q, hq, hcard, ?_, ?_⟩
  · intro t
    exact le_of_mul_le_mul_left (hs.trans (hsize t)) (by positivity)
  · intro s t x hx'
    exact (hdeg s t x hx').trans (mul_le_mul_of_nonneg_right b.herr (Nat.cast_nonneg _))
variable [Nonempty V] [Fintype X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tag_pools_aux (G : SimpleGraph V) (R : Finset V)
    (H : SimpleGraph X) (w : L → X → Prop)
    (hR : Pool.Rich5 G R ρ σ) (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (b : Scale (Finset.card R) (Fintype.card X) (Fintype.card L) ρ σ size error)
    (hj : Fintype.card J = b.j) (ha : Fintype.card A = b.a) :
    TagPools G R H w ρ size error := by
  have hc : (Fintype.card (Trials J L A) : ℝ) = (Fintype.card L : ℝ)^b.j * b.a := by
    simp [Trials, hj, ha]
  have hx : Fintype.card (J × X) = b.j * Fintype.card X := by rw [Fintype.card_prod,hj]
  obtain ⟨e,a,her,hg,ha',ht⟩ := trial_labels (J := J) (A := A) G R H w hR hr hr'
    (by rw [hx]; exact b.h1) (by rw [hx]; exact b.hb)
    (by rw [hx]; exact b.hex) (by rw [hx,hc]; exact b.hc)
  obtain ⟨U,j,Q,hq,hcard,hsize,hdeg⟩ := trial_trim (G.comap a) b hj ha
  exact transfer_tag_pools G R H w hR b.hs1 b.hs2 b.herr' e a her hg ha' ht U j Q
    (density (G.comap a) U) hq hcard hsize hdeg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tag_pools (G : SimpleGraph V) (R : Finset V)
    (H : SimpleGraph X) (w : L → X → Prop)
    (hR : Pool.Rich5 G R ρ σ) (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (b : Scale (Finset.card R) (Fintype.card X) (Fintype.card L) ρ σ size error) :
    TagPools G R H w ρ size error := by
  let : Nonempty (Fin b.j) := ⟨⟨0,b.hj⟩⟩
  let : Nonempty (Fin b.a) := ⟨⟨0,b.ha⟩⟩
  exact tag_pools_aux (J := Fin b.j) (A := Fin b.a) G R H w hR hr hr' b
    (Fintype.card_fin _) (Fintype.card_fin _)
end
end Bounty.Regular82.Control
end SourceControlAssembly
section SourceControlPower
namespace Bounty.Regular82.Control
open Real
noncomputable section
variable {s l ρ τ σ : ℝ} {j n x : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem power_gap (hs : 128 ≤ s) {a b : ℕ} (hab : a < b) : 128 * s^a ≤ s^b := by
  have h : 1 ≤ s := by linarith
  calc
    _ ≤ s * s^a := mul_le_mul_of_nonneg_right hs (pow_nonneg (by linarith) _)
    _ = s^(a+1) := by rw [pow_succ, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ h hab
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trial_parameters (hs : 128 ≤ s) (hl : 0 < l) (hl' : l ≤ s)
    (hj : s^64 ≤ (j : ℝ)) (hj' : (j : ℝ) ≤ 2 * s^64) :
    4 * (2 / s^8) * l ≤ 1 ∧
    2 * l * (1 / (1 / s^16) + j * (1 / s^24)^2 + 1) ≤ j * (1 / s^24) * (1 / s^16) ∧
    2 * (1 / s^16) + 1 / s^16 ≤ (2 / s^8)^2 ∧
    12 * (2 / s^8) * l ≤ 1 / s^4 := by
  have h : 1 ≤ s := by linarith
  have h0 : 0 < s := by linarith
  have h1 : 1 ≤ s^16 := one_le_pow₀ h
  have h2 : j * (1 / s^24)^2 ≤ 2 * s^16 := by
    field_simp <;> linarith only [hj']
  have h3 : s^24 ≤ j * (1 / s^24) * (1 / s^16) := by
    field_simp <;> linarith only [hj]
  have h4 : 1 / (1 / s^16) = s^16 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp <;> linarith only [hl',h0,power_gap hs (show 1 < 8 by decide)]
  · apply le_trans _ h3
    rw [h4]
    calc
      _ ≤ 2 * s * (s^16 + 2 * s^16 + 1) := by gcongr
      _ ≤ 8 * s^17 := by linarith only [mul_le_mul_of_nonneg_left h1 h0.le]
      _ ≤ _ := by linarith only [power_gap hs (show 17 < 24 by decide), pow_pos h0 17]
  · field_simp <;> norm_num
  · field_simp <;> linarith only [hl', h0, power_gap hs (show 1 < 4 by decide)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_power (hs : 128 ≤ s) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ s)
    {i : ℕ} (hi : (i : ℝ) ≤ 2 * s^65) : z^i ≤ exp (s^68) := by
  have h0 : 0 < s := by linarith
  calc
    _ ≤ (exp s)^i := pow_le_pow_left₀ hz (by linarith [add_one_le_exp s]) _
    _ = exp (i * s) := (exp_nat_mul _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hi h0.le, pow_pos h0 66,
        power_gap hs (show 66 < 68 by decide)])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_space (hs : 128 ≤ s) (hτ : 0 < τ) (hτ' : τ⁻¹ ≤ s)
    (hn : s^80 ≤ log n) : 1024 * s^68 ≤ log n ∧ 1024 * s^68 ≤ log n * τ := by
  have h0 : 0 < s := by linarith
  have h1 : 1024 * s^68 * s ≤ log n := by
    linarith only [power_gap hs (show 69 < 70 by decide),
      power_gap hs (show 70 < 80 by decide), hn, pow_pos h0 69]
  have h2 : (1 : ℝ) ≤ s := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1024 * s^68 by positivity)
  refine ⟨by linarith only [h3,h1], ?_⟩
  rw [← div_le_iff₀ hτ, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left hτ' (by positivity)).trans h1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem capacity_lower (hs : 128 ≤ s) (hr : 0 < ρ) (hr' : 2 / ρ ≤ s)
    (hj' : (j : ℝ) ≤ 2 * s^64) (hx : (x : ℝ) ≤ s)
    (hn : 0 < n) : exp (log n - s^68) ≤ (ρ / 2)^(j*x) * n := by
  have h0 : 0 < s := by linarith
  have hjx : ((j*x : ℕ) : ℝ) ≤ 2 * s^65 := by
    push_cast
    calc
      _ ≤ (2 * s^64) * s := by gcongr
      _ = _ := by ring
  have h := small_power hs (by positivity) hr' hjx
  have h' : (ρ / 2)^(j*x) = 1 / (2 / ρ)^(j*x) := by rw [← one_div_pow]; simp
  rw [h', one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  rw [← exp_add, sub_add_cancel, exp_log (by positivity)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_cost (hs : 128 ≤ s) (hl : 0 < l) (hl' : l ≤ s)
    (hj' : (j : ℝ) ≤ 2 * s^64) (hτ : 0 < τ) (hτ' : τ⁻¹ ≤ s)
    (hn : s^80 ≤ log n) (hn' : 0 < n) :
    2 * l * ((n : ℝ) ^ (1 - τ / 256)) * exp (1 / (1 / s^16)) + l^j ≤
      exp (log n - s^68) := by
  have h0 : 0 < s := by linarith
  have h1 : 1 ≤ s := by linarith
  have h2 := (log_space hs hτ hτ' hn).1
  have h3 := (log_space hs hτ hτ' hn).2
  have h4 : 1 ≤ s^68 := one_le_pow₀ h1
  have h5 : 2 * l ≤ exp (s^68) := by
    linarith only [hl',h0, power_gap hs (show 1 < 68 by decide), add_one_le_exp (s^68)]
  have h6 : exp (1 / (1 / s^16)) ≤ exp (s^68) := by
    simp only [one_div, inv_inv]
    exact exp_le_exp.mpr (pow_le_pow_right₀ h1 (by decide))
  have h7 : l^j ≤ exp (s^68) :=
    small_power hs hl.le hl' (hj'.trans (by gcongr; norm_num))
  have h8 : 2 * l * ((n : ℝ) ^ (1 - τ / 256)) * exp (1 / (1 / s^16)) ≤
      exp (log n - s^68 - 1) := by
    calc
      _ ≤ exp (s^68) * ((n : ℝ) ^ (1 - τ / 256)) * exp (s^68) := by gcongr
      _ ≤ _ := by
        rw [rpow_def_of_pos (by positivity), ← exp_add, ← exp_add]
        exact exp_le_exp.mpr (by linarith only [h3,h4])
  have h9 := h7.trans (exp_le_exp.mpr (show s^68 ≤ log n - s^68 - 1 by linarith))
  calc
    _ ≤ exp (log n - s^68 - 1) + exp (log n - s^68 - 1) := add_le_add h8 h9
    _ = 2 * exp (log n - s^68 - 1) := by ring
    _ ≤ exp 1 * exp (log n - s^68 - 1) := by
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (1 : ℝ)]) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem power_scale {l : ℕ} (hs : 128 ≤ s) (hr : 0 < ρ) (hr' : 2 / ρ ≤ s)
    (hτ : 0 < τ) (hτ' : τ⁻¹ ≤ s) (hτσ : τ ≤ σ) (hσ : σ ≤ 1)
    (hn : s^80 ≤ log n) (hn' : 0 < n)
    (hx : (x : ℝ) ≤ s) (hl : 0 < l) (hl' : (l : ℝ) ≤ s) :
    Nonempty (Scale n x l ρ σ ((n : ℝ) ^ (1 - τ / 256)) (1 / s^4)) := by
  have h0 : 0 < s := by linarith
  have h1 : 1 ≤ s := by linarith
  have h2 := (log_space hs hτ hτ' hn).1
  have h3 := (log_space hs hτ hτ' hn).2
  have h4 : 1 ≤ s^68 := one_le_pow₀ h1
  have h5 : 0 ≤ log n := by linarith
  have hl0 : 0 < (l : ℝ) := by positivity
  let j := ⌈s^64⌉₊
  let t := (n : ℝ) ^ (1 - τ / 256)
  let a := ⌈2 * (l : ℝ) * t * exp (1 / (1 / s^16)) / (l : ℝ)^j⌉₊
  have ht : 0 < t := by unfold t; positivity
  have hj : s^64 ≤ (j : ℝ) := Nat.le_ceil _
  have hj' : (j : ℝ) ≤ 2 * s^64 := by
    unfold j
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s^64 by positivity),
      show 1 ≤ s^64 from one_le_pow₀ h1]
  have cap := capacity_lower hs hr hr' hj' hx hn'
  have hd := trial_parameters hs hl0 hl' hj hj'
  have p80 : 0 < (n : ℝ) := by positivity
  refine ⟨⟨j, a, 1/s^16, 1/s^24, 1/s^16, 2/s^8, Nat.ceil_pos.mpr (by positivity),
    Nat.ceil_pos.mpr (by positivity), ?_, ?_, ?_, ?_, by positivity, by positivity,
    ?_, by positivity, hd.1, hd.2.1, hd.2.2.1, ?_, ?_, ?_, ?_, hd.2.2.2, ?_⟩⟩
  · exact le_trans (Real.one_le_exp_iff.mpr (by linarith)) cap
  · refine le_trans ?_ cap
    rw [rpow_def_of_pos p80]
    exact exp_le_exp.mpr (by linarith only [h4, h3, mul_le_mul_of_nonneg_left hτσ h5])
  · have hjx : ((j*x : ℕ) : ℝ) ≤ 2 * s^65 := by
      push_cast
      calc
        _ ≤ (2 * s^64) * s := by gcongr
        _ = _ := by ring
    have hpow := small_power hs (show 0 ≤ (2 : ℝ) by norm_num) (by linarith) hjx
    apply lt_of_lt_of_le _ cap
    rw [rpow_def_of_pos p80]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow (exp_pos _).le)
    rw [← exp_add]
    exact exp_lt_exp.mpr (by linarith)
  · have hc := slot_cost hs hl0 hl' hj' hτ hτ' hn hn'
    have ha : (a : ℝ) ≤ 2 * (l : ℝ) * t * exp (1 / (1 / s^16)) / (l : ℝ)^j + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have ha' := mul_le_mul_of_nonneg_right ha (pow_nonneg hl0.le j)
    rw [add_mul, div_mul_cancel₀ _ (by positivity), one_mul, mul_comm (a : ℝ)] at ha'
    exact ha'.trans (hc.trans cap)
  · exact div_le_self (by norm_num) (one_le_pow₀ h1)
  · rw [mul_comm ((l : ℝ)^j), ← div_le_iff₀ (by positivity)]
    exact Nat.le_ceil _
  · rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul, rpow_def_of_pos p80]
    calc
      _ ≤ exp (s^16) := by linarith only [add_one_le_exp (s^16)]
      _ ≤ _ := exp_le_exp.mpr (by
        linarith only [h2,h4,power_gap hs (show 16 < 68 by decide),
          mul_le_mul_of_nonneg_left (hτσ.trans hσ) h5])
  · rw [rpow_def_of_pos p80, rpow_def_of_pos p80]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) h5)
  · rw [rpow_def_of_pos p80, rpow_def_of_pos p80]
    exact exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) (by linarith))
  · have hh : 2 / ρ ≤ s^4 := hr'.trans (by
      simpa using pow_le_pow_right₀ h1 (show 1 ≤ 4 by decide))
    have h' := one_div_le_one_div_of_le (by positivity) hh
    simpa using h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_of_k {l : ℕ} {k : ℝ} (hk : 0 < k)
    (hs : 128 ≤ k ^ (1/128 : ℝ)) (hr : 0 < ρ) (hr' : 2 / ρ ≤ k ^ (1/128 : ℝ))
    (hτ : 0 < τ) (hτ' : τ⁻¹ ≤ k ^ (1/128 : ℝ)) (hτσ : τ ≤ σ) (hσ : σ ≤ 1)
    (hn : (k ^ (1/128 : ℝ))^80 ≤ log n) (hn' : 0 < n)
    (hx : (x : ℝ) ≤ k ^ (1/128 : ℝ)) (hl : 0 < l) (hl' : (l : ℝ) ≤ k ^ (1/128 : ℝ)) :
    Nonempty (Scale n x l ρ σ ((n : ℝ) ^ (1 - τ / 256)) (k ^ (-1/32 : ℝ))) := by
  have he : k ^ (-1/32 : ℝ) = 1 / (k ^ (1/128 : ℝ))^4 := by
    rw [show (-1/32 : ℝ) = -((1 / 128) * ((4 : ℕ) : ℝ)) by norm_num,
      rpow_neg hk.le, rpow_mul hk.le, rpow_natCast]
    simp only [one_div]
  rw [he]
  exact power_scale hs hr hr' hτ hτ' hτσ hσ hn hn' hx hl hl'
end
end Bounty.Regular82.Control
end SourceControlPower
section SourceControlPrepare
namespace Bounty.Regular82.Control
open scoped Classical
open Finset Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prepare {V : Type} (G : SimpleGraph V) (R : Finset V)
    (U Q Z : Type) [Fintype U] [Fintype Q] [Fintype Z]
    {ρ σ τ k : ℝ} {E b : ℕ}
    (hR : Pool.Rich5 G R ρ σ) (hr : 0 < ρ) (hr₁ : ρ ≤ 1)
    (hk : 0 < k) (hs : 128 ≤ k ^ (1/128 : ℝ)) (hr' : 2 / ρ ≤ k ^ (1/128 : ℝ))
    (hτ : 0 < τ) (hτ' : τ⁻¹ ≤ k ^ (1/128 : ℝ)) (hτσ : τ ≤ σ) (hσ : σ ≤ 1)
    (hn : (k ^ (1/128 : ℝ))^80 ≤ log (Finset.card R)) (hn' : 0 < (Finset.card R))
    (he : Even (Fintype.card U))
    (hf : 100 * (4 * E * Fintype.card Q * Fintype.card U +
      Fintype.card Z * Fintype.card U + 10) ≤ 4 * b)
    (hx : ((3 * (4*b) : ℕ) : ℝ) ≤ k ^ (1/128 : ℝ))
    (hl : ((Fintype.card Q * Fintype.card U + 2 : ℕ) : ℝ) ≤ k ^ (1/128 : ℝ)) :
    ∃ c : U × Q → Bool,
      (∀ tag : U → (Z ↪ Q), Balanced c (zipTags tag) (Fintype.card U / 2 * Fintype.card Z)) ∧
      ∃ (P : Type) (_ : Fintype P)
        (B : Bank (U × Q) P c (Fintype.card U / 2 * Fintype.card Z) (2*b) E),
        TagPools G R B.graph (words B) ρ (((Finset.card R) : ℝ) ^ (1 - τ / 256)) (k ^ (-1/32 : ℝ)) := by
  obtain ⟨v, _⟩ := card_pos.mp hn'
  let : Nonempty V := ⟨v⟩
  obtain ⟨c,hc⟩ := balanced_colors U Q Z he
  have hb : 4 * Fintype.card (U × Q) * E + 1 ≤ b := by
    rw [Fintype.card_prod, show 4 * (Fintype.card U * Fintype.card Q) * E =
      4 * E * Fintype.card Q * Fintype.card U by ring]
    omega
  have hg : Fintype.card U / 2 * Fintype.card Z ≤ b := by
    rw [mul_comm]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)) (by omega)
  obtain ⟨P, hP, ⟨B⟩⟩ := bank_exists c hb hg
  have hpc : Fintype.card (P × Variant) = 3 * (4*b) := by
    simp [Variant, B.size] <;> ring
  have htc : Fintype.card ((U × Q) ⊕ Bool) = Fintype.card Q * Fintype.card U + 2 := by
    simp [mul_comm]
  obtain ⟨d⟩ := scale_of_k hk hs hr hr' hτ hτ' hτσ hσ hn hn' hx (by omega) hl
  rw [← hpc, ← htc] at d
  exact ⟨c, hc, P, hP, B, tag_pools G R B.graph (words B) hR hr hr₁ d⟩
end
end Bounty.Regular82.Control
end SourceControlPrepare
section SourceControlSet
namespace Bounty.Regular82.Control
open scoped Classical
open Finset Real Update
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prepare_set {V : Type} [Fintype V] (G : SimpleGraph V) (W : Set V)
    (N B : ℕ) (Q Z : Type) [Fintype Q] [Fintype Z]
    {ρ σ τ : ℝ} {E f T n k : ℕ}
    (hW : W.ncard = n) (hR : Pool.Rich5 G W ρ σ) (hr : 0 < ρ) (hr₁ : ρ ≤ 1)
    (hk : 0 < k) (hn : 0 < n)
    (hscale : max 128 (max (2/ρ) (1/σ)) ≤ (k : ℝ) ^ (1/128 : ℝ) ∧
      ((k : ℝ) ^ (1/128 : ℝ))^80 ≤ log n)
    (hτ : 0 < τ) (hτ' : τ⁻¹ ≤ (k : ℝ) ^ (1/128 : ℝ)) (hτσ : τ ≤ σ) (hσ : σ ≤ 1)
    (ht : (tails N B).card = T) (he : Even T) (h4 : 4 ∣ f)
    (hf : 100 * (4 * E * Fintype.card Q * T + Fintype.card Z * T + 10) ≤ f)
    (hx : 3 * (f : ℝ) ≤ (k : ℝ) ^ (1/128 : ℝ))
    (hl : (Fintype.card Q : ℝ) * T + 2 ≤ (k : ℝ) ^ (1/128 : ℝ)) :
    ∃ c : ↥(tails N B) × Q → Bool,
      (∀ tag : ↥(tails N B) → (Z ↪ Q), Balanced c (zipTags tag) (T / 2 * Fintype.card Z)) ∧
      ∃ (P : Type) (_ : Fintype P)
        (bank : Bank (↥(tails N B) × Q) P c (T / 2 * Fintype.card Z) (f/2) E),
        TagPools G W.toFinset bank.graph (words bank) ρ
          ((n : ℝ) ^ (1 - τ / 256)) ((k : ℝ) ^ (-1/32 : ℝ)) := by
  obtain ⟨b, rfl⟩ := h4
  have hc : W.toFinset.card = n := by rwa [← Set.ncard_eq_toFinset_card']
  have ht' : Fintype.card ↥(tails N B) = T := by rw [Fintype.card_coe, ht]
  obtain ⟨hs, hhi⟩ := max_le_iff.mp hscale.1
  have hr' := (max_le_iff.mp hhi).1
  have result := prepare G W.toFinset ↥(tails N B) Q Z (E := E) (b := b)
    (by simpa using hR) hr hr₁ (show 0 < (k : ℝ) by positivity) hs hr'
    hτ hτ' hτσ hσ (by rw [hc]; exact hscale.2) (by rwa [hc])
    (by rwa [ht']) (by rwa [ht']) (by push_cast at hx ⊢; exact hx)
    (by rw [ht']; push_cast; exact hl)
  rw [ht', hc] at result
  rwa [show 4*b/2 = 2*b by omega]
end
end Bounty.Regular82.Control
end SourceControlSet
