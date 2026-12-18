import Conjectures.Erdos.P1057.Part000

section
namespace Bounty
open scoped Topology BigOperators
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_lifespan_first_last_product {R : Type*} [Fintype R] [DecidableEq R]
    (active : Finset ℕ) (h : ℕ → R) (η : ℕ → ℝ)
    {n a z : ℕ} (ha : a ∈ active) (hz : z ∈ active) (hzn : z < n)
    (hend : ∀ i ∈ active, a ≤ i ∧ i ≤ z) :
    (∑ r : R, activeResidueWeight (range n) active h η r) =
      if ∀ i ∈ active, h i = h a then
        (∏ i ∈ range a, (1 - η i * (if h i = h a then 1 else 0))) *
        (∏ i ∈ Ioo a z \ active, (1 - η i * (if h i = h a then 1 else 0))) *
        ∏ i ∈ Ioo z n, (1 - η i * (if h i = h a then 1 else 0))
      else 0 := by
  have haz : a ≤ z := (hend a ha).2
  have hp : (range n \ active).filter (fun i => i < a) = range a := by
    ext i
    simp only [mem_filter, mem_sdiff, mem_range]
    constructor
    · exact fun ht => ht.2
    · intro hi
      refine ⟨⟨by omega, ?_⟩, hi⟩
      intro hia
      have := (hend i hia).1
      omega
  have hm : (range n \ active).filter (fun i => a ≤ i ∧ i ≤ z) =
      Ioo a z \ active := by
    ext i
    simp only [mem_filter, mem_sdiff, mem_range, mem_Ioo]
    constructor
    · rintro ⟨⟨hin, hia⟩, hai, hiz⟩
      have hne₁ : i ≠ a := by rintro rfl; exact hia ha
      have hne₂ : i ≠ z := by rintro rfl; exact hia hz
      exact ⟨⟨by omega, by omega⟩, hia⟩
    · rintro ⟨⟨hai, hiz⟩, hia⟩
      exact ⟨⟨by omega, hia⟩, by omega, by omega⟩
  have hs : (range n \ active).filter (fun i => z < i) = Ioo z n := by
    ext i
    simp only [mem_filter, mem_sdiff, mem_range, mem_Ioo]
    constructor
    · rintro ⟨⟨hin, _⟩, hzi⟩
      exact ⟨hzi, hin⟩
    · rintro ⟨hzi, hin⟩
      refine ⟨⟨hin, ?_⟩, hzi⟩
      intro hia
      have := (hend i hia).2
      omega
  rw [active_lifespan_residue_sum _ _ _ _ a ha]
  split
  · rw [active_lifespan_split_product _ _ haz, hp, hm, hs]
  · rfl
end
section
open Finset
section
variable
  {ι : Type*}
  [sharedInstance1 : Fintype ι]
  [sharedInstance2 : DecidableEq ι]
  (m : ι → ℕ)
  [sharedInstance4 : ∀ i, NeZero (m i)]
  (hc : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
include ι sharedInstance1 sharedInstance2 m sharedInstance4 hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lifespan_crt_bijective  :
    Function.Bijective (fun k : Fin (∏ i, m i) => fun i => (k.val : ZMod (m i))) := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  constructor
  · intro r
    have hm : ∀ i ∈ (univ : Finset ι), m i ≠ 0 := fun i _ => NeZero.ne (m i)
    have hp : Set.Pairwise (↑(univ : Finset ι)) (Function.onFun Nat.Coprime m) := by
      intro i _ j _ hij
      exact hc hij
    let k := Nat.chineseRemainderOfFinset (fun i => (r i).val) m univ hm hp
    have hk : k.val < ∏ i, m i :=
      Nat.chineseRemainderOfFinset_lt_prod (fun i => (r i).val) m hm hp
    refine ⟨⟨k.val, hk⟩, ?_⟩
    funext i
    have he : (k.val : ZMod (m i)) = ((r i).val : ZMod (m i)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 (k.property i (mem_univ i))
    exact he.trans (ZMod.natCast_zmod_val (r i))
  · simp only [Fintype.card_fin, Fintype.card_pi, ZMod.card]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lifespan_crt_sum
    (f : ∀ i, ZMod (m i) → ℝ) :
    (∑ k ∈ range (∏ i, m i), ∏ i, f i (k : ZMod (m i))) =
      ∏ i, ∑ r : ZMod (m i), f i r := by
  rw [← Fin.sum_univ_eq_sum_range]
  let e := Equiv.ofBijective _ (lifespan_crt_bijective m hc)
  calc
    _ = ∑ r : ∀ i, ZMod (m i), ∏ i, f i (r i) :=
      e.sum_comp (fun r => ∏ i, f i (r i))
    _ = _ := (Fintype.prod_sum f).symm
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem periodic_full_blocks (f : ℕ → ℝ) {M : ℕ}
    (hf : Function.Periodic f M) (k : ℕ) :
    (∑ i ∈ range (k * M), f i) = (k : ℝ) * ∑ i ∈ range M, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih]
      have hs : (∑ i ∈ range M, f (k * M + i)) = ∑ i ∈ range M, f i := by
        apply sum_congr rfl
        intro i hi
        simpa [Nat.add_comm] using hf.nat_mul k i
      rw [hs, Nat.cast_add, Nat.cast_one]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem periodic_quotient_remainder (f : ℕ → ℝ) {M : ℕ}
    (hf : Function.Periodic f M) (N : ℕ) :
    (∑ i ∈ range N, f i) =
      ((N / M : ℕ) : ℝ) * (∑ i ∈ range M, f i) + ∑ i ∈ range (N % M), f i := by
  have hn : N / M * M + N % M = N := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod N M
  conv_lhs => rw [← hn]
  rw [sum_range_add, periodic_full_blocks f hf]
  congr 1
  apply sum_congr rfl
  intro i hi
  simpa [Nat.add_comm] using hf.nat_mul (N / M) i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem periodic_mean_error (f : ℕ → ℝ) {M : ℕ} (hM : 0 < M)
    (hf : Function.Periodic f M) (N : ℕ) :
    |(∑ i ∈ range N, f i) - ((N : ℝ) / M) * ∑ i ∈ range M, f i| ≤
      2 * ∑ i ∈ range M, |f i| := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hn : (N : ℝ) = ((N / M : ℕ) : ℝ) * M + ((N % M : ℕ) : ℝ) := by
    have hnat : N = N / M * M + N % M := by
      simpa only [Nat.mul_comm] using (Nat.div_add_mod N M).symm
    exact_mod_cast hnat
  have he : (∑ i ∈ range N, f i) - ((N : ℝ) / M) * ∑ i ∈ range M, f i =
      (∑ i ∈ range (N % M), f i) -
        (((N % M : ℕ) : ℝ) / M) * ∑ i ∈ range M, f i := by
    rw [periodic_quotient_remainder f hf N]
    conv_lhs => rw [hn]
    field_simp
    ring
  have hratio0 : (0 : ℝ) ≤ ((N % M : ℕ) : ℝ) / M := by positivity
  have hratio1 : (((N % M : ℕ) : ℝ) / M) ≤ 1 := by
    apply (div_le_one hMr).2
    exact_mod_cast (Nat.mod_lt N hM).le
  have hpart : |∑ i ∈ range (N % M), f i| ≤ ∑ i ∈ range M, |f i| := by
    calc
      _ ≤ ∑ i ∈ range (N % M), |f i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range M, |f i| := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact range_mono (Nat.mod_lt N hM).le
        · intro i hi hnot
          exact abs_nonneg _
  have hwhole : |∑ i ∈ range M, f i| ≤ ∑ i ∈ range M, |f i| :=
    abs_sum_le_sum_abs _ _
  rw [he]
  calc
    _ ≤ |∑ i ∈ range (N % M), f i| +
        |(((N % M : ℕ) : ℝ) / M) * ∑ i ∈ range M, f i| := abs_sub _ _
    _ = |∑ i ∈ range (N % M), f i| +
        (((N % M : ℕ) : ℝ) / M) * |∑ i ∈ range M, f i| := by
          rw [abs_mul, abs_of_nonneg hratio0]
    _ ≤ (∑ i ∈ range M, |f i|) + 1 * (∑ i ∈ range M, |f i|) := by
      exact add_le_add hpart (mul_le_mul hratio1 hwhole (abs_nonneg _) (by positivity))
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lifespan_crt_periodic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (f : ∀ i, ZMod (m i) → ℝ) :
    Function.Periodic (fun k : ℕ => ∏ i, f i (k : ZMod (m i))) (∏ i, m i) := by
  intro k
  apply prod_congr rfl
  intro i hi
  have hm : ((∏ j, m j : ℕ) : ZMod (m i)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (dvd_prod_of_mem m hi)
  rw [Nat.cast_add, hm, add_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lifespan_crt_interval_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)]
    (hc : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (f : ∀ i, ZMod (m i) → ℝ) (N : ℕ) :
    |(∑ k ∈ range N, ∏ i, f i (k : ZMod (m i))) -
      ((N : ℝ) / ((∏ i, m i) : ℕ)) * (∏ i, ∑ r : ZMod (m i), f i r)| ≤
      2 * ∏ i, ∑ r : ZMod (m i), |f i r| := by
  have hM : 0 < ∏ i, m i := prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (m i)))
  have he := periodic_mean_error (fun k : ℕ => ∏ i, f i (k : ZMod (m i)))
    hM (lifespan_crt_periodic m f) N
  rw [lifespan_crt_sum m hc f] at he
  simpa only [abs_prod, lifespan_crt_sum m hc (fun i r => |f i r|)] using he
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def exclusionElementary {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (k : ℕ) : ℝ := ∑ t ∈ s.powersetCard k, ∏ i ∈ t, w i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def exclusionTruncation {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, (-1 : ℝ)^j * exclusionElementary s w j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_elementary_zero {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    exclusionElementary s w 0 = 1 := by simp [exclusionElementary]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_elementary_empty_succ {ι : Type*} (w : ι → ℝ) (k : ℕ) :
    exclusionElementary ∅ w (k + 1) = 0 := by
  have he : (∅ : Finset ι).powersetCard (k + 1) = ∅ :=
    powersetCard_eq_empty.mpr (by simp)
  simp [exclusionElementary, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_elementary_insert {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {a : ι} (ha : a ∉ s) (w : ι → ℝ) (k : ℕ) :
    exclusionElementary (insert a s) w (k + 1) =
      exclusionElementary s w (k + 1) + w a * exclusionElementary s w k := by
  have hd : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
    apply disjoint_left.2
    intro t ht hti
    rcases mem_image.mp hti with ⟨u, hu, rfl⟩
    exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self a u))
  unfold exclusionElementary
  rw [powersetCard_succ_insert ha, sum_union hd, sum_image]
  · rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro t ht
    exact prod_insert (fun hat => ha ((mem_powersetCard.mp ht).1 hat))
  · intro t ht u hu he
    have ht' : a ∉ t := fun hat => ha ((mem_powersetCard.mp ht).1 hat)
    have hu' : a ∉ u := fun hau => ha ((mem_powersetCard.mp hu).1 hau)
    simpa only [erase_insert ht', erase_insert hu'] using congrArg (fun t => t.erase a) he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_truncation_insert {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {a : ι} (ha : a ∉ s) (w : ι → ℝ) (k : ℕ) :
    exclusionTruncation (insert a s) w (k + 1) =
      exclusionTruncation s w (k + 1) - w a * exclusionTruncation s w k := by
  unfold exclusionTruncation
  rw [sum_range_succ', sum_range_succ' (fun j => (-1 : ℝ)^j * exclusionElementary s w j)]
  simp only [exclusion_elementary_zero, pow_zero, one_mul]
  simp_rw [exclusion_elementary_insert ha, mul_add, sum_add_distrib]
  rw [mul_sum]
  have he : (∑ j ∈ range k, (-1 : ℝ)^(j + 1) * (w a * exclusionElementary s w j)) =
      -(∑ j ∈ range k, w a * ((-1 : ℝ)^j * exclusionElementary s w j)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    rw [pow_succ]
    ring
  rw [he]
  ring
section
variable
  {ι : Type*}
  (s : Finset ι)
  (w : ι → ℝ)
include ι s w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_bonferroni
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (k : ℕ) :
    0 ≤ (-1 : ℝ)^k * ((∏ i ∈ s, (1 - w i)) - exclusionTruncation s w k) ∧
    (-1 : ℝ)^k * ((∏ i ∈ s, (1 - w i)) - exclusionTruncation s w k) ≤
      exclusionElementary s w k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
      cases k with
      | zero => simp [exclusionTruncation, exclusionElementary]
      | succ k =>
          simp [exclusionTruncation, exclusion_elementary_zero,
            exclusion_elementary_empty_succ, sum_range_succ']
  | @insert a s ha ih =>
      have hwa := hw a (mem_insert_self a s)
      have hws : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1 := fun i hi => hw i (mem_insert_of_mem hi)
      cases k with
      | zero =>
          simp only [pow_zero, one_mul, exclusionTruncation, range_zero, sum_empty,
            sub_zero, exclusion_elementary_zero]
          exact ⟨prod_nonneg (fun i hi => sub_nonneg.mpr (hw i hi).2),
            prod_le_one₀ (fun i hi => sub_nonneg.mpr (hw i hi).2)
              (fun i hi => sub_le_self _ (hw i hi).1)⟩
      | succ k =>
          have hk := ih hws k
          have hk1 := ih hws (k + 1)
          rw [prod_insert ha, exclusion_truncation_insert ha,
            exclusion_elementary_insert ha]
          have he : (-1 : ℝ)^(k + 1) *
              ((1 - w a) * (∏ i ∈ s, (1 - w i)) -
                (exclusionTruncation s w (k + 1) - w a * exclusionTruncation s w k)) =
              (-1 : ℝ)^(k + 1) *
                ((∏ i ∈ s, (1 - w i)) - exclusionTruncation s w (k + 1)) +
              w a * ((-1 : ℝ)^k *
                ((∏ i ∈ s, (1 - w i)) - exclusionTruncation s w k)) := by
            rw [pow_succ]
            ring
          rw [he]
          exact ⟨add_nonneg hk1.1 (mul_nonneg hwa.1 hk.1),
            (add_le_add) hk1.2 (mul_le_mul_of_nonneg_left hk.2 hwa.1)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_elementary_factorial
    (hw : ∀ i ∈ s, 0 ≤ w i) (k : ℕ) :
    exclusionElementary s w k * (k.factorial : ℝ) ≤ (∑ i ∈ s, w i)^k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
      cases k <;> simp [exclusion_elementary_zero, exclusion_elementary_empty_succ]
  | @insert a s ha ih =>
      have hwa := hw a (mem_insert_self a s)
      have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (mem_insert_of_mem hi)
      have hsum : 0 ≤ ∑ i ∈ s, w i := sum_nonneg hws
      cases k with
      | zero => simp [exclusion_elementary_zero]
      | succ k =>
          rw [exclusion_elementary_insert ha, sum_insert ha]
          have hk := ih hws k
          have hk1 := ih hws (k + 1)
          have hmul := mul_le_mul_of_nonneg_left hk
            (show 0 ≤ w a * ((k + 1 : ℕ) : ℝ) by positivity)
          have hpow := pow_add_mul_le_add_pow hsum
            (show 0 ≤ 2 * (∑ i ∈ s, w i) + w a by positivity) (k + 1)
          simp only [Nat.add_sub_cancel] at hpow
          have he : (exclusionElementary s w (k + 1) + w a * exclusionElementary s w k) *
                ((k + 1).factorial : ℝ) =
              exclusionElementary s w (k + 1) * ((k + 1).factorial : ℝ) +
                (w a * ((k + 1 : ℕ) : ℝ)) * (exclusionElementary s w k * (k.factorial : ℝ)) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
            ring
          rw [he]
          calc
            _ ≤ (∑ i ∈ s, w i)^(k + 1) +
                (w a * ((k + 1 : ℕ) : ℝ)) * (∑ i ∈ s, w i)^k := add_le_add hk1 hmul
            _ = (∑ i ∈ s, w i)^(k + 1) +
                ((k + 1 : ℕ) : ℝ) * (∑ i ∈ s, w i)^k * w a := by ring
            _ ≤ ((∑ i ∈ s, w i) + w a)^(k + 1) := hpow
            _ = _ := by rw [add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_elementary_le_pow_div_factorial  (hw : ∀ i ∈ s, 0 ≤ w i) (k : ℕ) :
    exclusionElementary s w k ≤ (∑ i ∈ s, w i)^k / (k.factorial : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)).2
  exact exclusion_elementary_factorial s w hw k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_truncation_error
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (k : ℕ) :
    |(∏ i ∈ s, (1 - w i)) - exclusionTruncation s w k| ≤
      exclusionElementary s w k := by
  obtain ⟨h0, h1⟩ := exclusion_bonferroni s w hw k
  calc
    _ = |(-1 : ℝ)^k * ((∏ i ∈ s, (1 - w i)) - exclusionTruncation s w k)| := by
      simp [abs_mul]
    _ = _ := abs_of_nonneg h0
    _ ≤ _ := h1
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_average_remainder {ι Ω : Type*} (s : Finset ι) (t : Finset Ω)
    (μ : Ω → ℝ) (X : Ω → ι → ℝ) (hμ : ∀ x ∈ t, 0 ≤ μ x)
    (hX : ∀ x ∈ t, ∀ i ∈ s, 0 ≤ X x i ∧ X x i ≤ 1) (k : ℕ) :
    |(∑ x ∈ t, μ x * ∏ i ∈ s, (1 - X x i)) -
      (∑ x ∈ t, μ x * exclusionTruncation s (X x) k)| ≤
      ∑ x ∈ t, μ x * exclusionElementary s (X x) k := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ t, |μ x * (∏ i ∈ s, (1 - X x i)) -
        μ x * exclusionTruncation s (X x) k| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      rw [← mul_sub, abs_mul, abs_of_nonneg (hμ x hx)]
      exact mul_le_mul_of_nonneg_left (exclusion_truncation_error s (X x) (hX x hx) k) (hμ x hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_average_truncation_error {ι Ω : Type*} (s : Finset ι) (t : Finset Ω)
    (μ : Ω → ℝ) (X : Ω → ι → ℝ) (v : ι → ℝ) (d : ℕ → ℝ) (k : ℕ)
    (hd : ∀ j < k, |(∑ x ∈ t, μ x * exclusionElementary s (X x) j) -
      exclusionElementary s v j| ≤ d j) :
    |(∑ x ∈ t, μ x * exclusionTruncation s (X x) k) -
      exclusionTruncation s v k| ≤ ∑ j ∈ range k, d j := by
  have he : (∑ x ∈ t, μ x * exclusionTruncation s (X x) k) - exclusionTruncation s v k =
      ∑ j ∈ range k, (-1 : ℝ)^j *
        ((∑ x ∈ t, μ x * exclusionElementary s (X x) j) - exclusionElementary s v j) := by
    simp only [exclusionTruncation, mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mul_sub, mul_sum]
    congr 1
    apply sum_congr rfl
    intro x hx
    ring
  rw [he]
  calc
    _ ≤ ∑ j ∈ range k, |(-1 : ℝ)^j *
        ((∑ x ∈ t, μ x * exclusionElementary s (X x) j) - exclusionElementary s v j)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hd j (mem_range.mp hj)
section
variable
  {ι Ω : Type*}
  (s : Finset ι)
  (t : Finset Ω)
  (μ : Ω → ℝ)
  (X : Ω → ι → ℝ)
  (v : ι → ℝ)
  (d : ℕ → ℝ)
  (hμ : ∀ x ∈ t, 0 ≤ μ x)
  (hX : ∀ x ∈ t, ∀ i ∈ s, 0 ≤ X x i ∧ X x i ≤ 1)
  (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1)
  (k : ℕ)
  (hd : ∀ j ≤ k, |(∑ x ∈ t, μ x * exclusionElementary s (X x) j) -
      exclusionElementary s v j| ≤ d j)
include ι Ω s t μ X v d hμ hX hv k hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_moment_transfer  :
    |(∑ x ∈ t, μ x * ∏ i ∈ s, (1 - X x i)) - (∏ i ∈ s, (1 - v i))| ≤
      2 * exclusionElementary s v k + ∑ j ∈ range (k + 1), d j := by
  have hrem := exclusion_average_remainder s t μ X hμ hX k
  have htrunc := exclusion_average_truncation_error s t μ X v d k
    (fun j hj => hd j hj.le)
  have hvrem := exclusion_truncation_error s v hv k
  have hmoment := (le_abs_self ((∑ x ∈ t, μ x * exclusionElementary s (X x) k) -
    exclusionElementary s v k)).trans (hd k le_rfl)
  have htri := abs_sub_le
    (∑ x ∈ t, μ x * ∏ i ∈ s, (1 - X x i))
    (∑ x ∈ t, μ x * exclusionTruncation s (X x) k) (∏ i ∈ s, (1 - v i))
  have htri₂ := abs_sub_le (∑ x ∈ t, μ x * exclusionTruncation s (X x) k)
    (exclusionTruncation s v k) (∏ i ∈ s, (1 - v i))
  rw [abs_sub_comm (∏ i ∈ s, (1 - v i))] at hvrem
  rw [sum_range_succ]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_moment_transfer_factorial  :
    |(∑ x ∈ t, μ x * ∏ i ∈ s, (1 - X x i)) - (∏ i ∈ s, (1 - v i))| ≤
      2 * ((∑ i ∈ s, v i)^k / (k.factorial : ℝ)) + ∑ j ∈ range (k + 1), d j := by
  refine (exclusion_moment_transfer s t μ X v d hμ hX hv k hd).trans ?_
  have he := exclusion_elementary_le_pow_div_factorial s v (fun i hi => (hv i hi).1) k
  linarith
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def exclusionLocalMean {ι : Type*} (m : ι → ℕ) [∀ i, NeZero (m i)]
    (X : ∀ i, ZMod (m i) → ℝ) (i : ι) : ℝ := (∑ r, X i r) / (m i : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def exclusionLocalMass {ι : Type*} (m : ι → ℕ) [∀ i, NeZero (m i)]
    (X : ∀ i, ZMod (m i) → ℝ) (i : ι) : ℝ := ∑ r, |X i r|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_local_mean_unit {ι : Type*} (m : ι → ℕ) [∀ i, NeZero (m i)]
    (X : ∀ i, ZMod (m i) → ℝ) (i : ι) (hX : ∀ r, 0 ≤ X i r ∧ X i r ≤ 1) :
    0 ≤ exclusionLocalMean m X i ∧ exclusionLocalMean m X i ≤ 1 := by
  have hm : (0 : ℝ) < m i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (m i))
  constructor
  · exact div_nonneg (sum_nonneg (fun r hr => (hX r).1)) hm.le
  · apply (div_le_one hm).2
    calc
      (∑ r, X i r) ≤ ∑ _r : ZMod (m i), (1 : ℝ) := sum_le_sum (fun r hr => (hX r).2)
      _ = _ := by simp [ZMod.card]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_elementary_one {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    exclusionElementary s w 1 = ∑ i ∈ s, w i := by
  classical
  simp [exclusionElementary, powersetCard_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_product_defect_le_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    1 - ∏ i ∈ s, (1 - w i) ≤ ∑ i ∈ s, w i := by
  have h := (exclusion_bonferroni s w hw 2).1
  norm_num [exclusionTruncation, sum_range_succ, exclusion_elementary_zero,
    exclusion_elementary_one] at h
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def visitExclusion {R : Type*} [DecidableEq R]
    (visits : Finset ℕ) (h : ℕ → R) (η : ℕ → ℝ) (r : R) : ℝ :=
  1 - ∏ i ∈ visits, (1 - η i * (if r = h i then 1 else 0))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem visit_exclusion_unit {R : Type*} [DecidableEq R]
    (visits : Finset ℕ) (h : ℕ → R) (η : ℕ → ℝ)
    (hη : ∀ i ∈ visits, 0 ≤ η i ∧ η i ≤ 1) (r : R) :
    0 ≤ visitExclusion visits h η r ∧ visitExclusion visits h η r ≤ 1 := by
  have hd : ∀ i ∈ visits, 0 ≤ η i * (if r = h i then 1 else 0) ∧
      η i * (if r = h i then 1 else 0) ≤ 1 := by
    intro i hi
    by_cases hir : r = h i
    · simpa [hir] using hη i hi
    · simp [hir]
  have hp0 : 0 ≤ ∏ i ∈ visits, (1 - η i * (if r = h i then 1 else 0)) :=
    prod_nonneg (fun i hi => sub_nonneg.mpr (hd i hi).2)
  have hp1 : (∏ i ∈ visits, (1 - η i * (if r = h i then 1 else 0))) ≤ 1 :=
    prod_le_one₀ (fun i hi => sub_nonneg.mpr (hd i hi).2)
      (fun i hi => sub_le_self _ (hd i hi).1)
  dsimp [visitExclusion]
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem visit_exclusion_mass {R : Type*} [Fintype R] [DecidableEq R]
    (visits : Finset ℕ) (h : ℕ → R) (η : ℕ → ℝ)
    (hη : ∀ i ∈ visits, 0 ≤ η i ∧ η i ≤ 1) :
    (∑ r : R, visitExclusion visits h η r) ≤ ∑ i ∈ visits, η i := by
  have hb : ∀ r, visitExclusion visits h η r ≤
      ∑ i ∈ visits, η i * (if r = h i then 1 else 0) := by
    intro r
    apply exclusion_product_defect_le_sum
    intro i hi
    by_cases hir : r = h i
    · simpa [hir] using hη i hi
    · simp [hir]
  calc
    _ ≤ ∑ r : R, ∑ i ∈ visits, η i * (if r = h i then 1 else 0) :=
      sum_le_sum (fun r hr => hb r)
    _ = _ := by rw [sum_comm]; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem visit_exclusion_mean_bound (q : ℕ) [NeZero q]
    (visits : Finset ℕ) (h : ℕ → ZMod q) (η : ℕ → ℝ)
    (hη : ∀ i ∈ visits, 0 ≤ η i ∧ η i ≤ 1) :
    (∑ r : ZMod q, visitExclusion visits h η r) / (q : ℝ) ≤
      (∑ i ∈ visits, η i) / (q : ℝ) := by
  exact div_le_div_of_nonneg_right (visit_exclusion_mass visits h η hη) (Nat.cast_nonneg q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_exp_lower {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    Real.exp (-2 * v) ≤ 1 - v := by
  have hp : 0 < 1 - v := by linarith
  have hl : -2 * v ≤ 1 - (1 - v)⁻¹ := by
    apply (mul_le_mul_iff_right₀ hp).mp
    have hinv := mul_inv_cancel₀ hp.ne'
    have hquad := mul_nonneg hv0 (show 0 ≤ 1 - 2 * v by linarith)
    nlinarith
  have hlog := hl.trans (Real.one_sub_inv_le_log_of_pos hp)
  calc
    _ ≤ Real.exp (Real.log (1 - v)) := Real.exp_le_exp.mpr hlog
    _ = _ := Real.exp_log hp
section
variable
  {ι : Type*}
  (s : Finset ι)
  (v : ι → ℝ)
  (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1 / 2)
include ι s v hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_product_exp_lower  :
    Real.exp (-2 * ∑ i ∈ s, v i) ≤ ∏ i ∈ s, (1 - v i) := by
  calc
    _ = ∏ i ∈ s, Real.exp (-2 * v i) := by rw [mul_sum, Real.exp_sum]
    _ ≤ _ := prod_le_prod₀ (fun i hi => (Real.exp_pos _).le)
      (fun i hi => exclusion_exp_lower (hv i hi).1 (hv i hi).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_relative_error  {A E : ℝ}
    (hE : |A - ∏ i ∈ s, (1 - v i)| ≤ E) :
    |A / (∏ i ∈ s, (1 - v i)) - 1| ≤
      Real.exp (2 * ∑ i ∈ s, v i) * E := by
  have hp := exclusion_product_exp_lower s v hv
  have hp0 : 0 < ∏ i ∈ s, (1 - v i) := (Real.exp_pos _).trans_le hp
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE
  calc
    _ = |A - ∏ i ∈ s, (1 - v i)| / (∏ i ∈ s, (1 - v i)) := by
      calc
        _ = |(A - ∏ i ∈ s, (1 - v i)) / (∏ i ∈ s, (1 - v i))| := by
          congr 1
          field_simp
        _ = _ := by rw [abs_div, abs_of_pos hp0]
    _ ≤ E / (∏ i ∈ s, (1 - v i)) := div_le_div_of_nonneg_right hE hp0.le
    _ ≤ E / Real.exp (-2 * ∑ i ∈ s, v i) :=
      div_le_div_of_nonneg_left hE0 (Real.exp_pos _) hp
    _ = _ := by rw [show -2 * (∑ i ∈ s, v i) = -(2 * ∑ i ∈ s, v i) by ring,
      Real.exp_neg]; field_simp
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinguished_crt_error {ι : Type*} [DecidableEq ι]
    (q : ℕ) [NeZero q] (m : ι → ℕ) [∀ i, NeZero (m i)]
    (hc : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (hqm : ∀ i, Nat.Coprime q (m i)) (F : ZMod q → ℝ)
    (X : ∀ i, ZMod (m i) → ℝ) (s : Finset ι) (N : ℕ) :
    |(∑ n ∈ range N, F (n : ZMod q) * ∏ i ∈ s, X i (n : ZMod (m i))) -
      ((N : ℝ) / q) * (∑ r : ZMod q, F r) * (∏ i ∈ s, exclusionLocalMean m X i)| ≤
      2 * (∑ r : ZMod q, |F r|) * ∏ i ∈ s, exclusionLocalMass m X i := by
  let M : Unit ⊕ s → ℕ := Sum.elim (fun _ => q) (fun i => m i)
  let W : ∀ i, ZMod (M i) → ℝ := fun i =>
    match i with
    | .inl _ => F
    | .inr j => X j
  let : ∀ i, NeZero (M i) := fun i => by
    cases i <;> dsimp [M] <;> infer_instance
  have hM : Pairwise (fun i j => Nat.Coprime (M i) (M j)) := by
    intro i j hij
    cases i with
    | inl i =>
        cases j with
        | inl j => exact False.elim (hij (by congr))
        | inr j => exact hqm j
    | inr i =>
        cases j with
        | inl j => exact (hqm i).symm
        | inr j => exact hc (fun h => hij (congrArg Sum.inr (Subtype.ext h)))
  have he := lifespan_crt_interval_error M hM W N
  simp only [Fintype.prod_sum_type, Fintype.prod_unique] at he
  change |(∑ n ∈ range N, F (n : ZMod q) * ∏ i : s, X i (n : ZMod (m i))) -
      ((N : ℝ) / ((q * ∏ i : s, m i) : ℕ)) *
        ((∑ r : ZMod q, F r) * ∏ i : s, ∑ r, X i r)| ≤
      2 * ((∑ r : ZMod q, |F r|) * ∏ i : s, ∑ r, |X i r|) at he
  have hp : ∀ n : ℕ, (∏ i : s, X i (n : ZMod (m i))) =
      ∏ i ∈ s, X i (n : ZMod (m i)) := fun n =>
    prod_coe_sort s (fun i => X i (n : ZMod (m i)))
  simp_rw [hp] at he
  rw [prod_coe_sort s m, prod_coe_sort s (fun i => ∑ r, X i r),
    prod_coe_sort s (fun i => ∑ r, |X i r|)] at he
  have hmain : ((N : ℝ) / ((q * ∏ i ∈ s, m i) : ℕ)) *
        ((∑ r : ZMod q, F r) * ∏ i ∈ s, ∑ r, X i r) =
      ((N : ℝ) / q) * (∑ r : ZMod q, F r) * ∏ i ∈ s, exclusionLocalMean m X i := by
    simp only [exclusionLocalMean, prod_div_distrib, Nat.cast_mul, prod_natCast]
    ring
  rw [hmain] at he
  simpa only [exclusionLocalMass, mul_assoc] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def activeCongruenceWeight (q N : ℕ) (r : ZMod q) (n : ℕ) : ℝ :=
  (q : ℝ) / N * (if (n : ZMod q) = r then 1 else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_congruence_weight_nonneg (q N : ℕ) (r : ZMod q) (n : ℕ) :
    0 ≤ activeCongruenceWeight q N r n := by
  unfold activeCongruenceWeight
  positivity
section
variable
  {ι : Type*}
  [sharedInstance1 : DecidableEq ι]
  (q : ℕ)
  [sharedInstance3 : NeZero q]
  (m : ι → ℕ)
  [sharedInstance5 : ∀ i, NeZero (m i)]
  (hc : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
  (hqm : ∀ i, Nat.Coprime q (m i))
  (r : ZMod q)
  (X : ∀ i, ZMod (m i) → ℝ)
  (s : Finset ι)
include ι sharedInstance1 q sharedInstance3 m sharedInstance5 hc hqm r X s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conditioned_crt_monomial  {N : ℕ} (hN : 0 < N) :
    |(∑ n ∈ range N, activeCongruenceWeight q N r n * ∏ i ∈ s, X i (n : ZMod (m i))) -
      (∏ i ∈ s, exclusionLocalMean m X i)| ≤
      (2 * (q : ℝ) / N) * ∏ i ∈ s, exclusionLocalMass m X i := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 ≤ (q : ℝ) / N := by positivity
  have he := distinguished_crt_error q m hc hqm (fun t => if t = r then 1 else 0) X s N
  simp only [sum_ite_eq', mem_univ, if_true, abs_ite, abs_one, abs_zero, mul_one] at he
  have halg : (∑ n ∈ range N, activeCongruenceWeight q N r n * ∏ i ∈ s, X i (n : ZMod (m i))) -
      (∏ i ∈ s, exclusionLocalMean m X i) =
      ((q : ℝ) / N) *
        ((∑ n ∈ range N, (if (n : ZMod q) = r then 1 else 0) * ∏ i ∈ s, X i (n : ZMod (m i))) -
          ((N : ℝ) / q) * ∏ i ∈ s, exclusionLocalMean m X i) := by
    simp only [activeCongruenceWeight, mul_assoc, ← mul_sum]
    field_simp
  rw [halg, abs_mul, abs_of_nonneg hs]
  calc
    _ ≤ ((q : ℝ) / N) * (2 * ∏ i ∈ s, exclusionLocalMass m X i) :=
      mul_le_mul_of_nonneg_left he hs
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conditioned_crt_moment  {N : ℕ} (hN : 0 < N) (k : ℕ) :
    |(∑ n ∈ range N, activeCongruenceWeight q N r n *
        exclusionElementary s (fun i => X i (n : ZMod (m i))) k) -
      exclusionElementary s (exclusionLocalMean m X) k| ≤
      (2 * (q : ℝ) / N) * exclusionElementary s (exclusionLocalMass m X) k := by
  have he : (∑ n ∈ range N, activeCongruenceWeight q N r n *
        exclusionElementary s (fun i => X i (n : ZMod (m i))) k) -
      exclusionElementary s (exclusionLocalMean m X) k =
      ∑ t ∈ s.powersetCard k,
        ((∑ n ∈ range N, activeCongruenceWeight q N r n * ∏ i ∈ t, X i (n : ZMod (m i))) -
          ∏ i ∈ t, exclusionLocalMean m X i) := by
    simp only [exclusionElementary, mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ t ∈ s.powersetCard k,
        |(∑ n ∈ range N, activeCongruenceWeight q N r n * ∏ i ∈ t, X i (n : ZMod (m i))) -
          ∏ i ∈ t, exclusionLocalMean m X i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ s.powersetCard k,
        (2 * (q : ℝ) / N) * ∏ i ∈ t, exclusionLocalMass m X i := by
      exact sum_le_sum (fun t ht => conditioned_crt_monomial q m hc hqm r X t hN)
    _ = _ := by rw [← mul_sum]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conditioned_crt_product_error
    (hX : ∀ i ∈ s, ∀ t, 0 ≤ X i t ∧ X i t ≤ 1) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    |(∑ n ∈ range N, activeCongruenceWeight q N r n *
        ∏ i ∈ s, (1 - X i (n : ZMod (m i)))) -
      (∏ i ∈ s, (1 - exclusionLocalMean m X i))| ≤
      2 * ((∑ i ∈ s, exclusionLocalMean m X i)^k / (k.factorial : ℝ)) +
        (2 * (q : ℝ) / N) * ∑ j ∈ range (k + 1), exclusionElementary s (exclusionLocalMass m X) j := by
  have he := exclusion_moment_transfer_factorial s (range N) (activeCongruenceWeight q N r)
    (fun n i => X i (n : ZMod (m i))) (exclusionLocalMean m X)
    (fun j => (2 * (q : ℝ) / N) * exclusionElementary s (exclusionLocalMass m X) j)
    (fun n hn => active_congruence_weight_nonneg q N r n)
    (fun n hn i hi => hX i hi _) (fun i hi => exclusion_local_mean_unit m X i (hX i hi)) k
    (fun j hj => conditioned_crt_moment q m hc hqm r X s hN j)
  rwa [← mul_sum] at he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conditioned_crt_relative_error
    (hX : ∀ i ∈ s, ∀ t, 0 ≤ X i t ∧ X i t ≤ 1)
    (hsmall : ∀ i ∈ s, exclusionLocalMean m X i ≤ 1 / 2)
    {N : ℕ} (hN : 0 < N) (k : ℕ) :
    |(∑ n ∈ range N, activeCongruenceWeight q N r n *
        ∏ i ∈ s, (1 - X i (n : ZMod (m i)))) /
        (∏ i ∈ s, (1 - exclusionLocalMean m X i)) - 1| ≤
      Real.exp (2 * ∑ i ∈ s, exclusionLocalMean m X i) *
        (2 * ((∑ i ∈ s, exclusionLocalMean m X i)^k / (k.factorial : ℝ)) +
          (2 * (q : ℝ) / N) * ∑ j ∈ range (k + 1), exclusionElementary s (exclusionLocalMass m X) j) := by
  apply exclusion_relative_error s (exclusionLocalMean m X)
    (fun i hi => ⟨(exclusion_local_mean_unit m X i (hX i hi)).1, hsmall i hi⟩)
  exact conditioned_crt_product_error q m hc hqm r X s hX hN k
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_factorial_exp_bound {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (k : ℕ) :
    ℓ^k / (k.factorial : ℝ) ≤ Real.exp (3 * ℓ - k) := by
  rw [Real.exp_sub]
  apply (le_div_iff₀ (Real.exp_pos _)).2
  have he : (Real.exp 1)^k = Real.exp (k : ℝ) := by
    rw [← Real.exp_nat_mul]
    simp
  calc
    (ℓ^k / (k.factorial : ℝ)) * Real.exp (k : ℝ) =
        (Real.exp 1 * ℓ)^k / (k.factorial : ℝ) := by rw [mul_pow, he]; ring
    _ ≤ Real.exp (Real.exp 1 * ℓ) := Real.pow_div_factorial_le_exp _ (by positivity) k
    _ ≤ Real.exp (3 * ℓ) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hℓ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_truncated_mass_bound {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (k : ℕ) :
    (∑ j ∈ range (k + 1), exclusionElementary s c j) ≤
      (k + 1 : ℕ) * (1 + ∑ i ∈ s, c i)^k := by
  have hsum : 0 ≤ ∑ i ∈ s, c i := sum_nonneg hc
  calc
    _ ≤ ∑ _j ∈ range (k + 1), (1 + ∑ i ∈ s, c i)^k := by
      apply sum_le_sum
      intro j hj
      have hjk : j ≤ k := by have := mem_range.mp hj; omega
      calc
        exclusionElementary s c j ≤ (∑ i ∈ s, c i)^j / (j.factorial : ℝ) :=
          exclusion_elementary_le_pow_div_factorial s c hc j
        _ ≤ (∑ i ∈ s, c i)^j := div_le_self (pow_nonneg hsum j)
          (by exact_mod_cast Nat.factorial_pos j)
        _ ≤ (1 + ∑ i ∈ s, c i)^j := pow_le_pow_left₀ hsum (by linarith) j
        _ ≤ (1 + ∑ i ∈ s, c i)^k := pow_le_pow_right₀ (by linarith) hjk
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_relative_tail_small {ℓ B : ℝ} (hℓ : 0 ≤ ℓ) (k : ℕ)
    (hk : 5 * ℓ + B + Real.log 4 ≤ (k : ℝ)) :
    Real.exp (2 * ℓ) * (2 * (ℓ^k / (k.factorial : ℝ))) ≤ Real.exp (-B) / 2 := by
  calc
    _ ≤ Real.exp (2 * ℓ) * (2 * Real.exp (3 * ℓ - k)) := by
      gcongr
      exact exclusion_factorial_exp_bound hℓ k
    _ = 2 * Real.exp (5 * ℓ - k) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 2 * Real.exp (-B - Real.log 4) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_relative_arithmetic_small {ℓ B C q N T : ℝ}
    (hN : 0 < N) (hq : 0 ≤ q) (k : ℕ)
    (hT : T ≤ (k + 1 : ℕ) * (1 + C)^k)
    (hsize : 4 * q * (k + 1 : ℕ) * Real.exp (B + 2 * ℓ) * (1 + C)^k ≤ N) :
    Real.exp (2 * ℓ) * ((2 * q / N) * T) ≤ Real.exp (-B) / 2 := by
  have hexp : Real.exp (B + 2 * ℓ) * Real.exp (-B) = Real.exp (2 * ℓ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ Real.exp (2 * ℓ) * ((2 * q / N) * ((k + 1 : ℕ) * (1 + C)^k)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT (by positivity)) (by positivity)
    _ = ((4 * q * (k + 1 : ℕ) * Real.exp (B + 2 * ℓ) * (1 + C)^k) / N) *
        (Real.exp (-B) / 2) := by
      rw [show (4 * q * (k + 1 : ℕ) * Real.exp (B + 2 * ℓ) * (1 + C)^k / N) *
          (Real.exp (-B) / 2) =
          (2 * q / N) * (k + 1 : ℕ) * (1 + C)^k *
            (Real.exp (B + 2 * ℓ) * Real.exp (-B)) by ring, hexp]
      ring
    _ ≤ 1 * (Real.exp (-B) / 2) :=
      mul_le_mul_of_nonneg_right ((div_le_one hN).2 hsize) (by positivity)
    _ = _ := one_mul _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residue_replacement_error_small {ℓ B C q N T : ℝ}
    (hℓ : 0 ≤ ℓ) (hN : 0 < N) (hq : 0 ≤ q) (k : ℕ)
    (hk : 5 * ℓ + B + Real.log 4 ≤ (k : ℝ))
    (hT : T ≤ (k + 1 : ℕ) * (1 + C)^k)
    (hsize : 4 * q * (k + 1 : ℕ) * Real.exp (B + 2 * ℓ) * (1 + C)^k ≤ N) :
    Real.exp (2 * ℓ) * (2 * (ℓ^k / (k.factorial : ℝ)) + (2 * q / N) * T) ≤
      Real.exp (-B) := by
  rw [mul_add]
  have htail := exclusion_relative_tail_small hℓ k hk
  have harith := exclusion_relative_arithmetic_small hN hq k hT hsize
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residue_size_condition_of_log {ℓ B C q N : ℝ}
    (hC : 0 ≤ C) (hq : 0 < q) (hN : 0 < N) (k : ℕ)
    (hlog : Real.log 4 + Real.log q + Real.log (k + 1 : ℕ) + B + 2 * ℓ +
      (k : ℝ) * Real.log (1 + C) ≤ Real.log N) :
    4 * q * (k + 1 : ℕ) * Real.exp (B + 2 * ℓ) * (1 + C)^k ≤ N := by
  apply (Real.log_le_log_iff (by positivity) hN).mp
  have he : Real.log (4 * q * (k + 1 : ℕ) * Real.exp (B + 2 * ℓ) * (1 + C)^k) =
      Real.log 4 + Real.log q + Real.log (k + 1 : ℕ) + B + 2 * ℓ +
        (k : ℝ) * Real.log (1 + C) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hq.ne', Real.log_exp, Real.log_pow]
    ring
  rwa [he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conditioned_crt_exponential_error {ι : Type*} [DecidableEq ι]
    (q : ℕ) [NeZero q] (m : ι → ℕ) [∀ i, NeZero (m i)]
    (hc : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (hqm : ∀ i, Nat.Coprime q (m i)) (r : ZMod q)
    (X : ∀ i, ZMod (m i) → ℝ) (s : Finset ι)
    (hX : ∀ i ∈ s, ∀ t, 0 ≤ X i t ∧ X i t ≤ 1)
    (hsmall : ∀ i ∈ s, exclusionLocalMean m X i ≤ 1 / 2)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (B : ℝ)
    (hk : 5 * (∑ i ∈ s, exclusionLocalMean m X i) + B + Real.log 4 ≤ (k : ℝ))
    (hsize : 4 * (q : ℝ) * (k + 1 : ℕ) *
      Real.exp (B + 2 * ∑ i ∈ s, exclusionLocalMean m X i) *
        (1 + ∑ i ∈ s, exclusionLocalMass m X i)^k ≤ N) :
    |(∑ n ∈ range N, activeCongruenceWeight q N r n *
        ∏ i ∈ s, (1 - X i (n : ZMod (m i)))) /
        (∏ i ∈ s, (1 - exclusionLocalMean m X i)) - 1| ≤ Real.exp (-B) := by
  refine (conditioned_crt_relative_error q m hc hqm r X s hX hsmall hN k).trans ?_
  exact residue_replacement_error_small
    (sum_nonneg (fun i hi => (exclusion_local_mean_unit m X i (hX i hi)).1))
    (by exact_mod_cast hN) (Nat.cast_nonneg q) k hk
    (exclusion_truncated_mass_bound s (exclusionLocalMass m X)
      (fun i hi => sum_nonneg (fun t ht => abs_nonneg _)) k) hsize
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_interval_sum {A : Type*} [AddCommMonoid A]
    (f : ℤ → A) (z : ℤ) (N : ℕ) :
    (∑ n ∈ range N, f (z + n)) = ∑ n ∈ Ico z (z + N), f n := by
  refine sum_bij (fun n hn => z + (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_range] at hn
    simp only [mem_Ico]
    omega
  · intro a ha b hb he
    omega
  · intro n hn
    simp only [mem_Ico] at hn
    refine ⟨(n - z).toNat, ?_, ?_⟩
    · simp only [mem_range]
      omega
    · omega
  · intro n hn
    rfl
section
variable
  {ι : Type*}
  (m : ι → ℕ)
  [sharedInstance2 : ∀ i, NeZero (m i)]
  (X : ∀ i, ZMod (m i) → ℝ)
  (z : ℤ)
  (i : ι)
include ι m sharedInstance2 X z i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_local_mean_translate  :
    exclusionLocalMean m (fun j t => X j ((z : ZMod (m j)) + t)) i =
      exclusionLocalMean m X i := by
  unfold exclusionLocalMean
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft (z : ZMod (m i))) (X i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_local_mass_translate  :
    exclusionLocalMass m (fun j t => X j ((z : ZMod (m j)) + t)) i =
      exclusionLocalMass m X i := by
  unfold exclusionLocalMass
  exact Equiv.sum_comp (Equiv.addLeft (z : ZMod (m i))) (fun t => |X i t|)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def activeIntegerCongruenceWeight (q N : ℕ) (r : ZMod q) (n : ℤ) : ℝ :=
  (q : ℝ) / N * (if (n : ZMod q) = r then 1 else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_congruence_weight_translate (q N : ℕ) (r : ZMod q) (z : ℤ) (n : ℕ) :
    activeCongruenceWeight q N (r - z) n =
      activeIntegerCongruenceWeight q N r (z + n) := by
  simp only [activeCongruenceWeight, activeIntegerCongruenceWeight, Int.cast_add,
    Int.cast_natCast, eq_sub_iff_add_eq, add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conditioned_crt_integer_interval {ι : Type*} [DecidableEq ι]
    (q : ℕ) [NeZero q] (m : ι → ℕ) [∀ i, NeZero (m i)]
    (hc : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (hqm : ∀ i, Nat.Coprime q (m i)) (r : ZMod q)
    (X : ∀ i, ZMod (m i) → ℝ) (s : Finset ι)
    (hX : ∀ i ∈ s, ∀ t, 0 ≤ X i t ∧ X i t ≤ 1)
    (hsmall : ∀ i ∈ s, exclusionLocalMean m X i ≤ 1 / 2)
    {N : ℕ} (hN : 0 < N) (z : ℤ) (k : ℕ) (B : ℝ)
    (hk : 5 * (∑ i ∈ s, exclusionLocalMean m X i) + B + Real.log 4 ≤ (k : ℝ))
    (hsize : 4 * (q : ℝ) * (k + 1 : ℕ) *
      Real.exp (B + 2 * ∑ i ∈ s, exclusionLocalMean m X i) *
        (1 + ∑ i ∈ s, exclusionLocalMass m X i)^k ≤ N) :
    |(∑ n ∈ Ico z (z + N), activeIntegerCongruenceWeight q N r n *
        ∏ i ∈ s, (1 - X i (n : ZMod (m i)))) /
        (∏ i ∈ s, (1 - exclusionLocalMean m X i)) - 1| ≤ Real.exp (-B) := by
  have hsmall' : ∀ i ∈ s,
      exclusionLocalMean m (fun j t => X j ((z : ZMod (m j)) + t)) i ≤ 1 / 2 := by
    intro i hi
    simpa only [exclusion_local_mean_translate] using hsmall i hi
  have he := conditioned_crt_exponential_error q m hc hqm (r - z)
    (fun j t => X j ((z : ZMod (m j)) + t)) s (fun i hi t => hX i hi _) hsmall' hN k B
    (by simpa only [exclusion_local_mean_translate] using hk)
    (by simpa only [exclusion_local_mean_translate, exclusion_local_mass_translate] using hsize)
  simp_rw [exclusion_local_mean_translate, active_congruence_weight_translate] at he
  rw [← integer_interval_sum]
  simpa only [Int.cast_add, Int.cast_natCast] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restore_deterministic_damping {A P D E : ℝ} (hP : 0 < P) (hD : 0 ≤ D)
    (hE : |A / P - 1| ≤ E) : |D * A - D * P| ≤ E * (D * P) := by
  have he : |A / P - 1| * P = |A - P| := by
    calc
      _ = |(A / P - 1) * P| := by rw [abs_mul, abs_of_pos hP]
      _ = _ := by congr 1; field_simp
  have hb := mul_le_mul_of_nonneg_right hE hP.le
  rw [he] at hb
  calc
    _ = D * |A - P| := by rw [← mul_sub, abs_mul, abs_of_nonneg hD]
    _ ≤ D * (E * P) := mul_le_mul_of_nonneg_left hb hD
    _ = _ := by ring
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_congruences_product_iff {ι : Type*} (m : ι → ℕ) (s : Finset ι)
    (hc : (s : Set ι).Pairwise (fun i j => Nat.Coprime (m i) (m j))) (n c : ℤ) :
    (∀ i ∈ s, (n : ZMod (m i)) = (c : ZMod (m i))) ↔
      (n : ZMod (∏ i ∈ s, m i)) = (c : ZMod (∏ i ∈ s, m i)) := by
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub]
  rw [prod_natCast]
  constructor
  · intro h
    exact prod_dvd_of_coprime (fun i hi j hj hij => (hc hi hj hij).isCoprime) h
  · intro h i hi
    exact (dvd_prod_of_mem (fun j => (m j : ℤ)) hi).trans h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_congruences_representative {ι : Type*}
    (m : ι → ℕ) [∀ i, NeZero (m i)] (s : Finset ι)
    (hc : (s : Set ι).Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (r : ∀ i, ZMod (m i)) :
    ∃ c : ℤ, ∀ n : ℤ, (∀ i ∈ s, (n : ZMod (m i)) = r i) ↔
      (n : ZMod (∏ i ∈ s, m i)) = (c : ZMod (∏ i ∈ s, m i)) := by
  have hm : ∀ i ∈ s, m i ≠ 0 := fun i hi => NeZero.ne (m i)
  let c := Nat.chineseRemainderOfFinset (fun i => (r i).val) m s hm hc
  have hr : ∀ i ∈ s, ((c.val : ℤ) : ZMod (m i)) = r i := by
    intro i hi
    rw [Int.cast_natCast]
    have he : (c.val : ZMod (m i)) = ((r i).val : ZMod (m i)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 (c.property i hi)
    exact he.trans (ZMod.natCast_zmod_val (r i))
  refine ⟨c.val, ?_⟩
  intro n
  rw [← integer_congruences_product_iff m s hc n c.val]
  constructor
  · intro h i hi
    exact (h i hi).trans (hr i hi).symm
  · intro h i hi
    exact (h i hi).trans (hr i hi)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_indicator_product {ι : Type*} [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (s : Finset ι)
    (hc : (s : Set ι).Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (r : ∀ i, ZMod (m i)) :
    ∃ c : ℤ, ∀ n : ℤ,
      (∏ i ∈ s, (if (n : ZMod (m i)) = r i then (1 : ℝ) else 0)) =
        if (n : ZMod (∏ i ∈ s, m i)) = (c : ZMod (∏ i ∈ s, m i)) then 1 else 0 := by
  obtain ⟨c, hc⟩ := active_congruences_representative m s hc r
  refine ⟨c, ?_⟩
  intro n
  rw [prod_boole]
  simp only [hc n]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conditioned_crt_damped_interval {ι : Type*} [DecidableEq ι]
    (q : ℕ) [NeZero q] (m : ι → ℕ) [∀ i, NeZero (m i)]
    (hc : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (hqm : ∀ i, Nat.Coprime q (m i)) (r : ZMod q)
    (X : ∀ i, ZMod (m i) → ℝ) (s : Finset ι)
    (hX : ∀ i ∈ s, ∀ t, 0 ≤ X i t ∧ X i t ≤ 1)
    (hsmall : ∀ i ∈ s, exclusionLocalMean m X i ≤ 1 / 2)
    {N : ℕ} (hN : 0 < N) (z : ℤ) (k : ℕ) (B D : ℝ) (hD : 0 ≤ D)
    (hk : 5 * (∑ i ∈ s, exclusionLocalMean m X i) + B + Real.log 4 ≤ (k : ℝ))
    (hsize : 4 * (q : ℝ) * (k + 1 : ℕ) *
      Real.exp (B + 2 * ∑ i ∈ s, exclusionLocalMean m X i) *
        (1 + ∑ i ∈ s, exclusionLocalMass m X i)^k ≤ N) :
    |(D / (N : ℝ)) * (∑ n ∈ Ico z (z + N),
        (if (n : ZMod q) = r then 1 else 0) * ∏ i ∈ s, (1 - X i (n : ZMod (m i)))) -
      (D / (q : ℝ)) * (∏ i ∈ s, (1 - exclusionLocalMean m X i))| ≤
      Real.exp (-B) * ((D / (q : ℝ)) * ∏ i ∈ s, (1 - exclusionLocalMean m X i)) := by
  have he := conditioned_crt_integer_interval q m hc hqm r X s hX hsmall hN z k B hk hsize
  have hP : 0 < ∏ i ∈ s, (1 - exclusionLocalMean m X i) := by
    apply prod_pos
    intro i hi
    linarith [hsmall i hi]
  have hb := restore_deterministic_damping hP (show 0 ≤ D / (q : ℝ) by positivity) he
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hmean : (D / (q : ℝ)) *
      (∑ n ∈ Ico z (z + N), activeIntegerCongruenceWeight q N r n *
        ∏ i ∈ s, (1 - X i (n : ZMod (m i)))) =
      (D / (N : ℝ)) * (∑ n ∈ Ico z (z + N), (if (n : ZMod q) = r then 1 else 0) *
        ∏ i ∈ s, (1 - X i (n : ZMod (m i)))) := by
    simp only [activeIntegerCongruenceWeight, mul_assoc, ← mul_sum]
    field_simp
  rwa [hmean] at hb
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def activeVisitDamping {R : Type*} [DecidableEq R]
    (visits active : Finset ℕ) (h : ℕ → R) (η : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∏ i ∈ visits \ active, (1 - η i * (if h i = h a then 1 else 0))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_residue_weight_incompatible {R : Type*} [DecidableEq R]
    (visits active : Finset ℕ) (h : ℕ → R) (η : ℕ → ℝ)
    {a z : ℕ} (ha : a ∈ active) (hz : z ∈ active) (haz : h a ≠ h z) (r : R) :
    activeResidueWeight visits active h η r = 0 := by
  have hn : ¬ ∀ i ∈ active, r = h i := by
    intro hh
    exact haz ((hh a ha).symm.trans (hh z hz))
  simp [activeResidueWeight, prod_boole, hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_residue_weight_factor {R : Type*} [DecidableEq R]
    (visits active : Finset ℕ) (h : ℕ → R) (η : ℕ → ℝ)
    (a : ℕ) (ha : a ∈ active) (hc : ∀ i ∈ active, h i = h a) (r : R) :
    activeResidueWeight visits active h η r =
      (if r = h a then 1 else 0) * activeVisitDamping visits active h η a := by
  classical
  by_cases hr : r = h a
  · subst r
    have he : ∀ i ∈ active, h a = h i := fun i hi => (hc i hi).symm
    have hp : (∏ i ∈ active, (if h a = h i then (1 : ℝ) else 0)) = 1 := by
      apply prod_eq_one
      intro i hi
      simp only [if_pos (he i hi)]
    unfold activeResidueWeight activeVisitDamping
    rw [hp]
    simp only [ite_true, one_mul]
    apply prod_congr rfl
    intro i hi
    simp only [eq_comm]
  · have he : ¬ ∀ i ∈ active, r = h i := fun hh => hr (hh a ha)
    simp [activeResidueWeight, prod_boole, he, hr]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_visit_damping_nonneg {R : Type*} [DecidableEq R]
    (visits active : Finset ℕ) (h : ℕ → R) (η : ℕ → ℝ) (a : ℕ)
    (hη : ∀ i ∈ visits, 0 ≤ η i ∧ η i ≤ 1) :
    0 ≤ activeVisitDamping visits active h η a := by
  apply prod_nonneg
  intro i hi
  have hηi := hη i (mem_sdiff.mp hi).1
  by_cases hh : h i = h a
  · simp only [hh, if_true, mul_one]
    linarith
  · simp [hh]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_path_residue_factorization {ι : Type*} [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (S : Finset ι) (visits : Finset ℕ)
    (active : ι → Finset ℕ) (h : ∀ i, ℕ → ZMod (m i)) (η : ℕ → ℝ) (a : ι → ℕ)
    (hm : (S : Set ι).Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (ha : ∀ i ∈ S, a i ∈ active i)
    (hc : ∀ i ∈ S, ∀ j ∈ active i, h i j = h i (a i)) :
    ∃ c : ℤ, ∀ n : ℤ,
      (∏ i ∈ S, activeResidueWeight visits (active i) (h i) η (n : ZMod (m i))) =
        (if (n : ZMod (∏ i ∈ S, m i)) = (c : ZMod (∏ i ∈ S, m i)) then 1 else 0) *
          ∏ i ∈ S, activeVisitDamping visits (active i) (h i) η (a i) := by
  obtain ⟨c, hroot⟩ := active_indicator_product m S hm (fun i => h i (a i))
  refine ⟨c, ?_⟩
  intro n
  calc
    _ = ∏ i ∈ S, (if (n : ZMod (m i)) = h i (a i) then 1 else 0) *
        activeVisitDamping visits (active i) (h i) η (a i) := by
      apply prod_congr rfl
      intro i hi
      exact active_residue_weight_factor visits (active i) (h i) η (a i) (ha i hi) (hc i hi) _
    _ = _ := by rw [prod_mul_distrib, hroot n]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_path_residue_incompatible {ι : Type*} [DecidableEq ι]
    (m : ι → ℕ) (S : Finset ι) (visits : Finset ℕ)
    (active : ι → Finset ℕ) (h : ∀ i, ℕ → ZMod (m i)) (η : ℕ → ℝ)
    {i : ι} (hi : i ∈ S) {a z : ℕ} (ha : a ∈ active i) (hz : z ∈ active i)
    (haz : h i a ≠ h i z) (n : ℤ) :
    (∏ j ∈ S, activeResidueWeight visits (active j) (h j) η (n : ZMod (m j))) = 0 := by
  apply prod_eq_zero hi
  exact active_residue_weight_incompatible visits (active i) (h i) η ha hz haz _
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def subgroupReservoir {G ι : Type*} [Group G]
    (S : Finset ι) (g : ι → G) (H : Subgroup G) : Finset ι := by
  classical
  exact S.filter fun i => g i ∈ H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subgroupReservoir_top {G ι : Type*} [Group G]
    (S : Finset ι) (g : ι → G) : subgroupReservoir S g ⊤ = S := by
  classical
  simp [subgroupReservoir]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subgroup_card_twice_le {G : Type*} [Group G] [Finite G]
    {K H : Subgroup G} (hKH : K < H) : 2 * Nat.card K ≤ Nat.card H := by
  have hKpos : 0 < Nat.card K := Nat.card_pos
  have hlt : Nat.card K < Nat.card H := by
    by_contra h
    exact hKH.ne (Subgroup.eq_of_le_of_card_ge hKH.le (by omega))
  obtain ⟨d, hd⟩ := Subgroup.card_dvd_of_le hKH.le
  have hd2 : 2 ≤ d := by nlinarith
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subgroup_log_card_step {G : Type*} [Group G] [Finite G]
    {K H : Subgroup G} (hKH : K < H) :
    Nat.log 2 (Nat.card K) + 1 ≤ Nat.log 2 (Nat.card H) := by
  have h := Nat.log_mono_right (b := 2) (subgroup_card_twice_le hKH)
  rw [Nat.mul_comm 2 (Nat.card K), Nat.log_mul_base (by decide) Nat.card_pos.ne'] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_pruned_subgroup {G ι : Type*} [Group G] [Finite G]
    (S : Finset ι) (g : ι → G) {M : ℝ} (hM : 0 ≤ M) :
    ∃ H : Subgroup G,
      (S.card : ℝ) - ((subgroupReservoir S g H).card : ℝ) ≤
        M * Nat.log 2 (Nat.card G) ∧
      ∀ K : Subgroup G, K < H →
        M ≤ ((subgroupReservoir S g H).card : ℝ) -
          ((subgroupReservoir S g K).card : ℝ) := by
  classical
  let := Fintype.ofFinite (Subgroup G)
  let potential : Subgroup G → ℝ := fun H =>
    ((subgroupReservoir S g H).card : ℝ) - M * Nat.log 2 (Nat.card H)
  obtain ⟨H, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Subgroup G)) potential Finset.univ_nonempty
  have hmax' : ∀ K : Subgroup G, potential K ≤ potential H :=
    fun K => hmax K (Finset.mem_univ K)
  refine ⟨H, ?_, ?_⟩
  · have htop := hmax' ⊤
    simp only [potential, subgroupReservoir_top, Subgroup.card_top] at htop
    have hpenalty : 0 ≤ M * (Nat.log 2 (Nat.card H) : ℝ) :=
      mul_nonneg hM (Nat.cast_nonneg _)
    linarith
  · intro K hKH
    have hK := hmax' K
    have hlog : (Nat.log 2 (Nat.card K) : ℝ) + 1 ≤ Nat.log 2 (Nat.card H) := by
      exact_mod_cast subgroup_log_card_step hKH
    have hmul := mul_le_mul_of_nonneg_left hlog hM
    dsimp [potential] at hK
    nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_subtype_lt_of_ne_top {G : Type*} [Group G] (H : Subgroup G)
    (K : Subgroup H) (hK : K ≠ ⊤) : K.map H.subtype < H := by
  have h : K.map H.subtype < (⊤ : Subgroup H).map H.subtype :=
    Subgroup.map_subtype_lt_map_subtype.mpr (lt_top_iff_ne_top.mpr hK)
  simpa only [← MonoidHom.range_eq_map, Subgroup.range_subtype] using h
section
variable
  {G ι : Type*}
  [sharedInstance1 : Group G]
  [sharedInstance2 : Finite G]
  (S : Finset ι)
  (g : ι → G)
  {M : ℝ}
  (hM : 0 ≤ M)
include G ι sharedInstance1 sharedInstance2 S g M hM
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_pruned_subgroup_internal  :
    ∃ H : Subgroup G,
      (S.card : ℝ) - ((subgroupReservoir S g H).card : ℝ) ≤
        M * Nat.log 2 (Nat.card G) ∧
      ∀ K : Subgroup H, K ≠ ⊤ →
        M ≤ ((subgroupReservoir S g H).card : ℝ) -
          ((subgroupReservoir S g (K.map H.subtype)).card : ℝ) := by
  obtain ⟨H, hloss, hstable⟩ := exists_pruned_subgroup S g hM
  refine ⟨H, hloss, ?_⟩
  intro K hK
  exact hstable _ (map_subtype_lt_of_ne_top H K hK)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_pruned_subgroup_half
    (hbudget : M * Nat.log 2 (Nat.card G) ≤ (S.card : ℝ) / 2) :
    ∃ H : Subgroup G,
      (S.card : ℝ) / 2 ≤ ((subgroupReservoir S g H).card : ℝ) ∧
      ∀ K : Subgroup H, K ≠ ⊤ →
        M ≤ ((subgroupReservoir S g H).card : ℝ) -
          ((subgroupReservoir S g (K.map H.subtype)).card : ℝ) := by
  obtain ⟨H, hloss, hstable⟩ := exists_pruned_subgroup_internal S g hM
  exact ⟨H, by linarith, hstable⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_character_pruned_subgroup
    (hbudget : M * Nat.log 2 (Nat.card G) ≤ (S.card : ℝ) / 2) :
    ∃ H : Subgroup G,
      (S.card : ℝ) / 2 ≤ ((subgroupReservoir S g H).card : ℝ) ∧
      ∀ χ : H →* ℂ, χ ≠ 1 →
        M ≤ ((subgroupReservoir S g H).card : ℝ) -
          ((subgroupReservoir S g (χ.ker.map H.subtype)).card : ℝ) := by
  obtain ⟨H, hhalf, hstable⟩ := exists_pruned_subgroup_half S g hM hbudget
  refine ⟨H, hhalf, ?_⟩
  intro χ hχ
  exact hstable χ.ker (fun h => hχ (MonoidHom.ker_eq_top_iff.mp h))
end
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_pow_sub_one_le {z : ℂ} (hz : ‖z‖ = 1) (j : ℕ) :
    ‖z ^ j - 1‖ ≤ (j : ℝ) * ‖z - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he : z ^ (j + 1) - 1 = z * (z ^ j - 1) + (z - 1) := by ring
    rw [he]
    calc
      ‖z * (z ^ j - 1) + (z - 1)‖ ≤ ‖z * (z ^ j - 1)‖ + ‖z - 1‖ := norm_add_le _ _
      _ = ‖z ^ j - 1‖ + ‖z - 1‖ := by rw [norm_mul, hz, one_mul]
      _ ≤ (j : ℝ) * ‖z - 1‖ + ‖z - 1‖ := by linarith
      _ = (↑(j + 1) : ℝ) * ‖z - 1‖ := by push_cast; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_unity_norm_sub_one_lower {z : ℂ} {m : ℕ} (hm : 0 < m)
    (hpow : z ^ m = 1) (hz1 : z ≠ 1) :
    2 / (m : ℝ) ≤ ‖z - 1‖ := by
  have hnorm : ‖z‖ = 1 :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hpow⟩).norm_eq_one
  have hgeom : (∑ j ∈ Finset.range m, z ^ j) = 0 := by
    rw [geom_sum_eq hz1, hpow, sub_self, zero_div]
  have hsum : (m : ℝ) ≤ (∑ j ∈ Finset.range m, (j : ℝ)) * ‖z - 1‖ := by
    calc
      (m : ℝ) = ‖∑ j ∈ Finset.range m, (z ^ j - 1)‖ := by
        rw [Finset.sum_sub_distrib, hgeom]
        simp
      _ ≤ ∑ j ∈ Finset.range m, ‖z ^ j - 1‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range m, (j : ℝ) * ‖z - 1‖ := by
        exact Finset.sum_le_sum (fun j _ => norm_pow_sub_one_le hnorm j)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsumtwice : (∑ j ∈ Finset.range m, (j : ℝ)) * 2 = (m : ℝ) * (m - 1 : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two m)
    have hm1 : 1 ≤ m := hm
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_sub hm1,
      Nat.cast_one] using h
  have htwice : (m : ℝ) * 2 ≤ (m : ℝ) * ((m - 1 : ℝ) * ‖z - 1‖) := by
    calc
      (m : ℝ) * 2 ≤ ((∑ j ∈ Finset.range m, (j : ℝ)) * ‖z - 1‖) * 2 :=
        mul_le_mul_of_nonneg_right hsum (by norm_num)
      _ = ((∑ j ∈ Finset.range m, (j : ℝ)) * 2) * ‖z - 1‖ := by ring
      _ = _ := by rw [hsumtwice]; ring
  have htwo : 2 ≤ (m - 1 : ℝ) * ‖z - 1‖ := (mul_le_mul_iff_right₀ hm').mp htwice
  apply (div_le_iff₀ hm').mpr
  nlinarith [norm_nonneg (z - 1)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_unity_re_gap {z : ℂ} {m : ℕ} (hm : 0 < m)
    (hpow : z ^ m = 1) (hz1 : z ≠ 1) :
    2 / (m : ℝ) ^ 2 ≤ 1 - z.re := by
  have hnorm : ‖z‖ = 1 :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hpow⟩).norm_eq_one
  have hlower := root_unity_norm_sub_one_lower hm hpow hz1
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ 2 / (m : ℝ)) hlower 2
  have he : (2 / (m : ℝ)) ^ 2 = 2 * (2 / (m : ℝ) ^ 2) := by ring
  rw [he, Complex.norm_sub_one_sq_eq_of_norm_eq_one hnorm] at hsquare
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_unity_re_gap_of_order_le {z : ℂ} {m R : ℕ} (hm : 0 < m)
    (hmR : m ≤ R) (hpow : z ^ m = 1) (hz1 : z ≠ 1) :
    2 / (R : ℝ) ^ 2 ≤ 1 - z.re := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hR' : (0 : ℝ) < R := by exact_mod_cast hm.trans_le hmR
  have hmR' : (m : ℝ) ≤ R := by exact_mod_cast hmR
  apply le_trans _ (root_unity_re_gap hm hpow hz1)
  apply (div_le_div_iff₀ (sq_pos_of_pos hR') (sq_pos_of_pos hm')).mpr
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_unity_re_gap_nonneg {z : ℂ} {m : ℕ} (hm : 0 < m)
    (hpow : z ^ m = 1) : 0 ≤ 1 - z.re := by
  have hnorm : ‖z‖ = 1 :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hpow⟩).norm_eq_one
  have h := Complex.re_le_norm z
  linarith
section
variable
  {ι : Type*}
  (S : Finset ι)
  (z : ι → ℂ)
  {m R : ℕ}
  (hm : 0 < m)
  (hmR : m ≤ R)
  (hpow : ∀ p ∈ S, (z p) ^ m = 1)
include ι S z m R hm hmR hpow
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_unity_phase_sum_le  :
    (2 / (R : ℝ) ^ 2) * ((S.filter fun p => z p ≠ 1).card : ℝ) ≤
      ∑ p ∈ S, (1 - (z p).re) := by
  classical
  calc
    _ = ∑ _p ∈ S.filter (fun p => z p ≠ 1), (2 / (R : ℝ) ^ 2) := by simp; ring
    _ ≤ ∑ p ∈ S.filter (fun p => z p ≠ 1), (1 - (z p).re) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp, hz1⟩ := Finset.mem_filter.mp hp
      exact root_unity_re_gap_of_order_le hm hmR (hpow p hp) hz1
    _ ≤ ∑ p ∈ S, (1 - (z p).re) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
      intro p hp _
      exact root_unity_re_gap_nonneg hm (hpow p hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_unity_phase_sum_lower  {M : ℝ}
    (hcount : M ≤ ((S.filter fun p => z p ≠ 1).card : ℝ)) :
    2 * M / (R : ℝ) ^ 2 ≤ ∑ p ∈ S, (1 - (z p).re) := by
  calc
    _ = (2 / (R : ℝ) ^ 2) * M := by ring
    _ ≤ (2 / (R : ℝ) ^ 2) * ((S.filter fun p => z p ≠ 1).card : ℝ) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ ≤ _ := root_unity_phase_sum_le S z hm hmR hpow
end
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fejerPolynomial (R : ℕ) (z : ℂ) : ℝ :=
  ‖∑ j ∈ Finset.range R, z ^ j‖ ^ 2 / R
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fejerPolynomial_nonneg (R : ℕ) (z : ℂ) :
    0 ≤ fejerPolynomial R z := by
  exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fejerPolynomial_lower_of_re {R : ℕ} (hR : 0 < R) (z : ℂ)
    (hre : ∀ j ∈ Finset.range R, (1 / 2 : ℝ) ≤ (z ^ j).re) :
    (R : ℝ) / 4 ≤ fejerPolynomial R z := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hsum : (R : ℝ) / 2 ≤ (∑ j ∈ Finset.range R, z ^ j).re := by
    calc
      (R : ℝ) / 2 = ∑ _j ∈ Finset.range R, (1 / 2 : ℝ) := by simp; ring
      _ ≤ ∑ j ∈ Finset.range R, (z ^ j).re := Finset.sum_le_sum hre
      _ = _ := by simp
  have hnorm : (R : ℝ) / 2 ≤ ‖∑ j ∈ Finset.range R, z ^ j‖ :=
    hsum.trans (Complex.re_le_norm _)
  unfold fejerPolynomial
  apply (le_div_iff₀ hR').mpr
  nlinarith [norm_nonneg (∑ j ∈ Finset.range R, z ^ j)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_filter_le_of_sum_le {ι : Type*} (S : Finset ι) (F : ι → ℝ)
    (hF : ∀ p ∈ S, 0 ≤ F p) {c B : ℝ} (hc : 0 < c)
    (hsum : ∑ p ∈ S, F p ≤ B) :
    ((S.filter fun p => c ≤ F p).card : ℝ) ≤ B / c := by
  classical
  apply (le_div_iff₀ hc).mpr
  calc
    ((S.filter fun p => c ≤ F p).card : ℝ) * c =
        ∑ _p ∈ S.filter (fun p => c ≤ F p), c := by simp
    _ ≤ ∑ p ∈ S.filter (fun p => c ≤ F p), F p := by
      apply Finset.sum_le_sum
      intro p hp
      exact (Finset.mem_filter.mp hp).2
    _ ≤ ∑ p ∈ S, F p := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
        (fun p hp _ => hF p hp)
    _ ≤ B := hsum
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fejer_large_values_card_le {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    {R : ℕ} (hR : 0 < R) {Q : ℝ}
    (hsum : ∑ p ∈ S, fejerPolynomial R (z p) ≤ 2 * Q) :
    ((S.filter fun p => (R : ℝ) / 4 ≤ fejerPolynomial R (z p)).card : ℝ)
      ≤ 8 * Q / R := by
  classical
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h := card_filter_le_of_sum_le S (fun p => fejerPolynomial R (z p))
    (fun p _ => fejerPolynomial_nonneg R (z p)) (by positivity : 0 < (R : ℝ) / 4) hsum
  convert h using 1
  field_simp
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem geometric_sum_succ (R : ℕ) (z : ℂ) :
    (∑ j ∈ Finset.range (R + 1), z ^ j) =
      1 + z * ∑ j ∈ Finset.range R, z ^ j := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Finset.mul_sum, pow_succ']
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem geometric_norm_sq_succ (R : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖∑ j ∈ Finset.range (R + 1), z ^ j‖ ^ 2 =
      ‖∑ j ∈ Finset.range R, z ^ j‖ ^ 2 + 1 +
        2 * ∑ j ∈ Finset.range R, (z ^ (j + 1)).re := by
  rw [geometric_sum_succ, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add]
  simp only [map_one, one_mul, Complex.conj_re, Complex.normSq_eq_norm_sq,
    norm_mul, hz, one_mul]
  have hsum : (z * ∑ j ∈ Finset.range R, z ^ j).re =
      ∑ j ∈ Finset.range R, (z ^ (j + 1)).re := by
    simp only [Finset.mul_sum, ← pow_succ', Complex.re_sum]
  rw [hsum]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_geometric_norm_sq_le {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (hz : ∀ p ∈ S, ‖z p‖ = 1) (A : ℝ) (R : ℕ)
    (hmoment : ∀ j : ℕ, 1 ≤ j → j < R →
      ∑ p ∈ S, ((z p) ^ j).re ≤ A) :
    ∑ p ∈ S, ‖∑ j ∈ Finset.range R, (z p) ^ j‖ ^ 2 ≤
      (R : ℝ) * S.card + (R : ℝ) * (R - 1 : ℝ) * A := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hprev : ∀ j : ℕ, 1 ≤ j → j < R →
        ∑ p ∈ S, ((z p) ^ j).re ≤ A := by
      intro j hj hjR
      exact hmoment j hj (by omega)
    have hrec : (∑ p ∈ S, ‖∑ j ∈ Finset.range (R + 1), (z p) ^ j‖ ^ 2) =
        (∑ p ∈ S, ‖∑ j ∈ Finset.range R, (z p) ^ j‖ ^ 2) + S.card +
          2 * ∑ j ∈ Finset.range R, ∑ p ∈ S, ((z p) ^ (j + 1)).re := by
      calc
        _ = ∑ p ∈ S, (‖∑ j ∈ Finset.range R, (z p) ^ j‖ ^ 2 + 1 +
              2 * ∑ j ∈ Finset.range R, ((z p) ^ (j + 1)).re) := by
          apply Finset.sum_congr rfl
          intro p hp
          exact geometric_norm_sq_succ R (z p) (hz p hp)
        _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, ← Finset.mul_sum]
          rw [Finset.sum_comm]
    have hm : (∑ j ∈ Finset.range R, ∑ p ∈ S, ((z p) ^ (j + 1)).re) ≤ R * A := by
      calc
        _ ≤ ∑ _j ∈ Finset.range R, A := by
          apply Finset.sum_le_sum
          intro j hj
          exact hmoment (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega)
        _ = _ := by simp
    rw [hrec]
    have hp := ih hprev
    push_cast
    nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_fejerPolynomial_le {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (hz : ∀ p ∈ S, ‖z p‖ = 1) (A : ℝ) {R : ℕ} (hR : 0 < R)
    (hmoment : ∀ j : ℕ, 1 ≤ j → j < R →
      ∑ p ∈ S, ((z p) ^ j).re ≤ A) :
    ∑ p ∈ S, fejerPolynomial R (z p) ≤ S.card + (R - 1 : ℝ) * A := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  simp only [fejerPolynomial, ← Finset.sum_div]
  apply (div_le_iff₀ hR').mpr
  have h := sum_geometric_norm_sq_le S z hz A R hmoment
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_fejerPolynomial_le_of_norm {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (hz : ∀ p ∈ S, ‖z p‖ = 1) (A : ℝ) {R : ℕ} (hR : 0 < R)
    (hmoment : ∀ j : ℕ, 1 ≤ j → j < R →
      ‖∑ p ∈ S, (z p) ^ j‖ ≤ A) :
    ∑ p ∈ S, fejerPolynomial R (z p) ≤ S.card + (R - 1 : ℝ) * A := by
  apply sum_fejerPolynomial_le S z hz A hR
  intro j hj hjR
  calc
    (∑ p ∈ S, ((z p) ^ j).re) = (∑ p ∈ S, (z p) ^ j).re := by simp
    _ ≤ ‖∑ p ∈ S, (z p) ^ j‖ := Complex.re_le_norm _
    _ ≤ A := hmoment j hj hjR
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fejerPolynomial_lower_of_abs_angle {R : ℕ} (hR : 0 < R) {θ : ℝ}
    (hθ : |θ| ≤ 1 / (R : ℝ)) :
    (R : ℝ) / 4 ≤ fejerPolynomial R (Complex.exp (θ * Complex.I)) := by
  apply fejerPolynomial_lower_of_re hR
  intro j hj
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hjR : (j : ℝ) ≤ R := by exact_mod_cast (Finset.mem_range.mp hj).le
  have habs : |(j : ℝ) * θ| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
    calc
      (j : ℝ) * |θ| ≤ (R : ℝ) * (1 / (R : ℝ)) :=
        mul_le_mul hjR hθ (abs_nonneg _) (by positivity)
      _ = 1 := by field_simp
  have hsq : ((j : ℝ) * θ) ^ 2 ≤ 1 := by
    have := (sq_le_sq₀ (abs_nonneg ((j : ℝ) * θ)) (by norm_num : (0 : ℝ) ≤ 1)).mpr habs
    simpa only [sq_abs, one_pow] using this
  have hcos := Real.one_sub_sq_div_two_le_cos (x := (j : ℝ) * θ)
  rw [← Complex.exp_nat_mul]
  have he : (j : ℂ) * ((θ : ℂ) * Complex.I) = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he]
  simp only [Complex.exp_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, sub_self, Real.exp_zero,
    Complex.mul_im, mul_one, add_zero, one_mul]
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fejerPolynomial_lower_of_abs_arg {R : ℕ} (hR : 0 < R) {z : ℂ}
    (hz : ‖z‖ = 1) (harg : |z.arg| ≤ 1 / (R : ℝ)) :
    (R : ℝ) / 4 ≤ fejerPolynomial R z := by
  have he : Complex.exp (z.arg * Complex.I) = z := by
    simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z
  rw [← he]
  exact fejerPolynomial_lower_of_abs_angle hR harg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_arg_card_le_of_moments {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (hz : ∀ p ∈ S, ‖z p‖ = 1) (A : ℝ) {R : ℕ} (hR : 0 < R)
    (hsmall : (R - 1 : ℝ) * A ≤ S.card)
    (hmoment : ∀ j : ℕ, 1 ≤ j → j < R → ‖∑ p ∈ S, (z p) ^ j‖ ≤ A) :
    ((S.filter fun p => |(z p).arg| ≤ 1 / (R : ℝ)).card : ℝ) ≤ 8 * S.card / R := by
  classical
  have hsum := sum_fejerPolynomial_le_of_norm S z hz A hR hmoment
  have hmass : (∑ p ∈ S, fejerPolynomial R (z p)) ≤ 2 * S.card := by linarith
  apply le_trans _ (fejer_large_values_card_le S z hR hmass)
  exact_mod_cast Finset.card_le_card (show
    (S.filter fun p => |(z p).arg| ≤ 1 / (R : ℝ)) ⊆
      S.filter (fun p => (R : ℝ) / 4 ≤ fejerPolynomial R (z p)) from by
    intro p hp
    obtain ⟨hp, harg⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp, fejerPolynomial_lower_of_abs_arg hR (hz p hp) harg⟩)
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_energy_lower_of_abs_arg {R : ℕ} (hR : 0 < R) {z : ℂ}
    (hz : ‖z‖ = 1) (harg : 1 / (R : ℝ) ≤ |z.arg|) :
    2 / (Real.pi ^ 2 * (R : ℝ) ^ 2) ≤ 1 - z.re := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hcos : Real.cos z.arg = z.re := by
    simpa only [hz, one_mul] using Complex.norm_mul_cos_arg z
  have hc := Real.cos_le_one_sub_mul_cos_sq (Complex.abs_arg_le_pi z)
  rw [hcos] at hc
  have hs : (1 / (R : ℝ)) ^ 2 ≤ z.arg ^ 2 := by
    have h := (sq_le_sq₀ (by positivity : 0 ≤ 1 / (R : ℝ)) (abs_nonneg z.arg)).mpr harg
    simpa only [sq_abs] using h
  calc
    2 / (Real.pi ^ 2 * (R : ℝ) ^ 2) =
        (2 / Real.pi ^ 2) * (1 / (R : ℝ)) ^ 2 := by field_simp
    _ ≤ (2 / Real.pi ^ 2) * z.arg ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ 1 - z.re := by linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem energy_lower_of_short_arc_card {ι : Type*} (S T : Finset ι)
    (hTS : T ⊆ S) (z : ι → ℂ) (hz : ∀ i ∈ T, ‖z i‖ = 1)
    {R : ℕ} (hR : 0 < R) {N : ℝ} (hT : N / 2 ≤ T.card)
    (harc : ((S.filter fun i => |(z i).arg| ≤ 1 / (R : ℝ)).card : ℝ) ≤ N / 8) :
    3 * N / (4 * Real.pi ^ 2 * (R : ℝ) ^ 2) ≤
      ∑ i ∈ T, (1 - (z i).re) := by
  classical
  let arc : ι → Prop := fun i => |(z i).arg| ≤ 1 / (R : ℝ)
  let U := T.filter fun i => ¬ arc i
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hsmall : ((T.filter arc).card : ℝ) ≤ N / 8 := by
    apply le_trans _ harc
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hTS)
  have hsplit : ((T.filter arc).card : ℝ) + (U.card : ℝ) = T.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := T) arc
  have hU : 3 * N / 8 ≤ (U.card : ℝ) := by linarith
  have hterm : ∀ i ∈ U, 2 / (Real.pi ^ 2 * (R : ℝ) ^ 2) ≤ 1 - (z i).re := by
    intro i hi
    obtain ⟨hiT, hiarc⟩ := Finset.mem_filter.mp hi
    exact unit_energy_lower_of_abs_arg hR (hz i hiT) (le_of_lt (not_le.mp hiarc))
  calc
    3 * N / (4 * Real.pi ^ 2 * (R : ℝ) ^ 2) =
        (3 * N / 8) * (2 / (Real.pi ^ 2 * (R : ℝ) ^ 2)) := by ring
    _ ≤ (U.card : ℝ) * (2 / (Real.pi ^ 2 * (R : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right hU (by positivity)
    _ = ∑ _i ∈ U, 2 / (Real.pi ^ 2 * (R : ℝ) ^ 2) := by simp
    _ ≤ ∑ i ∈ U, (1 - (z i).re) := Finset.sum_le_sum hterm
    _ ≤ ∑ i ∈ T, (1 - (z i).re) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ T)
      intro i hi _
      have h := Complex.re_le_norm (z i)
      rw [hz i hi] at h
      linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem energy_lower_of_moments {ι : Type*} (S T : Finset ι) (hTS : T ⊆ S)
    (z : ι → ℂ) (hz : ∀ i ∈ S, ‖z i‖ = 1) (A : ℝ)
    {R : ℕ} (hR : 0 < R) {N : ℝ} (hT : N / 2 ≤ T.card)
    (hRlarge : 64 * (S.card : ℝ) ≤ N * R)
    (hsmall : (R - 1 : ℝ) * A ≤ S.card)
    (hmoment : ∀ j : ℕ, 1 ≤ j → j < R → ‖∑ i ∈ S, (z i) ^ j‖ ≤ A) :
    3 * N / (4 * Real.pi ^ 2 * (R : ℝ) ^ 2) ≤
      ∑ i ∈ T, (1 - (z i).re) := by
  apply energy_lower_of_short_arc_card S T hTS z (fun i hi => hz i (hTS hi)) hR hT
  have hcard := short_arg_card_le_of_moments S z hz A hR hsmall hmoment
  apply hcard.trans
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  apply (div_le_iff₀ hR').mpr
  nlinarith
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_character_norm {G : Type*} [Group G] [Finite G]
    (ξ : G →* ℂ) (g : G) : ‖ξ g‖ = 1 :=
  (ξ.isOfFinOrder (isOfFinOrder_of_finite g)).norm_eq_one
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_energy_lower_of_pruned_ambient
    {G ι : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) (S T : Finset ι) (hTS : T ⊆ S)
    (g : ι → G) (h : ι → H)
    (hlabel : ∀ i ∈ T, (h i : G) = g i)
    {N M A : ℝ} {R : ℕ} (hR : 0 < R)
    (hT : N / 2 ≤ (T.card : ℝ))
    (hRlarge : 64 * (S.card : ℝ) ≤ N * R)
    (hsmall : (R - 1 : ℝ) * A ≤ S.card)
    (hpruned : ∀ χ : H →* ℂ, χ ≠ 1 →
      M ≤ ((T.filter fun i => χ (h i) ≠ 1).card : ℝ))
    (hamb : ∀ ξ : G →* ℂ, ξ ≠ 1 → ‖∑ i ∈ S, ξ (g i)‖ ≤ A)
    (χ : H →* ℂ) (hχ : χ ≠ 1) :
    min (2 * M / (R : ℝ) ^ 2)
        (3 * N / (4 * Real.pi ^ 2 * (R : ℝ) ^ 2)) ≤
      ∑ i ∈ T, (1 - (χ (h i)).re) := by
  classical
  obtain ⟨ξ, hext⟩ := extend_complex_character H χ
  have hagree : ∀ i ∈ T, ξ (g i) = χ (h i) := by
    intro i hi
    rw [← hlabel i hi]
    exact hext (h i)
  by_cases hlow : ∃ m : ℕ, 0 < m ∧ m < R ∧ ξ ^ m = 1
  · obtain ⟨m, hm, hmR, hpow⟩ := hlow
    have hp : ∀ i ∈ T, (χ (h i)) ^ m = 1 := by
      intro i hi
      rw [← hagree i hi]
      have hv := DFunLike.congr_fun hpow (g i)
      simpa only [MonoidHom.pow_apply, MonoidHom.one_apply] using hv
    exact (min_le_left _ _).trans
      (root_unity_phase_sum_lower T (fun i => χ (h i)) hm hmR.le hp (hpruned χ hχ))
  · have hmom : ∀ j : ℕ, 1 ≤ j → j < R →
        ‖∑ i ∈ S, (ξ (g i)) ^ j‖ ≤ A := by
      intro j hj hjR
      have hne : ξ ^ j ≠ 1 := by
        intro heq
        exact hlow ⟨j, by omega, hjR, heq⟩
      simpa only [MonoidHom.pow_apply] using hamb (ξ ^ j) hne
    have henergy := energy_lower_of_moments S T hTS (fun i => ξ (g i))
      (fun i _ => finite_character_norm ξ (g i)) A hR hT hRlarge hsmall hmom
    have hequal : (∑ i ∈ T, (1 - (ξ (g i)).re)) =
        ∑ i ∈ T, (1 - (χ (h i)).re) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hagree i hi]
    rw [hequal] at henergy
    exact (min_le_right _ _).trans henergy
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def subgroupLabel {G ι : Type*} [Group G]
    (H : Subgroup G) (g : ι → G) (i : ι) : H := by
  classical
  exact if hi : g i ∈ H then ⟨g i, hi⟩ else 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subgroupLabel_coe_of_mem {G ι : Type*} [Group G]
    (H : Subgroup G) (g : ι → G) {i : ι} (hi : g i ∈ H) :
    (subgroupLabel H g i : G) = g i := by
  classical
  simp only [subgroupLabel, hi, dite_true]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subgroupReservoir_subset {G ι : Type*} [Group G]
    (P : Finset ι) (g : ι → G) (H : Subgroup G) : subgroupReservoir P g H ⊆ P := by
  classical
  exact Finset.filter_subset _ P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subgroupReservoir_kernel_eq {G ι : Type*} [Group G]
    (P : Finset ι) (g : ι → G) (H : Subgroup G) (χ : H →* ℂ) :
    subgroupReservoir P g (χ.ker.map H.subtype) =
      (subgroupReservoir P g H).filter (fun i => χ (subgroupLabel H g i) = 1) := by
  classical
  ext i
  simp only [subgroupReservoir, Finset.mem_filter]
  constructor
  · rintro ⟨hiP, hiK⟩
    have hiH : g i ∈ H := (Subgroup.map_subtype_le χ.ker) hiK
    obtain ⟨x, hx, hxg⟩ := Subgroup.mem_map.mp hiK
    have hlabel : subgroupLabel H g i = x := by
      apply Subtype.ext
      rw [subgroupLabel_coe_of_mem H g hiH]
      exact hxg.symm
    refine ⟨⟨hiP, hiH⟩, ?_⟩
    rw [hlabel]
    exact hx
  · rintro ⟨⟨hiP, hiH⟩, hχ⟩
    refine ⟨hiP, Subgroup.mem_map.mpr ?_⟩
    exact ⟨subgroupLabel H g i, hχ, subgroupLabel_coe_of_mem H g hiH⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_pruned_energy_reservoir
    {G ι : Type*} [CommGroup G] [Finite G]
    (S P : Finset ι) (hPS : P ⊆ S) (g : ι → G)
    {M A : ℝ} (hM : 0 ≤ M)
    (hbudget : M * Nat.log 2 (Nat.card G) ≤ (P.card : ℝ) / 2)
    {R : ℕ} (hR : 0 < R)
    (hRlarge : 64 * (S.card : ℝ) ≤ (P.card : ℝ) * R)
    (hsmall : (R - 1 : ℝ) * A ≤ S.card)
    (hamb : ∀ ξ : G →* ℂ, ξ ≠ 1 → ‖∑ i ∈ S, ξ (g i)‖ ≤ A) :
    ∃ (H : Subgroup G) (T : Finset ι) (h : ι → H),
      T = subgroupReservoir P g H ∧ T ⊆ P ∧
      (P.card : ℝ) / 2 ≤ (T.card : ℝ) ∧
      (∀ i ∈ T, (h i : G) = g i) ∧
      ∀ χ : H →* ℂ, χ ≠ 1 →
        min (2 * M / (R : ℝ) ^ 2)
          (3 * (P.card : ℝ) / (4 * Real.pi ^ 2 * (R : ℝ) ^ 2)) ≤
          ∑ i ∈ T, (1 - (χ (h i)).re) := by
  classical
  obtain ⟨H, hhalf, hstable⟩ := exists_character_pruned_subgroup P g hM hbudget
  let T := subgroupReservoir P g H
  let h := subgroupLabel H g
  have hTP : T ⊆ P := subgroupReservoir_subset P g H
  have hagree : ∀ i ∈ T, (h i : G) = g i := by
    intro i hi
    exact subgroupLabel_coe_of_mem H g (Finset.mem_filter.mp hi).2
  have hpruned : ∀ χ : H →* ℂ, χ ≠ 1 →
      M ≤ ((T.filter fun i => χ (h i) ≠ 1).card : ℝ) := by
    intro χ hχ
    have hstab := hstable χ hχ
    have hpart : ((T.filter fun i => χ (h i) = 1).card : ℝ) +
        ((T.filter fun i => χ (h i) ≠ 1).card : ℝ) = T.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := T) (fun i => χ (h i) = 1)
    rw [subgroupReservoir_kernel_eq P g H χ] at hstab
    change M ≤ (T.card : ℝ) - ((T.filter fun i => χ (h i) = 1).card : ℝ) at hstab
    linarith
  refine ⟨H, T, h, rfl, hTP, hhalf, hagree, ?_⟩
  intro χ hχ
  exact character_energy_lower_of_pruned_ambient H S T (hTP.trans hPS) g h hagree
    hR hhalf hRlarge hsmall hpruned hamb χ hχ
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_ge_mass_div_bound {α : Type*} (A : Finset α) (w : α → ℝ)
    {m p : ℝ} (hp : 0 < p) (hmass : m ≤ ∑ a ∈ A, w a)
    (hpoint : ∀ a ∈ A, w a ≤ p) : m / p ≤ (A.card : ℝ) := by
  apply (div_le_iff₀ hp).2
  have hsum : (∑ a ∈ A, w a) ≤ (A.card : ℝ) * p := by
    calc
      (∑ a ∈ A, w a) ≤ ∑ _a ∈ A, p := Finset.sum_le_sum hpoint
      _ = (A.card : ℝ) * p := by simp
  exact hmass.trans hsum
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bernoulliSubsetWeight {α : Type*} (ρ : ℝ) (S s : Finset α) : ℝ :=
  ρ ^ s.card * (1 - ρ) ^ (S.card - s.card)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulliSubsetWeight_nonneg {α : Type*} {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (S s : Finset α) :
    0 ≤ bernoulliSubsetWeight ρ S s := by
  unfold bernoulliSubsetWeight
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulliSubsetWeight_le_pow {α : Type*} {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (S s : Finset α) {k : ℕ}
    (hk : k ≤ s.card) : bernoulliSubsetWeight ρ S s ≤ ρ ^ k := by
  unfold bernoulliSubsetWeight
  calc
    ρ ^ s.card * (1 - ρ) ^ (S.card - s.card) ≤ ρ ^ s.card * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (by linarith))
        (pow_nonneg hρ₀ _)
    _ = ρ ^ s.card := mul_one _
    _ ≤ ρ ^ k := pow_le_pow_of_le_one hρ₀ hρ₁ hk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_bernoulliSubsetWeight {α : Type*} (ρ : ℝ) (S : Finset α) :
    ∑ s ∈ S.powerset, bernoulliSubsetWeight ρ S s = 1 := by
  unfold bernoulliSubsetWeight
  rw [Finset.sum_pow_mul_eq_add_pow]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_ge_bernoulli_mass_div_pow {α : Type*} {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (S : Finset α) (A : Finset (Finset α))
    {m : ℝ} {k : ℕ} (hmass : m ≤ ∑ s ∈ A, bernoulliSubsetWeight ρ S s)
    (hsize : ∀ s ∈ A, k ≤ s.card) :
    m / ρ ^ k ≤ (A.card : ℝ) := by
  exact card_ge_mass_div_bound A (bernoulliSubsetWeight ρ S) (pow_pos hρ₀ k) hmass
    (fun s hs => bernoulliSubsetWeight_le_pow hρ₀.le hρ₁ S s (hsize s hs))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subset_weighted_product_expansion {α R : Type*} [CommSemiring R]
    (S : Finset α) (r t : R) (z : α → R) :
    (∑ s ∈ S.powerset,
      (r ^ s.card * t ^ (S.card - s.card)) * ∏ i ∈ s, z i) =
      ∏ i ∈ S, (t + r * z i) := by
  classical
  symm
  simp_rw [add_comm t]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hs)]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulli_complex_product_expansion {α : Type*}
    (S : Finset α) (ρ : ℝ) (z : α → ℂ) :
    (∑ s ∈ S.powerset,
      (bernoulliSubsetWeight ρ S s : ℂ) * ∏ i ∈ s, z i) =
      ∏ i ∈ S, (1 - (ρ : ℂ) + (ρ : ℂ) * z i) := by
  simpa [bernoulliSubsetWeight] using
    subset_weighted_product_expansion S (ρ : ℂ) (1 - (ρ : ℂ)) z
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulliFactor_norm_sq (ρ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * z‖ ^ 2 =
      1 - 2 * ρ * (1 - ρ) * (1 - z.re) := by
  have hzsq : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, zero_add, add_zero, sub_zero]
  linear_combination ρ ^ 2 * hzsq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulliFactor_norm_le_exp (ρ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * z‖ ≤
      Real.exp (-ρ * (1 - ρ) * (1 - z.re)) := by
  have hsq := bernoulliFactor_norm_sq ρ hz
  have hexp := Real.add_one_le_exp (-2 * ρ * (1 - ρ) * (1 - z.re))
  have hexpsq : Real.exp (-ρ * (1 - ρ) * (1 - z.re)) ^ 2 =
      Real.exp (-2 * ρ * (1 - ρ) * (1 - z.re)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hpos := Real.exp_pos (-ρ * (1 - ρ) * (1 - z.re))
  nlinarith [norm_nonneg (((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * z)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulliProduct_norm_le_exp {ι : Type*} (s : Finset ι) (ρ : ℝ)
    (z : ι → ℂ) (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    ‖∏ i ∈ s, (((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * z i)‖ ≤
      Real.exp (-ρ * (1 - ρ) * ∑ i ∈ s, (1 - (z i).re)) := by
  rw [norm_prod]
  calc
    ∏ i ∈ s, ‖((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * z i‖ ≤
        ∏ i ∈ s, Real.exp (-ρ * (1 - ρ) * (1 - (z i).re)) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact norm_nonneg _
      · intro i hi
        exact bernoulliFactor_norm_le_exp ρ (hz i hi)
    _ = Real.exp (-ρ * (1 - ρ) * ∑ i ∈ s, (1 - (z i).re)) := by
      rw [← Real.exp_sum, Finset.mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulliSubsetSum_norm_le_exp {ι : Type*} (s : Finset ι) (ρ : ℝ)
    (z : ι → ℂ) (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    ‖∑ t ∈ s.powerset,
        (bernoulliSubsetWeight ρ s t : ℂ) * ∏ i ∈ t, z i‖ ≤
      Real.exp (-ρ * (1 - ρ) * ∑ i ∈ s, (1 - (z i).re)) := by
  rw [bernoulli_complex_product_expansion]
  simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
    bernoulliProduct_norm_le_exp s ρ z hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulliCharacterSum_norm_le_exp {ι G : Type*} [CommMonoid G]
    (s : Finset ι) (ρ : ℝ) (g : ι → G) (χ : G →* ℂ)
    (hχ : ∀ i ∈ s, ‖χ (g i)‖ = 1) :
    ‖∑ t ∈ s.powerset,
        (bernoulliSubsetWeight ρ s t : ℂ) * χ (∏ i ∈ t, g i)‖ ≤
      Real.exp (-ρ * (1 - ρ) * ∑ i ∈ s, (1 - (χ (g i)).re)) := by
  simpa only [map_prod] using bernoulliSubsetSum_norm_le_exp s ρ (fun i => χ (g i)) hχ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulliAddCharSum_norm_le_exp {ι G : Type*}
    [AddCommGroup G] [Finite G] (s : Finset ι) (ρ : ℝ) (g : ι → G)
    (χ : AddChar G ℂ) :
    ‖∑ t ∈ s.powerset,
        (bernoulliSubsetWeight ρ s t : ℂ) * χ (∑ i ∈ t, g i)‖ ≤
      Real.exp (-ρ * (1 - ρ) * ∑ i ∈ s, (1 - (χ (g i)).re)) := by
  have h := bernoulliCharacterSum_norm_le_exp s ρ (fun i => Multiplicative.ofAdd (g i))
    χ.toMonoidHom (fun i _ => χ.norm_apply (g i))
  simpa only [← ofAdd_sum, AddChar.toMonoidHom_apply, toAdd_ofAdd] using h
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_sum_real {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (g : G) :
    (∑ χ : AddChar G ℂ, (χ g).re) =
      if g = 0 then (Fintype.card G : ℝ) else 0 := by
  classical
  have h := congrArg Complex.re (AddChar.sum_apply_eq_ite g)
  by_cases hg : g = 0
  · simp [hg]
  · simpa [hg] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_character_sum_real {G ι : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] (s : Finset ι) (w : ι → ℝ) (f : ι → G) :
    (∑ χ : AddChar G ℂ, (∑ a ∈ s, (w a : ℂ) * χ (f a)).re) =
      (Fintype.card G : ℝ) * ∑ a ∈ s, if f a = 0 then w a else 0 := by
  classical
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, character_sum_real]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  split_ifs <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem identity_mass_lower_bound {G ι : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] (s : Finset ι) (w : ι → ℝ) (f : ι → G)
    (hsum : ∑ a ∈ s, w a = 1) {b : ℝ} (hb : 0 ≤ b)
    (hfourier : ∀ χ : AddChar G ℂ, χ ≠ 0 →
      ‖∑ a ∈ s, (w a : ℂ) * χ (f a)‖ ≤ b) :
    1 / (Fintype.card G : ℝ) - b ≤
      ∑ a ∈ s, if f a = 0 then w a else 0 := by
  classical
  let F : AddChar G ℂ → ℂ := fun χ => ∑ a ∈ s, (w a : ℂ) * χ (f a)
  have hF0 : (F 0).re = 1 := by simp [F, hsum]
  have hterm (χ : AddChar G ℂ) (hχ : χ ∈ (Finset.univ.erase 0)) :
      -b ≤ (F χ).re := by
    have hχ0 : χ ≠ 0 := (Finset.mem_erase.mp hχ).1
    have hr := (abs_le.mp (Complex.abs_re_le_norm (F χ))).1
    have hn := hfourier χ hχ0
    dsimp [F] at hr ⊢
    linarith
  have hsumlower := Finset.sum_le_sum hterm
  have hcard : (Finset.univ.erase (0 : AddChar G ℂ)).card = Fintype.card G - 1 := by
    simp [AddChar.card_eq]
  have hsplit : (∑ χ : AddChar G ℂ, (F χ).re) =
      1 + ∑ χ ∈ (Finset.univ.erase 0), (F χ).re := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : AddChar G ℂ)), hF0]
    ring
  have htotal := weighted_character_sum_real s w f
  change (∑ χ : AddChar G ℂ, (F χ).re) = _ at htotal
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcast : ((Fintype.card G - 1 : ℕ) : ℝ) = Fintype.card G - 1 := by
    rw [Nat.cast_sub (by have := Fintype.card_pos (α := G); omega)]
    norm_num
  simp only [Finset.sum_const, nsmul_eq_mul, hcard, hcast] at hsumlower
  have hmain : 1 - (Fintype.card G : ℝ) * b ≤
      (Fintype.card G : ℝ) * (∑ a ∈ s, if f a = 0 then w a else 0) := by
    linarith
  apply (le_of_mul_le_mul_left (a := (Fintype.card G : ℝ)) ?_ hc)
  calc
    (Fintype.card G : ℝ) * (1 / (Fintype.card G : ℝ) - b) =
        1 - (Fintype.card G : ℝ) * b := by field_simp
    _ ≤ _ := hmain
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulli_identity_mass_lower_bound {ι G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (s : Finset ι) (g : ι → G) {ρ E : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (henergy : ∀ χ : AddChar G ℂ, χ ≠ 0 →
      E ≤ ∑ i ∈ s, (1 - (χ (g i)).re)) :
    1 / (Fintype.card G : ℝ) - Real.exp (-ρ * (1 - ρ) * E) ≤
      ∑ t ∈ s.powerset,
        if (∑ i ∈ t, g i) = 0 then bernoulliSubsetWeight ρ s t else 0 := by
  apply identity_mass_lower_bound s.powerset (bernoulliSubsetWeight ρ s)
    (fun t => ∑ i ∈ t, g i) (sum_bernoulliSubsetWeight ρ s) (Real.exp_pos _).le
  intro χ hχ
  apply (bernoulliAddCharSum_norm_le_exp s ρ g χ).trans
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (henergy χ hχ)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ0) (sub_nonneg.mpr hρ1))
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_exponential_markov {α : Type*}
    (Ω A : Finset α) (hA : A ⊆ Ω) (w f : α → ℝ)
    (hw : ∀ a ∈ Ω, 0 ≤ w a) {b : ℝ} (hf : ∀ a ∈ A, b ≤ f a) :
    (∑ a ∈ A, w a) ≤ Real.exp (-b) * ∑ a ∈ Ω, w a * Real.exp (f a) := by
  calc
    (∑ a ∈ A, w a) ≤ ∑ a ∈ A, Real.exp (-b) * (w a * Real.exp (f a)) := by
      apply Finset.sum_le_sum
      intro a ha
      calc
        w a = w a * Real.exp 0 := by simp
        _ ≤ w a * Real.exp (f a - b) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hf a ha]))
            (hw a (hA ha))
        _ = Real.exp (-b) * (w a * Real.exp (f a)) := by
          rw [sub_eq_add_neg, Real.exp_add]
          ring
    _ = Real.exp (-b) * ∑ a ∈ A, w a * Real.exp (f a) := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp (-b) * ∑ a ∈ Ω, w a * Real.exp (f a) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply Finset.sum_le_sum_of_subset_of_nonneg hA
      intro a ha _
      exact mul_nonneg (hw a ha) (Real.exp_pos _).le
section
variable
  {α : Type*}
  (S : Finset α)
include α S
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulli_size_mgf  (ρ θ : ℝ) :
    (∑ s ∈ S.powerset, bernoulliSubsetWeight ρ S s * Real.exp (θ * (s.card : ℝ))) =
      (1 - ρ + ρ * Real.exp θ) ^ S.card := by
  have h := subset_weighted_product_expansion S ρ (1 - ρ) (fun _ => Real.exp θ)
  simpa only [bernoulliSubsetWeight, Finset.prod_const, mul_comm θ, Real.exp_nat_mul] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulli_size_mgf_le  {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (θ : ℝ) :
    (∑ s ∈ S.powerset, bernoulliSubsetWeight ρ S s * Real.exp (θ * (s.card : ℝ))) ≤
      Real.exp (ρ * S.card * (Real.exp θ - 1)) := by
  rw [bernoulli_size_mgf]
  have hbase : 0 ≤ 1 - ρ + ρ * Real.exp θ := by positivity
  have hstep : 1 - ρ + ρ * Real.exp θ ≤ Real.exp (ρ * (Real.exp θ - 1)) := by
    have := Real.add_one_le_exp (ρ * (Real.exp θ - 1))
    nlinarith
  calc
    (1 - ρ + ρ * Real.exp θ) ^ S.card ≤
        Real.exp (ρ * (Real.exp θ - 1)) ^ S.card := pow_le_pow_left₀ hbase hstep _
    _ = Real.exp (ρ * S.card * (Real.exp θ - 1)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulli_centered_mgf_le  {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (θ : ℝ) :
    (∑ s ∈ S.powerset, bernoulliSubsetWeight ρ S s *
      Real.exp (θ * ((s.card : ℝ) - ρ * S.card))) ≤
      Real.exp (ρ * S.card * (Real.exp θ - 1 - θ)) := by
  calc
    (∑ s ∈ S.powerset, bernoulliSubsetWeight ρ S s *
        Real.exp (θ * ((s.card : ℝ) - ρ * S.card))) =
        Real.exp (-θ * (ρ * S.card)) *
          ∑ s ∈ S.powerset, bernoulliSubsetWeight ρ S s * Real.exp (θ * (s.card : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [show θ * ((s.card : ℝ) - ρ * S.card) =
        -θ * (ρ * S.card) + θ * (s.card : ℝ) by ring, Real.exp_add]
      ring
    _ ≤ Real.exp (-θ * (ρ * S.card)) *
        Real.exp (ρ * S.card * (Real.exp θ - 1)) :=
      mul_le_mul_of_nonneg_left (bernoulli_size_mgf_le S hρ₀ hρ₁ θ) (Real.exp_pos _).le
    _ = Real.exp (ρ * S.card * (Real.exp θ - 1 - θ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulli_centered_mgf_le_quadratic  {ρ θ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hθ : |θ| ≤ 1) :
    (∑ s ∈ S.powerset, bernoulliSubsetWeight ρ S s *
      Real.exp (θ * ((s.card : ℝ) - ρ * S.card))) ≤
      Real.exp (ρ * S.card * θ ^ 2) := by
  apply (bernoulli_centered_mgf_le S hρ₀ hρ₁ θ).trans
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hθ)) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulli_centered_markov  (A : Finset (Finset α))
    (hA : A ⊆ S.powerset) {ρ θ b : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hθ : |θ| ≤ 1) (hthreshold : ∀ s ∈ A, b ≤ θ * ((s.card : ℝ) - ρ * S.card)) :
    (∑ s ∈ A, bernoulliSubsetWeight ρ S s) ≤ Real.exp (ρ * S.card * θ ^ 2 - b) := by
  calc
    (∑ s ∈ A, bernoulliSubsetWeight ρ S s) ≤ Real.exp (-b) *
        ∑ s ∈ S.powerset, bernoulliSubsetWeight ρ S s *
          Real.exp (θ * ((s.card : ℝ) - ρ * S.card)) :=
      finite_exponential_markov S.powerset A hA _ _
        (fun s _ => bernoulliSubsetWeight_nonneg hρ₀ hρ₁ S s) hthreshold
    _ ≤ Real.exp (-b) * Real.exp (ρ * S.card * θ ^ 2) :=
      mul_le_mul_of_nonneg_left (bernoulli_centered_mgf_le_quadratic S hρ₀ hρ₁ hθ)
        (Real.exp_pos _).le
    _ = Real.exp (ρ * S.card * θ ^ 2 - b) := by
      rw [← Real.exp_add]
      congr 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulli_upper_tail_mass_le  (A : Finset (Finset α))
    (hA : A ⊆ S.powerset) {ρ ν : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hsize : ∀ s ∈ A, (1 + ν) * (ρ * S.card) ≤ (s.card : ℝ)) :
    (∑ s ∈ A, bernoulliSubsetWeight ρ S s) ≤
      Real.exp (-ν ^ 2 * (ρ * S.card) / 4) := by
  have hθ : |ν / 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have hb : ∀ s ∈ A, ν ^ 2 * (ρ * S.card) / 2 ≤
      (ν / 2) * ((s.card : ℝ) - ρ * S.card) := by
    intro s hs
    have hm := mul_le_mul_of_nonneg_left (hsize s hs) hν₀
    nlinarith
  have h := bernoulli_centered_markov S A hA hρ₀ hρ₁ hθ hb
  convert h using 1
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulli_lower_tail_mass_le  (A : Finset (Finset α))
    (hA : A ⊆ S.powerset) {ρ ν : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hsize : ∀ s ∈ A, (s.card : ℝ) ≤ (1 - ν) * (ρ * S.card)) :
    (∑ s ∈ A, bernoulliSubsetWeight ρ S s) ≤
      Real.exp (-ν ^ 2 * (ρ * S.card) / 4) := by
  have hθ : |-(ν / 2)| ≤ 1 := by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
  have hb : ∀ s ∈ A, ν ^ 2 * (ρ * S.card) / 2 ≤
      -(ν / 2) * ((s.card : ℝ) - ρ * S.card) := by
    intro s hs
    have hm := mul_le_mul_of_nonneg_left (hsize s hs) hν₀
    nlinarith
  have h := bernoulli_centered_markov S A hA hρ₀ hρ₁ hθ hb
  convert h using 1
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulli_relative_tail_mass_le
    {ρ ν : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    (∑ s ∈ S.powerset with ν * (ρ * S.card) < |(s.card : ℝ) - ρ * S.card|,
      bernoulliSubsetWeight ρ S s) ≤ 2 * Real.exp (-ν ^ 2 * (ρ * S.card) / 4) := by
  classical
  let U := S.powerset.filter fun s => (1 + ν) * (ρ * S.card) ≤ (s.card : ℝ)
  let L := S.powerset.filter fun s => (s.card : ℝ) ≤ (1 - ν) * (ρ * S.card)
  have hu := bernoulli_upper_tail_mass_le S U (Finset.filter_subset _ _)
    hρ₀ hρ₁ hν₀ hν₁ (fun s hs => (Finset.mem_filter.mp hs).2)
  have hl := bernoulli_lower_tail_mass_le S L (Finset.filter_subset _ _)
    hρ₀ hρ₁ hν₀ hν₁ (fun s hs => (Finset.mem_filter.mp hs).2)
  have hsum : (∑ s ∈ S.powerset with ν * (ρ * S.card) < |(s.card : ℝ) - ρ * S.card|,
      bernoulliSubsetWeight ρ S s) ≤
      (∑ s ∈ U, bernoulliSubsetWeight ρ S s) + ∑ s ∈ L, bernoulliSubsetWeight ρ S s := by
    dsimp [U, L]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s hs
    have hw := bernoulliSubsetWeight_nonneg hρ₀ hρ₁ S s
    have hcover : ν * (ρ * S.card) < |(s.card : ℝ) - ρ * S.card| →
        (1 + ν) * (ρ * S.card) ≤ (s.card : ℝ) ∨
        (s.card : ℝ) ≤ (1 - ν) * (ρ * S.card) := by
      intro hb
      by_contra h
      push Not at h
      have habs : |(s.card : ℝ) - ρ * S.card| ≤ ν * (ρ * S.card) :=
        abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
      exact (not_lt_of_ge habs) hb
    split_ifs <;> simp_all
  linarith
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_mass_filter_lower_bound {α : Type*}
    (Ω A : Finset α) (hA : A ⊆ Ω) (w : α → ℝ) (hw : ∀ a ∈ Ω, 0 ≤ w a)
    (good : α → Prop) [DecidablePred good] {m e : ℝ}
    (hmass : m ≤ ∑ a ∈ A, w a) (hbad : (∑ a ∈ Ω with ¬good a, w a) ≤ e) :
    m - e ≤ ∑ a ∈ A with good a, w a := by
  have hsplit := Finset.sum_filter_add_sum_filter_not A good w
  have hsub : A.filter (fun a => ¬good a) ⊆ Ω.filter (fun a => ¬good a) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨hA (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
  have hle : (∑ a ∈ A with ¬good a, w a) ≤ ∑ a ∈ Ω with ¬good a, w a := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro a ha _
    exact hw a (Finset.mem_filter.mp ha).1
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulli_good_size_mass_lower_bound {α : Type*}
    (S : Finset α) (A : Finset (Finset α)) (hA : A ⊆ S.powerset)
    {ρ ν m : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hmass : m ≤ ∑ s ∈ A, bernoulliSubsetWeight ρ S s) :
    m - 2 * Real.exp (-ν ^ 2 * (ρ * S.card) / 4) ≤
      ∑ s ∈ A with |(s.card : ℝ) - ρ * S.card| ≤ ν * (ρ * S.card),
        bernoulliSubsetWeight ρ S s := by
  apply finite_mass_filter_lower_bound S.powerset A hA _
    (fun s _ => bernoulliSubsetWeight_nonneg hρ₀ hρ₁ S s) _ hmass
  simpa only [not_le] using bernoulli_relative_tail_mass_le S hρ₀ hρ₁ hν₀ hν₁
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def balancedZeroSumSubsets {ι G : Type*} [AddCommGroup G]
    (S : Finset ι) (g : ι → G) (ρ ν : ℝ) : Finset (Finset ι) := by
  classical
  exact (S.powerset.filter fun t => (∑ i ∈ t, g i) = 0).filter
    fun t => |(t.card : ℝ) - ρ * S.card| ≤ ν * (ρ * S.card)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem balanced_zero_sum_card_lower_bound {ι G : Type*}
    [AddCommGroup G] [Fintype G] (S : Finset ι) (g : ι → G)
    {ρ ν E : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (henergy : ∀ χ : AddChar G ℂ, χ ≠ 0 →
      E ≤ ∑ i ∈ S, (1 - (χ (g i)).re))
    {k : ℕ} (hk : (k : ℝ) ≤ (1 - ν) * (ρ * S.card)) :
    (1 / (Fintype.card G : ℝ) - Real.exp (-ρ * (1 - ρ) * E) -
        2 * Real.exp (-ν ^ 2 * (ρ * S.card) / 4)) / ρ ^ k ≤
      ((balancedZeroSumSubsets S g ρ ν).card : ℝ) := by
  classical
  let A := S.powerset.filter fun t => (∑ i ∈ t, g i) = 0
  have hA : A ⊆ S.powerset := Finset.filter_subset _ _
  have hmass : 1 / (Fintype.card G : ℝ) - Real.exp (-ρ * (1 - ρ) * E) ≤
      ∑ t ∈ A, bernoulliSubsetWeight ρ S t := by
    simpa only [A, Finset.sum_filter] using
      bernoulli_identity_mass_lower_bound S g hρ0.le hρ1 henergy
  have hgood := bernoulli_good_size_mass_lower_bound S A hA hρ0.le hρ1 hν0 hν1 hmass
  apply card_ge_bernoulli_mass_div_pow hρ0 hρ1 S (balancedZeroSumSubsets S g ρ ν)
  · exact hgood
  · intro t ht
    have hsize := (Finset.mem_filter.mp ht).2
    change |(t.card : ℝ) - ρ * S.card| ≤ ν * (ρ * S.card) at hsize
    have hlow := (abs_le.mp hsize).1
    have hcast : (k : ℝ) ≤ t.card := by nlinarith
    exact_mod_cast hcast
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isCarmichael_prod_of_unit_zero_sum {L : ℕ} {P s : Finset ℕ}
    (hsub : s ⊆ P) (hprime : ∀ p ∈ P, p.Prime) (hcard : 2 ≤ s.card)
    (hL : ∀ p ∈ P, p - 1 ∣ L) (g : ℕ → (ZMod L)ˣ)
    (hcompat : ∀ p ∈ P, (g p : ZMod L) = (p : ZMod L))
    (hsum : (∑ p ∈ s, Additive.ofMul (g p)) = 0) :
    IsCarmichael (∏ p ∈ s, p) := by
  have hunit : (∏ p ∈ s, g p) = 1 := by
    have h := congrArg Additive.toMul hsum
    simpa only [toMul_sum, toMul_ofMul, toMul_zero] using h
  have hcast : (∏ p ∈ s, (g p : ZMod L)) = 1 := by
    simpa only [map_prod, map_one, Units.coeHom_apply] using congrArg (Units.coeHom (ZMod L)) hunit
  have hnat : ((∏ p ∈ s, p : ℕ) : ZMod L) = 1 := by
    rw [Nat.cast_prod]
    calc
      (∏ p ∈ s, (p : ZMod L)) = ∏ p ∈ s, (g p : ZMod L) := by
        apply Finset.prod_congr rfl
        intro p hp
        exact (hcompat p (hsub hp)).symm
      _ = 1 := hcast
  apply isCarmichael_prod_of_modEq (fun p hp => hprime p (hsub hp)) hcard
    (fun p hp => hL p (hsub hp))
  exact (ZMod.natCast_eq_natCast_iff _ 1 L).mp (by simpa only [Nat.cast_one] using hnat)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_product_le_rpow {s : Finset ℕ} {B u : ℝ}
    (hB : 1 ≤ B) (hbound : ∀ p ∈ s, (p : ℝ) ≤ B) (hcard : (s.card : ℝ) ≤ u) :
    ((∏ p ∈ s, p : ℕ) : ℝ) ≤ B ^ u := by
  calc
    ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (p : ℝ) := by rw [Nat.cast_prod]
    _ ≤ ∏ _p ∈ s, B := Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) hbound
    _ = B ^ s.card := Finset.prod_const B
    _ = B ^ (s.card : ℝ) := (Real.rpow_natCast B s.card).symm
    _ ≤ B ^ u := Real.rpow_le_rpow_of_exponent_le hB hcard
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem balanced_unit_subsets_card_le_carmichaelCounting {L : ℕ} (P : Finset ℕ)
    (g : ℕ → (ZMod L)ˣ) (hprime : ∀ p ∈ P, p.Prime)
    (hL : ∀ p ∈ P, p - 1 ∣ L)
    (hcompat : ∀ p ∈ P, (g p : ZMod L) = (p : ZMod L))
    {B ρ ν : ℝ} (hB : 1 ≤ B) (hbound : ∀ p ∈ P, (p : ℝ) ≤ B)
    (hsize : 2 ≤ (1 - ν) * (ρ * P.card)) :
    ((balancedZeroSumSubsets P (fun p => Additive.ofMul (g p)) ρ ν).card : ℝ) ≤
      Erdos1057.carmichaelCounting (B ^ ((1 + ν) * (ρ * P.card))) := by
  classical
  have hmem (s : Finset ℕ)
      (hs : s ∈ balancedZeroSumSubsets P (fun p => Additive.ofMul (g p)) ρ ν) :
      (s ⊆ P ∧ (∑ p ∈ s, Additive.ofMul (g p)) = 0) ∧
        |(s.card : ℝ) - ρ * P.card| ≤ ν * (ρ * P.card) := by
    simpa only [balancedZeroSumSubsets, Finset.mem_filter, Finset.mem_powerset] using hs
  apply subset_family_card_le_carmichaelCounting hprime
  · intro s hs
    exact (hmem s hs).1.1
  · intro s hs
    obtain ⟨⟨hsub, hszero⟩, hsbalanced⟩ := hmem s hs
    have hlow := (abs_le.mp hsbalanced).1
    have hcard : (2 : ℝ) ≤ s.card := by nlinarith
    exact isCarmichael_prod_of_unit_zero_sum hsub hprime (by exact_mod_cast hcard)
      hL g hcompat hszero
  · intro s hs
    obtain ⟨⟨hsub, _⟩, hsbalanced⟩ := hmem s hs
    apply nat_product_le_rpow hB (fun p hp => hbound p (hsub hp))
    have hhigh := (abs_le.mp hsbalanced).2
    nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isCarmichael_prod_of_mapped_unit_zero_sum {H : Type*} [CommGroup H]
    {L : ℕ} {P s : Finset ℕ} (hsub : s ⊆ P)
    (hprime : ∀ p ∈ P, p.Prime) (hcard : 2 ≤ s.card)
    (hL : ∀ p ∈ P, p - 1 ∣ L) (g : ℕ → H) (φ : H →* (ZMod L)ˣ)
    (hcompat : ∀ p ∈ P, (φ (g p) : ZMod L) = (p : ZMod L))
    (hsum : (∑ p ∈ s, Additive.ofMul (g p)) = 0) :
    IsCarmichael (∏ p ∈ s, p) := by
  have hunit : (∏ p ∈ s, g p) = 1 := by
    have h := congrArg Additive.toMul hsum
    simpa only [toMul_sum, toMul_ofMul, toMul_zero] using h
  have hmapped : (∏ p ∈ s, φ (g p)) = 1 := by
    rw [← map_prod, hunit, map_one]
  apply isCarmichael_prod_of_unit_zero_sum hsub hprime hcard hL (fun p => φ (g p)) hcompat
  rw [← ofMul_prod, hmapped, ofMul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem balanced_mapped_unit_subsets_card_le_carmichaelCounting {H : Type*} [CommGroup H]
    {L : ℕ} (P : Finset ℕ) (g : ℕ → H) (φ : H →* (ZMod L)ˣ)
    (hprime : ∀ p ∈ P, p.Prime) (hL : ∀ p ∈ P, p - 1 ∣ L)
    (hcompat : ∀ p ∈ P, (φ (g p) : ZMod L) = (p : ZMod L))
    {B ρ ν : ℝ} (hB : 1 ≤ B) (hbound : ∀ p ∈ P, (p : ℝ) ≤ B)
    (hsize : 2 ≤ (1 - ν) * (ρ * P.card)) :
    ((balancedZeroSumSubsets P (fun p => Additive.ofMul (g p)) ρ ν).card : ℝ) ≤
      Erdos1057.carmichaelCounting (B ^ ((1 + ν) * (ρ * P.card))) := by
  classical
  have hmem (s : Finset ℕ)
      (hs : s ∈ balancedZeroSumSubsets P (fun p => Additive.ofMul (g p)) ρ ν) :
      (s ⊆ P ∧ (∑ p ∈ s, Additive.ofMul (g p)) = 0) ∧
        |(s.card : ℝ) - ρ * P.card| ≤ ν * (ρ * P.card) := by
    simpa only [balancedZeroSumSubsets, Finset.mem_filter, Finset.mem_powerset] using hs
  apply subset_family_card_le_carmichaelCounting hprime
  · intro s hs
    exact (hmem s hs).1.1
  · intro s hs
    obtain ⟨⟨hsub, hszero⟩, hsbalanced⟩ := hmem s hs
    have hlow := (abs_le.mp hsbalanced).1
    have hcard : (2 : ℝ) ≤ s.card := by nlinarith
    exact isCarmichael_prod_of_mapped_unit_zero_sum hsub hprime (by exact_mod_cast hcard)
      hL g φ hcompat hszero
  · intro s hs
    obtain ⟨⟨hsub, _⟩, hsbalanced⟩ := hmem s hs
    apply nat_product_le_rpow hB (fun p hp => hbound p (hsub hp))
    have hhigh := (abs_le.mp hsbalanced).2
    nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carmichaelCounting_lower_bound_of_mapped_unit_energy {H : Type*}
    [CommGroup H] [Fintype H] {L : ℕ}
    (P : Finset ℕ) (g : ℕ → H) (φ : H →* (ZMod L)ˣ)
    (hprime : ∀ p ∈ P, p.Prime) (hL : ∀ p ∈ P, p - 1 ∣ L)
    (hcompat : ∀ p ∈ P, (φ (g p) : ZMod L) = (p : ZMod L))
    {B ρ ν E : ℝ} (hB : 1 ≤ B) (hbound : ∀ p ∈ P, (p : ℝ) ≤ B)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hsize : 2 ≤ (1 - ν) * (ρ * P.card))
    (henergy : ∀ χ : AddChar (Additive H) ℂ, χ ≠ 0 →
      E ≤ ∑ p ∈ P, (1 - (χ (Additive.ofMul (g p))).re))
    {k : ℕ} (hk : (k : ℝ) ≤ (1 - ν) * (ρ * P.card)) :
    (1 / (Fintype.card (Additive H) : ℝ) - Real.exp (-ρ * (1 - ρ) * E) -
        2 * Real.exp (-ν ^ 2 * (ρ * P.card) / 4)) / ρ ^ k ≤
      Erdos1057.carmichaelCounting (B ^ ((1 + ν) * (ρ * P.card))) := by
  exact (balanced_zero_sum_card_lower_bound P (fun p => Additive.ofMul (g p))
    hρ0 hρ1 hν0 hν1 henergy hk).trans
    (balanced_mapped_unit_subsets_card_le_carmichaelCounting P g φ hprime hL hcompat hB hbound hsize)
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def addCharOfMulToMonoidHom {H : Type*} [Monoid H] (χ : AddChar (Additive H) ℂ) :
    H →* ℂ where
  toFun x := χ (Additive.ofMul x)
  map_one' := by simpa only [ofMul_one] using χ.map_zero_eq_one
  map_mul' x y := by
    simpa only [ofMul_mul] using χ.map_add_eq_mul (Additive.ofMul x) (Additive.ofMul y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem addCharOfMulToMonoidHom_ne_one {H : Type*} [Monoid H]
    {χ : AddChar (Additive H) ℂ} (hχ : χ ≠ 0) : addCharOfMulToMonoidHom χ ≠ 1 := by
  intro heq
  apply hχ
  ext x
  change χ x = 1
  have h := DFunLike.congr_fun heq x.toMul
  simpa only [addCharOfMulToMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk,
    ofMul_toMul, MonoidHom.one_apply] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_carmichael_transfer {L : ℕ} [NeZero L]
    (S P : Finset ℕ) (hPS : P ⊆ S) (g : ℕ → (ZMod L)ˣ)
    (hprime : ∀ p ∈ P, p.Prime) (hL : ∀ p ∈ P, p - 1 ∣ L)
    (hcompat : ∀ p ∈ P, (g p : ZMod L) = (p : ZMod L))
    {B M A : ℝ} (hB : 1 ≤ B) (hbound : ∀ p ∈ P, (p : ℝ) ≤ B)
    (hM : 0 ≤ M)
    (hbudget : M * Nat.log 2 (Nat.card ((ZMod L)ˣ)) ≤ (P.card : ℝ) / 2)
    {R : ℕ} (hR : 0 < R)
    (hRlarge : 64 * (S.card : ℝ) ≤ (P.card : ℝ) * R)
    (hsmall : (R - 1 : ℝ) * A ≤ S.card)
    (hamb : ∀ ξ : (ZMod L)ˣ →* ℂ, ξ ≠ 1 → ‖∑ p ∈ S, ξ (g p)‖ ≤ A) :
    ∃ (H : Subgroup ((ZMod L)ˣ)) (T : Finset ℕ) (h : ℕ → H),
      T = subgroupReservoir P g H ∧ T ⊆ P ∧
      (P.card : ℝ) / 2 ≤ (T.card : ℝ) ∧
      (∀ p ∈ T, (h p : (ZMod L)ˣ) = g p) ∧
      ∀ (ρ ν : ℝ) (k : ℕ),
        0 < ρ → ρ ≤ 1 → 0 ≤ ν → ν ≤ 1 →
        2 ≤ (1 - ν) * (ρ * T.card) →
        (k : ℝ) ≤ (1 - ν) * (ρ * T.card) →
        (1 / (Nat.card H : ℝ) -
            Real.exp (-ρ * (1 - ρ) *
              min (2 * M / (R : ℝ) ^ 2)
                (3 * (P.card : ℝ) / (4 * Real.pi ^ 2 * (R : ℝ) ^ 2))) -
            2 * Real.exp (-ν ^ 2 * (ρ * T.card) / 4)) / ρ ^ k ≤
          Erdos1057.carmichaelCounting (B ^ ((1 + ν) * (ρ * T.card))) := by
  classical
  obtain ⟨H, T, h, hTeq, hTP, hhalf, hagree, henergy⟩ :=
    exists_pruned_energy_reservoir S P hPS g hM hbudget hR hRlarge hsmall hamb
  refine ⟨H, T, h, hTeq, hTP, hhalf, hagree, ?_⟩
  intro ρ ν k hρ0 hρ1 hν0 hν1 hsize hk
  let : Fintype H := Fintype.ofFinite H
  have henergy' : ∀ χ : AddChar (Additive H) ℂ, χ ≠ 0 →
      min (2 * M / (R : ℝ) ^ 2)
        (3 * (P.card : ℝ) / (4 * Real.pi ^ 2 * (R : ℝ) ^ 2)) ≤
        ∑ p ∈ T, (1 - (χ (Additive.ofMul (h p))).re) := by
    intro χ hχ
    exact henergy (addCharOfMulToMonoidHom χ) (addCharOfMulToMonoidHom_ne_one hχ)
  have hcompat' : ∀ p ∈ T, (H.subtype (h p) : ZMod L) = (p : ZMod L) := by
    intro p hp
    change ((h p : (ZMod L)ˣ) : ZMod L) = (p : ZMod L)
    rw [hagree p hp]
    exact hcompat p (hTP hp)
  have hcount := carmichaelCounting_lower_bound_of_mapped_unit_energy T h H.subtype
    (fun p hp => hprime p (hTP hp)) (fun p hp => hL p (hTP hp)) hcompat'
    hB (fun p hp => hbound p (hTP hp)) hρ0 hρ1 hν0 hν1 hsize henergy' hk
  have hcard : Fintype.card (Additive H) = Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr Additive.ofMul.symm
  simpa only [hcard] using hcount
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pruning_energy_lower_bound {N D r : ℝ} (hN : 0 ≤ N) (hD : 1 ≤ D)
    (hr : 0 < r) :
    N / (100 * D * r ^ 2) ≤
      min (2 * (N / (2 * D)) / r ^ 2) (3 * N / (4 * Real.pi ^ 2 * r ^ 2)) := by
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hpi : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  apply le_min
  · have heq : 2 * (N / (2 * D)) / r ^ 2 = N / (D * r ^ 2) := by
      field_simp
    rw [heq]
    apply div_le_div_of_nonneg_left hN (by positivity)
    nlinarith [mul_pos hD0 hr2]
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hc : 4 * Real.pi ^ 2 ≤ 300 * D := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hc (mul_nonneg hN hr2.le)
    nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sampling_energy_lower_bound {N n D r t E : ℝ}
    (hN : 0 ≤ N) (hn : 0 < n) (hnN : n ≤ N) (hD : 1 ≤ D) (hr : 0 < r)
    (ht : 0 < t) (htn : t / n ≤ 1 / 2)
    (hE : N / (100 * D * r ^ 2) ≤ E) :
    t / (200 * D * r ^ 2) ≤ (t / n) * (1 - t / n) * E := by
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have he0 : 0 ≤ E := le_trans (by positivity) hE
  have hρ : 0 < t / n := div_pos ht hn
  have hρN : t ≤ (t / n) * N := by
    have hh := mul_le_mul_of_nonneg_left hnN hρ.le
    simpa only [div_mul_cancel₀ _ hn.ne'] using hh
  calc
    t / (200 * D * r ^ 2) = (t / (100 * D * r ^ 2)) / 2 := by ring
    _ ≤ ((t / n) * N / (100 * D * r ^ 2)) / 2 := by gcongr
    _ = (t / n) * (N / (100 * D * r ^ 2)) / 2 := by ring
    _ ≤ (t / n) * E / 2 := by gcongr
    _ ≤ (t / n) * (1 - t / n) * E := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 - t / n)
        (mul_nonneg hρ.le he0)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_error_le_inv_group {U a c : ℝ} (hc : 0 < c)
    (hgap : U + Real.log c ≤ a) :
    Real.exp (-a) ≤ Real.exp (-U) / c := by
  calc
    Real.exp (-a) ≤ Real.exp (-U - Real.log c) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-U) / c := by rw [Real.exp_sub, Real.exp_log hc]
end
end Bounty
end
