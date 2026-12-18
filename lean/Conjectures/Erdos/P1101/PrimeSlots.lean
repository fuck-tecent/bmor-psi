import Mathlib

namespace Conjectures.Erdos.P1101

open Filter
open scoped Topology Classical

def blockStart (b : ℕ) : ℕ := b * (b + 7) / 2

theorem blockStart_zero : blockStart 0 = 0 := rfl

theorem blockStart_succ (b : ℕ) : blockStart (b + 1) = blockStart b + (b + 4) := by
  unfold blockStart
  rw [show (b + 1) * (b + 1 + 7) = b * (b + 7) + (b + 4) * 2 by ring,
    Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

theorem blockStart_strictMono : StrictMono blockStart := by
  apply strictMono_nat_of_lt_succ
  intro b
  rw [blockStart_succ]
  omega

private theorem exists_slotBlock (i : ℕ) : ∃ b, i < blockStart (b + 1) :=
  ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) (blockStart_strictMono.id_le (i + 1))⟩

noncomputable def slotBlock (i : ℕ) : ℕ := Nat.find (exists_slotBlock i)

noncomputable def slotOffset (i : ℕ) : ℕ := i - blockStart (slotBlock i)

noncomputable def slotLevel (i : ℕ) : ℕ := slotBlock i + 4

noncomputable def slotBase (i : ℕ) : ℕ := 16 ^ slotLevel i

theorem slotBlock_spec (i : ℕ) :
    blockStart (slotBlock i) ≤ i ∧ i < blockStart (slotBlock i + 1) := by
  refine ⟨?_, Nat.find_spec (exists_slotBlock i)⟩
  cases he : slotBlock i with
  | zero => simp [blockStart_zero]
  | succ b =>
    have hb : b < slotBlock i := by omega
    exact le_of_not_gt (Nat.find_min (exists_slotBlock i) hb)

theorem slotOffset_lt (i : ℕ) : slotOffset i < slotLevel i := by
  have hi := (slotBlock_spec i).2
  rw [blockStart_succ] at hi
  unfold slotOffset slotLevel
  omega

theorem slotLevel_ge_four (i : ℕ) : 4 ≤ slotLevel i := Nat.le_add_left _ _

theorem slotBlock_sq_le (i : ℕ) : (slotBlock i) ^ 2 ≤ 2 * i := by
  have hi := (slotBlock_spec i).1
  unfold blockStart at hi
  have hd : slotBlock i * (slotBlock i + 7) ≤ 2 * i + 1 := by omega
  by_cases hz : slotBlock i = 0
  · simp [hz]
  · nlinarith

theorem slotLevel_le_add_four (i : ℕ) : slotLevel i ≤ i + 4 :=
  Nat.add_le_add_right ((blockStart_strictMono.id_le _).trans (slotBlock_spec i).1) 4

theorem lt_slotLevel_sq (i : ℕ) : i < (slotLevel i) ^ 2 := by
  have hi := (slotBlock_spec i).2
  unfold blockStart at hi
  unfold slotLevel
  have hd : 2 * i < (slotBlock i + 1) * (slotBlock i + 1 + 7) := by omega
  nlinarith

theorem slotBlock_mono : Monotone slotBlock := by
  intro i j hij
  by_contra! hji
  have hle := blockStart_strictMono.monotone (Nat.succ_le_of_lt hji)
  exact (slotBlock_spec j).2.not_ge (hle.trans ((slotBlock_spec i).1.trans hij))

theorem slotLevel_mono : Monotone slotLevel :=
  fun _ _ hij => Nat.add_le_add_right (slotBlock_mono hij) 4

theorem slotBase_mono : Monotone slotBase :=
  fun _ _ hij => Nat.pow_le_pow_right (by decide : 0 < 16) (slotLevel_mono hij)

theorem slotLevel_tendsto : Tendsto slotLevel atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (n ^ 2)] with i hi
  exact le_of_not_gt fun hlt => (lt_slotLevel_sq i).not_ge
    ((Nat.pow_le_pow_left hlt.le 2).trans hi)

theorem slotBase_ge_16_pow_four (i : ℕ) : 16 ^ 4 ≤ slotBase i :=
  Nat.pow_le_pow_right (by decide : 0 < 16) (slotLevel_ge_four i)

def blockPrimes (k : ℕ) : Finset ℕ :=
  (Finset.Ico (16 ^ k) (16 ^ (k + 1))).filter Nat.Prime

private theorem count_upper_endpoint (k : ℕ) :
    4 * 16 ^ k ≤ (k + 1) * Nat.primeCounting (16 ^ (k + 1)) := by
  have hn : 4 ≤ (16 : ℕ) ^ (k + 1) := by
    rw [pow_succ]
    have : 0 < (16 : ℕ) ^ k := by positivity
    omega
  have hp := Chebyshev.pi_ge_of_four_le hn
  have hx : 1 < (↑((16 : ℕ) ^ (k + 1)) : ℝ) := by exact_mod_cast (show 1 < 16 ^ (k + 1) by omega)
  have hl : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [div_le_iff₀ (Real.log_pos hx), Nat.cast_pow, Real.log_pow, pow_succ] at hp
  push_cast at hp
  rw [hl] at hp
  have hreal : 4 * (16 : ℝ) ^ k ≤ ((k : ℝ) + 1) * Nat.primeCounting (16 ^ (k + 1)) := by
    apply (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
    linarith only [hp]
  exact_mod_cast hreal

private theorem count_lower_endpoint (k : ℕ) (hk : 4 ≤ k) :
    k * Nat.primeCounting (16 ^ k) ≤ 2 * 16 ^ k := by
  have hx : 1 < (↑((16 : ℕ) ^ k) : ℝ) := by
    exact_mod_cast one_lt_pow₀ (by decide : 1 < (16 : ℕ)) (by omega : k ≠ 0)
  have hs : Real.sqrt (↑((16 : ℕ) ^ k)) = (4 : ℝ) ^ k := by
    rw [show (16 : ℕ) ^ k = (4 ^ k) ^ 2 by rw [pow_two, ← mul_pow]; norm_num,
      Nat.cast_pow, Real.sqrt_sq (by positivity)]
    norm_num
  have hp := Chebyshev.pi_le_log4_mul_div hx
  have hl := Real.log_pos (one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) (by omega : k ≠ 0))
  rw [Nat.floor_natCast, hs, ← sub_le_iff_le_add, le_div_iff₀ hl, Real.log_pow] at hp
  push_cast at hp
  have hreal : (k : ℝ) * Nat.primeCounting (16 ^ k) ≤ 16 ^ k + k * (4 : ℝ) ^ k := by
    apply (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1 : ℝ) < 4))).mp
    linarith only [hp]
  have hnat : k * Nat.primeCounting (16 ^ k) ≤ 16 ^ k + k * 4 ^ k := by exact_mod_cast hreal
  have hpow : k ≤ 4 ^ k := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by decide) k)
  have hmul := Nat.mul_le_mul_right (4 ^ k) hpow
  rw [← mul_pow, show (4 : ℕ) * 4 = 16 by decide] at hmul
  omega

private theorem block_cover (k : ℕ) :
    Nat.primeCounting (16 ^ (k + 1)) ≤ Nat.primeCounting (16 ^ k) + (blockPrimes k).card := by
  have hsub : Nat.primesLE (16 ^ (k + 1)) ⊆ Nat.primesLE (16 ^ k) ∪ blockPrimes k := by
    intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    apply Finset.mem_union.mpr
    rcases le_or_gt p (16 ^ k) with hsmall | hlarge
    · exact Or.inl (Nat.mem_primesLE.mpr ⟨hsmall, hprime⟩)
    have hne : p ≠ 16 ^ (k + 1) := by
      intro he
      have hd : 16 ∣ p := he.symm ▸ dvd_pow_self 16 (Nat.succ_ne_zero k)
      rcases (Nat.dvd_prime hprime).mp hd with h | h
      · omega
      · exact (by decide : ¬ Nat.Prime 16) (h.symm ▸ hprime)
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlarge.le, hle.lt_of_ne hne⟩, hprime⟩)
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem blockPrimes_mul_ge (k : ℕ) (hk : 4 ≤ k) :
    16 ^ k ≤ k * (blockPrimes k).card := by
  have hlarge : 3 * 16 ^ k ≤ k * Nat.primeCounting (16 ^ (k + 1)) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k + 1 by omega)
    calc
      _ = (3 * (k + 1)) * 16 ^ k := by ring
      _ ≤ (4 * k) * 16 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = k * (4 * 16 ^ k) := by ring
      _ ≤ k * ((k + 1) * Nat.primeCounting (16 ^ (k + 1))) :=
        Nat.mul_le_mul_left k (count_upper_endpoint k)
      _ = _ := by ring
  have hcover := Nat.mul_le_mul_left k (block_cover k)
  rw [Nat.mul_add] at hcover
  have hsmall := count_lower_endpoint k hk
  omega

theorem card_blockPrimes_ge (k : ℕ) (hk : 4 ≤ k) : 16 ^ k / k ≤ (blockPrimes k).card :=
  Nat.le_of_mul_le_mul_left ((Nat.mul_div_le _ _).trans (blockPrimes_mul_ge k hk)) (by omega)

def slotSize (k : ℕ) : ℕ := (blockPrimes k).card / k

private noncomputable def slotRank (i : ℕ) :
    Fin (slotSize (slotLevel i)) ↪ Fin (blockPrimes (slotLevel i)).card where
  toFun t := ⟨slotOffset i * slotSize (slotLevel i) + t.val, by
    calc
      _ < slotOffset i * slotSize (slotLevel i) + slotSize (slotLevel i) :=
        Nat.add_lt_add_left t.isLt _
      _ = (slotOffset i + 1) * slotSize (slotLevel i) := (Nat.succ_mul _ _).symm
      _ ≤ slotLevel i * slotSize (slotLevel i) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (slotOffset_lt i))
      _ ≤ _ := Nat.mul_div_le _ _⟩
  inj' := by
    intro s t he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

noncomputable def slotPool (i : ℕ) : Finset ℕ :=
  (Finset.univ.map (slotRank i)).map ((blockPrimes (slotLevel i)).orderEmbOfFin rfl).toEmbedding

theorem slotPool_card (i : ℕ) : (slotPool i).card = slotSize (slotLevel i) := by
  simp [slotPool]

private theorem level_growth (k : ℕ) (hk : 4 ≤ k) : 8 * k ^ 4 ≤ 16 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc
      8 * (k + 1) ^ 4 ≤ 8 * (2 * k) ^ 4 := by gcongr; omega
      _ = 16 * (8 * k ^ 4) := by ring
      _ ≤ 16 * 16 ^ k := Nat.mul_le_mul_left 16 ih
      _ = _ := (pow_succ' _ _).symm

private theorem slotSize_mul_ge (k : ℕ) (hk : 4 ≤ k) :
    16 ^ k ≤ 2 * k ^ 2 * slotSize k := by
  have hsq : 2 * k ^ 2 ≤ 16 ^ k := by
    have hpow := Nat.pow_le_pow_right (show 0 < k by omega) (by decide : 2 ≤ 4)
    have hg := level_growth k hk
    omega
  have hcard : (blockPrimes k).card ≤ k * slotSize k + k := by
    unfold slotSize
    have hdiv := Nat.div_add_mod (blockPrimes k).card k
    have hmod := Nat.mod_lt (blockPrimes k).card (show 0 < k by omega)
    omega
  have hbound := (blockPrimes_mul_ge k hk).trans (Nat.mul_le_mul_left k hcard)
  linarith only [hbound, hsq]

theorem slotPool_card_ge (i : ℕ) :
    slotBase i / (2 * (slotLevel i) ^ 2) ≤ (slotPool i).card := by
  rw [slotPool_card]
  have hk := slotLevel_ge_four i
  have hpos : 0 < slotLevel i := by omega
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_div_le _ _).trans (slotSize_mul_ge _ hk))
    (by positivity)

theorem slotPool_card_ge_real (i : ℕ) :
    (slotBase i : ℝ) / (2 * (slotLevel i : ℝ) ^ 2) ≤ ((slotPool i).card : ℝ) := by
  have hk := slotLevel_ge_four i
  have hpos : 0 < slotLevel i := by omega
  rw [slotPool_card, div_le_iff₀ (by positivity), mul_comm (↑(slotSize (slotLevel i)) : ℝ)]
  unfold slotBase
  exact_mod_cast slotSize_mul_ge _ hk

theorem slotPool_nonempty (i : ℕ) : (slotPool i).Nonempty := by
  apply Finset.card_pos.mp
  rw [slotPool_card]
  have hpos := lt_of_lt_of_le (by positivity : 0 < (16 : ℕ) ^ slotLevel i)
    (slotSize_mul_ge _ (slotLevel_ge_four i))
  exact Nat.pos_of_mul_pos_left hpos

private theorem mem_slotPool_rank {i p : ℕ} (hp : p ∈ slotPool i) :
    ∃ rank : Fin (blockPrimes (slotLevel i)).card,
      slotOffset i * slotSize (slotLevel i) ≤ rank.val ∧
      rank.val < (slotOffset i + 1) * slotSize (slotLevel i) ∧
      (blockPrimes (slotLevel i)).orderEmbOfFin rfl rank = p := by
  obtain ⟨rank, hrank, he⟩ := Finset.mem_map.mp hp
  obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hrank
  refine ⟨slotRank i t, Nat.le_add_right _ _, ?_, he⟩
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left t.isLt _

private theorem mem_slotPool_block {i p : ℕ} (hp : p ∈ slotPool i) :
    p ∈ blockPrimes (slotLevel i) := by
  obtain ⟨rank, _, _, rfl⟩ := mem_slotPool_rank hp
  exact Finset.orderEmbOfFin_mem _ _ rank

theorem mem_slotPool_prime {i p : ℕ} (hp : p ∈ slotPool i) : p.Prime :=
  (Finset.mem_filter.mp (mem_slotPool_block hp)).2

theorem mem_slotPool_bounds {i p : ℕ} (hp : p ∈ slotPool i) :
    slotBase i ≤ p ∧ p < 16 * slotBase i := by
  have hb := Finset.mem_Ico.mp (Finset.mem_filter.mp (mem_slotPool_block hp)).1
  rw [pow_succ'] at hb
  exact hb

theorem slotPool_strict_order {i j p q : ℕ} (hij : i < j) (hp : p ∈ slotPool i)
    (hq : q ∈ slotPool j) : p < q := by
  rcases (slotLevel_mono hij.le).eq_or_lt with he | hlt
  · have hoff : slotOffset i < slotOffset j := by
      have hstart := (slotBlock_spec i).1
      have heq : slotBlock i = slotBlock j := Nat.add_right_cancel he
      unfold slotOffset
      rw [← heq]
      omega
    have hr := mem_slotPool_rank hp
    rw [he] at hr
    obtain ⟨s, _, hs, rfl⟩ := hr
    obtain ⟨t, ht, _, rfl⟩ := mem_slotPool_rank hq
    apply ((blockPrimes (slotLevel j)).orderEmbOfFin rfl).strictMono
    exact hs.trans_le ((Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hoff)).trans ht)
  · refine (mem_slotPool_bounds hp).2.trans_le (le_trans ?_ (mem_slotPool_bounds hq).1)
    unfold slotBase
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hlt

variable {u : ℕ → ℕ}

theorem slotChoice_one_lt_zero (hu : ∀ i, u i ∈ slotPool i) : 1 < u 0 :=
  (mem_slotPool_prime (hu 0)).one_lt

theorem slotChoice_strictMono (hu : ∀ i, u i ∈ slotPool i) : StrictMono u :=
  fun i j hij => slotPool_strict_order hij (hu i) (hu j)

theorem slotChoice_coprime (hu : ∀ i, u i ∈ slotPool i) :
    ∀ i j, i ≠ j → Nat.Coprime (u i) (u j) := by
  intro i j hne
  exact (Nat.coprime_primes (mem_slotPool_prime (hu i)) (mem_slotPool_prime (hu j))).mpr
    ((slotChoice_strictMono hu).injective.ne hne)

private theorem slotBase_lower (i : ℕ) : 4 * (i + 1) * (i + 2) ≤ slotBase i := by
  have hi := lt_slotLevel_sq i
  calc
    _ ≤ 4 * slotLevel i ^ 2 * (2 * slotLevel i ^ 2) := by gcongr <;> omega
    _ = 8 * slotLevel i ^ 4 := by ring
    _ ≤ _ := level_growth _ (slotLevel_ge_four i)

private theorem sum_inv_slotBase_le (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / (slotBase i : ℝ) ≤ 1 / 4 := by
  let tail : ℕ → ℝ := fun i => 1 / (4 * ((i : ℝ) + 1))
  calc
    _ ≤ ∑ i ∈ Finset.range n, (tail i - tail (i + 1)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        _ ≤ 1 / (4 * ((i : ℝ) + 1) * (i + 2)) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast slotBase_lower i)
        _ = tail i - tail (i + 1) := by
          dsimp [tail]
          push_cast
          rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
          field_simp
          ring
    _ = tail 0 - tail n := Finset.sum_range_sub' tail n
    _ ≤ tail 0 := sub_le_self _ (by unfold tail; positivity)
    _ = 1 / 4 := by norm_num [tail]

theorem summable_inv_slotBase : Summable (fun i => (1 : ℝ) / (slotBase i : ℝ)) :=
  summable_of_sum_range_le (fun _ => by positivity) sum_inv_slotBase_le

theorem tsum_inv_slotBase_lt_half : (∑' i : ℕ, (1 : ℝ) / (slotBase i : ℝ)) < 1 / 2 :=
  lt_of_le_of_lt (Real.tsum_le_of_sum_range_le (fun _ => by positivity) sum_inv_slotBase_le)
    (by norm_num)

theorem slotChoice_summable (hu : ∀ i, u i ∈ slotPool i) :
    Summable (fun i => (1 : ℝ) / (u i : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) summable_inv_slotBase
  exact one_div_le_one_div_of_le (by unfold slotBase; positivity)
    (by exact_mod_cast (mem_slotPool_bounds (hu i)).1)

theorem slotChoice_log_div_tendsto_zero (hu : ∀ i, u i ∈ slotPool i) :
    Tendsto (fun n : ℕ => Real.log (u n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => (16 * Real.log 16) / (slotLevel n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp slotLevel_tendsto)
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun n => div_nonneg
      (Real.log_nonneg (by exact_mod_cast (mem_slotPool_prime (hu n)).one_lt.le))
      (Nat.cast_nonneg n)
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hpos : 0 < (u n : ℝ) := by exact_mod_cast (mem_slotPool_prime (hu n)).pos
  have hlog : Real.log (u n : ℝ) ≤ ((slotLevel n : ℝ) + 1) * Real.log 16 := by
    have hupper : u n ≤ 16 ^ (slotLevel n + 1) := by
      rw [pow_succ']
      exact (mem_slotPool_bounds (hu n)).2.le
    have hle := Real.log_le_log hpos (show (u n : ℝ) ≤ 16 ^ (slotLevel n + 1) by
      exact_mod_cast hupper)
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hle
    exact hle
  have hquad : (slotLevel n + 1) * slotLevel n ≤ 16 * n := by
    have hb := slotLevel_le_add_four n
    unfold slotLevel at hb ⊢
    nlinarith [slotBlock_sq_le n]
  have hreal : ((slotLevel n : ℝ) + 1) * slotLevel n ≤ 16 * (n : ℝ) := by
    exact_mod_cast hquad
  have hnpos : 0 < n := by omega
  have hkpos : 0 < slotLevel n := lt_of_lt_of_le (by decide) (slotLevel_ge_four n)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ (slotLevel n : ℝ))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hreal (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16))]

theorem card_slotPool_dvd_le (i z : ℕ) (hz : 0 < z) (H : ℕ) (hzH : z < 16 ^ H) :
    ((slotPool i).filter (fun p => p ∣ z)).card * slotLevel i < H := by
  let divs := (slotPool i).filter (fun p => p ∣ z)
  have hsub : divs ⊆ z.primeFactors := by
    intro p hp
    obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨mem_slotPool_prime hmem, hd, hz.ne'⟩
  have hdvd : ∏ p ∈ divs, p ∣ z :=
    (Finset.prod_dvd_prod_of_subset divs z.primeFactors (fun p => p) hsub).trans
      (Nat.prod_primeFactors_dvd z)
  have hprod : 16 ^ (divs.card * slotLevel i) ≤ ∏ p ∈ divs, p := by
    rw [Nat.mul_comm, pow_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => (mem_slotPool_bounds (Finset.mem_filter.mp hp).1).1
  exact lt_of_not_ge fun hge => hzH.not_ge
    ((Nat.pow_le_pow_right (by decide : 0 < 16) hge).trans (hprod.trans (Nat.le_of_dvd hz hdvd)))

end Conjectures.Erdos.P1101
