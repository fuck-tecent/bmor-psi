import Mathlib
import Conjectures.Erdos.P1101.Part1SampleCodes

namespace Conjectures.Erdos.P1101

open Filter Finset
open scoped Classical Topology

noncomputable section

def BlockEstimate : Prop :=
  ∀ (K : ℕ), 1 ≤ K → ∀ (δ : ℝ), 0 < δ →
    ∃ β : ℝ, 0 < β ∧ ∀ ξ : ℝ, 0 < ξ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∃ s : ℕ, 4 * s ≤ m ∧
    ∀ (Q U : Finset ℕ) (α : ℝ) (c : ℕ → ℤ) (L : ℕ),
      Disjoint Q U →
      (∀ a ∈ Q ∪ U, 0 < a) →
      (∀ a ∈ Q ∪ U, ∀ b ∈ Q ∪ U, a ≠ b → Nat.Coprime a b) →
      m ≤ 4 * Q.card → Q.card ≤ m →
      (m : ℝ) ^ (1 + ξ) ≤ (U.card : ℝ) →
      (3 : ℝ) / 4 ≤ α → α ≤ (K : ℝ) →
      (∀ q ∈ Q, (m : ℝ) ^ α ≤ (q : ℝ) ∧ (q : ℝ) ≤ (m : ℝ) ^ K) →
      (∀ y ∈ U, (m : ℝ) ^ α ≤ (y : ℝ) ∧ (y : ℝ) ≤ (m : ℝ) ^ K ∧
        (y : ℝ) ≤ (m : ℝ) ^ (α + β)) →
      (L : ℝ) ≤ (m : ℝ) ^ (β * (m : ℝ)) →
      ((((U.powersetCard s).filter (fun T =>
        ∃ l : ℕ, 1 ≤ l ∧ l ≤ L ∧ ∀ q ∈ Q, ∃ v : ℤ,
          (l : ℤ) * (∏ y ∈ U \ T, (y : ℤ)) ≡ c q * v [ZMOD (q : ℤ)] ∧
          |(v : ℝ)| ≤ (q : ℝ) * (m : ℝ) ^ ((-1 : ℝ) + 1 / 20000))).card : ℝ) /
        ((U.powersetCard s).card : ℝ)) ≤ δ

namespace TrackOne

open Scale

variable {u : ℕ → ℕ} {cut n h A k m s M P J F L : ℕ}
variable {β η ρ τ ξ : ℝ} {V U C S E T Q sample : Finset ℕ}

def Collision (m L : ℕ) (Q U : Finset ℕ) (slope : ℕ → ℤ) (T : Finset ℕ) : Prop :=
  ∃ diff : ℕ, 1 ≤ diff ∧ diff ≤ L ∧ ∀ row ∈ Q, ∃ val : ℤ,
    (diff : ℤ) * (∏ num ∈ U \ T, (num : ℤ)) ≡ slope row * val [ZMOD (row : ℤ)] ∧
    |(val : ℝ)| ≤ (row : ℝ) * (m : ℝ) ^ ((-1 : ℝ) + 1 / 20000)

def BlockAt (K m s : ℕ) (β ξ : ℝ) : Prop :=
  ∀ (Q U : Finset ℕ) (α : ℝ) (slope : ℕ → ℤ) (L : ℕ),
    Disjoint Q U → (∀ num ∈ Q ∪ U, 0 < num) →
    (∀ left ∈ Q ∪ U, ∀ right ∈ Q ∪ U, left ≠ right → Nat.Coprime left right) →
    m ≤ 4 * Q.card → Q.card ≤ m → (m : ℝ) ^ (1 + ξ) ≤ (U.card : ℝ) →
    (3 : ℝ) / 4 ≤ α → α ≤ (K : ℝ) →
    (∀ row ∈ Q, (m : ℝ) ^ α ≤ (row : ℝ) ∧ (row : ℝ) ≤ (m : ℝ) ^ K) →
    (∀ num ∈ U, (m : ℝ) ^ α ≤ (num : ℝ) ∧ (num : ℝ) ≤ (m : ℝ) ^ K ∧
      (num : ℝ) ≤ (m : ℝ) ^ (α + β)) →
    (L : ℝ) ≤ (m : ℝ) ^ (β * (m : ℝ)) →
    (((U.powersetCard s).filter (Collision m L Q U slope)).card : ℝ) /
      ((U.powersetCard s).card : ℝ) ≤ 1 / 4

theorem merged_mem (hs : s ≤ k) (he : E ∈ V.powersetCard (k - s))
    (ht : T ∈ (V \ E).powersetCard s) : T ∪ E ∈ V.powersetCard k := by
  obtain ⟨he', hec⟩ := mem_powersetCard.mp he
  obtain ⟨ht', htc⟩ := mem_powersetCard.mp ht
  refine mem_powersetCard.mpr ⟨union_subset (ht'.trans sdiff_subset) he', ?_⟩
  rw [card_union_of_disjoint (disjoint_of_subset_left ht' disjoint_sdiff_self_left)]
  omega

theorem splits_sum (V : Finset ℕ) (hs : s ≤ k) (weight : Finset ℕ → ℕ) :
    (∑ removed ∈ V.powersetCard (k - s), ∑ chosen ∈ (V \ removed).powersetCard s,
      weight (chosen ∪ removed)) = k.choose s * ∑ sel ∈ V.powersetCard k, weight sel := by
  have hf (removed) (hr : removed ∈ V.powersetCard (k - s)) :
      (∑ chosen ∈ (V \ removed).powersetCard s, weight (chosen ∪ removed)) =
        ∑ sel ∈ V.powersetCard k, if removed ⊆ sel then weight sel else 0 := by
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hr
    have hinj : Set.InjOn (· ∪ removed) ↑((V \ removed).powersetCard s) := by
      intro left hl right hright heq
      have hd (set) (hm : set ∈ (V \ removed).powersetCard s) : Disjoint set removed :=
        disjoint_of_subset_left (mem_powersetCard.mp hm).1 disjoint_sdiff_self_left
      change left ∪ removed = right ∪ removed at heq
      rw [← union_sdiff_cancel_right (hd left hl), heq, union_sdiff_cancel_right (hd right hright)]
    rw [← sum_filter, filter_powersetCard_subset removed V k hsub (by omega),
      show k - removed.card = s by omega, sum_image hinj]
  rw [sum_congr rfl hf, sum_comm, mul_sum]
  apply sum_congr rfl
  intro sel hsel
  have heq : ((V.powersetCard (k - s)).filter fun removed => removed ⊆ sel) =
      sel.powersetCard (k - s) := by
    ext removed
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun hh => ⟨hh.2, hh.1.2⟩, fun hh => ⟨⟨hh.1.trans (mem_powersetCard.mp hsel).1,
      hh.2⟩, hh.1⟩⟩
  rw [← sum_filter, heq, sum_const, smul_eq_mul, card_powersetCard,
    (mem_powersetCard.mp hsel).2, Nat.choose_symm hs]

theorem reliable_selection (samples : Finset (Finset ℕ)) (ok : Finset ℕ → Finset ℕ → Prop)
    (hs : s ≤ k) (hk : k ≤ V.card)
    (hbad : ∀ removed ∈ V.powersetCard (k - s), ∀ test ∈ samples,
      4 * (((V \ removed).powersetCard s).filter (fun chosen => ¬ok (chosen ∪ removed) test)).card ≤
        ((V \ removed).powersetCard s).card) :
    ∃ sel ∈ V.powersetCard k, 3 * samples.card ≤ 4 * (samples.filter (ok sel)).card := by
  let failures := fun sel => 4 * (samples.filter (fun test => ¬ok sel test)).card
  have hfixed (removed) (hr : removed ∈ V.powersetCard (k - s)) :
      (∑ chosen ∈ (V \ removed).powersetCard s, failures (chosen ∪ removed)) ≤
        ∑ _chosen ∈ (V \ removed).powersetCard s, samples.card := by
    have hsum := sum_le_sum (s := samples) (hbad removed hr)
    simp only [card_filter, ← mul_sum] at hsum
    unfold failures
    simp only [card_filter, ← mul_sum]
    rw [sum_comm, sum_const, smul_eq_mul, mul_comm (samples.card)] at hsum
    rw [sum_const, smul_eq_mul]
    exact hsum
  have hall := sum_le_sum (s := V.powersetCard (k - s)) hfixed
  rw [splits_sum V hs failures, splits_sum V hs (fun _ => samples.card)] at hall
  have hle := le_of_mul_le_mul_left hall (Nat.choose_pos hs)
  by_contra! hno
  apply hle.not_gt
  apply sum_lt_sum_of_nonempty (card_pos.mp (by rw [card_powersetCard]; exact Nat.choose_pos hk))
  intro sel hsel
  have heq := card_filter_add_card_filter_not (s := samples) (ok sel)
  have := hno sel hsel
  unfold failures
  omega

theorem factors_product (hm : 0 < M) (heq : M = P * ∏ num ∈ C ∪ S, num)
    (hp : ∀ num ∈ C ∪ S, Nat.Coprime num P)
    (hc : (↑(C ∪ S) : Set ℕ).Pairwise Nat.Coprime) : Factors M P (C ∪ S) := by
  have hd (row) (hr : row ∈ C ∪ S) : row ∣ M := by
    rw [heq]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun num => num) hr) _
  refine ⟨hm, heq.symm ▸ dvd_mul_right _ _, hd, ?_, fun row hr => (hp row hr).symm, hc⟩
  intro row hr
  have hpos := Nat.pos_of_dvd_of_pos (hd row hr) hm
  have hrow : M = (P * ∏ num ∈ (C ∪ S).erase row, num) * row := by
    rw [heq, mul_assoc, prod_erase_mul _ (fun num => num) hr]
  rw [hrow, Nat.mul_div_cancel _ hpos]
  apply Nat.Coprime.symm
  apply Nat.Coprime.mul_right (hp row hr)
  exact Nat.coprime_prod_right_iff.mpr fun num hnum => hc hr (mem_erase.mp hnum).2
    (mem_erase.mp hnum).1.symm

def column (C V : Finset ℕ) (row : ℕ) : ℤ :=
  -(∏ num ∈ C.erase row, (num : ℤ)) * ∏ num ∈ V, (num : ℤ)

theorem column_mod {row : ℕ} (hr : row ∈ C) (hp : 0 < row) (hsub : S ⊆ V)
    (heq : M = P * (∏ num ∈ C, num) * ∏ num ∈ S, num)
    (hc : Nat.Coprime (M / row) row) (diff : ℕ) (shift : ℤ) :
    (diff : ℤ) * (∏ num ∈ V \ S, (num : ℤ)) ≡
      column C V row * (-(diff : ℤ) * invPart M row * P - shift * row) [ZMOD (row : ℤ)] := by
  have hdiv : M / row = P * (∏ num ∈ C.erase row, num) * ∏ num ∈ S, num := by
    have hh : M = (P * (∏ num ∈ C.erase row, num) * ∏ num ∈ S, num) * row := by
      rw [heq, ← prod_erase_mul C (fun num => num) hr]
      ring
    rw [hh, Nat.mul_div_cancel _ hp]
  have hinv : ((M / row : ℕ) : ℤ) * invPart M row ≡ 1 [ZMOD (row : ℤ)] := inv_mul hc
  rw [hdiv] at hinv
  push_cast at hinv
  have hzero : shift * row ≡ 0 [ZMOD (row : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  symm
  apply Int.ModEq.trans ((Int.ModEq.refl _ |>.sub hzero).mul_left (column C V row))
  unfold column
  rw [sub_zero, ← prod_sdiff (f := fun num : ℕ => (num : ℤ)) hsub]
  convert hinv.mul_left ((diff : ℤ) * ∏ num ∈ V \ S, (num : ℤ)) using 1 <;> ring

theorem phase_close {row diff : ℕ} {left right shift : ℤ} (hp : 0 < row)
    (he : (diff : ℤ) = left - right)
    (hh : |phase M left row * P - phase M right row * P - shift| < (J : ℝ)⁻¹)
    (hj : 1 / (J : ℝ) ≤ (m : ℝ) ^ ((-1 : ℝ) + 1 / 20000)) :
    |((-(diff : ℤ) * invPart M row * P - shift * row : ℤ) : ℝ)| ≤
      (row : ℝ) * (m : ℝ) ^ ((-1 : ℝ) + 1 / 20000) := by
  have hp' : (0 : ℝ) < row := by exact_mod_cast hp
  have hval : ((-(diff : ℤ) * invPart M row * P - shift * row : ℤ) : ℝ) =
      row * (phase M left row * P - phase M right row * P - shift) := by
    rw [he]
    unfold phase
    push_cast
    field_simp
    ring
  rw [hval, abs_mul, abs_of_pos hp']
  rw [one_div] at hj
  exact mul_le_mul_of_nonneg_left (hh.le.trans hj) hp'.le

theorem collision_of_failure (hf : Factors M P (C ∪ S)) (hsub : S ⊆ V)
    (heq : M = P * (∏ num ∈ C, num) * ∏ num ∈ S, num) (hrem : U \ T = V \ S)
    (hq : Q ⊆ sample) (hsm : sample ⊆ C) (hlim : 2 * F ≤ L)
    (hj : 1 / (J : ℝ) ≤ (m : ℝ) ^ ((-1 : ℝ) + 1 / 20000))
    (hno : ¬Separated M P J F sample) : Collision m L Q U (column C V) T := by
  unfold Separated at hno
  push Not at hno
  obtain ⟨left, hl, right, hr, hclose, hne⟩ := hno
  have hor : ∃ diff : ℕ, 1 ≤ diff ∧ diff ≤ L ∧ ∃ left' right' : ℤ,
      (diff : ℤ) = left' - right' ∧ ∀ row ∈ sample, ∃ shift : ℤ,
        |phase M left' row * P - phase M right' row * P - shift| < (J : ℝ)⁻¹ := by
    obtain ⟨hl1, hl2⟩ := mem_Icc.mp (mem_erase.mp hl).2
    obtain ⟨hr1, hr2⟩ := mem_Icc.mp (mem_erase.mp hr).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(right - left).toNat, by omega, by omega, right, left, by omega, ?_⟩
      intro row hm
      obtain ⟨shift, hh⟩ := hclose row hm
      refine ⟨-shift, ?_⟩
      rw [Int.cast_neg, show phase M right row * P - phase M left row * P - -(shift : ℝ) =
        -(phase M left row * P - phase M right row * P - shift) by ring, abs_neg]
      exact hh
    · exact ⟨(left - right).toNat, by omega, by omega, left, right, by omega, hclose⟩
  obtain ⟨diff, hd, hl', first, second, he, hh⟩ := hor
  refine ⟨diff, hd, hl', ?_⟩
  intro row hm
  have hc := hsm (hq hm)
  have hu' : row ∈ C ∪ S := mem_union_left _ hc
  have hp := Nat.pos_of_dvd_of_pos (hf.dvd row hu') hf.pos
  obtain ⟨shift, ht⟩ := hh row (hq hm)
  refine ⟨-(diff : ℤ) * invPart M row * P - shift * row, ?_, phase_close hp he ht hj⟩
  rw [hrem]
  exact column_mod hc hp hsub heq (hf.cop row hu') diff shift

abbrev Ready (u : ℕ → ℕ) (A : ℕ) (β η ρ τ ξ : ℝ) (cut n h k m : ℕ) :=
  Parameters u A β η ρ τ ξ cut n h (offsets u cut h).card (core u h n).card k m

theorem rows_strong (hu : GoodSeq u) (hm : n ≤ 40 * m)
    (hs : sample ∈ (core u h n).powersetCard m) : m ≤ 4 * (rows u n sample).card := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
  have hbad : (sample.filter (fun val => ¬u (n / 100) ≤ val)) ⊆ (range (n / 100)).image u := by
    intro val hv
    obtain ⟨hm', hlt⟩ := mem_filter.mp hv
    obtain ⟨idx, _, _, rfl⟩ := core_member (hsub hm')
    exact mem_image.mpr ⟨idx, mem_range.mpr (hu.2.1.lt_iff_lt.mp (lt_of_not_ge hlt)), rfl⟩
  have hle := card_le_card hbad
  rw [card_image_of_injective _ hu.2.1.injective, card_range] at hle
  have heq := card_filter_add_card_filter_not (s := sample) (fun val => u (n / 100) ≤ val)
  have hh : m ≤ (rows u n sample).card + n / 100 := by unfold rows; omega
  omega

variable (params : Ready u A β η ρ τ ξ cut n h k m)

include params in
theorem selected_factors (hs : S ∈ (pool u ρ n).powersetCard k) :
    Factors (modulus u cut h n S) (prefixProd u cut) (core u h n ∪ S) := by
  have hsub := (mem_powersetCard.mp hs).1
  have hdis := params.separate.mono_right hsub
  have hu' : core u h n ∪ S ⊆ core u h n ∪ pool u ρ n := union_subset_union_right hsub
  apply factors_product (Nat.zero_lt_of_lt (params.moduli S hs).larger)
  · rw [prod_union hdis, ← mul_assoc]
    rfl
  · exact fun num hm => params.coprime_base num (hu' hm)
  · exact fun _ hl _ hr hne => params.coprime (hu' hl) (hu' hr) hne

include params in
theorem block_specialize (hu : GoodSeq u) (hs : 4 * s ≤ m) (hblock : BlockAt (2 * A) m s β ξ)
    (he : E ∈ (pool u ρ n).powersetCard (k - s)) (hsm : sample ∈ (core u h n).powersetCard m)
    (slope : ℕ → ℤ) :
    let rest := pool u ρ n \ E
    let bad := Collision m (cutoff τ n) (rows u n sample) rest slope
    4 * ((rest.powersetCard s).filter bad).card ≤ (rest.powersetCard s).card := by
  let rest := pool u ρ n \ E
  let filtered := rows u n sample
  let bad := Collision m (cutoff τ n) filtered rest slope
  have rb := params.samples sample hsm
  have hsub : rest ⊆ pool u ρ n := sdiff_subset
  have hboth : filtered ∪ rest ⊆ rows u n sample ∪ pool u ρ n := union_subset_union_right hsub
  have hstrong : n ≤ 40 * m := by exact_mod_cast params.sizes.m_large
  have hmp : 0 < m := by have := params.large; omega
  have hpos (num) (hm : num ∈ filtered ∪ rest) : 0 < num := by
    have hpos' : (0 : ℝ) < (m : ℝ) ^ alpha u n m := by positivity
    exact_mod_cast hpos'.trans_le (rb.size num (hboth hm)).1
  have hsize (num) (hm : num ∈ rows u n sample ∪ pool u ρ n) :
      (m : ℝ) ^ alpha u n m ≤ (num : ℝ) ∧ (num : ℝ) ≤ (m : ℝ) ^ (2 * A) := by
    rw [← Real.rpow_natCast]
    push_cast
    exact rb.size num hm
  have hb : (((rest.powersetCard s).filter bad).card : ℝ) / ((rest.powersetCard s).card : ℝ) ≤ 1 / 4 := by
    apply hblock filtered rest (alpha u n m) slope (cutoff τ n) (rb.separate.mono_right hsub) hpos
      (fun _ hl _ hr hne => rb.coprime (hboth hl) (hboth hr) hne) (rows_strong hu hstrong hsm)
      rb.card_upper (params.remainder s (by omega) E he) rb.alpha_lower
    · push_cast
      exact rb.alpha_upper
    · exact fun num hm => hsize num (mem_union_left _ hm)
    · exact fun num hm => ⟨(hsize num (mem_union_right _ (hsub hm))).1,
        (hsize num (mem_union_right _ (hsub hm))).2, rb.height num (hsub hm)⟩
    · exact params.cutoff_bound
  have hsk : s ≤ k := by have := params.sizes.k_lo; have := params.sizes.m_hi; omega
  have hrest : s ≤ rest.card := by
    have := params.pool_large
    have he' := mem_powersetCard.mp he
    unfold rest
    rw [card_sdiff_of_subset he'.1, he'.2]
    omega
  have hcard : 0 < (rest.powersetCard s).card := by rw [card_powersetCard]; exact Nat.choose_pos hrest
  have hb' := (div_le_iff₀ (by exact_mod_cast hcard : (0 : ℝ) < (rest.powersetCard s).card)).mp hb
  have hnat : 4 * ((rest.powersetCard s).filter bad).card ≤ (rest.powersetCard s).card := by
    have hreal : (4 : ℝ) * ((rest.powersetCard s).filter bad).card ≤ (rest.powersetCard s).card := by
      linarith
    exact_mod_cast hreal
  exact hnat

def reliable (u : ℕ → ℕ) (cut h n : ℕ) (sel : Finset ℕ) :=
  Separated (modulus u cut h n sel) (prefixProd u cut) (resolution n) (frequency u cut h n sel)

include params in
theorem choose_reliable (hu : GoodSeq u) (hs : 4 * s ≤ m) (hblock : BlockAt (2 * A) m s β ξ) :
    ∃ sel ∈ (pool u ρ n).powersetCard k,
      3 * ((core u h n).powersetCard m).card ≤
        4 * (((core u h n).powersetCard m).filter (reliable u cut h n sel)).card := by
  have hsk : s ≤ k := by have := params.sizes.k_lo; have := params.sizes.m_hi; omega
  apply reliable_selection _ _ hsk params.pool_large
  intro removed hr test ht
  refine le_trans (Nat.mul_le_mul_left 4 (card_le_card ?_))
    (block_specialize params hu hs hblock hr ht (column (core u h n) (pool u ρ n)))
  intro chosen hc
  obtain ⟨hchosen, hno⟩ := mem_filter.mp hc
  have hsel := merged_mem hsk hr hchosen
  refine mem_filter.mpr ⟨hchosen, ?_⟩
  have hrem : (pool u ρ n \ removed) \ chosen = pool u ρ n \ (chosen ∪ removed) := by
    ext num
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hrows : rows u n test ⊆ test := filter_subset _ _
  exact collision_of_failure (selected_factors params hsel) (mem_powersetCard.mp hsel).1 rfl hrem
    hrows (mem_powersetCard.mp ht).1 (params.moduli _ hsel).limit params.resolution_le hno

theorem cover_all {g tot : ℕ} (lay : Layout (core u h n) S (offsets u cut h) (prefixProd u cut) g n tot)
    (hf : Factors M (prefixProd u cut) (core u h n ∪ S)) (hdis : Disjoint (core u h n) S)
    (hsub : S ⊆ pool u ρ n) (out : lay.Outcome) :
    ∀ val ∈ Icc 1 h, ∃ idx, u idx ∣ lay.start M out + val := by
  intro val hv
  by_cases hfree : ∀ idx < cut, ¬u idx ∣ val
  · obtain ⟨row, hr, hd⟩ := lay.start_hit hf hdis out (mem_filter.mpr ⟨hv, hfree⟩)
    rcases mem_union.mp hr with hm | hm
    · obtain ⟨idx, _, _, rfl⟩ := core_member hm
      exact ⟨idx, hd⟩
    · obtain ⟨idx, _, _, rfl⟩ := pool_member (hsub hm)
      exact ⟨idx, hd⟩
  push Not at hfree
  obtain ⟨idx, hi, hd⟩ := hfree
  have hpre : u idx ∣ prefixProd u cut := dvd_prod_of_mem u (mem_range.mpr hi)
  exact ⟨idx, dvd_add (hpre.trans (lay.start_base hf out)) hd⟩

set_option maxHeartbeats 700000 in
theorem covered_at_scale (hu : GoodSeq u) (heq : η = eta A β)
    (setup : Ready u A β η ρ (tau A η) ξ cut n h k m)
    (budget : Budget A η (residues u cut).card n)
    (hs : 4 * s ≤ m) (hblock : BlockAt (2 * A) m s β ξ) :
    ∃ start : ℕ, 1 ≤ start ∧ start < prefixProd u n ∧
      ∀ val ∈ Icc 1 h, ∃ idx, u idx ∣ start + val := by
  obtain ⟨sel, hsel, hrel⟩ := choose_reliable setup hu hs hblock
  have hf := selected_factors setup hsel
  have hsub := (mem_powersetCard.mp hsel).1
  have hdis := setup.separate.mono_right hsub
  have hmod := setup.moduli sel hsel
  have he := setup.rates_ok.eta_pos
  have hl := setup.rates_ok.eta_small
  have hg := groups_pos hu setup.cut_pos
  have ha : 0 < A := by have := setup.rates_ok.degree; omega
  have hn : 1 < n := by have := setup.large; omega
  have hlo : 94 * n ≤ 100 * (core u h n).card := by
    have hh : (94 : ℝ) * n ≤ 100 * (core u h n).card := by linarith [setup.sizes.count_lo]
    exact_mod_cast hh
  have hhi : 100 * (core u h n).card ≤ 95 * n := by
    have hh : (100 : ℝ) * (core u h n).card ≤ 95 * n := by linarith [setup.sizes.count_hi]
    exact_mod_cast hh
  have hcard := (mem_powersetCard.mp hsel).2.trans setup.sizes.k_eq
  obtain ⟨lay, hsize⟩ := make_layout hu setup.cut_pos rfl budget.scale budget.enough
    (spare_sizes budget he hl).1 hlo hhi setup.sizes.surplus hcard
  have hrows (row) (hr : row ∈ core u h n) : n ≤ row := by
    obtain ⟨idx, _, hrow, rfl⟩ := core_member hr
    rw [setup.window_eq] at hrow
    exact (window_bounds hu he n).1.trans hrow.le
  have hmp : 0 < m := by have := setup.sizes.m_lo; have := setup.large; omega
  have hm : 32 * m ≤ (core u h n).card := by have := setup.sizes.m_eq; omega
  have hcap := modulus_cap hu hn hl setup.flat setup.endpoint hmod.upper
  have hhalf : ((core u h n).powersetCard m).card ≤
      2 * (((core u h n).powersetCard m).filter (reliable u cut h n sel)).card := by omega
  have hsmall := lay.small_sum hf ha hg hn he hl heq budget (by omega) hlo hrows hsize hmp hm
    hmod.limit hcap hhalf
  let : Nonempty lay.Outcome := lay.outcome_nonempty hf
  have hw : 1 ≤ width u n := by have := setup.width_lower; omega
  have hp : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨out, hstart, hend⟩ := exists_in_interval_of_fourier_sum_lt (modulus u cut h n sel)
    (prefixProd u n) (n ^ 2) (width u n) (frequency u cut h n sel) (lay.start (modulus u cut h n sel))
    hw hp setup.width_upper hmod.larger.le hmod.short hmod.covered hsmall
  rw [Nat.mod_eq_of_lt (lay.start_lt hf.pos out)] at hstart hend
  exact ⟨_, hstart, hend, cover_all lay hf hdis hsub out⟩

theorem covered_many (hu : GoodSeq u) (hA : 2 ≤ A) (hb : 0 < β) (hc : 1 ≤ cut)
    (hscales : ∀ start : ℕ, ∃ num ≥ start, AtScale u A β cut num)
    (hblock : ∀ growth : ℝ, 0 < growth → ∃ minSize : ℕ, ∀ size ≥ minSize,
      ∃ slots : ℕ, 4 * slots ≤ size ∧ BlockAt (2 * A) size slots β growth) :
    ∀ lower : ℕ, ∃ num ≥ lower, ∃ start len : ℕ,
      1 ≤ start ∧ start < prefixProd u num ∧
      (1 + eta A β) * (num : ℝ) * (densityProd u)⁻¹ ≤ (len : ℝ) ∧
      ∀ val ∈ Icc 1 len, ∃ idx, u idx ∣ start + val := by
  let loss := eta A β
  let growth := rho A loss
  have hr := rates hA hb
  obtain ⟨minSize, hstep⟩ := hblock (growth / 2) hr.xi_pos
  obtain ⟨threshold, hbudget⟩ := eventually_atTop.mp
    (budget_eventually (by omega : 0 < A) hr.eta_pos (groups_pos hu hc))
  intro lower
  obtain ⟨num, hnum, hscale⟩ := hscales (max lower (max threshold (40 * minSize)))
  let len := window u loss num
  let count := (core u len num).card
  let amount := (offsets u cut len).card - count + spare loss num
  have setup : Ready u A β loss growth (tau A loss) (growth / 2) cut num len amount (count / 32) := hscale
  have hlarge : minSize ≤ count / 32 := by have := setup.sizes.m_lo; omega
  obtain ⟨slots, hs, hgood⟩ := hstep (count / 32) hlarge
  obtain ⟨start, hstart, hend, hcover⟩ := covered_at_scale hu rfl setup (hbudget num (by omega)) hs hgood
  refine ⟨num, by omega, start, len, hstart, hend, ?_, hcover⟩
  rw [← div_eq_mul_inv]
  exact Nat.le_ceil _

end TrackOne

theorem no_polynomial_good (hblock : BlockEstimate) :
    ¬ ∃ u : ℕ → ℕ, GoodSeq u ∧ ∃ d : ℕ, ∃ C > (0 : ℝ),
      ∀ᶠ n : ℕ in Filter.atTop, (u n : ℝ) ≤ C * (n : ℝ) ^ d := by
  rintro ⟨u, hu, degree, coeff, hc, hp⟩
  have hd := (Scale.polynomial_bound hu hp).1
  have ha : 2 ≤ degree + 1 := by omega
  obtain ⟨β, hb, hbound⟩ := hblock (2 * (degree + 1)) (by omega) (1 / 4) (by norm_num)
  obtain ⟨cut, hcut, _, hscales⟩ := Scale.master_parameters hu hc hp hb
  exact not_good_of_covered_intervals hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1
    ⟨Scale.eta (degree + 1) β, (Scale.rates ha hb).eta_pos,
      TrackOne.covered_many hu ha hb hcut hscales hbound⟩ hu

end

end Conjectures.Erdos.P1101
