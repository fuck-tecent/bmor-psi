import Mathlib
import Conjectures.Erdos.P892V2.Part1
import Conjectures.Erdos.P892V2.Part2

namespace Erdos892

open Finset

section Compactness

lemma sorted_finite_approx {b : ℕ → ℕ} (hb : StrictMono b) (hpos : ∀ n, 0 < b n)
    (hgcd : NoNontrivialGcd b) (N : ℕ) :
    ∃ aN : Fin N → ℕ,
      StrictMono aN ∧
      (∀ k : Fin N, 2 ≤ aN k ∧ aN k ≤ 16384 * b k.1) ∧
      ∀ i j : Fin N, i ≠ j → ¬ aN i ∣ aN j := by
  classical
  let BN : Finset ℕ := (range N).image b
  have hBN_pos : ∀ x ∈ BN, 1 ≤ x := by
    intro x hx; obtain ⟨n, _, rfl⟩ := mem_image.mp hx; exact hpos n
  have hBN_gcd : ∀ x ∈ BN, ∀ y ∈ BN, ¬ x ∣ y → ¬ y ∣ x → Nat.gcd x y ∉ BN := by
    intro x hx y hy hxy hyx hg
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    obtain ⟨k, _, heq⟩ := mem_image.mp hg
    exact hgcd i j k hxy hyx heq.symm
  obtain ⟨φ, hφ_bd, hφ_prim⟩ := finite_meet_free_to_primitive BN hBN_pos hBN_gcd
  have hφ_inj : Function.Injective φ := fun x y h ↦ hφ_prim x y (h ▸ dvd_rfl)
  let AN : Finset ℕ := BN.attach.image φ
  have hAN_card : AN.card = N := by
    rw [card_image_of_injective _ hφ_inj, card_attach, card_image_of_injective _ hb.injective,
      card_range]
  let aN : Fin N ↪o ℕ := AN.orderEmbOfFin hAN_card
  refine ⟨aN, aN.strictMono, fun k ↦ ?_, fun i j hne hdvd ↦ ?_⟩
  · have hmem : aN k ∈ AN := orderEmbOfFin_mem AN hAN_card k
    obtain ⟨x, _, hx_eq⟩ := mem_image.mp hmem
    refine ⟨hx_eq ▸ (hφ_bd x).1, ?_⟩
    by_contra! hgt
    let f : ℕ → ℕ := fun r ↦
      if hr : r < N then φ ⟨b r, mem_image_of_mem b (mem_range.mpr hr)⟩ else 0
    let L : Finset ℕ := (range (k.1 + 1)).image f
    have hL_inj : Set.InjOn f (range (k.1 + 1) : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < N := by have := mem_range.mp (mem_coe.mp hr₁); omega
      have h2 : r₂ < N := by have := mem_range.mp (mem_coe.mp hr₂); omega
      simp only [f, dif_pos h1, dif_pos h2] at heq
      exact hb.injective (congr_arg Subtype.val (hφ_inj heq))
    have hL_card : L.card = k.1 + 1 := by rw [card_image_of_injOn hL_inj, card_range]
    let AN_le : Finset ℕ := AN.filter fun z ↦ z ≤ 16384 * b k.1
    have hL_sub : L ⊆ AN_le := by
      intro z hz
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
      have hrk : r ≤ k.1 := Nat.le_of_lt_succ (mem_range.mp hr)
      have hrN : r < N := lt_of_le_of_lt hrk k.2
      simp only [f, dif_pos hrN]
      refine mem_filter.mpr ⟨mem_image_of_mem φ (mem_attach _ _), ?_⟩
      exact ((hφ_bd _).2).trans (Nat.mul_le_mul_left 16384 (hb.monotone hrk))
    have hAN_le_card : AN_le.card ≤ k.1 := by
      let low : Finset (Fin N) := univ.filter fun s : Fin N ↦ s < k
      have hsub : AN_le ⊆ low.image aN := by
        intro z hz
        obtain ⟨hzA, hzle⟩ := mem_filter.mp hz
        have hzr : z ∈ Set.range aN := by rw [range_orderEmbOfFin]; exact mem_coe.mpr hzA
        obtain ⟨s, rfl⟩ := hzr
        have hslt : s < k := aN.strictMono.lt_iff_lt.mp (lt_of_le_of_lt hzle hgt)
        exact mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, hslt⟩, rfl⟩
      have hlow_card : low.card = k.1 := by
        have : low.card = (range k.1).card :=
          card_nbij' (fun s ↦ s.1) (fun r ↦ if hr : r < N then ⟨r, hr⟩ else k)
            (fun s hs ↦ mem_coe.mpr (mem_range.mpr (mem_filter.mp (mem_coe.mp hs)).2))
            (fun r hr ↦ by
              have hrk : r < k.1 := mem_range.mp (mem_coe.mp hr)
              have hrN : r < N := lt_trans hrk k.2
              simp only [dif_pos hrN]
              exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hrk⟩))
            (fun s _ ↦ by simp [s.2])
            (fun r hr ↦ by
              have hrN : r < N := lt_trans (mem_range.mp (mem_coe.mp hr)) k.2
              simp [dif_pos hrN])
        rwa [card_range] at this
      exact (card_le_card hsub).trans (card_image_le.trans hlow_card.le)
    have := hL_card ▸ card_le_card hL_sub
    omega
  · obtain ⟨x, _, hx⟩ := mem_image.mp (orderEmbOfFin_mem AN hAN_card i)
    obtain ⟨y, _, hy⟩ := mem_image.mp (orderEmbOfFin_mem AN hAN_card j)
    rw [← hx, ← hy] at hdvd
    have hxy : x = y := hφ_prim x y hdvd
    exact hne (aN.injective (by rw [← hx, ← hy, hxy]))

lemma exists_infinite_fiber {S : Set ℕ} (hS : S.Infinite) {J : Finset ℕ}
    (g : ℕ → ℕ) (hmap : ∀ N ∈ S, g N ∈ J) :
    ∃ y ∈ J, ({N ∈ S | g N = y}).Infinite := by
  by_contra! hfin
  have hcov : S ⊆ ⋃ y ∈ (J : Set ℕ), {N ∈ S | g N = y} := fun N hN ↦
    Set.mem_iUnion₂.mpr ⟨g N, mem_coe.mpr (hmap N hN), hN, rfl⟩
  have hU_fin : (⋃ y ∈ (J : Set ℕ), {N ∈ S | g N = y}).Finite :=
    J.finite_toSet.biUnion fun y hy ↦ hfin y (mem_coe.mp hy)
  exact hS (hU_fin.subset hcov)

end Compactness

theorem erdos_892_part2_uniform :
    ∀ b : ℕ → ℕ, StrictMono b → (∀ n, 0 < b n) → NoNontrivialGcd b →
      ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 1 < a n) ∧ (∀ i j, i ≠ j → ¬ a i ∣ a j) ∧
        ∀ n, a n ≤ 16384 * b n := by
  intro b hb hpos hgcd
  choose aN haN_mono haN_bd haN_prim using sorted_finite_approx hb hpos hgcd
  let g (k N : ℕ) : ℕ := if h : k < N then aN N ⟨k, h⟩ else 0
  let step (k : ℕ) (Sk : {S : Set ℕ // S.Infinite}) : ℕ × {S : Set ℕ // S.Infinite} :=
    let S' : Set ℕ := Sk.1 \ Set.Iic k
    have hS' : S'.Infinite := Sk.2.sdiff (Set.finite_Iic k)
    have hmap : ∀ N ∈ S', g k N ∈ Icc 2 (16384 * b k) := by
      intro N hN
      have hkN : k < N := Nat.lt_of_not_ge hN.2
      simp only [g, dif_pos hkN]
      exact mem_Icc.mpr (haN_bd N ⟨k, hkN⟩)
    have hex := exists_infinite_fiber hS' (g k) hmap
    let y : ℕ := Classical.choose hex
    have hy := Classical.choose_spec hex
    (y, ⟨{N ∈ S' | g k N = y}, hy.2⟩)
  let seqS : ℕ → {S : Set ℕ // S.Infinite} := fun k ↦
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun j Sj ↦ (step j Sj).2) k
  let a : ℕ → ℕ := fun k ↦ (step k (seqS k)).1
  have hstep_spec (k : ℕ) :
      a k ∈ Icc 2 (16384 * b k) ∧
      (seqS (k + 1)).1 ⊆ (seqS k).1 ∧
      ∀ N ∈ (seqS (k + 1)).1, ∃ hkN : k < N, aN N ⟨k, hkN⟩ = a k := by
    have hS' : ((seqS k).1 \ Set.Iic k).Infinite := (seqS k).2.sdiff (Set.finite_Iic k)
    have hmap : ∀ N ∈ (seqS k).1 \ Set.Iic k, g k N ∈ Icc 2 (16384 * b k) := by
      intro N hN
      have hkN : k < N := Nat.lt_of_not_ge hN.2
      simp only [g, dif_pos hkN]
      exact mem_Icc.mpr (haN_bd N ⟨k, hkN⟩)
    have hy := Classical.choose_spec (exists_infinite_fiber hS' (g k) hmap)
    refine ⟨hy.1, fun N hN ↦ hN.1.1, fun N hN ↦ ?_⟩
    have hkN : k < N := Nat.lt_of_not_ge hN.1.2
    refine ⟨hkN, ?_⟩
    have hgeq : g k N = a k := hN.2
    simpa only [g, dif_pos hkN] using hgeq
  have hS_mono {k m : ℕ} (hkm : k ≤ m) : (seqS m).1 ⊆ (seqS k).1 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    induction d with
    | zero => exact Set.Subset.rfl
    | succ r ih => exact (hstep_spec (k + r)).2.1.trans ih
  have hagrees {k m N : ℕ} (hkm : k ≤ m) (hN : N ∈ (seqS (m + 1)).1) :
      ∃ hkN : k < N, aN N ⟨k, hkN⟩ = a k :=
    (hstep_spec k).2.2 N (hS_mono (Nat.succ_le_succ hkm) hN)
  refine ⟨a, ?_, fun n ↦ ?_, fun i j hne ↦ ?_, fun n ↦ (mem_Icc.mp (hstep_spec n).1).2⟩
  · intro i j hij
    obtain ⟨N, hN⟩ := (seqS (j + 1)).2.nonempty
    obtain ⟨hiN, hai⟩ := hagrees hij.le hN
    obtain ⟨hjN, haj⟩ := hagrees le_rfl hN
    rw [← hai, ← haj]
    exact haN_mono N hij
  · have := (mem_Icc.mp (hstep_spec n).1).1; omega
  · obtain ⟨N, hN⟩ := (seqS (max i j + 1)).2.nonempty
    obtain ⟨hiN, hai⟩ := hagrees (le_max_left i j) hN
    obtain ⟨hjN, haj⟩ := hagrees (le_max_right i j) hN
    rw [← hai, ← haj]
    exact haN_prim N ⟨i, hiN⟩ ⟨j, hjN⟩ (fun h ↦ hne (congr_arg Fin.val h))

theorem erdos_892.parts.ii :
    ∀ b : ℕ → ℕ, StrictMono b → (∀ n, 0 < b n) → NoGcdSolution b → HasPrimitiveBelow b := by
  intro b hb hpos hgcd
  obtain ⟨a, hmono, hgt1, hprim, hle⟩ := erdos_892_part2_uniform b hb hpos hgcd
  refine ⟨a, ⟨hmono, fun n ↦ lt_trans Nat.zero_lt_one (hgt1 n), hprim⟩, 16385, fun n ↦ ?_⟩
  have hbn : 0 < b n := hpos n
  have hle_n : a n ≤ 16384 * b n := hle n
  omega

theorem erdos_892_part2 : Erdos892Part2 := by
  intro b hb hpos hgcd
  obtain ⟨a, hmono, hgt1, hprim, hle⟩ := erdos_892_part2_uniform b hb hpos hgcd
  exact ⟨a, ⟨hmono, fun n ↦ lt_trans Nat.zero_lt_one (hgt1 n), hprim⟩,
    16384, by decide, hle⟩

theorem erdos_892_part2_real :
    ∀ b : ℕ → ℕ, StrictMono b → (∀ n, 0 < b n) → NoNontrivialGcd b →
      ∃ a : ℕ → ℕ, IsPrimitiveSeq a ∧ ∃ C : ℝ, 0 < C ∧ ∀ n, (a n : ℝ) ≤ C * (b n : ℝ) := by
  intro b hb hpos hgcd
  obtain ⟨a, hmono, hgt1, hprim, hle⟩ := erdos_892_part2_uniform b hb hpos hgcd
  refine ⟨a, ⟨hmono, fun n ↦ lt_trans Nat.zero_lt_one (hgt1 n), hprim⟩,
    16384, by norm_num, fun n ↦ ?_⟩
  exact_mod_cast hle n

theorem noNontrivialGcd_iff_pairwise_ne {b : ℕ → ℕ} (hb : StrictMono b) :
    NoNontrivialGcd b ↔ ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Nat.gcd (b i) (b j) ≠ b k := by
  refine ⟨fun h i j k hij hik hjk heq ↦ ?_, fun h i j k h1 h2 heq ↦ ?_⟩
  · have hnd1 : ¬ b i ∣ b j := fun hd ↦ hik (hb.injective ((Nat.gcd_eq_left hd).symm.trans heq))
    have hnd2 : ¬ b j ∣ b i := fun hd ↦ hjk (hb.injective ((Nat.gcd_eq_right hd).symm.trans heq))
    exact h i j k hnd1 hnd2 heq
  · have hij : i ≠ j := fun e ↦ h1 (e ▸ dvd_rfl)
    have hik : i ≠ k := fun e ↦ h1 (e ▸ heq ▸ Nat.gcd_dvd_right _ _)
    have hjk : j ≠ k := fun e ↦ h2 (e ▸ heq ▸ Nat.gcd_dvd_left _ _)
    exact h i j k hij hik hjk heq

theorem noNontrivialGcd_iff_ordered {b : ℕ → ℕ} (hb : StrictMono b) (hpos : ∀ n, 0 < b n) :
    NoNontrivialGcd b ↔ ∀ k i j, k < i → i < j → Nat.gcd (b i) (b j) ≠ b k := by
  rw [noNontrivialGcd_iff_pairwise_ne hb]
  refine ⟨fun h k i j hki hij ↦ h i j k (Nat.ne_of_lt hij) (Nat.ne_of_gt hki)
    (Nat.ne_of_gt (lt_trans hki hij)), fun h i j k hij hik hjk heq ↦ ?_⟩
  have hlt_of_ne {m : ℕ} (hmk : m ≠ k) (hd : b k ∣ b m) : k < m :=
    hb.lt_iff_lt.mp (lt_of_le_of_ne (Nat.le_of_dvd (hpos m) hd) fun e ↦ hmk (hb.injective e.symm))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h k i j (hlt_of_ne hik (heq ▸ Nat.gcd_dvd_left _ _)) hlt heq
  · exact h k j i (hlt_of_ne hjk (heq ▸ Nat.gcd_dvd_right _ _)) hgt (Nat.gcd_comm (b j) (b i) ▸ heq)

theorem erdos_892_part2_quasi_primitive :
    ∀ b : ℕ → ℕ, StrictMono b → (∀ n, 0 < b n) →
      (∀ i j r, i ≠ j → i ≠ r → j ≠ r → Nat.gcd (b i) (b j) ≠ b r) →
      ∃ a : ℕ → ℕ, IsPrimitiveSeq a ∧ (∀ n, 1 < a n) ∧ ∀ n, a n ≤ 16384 * b n := by
  intro b hb hpos hqp
  obtain ⟨a, hmono, hgt1, hprim, hle⟩ :=
    erdos_892_part2_uniform b hb hpos ((noNontrivialGcd_iff_pairwise_ne hb).mpr hqp)
  exact ⟨a, ⟨hmono, fun n ↦ lt_trans Nat.zero_lt_one (hgt1 n), hprim⟩, hgt1, hle⟩

end Erdos892

theorem Conjectures.Erdos.P892V2 : (
letI := Classical.propDecidable;
let Primitive (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ ∀ i j : ℕ, i ≠ j → ¬ (a i ∣ a j);
∀ b : ℕ → ℕ, StrictMono b → (∀ n : ℕ, 1 ≤ b n) →
  (∀ i j k : ℕ, i ≠ j → k ≠ i → k ≠ j → ¬ (Nat.gcd (b i) (b j) = b k)) →
  ∃ a : ℕ → ℕ, Primitive a ∧ ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, a n ≤ C * b n
) := by
  dsimp only
  intro b hb hpos hgcd
  have hpos' : ∀ n : ℕ, 0 < b n := fun n => Nat.succ_le_iff.mp (hpos n)
  have hgcd' : ∀ i j r : ℕ, i ≠ j → i ≠ r → j ≠ r → Nat.gcd (b i) (b j) ≠ b r :=
    fun i j r hij hir hjr => hgcd i j r hij (Ne.symm hir) (Ne.symm hjr)
  obtain ⟨a, ha_prim, _, ha_le⟩ := Erdos892.erdos_892_part2_quasi_primitive b hb hpos' hgcd'
  exact ⟨a, ⟨ha_prim.1, ha_prim.2.2⟩, 16384, by decide, ha_le⟩
