import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSmallDHelperFI

/-!
# Type II Dispersion: Unified Modular Fejér Engine & Local Product Truncation

Provides the two shared pillars used by both `d = 1` (`TypeIIDispersionSmallDD1FI`) and
`1 < d ≤ D_pv` (`TypeIIDispersionSmallDFI`):
1. `abs_sum_gBoxAll_arch_fejer_zero_mean_le`: replaces `polarDispKernel` by `polarFejerKernel`,
   absorbs `∏_{p ∈ oddPrimesLe P₀ \ E} baseU p z₂` into `α` via `PrimeFactoredCoeff.mul_smooth`,
   factors `validWMod2 k 3 z₁ z₂` and `truncBaseGNEx P₀ H_gn E z₁ z₂` through `GMod (8 * 4^k * h * Q₁)`,
   and applies `norm_sum_gBoxAll_mod_zero_mean_le` + `sum_gMod_units_eq_zero_of_coprime_factor`.
2. Exact closed form of `localF0 P₀ z₁ z₂ p`, exact unitary-divisor truncation `prodTruncLocal`
   of `∏_{p ∈ S₂} localF2NonJac * ∏_{p ∈ S₀} localF0`, its `O(L^{-400})` error on `superGoodOffPos`,
   and its universal `≤ L * τ(|Δ|)^2` bound on all `gCross ≠ 0` pairs.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open GaussianInt

/-! ### Section 1: 2-Adic Modular Factor & Excluded-Prime `truncBaseGNEx` -/

/-- Modularized version of `(validWMod2 k 3 z₁ z₂).card` depending only on `z₁` and
`z₂ mod (8 * 4^k)`. -/
noncomputable def validWMod2Mod (k : ℕ) (z₁ : GaussianInt)
    (u₂ : ZMod (8 * 4 ^ k) × ZMod (8 * 4 ^ k)) : ℕ :=
  let M : ℕ := 4 ^ k * 2 ^ 3
  let Qk : ℤ := 8 * (4 ^ k : ℤ)
  (((Finset.range M) ×ˢ (Finset.range M)).filter (fun w =>
    ((w.1 % 4 = 1 ∧ w.2 % 4 = 0) ∨ (w.1 % 4 = 3 ∧ w.2 % 4 = 2)) ∧
    (((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) % Qk = (4 ^ k : ℤ)) ∧
    (((w.1 : ℤ) * (u₂.2.val : ℤ) + (w.2 : ℤ) * (u₂.1.val : ℤ)) % Qk = (4 ^ k : ℤ)))).card

lemma validWMod2Mod_eq_card (k : ℕ) (z₁ z₂ : GaussianInt) :
    validWMod2Mod k z₁ (gModNatToPair (8 * 4 ^ k)
      (GaussianChen.gModMk ((8 * 4 ^ k : ℕ) : GaussianInt) z₂)) =
    (validWMod2 k 3 z₁ z₂).card := by
  haveI : NeZero (8 * 4 ^ k) := ⟨by positivity⟩
  unfold validWMod2Mod validWMod2
  rw [gModNatToPair_gModMk]
  dsimp only
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  have hmod_val : ∀ a : ℤ, (((a : ZMod (8 * 4 ^ k)).val : ℤ)) % (8 * (4 ^ k : ℤ)) = a % (8 * (4 ^ k : ℤ)) := by
    intro a
    have h1 : (((a : ZMod (8 * 4 ^ k)).val : ℤ) : ZMod (8 * 4 ^ k)) = (a : ZMod (8 * 4 ^ k)) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hd : ((8 * 4 ^ k : ℕ) : ℤ) ∣ (((a : ZMod (8 * 4 ^ k)).val : ℤ) - a) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h1, sub_self]
    have hQ : ((8 * 4 ^ k : ℕ) : ℤ) = 8 * (4 ^ k : ℤ) := by push_cast; rfl
    rw [hQ] at hd
    exact (Int.modEq_iff_dvd.mpr hd).symm
  have heq : ((w.1 : ℤ) * (((z₂.im : ZMod (8 * 4 ^ k)).val : ℤ)) +
      (w.2 : ℤ) * (((z₂.re : ZMod (8 * 4 ^ k)).val : ℤ))) % (8 * (4 ^ k : ℤ)) =
      ((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) % (8 * (4 ^ k : ℤ)) := by
    rw [Int.add_emod, Int.mul_emod (w.1 : ℤ), Int.mul_emod (w.2 : ℤ),
        hmod_val z₂.im, hmod_val z₂.re, ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]
  rw [heq]

lemma validWMod2Mod_le (k : ℕ) {z₁ : GaussianInt} (hz₁_odd : Odd z₁.norm)
    (u₂ : ZMod (8 * 4 ^ k) × ZMod (8 * 4 ^ k)) :
    validWMod2Mod k z₁ u₂ ≤ 8 * 4 ^ k := by
  refine le_trans ?_ (card_validWMod2Single_le k hz₁_odd)
  unfold validWMod2Mod validWMod2Single
  refine Finset.card_le_card fun w hw => ?_
  rcases Finset.mem_filter.mp hw with ⟨hwR, h1, h2, _⟩
  exact Finset.mem_filter.mpr ⟨hwR, h1, h2⟩

/-- Excluded-prime truncation of `∏_{p ∈ oddPrimesLe P₀ \ E} baseGN p z₁ z₂` at `h ≤ H_gn`. -/
noncomputable def truncBaseGNEx (P₀ H_gn : ℕ) (E : Finset ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∑ h ∈ (Finset.Icc 1 H_gn).filter (fun h => Odd h ∧ Squarefree h ∧
      ∀ p ∈ h.primeFactors, p ∈ oddPrimesLe P₀ \ E),
    if (h : ℤ) ∣ z₁.norm ∧ (h : ℤ) ∣ z₂.norm then (-1 : ℝ) ^ h.primeFactors.card / (h : ℝ) ^ 2 else 0

lemma abs_prod_baseGN_ex_sub_trunc_le (P₀ H_gn : ℕ) (hH : 1 ≤ H_gn) (E : Finset ℕ) (z₁ z₂ : GaussianInt) :
    |(∏ p ∈ oddPrimesLe P₀ \ E, baseGN p z₁ z₂) - truncBaseGNEx P₀ H_gn E z₁ z₂| ≤ 1 / (H_gn : ℝ) := by
  set S_pr : Finset ℕ := oddPrimesLe P₀ \ E
  set U : Finset ℕ := S_pr.filter (fun p => (p : ℤ) ∣ z₁.norm ∧ (p : ℤ) ∣ z₂.norm)
  have hS_prime : ∀ p ∈ S_pr, p.Prime ∧ Odd p ∧ p ≤ P₀ := fun p hp =>
    mem_oddPrimesLe_iff.mp (Finset.mem_sdiff.mp hp).1
  have hU_prime : ∀ p ∈ U, p.Prime ∧ Odd p ∧ p ≤ P₀ := fun p hp =>
    hS_prime p (Finset.mem_filter.mp hp).1
  have hprod_eq : ∏ p ∈ S_pr, baseGN p z₁ z₂ =
      ∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card / (((∏ p ∈ S, p) : ℕ) : ℝ) ^ 2 := by
    have hsub : U ⊆ S_pr := Finset.filter_subset _ _
    rw [← Finset.prod_sdiff hsub]
    have h1 : ∏ p ∈ S_pr \ U, baseGN p z₁ z₂ = 1 :=
      Finset.prod_eq_one fun p hp => by
        unfold baseGN
        rw [if_neg fun h => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, h⟩)]
    have h2 : ∏ p ∈ U, baseGN p z₁ z₂ = ∏ p ∈ U, ((-1 / (p : ℝ) ^ 2) + 1) :=
      Finset.prod_congr rfl fun p hp => by
        unfold baseGN; rw [if_pos (Finset.mem_filter.mp hp).2]; ring
    rw [h1, one_mul, h2, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.prod_const_one, mul_one]
    have hrew : ∀ p ∈ S, (-1 / (p : ℝ) ^ 2 : ℝ) = (-1 : ℝ) * (1 / (p : ℝ) ^ 2) := fun _ _ => by ring
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow, ← Nat.cast_prod]
    ring
  have hpf_prod : ∀ S ⊆ U, (∏ p ∈ S, p).primeFactors = S := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      have hpp := (hU_prime p (hS (Finset.mem_insert_self p s))).1
      have hs_sub : s ⊆ U := Finset.Subset.trans (Finset.subset_insert p s) hS
      have hs_ne : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hU_prime q (hs_sub hq)).1.ne_zero
      rw [Finset.prod_insert hp, Nat.primeFactors_mul hpp.ne_zero hs_ne, hpp.primeFactors, ih hs_sub,
          Finset.singleton_union]
  have hsqf_prod : ∀ S ⊆ U, Squarefree (∏ p ∈ S, p) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      have hpp := (hU_prime p (hS (Finset.mem_insert_self p s))).1
      have hs_sub : s ⊆ U := Finset.Subset.trans (Finset.subset_insert p s) hS
      have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hpp (hU_prime q (hs_sub hq)).1).mpr (fun heq => hp (heq ▸ hq))
      rw [Finset.prod_insert hp]
      exact (Nat.squarefree_mul hcop).mpr ⟨hpp.squarefree, ih hs_sub⟩
  have hodd_prod : ∀ S ⊆ U, Odd (∏ p ∈ S, p) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      rw [Finset.prod_insert hp]
      exact (hU_prime p (hS (Finset.mem_insert_self p s))).2.1.mul (ih (Finset.Subset.trans (Finset.subset_insert p s) hS))
  have hdvd_prod : ∀ S ⊆ U, ((∏ p ∈ S, p : ℕ) : ℤ) ∣ z₁.norm ∧ ((∏ p ∈ S, p : ℕ) : ℤ) ∣ z₂.norm := by
    intro S hS
    have hprod_dvd : ∀ N : ℕ, (∀ p ∈ S, p ∣ N) → (∏ p ∈ S, p) ∣ N := by
      intro N hN
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hs_sub : s ⊆ U := Finset.Subset.trans (Finset.subset_insert a s) hS
        have hcop_a : Nat.Coprime a (∏ b ∈ s, b) :=
          Nat.Coprime.prod_right fun b hb =>
            (Nat.coprime_primes (hU_prime a (hS (Finset.mem_insert_self a s))).1 (hU_prime b (hs_sub hb)).1).mpr
              (fun h => ha (h ▸ hb))
        rw [Finset.prod_insert ha]
        exact hcop_a.mul_dvd_of_dvd_of_dvd (hN a (Finset.mem_insert_self a s))
          (ih hs_sub fun b hb => hN b (Finset.mem_insert_of_mem hb))
    exact ⟨Int.natCast_dvd.mpr (hprod_dvd _ fun p hp => Int.natCast_dvd.mp (Finset.mem_filter.mp (hS hp)).2.1),
           Int.natCast_dvd.mpr (hprod_dvd _ fun p hp => Int.natCast_dvd.mp (Finset.mem_filter.mp (hS hp)).2.2)⟩
  have htrunc_eq : truncBaseGNEx P₀ H_gn E z₁ z₂ =
      ∑ S ∈ U.powerset.filter (fun S => ∏ p ∈ S, p ≤ H_gn), (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2 := by
    unfold truncBaseGNEx
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hle⟩
      have hS_sub : S ⊆ U := Finset.mem_powerset.mp hSp
      have hpos : 1 ≤ ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hU_prime p (hS_sub hp)).1.pos
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩,
        hodd_prod S hS_sub, hsqf_prod S hS_sub, ?_⟩, hdvd_prod S hS_sub⟩
      rw [hpf_prod S hS_sub]
      intro p hp; exact (Finset.mem_filter.mp (hS_sub hp)).1
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := hpf_prod S₁ (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1)
      have h2 := hpf_prod S₂ (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1)
      rw [← h1, ← h2, heq]
    · intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hh1, hd1, hd2⟩
      rcases Finset.mem_filter.mp hh1 with ⟨hhI, _, hsqf, hsm⟩
      have hsubU : h.primeFactors ⊆ U := fun p hp =>
        Finset.mem_filter.mpr ⟨hsm p hp,
          dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)) hd1,
          dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)) hd2⟩
      have hprod_h : ∏ p ∈ h.primeFactors, p = h := Nat.prod_primeFactors_of_squarefree hsqf
      refine ⟨h.primeFactors, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubU, by
        rw [hprod_h]; exact (Finset.mem_Icc.mp hhI).2⟩, hprod_h⟩
    · intro S hS
      rw [hpf_prod S (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)]
  rw [hprod_eq, htrunc_eq]
  have hdiff :
      (∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2) -
      (∑ S ∈ U.powerset.filter (fun S => ∏ p ∈ S, p ≤ H_gn), (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2) =
      ∑ S ∈ U.powerset.filter (fun S => H_gn < ∏ p ∈ S, p), (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2 := by
    have hsp := Finset.sum_filter_add_sum_filter_not U.powerset (fun S => ∏ p ∈ S, p ≤ H_gn)
      (fun S => (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2)
    have hnot : U.powerset.filter (fun S => ¬ (∏ p ∈ S, p ≤ H_gn)) =
        U.powerset.filter (fun S => H_gn < ∏ p ∈ S, p) := by
      ext S; simp only [Finset.mem_filter, not_le]
    rw [hnot] at hsp; linarith
  rw [hdiff]
  set Tail := U.powerset.filter (fun S => H_gn < ∏ p ∈ S, p)
  by_cases hne : Tail.Nonempty
  · set M := (Tail.image (fun S => ∏ p ∈ S, p)).max' (hne.image _)
    have hM_gt : H_gn < M := by
      have hmem := Finset.max'_mem (Tail.image (fun S => ∏ p ∈ S, p)) (hne.image _)
      rcases Finset.mem_image.mp hmem with ⟨S, hS, hSe⟩
      have hSe' : ∏ p ∈ S, p = M := hSe
      rw [← hSe']; exact (Finset.mem_filter.mp hS).2
    have hinjT : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (Tail : Set (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have heq' : ∏ p ∈ S₁, p = ∏ p ∈ S₂, p := heq
      have h1 := hpf_prod S₁ (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).1)
      have h2 := hpf_prod S₂ (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).1)
      rw [← h1, ← h2, heq']
    have himg_sub : Tail.image (fun S => ∏ p ∈ S, p) ⊆ Finset.Icc (H_gn + 1) M := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨S, hS, rfl⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS).2, Finset.le_max' _ _ hn⟩
    have htele : ∀ K : ℕ, H_gn + 1 ≤ K →
        ∑ n ∈ Finset.Icc (H_gn + 1) K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 / (H_gn : ℝ) - 1 / (K : ℝ) := by
      intro K hK
      induction K with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = H_gn
        · subst hm; simp
        · have hIcc : Finset.Icc (H_gn + 1) (m + 1) = insert (m + 1) (Finset.Icc (H_gn + 1) m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (by omega)]
          simp only [Nat.add_sub_cancel]; ring
    calc |∑ S ∈ Tail, (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2|
        ≤ ∑ S ∈ Tail, |(-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ S ∈ Tail, (1 / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (sq_nonneg _)]
      _ = ∑ n ∈ Tail.image (fun S => ∏ p ∈ S, p), (1 / (n : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) hinjT).symm
      _ ≤ ∑ n ∈ Finset.Icc (H_gn + 1) M, (1 / (n : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
      _ ≤ ∑ n ∈ Finset.Icc (H_gn + 1) M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
          have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          rw [hcast, div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by nlinarith)]
          nlinarith
      _ = 1 / (H_gn : ℝ) - 1 / (M : ℝ) := htele M hM_gt
      _ ≤ 1 / (H_gn : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]; positivity

lemma abs_truncBaseGNEx_le (P₀ H_gn : ℕ) (hH : 1 ≤ H_gn) (E : Finset ℕ) (z₁ z₂ : GaussianInt) :
    |truncBaseGNEx P₀ H_gn E z₁ z₂| ≤ 2 := by
  have h1 := abs_prod_baseGN_ex_sub_trunc_le P₀ H_gn hH E z₁ z₂
  have hprod_nn : 0 ≤ ∏ p ∈ oddPrimesLe P₀ \ E, baseGN p z₁ z₂ :=
    Finset.prod_nonneg fun p hp => by
      have hp_p := (mem_oddPrimesLe_iff.mp (Finset.mem_sdiff.mp hp).1).1
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.two_le
      have hle1 : 1 / (p : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
      linarith [(baseGN_bounds hp_p z₁ z₂).1]
  have hprod_le1 : ∏ p ∈ oddPrimesLe P₀ \ E, baseGN p z₁ z₂ ≤ 1 := by
    calc ∏ p ∈ oddPrimesLe P₀ \ E, baseGN p z₁ z₂
        ≤ ∏ _p ∈ oddPrimesLe P₀ \ E, (1 : ℝ) := Finset.prod_le_prod₀ (fun p hp => by
          have hp_p := (mem_oddPrimesLe_iff.mp (Finset.mem_sdiff.mp hp).1).1
          have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.two_le
          have hle1 : 1 / (p : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
          linarith [(baseGN_bounds hp_p z₁ z₂).1])
          (fun p hp => (baseGN_bounds (mem_oddPrimesLe_iff.mp (Finset.mem_sdiff.mp hp).1).1 z₁ z₂).2)
      _ = 1 := Finset.prod_const_one
  have hinv_le1 : 1 / (H_gn : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hH)).mpr (by exact_mod_cast hH)
  have habs_p : |∏ p ∈ oddPrimesLe P₀ \ E, baseGN p z₁ z₂| ≤ 1 := by
    rw [abs_of_nonneg hprod_nn]; exact hprod_le1
  have htri := abs_sub_le (truncBaseGNEx P₀ H_gn E z₁ z₂) (∏ p ∈ oddPrimesLe P₀ \ E, baseGN p z₁ z₂) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at htri
  linarith

/-- Smooth single-variable factor `∏_{p ∈ oddPrimesLe P₀ \ E} baseU p z` written as a function
of `n = z.norm.toNat`, ready for `PrimeFactoredCoeff.mul_smooth`. -/
noncomputable def baseUNat (P₀ : ℕ) (E : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ oddPrimesLe P₀ \ E, if p ∣ n then (p : ℝ) / ((p : ℝ) + 1) else 1

lemma baseUNat_eq_prod_baseU (P₀ : ℕ) (E : Finset ℕ) (z : GaussianInt) :
    baseUNat P₀ E z.norm.toNat = ∏ p ∈ oddPrimesLe P₀ \ E, baseU p z := by
  unfold baseUNat baseU
  refine Finset.prod_congr rfl fun p _ => ?_
  have hnn : 0 ≤ z.norm := gnorm_nonneg z
  have hiff : p ∣ z.norm.toNat ↔ (p : ℤ) ∣ z.norm := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hnn]
  simp only [hiff]

lemma baseUNat_bounds (P₀ : ℕ) (E : Finset ℕ) (n : ℕ) :
    0 ≤ baseUNat P₀ E n ∧ baseUNat P₀ E n ≤ 1 := by
  unfold baseUNat
  refine ⟨Finset.prod_nonneg fun p _ => by split_ifs <;> positivity, ?_⟩
  calc ∏ p ∈ oddPrimesLe P₀ \ E, (if p ∣ n then (p : ℝ) / ((p : ℝ) + 1) else 1)
      ≤ ∏ _p ∈ oddPrimesLe P₀ \ E, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun p _ => by split_ifs <;> positivity) fun p _ => by
          split_ifs
          · exact (div_le_one (by positivity)).mpr (by linarith)
          · exact le_rfl
    _ = 1 := Finset.prod_const_one

lemma baseUNat_mul_prime_gt {P₀ Y : ℕ} (hPY : P₀ ≤ Y) (E : Finset ℕ)
    {d₀ p : ℕ} (hp : p.Prime) (hgt : Y < p) :
    baseUNat P₀ E (d₀ * p) = baseUNat P₀ E d₀ := by
  unfold baseUNat
  refine Finset.prod_congr rfl fun q hq => ?_
  have hqp := (mem_oddPrimesLe_iff.mp (Finset.mem_sdiff.mp hq).1).1
  have hqle := (mem_oddPrimesLe_iff.mp (Finset.mem_sdiff.mp hq).1).2.2
  have hq_ne_p : q ≠ p := by omega
  have hq_nd_p : ¬ q ∣ p := fun h => hq_ne_p ((Nat.prime_dvd_prime_iff_eq hqp hp).mp h)
  have hiff : q ∣ d₀ * p ↔ q ∣ d₀ := by
    constructor
    · intro h; exact (hqp.dvd_mul.mp h).resolve_right hq_nd_p
    · intro h; exact dvd_mul_of_dvd_left h p
  simp only [hiff]

/-! ### Section 2: Unified Zero-Mean Arch+Fejér Cancellation Engine -/

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
/-- **Unified Zero-Mean Arch+Fejér Cancellation Theorem**:
handles every single modular block `(Q₁, Q₂)` with `Nat.Coprime Q₁ Q₂`, `Q₂` coprime to
`oddPrimesLe (P0Clean x) \ E`, and `g₂ z₁` having vanishing unit-group average over `U_{Q₂}`
for every primitive `γ`! Used directly by both `d = 1` and `1 < d ≤ D_pv`. -/
theorem norm_sum_gBoxAll_arch_fejer_zero_mean_le
    (A_Q A_H B₀ : ℝ) (hAQ : 0 < A_Q) (hAH : 0 < A_H) (hB₀ : 0 < B₀) :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X₀ : ℝ, 16 ≤ X₀ ∧
        ∀ x : ℝ, X₀ ≤ x →
          ∀ (D₀ D₁ M₀ M₁ k H_gn Q₁ Q₂ : ℕ) (E : Finset ℕ) (α : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            k ≤ twoAdicCutoffK x →
            1 ≤ H_gn → (H_gn : ℝ) ≤ (Real.log x) ^ A_H →
            1 ≤ Q₁ → Odd Q₁ → 1 ≤ Q₂ → Odd Q₂ →
            Nat.Coprime Q₁ Q₂ →
            (∀ p ∈ Q₂.primeFactors, p ∉ oddPrimesLe (P0Clean x) \ E) →
            ((Q₁ * Q₂ : ℕ) : ℝ) ≤ (Real.log x) ^ A_Q →
            PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
            ∀ [Fintype (GaussianChen.GMod (Q₁ : GaussianInt))]
              [Fintype (GaussianChen.GMod (Q₂ : GaussianInt))]
              (g₁ : GaussianInt → GaussianChen.GMod (Q₁ : GaussianInt) → ℂ)
              (g₂ : GaussianInt → GaussianChen.GMod (Q₂ : GaussianInt) → ℂ)
              (M₁g M₂g : ℝ),
              0 ≤ M₁g → 0 ≤ M₂g →
              (∀ z₁ ∈ gBoxAll D₀ D₁, ∀ r, ‖g₁ z₁ r‖ ≤ M₁g) →
              (∀ z₁ ∈ gBoxAll D₀ D₁, ∀ r, ‖g₂ z₁ r‖ ≤ M₂g) →
              (∀ z₁ ∈ gBoxAll D₀ D₁, ∀ γ : GaussianInt, IsPrimitive γ →
                (∑ r ∈ (Finset.univ : Finset (GaussianChen.GMod (Q₂ : GaussianInt))).filter IsUnit,
                  g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) γ * r)) = 0) →
              ‖∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
                  ((α z₁.norm.toNat * α z₂.norm.toNat *
                    archMain k (1 / (Real.log x) ^ 44) M₀ M₁ z₁ z₂ *
                    (∏ p ∈ oddPrimesLe (P0Clean x) \ E, baseU p z₁) *
                    (∏ p ∈ oddPrimesLe (P0Clean x) \ E, baseU p z₂) *
                    truncBaseGNEx (P0Clean x) H_gn E z₁ z₂ : ℝ) : ℂ) *
                    g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
                    g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)‖ ≤
                M₁g * M₂g * (D₁ : ℝ) * Real.sqrt x / (Real.log x) ^ B₀ := by
  intro δ hδ0 hδ40
  set A_Q_tot : ℝ := A_H + A_Q
  set A_K : ℝ := 3 * B₀ + 200
  set B_in : ℝ := B₀ + A_K + 120
  obtain ⟨C_zm, hC_zm, hzm⟩ := norm_sum_gBoxAll_mod_zero_mean_le A_Q_tot A_K B_in
    (by positivity) (by positivity) (by positivity)
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      16 ≤ x ∧
      (10 ^ 6 : ℝ) ≤ Real.log x ∧
      2 ≤ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ∧
      x ^ ((1 : ℝ) / 5) ≤ (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) ∧
      ((Real.log x) ^ 10) ^ 10 ≤ Real.exp ((Real.log x) ^ ((2 : ℝ) / 3)) ∧
      (10 ^ 10 : ℝ) * C_zm ≤ (Real.log x) ^ (20 : ℝ) := by
    have hlog := Real.tendsto_log_atTop
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, 16 ≤ x := Filter.eventually_ge_atTop 16
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, (10 ^ 6 : ℝ) ≤ Real.log x :=
      hlog.eventually (Filter.eventually_ge_atTop (10 ^ 6))
    have h3 : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ := by
      filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 / 4 + δ)).eventually
        (Filter.eventually_ge_atTop 4)] with x hx
      exact Nat.le_floor (by linarith)
    have h4 : ∀ᶠ x : ℝ in Filter.atTop, x ^ ((1 : ℝ) / 5) ≤ (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) := by
      filter_upwards [(tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 20 + δ)).eventually
        (Filter.eventually_ge_atTop 4), Filter.eventually_ge_atTop 16] with x hx1 hx16
      have hx_pos : 0 < x := by linarith
      have hmul : x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 20 + δ) = x ^ ((1 : ℝ) / 4 + δ) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      have h15 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := Real.one_le_rpow (by linarith) (by norm_num)
      have h2x : 2 * x ^ ((1 : ℝ) / 5) ≤ x ^ ((1 : ℝ) / 4 + δ) := by
        rw [← hmul]; nlinarith
      linarith [Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 4 + δ))]
    have h5 : ∀ᶠ x : ℝ in Filter.atTop, ((Real.log x) ^ 10) ^ 10 ≤ Real.exp ((Real.log x) ^ ((2 : ℝ) / 3)) := by
      have ho := isLittleO_rpow_exp_atTop (150 : ℝ)
      have ht : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ ((2 : ℝ) / 3)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hlog
      filter_upwards [hlog.eventually (Filter.eventually_ge_atTop 2),
          ht.eventually (ho.bound (show (0 : ℝ) < 1 by norm_num))] with x hl hbd
      have hl_pos : 0 < Real.log x := by linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hl_pos.le _) _),
          Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.rpow_mul hl_pos.le,
          show (2 : ℝ) / 3 * 150 = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_mul] at hbd
      have hp100 : ((Real.log x) ^ 10) ^ 10 = (Real.log x) ^ 100 := by rw [← pow_mul]
      linarith
    have h6 : ∀ᶠ x : ℝ in Filter.atTop, (10 ^ 10 : ℝ) * C_zm ≤ (Real.log x) ^ (20 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 20)).comp hlog).eventually
        (Filter.eventually_ge_atTop ((10 ^ 10 : ℝ) * C_zm))
    filter_upwards [h1, h2, h3, h4, h5, h6] with x a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  obtain ⟨X₀, hX₀⟩ := hev.exists_forall_of_atTop
  refine ⟨max 16 X₀, le_max_left _ _, ?_⟩
  intro x hx D₀ D₁ M₀ M₁ k H_gn Q₁ Q₂ E α hD₀_lo hD₀₁ hD₁₂ hD₁_hi hM₀ hM₀₁ hM₁₂ hDM_hi
    hk hH_ge1 hH_le hQ1_ge1 hQ1_odd hQ2_ge1 hQ2_odd hcop12 hQ2_disj hQ12_le hα _ _ g₁ g₂ M₁g M₂g
    hM1g hM2g hg1_bd hg2_bd hzero2
  obtain ⟨hx16, hlog_ge, hfl_ge2, hxD0_fl, hP0_exp, hCzm_le⟩ := hX₀ x (le_trans (le_max_right 16 X₀) hx)
  set L : ℝ := Real.log x
  set δ_ang : ℝ := 1 / L ^ 44
  set P₀ : ℕ := P0Clean x
  set Y : ℕ := ⌊Real.exp (L ^ ((2 : ℝ) / 3))⌋₊
  have hx_pos : 0 < x := by linarith only [hx16]
  have hlog_pos : 0 < L := by linarith only [hlog_ge]
  have hD₀_ge2 : 2 ≤ D₀ := le_trans hfl_ge2 hD₀_lo
  have hD₁_ge1 : 1 ≤ D₁ := by omega
  have hxD₀ : x ^ ((1 : ℝ) / 5) ≤ (D₀ : ℝ) := hxD0_fl.trans (by exact_mod_cast hD₀_lo)
  have hD₁_le_x : (D₁ : ℝ) ≤ x := by
    have h1 : (D₁ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
      (show (D₁ : ℝ) ≤ (⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ : ℝ) by exact_mod_cast hD₁_hi).trans (Nat.floor_le (by positivity))
    exact h1.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hδ0])).trans_eq (Real.rpow_one x))
  have hDM_le_x : (D₁ : ℝ) * (M₁ : ℝ) ≤ x := by
    have h1 : ((D₁ * M₁ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hDM_hi
    have h2 := h1.trans (Nat.floor_le hx_pos.le)
    push_cast at h2; exact h2
  have hδ_pos : 0 < δ_ang := by positivity
  have hδ_le16 : δ_ang ≤ 1 / 16 := by
    dsimp only [δ_ang]
    have hL44 : (16 : ℝ) ≤ L ^ 44 := by
      calc (16 : ℝ) ≤ 2 ^ 44 := by norm_num
        _ ≤ L ^ 44 := pow_le_pow_left₀ (by norm_num) (by linarith only [hlog_ge]) 44
    rw [div_le_div_iff₀ (pow_pos hlog_pos 44) (by norm_num)]; linarith only [hL44]
  -- Fejér smoothing parameters `ε, η, K`
  set ε : ℝ := 1 / L ^ (B₀ + 60)
  set η : ℝ := 1 / L ^ (2 * B₀ + 130)
  set K : ℕ := ⌊L ^ A_K⌋₊
  have hε_pos : 0 < ε := by positivity
  have hη_pos : 0 < η := by positivity
  have hε_le : ε ≤ δ_ang / 4 := by
    dsimp only [ε, δ_ang]
    rw [div_div, one_div, one_div, inv_le_inv₀ (Real.rpow_pos_of_pos hlog_pos _) (by positivity)]
    have h4 : (4 : ℝ) ≤ L ^ (16 : ℝ) := by
      have : (4 : ℝ) ≤ L ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith only [hlog_ge]
      exact this.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog_ge]) (by norm_num))
    calc (L ^ 44) * 4 = 4 * L ^ (44 : ℝ) := by rw [show (44 : ℝ) = ((44 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ L ^ (16 : ℝ) * L ^ (44 : ℝ) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = L ^ (60 : ℝ) := by rw [← Real.rpow_add hlog_pos]; norm_num
      _ ≤ L ^ (B₀ + 60) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog_ge]) (by linarith only [hB₀])
  have hη_le : η ≤ Real.pi / 4 := by
    dsimp only [η]
    have hL1 : (4 : ℝ) ≤ L ^ (2 * B₀ + 130) := by
      have : (4 : ℝ) ≤ L ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith only [hlog_ge]
      exact this.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog_ge]) (by linarith only [hB₀]))
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _) (by norm_num)]; nlinarith only [hL1, hpi]
  have hK_le : (K : ℝ) ≤ L ^ A_K := Nat.floor_le (by positivity)
  have hK1_ge : L ^ A_K ≤ ((K + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one _).le
  -- Split the target sum into `(polarDispKernel - polarFejerKernel)` error + `polarFejerKernel` main term!
  let coeff (z₁ z₂ : GaussianInt) : ℝ :=
    α z₁.norm.toNat * α z₂.norm.toNat *
      (4 * (4 ^ k : ℝ)) * (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) *
      radIntegral M₀ M₁ *
      (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁) *
      (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₂) *
      truncBaseGNEx P₀ H_gn E z₁ z₂
  have hsplit :
      (∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        ((α z₁.norm.toNat * α z₂.norm.toNat * archMain k δ_ang M₀ M₁ z₁ z₂ *
          (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁) *
          (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₂) *
          truncBaseGNEx P₀ H_gn E z₁ z₂ : ℝ) : ℂ) *
          g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
          g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)) =
      (∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        ((coeff z₁ z₂ * (polarDispKernel δ_ang z₁ z₂ - polarFejerKernel δ_ang ε K z₁ z₂) : ℝ) : ℂ) *
          g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
          g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)) +
      (∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        ((coeff z₁ z₂ * polarFejerKernel δ_ang ε K z₁ z₂ : ℝ) : ℂ) *
          g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
          g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    dsimp only [coeff, archMain]
    push_cast; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  -- Part A: Fejér approximation error `≤ (1 / 2) * M₁g * M₂g * D₁ * √x / L ^ B₀`!
  have hpartA :
      ‖∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        ((coeff z₁ z₂ * (polarDispKernel δ_ang z₁ z₂ - polarFejerKernel δ_ang ε K z₁ z₂) : ℝ) : ℂ) *
          g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
          g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)‖ ≤
      (1 / 2 : ℝ) * (M₁g * M₂g * (D₁ : ℝ) * Real.sqrt x / L ^ B₀) := by
    have hcoeff_bd : ∀ z₁ ∈ gBoxAll D₀ D₁, ∀ z₂ ∈ gBoxAll D₀ D₁,
        |coeff z₁ z₂| ≤ 2 * Real.sqrt (2 * (M₁ : ℝ)) := by
      intro z₁ hz₁ z₂ hz₂
      have hz1_odd := (mem_gBoxAll_iff.mp hz₁).2.1
      have hvw : ((validWMod2 k 3 z₁ z₂).card : ℝ) ≤ 8 * (4 ^ k : ℝ) := by
        have h1 := validWMod2Mod_le k hz1_odd (gModNatToPair (8 * 4 ^ k) (GaussianChen.gModMk ((8 * 4 ^ k : ℕ) : GaussianInt) z₂))
        rw [validWMod2Mod_eq_card] at h1; exact_mod_cast h1
      have h2adic : (4 * (4 ^ k : ℝ)) * (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) ≤ 1 := by
        have h4k_pos : (0 : ℝ) < 4 ^ k := by positivity
        rw [mul_div_assoc', div_le_one (by positivity)]
        nlinarith only [hvw, h4k_pos]
      have h2adic_nn : 0 ≤ (4 * (4 ^ k : ℝ)) * (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) := by positivity
      have hbu1 : 0 ≤ ∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁ ∧ ∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁ ≤ 1 := by
        rw [← baseUNat_eq_prod_baseU]; exact baseUNat_bounds P₀ E _
      have hbu2 : 0 ≤ ∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₂ ∧ ∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₂ ≤ 1 := by
        rw [← baseUNat_eq_prod_baseU]; exact baseUNat_bounds P₀ E _
      have hrad_nn := radIntegral_nonneg M₀ M₁
      have hrad_le := radIntegral_le M₀ M₁
      have htr := abs_truncBaseGNEx_le P₀ H_gn hH_ge1 E z₁ z₂
      have ha1 := hα.bound z₁.norm.toNat
      have ha2 := hα.bound z₂.norm.toNat
      dsimp only [coeff]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (show 0 ≤ 4 * (4 ^ k : ℝ) by positivity),
          abs_of_nonneg (show 0 ≤ ((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2) by positivity),
          abs_of_nonneg hrad_nn, abs_of_nonneg hbu1.1, abs_of_nonneg hbu2.1]
      have h12 : |α z₁.norm.toNat| * |α z₂.norm.toNat| ≤ 1 := by
        have := mul_le_mul ha1 ha2 (abs_nonneg _) zero_le_one; linarith
      have h123 : |α z₁.norm.toNat| * |α z₂.norm.toNat| * (4 * (4 ^ k : ℝ)) *
          (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) ≤ 1 := by
        have hrew : |α z₁.norm.toNat| * |α z₂.norm.toNat| * (4 * (4 ^ k : ℝ)) *
            (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) =
            (|α z₁.norm.toNat| * |α z₂.norm.toNat|) *
            ((4 * (4 ^ k : ℝ)) * (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2))) := by ring
        rw [hrew]; have := mul_le_mul h12 h2adic h2adic_nn zero_le_one; linarith
      have h1234 : |α z₁.norm.toNat| * |α z₂.norm.toNat| * (4 * (4 ^ k : ℝ)) *
          (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) * radIntegral M₀ M₁ ≤
          Real.sqrt (2 * (M₁ : ℝ)) := by
        have := mul_le_mul h123 hrad_le hrad_nn zero_le_one; linarith
      have h12345 : |α z₁.norm.toNat| * |α z₂.norm.toNat| * (4 * (4 ^ k : ℝ)) *
          (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) * radIntegral M₀ M₁ *
          (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁) * (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₂) ≤
          Real.sqrt (2 * (M₁ : ℝ)) := by
        have hbu12 : (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁) * (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₂) ≤ 1 := by
          have := mul_le_mul hbu1.2 hbu2.2 hbu2.1 zero_le_one; linarith
        have hrew : |α z₁.norm.toNat| * |α z₂.norm.toNat| * (4 * (4 ^ k : ℝ)) *
            (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) * radIntegral M₀ M₁ *
            (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁) * (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₂) =
            (|α z₁.norm.toNat| * |α z₂.norm.toNat| * (4 * (4 ^ k : ℝ)) *
              (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) * radIntegral M₀ M₁) *
            ((∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁) * (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₂)) := by ring
        rw [hrew]
        have := mul_le_mul h1234 hbu12 (mul_nonneg hbu1.1 hbu2.1) (Real.sqrt_nonneg _); linarith
      have hfin := mul_le_mul h12345 htr (abs_nonneg _) (Real.sqrt_nonneg _)
      have hcomm : Real.sqrt (2 * (M₁ : ℝ)) * 2 = 2 * Real.sqrt (2 * (M₁ : ℝ)) := mul_comm _ _
      linarith only [hfin, hcomm]
    have hfej_err : (200 / δ_ang) * (ε + η / ε + 1 / (((K + 1 : ℕ) : ℝ) * η)) ≤ 600 / L ^ (B₀ + 16) := by
      have hterm1 : ε ≤ 1 / L ^ (B₀ + 60) := le_rfl
      have hterm2 : η / ε ≤ 1 / L ^ (B₀ + 60) := by
        dsimp only [ε, η]
        rw [div_div_eq_mul_div, div_one, one_div_mul_eq_div,
            div_le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _) (Real.rpow_pos_of_pos hlog_pos _),
            one_mul, ← Real.rpow_add hlog_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog_ge]) (by linarith only [hB₀])
      have hterm3 : 1 / (((K + 1 : ℕ) : ℝ) * η) ≤ 1 / L ^ (B₀ + 60) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
        dsimp only [η]
        rw [mul_one_div, le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _), ← Real.rpow_add hlog_pos]
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog_ge]) (by dsimp only [A_K]; linarith only [hB₀])).trans hK1_ge
      have hsum3 : ε + η / ε + 1 / (((K + 1 : ℕ) : ℝ) * η) ≤ 3 / L ^ (B₀ + 60) := by
        have h3 : 1 / L ^ (B₀ + 60) + 1 / L ^ (B₀ + 60) + 1 / L ^ (B₀ + 60) = 3 / L ^ (B₀ + 60) := by ring
        linarith only [hterm1, hterm2, hterm3, h3]
      have h200 : (200 / δ_ang) * (3 / L ^ (B₀ + 60)) = 600 / L ^ (B₀ + 16) := by
        dsimp only [δ_ang]
        have h44 : L ^ 44 = L ^ (44 : ℝ) := by rw [show (44 : ℝ) = ((44 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hadd : L ^ (B₀ + 60) = L ^ (44 : ℝ) * L ^ (B₀ + 16) := by
          rw [← Real.rpow_add hlog_pos]; congr 1; ring
        rw [div_div_eq_mul_div, div_one, h44, hadd]
        field_simp [(Real.rpow_pos_of_pos hlog_pos _).ne']; ring
      calc (200 / δ_ang) * (ε + η / ε + 1 / (((K + 1 : ℕ) : ℝ) * η))
          ≤ (200 / δ_ang) * (3 / L ^ (B₀ + 60)) := mul_le_mul_of_nonneg_left hsum3 (by positivity)
        _ = 600 / L ^ (B₀ + 16) := h200
    have hptA : ∀ z₁ ∈ gBoxAll D₀ D₁, ∀ z₂ ∈ gBoxAll D₀ D₁,
        ‖((coeff z₁ z₂ * (polarDispKernel δ_ang z₁ z₂ - polarFejerKernel δ_ang ε K z₁ z₂) : ℝ) : ℂ) *
          g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
          g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)‖ ≤
        1200 * M₁g * M₂g * Real.sqrt (2 * (M₁ : ℝ)) / (Real.sqrt (D₀ : ℝ) * L ^ (B₀ + 16)) := by
      intro z₁ hz₁ z₂ hz₂
      rcases mem_gBoxAll_iff.mp hz₁ with ⟨_, _, h1lo, _⟩
      rcases mem_gBoxAll_iff.mp hz₂ with ⟨_, _, h2lo, _⟩
      have hz1_pos : 0 < z₁.norm := by omega
      have hz2_pos : 0 < z₂.norm := by omega
      have hdiff_bd := abs_polarDispKernel_sub_fejer_le hδ_pos hδ_le16 hε_pos hε_le hη_pos hη_le K hz1_pos hz2_pos
      have hden : Real.sqrt (D₀ : ℝ) ≤ Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) := by
        have h1 : Real.sqrt (D₀ : ℝ) ≤ Real.sqrt (z₁.norm : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast h1lo)
        have h2 : Real.sqrt (D₀ : ℝ) ≤ Real.sqrt (z₂.norm : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast h2lo)
        calc Real.sqrt (D₀ : ℝ) = Real.sqrt (Real.sqrt (D₀ : ℝ) * Real.sqrt (D₀ : ℝ)) := by
              rw [Real.sqrt_mul_self (Real.sqrt_nonneg _)]
          _ ≤ Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) :=
              Real.sqrt_le_sqrt (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hker_le : |polarDispKernel δ_ang z₁ z₂ - polarFejerKernel δ_ang ε K z₁ z₂| ≤
          (600 / L ^ (B₀ + 16)) / Real.sqrt (D₀ : ℝ) := by
        refine hdiff_bd.trans ?_
        refine (div_le_div_of_nonneg_right hfej_err (Real.sqrt_nonneg _)).trans ?_
        exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < D₀))) hden
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have h12 : |coeff z₁ z₂| * |polarDispKernel δ_ang z₁ z₂ - polarFejerKernel δ_ang ε K z₁ z₂| ≤
          (2 * Real.sqrt (2 * (M₁ : ℝ))) * ((600 / L ^ (B₀ + 16)) / Real.sqrt (D₀ : ℝ)) :=
        mul_le_mul (hcoeff_bd z₁ hz₁ z₂ hz₂) hker_le (abs_nonneg _) (by positivity)
      have hg12 : ‖g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂)‖ *
          ‖g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)‖ ≤ M₁g * M₂g :=
        mul_le_mul (hg1_bd z₁ hz₁ _) (hg2_bd z₁ hz₁ _) (norm_nonneg _) hM1g
      calc |coeff z₁ z₂| * |polarDispKernel δ_ang z₁ z₂ - polarFejerKernel δ_ang ε K z₁ z₂| *
            ‖g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂)‖ *
            ‖g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)‖
          = (|coeff z₁ z₂| * |polarDispKernel δ_ang z₁ z₂ - polarFejerKernel δ_ang ε K z₁ z₂|) *
            (‖g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂)‖ *
              ‖g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)‖) := by ring
        _ ≤ ((2 * Real.sqrt (2 * (M₁ : ℝ))) * ((600 / L ^ (B₀ + 16)) / Real.sqrt (D₀ : ℝ))) * (M₁g * M₂g) :=
            mul_le_mul h12 hg12 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = 1200 * M₁g * M₂g * Real.sqrt (2 * (M₁ : ℝ)) / (Real.sqrt (D₀ : ℝ) * L ^ (B₀ + 16)) := by ring
    have hD1_ratio : (D₁ : ℝ) ^ 2 * Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₀ : ℝ) ≤ 2 * (D₁ : ℝ) * Real.sqrt x := by
      have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
      have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_ge1
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hD0_pos)]
      have hD12R : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁₂
      have hsq : Real.sqrt (2 * (M₁ : ℝ)) * (D₁ : ℝ) ≤ 2 * Real.sqrt x * Real.sqrt (D₀ : ℝ) := by
        have h1 : (Real.sqrt (2 * (M₁ : ℝ)) * (D₁ : ℝ)) ^ 2 ≤ (2 * Real.sqrt x * Real.sqrt (D₀ : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hx_pos.le, Real.sq_sqrt hD0_pos.le]
          have hM1_nn : (0 : ℝ) ≤ (M₁ : ℝ) := Nat.cast_nonneg _
          calc 2 * (M₁ : ℝ) * (D₁ : ℝ) ^ 2 = 2 * ((D₁ : ℝ) * (M₁ : ℝ)) * (D₁ : ℝ) := by ring
            _ ≤ 2 * x * (2 * (D₀ : ℝ)) := by gcongr
            _ = 2 ^ 2 * x * (D₀ : ℝ) := by ring
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h2
      calc (D₁ : ℝ) ^ 2 * Real.sqrt (2 * (M₁ : ℝ)) = (D₁ : ℝ) * (Real.sqrt (2 * (M₁ : ℝ)) * (D₁ : ℝ)) := by ring
        _ ≤ (D₁ : ℝ) * (2 * Real.sqrt x * Real.sqrt (D₀ : ℝ)) := mul_le_mul_of_nonneg_left hsq hD1_pos.le
        _ = 2 * (D₁ : ℝ) * Real.sqrt x * Real.sqrt (D₀ : ℝ) := by ring
    have hcard_box : ((gBoxAll D₀ D₁).card : ℝ) ≤ 16 * (D₁ : ℝ) := by
      exact_mod_cast card_gBoxAll_le (D₀ := D₀) hD₁_ge1
    have hL16 : (10 ^ 7 : ℝ) ≤ L ^ (16 : ℝ) := by
      have h1 : (10 ^ 6 : ℝ) ^ (16 : ℝ) ≤ L ^ (16 : ℝ) := Real.rpow_le_rpow (by positivity) hlog_ge (by norm_num)
      have h2 : (10 ^ 7 : ℝ) ≤ (10 ^ 6 : ℝ) ^ (16 : ℝ) := by
        rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      linarith only [h1, h2]
    have hsum_le : ‖∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          ((coeff z₁ z₂ * (polarDispKernel δ_ang z₁ z₂ - polarFejerKernel δ_ang ε K z₁ z₂) : ℝ) : ℂ) *
            g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
            g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)‖ ≤
        (16 * (D₁ : ℝ)) ^ 2 * (1200 * M₁g * M₂g * Real.sqrt (2 * (M₁ : ℝ)) / (Real.sqrt (D₀ : ℝ) * L ^ (B₀ + 16))) := by
      calc ‖∑ z₁ ∈ gBoxAll D₀ D₁, _‖
          ≤ ∑ z₁ ∈ gBoxAll D₀ D₁, ‖∑ z₂ ∈ gBoxAll D₀ D₁, _‖ := norm_sum_le _ _
        _ ≤ ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
              (1200 * M₁g * M₂g * Real.sqrt (2 * (M₁ : ℝ)) / (Real.sqrt (D₀ : ℝ) * L ^ (B₀ + 16))) :=
            Finset.sum_le_sum fun z₁ hz₁ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun z₂ hz₂ => hptA z₁ hz₁ z₂ hz₂)
        _ = ((gBoxAll D₀ D₁).card : ℝ) ^ 2 *
              (1200 * M₁g * M₂g * Real.sqrt (2 * (M₁ : ℝ)) / (Real.sqrt (D₀ : ℝ) * L ^ (B₀ + 16))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (16 * (D₁ : ℝ)) ^ 2 *
              (1200 * M₁g * M₂g * Real.sqrt (2 * (M₁ : ℝ)) / (Real.sqrt (D₀ : ℝ) * L ^ (B₀ + 16))) := by
            gcongr
    calc ‖∑ z₁ ∈ gBoxAll D₀ D₁, _‖
        ≤ (16 * (D₁ : ℝ)) ^ 2 * (1200 * M₁g * M₂g * Real.sqrt (2 * (M₁ : ℝ)) / (Real.sqrt (D₀ : ℝ) * L ^ (B₀ + 16))) := hsum_le
      _ = (256 * 1200 / L ^ (16 : ℝ)) * M₁g * M₂g * ((D₁ : ℝ) ^ 2 * Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₀ : ℝ)) / L ^ B₀ := by
          rw [Real.rpow_add hlog_pos]; ring
      _ ≤ (256 * 1200 / (10 ^ 7 : ℝ)) * M₁g * M₂g * (2 * (D₁ : ℝ) * Real.sqrt x) / L ^ B₀ := by gcongr
      _ = (512 * 1200 / (10 ^ 7 : ℝ)) * (M₁g * M₂g * (D₁ : ℝ) * Real.sqrt x / L ^ B₀) := by ring
      _ ≤ (1 / 2 : ℝ) * (M₁g * M₂g * (D₁ : ℝ) * Real.sqrt x / L ^ B₀) := by
          refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  -- Part B: Fejér main term `≤ (1 / 2) * M₁g * M₂g * D₁ * √x / L ^ B₀` via `norm_sum_gBoxAll_mod_zero_mean_le`!
  have hpartB :
      ‖∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        ((coeff z₁ z₂ * polarFejerKernel δ_ang ε K z₁ z₂ : ℝ) : ℂ) *
          g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
          g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)‖ ≤
      (1 / 2 : ℝ) * (M₁g * M₂g * (D₁ : ℝ) * Real.sqrt x / L ^ B₀) := by
    set Hset := (Finset.Icc 1 H_gn).filter (fun h => Odd h ∧ Squarefree h ∧
        ∀ p ∈ h.primeFactors, p ∈ oddPrimesLe P₀ \ E)
    set I_K := Finset.Icc (-(K : ℤ)) (K : ℤ)
    -- Absorb `baseUNat P₀ E` into `α` via `PrimeFactoredCoeff.mul_smooth`!
    have hP0_le_Y : P₀ ≤ Y := Nat.floor_mono hP0_exp
    have hα_sm : PrimeFactoredCoeff Y D₀ D₁ (fun n => α n * baseUNat P₀ E n) :=
      hα.mul_smooth (baseUNat P₀ E)
        (fun n => by rw [abs_of_nonneg (baseUNat_bounds P₀ E n).1]; exact (baseUNat_bounds P₀ E n).2)
        (fun d₀ _ p hp hgt => baseUNat_mul_prime_gt hP0_le_Y E hp hgt)
    -- Bound for each fixed `z₁ ∈ gBoxAll D₀ D₁`, `h ∈ Hset`, `m ∈ I_K`:
    have hinner_bd : ∀ z₁ ∈ gBoxAll D₀ D₁, ∀ h ∈ Hset, ∀ m ∈ I_K,
        ‖∑ z₂ ∈ gBoxAll D₀ D₁,
            ((α z₂.norm.toNat * baseUNat P₀ E z₂.norm.toNat : ℝ) : ℂ) *
              (((z₂.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              ((((validWMod2 k 3 z₁ z₂).card : ℝ) / (8 * (4 ^ k : ℝ)) : ℂ) *
                (if (h : ℤ) ∣ z₂.norm then (1 : ℂ) else 0) *
                g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
                g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)) *
              gAngCharM (-m) z₂‖ ≤
        C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in := by
      intro z₁ hz₁ h hh m hm
      have hz1_odd := (mem_gBoxAll_iff.mp hz₁).2.1
      rcases Finset.mem_filter.mp hh with ⟨hhI, hh_odd, _, hh_pf⟩
      have hh_ge1 : 1 ≤ h := (Finset.mem_Icc.mp hhI).1
      have hh_leH : h ≤ H_gn := (Finset.mem_Icc.mp hhI).2
      set Q_odd := h * Q₁ * Q₂
      have hQodd_ge1 : 1 ≤ Q_odd := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hQodd_odd : Odd Q_odd := (hh_odd.mul hQ1_odd).mul hQ2_odd
      have hQodd_le : (Q_odd : ℝ) ≤ L ^ A_Q_tot := by
        dsimp only [Q_odd, A_Q_tot]
        rw [Nat.cast_mul, Nat.cast_mul, Real.rpow_add hlog_pos]
        have hhR : (h : ℝ) ≤ L ^ A_H := (show (h : ℝ) ≤ (H_gn : ℝ) by exact_mod_cast hh_leH).trans hH_le
        have h12R : (Q₁ : ℝ) * (Q₂ : ℝ) ≤ L ^ A_Q := by exact_mod_cast hQ12_le
        calc (h : ℝ) * (Q₁ : ℝ) * (Q₂ : ℝ) = (h : ℝ) * ((Q₁ : ℝ) * (Q₂ : ℝ)) := by ring
          _ ≤ L ^ A_H * L ^ A_Q := mul_le_mul hhR h12R (by positivity) (by positivity)
      -- Coprimality of `M₁_mod = 8 * 4^k * h * Q₁` and `M₂_mod = Q₂`!
      set M₁_mod := 8 * 4 ^ k * (h * Q₁)
      have hM1_pos : 0 < M₁_mod := by dsimp only [M₁_mod]; positivity
      have hM2_pos : 0 < Q₂ := by omega
      have hcop_2_Q2 : Nat.Coprime (8 * 4 ^ k) Q₂ := by
        have hpow2 : 8 * 4 ^ k = 2 ^ (2 * k + 3) := by
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add]; congr 1; omega
        rw [hpow2]
        refine Nat.Coprime.pow_left _ ?_
        have h2nd : ¬ 2 ∣ Q₂ := by rcases hQ2_odd with ⟨t, ht⟩; omega
        exact Nat.prime_two.coprime_iff_not_dvd.mpr h2nd
      have hcop_h_Q2 : Nat.Coprime h Q₂ := by
        rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
        obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hp_h : p ∈ h.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans hpd (Nat.gcd_dvd_left _ _), by omega⟩
        have hp_Q2 : p ∈ Q₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans hpd (Nat.gcd_dvd_right _ _), by omega⟩
        exact hQ2_disj p hp_Q2 (hh_pf p hp_h)
      have hcop_M12 : Nat.Coprime M₁_mod Q₂ := hcop_2_Q2.mul_left (hcop_h_Q2.mul_left hcop12)
      -- Define the modular function `f_all` on `GMod (8 * 4^k * Q_odd)` as product `f₁ ∘ π₁ * f₂ ∘ π₂`!
      have hq_eq : 8 * 4 ^ k * Q_odd = M₁_mod * Q₂ := by dsimp only [Q_odd, M₁_mod]; ring
      have hq_pos : 0 < 8 * 4 ^ k * Q_odd := by positivity
      have hq_ne : ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have hM1_ne : (M₁_mod : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hM1_pos.ne'
      haveI : NeZero h := ⟨by omega⟩
      haveI : NeZero (8 * 4 ^ k) := ⟨by positivity⟩
      haveI : NeZero (8 * 4 ^ k * Q_odd) := ⟨hq_pos.ne'⟩
      haveI : NeZero M₁_mod := ⟨hM1_pos.ne'⟩
      haveI : NeZero (M₁_mod * Q₂) := ⟨by positivity⟩
      letI : Fintype (GaussianChen.GMod ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt)) :=
        Fintype.ofEquiv (ZMod (8 * 4 ^ k * Q_odd) × ZMod (8 * 4 ^ k * Q_odd))
          (Equiv.ofBijective (gModNatToPair (8 * 4 ^ k * Q_odd)) (gModNatToPair_bijective _)).symm
      letI : Fintype (GaussianChen.GMod (M₁_mod : GaussianInt)) :=
        Fintype.ofEquiv (ZMod M₁_mod × ZMod M₁_mod)
          (Equiv.ofBijective (gModNatToPair M₁_mod) (gModNatToPair_bijective _)).symm
      letI : Fintype (GaussianChen.GMod (((M₁_mod * Q₂ : ℕ) : GaussianInt))) :=
        Fintype.ofEquiv (ZMod (M₁_mod * Q₂) × ZMod (M₁_mod * Q₂))
          (Equiv.ofBijective (gModNatToPair (M₁_mod * Q₂)) (gModNatToPair_bijective _)).symm
      have hdvd_2k : 8 * 4 ^ k ∣ M₁_mod := dvd_mul_right (8 * 4 ^ k) (h * Q₁)
      have hdvd_h : h ∣ M₁_mod := ⟨8 * 4 ^ k * Q₁, by dsimp only [M₁_mod]; ring⟩
      have hdvd_Q1 : Q₁ ∣ M₁_mod := ⟨8 * 4 ^ k * h, by dsimp only [M₁_mod]; ring⟩
      let f₁ : GaussianChen.GMod (M₁_mod : GaussianInt) → ℂ := fun r =>
        let r2 := gModNatToPair (8 * 4 ^ k) (gModProjOfDvd hdvd_2k r)
        let rh := gModNatToPair h (gModProjOfDvd hdvd_h r)
        let rQ1 := gModProjOfDvd hdvd_Q1 r
        (((validWMod2Mod k z₁ r2 : ℝ) / (8 * (4 ^ k : ℝ)) : ℝ) : ℂ) *
          (if rh.1 * rh.1 + rh.2 * rh.2 = 0 then (1 : ℂ) else 0) *
          g₁ z₁ rQ1
      have hdvd_M1_all : M₁_mod ∣ 8 * 4 ^ k * Q_odd := ⟨Q₂, hq_eq⟩
      have hdvd_Q2_all : Q₂ ∣ 8 * 4 ^ k * Q_odd := ⟨M₁_mod, hq_eq.trans (mul_comm _ _)⟩
      let f_all : GaussianChen.GMod ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt) → ℂ := fun r =>
        f₁ (gModProjOfDvd hdvd_M1_all r) * g₂ z₁ (gModProjOfDvd hdvd_Q2_all r)
      have hf_eq : ∀ z₂ : GaussianInt,
          f_all (GaussianChen.gModMk ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt) z₂) =
          ((((validWMod2 k 3 z₁ z₂).card : ℝ) / (8 * (4 ^ k : ℝ)) : ℂ) *
            (if (h : ℤ) ∣ z₂.norm then (1 : ℂ) else 0) *
            g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
            g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)) := by
        intro z₂
        dsimp only [f_all, f₁]
        rw [gModProjOfDvd_gModMk, gModProjOfDvd_gModMk, gModProjOfDvd_gModMk,
            gModProjOfDvd_gModMk, gModProjOfDvd_gModMk, validWMod2Mod_eq_card, gModNatToPair_gModMk]
        have hnorm_iff : ((z₂.re : ZMod h) * (z₂.re : ZMod h) + (z₂.im : ZMod h) * (z₂.im : ZMod h) = 0) ↔
            (h : ℤ) ∣ z₂.norm := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, gnorm_eq]
          push_cast; rw [sq, sq]
        simp only [hnorm_iff, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_ofNat]
      have hf_bd : ∀ r, ‖f_all r‖ ≤ M₁g * M₂g := by
        intro r
        dsimp only [f_all, f₁]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hvw : (validWMod2Mod k z₁ (gModNatToPair (8 * 4 ^ k) (gModProjOfDvd hdvd_2k (gModProjOfDvd hdvd_M1_all r))) : ℝ) /
            (8 * (4 ^ k : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast validWMod2Mod_le k hz1_odd _
        have hif : ‖if (gModNatToPair h (gModProjOfDvd hdvd_h (gModProjOfDvd hdvd_M1_all r))).1 *
              (gModNatToPair h (gModProjOfDvd hdvd_h (gModProjOfDvd hdvd_M1_all r))).1 +
              (gModNatToPair h (gModProjOfDvd hdvd_h (gModProjOfDvd hdvd_M1_all r))).2 *
              (gModNatToPair h (gModProjOfDvd hdvd_h (gModProjOfDvd hdvd_M1_all r))).2 = 0
              then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
        have h12 := mul_le_mul hvw hif (norm_nonneg _) zero_le_one
        rw [one_mul] at h12
        have h123 := mul_le_mul h12 (hg1_bd z₁ hz₁ (gModProjOfDvd hdvd_Q1 (gModProjOfDvd hdvd_M1_all r)))
          (norm_nonneg _) zero_le_one
        rw [one_mul] at h123
        exact mul_le_mul h123 (hg2_bd z₁ hz₁ (gModProjOfDvd hdvd_Q2_all r)) (norm_nonneg _) hM1g
      have hzero_all : ∀ γ ∈ smoothPrimary Q_odd ⌊L ^ (4 * A_Q_tot + 2 * B_in + 20)⌋₊,
          (∑ r ∈ (Finset.univ : Finset (GaussianChen.GMod ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt))).filter IsUnit,
            f_all (GaussianChen.gModMk ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt) γ * r)) = 0 := by
        intro γ hγ
        have hγ_prim := (mem_smoothPrimary_iff.mp hγ).2.1
        have hcast_zero := sum_gMod_units_eq_zero_of_coprime_factor hM1_pos hM2_pos hcop_M12
          (f := fun r => f₁ (gModProjOfDvd (dvd_mul_right M₁_mod Q₂) r) *
            g₂ z₁ (gModProjOfDvd (dvd_mul_left Q₂ M₁_mod) r))
          f₁ (g₂ z₁) (fun _ => rfl) γ (hzero2 z₁ hz₁ γ hγ_prim)
        -- Transport along the definitional equality `8 * 4^k * Q_odd = M₁_mod * Q₂`!
        let eG : GaussianChen.GMod ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt) ≃+*
            GaussianChen.GMod (((M₁_mod * Q₂ : ℕ) : GaussianInt)) :=
          RingEquiv.ofBijective (gModProjOfDvd (dvd_of_eq hq_eq.symm)) (by
            have h1 : ∀ a b : ℕ, (hab : a = b) → Function.Bijective (gModProjOfDvd (dvd_of_eq hab)) := by
              rintro a _ rfl; refine ⟨fun x y h => ?_, fun y => ⟨y, ?_⟩⟩
              · obtain ⟨u, rfl⟩ := GaussianChen.gModMk_surjective _ x
                obtain ⟨v, rfl⟩ := GaussianChen.gModMk_surjective _ y
                simpa [gModProjOfDvd_gModMk] using h
              · obtain ⟨u, rfl⟩ := GaussianChen.gModMk_surjective _ y
                exact gModProjOfDvd_gModMk _ u
            exact h1 (M₁_mod * Q₂) (8 * 4 ^ k * Q_odd) hq_eq.symm)
        have heG_mk : ∀ z : GaussianInt,
            eG (GaussianChen.gModMk ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt) z) =
              GaussianChen.gModMk (((M₁_mod * Q₂ : ℕ) : GaussianInt)) z :=
          fun z => gModProjOfDvd_gModMk (dvd_of_eq hq_eq.symm) z
        have hsum_eq :
            (∑ r ∈ (Finset.univ : Finset (GaussianChen.GMod ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt))).filter IsUnit,
              f_all (GaussianChen.gModMk ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt) γ * r)) =
            (∑ r ∈ (Finset.univ : Finset (GaussianChen.GMod (((M₁_mod * Q₂ : ℕ) : GaussianInt)))).filter IsUnit,
              f₁ (gModProjOfDvd (dvd_mul_right M₁_mod Q₂) (GaussianChen.gModMk _ γ * r)) *
              g₂ z₁ (gModProjOfDvd (dvd_mul_left Q₂ M₁_mod) (GaussianChen.gModMk _ γ * r))) := by
          refine Finset.sum_bij (fun r _ => eG r) ?_ ?_ ?_ ?_
          · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.map eG⟩
          · intro r₁ _ r₂ _ h; exact eG.injective h
          · intro y hy
            refine ⟨eG.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.map eG.symm⟩,
              eG.apply_symm_apply y⟩
          · intro r _
            obtain ⟨z, rfl⟩ := GaussianChen.gModMk_surjective _ r
            dsimp only [f_all]
            rw [heG_mk, ← map_mul, ← map_mul, gModProjOfDvd_gModMk, gModProjOfDvd_gModMk,
                gModProjOfDvd_gModMk, gModProjOfDvd_gModMk]
        rw [hsum_eq]; exact hcast_zero
      have hm_le : |((-m : ℤ) : ℝ)| ≤ L ^ A_K := by
        rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
        rw [Int.cast_neg, abs_neg, abs_le]
        exact ⟨by linarith [show (-(K : ℝ)) ≤ (m : ℝ) by exact_mod_cast h1],
               (by exact_mod_cast h2 : (m : ℝ) ≤ (K : ℝ)).trans hK_le⟩
      have hrew : ∑ z₂ ∈ gBoxAll D₀ D₁,
            ((α z₂.norm.toNat * baseUNat P₀ E z₂.norm.toNat : ℝ) : ℂ) *
              (((z₂.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              ((((validWMod2 k 3 z₁ z₂).card : ℝ) / (8 * (4 ^ k : ℝ)) : ℂ) *
                (if (h : ℤ) ∣ z₂.norm then (1 : ℂ) else 0) *
                g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
                g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)) *
              gAngCharM (-m) z₂ =
          ∑ z₂ ∈ gBoxAll D₀ D₁,
            ((α z₂.norm.toNat * baseUNat P₀ E z₂.norm.toNat : ℝ) : ℂ) *
              (((z₂.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              f_all (GaussianChen.gModMk ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt) z₂) *
              gAngCharM (-m) z₂ :=
        Finset.sum_congr rfl fun z₂ _ => by rw [hf_eq z₂]
      rw [hrew]
      exact hzm x hx16 D₀ D₁ k Q_odd (fun n => α n * baseUNat P₀ E n)
        hD₀_ge2 hD₀₁ hD₁₂ hxD₀ hD₁_le_x hk hQodd_ge1 hQodd_odd hQodd_le hα_sm
        f_all (M₁g * M₂g) (mul_nonneg hM1g hM2g) hf_bd (-m) hm_le (Or.inl hzero_all)
    -- Expand `polarFejerKernel` and `truncBaseGNEx`, swap sums, and apply `hinner_bd`!
    have hexpand :
        (∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          ((coeff z₁ z₂ * polarFejerKernel δ_ang ε K z₁ z₂ : ℝ) : ℂ) *
            g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
            g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)) =
        (((4 * (4 ^ k : ℝ) / (8 * (4 ^ k : ℝ))) * radIntegral M₀ M₁ : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) *
          ∑ z₁ ∈ gBoxAll D₀ D₁,
            (((α z₁.norm.toNat * (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁) : ℝ) : ℂ) *
              (((z₁.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) *
            ∑ h ∈ Hset,
              ((if (h : ℤ) ∣ z₁.norm then (-1 : ℝ) ^ h.primeFactors.card / (h : ℝ) ^ 2 else 0 : ℝ) : ℂ) *
              ∑ m ∈ I_K,
                (fejerCoeff (polarRampProf δ_ang ε) K m * fejerCoeff (polarRampProf δ_ang ε) K (-m) *
                  gAngCharM m z₁) *
                ∑ z₂ ∈ gBoxAll D₀ D₁,
                  ((α z₂.norm.toNat * baseUNat P₀ E z₂.norm.toNat : ℝ) : ℂ) *
                    (((z₂.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                    ((((validWMod2 k 3 z₁ z₂).card : ℝ) / (8 * (4 ^ k : ℝ)) : ℂ) *
                      (if (h : ℤ) ∣ z₂.norm then (1 : ℂ) else 0) *
                      g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
                      g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)) *
                    gAngCharM (-m) z₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₁ hz₁ => ?_
      have hz1_pos : 0 < z₁.norm := by have := (mem_gBoxAll_iff.mp hz₁).2.2.1; omega
      rw [Finset.mul_sum, Finset.mul_sum]
      have hswap : ∀ z₂ ∈ gBoxAll D₀ D₁,
          ((coeff z₁ z₂ * polarFejerKernel δ_ang ε K z₁ z₂ : ℝ) : ℂ) *
            g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
            g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂) =
          ∑ h ∈ Hset, ∑ m ∈ I_K,
            ((((4 * (4 ^ k : ℝ) / (8 * (4 ^ k : ℝ))) * radIntegral M₀ M₁ : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) *
            ((((α z₁.norm.toNat * (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁) : ℝ) : ℂ) *
              (((z₁.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) *
            (((if (h : ℤ) ∣ z₁.norm then (-1 : ℝ) ^ h.primeFactors.card / (h : ℝ) ^ 2 else 0 : ℝ) : ℂ) *
            ((fejerCoeff (polarRampProf δ_ang ε) K m * fejerCoeff (polarRampProf δ_ang ε) K (-m) *
              gAngCharM m z₁) *
            (((α z₂.norm.toNat * baseUNat P₀ E z₂.norm.toNat : ℝ) : ℂ) *
              (((z₂.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              ((((validWMod2 k 3 z₁ z₂).card : ℝ) / (8 * (4 ^ k : ℝ)) : ℂ) *
                (if (h : ℤ) ∣ z₂.norm then (1 : ℂ) else 0) *
                g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
                g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)) *
              gAngCharM (-m) z₂)))) := by
        intro z₂ hz₂
        have hz2_pos : 0 < z₂.norm := by have := (mem_gBoxAll_iff.mp hz₂).2.2.1; omega
        dsimp only [coeff]
        rw [Complex.ofReal_mul, polarFejerKernel_eq_sum hδ_pos hδ_le16 hε_pos hε_le K hz1_pos hz2_pos,
            ← baseUNat_eq_prod_baseU P₀ E z₂]
        unfold truncBaseGNEx
        rw [Complex.ofReal_mul, Complex.ofReal_sum]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        refine Finset.sum_congr rfl fun m _ => ?_
        have h4k_real : (4 * (4 ^ k : ℝ)) * (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) =
            (4 * (4 ^ k : ℝ) / (8 * (4 ^ k : ℝ))) * (((validWMod2 k 3 z₁ z₂).card : ℝ) / (8 * (4 ^ k : ℝ))) := by
          have h8_ne : (8 * (4 ^ k : ℝ)) ≠ 0 := by positivity
          field_simp [h8_ne]
        have h4k_c : ((4 * (4 ^ k : ℝ) : ℝ) : ℂ) * ((((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2) : ℝ) : ℂ) =
            ((4 * (4 ^ k : ℝ) / (8 * (4 ^ k : ℝ)) : ℝ) : ℂ) * ((((validWMod2 k 3 z₁ z₂).card : ℝ) / (8 * (4 ^ k : ℝ)) : ℝ) : ℂ) := by
          exact_mod_cast h4k_real
        by_cases h1 : (h : ℤ) ∣ z₁.norm <;> by_cases h2 : (h : ℤ) ∣ z₂.norm
        · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]
          simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow,
            Complex.ofReal_ofNat, mul_one] at h4k_c ⊢
          linear_combination
            (((α z₁.norm.toNat : ℂ) * (α z₂.norm.toNat : ℂ) * (radIntegral M₀ M₁ : ℂ) *
              ((∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁ : ℝ) : ℂ) * ((baseUNat P₀ E z₂.norm.toNat : ℝ) : ℂ) *
              (((-1 : ℝ) ^ h.primeFactors.card / (h : ℝ) ^ 2 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) *
              fejerCoeff (polarRampProf δ_ang ε) K m * fejerCoeff (polarRampProf δ_ang ε) K (-m) *
              (((z₁.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * gAngCharM m z₁ *
              (((z₂.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * gAngCharM (-m) z₂ *
              g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
              g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)) * h4k_c)
        · rw [if_neg (fun hh => h2 hh.2), if_pos h1, if_neg h2]; simp only [Complex.ofReal_zero, mul_zero, zero_mul]
        · rw [if_neg (fun hh => h1 hh.1), if_neg h1, if_pos h2]; simp only [Complex.ofReal_zero, mul_zero, zero_mul]
        · rw [if_neg (fun hh => h1 hh.1), if_neg h1, if_neg h2]; simp only [Complex.ofReal_zero, mul_zero, zero_mul]
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [hexpand, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    -- Bound each outer sum factor cleanly!
    have hpre : |(4 * (4 ^ k : ℝ) / (8 * (4 ^ k : ℝ))) * radIntegral M₀ M₁| * |2 * Real.pi| ≤
        4 * Real.sqrt (2 * (M₁ : ℝ)) := by
      have h4k_ne : (4 ^ k : ℝ) ≠ 0 := by positivity
      have hhalf : (4 * (4 ^ k : ℝ) / (8 * (4 ^ k : ℝ))) = 1 / 2 := by field_simp [h4k_ne]; ring
      rw [hhalf, abs_of_nonneg (mul_nonneg (by norm_num) (radIntegral_nonneg M₀ M₁)),
          abs_of_pos (by positivity)]
      have hpi4 : Real.pi ≤ 4 := by linarith only [Real.pi_lt_four]
      have hrad := radIntegral_le M₀ M₁
      nlinarith only [hpi4, hrad, radIntegral_nonneg M₀ M₁]
    have hsum_h : ∑ h ∈ Hset, (1 / (h : ℝ) ^ 2) ≤ 2 := by
      have hsub : Hset ⊆ Finset.Icc 1 H_gn := Finset.filter_subset _ _
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
      have haux : ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) := by
        intro N hN
        induction N with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = 0
          · subst hm; norm_num
          · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            have hstep : 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
              have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
              push_cast
              rw [div_sub_div _ _ hm_pos.ne' (by linarith), div_le_div_iff₀ (by positivity) (by nlinarith)]
              nlinarith
            linarith [ih (by omega)]
      linarith [haux H_gn hH_ge1, show (0 : ℝ) ≤ 1 / (H_gn : ℝ) by positivity]
    have hsum_m : ∑ m ∈ I_K, ‖fejerCoeff (polarRampProf δ_ang ε) K m * fejerCoeff (polarRampProf δ_ang ε) K (-m)‖ ≤
        12 * (K + 1 : ℝ) / δ_ang := by
      have hfc : ∀ m : ℤ, ‖fejerCoeff (polarRampProf δ_ang ε) K m‖ ≤ 2 / Real.sqrt δ_ang := fun m => by
        have h1 := norm_fejerCoeff_polarRampProf_le hδ_pos hδ_le16 hε_pos hε_le K m
        have h2 : δ_ang ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt δ_ang := by
          rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hδ_pos.le, ← one_div]
        rw [h2, mul_one_div] at h1; exact h1
      have hcard_I : (I_K.card : ℝ) ≤ 3 * ((K : ℝ) + 1) := by
        dsimp only [I_K]; rw [Int.card_Icc]; push_cast
        have : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
        rw [this]; push_cast; linarith
      calc ∑ m ∈ I_K, ‖fejerCoeff (polarRampProf δ_ang ε) K m * fejerCoeff (polarRampProf δ_ang ε) K (-m)‖
          ≤ ∑ _m ∈ I_K, ((2 / Real.sqrt δ_ang) * (2 / Real.sqrt δ_ang)) :=
            Finset.sum_le_sum fun m _ => by rw [norm_mul]; exact mul_le_mul (hfc m) (hfc (-m)) (norm_nonneg _) (by positivity)
        _ = (I_K.card : ℝ) * (4 / δ_ang) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 1; rw [div_mul_div_comm, Real.mul_self_sqrt hδ_pos.le]; norm_num
        _ ≤ (3 * ((K : ℝ) + 1)) * (4 / δ_ang) := mul_le_mul_of_nonneg_right hcard_I (by positivity)
        _ = 12 * ((K : ℝ) + 1) / δ_ang := by ring
    have hK1_le : (K : ℝ) + 1 ≤ 2 * L ^ A_K := by
      have h1 : (1 : ℝ) ≤ L ^ A_K := Real.one_le_rpow (by linarith only [hlog_ge]) (by positivity)
      linarith only [hK_le, h1]
    let innerZ2 (z₁ : GaussianInt) (h : ℕ) (m : ℤ) : ℂ :=
      ∑ z₂ ∈ gBoxAll D₀ D₁,
        ((α z₂.norm.toNat * baseUNat P₀ E z₂.norm.toNat : ℝ) : ℂ) *
          (((z₂.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          ((((validWMod2 k 3 z₁ z₂).card : ℝ) / (8 * (4 ^ k : ℝ)) : ℂ) *
            (if (h : ℤ) ∣ z₂.norm then (1 : ℂ) else 0) *
            g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
            g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)) *
          gAngCharM (-m) z₂
    let sumM (z₁ : GaussianInt) (h : ℕ) : ℂ :=
      ∑ m ∈ I_K,
        (fejerCoeff (polarRampProf δ_ang ε) K m * fejerCoeff (polarRampProf δ_ang ε) K (-m) *
          gAngCharM m z₁) * innerZ2 z₁ h m
    let sumH (z₁ : GaussianInt) : ℂ :=
      ∑ h ∈ Hset,
        ((if (h : ℤ) ∣ z₁.norm then (-1 : ℝ) ^ h.primeFactors.card / (h : ℝ) ^ 2 else 0 : ℝ) : ℂ) *
          sumM z₁ h
    have hsum_z1 :
        ‖∑ z₁ ∈ gBoxAll D₀ D₁,
            (((α z₁.norm.toNat * (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁) : ℝ) : ℂ) *
              (((z₁.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) * sumH z₁‖ ≤
        (16 * (D₁ : ℝ)) * (2 * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) * 2 * (24 * L ^ A_K / δ_ang) *
          (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in) := by
      refine (norm_sum_le _ _).trans ?_
      have hper_z1 : ∀ z₁ ∈ gBoxAll D₀ D₁,
          ‖(((α z₁.norm.toNat * (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁) : ℝ) : ℂ) *
              (((z₁.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) * sumH z₁‖ ≤
          (2 * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) * 2 * (24 * L ^ A_K / δ_ang) *
            (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in) := by
        intro z₁ hz₁
        rcases mem_gBoxAll_iff.mp hz₁ with ⟨_, hz1_odd, h1lo, _⟩
        have hz1_ne : z₁ ≠ 0 := fun h0 => by rw [h0] at hz1_odd; simp [Zsqrtd.norm] at hz1_odd
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg (Real.rpow_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ z₁.norm)) _)]
        have hfac1 : |α z₁.norm.toNat * (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁)| ≤ 1 := by
          rw [abs_mul, ← baseUNat_eq_prod_baseU, abs_of_nonneg (baseUNat_bounds P₀ E z₁.norm.toNat).1]
          have := mul_le_mul (hα.bound z₁.norm.toNat) (baseUNat_bounds P₀ E z₁.norm.toNat).2
            (baseUNat_bounds P₀ E z₁.norm.toNat).1 zero_le_one
          linarith
        have hpow1 : (z₁.norm : ℝ) ^ (-(1 : ℝ) / 4) ≤ 2 * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) := by
          have h1 : (z₁.norm : ℝ) ^ (-(1 : ℝ) / 4) ≤ (D₀ : ℝ) ^ (-(1 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < D₀)) (by exact_mod_cast h1lo) (by norm_num)
          have hD12R : (D₁ : ℝ) / 2 ≤ (D₀ : ℝ) := by
            have : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁₂
            linarith
          have h2 : (D₀ : ℝ) ^ (-(1 : ℝ) / 4) ≤ ((D₁ : ℝ) / 2) ^ (-(1 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hD12R (by norm_num)
          have h3 : ((D₁ : ℝ) / 2) ^ (-(1 : ℝ) / 4) = (2 : ℝ) ^ ((1 : ℝ) / 4) * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) := by
            rw [Real.div_rpow (Nat.cast_nonneg _) (by norm_num),
                show (2 : ℝ) ^ (-(1 : ℝ) / 4) = ((2 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ by
                  rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (by norm_num)],
                div_inv_eq_mul, mul_comm]
          have h24 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
          exact (h1.trans h2).trans (h3.le.trans (mul_le_mul_of_nonneg_right h24 (by positivity)))
        have hprod1 : |α z₁.norm.toNat * (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁)| *
            (z₁.norm : ℝ) ^ (-(1 : ℝ) / 4) ≤ 2 * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) := by
          have := mul_le_mul hfac1 hpow1 (Real.rpow_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ z₁.norm)) _) zero_le_one
          linarith
        have hsum_h_bd : ‖sumH z₁‖ ≤ 2 * ((24 * L ^ A_K / δ_ang) *
            (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in)) := by
          dsimp only [sumH]
          refine (norm_sum_le _ _).trans ?_
          calc ∑ h ∈ Hset, ‖((if (h : ℤ) ∣ z₁.norm then (-1 : ℝ) ^ h.primeFactors.card / (h : ℝ) ^ 2 else 0 : ℝ) : ℂ) * sumM z₁ h‖
              ≤ ∑ h ∈ Hset, (1 / (h : ℝ) ^ 2) * ((24 * L ^ A_K / δ_ang) *
                  (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in)) := by
                refine Finset.sum_le_sum fun h hh => ?_
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have hif_le : |if (h : ℤ) ∣ z₁.norm then (-1 : ℝ) ^ h.primeFactors.card / (h : ℝ) ^ 2 else 0| ≤
                    1 / (h : ℝ) ^ 2 := by
                  split_ifs
                  · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (sq_nonneg _)]
                  · rw [abs_zero]; positivity
                have hm_bd : ‖sumM z₁ h‖ ≤ (24 * L ^ A_K / δ_ang) *
                    (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in) := by
                  dsimp only [sumM]
                  calc ‖∑ m ∈ I_K, (fejerCoeff (polarRampProf δ_ang ε) K m * fejerCoeff (polarRampProf δ_ang ε) K (-m) *
                          gAngCharM m z₁) * innerZ2 z₁ h m‖
                      ≤ ∑ m ∈ I_K, ‖(fejerCoeff (polarRampProf δ_ang ε) K m * fejerCoeff (polarRampProf δ_ang ε) K (-m) *
                          gAngCharM m z₁) * innerZ2 z₁ h m‖ := norm_sum_le _ _
                    _ ≤ ∑ m ∈ I_K, ‖fejerCoeff (polarRampProf δ_ang ε) K m * fejerCoeff (polarRampProf δ_ang ε) K (-m)‖ *
                          (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in) := by
                        refine Finset.sum_le_sum fun m hm => ?_
                        rw [norm_mul, norm_mul, norm_gAngCharM hz1_ne m, mul_one]
                        exact mul_le_mul_of_nonneg_left (hinner_bd z₁ hz₁ h hh m hm) (norm_nonneg _)
                    _ = (∑ m ∈ I_K, ‖fejerCoeff (polarRampProf δ_ang ε) K m * fejerCoeff (polarRampProf δ_ang ε) K (-m)‖) *
                          (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in) := (Finset.sum_mul _ _ _).symm
                    _ ≤ (12 * ((K : ℝ) + 1) / δ_ang) * (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in) :=
                        mul_le_mul_of_nonneg_right hsum_m (by positivity)
                    _ ≤ (24 * L ^ A_K / δ_ang) * (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in) := by
                        have h24 : 12 * ((K : ℝ) + 1) / δ_ang ≤ 24 * L ^ A_K / δ_ang :=
                          div_le_div_of_nonneg_right (by linarith only [hK1_le]) hδ_pos.le
                        exact mul_le_mul_of_nonneg_right h24 (by positivity)
                exact mul_le_mul hif_le hm_bd (norm_nonneg _) (by positivity)
            _ = (∑ h ∈ Hset, (1 / (h : ℝ) ^ 2)) * ((24 * L ^ A_K / δ_ang) *
                  (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in)) := (Finset.sum_mul _ _ _).symm
            _ ≤ 2 * ((24 * L ^ A_K / δ_ang) * (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in)) :=
                mul_le_mul_of_nonneg_right hsum_h (by positivity)
        calc |α z₁.norm.toNat * (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁)| * (z₁.norm : ℝ) ^ (-(1 : ℝ) / 4) * ‖sumH z₁‖
            ≤ (2 * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) * (2 * ((24 * L ^ A_K / δ_ang) *
              (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in))) :=
              mul_le_mul hprod1 hsum_h_bd (norm_nonneg _) (by positivity)
          _ = (2 * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) * 2 * (24 * L ^ A_K / δ_ang) *
              (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in) := by ring
      calc ∑ z₁ ∈ gBoxAll D₀ D₁,
            ‖(((α z₁.norm.toNat * (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁) : ℝ) : ℂ) *
              (((z₁.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) * sumH z₁‖
          ≤ ∑ _z₁ ∈ gBoxAll D₀ D₁, ((2 * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) * 2 * (24 * L ^ A_K / δ_ang) *
              (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in)) := Finset.sum_le_sum hper_z1
        _ = ((gBoxAll D₀ D₁).card : ℝ) * ((2 * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) * 2 * (24 * L ^ A_K / δ_ang) *
              (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (16 * (D₁ : ℝ)) * ((2 * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) * 2 * (24 * L ^ A_K / δ_ang) *
              (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in)) := by
            have hcard_box : ((gBoxAll D₀ D₁).card : ℝ) ≤ 16 * (D₁ : ℝ) := by
              exact_mod_cast card_gBoxAll_le (D₀ := D₀) hD₁_ge1
            exact mul_le_mul_of_nonneg_right hcard_box (by positivity)
        _ = _ := by ring
    -- Combine `hpre` and `hsum_z1` using `D₁^(3/2) * √(2 M₁) ≤ √2 * D₁ * √x`!
    have hD1_pow : (D₁ : ℝ) * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) =
        (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) := by
      have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_ge1
      rw [mul_assoc, ← Real.rpow_add hD1_pos, show -(1 : ℝ) / 4 + 3 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hD1M1 : Real.sqrt (2 * (M₁ : ℝ)) * Real.sqrt (D₁ : ℝ) ≤ 2 * Real.sqrt x := by
      rw [← Real.sqrt_mul (by positivity)]
      calc Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ)) ≤ Real.sqrt (4 * x) :=
            Real.sqrt_le_sqrt (by linarith only [hDM_le_x, hx_pos])
        _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    have hL_kill : 12288 * C_zm * (L ^ A_K / δ_ang) / L ^ B_in ≤ (1 / 2 : ℝ) / L ^ B₀ := by
      dsimp only [δ_ang]
      rw [div_div_eq_mul_div, div_one, div_le_div_iff₀ (by positivity) (by positivity)]
      have h44 : L ^ 44 = L ^ (44 : ℝ) := by rw [show (44 : ℝ) = ((44 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h44]
      have h12288 : 12288 * C_zm ≤ (1 / 2 : ℝ) * L ^ (20 : ℝ) := by
        have hCzm_nn : 0 ≤ C_zm := hC_zm.le
        linarith only [hCzm_le, hCzm_nn]
      calc 12288 * C_zm * (L ^ A_K * L ^ (44 : ℝ)) * L ^ B₀
          ≤ ((1 / 2 : ℝ) * L ^ (20 : ℝ)) * (L ^ A_K * L ^ (44 : ℝ)) * L ^ B₀ := by gcongr
        _ = (1 / 2 : ℝ) * (L ^ (20 : ℝ) * L ^ A_K * L ^ (44 : ℝ) * L ^ B₀) := by ring
        _ = (1 / 2 : ℝ) * L ^ (20 + A_K + 44 + B₀) := by
            rw [← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos]
        _ ≤ (1 / 2 : ℝ) * L ^ B_in := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog_ge]) (by dsimp only [B_in]; linarith only [hB₀]))
            (by norm_num)
    calc |(4 * (4 ^ k : ℝ) / (8 * (4 ^ k : ℝ))) * radIntegral M₀ M₁| * |2 * Real.pi| *
            ‖∑ z₁ ∈ gBoxAll D₀ D₁,
              (((α z₁.norm.toNat * (∏ p ∈ oddPrimesLe P₀ \ E, baseU p z₁) : ℝ) : ℂ) *
                (((z₁.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) * sumH z₁‖
        ≤ (4 * Real.sqrt (2 * (M₁ : ℝ))) *
            ((16 * (D₁ : ℝ)) * (2 * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) * 2 * (24 * L ^ A_K / δ_ang) *
              (C_zm * (M₁g * M₂g) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / L ^ B_in)) :=
          mul_le_mul hpre hsum_z1 (norm_nonneg _) (by positivity)
      _ = 6144 * C_zm * (L ^ A_K / δ_ang) / L ^ B_in * M₁g * M₂g *
            (Real.sqrt (2 * (M₁ : ℝ)) * ((D₁ : ℝ) * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4))) := by ring
      _ = 6144 * C_zm * (L ^ A_K / δ_ang) / L ^ B_in * M₁g * M₂g *
            ((D₁ : ℝ) * (Real.sqrt (2 * (M₁ : ℝ)) * Real.sqrt (D₁ : ℝ))) := by rw [hD1_pow]; ring
      _ ≤ 6144 * C_zm * (L ^ A_K / δ_ang) / L ^ B_in * M₁g * M₂g * ((D₁ : ℝ) * (2 * Real.sqrt x)) := by gcongr
      _ = (12288 * C_zm * (L ^ A_K / δ_ang) / L ^ B_in) * (M₁g * M₂g * (D₁ : ℝ) * Real.sqrt x) := by ring
      _ ≤ ((1 / 2 : ℝ) / L ^ B₀) * (M₁g * M₂g * (D₁ : ℝ) * Real.sqrt x) :=
          mul_le_mul_of_nonneg_right hL_kill (by positivity)
      _ = (1 / 2 : ℝ) * (M₁g * M₂g * (D₁ : ℝ) * Real.sqrt x / L ^ B₀) := by ring
  linarith only [hpartA, hpartB]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
