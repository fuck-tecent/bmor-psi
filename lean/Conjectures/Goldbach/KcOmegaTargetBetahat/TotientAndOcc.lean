import Mathlib
import Conjectures.Goldbach.KcOmegaTargetBetahat.KappaAndEdge

namespace KcOmegaBH

open Complex Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

/-! ### 3. Prime-bucket combinatorics and asymptotic for `∑_{a' ∈ Munion} 1 / φ(a')` -/

def U_primes (ζ B : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (KcSieveInterior.zz ζ N))).filter
    (fun p => p.Prime ∧ Real.exp (lam0 B N) < (p : ℝ) ∧ ¬ p ∣ N)

def B_bucket (θ : ℕ → ℝ) (B : ℝ) (N i : ℕ) : Finset ℕ :=
  if i < 6 then ∅
  else if i = 6 then (Finset.Icc 1 (Bk θ B N 7)).biUnion (Pblk B N)
  else (Finset.Icc (Bk θ B N i + 1) (Bk θ B N (i + 1))).biUnion (Pblk B N)

def is3SepBlk (θ : ℕ → ℝ) (B : ℝ) (r N : ℕ) (S : Finset ℕ) : Prop :=
  ∀ i₁ ∈ Finset.Icc 1 (Bk θ B N r), ∀ i₂ ∈ Finset.Icc 1 (Bk θ B N r),
    ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ∈ Pblk B N i₁ → p₂ ∈ Pblk B N i₂ → p₁ ≠ p₂ →
      3 ≤ i₁ - i₂ ∨ 3 ≤ i₂ - i₁

private theorem Bk_mono_loc {θ : ℕ → ℝ} {B : ℝ} {N a b : ℕ}
    (ha : 7 ≤ a) (hab : a ≤ b) (hθ : θ a ≤ θ b) (hL1 : 1 < Real.log (N : ℝ)) (hB : 0 < B) :
    Bk θ B N a ≤ Bk θ B N b := by
  unfold Bk; rw [ite_eq_left ha, ite_eq_left (ha.trans hab)]
  refine Nat.floor_mono (div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hlam0 : 0 < lam0 B N := mul_pos hB (Real.log_pos hL1)
  refine Real.log_le_log (div_pos (Real.rpow_pos_of_pos hL0 _) hlam0) ?_
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL1.le hθ) hlam0.le

private theorem Icc_one_union_Icc (a b : ℕ) (hab : a ≤ b) :
    Finset.Icc 1 a ∪ Finset.Icc (a + 1) b = Finset.Icc 1 b := by
  ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega

private theorem B_bucket_biUnion_prefix {θ : ℕ → ℝ} {B : ℝ} {r N : ℕ}
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    (hL1 : 1 < Real.log (N : ℝ)) (hB : 0 < B) {K' : ℕ} (hK7 : 7 ≤ K') (hKr : K' ≤ r) :
    ((Finset.univ : Finset (Fin r)).filter (fun i : Fin r => (i : ℕ) < K')).biUnion
      (fun i => B_bucket θ B N (i : ℕ)) =
      (Finset.Icc 1 (Bk θ B N K')).biUnion (Pblk B N) := by
  induction K', hK7 using Nat.le_induction with
  | base =>
    ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi7, hp⟩
      unfold B_bucket at hp
      by_cases h6 : (i : ℕ) < 6
      · rw [ite_eq_left h6] at hp; exact False.elim (Finset.notMem_empty _ hp)
      · have hi6 : (i : ℕ) = 6 := by omega
        rw [ite_eq_right h6, ite_eq_left hi6] at hp; exact Finset.mem_biUnion.mp hp
    · rintro ⟨m, hm, hp⟩
      refine ⟨⟨6, by omega⟩, by norm_num, ?_⟩
      unfold B_bucket; rw [ite_eq_right (by norm_num), ite_eq_left rfl]
      exact Finset.mem_biUnion.mpr ⟨m, hm, hp⟩
  | succ K' hK7 ih =>
    have hKr' : K' ≤ r := by omega
    have hsplit : ((Finset.univ : Finset (Fin r)).filter (fun i : Fin r => (i : ℕ) < K' + 1)) =
        ((Finset.univ : Finset (Fin r)).filter (fun i : Fin r => (i : ℕ) < K')) ∪ {⟨K', by omega⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hsplit, Finset.union_biUnion, ih hKr', Finset.singleton_biUnion]
    have hBk_le : Bk θ B N K' ≤ Bk θ B N (K' + 1) :=
      Bk_mono_loc hK7 (Nat.le_succ K') (hθ_mono K' (Finset.mem_Icc.mpr ⟨hK7, by omega⟩)) hL1 hB
    have hBK : B_bucket θ B N K' = (Finset.Icc (Bk θ B N K' + 1) (Bk θ B N (K' + 1))).biUnion (Pblk B N) := by
      unfold B_bucket; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hBK, ← Finset.union_biUnion, Icc_one_union_Icc _ _ hBk_le]

private theorem B_bucket_disjoint {θ : ℕ → ℝ} {B : ℝ} {r N : ℕ}
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    (hL1 : 1 < Real.log (N : ℝ)) (hB : 0 < B) :
    ∀ i j : Fin r, i ≠ j → Disjoint (B_bucket θ B N (i : ℕ)) (B_bucket θ B N (j : ℕ)) := by
  have hθ_le : ∀ a b : ℕ, 7 ≤ a → a ≤ b → b ≤ r → θ a ≤ θ b := by
    intro a b ha hab hbr
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact (ih (by omega)).trans (hθ_mono b (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hlam0 : 0 < lam0 B N := mul_pos hB (Real.log_pos hL1)
  have hlt : ∀ i j : Fin r, (i : ℕ) < (j : ℕ) → Disjoint (B_bucket θ B N (i : ℕ)) (B_bucket θ B N (j : ℕ)) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun p hpi hpj => ?_
    unfold B_bucket at hpi hpj
    by_cases hi6 : (i : ℕ) < 6
    · rw [ite_eq_left hi6] at hpi; exact Finset.notMem_empty _ hpi
    · have hj7 : 7 ≤ (j : ℕ) := by omega
      rw [ite_eq_right (by omega : ¬ (j : ℕ) < 6), ite_eq_right (by omega : (j : ℕ) ≠ 6)] at hpj
      obtain ⟨m₂, hm₂, hp₂⟩ := Finset.mem_biUnion.mp hpj
      have hm₂_lo := (Finset.mem_Icc.mp hm₂).1
      by_cases hi_eq : (i : ℕ) = 6
      · rw [ite_eq_right hi6, ite_eq_left hi_eq] at hpi
        obtain ⟨m₁, hm₁, hp₁⟩ := Finset.mem_biUnion.mp hpi
        have hle := Bk_mono_loc (by norm_num : 7 ≤ 7) hj7 (hθ_le 7 (j : ℕ) (by norm_num) hj7 j.isLt.le) hL1 hB
        have hne : m₁ ≠ m₂ := by have := (Finset.mem_Icc.mp hm₁).2; omega
        exact Finset.disjoint_left.mp (Pblk_disjoint hlam0 hne) hp₁ hp₂
      · rw [ite_eq_right hi6, ite_eq_right hi_eq] at hpi
        obtain ⟨m₁, hm₁, hp₁⟩ := Finset.mem_biUnion.mp hpi
        have hle := Bk_mono_loc (by omega : 7 ≤ (i : ℕ) + 1) (by omega : (i : ℕ) + 1 ≤ (j : ℕ))
          (hθ_le ((i : ℕ) + 1) (j : ℕ) (by omega) (by omega) j.isLt.le) hL1 hB
        have hne : m₁ ≠ m₂ := by have := (Finset.mem_Icc.mp hm₁).2; omega
        exact Finset.disjoint_left.mp (Pblk_disjoint hlam0 hne) hp₁ hp₂
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

private theorem Pblk_subset_U_primes {θ : ℕ → ℝ} {B ζ : ℝ} {r N m : ℕ} (hr : 7 ≤ r)
    (hL1 : 1 < Real.log (N : ℝ)) (hB : 0 < B) (hlam_le : lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ r))
    (hθr : θ r ≤ ζ) (hm : m ∈ Finset.Icc 1 (Bk θ B N r)) :
    Pblk B N m ⊆ U_primes ζ B N := by
  intro p hp
  have hlam0 : 0 < lam0 B N := mul_pos hB (Real.log_pos hL1)
  obtain ⟨_, hpr, hlo, hhi, hnd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hm1, hmr⟩ := Finset.mem_Icc.mp hm
  have hlo' : Real.exp (lam0 B N) < (p : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((2 : ℕ) ^ (m - 1) : ℝ) := by rw [Nat.cast_ofNat]; exact one_le_pow₀ (by norm_num)
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans_lt hlo
  have hhi' : (p : ℝ) ≤ KcSieveInterior.zz ζ N := by
    have hpow : ((2 : ℕ) ^ m : ℝ) ≤ ((2 : ℕ) ^ (Bk θ B N r) : ℝ) := by
      rw [Nat.cast_ofNat]; exact pow_le_pow_right₀ (by norm_num) hmr
    calc (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ m : ℝ) * lam0 B N) := hhi
      _ ≤ Real.exp (((2 : ℕ) ^ (Bk θ B N r) : ℝ) * lam0 B N) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow hlam0.le)
      _ ≤ Real.exp ((Real.log (N : ℝ)) ^ (θ r)) :=
          Real.exp_le_exp.mpr (two_pow_Bk_mul_lam0_le hr hL1 hB hlam_le)
      _ ≤ KcSieveInterior.zz ζ N := by
          unfold KcSieveInterior.zz KcSieveParameters.cutoff
          exact Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL1.le hθr)
  have hnd' : ¬ p ∣ N := by exact_mod_cast hnd
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, Nat.le_floor hhi'⟩, hpr, hlo', hnd'⟩

private theorem B_bucket_subset_U_primes {θ : ℕ → ℝ} {B ζ : ℝ} {r N : ℕ} (hr : 7 ≤ r)
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    (hL1 : 1 < Real.log (N : ℝ)) (hB : 0 < B) (hlam_le : lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ r))
    (hθr : θ r ≤ ζ) (i : Fin r) :
    B_bucket θ B N (i : ℕ) ⊆ U_primes ζ B N := by
  have hsub : B_bucket θ B N (i : ℕ) ⊆ (Finset.Icc 1 (Bk θ B N r)).biUnion (Pblk B N) := by
    rw [← B_bucket_biUnion_prefix hθ_mono hL1 hB hr le_rfl]
    intro p hp; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, i.isLt⟩, hp⟩
  intro p hp
  obtain ⟨m, hm, hpm⟩ := Finset.mem_biUnion.mp (hsub hp)
  exact Pblk_subset_U_primes hr hL1 hB hlam_le hθr hm hpm

/-- For any 3-spaced `H : Finset ℕ`, `gsBlk H t` equals the `t`-th smallest element of `H`. -/
private theorem gsBlk_eq_orderEmb (H : Finset ℕ)
    (h3 : ∀ i ∈ H, ∀ l ∈ H, i ≠ l → 3 ≤ i - l ∨ 3 ≤ l - i) :
    ∀ t : ℕ, ∀ ht : t < H.card, gsBlk H t = H.orderEmbOfFin rfl ⟨t, ht⟩ := by
  intro t
  induction t with
  | zero =>
    intro ht
    change sInf {h : ℕ | h ∈ H} = H.orderEmbOfFin rfl ⟨0, ht⟩
    have hmem : H.orderEmbOfFin rfl ⟨0, ht⟩ ∈ {h : ℕ | h ∈ H} := Finset.orderEmbOfFin_mem H rfl ⟨0, ht⟩
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun h hh => ?_)
    have hrange : h ∈ Set.range (H.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hh
    obtain ⟨s, rfl⟩ := hrange
    exact (H.orderEmbOfFin rfl).monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
  | succ t ih =>
    intro ht
    have ht' : t < H.card := by omega
    have hprev := ih ht'
    change sInf {h : ℕ | h ∈ H ∧ gsBlk H t + 3 ≤ h} = H.orderEmbOfFin rfl ⟨t + 1, ht⟩
    rw [hprev]
    set e := H.orderEmbOfFin rfl
    have he_lt : e ⟨t, ht'⟩ < e ⟨t + 1, ht⟩ := e.strictMono (by show t < t + 1; omega)
    have hgap : e ⟨t, ht'⟩ + 3 ≤ e ⟨t + 1, ht⟩ := by
      have h3' := h3 (e ⟨t, ht'⟩) (Finset.orderEmbOfFin_mem H rfl _)
        (e ⟨t + 1, ht⟩) (Finset.orderEmbOfFin_mem H rfl _) (ne_of_lt he_lt)
      omega
    have hmem : e ⟨t + 1, ht⟩ ∈ {h : ℕ | h ∈ H ∧ e ⟨t, ht'⟩ + 3 ≤ h} :=
      ⟨Finset.orderEmbOfFin_mem H rfl _, hgap⟩
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun h ⟨hh, hge⟩ => ?_)
    have hrange : h ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hh
    obtain ⟨s, rfl⟩ := hrange
    have hst : (⟨t, ht'⟩ : Fin H.card) < s := by
      by_contra hle; rw [not_lt] at hle
      have := e.monotone hle; omega
    have hst1 : (⟨t + 1, ht⟩ : Fin H.card) ≤ s := by show t + 1 ≤ (s : ℕ); exact hst
    exact e.monotone hst1

private theorem totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    have hp := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hT q hq)).mpr (fun h => hpT (h ▸ hq))
    rw [Finset.prod_insert hpT, Finset.prod_insert hpT, Nat.totient_mul hcop, Nat.totient_prime hp, ih hT]

/-- For a sequence of prime sets whose reciprocal sum / `log log N` converges to `c`,
    the `m`-subset product sum / `(log log N)^m` converges to `c^m / m!`. -/
private theorem tendsto_powersetCard_inv_primes (A : ℕ → Finset ℕ) (c : ℝ) (m : ℕ)
    (hpr : ∀ᶠ N : ℕ in atTop, ∀ p ∈ A N, p.Prime)
    (hsum : Tendsto (fun N : ℕ => (∑ p ∈ A N, (1 : ℝ) / (p : ℝ)) / Real.log (Real.log (N : ℝ))) atTop (nhds c)) :
    Tendsto (fun N : ℕ => (∑ T ∈ (A N).powersetCard m, ∏ p ∈ T, (1 : ℝ) / (p : ℝ)) /
        (Real.log (Real.log (N : ℝ))) ^ m) atTop (nhds (c ^ m / (Nat.factorial m : ℝ))) := by
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  cases m with
  | zero =>
    have hconst : (fun N : ℕ => (∑ T ∈ (A N).powersetCard 0, ∏ p ∈ T, (1 : ℝ) / (p : ℝ)) /
        (Real.log (Real.log (N : ℝ))) ^ 0) = fun _ => (1 : ℝ) := by
      funext N; simp
    rw [hconst, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact tendsto_const_nhds
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      refine hsum.congr fun N => ?_
      congr 1
      rw [Finset.powersetCard_one, Finset.sum_map]
      exact Finset.sum_congr rfl fun p _ => (Finset.prod_singleton (fun x => (1 : ℝ) / (x : ℝ)) p).symm
    | succ m =>
      let k := m + 2
      have htop : Tendsto (fun N : ℕ => ((∑ p ∈ A N, (1 : ℝ) / (p : ℝ)) / Real.log (Real.log (N : ℝ))) ^ k /
          (Nat.factorial k : ℝ)) atTop (nhds (c ^ k / (Nat.factorial k : ℝ))) :=
        (hsum.pow k).div_const _
      have herr : Tendsto (fun N : ℕ =>
          (((k : ℝ) ^ 2 * 2) / (Nat.factorial k : ℝ)) *
            (((∑ p ∈ A N, (1 : ℝ) / (p : ℝ)) / Real.log (Real.log (N : ℝ))) ^ (k - 2) *
              ((Real.log (Real.log (N : ℝ))) ^ 2)⁻¹)) atTop (nhds 0) := by
        have hinv : Tendsto (fun N : ℕ => ((Real.log (Real.log (N : ℝ))) ^ 2)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hll)
        convert ((tendsto_const_nhds (x := ((k : ℝ) ^ 2 * 2) / (Nat.factorial k : ℝ))).mul ((hsum.pow (k - 2)).mul hinv)) using 1
        congr 1; ring
      have hbot : Tendsto (fun N : ℕ =>
          ((∑ p ∈ A N, (1 : ℝ) / (p : ℝ)) / Real.log (Real.log (N : ℝ))) ^ k / (Nat.factorial k : ℝ) -
          (((k : ℝ) ^ 2 * 2) / (Nat.factorial k : ℝ)) *
            (((∑ p ∈ A N, (1 : ℝ) / (p : ℝ)) / Real.log (Real.log (N : ℝ))) ^ (k - 2) *
              ((Real.log (Real.log (N : ℝ))) ^ 2)⁻¹)) atTop (nhds (c ^ k / (Nat.factorial k : ℝ))) := by
        simpa using htop.sub herr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbot htop ?_ ?_
      · filter_upwards [hpr, hll.eventually (eventually_gt_atTop (0 : ℝ))] with N hprN hll0
        have hge := powersetCard_prod_ge (A N) (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) k
        have hsq2 : ∑ p ∈ A N, ((1 : ℝ) / (p : ℝ)) ^ 2 ≤ 2 := by
          have hrew : ∑ p ∈ A N, ((1 : ℝ) / (p : ℝ)) ^ 2 = ∑ p ∈ A N, (1 : ℝ) / ((p : ℝ) * (p : ℝ)) :=
            Finset.sum_congr rfl fun p _ => by ring
          rw [hrew]; exact sum_inv_sq_primes_le_two (A N) hprN
        have hL_pow : (Real.log (Real.log (N : ℝ))) ^ k =
            (Real.log (Real.log (N : ℝ))) ^ (k - 2) * (Real.log (Real.log (N : ℝ))) ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ k)]
        have hSnn : 0 ≤ ∑ p ∈ A N, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
        have h1 : ((∑ p ∈ A N, (1 : ℝ) / (p : ℝ)) ^ k / (Nat.factorial k : ℝ) -
            ((k : ℝ) ^ 2 * (∑ p ∈ A N, ((1 : ℝ) / (p : ℝ)) ^ 2) * (∑ p ∈ A N, (1 : ℝ) / (p : ℝ)) ^ (k - 2)) /
              (Nat.factorial k : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ k ≤
            (∑ T ∈ (A N).powersetCard k, ∏ p ∈ T, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ k :=
          div_le_div_of_nonneg_right hge (pow_nonneg hll0.le k)
        refine le_trans ?_ h1
        rw [sub_div]
        have heq1 : ((∑ p ∈ A N, (1 : ℝ) / (p : ℝ)) ^ k / (Nat.factorial k : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ k =
            ((∑ p ∈ A N, (1 : ℝ) / (p : ℝ)) / Real.log (Real.log (N : ℝ))) ^ k / (Nat.factorial k : ℝ) := by
          rw [div_pow, div_right_comm]
        rw [heq1]
        refine sub_le_sub_left ?_ _
        have hle2 : ((k : ℝ) ^ 2 * (∑ p ∈ A N, ((1 : ℝ) / (p : ℝ)) ^ 2) * (∑ p ∈ A N, (1 : ℝ) / (p : ℝ)) ^ (k - 2)) /
              (Nat.factorial k : ℝ) / (Real.log (Real.log (N : ℝ))) ^ k ≤
            ((k : ℝ) ^ 2 * 2 * (∑ p ∈ A N, (1 : ℝ) / (p : ℝ)) ^ (k - 2)) /
              (Nat.factorial k : ℝ) / (Real.log (Real.log (N : ℝ))) ^ k := by
          gcongr
        refine hle2.trans_eq ?_
        rw [hL_pow, div_pow]
        have hf : (Nat.factorial k : ℝ) ≠ 0 := by positivity
        have hlk2 : (Real.log (Real.log (N : ℝ))) ^ (k - 2) ≠ 0 := pow_ne_zero _ hll0.ne'
        have hl2 : (Real.log (Real.log (N : ℝ))) ^ 2 ≠ 0 := pow_ne_zero _ hll0.ne'
        field_simp [hf, hlk2, hl2]
      · filter_upwards [hll.eventually (eventually_gt_atTop (0 : ℝ))] with N hll0
        have hle := powersetCard_prod_le (A N) (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) k
        calc (∑ T ∈ (A N).powersetCard k, ∏ p ∈ T, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ k
            ≤ ((∑ p ∈ A N, (1 : ℝ) / (p : ℝ)) ^ k / (Nat.factorial k : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ k :=
              div_le_div_of_nonneg_right hle (pow_nonneg hll0.le k)
          _ = ((∑ p ∈ A N, (1 : ℝ) / (p : ℝ)) / Real.log (Real.log (N : ℝ))) ^ k / (Nat.factorial k : ℝ) := by
              rw [div_pow, div_right_comm]

/-- Helper: `(Icc 1 K).biUnion (Pblk B N)` equals the primes in `(exp(lam0), exp(2^K * lam0)]` not dividing `N`. -/
private theorem prefix_Pblk_eq_filter {B : ℝ} {N K : ℕ} (hlam0 : 0 < lam0 B N) (hK : 1 ≤ K) :
    (Finset.Icc 1 K).biUnion (Pblk B N) =
      (Finset.Icc (1 : ℕ) (Nat.floor (Real.exp (((2 : ℕ) ^ K : ℝ) * lam0 B N)))).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (lam0 B N) < (p : ℝ) ∧ ¬ p ∣ N) := by
  induction K, hK using Nat.le_induction with
  | base =>
    ext p; simp only [Finset.Icc_self, Finset.singleton_biUnion, Pblk, Finset.mem_filter,
      Finset.mem_range, Finset.mem_Icc, Nat.lt_succ_iff, Nat.sub_self, pow_zero,
      one_mul, pow_one]
    have hdvd : (¬ ((p : ℤ) ∣ (N : ℤ))) ↔ ¬ p ∣ N := by exact_mod_cast Iff.rfl
    rw [hdvd]
    constructor
    · rintro ⟨hfl, hpr, hlo, _, hnd⟩; exact ⟨⟨hpr.one_lt.le, hfl⟩, hpr, hlo, hnd⟩
    · rintro ⟨⟨_, hfl⟩, hpr, hlo, hnd⟩
      exact ⟨hfl, hpr, hlo, (Nat.le_floor_iff (Real.exp_pos _).le).mp hfl, hnd⟩
  | succ K hK ih =>
    have hsplit : Finset.Icc 1 (K + 1) = Finset.Icc 1 K ∪ {K + 1} := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hsplit, Finset.union_biUnion, ih, Finset.singleton_biUnion]
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Pblk, Finset.mem_range,
      Nat.lt_succ_iff, Nat.add_sub_cancel]
    have hdvd : (¬ ((p : ℤ) ∣ (N : ℤ))) ↔ ¬ p ∣ N := by exact_mod_cast Iff.rfl
    rw [hdvd]
    have hpow_le : ((2 : ℕ) ^ K : ℝ) ≤ ((2 : ℕ) ^ (K + 1) : ℝ) := by
      rw [Nat.cast_ofNat]; exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)
    have hexp_le : Real.exp (((2 : ℕ) ^ K : ℝ) * lam0 B N) ≤ Real.exp (((2 : ℕ) ^ (K + 1) : ℝ) * lam0 B N) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow_le hlam0.le)
    have h1_le : (1 : ℝ) ≤ ((2 : ℕ) ^ K : ℝ) := by rw [Nat.cast_ofNat]; exact one_le_pow₀ (by norm_num)
    have hexp1 : Real.exp (lam0 B N) ≤ Real.exp (((2 : ℕ) ^ K : ℝ) * lam0 B N) :=
      Real.exp_le_exp.mpr (by nlinarith)
    constructor
    · rintro (⟨⟨h1, hfl⟩, hpr, hlo, hnd⟩ | ⟨hfl, hpr, hlo, _, hnd⟩)
      · exact ⟨⟨h1, hfl.trans (Nat.floor_mono hexp_le)⟩, hpr, hlo, hnd⟩
      · exact ⟨⟨hpr.one_lt.le, hfl⟩, hpr, hexp1.trans_lt hlo, hnd⟩
    · rintro ⟨⟨h1, hfl⟩, hpr, hlo, hnd⟩
      by_cases hle : (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ K : ℝ) * lam0 B N)
      · exact Or.inl ⟨⟨h1, Nat.le_floor hle⟩, hpr, hlo, hnd⟩
      · rw [not_le] at hle
        exact Or.inr ⟨hfl, hpr, hle, (Nat.le_floor_iff (Real.exp_pos _).le).mp hfl, hnd⟩

/-- Asymptotic of `(∑_{p ∈ (Icc 1 (Bk θ B N k)).biUnion (Pblk B N)} 1/p) / log log N → θ k`. -/
private theorem tendsto_prefix_Pblk_sum {θ : ℕ → ℝ} {B : ℝ} {k : ℕ} (hk : 7 ≤ k)
    (hθ0 : 0 < θ k) (hB : 2 ≤ B) :
    Tendsto (fun N : ℕ => (∑ p ∈ (Finset.Icc 1 (Bk θ B N k)).biUnion (Pblk B N), (1 : ℝ) / (p : ℝ)) /
        Real.log (Real.log (N : ℝ))) atTop (nhds (θ k)) := by
  obtain ⟨CM, MM, hCM, hMert⟩ := mertens_second
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have herr_tend : Tendsto (fun N : ℕ =>
      (Real.log 2 + Real.log B + Real.log (Real.log (Real.log (N : ℝ))) + 2 * CM + 1) /
        Real.log (Real.log (N : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => (Real.log 2 + Real.log B + 2 * CM + 1) / Real.log (Real.log (N : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hll
    have h2 : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) atTop (nhds 0) := by
      have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp hll
      refine hlo.congr' ?_
      filter_upwards [hll.eventually (eventually_gt_atTop (0 : ℝ))] with N hN
      simp [Real.rpow_one]
    simpa using (h1.add h2).congr fun N => by ring
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hlam_small : ∀ᶠ N : ℕ in atTop, 2 * lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ k) := by
    have hsm := (isLittleO_log_rpow_atTop hθ0).bound (show 0 < 1 / (2 * B + 1) by positivity)
    filter_upwards [hlog.eventually hsm, hlog.eventually (eventually_ge_atTop (2 : ℝ))] with N h1 hL2
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * B + 1)
    rw [← mul_assoc, mul_one_div_cancel (by positivity : (2 * B + 1 : ℝ) ≠ 0), one_mul] at hmul
    unfold lam0; nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (N : ℝ))]
  have hcomb : ∀ᶠ N : ℕ in atTop,
      dist ((∑ p ∈ (Finset.Icc 1 (Bk θ B N k)).biUnion (Pblk B N), (1 : ℝ) / (p : ℝ)) /
        Real.log (Real.log (N : ℝ))) (θ k) < ε := by
    filter_upwards [eventually_ge_atTop (10 : ℕ), hlog.eventually (eventually_ge_atTop (3 : ℝ)),
      hll.eventually (eventually_ge_atTop (2 : ℝ)), hlam_small,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp herr_tend ε hε)] with N hN10 hL3 hll2 hlam2 herr
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hlam0 : 0 < lam0 B N := by unfold lam0; positivity
    have hlam1 : 1 ≤ lam0 B N := by unfold lam0; nlinarith
    have hBk1 : 1 ≤ Bk θ B N k := by
      unfold Bk; rw [ite_eq_left hk]
      apply Nat.le_floor
      rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), Nat.cast_one, one_mul,
        Real.log_le_log_iff (by norm_num) (by positivity), le_div_iff₀ hlam0]
      exact hlam2
    set u := Real.exp (lam0 B N)
    set v := Real.exp (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N)
    have hu2 : 2 ≤ u := by
      have : Real.exp (lam0 B N) = (Real.log (N : ℝ)) ^ B := by
        unfold lam0; rw [Real.rpow_def_of_pos hL0, mul_comm]
      rw [show u = Real.exp (lam0 B N) from rfl, this]
      have : (3 : ℝ) ^ (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ B := by
        calc (3 : ℝ) ^ (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hL3 (by norm_num)
          _ ≤ (Real.log (N : ℝ)) ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) hB
      linarith [show (3 : ℝ) ^ (2 : ℝ) = 9 by norm_num]
    have huv : u ≤ v := Real.exp_le_exp.mpr (by
      have : (1 : ℝ) ≤ ((2 : ℕ) ^ (Bk θ B N k) : ℝ) := by rw [Nat.cast_ofNat]; exact one_le_pow₀ (by norm_num)
      nlinarith)
    have hdiff := sum_inv_primes_interval_diff CM MM hCM hMert hu2 huv
    rw [Real.log_exp, Real.log_exp] at hdiff
    have hlogv_hi : Real.log (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N) ≤ θ k * Real.log (Real.log (N : ℝ)) := by
      have h1 := two_pow_Bk_mul_lam0_le (θ := θ) (B := B) (N := N) hk (by linarith) (by linarith) (by linarith)
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_rpow hL0] at h2
    have hlogv_lo : θ k * Real.log (Real.log (N : ℝ)) - Real.log 2 ≤
        Real.log (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N) := by
      have hfl : Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) / Real.log 2 - 1 ≤
          (Bk θ B N k : ℝ) := by
        unfold Bk; rw [ite_eq_left hk]
        linarith [Nat.lt_floor_add_one (Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) / Real.log 2)]
      have h2pow : (Real.log (N : ℝ)) ^ (θ k) / (2 * lam0 B N) ≤ ((2 : ℕ) ^ (Bk θ B N k) : ℝ) := by
        calc (Real.log (N : ℝ)) ^ (θ k) / (2 * lam0 B N)
            = ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) / 2 := by ring
          _ = (2 : ℝ) ^ (Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) / Real.log 2 - 1) := by
              rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
              congr 1; rw [mul_comm, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', Real.exp_log (by positivity)]
          _ ≤ (2 : ℝ) ^ (Bk θ B N k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
          _ = ((2 : ℕ) ^ (Bk θ B N k) : ℝ) := by rw [Nat.cast_ofNat, Real.rpow_natCast]
      have hmul : (Real.log (N : ℝ)) ^ (θ k) / 2 ≤ ((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N := by
        have := mul_le_mul_of_nonneg_right h2pow hlam0.le
        have hrew : (Real.log (N : ℝ)) ^ (θ k) / (2 * lam0 B N) * lam0 B N = (Real.log (N : ℝ)) ^ (θ k) / 2 := by
          field_simp [hlam0.ne']
        rwa [hrew] at this
      have hlog := Real.log_le_log (by positivity) hmul
      rwa [Real.log_div (by positivity) (by norm_num), Real.log_rpow hL0] at hlog
    have hlog_lam0 : Real.log (lam0 B N) = Real.log B + Real.log (Real.log (Real.log (N : ℝ))) := by
      unfold lam0; exact Real.log_mul (by linarith) (by linarith)
    set F : Finset ℕ := (Finset.Icc (1 : ℕ) (Nat.floor v)).filter (fun p : ℕ => p.Prime ∧ u < (p : ℝ))
    have heq_set : (Finset.Icc 1 (Bk θ B N k)).biUnion (Pblk B N) = F.filter (fun p => ¬ p ∣ N) := by
      rw [prefix_Pblk_eq_filter hlam0 hBk1]
      ext p; simp only [F, Finset.mem_filter, Finset.mem_Icc]; tauto
    have hsplit := Finset.sum_filter_add_sum_filter_not F (fun p => p ∣ N) (fun p => (1 : ℝ) / (p : ℝ))
    have hbad : ∑ p ∈ F.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) ≤ 1 := by
      have h1 := sum_inv_divisors_gt N (by omega) (Real.exp_pos _) (F.filter (fun p => p ∣ N)) fun p hp => by
        obtain ⟨hpF, hd⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hpr, hpu⟩ := Finset.mem_filter.mp hpF
        exact ⟨hpr, hd, hpu⟩
      have h2L : 2 * Real.log (N : ℝ) ≤ u := by
        have : u = (Real.log (N : ℝ)) ^ B := by unfold u lam0; rw [Real.rpow_def_of_pos hL0, mul_comm]
        rw [this]
        have h1' : 2 * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 : ℝ) := by
          rw [Real.rpow_two]; nlinarith
        exact h1'.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hB)
      exact h1.trans ((div_le_one (by linarith [hu2])).mpr h2L)
    have hbad0 : 0 ≤ ∑ p ∈ F.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hCM1 : 2 * CM / lam0 B N ≤ 2 * CM := div_le_self (by linarith) hlam1
    have hB0 : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
    have hlll0 : 0 ≤ Real.log (Real.log (Real.log (N : ℝ))) := Real.log_nonneg (by linarith)
    have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    have habs : |∑ p ∈ (Finset.Icc 1 (Bk θ B N k)).biUnion (Pblk B N), (1 : ℝ) / (p : ℝ) -
        θ k * Real.log (Real.log (N : ℝ))| ≤
        Real.log 2 + Real.log B + Real.log (Real.log (Real.log (N : ℝ))) + 2 * CM + 1 := by
      rw [heq_set]
      have hsum_eq : ∑ p ∈ F.filter (fun p => ¬ p ∣ N), (1 : ℝ) / (p : ℝ) =
          ∑ p ∈ F, (1 : ℝ) / (p : ℝ) - ∑ p ∈ F.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) := by
        linarith [hsplit]
      have hF : |∑ p ∈ F, (1 : ℝ) / (p : ℝ) - (Real.log (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N) - Real.log (lam0 B N))| ≤
          2 * CM / lam0 B N := hdiff
      obtain ⟨hFl, hFr⟩ := abs_le.mp hF
      rw [hlog_lam0] at hFl hFr
      rw [hsum_eq, abs_le]
      constructor
      · have hA : θ k * Real.log (Real.log (N : ℝ)) - Real.log 2 - (Real.log B + Real.log (Real.log (Real.log (N : ℝ)))) - 2 * CM ≤
            Real.log (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N) - (Real.log B + Real.log (Real.log (Real.log (N : ℝ)))) - 2 * CM / lam0 B N :=
          sub_le_sub (sub_le_sub_right hlogv_lo _) hCM1
        have hB' : Real.log (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N) - (Real.log B + Real.log (Real.log (Real.log (N : ℝ)))) - 2 * CM / lam0 B N ≤
            ∑ p ∈ F, (1 : ℝ) / (p : ℝ) := by linarith only [hFl]
        have h1 := hA.trans hB'
        have hbad' : ∑ p ∈ F.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) ≤ 1 := by convert hbad
        linarith only [h1, hbad']
      · have hA : Real.log (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N) - (Real.log B + Real.log (Real.log (Real.log (N : ℝ)))) + 2 * CM / lam0 B N ≤
            θ k * Real.log (Real.log (N : ℝ)) - (Real.log B + Real.log (Real.log (Real.log (N : ℝ)))) + 2 * CM :=
          by exact add_le_add (sub_le_sub_right hlogv_hi _) hCM1
        have hB' : ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤
            Real.log (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N) - (Real.log B + Real.log (Real.log (Real.log (N : ℝ)))) + 2 * CM / lam0 B N := by
          linarith only [hFr]
        have h1 := hB'.trans hA
        have hbad0' : 0 ≤ ∑ p ∈ F.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) := by convert hbad0
        linarith only [h1, hbad0', hB0, hlll0, hlog2_nn]
    rw [Real.dist_eq] at herr ⊢
    rw [sub_zero, abs_of_nonneg (div_nonneg (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) (by linarith))] at herr
    have hdiv_eq : (∑ p ∈ (Finset.Icc 1 (Bk θ B N k)).biUnion (Pblk B N), (1 : ℝ) / (p : ℝ)) /
        Real.log (Real.log (N : ℝ)) - θ k =
        (∑ p ∈ (Finset.Icc 1 (Bk θ B N k)).biUnion (Pblk B N), (1 : ℝ) / (p : ℝ) -
          θ k * Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ)) := by
      field_simp [show Real.log (Real.log (N : ℝ)) ≠ 0 by linarith]
    rw [hdiv_eq, abs_div, abs_of_pos (by linarith : 0 < Real.log (Real.log (N : ℝ)))]
    exact (div_le_div_of_nonneg_right habs (by linarith)).trans_lt herr
  exact eventually_atTop.mp hcomb

/-- Asymptotic of `(∑_{p ∈ U_primes ζ B N} 1/p) / log log N → ζ`. -/
private theorem tendsto_U_primes_sum {B ζ : ℝ} (hB : 2 ≤ B) (hζ0 : 0 < ζ) :
    Tendsto (fun N : ℕ => (∑ p ∈ U_primes ζ B N, (1 : ℝ) / (p : ℝ)) / Real.log (Real.log (N : ℝ)))
      atTop (nhds ζ) := by
  obtain ⟨CM, MM, hCM, hMert⟩ := mertens_second
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have herr_tend : Tendsto (fun N : ℕ =>
      (Real.log B + Real.log (Real.log (Real.log (N : ℝ))) + 2 * CM + 1) /
        Real.log (Real.log (N : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => (Real.log B + 2 * CM + 1) / Real.log (Real.log (N : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hll
    have h2 : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) atTop (nhds 0) := by
      have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp hll
      refine hlo.congr' ?_
      filter_upwards [hll.eventually (eventually_gt_atTop (0 : ℝ))] with N hN
      simp [Real.rpow_one]
    simpa using (h1.add h2).congr fun N => by ring
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hlam_small : ∀ᶠ N : ℕ in atTop, lam0 B N ≤ (Real.log (N : ℝ)) ^ ζ := by
    have hsm := (isLittleO_log_rpow_atTop hζ0).bound (show 0 < 1 / (B + 1) by positivity)
    filter_upwards [hlog.eventually hsm, hlog.eventually (eventually_ge_atTop (2 : ℝ))] with N h1 hL2
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ B + 1)
    rw [← mul_assoc, mul_one_div_cancel (by positivity : (B + 1 : ℝ) ≠ 0), one_mul] at hmul
    unfold lam0; nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (N : ℝ))]
  have hcomb : ∀ᶠ N : ℕ in atTop,
      dist ((∑ p ∈ U_primes ζ B N, (1 : ℝ) / (p : ℝ)) / Real.log (Real.log (N : ℝ))) ζ < ε := by
    filter_upwards [eventually_ge_atTop (10 : ℕ), hlog.eventually (eventually_ge_atTop (3 : ℝ)),
      hll.eventually (eventually_ge_atTop (2 : ℝ)), hlam_small,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp herr_tend ε hε)] with N hN10 hL3 hll2 hlamz herr
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hlam1 : 1 ≤ lam0 B N := by unfold lam0; nlinarith
    set u := Real.exp (lam0 B N)
    set v := KcSieveInterior.zz ζ N
    have hu2 : 2 ≤ u := by
      have : u = (Real.log (N : ℝ)) ^ B := by unfold u lam0; rw [Real.rpow_def_of_pos hL0, mul_comm]
      rw [this]
      have : (3 : ℝ) ^ (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ B :=
        (Real.rpow_le_rpow (by norm_num) hL3 (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hB)
      linarith [show (3 : ℝ) ^ (2 : ℝ) = 9 by norm_num]
    have huv : u ≤ v := by unfold u v KcSieveInterior.zz KcSieveParameters.cutoff; exact Real.exp_le_exp.mpr hlamz
    have hdiff := sum_inv_primes_interval_diff CM MM hCM hMert hu2 huv
    have hlogv : Real.log (Real.log v) = ζ * Real.log (Real.log (N : ℝ)) := by
      unfold v KcSieveInterior.zz KcSieveParameters.cutoff; rw [Real.log_exp, Real.log_rpow hL0]
    have hlogu : Real.log (Real.log u) = Real.log B + Real.log (Real.log (Real.log (N : ℝ))) := by
      unfold u lam0; rw [Real.log_exp, Real.log_mul (by linarith) (by linarith)]
    rw [hlogv, hlogu, show Real.log u = lam0 B N from Real.log_exp _] at hdiff
    set F : Finset ℕ := (Finset.Icc (1 : ℕ) (Nat.floor v)).filter (fun p : ℕ => p.Prime ∧ u < (p : ℝ))
    have heq : U_primes ζ B N = F.filter (fun p => ¬ p ∣ N) := by
      ext p; simp only [U_primes, F, Finset.mem_filter, Finset.mem_Icc]; tauto
    have hsplit := Finset.sum_filter_add_sum_filter_not F (fun p => p ∣ N) (fun p => (1 : ℝ) / (p : ℝ))
    have hbad : ∑ p ∈ F.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) ≤ 1 := by
      have h1 := sum_inv_divisors_gt N (by omega) (Real.exp_pos _) (F.filter (fun p => p ∣ N)) fun p hp => by
        obtain ⟨hpF, hd⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hpr, hpu⟩ := Finset.mem_filter.mp hpF
        exact ⟨hpr, hd, hpu⟩
      have h2L : 2 * Real.log (N : ℝ) ≤ u := by
        have : u = (Real.log (N : ℝ)) ^ B := by unfold u lam0; rw [Real.rpow_def_of_pos hL0, mul_comm]
        rw [this]
        exact (show 2 * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 : ℝ) by rw [Real.rpow_two]; nlinarith).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hB)
      exact h1.trans ((div_le_one (by linarith [hu2])).mpr h2L)
    have hbad0 : 0 ≤ ∑ p ∈ F.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have hCM1 : 2 * CM / lam0 B N ≤ 2 * CM := div_le_self (by linarith) hlam1
    have hB0 : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
    have hlll0 : 0 ≤ Real.log (Real.log (Real.log (N : ℝ))) := Real.log_nonneg (by linarith)
    have habs : |∑ p ∈ U_primes ζ B N, (1 : ℝ) / (p : ℝ) - ζ * Real.log (Real.log (N : ℝ))| ≤
        Real.log B + Real.log (Real.log (Real.log (N : ℝ))) + 2 * CM + 1 := by
      rw [heq]
      have hF : |∑ p ∈ F, (1 : ℝ) / (p : ℝ) - (ζ * Real.log (Real.log (N : ℝ)) -
          (Real.log B + Real.log (Real.log (Real.log (N : ℝ)))))| ≤ 2 * CM / lam0 B N := hdiff
      have hF' := abs_le.mp hF; rw [abs_le]; constructor <;> linarith
    rw [Real.dist_eq] at herr ⊢
    rw [sub_zero, abs_of_nonneg (div_nonneg (by linarith) (by linarith))] at herr
    have hdiv_eq : (∑ p ∈ U_primes ζ B N, (1 : ℝ) / (p : ℝ)) / Real.log (Real.log (N : ℝ)) - ζ =
        (∑ p ∈ U_primes ζ B N, (1 : ℝ) / (p : ℝ) - ζ * Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ)) := by
      field_simp [show Real.log (Real.log (N : ℝ)) ≠ 0 by linarith]
    rw [hdiv_eq, abs_div, abs_of_pos (by linarith : 0 < Real.log (Real.log (N : ℝ)))]
    exact (div_le_div_of_nonneg_right habs (by linarith)).trans_lt herr
  exact eventually_atTop.mp hcomb

private theorem tendsto_finset_sum_loc {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun N => ∑ i ∈ s, f i N) atTop (nhds (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_finset_prod_loc {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun N => ∏ i ∈ s, f i N) atTop (nhds (∏ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem continuous_finset_sum_es {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Exact limit of bucket-occupancy reciprocal sums over `U_primes ζ B N` for any predicate `P`. -/
theorem tendsto_powersetCard_occ_sum {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ0 : ∀ k < 7, θ k = 0) (hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k)
    (hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k)
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    {B ζ : ℝ} (hB : 2 ≤ B) (hζlo : (1 : ℝ) / 2 ≤ ζ)
    (P : (Fin r → ℕ) → Prop) [DecidablePred P] :
    Tendsto (fun N : ℕ =>
      (Nat.factorial r : ℝ) *
        (∑ S ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => P (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)),
          ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ r) atTop
      (nhds (∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (r + 1)),
        if (∑ i : Fin r, v i) ≤ r ∧ P v then
          multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (ζ - θ r) v
        else 0)) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hθr_pos : 0 < θ r := hθ_pos r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)
  have hθr_leζ : θ r ≤ ζ := (hθ_lt r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)).le.trans ((gamma_lt_half r).le.trans hζlo)
  have hlam_r : ∀ᶠ N : ℕ in atTop, 1 < Real.log (N : ℝ) ∧ lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ r) := by
    have hsm := (isLittleO_log_rpow_atTop hθr_pos).bound (show 0 < 1 / (B + 1) by positivity)
    filter_upwards [hlog.eventually (eventually_ge_atTop (2 : ℝ)), hlog.eventually hsm] with N hL2 h1
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ B + 1)
    rw [← mul_assoc, mul_one_div_cancel (by positivity : (B + 1 : ℝ) ≠ 0), one_mul] at hmul
    exact ⟨by linarith, by unfold lam0; nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (N : ℝ))]⟩
  -- Each bucket's normalized reciprocal sum converges to `θ (i + 1) - θ i`
  have hB_tend : ∀ i : Fin r,
      Tendsto (fun N : ℕ => (∑ p ∈ B_bucket θ B N (i : ℕ), (1 : ℝ) / (p : ℝ)) / Real.log (Real.log (N : ℝ)))
        atTop (nhds (θ ((i : ℕ) + 1) - θ (i : ℕ))) := by
    intro i
    by_cases hi6 : (i : ℕ) < 6
    · rw [hθ0 ((i : ℕ) + 1) (by omega), hθ0 (i : ℕ) (by omega), sub_self]
      have h0 : (fun N : ℕ => (∑ p ∈ B_bucket θ B N (i : ℕ), (1 : ℝ) / (p : ℝ)) / Real.log (Real.log (N : ℝ))) =
          fun _ => 0 := by funext N; unfold B_bucket; rw [ite_eq_left hi6]; simp
      rw [h0]; exact tendsto_const_nhds
    · by_cases hi_eq : (i : ℕ) = 6
      · rw [hi_eq, hθ0 6 (by norm_num), sub_zero]
        have h1 := tendsto_prefix_Pblk_sum (θ := θ) (k := 7) le_rfl (hθ_pos 7 (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)) hB
        refine h1.congr fun N => ?_
        unfold B_bucket; rw [ite_eq_right (by norm_num), ite_eq_left rfl]
      · have hi7 : 7 ≤ (i : ℕ) := by omega
        have hi1r : (i : ℕ) + 1 ≤ r := i.isLt
        have h1 := tendsto_prefix_Pblk_sum (θ := θ) (k := (i : ℕ) + 1) (by omega)
          (hθ_pos ((i : ℕ) + 1) (Finset.mem_Icc.mpr ⟨by omega, hi1r⟩)) hB
        have h2 := tendsto_prefix_Pblk_sum (θ := θ) (k := (i : ℕ)) hi7
          (hθ_pos (i : ℕ) (Finset.mem_Icc.mpr ⟨hi7, by omega⟩)) hB
        refine (h1.sub h2).congr' ?_
        filter_upwards [hlam_r] with N ⟨hL1, _⟩
        have hlam0 : 0 < lam0 B N := mul_pos (by linarith) (Real.log_pos hL1)
        have hBk_le : Bk θ B N (i : ℕ) ≤ Bk θ B N ((i : ℕ) + 1) :=
          Bk_mono_loc hi7 (Nat.le_succ _) (hθ_mono (i : ℕ) (Finset.mem_Icc.mpr ⟨hi7, by omega⟩)) hL1 (by linarith)
        have hdisj : Disjoint ((Finset.Icc 1 (Bk θ B N (i : ℕ))).biUnion (Pblk B N))
            ((Finset.Icc (Bk θ B N (i : ℕ) + 1) (Bk θ B N ((i : ℕ) + 1))).biUnion (Pblk B N)) := by
          refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
          obtain ⟨m₁, hm₁, hp₁⟩ := Finset.mem_biUnion.mp h1
          obtain ⟨m₂, hm₂, hp₂⟩ := Finset.mem_biUnion.mp h2
          have hne : m₁ ≠ m₂ := by have := (Finset.mem_Icc.mp hm₁).2; have := (Finset.mem_Icc.mp hm₂).1; omega
          exact Finset.disjoint_left.mp (Pblk_disjoint hlam0 hne) hp₁ hp₂
        have hunion : (Finset.Icc 1 (Bk θ B N ((i : ℕ) + 1))).biUnion (Pblk B N) =
            (Finset.Icc 1 (Bk θ B N (i : ℕ))).biUnion (Pblk B N) ∪
            (Finset.Icc (Bk θ B N (i : ℕ) + 1) (Bk θ B N ((i : ℕ) + 1))).biUnion (Pblk B N) := by
          rw [← Finset.union_biUnion, Icc_one_union_Icc _ _ hBk_le]
        unfold B_bucket; rw [ite_eq_right hi6, ite_eq_right hi_eq, hunion, Finset.sum_union hdisj, add_div, add_sub_cancel_left]
  -- Complement `U_out` normalized reciprocal sum converges to `ζ - θ r`
  let Uout : ℕ → Finset ℕ := fun N => U_primes ζ B N \ Finset.univ.biUnion (fun i : Fin r => B_bucket θ B N (i : ℕ))
  have hUout_tend : Tendsto (fun N : ℕ => (∑ p ∈ Uout N, (1 : ℝ) / (p : ℝ)) / Real.log (Real.log (N : ℝ)))
      atTop (nhds (ζ - θ r)) := by
    have h1 := tendsto_U_primes_sum (ζ := ζ) hB (by linarith)
    have h2 := tendsto_prefix_Pblk_sum (θ := θ) (k := r) hr hθr_pos hB
    refine (h1.sub h2).congr' ?_
    filter_upwards [hlam_r] with N ⟨hL1, hlamr⟩
    have hunion : Finset.univ.biUnion (fun i : Fin r => B_bucket θ B N (i : ℕ)) =
        (Finset.Icc 1 (Bk θ B N r)).biUnion (Pblk B N) := by
      have hfilt : (Finset.univ : Finset (Fin r)) = Finset.univ.filter (fun i : Fin r => (i : ℕ) < r) := by
        ext i; simp
      rw [hfilt, B_bucket_biUnion_prefix hθ_mono hL1 (by linarith) hr le_rfl]
    have hsub : (Finset.Icc 1 (Bk θ B N r)).biUnion (Pblk B N) ⊆ U_primes ζ B N := by
      intro p hp; obtain ⟨m, hm, hpm⟩ := Finset.mem_biUnion.mp hp
      exact Pblk_subset_U_primes hr hL1 (by linarith) hlamr hθr_leζ hm hpm
    dsimp only [Uout]; rw [hunion, Finset.sum_sdiff_eq_sub hsub]; ring
  -- Sum over all valid `v` using `powersetCard_bucket_decomp`
  let Vset := (Fintype.piFinset (fun _ : Fin r => Finset.range (r + 1))).filter (fun v => (∑ i : Fin r, v i) ≤ r ∧ P v)
  have hV_tend : ∀ v ∈ Vset,
      Tendsto (fun N : ℕ =>
        (Nat.factorial r : ℝ) *
          (∑ S ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => ∀ i : Fin r, (S ∩ B_bucket θ B N (i : ℕ)).card = v i),
            ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ r) atTop
        (nhds (multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (ζ - θ r) v)) := by
    intro v hv
    have hv_le : (∑ i : Fin r, v i) ≤ r := (Finset.mem_filter.mp hv).2.1
    have hpi : Tendsto (fun N : ℕ =>
        ∏ i : Fin r, ((∑ T ∈ (B_bucket θ B N (i : ℕ)).powersetCard (v i), ∏ p ∈ T, (1 : ℝ) / (p : ℝ)) /
          (Real.log (Real.log (N : ℝ))) ^ (v i))) atTop
        (nhds (∏ i : Fin r, ((θ ((i : ℕ) + 1) - θ (i : ℕ)) ^ (v i) / (Nat.factorial (v i) : ℝ)))) := by
      refine tendsto_finset_prod_loc _ _ _ fun i _ => tendsto_powersetCard_inv_primes _ _ (v i) ?_ (hB_tend i)
      filter_upwards [hlam_r] with N ⟨hL1, hlamr⟩ p hp
      exact (Finset.mem_filter.mp (B_bucket_subset_U_primes hr hθ_mono hL1 (by linarith) hlamr hθr_leζ i hp)).2.1
    have hout : Tendsto (fun N : ℕ =>
        (∑ T ∈ (Uout N).powersetCard (r - ∑ i : Fin r, v i), ∏ p ∈ T, (1 : ℝ) / (p : ℝ)) /
          (Real.log (Real.log (N : ℝ))) ^ (r - ∑ i : Fin r, v i)) atTop
        (nhds ((ζ - θ r) ^ (r - ∑ i : Fin r, v i) / (Nat.factorial (r - ∑ i : Fin r, v i) : ℝ))) := by
      refine tendsto_powersetCard_inv_primes Uout (ζ - θ r) (r - ∑ i : Fin r, v i) ?_ hUout_tend
      exact Eventually.of_forall fun N p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
    have hprod_tend := (tendsto_const_nhds (x := (Nat.factorial r : ℝ))).mul (hpi.mul hout)
    have hlim_eq : (Nat.factorial r : ℝ) *
        ((∏ i : Fin r, ((θ ((i : ℕ) + 1) - θ (i : ℕ)) ^ (v i) / (Nat.factorial (v i) : ℝ))) *
          ((ζ - θ r) ^ (r - ∑ i : Fin r, v i) / (Nat.factorial (r - ∑ i : Fin r, v i) : ℝ))) =
        multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (ζ - θ r) v := by
      unfold multinomTerm; rw [Finset.prod_div_distrib]
      have h1 : (∏ i : Fin r, (Nat.factorial (v i) : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
      have h2 : (Nat.factorial (r - ∑ i : Fin r, v i) : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]
    rw [hlim_eq] at hprod_tend
    refine hprod_tend.congr' ?_
    filter_upwards [hlam_r, hll.eventually (eventually_gt_atTop (0 : ℝ))] with N ⟨hL1, hlamr⟩ hll0
    rw [powersetCard_bucket_decomp r (U_primes ζ B N) (fun i : Fin r => B_bucket θ B N (i : ℕ))
      (B_bucket_subset_U_primes hr hθ_mono hL1 (by linarith) hlamr hθr_leζ)
      (B_bucket_disjoint hθ_mono hL1 (by linarith)) (fun p => (1 : ℝ) / (p : ℝ)) v hv_le]
    dsimp only [Uout]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    have hpow_r : (Real.log (Real.log (N : ℝ))) ^ r =
        (Real.log (Real.log (N : ℝ))) ^ (∑ i : Fin r, v i) *
        (Real.log (Real.log (N : ℝ))) ^ (r - ∑ i : Fin r, v i) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_r]
    have h1 : (Real.log (Real.log (N : ℝ))) ^ (∑ i : Fin r, v i) ≠ 0 := pow_ne_zero _ hll0.ne'
    have h2 : (Real.log (Real.log (N : ℝ))) ^ (r - ∑ i : Fin r, v i) ≠ 0 := pow_ne_zero _ hll0.ne'
    field_simp [h1, h2]
  have hsum_tend := tendsto_finset_sum_loc Vset _ _ hV_tend
  have hrhs_eq : ∑ v ∈ Vset, multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (ζ - θ r) v =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (r + 1)),
        if (∑ i : Fin r, v i) ≤ r ∧ P v then
          multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (ζ - θ r) v
        else 0 := Finset.sum_filter _ _
  rw [hrhs_eq] at hsum_tend
  refine hsum_tend.congr' ?_
  filter_upwards [hlam_r] with N ⟨hL1, _⟩
  rw [← Finset.sum_div, ← Finset.mul_sum]
  congr 2
  have hmaps : ∀ S ∈ ((U_primes ζ B N).powersetCard r).filter
      (fun S => P (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)),
      (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card) ∈ Vset := by
    intro S hS
    obtain ⟨hSp, hSP⟩ := Finset.mem_filter.mp hS
    obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hSp
    have hdisj := B_bucket_disjoint (B := B) (r := r) hθ_mono hL1 (by linarith)
    have hpw : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint (fun i => S ∩ B_bucket θ B N (i : ℕ)) :=
      fun i _ j _ hij => (hdisj i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
    have hle : ∑ i : Fin r, (S ∩ B_bucket θ B N (i : ℕ)).card ≤ r := by
      rw [← Finset.card_biUnion hpw, ← hScard]
      exact Finset.card_le_card fun x hx => by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_inter.mp hi).1
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hle, hSP⟩
    have := (Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := B_bucket θ B N (i : ℕ)))).trans_eq hScard; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun v hv => Finset.sum_congr ?_ fun _ _ => rfl
  ext S; simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hSp, hvi⟩
    have hveq : (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card) = v := funext hvi
    exact ⟨⟨hSp, hveq ▸ (Finset.mem_filter.mp hv).2.2⟩, hveq⟩
  · rintro ⟨⟨hSp, _⟩, hveq⟩
    exact ⟨hSp, fun i => congrFun hveq i⟩

private theorem Pblk_sum_inv_le_two {B CM MM : ℝ} {N i : ℕ} (hCM : 0 < CM)
    (hMert : ∀ x : ℝ, 2 ≤ x → |∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - (Real.log (Real.log x) + MM)| ≤ CM / Real.log x)
    (hi : 1 ≤ i) (hlam_ge4 : 4 ≤ lam0 B N) (hlam_CM : 2 * CM ≤ lam0 B N) :
    ∑ p ∈ Pblk B N i, (1 : ℝ) / (p : ℝ) ≤ 2 := by
  have hlam0 : 0 < lam0 B N := by linarith
  set u := Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lam0 B N)
  set v := Real.exp (((2 : ℕ) ^ i : ℝ) * lam0 B N)
  have h1pow : (1 : ℝ) ≤ ((2 : ℕ) ^ (i - 1) : ℝ) := by rw [Nat.cast_ofNat]; exact one_le_pow₀ (by norm_num)
  have hu2 : 2 ≤ u := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h2.trans (Real.exp_le_exp.mpr (by nlinarith))
  have huv : u ≤ v := Real.exp_le_exp.mpr (by
    have : ((2 : ℕ) ^ (i - 1) : ℝ) ≤ ((2 : ℕ) ^ i : ℝ) := by
      rw [Nat.cast_ofNat]; exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le i 1)
    exact mul_le_mul_of_nonneg_right this hlam0.le)
  have hdiff := (abs_le.mp (sum_inv_primes_interval_diff CM MM hCM hMert hu2 huv)).2
  rw [Real.log_exp, Real.log_exp] at hdiff
  have hlog_eq : Real.log (((2 : ℕ) ^ i : ℝ) * lam0 B N) - Real.log (((2 : ℕ) ^ (i - 1) : ℝ) * lam0 B N) = Real.log 2 := by
    have h2eq : ((2 : ℕ) ^ i : ℝ) * lam0 B N = 2 * (((2 : ℕ) ^ (i - 1) : ℝ) * lam0 B N) := by
      rw [Nat.cast_ofNat]
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
      ring
    rw [h2eq, Real.log_mul (by norm_num) (by positivity), add_sub_cancel_right]
  rw [hlog_eq] at hdiff
  have hCM1 : 2 * CM / (((2 : ℕ) ^ (i - 1) : ℝ) * lam0 B N) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by nlinarith)
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  set F : Finset ℕ := (Finset.Icc (1 : ℕ) (Nat.floor v)).filter (fun p : ℕ => p.Prime ∧ u < (p : ℝ))
  have hsub : Pblk B N i ⊆ F := fun p hp => by
    obtain ⟨hfl, hpr, hlo, _, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hfl)⟩, hpr, hlo⟩
  have hF_le : ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤ 2 := by
    change ∑ p ∈ (Finset.Icc (1 : ℕ) (Nat.floor v)).filter (fun p : ℕ => p.Prime ∧ u < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤ 2
    linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hF_le

private theorem non3Sep_per_pair_le {r : ℕ} (hr : 2 ≤ r) (A₁ A₂ U : Finset ℕ) (M : ℝ)
    (hA₁ : ∑ p ∈ A₁, (1 : ℝ) / (p : ℝ) ≤ 2) (hA₂ : ∑ p ∈ A₂, (1 : ℝ) / (p : ℝ) ≤ 2)
    (hU : ∑ p ∈ U, (1 : ℝ) / (p : ℝ) ≤ M) :
    ∑ S ∈ (((A₁ ×ˢ A₂) ×ˢ U.powersetCard (r - 2)).image
        (fun x => ({x.1.1, x.1.2} : Finset ℕ) ∪ x.2)).filter (fun S => S.card = r),
      ∏ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 4 * M ^ (r - 2) := by
  set Dom := (A₁ ×ˢ A₂) ×ˢ U.powersetCard (r - 2)
  let DomGood := Dom.filter (fun x => x.1.1 ≠ x.1.2 ∧ x.1.1 ∉ x.2 ∧ x.1.2 ∉ x.2)
  have hsub_img : (Dom.image (fun x => ({x.1.1, x.1.2} : Finset ℕ) ∪ x.2)).filter (fun S => S.card = r) ⊆
      DomGood.image (fun x => ({x.1.1, x.1.2} : Finset ℕ) ∪ x.2) := by
    intro S hS
    obtain ⟨himg, hSc⟩ := Finset.mem_filter.mp hS
    obtain ⟨x, hxD, rfl⟩ := Finset.mem_image.mp himg
    have hTcard : x.2.card = r - 2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hxD).2).2
    have hne : x.1.1 ≠ x.1.2 := fun heq => by
      have hle : (({x.1.1, x.1.2} : Finset ℕ) ∪ x.2).card ≤ 1 + (r - 2) := by
        rw [heq, Finset.pair_eq_singleton]
        exact (Finset.card_union_le _ _).trans (by rw [Finset.card_singleton, hTcard])
      omega
    have hn1 : x.1.1 ∉ x.2 := fun hmem => by
      have hun : ({x.1.1, x.1.2} : Finset ℕ) ∪ x.2 = insert x.1.2 x.2 := by
        ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl) | hy)
          · exact Or.inr hmem
          · exact Or.inl rfl
          · exact Or.inr hy
        · rintro (rfl | hy)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr hy
      have hle : (({x.1.1, x.1.2} : Finset ℕ) ∪ x.2).card ≤ r - 1 := by
        rw [hun]; exact (Finset.card_insert_le _ _).trans (by omega)
      omega
    have hn2 : x.1.2 ∉ x.2 := fun hmem => by
      have hun : ({x.1.1, x.1.2} : Finset ℕ) ∪ x.2 = insert x.1.1 x.2 := by
        ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl) | hy)
          · exact Or.inl rfl
          · exact Or.inr hmem
          · exact Or.inr hy
        · rintro (rfl | hy)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hy
      have hle : (({x.1.1, x.1.2} : Finset ℕ) ∪ x.2).card ≤ r - 1 := by
        rw [hun]; exact (Finset.card_insert_le _ _).trans (by omega)
      omega
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxD, hne, hn1, hn2⟩, rfl⟩
  have hprod_eq : ∀ x ∈ DomGood,
      ∏ p ∈ ({x.1.1, x.1.2} : Finset ℕ) ∪ x.2, (1 : ℝ) / (p : ℝ) =
      ((1 : ℝ) / (x.1.1 : ℝ)) * ((1 : ℝ) / (x.1.2 : ℝ)) * ∏ p ∈ x.2, (1 : ℝ) / (p : ℝ) := by
    intro x hx
    obtain ⟨_, hne, hn1, hn2⟩ := Finset.mem_filter.mp hx
    have hd : Disjoint ({x.1.1, x.1.2} : Finset ℕ) x.2 :=
      Finset.disjoint_left.mpr fun p hp1 hp2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
        rcases hp1 with rfl | rfl <;> contradiction
    rw [Finset.prod_union hd, Finset.prod_pair hne]
  calc ∑ S ∈ (Dom.image (fun x => ({x.1.1, x.1.2} : Finset ℕ) ∪ x.2)).filter (fun S => S.card = r),
          ∏ p ∈ S, (1 : ℝ) / (p : ℝ)
      ≤ ∑ S ∈ DomGood.image (fun x => ({x.1.1, x.1.2} : Finset ℕ) ∪ x.2),
          ∏ p ∈ S, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
    _ ≤ ∑ x ∈ DomGood, ∏ p ∈ ({x.1.1, x.1.2} : Finset ℕ) ∪ x.2, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_image_le_of_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
    _ = ∑ x ∈ DomGood, ((1 : ℝ) / (x.1.1 : ℝ)) * ((1 : ℝ) / (x.1.2 : ℝ)) * ∏ p ∈ x.2, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_congr rfl hprod_eq
    _ ≤ ∑ x ∈ Dom, ((1 : ℝ) / (x.1.1 : ℝ)) * ((1 : ℝ) / (x.1.2 : ℝ)) * ∏ p ∈ x.2, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
    _ = (∑ p₁ ∈ A₁, (1 : ℝ) / (p₁ : ℝ)) * (∑ p₂ ∈ A₂, (1 : ℝ) / (p₂ : ℝ)) *
          (∑ T ∈ U.powersetCard (r - 2), ∏ p ∈ T, (1 : ℝ) / (p : ℝ)) := by
        dsimp only [Dom]; rw [Finset.sum_product, Finset.sum_product]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 2 * 2 * ((∑ p ∈ U, (1 : ℝ) / (p : ℝ)) ^ (r - 2) / (Nat.factorial (r - 2) : ℝ)) := by
        have hTle := powersetCard_prod_le U (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) (r - 2)
        refine mul_le_mul (mul_le_mul hA₁ hA₂ (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)) hTle
          (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)
    _ ≤ 4 * M ^ (r - 2) := by
        have h1 : (∑ p ∈ U, (1 : ℝ) / (p : ℝ)) ^ (r - 2) / (Nat.factorial (r - 2) : ℝ) ≤ M ^ (r - 2) := by
          have hf1 : (1 : ℝ) ≤ (Nat.factorial (r - 2) : ℝ) := by exact_mod_cast Nat.factorial_pos (r - 2)
          exact (div_le_self (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) hf1).trans
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hU _)
        linarith

/-- Non-3-separated `r`-subsets of `U_primes ζ B N` have reciprocal sum `o((log log N)^r)`. -/
theorem tendsto_non3Sep_zero {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k) (hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k)
    {B ζ : ℝ} (hB : 2 ≤ B) (hζlo : (1 : ℝ) / 2 ≤ ζ) (hζ1 : ζ < 1) :
    Tendsto (fun N : ℕ =>
      (∑ S ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S),
        ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ r) atTop (nhds 0) := by
  obtain ⟨CM, MM, hCM, hMert⟩ := mertens_second
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hU_tend := tendsto_U_primes_sum (ζ := ζ) hB (by linarith)
  have htop : Tendsto (fun N : ℕ =>
      ((20 : ℝ) * (2 : ℝ) ^ (r - 2)) / Real.log (Real.log (N : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hll
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [hll.eventually (eventually_gt_atTop (0 : ℝ))] with N hll0
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (pow_nonneg hll0.le r)
  · filter_upwards [hlog.eventually (eventually_ge_atTop (3 : ℝ)), hll.eventually (eventually_ge_atTop (max 2 (2 * CM))),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hU_tend (1 / 2) (by norm_num))] with N hL3 hll_big hU2
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hll0 : 0 < Real.log (Real.log (N : ℝ)) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hll_big)
    have hlam_ge4 : 4 ≤ lam0 B N := by unfold lam0; have := (le_max_left (2 : ℝ) (2 * CM)).trans hll_big; nlinarith
    have hlam_CM : 2 * CM ≤ lam0 B N := by unfold lam0; have := (le_max_right (2 : ℝ) (2 * CM)).trans hll_big; nlinarith
    have hUsum : ∑ p ∈ U_primes ζ B N, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
      rw [Real.dist_eq] at hU2
      have h1 : (∑ p ∈ U_primes ζ B N, (1 : ℝ) / (p : ℝ)) / Real.log (Real.log (N : ℝ)) ≤ 2 := by
        linarith [(abs_lt.mp hU2).2]
      have h2 := mul_le_mul_of_nonneg_right h1 hll0.le
      rwa [div_mul_cancel₀ _ hll0.ne'] at h2
    have hBk_le : (Bk θ B N r : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
      unfold Bk; rw [ite_eq_left hr]
      have harg : Real.log ((Real.log (N : ℝ)) ^ (θ r) / lam0 B N) / Real.log 2 ≤ Real.log (Real.log (N : ℝ)) := by
        have hθ12 : θ r < 1 / 2 := (hθ_lt r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)).trans (gamma_lt_half r)
        have hdiv : (Real.log (N : ℝ)) ^ (θ r) / lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ r) :=
          div_le_self (Real.rpow_nonneg hL0.le _) (by linarith)
        have hlog1 : Real.log ((Real.log (N : ℝ)) ^ (θ r) / lam0 B N) ≤ (1 / 2) * Real.log (Real.log (N : ℝ)) := by
          calc Real.log ((Real.log (N : ℝ)) ^ (θ r) / lam0 B N)
              ≤ Real.log ((Real.log (N : ℝ)) ^ (θ r)) := Real.log_le_log (by positivity) hdiv
            _ = θ r * Real.log (Real.log (N : ℝ)) := Real.log_rpow hL0 _
            _ ≤ (1 / 2) * Real.log (Real.log (N : ℝ)) := mul_le_mul_of_nonneg_right hθ12.le hll0.le
        have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]; nlinarith
      by_cases hneg : 0 ≤ Real.log ((Real.log (N : ℝ)) ^ (θ r) / lam0 B N) / Real.log 2
      · exact (Nat.floor_le hneg).trans harg
      · rw [Nat.floor_of_nonpos (le_of_not_ge hneg), Nat.cast_zero]; exact hll0.le
    let BadPairs := (Finset.Icc 1 (Bk θ B N r) ×ˢ Finset.Icc 1 (Bk θ B N r)).filter
      (fun ij => ij.1 ≤ ij.2 + 2 ∧ ij.2 ≤ ij.1 + 2)
    have hBadPairs_card : (BadPairs.card : ℝ) ≤ 5 * Real.log (Real.log (N : ℝ)) := by
      have h1 : BadPairs.card ≤ ∑ i₁ ∈ Finset.Icc 1 (Bk θ B N r),
          ((Finset.Icc 1 (Bk θ B N r)).filter (fun i₂ => i₁ ≤ i₂ + 2 ∧ i₂ ≤ i₁ + 2)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_le_card_of_injOn (fun ij => ⟨ij.1, ij.2⟩) ?_ ?_
        · intro ij hij
          obtain ⟨hprod, hgap⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hij)
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
          exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨h1, Finset.mem_filter.mpr ⟨h2, hgap⟩⟩)
        · intro ij₁ _ ij₂ _ heq; exact Prod.ext (congrArg Sigma.fst heq) (by simpa using congrArg Sigma.snd heq)
      have h2 : ∀ i₁ ∈ Finset.Icc 1 (Bk θ B N r),
          ((Finset.Icc 1 (Bk θ B N r)).filter (fun i₂ => i₁ ≤ i₂ + 2 ∧ i₂ ≤ i₁ + 2)).card ≤ 5 := fun i₁ _ => by
        have hsub : (Finset.Icc 1 (Bk θ B N r)).filter (fun i₂ => i₁ ≤ i₂ + 2 ∧ i₂ ≤ i₁ + 2) ⊆
            Finset.Icc (i₁ - 2) (i₁ + 2) := fun i₂ hi₂ => by
          have hgap := (Finset.mem_filter.mp hi₂).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      have h3 : BadPairs.card ≤ 5 * Bk θ B N r := by
        calc BadPairs.card ≤ ∑ _i₁ ∈ Finset.Icc 1 (Bk θ B N r), 5 := h1.trans (Finset.sum_le_sum h2)
          _ = 5 * Bk θ B N r := by rw [Finset.sum_const, Nat.card_Icc]; ring_nf; omega
      calc (BadPairs.card : ℝ) ≤ 5 * (Bk θ B N r : ℝ) := by exact_mod_cast h3
        _ ≤ 5 * Real.log (Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hBk_le (by norm_num)
    let U := U_primes ζ B N
    let Sbad := (U.powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S)
    have hcov_filt : Sbad ⊆ BadPairs.biUnion (fun ij =>
        (((Pblk B N ij.1 ×ˢ Pblk B N ij.2) ×ˢ U.powersetCard (r - 2)).image
          (fun x => ({x.1.1, x.1.2} : Finset ℕ) ∪ x.2)).filter (fun S => S.card = r)) := by
      intro S hS
      obtain ⟨hSp, hnot⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSU, hScard⟩ := Finset.mem_powersetCard.mp hSp
      unfold is3SepBlk at hnot; push Not at hnot
      obtain ⟨i₁, hi₁, i₂, hi₂, p₁, hp₁, p₂, hp₂, hp₁b, hp₂b, hne, hgap1, hgap2⟩ := hnot
      refine Finset.mem_biUnion.mpr ⟨(i₁, i₂),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi₁, hi₂⟩, by omega, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨((p₁, p₂), S \ {p₁, p₂}), ?_, ?_⟩, hScard⟩⟩
      · refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hp₁b, hp₂b⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans hSU, ?_⟩⟩
        have hsub2 : ({p₁, p₂} : Finset ℕ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub2, Finset.card_pair hne, hScard]
      · ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl) | ⟨hx, _⟩) <;> assumption
        · intro hx; by_cases h : x = p₁ ∨ x = p₂
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
    have hbiU_le : ∀ (s : Finset (ℕ × ℕ)) (t : ℕ × ℕ → Finset (Finset ℕ)),
        ∑ S ∈ s.biUnion t, (∏ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
          ∑ x ∈ s, ∑ S ∈ t x, (∏ p ∈ S, (1 : ℝ) / (p : ℝ)) := by
      intro s t
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a u ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have h1 : ∑ S ∈ t a ∪ u.biUnion t, (∏ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
            ∑ S ∈ t a, (∏ p ∈ S, (1 : ℝ) / (p : ℝ)) + ∑ S ∈ u.biUnion t, (∏ p ∈ S, (1 : ℝ) / (p : ℝ)) := by
          have := Finset.sum_union_inter (s₁ := t a) (s₂ := u.biUnion t) (f := fun S => ∏ p ∈ S, (1 : ℝ) / (p : ℝ))
          have hnn : 0 ≤ ∑ S ∈ t a ∩ u.biUnion t, (∏ p ∈ S, (1 : ℝ) / (p : ℝ)) :=
            Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
          linarith
        linarith
    have hper_ij : ∀ ij ∈ BadPairs,
        ∑ S ∈ (((Pblk B N ij.1 ×ˢ Pblk B N ij.2) ×ˢ U.powersetCard (r - 2)).image
            (fun x => ({x.1.1, x.1.2} : Finset ℕ) ∪ x.2)).filter (fun S => S.card = r),
          ∏ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 4 * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 2) := by
      intro ij hij
      have hi₁1 : 1 ≤ ij.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).1).1
      have hi₂1 : 1 ≤ ij.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).2).1
      exact non3Sep_per_pair_le (by omega) (Pblk B N ij.1) (Pblk B N ij.2) U (2 * Real.log (Real.log (N : ℝ)))
        (Pblk_sum_inv_le_two hCM hMert hi₁1 hlam_ge4 hlam_CM)
        (Pblk_sum_inv_le_two hCM hMert hi₂1 hlam_ge4 hlam_CM) hUsum
    have hSbad_le : ∑ S ∈ Sbad, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
        20 * (2 : ℝ) ^ (r - 2) * (Real.log (Real.log (N : ℝ))) ^ (r - 1) := by
      calc ∑ S ∈ Sbad, ∏ p ∈ S, (1 : ℝ) / (p : ℝ)
          ≤ ∑ S ∈ BadPairs.biUnion (fun ij =>
              (((Pblk B N ij.1 ×ˢ Pblk B N ij.2) ×ˢ U.powersetCard (r - 2)).image
                (fun x => ({x.1.1, x.1.2} : Finset ℕ) ∪ x.2)).filter (fun S => S.card = r)),
              ∏ p ∈ S, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov_filt fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
        _ ≤ ∑ ij ∈ BadPairs, ∑ S ∈ (((Pblk B N ij.1 ×ˢ Pblk B N ij.2) ×ˢ U.powersetCard (r - 2)).image
              (fun x => ({x.1.1, x.1.2} : Finset ℕ) ∪ x.2)).filter (fun S => S.card = r),
              ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := hbiU_le BadPairs _
        _ ≤ (BadPairs.card : ℝ) * (4 * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 2)) := by
            simpa using Finset.sum_le_sum hper_ij
        _ ≤ (5 * Real.log (Real.log (N : ℝ))) * (4 * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 2)) :=
            mul_le_mul_of_nonneg_right hBadPairs_card (by positivity)
        _ = 20 * (2 : ℝ) ^ (r - 2) * (Real.log (Real.log (N : ℝ))) ^ (r - 1) := by
            rw [mul_pow, show (Real.log (Real.log (N : ℝ))) ^ (r - 1) =
              Real.log (Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ (r - 2) by
                conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, mul_comm]]
            ring
    have hpow_r : (Real.log (Real.log (N : ℝ))) ^ r =
        (Real.log (Real.log (N : ℝ))) ^ (r - 1) * Real.log (Real.log (N : ℝ)) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    calc (∑ S ∈ Sbad, ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ r
        ≤ (20 * (2 : ℝ) ^ (r - 2) * (Real.log (Real.log (N : ℝ))) ^ (r - 1)) / (Real.log (Real.log (N : ℝ))) ^ r :=
          div_le_div_of_nonneg_right hSbad_le (pow_nonneg hll0.le r)
      _ = (20 * (2 : ℝ) ^ (r - 2)) / Real.log (Real.log (N : ℝ)) := by
          rw [hpow_r]; have h1 : (Real.log (Real.log (N : ℝ))) ^ (r - 1) ≠ 0 := pow_ne_zero _ hll0.ne'
          field_simp [h1, hll0.ne']

/-- Every `a' ∈ Munion` has `¬ isBadOcc r (occ a'.primeFactors)`. -/
private theorem Munion_not_isBadOcc {r N : ℕ} (_hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    {B ζ δd : ℝ} (hB : 0 < B) (hL1 : 1 < Real.log (N : ℝ))
    {a' : ℕ} (ha' : a' ∈ Munion θ B ζ δd r N) (ha'0 : a' ≠ 0) :
    ¬ isBadOcc r (fun i : Fin r => (a'.primeFactors ∩ B_bucket θ B N (i : ℕ)).card) := by
  have hlam0 : 0 < lam0 B N := mul_pos hB (Real.log_pos hL1)
  obtain ⟨k, hk, h1⟩ := Finset.mem_biUnion.mp ha'
  obtain ⟨J, hJ, h2⟩ := Finset.mem_biUnion.mp h1
  obtain ⟨⟨a, d⟩, had, rfl⟩ := Finset.mem_image.mp h2
  obtain ⟨haAJ, _⟩ := Finset.mem_product.mp had
  obtain ⟨hJsub, hJcard, _⟩ := chain_mem_info hJ
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp haAJ
  have hf' := Fintype.mem_piFinset.mp hf
  have hfinj : Function.Injective f := fun i₁ i₂ heq => by
    by_contra hne
    exact Finset.disjoint_left.mp (Pblk_disjoint hlam0 (fun h => hne (Subtype.ext h))) (hf' i₁) (heq ▸ hf' i₂)
  have hsub_pf : Finset.univ.image f ⊆ ((∏ i : J, f i) * d).primeFactors ∩
      (Finset.Icc 1 (Bk θ B N k)).biUnion (Pblk B N) := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    have hpr := (Finset.mem_filter.mp (hf' i)).2.1
    refine Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,
      (Finset.dvd_prod_of_mem f (Finset.mem_univ i)).trans (dvd_mul_right _ _), ha'0⟩,
      Finset.mem_biUnion.mpr ⟨i.1, hJsub i.2, hf' i⟩⟩
  have hcard_ge : k ≤ (((∏ i : J, f i) * d).primeFactors ∩
      (Finset.Icc 1 (Bk θ B N k)).biUnion (Pblk B N)).card := by
    calc k = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe, hJcard]
      _ ≤ _ := Finset.card_le_card hsub_pf
  intro hbad
  have hk_lt := hbad.2 k (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩)
  have hdisj := B_bucket_disjoint (r := r) hθ_mono hL1 hB
  have hpw : ((Finset.univ.filter (fun i : Fin r => (i : ℕ) < k)) : Set (Fin r)).PairwiseDisjoint
      (fun i => ((∏ l : J, f l) * d).primeFactors ∩ B_bucket θ B N (i : ℕ)) :=
    fun i _ j _ hij => (hdisj i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_biUnion hpw, ← Finset.inter_biUnion,
    B_bucket_biUnion_prefix hθ_mono hL1 hB (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2] at hk_lt
  omega

/-- Every 3-separated `S ∈ U_primes.powersetCard r` with `¬ isBadOcc r (occ S)` satisfies `typfamBlk` and `omegaBlk ≤ 1`. -/
theorem good_3sep_typ_and_omega {r N : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    {B ζ : ℝ} (hB : 0 < B) (hL1 : 1 < Real.log (N : ℝ))
    {S : Finset ℕ} (hS : S ∈ (U_primes ζ B N).powersetCard r)
    (h3 : is3SepBlk θ B r N S)
    (hgood : ¬ isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)) :
    let d := ∏ p ∈ S, p
    typfamBlk θ B r N (HnBlk θ B r N d) ∧ ∀ i ∈ Finset.Icc 1 (Bk θ B N r), omegaBlk B N i d ≤ 1 := by
  intro d
  have hlam0 : 0 < lam0 B N := mul_pos hB (Real.log_pos hL1)
  obtain ⟨hSU, hScard⟩ := Finset.mem_powersetCard.mp hS
  have hSpr : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp (hSU hp)).2.1
  have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hSpr p hp).pos
  have hd_pf : d.primeFactors = S := Nat.primeFactors_prod hSpr
  have hom_eq : ∀ i ∈ Finset.Icc 1 (Bk θ B N r), omegaBlk B N i d = (S ∩ Pblk B N i).card := fun i _ => by
    unfold omegaBlk; congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_inter, Pblk, Nat.lt_succ_iff]
    constructor
    · rintro ⟨_, hpr, hlo, hhi, hnd, hpd⟩
      exact ⟨hd_pf ▸ Nat.mem_primeFactors.mpr ⟨hpr, hpd, hd_pos.ne'⟩, Nat.le_floor hhi, hpr, hlo, hhi, hnd⟩
    · rintro ⟨hpS, _, hpr, hlo, hhi, hnd⟩
      have hpd : p ∣ d := Finset.dvd_prod_of_mem _ hpS
      exact ⟨Nat.le_of_dvd hd_pos hpd, hpr, hlo, hhi, hnd, hpd⟩
  have hom_le1 : ∀ i ∈ Finset.Icc 1 (Bk θ B N r), omegaBlk B N i d ≤ 1 := fun i hi => by
    rw [hom_eq i hi]
    refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => ?_
    by_contra hne
    have hgap := h3 i hi i hi p₁ (Finset.mem_inter.mp hp₁).1 p₂ (Finset.mem_inter.mp hp₂).1
      (Finset.mem_inter.mp hp₁).2 (Finset.mem_inter.mp hp₂).2 hne
    omega
  refine ⟨?_, hom_le1⟩
  have hsum_le : ∑ i : Fin r, (S ∩ B_bucket θ B N (i : ℕ)).card ≤ r := by
    have hdisj := B_bucket_disjoint (r := r) hθ_mono hL1 hB
    have hpw : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint (fun i => S ∩ B_bucket θ B N (i : ℕ)) :=
      fun i _ j _ hij => (hdisj i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_biUnion hpw, ← hScard]
    exact Finset.card_le_card fun p hp => by
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp; exact (Finset.mem_inter.mp hi).1
  unfold isBadOcc at hgood; push Not at hgood
  obtain ⟨k, hk, hk_le⟩ := hgood hsum_le
  have hk7 : 7 ≤ k := by
    by_contra hlt; rw [not_le] at hlt
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin r => (i : ℕ) < k), (S ∩ B_bucket θ B N (i : ℕ)).card = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hi6 : (i : ℕ) < 6 := by have := (Finset.mem_filter.mp hi).2; omega
        unfold B_bucket; rw [ite_eq_left hi6, Finset.inter_empty, Finset.card_empty]
    have := (Finset.mem_Icc.mp hk).1; omega
  have hkr : k ≤ r := (Finset.mem_Icc.mp hk).2
  have hdisj := B_bucket_disjoint (r := r) hθ_mono hL1 hB
  have hpw : ((Finset.univ.filter (fun i : Fin r => (i : ℕ) < k)) : Set (Fin r)).PairwiseDisjoint
      (fun i => S ∩ B_bucket θ B N (i : ℕ)) :=
    fun i _ j _ hij => (hdisj i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_biUnion hpw, ← Finset.inter_biUnion, B_bucket_biUnion_prefix hθ_mono hL1 hB hk7 hkr] at hk_le
  -- `HnBlk θ B r N d` is 3-spaced, and `#(HnBlk ∩ Icc 1 (Bk k)) = #(S ∩ (Icc 1 (Bk k)).biUnion Pblk) ≥ k`
  set H := HnBlk θ B r N d
  have hH_3sep : ∀ i₁ ∈ H, ∀ i₂ ∈ H, i₁ ≠ i₂ → 3 ≤ i₁ - i₂ ∨ 3 ≤ i₂ - i₁ := by
    intro i₁ hi₁ i₂ hi₂ hne
    obtain ⟨hi₁I, hom₁⟩ := Finset.mem_filter.mp hi₁
    obtain ⟨hi₂I, hom₂⟩ := Finset.mem_filter.mp hi₂
    rw [hom_eq i₁ hi₁I] at hom₁; rw [hom_eq i₂ hi₂I] at hom₂
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ Pblk B N i₁).card)
    obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ Pblk B N i₂).card)
    have hpne : p₁ ≠ p₂ := fun heq =>
      Finset.disjoint_left.mp (Pblk_disjoint hlam0 hne) (Finset.mem_inter.mp hp₁).2 (heq ▸ (Finset.mem_inter.mp hp₂).2)
    exact h3 i₁ hi₁I i₂ hi₂I p₁ (Finset.mem_inter.mp hp₁).1 p₂ (Finset.mem_inter.mp hp₂).1
      (Finset.mem_inter.mp hp₁).2 (Finset.mem_inter.mp hp₂).2 hpne
  have hBk_kr : Bk θ B N k ≤ Bk θ B N r := by
    have hθ_le : ∀ a b : ℕ, 7 ≤ a → a ≤ b → b ≤ r → θ a ≤ θ b := by
      intro a b ha hab hbr
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ b hab ih => exact (ih (by omega)).trans (hθ_mono b (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    exact Bk_mono_loc hk7 hkr (hθ_le k r hk7 hkr le_rfl) hL1 hB
  have hHk_card : k ≤ (H.filter (fun i => i ≤ Bk θ B N k)).card := by
    refine hk_le.trans ?_
    have hpart : (S ∩ (Finset.Icc 1 (Bk θ B N k)).biUnion (Pblk B N)) =
        (H.filter (fun i => i ≤ Bk θ B N k)).biUnion (fun i => S ∩ Pblk B N i) := by
      ext p; simp only [H, HnBlk, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hpS, i, ⟨hi1, hik⟩, hpi⟩
        have hiI : i ∈ Finset.Icc 1 (Bk θ B N r) := Finset.mem_Icc.mpr ⟨hi1, hik.trans hBk_kr⟩
        refine ⟨i, ⟨⟨⟨hi1, hik.trans hBk_kr⟩, ?_⟩, hik⟩, hpS, hpi⟩
        rw [hom_eq i hiI]; exact Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨hpS, hpi⟩⟩
      · rintro ⟨i, ⟨⟨⟨hi1, _⟩, _⟩, hik⟩, hpS, hpi⟩
        exact ⟨hpS, i, ⟨hi1, hik⟩, hpi⟩
    rw [hpart]
    calc ((H.filter (fun i => i ≤ Bk θ B N k)).biUnion (fun i => S ∩ Pblk B N i)).card
        ≤ ∑ i ∈ H.filter (fun i => i ≤ Bk θ B N k), (S ∩ Pblk B N i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ H.filter (fun i => i ≤ Bk θ B N k), 1 := Finset.sum_le_sum fun i hi => by
            have hiI := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
            rw [← hom_eq i hiI]; exact hom_le1 i hiI
      _ = (H.filter (fun i => i ≤ Bk θ B N k)).card := by simp
  have hHcard : k ≤ H.card := hHk_card.trans (Finset.card_le_card (Finset.filter_subset _ _))
  refine ⟨k, Finset.mem_Icc.mpr ⟨hk7, hkr⟩, ?_, ?_⟩
  · intro t ht
    have htk : t < k := Finset.mem_range.mp ht
    rw [gsBlk_eq_orderEmb H hH_3sep t (lt_of_lt_of_le htk hHcard)]
    exact Finset.orderEmbOfFin_mem H rfl _
  · rw [gsBlk_eq_orderEmb H hH_3sep (k - 1) (by omega)]
    by_contra hgt; rw [not_le] at hgt
    set e := H.orderEmbOfFin rfl
    have hsub : H.filter (fun i => i ≤ Bk θ B N k) ⊆
        (Finset.univ.filter (fun s : Fin H.card => (s : ℕ) < k - 1)).image e := by
      intro x hx
      obtain ⟨hxH, hxk⟩ := Finset.mem_filter.mp hx
      have hrange : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxH
      obtain ⟨s, rfl⟩ := hrange
      refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩, rfl⟩
      by_contra hge; rw [not_lt] at hge
      have hle : e ⟨k - 1, by omega⟩ ≤ e s := e.monotone (show (⟨k - 1, by omega⟩ : Fin H.card) ≤ s from hge)
      omega
    have hle_card := (Finset.card_le_card hsub).trans Finset.card_image_le
    have hfin_card : (Finset.univ.filter (fun s : Fin H.card => (s : ℕ) < k - 1)).card ≤ k - 1 := by
      have hinj : (Finset.univ.filter (fun s : Fin H.card => (s : ℕ) < k - 1)).card ≤ (Finset.range (k - 1)).card :=
        Finset.card_le_card_of_injOn (fun s : Fin H.card => (s : ℕ))
          (fun s hs => Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2))
          (fun s₁ _ s₂ _ h => Fin.ext h)
      simpa [Finset.card_range] using hinj
    omega

/-- Asymptotic evaluation of `∑_{a' ∈ Munion} 1 / φ(a')` matching `multinomGood r θ * (log log N)^r / r!`. -/
theorem sum_inv_totient_Munion_close {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ0 : ∀ k < 7, θ k = 0) (hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k)
    (hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k)
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ ζ₀ : ℝ, (1 : ℝ) / 2 ≤ ζ₀ ∧ ζ₀ < 1 ∧ ∀ ζ : ℝ, ζ₀ ≤ ζ → ζ < 1 →
      ∀ B δd : ℝ, 12 ≤ B → 0 < δd → δd ≤ 1 / 200 →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          |∑ a' ∈ Munion θ B ζ δd r N, (1 : ℝ) / (Nat.totient a' : ℝ) -
            multinomGood r θ * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)| ≤
              τ * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) := by
  -- Continuity in `ζ` at `1` of the multinomial good-occupancy sum
  let Mgood : ℝ → ℝ := fun ζ =>
    ∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (r + 1)),
      if (∑ i : Fin r, v i) ≤ r ∧ ¬ isBadOcc r v then
        multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (ζ - θ r) v
      else 0
  have hcont : Continuous Mgood := by
    unfold Mgood multinomTerm
    refine continuous_finset_sum_es _ _ fun v _ => ?_
    by_cases h : (∑ i : Fin r, v i) ≤ r ∧ ¬ isBadOcc r v
    · simp only [ite_eq_left h]; fun_prop
    · simp only [ite_eq_right h]; exact continuous_const
  obtain ⟨δζ, hδζ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 1)) (τ / 4) (by positivity)
  let ζ₀ := max ((1 : ℝ) / 2) (1 - min (δζ / 2) (1 / 4))
  refine ⟨ζ₀, le_max_left _ _, max_lt (by norm_num) (by linarith [lt_min (by positivity : 0 < δζ / 2) (by norm_num : (0 : ℝ) < 1 / 4)]),
    fun ζ hζ₀ hζ1 B δd hB hδ0 hδhi => ?_⟩
  have hζlo : (1 : ℝ) / 2 ≤ ζ := (le_max_left _ _).trans hζ₀
  have hMdiff : |Mgood ζ - multinomGood r θ| ≤ τ / 4 := by
    have hdist : dist ζ 1 < δζ := by
      rw [Real.dist_eq, abs_of_neg (by linarith : ζ - 1 < 0)]
      have h1 : 1 - min (δζ / 2) (1 / 4) ≤ ζ := (le_max_right _ _).trans hζ₀
      linarith [min_le_left (δζ / 2) (1 / 4)]
    have hb := hball hdist
    rw [Real.dist_eq] at hb
    exact hb.le
  obtain ⟨N_mu, hMu⟩ := Munion_properties hr hθ_pos hθ_lt hθ_mono hB hζlo hζ1 hδ0 hδhi (η := 1 / 4) (by norm_num) le_rfl
  have hocc_tend := tendsto_powersetCard_occ_sum hr hθ0 hθ_pos hθ_lt hθ_mono (by linarith : 2 ≤ B) hζlo (fun v => ¬ isBadOcc r v)
  have h3sep_tend := tendsto_non3Sep_zero hr hθ_pos hθ_lt (by linarith : 2 ≤ B) hζlo hζ1
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  -- Totient factor `(1 + 2 / (L^B - 1))^r - 1 → 0`
  have htot_tend : Tendsto (fun N : ℕ => (1 + 2 / ((Real.log (N : ℝ)) ^ B - 1)) ^ r - 1) atTop (nhds 0) := by
    have hLB : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ B - 1) atTop atTop :=
      ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < B)).comp hlog).atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun N : ℕ => 2 / ((Real.log (N : ℝ)) ^ B - 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hLB
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hdiv).pow r).sub (tendsto_const_nhds (x := (1 : ℝ)))
  -- `r * L^ζ ≤ δd * L` eventually (so every `S ∈ U_primes.powersetCard r` has `∏ p ≤ N^δd`)
  have hrz : ∀ᶠ N : ℕ in atTop, (r : ℝ) * (Real.log (N : ℝ)) ^ ζ ≤ δd * Real.log (N : ℝ) := by
    have h1 := ((tendsto_rpow_atTop (show 0 < 1 - ζ by linarith)).comp hlog).eventually (eventually_ge_atTop ((r : ℝ) / δd))
    filter_upwards [h1, hlog.eventually (eventually_gt_atTop (0 : ℝ))] with N hN hL0
    dsimp only [Function.comp_apply] at hN
    have h2 := mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hL0.le ζ)
    rw [← Real.rpow_add hL0, sub_add_cancel, Real.rpow_one] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hδ0.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hδ0.ne'] at h3
  have hMgood_nn : 0 ≤ Mgood ζ := by
    unfold Mgood multinomTerm
    refine Finset.sum_nonneg fun v _ => ?_
    split_ifs with hv
    · have hθ_le : ∀ i : Fin r, 0 ≤ θ ((i : ℕ) + 1) - θ (i : ℕ) := fun i => by
        by_cases h6 : (i : ℕ) < 6
        · rw [hθ0 ((i : ℕ) + 1) (by omega), hθ0 (i : ℕ) (by omega)]; norm_num
        · by_cases heq : (i : ℕ) = 6
          · rw [heq, hθ0 6 (by norm_num), sub_zero]; exact (hθ_pos 7 (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)).le
          · linarith [hθ_mono (i : ℕ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      have hζθ : 0 ≤ ζ - θ r := by linarith [hθ_lt r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩), gamma_lt_half r]
      exact mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => pow_nonneg (hθ_le i) _)) (pow_nonneg hζθ _)
    · exact le_rfl
  have hM_bound : Mgood ζ + τ / 4 + 1 > 0 := by positivity
  have hcomb : ∀ᶠ N : ℕ in atTop,
      |∑ a' ∈ Munion θ B ζ δd r N, (1 : ℝ) / (Nat.totient a' : ℝ) -
        multinomGood r θ * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)| ≤
          τ * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) := by
    filter_upwards [eventually_ge_atTop (max N_mu 10), hlog.eventually (eventually_ge_atTop (3 : ℝ)),
      hll.eventually (eventually_gt_atTop (0 : ℝ)), hrz,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hocc_tend (τ / 4) (by positivity)),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp h3sep_tend (τ / (4 * (Nat.factorial r : ℝ))) (by positivity)),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp htot_tend (τ / (4 * (Mgood ζ + τ / 4 + 1))) (by positivity))] with
      N hN hL3 hll0 hrzN hocc h3s htot
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
    obtain ⟨hMGood, _, _, _, _, hCov⟩ := hMu N ((le_max_left _ _).trans hN)
    set M := Munion θ B ζ δd r N
    set Gset := ((U_primes ζ B N).powersetCard r).filter
      (fun S => ¬ isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card))
    set Bad3 := ((U_primes ζ B N).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S)
    have hexp_lam : Real.exp (lam0 B N) = (Real.log (N : ℝ)) ^ B := by
      unfold lam0; rw [Real.rpow_def_of_pos hL0, mul_comm]
    -- Upper bound: `∑_{M} 1/a' ≤ ∑_{Gset} ∏ 1/p`
    have hM_le_G : ∑ a' ∈ M, (1 : ℝ) / (a' : ℝ) ≤ ∑ S ∈ Gset, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      have hinj : Set.InjOn Nat.primeFactors (↑M : Set ℕ) := fun a₁ ha₁ a₂ ha₂ heq => by
        rw [← Nat.prod_primeFactors_of_squarefree (hMGood.sqf a₁ ha₁),
          ← Nat.prod_primeFactors_of_squarefree (hMGood.sqf a₂ ha₂), heq]
      have hsub : M.image Nat.primeFactors ⊆ Gset := fun S hS => by
        obtain ⟨a', ha'M, rfl⟩ := Finset.mem_image.mp hS
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun p hp => ?_, hMGood.card_pf a' ha'M⟩,
          Munion_not_isBadOcc hr hθ_mono (by linarith) (by linarith) ha'M (by have := hMGood.pos a' ha'M; omega)⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hlo := hMGood.pf_lo a' ha'M p hp; rw [← hexp_lam] at hlo
        have hhi := hMGood.pf_hi a' ha'M p hp
        have hnd : ¬ p ∣ N := fun hdiv => hpr.ne_one (Nat.eq_one_of_dvd_coprimes (hMGood.cop a' ha'M) (Nat.dvd_of_mem_primeFactors hp) hdiv)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, Nat.le_floor hhi⟩, hpr, hlo, hnd⟩
      have heq : ∑ a' ∈ M, (1 : ℝ) / (a' : ℝ) = ∑ S ∈ M.image Nat.primeFactors, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun a' ha' => ?_
        rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree (hMGood.sqf a' ha')]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
    -- Lower bound: `∑_{Gset} ∏ 1/p - ∑_{Bad3} ∏ 1/p ≤ ∑_{M} 1/a'`
    have hG_le_M : ∑ S ∈ Gset, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) - ∑ S ∈ Bad3, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
        ∑ a' ∈ M, (1 : ℝ) / (a' : ℝ) := by
      set G3 := Gset.filter (is3SepBlk θ B r N)
      have hG3_diff : ∑ S ∈ Gset, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) - ∑ S ∈ Bad3, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
          ∑ S ∈ G3, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
        have hsp := Finset.sum_filter_add_sum_filter_not Gset (is3SepBlk θ B r N) (fun S => ∏ p ∈ S, (1 : ℝ) / (p : ℝ))
        have hsub : Gset.filter (fun S => ¬ is3SepBlk θ B r N S) ⊆ Bad3 := fun S hS =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1, (Finset.mem_filter.mp hS).2⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun S : Finset ℕ => ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) hsub
          fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
        linarith
      refine hG3_diff.trans ?_
      have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (↑G3 : Set (Finset ℕ)) := fun S₁ hS₁ S₂ hS₂ heq => by
        dsimp only at heq
        have hpr₁ : ∀ p ∈ S₁, p.Prime := fun p hp =>
          (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).1).1 hp)).2.1
        have hpr₂ : ∀ p ∈ S₂, p.Prime := fun p hp =>
          (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂).1).1).1 hp)).2.1
        rw [← Nat.primeFactors_prod hpr₁, ← Nat.primeFactors_prod hpr₂, heq]
      have hsub : G3.image (fun S : Finset ℕ => ∏ p ∈ S, p) ⊆ M := fun d hd => by
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hSG, hS3⟩ := Finset.mem_filter.mp hS
        obtain ⟨hSp, hSgood⟩ := Finset.mem_filter.mp hSG
        obtain ⟨hSU, hScard⟩ := Finset.mem_powersetCard.mp hSp
        have hSpr : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp (hSU hp)).2.1
        have hd_pf : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod hSpr
        have hd_sqf : Squarefree (∏ p ∈ S, p) := by
          have := Nat.squarefree_prod_primeFactors (∏ p ∈ S, p); rwa [hd_pf] at this
        have hd_pos : 1 ≤ ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hSpr p hp).pos
        have hd_cop : Nat.Coprime (∏ p ∈ S, p) N := Nat.Coprime.prod_left fun p hp =>
          (hSpr p hp).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp (hSU hp)).2.2.2
        have hd_leδ : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) ^ δd := by
          rw [Nat.cast_prod]
          calc ∏ p ∈ S, (p : ℝ) ≤ ∏ _p ∈ S, KcSieveInterior.zz ζ N := by
                refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
                exact (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp (hSU hp)).1).2
            _ = (KcSieveInterior.zz ζ N) ^ r := by rw [Finset.prod_const, hScard]
            _ = Real.exp ((r : ℝ) * (Real.log (N : ℝ)) ^ ζ) := by
                unfold KcSieveInterior.zz KcSieveParameters.cutoff; rw [← Real.exp_nat_mul]
            _ ≤ Real.exp (δd * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hrzN
            _ = (N : ℝ) ^ δd := by rw [Real.rpow_def_of_pos hN0, mul_comm]
        have hd_pf_rng : ∀ p ∈ (∏ p ∈ S, p).primeFactors, Real.exp (lam0 B N) < (p : ℝ) ∧ (p : ℝ) ≤ KcSieveInterior.zz ζ N := by
          intro p hp; rw [hd_pf] at hp
          have hmem := Finset.mem_filter.mp (hSU hp)
          exact ⟨hmem.2.2.1, (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hmem.1).2⟩
        obtain ⟨htyp, hom⟩ := good_3sep_typ_and_omega hr hθ_mono (by linarith) (by linarith) hSp hS3 hSgood
        exact hCov (∏ p ∈ S, p) hd_pos hd_leδ hd_cop hd_sqf (by rw [hd_pf, hScard]) hd_pf_rng htyp hom
      have heq : ∑ S ∈ G3, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) = ∑ a' ∈ G3.image (fun S : Finset ℕ => ∏ p ∈ S, p), (1 : ℝ) / (a' : ℝ) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    -- Compare `1 / φ(a')` with `1 / a'`
    have hLB_gt1 : 1 < (Real.log (N : ℝ)) ^ B := by
      have : (3 : ℝ) ^ (12 : ℝ) ≤ (Real.log (N : ℝ)) ^ B :=
        (Real.rpow_le_rpow (by norm_num) hL3 (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hB)
      linarith [show (3 : ℝ) ^ (12 : ℝ) = 531441 by norm_num]
    have htot_lo : ∑ a' ∈ M, (1 : ℝ) / (a' : ℝ) ≤ ∑ a' ∈ M, (1 : ℝ) / (Nat.totient a' : ℝ) :=
      Finset.sum_le_sum fun a' ha' => one_div_le_one_div_of_le
        (by exact_mod_cast Nat.totient_pos.mpr (hMGood.pos a' ha')) (by exact_mod_cast Nat.totient_le a')
    have htot_hi : ∑ a' ∈ M, (1 : ℝ) / (Nat.totient a' : ℝ) ≤
        (1 + 2 / ((Real.log (N : ℝ)) ^ B - 1)) ^ r * ∑ a' ∈ M, (1 : ℝ) / (a' : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a' ha' => ?_
      have hsq := hMGood.sqf a' ha'
      have hpr : ∀ p ∈ a'.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
      have hφ : (Nat.totient a' : ℝ) = ∏ p ∈ a'.primeFactors, ((p : ℝ) - 1) := by
        have h1 := totient_prod_primes a'.primeFactors hpr
        rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
        rw [h1, Nat.cast_prod]
        exact Finset.prod_congr rfl fun p hp => by
          have hp1 : 1 ≤ p := (hpr p hp).one_lt.le
          rw [Nat.cast_sub hp1, Nat.cast_one]
      have ha'_eq : (a' : ℝ) = ∏ p ∈ a'.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
      have hφ_inv : (1 : ℝ) / (Nat.totient a' : ℝ) = ∏ p ∈ a'.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
        rw [hφ, Finset.prod_div_distrib, Finset.prod_const_one]
      have ha'_inv : (1 : ℝ) / (a' : ℝ) = ∏ p ∈ a'.primeFactors, (1 : ℝ) / (p : ℝ) := by
        rw [ha'_eq, Finset.prod_div_distrib, Finset.prod_const_one]
      rw [hφ_inv, ha'_inv]
      have hprod_le : ∏ p ∈ a'.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) ≤
          ∏ p ∈ a'.primeFactors, ((1 + 2 / ((Real.log (N : ℝ)) ^ B - 1)) * ((1 : ℝ) / (p : ℝ))) := by
        refine Finset.prod_le_prod₀ (fun p hp => by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hpr p hp).two_le
          exact div_nonneg zero_le_one (by linarith)) fun p hp => ?_
        have hlo := hMGood.pf_lo a' ha' p hp
        have hp1 : 0 < (p : ℝ) - 1 := by linarith
        have hp0 : 0 < (p : ℝ) := by linarith
        have h1 : (1 : ℝ) / ((p : ℝ) - 1) = (1 + 1 / ((p : ℝ) - 1)) * ((1 : ℝ) / (p : ℝ)) := by
          field_simp [hp1.ne', hp0.ne']; ring
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h2 : 1 / ((p : ℝ) - 1) ≤ 2 / ((Real.log (N : ℝ)) ^ B - 1) := by
          rw [div_le_div_iff₀ hp1 (by linarith)]; linarith
        linarith
      rw [Finset.prod_mul_distrib, Finset.prod_const, hMGood.card_pf a' ha'] at hprod_le
      exact hprod_le
    -- Combine all 4 error pieces (`τ/4 + τ/4 + τ/4 + τ/4 = τ`)!
    set Lr := (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)
    have hLr_pos : 0 < Lr := by positivity
    have hfac_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := by positivity
    rw [Real.dist_eq] at hocc h3s htot
    have hG_close : |∑ S ∈ Gset, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) - Mgood ζ * Lr| ≤ (τ / 4) * Lr := by
      have hrew : (Nat.factorial r : ℝ) * (∑ S ∈ Gset, ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ r - Mgood ζ =
          (∑ S ∈ Gset, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) - Mgood ζ * Lr) / Lr := by
        dsimp only [Lr]; field_simp [hfac_pos.ne', (pow_pos hll0 r).ne']
      rw [hrew, abs_div, abs_of_pos hLr_pos, div_lt_iff₀ hLr_pos] at hocc
      exact hocc.le
    have hBad3_le : ∑ S ∈ Bad3, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ (τ / 4) * Lr := by
      rw [sub_zero, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (pow_nonneg hll0.le r))] at h3s
      have h1 := (div_lt_iff₀ (pow_pos hll0 r)).mp h3s
      have h2 : τ / (4 * (Nat.factorial r : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ r = (τ / 4) * Lr := by
        dsimp only [Lr]; ring
      linarith
    have hM_upper : ∑ a' ∈ M, (1 : ℝ) / (a' : ℝ) ≤ (Mgood ζ + τ / 4) * Lr := by
      have := (abs_le.mp hG_close).2; linarith
    have hM_lower : (Mgood ζ - τ / 2) * Lr ≤ ∑ a' ∈ M, (1 : ℝ) / (a' : ℝ) := by
      have := (abs_le.mp hG_close).1; linarith
    have htot_diff : ((1 + 2 / ((Real.log (N : ℝ)) ^ B - 1)) ^ r - 1) * (∑ a' ∈ M, (1 : ℝ) / (a' : ℝ)) ≤ (τ / 4) * Lr := by
      have h1 : (1 + 2 / ((Real.log (N : ℝ)) ^ B - 1)) ^ r - 1 ≤ τ / (4 * (Mgood ζ + τ / 4 + 1)) := by
        rw [sub_zero] at htot; exact (le_abs_self _).trans htot.le
      have h2 : 0 ≤ (1 + 2 / ((Real.log (N : ℝ)) ^ B - 1)) ^ r - 1 := by
        have hge : 1 ≤ 1 + 2 / ((Real.log (N : ℝ)) ^ B - 1) := by
          have : 0 ≤ 2 / ((Real.log (N : ℝ)) ^ B - 1) := div_nonneg (by norm_num) (by linarith)
          linarith
        linarith [one_le_pow₀ hge (n := r)]
      calc _ ≤ (τ / (4 * (Mgood ζ + τ / 4 + 1))) * ((Mgood ζ + τ / 4) * Lr) :=
            mul_le_mul h1 hM_upper (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ ≤ (τ / (4 * (Mgood ζ + τ / 4 + 1))) * ((Mgood ζ + τ / 4 + 1) * Lr) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hLr_pos.le) (by positivity)
        _ = (τ / 4) * Lr := by field_simp [hM_bound.ne']
    have hMdiff_Lr : |Mgood ζ - multinomGood r θ| * Lr ≤ (τ / 4) * Lr :=
      mul_le_mul_of_nonneg_right hMdiff hLr_pos.le
    have hMd := abs_le.mp hMdiff
    have hmul_lo : (multinomGood r θ - τ / 4) * Lr ≤ Mgood ζ * Lr :=
      mul_le_mul_of_nonneg_right (by linarith) hLr_pos.le
    have hmul_hi : Mgood ζ * Lr ≤ (multinomGood r θ + τ / 4) * Lr :=
      mul_le_mul_of_nonneg_right (by linarith) hLr_pos.le
    have hrew_goal : multinomGood r θ * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) = multinomGood r θ * Lr := by
      dsimp only [Lr]; ring
    have hrew_rhs : τ * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) = τ * Lr := by
      dsimp only [Lr]; ring
    rw [hrew_goal, hrew_rhs, abs_le]
    constructor <;> linarith
  exact eventually_atTop.mp hcomb


end

end KcOmegaBH
