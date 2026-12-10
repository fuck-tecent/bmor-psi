import Mathlib
import Conjectures.Goldbach.KcOmegaShiftEvenBetahat.TypeIGeneral
import Conjectures.Goldbach.KcOmegaShiftEvenBetahat.TypeIIChains
import Conjectures.Goldbach.KcOmegaShiftEvenBetahat.MainCount
import Conjectures.Goldbach.KcOmegaShiftOddBetahat.SieveOdd

/-!
# Main interior count for fixed even shift `b` via Vaughan, Type I, and Type II chains

Combines `TypeIGeneral`, `TypeIIChains`, `KcShiftP71.vaughanRough`, `KcOmegaBH.Munion_properties`,
and Mathlib's unconditional PNT (`Chebyshev.tendsto_theta_div_atTop`) to sandwich `Mid.card`
for fixed even nonzero shift `b`.
-/

namespace KcOmegaShiftOdd

open Real Filter Topology Finset KcShiftP71 KcShiftSharp KcOmegaShiftEven
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Exact identity `markSet71 = Pblk` and `Aset71 = AJBlk` at `N = Naux b x` -/

private theorem not_dvd_Naux_of_gt_two (b : ℤ) (x p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    ¬ ((p : ℤ) ∣ (Naux b x : ℤ)) := by
  intro hdvd
  have hdvdN : p ∣ Naux b x := Int.natCast_dvd_natCast.mp hdvd
  unfold Naux at hdvdN
  have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvdN
  have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd2
  omega

private theorem markSet71_lamOfChain_eq_Pblk {b : ℤ} {θ : ℕ → ℝ} {B : ℝ} {x k : ℕ}
    (hk : 7 ≤ k) (hL1 : 1 < Real.log (Naux b x : ℝ)) (hB : 0 < B)
    (hlam2 : (2 : ℝ) ≤ Real.exp (lam0 B (Naux b x)))
    {J : Finset ℕ} (hJ : J ∈ chainsBlk θ B (Naux b x) k) (m : Fin k) :
    let hcard := (chain_mem_info hJ).2.1
    markSet71 k (lamOfChain B (Naux b x) k J hcard) m = Pblk B (Naux b x) (J.orderEmbOfFin hcard m) := by
  intro hcard
  set N := Naux b x
  set lam := lamOfChain B N k J hcard
  set i := J.orderEmbOfFin hcard m
  have hsub := (chain_mem_info hJ).1
  have hlam0 : 0 < lam0 B N := mul_pos hB (Real.log_pos hL1)
  have hi_mem : i ∈ J := Finset.orderEmbOfFin_mem J hcard m
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (hsub hi_mem)).1
  have hlam_m : lam ((m : ℕ) + 1) = ((2 : ℕ) ^ (i - 1) : ℝ) * lam0 B N := by
    dsimp only [lam, lamOfChain]
    rw [dite_eq_left (show 1 ≤ (m : ℕ) + 1 ∧ (m : ℕ) + 1 ≤ k by omega)]
    have hidx : (⟨(m : ℕ) + 1 - 1, by omega⟩ : Fin k) = m := Fin.ext (Nat.add_sub_cancel _ 1)
    rw [hidx]; push_cast; rfl
  have h2lam_m : 2 * lam ((m : ℕ) + 1) = ((2 : ℕ) ^ i : ℝ) * lam0 B N := by
    rw [hlam_m]; push_cast
    have hpow : (2 : ℝ) * (2 : ℝ) ^ (i - 1) = (2 : ℝ) ^ i := by
      conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
    rw [← mul_assoc, hpow]
  have hlam_le_k : lam ((m : ℕ) + 1) ≤ lam k := by
    dsimp only [lam, lamOfChain]
    rw [dite_eq_left (show 1 ≤ (m : ℕ) + 1 ∧ (m : ℕ) + 1 ≤ k by omega),
      dite_eq_left (show 1 ≤ k ∧ k ≤ k by omega)]
    have hidx1 : (⟨(m : ℕ) + 1 - 1, by omega⟩ : Fin k) = m := Fin.ext (Nat.add_sub_cancel _ 1)
    rw [hidx1]
    have hle_fin : m ≤ (⟨k - 1, by omega⟩ : Fin k) := by simp [Fin.le_def]; omega
    have hle_i : i ≤ J.orderEmbOfFin hcard ⟨k - 1, by omega⟩ := (J.orderEmbOfFin hcard).monotone hle_fin
    have hpow : (2 : ℝ) ^ (i - 1) ≤ (2 : ℝ) ^ ((J.orderEmbOfFin hcard ⟨k - 1, by omega⟩ : ℕ) - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right hpow hlam0.le
  have hlam0_le : lam0 B N ≤ lam ((m : ℕ) + 1) := by
    rw [hlam_m]; push_cast
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (i - 1) := one_le_pow₀ (by norm_num)
    nlinarith
  ext p
  simp only [markSet71, Pblk, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]
  change ((1 ≤ p ∧ p ≤ Nat.ceil (Real.exp (2 * lam k))) ∧ Nat.Prime p ∧
      Real.exp (lam ((m : ℕ) + 1)) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * lam ((m : ℕ) + 1))) ↔
    (p ≤ Nat.floor (Real.exp (((2 : ℕ) ^ i : ℝ) * lam0 B N)) ∧ Nat.Prime p ∧
      Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lam0 B N) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lam0 B N) ∧ ¬ ((p : ℤ) ∣ (N : ℤ)))
  rw [h2lam_m, hlam_m]
  constructor
  · rintro ⟨_, hp, hlo, hhi⟩
    have hp2 : 2 < p := by
      have h1 : (2 : ℝ) < (p : ℝ) := lt_of_le_of_lt (hlam2.trans (Real.exp_le_exp.mpr hlam0_le)) (by rw [hlam_m]; exact hlo)
      exact_mod_cast h1
    exact ⟨Nat.le_floor hhi, hp, hlo, hhi, not_dvd_Naux_of_gt_two b x p hp hp2⟩
  · rintro ⟨_, hp, hlo, hhi, _⟩
    have hhi_k : (p : ℝ) ≤ Real.exp (2 * lam k) :=
      hhi.trans (Real.exp_le_exp.mpr (by rw [← h2lam_m]; linarith))
    exact ⟨⟨hp.one_lt.le, Nat.le_ceil _ |> fun h => by exact_mod_cast (hhi_k.trans h)⟩, hp, hlo, hhi⟩

private theorem Aset71_lamOfChain_eq_AJBlk {b : ℤ} {θ : ℕ → ℝ} {B : ℝ} {x k : ℕ}
    (hk : 7 ≤ k) (hL1 : 1 < Real.log (Naux b x : ℝ)) (hB : 0 < B)
    (hlam2 : (2 : ℝ) ≤ Real.exp (lam0 B (Naux b x)))
    {J : Finset ℕ} (hJ : J ∈ chainsBlk θ B (Naux b x) k) :
    let hcard := (chain_mem_info hJ).2.1
    Aset71 k (lamOfChain B (Naux b x) k J hcard) = AJBlk B (Naux b x) J := by
  intro hcard
  set N := Naux b x
  set lam := lamOfChain B N k J hcard
  have hlam0 : 0 < lam0 B N := mul_pos hB (Real.log_pos hL1)
  have hmark : ∀ m : Fin k, markSet71 k lam m = Pblk B N (J.orderEmbOfFin hcard m) :=
    fun m => markSet71_lamOfChain_eq_Pblk hk hL1 hB hlam2 hJ m
  have hdisj : ∀ m₁ m₂ : Fin k, m₁ ≠ m₂ → Disjoint (markSet71 k lam m₁) (markSet71 k lam m₂) := by
    intro m₁ m₂ hne
    rw [hmark m₁, hmark m₂]
    exact Pblk_disjoint hlam0 (fun h => hne ((J.orderEmbOfFin hcard).injective h))
  ext a
  constructor
  · intro ha
    obtain ⟨_, hsq, hpf_card, huniq⟩ := Finset.mem_filter.mp ha
    have hex : ∀ m : Fin k, ∃ p, a.primeFactors.filter (fun ℓ => ℓ ∈ markSet71 k lam m) = {p} :=
      fun m => Finset.card_eq_one.mp (huniq m)
    choose g hg using hex
    have hg_mem : ∀ m : Fin k, g m ∈ a.primeFactors ∧ g m ∈ markSet71 k lam m := fun m => by
      have h1 : g m ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ markSet71 k lam m) := by rw [hg m]; simp
      exact Finset.mem_filter.mp h1
    have hg_inj : Function.Injective g := fun m₁ m₂ heq => by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj m₁ m₂ hne) (hg_mem m₁).2 (heq ▸ (hg_mem m₂).2)
    have hpf_eq : Finset.univ.image g = a.primeFactors := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hp; exact (hg_mem m).1
      · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin, hpf_card]
    let e := J.orderIsoOfFin hcard
    let f : J → ℕ := fun i => g (e.symm i)
    refine Finset.mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
    · have h1 := (hg_mem (e.symm i)).2
      rw [hmark (e.symm i)] at h1
      have h2 : J.orderEmbOfFin hcard (e.symm i) = (i : ℕ) := by
        change (e (e.symm i) : ℕ) = (i : ℕ); simp
      rwa [h2] at h1
    · calc ∏ i : J, f i = ∏ m : Fin k, g m :=
            Fintype.prod_equiv e.symm f g (fun _ => rfl)
        _ = ∏ p ∈ Finset.univ.image g, p := (Finset.prod_image (f := fun p : ℕ => p) fun x _ y _ h => hg_inj h).symm
        _ = ∏ p ∈ a.primeFactors, p := by rw [hpf_eq]
        _ = a := Nat.prod_primeFactors_of_squarefree hsq
  · intro ha
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    have hf' := Fintype.mem_piFinset.mp hf
    have hfinj : Function.Injective f := fun i₁ i₂ heq => by
      by_contra hne
      exact Finset.disjoint_left.mp (Pblk_disjoint hlam0 (fun h => hne (Subtype.ext h)))
        (hf' i₁) (heq ▸ hf' i₂)
    have hf_pr : ∀ i : J, (f i).Prime := fun i => (Finset.mem_filter.mp (hf' i)).2.1
    have hprodeq : ∏ i : J, f i = ∏ p ∈ Finset.univ.image f, p :=
      (Finset.prod_image (f := fun p : ℕ => p) fun x _ y _ h => hfinj h).symm
    have hpf : (∏ i : J, f i).primeFactors = Finset.univ.image f := by
      rw [hprodeq]; exact Nat.primeFactors_prod fun p hp => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hf_pr i
    have hsq : Squarefree (∏ i : J, f i) := by
      have h1 := Nat.squarefree_prod_primeFactors (∏ i : J, f i)
      rwa [hpf, ← hprodeq] at h1
    have hpos : 1 ≤ ∏ i : J, f i := Finset.prod_pos fun i _ => (hf_pr i).pos
    let e := J.orderIsoOfFin hcard
    have hprod_le : ((∏ i : J, f i : ℕ) : ℝ) ≤ Real.exp (2 * ∑ m ∈ Finset.Icc 1 k, lam m) := by
      rw [Nat.cast_prod]
      have hsum_eq : ∑ m ∈ Finset.Icc 1 k, lam m = ∑ m : Fin k, lam ((m : ℕ) + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun j => lam (j + 1)) k]
        refine Finset.sum_nbij (fun m => m - 1) ?_ ?_ ?_ ?_
        · intro m hm; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega)
        · intro a ha b' hb' h
          have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
          have hb'' := Finset.mem_Icc.mp (Finset.mem_coe.mp hb')
          dsimp only at h; omega
        · intro j hj; exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp (Finset.mem_coe.mp hj); omega⟩), Nat.add_sub_cancel j 1⟩
        · intro m hm; have := Finset.mem_Icc.mp hm; congr 1; omega
      rw [hsum_eq, Finset.mul_sum, Real.exp_sum, Fintype.prod_equiv e.symm (fun i => (f i : ℝ)) (fun m => (f (e m) : ℝ)) (fun i => by simp)]
      refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun m _ => ?_
      have h1 : f (e m) ∈ markSet71 k lam m := by
        rw [hmark m]; exact hf' (e m)
      exact (Finset.mem_filter.mp h1).2.2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, by exact_mod_cast (hprod_le.trans (Nat.le_ceil _))⟩,
      hsq, ?_, ?_⟩
    · rw [hpf, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe, hcard]
    · intro m
      rw [hpf, hmark m]
      have heq : (Finset.univ.image f).filter (fun ℓ => ℓ ∈ Pblk B N (J.orderEmbOfFin hcard m)) = {f (e m)} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨i, rfl⟩, hp⟩
          have hie : (i : ℕ) = (e m : ℕ) := by
            by_contra hne
            exact Finset.disjoint_left.mp (Pblk_disjoint hlam0 hne) (hf' i) hp
          exact congrArg f (Subtype.ext hie)
        · rintro rfl; exact ⟨⟨e m, rfl⟩, hf' (e m)⟩
      rw [heq, Finset.card_singleton]

/-! ### 3. Weight `wLog` and cofactor weight `cJShift` with pointwise and `L²` bounds -/

private theorem cJShift_bounds_local {b : ℤ} {θ : ℕ → ℝ} {B ζ δd : ℝ} {r x k : ℕ} {J : Finset ℕ}
    (hx : 1 < x) (hδ : δd ≤ 1 / 2) (m : ℕ) :
    0 ≤ cJShift b θ B ζ δd r x k J m ∧ cJShift b θ B ζ δd r x k J m ≤ 1 := by
  set N := Naux b x
  have hxR : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast show 1 ≤ N by have := Naux_ge b x; omega
  unfold cJShift
  refine ⟨Finset.sum_nonneg fun d _ => by split_ifs; exacts [(wLog_bounds hxR _).1, le_rfl], ?_⟩
  rw [← Finset.sum_filter]
  set F := (Dsmall θ B ζ δd r N k J).filter (fun d => d ∣ m ∧ (m / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((m / d : ℕ) : ℝ))
  have hcard : F.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ => ?_
    obtain ⟨hd₁D, hd₁m, hq₁p, hq₁gt⟩ := Finset.mem_filter.mp hd₁
    obtain ⟨hd₂D, hd₂m, hq₂p, _⟩ := Finset.mem_filter.mp hd₂
    have hmul : d₁ * (m / d₁) = d₂ * (m / d₂) := by rw [Nat.mul_div_cancel' hd₁m, Nat.mul_div_cancel' hd₂m]
    have hq₁_dvd : (m / d₁) ∣ d₂ * (m / d₂) := ⟨d₁, by rw [← hmul, mul_comm]⟩
    have hnot : ¬ (m / d₁) ∣ d₂ := fun hdiv => by
      have hd₂_pos := (mem_Dsmall.mp hd₂D).2.1
      have hd₂_le : (d₂ : ℝ) ≤ (N : ℝ) ^ δd := (mem_Dsmall.mp hd₂D).2.2.2.2.2.1
      have h1 : ((m / d₁ : ℕ) : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast Nat.le_of_dvd hd₂_pos hdiv
      have h2 : (N : ℝ) ^ δd ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hN1 hδ
      linarith
    have hq_eq : m / d₁ = m / d₂ :=
      (Nat.prime_dvd_prime_iff_eq hq₁p hq₂p).mp ((hq₁p.dvd_mul.mp hq₁_dvd).resolve_left hnot)
    rw [hq_eq] at hmul
    exact Nat.eq_of_mul_eq_mul_right hq₂p.pos hmul
  calc ∑ d ∈ F, wLog (x : ℝ) ((m / d : ℕ) : ℝ)
      ≤ ∑ _d ∈ F, (1 : ℝ) := Finset.sum_le_sum fun d _ => (wLog_bounds hxR _).2
    _ = (F.card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hcard

private theorem cJShift_L2_local {b : ℤ} {θ : ℕ → ℝ} {B ζ δd : ℝ} {r x k : ℕ} {J : Finset ℕ}
    (hx : 4 ≤ x) (hδ : δd ≤ 1 / 2)
    (hD_inv : ∑ d ∈ Dsmall θ B ζ δd r (Naux b x) k J, (1 : ℝ) / (d : ℝ) ≤
      (2 * Real.log (Real.log (Naux b x : ℝ))) ^ r) :
    let ς := Real.sqrt (4 * (2 * Real.log (Real.log (Naux b x : ℝ))) ^ r / Real.log (x : ℝ))
    0 ≤ ς ∧ ∀ Q : ℝ, (x : ℝ) ^ (1 / 2 : ℝ) ≤ Q →
      ∑ q ∈ Finset.Icc 1 (Nat.floor Q), (cJShift b θ B ζ δd r x k J q) ^ 2 ≤ ς ^ 2 * Q := by
  set N := Naux b x
  have hx1 : 1 < x := by omega
  have hxR : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
  have hL0 : 0 < Real.log (x : ℝ) := Real.log_pos hxR
  have hLN_ge : Real.log (x : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hx0 (by exact_mod_cast le_trans (by omega : x ≤ x + b.natAbs + 1) (Naux_ge b x))
  have hllN_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := by
    have h4 : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hL1 : 1 ≤ Real.log (x : ℝ) := by
      have h3e : Real.exp 1 ≤ (x : ℝ) := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3e
    exact Real.log_nonneg (hL1.trans hLN_ge)
  refine ⟨Real.sqrt_nonneg _, fun Q hQ => ?_⟩
  have hQ0 : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hQ
  have hsq_eq : (Real.sqrt (4 * (2 * Real.log (Real.log (N : ℝ))) ^ r / Real.log (x : ℝ))) ^ 2 =
      4 * (2 * Real.log (Real.log (N : ℝ))) ^ r / Real.log (x : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [hsq_eq]
  have hpt : ∀ q ∈ Finset.Icc 1 (Nat.floor Q),
      (cJShift b θ B ζ δd r x k J q) ^ 2 ≤
      ∑ d ∈ Dsmall θ B ζ δd r N k J,
        if d ∣ q ∧ (q / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((q / d : ℕ) : ℝ) then (1 : ℝ) else 0 := by
    intro q _
    have hcb := cJShift_bounds_local (b := b) (θ := θ) (B := B) (ζ := ζ) (δd := δd) (r := r) (k := k) (J := J) hx1 hδ q
    have hsq_le : (cJShift b θ B ζ δd r x k J q) ^ 2 ≤ cJShift b θ B ζ δd r x k J q := by nlinarith
    refine hsq_le.trans ?_
    unfold cJShift
    refine Finset.sum_le_sum fun d _ => ?_
    split_ifs
    · exact (wLog_bounds hxR _).2
    · exact le_rfl
  have hper_d : ∀ d ∈ Dsmall θ B ζ δd r N k J,
      (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
        if d ∣ q ∧ (q / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((q / d : ℕ) : ℝ) then (1 : ℝ) else 0) ≤
      (4 / Real.log (x : ℝ)) * Q * ((1 : ℝ) / (d : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Dsmall.mp hd).2.1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    set S := (Finset.Icc 1 (Nat.floor Q)).filter (fun q => d ∣ q ∧ (q / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((q / d : ℕ) : ℝ))
    set T := (Finset.Icc 1 (Nat.floor (Q / (d : ℝ)))).filter (fun p : ℕ => Nat.Prime p ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < (p : ℝ))
    have hcard_le : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun q => q / d) ?_ ?_
      · intro q hq
        obtain ⟨hqI, hdm, hqp, hqgt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
        have hqle : (q : ℝ) ≤ Q := (show (q : ℝ) ≤ (Nat.floor Q : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hqI).2).trans (Nat.floor_le hQ0.le)
        have hqd_le : ((q / d : ℕ) : ℝ) ≤ Q / (d : ℝ) :=
          (Nat.cast_div_le : ((q / d : ℕ) : ℝ) ≤ (q : ℝ) / (d : ℝ)).trans (div_le_div_of_nonneg_right hqle hd_pos.le)
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.one_lt.le, Nat.le_floor hqd_le⟩, hqp, hqgt⟩)
      · intro q₁ hq₁ q₂ hq₂ heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).2.1
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).2.1
        dsimp only at heq
        calc q₁ = d * (q₁ / d) := (Nat.mul_div_cancel' h1).symm
          _ = d * (q₂ / d) := congrArg (d * ·) heq
          _ = q₂ := Nat.mul_div_cancel' h2
    have hT_bd : ((1 / 2 : ℝ) * Real.log (x : ℝ)) * (T.card : ℝ) ≤ Real.log 4 * (Q / (d : ℝ)) := by
      have hsum_ge : ((1 / 2 : ℝ) * Real.log (x : ℝ)) * (T.card : ℝ) ≤ ∑ p ∈ T, Real.log (p : ℝ) := by
        rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun p hp => ?_
        have hgt := (Finset.mem_filter.mp hp).2.2
        have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by have := Naux_ge b x; omega
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hgt.le
        rw [Real.log_rpow hN0] at h1
        linarith
      have hsum_le : ∑ p ∈ T, Real.log (p : ℝ) ≤ Chebyshev.theta (Q / (d : ℝ)) := by
        rw [← Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => by
          have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          exact Real.log_nonneg (by exact_mod_cast hp1)
        intro p hp
        obtain ⟨hpI, hpr, _⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hpI, hpr⟩
      exact hsum_ge.trans (hsum_le.trans (Chebyshev.theta_le_log4_mul_x (div_nonneg hQ0.le hd_pos.le)))
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
    have hT_le : (T.card : ℝ) ≤ (4 / Real.log (x : ℝ)) * Q * ((1 : ℝ) / (d : ℝ)) := by
      have h1 : ((1 / 2 : ℝ) * Real.log (x : ℝ)) * (T.card : ℝ) ≤ 2 * (Q / (d : ℝ)) :=
        hT_bd.trans (mul_le_mul_of_nonneg_right hlog4 (div_nonneg hQ0.le hd_pos.le))
      have h2 := (le_div_iff₀ (show (0 : ℝ) < (1 / 2 : ℝ) * Real.log (x : ℝ) by positivity)).mpr (by linarith : (T.card : ℝ) * ((1 / 2 : ℝ) * Real.log (x : ℝ)) ≤ 2 * (Q / (d : ℝ)))
      refine h2.trans_eq ?_; field_simp [hL0.ne', hd_pos.ne']; ring
    exact (Nat.cast_le.mpr hcard_le).trans hT_le
  calc ∑ q ∈ Finset.Icc 1 (Nat.floor Q), (cJShift b θ B ζ δd r x k J q) ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ∑ d ∈ Dsmall θ B ζ δd r N k J,
          if d ∣ q ∧ (q / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((q / d : ℕ) : ℝ) then (1 : ℝ) else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ d ∈ Dsmall θ B ζ δd r N k J, ∑ q ∈ Finset.Icc 1 (Nat.floor Q),
          if d ∣ q ∧ (q / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((q / d : ℕ) : ℝ) then (1 : ℝ) else 0 :=
        Finset.sum_comm
    _ ≤ ∑ d ∈ Dsmall θ B ζ δd r N k J, (4 / Real.log (x : ℝ)) * Q * ((1 : ℝ) / (d : ℝ)) :=
        Finset.sum_le_sum hper_d
    _ = (4 / Real.log (x : ℝ)) * Q * (∑ d ∈ Dsmall θ B ζ δd r N k J, (1 : ℝ) / (d : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ (4 / Real.log (x : ℝ)) * Q * (2 * Real.log (Real.log (N : ℝ))) ^ r :=
        mul_le_mul_of_nonneg_left hD_inv (by positivity)
    _ = 4 * (2 * Real.log (Real.log (N : ℝ))) ^ r / Real.log (x : ℝ) * Q := by ring

/-! ### 4. Decomposition `FM = ∑_{k, J} FcShiftRaw` and `T3` linearity -/

def cJShiftOdd (b : ℤ) (θ : ℕ → ℝ) (B ζ δd : ℝ) (r x k : ℕ) (J : Finset ℕ) (m : ℕ) : ℝ :=
  if 2 ∣ m then cJShift b θ B ζ δd r x k J (m / 2) else 0

private theorem cJShiftOdd_bounds {b : ℤ} {θ : ℕ → ℝ} {B ζ δd : ℝ} {r x k : ℕ} {J : Finset ℕ}
    (hx : 1 < x) (hδ : δd ≤ 1 / 2) (m : ℕ) :
    0 ≤ cJShiftOdd b θ B ζ δd r x k J m ∧ cJShiftOdd b θ B ζ δd r x k J m ≤ 1 := by
  unfold cJShiftOdd
  split_ifs
  · exact cJShift_bounds_local hx hδ (m / 2)
  · exact ⟨le_rfl, zero_le_one⟩

private theorem cJShiftOdd_L2 {b : ℤ} {θ : ℕ → ℝ} {B ζ δd : ℝ} {r x k : ℕ} {J : Finset ℕ}
    (hx : 4 ≤ x) (hδ : δd ≤ 1 / 2)
    (hD_inv : ∑ d ∈ Dsmall θ B ζ δd r (Naux b x) k J, (1 : ℝ) / (d : ℝ) ≤
      (2 * Real.log (Real.log (Naux b x : ℝ))) ^ r) :
    let ς := Real.sqrt (4 * (2 * Real.log (Real.log (Naux b x : ℝ))) ^ r / Real.log (x : ℝ))
    0 ≤ ς ∧ ∀ Q : ℝ, (x : ℝ) ^ (1 / 2 : ℝ) ≤ Q →
      ∑ q ∈ Finset.Icc 1 (Nat.floor Q), (cJShiftOdd b θ B ζ δd r x k J q) ^ 2 ≤ ς ^ 2 * Q := by
  obtain ⟨hς0, hL2⟩ := cJShift_L2_local (b := b) (θ := θ) (B := B) (ζ := ζ) (δd := δd) (r := r) (x := x) (k := k) (J := J) hx hδ hD_inv
  refine ⟨hς0, fun Q hQ => ?_⟩
  refine le_trans ?_ (hL2 Q hQ)
  let f : ℕ → ℝ := fun m => (cJShift b θ B ζ δd r x k J m) ^ 2
  have hfilt : ∑ q ∈ Finset.Icc 1 (Nat.floor Q), (cJShiftOdd b θ B ζ δd r x k J q) ^ 2 =
      ∑ q ∈ (Finset.Icc 1 (Nat.floor Q)).filter (fun q => 2 ∣ q), f (q / 2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp [f, cJShiftOdd]; split_ifs <;> simp
  rw [hfilt]
  have hinj : ∀ q₁ ∈ (Finset.Icc 1 (Nat.floor Q)).filter (fun q => 2 ∣ q),
      ∀ q₂ ∈ (Finset.Icc 1 (Nat.floor Q)).filter (fun q => 2 ∣ q), q₁ / 2 = q₂ / 2 → q₁ = q₂ := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h1 := (Finset.mem_filter.mp hq₁).2
    have h2 := (Finset.mem_filter.mp hq₂).2
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
  have hsub : ((Finset.Icc 1 (Nat.floor Q)).filter (fun q => 2 ∣ q)).image (fun q => q / 2) ⊆
      Finset.Icc 1 (Nat.floor Q) := by
    intro m hm
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hqI, h2q⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hqI
    have h2le : 2 ≤ q := Nat.le_of_dvd (by omega) h2q
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos h2le (by norm_num), (Nat.div_le_self q 2).trans hqQ⟩
  calc ∑ q ∈ (Finset.Icc 1 (Nat.floor Q)).filter (fun q => 2 ∣ q), f (q / 2)
      = ∑ m ∈ ((Finset.Icc 1 (Nat.floor Q)).filter (fun q => 2 ∣ q)).image (fun q => q / 2), f m :=
          (Finset.sum_image (f := f) hinj).symm
    _ ≤ ∑ m ∈ Finset.Icc 1 (Nat.floor Q), f m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

private theorem T3_sum_real {ι : Type*} (X : ℕ) (z U V : ℝ) (S : Finset ι) (F : ι → ℕ → ℝ) :
    T3 X z U V (fun n => ∑ i ∈ S, F i n) = ∑ i ∈ S, T3 X z U V (F i) := by
  unfold T3
  have h1 : ∀ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => U < (d : ℝ)),
      ∑ r ∈ (Finset.Icc 1 X).filter (fun r : ℕ => V < (r : ℝ)),
        nuz z d * cV V r * Rz z r * (∑ i ∈ S, F i (d * r)) =
      ∑ i ∈ S, ∑ r ∈ (Finset.Icc 1 X).filter (fun r : ℕ => V < (r : ℝ)),
        nuz z d * cV V r * Rz z r * F i (d * r) := fun d _ => by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

private theorem FM_eq_sum_FcShiftRaw_odd {b : ℤ} {θ : ℕ → ℝ} {B ζ δd η : ℝ} {r x : ℕ}
    (hL1 : 1 < Real.log (Naux b x : ℝ)) (hB : 0 < B)
    (hlam2 : (2 : ℝ) ≤ Real.exp (lam0 B (Naux b x)))
    (hη_b : (b.natAbs : ℝ) < (η / 2) * (x : ℝ))
    (hsmall : 2 * (Naux b x : ℝ) ^ (2 * δd) * (Naux b x : ℝ) ^ ((1 : ℝ) / 2) < (η / 2) * (x : ℝ))
    (hM_pos : ∀ a' ∈ Munion θ B ζ δd r (Naux b x), 1 ≤ a')
    (hM_le : ∀ a' ∈ Munion θ B ζ δd r (Naux b x), (a' : ℝ) ≤ (Naux b x : ℝ) ^ (2 * δd))
    (hdisj : ∀ k₁ ∈ Finset.Icc 7 r, ∀ J₁ ∈ chainsBlk θ B (Naux b x) k₁,
      ∀ k₂ ∈ Finset.Icc 7 r, ∀ J₂ ∈ chainsBlk θ B (Naux b x) k₂,
      ∀ a' : ℕ, a' ∈ Mset θ B ζ δd r (Naux b x) k₁ J₁ → a' ∈ Mset θ B ζ δd r (Naux b x) k₂ J₂ →
      k₁ = k₂ ∧ J₁ = J₂)
    (n : ℕ) :
    FM (x : ℝ) b ((Munion θ B ζ δd r (Naux b x)).image (2 * ·)) (wLog (x : ℝ)) (η * (x : ℝ)) (x : ℝ) n =
      ∑ k ∈ Finset.Icc 7 r, ∑ J ∈ (chainsBlk θ B (Naux b x) k).attach,
        FcShiftRaw b k (lamOfChain B (Naux b x) k J.1 (chain_mem_info J.2).2.1)
          (cJShiftOdd b θ B ζ δd r x k J.1) (η * (x : ℝ)) (x : ℝ) n := by
  set N := Naux b x
  have hsum_M : ∀ f : ℕ → ℝ, ∑ a' ∈ Munion θ B ζ δd r N, f a' =
      ∑ k ∈ Finset.Icc 7 r, ∑ J ∈ (chainsBlk θ B N k).attach, ∑ a' ∈ Mset θ B ζ δd r N k J.1, f a' := by
    intro f
    have hdk : ∀ k₁ ∈ Finset.Icc 7 r, ∀ k₂ ∈ Finset.Icc 7 r, k₁ ≠ k₂ →
        Disjoint ((chainsBlk θ B N k₁).biUnion (Mset θ B ζ δd r N k₁))
          ((chainsBlk θ B N k₂).biUnion (Mset θ B ζ δd r N k₂)) := fun k₁ hk₁ k₂ hk₂ hne =>
      Finset.disjoint_left.mpr fun a' h₁ h₂ => by
        obtain ⟨J₁, hJ₁, ha₁⟩ := Finset.mem_biUnion.mp h₁
        obtain ⟨J₂, hJ₂, ha₂⟩ := Finset.mem_biUnion.mp h₂
        exact hne (hdisj k₁ hk₁ J₁ hJ₁ k₂ hk₂ J₂ hJ₂ a' ha₁ ha₂).1
    have hdJ : ∀ k ∈ Finset.Icc 7 r, ∀ J₁ ∈ chainsBlk θ B N k, ∀ J₂ ∈ chainsBlk θ B N k, J₁ ≠ J₂ →
        Disjoint (Mset θ B ζ δd r N k J₁) (Mset θ B ζ δd r N k J₂) := fun k hk J₁ hJ₁ J₂ hJ₂ hne =>
      Finset.disjoint_left.mpr fun a' h₁ h₂ => hne (hdisj k hk J₁ hJ₁ k hk J₂ hJ₂ a' h₁ h₂).2
    unfold Munion
    rw [Finset.sum_biUnion hdk]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_biUnion (hdJ k hk), ← Finset.sum_attach (chainsBlk θ B N k)]
  unfold FM
  rw [Finset.sum_image (fun a₁ _ a₂ _ h => by omega), hsum_M]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun J _ => ?_
  have hk7 : 7 ≤ k := (Finset.mem_Icc.mp hk).1
  unfold FcShiftRaw
  rw [Aset71_lamOfChain_eq_AJBlk hk7 hL1 hB hlam2 J.2]
  have hinner_Mset : ∀ a' ∈ Mset θ B ζ δd r N k J.1,
      (∑ q ∈ rng (x : ℝ) b,
        if Nat.Prime q ∧ ((2 * a' : ℕ) : ℤ) * (q : ℤ) = (n : ℤ) - b ∧ η * (x : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (x : ℝ)
        then wLog (x : ℝ) (q : ℝ) else 0) =
      if 0 < (n : ℤ) - b ∧ (2 * a') ∣ ((n : ℤ) - b).toNat ∧ (((n : ℤ) - b).toNat / (2 * a')).Prime ∧
          (N : ℝ) ^ ((1 : ℝ) / 2) < ((((n : ℤ) - b).toNat / (2 * a') : ℕ) : ℝ) ∧
          η * (x : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (x : ℝ)
      then wLog (x : ℝ) ((((n : ℤ) - b).toNat / (2 * a') : ℕ) : ℝ) else 0 := by
    intro a' ha'
    have ha'M : a' ∈ Munion θ B ζ δd r N :=
      Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_biUnion.mpr ⟨J.1, J.2, ha'⟩⟩
    have ha'1 : 1 ≤ a' := hM_pos a' ha'M
    have h2a'1 : 1 ≤ 2 * a' := by omega
    by_cases hwin : η * (x : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (x : ℝ)
    · have hposZ : (0 : ℤ) < (n : ℤ) - b := by
        have h1 : (b.natAbs : ℝ) < (n : ℝ) := by linarith
        have h2 : (b.natAbs : ℤ) < (n : ℤ) := by exact_mod_cast h1
        linarith [Int.le_natAbs (a := b)]
      set m := ((n : ℤ) - b).toNat
      have hmZ : (m : ℤ) = (n : ℤ) - b := Int.toNat_of_nonneg hposZ.le
      have hm_ge : (η / 2) * (x : ℝ) ≤ (m : ℝ) := by
        have h1 : (m : ℝ) = (n : ℝ) - (b : ℝ) := by
          have := congrArg (fun z : ℤ => (z : ℝ)) hmZ; push_cast at this; exact this
        have h2 : (b : ℝ) ≤ (b.natAbs : ℝ) := by rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
        linarith
      have hm_le : (m : ℝ) ≤ (x : ℝ) + (b.natAbs : ℝ) := by
        have h1 : (m : ℝ) = (n : ℝ) - (b : ℝ) := by
          have := congrArg (fun z : ℤ => (z : ℝ)) hmZ; push_cast at this; exact this
        have h2 : -(b : ℝ) ≤ (b.natAbs : ℝ) := by
          rw [← Int.cast_neg, ← Int.cast_natCast]; exact Int.cast_le.mpr (by omega)
        linarith
      by_cases hdv : (2 * a') ∣ m ∧ (m / (2 * a')).Prime
      · have hqgt : (N : ℝ) ^ ((1 : ℝ) / 2) < ((m / (2 * a') : ℕ) : ℝ) := by
          have h2a'pos : (0 : ℝ) < ((2 * a' : ℕ) : ℝ) := by exact_mod_cast h2a'1
          have hmul : ((2 * a' : ℕ) : ℝ) * ((m / (2 * a') : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdv.1
          have h1 : ((2 * a' : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (N : ℝ) ^ (2 * δd) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
            push_cast
            have := mul_le_mul_of_nonneg_right (hM_le a' ha'M) (Real.rpow_nonneg (Nat.cast_nonneg N) ((1 : ℝ) / 2))
            linarith
          nlinarith
        rw [ite_eq_left ⟨hposZ, hdv.1, hdv.2, hqgt, hwin.1, hwin.2⟩]
        have hmem_q : m / (2 * a') ∈ rng (x : ℝ) b := by
          unfold rng; rw [Finset.mem_range, Nat.lt_succ_iff]
          exact Nat.le_floor ((show ((m / (2 * a') : ℕ) : ℝ) ≤ (m : ℝ) by exact_mod_cast Nat.div_le_self m (2 * a')).trans hm_le)
        have hiff : ∀ q : ℕ, (Nat.Prime q ∧ ((2 * a' : ℕ) : ℤ) * (q : ℤ) = (n : ℤ) - b ∧ η * (x : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (x : ℝ)) ↔
            q = m / (2 * a') := fun q => by
          constructor
          · rintro ⟨_, hq, _, _⟩
            have hqN : (2 * a') * q = m := by
              have : (((2 * a') * q : ℕ) : ℤ) = (m : ℤ) := by push_cast at hq ⊢; linarith
              exact_mod_cast this
            exact (Nat.div_eq_of_eq_mul_right h2a'1 hqN.symm).symm
          · rintro rfl
            refine ⟨hdv.2, ?_, hwin.1, hwin.2⟩
            rw [← hmZ]; exact_mod_cast Nat.mul_div_cancel' hdv.1
        have hcongr : ∀ q ∈ rng (x : ℝ) b,
            (if Nat.Prime q ∧ ((2 * a' : ℕ) : ℤ) * (q : ℤ) = (n : ℤ) - b ∧ η * (x : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (x : ℝ)
              then wLog (x : ℝ) (q : ℝ) else 0) =
            if m / (2 * a') = q then wLog (x : ℝ) ((m / (2 * a') : ℕ) : ℝ) else 0 := fun q _ => by
          by_cases hq : q = m / (2 * a')
          · subst hq; rw [ite_eq_left ((hiff _).mpr rfl), ite_eq_left rfl]
          · rw [ite_eq_right (fun h => hq ((hiff q).mp h)), ite_eq_right (fun h => hq h.symm)]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq, ite_eq_left hmem_q]
      · rw [ite_eq_right (fun h => hdv ⟨h.2.1, h.2.2.1⟩)]
        refine Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => hdv ?_
        have hqN : (2 * a') * q = m := by
          have hq1 := hq.2.1
          have : (((2 * a') * q : ℕ) : ℤ) = (m : ℤ) := by push_cast at hq1 ⊢; linarith [hq1, hmZ]
          exact_mod_cast this
        exact ⟨⟨q, hqN.symm⟩, by rw [← hqN, Nat.mul_div_cancel_left q h2a'1]; exact hq.1⟩
    · rw [ite_eq_right (fun h => hwin ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩)]
      exact Finset.sum_eq_zero fun q _ => ite_eq_right (fun h => hwin ⟨h.2.2.1, h.2.2.2⟩)
  rw [Finset.sum_congr rfl hinner_Mset]
  unfold Mset
  rw [Finset.sum_image (mul_injOn_AJ_Dsmall hL1 hB), Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.prod_pos fun i _ => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2.1.pos
  by_cases ha_cond : 0 < (n : ℤ) - b ∧ a ∣ ((n : ℤ) - b).toNat ∧ η * (x : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (x : ℝ)
  · rw [ite_eq_left ha_cond]; unfold cJShiftOdd
    by_cases h2ma : 2 ∣ ((n : ℤ) - b).toNat / a
    · rw [ite_eq_left h2ma]; unfold cJShift
      refine Finset.sum_congr rfl fun d _ => ?_
      have hdvd_iff : 2 * (a * d) ∣ ((n : ℤ) - b).toNat ↔ d ∣ ((n : ℤ) - b).toNat / a / 2 := by
        have h2a_dvd : 2 * a ∣ ((n : ℤ) - b).toNat := by
          obtain ⟨q, hq⟩ := h2ma
          exact ⟨q, by calc ((n : ℤ) - b).toNat = a * (((n : ℤ) - b).toNat / a) := (Nat.mul_div_cancel' ha_cond.2.1).symm
            _ = a * (2 * q) := by rw [hq]
            _ = 2 * a * q := by ring⟩
        constructor
        · rintro ⟨q, hq⟩
          refine ⟨q, ?_⟩
          rw [Nat.div_div_eq_div_mul, mul_comm a 2]
          have : 2 * a * (d * q) = ((n : ℤ) - b).toNat := by linarith
          rw [← this, Nat.mul_div_cancel_left _ (by omega)]
        · rintro ⟨q, hq⟩
          refine ⟨q, ?_⟩
          calc ((n : ℤ) - b).toNat = a * (((n : ℤ) - b).toNat / a) := (Nat.mul_div_cancel' ha_cond.2.1).symm
            _ = a * (2 * (((n : ℤ) - b).toNat / a / 2)) := by rw [Nat.mul_div_cancel' h2ma]
            _ = a * (2 * (d * q)) := by rw [hq]
            _ = 2 * (a * d) * q := by ring
      have hdiv_eq : ((n : ℤ) - b).toNat / a / 2 / d = ((n : ℤ) - b).toNat / (2 * (a * d)) := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; congr 1; ring
      rw [hdiv_eq]
      by_cases h1 : d ∣ ((n : ℤ) - b).toNat / a / 2 ∧ (((n : ℤ) - b).toNat / (2 * (a * d))).Prime ∧
          (N : ℝ) ^ ((1 : ℝ) / 2) < ((((n : ℤ) - b).toNat / (2 * (a * d)) : ℕ) : ℝ)
      · rw [ite_eq_left ⟨ha_cond.1, hdvd_iff.mpr h1.1, h1.2.1, h1.2.2, ha_cond.2.2.1, ha_cond.2.2.2⟩, ite_eq_left h1]
      · rw [ite_eq_right (fun h => h1 ⟨hdvd_iff.mp h.2.1, h.2.2.1, h.2.2.2.1⟩), ite_eq_right h1]
    · rw [ite_eq_right h2ma]
      refine Finset.sum_eq_zero fun d _ => ite_eq_right fun h => h2ma ?_
      obtain ⟨q, hq⟩ := h.2.1
      exact ⟨d * q, by
        have : a * (2 * (d * q)) = ((n : ℤ) - b).toNat := by linarith
        rw [← this, Nat.mul_div_cancel_left _ ha1]⟩
  · rw [ite_eq_right ha_cond]
    refine Finset.sum_eq_zero fun d _ => ite_eq_right fun h => ha_cond ⟨h.1, ?_, h.2.2.2.2.1, h.2.2.2.2.2⟩
    exact (dvd_mul_left a 2).trans ((dvd_mul_right (2 * a) d).trans (by simpa [mul_assoc] using h.2.1))

/-! ### 5. Summed Type-II bound over all `k ∈ Icc 7 r` and `J ∈ chainsBlk` -/

set_option maxHeartbeats 800000 in
private theorem typeII_Munion_per_k {b : ℤ} {r k x : ℕ} {θ : ℕ → ℝ}
    {B ζ δd η α C_max C₀ θ₂k ζ' B0k Cm : ℝ}
    (hk7 : 7 ≤ k) (hkr : k ≤ r)
    (hB12 : 12 ≤ B) (hB_le_k : B0k ≤ B) (hδ : δd ≤ 1 / 2) (hη : 0 < η)
    (hCmax_pos : 0 < C_max) (hC0_le : C₀ ≤ C_max) (hCm : 0 < Cm)
    (hM2 : ∀ y : ℝ, 2 ≤ y →
      |ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum ⌊y⌋₊ -
        (Real.log (Real.log y) + ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant)| ≤
        Cm / Real.log y)
    (hx100 : 100 ≤ x) (hL4 : 4 ≤ Real.log (x : ℝ)) (hll2 : 2 ≤ Real.log (Real.log (x : ℝ)))
    (hLN4 : 4 ≤ Real.log (Naux b x : ℝ)) (hllN2 : 2 ≤ Real.log (Real.log (Naux b x : ℝ)))
    (hL2_le : Real.log (Real.log (Naux b x : ℝ)) ≤ 2 * Real.log (Real.log (x : ℝ)))
    (hMsum : ∑ p ∈ (Finset.Icc 1 (Naux b x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (Real.log (Naux b x : ℝ)))
    (hθk_lt : θ k < 1 / 2) (hθ₂k_pos : 0 < θ₂k)
    (hlam_dom : lam0 B (Naux b x) ≤ (Real.log (Naux b x : ℝ)) ^ (θ k))
    (hpow_dom : (Real.log (Naux b x : ℝ)) ^ (θ k) ≤ (Real.log (x : ℝ)) ^ θ₂k)
    (hu0 : 4 * (x : ℝ) ^ (3 / 4 : ℝ) ≤ η * (x : ℝ)) (hη1 : η ≤ 1)
    (hTII : ∀ lam : ℕ → ℝ, Fam71 (x : ℝ) k lam B0k θ₂k →
      ∀ u0 v0 : ℝ, 4 * (x : ℝ) ^ (3 / 4 : ℝ) ≤ u0 → u0 ≤ v0 → v0 ≤ (x : ℝ) →
      ∀ c : ℕ → ℝ, (∀ w, |c w| ≤ 1) →
      ∀ ς : ℝ, 0 ≤ ς →
        (∀ Q : ℝ, (x : ℝ) ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), (c q) ^ 2 ≤ ς ^ 2 * Q) →
      |T3 (Nat.floor (x : ℝ)) (Real.exp (Real.log (x : ℝ) ^ ζ')) ((x : ℝ) ^ (1 / 10 : ℝ)) ((x : ℝ) ^ (1 / 10 : ℝ))
        (FcShiftRaw b k lam c u0 v0)| ≤
        C₀ * Vmass71 k lam * Scl71 k lam * (x : ℝ) * (Real.log (x : ℝ)) ^ (2 - α - (5 + 2 * θ₂k + 2 * α) / 2) *
          (ς + 1 / Real.log (x : ℝ)) * Real.log (Real.log (x : ℝ))) :
    let N := Naux b x
    let L := Real.log (x : ℝ)
    let L2 := Real.log (Real.log (x : ℝ))
    let cM : ℝ := Real.log 2 + 2 * Cm / Real.log 2
    |T3 (Nat.floor (x : ℝ)) (Real.exp (L ^ ζ')) ((x : ℝ) ^ (1 / 10 : ℝ)) ((x : ℝ) ^ (1 / 10 : ℝ))
      (fun n => ∑ J ∈ (chainsBlk θ B N k).attach,
        FcShiftRaw b k (lamOfChain B N k J.1 (chain_mem_info J.2).2.1)
          (cJShiftOdd b θ B ζ δd r x k J.1) (η * (x : ℝ)) (x : ℝ) n)| ≤
    C_max * (max cM 1) ^ r * (((r : ℝ) / Real.log 2) + 3) * (4 * (8 : ℝ) ^ r) *
      L2 ^ (2 * r + 2) * L ^ (-(2 * α)) * ((x : ℝ) / L) := by
  intro N L L2 cM
  rw [T3_sum_real]
  have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
  have hL0 : 0 < L := by linarith
  have hLN0 : 0 < Real.log (N : ℝ) := by linarith
  have hll0 : 0 < L2 := by linarith
  have hllN0 : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcM1 : 1 ≤ max cM 1 := le_max_right _ _
  have hBk_le : (Bk θ B N k : ℝ) ≤ 2 * L2 := by
    unfold Bk; rw [ite_eq_left hk7]
    have hlam0_ge1 : 1 ≤ lam0 B N := by unfold lam0; nlinarith
    have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hfl := Nat.floor_le (show 0 ≤ Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) / Real.log 2 by
      refine div_nonneg (Real.log_nonneg ((one_le_div (by unfold lam0; nlinarith)).mpr hlam_dom)) hlog2.le)
    have harg2 : (Real.log (N : ℝ)) ^ (θ k) / lam0 B N ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 : (Real.log (N : ℝ)) ^ (θ k) ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hθk_lt.le
      exact (div_le_self (by positivity) hlam0_ge1).trans h1
    have hlg2 : Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) ≤ (1 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) := by
      have := Real.log_le_log (by positivity) harg2
      rwa [Real.log_rpow hLN0] at this
    calc (Nat.floor (Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) / Real.log 2) : ℝ)
        ≤ Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) / Real.log 2 := hfl
      _ ≤ ((1 / 2 : ℝ) * Real.log (Real.log (N : ℝ))) / Real.log 2 := div_le_div_of_nonneg_right hlg2 hlog2.le
      _ ≤ ((1 / 2 : ℝ) * Real.log (Real.log (N : ℝ))) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog2_half
      _ = Real.log (Real.log (N : ℝ)) := by ring
      _ ≤ 2 * L2 := hL2_le
  have hchains_card : ((chainsBlk θ B N k).attach.card : ℝ) ≤ (2 * L2) ^ r := by
    rw [Finset.card_attach]
    have h1 : (chainsBlk θ B N k).card ≤ ((Finset.Icc 1 (Bk θ B N k)).powersetCard k).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel] at h1
    have h2 : Nat.choose (Bk θ B N k) k ≤ (Bk θ B N k) ^ k := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)
    have h3 : ((chainsBlk θ B N k).card : ℝ) ≤ (Bk θ B N k : ℝ) ^ k := by exact_mod_cast h1.trans h2
    exact h3.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hBk_le k).trans (pow_le_pow_right₀ (by linarith) hkr))
  have hper_J : ∀ J ∈ (chainsBlk θ B N k).attach,
      |T3 (Nat.floor (x : ℝ)) (Real.exp (L ^ ζ')) ((x : ℝ) ^ (1 / 10 : ℝ)) ((x : ℝ) ^ (1 / 10 : ℝ))
        (FcShiftRaw b k (lamOfChain B N k J.1 (chain_mem_info J.2).2.1)
          (cJShiftOdd b θ B ζ δd r x k J.1) (η * (x : ℝ)) (x : ℝ))| ≤
      C_max * (max cM 1) ^ r * (((r : ℝ) / Real.log 2) + 3) * (2 * (2 * (2 * L2)) ^ r + 1) *
        L2 * L ^ (-(2 * α)) * ((x : ℝ) / L) := by
    intro J _
    set lam := lamOfChain B N k J.1 (chain_mem_info J.2).2.1
    have hvalid := lamOfChain_valid hk7 (by linarith) (by linarith) hlam_dom J.2
    have hfam : Fam71 (x : ℝ) k lam B0k θ₂k := by
      refine ⟨?_, hvalid.2.1.trans hpow_dom, hvalid.2.2⟩
      have hll_le : L2 ≤ Real.log (Real.log (N : ℝ)) :=
        Real.log_le_log hL0 (Real.log_le_log hx0 (by exact_mod_cast le_trans (by omega : x ≤ x + b.natAbs + 1) (Naux_ge b x)))
      calc B0k * L2 ≤ B * L2 := mul_le_mul_of_nonneg_right hB_le_k hll0.le
        _ ≤ B * Real.log (Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hll_le (by linarith)
        _ ≤ lam 1 := hvalid.1
    have hD_inv : ∑ d ∈ Dsmall θ B ζ δd r N k J.1, (1 : ℝ) / (d : ℝ) ≤ (2 * Real.log (Real.log (N : ℝ))) ^ r := by
      have hinv := sum_inv_sqf_card_le N (r - k) (Dsmall θ B ζ δd r N k J.1)
        (fun d hd => ⟨(mem_Dsmall.mp hd).1, (mem_Dsmall.mp hd).2.2.1, by have := (mem_Dsmall.mp hd).2.2.2.1; omega⟩)
      calc ∑ d ∈ Dsmall θ B ζ δd r N k J.1, (1 : ℝ) / (d : ℝ)
          ≤ (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ (r - k) / (Nat.factorial (r - k) : ℝ) := hinv
        _ ≤ (2 * Real.log (Real.log (N : ℝ))) ^ (r - k) / (Nat.factorial (r - k) : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMsum _) (by positivity)
        _ ≤ (2 * Real.log (Real.log (N : ℝ))) ^ (r - k) :=
            div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (r - k))
        _ ≤ (2 * Real.log (Real.log (N : ℝ))) ^ r :=
            pow_le_pow_right₀ (by linarith) (Nat.sub_le r k)
    obtain ⟨hς0, hL2⟩ := cJShiftOdd_L2 (b := b) (θ := θ) (B := B) (ζ := ζ) (δd := δd) (r := r) (x := x) (k := k) (J := J.1)
      (by omega) hδ hD_inv
    set ς := Real.sqrt (4 * (2 * Real.log (Real.log (N : ℝ))) ^ r / L)
    have hc1 : ∀ w, |cJShiftOdd b θ B ζ δd r x k J.1 w| ≤ 1 := fun w => by
      have hb' := cJShiftOdd_bounds (b := b) (θ := θ) (B := B) (ζ := ζ) (δd := δd) (r := r) (x := x) (k := k) (J := J.1) (by omega) hδ w
      rw [abs_of_nonneg hb'.1]; exact hb'.2
    have hbd := hTII lam hfam (η * (x : ℝ)) (x : ℝ) hu0 (by nlinarith) le_rfl
      (cJShiftOdd b θ B ζ δd r x k J.1) hc1 ς hς0 hL2
    have hadm : KcShiftP71.TypeI.Adm k lam :=
      ⟨by linarith [hvalid.1, show (2 : ℝ) ≤ lam0 B N by unfold lam0; nlinarith], hvalid.2.2⟩
    have hV_le : Vmass71 k lam ≤ (max cM 1) ^ r := by
      have hlamI : ∀ i : Fin k, Real.log 2 ≤ lam ((i : ℕ) + 1) := fun i => by
        have hlam1_ge : 2 ≤ lam 1 := by linarith [hvalid.1, show (2 : ℝ) ≤ lam0 B N by unfold lam0; nlinarith]
        by_cases hi0 : (i : ℕ) = 0
        · rw [hi0]; linarith [Real.log_two_lt_d9]
        · have h1 := KcShiftP71.TypeI.lam_mono hadm 1 ((i : ℕ) + 1) le_rfl (by omega) (by have := i.isLt; omega)
          linarith [Real.log_two_lt_d9]
      calc Vmass71 k lam ≤ cM ^ k := Vmass_le Cm hCm hM2 k lam hlamI
        _ ≤ (max cM 1) ^ k := pow_le_pow_left₀ (by dsimp [cM]; positivity) (le_max_left _ _) k
        _ ≤ (max cM 1) ^ r := pow_le_pow_right₀ hcM1 hkr
    have hScl_le : Scl71 k lam ≤ (((r : ℝ) / Real.log 2) + 3) * L ^ θ₂k := by
      unfold Scl71
      have hsum_le : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (r : ℝ) * L ^ θ₂k := by
        calc ∑ i ∈ Finset.Icc 1 k, lam i ≤ ∑ _i ∈ Finset.Icc 1 k, L ^ θ₂k :=
              Finset.sum_le_sum fun i hi => by
                have hi1 := (Finset.mem_Icc.mp hi).1
                have hik := (Finset.mem_Icc.mp hi).2
                by_cases heq : i = k
                · rw [heq]; exact hfam.2.1
                · have h1 := KcShiftP71.TypeI.lam_mono hadm i k hi1 (by omega) le_rfl
                  have hp := KcShiftP71.TypeI.lam_pos hadm i hi1 hik
                  linarith [hfam.2.1]
          _ = (k : ℝ) * L ^ θ₂k := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          _ ≤ (r : ℝ) * L ^ θ₂k := mul_le_mul_of_nonneg_right (by exact_mod_cast hkr) (by positivity)
      have hLθ1 : (1 : ℝ) ≤ L ^ θ₂k := Real.one_le_rpow (by linarith) hθ₂k_pos.le
      have h1 : (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 ≤ ((r : ℝ) / Real.log 2) * L ^ θ₂k := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hsum_le hlog2.le
      linarith
    have hς_le : ς + 1 / L ≤ (2 * (2 * (2 * L2)) ^ r + 1) * L ^ (-(1 / 2 : ℝ)) := by
      have h1 : ς ≤ 2 * (2 * (2 * L2)) ^ r * L ^ (-(1 / 2 : ℝ)) := by
        have hL2_le' : 2 * Real.log (Real.log (N : ℝ)) ≤ 2 * (2 * L2) := by linarith
        have hsq : 4 * (2 * Real.log (Real.log (N : ℝ))) ^ r / L ≤ (2 * (2 * (2 * L2)) ^ r * L ^ (-(1 / 2 : ℝ))) ^ 2 := by
          have hLinv : (L ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / L := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num; exact Real.rpow_neg_one L
          have hpow_ge : (2 * (2 * L2)) ^ r ≤ ((2 * (2 * L2)) ^ r) ^ 2 := by
            have hge1 : (1 : ℝ) ≤ (2 * (2 * L2)) ^ r := one_le_pow₀ (by linarith)
            nlinarith
          calc 4 * (2 * Real.log (Real.log (N : ℝ))) ^ r / L
              ≤ 4 * (2 * (2 * L2)) ^ r / L := by gcongr
            _ ≤ 4 * ((2 * (2 * L2)) ^ r) ^ 2 / L := by gcongr
            _ = (2 * (2 * (2 * L2)) ^ r * L ^ (-(1 / 2 : ℝ))) ^ 2 := by
                rw [show (2 * (2 * (2 * L2)) ^ r * L ^ (-(1 / 2 : ℝ))) ^ 2 =
                  4 * ((2 * (2 * L2)) ^ r) ^ 2 * (L ^ (-(1 / 2 : ℝ))) ^ 2 by ring, hLinv]; ring
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      have h2 : 1 / L ≤ L ^ (-(1 / 2 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have hexp_eq : L ^ θ₂k * L ^ (2 - α - (5 + 2 * θ₂k + 2 * α) / 2) * L ^ (-(1 / 2 : ℝ)) = L ^ (-(2 * α)) / L := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      conv_rhs => rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hL0]
      congr 1; ring
    have hV0 : 0 ≤ Vmass71 k lam := Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hS0 : 0 ≤ Scl71 k lam := by
      unfold Scl71
      have : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := Finset.sum_nonneg fun i hi =>
        (KcShiftP71.TypeI.lam_pos hadm i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).le
      positivity
    calc _ ≤ C₀ * Vmass71 k lam * Scl71 k lam * (x : ℝ) * L ^ (2 - α - (5 + 2 * θ₂k + 2 * α) / 2) * (ς + 1 / L) * L2 := hbd
      _ ≤ C_max * (max cM 1) ^ r * ((((r : ℝ) / Real.log 2) + 3) * L ^ θ₂k) * (x : ℝ) *
            L ^ (2 - α - (5 + 2 * θ₂k + 2 * α) / 2) * ((2 * (2 * (2 * L2)) ^ r + 1) * L ^ (-(1 / 2 : ℝ))) * L2 := by
          have h1 := mul_le_mul hC0_le hV_le hV0 hCmax_pos.le
          have h2 := mul_le_mul h1 hScl_le hS0 (by positivity)
          have h3 := mul_le_mul_of_nonneg_right h2 hx0.le
          have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hL0.le (2 - α - (5 + 2 * θ₂k + 2 * α) / 2))
          have h5 := mul_le_mul h4 hς_le (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h5 hll0.le
      _ = C_max * (max cM 1) ^ r * (((r : ℝ) / Real.log 2) + 3) * (2 * (2 * (2 * L2)) ^ r + 1) *
            L2 * (x : ℝ) * (L ^ θ₂k * L ^ (2 - α - (5 + 2 * θ₂k + 2 * α) / 2) * L ^ (-(1 / 2 : ℝ))) := by ring
      _ = C_max * (max cM 1) ^ r * (((r : ℝ) / Real.log 2) + 3) * (2 * (2 * (2 * L2)) ^ r + 1) *
            L2 * L ^ (-(2 * α)) * ((x : ℝ) / L) := by rw [hexp_eq]; ring
  have hfactor_le : (2 * L2) ^ r * (2 * (2 * (2 * L2)) ^ r + 1) * L2 ≤ (4 * (8 : ℝ) ^ r) * L2 ^ (2 * r + 2) := by
    have h1 : 2 * (2 * (2 * L2)) ^ r + 1 ≤ 4 * (4 : ℝ) ^ r * L2 ^ r := by
      have hpow : (2 * (2 * L2)) ^ r = (4 : ℝ) ^ r * L2 ^ r := by
        rw [show 2 * (2 * L2) = 4 * L2 by ring, mul_pow]
      rw [hpow]
      have hge1 : (1 : ℝ) ≤ (4 : ℝ) ^ r * L2 ^ r :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))
      linarith
    have h2 : (2 * L2) ^ r = (2 : ℝ) ^ r * L2 ^ r := mul_pow 2 L2 r
    have h8 : (2 : ℝ) ^ r * (4 : ℝ) ^ r = (8 : ℝ) ^ r := by rw [← mul_pow]; norm_num
    have hL2_pow : L2 ^ r * L2 ^ r * L2 ≤ L2 ^ (2 * r + 2) := by
      rw [← pow_add, ← pow_succ]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    calc (2 * L2) ^ r * (2 * (2 * (2 * L2)) ^ r + 1) * L2
        ≤ ((2 : ℝ) ^ r * L2 ^ r) * (4 * (4 : ℝ) ^ r * L2 ^ r) * L2 := by
          rw [h2]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hll0.le
      _ = 4 * ((2 : ℝ) ^ r * (4 : ℝ) ^ r) * (L2 ^ r * L2 ^ r * L2) := by ring
      _ = (4 * (8 : ℝ) ^ r) * (L2 ^ r * L2 ^ r * L2) := by rw [h8]
      _ ≤ (4 * (8 : ℝ) ^ r) * L2 ^ (2 * r + 2) := mul_le_mul_of_nonneg_left hL2_pow (by positivity)
  calc |∑ J ∈ (chainsBlk θ B N k).attach, _|
      ≤ ∑ J ∈ (chainsBlk θ B N k).attach, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _J ∈ (chainsBlk θ B N k).attach,
          C_max * (max cM 1) ^ r * (((r : ℝ) / Real.log 2) + 3) * (2 * (2 * (2 * L2)) ^ r + 1) *
            L2 * L ^ (-(2 * α)) * ((x : ℝ) / L) := Finset.sum_le_sum hper_J
    _ = ((chainsBlk θ B N k).attach.card : ℝ) *
          (C_max * (max cM 1) ^ r * (((r : ℝ) / Real.log 2) + 3) * (2 * (2 * (2 * L2)) ^ r + 1) *
            L2 * L ^ (-(2 * α)) * ((x : ℝ) / L)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * L2) ^ r *
          (C_max * (max cM 1) ^ r * (((r : ℝ) / Real.log 2) + 3) * (2 * (2 * (2 * L2)) ^ r + 1) *
            L2 * L ^ (-(2 * α)) * ((x : ℝ) / L)) :=
          mul_le_mul_of_nonneg_right hchains_card (by positivity)
    _ = C_max * (max cM 1) ^ r * (((r : ℝ) / Real.log 2) + 3) *
          ((2 * L2) ^ r * (2 * (2 * (2 * L2)) ^ r + 1) * L2) * L ^ (-(2 * α)) * ((x : ℝ) / L) := by ring
    _ ≤ C_max * (max cM 1) ^ r * (((r : ℝ) / Real.log 2) + 3) *
          ((4 * (8 : ℝ) ^ r) * L2 ^ (2 * r + 2)) * L ^ (-(2 * α)) * ((x : ℝ) / L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfactor_le (by positivity)) (by positivity)) (by positivity)
    _ = C_max * (max cM 1) ^ r * (((r : ℝ) / Real.log 2) + 3) * (4 * (8 : ℝ) ^ r) *
          L2 ^ (2 * r + 2) * L ^ (-(2 * α)) * ((x : ℝ) / L) := by ring

set_option maxHeartbeats 800000 in
theorem typeII_Munion_bound_odd {b : ℤ} (hb : b ≠ 0)
    {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k) (hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k)
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    {ζ : ℝ} (hζlo : (1 : ℝ) / 2 ≤ ζ) (hζ1 : ζ < 1)
    {δd : ℝ} (hδ0 : 0 < δd) (hδhi : δd ≤ 1 / 200) :
    ∃ ζ' : ℝ, ζ < ζ' ∧ ζ' < 1 ∧ ∃ B₀ : ℝ, 12 ≤ B₀ ∧
      ∀ B : ℝ, B₀ ≤ B → ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
        ∀ τ : ℝ, 0 < τ → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
          |T3 (Nat.floor (x : ℝ)) (Real.exp (Real.log (x : ℝ) ^ ζ')) ((x : ℝ) ^ (1 / 10 : ℝ)) ((x : ℝ) ^ (1 / 10 : ℝ))
            (FM (x : ℝ) b ((Munion θ B ζ δd r (Naux b x)).image (2 * ·)) (wLog (x : ℝ)) (η * (x : ℝ)) (x : ℝ))| ≤
            τ * ((x : ℝ) / Real.log (x : ℝ)) := by
  have hne : (Finset.Icc 7 r).Nonempty := ⟨7, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩
  let θ₂ : ℕ → ℝ := fun k => (θ k + gamma k) / 2
  have hθ₂_props : ∀ k ∈ Finset.Icc 7 r,
      0 < θ₂ k ∧ θ k < θ₂ k ∧ θ₂ k < gamma k ∧ θ₂ k < 1 / 2 ∧
      0 < ((k : ℝ) - 6) - (2 * (k : ℝ) + 4) * θ₂ k := by
    intro k hk
    have hk7 := (Finset.mem_Icc.mp hk).1
    have h1 := hθ_pos k hk
    have h2 := hθ_lt k hk
    have h3 : gamma k < 1 / 2 := gamma_lt_half k
    have h4 : gamma k = ((k : ℝ) - 6) / (2 * (k : ℝ) + 4) := by unfold gamma; rw [ite_eq_left hk7]
    have hden : (0 : ℝ) < 2 * (k : ℝ) + 4 := by positivity
    have h5 : (2 * (k : ℝ) + 4) * θ₂ k < (k : ℝ) - 6 := by
      have hlt : θ₂ k < ((k : ℝ) - 6) / (2 * (k : ℝ) + 4) := by dsimp [θ₂]; linarith
      exact (lt_div_iff₀' hden).mp hlt
    exact ⟨by dsimp [θ₂]; linarith, by dsimp [θ₂]; linarith, by dsimp [θ₂]; linarith,
      by dsimp [θ₂]; linarith, by linarith⟩
  let g_min : ℝ := (Finset.Icc 7 r).inf' hne (fun k => ((k : ℝ) - 6) - (2 * (k : ℝ) + 4) * θ₂ k)
  have hg_pos : 0 < g_min := (Finset.lt_inf'_iff hne).mpr fun k hk => (hθ₂_props k hk).2.2.2.2
  let θ₂_max : ℝ := (Finset.Icc 7 r).sup' hne θ₂
  have hθ₂_max_lt : θ₂_max < 1 / 2 := (Finset.sup'_lt_iff hne).mpr fun k hk => (hθ₂_props k hk).2.2.2.1
  let α : ℝ := min ((1 - ζ) / 4) (min ((1 / 2 - θ₂_max) / 4) (g_min / (4 * (r : ℝ) + 32)))
  have hα0 : 0 < α := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  have hα_ζ : α ≤ (1 - ζ) / 4 := min_le_left _ _
  have hα_θ : α ≤ (1 / 2 - θ₂_max) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hα_g : α ≤ g_min / (4 * (r : ℝ) + 32) := (min_le_right _ _).trans (min_le_right _ _)
  let ζ_in : ℝ := 1 - 2 * α
  let ζ' : ℝ := 1 - α
  let C : ℝ := α
  let E : ℕ → ℝ := fun k => 5 + 2 * θ₂ k + 2 * α
  let ϱ : ℕ → ℝ := fun k => 1 - θ₂ k - α
  let ι : ℕ → ℝ := fun k => 1 - 2 * θ₂ k - 2 * α
  have hζ_lt_ζ' : ζ < ζ' := by dsimp [ζ']; linarith
  have hζ'_lt1 : ζ' < 1 := by dsimp [ζ']; linarith
  have hTII_k : ∀ k ∈ Finset.Icc 7 r,
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        let L := Real.log x
        ∀ lam : ℕ → ℝ, Fam71 x k lam (B071S (θ₂ k) ζ_in (ι k) (ϱ k) C (E k) k) (θ₂ k) →
        ∀ u0 v0 : ℝ, 4 * x ^ (3 / 4 : ℝ) ≤ u0 → u0 ≤ v0 → v0 ≤ x →
        ∀ c : ℕ → ℝ, (∀ w, |c w| ≤ 1) →
        ∀ ς : ℝ, 0 ≤ ς →
          (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), (c q) ^ 2 ≤ ς ^ 2 * Q) →
        |T3 (Nat.floor x) (Real.exp (L ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
          (FcShiftRaw b k lam c u0 v0)| ≤
          C₀ * Vmass71 k lam * Scl71 k lam * x * L ^ (2 - C - E k / 2) * (ς + 1 / L) * Real.log L := by
    intro k hk
    obtain ⟨hθ0, _, _, hθhalf, hgk⟩ := hθ₂_props k hk
    have hk7 : 7 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkr : k ≤ r := (Finset.mem_Icc.mp hk).2
    have hθ_le_max : θ₂ k ≤ θ₂_max := Finset.le_sup' (f := θ₂) hk
    have hgk_ge : g_min ≤ ((k : ℝ) - 6) - (2 * (k : ℝ) + 4) * θ₂ k :=
      Finset.inf'_le _ hk
    have hα_mul : (4 * (r : ℝ) + 32) * α ≤ g_min := by
      have := mul_le_mul_of_nonneg_left hα_g (by positivity : (0 : ℝ) ≤ 4 * (r : ℝ) + 32)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have hkR : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
    have hF_eq : E k + 4 * C - 2 * ζ_in = 3 + 2 * θ₂ k + 10 * α := by dsimp [E, C, ζ_in]; ring
    have hιk : (2 * (k : ℝ) + 20) * α < ((k : ℝ) - 6) - (2 * (k : ℝ) + 4) * θ₂ k := by nlinarith
    have h2F : 2 * (E k + 4 * C - 2 * ζ_in) < ι k * (k : ℝ) := by
      rw [hF_eq]; dsimp [ι]; nlinarith
    have hFϱ : (E k + 4 * C - 2 * ζ_in) + ϱ k < ι k * (k : ℝ) := by
      rw [hF_eq]; dsimp [ϱ]; linarith [h2F, show 3 + 2 * θ₂ k + 10 * α + (1 - θ₂ k - α) < 2 * (3 + 2 * θ₂ k + 10 * α) by linarith]
    have hHk : Hyp71S (θ₂ k) ζ_in (ι k) (ϱ k) C (E k) k :=
      ⟨hθ0, hθhalf, by dsimp [ζ_in]; linarith, by dsimp [ζ_in]; linarith,
       by dsimp [ι]; linarith, by dsimp [ι, ϱ]; linarith, by dsimp [ϱ]; linarith,
       hα0, by dsimp [E]; linarith, by rw [hF_eq]; linarith, by omega, h2F, hFϱ⟩
    have hζ'_gt : max (1 / 2) (max (θ₂ k) ζ_in) < ζ' :=
      max_lt (by dsimp [ζ']; linarith) (max_lt (by dsimp [ζ']; linarith) (by dsimp [ζ_in, ζ']; linarith))
    have hF'_pos : 0 < E k + 4 * C - 2 * ζ' := by dsimp [E, C, ζ']; linarith
    exact typeII_weight_bound (θ₂ k) ζ_in (ι k) (ϱ k) C (E k) ζ' k hHk hζ'_gt hζ'_lt1 hF'_pos b hb
  let B₀ : ℝ := max 12 ((Finset.Icc 7 r).sup' hne (fun k => B071S (θ₂ k) ζ_in (ι k) (ϱ k) C (E k) k))
  refine ⟨ζ', hζ_lt_ζ', hζ'_lt1, B₀, le_max_left _ _, fun B hB η hη hη4 τ hτ => ?_⟩
  have hB12 : 12 ≤ B := (le_max_left _ _).trans hB
  let fC : ℕ → ℝ := fun k => if hk : k ∈ Finset.Icc 7 r then Classical.choose (hTII_k k hk) else 1
  have hfC_pos : ∀ k ∈ Finset.Icc 7 r, 0 < fC k := fun k hk => by
    dsimp [fC]; rw [dite_eq_left hk]; exact (Classical.choose_spec (hTII_k k hk)).1
  let fx₀ : ℕ → ℝ := fun k => if hk : k ∈ Finset.Icc 7 r then Classical.choose (Classical.choose_spec (hTII_k k hk)).2 else 3
  let C_max : ℝ := (Finset.Icc 7 r).sup' hne fC
  have hCmax_pos : 0 < C_max := lt_of_lt_of_le (hfC_pos 7 (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)) (Finset.le_sup' (f := fC) (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩))
  let x_max : ℝ := (Finset.Icc 7 r).sup' hne fx₀
  obtain ⟨CM, MM, hCM, hMert⟩ := mertens_second
  obtain ⟨Cm, hCm, hM2⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  let cM : ℝ := Real.log 2 + 2 * Cm / Real.log 2
  have hcM1 : 1 ≤ max cM 1 := le_max_right _ _
  obtain ⟨N_mu, hMu⟩ := Munion_properties hr hθ_pos hθ_lt hθ_mono hB12 hζlo hζ1 hδ0 hδhi (η := 1 / 4) (by norm_num) le_rfl
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlogN : Tendsto (fun x : ℕ => Real.log (Naux b x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Naux_tendsto b))
  have hllN : Tendsto (fun x : ℕ => Real.log (Real.log (Naux b x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogN
  -- For each `k ∈ Icc 7 r`, `(log (Naux b x)) ^ (θ k) ≤ (log x) ^ (θ₂ k)` eventually
  have hθ_dom_all : ∀ᶠ x : ℕ in atTop, ∀ k ∈ Finset.Icc 7 r,
      lam0 B (Naux b x) ≤ (Real.log (Naux b x : ℝ)) ^ (θ k) ∧
      (Real.log (Naux b x : ℝ)) ^ (θ k) ≤ (Real.log (x : ℝ)) ^ (θ₂ k) := by
    rw [Filter.eventually_all_finset]
    intro k hk
    have hgap_k : 0 < θ₂ k - θ k := by linarith [(hθ₂_props k hk).2.1]
    have hlam_ev : ∀ᶠ x : ℕ in atTop, lam0 B (Naux b x) ≤ (Real.log (Naux b x : ℝ)) ^ (θ k) := by
      have h1 := ((isLittleO_log_rpow_atTop (hθ_pos k hk)).const_mul_left B).bound one_pos
      filter_upwards [hlogN.eventually h1, hlogN.eventually (eventually_ge_atTop (2 : ℝ))] with x hx hL2
      rw [one_mul, Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
      exact hx
    have hpow_ev : ∀ᶠ x : ℕ in atTop, (Real.log (Naux b x : ℝ)) ^ (θ k) ≤ (Real.log (x : ℝ)) ^ (θ₂ k) := by
      have h1 := ((tendsto_rpow_atTop hgap_k).comp hlog).eventually (eventually_ge_atTop ((2 : ℝ) ^ (θ k)))
      filter_upwards [h1, eventually_ge_atTop (max (b.natAbs + 10) 10),
        hlog.eventually (eventually_ge_atTop (4 : ℝ))] with x hx1 hx hL4
      have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by have := (le_max_right _ _).trans hx; omega
      have hNle4x : (Naux b x : ℝ) ≤ 4 * (x : ℝ) := by
        have := Naux_le b x; have := (le_max_left _ _).trans hx; exact_mod_cast (show Naux b x ≤ 4 * x by omega)
      have hLN_le : Real.log (Naux b x : ℝ) ≤ 2 * Real.log (x : ℝ) := by
        have h1' : Real.log (Naux b x : ℝ) ≤ Real.log (4 * (x : ℝ)) := Real.log_le_log (by exact_mod_cast show 0 < Naux b x by have := Naux_ge b x; omega) hNle4x
        rw [Real.log_mul (by norm_num) hx0.ne'] at h1'
        have : Real.log 4 ≤ 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
        linarith
      calc (Real.log (Naux b x : ℝ)) ^ (θ k)
          ≤ (2 * Real.log (x : ℝ)) ^ (θ k) := Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast show 1 ≤ Naux b x by have := Naux_ge b x; omega)) hLN_le (hθ_pos k hk).le
        _ = (2 : ℝ) ^ (θ k) * (Real.log (x : ℝ)) ^ (θ k) := Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ (Real.log (x : ℝ)) ^ (θ₂ k - θ k) * (Real.log (x : ℝ)) ^ (θ k) :=
            mul_le_mul_of_nonneg_right hx1 (Real.rpow_nonneg (by linarith) _)
        _ = (Real.log (x : ℝ)) ^ (θ₂ k) := by rw [← Real.rpow_add (by linarith)]; ring_nf
    exact hlam_ev.and hpow_ev
  -- Final decay: `K_tot * (log L) ^ (2 * r + 2) * L ^ (-2 * α) ≤ τ`
  let K_tot : ℝ := ((r : ℝ) + 1) * C_max * (max cM 1) ^ r * (((r : ℝ) / Real.log 2) + 3) * (4 * (8 : ℝ) ^ r)
  have hKtot_pos : 0 < K_tot := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hdecay : ∀ᶠ x : ℕ in atTop,
      K_tot * (Real.log (Real.log (x : ℝ))) ^ (2 * r + 2) * (Real.log (x : ℝ)) ^ (-(2 * α)) ≤ τ := by
    have hlo := (isLittleO_log_rpow_rpow_atTop ((2 * r + 2 : ℕ) : ℝ) (show (0 : ℝ) < 2 * α by linarith)).bound
      (show (0 : ℝ) < τ / K_tot by positivity)
    filter_upwards [hlog.eventually hlo, hlog.eventually (eventually_ge_atTop (4 : ℝ))] with x hx hL4
    have hL0 : 0 < Real.log (x : ℝ) := by linarith
    have hll0 : 0 < Real.log (Real.log (x : ℝ)) := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hll0.le _), Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.rpow_natCast] at hx
    have hmul := mul_le_mul_of_nonneg_left hx hKtot_pos.le
    rw [← mul_assoc, mul_div_cancel₀ _ hKtot_pos.ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hL0.le (-(2 * α)))
    have hcancel : (Real.log (x : ℝ)) ^ (2 * α) * (Real.log (x : ℝ)) ^ (-(2 * α)) = 1 := by
      rw [← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
    linarith [show τ * (Real.log (x : ℝ)) ^ (2 * α) * (Real.log (x : ℝ)) ^ (-(2 * α)) = τ by rw [mul_assoc, hcancel, mul_one]]
  -- Geometric/size thresholds on `x`
  have hgeom : ∀ᶠ x : ℕ in atTop,
      x_max ≤ (x : ℝ) ∧ 4 * (x : ℝ) ^ (3 / 4 : ℝ) ≤ η * (x : ℝ) ∧
      (b.natAbs : ℝ) < (η / 2) * (x : ℝ) ∧
      (Naux b x : ℝ) ^ (2 * δd) < (1 / 4 : ℝ) * (Naux b x : ℝ) ^ ((1 : ℝ) / 2) ∧
      (Naux b x : ℝ) ^ (2 * δd) ≤ (Naux b x : ℝ) / 8 ∧
      2 * (Naux b x : ℝ) ^ (2 * δd) * (Naux b x : ℝ) ^ ((1 : ℝ) / 2) < (η / 2) * (x : ℝ) ∧
      Real.log (Real.log (Naux b x : ℝ)) ≤ 2 * Real.log (Real.log (x : ℝ)) := by
    have h1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 / η))
    have h2 := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 - 2 * δd by linarith)).comp
      (tendsto_natCast_atTop_atTop.comp (Naux_tendsto b))).eventually (eventually_gt_atTop (32 / η))
    have h3 := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 - 2 * δd by linarith)).comp
      (tendsto_natCast_atTop_atTop.comp (Naux_tendsto b))).eventually (eventually_ge_atTop (8 : ℝ))
    have h4 := (ll_Naux_ratio_tendsto b).eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2))
    filter_upwards [eventually_ge_atTop (max (Nat.ceil x_max + 10) (max (Nat.ceil (2 * (b.natAbs : ℝ) / η) + 10) (b.natAbs + 100))),
      h1, h2, h3, h4, hll.eventually (eventually_ge_atTop (1 : ℝ))] with x hx h1x h2x h3x h4x hll1
    have hx100 : 100 ≤ x := by have := (le_max_right _ _).trans ((le_max_right _ _).trans hx); omega
    have hxb : b.natAbs + 100 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
    have hN0 : (0 : ℝ) < (Naux b x : ℝ) := by exact_mod_cast show 0 < Naux b x by have := Naux_ge b x; omega
    have hNle4x : (Naux b x : ℝ) ≤ 4 * (x : ℝ) := by have := Naux_le b x; exact_mod_cast (show Naux b x ≤ 4 * x by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (Nat.ceil x_max : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show Nat.ceil x_max ≤ x by have := (le_max_left _ _).trans hx; omega)
      exact (Nat.le_ceil _).trans this
    · change 4 / η ≤ (x : ℝ) ^ (1 / 4 : ℝ) at h1x
      have hm := mul_le_mul_of_nonneg_left h1x hη.le
      rw [mul_div_cancel₀ _ hη.ne'] at hm
      calc 4 * (x : ℝ) ^ (3 / 4 : ℝ) ≤ (η * (x : ℝ) ^ (1 / 4 : ℝ)) * (x : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hm (by positivity)
        _ = η * ((x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (3 / 4 : ℝ)) := by ring
        _ = η * (x : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    · have hceil : (Nat.ceil (2 * (b.natAbs : ℝ) / η) : ℝ) + 1 ≤ (x : ℝ) := by
        exact_mod_cast (show Nat.ceil (2 * (b.natAbs : ℝ) / η) + 1 ≤ x by
          have := (le_max_left _ _).trans ((le_max_right _ _).trans hx); omega)
      have hlt : 2 * (b.natAbs : ℝ) / η < (x : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
      have hm := mul_lt_mul_of_pos_left hlt hη
      rw [mul_div_cancel₀ _ hη.ne'] at hm; linarith
    · change 32 / η < (Naux b x : ℝ) ^ ((1 : ℝ) / 2 - 2 * δd) at h2x
      have hgt4 : (4 : ℝ) < (Naux b x : ℝ) ^ ((1 : ℝ) / 2 - 2 * δd) := by
        have : (4 : ℝ) ≤ 32 / η := by rw [le_div_iff₀ hη]; linarith
        linarith
      have hm := mul_lt_mul_of_pos_right hgt4 (Real.rpow_pos_of_pos hN0 (2 * δd))
      rw [← Real.rpow_add hN0, sub_add_cancel] at hm; linarith
    · change (8 : ℝ) ≤ (Naux b x : ℝ) ^ (1 - 2 * δd) at h3x
      have hm := mul_le_mul_of_nonneg_right h3x (Real.rpow_nonneg hN0.le (2 * δd))
      rw [← Real.rpow_add hN0, sub_add_cancel, Real.rpow_one] at hm; linarith
    · change 32 / η < (Naux b x : ℝ) ^ ((1 : ℝ) / 2 - 2 * δd) at h2x
      have hm := mul_lt_mul_of_pos_right h2x (Real.rpow_pos_of_pos hN0 (2 * δd + 1 / 2))
      rw [← Real.rpow_add hN0, show ((1 : ℝ) / 2 - 2 * δd) + (2 * δd + 1 / 2) = 1 by ring, Real.rpow_one] at hm
      have hpow : (Naux b x : ℝ) ^ (2 * δd) * (Naux b x : ℝ) ^ ((1 : ℝ) / 2) = (Naux b x : ℝ) ^ (2 * δd + 1 / 2) :=
        (Real.rpow_add hN0 _ _).symm
      rw [← hpow] at hm
      have hm2 := mul_lt_mul_of_pos_left hm hη
      rw [← mul_assoc, mul_div_cancel₀ _ hη.ne'] at hm2
      have hN4 : η * (Naux b x : ℝ) ≤ 4 * η * (x : ℝ) := by nlinarith only [hNle4x, hη]
      have hηx : 0 < η * (x : ℝ) := mul_pos hη hx0
      linarith only [hm2, hN4, hηx]
    · exact (div_le_iff₀ (by linarith : 0 < Real.log (Real.log (x : ℝ)))).mp h4x
  have hcomb : ∀ᶠ x : ℕ in atTop,
      |T3 (Nat.floor (x : ℝ)) (Real.exp (Real.log (x : ℝ) ^ ζ')) ((x : ℝ) ^ (1 / 10 : ℝ)) ((x : ℝ) ^ (1 / 10 : ℝ))
        (FM (x : ℝ) b ((Munion θ B ζ δd r (Naux b x)).image (2 * ·)) (wLog (x : ℝ)) (η * (x : ℝ)) (x : ℝ))| ≤
        τ * ((x : ℝ) / Real.log (x : ℝ)) := by
    filter_upwards [(Naux_tendsto b).eventually (eventually_ge_atTop (max N_mu 100)),
      eventually_ge_atTop (100 : ℕ), hlog.eventually (eventually_ge_atTop (4 : ℝ)),
      hll.eventually (eventually_ge_atTop (2 : ℝ)), hlogN.eventually (eventually_ge_atTop (4 : ℝ)),
      hllN.eventually (eventually_ge_atTop (max 2 (|MM| + CM + 2))),
      hθ_dom_all, hdecay, hgeom] with x hNbig hx100 hL4 hll2 hLN4 hllN_big hθdom hdec hgm
    set N := Naux b x
    set L := Real.log (x : ℝ)
    set L2 := Real.log (Real.log (x : ℝ))
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
    have hL0 : 0 < L := by linarith
    have hLN0 : 0 < Real.log (N : ℝ) := by linarith
    have hll0 : 0 < L2 := by linarith
    have hllN0 : 0 < Real.log (Real.log (N : ℝ)) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hllN_big)
    have hNmu : N_mu ≤ N := (le_max_left _ _).trans hNbig
    have hN100 : 100 ≤ N := (le_max_right _ _).trans hNbig
    obtain ⟨hMGood, ha'_le2δ, hdisj, _, _, _⟩ := hMu N hNmu
    have hlam2 : (2 : ℝ) ≤ Real.exp (lam0 B N) := by
      have hllN2 : 2 ≤ Real.log (Real.log (N : ℝ)) := (le_max_left _ _).trans hllN_big
      have h1 : (2 : ℝ) ≤ lam0 B N := by unfold lam0; nlinarith only [hB12, hllN2]
      linarith only [h1, Real.add_one_le_exp (lam0 B N)]
    have hFM_eq : FM (x : ℝ) b ((Munion θ B ζ δd r N).image (2 * ·)) (wLog (x : ℝ)) (η * (x : ℝ)) (x : ℝ) =
        fun n => ∑ k ∈ Finset.Icc 7 r, ∑ J ∈ (chainsBlk θ B N k).attach,
          FcShiftRaw b k (lamOfChain B N k J.1 (chain_mem_info J.2).2.1)
            (cJShiftOdd b θ B ζ δd r x k J.1) (η * (x : ℝ)) (x : ℝ) n :=
      funext fun n => FM_eq_sum_FcShiftRaw_odd (by linarith) (by linarith) hlam2 hgm.2.2.1 hgm.2.2.2.2.2.1
        hMGood.pos ha'_le2δ hdisj n
    rw [hFM_eq, T3_sum_real]
    have hMsum : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
      have h1 := (abs_le.mp (hMert (N : ℝ) (by exact_mod_cast show 2 ≤ N by omega))).2
      rw [Nat.floor_natCast] at h1
      have hCM1 : CM / Real.log (N : ℝ) ≤ CM := div_le_self hCM.le (by linarith)
      have hbig := (le_max_right _ _).trans hllN_big
      linarith [le_abs_self MM]
    have hsum_k : ∀ k ∈ Finset.Icc 7 r,
        |T3 (Nat.floor (x : ℝ)) (Real.exp (L ^ ζ')) ((x : ℝ) ^ (1 / 10 : ℝ)) ((x : ℝ) ^ (1 / 10 : ℝ))
          (fun n => ∑ J ∈ (chainsBlk θ B N k).attach,
            FcShiftRaw b k (lamOfChain B N k J.1 (chain_mem_info J.2).2.1)
              (cJShiftOdd b θ B ζ δd r x k J.1) (η * (x : ℝ)) (x : ℝ) n)| ≤
        C_max * (max cM 1) ^ r * (((r : ℝ) / Real.log 2) + 3) * (4 * (8 : ℝ) ^ r) *
          L2 ^ (2 * r + 2) * L ^ (-(2 * α)) * ((x : ℝ) / L) := by
      intro k hk
      have hk7 : 7 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkr : k ≤ r := (Finset.mem_Icc.mp hk).2
      have hfk_le : fC k ≤ C_max := Finset.le_sup' (f := fC) hk
      have hfx_le : fx₀ k ≤ (x : ℝ) := (Finset.le_sup' (f := fx₀) hk).trans hgm.1
      have hTII_this := (Classical.choose_spec (Classical.choose_spec (hTII_k k hk)).2).2
      have hfC_eq : Classical.choose (hTII_k k hk) = fC k := by dsimp [fC]; rw [dite_eq_left hk]
      have hfx_eq : Classical.choose (Classical.choose_spec (hTII_k k hk)).2 = fx₀ k := by dsimp [fx₀]; rw [dite_eq_left hk]
      have hfk_le' : Classical.choose (hTII_k k hk) ≤ C_max := by rw [hfC_eq]; exact hfk_le
      have hfx_le' : Classical.choose (Classical.choose_spec (hTII_k k hk)).2 ≤ (x : ℝ) := by rw [hfx_eq]; exact hfx_le
      have hB_le_k : B071S (θ₂ k) ζ_in (ι k) (ϱ k) C (E k) k ≤ B :=
        (Finset.le_sup' (f := fun k => B071S (θ₂ k) ζ_in (ι k) (ϱ k) C (E k) k) hk).trans
          ((le_max_right _ _).trans hB)
      exact typeII_Munion_per_k (b := b) (r := r) (k := k) (x := x) (θ := θ) (B := B) (ζ := ζ) (δd := δd)
        (η := η) (α := α) (C_max := C_max) (C₀ := Classical.choose (hTII_k k hk))
        (θ₂k := θ₂ k) (ζ' := ζ') (B0k := B071S (θ₂ k) ζ_in (ι k) (ϱ k) C (E k) k) (Cm := Cm)
        hk7 hkr hB12 hB_le_k (by linarith) hη hCmax_pos hfk_le' hCm hM2 hx100 hL4 hll2 hLN4
        ((le_max_left _ _).trans hllN_big) hgm.2.2.2.2.2.2 hMsum
        ((hθ₂_props k hk).2.1.trans (hθ₂_props k hk).2.2.2.1) (hθ₂_props k hk).1
        (hθdom k hk).1 (hθdom k hk).2 hgm.2.1 (by linarith)
        (hTII_this (x : ℝ) hfx_le')
    have hcard_Icc : ((Finset.Icc 7 r).card : ℝ) ≤ (r : ℝ) + 1 := by
      rw [Nat.card_Icc]; exact_mod_cast (show r + 1 - 7 ≤ r + 1 by omega)
    calc |∑ k ∈ Finset.Icc 7 r, _|
        ≤ ∑ k ∈ Finset.Icc 7 r, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 7 r,
            C_max * (max cM 1) ^ r * (((r : ℝ) / Real.log 2) + 3) * (4 * (8 : ℝ) ^ r) *
              L2 ^ (2 * r + 2) * L ^ (-(2 * α)) * ((x : ℝ) / L) := Finset.sum_le_sum hsum_k
      _ = ((Finset.Icc 7 r).card : ℝ) *
            (C_max * (max cM 1) ^ r * (((r : ℝ) / Real.log 2) + 3) * (4 * (8 : ℝ) ^ r) *
              L2 ^ (2 * r + 2) * L ^ (-(2 * α)) * ((x : ℝ) / L)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((r : ℝ) + 1) *
            (C_max * (max cM 1) ^ r * (((r : ℝ) / Real.log 2) + 3) * (4 * (8 : ℝ) ^ r) *
              L2 ^ (2 * r + 2) * L ^ (-(2 * α)) * ((x : ℝ) / L)) := by
            have : 0 < Real.log 2 := Real.log_pos (by norm_num)
            exact mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
      _ = (K_tot * L2 ^ (2 * r + 2) * L ^ (-(2 * α))) * ((x : ℝ) / L) := by dsimp [K_tot]; ring
      _ ≤ τ * ((x : ℝ) / L) := mul_le_mul_of_nonneg_right hdec (by positivity)
  exact eventually_atTop.mp hcomb

end

end KcOmegaShiftOdd
