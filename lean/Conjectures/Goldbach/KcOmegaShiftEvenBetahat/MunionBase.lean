import Mathlib
import Conjectures.Goldbach.KcOmegaShiftEvenBetahat.BaseComb

namespace KcOmegaShiftEven

open Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

structure MGood (ζ B : ℝ) (N r : ℕ) (M : Finset ℕ) : Prop where
  pos : ∀ a ∈ M, 1 ≤ a
  le_N : ∀ a ∈ M, a ≤ N
  sqf : ∀ a ∈ M, Squarefree a
  card_pf : ∀ a ∈ M, a.primeFactors.card = r
  cop : ∀ a ∈ M, Nat.Coprime a N
  pf_lo : ∀ a ∈ M, ∀ p ∈ a.primeFactors, (Real.log (N : ℝ)) ^ B < (p : ℝ)
  pf_hi : ∀ a ∈ M, ∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz ζ N
  card_le : (M.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100)
  sum_inv_le : (∑ a ∈ M, (1 : ℝ) / (a : ℝ)) ≤ (2 * Real.log (Real.log (N : ℝ))) ^ r

def lam0 (B : ℝ) (N : ℕ) : ℝ := B * Real.log (Real.log (N : ℝ))

def Bk (θ : ℕ → ℝ) (B : ℝ) (N k : ℕ) : ℕ :=
  if 7 ≤ k then Nat.floor (Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) / Real.log 2) else 0

def Pblk (B : ℝ) (N i : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor (Real.exp (((2 : ℕ) ^ i : ℝ) * lam0 B N)) + 1)).filter
    (fun p => Nat.Prime p ∧ Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lam0 B N) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lam0 B N) ∧ ¬ ((p : ℤ) ∣ (N : ℤ)))

def omegaBlk (B : ℝ) (N i n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter
    (fun p => Nat.Prime p ∧ Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lam0 B N) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lam0 B N) ∧ ¬ ((p : ℤ) ∣ (N : ℤ)) ∧ p ∣ n)).card

def HnBlk (θ : ℕ → ℝ) (B : ℝ) (r N n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Bk θ B N r)).filter (fun i => 1 ≤ omegaBlk B N i n)

def gsBlk (H : Finset ℕ) (t : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (sInf {h : ℕ | h ∈ H}) (fun _ gt => sInf {h : ℕ | h ∈ H ∧ gt + 3 ≤ h}) t

def typBlk (θ : ℕ → ℝ) (B : ℝ) (N : ℕ) (H : Finset ℕ) (k : ℕ) : Prop :=
  (∀ t ∈ Finset.range k, gsBlk H t ∈ H) ∧ gsBlk H (k - 1) ≤ Bk θ B N k

def typfamBlk (θ : ℕ → ℝ) (B : ℝ) (r N : ℕ) (H : Finset ℕ) : Prop :=
  ∃ k ∈ Finset.Icc 7 r, typBlk θ B N H k

def chainsBlk (θ : ℕ → ℝ) (B : ℝ) (N k : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 (Bk θ B N k)).powersetCard k).filter
    (fun J => ∀ i ∈ J, ∀ l ∈ J, i ≠ l → 3 ≤ i - l ∨ 3 ≤ l - i)

def AJBlk (B : ℝ) (N : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset (fun i : J => Pblk B N i)).image (fun f => ∏ i : J, f i)

def ZJBlk (θ : ℕ → ℝ) (B : ℝ) (N k : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Bk θ B N k)).filter (fun i => (∀ l ∈ J, i < l ∨ l + 3 ≤ i) ∧ ∃ l ∈ J, i < l)

def Dsmall (θ : ℕ → ℝ) (B ζ δd : ℝ) (r N k : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun d =>
    1 ≤ d ∧ Squarefree d ∧ d.primeFactors.card + k = r ∧ Nat.Coprime d N ∧
    (d : ℝ) ≤ (N : ℝ) ^ δd ∧
    (∀ p ∈ d.primeFactors, Real.exp (lam0 B N) < (p : ℝ) ∧ (p : ℝ) ≤ zz ζ N) ∧
    (∀ i ∈ J ∪ ZJBlk θ B N k J, omegaBlk B N i d = 0) ∧
    (∀ k' ∈ Finset.Icc 7 (k - 1), ¬ typBlk θ B N (J ∪ HnBlk θ B r N d) k'))

theorem mem_Dsmall {θ : ℕ → ℝ} {B ζ δd : ℝ} {r N k : ℕ} {J : Finset ℕ} {d : ℕ} :
    d ∈ Dsmall θ B ζ δd r N k J ↔
      d ≤ N ∧ 1 ≤ d ∧ Squarefree d ∧ d.primeFactors.card + k = r ∧ Nat.Coprime d N ∧
      (d : ℝ) ≤ (N : ℝ) ^ δd ∧
      (∀ p ∈ d.primeFactors, Real.exp (lam0 B N) < (p : ℝ) ∧ (p : ℝ) ≤ zz ζ N) ∧
      (∀ i ∈ J ∪ ZJBlk θ B N k J, omegaBlk B N i d = 0) ∧
      (∀ k' ∈ Finset.Icc 7 (k - 1), ¬ typBlk θ B N (J ∪ HnBlk θ B r N d) k') := by
  classical
  simp only [Dsmall, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]


/-- Admissible scale function `lam_J` attached to a 3-spaced chain `J ∈ chainsBlk θ B N k`. -/
def lamOfChain (B : ℝ) (N k : ℕ) (J : Finset ℕ) (hcard : J.card = k) (m : ℕ) : ℝ :=
  if h : 1 ≤ m ∧ m ≤ k then
    ((2 : ℝ) ^ ((J.orderEmbOfFin hcard ⟨m - 1, by omega⟩ : ℕ) - 1)) * lam0 B N
  else 0

theorem chain_mem_info {θ : ℕ → ℝ} {B : ℝ} {N k : ℕ} {J : Finset ℕ}
    (hJ : J ∈ chainsBlk θ B N k) :
    J ⊆ Finset.Icc 1 (Bk θ B N k) ∧ J.card = k ∧
      ∀ i ∈ J, ∀ l ∈ J, i ≠ l → 3 ≤ i - l ∨ 3 ≤ l - i := by
  obtain ⟨h1, hgap⟩ := Finset.mem_filter.mp hJ
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp h1
  exact ⟨hsub, hcard, hgap⟩

theorem two_pow_Bk_mul_lam0_le {θ : ℕ → ℝ} {B : ℝ} {N k : ℕ} (hk : 7 ≤ k)
    (hL1 : 1 < Real.log (N : ℝ)) (hB : 0 < B) (hlam_le : lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ k)) :
    ((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ k) := by
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hlam0 : 0 < lam0 B N := mul_pos hB (Real.log_pos hL1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : 1 ≤ (Real.log (N : ℝ)) ^ (θ k) / lam0 B N := (one_le_div hlam0).mpr hlam_le
  have harg : 0 ≤ Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hratio) hlog2.le
  unfold Bk; rw [ite_eq_left hk]
  have hfl : ((Nat.floor (Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) / Real.log 2) : ℕ) : ℝ) ≤
      Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) / Real.log 2 := Nat.floor_le harg
  have h2pow : ((2 : ℕ) ^ Nat.floor (Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) / Real.log 2) : ℝ) ≤
      (Real.log (N : ℝ)) ^ (θ k) / lam0 B N := by
    calc ((2 : ℕ) ^ Nat.floor (Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) / Real.log 2) : ℝ)
        = (2 : ℝ) ^ ((Nat.floor (Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) / Real.log 2) : ℕ) : ℝ) := by
            rw [Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) / Real.log 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
      _ = Real.exp (Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 1; field_simp
      _ = (Real.log (N : ℝ)) ^ (θ k) / lam0 B N := Real.exp_log (by positivity)
  exact (mul_le_mul_of_nonneg_right h2pow hlam0.le).trans_eq (div_mul_cancel₀ _ hlam0.ne')

theorem lamOfChain_valid {θ : ℕ → ℝ} {B : ℝ} {N k : ℕ} (hk : 7 ≤ k)
    (hL1 : 1 < Real.log (N : ℝ)) (hB : 0 < B) (hlam_le : lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ k))
    {J : Finset ℕ} (hJ : J ∈ chainsBlk θ B N k) :
    let hcard := (chain_mem_info hJ).2.1
    let lam := lamOfChain B N k J hcard
    lam0 B N ≤ lam 1 ∧ lam k ≤ (Real.log (N : ℝ)) ^ (θ k) ∧
      ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1) := by
  intro hcard lam
  obtain ⟨hsub, _, hgap⟩ := chain_mem_info hJ
  have hlam0 : 0 < lam0 B N := mul_pos hB (Real.log_pos hL1)
  have h1 : lam0 B N ≤ lam 1 := by
    dsimp only [lam, lamOfChain]
    rw [dite_eq_left (show 1 ≤ 1 ∧ 1 ≤ k by omega)]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((J.orderEmbOfFin hcard ⟨0, by omega⟩ : ℕ) - 1) :=
      one_le_pow₀ (by norm_num)
    nlinarith
  have hk_le : lam k ≤ (Real.log (N : ℝ)) ^ (θ k) := by
    dsimp only [lam, lamOfChain]
    rw [dite_eq_left (show 1 ≤ k ∧ k ≤ k by omega)]
    have hmem := Finset.orderEmbOfFin_mem J hcard ⟨k - 1, by omega⟩
    have hle_Bk : (J.orderEmbOfFin hcard ⟨k - 1, by omega⟩ : ℕ) - 1 ≤ Bk θ B N k :=
      Nat.sub_le_of_le_add ((Finset.mem_Icc.mp (hsub hmem)).2.trans (Nat.le_add_right _ 1))
    have hpow : (2 : ℝ) ^ ((J.orderEmbOfFin hcard ⟨k - 1, by omega⟩ : ℕ) - 1) ≤ ((2 : ℕ) ^ (Bk θ B N k) : ℝ) := by
      rw [Nat.cast_ofNat]; exact pow_le_pow_right₀ (by norm_num) hle_Bk
    exact (mul_le_mul_of_nonneg_right hpow hlam0.le).trans (two_pow_Bk_mul_lam0_le hk hL1 hB hlam_le)
  have hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1) := by
    intro i hi hik
    dsimp only [lam, lamOfChain]
    rw [dite_eq_left (show 1 ≤ i ∧ i ≤ k by omega), dite_eq_left (show 1 ≤ i + 1 ∧ i + 1 ≤ k by omega)]
    set e := J.orderEmbOfFin hcard
    have hidx_eq : (⟨i + 1 - 1, by omega⟩ : Fin k) = ⟨i, hik⟩ := Fin.ext (Nat.add_sub_cancel i 1)
    rw [hidx_eq]
    have hlt : e ⟨i - 1, by omega⟩ < e ⟨i, hik⟩ := e.strictMono (by simp [Fin.lt_def]; omega)
    have hmem1 : e ⟨i - 1, by omega⟩ ∈ J := Finset.orderEmbOfFin_mem J hcard ⟨i - 1, by omega⟩
    have hmem2 : e ⟨i, hik⟩ ∈ J := Finset.orderEmbOfFin_mem J hcard ⟨i, hik⟩
    have hge1 : 1 ≤ e ⟨i - 1, by omega⟩ := (Finset.mem_Icc.mp (hsub hmem1)).1
    have h3 : e ⟨i - 1, by omega⟩ + 3 ≤ e ⟨i, hik⟩ := by
      rcases hgap _ hmem1 _ hmem2 hlt.ne with h | h <;> omega
    have hsub3 : (e ⟨i - 1, by omega⟩ - 1) + 3 ≤ e ⟨i, hik⟩ - 1 := by omega
    have hpow : (8 : ℝ) * (2 : ℝ) ^ (e ⟨i - 1, by omega⟩ - 1) ≤ (2 : ℝ) ^ (e ⟨i, hik⟩ - 1) := by
      calc (8 : ℝ) * (2 : ℝ) ^ (e ⟨i - 1, by omega⟩ - 1)
          = (2 : ℝ) ^ ((e ⟨i - 1, by omega⟩ - 1) + 3) := by rw [pow_add]; ring
        _ ≤ (2 : ℝ) ^ (e ⟨i, hik⟩ - 1) := pow_le_pow_right₀ (by norm_num) hsub3
    have hpow_nn : 0 ≤ (2 : ℝ) ^ (e ⟨i - 1, by omega⟩ - 1) := by positivity
    nlinarith
  exact ⟨h1, hk_le, hsep⟩


theorem Pblk_disjoint {B : ℝ} {N i l : ℕ} (hlam : 0 < lam0 B N) (hne : i ≠ l) :
    Disjoint (Pblk B N i) (Pblk B N l) := by
  have hlt : ∀ a b : ℕ, a < b → Disjoint (Pblk B N a) (Pblk B N b) := by
    intro a b hab
    refine Finset.disjoint_left.mpr fun p hpa hpb => ?_
    have hup := (Finset.mem_filter.mp hpa).2.2.2.1
    have hlo := (Finset.mem_filter.mp hpb).2.2.1
    have hpow : ((2 : ℕ) ^ a : ℝ) ≤ ((2 : ℕ) ^ (b - 1) : ℝ) := by
      rw [Nat.cast_ofNat]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (hup.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow hlam.le)))) hlo
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt i l h
  · exact (hlt l i h).symm


theorem AJBlk_coprime {B : ℝ} {N : ℕ} {J : Finset ℕ} {a : ℕ} (ha : a ∈ AJBlk B N J) :
    Nat.Coprime a N := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
  refine Nat.Coprime.prod_left fun i _ => ?_
  have hmem := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)
  have hnd : ¬ f i ∣ N := by exact_mod_cast hmem.2.2.2.2
  exact hmem.2.1.coprime_iff_not_dvd.mpr hnd

def Mset (θ : ℕ → ℝ) (B ζ δd : ℝ) (r N k : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (AJBlk B N J ×ˢ Dsmall θ B ζ δd r N k J).image (fun p => p.1 * p.2)

def Munion (θ : ℕ → ℝ) (B ζ δd : ℝ) (r N : ℕ) : Finset ℕ :=
  (Finset.Icc 7 r).biUnion fun k => (chainsBlk θ B N k).biUnion fun J => Mset θ B ζ δd r N k J

/-- Product map `(a, d) ↦ a * d` is injective on `AJBlk B N J ×ˢ Dsmall θ B ζ δd r N k J`. -/
theorem mul_injOn_AJ_Dsmall {θ : ℕ → ℝ} {B ζ δd : ℝ} {r N k : ℕ} {J : Finset ℕ}
    (hL1 : 1 < Real.log (N : ℝ)) (hB : 0 < B) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (↑(AJBlk B N J ×ˢ Dsmall θ B ζ δd r N k J) : Set (ℕ × ℕ)) := by
  intro ⟨a₁, d₁⟩ h₁ ⟨a₂, d₂⟩ h₂ heq
  obtain ⟨ha₁, hd₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
  obtain ⟨ha₂, hd₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
  dsimp only at ha₁ hd₁ ha₂ hd₂ heq
  obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp ha₁
  obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp ha₂
  have hf₁' := Fintype.mem_piFinset.mp hf₁
  have hf₂' := Fintype.mem_piFinset.mp hf₂
  have hlam0 : 0 < lam0 B N := mul_pos hB (Real.log_pos hL1)
  obtain ⟨_, hd₁pos, _⟩ := mem_Dsmall.mp hd₁
  obtain ⟨_, hd₂pos, _, _, _, _, _, hd₂_zero, _⟩ := mem_Dsmall.mp hd₂
  have hnd₂ : ∀ i ∈ J, ∀ p ∈ Pblk B N i, ¬ p ∣ d₂ := fun i hi p hp hpd => by
    have h0 := hd₂_zero i (Finset.mem_union_left _ hi)
    have hmem := Finset.mem_filter.mp hp
    have hpos : 0 < omegaBlk B N i d₂ := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hd₂pos hpd)),
        hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2, hpd⟩⟩
    omega
  have ha_eq : ∏ i : J, f₁ i = ∏ i : J, f₂ i := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hpi := (Finset.mem_filter.mp (hf₁' i)).2.1
    have hdvd : f₁ i ∣ (∏ l : J, f₂ l) * d₂ := by
      rw [← heq]; exact (Finset.dvd_prod_of_mem f₁ (Finset.mem_univ i)).trans (dvd_mul_right _ _)
    have hpf2 : f₁ i ∣ ∏ l : J, f₂ l :=
      (hpi.dvd_mul.mp hdvd).resolve_right (hnd₂ i.1 i.2 (f₁ i) (hf₁' i))
    obtain ⟨l, _, hl⟩ := (hpi.prime.dvd_finsetProd_iff f₂).mp hpf2
    have hpeq : f₁ i = f₂ l := (Nat.prime_dvd_prime_iff_eq hpi (Finset.mem_filter.mp (hf₂' l)).2.1).mp hl
    have hil : i = l := by
      by_contra hne
      have hval : (i : ℕ) ≠ (l : ℕ) := fun h => hne (Subtype.ext h)
      exact Finset.disjoint_left.mp (Pblk_disjoint hlam0 hval) (hf₁' i) (hpeq ▸ hf₂' l)
    exact hil ▸ hpeq
  have hapos : 0 < ∏ i : J, f₁ i :=
    Finset.prod_pos fun i _ => (Finset.mem_filter.mp (hf₁' i)).2.1.pos
  rw [ha_eq] at heq
  exact Prod.ext ha_eq (Nat.eq_of_mul_eq_mul_left (ha_eq ▸ hapos) heq)


private def W_nest_blk (θ : ℕ → ℝ) (B : ℝ) (r N n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 7 r, ∑ J ∈ chainsBlk θ B N k,
    ∑ a ∈ (AJBlk B N J).filter (fun a => a ∣ n),
      ∑ d ∈ Finset.range (n / a + 1),
        if 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) ∧ d ∣ n / a ∧ Nat.Prime (n / a / d) ∧
            (N : ℝ) ^ ((1 : ℝ) / 2) < ((n / a / d : ℕ) : ℝ) then
          (if Squarefree d ∧ d.primeFactors.card + k = r ∧ Nat.Coprime d N ∧
            (d : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) ∧ (∀ i ∈ J ∪ ZJBlk θ B N k J, omegaBlk B N i d = 0) ∧
            (∀ k' ∈ Finset.Icc 7 (k - 1), ¬ typBlk θ B N (J ∪ HnBlk θ B r N d) k') then (1 : ℝ) else 0)
        else 0

private theorem W_nest_blk_spec {θ : ℕ → ℝ} {B : ℝ} {r N : ℕ}
    (hN0 : (0 : ℝ) < (N : ℝ)) (hNne : N ≠ 0) (hlam1 : 1 ≤ lam0 B N) (hr : 7 ≤ r)
    (hBk_ge : ∀ k ∈ Finset.Icc 7 r, k ≤ Bk θ B N k)
    (hBk_mono : ∀ k ∈ Finset.Icc 7 (r - 1), Bk θ B N k ≤ Bk θ B N (k + 1))
    (h2Br : Real.exp (((2 : ℕ) ^ (Bk θ B N r) : ℝ) * lam0 B N) ≤ Real.exp ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)))
    (hexp : Real.exp (2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) * (N : ℝ) ^ ((1 : ℝ) / 5) < (N : ℝ) ^ ((1 : ℝ) / 2))
    (n : ℕ) (hn1 : 1 ≤ n) (hn3 : (n : ℝ) ≤ 3 * (N : ℝ)) :
    ((W_nest_blk θ B r N n = 0 ∨ W_nest_blk θ B r N n = 1) ∧
      (W_nest_blk θ B r N n ≠ 0 → Squarefree n ∧ n.primeFactors.card = r + 1)) ∧
    (∀ d0 q : ℕ, n = d0 * q → q.Prime → (N : ℝ) ^ ((1 : ℝ) / 2) < (q : ℝ) →
      (d0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) → Nat.Coprime d0 N → Squarefree d0 →
      d0.primeFactors.card = r → typfamBlk θ B r N (HnBlk θ B r N d0) →
      (∀ i ∈ Finset.Icc 1 (Bk θ B N r), omegaBlk B N i d0 ≤ 1) →
      W_nest_blk θ B r N n = 1) := by
  have hNV := Conjectures.Goldbach.KcOmegaNestedWeightV2 (N : ℤ) (N : ℝ) (lam0 B N) r (Bk θ B N) (r + 1)
    (by exact_mod_cast hNne) (by simp) hlam1 hr (by omega) hN0 hBk_ge hBk_mono h2Br hexp n hn1 hn3
  dsimp only at hNV
  simp only [Int.natAbs_natCast, Nat.add_sub_cancel] at hNV
  unfold W_nest_blk typfamBlk typBlk HnBlk omegaBlk gsBlk chainsBlk AJBlk ZJBlk Pblk
  convert hNV

private theorem Munion_scales {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k) (hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k)
    {B δd η : ℝ} (hB : 12 ≤ B) (hδ0 : 0 < δd) (hδhi : δd ≤ 1 / 200) (hη : 0 < η) (_hη4 : η ≤ 1 / 4) :
    ∃ CM MM : ℝ, 0 < CM ∧
      (∀ x : ℝ, 2 ≤ x → |∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        (Real.log (Real.log x) + MM)| ≤ CM / Real.log x) ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (∀ k ∈ Finset.Icc 7 r, lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ k) ∧ k ≤ Bk θ B N k) ∧
        100 ≤ N ∧ 3 ≤ Real.log (N : ℝ) ∧ 1 ≤ lam0 B N ∧
        Real.exp (2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) * (N : ℝ) ^ ((1 : ℝ) / 5) < (N : ℝ) ^ ((1 : ℝ) / 2) ∧
        Real.exp ((r : ℝ) * (Real.log (N : ℝ)) ^ (θ r)) ≤ (N : ℝ) ^ δd ∧
        (N : ℝ) ^ (2 * δd) < η * (N : ℝ) ^ ((1 : ℝ) / 2) ∧
        (N : ℝ) ^ (2 * δd) * (2 * ((N : ℝ) ^ ((1 : ℝ) / 2) + 2)) ≤ 3 * (N : ℝ) ∧
        (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ r / (Nat.factorial r : ℝ) ≤
          (2 * Real.log (Real.log (N : ℝ))) ^ r := by
  obtain ⟨CM, MM, hCM, hMert⟩ := mertens_second
  refine ⟨CM, MM, hCM, hMert, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hθr_pos : 0 < θ r := hθ_pos r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)
  have hθr_half : θ r < 1 / 2 := (hθ_lt r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)).trans (gamma_lt_half r)
  have hBk_large : ∀ k ∈ Finset.Icc 7 r, ∀ᶠ N : ℕ in atTop,
      lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ k) ∧ k ≤ Bk θ B N k := fun k hk => by
    have hθk : 0 < θ k := hθ_pos k hk
    have h1 := (isLittleO_log_rpow_atTop hθk).bound (show 0 < 1 / (B * (2 : ℝ) ^ (k + 1) + 1) by positivity)
    filter_upwards [hlog.eventually h1, hlog.eventually (eventually_ge_atTop (2 : ℝ))] with N hb hL2
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hll0 : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hll0, Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hb
    have hmul := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ B * (2 : ℝ) ^ (k + 1) + 1)
    rw [← mul_assoc, mul_one_div_cancel (by positivity : B * (2 : ℝ) ^ (k + 1) + 1 ≠ 0), one_mul] at hmul
    have h2k : (2 : ℝ) ^ k * lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ k) := by
      unfold lam0
      have h21 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ B) hll0]
    have hlam0_pos : 0 < lam0 B N := mul_pos (by linarith) (Real.log_pos (by linarith))
    have hlam_le : lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ k) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    refine ⟨hlam_le, ?_⟩
    unfold Bk; rw [ite_eq_left (Finset.mem_Icc.mp hk).1]
    apply Nat.le_floor
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), ← Real.log_pow, Real.log_le_log_iff (by positivity) (by positivity),
      le_div_iff₀ hlam0_pos]
    exact h2k
  have hBk_all : ∀ᶠ N : ℕ in atTop, ∀ k ∈ Finset.Icc 7 r,
      lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ k) ∧ k ≤ Bk θ B N k :=
    (Finset.eventually_all (Finset.Icc 7 r)).mpr hBk_large
  have haux : ∀ᶠ N : ℕ in atTop,
      100 ≤ N ∧ 3 ≤ Real.log (N : ℝ) ∧ 1 ≤ lam0 B N ∧
      Real.exp (2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) * (N : ℝ) ^ ((1 : ℝ) / 5) < (N : ℝ) ^ ((1 : ℝ) / 2) ∧
      Real.exp ((r : ℝ) * (Real.log (N : ℝ)) ^ (θ r)) ≤ (N : ℝ) ^ δd ∧
      (N : ℝ) ^ (2 * δd) < η * (N : ℝ) ^ ((1 : ℝ) / 2) ∧
      (N : ℝ) ^ (2 * δd) * (2 * ((N : ℝ) ^ ((1 : ℝ) / 2) + 2)) ≤ 3 * (N : ℝ) ∧
      (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ r / (Nat.factorial r : ℝ) ≤
        (2 * Real.log (Real.log (N : ℝ))) ^ r := by
    have hhalf : ∀ᶠ x : ℝ in atTop, 2 * x ^ ((1 : ℝ) / 2) < ((3 : ℝ) / 10) * x := by
      filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually (eventually_gt_atTop (20 / 3 : ℝ)),
        eventually_gt_atTop (0 : ℝ)] with x hx hx0
      have hsq : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := by rw [← Real.rpow_add hx0]; norm_num
      nlinarith [Real.rpow_pos_of_pos hx0 ((1 : ℝ) / 2)]
    have hrθ : ∀ᶠ x : ℝ in atTop, (r : ℝ) * x ^ (θ r) ≤ δd * x := by
      filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 - θ r by linarith)).eventually (eventually_ge_atTop ((r : ℝ) / δd)),
        eventually_gt_atTop (0 : ℝ)] with x hx hx0
      have hmul := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le (θ r))
      rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one] at hmul
      have h1 := mul_le_mul_of_nonneg_left hmul hδ0.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hδ0.ne'] at h1
    have hηN : ∀ᶠ x : ℝ in atTop, (1 / η) < x ^ ((1 : ℝ) / 2 - 2 * δd) :=
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 - 2 * δd by linarith)).eventually (eventually_gt_atTop (1 / η))
    have h3N : ∀ᶠ x : ℝ in atTop, (6 : ℝ) ≤ x ^ ((1 : ℝ) / 2 - 2 * δd) :=
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 - 2 * δd by linarith)).eventually (eventually_ge_atTop (6 : ℝ))
    have hll : ∀ᶠ x : ℝ in atTop, (|MM| + CM + 2) ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (|MM| + CM + 2))
    filter_upwards [eventually_ge_atTop (100 : ℕ), hlog.eventually (eventually_ge_atTop (3 : ℝ)),
      hlog.eventually hhalf, hlog.eventually hrθ,
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).eventually hηN,
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).eventually h3N,
      hlog.eventually hll] with N hN100 hL3 hh1 hh2 hh3 hh4 hll'
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast show 1 ≤ N by omega
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hlam1 : 1 ≤ lam0 B N := by
      unfold lam0
      have : (1 : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
        have h3e : Real.exp 1 ≤ Real.log (N : ℝ) := Real.exp_one_lt_three.le.trans hL3
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3e
      nlinarith
    have hexp_lt : Real.exp (2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) * (N : ℝ) ^ ((1 : ℝ) / 5) < (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : Real.exp (2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) < (N : ℝ) ^ ((3 : ℝ) / 10) := by
        rw [Real.rpow_def_of_pos hN0]; exact Real.exp_lt_exp.mpr (by linarith)
      have h2 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hN0 ((1 : ℝ) / 5))
      rwa [← Real.rpow_add hN0, show ((3 : ℝ) / 10) + (1 : ℝ) / 5 = (1 : ℝ) / 2 by norm_num] at h2
    have ha_le : Real.exp ((r : ℝ) * (Real.log (N : ℝ)) ^ (θ r)) ≤ (N : ℝ) ^ δd := by
      rw [Real.rpow_def_of_pos hN0]; exact Real.exp_le_exp.mpr (by linarith)
    have hη_lt : (N : ℝ) ^ (2 * δd) < η * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := mul_lt_mul_of_pos_right hh3 (Real.rpow_pos_of_pos hN0 (2 * δd))
      rw [← Real.rpow_add hN0, sub_add_cancel] at h1
      have h2 := mul_lt_mul_of_pos_left h1 hη
      rwa [← mul_assoc, mul_one_div_cancel hη.ne', one_mul] at h2
    have h3_le : (N : ℝ) ^ (2 * δd) * (2 * ((N : ℝ) ^ ((1 : ℝ) / 2) + 2)) ≤ 3 * (N : ℝ) := by
      have hsq2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
        have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast show 4 ≤ N by omega
        calc (2 : ℝ) = ((4 : ℝ) ^ ((1 : ℝ) / 2)) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) h4 (by norm_num)
      have h1 : (N : ℝ) ^ (2 * δd) * (6 * (N : ℝ) ^ ((1 : ℝ) / 2)) ≤ (N : ℝ) ^ (2 * δd) * ((N : ℝ) ^ ((1 : ℝ) / 2 - 2 * δd) * (N : ℝ) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh4 (Real.rpow_nonneg hN0.le _)) (Real.rpow_nonneg hN0.le _)
      have hpow : (N : ℝ) ^ (2 * δd) * ((N : ℝ) ^ ((1 : ℝ) / 2 - 2 * δd) * (N : ℝ) ^ ((1 : ℝ) / 2)) = (N : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add hN0, add_sub_cancel, ← Real.rpow_add hN0]; norm_num
      rw [hpow] at h1
      have h2 : 2 * ((N : ℝ) ^ ((1 : ℝ) / 2) + 2) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 2) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hN0.le (2 * δd))
      nlinarith [Real.rpow_nonneg hN0.le (2 * δd), Real.rpow_nonneg hN0.le ((1 : ℝ) / 2)]
    have hmert_r : (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ r / (Nat.factorial r : ℝ) ≤
        (2 * Real.log (Real.log (N : ℝ))) ^ r := by
      have hll0 : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg (by linarith)
      have h1 : Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2) ≤ 2 * Real.log (Real.log (N : ℝ)) := by linarith
      have h2 := pow_le_pow_left₀ (by linarith [abs_nonneg MM]) h1 r
      have hf1 : (1 : ℝ) ≤ (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
      exact (div_le_self (by positivity) hf1).trans h2
    exact ⟨hN100, hL3, hlam1, hexp_lt, ha_le, hη_lt, h3_le, hmert_r⟩
  exact eventually_atTop.mp (hBk_all.and haux)

/-- Master structural theorem for `Munion`: `MGood`, small-size bound `a' ≤ N^{2 δd}`,
    exact chain decomposition `FcM Munion = ∑_{k,J} FcJ`, uniqueness / `Ω(n) = r + 1` via
    `KcOmegaNestedWeightV2`, and full coverage of 3-separated / `omega ≤ 1` typical divisors. -/
theorem Munion_properties {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k) (hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k)
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    {B ζ δd η : ℝ} (hB : 12 ≤ B) (hζlo : (1 : ℝ) / 2 ≤ ζ) (hζ1 : ζ < 1)
    (hδ0 : 0 < δd) (hδhi : δd ≤ 1 / 200) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      MGood ζ B N r (Munion θ B ζ δd r N) ∧
      (∀ a' ∈ Munion θ B ζ δd r N, (a' : ℝ) ≤ (N : ℝ) ^ (2 * δd)) ∧
      (∀ k₁ ∈ Finset.Icc 7 r, ∀ J₁ ∈ chainsBlk θ B N k₁,
        ∀ k₂ ∈ Finset.Icc 7 r, ∀ J₂ ∈ chainsBlk θ B N k₂,
        ∀ a' : ℕ, a' ∈ Mset θ B ζ δd r N k₁ J₁ → a' ∈ Mset θ B ζ δd r N k₂ J₂ →
        k₁ = k₂ ∧ J₁ = J₂) ∧
      True ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N →
        let cnt := ((Munion θ B ζ δd r N).filter
          (fun a' => a' ∣ n ∧ (n / a').Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((n / a' : ℕ) : ℝ))).card
        cnt ≤ 1 ∧ (1 ≤ cnt → Squarefree n ∧ n.primeFactors.card = r + 1)) ∧
      (∀ d0 : ℕ, 1 ≤ d0 → (d0 : ℝ) ≤ (N : ℝ) ^ δd → Nat.Coprime d0 N → Squarefree d0 →
        d0.primeFactors.card = r →
        (∀ p ∈ d0.primeFactors, Real.exp (lam0 B N) < (p : ℝ) ∧ (p : ℝ) ≤ zz ζ N) →
        typfamBlk θ B r N (HnBlk θ B r N d0) →
        (∀ i ∈ Finset.Icc 1 (Bk θ B N r), omegaBlk B N i d0 ≤ 1) →
        d0 ∈ Munion θ B ζ δd r N) := by
  obtain ⟨CM, MM, hCM, hMert, N₀, hN₀⟩ := Munion_scales hr hθ_pos hθ_lt hB hδ0 hδhi hη hη4
  have hθr_half : θ r < 1 / 2 := (hθ_lt r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)).trans (gamma_lt_half r)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hBk_k, hN100, hL3, hlam1, hexp_lt, ha_le_exp, hη_lt, h3_le, hmert_r⟩ := hN₀ N hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast show 1 ≤ N by omega
  have hL1 : 1 < Real.log (N : ℝ) := by linarith
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hlam0_pos : 0 < lam0 B N := by linarith
  have hBk_mono : ∀ k ∈ Finset.Icc 7 (r - 1), Bk θ B N k ≤ Bk θ B N (k + 1) := fun k hk => by
    obtain ⟨hk7, hkr1⟩ := Finset.mem_Icc.mp hk
    unfold Bk; rw [ite_eq_left hk7, ite_eq_left (by omega : 7 ≤ k + 1)]
    apply Nat.floor_mono
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hlam0_pos.le)
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (hθ_mono k hk)
  have hBk_le_r : ∀ k ∈ Finset.Icc 7 r, Bk θ B N k ≤ Bk θ B N r := fun k hk => by
    obtain ⟨hk7, hkr⟩ := Finset.mem_Icc.mp hk
    have hstep : ∀ d : ℕ, k + d ≤ r → Bk θ B N k ≤ Bk θ B N (k + d) := by
      intro d; induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans (hBk_mono (k + d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    simpa [Nat.add_sub_of_le hkr] using hstep (r - k) (by omega)
  have h2Br : ((2 : ℕ) ^ (Bk θ B N r) : ℝ) * lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ r) :=
    two_pow_Bk_mul_lam0_le hr hL1 (by linarith) (hBk_k r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)).1
  have h2Br_half : Real.exp (((2 : ℕ) ^ (Bk θ B N r) : ℝ) * lam0 B N) ≤ Real.exp ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) :=
    Real.exp_le_exp.mpr (h2Br.trans (Real.rpow_le_rpow_of_exponent_le hL1.le hθr_half.le))
  have hNV := fun n hn1 hn3 =>
    W_nest_blk_spec hN0 (by omega) hlam1 hr (fun k hk => (hBk_k k hk).2) hBk_mono h2Br_half hexp_lt n hn1 hn3
  -- Size bound on every `a ∈ AJBlk B N J` (for `k ∈ Icc 7 r, J ∈ chainsBlk k`)
  have ha_le : ∀ k ∈ Finset.Icc 7 r, ∀ J ∈ chainsBlk θ B N k, ∀ a ∈ AJBlk B N J, (a : ℝ) ≤ (N : ℝ) ^ δd := by
    intro k hk J hJ a ha
    obtain ⟨hJsub, hJcard, _⟩ := chain_mem_info hJ
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    have hf' := Fintype.mem_piFinset.mp hf
    rw [Nat.cast_prod]
    calc ∏ i : J, (f i : ℝ) ≤ ∏ _i : J, Real.exp ((Real.log (N : ℝ)) ^ (θ r)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
          have hiB : (i : ℕ) ≤ Bk θ B N r := (Finset.mem_Icc.mp (hJsub i.2)).2.trans (hBk_le_r k hk)
          have hpow : ((2 : ℕ) ^ (i : ℕ) : ℝ) ≤ ((2 : ℕ) ^ (Bk θ B N r) : ℝ) := by
            rw [Nat.cast_ofNat]; exact pow_le_pow_right₀ (by norm_num) hiB
          exact (Finset.mem_filter.mp (hf' i)).2.2.2.1.trans
            (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hpow hlam0_pos.le).trans h2Br))
      _ = Real.exp ((k : ℝ) * (Real.log (N : ℝ)) ^ (θ r)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hJcard, ← Real.exp_nat_mul]
      _ ≤ Real.exp ((r : ℝ) * (Real.log (N : ℝ)) ^ (θ r)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp hk).2) (Real.rpow_nonneg hL0.le _))
      _ ≤ (N : ℝ) ^ δd := ha_le_exp
  -- Size & arithmetic properties of every `a' ∈ Mset k J`
  have had_le : ∀ k ∈ Finset.Icc 7 r, ∀ J ∈ chainsBlk θ B N k, ∀ a ∈ AJBlk B N J, ∀ d ∈ Dsmall θ B ζ δd r N k J,
      ((a * d : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 * δd) := fun k hk J hJ a ha d hd => by
    rw [Nat.cast_mul, show (2 * δd : ℝ) = δd + δd by ring, Real.rpow_add hN0]
    exact mul_le_mul (ha_le k hk J hJ a ha) (mem_Dsmall.mp hd).2.2.2.2.2.1 (Nat.cast_nonneg d) (Real.rpow_nonneg hN0.le _)
  -- Helper: element-level properties of `a' ∈ Mset k J`
  have hMset_elem : ∀ k ∈ Finset.Icc 7 r, ∀ J ∈ chainsBlk θ B N k, ∀ a' ∈ Mset θ B ζ δd r N k J,
      1 ≤ a' ∧ (a' : ℝ) ≤ (N : ℝ) ^ (2 * δd) ∧ Squarefree a' ∧ a'.primeFactors.card = r ∧
      Nat.Coprime a' N ∧
      (∀ p ∈ a'.primeFactors, (Real.log (N : ℝ)) ^ B < (p : ℝ) ∧ (p : ℝ) ≤ zz ζ N) := by
    intro k hk J hJ a' ha'
    obtain ⟨⟨a, d⟩, hpair, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨ha, hd⟩ := Finset.mem_product.mp hpair
    dsimp only at ha hd
    obtain ⟨_, hd_pos, hd_sqf, hd_card, hd_cop, _, hd_pf, hd_zero, _⟩ := mem_Dsmall.mp hd
    obtain ⟨hJsub, hJcard, _⟩ := chain_mem_info hJ
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    have hf' := Fintype.mem_piFinset.mp hf
    have hfinj : Function.Injective f := fun i₁ i₂ heq => by
      by_contra hne
      exact Finset.disjoint_left.mp (Pblk_disjoint hlam0_pos (fun h => hne (Subtype.ext h))) (hf' i₁) (heq ▸ hf' i₂)
    have hfprime : ∀ p ∈ Finset.univ.image f, p.Prime := fun p hp => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact (Finset.mem_filter.mp (hf' i)).2.1
    have hprodeq : ∏ i : J, f i = ∏ p ∈ Finset.univ.image f, p :=
      (Finset.prod_image (f := fun p : ℕ => p) (fun x _ y _ h => hfinj h)).symm
    have hapf : (∏ i : J, f i).primeFactors = Finset.univ.image f := by
      rw [hprodeq, Nat.primeFactors_prod hfprime]
    have hasqf : Squarefree (∏ i : J, f i) := by
      have ht := Nat.squarefree_prod_primeFactors (∏ i : J, f i)
      rwa [hapf, ← hprodeq] at ht
    have hacard : (∏ i : J, f i).primeFactors.card = k := by
      rw [hapf, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe, hJcard]
    have hapos : 1 ≤ ∏ i : J, f i :=
      Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (Finset.mem_filter.mp (hf' i)).2.1.ne_zero)
    have hacopN : Nat.Coprime (∏ i : J, f i) N := AJBlk_coprime ha
    have hacopd : Nat.Coprime (∏ i : J, f i) d := by
      refine Nat.coprime_fintype_prod_left_iff.mpr fun i => ?_
      have hpi := (Finset.mem_filter.mp (hf' i)).2.1
      refine hpi.coprime_iff_not_dvd.mpr fun hpd => ?_
      have h0 := hd_zero i.1 (Finset.mem_union_left _ i.2)
      have hmem := Finset.mem_filter.mp (hf' i)
      have hpos : 0 < omegaBlk B N i.1 d := Finset.card_pos.mpr ⟨f i, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hd_pos hpd)),
          hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2, hpd⟩⟩
      omega
    have hexp_lam : Real.exp (lam0 B N) = (Real.log (N : ℝ)) ^ B := by
      unfold lam0; rw [Real.rpow_def_of_pos hL0, mul_comm]
    refine ⟨Nat.mul_pos hapos hd_pos, had_le k hk J hJ _ ha d hd,
      (Nat.squarefree_mul hacopd).mpr ⟨hasqf, hd_sqf⟩, ?_, hacopN.mul_left hd_cop, ?_⟩
    · rw [hacopd.primeFactors_mul, Finset.card_union_of_disjoint hacopd.disjoint_primeFactors, hacard]; omega
    · intro p hp
      rw [hacopd.primeFactors_mul, Finset.mem_union] at hp
      rcases hp with hpa | hpd
      · rw [hapf] at hpa; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpa
        have hmem := Finset.mem_filter.mp (hf' i)
        have hi1 : 1 ≤ (i : ℕ) := (Finset.mem_Icc.mp (hJsub i.2)).1
        have hiB : (i : ℕ) ≤ Bk θ B N r := (Finset.mem_Icc.mp (hJsub i.2)).2.trans (hBk_le_r k hk)
        have hlo : (Real.log (N : ℝ)) ^ B < (f i : ℝ) := by
          rw [← hexp_lam]
          have h1 : (1 : ℝ) ≤ ((2 : ℕ) ^ ((i : ℕ) - 1) : ℝ) := by rw [Nat.cast_ofNat]; exact one_le_pow₀ (by norm_num)
          exact (Real.exp_le_exp.mpr (by nlinarith)).trans_lt hmem.2.2.1
        have hhi : (f i : ℝ) ≤ zz ζ N := by
          have hpow : ((2 : ℕ) ^ (i : ℕ) : ℝ) ≤ ((2 : ℕ) ^ (Bk θ B N r) : ℝ) := by
            rw [Nat.cast_ofNat]; exact pow_le_pow_right₀ (by norm_num) hiB
          calc (f i : ℝ) ≤ Real.exp (((2 : ℕ) ^ (i : ℕ) : ℝ) * lam0 B N) := hmem.2.2.2.1
            _ ≤ Real.exp (((2 : ℕ) ^ (Bk θ B N r) : ℝ) * lam0 B N) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow hlam0_pos.le)
            _ ≤ Real.exp ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) := h2Br_half
            _ ≤ zz ζ N := by
                unfold zz
                exact Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL1.le hζlo)
        exact ⟨hlo, hhi⟩
      · have hpf := hd_pf p hpd
        rw [hexp_lam] at hpf; exact hpf
  -- Compare `W_union n` against `W_nest_blk θ B r N n`
  let W_union : ℕ → ℝ := fun n =>
    ∑ k ∈ Finset.Icc 7 r, ∑ J ∈ chainsBlk θ B N k,
      ∑ a' ∈ (Mset θ B ζ δd r N k J).filter
        (fun a' => a' ∣ n ∧ (n / a').Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((n / a' : ℕ) : ℝ)), (1 : ℝ)
  have hW_le : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 3 * (N : ℝ) → W_union n ≤ W_nest_blk θ B r N n := by
    intro n hn1 _
    unfold W_union W_nest_blk
    refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun J hJ => ?_
    have hinj := mul_injOn_AJ_Dsmall (θ := θ) (B := B) (ζ := ζ) (δd := δd) (r := r) (N := N) (k := k) (J := J) hL1 (by linarith)
    have hrew_M : ∑ a' ∈ (Mset θ B ζ δd r N k J).filter
          (fun a' => a' ∣ n ∧ (n / a').Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((n / a' : ℕ) : ℝ)), (1 : ℝ) =
        ∑ a ∈ (AJBlk B N J).filter (fun a => a ∣ n), ∑ d ∈ Dsmall θ B ζ δd r N k J,
          if d ∣ n / a ∧ (n / a / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((n / a / d : ℕ) : ℝ) then (1 : ℝ) else 0 := by
      rw [Finset.sum_filter, Finset.sum_filter]
      unfold Mset; rw [Finset.sum_image hinj, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∣ n
      · rw [ite_eq_left ha]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hiff : a * d ∣ n ↔ d ∣ n / a := by
          constructor
          · rintro ⟨q, hq⟩
            by_cases ha0 : a = 0
            · subst ha0; simp at hq; omega
            · exact ⟨q, by rw [hq, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha0)]⟩
          · rintro ⟨q, hq⟩
            exact ⟨q, by rw [mul_assoc, ← hq, Nat.mul_div_cancel' ha]⟩
        by_cases had : a * d ∣ n
        · have hdd := hiff.mp had
          rw [← Nat.div_div_eq_div_mul]
          by_cases hq : (n / a / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((n / a / d : ℕ) : ℝ)
          · rw [ite_eq_left ⟨had, hq.1, hq.2⟩, ite_eq_left ⟨hdd, hq.1, hq.2⟩]
          · rw [ite_eq_right (fun h => hq ⟨h.2.1, h.2.2⟩), ite_eq_right (fun h => hq ⟨h.2.1, h.2.2⟩)]
        · rw [ite_eq_right (fun h => had h.1), ite_eq_right (fun h => had (hiff.mpr h.1))]
      · rw [ite_eq_right ha]
        exact Finset.sum_eq_zero fun d _ => ite_eq_right (fun h => ha ((dvd_mul_right a d).trans h.1))
    rw [hrew_M]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha_dvd : a ∣ n := (Finset.mem_filter.mp ha).2
    have hna_pos : 0 < n / a := by
      by_cases ha0 : a = 0
      · subst ha0; simp at ha_dvd; omega
      · exact Nat.div_pos (Nat.le_of_dvd hn1 ha_dvd) (Nat.pos_of_ne_zero ha0)
    rw [← Finset.sum_filter]
    have hsub : (Dsmall θ B ζ δd r N k J).filter
        (fun d => d ∣ n / a ∧ (n / a / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((n / a / d : ℕ) : ℝ)) ⊆
        Finset.range (n / a + 1) := fun d hd => by
      have hdd := (Finset.mem_filter.mp hd).2.1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hna_pos hdd))
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by split_ifs <;> norm_num).trans' ?_
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨hdD, hdd, hqp, hqgt⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hd_pos, hd_sqf, hd_card, hd_cop, hd_leδ, _, hd_zero, hd_ntyp⟩ := mem_Dsmall.mp hdD
    have hd15 : (d : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) :=
      hd_leδ.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have hc1 : 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) ∧ d ∣ n / a ∧ Nat.Prime (n / a / d) ∧
        (N : ℝ) ^ ((1 : ℝ) / 2) < ((n / a / d : ℕ) : ℝ) := ⟨hd_pos, hd15, hdd, hqp, hqgt⟩
    have hc2 : Squarefree d ∧ d.primeFactors.card + k = r ∧ Nat.Coprime d N ∧
        (d : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) ∧ (∀ i ∈ J ∪ ZJBlk θ B N k J, omegaBlk B N i d = 0) ∧
        (∀ k' ∈ Finset.Icc 7 (k - 1), ¬ typBlk θ B N (J ∪ HnBlk θ B r N d) k') :=
      ⟨hd_sqf, hd_card, hd_cop, hd15, hd_zero, hd_ntyp⟩
    rw [ite_eq_left hc1, ite_eq_left hc2]
  -- Bertrand prime `q` with `N^(1/2) < q ≤ 2 * (⌊N^(1/2)⌋ + 1)`
  have hBertrand : ∃ q : ℕ, q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < (q : ℝ) ∧
      (q : ℝ) ≤ 2 * ((N : ℝ) ^ ((1 : ℝ) / 2) + 2) := by
    let m := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 2)) + 1
    obtain ⟨q, hqp, hmq, hq2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    refine ⟨q, hqp, (Nat.lt_floor_add_one _).trans (by exact_mod_cast hmq), ?_⟩
    have hmle : (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) + 1 := by
      dsimp only [m]; push_cast; linarith [Nat.floor_le (Real.rpow_nonneg hN0.le ((1 : ℝ) / 2))]
    have hqle : (q : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hq2m
    linarith
  obtain ⟨qB, hqB_pr, hqB_gt, hqB_le⟩ := hBertrand
  -- Pairwise disjointness of `Mset k J` across `(k, J) ∈ (Icc 7 r).sigma (chainsBlk θ B N)`
  have hdisj : ∀ k₁ ∈ Finset.Icc 7 r, ∀ J₁ ∈ chainsBlk θ B N k₁,
      ∀ k₂ ∈ Finset.Icc 7 r, ∀ J₂ ∈ chainsBlk θ B N k₂,
      ∀ a' : ℕ, a' ∈ Mset θ B ζ δd r N k₁ J₁ → a' ∈ Mset θ B ζ δd r N k₂ J₂ →
      k₁ = k₂ ∧ J₁ = J₂ := by
    intro k₁ hk₁ J₁ hJ₁ k₂ hk₂ J₂ hJ₂ a' ha'₁ ha'₂
    by_contra hne
    have ha'_info := hMset_elem k₁ hk₁ J₁ hJ₁ a' ha'₁
    let n := a' * qB
    have hn1 : 1 ≤ n := Nat.mul_pos ha'_info.1 hqB_pr.pos
    have hn3 : (n : ℝ) ≤ 3 * (N : ℝ) := by
      dsimp only [n]; rw [Nat.cast_mul]
      exact (mul_le_mul ha'_info.2.1 hqB_le (Nat.cast_nonneg qB) (Real.rpow_nonneg hN0.le _)).trans h3_le
    have hW1 : W_union n ≤ 1 := by
      have h1 := hW_le n hn1 hn3
      rcases (hNV n hn1 hn3).1.1 with h0 | h01 <;> linarith
    have ha'_mem : ∀ k J, a' ∈ Mset θ B ζ δd r N k J →
        (1 : ℝ) ≤ ∑ x ∈ (Mset θ B ζ δd r N k J).filter
          (fun x => x ∣ n ∧ (n / x).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((n / x : ℕ) : ℝ)), (1 : ℝ) := by
      intro k J hmem
      have ha'in : a' ∈ (Mset θ B ζ δd r N k J).filter
          (fun x => x ∣ n ∧ (n / x).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((n / x : ℕ) : ℝ)) := by
        refine Finset.mem_filter.mpr ⟨hmem, dvd_mul_right a' qB, ?_, ?_⟩
        · simpa [n, Nat.mul_div_cancel_left qB ha'_info.1] using hqB_pr
        · simpa [n, Nat.mul_div_cancel_left qB ha'_info.1] using hqB_gt
      exact Finset.single_le_sum (fun _ _ => zero_le_one) ha'in
    have hW2 : (2 : ℝ) ≤ W_union n := by
      unfold W_union
      let g : ℕ → Finset ℕ → ℝ := fun k J =>
        ∑ x ∈ (Mset θ B ζ δd r N k J).filter
          (fun x => x ∣ n ∧ (n / x).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((n / x : ℕ) : ℝ)), (1 : ℝ)
      have hg_nn : ∀ k J, 0 ≤ g k J := fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one
      change (2 : ℝ) ≤ ∑ k ∈ Finset.Icc 7 r, ∑ J ∈ chainsBlk θ B N k, g k J
      by_cases hkeq : k₁ = k₂
      · subst hkeq
        have hJne : J₁ ≠ J₂ := fun h => hne ⟨rfl, h⟩
        have hsub : ({J₁, J₂} : Finset (Finset ℕ)) ⊆ chainsBlk θ B N k₁ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hinner : (2 : ℝ) ≤ ∑ J ∈ chainsBlk θ B N k₁, g k₁ J := by
          calc (2 : ℝ) = 1 + 1 := by norm_num
            _ ≤ g k₁ J₁ + g k₁ J₂ := add_le_add (ha'_mem k₁ J₁ ha'₁) (ha'_mem k₁ J₂ ha'₂)
            _ = ∑ J ∈ ({J₁, J₂} : Finset (Finset ℕ)), g k₁ J := (Finset.sum_pair hJne).symm
            _ ≤ ∑ J ∈ chainsBlk θ B N k₁, g k₁ J :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _ _
        exact hinner.trans (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun J _ => hg_nn k J) hk₁)
      · have hsub : ({k₁, k₂} : Finset ℕ) ⊆ Finset.Icc 7 r := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        calc (2 : ℝ) = 1 + 1 := by norm_num
          _ ≤ g k₁ J₁ + g k₂ J₂ := add_le_add (ha'_mem k₁ J₁ ha'₁) (ha'_mem k₂ J₂ ha'₂)
          _ ≤ (∑ J ∈ chainsBlk θ B N k₁, g k₁ J) + (∑ J ∈ chainsBlk θ B N k₂, g k₂ J) := add_le_add
              (Finset.single_le_sum (fun J _ => hg_nn k₁ J) hJ₁)
              (Finset.single_le_sum (fun J _ => hg_nn k₂ J) hJ₂)
          _ = ∑ k ∈ ({k₁, k₂} : Finset ℕ), ∑ J ∈ chainsBlk θ B N k, g k J :=
              (Finset.sum_pair (f := fun k => ∑ J ∈ chainsBlk θ B N k, g k J) hkeq).symm
          _ ≤ ∑ k ∈ Finset.Icc 7 r, ∑ J ∈ chainsBlk θ B N k, g k J :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => Finset.sum_nonneg fun J _ => hg_nn k J
    linarith
  -- Helper: sum over `Munion` = double sum over `k, J` of sum over `Mset k J`
  have hdisj_k : ∀ k₁ ∈ Finset.Icc 7 r, ∀ k₂ ∈ Finset.Icc 7 r, k₁ ≠ k₂ →
      Disjoint ((chainsBlk θ B N k₁).biUnion (Mset θ B ζ δd r N k₁))
        ((chainsBlk θ B N k₂).biUnion (Mset θ B ζ δd r N k₂)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    refine Finset.disjoint_left.mpr fun a' h₁ h₂ => ?_
    obtain ⟨J₁, hJ₁, ha₁⟩ := Finset.mem_biUnion.mp h₁
    obtain ⟨J₂, hJ₂, ha₂⟩ := Finset.mem_biUnion.mp h₂
    exact hne (hdisj k₁ hk₁ J₁ hJ₁ k₂ hk₂ J₂ hJ₂ a' ha₁ ha₂).1
  have hdisj_J : ∀ k ∈ Finset.Icc 7 r, ∀ J₁ ∈ chainsBlk θ B N k, ∀ J₂ ∈ chainsBlk θ B N k, J₁ ≠ J₂ →
      Disjoint (Mset θ B ζ δd r N k J₁) (Mset θ B ζ δd r N k J₂) := fun k hk J₁ hJ₁ J₂ hJ₂ hne =>
    Finset.disjoint_left.mpr fun a' h₁ h₂ => hne (hdisj k hk J₁ hJ₁ k hk J₂ hJ₂ a' h₁ h₂).2

  have hsum_Munion_R : ∀ f : ℕ → ℝ,
      ∑ a' ∈ Munion θ B ζ δd r N, f a' =
      ∑ k ∈ Finset.Icc 7 r, ∑ J ∈ chainsBlk θ B N k, ∑ a' ∈ Mset θ B ζ δd r N k J, f a' := fun f => by
    unfold Munion
    rw [Finset.sum_biUnion hdisj_k]
    exact Finset.sum_congr rfl fun k hk => Finset.sum_biUnion (hdisj_J k hk)
  -- Assemble all 6 conclusions!
  have hMunion_elem : ∀ a' ∈ Munion θ B ζ δd r N,
      1 ≤ a' ∧ (a' : ℝ) ≤ (N : ℝ) ^ (2 * δd) ∧ Squarefree a' ∧ a'.primeFactors.card = r ∧
      Nat.Coprime a' N ∧
      (∀ p ∈ a'.primeFactors, (Real.log (N : ℝ)) ^ B < (p : ℝ) ∧ (p : ℝ) ≤ zz ζ N) := by
    intro a' ha'
    obtain ⟨k, hk, h1⟩ := Finset.mem_biUnion.mp ha'
    obtain ⟨J, hJ, h2⟩ := Finset.mem_biUnion.mp h1
    exact hMset_elem k hk J hJ a' h2
  have hMunion_leN : ∀ a' ∈ Munion θ B ζ δd r N, a' ≤ N := fun a' ha' => by
    have h1 : (a' : ℝ) ≤ (N : ℝ) ^ (2 * δd) := (hMunion_elem a' ha').2.1
    have h2 : (N : ℝ) ^ (2 * δd) ≤ (N : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (show 2 * δd ≤ 1 by linarith)
    exact_mod_cast h1.trans h2
  have hMGood : MGood ζ B N r (Munion θ B ζ δd r N) := {
    pos := fun a' ha' => (hMunion_elem a' ha').1
    le_N := hMunion_leN
    sqf := fun a' ha' => (hMunion_elem a' ha').2.2.1
    card_pf := fun a' ha' => (hMunion_elem a' ha').2.2.2.1
    cop := fun a' ha' => (hMunion_elem a' ha').2.2.2.2.1
    pf_lo := fun a' ha' p hp => ((hMunion_elem a' ha').2.2.2.2.2 p hp).1
    pf_hi := fun a' ha' p hp => ((hMunion_elem a' ha').2.2.2.2.2 p hp).2
    card_le := by
      have hsub : Munion θ B ζ δd r N ⊆ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 100))) := fun a' ha' => by
        refine Finset.mem_Icc.mpr ⟨(hMunion_elem a' ha').1, Nat.le_floor ?_⟩
        exact (hMunion_elem a' ha').2.1.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
      have h1 : (Munion θ B ζ δd r N).card ≤ Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 100)) := by
        simpa [Nat.card_Icc] using Finset.card_le_card hsub
      exact (by exact_mod_cast h1 : ((Munion θ B ζ δd r N).card : ℝ) ≤ _).trans
        (Nat.floor_le (Real.rpow_nonneg hN0.le _))
    sum_inv_le := by
      have hinv := sum_inv_sqf_card_le N r (Munion θ B ζ δd r N)
        (fun a' ha' => ⟨hMunion_leN a' ha', (hMunion_elem a' ha').2.2.1, (hMunion_elem a' ha').2.2.2.1⟩)
      have hMsum : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
          Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2) := by
        have h1 := (abs_le.mp (hMert (N : ℝ) (by exact_mod_cast show 2 ≤ N by omega))).2
        rw [Nat.floor_natCast] at h1
        have hCM1 : CM / Real.log (N : ℝ) ≤ CM := (div_le_iff₀ hL0).mpr (by nlinarith)
        linarith [le_abs_self MM]
      calc ∑ a' ∈ Munion θ B ζ δd r N, (1 : ℝ) / (a' : ℝ)
          ≤ (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ r / (Nat.factorial r : ℝ) := hinv
        _ ≤ (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ r / (Nat.factorial r : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMsum r) (by positivity)
        _ ≤ (2 * Real.log (Real.log (N : ℝ))) ^ r := hmert_r
  }
  refine ⟨hMGood, fun a' ha' => (hMunion_elem a' ha').2.1, hdisj, trivial, ?_, ?_⟩
  · intro n hn1 hnN
    have hn3 : (n : ℝ) ≤ 3 * (N : ℝ) := by linarith [show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hnN]
    have hcnt_eq : (((Munion θ B ζ δd r N).filter
        (fun a' => a' ∣ n ∧ (n / a').Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((n / a' : ℕ) : ℝ))).card : ℝ) = W_union n := by
      have h1 : (((Munion θ B ζ δd r N).filter
          (fun a' => a' ∣ n ∧ (n / a').Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((n / a' : ℕ) : ℝ))).card : ℝ) =
          ∑ a' ∈ Munion θ B ζ δd r N,
            if a' ∣ n ∧ (n / a').Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((n / a' : ℕ) : ℝ) then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1, hsum_Munion_R]
      unfold W_union
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun J _ => (Finset.sum_filter _ _).symm
    have hWn := hNV n hn1 hn3
    have hWle := hW_le n hn1 hn3
    constructor
    · have hreal : (((Munion θ B ζ δd r N).filter
          (fun a' => a' ∣ n ∧ (n / a').Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((n / a' : ℕ) : ℝ))).card : ℝ) ≤ 1 := by
        rw [hcnt_eq]
        rcases hWn.1.1 with h0 | h01 <;> linarith
      exact_mod_cast hreal
    · intro hge1
      have hpos : (0 : ℝ) < W_union n := by
        rw [← hcnt_eq]; exact_mod_cast hge1
      exact hWn.1.2 (by linarith)
  · intro d0 hd0_pos hd0_le hd0_cop hd0_sqf hd0_card hd0_pf hd0_typ hd0_om
    let n := d0 * qB
    have hn1 : 1 ≤ n := Nat.mul_pos hd0_pos hqB_pr.pos
    have hn3 : (n : ℝ) ≤ 3 * (N : ℝ) := by
      dsimp only [n]; rw [Nat.cast_mul]
      have hd2 : (d0 : ℝ) ≤ (N : ℝ) ^ (2 * δd) :=
        hd0_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
      exact (mul_le_mul hd2 hqB_le (Nat.cast_nonneg qB) (Real.rpow_nonneg hN0.le _)).trans h3_le
    have hd0_15 : (d0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) :=
      hd0_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have hW1 : W_nest_blk θ B r N n = 1 :=
      (hNV n hn1 hn3).2 d0 qB rfl hqB_pr hqB_gt hd0_15 hd0_cop hd0_sqf hd0_card hd0_typ hd0_om
    have hne0 : W_nest_blk θ B r N n ≠ 0 := by rw [hW1]; norm_num
    unfold W_nest_blk at hne0
    obtain ⟨k, hk, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    obtain ⟨J, hJ, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
    obtain ⟨a, ha_f, hne3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
    obtain ⟨d, _, hne4⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne3
    obtain ⟨haAJ, ha_dvd⟩ := Finset.mem_filter.mp ha_f
    have hc1 : 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) ∧ d ∣ n / a ∧ Nat.Prime (n / a / d) ∧
        (N : ℝ) ^ ((1 : ℝ) / 2) < ((n / a / d : ℕ) : ℝ) := by
      by_contra h; exact hne4 (ite_eq_right h)
    rw [ite_eq_left hc1] at hne4
    have hc2 : Squarefree d ∧ d.primeFactors.card + k = r ∧ Nat.Coprime d N ∧
        (d : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) ∧ (∀ i ∈ J ∪ ZJBlk θ B N k J, omegaBlk B N i d = 0) ∧
        (∀ k' ∈ Finset.Icc 7 (k - 1), ¬ typBlk θ B N (J ∪ HnBlk θ B r N d) k') := by
      by_contra h; exact hne4 (ite_eq_right h)
    -- Show `a * d = d0`
    let q' := n / a / d
    have hmul : (a * d) * q' = d0 * qB := by
      dsimp only [q', n]
      rw [mul_assoc, Nat.mul_div_cancel' hc1.2.2.1, Nat.mul_div_cancel' ha_dvd]
    have hq'_dvd : q' ∣ d0 * qB := ⟨a * d, by rw [← hmul, mul_comm]⟩
    have hq'_ndvd_d0 : ¬ q' ∣ d0 := fun hdiv => by
      have hle : (q' : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast Nat.le_of_dvd hd0_pos hdiv
      have hd_lt : (d0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) :=
        hd0_15.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast show 1 < N by omega) (by norm_num))
      linarith [hc1.2.2.2.2]
    have hq'_eq : q' = qB :=
      (Nat.prime_dvd_prime_iff_eq hc1.2.2.2.1 hqB_pr).mp ((hc1.2.2.2.1.dvd_mul.mp hq'_dvd).resolve_left hq'_ndvd_d0)
    have had_eq : a * d = d0 := by
      rw [hq'_eq] at hmul; exact Nat.eq_of_mul_eq_mul_right hqB_pr.pos hmul
    have hd_dvd_d0 : d ∣ d0 := ⟨a, by rw [mul_comm, had_eq]⟩
    have hd_le_d0 : d ≤ d0 := Nat.le_of_dvd hd0_pos hd_dvd_d0
    have hd_leN : d ≤ N := by
      have : (d0 : ℝ) ≤ (N : ℝ) := hd0_15.trans (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 5 ≤ 1))
      exact hd_le_d0.trans (by exact_mod_cast this)
    have hdD : d ∈ Dsmall θ B ζ δd r N k J := mem_Dsmall.mpr
      ⟨hd_leN, hc1.1, hc2.1, hc2.2.1, hc2.2.2.1,
       (by exact_mod_cast hd_le_d0 : (d : ℝ) ≤ (d0 : ℝ)).trans hd0_le,
       fun p hp => hd0_pf p (Nat.mem_primeFactors.mpr
         ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hd_dvd_d0, by omega⟩),
       hc2.2.2.2.2.1, hc2.2.2.2.2.2⟩
    refine Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_biUnion.mpr ⟨J, hJ, Finset.mem_image.mpr ⟨(a, d), ?_, had_eq⟩⟩⟩
    exact Finset.mem_product.mpr ⟨haAJ, hdD⟩


end

end KcOmegaShiftEven
