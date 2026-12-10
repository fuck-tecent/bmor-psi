import Mathlib
import Conjectures.Goldbach.KcOmegaTargetBetahat.WindowEta

namespace KcOmegaBH

open Complex Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

/-! ### 4. Nested-weight definitions matching `KcOmegaNestedWeightV2` and uniform `T3` chain sums -/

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
    (∀ p ∈ d.primeFactors, Real.exp (lam0 B N) < (p : ℝ) ∧ (p : ℝ) ≤ KcSieveInterior.zz ζ N) ∧
    (∀ i ∈ J ∪ ZJBlk θ B N k J, omegaBlk B N i d = 0) ∧
    (∀ k' ∈ Finset.Icc 7 (k - 1), ¬ typBlk θ B N (J ∪ HnBlk θ B r N d) k'))

theorem mem_Dsmall {θ : ℕ → ℝ} {B ζ δd : ℝ} {r N k : ℕ} {J : Finset ℕ} {d : ℕ} :
    d ∈ Dsmall θ B ζ δd r N k J ↔
      d ≤ N ∧ 1 ≤ d ∧ Squarefree d ∧ d.primeFactors.card + k = r ∧ Nat.Coprime d N ∧
      (d : ℝ) ≤ (N : ℝ) ^ δd ∧
      (∀ p ∈ d.primeFactors, Real.exp (lam0 B N) < (p : ℝ) ∧ (p : ℝ) ≤ KcSieveInterior.zz ζ N) ∧
      (∀ i ∈ J ∪ ZJBlk θ B N k J, omegaBlk B N i d = 0) ∧
      (∀ k' ∈ Finset.Icc 7 (k - 1), ¬ typBlk θ B N (J ∪ HnBlk θ B r N d) k') := by
  classical
  simp only [Dsmall, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

def cJ1 (θ : ℕ → ℝ) (B ζ δd : ℝ) (r N k : ℕ) (J : Finset ℕ) (m : ℕ) : ℂ :=
  if m ≤ N then
    ∑ d ∈ Dsmall θ B ζ δd r N k J,
      if d ∣ m ∧ (m / d).Prime ∧ ¬ (m / d ∣ N) ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((m / d : ℕ) : ℝ) ∧ m / d ≤ N then
        ((Real.log ((m / d : ℕ) : ℝ) / Real.log (N : ℝ) : ℝ) : ℂ)
      else 0
  else 0

def cJ2 (θ : ℕ → ℝ) (B ζ δd : ℝ) (r N k : ℕ) (J : Finset ℕ) (m : ℕ) : ℂ :=
  if m ≤ N then
    ∑ d ∈ Dsmall θ B ζ δd r N k J,
      if d ∣ m then KcSieveInterior.c2 N (m / d) else 0
  else 0

def FcJ (B η : ℝ) (N : ℕ) (J : Finset ℕ) (c : ℕ → ℂ) (v : ℕ) : ℂ :=
  if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N then
    ∑ a ∈ (AJBlk B N J).filter (fun a => a ∣ N - v), c ((N - v) / a)
  else 0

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

theorem markSet_lamOfChain_eq_Pblk {θ : ℕ → ℝ} {B : ℝ} {N k : ℕ} (_hk : 7 ≤ k)
    (hL1 : 1 < Real.log (N : ℝ)) (hB : 0 < B)
    (hcap : Real.exp (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N) ≤ (N : ℝ))
    {J : Finset ℕ} (hJ : J ∈ chainsBlk θ B N k) (m : Fin k) :
    let hcard := (chain_mem_info hJ).2.1
    KcThm26.markSet N k (lamOfChain B N k J hcard) m = Pblk B N (J.orderEmbOfFin hcard m) := by
  intro hcard
  have hsub := (chain_mem_info hJ).1
  set idx := J.orderEmbOfFin hcard m
  have hidx_mem : idx ∈ Finset.Icc 1 (Bk θ B N k) := hsub (Finset.orderEmbOfFin_mem J hcard m)
  obtain ⟨hidx1, hidxB⟩ := Finset.mem_Icc.mp hidx_mem
  have hlam0 : 0 < lam0 B N := mul_pos hB (Real.log_pos hL1)
  have hlam_eq : lamOfChain B N k J hcard ((m : ℕ) + 1) = ((2 : ℕ) ^ (idx - 1) : ℝ) * lam0 B N := by
    unfold lamOfChain
    rw [dite_eq_left (show 1 ≤ (m : ℕ) + 1 ∧ (m : ℕ) + 1 ≤ k by omega)]
    simp only [Nat.add_sub_cancel, Fin.eta, Nat.cast_ofNat]
    rfl
  have h2pow_lam : 2 * (((2 : ℕ) ^ (idx - 1) : ℝ) * lam0 B N) = ((2 : ℕ) ^ idx : ℝ) * lam0 B N := by
    have hpow : (2 : ℝ) * ((2 : ℕ) ^ (idx - 1) : ℝ) = ((2 : ℕ) ^ idx : ℝ) := by
      rw [Nat.cast_ofNat, ← pow_succ', Nat.sub_add_cancel hidx1]
    calc 2 * (((2 : ℕ) ^ (idx - 1) : ℝ) * lam0 B N)
        = (2 * ((2 : ℕ) ^ (idx - 1) : ℝ)) * lam0 B N := by ring
      _ = ((2 : ℕ) ^ idx : ℝ) * lam0 B N := by rw [hpow]
  have hexp_le_N : Real.exp (((2 : ℕ) ^ idx : ℝ) * lam0 B N) ≤ (N : ℝ) := by
    have hpow : ((2 : ℕ) ^ idx : ℝ) ≤ ((2 : ℕ) ^ (Bk θ B N k) : ℝ) := by
      rw [Nat.cast_ofNat]; exact pow_le_pow_right₀ (by norm_num) hidxB
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow hlam0.le)).trans hcap
  ext p
  simp only [KcThm26.markSet, Pblk, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, hlam_eq, h2pow_lam]
  have hdvd_iff : (¬ p ∣ N) ↔ (¬ ((p : ℤ) ∣ (N : ℤ))) := by exact_mod_cast Iff.rfl
  rw [hdvd_iff]
  constructor
  · rintro ⟨_, hp, hnd, hlo, hhi⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor hhi), hp, hlo, hhi, hnd⟩
  · rintro ⟨_, hp, hlo, hhi, hnd⟩
    have hpN : p ≤ N := by exact_mod_cast hhi.trans hexp_le_N
    exact ⟨⟨hp.one_le, hpN⟩, hp, hnd, hlo, hhi⟩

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

theorem inA_lamOfChain_iff_AJBlk {θ : ℕ → ℝ} {B : ℝ} {N k : ℕ} (hk : 7 ≤ k)
    (hL1 : 1 < Real.log (N : ℝ)) (hB : 0 < B)
    (hcap : (Real.exp (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N)) ^ k ≤ (N : ℝ))
    {J : Finset ℕ} (hJ : J ∈ chainsBlk θ B N k) (a : ℕ) :
    let hcard := (chain_mem_info hJ).2.1
    (a ∈ Finset.Icc 1 N ∧ KcThm26.InA N k (lamOfChain B N k J hcard) a) ↔ a ∈ AJBlk B N J := by
  intro hcard
  have hlam0 : 0 < lam0 B N := mul_pos hB (Real.log_pos hL1)
  have hcap1 : Real.exp (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N) ≤ (N : ℝ) := by
    have hge1 : 1 ≤ Real.exp (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N) :=
      Real.one_le_exp (by positivity)
    exact (le_self_pow₀ hge1 (by omega : k ≠ 0)).trans hcap
  have hmark : ∀ m : Fin k, KcThm26.markSet N k (lamOfChain B N k J hcard) m = Pblk B N (J.orderEmbOfFin hcard m) :=
    fun m => markSet_lamOfChain_eq_Pblk hk hL1 hB hcap1 hJ m
  have hsub := (chain_mem_info hJ).1
  set e := J.orderEmbOfFin hcard
  constructor
  · rintro ⟨_, hsq, hpfcard, hone⟩
    have hex : ∀ m : Fin k, ∃ p, a.primeFactors.filter (· ∈ Pblk B N (e m)) = {p} := fun m => by
      rw [← hmark m]; exact Finset.card_eq_one.mp (hone m)
    choose g hg using hex
    have hg_mem : ∀ m : Fin k, g m ∈ a.primeFactors ∧ g m ∈ Pblk B N (e m) := fun m => by
      have h1 : g m ∈ a.primeFactors.filter (· ∈ Pblk B N (e m)) := by rw [hg m]; simp
      exact Finset.mem_filter.mp h1
    have hginj : Function.Injective g := fun m₁ m₂ heq => by
      by_contra hne
      have hdis := Pblk_disjoint hlam0 (e.injective.ne hne)
      exact Finset.disjoint_left.mp hdis (hg_mem m₁).2 (heq ▸ (hg_mem m₂).2)
    have hpf_eq : Finset.univ.image g = a.primeFactors := by
      refine Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_
      · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hp; exact (hg_mem m).1
      · rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin, hpfcard]
    have ha_eq : ∏ m : Fin k, g m = a := by
      rw [← Finset.prod_image (f := fun p : ℕ => p) (fun x _ y _ h => hginj h), hpf_eq,
        Nat.prod_primeFactors_of_squarefree hsq]
    let eJ : Fin k ≃ J := Equiv.ofBijective (fun m => ⟨e m, Finset.orderEmbOfFin_mem J hcard m⟩)
      ⟨fun m₁ m₂ h => e.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
        have hx' : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨m, rfl⟩ := hx'; exact ⟨m, rfl⟩⟩
    refine Finset.mem_image.mpr ⟨fun i : J => g (eJ.symm i), Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
    · have h1 := (hg_mem (eJ.symm i)).2
      have h2 : e (eJ.symm i) = (i : ℕ) := congrArg Subtype.val (eJ.apply_symm_apply i)
      rwa [h2] at h1
    · rw [← ha_eq]; exact Equiv.prod_comp eJ.symm g
  · intro ha
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    have hf' := Fintype.mem_piFinset.mp hf
    have hfinj : Function.Injective f := fun i₁ i₂ heq => by
      by_contra hne
      have hval : (i₁ : ℕ) ≠ (i₂ : ℕ) := fun h => hne (Subtype.ext h)
      exact Finset.disjoint_left.mp (Pblk_disjoint hlam0 hval) (hf' i₁) (heq ▸ hf' i₂)
    have hfprime : ∀ p ∈ Finset.univ.image f, p.Prime := fun p hp => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact (Finset.mem_filter.mp (hf' i)).2.1
    have hprodeq : ∏ i : J, f i = ∏ p ∈ Finset.univ.image f, p :=
      (Finset.prod_image (f := fun p : ℕ => p) (fun x _ y _ h => hfinj h)).symm
    have hpf : (∏ i : J, f i).primeFactors = Finset.univ.image f := by
      rw [hprodeq, Nat.primeFactors_prod hfprime]
    have hsq : Squarefree (∏ i : J, f i) := by
      have ht := Nat.squarefree_prod_primeFactors (∏ i : J, f i)
      rwa [hpf, ← hprodeq] at ht
    have hpos : 1 ≤ ∏ i : J, f i :=
      Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (Finset.mem_filter.mp (hf' i)).2.1.ne_zero)
    have hleN : ∏ i : J, f i ≤ N := by
      have hreal : ((∏ i : J, f i : ℕ) : ℝ) ≤ (N : ℝ) := by
        rw [Nat.cast_prod]
        calc ∏ i : J, (f i : ℝ) ≤ ∏ _i : J, Real.exp (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N) := by
              refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
              have hiB : (i : ℕ) ≤ Bk θ B N k := (Finset.mem_Icc.mp (hsub i.2)).2
              have hpow : ((2 : ℕ) ^ (i : ℕ) : ℝ) ≤ ((2 : ℕ) ^ (Bk θ B N k) : ℝ) := by
                rw [Nat.cast_ofNat]; exact pow_le_pow_right₀ (by norm_num) hiB
              exact (Finset.mem_filter.mp (hf' i)).2.2.2.1.trans
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow hlam0.le))
          _ = (Real.exp (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N)) ^ k := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcard]
          _ ≤ (N : ℝ) := hcap
      exact_mod_cast hreal
    refine ⟨Finset.mem_Icc.mpr ⟨hpos, hleN⟩, hsq, ?_, fun m => ?_⟩
    · rw [hpf, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe, hcard]
    · rw [hmark m, hpf]
      have hfilt : (Finset.univ.image f).filter (· ∈ Pblk B N (e m)) = {f ⟨e m, Finset.orderEmbOfFin_mem J hcard m⟩} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨i, rfl⟩, hp⟩
          have hieq : (i : ℕ) = e m := by
            by_contra hne
            exact Finset.disjoint_left.mp (Pblk_disjoint hlam0 hne) (hf' i) hp
          congr 1; exact Subtype.ext hieq
        · rintro rfl; exact ⟨⟨⟨e m, Finset.orderEmbOfFin_mem J hcard m⟩, rfl⟩, hf' _⟩
      rw [hfilt, Finset.card_singleton]

theorem AJBlk_coprime {B : ℝ} {N : ℕ} {J : Finset ℕ} {a : ℕ} (ha : a ∈ AJBlk B N J) :
    Nat.Coprime a N := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
  refine Nat.Coprime.prod_left fun i _ => ?_
  have hmem := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)
  have hnd : ¬ f i ∣ N := by exact_mod_cast hmem.2.2.2.2
  exact hmem.2.1.coprime_iff_not_dvd.mpr hnd

theorem cJ1_norm_le_one {θ : ℕ → ℝ} {B ζ δd : ℝ} {r N k : ℕ} {J : Finset ℕ} (m : ℕ) :
    ‖cJ1 θ B ζ δd r N k J m‖ ≤ 1 := by
  unfold cJ1
  split_ifs with hmN
  · by_cases hex : ∃ d ∈ Dsmall θ B ζ δd r N k J,
        d ∣ m ∧ (m / d).Prime ∧ ¬ (m / d ∣ N) ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((m / d : ℕ) : ℝ) ∧ m / d ≤ N
    · obtain ⟨d₀, hd₀, hP₀⟩ := hex
      have huniq : ∀ d ∈ Dsmall θ B ζ δd r N k J,
          d ∣ m ∧ (m / d).Prime ∧ ¬ (m / d ∣ N) ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((m / d : ℕ) : ℝ) ∧ m / d ≤ N → d = d₀ := by
        intro d _ hP
        set q := m / d
        set q₀ := m / d₀
        have hqq₀ : q = q₀ := by
          by_contra hne
          have hcop : Nat.Coprime q q₀ := (Nat.coprime_primes hP.2.1 hP₀.2.1).mpr hne
          have hmul_dvd : q * q₀ ∣ m := hcop.mul_dvd_of_dvd_of_dvd (Nat.div_dvd_of_dvd hP.1) (Nat.div_dvd_of_dvd hP₀.1)
          have hmpos : 0 < m := by
            have hqpos : 0 < q := hP.2.1.pos
            have hdpos : 0 < d := by
              by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; subst h0; simp [q] at hqpos
            calc 0 < d * q := Nat.mul_pos hdpos hqpos
              _ = m := Nat.mul_div_cancel' hP.1
          have hle : ((q * q₀ : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Nat.le_of_dvd hmpos hmul_dvd).trans hmN
          have hgt : (N : ℝ) < ((q * q₀ : ℕ) : ℝ) := by
            rw [Nat.cast_mul]
            have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le hmpos hmN)
            have hsq : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
              rw [← Real.rpow_add hN0]; norm_num
            rw [← hsq]
            exact mul_lt_mul'' hP.2.2.2.1 hP₀.2.2.2.1 (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg hN0.le _)
          linarith
        have h1 : d * q = m := Nat.mul_div_cancel' hP.1
        have h2 : d₀ * q₀ = m := Nat.mul_div_cancel' hP₀.1
        rw [hqq₀] at h1
        exact Nat.eq_of_mul_eq_mul_right hP₀.2.1.pos (h1.trans h2.symm)
      rw [Finset.sum_eq_single_of_mem d₀ hd₀]
      · rw [ite_eq_left hP₀, Complex.norm_real]
        have hq1 : (1 : ℝ) < ((m / d₀ : ℕ) : ℝ) := by exact_mod_cast hP₀.2.1.one_lt
        have hqN : ((m / d₀ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hP₀.2.2.2.2
        have hL0 : 0 < Real.log (N : ℝ) := Real.log_pos (hq1.trans_le hqN)
        rw [Real.norm_of_nonneg (div_nonneg (Real.log_pos hq1).le hL0.le), div_le_one hL0]
        exact Real.log_le_log (by positivity) hqN
      · intro d hd hne; rw [ite_eq_right (fun hP => hne (huniq d hd hP))]
    · rw [Finset.sum_eq_zero fun d hd => ite_eq_right fun hP => hex ⟨d, hd, hP⟩, norm_zero]
      exact zero_le_one
  · simp

theorem cJ1_eq_zero_of_not_coprime {θ : ℕ → ℝ} {B ζ δd : ℝ} {r N k : ℕ} {J : Finset ℕ} (m : ℕ)
    (h : ¬ Nat.Coprime m N) : cJ1 θ B ζ δd r N k J m = 0 := by
  unfold cJ1; split_ifs
  · refine Finset.sum_eq_zero fun d hd => ?_
    refine ite_eq_right fun hP => h ?_
    have hdN : Nat.Coprime d N := (mem_Dsmall.mp hd).2.2.2.2.1
    have hqN : Nat.Coprime (m / d) N := hP.2.1.coprime_iff_not_dvd.mpr hP.2.2.1
    rw [← Nat.mul_div_cancel' hP.1]; exact hdN.mul_left hqN
  · rfl

theorem cJ2_eq_zero_of_not_coprime {θ : ℕ → ℝ} {B ζ δd : ℝ} {r N k : ℕ} {J : Finset ℕ} (m : ℕ)
    (h : ¬ Nat.Coprime m N) : cJ2 θ B ζ δd r N k J m = 0 := by
  unfold cJ2; split_ifs
  · refine Finset.sum_eq_zero fun d hd => ?_
    split_ifs with hdvd
    · unfold KcSieveInterior.c2
      refine ite_eq_right fun hq => h ?_
      have hdN : Nat.Coprime d N := (mem_Dsmall.mp hd).2.2.2.2.1
      rw [← Nat.mul_div_cancel' hdvd]; exact hdN.mul_left hq.1
    · rfl
  · rfl

theorem cJ2_norm_le_pow {θ : ℕ → ℝ} {B ζ δd : ℝ} {r N k : ℕ} {J : Finset ℕ} (hN : 2 ≤ N) (m : ℕ) :
    ‖cJ2 θ B ζ δd r N k J m‖ ≤ (2 * Real.log (N : ℝ)) ^ (r - k) := by
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast show 1 ≤ N by omega)
  unfold cJ2; split_ifs with hmN
  · rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [Finset.sum_eq_zero fun d _ => by split_ifs <;> simp [KcSieveInterior.c2], norm_zero]; positivity
    · let S := (Dsmall θ B ζ δd r N k J).filter (· ∣ m)
      have hcard : S.card ≤ m.primeFactors.card ^ (r - k) := by
        have hinj : Set.InjOn Nat.primeFactors (↑S : Set ℕ) := fun d₁ hd₁ d₂ hd₂ heq => by
          have h1 := (mem_Dsmall.mp (Finset.mem_filter.mp hd₁).1).2.2.1
          have h2 := (mem_Dsmall.mp (Finset.mem_filter.mp hd₂).1).2.2.1
          rw [← Nat.prod_primeFactors_of_squarefree h1, ← Nat.prod_primeFactors_of_squarefree h2, heq]
        have hmap : Set.MapsTo Nat.primeFactors (↑S : Set ℕ)
            (↑(m.primeFactors.powersetCard (r - k)) : Set (Finset ℕ)) := fun d hd => by
          obtain ⟨hdD, hdvd⟩ := Finset.mem_filter.mp hd
          have hck := (mem_Dsmall.mp hdD).2.2.2.1
          exact Finset.mem_powersetCard.mpr ⟨Nat.primeFactors_mono hdvd hmpos.ne', by omega⟩
        exact (Finset.card_le_card_of_injOn Nat.primeFactors hmap hinj).trans
          (by rw [Finset.card_powersetCard]; exact Nat.choose_le_pow _ _)
      have hlog : (m.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) :=
        (card_primeFactors_le_two_log m hmpos).trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by exact_mod_cast hmpos) (by exact_mod_cast hmN)) (by norm_num))
      rw [← Finset.sum_filter]
      calc ‖∑ d ∈ S, KcSieveInterior.c2 N (m / d)‖ ≤ ∑ d ∈ S, ‖KcSieveInterior.c2 N (m / d)‖ := norm_sum_le _ _
        _ ≤ ∑ _d ∈ S, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by unfold KcSieveInterior.c2; split_ifs <;> simp
        _ = (S.card : ℝ) := by simp
        _ ≤ (m.primeFactors.card : ℝ) ^ (r - k) := by exact_mod_cast hcard
        _ ≤ (2 * Real.log (N : ℝ)) ^ (r - k) := pow_le_pow_left₀ (Nat.cast_nonneg _) hlog _
  · rw [norm_zero]; positivity

/-- Reciprocal sum over squarefree numbers `≤ N` with `s` prime factors is at most `(∑_{p ≤ N} 1/p)^s / s!`. -/
theorem sum_inv_sqf_card_le (N s : ℕ) (S : Finset ℕ)
    (hS : ∀ d ∈ S, d ≤ N ∧ Squarefree d ∧ d.primeFactors.card = s) :
    ∑ d ∈ S, (1 : ℝ) / (d : ℝ) ≤
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ s / (Nat.factorial s : ℝ) := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  have hmaps : ∀ d ∈ S, d.primeFactors ∈ P.powersetCard s := fun d hd => by
    obtain ⟨hdN, hsq, hcard⟩ := hS d hd
    refine Finset.mem_powersetCard.mpr ⟨fun p hp => ?_, hcard⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hdpos : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, (Nat.le_of_dvd hdpos hpd).trans hdN⟩, hpp⟩
  have hinj : ∀ d₁ ∈ S, ∀ d₂ ∈ S, d₁.primeFactors = d₂.primeFactors → d₁ = d₂ := fun d₁ h₁ d₂ h₂ heq => by
    rw [← Nat.prod_primeFactors_of_squarefree (hS d₁ h₁).2.1,
      ← Nat.prod_primeFactors_of_squarefree (hS d₂ h₂).2.1, heq]
  have heq_img : ∑ d ∈ S, (1 : ℝ) / (d : ℝ) = ∑ T ∈ S.image Nat.primeFactors, ∏ p ∈ T, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun d hd => ?_
    nth_rw 1 [← Nat.prod_primeFactors_of_squarefree (hS d hd).2.1]
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun _ _ => (one_div _).symm
  rw [heq_img]
  have hsub : S.image Nat.primeFactors ⊆ P.powersetCard s := fun T hT => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hT; exact hmaps d hd
  calc ∑ T ∈ S.image Nat.primeFactors, ∏ p ∈ T, (1 : ℝ) / (p : ℝ)
      ≤ ∑ T ∈ P.powersetCard s, ∏ p ∈ T, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
    _ ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ s / (Nat.factorial s : ℝ) :=
        powersetCard_prod_le P (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) s

/-- Mean-square bound for `cJ1`: uniform over ALL `J ∈ chainsBlk θ B N k`. -/
theorem cJ1_eventually_coeffMeanSquare (θ : ℕ → ℝ) (B ζ δd η₀ : ℝ) (r k : ℕ) (hη₀ : 0 < η₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ J : Finset ℕ,
      KcThm26.MinRed.CoeffMeanSquare N (cJ1 θ B ζ δd r N k J) 1 (1 - η₀) := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  obtain ⟨CM, MM, hCM, hM⟩ := mertens_second
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2_dom : ∀ᶠ N : ℕ in atTop,
      2 * (Real.log 4 + 1) * (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ (r - k) ≤
        Real.log (N : ℝ) ^ η₀ := by
    have h1 := (isLittleO_log_rpow_rpow_atTop ((r - k : ℕ) : ℝ) hη₀).bound
      (show (0 : ℝ) < 1 / (2 * (Real.log 4 + 1) * (2 : ℝ) ^ (r - k) + 1) by
        have : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num); positivity)
    filter_upwards [hlog.eventually h1, hlog.eventually (eventually_ge_atTop (Real.exp (|MM| + CM + 2))),
      hlog.eventually (eventually_gt_atTop (1 : ℝ))] with N hbd hbig hL1
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hll : |MM| + CM + 2 ≤ Real.log (Real.log (N : ℝ)) := by
      have := Real.log_le_log (Real.exp_pos _) hbig; rwa [Real.log_exp] at this
    have hll0 : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hL1.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hll0 _), Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.rpow_natCast] at hbd
    have hKpos : (0 : ℝ) < 2 * (Real.log 4 + 1) * (2 : ℝ) ^ (r - k) + 1 := by
      have : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num); positivity
    have hbd' : (2 * (Real.log 4 + 1) * (2 : ℝ) ^ (r - k) + 1) * Real.log (Real.log (N : ℝ)) ^ (r - k) ≤
        Real.log (N : ℝ) ^ η₀ := (mul_le_mul_of_nonneg_left hbd hKpos.le).trans_eq (by field_simp)
    have hsum : (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ (r - k) ≤
        (2 * Real.log (Real.log (N : ℝ))) ^ (r - k) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [mul_pow] at hsum
    have hlog4 : 0 < Real.log 4 + 1 := by have := Real.log_pos (show (1 : ℝ) < 4 by norm_num); linarith
    have h2 : 2 * (Real.log 4 + 1) * ((2 : ℝ) ^ (r - k) * Real.log (Real.log (N : ℝ)) ^ (r - k)) ≤
        (2 * (Real.log 4 + 1) * (2 : ℝ) ^ (r - k) + 1) * Real.log (Real.log (N : ℝ)) ^ (r - k) := by
      nlinarith [pow_nonneg hll0 (r - k)]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (h2.trans hbd')
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hpow.eventually_ge_atTop X₀ |>.and
    ((eventually_ge_atTop (3 : ℕ)).and ((hlog.eventually (eventually_ge_atTop (1 : ℝ))).and hlog2_dom)))
  refine ⟨N₀, fun N hN J U hU hUN => ?_⟩
  obtain ⟨hX, hN3, hL1, hdom⟩ := hN₀ N hN
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hpt : ∀ m ∈ Finset.Icc 1 U, ‖cJ1 θ B ζ δd r N k J m‖ ^ 2 ≤
      ∑ d ∈ Dsmall θ B ζ δd r N k J,
        if d ∣ m ∧ (m / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((m / d : ℕ) : ℝ) then (1 : ℝ) else 0 := by
    intro m hm
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2.trans hUN
    have hle1 : ‖cJ1 θ B ζ δd r N k J m‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (cJ1 θ B ζ δd r N k J m), cJ1_norm_le_one (θ := θ) (B := B) (ζ := ζ) (δd := δd) (r := r) (N := N) (k := k) (J := J) m]
    by_cases hex : ∃ d ∈ Dsmall θ B ζ δd r N k J, d ∣ m ∧ (m / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((m / d : ℕ) : ℝ)
    · obtain ⟨d₀, hd₀, hP₀⟩ := hex
      calc ‖cJ1 θ B ζ δd r N k J m‖ ^ 2 ≤ 1 := hle1
        _ = (if d₀ ∣ m ∧ (m / d₀).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((m / d₀ : ℕ) : ℝ) then (1 : ℝ) else 0) :=
            (ite_eq_left hP₀).symm
        _ ≤ _ := Finset.single_le_sum
            (f := fun d => if d ∣ m ∧ (m / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((m / d : ℕ) : ℝ) then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hd₀
    · push Not at hex
      have hcz : cJ1 θ B ζ δd r N k J m = 0 := by
        unfold cJ1; rw [ite_eq_left hmN]
        refine Finset.sum_eq_zero fun d hd => ite_eq_right fun hP => ?_
        exact absurd hP.2.2.2.1 (not_lt.mpr (hex d hd hP.1 hP.2.1))
      rw [hcz, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hper_d : ∀ d ∈ Dsmall θ B ζ δd r N k J,
      (∑ m ∈ Finset.Icc 1 U, if d ∣ m ∧ (m / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((m / d : ℕ) : ℝ) then (1 : ℝ) else 0) ≤
        2 * (Real.log 4 + 1) * ((U : ℝ) / Real.log (N : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Dsmall.mp hd).2.1
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hlog4 : 0 < Real.log 4 + 1 := by have := Real.log_pos (show (1 : ℝ) < 4 by norm_num); linarith
    by_cases hUd : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((U / d : ℕ) : ℝ)
    · have hbij : (∑ m ∈ Finset.Icc 1 U,
            if d ∣ m ∧ (m / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((m / d : ℕ) : ℝ) then (1 : ℝ) else 0) ≤
          ((U / d).primeCounting : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.primesLE_card_eq_primeCounting]
        exact_mod_cast Finset.card_le_card_of_injOn (fun m => m / d)
          (fun m hm => by
            obtain ⟨hmI, hdvd, hqp, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hm)
            exact Finset.mem_coe.mpr (Nat.mem_primesLE.mpr ⟨Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2, hqp⟩))
          (fun m₁ hm₁ m₂ hm₂ heq => by
            dsimp only at heq
            have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2.1
            have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2.1
            rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq])
      have hcount := hX₀ ((U / d : ℕ) : ℝ) (hX.trans hUd)
      rw [Nat.floor_natCast] at hcount
      have hlogUd : Real.log (N : ℝ) / 2 ≤ Real.log ((U / d : ℕ) : ℝ) := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos (by exact_mod_cast show 0 < N by omega) _) hUd
        rwa [Real.log_rpow (by exact_mod_cast show 0 < N by omega), one_div, inv_mul_eq_div] at h
      calc _ ≤ ((U / d).primeCounting : ℝ) := hbij
        _ ≤ (Real.log 4 + 1) * ((U / d : ℕ) : ℝ) / Real.log ((U / d : ℕ) : ℝ) := hcount
        _ ≤ (Real.log 4 + 1) * ((U / d : ℕ) : ℝ) / (Real.log (N : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlogUd
        _ ≤ (Real.log 4 + 1) * ((U : ℝ) / (d : ℝ)) / (Real.log (N : ℝ) / 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Nat.cast_div_le hlog4.le) (by positivity)
        _ = 2 * (Real.log 4 + 1) * ((U : ℝ) / Real.log (N : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by ring
    · have hzero : ∀ m ∈ Finset.Icc 1 U,
          ¬ (d ∣ m ∧ (m / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((m / d : ℕ) : ℝ)) := by
        intro m hm hP
        have h1 : ((m / d : ℕ) : ℝ) ≤ ((U / d : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_le_div_right (Finset.mem_Icc.mp hm).2
        linarith
      rw [Finset.sum_eq_zero fun m hm => ite_eq_right (hzero m hm)]
      positivity
  have hMsum : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2) := by
    have h1 := (abs_le.mp (hM (N : ℝ) (by exact_mod_cast show 2 ≤ N by omega))).2
    rw [Nat.floor_natCast] at h1
    have hCM1 : CM / Real.log (N : ℝ) ≤ CM := (div_le_iff₀ hL0).mpr (by nlinarith)
    linarith [le_abs_self MM]
  have hDsum : ∑ d ∈ Dsmall θ B ζ δd r N k J, (1 : ℝ) / (d : ℝ) ≤
      (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ (r - k) := by
    have h1 := sum_inv_sqf_card_le N (r - k) (Dsmall θ B ζ δd r N k J) fun d hd => by
      obtain ⟨hdN, _, hsq, hck, _⟩ := mem_Dsmall.mp hd
      exact ⟨hdN, hsq, by omega⟩
    have hfac : (1 : ℝ) ≤ (Nat.factorial (r - k) : ℝ) := by exact_mod_cast Nat.factorial_pos (r - k)
    calc ∑ d ∈ Dsmall θ B ζ δd r N k J, (1 : ℝ) / (d : ℝ)
        ≤ (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ (r - k) / (Nat.factorial (r - k) : ℝ) := h1
      _ ≤ (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ (r - k) :=
          div_le_self (by positivity) hfac
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMsum _
  have hrpow : Real.log (N : ℝ) ^ η₀ / Real.log (N : ℝ) = Real.log (N : ℝ) ^ (-(1 - η₀)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hL0]; congr 1; ring
  calc ∑ m ∈ Finset.Icc 1 U, ‖cJ1 θ B ζ δd r N k J m‖ ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 U, ∑ d ∈ Dsmall θ B ζ δd r N k J,
          if d ∣ m ∧ (m / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((m / d : ℕ) : ℝ) then (1 : ℝ) else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ d ∈ Dsmall θ B ζ δd r N k J, ∑ m ∈ Finset.Icc 1 U,
          if d ∣ m ∧ (m / d).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((m / d : ℕ) : ℝ) then (1 : ℝ) else 0 :=
        Finset.sum_comm
    _ ≤ ∑ d ∈ Dsmall θ B ζ δd r N k J, 2 * (Real.log 4 + 1) * ((U : ℝ) / Real.log (N : ℝ)) * ((1 : ℝ) / (d : ℝ)) :=
        Finset.sum_le_sum hper_d
    _ = (2 * (Real.log 4 + 1) * ∑ d ∈ Dsmall θ B ζ δd r N k J, (1 : ℝ) / (d : ℝ)) * ((U : ℝ) / Real.log (N : ℝ)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ Real.log (N : ℝ) ^ η₀ * ((U : ℝ) / Real.log (N : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hlog4 : 0 < Real.log 4 + 1 := by have := Real.log_pos (show (1 : ℝ) < 4 by norm_num); linarith
        exact (mul_le_mul_of_nonneg_left hDsum (by positivity)).trans hdom
    _ = 1 * (U : ℝ) * Real.log (N : ℝ) ^ (-(1 - η₀)) := by rw [← hrpow]; ring

/-- Scaled `cJ2` bounded in `L^∞` by `1` and satisfying `CoeffMeanSquare` with `σ = 2 * (r - k) - η₀`. -/
def cJ2Scaled (θ : ℕ → ℝ) (B ζ δd : ℝ) (r N k : ℕ) (J : Finset ℕ) (m : ℕ) : ℂ :=
  (1 / (((2 * Real.log (N : ℝ)) ^ (r - k) : ℝ) : ℂ)) * cJ2 θ B ζ δd r N k J m

theorem cJ2Scaled_norm_le_one {θ : ℕ → ℝ} {B ζ δd : ℝ} {r N k : ℕ} {J : Finset ℕ}
    (hN : 2 ≤ N) (m : ℕ) : ‖cJ2Scaled θ B ζ δd r N k J m‖ ≤ 1 := by
  have hL0 : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast show 1 < N by omega)
  have hden : 0 < (2 * Real.log (N : ℝ)) ^ (r - k) := by positivity
  unfold cJ2Scaled
  rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hden.le, one_div_mul_eq_div, div_le_one hden]
  exact cJ2_norm_le_pow hN m

theorem cJ2Scaled_eq_zero_of_not_coprime {θ : ℕ → ℝ} {B ζ δd : ℝ} {r N k : ℕ} {J : Finset ℕ}
    (m : ℕ) (h : ¬ Nat.Coprime m N) : cJ2Scaled θ B ζ δd r N k J m = 0 := by
  unfold cJ2Scaled; rw [cJ2_eq_zero_of_not_coprime m h, mul_zero]

theorem cJ2Scaled_eventually_coeffMeanSquare (θ : ℕ → ℝ) (B ζ δd η₀ : ℝ) (r k : ℕ) (hη₀ : 0 < η₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ J : Finset ℕ,
      KcThm26.MinRed.CoeffMeanSquare N (cJ2Scaled θ B ζ δd r N k J) 1 (2 * ((r - k : ℕ) : ℝ) - η₀) := by
  obtain ⟨CM, MM, hCM, hM⟩ := mertens_second
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let Cfac : ℝ := (4 : ℝ) ^ (2 * (r - k)) * ((2 * (r - k) + 1 : ℕ) : ℝ)
  have hCfac : 0 < Cfac := by dsimp [Cfac]; positivity
  have hlog2_dom : ∀ᶠ N : ℕ in atTop,
      Cfac * (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ (2 * (r - k)) ≤
        Real.log (N : ℝ) ^ η₀ := by
    have h1 := (isLittleO_log_rpow_rpow_atTop ((2 * (r - k) : ℕ) : ℝ) hη₀).bound
      (show (0 : ℝ) < 1 / (Cfac * (2 : ℝ) ^ (2 * (r - k)) + 1) by positivity)
    filter_upwards [hlog.eventually h1, hlog.eventually (eventually_ge_atTop (Real.exp (|MM| + CM + 2))),
      hlog.eventually (eventually_gt_atTop (1 : ℝ))] with N hbd hbig hL1
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hll : |MM| + CM + 2 ≤ Real.log (Real.log (N : ℝ)) := by
      have := Real.log_le_log (Real.exp_pos _) hbig; rwa [Real.log_exp] at this
    have hll0 : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hL1.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hll0 _), Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.rpow_natCast] at hbd
    have hKpos : 0 < Cfac * (2 : ℝ) ^ (2 * (r - k)) + 1 := by positivity
    have hbd' : (Cfac * (2 : ℝ) ^ (2 * (r - k)) + 1) * Real.log (Real.log (N : ℝ)) ^ (2 * (r - k)) ≤
        Real.log (N : ℝ) ^ η₀ := (mul_le_mul_of_nonneg_left hbd hKpos.le).trans_eq (by field_simp)
    have hsum : (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ (2 * (r - k)) ≤
        (2 * Real.log (Real.log (N : ℝ))) ^ (2 * (r - k)) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [mul_pow] at hsum
    have h2 : Cfac * ((2 : ℝ) ^ (2 * (r - k)) * Real.log (Real.log (N : ℝ)) ^ (2 * (r - k))) ≤
        (Cfac * (2 : ℝ) ^ (2 * (r - k)) + 1) * Real.log (Real.log (N : ℝ)) ^ (2 * (r - k)) := by
      nlinarith [pow_nonneg hll0 (2 * (r - k))]
    exact (mul_le_mul_of_nonneg_left hsum hCfac.le).trans (h2.trans hbd')
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (3 : ℕ)).and
    ((hlog.eventually (eventually_ge_atTop (1 : ℝ))).and hlog2_dom))
  refine ⟨N₀, fun N hN J U _ hUN => ?_⟩
  obtain ⟨hN3, hL1, hdom⟩ := hN₀ N hN
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  let D := Dsmall θ B ζ δd r N k J
  -- Bound `∑_{m ∈ Icc 1 U} ‖cJ2 m‖^2 ≤ U * ∑_{d1, d2 ∈ D} 1 / lcm(d1, d2)`
  have hraw : ∑ m ∈ Finset.Icc 1 U, ‖cJ2 θ B ζ δd r N k J m‖ ^ 2 ≤
      (U : ℝ) * ∑ d₁ ∈ D, ∑ d₂ ∈ D, (1 : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
    have hpt : ∀ m ∈ Finset.Icc 1 U, ‖cJ2 θ B ζ δd r N k J m‖ ^ 2 ≤
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, if Nat.lcm d₁ d₂ ∣ m then (1 : ℝ) else 0 := by
      intro m hm
      have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2.trans hUN
      have h1 : ‖cJ2 θ B ζ δd r N k J m‖ ≤ ∑ d ∈ D, if d ∣ m then (1 : ℝ) else 0 := by
        unfold cJ2; rw [ite_eq_left hmN]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        split_ifs
        · unfold KcSieveInterior.c2; split_ifs <;> simp
        · simp
      calc ‖cJ2 θ B ζ δd r N k J m‖ ^ 2 ≤ (∑ d ∈ D, if d ∣ m then (1 : ℝ) else 0) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, (if d₁ ∣ m then (1 : ℝ) else 0) * (if d₂ ∣ m then (1 : ℝ) else 0) := by
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, if Nat.lcm d₁ d₂ ∣ m then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
            by_cases h12 : Nat.lcm d₁ d₂ ∣ m
            · have ⟨h1', h2'⟩ := Nat.lcm_dvd_iff.mp h12
              simp [h1', h2', h12]
            · rw [ite_eq_right h12]
              by_cases h1' : d₁ ∣ m
              · have h2' : ¬ d₂ ∣ m := fun h => h12 (Nat.lcm_dvd h1' h)
                simp [h1', h2']
              · simp [h1']
    calc ∑ m ∈ Finset.Icc 1 U, ‖cJ2 θ B ζ δd r N k J m‖ ^ 2
        ≤ ∑ m ∈ Finset.Icc 1 U, ∑ d₁ ∈ D, ∑ d₂ ∈ D, if Nat.lcm d₁ d₂ ∣ m then (1 : ℝ) else 0 :=
          Finset.sum_le_sum hpt
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ m ∈ Finset.Icc 1 U, if Nat.lcm d₁ d₂ ∣ m then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, (U : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
          have hlpos : 0 < Nat.lcm d₁ d₂ :=
            Nat.lcm_pos (mem_Dsmall.mp hd₁).2.1 (mem_Dsmall.mp hd₂).2.1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : ((Finset.Icc 1 U).filter (fun m => Nat.lcm d₁ d₂ ∣ m)).card ≤ U / Nat.lcm d₁ d₂ := by
            have h := Finset.card_le_card_of_injOn
              (s := (Finset.Icc 1 U).filter (fun m => Nat.lcm d₁ d₂ ∣ m))
              (t := Finset.Icc 1 (U / Nat.lcm d₁ d₂))
              (fun m => m / Nat.lcm d₁ d₂)
              (fun m hm => by
                obtain ⟨hmI, hdvd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hm)
                have hm1 := (Finset.mem_Icc.mp hmI).1
                have hq1 : 1 ≤ m / Nat.lcm d₁ d₂ := Nat.div_pos (Nat.le_of_dvd hm1 hdvd) hlpos
                exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hq1, Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2⟩))
              (fun m₁ hm₁ m₂ hm₂ heq => by
                dsimp only at heq
                have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2
                have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2
                rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq])
            simpa [Nat.card_Icc] using h
          exact (by exact_mod_cast hcard : (((Finset.Icc 1 U).filter (fun m => Nat.lcm d₁ d₂ ∣ m)).card : ℝ) ≤
            ((U / Nat.lcm d₁ d₂ : ℕ) : ℝ)).trans Nat.cast_div_le
      _ = (U : ℝ) * ∑ d₁ ∈ D, ∑ d₂ ∈ D, (1 : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
          simp_rw [Finset.mul_sum, mul_one_div]
  -- Bound `∑_{d1, d2 ∈ D} 1 / lcm(d1, d2)` via union of prime factors
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let Uset := (Finset.range (2 * (r - k) + 1)).biUnion (fun s => P.powersetCard s)
  have hmap : ∀ p ∈ D ×ˢ D, p.1.primeFactors ∪ p.2.primeFactors ∈ Uset := fun ⟨d₁, d₂⟩ hp => by
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hr1, hd1p, hsq1, hc1, _⟩ := mem_Dsmall.mp hd₁
    obtain ⟨hr2, hd2p, hsq2, hc2, _⟩ := mem_Dsmall.mp hd₂
    have hc1' : d₁.primeFactors.card = r - k := Nat.eq_sub_of_add_eq hc1
    have hc2' : d₂.primeFactors.card = r - k := Nat.eq_sub_of_add_eq hc2
    have hcard_le : (d₁.primeFactors ∪ d₂.primeFactors).card ≤ 2 * (r - k) :=
      (Finset.card_union_le _ _).trans (by omega)
    refine Finset.mem_biUnion.mpr ⟨(d₁.primeFactors ∪ d₂.primeFactors).card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨fun q hq => ?_, rfl⟩⟩
    rcases Finset.mem_union.mp hq with hq1 | hq2
    · have hqp := Nat.prime_of_mem_primeFactors hq1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.one_le,
        (Nat.le_of_dvd hd1p (Nat.dvd_of_mem_primeFactors hq1)).trans hr1⟩, hqp⟩
    · have hqp := Nat.prime_of_mem_primeFactors hq2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.one_le,
        (Nat.le_of_dvd hd2p (Nat.dvd_of_mem_primeFactors hq2)).trans hr2⟩, hqp⟩
  have hlcm_eq : ∀ d₁ ∈ D, ∀ d₂ ∈ D, Nat.lcm d₁ d₂ = ∏ p ∈ d₁.primeFactors ∪ d₂.primeFactors, p := by
    intro d₁ hd₁ d₂ hd₂
    have hsq1 := (mem_Dsmall.mp hd₁).2.2.1
    have hsq2 := (mem_Dsmall.mp hd₂).2.2.1
    have hsqL : Squarefree (Nat.lcm d₁ d₂) := by
      intro p hp
      by_contra hnu
      obtain ⟨q, hq, hqp⟩ := Nat.exists_prime_and_dvd (by rwa [Nat.isUnit_iff] at hnu)
      have hq2 : q ^ 2 ∣ Nat.lcm d₁ d₂ := (by simpa [sq] using mul_dvd_mul hqp hqp : q ^ 2 ∣ p * p).trans hp
      have hl0 : Nat.lcm d₁ d₂ ≠ 0 := (Nat.lcm_pos (Nat.pos_of_ne_zero hsq1.ne_zero) (Nat.pos_of_ne_zero hsq2.ne_zero)).ne'
      have hf2 : 2 ≤ (Nat.lcm d₁ d₂).factorization q := (hq.pow_dvd_iff_le_factorization hl0).mp hq2
      rw [Nat.factorization_lcm hsq1.ne_zero hsq2.ne_zero, Finsupp.sup_apply] at hf2
      have hle1 : ∀ d : ℕ, Squarefree d → d.factorization q ≤ 1 := fun d hsqd => by
        by_contra hgt
        have hq2' : q ^ 2 ∣ d := (hq.pow_dvd_iff_le_factorization hsqd.ne_zero).mpr (by omega)
        exact hq.not_isUnit (hsqd q (by simpa [sq] using hq2'))
      have := sup_le (hle1 d₁ hsq1) (hle1 d₂ hsq2); omega
    have hpfL : (Nat.lcm d₁ d₂).primeFactors = d₁.primeFactors ∪ d₂.primeFactors := by
      ext p; simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq]
      have hl0 : Nat.lcm d₁ d₂ ≠ 0 := (Nat.lcm_pos (Nat.pos_of_ne_zero hsq1.ne_zero) (Nat.pos_of_ne_zero hsq2.ne_zero)).ne'
      constructor
      · rintro ⟨hp, hpd, _⟩
        have hf1 : 1 ≤ (Nat.lcm d₁ d₂).factorization p :=
          (hp.pow_dvd_iff_le_factorization hl0).mp (by simpa [pow_one] using hpd)
        rw [Nat.factorization_lcm hsq1.ne_zero hsq2.ne_zero, Finsupp.sup_apply] at hf1
        rcases le_total (d₁.factorization p) (d₂.factorization p) with h | h
        · rw [sup_eq_right.mpr h] at hf1
          exact Or.inr ⟨hp, by simpa [pow_one] using (hp.pow_dvd_iff_le_factorization hsq2.ne_zero).mpr hf1, hsq2.ne_zero⟩
        · rw [sup_eq_left.mpr h] at hf1
          exact Or.inl ⟨hp, by simpa [pow_one] using (hp.pow_dvd_iff_le_factorization hsq1.ne_zero).mpr hf1, hsq1.ne_zero⟩
      · rintro (⟨hp, hpd, _⟩ | ⟨hp, hpd, _⟩)
        · exact ⟨hp, hpd.trans (Nat.dvd_lcm_left d₁ d₂), hl0⟩
        · exact ⟨hp, hpd.trans (Nat.dvd_lcm_right d₁ d₂), hl0⟩
    rw [← hpfL, Nat.prod_primeFactors_of_squarefree hsqL]
  have hMsum : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2) := by
    have h1 := (abs_le.mp (hM (N : ℝ) (by exact_mod_cast show 2 ≤ N by omega))).2
    rw [Nat.floor_natCast] at h1
    have hCM1 : CM / Real.log (N : ℝ) ≤ CM := (div_le_iff₀ hL0).mpr (by nlinarith)
    linarith [le_abs_self MM]
  have hMge1 : (1 : ℝ) ≤ Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2) := by
    have : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hL1
    have : 0 ≤ |MM| := abs_nonneg _
    linarith
  have hlcm_sum : ∑ d₁ ∈ D, ∑ d₂ ∈ D, (1 : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤
      Cfac * (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ (2 * (r - k)) := by
    rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to hmap]
    have hfib : ∀ T ∈ Uset,
        ∑ p ∈ (D ×ˢ D).filter (fun p => p.1.primeFactors ∪ p.2.primeFactors = T),
          (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (2 * (r - k)) * ∏ q ∈ T, (1 : ℝ) / (q : ℝ) := by
      intro T hT
      obtain ⟨s, hs, hTp⟩ := Finset.mem_biUnion.mp hT
      have hsle : s ≤ 2 * (r - k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hTcard : T.card = s := (Finset.mem_powersetCard.mp hTp).2
      have hval : ∀ p ∈ (D ×ˢ D).filter (fun p => p.1.primeFactors ∪ p.2.primeFactors = T),
          (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ) = ∏ q ∈ T, (1 : ℝ) / (q : ℝ) := by
        intro p hp
        obtain ⟨hpD, heq⟩ := Finset.mem_filter.mp hp
        obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hpD
        rw [hlcm_eq p.1 hd₁ p.2 hd₂, heq, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun _ _ => (one_div _).symm
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity)
      have hfc : ((D ×ˢ D).filter (fun p => p.1.primeFactors ∪ p.2.primeFactors = T)).card ≤ 4 ^ (2 * (r - k)) := by
        have h1 := Finset.card_le_card_of_injOn
          (s := (D ×ˢ D).filter (fun p => p.1.primeFactors ∪ p.2.primeFactors = T))
          (t := T.powerset ×ˢ T.powerset)
          (fun p : ℕ × ℕ => (p.1.primeFactors, p.2.primeFactors))
          (fun p hp => by
            have heq := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
            exact Finset.mem_coe.mpr (Finset.mem_product.mpr
              ⟨Finset.mem_powerset.mpr (heq ▸ Finset.subset_union_left),
               Finset.mem_powerset.mpr (heq ▸ Finset.subset_union_right)⟩))
          (fun p₁ hp₁ p₂ hp₂ heq => by
            have h1 := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1
            have h2 := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1
            have hsq11 := (mem_Dsmall.mp h1.1).2.2.1
            have hsq12 := (mem_Dsmall.mp h1.2).2.2.1
            have hsq21 := (mem_Dsmall.mp h2.1).2.2.1
            have hsq22 := (mem_Dsmall.mp h2.2).2.2.1
            dsimp only at heq
            obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heq
            exact Prod.ext
              (by rw [← Nat.prod_primeFactors_of_squarefree hsq11, ← Nat.prod_primeFactors_of_squarefree hsq21, hfst])
              (by rw [← Nat.prod_primeFactors_of_squarefree hsq12, ← Nat.prod_primeFactors_of_squarefree hsq22, hsnd]))
        rw [Finset.card_product, Finset.card_powerset, hTcard] at h1
        calc _ ≤ 2 ^ s * 2 ^ s := h1
          _ = 4 ^ s := by rw [← mul_pow]; norm_num
          _ ≤ 4 ^ (2 * (r - k)) := Nat.pow_le_pow_right (by norm_num) hsle
      exact_mod_cast hfc
    have hbiU : ∑ T ∈ Uset, ∏ q ∈ T, (1 : ℝ) / (q : ℝ) ≤
        ∑ s ∈ Finset.range (2 * (r - k) + 1), ∑ T ∈ P.powersetCard s, ∏ q ∈ T, (1 : ℝ) / (q : ℝ) := by
      have hdisj : ((Finset.range (2 * (r - k) + 1)) : Set ℕ).PairwiseDisjoint (fun s => P.powersetCard s) :=
        fun s₁ _ s₂ _ hne => Finset.disjoint_left.mpr fun T h₁ h₂ =>
          hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
      rw [Finset.sum_biUnion hdisj]
    calc ∑ T ∈ Uset, ∑ p ∈ (D ×ˢ D).filter (fun p => p.1.primeFactors ∪ p.2.primeFactors = T),
            (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ)
        ≤ ∑ T ∈ Uset, (4 : ℝ) ^ (2 * (r - k)) * ∏ q ∈ T, (1 : ℝ) / (q : ℝ) := Finset.sum_le_sum hfib
      _ = (4 : ℝ) ^ (2 * (r - k)) * ∑ T ∈ Uset, ∏ q ∈ T, (1 : ℝ) / (q : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (4 : ℝ) ^ (2 * (r - k)) * ∑ s ∈ Finset.range (2 * (r - k) + 1),
            ∑ T ∈ P.powersetCard s, ∏ q ∈ T, (1 : ℝ) / (q : ℝ) :=
          mul_le_mul_of_nonneg_left hbiU (by positivity)
      _ ≤ (4 : ℝ) ^ (2 * (r - k)) * ∑ _s ∈ Finset.range (2 * (r - k) + 1),
            (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ (2 * (r - k)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) (by positivity)
          have hsle : s ≤ 2 * (r - k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have h1 := powersetCard_prod_le P (fun q => (1 : ℝ) / (q : ℝ)) (fun _ _ => by positivity) s
          have hfac : (1 : ℝ) ≤ (Nat.factorial s : ℝ) := by exact_mod_cast Nat.factorial_pos s
          calc _ ≤ (∑ q ∈ P, (1 : ℝ) / (q : ℝ)) ^ s / (Nat.factorial s : ℝ) := h1
            _ ≤ (∑ q ∈ P, (1 : ℝ) / (q : ℝ)) ^ s := div_le_self (by positivity) hfac
            _ ≤ (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ s :=
                pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMsum s
            _ ≤ (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ (2 * (r - k)) :=
                pow_le_pow_right₀ hMge1 hsle
      _ = Cfac * (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ (2 * (r - k)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [Cfac]; ring
  have hden_pos : 0 < ((2 * Real.log (N : ℝ)) ^ (r - k)) ^ 2 := by positivity
  have h2pow_ge : (1 : ℝ) ≤ ((2 : ℝ) ^ (r - k)) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hsc_eq : ∑ m ∈ Finset.Icc 1 U, ‖cJ2Scaled θ B ζ δd r N k J m‖ ^ 2 =
      (1 / ((2 * Real.log (N : ℝ)) ^ (r - k)) ^ 2) * ∑ m ∈ Finset.Icc 1 U, ‖cJ2 θ B ζ δd r N k J m‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    unfold cJ2Scaled
    rw [norm_mul, mul_pow, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.log (N : ℝ)) ^ (r - k)), one_div_pow]
  rw [hsc_eq]
  have hLpow : Real.log (N : ℝ) ^ η₀ / ((Real.log (N : ℝ) ^ (r - k)) ^ 2) =
      Real.log (N : ℝ) ^ (-(2 * ((r - k : ℕ) : ℝ) - η₀)) := by
    rw [← pow_mul, ← Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg hL0.le, ← Real.rpow_add hL0]
    congr 1; push_cast; ring
  have hden_le : ((Real.log (N : ℝ) ^ (r - k)) ^ 2) ≤ ((2 * Real.log (N : ℝ)) ^ (r - k)) ^ 2 := by
    rw [mul_pow, mul_pow]
    calc (Real.log (N : ℝ) ^ (r - k)) ^ 2 = 1 * (Real.log (N : ℝ) ^ (r - k)) ^ 2 := (one_mul _).symm
      _ ≤ ((2 : ℝ) ^ (r - k)) ^ 2 * (Real.log (N : ℝ) ^ (r - k)) ^ 2 :=
          mul_le_mul_of_nonneg_right h2pow_ge (by positivity)
  calc (1 / ((2 * Real.log (N : ℝ)) ^ (r - k)) ^ 2) * ∑ m ∈ Finset.Icc 1 U, ‖cJ2 θ B ζ δd r N k J m‖ ^ 2
      ≤ (1 / ((2 * Real.log (N : ℝ)) ^ (r - k)) ^ 2) * ((U : ℝ) * Real.log (N : ℝ) ^ η₀) := by
        refine mul_le_mul_of_nonneg_left (hraw.trans (mul_le_mul_of_nonneg_left (hlcm_sum.trans hdom) (Nat.cast_nonneg U))) (by positivity)
    _ ≤ (1 / ((Real.log (N : ℝ) ^ (r - k)) ^ 2)) * ((U : ℝ) * Real.log (N : ℝ) ^ η₀) := by
        refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hden_le) (by positivity)
    _ = 1 * (U : ℝ) * Real.log (N : ℝ) ^ (-(2 * ((r - k : ℕ) : ℝ) - η₀)) := by rw [← hLpow]; ring

/-- Uniform bound on `Vmass N k (lamOfChain ...)` ≤ 1 for large `N`. -/
theorem Vmass_lamOfChain_le_one (θ : ℕ → ℝ) (B : ℝ) (k : ℕ) (hk : 7 ≤ k) (hB : 2 ≤ B)
    (hθ : 0 < θ k) (hθ12 : θ k < 1 / 2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ J : Finset ℕ, ∀ hJ : J ∈ chainsBlk θ B N k,
      KcThm26.Vmass N k (lamOfChain B N k J (chain_mem_info hJ).2.1) ≤ 1 := by
  obtain ⟨CM, MM, hCM, hM⟩ := mertens_second
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2 := Real.tendsto_log_atTop.comp hlog
  have hev : ∀ᶠ N : ℕ in atTop, 3 ≤ N ∧ 40 ≤ Real.log (N : ℝ) ∧
      Real.exp (20 * CM) ≤ Real.log (N : ℝ) ∧
      lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ k) ∧
      Real.exp (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N) ≤ (N : ℝ) := by
    have hlam_sm := (isLittleO_log_rpow_atTop hθ).bound (show (0 : ℝ) < 1 / (B + 1) by positivity)
    have hsq := (isLittleO_log_rpow_rpow_atTop (θ k) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_ge_atTop (3 : ℕ), hlog.eventually (eventually_ge_atTop (40 : ℝ)),
      hlog.eventually (eventually_ge_atTop (Real.exp (20 * CM))),
      hlog.eventually hlam_sm] with N hN3 hL40 hLCM hsm
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hlam_le : lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ k) := by
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
        Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hsm
      have h1 : (B + 1) * Real.log (Real.log (N : ℝ)) ≤ (Real.log (N : ℝ)) ^ (θ k) :=
        (mul_le_mul_of_nonneg_left hsm (by positivity)).trans_eq (by field_simp)
      unfold lam0; nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (N : ℝ))]
    have hcap : Real.exp (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N) ≤ (N : ℝ) := by
      have h1 := two_pow_Bk_mul_lam0_le hk (by linarith) (by linarith) hlam_le
      have h2 : (Real.log (N : ℝ)) ^ (θ k) ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hθ12.le
      have h3 : (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) ≤ Real.log (N : ℝ) := by
        calc (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = Real.log (N : ℝ) := Real.rpow_one _
      calc Real.exp (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N)
          ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr (h1.trans (h2.trans h3))
        _ = (N : ℝ) := Real.exp_log (by exact_mod_cast show 0 < N by omega)
    exact ⟨hN3, hL40, hLCM, hlam_le, hcap⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun N hN J hJ => ?_⟩
  obtain ⟨hN3, hL40, hLCM, hlam_le, hcap⟩ := hN₀ N hN
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hlogL20C : 20 * CM ≤ Real.log (Real.log (N : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos _) hLCM; rwa [Real.log_exp] at this
  have hvalid := lamOfChain_valid hk (by linarith) (by linarith) hlam_le hJ
  have hlam1_ge : 2 * Real.log (Real.log (N : ℝ)) ≤ lamOfChain B N k J (chain_mem_info hJ).2.1 1 := by
    have : 2 * Real.log (Real.log (N : ℝ)) ≤ lam0 B N := by
      unfold lam0; nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (N : ℝ))]
    exact this.trans hvalid.1
  have hmono := lam_nonneg_mono (lamOfChain B N k J (chain_mem_info hJ).2.1) k (by linarith [Real.log_pos (by linarith : (1 : ℝ) < Real.log (N : ℝ))]) hvalid.2.2
  unfold KcThm26.Vmass
  refine Finset.prod_le_one₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun m _ => ?_
  have hlo := (hmono ((m : ℕ) + 1) (by omega) m.isLt).2.1
  set y := Real.exp (lamOfChain B N k J (chain_mem_info hJ).2.1 ((m : ℕ) + 1))
  have h2exp : Real.exp (2 * lamOfChain B N k J (chain_mem_info hJ).2.1 ((m : ℕ) + 1)) = y ^ 2 := by
    dsimp [y]; rw [sq, ← Real.exp_add]; ring_nf
  have hyL2 : Real.log (N : ℝ) ^ 2 ≤ y := by
    have hL2 : Real.log (N : ℝ) ^ 2 = Real.exp (2 * Real.log (Real.log (N : ℝ))) := by
      rw [show 2 * Real.log (Real.log (N : ℝ)) = Real.log (Real.log (N : ℝ)) + Real.log (Real.log (N : ℝ)) by ring,
        Real.exp_add, Real.exp_log hL0]; ring
    rw [hL2]; exact Real.exp_le_exp.mpr (hlam1_ge.trans hlo)
  have hy2 : 2 ≤ y := by nlinarith
  have hsub : KcThm26.markSet N k (lamOfChain B N k J (chain_mem_info hJ).2.1) m ⊆
      (Finset.Icc 1 ⌊y ^ 2⌋₊).filter (fun p => Nat.Prime p ∧ y < (p : ℝ)) := by
    intro p hp
    obtain ⟨hpI, hpr, _, hlo', hhi'⟩ := Finset.mem_filter.mp hp
    have h1 := (Finset.mem_Icc.mp hpI).1
    rw [h2exp] at hhi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, Nat.le_floor hhi'⟩, hpr, hlo'⟩
  have hdiff := (abs_le.mp (sum_inv_primes_interval_diff CM MM hCM hM hy2 (by nlinarith : y ≤ y ^ 2))).2
  have hlog2eq : Real.log (Real.log (y ^ 2)) - Real.log (Real.log y) = Real.log 2 := by
    have hly : 0 < Real.log y := Real.log_pos (by linarith)
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) hly.ne', add_sub_cancel_right]
  rw [hlog2eq] at hdiff
  have hly : 2 * Real.log (Real.log (N : ℝ)) ≤ Real.log y := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < Real.log (N : ℝ) ^ 2) hyL2
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hCsmall : 2 * CM / Real.log y ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith : 0 < Real.log y)]; linarith
  have hlog2lt := Real.log_two_lt_d9
  calc ∑ p ∈ KcThm26.markSet N k (lamOfChain B N k J (chain_mem_info hJ).2.1) m, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ (Finset.Icc 1 ⌊y ^ 2⌋₊).filter (fun p => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ Real.log 2 + 2 * CM / Real.log y := by linarith
    _ ≤ 1 := by linarith

/-- Cardinality of `chainsBlk θ B N k` is bounded by `(2 * log log N)^k`. -/
theorem card_chainsBlk_le (θ : ℕ → ℝ) (B : ℝ) (k : ℕ) (hk : 7 ≤ k) (hB : 2 ≤ B)
    (hθ : 0 < θ k) (hθ12 : θ k < 1 / 2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ((chainsBlk θ B N k).card : ℝ) ≤ (2 * Real.log (Real.log (N : ℝ))) ^ k := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlog.eventually (eventually_ge_atTop (Real.exp 2)))
  refine ⟨N₀, fun N hN => ?_⟩
  have hL : Real.exp 2 ≤ Real.log (N : ℝ) := hN₀ N hN
  have hL1 : 1 < Real.log (N : ℝ) := lt_of_lt_of_le (by have := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num); linarith) hL
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hll2 : 2 ≤ Real.log (Real.log (N : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos 2) hL; rwa [Real.log_exp] at this
  have hlam1 : 1 ≤ lam0 B N := by unfold lam0; nlinarith
  have hBk_le : (Bk θ B N k : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
    unfold Bk; rw [ite_eq_left hk]
    have hlog2 : 1 / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    by_cases hnonneg : 0 ≤ Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) / Real.log 2
    · refine (Nat.floor_le hnonneg).trans ?_
      rw [div_le_iff₀ (by linarith)]
      have hdiv : Real.log ((Real.log (N : ℝ)) ^ (θ k) / lam0 B N) ≤ Real.log ((Real.log (N : ℝ)) ^ (θ k)) :=
        Real.log_le_log (by positivity) (div_le_self (by positivity) hlam1)
      rw [Real.log_rpow hL0] at hdiv
      nlinarith
    · rw [Nat.floor_eq_zero.mpr (lt_trans (lt_of_not_ge hnonneg) one_pos)]; simp; linarith
  have hcard : (chainsBlk θ B N k).card ≤ (Bk θ B N k) ^ k := by
    calc (chainsBlk θ B N k).card ≤ ((Finset.Icc 1 (Bk θ B N k)).powersetCard k).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = Nat.choose (Bk θ B N k) k := by rw [Finset.card_powersetCard, Nat.card_Icc]; simp
      _ ≤ (Bk θ B N k) ^ k := Nat.choose_le_pow _ _
  calc ((chainsBlk θ B N k).card : ℝ) ≤ (Bk θ B N k : ℝ) ^ k := by exact_mod_cast hcard
    _ ≤ (2 * Real.log (Real.log (N : ℝ))) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hBk_le k

/-- Main Type II theorem for a fixed `k ∈ [7, r]`: returns a uniform `B_k ≥ 12` such that for any `B ≥ B_k`
    and any `η ∈ (0, 1/4]`, the sum over all `J ∈ chainsBlk θ B N k` of `‖T3 ζ N (FcJ ... cJ1)‖` is
    `≤ N * L^{-(1 + gap_k/16)}` and of `‖T3 ζ N (FcJ ... cJ2)‖` is `≤ N * L^{-(1/2 + gap_k/16)}`. -/
private theorem T3_const_mul (ζ : ℝ) (N : ℕ) (α : ℂ) (F : ℕ → ℂ) :
    KcSieveInterior.T3 ζ N (fun v => α * F v) = α * KcSieveInterior.T3 ζ N F := by
  unfold KcSieveInterior.T3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

theorem exists_B_typeII_chains {r k : ℕ} (hk : 7 ≤ k) (_hkr : k ≤ r) {θ : ℕ → ℝ} {ζ δd : ℝ}
    (hθ0 : 0 < θ k) (hθg : θ k < gamma k)
    (hζlo : 1 - etaK k (θ k) ≤ ζ) (hζ1 : ζ < 1) :
    ∃ Bk_min : ℝ, 12 ≤ Bk_min ∧ ∀ B : ℝ, Bk_min ≤ B → ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (∑ J ∈ chainsBlk θ B N k,
          ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ1 θ B ζ δd r N k J))‖) ≤
            (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + gapK k (θ k) / 16)) ∧
        (∑ J ∈ chainsBlk θ B N k,
          ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ2 θ B ζ δd r N k J))‖) ≤
            (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + gapK k (θ k) / 16)) := by
  obtain ⟨hη₀0, hWin, hExp1, hExp2⟩ := fixedK_window_for_theta hk hθ0 hθg hζlo hζ1
  have hθ12 : θ k < 1 / 2 := hθg.trans (gamma_lt_half k)
  have hgap0 : 0 < gapK k (θ k) := gapK_pos hk hθg
  let η₀ := etaK k (θ k)
  let E := ((1 - 2 * θ k - 2 * η₀) * (k : ℝ) / 2 - η₀) + 2 * ζ - 4 * η₀
  have hE1_nn : 0 ≤ E / 2 + (1 - η₀) / 2 - θ k - η₀ := by dsimp [E, η₀]; linarith
  have hE2_nn : 0 ≤ E / 2 + (2 * ((r - k : ℕ) : ℝ) - η₀) / 2 - θ k - η₀ := by
    have := hExp2 ((r - k : ℕ) : ℝ) (Nat.cast_nonneg _); dsimp [E, η₀]; linarith
  obtain ⟨B₀, hB₀2, hw⟩ := hWin
  refine ⟨max 12 B₀, le_max_left _ _, fun B hB η hη hη4 => ?_⟩
  have hB12 : 12 ≤ B := (le_max_left _ _).trans hB
  have hB₀B : B₀ ≤ B := (le_max_right _ _).trans hB
  have hB2 : 2 ≤ B := by linarith
  obtain ⟨K₁, hK₁, N_t1, hT1⟩ := typeII_T3_of_window_lam (C := η₀) (E := E) (B₀ := B₀) hη hη4 one_pos hη₀0 hE1_nn hw
  obtain ⟨K₂, hK₂, N_t2, hT2⟩ := typeII_T3_of_window_lam (C := η₀) (E := E) (B₀ := B₀) hη hη4 one_pos hη₀0 hE2_nn hw
  obtain ⟨N_m1, hM1⟩ := cJ1_eventually_coeffMeanSquare θ B ζ δd η₀ r k hη₀0
  obtain ⟨N_m2, hM2⟩ := cJ2Scaled_eventually_coeffMeanSquare θ B ζ δd η₀ r k hη₀0
  obtain ⟨N_vm, hVm⟩ := Vmass_lamOfChain_le_one θ B k hk hB2 hθ0 hθ12
  obtain ⟨N_ch, hCh⟩ := card_chainsBlk_le θ B k hk hB2 hθ0 hθ12
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hKdom : ∀ Kval : ℝ, 0 < Kval → ∀ᶠ N : ℕ in atTop,
      (2 * Real.log (Real.log (N : ℝ))) ^ k * Kval ≤ Real.log (N : ℝ) ^ (gapK k (θ k) / 16) := by
    intro Kval hKv
    have h1 := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by positivity : 0 < gapK k (θ k) / 16)).bound
      (show 0 < 1 / ((2 : ℝ) ^ k * Kval + 1) by positivity)
    filter_upwards [hlog.eventually h1, hlog.eventually (eventually_gt_atTop (1 : ℝ))] with N hbd hL1
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hll0 : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hL1.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hll0 _), Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.rpow_natCast] at hbd
    have hKpos : 0 < (2 : ℝ) ^ k * Kval + 1 := by positivity
    have h2 : ((2 : ℝ) ^ k * Kval + 1) * Real.log (Real.log (N : ℝ)) ^ k ≤ Real.log (N : ℝ) ^ (gapK k (θ k) / 16) :=
      (mul_le_mul_of_nonneg_left hbd hKpos.le).trans_eq (by field_simp)
    rw [mul_pow]
    nlinarith [pow_nonneg hll0 k]
  have hscales : ∀ᶠ N : ℕ in atTop, 3 ≤ N ∧ 2 ≤ Real.log (N : ℝ) ∧
      lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ k) ∧
      (Real.exp (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N)) ^ k ≤ (N : ℝ) := by
    have hsm := (isLittleO_log_rpow_atTop hθ0).bound (show 0 < 1 / (B + 1) by positivity)
    have hkrp : ∀ᶠ x : ℝ in atTop, (k : ℝ) * x ^ (θ k) ≤ x := by
      filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 - θ k by linarith)).eventually (eventually_ge_atTop (k : ℝ)),
        eventually_gt_atTop (0 : ℝ)] with x hx hx0
      calc (k : ℝ) * x ^ (θ k) ≤ x ^ (1 - θ k) * x ^ (θ k) :=
            mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le _)
        _ = x ^ ((1 - θ k) + θ k) := (Real.rpow_add hx0 _ _).symm
        _ = x := by rw [sub_add_cancel, Real.rpow_one]
    filter_upwards [eventually_ge_atTop (3 : ℕ), hlog.eventually (eventually_ge_atTop (2 : ℝ)),
      hlog.eventually hsm, hlog.eventually hkrp] with N hN3 hL2 h1 hpow_le
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hlam_le : lam0 B N ≤ (Real.log (N : ℝ)) ^ (θ k) := by
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ B + 1)
      rw [← mul_assoc, mul_one_div_cancel (by positivity : (B + 1 : ℝ) ≠ 0), one_mul] at hmul
      unfold lam0; nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (N : ℝ))]
    have hcap : (Real.exp (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N)) ^ k ≤ (N : ℝ) := by
      rw [← Real.exp_nat_mul]
      calc Real.exp ((k : ℝ) * (((2 : ℕ) ^ (Bk θ B N k) : ℝ) * lam0 B N))
          ≤ Real.exp ((k : ℝ) * (Real.log (N : ℝ)) ^ (θ k)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (two_pow_Bk_mul_lam0_le hk (by linarith) (by linarith) hlam_le) (Nat.cast_nonneg k))
        _ ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr hpow_le
        _ = (N : ℝ) := Real.exp_log (by exact_mod_cast show 0 < N by omega)
    exact ⟨hN3, hL2, hlam_le, hcap⟩
  obtain ⟨N_vl, hVl⟩ := vLower_of_mertens zeroFree_half (θ k) hθ0 hθ12
  obtain ⟨N_aux, hAux⟩ := eventually_atTop.mp (hscales.and ((hKdom K₁ hK₁).and (hKdom ((2 : ℝ) ^ (r - k) * K₂) (by positivity))))
  refine ⟨max (max (max N_t1 N_t2) (max N_m1 N_m2)) (max (max N_vm N_ch) (max N_aux N_vl)), fun N hN => ?_⟩
  have hNt1 : N_t1 ≤ N := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN
  have hNt2 : N_t2 ≤ N := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN
  have hNm1 : N_m1 ≤ N := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN
  have hNm2 : N_m2 ≤ N := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN
  have hNvm : N_vm ≤ N := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
  have hNch : N_ch ≤ N := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
  have hNaux : N_aux ≤ N := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hNvl : N_vl ≤ N := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  obtain ⟨⟨hN3, hL2, hlam_le, hcap⟩, hdom1, hdom2⟩ := hAux N hNaux
  have hL1 : 1 < Real.log (N : ℝ) := by linarith
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hVpos_of : ∀ (J : Finset ℕ) (hJ : J ∈ chainsBlk θ B N k) (c : ℕ → ℂ),
      FcJ B η N J c = fun v => (KcThm26.Vmass N k (lamOfChain B N k J (chain_mem_info hJ).2.1) : ℂ) *
        (if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N then
          KcThm26.MinRed.fixedKDivisorWeight N k (lamOfChain B N k J (chain_mem_info hJ).2.1) c (N - v) else 0) := by
    intro J hJ c
    set lamJ := lamOfChain B N k J (chain_mem_info hJ).2.1
    have hval := lamOfChain_valid hk hL1 (by linarith) hlam_le hJ
    have h2lam : 2 * Real.log (Real.log (N : ℝ)) ≤ lamJ 1 :=
      (mul_le_mul_of_nonneg_right hB2 (Real.log_pos hL1).le).trans hval.1
    have hVi := hVl N hNvl k lamJ ⟨h2lam, hval.2.1, hval.2.2⟩
    have hVpos : 0 < KcThm26.Vmass N k lamJ := by
      unfold KcThm26.Vmass
      exact Finset.prod_pos fun m _ => lt_of_lt_of_le (by norm_num) (hVi m)
    funext v; unfold FcJ KcThm26.MinRed.fixedKDivisorWeight
    split_ifs
    · have hfilt_eq : (AJBlk B N J).filter (fun a => a ∣ N - v) =
          (Finset.Icc 1 N).filter (fun a => KcThm26.InA N k lamJ a ∧ a ∣ N - v) := by
        ext a; simp only [Finset.mem_filter]
        have hiff := inA_lamOfChain_iff_AJBlk hk hL1 (by linarith) hcap hJ a
        tauto
      rw [hfilt_eq, ← mul_assoc]
      have hVc : (KcThm26.Vmass N k lamJ : ℂ) ≠ 0 := by exact_mod_cast hVpos.ne'
      rw [mul_one_div_cancel hVc, one_mul]
    · simp
  have hper1 : ∀ J ∈ chainsBlk θ B N k,
      ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ1 θ B ζ δd r N k J))‖ ≤
        K₁ * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + gapK k (θ k) / 8)) := by
    intro J hJ
    set lamJ := lamOfChain B N k J (chain_mem_info hJ).2.1
    have hval := lamOfChain_valid hk hL1 (by linarith) hlam_le hJ
    have hB0lam : B₀ * Real.log (Real.log (N : ℝ)) ≤ lamJ 1 :=
      (mul_le_mul_of_nonneg_right hB₀B (Real.log_pos hL1).le).trans hval.1
    have hcopA : ∀ a ∈ Finset.Icc 1 N, KcThm26.InA N k lamJ a → Nat.Coprime a N := fun a haI haA =>
      AJBlk_coprime ((inA_lamOfChain_iff_AJBlk hk hL1 (by linarith) hcap hJ a).mp ⟨haI, haA⟩)
    have hbound := hT1 N hNt1 lamJ hB0lam hval.2.1 hval.2.2 hcopA (cJ1 θ B ζ δd r N k J)
      cJ1_norm_le_one cJ1_eq_zero_of_not_coprime (hM1 N hNm1 J)
    have hVle := hVm N hNvm J hJ
    have hVnn : 0 ≤ KcThm26.Vmass N k lamJ := Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [hVpos_of J hJ _, T3_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hVnn]
    calc KcThm26.Vmass N k lamJ * ‖_‖ ≤ 1 * (K₁ * (N : ℝ) * Real.log (N : ℝ) ^ (-((E / 2 + (1 - η₀) / 2 - θ k - η₀) - 2))) :=
          mul_le_mul hVle hbound (norm_nonneg _) zero_le_one
      _ ≤ K₁ * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + gapK k (θ k) / 8)) := by
          rw [one_mul]; refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1.le ?_) (by positivity)
          dsimp only [E, η₀]; linarith [hExp1]
  have hper2 : ∀ J ∈ chainsBlk θ B N k,
      ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ2 θ B ζ δd r N k J))‖ ≤
        ((2 : ℝ) ^ (r - k) * K₂) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + gapK k (θ k) / 8)) := by
    intro J hJ
    set lamJ := lamOfChain B N k J (chain_mem_info hJ).2.1
    have hval := lamOfChain_valid hk hL1 (by linarith) hlam_le hJ
    have hB0lam : B₀ * Real.log (Real.log (N : ℝ)) ≤ lamJ 1 :=
      (mul_le_mul_of_nonneg_right hB₀B (Real.log_pos hL1).le).trans hval.1
    have hcopA : ∀ a ∈ Finset.Icc 1 N, KcThm26.InA N k lamJ a → Nat.Coprime a N := fun a haI haA =>
      AJBlk_coprime ((inA_lamOfChain_iff_AJBlk hk hL1 (by linarith) hcap hJ a).mp ⟨haI, haA⟩)
    have hbound := hT2 N hNt2 lamJ hB0lam hval.2.1 hval.2.2 hcopA (cJ2Scaled θ B ζ δd r N k J)
      (cJ2Scaled_norm_le_one (by omega)) cJ2Scaled_eq_zero_of_not_coprime (hM2 N hNm2 J)
    have hVle := hVm N hNvm J hJ
    have hVnn : 0 ≤ KcThm26.Vmass N k lamJ := Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hsc_c : cJ2 θ B ζ δd r N k J = fun m => (((2 * Real.log (N : ℝ)) ^ (r - k) : ℝ) : ℂ) * cJ2Scaled θ B ζ δd r N k J m := by
      funext m; unfold cJ2Scaled
      have hne : (((2 * Real.log (N : ℝ)) ^ (r - k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (2 * Real.log (N : ℝ)) ^ (r - k)).ne'
      rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
    have hFc_sc : FcJ B η N J (cJ2 θ B ζ δd r N k J) = fun v =>
        (((2 * Real.log (N : ℝ)) ^ (r - k) : ℝ) : ℂ) * FcJ B η N J (cJ2Scaled θ B ζ δd r N k J) v := by
      funext v; unfold FcJ; split_ifs
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => congrFun hsc_c ((N - v) / a)
      · simp
    rw [hFc_sc, T3_const_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.log (N : ℝ)) ^ (r - k)),
      hVpos_of J hJ _, T3_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hVnn]
    have hExp2' := hExp2 ((r - k : ℕ) : ℝ) (Nat.cast_nonneg _)
    set T2sc := KcSieveInterior.T3 ζ N (fun v =>
      if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N then
        KcThm26.MinRed.fixedKDivisorWeight N k lamJ (cJ2Scaled θ B ζ δd r N k J) (N - v) else 0)
    have hstep1 : KcThm26.Vmass N k lamJ * ‖T2sc‖ ≤ K₂ * (N : ℝ) *
        Real.log (N : ℝ) ^ (-(((r - k : ℕ) : ℝ) + 1 / 2 + gapK k (θ k) / 8)) := by
      calc KcThm26.Vmass N k lamJ * ‖T2sc‖
          ≤ 1 * (K₂ * (N : ℝ) * Real.log (N : ℝ) ^ (-((E / 2 + (2 * ((r - k : ℕ) : ℝ) - η₀) / 2 - θ k - η₀) - 2))) :=
            mul_le_mul hVle hbound (norm_nonneg _) zero_le_one
        _ ≤ K₂ * (N : ℝ) * Real.log (N : ℝ) ^ (-(((r - k : ℕ) : ℝ) + 1 / 2 + gapK k (θ k) / 8)) := by
            rw [one_mul]; refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1.le ?_) (by positivity)
            dsimp only [E, η₀]; linarith [hExp2']
    have hLcancel : Real.log (N : ℝ) ^ (r - k) * Real.log (N : ℝ) ^ (-(((r - k : ℕ) : ℝ) + 1 / 2 + gapK k (θ k) / 8)) =
        Real.log (N : ℝ) ^ (-(1 / 2 + gapK k (θ k) / 8)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hL0]; congr 1; ring
    calc (2 * Real.log (N : ℝ)) ^ (r - k) * (KcThm26.Vmass N k lamJ * ‖T2sc‖)
        ≤ (2 * Real.log (N : ℝ)) ^ (r - k) * (K₂ * (N : ℝ) * Real.log (N : ℝ) ^ (-(((r - k : ℕ) : ℝ) + 1 / 2 + gapK k (θ k) / 8))) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = ((2 : ℝ) ^ (r - k) * K₂) * (N : ℝ) * (Real.log (N : ℝ) ^ (r - k) * Real.log (N : ℝ) ^ (-(((r - k : ℕ) : ℝ) + 1 / 2 + gapK k (θ k) / 8))) := by
          rw [mul_pow]; ring
      _ = _ := by rw [hLcancel]
  have hpow_combine1 : Real.log (N : ℝ) ^ (gapK k (θ k) / 16) * Real.log (N : ℝ) ^ (-(1 + gapK k (θ k) / 8)) =
      Real.log (N : ℝ) ^ (-(1 + gapK k (θ k) / 16)) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  have hpow_combine2 : Real.log (N : ℝ) ^ (gapK k (θ k) / 16) * Real.log (N : ℝ) ^ (-(1 / 2 + gapK k (θ k) / 8)) =
      Real.log (N : ℝ) ^ (-(1 / 2 + gapK k (θ k) / 16)) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  constructor
  · calc ∑ J ∈ chainsBlk θ B N k, ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ1 θ B ζ δd r N k J))‖
        ≤ ∑ _J ∈ chainsBlk θ B N k, K₁ * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + gapK k (θ k) / 8)) := Finset.sum_le_sum hper1
      _ = ((chainsBlk θ B N k).card : ℝ) * K₁ * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + gapK k (θ k) / 8)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((2 * Real.log (Real.log (N : ℝ))) ^ k * K₁) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + gapK k (θ k) / 8)) := by
          have := hCh N hNch
          gcongr
      _ ≤ Real.log (N : ℝ) ^ (gapK k (θ k) / 16) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + gapK k (θ k) / 8)) := by gcongr
      _ = (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + gapK k (θ k) / 16)) := by rw [← hpow_combine1]; ring
  · calc ∑ J ∈ chainsBlk θ B N k, ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ2 θ B ζ δd r N k J))‖
        ≤ ∑ _J ∈ chainsBlk θ B N k, ((2 : ℝ) ^ (r - k) * K₂) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + gapK k (θ k) / 8)) :=
          Finset.sum_le_sum hper2
      _ = ((chainsBlk θ B N k).card : ℝ) * ((2 : ℝ) ^ (r - k) * K₂) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + gapK k (θ k) / 8)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((2 * Real.log (Real.log (N : ℝ))) ^ k * ((2 : ℝ) ^ (r - k) * K₂)) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + gapK k (θ k) / 8)) := by
          have := hCh N hNch
          gcongr
      _ ≤ Real.log (N : ℝ) ^ (gapK k (θ k) / 16) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + gapK k (θ k) / 8)) := by gcongr
      _ = (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + gapK k (θ k) / 16)) := by rw [← hpow_combine2]; ring

end

end KcOmegaBH
