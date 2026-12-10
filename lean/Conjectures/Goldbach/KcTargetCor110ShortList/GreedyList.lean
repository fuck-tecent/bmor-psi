import Conjectures.Goldbach.KcTargetLem105MertensShort
import Conjectures.Goldbach.KcTargetCor110ShortList.SubsetPerron

/-! Greedy construction of a short coprime list `Ls` covering all even `N ∈ [X, 2X]`.
Multiplier intervals `QX X i` sit inside `2 * (log X)^(7^i * Bmark) < p ≤ (log X)^(2 * 7^i * Bmark)`,
guaranteeing containment in `KcThm26.markSet N 7 markLam i` for every `N ∈ [X, 2X]` with `p ∤ N`. -/

noncomputable section

namespace GoldbachCor110

open Finset Filter Asymptotics
open scoped Classical

def Bmark : ℝ := 91105 / 4

def expMark (i : Fin 7) : ℝ := (7 : ℝ) ^ (i : ℕ) * Bmark

def Bfinal : ℝ := 91105 / 2

lemma Bfinal_ge_two : (2 : ℝ) ≤ Bfinal := by
  norm_num [Bfinal]

lemma expMark_ge_Bmark (i : Fin 7) : Bmark ≤ expMark i := by
  unfold expMark Bmark
  have hpow : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) := one_le_pow₀ (by norm_num)
  nlinarith

lemma expMark_le_top (i : Fin 7) : expMark i ≤ (7 : ℝ) ^ 6 * Bmark := by
  unfold expMark Bmark
  have hi : (i : ℕ) ≤ 6 := Nat.le_of_lt_succ i.isLt
  have hpow : (7 : ℝ) ^ (i : ℕ) ≤ (7 : ℝ) ^ 6 := pow_le_pow_right₀ (by norm_num) hi
  nlinarith

lemma expMark_step {i j : Fin 7} (hij : (i : ℕ) < (j : ℕ)) :
    2 * expMark i < expMark j := by
  unfold expMark Bmark
  have hj : (i : ℕ) + 1 ≤ (j : ℕ) := hij
  have hpow : (7 : ℝ) ^ ((i : ℕ) + 1) ≤ (7 : ℝ) ^ (j : ℕ) :=
    pow_le_pow_right₀ (by norm_num) hj
  rw [pow_succ] at hpow
  nlinarith [show (0 : ℝ) < (7 : ℝ) ^ (i : ℕ) from pow_pos (by norm_num) _]

lemma two_mul_sum_expMark_eq :
    (∑ i : Fin 7, 2 * expMark i) = Bfinal * ((7 : ℝ) ^ (7 : ℝ) - 1) / 6 := by
  have h7 : (7 : ℝ) ^ (7 : ℝ) = ((7 : ℝ) ^ (7 : ℕ)) := Real.rpow_natCast 7 7
  rw [h7]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, expMark, Bmark, Bfinal]
  norm_num

lemma two_mul_sum_expMark_le :
    (∑ i : Fin 7, 2 * expMark i) ≤ (6300000000 : ℝ) := by
  rw [two_mul_sum_expMark_eq]
  have h7 : (7 : ℝ) ^ (7 : ℝ) = ((7 : ℝ) ^ (7 : ℕ)) := Real.rpow_natCast 7 7
  rw [h7, Bfinal]
  norm_num

def QX (X : ℝ) (i : Fin 7) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter (fun p =>
    p.Prime ∧ 2 * (Real.log X) ^ expMark i < (p : ℝ) ∧ (p : ℝ) ≤ (Real.log X) ^ (2 * expMark i))

def AX (X : ℝ) : Finset ℕ :=
  (Fintype.piFinset (QX X)).image (fun f => ∏ i : Fin 7, f i)

lemma QX_prime {X : ℝ} {i : Fin 7} {p : ℕ} (hp : p ∈ QX X i) : p.Prime :=
  (Finset.mem_filter.mp hp).2.1

lemma QX_disjoint {X : ℝ} (hL : 2 ≤ Real.log X) {i j : Fin 7} (hij : i ≠ j) :
    Disjoint (QX X i) (QX X j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have hpi' := (Finset.mem_filter.mp hpi).2
  have hpj' := (Finset.mem_filter.mp hpj).2
  have hL1 : 1 < Real.log X := by linarith
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hexp := Real.rpow_lt_rpow_of_exponent_lt hL1 (expMark_step hlt)
    have hlo : (Real.log X) ^ expMark j < 2 * (Real.log X) ^ expMark j := by
      have hp0 : 0 < (Real.log X) ^ expMark j := Real.rpow_pos_of_pos (by linarith) _
      linarith
    linarith [hpi'.2.2, hpj'.2.1, hexp, hlo]
  · have hexp := Real.rpow_lt_rpow_of_exponent_lt hL1 (expMark_step hgt)
    have hlo : (Real.log X) ^ expMark i < 2 * (Real.log X) ^ expMark i := by
      have hp0 : 0 < (Real.log X) ^ expMark i := Real.rpow_pos_of_pos (by linarith) _
      linarith
    linarith [hpj'.2.2, hpi'.2.1, hexp, hlo]

private lemma piFinset_injOn {P : Fin 7 → Finset ℕ}
    (hpr : ∀ i p, p ∈ P i → p.Prime)
    (hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j)) :
    Set.InjOn (fun f : Fin 7 → ℕ => ∏ i : Fin 7, f i) ↑(Fintype.piFinset P) := by
  intro f hf g hg heq
  have hfP : ∀ i, f i ∈ P i := fun i => Fintype.mem_piFinset.mp hf i
  have hgP : ∀ i, g i ∈ P i := fun i => Fintype.mem_piFinset.mp hg i
  have hinj_f : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h1 := hfP i
    rw [hij] at h1
    exact Finset.disjoint_left.mp (hdis i j hne) h1 (hfP j)
  have hinj_g : Function.Injective g := by
    intro i j hij
    by_contra hne
    have h1 := hgP i
    rw [hij] at h1
    exact Finset.disjoint_left.mp (hdis i j hne) h1 (hgP j)
  have hp_f : ∀ p ∈ Finset.univ.image f, p.Prime := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact hpr i (f i) (hfP i)
  have hp_g : ∀ p ∈ Finset.univ.image g, p.Prime := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact hpr i (g i) (hgP i)
  have hpf_eq : (∏ i : Fin 7, f i).primeFactors = Finset.univ.image f := by
    rw [show (∏ i : Fin 7, f i) = ∏ p ∈ Finset.univ.image f, p from
      (Finset.prod_image (f := id) (fun x _ y _ h => hinj_f h)).symm]
    exact Nat.primeFactors_prod hp_f
  have hpg_eq : (∏ i : Fin 7, g i).primeFactors = Finset.univ.image g := by
    rw [show (∏ i : Fin 7, g i) = ∏ p ∈ Finset.univ.image g, p from
      (Finset.prod_image (f := id) (fun x _ y _ h => hinj_g h)).symm]
    exact Nat.primeFactors_prod hp_g
  have hset : Finset.univ.image f = Finset.univ.image g := by
    change ∏ i : Fin 7, f i = ∏ i : Fin 7, g i at heq
    rw [← hpf_eq, heq, hpg_eq]
  funext i
  have hmem : f i ∈ Finset.univ.image g := hset ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
  have hij : j = i := by
    by_contra hne
    have h1 := hgP j
    rw [hj] at h1
    exact Finset.disjoint_left.mp (hdis j i hne) h1 (hfP i)
  rw [← hj, hij]

private lemma piFinset_sum_prod (P : Fin 7 → Finset ℕ) (g : Fin 7 → ℕ → ℝ) :
    (∑ f ∈ Fintype.piFinset P, ∏ i : Fin 7, g i (f i)) =
      ∏ i : Fin 7, ∑ x ∈ P i, g i x := by
  rw [Finset.prod_sum]
  refine Finset.sum_nbij' (fun f a _ => f a) (fun p i => p i (Finset.mem_univ i)) ?_ ?_ ?_ ?_ ?_
  · intro f hf; exact Finset.mem_pi.mpr fun a _ => Fintype.mem_piFinset.mp hf a
  · intro p hp; exact Fintype.mem_piFinset.mpr fun i => Finset.mem_pi.mp hp i _
  · intro _ _; rfl
  · intro _ _; funext _ _; rfl
  · intro _ _; simp

private lemma prod_primeFactors_mem {P : Fin 7 → Finset ℕ}
    (hpr : ∀ i p, p ∈ P i → p.Prime)
    (hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    {f : Fin 7 → ℕ} (hf : ∀ i, f i ∈ P i) :
    Squarefree (∏ i : Fin 7, f i) ∧
    (∏ i : Fin 7, f i).primeFactors = Finset.univ.image f ∧
    (∏ i : Fin 7, f i).primeFactors.card = 7 ∧
    Function.Injective f := by
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h1 := hf i
    rw [hij] at h1
    exact Finset.disjoint_left.mp (hdis i j hne) h1 (hf j)
  have hp : ∀ p ∈ Finset.univ.image f, p.Prime := by
    intro p hp'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
    exact hpr i (f i) (hf i)
  have hprodeq : (∏ i : Fin 7, f i) = ∏ p ∈ Finset.univ.image f, p :=
    (Finset.prod_image (f := id) (fun x _ y _ h => hinj h)).symm
  have hsq : Squarefree (∏ i : Fin 7, f i) := by
    rw [hprodeq]
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_
      (fun p hp' => (hp p hp').prime.irreducible.squarefree)
    intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp a ha) (hp b hb)).mpr hab)
  have hpf : (∏ i : Fin 7, f i).primeFactors = Finset.univ.image f := by
    rw [hprodeq]
    exact Nat.primeFactors_prod hp
  have hcard : (∏ i : Fin 7, f i).primeFactors.card = 7 := by
    rw [hpf, Finset.card_image_of_injective _ hinj]
    simp
  exact ⟨hsq, hpf, hcard, hinj⟩

lemma QX_sub_markSet {X : ℝ} (hX : 4 ≤ X) (hLbig : 2 * ((7 : ℝ) ^ 6 * Bmark) ≤ Real.log X)
    {N : ℕ} (hXN : X ≤ (N : ℝ)) (hNX : (N : ℝ) ≤ 2 * X) {i : Fin 7} {p : ℕ}
    (hp : p ∈ QX X i) (hndvd : ¬ p ∣ N) :
    p ∈ KcThm26.markSet N 7 (markLam N) i := by
  have hpf := Finset.mem_filter.mp hp
  have hIcc := Finset.mem_Icc.mp hpf.1
  have hprime : p.Prime := hpf.2.1
  have hlo : 2 * (Real.log X) ^ expMark i < (p : ℝ) := hpf.2.2.1
  have hhi : (p : ℝ) ≤ (Real.log X) ^ (2 * expMark i) := hpf.2.2.2
  have hNpos : (0 : ℝ) < N := by linarith
  have hXpos : 0 < X := by linarith
  have hp_le_X : (p : ℝ) ≤ X := le_trans (by exact_mod_cast hIcc.2) (Nat.floor_le hXpos.le)
  have hp_le_N : p ≤ N := by exact_mod_cast (hp_le_X.trans hXN)
  have hLpos : 0 < Real.log X := by
    have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have h1 := (Real.lt_log_iff_exp_lt hXpos).mpr (by linarith)
    linarith
  have hLN : Real.log X ≤ Real.log (N : ℝ) := Real.log_le_log hXpos hXN
  have hLNpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hLpos hLN
  have hexp_mark : Real.exp (markLam N ((i : ℕ) + 1)) =
      (Real.log (N : ℝ)) ^ expMark i := by
    unfold markLam expMark Bmark
    simp only [Nat.add_sub_cancel]
    rw [Real.rpow_def_of_pos hLNpos]
    congr 1
    ring
  have hexp_mark2 : Real.exp (2 * markLam N ((i : ℕ) + 1)) =
      (Real.log (N : ℝ)) ^ (2 * expMark i) := by
    rw [show 2 * markLam N ((i : ℕ) + 1) =
        markLam N ((i : ℕ) + 1) + markLam N ((i : ℕ) + 1) by ring,
      Real.exp_add, hexp_mark, ← Real.rpow_add hLNpos, two_mul]
  have hratio : (Real.log (N : ℝ)) ^ expMark i ≤ 2 * (Real.log X) ^ expMark i := by
    have hlog2X : Real.log (N : ℝ) ≤ Real.log X * (1 + 1 / Real.log X) := by
      have h1 := Real.log_le_log hNpos hNX
      rw [Real.log_mul (by norm_num) hXpos.ne'] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      calc Real.log (N : ℝ) ≤ Real.log 2 + Real.log X := h1
        _ ≤ 1 + Real.log X := by linarith
        _ = Real.log X * (1 + 1 / Real.log X) := by field_simp; ring
    have hexp_i : 0 ≤ expMark i := by unfold expMark Bmark; positivity
    have h1 := Real.rpow_le_rpow hLNpos.le hlog2X hexp_i
    rw [Real.mul_rpow hLpos.le (by positivity)] at h1
    have h2 : (1 + 1 / Real.log X) ^ expMark i ≤ 2 := by
      have hstep : 1 + 1 / Real.log X ≤ Real.exp (1 / Real.log X) := by
        linarith [Real.add_one_le_exp (1 / Real.log X)]
      have h3 : (1 + 1 / Real.log X) ^ expMark i ≤ (Real.exp (1 / Real.log X)) ^ expMark i :=
        Real.rpow_le_rpow (by positivity) hstep hexp_i
      have h4 : (Real.exp (1 / Real.log X)) ^ expMark i = Real.exp (expMark i / Real.log X) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1; ring
      have hhalf : expMark i / Real.log X ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hLpos (by norm_num)]
        have := expMark_le_top i
        linarith
      have hexphalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact h3.trans (h4 ▸ (Real.exp_le_exp.mpr hhalf).trans hexphalf)
    have hLxpos : 0 ≤ (Real.log X) ^ expMark i := Real.rpow_nonneg hLpos.le _
    calc (Real.log (N : ℝ)) ^ expMark i
        ≤ (Real.log X) ^ expMark i * (1 + 1 / Real.log X) ^ expMark i := h1
      _ ≤ (Real.log X) ^ expMark i * 2 := mul_le_mul_of_nonneg_left h2 hLxpos
      _ = 2 * (Real.log X) ^ expMark i := by ring
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hIcc.1, hp_le_N⟩, hprime, hndvd, ?_, ?_⟩
  · rw [hexp_mark]
    exact lt_of_le_of_lt hratio hlo
  · rw [hexp_mark2]
    refine hhi.trans (Real.rpow_le_rpow hLpos.le hLN ?_)
    unfold expMark Bmark; positivity

lemma AX_props {X : ℝ} (hX : 4 ≤ X) (hLbig : 2 * ((7 : ℝ) ^ 6 * Bmark) ≤ Real.log X)
    (hLpowX : (Real.log X) ^ (6300000000 : ℝ) ≤ X) {a : ℕ} (ha : a ∈ AX X) :
    (∃ r : Fin 7 → ℕ, (∀ i : Fin 7, (r i).Prime) ∧ Function.Injective r ∧ a = ∏ i : Fin 7, r i) ∧
    (a : ℝ) ≤ (Real.log X) ^ (Bfinal * ((7 : ℝ) ^ (7 : ℝ) - 1) / 6) ∧
    (a : ℝ) ≤ 2 * (Real.log X) ^ (Bfinal * ((7 : ℝ) ^ (7 : ℝ) - 1) / 6) ∧
    (1 ≤ a ∧ (a : ℝ) ≤ X) ∧
    ∀ {N : ℕ}, X ≤ (N : ℝ) → (N : ℝ) ≤ 2 * X → a.Coprime N →
      (1 ≤ a ∧ a ≤ N) ∧ KcThm26.InA N 7 (markLam N) a := by
  obtain ⟨f, hfmem, rfl⟩ := Finset.mem_image.mp ha
  have hf : ∀ i, f i ∈ QX X i := fun i => Fintype.mem_piFinset.mp hfmem i
  have hL2 : 2 ≤ Real.log X := by
    have : 2 ≤ 2 * ((7 : ℝ) ^ 6 * Bmark) := by norm_num [Bmark]
    linarith
  have hL1 : 1 ≤ Real.log X := by linarith
  have hLpos : 0 < Real.log X := by linarith
  have ⟨hsq, hpf, hcard, hinj⟩ := prod_primeFactors_mem
    (fun i p hp => QX_prime hp) (fun _ _ hij => QX_disjoint hL2 hij) hf
  have hbound_exp : ((∏ i : Fin 7, f i : ℕ) : ℝ) ≤
      (Real.log X) ^ (Bfinal * ((7 : ℝ) ^ (7 : ℝ) - 1) / 6) := by
    rw [Nat.cast_prod]
    calc (∏ i : Fin 7, (f i : ℝ))
        ≤ ∏ i : Fin 7, (Real.log X) ^ (2 * expMark i) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => (Finset.mem_filter.mp (hf i)).2.2.2)
      _ = (Real.log X) ^ (∑ i : Fin 7, 2 * expMark i) := by
          rw [← Real.rpow_sum_of_pos hLpos]
      _ = (Real.log X) ^ (Bfinal * ((7 : ℝ) ^ (7 : ℝ) - 1) / 6) := by
          rw [two_mul_sum_expMark_eq]
  have hbound_2 : ((∏ i : Fin 7, f i : ℕ) : ℝ) ≤
      2 * (Real.log X) ^ (Bfinal * ((7 : ℝ) ^ (7 : ℝ) - 1) / 6) := by
    have hnn : 0 ≤ (Real.log X) ^ (Bfinal * ((7 : ℝ) ^ (7 : ℝ) - 1) / 6) := by positivity
    linarith
  have hbound_X : ((∏ i : Fin 7, f i : ℕ) : ℝ) ≤ X := by
    refine hbound_exp.trans ?_
    have hexp_le : Bfinal * ((7 : ℝ) ^ (7 : ℝ) - 1) / 6 ≤ (6300000000 : ℝ) := by
      rw [← two_mul_sum_expMark_eq]; exact two_mul_sum_expMark_le
    exact (Real.rpow_le_rpow_of_exponent_le hL1 hexp_le).trans hLpowX
  have ha1 : 1 ≤ ∏ i : Fin 7, f i :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (QX_prime (hf i)).ne_zero)
  refine ⟨⟨f, fun i => QX_prime (hf i), hinj, rfl⟩, hbound_exp, hbound_2, ⟨ha1, hbound_X⟩, ?_⟩
  intro N hXN hNX hcop
  have haN : ∏ i : Fin 7, f i ≤ N := by exact_mod_cast (hbound_X.trans hXN)
  refine ⟨⟨ha1, haN⟩, hsq, hcard, ?_⟩
  intro i
  have hsub : (Finset.univ.image f).filter
      (fun ℓ => ℓ ∈ KcThm26.markSet N 7 (markLam N) i) = {f i} := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hmark⟩
      by_cases hij : j = i
      · rw [hij]
      · exfalso
        have hf_ndvd : ¬ f j ∣ N := fun hd =>
          (QX_prime (hf j)).not_dvd_one
            (hcop.symm ▸ Nat.dvd_gcd hd (Finset.dvd_prod_of_mem f (Finset.mem_univ j)))
        have hmark_j := QX_sub_markSet hX hLbig hXN hNX (hf j) hf_ndvd
        have hmem_i := Finset.mem_filter.mp hmark
        have hmem_j := Finset.mem_filter.mp hmark_j
        have hL2N : 2 ≤ Real.log (N : ℝ) := hL2.trans (Real.log_le_log (by linarith) hXN)
        have hL1N : 1 < Real.log (N : ℝ) := by linarith
        have hLNpos : 0 < Real.log (N : ℝ) := by linarith
        have hlam_eq (k : Fin 7) : Real.exp (markLam N ((k : ℕ) + 1)) =
            (Real.log (N : ℝ)) ^ expMark k := by
          unfold markLam expMark Bmark
          simp only [Nat.add_sub_cancel]
          rw [Real.rpow_def_of_pos hLNpos]; congr 1; ring
        have hlam2_eq (k : Fin 7) : Real.exp (2 * markLam N ((k : ℕ) + 1)) =
            (Real.log (N : ℝ)) ^ (2 * expMark k) := by
          rw [show 2 * markLam N ((k : ℕ) + 1) =
            markLam N ((k : ℕ) + 1) + markLam N ((k : ℕ) + 1) by ring,
            Real.exp_add, hlam_eq k, ← Real.rpow_add hLNpos, two_mul]
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have hexp := Real.rpow_lt_rpow_of_exponent_lt hL1N (expMark_step hlt)
          have h1 := hmem_j.2.2.2.2
          have h2 := hmem_i.2.2.2.1
          rw [hlam2_eq j] at h1
          rw [hlam_eq i] at h2
          linarith
        · have hexp := Real.rpow_lt_rpow_of_exponent_lt hL1N (expMark_step hgt)
          have h1 := hmem_i.2.2.2.2
          have h2 := hmem_j.2.2.2.1
          rw [hlam2_eq i] at h1
          rw [hlam_eq j] at h2
          linarith
    · rintro rfl
      refine ⟨⟨i, rfl⟩, ?_⟩
      have hf_ndvd : ¬ f i ∣ N := fun hd =>
        (QX_prime (hf i)).not_dvd_one
          (hcop.symm ▸ Nat.dvd_gcd hd (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))
      exact QX_sub_markSet hX hLbig hXN hNX (hf i) hf_ndvd
  rw [hpf, hsub, Finset.card_singleton]

private lemma prime_short_tail_upper {y : ℝ} (hy3 : 3 ≤ y) (hθ : Chebyshev.theta (2 * y) ≤ 4 * y) :
    ∑ p ∈ (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤
      4 / Real.log y := by
  have hy0 : 0 < y := by linarith
  have hlog_y : 1 ≤ Real.log y := by
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hy0).mpr (he3.trans hy3)
  have hlog_y_pos : 0 < Real.log y := by linarith
  have hsub : (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ)) ⊆
      (Finset.Ioc 0 ⌊2 * y⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hIcc, hpr, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hIcc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hp2⟩, hpr⟩
  have hsum_log :
      (∑ p ∈ (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)) ≤
      (∑ p ∈ (Finset.Ioc 0 ⌊2 * y⌋₊).filter Nat.Prime, Real.log (p : ℝ)) / (y * Real.log y) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    calc ∑ p ∈ (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ)),
            Real.log (p : ℝ) * (y * Real.log y)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hyp : y < (p : ℝ) := (Finset.mem_filter.mp hp).2.2
          have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
          have hlogp : Real.log y ≤ Real.log (p : ℝ) := Real.log_le_log hy0 hyp.le
          have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlog_y_pos hlogp
          rw [← div_eq_mul_inv (Real.log (p : ℝ)), div_le_div_iff₀ hp0 (mul_pos hy0 hlog_y_pos), one_mul]
          rw [mul_comm (Real.log (p : ℝ)) (p : ℝ)]
          exact mul_le_mul hyp.le hlogp hlog_y_pos.le hp0.le
      _ ≤ ∑ p ∈ (Finset.Ioc 0 ⌊2 * y⌋₊).filter Nat.Prime, Real.log (p : ℝ) * (y * Real.log y)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
          intro p hp _
          exact mul_nonneg (Real.log_natCast_nonneg p) (by positivity)
  have hθeq : ∑ p ∈ (Finset.Ioc 0 ⌊2 * y⌋₊).filter Nat.Prime, Real.log (p : ℝ) = Chebyshev.theta (2 * y) := by
    rfl
  rw [hθeq] at hsum_log
  refine hsum_log.trans ?_
  calc Chebyshev.theta (2 * y) / (y * Real.log y)
      ≤ (4 * y) / (y * Real.log y) := by gcongr
    _ = 4 / Real.log y := by field_simp

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    (s₁ s₂ : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s₁ ∪ s₂, f x) ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have hinter : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith [Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)]

lemma QX_mass_bounds (β₀ : ℝ) (hβ₀ : β₀ < 1)
    (hLf : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) :
    ∃ X₁ : ℝ, 4 ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X →
      2 * ((7 : ℝ) ^ 6 * Bmark) ≤ Real.log X ∧
      (Real.log X) ^ (6300000000 : ℝ) ≤ X ∧
      (∀ i : Fin 7, ∑ p ∈ QX X i, (1 : ℝ) / (p : ℝ) ≤ 1) ∧
      (∀ i : Fin 7, ∀ U : Finset ℕ, (U.card : ℝ) ≤ 40 * Real.log X →
        (1 : ℝ) / 2 ≤ ∑ p ∈ QX X i \ U, (1 : ℝ) / (p : ℝ)) := by
  obtain ⟨CM, hCM, hM⟩ := Conjectures.Goldbach.KcTargetLem105MertensShort β₀ hβ₀ hLf
  let e : ℝ := max ((1 + β₀) / 2) (5 / 6) - 1
  have he_neg : e < 0 := by
    have : max ((1 + β₀) / 2) (5 / 6) < 1 := max_lt (by linarith) (by norm_num)
    linarith
  have hme_pos : 0 < -e := by linarith
  have h_err_y : ∀ᶠ y : ℝ in atTop, CM * y ^ e * (Real.log y) ^ 2 ≤ 1 / 100 := by
    have hO := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hme_pos).bound (show 0 < 1 / (100 * CM) by positivity)
    filter_upwards [hO, eventually_ge_atTop (1 : ℝ)] with y hy hy1
    have hy0 : 0 < y := by linarith
    have hlognn : 0 ≤ Real.log y := Real.log_nonneg hy1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlognn _),
      abs_of_nonneg (Real.rpow_nonneg hy0.le _)] at hy
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hy
    have hpow : y ^ e * y ^ (-e) = 1 := by
      rw [← Real.rpow_add hy0, add_neg_cancel, Real.rpow_zero]
    calc CM * y ^ e * (Real.log y) ^ 2
        ≤ CM * y ^ e * (1 / (100 * CM) * y ^ (-e)) := by gcongr
      _ = (1 / 100) * (y ^ e * y ^ (-e)) := by field_simp
      _ = 1 / 100 := by rw [hpow, mul_one]
  have h_θ_y : ∀ᶠ t : ℝ in atTop, Chebyshev.theta t ≤ 2 * t := by
    have ht := Chebyshev.tendsto_theta_div_atTop.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
    filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with t ht1 htpos
    exact (div_le_iff₀ (by linarith : 0 < t)).mp ht1.le
  have h_y : ∀ᶠ y : ℝ in atTop, 3 ≤ y ∧ Chebyshev.theta (2 * y) ≤ 4 * y ∧
      4 / Real.log y ≤ 1 / 100 ∧ CM * y ^ e * (Real.log y) ^ 2 ≤ 1 / 100 := by
    have hθ2 := (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).eventually h_θ_y
    have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (400 : ℝ)
    filter_upwards [eventually_ge_atTop (3 : ℝ), hθ2, hlog, h_err_y] with y hy3 hθy hlg herr
    have hθy' : Chebyshev.theta (2 * y) ≤ 4 * y := by
      have h1 : Chebyshev.theta (2 * y) ≤ 2 * (2 * y) := by simpa only [id] using hθy
      linarith only [h1]
    have hlg_pos : 0 < Real.log y := by linarith
    have hdiv : 4 / Real.log y ≤ 1 / 100 := (div_le_iff₀ hlg_pos).mpr (by linarith)
    exact ⟨hy3, hθy', hdiv, herr⟩
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp h_y
  have h_Lpow : ∀ᶠ X : ℝ in atTop, (Real.log X) ^ (6300000000 : ℝ) ≤ X := by
    have hO := (isLittleO_log_rpow_rpow_atTop (6300000000 : ℝ) one_pos).bound one_pos
    filter_upwards [hO, eventually_ge_atTop (1 : ℝ)] with X hX hX1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hX1) _),
      abs_of_nonneg (by positivity), Real.rpow_one, one_mul] at hX
    exact hX
  have h_L_ev : ∀ᶠ X : ℝ in atTop, 4 ≤ X ∧
      max 100 (2 * ((7 : ℝ) ^ 6 * Bmark)) ≤ Real.log X ∧
      Y₀ ≤ (Real.log X) ^ Bmark ∧
      (Real.log X) ^ (6300000000 : ℝ) ≤ X := by
    have hlog := Real.tendsto_log_atTop
    have hymin := (tendsto_rpow_atTop (by norm_num [Bmark] : 0 < Bmark)).comp hlog
    filter_upwards [eventually_ge_atTop (4 : ℝ),
      hlog.eventually_ge_atTop (max 100 (2 * ((7 : ℝ) ^ 6 * Bmark))),
      hymin.eventually_ge_atTop Y₀, h_Lpow] with X hX4 hLbig hY hLp
    exact ⟨hX4, hLbig, hY, hLp⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp h_L_ev
  refine ⟨max X₁ 4, le_max_right _ _, fun X hX => ?_⟩
  obtain ⟨hX4, hLbig_all, hYmin, hLpow⟩ := hX₁ X ((le_max_left _ _).trans hX)
  have hL100 : 100 ≤ Real.log X := (le_max_left _ _).trans hLbig_all
  have hLbig : 2 * ((7 : ℝ) ^ 6 * Bmark) ≤ Real.log X := (le_max_right _ _).trans hLbig_all
  have hL1 : 1 ≤ Real.log X := by linarith
  have hLpos : 0 < Real.log X := by linarith
  refine ⟨hLbig, hLpow, ?_, ?_⟩
  · intro i
    set y : ℝ := (Real.log X) ^ expMark i
    have hy_ge : Y₀ ≤ y := hYmin.trans (Real.rpow_le_rpow_of_exponent_le hL1 (expMark_ge_Bmark i))
    obtain ⟨hy3, _, _, herr⟩ := hY₀ y hy_ge
    have hy2_le_X : y ^ 2 ≤ X := by
      have hy2_eq : y ^ 2 = (Real.log X) ^ (2 * expMark i) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
      rw [hy2_eq]
      refine (Real.rpow_le_rpow_of_exponent_le hL1 ?_).trans hLpow
      calc 2 * expMark i ≤ ∑ j : Fin 7, 2 * expMark j :=
            Finset.single_le_sum (f := fun j : Fin 7 => 2 * expMark j)
              (fun j _ => by unfold expMark Bmark; positivity) (Finset.mem_univ i)
        _ ≤ 6300000000 := two_mul_sum_expMark_le
    have hQX_sub : QX X i ⊆ (Finset.Icc 1 ⌊y ^ 2⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ)) := by
      intro p hp
      obtain ⟨_, hpr, hlo, hhi⟩ := Finset.mem_filter.mp hp
      have hy0 : 0 ≤ y := by positivity
      have hlo' : y < (p : ℝ) := by linarith [Real.rpow_pos_of_pos hLpos (expMark i)]
      have hhi' : (p : ℝ) ≤ y ^ 2 := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hLpos.le]; push_cast; rwa [mul_comm]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, Nat.le_floor hhi'⟩, hpr, hlo'⟩
    have hmert := (abs_le.mp (hM y hy3)).2
    have hsum_le : ∑ p ∈ QX X i, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Icc 1 ⌊y ^ 2⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hQX_sub (fun _ _ _ => by positivity)
    calc ∑ p ∈ QX X i, (1 : ℝ) / (p : ℝ)
        ≤ Real.log 2 + CM * y ^ e * (Real.log y) ^ 2 := hsum_le.trans (by linarith only [hmert])
      _ ≤ 0.7 + 1 / 100 := by linarith only [Real.log_two_lt_d9, herr]
      _ ≤ 1 := by norm_num
  · intro i U hU
    set y : ℝ := (Real.log X) ^ expMark i
    have hy_ge : Y₀ ≤ y := hYmin.trans (Real.rpow_le_rpow_of_exponent_le hL1 (expMark_ge_Bmark i))
    obtain ⟨hy3, hθy, h4log, herr⟩ := hY₀ y hy_ge
    have hy2_le_X : y ^ 2 ≤ X := by
      have hy2_eq : y ^ 2 = (Real.log X) ^ (2 * expMark i) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
      rw [hy2_eq]
      refine (Real.rpow_le_rpow_of_exponent_le hL1 ?_).trans hLpow
      calc 2 * expMark i ≤ ∑ j : Fin 7, 2 * expMark j :=
            Finset.single_le_sum (f := fun j : Fin 7 => 2 * expMark j)
              (fun j _ => by unfold expMark Bmark; positivity) (Finset.mem_univ i)
        _ ≤ 6300000000 := two_mul_sum_expMark_le
    have hy2_floor : ⌊y ^ 2⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono hy2_le_X
    let Sfull := (Finset.Icc 1 ⌊y ^ 2⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ))
    let Ssmall := (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ))
    have hS_split : Sfull ⊆ QX X i ∪ Ssmall := by
      intro p hp
      obtain ⟨hIcc, hpr, hyp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hIcc
      have hp_le_y2 : (p : ℝ) ≤ y ^ 2 := le_trans (by exact_mod_cast hp2) (Nat.floor_le (by positivity))
      have hp_le_exp2 : (p : ℝ) ≤ (Real.log X) ^ (2 * expMark i) := by
        have h1 : y ^ 2 = (Real.log X) ^ (2 * expMark i) := by
          rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
        rwa [← h1]
      by_cases hbig : 2 * y < (p : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp1, hp2.trans hy2_floor⟩, hpr, hbig, hp_le_exp2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp1, Nat.le_floor (not_lt.mp hbig)⟩, hpr, hyp⟩)
    have hfull_lo : Real.log 2 - 1 / 100 ≤ ∑ p ∈ Sfull, (1 : ℝ) / (p : ℝ) := by
      have hmert := (abs_le.mp (hM y hy3)).1
      linarith only [hmert, herr]
    have hsmall_hi : ∑ p ∈ Ssmall, (1 : ℝ) / (p : ℝ) ≤ 1 / 100 :=
      (prime_short_tail_upper hy3 hθy).trans h4log
    have hQX_lo : Real.log 2 - 2 / 100 ≤ ∑ p ∈ QX X i, (1 : ℝ) / (p : ℝ) := by
      have h1 : ∑ p ∈ Sfull, (1 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ QX X i ∪ Ssmall, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_split (fun _ _ _ => by positivity)
      have h2 : ∑ p ∈ QX X i ∪ Ssmall, (1 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ QX X i, (1 : ℝ) / (p : ℝ) + ∑ p ∈ Ssmall, (1 : ℝ) / (p : ℝ) :=
        sum_union_le_of_nonneg _ _ (fun p : ℕ => (1 : ℝ) / (p : ℝ)) (fun _ => by positivity)
      linarith only [hfull_lo, h1, h2, hsmall_hi]
    have hU_hi : ∑ p ∈ QX X i ∩ U, (1 : ℝ) / (p : ℝ) ≤ 1 / 100 := by
      have hterm : ∀ p ∈ QX X i ∩ U, (1 : ℝ) / (p : ℝ) ≤ (Real.log X) ^ (-Bmark) := by
        intro p hp
        have hpQ := (Finset.mem_inter.mp hp).1
        have hlo := (Finset.mem_filter.mp hpQ).2.2.1
        have h1 : (Real.log X) ^ Bmark ≤ (p : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le hL1 (expMark_ge_Bmark i)
          have hy0 : 0 ≤ (Real.log X) ^ expMark i := by positivity
          linarith
        have hLp : 0 < (Real.log X) ^ Bmark := Real.rpow_pos_of_pos hLpos _
        rw [Real.rpow_neg hLpos.le, one_div]
        exact inv_anti₀ hLp h1
      have hcard : ((QX X i ∩ U).card : ℝ) ≤ 40 * Real.log X :=
        le_trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) hU
      have hsum : ∑ p ∈ QX X i ∩ U, (1 : ℝ) / (p : ℝ) ≤
          40 * Real.log X * (Real.log X) ^ (-Bmark) := by
        calc ∑ p ∈ QX X i ∩ U, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ QX X i ∩ U, (Real.log X) ^ (-Bmark) := Finset.sum_le_sum hterm
          _ = ((QX X i ∩ U).card : ℝ) * (Real.log X) ^ (-Bmark) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (40 * Real.log X) * (Real.log X) ^ (-Bmark) :=
              mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hLpos.le _)
      have hpow : 40 * Real.log X * (Real.log X) ^ (-Bmark) ≤ 1 / 100 := by
        have hr : 40 * Real.log X * (Real.log X) ^ (-Bmark) =
            40 * (Real.log X) ^ (1 - Bmark) := by
          conv_lhs => rw [mul_assoc]; rhs; lhs; rw [← Real.rpow_one (Real.log X)]
          rw [← Real.rpow_add hLpos, sub_eq_add_neg]
        have hdec : (Real.log X) ^ (1 - Bmark) ≤ (Real.log X) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num [Bmark])
        have hsq : (Real.log X) ^ (-2 : ℝ) = ((Real.log X) ^ 2)⁻¹ := by
          rw [Real.rpow_neg hLpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hinv : ((Real.log X) ^ 2)⁻¹ ≤ (100 ^ 2 : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hL100 2)
        calc 40 * Real.log X * (Real.log X) ^ (-Bmark) = 40 * (Real.log X) ^ (1 - Bmark) := hr
          _ ≤ 40 * (Real.log X) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hdec (by norm_num)
          _ = 40 * ((Real.log X) ^ 2)⁻¹ := by rw [hsq]
          _ ≤ 40 * (100 ^ 2 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
          _ ≤ 1 / 100 := by norm_num
      exact hsum.trans hpow
    have hpart := Finset.sum_sdiff (s₁ := QX X i ∩ U) (s₂ := QX X i) Finset.inter_subset_left
      (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
    rw [Finset.sdiff_inter_self_left] at hpart
    linarith only [hQX_lo, hU_hi, hpart, Real.log_two_gt_d9]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_of_nonneg (t a) (s.biUnion t) f hf
    exact h1.trans (by gcongr)

lemma noncoprime_mass_small {X : ℝ} (hX : 4 ≤ X) (hL100 : 100 ≤ Real.log X)
    (hQ1 : ∀ i : Fin 7, ∑ p ∈ QX X i, (1 : ℝ) / (p : ℝ) ≤ 1)
    {N : ℕ} (hXN : X ≤ (N : ℝ)) (hNX : (N : ℝ) ≤ 2 * X)
    (P' : Fin 7 → Finset ℕ) (hPsub : ∀ i, P' i ⊆ QX X i) :
    ∑ a ∈ ((Fintype.piFinset P').image (fun f => ∏ i : Fin 7, f i)).filter (fun a : ℕ => ¬ a.Coprime N),
      (1 : ℝ) / (a : ℝ) ≤ (Real.log X) ^ (-(1 / 20 : ℝ)) := by
  have hLpos : 0 < Real.log X := by linarith
  have hL1 : 1 ≤ Real.log X := by linarith
  let U := (Fintype.piFinset P').image (fun f => ∏ i : Fin 7, f i)
  let badPiece : Fin 7 → Finset (Fin 7 → ℕ) := fun i =>
    (Fintype.piFinset P').filter (fun f => f i ∈ N.primeFactors)
  have hcov : U.filter (fun a => ¬ a.Coprime N) ⊆
      (Finset.univ.biUnion badPiece).image (fun f => ∏ i : Fin 7, f i) := by
    intro a ha
    obtain ⟨haU, hncop⟩ := Finset.mem_filter.mp ha
    obtain ⟨f, hfmem, rfl⟩ := Finset.mem_image.mp haU
    have hf : ∀ i, f i ∈ P' i := fun i => Fintype.mem_piFinset.mp hfmem i
    have hnotall : ¬ ∀ i : Fin 7, (f i).Coprime N := fun hall =>
      hncop (Nat.Coprime.prod_left fun i _ => hall i)
    rw [not_forall] at hnotall
    obtain ⟨i, hni⟩ := hnotall
    have hpr := QX_prime (hPsub i (hf i))
    have hdvd : f i ∣ N := by
      by_contra hndvd
      exact hni ((hpr.coprime_iff_not_dvd).mpr hndvd)
    have hN0 : N ≠ 0 := by
      have : (0 : ℝ) < N := by linarith
      exact_mod_cast this.ne'
    have hpf : f i ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hN0⟩
    refine Finset.mem_image.mpr ⟨f, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨hfmem, hpf⟩
  have h_le1 : (∑ a ∈ U.filter (fun a => ¬ a.Coprime N), (1 : ℝ) / (a : ℝ)) ≤
      ∑ i : Fin 7, ∑ f ∈ badPiece i, (1 : ℝ) / ((∏ j : Fin 7, f j : ℕ) : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)).trans ?_
    refine (Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
    exact sum_biUnion_le_of_nonneg Finset.univ badPiece
      (fun f => (1 : ℝ) / ((∏ j : Fin 7, f j : ℕ) : ℝ)) (fun _ => by positivity)
  have h_Npf : (N.primeFactors.card : ℝ) ≤ 3 * Real.log X := by
    have hNpos : 0 < N := by exact_mod_cast (show (0 : ℝ) < N by linarith)
    have hpow : 2 ^ N.primeFactors.card ≤ N :=
      calc 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
            Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        _ ≤ N := Nat.le_of_dvd hNpos (Nat.prod_primeFactors_dvd N)
    have hlog2 : (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
    have hlogN : Real.log (N : ℝ) ≤ 1 + Real.log X := by
      have := Real.log_le_log (by exact_mod_cast hNpos) hNX
      rw [Real.log_mul (by norm_num) (by linarith : X ≠ 0)] at this
      linarith [Real.log_two_lt_d9]
    have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have h_each : ∀ i : Fin 7,
      (∑ f ∈ badPiece i, (1 : ℝ) / ((∏ j : Fin 7, f j : ℕ) : ℝ)) ≤
        3 * Real.log X * (Real.log X) ^ (-Bmark) := by
    intro i
    let Q' : Fin 7 → Finset ℕ := fun j => if j = i then N.primeFactors ∩ P' i else P' j
    have hbad_eq : badPiece i = Fintype.piFinset Q' := by
      ext f
      simp only [badPiece, Q', Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨hf, hpf⟩ j
        split_ifs with hj
        · subst hj; exact Finset.mem_inter.mpr ⟨hpf, hf _⟩
        · exact hf j
      · intro hf
        refine ⟨fun j => ?_, ?_⟩
        · have hj := hf j
          split_ifs at hj with heq
          · subst heq; exact (Finset.mem_inter.mp hj).2
          · exact hj
        · have hi := hf i
          simp only [ite_true] at hi
          exact (Finset.mem_inter.mp hi).1
    rw [hbad_eq]
    have hcast : ∀ f : Fin 7 → ℕ, (1 : ℝ) / ((∏ j : Fin 7, f j : ℕ) : ℝ) =
        ∏ j : Fin 7, (1 : ℝ) / (f j : ℝ) := by
      intro f; simp only [Nat.cast_prod, one_div, Finset.prod_inv_distrib]
    simp_rw [hcast]
    rw [piFinset_sum_prod Q' (fun _ p => (1 : ℝ) / (p : ℝ))]
    have hterm_i : (∑ p ∈ Q' i, (1 : ℝ) / (p : ℝ)) ≤ 3 * Real.log X * (Real.log X) ^ (-Bmark) := by
      have hi_def : Q' i = N.primeFactors ∩ P' i := by simp [Q']
      rw [hi_def]
      have hterm : ∀ p ∈ N.primeFactors ∩ P' i, (1 : ℝ) / (p : ℝ) ≤ (Real.log X) ^ (-Bmark) := by
        intro p hp
        have hpQ := hPsub i (Finset.mem_inter.mp hp).2
        have hlo := (Finset.mem_filter.mp hpQ).2.2.1
        have h1 : (Real.log X) ^ Bmark ≤ (p : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le hL1 (expMark_ge_Bmark i)
          have hy0 : 0 ≤ (Real.log X) ^ expMark i := by positivity
          linarith
        have hLp : 0 < (Real.log X) ^ Bmark := Real.rpow_pos_of_pos hLpos _
        rw [Real.rpow_neg hLpos.le, one_div]
        exact inv_anti₀ hLp h1
      have hcard : ((N.primeFactors ∩ P' i).card : ℝ) ≤ 3 * Real.log X :=
        le_trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) h_Npf
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hLpos.le _)
    have hterm_other : ∀ j : Fin 7, j ≠ i → (∑ p ∈ Q' j, (1 : ℝ) / (p : ℝ)) ≤ 1 := by
      intro j hji
      have hj_def : Q' j = P' j := ite_eq_right hji
      rw [hj_def]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (hPsub j) (fun _ _ _ => by positivity)).trans (hQ1 j)
    have hsplit_prod := Finset.mul_prod_erase (s := (Finset.univ : Finset (Fin 7)))
      (f := fun j => ∑ p ∈ Q' j, (1 : ℝ) / (p : ℝ)) (Finset.mem_univ i)
    rw [← hsplit_prod]
    have hrest : (∏ j ∈ Finset.univ.erase i, ∑ p ∈ Q' j, (1 : ℝ) / (p : ℝ)) ≤ 1 := by
      calc (∏ j ∈ Finset.univ.erase i, ∑ p ∈ Q' j, (1 : ℝ) / (p : ℝ))
          ≤ ∏ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) ?_
            intro j hj
            exact hterm_other j (Finset.mem_erase.mp hj).1
        _ = 1 := by simp
    calc (∑ p ∈ Q' i, (1 : ℝ) / (p : ℝ)) * ∏ j ∈ Finset.univ.erase i, ∑ p ∈ Q' j, (1 : ℝ) / (p : ℝ)
        ≤ (3 * Real.log X * (Real.log X) ^ (-Bmark)) * 1 :=
          mul_le_mul hterm_i hrest
            (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            (by positivity)
      _ = 3 * Real.log X * (Real.log X) ^ (-Bmark) := mul_one _
  have hsum7 : (∑ i : Fin 7, ∑ f ∈ badPiece i, (1 : ℝ) / ((∏ j : Fin 7, f j : ℕ) : ℝ)) ≤
      21 * Real.log X * (Real.log X) ^ (-Bmark) := by
    calc (∑ i : Fin 7, ∑ f ∈ badPiece i, (1 : ℝ) / ((∏ j : Fin 7, f j : ℕ) : ℝ))
        ≤ ∑ _i : Fin 7, 3 * Real.log X * (Real.log X) ^ (-Bmark) :=
          Finset.sum_le_sum fun i _ => h_each i
      _ = 7 * (3 * Real.log X * (Real.log X) ^ (-Bmark)) := by simp
      _ = 21 * Real.log X * (Real.log X) ^ (-Bmark) := by ring
  have hpow : 21 * Real.log X * (Real.log X) ^ (-Bmark) ≤ (Real.log X) ^ (-(1 / 20 : ℝ)) := by
    have h1 : 21 * Real.log X * (Real.log X) ^ (-Bmark) =
        21 * (Real.log X) ^ (1 - Bmark) := by
      conv_lhs => rw [mul_assoc]; rhs; lhs; rw [← Real.rpow_one (Real.log X)]
      rw [← Real.rpow_add hLpos, sub_eq_add_neg]
    have h2 : (Real.log X) ^ (1 - Bmark) ≤ (Real.log X) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num [Bmark])
    have h3 : (Real.log X) ^ (-2 : ℝ) = (Real.log X) ^ (-(39 / 20 : ℝ)) * (Real.log X) ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_add hLpos]; norm_num
    have h4 : (Real.log X) ^ (-(39 / 20 : ℝ)) ≤ (Real.log X) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h5 : (Real.log X) ^ (-1 : ℝ) ≤ (100 : ℝ)⁻¹ := by
      rw [Real.rpow_neg_one]; exact inv_anti₀ (by norm_num) hL100
    have hnn : 0 ≤ (Real.log X) ^ (-(1 / 20 : ℝ)) := by positivity
    calc 21 * Real.log X * (Real.log X) ^ (-Bmark) = 21 * (Real.log X) ^ (1 - Bmark) := h1
      _ ≤ 21 * (Real.log X) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (21 * (Real.log X) ^ (-(39 / 20 : ℝ))) * (Real.log X) ^ (-(1 / 20 : ℝ)) := by rw [h3]; ring
      _ ≤ (21 * (100 : ℝ)⁻¹) * (Real.log X) ^ (-(1 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h4.trans h5) (by norm_num)) hnn
      _ ≤ 1 * (Real.log X) ^ (-(1 / 20 : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hnn
      _ = (Real.log X) ^ (-(1 / 20 : ℝ)) := one_mul _
  exact h_le1.trans (hsum7.trans hpow)

theorem greedy_short_list (β₀ : ℝ) (hβ₀ : β₀ < 1)
    (hLf : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0)
    (hBad : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∑ a ∈ ((Finset.Icc 1 N).filter (fun a => KcThm26.InA N 7 (markLam N) a)).filter
          (fun a => ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + a * q),
        (1 : ℝ) / (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (-(1 / 20 : ℝ))) :
    ∃ B : ℝ, 2 ≤ B ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∃ Ls : Finset ℕ,
        (Ls.card : ℝ) ≤ 40 * Real.log X / Real.log (Real.log X) ∧
        (∀ a ∈ Ls, ∃ r : Fin 7 → ℕ, (∀ i : Fin 7, Nat.Prime (r i)) ∧
          Function.Injective r ∧ a = ∏ i : Fin 7, r i) ∧
        (∀ a ∈ Ls, (a : ℝ) ≤ 2 * (Real.log X) ^ (B * ((7 : ℝ) ^ (7 : ℝ) - 1) / 6)) ∧
        (∀ a ∈ Ls, ∀ b ∈ Ls, a ≠ b → Nat.Coprime a b) ∧
        ∀ N : ℕ, (X : ℝ) ≤ (N : ℝ) → (N : ℝ) ≤ 2 * X → Even N →
          ∃ p q a : ℕ, a ∈ Ls ∧ Nat.Prime p ∧ Nat.Prime q ∧ N = p + a * q := by
  obtain ⟨X₁, hX₁_ge4, hQmass⟩ := QX_mass_bounds β₀ hβ₀ hLf
  obtain ⟨N₀, hN₀⟩ := hBad
  let X₀ : ℝ := max (max X₁ (N₀ : ℝ)) (Real.exp (Real.exp 1000))
  refine ⟨Bfinal, Bfinal_ge_two, X₀, fun X hX => ?_⟩
  have hXX₁ : X₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hXN₀ : (N₀ : ℝ) ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hXexp : Real.exp (Real.exp 1000) ≤ X := (le_max_right _ _).trans hX
  have hX4 : 4 ≤ X := hX₁_ge4.trans hXX₁
  have hXpos : 0 < X := by linarith
  have hLexp : Real.exp 1000 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact hXexp
  have hL1000 : 1000 ≤ Real.log X := by
    have : (1000 : ℝ) + 1 ≤ Real.exp 1000 := Real.add_one_le_exp 1000
    linarith
  have hL100 : 100 ≤ Real.log X := by linarith
  have hL2 : 2 ≤ Real.log X := by linarith
  have hLpos : 0 < Real.log X := by linarith
  have hL1 : 1 ≤ Real.log X := by linarith
  have hlogL_pos : 0 < Real.log (Real.log X) := by
    have : 1000 ≤ Real.log X := hL1000
    have : Real.exp 1 < Real.log X := by linarith [Real.exp_one_lt_d9]
    have h := (Real.lt_log_iff_exp_lt hLpos).mpr this
    linarith
  have h256 : 256 ≤ (Real.log X) ^ (1 / 100 : ℝ) := by
    have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (Real.exp 1000) ^ (1 / 100 : ℝ) = Real.exp 10 := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; norm_num
    have he10 : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
      have : Real.exp 10 = (Real.exp 1) ^ (10 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      exact pow_le_pow_left₀ (by norm_num) hexp1 10
    have h1 : (256 : ℝ) ≤ Real.exp 10 := by norm_num at he10 ⊢; exact le_trans (by norm_num) he10
    exact h1.trans (hpow ▸ Real.rpow_le_rpow (Real.exp_pos _).le hLexp (by norm_num))
  obtain ⟨hLbig, hLpowX, hQ1, hQ_sub⟩ := hQmass X hXX₁
  let L := Real.log X
  let m : ℕ := ⌊40 * L / Real.log L⌋₊
  let S₀ : Finset ℕ := (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter Even
  let fails : ℕ → ℕ → Prop := fun a N => ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + a * q
  have hS₀_card : (S₀.card : ℝ) ≤ 3 * X := by
    have h1 : S₀.card ≤ ⌊2 * X⌋₊ + 1 := by
      calc S₀.card ≤ (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).card := Finset.card_filter_le _ _
        _ ≤ (Finset.Icc 0 ⌊2 * X⌋₊).card := Finset.card_le_card (Finset.Icc_subset_Icc_left (Nat.zero_le _))
        _ = ⌊2 * X⌋₊ + 1 := by simp [Nat.card_Icc]
    have h2 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by positivity)
    have h3 : (S₀.card : ℝ) ≤ (⌊2 * X⌋₊ : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hInd : ∀ t : ℕ, t ≤ m → ∃ Ls used : Finset ℕ,
      Ls.card ≤ t ∧ Ls ⊆ AX X ∧
      (∀ a ∈ Ls, ∀ b ∈ Ls, a ≠ b → a.Coprime b) ∧
      (∀ a ∈ Ls, a.primeFactors ⊆ used) ∧
      (∀ i : Fin 7, (used ∩ QX X i).card ≤ t) ∧
      ((S₀.filter (fun N => ∀ a ∈ Ls, fails a N)).card : ℝ) ≤
        (3 * X) * (L ^ (-(1 / 25 : ℝ))) ^ t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨∅, ∅, le_rfl, Finset.empty_subset _, by simp, by simp, by simp, ?_⟩
      simpa using hS₀_card
    | succ t ih =>
      intro htm
      obtain ⟨Ls, used, hcard, hAX, hcop, hpf_used, hused_i, hScard⟩ := ih (Nat.le_of_succ_le htm)
      let St := S₀.filter (fun N => ∀ a ∈ Ls, fails a N)
      by_cases hEmpty : St = ∅
      · refine ⟨Ls, used, hcard.trans (Nat.le_succ t), hAX, hcop, hpf_used,
          fun i => (hused_i i).trans (Nat.le_succ t), ?_⟩
        change (St.card : ℝ) ≤ (3 * X) * (L ^ (-(1 / 25 : ℝ))) ^ (t + 1)
        rw [hEmpty, Finset.card_empty, Nat.cast_zero]
        positivity
      · have hSt_ne : St.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
        let P' : Fin 7 → Finset ℕ := fun i => QX X i \ used
        let Ut : Finset ℕ := (Fintype.piFinset P').image (fun f => ∏ i : Fin 7, f i)
        have hPsub : ∀ i, P' i ⊆ QX X i := fun i => Finset.sdiff_subset
        have hUt_mass : (1 / 128 : ℝ) ≤ ∑ a ∈ Ut, (1 : ℝ) / (a : ℝ) := by
          have hinjOn : Set.InjOn (fun f : Fin 7 → ℕ => ∏ i : Fin 7, f i) ↑(Fintype.piFinset P') :=
            piFinset_injOn (fun i p hp => QX_prime (hPsub i hp))
              (fun i j hij => (QX_disjoint hL2 hij).mono (hPsub i) (hPsub j))
          have hsum_eq : ∑ a ∈ Ut, (1 : ℝ) / (a : ℝ) =
              ∑ f ∈ Fintype.piFinset P', (1 : ℝ) / ((∏ i : Fin 7, f i : ℕ) : ℝ) :=
            Finset.sum_image (fun x hx y hy hxy => hinjOn hx hy hxy)
          have hcast : ∀ f : Fin 7 → ℕ, (1 : ℝ) / ((∏ i : Fin 7, f i : ℕ) : ℝ) =
              ∏ i : Fin 7, (1 : ℝ) / (f i : ℝ) := by
            intro f; simp only [Nat.cast_prod, one_div, Finset.prod_inv_distrib]
          rw [hsum_eq]
          simp_rw [hcast]
          rw [piFinset_sum_prod P' (fun _ p => (1 : ℝ) / (p : ℝ))]
          have hlow : ∀ i : Fin 7, (1 / 2 : ℝ) ≤ ∑ p ∈ P' i, (1 : ℝ) / (p : ℝ) := by
            intro i
            have hUi : ((used ∩ QX X i).card : ℝ) ≤ 40 * L := by
              have h1 : (used ∩ QX X i).card ≤ m := (hused_i i).trans (Nat.le_of_succ_le htm)
              have h2 : (m : ℝ) ≤ 40 * L / Real.log L :=
                Nat.floor_le (div_nonneg (by positivity) hlogL_pos.le)
              have h3 : 40 * L / Real.log L ≤ 40 * L := by
                have hlogL1 : 1 ≤ Real.log L := by
                  have : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_d9]
                  exact (Real.le_log_iff_exp_le hLpos).mpr this
                exact div_le_self (by positivity) hlogL1
              exact (by exact_mod_cast h1 : ((used ∩ QX X i).card : ℝ) ≤ m).trans (h2.trans h3)
            have hdiff : QX X i \ (used ∩ QX X i) = P' i := by
              ext p; simp only [P', Finset.mem_sdiff, Finset.mem_inter]; tauto
            rw [← hdiff]
            exact hQ_sub i (used ∩ QX X i) hUi
          calc (1 / 128 : ℝ) = ∏ _i : Fin 7, (1 / 2 : ℝ) := by norm_num
            _ ≤ ∏ i : Fin 7, ∑ p ∈ P' i, (1 : ℝ) / (p : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hlow i)
        have hBadN : ∀ N ∈ St,
            ∑ a ∈ Ut.filter (fun a => fails a N), (1 : ℝ) / (a : ℝ) ≤ 2 * L ^ (-(1 / 20 : ℝ)) := by
          intro N hN
          have hNS₀ : N ∈ S₀ := (Finset.mem_filter.mp hN).1
          obtain ⟨hNIcc, hNeven⟩ := Finset.mem_filter.mp hNS₀
          obtain ⟨hNlo, hNhi⟩ := Finset.mem_Icc.mp hNIcc
          have hXN : X ≤ (N : ℝ) := (Nat.ceil_le.mp hNlo)
          have hNX : (N : ℝ) ≤ 2 * X := le_trans (by exact_mod_cast hNhi) (Nat.floor_le (by positivity))
          have hNN₀ : N₀ ≤ N := by exact_mod_cast (hXN₀.trans hXN)
          have hSplit : Ut.filter (fun a => fails a N) ⊆
              Ut.filter (fun a => ¬ a.Coprime N) ∪
              Ut.filter (fun a => a.Coprime N ∧ fails a N) := by
            intro a ha
            obtain ⟨haU, hfa⟩ := Finset.mem_filter.mp ha
            by_cases hc : a.Coprime N
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haU, hc, hfa⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haU, hc⟩)
          have hpiece1 : ∑ a ∈ Ut.filter (fun a => ¬ a.Coprime N), (1 : ℝ) / (a : ℝ) ≤
              L ^ (-(1 / 20 : ℝ)) :=
            noncoprime_mass_small hX4 hL100 hQ1 hXN hNX P' hPsub
          have hpiece2_sub : Ut.filter (fun a => a.Coprime N ∧ fails a N) ⊆
              ((Finset.Icc 1 N).filter (fun a => KcThm26.InA N 7 (markLam N) a)).filter
                (fun a => fails a N) := by
            intro a ha
            obtain ⟨haU, hc, hfa⟩ := Finset.mem_filter.mp ha
            have haAX : a ∈ AX X := by
              obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp haU
              exact Finset.mem_image.mpr
                ⟨f, Fintype.mem_piFinset.mpr fun i => hPsub i (Fintype.mem_piFinset.mp hf i), rfl⟩
            have hInA := (AX_props hX4 hLbig hLpowX haAX).2.2.2.2 hXN hNX hc
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hInA.1, hInA.2⟩, hfa⟩
          have hpiece2 : ∑ a ∈ Ut.filter (fun a => a.Coprime N ∧ fails a N), (1 : ℝ) / (a : ℝ) ≤
              L ^ (-(1 / 20 : ℝ)) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hpiece2_sub (fun _ _ _ => by positivity)).trans ?_
            refine (hN₀ N hNN₀ hNeven).trans ?_
            exact Real.rpow_le_rpow_of_nonpos hLpos (Real.log_le_log hXpos hXN) (by norm_num)
          have hU_le := (Finset.sum_le_sum_of_subset_of_nonneg hSplit (fun _ _ _ => by positivity)).trans
            (sum_union_le_of_nonneg _ _ (fun a : ℕ => (1 : ℝ) / (a : ℝ)) (fun _ => by positivity))
          linarith only [hU_le, hpiece1, hpiece2]
        have hSwap : (∑ a ∈ Ut, (1 : ℝ) / (a : ℝ) * ((St.filter (fun N => fails a N)).card : ℝ)) ≤
            (St.card : ℝ) * (2 * L ^ (-(1 / 20 : ℝ))) := by
          have hlhs : (∑ a ∈ Ut, (1 : ℝ) / (a : ℝ) * ((St.filter (fun N => fails a N)).card : ℝ)) =
              ∑ N ∈ St, ∑ a ∈ Ut.filter (fun a => fails a N), (1 : ℝ) / (a : ℝ) := by
            calc ∑ a ∈ Ut, (1 : ℝ) / (a : ℝ) * ((St.filter (fun N => fails a N)).card : ℝ)
                = ∑ a ∈ Ut, ∑ N ∈ St, if fails a N then (1 : ℝ) / (a : ℝ) else 0 := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  have hcard_eq : ((St.filter (fun N => fails a N)).card : ℝ) =
                      ∑ N ∈ St, if fails a N then (1 : ℝ) else 0 := by
                    rw [← Finset.sum_filter]; simp
                  rw [hcard_eq, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun N _ => ?_
                  split_ifs <;> ring
              _ = ∑ N ∈ St, ∑ a ∈ Ut, if fails a N then (1 : ℝ) / (a : ℝ) else 0 := Finset.sum_comm
              _ = ∑ N ∈ St, ∑ a ∈ Ut.filter (fun a => fails a N), (1 : ℝ) / (a : ℝ) := by
                  refine Finset.sum_congr rfl fun N _ => (Finset.sum_filter _ _).symm
          rw [hlhs]
          calc ∑ N ∈ St, ∑ a ∈ Ut.filter (fun a => fails a N), (1 : ℝ) / (a : ℝ)
              ≤ ∑ _N ∈ St, 2 * L ^ (-(1 / 20 : ℝ)) := Finset.sum_le_sum hBadN
            _ = (St.card : ℝ) * (2 * L ^ (-(1 / 20 : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        have hUt_pos : 0 < ∑ a ∈ Ut, (1 : ℝ) / (a : ℝ) := by linarith only [hUt_mass]
        have hEx : ∃ a ∈ Ut,
            ((St.filter (fun N => fails a N)).card : ℝ) ≤
              (St.card : ℝ) * (256 * L ^ (-(1 / 20 : ℝ))) := by
          by_contra hnone
          rw [not_exists] at hnone
          have hgt : ∀ a ∈ Ut, (St.card : ℝ) * (256 * L ^ (-(1 / 20 : ℝ))) <
              ((St.filter (fun N => fails a N)).card : ℝ) := by
            intro a ha
            exact not_le.mp fun hle => hnone a ⟨ha, hle⟩
          have hUt_ne : Ut.Nonempty := by
            by_contra he
            rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hUt_pos
            linarith
          have hbig : (∑ a ∈ Ut, (1 : ℝ) / (a : ℝ)) * ((St.card : ℝ) * (256 * L ^ (-(1 / 20 : ℝ)))) <
              ∑ a ∈ Ut, (1 : ℝ) / (a : ℝ) * ((St.filter (fun N => fails a N)).card : ℝ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_lt_sum (fun a ha => ?_) ?_
            · exact mul_le_mul_of_nonneg_left (hgt a ha).le (by positivity)
            · obtain ⟨a₀, ha₀⟩ := hUt_ne
              have ha₀_pos : 0 < (1 : ℝ) / (a₀ : ℝ) := by
                obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha₀
                have hprod_pos : 0 < ∏ i : Fin 7, f i :=
                  Finset.prod_pos fun i _ => (QX_prime (hPsub i (Fintype.mem_piFinset.mp hf i))).pos
                exact one_div_pos.mpr (by exact_mod_cast hprod_pos)
              exact ⟨a₀, ha₀, mul_lt_mul_of_pos_left (hgt a₀ ha₀) ha₀_pos⟩
          have hmid : (St.card : ℝ) * (2 * L ^ (-(1 / 20 : ℝ))) ≤
              (∑ a ∈ Ut, (1 : ℝ) / (a : ℝ)) * ((St.card : ℝ) * (256 * L ^ (-(1 / 20 : ℝ)))) := by
            calc (St.card : ℝ) * (2 * L ^ (-(1 / 20 : ℝ)))
                = (1 / 128 : ℝ) * ((St.card : ℝ) * (256 * L ^ (-(1 / 20 : ℝ)))) := by ring
              _ ≤ (∑ a ∈ Ut, (1 : ℝ) / (a : ℝ)) * ((St.card : ℝ) * (256 * L ^ (-(1 / 20 : ℝ)))) :=
                  mul_le_mul_of_nonneg_right hUt_mass (by positivity)
          linarith only [hbig, hSwap, hmid]
        obtain ⟨a, haUt, haCount⟩ := hEx
        obtain ⟨f, hfmem, rfl⟩ := Finset.mem_image.mp haUt
        have hf : ∀ i, f i ∈ P' i := fun i => Fintype.mem_piFinset.mp hfmem i
        have ⟨_, hpf_eq, _, _⟩ := prod_primeFactors_mem
          (fun i p hp => QX_prime (hPsub i hp))
          (fun i j hij => (QX_disjoint hL2 hij).mono (hPsub i) (hPsub j)) hf
        let a' := ∏ i : Fin 7, f i
        refine ⟨insert a' Ls, used ∪ a'.primeFactors, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcard)
        · rw [Finset.insert_subset_iff]
          refine ⟨?_, hAX⟩
          exact Finset.mem_image.mpr
            ⟨f, Fintype.mem_piFinset.mpr fun i => hPsub i (hf i), rfl⟩
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hxL <;>
            rcases Finset.mem_insert.mp hy with rfl | hyL
          · exact absurd rfl hxy
          · refine Nat.coprime_of_dvd fun p hp hpx hpy => ?_
            have hp_pf : p ∈ a'.primeFactors := Nat.mem_primeFactors.mpr
              ⟨hp, hpx, Finset.prod_pos (fun i _ => (QX_prime (hPsub i (hf i))).pos) |>.ne'⟩
            rw [hpf_eq] at hp_pf
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp_pf
            have hnot : f i ∉ used := (Finset.mem_sdiff.mp (hf i)).2
            have hy0 : y ≠ 0 := by
              have hAXy := (AX_props hX4 hLbig hLpowX (hAX hyL)).2.2.2.1
              omega
            exact hnot (hpf_used y hyL (Nat.mem_primeFactors.mpr ⟨hp, hpy, hy0⟩))
          · refine Nat.coprime_of_dvd fun p hp hpx hpa => ?_
            have hp_pf : p ∈ a'.primeFactors := Nat.mem_primeFactors.mpr
              ⟨hp, hpa, Finset.prod_pos (fun i _ => (QX_prime (hPsub i (hf i))).pos) |>.ne'⟩
            rw [hpf_eq] at hp_pf
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp_pf
            have hnot : f i ∉ used := (Finset.mem_sdiff.mp (hf i)).2
            have hx0 : x ≠ 0 := by
              have hAXx := (AX_props hX4 hLbig hLpowX (hAX hxL)).2.2.2.1
              omega
            exact hnot (hpf_used x hxL (Nat.mem_primeFactors.mpr ⟨hp, hpx, hx0⟩))
          · exact hcop x hxL y hyL hxy
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxL
          · exact Finset.subset_union_right
          · exact (hpf_used x hxL).trans Finset.subset_union_left
        · intro i
          have hinter : (used ∪ a'.primeFactors) ∩ QX X i = (used ∩ QX X i) ∪ (a'.primeFactors ∩ QX X i) :=
            Finset.union_inter_distrib_right _ _ _
          have ha_i : a'.primeFactors ∩ QX X i = {f i} := by
            ext p
            rw [hpf_eq]
            simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨j, rfl⟩, hpQ⟩
              by_cases hj : j = i
              · rw [hj]
              · exfalso
                exact Finset.disjoint_left.mp (QX_disjoint hL2 hj) (hPsub j (hf j)) hpQ
            · rintro rfl; exact ⟨⟨i, rfl⟩, hPsub i (hf i)⟩
          rw [hinter, ha_i]
          calc ((used ∩ QX X i) ∪ {f i}).card
              ≤ (used ∩ QX X i).card + ({f i} : Finset ℕ).card := Finset.card_union_le _ _
            _ ≤ t + 1 := Nat.add_le_add_right (hused_i i) 1
        · have hsubF : S₀.filter (fun N => ∀ b ∈ insert a' Ls, fails b N) = St.filter (fun N => fails a' N) := by
            ext N; simp only [St, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]; tauto
          rw [hsubF]
          have hstep_dec : 256 * L ^ (-(1 / 20 : ℝ)) ≤ L ^ (-(1 / 25 : ℝ)) := by
            have h256' : (256 : ℝ) ≤ L ^ (1 / 100 : ℝ) := h256
            have hpow_eq : L ^ (-(1 / 25 : ℝ)) = L ^ (1 / 100 : ℝ) * L ^ (-(1 / 20 : ℝ)) := by
              dsimp only [L]; rw [← Real.rpow_add hLpos]; norm_num
            change 256 * L ^ (-(1 / 20 : ℝ)) ≤ L ^ (-(1 / 25 : ℝ))
            rw [hpow_eq]
            exact mul_le_mul_of_nonneg_right h256' (Real.rpow_nonneg hLpos.le _)
          calc ((St.filter (fun N => fails a' N)).card : ℝ)
              ≤ (St.card : ℝ) * (256 * L ^ (-(1 / 20 : ℝ))) := haCount
            _ ≤ (St.card : ℝ) * L ^ (-(1 / 25 : ℝ)) := mul_le_mul_of_nonneg_left hstep_dec (Nat.cast_nonneg _)
            _ ≤ ((3 * X) * (L ^ (-(1 / 25 : ℝ))) ^ t) * L ^ (-(1 / 25 : ℝ)) :=
                mul_le_mul_of_nonneg_right hScard (Real.rpow_nonneg hLpos.le _)
            _ = (3 * X) * (L ^ (-(1 / 25 : ℝ))) ^ (t + 1) := by rw [pow_succ]; ring
  obtain ⟨Ls, _used, hm_card, hLsAX, hLs_cop, _hpf, _hused, hScard_m⟩ := hInd m le_rfl
  have hS_zero : (S₀.filter (fun N => ∀ a ∈ Ls, fails a N)).card = 0 := by
    have hlt1 : ((S₀.filter (fun N => ∀ a ∈ Ls, fails a N)).card : ℝ) < 1 := by
      refine hScard_m.trans_lt ?_
      have h3X_exp : 3 * X ≤ Real.exp (L + 2) := by
        have h3e2 : (3 : ℝ) ≤ Real.exp 2 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        rw [Real.exp_add, Real.exp_log hXpos]
        nlinarith
      have hpow_exp : (L ^ (-(1 / 25 : ℝ))) ^ m = Real.exp (-(m : ℝ) * (1 / 25 : ℝ) * Real.log L) := by
        rw [← Real.rpow_natCast (L ^ (-(1 / 25 : ℝ))) m, ← Real.rpow_mul hLpos.le,
          Real.rpow_def_of_pos hLpos]
        congr 1; ring
      have hexp_neg : L + 2 + (-(m : ℝ) * (1 / 25 : ℝ) * Real.log L) < 0 := by
        have hm_gt : 40 * L / Real.log L < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        have hm_mul : 40 * L < ((m : ℝ) + 1) * Real.log L := (div_lt_iff₀ hlogL_pos).mp hm_gt
        have hlogL_le : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hLpos]
        nlinarith only [hm_mul, hlogL_le, hL1000]
      calc (3 * X) * (L ^ (-(1 / 25 : ℝ))) ^ m
          ≤ Real.exp (L + 2) * Real.exp (-(m : ℝ) * (1 / 25 : ℝ) * Real.log L) :=
            mul_le_mul h3X_exp hpow_exp.le (by positivity) (Real.exp_pos _).le
        _ = Real.exp (L + 2 + (-(m : ℝ) * (1 / 25 : ℝ) * Real.log L)) := by rw [← Real.exp_add]
        _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
        _ = 1 := Real.exp_zero
    by_contra hne
    have hge1 : (1 : ℝ) ≤ ((S₀.filter (fun N => ∀ a ∈ Ls, fails a N)).card : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    linarith
  refine ⟨Ls, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (Ls.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_card
    exact h1.trans (Nat.floor_le (div_nonneg (by positivity) hlogL_pos.le))
  · exact fun a ha => (AX_props hX4 hLbig hLpowX (hLsAX ha)).1
  · exact fun a ha => (AX_props hX4 hLbig hLpowX (hLsAX ha)).2.2.1
  · exact hLs_cop
  · intro N hXN hNX hNeven
    have hNS₀ : N ∈ S₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hXN, Nat.le_floor hNX⟩, hNeven⟩
    have hnot : N ∉ S₀.filter (fun N => ∀ a ∈ Ls, fails a N) := by
      rw [Finset.card_eq_zero.mp hS_zero]
      exact Finset.notMem_empty N
    rw [Finset.mem_filter, not_and] at hnot
    have hEx := hnot hNS₀
    rw [not_forall] at hEx
    obtain ⟨a, ha⟩ := hEx
    rw [not_imp, not_not] at ha
    rcases ha with ⟨haLs, p, q, hp, hq, hN⟩
    exact ⟨p, q, a, haLs, hp, hq, hN⟩

end GoldbachCor110
