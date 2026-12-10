import Mathlib
import Conjectures.Goldbach.KcTargetLem105MertensShort

/-! Deterministic exponential-potential greedy construction of a short coprime multiplier list
serving all T-element target sets in [X, 2X] with strictly more than half of the list good. -/

noncomputable section

namespace GoldbachCor112

open Finset Filter Asymptotics
open scoped Classical

def Sval (N : ℕ) : ℝ :=
  2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
    (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)

def Rval (N a : ℕ) (x y : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter
      (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)),
    Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)

def Saval (N a : ℕ) : ℝ :=
  Sval N * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)

def expMark (Bmark : ℝ) {k : ℕ} (i : Fin k) : ℝ :=
  (7 : ℝ) ^ (i : ℕ) * Bmark

def topExp (Bmark : ℝ) (k : ℕ) : ℝ :=
  (2 * Bmark) * ((7 : ℝ) ^ (k : ℝ) - 1) / 6

def markSet (Bmark : ℝ) (N k : ℕ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
    (Real.log (N : ℝ)) ^ expMark Bmark i < (ℓ : ℝ) ∧
    (ℓ : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * expMark Bmark i))

def InA (Bmark : ℝ) (N k : ℕ) (a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ markSet Bmark N k i)).card = 1)

def QX (Bmark : ℝ) (k : ℕ) (X : ℝ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter (fun p =>
    p.Prime ∧ 2 * (Real.log X) ^ expMark Bmark i < (p : ℝ) ∧
      (p : ℝ) ≤ (Real.log X) ^ (2 * expMark Bmark i))

def AX (Bmark : ℝ) (k : ℕ) (X : ℝ) : Finset ℕ :=
  (Fintype.piFinset (QX Bmark k X)).image (fun f => ∏ i : Fin k, f i)

lemma expMark_ge_Bmark {Bmark : ℝ} (hB : 0 < Bmark) {k : ℕ} (i : Fin k) :
    Bmark ≤ expMark Bmark i := by
  unfold expMark
  have hpow : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) := one_le_pow₀ (by norm_num)
  nlinarith

lemma expMark_le_top {Bmark : ℝ} (hB : 0 < Bmark) {k : ℕ} (i : Fin k) :
    expMark Bmark i ≤ (7 : ℝ) ^ k * Bmark := by
  unfold expMark
  have hi : (i : ℕ) ≤ k := Nat.le_of_lt i.isLt
  have hpow : (7 : ℝ) ^ (i : ℕ) ≤ (7 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hi
  nlinarith

lemma expMark_step {Bmark : ℝ} (hB : 0 < Bmark) {k : ℕ} {i j : Fin k}
    (hij : (i : ℕ) < (j : ℕ)) : 2 * expMark Bmark i < expMark Bmark j := by
  unfold expMark
  have hj : (i : ℕ) + 1 ≤ (j : ℕ) := hij
  have hpow : (7 : ℝ) ^ ((i : ℕ) + 1) ≤ (7 : ℝ) ^ (j : ℕ) :=
    pow_le_pow_right₀ (by norm_num) hj
  rw [pow_succ] at hpow
  nlinarith [show (0 : ℝ) < (7 : ℝ) ^ (i : ℕ) from pow_pos (by norm_num) _]

lemma two_mul_sum_expMark_eq (Bmark : ℝ) (k : ℕ) :
    (∑ i : Fin k, 2 * expMark Bmark i) = topExp Bmark k := by
  unfold expMark topExp
  have hgeom : (∑ i : Fin k, (7 : ℝ) ^ (i : ℕ)) * (7 - 1) = (7 : ℝ) ^ k - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => (7 : ℝ) ^ n)]
    exact geom_sum_mul (7 : ℝ) k
  have hS : (∑ i : Fin k, (7 : ℝ) ^ (i : ℕ)) = ((7 : ℝ) ^ k - 1) / 6 := by linarith
  have hsum : (∑ i : Fin k, 2 * ((7 : ℝ) ^ (i : ℕ) * Bmark)) =
      (2 * Bmark) * ∑ i : Fin k, (7 : ℝ) ^ (i : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, hS, Real.rpow_natCast]
  ring

lemma QX_prime {Bmark : ℝ} {k : ℕ} {X : ℝ} {i : Fin k} {p : ℕ} (hp : p ∈ QX Bmark k X i) :
    p.Prime :=
  (Finset.mem_filter.mp hp).2.1

lemma QX_disjoint {Bmark : ℝ} (hB : 0 < Bmark) {k : ℕ} {X : ℝ} (hL : 2 ≤ Real.log X)
    {i j : Fin k} (hij : i ≠ j) :
    Disjoint (QX Bmark k X i) (QX Bmark k X j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have hpi' := (Finset.mem_filter.mp hpi).2
  have hpj' := (Finset.mem_filter.mp hpj).2
  have hL1 : 1 < Real.log X := by linarith
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hexp := Real.rpow_lt_rpow_of_exponent_lt hL1 (expMark_step hB hlt)
    have hlo : (Real.log X) ^ expMark Bmark j < 2 * (Real.log X) ^ expMark Bmark j := by
      have hp0 : 0 < (Real.log X) ^ expMark Bmark j := Real.rpow_pos_of_pos (by linarith) _
      linarith
    linarith [hpi'.2.2, hpj'.2.1, hexp, hlo]
  · have hexp := Real.rpow_lt_rpow_of_exponent_lt hL1 (expMark_step hB hgt)
    have hlo : (Real.log X) ^ expMark Bmark i < 2 * (Real.log X) ^ expMark Bmark i := by
      have hp0 : 0 < (Real.log X) ^ expMark Bmark i := Real.rpow_pos_of_pos (by linarith) _
      linarith
    linarith [hpj'.2.2, hpi'.2.1, hexp, hlo]

private lemma piFinset_injOn {k : ℕ} {P : Fin k → Finset ℕ}
    (hpr : ∀ i p, p ∈ P i → p.Prime)
    (hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j)) :
    Set.InjOn (fun f : Fin k → ℕ => ∏ i : Fin k, f i) ↑(Fintype.piFinset P) := by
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
  have hpf_eq : (∏ i : Fin k, f i).primeFactors = Finset.univ.image f := by
    rw [show (∏ i : Fin k, f i) = ∏ p ∈ Finset.univ.image f, p from
      (Finset.prod_image (f := id) (fun x _ y _ h => hinj_f h)).symm]
    exact Nat.primeFactors_prod hp_f
  have hpg_eq : (∏ i : Fin k, g i).primeFactors = Finset.univ.image g := by
    rw [show (∏ i : Fin k, g i) = ∏ p ∈ Finset.univ.image g, p from
      (Finset.prod_image (f := id) (fun x _ y _ h => hinj_g h)).symm]
    exact Nat.primeFactors_prod hp_g
  have hset : Finset.univ.image f = Finset.univ.image g := by
    change ∏ i : Fin k, f i = ∏ i : Fin k, g i at heq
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

private lemma piFinset_sum_prod {k : ℕ} (P : Fin k → Finset ℕ) (g : Fin k → ℕ → ℝ) :
    (∑ f ∈ Fintype.piFinset P, ∏ i : Fin k, g i (f i)) =
      ∏ i : Fin k, ∑ x ∈ P i, g i x := by
  rw [Finset.prod_sum]
  refine Finset.sum_nbij' (fun f a _ => f a) (fun p i => p i (Finset.mem_univ i)) ?_ ?_ ?_ ?_ ?_
  · intro f hf; exact Finset.mem_pi.mpr fun a _ => Fintype.mem_piFinset.mp hf a
  · intro p hp; exact Fintype.mem_piFinset.mpr fun i => Finset.mem_pi.mp hp i _
  · intro _ _; rfl
  · intro _ _; funext _ _; rfl
  · intro _ _; simp

private lemma prod_primeFactors_mem {k : ℕ} {P : Fin k → Finset ℕ}
    (hpr : ∀ i p, p ∈ P i → p.Prime)
    (hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    {f : Fin k → ℕ} (hf : ∀ i, f i ∈ P i) :
    Squarefree (∏ i : Fin k, f i) ∧
    (∏ i : Fin k, f i).primeFactors = Finset.univ.image f ∧
    (∏ i : Fin k, f i).primeFactors.card = k ∧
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
  have hprodeq : (∏ i : Fin k, f i) = ∏ p ∈ Finset.univ.image f, p :=
    (Finset.prod_image (f := id) (fun x _ y _ h => hinj h)).symm
  have hsq : Squarefree (∏ i : Fin k, f i) := by
    rw [hprodeq]
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_
      (fun p hp' => (hp p hp').prime.irreducible.squarefree)
    intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp a ha) (hp b hb)).mpr hab)
  have hpf : (∏ i : Fin k, f i).primeFactors = Finset.univ.image f := by
    rw [hprodeq]
    exact Nat.primeFactors_prod hp
  have hcard : (∏ i : Fin k, f i).primeFactors.card = k := by
    rw [hpf, Finset.card_image_of_injective _ hinj]
    simp
  exact ⟨hsq, hpf, hcard, hinj⟩

lemma QX_sub_markSet {Bmark : ℝ} (hB : 0 < Bmark) {k : ℕ} {X : ℝ} (hX : 4 ≤ X)
    (hLbig : 2 * ((7 : ℝ) ^ k * Bmark) ≤ Real.log X)
    {N : ℕ} (hXN : X ≤ (N : ℝ)) (hNX : (N : ℝ) ≤ 2 * X) {i : Fin k} {p : ℕ}
    (hp : p ∈ QX Bmark k X i) (hndvd : ¬ p ∣ N) :
    p ∈ markSet Bmark N k i := by
  have hpf := Finset.mem_filter.mp hp
  have hIcc := Finset.mem_Icc.mp hpf.1
  have hprime : p.Prime := hpf.2.1
  have hlo : 2 * (Real.log X) ^ expMark Bmark i < (p : ℝ) := hpf.2.2.1
  have hhi : (p : ℝ) ≤ (Real.log X) ^ (2 * expMark Bmark i) := hpf.2.2.2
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
  have hexp_i : 0 ≤ expMark Bmark i := by unfold expMark; positivity
  have hratio : (Real.log (N : ℝ)) ^ expMark Bmark i ≤ 2 * (Real.log X) ^ expMark Bmark i := by
    have hlog2X : Real.log (N : ℝ) ≤ Real.log X * (1 + 1 / Real.log X) := by
      have h1 := Real.log_le_log hNpos hNX
      rw [Real.log_mul (by norm_num) hXpos.ne'] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      calc Real.log (N : ℝ) ≤ Real.log 2 + Real.log X := h1
        _ ≤ 1 + Real.log X := by linarith
        _ = Real.log X * (1 + 1 / Real.log X) := by field_simp; ring
    have h1 := Real.rpow_le_rpow hLNpos.le hlog2X hexp_i
    rw [Real.mul_rpow hLpos.le (by positivity)] at h1
    have h2 : (1 + 1 / Real.log X) ^ expMark Bmark i ≤ 2 := by
      have hstep : 1 + 1 / Real.log X ≤ Real.exp (1 / Real.log X) := by
        linarith [Real.add_one_le_exp (1 / Real.log X)]
      have h3 : (1 + 1 / Real.log X) ^ expMark Bmark i ≤
          (Real.exp (1 / Real.log X)) ^ expMark Bmark i :=
        Real.rpow_le_rpow (by positivity) hstep hexp_i
      have h4 : (Real.exp (1 / Real.log X)) ^ expMark Bmark i =
          Real.exp (expMark Bmark i / Real.log X) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1; ring
      have hhalf : expMark Bmark i / Real.log X ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hLpos (by norm_num)]
        have := expMark_le_top hB i
        linarith
      have hexphalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact h3.trans (h4 ▸ (Real.exp_le_exp.mpr hhalf).trans hexphalf)
    have hLxpos : 0 ≤ (Real.log X) ^ expMark Bmark i := Real.rpow_nonneg hLpos.le _
    calc (Real.log (N : ℝ)) ^ expMark Bmark i
        ≤ (Real.log X) ^ expMark Bmark i * (1 + 1 / Real.log X) ^ expMark Bmark i := h1
      _ ≤ (Real.log X) ^ expMark Bmark i * 2 := mul_le_mul_of_nonneg_left h2 hLxpos
      _ = 2 * (Real.log X) ^ expMark Bmark i := by ring
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hIcc.1, hp_le_N⟩, hprime, hndvd, ?_, ?_⟩
  · exact lt_of_le_of_lt hratio hlo
  · exact hhi.trans (Real.rpow_le_rpow hLpos.le hLN (by positivity))

lemma AX_props {Bmark : ℝ} (hB1 : 1 ≤ Bmark) {k : ℕ} {X : ℝ} (hX : 4 ≤ X)
    (hLbig : 2 * ((7 : ℝ) ^ k * Bmark) ≤ Real.log X)
    (hLpowX : (Real.log X) ^ (topExp Bmark k) ≤ X) {a : ℕ} (ha : a ∈ AX Bmark k X) :
    (∃ r : Fin k → ℕ, (∀ i : Fin k, (r i).Prime) ∧ Function.Injective r ∧ a = ∏ i : Fin k, r i) ∧
    (a : ℝ) ≤ (Real.log X) ^ (topExp Bmark k) ∧
    (a : ℝ) ≤ 2 * (Real.log X) ^ (topExp Bmark k) ∧
    (1 ≤ a ∧ (a : ℝ) ≤ X) ∧
    (∀ p ∈ a.primeFactors, 2 < p) ∧
    ∀ {N : ℕ}, X ≤ (N : ℝ) → (N : ℝ) ≤ 2 * X → a.Coprime N →
      (1 ≤ a ∧ a ≤ N) ∧ InA Bmark N k a := by
  have hB : 0 < Bmark := by linarith
  obtain ⟨f, hfmem, rfl⟩ := Finset.mem_image.mp ha
  have hf : ∀ i, f i ∈ QX Bmark k X i := fun i => Fintype.mem_piFinset.mp hfmem i
  have hL2 : 2 ≤ Real.log X := by
    have h7k : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hL1 : 1 ≤ Real.log X := by linarith
  have hLpos : 0 < Real.log X := by linarith
  have ⟨hsq, hpf, hcard, hinj⟩ := prod_primeFactors_mem
    (fun i p hp => QX_prime hp) (fun _ _ hij => QX_disjoint hB hL2 hij) hf
  have hbound_exp : ((∏ i : Fin k, f i : ℕ) : ℝ) ≤ (Real.log X) ^ (topExp Bmark k) := by
    rw [Nat.cast_prod]
    calc (∏ i : Fin k, (f i : ℝ))
        ≤ ∏ i : Fin k, (Real.log X) ^ (2 * expMark Bmark i) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => (Finset.mem_filter.mp (hf i)).2.2.2)
      _ = (Real.log X) ^ (∑ i : Fin k, 2 * expMark Bmark i) := by
          rw [← Real.rpow_sum_of_pos hLpos]
      _ = (Real.log X) ^ (topExp Bmark k) := by
          rw [two_mul_sum_expMark_eq]
  have hbound_2 : ((∏ i : Fin k, f i : ℕ) : ℝ) ≤ 2 * (Real.log X) ^ (topExp Bmark k) := by
    have hnn : 0 ≤ (Real.log X) ^ (topExp Bmark k) := by positivity
    linarith
  have hbound_X : ((∏ i : Fin k, f i : ℕ) : ℝ) ≤ X := hbound_exp.trans hLpowX
  have ha1 : 1 ≤ ∏ i : Fin k, f i :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (QX_prime (hf i)).ne_zero)
  have hgt2 : ∀ p ∈ (∏ i : Fin k, f i).primeFactors, 2 < p := by
    intro p hp
    rw [hpf] at hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    have hlo := (Finset.mem_filter.mp (hf i)).2.2.1
    have h1 : (1 : ℝ) ≤ (Real.log X) ^ expMark Bmark i :=
      Real.one_le_rpow hL1 (by unfold expMark; positivity)
    exact_mod_cast (show (2 : ℝ) < (f i : ℝ) by linarith)
  refine ⟨⟨f, fun i => QX_prime (hf i), hinj, rfl⟩, hbound_exp, hbound_2, ⟨ha1, hbound_X⟩, hgt2, ?_⟩
  intro N hXN hNX hcop
  have haN : ∏ i : Fin k, f i ≤ N := by exact_mod_cast (hbound_X.trans hXN)
  refine ⟨⟨ha1, haN⟩, hsq, hcard, ?_⟩
  intro i
  have hsub : (Finset.univ.image f).filter (fun ℓ => ℓ ∈ markSet Bmark N k i) = {f i} := by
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
        have hmark_j := QX_sub_markSet hB hX hLbig hXN hNX (hf j) hf_ndvd
        have hmem_i := Finset.mem_filter.mp hmark
        have hmem_j := Finset.mem_filter.mp hmark_j
        have hL2N : 2 ≤ Real.log (N : ℝ) := hL2.trans (Real.log_le_log (by linarith) hXN)
        have hL1N : 1 < Real.log (N : ℝ) := by linarith
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have hexp := Real.rpow_lt_rpow_of_exponent_lt hL1N (expMark_step hB hlt)
          linarith [hmem_j.2.2.2.2, hmem_i.2.2.2.1, hexp]
        · have hexp := Real.rpow_lt_rpow_of_exponent_lt hL1N (expMark_step hB hgt)
          linarith [hmem_i.2.2.2.2, hmem_j.2.2.2.1, hexp]
    · rintro rfl
      refine ⟨⟨i, rfl⟩, ?_⟩
      have hf_ndvd : ¬ f i ∣ N := fun hd =>
        (QX_prime (hf i)).not_dvd_one
          (hcop.symm ▸ Nat.dvd_gcd hd (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))
      exact QX_sub_markSet hB hX hLbig hXN hNX (hf i) hf_ndvd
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
          intro p _ _
          exact mul_nonneg (Real.log_natCast_nonneg p) (by positivity)
  have hθeq : ∑ p ∈ (Finset.Ioc 0 ⌊2 * y⌋₊).filter Nat.Prime, Real.log (p : ℝ) = Chebyshev.theta (2 * y) :=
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

lemma QX_mass_bounds_gen (β₀ : ℝ) (hβ₀ : β₀ < 1)
    (hLf : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0)
    (β γ : ℝ) (hβγ : β < γ) (k : ℕ) (Bmark : ℝ) (hB1 : 1 ≤ Bmark) (hBβ : 1 + β < Bmark) :
    ∃ X₁ : ℝ, 4 ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X →
      2 * ((7 : ℝ) ^ k * Bmark) ≤ Real.log X ∧
      (Real.log X) ^ (topExp Bmark k) ≤ X ∧
      (∀ i : Fin k, ∑ p ∈ QX Bmark k X i, (1 : ℝ) / (p : ℝ) ≤ 1) ∧
      (∀ i : Fin k, ∀ U : Finset ℕ,
        (U.card : ℝ) ≤ 6 * (Real.log X) ^ (1 + β) / (γ - β) →
        (1 : ℝ) / 2 ≤ ∑ p ∈ QX Bmark k X i \ U, (1 : ℝ) / (p : ℝ)) := by
  have hB : 0 < Bmark := by linarith
  have hδ : 0 < γ - β := sub_pos.mpr hβγ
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
  have h_Lpow : ∀ᶠ X : ℝ in atTop, (Real.log X) ^ (topExp Bmark k) ≤ X := by
    have hO := (isLittleO_log_rpow_rpow_atTop (topExp Bmark k) one_pos).bound one_pos
    filter_upwards [hO, eventually_ge_atTop (1 : ℝ)] with X hX hX1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hX1) _),
      abs_of_nonneg (by positivity), Real.rpow_one, one_mul] at hX
    exact hX
  have h_Udec : ∀ᶠ X : ℝ in atTop,
      (6 / (γ - β)) * (Real.log X) ^ (1 + β - Bmark) ≤ 1 / 100 := by
    have hgap : 0 < Bmark - (1 + β) := by linarith
    have htend := (tendsto_rpow_neg_atTop hgap).comp Real.tendsto_log_atTop
    have hev := htend.eventually (gt_mem_nhds (show (0 : ℝ) < (γ - β) / 600 by positivity))
    filter_upwards [hev] with X hX
    have hexp : -(Bmark - (1 + β)) = 1 + β - Bmark := by ring
    change (Real.log X) ^ (-(Bmark - (1 + β))) < (γ - β) / 600 at hX
    rw [hexp] at hX
    have h1 : (6 / (γ - β)) * (Real.log X) ^ (1 + β - Bmark) ≤ (6 / (γ - β)) * ((γ - β) / 600) :=
      mul_le_mul_of_nonneg_left hX.le (by positivity)
    have h2 : (6 / (γ - β)) * ((γ - β) / 600) = 1 / 100 := by field_simp; ring
    linarith
  have h_L_ev : ∀ᶠ X : ℝ in atTop, 4 ≤ X ∧
      max 100 (2 * ((7 : ℝ) ^ k * Bmark)) ≤ Real.log X ∧
      Y₀ ≤ (Real.log X) ^ Bmark ∧
      (Real.log X) ^ (topExp Bmark k) ≤ X ∧
      (6 / (γ - β)) * (Real.log X) ^ (1 + β - Bmark) ≤ 1 / 100 := by
    have hlog := Real.tendsto_log_atTop
    have hymin := (tendsto_rpow_atTop hB).comp hlog
    filter_upwards [eventually_ge_atTop (4 : ℝ),
      hlog.eventually_ge_atTop (max 100 (2 * ((7 : ℝ) ^ k * Bmark))),
      hymin.eventually_ge_atTop Y₀, h_Lpow, h_Udec] with X hX4 hLbig hY hLp hUd
    exact ⟨hX4, hLbig, hY, hLp, hUd⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp h_L_ev
  refine ⟨max X₁ 4, le_max_right _ _, fun X hX => ?_⟩
  obtain ⟨hX4, hLbig_all, hYmin, hLpow, hUdec⟩ := hX₁ X ((le_max_left _ _).trans hX)
  have hL100 : 100 ≤ Real.log X := (le_max_left _ _).trans hLbig_all
  have hLbig : 2 * ((7 : ℝ) ^ k * Bmark) ≤ Real.log X := (le_max_right _ _).trans hLbig_all
  have hL1 : 1 ≤ Real.log X := by linarith
  have hLpos : 0 < Real.log X := by linarith
  refine ⟨hLbig, hLpow, ?_, ?_⟩
  · intro i
    set y : ℝ := (Real.log X) ^ expMark Bmark i
    have hy_ge : Y₀ ≤ y := hYmin.trans (Real.rpow_le_rpow_of_exponent_le hL1 (expMark_ge_Bmark hB i))
    obtain ⟨hy3, _, _, herr⟩ := hY₀ y hy_ge
    have hQX_sub : QX Bmark k X i ⊆
        (Finset.Icc 1 ⌊y ^ 2⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ)) := by
      intro p hp
      obtain ⟨_, hpr, hlo, hhi⟩ := Finset.mem_filter.mp hp
      have hlo' : y < (p : ℝ) := by linarith [Real.rpow_pos_of_pos hLpos (expMark Bmark i)]
      have hhi' : (p : ℝ) ≤ y ^ 2 := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hLpos.le]; push_cast; rwa [mul_comm]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, Nat.le_floor hhi'⟩, hpr, hlo'⟩
    have hmert := (abs_le.mp (hM y hy3)).2
    have hsum_le : ∑ p ∈ QX Bmark k X i, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Icc 1 ⌊y ^ 2⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hQX_sub (fun _ _ _ => by positivity)
    calc ∑ p ∈ QX Bmark k X i, (1 : ℝ) / (p : ℝ)
        ≤ Real.log 2 + CM * y ^ e * (Real.log y) ^ 2 := hsum_le.trans (by linarith only [hmert])
      _ ≤ 0.7 + 1 / 100 := by linarith only [Real.log_two_lt_d9, herr]
      _ ≤ 1 := by norm_num
  · intro i U hU
    set y : ℝ := (Real.log X) ^ expMark Bmark i
    have hy_ge : Y₀ ≤ y := hYmin.trans (Real.rpow_le_rpow_of_exponent_le hL1 (expMark_ge_Bmark hB i))
    obtain ⟨hy3, hθy, h4log, herr⟩ := hY₀ y hy_ge
    have hy2_le_X : y ^ 2 ≤ X := by
      have hy2_eq : y ^ 2 = (Real.log X) ^ (2 * expMark Bmark i) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
      rw [hy2_eq]
      refine (Real.rpow_le_rpow_of_exponent_le hL1 ?_).trans hLpow
      calc 2 * expMark Bmark i ≤ ∑ j : Fin k, 2 * expMark Bmark j :=
            Finset.single_le_sum (f := fun j : Fin k => 2 * expMark Bmark j)
              (fun j _ => by unfold expMark; positivity) (Finset.mem_univ i)
        _ = topExp Bmark k := two_mul_sum_expMark_eq Bmark k
    have hy2_floor : ⌊y ^ 2⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono hy2_le_X
    let Sfull := (Finset.Icc 1 ⌊y ^ 2⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ))
    let Ssmall := (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ))
    have hS_split : Sfull ⊆ QX Bmark k X i ∪ Ssmall := by
      intro p hp
      obtain ⟨hIcc, hpr, hyp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hIcc
      have hp_le_y2 : (p : ℝ) ≤ y ^ 2 := le_trans (by exact_mod_cast hp2) (Nat.floor_le (by positivity))
      have hp_le_exp2 : (p : ℝ) ≤ (Real.log X) ^ (2 * expMark Bmark i) := by
        have h1 : y ^ 2 = (Real.log X) ^ (2 * expMark Bmark i) := by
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
    have hQX_lo : Real.log 2 - 2 / 100 ≤ ∑ p ∈ QX Bmark k X i, (1 : ℝ) / (p : ℝ) := by
      have h1 : ∑ p ∈ Sfull, (1 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ QX Bmark k X i ∪ Ssmall, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_split (fun _ _ _ => by positivity)
      have h2 : ∑ p ∈ QX Bmark k X i ∪ Ssmall, (1 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ QX Bmark k X i, (1 : ℝ) / (p : ℝ) + ∑ p ∈ Ssmall, (1 : ℝ) / (p : ℝ) :=
        sum_union_le_of_nonneg _ _ (fun p : ℕ => (1 : ℝ) / (p : ℝ)) (fun _ => by positivity)
      linarith only [hfull_lo, h1, h2, hsmall_hi]
    have hU_hi : ∑ p ∈ QX Bmark k X i ∩ U, (1 : ℝ) / (p : ℝ) ≤ 1 / 100 := by
      have hterm : ∀ p ∈ QX Bmark k X i ∩ U, (1 : ℝ) / (p : ℝ) ≤ (Real.log X) ^ (-Bmark) := by
        intro p hp
        have hpQ := (Finset.mem_inter.mp hp).1
        have hlo := (Finset.mem_filter.mp hpQ).2.2.1
        have h1 : (Real.log X) ^ Bmark ≤ (p : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le hL1 (expMark_ge_Bmark hB i)
          have hy0 : 0 ≤ (Real.log X) ^ expMark Bmark i := by positivity
          linarith
        have hLp : 0 < (Real.log X) ^ Bmark := Real.rpow_pos_of_pos hLpos _
        rw [Real.rpow_neg hLpos.le, one_div]
        exact inv_anti₀ hLp h1
      have hcard : ((QX Bmark k X i ∩ U).card : ℝ) ≤ 6 * (Real.log X) ^ (1 + β) / (γ - β) :=
        le_trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) hU
      have hsum : ∑ p ∈ QX Bmark k X i ∩ U, (1 : ℝ) / (p : ℝ) ≤
          (6 * (Real.log X) ^ (1 + β) / (γ - β)) * (Real.log X) ^ (-Bmark) := by
        calc ∑ p ∈ QX Bmark k X i ∩ U, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ QX Bmark k X i ∩ U, (Real.log X) ^ (-Bmark) := Finset.sum_le_sum hterm
          _ = ((QX Bmark k X i ∩ U).card : ℝ) * (Real.log X) ^ (-Bmark) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (6 * (Real.log X) ^ (1 + β) / (γ - β)) * (Real.log X) ^ (-Bmark) :=
                mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hLpos.le _)
      have heq : (6 * (Real.log X) ^ (1 + β) / (γ - β)) * (Real.log X) ^ (-Bmark) =
          (6 / (γ - β)) * (Real.log X) ^ (1 + β - Bmark) := by
        rw [show 6 * (Real.log X) ^ (1 + β) / (γ - β) * (Real.log X) ^ (-Bmark) =
          (6 / (γ - β)) * ((Real.log X) ^ (1 + β) * (Real.log X) ^ (-Bmark)) by ring]
        rw [← Real.rpow_add hLpos]
        congr 2
      exact hsum.trans (heq ▸ hUdec)
    have hpart := Finset.sum_sdiff (s₁ := QX Bmark k X i ∩ U) (s₂ := QX Bmark k X i)
      Finset.inter_subset_left (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
    rw [Finset.sdiff_inter_self_left] at hpart
    linarith only [hQX_lo, hU_hi, hpart, Real.log_two_gt_d9]

lemma noncoprime_mass_small_gen {Bmark γ_bad : ℝ} (hB : 0 < Bmark) {k : ℕ} {X : ℝ}
    (hX : 4 ≤ X) (hL1 : 1 ≤ Real.log X)
    (hdec : 4 * (k : ℝ) * (Real.log X) ^ (1 + γ_bad - Bmark) ≤ 1)
    (hQ1 : ∀ i : Fin k, ∑ p ∈ QX Bmark k X i, (1 : ℝ) / (p : ℝ) ≤ 1)
    {N : ℕ} (hXN : X ≤ (N : ℝ)) (hNX : (N : ℝ) ≤ 2 * X)
    (P' : Fin k → Finset ℕ) (hPsub : ∀ i, P' i ⊆ QX Bmark k X i) :
    ∑ a ∈ ((Fintype.piFinset P').image (fun f => ∏ i : Fin k, f i)).filter
        (fun a : ℕ => ¬ a.Coprime N), (1 : ℝ) / (a : ℝ) ≤ (Real.log X) ^ (-γ_bad) := by
  have hLpos : 0 < Real.log X := by linarith
  let U := (Fintype.piFinset P').image (fun f => ∏ i : Fin k, f i)
  let badPiece : Fin k → Finset (Fin k → ℕ) := fun i =>
    (Fintype.piFinset P').filter (fun f => f i ∈ N.primeFactors)
  have hcov : U.filter (fun a => ¬ a.Coprime N) ⊆
      (Finset.univ.biUnion badPiece).image (fun f => ∏ i : Fin k, f i) := by
    intro a ha
    obtain ⟨haU, hncop⟩ := Finset.mem_filter.mp ha
    obtain ⟨f, hfmem, rfl⟩ := Finset.mem_image.mp haU
    have hf : ∀ i, f i ∈ P' i := fun i => Fintype.mem_piFinset.mp hfmem i
    have hnotall : ¬ ∀ i : Fin k, (f i).Coprime N := fun hall =>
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
      ∑ i : Fin k, ∑ f ∈ badPiece i, (1 : ℝ) / ((∏ j : Fin k, f j : ℕ) : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)).trans ?_
    refine (Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
    exact sum_biUnion_le_of_nonneg Finset.univ badPiece
      (fun f => (1 : ℝ) / ((∏ j : Fin k, f j : ℕ) : ℝ)) (fun _ => by positivity)
  have h_Npf : (N.primeFactors.card : ℝ) ≤ 4 * Real.log X := by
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
  have h_each : ∀ i : Fin k,
      (∑ f ∈ badPiece i, (1 : ℝ) / ((∏ j : Fin k, f j : ℕ) : ℝ)) ≤
        4 * Real.log X * (Real.log X) ^ (-Bmark) := by
    intro i
    let Q' : Fin k → Finset ℕ := fun j => if j = i then N.primeFactors ∩ P' i else P' j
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
    have hcast : ∀ f : Fin k → ℕ, (1 : ℝ) / ((∏ j : Fin k, f j : ℕ) : ℝ) =
        ∏ j : Fin k, (1 : ℝ) / (f j : ℝ) := by
      intro f; simp only [Nat.cast_prod, one_div, Finset.prod_inv_distrib]
    simp_rw [hcast]
    rw [piFinset_sum_prod Q' (fun _ p => (1 : ℝ) / (p : ℝ))]
    have hterm_i : (∑ p ∈ Q' i, (1 : ℝ) / (p : ℝ)) ≤ 4 * Real.log X * (Real.log X) ^ (-Bmark) := by
      have hi_def : Q' i = N.primeFactors ∩ P' i := by simp [Q']
      rw [hi_def]
      have hterm : ∀ p ∈ N.primeFactors ∩ P' i, (1 : ℝ) / (p : ℝ) ≤ (Real.log X) ^ (-Bmark) := by
        intro p hp
        have hpQ := hPsub i (Finset.mem_inter.mp hp).2
        have hlo := (Finset.mem_filter.mp hpQ).2.2.1
        have h1 : (Real.log X) ^ Bmark ≤ (p : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le hL1 (expMark_ge_Bmark hB i)
          have hy0 : 0 ≤ (Real.log X) ^ expMark Bmark i := by positivity
          linarith
        have hLp : 0 < (Real.log X) ^ Bmark := Real.rpow_pos_of_pos hLpos _
        rw [Real.rpow_neg hLpos.le, one_div]
        exact inv_anti₀ hLp h1
      have hcard : ((N.primeFactors ∩ P' i).card : ℝ) ≤ 4 * Real.log X :=
        le_trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) h_Npf
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hLpos.le _)
    have hterm_other : ∀ j : Fin k, j ≠ i → (∑ p ∈ Q' j, (1 : ℝ) / (p : ℝ)) ≤ 1 := by
      intro j hji
      have hj_def : Q' j = P' j := ite_eq_right hji
      rw [hj_def]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (hPsub j) (fun _ _ _ => by positivity)).trans (hQ1 j)
    have hsplit_prod := Finset.mul_prod_erase (s := (Finset.univ : Finset (Fin k)))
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
        ≤ (4 * Real.log X * (Real.log X) ^ (-Bmark)) * 1 :=
          mul_le_mul hterm_i hrest
            (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            (by positivity)
      _ = 4 * Real.log X * (Real.log X) ^ (-Bmark) := mul_one _
  have hsumk : (∑ i : Fin k, ∑ f ∈ badPiece i, (1 : ℝ) / ((∏ j : Fin k, f j : ℕ) : ℝ)) ≤
      4 * (k : ℝ) * Real.log X * (Real.log X) ^ (-Bmark) := by
    calc (∑ i : Fin k, ∑ f ∈ badPiece i, (1 : ℝ) / ((∏ j : Fin k, f j : ℕ) : ℝ))
        ≤ ∑ _i : Fin k, 4 * Real.log X * (Real.log X) ^ (-Bmark) :=
          Finset.sum_le_sum fun i _ => h_each i
      _ = (k : ℝ) * (4 * Real.log X * (Real.log X) ^ (-Bmark)) := by simp
      _ = 4 * (k : ℝ) * Real.log X * (Real.log X) ^ (-Bmark) := by ring
  have hpow : 4 * (k : ℝ) * Real.log X * (Real.log X) ^ (-Bmark) ≤ (Real.log X) ^ (-γ_bad) := by
    have h1 : Real.log X * (Real.log X) ^ (-Bmark) =
        (Real.log X) ^ (1 + γ_bad - Bmark) * (Real.log X) ^ (-γ_bad) := by
      conv_lhs => lhs; rw [← Real.rpow_one (Real.log X)]
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      congr 1; ring
    have hnn : 0 ≤ (Real.log X) ^ (-γ_bad) := by positivity
    calc 4 * (k : ℝ) * Real.log X * (Real.log X) ^ (-Bmark)
        = (4 * (k : ℝ) * (Real.log X) ^ (1 + γ_bad - Bmark)) * (Real.log X) ^ (-γ_bad) := by
            rw [mul_assoc (4 * (k : ℝ)), h1]; ring
      _ ≤ 1 * (Real.log X) ^ (-γ_bad) := mul_le_mul_of_nonneg_right hdec hnn
      _ = (Real.log X) ^ (-γ_bad) := one_mul _
  exact h_le1.trans (hsumk.trans hpow)

private lemma targetSets_card_le (S₀ : Finset ℕ) (h0 : 0 ∉ S₀) (T : ℕ) :
    (S₀.powerset.filter (fun Ts => Ts.card ≤ T)).card ≤ (S₀.card + 1) ^ T := by
  let S₀' : Finset ℕ := insert 0 S₀
  let φ : (Fin T → ℕ) → Finset ℕ := fun f => (Finset.univ.image f).erase 0
  have hsub : S₀.powerset.filter (fun Ts => Ts.card ≤ T) ⊆
      (Fintype.piFinset (fun _ : Fin T => S₀')).image φ := by
    intro Ts hTs
    obtain ⟨hpow, hcard⟩ := Finset.mem_filter.mp hTs
    have hTsS₀ : Ts ⊆ S₀ := Finset.mem_powerset.mp hpow
    let e : Ts ≃ Fin Ts.card := Ts.equivFin
    let f : Fin T → ℕ := fun i =>
      if h : (i : ℕ) < Ts.card then (e.symm ⟨i, h⟩ : ℕ) else 0
    refine Finset.mem_image.mpr ⟨f, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun i => ?_
      dsimp only [f]
      split_ifs with h
      · exact Finset.mem_insert_of_mem (hTsS₀ (e.symm ⟨i, h⟩).2)
      · exact Finset.mem_insert_self 0 S₀
    · ext x
      simp only [φ, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx0, i, rfl⟩
        dsimp only [f] at hx0 ⊢
        split_ifs at hx0 ⊢ with h
        · exact (e.symm ⟨i, h⟩).2
        · exact absurd rfl hx0
      · intro hx
        have hx0 : x ≠ 0 := fun h => h0 (h ▸ hTsS₀ hx)
        refine ⟨hx0, ?_⟩
        let j : Fin Ts.card := e ⟨x, hx⟩
        let i : Fin T := ⟨j.1, lt_of_lt_of_le j.2 hcard⟩
        refine ⟨i, ?_⟩
        dsimp only [f]
        have hi_lt : (i : ℕ) < Ts.card := j.2
        simp only [hi_lt, ↓reduceDIte]
        have heq : (⟨(i : ℕ), hi_lt⟩ : Fin Ts.card) = j := rfl
        rw [heq]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  calc (S₀.powerset.filter (fun Ts => Ts.card ≤ T)).card
      ≤ ((Fintype.piFinset (fun _ : Fin T => S₀')).image φ).card := Finset.card_le_card hsub
    _ ≤ (Fintype.piFinset (fun _ : Fin T => S₀')).card := Finset.card_image_le
    _ = ∏ _i : Fin T, S₀'.card := Fintype.card_piFinset _
    _ = S₀'.card ^ T := by simp
    _ = (S₀.card + 1) ^ T := by rw [Finset.card_insert_of_notMem h0]

private lemma potential_crush {X β γ γ_bad C_bad : ℝ} {k T : ℕ}
    (hX : 4 ≤ X) (hLpos : 0 < Real.log X) (hlogL_pos : 0 < Real.log (Real.log X))
    (hβγ : β < γ) (hγ_bad : β + (γ - β) / 3 < γ_bad) (hC_bad : 0 ≤ C_bad) (hT1 : 1 ≤ T)
    (hconst_le : 4 * ((2 : ℝ) ^ k * (1 + C_bad)) ≤
      (Real.log X) ^ (((γ_bad - β) - (γ - β) / 3) / 2))
    (hlin_lt : ((γ - β) / 3 + ((γ_bad - β) - (γ - β) / 3) / 2) * Real.log (Real.log X) + 4 <
      (3 * ((γ_bad - β) - (γ - β) / 3) / (γ - β)) * Real.log X) :
    let L := Real.log X
    let m := ⌊6 * (T : ℝ) * L / ((γ - β) * Real.log L)⌋₊
    let lam := 1 / ((2 : ℝ) ^ k * (1 + C_bad) * L ^ (-(γ_bad - β)))
    ((3 * X) ^ T * (2 : ℝ) ^ m) ^ 2 < lam ^ m := by
  intro L m lam
  have hXpos : 0 < X := by linarith
  have hδ : 0 < γ - β := sub_pos.mpr hβγ
  let δ : ℝ := γ - β
  let ε : ℝ := (γ_bad - β) - δ / 3
  have hε : 0 < ε := by dsimp only [ε, δ]; linarith
  let c : ℝ := δ / 3 + ε / 2
  have hc_pos : 0 < c := by dsimp only [c, δ]; linarith
  let η : ℝ := 3 * ε / δ
  have hlam4 : L ^ c ≤ lam / 4 := by
    have hpos4 : 0 < 4 * ((2 : ℝ) ^ k * (1 + C_bad)) := by positivity
    have hlam_eq : lam / 4 = L ^ (γ_bad - β) / (4 * ((2 : ℝ) ^ k * (1 + C_bad))) := by
      dsimp only [lam, L]
      rw [Real.rpow_neg hLpos.le]
      field_simp
    rw [hlam_eq, le_div_iff₀ hpos4]
    have hpow_eq : L ^ c * L ^ (ε / 2) = L ^ (γ_bad - β) := by
      rw [← Real.rpow_add hLpos]
      congr 1; dsimp only [c, ε, δ]; ring
    calc L ^ c * (4 * ((2 : ℝ) ^ k * (1 + C_bad)))
        ≤ L ^ c * L ^ (ε / 2) := mul_le_mul_of_nonneg_left hconst_le (Real.rpow_nonneg hLpos.le _)
      _ = L ^ (γ_bad - β) := hpow_eq
  have h3X_exp : 3 * X ≤ Real.exp (L + 2) := by
    have h3e2 : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [h1, h2]
    rw [Real.exp_add, Real.exp_log hXpos]
    nlinarith only [h3e2, hXpos]
  have hLHS : (3 * X) ^ (2 * T) ≤ Real.exp (2 * (T : ℝ) * (L + 2)) := by
    have h1 : (3 * X) ^ (2 * T) ≤ (Real.exp (L + 2)) ^ (2 * T) :=
      pow_le_pow_left₀ (by positivity) h3X_exp (2 * T)
    rw [← Real.exp_nat_mul] at h1
    convert h1 using 2
    push_cast; ring
  have hRHS : Real.exp ((m : ℝ) * (c * Real.log L)) ≤ (lam / 4) ^ m := by
    have h1 : Real.exp ((m : ℝ) * (c * Real.log L)) = (L ^ c) ^ m := by
      rw [← Real.rpow_natCast (L ^ c) m, ← Real.rpow_mul hLpos.le, Real.rpow_def_of_pos hLpos]
      congr 1; ring
    rw [h1]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hLpos.le _) hlam4 m
  have hexp_lt : 2 * (T : ℝ) * (L + 2) < (m : ℝ) * (c * Real.log L) := by
    have hm_gt : 6 * (T : ℝ) * L / (δ * Real.log L) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_mul : 6 * (T : ℝ) * L < ((m : ℝ) + 1) * (δ * Real.log L) :=
      (div_lt_iff₀ (mul_pos hδ hlogL_pos)).mp hm_gt
    have hδ_ne : δ ≠ 0 := hδ.ne'
    have hm_c : (6 * c / δ) * ((T : ℝ) * L) < ((m : ℝ) + 1) * (c * Real.log L) := by
      have hcd : 0 < c / δ := div_pos hc_pos hδ
      have h1 := mul_lt_mul_of_pos_left hm_mul hcd
      have hL_eq : c / δ * (6 * (T : ℝ) * L) = (6 * c / δ) * ((T : ℝ) * L) := by ring
      have hR_eq : c / δ * (((m : ℝ) + 1) * (δ * Real.log L)) = ((m : ℝ) + 1) * (c * Real.log L) := by
        field_simp [hδ_ne]
      linarith only [h1, hL_eq, hR_eq]
    have h6c : 6 * c / δ = 2 + η := by
      dsimp only [c, η]
      field_simp [hδ_ne]; ring
    rw [h6c] at hm_c
    have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
    have hcLog_nn : 0 ≤ c * Real.log L := mul_nonneg hc_pos.le hlogL_pos.le
    have h1 : c * Real.log L ≤ (T : ℝ) * (c * Real.log L) := by nlinarith only [hT_ge1, hcLog_nn]
    have h2 : (T : ℝ) * (c * Real.log L + 4) < (T : ℝ) * (η * L) :=
      mul_lt_mul_of_pos_left hlin_lt hT_pos
    nlinarith only [hm_c, h1, h2]
  have hstep : (3 * X) ^ (2 * T) < (lam / 4) ^ m :=
    hLHS.trans_lt ((Real.exp_lt_exp.mpr hexp_lt).trans_le hRHS)
  have h4m : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hmul := mul_lt_mul_of_pos_right hstep h4m
  have hL_eq : ((3 * X) ^ T * (2 : ℝ) ^ m) ^ 2 = (3 * X) ^ (2 * T) * (4 : ℝ) ^ m := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm T 2, show (2 : ℝ) ^ (m * 2) = ((2 : ℝ) ^ 2) ^ m by
      rw [← pow_mul, mul_comm]]
    norm_num
  have hR_eq : (lam / 4) ^ m * (4 : ℝ) ^ m = lam ^ m := by
    rw [← mul_pow]; field_simp
  linarith only [hmul, hL_eq, hR_eq]

theorem greedy_list_abstract (β₀ : ℝ) (hβ₀ : β₀ < 1)
    (hLf : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0)
    (β γ : ℝ) (hβ : 0 ≤ β) (hβγ : β < γ) (k : ℕ) (hk : 1 ≤ k)
    (Bmark γ_bad C_bad : ℝ) (hB1 : 1 ≤ Bmark)
    (hBβ : 1 + β < Bmark) (hBγ : 1 + γ_bad < Bmark)
    (hγ_bad : β + (γ - β) / 3 < γ_bad) (hC_bad : 0 ≤ C_bad)
    (fail : ℕ → ℕ → Prop)
    (hBad : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∑ a ∈ ((Finset.Icc 1 N).filter (InA Bmark N k)).filter (fun a => fail N a),
        (1 : ℝ) / (a : ℝ) ≤ C_bad * (Real.log (N : ℝ)) ^ (-γ_bad)) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ T : ℕ, 1 ≤ T → (T : ℝ) ≤ (Real.log X) ^ β →
      ∃ Ls : Finset ℕ,
        (Ls.card : ℝ) ≤ 6 * (T : ℝ) * Real.log X / ((γ - β) * Real.log (Real.log X)) ∧
        (∀ a ∈ Ls, ∃ r : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (r i)) ∧
          Function.Injective r ∧ a = ∏ i : Fin k, r i) ∧
        (∀ a ∈ Ls, (a : ℝ) ≤ 2 * (Real.log X) ^ ((2 * Bmark) * ((7 : ℝ) ^ (k : ℝ) - 1) / 6)) ∧
        (∀ a ∈ Ls, ∀ b ∈ Ls, a ≠ b → Nat.Coprime a b) ∧
        (∀ a ∈ Ls, ∀ p ∈ a.primeFactors, 2 < p) ∧
        (∀ Ts : Finset ℕ, (∀ N ∈ Ts, Even N ∧ X ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * X) →
          (Ts.card : ℝ) ≤ (T : ℝ) →
          ∃ G : Finset ℕ, G ⊆ Ls ∧ 2 * G.card > Ls.card ∧
            (∀ a ∈ G, ∀ N ∈ Ts, Nat.Coprime a N) ∧
            (∀ a ∈ G, ∀ N ∈ Ts, ¬ fail N a)) := by
  have hB : 0 < Bmark := by linarith
  have hδ : 0 < γ - β := sub_pos.mpr hβγ
  have hγ_bad_pos : 0 < γ_bad := by linarith
  have hγ_diff_pos : 0 < γ_bad - β := by linarith
  let δ : ℝ := γ - β
  let ε : ℝ := (γ_bad - β) - δ / 3
  have hε : 0 < ε := by dsimp only [ε, δ]; linarith
  let c : ℝ := δ / 3 + ε / 2
  have hc_pos : 0 < c := by dsimp only [c, δ]; linarith
  let η : ℝ := 3 * ε / δ
  have hη_pos : 0 < η := div_pos (by linarith) hδ
  obtain ⟨X₁, hX₁_ge4, hQmass⟩ := QX_mass_bounds_gen β₀ hβ₀ hLf β γ hβγ k Bmark hB1 hBβ
  obtain ⟨N₀, hN₀⟩ := hBad
  have h_ncop_ev : ∀ᶠ X : ℝ in atTop,
      4 * (k : ℝ) * (Real.log X) ^ (1 + γ_bad - Bmark) ≤ 1 := by
    have hgap : 0 < Bmark - (1 + γ_bad) := by linarith
    have htend := (tendsto_rpow_neg_atTop hgap).comp Real.tendsto_log_atTop
    have hev := htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * (k : ℝ) + 1) by positivity))
    filter_upwards [hev] with X hX
    have hexp : -(Bmark - (1 + γ_bad)) = 1 + γ_bad - Bmark := by ring
    change (Real.log X) ^ (-(Bmark - (1 + γ_bad))) < 1 / (4 * (k : ℝ) + 1) at hX
    rw [hexp] at hX
    have h1 : 4 * (k : ℝ) * (Real.log X) ^ (1 + γ_bad - Bmark) ≤
        4 * (k : ℝ) * (1 / (4 * (k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hX.le (by positivity)
    have h2 : 4 * (k : ℝ) * (1 / (4 * (k : ℝ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    exact h1.trans h2
  have h_pbad_ev : ∀ᶠ X : ℝ in atTop,
      (2 : ℝ) ^ k * (1 + C_bad) * (Real.log X) ^ (-(γ_bad - β)) ≤ 1 / 8 := by
    have htend := (tendsto_rpow_neg_atTop hγ_diff_pos).comp Real.tendsto_log_atTop
    have hCpos : 0 < (2 : ℝ) ^ k * (1 + C_bad) := by positivity
    have hev := htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (8 * ((2 : ℝ) ^ k * (1 + C_bad))) by positivity))
    filter_upwards [hev] with X hX
    change (Real.log X) ^ (-(γ_bad - β)) < 1 / (8 * ((2 : ℝ) ^ k * (1 + C_bad))) at hX
    have h1 : (2 : ℝ) ^ k * (1 + C_bad) * (Real.log X) ^ (-(γ_bad - β)) ≤
        (2 : ℝ) ^ k * (1 + C_bad) * (1 / (8 * ((2 : ℝ) ^ k * (1 + C_bad)))) :=
      mul_le_mul_of_nonneg_left hX.le hCpos.le
    have h2 : (2 : ℝ) ^ k * (1 + C_bad) * (1 / (8 * ((2 : ℝ) ^ k * (1 + C_bad)))) = 1 / 8 := by
      field_simp
    linarith
  have h_const_ev : ∀ᶠ X : ℝ in atTop,
      4 * ((2 : ℝ) ^ k * (1 + C_bad)) ≤ (Real.log X) ^ (ε / 2) := by
    have htend := (tendsto_rpow_atTop (show 0 < ε / 2 by positivity)).comp Real.tendsto_log_atTop
    exact htend.eventually_ge_atTop (4 * ((2 : ℝ) ^ k * (1 + C_bad)))
  have h_lin_ev : ∀ᶠ X : ℝ in atTop,
      c * Real.log (Real.log X) + 4 < η * Real.log X := by
    have hO := (isLittleO_log_rpow_atTop one_pos).bound (show 0 < η / (2 * c) by positivity)
    have hcomp := Real.tendsto_log_atTop.eventually hO
    have hbig := Real.tendsto_log_atTop.eventually_ge_atTop (max 10 (16 / η))
    filter_upwards [hcomp, hbig] with X hX hL
    have hL10 : 10 ≤ Real.log X := (le_max_left _ _).trans hL
    have hLη : 16 / η ≤ Real.log X := (le_max_right _ _).trans hL
    have hL1 : 1 ≤ Real.log X := by linarith
    have hlogL_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hL1
    change ‖Real.log (Real.log X)‖ ≤ η / (2 * c) * ‖(Real.log X) ^ (1 : ℝ)‖ at hX
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogL_nn, Real.rpow_one,
      abs_of_nonneg (by linarith)] at hX
    have h1 : c * Real.log (Real.log X) ≤ (η / 2) * Real.log X := by
      calc c * Real.log (Real.log X) ≤ c * (η / (2 * c) * Real.log X) :=
            mul_le_mul_of_nonneg_left hX hc_pos.le
        _ = (η / 2) * Real.log X := by field_simp
    have h2 : 4 < (η / 2) * Real.log X := by
      have h3 : 16 ≤ Real.log X * η := (div_le_iff₀ hη_pos).mp hLη
      linarith
    linarith
  have h_all : ∀ᶠ X : ℝ in atTop,
      X₁ ≤ X ∧ (N₀ : ℝ) ≤ X ∧ Real.exp 100 ≤ Real.log X ∧
      4 * (k : ℝ) * (Real.log X) ^ (1 + γ_bad - Bmark) ≤ 1 ∧
      (2 : ℝ) ^ k * (1 + C_bad) * (Real.log X) ^ (-(γ_bad - β)) ≤ 1 / 8 ∧
      4 * ((2 : ℝ) ^ k * (1 + C_bad)) ≤ (Real.log X) ^ (ε / 2) ∧
      c * Real.log (Real.log X) + 4 < η * Real.log X := by
    filter_upwards [eventually_ge_atTop X₁, eventually_ge_atTop (N₀ : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 100),
      h_ncop_ev, h_pbad_ev, h_const_ev, h_lin_ev] with X h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp h_all
  refine ⟨X₀, fun X hX T hT1 hTβ => ?_⟩
  obtain ⟨hXX₁, hXN₀, hLexp, hncop_dec, hpbad_le, hconst_le, hlin_lt⟩ := hX₀ X hX
  have hX4 : 4 ≤ X := hX₁_ge4.trans hXX₁
  have hXpos : 0 < X := by linarith
  let L : ℝ := Real.log X
  have hL100 : 100 ≤ L := by
    have : (100 : ℝ) + 1 ≤ Real.exp 100 := Real.add_one_le_exp 100
    linarith
  have hL2 : 2 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hlogL1 : 1 ≤ Real.log L := by
    have he : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hLpos).mpr he
  have hlogL_pos : 0 < Real.log L := by linarith
  obtain ⟨hLbig, hLpowX, hQ1, hQ_sub⟩ := hQmass X hXX₁
  let m : ℕ := ⌊6 * (T : ℝ) * L / (δ * Real.log L)⌋₊
  let S₀ : Finset ℕ := (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter Even
  let 𝔗 : Finset (Finset ℕ) := S₀.powerset.filter (fun Ts => Ts.card ≤ T)
  let failsSet : ℕ → Finset ℕ → Prop := fun a Ts => ∃ N ∈ Ts, ¬ a.Coprime N ∨ fail N a
  let p_bad : ℝ := (2 : ℝ) ^ k * (1 + C_bad) * L ^ (-(γ_bad - β))
  have hpbad_pos : 0 < p_bad := by dsimp only [p_bad]; positivity
  have hpbad_le8 : p_bad ≤ 1 / 8 := hpbad_le
  let lam : ℝ := 1 / p_bad
  have hlam_ge8 : 8 ≤ lam := by
    dsimp only [lam]
    rw [le_div_iff₀ hpbad_pos]
    linarith
  have hlam_ge1 : 1 ≤ lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hS₀_zero : 0 ∉ S₀ := by
    intro h0
    have hIcc := (Finset.mem_filter.mp h0).1
    have hge := (Finset.mem_Icc.mp hIcc).1
    have : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro hc
      have := Nat.le_ceil X
      rw [hc, Nat.cast_zero] at this
      linarith)
    omega
  have h𝔗_card : (𝔗.card : ℝ) ≤ (3 * X) ^ T := by
    have h1 : 𝔗.card ≤ (S₀.card + 1) ^ T := targetSets_card_le S₀ hS₀_zero T
    have hS0 : (S₀.card : ℝ) + 1 ≤ 3 * X := by
      have hle : S₀.card ≤ ⌊2 * X⌋₊ + 1 := by
        calc S₀.card ≤ (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).card := Finset.card_filter_le _ _
          _ ≤ (Finset.Icc 0 ⌊2 * X⌋₊).card :=
                Finset.card_le_card (Finset.Icc_subset_Icc_left (Nat.zero_le _))
          _ = ⌊2 * X⌋₊ + 1 := by simp [Nat.card_Icc]
      have hfl : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by positivity)
      have hcast : (S₀.card : ℝ) ≤ (⌊2 * X⌋₊ : ℝ) + 1 := by exact_mod_cast hle
      linarith
    have hcast1 : (𝔗.card : ℝ) ≤ ((S₀.card : ℝ) + 1) ^ T := by exact_mod_cast h1
    exact hcast1.trans (pow_le_pow_left₀ (by positivity) hS0 T)
  have hInd : ∀ t : ℕ, t ≤ m → ∃ Ls used : Finset ℕ,
      Ls.card = t ∧ Ls ⊆ AX Bmark k X ∧
      (∀ a ∈ Ls, ∀ b ∈ Ls, a ≠ b → a.Coprime b) ∧
      (∀ a ∈ Ls, a.primeFactors ⊆ used) ∧
      (∀ i : Fin k, (used ∩ QX Bmark k X i).card ≤ t) ∧
      (∑ Ts ∈ 𝔗, lam ^ ((Ls.filter (fun a => failsSet a Ts)).card)) ≤
        (3 * X) ^ T * (2 : ℝ) ^ t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨∅, ∅, rfl, Finset.empty_subset _, by simp, by simp, by simp, ?_⟩
      simp only [Finset.filter_empty, Finset.card_empty, pow_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      exact h𝔗_card
    | succ t ih =>
      intro htm
      obtain ⟨Ls, used, hcard, hAX, hcop, hpf_used, hused_i, hPhi⟩ := ih (Nat.le_of_succ_le htm)
      let P' : Fin k → Finset ℕ := fun i => QX Bmark k X i \ used
      let Ut : Finset ℕ := (Fintype.piFinset P').image (fun f => ∏ i : Fin k, f i)
      have hPsub : ∀ i, P' i ⊆ QX Bmark k X i := fun i => Finset.sdiff_subset
      have hUt_mass : (1 / 2 : ℝ) ^ k ≤ ∑ a ∈ Ut, (1 : ℝ) / (a : ℝ) := by
        have hinjOn : Set.InjOn (fun f : Fin k → ℕ => ∏ i : Fin k, f i) ↑(Fintype.piFinset P') :=
          piFinset_injOn (fun i p hp => QX_prime (hPsub i hp))
            (fun i j hij => (QX_disjoint hB hL2 hij).mono (hPsub i) (hPsub j))
        have hsum_eq : ∑ a ∈ Ut, (1 : ℝ) / (a : ℝ) =
            ∑ f ∈ Fintype.piFinset P', (1 : ℝ) / ((∏ i : Fin k, f i : ℕ) : ℝ) :=
          Finset.sum_image (fun x hx y hy hxy => hinjOn hx hy hxy)
        have hcast : ∀ f : Fin k → ℕ, (1 : ℝ) / ((∏ i : Fin k, f i : ℕ) : ℝ) =
            ∏ i : Fin k, (1 : ℝ) / (f i : ℝ) := by
          intro f; simp only [Nat.cast_prod, one_div, Finset.prod_inv_distrib]
        rw [hsum_eq]
        simp_rw [hcast]
        rw [piFinset_sum_prod P' (fun _ p => (1 : ℝ) / (p : ℝ))]
        have hlow : ∀ i : Fin k, (1 / 2 : ℝ) ≤ ∑ p ∈ P' i, (1 : ℝ) / (p : ℝ) := by
          intro i
          have hUi : ((used ∩ QX Bmark k X i).card : ℝ) ≤ 6 * L ^ (1 + β) / (γ - β) := by
            have h1 : (used ∩ QX Bmark k X i).card ≤ m := (hused_i i).trans (Nat.le_of_succ_le htm)
            have h2 : (m : ℝ) ≤ 6 * (T : ℝ) * L / (δ * Real.log L) :=
              Nat.floor_le (div_nonneg (by positivity) (mul_pos hδ hlogL_pos).le)
            have h3 : 6 * (T : ℝ) * L / (δ * Real.log L) ≤ 6 * (T : ℝ) * L / δ := by
              rw [← div_div]
              exact div_le_self (div_nonneg (by positivity) hδ.le) hlogL1
            have h4 : 6 * (T : ℝ) * L / δ ≤ 6 * L ^ (1 + β) / δ := by
              have hTL : (T : ℝ) * L ≤ L ^ (1 + β) := by
                rw [Real.rpow_add hLpos, Real.rpow_one, mul_comm (L : ℝ)]
                exact mul_le_mul_of_nonneg_right hTβ hLpos.le
              have : 6 * ((T : ℝ) * L) ≤ 6 * L ^ (1 + β) := by linarith
              calc 6 * (T : ℝ) * L / δ = 6 * ((T : ℝ) * L) / δ := by ring
                _ ≤ 6 * L ^ (1 + β) / δ := div_le_div_of_nonneg_right this hδ.le
            exact (by exact_mod_cast h1 : ((used ∩ QX Bmark k X i).card : ℝ) ≤ m).trans
              (h2.trans (h3.trans h4))
          have hdiff : QX Bmark k X i \ (used ∩ QX Bmark k X i) = P' i := by
            ext p; simp only [P', Finset.mem_sdiff, Finset.mem_inter]; tauto
          rw [← hdiff]
          exact hQ_sub i (used ∩ QX Bmark k X i) hUi
        calc (1 / 2 : ℝ) ^ k = ∏ _i : Fin k, (1 / 2 : ℝ) := by simp
          _ ≤ ∏ i : Fin k, ∑ p ∈ P' i, (1 : ℝ) / (p : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hlow i)
      have hUt_pos : 0 < ∑ a ∈ Ut, (1 : ℝ) / (a : ℝ) := lt_of_lt_of_le (by positivity) hUt_mass
      have hUt_not_in_Ls : ∀ a ∈ Ut, a ∉ Ls := by
        intro a ha haLs
        obtain ⟨f, hfmem, rfl⟩ := Finset.mem_image.mp ha
        have hf : ∀ i, f i ∈ P' i := fun i => Fintype.mem_piFinset.mp hfmem i
        have ⟨_, hpf_eq, _, _⟩ := prod_primeFactors_mem
          (fun i p hp => QX_prime (hPsub i hp))
          (fun i j hij => (QX_disjoint hB hL2 hij).mono (hPsub i) (hPsub j)) hf
        let i₀ : Fin k := ⟨0, hk⟩
        have hmem_pf : f i₀ ∈ (∏ i : Fin k, f i).primeFactors := by
          rw [hpf_eq]; exact Finset.mem_image_of_mem f (Finset.mem_univ i₀)
        have hnot_used : f i₀ ∉ used := (Finset.mem_sdiff.mp (hf i₀)).2
        exact hnot_used (hpf_used _ haLs hmem_pf)
      have hBadTs : ∀ Ts ∈ 𝔗,
          ∑ a ∈ Ut.filter (fun a => failsSet a Ts), (1 : ℝ) / (a : ℝ) ≤
            p_bad * (∑ a ∈ Ut, (1 : ℝ) / (a : ℝ)) := by
        intro Ts hTs
        obtain ⟨hTs_pow, hTs_card⟩ := Finset.mem_filter.mp hTs
        have hTs_sub : Ts ⊆ S₀ := Finset.mem_powerset.mp hTs_pow
        have hcovTs : Ut.filter (fun a => failsSet a Ts) ⊆
            Ts.biUnion (fun N => Ut.filter (fun a => ¬ a.Coprime N ∨ fail N a)) := by
          intro a ha
          obtain ⟨haU, N, hN, hbadN⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_biUnion.mpr ⟨N, hN, Finset.mem_filter.mpr ⟨haU, hbadN⟩⟩
        have hEachN : ∀ N ∈ Ts,
            ∑ a ∈ Ut.filter (fun a => ¬ a.Coprime N ∨ fail N a), (1 : ℝ) / (a : ℝ) ≤
              (1 + C_bad) * L ^ (-γ_bad) := by
          intro N hN
          have hNS₀ : N ∈ S₀ := hTs_sub hN
          obtain ⟨hNIcc, hNeven⟩ := Finset.mem_filter.mp hNS₀
          obtain ⟨hNlo, hNhi⟩ := Finset.mem_Icc.mp hNIcc
          have hXN : X ≤ (N : ℝ) := Nat.ceil_le.mp hNlo
          have hNX : (N : ℝ) ≤ 2 * X := le_trans (by exact_mod_cast hNhi) (Nat.floor_le (by positivity))
          have hNN₀ : N₀ ≤ N := by exact_mod_cast (hXN₀.trans hXN)
          have hSplit : Ut.filter (fun a => ¬ a.Coprime N ∨ fail N a) ⊆
              Ut.filter (fun a => ¬ a.Coprime N) ∪
              Ut.filter (fun a => a.Coprime N ∧ fail N a) := by
            intro a ha
            obtain ⟨haU, hfa⟩ := Finset.mem_filter.mp ha
            by_cases hc : a.Coprime N
            · rcases hfa with hnc | hf
              · exact absurd hc hnc
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haU, hc, hf⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haU, hc⟩)
          have hpiece1 : ∑ a ∈ Ut.filter (fun a => ¬ a.Coprime N), (1 : ℝ) / (a : ℝ) ≤
              L ^ (-γ_bad) :=
            noncoprime_mass_small_gen hB hX4 hL1 hncop_dec hQ1 hXN hNX P' hPsub
          have hpiece2_sub : Ut.filter (fun a => a.Coprime N ∧ fail N a) ⊆
              ((Finset.Icc 1 N).filter (InA Bmark N k)).filter (fun a => fail N a) := by
            intro a ha
            obtain ⟨haU, hc, hfa⟩ := Finset.mem_filter.mp ha
            have haAX : a ∈ AX Bmark k X := by
              obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp haU
              exact Finset.mem_image.mpr
                ⟨f, Fintype.mem_piFinset.mpr fun i => hPsub i (Fintype.mem_piFinset.mp hf i), rfl⟩
            have hInA := (AX_props hB1 hX4 hLbig hLpowX haAX).2.2.2.2.2 hXN hNX hc
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hInA.1, hInA.2⟩, hfa⟩
          have hpiece2 : ∑ a ∈ Ut.filter (fun a => a.Coprime N ∧ fail N a), (1 : ℝ) / (a : ℝ) ≤
              C_bad * L ^ (-γ_bad) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hpiece2_sub (fun _ _ _ => by positivity)).trans ?_
            refine (hN₀ N hNN₀ hNeven).trans ?_
            have hmono := Real.rpow_le_rpow_of_nonpos hLpos (Real.log_le_log hXpos hXN) (by linarith : -γ_bad ≤ 0)
            exact mul_le_mul_of_nonneg_left hmono hC_bad
          have hU_le := (Finset.sum_le_sum_of_subset_of_nonneg hSplit (fun _ _ _ => by positivity)).trans
            (sum_union_le_of_nonneg _ _ (fun a : ℕ => (1 : ℝ) / (a : ℝ)) (fun _ => by positivity))
          linarith only [hU_le, hpiece1, hpiece2]
        have hTs_sum : ∑ a ∈ Ut.filter (fun a => failsSet a Ts), (1 : ℝ) / (a : ℝ) ≤
            (1 + C_bad) * L ^ (-(γ_bad - β)) := by
          have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hcovTs (fun _ _ _ => by positivity)).trans
            (sum_biUnion_le_of_nonneg Ts (fun N => Ut.filter (fun a => ¬ a.Coprime N ∨ fail N a))
              (fun a => (1 : ℝ) / (a : ℝ)) (fun _ => by positivity))
          have h2 : ∑ N ∈ Ts, ∑ a ∈ Ut.filter (fun a => ¬ a.Coprime N ∨ fail N a), (1 : ℝ) / (a : ℝ) ≤
              (Ts.card : ℝ) * ((1 + C_bad) * L ^ (-γ_bad)) := by
            calc ∑ N ∈ Ts, ∑ a ∈ Ut.filter (fun a => ¬ a.Coprime N ∨ fail N a), (1 : ℝ) / (a : ℝ)
                ≤ ∑ _N ∈ Ts, (1 + C_bad) * L ^ (-γ_bad) := Finset.sum_le_sum hEachN
              _ = (Ts.card : ℝ) * ((1 + C_bad) * L ^ (-γ_bad)) := by rw [Finset.sum_const, nsmul_eq_mul]
          have h3 : (Ts.card : ℝ) ≤ L ^ β :=
            (by exact_mod_cast hTs_card : (Ts.card : ℝ) ≤ (T : ℝ)).trans hTβ
          have h4 : (Ts.card : ℝ) * ((1 + C_bad) * L ^ (-γ_bad)) ≤
              L ^ β * ((1 + C_bad) * L ^ (-γ_bad)) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
          have h5 : L ^ β * ((1 + C_bad) * L ^ (-γ_bad)) = (1 + C_bad) * L ^ (-(γ_bad - β)) := by
            rw [show L ^ β * ((1 + C_bad) * L ^ (-γ_bad)) = (1 + C_bad) * (L ^ β * L ^ (-γ_bad)) by ring]
            rw [← Real.rpow_add hLpos]
            congr 2; ring
          exact h1.trans (h2.trans (h4.trans h5.le))
        have hpeq : (1 + C_bad) * L ^ (-(γ_bad - β)) = p_bad * (1 / 2 : ℝ) ^ k := by
          dsimp only [p_bad]
          have h2k : ((2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ k) = 1 := by
            rw [← mul_pow]; norm_num
          calc (1 + C_bad) * L ^ (-(γ_bad - β))
              = 1 * ((1 + C_bad) * L ^ (-(γ_bad - β))) := (one_mul _).symm
            _ = ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * ((1 + C_bad) * L ^ (-(γ_bad - β))) := by rw [h2k]
            _ = (2 : ℝ) ^ k * (1 + C_bad) * L ^ (-(γ_bad - β)) * (1 / 2 : ℝ) ^ k := by ring
        calc ∑ a ∈ Ut.filter (fun a => failsSet a Ts), (1 : ℝ) / (a : ℝ)
            ≤ p_bad * (1 / 2 : ℝ) ^ k := hpeq ▸ hTs_sum
          _ ≤ p_bad * (∑ a ∈ Ut, (1 : ℝ) / (a : ℝ)) :=
              mul_le_mul_of_nonneg_left hUt_mass hpbad_pos.le
      let Phi : Finset ℕ → ℝ := fun Lset =>
        ∑ Ts ∈ 𝔗, lam ^ ((Lset.filter (fun a => failsSet a Ts)).card)
      have hStepId : ∀ a ∈ Ut, ∀ Ts ∈ 𝔗,
          lam ^ (((insert a Ls).filter (fun b => failsSet b Ts)).card) =
            lam ^ ((Ls.filter (fun b => failsSet b Ts)).card) *
              (1 + (lam - 1) * (if failsSet a Ts then (1 : ℝ) else 0)) := by
        intro a ha Ts _
        have haLs : a ∉ Ls := hUt_not_in_Ls a ha
        rw [Finset.filter_insert]
        split_ifs with hfail
        · have hnot : a ∉ Ls.filter (fun b => failsSet b Ts) :=
            fun hm => haLs (Finset.mem_filter.mp hm).1
          rw [Finset.card_insert_of_notMem hnot, pow_succ]
          ring
        · ring
      have hSwap : (∑ a ∈ Ut, (1 : ℝ) / (a : ℝ) * Phi (insert a Ls)) ≤
          (∑ a ∈ Ut, (1 : ℝ) / (a : ℝ)) * (2 * Phi Ls) := by
        have hlhs : (∑ a ∈ Ut, (1 : ℝ) / (a : ℝ) * Phi (insert a Ls)) =
            ∑ Ts ∈ 𝔗, lam ^ ((Ls.filter (fun b => failsSet b Ts)).card) *
              ((∑ a ∈ Ut, (1 : ℝ) / (a : ℝ)) +
                (lam - 1) * ∑ a ∈ Ut.filter (fun a => failsSet a Ts), (1 : ℝ) / (a : ℝ)) := by
          calc ∑ a ∈ Ut, (1 : ℝ) / (a : ℝ) * Phi (insert a Ls)
              = ∑ a ∈ Ut, ∑ Ts ∈ 𝔗, (1 : ℝ) / (a : ℝ) *
                  (lam ^ ((Ls.filter (fun b => failsSet b Ts)).card) *
                    (1 + (lam - 1) * (if failsSet a Ts then (1 : ℝ) else 0))) := by
                  refine Finset.sum_congr rfl fun a ha => ?_
                  dsimp only [Phi]
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun Ts hTs => ?_
                  rw [hStepId a ha Ts hTs]
            _ = ∑ Ts ∈ 𝔗, ∑ a ∈ Ut, (1 : ℝ) / (a : ℝ) *
                  (lam ^ ((Ls.filter (fun b => failsSet b Ts)).card) *
                    (1 + (lam - 1) * (if failsSet a Ts then (1 : ℝ) else 0))) := Finset.sum_comm
            _ = ∑ Ts ∈ 𝔗, lam ^ ((Ls.filter (fun b => failsSet b Ts)).card) *
                  ((∑ a ∈ Ut, (1 : ℝ) / (a : ℝ)) +
                    (lam - 1) * ∑ a ∈ Ut.filter (fun a => failsSet a Ts), (1 : ℝ) / (a : ℝ)) := by
                  refine Finset.sum_congr rfl fun Ts _ => ?_
                  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  split_ifs <;> ring
        rw [hlhs]
        have hfactor : ∀ Ts ∈ 𝔗,
            (∑ a ∈ Ut, (1 : ℝ) / (a : ℝ)) +
              (lam - 1) * ∑ a ∈ Ut.filter (fun a => failsSet a Ts), (1 : ℝ) / (a : ℝ) ≤
            2 * (∑ a ∈ Ut, (1 : ℝ) / (a : ℝ)) := by
          intro Ts hTs
          have h1 := mul_le_mul_of_nonneg_left (hBadTs Ts hTs) (by linarith : 0 ≤ lam - 1)
          have h2 : (lam - 1) * p_bad = 1 - p_bad := by
            dsimp only [lam]
            field_simp
          nlinarith only [h1, h2, hpbad_pos, hUt_pos]
        calc ∑ Ts ∈ 𝔗, lam ^ ((Ls.filter (fun b => failsSet b Ts)).card) *
                ((∑ a ∈ Ut, (1 : ℝ) / (a : ℝ)) +
                  (lam - 1) * ∑ a ∈ Ut.filter (fun a => failsSet a Ts), (1 : ℝ) / (a : ℝ))
            ≤ ∑ Ts ∈ 𝔗, lam ^ ((Ls.filter (fun b => failsSet b Ts)).card) *
                (2 * (∑ a ∈ Ut, (1 : ℝ) / (a : ℝ))) := by
              refine Finset.sum_le_sum fun Ts hTs => ?_
              exact mul_le_mul_of_nonneg_left (hfactor Ts hTs) (pow_nonneg hlam_pos.le _)
          _ = (∑ a ∈ Ut, (1 : ℝ) / (a : ℝ)) * (2 * Phi Ls) := by
              dsimp only [Phi]
              rw [← Finset.sum_mul]
              ring
      have hEx : ∃ a ∈ Ut, Phi (insert a Ls) ≤ 2 * Phi Ls := by
        by_contra hnone
        rw [not_exists] at hnone
        have hgt : ∀ a ∈ Ut, 2 * Phi Ls < Phi (insert a Ls) := fun a ha =>
          not_le.mp fun hle => hnone a ⟨ha, hle⟩
        have hUt_ne : Ut.Nonempty := by
          by_contra he
          rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hUt_pos
          linarith
        have hbig : (∑ a ∈ Ut, (1 : ℝ) / (a : ℝ)) * (2 * Phi Ls) <
            ∑ a ∈ Ut, (1 : ℝ) / (a : ℝ) * Phi (insert a Ls) := by
          rw [Finset.sum_mul]
          refine Finset.sum_lt_sum (fun a ha => ?_) ?_
          · exact mul_le_mul_of_nonneg_left (hgt a ha).le (by positivity)
          · obtain ⟨a₀, ha₀⟩ := hUt_ne
            have ha₀_pos : 0 < (1 : ℝ) / (a₀ : ℝ) := by
              obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha₀
              have hprod_pos : 0 < ∏ i : Fin k, f i :=
                Finset.prod_pos fun i _ => (QX_prime (hPsub i (Fintype.mem_piFinset.mp hf i))).pos
              exact one_div_pos.mpr (by exact_mod_cast hprod_pos)
            exact ⟨a₀, ha₀, mul_lt_mul_of_pos_left (hgt a₀ ha₀) ha₀_pos⟩
        linarith only [hbig, hSwap]
      obtain ⟨a, haUt, haPhi⟩ := hEx
      have haLs : a ∉ Ls := hUt_not_in_Ls a haUt
      obtain ⟨f, hfmem, rfl⟩ := Finset.mem_image.mp haUt
      have hf : ∀ i, f i ∈ P' i := fun i => Fintype.mem_piFinset.mp hfmem i
      have ⟨_, hpf_eq, _, _⟩ := prod_primeFactors_mem
        (fun i p hp => QX_prime (hPsub i hp))
        (fun i j hij => (QX_disjoint hB hL2 hij).mono (hPsub i) (hPsub j)) hf
      let a' := ∏ i : Fin k, f i
      refine ⟨insert a' Ls, used ∪ a'.primeFactors, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem haLs, hcard]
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
            have hAXy := (AX_props hB1 hX4 hLbig hLpowX (hAX hyL)).2.2.2.1
            omega
          exact hnot (hpf_used y hyL (Nat.mem_primeFactors.mpr ⟨hp, hpy, hy0⟩))
        · refine Nat.coprime_of_dvd fun p hp hpx hpa => ?_
          have hp_pf : p ∈ a'.primeFactors := Nat.mem_primeFactors.mpr
            ⟨hp, hpa, Finset.prod_pos (fun i _ => (QX_prime (hPsub i (hf i))).pos) |>.ne'⟩
          rw [hpf_eq] at hp_pf
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp_pf
          have hnot : f i ∉ used := (Finset.mem_sdiff.mp (hf i)).2
          have hx0 : x ≠ 0 := by
            have hAXx := (AX_props hB1 hX4 hLbig hLpowX (hAX hxL)).2.2.2.1
            omega
          exact hnot (hpf_used x hxL (Nat.mem_primeFactors.mpr ⟨hp, hpx, hx0⟩))
        · exact hcop x hxL y hyL hxy
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxL
        · exact Finset.subset_union_right
        · exact (hpf_used x hxL).trans Finset.subset_union_left
      · intro i
        have hinter : (used ∪ a'.primeFactors) ∩ QX Bmark k X i =
            (used ∩ QX Bmark k X i) ∪ (a'.primeFactors ∩ QX Bmark k X i) :=
          Finset.union_inter_distrib_right _ _ _
        have ha_i : a'.primeFactors ∩ QX Bmark k X i = {f i} := by
          ext p
          rw [hpf_eq]
          simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨j, rfl⟩, hpQ⟩
            by_cases hj : j = i
            · rw [hj]
            · exfalso
              exact Finset.disjoint_left.mp (QX_disjoint hB hL2 hj) (hPsub j (hf j)) hpQ
          · rintro rfl; exact ⟨⟨i, rfl⟩, hPsub i (hf i)⟩
        rw [hinter, ha_i]
        calc ((used ∩ QX Bmark k X i) ∪ {f i}).card
            ≤ (used ∩ QX Bmark k X i).card + ({f i} : Finset ℕ).card := Finset.card_union_le _ _
          _ ≤ t + 1 := Nat.add_le_add_right (hused_i i) 1
      · calc Phi (insert a' Ls) ≤ 2 * Phi Ls := haPhi
          _ ≤ 2 * ((3 * X) ^ T * (2 : ℝ) ^ t) := by linarith only [hPhi]
          _ = (3 * X) ^ T * (2 : ℝ) ^ (t + 1) := by rw [pow_succ]; ring
  obtain ⟨Ls, _used, hm_card, hLsAX, hLs_cop, _hpf, _hused, hPhi_m⟩ := hInd m le_rfl
  have hCrush : ((3 * X) ^ T * (2 : ℝ) ^ m) ^ 2 < lam ^ m :=
    potential_crush hX4 hLpos hlogL_pos hβγ hγ_bad hC_bad hT1 hconst_le hlin_lt
  refine ⟨Ls, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm_card]
    exact Nat.floor_le (div_nonneg (by positivity) (mul_pos hδ hlogL_pos).le)
  · exact fun a ha => (AX_props hB1 hX4 hLbig hLpowX (hLsAX ha)).1
  · exact fun a ha => (AX_props hB1 hX4 hLbig hLpowX (hLsAX ha)).2.2.1
  · exact hLs_cop
  · exact fun a ha => (AX_props hB1 hX4 hLbig hLpowX (hLsAX ha)).2.2.2.2.1
  · intro Ts hTs hTscard
    have hTs_mem : Ts ∈ 𝔗 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, by exact_mod_cast hTscard⟩
      intro N hN
      obtain ⟨hNeven, hXN, hNX⟩ := hTs N hN
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hXN, Nat.le_floor hNX⟩, hNeven⟩
    let G := Ls.filter (fun a => ¬ failsSet a Ts)
    let Bset := Ls.filter (fun a => failsSet a Ts)
    refine ⟨G, Finset.filter_subset _ _, ?_, ?_, ?_⟩
    · by_contra hle
      have hle' : 2 * G.card ≤ Ls.card := not_lt.mp hle
      have hGB : Bset.card + G.card = m := by
        rw [← hm_card, ← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
          Finset.filter_union_filter_not_eq]
      have hm2B : m ≤ 2 * Bset.card := by omega
      have hlam_m : lam ^ m ≤ (lam ^ Bset.card) ^ 2 := by
        calc lam ^ m ≤ lam ^ (2 * Bset.card) := pow_le_pow_right₀ hlam_ge1 hm2B
          _ = (lam ^ Bset.card) ^ 2 := by rw [mul_comm, pow_mul]
      have hsingle : lam ^ Bset.card ≤
          ∑ Ts' ∈ 𝔗, lam ^ ((Ls.filter (fun a => failsSet a Ts')).card) :=
        Finset.single_le_sum (fun _ _ => pow_nonneg hlam_pos.le _) hTs_mem
      have hsq : (lam ^ Bset.card) ^ 2 ≤ ((3 * X) ^ T * (2 : ℝ) ^ m) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg hlam_pos.le _) (hsingle.trans hPhi_m) 2
      linarith only [hlam_m, hsq, hCrush]
    · intro a ha N hN
      have hnf : ¬ failsSet a Ts := (Finset.mem_filter.mp ha).2
      by_contra hncop
      exact hnf ⟨N, hN, Or.inl hncop⟩
    · intro a ha N hN
      have hnf : ¬ failsSet a Ts := (Finset.mem_filter.mp ha).2
      intro hfail
      exact hnf ⟨N, hN, Or.inr hfail⟩

lemma Saval_nonneg (N a : ℕ) (ha2 : ∀ p ∈ a.primeFactors, 2 < p) : 0 ≤ Saval N a := by
  unfold Saval Sval
  have htprod : 0 ≤ ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
    refine tprod_nonneg fun p => ?_
    split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
      have h1 : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    · norm_num
  have hNprod : 0 ≤ ∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
    refine Finset.prod_nonneg fun p _ => ?_
    split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
      exact div_nonneg (by linarith) (by linarith)
    · norm_num
  have haprod : 0 ≤ ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast ha2 p hp
    exact div_nonneg (by linarith) (by linarith)
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) htprod) hNprod) haprod

theorem greedy_list_target_sets (β₀ : ℝ) (hβ₀ : β₀ < 1)
    (hLf : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0)
    (D β γ : ℝ) (hD : 0 ≤ D) (hβ : 0 ≤ β) (hβγ : β < γ) (k : ℕ) (hk : 1 ≤ k)
    (Bmark γ_bad C_bad : ℝ) (hB1 : 1 ≤ Bmark)
    (hBβ : 1 + β < Bmark) (hBγ : 1 + γ_bad < Bmark)
    (hγ_bad : β + (γ - β) / 3 < γ_bad) (hC_bad : 0 ≤ C_bad)
    (hBad : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let L := Real.log (N : ℝ)
      let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ =>
        ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ L ^ ((7 : ℝ) ^ (i : ℕ) * Bmark) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * Bmark))
      let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1
      let failsSup := fun a : ℕ =>
        ∃ x y : ℝ, 0 ≤ x ∧ x ≤ y ∧ y ≤ (N : ℝ) ∧
          L ^ (-(D + (γ - β) / 2)) * Saval N a * (N : ℝ) / (a : ℝ) <
            |Rval N a x y - Saval N a * (y - x) / (a : ℝ)|
      ∑ a ∈ ((Finset.Icc 1 N).filter inA).filter failsSup, (1 : ℝ) / (a : ℝ) ≤
        C_bad * L ^ (-γ_bad)) :
    ∃ B : ℝ, 2 ≤ B ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ T : ℕ, 1 ≤ T → (T : ℝ) ≤ (Real.log X) ^ β →
      ∃ Ls : Finset ℕ,
        (Ls.card : ℝ) ≤ 6 * (T : ℝ) * Real.log X / ((γ - β) * Real.log (Real.log X)) ∧
        (∀ a ∈ Ls, ∃ r : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (r i)) ∧
          Function.Injective r ∧ a = ∏ i : Fin k, r i) ∧
        (∀ a ∈ Ls, (a : ℝ) ≤ 2 * (Real.log X) ^ (B * ((7 : ℝ) ^ (k : ℝ) - 1) / 6)) ∧
        (∀ a ∈ Ls, ∀ b ∈ Ls, a ≠ b → Nat.Coprime a b) ∧
        (∀ Ts : Finset ℕ, (∀ N ∈ Ts, Even N ∧ X ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * X) →
          (Ts.card : ℝ) ≤ (T : ℝ) →
          ∃ G : Finset ℕ, G ⊆ Ls ∧ 2 * G.card > Ls.card ∧
            (∀ a ∈ G, ∀ N ∈ Ts, Nat.Coprime a N) ∧
            (∀ a ∈ G, ∀ N ∈ Ts, ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (N : ℝ) →
              |Rval N a x y - Saval N a * (y - x) / (a : ℝ)| ≤
                (Real.log X) ^ (-(D + (γ - β) / 2)) * Saval N a * (N : ℝ) / (a : ℝ))) := by
  let failSup : ℕ → ℕ → Prop := fun N a =>
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ y ∧ y ≤ (N : ℝ) ∧
      (Real.log (N : ℝ)) ^ (-(D + (γ - β) / 2)) * Saval N a * (N : ℝ) / (a : ℝ) <
        |Rval N a x y - Saval N a * (y - x) / (a : ℝ)|
  have hBad' : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∑ a ∈ ((Finset.Icc 1 N).filter (InA Bmark N k)).filter (fun a => failSup N a),
        (1 : ℝ) / (a : ℝ) ≤ C_bad * (Real.log (N : ℝ)) ^ (-γ_bad) := by
    obtain ⟨N₀, hN₀⟩ := hBad
    refine ⟨N₀, fun N hN hEv => ?_⟩
    have h1 := hN₀ N hN hEv
    have hmark_eq : ∀ i : Fin k, markSet Bmark N k i =
        (Finset.Icc 1 N).filter (fun ℓ : ℕ =>
          ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
          (Real.log (N : ℝ)) ^ ((7 : ℝ) ^ (i : ℕ) * Bmark) < (ℓ : ℝ) ∧
          (ℓ : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ (i : ℕ) * Bmark)) := by
      intro i
      ext ℓ
      unfold markSet expMark
      simp only [Finset.mem_filter, mul_assoc]
    have hset_eq : ((Finset.Icc 1 N).filter (InA Bmark N k)).filter (fun a => failSup N a) =
        ((Finset.Icc 1 N).filter (fun a => Squarefree a ∧ a.primeFactors.card = k ∧
          ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ (Finset.Icc 1 N).filter (fun ℓ : ℕ =>
            ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
            (Real.log (N : ℝ)) ^ ((7 : ℝ) ^ (i : ℕ) * Bmark) < (ℓ : ℝ) ∧
            (ℓ : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ (i : ℕ) * Bmark)))).card = 1)).filter
          (fun a => failSup N a) := by
      ext a
      simp only [Finset.mem_filter, InA, hmark_eq]
    rw [hset_eq]
    exact h1
  obtain ⟨X₀, hX₀⟩ := greedy_list_abstract β₀ hβ₀ hLf β γ hβ hβγ k hk Bmark γ_bad C_bad
    hB1 hBβ hBγ hγ_bad hC_bad failSup hBad'
  refine ⟨2 * Bmark, by linarith, max X₀ 4, fun X hX T hT1 hTβ => ?_⟩
  have hX4 : 4 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := by
    have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    exact lt_trans zero_lt_one ((Real.lt_log_iff_exp_lt hXpos).mpr (by linarith))
  obtain ⟨Ls, hcard, hprimes, hbound, hcop, hgt2, hTs⟩ :=
    hX₀ X ((le_max_left _ _).trans hX) T hT1 hTβ
  refine ⟨Ls, hcard, hprimes, hbound, hcop, fun Ts hTs_mem hTs_card => ?_⟩
  obtain ⟨G, hGLs, hGhalf, hGcop, hGok⟩ := hTs Ts hTs_mem hTs_card
  refine ⟨G, hGLs, hGhalf, hGcop, fun a ha N hN x y hx hxy hyN => ?_⟩
  have hnotfail := hGok a ha N hN
  have hgood : |Rval N a x y - Saval N a * (y - x) / (a : ℝ)| ≤
      (Real.log (N : ℝ)) ^ (-(D + (γ - β) / 2)) * Saval N a * (N : ℝ) / (a : ℝ) := by
    by_contra hgt
    exact hnotfail ⟨x, y, hx, hxy, hyN, lt_of_not_ge hgt⟩
  have hXN : X ≤ (N : ℝ) := (hTs_mem N hN).2.1
  have hlog_mono : (Real.log (N : ℝ)) ^ (-(D + (γ - β) / 2)) ≤
      (Real.log X) ^ (-(D + (γ - β) / 2)) :=
    Real.rpow_le_rpow_of_nonpos hLpos (Real.log_le_log hXpos hXN) (by linarith)
  have hSa_nn : 0 ≤ Saval N a := Saval_nonneg N a (hgt2 a (hGLs ha))
  have hfac_nn : 0 ≤ Saval N a * (N : ℝ) / (a : ℝ) := by positivity
  calc |Rval N a x y - Saval N a * (y - x) / (a : ℝ)|
      ≤ (Real.log (N : ℝ)) ^ (-(D + (γ - β) / 2)) * Saval N a * (N : ℝ) / (a : ℝ) := hgood
    _ = (Real.log (N : ℝ)) ^ (-(D + (γ - β) / 2)) * (Saval N a * (N : ℝ) / (a : ℝ)) := by ring
    _ ≤ (Real.log X) ^ (-(D + (γ - β) / 2)) * (Saval N a * (N : ℝ) / (a : ℝ)) :=
        mul_le_mul_of_nonneg_right hlog_mono hfac_nn
    _ = (Real.log X) ^ (-(D + (γ - β) / 2)) * Saval N a * (N : ℝ) / (a : ℝ) := by ring

end GoldbachCor112
