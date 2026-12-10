import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110W
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A1
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A2U
import Conjectures.Goldbach.KcOmegaSatheShift.TailTyp
import Conjectures.Goldbach.KcOmegaChainPattern
import Conjectures.Goldbach.KcOmegaWeightTail
import Conjectures.Goldbach.KcOmegaMertensSmooth

/-!
# Auxiliary lemmas for Step 4 of Proposition 11.10 (`BlkA2L`)

* Greedy-chain weight `w•(e) = 1` on block-hitting squarefree-marked cofactors
* `M_lower`, `facQ`, `rSel_mul_le`, `decomp`, `chebyshev_pi_le`
* Generic fibre bound `sigma_generic` using `Xtop = 2 * x`
* `good_part`, `ysum_bounds` (via `KcOmegaWeightTail` + `KcOmegaMertensSmooth`), `flawed_bound`
-/

namespace KcSatheShift

noncomputable section

open Finset Filter
open scoped BigOperators Classical

namespace KOA2L

open KOA2U Tail

/-! ## Greedy chain and `w•(e) = 1` -/

lemma one_le_omegaI_of_mark (lam0 : ℝ) (b : ℤ) (i e p : ℕ) (he : 1 ≤ e) (hp : p ∈ markP lam0 b i)
    (hpe : p ∣ e) : 1 ≤ omegaI lam0 b i e := by
  unfold omegaI
  apply Finset.one_le_card.mpr
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
  · have := Nat.le_of_dvd (by omega) hpe; omega
  · have h := (Finset.mem_filter.mp hp).2
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hpe⟩

lemma cStar_eq_gJ (flat : Bool) (lam0 : ℝ) (b : ℤ) (B k r e : ℕ) (J : Finset ℕ)
    (hJ : J ∈ chains k B) (a : ℕ) (ha : a ∈ AJ lam0 b J) (hae : a ∣ e) (he : 1 ≤ e)
    (hΩ : ArithmeticFunction.cardFactors e = r) (hcop : Nat.Coprime e (Int.natAbs b))
    (hsq : flat = true → Squarefree e) :
    cStar flat lam0 b B k r J (e / a) = gJ lam0 b B J (e / a) := by
  obtain ⟨ha0, hΩa, _⟩ := AJ_spec lam0 b k B J hJ a ha
  have hd0 : e / a ≠ 0 := by
    intro h0
    rw [Nat.div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact ha0 h0
    · have := Nat.le_of_dvd (by omega) hae; omega
  have hΩd : ArithmeticFunction.cardFactors (e / a) + k = r := by
    have h1 := ArithmeticFunction.cardFactors_mul ha0 hd0
    rw [Nat.mul_div_cancel' hae, hΩ, hΩa] at h1
    omega
  have hcopd : Nat.Coprime (e / a) (Int.natAbs b) :=
    Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hae) hcop
  unfold cStar
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hΩd, hcopd⟩)]
  cases flat with
  | false => simp
  | true =>
    have hsqd : Squarefree (e / a) := (hsq rfl).squarefree_of_dvd (Nat.div_dvd_of_dvd hae)
    simp only [hsqd, ↓reduceIte, mul_one]

/-- `w•(e) = 1` when `e` hits every block `Vblk lam0 b B k i` (`i < k`) and is not square-marked. -/
lemma w_eq_one (flat : Bool) (lam0 : ℝ) (hlam0 : 1 ≤ lam0) (b : ℤ) (hb : b ≠ 0) (B k r e : ℕ)
    (hk : 1 ≤ k) (h4kB : 4 * k ≤ B) (he : 1 ≤ e) (hΩ : ArithmeticFunction.cardFactors e = r)
    (hcop : Nat.Coprime e (Int.natAbs b)) (hsq : flat = true → Squarefree e)
    (hns : ∀ p : ℕ, (∃ i, 1 ≤ i ∧ i ≤ B ∧ p ∈ markP lam0 b i) → ¬ (p ^ 2 ∣ e))
    (hhit : ∀ i, i < k → ∃ p ∈ Vblk lam0 b B k i, p ∣ e) :
    (∑ J ∈ chains k B, ∑ a ∈ (AJ lam0 b J).filter (fun a => a ∣ e),
      cStar flat lam0 b B k r J (e / a)) = 1 := by
  have hkB : k ≤ B := by omega
  have hBk4 : 4 ≤ B / k := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  obtain ⟨-, hc2, -, -⟩ := Conjectures.Goldbach.KcOmegaChainPattern b lam0 B k hb hlam0 hk hkB e he
  have hgap : ∀ i, i + 1 < k → blkB B k i + 3 ≤ blkA B k (i + 1) := by
    intro i _
    unfold blkA blkB
    rw [Nat.add_mul, one_mul]
    omega
  have hhitH : ∀ i, i < k → ∃ h ∈ Hn lam0 b B e, blkA B k i ≤ h ∧ h ≤ blkB B k i := by
    intro i hi
    obtain ⟨p, hp, hpe⟩ := hhit i hi
    obtain ⟨h, ha, hc, hpm⟩ := mem_Vblk lam0 b B k i p hp
    have ha1 : 1 ≤ blkA B k i := by unfold blkA; omega
    have hcB : blkB B k i ≤ B := blk_le B k i hk hi
    refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      one_le_omegaI_of_mark lam0 b h e p he hpm hpe⟩, ha, hc⟩
  have htyp := typical_of_blocks lam0 b B e k (blkA B k) (blkB B k) hgap hhitH
  have hall : ∀ i ∈ Finset.range k, gr lam0 b B e i ∈ Hn lam0 b B e :=
    fun i hi => (htyp i (Finset.mem_range.mp hi)).1
  have hstep : ∀ J ∈ chains k B, (∑ a ∈ (AJ lam0 b J).filter (fun a => a ∣ e),
      cStar flat lam0 b B k r J (e / a)) = (PhiU lam0 b B k J e : ℝ) := by
    intro J hJ
    have hg : (∑ a ∈ (AJ lam0 b J).filter (fun a => a ∣ e), gJ lam0 b B J (e / a)) =
        (PhiU lam0 b B k J e : ℝ) := (hc2 J hJ).2.2 hns
    rw [Finset.sum_congr rfl (fun a ha => (cStar_eq_gJ flat lam0 b B k r e J hJ a
      (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2 he hΩ hcop hsq).symm)] at hg
    exact hg
  rw [Finset.sum_congr rfl hstep]
  exact sum_PhiU lam0 b B e k hall

/-! ## `Mfun ≥ Σ_(e ∈ E) Sbe b e * piLam lam η b x e` -/

lemma M_lower (flat : Bool) (lam η : ℝ) (b : ℤ) (x k j : ℕ) (E : Finset ℕ)
    (hE : ∀ e ∈ E, 1 ≤ e ∧ e ≤ x + Int.natAbs b)
    (hw : ∀ e ∈ E, (∑ J ∈ chains k (BOf x), ∑ a ∈ (AJ (lam0Of x) b J).filter (fun a => a ∣ e),
      cStar flat (lam0Of x) b (BOf x) k (j - 1) J (e / a)) = 1) :
    (∑ e ∈ E, Sbe b e * (piLam lam η b x e : ℝ)) ≤ Mfun flat lam η b x k j := by
  set lam0 := lam0Of x
  set B := BOf x
  set c : Finset ℕ → ℕ → ℝ := fun J d => cStar flat lam0 b B k (j - 1) J d with hc
  have hc0 : ∀ J d, 0 ≤ c J d := fun J d => cStar_nonneg _ _ _ _ _ _ _ _
  have hT0 : ∀ J a d, 0 ≤ c J d * Sbe b (a * d) * (piLam lam η b x (a * d) : ℝ) :=
    fun J a d => mul_nonneg (mul_nonneg (hc0 J d) (Sbe_nonneg _ _)) (Nat.cast_nonneg _)
  have step1 : ∀ J, ∀ a ∈ AJ lam0 b J,
      (∑ e ∈ E.filter (fun e => a ∣ e), c J (e / a) * Sbe b e * (piLam lam η b x e : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 (x + Int.natAbs b), c J d * Sbe b (a * d) * (piLam lam η b x (a * d) : ℝ) := by
    intro J a ha
    have ha1 := AJ_pos ha
    have hrw : ∀ e ∈ E.filter (fun e => a ∣ e),
        c J (e / a) * Sbe b e * (piLam lam η b x e : ℝ) =
        c J (e / a) * Sbe b (a * (e / a)) * (piLam lam η b x (a * (e / a)) : ℝ) := by
      intro e he
      rw [Nat.mul_div_cancel' (Finset.mem_filter.mp he).2]
    rw [Finset.sum_congr rfl hrw]
    rw [← Finset.sum_image (f := fun d => c J d * Sbe b (a * d) * (piLam lam η b x (a * d) : ℝ))
      (g := fun e => e / a)]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
        have he' := Finset.mem_filter.mp he
        have h1 := hE e he'.1
        rw [Finset.mem_Icc]
        constructor
        · exact Nat.div_pos (Nat.le_of_dvd (by omega) he'.2) (by omega)
        · exact (Nat.div_le_self _ _).trans h1.2
      · intro d _ _; exact hT0 J a d
    · intro u hu v hv huv
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      simp only at huv
      rw [← Nat.mul_div_cancel' hu', ← Nat.mul_div_cancel' hv', huv]
  have hM : Mfun flat lam η b x k j = ∑ J ∈ chains k B, ∑ a ∈ AJ lam0 b J,
      ∑ d ∈ Finset.Icc 1 (x + Int.natAbs b), c J d * Sbe b (a * d) * (piLam lam η b x (a * d) : ℝ) := rfl
  rw [hM]
  calc (∑ e ∈ E, Sbe b e * (piLam lam η b x e : ℝ))
      = ∑ e ∈ E, ∑ J ∈ chains k B, ∑ a ∈ (AJ lam0 b J).filter (fun a => a ∣ e),
          c J (e / a) * Sbe b e * (piLam lam η b x e : ℝ) := by
        apply Finset.sum_congr rfl
        intro e he
        rw [← one_mul (Sbe b e * (piLam lam η b x e : ℝ)), ← hw e he, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro J _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ = ∑ J ∈ chains k B, ∑ a ∈ AJ lam0 b J, ∑ e ∈ E.filter (fun e => a ∣ e),
          c J (e / a) * Sbe b e * (piLam lam η b x e : ℝ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro J _
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum (fun J _ => Finset.sum_le_sum (fun a ha => step1 J a ha))

/-! ## `rSel` ratio and `n = e_n * q_n` decomposition -/

def facQ (q : ℕ) : ℝ := if q = 2 then 1 else ((q : ℝ) - 1) / ((q : ℝ) - 2)

lemma facQ_ge_one {q : ℕ} (hq : q.Prime) : 1 ≤ facQ q := by
  unfold facQ
  split_ifs with h
  · exact le_rfl
  · have : (3 : ℝ) ≤ q := by
      have := hq.two_le
      have : 3 ≤ q := by omega
      exact_mod_cast this
    rw [le_div_iff₀ (by linarith)]; linarith

lemma facQ_le_two {q : ℕ} (hq : q.Prime) : facQ q ≤ 2 := by
  unfold facQ
  split_ifs with h
  · norm_num
  · have : (3 : ℝ) ≤ q := by
      have := hq.two_le
      have : 3 ≤ q := by omega
      exact_mod_cast this
    rw [div_le_iff₀ (by linarith)]; linarith

lemma facQ_le {q : ℕ} (h4 : 4 ≤ q) : facQ q ≤ 1 + 2 / (q : ℝ) := by
  unfold facQ
  have hq2 : q ≠ 2 := by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hq2)]
  have h4' : (4 : ℝ) ≤ q := by exact_mod_cast h4
  rw [div_le_iff₀ (by linarith)]
  have : (1 + 2 / (q : ℝ)) * ((q : ℝ) - 2) = (q : ℝ) - 4 / (q : ℝ) := by field_simp; ring
  rw [this]
  have : 4 / (q : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

lemma rhoFn_mul_prime (e q : ℕ) (he : e ≠ 0) (hq : q.Prime) :
    rhoFn (e * q) ≤ facQ q * rhoFn e := by
  have hpf : (e * q).primeFactors = insert q e.primeFactors := by
    rw [Nat.primeFactors_mul he hq.ne_zero, hq.primeFactors, Finset.union_comm]
    rfl
  have h1 := facQ_ge_one hq
  have h0 := rhoFn_nonneg e
  unfold rhoFn at h0 ⊢
  rw [hpf]
  by_cases hmem : q ∈ e.primeFactors
  · rw [Finset.insert_eq_of_mem hmem]
    nlinarith
  · rw [Finset.filter_insert]
    by_cases h2 : 2 < q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2),
        Finset.prod_insert (fun h => hmem (Finset.mem_filter.mp h).1)]
      have hq2 : q ≠ 2 := by omega
      unfold facQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hq2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      nlinarith

lemma rSel_le_Sbe (flat : Bool) (b : ℤ) (n : ℕ) : rSel flat b n ≤ Sbe b n := by
  unfold rSel
  have h := Sbe_nonneg b n
  split_ifs <;> simp [h]

lemma rSel_mul_le (flat : Bool) (b : ℤ) (e q : ℕ) (he : e ≠ 0) (hq : q.Prime)
    (hq2 : q = 2 → 2 ∣ e) :
    rSel flat b (e * q) ≤ facQ q * rSel flat b e := by
  have hf1 := facQ_ge_one hq
  have hre := rSel_nonneg flat b e
  by_cases hc : Nat.Coprime (e * q) (Int.natAbs b) ∧ Even (b * ((e * q : ℕ) : ℤ))
  · have hcop : Nat.Coprime e (Int.natAbs b) := Nat.Coprime.coprime_dvd_left (dvd_mul_right e q) hc.1
    have hev : Even (b * (e : ℤ)) := by
      by_cases h2 : q = 2
      · obtain ⟨c, hc'⟩ := hq2 h2
        refine ⟨b * (c : ℤ), ?_⟩
        rw [hc']; push_cast; ring
      · have hmul : b * ((e * q : ℕ) : ℤ) = (b * (e : ℤ)) * (q : ℤ) := by push_cast; ring
        rw [hmul, Int.even_mul] at hc
        rcases hc.2 with h | h
        · exact h
        · exfalso
          have h2q : 2 ∣ q := Int.natCast_dvd_natCast.mp (even_iff_two_dvd.mp h)
          exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm
    have hSn : Sbe b (e * q) = Sb b * rhoFn (e * q) := by
      unfold Sbe; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have hSe : Sbe b e = Sb b * rhoFn e := by
      unfold Sbe; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hcop, hev⟩)]
    have hS0 := Sb_nonneg b
    have hrho := rhoFn_mul_prime e q he hq
    have hSle : Sbe b (e * q) ≤ facQ q * Sbe b e := by
      rw [hSn, hSe]
      calc Sb b * rhoFn (e * q) ≤ Sb b * (facQ q * rhoFn e) :=
            mul_le_mul_of_nonneg_left hrho hS0
        _ = facQ q * (Sb b * rhoFn e) := by ring
    unfold rSel
    cases flat with
    | false => simpa using hSle
    | true =>
      simp only [↓reduceIte]
      by_cases hsq : Squarefree (e * q)
      · have hsqe : Squarefree e := hsq.of_mul_left
        simp only [hsq, hsqe, ↓reduceIte, one_mul]
        exact hSle
      · simp only [hsq, ↓reduceIte, zero_mul]
        exact mul_nonneg (by linarith) (mul_nonneg (by split_ifs <;> norm_num) (Sbe_nonneg b e))
  · have h0 : Sbe b (e * q) = 0 := by
      unfold Sbe; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    have : rSel flat b (e * q) = 0 := by unfold rSel; rw [h0]; simp
    rw [this]
    exact mul_nonneg (by linarith) hre

lemma decomp (n j : ℕ) (hj : 2 ≤ j) (hΩ : ArithmeticFunction.cardFactors n = j) :
    (Pplus n).Prime ∧ n / Pplus n * Pplus n = n ∧ 1 ≤ n / Pplus n ∧
      ArithmeticFunction.cardFactors (n / Pplus n) = j - 1 ∧
      Pplus (n / Pplus n) ≤ Pplus n ∧ (Pplus n = 2 → 2 ∣ n / Pplus n) := by
  have hn0 : n ≠ 0 := by intro h; rw [h] at hΩ; simp at hΩ; omega
  have hn1 : n ≠ 1 := by intro h; rw [h] at hΩ; simp at hΩ; omega
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hq, hmul, he1, hsup, hΩe⟩ := cofactor_facts n hn2
  have hqd : Pplus n ∣ n := Nat.dvd_of_mem_primeFactors (Pplus_spec n hn2).1
  refine ⟨hq, hmul, he1, by omega, Pplus_le_of_dvd (n / Pplus n) n hn0 (Nat.div_dvd_of_dvd hqd), ?_⟩
  intro h2
  have he0 : n / Pplus n ≠ 0 := by omega
  have he1' : n / Pplus n ≠ 1 := by intro h; rw [h] at hΩe; simp at hΩe; omega
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨he0, he1'⟩)
  have hpn : p ∈ n.primeFactors := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hqd) hn0 hp
  have hp2 : p ≤ 2 := h2 ▸ le_Pplus n p hpn
  have hpp := Nat.prime_of_mem_primeFactors hp
  have : p = 2 := le_antisymm hp2 hpp.two_le
  rw [← this]; exact Nat.dvd_of_mem_primeFactors hp

/-! ## Chebyshev upper bound and generic fibre estimate -/

lemma chebyshev_pi_le (y : ℝ) (hy : 2 ≤ y) :
    (((Finset.range (Nat.floor y + 1)).filter Nat.Prime).card : ℝ) ≤
      (2 * Real.log 4 + 10) * y / Real.log y := by
  have hy0 : 0 < y := by linarith
  have hlog0 : 0 < Real.log y := Real.log_pos (by linarith)
  set S := (Finset.range (Nat.floor y + 1)).filter Nat.Prime with hS
  set S1 := S.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt y) with hS1
  set S2 := S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt y) with hS2
  have hcard : S.card = S1.card + S2.card := by
    have h := Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) ≤ Real.sqrt y)
      (fun _ => (1 : ℕ))
    simpa [hS1, hS2] using h.symm
  have hS1_le : (S1.card : ℝ) ≤ 2 * y / Real.log y := by
    have hsub : S1 ⊆ Finset.Icc 1 (Nat.floor (Real.sqrt y)) := by
      intro p hp
      rw [hS1, Finset.mem_filter, hS, Finset.mem_filter] at hp
      rw [Finset.mem_Icc]
      exact ⟨hp.1.2.one_lt.le, Nat.le_floor hp.2⟩
    have hc1 : (S1.card : ℝ) ≤ Real.sqrt y := by
      have h1 : S1.card ≤ Nat.floor (Real.sqrt y) := by
        calc S1.card ≤ (Finset.Icc 1 (Nat.floor (Real.sqrt y))).card := Finset.card_le_card hsub
          _ = Nat.floor (Real.sqrt y) := by simp
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (Real.sqrt_nonneg y))
    have hsq0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
    have hlog_sq : Real.log y = 2 * Real.log (Real.sqrt y) := by
      conv_lhs => rw [← Real.sq_sqrt hy0.le]
      rw [Real.log_pow]; ring
    have hlog_le : Real.log (Real.sqrt y) ≤ Real.sqrt y := by
      linarith [Real.log_le_sub_one_of_pos hsq0]
    have hmul : Real.sqrt y * Real.log y ≤ 2 * y := by
      calc Real.sqrt y * Real.log y = 2 * (Real.sqrt y * Real.log (Real.sqrt y)) := by
            rw [hlog_sq]; ring
        _ ≤ 2 * (Real.sqrt y * Real.sqrt y) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hlog_le hsq0.le
        _ = 2 * y := by rw [Real.mul_self_sqrt hy0.le]
    rw [le_div_iff₀ hlog0]
    exact le_trans (mul_le_mul_of_nonneg_right hc1 hlog0.le) hmul
  have hS2_le : (S2.card : ℝ) ≤ 2 * (Real.log 4 + 4) * y / Real.log y := by
    have hsum1 : (1 / 2 * Real.log y) * (S2.card : ℝ) ≤
        ∑ p ∈ S2, ArithmeticFunction.vonMangoldt p := by
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      rw [hS2, Finset.mem_filter, hS, Finset.mem_filter] at hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp.1.2]
      have hgt : Real.sqrt y < (p : ℝ) := not_le.mp hp.2
      have hsq0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
      have hlog_sq : 1 / 2 * Real.log y = Real.log (Real.sqrt y) := by
        conv_lhs => rw [← Real.sq_sqrt hy0.le]
        rw [Real.log_pow]; ring
      rw [hlog_sq]
      exact Real.log_le_log hsq0 hgt.le
    have hsub2 : S2 ⊆ Finset.Ioc 0 (Nat.floor y) := by
      intro p hp
      rw [hS2, Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_Ioc]
      exact ⟨hp.1.2.pos, by omega⟩
    have hsum2 : ∑ p ∈ S2, ArithmeticFunction.vonMangoldt p ≤
        ∑ n ∈ Finset.Ioc 0 (Nat.floor y), ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hpsi : ∑ n ∈ Finset.Ioc 0 (Nat.floor y), ArithmeticFunction.vonMangoldt n ≤
        (Real.log 4 + 4) * y := Chebyshev.psi_le_const_mul_self (by linarith)
    rw [le_div_iff₀ hlog0]
    linarith
  have hcardR : (S.card : ℝ) = (S1.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast hcard
  rw [hcardR]
  have hcomb : 2 * y / Real.log y + 2 * (Real.log 4 + 4) * y / Real.log y =
      (2 * Real.log 4 + 10) * y / Real.log y := by ring
  linarith

def vfun (Xtop d : ℕ) : ℝ := Real.log (Xtop : ℝ) / Real.log ((Xtop : ℝ) / (d : ℝ))

def Ysum (flat : Bool) (b : ℤ) (Xtop r : ℕ) (S : ℕ → Prop) (u : ℝ) : ℝ :=
  ∑ d ∈ Finset.range (Xtop + 1),
    if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧ (d : ℝ) * (Pplus d : ℝ) ≤ (Xtop : ℝ) ∧
      u ≤ vfun Xtop d then rSel flat b d * vfun Xtop d / (d : ℝ) else 0

lemma sigma_generic (flat : Bool) (b : ℤ) (Xtop j : ℕ) (hj : 2 ≤ j) (hX : 2 ≤ Xtop)
    (Cπ : ℝ) (_hCπ : 1 ≤ Cπ)
    (hπ : ∀ y : ℝ, 2 ≤ y →
      (((Finset.range (Nat.floor y + 1)).filter Nat.Prime).card : ℝ) ≤ Cπ * y / Real.log y)
    (T : Finset ℕ) (hT : ∀ n ∈ T, 1 ≤ n ∧ n ≤ Xtop ∧ ArithmeticFunction.cardFactors n = j)
    (Cl S : ℕ → Prop) (u : ℝ) (hu : 0 ≤ u)
    (hcl : ∀ n ∈ T, Cl n → S (n / Pplus n) ∧ u ≤ vfun Xtop (n / Pplus n)) :
    (∑ n ∈ T, if Cl n then rSel flat b n else 0) ≤
      2 * Cπ * ((Xtop : ℝ) / Real.log (Xtop : ℝ)) * Ysum flat b Xtop (j - 1) S u := by
  have hXr : (2 : ℝ) ≤ Xtop := by exact_mod_cast hX
  have hL : 0 < Real.log (Xtop : ℝ) := Real.log_pos (by linarith)
  set e : ℕ → ℕ := fun n => n / Pplus n with he
  set T' := T.filter Cl with hT'
  set G : ℕ → ℝ := fun d => rSel flat b d * vfun Xtop d / (d : ℝ) with hG
  rw [← Finset.sum_filter]
  have hpt : ∀ n ∈ T', rSel flat b n ≤ 2 * rSel flat b (e n) := by
    intro n hn
    have hn' := hT n (Finset.mem_filter.mp hn).1
    obtain ⟨hq, hmul, he1, -, -, hq2⟩ := decomp n j hj hn'.2.2
    have h1 := rSel_mul_le flat b (e n) (Pplus n) (by simp only [he]; omega) hq hq2
    rw [show e n * Pplus n = n from hmul] at h1
    have h2 := facQ_le_two hq
    have h3 := rSel_nonneg flat b (e n)
    nlinarith
  have hfib : ∀ d ∈ T'.image e,
      (((T'.filter (fun n => e n = d)).card : ℝ)) ≤ Cπ * ((Xtop : ℝ) / d) / Real.log ((Xtop : ℝ) / d) ∧
        1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = j - 1 ∧ (d : ℝ) * (Pplus d : ℝ) ≤ (Xtop : ℝ) ∧
        u ≤ vfun Xtop d := by
    intro d hd
    obtain ⟨n0, hn0, rfl⟩ := Finset.mem_image.mp hd
    have hn0' := Finset.mem_filter.mp hn0
    have hTn := hT n0 hn0'.1
    obtain ⟨hq, hmul, he1, hΩe, hPe, -⟩ := decomp n0 j hj hTn.2.2
    have hcl0 := hcl n0 hn0'.1 hn0'.2
    have hd1 : (1 : ℝ) ≤ (e n0 : ℝ) := by exact_mod_cast he1
    have hprod : (e n0 : ℝ) * (Pplus n0 : ℝ) ≤ (Xtop : ℝ) := by
      have : e n0 * Pplus n0 ≤ Xtop := by rw [show e n0 * Pplus n0 = n0 from hmul]; exact hTn.2.1
      exact_mod_cast this
    have hq2 : (2 : ℝ) ≤ (Pplus n0 : ℝ) := by exact_mod_cast hq.two_le
    have hXd : (2 : ℝ) ≤ (Xtop : ℝ) / (e n0 : ℝ) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    refine ⟨?_, he1, hcl0.1, hΩe, ?_, hcl0.2⟩
    · calc (((T'.filter (fun n => e n = e n0)).card : ℝ))
          ≤ (((Finset.range (Nat.floor ((Xtop : ℝ) / (e n0 : ℝ)) + 1)).filter Nat.Prime).card : ℝ) := by
            have : (T'.filter (fun n => e n = e n0)).card ≤
                ((Finset.range (Nat.floor ((Xtop : ℝ) / (e n0 : ℝ)) + 1)).filter Nat.Prime).card := by
              apply Finset.card_le_card_of_injOn Pplus
              · intro n hn
                have hn' := Finset.mem_filter.mp hn
                have hnT := hT n (Finset.mem_filter.mp hn'.1).1
                obtain ⟨hqn, hmuln, -, -, -, -⟩ := decomp n j hj hnT.2.2
                rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
                refine ⟨?_, hqn⟩
                have hle : (e n0 : ℝ) * (Pplus n : ℝ) ≤ (Xtop : ℝ) := by
                  have : e n0 * Pplus n ≤ Xtop := by
                    rw [← hn'.2, show e n * Pplus n = n from hmuln]; exact hnT.2.1
                  exact_mod_cast this
                have : Pplus n ≤ Nat.floor ((Xtop : ℝ) / (e n0 : ℝ)) := by
                  apply Nat.le_floor
                  rw [le_div_iff₀ (by linarith)]; linarith
                omega
              · intro u hu v hv huv
                have hu' := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
                have hv' := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
                obtain ⟨-, hmu, -, -, -, -⟩ := decomp u j hj (hT u (Finset.mem_filter.mp hu'.1).1).2.2
                obtain ⟨-, hmv, -, -, -, -⟩ := decomp v j hj (hT v (Finset.mem_filter.mp hv'.1).1).2.2
                have eu : e u = e n0 := hu'.2
                have ev : e v = e n0 := hv'.2
                rw [← hmu, ← hmv]
                simp only [he] at eu ev ⊢
                rw [eu, ev, huv]
            exact_mod_cast this
        _ ≤ Cπ * ((Xtop : ℝ) / (e n0 : ℝ)) / Real.log ((Xtop : ℝ) / (e n0 : ℝ)) := hπ _ hXd
    · calc (e n0 : ℝ) * (Pplus (e n0) : ℝ) ≤ (e n0 : ℝ) * (Pplus n0 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith); exact_mod_cast hPe
        _ ≤ Xtop := hprod
  have hG0 : ∀ d, (1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = j - 1 ∧
      (d : ℝ) * (Pplus d : ℝ) ≤ (Xtop : ℝ) ∧ u ≤ vfun Xtop d) → 0 ≤ G d := by
    intro d hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.1
    exact div_nonneg (mul_nonneg (rSel_nonneg _ _ _) (by linarith [hd.2.2.2.2])) (by linarith)
  calc (∑ n ∈ T', rSel flat b n) ≤ ∑ n ∈ T', 2 * rSel flat b (e n) := Finset.sum_le_sum hpt
    _ = ∑ d ∈ T'.image e, ∑ n ∈ T'.filter (fun n => e n = d), 2 * rSel flat b (e n) :=
        (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem e hn) _).symm
    _ = ∑ d ∈ T'.image e, ((T'.filter (fun n => e n = d)).card : ℝ) * (2 * rSel flat b d) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_congr rfl (fun n hn => by rw [(Finset.mem_filter.mp hn).2]), Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ ∑ d ∈ T'.image e, (2 * Cπ * ((Xtop : ℝ) / Real.log (Xtop : ℝ))) * G d := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hc, hd1, -, -, -, _⟩ := hfib d hd
        have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        have hr := rSel_nonneg flat b d
        have hid : Cπ * ((Xtop : ℝ) / d) / Real.log ((Xtop : ℝ) / d) * (2 * rSel flat b d) =
            (2 * Cπ * ((Xtop : ℝ) / Real.log (Xtop : ℝ))) * G d := by
          simp only [hG, vfun]
          field_simp
        rw [← hid]
        exact mul_le_mul_of_nonneg_right hc (by linarith)
    _ = (2 * Cπ * ((Xtop : ℝ) / Real.log (Xtop : ℝ))) * ∑ d ∈ T'.image e, G d := by rw [Finset.mul_sum]
    _ ≤ (2 * Cπ * ((Xtop : ℝ) / Real.log (Xtop : ℝ))) * Ysum flat b Xtop (j - 1) S u := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold Ysum
        calc (∑ d ∈ T'.image e, G d)
            = ∑ d ∈ T'.image e, (if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = j - 1 ∧
                (d : ℝ) * (Pplus d : ℝ) ≤ (Xtop : ℝ) ∧ u ≤ vfun Xtop d then G d else 0) := by
              apply Finset.sum_congr rfl
              intro d hd
              rw [ite_eq_left_of_eq_true _ _ (eq_true (hfib d hd).2)]
          _ ≤ _ := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro d hd
                obtain ⟨n0, hn0, rfl⟩ := Finset.mem_image.mp hd
                have hTn := hT n0 (Finset.mem_filter.mp hn0).1
                rw [Finset.mem_range]
                have : e n0 ≤ n0 := Nat.div_le_self _ _
                omega
              · intro d _ _
                split_ifs with h
                · exact hG0 d h
                · exact le_rfl

/-! ## `Sset`, `GoodA`, `good_part`, and `vfun` lower bounds -/

def Sset (η : ℝ) (b : ℤ) (x j : ℕ) : Finset ℕ :=
  (Finset.range (x + Int.natAbs b + 1)).filter (fun n : ℕ =>
    η * (x : ℝ) ≤ (n : ℝ) + (b : ℝ) ∧ (n : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
      ArithmeticFunction.cardFactors n = j)

lemma Sj_eq (flat : Bool) (η : ℝ) (b : ℤ) (x j : ℕ) :
    Sj flat η b x j = ∑ n ∈ Sset η b x j, rSel flat b n := rfl

def GoodA (lam lam0 : ℝ) (b : ℤ) (B k x n : ℕ) : Prop :=
  (x : ℝ) ^ lam < (Pplus n : ℝ) ∧
    (∀ i, i < k → ∃ p ∈ Vblk lam0 b B k i, p ∣ n / Pplus n) ∧
    ¬ (∃ h : ℕ, 1 ≤ h ∧ h ≤ B ∧ ∃ p ∈ markP lam0 b h, p ^ 2 ∣ n / Pplus n)

lemma good_part (flat : Bool) (lam η : ℝ) (b : ℤ) (hb : b ≠ 0) (x k j : ℕ)
    (hj : 2 ≤ j) (hk : 1 ≤ k) (h4kB : 4 * k ≤ BOf x) (hlam0 : 1 ≤ lam0Of x)
    (hxlam : 4 ≤ (x : ℝ) ^ lam) :
    (∑ n ∈ Sset η b x j, if GoodA lam (lam0Of x) b (BOf x) k x n then rSel flat b n else 0) ≤
      Mfun flat lam η b x k j +
        2 * ((x : ℝ) ^ lam)⁻¹ * ∑ n ∈ Sset η b x j, Sbe b (n / Pplus n) := by
  set lam0 := lam0Of x
  set B := BOf x
  set e : ℕ → ℕ := fun n => n / Pplus n with he
  set T' := (Sset η b x j).filter (fun n => GoodA lam lam0 b B k x n ∧ rSel flat b n ≠ 0) with hT'
  have hxpos : (0 : ℝ) < (x : ℝ) ^ lam := by linarith
  have hmemS : ∀ n ∈ Sset η b x j, n ≤ x + Int.natAbs b ∧ η * (x : ℝ) ≤ (n : ℝ) + (b : ℝ) ∧
      (n : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧ ArithmeticFunction.cardFactors n = j := by
    intro n hn
    have h := Finset.mem_filter.mp hn
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp h.1), h.2⟩
  have hpt : ∀ n ∈ T', rSel flat b n ≤ Sbe b (e n) + 2 * ((x : ℝ) ^ lam)⁻¹ * Sbe b (e n) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    obtain ⟨hq, hmul, he1, -, -, hq2⟩ := decomp n j hj (hmemS n hn'.1).2.2.2
    have h1 := rSel_mul_le flat b (e n) (Pplus n) (by simp only [he]; omega) hq hq2
    rw [show e n * Pplus n = n from hmul] at h1
    have hgt : (x : ℝ) ^ lam < (Pplus n : ℝ) := hn'.2.1.1
    have hq4 : 4 ≤ Pplus n := by
      have : (4 : ℝ) < (Pplus n : ℝ) := by linarith
      exact_mod_cast this.le
    have h2 := facQ_le hq4
    have h3 : 2 / (Pplus n : ℝ) ≤ 2 * ((x : ℝ) ^ lam)⁻¹ := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact inv_anti₀ hxpos hgt.le
    have h4 := rSel_le_Sbe flat b (e n)
    have h5 := rSel_nonneg flat b (e n)
    calc rSel flat b n ≤ facQ (Pplus n) * rSel flat b (e n) := h1
      _ ≤ (1 + 2 * ((x : ℝ) ^ lam)⁻¹) * Sbe b (e n) := by
          apply mul_le_mul (by linarith) h4 h5 (by positivity)
      _ = _ := by ring
  set E := T'.image e with hE
  have hsuit : ∀ d ∈ E, (1 ≤ d ∧ d ≤ x + Int.natAbs b) ∧
      (∑ J ∈ chains k B, ∑ a ∈ (AJ lam0 b J).filter (fun a => a ∣ d),
        cStar flat lam0 b B k (j - 1) J (d / a)) = 1 := by
    intro d hd
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd
    have hn' := Finset.mem_filter.mp hn
    have hS := hmemS n hn'.1
    obtain ⟨hq, hmul, he1, hΩe, -, -⟩ := decomp n j hj hS.2.2.2
    have hen : e n ≤ n := Nat.div_le_self _ _
    refine ⟨⟨he1, by omega⟩, ?_⟩
    have hr := hn'.2.2
    have hcop : Nat.Coprime n (Int.natAbs b) ∧ (flat = true → Squarefree n) := by
      by_contra hc
      apply hr
      unfold rSel Sbe
      by_cases hc1 : Nat.Coprime n (Int.natAbs b)
      · have hsq : flat = true ∧ ¬ Squarefree n := by
          by_contra h'
          exact hc ⟨hc1, fun hf => by by_contra hs; exact h' ⟨hf, hs⟩⟩
        rw [hsq.1]; simp [hsq.2]
      · simp [hc1]
    have hcope : Nat.Coprime (e n) (Int.natAbs b) :=
      Nat.Coprime.coprime_dvd_left ⟨Pplus n, hmul.symm⟩ hcop.1
    have hsqe : flat = true → Squarefree (e n) := fun hf =>
      (hcop.2 hf).squarefree_of_dvd ⟨Pplus n, hmul.symm⟩
    have hgood := hn'.2.1
    have hns : ∀ p : ℕ, (∃ i, 1 ≤ i ∧ i ≤ B ∧ p ∈ markP lam0 b i) → ¬ (p ^ 2 ∣ e n) := by
      intro p ⟨i, hi1, hiB, hpi⟩ hp2
      exact hgood.2.2 ⟨i, hi1, hiB, p, hpi, hp2⟩
    exact w_eq_one flat lam0 hlam0 b hb B k (j - 1) (e n) hk h4kB he1 hΩe hcope hsqe hns hgood.2.1
  have hML := M_lower flat lam η b x k j E (fun d hd => (hsuit d hd).1) (fun d hd => (hsuit d hd).2)
  have hfib : ∀ d ∈ E, (((T'.filter (fun n => e n = d)).card : ℝ)) ≤ (piLam lam η b x d : ℝ) := by
    intro d hd
    have : (T'.filter (fun n => e n = d)).card ≤ piLam lam η b x d := by
      unfold piLam
      apply Finset.card_le_card_of_injOn Pplus
      · intro n hn
        have hn' := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
        have hn'' := Finset.mem_filter.mp hn'.1
        have hS := hmemS n hn''.1
        obtain ⟨hq, hmul, he1, -, hPe, -⟩ := decomp n j hj hS.2.2.2
        have hdn : d * Pplus n = n := by rw [← hn'.2]; exact hmul
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        have hPn : Pplus n ≤ n := by
          have hd1 : 0 < d := by rw [← hn'.2]; exact he1
          calc Pplus n ≤ d * Pplus n := Nat.le_mul_of_pos_left _ hd1
            _ = n := hdn
        refine ⟨by have := hS.1; omega, hq, ?_, ?_, hn''.2.1.1, ?_⟩
        · rw [hdn]; exact hS.2.1
        · rw [hdn]; exact hS.2.2.1
        · rw [← hn'.2]; exact hPe
      · intro u hu v hv huv
        have hu' := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
        have hv' := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
        obtain ⟨-, hmu, -, -, -, -⟩ := decomp u j hj (hmemS u (Finset.mem_filter.mp hu'.1).1).2.2.2
        obtain ⟨-, hmv, -, -, -, -⟩ := decomp v j hj (hmemS v (Finset.mem_filter.mp hv'.1).1).2.2.2
        have eu : e u = d := hu'.2
        have ev : e v = d := hv'.2
        rw [← hmu, ← hmv]
        simp only [he] at eu ev ⊢
        rw [eu, ev, huv]
    exact_mod_cast this
  have hsplitT : (∑ n ∈ Sset η b x j, if GoodA lam lam0 b B k x n then rSel flat b n else 0) =
      ∑ n ∈ T', rSel flat b n := by
    rw [hT', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h1 : GoodA lam lam0 b B k x n
    · by_cases h2 : rSel flat b n = 0
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  have hSN0 : ∀ n, 0 ≤ Sbe b (e n) := fun n => Sbe_nonneg b _
  rw [hsplitT]
  calc (∑ n ∈ T', rSel flat b n)
      ≤ ∑ n ∈ T', (Sbe b (e n) + 2 * ((x : ℝ) ^ lam)⁻¹ * Sbe b (e n)) := Finset.sum_le_sum hpt
    _ = (∑ n ∈ T', Sbe b (e n)) + 2 * ((x : ℝ) ^ lam)⁻¹ * ∑ n ∈ T', Sbe b (e n) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ Mfun flat lam η b x k j + 2 * ((x : ℝ) ^ lam)⁻¹ * ∑ n ∈ Sset η b x j, Sbe b (e n) := by
        apply add_le_add
        · calc (∑ n ∈ T', Sbe b (e n))
              = ∑ d ∈ E, ∑ n ∈ T'.filter (fun n => e n = d), Sbe b (e n) :=
                (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem e hn) _).symm
            _ = ∑ d ∈ E, ((T'.filter (fun n => e n = d)).card : ℝ) * Sbe b d := by
                apply Finset.sum_congr rfl
                intro d _
                rw [Finset.sum_congr rfl (fun n hn => by rw [(Finset.mem_filter.mp hn).2]),
                  Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ d ∈ E, Sbe b d * (piLam lam η b x d : ℝ) := by
                apply Finset.sum_le_sum
                intro d hd
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left (hfib d hd) (Sbe_nonneg b d)
            _ ≤ Mfun flat lam η b x k j := hML
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun n _ _ => hSN0 n)

lemma e_facts (η : ℝ) (b : ℤ) (x j n : ℕ) (hj : 2 ≤ j) (hbx : Int.natAbs b ≤ x)
    (hn : n ∈ Sset η b x j) :
    1 ≤ n / Pplus n ∧ n ≤ 2 * x ∧ (2 : ℝ) ≤ ((2 * x : ℕ) : ℝ) / ((n / Pplus n : ℕ) : ℝ) ∧
      ((n / Pplus n : ℕ) : ℝ) * (Pplus n : ℝ) = (n : ℝ) := by
  have h := Finset.mem_filter.mp hn
  have hnx : n ≤ x + Int.natAbs b := Nat.lt_succ_iff.mp (Finset.mem_range.mp h.1)
  have hn2x : n ≤ 2 * x := by omega
  obtain ⟨hq, hmul, he1, -, -, -⟩ := decomp n j hj h.2.2.2
  have hmulR : ((n / Pplus n : ℕ) : ℝ) * (Pplus n : ℝ) = (n : ℝ) := by exact_mod_cast hmul
  have he1R : (1 : ℝ) ≤ ((n / Pplus n : ℕ) : ℝ) := by exact_mod_cast he1
  have hq2 : (2 : ℝ) ≤ (Pplus n : ℝ) := by exact_mod_cast hq.two_le
  have hn2xR : (n : ℝ) ≤ ((2 * x : ℕ) : ℝ) := by exact_mod_cast hn2x
  refine ⟨he1, hn2x, ?_, hmulR⟩
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma vfun_ge_one (η : ℝ) (b : ℤ) (x j n : ℕ) (hj : 2 ≤ j) (hbx : Int.natAbs b ≤ x)
    (hn : n ∈ Sset η b x j) :
    1 ≤ vfun (2 * x) (n / Pplus n) := by
  obtain ⟨he1, _, h2, -⟩ := e_facts η b x j n hj hbx hn
  have he1R : (1 : ℝ) ≤ ((n / Pplus n : ℕ) : ℝ) := by exact_mod_cast he1
  have hpos : 0 < Real.log (((2 * x : ℕ) : ℝ) / ((n / Pplus n : ℕ) : ℝ)) := Real.log_pos (by linarith)
  unfold vfun
  rw [le_div_iff₀ hpos, one_mul]
  apply Real.log_le_log (by linarith)
  have hX0 : (0 : ℝ) < ((2 * x : ℕ) : ℝ) := by
    have := div_pos_iff.mp (by linarith : (0 : ℝ) < ((2 * x : ℕ) : ℝ) / ((n / Pplus n : ℕ) : ℝ))
    rcases this with h | h
    · exact h.1
    · linarith [h.2]
  exact div_le_self hX0.le he1R

lemma vfun_ge_small (lam η : ℝ) (hlam : 0 < lam) (hη : 0 < η) (b : ℤ) (x j n : ℕ)
    (hj : 2 ≤ j) (hx2 : 2 ≤ x) (hbx : Int.natAbs b ≤ x) (hbη : 2 * (Int.natAbs b : ℝ) ≤ η * (x : ℝ))
    (hn : n ∈ Sset η b x j) (hL : Real.log (4 / η) ≤ lam * Real.log (x : ℝ))
    (hq : ¬ ((x : ℝ) ^ lam < (Pplus n : ℝ))) :
    1 / (3 * lam) ≤ vfun (2 * x) (n / Pplus n) := by
  obtain ⟨he1, _, h2, hmulR⟩ := e_facts η b x j n hj hbx hn
  have hS := (Finset.mem_filter.mp hn).2
  set e : ℝ := ((n / Pplus n : ℕ) : ℝ)
  have he1R : (1 : ℝ) ≤ e := Nat.one_le_cast.mpr he1
  have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hb_le : (b : ℝ) ≤ (Int.natAbs b : ℝ) := by
    have := le_abs_self (b : ℝ)
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  have hn_lo : η * (x : ℝ) / 2 ≤ (n : ℝ) := by linarith [hS.1]
  have hqle : (Pplus n : ℝ) ≤ (x : ℝ) ^ lam := not_lt.mp hq
  have hpos : 0 < Real.log (((2 * x : ℕ) : ℝ) / e) := Real.log_pos (by linarith)
  have hXe : ((2 * x : ℕ) : ℝ) / e ≤ 4 * (x : ℝ) ^ lam / η := by
    have he0 : (0 : ℝ) < e := by linarith
    push_cast
    rw [div_le_div_iff₀ he0 hη]
    have h1 : 2 * (x : ℝ) * η = 4 * (η * (x : ℝ) / 2) := by ring
    calc 2 * (x : ℝ) * η = 4 * (η * (x : ℝ) / 2) := h1
      _ ≤ 4 * (n : ℝ) := by linarith
      _ = 4 * (e * (Pplus n : ℝ)) := by rw [hmulR]
      _ ≤ 4 * (e * (x : ℝ) ^ lam) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqle (by linarith)) (by norm_num)
      _ = 4 * (x : ℝ) ^ lam * e := by ring
  have hlog_le : Real.log (((2 * x : ℕ) : ℝ) / e) ≤ 2 * lam * Real.log (x : ℝ) := by
    have h1 : Real.log (((2 * x : ℕ) : ℝ) / e) ≤ Real.log (4 * (x : ℝ) ^ lam / η) :=
      Real.log_le_log (by linarith) hXe
    have h2' : 4 * (x : ℝ) ^ lam / η = (4 / η) * (x : ℝ) ^ lam := by ring
    rw [h2', Real.log_mul (by positivity) (by positivity), Real.log_rpow hx0] at h1
    linarith
  have hlog_x : Real.log (x : ℝ) ≤ Real.log ((2 * x : ℕ) : ℝ) := by
    apply Real.log_le_log hx0
    push_cast; linarith
  have hL0 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  unfold vfun
  rw [div_le_div_iff₀ (by positivity) hpos]
  nlinarith

lemma sum_Sbe_le (η : ℝ) (b : ℤ) (x j : ℕ) (hj : 2 ≤ j) (hbx : Int.natAbs b ≤ x)
    (hrho : ∀ e : ℕ, 1 ≤ e → e ≤ 2 * x → rhoFn e ≤ Real.log (x : ℝ)) :
    (∑ n ∈ Sset η b x j, Sbe b (n / Pplus n)) ≤ (2 * (x : ℝ) + 1) * (Sb b * Real.log (x : ℝ)) := by
  have hS0 := Sb_nonneg b
  have hpt : ∀ n ∈ Sset η b x j, Sbe b (n / Pplus n) ≤ Sb b * Real.log (x : ℝ) := by
    intro n hn
    obtain ⟨he1, hn2x, -, -⟩ := e_facts η b x j n hj hbx hn
    have he2x : n / Pplus n ≤ 2 * x := (Nat.div_le_self _ _).trans hn2x
    exact le_trans (Sbe_le_rho b _) (mul_le_mul_of_nonneg_left (hrho _ he1 he2x) hS0)
  calc (∑ n ∈ Sset η b x j, Sbe b (n / Pplus n))
      ≤ ∑ _n ∈ Sset η b x j, Sb b * Real.log (x : ℝ) := Finset.sum_le_sum hpt
    _ = ((Sset η b x j).card : ℝ) * (Sb b * Real.log (x : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (x : ℝ) + 1) * (Sb b * Real.log (x : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hS0 (Real.log_natCast_nonneg x))
        have hcard : (Sset η b x j).card ≤ x + Int.natAbs b + 1 :=
          (Finset.card_filter_le _ _).trans (by simp)
        have : (Sset η b x j).card ≤ 2 * x + 1 := by omega
        exact_mod_cast this

/-! ## `ysum_bounds` via `KcOmegaWeightTail` and `KcOmegaMertensSmooth` -/

def wT (b : ℤ) (d : ℕ) : ℝ :=
  if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)) then
    ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) else 0

def wF (flat : Bool) (b : ℤ) (d : ℕ) : ℝ :=
  if flat then (if Squarefree d then (1 : ℝ) else 0) * wT b d else wT b d

lemma wT_nonneg (b : ℤ) (d : ℕ) : 0 ≤ wT b d := by
  unfold wT
  split_ifs
  · apply Finset.prod_nonneg
    intro p hp
    have : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    apply div_nonneg <;> linarith
  · exact le_rfl

lemma wF_nonneg (flat : Bool) (b : ℤ) (d : ℕ) : 0 ≤ wF flat b d := by
  unfold wF
  cases flat
  · simpa using wT_nonneg b d
  · simp only [↓reduceIte]
    exact mul_nonneg (by split_ifs <;> norm_num) (wT_nonneg b d)

lemma rSel_eq_wF (flat : Bool) (b : ℤ) (n : ℕ) : rSel flat b n = Sb b * wF flat b n := by
  have key : Sbe b n = Sb b * wT b n := by
    unfold Sbe wT rhoFn
    split_ifs <;> simp
  unfold rSel wF
  cases flat
  · simp only [Bool.false_eq_true, ↓reduceIte, key]
  · simp only [↓reduceIte, key]; ring

def YlS (flat : Bool) (b : ℤ) (Xtop r : ℕ) (S : ℕ → Prop) (u : ℝ) : ℝ :=
  ∑ d ∈ Finset.range (Xtop + 1),
    if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧
        (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ (Xtop : ℝ) ∧
        u ≤ Real.log (Xtop : ℝ) / Real.log ((Xtop : ℝ) / (d : ℝ)) then
      wF flat b d * (Real.log (Xtop : ℝ) / Real.log ((Xtop : ℝ) / (d : ℝ))) / (d : ℝ) else 0

def MxS (flat : Bool) (b : ℤ) (x r : ℕ) (S : ℕ → Prop) : ℝ :=
  ∑ d ∈ Finset.range (Nat.floor ((x : ℝ) ^ (r : ℝ)) + 1),
    if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ)
    then wF flat b d / (d : ℝ) else 0

def MrD3 (flat : Bool) (b : ℤ) (x r : ℕ) (V : Finset ℕ) : ℝ :=
  ∑ d ∈ (Finset.range (Nat.floor ((3 * (x : ℝ)) ^ (r : ℝ)) + 1)).filter
      (fun d : ℕ => (∀ p ∈ d.primeFactors, ((p : ℕ) : ℝ) ≤ (x : ℝ)) ∧ ∀ p ∈ V, ¬ p ∣ d),
    if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then wF flat b d / (d : ℝ) else 0

lemma sup_eq_Pplus {d : ℕ} (h : d.primeFactors.Nonempty) :
    (d.primeFactors.sup id : ℕ) = Pplus d := by
  unfold Pplus
  simp only [h, ↓reduceDIte, Finset.max'_eq_sup', Finset.sup'_eq_sup]

lemma Ysum_eq (flat : Bool) (b : ℤ) (Xtop r : ℕ) (hr : 1 ≤ r) (S : ℕ → Prop) (u : ℝ) :
    Ysum flat b Xtop r S u = Sb b * YlS flat b Xtop r S u := by
  unfold Ysum YlS
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hΩ : ArithmeticFunction.cardFactors d = r
  · have hd : 1 < d := by
      by_contra h
      push Not at h
      interval_cases d <;> simp at hΩ <;> omega
    have hne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hd
    rw [sup_eq_Pplus hne, rSel_eq_wF]
    unfold vfun
    split_ifs <;> ring
  · have h1 : ¬ (1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧
        (d : ℝ) * (Pplus d : ℝ) ≤ (Xtop : ℝ) ∧ u ≤ vfun Xtop d) := fun h => hΩ h.2.2.1
    have h2 : ¬ (1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧
        (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ (Xtop : ℝ) ∧
        u ≤ Real.log (Xtop : ℝ) / Real.log ((Xtop : ℝ) / (d : ℝ))) := fun h => hΩ h.2.2.1
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]

lemma Mx_le (flat : Bool) (b : ℤ) (x r : ℕ) (hx : 1 ≤ x) (V : Finset ℕ) :
    MxS flat b x r (fun d => ∀ p ∈ V, ¬ p ∣ d) ≤ MrD3 flat b x r V := by
  unfold MxS MrD3
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hsub : Finset.range (Nat.floor ((x : ℝ) ^ (r : ℝ)) + 1) ⊆
      Finset.range (Nat.floor ((3 * (x : ℝ)) ^ (r : ℝ)) + 1) := by
    apply Finset.range_subset_range.mpr
    apply Nat.add_le_add_right
    apply Nat.floor_le_floor
    exact Real.rpow_le_rpow (by linarith) (by linarith) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans (le_of_eq ?_)
  · intro d _ _
    split_ifs
    · exact div_nonneg (wF_nonneg flat b d) (Nat.cast_nonneg d)
    · exact le_rfl
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h1 : (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ)) ∧ ∀ p ∈ V, ¬ p ∣ d
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h2.1, h1.2, h2.2, h1.1⟩),
        ite_eq_left_of_eq_true _ _ (eq_true h2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h2 ⟨h.1, h.2.2.1⟩)),
        ite_eq_right_of_eq_false _ _ (eq_false h2)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 ⟨h.2.2.2, h.2.1⟩))]

lemma ysum_bounds (b : ℤ) (hb : b ≠ 0) (R : ℝ) (hR : 0 < R) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ γR : ℝ, 0 < γR ∧ ∃ x₀ : ℕ,
    ∀ x : ℕ, x₀ ≤ x → ∀ (flat : Bool), RCond flat b R → ∀ j : ℕ, 1 ≤ j - 1 - varpi b →
    ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
  (∀ u0 : ℝ, 2 ≤ u0 → u0 ≤ Real.log (x : ℝ) ^ ((1 : ℝ) / 2) →
    Ysum flat b (2 * x) (j - 1) (fun _ => True) u0 ≤ K * u0 * Real.exp (-u0) *
      (Sb b * (mb b x ^ (j - 1 - varpi b) / (Nat.factorial (j - 1 - varpi b) : ℝ)))) ∧
  (∀ γ : ℝ, 0 < γ → γ ≤ γR → ∀ V : Finset ℕ,
    (∀ p ∈ V, p.Prime ∧ Odd p ∧ (p : ℝ) ≤ (x : ℝ) ∧ ¬ ((p : ℤ) ∣ b)) →
    γ * (mb b x + 2) ≤ ∑ p ∈ V, tpb b p →
    ∀ u0 : ℝ, 2 ≤ u0 → u0 ≤ Real.log (x : ℝ) ^ ((1 : ℝ) / 2) →
    Ysum flat b (2 * x) (j - 1) (fun d => ∀ p ∈ V, ¬ p ∣ d) 1 ≤
      K * u0 * (Real.exp (-γ * ((j - 1 - varpi b : ℕ) : ℝ)) + Real.exp (-u0)) *
        (Sb b * (mb b x ^ (j - 1 - varpi b) / (Nat.factorial (j - 1 - varpi b) : ℝ)))) := by
  have hpR := lt_pR R
  set R' : ℝ := (R + (pR R : ℝ)) / 2 with hR'def
  have hRR' : R < R' := by linarith
  have hR'0 : 0 < R' := by linarith
  obtain ⟨K4, hK4, x0, hW⟩ := Conjectures.Goldbach.KcOmegaWeightTail R' hR'0
  obtain ⟨K3, hK3, x3, hM⟩ := Conjectures.Goldbach.KcOmegaMertensSmooth R' hR'0
  have hpR' := lt_pR R'
  set Rp' : ℝ := (R' + (pR R' : ℝ)) / 2 with hRp'def
  have hRp' : R' < Rp' := by linarith
  set γR : ℝ := min (1 / 2) (1 - R' / Rp') with hγRdef
  have hγR : 0 < γR := lt_min (by norm_num) (by
    have : R' / Rp' < 1 := (div_lt_one (by linarith)).mpr hRp'
    linarith)
  set τ : ℝ := 1 - R / R' with hτdef
  have hτ0 : 0 < τ := by
    have : R / R' < 1 := (div_lt_one hR'0).mpr hRR'
    linarith
  obtain ⟨x1, hx1⟩ := sb_small b τ hτ0
  have htx : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨x2, hx2⟩ := eventually_atTop.mp
    (htx.eventually (eventually_ge_atTop (max (max 1 (Int.natAbs b : ℝ)) (max x0 x3))))
  refine ⟨K3 + K4, by linarith, γR, hγR, max x1 x2, ?_⟩
  intro x hx flat hRC j hj1 hjR
  obtain ⟨hL21, hsτ⟩ := hx1 x (le_trans (le_max_left _ _) hx)
  have hxx : max (max 1 (Int.natAbs b : ℝ)) (max x0 x3) ≤ (x : ℝ) :=
    hx2 x (le_trans (le_max_right _ _) hx)
  have hx1r : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxx
  have hbx : (Int.natAbs b : ℝ) ≤ (x : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxx
  have hx0' : x0 ≤ (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxx
  have hx3' : x3 ≤ (x : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxx
  have hx1' : 1 ≤ x := by exact_mod_cast hx1r
  set r' : ℕ := j - 1 - varpi b with hr'
  have hj : j - 1 = r' + varpi b := by omega
  have hrR : (r' : ℝ) ≤ R * Real.log (Real.log (x : ℝ)) := by
    rw [hr', rp_cast j (varpi b) hj1]; exact hjR
  have hmb : mb b x = Real.log (Real.log (x : ℝ)) - sb b := rfl
  have hrm : (r' : ℝ) ≤ R' * mb b x := by
    rw [hmb]
    have h1 : R' * ((1 - τ) * Real.log (Real.log (x : ℝ))) ≤
        R' * (Real.log (Real.log (x : ℝ)) - sb b) :=
      mul_le_mul_of_nonneg_left (by linarith) hR'0.le
    have h2 : R' * ((1 - τ) * Real.log (Real.log (x : ℝ))) = R * Real.log (Real.log (x : ℝ)) := by
      rw [hτdef]; field_simp; ring
    linarith
  have hdivR' : flat = false → ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b :=
    fun hf => RCond_dvd_mid (by rw [hf] at hRC; exact hRC)
  have hX1_lo : (x : ℝ) ^ (1 / 2 : ℝ) ≤ ((2 * x : ℕ) : ℝ) := by
    push_cast
    calc (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1r (by norm_num)
      _ = (x : ℝ) := Real.rpow_one _
      _ ≤ 2 * (x : ℝ) := by linarith
  have hX1_hi : ((2 * x : ℕ) : ℝ) ≤ 3 * (x : ℝ) := by push_cast; linarith
  have hS0 := Sb_nonneg b
  have hm0 : 0 ≤ mb b x := by
    have hτ1 : τ < 1 := by rw [hτdef]; have := div_pos hR hR'0; linarith
    rw [hmb]; nlinarith
  have hT0 : 0 ≤ mb b x ^ r' / (Nat.factorial r' : ℝ) := by positivity
  have hY1 : ∀ u0 : ℝ, 2 ≤ u0 → u0 ≤ Real.log (x : ℝ) ^ ((1 : ℝ) / 2) →
      YlS flat b (2 * x) (r' + varpi b) (fun _ => True) u0 ≤
        K4 * u0 * Real.exp (-u0) * (mb b x ^ r' / (Nat.factorial r' : ℝ)) := by
    intro u0 hu2 hu
    obtain ⟨hW1, hW2⟩ := hW (x : ℝ) hx0' b hb hbx r' hrm ((2 * x : ℕ) : ℝ) u0
      hX1_lo hX1_hi hu2 hu (fun _ => True) 1 (Or.inl rfl)
    simp only [Nat.floor_natCast, pow_one] at hW1 hW2
    cases flat
    · simpa only [YlS, wF, wT, mb, sb, varpi, Bool.false_eq_true, ↓reduceIte] using (hW2 (hdivR' rfl)).1
    · simpa only [YlS, wF, wT, mb, sb, varpi, ↓reduceIte] using hW1.1
  have hY2 : ∀ (S : ℕ → Prop) (u0 : ℝ), 2 ≤ u0 → u0 ≤ Real.log (x : ℝ) ^ ((1 : ℝ) / 2) →
      YlS flat b (2 * x) (r' + varpi b) S 1 ≤ u0 * MxS flat b x (r' + varpi b) S +
        K4 * u0 * Real.exp (-u0) * (mb b x ^ r' / (Nat.factorial r' : ℝ)) := by
    intro S u0 hu2 hu
    obtain ⟨hW1, hW2⟩ := hW (x : ℝ) hx0' b hb hbx r' hrm ((2 * x : ℕ) : ℝ) u0
      hX1_lo hX1_hi hu2 hu S 1 (Or.inl rfl)
    simp only [Nat.floor_natCast, pow_one] at hW1 hW2
    cases flat
    · simpa only [YlS, MxS, wF, wT, mb, sb, varpi, Bool.false_eq_true, ↓reduceIte] using (hW2 (hdivR' rfl)).2
    · simpa only [YlS, MxS, wF, wT, mb, sb, varpi, ↓reduceIte] using hW1.2
  have hM3 : ∀ γ : ℝ, 0 < γ → γ ≤ γR → ∀ V : Finset ℕ,
      (∀ p ∈ V, p.Prime ∧ Odd p ∧ (p : ℝ) ≤ (x : ℝ) ∧ ¬ ((p : ℤ) ∣ b)) →
      γ * (mb b x + 2) ≤ ∑ p ∈ V, tpb b p →
      MrD3 flat b x (r' + varpi b) V ≤ K3 * Real.exp (-γ * (r' : ℝ)) *
        (mb b x ^ r' / (Nat.factorial r' : ℝ)) := by
    intro γ hγ hγR' V hV hsum
    obtain ⟨_, _, hc, hd⟩ := hM (x : ℝ) hx3' b hb hbx r' hrm
    cases flat
    · simpa only [MrD3, wF, wT, mb, sb, varpi, tpb, Bool.false_eq_true, ↓reduceIte] using
        (hd (hdivR' rfl)).2.2 γ hγ (hγR'.trans (min_le_right _ _)) V hV hsum
    · simpa only [MrD3, wF, wT, mb, sb, varpi, tpb, ↓reduceIte] using
        hc γ hγ (hγR'.trans (min_le_left _ _)) V hV hsum
  refine ⟨?_, ?_⟩
  · intro u0 hu2 hu
    rw [hj, Ysum_eq flat b (2 * x) _ (by omega)]
    have h := hY1 u0 hu2 hu
    have h2 : Sb b * YlS flat b (2 * x) (r' + varpi b) (fun _ => True) u0 ≤
        Sb b * (K4 * u0 * Real.exp (-u0) * (mb b x ^ r' / (Nat.factorial r' : ℝ))) :=
      mul_le_mul_of_nonneg_left h hS0
    have h3 : Sb b * (K4 * u0 * Real.exp (-u0) * (mb b x ^ r' / (Nat.factorial r' : ℝ))) ≤
        (K3 + K4) * u0 * Real.exp (-u0) * (Sb b * (mb b x ^ r' / (Nat.factorial r' : ℝ))) := by
      have e : Sb b * (K4 * u0 * Real.exp (-u0) * (mb b x ^ r' / (Nat.factorial r' : ℝ))) =
          K4 * (u0 * Real.exp (-u0) * (Sb b * (mb b x ^ r' / (Nat.factorial r' : ℝ)))) := by ring
      have e2 : (K3 + K4) * u0 * Real.exp (-u0) * (Sb b * (mb b x ^ r' / (Nat.factorial r' : ℝ))) =
          (K3 + K4) * (u0 * Real.exp (-u0) * (Sb b * (mb b x ^ r' / (Nat.factorial r' : ℝ)))) := by
        ring
      rw [e, e2]
      apply mul_le_mul_of_nonneg_right (by linarith)
      have : 0 ≤ u0 := by linarith
      positivity
    linarith
  · intro γ hγ hγR' V hV hsum u0 hu2 hu
    rw [hj, Ysum_eq flat b (2 * x) _ (by omega)]
    have h1 := hY2 (fun d => ∀ p ∈ V, ¬ p ∣ d) u0 hu2 hu
    have h2 := Mx_le flat b x (r' + varpi b) hx1' V
    have h3 := hM3 γ hγ hγR' V hV hsum
    set T := mb b x ^ r' / (Nat.factorial r' : ℝ) with hT
    have hu0 : 0 ≤ u0 := by linarith
    have h4 : YlS flat b (2 * x) (r' + varpi b) (fun d => ∀ p ∈ V, ¬ p ∣ d) 1 ≤
        u0 * (K3 * Real.exp (-γ * (r' : ℝ)) * T) + K4 * u0 * Real.exp (-u0) * T := by
      have := mul_le_mul_of_nonneg_left (h2.trans h3) hu0
      linarith
    have h5 : Sb b * YlS flat b (2 * x) (r' + varpi b) (fun d => ∀ p ∈ V, ¬ p ∣ d) 1 ≤
        Sb b * (u0 * (K3 * Real.exp (-γ * (r' : ℝ)) * T) + K4 * u0 * Real.exp (-u0) * T) :=
      mul_le_mul_of_nonneg_left h4 hS0
    have hX : 0 ≤ u0 * (Sb b * T) := by positivity
    have he1 : 0 ≤ Real.exp (-γ * (r' : ℝ)) := (Real.exp_pos _).le
    have he2 : 0 ≤ Real.exp (-u0) := (Real.exp_pos _).le
    have e : Sb b * (u0 * (K3 * Real.exp (-γ * (r' : ℝ)) * T) + K4 * u0 * Real.exp (-u0) * T) =
        K3 * Real.exp (-γ * (r' : ℝ)) * (u0 * (Sb b * T)) +
          K4 * Real.exp (-u0) * (u0 * (Sb b * T)) := by ring
    have e2 : (K3 + K4) * u0 * (Real.exp (-γ * (r' : ℝ)) + Real.exp (-u0)) * (Sb b * T) =
        (K3 + K4) * Real.exp (-γ * (r' : ℝ)) * (u0 * (Sb b * T)) +
          (K3 + K4) * Real.exp (-u0) * (u0 * (Sb b * T)) := by ring
    have h6 : K3 * Real.exp (-γ * (r' : ℝ)) * (u0 * (Sb b * T)) ≤
        (K3 + K4) * Real.exp (-γ * (r' : ℝ)) * (u0 * (Sb b * T)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) he1) hX
    have h7 : K4 * Real.exp (-u0) * (u0 * (Sb b * T)) ≤
        (K3 + K4) * Real.exp (-u0) * (u0 * (Sb b * T)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) he2) hX
    rw [e] at h5
    rw [e2]
    linarith

/-! ## Square-marked `e_n` tail bound -/

lemma Pplus_dvd_self (n : ℕ) : Pplus n ∣ n := by
  unfold Pplus
  split_ifs with h
  · exact Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ h)
  · exact one_dvd n

lemma flawed_bound (b : ℤ) (R : ℝ) (hR : 0 < R) (η : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ (flat : Bool) (j : ℕ), 1 ≤ j - 1 - varpi b →
      ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      (∑ n ∈ Sset η b x j,
        if ∃ h : ℕ, 1 ≤ h ∧ h ≤ BOf x ∧ ∃ p ∈ markP (lam0Of x) b h, p ^ 2 ∣ n / Pplus n
        then rSel flat b n else 0) ≤ ε * HL b x (j - 1 - varpi b) := by
  set κ : ℝ := R * Real.log (2 * R + 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  obtain ⟨x1, hx1⟩ := sb_small b (1 / 2) (by norm_num)
  obtain ⟨x2, hx2⟩ := rho_le_log
  obtain ⟨x3, hx3⟩ := ev_exp_lam0_ge (κ + 2) (4 / ε) (by positivity) (by positivity)
  refine ⟨max (max x1 x2) (max x3 (max (Int.natAbs b) 1)), ?_⟩
  intro x hx flat j hj1 hj2
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hbx : Int.natAbs b ≤ x := by omega
  have hxone : 1 ≤ x := by omega
  obtain ⟨hL2one, hsb⟩ := hx1 x hx1'
  obtain ⟨hL1, hlam04, hexp_ge⟩ := hx3 x hx3'
  have hL0 : 0 < Real.log (x : ℝ) := by linarith
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  set r' := j - 1 - varpi b with hr'
  have hj2' : 2 ≤ j := by omega
  have hr'R : (r' : ℝ) ≤ R * Real.log (Real.log (x : ℝ)) := by
    rw [hr', rp_cast j (varpi b) hj1]; exact hj2
  have hm : Real.log (Real.log (x : ℝ)) / 2 ≤ mb b x := by unfold mb; linarith
  have hHL := HL_lower b R hR x r' hL0 hL2one hj1 hr'R hm
  have hS0 := Sb_nonneg b
  set Y : ℕ := Nat.floor (Real.exp (lam0Of x)) with hYdef
  have hexp1 : 2 ≤ Real.exp (lam0Of x) := by
    have := Real.add_one_le_exp (lam0Of x); linarith
  have hY1 : 1 ≤ Y := Nat.le_floor (by push_cast; linarith)
  have hYle : (Y : ℝ) ≤ Real.exp (lam0Of x) := Nat.floor_le (Real.exp_pos _).le
  have hYge : Real.exp (lam0Of x) / 2 ≤ (Y : ℝ) := by
    have := Nat.sub_one_lt_floor (Real.exp (lam0Of x)); linarith
  set C := (Finset.range (x + Int.natAbs b + 1)).filter (fun n => n ≠ 0 ∧
      ∃ l : ℕ, Nat.Prime l ∧ Y < l ∧ l ^ 2 ∣ n) with hC
  have hpt : ∀ n ∈ Sset η b x j,
      (if ∃ h : ℕ, 1 ≤ h ∧ h ≤ BOf x ∧ ∃ p ∈ markP (lam0Of x) b h, p ^ 2 ∣ n / Pplus n
        then rSel flat b n else 0) ≤
      (if n ∈ C then Sb b * Real.log (x : ℝ) else 0) := by
    intro n hn
    rw [Sset, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnx, -, -, hΩ⟩ := hn
    have hn0 : n ≠ 0 := by rintro rfl; simp at hΩ; omega
    split_ifs with h1 h2
    · refine le_trans (rSel_le_Sbe flat b n) (le_trans (Sbe_le_rho b n) ?_)
      exact mul_le_mul_of_nonneg_left (hx2 x hx2' n (by omega) (by omega)) hS0
    · exfalso
      apply h2
      obtain ⟨h, hh1, -, p, hp, hp2⟩ := h1
      have hpm := (mem_markP _ _ _ _).mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn0, p, hpm.1, ?_,
        dvd_trans hp2 (Nat.div_dvd_of_dvd (Pplus_dvd_self n))⟩
      have h3 : Real.exp (lam0Of x) ≤ Real.exp (((2 : ℕ) ^ (h - 1) : ℝ) * lam0Of x) :=
        exp_le_mark (lam0Of x) (by linarith) (h - 1)
      have : (Y : ℝ) < (p : ℝ) := by linarith [hpm.2.1]
      exact_mod_cast this
    · exact mul_nonneg hS0 hL0.le
    · exact le_refl _
  have hsum : (∑ n ∈ Sset η b x j,
        if ∃ h : ℕ, 1 ≤ h ∧ h ≤ BOf x ∧ ∃ p ∈ markP (lam0Of x) b h, p ^ 2 ∣ n / Pplus n
        then rSel flat b n else 0) ≤ Sb b * Real.log (x : ℝ) * (C.card : ℝ) := by
    refine le_trans (Finset.sum_le_sum hpt) ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) ?_
    · intro n _ _; split_ifs
      · exact mul_nonneg hS0 hL0.le
      · exact le_refl _
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfc : (Finset.range (x + Int.natAbs b + 1)).filter (fun n => n ∈ C) = C :=
        Finset.ext fun n => by
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
      rw [hfc, mul_comm]
  have hcnt := bad_count (x + Int.natAbs b) Y hY1
  have hxadd : ((x + Int.natAbs b : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by
    push_cast
    have : (Int.natAbs b : ℝ) ≤ (x : ℝ) := by exact_mod_cast hbx
    linarith
  set P : ℝ := Real.log (x : ℝ) ^ (-κ) with hP
  have hLpow : Real.log (x : ℝ) ^ (κ + 2) * P = Real.log (x : ℝ) ^ 2 := by
    rw [hP, ← Real.rpow_add hL0, show κ + 2 + -κ = ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have htail : Sb b * Real.log (x : ℝ) * (((x + Int.natAbs b : ℕ) : ℝ) / (Y : ℝ)) ≤
      ε * (Sb b * (x : ℝ) * P / Real.log (x : ℝ)) := by
    have h1 : ((x + Int.natAbs b : ℕ) : ℝ) / (Y : ℝ) ≤ 4 * (x : ℝ) / Real.exp (lam0Of x) := by
      calc ((x + Int.natAbs b : ℕ) : ℝ) / (Y : ℝ)
          ≤ (2 * (x : ℝ)) / (Real.exp (lam0Of x) / 2) :=
            div_le_div₀ (by positivity) hxadd (by positivity) hYge
        _ = 4 * (x : ℝ) / Real.exp (lam0Of x) := by ring
    have h2 : 4 * (x : ℝ) / Real.exp (lam0Of x) ≤ ε * (x : ℝ) / Real.log (x : ℝ) ^ (κ + 2) := by
      calc 4 * (x : ℝ) / Real.exp (lam0Of x)
          ≤ 4 * (x : ℝ) / (4 / ε * Real.log (x : ℝ) ^ (κ + 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_ge
        _ = ε * (x : ℝ) / Real.log (x : ℝ) ^ (κ + 2) := by field_simp
    have h3 : Sb b * Real.log (x : ℝ) * (ε * (x : ℝ) / Real.log (x : ℝ) ^ (κ + 2)) =
        ε * (Sb b * (x : ℝ) * P / Real.log (x : ℝ)) := by
      have hne1 : Real.log (x : ℝ) ^ (κ + 2) ≠ 0 := (Real.rpow_pos_of_pos hL0 _).ne'
      have hne2 : Real.log (x : ℝ) ≠ 0 := hL0.ne'
      have hPeq : P = Real.log (x : ℝ) ^ 2 / Real.log (x : ℝ) ^ (κ + 2) := by
        rw [eq_div_iff hne1, mul_comm]; exact hLpow
      rw [hPeq]; field_simp
    have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) (mul_nonneg hS0 hL0.le)
    linarith
  have hmul_cnt := mul_le_mul_of_nonneg_left hcnt (mul_nonneg hS0 hL0.le)
  have h3 : ε * (Sb b * (x : ℝ) * P / Real.log (x : ℝ)) ≤ ε * HL b x r' :=
    mul_le_mul_of_nonneg_left hHL hε.le
  linarith

end KOA2L

end

end KcSatheShift
