import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110A1
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110W

/-!
# Step 4 of Proposition 11.10 (KOB): lemmas for `BlkA2L` (lower bound for `M`)

* `w•(e) = 1` for a suitable `e` (prime factors in the sets `V_i`, not square-marked):
  the greedy chain of `KcOmegaChainPattern` is defined and is the only chain with `Φ_J = 1`.
* `M ≥ Σ_(e suitable) S(N; e) π^λ_e(I)`.
* the integers `n ∈ I` with `Ω(n) = j` that do not come from a suitable `e_n` and a large
  `q_n = P⁺(n)`: `Σ1` (small `q_n`, Lemma 11.6), `Σ2` (`e_n` misses some `V_i`, Lemmas 11.5(c)
  and 11.6), and the square-marked integers.
-/

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

namespace KOB2L

/-! ## The greedy chain -/

/-- the greedy chain of `KcOmegaChainPattern` for a set of indices `H` -/
def grF (H : Finset ℕ) (t : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (sInf {h : ℕ | h ∈ H})
    (fun _ g => sInf {h : ℕ | h ∈ H ∧ g + 3 ≤ h}) t

lemma grF_zero (H : Finset ℕ) : grF H 0 = sInf {h : ℕ | h ∈ H} := rfl

lemma grF_succ (H : Finset ℕ) (t : ℕ) :
    grF H (t + 1) = sInf {h : ℕ | h ∈ H ∧ grF H t + 3 ≤ h} := rfl

lemma greedy (H : Finset ℕ) (k : ℕ) (hs : ℕ → ℕ) (hmem : ∀ i, i < k → hs i ∈ H)
    (hgap : ∀ i, i + 1 < k → hs i + 3 ≤ hs (i + 1)) :
    ∀ i, i < k → grF H i ∈ H ∧ grF H i ≤ hs i ∧ (i + 1 < k → grF H i + 3 ≤ grF H (i + 1)) := by
  have hbase : ∀ i, i < k → grF H i ∈ H ∧ grF H i ≤ hs i := by
    intro i
    induction i with
    | zero =>
      intro hk
      have hne : ({h : ℕ | h ∈ H}).Nonempty := ⟨hs 0, hmem 0 hk⟩
      exact ⟨Nat.sInf_mem hne, Nat.sInf_le (hmem 0 hk)⟩
    | succ i ih =>
      intro hk
      have h1 := ih (by omega)
      have hmem' : hs (i + 1) ∈ {h : ℕ | h ∈ H ∧ grF H i + 3 ≤ h} :=
        ⟨hmem (i + 1) hk, by have := hgap i hk; omega⟩
      rw [grF_succ]
      exact ⟨(Nat.sInf_mem ⟨_, hmem'⟩).1, Nat.sInf_le hmem'⟩
  intro i hi
  refine ⟨(hbase i hi).1, (hbase i hi).2, fun hk => ?_⟩
  have h1 := hbase i hi
  have hmem' : hs (i + 1) ∈ {h : ℕ | h ∈ H ∧ grF H i + 3 ≤ h} :=
    ⟨hmem (i + 1) hk, by have := hgap i hk; omega⟩
  rw [grF_succ]
  exact (Nat.sInf_mem ⟨_, hmem'⟩).2

lemma greedy_mono (H : Finset ℕ) (k : ℕ) (hs : ℕ → ℕ) (hmem : ∀ i, i < k → hs i ∈ H)
    (hgap : ∀ i, i + 1 < k → hs i + 3 ≤ hs (i + 1)) :
    ∀ i i', i < i' → i' < k → grF H i + 3 ≤ grF H i' := by
  have hg := greedy H k hs hmem hgap
  intro i i' hii'
  induction i' with
  | zero => omega
  | succ i' ih =>
    intro hk
    have h2 := (hg i' (by omega)).2.2 hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hii' with h | h
    · have := ih h (by omega); omega
    · subst h; exact h2

/-- the greedy chain is the only chain `J` with `Φ_J = 1` -/
lemma sum_Phi_eq_one (H : Finset ℕ) (k B : ℕ) (hH : H ⊆ Icc 1 B) (hs : ℕ → ℕ)
    (hmem : ∀ i, i < k → hs i ∈ H) (hgap : ∀ i, i + 1 < k → hs i + 3 ≤ hs (i + 1)) :
    (∑ J ∈ chains k B, (if (∀ i ∈ Finset.range k, grF H i ∈ H) ∧
        (Finset.range k).image (fun i => grF H i) = J then (1:ℝ) else 0)) = 1 := by
  have hg := greedy H k hs hmem hgap
  have hall : ∀ i ∈ Finset.range k, grF H i ∈ H := fun i hi => (hg i (Finset.mem_range.1 hi)).1
  set J0 := (Finset.range k).image (fun i => grF H i) with hJ0
  have hinj : Set.InjOn (fun i => grF H i) (Finset.range k) := by
    intro i hi i' hi' h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := greedy_mono H k hs hmem hgap i i' hlt hi'; simp only at h; omega
    · have := greedy_mono H k hs hmem hgap i' i hlt hi; simp only at h; omega
  have hJ0mem : J0 ∈ chains k B := by
    unfold chains
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact hH (hall i hi)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    · intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hy
      have hii' : i ≠ i' := fun h => hxy (by rw [h])
      rcases lt_or_gt_of_ne hii' with hlt | hlt
      · have := greedy_mono H k hs hmem hgap i i' hlt (Finset.mem_range.1 hi'); right; omega
      · have := greedy_mono H k hs hmem hgap i' i hlt (Finset.mem_range.1 hi); left; omega
  have hcongr : ∀ J ∈ chains k B, (if (∀ i ∈ Finset.range k, grF H i ∈ H) ∧
      (Finset.range k).image (fun i => grF H i) = J then (1:ℝ) else 0) =
      (if J0 = J then (1:ℝ) else 0) := by
    intro J _
    by_cases h : J0 = J
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hall, h⟩), ite_eq_left_of_eq_true _ _ (eq_true h)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h h'.2)),
        ite_eq_right_of_eq_false _ _ (eq_false h)]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq]
  simp [hJ0mem]

/-! ## `w•(e) = 1` for a suitable `e` -/

lemma one_le_omegaI_of_mark (lam0 : ℝ) (N i e p : ℕ) (he : 1 ≤ e) (hp : p ∈ markP lam0 N i)
    (hpe : p ∣ e) : 1 ≤ omegaI lam0 N i e := by
  unfold omegaI
  apply Finset.one_le_card.2
  refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩⟩
  · have := Nat.le_of_dvd (by omega) hpe; omega
  · have h := (Finset.mem_filter.1 hp).2
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hpe⟩

lemma cStar_eq_gJ (flat : Bool) (lam0 : ℝ) (N B k r e : ℕ) (J : Finset ℕ)
    (hJ : J ∈ chains k B) (a : ℕ) (ha : a ∈ AJ lam0 N J) (hae : a ∣ e) (he : 1 ≤ e)
    (hΩ : ArithmeticFunction.cardFactors e = r) (hcop : Nat.Coprime e N)
    (hsq : flat = true → Squarefree e) :
    cStar flat lam0 N B k r J (e / a) = gJ lam0 N B J (e / a) := by
  obtain ⟨hJsub, hJcard⟩ := chains_sub hJ
  have hJ1 : ∀ j ∈ J, 1 ≤ j := fun j hj => (Finset.mem_Icc.1 (hJsub hj)).1
  obtain ⟨f, hf, rfl⟩ := (Bridge.mem_AJ lam0 N J a).1 ha
  have hΩa : ArithmeticFunction.cardFactors (∏ j : J, f j) = k := by
    rw [cardFactors_prod_primes Finset.univ f (fun j _ => (hf j).1), Finset.card_univ,
      Fintype.card_coe, hJcard]
  have ha0 : (∏ j : J, f j) ≠ 0 := by
    have := Bridge.pos_prod_marks f hf; omega
  have hd0 : e / (∏ j : J, f j) ≠ 0 := by
    intro h0
    rw [Nat.div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact ha0 h0
    · have := Nat.le_of_dvd (by omega) hae; omega
  have hΩd : ArithmeticFunction.cardFactors (e / (∏ j : J, f j)) + k = r := by
    have h1 := ArithmeticFunction.cardFactors_mul ha0 hd0
    rw [Nat.mul_div_cancel' hae, hΩ, hΩa] at h1
    omega
  have hcopd : Nat.Coprime (e / (∏ j : J, f j)) N :=
    Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hae) hcop
  unfold cStar
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hΩd, hcopd⟩)]
  cases flat with
  | false => simp
  | true =>
    have hsqd : Squarefree (e / (∏ j : J, f j)) := (hsq rfl).squarefree_of_dvd (Nat.div_dvd_of_dvd hae)
    simp only [hsqd, ↓reduceIte, mul_one]

/-- **Lemma 11.9(i) + Step 0**: `w•(e) = 1` when `e` has a prime factor in the intervals of
indices `hs 0 < hs 1 < ...` (gaps `≥ 3`) and is not square-marked. -/
lemma w_eq_one (flat : Bool) (lam0 : ℝ) (hlam0 : 1 ≤ lam0) (N B k r e : ℕ) (hN : N ≠ 0)
    (hk : 1 ≤ k) (hkB : k ≤ B) (he : 1 ≤ e) (hΩ : ArithmeticFunction.cardFactors e = r)
    (hcop : Nat.Coprime e N) (hsq : flat = true → Squarefree e)
    (hns : ∀ p : ℕ, (∃ i, 1 ≤ i ∧ i ≤ B ∧ p ∈ markP lam0 N i) → ¬ (p ^ 2 ∣ e))
    (hs : ℕ → ℕ) (hs1 : ∀ i, i < k → 1 ≤ hs i ∧ hs i ≤ B)
    (hgap : ∀ i, i + 1 < k → hs i + 3 ≤ hs (i + 1))
    (hmark : ∀ i, i < k → ∃ p ∈ markP lam0 N (hs i), p ∣ e) :
    (∑ J ∈ chains k B, ∑ a ∈ (AJ lam0 N J).filter (fun a => a ∣ e),
      cStar flat lam0 N B k r J (e / a)) = 1 := by
  have hN' : (N:ℤ) ≠ 0 := by exact_mod_cast hN
  obtain ⟨-, hc2, -, -⟩ := Conjectures.Goldbach.KcOmegaChainPattern (N:ℤ) lam0 B k hN' hlam0 hk hkB e he
  set H : Finset ℕ := (Finset.Icc 1 B).filter (fun i => 1 ≤ omegaI lam0 N i e) with hHdef
  have hstep1 : ∀ J ∈ chains k B, (∑ a ∈ (AJ lam0 N J).filter (fun a => a ∣ e),
      cStar flat lam0 N B k r J (e / a)) =
      (if (∀ i ∈ Finset.range k, grF H i ∈ H) ∧
        (Finset.range k).image (fun i => grF H i) = J then (1:ℝ) else 0) := by
    intro J hJ
    have hg : (∑ a ∈ (AJ lam0 N J).filter (fun a => a ∣ e), gJ lam0 N B J (e / a)) =
        (((if (∀ i ∈ Finset.range k, grF H i ∈ H) ∧
          (Finset.range k).image (fun i => grF H i) = J then 1 else 0 : ℕ)) : ℝ) :=
      (hc2 J hJ).2.2 hns
    rw [Finset.sum_congr rfl (fun a ha => (cStar_eq_gJ flat lam0 N B k r e J hJ a
      (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2 he hΩ hcop hsq).symm)] at hg
    rw [hg]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hstep1]
  apply sum_Phi_eq_one H k B (Finset.filter_subset _ _) hs
  · intro i hi
    obtain ⟨p, hp, hpe⟩ := hmark i hi
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (hs1 i hi), one_le_omegaI_of_mark lam0 N _ e p he hp hpe⟩
  · exact hgap

/-! ## `M ≥ Σ_(e suitable) S(N; e) π^λ_e(I)` -/

lemma rhoFn_nonneg (e : ℕ) : 0 ≤ rhoFn e := by
  unfold rhoFn
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2:ℝ) < (p:ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2
  apply div_nonneg <;> linarith

lemma SNe_nonneg (N e : ℕ) : 0 ≤ SNe N e := by
  unfold SNe
  split_ifs
  · exact mul_nonneg (by linarith [KOP.Sstar_ge_one N]) (rhoFn_nonneg e)
  · exact le_rfl

lemma AJ_pos {lam0 : ℝ} {N : ℕ} {J : Finset ℕ} {a : ℕ} (ha : a ∈ AJ lam0 N J) : 1 ≤ a := by
  obtain ⟨f, hf, rfl⟩ := (Bridge.mem_AJ lam0 N J a).1 ha
  exact Bridge.pos_prod_marks f hf

lemma M_lower (flat : Bool) (lam η Bs : ℝ) (N k j : ℕ) (E : Finset ℕ)
    (hE : ∀ e ∈ E, 1 ≤ e ∧ e ≤ N)
    (hw : ∀ e ∈ E, (∑ J ∈ chains k (BOf Bs N), ∑ a ∈ (AJ (lam0Of Bs N) N J).filter (fun a => a ∣ e),
      cStar flat (lam0Of Bs N) N (BOf Bs N) k (j - 1) J (e / a)) = 1) :
    (∑ e ∈ E, SNe N e * (piLam lam η N e : ℝ)) ≤ Mfun flat lam η Bs N k j := by
  set lam0 := lam0Of Bs N
  set B := BOf Bs N
  set c : Finset ℕ → ℕ → ℝ := fun J d => cStar flat lam0 N B k (j - 1) J d with hc
  have hc0 : ∀ J d, 0 ≤ c J d := fun J d => cStar_nonneg _ _ _ _ _ _ _ _
  have hT0 : ∀ J a d, 0 ≤ c J d * SNe N (a * d) * (piLam lam η N (a * d) : ℝ) :=
    fun J a d => mul_nonneg (mul_nonneg (hc0 J d) (SNe_nonneg _ _)) (Nat.cast_nonneg _)
  have step1 : ∀ J, ∀ a ∈ AJ lam0 N J,
      (∑ e ∈ E.filter (fun e => a ∣ e), c J (e / a) * SNe N e * (piLam lam η N e : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 N, c J d * SNe N (a * d) * (piLam lam η N (a * d) : ℝ) := by
    intro J a ha
    have ha1 := AJ_pos ha
    have hrw : ∀ e ∈ E.filter (fun e => a ∣ e),
        c J (e / a) * SNe N e * (piLam lam η N e : ℝ) =
        c J (e / a) * SNe N (a * (e / a)) * (piLam lam η N (a * (e / a)) : ℝ) := by
      intro e he
      rw [Nat.mul_div_cancel' (Finset.mem_filter.1 he).2]
    rw [Finset.sum_congr rfl hrw]
    rw [← Finset.sum_image (f := fun d => c J d * SNe N (a * d) * (piLam lam η N (a * d) : ℝ))
      (g := fun e => e / a)]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hd
        have he' := Finset.mem_filter.1 he
        have h1 := hE e he'.1
        rw [Finset.mem_Icc]
        constructor
        · exact Nat.div_pos (Nat.le_of_dvd (by omega) he'.2) (by omega)
        · exact (Nat.div_le_self _ _).trans h1.2
      · intro d _ _; exact hT0 J a d
    · intro x hx y hy hxy
      have hx' := (Finset.mem_filter.1 hx).2
      have hy' := (Finset.mem_filter.1 hy).2
      simp only at hxy
      rw [← Nat.mul_div_cancel' hx', ← Nat.mul_div_cancel' hy', hxy]
  have hM : Mfun flat lam η Bs N k j = ∑ J ∈ chains k B, ∑ a ∈ AJ lam0 N J,
      ∑ d ∈ Finset.Icc 1 N, c J d * SNe N (a * d) * (piLam lam η N (a * d) : ℝ) := rfl
  rw [hM]
  calc (∑ e ∈ E, SNe N e * (piLam lam η N e : ℝ))
      = ∑ e ∈ E, ∑ J ∈ chains k B, ∑ a ∈ (AJ lam0 N J).filter (fun a => a ∣ e),
          c J (e / a) * SNe N e * (piLam lam η N e : ℝ) := by
        apply Finset.sum_congr rfl
        intro e he
        rw [← one_mul (SNe N e * (piLam lam η N e : ℝ)), ← hw e he, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro J _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ = ∑ J ∈ chains k B, ∑ a ∈ AJ lam0 N J, ∑ e ∈ E.filter (fun e => a ∣ e),
          c J (e / a) * SNe N e * (piLam lam η N e : ℝ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro J _
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum (fun J _ => Finset.sum_le_sum (fun a ha => step1 J a ha))

/-! ## `r(n)` against `r(e_n)` -/

/-- the factor `(q - 1)/(q - 2)` (`1` for `q = 2`) -/
def facQ (q : ℕ) : ℝ := if q = 2 then 1 else ((q:ℝ) - 1) / ((q:ℝ) - 2)

lemma facQ_ge_one {q : ℕ} (hq : q.Prime) : 1 ≤ facQ q := by
  unfold facQ
  split_ifs with h
  · exact le_rfl
  · have : (3:ℝ) ≤ q := by
      have := hq.two_le
      have : 3 ≤ q := by omega
      exact_mod_cast this
    rw [le_div_iff₀ (by linarith)]; linarith

lemma facQ_le_two {q : ℕ} (hq : q.Prime) : facQ q ≤ 2 := by
  unfold facQ
  split_ifs with h
  · norm_num
  · have : (3:ℝ) ≤ q := by
      have := hq.two_le
      have : 3 ≤ q := by omega
      exact_mod_cast this
    rw [div_le_iff₀ (by linarith)]; linarith

lemma facQ_le {q : ℕ} (h4 : 4 ≤ q) : facQ q ≤ 1 + 2 / (q:ℝ) := by
  unfold facQ
  have hq2 : q ≠ 2 := by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hq2)]
  have h4' : (4:ℝ) ≤ q := by exact_mod_cast h4
  rw [div_le_iff₀ (by linarith)]
  have : (1 + 2 / (q:ℝ)) * ((q:ℝ) - 2) = (q:ℝ) - 4 / (q:ℝ) := by field_simp; ring
  rw [this]
  have : 4 / (q:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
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
        Finset.prod_insert (fun h => hmem (Finset.mem_filter.1 h).1)]
      have hq2 : q ≠ 2 := by omega
      unfold facQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hq2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      nlinarith

lemma rSel_nonneg (flat : Bool) (N n : ℕ) : 0 ≤ rSel flat N n := by
  have h := SNe_nonneg N n
  unfold rSel
  split_ifs <;> simp [h]

lemma rSel_le_SNe (flat : Bool) (N n : ℕ) : rSel flat N n ≤ SNe N n := by
  unfold rSel
  have h := SNe_nonneg N n
  split_ifs <;> simp [h]

/-- `r•(e q) ≤ (q-1)/(q-2) r•(e)` (with `2 ∣ e` if `q = 2`) -/
lemma rSel_mul_le (flat : Bool) (N e q : ℕ) (he : e ≠ 0) (hq : q.Prime) (hq2 : q = 2 → 2 ∣ e) :
    rSel flat N (e * q) ≤ facQ q * rSel flat N e := by
  have hf1 := facQ_ge_one hq
  have hre := rSel_nonneg flat N e
  by_cases hc : Nat.Coprime (e * q) N ∧ Even (N * (e * q))
  · have hcop : Nat.Coprime e N := Nat.Coprime.coprime_dvd_left (dvd_mul_right e q) hc.1
    have hev : Even (N * e) := by
      by_cases h2 : q = 2
      · rcases hq2 h2 with ⟨c, hc'⟩
        exact ⟨N * c, by rw [hc']; ring⟩
      · have h2' : (2:ℕ) ∣ N * (e * q) := even_iff_two_dvd.1 hc.2
        rw [← mul_assoc] at h2'
        rcases (Nat.prime_two.dvd_mul).1 h2' with h | h
        · exact even_iff_two_dvd.2 h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h).symm h2
    have hSn : SNe N (e * q) = Sstar N * rhoFn (e * q) := by
      unfold SNe; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have hSe : SNe N e = Sstar N * rhoFn e := by
      unfold SNe; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hcop, hev⟩)]
    have hS := KOP.Sstar_ge_one N
    have hrho := rhoFn_mul_prime e q he hq
    have hSle : SNe N (e * q) ≤ facQ q * SNe N e := by
      rw [hSn, hSe]
      calc Sstar N * rhoFn (e * q) ≤ Sstar N * (facQ q * rhoFn e) :=
            mul_le_mul_of_nonneg_left hrho (by linarith)
        _ = facQ q * (Sstar N * rhoFn e) := by ring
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
        exact mul_nonneg (by linarith) (mul_nonneg (by split_ifs <;> norm_num) (SNe_nonneg N e))
  · have h0 : SNe N (e * q) = 0 := by
      unfold SNe; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    have : rSel flat N (e * q) = 0 := by unfold rSel; rw [h0]; simp
    rw [this]
    exact mul_nonneg (by linarith) hre

/-! ## Prime counting and the largest prime factor -/

lemma card_primes_eq (n : ℕ) :
    (((Finset.range (n + 1)).filter Nat.Prime).card : ℝ) = (Nat.primeCounting n : ℝ) := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-- Chebyshev: `π(y) ≤ Cπ y / log y` for `y ≥ 2` -/
lemma prime_count : ∃ Cπ : ℝ, 1 ≤ Cπ ∧ ∀ y : ℝ, 2 ≤ y →
    (((Finset.range (Nat.floor y + 1)).filter Nat.Prime).card : ℝ) ≤ Cπ * y / Real.log y := by
  obtain ⟨x0, hx0⟩ := eventually_atTop.1
    ((Chebyshev.eventually_primeCounting_le (ε := 1) one_pos).and (eventually_ge_atTop (2:ℝ)))
  set x1 := max x0 2 with hx1
  have hx12 : 2 ≤ x1 := le_max_right _ _
  have hlx1 : 0 < Real.log x1 := Real.log_pos (by linarith)
  refine ⟨max 1 (max (Real.log 4 + 1) (2 * Real.log x1)), le_max_left _ _, ?_⟩
  intro y hy
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  rw [card_primes_eq]
  by_cases hyx : x0 ≤ y
  · have h := (hx0 y hyx).1
    calc ((Nat.primeCounting (Nat.floor y)) : ℝ) ≤ (Real.log 4 + 1) * y / Real.log y := h
      _ ≤ max 1 (max (Real.log 4 + 1) (2 * Real.log x1)) * y / Real.log y := by
          apply div_le_div_of_nonneg_right _ hly.le
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact (le_max_left _ _).trans (le_max_right _ _)
  · have hyx1 : y ≤ x1 := (not_le.1 hyx).le.trans (le_max_left _ _)
    have h1 : ((Nat.primeCounting (Nat.floor y)) : ℝ) ≤ 2 * y := by
      have : Nat.primeCounting (Nat.floor y) ≤ Nat.floor y + 1 := by
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
        exact (Finset.card_filter_le _ _).trans (by simp)
      have h2 : ((Nat.floor y + 1 : ℕ) : ℝ) ≤ y + 1 := by push_cast; linarith [Nat.floor_le (by linarith : (0:ℝ) ≤ y)]
      have : ((Nat.primeCounting (Nat.floor y)) : ℝ) ≤ ((Nat.floor y + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hlogy : Real.log y ≤ Real.log x1 := Real.log_le_log (by linarith) hyx1
    calc ((Nat.primeCounting (Nat.floor y)) : ℝ) ≤ 2 * y := h1
      _ = 2 * Real.log y * y / Real.log y := by field_simp
      _ ≤ (2 * Real.log x1) * y / Real.log y := by
          apply div_le_div_of_nonneg_right _ hly.le
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          linarith
      _ ≤ max 1 (max (Real.log 4 + 1) (2 * Real.log x1)) * y / Real.log y := by
          apply div_le_div_of_nonneg_right _ hly.le
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact (le_max_right _ _).trans (le_max_right _ _)

lemma Pplus_mem' {n : ℕ} (h : n.primeFactors.Nonempty) : Pplus n ∈ n.primeFactors := by
  unfold Pplus; rw [dite_eq_left_of_eq_true (eq_true h)]; exact Finset.max'_mem _ _

lemma le_Pplus' {n p : ℕ} (hp : p ∈ n.primeFactors) : p ≤ Pplus n := by
  have h : n.primeFactors.Nonempty := ⟨p, hp⟩
  unfold Pplus; rw [dite_eq_left_of_eq_true (eq_true h)]; exact Finset.le_max' _ _ hp

lemma Pplus_le_of_dvd' {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hne : n.primeFactors.Nonempty) :
    Pplus d ≤ Pplus n := by
  by_cases h : d.primeFactors.Nonempty
  · exact le_Pplus' (Nat.primeFactors_mono hd hn (Pplus_mem' h))
  · have : Pplus d = 1 := by unfold Pplus; rw [dite_eq_right_of_eq_false (eq_false h)]
    rw [this]
    exact (Nat.prime_of_mem_primeFactors (Pplus_mem' hne)).one_lt.le

/-- the decomposition `n = e_n q_n` -/
lemma decomp (n : ℕ) (j : ℕ) (hj : 2 ≤ j) (hΩ : ArithmeticFunction.cardFactors n = j) :
    (Pplus n).Prime ∧ n / Pplus n * Pplus n = n ∧ 1 ≤ n / Pplus n ∧
      ArithmeticFunction.cardFactors (n / Pplus n) = j - 1 ∧
      Pplus (n / Pplus n) ≤ Pplus n ∧ (Pplus n = 2 → 2 ∣ n / Pplus n) := by
  have hn0 : n ≠ 0 := by intro h; rw [h] at hΩ; simp at hΩ; omega
  have hn1 : n ≠ 1 := by intro h; rw [h] at hΩ; simp at hΩ; omega
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
  have hmem := Pplus_mem' hne
  have hq := Nat.prime_of_mem_primeFactors hmem
  have hqd := Nat.dvd_of_mem_primeFactors hmem
  have hmul : n / Pplus n * Pplus n = n := Nat.div_mul_cancel hqd
  have he0 : n / Pplus n ≠ 0 := by intro h; rw [h, zero_mul] at hmul; exact hn0 hmul.symm
  have hΩe : ArithmeticFunction.cardFactors (n / Pplus n) = j - 1 := by
    have := ArithmeticFunction.cardFactors_mul he0 hq.ne_zero
    rw [hmul, hΩ, ArithmeticFunction.cardFactors_apply_prime hq] at this
    omega
  refine ⟨hq, hmul, Nat.one_le_iff_ne_zero.2 he0, hΩe, ?_, ?_⟩
  · exact Pplus_le_of_dvd' hn0 (Nat.div_dvd_of_dvd hqd) hne
  · intro h2
    have he1 : n / Pplus n ≠ 1 := by intro h; rw [h] at hΩe; simp at hΩe; omega
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 (Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨he0, he1⟩)
    have hpn : p ∈ n.primeFactors :=
      Nat.primeFactors_mono (Nat.div_dvd_of_dvd hqd) hn0 hp
    have hp2 : p ≤ 2 := h2 ▸ le_Pplus' hpn
    have hpp := Nat.prime_of_mem_primeFactors hp
    have : p = 2 := le_antisymm hp2 hpp.two_le
    rw [← this]; exact Nat.dvd_of_mem_primeFactors hp

/-! ## The sums `Σ1`, `Σ2` as weighted sums over `e` -/

/-- `v(d) = log N / log(N/d)` -/
def vfun (N d : ℕ) : ℝ := Real.log (N:ℝ) / Real.log ((N:ℝ) / (d:ℝ))

/-- `Y(S; u)` of Lemma 11.6 with `X1 = N`, `l = 1`, in terms of `r•` -/
def Ysum (flat : Bool) (N r : ℕ) (S : ℕ → Prop) (u : ℝ) : ℝ :=
  ∑ d ∈ Finset.range (N + 1),
    if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧ (d:ℝ) * (Pplus d : ℝ) ≤ (N:ℝ) ∧
      u ≤ vfun N d then rSel flat N d * vfun N d / (d:ℝ) else 0

lemma sigma_generic (flat : Bool) (N j : ℕ) (hj : 2 ≤ j) (hN : 2 ≤ N) (Cπ : ℝ) (hCπ : 1 ≤ Cπ)
    (hπ : ∀ y : ℝ, 2 ≤ y →
      (((Finset.range (Nat.floor y + 1)).filter Nat.Prime).card : ℝ) ≤ Cπ * y / Real.log y)
    (T : Finset ℕ) (hT : ∀ n ∈ T, 1 ≤ n ∧ n ≤ N ∧ ArithmeticFunction.cardFactors n = j)
    (Cl S : ℕ → Prop) (u : ℝ) (hu : 0 ≤ u)
    (hcl : ∀ n ∈ T, Cl n → S (n / Pplus n) ∧ u ≤ vfun N (n / Pplus n)) :
    (∑ n ∈ T, if Cl n then rSel flat N n else 0) ≤
      2 * Cπ * ((N:ℝ) / Real.log (N:ℝ)) * Ysum flat N (j - 1) S u := by
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos (by linarith)
  set e : ℕ → ℕ := fun n => n / Pplus n with he
  set T' := T.filter Cl with hT'
  set G : ℕ → ℝ := fun d => rSel flat N d * vfun N d / (d:ℝ) with hG
  rw [← Finset.sum_filter]
  -- pointwise `r(n) ≤ 2 r(e_n)`
  have hpt : ∀ n ∈ T', rSel flat N n ≤ 2 * rSel flat N (e n) := by
    intro n hn
    have hn' := hT n (Finset.mem_filter.1 hn).1
    obtain ⟨hq, hmul, he1, -, -, hq2⟩ := decomp n j hj hn'.2.2
    have h1 := rSel_mul_le flat N (e n) (Pplus n) (by simp only [he]; omega) hq hq2
    rw [show e n * Pplus n = n from hmul] at h1
    have h2 := facQ_le_two hq
    have h3 := rSel_nonneg flat N (e n)
    nlinarith
  -- the fibres
  have hfib : ∀ d ∈ T'.image e,
      (((T'.filter (fun n => e n = d)).card : ℝ)) ≤ Cπ * ((N:ℝ) / d) / Real.log ((N:ℝ) / d) ∧
        1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = j - 1 ∧ (d:ℝ) * (Pplus d : ℝ) ≤ (N:ℝ) ∧
        u ≤ vfun N d := by
    intro d hd
    obtain ⟨n0, hn0, rfl⟩ := Finset.mem_image.1 hd
    have hn0' := Finset.mem_filter.1 hn0
    have hTn := hT n0 hn0'.1
    obtain ⟨hq, hmul, he1, hΩe, hPe, -⟩ := decomp n0 j hj hTn.2.2
    have hcl0 := hcl n0 hn0'.1 hn0'.2
    have hd1 : (1:ℝ) ≤ (e n0 : ℝ) := by exact_mod_cast he1
    have hprod : (e n0 : ℝ) * (Pplus n0 : ℝ) ≤ (N:ℝ) := by
      have : e n0 * Pplus n0 ≤ N := by rw [show e n0 * Pplus n0 = n0 from hmul]; exact hTn.2.1
      exact_mod_cast this
    have hq2 : (2:ℝ) ≤ (Pplus n0 : ℝ) := by exact_mod_cast hq.two_le
    have hNd : (2:ℝ) ≤ (N:ℝ) / (e n0 : ℝ) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    refine ⟨?_, he1, hcl0.1, hΩe, ?_, hcl0.2⟩
    · calc (((T'.filter (fun n => e n = e n0)).card : ℝ))
          ≤ (((Finset.range (Nat.floor ((N:ℝ) / (e n0 : ℝ)) + 1)).filter Nat.Prime).card : ℝ) := by
            have : (T'.filter (fun n => e n = e n0)).card ≤
                ((Finset.range (Nat.floor ((N:ℝ) / (e n0 : ℝ)) + 1)).filter Nat.Prime).card := by
              apply Finset.card_le_card_of_injOn Pplus
              · intro n hn
                have hn' := Finset.mem_filter.1 hn
                have hnT := hT n (Finset.mem_filter.1 hn'.1).1
                obtain ⟨hqn, hmuln, -, -, -, -⟩ := decomp n j hj hnT.2.2
                rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
                refine ⟨?_, hqn⟩
                have hle : (e n0 : ℝ) * (Pplus n : ℝ) ≤ (N:ℝ) := by
                  have : e n0 * Pplus n ≤ N := by
                    rw [← hn'.2, show e n * Pplus n = n from hmuln]; exact hnT.2.1
                  exact_mod_cast this
                have : Pplus n ≤ Nat.floor ((N:ℝ) / (e n0 : ℝ)) := by
                  apply Nat.le_floor
                  rw [le_div_iff₀ (by linarith)]; linarith
                omega
              · intro x hx y hy hxy
                have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
                have hy' := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
                obtain ⟨-, hmx, -, -, -, -⟩ := decomp x j hj (hT x (Finset.mem_filter.1 hx'.1).1).2.2
                obtain ⟨-, hmy, -, -, -, -⟩ := decomp y j hj (hT y (Finset.mem_filter.1 hy'.1).1).2.2
                have ex : e x = e n0 := hx'.2
                have ey : e y = e n0 := hy'.2
                rw [← hmx, ← hmy]
                simp only [he] at ex ey ⊢
                rw [ex, ey, hxy]
            exact_mod_cast this
        _ ≤ Cπ * ((N:ℝ) / (e n0 : ℝ)) / Real.log ((N:ℝ) / (e n0 : ℝ)) := hπ _ hNd
    · calc (e n0 : ℝ) * (Pplus (e n0) : ℝ) ≤ (e n0 : ℝ) * (Pplus n0 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith); exact_mod_cast hPe
        _ ≤ N := hprod
  have hG0 : ∀ d, (1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = j - 1 ∧
      (d:ℝ) * (Pplus d : ℝ) ≤ (N:ℝ) ∧ u ≤ vfun N d) → 0 ≤ G d := by
    intro d hd
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd.1
    exact div_nonneg (mul_nonneg (rSel_nonneg _ _ _) (by linarith [hd.2.2.2.2])) (by linarith)
  calc (∑ n ∈ T', rSel flat N n) ≤ ∑ n ∈ T', 2 * rSel flat N (e n) := Finset.sum_le_sum hpt
    _ = ∑ d ∈ T'.image e, ∑ n ∈ T'.filter (fun n => e n = d), 2 * rSel flat N (e n) :=
        (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem e hn) _).symm
    _ = ∑ d ∈ T'.image e, ((T'.filter (fun n => e n = d)).card : ℝ) * (2 * rSel flat N d) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_congr rfl (fun n hn => by rw [(Finset.mem_filter.1 hn).2]), Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ ∑ d ∈ T'.image e, (2 * Cπ * ((N:ℝ) / Real.log (N:ℝ))) * G d := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hc, hd1, -, -, -, hv⟩ := hfib d hd
        have hd1' : (1:ℝ) ≤ d := by exact_mod_cast hd1
        have hr := rSel_nonneg flat N d
        have hid : Cπ * ((N:ℝ) / d) / Real.log ((N:ℝ) / d) * (2 * rSel flat N d) =
            (2 * Cπ * ((N:ℝ) / Real.log (N:ℝ))) * G d := by
          simp only [hG, vfun]
          field_simp
        rw [← hid]
        exact mul_le_mul_of_nonneg_right hc (by linarith)
    _ = (2 * Cπ * ((N:ℝ) / Real.log (N:ℝ))) * ∑ d ∈ T'.image e, G d := by rw [Finset.mul_sum]
    _ ≤ (2 * Cπ * ((N:ℝ) / Real.log (N:ℝ))) * Ysum flat N (j - 1) S u := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold Ysum
        calc (∑ d ∈ T'.image e, G d)
            = ∑ d ∈ T'.image e, (if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = j - 1 ∧
                (d:ℝ) * (Pplus d : ℝ) ≤ (N:ℝ) ∧ u ≤ vfun N d then G d else 0) := by
              apply Finset.sum_congr rfl
              intro d hd
              rw [ite_eq_left_of_eq_true _ _ (eq_true (hfib d hd).2)]
          _ ≤ _ := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro d hd
                obtain ⟨n0, hn0, rfl⟩ := Finset.mem_image.1 hd
                have hTn := hT n0 (Finset.mem_filter.1 hn0).1
                rw [Finset.mem_range]
                have : e n0 ≤ n0 := Nat.div_le_self _ _
                omega
              · intro d _ _
                split_ifs with h
                · exact hG0 d h
                · exact le_rfl

/-! ## The good integers -/

/-- the integers of `I` with `Ω(n) = j` -/
def Sset (η : ℝ) (N j : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun n : ℕ => η * (N:ℝ) ≤ (n:ℝ) ∧ (n:ℝ) ≤ (1 - η) * (N:ℝ) ∧
    ArithmeticFunction.cardFactors n = j)

lemma Sj_eq (flat : Bool) (η : ℝ) (N j : ℕ) : Sj flat η N j = ∑ n ∈ Sset η N j, rSel flat N n := rfl

/-- `n` is good: `q_n > N^λ`, `e_n` meets every `V_i` and is not square-marked -/
def Good (lam : ℝ) (lam0 : ℝ) (N B k : ℕ) (V : ℕ → Finset ℕ) (n : ℕ) : Prop :=
  (N:ℝ) ^ lam < (Pplus n : ℝ) ∧ (∀ i, 1 ≤ i → i ≤ k → ∃ p ∈ V i, p ∣ n / Pplus n) ∧
    ¬ (∃ h : ℕ, 1 ≤ h ∧ h ≤ B ∧ ∃ p ∈ markP lam0 N h, p ^ 2 ∣ n / Pplus n)

lemma good_part (flat : Bool) (lam η Bs : ℝ) (hη : 0 < η) (N k j : ℕ) (hj : 2 ≤ j) (hk : 1 ≤ k)
    (V : ℕ → Finset ℕ) (hN : 1 ≤ N) (hkB : k ≤ BOf Bs N) (hlam0 : 1 ≤ lam0Of Bs N)
    (hNlam : 4 ≤ (N:ℝ) ^ lam)
    (hVmark : ∀ i, 1 ≤ i → i ≤ k → ∀ p ∈ V i, ∃ h : ℕ, 1 ≤ h ∧ h ≤ BOf Bs N ∧
      p ∈ markP (lam0Of Bs N) N h)
    (hVgap : ∀ i, 1 ≤ i → i < k → ∀ p ∈ V i, ∀ p' ∈ V (i + 1), ∀ h h' : ℕ, 1 ≤ h →
      p ∈ markP (lam0Of Bs N) N h → p' ∈ markP (lam0Of Bs N) N h' → h + 3 ≤ h') :
    (∑ n ∈ Sset η N j, if Good lam (lam0Of Bs N) N (BOf Bs N) k V n then rSel flat N n else 0) ≤
      Mfun flat lam η Bs N k j + 2 * ((N:ℝ) ^ lam)⁻¹ * ∑ n ∈ Sset η N j, SNe N (n / Pplus n) := by
  set lam0 := lam0Of Bs N
  set B := BOf Bs N
  set e : ℕ → ℕ := fun n => n / Pplus n with he
  set T' := (Sset η N j).filter (fun n => Good lam lam0 N B k V n ∧ rSel flat N n ≠ 0) with hT'
  have hNpos : (0:ℝ) < (N:ℝ) ^ lam := by linarith
  have hmemS : ∀ n ∈ Sset η N j, n ≤ N ∧ η * (N:ℝ) ≤ (n:ℝ) ∧ (n:ℝ) ≤ (1 - η) * (N:ℝ) ∧
      ArithmeticFunction.cardFactors n = j := by
    intro n hn
    have h := Finset.mem_filter.1 hn
    exact ⟨Nat.lt_succ_iff.1 (Finset.mem_range.1 h.1), h.2⟩
  -- the pointwise bound
  have hpt : ∀ n ∈ T', rSel flat N n ≤ SNe N (e n) + 2 * ((N:ℝ) ^ lam)⁻¹ * SNe N (e n) := by
    intro n hn
    have hn' := Finset.mem_filter.1 hn
    obtain ⟨hq, hmul, he1, -, -, hq2⟩ := decomp n j hj (hmemS n hn'.1).2.2.2
    have h1 := rSel_mul_le flat N (e n) (Pplus n) (by simp only [he]; omega) hq hq2
    rw [show e n * Pplus n = n from hmul] at h1
    have hgt : (N:ℝ) ^ lam < (Pplus n : ℝ) := hn'.2.1.1
    have hq4 : 4 ≤ Pplus n := by
      have : (4:ℝ) < (Pplus n : ℝ) := by linarith
      exact_mod_cast this.le
    have h2 := facQ_le hq4
    have h3 : 2 / (Pplus n : ℝ) ≤ 2 * ((N:ℝ) ^ lam)⁻¹ := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact inv_anti₀ hNpos hgt.le
    have h4 := rSel_le_SNe flat N (e n)
    have h5 := rSel_nonneg flat N (e n)
    have h6 := SNe_nonneg N (e n)
    calc rSel flat N n ≤ facQ (Pplus n) * rSel flat N (e n) := h1
      _ ≤ (1 + 2 * ((N:ℝ) ^ lam)⁻¹) * SNe N (e n) := by
          apply mul_le_mul (by linarith) h4 h5 (by positivity)
      _ = _ := by ring
  -- the suitable integers
  set E := T'.image e with hE
  have hsuit : ∀ d ∈ E, (1 ≤ d ∧ d ≤ N) ∧
      (∑ J ∈ chains k B, ∑ a ∈ (AJ lam0 N J).filter (fun a => a ∣ d),
        cStar flat lam0 N B k (j - 1) J (d / a)) = 1 := by
    intro d hd
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hd
    have hn' := Finset.mem_filter.1 hn
    have hS := hmemS n hn'.1
    obtain ⟨hq, hmul, he1, hΩe, -, -⟩ := decomp n j hj hS.2.2.2
    have hen : e n ≤ n := Nat.div_le_self _ _
    refine ⟨⟨he1, by omega⟩, ?_⟩
    -- coprimality and squarefreeness from `r(n) ≠ 0`
    have hr := hn'.2.2
    have hcop : Nat.Coprime n N ∧ (flat = true → Squarefree n) := by
      by_contra hc
      apply hr
      unfold rSel SNe
      by_cases hc1 : Nat.Coprime n N
      · have hsq : flat = true ∧ ¬ Squarefree n := by
          by_contra h'
          exact hc ⟨hc1, fun hf => by by_contra hs; exact h' ⟨hf, hs⟩⟩
        rw [hsq.1]; simp [hsq.2]
      · simp [hc1]
    have hcope : Nat.Coprime (e n) N :=
      Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors
        (Pplus_mem' (Nat.nonempty_primeFactors.2 (by
          have := hq.two_le
          have : 1 ≤ e n := he1
          have : n = e n * Pplus n := hmul.symm
          nlinarith))))) hcop.1
    have hsqe : flat = true → Squarefree (e n) := fun hf =>
      (hcop.2 hf).squarefree_of_dvd ⟨Pplus n, hmul.symm⟩
    have hgood := hn'.2.1
    have hV := hgood.2.1
    have hns : ∀ p : ℕ, (∃ i, 1 ≤ i ∧ i ≤ B ∧ p ∈ markP lam0 N i) → ¬ (p ^ 2 ∣ e n) := by
      intro p ⟨i, hi1, hiB, hpi⟩ hp2
      exact hgood.2.2 ⟨i, hi1, hiB, p, hpi, hp2⟩
    have hch : ∀ i, ∃ h : ℕ, i < k → (1 ≤ h ∧ h ≤ B ∧ ∃ p ∈ V (i + 1), p ∣ e n ∧
        p ∈ markP lam0 N h) := by
      intro i
      by_cases hik : i < k
      · obtain ⟨p, hp, hpe⟩ := hV (i + 1) (by omega) (by omega)
        obtain ⟨h, h1, hB, hm⟩ := hVmark (i + 1) (by omega) (by omega) p hp
        exact ⟨h, fun _ => ⟨h1, hB, p, hp, hpe, hm⟩⟩
      · exact ⟨0, fun h => absurd h hik⟩
    set hs : ℕ → ℕ := fun i => Classical.choose (hch i) with hhs
    have hsspec : ∀ i, i < k → (1 ≤ hs i ∧ hs i ≤ B ∧ ∃ p ∈ V (i + 1), p ∣ e n ∧
        p ∈ markP lam0 N (hs i)) := fun i hi => Classical.choose_spec (hch i) hi
    apply w_eq_one flat lam0 hlam0 N B k (j - 1) (e n) (by omega) hk hkB he1 hΩe hcope hsqe hns hs
    · intro i hi; exact ⟨(hsspec i hi).1, (hsspec i hi).2.1⟩
    · intro i hi
      obtain ⟨-, -, p, hp, -, hpm⟩ := hsspec i (by omega)
      obtain ⟨-, -, p', hp', -, hpm'⟩ := hsspec (i + 1) hi
      exact hVgap (i + 1) (by omega) (by omega) p hp p' hp' (hs i) (hs (i + 1)) (hsspec i (by omega)).1
        hpm hpm'
    · intro i hi
      obtain ⟨-, -, p, -, hpe, hpm⟩ := hsspec i hi
      exact ⟨p, hpm, hpe⟩
  have hML := M_lower flat lam η Bs N k j E (fun d hd => (hsuit d hd).1) (fun d hd => (hsuit d hd).2)
  -- the fibres of `e` inject into the primes counted by `π^λ`
  have hfib : ∀ d ∈ E, (((T'.filter (fun n => e n = d)).card : ℝ)) ≤ (piLam lam η N d : ℝ) := by
    intro d hd
    have : (T'.filter (fun n => e n = d)).card ≤ piLam lam η N d := by
      unfold piLam
      apply Finset.card_le_card_of_injOn Pplus
      · intro n hn
        have hn' := Finset.mem_filter.1 (Finset.mem_coe.1 hn)
        have hn'' := Finset.mem_filter.1 hn'.1
        have hS := hmemS n hn''.1
        obtain ⟨hq, hmul, he1, -, hPe, -⟩ := decomp n j hj hS.2.2.2
        have hdn : d * Pplus n = n := by rw [← hn'.2]; exact hmul
        have hNr : (0:ℝ) < N := by exact_mod_cast hN
        have hnN : n < N := by
          have : (n:ℝ) < N := by nlinarith [hS.2.2.1]
          exact_mod_cast this
        have hcast : ((N - d * Pplus n : ℕ) : ℝ) = (N:ℝ) - (n:ℝ) := by
          rw [hdn, Nat.cast_sub hnN.le]
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        have hPn : Pplus n ≤ n := by
          have hd1 : 0 < d := by rw [← hn'.2]; exact he1
          calc Pplus n ≤ d * Pplus n := Nat.le_mul_of_pos_left _ hd1
            _ = n := hdn
        refine ⟨by have := hS.1; omega, hq, by rw [hdn]; exact hnN, ?_, ?_, hn''.2.1.1, ?_⟩
        · rw [hcast]; linarith [hS.2.2.1]
        · rw [hcast]; linarith [hS.2.1]
        · rw [← hn'.2]; exact hPe
      · intro x hx y hy hxy
        have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
        have hy' := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
        obtain ⟨-, hmx, -, -, -, -⟩ := decomp x j hj (hmemS x (Finset.mem_filter.1 hx'.1).1).2.2.2
        obtain ⟨-, hmy, -, -, -, -⟩ := decomp y j hj (hmemS y (Finset.mem_filter.1 hy'.1).1).2.2.2
        have ex : e x = d := hx'.2
        have ey : e y = d := hy'.2
        rw [← hmx, ← hmy]
        simp only [he] at ex ey ⊢
        rw [ex, ey, hxy]
    exact_mod_cast this
  have hsplitT : (∑ n ∈ Sset η N j, if Good lam lam0 N B k V n then rSel flat N n else 0) =
      ∑ n ∈ T', rSel flat N n := by
    rw [hT', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h1 : Good lam lam0 N B k V n
    · by_cases h2 : rSel flat N n = 0
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  have hSN0 : ∀ n, 0 ≤ SNe N (e n) := fun n => SNe_nonneg N _
  rw [hsplitT]
  calc (∑ n ∈ T', rSel flat N n)
      ≤ ∑ n ∈ T', (SNe N (e n) + 2 * ((N:ℝ) ^ lam)⁻¹ * SNe N (e n)) := Finset.sum_le_sum hpt
    _ = (∑ n ∈ T', SNe N (e n)) + 2 * ((N:ℝ) ^ lam)⁻¹ * ∑ n ∈ T', SNe N (e n) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ Mfun flat lam η Bs N k j + 2 * ((N:ℝ) ^ lam)⁻¹ * ∑ n ∈ Sset η N j, SNe N (e n) := by
        apply add_le_add
        · calc (∑ n ∈ T', SNe N (e n))
              = ∑ d ∈ E, ∑ n ∈ T'.filter (fun n => e n = d), SNe N (e n) :=
                (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem e hn) _).symm
            _ = ∑ d ∈ E, ((T'.filter (fun n => e n = d)).card : ℝ) * SNe N d := by
                apply Finset.sum_congr rfl
                intro d _
                rw [Finset.sum_congr rfl (fun n hn => by rw [(Finset.mem_filter.1 hn).2]),
                  Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ d ∈ E, SNe N d * (piLam lam η N d : ℝ) := by
                apply Finset.sum_le_sum
                intro d hd
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left (hfib d hd) (SNe_nonneg N d)
            _ ≤ Mfun flat lam η Bs N k j := hML
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun n _ _ => hSN0 n)

/-! ## The conditions of `Σ1` and `Σ2` -/

lemma e_facts (η : ℝ) (N j n : ℕ) (hj : 2 ≤ j) (hn : n ∈ Sset η N j) :
    1 ≤ n / Pplus n ∧ n ≤ N ∧ (2:ℝ) ≤ (N:ℝ) / ((n / Pplus n : ℕ) : ℝ) ∧
      ((n / Pplus n : ℕ) : ℝ) * (Pplus n : ℝ) = (n:ℝ) := by
  have h := Finset.mem_filter.1 hn
  have hnN : n ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 h.1)
  obtain ⟨hq, hmul, he1, -, -, -⟩ := decomp n j hj h.2.2.2
  have hmulR : ((n / Pplus n : ℕ) : ℝ) * (Pplus n : ℝ) = (n:ℝ) := by exact_mod_cast hmul
  have he1R : (1:ℝ) ≤ ((n / Pplus n : ℕ) : ℝ) := by exact_mod_cast he1
  have hq2 : (2:ℝ) ≤ (Pplus n : ℝ) := by exact_mod_cast hq.two_le
  have hnNR : (n:ℝ) ≤ N := by exact_mod_cast hnN
  refine ⟨he1, hnN, ?_, hmulR⟩
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma vfun_ge_one (η : ℝ) (N j n : ℕ) (hj : 2 ≤ j) (hn : n ∈ Sset η N j) :
    1 ≤ vfun N (n / Pplus n) := by
  obtain ⟨he1, hnN, h2, -⟩ := e_facts η N j n hj hn
  have he1R : (1:ℝ) ≤ ((n / Pplus n : ℕ) : ℝ) := by exact_mod_cast he1
  have hpos : 0 < Real.log ((N:ℝ) / ((n / Pplus n : ℕ) : ℝ)) := Real.log_pos (by linarith)
  unfold vfun
  rw [le_div_iff₀ hpos, one_mul]
  apply Real.log_le_log (by linarith)
  have hN : (0:ℝ) < N := by
    have := div_pos_iff.1 (by linarith : (0:ℝ) < (N:ℝ) / ((n / Pplus n : ℕ) : ℝ))
    rcases this with h | h
    · exact h.1
    · linarith [h.2]
  exact div_le_self hN.le he1R

lemma vfun_ge_small (lam η : ℝ) (hlam : 0 < lam) (hη : 0 < η) (N j n : ℕ) (hj : 2 ≤ j)
    (hn : n ∈ Sset η N j) (hL : Real.log (1 / η) ≤ 2 * lam * Real.log (N:ℝ))
    (hq : ¬ ((N:ℝ) ^ lam < (Pplus n : ℝ))) : 1 / (3 * lam) ≤ vfun N (n / Pplus n) := by
  obtain ⟨he1, hnN, h2, hmulR⟩ := e_facts η N j n hj hn
  have hS := (Finset.mem_filter.1 hn).2
  set e : ℝ := ((n / Pplus n : ℕ) : ℝ)
  have he1R : (1:ℝ) ≤ e := Nat.one_le_cast.mpr he1
  have hN0 : (0:ℝ) < N := by
    have : e * 2 ≤ (N:ℝ) := by rw [← le_div_iff₀' (by linarith)]; linarith
    linarith
  have hnpos : (0:ℝ) < (n:ℝ) := by
    have : (0:ℝ) < η * (N:ℝ) := by positivity
    linarith [hS.1]
  have hqle : (Pplus n : ℝ) ≤ (N:ℝ) ^ lam := not_lt.1 hq
  have hpos : 0 < Real.log ((N:ℝ) / e) := Real.log_pos (by linarith)
  -- `N / e = N q / n ≤ N^λ / η`
  have hNe : (N:ℝ) / e ≤ (N:ℝ) ^ lam / η := by
    have he0 : (0:ℝ) < e := by linarith
    rw [div_le_div_iff₀ he0 hη]
    have : (N:ℝ) * η ≤ (n:ℝ) := by linarith [hS.1]
    calc (N:ℝ) * η ≤ (n:ℝ) := this
      _ = e * (Pplus n : ℝ) := hmulR.symm
      _ ≤ e * (N:ℝ) ^ lam := by apply mul_le_mul_of_nonneg_left hqle (by linarith)
      _ = (N:ℝ) ^ lam * e := by ring
  have hlog : Real.log ((N:ℝ) / e) ≤ 3 * lam * Real.log (N:ℝ) := by
    have h1 : Real.log ((N:ℝ) / e) ≤ Real.log ((N:ℝ) ^ lam / η) :=
      Real.log_le_log (by linarith) hNe
    rw [Real.log_div (by positivity) hη.ne', Real.log_rpow hN0] at h1
    have h3 : - Real.log η = Real.log (1 / η) := by rw [one_div, Real.log_inv]
    linarith
  unfold vfun
  rw [div_le_div_iff₀ (by positivity) hpos]
  nlinarith

lemma sum_SNe_le (η : ℝ) (N j : ℕ) (hj : 2 ≤ j)
    (hrho : ∀ e : ℕ, 1 ≤ e → e ≤ N → rhoFn e ≤ Real.log (N:ℝ)) :
    (∑ n ∈ Sset η N j, SNe N (n / Pplus n)) ≤ ((N:ℝ) + 1) * (Sstar N * Real.log (N:ℝ)) := by
  have hS1 := KOP.Sstar_ge_one N
  have hpt : ∀ n ∈ Sset η N j, SNe N (n / Pplus n) ≤ Sstar N * Real.log (N:ℝ) := by
    intro n hn
    obtain ⟨he1, hnN, -, -⟩ := e_facts η N j n hj hn
    have heN : n / Pplus n ≤ N := (Nat.div_le_self _ _).trans hnN
    unfold SNe
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hrho _ he1 heN) (by linarith)
    · have := hrho _ he1 heN
      have := rhoFn_nonneg (n / Pplus n)
      nlinarith
  calc (∑ n ∈ Sset η N j, SNe N (n / Pplus n))
      ≤ ∑ n ∈ Sset η N j, Sstar N * Real.log (N:ℝ) := Finset.sum_le_sum hpt
    _ = ((Sset η N j).card : ℝ) * (Sstar N * Real.log (N:ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N:ℝ) + 1) * (Sstar N * Real.log (N:ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by
          have : 0 ≤ Real.log (N:ℝ) := Real.log_natCast_nonneg N
          positivity)
        have : (Sset η N j).card ≤ N + 1 :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast this

end KOB2L

end

end KcSatheTarget
