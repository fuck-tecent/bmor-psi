import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Forms

open Filter Finset
open scoped Topology

namespace BilateralAnchor
noncomputable section

/-- Allowed residues of the first coordinate for a given nonzero step. -/
def allowed {p : ℕ} [NeZero p] (a v : ZMod p) : Finset (ZMod p) :=
  ({0, a - 6 * v, a + 6 * v} : Finset (ZMod p))ᶜ

theorem mem_allowed {p : ℕ} [NeZero p] (a v u : ZMod p) :
    u ∈ allowed a v ↔ u ≠ 0 ∧ a - u - 6 * v ≠ 0 ∧ a - u + 6 * v ≠ 0 := by
  have hm : a - u - 6 * v ≠ 0 ↔ u ≠ a - 6 * v := by
    rw [show a - u - 6 * v = (a - 6 * v) - u by ring, sub_ne_zero, ne_comm]
  have hp : a - u + 6 * v ≠ 0 ↔ u ≠ a + 6 * v := by
    rw [show a - u + 6 * v = (a + 6 * v) - u by ring, sub_ne_zero, ne_comm]
  simp only [allowed, mem_compl, mem_insert, mem_singleton, not_or, hm, hp]

private noncomputable def lower (p : ℕ) : ℝ :=
  (p : ℝ) ^ 2 * ((p : ℝ) - 3) / ((p : ℝ) - 1) ^ 3

private theorem lower_range (p : ℕ) (hp : 5 ≤ p) : 0 ≤ lower p ∧ lower p ≤ 1 := by
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  have h3 : 0 < (p : ℝ) - 3 := by linarith
  unfold lower
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  ring_nf
  linarith

private theorem prod_lower (M : ℕ) (hM : 4 ≤ M) :
    (∏ p ∈ Icc 5 M, lower p) =
      3 * (M : ℝ) ^ 2 / (8 * ((M : ℝ) - 1) * ((M : ℝ) - 2)) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num [Icc_eq_empty_of_lt]
  | succ m hm ih =>
    rw [prod_Icc_succ_top (by omega), ih, lower]
    have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have h0 : 0 < (m : ℝ) := by linarith
    have h1 : 0 < (m : ℝ) - 1 := by linarith
    have h2 : 0 < (m : ℝ) - 2 := by linarith
    push_cast
    rw [show (m : ℝ) + 1 - 3 = (m : ℝ) - 2 by ring, add_sub_cancel_right,
      show (m : ℝ) + 1 - 2 = (m : ℝ) - 1 by ring]
    field_simp

def primesTo (M : ℕ) := (Icc 2 M).filter Nat.Prime

noncomputable def scaleM (M : ℕ) : ℝ :=
  ∏ p ∈ primesTo M, ((p : ℝ) / (p - 1 : ℝ))

theorem scaleM_bound (M : ℕ) (hM : 3 ≤ M) : 1 ≤ scaleM M ∧ scaleM M ≤ M := by
  have hsub : primesTo M ⊆ Icc 2 M := filter_subset _ _
  have hfac (p : ℕ) (hp : p ∈ Icc 2 M) : 1 ≤ (p : ℝ) / (p - 1 : ℝ) := by
    have h : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    exact (one_le_div (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)
  have htel (n : ℕ) (hn : 1 ≤ n) : (∏ p ∈ Icc 2 n, (p : ℝ) / (p - 1)) = n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [prod_Icc_succ_top (f := fun p => (p : ℝ) / (p - 1)) (by omega : 2 ≤ n+1), ih]
      push_cast
      rw [add_sub_cancel_right]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp
  unfold scaleM
  refine ⟨one_le_prod₀ (fun p hp => hfac p (hsub hp)), ?_⟩
  rw [← htel M (by omega)]
  exact prod_le_prod_of_subset_of_one_le₀ hsub
    (fun p hp => zero_le_one.trans (hfac p (hsub hp))) (fun p hp _ => hfac p hp)

theorem tail_bound (M : ℕ) (hM : 3 ≤ M) (r : ℕ → ℝ)
    (hr : ∀ p ∈ primesTo M, 0 ≤ r p ∧ r p ≤ 3 / p) :
    (∏ p ∈ primesTo M, (1 + 2 * r p)) ≤ (M : ℝ)^6 := by
  have hs := scaleM_bound M hM
  refine le_trans ?_ (pow_le_pow_left₀ (zero_le_one.trans hs.1) hs.2 6)
  unfold scaleM
  rw [← prod_pow]
  refine prod_le_prod₀ (fun p hp => by have h := (hr p hp).1; positivity) ?_
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have h0 : (0 : ℝ) < p := by linarith
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  calc
    1 + 2 * r p ≤ 1 + 2 * (3 / (p : ℝ)) := by gcongr; exact (hr p hp).2
    _ = 1 + ((6 : ℕ) : ℝ) * (1 / (p : ℝ)) := by push_cast; ring
    _ ≤ (1 + 1 / (p : ℝ))^6 := one_add_mul_le_pow (by linarith [one_div_pos.mpr h0]) 6
    _ ≤ ((p : ℝ) / (p - 1))^6 := by
      apply pow_le_pow_left₀ (by positivity)
      field_simp
      nlinarith

theorem subset_bound (M k : ℕ) (hM : 3 ≤ M) :
    ((primesTo M).powerset.filter (fun T => T.card ≤ k)).card ≤ M^k := by
  let S := (primesTo M).powerset.filter (fun T => T.card ≤ k)
  let F : Finset ℕ → ℕ := fun T => ∏ p ∈ T, p
  have hT (T : Finset ℕ) (ht : T ∈ S) : T ⊆ primesTo M :=
    mem_powerset.mp (mem_filter.mp ht).1
  have hF (T : Finset ℕ) (ht : T ∈ S) : (F T).primeFactors = T :=
    Nat.primeFactors_prod fun p hp => (mem_filter.mp (hT T ht hp)).2
  have hle : S.card ≤ (Icc 1 (M^k)).card := by
    apply card_le_card_of_injOn F
    · intro T ht
      apply mem_Icc.mpr
      refine ⟨?_, ?_⟩
      · change 0 < ∏ p ∈ T, p
        exact prod_pos fun p hp => (mem_filter.mp (hT T ht hp)).2.pos
      calc
        F T ≤ ∏ _p ∈ T, M := by
          refine prod_le_prod₀ (fun p _ => Nat.zero_le _) ?_
          exact fun p hp => (mem_Icc.mp (mem_filter.mp (hT T ht hp)).1).2
        _ = M^T.card := prod_const _
        _ ≤ M^k := Nat.pow_le_pow_right (by omega : 0 < M) (mem_filter.mp ht).2
    · intro T ht U hu he
      rw [← hF T ht, ← hF U hu, he]
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hle

def bans (N v p : ℕ) : Finset (ZMod p) :=
  {0, (N : ZMod p) - 6 * v, (N : ZMod p) + 6 * v}

def badRate (N v p : ℕ) : ℝ := ((bans N v p).card : ℝ) / p

theorem bans_crt (N v : ℕ) (T : Finset ℕ) (ht : ∀ p ∈ T, Nat.Prime p)
    (m : ℕ) [NeZero m] (hm : m = ∏ p ∈ T, p) :
    ∃ R : Finset (ZMod m), R.card = ∏ p ∈ T, (bans N v p).card ∧
      ∀ x : ℕ, (x : ZMod m) ∈ R ↔ ∀ p ∈ T, (x : ZMod p) ∈ bans N v p := by
  induction T using Finset.induction_on generalizing m with
  | empty =>
    rw [prod_empty] at hm
    subst m
    exact ⟨univ, by simp, by simp only [mem_univ, notMem_empty, false_implies, implies_true]⟩
  | @insert p T hn ih =>
    have hp := ht p (mem_insert_self _ _)
    have ht' (q : ℕ) (hq : q ∈ T) := ht q (mem_insert_of_mem hq)
    let d := ∏ q ∈ T, q
    have hc : Nat.Coprime p d := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hp (ht' q hq)).mpr (fun he => hn (he.symm ▸ hq))
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : NeZero d := ⟨(prod_pos fun q hq => (ht' q hq).pos).ne'⟩
    rw [prod_insert hn] at hm
    subst m
    obtain ⟨R,hr,hr'⟩ := ih ht' d rfl
    let e := ZMod.chineseRemainder hc
    refine ⟨univ.filter (fun x => e x ∈ bans N v p ×ˢ R), ?_, ?_⟩
    · rw [prod_insert hn, ← hr, ← card_product]
      apply card_equiv e.toEquiv
      intro z
      simp only [mem_filter, mem_univ, true_and, RingEquiv.toEquiv_eq_coe]
      rfl
    · intro x
      simp only [mem_filter, mem_univ, true_and, map_natCast, mem_product,
        Prod.fst_natCast, Prod.snd_natCast, hr', forall_mem_insert]

private lemma periodic_sum (m : ℕ) [NeZero m] (R : Finset (ZMod m)) (x : ℕ) :
    (∑ t ∈ range m, if ((x+t : ℕ) : ZMod m) ∈ R then (1 : ℝ) else 0) = R.card := by
  have heq : (∑ z : ZMod m, if z ∈ R then (1 : ℝ) else 0) = R.card := by simp
  rw [← heq, ← Equiv.sum_comp (Equiv.addLeft (x : ZMod m))]
  symm
  refine sum_nbij' ZMod.val (fun t => (t : ZMod m)) ?_ ?_ ?_ ?_ ?_
  · exact fun i _ => mem_range.mpr (ZMod.val_lt i)
  · exact fun _ _ => mem_univ _
  · exact fun i _ => ZMod.natCast_zmod_val i
  · exact fun i hi => ZMod.val_natCast_of_lt (mem_range.mp hi)
  · intro i _
    simp only [Nat.cast_add, ZMod.natCast_zmod_val, Equiv.coe_addLeft]
    rfl

private lemma shift_range (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (a n t : ℕ) :
    |(∑ i ∈ range n, f (a+i)) - ∑ i ∈ range n, f (a+i+t)| ≤ t := by
  let g := fun i => f (a+i)
  have h : (∑ i ∈ range n, g i) + ∑ i ∈ range t, g (n+i) =
      (∑ i ∈ range t, g i) + ∑ i ∈ range n, g (t+i) := by
    rw [← sum_range_add, ← sum_range_add, add_comm n t]
  have hh (b : ℕ) : 0 ≤ ∑ i ∈ range t, g (b+i) ∧ ∑ i ∈ range t, g (b+i) ≤ t :=
    ⟨sum_nonneg fun _ _ => (hf _).1, (sum_le_sum (s := range t) (fun i _ =>
      show g (b+i) ≤ 1 from (hf _).2)).trans_eq (by simp)⟩
  have h₁ := hh 0
  simp only [zero_add] at h₁
  have h₂ := hh n
  simp_rw [show ∀ i, f (a+i+t) = g (t+i) from fun i => by
    dsimp only [g]; rw [add_assoc, add_comm i t]]
  change |(∑ i ∈ range n, g i) - ∑ i ∈ range n, g (t+i)| ≤ t
  rw [abs_le]
  constructor <;> linarith

theorem rows_mod (N m : ℕ) [NeZero m] (R : Finset (ZMod m)) :
    |(((rows N).filter fun u : ℕ => (u : ZMod m) ∈ R).card : ℝ) -
      (rows N).card * ((R.card : ℝ) / m)| ≤ m := by
  let f := fun u : ℕ => if (u : ZMod m) ∈ R then (1 : ℝ) else 0
  have hf (i : ℕ) : 0 ≤ f i ∧ f i ≤ 1 := by unfold f; split <;> simp
  have h (t : ℕ) (ht : t ∈ range m) :
      |(∑ u ∈ rows N, f u) - ∑ u ∈ rows N, f (u+t)| ≤ m := by
    have he : rows N = Ico (N/3) (2*N/3+1) := by
      ext u
      simp only [rows, mem_Icc, mem_Ico]
      omega
    rw [he, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
    exact (shift_range f hf _ _ t).trans (by exact_mod_cast (mem_range.mp ht).le)
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hb := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
  rw [sum_sub_distrib, sum_comm (s := range m) (t := rows N) (f := fun t u => f (u+t))] at hb
  have hper (u : ℕ) : ∑ t ∈ range m, f (u+t) = R.card := periodic_sum m R u
  simp_rw [hper] at hb
  rw [sum_const, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at hb
  have hcard : ∑ u ∈ rows N, f u = (((rows N).filter fun u : ℕ => (u : ZMod m) ∈ R).card : ℝ) :=
    sum_boole _ _
  apply le_of_mul_le_mul_left _ hm
  rw [← hcard, ← show ∀ x : ℝ, |(m : ℝ) * x| = (m : ℝ) * |x| from fun x => by rw [abs_mul, abs_of_pos hm], mul_sub,
    show (m : ℝ) * ((rows N).card * ((R.card : ℝ) / m)) = (rows N).card * (R.card : ℝ)
      by field_simp]
  exact hb

theorem bans_error (N v : ℕ) (T : Finset ℕ) (ht : ∀ p ∈ T, Nat.Prime p) :
    |(((rows N).filter fun u : ℕ => ∀ p ∈ T, (u : ZMod p) ∈ bans N v p).card : ℝ) -
      (rows N).card * ∏ p ∈ T, badRate N v p| ≤ ((∏ p ∈ T, p : ℕ) : ℝ) := by
  let m := ∏ p ∈ T, p
  let _ : NeZero m := ⟨(prod_pos fun q hq => (ht q hq).pos).ne'⟩
  obtain ⟨R,hr,hr'⟩ := bans_crt N v T ht m rfl
  have h := rows_mod N m R
  simp_rw [hr', hr, Nat.cast_prod] at h
  simpa only [badRate, prod_div_distrib, m, Nat.cast_prod] using h

private theorem sieve_trunc_indicator {ι : Type*} [DecidableEq ι]
    (P : Finset ι) (b : ι → Prop) [DecidablePred b] (k : ℕ) (ho : Odd k) :
    (∑ T ∈ P.powerset.filter (fun T => T.card ≤ k),
      (-1 : ℝ) ^ T.card * (if ∀ i ∈ T, b i then 1 else 0)) ≤
      if ∀ i ∈ P, ¬ b i then 1 else 0 := by
  by_cases h : ∀ i ∈ P, ¬ b i
  · rw [ite_eq_left h, sum_eq_single_of_mem ∅ (by simp)]
    · simp
    · intro T hT hne
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne
      have hn : ¬ ∀ j ∈ T, b j := fun ht =>
        h i (mem_powerset.mp (mem_filter.mp hT).1 hi) (ht i hi)
      simp [hn]
  rw [ite_eq_right h, sum_filter]
  push Not at h
  obtain ⟨i, hi, hb⟩ := h
  have hp := sum_powerset_insert (notMem_erase i P) (fun T =>
    if T.card ≤ k then (-1 : ℝ) ^ T.card * (if ∀ j ∈ T, b j then 1 else 0) else 0)
  rw [insert_erase hi] at hp
  rw [hp, ← sum_add_distrib]
  apply sum_nonpos
  intro T hT
  have hne : i ∉ T := fun ht => notMem_erase i P (mem_powerset.mp hT ht)
  simp only [card_insert_of_notMem hne, forall_mem_insert, hb, true_and]
  rcases lt_trichotomy T.card k with hlt | heq | hgt
  · rw [ite_eq_left hlt.le, ite_eq_left (Nat.succ_le_of_lt hlt), pow_succ]
    ring_nf
    exact le_rfl
  · simp only [heq, ho.neg_one_pow, le_refl, ↓reduceIte, Nat.not_succ_le_self]
    split_ifs <;> norm_num
  · rw [ite_eq_right (by omega : ¬ T.card ≤ k), ite_eq_right (by omega : ¬ T.card + 1 ≤ k)]
    simp

private theorem sieve_trunc_product {ι : Type*} [DecidableEq ι]
    (P : Finset ι) (r : ι → ℝ) (k : ℕ) (hr : ∀ i ∈ P, 0 ≤ r i) :
    (∏ i ∈ P, (1 - r i)) - (∏ i ∈ P, (1 + 2 * r i)) / 2 ^ k ≤
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ k),
        (-1 : ℝ) ^ T.card * ∏ i ∈ T, r i := by
  simp only [sub_eq_add_neg (1 : ℝ), prod_one_add]
  rw [sum_div, ← sum_sub_distrib, sum_filter]
  refine sum_le_sum fun T hT => ?_
  rw [prod_neg, prod_mul_distrib, prod_const]
  have hprod : 0 ≤ ∏ i ∈ T, r i :=
    prod_nonneg fun i hi => hr i (mem_powerset.mp hT hi)
  by_cases h : T.card ≤ k
  · rw [ite_eq_left h]
    exact sub_le_self _ (by positivity)
  rw [ite_eq_right h, sub_nonpos, le_div_iff₀ (by positivity)]
  have hsign : (-1 : ℝ) ^ T.card ≤ 1 := by
    simpa using le_abs_self ((-1 : ℝ) ^ T.card)
  calc
    _ ≤ (1 * ∏ i ∈ T, r i) * 2 ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsign hprod) (by positivity)
    _ = 2 ^ k * ∏ i ∈ T, r i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_of_not_ge h)) hprod

/-- Odd truncation of inclusion-exclusion with a geometric bound on the model tail. -/
theorem sieve_trunc {ι α : Type*} [DecidableEq ι] (P : Finset ι) (S : Finset α)
    (bad : ι → α → Prop) [∀ i x, Decidable (bad i x)] (r : ι → ℝ)
    (k : ℕ) (ho : Odd k) (hr : ∀ i ∈ P, 0 ≤ r i) (E : ℝ) (he : 0 ≤ E)
    (h : ∀ T ∈ P.powerset, T.card ≤ k →
      |((S.filter (fun x => ∀ i ∈ T, bad i x)).card : ℝ) - S.card * ∏ i ∈ T, r i| ≤ E) :
    (S.card : ℝ) * ((∏ i ∈ P, (1 - r i)) - (∏ i ∈ P, (1 + 2 * r i)) / 2 ^ k) -
      (P.powerset.filter (fun T => T.card ≤ k)).card * E ≤
        (S.filter (fun x => ∀ i ∈ P, ¬ bad i x)).card := by
  let F := P.powerset.filter (fun T => T.card ≤ k)
  calc
    _ ≤ (S.card : ℝ) * (∑ T ∈ F, (-1 : ℝ) ^ T.card * ∏ i ∈ T, r i) - F.card * E :=
      sub_le_sub (mul_le_mul_of_nonneg_left
        (sieve_trunc_product P r k hr) (Nat.cast_nonneg _)) le_rfl
    _ = ∑ T ∈ F, ((-1 : ℝ) ^ T.card * (S.card * ∏ i ∈ T, r i) - E) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ T ∈ F, (-1 : ℝ) ^ T.card *
        (S.filter (fun x => ∀ i ∈ T, bad i x)).card := by
      refine sum_le_sum fun T hT => ?_
      have ht := h T (mem_filter.mp hT).1 (mem_filter.mp hT).2
      have hs : |(-1 : ℝ) ^ T.card * (((S.filter (fun x => ∀ i ∈ T, bad i x)).card : ℝ) -
          S.card * ∏ i ∈ T, r i)| ≤ E := by
        rw [abs_mul]
        calc
          _ ≤ |(-1 : ℝ) ^ T.card| * E := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
          _ ≤ 1 * E := mul_le_mul_of_nonneg_right (by simp) he
          _ = E := one_mul E
      rw [mul_sub] at hs
      linarith [(abs_le.mp hs).1]
    _ = ∑ x ∈ S, ∑ T ∈ F,
        (-1 : ℝ) ^ T.card * (if ∀ i ∈ T, bad i x then 1 else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      rw [← mul_sum, sum_boole]
    _ ≤ ∑ x ∈ S, (if ∀ i ∈ P, ¬ bad i x then (1 : ℝ) else 0) :=
      sum_le_sum fun x _ => sieve_trunc_indicator P (fun i => bad i x) k ho
    _ = _ := by rw [sum_boole]

private def stepFactor (N v p : ℕ) : ℝ :=
  ((p : ℝ) / (p - 1 : ℝ)) ^ 3 * (1 - badRate N v p)

private theorem stepFactor_two (N v : ℕ) (he : Even N) : 4 ≤ stepFactor N v 2 := by
  have ha : (N : ZMod 2) = 0 := by
    obtain ⟨m, hm⟩ := he
    rw [hm, Nat.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hc : (bans N v 2).card = 1 := by
    simp [bans, ha, show (6 : ZMod 2) = 0 by decide]
  norm_num [stepFactor, badRate, hc]

private theorem stepFactor_three (N v : ℕ) : 9 / 8 ≤ stepFactor N v 3 := by
  have hc : (bans N v 3).card ≤ 2 := by
    rw [bans, show (6 : ZMod 3) = 0 by decide, zero_mul, sub_zero, add_zero,
      insert_eq_of_mem (mem_singleton_self _)]
    exact (card_insert_le _ _).trans (by simp)
  have hr : ((bans N v 3).card : ℝ) ≤ 2 := by exact_mod_cast hc
  norm_num [stepFactor, badRate]
  linarith

private theorem lower_le_stepFactor (N v p : ℕ) (hp : 5 ≤ p) : lower p ≤ stepFactor N v p := by
  have hc : (bans N v p).card ≤ 3 := by
    unfold bans
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact (card_insert_le _ _).trans (by simp)
  have hr : ((bans N v p).card : ℝ) ≤ 3 := by exact_mod_cast hc
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : 0 < (p : ℝ) := by linarith
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  calc
    lower p = ((p : ℝ) / (p - 1 : ℝ)) ^ 3 * (1 - 3 / (p : ℝ)) := by
      unfold lower
      field_simp
    _ ≤ stepFactor N v p := mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl (div_le_div_of_nonneg_right hr h0.le)) (by positivity)

private theorem stepFactor_tail_lower (N v M : ℕ) :
    3 / 8 ≤ ∏ p ∈ (Icc 5 M).filter Nat.Prime, stepFactor N v p := by
  let K := max 4 M
  have hK : 4 ≤ K := le_max_left _ _
  have hsub : (Icc 5 M).filter Nat.Prime ⊆ Icc 5 K := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨h1, h2.trans (le_max_right _ _)⟩
  have bounds (p : ℕ) (hp : p ∈ Icc 5 K) := lower_range p (mem_Icc.mp hp).1
  calc
    (3 : ℝ) / 8 ≤ ∏ p ∈ Icc 5 K, lower p := by
      rw [prod_lower K hK]
      have h : (4 : ℝ) ≤ K := by exact_mod_cast hK
      have h1 : 0 < (K : ℝ) - 1 := by linarith
      have h2 : 0 < (K : ℝ) - 2 := by linarith
      apply (le_div_iff₀ (by positivity)).mpr
      ring_nf
      linarith
    _ ≤ ∏ p ∈ (Icc 5 M).filter Nat.Prime, lower p :=
      prod_le_prod_of_subset_of_le_one₀ hsub (fun p hp => (bounds p hp).1)
        (fun p hp _ => (bounds p hp).2)
    _ ≤ _ := prod_le_prod₀ (fun p hp => (bounds p (hsub hp)).1)
      (fun p hp => lower_le_stepFactor N v p (mem_Icc.mp (hsub hp)).1)

theorem fixed_step_factor (N v M : ℕ) (he : Even N) (hM : 3 ≤ M) :
    27 / 16 ≤ scaleM M ^ 3 * ∏ p ∈ primesTo M, (1 - badRate N v p) := by
  rw [scaleM, ← prod_pow, ← prod_mul_distrib]
  change 27 / 16 ≤ ∏ p ∈ (Icc 2 M).filter Nat.Prime, stepFactor N v p
  have hset : (Icc 2 M).filter Nat.Prime =
      insert 2 (insert 3 ((Icc 5 M).filter Nat.Prime)) := by
    ext p
    simp only [mem_filter, mem_Icc, mem_insert]
    by_cases h : p < 5
    · interval_cases p <;> norm_num <;> omega
    · simp [show 2 ≤ p by omega, show 5 ≤ p by omega,
        show p ≠ 2 by omega, show p ≠ 3 by omega]
  rw [hset, prod_insert (by simp), prod_insert (by simp)]
  calc
    (27 : ℝ) / 16 = 4 * (9 / 8 * (3 / 8)) := by norm_num
    _ ≤ _ := mul_le_mul (stepFactor_two N v he)
      (mul_le_mul (stepFactor_three N v) (stepFactor_tail_lower N v M) (by norm_num)
        ((by norm_num : (0 : ℝ) ≤ 9 / 8).trans (stepFactor_three N v)))
      (by norm_num) ((by norm_num : (0 : ℝ) ≤ 4).trans (stepFactor_two N v he))

def SieveSize (N M : ℕ) : Prop :=
  3 ≤ M ∧ ∃ k : ℕ, Odd k ∧ 4 * (M : ℝ)^9 ≤ (2 : ℝ)^k ∧ 16 * (M : ℝ)^(2*k+3) ≤ N

private theorem rate_bounds (N v M : ℕ) :
    ∀ p ∈ primesTo M, 0 ≤ badRate N v p ∧ badRate N v p ≤ 3 / p := by
  intro p _
  have hcard : (bans N v p).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
  unfold badRate
  exact ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)⟩

private theorem joint_error (N v M k : ℕ) (hM : 3 ≤ M) :
    ∀ T ∈ (primesTo M).powerset, T.card ≤ k →
    |(((rows N).filter fun u : ℕ => ∀ p ∈ T, (u : ZMod p) ∈ bans N v p).card : ℝ) -
      (rows N).card * ∏ p ∈ T, badRate N v p| ≤ (M : ℝ)^k := by
  intro T ht htk
  have hsub := mem_powerset.mp ht
  refine (bans_error N v T (fun p hp => (mem_filter.mp (hsub hp)).2)).trans ?_
  have hprod : (∏ p ∈ T, p) ≤ M ^ k := by
    calc
      _ ≤ ∏ _p ∈ T, M := prod_le_prod (fun p hp => (mem_Icc.mp (mem_filter.mp (hsub hp)).1).2)
      _ = M ^ T.card := by rw [prod_const]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) htk
  exact_mod_cast hprod

private lemma density_costs (N v M k : ℕ) (hM : 3 ≤ M)
    (h₁ : 4 * (M : ℝ)^9 ≤ (2 : ℝ)^k) (h₂ : 16 * (M : ℝ)^(2*k+3) ≤ N) :
    (scaleM M)^3 * ((∏ p ∈ primesTo M, (1 + 2 * badRate N v p)) / 2^k) ≤ 1/4 ∧
    (scaleM M)^3 * (((primesTo M).powerset.filter fun T => T.card ≤ k).card * (M : ℝ)^k) ≤
      (N : ℝ) / 16 := by
  obtain ⟨ha, hb⟩ := scaleM_bound M hM
  have ha' := le_trans (by norm_num : (0 : ℝ) ≤ 1) ha
  have hc := pow_le_pow_left₀ ha' hb 3
  have hd : ((((primesTo M).powerset.filter fun T => T.card ≤ k).card : ℕ) : ℝ) ≤
      (M : ℝ)^k := by exact_mod_cast subset_bound M k hM
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      _ ≤ (scaleM M)^3 * (M : ℝ)^6 := mul_le_mul_of_nonneg_left
        (tail_bound M hM _ (rate_bounds N v M)) (by positivity)
      _ ≤ (M : ℝ)^3 * (M : ℝ)^6 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (M : ℝ)^9 := by ring
      _ ≤ _ := by linarith
  · calc
      _ ≤ (M : ℝ)^3 * ((M : ℝ)^k * (M : ℝ)^k) := mul_le_mul hc
        (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity) (by positivity)
      _ = (M : ℝ)^(2*k+3) := by rw [two_mul, pow_add, pow_add, mul_comm]
      _ ≤ _ := by linarith

theorem rough_rows (N v M : ℕ) (hs : SieveSize N M)
    (hd : 27 / 16 ≤ scaleM M ^ 3 * ∏ p ∈ primesTo M, (1 - badRate N v p)) :
    (N : ℝ) / 4 ≤ scaleM M ^ 3 *
      (((rows N).filter fun u : ℕ => ∀ p ∈ primesTo M, (u : ZMod p) ∉ bans N v p).card : ℝ) := by
  obtain ⟨hM, k, ho, h₁, h₂⟩ := hs
  have ha : 0 ≤ scaleM M := le_trans (by norm_num : (0 : ℝ) ≤ 1) (scaleM_bound M hM).1
  have ht := sieve_trunc (primesTo M) (rows N) (fun p u => (u : ZMod p) ∈ bans N v p)
    (badRate N v) k ho (fun p hp => (rate_bounds N v M p hp).1)
    ((M : ℝ)^k) (by positivity) (joint_error N v M k hM)
  have hr : (N : ℝ) ≤ 3 * (rows N).card := by
    have h : N ≤ 3 * (rows N).card := by rw [rows, Nat.card_Icc]; omega
    exact_mod_cast h
  obtain ⟨hc,he⟩ := density_costs N v M k hM h₁ h₂
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (pow_nonneg ha 3))
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (rows N).card),
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (rows N).card), he, hr,
    Nat.cast_nonneg (α := ℝ) N]

def roughWeight (M n : ℕ) : ℝ :=
  if ∀ p ∈ primesTo M, (n : ZMod p) ≠ 0 then scaleM M else 0

theorem roughWeight_nonneg {M : ℕ} (hM : 3 ≤ M) (n : ℕ) : 0 ≤ roughWeight M n := by
  unfold roughWeight
  split
  next => exact zero_le_one.trans (scaleM_bound _ hM).1
  next => exact le_rfl

theorem roughWeight_le {M : ℕ} (hM : 3 ≤ M) (n : ℕ) : |roughWeight M n| ≤ (M : ℝ) := by
  rw [abs_of_nonneg (roughWeight_nonneg hM n)]
  unfold roughWeight
  split
  next => exact (scaleM_bound _ hM).2
  next => exact Nat.cast_nonneg _

theorem steps_lower : ∀ᶠ N : ℕ in atTop,
    (H N : ℝ) / 2 ≤ ∑ v ∈ Ioc (H N) (2 * H N), w v := by
  filter_upwards [bands_lower 1] with N hb
  have h := (hb 1 isUnit_one).2
  have he : ∀ v : ℕ, (v : ZMod 1) = 1 := fun _ => Subsingleton.elim _ _
  simpa only [Nat.totient_one, Nat.cast_one, mul_one, he, filter_true] using h

private lemma rough_entry (N M u v : ℕ) (h : 36 * H N + 6 ≤ N)
    (hu : u ∈ rows N) (hv : v ∈ Ioc (H N) (2 * H N))
    (hgood : ∀ p ∈ primesTo M, (u : ZMod p) ∉ bans N v p) :
    w v * roughWeight M u * roughWeight M (N - u - 6 * v) *
      roughWeight M (N - u + 6 * v) = w v * scaleM M ^ 3 := by
  have hu' := (mem_Icc.mp hu).2
  have hv' := (mem_Ioc.mp hv).2
  have h1 : u ≤ N := by omega
  have h2 : 6 * v ≤ N - u := by omega
  have hr (p : ℕ) (hp : p ∈ primesTo M) :
      (u : ZMod p) ≠ 0 ∧ ((N - u - 6 * v : ℕ) : ZMod p) ≠ 0 ∧
        ((N - u + 6 * v : ℕ) : ZMod p) ≠ 0 := by
    let _ : NeZero p := ⟨(mem_filter.mp hp).2.ne_zero⟩
    have hmem : (u : ZMod p) ∈ allowed (N : ZMod p) (v : ZMod p) :=
      mem_compl.mpr (hgood p hp)
    rw [Nat.cast_sub h2, Nat.cast_add, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat]
    exact (mem_allowed _ _ _).mp hmem
  unfold roughWeight
  rw [ite_eq_left (fun p hp => (hr p hp).1),
    ite_eq_left (fun p hp => (hr p hp).2.1),
    ite_eq_left (fun p hp => (hr p hp).2.2)]
  ring

/-- Count the rows surviving all three sieves for each prime step. -/
theorem rough_box (N M : ℕ) (h : 36 * H N + 6 ≤ N) (hM : 3 ≤ M)
    (hl : (H N : ℝ) / 2 ≤ ∑ v ∈ Ioc (H N) (2 * H N), w v)
    (hr : ∀ v : ℕ, (N : ℝ) / 4 ≤ scaleM M ^ 3 *
      (((rows N).filter fun u : ℕ => ∀ p ∈ primesTo M, (u : ZMod p) ∉ bans N v p).card : ℝ)) :
    (N : ℝ) * H N / 8 ≤ boxSum N w (roughWeight M) (roughWeight M) (roughWeight M) := by
  unfold boxSum
  rw [sum_comm]
  calc
    _ = ((H N : ℝ) / 2) * ((N : ℝ) / 4) := by ring
    _ ≤ (∑ v ∈ Ioc (H N) (2 * H N), w v) * ((N : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro v hv
      let U := (rows N).filter fun u : ℕ => ∀ p ∈ primesTo M, (u : ZMod p) ∉ bans N v p
      calc
        _ ≤ w v * (scaleM M ^ 3 * (U.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (hr v) (w_nonneg _)
        _ = ∑ _u ∈ U, w v * scaleM M ^ 3 := by rw [sum_const, nsmul_eq_mul]; ring
        _ = ∑ u ∈ U, w v * roughWeight M u * roughWeight M (N - u - 6 * v) *
            roughWeight M (N - u + 6 * v) := by
          refine sum_congr rfl fun u hu => ?_
          obtain ⟨hm, hg⟩ := mem_filter.mp hu
          exact (rough_entry N M u v h hm hv hg).symm
        _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
          intro u _ _
          exact mul_nonneg (mul_nonneg (mul_nonneg (w_nonneg _)
            (roughWeight_nonneg hM _)) (roughWeight_nonneg hM _)) (roughWeight_nonneg hM _)

def cap (N M : ℕ) : ℝ := max (Real.log N) (scaleM M)

end
end BilateralAnchor

open Finset

namespace BilateralAnchor

private theorem mertens_harmonic (n : ℕ) :
    (∑ i ∈ Icc 1 n, (i : ℝ)⁻¹) ≤ 1 + Real.log n := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    using harmonic_le_one_add_log n

/-- The first moment of the number of factors in a squarefree product. -/
private theorem mertens_moment (S : Finset ℕ) :
    (∑ T ∈ S.powerset, (T.card : ℝ) * ∏ p ∈ T, (p : ℝ)⁻¹) ≤
      (∑ p ∈ S, (p : ℝ)⁻¹) * ∏ p ∈ S, (1 + (p : ℝ)⁻¹) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [sum_powerset_insert hp, sum_insert hp, prod_insert hp]
    let u := (p : ℝ)⁻¹
    let P := ∏ q ∈ S, (1 + (q : ℝ)⁻¹)
    let W := ∑ T ∈ S.powerset, (T.card : ℝ) * ∏ q ∈ T, (q : ℝ)⁻¹
    have hu : 0 ≤ u := by unfold u; positivity
    have hP : 0 ≤ P := by unfold P; exact prod_nonneg fun _ _ => by positivity
    have hrec : (∑ T ∈ S.powerset, ((insert p T).card : ℝ) *
        ∏ q ∈ insert p T, (q : ℝ)⁻¹) = u * (W + P) := by
      unfold P W u
      rw [prod_one_add, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun T ht => ?_
      have hpt : p ∉ T := fun h => hp (mem_powerset.mp ht h)
      rw [prod_insert hpt, card_insert_of_notMem hpt, Nat.cast_add, Nat.cast_one]
      ring
    rw [hrec]
    calc
      W + u * (W + P) = (1 + u) * W + u * P := by ring
      _ ≤ (1 + u) * ((∑ q ∈ S, (q : ℝ)⁻¹) * P) + u * P :=
        by gcongr
      _ ≤ (u + ∑ q ∈ S, (q : ℝ)⁻¹) * ((1 + u) * P) := by
        linarith only [mul_nonneg (sq_nonneg u) hP]

private theorem mertens_trunc (M k : ℕ) (hM : 3 ≤ M) :
    (∑ T ∈ (primesTo M).powerset.filter (fun T => T.card ≤ k), ∏ p ∈ T, (p : ℝ)⁻¹) ≤
      1 + (k : ℝ) * Real.log M := by
  let S := (primesTo M).powerset.filter (fun T => T.card ≤ k)
  let F : Finset ℕ → ℕ := fun T => ∏ p ∈ T, p
  have hT (T : Finset ℕ) (ht : T ∈ S) : T ⊆ primesTo M :=
    mem_powerset.mp (mem_filter.mp ht).1
  have hF (T : Finset ℕ) (ht : T ∈ S) : (F T).primeFactors = T :=
    Nat.primeFactors_prod fun p hp => (mem_filter.mp (hT T ht hp)).2
  have hsub : S.image F ⊆ Icc 1 (M^k) := by
    intro d hd
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hd
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · change 0 < ∏ p ∈ T, p
      exact prod_pos fun p hp => (mem_filter.mp (hT T ht hp)).2.pos
    calc
      F T ≤ ∏ _p ∈ T, M := by
        refine prod_le_prod₀ (fun p _ => Nat.zero_le _) ?_
        exact fun p hp => (mem_Icc.mp (mem_filter.mp (hT T ht hp)).1).2
      _ = M^T.card := prod_const _
      _ ≤ M^k := Nat.pow_le_pow_right (by omega : 0 < M) (mem_filter.mp ht).2
  have hinj : Set.InjOn F S := by
    intro T ht U hu he
    rw [← hF T ht, ← hF U hu, he]
  calc
    _ = ∑ d ∈ S.image F, (d : ℝ)⁻¹ := by
      rw [sum_image hinj]
      simp only [F, Nat.cast_prod, prod_inv_distrib, S]
    _ ≤ ∑ d ∈ Icc 1 (M^k), (d : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 + Real.log (M^k : ℕ) := mertens_harmonic _
    _ = 1 + (k : ℝ) * Real.log M := by rw [Nat.cast_pow, Real.log_pow]

private theorem mertens_squarefree (M : ℕ) (hM : 3 ≤ M) :
    (∏ p ∈ primesTo M, (1 + (p : ℝ)⁻¹)) ≤ 8 * (1 + Real.log M)^2 := by
  let B := 1 + Real.log M
  let k := ⌊2 * B⌋₊
  let S := primesTo M
  let P := ∏ p ∈ S, (1 + (p : ℝ)⁻¹)
  let Q := ∑ T ∈ S.powerset.filter (fun T => T.card ≤ k), ∏ p ∈ T, (p : ℝ)⁻¹
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have hB : 0 < B := by unfold B; positivity
  have hP : 0 ≤ P := by unfold P; exact prod_nonneg fun _ _ => by positivity
  have hrec : (∑ p ∈ S, (p : ℝ)⁻¹) ≤ B := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (mertens_harmonic M)
    intro p hp
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨by omega, h₂⟩
  have htail : 2 * B * (P - Q) ≤ B * P := by
    refine le_trans ?_ ((mertens_moment S).trans (mul_le_mul_of_nonneg_right hrec hP))
    unfold P Q
    rw [prod_one_add, sum_filter, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun T ht => ?_
    have ht0 : 0 ≤ ∏ p ∈ T, (p : ℝ)⁻¹ := prod_nonneg fun _ _ => by positivity
    split
    next => rw [sub_self, mul_zero]; positivity
    next h =>
      rw [sub_zero]
      apply mul_le_mul_of_nonneg_right _ ht0
      refine (Nat.lt_floor_add_one (2 * B)).le.trans ?_
      exact_mod_cast (show k + 1 ≤ T.card by omega)
  have hpq : P ≤ 2 * Q := by
    apply le_of_mul_le_mul_left _ hB
    linarith
  have hq : Q ≤ 1 + 2 * B * Real.log M :=
    (mertens_trunc M k hM).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hlog) _)
  refine hpq.trans ?_
  unfold B at hq
  nlinarith

private theorem mertens_ratio (M : ℕ) (hM : 3 ≤ M) :
    (∏ p ∈ primesTo M, (p : ℝ)^2 / ((p - 1 : ℝ) * (p + 1 : ℝ))) ≤ 2 := by
  let f := fun p : ℕ => (p : ℝ)^2 / ((p - 1 : ℝ) * (p + 1 : ℝ))
  have htel (n : ℕ) (hn : 1 ≤ n) : (∏ p ∈ Icc 2 n, f p) = 2 * n / ((n : ℝ) + 1) := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [prod_Icc_succ_top (f := f) (by omega : 2 ≤ n + 1), ih]
      unfold f
      push_cast
      rw [add_sub_cancel_right]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp
  have hsub : primesTo M ⊆ Icc 2 M := filter_subset _ _
  have hf (p : ℕ) (hp : p ∈ Icc 2 M) : 1 ≤ f p := by
    have h : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    have h' : 0 < (p : ℝ) - 1 := by linarith
    exact (one_le_div (mul_pos h' (by positivity : 0 < (p : ℝ) + 1))).mpr (by nlinarith)
  calc
    _ ≤ ∏ p ∈ Icc 2 M, f p :=
      prod_le_prod_of_subset_of_one_le₀ hsub
        (fun p hp => zero_le_one.trans (hf p (hsub hp))) (fun p hp _ => hf p hp)
    _ ≤ 2 := by rw [htel M (by omega), div_le_iff₀ (by positivity)]; linarith

theorem scaleM_log (M : ℕ) (hM : 3 ≤ M) : scaleM M ≤ 16 * (1 + Real.log M)^2 := by
  calc
    _ = (∏ p ∈ primesTo M, (1 + (p : ℝ)⁻¹)) *
        ∏ p ∈ primesTo M, (p : ℝ)^2 / ((p - 1 : ℝ) * (p + 1 : ℝ)) := by
      unfold scaleM
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      have h : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
      have h' : 0 < (p : ℝ) - 1 := by linarith
      have h'' : 0 < (p : ℝ) := by linarith
      field_simp
    _ ≤ 8 * (1 + Real.log M)^2 * 2 := by
      refine (mul_le_mul_of_nonneg_left (mertens_ratio M hM) ?_).trans ?_
      · exact prod_nonneg fun _ _ => by positivity
      · exact mul_le_mul_of_nonneg_right (mertens_squarefree M hM) (by norm_num)
    _ = _ := by ring

end BilateralAnchor

open Filter

namespace BilateralAnchor
noncomputable section

def longCut (N : ℕ) := ⌊Real.exp (Real.sqrt (Real.log N) / 40)⌋₊

private theorem longCut_bounds : ∀ᶠ N : ℕ in atTop,
    1 ≤ N ∧ 80 ≤ Real.sqrt (Real.log N) ∧ 3 ≤ longCut N ∧
      Real.log (longCut N) ≤ Real.sqrt (Real.log N) / 40 := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually_ge_atTop 6400] with N hn hnlog
  have hX : 80 ≤ Real.sqrt (Real.log N) := by
    apply (Real.le_sqrt (by norm_num) (by linarith)).mpr
    norm_num
    exact hnlog
  have hM : 3 ≤ longCut N := by
    apply Nat.le_floor
    push_cast
    exact le_trans (by linarith) (Real.add_one_le_exp (Real.sqrt (Real.log N) / 40))
  have hmpos : (0 : ℝ) < longCut N := by exact_mod_cast (show 0 < longCut N by omega)
  refine ⟨hn, hX, hM, ?_⟩
  exact (Real.log_le_log hmpos (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)

/-- The same odd inclusion-exclusion cutoff permits a sieve of size
`exp (sqrt (log N) / 40)`. -/
theorem longCut_size : ∀ᶠ N : ℕ in atTop, SieveSize N (longCut N) := by
  filter_upwards [longCut_bounds] with N hb
  let X := Real.sqrt (Real.log N)
  let k := 2 * ⌊X⌋₊ + 1
  obtain ⟨hn, hX, hM, hMlog⟩ := hb
  change 80 ≤ X at hX
  change Real.log (longCut N) ≤ X / 40 at hMlog
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hn)
  have hXsq : X^2 = Real.log N := Real.sq_sqrt hl
  have hMpos : (0 : ℝ) < longCut N := by exact_mod_cast (show 0 < longCut N by omega)
  have hklo : X ≤ (k : ℝ) := by
    unfold k
    push_cast
    linarith [Nat.lt_floor_add_one X]
  have hkhi : ((2*k+3 : ℕ) : ℝ) ≤ 5 * X := by
    unfold k
    push_cast
    linarith [Nat.floor_le (show 0 ≤ X by linarith)]
  refine ⟨hM, k, ⟨⌊X⌋₊, rfl⟩, ?_, ?_⟩
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    have h2' : (1 : ℝ) / 2 ≤ Real.log 2 := by norm_num at h2; linarith
    linarith [mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg (α := ℝ) k)]
  · apply (Real.log_le_log_iff (by positivity) hN).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h16 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
    calc
      _ ≤ Real.log 16 + (5 * X) * (X / 40) := by
        apply add_le_add_right
        exact mul_le_mul_of_nonneg_left hMlog (Nat.cast_nonneg _)
          |>.trans (mul_le_mul_of_nonneg_right hkhi (by positivity))
      _ ≤ Real.log N := by nlinarith

theorem cap_longCut (h : ∀ M : ℕ, 3 ≤ M → scaleM M ≤ 16 * (1 + Real.log M)^2) :
    ∀ᶠ N : ℕ in atTop, cap N (longCut N) = Real.log N := by
  filter_upwards [longCut_bounds] with N hb
  obtain ⟨hn, hX, hM, hMlog⟩ := hb
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hn)
  have hlM := Real.log_nonneg (show (1 : ℝ) ≤ longCut N by
    exact_mod_cast (show 1 ≤ longCut N by omega))
  apply max_eq_left
  calc
    scaleM (longCut N) ≤ 16 * (1 + Real.log (longCut N)) ^ 2 := h _ hM
    _ ≤ 16 * (Real.sqrt (Real.log N) / 4) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by norm_num)
    _ = (Real.sqrt (Real.log N)) ^ 2 := by ring
    _ = Real.log N := Real.sq_sqrt hl

end
end BilateralAnchor

open Filter

namespace BilateralAnchor

/-- A polynomial sieve level and a growing truncation order satisfy both loss bounds. -/
theorem cutoff_bounds :
    ∀ᶠ X : ℝ in atTop,
      let R := ⌊X ^ (100 : ℕ)⌋₊
      let k := ⌊X ^ (1 / 10 : ℝ)⌋₊
      3 ≤ R ∧ 128 * (R : ℝ) ^ 3 * X ^ 3 ≤ (2 : ℝ) ^ k ∧
        100000 * ((R : ℝ) ^ k * R) * X ^ 3 ≤ Real.exp (X ^ (1 / 4 : ℝ)) := by
  have ht := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).bound
    (show (0 : ℝ) < 1 / 2000 by norm_num)
  filter_upwards [eventually_ge_atTop 3, ht.eventually_ge_atTop 1000, hsmall]
    with X hX hY hsm
  let R := ⌊X ^ (100 : ℕ)⌋₊
  let Y := X ^ (1 / 10 : ℝ)
  let k := ⌊Y⌋₊
  change 1000 ≤ Y at hY
  have hx : 1 ≤ X := by linarith
  have hx' : 0 < X := by linarith
  have hy : 0 ≤ Y := by linarith
  have hlog : Real.log X ≤ 1 / 2000 * Y := by
    change ‖Real.log X‖ ≤ 1 / 2000 * ‖Y‖ at hsm
    simpa only [Real.norm_of_nonneg (Real.log_nonneg hx), Real.norm_of_nonneg hy] using hsm
  have hR : 3 ≤ R := by
    apply Nat.le_floor
    norm_num
    exact hX.trans (le_self_pow₀ hx (by norm_num : (100 : ℕ) ≠ 0))
  have hr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hrlog : Real.log R ≤ Y / 20 := by
    calc
      _ ≤ Real.log (X ^ (100 : ℕ)) :=
        Real.log_le_log hr (Nat.floor_le (by positivity))
      _ = (100 : ℕ) * Real.log X := Real.log_pow X 100
      _ ≤ _ := by push_cast; linarith
  have hkhi : (k : ℝ) ≤ Y := Nat.floor_le hy
  have hklo : Y < (k : ℝ) + 1 := Nat.lt_floor_add_one Y
  refine ⟨hR, ?_, ?_⟩
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      linarith
    have h128 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 128)
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k)]
  · apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
    push_cast
    have hsq : Y ^ 2 ≤ X ^ (1 / 4 : ℝ) := by
      unfold Y
      rw [sq, ← Real.rpow_add hx']
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    have hprod : (k : ℝ) * Real.log R ≤ Y * (Y / 20) :=
      (mul_le_mul_of_nonneg_left hrlog (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hkhi (by positivity))
    have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100000)
    nlinarith [mul_le_mul_of_nonneg_left hY hy]

end BilateralAnchor

open Finset
namespace BilateralAnchor
noncomputable section

def truncWeight (R k v : ℕ) : ℝ :=
  scaleM R * ∑ T ∈ (primesTo R).powerset.filter (fun T => T.card ≤ k),
    (-1 : ℝ)^T.card * (if (∏ p ∈ T, p) ∣ v then 1 else 0)

private theorem roughWeight_expand (R v : ℕ) :
    roughWeight R v = scaleM R * ∑ T ∈ (primesTo R).powerset,
      (-1 : ℝ)^T.card * (if (∏ p ∈ T, p) ∣ v then 1 else 0) := by
  let f := fun p : ℕ => if p ∣ v then (-1 : ℝ) else 0
  have he : roughWeight R v = scaleM R * ∏ p ∈ primesTo R, (1 + f p) := by
    unfold roughWeight
    split
    next hg =>
      have hp : ∏ p ∈ primesTo R, (1 + f p) = 1 := by
        refine prod_eq_one fun p hp => ?_
        have hn : ¬p ∣ v := fun hd => hg p hp ((ZMod.natCast_eq_zero_iff v p).mpr hd)
        simp [f, hn]
      rw [hp, mul_one]
    next hg =>
      push Not at hg
      obtain ⟨p, hp, h⟩ := hg
      rw [prod_eq_zero hp (by simp [f, (ZMod.natCast_eq_zero_iff v p).mp h]), mul_zero]
  rw [he, prod_one_add]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  by_cases hd : (∏ p ∈ T, p) ∣ v
  · rw [ite_eq_left hd, mul_one]
    have hf (p : ℕ) (hp : p ∈ T) : f p = -1 :=
      ite_eq_left (dvd_trans (dvd_prod_of_mem (fun p => p) hp) hd)
    rw [prod_congr rfl hf, prod_const]
  · have hb : ¬ ∀ p ∈ T, p ∣ v := fun hv => hd <|
      prod_primes_dvd v (fun p hp => (mem_filter.mp (mem_powerset.mp hT hp)).2.prime) hv
    push Not at hb
    obtain ⟨p, hp, hn⟩ := hb
    rw [ite_eq_right hd, mul_zero, prod_eq_zero hp (by simp [f, hn])]

private theorem trunc_pointwise (R k v : ℕ) (hR : 3 ≤ R) :
    |roughWeight R v - truncWeight R k v| ≤
      scaleM R * ∑ T ∈ (primesTo R).powerset.filter (fun T => ¬ T.card ≤ k),
        (if (∏ p ∈ T, p) ∣ v then (1 : ℝ) else 0) := by
  have hs := zero_le_one.trans (scaleM_bound R hR).1
  rw [roughWeight_expand, truncWeight, ← mul_sub, abs_mul, abs_of_nonneg hs]
  apply mul_le_mul_of_nonneg_left _ hs
  rw [← sum_filter_add_sum_filter_not (primesTo R).powerset (fun T => T.card ≤ k)
      (fun T => (-1 : ℝ)^T.card * (if (∏ p ∈ T, p) ∣ v then 1 else 0)), add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T _ => ?_)
  split_ifs <;> simp

private theorem trunc_multiples (h d : ℕ) (hd : 0 < d) :
    (∑ v ∈ Ioc 0 (2*h), if d ∣ v then (1 : ℝ) else 0) ≤ 2 * h / (d : ℝ) := by
  rw [sum_boole]
  have hc : ((Ioc 0 (2*h)).filter (fun v => d ∣ v)).card ≤ 2*h/d := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self _ _)

private theorem trunc_euler (R : ℕ) (hR : 3 ≤ R) :
    (∏ p ∈ primesTo R, (1 + 2 / (p : ℝ))) ≤ (R : ℝ)^2 := by
  have hs := scaleM_bound R hR
  refine le_trans ?_ (pow_le_pow_left₀ (zero_le_one.trans hs.1) hs.2 2)
  rw [scaleM, ← prod_pow]
  refine prod_le_prod₀ (fun p hp => by positivity) ?_
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have h0 : (0 : ℝ) < p := by linarith
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  field_simp
  ring_nf
  linarith

/-- Every positive multiple contributes at most once. -/
theorem trunc_initial (R k h : ℕ) (hR : 3 ≤ R) :
    (∑ v ∈ Ioc 0 (2*h), |roughWeight R v - truncWeight R k v|) ≤
      2 * (h : ℝ) * (R : ℝ)^3 / 2^k := by
  let U := (primesTo R).powerset.filter (fun T => ¬ T.card ≤ k)
  have hs := scaleM_bound R hR
  have hs' := zero_le_one.trans hs.1
  have ht (T : Finset ℕ) (hT : T ∈ U) :
      (∑ v ∈ Ioc 0 (2*h), if (∏ p ∈ T, p) ∣ v then (1 : ℝ) else 0) ≤
        2 * (h : ℝ) / 2^k * ∏ p ∈ T, (2 / (p : ℝ)) := by
    have hd : 0 < ∏ p ∈ T, p := prod_pos fun p hp =>
      (mem_filter.mp (mem_powerset.mp (mem_filter.mp hT).1 hp)).2.pos
    have hk : k ≤ T.card := (lt_of_not_ge (mem_filter.mp hT).2).le
    refine (trunc_multiples h _ hd).trans ?_
    rw [prod_div_distrib, prod_const, ← Nat.cast_prod]
    calc
      _ = 2 * (h : ℝ) / 2^k * (2^k / ((∏ p ∈ T, p : ℕ) : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity))
        (by positivity)
  calc
    _ ≤ ∑ v ∈ Ioc 0 (2*h), scaleM R * ∑ T ∈ U,
        (if (∏ p ∈ T, p) ∣ v then (1 : ℝ) else 0) :=
      sum_le_sum fun v _ => trunc_pointwise R k v hR
    _ ≤ scaleM R * (2 * (h : ℝ) / 2^k * ∏ p ∈ primesTo R, (1 + 2 / (p : ℝ))) := by
      rw [← mul_sum, sum_comm, prod_one_add]
      apply mul_le_mul_of_nonneg_left _ hs'
      rw [mul_sum]
      refine (sum_le_sum ht).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ (R : ℝ) * (2 * (h : ℝ) / 2^k * (R : ℝ)^2) :=
      mul_le_mul hs.2 (mul_le_mul_of_nonneg_left (trunc_euler R hR) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

theorem trunc_error (R k h : ℕ) (hR : 3 ≤ R) :
    (∑ v ∈ Ioc h (2*h), |roughWeight R v - truncWeight R k v|) ≤
      2 * (h : ℝ) * (R : ℝ)^3 / 2^k :=
  le_trans (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le _))
    fun _ _ _ => abs_nonneg _) (trunc_initial R k h hR)

theorem trunc_closed (R k N : ℕ) (hR : 3 ≤ R) :
    (∑ v ∈ Icc 0 N, |roughWeight R v - truncWeight R k v|) ≤
      (R : ℝ)^k * R + 2 * (N : ℝ) * (R : ℝ)^3 / 2^k := by
  have h2 : 2 ∈ primesTo R := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
  have h₀ : roughWeight R 0 = 0 :=
    ite_eq_right fun h => h 2 h2 (Nat.cast_zero)
  have he : Icc 0 N = insert 0 (Ioc 0 N) := by
    ext x
    simp only [mem_Icc, mem_insert, mem_Ioc]; omega
  rw [he, sum_insert (by simp), h₀, zero_sub, abs_neg]
  refine add_le_add ?_ (le_trans (sum_le_sum_of_subset_of_nonneg
    (Ioc_subset_Ioc_right (show N ≤ 2*N by omega)) fun _ _ _ => abs_nonneg _) (trunc_initial R k N hR))
  rw [truncWeight, abs_mul, abs_of_nonneg (zero_le_one.trans (scaleM_bound R hR).1), mul_comm]
  refine mul_le_mul ?_ (scaleM_bound R hR).2 (zero_le_one.trans (scaleM_bound R hR).1) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [dvd_zero, ↓reduceIte, mul_one, abs_pow, abs_neg, abs_one, one_pow,
    sum_const, nsmul_eq_mul]
  exact_mod_cast subset_bound R k hR

end
end BilateralAnchor
