import Conjectures.Oeis.A179967.Core
import Conjectures.Oeis.A179967.H0CertTrees

noncomputable section

namespace A179967H0Cert

open List



/-! ## Generic Soundness of the Reversal-Symmetric RO-BST Certificate -/

abbrev S3 := Multiset (Fin 3 × Fin 3)

noncomputable def stR (t w : Fin 3) (g : S3 → ℕ) (M : S3) : ℕ :=
  let E := M.erase
  (if (w, w) ∈ M then g (E (w, w)) else 0) +
  ∑ a : Fin 3,
    ((if (a, w) ∈ M then (M.count (a, t) + 1) * g (E (a, w) + {(a, t)}) else 0) +
     (if (w, a) ∈ M then (M.count (t, a) + 1) * g (E (w, a) + {(t, a)}) else 0) +
     ∑ d : Fin 3,
       if (a, d) ∈ M then
         let Q := E (a, d) + {(a, t)} + {(t, d)}
         Q.count (a, t) * (Q.count (t, d) - (if a = t ∧ d = t then 1 else 0)) * g Q
       else 0)

noncomputable def okR (f : ℕ → S3 → ℕ) : Prop :=
  (∀ M, f 0 M = if M = 0 then 1 else 0) ∧
  ∀ s < 21, ∀ M,
    f (s + 1) M =
      let l := 1 + (22 - s) / 3
      if M.countP (·.1 = 2) ≤ l ∧ M.countP (·.2 = 2) ≤ l ∧ (s = 20 → (2, 2) ∉ M) then
        if s % 3 = 0 then (if (0, 0) ∈ M then f s (M.erase (0, 0)) else 0)
        else if s % 3 = 1 then stR 0 2 (f s) M
        else stR 2 1 (f s) M
      else 0

noncomputable def KR (k : ℕ) : S3 :=
  ∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k / 8 ^ (3 * a.1 + b.1)) % 8) (a, b)

noncomputable def smallM (M : S3) : Prop := ∀ a b : Fin 3, M.count (a, b) < 8

instance (M : S3) : Decidable (smallM M) := by unfold smallM; infer_instance

noncomputable def toKey (M : S3) : ℕ :=
  ∑ a : Fin 3, ∑ b : Fin 3, M.count (a, b) * 8 ^ (3 * a.1 + b.1)

noncomputable def revM (M : S3) : S3 := M.map Prod.swap

noncomputable def evalT (t : BST) (M : S3) : ℕ :=
  if smallM M then t.get (toKey M) else 0

noncomputable def keepCond (isLast : Bool) (lim : ℕ) (M : S3) : Prop :=
  M.countP (·.1 = 2) ≤ lim ∧ M.countP (·.2 = 2) ≤ lim ∧ (isLast = true → (2, 2) ∉ M)

instance (isLast : Bool) (lim : ℕ) (M : S3) : Decidable (keepCond isLast lim M) := by
  unfold keepCond; infer_instance

noncomputable def gPlusU (prev : BST) (M : S3) : ℕ :=
  if (0, 0) ∈ M then evalT prev (M.erase (0, 0)) else 0

noncomputable def stepUC_fn (lim : ℕ) (prev : BST) (M : S3) : ℕ :=
  if keepCond false lim M then stR 0 2 (gPlusU prev) M else 0

noncomputable def stepV_fn (isLast : Bool) (lim : ℕ) (prev : BST) (M : S3) : ℕ :=
  if keepCond isLast lim M then stR 2 1 (evalT prev) M else 0

noncomputable def BST.toList : BST → List (ℕ × ℕ)
  | .empty => []
  | .leaf k w => [(k, w)]
  | .node k w l r => l.toList ++ [(k, w)] ++ r.toList

noncomputable def BST.keys (t : BST) : Finset ℕ := (t.toList.map Prod.fst).toFinset

noncomputable def BST.fullKeys (t : BST) : Finset ℕ := t.keys ∪ t.keys.image revKey

lemma blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  simp [Nat.blt_eq]

lemma ble_iff (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b := by
  simp [Nat.ble_eq]

lemma safeUC_lt {k : ℕ} (h : safeUC k = true) : k < 134217728 := by
  unfold safeUC at h
  simp only [Bool.and_eq_true, blt_iff] at h
  exact h.1.1.1.1.1.1.1.1.1

lemma safeV_lt {k : ℕ} (h : safeV k = true) : k < 134217728 := by
  unfold safeV at h
  simp only [Bool.and_eq_true, blt_iff] at h
  exact h.1.1.1.1.1.1.1.1.1

lemma safeFinal_lt {k : ℕ} (h : safeFinal k = true) : k < 134217728 := by
  unfold safeFinal at h
  simp only [Bool.and_eq_true, blt_iff] at h
  exact h.1.1.1.1.1

lemma safeUC_imp_safeFinal {k : ℕ} (h : safeUC k = true) : safeFinal k = true := by
  unfold safeUC at h
  unfold safeFinal
  simp only [Bool.and_eq_true, blt_iff] at h ⊢
  exact ⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

lemma div_mod_base8 (lo mid hi p : ℕ) (hp : 0 < p) (hlo : lo < p) (hmid : mid < 8) :
    ((lo + p * (mid + 8 * hi)) / p) % 8 = mid := by
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlo, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmid]

lemma div_top_base8 (lo hi p : ℕ) (hp : 0 < p) (hlo : lo < p) :
    (lo + p * hi) / p = hi := by
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlo, zero_add]

lemma base8_reconstruct (k : ℕ) (hk : k < 134217728) :
    k % 8 + 8 * ((k / 8) % 8 + 8 * ((k / 64) % 8 + 8 * ((k / 512) % 8 +
      8 * ((k / 4096) % 8 + 8 * ((k / 32768) % 8 + 8 * ((k / 262144) % 8 +
      8 * ((k / 2097152) % 8 + 8 * (k / 16777216)))))))) = k := by
  have hstep : ∀ n m : ℕ, (n / 8 ^ m) % 8 + 8 * (n / 8 ^ (m + 1)) = n / 8 ^ m := by
    intro n m
    have hdiv : n / 8 ^ (m + 1) = (n / 8 ^ m) / 8 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv, Nat.mod_add_div]
  have h7 := hstep k 7; have h6 := hstep k 6; have h5 := hstep k 5; have h4 := hstep k 4
  have h3 := hstep k 3; have h2 := hstep k 2; have h1 := hstep k 1; have h0 := hstep k 0
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  rw [h7, h6, h5, h4, h3, h2, h1, h0]

lemma pack9_digits (d0 d1 d2 d3 d4 d5 d6 d7 d8 : ℕ)
    (h0 : d0 < 8) (h1 : d1 < 8) (h2 : d2 < 8) (h3 : d3 < 8) (h4 : d4 < 8)
    (h5 : d5 < 8) (h6 : d6 < 8) (h7 : d7 < 8) (h8 : d8 < 8) :
    let K := d0 + 8 * d1 + 64 * d2 + 512 * d3 + 4096 * d4 + 32768 * d5 + 262144 * d6 + 2097152 * d7 + 16777216 * d8
    K < 134217728 ∧
    K % 8 = d0 ∧ (K / 8) % 8 = d1 ∧ (K / 64) % 8 = d2 ∧
    (K / 512) % 8 = d3 ∧ (K / 4096) % 8 = d4 ∧ (K / 32768) % 8 = d5 ∧
    (K / 262144) % 8 = d6 ∧ (K / 2097152) % 8 = d7 ∧ K / 16777216 = d8 := by
  intro K
  have hK_lt : K < 134217728 := by dsimp only [K]; omega
  have hd0 : K % 8 = d0 := by
    have heq : K = d0 + 8 * (d1 + 8 * d2 + 64 * d3 + 512 * d4 + 4096 * d5 + 32768 * d6 + 262144 * d7 + 2097152 * d8) := by dsimp only [K]; ring
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  have hd1 : (K / 8) % 8 = d1 := by
    have heq : K = d0 + 8 * (d1 + 8 * (d2 + 8 * d3 + 64 * d4 + 512 * d5 + 4096 * d6 + 32768 * d7 + 262144 * d8)) := by dsimp only [K]; ring
    rw [heq]; exact div_mod_base8 d0 d1 _ 8 (by decide) h0 h1
  have hd2 : (K / 64) % 8 = d2 := by
    have heq : K = (d0 + 8 * d1) + 64 * (d2 + 8 * (d3 + 8 * d4 + 64 * d5 + 512 * d6 + 4096 * d7 + 32768 * d8)) := by dsimp only [K]; ring
    rw [heq]; exact div_mod_base8 (d0 + 8 * d1) d2 _ 64 (by decide) (by omega) h2
  have hd3 : (K / 512) % 8 = d3 := by
    have heq : K = (d0 + 8 * d1 + 64 * d2) + 512 * (d3 + 8 * (d4 + 8 * d5 + 64 * d6 + 512 * d7 + 4096 * d8)) := by dsimp only [K]; ring
    rw [heq]; exact div_mod_base8 _ d3 _ 512 (by decide) (by omega) h3
  have hd4 : (K / 4096) % 8 = d4 := by
    have heq : K = (d0 + 8 * d1 + 64 * d2 + 512 * d3) + 4096 * (d4 + 8 * (d5 + 8 * d6 + 64 * d7 + 512 * d8)) := by dsimp only [K]; ring
    rw [heq]; exact div_mod_base8 _ d4 _ 4096 (by decide) (by omega) h4
  have hd5 : (K / 32768) % 8 = d5 := by
    have heq : K = (d0 + 8 * d1 + 64 * d2 + 512 * d3 + 4096 * d4) + 32768 * (d5 + 8 * (d6 + 8 * d7 + 64 * d8)) := by dsimp only [K]; ring
    rw [heq]; exact div_mod_base8 _ d5 _ 32768 (by decide) (by omega) h5
  have hd6 : (K / 262144) % 8 = d6 := by
    have heq : K = (d0 + 8 * d1 + 64 * d2 + 512 * d3 + 4096 * d4 + 32768 * d5) + 262144 * (d6 + 8 * (d7 + 8 * d8)) := by dsimp only [K]; ring
    rw [heq]; exact div_mod_base8 _ d6 _ 262144 (by decide) (by omega) h6
  have hd7 : (K / 2097152) % 8 = d7 := by
    have heq : K = (d0 + 8 * d1 + 64 * d2 + 512 * d3 + 4096 * d4 + 32768 * d5 + 262144 * d6) + 2097152 * (d7 + 8 * d8) := by dsimp only [K]; ring
    rw [heq]; exact div_mod_base8 _ d7 _ 2097152 (by decide) (by omega) h7
  have hd8 : K / 16777216 = d8 := by
    have heq : K = (d0 + 8 * d1 + 64 * d2 + 512 * d3 + 4096 * d4 + 32768 * d5 + 262144 * d6 + 2097152 * d7) + 16777216 * d8 := rfl
    rw [heq]; exact div_top_base8 _ d8 16777216 (by decide) (by omega)
  exact ⟨hK_lt, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8⟩

lemma revKey_lt {k : ℕ} (hk : k < 134217728) : revKey k < 134217728 := by
  have h8 : k / 16777216 < 8 := by rw [Nat.div_lt_iff_lt_mul (by decide)]; exact hk
  exact (pack9_digits (k % 8) ((k / 512) % 8) ((k / 262144) % 8) ((k / 8) % 8) ((k / 4096) % 8)
    ((k / 2097152) % 8) ((k / 64) % 8) ((k / 32768) % 8) (k / 16777216)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h8).1

lemma revKey_involutive {k : ℕ} (hk : k < 134217728) : revKey (revKey k) = k := by
  have h8 : k / 16777216 < 8 := by rw [Nat.div_lt_iff_lt_mul (by decide)]; exact hk
  have hp := pack9_digits (k % 8) ((k / 512) % 8) ((k / 262144) % 8) ((k / 8) % 8) ((k / 4096) % 8)
    ((k / 2097152) % 8) ((k / 64) % 8) ((k / 32768) % 8) (k / 16777216)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h8
  dsimp only at hp
  rcases hp with ⟨_, h0, h1, h2, h3, h4, h5, h6, h7, h8'⟩
  conv_lhs => rw [revKey_eq]; simp only [revKey_eq]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8']
  have hrec := base8_reconstruct k hk
  linarith

lemma BST.get_eq (t : BST) (q : ℕ) :
    t.get q = t.getAux (if q ≤ revKey q then q else revKey q) := by
  unfold BST.get
  have hble : (if Nat.ble q (revKey q) = true then q else revKey q) =
      if q ≤ revKey q then q else revKey q := by
    by_cases h : q ≤ revKey q
    · simp [h, (ble_iff q (revKey q)).mpr h]
    · have hf : Nat.ble q (revKey q) = false := by
        cases hb : Nat.ble q (revKey q)
        · rfl
        · exact absurd ((ble_iff q (revKey q)).mp hb) h
      simp [h, hf]
  dsimp only
  rw [hble]
  generalize (if q ≤ revKey q then q else revKey q) = c
  cases c <;> rfl

lemma BST.get_revKey (t : BST) {q : ℕ} (hq : q < 134217728) :
    t.get (revKey q) = t.get q := by
  rw [BST.get_eq, BST.get_eq, revKey_involutive hq]
  congr 1
  by_cases h1 : revKey q ≤ q <;> by_cases h2 : q ≤ revKey q <;> simp [h1, h2] <;> omega

/-! ### Multiset <-> Base-8 Key Arithmetic -/

lemma count_finset_sum {α ι : Type*} [DecidableEq α] (S : Finset ι) (f : ι → Multiset α) (x : α) :
    (∑ i ∈ S, f i).count x = ∑ i ∈ S, (f i).count x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.count_add, ih]

lemma KR_count (k : ℕ) (a b : Fin 3) :
    (KR k).count (a, b) = (k / 8 ^ (3 * a.1 + b.1)) % 8 := by
  unfold KR
  rw [count_finset_sum]
  rw [Finset.sum_eq_single a]
  · rw [count_finset_sum, Finset.sum_eq_single b]
    · exact Multiset.count_replicate_self (a, b) _
    · intro b' _ hb'
      rw [Multiset.count_replicate]
      exact ite_eq_right_iff.mpr (fun h => absurd (Prod.mk.inj h).2 hb')
    · intro habs; exact absurd (Finset.mem_univ b) habs
  · intro a' _ ha'
    rw [count_finset_sum]
    apply Finset.sum_eq_zero
    intro b' _
    rw [Multiset.count_replicate]
    exact ite_eq_right_iff.mpr (fun h => absurd (Prod.mk.inj h).1 ha')
  · intro habs; exact absurd (Finset.mem_univ a) habs

lemma KR_small (k : ℕ) : smallM (KR k) := by
  intro a b
  rw [KR_count]
  exact Nat.mod_lt _ (by decide)

lemma toKey_expand (M : S3) :
    toKey M =
      M.count (0, 0) + 8 * M.count (0, 1) + 64 * M.count (0, 2) +
      512 * M.count (1, 0) + 4096 * M.count (1, 1) + 32768 * M.count (1, 2) +
      262144 * M.count (2, 0) + 2097152 * M.count (2, 1) + 16777216 * M.count (2, 2) := by
  unfold toKey
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

lemma toKey_lt {M : S3} (hM : smallM M) : toKey M < 134217728 := by
  rw [toKey_expand]
  have h00 := hM 0 0; have h01 := hM 0 1; have h02 := hM 0 2
  have h10 := hM 1 0; have h11 := hM 1 1; have h12 := hM 1 2
  have h20 := hM 2 0; have h21 := hM 2 1; have h22 := hM 2 2
  omega

lemma toKey_digits {M : S3} (hM : smallM M) (a b : Fin 3) :
    (toKey M / 8 ^ (3 * a.1 + b.1)) % 8 = M.count (a, b) := by
  have hp := pack9_digits (M.count (0, 0)) (M.count (0, 1)) (M.count (0, 2))
    (M.count (1, 0)) (M.count (1, 1)) (M.count (1, 2))
    (M.count (2, 0)) (M.count (2, 1)) (M.count (2, 2))
    (hM 0 0) (hM 0 1) (hM 0 2) (hM 1 0) (hM 1 1) (hM 1 2) (hM 2 0) (hM 2 1) (hM 2 2)
  dsimp only at hp
  rw [← toKey_expand M] at hp
  rcases hp with ⟨_, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  fin_cases a <;> fin_cases b <;> dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  · simpa using h0
  · simpa using h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · rw [show 8 ^ (3 * 2 + 2) = 16777216 by decide, h8]
    exact Nat.mod_eq_of_lt (hM 2 2)

lemma toKey_div16777216 {M : S3} (hM : smallM M) :
    toKey M / 16777216 = M.count (2, 2) := by
  have hp := pack9_digits (M.count (0, 0)) (M.count (0, 1)) (M.count (0, 2))
    (M.count (1, 0)) (M.count (1, 1)) (M.count (1, 2))
    (M.count (2, 0)) (M.count (2, 1)) (M.count (2, 2))
    (hM 0 0) (hM 0 1) (hM 0 2) (hM 1 0) (hM 1 1) (hM 1 2) (hM 2 0) (hM 2 1) (hM 2 2)
  dsimp only at hp
  rw [← toKey_expand M] at hp
  exact hp.2.2.2.2.2.2.2.2.2

lemma KR_toKey {M : S3} (hM : smallM M) : KR (toKey M) = M := by
  rw [Multiset.ext]
  rintro ⟨a, b⟩
  rw [KR_count, toKey_digits hM]

lemma toKey_KR {k : ℕ} (hk : k < 134217728) : toKey (KR k) = k := by
  rw [toKey_expand, KR_count, KR_count, KR_count, KR_count, KR_count, KR_count, KR_count, KR_count, KR_count]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have h8 : (k / 16777216) % 8 = k / 16777216 :=
    Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by decide)]; exact hk)
  have hrec := base8_reconstruct k hk
  norm_num only
  rw [Nat.div_one, h8]
  linarith

lemma evalT_KR (t : BST) {k : ℕ} (hk : k < 134217728) : evalT t (KR k) = t.get k := by
  unfold evalT
  rw [ite_eq_left_iff.mpr (fun h => absurd (KR_small k) h), toKey_KR hk]

lemma toKey_add_singleton (M : S3) (p : Fin 3 × Fin 3) :
    toKey (M + {p}) = toKey M + 8 ^ (3 * p.1.1 + p.2.1) := by
  rcases p with ⟨a, b⟩
  rw [toKey_expand, toKey_expand]
  simp only [Multiset.count_add, Multiset.count_singleton]
  fin_cases a <;> fin_cases b <;> simp <;> ring

lemma toKey_erase (M : S3) (p : Fin 3 × Fin 3) (hp : p ∈ M) :
    toKey (M.erase p) + 8 ^ (3 * p.1.1 + p.2.1) = toKey M := by
  have h := toKey_add_singleton (M.erase p) p
  rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hp] at h
  exact h.symm

lemma smallM_erase {M : S3} (hM : smallM M) (p : Fin 3 × Fin 3) : smallM (M.erase p) := by
  intro a b
  by_cases h : (a, b) = p
  · subst h; rw [Multiset.count_erase_self]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (hM a b)
  · rw [Multiset.count_erase_of_ne h]; exact hM a b

lemma smallM_add_singleton {M : S3} (hM : smallM M) {p : Fin 3 × Fin 3} (hp : M.count p < 7) :
    smallM (M + {p}) := by
  intro a b
  rw [Multiset.count_add, Multiset.count_singleton]
  by_cases h : (a, b) = p
  · subst h; simp; omega
  · simp [h]; exact hM a b

lemma revM_involutive (M : S3) : revM (revM M) = M := by
  unfold revM
  rw [Multiset.map_map]
  have hid : (Prod.swap ∘ Prod.swap : Fin 3 × Fin 3 → Fin 3 × Fin 3) = id := by
    funext ⟨a, b⟩; rfl
  rw [hid, Multiset.map_id]

lemma revM_count (M : S3) (a b : Fin 3) : (revM M).count (a, b) = M.count (b, a) := by
  unfold revM
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rcases x with ⟨c, d⟩
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]
    simp only [Prod.swap_prod_mk, Prod.mk.injEq, and_comm]

lemma revM_mem (M : S3) (a b : Fin 3) : (a, b) ∈ revM M ↔ (b, a) ∈ M := by
  rw [← Multiset.count_pos, ← Multiset.count_pos, revM_count]

lemma revM_erase (M : S3) (a b : Fin 3) : (revM M).erase (a, b) = revM (M.erase (b, a)) := by
  rw [Multiset.ext]
  rintro ⟨c, d⟩
  by_cases h : (c, d) = (a, b)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rw [Multiset.count_erase_self, revM_count, revM_count, Multiset.count_erase_self]
  · have h' : (d, c) ≠ (b, a) := fun he => h (by rcases Prod.mk.inj he with ⟨rfl, rfl⟩; rfl)
    rw [Multiset.count_erase_of_ne h, revM_count, revM_count, Multiset.count_erase_of_ne h']

lemma revM_add (M N : S3) : revM (M + N) = revM M + revM N :=
  Multiset.map_add Prod.swap M N

lemma revM_singleton (a b : Fin 3) : revM ({(a, b)} : S3) = {(b, a)} := rfl

lemma smallM_revM_iff (M : S3) : smallM (revM M) ↔ smallM M := by
  constructor
  · intro h a b; have := h b a; rwa [revM_count] at this
  · intro h a b; rw [revM_count]; exact h b a

lemma toKey_revM {M : S3} (hM : smallM M) : toKey (revM M) = revKey (toKey M) := by
  rw [toKey_expand]
  rw [revKey_eq]
  simp only [revM_count]
  have h00 := toKey_digits hM 0 0; have h01 := toKey_digits hM 0 1; have h02 := toKey_digits hM 0 2
  have h10 := toKey_digits hM 1 0; have h11 := toKey_digits hM 1 1; have h12 := toKey_digits hM 1 2
  have h20 := toKey_digits hM 2 0; have h21 := toKey_digits hM 2 1; have h22 := toKey_div16777216 hM
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h00 h01 h02 h10 h11 h12 h20 h21
  norm_num only at h00 h01 h02 h10 h11 h12 h20 h21
  rw [Nat.div_one] at h00
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]

lemma KR_revKey {k : ℕ} (hk : k < 134217728) : KR (revKey k) = revM (KR k) := by
  have h1 : toKey (revM (KR k)) = revKey k := by rw [toKey_revM (KR_small k), toKey_KR hk]
  rw [← h1, KR_toKey ((smallM_revM_iff (KR k)).mpr (KR_small k))]

lemma evalT_revM (t : BST) (M : S3) : evalT t (revM M) = evalT t M := by
  unfold evalT
  by_cases hM : smallM M
  · have hr : smallM (revM M) := (smallM_revM_iff M).mpr hM
    simp only [hM, hr, ↓reduceIte, toKey_revM hM, BST.get_revKey t (toKey_lt hM)]
  · have hr : ¬ smallM (revM M) := mt (smallM_revM_iff M).mp hM
    simp only [hM, hr, ↓reduceIte]

lemma gPlusU_revM (t : BST) (M : S3) : gPlusU t (revM M) = gPlusU t M := by
  unfold gPlusU
  by_cases h0 : (0, 0) ∈ M
  · have h0' : (0, 0) ∈ revM M := (revM_mem M 0 0).mpr h0
    simp only [h0, h0', ↓reduceIte, revM_erase, evalT_revM]
  · have h0' : (0, 0) ∉ revM M := mt (revM_mem M 0 0).mp h0
    simp only [h0, h0', ↓reduceIte]

lemma countP_fst_2 (M : S3) : M.countP (·.1 = 2) = M.count (2, 0) + M.count (2, 1) + M.count (2, 2) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rcases x with ⟨a, b⟩
    rw [Multiset.countP_cons, Multiset.count_cons, Multiset.count_cons, Multiset.count_cons, ih]
    fin_cases a <;> fin_cases b <;> simp <;> omega

lemma countP_snd_2 (M : S3) : M.countP (·.2 = 2) = M.count (0, 2) + M.count (1, 2) + M.count (2, 2) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rcases x with ⟨a, b⟩
    rw [Multiset.countP_cons, Multiset.count_cons, Multiset.count_cons, Multiset.count_cons, ih]
    fin_cases a <;> fin_cases b <;> simp <;> omega

lemma keepCond_revM (isLast : Bool) (lim : ℕ) (M : S3) :
    keepCond isLast lim (revM M) ↔ keepCond isLast lim M := by
  unfold keepCond
  rw [countP_fst_2, countP_snd_2, countP_fst_2, countP_snd_2]
  simp only [revM_count, revM_mem]
  tauto

lemma keepCond_iff_ok (isLast : Bool) (lim : ℕ) (hlim : isLast = true → lim = 1) {M : S3} (hM : smallM M) :
    keepCond isLast lim M ↔ (if isLast then okFinal (toKey M) else okBound lim (toKey M)) = true := by
  unfold keepCond
  rw [countP_fst_2, countP_snd_2]
  have h02 := toKey_digits hM 0 2
  have h12 := toKey_digits hM 1 2
  have h20 := toKey_digits hM 2 0
  have h21 := toKey_digits hM 2 1
  have h22 := toKey_div16777216 hM
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h02 h12 h20 h21
  norm_num only at h02 h12 h20 h21
  have hnot22 : (2, 2) ∉ M ↔ M.count (2, 2) = 0 := Multiset.count_eq_zero.symm
  cases isLast
  · simp only [Bool.false_eq_true, false_implies, and_true, ↓reduceIte]
    unfold okBound
    simp only [Bool.and_eq_true, ble_iff, h02, h12, h20, h21, h22]
  · have hl1 : lim = 1 := hlim rfl
    subst hl1
    simp only [true_implies, ↓reduceIte, hnot22]
    unfold okFinal
    simp only [Bool.and_eq_true, beq_iff_eq, ble_iff, h02, h12, h20, h21, h22]
    constructor
    · rintro ⟨h1, h2, h3⟩; rw [h3, add_zero] at h1 h2; exact ⟨⟨h3, h1⟩, h2⟩
    · rintro ⟨⟨h3, h1⟩, h2⟩; rw [h3, add_zero]; exact ⟨h1, h2, rfl⟩

lemma stR_revM (t w : Fin 3) (g : S3 → ℕ) (hg : ∀ N, g (revM N) = g N) (M : S3) :
    stR t w g (revM M) = stR t w g M := by
  unfold stR
  dsimp only
  have h1 : (if (w, w) ∈ revM M then g ((revM M).erase (w, w)) else 0) =
      if (w, w) ∈ M then g (M.erase (w, w)) else 0 := by
    by_cases h : (w, w) ∈ M
    · have h' : (w, w) ∈ revM M := (revM_mem M w w).mpr h
      simp only [h, h', ↓reduceIte, revM_erase, hg]
    · have h' : (w, w) ∉ revM M := mt (revM_mem M w w).mp h
      simp only [h, h', ↓reduceIte]
  simp only [Finset.sum_add_distrib]
  have h2 :
      (∑ a : Fin 3, if (a, w) ∈ revM M then ((revM M).count (a, t) + 1) * g ((revM M).erase (a, w) + {(a, t)}) else 0) =
      (∑ a : Fin 3, if (w, a) ∈ M then (M.count (t, a) + 1) * g (M.erase (w, a) + {(t, a)}) else 0) := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : (w, a) ∈ M
    · have h' : (a, w) ∈ revM M := (revM_mem M a w).mpr h
      have heq : (revM M).erase (a, w) + {(a, t)} = revM (M.erase (w, a) + {(t, a)}) := by
        rw [revM_add, revM_erase, revM_singleton]
      simp only [h, h', ↓reduceIte, revM_count, heq, hg]
    · have h' : (a, w) ∉ revM M := mt (revM_mem M a w).mp h
      simp only [h, h', ↓reduceIte]
  have h3 :
      (∑ a : Fin 3, if (w, a) ∈ revM M then ((revM M).count (t, a) + 1) * g ((revM M).erase (w, a) + {(t, a)}) else 0) =
      (∑ a : Fin 3, if (a, w) ∈ M then (M.count (a, t) + 1) * g (M.erase (a, w) + {(a, t)}) else 0) := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : (a, w) ∈ M
    · have h' : (w, a) ∈ revM M := (revM_mem M w a).mpr h
      have heq : (revM M).erase (w, a) + {(t, a)} = revM (M.erase (a, w) + {(a, t)}) := by
        rw [revM_add, revM_erase, revM_singleton]
      simp only [h, h', ↓reduceIte, revM_count, heq, hg]
    · have h' : (w, a) ∉ revM M := mt (revM_mem M w a).mp h
      simp only [h, h', ↓reduceIte]
  have h4 :
      (∑ a : Fin 3, ∑ d : Fin 3,
        if (a, d) ∈ revM M then
          let Q := (revM M).erase (a, d) + {(a, t)} + {(t, d)}
          Q.count (a, t) * (Q.count (t, d) - if a = t ∧ d = t then 1 else 0) * g Q
        else 0) =
      (∑ a : Fin 3, ∑ d : Fin 3,
        if (a, d) ∈ M then
          let Q := M.erase (a, d) + {(a, t)} + {(t, d)}
          Q.count (a, t) * (Q.count (t, d) - if a = t ∧ d = t then 1 else 0) * g Q
        else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : (d, a) ∈ M
    · have h' : (a, d) ∈ revM M := (revM_mem M a d).mpr h
      have hQ : (revM M).erase (a, d) + {(a, t)} + {(t, d)} = revM (M.erase (d, a) + {(d, t)} + {(t, a)}) := by
        rw [revM_add, revM_add, revM_erase, revM_singleton, revM_singleton, add_assoc, add_comm ({(a, t)} : S3), ← add_assoc]
      simp only [h, h', ↓reduceIte, hQ, revM_count, hg]
      have hcond : (a = t ∧ d = t) ↔ (d = t ∧ a = t) := and_comm
      by_cases hdt : d = t ∧ a = t
      · have hat : a = t ∧ d = t := hcond.mpr hdt
        simp only [hdt, hat, ↓reduceIte]
      · have hat : ¬ (a = t ∧ d = t) := mt hcond.mp hdt
        simp only [hdt, hat, ↓reduceIte, Nat.sub_zero]
        ring
    · have h' : (a, d) ∉ revM M := mt (revM_mem M a d).mp h
      simp only [h, h', ↓reduceIte]
  rw [h1, h2, h3, h4]
  dsimp only
  ring

lemma stepUC_fn_revM (lim : ℕ) (prev : BST) (M : S3) :
    stepUC_fn lim prev (revM M) = stepUC_fn lim prev M := by
  unfold stepUC_fn
  by_cases h : keepCond false lim M
  · have h' : keepCond false lim (revM M) := (keepCond_revM false lim M).mpr h
    simp only [h, h', ↓reduceIte, stR_revM 0 2 (gPlusU prev) (gPlusU_revM prev)]
  · have h' : ¬ keepCond false lim (revM M) := mt (keepCond_revM false lim M).mp h
    simp only [h, h', ↓reduceIte]

lemma stepV_fn_revM (isLast : Bool) (lim : ℕ) (prev : BST) (M : S3) :
    stepV_fn isLast lim prev (revM M) = stepV_fn isLast lim prev M := by
  unfold stepV_fn
  by_cases h : keepCond isLast lim M
  · have h' : keepCond isLast lim (revM M) := (keepCond_revM isLast lim M).mpr h
    simp only [h, h', ↓reduceIte, stR_revM 2 1 (evalT prev) (evalT_revM prev)]
  · have h' : ¬ keepCond isLast lim (revM M) := mt (keepCond_revM isLast lim M).mp h
    simp only [h, h', ↓reduceIte]

/-! ### BST Soundness -/

lemma canon_mult_eq (k : ℕ) :
    (if (k == revKey k) = true then (1 : ℕ) else 2) = (if k = revKey k then 1 else 2) := by
  by_cases he : k = revKey k
  · rw [if_pos (beq_iff_eq.mpr he), if_pos he]
  · rw [if_neg (by rw [beq_iff_eq]; exact he), if_neg he]

lemma checkSortedCanonMass_spec (safe : ℕ → Bool) :
    ∀ (t : BST) (hasLo : Bool) (lo : ℕ) (hasHi : Bool) (hi : ℕ),
      (BST.checkSortedCanonMass safe hasLo lo hasHi hi t).1 = true →
      (∀ p ∈ t.toList, (hasLo = true → lo < p.1) ∧ (hasHi = true → p.1 < hi) ∧ p.1 ≤ revKey p.1 ∧ safe p.1 = true) ∧
      (∀ p ∈ t.toList, t.getAux p.1 = p.2) ∧
      (∀ q, (∀ p ∈ t.toList, p.1 ≠ q) → t.getAux q = 0) ∧
      (t.toList.map Prod.fst).Nodup ∧
      (BST.checkSortedCanonMass safe hasLo lo hasHi hi t).2 =
        (t.toList.map fun p => (if p.1 = revKey p.1 then 1 else 2) * p.2).sum
  | .empty, _, _, _, _, _ => by
    refine ⟨by simp [BST.toList], by simp [BST.toList], fun _ _ => rfl, by simp [BST.toList], rfl⟩
  | .leaf k w, hasLo, lo, hasHi, hi, h => by
    unfold BST.checkSortedCanonMass at h ⊢
    dsimp only at h ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', blt_iff, ble_iff] at h
    rcases h with ⟨⟨⟨hlo, hhi⟩, hcan⟩, hsafe⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [BST.toList, List.mem_singleton] at hp
      subst hp
      refine ⟨fun hl => ?_, fun hh => ?_, hcan, hsafe⟩
      · cases hlo with
        | inl h' => exact absurd hl (by simp [h'])
        | inr h' => exact h'
      · cases hhi with
        | inl h' => exact absurd hh (by simp [h'])
        | inr h' => exact h'
    · intro p hp
      simp only [BST.toList, List.mem_singleton] at hp
      subst hp
      rw [BST.getAux_leaf]
      simp
    · intro q hq
      have hne : k ≠ q := hq (k, w) (by simp [BST.toList])
      rw [BST.getAux_leaf]
      simp [Ne.symm hne]
    · simp [BST.toList]
    · simp only [BST.toList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [canon_mult_eq]
  | .node k w l r, hasLo, lo, hasHi, hi, h => by
    unfold BST.checkSortedCanonMass at h ⊢
    dsimp only at h ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', blt_iff, ble_iff] at h
    rcases h with ⟨⟨⟨⟨⟨hlo, hhi⟩, hcan⟩, hsafe⟩, hokL⟩, hokR⟩
    have ihL := checkSortedCanonMass_spec safe l hasLo lo true k hokL
    have ihR := checkSortedCanonMass_spec safe r true k hasHi hi hokR
    rcases ihL with ⟨hL_bnd, hL_get, hL_zero, hL_nd, hL_sum⟩
    rcases ihR with ⟨hR_bnd, hR_get, hR_zero, hR_nd, hR_sum⟩
    have hlo' : hasLo = true → lo < k := fun hl => by
      cases hlo with
      | inl h' => exact absurd hl (by simp [h'])
      | inr h' => exact h'
    have hhi' : hasHi = true → k < hi := fun hh => by
      cases hhi with
      | inl h' => exact absurd hh (by simp [h'])
      | inr h' => exact h'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [BST.toList, List.mem_append, List.mem_singleton] at hp
      rcases hp with (hpL | rfl) | hpR
      · have h1 := hL_bnd p hpL
        exact ⟨h1.1, fun hh => Nat.lt_trans (h1.2.1 rfl) (hhi' hh), h1.2.2⟩
      · exact ⟨hlo', hhi', hcan, hsafe⟩
      · have h1 := hR_bnd p hpR
        exact ⟨fun hl => Nat.lt_trans (hlo' hl) (h1.1 rfl), h1.2.1, h1.2.2⟩
    · intro p hp
      simp only [BST.toList, List.mem_append, List.mem_singleton] at hp
      rcases hp with (hpL | rfl) | hpR
      · have hlt : p.1 < k := (hL_bnd p hpL).2.1 rfl
        rw [BST.getAux_node]
        have hne : (p.1 == k) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
        have hbl : Nat.blt p.1 k = true := (blt_iff p.1 k).mpr hlt
        simp only [hne, hbl, ↓reduceIte, Bool.false_eq_true]
        exact hL_get p hpL
      · rw [BST.getAux_node]; simp
      · have hgt : k < p.1 := (hR_bnd p hpR).1 rfl
        rw [BST.getAux_node]
        have hne : (p.1 == k) = false := beq_false_of_ne (Nat.ne_of_gt hgt)
        have hbl : Nat.blt p.1 k = false := by
          cases hb : Nat.blt p.1 k
          · rfl
          · have := (blt_iff p.1 k).mp hb; omega
        simp only [hne, hbl, ↓reduceIte, Bool.false_eq_true]
        exact hR_get p hpR
    · intro q hq
      have hqL : ∀ p ∈ l.toList, p.1 ≠ q := fun p hp =>
        hq p (by simp [BST.toList, hp])
      have hqk : k ≠ q := hq (k, w) (by simp [BST.toList])
      have hqR : ∀ p ∈ r.toList, p.1 ≠ q := fun p hp =>
        hq p (by simp [BST.toList, hp])
      rw [BST.getAux_node]
      have hne : (q == k) = false := beq_false_of_ne (Ne.symm hqk)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact hL_zero q hqL
      · exact hR_zero q hqR
    · simp only [BST.toList, List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨?_, hR_nd, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hL_nd, List.nodup_singleton k, ?_⟩
        intro a ha b hb
        simp only [List.mem_map] at ha
        simp only [List.mem_singleton] at hb
        rcases ha with ⟨p, hp, rfl⟩
        subst hb
        exact Nat.ne_of_lt ((hL_bnd p hp).2.1 rfl)
      · intro a ha b hb
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at ha hb
        rcases hb with ⟨pR, hpR, rfl⟩
        have hgt : k < pR.1 := (hR_bnd pR hpR).1 rfl
        rcases ha with ⟨pL, hpL, rfl⟩ | rfl
        · have hlt : pL.1 < k := (hL_bnd pL hpL).2.1 rfl
          omega
        · omega
    · simp only [BST.toList, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      rw [hL_sum, hR_sum, canon_mult_eq]

lemma sum_fullKeys_eq (t : BST)
    (hlt : ∀ p ∈ t.toList, p.1 < 134217728)
    (hcan : ∀ p ∈ t.toList, p.1 ≤ revKey p.1)
    (hnd : (t.toList.map Prod.fst).Nodup)
    (F : ℕ → ℕ) (hF : ∀ p ∈ t.toList, F (revKey p.1) = F p.1) :
    ∑ q ∈ t.fullKeys, F q =
      (t.toList.map fun p => (if p.1 = revKey p.1 then 1 else 2) * F p.1).sum := by
  have hkeys_lt : ∀ k ∈ t.keys, k < 134217728 := by
    intro k hk
    simp only [BST.keys, List.mem_toFinset, List.mem_map] at hk
    rcases hk with ⟨p, hp, rfl⟩
    exact hlt p hp
  have hkeys_can : ∀ k ∈ t.keys, k ≤ revKey k := by
    intro k hk
    simp only [BST.keys, List.mem_toFinset, List.mem_map] at hk
    rcases hk with ⟨p, hp, rfl⟩
    exact hcan p hp
  have hkeys_F : ∀ k ∈ t.keys, F (revKey k) = F k := by
    intro k hk
    simp only [BST.keys, List.mem_toFinset, List.mem_map] at hk
    rcases hk with ⟨p, hp, rfl⟩
    exact hF p hp
  let S_ns := t.keys.filter (fun k => k ≠ revKey k)
  have hfull : t.fullKeys = t.keys ∪ S_ns.image revKey := by
    ext q
    simp only [BST.fullKeys, S_ns, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (hq | ⟨k, hk, rfl⟩)
      · exact Or.inl hq
      · by_cases he : k = revKey k
        · exact Or.inl (he ▸ hk)
        · exact Or.inr ⟨k, ⟨hk, he⟩, rfl⟩
    · rintro (hq | ⟨k, ⟨hk, _⟩, rfl⟩)
      · exact Or.inl hq
      · exact Or.inr ⟨k, hk, rfl⟩
  have hdisj : Disjoint t.keys (S_ns.image revKey) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [S_ns, Finset.mem_image, Finset.mem_filter] at hq2
    rcases hq2 with ⟨k, ⟨hk, hne⟩, rfl⟩
    have h1 : k ≤ revKey k := hkeys_can k hk
    have h2 : revKey k ≤ revKey (revKey k) := hkeys_can (revKey k) hq1
    rw [revKey_involutive (hkeys_lt k hk)] at h2
    omega
  have hinj : Set.InjOn revKey (S_ns : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a ∈ t.keys := (Finset.mem_filter.mp ha).1
    have hb' : b ∈ t.keys := (Finset.mem_filter.mp hb).1
    have := congrArg revKey hab
    rw [revKey_involutive (hkeys_lt a ha'), revKey_involutive (hkeys_lt b hb')] at this
    exact this
  rw [hfull, Finset.sum_union hdisj, Finset.sum_image hinj]
  have hsum_ns : ∑ k ∈ S_ns, F (revKey k) = ∑ k ∈ t.keys, (if k = revKey k then 0 else F k) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases he : k = revKey k
    · rw [if_neg (not_not.mpr he), if_pos he]
    · rw [if_pos he, if_neg he, hkeys_F k hk]
  rw [hsum_ns, ← Finset.sum_add_distrib]
  have hcomb : (∑ k ∈ t.keys, (F k + if k = revKey k then 0 else F k)) =
      ∑ k ∈ t.keys, (if k = revKey k then 1 else 2) * F k := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases he : k = revKey k
    · rw [if_pos he, if_pos he]; ring
    · rw [if_neg he, if_neg he]; ring
  rw [hcomb]
  have hlist : ∑ k ∈ t.keys, (if k = revKey k then 1 else 2) * F k =
      ((t.toList.map Prod.fst).map (fun k => (if k = revKey k then 1 else 2) * F k)).sum := by
    unfold BST.keys
    rw [List.sum_toFinset _ hnd]
  rw [hlist, List.map_map]
  rfl

lemma BST.get_eq_val (t : BST) {p : ℕ × ℕ} (_hp : p ∈ t.toList)
    (hcan : p.1 ≤ revKey p.1) (hget : t.getAux p.1 = p.2) :
    t.get p.1 = p.2 := by
  rw [BST.get_eq, ite_eq_left_iff.mpr (fun h => absurd hcan h), hget]

lemma BST.get_eq_zero_of_notMem_fullKeys (t : BST) {q : ℕ} (hq : q < 134217728)
    (hnot : q ∉ t.fullKeys) (hzero : ∀ r, (∀ p ∈ t.toList, p.1 ≠ r) → t.getAux r = 0) :
    t.get q = 0 := by
  rw [BST.get_eq]
  apply hzero
  intro p hp heq
  apply hnot
  have hp_key : p.1 ∈ t.keys := by
    simp only [BST.keys, List.mem_toFinset, List.mem_map]
    exact ⟨p, hp, rfl⟩
  by_cases hle : q ≤ revKey q
  · simp only [hle, ↓reduceIte] at heq
    rw [← heq]
    exact Finset.mem_union_left _ hp_key
  · simp only [hle, ↓reduceIte] at heq
    have hq_eq : q = revKey p.1 := by rw [heq, revKey_involutive hq]
    rw [hq_eq]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem revKey hp_key)

lemma checkPredUC_spec (prev : BST) (lim : ℕ) :
    ∀ next : BST, checkPredUC prev lim next = true →
      ∀ p ∈ next.toList, okBound lim p.1 = true ∧ predUC prev p.1 = p.2
  | .empty, _ => by simp [BST.toList]
  | .leaf k w, h => by
    unfold checkPredUC at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    intro p hp
    simp only [BST.toList, List.mem_singleton] at hp
    subst hp; exact h
  | .node k w l r, h => by
    unfold checkPredUC at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    intro p hp
    simp only [BST.toList, List.mem_append, List.mem_singleton] at hp
    rcases hp with (hpL | rfl) | hpR
    · exact checkPredUC_spec prev lim l h.1.2 p hpL
    · exact h.1.1
    · exact checkPredUC_spec prev lim r h.2 p hpR

lemma checkPredV_spec (prev : BST) (isLast : Bool) (lim : ℕ) :
    ∀ next : BST, checkPredV prev isLast lim next = true →
      ∀ p ∈ next.toList, (if isLast then okFinal p.1 else okBound lim p.1) = true ∧ predV prev p.1 = p.2
  | .empty, _ => by simp [BST.toList]
  | .leaf k w, h => by
    unfold checkPredV at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    intro p hp
    simp only [BST.toList, List.mem_singleton] at hp
    subst hp; exact h
  | .node k w l r, h => by
    unfold checkPredV at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    intro p hp
    simp only [BST.toList, List.mem_append, List.mem_singleton] at hp
    rcases hp with (hpL | rfl) | hpR
    · exact checkPredV_spec prev isLast lim l h.1.2 p hpL
    · exact h.1.1
    · exact checkPredV_spec prev isLast lim r h.2 p hpR

lemma sumOutUC_eq_list (lim : ℕ) (t : BST) :
    sumOutUC lim t = (t.toList.map fun p => outMassUC lim p.1 p.2).sum := by
  induction t with
  | empty => rfl
  | leaf k w =>
    change outMassUC lim k w = ([(k, w)].map fun p => outMassUC lim p.1 p.2).sum
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  | node k w l r ihl ihr =>
    change outMassUC lim k w + sumOutUC lim l + sumOutUC lim r =
      ((l.toList ++ [(k, w)] ++ r.toList).map fun p => outMassUC lim p.1 p.2).sum
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ihl, ihr]
    exact congrArg (· + _) (Nat.add_comm _ _)

lemma sumOutV_eq_list (isLast : Bool) (lim : ℕ) (t : BST) :
    sumOutV isLast lim t = (t.toList.map fun p => outMassV isLast lim p.1 p.2).sum := by
  induction t with
  | empty => rfl
  | leaf k w =>
    change outMassV isLast lim k w = ([(k, w)].map fun p => outMassV isLast lim p.1 p.2).sum
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  | node k w l r ihl ihr =>
    change outMassV isLast lim k w + sumOutV isLast lim l + sumOutV isLast lim r =
      ((l.toList ++ [(k, w)] ++ r.toList).map fun p => outMassV isLast lim p.1 p.2).sum
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ihl, ihr]
    exact congrArg (· + _) (Nat.add_comm _ _)

/-! ### Linearity and Forward Mass Conservation of `stR` -/

noncomputable def forwardMass (t w : Fin 3) (P : S3 → Prop) [DecidablePred P] (M₀ : S3) : ℕ :=
  (if P (M₀ + {(w, w)}) then 1 else 0) +
  (∑ a : Fin 3, if (a, t) ∈ M₀ ∧ P (M₀.erase (a, t) + {(a, w)}) then M₀.count (a, t) else 0) +
  (∑ a : Fin 3, if (t, a) ∈ M₀ ∧ P (M₀.erase (t, a) + {(w, a)}) then M₀.count (t, a) else 0) +
  (∑ a : Fin 3, ∑ d : Fin 3,
    if (a, t) ∈ M₀ ∧ (t, d) ∈ M₀.erase (a, t) ∧ P ((M₀.erase (a, t)).erase (t, d) + {(a, d)}) then
      M₀.count (a, t) * (M₀.count (t, d) - if a = t ∧ d = t then 1 else 0)
    else 0)

noncomputable def fwdImages (t w : Fin 3) (M₀ : S3) : Finset S3 :=
  {M₀ + {(w, w)}} ∪
  (Finset.univ.image fun a : Fin 3 => M₀.erase (a, t) + {(a, w)}) ∪
  (Finset.univ.image fun a : Fin 3 => M₀.erase (t, a) + {(w, a)}) ∪
  ((Finset.univ ×ˢ Finset.univ).image fun ad : Fin 3 × Fin 3 => (M₀.erase (ad.1, t)).erase (t, ad.2) + {ad})

lemma stR_zero (t w : Fin 3) (M : S3) : stR t w (fun _ => 0) M = 0 := by
  unfold stR; simp

lemma stR_add (t w : Fin 3) (g₁ g₂ : S3 → ℕ) (M : S3) :
    stR t w (fun N => g₁ N + g₂ N) M = stR t w g₁ M + stR t w g₂ M := by
  unfold stR
  dsimp only
  have h1 : ∀ (c : Prop) [Decidable c] (x y : ℕ), (if c then x + y else 0) = (if c then x else 0) + (if c then y else 0) := by
    intro c _ x y; split_ifs <;> omega
  simp only [mul_add, h1, Finset.sum_add_distrib]
  ring

lemma stR_mul (t w : Fin 3) (c : ℕ) (g : S3 → ℕ) (M : S3) :
    stR t w (fun N => c * g N) M = c * stR t w g M := by
  unfold stR
  dsimp only
  simp only [mul_add, Finset.mul_sum]
  have h1 : ∀ (p : Prop) [Decidable p] (x : ℕ), (if p then c * x else 0) = c * (if p then x else 0) := by
    intro p _ x; split_ifs <;> simp
  have h2 : ∀ (p : Prop) [Decidable p] (a x : ℕ), (if p then a * (c * x) else 0) = c * (if p then a * x else 0) := by
    intro p _ a x; split_ifs <;> ring
  simp only [h1, h2]

lemma stR_linear (t w : Fin 3) (g : S3 → ℕ) (S : Finset S3)
    (hsupp : ∀ N, N ∉ S → g N = 0) (M : S3) :
    stR t w g M = ∑ M₀ ∈ S, g M₀ * stR t w (fun N => if N = M₀ then 1 else 0) M := by
  have hg : g = fun N => ∑ M₀ ∈ S, g M₀ * (if N = M₀ then 1 else 0) := by
    funext N
    by_cases hN : N ∈ S
    · rw [Finset.sum_eq_single N]
      · simp
      · intro M₀ _ hne; simp [Ne.symm hne]
      · intro habs; exact absurd hN habs
    · rw [hsupp N hN]
      symm
      apply Finset.sum_eq_zero
      intro M₀ hM₀
      have hne : N ≠ M₀ := fun h => hN (h ▸ hM₀)
      simp [hne]
  conv_lhs => rw [hg]
  clear hg hsupp
  induction S using Finset.induction_on with
  | empty => simp [stR_zero]
  | insert a s ha ih =>
    have hfun : (fun N => ∑ M₀ ∈ insert a s, g M₀ * (if N = M₀ then 1 else 0)) =
        (fun N => (g a * (if N = a then 1 else 0)) + ∑ M₀ ∈ s, g M₀ * (if N = M₀ then 1 else 0)) := by
      funext N; exact Finset.sum_insert ha
    rw [hfun, stR_add, stR_mul, ih, Finset.sum_insert ha]

lemma erase_add_singleton_eq_iff (M M₀ : S3) (x y : Fin 3 × Fin 3) :
    (x ∈ M ∧ M.erase x + {y} = M₀) ↔ (y ∈ M₀ ∧ M = M₀.erase y + {x}) := by
  constructor
  · rintro ⟨hx, rfl⟩
    refine ⟨Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self y)), ?_⟩
    rw [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self y), Multiset.erase_singleton, add_zero, add_comm, Multiset.singleton_add, Multiset.cons_erase hx]
  · rintro ⟨hy, rfl⟩
    refine ⟨Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self x)), ?_⟩
    rw [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self x), Multiset.erase_singleton, add_zero, add_comm, Multiset.singleton_add, Multiset.cons_erase hy]

lemma erase_add2_eq_iff (M M₀ : S3) (x y z : Fin 3 × Fin 3) :
    (x ∈ M ∧ M.erase x + {y} + {z} = M₀) ↔
      (y ∈ M₀ ∧ z ∈ M₀.erase y ∧ M = (M₀.erase y).erase z + {x}) := by
  constructor
  · rintro ⟨hx, rfl⟩
    have hy : y ∈ M.erase x + {y} + {z} :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self y))))
    have her1 : (M.erase x + {y} + {z}).erase y = M.erase x + {z} := by
      rw [Multiset.erase_add_left_pos _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self y))),
          Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self y), Multiset.erase_singleton, add_zero]
    have hz : z ∈ (M.erase x + {y} + {z}).erase y := by
      rw [her1]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self z))
    refine ⟨hy, hz, ?_⟩
    rw [her1, Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self z), Multiset.erase_singleton, add_zero, add_comm, Multiset.singleton_add, Multiset.cons_erase hx]
  · rintro ⟨hy, hz, rfl⟩
    refine ⟨Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self x)), ?_⟩
    rw [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self x), Multiset.erase_singleton, add_zero]
    have h1 : (M₀.erase y).erase z + {z} = M₀.erase y := by
      rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hz]
    have h2 : M₀.erase y + {y} = M₀ := by
      rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hy]
    calc (M₀.erase y).erase z + {y} + {z}
        = (M₀.erase y).erase z + {z} + {y} := by rw [add_assoc, add_comm ({y} : S3), ← add_assoc]
      _ = M₀.erase y + {y} := by rw [h1]
      _ = M₀ := h2

lemma stR_delta_eq_zero_of_notMem (t w : Fin 3) (M₀ M : S3) (hnot : M ∉ fwdImages t w M₀) :
    stR t w (fun N => if N = M₀ then 1 else 0) M = 0 := by
  unfold stR
  dsimp only
  have h1 : (if (w, w) ∈ M then (if M.erase (w, w) = M₀ then 1 else 0) else 0) = 0 := by
    split_ifs with hmem heq
    · exfalso; apply hnot
      have hM : M = M₀ + {(w, w)} := by
        rw [← heq, add_comm, Multiset.singleton_add, Multiset.cons_erase hmem]
      subst hM; simp [fwdImages]
    · rfl
    · rfl
  have h2 : ∀ a : Fin 3,
      (if (a, w) ∈ M then (M.count (a, t) + 1) * (if M.erase (a, w) + {(a, t)} = M₀ then 1 else 0) else 0) = 0 := by
    intro a
    split_ifs with hmem heq
    · exfalso; apply hnot
      have hM := ((erase_add_singleton_eq_iff M M₀ (a, w) (a, t)).mp ⟨hmem, heq⟩).2
      subst hM
      unfold fwdImages
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
    · simp
    · rfl
  have h3 : ∀ a : Fin 3,
      (if (w, a) ∈ M then (M.count (t, a) + 1) * (if M.erase (w, a) + {(t, a)} = M₀ then 1 else 0) else 0) = 0 := by
    intro a
    split_ifs with hmem heq
    · exfalso; apply hnot
      have hM := ((erase_add_singleton_eq_iff M M₀ (w, a) (t, a)).mp ⟨hmem, heq⟩).2
      subst hM
      unfold fwdImages
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    · simp
    · rfl
  have h4 : ∀ a d : Fin 3,
      (if (a, d) ∈ M then
        let Q := M.erase (a, d) + {(a, t)} + {(t, d)}
        Q.count (a, t) * (Q.count (t, d) - if a = t ∧ d = t then 1 else 0) * (if Q = M₀ then 1 else 0)
      else 0) = 0 := by
    intro a d
    dsimp only
    by_cases hmem : (a, d) ∈ M
    · simp only [hmem, ↓reduceIte]
      by_cases heq : M.erase (a, d) + {(a, t)} + {(t, d)} = M₀
      · exfalso; apply hnot
        have hM := ((erase_add2_eq_iff M M₀ (a, d) (a, t) (t, d)).mp ⟨hmem, heq⟩).2.2
        subst hM
        unfold fwdImages
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, d), Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ d⟩, rfl⟩)
      · simp only [heq, ↓reduceIte, mul_zero]
    · simp only [hmem, ↓reduceIte]
  rw [h1]
  simp only [Finset.sum_add_distrib, h2, h3, h4, Finset.sum_const_zero, add_zero]

lemma sum_stR_delta (t w : Fin 3) (htw : t ≠ w) (P : S3 → Prop) [DecidablePred P]
    (M₀ : S3) (S_out : Finset S3) (hsub : fwdImages t w M₀ ⊆ S_out) :
    (∑ M ∈ S_out, if P M then stR t w (fun N => if N = M₀ then 1 else 0) M else 0) =
      forwardMass t w P M₀ := by
  have hsplit : ∀ M, (if P M then stR t w (fun N => if N = M₀ then 1 else 0) M else 0) =
      (if P M then (if (w, w) ∈ M then (if M.erase (w, w) = M₀ then 1 else 0) else 0) else 0) +
      (∑ a : Fin 3, if P M then (if (a, w) ∈ M then (M.count (a, t) + 1) * (if M.erase (a, w) + {(a, t)} = M₀ then 1 else 0) else 0) else 0) +
      (∑ a : Fin 3, if P M then (if (w, a) ∈ M then (M.count (t, a) + 1) * (if M.erase (w, a) + {(t, a)} = M₀ then 1 else 0) else 0) else 0) +
      (∑ a : Fin 3, ∑ d : Fin 3, if P M then (if (a, d) ∈ M then
        (M.erase (a, d) + {(a, t)} + {(t, d)}).count (a, t) *
          ((M.erase (a, d) + {(a, t)} + {(t, d)}).count (t, d) - if a = t ∧ d = t then 1 else 0) *
          (if M.erase (a, d) + {(a, t)} + {(t, d)} = M₀ then 1 else 0) else 0) else 0) := by
    intro M
    by_cases hP : P M
    · simp only [hP, ↓reduceIte, stR, Finset.sum_add_distrib]; ring
    · simp only [hP, ↓reduceIte, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_congr rfl (fun M _ => hsplit M)]
  simp only [Finset.sum_add_distrib]
  have hT1 :
      (∑ M ∈ S_out, if P M then (if (w, w) ∈ M then (if M.erase (w, w) = M₀ then 1 else 0) else 0) else 0) =
        if P (M₀ + {(w, w)}) then 1 else 0 := by
    have hmem_target : M₀ + {(w, w)} ∈ S_out := hsub (by simp [fwdImages])
    rw [Finset.sum_eq_single (M₀ + {(w, w)})]
    · have hww : (w, w) ∈ M₀ + {(w, w)} := Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
      have her : (M₀ + {(w, w)}).erase (w, w) = M₀ := by
        rw [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self _), Multiset.erase_singleton, add_zero]
      simp [hww, her]
    · intro M _ hne
      split_ifs with _ hmem heq
      · exfalso; apply hne
        rw [← heq, add_comm, Multiset.singleton_add, Multiset.cons_erase hmem]
      · rfl
      · rfl
      · rfl
    · intro habs; exact absurd hmem_target habs
  have hT2 :
      (∑ M ∈ S_out, ∑ a : Fin 3,
        if P M then (if (a, w) ∈ M then (M.count (a, t) + 1) * (if M.erase (a, w) + {(a, t)} = M₀ then 1 else 0) else 0) else 0) =
        ∑ a : Fin 3, if (a, t) ∈ M₀ ∧ P (M₀.erase (a, t) + {(a, w)}) then M₀.count (a, t) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    have hmem_target : M₀.erase (a, t) + {(a, w)} ∈ S_out :=
      hsub (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))))
    rw [Finset.sum_eq_single (M₀.erase (a, t) + {(a, w)})]
    · by_cases hat : (a, t) ∈ M₀
      · have hiff := (erase_add_singleton_eq_iff (M₀.erase (a, t) + {(a, w)}) M₀ (a, w) (a, t)).mpr ⟨hat, rfl⟩
        have hne : (a, t) ≠ (a, w) := fun h => htw (Prod.mk.inj h).2
        have hcnt : (M₀.erase (a, t) + {(a, w)}).count (a, t) + 1 = M₀.count (a, t) := by
          rw [Multiset.count_add, Multiset.count_singleton, if_neg hne, add_zero,
              Multiset.count_erase_self]
          have hpos : 0 < M₀.count (a, t) := Multiset.count_pos.mpr hat
          omega
        simp only [hat, true_and, hiff.1, hiff.2, hcnt, ↓reduceIte, mul_one]
      · have hnot : ¬ ((a, w) ∈ M₀.erase (a, t) + {(a, w)} ∧ (M₀.erase (a, t) + {(a, w)}).erase (a, w) + {(a, t)} = M₀) := by
          intro h; exact hat ((erase_add_singleton_eq_iff _ _ _ _).mp h).1
        simp only [hat, false_and, ↓reduceIte]
        by_cases hP : P (M₀.erase (a, t) + {(a, w)})
        · simp only [hP, ↓reduceIte]
          by_cases hmem : (a, w) ∈ M₀.erase (a, t) + {(a, w)}
          · have hne' : (M₀.erase (a, t) + {(a, w)}).erase (a, w) + {(a, t)} ≠ M₀ := fun heq => hnot ⟨hmem, heq⟩
            simp only [hmem, hne', ↓reduceIte, mul_zero]
          · simp only [hmem, ↓reduceIte]
        · simp only [hP, ↓reduceIte]
    · intro M _ hne
      split_ifs with _ hmem heq
      · exact absurd ((erase_add_singleton_eq_iff M M₀ (a, w) (a, t)).mp ⟨hmem, heq⟩).2 hne
      · simp
      · rfl
      · rfl
    · intro habs; exact absurd hmem_target habs
  have hT3 :
      (∑ M ∈ S_out, ∑ a : Fin 3,
        if P M then (if (w, a) ∈ M then (M.count (t, a) + 1) * (if M.erase (w, a) + {(t, a)} = M₀ then 1 else 0) else 0) else 0) =
        ∑ a : Fin 3, if (t, a) ∈ M₀ ∧ P (M₀.erase (t, a) + {(w, a)}) then M₀.count (t, a) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    have hmem_target : M₀.erase (t, a) + {(w, a)} ∈ S_out :=
      hsub (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
    rw [Finset.sum_eq_single (M₀.erase (t, a) + {(w, a)})]
    · by_cases hta : (t, a) ∈ M₀
      · have hiff := (erase_add_singleton_eq_iff (M₀.erase (t, a) + {(w, a)}) M₀ (w, a) (t, a)).mpr ⟨hta, rfl⟩
        have hne : (t, a) ≠ (w, a) := fun h => htw (Prod.mk.inj h).1
        have hcnt : (M₀.erase (t, a) + {(w, a)}).count (t, a) + 1 = M₀.count (t, a) := by
          rw [Multiset.count_add, Multiset.count_singleton, if_neg hne, add_zero,
              Multiset.count_erase_self]
          have hpos : 0 < M₀.count (t, a) := Multiset.count_pos.mpr hta
          omega
        simp only [hta, true_and, hiff.1, hiff.2, hcnt, ↓reduceIte, mul_one]
      · have hnot : ¬ ((w, a) ∈ M₀.erase (t, a) + {(w, a)} ∧ (M₀.erase (t, a) + {(w, a)}).erase (w, a) + {(t, a)} = M₀) := by
          intro h; exact hta ((erase_add_singleton_eq_iff _ _ _ _).mp h).1
        simp only [hta, false_and, ↓reduceIte]
        by_cases hP : P (M₀.erase (t, a) + {(w, a)})
        · simp only [hP, ↓reduceIte]
          by_cases hmem : (w, a) ∈ M₀.erase (t, a) + {(w, a)}
          · have hne' : (M₀.erase (t, a) + {(w, a)}).erase (w, a) + {(t, a)} ≠ M₀ := fun heq => hnot ⟨hmem, heq⟩
            simp only [hmem, hne', ↓reduceIte, mul_zero]
          · simp only [hmem, ↓reduceIte]
        · simp only [hP, ↓reduceIte]
    · intro M _ hne
      split_ifs with _ hmem heq
      · exact absurd ((erase_add_singleton_eq_iff M M₀ (w, a) (t, a)).mp ⟨hmem, heq⟩).2 hne
      · simp
      · rfl
      · rfl
    · intro habs; exact absurd hmem_target habs
  have hT4 :
      (∑ M ∈ S_out, ∑ a : Fin 3, ∑ d : Fin 3,
        if P M then
          (if (a, d) ∈ M then
            (M.erase (a, d) + {(a, t)} + {(t, d)}).count (a, t) *
              ((M.erase (a, d) + {(a, t)} + {(t, d)}).count (t, d) - if a = t ∧ d = t then 1 else 0) *
              (if M.erase (a, d) + {(a, t)} + {(t, d)} = M₀ then 1 else 0)
          else 0)
        else 0) =
        ∑ a : Fin 3, ∑ d : Fin 3,
          if (a, t) ∈ M₀ ∧ (t, d) ∈ M₀.erase (a, t) ∧ P ((M₀.erase (a, t)).erase (t, d) + {(a, d)}) then
            M₀.count (a, t) * (M₀.count (t, d) - if a = t ∧ d = t then 1 else 0)
          else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    have hmem_target : (M₀.erase (a, t)).erase (t, d) + {(a, d)} ∈ S_out :=
      hsub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, d), Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ d⟩, rfl⟩))
    rw [Finset.sum_eq_single ((M₀.erase (a, t)).erase (t, d) + {(a, d)})]
    · by_cases hcond : (a, t) ∈ M₀ ∧ (t, d) ∈ M₀.erase (a, t)
      · have hiff := (erase_add2_eq_iff ((M₀.erase (a, t)).erase (t, d) + {(a, d)}) M₀ (a, d) (a, t) (t, d)).mpr ⟨hcond.1, hcond.2, rfl⟩
        simp [hcond.1, hcond.2, hiff.1, hiff.2]
      · have hnot : ¬ ((a, d) ∈ (M₀.erase (a, t)).erase (t, d) + {(a, d)} ∧
            ((M₀.erase (a, t)).erase (t, d) + {(a, d)}).erase (a, d) + {(a, t)} + {(t, d)} = M₀) := by
          intro h
          have h' := (erase_add2_eq_iff _ _ _ _ _).mp h
          exact hcond ⟨h'.1, h'.2.1⟩
        have hcond_f : ¬ ((a, t) ∈ M₀ ∧ (t, d) ∈ M₀.erase (a, t) ∧ P ((M₀.erase (a, t)).erase (t, d) + {(a, d)})) :=
          fun h => hcond ⟨h.1, h.2.1⟩
        simp only [hcond_f, ↓reduceIte]
        by_cases hP : P ((M₀.erase (a, t)).erase (t, d) + {(a, d)})
        · simp only [hP, ↓reduceIte]
          by_cases hmem : (a, d) ∈ (M₀.erase (a, t)).erase (t, d) + {(a, d)}
          · have hne' : ((M₀.erase (a, t)).erase (t, d) + {(a, d)}).erase (a, d) + {(a, t)} + {(t, d)} ≠ M₀ :=
              fun heq => hnot ⟨hmem, heq⟩
            simp only [hmem, hne', ↓reduceIte, mul_zero]
          · simp only [hmem, ↓reduceIte]
        · simp only [hP, ↓reduceIte]
    · intro M _ hne
      by_cases hP : P M
      · simp only [hP, ↓reduceIte]
        by_cases hmem : (a, d) ∈ M
        · have hne' : M.erase (a, d) + {(a, t)} + {(t, d)} ≠ M₀ :=
            fun heq => hne ((erase_add2_eq_iff M M₀ (a, d) (a, t) (t, d)).mp ⟨hmem, heq⟩).2.2
          simp only [hmem, hne', ↓reduceIte, mul_zero]
        · simp only [hmem, ↓reduceIte]
      · simp only [hP, ↓reduceIte]
    · intro habs; exact absurd hmem_target habs
  rw [hT1, hT2, hT3, hT4]
  unfold forwardMass
  ring

lemma forwardMass_revM (t w : Fin 3) (P : S3 → Prop) [DecidablePred P]
    (hP : ∀ M, P (revM M) ↔ P M) (M₀ : S3) :
    forwardMass t w P (revM M₀) = forwardMass t w P M₀ := by
  unfold forwardMass
  have h1 : (if P (revM M₀ + {(w, w)}) then 1 else 0) = if P (M₀ + {(w, w)}) then 1 else 0 := by
    have heq : revM M₀ + {(w, w)} = revM (M₀ + {(w, w)}) := by rw [revM_add, revM_singleton]
    rw [heq]; by_cases h : P (M₀ + {(w, w)}) <;> simp [h, hP]
  have h2 :
      (∑ a : Fin 3, if (a, t) ∈ revM M₀ ∧ P ((revM M₀).erase (a, t) + {(a, w)}) then (revM M₀).count (a, t) else 0) =
      (∑ a : Fin 3, if (t, a) ∈ M₀ ∧ P (M₀.erase (t, a) + {(w, a)}) then M₀.count (t, a) else 0) := by
    apply Finset.sum_congr rfl; intro a _
    have heq : (revM M₀).erase (a, t) + {(a, w)} = revM (M₀.erase (t, a) + {(w, a)}) := by
      rw [revM_add, revM_erase, revM_singleton]
    simp only [heq, revM_mem, revM_count, hP]
  have h3 :
      (∑ a : Fin 3, if (t, a) ∈ revM M₀ ∧ P ((revM M₀).erase (t, a) + {(w, a)}) then (revM M₀).count (t, a) else 0) =
      (∑ a : Fin 3, if (a, t) ∈ M₀ ∧ P (M₀.erase (a, t) + {(a, w)}) then M₀.count (a, t) else 0) := by
    apply Finset.sum_congr rfl; intro a _
    have heq : (revM M₀).erase (t, a) + {(w, a)} = revM (M₀.erase (a, t) + {(a, w)}) := by
      rw [revM_add, revM_erase, revM_singleton]
    simp only [heq, revM_mem, revM_count, hP]
  have h4 :
      (∑ a : Fin 3, ∑ d : Fin 3,
        if (a, t) ∈ revM M₀ ∧ (t, d) ∈ (revM M₀).erase (a, t) ∧ P (((revM M₀).erase (a, t)).erase (t, d) + {(a, d)}) then
          (revM M₀).count (a, t) * ((revM M₀).count (t, d) - if a = t ∧ d = t then 1 else 0)
        else 0) =
      (∑ a : Fin 3, ∑ d : Fin 3,
        if (a, t) ∈ M₀ ∧ (t, d) ∈ M₀.erase (a, t) ∧ P ((M₀.erase (a, t)).erase (t, d) + {(a, d)}) then
          M₀.count (a, t) * (M₀.count (t, d) - if a = t ∧ d = t then 1 else 0)
        else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro a _
    have her : ((revM M₀).erase (a, t)).erase (t, d) + {(a, d)} = revM (((M₀.erase (d, t)).erase (t, a)) + {(d, a)}) := by
      rw [revM_add, revM_erase, revM_erase, revM_singleton, Multiset.erase_comm]
    have hmem_iff : ((a, t) ∈ revM M₀ ∧ (t, d) ∈ (revM M₀).erase (a, t)) ↔ ((d, t) ∈ M₀ ∧ (t, a) ∈ M₀.erase (d, t)) := by
      rw [revM_mem, revM_erase, revM_mem]
      rw [← Multiset.count_pos, ← Multiset.count_pos, ← Multiset.count_pos, ← Multiset.count_pos]
      by_cases h : (d, t) = (t, a)
      · rw [h]
      · rw [Multiset.count_erase_of_ne h, Multiset.count_erase_of_ne (Ne.symm h)]; exact and_comm
    rw [her, revM_count, revM_count]
    by_cases hcond : (d, t) ∈ M₀ ∧ (t, a) ∈ M₀.erase (d, t) ∧ P ((M₀.erase (d, t)).erase (t, a) + {(d, a)})
    · have hcond' : (a, t) ∈ revM M₀ ∧ (t, d) ∈ (revM M₀).erase (a, t) ∧
          P (revM ((M₀.erase (d, t)).erase (t, a) + {(d, a)})) :=
        ⟨(hmem_iff.mpr ⟨hcond.1, hcond.2.1⟩).1, (hmem_iff.mpr ⟨hcond.1, hcond.2.1⟩).2, (hP _).mpr hcond.2.2⟩
      rw [if_pos hcond', if_pos hcond]
      by_cases hdt : d = t ∧ a = t
      · have hat : a = t ∧ d = t := ⟨hdt.2, hdt.1⟩
        rw [if_pos hat, if_pos hdt, hdt.1, hdt.2]
      · have hat : ¬ (a = t ∧ d = t) := fun h => hdt ⟨h.2, h.1⟩
        rw [if_neg hat, if_neg hdt, Nat.sub_zero, Nat.sub_zero]
        ring
    · have hcond' : ¬ ((a, t) ∈ revM M₀ ∧ (t, d) ∈ (revM M₀).erase (a, t) ∧
          P (revM ((M₀.erase (d, t)).erase (t, a) + {(d, a)}))) := by
        rintro ⟨h1', h2', h3'⟩
        have h12 := hmem_iff.mp ⟨h1', h2'⟩
        exact hcond ⟨h12.1, h12.2, (hP _).mp h3'⟩
      rw [if_neg hcond', if_neg hcond]
  rw [h1, h2, h3, h4]
  ring

/-! ### Pointwise Transition Helpers for `predUC`, `predV`, `outMassUC`, `outMassV` -/

lemma gPlusU_erase_val (t : BST) {M : S3} (hM : smallM M) {p : Fin 3 × Fin 3}
    (hp : p ∈ M) (hp0 : p ≠ (0, 0)) :
    gPlusU t (M.erase p) =
      if 0 < M.count (0, 0) then t.get (toKey M - 8 ^ (3 * p.1.1 + p.2.1) - 1) else 0 := by
  unfold gPlusU
  have hmem0 : (0, 0) ∈ M.erase p ↔ 0 < M.count (0, 0) := by
    rw [← Multiset.count_pos, Multiset.count_erase_of_ne (Ne.symm hp0)]
  by_cases h0 : 0 < M.count (0, 0)
  · have hm : (0, 0) ∈ M.erase p := hmem0.mpr h0
    have hsm := smallM_erase (smallM_erase hM p) (0, 0)
    have h1 := toKey_erase M p hp
    have h2 := toKey_erase (M.erase p) (0, 0) hm
    simp only [hm, h0, ↓reduceIte, evalT, hsm]
    congr 1; dsimp only [Fin.val_zero] at h2; omega
  · have hm : (0, 0) ∉ M.erase p := mt hmem0.mp h0
    simp only [hm, h0, ↓reduceIte]

lemma gPlusU_erase_add_val (t : BST) {M : S3} (hM : smallM M) {p : Fin 3 × Fin 3} (q : Fin 3 × Fin 3)
    (hp : p ∈ M) (hq : M.count q < 7)
    (hp0 : p ≠ (0, 0) := by decide) (hq0 : q ≠ (0, 0) := by decide) (hpq : p ≠ q := by decide) :
    gPlusU t (M.erase p + {q}) =
      if 0 < M.count (0, 0) then t.get (toKey M - 8 ^ (3 * p.1.1 + p.2.1) - 1 + 8 ^ (3 * q.1.1 + q.2.1)) else 0 := by
  unfold gPlusU
  have hmem0 : (0, 0) ∈ M.erase p + {q} ↔ 0 < M.count (0, 0) := by
    rw [← Multiset.count_pos, Multiset.count_add, Multiset.count_erase_of_ne (Ne.symm hp0),
        Multiset.count_singleton, if_neg (Ne.symm hq0), add_zero]
  by_cases h0 : 0 < M.count (0, 0)
  · have hm : (0, 0) ∈ M.erase p + {q} := hmem0.mpr h0
    have hsm1 : smallM (M.erase p + {q}) := by
      apply smallM_add_singleton (smallM_erase hM p)
      rw [Multiset.count_erase_of_ne (Ne.symm hpq)]; exact hq
    have hsm2 := smallM_erase hsm1 (0, 0)
    have h1 := toKey_erase M p hp
    have h2 := toKey_add_singleton (M.erase p) q
    have h3 := toKey_erase (M.erase p + {q}) (0, 0) hm
    have h4 : 0 < (M.erase p).count (0, 0) := by rw [Multiset.count_erase_of_ne (Ne.symm hp0)]; exact h0
    have h5 := toKey_erase (M.erase p) (0, 0) (Multiset.count_pos.mp h4)
    simp only [hm, h0, ↓reduceIte, evalT, hsm2]
    congr 1; dsimp only [Fin.val_zero] at h3 h5; omega
  · have hm : (0, 0) ∉ M.erase p + {q} := mt hmem0.mp h0
    simp only [hm, h0, ↓reduceIte]

lemma gPlusU_erase_add2_val (t : BST) {M : S3} (hM : smallM M) {p : Fin 3 × Fin 3} (q r : Fin 3 × Fin 3)
    (hp : p ∈ M) (hq : M.count q < 7) (hr : M.count r < 7)
    (hp0 : p ≠ (0, 0) := by decide) (hq0 : q ≠ (0, 0) := by decide) (hr0 : r ≠ (0, 0) := by decide)
    (hpq : p ≠ q := by decide) (hpr : p ≠ r := by decide) (hqr : q ≠ r := by decide) :
    gPlusU t (M.erase p + {q} + {r}) =
      if 0 < M.count (0, 0) then
        t.get (toKey M - 8 ^ (3 * p.1.1 + p.2.1) - 1 + 8 ^ (3 * q.1.1 + q.2.1) + 8 ^ (3 * r.1.1 + r.2.1))
      else 0 := by
  unfold gPlusU
  have hmem0 : (0, 0) ∈ M.erase p + {q} + {r} ↔ 0 < M.count (0, 0) := by
    rw [← Multiset.count_pos, Multiset.count_add, Multiset.count_add, Multiset.count_erase_of_ne (Ne.symm hp0),
        Multiset.count_singleton, if_neg (Ne.symm hq0), Multiset.count_singleton, if_neg (Ne.symm hr0), add_zero, add_zero]
  by_cases h0 : 0 < M.count (0, 0)
  · have hm : (0, 0) ∈ M.erase p + {q} + {r} := hmem0.mpr h0
    have hsm1 : smallM (M.erase p + {q}) := by
      apply smallM_add_singleton (smallM_erase hM p)
      rw [Multiset.count_erase_of_ne (Ne.symm hpq)]; exact hq
    have hsm2 : smallM (M.erase p + {q} + {r}) := by
      apply smallM_add_singleton hsm1
      rw [Multiset.count_add, Multiset.count_erase_of_ne (Ne.symm hpr),
          Multiset.count_singleton, if_neg (Ne.symm hqr), add_zero]
      exact hr
    have hsm3 := smallM_erase hsm2 (0, 0)
    have h1 := toKey_erase M p hp
    have h2 := toKey_add_singleton (M.erase p) q
    have h3 := toKey_add_singleton (M.erase p + {q}) r
    have h4 := toKey_erase (M.erase p + {q} + {r}) (0, 0) hm
    have h5 : 0 < (M.erase p).count (0, 0) := by rw [Multiset.count_erase_of_ne (Ne.symm hp0)]; exact h0
    have h6 := toKey_erase (M.erase p) (0, 0) (Multiset.count_pos.mp h5)
    simp only [hm, h0, ↓reduceIte, evalT, hsm3]
    congr 1; dsimp only [Fin.val_zero] at h4 h6; omega
  · have hm : (0, 0) ∉ M.erase p + {q} + {r} := mt hmem0.mp h0
    simp only [hm, h0, ↓reduceIte]

lemma evalT_erase_add_val (t : BST) {M : S3} (hM : smallM M) {p : Fin 3 × Fin 3} (q : Fin 3 × Fin 3)
    (hp : p ∈ M) (hq : M.count q < 7) (hpq : p ≠ q := by decide) :
    evalT t (M.erase p + {q}) =
      t.get (toKey M - 8 ^ (3 * p.1.1 + p.2.1) + 8 ^ (3 * q.1.1 + q.2.1)) := by
  have hsm : smallM (M.erase p + {q}) := by
    apply smallM_add_singleton (smallM_erase hM p)
    rw [Multiset.count_erase_of_ne (Ne.symm hpq)]; exact hq
  have h1 := toKey_erase M p hp
  have h2 := toKey_add_singleton (M.erase p) q
  unfold evalT
  simp only [hsm, ↓reduceIte]
  congr 1; omega

lemma evalT_erase_add2_val (t : BST) {M : S3} (hM : smallM M) {p : Fin 3 × Fin 3} (q r : Fin 3 × Fin 3)
    (hp : p ∈ M) (hq : M.count q < 7) (hr : M.count r < 7)
    (hpq : p ≠ q := by decide) (hpr : p ≠ r := by decide) (hqr : q ≠ r := by decide) :
    evalT t (M.erase p + {q} + {r}) =
      t.get (toKey M - 8 ^ (3 * p.1.1 + p.2.1) + 8 ^ (3 * q.1.1 + q.2.1) + 8 ^ (3 * r.1.1 + r.2.1)) := by
  have hsm1 : smallM (M.erase p + {q}) := by
    apply smallM_add_singleton (smallM_erase hM p)
    rw [Multiset.count_erase_of_ne (Ne.symm hpq)]; exact hq
  have hsm2 : smallM (M.erase p + {q} + {r}) := by
    apply smallM_add_singleton hsm1
    rw [Multiset.count_add, Multiset.count_erase_of_ne (Ne.symm hpr),
        Multiset.count_singleton, if_neg (Ne.symm hqr), add_zero]
    exact hr
  have h1 := toKey_erase M p hp
  have h2 := toKey_add_singleton (M.erase p) q
  have h3 := toKey_add_singleton (M.erase p + {q}) r
  unfold evalT
  simp only [hsm2, ↓reduceIte]
  congr 1; omega

lemma ge_of_div_mod_ne_zero {k p : ℕ} (h : (k / p) % 8 ≠ 0) : p ≤ k := by
  by_contra hlt
  have hd : k / p = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_le hlt)
  rw [hd] at h; exact h rfl

lemma ge_of_div_ne_zero {k p : ℕ} (h : k / p ≠ 0) : p ≤ k := by
  by_contra hlt
  exact h (Nat.div_eq_of_lt (Nat.lt_of_not_le hlt))

lemma ge_of_div_mod_and_mod {k p : ℕ} (hp : 8 ∣ p) (h1 : (k / p) % 8 ≠ 0) (h0 : k % 8 ≠ 0) :
    p + 1 ≤ k := by
  have hge : p ≤ k := ge_of_div_mod_ne_zero h1
  rcases hp with ⟨m, rfl⟩
  have hne : k ≠ 8 * m := by intro he; rw [he, Nat.mul_mod_right] at h0; exact h0 rfl
  omega

lemma ge_of_div_and_mod {k p : ℕ} (hp : 8 ∣ p) (h1 : k / p ≠ 0) (h0 : k % 8 ≠ 0) :
    p + 1 ≤ k := by
  have hge : p ≤ k := ge_of_div_ne_zero h1
  rcases hp with ⟨m, rfl⟩
  have hne : k ≠ 8 * m := by intro he; rw [he, Nat.mul_mod_right] at h0; exact h0 rfl
  omega

lemma ge_of_two_digits {k p q : ℕ} (hp0 : 0 < p) (hpq : p * 8 ∣ q)
    (hp : (k / p) % 8 ≠ 0) (hq : (k / q) % 8 ≠ 0) : p + q ≤ k := by
  have h1 : q ≤ k := ge_of_div_mod_ne_zero hq
  have h2 : p ≤ k - q := by
    rcases hpq with ⟨m, rfl⟩
    by_contra hlt
    have hlt' : k - p * 8 * m < p := Nat.lt_of_not_le hlt
    have hk_eq : k = (k - p * 8 * m) + p * (8 * m) := by
      rw [← Nat.mul_assoc]; exact (Nat.sub_add_cancel h1).symm
    have hd : k / p = (k - p * 8 * m) / p + 8 * m := by
      conv_lhs => rw [hk_eq]
      rw [Nat.add_mul_div_left _ _ hp0]
    have hd0 : (k - p * 8 * m) / p = 0 := Nat.div_eq_of_lt hlt'
    rw [hd, hd0, zero_add, Nat.mul_mod_right] at hp
    exact hp rfl
  omega

lemma succ_digits {k : ℕ} (hk : k < 134217728) (huu : k % 8 < 7) :
    (k + 1) % 8 = k % 8 + 1 ∧
    ((k + 1) / 8) % 8 = (k / 8) % 8 ∧ ((k + 1) / 64) % 8 = (k / 64) % 8 ∧
    ((k + 1) / 512) % 8 = (k / 512) % 8 ∧ ((k + 1) / 4096) % 8 = (k / 4096) % 8 ∧
    ((k + 1) / 32768) % 8 = (k / 32768) % 8 ∧ ((k + 1) / 262144) % 8 = (k / 262144) % 8 ∧
    ((k + 1) / 2097152) % 8 = (k / 2097152) % 8 ∧ (k + 1) / 16777216 = k / 16777216 := by
  have h8 : k / 16777216 < 8 := by rw [Nat.div_lt_iff_lt_mul (by decide)]; exact hk
  have hp := pack9_digits (k % 8 + 1) ((k / 8) % 8) ((k / 64) % 8) ((k / 512) % 8)
    ((k / 4096) % 8) ((k / 32768) % 8) ((k / 262144) % 8) ((k / 2097152) % 8) (k / 16777216)
    (by omega) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h8
  dsimp only at hp
  have hrec := base8_reconstruct k hk
  have hkeq : k % 8 + 1 + 8 * ((k / 8) % 8) + 64 * ((k / 64) % 8) + 512 * ((k / 512) % 8) +
      4096 * ((k / 4096) % 8) + 32768 * ((k / 32768) % 8) + 262144 * ((k / 262144) % 8) +
      2097152 * ((k / 2097152) % 8) + 16777216 * (k / 16777216) = k + 1 := by linarith
  rw [hkeq] at hp
  exact hp.2

lemma nat_sub_sub_eq {k a b d : ℕ} (h : d = a + b) : k - a - b = k - d := by omega
lemma nat_sub_sub_add_sub {k a b c d : ℕ} (h1 : a + b ≤ k) (h2 : d + c = a + b) : k - a - b + c = k - d := by omega
lemma nat_sub_sub_add2_sub {k a b c e d : ℕ} (h1 : a + b ≤ k) (h2 : d + c + e = a + b) : k - a - b + c + e = k - d := by omega
lemma nat_sub_add_add {k a b d : ℕ} (h1 : a ≤ k) (h2 : a + d = b) : k - a + b = k + d := by omega
lemma nat_sub_add_sub {k a b d : ℕ} (h1 : a ≤ k) (h2 : d + b = a) : k - a + b = k - d := by omega
lemma nat_sub_add2_add {k a b c d : ℕ} (h1 : a ≤ k) (h2 : a + d = b + c) : k - a + b + c = k + d := by omega
lemma nat_sub_sub_add_add {k a b c d : ℕ} (h1 : a + b ≤ k) (h2 : a + b + d = c) : k - a - b + c = k + d := by omega

lemma sum5_mul_ite (b : Bool) (x a₁ a₂ a₃ a₄ a₅ : ℕ) :
    (if b = true then x * a₁ else 0) + (if b = true then x * a₂ else 0) +
    (if b = true then x * a₃ else 0) + (if b = true then x * a₄ else 0) +
    (if b = true then x * a₅ else 0) =
    if (x * (a₁ + a₂ + a₃ + a₄ + a₅) != 0 && b) = true then x * (a₁ + a₂ + a₃ + a₄ + a₅) else 0 := by
  cases b
  · simp
  · simp only [Bool.and_true, ↓reduceIte, bne_iff_ne, ne_eq]
    by_cases hz : x * (a₁ + a₂ + a₃ + a₄ + a₅) = 0
    · rw [if_neg (not_not.mpr hz)]
      calc _ = x * (a₁ + a₂ + a₃ + a₄ + a₅) := by ring
        _ = 0 := hz
    · rw [if_pos hz]; ring

lemma sum5_mul_ite_cc (b : Bool) (x a₁ a₂ a₃ a₄ a₅ : ℕ) :
    (if b = true then x * a₁ else 0) + (if b = true then x * a₂ else 0) +
    (if b = true then x * a₃ else 0) + (if b = true then x * a₄ else 0) +
    (if b = true then x * a₅ else 0) =
    if ((if (x == 0) = true then 0 else x * (a₁ + a₂ + a₃ + a₄ + a₅)) != 0 && b) = true then
      (if (x == 0) = true then 0 else x * (a₁ + a₂ + a₃ + a₄ + a₅))
    else 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hxb : (x == 0) = false := beq_false_of_ne hx
    simp only [hxb, Bool.false_eq_true, ↓reduceIte]
    exact sum5_mul_ite b x a₁ a₂ a₃ a₄ a₅

lemma keepCond_erase_add_iff (isLast : Bool) (lim : ℕ) (hlim : isLast = true → lim = 1) {M : S3} (hM : smallM M)
    {p : Fin 3 × Fin 3} (q : Fin 3 × Fin 3) (hp : p ∈ M) (hq : M.count q < 7) (hpq : p ≠ q := by decide) :
    keepCond isLast lim (M.erase p + {q}) ↔
      (if isLast then okFinal else okBound lim) (toKey M - 8 ^ (3 * p.1.1 + p.2.1) + 8 ^ (3 * q.1.1 + q.2.1)) = true := by
  have hsm : smallM (M.erase p + {q}) := by
    apply smallM_add_singleton (smallM_erase hM p)
    rw [Multiset.count_erase_of_ne (Ne.symm hpq)]; exact hq
  have h1 := toKey_erase M p hp
  have h2 := toKey_add_singleton (M.erase p) q
  rw [keepCond_iff_ok isLast lim hlim hsm]
  have hk : toKey (M.erase p + {q}) = toKey M - 8 ^ (3 * p.1.1 + p.2.1) + 8 ^ (3 * q.1.1 + q.2.1) := by omega
  cases isLast <;> simp [hk]

lemma keepCond_erase2_add_iff (isLast : Bool) (lim : ℕ) (hlim : isLast = true → lim = 1) {M : S3} (hM : smallM M)
    {p q : Fin 3 × Fin 3} (r : Fin 3 × Fin 3) (hp : p ∈ M) (hq : q ∈ M.erase p) (hr : M.count r < 7)
    (hpr : p ≠ r := by decide) (hqr : q ≠ r := by decide) :
    keepCond isLast lim ((M.erase p).erase q + {r}) ↔
      (if isLast then okFinal else okBound lim)
        (toKey M - 8 ^ (3 * p.1.1 + p.2.1) - 8 ^ (3 * q.1.1 + q.2.1) + 8 ^ (3 * r.1.1 + r.2.1)) = true := by
  have hsm : smallM ((M.erase p).erase q + {r}) := by
    apply smallM_add_singleton (smallM_erase (smallM_erase hM p) q)
    rw [Multiset.count_erase_of_ne (Ne.symm hqr), Multiset.count_erase_of_ne (Ne.symm hpr)]; exact hr
  have h1 := toKey_erase M p hp
  have h2 := toKey_erase (M.erase p) q hq
  have h3 := toKey_add_singleton ((M.erase p).erase q) r
  rw [keepCond_iff_ok isLast lim hlim hsm]
  have hk : toKey ((M.erase p).erase q + {r}) =
      toKey M - 8 ^ (3 * p.1.1 + p.2.1) - 8 ^ (3 * q.1.1 + q.2.1) + 8 ^ (3 * r.1.1 + r.2.1) := by omega
  cases isLast <;> simp [hk]

/-! ### Generic Step Soundness Theorems -/

lemma step_from_mass_conservation
    (t w : Fin 3) (htw : t ≠ w) (P : S3 → Prop) [DecidablePred P]
    (g : S3 → ℕ) (S_g : Finset S3) (hsupp_g : ∀ N, N ∉ S_g → g N = 0)
    (next : BST) (S_next : Finset S3) (hsupp_next : ∀ M, M ∉ S_next → evalT next M = 0)
    (hmatch : ∀ M ∈ S_next, (if P M then stR t w g M else 0) = evalT next M)
    (hmass : ∑ M ∈ S_next, evalT next M = ∑ M₀ ∈ S_g, g M₀ * forwardMass t w P M₀) :
    ∀ M : S3, evalT next M = if P M then stR t w g M else 0 := by
  let S_all : Finset S3 := S_next ∪ S_g.biUnion (fwdImages t w)
  have hsub_next : S_next ⊆ S_all := Finset.subset_union_left
  have hsum_all :
      (∑ M ∈ S_all, if P M then stR t w g M else 0) =
        ∑ M₀ ∈ S_g, g M₀ * forwardMass t w P M₀ := by
    have hlin : ∀ M ∈ S_all,
        (if P M then stR t w g M else 0) =
          ∑ M₀ ∈ S_g, g M₀ * (if P M then stR t w (fun N => if N = M₀ then 1 else 0) M else 0) := by
      intro M _
      rw [stR_linear t w g S_g hsupp_g M]
      by_cases hP : P M
      · simp [hP]
      · simp [hP]
    rw [Finset.sum_congr rfl hlin, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro M₀ hM₀
    rw [← Finset.mul_sum]
    have hsub : fwdImages t w M₀ ⊆ S_all :=
      (Finset.subset_biUnion_of_mem (fwdImages t w) hM₀).trans Finset.subset_union_right
    rw [sum_stR_delta t w htw P M₀ S_all hsub]
  have hsum_next : (∑ M ∈ S_next, if P M then stR t w g M else 0) = ∑ M ∈ S_next, evalT next M :=
    Finset.sum_congr rfl hmatch
  have hsdiff : (∑ M ∈ S_all \ S_next, if P M then stR t w g M else 0) = 0 := by
    have hsplit := Finset.sum_sdiff hsub_next (f := fun M => if P M then stR t w g M else 0)
    rw [hsum_next, hsum_all, hmass] at hsplit
    exact Nat.add_right_cancel (hsplit.trans (Nat.zero_add _).symm)
  intro M
  by_cases hM : M ∈ S_next
  · exact (hmatch M hM).symm
  · rw [hsupp_next M hM]
    symm
    by_cases hMall : M ∈ S_all
    · have hMsd : M ∈ S_all \ S_next := Finset.mem_sdiff.mpr ⟨hMall, hM⟩
      exact (Finset.sum_eq_zero_iff.mp hsdiff) M hMsd
    · have hnot_bi : M ∉ S_g.biUnion (fwdImages t w) := fun h => hMall (Finset.mem_union_right _ h)
      have hst0 : stR t w g M = 0 := by
        rw [stR_linear t w g S_g hsupp_g M]
        apply Finset.sum_eq_zero
        intro M₀ hM₀
        have hnot_img : M ∉ fwdImages t w M₀ := fun h =>
          hnot_bi (Finset.mem_biUnion.mpr ⟨M₀, hM₀, h⟩)
        rw [stR_delta_eq_zero_of_notMem t w M₀ M hnot_img, mul_zero]
      simp [hst0]

lemma fullKeys_lt {t : BST} {safe : ℕ → Bool}
    (hsafe_lt : ∀ k, safe k = true → k < 134217728)
    (hspec : ∀ p ∈ t.toList, safe p.1 = true) :
    ∀ q ∈ t.fullKeys, q < 134217728 := by
  intro q hq
  simp only [BST.fullKeys, BST.keys, Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_map] at hq
  rcases hq with ⟨p, hp, rfl⟩ | ⟨k, ⟨p, hp, rfl⟩, rfl⟩
  · exact hsafe_lt p.1 (hspec p hp)
  · exact revKey_lt (hsafe_lt p.1 (hspec p hp))

lemma evalT_supp_fullKeys (t : BST) {safe : ℕ → Bool}
    (_hsafe_lt : ∀ k, safe k = true → k < 134217728)
    (hcheck : (BST.checkSortedCanonMass safe false 0 false 0 t).1 = true) :
    ∀ M, M ∉ t.fullKeys.image KR → evalT t M = 0 := by
  have hspec := checkSortedCanonMass_spec safe t false 0 false 0 hcheck
  intro M hnot
  unfold evalT
  by_cases hM : smallM M
  · simp only [hM, ↓reduceIte]
    have hnotk : toKey M ∉ t.fullKeys := fun hk =>
      hnot (Finset.mem_image.mpr ⟨toKey M, hk, KR_toKey hM⟩)
    exact BST.get_eq_zero_of_notMem_fullKeys t (toKey_lt hM) hnotk hspec.2.2.1
  · simp [hM]

end A179967H0Cert
