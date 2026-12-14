import Conjectures.Oeis.A179967.Core
import Conjectures.Oeis.A179967.Reductions
import Conjectures.Oeis.A179967.BSTCert
import Conjectures.Oeis.A179967.N5H3CertChk

noncomputable section

namespace A179967H3Cert

open A179967BSTCore
open A179967BSTCert


theorem mass_conservation_eq
    (t : BST) {s : ℕ} (hsort : BST.checkSortedSum false 0 false 0 t = (true, s))
    (nextF : ℕ → ℕ) (hfin : ∃ S : Finset ℕ, ∀ k, k ∉ S → nextF k = 0)
    (hpred : ∀ k ∈ t.keys, t.get k = nextF k)
    (hmass : ∀ S : Finset ℕ, (∀ k, k ∉ S → nextF k = 0) → s = ∑ k ∈ S, nextF k) :
    ∀ k, t.get k = nextF k := by
  rcases BST.sorted_props hsort with ⟨hzero, hsum, _, _⟩
  rcases hfin with ⟨S0, hS0⟩
  let U : Finset ℕ := S0 ∪ t.keys
  have hU0 : ∀ k, k ∉ U → nextF k = 0 := fun k hk => hS0 k (fun hm => hk (Finset.mem_union_left _ hm))
  have hsumU := hmass U hU0
  have hsum_t : ∑ k ∈ t.keys, nextF k = s := by rw [← hsum]; exact Finset.sum_congr rfl (fun k hk => (hpred k hk).symm)
  have hsplit : ∑ k ∈ U, nextF k = ∑ k ∈ t.keys, nextF k + ∑ k ∈ U \ t.keys, nextF k := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset Finset.subset_union_right]
  have hrest_all : ∀ k ∈ U \ t.keys, nextF k = 0 := (Finset.sum_eq_zero_iff).mp (by omega)
  intro k
  by_cases hkt : k ∈ t.keys
  · exact hpred k hkt
  · rw [hzero k hkt]
    by_cases hkU : k ∈ U
    · exact (hrest_all k (Finset.mem_sdiff.mpr ⟨hkU, hkt⟩)).symm
    · exact (hU0 k hkU).symm

noncomputable def ofKey9 (k : ℕ) : Multiset (Fin 3 × Fin 3) :=
  Multiset.replicate (k % 8) (0, 0) + Multiset.replicate ((k / 8) % 8) (0, 1) +
  Multiset.replicate ((k / 64) % 8) (0, 2) + Multiset.replicate ((k / 512) % 8) (1, 0) +
  Multiset.replicate ((k / 4096) % 8) (1, 1) + Multiset.replicate ((k / 32768) % 8) (1, 2) +
  Multiset.replicate ((k / 262144) % 8) (2, 0) + Multiset.replicate ((k / 2097152) % 8) (2, 1) +
  Multiset.replicate ((k / 16777216) % 8) (2, 2)

noncomputable def pack9M (M : Multiset (Fin 3 × Fin 3)) : ℕ :=
  M.count (0, 0) + 8 * M.count (0, 1) + 64 * M.count (0, 2) +
  512 * M.count (1, 0) + 4096 * M.count (1, 1) + 32768 * M.count (1, 2) +
  262144 * M.count (2, 0) + 2097152 * M.count (2, 1) + 16777216 * M.count (2, 2)

theorem safeUC9_add_one {k : ℕ} (h : SafeUC9 k = true) : Safe9 (k + 1) = true := by
  unfold SafeUC9 at h; unfold Safe9 at h ⊢; simp only [Bool.and_eq_true, blt_iff] at h ⊢; omega

noncomputable def idx9 (p : Fin 3 × Fin 3) : ℕ := 3 * p.1.val + p.2.val

theorem idx9_lt (p : Fin 3 × Fin 3) : idx9 p < 9 := by
  rcases p with ⟨a, b⟩; unfold idx9; omega

theorem ofKey9_count (k : ℕ) (p : Fin 3 × Fin 3) : (ofKey9 k).count p = (k / 8 ^ idx9 p) % 8 := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [idx9, ofKey9, Multiset.count_replicate]

theorem add_pow8_div_mod (k i j : ℕ) (hi : (k / 8 ^ i) % 8 < 7) :
    ((k + 8 ^ i) / 8 ^ j) % 8 = (k / 8 ^ j) % 8 + if j = i then 1 else 0 := by
  have hpi : 0 < 8 ^ i := by positivity
  have hpj : 0 < 8 ^ j := by positivity
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · have hne : j ≠ i := Nat.ne_of_lt hlt
    simp only [hne, ↓reduceIte, Nat.add_zero]
    have hd : 8 ^ (j + 1) ∣ 8 ^ i := Nat.pow_dvd_pow 8 hlt
    rcases hd with ⟨c, hc⟩
    rw [hc, Nat.pow_succ, show 8 ^ j * 8 * c = (8 * c) * 8 ^ j by ring, Nat.add_mul_div_right _ _ hpj]
    omega
  · simp only [↓reduceIte]
    rw [show k + 8 ^ j = k + 1 * 8 ^ j by ring, Nat.add_mul_div_right _ _ hpj]; omega
  · have hne : j ≠ i := Nat.ne_of_gt hgt
    simp only [hne, ↓reduceIte, Nat.add_zero]
    have hd : 8 ^ (i + 1) ∣ 8 ^ j := Nat.pow_dvd_pow 8 hgt
    rcases hd with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by
      by_contra h0; have : m = 0 := by omega
      subst this; simp at hm
    have hq_mod : (k % 8 ^ j) % 8 ^ (i + 1) = k % 8 ^ (i + 1) := by
      rw [Nat.mod_mod_of_dvd k ⟨m, hm⟩]
    have hmod_lt : k % 8 ^ (i + 1) < 7 * 8 ^ i := by
      have h1 : k % 8 ^ (i + 1) = k % 8 ^ i + 8 ^ i * (k / 8 ^ i % 8) := by
        rw [Nat.pow_succ, Nat.mod_mul]
      have h2 := Nat.mod_lt k hpi
      have h3 : (k / 8 ^ i) % 8 ≤ 6 := by omega
      nlinarith
    have hdiv_lt : (k % 8 ^ j) / 8 ^ (i + 1) < m := by
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [Nat.mul_comm, ← hm]; exact Nat.mod_lt k hpj)
    have hrem_lt : k % 8 ^ j + 8 ^ i < 8 ^ j := by
      have hdecomp := Nat.div_add_mod (k % 8 ^ j) (8 ^ (i + 1))
      rw [hq_mod] at hdecomp
      have hmul : 8 ^ (i + 1) * ((k % 8 ^ j) / 8 ^ (i + 1)) ≤ 8 ^ (i + 1) * (m - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hsub : 8 ^ (i + 1) * (m - 1) + 8 ^ (i + 1) = 8 ^ j := by
        rw [show 8 ^ (i + 1) * (m - 1) + 8 ^ (i + 1) = 8 ^ (i + 1) * (m - 1 + 1) by ring, Nat.sub_add_cancel hm1, ← hm]
      have hpow1 : 8 ^ (i + 1) = 8 * 8 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hdiv_eq : (k + 8 ^ i) / 8 ^ j = k / 8 ^ j := by
      have h1 := Nat.div_add_mod k (8 ^ j)
      have h2 : k + 8 ^ i = (k % 8 ^ j + 8 ^ i) + (k / 8 ^ j) * 8 ^ j := by linarith
      rw [h2, Nat.add_mul_div_right _ _ hpj, Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
    rw [hdiv_eq]

theorem add_pow8_lt {q i : ℕ} (hq : q < 134217728) (hi : i < 9) (hd : (q / 8 ^ i) % 8 < 7) :
    q + 8 ^ i < 134217728 := by
  have h89 : (8 : ℕ) ^ 9 = 134217728 := by decide
  rw [← h89] at hq ⊢
  have hdvd : 8 ^ (i + 1) ∣ 8 ^ 9 := Nat.pow_dvd_pow 8 hi
  rcases hdvd with ⟨m, hm⟩
  have h1 : q % 8 ^ (i + 1) = q % 8 ^ i + 8 ^ i * ((q / 8 ^ i) % 8) := by rw [Nat.pow_succ, Nat.mod_mul]
  have h2 : q % 8 ^ i < 8 ^ i := Nat.mod_lt q (by positivity)
  have h3 : q % 8 ^ (i + 1) + 8 ^ i < 8 ^ (i + 1) := by
    have hs : 8 ^ (i + 1) = 8 ^ i * 8 := Nat.pow_succ 8 i
    have hle : (q / 8 ^ i) % 8 ≤ 6 := by omega
    have hmul : 8 ^ i * ((q / 8 ^ i) % 8) ≤ 8 ^ i * 6 := Nat.mul_le_mul_left _ hle
    omega
  have h4 := Nat.div_add_mod q (8 ^ (i + 1))
  have h5 : q / 8 ^ (i + 1) + 1 ≤ m := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [Nat.mul_comm, ← hm]; exact hq)
  have h6 : 8 ^ (i + 1) * (q / 8 ^ (i + 1) + 1) ≤ 8 ^ (i + 1) * m := Nat.mul_le_mul_left _ h5
  rw [Nat.mul_add, Nat.mul_one, ← hm] at h6
  omega

theorem ofKey9_add_digit {k : ℕ} {p : Fin 3 × Fin 3} (h : (k / 8 ^ idx9 p) % 8 < 7) :
    p ::ₘ ofKey9 k = ofKey9 (k + 8 ^ idx9 p) := by
  rw [Multiset.ext]; intro q
  rw [Multiset.count_cons, ofKey9_count, ofKey9_count, add_pow8_div_mod k (idx9 p) (idx9 q) h]
  by_cases hpq : q = p
  · subst hpq; simp [Nat.add_comm]
  · have hne : idx9 q ≠ idx9 p := by
      rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩; intro hi
      apply hpq; unfold idx9 at hi
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    simp [hpq, hne]

theorem pow8_le_of_digit_pos {k i : ℕ} (h : 0 < (k / 8 ^ i) % 8) : 8 ^ i ≤ k := by
  have hq : 1 ≤ k / 8 ^ i := Nat.pos_of_ne_zero (fun hz => by rw [hz] at h; exact absurd h (by decide))
  have hdm := Nat.div_add_mod k (8 ^ i)
  have hmul : 8 ^ i * 1 ≤ 8 ^ i * (k / 8 ^ i) := Nat.mul_le_mul_left _ hq
  omega

theorem ofKey9_sub_digit {k : ℕ} {p : Fin 3 × Fin 3} (h : 0 < (k / 8 ^ idx9 p) % 8) :
    (ofKey9 k).erase p = ofKey9 (k - 8 ^ idx9 p) := by
  have hk_ge : 8 ^ idx9 p ≤ k := pow8_le_of_digit_pos h
  have hsub_lt : ((k - 8 ^ idx9 p) / 8 ^ idx9 p) % 8 < 7 := by
    have h1 := Nat.add_mul_div_right (k - 8 ^ idx9 p) 1 (by positivity : 0 < 8 ^ idx9 p)
    rw [Nat.one_mul, Nat.sub_add_cancel hk_ge] at h1
    have hdiv : (k - 8 ^ idx9 p) / 8 ^ idx9 p = k / 8 ^ idx9 p - 1 := Nat.eq_sub_of_add_eq h1.symm
    rw [hdiv]; generalize k / 8 ^ idx9 p = a at h ⊢; omega
  have hadd := ofKey9_add_digit (k := k - 8 ^ idx9 p) (p := p) hsub_lt
  rw [Nat.sub_add_cancel hk_ge] at hadd
  rw [← hadd, Multiset.erase_cons_head]

theorem pack9M_ofKey9 {k : ℕ} (hk : k < 134217728) : pack9M (ofKey9 k) = k := by
  unfold pack9M
  simp only [ofKey9_count, idx9, Fin.val_zero, Fin.val_one, Fin.val_two]
  omega

theorem ofKey9_pack9M {M : Multiset (Fin 3 × Fin 3)} (h : ∀ p, M.count p < 8) :
    ofKey9 (pack9M M) = M := by
  have h00 := h (0, 0); have h01 := h (0, 1); have h02 := h (0, 2)
  have h10 := h (1, 0); have h11 := h (1, 1); have h12 := h (1, 2)
  have h20 := h (2, 0); have h21 := h (2, 1); have h22 := h (2, 2)
  rw [Multiset.ext]; rintro ⟨a, b⟩
  rw [ofKey9_count]; unfold idx9 pack9M
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

theorem pack9M_lt {M : Multiset (Fin 3 × Fin 3)} (h : ∀ p, M.count p < 8) : pack9M M < 134217728 := by
  have := h (0, 0); have := h (0, 1); have := h (0, 2); have := h (1, 0); have := h (1, 1)
  have := h (1, 2); have := h (2, 0); have := h (2, 1); have := h (2, 2); unfold pack9M; omega

theorem ofKey9_inj {k₁ k₂ : ℕ} (h1 : k₁ < 134217728) (h2 : k₂ < 134217728)
    (heq : ofKey9 k₁ = ofKey9 k₂) : k₁ = k₂ := by
  have := congrArg pack9M heq; rwa [pack9M_ofKey9 h1, pack9M_ofKey9 h2] at this

theorem ofKey9_count_lt8 (k : ℕ) (p : Fin 3 × Fin 3) : (ofKey9 k).count p < 8 := by
  rw [ofKey9_count]; exact Nat.mod_lt _ (by decide)

theorem card_filter_replicate {β : Type*} (P : β → Prop) [DecidablePred P]
    (n : ℕ) (x : β) : ((Multiset.replicate n x).filter P).card = if P x then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Multiset.replicate_succ, Multiset.filter_cons]; by_cases h : P x <;> simp [h, ih]

theorem countP1_ofKey9 (k : ℕ) :
    (ofKey9 k).countP (·.1 = (2 : Fin 3)) = (k / 262144) % 8 + (k / 2097152) % 8 + (k / 16777216) % 8 := by
  rw [Multiset.countP_eq_card_filter]; unfold ofKey9; simp [Multiset.filter_add, card_filter_replicate]

theorem countP2_ofKey9 (k : ℕ) :
    (ofKey9 k).countP (·.2 = (2 : Fin 3)) = (k / 64) % 8 + (k / 32768) % 8 + (k / 16777216) % 8 := by
  rw [Multiset.countP_eq_card_filter]; unfold ofKey9; simp [Multiset.filter_add, card_filter_replicate]

theorem okBound9_iff_countP (lim k : ℕ) :
    okBound9 lim k = true ↔
      (ofKey9 k).countP (·.1 = (2 : Fin 3)) ≤ lim ∧ (ofKey9 k).countP (·.2 = (2 : Fin 3)) ≤ lim := by
  unfold okBound9; rw [countP1_ofKey9, countP2_ofKey9]
  simp only [Bool.and_eq_true, Nat.ble_eq]

theorem okFinal9_iff_countP (k : ℕ) :
    okFinal9 k = true ↔
      (ofKey9 k).countP (·.1 = (2 : Fin 3)) ≤ 1 ∧ (ofKey9 k).countP (·.2 = (2 : Fin 3)) ≤ 1 ∧
        ((2 : Fin 3), (2 : Fin 3)) ∉ ofKey9 k := by
  unfold okFinal9
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, countP1_ofKey9, countP2_ofKey9,
    ← Multiset.count_eq_zero, ofKey9_count, idx9, Fin.val_two]
  norm_num only; omega

noncomputable def stepCTerms (k : ℕ) : List (ℕ × ℕ) :=
  let uu := k % 8; let uv := (k / 8) % 8; let uc := (k / 64) % 8
  let vu := (k / 512) % 8; let cu := (k / 262144) % 8
  let diag := uu * ((uu - 1) + uv + uc + vu + cu)
  [(k + 16777216, 1), (k + 63, uu), (k + 32256, vu), (k + 16515072, cu),
   (k + 262143, uu), (k + 2097144, uv), (k + 16777152, uc), (k - 1, diag),
   (k + 3576, vu * uv), (k + 32192, vu * uc), (k + 1835000, cu * uv), (k + 16515008, cu * uc)]

noncomputable def stepVTerms (k : ℕ) : List (ℕ × ℕ) :=
  let uc := (k / 64) % 8; let vc := (k / 32768) % 8
  let cu := (k / 262144) % 8; let cv := (k / 2097152) % 8; let cc := (k / 16777216) % 8
  let diag := cc * ((cc - 1) + cu + cv + uc + vc)
  [(k + 4096, 1), (k - 14680064, cc), (k - 56, uc), (k - 28672, vc),
   (k - 16744448, cc), (k - 261632, cu), (k - 2093056, cv), (k - 16777216, diag),
   (k - 262207, uc * cu), (k - 2097208, uc * cv), (k - 294400, vc * cu), (k - 2125824, vc * cv)]

noncomputable def evalTerms (L : List (ℕ × ℕ)) (q : ℕ) : ℕ :=
  (L.map (fun p => if p.1 = q then p.2 else 0)).sum

theorem ofKey9_rep {k : ℕ} {p1 p2 : Fin 3 × Fin 3}
    (h1 : 0 < (k / 8 ^ idx9 p1) % 8) (h2 : (k / 8 ^ idx9 p2) % 8 < 7) :
    p2 ::ₘ (ofKey9 k).erase p1 = ofKey9 (k - 8 ^ idx9 p1 + 8 ^ idx9 p2) := by
  rw [ofKey9_sub_digit h1]
  apply ofKey9_add_digit
  have hk_ge : 8 ^ idx9 p1 ≤ k := pow8_le_of_digit_pos h1
  have hsub := add_pow8_div_mod (k - 8 ^ idx9 p1) (idx9 p1) (idx9 p2) (by
    have ha := Nat.add_mul_div_right (k - 8 ^ idx9 p1) 1 (by positivity : 0 < 8 ^ idx9 p1)
    rw [Nat.one_mul, Nat.sub_add_cancel hk_ge] at ha
    have hdiv : (k - 8 ^ idx9 p1) / 8 ^ idx9 p1 = k / 8 ^ idx9 p1 - 1 := Nat.eq_sub_of_add_eq ha.symm
    rw [hdiv]; generalize k / 8 ^ idx9 p1 = a at h1 ⊢; omega)
  rw [Nat.sub_add_cancel hk_ge] at hsub
  omega

theorem ofKey9_mrg_ne {k : ℕ} {p1 p2 p3 : Fin 3 × Fin 3} (hne : p1 ≠ p2)
    (h1 : 0 < (k / 8 ^ idx9 p1) % 8) (h2 : 0 < (k / 8 ^ idx9 p2) % 8) (h3 : (k / 8 ^ idx9 p3) % 8 < 7) :
    p3 ::ₘ ((ofKey9 k).erase p1).erase p2 = ofKey9 (k - 8 ^ idx9 p1 - 8 ^ idx9 p2 + 8 ^ idx9 p3) := by
  have hk1 : (ofKey9 k).erase p1 = ofKey9 (k - 8 ^ idx9 p1) := ofKey9_sub_digit h1
  rw [hk1]
  have hp2' : 0 < ((k - 8 ^ idx9 p1) / 8 ^ idx9 p2) % 8 := by
    have hcnt := congrArg (Multiset.count p2) hk1
    rw [Multiset.count_erase_of_ne (Ne.symm hne), ofKey9_count, ofKey9_count] at hcnt
    omega
  have hp3' : ((k - 8 ^ idx9 p1) / 8 ^ idx9 p3) % 8 < 7 := by
    have hcnt := congrArg (Multiset.count p3) hk1
    rw [ofKey9_count] at hcnt
    have hle := Multiset.count_le_of_le p3 (Multiset.erase_le p1 (ofKey9 k))
    rw [ofKey9_count] at hle; omega
  exact ofKey9_rep hp2' hp3'

theorem safe9_lt {k : ℕ} (hk : Safe9 k = true) : k < 134217728 := by
  unfold Safe9 at hk; simp only [Bool.and_eq_true, blt_iff] at hk; exact hk.1.1.1.1.1.1.1.1.1

theorem safe9_lt_117m {k : ℕ} (hk : Safe9 k = true) : k < 117440512 := by
  unfold Safe9 at hk; simp only [Bool.and_eq_true, blt_iff] at hk
  have h8 : k / 16777216 < 7 := hk.2
  omega

theorem safe9_digit_lt {k : ℕ} (hk : Safe9 k = true) (p : Fin 3 × Fin 3) :
    (k / 8 ^ idx9 p) % 8 < 7 := by
  unfold Safe9 at hk; simp only [Bool.and_eq_true, blt_iff] at hk
  rcases hk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp only [idx9] <;> norm_num only
  · rw [Nat.div_one]; exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · rw [Nat.mod_eq_of_lt (lt_trans h8 (by decide : 7 < 8))]; exact h8

theorem nat_sub_sub_eq {k a b : ℕ} (h1 : a ≤ k) (h2 : b ≤ a) : k - (a - b) = k - a + b := by omega

theorem pow8_add_le_of_digits_pos {k : ℕ} {p1 p2 : Fin 3 × Fin 3} (hne : p1 ≠ p2)
    (h1 : 0 < (k / 8 ^ idx9 p1) % 8) (h2 : 0 < (k / 8 ^ idx9 p2) % 8) :
    8 ^ idx9 p1 + 8 ^ idx9 p2 ≤ k := by
  have hle1 := pow8_le_of_digit_pos h1
  have hsub := ofKey9_sub_digit (k := k) (p := p1) h1
  have hc2 := congrArg (Multiset.count p2) hsub
  rw [Multiset.count_erase_of_ne (Ne.symm hne), ofKey9_count, ofKey9_count] at hc2
  have hle2 := pow8_le_of_digit_pos (show 0 < ((k - 8 ^ idx9 p1) / 8 ^ idx9 p2) % 8 by omega)
  omega

theorem stepCTerms_lt {k : ℕ} (hk : Safe9 k = true) :
    ∀ p ∈ stepCTerms k, 0 < p.2 → p.1 < 134217728 := by
  have hlt := safe9_lt_117m hk
  unfold stepCTerms; intro p hp _; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

theorem stepVTerms_lt {k : ℕ} (hk : Safe9 k = true) :
    ∀ p ∈ stepVTerms k, 0 < p.2 → p.1 < 134217728 := by
  have hlt := safe9_lt_117m hk
  unfold stepVTerms; intro p hp _; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

theorem sum_ite_unique (S : Finset ℕ) (g : ℕ → ℕ) (hg0 : ∀ k, k ∉ S → g k = 0)
    (c f : ℕ → ℕ) (q : ℕ) (cond : Prop) [Decidable cond] (inv mult : ℕ)
    (huniq : ∀ k ∈ S, 0 < c k → (f k = q ↔ cond ∧ k = inv))
    (hmult : cond → inv ∈ S → c inv = mult)
    (hzero : ¬ cond → ∀ k ∈ S, f k = q → c k = 0) :
    (∑ k ∈ S, g k * (if f k = q then c k else 0)) = if cond then g inv * mult else 0 := by
  by_cases hc : cond
  · simp only [hc, ↓reduceIte]
    by_cases hm : inv ∈ S
    · rw [Finset.sum_eq_single inv]
      · by_cases hci : c inv = 0
        · rw [hci, ← hmult hc hm, hci]; simp
        · simp [(huniq inv hm (Nat.pos_of_ne_zero hci)).mpr ⟨hc, rfl⟩, hmult hc hm]
      · intro k hk hne; by_cases hck : c k = 0
        · simp [hck]
        · simp [show f k ≠ q from fun hf => hne ((huniq k hk (Nat.pos_of_ne_zero hck)).mp hf).2]
      · intro habs; exact False.elim (habs hm)
    · rw [hg0 inv hm, Nat.zero_mul]
      exact Finset.sum_eq_zero fun k hk => by
        by_cases hck : c k = 0
        · simp [hck]
        · simp [show f k ≠ q from fun hf => hm (((huniq k hk (Nat.pos_of_ne_zero hck)).mp hf).2 ▸ hk)]
  · simp only [hc, ↓reduceIte]
    exact Finset.sum_eq_zero fun k hk => by split_ifs with hf <;> [rw [hzero hc k hk hf, Nat.mul_zero]; rfl]

theorem sum_evalTerms_eq (L : List (ℕ × ℕ)) (ok : ℕ → Bool) (S : Finset ℕ)
    (hsub : ∀ p ∈ L, 0 < p.2 → ok p.1 = true → p.1 ∈ S) :
    (∑ q ∈ S, if ok q = true then evalTerms L q else 0) =
      (L.map (fun p => if ok p.1 = true then p.2 else 0)).sum := by
  induction L with
  | nil => simp [evalTerms]
  | cons p rest ih =>
    have hsplit : (∑ q ∈ S, if ok q = true then evalTerms (p :: rest) q else 0) =
        (∑ q ∈ S, if ok q = true then (if p.1 = q then p.2 else 0) else 0) +
        (∑ q ∈ S, if ok q = true then evalTerms rest q else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by unfold evalTerms; simp only [List.map_cons, List.sum_cons]; split_ifs <;> rfl
    rw [hsplit, ih (fun x hx => hsub x (List.mem_cons_of_mem p hx)), List.map_cons, List.sum_cons]; congr 1
    by_cases hp2 : p.2 = 0
    · simp [hp2]
    · by_cases hok : ok p.1 = true
      · have hpS := hsub p List.mem_cons_self (Nat.pos_of_ne_zero hp2) hok
        have hr : (∑ q ∈ S, if ok q = true then (if p.1 = q then p.2 else 0) else 0) =
            ∑ q ∈ S, if q = p.1 then p.2 else 0 :=
          Finset.sum_congr rfl fun q _ => by
            by_cases hqp : q = p.1
            · subst hqp; simp [hok]
            · simp [hqp, Ne.symm hqp]
        rw [hr, Finset.sum_ite_eq']; simp [hpS, hok]
      · simp only [hok]
        exact Finset.sum_eq_zero fun q _ => by
          by_cases hqp : p.1 = q
          · subst hqp; simp [hok]
          · simp [hqp]

theorem sum_ite_add (S : Finset ℕ) (g : ℕ → ℕ)
    (hS : ∀ k ∈ S, Safe9 k = true) (hg0 : ∀ k, k ∉ S → g k = 0)
    (p : Fin 3 × Fin 3) (q : ℕ) (hq : q < 134217728) :
    (∑ k ∈ S, g k * (if k + 8 ^ idx9 p = q then 1 else 0)) =
      if (q / 8 ^ idx9 p) % 8 != 0 then g (q - 8 ^ idx9 p) else 0 := by
  simpa [Nat.mul_one] using sum_ite_unique S g hg0 (fun _ => 1) (· + 8 ^ idx9 p) q
    (((q / 8 ^ idx9 p) % 8 != 0) = true) (q - 8 ^ idx9 p) 1
    (fun k hk _ => by
      have hlt := safe9_digit_lt (hS k hk) p
      constructor
      · intro heq
        have hcnt := congrArg (Multiset.count p) (ofKey9_add_digit (k := k) (p := p) hlt)
        rw [heq, Multiset.count_cons_self, ofKey9_count, ofKey9_count] at hcnt
        simp only [bne_iff_ne, ne_eq]; omega
      · rintro ⟨hc, rfl⟩; simp only [bne_iff_ne, ne_eq] at hc
        have := pow8_le_of_digit_pos (Nat.pos_of_ne_zero hc); omega)
    (fun _ _ => rfl)
    (fun hc k hk heq => by
      have hlt := safe9_digit_lt (hS k hk) p
      have hcnt := congrArg (Multiset.count p) (ofKey9_add_digit (k := k) (p := p) hlt)
      rw [heq, Multiset.count_cons_self, ofKey9_count, ofKey9_count] at hcnt
      simp only [bne_iff_ne, ne_eq, not_not] at hc; omega)

theorem sum_ite_rep (S : Finset ℕ) (g : ℕ → ℕ)
    (hS : ∀ k ∈ S, Safe9 k = true) (hg0 : ∀ k, k ∉ S → g k = 0)
    (p1 p2 : Fin 3 × Fin 3) (hne : p1 ≠ p2) (q : ℕ) (hq : q < 134217728) :
    (∑ k ∈ S, g k * (if k - 8 ^ idx9 p1 + 8 ^ idx9 p2 = q then (k / 8 ^ idx9 p1) % 8 else 0)) =
      if (q / 8 ^ idx9 p2) % 8 != 0 && Nat.blt ((q / 8 ^ idx9 p1) % 8) 7 then
        g (q - 8 ^ idx9 p2 + 8 ^ idx9 p1) * ((q / 8 ^ idx9 p1) % 8 + 1) else 0 := by
  have hdir : ∀ k ∈ S, 0 < (k / 8 ^ idx9 p1) % 8 → k - 8 ^ idx9 p1 + 8 ^ idx9 p2 = q →
      ((q / 8 ^ idx9 p2) % 8 != 0 && Nat.blt ((q / 8 ^ idx9 p1) % 8) 7) = true ∧
        k = q - 8 ^ idx9 p2 + 8 ^ idx9 p1 := fun k hk hpos heq => by
    have hlt1 := safe9_digit_lt (hS k hk) p1; have hlt2 := safe9_digit_lt (hS k hk) p2
    have hrep := ofKey9_rep (k := k) (p1 := p1) (p2 := p2) hpos hlt2
    rw [heq] at hrep
    have hc1 := congrArg (Multiset.count p1) hrep
    rw [Multiset.count_cons_of_ne hne, Multiset.count_erase_self, ofKey9_count, ofKey9_count] at hc1
    have hc2 := congrArg (Multiset.count p2) hrep
    rw [Multiset.count_cons_self, Multiset.count_erase_of_ne (Ne.symm hne), ofKey9_count, ofKey9_count] at hc2
    have hle1 := pow8_le_of_digit_pos hpos
    have hle2 := pow8_le_of_digit_pos (show 0 < (q / 8 ^ idx9 p2) % 8 by omega)
    refine ⟨by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, blt_iff]; omega, by omega⟩
  exact sum_ite_unique S g hg0 (fun k => (k / 8 ^ idx9 p1) % 8) (fun k => k - 8 ^ idx9 p1 + 8 ^ idx9 p2) q _
    (q - 8 ^ idx9 p2 + 8 ^ idx9 p1) ((q / 8 ^ idx9 p1) % 8 + 1)
    (fun k hk hpos => ⟨hdir k hk hpos, fun ⟨hc, hkeq⟩ => by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, blt_iff] at hc
      have hle2 := pow8_le_of_digit_pos (Nat.pos_of_ne_zero hc.1)
      have hle1 := pow8_le_of_digit_pos hpos; omega⟩)
    (fun hc _ => by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, blt_iff] at hc
      have hrep := ofKey9_rep (k := q) (p1 := p2) (p2 := p1) (Nat.pos_of_ne_zero hc.1) hc.2
      have hc1 := congrArg (Multiset.count p1) hrep
      rw [Multiset.count_cons_self, Multiset.count_erase_of_ne hne, ofKey9_count, ofKey9_count] at hc1
      omega)
    (fun hc k hk heq => by
      by_contra hnz; exact hc (hdir k hk (Nat.pos_of_ne_zero hnz) heq).1)

theorem sum_ite_rep_up (S : Finset ℕ) (g : ℕ → ℕ)
    (hS : ∀ k ∈ S, Safe9 k = true) (hg0 : ∀ k, k ∉ S → g k = 0)
    (p1 p2 : Fin 3 × Fin 3) (hlt : idx9 p1 < idx9 p2) (q : ℕ) (hq : q < 134217728) :
    (∑ k ∈ S, g k * (if k + (8 ^ idx9 p2 - 8 ^ idx9 p1) = q then (k / 8 ^ idx9 p1) % 8 else 0)) =
      if (q / 8 ^ idx9 p2) % 8 != 0 && Nat.blt ((q / 8 ^ idx9 p1) % 8) 7 then
        g (q - (8 ^ idx9 p2 - 8 ^ idx9 p1)) * ((q / 8 ^ idx9 p1) % 8 + 1) else 0 := by
  have hne : p1 ≠ p2 := fun h => by rw [h] at hlt; omega
  have hpw : 8 ^ idx9 p1 ≤ 8 ^ idx9 p2 := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hlt)
  have hcongr : (∑ k ∈ S, g k * (if k + (8 ^ idx9 p2 - 8 ^ idx9 p1) = q then (k / 8 ^ idx9 p1) % 8 else 0)) =
      ∑ k ∈ S, g k * (if k - 8 ^ idx9 p1 + 8 ^ idx9 p2 = q then (k / 8 ^ idx9 p1) % 8 else 0) :=
    Finset.sum_congr rfl fun k _ => by
      by_cases h0 : (k / 8 ^ idx9 p1) % 8 = 0
      · simp [h0]
      · have hle := pow8_le_of_digit_pos (Nat.pos_of_ne_zero h0)
        rw [show k + (8 ^ idx9 p2 - 8 ^ idx9 p1) = k - 8 ^ idx9 p1 + 8 ^ idx9 p2 by omega]
  rw [hcongr, sum_ite_rep S g hS hg0 p1 p2 hne q hq]
  split_ifs with hc
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, blt_iff] at hc
    have hle2 := pow8_le_of_digit_pos (Nat.pos_of_ne_zero hc.1)
    rw [← nat_sub_sub_eq hle2 hpw]
  · rfl

theorem sum_ite_rep_dn (S : Finset ℕ) (g : ℕ → ℕ)
    (hS : ∀ k ∈ S, Safe9 k = true) (hg0 : ∀ k, k ∉ S → g k = 0)
    (p1 p2 : Fin 3 × Fin 3) (hlt : idx9 p2 < idx9 p1) (q : ℕ) (hq : q < 134217728) :
    (∑ k ∈ S, g k * (if k - (8 ^ idx9 p1 - 8 ^ idx9 p2) = q then (k / 8 ^ idx9 p1) % 8 else 0)) =
      if (q / 8 ^ idx9 p2) % 8 != 0 && Nat.blt ((q / 8 ^ idx9 p1) % 8) 7 then
        g (q + (8 ^ idx9 p1 - 8 ^ idx9 p2)) * ((q / 8 ^ idx9 p1) % 8 + 1) else 0 := by
  have hne : p1 ≠ p2 := fun h => by rw [h] at hlt; omega
  have hpw : 8 ^ idx9 p2 ≤ 8 ^ idx9 p1 := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hlt)
  have hcongr : (∑ k ∈ S, g k * (if k - (8 ^ idx9 p1 - 8 ^ idx9 p2) = q then (k / 8 ^ idx9 p1) % 8 else 0)) =
      ∑ k ∈ S, g k * (if k - 8 ^ idx9 p1 + 8 ^ idx9 p2 = q then (k / 8 ^ idx9 p1) % 8 else 0) :=
    Finset.sum_congr rfl fun k _ => by
      by_cases h0 : (k / 8 ^ idx9 p1) % 8 = 0
      · simp [h0]
      · have hle := pow8_le_of_digit_pos (Nat.pos_of_ne_zero h0)
        rw [nat_sub_sub_eq hle hpw]
  rw [hcongr, sum_ite_rep S g hS hg0 p1 p2 hne q hq]
  split_ifs with hc
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, blt_iff] at hc
    have hle2 := pow8_le_of_digit_pos (Nat.pos_of_ne_zero hc.1)
    rw [show q - 8 ^ idx9 p2 + 8 ^ idx9 p1 = q + (8 ^ idx9 p1 - 8 ^ idx9 p2) by omega]
  · rfl

theorem sum_ite_mrg (S : Finset ℕ) (g : ℕ → ℕ)
    (hS : ∀ k ∈ S, Safe9 k = true) (hg0 : ∀ k, k ∉ S → g k = 0)
    (p1 p2 p3 : Fin 3 × Fin 3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) (q : ℕ) (hq : q < 134217728) :
    (∑ k ∈ S, g k * (if k - 8 ^ idx9 p1 - 8 ^ idx9 p2 + 8 ^ idx9 p3 = q then
        (k / 8 ^ idx9 p1) % 8 * ((k / 8 ^ idx9 p2) % 8) else 0)) =
      if (q / 8 ^ idx9 p3) % 8 != 0 && Nat.blt ((q / 8 ^ idx9 p1) % 8) 7 && Nat.blt ((q / 8 ^ idx9 p2) % 8) 7 then
        g (q - 8 ^ idx9 p3 + 8 ^ idx9 p1 + 8 ^ idx9 p2) * (((q / 8 ^ idx9 p1) % 8 + 1) * ((q / 8 ^ idx9 p2) % 8 + 1)) else 0 := by
  have hdir : ∀ k ∈ S, 0 < (k / 8 ^ idx9 p1) % 8 → 0 < (k / 8 ^ idx9 p2) % 8 →
      k - 8 ^ idx9 p1 - 8 ^ idx9 p2 + 8 ^ idx9 p3 = q →
      ((q / 8 ^ idx9 p3) % 8 != 0 && Nat.blt ((q / 8 ^ idx9 p1) % 8) 7 && Nat.blt ((q / 8 ^ idx9 p2) % 8) 7) = true ∧
        k = q - 8 ^ idx9 p3 + 8 ^ idx9 p1 + 8 ^ idx9 p2 := fun k hk hp1 hp2 heq => by
    have hlt1 := safe9_digit_lt (hS k hk) p1; have hlt2 := safe9_digit_lt (hS k hk) p2
    have hlt3 := safe9_digit_lt (hS k hk) p3
    have hmrg := ofKey9_mrg_ne (k := k) h12 hp1 hp2 hlt3
    rw [heq] at hmrg
    have hc1 := congrArg (Multiset.count p1) hmrg
    rw [Multiset.count_cons_of_ne h13, Multiset.count_erase_of_ne h12, Multiset.count_erase_self, ofKey9_count, ofKey9_count] at hc1
    have hc2 := congrArg (Multiset.count p2) hmrg
    rw [Multiset.count_cons_of_ne h23, Multiset.count_erase_self, Multiset.count_erase_of_ne (Ne.symm h12), ofKey9_count, ofKey9_count] at hc2
    have hc3 := congrArg (Multiset.count p3) hmrg
    rw [Multiset.count_cons_self, Multiset.count_erase_of_ne (Ne.symm h23), Multiset.count_erase_of_ne (Ne.symm h13), ofKey9_count, ofKey9_count] at hc3
    have hle12 := pow8_add_le_of_digits_pos h12 hp1 hp2
    have hle3 := pow8_le_of_digit_pos (show 0 < (q / 8 ^ idx9 p3) % 8 by omega)
    refine ⟨by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, blt_iff]; omega, by omega⟩
  exact sum_ite_unique S g hg0 (fun k => (k / 8 ^ idx9 p1) % 8 * ((k / 8 ^ idx9 p2) % 8))
    (fun k => k - 8 ^ idx9 p1 - 8 ^ idx9 p2 + 8 ^ idx9 p3) q _
    (q - 8 ^ idx9 p3 + 8 ^ idx9 p1 + 8 ^ idx9 p2) (((q / 8 ^ idx9 p1) % 8 + 1) * ((q / 8 ^ idx9 p2) % 8 + 1))
    (fun k hk hpos => ⟨hdir k hk (Nat.pos_of_mul_pos_right hpos) (Nat.pos_of_mul_pos_left hpos), fun ⟨hc, hkeq⟩ => by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, blt_iff] at hc
      have hle12 := pow8_add_le_of_digits_pos h12 (Nat.pos_of_mul_pos_right hpos) (Nat.pos_of_mul_pos_left hpos)
      have hle3 := pow8_le_of_digit_pos (Nat.pos_of_ne_zero hc.1.1); omega⟩)
    (fun hc _ => by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, blt_iff] at hc
      have hrep1 := ofKey9_rep (k := q) (p1 := p3) (p2 := p1) (Nat.pos_of_ne_zero hc.1.1) hc.1.2
      have hlt2' : ((q - 8 ^ idx9 p3 + 8 ^ idx9 p1) / 8 ^ idx9 p2) % 8 < 7 := by
        have hc2 := congrArg (Multiset.count p2) hrep1
        rw [Multiset.count_cons_of_ne (Ne.symm h12), Multiset.count_erase_of_ne h23, ofKey9_count, ofKey9_count] at hc2
        omega
      have hadd2 := ofKey9_add_digit (k := q - 8 ^ idx9 p3 + 8 ^ idx9 p1) (p := p2) hlt2'
      rw [← hrep1] at hadd2
      have hc1 := congrArg (Multiset.count p1) hadd2
      rw [Multiset.count_cons_of_ne h12, Multiset.count_cons_self, Multiset.count_erase_of_ne h13, ofKey9_count, ofKey9_count] at hc1
      have hc2 := congrArg (Multiset.count p2) hadd2
      rw [Multiset.count_cons_self, Multiset.count_cons_of_ne (Ne.symm h12), Multiset.count_erase_of_ne h23, ofKey9_count, ofKey9_count] at hc2
      rw [← hc1, ← hc2])
    (fun hc k hk heq => by
      by_contra hnz; have hp := Nat.pos_of_ne_zero hnz
      exact hc (hdir k hk (Nat.pos_of_mul_pos_right hp) (Nat.pos_of_mul_pos_left hp) heq).1)

theorem sum_ite_mrg_up (S : Finset ℕ) (g : ℕ → ℕ)
    (hS : ∀ k ∈ S, Safe9 k = true) (hg0 : ∀ k, k ∉ S → g k = 0)
    (p1 p2 p3 : Fin 3 × Fin 3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hge : 8 ^ idx9 p1 + 8 ^ idx9 p2 ≤ 8 ^ idx9 p3) (q : ℕ) (hq : q < 134217728) :
    (∑ k ∈ S, g k * (if k + (8 ^ idx9 p3 - 8 ^ idx9 p1 - 8 ^ idx9 p2) = q then
        (k / 8 ^ idx9 p1) % 8 * ((k / 8 ^ idx9 p2) % 8) else 0)) =
      if (q / 8 ^ idx9 p3) % 8 != 0 && Nat.blt ((q / 8 ^ idx9 p1) % 8) 7 && Nat.blt ((q / 8 ^ idx9 p2) % 8) 7 then
        g (q - (8 ^ idx9 p3 - 8 ^ idx9 p1 - 8 ^ idx9 p2)) * (((q / 8 ^ idx9 p1) % 8 + 1) * ((q / 8 ^ idx9 p2) % 8 + 1)) else 0 := by
  have hcongr : (∑ k ∈ S, g k * (if k + (8 ^ idx9 p3 - 8 ^ idx9 p1 - 8 ^ idx9 p2) = q then
        (k / 8 ^ idx9 p1) % 8 * ((k / 8 ^ idx9 p2) % 8) else 0)) =
      ∑ k ∈ S, g k * (if k - 8 ^ idx9 p1 - 8 ^ idx9 p2 + 8 ^ idx9 p3 = q then
        (k / 8 ^ idx9 p1) % 8 * ((k / 8 ^ idx9 p2) % 8) else 0) :=
    Finset.sum_congr rfl fun k _ => by
      by_cases h0 : (k / 8 ^ idx9 p1) % 8 * ((k / 8 ^ idx9 p2) % 8) = 0
      · simp [h0]
      · have hp := Nat.pos_of_ne_zero h0
        have hle := pow8_add_le_of_digits_pos h12 (Nat.pos_of_mul_pos_right hp) (Nat.pos_of_mul_pos_left hp)
        rw [show k + (8 ^ idx9 p3 - 8 ^ idx9 p1 - 8 ^ idx9 p2) = k - 8 ^ idx9 p1 - 8 ^ idx9 p2 + 8 ^ idx9 p3 by omega]
  rw [hcongr, sum_ite_mrg S g hS hg0 p1 p2 p3 h12 h13 h23 q hq]
  split_ifs with hc
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, blt_iff] at hc
    have hle3 := pow8_le_of_digit_pos (Nat.pos_of_ne_zero hc.1.1)
    rw [show q - 8 ^ idx9 p3 + 8 ^ idx9 p1 + 8 ^ idx9 p2 = q - (8 ^ idx9 p3 - (8 ^ idx9 p1 + 8 ^ idx9 p2)) by rw [nat_sub_sub_eq hle3 hge, Nat.add_assoc], Nat.sub_add_eq]
  · rfl

theorem sum_ite_mrg_dn (S : Finset ℕ) (g : ℕ → ℕ)
    (hS : ∀ k ∈ S, Safe9 k = true) (hg0 : ∀ k, k ∉ S → g k = 0)
    (p1 p2 p3 : Fin 3 × Fin 3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hge : 8 ^ idx9 p3 ≤ 8 ^ idx9 p1 + 8 ^ idx9 p2) (q : ℕ) (hq : q < 134217728) :
    (∑ k ∈ S, g k * (if k - (8 ^ idx9 p1 + 8 ^ idx9 p2 - 8 ^ idx9 p3) = q then
        (k / 8 ^ idx9 p1) % 8 * ((k / 8 ^ idx9 p2) % 8) else 0)) =
      if (q / 8 ^ idx9 p3) % 8 != 0 && Nat.blt ((q / 8 ^ idx9 p1) % 8) 7 && Nat.blt ((q / 8 ^ idx9 p2) % 8) 7 then
        g (q + (8 ^ idx9 p1 + 8 ^ idx9 p2 - 8 ^ idx9 p3)) * (((q / 8 ^ idx9 p1) % 8 + 1) * ((q / 8 ^ idx9 p2) % 8 + 1)) else 0 := by
  have hcongr : (∑ k ∈ S, g k * (if k - (8 ^ idx9 p1 + 8 ^ idx9 p2 - 8 ^ idx9 p3) = q then
        (k / 8 ^ idx9 p1) % 8 * ((k / 8 ^ idx9 p2) % 8) else 0)) =
      ∑ k ∈ S, g k * (if k - 8 ^ idx9 p1 - 8 ^ idx9 p2 + 8 ^ idx9 p3 = q then
        (k / 8 ^ idx9 p1) % 8 * ((k / 8 ^ idx9 p2) % 8) else 0) :=
    Finset.sum_congr rfl fun k _ => by
      by_cases h0 : (k / 8 ^ idx9 p1) % 8 * ((k / 8 ^ idx9 p2) % 8) = 0
      · simp [h0]
      · have hp := Nat.pos_of_ne_zero h0
        have hle := pow8_add_le_of_digits_pos h12 (Nat.pos_of_mul_pos_right hp) (Nat.pos_of_mul_pos_left hp)
        rw [nat_sub_sub_eq hle hge, Nat.sub_add_eq]
  rw [hcongr, sum_ite_mrg S g hS hg0 p1 p2 p3 h12 h13 h23 q hq]
  split_ifs with hc
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, blt_iff] at hc
    have hle3 := pow8_le_of_digit_pos (Nat.pos_of_ne_zero hc.1.1)
    rw [show q - 8 ^ idx9 p3 + 8 ^ idx9 p1 + 8 ^ idx9 p2 = q + (8 ^ idx9 p1 + 8 ^ idx9 p2 - 8 ^ idx9 p3) by omega]
  · rfl

theorem sum_ite_sub_diag (S : Finset ℕ) (g : ℕ → ℕ)
    (hS : ∀ k ∈ S, Safe9 k = true) (hg0 : ∀ k, k ∉ S → g k = 0)
    (p p1 p2 p3 p4 : Fin 3 × Fin 3) (hn1 : p1 ≠ p) (hn2 : p2 ≠ p) (hn3 : p3 ≠ p) (hn4 : p4 ≠ p)
    (q : ℕ) (hq : q < 134217728) :
    (∑ k ∈ S, g k * (if k - 8 ^ idx9 p = q then
        (k / 8 ^ idx9 p) % 8 * ((k / 8 ^ idx9 p) % 8 - 1 + (k / 8 ^ idx9 p1) % 8 + (k / 8 ^ idx9 p2) % 8 +
          (k / 8 ^ idx9 p3) % 8 + (k / 8 ^ idx9 p4) % 8) else 0)) =
      if Nat.blt ((q / 8 ^ idx9 p) % 8) 7 then
        g (q + 8 ^ idx9 p) * (((q / 8 ^ idx9 p) % 8 + 1) * ((q / 8 ^ idx9 p) % 8 + (q / 8 ^ idx9 p1) % 8 +
          (q / 8 ^ idx9 p2) % 8 + (q / 8 ^ idx9 p3) % 8 + (q / 8 ^ idx9 p4) % 8)) else 0 := by
  exact sum_ite_unique S g hg0
    (fun k => (k / 8 ^ idx9 p) % 8 * ((k / 8 ^ idx9 p) % 8 - 1 + (k / 8 ^ idx9 p1) % 8 + (k / 8 ^ idx9 p2) % 8 +
      (k / 8 ^ idx9 p3) % 8 + (k / 8 ^ idx9 p4) % 8))
    (· - 8 ^ idx9 p) q _ (q + 8 ^ idx9 p) _
    (fun k hk hpos => by
      have hp := Nat.pos_of_mul_pos_right hpos; have hlt := safe9_digit_lt (hS k hk) p
      have hle := pow8_le_of_digit_pos hp
      constructor
      · intro heq
        have hsub := ofKey9_sub_digit (k := k) (p := p) hp
        rw [heq] at hsub; have hc := congrArg (Multiset.count p) hsub
        rw [Multiset.count_erase_self, ofKey9_count, ofKey9_count] at hc
        simp only [blt_iff]; omega
      · rintro ⟨hc, rfl⟩; omega)
    (fun hc _ => by
      simp only [blt_iff] at hc
      have hadd := ofKey9_add_digit (k := q) (p := p) hc
      have hcp := congrArg (Multiset.count p) hadd; rw [Multiset.count_cons_self, ofKey9_count, ofKey9_count] at hcp
      have hc1 := congrArg (Multiset.count p1) hadd; rw [Multiset.count_cons_of_ne hn1, ofKey9_count, ofKey9_count] at hc1
      have hc2 := congrArg (Multiset.count p2) hadd; rw [Multiset.count_cons_of_ne hn2, ofKey9_count, ofKey9_count] at hc2
      have hc3 := congrArg (Multiset.count p3) hadd; rw [Multiset.count_cons_of_ne hn3, ofKey9_count, ofKey9_count] at hc3
      have hc4 := congrArg (Multiset.count p4) hadd; rw [Multiset.count_cons_of_ne hn4, ofKey9_count, ofKey9_count] at hc4
      rw [← hcp, ← hc1, ← hc2, ← hc3, ← hc4]; simp)
    (fun hc k hk heq => by
      by_cases h0 : (k / 8 ^ idx9 p) % 8 = 0
      · simp [h0]
      · have hp := Nat.pos_of_ne_zero h0; have hlt := safe9_digit_lt (hS k hk) p
        have hsub := ofKey9_sub_digit (k := k) (p := p) hp
        rw [heq] at hsub; have hcp := congrArg (Multiset.count p) hsub
        rw [Multiset.count_erase_self, ofKey9_count, ofKey9_count] at hcp
        simp only [blt_iff] at hc; omega)

theorem pow8_00 : 8 ^ idx9 (0, 0) = 1 := by decide
theorem pow8_01 : 8 ^ idx9 (0, 1) = 8 := by decide
theorem pow8_02 : 8 ^ idx9 (0, 2) = 64 := by decide
theorem pow8_10 : 8 ^ idx9 (1, 0) = 512 := by decide
theorem pow8_11 : 8 ^ idx9 (1, 1) = 4096 := by decide
theorem pow8_12 : 8 ^ idx9 (1, 2) = 32768 := by decide
theorem pow8_20 : 8 ^ idx9 (2, 0) = 262144 := by decide
theorem pow8_21 : 8 ^ idx9 (2, 1) = 2097152 := by decide
theorem pow8_22 : 8 ^ idx9 (2, 2) = 16777216 := by decide

theorem sum_evalTerms_cons (S : Finset ℕ) (g : ℕ → ℕ) (f c : ℕ → ℕ) (rest : ℕ → List (ℕ × ℕ)) (q : ℕ) :
    (∑ k ∈ S, g k * evalTerms ((f k, c k) :: rest k) q) =
      (∑ k ∈ S, g k * (if f k = q then c k else 0)) + (∑ k ∈ S, g k * evalTerms (rest k) q) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by unfold evalTerms; simp only [List.map_cons, List.sum_cons, Nat.mul_add]

theorem predC_sum_eq (S : Finset ℕ) (g : ℕ → ℕ)
    (hS : ∀ k ∈ S, Safe9 k = true) (hg0 : ∀ k, k ∉ S → g k = 0) (q : ℕ) (hq : q < 134217728) :
    (∑ k ∈ S, g k * evalTerms (stepCTerms k) q) =
      let uu := q % 8; let uv := (q / 8) % 8; let uc := (q / 64) % 8
      let vu := (q / 512) % 8; let vv := (q / 4096) % 8; let vc := (q / 32768) % 8
      let cu := (q / 262144) % 8; let cv := (q / 2097152) % 8; let cc := q / 16777216
      (if cc != 0 then g (q - 16777216) else 0) +
      (if uc != 0 && Nat.blt uu 7 then g (q - 63) * (uu + 1) else 0) +
      (if vc != 0 && Nat.blt vu 7 then g (q - 32256) * (vu + 1) else 0) +
      (if cc != 0 && Nat.blt cu 7 then g (q - 16515072) * (cu + 1) else 0) +
      (if cu != 0 && Nat.blt uu 7 then g (q - 262143) * (uu + 1) else 0) +
      (if cv != 0 && Nat.blt uv 7 then g (q - 2097144) * (uv + 1) else 0) +
      (if cc != 0 && Nat.blt uc 7 then g (q - 16777152) * (uc + 1) else 0) +
      (if Nat.blt uu 7 then g (q + 1) * ((uu + 1) * (uu + uv + uc + vu + cu)) else 0) +
      (if vv != 0 && Nat.blt vu 7 && Nat.blt uv 7 then g (q - 3576) * ((vu + 1) * (uv + 1)) else 0) +
      (if vc != 0 && Nat.blt vu 7 && Nat.blt uc 7 then g (q - 32192) * ((vu + 1) * (uc + 1)) else 0) +
      (if cv != 0 && Nat.blt cu 7 && Nat.blt uv 7 then g (q - 1835000) * ((cu + 1) * (uv + 1)) else 0) +
      (if cc != 0 && Nat.blt cu 7 && Nat.blt uc 7 then g (q - 16515008) * ((cu + 1) * (uc + 1)) else 0) := by
  have hqm : (q / 16777216) % 8 = q / 16777216 := Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))
  dsimp only [stepCTerms]
  simp only [sum_evalTerms_cons]
  have hnil : (∑ k ∈ S, g k * evalTerms [] q) = 0 := by simp [evalTerms]
  rw [hnil, Nat.add_zero]
  have t1 := sum_ite_add S g hS hg0 (2, 2) q hq
  have t2 := sum_ite_rep_up S g hS hg0 (0, 0) (0, 2) (by decide) q hq
  have t3 := sum_ite_rep_up S g hS hg0 (1, 0) (1, 2) (by decide) q hq
  have t4 := sum_ite_rep_up S g hS hg0 (2, 0) (2, 2) (by decide) q hq
  have t5 := sum_ite_rep_up S g hS hg0 (0, 0) (2, 0) (by decide) q hq
  have t6 := sum_ite_rep_up S g hS hg0 (0, 1) (2, 1) (by decide) q hq
  have t7 := sum_ite_rep_up S g hS hg0 (0, 2) (2, 2) (by decide) q hq
  have t8 := sum_ite_sub_diag S g hS hg0 (0, 0) (0, 1) (0, 2) (1, 0) (2, 0) (by decide) (by decide) (by decide) (by decide) q hq
  have t9 := sum_ite_mrg_up S g hS hg0 (1, 0) (0, 1) (1, 1) (by decide) (by decide) (by decide) (by decide) q hq
  have t10 := sum_ite_mrg_up S g hS hg0 (1, 0) (0, 2) (1, 2) (by decide) (by decide) (by decide) (by decide) q hq
  have t11 := sum_ite_mrg_up S g hS hg0 (2, 0) (0, 1) (2, 1) (by decide) (by decide) (by decide) (by decide) q hq
  have t12 := sum_ite_mrg_up S g hS hg0 (2, 0) (0, 2) (2, 2) (by decide) (by decide) (by decide) (by decide) q hq
  simp only [pow8_00, pow8_01, pow8_02, pow8_10, pow8_11, pow8_12, pow8_20, pow8_21, pow8_22,
    Nat.reduceAdd, Nat.reduceSub, Nat.div_one, hqm] at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]
  simp only [Nat.add_assoc]

theorem predV_sum_eq (S : Finset ℕ) (g : ℕ → ℕ)
    (hS : ∀ k ∈ S, Safe9 k = true) (hg0 : ∀ k, k ∉ S → g k = 0) (q : ℕ) (hq : q < 134217728) :
    (∑ k ∈ S, g k * evalTerms (stepVTerms k) q) =
      let uu := q % 8; let uv := (q / 8) % 8; let uc := (q / 64) % 8
      let vu := (q / 512) % 8; let vv := (q / 4096) % 8; let vc := (q / 32768) % 8
      let cu := (q / 262144) % 8; let cv := (q / 2097152) % 8; let cc := q / 16777216
      (if vv != 0 then g (q - 4096) else 0) +
      (if cv != 0 && Nat.blt cc 7 then g (q + 14680064) * (cc + 1) else 0) +
      (if uv != 0 && Nat.blt uc 7 then g (q + 56) * (uc + 1) else 0) +
      (if vv != 0 && Nat.blt vc 7 then g (q + 28672) * (vc + 1) else 0) +
      (if vc != 0 && Nat.blt cc 7 then g (q + 16744448) * (cc + 1) else 0) +
      (if vu != 0 && Nat.blt cu 7 then g (q + 261632) * (cu + 1) else 0) +
      (if vv != 0 && Nat.blt cv 7 then g (q + 2093056) * (cv + 1) else 0) +
      (if Nat.blt cc 7 then g (q + 16777216) * ((cc + 1) * (cc + cu + cv + uc + vc)) else 0) +
      (if uu != 0 && Nat.blt uc 7 && Nat.blt cu 7 then g (q + 262207) * ((uc + 1) * (cu + 1)) else 0) +
      (if uv != 0 && Nat.blt uc 7 && Nat.blt cv 7 then g (q + 2097208) * ((uc + 1) * (cv + 1)) else 0) +
      (if vu != 0 && Nat.blt vc 7 && Nat.blt cu 7 then g (q + 294400) * ((vc + 1) * (cu + 1)) else 0) +
      (if vv != 0 && Nat.blt vc 7 && Nat.blt cv 7 then g (q + 2125824) * ((vc + 1) * (cv + 1)) else 0) := by
  have hqm : (q / 16777216) % 8 = q / 16777216 := Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))
  dsimp only [stepVTerms]
  simp only [sum_evalTerms_cons]
  have hnil : (∑ k ∈ S, g k * evalTerms [] q) = 0 := by simp [evalTerms]
  rw [hnil, Nat.add_zero]
  have t1 := sum_ite_add S g hS hg0 (1, 1) q hq
  have t2 := sum_ite_rep_dn S g hS hg0 (2, 2) (2, 1) (by decide) q hq
  have t3 := sum_ite_rep_dn S g hS hg0 (0, 2) (0, 1) (by decide) q hq
  have t4 := sum_ite_rep_dn S g hS hg0 (1, 2) (1, 1) (by decide) q hq
  have t5 := sum_ite_rep_dn S g hS hg0 (2, 2) (1, 2) (by decide) q hq
  have t6 := sum_ite_rep_dn S g hS hg0 (2, 0) (1, 0) (by decide) q hq
  have t7 := sum_ite_rep_dn S g hS hg0 (2, 1) (1, 1) (by decide) q hq
  have t8 := sum_ite_sub_diag S g hS hg0 (2, 2) (2, 0) (2, 1) (0, 2) (1, 2) (by decide) (by decide) (by decide) (by decide) q hq
  have t9 := sum_ite_mrg_dn S g hS hg0 (0, 2) (2, 0) (0, 0) (by decide) (by decide) (by decide) (by decide) q hq
  have t10 := sum_ite_mrg_dn S g hS hg0 (0, 2) (2, 1) (0, 1) (by decide) (by decide) (by decide) (by decide) q hq
  have t11 := sum_ite_mrg_dn S g hS hg0 (1, 2) (2, 0) (1, 0) (by decide) (by decide) (by decide) (by decide) q hq
  have t12 := sum_ite_mrg_dn S g hS hg0 (1, 2) (2, 1) (1, 1) (by decide) (by decide) (by decide) (by decide) q hq
  simp only [pow8_00, pow8_01, pow8_02, pow8_10, pow8_11, pow8_12, pow8_20, pow8_21, pow8_22,
    Nat.reduceAdd, Nat.reduceSub, Nat.div_one, hqm] at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]
  simp only [Nat.add_assoc]

theorem safeUC9_uu_lt {k : ℕ} (h : SafeUC9 k = true) : k % 8 < 6 := by
  unfold SafeUC9 at h; simp only [Bool.and_eq_true, blt_iff] at h; exact h.2

theorem ite_and_self (a : ℕ) (b : Bool) :
    (if (a != 0 && b) = true then a else 0) = if b = true then a else 0 := by cases a <;> cases b <;> rfl

theorem ite_and2_self (a b : ℕ) (c : Bool) :
    (if (a != 0 && b != 0 && c) = true then a * b else 0) = if c = true then a * b else 0 := by cases a <;> cases b <;> cases c <;> simp

theorem ite_diag_self (cc x : ℕ) (b : Bool) :
    (if ((if cc == 0 then 0 else cc * x) != 0 && b) = true then (if cc == 0 then 0 else cc * x) else 0) =
      if b = true then cc * x else 0 := by
  cases cc <;> cases b <;> simp <;> omega

theorem map_sum12 {α : Type*} (f : α → ℕ) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : α) :
    ([x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12].map f).sum =
      f x1 + f x2 + f x3 + f x4 + f x5 + f x6 + f x7 + f x8 + f x9 + f x10 + f x11 + f x12 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; omega

theorem sum12_eq {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : ℕ}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4)
    (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7) (h8 : a8 = b8)
    (h9 : a9 = b9) (h10 : a10 = b10) (h11 : a11 = b11) (h12 : a12 = b12) :
    a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 =
    b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12; rfl

theorem outMassC_eq_terms (lim k w : ℕ) :
    outMassC lim k w = w * ((stepCTerms k).map (fun p => if okBound9 lim p.1 = true then p.2 else 0)).sum := by
  dsimp only [outMassC, stepCTerms]
  rw [map_sum12]
  dsimp only
  exact congrArg (w * ·) (sum12_eq rfl (ite_and_self _ _) (ite_and_self _ _) (ite_and_self _ _)
    (ite_and_self _ _) (ite_and_self _ _) (ite_and_self _ _) (ite_and_self _ _)
    (ite_and2_self _ _ _) (ite_and2_self _ _ _) (ite_and2_self _ _ _) (ite_and2_self _ _ _))

theorem outMassV_eq_terms (isLast : Bool) (lim k w : ℕ) :
    outMassV isLast lim k w = w * ((stepVTerms k).map (fun p => if (if isLast then okFinal9 else okBound9 lim) p.1 = true then p.2 else 0)).sum := by
  dsimp only [outMassV, stepVTerms]
  rw [map_sum12]
  dsimp only
  exact congrArg (w * ·) (sum12_eq rfl (ite_and_self _ _) (ite_and_self _ _) (ite_and_self _ _)
    (ite_and_self _ _) (ite_and_self _ _) (ite_and_self _ _) (ite_diag_self _ _ _)
    (ite_and2_self _ _ _) (ite_and2_self _ _ _) (ite_and2_self _ _ _) (ite_and2_self _ _ _))

-- Direct function-based DP invariant and backward-operator bridge (zero Finsupp/PrefixDP bloat)

noncomputable def stB2 (t w : Fin 3) (g : Multiset (Fin 3 × Fin 3) → ℕ) (M : Multiset (Fin 3 × Fin 3)) : ℕ :=
  let E := M.erase
  (if (w, w) ∈ M then g (E (w, w)) else 0) +
  ∑ a : Fin 3, (
    (if (a, w) ∈ M then (M.count (a, t) + 1) * g (E (a, w) + {(a, t)}) else 0) +
    (if (w, a) ∈ M then (M.count (t, a) + 1) * g (E (w, a) + {(t, a)}) else 0) +
    ∑ d : Fin 3, if (a, d) ∈ M then
      let Q := E (a, d) + {(a, t)} + {(t, d)}
      Q.count (a, t) * (Q.count (t, d) - (if a = t ∧ d = t then 1 else 0)) * g Q
    else 0)

noncomputable def dpH3 : ℕ → Multiset (Fin 3 × Fin 3) → ℕ
  | 0, M => if M = 0 then 1 else 0
  | s + 1, M =>
    let l := 1 + ([3, 6, 9, 12, 15, 16].countP (Nat.blt s))
    if M.countP (·.1 = 2) ≤ l ∧ M.countP (·.2 = 2) ≤ l ∧ (s = 16 → (2, 2) ∉ M) then
      (if s = 0 then (if (0, 1) ∈ M then dpH3 0 (M.erase (0, 1)) else 0)
       else if s ∈ [1, 4, 7, 10, 13] then (if (0, 0) ∈ M then dpH3 s (M.erase (0, 0)) else 0)
       else if s ∈ [2, 5, 8, 11, 14] then stB2 0 2 (dpH3 s) M
       else stB2 2 1 (dpH3 s) M)
    else 0

noncomputable def Inv9Fn (f : Multiset (Fin 3 × Fin 3) → ℕ) (S : Finset ℕ) (g : ℕ → ℕ) : Prop :=
  (∀ k ∈ S, Safe9 k = true) ∧ (∀ k, k ∉ S → g k = 0) ∧
  (∀ k, k < 134217728 → f (ofKey9 k) = g k) ∧ (∀ M, (∃ p, 8 ≤ M.count p) → f M = 0)

theorem inv9Fn_eq_zero_of_count_ge7 {f : Multiset (Fin 3 × Fin 3) → ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (h : Inv9Fn f S g) {M : Multiset (Fin 3 × Fin 3)} {p : Fin 3 × Fin 3} (hp : 7 ≤ M.count p) :
    f M = 0 := by
  by_cases h8 : ∃ p', 8 ≤ M.count p'
  · exact h.2.2.2 M h8
  · push_neg at h8
    have hlt := pack9M_lt h8
    rw [← ofKey9_pack9M h8, h.2.2.1 _ hlt]
    apply h.2.1
    intro hm
    have hsafe := safe9_digit_lt (h.1 _ hm) p
    have hc : (ofKey9 (pack9M M)).count p = (pack9M M / 8 ^ idx9 p) % 8 := ofKey9_count _ _
    rw [ofKey9_pack9M h8] at hc
    omega

theorem stB2_eq_zero_of_ge8 {f : Multiset (Fin 3 × Fin 3) → ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (h : Inv9Fn f S g) (t w : Fin 3) {M : Multiset (Fin 3 × Fin 3)} (h8 : ∃ p, 8 ≤ M.count p) :
    stB2 t w f M = 0 := by
  rcases h8 with ⟨p, hp⟩
  have hge_er : ∀ x, 7 ≤ (M.erase x).count p := fun x => by
    by_cases hpx : p = x
    · subst hpx; rw [Multiset.count_erase_self]; omega
    · rw [Multiset.count_erase_of_ne hpx]; omega
  have hf1 : ∀ x, f (M.erase x) = 0 := fun x => inv9Fn_eq_zero_of_count_ge7 h (hge_er x)
  have hf2 : ∀ x y, f (M.erase x + {y}) = 0 := fun x y =>
    inv9Fn_eq_zero_of_count_ge7 h (le_trans (hge_er x) (by rw [Multiset.count_add]; exact Nat.le_add_right _ _))
  have hf3 : ∀ x y z, f (M.erase x + {y} + {z}) = 0 := fun x y z =>
    inv9Fn_eq_zero_of_count_ge7 h (le_trans (hge_er x) (by rw [Multiset.count_add, Multiset.count_add]; exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  unfold stB2
  simp only [hf1, hf2, hf3, Nat.mul_zero, ite_self, Finset.sum_const_zero, Nat.add_zero]

theorem st_term_add {f : Multiset (Fin 3 × Fin 3) → ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (h : Inv9Fn f S g) (p : Fin 3 × Fin 3) {q : ℕ} (hq : q < 134217728) :
    (if p ∈ ofKey9 q then f ((ofKey9 q).erase p) else 0) =
      if (q / 8 ^ idx9 p) % 8 != 0 then g (q - 8 ^ idx9 p) else 0 := by
  have hmem : p ∈ ofKey9 q ↔ 0 < (q / 8 ^ idx9 p) % 8 := by rw [← Multiset.count_pos, ofKey9_count]
  by_cases hp : 0 < (q / 8 ^ idx9 p) % 8
  · have hne : ((q / 8 ^ idx9 p) % 8 != 0) = true := by simp [Nat.ne_of_gt hp]
    rw [if_pos (hmem.mpr hp), if_pos hne, ofKey9_sub_digit hp, h.2.2.1 _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hq)]
  · have h0 : (q / 8 ^ idx9 p) % 8 = 0 := by omega
    rw [if_neg (mt hmem.mp hp)]; simp [h0]

theorem st_term_rep {f : Multiset (Fin 3 × Fin 3) → ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (h : Inv9Fn f S g) {p_del p_add : Fin 3 × Fin 3} (hne : p_del ≠ p_add) {q : ℕ} (hq : q < 134217728) :
    (if p_del ∈ ofKey9 q then ((ofKey9 q).count p_add + 1) * f ((ofKey9 q).erase p_del + {p_add}) else 0) =
      if (q / 8 ^ idx9 p_del) % 8 != 0 && Nat.blt ((q / 8 ^ idx9 p_add) % 8) 7 then
        g (q - 8 ^ idx9 p_del + 8 ^ idx9 p_add) * ((q / 8 ^ idx9 p_add) % 8 + 1) else 0 := by
  have hmem : p_del ∈ ofKey9 q ↔ 0 < (q / 8 ^ idx9 p_del) % 8 := by rw [← Multiset.count_pos, ofKey9_count]
  by_cases h1 : 0 < (q / 8 ^ idx9 p_del) % 8
  · rw [if_pos (hmem.mpr h1), ofKey9_count]
    by_cases h2 : (q / 8 ^ idx9 p_add) % 8 < 7
    · have hcond : ((q / 8 ^ idx9 p_del) % 8 != 0 && Nat.blt ((q / 8 ^ idx9 p_add) % 8) 7) = true := by
        simp [Nat.ne_of_gt h1, blt_iff, h2]
      rw [if_pos hcond, add_comm ((ofKey9 q).erase p_del) {p_add}, Multiset.singleton_add, ofKey9_rep h1 h2]
      have hlt1 : q - 8 ^ idx9 p_del < 134217728 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hq
      have hd2 : ((q - 8 ^ idx9 p_del) / 8 ^ idx9 p_add) % 8 < 7 := by
        have hc := congrArg (Multiset.count p_add) (ofKey9_sub_digit (k := q) (p := p_del) h1)
        rw [Multiset.count_erase_of_ne (Ne.symm hne), ofKey9_count, ofKey9_count] at hc; omega
      rw [h.2.2.1 _ (add_pow8_lt hlt1 (idx9_lt p_add) hd2), Nat.mul_comm]
    · have hbf : Nat.blt ((q / 8 ^ idx9 p_add) % 8) 7 = false := by
        cases hb : Nat.blt ((q / 8 ^ idx9 p_add) % 8) 7 with
        | false => rfl | true => exact absurd ((blt_iff _ _).mp hb) h2
      simp only [hbf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hge7 : 7 ≤ ((ofKey9 q).erase p_del + {p_add}).count p_add := by
        rw [Multiset.count_add, Multiset.count_erase_of_ne (Ne.symm hne), Multiset.count_singleton_self, ofKey9_count]; omega
      rw [inv9Fn_eq_zero_of_count_ge7 h hge7, Nat.mul_zero]
  · have h0 : (q / 8 ^ idx9 p_del) % 8 = 0 := by omega
    rw [if_neg (mt hmem.mp h1)]; simp [h0]

theorem st_term_rep_dn {f : Multiset (Fin 3 × Fin 3) → ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (h : Inv9Fn f S g) {p_del p_add : Fin 3 × Fin 3} (hlt : idx9 p_add < idx9 p_del) {q : ℕ} (hq : q < 134217728) :
    (if p_del ∈ ofKey9 q then ((ofKey9 q).count p_add + 1) * f ((ofKey9 q).erase p_del + {p_add}) else 0) =
      if (q / 8 ^ idx9 p_del) % 8 != 0 && Nat.blt ((q / 8 ^ idx9 p_add) % 8) 7 then
        g (q - (8 ^ idx9 p_del - 8 ^ idx9 p_add)) * ((q / 8 ^ idx9 p_add) % 8 + 1) else 0 := by
  have hne : p_del ≠ p_add := fun heq => by rw [heq] at hlt; omega
  rw [st_term_rep h hne hq]
  split_ifs with hc
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, blt_iff] at hc
    have hle := pow8_le_of_digit_pos (Nat.pos_of_ne_zero hc.1)
    have hpw : 8 ^ idx9 p_add ≤ 8 ^ idx9 p_del := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hlt)
    rw [← nat_sub_sub_eq hle hpw]
  · rfl

theorem st_term_rep_up {f : Multiset (Fin 3 × Fin 3) → ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (h : Inv9Fn f S g) {p_del p_add : Fin 3 × Fin 3} (hlt : idx9 p_del < idx9 p_add) {q : ℕ} (hq : q < 134217728) :
    (if p_del ∈ ofKey9 q then ((ofKey9 q).count p_add + 1) * f ((ofKey9 q).erase p_del + {p_add}) else 0) =
      if (q / 8 ^ idx9 p_del) % 8 != 0 && Nat.blt ((q / 8 ^ idx9 p_add) % 8) 7 then
        g (q + (8 ^ idx9 p_add - 8 ^ idx9 p_del)) * ((q / 8 ^ idx9 p_add) % 8 + 1) else 0 := by
  have hne : p_del ≠ p_add := fun heq => by rw [heq] at hlt; omega
  rw [st_term_rep h hne hq]
  split_ifs with hc
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, blt_iff] at hc
    have hle := pow8_le_of_digit_pos (Nat.pos_of_ne_zero hc.1)
    have hpw : 8 ^ idx9 p_del ≤ 8 ^ idx9 p_add := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hlt)
    rw [show q - 8 ^ idx9 p_del + 8 ^ idx9 p_add = q + (8 ^ idx9 p_add - 8 ^ idx9 p_del) by omega]
  · rfl

theorem st_term_diag_same {f : Multiset (Fin 3 × Fin 3) → ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (h : Inv9Fn f S g) (p : Fin 3 × Fin 3) {q : ℕ} (hq : q < 134217728) :
    (if p ∈ ofKey9 q then
        ((ofKey9 q).erase p + {p} + {p}).count p * (((ofKey9 q).erase p + {p} + {p}).count p - 1) *
          f ((ofKey9 q).erase p + {p} + {p}) else 0) =
      if Nat.blt ((q / 8 ^ idx9 p) % 8) 7 then
        g (q + 8 ^ idx9 p) * (((q / 8 ^ idx9 p) % 8 + 1) * ((q / 8 ^ idx9 p) % 8)) else 0 := by
  have hmem : p ∈ ofKey9 q ↔ 0 < (q / 8 ^ idx9 p) % 8 := by rw [← Multiset.count_pos, ofKey9_count]
  by_cases h1 : 0 < (q / 8 ^ idx9 p) % 8
  · have hm := hmem.mpr h1
    have hQ : (ofKey9 q).erase p + {p} + {p} = p ::ₘ ofKey9 q := by
      rw [add_comm ((ofKey9 q).erase p), Multiset.singleton_add, Multiset.cons_erase hm, add_comm, Multiset.singleton_add]
    rw [if_pos hm, hQ, Multiset.count_cons_self, ofKey9_count, Nat.add_sub_cancel]
    by_cases h2 : (q / 8 ^ idx9 p) % 8 < 7
    · rw [if_pos ((blt_iff _ _).mpr h2), ofKey9_add_digit h2, h.2.2.1 _ (add_pow8_lt hq (idx9_lt p) h2), Nat.mul_comm]
    · have hbf : Nat.blt ((q / 8 ^ idx9 p) % 8) 7 = false := by
        cases hb : Nat.blt ((q / 8 ^ idx9 p) % 8) 7 with
        | false => rfl | true => exact absurd ((blt_iff _ _).mp hb) h2
      rw [if_neg (by simp [hbf])]
      have hge7 : 7 ≤ (p ::ₘ ofKey9 q).count p := by rw [Multiset.count_cons_self, ofKey9_count]; omega
      rw [inv9Fn_eq_zero_of_count_ge7 h hge7, Nat.mul_zero]
  · have h0 : (q / 8 ^ idx9 p) % 8 = 0 := by omega
    rw [if_neg (mt hmem.mp h1)]; simp [h0]

theorem st_term_diag_l {f : Multiset (Fin 3 × Fin 3) → ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (h : Inv9Fn f S g) {t0 p : Fin 3 × Fin 3} (hne : t0 ≠ p) {q : ℕ} (hq : q < 134217728) :
    (if p ∈ ofKey9 q then
        ((ofKey9 q).erase p + {t0} + {p}).count t0 * ((ofKey9 q).erase p + {t0} + {p}).count p *
          f ((ofKey9 q).erase p + {t0} + {p}) else 0) =
      if Nat.blt ((q / 8 ^ idx9 t0) % 8) 7 then
        g (q + 8 ^ idx9 t0) * (((q / 8 ^ idx9 t0) % 8 + 1) * ((q / 8 ^ idx9 p) % 8)) else 0 := by
  have hmem : p ∈ ofKey9 q ↔ 0 < (q / 8 ^ idx9 p) % 8 := by rw [← Multiset.count_pos, ofKey9_count]
  by_cases h1 : 0 < (q / 8 ^ idx9 p) % 8
  · have hm := hmem.mpr h1
    have hQ : (ofKey9 q).erase p + {t0} + {p} = t0 ::ₘ ofKey9 q := by
      rw [add_assoc, add_comm ({t0} : Multiset _), ← add_assoc, add_comm ((ofKey9 q).erase p),
          Multiset.singleton_add, Multiset.cons_erase hm, add_comm, Multiset.singleton_add]
    rw [if_pos hm, hQ, Multiset.count_cons_self, Multiset.count_cons_of_ne (Ne.symm hne), ofKey9_count, ofKey9_count]
    by_cases h2 : (q / 8 ^ idx9 t0) % 8 < 7
    · rw [if_pos ((blt_iff _ _).mpr h2), ofKey9_add_digit h2, h.2.2.1 _ (add_pow8_lt hq (idx9_lt t0) h2), Nat.mul_comm]
    · have hbf : Nat.blt ((q / 8 ^ idx9 t0) % 8) 7 = false := by
        cases hb : Nat.blt ((q / 8 ^ idx9 t0) % 8) 7 with
        | false => rfl | true => exact absurd ((blt_iff _ _).mp hb) h2
      rw [if_neg (by simp [hbf])]
      have hge7 : 7 ≤ (t0 ::ₘ ofKey9 q).count t0 := by rw [Multiset.count_cons_self, ofKey9_count]; omega
      rw [inv9Fn_eq_zero_of_count_ge7 h hge7, Nat.mul_zero]
  · have h0 : (q / 8 ^ idx9 p) % 8 = 0 := by omega
    rw [if_neg (mt hmem.mp h1)]; simp [h0]

theorem st_term_diag_r {f : Multiset (Fin 3 × Fin 3) → ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (h : Inv9Fn f S g) {t0 p : Fin 3 × Fin 3} (hne : t0 ≠ p) {q : ℕ} (hq : q < 134217728) :
    (if p ∈ ofKey9 q then
        ((ofKey9 q).erase p + {p} + {t0}).count p * ((ofKey9 q).erase p + {p} + {t0}).count t0 *
          f ((ofKey9 q).erase p + {p} + {t0}) else 0) =
      if Nat.blt ((q / 8 ^ idx9 t0) % 8) 7 then
        g (q + 8 ^ idx9 t0) * (((q / 8 ^ idx9 t0) % 8 + 1) * ((q / 8 ^ idx9 p) % 8)) else 0 := by
  have hQ : (ofKey9 q).erase p + {p} + {t0} = (ofKey9 q).erase p + {t0} + {p} := by
    rw [add_assoc, add_comm ({p} : Multiset _), ← add_assoc]
  rw [hQ, Nat.mul_comm (Multiset.count p _)]
  exact st_term_diag_l h hne hq

theorem st_term_mrg {f : Multiset (Fin 3 × Fin 3) → ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (h : Inv9Fn f S g) {p_del p1 p2 : Fin 3 × Fin 3}
    (h12 : p1 ≠ p2) (h1d : p1 ≠ p_del) (h2d : p2 ≠ p_del) {q : ℕ} (hq : q < 134217728) :
    (if p_del ∈ ofKey9 q then
        ((ofKey9 q).erase p_del + {p1} + {p2}).count p1 * ((ofKey9 q).erase p_del + {p1} + {p2}).count p2 *
          f ((ofKey9 q).erase p_del + {p1} + {p2}) else 0) =
      if (q / 8 ^ idx9 p_del) % 8 != 0 && Nat.blt ((q / 8 ^ idx9 p1) % 8) 7 && Nat.blt ((q / 8 ^ idx9 p2) % 8) 7 then
        g (q - 8 ^ idx9 p_del + 8 ^ idx9 p1 + 8 ^ idx9 p2) *
          (((q / 8 ^ idx9 p1) % 8 + 1) * ((q / 8 ^ idx9 p2) % 8 + 1)) else 0 := by
  have hmem : p_del ∈ ofKey9 q ↔ 0 < (q / 8 ^ idx9 p_del) % 8 := by rw [← Multiset.count_pos, ofKey9_count]
  have hcs : ∀ a b : Fin 3 × Fin 3, a ≠ b → ({b} : Multiset (Fin 3 × Fin 3)).count a = 0 := fun a b hne => by
    rw [Multiset.count_singleton]; exact if_neg hne
  by_cases h0 : 0 < (q / 8 ^ idx9 p_del) % 8
  · rw [if_pos (hmem.mpr h0)]
    have hc1 : ((ofKey9 q).erase p_del + {p1} + {p2}).count p1 = (q / 8 ^ idx9 p1) % 8 + 1 := by
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_erase_of_ne h1d,
          Multiset.count_singleton_self, hcs p1 p2 h12, ofKey9_count, Nat.add_zero]
    have hc2 : ((ofKey9 q).erase p_del + {p1} + {p2}).count p2 = (q / 8 ^ idx9 p2) % 8 + 1 := by
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_erase_of_ne h2d,
          hcs p2 p1 (Ne.symm h12), Multiset.count_singleton_self, ofKey9_count, Nat.add_zero]
    by_cases hlt1 : (q / 8 ^ idx9 p1) % 8 < 7
    · by_cases hlt2 : (q / 8 ^ idx9 p2) % 8 < 7
      · have hcond : ((q / 8 ^ idx9 p_del) % 8 != 0 && Nat.blt ((q / 8 ^ idx9 p1) % 8) 7 && Nat.blt ((q / 8 ^ idx9 p2) % 8) 7) = true := by
          simp [Nat.ne_of_gt h0, hlt1, hlt2]
        rw [if_pos hcond, hc1, hc2]
        have hk1 : (ofKey9 q).erase p_del = ofKey9 (q - 8 ^ idx9 p_del) := ofKey9_sub_digit h0
        have hk1_lt : q - 8 ^ idx9 p_del < 134217728 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hq
        have hd1 : ((q - 8 ^ idx9 p_del) / 8 ^ idx9 p1) % 8 < 7 := by
          have hc := congrArg (Multiset.count p1) hk1
          rw [Multiset.count_erase_of_ne h1d, ofKey9_count, ofKey9_count] at hc; omega
        have hk2 : (ofKey9 q).erase p_del + {p1} = ofKey9 (q - 8 ^ idx9 p_del + 8 ^ idx9 p1) := by
          rw [add_comm ((ofKey9 q).erase p_del) {p1}, Multiset.singleton_add, hk1, ofKey9_add_digit hd1]
        have hk2_lt : q - 8 ^ idx9 p_del + 8 ^ idx9 p1 < 134217728 := add_pow8_lt hk1_lt (idx9_lt p1) hd1
        have hd2 : ((q - 8 ^ idx9 p_del + 8 ^ idx9 p1) / 8 ^ idx9 p2) % 8 < 7 := by
          have hc := congrArg (Multiset.count p2) hk2
          rw [Multiset.count_add, Multiset.count_erase_of_ne h2d, hcs p2 p1 (Ne.symm h12),
              ofKey9_count, ofKey9_count] at hc; omega
        have hk3 : (ofKey9 q).erase p_del + {p1} + {p2} = ofKey9 (q - 8 ^ idx9 p_del + 8 ^ idx9 p1 + 8 ^ idx9 p2) := by
          rw [add_comm _ ({p2} : Multiset _), Multiset.singleton_add, hk2, ofKey9_add_digit hd2]
        have hk3_lt : q - 8 ^ idx9 p_del + 8 ^ idx9 p1 + 8 ^ idx9 p2 < 134217728 := add_pow8_lt hk2_lt (idx9_lt p2) hd2
        rw [hk3, h.2.2.1 _ hk3_lt, Nat.mul_comm]
      · have hbf : Nat.blt ((q / 8 ^ idx9 p2) % 8) 7 = false := by
          cases hb : Nat.blt ((q / 8 ^ idx9 p2) % 8) 7 with
          | false => rfl | true => exact absurd ((blt_iff _ _).mp hb) hlt2
        simp only [hbf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [inv9Fn_eq_zero_of_count_ge7 h (show 7 ≤ _ by rw [hc2]; omega), Nat.mul_zero]
    · have hbf : Nat.blt ((q / 8 ^ idx9 p1) % 8) 7 = false := by
        cases hb : Nat.blt ((q / 8 ^ idx9 p1) % 8) 7 with
        | false => rfl | true => exact absurd ((blt_iff _ _).mp hb) hlt1
      simp only [hbf, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [inv9Fn_eq_zero_of_count_ge7 h (show 7 ≤ _ by rw [hc1]; omega), Nat.mul_zero]
  · have hz : (q / 8 ^ idx9 p_del) % 8 = 0 := by omega
    rw [if_neg (mt hmem.mp h0)]; simp [hz]

theorem st_term_mrg_dn {f : Multiset (Fin 3 × Fin 3) → ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (h : Inv9Fn f S g) {p_del p1 p2 : Fin 3 × Fin 3}
    (h12 : p1 ≠ p2) (h1d : p1 ≠ p_del) (h2d : p2 ≠ p_del)
    (hge : 8 ^ idx9 p1 + 8 ^ idx9 p2 ≤ 8 ^ idx9 p_del) {q : ℕ} (hq : q < 134217728) :
    (if p_del ∈ ofKey9 q then
        ((ofKey9 q).erase p_del + {p1} + {p2}).count p1 * ((ofKey9 q).erase p_del + {p1} + {p2}).count p2 *
          f ((ofKey9 q).erase p_del + {p1} + {p2}) else 0) =
      if (q / 8 ^ idx9 p_del) % 8 != 0 && Nat.blt ((q / 8 ^ idx9 p1) % 8) 7 && Nat.blt ((q / 8 ^ idx9 p2) % 8) 7 then
        g (q - (8 ^ idx9 p_del - 8 ^ idx9 p1 - 8 ^ idx9 p2)) *
          (((q / 8 ^ idx9 p1) % 8 + 1) * ((q / 8 ^ idx9 p2) % 8 + 1)) else 0 := by
  rw [st_term_mrg h h12 h1d h2d hq]
  split_ifs with hc
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, blt_iff] at hc
    have hle := pow8_le_of_digit_pos (Nat.pos_of_ne_zero hc.1.1)
    have heq : q - 8 ^ idx9 p_del + 8 ^ idx9 p1 + 8 ^ idx9 p2 = q - (8 ^ idx9 p_del - 8 ^ idx9 p1 - 8 ^ idx9 p2) := by
      generalize 8 ^ idx9 p_del = a at hle hge ⊢; generalize 8 ^ idx9 p1 = b at hge ⊢; generalize 8 ^ idx9 p2 = c at hge ⊢; omega
    rw [heq]
  · rfl

theorem st_term_mrg_up {f : Multiset (Fin 3 × Fin 3) → ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (h : Inv9Fn f S g) {p_del p1 p2 : Fin 3 × Fin 3}
    (h12 : p1 ≠ p2) (h1d : p1 ≠ p_del) (h2d : p2 ≠ p_del)
    (hge : 8 ^ idx9 p_del ≤ 8 ^ idx9 p1 + 8 ^ idx9 p2) {q : ℕ} (hq : q < 134217728) :
    (if p_del ∈ ofKey9 q then
        ((ofKey9 q).erase p_del + {p1} + {p2}).count p1 * ((ofKey9 q).erase p_del + {p1} + {p2}).count p2 *
          f ((ofKey9 q).erase p_del + {p1} + {p2}) else 0) =
      if (q / 8 ^ idx9 p_del) % 8 != 0 && Nat.blt ((q / 8 ^ idx9 p1) % 8) 7 && Nat.blt ((q / 8 ^ idx9 p2) % 8) 7 then
        g (q + (8 ^ idx9 p1 + 8 ^ idx9 p2 - 8 ^ idx9 p_del)) *
          (((q / 8 ^ idx9 p1) % 8 + 1) * ((q / 8 ^ idx9 p2) % 8 + 1)) else 0 := by
  rw [st_term_mrg h h12 h1d h2d hq]
  split_ifs with hc
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, blt_iff] at hc
    have hle := pow8_le_of_digit_pos (Nat.pos_of_ne_zero hc.1.1)
    have heq : q - 8 ^ idx9 p_del + 8 ^ idx9 p1 + 8 ^ idx9 p2 = q + (8 ^ idx9 p1 + 8 ^ idx9 p2 - 8 ^ idx9 p_del) := by
      generalize 8 ^ idx9 p_del = a at hle hge ⊢; generalize 8 ^ idx9 p1 = b at hge ⊢; generalize 8 ^ idx9 p2 = c at hge ⊢; omega
    rw [heq]
  · rfl

theorem stC_eq_evalTerms {f : Multiset (Fin 3 × Fin 3) → ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (h : Inv9Fn f S g) {q : ℕ} (hq : q < 134217728) :
    stB2 0 2 f (ofKey9 q) = ∑ k ∈ S, g k * evalTerms (stepCTerms k) q := by
  rw [predC_sum_eq S g h.1 h.2.1 q hq]
  have hqm : (q / 16777216) % 8 = q / 16777216 := Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))
  unfold stB2
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, true_and, false_and, and_false, ↓reduceIte, Nat.sub_zero]
  have t1 := st_term_add h (2, 2) hq
  have t2 := st_term_rep_dn h (p_del := (0, 2)) (p_add := (0, 0)) (by decide) hq
  have t3 := st_term_rep_dn h (p_del := (1, 2)) (p_add := (1, 0)) (by decide) hq
  have t4 := st_term_rep_dn h (p_del := (2, 2)) (p_add := (2, 0)) (by decide) hq
  have t5 := st_term_rep_dn h (p_del := (2, 0)) (p_add := (0, 0)) (by decide) hq
  have t6 := st_term_rep_dn h (p_del := (2, 1)) (p_add := (0, 1)) (by decide) hq
  have t7 := st_term_rep_dn h (p_del := (2, 2)) (p_add := (0, 2)) (by decide) hq
  have d1 := st_term_diag_same h (0, 0) hq
  have d2 := st_term_diag_l h (t0 := (0, 0)) (p := (0, 1)) (by decide) hq
  have d3 := st_term_diag_l h (t0 := (0, 0)) (p := (0, 2)) (by decide) hq
  have d4 := st_term_diag_r h (t0 := (0, 0)) (p := (1, 0)) (by decide) hq
  have d5 := st_term_diag_r h (t0 := (0, 0)) (p := (2, 0)) (by decide) hq
  have m1 := st_term_mrg_dn h (p_del := (1, 1)) (p1 := (1, 0)) (p2 := (0, 1)) (by decide) (by decide) (by decide) (by decide) hq
  have m2 := st_term_mrg_dn h (p_del := (1, 2)) (p1 := (1, 0)) (p2 := (0, 2)) (by decide) (by decide) (by decide) (by decide) hq
  have m3 := st_term_mrg_dn h (p_del := (2, 1)) (p1 := (2, 0)) (p2 := (0, 1)) (by decide) (by decide) (by decide) (by decide) hq
  have m4 := st_term_mrg_dn h (p_del := (2, 2)) (p1 := (2, 0)) (p2 := (0, 2)) (by decide) (by decide) (by decide) (by decide) hq
  simp only [pow8_00, pow8_01, pow8_02, pow8_10, pow8_11, pow8_12, pow8_20, pow8_21, pow8_22,
    Nat.reduceSub, Nat.div_one, hqm] at t1 t2 t3 t4 t5 t6 t7 d1 d2 d3 d4 d5 m1 m2 m3 m4
  rw [t1, t2, t3, t4, t5, t6, t7, d1, d2, d3, d4, d5, m1, m2, m3, m4]
  cases h7 : Nat.blt (q % 8) 7 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

theorem stV_eq_evalTerms {f : Multiset (Fin 3 × Fin 3) → ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (h : Inv9Fn f S g) {q : ℕ} (hq : q < 134217728) :
    stB2 2 1 f (ofKey9 q) = ∑ k ∈ S, g k * evalTerms (stepVTerms k) q := by
  rw [predV_sum_eq S g h.1 h.2.1 q hq]
  have hqm : (q / 16777216) % 8 = q / 16777216 := Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))
  unfold stB2
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, true_and, false_and, and_false, ↓reduceIte, Nat.sub_zero]
  have t1 := st_term_add h (1, 1) hq
  have t2 := st_term_rep_up h (p_del := (2, 1)) (p_add := (2, 2)) (by decide) hq
  have t3 := st_term_rep_up h (p_del := (0, 1)) (p_add := (0, 2)) (by decide) hq
  have t4 := st_term_rep_up h (p_del := (1, 1)) (p_add := (1, 2)) (by decide) hq
  have t5 := st_term_rep_up h (p_del := (1, 2)) (p_add := (2, 2)) (by decide) hq
  have t6 := st_term_rep_up h (p_del := (1, 0)) (p_add := (2, 0)) (by decide) hq
  have t7 := st_term_rep_up h (p_del := (1, 1)) (p_add := (2, 1)) (by decide) hq
  have d1 := st_term_diag_same h (2, 2) hq
  have d2 := st_term_diag_l h (t0 := (2, 2)) (p := (2, 0)) (by decide) hq
  have d3 := st_term_diag_l h (t0 := (2, 2)) (p := (2, 1)) (by decide) hq
  have d4 := st_term_diag_r h (t0 := (2, 2)) (p := (0, 2)) (by decide) hq
  have d5 := st_term_diag_r h (t0 := (2, 2)) (p := (1, 2)) (by decide) hq
  have m1 := st_term_mrg_up h (p_del := (0, 0)) (p1 := (0, 2)) (p2 := (2, 0)) (by decide) (by decide) (by decide) (by decide) hq
  have m2 := st_term_mrg_up h (p_del := (0, 1)) (p1 := (0, 2)) (p2 := (2, 1)) (by decide) (by decide) (by decide) (by decide) hq
  have m3 := st_term_mrg_up h (p_del := (1, 0)) (p1 := (1, 2)) (p2 := (2, 0)) (by decide) (by decide) (by decide) (by decide) hq
  have m4 := st_term_mrg_up h (p_del := (1, 1)) (p1 := (1, 2)) (p2 := (2, 1)) (by decide) (by decide) (by decide) (by decide) hq
  simp only [pow8_00, pow8_01, pow8_02, pow8_10, pow8_11, pow8_12, pow8_20, pow8_21, pow8_22,
    Nat.reduceAdd, Nat.reduceSub, Nat.div_one, hqm] at t1 t2 t3 t4 t5 t6 t7 d1 d2 d3 d4 d5 m1 m2 m3 m4
  rw [t1, t2, t3, t4, t5, t6, t7, d1, d2, d3, d4, d5, m1, m2, m3, m4]
  cases h7 : Nat.blt (q / 16777216) 7 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

theorem bst_stepFn_terms_sound
    {fNext : Multiset (Fin 3 × Fin 3) → ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (hS : ∀ k ∈ S, Safe9 k = true)
    (terms : ℕ → List (ℕ × ℕ))
    (hlt : ∀ k, Safe9 k = true → ∀ p ∈ terms k, 0 < p.2 → p.1 < 134217728)
    (okK : ℕ → Bool)
    (hstep_eq : ∀ q, q < 134217728 → fNext (ofKey9 q) = if okK q = true then ∑ k ∈ S, g k * evalTerms (terms k) q else 0)
    (hstep_ge8 : ∀ M, (∃ p, 8 ≤ M.count p) → fNext M = 0)
    (predFn : ℕ → ℕ)
    (hpred_sum : ∀ q, q < 134217728 → (∑ k ∈ S, g k * evalTerms (terms k) q) = predFn q)
    (outFn : ℕ → ℕ → ℕ)
    (hout_eq : ∀ k ∈ S, outFn k (g k) = g k * ((terms k).map (fun p => if okK p.1 = true then p.2 else 0)).sum)
    (next : BST) {sNext : ℕ}
    (hsort : BST.checkSortedSum false 0 false 0 next = (true, sNext))
    (hpred : ∀ q ∈ next.keys, Safe9 q = true ∧ okK q = true ∧ next.get q = predFn q)
    (hmass : sNext = ∑ k ∈ S, outFn k (g k)) :
    Inv9Fn fNext next.keys next.get := by
  let nextF : ℕ → ℕ := fun q => if q < 134217728 then fNext (ofKey9 q) else 0
  have hnextF_eq : ∀ q, q < 134217728 →
      nextF q = if okK q = true then ∑ k ∈ S, g k * evalTerms (terms k) q else 0 := fun q hq => by
    simp only [nextF, hq, ↓reduceIte]; exact hstep_eq q hq
  have hfin : ∃ U : Finset ℕ, ∀ q, q ∉ U → nextF q = 0 := by
    refine ⟨S.biUnion (fun k => ((terms k).map Prod.fst).toFinset), fun q hq => ?_⟩
    by_cases hqlt : q < 134217728
    · rw [hnextF_eq q hqlt]; split_ifs
      · apply Finset.sum_eq_zero; intro k hk
        have hnot : q ∉ (terms k).map Prod.fst := fun hm => hq (Finset.mem_biUnion.mpr ⟨k, hk, List.mem_toFinset.mpr hm⟩)
        have hev0 : evalTerms (terms k) q = 0 := by
          unfold evalTerms
          have hmap0 : (terms k).map (fun p => if p.1 = q then p.2 else 0) = (terms k).map (fun _ => 0) :=
            List.map_congr_left fun p hp => by simp [show p.1 ≠ q from fun h => hnot (List.mem_map.mpr ⟨p, hp, h⟩)]
          rw [hmap0]; simp
        rw [hev0, Nat.mul_zero]
      · rfl
    · simp [nextF, hqlt]
  have hmass_fn : ∀ U : Finset ℕ, (∀ q, q ∉ U → nextF q = 0) → sNext = ∑ q ∈ U, nextF q := by
    intro U hU; rw [hmass]
    let U0 : Finset ℕ := U.filter (· < 134217728)
    have hU_eq : ∑ q ∈ U, nextF q = ∑ q ∈ U0, nextF q :=
      (Finset.sum_subset (Finset.filter_subset _ U) fun q hq hn => by
        simp only [U0, Finset.mem_filter, hq, true_and] at hn; simp [nextF, hn]).symm
    rw [hU_eq, Finset.sum_congr rfl (fun q hq => hnextF_eq q (Finset.mem_filter.mp hq).2)]
    have hcomm : (∑ q ∈ U0, if okK q = true then ∑ k ∈ S, g k * evalTerms (terms k) q else 0) =
        ∑ k ∈ S, g k * (∑ q ∈ U0, if okK q = true then evalTerms (terms k) q else 0) := by
      have hpush : ∀ q, (if okK q = true then ∑ k ∈ S, g k * evalTerms (terms k) q else 0) =
          ∑ k ∈ S, g k * (if okK q = true then evalTerms (terms k) q else 0) := fun q => by
        by_cases hok : okK q = true <;> simp [hok]
      simp_rw [hpush]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [hcomm]
    apply Finset.sum_congr rfl; intro k hk
    rw [hout_eq k hk]
    by_cases hgk : g k = 0
    · simp [hgk]
    · congr 1
      refine (sum_evalTerms_eq (terms k) okK U0 ?_).symm
      intro p hp hp2 hok
      have hplt := hlt k (hS k hk) p hp hp2
      refine Finset.mem_filter.mpr ⟨?_, hplt⟩
      by_contra hnotU
      have hz := hU p.1 hnotU; rw [hnextF_eq p.1 hplt] at hz; simp only [hok, ↓reduceIte] at hz
      have hpos_ev : 0 < evalTerms (terms k) p.1 := by
        have := List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, by simp⟩ : p.2 ∈ (terms k).map (fun x => if x.1 = p.1 then x.2 else 0))
        unfold evalTerms; omega
      have hpos_t := Nat.mul_pos (Nat.pos_of_ne_zero hgk) hpos_ev
      have hle := Finset.single_le_sum (f := fun k' => g k' * evalTerms (terms k') p.1) (fun _ _ => Nat.zero_le _) hk
      omega
  have hget_eq : ∀ q, next.get q = nextF q := by
    refine mass_conservation_eq next hsort nextF hfin ?_ hmass_fn
    intro q hq
    rcases hpred q hq with ⟨hsafe, hok, hval⟩
    have hqlt : q < 134217728 := safe9_lt hsafe
    rw [hnextF_eq q hqlt]; simp only [hok, ↓reduceIte, hpred_sum q hqlt]; exact hval
  rcases BST.sorted_props hsort with ⟨hzero, _, _, _⟩
  exact ⟨fun k hk => (hpred k hk).1, hzero, fun k hk => by simpa [nextF, hk] using (hget_eq k).symm, hstep_ge8⟩

theorem inv9Fn_stepU {f : Multiset (Fin 3 × Fin 3) → ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (hprev : Inv9Fn f S g) (huc : ∀ k ∈ S, SafeUC9 k = true) (lim : ℕ)
    (hlim : ∀ k ∈ S, okBound9 lim k = true)
    (fNext : Multiset (Fin 3 × Fin 3) → ℕ)
    (hdef : ∀ M, fNext M =
      if M.countP (·.1 = 2) ≤ lim ∧ M.countP (·.2 = 2) ≤ lim then
        if (0, 0) ∈ M then f (M.erase (0, 0)) else 0
      else 0) :
    Inv9Fn fNext (S.image (· + 1)) (fun q => if q % 8 != 0 then g (q - 1) else 0) := by
  refine ⟨fun q hq => by rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩; exact safeUC9_add_one (huc k hk),
    fun q hq => by
      dsimp only; split_ifs with hm
      · exact hprev.2.1 _ fun hm' => hq (Finset.mem_image.mpr ⟨q - 1, hm', by simp only [bne_iff_ne, ne_eq] at hm; omega⟩)
      · rfl,
    ?_, fun M ⟨p, hp⟩ => by
      rw [hdef]; split_ifs
      · apply inv9Fn_eq_zero_of_count_ge7 hprev (p := p)
        by_cases h0 : p = (0, 0)
        · subst h0; rw [Multiset.count_erase_self]; omega
        · rw [Multiset.count_erase_of_ne h0]; omega
      · rfl
      · rfl⟩
  intro q hq
  rw [hdef]
  have hmem : ((0 : Fin 3), (0 : Fin 3)) ∈ ofKey9 q ↔ q % 8 ≠ 0 := by
    rw [← Multiset.count_pos, ofKey9_count, idx9]; simp [Nat.pos_iff_ne_zero]
  by_cases hq8 : q % 8 = 0
  · have hnot : ((0 : Fin 3), (0 : Fin 3)) ∉ ofKey9 q := mt hmem.mp (by omega)
    rw [if_neg hnot, ite_self]; simp [hq8]
  · have hm : ((0 : Fin 3), (0 : Fin 3)) ∈ ofKey9 q := hmem.mpr hq8
    have her : (ofKey9 q).erase (0, 0) = ofKey9 (q - 1) := by
      simpa [idx9] using ofKey9_sub_digit (k := q) (p := (0, 0)) (by simp [idx9]; omega)
    have hfval : f ((ofKey9 q).erase (0, 0)) = g (q - 1) := by rw [her]; exact hprev.2.2.1 (q - 1) (by omega)
    simp only [hm, ↓reduceIte, hfval, bne_iff_ne, ne_eq, hq8, not_false_eq_true]
    by_cases hcond : (ofKey9 q).countP (·.1 = 2) ≤ lim ∧ (ofKey9 q).countP (·.2 = 2) ≤ lim
    · rw [if_pos hcond]
    · rw [if_neg hcond]
      symm; apply hprev.2.1; intro hmemS
      have hok := hlim (q - 1) hmemS
      have hu := safeUC9_uu_lt (huc (q - 1) hmemS)
      have hokq : okBound9 lim q = true := by
        unfold okBound9 at hok ⊢
        have hd1 : q / 64 = (q - 1) / 64 := by omega
        have hd2 : q / 32768 = (q - 1) / 32768 := by omega
        have hd3 : q / 262144 = (q - 1) / 262144 := by omega
        have hd4 : q / 2097152 = (q - 1) / 2097152 := by omega
        have hd5 : q / 16777216 = (q - 1) / 16777216 := by omega
        rw [hd1, hd2, hd3, hd4, hd5]; exact hok
      exact hcond ((okBound9_iff_countP lim q).mp hokq)

theorem bst_stepUC_fn_sound
    {f fU fNext : Multiset (Fin 3 × Fin 3) → ℕ} {prev : BST}
    (hprev : Inv9Fn f prev.keys prev.get)
    (huc : prev.checkAll (fun k _ => SafeUC9 k) = true)
    (limU limC : ℕ)
    (hlimU : ∀ k ∈ prev.keys, okBound9 limU k = true)
    (hfU : ∀ M, fU M = if M.countP (·.1 = 2) ≤ limU ∧ M.countP (·.2 = 2) ≤ limU then
      if (0, 0) ∈ M then f (M.erase (0, 0)) else 0 else 0)
    (hfNext : ∀ M, fNext M = if M.countP (·.1 = 2) ≤ limC ∧ M.countP (·.2 = 2) ≤ limC then
      stB2 0 2 fU M else 0)
    (next : BST) {sNext : ℕ}
    (hsortPrev : (BST.checkSortedSum false 0 false 0 prev).1 = true)
    (hsortNext : BST.checkSortedSum false 0 false 0 next = (true, sNext))
    (hpred : next.checkAll (fun k w => Safe9 k && okBound9 limC k && predUC prev k == w) = true)
    (hmass : prev.sumMap (outMassUC limC) = sNext) :
    Inv9Fn fNext next.keys next.get := by
  have hpp := BST.checkSortedSum_aux prev false 0 false 0 hsortPrev
  have hnp := BST.sorted_props hsortNext
  have huc_k : ∀ k ∈ prev.keys, SafeUC9 k = true := fun k hk => hpp.2.2.2.2.1 _ huc k hk
  have hU := inv9Fn_stepU hprev huc_k limU hlimU fU hfU
  refine bst_stepFn_terms_sound hU.1 stepCTerms (fun _ hk => stepCTerms_lt hk) (okBound9 limC)
    (fun q hq => by
      rw [hfNext, stC_eq_evalTerms hU hq]
      by_cases hok : okBound9 limC q = true
      · rw [if_pos hok, if_pos ((okBound9_iff_countP limC q).mp hok)]
      · rw [if_neg hok, if_neg (mt (okBound9_iff_countP limC q).mpr hok)])
    (fun M h8 => by rw [hfNext, stB2_eq_zero_of_ge8 hU 0 2 h8]; simp)
    (predUC prev) ?_ (outMassC limC) (fun k _ => outMassC_eq_terms limC k _) next hsortNext ?_ ?_
  · intro q hq
    rw [predC_sum_eq _ _ hU.1 hU.2.1 q hq]; unfold predUC; dsimp only
    have sh : ∀ (c : ℕ), c % 8 = 0 → ∀ (cond : Bool) (hle : cond = true → c ≤ q) (m : ℕ),
        (if cond then (if (q - c) % 8 != 0 then prev.get (q - c - 1) else 0) * m else 0) =
        if cond && q % 8 != 0 then prev.get (q - (c + 1)) * m else 0 := by
      intro c hc cond hle m; cases cond
      · simp
      · have hcq := hle rfl
        by_cases hq8 : q % 8 = 0 <;> simp [hq8, show (q - c) % 8 = q % 8 by omega, show q - c - 1 = q - (c + 1) by omega]
    have sh1 : ∀ (c : ℕ), c % 8 = 0 → ∀ (cond : Bool) (hle : cond = true → c ≤ q),
        (if cond then (if (q - c) % 8 != 0 then prev.get (q - c - 1) else 0) else 0) =
        if cond && q % 8 != 0 then prev.get (q - (c + 1)) else 0 := by
      intro c hc cond hle; simpa using sh c hc cond hle 1
    have sh_u : ∀ (c : ℕ), c % 8 = 7 → ∀ (cond : Bool) (hle : cond = true → c ≤ q) (m : ℕ),
        (if cond && Nat.blt (q % 8) 7 then (if (q - c) % 8 != 0 then prev.get (q - c - 1) else 0) * m else 0) =
        if cond && Nat.blt (q % 8) 7 then prev.get (q - (c + 1)) * m else 0 := by
      intro c hc cond hle m; cases cond
      · simp
      · have hcq := hle rfl
        by_cases h7 : q % 8 < 7
        · simp [blt_iff, h7, show (q - c) % 8 ≠ 0 by omega, show q - c - 1 = q - (c + 1) by omega]
        · have hbf : Nat.blt (q % 8) 7 = false := by cases hb : Nat.blt (q % 8) 7 with | false => rfl | true => exact absurd ((blt_iff _ _).mp hb) h7
          simp [hbf]
    have s8 : (if Nat.blt (q % 8) 7 then (if (q + 1) % 8 != 0 then prev.get (q + 1 - 1) else 0) * ((q % 8 + 1) * (q % 8 + (q / 8) % 8 + (q / 64) % 8 + (q / 512) % 8 + (q / 262144) % 8)) else 0) =
        if Nat.blt (q % 8) 7 then prev.get q * ((q % 8 + 1) * (q % 8 + (q / 8) % 8 + (q / 64) % 8 + (q / 512) % 8 + (q / 262144) % 8)) else 0 := by
      by_cases h7 : q % 8 < 7
      · simp [blt_iff, h7, show (q + 1) % 8 ≠ 0 by omega]
      · have hbf : Nat.blt (q % 8) 7 = false := by cases hb : Nat.blt (q % 8) 7 with | false => rfl | true => exact absurd ((blt_iff _ _).mp hb) h7
        simp [hbf]
    have hd_le : ∀ i c : ℕ, c ≤ 8 ^ i → (q / 8 ^ i) % 8 != 0 → c ≤ q := fun i c hc h =>
      le_trans hc (pow8_le_of_digit_pos (Nat.pos_of_ne_zero (by simpa [bne_iff_ne] using h)))
    have hqm : (q / 16777216) % 8 = q / 16777216 := Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))
    rw [sh1 16777216 rfl (q / 16777216 != 0) (fun h => hd_le 8 16777216 (by decide) (by simpa [hqm] using h)),
        sh_u 63 rfl ((q / 64) % 8 != 0) (fun h => hd_le 2 63 (by decide) (by simpa using h)),
        sh 32256 rfl ((q / 32768) % 8 != 0 && Nat.blt ((q / 512) % 8) 7) (fun h => hd_le 5 32256 (by decide) (by simpa using (Bool.and_eq_true_iff.mp h).1)),
        sh 16515072 rfl (q / 16777216 != 0 && Nat.blt ((q / 262144) % 8) 7) (fun h => hd_le 8 16515072 (by decide) (by simpa [hqm] using (Bool.and_eq_true_iff.mp h).1)),
        sh_u 262143 rfl ((q / 262144) % 8 != 0) (fun h => hd_le 6 262143 (by decide) (by simpa using h)),
        sh 2097144 rfl ((q / 2097152) % 8 != 0 && Nat.blt ((q / 8) % 8) 7) (fun h => hd_le 7 2097144 (by decide) (by simpa using (Bool.and_eq_true_iff.mp h).1)),
        sh 16777152 rfl (q / 16777216 != 0 && Nat.blt ((q / 64) % 8) 7) (fun h => hd_le 8 16777152 (by decide) (by simpa [hqm] using (Bool.and_eq_true_iff.mp h).1)),
        s8,
        sh 3576 rfl ((q / 4096) % 8 != 0 && Nat.blt ((q / 512) % 8) 7 && Nat.blt ((q / 8) % 8) 7) (fun h => hd_le 4 3576 (by decide) (by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1)),
        sh 32192 rfl ((q / 32768) % 8 != 0 && Nat.blt ((q / 512) % 8) 7 && Nat.blt ((q / 64) % 8) 7) (fun h => hd_le 5 32192 (by decide) (by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1)),
        sh 1835000 rfl ((q / 2097152) % 8 != 0 && Nat.blt ((q / 262144) % 8) 7 && Nat.blt ((q / 8) % 8) 7) (fun h => hd_le 7 1835000 (by decide) (by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1)),
        sh 16515008 rfl (q / 16777216 != 0 && Nat.blt ((q / 262144) % 8) 7 && Nat.blt ((q / 64) % 8) 7) (fun h => hd_le 8 16515008 (by decide) (by simpa [hqm] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1))]
    simp only [Bool.and_assoc, Bool.and_comm (q % 8 != 0), Nat.reduceAdd]
  · intro q hq; have hok := hnp.2.2.1 _ hpred q hq; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    exact ⟨hok.1.1, hok.1.2, hok.2.symm⟩
  · rw [← hmass]
    have hsm : prev.sumMap (outMassUC limC) = ∑ k ∈ prev.keys, outMassUC limC k (prev.get k) := by
      simpa [BST.get_eq] using hpp.2.2.2.2.2 (outMassUC limC)
    rw [hsm, Finset.sum_image (fun a _ b _ h => by omega)]
    exact Finset.sum_congr rfl fun k hk => by
      have hu := safeUC9_uu_lt (huc_k k hk)
      simp [outMassUC, show (k + 1) % 8 ≠ 0 by omega]

theorem bst_stepV_fn_sound
    {f fNext : Multiset (Fin 3 × Fin 3) → ℕ} {prev : BST}
    (hprev : Inv9Fn f prev.keys prev.get) (isLast : Bool) (lim : ℕ)
    (hfNext : ∀ M, fNext M =
      if M.countP (·.1 = 2) ≤ (if isLast then 1 else lim) ∧
         M.countP (·.2 = 2) ≤ (if isLast then 1 else lim) ∧
         (isLast = true → ((2 : Fin 3), (2 : Fin 3)) ∉ M) then
        stB2 2 1 f M else 0)
    (next : BST) {sNext : ℕ}
    (hsortPrev : (BST.checkSortedSum false 0 false 0 prev).1 = true)
    (hsortNext : BST.checkSortedSum false 0 false 0 next = (true, sNext))
    (hpred : next.checkAll (fun k w => Safe9 k && (if isLast then okFinal9 k else okBound9 lim k) && predV prev k == w) = true)
    (hmass : prev.sumMap (outMassV isLast lim) = sNext) :
    Inv9Fn fNext next.keys next.get := by
  have hpp := BST.checkSortedSum_aux prev false 0 false 0 hsortPrev
  have hnp := BST.sorted_props hsortNext
  refine bst_stepFn_terms_sound hprev.1 stepVTerms (fun _ hk => stepVTerms_lt hk)
    (if isLast then okFinal9 else okBound9 lim)
    (fun q hq => by
      rw [hfNext, stV_eq_evalTerms hprev hq]
      cases isLast
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hok : okBound9 lim q = true
        · rw [if_pos hok, if_pos ⟨(okBound9_iff_countP lim q).mp hok |>.1, (okBound9_iff_countP lim q).mp hok |>.2, False.elim⟩]
        · rw [if_neg hok, if_neg fun hc => hok ((okBound9_iff_countP lim q).mpr ⟨hc.1, hc.2.1⟩)]
      · simp only [↓reduceIte]
        by_cases hok : okFinal9 q = true
        · have h' := (okFinal9_iff_countP q).mp hok
          rw [if_pos hok, if_pos ⟨h'.1, h'.2.1, fun _ => h'.2.2⟩]
        · rw [if_neg hok, if_neg fun hc => hok ((okFinal9_iff_countP q).mpr ⟨hc.1, hc.2.1, hc.2.2 trivial⟩)])
    (fun M h8 => by rw [hfNext, stB2_eq_zero_of_ge8 hprev 2 1 h8]; simp)
    (predV prev) (fun q hq => predV_sum_eq prev.keys prev.get hprev.1 hprev.2.1 q hq)
    (outMassV isLast lim) (fun k _ => outMassV_eq_terms isLast lim k _) next hsortNext ?_ ?_
  · intro q hq; have hok := hnp.2.2.1 _ hpred q hq; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    exact ⟨hok.1.1, by cases isLast <;> exact hok.1.2, hok.2.symm⟩
  · rw [← hmass]; simpa [BST.get_eq] using hpp.2.2.2.2.2 (outMassV isLast lim)

theorem rfFast_eq_prod (m r : ℕ) : rfFast m r = ∏ i ∈ Finset.range r, (m + i) := by
  induction r with
  | zero => simp [rfFast]
  | succ r ih => rw [rfFast, Finset.prod_range_succ, ih, Nat.mul_comm]

theorem factFast_eq (n : ℕ) : factFast n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [factFast, Nat.factorial_succ, ih]

noncomputable def rfH2 (m r : ℕ) : ℕ := ∏ i ∈ Finset.range r, (m + i)
noncomputable def coreH2 (a b c d x y : ℕ) : ℕ :=
  if a + y = d + x then a.factorial * d.factorial * rfH2 (a + 1 - x) c * rfH2 (a + y) b else 0
noncomputable def cwsH2 (a b c d x u v : ℕ) : ℕ :=
  if u + v = 0 then
    if a + b + c + d = 0 then 1
    else a * coreH2 (a - 1) b c d x 1 + b * coreH2 a (b - 1) c d x 1 +
         c * coreH2 a b (c - 1) d x 0 + d * coreH2 a b c (d - 1) x 0
  else coreH2 a b c d x u
noncomputable def clsH2 (M : Multiset (Fin 3 × Fin 3)) : ℕ :=
  let a := M.count (0, 0); let b := M.count (0, 1); let c := M.count (1, 0); let d := M.count (1, 1)
  let su := M.count (2, 0); let ut := M.count (0, 2); let sv := M.count (2, 1); let vt := M.count (1, 2)
  if a + b + c + d + su + ut + sv + vt = 0 then 0
  else if su + sv = 0 then
    if a + b + c + d + ut + vt = 1 then 1
    else a * cwsH2 (a - 1) b c d 0 ut vt + b * cwsH2 a (b - 1) c d 1 ut vt +
         c * cwsH2 a b (c - 1) d 0 ut vt + d * cwsH2 a b c (d - 1) 1 ut vt
  else cwsH2 a b c d sv ut vt

theorem coreFast_eq (a b c d x y : ℕ) : coreFast a b c d x y = coreH2 a b c d x y := by
  simp only [coreFast, coreH2, rfH2, beq_iff_eq, factFast_eq, rfFast_eq_prod]

theorem cwsFast_eq (a b c d x u v : ℕ) : cwsFast a b c d x u v = cwsH2 a b c d x u v := by
  simp only [cwsFast, cwsH2, beq_iff_eq, coreFast_eq]

theorem clsKey9_eq (k : ℕ) : clsKey9 k = clsH2 (ofKey9 k) := by
  unfold clsKey9 clsH2
  simp only [ofKey9_count, idx9, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num only
  simp only [Nat.div_one, beq_iff_eq, cwsFast_eq]

theorem K_eq_ofKey9 (k : ℕ) :
    (∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k / 8 ^ (3 * a.val + b.val)) % 8) (a, b)) = ofKey9 k := by
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ofKey9]
  norm_num only
  simp only [Nat.div_one, add_assoc]
theorem u0 : T0.checkAll (fun k _ => SafeUC9 k) = true := chk_u0_T0
theorem u2 : T2.checkAll (fun k _ => SafeUC9 k) = true := chk_u2_T2
theorem u4 : T4.checkAll (fun k _ => SafeUC9 k) = true := chk_u4_T4
theorem u6 : T6.checkAll (fun k _ => SafeUC9 k) = true := chk_u6_T6
theorem u8 : T8.checkAll (fun k _ => SafeUC9 k) = true := chk_u8_T8


theorem h3_inv_0 : Inv9Fn (dpH3 1) T0.keys T0.get := by
  refine ⟨fun k hk => by simp only [T0, BST.keys, Finset.mem_singleton] at hk; subst hk; decide,
    fun k hk => by simp only [T0, BST.keys, Finset.mem_singleton] at hk; rw [BST.get_eq]; simp [T0, BST.getAux_f, hk],
    ?_, fun M ⟨p, hp⟩ => by
      rw [dpH3]
      by_cases hc : M.countP (·.1 = 2) ≤ 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 0) ∧
          M.countP (·.2 = 2) ≤ 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 0) ∧ (0 = 16 → ((2 : Fin 3), (2 : Fin 3)) ∉ M)
      · rw [if_pos hc, if_pos rfl]
        by_cases hmem : ((0 : Fin 3), (1 : Fin 3)) ∈ M
        · rw [if_pos hmem, dpH3]
          have hne0 : M.erase (0, 1) ≠ 0 := fun heq => by
            have hc' := congrArg (Multiset.count p) heq
            by_cases hp01 : p = (0, 1)
            · subst hp01; rw [Multiset.count_erase_self, Multiset.count_zero] at hc'; omega
            · rw [Multiset.count_erase_of_ne hp01, Multiset.count_zero] at hc'; omega
          exact if_neg hne0
        · rw [if_neg hmem]
      · rw [if_neg hc]⟩
  intro k hk
  rw [dpH3]
  have hl0 : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 0) = 7 := by decide
  rw [hl0]
  by_cases hk8 : k = 8
  · subst hk8
    have hc1 : (ofKey9 8).countP (·.1 = (2 : Fin 3)) ≤ 7 := by rw [countP1_ofKey9]; omega
    have hc2 : (ofKey9 8).countP (·.2 = (2 : Fin 3)) ≤ 7 := by rw [countP2_ofKey9]; omega
    have hm : ((0 : Fin 3), (1 : Fin 3)) ∈ ofKey9 8 := by rw [← Multiset.count_pos, ofKey9_count, idx9]; decide
    have her : (ofKey9 8).erase (0, 1) = 0 := by
      rw [ofKey9_sub_digit (k := 8) (p := (0, 1)) (by decide)]; decide
    rw [if_pos ⟨hc1, hc2, fun h => absurd h (by decide)⟩, if_pos rfl, if_pos hm, her, dpH3]; decide
  · have hget0 : T0.get k = 0 := by rw [BST.get_eq]; simp [T0, BST.getAux_f, hk8]
    rw [hget0]
    by_cases hc : (ofKey9 k).countP (·.1 = 2) ≤ 7 ∧ (ofKey9 k).countP (·.2 = 2) ≤ 7 ∧ (0 = 16 → ((2 : Fin 3), (2 : Fin 3)) ∉ ofKey9 k)
    · rw [if_pos hc, if_pos rfl]
      by_cases hmem : ((0 : Fin 3), (1 : Fin 3)) ∈ ofKey9 k
      · rw [if_pos hmem, dpH3]
        have hne0 : (ofKey9 k).erase (0, 1) ≠ 0 := fun heq => hk8 (by
          have hpos : 0 < (k / 8 ^ idx9 (0, 1)) % 8 := by rw [← ofKey9_count, Multiset.count_pos]; exact hmem
          rw [ofKey9_sub_digit hpos] at heq
          have h0 : ofKey9 (k - 8 ^ idx9 (0, 1)) = ofKey9 0 := heq.trans (by decide : (0 : Multiset (Fin 3 × Fin 3)) = ofKey9 0)
          have hsub0 : k - 8 ^ idx9 (0, 1) = 0 := ofKey9_inj (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk) (by decide) h0
          have hle := pow8_le_of_digit_pos hpos
          rw [pow8_01] at hsub0 hle; omega)
        exact if_neg hne0
      · rw [if_neg hmem]
    · rw [if_neg hc]

theorem h3_inv_1 : Inv9Fn (dpH3 3) T1.keys T1.get := by
  have hlim0 : ∀ k ∈ T0.keys, okBound9 7 k = true := fun k hk => by
    simp only [T0, BST.keys, Finset.mem_singleton] at hk; subst hk; decide
  refine bst_stepUC_fn_sound (fU := dpH3 2) h3_inv_0 u0 7 7 hlim0 (fun M => ?_) (fun M => ?_) T1 (by rw [s0]) s1 p0 m0
  · rw [dpH3]
    have hl : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 1) = 7 := by decide
    rw [hl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, true_or, IsEmpty.forall_iff, and_true]
  · rw [dpH3]
    have hl : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 2) = 7 := by decide
    rw [hl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, true_or, IsEmpty.forall_iff, and_true]

theorem h3_inv_2 : Inv9Fn (dpH3 4) T2.keys T2.get := by
  refine bst_stepV_fn_sound h3_inv_1 false 6 (fun M => ?_) T2 (by rw [s1]) s2 p1 m1
  rw [dpH3]
  have hl : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 3) = 6 := by decide
  rw [hl]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, IsEmpty.forall_iff, and_true, Bool.false_eq_true]

theorem h3_inv_3 : Inv9Fn (dpH3 6) T3.keys T3.get := by
  have hlim2 : ∀ k ∈ T2.keys, okBound9 6 k = true := fun k hk => by
    have hok := (BST.sorted_props s2).2.2.1 _ p1 k hk; simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1.2
  refine bst_stepUC_fn_sound (fU := dpH3 5) h3_inv_2 u2 6 6 hlim2 (fun M => ?_) (fun M => ?_) T3 (by rw [s2]) s3 p2 m2
  · rw [dpH3]
    have hl : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 4) = 6 := by decide
    rw [hl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, true_or, or_true, IsEmpty.forall_iff, and_true]
  · rw [dpH3]
    have hl : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 5) = 6 := by decide
    rw [hl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, true_or, or_true, IsEmpty.forall_iff, and_true]

theorem h3_inv_4 : Inv9Fn (dpH3 7) T4.keys T4.get := by
  refine bst_stepV_fn_sound h3_inv_3 false 5 (fun M => ?_) T4 (by rw [s3]) s4 p3 m3
  rw [dpH3]
  have hl : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 6) = 5 := by decide
  rw [hl]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, IsEmpty.forall_iff, and_true, Bool.false_eq_true]

theorem h3_inv_5 : Inv9Fn (dpH3 9) T5.keys T5.get := by
  have hlim4 : ∀ k ∈ T4.keys, okBound9 5 k = true := fun k hk => by
    have hok := (BST.sorted_props s4).2.2.1 _ p3 k hk; simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1.2
  refine bst_stepUC_fn_sound (fU := dpH3 8) h3_inv_4 u4 5 5 hlim4 (fun M => ?_) (fun M => ?_) T5 (by rw [s4]) s5 p4 m4
  · rw [dpH3]
    have hl : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 7) = 5 := by decide
    rw [hl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, true_or, or_true, IsEmpty.forall_iff, and_true]
  · rw [dpH3]
    have hl : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 8) = 5 := by decide
    rw [hl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, true_or, or_true, IsEmpty.forall_iff, and_true]

theorem h3_inv_6 : Inv9Fn (dpH3 10) T6.keys T6.get := by
  refine bst_stepV_fn_sound h3_inv_5 false 4 (fun M => ?_) T6 (by rw [s5]) s6 p5 m5
  rw [dpH3]
  have hl : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 9) = 4 := by decide
  rw [hl]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, IsEmpty.forall_iff, and_true, Bool.false_eq_true]

theorem h3_inv_7 : Inv9Fn (dpH3 12) T7.keys T7.get := by
  have hlim6 : ∀ k ∈ T6.keys, okBound9 4 k = true := fun k hk => by
    have hok := (BST.sorted_props s6).2.2.1 _ p5 k hk; simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1.2
  refine bst_stepUC_fn_sound (fU := dpH3 11) h3_inv_6 u6 4 4 hlim6 (fun M => ?_) (fun M => ?_) T7 (by rw [s6]) s7 p6 m6
  · rw [dpH3]
    have hl : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 10) = 4 := by decide
    rw [hl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, true_or, or_true, IsEmpty.forall_iff, and_true]
  · rw [dpH3]
    have hl : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 11) = 4 := by decide
    rw [hl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, true_or, or_true, IsEmpty.forall_iff, and_true]

theorem h3_inv_8 : Inv9Fn (dpH3 13) T8.keys T8.get := by
  refine bst_stepV_fn_sound h3_inv_7 false 3 (fun M => ?_) T8 (by rw [s7]) s8 p7 m7
  rw [dpH3]
  have hl : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 12) = 3 := by decide
  rw [hl]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, IsEmpty.forall_iff, and_true, Bool.false_eq_true]

theorem h3_inv_9 : Inv9Fn (dpH3 15) T9.keys T9.get := by
  have hlim8 : ∀ k ∈ T8.keys, okBound9 3 k = true := fun k hk => by
    have hok := (BST.sorted_props s8).2.2.1 _ p7 k hk; simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1.2
  refine bst_stepUC_fn_sound (fU := dpH3 14) h3_inv_8 u8 3 3 hlim8 (fun M => ?_) (fun M => ?_) T9 (by rw [s8]) s9 p8 m8
  · rw [dpH3]
    have hl : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 13) = 3 := by decide
    rw [hl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, true_or, or_true, IsEmpty.forall_iff, and_true]
  · rw [dpH3]
    have hl : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 14) = 3 := by decide
    rw [hl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, true_or, or_true, IsEmpty.forall_iff, and_true]

theorem h3_inv_10 : Inv9Fn (dpH3 16) T10.keys T10.get := by
  refine bst_stepV_fn_sound h3_inv_9 false 2 (fun M => ?_) T10 (by rw [s9]) s10 p9 m9
  rw [dpH3]
  have hl : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 15) = 2 := by decide
  rw [hl]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, IsEmpty.forall_iff, and_true, Bool.false_eq_true]

theorem h3_inv_11 : Inv9Fn (dpH3 17) T11.keys T11.get := by
  refine bst_stepV_fn_sound h3_inv_10 true 1 (fun M => ?_) T11 (by rw [s10]) s11 p10 m10
  rw [dpH3]
  have hl : 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt 16) = 1 := by decide
  rw [hl]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, true_implies]

theorem h3_r1_h2_sum :
    ∑ k ∈ Finset.range 134217728,
      dpH3 17 (∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k / 8 ^ (3 * a.val + b.val)) % 8) (a, b)) *
        clsH2 (∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k / 8 ^ (3 * a.val + b.val)) % 8) (a, b)) =
    9055789968 := by
  have hsub : T11.keys ⊆ Finset.range 134217728 := fun k hk => Finset.mem_range.mpr (safe9_lt (h3_inv_11.1 k hk))
  have hcongr : (∑ k ∈ Finset.range 134217728,
      dpH3 17 (∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k / 8 ^ (3 * a.val + b.val)) % 8) (a, b)) *
        clsH2 (∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k / 8 ^ (3 * a.val + b.val)) % 8) (a, b))) =
      ∑ k ∈ Finset.range 134217728, T11.get k * clsKey9 k :=
    Finset.sum_congr rfl fun k hk => by
      rw [K_eq_ofKey9 k, h3_inv_11.2.2.1 k (Finset.mem_range.mp hk), clsKey9_eq k]
  rw [hcongr]
  rw [← Finset.sum_subset hsub (fun k _ hnot => by rw [h3_inv_11.2.1 k hnot, Nat.zero_mul])]
  rw [← (BST.sorted_props s11).2.2.2 (fun k w => w * clsKey9 k)]
  exact h3_eval

theorem h3_r1_h2_main : OMA.R_oeis_a179967_R1_H3_R1_H3_R1.H2 :=
  ⟨dpH3, ⟨fun M => by (conv_lhs => rw [dpH3]), fun s _ M => by (conv_lhs => rw [dpH3]); rfl⟩, h3_r1_h2_sum⟩

end A179967H3Cert

theorem A179967H3Cert.h3_r1_h3_r1_h2 : OMA.R_oeis_a179967_R1_H3_R1_H3_R1.H2 :=
  A179967H3Cert.h3_r1_h2_main
