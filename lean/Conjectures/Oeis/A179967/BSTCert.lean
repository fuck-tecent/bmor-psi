import Conjectures.Oeis.A179967.BSTCore
import Conjectures.Oeis.A179967.EulerClosure
import Conjectures.Oeis.A179967.DirPrefixDP

noncomputable section

namespace A179967BSTCore



noncomputable def BST.keys : BST → Finset ℕ
  | .e => ∅
  | .f k _ => {k}
  | .b k _ lt rt => insert k (lt.keys ∪ rt.keys)

noncomputable def BST.inBounds (hasLo : Bool) (lo : ℕ) (hasHi : Bool) (hi : ℕ) (x : ℕ) : Prop :=
  (hasLo = true → lo < x) ∧ (hasHi = true → x < hi)

theorem blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]

theorem okBounds_iff (hasLo : Bool) (lo : ℕ) (hasHi : Bool) (hi : ℕ) (k : ℕ) :
    ((!hasLo || Nat.blt lo k) && (!hasHi || Nat.blt k hi)) = true ↔ BST.inBounds hasLo lo hasHi hi k := by
  unfold BST.inBounds; cases hasLo <;> cases hasHi <;> simp

theorem BST.checkSortedSum_aux (t : BST) :
    ∀ (hasLo : Bool) (lo : ℕ) (hasHi : Bool) (hi : ℕ),
      (BST.checkSortedSum hasLo lo hasHi hi t).1 = true →
      (∀ x ∈ t.keys, BST.inBounds hasLo lo hasHi hi x) ∧
      (∀ q, ¬ BST.inBounds hasLo lo hasHi hi q → t.getAux q = 0) ∧
      (∀ q, q ∉ t.keys → t.getAux q = 0) ∧
      (∑ x ∈ t.keys, t.getAux x = (BST.checkSortedSum hasLo lo hasHi hi t).2) ∧
      (∀ P : ℕ → ℕ → Bool, t.checkAll P = true → ∀ x ∈ t.keys, P x (t.getAux x) = true) ∧
      (∀ f : ℕ → ℕ → ℕ, t.sumMap f = ∑ x ∈ t.keys, f x (t.getAux x)) := by
  induction t with
  | e =>
    intro _ _ _ _ _
    exact ⟨fun _ hx => False.elim (Finset.notMem_empty _ hx), fun _ _ => rfl, fun _ _ => rfl, rfl,
      fun _ _ _ hx => False.elim (Finset.notMem_empty _ hx), fun _ => rfl⟩
  | f k w =>
    intro hasLo lo hasHi hi hok
    have hkb := (okBounds_iff hasLo lo hasHi hi k).mp hok
    refine ⟨fun x hx => by rw [BST.keys, Finset.mem_singleton] at hx; exact hx ▸ hkb,
      fun q hq => by simp [BST.getAux_f, show q ≠ k from fun h => hq (h ▸ hkb)],
      fun q hq => by simp [BST.getAux_f, show q ≠ k from fun h => hq (by simp [BST.keys, h])],
      by simp [BST.keys, BST.getAux_f, BST.checkSortedSum],
      fun P hP x hx => by rw [BST.keys, Finset.mem_singleton] at hx; subst hx; simpa [BST.checkAll, BST.getAux_f] using hP,
      fun f => by simp [BST.sumMap, BST.keys, BST.getAux_f]⟩
  | b k w lt rt ihl ihr =>
    intro hasLo lo hasHi hi hok
    unfold BST.checkSortedSum at hok ⊢
    rcases hl_eq : BST.checkSortedSum hasLo lo true k lt with ⟨okL, sL⟩
    rcases hr_eq : BST.checkSortedSum true k hasHi hi rt with ⟨okR, sR⟩
    dsimp only at hok ⊢; simp only [Bool.and_eq_true] at hok
    have hkb := (okBounds_iff hasLo lo hasHi hi k).mp (by simp [hok.1.1.1, hok.1.1.2])
    have ⟨hl_bnd, hl_out, hl_nm, hl_sum, hl_all, hl_map⟩ := ihl hasLo lo true k hok.1.2
    have ⟨hr_bnd, hr_out, hr_nm, hr_sum, hr_all, hr_map⟩ := ihr true k hasHi hi hok.2
    rw [hl_eq] at hl_sum; rw [hr_eq] at hr_sum; dsimp only at hl_sum hr_sum
    have hk_nl : k ∉ lt.keys := fun hm => by have := (hl_bnd k hm).2 rfl; omega
    have hk_nr : k ∉ rt.keys := fun hm => by have := (hr_bnd k hm).1 rfl; omega
    have hdisj : Disjoint lt.keys rt.keys := Finset.disjoint_left.mpr fun x hl hr => by
      have := (hl_bnd x hl).2 rfl; have := (hr_bnd x hr).1 rfl; omega
    have hget_k : (BST.b k w lt rt).getAux k = w := by simp [BST.getAux_b]
    have hget_l : ∀ x ∈ lt.keys, (BST.b k w lt rt).getAux x = lt.getAux x := fun x hx => by
      have hlt := (hl_bnd x hx).2 rfl
      simp [BST.getAux_b, show x ≠ k by omega, (blt_iff x k).mpr hlt]
    have hget_r : ∀ x ∈ rt.keys, (BST.b k w lt rt).getAux x = rt.getAux x := fun x hx => by
      have hgt := (hr_bnd x hx).1 rfl
      have hbf : Nat.blt x k = false := by cases hb : Nat.blt x k with | false => rfl | true => have := (blt_iff x k).mp hb; omega
      simp [BST.getAux_b, show x ≠ k by omega, hbf]
    have hk_nu : k ∉ lt.keys ∪ rt.keys := by simp [Finset.mem_union, hk_nl, hk_nr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [BST.keys, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hxl | hxr
      · exact hkb
      · exact ⟨(hl_bnd x hxl).1, fun hh => Nat.lt_trans ((hl_bnd x hxl).2 rfl) (hkb.2 hh)⟩
      · exact ⟨fun hl => Nat.lt_trans (hkb.1 hl) ((hr_bnd x hxr).1 rfl), (hr_bnd x hxr).2⟩
    · intro q hq; have hne : q ≠ k := fun h => hq (h ▸ hkb)
      rw [BST.getAux_b]; simp only [beq_iff_eq, hne, ↓reduceIte]
      split_ifs with hlt
      · exact hl_out q fun ⟨h1, _⟩ => hq ⟨h1, fun hh => Nat.lt_trans ((blt_iff q k).mp hlt) (hkb.2 hh)⟩
      · have hgt : k < q := by have : ¬ q < k := fun h => hlt ((blt_iff q k).mpr h); omega
        exact hr_out q fun ⟨_, h2⟩ => hq ⟨fun hl => Nat.lt_trans (hkb.1 hl) hgt, h2⟩
    · intro q hq; rw [BST.keys, Finset.mem_insert, Finset.mem_union, not_or, not_or] at hq
      rw [BST.getAux_b]; simp only [beq_iff_eq, hq.1, ↓reduceIte]; split_ifs
      · exact hl_nm q hq.2.1
      · exact hr_nm q hq.2.2
    · rw [BST.keys, Finset.sum_insert hk_nu, Finset.sum_union hdisj, hget_k,
        Finset.sum_congr rfl hget_l, Finset.sum_congr rfl hget_r, hl_sum, hr_sum]; omega
    · intro P hP x hx; simp only [BST.checkAll, Bool.and_eq_true] at hP
      rw [BST.keys, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hxl | hxr
      · rw [hget_k]; exact hP.1.1
      · rw [hget_l x hxl]; exact hl_all P hP.1.2 x hxl
      · rw [hget_r x hxr]; exact hr_all P hP.2 x hxr
    · intro f
      have hL : ∑ x ∈ lt.keys, f x ((BST.b k w lt rt).getAux x) = ∑ x ∈ lt.keys, f x (lt.getAux x) :=
        Finset.sum_congr rfl fun x hx => by rw [hget_l x hx]
      have hR : ∑ x ∈ rt.keys, f x ((BST.b k w lt rt).getAux x) = ∑ x ∈ rt.keys, f x (rt.getAux x) :=
        Finset.sum_congr rfl fun x hx => by rw [hget_r x hx]
      rw [BST.sumMap, BST.keys, Finset.sum_insert hk_nu, Finset.sum_union hdisj, hget_k, hL, hR, hl_map f, hr_map f]; omega

theorem BST.sorted_props {t : BST} {s : ℕ}
    (h : BST.checkSortedSum false 0 false 0 t = (true, s)) :
    (∀ q, q ∉ t.keys → t.get q = 0) ∧
    (∑ x ∈ t.keys, t.get x = s) ∧
    (∀ P : ℕ → ℕ → Bool, t.checkAll P = true → ∀ x ∈ t.keys, P x (t.get x) = true) ∧
    (∀ f : ℕ → ℕ → ℕ, t.sumMap f = ∑ x ∈ t.keys, f x (t.get x)) := by
  have h1 := BST.checkSortedSum_aux t false 0 false 0 (by rw [h])
  rw [h] at h1; dsimp only at h1
  exact ⟨fun q hq => by rw [BST.get_eq]; exact h1.2.2.1 q hq,
    by simpa [BST.get_eq] using h1.2.2.2.1,
    fun P hP x hx => by rw [BST.get_eq]; exact h1.2.2.2.2.1 P hP x hx,
    fun f => by simpa [BST.get_eq] using h1.2.2.2.2.2 f⟩

end A179967BSTCore

namespace A179967BSTCert

open A179967BSTCore
open A179967EulerClosure
open A179967DirPrefixDP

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

theorem multiset_sum_map_eq_sum_univ {β : Type*} [Fintype β] [DecidableEq β]
    (M : Multiset β) (h : β → ℕ) : (M.map h).sum = ∑ x : β, M.count x * h x := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    have hsplit : ∑ x : β, (a ::ₘ s).count x * h x =
        ∑ x : β, ((if x = a then 1 else 0) * h x + s.count x * h x) :=
      Finset.sum_congr rfl fun x _ => by rw [Multiset.count_cons, Nat.add_mul, Nat.add_comm]
    rw [hsplit, Finset.sum_add_distrib]; congr 1
    have hite : (∑ x : β, (if x = a then 1 else 0) * h x) = ∑ x : β, if x = a then h x else 0 :=
      Finset.sum_congr rfl fun x _ => by by_cases hx : x = a <;> simp [hx]
    rw [hite, Finset.sum_ite_eq']; simp

theorem count_map_eq_sum_univ {β γ : Type*} [Fintype β] [DecidableEq β] [DecidableEq γ]
    (M : Multiset β) (f : β → γ) (y : γ) :
    (M.map f).count y = ∑ x : β, if f x = y then M.count x else 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.count_cons, ih]
    have hsplit : (∑ x : β, if f x = y then (a ::ₘ s).count x else 0) =
        (∑ x : β, if f x = y then (if x = a then 1 else 0) else 0) +
        (∑ x : β, if f x = y then s.count x else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by
        rw [Multiset.count_cons]
        by_cases hfx : f x = y <;> simp [hfx]
        by_cases hxa : x = a <;> simp [hxa, Nat.add_comm]
    rw [hsplit, Nat.add_comm]; congr 1
    have hite : (∑ x : β, if f x = y then (if x = a then 1 else 0) else 0) =
        ∑ x : β, if x = a then (if f x = y then 1 else 0) else 0 :=
      Finset.sum_congr rfl fun x _ => by by_cases hxa : x = a <;> by_cases hfx : f x = y <;> simp [hxa, hfx]
    rw [hite, Finset.sum_ite_eq']; simp [eq_comm]

-- 3-color (Fin 3: 0 = U, 1 = V, 2 = C) 27-bit packed key representation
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

theorem countHead2_ofKey9 (k : ℕ) :
    countHead (2 : Fin 3) (ofKey9 k) = (k / 262144) % 8 + (k / 2097152) % 8 + (k / 16777216) % 8 := by
  unfold countHead countPredHead ofKey9; simp [Multiset.filter_add, card_filter_replicate]

theorem countTail2_ofKey9 (k : ℕ) :
    countTail (2 : Fin 3) (ofKey9 k) = (k / 64) % 8 + (k / 32768) % 8 + (k / 16777216) % 8 := by
  unfold countTail countPredTail ofKey9; simp [Multiset.filter_add, card_filter_replicate]

theorem okBound9_eq (lim k : ℕ) :
    okBound9 lim k = decide (countHead (2 : Fin 3) (ofKey9 k) ≤ lim ∧ countTail (2 : Fin 3) (ofKey9 k) ≤ lim) := by
  unfold okBound9; rw [countHead2_ofKey9, countTail2_ofKey9, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]

theorem okFinal9_eq (k : ℕ) :
    okFinal9 k = decide (countHead (2 : Fin 3) (ofKey9 k) ≤ 1 ∧ countTail (2 : Fin 3) (ofKey9 k) ≤ 1 ∧
      ((2 : Fin 3), (2 : Fin 3)) ∉ ofKey9 k) := by
  unfold okFinal9; rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, decide_eq_true_eq,
    countHead2_ofKey9, countTail2_ofKey9, ← Multiset.count_eq_zero, ofKey9_count, idx9, Fin.val_two]
  norm_num only; omega

noncomputable def infoC (a : Fin 3) : Bool × Fin 3 := (a == 0, a)
noncomputable def infoV (a : Fin 3) : Bool × Fin 3 := (a == 2, a)
noncomputable def infoU (a : Fin 3) : Bool × Fin 3 := (false, a)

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

noncomputable def stepXTerms (k : ℕ) : List (ℕ × ℕ) :=
  let uc := (k / 64) % 8; let vc := (k / 32768) % 8
  let cu := (k / 262144) % 8; let cv := (k / 2097152) % 8; let cc := (k / 16777216) % 8
  let diag := cc * ((cc - 1) + cu + cv + uc + vc)
  [(k + 8, 1), (k - 14680064, cc), (k - 56, uc), (k - 28672, vc),
   (k - 262143, cu), (k - 2097144, cv), (k - 16777152, cc), (k - 16777216, diag),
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

theorem ofKey9_mrg_same {k : ℕ} {p : Fin 3 × Fin 3} (h : 1 < (k / 8 ^ idx9 p) % 8) :
    p ::ₘ ((ofKey9 k).erase p).erase p = ofKey9 (k - 8 ^ idx9 p) := by
  have h1 : 0 < (k / 8 ^ idx9 p) % 8 := by omega
  have hmem : p ∈ (ofKey9 k).erase p := by
    rw [← Multiset.count_pos, Multiset.count_erase_self, ofKey9_count]; omega
  rw [Multiset.cons_erase hmem, ofKey9_sub_digit h1]

theorem ofKey9_mrg_cancel_l {k : ℕ} {p1 p2 : Fin 3 × Fin 3} (hne : p1 ≠ p2)
    (h1 : 0 < (k / 8 ^ idx9 p1) % 8) (h2 : 0 < (k / 8 ^ idx9 p2) % 8) :
    p2 ::ₘ ((ofKey9 k).erase p1).erase p2 = ofKey9 (k - 8 ^ idx9 p1) := by
  have hmem : p2 ∈ (ofKey9 k).erase p1 := by
    rw [← Multiset.count_pos, Multiset.count_erase_of_ne (Ne.symm hne), ofKey9_count]; omega
  rw [Multiset.cons_erase hmem, ofKey9_sub_digit h1]

theorem ofKey9_mrg_cancel_r {k : ℕ} {p1 p2 : Fin 3 × Fin 3} (hne : p1 ≠ p2)
    (h1 : 0 < (k / 8 ^ idx9 p1) % 8) (h2 : 0 < (k / 8 ^ idx9 p2) % 8) :
    p1 ::ₘ ((ofKey9 k).erase p1).erase p2 = ofKey9 (k - 8 ^ idx9 p2) := by
  rw [Multiset.erase_comm]
  exact ofKey9_mrg_cancel_l (Ne.symm hne) h2 h1

-- General rawTransitions expansion on Fin 3 × Fin 3 for single active color `act` and new colors `nwH, nwT`
theorem rawTransitions_fin3_count (act nwH nwT : Fin 3) (M M' : Multiset (Fin 3 × Fin 3)) :
    (rawTransitions (fun a => (a == act, a)) (fun a => (a == act, a)) nwH nwT M).count M' =
      (if (nwH, nwT) ::ₘ M = M' then 1 else 0) +
      (∑ x : Fin 3 × Fin 3, if (x.1, nwT) ::ₘ M.erase x = M' then (if x.2 = act then M.count x else 0) else 0) +
      (∑ x : Fin 3 × Fin 3, if (nwH, x.2) ::ₘ M.erase x = M' then (if x.1 = act then M.count x else 0) else 0) +
      (∑ x : Fin 3 × Fin 3, ∑ y : Fin 3 × Fin 3,
        if x.2 = act ∧ y.1 = act ∧ (x.1, y.2) ::ₘ (M.erase x).erase y = M' then
          M.count x * (if y = x then M.count x - 1 else M.count y) else 0) := by
  unfold rawTransitions
  have hrem : (fun p : Fin 3 × Fin 3 => (p.1, p.2)) = id := rfl
  simp only [hrem, Multiset.map_id, Multiset.count_add]
  rw [multisetSelectOne_eq_map, multisetSelectTwo_eq_bind]
  have h1 : ({(nwH, nwT) ::ₘ M} : Multiset (Multiset (Fin 3 × Fin 3))).count M' =
      if (nwH, nwT) ::ₘ M = M' then 1 else 0 := by
    rw [Multiset.count_singleton]; by_cases h : (nwH, nwT) ::ₘ M = M' <;> simp [h, Ne.symm]
  have h2 : (((M.map (fun x => (x, M.erase x))).filter (fun p => (p.1.2 == act) = true)).map
      (fun p => (p.1.1, nwT) ::ₘ p.2)).count M' =
      ∑ x : Fin 3 × Fin 3, if (x.1, nwT) ::ₘ M.erase x = M' then (if x.2 = act then M.count x else 0) else 0 := by
    have hf : ((M.map (fun x => (x, M.erase x))).filter (fun p => (p.1.2 == act) = true)).map
        (fun p => (p.1.1, nwT) ::ₘ p.2) = (M.filter (fun x => x.2 = act)).map (fun x => (x.1, nwT) ::ₘ M.erase x) := by
      rw [Multiset.filter_map, Multiset.map_map]; congr 1
    rw [hf, count_map_eq_sum_univ]
    exact Finset.sum_congr rfl fun x _ => by rw [Multiset.count_filter]
  have h3 : (((M.map (fun x => (x, M.erase x))).filter (fun p => (p.1.1 == act) = true)).map
      (fun p => (nwH, p.1.2) ::ₘ p.2)).count M' =
      ∑ x : Fin 3 × Fin 3, if (nwH, x.2) ::ₘ M.erase x = M' then (if x.1 = act then M.count x else 0) else 0 := by
    have hf : ((M.map (fun x => (x, M.erase x))).filter (fun p => (p.1.1 == act) = true)).map
        (fun p => (nwH, p.1.2) ::ₘ p.2) = (M.filter (fun x => x.1 = act)).map (fun x => (nwH, x.2) ::ₘ M.erase x) := by
      rw [Multiset.filter_map, Multiset.map_map]; congr 1
    rw [hf, count_map_eq_sum_univ]
    exact Finset.sum_congr rfl fun x _ => by rw [Multiset.count_filter]
  have h4 : ((((M.bind (fun x => (M.erase x).map (fun y => (x, y, (M.erase x).erase y)))).filter
      (fun p => (p.1.2 == act) = true ∧ (p.2.1.1 == act) = true)).map
      (fun p => (p.1.1, p.2.1.2) ::ₘ p.2.2)).count M') =
      ∑ x : Fin 3 × Fin 3, ∑ y : Fin 3 × Fin 3,
        if x.2 = act ∧ y.1 = act ∧ (x.1, y.2) ::ₘ (M.erase x).erase y = M' then
          M.count x * (if y = x then M.count x - 1 else M.count y) else 0 := by
    rw [Multiset.filter_bind, Multiset.map_bind, Multiset.count_bind, multiset_sum_map_eq_sum_univ]
    apply Finset.sum_congr rfl; intro x _
    rw [Multiset.filter_map, Multiset.map_map, count_map_eq_sum_univ, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    simp only [Function.comp_def, beq_iff_eq]
    by_cases hcond : x.2 = act ∧ y.1 = act
    · by_cases hm : (x.1, y.2) ::ₘ (M.erase x).erase y = M'
      · simp only [hcond, hm, and_self, ↓reduceIte, Multiset.count_filter]; congr 1
        by_cases hyx : y = x
        · subst hyx; simp [Multiset.count_erase_self]
        · simp [hyx, Multiset.count_erase_of_ne hyx]
      · simp [hcond, hm]
    · simp only [hcond, ↓reduceIte, Multiset.count_filter]
      by_cases hm : (x.1, y.2) ::ₘ (M.erase x).erase y = M'
      · simp [hm, hcond]
      · simp [hm]
  rw [h1, h2, h3, h4]

theorem ite_swap_m {M' a b : Multiset (Fin 3 × Fin 3)} {c : ℕ} (hab : 0 < c → a = b) :
    (if a = M' then c else 0) = (if b = M' then c else 0) := by
  by_cases hc : c = 0 <;> [simp [hc]; rw [hab (Nat.pos_of_ne_zero hc)]]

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

theorem ofKey9_rep_up {k : ℕ} (hk : Safe9 k = true) {p1 p2 : Fin 3 × Fin 3}
    (hlt : idx9 p1 < idx9 p2) (h1 : 0 < (k / 8 ^ idx9 p1) % 8) :
    p2 ::ₘ (ofKey9 k).erase p1 = ofKey9 (k + (8 ^ idx9 p2 - 8 ^ idx9 p1)) := by
  have hle := pow8_le_of_digit_pos h1
  have hpw : 8 ^ idx9 p1 ≤ 8 ^ idx9 p2 := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hlt)
  rw [show k + (8 ^ idx9 p2 - 8 ^ idx9 p1) = k - 8 ^ idx9 p1 + 8 ^ idx9 p2 by omega]
  exact ofKey9_rep h1 (safe9_digit_lt hk p2)

theorem ofKey9_rep_dn {k : ℕ} (hk : Safe9 k = true) {p1 p2 : Fin 3 × Fin 3}
    (hlt : idx9 p2 < idx9 p1) (h1 : 0 < (k / 8 ^ idx9 p1) % 8) :
    p2 ::ₘ (ofKey9 k).erase p1 = ofKey9 (k - (8 ^ idx9 p1 - 8 ^ idx9 p2)) := by
  have hle := pow8_le_of_digit_pos h1
  have hpw : 8 ^ idx9 p2 ≤ 8 ^ idx9 p1 := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hlt)
  rw [nat_sub_sub_eq hle hpw]
  exact ofKey9_rep h1 (safe9_digit_lt hk p2)

theorem ofKey9_mrg_up {k : ℕ} (hk : Safe9 k = true) {p1 p2 p3 : Fin 3 × Fin 3}
    (h12 : p1 ≠ p2) (hge : 8 ^ idx9 p1 + 8 ^ idx9 p2 ≤ 8 ^ idx9 p3)
    (hpos : 0 < (k / 8 ^ idx9 p1) % 8 * ((k / 8 ^ idx9 p2) % 8)) :
    p3 ::ₘ ((ofKey9 k).erase p1).erase p2 = ofKey9 (k + (8 ^ idx9 p3 - 8 ^ idx9 p1 - 8 ^ idx9 p2)) := by
  have h1 := Nat.pos_of_mul_pos_right hpos; have h2 := Nat.pos_of_mul_pos_left hpos
  have hle := pow8_add_le_of_digits_pos h12 h1 h2
  rw [show k + (8 ^ idx9 p3 - 8 ^ idx9 p1 - 8 ^ idx9 p2) = k - 8 ^ idx9 p1 - 8 ^ idx9 p2 + 8 ^ idx9 p3 by omega]
  exact ofKey9_mrg_ne h12 h1 h2 (safe9_digit_lt hk p3)

theorem ofKey9_mrg_dn {k : ℕ} (hk : Safe9 k = true) {p1 p2 p3 : Fin 3 × Fin 3}
    (h12 : p1 ≠ p2) (hge : 8 ^ idx9 p3 ≤ 8 ^ idx9 p1 + 8 ^ idx9 p2)
    (hpos : 0 < (k / 8 ^ idx9 p1) % 8 * ((k / 8 ^ idx9 p2) % 8)) :
    p3 ::ₘ ((ofKey9 k).erase p1).erase p2 = ofKey9 (k - (8 ^ idx9 p1 + 8 ^ idx9 p2 - 8 ^ idx9 p3)) := by
  have h1 := Nat.pos_of_mul_pos_right hpos; have h2 := Nat.pos_of_mul_pos_left hpos
  have hle := pow8_add_le_of_digits_pos h12 h1 h2
  rw [nat_sub_sub_eq hle hge, Nat.sub_add_eq]
  exact ofKey9_mrg_ne h12 h1 h2 (safe9_digit_lt hk p3)

theorem stepC_count_eq {k : ℕ} (hk : Safe9 k = true) (M' : Multiset (Fin 3 × Fin 3)) :
    (rawTransitions infoC infoC 2 2 (ofKey9 k)).count M' =
      ((stepCTerms k).map (fun p => if ofKey9 p.1 = M' then p.2 else 0)).sum := by
  change (rawTransitions (fun a => (a == 0, a)) (fun a => (a == 0, a)) 2 2 (ofKey9 k)).count M' = _
  rw [rawTransitions_fin3_count]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue, ofKey9_count, idx9,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq, Prod.mk.injEq, false_and, and_false,
    true_and, and_true, ↓reduceIte, ite_self, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.pow_zero, Nat.div_one]
  norm_num only
  rw [ite_swap_m (a := (2, 2) ::ₘ ofKey9 k) (b := ofKey9 (k + 16777216)) (fun _ => by simpa [idx9] using ofKey9_add_digit (k := k) (p := (2, 2)) (safe9_digit_lt hk (2, 2))),
      ite_swap_m (a := (0, 2) ::ₘ (ofKey9 k).erase (0, 0)) (b := ofKey9 (k + 63)) (fun h => by simpa [idx9] using ofKey9_rep_up hk (p1 := (0, 0)) (p2 := (0, 2)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (1, 2) ::ₘ (ofKey9 k).erase (1, 0)) (b := ofKey9 (k + 32256)) (fun h => by simpa [idx9] using ofKey9_rep_up hk (p1 := (1, 0)) (p2 := (1, 2)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (2, 2) ::ₘ (ofKey9 k).erase (2, 0)) (b := ofKey9 (k + 16515072)) (fun h => by simpa [idx9] using ofKey9_rep_up hk (p1 := (2, 0)) (p2 := (2, 2)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (2, 0) ::ₘ (ofKey9 k).erase (0, 0)) (b := ofKey9 (k + 262143)) (fun h => by simpa [idx9] using ofKey9_rep_up hk (p1 := (0, 0)) (p2 := (2, 0)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (2, 1) ::ₘ (ofKey9 k).erase (0, 1)) (b := ofKey9 (k + 2097144)) (fun h => by simpa [idx9] using ofKey9_rep_up hk (p1 := (0, 1)) (p2 := (2, 1)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (2, 2) ::ₘ (ofKey9 k).erase (0, 2)) (b := ofKey9 (k + 16777152)) (fun h => by simpa [idx9] using ofKey9_rep_up hk (p1 := (0, 2)) (p2 := (2, 2)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (0, 0) ::ₘ ((ofKey9 k).erase (0, 0)).erase (0, 0)) (b := ofKey9 (k - 1)) (fun h => by simpa [idx9] using ofKey9_mrg_same (k := k) (p := (0, 0)) (by simp only [idx9, Fin.val_zero, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.div_one]; have := Nat.pos_of_mul_pos_left h; omega)),
      ite_swap_m (a := (0, 1) ::ₘ ((ofKey9 k).erase (0, 0)).erase (0, 1)) (b := ofKey9 (k - 1)) (fun h => by simpa [idx9] using ofKey9_mrg_cancel_l (k := k) (p1 := (0, 0)) (p2 := (0, 1)) (by decide) (by simp [idx9]; exact Nat.pos_of_mul_pos_right h) (by simp [idx9]; exact Nat.pos_of_mul_pos_left h)),
      ite_swap_m (a := (0, 2) ::ₘ ((ofKey9 k).erase (0, 0)).erase (0, 2)) (b := ofKey9 (k - 1)) (fun h => by simpa [idx9] using ofKey9_mrg_cancel_l (k := k) (p1 := (0, 0)) (p2 := (0, 2)) (by decide) (by simp [idx9]; exact Nat.pos_of_mul_pos_right h) (by simp [idx9]; exact Nat.pos_of_mul_pos_left h)),
      ite_swap_m (a := (1, 0) ::ₘ ((ofKey9 k).erase (1, 0)).erase (0, 0)) (b := ofKey9 (k - 1)) (fun h => by simpa [idx9] using ofKey9_mrg_cancel_r (k := k) (p1 := (1, 0)) (p2 := (0, 0)) (by decide) (by simp [idx9]; exact Nat.pos_of_mul_pos_right h) (by simp [idx9]; exact Nat.pos_of_mul_pos_left h)),
      ite_swap_m (a := (1, 1) ::ₘ ((ofKey9 k).erase (1, 0)).erase (0, 1)) (b := ofKey9 (k + 3576)) (fun h => by simpa [idx9] using ofKey9_mrg_up hk (p1 := (1, 0)) (p2 := (0, 1)) (p3 := (1, 1)) (by decide) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (1, 2) ::ₘ ((ofKey9 k).erase (1, 0)).erase (0, 2)) (b := ofKey9 (k + 32192)) (fun h => by simpa [idx9] using ofKey9_mrg_up hk (p1 := (1, 0)) (p2 := (0, 2)) (p3 := (1, 2)) (by decide) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (2, 0) ::ₘ ((ofKey9 k).erase (2, 0)).erase (0, 0)) (b := ofKey9 (k - 1)) (fun h => by simpa [idx9] using ofKey9_mrg_cancel_r (k := k) (p1 := (2, 0)) (p2 := (0, 0)) (by decide) (by simp [idx9]; exact Nat.pos_of_mul_pos_right h) (by simp [idx9]; exact Nat.pos_of_mul_pos_left h)),
      ite_swap_m (a := (2, 1) ::ₘ ((ofKey9 k).erase (2, 0)).erase (0, 1)) (b := ofKey9 (k + 1835000)) (fun h => by simpa [idx9] using ofKey9_mrg_up hk (p1 := (2, 0)) (p2 := (0, 1)) (p3 := (2, 1)) (by decide) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (2, 2) ::ₘ ((ofKey9 k).erase (2, 0)).erase (0, 2)) (b := ofKey9 (k + 16515008)) (fun h => by simpa [idx9] using ofKey9_mrg_up hk (p1 := (2, 0)) (p2 := (0, 2)) (p3 := (2, 2)) (by decide) (by decide) (by simpa [idx9] using h))]
  unfold stepCTerms
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  by_cases hm : ofKey9 (k - 1) = M' <;> simp only [hm, ↓reduceIte] <;> ring

theorem stepV_count_eq {k : ℕ} (hk : Safe9 k = true) (M' : Multiset (Fin 3 × Fin 3)) :
    (rawTransitions infoV infoV 1 1 (ofKey9 k)).count M' =
      ((stepVTerms k).map (fun p => if ofKey9 p.1 = M' then p.2 else 0)).sum := by
  change (rawTransitions (fun a => (a == 2, a)) (fun a => (a == 2, a)) 1 1 (ofKey9 k)).count M' = _
  rw [rawTransitions_fin3_count]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue, ofKey9_count, idx9,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq, Prod.mk.injEq, false_and, and_false,
    true_and, and_true, ↓reduceIte, ite_self, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.pow_zero, Nat.div_one]
  norm_num only
  rw [ite_swap_m (a := (1, 1) ::ₘ ofKey9 k) (b := ofKey9 (k + 4096)) (fun _ => by simpa [idx9] using ofKey9_add_digit (k := k) (p := (1, 1)) (safe9_digit_lt hk (1, 1))),
      ite_swap_m (a := (0, 1) ::ₘ (ofKey9 k).erase (0, 2)) (b := ofKey9 (k - 56)) (fun h => by simpa [idx9] using ofKey9_rep_dn hk (p1 := (0, 2)) (p2 := (0, 1)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (1, 1) ::ₘ (ofKey9 k).erase (1, 2)) (b := ofKey9 (k - 28672)) (fun h => by simpa [idx9] using ofKey9_rep_dn hk (p1 := (1, 2)) (p2 := (1, 1)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (2, 1) ::ₘ (ofKey9 k).erase (2, 2)) (b := ofKey9 (k - 14680064)) (fun h => by simpa [idx9] using ofKey9_rep_dn hk (p1 := (2, 2)) (p2 := (2, 1)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (1, 0) ::ₘ (ofKey9 k).erase (2, 0)) (b := ofKey9 (k - 261632)) (fun h => by simpa [idx9] using ofKey9_rep_dn hk (p1 := (2, 0)) (p2 := (1, 0)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (1, 1) ::ₘ (ofKey9 k).erase (2, 1)) (b := ofKey9 (k - 2093056)) (fun h => by simpa [idx9] using ofKey9_rep_dn hk (p1 := (2, 1)) (p2 := (1, 1)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (1, 2) ::ₘ (ofKey9 k).erase (2, 2)) (b := ofKey9 (k - 16744448)) (fun h => by simpa [idx9] using ofKey9_rep_dn hk (p1 := (2, 2)) (p2 := (1, 2)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (0, 0) ::ₘ ((ofKey9 k).erase (0, 2)).erase (2, 0)) (b := ofKey9 (k - 262207)) (fun h => by simpa [idx9] using ofKey9_mrg_dn hk (p1 := (0, 2)) (p2 := (2, 0)) (p3 := (0, 0)) (by decide) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (0, 1) ::ₘ ((ofKey9 k).erase (0, 2)).erase (2, 1)) (b := ofKey9 (k - 2097208)) (fun h => by simpa [idx9] using ofKey9_mrg_dn hk (p1 := (0, 2)) (p2 := (2, 1)) (p3 := (0, 1)) (by decide) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (0, 2) ::ₘ ((ofKey9 k).erase (0, 2)).erase (2, 2)) (b := ofKey9 (k - 16777216)) (fun h => by simpa [idx9] using ofKey9_mrg_cancel_r (k := k) (p1 := (0, 2)) (p2 := (2, 2)) (by decide) (by simp [idx9]; exact Nat.pos_of_mul_pos_right h) (by simp [idx9]; exact Nat.pos_of_mul_pos_left h)),
      ite_swap_m (a := (1, 0) ::ₘ ((ofKey9 k).erase (1, 2)).erase (2, 0)) (b := ofKey9 (k - 294400)) (fun h => by simpa [idx9] using ofKey9_mrg_dn hk (p1 := (1, 2)) (p2 := (2, 0)) (p3 := (1, 0)) (by decide) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (1, 1) ::ₘ ((ofKey9 k).erase (1, 2)).erase (2, 1)) (b := ofKey9 (k - 2125824)) (fun h => by simpa [idx9] using ofKey9_mrg_dn hk (p1 := (1, 2)) (p2 := (2, 1)) (p3 := (1, 1)) (by decide) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (1, 2) ::ₘ ((ofKey9 k).erase (1, 2)).erase (2, 2)) (b := ofKey9 (k - 16777216)) (fun h => by simpa [idx9] using ofKey9_mrg_cancel_r (k := k) (p1 := (1, 2)) (p2 := (2, 2)) (by decide) (by simp [idx9]; exact Nat.pos_of_mul_pos_right h) (by simp [idx9]; exact Nat.pos_of_mul_pos_left h)),
      ite_swap_m (a := (2, 0) ::ₘ ((ofKey9 k).erase (2, 2)).erase (2, 0)) (b := ofKey9 (k - 16777216)) (fun h => by simpa [idx9] using ofKey9_mrg_cancel_l (k := k) (p1 := (2, 2)) (p2 := (2, 0)) (by decide) (by simp [idx9]; exact Nat.pos_of_mul_pos_right h) (by simp [idx9]; exact Nat.pos_of_mul_pos_left h)),
      ite_swap_m (a := (2, 1) ::ₘ ((ofKey9 k).erase (2, 2)).erase (2, 1)) (b := ofKey9 (k - 16777216)) (fun h => by simpa [idx9] using ofKey9_mrg_cancel_l (k := k) (p1 := (2, 2)) (p2 := (2, 1)) (by decide) (by simp [idx9]; exact Nat.pos_of_mul_pos_right h) (by simp [idx9]; exact Nat.pos_of_mul_pos_left h)),
      ite_swap_m (a := (2, 2) ::ₘ ((ofKey9 k).erase (2, 2)).erase (2, 2)) (b := ofKey9 (k - 16777216)) (fun h => by simpa [idx9] using ofKey9_mrg_same (k := k) (p := (2, 2)) (by simp only [idx9, Fin.val_two]; norm_num only; have := Nat.pos_of_mul_pos_left h; omega))]
  unfold stepVTerms
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  by_cases hm : ofKey9 (k - 16777216) = M' <;> simp only [hm, ↓reduceIte] <;> ring

theorem stepX_count_eq {k : ℕ} (hk : Safe9 k = true) (M' : Multiset (Fin 3 × Fin 3)) :
    (rawTransitions infoV infoV 0 1 (ofKey9 k)).count M' =
      ((stepXTerms k).map (fun p => if ofKey9 p.1 = M' then p.2 else 0)).sum := by
  change (rawTransitions (fun a => (a == 2, a)) (fun a => (a == 2, a)) 0 1 (ofKey9 k)).count M' = _
  rw [rawTransitions_fin3_count]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue, ofKey9_count, idx9,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq, Prod.mk.injEq, false_and, and_false,
    true_and, and_true, ↓reduceIte, ite_self, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.pow_zero, Nat.div_one]
  norm_num only
  rw [ite_swap_m (a := (0, 1) ::ₘ ofKey9 k) (b := ofKey9 (k + 8)) (fun _ => by simpa [idx9] using ofKey9_add_digit (k := k) (p := (0, 1)) (safe9_digit_lt hk (0, 1))),
      ite_swap_m (a := (0, 1) ::ₘ (ofKey9 k).erase (0, 2)) (b := ofKey9 (k - 56)) (fun h => by simpa [idx9] using ofKey9_rep_dn hk (p1 := (0, 2)) (p2 := (0, 1)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (1, 1) ::ₘ (ofKey9 k).erase (1, 2)) (b := ofKey9 (k - 28672)) (fun h => by simpa [idx9] using ofKey9_rep_dn hk (p1 := (1, 2)) (p2 := (1, 1)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (2, 1) ::ₘ (ofKey9 k).erase (2, 2)) (b := ofKey9 (k - 14680064)) (fun h => by simpa [idx9] using ofKey9_rep_dn hk (p1 := (2, 2)) (p2 := (2, 1)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (0, 0) ::ₘ (ofKey9 k).erase (2, 0)) (b := ofKey9 (k - 262143)) (fun h => by simpa [idx9] using ofKey9_rep_dn hk (p1 := (2, 0)) (p2 := (0, 0)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (0, 1) ::ₘ (ofKey9 k).erase (2, 1)) (b := ofKey9 (k - 2097144)) (fun h => by simpa [idx9] using ofKey9_rep_dn hk (p1 := (2, 1)) (p2 := (0, 1)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (0, 2) ::ₘ (ofKey9 k).erase (2, 2)) (b := ofKey9 (k - 16777152)) (fun h => by simpa [idx9] using ofKey9_rep_dn hk (p1 := (2, 2)) (p2 := (0, 2)) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (0, 0) ::ₘ ((ofKey9 k).erase (0, 2)).erase (2, 0)) (b := ofKey9 (k - 262207)) (fun h => by simpa [idx9] using ofKey9_mrg_dn hk (p1 := (0, 2)) (p2 := (2, 0)) (p3 := (0, 0)) (by decide) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (0, 1) ::ₘ ((ofKey9 k).erase (0, 2)).erase (2, 1)) (b := ofKey9 (k - 2097208)) (fun h => by simpa [idx9] using ofKey9_mrg_dn hk (p1 := (0, 2)) (p2 := (2, 1)) (p3 := (0, 1)) (by decide) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (0, 2) ::ₘ ((ofKey9 k).erase (0, 2)).erase (2, 2)) (b := ofKey9 (k - 16777216)) (fun h => by simpa [idx9] using ofKey9_mrg_cancel_r (k := k) (p1 := (0, 2)) (p2 := (2, 2)) (by decide) (by simp [idx9]; exact Nat.pos_of_mul_pos_right h) (by simp [idx9]; exact Nat.pos_of_mul_pos_left h)),
      ite_swap_m (a := (1, 0) ::ₘ ((ofKey9 k).erase (1, 2)).erase (2, 0)) (b := ofKey9 (k - 294400)) (fun h => by simpa [idx9] using ofKey9_mrg_dn hk (p1 := (1, 2)) (p2 := (2, 0)) (p3 := (1, 0)) (by decide) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (1, 1) ::ₘ ((ofKey9 k).erase (1, 2)).erase (2, 1)) (b := ofKey9 (k - 2125824)) (fun h => by simpa [idx9] using ofKey9_mrg_dn hk (p1 := (1, 2)) (p2 := (2, 1)) (p3 := (1, 1)) (by decide) (by decide) (by simpa [idx9] using h)),
      ite_swap_m (a := (1, 2) ::ₘ ((ofKey9 k).erase (1, 2)).erase (2, 2)) (b := ofKey9 (k - 16777216)) (fun h => by simpa [idx9] using ofKey9_mrg_cancel_r (k := k) (p1 := (1, 2)) (p2 := (2, 2)) (by decide) (by simp [idx9]; exact Nat.pos_of_mul_pos_right h) (by simp [idx9]; exact Nat.pos_of_mul_pos_left h)),
      ite_swap_m (a := (2, 0) ::ₘ ((ofKey9 k).erase (2, 2)).erase (2, 0)) (b := ofKey9 (k - 16777216)) (fun h => by simpa [idx9] using ofKey9_mrg_cancel_l (k := k) (p1 := (2, 2)) (p2 := (2, 0)) (by decide) (by simp [idx9]; exact Nat.pos_of_mul_pos_right h) (by simp [idx9]; exact Nat.pos_of_mul_pos_left h)),
      ite_swap_m (a := (2, 1) ::ₘ ((ofKey9 k).erase (2, 2)).erase (2, 1)) (b := ofKey9 (k - 16777216)) (fun h => by simpa [idx9] using ofKey9_mrg_cancel_l (k := k) (p1 := (2, 2)) (p2 := (2, 1)) (by decide) (by simp [idx9]; exact Nat.pos_of_mul_pos_right h) (by simp [idx9]; exact Nat.pos_of_mul_pos_left h)),
      ite_swap_m (a := (2, 2) ::ₘ ((ofKey9 k).erase (2, 2)).erase (2, 2)) (b := ofKey9 (k - 16777216)) (fun h => by simpa [idx9] using ofKey9_mrg_same (k := k) (p := (2, 2)) (by simp only [idx9, Fin.val_two]; norm_num only; have := Nat.pos_of_mul_pos_left h; omega))]
  unfold stepXTerms
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  by_cases hm : ofKey9 (k - 16777216) = M' <;> simp only [hm, ↓reduceIte] <;> ring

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

theorem stepXTerms_lt {k : ℕ} (hk : Safe9 k = true) :
    ∀ p ∈ stepXTerms k, 0 < p.2 → p.1 < 134217728 := by
  have hlt := safe9_lt_117m hk
  unfold stepXTerms; intro p hp _; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

noncomputable def Inv9 (d : Multiset (Fin 3 × Fin 3) →₀ ℕ) (S : Finset ℕ) (g : ℕ → ℕ) : Prop :=
  (∀ k ∈ S, Safe9 k = true) ∧ (∀ k, k ∉ S → g k = 0) ∧
  (∀ k, k < 134217728 → d (ofKey9 k) = g k) ∧ (∀ M, (∃ p, 8 ≤ M.count p) → d M = 0)

theorem inv9_sum_over_support {d : Multiset (Fin 3 × Fin 3) →₀ ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (h : Inv9 d S g) (F : Multiset (Fin 3 × Fin 3) → ℕ) :
    ∑ M ∈ d.support, d M * F M = ∑ k ∈ S, g k * F (ofKey9 k) := by
  have hsub : d.support ⊆ S.image ofKey9 := by
    intro M hM; have hne := Finsupp.mem_support_iff.mp hM
    have hlt8 : ∀ p, M.count p < 8 := fun p => by by_contra hge; exact hne (h.2.2.2 M ⟨p, by omega⟩)
    have hgk : g (pack9M M) ≠ 0 := by rw [← h.2.2.1 _ (pack9M_lt hlt8), ofKey9_pack9M hlt8]; exact hne
    exact Finset.mem_image.mpr ⟨pack9M M, by by_contra hn; exact hgk (h.2.1 _ hn), ofKey9_pack9M hlt8⟩
  rw [Finset.sum_subset hsub (fun M _ hnm => by rw [Finsupp.notMem_support_iff.mp hnm, zero_mul]), Finset.sum_image]
  · exact Finset.sum_congr rfl fun k hk => by rw [h.2.2.1 k (safe9_lt (h.1 k hk))]
  · intro k₁ hk₁ k₂ hk₂ heq
    exact ofKey9_inj (safe9_lt (h.1 k₁ hk₁)) (safe9_lt (h.1 k₂ hk₂)) heq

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

theorem bst_step_terms_sound
    {d : Multiset (Fin 3 × Fin 3) →₀ ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (hprev : Inv9 d S g)
    (hInfo tInfo : Fin 3 → Bool × Fin 3) (wH wT : Fin 3)
    (terms : ℕ → List (ℕ × ℕ))
    (hcount : ∀ k, Safe9 k = true → ∀ M', (rawTransitions hInfo tInfo wH wT (ofKey9 k)).count M' =
      ((terms k).map (fun p => if ofKey9 p.1 = M' then p.2 else 0)).sum)
    (hlt : ∀ k, Safe9 k = true → ∀ p ∈ terms k, 0 < p.2 → p.1 < 134217728)
    (okK : ℕ → Bool) (keepM : Multiset (Fin 3 × Fin 3) → Bool)
    (hok_eq : ∀ q, okK q = keepM (ofKey9 q))
    (predFn : ℕ → ℕ)
    (hpred_sum : ∀ q, q < 134217728 → (∑ k ∈ S, g k * evalTerms (terms k) q) = predFn q)
    (outFn : ℕ → ℕ → ℕ)
    (hout_eq : ∀ k ∈ S, outFn k (g k) = g k * ((terms k).map (fun p => if okK p.1 = true then p.2 else 0)).sum)
    (next : BST) {sNext : ℕ}
    (hsort : BST.checkSortedSum false 0 false 0 next = (true, sNext))
    (hpred : ∀ q ∈ next.keys, Safe9 q = true ∧ okK q = true ∧ next.get q = predFn q)
    (hmass : sNext = ∑ k ∈ S, outFn k (g k)) :
    Inv9 (filterDist keepM (stepDist hInfo tInfo wH wT d)) next.keys next.get := by
  let dNext := filterDist keepM (stepDist hInfo tInfo wH wT d)
  let nextF : ℕ → ℕ := fun q => if q < 134217728 then dNext (ofKey9 q) else 0
  have hnextF_eq : ∀ q, q < 134217728 →
      nextF q = if okK q = true then ∑ k ∈ S, g k * evalTerms (terms k) q else 0 := by
    intro q hq
    simp only [nextF, hq, ↓reduceIte, dNext, filterDist_apply, ← hok_eq]
    split_ifs with hok
    · rw [stepDist_apply, inv9_sum_over_support hprev]
      apply Finset.sum_congr rfl; intro k hk
      rw [hcount k (hprev.1 k hk)]; congr 1; unfold evalTerms
      apply congrArg List.sum; apply List.map_congr_left; intro p hp
      by_cases hp2 : p.2 = 0
      · simp [hp2]
      · have hplt := hlt k (hprev.1 k hk) p hp (Nat.pos_of_ne_zero hp2)
        by_cases heq : p.1 = q
        · subst heq; simp
        · simp [heq, show ofKey9 p.1 ≠ ofKey9 q from fun h => heq (ofKey9_inj hplt hq h)]
    · rfl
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
      have hplt := hlt k (hprev.1 k hk) p hp hp2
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
  refine ⟨fun k hk => (hpred k hk).1, hzero, fun k hk => by simpa [nextF, hk] using (hget_eq k).symm, ?_⟩
  intro M ⟨p, hp⟩
  simp only [dNext, filterDist_apply]
  split_ifs
  · rw [stepDist_apply, inv9_sum_over_support hprev]
    apply Finset.sum_eq_zero; intro k hk
    rw [hcount k (hprev.1 k hk)]
    have h0 : (terms k).map (fun x => if ofKey9 x.1 = M then x.2 else 0) = (terms k).map (fun _ => 0) :=
      List.map_congr_left fun x _ => by
        simp [show ofKey9 x.1 ≠ M from fun heq => by have := ofKey9_count_lt8 x.1 p; rw [heq] at this; omega]
    rw [h0]; simp
  · rfl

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

theorem h_ite1 (a : ℕ) (b : Bool) : (if (a != 0 && b) = true then a else 0) = if b = true then a else 0 := by
  cases a <;> cases b <;> rfl

theorem h_ite2 (a b : ℕ) (c : Bool) : (if (a != 0 && b != 0 && c) = true then a * b else 0) = if c = true then a * b else 0 := by
  cases a with | zero => simp | succ a => cases b with | zero => simp | succ b => cases c <;> rfl

theorem list_sum12 (f : ℕ × ℕ → ℕ) (p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : ℕ × ℕ) :
    ([p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12].map f).sum =
      f p1 + f p2 + f p3 + f p4 + f p5 + f p6 + f p7 + f p8 + f p9 + f p10 + f p11 + f p12 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

theorem sum12_eq (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : ℕ)
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6)
    (h7 : a7 = b7) (h8 : a8 = b8) (h9 : a9 = b9) (h10 : a10 = b10) (h11 : a11 = b11) (h12 : a12 = b12) :
    a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 =
      b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12; rfl

theorem sum_evalTerms_12 (S : Finset ℕ) (g : ℕ → ℕ)
    (f1 c1 f2 c2 f3 c3 f4 c4 f5 c5 f6 c6 f7 c7 f8 c8 f9 c9 f10 c10 f11 c11 f12 c12 : ℕ → ℕ) (q : ℕ) :
    (∑ k ∈ S, g k * evalTerms [(f1 k, c1 k), (f2 k, c2 k), (f3 k, c3 k), (f4 k, c4 k),
      (f5 k, c5 k), (f6 k, c6 k), (f7 k, c7 k), (f8 k, c8 k),
      (f9 k, c9 k), (f10 k, c10 k), (f11 k, c11 k), (f12 k, c12 k)] q) =
    (∑ k ∈ S, g k * (if f1 k = q then c1 k else 0)) + (∑ k ∈ S, g k * (if f2 k = q then c2 k else 0)) +
    (∑ k ∈ S, g k * (if f3 k = q then c3 k else 0)) + (∑ k ∈ S, g k * (if f4 k = q then c4 k else 0)) +
    (∑ k ∈ S, g k * (if f5 k = q then c5 k else 0)) + (∑ k ∈ S, g k * (if f6 k = q then c6 k else 0)) +
    (∑ k ∈ S, g k * (if f7 k = q then c7 k else 0)) + (∑ k ∈ S, g k * (if f8 k = q then c8 k else 0)) +
    (∑ k ∈ S, g k * (if f9 k = q then c9 k else 0)) + (∑ k ∈ S, g k * (if f10 k = q then c10 k else 0)) +
    (∑ k ∈ S, g k * (if f11 k = q then c11 k else 0)) + (∑ k ∈ S, g k * (if f12 k = q then c12 k else 0)) := by
  simp only [evalTerms, list_sum12, Nat.mul_add, Finset.sum_add_distrib]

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
  have hqm : (q / 16777216) % 8 = q / 16777216 := Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).mpr hq)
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
  have hp8 : 8 ^ idx9 (0, 0) = 1 ∧ 8 ^ idx9 (0, 1) = 8 ∧ 8 ^ idx9 (0, 2) = 64 ∧
      8 ^ idx9 (1, 0) = 512 ∧ 8 ^ idx9 (1, 1) = 4096 ∧ 8 ^ idx9 (1, 2) = 32768 ∧
      8 ^ idx9 (2, 0) = 262144 ∧ 8 ^ idx9 (2, 1) = 2097152 ∧ 8 ^ idx9 (2, 2) = 16777216 := by decide
  simp only [hp8.1, hp8.2.1, hp8.2.2.1, hp8.2.2.2.1, hp8.2.2.2.2.2.1, hp8.2.2.2.2.2.2.1, hp8.2.2.2.2.2.2.2.1, hp8.2.2.2.2.2.2.2.2, Nat.div_one, hqm] at t1 t2 t3 t4 t5 t6
  simp only [hp8.1, hp8.2.1, hp8.2.2.1, hp8.2.2.2.1, hp8.2.2.2.2.1, hp8.2.2.2.2.2.1, hp8.2.2.2.2.2.2.1, hp8.2.2.2.2.2.2.2.1, hp8.2.2.2.2.2.2.2.2, Nat.div_one, hqm] at t7 t8 t9 t10 t11 t12
  norm_num only at t1 t2 t3 t4 t5 t6
  norm_num only at t7 t8 t9 t10 t11 t12
  unfold stepCTerms; dsimp only
  rw [sum_evalTerms_12]
  exact sum12_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12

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
  have hqm : (q / 16777216) % 8 = q / 16777216 := Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).mpr hq)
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
  have hp8 : 8 ^ idx9 (0, 0) = 1 ∧ 8 ^ idx9 (0, 1) = 8 ∧ 8 ^ idx9 (0, 2) = 64 ∧
      8 ^ idx9 (1, 0) = 512 ∧ 8 ^ idx9 (1, 1) = 4096 ∧ 8 ^ idx9 (1, 2) = 32768 ∧
      8 ^ idx9 (2, 0) = 262144 ∧ 8 ^ idx9 (2, 1) = 2097152 ∧ 8 ^ idx9 (2, 2) = 16777216 := by decide
  simp only [hp8.2.1, hp8.2.2.1, hp8.2.2.2.1, hp8.2.2.2.2.1, hp8.2.2.2.2.2.1, hp8.2.2.2.2.2.2.1, hp8.2.2.2.2.2.2.2.1, hp8.2.2.2.2.2.2.2.2, hqm] at t1 t2 t3 t4 t5 t6
  simp only [hp8.1, hp8.2.1, hp8.2.2.1, hp8.2.2.2.1, hp8.2.2.2.2.1, hp8.2.2.2.2.2.1, hp8.2.2.2.2.2.2.1, hp8.2.2.2.2.2.2.2.1, hp8.2.2.2.2.2.2.2.2, Nat.div_one, hqm] at t7 t8 t9 t10 t11 t12
  norm_num only at t1 t2 t3 t4 t5 t6
  norm_num only at t7 t8 t9 t10 t11 t12
  unfold stepVTerms; dsimp only
  rw [sum_evalTerms_12]
  exact sum12_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12

theorem predX_sum_eq (S : Finset ℕ) (g : ℕ → ℕ)
    (hS : ∀ k ∈ S, Safe9 k = true) (hg0 : ∀ k, k ∉ S → g k = 0) (q : ℕ) (hq : q < 134217728) :
    (∑ k ∈ S, g k * evalTerms (stepXTerms k) q) =
      let uu := q % 8; let uv := (q / 8) % 8; let uc := (q / 64) % 8
      let vu := (q / 512) % 8; let vv := (q / 4096) % 8; let vc := (q / 32768) % 8
      let cu := (q / 262144) % 8; let cv := (q / 2097152) % 8; let cc := q / 16777216
      (if uv != 0 then g (q - 8) else 0) +
      (if cv != 0 && Nat.blt cc 7 then g (q + 14680064) * (cc + 1) else 0) +
      (if uv != 0 && Nat.blt uc 7 then g (q + 56) * (uc + 1) else 0) +
      (if vv != 0 && Nat.blt vc 7 then g (q + 28672) * (vc + 1) else 0) +
      (if uu != 0 && Nat.blt cu 7 then g (q + 262143) * (cu + 1) else 0) +
      (if uv != 0 && Nat.blt cv 7 then g (q + 2097144) * (cv + 1) else 0) +
      (if uc != 0 && Nat.blt cc 7 then g (q + 16777152) * (cc + 1) else 0) +
      (if Nat.blt cc 7 then g (q + 16777216) * ((cc + 1) * (cc + cu + cv + uc + vc)) else 0) +
      (if uu != 0 && Nat.blt uc 7 && Nat.blt cu 7 then g (q + 262207) * ((uc + 1) * (cu + 1)) else 0) +
      (if uv != 0 && Nat.blt uc 7 && Nat.blt cv 7 then g (q + 2097208) * ((uc + 1) * (cv + 1)) else 0) +
      (if vu != 0 && Nat.blt vc 7 && Nat.blt cu 7 then g (q + 294400) * ((vc + 1) * (cu + 1)) else 0) +
      (if vv != 0 && Nat.blt vc 7 && Nat.blt cv 7 then g (q + 2125824) * ((vc + 1) * (cv + 1)) else 0) := by
  have hqm : (q / 16777216) % 8 = q / 16777216 := Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).mpr hq)
  have t1 := sum_ite_add S g hS hg0 (0, 1) q hq
  have t2 := sum_ite_rep_dn S g hS hg0 (2, 2) (2, 1) (by decide) q hq
  have t3 := sum_ite_rep_dn S g hS hg0 (0, 2) (0, 1) (by decide) q hq
  have t4 := sum_ite_rep_dn S g hS hg0 (1, 2) (1, 1) (by decide) q hq
  have t5 := sum_ite_rep_dn S g hS hg0 (2, 0) (0, 0) (by decide) q hq
  have t6 := sum_ite_rep_dn S g hS hg0 (2, 1) (0, 1) (by decide) q hq
  have t7 := sum_ite_rep_dn S g hS hg0 (2, 2) (0, 2) (by decide) q hq
  have t8 := sum_ite_sub_diag S g hS hg0 (2, 2) (2, 0) (2, 1) (0, 2) (1, 2) (by decide) (by decide) (by decide) (by decide) q hq
  have t9 := sum_ite_mrg_dn S g hS hg0 (0, 2) (2, 0) (0, 0) (by decide) (by decide) (by decide) (by decide) q hq
  have t10 := sum_ite_mrg_dn S g hS hg0 (0, 2) (2, 1) (0, 1) (by decide) (by decide) (by decide) (by decide) q hq
  have t11 := sum_ite_mrg_dn S g hS hg0 (1, 2) (2, 0) (1, 0) (by decide) (by decide) (by decide) (by decide) q hq
  have t12 := sum_ite_mrg_dn S g hS hg0 (1, 2) (2, 1) (1, 1) (by decide) (by decide) (by decide) (by decide) q hq
  have hp8 : 8 ^ idx9 (0, 0) = 1 ∧ 8 ^ idx9 (0, 1) = 8 ∧ 8 ^ idx9 (0, 2) = 64 ∧
      8 ^ idx9 (1, 0) = 512 ∧ 8 ^ idx9 (1, 1) = 4096 ∧ 8 ^ idx9 (1, 2) = 32768 ∧
      8 ^ idx9 (2, 0) = 262144 ∧ 8 ^ idx9 (2, 1) = 2097152 ∧ 8 ^ idx9 (2, 2) = 16777216 := by decide
  simp only [hp8.1, hp8.2.1, hp8.2.2.1, hp8.2.2.2.1, hp8.2.2.2.2.1, hp8.2.2.2.2.2.1, hp8.2.2.2.2.2.2.1, hp8.2.2.2.2.2.2.2.1, hp8.2.2.2.2.2.2.2.2, Nat.div_one, hqm] at t1 t2 t3 t4 t5 t6
  simp only [hp8.1, hp8.2.1, hp8.2.2.1, hp8.2.2.2.1, hp8.2.2.2.2.1, hp8.2.2.2.2.2.1, hp8.2.2.2.2.2.2.1, hp8.2.2.2.2.2.2.2.1, hp8.2.2.2.2.2.2.2.2, Nat.div_one, hqm] at t7 t8 t9 t10 t11 t12
  norm_num only at t1 t2 t3 t4 t5 t6
  norm_num only at t7 t8 t9 t10 t11 t12
  unfold stepXTerms; dsimp only
  rw [sum_evalTerms_12]
  exact sum12_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12

theorem safeUC9_uu_lt {k : ℕ} (h : SafeUC9 k = true) : k % 8 < 6 := by
  unfold SafeUC9 at h; simp only [Bool.and_eq_true, blt_iff] at h; exact h.2

theorem inv9_stepU {d : Multiset (Fin 3 × Fin 3) →₀ ℕ} {S : Finset ℕ} {g : ℕ → ℕ}
    (hprev : Inv9 d S g) (huc : ∀ k ∈ S, SafeUC9 k = true)
    (keep : Multiset (Fin 3 × Fin 3) → Bool)
    (hkeep_pres : ∀ M, d M ≠ 0 → keep ((0, 0) ::ₘ M) = true) :
    Inv9 (filterDist keep (stepDist infoU infoU 0 0 d))
      (S.image (· + 1)) (fun q => if q % 8 != 0 then g (q - 1) else 0) := by
  have hrawU : ∀ M M' : Multiset (Fin 3 × Fin 3),
      (rawTransitions infoU infoU 0 0 M).count M' = if ((0 : Fin 3), (0 : Fin 3)) ::ₘ M = M' then 1 else 0 := by
    intro M M'; unfold rawTransitions infoU
    simp only [Bool.false_eq_true, false_and, Multiset.filter_false, Multiset.map_zero,
      Multiset.add_zero, Multiset.map_id', Multiset.count_singleton]
    by_cases h : ((0 : Fin 3), (0 : Fin 3)) ::ₘ M = M' <;> simp [h, Ne.symm]
  have hstepU_apply : ∀ M',
      filterDist keep (stepDist infoU infoU 0 0 d) M' =
        ∑ k ∈ S, g k * (if ((0 : Fin 3), (0 : Fin 3)) ::ₘ ofKey9 k = M' then 1 else 0) := by
    intro M'; rw [filterDist_apply, stepDist_apply, inv9_sum_over_support hprev]; simp_rw [hrawU]
    by_cases hkm : keep M' = true
    · simp [hkm]
    · simp only [hkm, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun k hk => by
        by_cases hgk : g k = 0
        · simp [hgk]
        · have hne : ((0 : Fin 3), (0 : Fin 3)) ::ₘ ofKey9 k ≠ M' := fun heq =>
            hkm (heq ▸ hkeep_pres (ofKey9 k) (by rw [hprev.2.2.1 k (safe9_lt (hprev.1 k hk))]; exact hgk))
          simp [hne]
  have hcons_k : ∀ k ∈ S, ((0 : Fin 3), (0 : Fin 3)) ::ₘ ofKey9 k = ofKey9 (k + 1) := fun k hk => by
    have hu := safeUC9_uu_lt (huc k hk)
    simpa [idx9] using ofKey9_add_digit (k := k) (p := (0, 0)) (by simp [idx9]; omega)
  refine ⟨fun q hq => by rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩; exact safeUC9_add_one (huc k hk),
    fun q hq => by
      dsimp only
      split_ifs with hm
      · exact hprev.2.1 _ fun hm' => hq (Finset.mem_image.mpr ⟨q - 1, hm', by simp only [bne_iff_ne, ne_eq] at hm; omega⟩)
      · rfl,
    ?_, fun M ⟨p, hp⟩ => by
      rw [hstepU_apply]; exact Finset.sum_eq_zero fun k hk => by
        rw [hcons_k k hk]; simp [show ofKey9 (k + 1) ≠ M from fun heq => by have := ofKey9_count_lt8 (k + 1) p; rw [heq] at this; omega]⟩
  intro q hq; rw [hstepU_apply]
  have hcongr : (∑ k ∈ S, g k * (if ((0 : Fin 3), (0 : Fin 3)) ::ₘ ofKey9 k = ofKey9 q then 1 else 0)) =
      ∑ k ∈ S, g k * (if k + 1 = q then 1 else 0) :=
    Finset.sum_congr rfl fun k hk => by
      rw [hcons_k k hk]; have h1 := safe9_lt (safeUC9_add_one (huc k hk))
      by_cases heq : k + 1 = q
      · subst heq; simp
      · simp [heq, show ofKey9 (k + 1) ≠ ofKey9 q from fun h => heq (ofKey9_inj h1 hq h)]
  rw [hcongr]
  simpa [Nat.mul_one] using sum_ite_unique S g hprev.2.1 (fun _ => 1) (· + 1) q ((q % 8 != 0) = true) (q - 1) 1
    (fun k hk _ => by have hu := safeUC9_uu_lt (huc k hk); simp only [bne_iff_ne, ne_eq]; omega)
    (fun _ _ => rfl)
    (fun hc k hk hf => by have hu := safeUC9_uu_lt (huc k hk); simp only [bne_iff_ne, ne_eq, not_not] at hc; omega)

theorem outMassC_eq_terms (lim k w : ℕ) :
    outMassC lim k w = w * ((stepCTerms k).map (fun p => if okBound9 lim p.1 = true then p.2 else 0)).sum := by
  unfold outMassC stepCTerms; dsimp only
  rw [list_sum12]; apply congrArg (w * ·)
  exact sum12_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl (h_ite1 _ _) (h_ite1 _ _) (h_ite1 _ _) (h_ite1 _ _) (h_ite1 _ _) (h_ite1 _ _) (h_ite1 _ _)
    (h_ite2 _ _ _) (h_ite2 _ _ _) (h_ite2 _ _ _) (h_ite2 _ _ _)

theorem bst_stepC_sound
    {d : Multiset (Fin 3 × Fin 3) →₀ ℕ} {prev : BST}
    (hprev : Inv9 d prev.keys prev.get) (lim : ℕ) (next : BST) {sNext : ℕ}
    (hsortPrev : (BST.checkSortedSum false 0 false 0 prev).1 = true)
    (hsortNext : BST.checkSortedSum false 0 false 0 next = (true, sNext))
    (hpred : next.checkAll (fun k w => Safe9 k && okBound9 lim k && predC prev k == w) = true)
    (hmass : prev.sumMap (outMassC lim) = sNext) :
    Inv9 (filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ lim ∧ countTail (2 : Fin 3) M ≤ lim))
      (stepDist infoC infoC 2 2 d)) next.keys next.get := by
  have hpp := BST.checkSortedSum_aux prev false 0 false 0 hsortPrev
  have hnp := BST.sorted_props hsortNext
  refine bst_step_terms_sound hprev infoC infoC 2 2 stepCTerms (fun _ hk => stepC_count_eq hk)
    (fun _ hk => stepCTerms_lt hk) (okBound9 lim) _ (okBound9_eq lim) (predC prev)
    (fun q hq => predC_sum_eq prev.keys prev.get hprev.1 hprev.2.1 q hq)
    (outMassC lim) (fun k _ => outMassC_eq_terms lim k _) next hsortNext ?_ ?_
  · intro q hq; have hok := hnp.2.2.1 _ hpred q hq; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    exact ⟨hok.1.1, hok.1.2, hok.2.symm⟩
  · rw [← hmass]; simpa [BST.get_eq] using hpp.2.2.2.2.2 (outMassC lim)

theorem bst_stepUC_sound
    {d : Multiset (Fin 3 × Fin 3) →₀ ℕ} {prev : BST}
    (hprev : Inv9 d prev.keys prev.get) (huc : prev.checkAll (fun k _ => SafeUC9 k) = true)
    (lim : ℕ) (keepU : Multiset (Fin 3 × Fin 3) → Bool)
    (hkeepU : ∀ M, d M ≠ 0 → keepU ((0, 0) ::ₘ M) = true) (next : BST) {sNext : ℕ}
    (hsortPrev : (BST.checkSortedSum false 0 false 0 prev).1 = true)
    (hsortNext : BST.checkSortedSum false 0 false 0 next = (true, sNext))
    (hpred : next.checkAll (fun k w => Safe9 k && okBound9 lim k && predUC prev k == w) = true)
    (hmass : prev.sumMap (outMassUC lim) = sNext) :
    Inv9 (filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ lim ∧ countTail (2 : Fin 3) M ≤ lim))
      (stepDist infoC infoC 2 2 (filterDist keepU (stepDist infoU infoU 0 0 d)))) next.keys next.get := by
  have hpp := BST.checkSortedSum_aux prev false 0 false 0 hsortPrev
  have hnp := BST.sorted_props hsortNext
  have huc_k : ∀ k ∈ prev.keys, SafeUC9 k = true := fun k hk => hpp.2.2.2.2.1 _ huc k hk
  have hU := inv9_stepU hprev huc_k keepU hkeepU
  refine bst_step_terms_sound hU infoC infoC 2 2 stepCTerms (fun _ hk => stepC_count_eq hk)
    (fun _ hk => stepCTerms_lt hk) (okBound9 lim) _ (okBound9_eq lim) (predUC prev)
    ?_ (outMassC lim) (fun k _ => outMassC_eq_terms lim k _) next hsortNext ?_ ?_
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
    have hd_le : ∀ i d c : ℕ, d = 8 ^ i → c ≤ d → (q / d) % 8 != 0 → c ≤ q := fun i d c hd hc h => by
      subst hd; exact le_trans hc (pow8_le_of_digit_pos (Nat.pos_of_ne_zero (by simpa [bne_iff_ne] using h)))
    have hqm : (q / 16777216) % 8 = q / 16777216 := Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).mpr hq)
    rw [sh1 16777216 rfl _ (fun h => hd_le 8 16777216 16777216 rfl (by decide) (by simpa [hqm] using h)),
        sh_u 63 rfl _ (fun h => hd_le 2 64 63 rfl (by decide) h),
        sh 32256 rfl _ (fun h => hd_le 5 32768 32256 rfl (by decide) (Bool.and_eq_true_iff.mp h).1),
        sh 16515072 rfl _ (fun h => hd_le 8 16777216 16515072 rfl (by decide) (by simpa [hqm] using (Bool.and_eq_true_iff.mp h).1)),
        sh_u 262143 rfl _ (fun h => hd_le 6 262144 262143 rfl (by decide) h),
        sh 2097144 rfl _ (fun h => hd_le 7 2097152 2097144 rfl (by decide) (Bool.and_eq_true_iff.mp h).1),
        sh 16777152 rfl _ (fun h => hd_le 8 16777216 16777152 rfl (by decide) (by simpa [hqm] using (Bool.and_eq_true_iff.mp h).1)),
        s8,
        sh 3576 rfl _ (fun h => hd_le 4 4096 3576 rfl (by decide) (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1),
        sh 32192 rfl _ (fun h => hd_le 5 32768 32192 rfl (by decide) (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1),
        sh 1835000 rfl _ (fun h => hd_le 7 2097152 1835000 rfl (by decide) (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1),
        sh 16515008 rfl _ (fun h => hd_le 8 16777216 16515008 rfl (by decide) (by simpa [hqm] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1))]
    simp only [Bool.and_assoc, Bool.and_comm (q % 8 != 0), Nat.reduceAdd]
  · intro q hq; have hok := hnp.2.2.1 _ hpred q hq; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    exact ⟨hok.1.1, hok.1.2, hok.2.symm⟩
  · rw [← hmass]
    have hsm : prev.sumMap (outMassUC lim) = ∑ k ∈ prev.keys, outMassUC lim k (prev.get k) := by
      simpa [BST.get_eq] using hpp.2.2.2.2.2 (outMassUC lim)
    rw [hsm, Finset.sum_image (fun a _ b _ h => by omega)]
    exact Finset.sum_congr rfl fun k hk => by
      have hu := safeUC9_uu_lt (huc_k k hk)
      simp [outMassUC, show (k + 1) % 8 ≠ 0 by omega]

theorem bst_stepV_sound
    {d : Multiset (Fin 3 × Fin 3) →₀ ℕ} {prev : BST}
    (hprev : Inv9 d prev.keys prev.get) (isLast : Bool) (lim : ℕ) (next : BST) {sNext : ℕ}
    (hsortPrev : (BST.checkSortedSum false 0 false 0 prev).1 = true)
    (hsortNext : BST.checkSortedSum false 0 false 0 next = (true, sNext))
    (hpred : next.checkAll (fun k w =>
      Safe9 k && (if isLast then okFinal9 k else okBound9 lim k) && predV prev k == w) = true)
    (hmass : prev.sumMap (outMassV isLast lim) = sNext) :
    Inv9 (filterDist (fun M =>
      if isLast then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
      else decide (countHead (2 : Fin 3) M ≤ lim ∧ countTail (2 : Fin 3) M ≤ lim))
      (stepDist infoV infoV 1 1 d)) next.keys next.get := by
  have hpp := BST.checkSortedSum_aux prev false 0 false 0 hsortPrev
  have hnp := BST.sorted_props hsortNext
  refine bst_step_terms_sound hprev infoV infoV 1 1 stepVTerms (fun _ hk => stepV_count_eq hk)
    (fun _ hk => stepVTerms_lt hk) (if isLast then okFinal9 else okBound9 lim) _
    (fun q => by cases isLast <;> simp [okBound9_eq, okFinal9_eq]) (predV prev)
    (fun q hq => predV_sum_eq prev.keys prev.get hprev.1 hprev.2.1 q hq)
    (outMassV isLast lim) (fun k _ => by
      unfold outMassV stepVTerms; dsimp only
      rw [list_sum12]; apply congrArg (prev.get k * ·)
      have hd : (if (k / 16777216) % 8 == 0 then 0 else (k / 16777216) % 8 * ((k / 16777216) % 8 - 1 + (k / 262144) % 8 + (k / 2097152) % 8 + (k / 64) % 8 + (k / 32768) % 8)) =
          (k / 16777216) % 8 * ((k / 16777216) % 8 - 1 + (k / 262144) % 8 + (k / 2097152) % 8 + (k / 64) % 8 + (k / 32768) % 8) := by
        by_cases h0 : (k / 16777216) % 8 = 0 <;> simp [h0]
      cases isLast <;> dsimp only <;> rw [hd] <;>
        exact sum12_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          rfl (h_ite1 _ _) (h_ite1 _ _) (h_ite1 _ _) (h_ite1 _ _) (h_ite1 _ _) (h_ite1 _ _) (h_ite1 _ _)
          (h_ite2 _ _ _) (h_ite2 _ _ _) (h_ite2 _ _ _) (h_ite2 _ _ _))
    next hsortNext ?_ ?_
  · intro q hq; have hok := hnp.2.2.1 _ hpred q hq; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    exact ⟨hok.1.1, by cases isLast <;> exact hok.1.2, hok.2.symm⟩
  · rw [← hmass]; simpa [BST.get_eq] using hpp.2.2.2.2.2 (outMassV isLast lim)

theorem bst_stepX_sound
    {d : Multiset (Fin 3 × Fin 3) →₀ ℕ} {prev : BST}
    (hprev : Inv9 d prev.keys prev.get) (next : BST) {sNext : ℕ}
    (hsortPrev : (BST.checkSortedSum false 0 false 0 prev).1 = true)
    (hsortNext : BST.checkSortedSum false 0 false 0 next = (true, sNext))
    (hpred : next.checkAll (fun k w => Safe9 k && okFinal9 k && predX prev k == w) = true)
    (hmass : prev.sumMap outMassX = sNext) :
    Inv9 (filterDist (fun M =>
      decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M))
      (stepDist infoV infoV 0 1 d)) next.keys next.get := by
  have hpp := BST.checkSortedSum_aux prev false 0 false 0 hsortPrev
  have hnp := BST.sorted_props hsortNext
  refine bst_step_terms_sound hprev infoV infoV 0 1 stepXTerms (fun _ hk => stepX_count_eq hk)
    (fun _ hk => stepXTerms_lt hk) okFinal9 _
    okFinal9_eq (predX prev)
    (fun q hq => predX_sum_eq prev.keys prev.get hprev.1 hprev.2.1 q hq)
    outMassX (fun k _ => by
      unfold outMassX stepXTerms; dsimp only
      rw [list_sum12]; apply congrArg (prev.get k * ·)
      have hd : (if (k / 16777216) % 8 == 0 then 0 else (k / 16777216) % 8 * ((k / 16777216) % 8 - 1 + (k / 262144) % 8 + (k / 2097152) % 8 + (k / 64) % 8 + (k / 32768) % 8)) =
          (k / 16777216) % 8 * ((k / 16777216) % 8 - 1 + (k / 262144) % 8 + (k / 2097152) % 8 + (k / 64) % 8 + (k / 32768) % 8) := by
        by_cases h0 : (k / 16777216) % 8 = 0 <;> simp [h0]
      rw [hd]
      exact sum12_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        rfl (h_ite1 _ _) (h_ite1 _ _) (h_ite1 _ _) (h_ite1 _ _) (h_ite1 _ _) (h_ite1 _ _) (h_ite1 _ _)
        (h_ite2 _ _ _) (h_ite2 _ _ _) (h_ite2 _ _ _) (h_ite2 _ _ _))
    next hsortNext ?_ ?_
  · intro q hq; have hok := hnp.2.2.1 _ hpred q hq; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    exact ⟨hok.1.1, hok.1.2, hok.2.symm⟩
  · rw [← hmass]; simpa [BST.get_eq] using hpp.2.2.2.2.2 outMassX

noncomputable def key9ToState8 (extraUV k : ℕ) : State8 where
  uu := k % 8; uv := (k / 8) % 8 + extraUV; vu := (k / 512) % 8; vv := (k / 4096) % 8
  su := (k / 262144) % 8; ut := (k / 64) % 8; sv := (k / 2097152) % 8; vt := (k / 32768) % 8

noncomputable def multisetToState8 (extraUV : ℕ) (M : Multiset (Fin 3 × Fin 3)) : State8 where
  uu := M.count (0, 0); uv := M.count (0, 1) + extraUV; vu := M.count (1, 0); vv := M.count (1, 1)
  su := M.count (2, 0); ut := M.count (0, 2); sv := M.count (2, 1); vt := M.count (1, 2)

theorem key9ToState8_eq (extraUV k : ℕ) : key9ToState8 extraUV k = multisetToState8 extraUV (ofKey9 k) := by
  apply State8.ext <;> simp [key9ToState8, multisetToState8, ofKey9_count, idx9]

theorem inv9_weighted_sum_closeKUV {d : Multiset (Fin 3 × Fin 3) →₀ ℕ} {t : BST}
    (hinv : Inv9 d t.keys t.get) (hsort : (BST.checkSortedSum false 0 false 0 t).1 = true) (extraUV : ℕ) :
    ∑ M ∈ d.support, d M * closeKUV (multisetToState8 extraUV M) =
      t.sumMap (fun k w => w * closeKUV (key9ToState8 extraUV k)) := by
  rw [inv9_sum_over_support hinv]
  have hpp := BST.checkSortedSum_aux t false 0 false 0 hsort
  have hsm : t.sumMap (fun k w => w * closeKUV (key9ToState8 extraUV k)) =
      ∑ k ∈ t.keys, t.get k * closeKUV (key9ToState8 extraUV k) := by
    simpa [BST.get_eq] using hpp.2.2.2.2.2 (fun k w => w * closeKUV (key9ToState8 extraUV k))
  rw [hsm]; exact Finset.sum_congr rfl fun k _ => by rw [key9ToState8_eq]

end A179967BSTCert
