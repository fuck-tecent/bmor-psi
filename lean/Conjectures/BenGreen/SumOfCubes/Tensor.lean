import Conjectures.BenGreen.SumOfCubes.Koszul

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the solution of Green problem 26 by @LearnChtholly.
Source https://github.com/lefttosolve2/open-math-agents
proofs/Green26.green_26.variants.open.lean
Git blob 2111a7ae2c978fd4cc24193134fd0effa2266b5b
Changes for this submission include modularization, toolchain compatibility edits,
and an explicit construction of the selected summands in the final theorem.
-/
noncomputable section
open scoped BigOperators Classical Matrix Pointwise
namespace z145
section Lemma5
variable {K : Type*} [Field K] {p s : ℕ}
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def homogProj (e : ℕ) : z1 K s →ₗ[K] z1 K s where
  toFun a := ⟨fun T => if T.card = e then a.coeff T else 0⟩
  map_add' a b := by apply z1.ext; intro T; simp only [z1.add_coeff]; split_ifs <;> simp
  map_smul' r a := by apply z1.ext; intro T; simp only [z1.z76, RingHom.id_apply]; split_ifs <;> simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z268 {e d : ℕ} {a : z1 K s} (ha : a.z14 d) :
    homogProj e a = if d = e then a else 0 := by
  apply z1.ext; intro T
  by_cases hde : d = e
  · subst hde
    rw [if_pos rfl]
    change (if T.card = d then a.coeff T else 0) = a.coeff T
    by_cases hT : T.card = d
    · simp [hT]
    · rw [if_neg hT, ha T hT]
  · rw [if_neg hde]
    change (if T.card = e then a.coeff T else 0) = 0
    split_ifs with hT
    · exact ha T (by omega)
    · rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z74 (SD : z65 K p s) (q : SD.α) (i : Fin (SD.len q)) :
    (SD.basis ⟨q, i⟩).z14 (SD.deg q + (i : ℕ)) := by
  rw [SD.basis_apply, Nat.add_comm]
  have h1 : ((sumVar K s) ^ (i : ℕ)).z14 (i : ℕ) := by
    dsimp only [sumVar]
    simpa [mul_one] using (z1.z14.z3 (fun _ : Fin s => (1 : K))).pow (i : ℕ)
  exact h1.mul (SD.gen_homog q)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z95 {V : Type*} [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι K V) (f : ι → K) (h : ∑ i : ι, f i • B i = 0) (i : ι) :
    f i = 0 :=
  Fintype.linearIndependent_iff.mp B.linearIndependent f h i
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z64 (SD : z65 K p s)
    (a : z1 K s) (d : ℕ) (ha : ∀ T : Finset (Fin s), T.card = d → a.coeff T = 0)
    (q : SD.α) (i : Fin (SD.len q)) (hdeg : SD.deg q + (i : ℕ) = d) :
    SD.basis.repr a ⟨q, i⟩ = 0 := by
  have hproj0 : homogProj d a = 0 := by
    apply z1.ext; intro T
    change (if T.card = d then a.coeff T else 0) = 0
    split_ifs with hT
    · exact ha T hT
    · rfl
  have hsum :
      ∑ idx : Σ q : SD.α, Fin (SD.len q),
        (if SD.deg idx.1 + (idx.2 : ℕ) = d then SD.basis.repr a idx else 0) • SD.basis idx = 0 := by
    rw [← hproj0]
    conv_rhs => rw [← SD.basis.sum_repr a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [map_smul, z268 (z74 SD idx.1 idx.2)]
    split_ifs <;> simp
  have hc := z95 SD.basis _ hsum ⟨q, i⟩
  simpa [hdeg] using hc
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z106 (SD : z65 K p s)
    (q : SD.α) {k : ℕ} (hk : SD.len q ≤ k) :
    (sumVar K s) ^ k * SD.gen q = 0 := by
  have heq : k = (k - SD.len q) + SD.len q := by omega
  rw [heq, pow_add, mul_assoc, SD.nilp q, mul_zero]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z219 (I : Finset (Fin 1)) : I = ∅ ∨ I = {0} := by
  by_cases h0 : (0 : Fin 1) ∈ I
  · right
    ext a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha; simp [h0]
  · left
    ext a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha; simp [h0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem lemma5_normalized [CharP K p] (hp : p.Prime) (hp2 : 2 < p)
    (h : ℤ) (hh : h < (s : ℤ)) :
    z8 p (z0.z2 p (fun (_ : Fin 1) => fun _ : Fin s => (1 : K))
      (fun _ => (1 : K))) h := by
  let L : z1 K s := sumVar K s
  let D := z0.z2 p (fun (_ : Fin 1) => fun _ : Fin s => (1 : K)) (fun _ => (1 : K))
  let SD := z198 K hp hp2 s
  let B := SD.basis
  intro x ⟨hx_wt, hx_cyc⟩
  let a : z1 K s := ⟨fun T => x (T, ∅)⟩
  let b : z1 K s := ⟨fun T => x (T, {0})⟩
  have hD_apply : ∀ (u : z0 K s 1) (T : Finset (Fin s)),
      D u (T, ∅) = (L ^ (p - 1) * ⟨fun S => u (S, {0})⟩).coeff T ∧
      D u (T, {0}) = (L * ⟨fun S => u (S, ∅)⟩).coeff T := by
    intro u T
    have hD0 : D u = z0.mulA L (z0.eps 0 u) + z0.mulA (L ^ (p - 1)) (z0.iota 0 u) := by
      dsimp only [D]
      rw [z0.z21]
      simp [L, sumVar]
    rw [hD0]
    have hsign0 : ∀ I : Finset (Fin 1), z0.extSign (0 : Fin 1) I = 1 := by
      intro I
      unfold z0.extSign
      have : I.filter (· < (0 : Fin 1)) = ∅ := by
        ext k; simp
      rw [this, Finset.card_empty, pow_zero]
    have hins0 : insert (0 : Fin 1) ∅ = ({0} : Finset (Fin 1)) := rfl
    constructor
    · simp only [Pi.add_apply, z0.z35, z0.eps_apply, z0.z52,
        Finset.notMem_empty, ite_false, mul_zero, Finset.sum_const_zero, zero_add,
        not_false_eq_true, ite_true, hsign0, Int.cast_one, one_mul, hins0,
        z1.mul_coeff]
    · simp only [Pi.add_apply, z0.z35, z0.eps_apply, z0.z52,
        Finset.mem_singleton_self, ite_true, hsign0, Int.cast_one, one_mul, Finset.erase_singleton,
        not_true_eq_false, ite_false, mul_zero, Finset.sum_const_zero, add_zero,
        z1.mul_coeff]
  have hLa : L * a = 0 := by
    apply z1.ext; intro T
    have := (hD_apply x T).2
    rw [hx_cyc] at this
    exact this.symm
  have hLpb : L ^ (p - 1) * b = 0 := by
    apply z1.ext; intro T
    have := (hD_apply x T).1
    rw [hx_cyc] at this
    exact this.symm
  let c0 := B.repr a
  let c1 := B.repr b
  have hc0_wt : ∀ (q : SD.α) (i : Fin (SD.len q)),
      2 * ((SD.deg q + (i : ℕ) : ℕ) : ℤ) ≠ h → c0 ⟨q, i⟩ = 0 := by
    intro q i hne
    refine z64 SD a (SD.deg q + (i : ℕ)) (fun T hT => ?_) q i rfl
    apply hx_wt T ∅
    unfold z0.z18
    simpa [hT] using hne
  have hc1_wt : ∀ (q : SD.α) (i : Fin (SD.len q)),
      2 * ((SD.deg q + (i : ℕ) : ℕ) : ℤ) + ((p : ℤ) - 2) ≠ h → c1 ⟨q, i⟩ = 0 := by
    intro q i hne
    refine z64 SD b (SD.deg q + (i : ℕ)) (fun T hT => ?_) q i rfl
    apply hx_wt T {0}
    unfold z0.z18
    simpa [hT] using hne
  have hmulL : ∀ (f : (Σ q : SD.α, Fin (SD.len q)) → K),
      L * (∑ idx, f idx • B idx) =
        ∑ idx : Σ q : SD.α, Fin (SD.len q),
          (if hi : 0 < (idx.2 : ℕ) then f ⟨idx.1, ⟨(idx.2 : ℕ) - 1, by omega⟩⟩ else 0) • B idx := by
    intro f
    rw [Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hstep : ∀ j : Fin (SD.len q),
        L * (f ⟨q, j⟩ • B ⟨q, j⟩) =
          if hj : (j : ℕ) + 1 < SD.len q then f ⟨q, j⟩ • B ⟨q, ⟨(j : ℕ) + 1, hj⟩⟩ else 0 := by
      intro j
      rw [mul_smul_comm, SD.basis_apply, ← mul_assoc, ← pow_succ']
      split_ifs with hj
      · rw [SD.basis_apply]
      · have hge : SD.len q ≤ (j : ℕ) + 1 := by omega
        rw [z106 SD q hge, smul_zero]
    simp_rw [hstep]
    have hR_split : ∑ i : Fin (SD.len q),
        (if hi : 0 < (i : ℕ) then f ⟨q, ⟨(i : ℕ) - 1, by omega⟩⟩ else 0) • B ⟨q, i⟩ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (SD.len q) => 0 < (i : ℕ)),
        f ⟨q, ⟨(i : ℕ) - 1, by omega⟩⟩ • B ⟨q, i⟩ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hR_split]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (SD.len q) => (j : ℕ) + 1 < SD.len q)]
    have hrest : ∑ j ∈ Finset.univ.filter (fun j : Fin (SD.len q) => ¬((j : ℕ) + 1 < SD.len q)),
        (if hj : (j : ℕ) + 1 < SD.len q then f ⟨q, j⟩ • B ⟨q, ⟨(j : ℕ) + 1, hj⟩⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      exact dif_neg (Finset.mem_filter.mp hj).2
    rw [hrest, add_zero]
    refine Finset.sum_nbij'
      (fun j => if hj : (j : ℕ) + 1 < SD.len q then ⟨(j : ℕ) + 1, hj⟩ else ⟨0, by have := SD.len_pos q; omega⟩)
      (fun i => ⟨(i : ℕ) - 1, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      rw [dif_pos hlt]
      simp
    · intro i hi
      have hpos := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      rw [dif_pos hlt]
      ext; simp
    · intro i hi
      have hpos := (Finset.mem_filter.mp hi).2
      have hlt : (i : ℕ) - 1 + 1 < SD.len q := by omega
      rw [dif_pos hlt]
      ext; dsimp only; omega
    · intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      rw [dif_pos hlt, dif_pos hlt]
      have hfin : (⟨(⟨(j : ℕ) + 1, hlt⟩ : Fin (SD.len q)) - 1, by omega⟩ : Fin (SD.len q)) = j := by
        ext; simp
      rw [hfin]
  have hmulLp : ∀ (f : (Σ q : SD.α, Fin (SD.len q)) → K),
      L ^ (p - 1) * (∑ idx, f idx • B idx) =
        ∑ idx : Σ q : SD.α, Fin (SD.len q),
          (if hq : SD.len idx.1 = p ∧ (idx.2 : ℕ) = p - 1 then
            f ⟨idx.1, ⟨0, by have := SD.len_pos idx.1; omega⟩⟩
          else 0) • B idx := by
    intro f
    rw [Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hstep : ∀ j : Fin (SD.len q),
        L ^ (p - 1) * (f ⟨q, j⟩ • B ⟨q, j⟩) =
          if hj : SD.len q = p ∧ (j : ℕ) = 0 then
            f ⟨q, j⟩ • B ⟨q, ⟨p - 1, by omega⟩⟩
          else 0 := by
      intro j
      rw [mul_smul_comm, SD.basis_apply, ← mul_assoc, ← pow_add]
      split_ifs with hj
      · rw [SD.basis_apply]
        congr 1
        simp [hj.2, L]
      · have hge : SD.len q ≤ p - 1 + (j : ℕ) := by
          have hle := SD.len_le q
          by_cases hqp : SD.len q = p
          · have hjne : (j : ℕ) ≠ 0 := fun h => hj ⟨hqp, h⟩
            omega
          · omega
        rw [z106 SD q hge, smul_zero]
    simp_rw [hstep]
    by_cases hqp : SD.len q = p
    · have h0lt : 0 < SD.len q := by omega
      have hplt : p - 1 < SD.len q := by omega
      rw [Finset.sum_eq_single (⟨0, h0lt⟩ : Fin (SD.len q))]
      · rw [dif_pos ⟨hqp, rfl⟩]
        symm
        rw [Finset.sum_eq_single (⟨p - 1, hplt⟩ : Fin (SD.len q))]
        · simp [hqp]
        · intro i _ hne
          have hine : (i : ℕ) ≠ p - 1 := fun h => hne (Fin.ext h)
          simp [hine]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hne
        have hjne : (j : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
        exact dif_neg (fun hc => hjne hc.2)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro i _; simp [hqp]
      · intro j _; exact dif_neg (fun hc => hqp hc.1)
  have hc0_cyc : ∀ (q : SD.α) (j : Fin (SD.len q)), (j : ℕ) + 1 < SD.len q → c0 ⟨q, j⟩ = 0 := by
    intro q j hj
    have h1 := hmulL (fun idx => c0 idx)
    rw [B.sum_repr a, hLa] at h1
    have h2 := z95 B _ h1.symm ⟨q, ⟨(j : ℕ) + 1, hj⟩⟩
    have hpos : 0 < ((⟨(j : ℕ) + 1, hj⟩ : Fin (SD.len q)) : ℕ) := Nat.succ_pos _
    rw [dif_pos hpos] at h2
    have hfin : (⟨(⟨(j : ℕ) + 1, hj⟩ : Fin (SD.len q)) - 1, by omega⟩ : Fin (SD.len q)) = j := by
      ext; simp
    rwa [hfin] at h2
  have hc1_cyc : ∀ (q : SD.α), SD.len q = p →
      c1 ⟨q, ⟨0, by have := SD.len_pos q; omega⟩⟩ = 0 := by
    intro q hqp
    have h1 := hmulLp (fun idx => c1 idx)
    rw [B.sum_repr b, hLpb] at h1
    have hplt : p - 1 < SD.len q := by omega
    have h2 := z95 B _ h1.symm ⟨q, ⟨p - 1, hplt⟩⟩
    simpa [hqp] using h2
  let d0 : (Σ q : SD.α, Fin (SD.len q)) → K := fun idx =>
    if hj : (idx.2 : ℕ) + 1 < SD.len idx.1 then c1 ⟨idx.1, ⟨(idx.2 : ℕ) + 1, hj⟩⟩ else 0
  let d1 : (Σ q : SD.α, Fin (SD.len q)) → K := fun idx =>
    if hq : SD.len idx.1 = p ∧ (idx.2 : ℕ) = 0 then
      c0 ⟨idx.1, ⟨p - 1, by omega⟩⟩
    else 0
  let y0 : z1 K s := ∑ idx, d0 idx • B idx
  let y1 : z1 K s := ∑ idx, d1 idx • B idx
  let y : z0 K s 1 := fun q => if q.2 = ∅ then y0.coeff q.1 else y1.coeff q.1
  have hLy0 : L * y0 = b := by
    rw [hmulL d0, ← B.sum_repr b]
    refine Finset.sum_congr rfl fun ⟨q, i⟩ _ => ?_
    congr 1
    by_cases hi : 0 < (i : ℕ)
    · rw [dif_pos hi]
      dsimp only [d0]
      have hlt : (i : ℕ) - 1 + 1 < SD.len q := by omega
      rw [dif_pos hlt]
      have hfin : (⟨(i : ℕ) - 1 + 1, hlt⟩ : Fin (SD.len q)) = i := by
        ext; dsimp only; omega
      rw [hfin]
    · rw [dif_neg hi]
      have hi0 : (i : ℕ) = 0 := by omega
      have hieq : i = ⟨0, by have := SD.len_pos q; omega⟩ := Fin.ext hi0
      rw [hieq]
      symm
      by_cases hqp : SD.len q = p
      · exact hc1_cyc q hqp
      · have hqlt : SD.len q < p := by have := SD.len_le q; omega
        have hrel := SD.deg_rel q hqlt
        apply hc1_wt q ⟨0, by have := SD.len_pos q; omega⟩
        omega
  have hLpy1 : L ^ (p - 1) * y1 = a := by
    rw [hmulLp d1, ← B.sum_repr a]
    refine Finset.sum_congr rfl fun ⟨q, i⟩ _ => ?_
    congr 1
    by_cases hqp : SD.len q = p ∧ (i : ℕ) = p - 1
    · rw [dif_pos hqp]
      dsimp only [d1]
      rw [dif_pos ⟨hqp.1, rfl⟩]
      have hfin : (⟨p - 1, by omega⟩ : Fin (SD.len q)) = i := Fin.ext hqp.2.symm
      rw [hfin]
    · rw [dif_neg hqp]
      symm
      by_cases hlt : (i : ℕ) + 1 < SD.len q
      · exact hc0_cyc q i hlt
      · have hitop : (i : ℕ) = SD.len q - 1 := by omega
        have hqlt : SD.len q < p := by
          have hle := SD.len_le q
          by_contra hge
          have hqp' : SD.len q = p := by omega
          exact hqp ⟨hqp', by omega⟩
        have hrel := SD.deg_rel q hqlt
        have hpos := SD.len_pos q
        apply hc0_wt q i
        omega
  refine ⟨y, ?_, ?_⟩
  · intro T I hne
    rcases z219 I with rfl | rfl
    · simp only [y, ite_true, y0, z1.sum_coeff, z1.z76]
      refine Finset.sum_eq_zero fun ⟨q, j⟩ _ => ?_
      by_cases hdeg : SD.deg q + (j : ℕ) = T.card
      · dsimp only [d0]
        split_ifs with hj
        · have hne' : 2 * ((SD.deg q + ((j : ℕ) + 1) : ℕ) : ℤ) + ((p : ℤ) - 2) ≠ h := by
            unfold z0.z18 at hne
            simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hne
            omega
          rw [hc1_wt q ⟨(j : ℕ) + 1, hj⟩ hne', zero_mul]
        · rw [zero_mul]
      · rw [z74 SD q j T (Ne.symm hdeg), mul_zero]
    · have hne_empty : ({0} : Finset (Fin 1)) ≠ ∅ := Finset.singleton_ne_empty 0
      simp only [y, if_neg hne_empty, y1, z1.sum_coeff, z1.z76]
      refine Finset.sum_eq_zero fun ⟨q, j⟩ _ => ?_
      by_cases hdeg : SD.deg q + (j : ℕ) = T.card
      · dsimp only [d1]
        split_ifs with hq
        · have hne' : 2 * ((SD.deg q + (p - 1) : ℕ) : ℤ) ≠ h := by
            unfold z0.z18 at hne
            simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hne
            omega
          rw [hc0_wt q ⟨p - 1, by omega⟩ hne', zero_mul]
        · rw [zero_mul]
      · rw [z74 SD q j T (Ne.symm hdeg), mul_zero]
  · ext ⟨T, I⟩
    rcases z219 I with rfl | rfl
    · have hy1_eq : (⟨fun S => y (S, {0})⟩ : z1 K s) = y1 := by
        apply z1.ext; intro S; simp [y]
      rw [(hD_apply y T).1, hy1_eq, hLpy1]
    · have hy0_eq : (⟨fun S => y (S, ∅)⟩ : z1 K s) = y0 := by
        apply z1.ext; intro S; simp [y]
      rw [(hD_apply y T).2, hy0_eq, hLy0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem z267 {K : Type*} [Field K] {p s : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p)
    (v : Fin s → K) (hv : ∀ a : Fin s, v a ≠ 0)
    (h : ℤ) (hh : h < (s : ℤ)) :
    z8 p (z0.z2 p (fun (_ : Fin 1) => v) (fun _ => (1 : K))) h := by
  let e := scaleExtEquiv (n := 1) v hv
  refine z172 e
    (fun h' x hx => z216 (fun a => (v a)⁻¹) hx)
    (fun h' y hy => z216 v hy)
    ?_ (lemma5_normalized hp hp2 h hh)
  intro x
  change scaleExt (fun a => (v a)⁻¹) (z0.z2 p (fun _ : Fin 1 => v) (fun _ => 1) x) =
    z0.z2 p (fun _ : Fin 1 => fun _ => (1 : K)) (fun _ => 1)
      (scaleExt (fun a => (v a)⁻¹) x)
  rw [z0.z21, z0.z21]
  have hlin : scaleAlg (fun a => (v a)⁻¹) (z1.z3 v) =
      z1.z3 (fun _ : Fin s => (1 : K)) := by
    rw [scaleAlg_linForm]
    congr 1; ext a; exact inv_mul_cancel₀ (hv a)
  simp only [Fin.sum_univ_one, one_smul, map_add, scaleExt_mulA, scaleExt_eps, scaleExt_iota,
    scaleAlg_pow, hlin]
end Lemma5

section BasisChange
variable {R : Type*} [CommRing R] {m n : ℕ}
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z60 (a b : Fin n → z1 R m) : z0 R m n →ₗ[R] z0 R m n :=
  ∑ k : Fin n, (z0.mulALin (a k) ∘ₗ z0.eps k + z0.mulALin (b k) ∘ₗ z0.iota k)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z84 (a b : Fin n → z1 R m) (x : z0 R m n) :
    z60 a b x = ∑ k : Fin n, (z0.mulA (a k) (z0.eps k x) + z0.mulA (b k) (z0.iota k x)) := by
  simp [z60, LinearMap.sum_apply]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z255 (p : ℕ) (u : Fin n → Fin m → R) (τ : Fin n → R) :
    z0.z2 p u τ =
      z60 (fun i => z1.z3 (u i))
              (fun i => τ i • (z1.z3 (u i)) ^ (p - 1)) := by
  refine LinearMap.ext fun x => ?_
  rw [z0.z21, z84]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [z0.z102]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def transvOp (i j : Fin n) (c : R) : z0 R m n →ₗ[R] z0 R m n :=
  LinearMap.id + c • (z0.eps i ∘ₗ z0.iota j)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z117 (i j : Fin n) (c : R) (x : z0 R m n) :
    transvOp i j c x = x + c • z0.eps i (z0.iota j x) := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z222 {i j : Fin n} (hij : i ≠ j) (x : z0 R m n) :
    z0.eps i (z0.iota j (z0.eps i (z0.iota j x))) = 0 := by
  have h1 : z0.iota j (z0.eps i (z0.iota j x)) =
      -z0.eps i (z0.iota j (z0.iota j x)) := by
    have h := z0.z53 i j (z0.iota j x)
    rw [if_neg hij] at h
    exact eq_neg_of_add_eq_zero_right h
  rw [h1, z0.iota_self, map_zero, neg_zero, map_zero]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z213 {i j : Fin n} (hij : i ≠ j) (c : R) (x : z0 R m n) :
    transvOp i j c (transvOp i j (-c) x) = x := by
  simp only [z117, map_add, neg_smul, map_neg, map_smul,
    z222 hij, smul_zero, add_zero]
  abel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def transvEquiv {i j : Fin n} (hij : i ≠ j) (c : R) : z0 R m n ≃ₗ[R] z0 R m n :=
  LinearEquiv.ofLinearMap (transvOp i j c) (transvOp i j (-c))
    (LinearMap.ext fun x => z213 hij c x)
    (LinearMap.ext fun x => by
      have h := z213 hij (-c) x
      simpa using h)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z212 {p : ℕ} {h : ℤ} (i j : Fin n) (c : R)
    {x : z0 R m n} (hx : z0.z6 p h x) :
    z0.z6 p h (transvOp i j c x) := by
  rw [z117]
  refine hx.add ?_
  have h1 := (hx.iota j).eps i
  have heq : h - ((p : ℤ) - 2) + ((p : ℤ) - 2) = h := sub_add_cancel _ _
  rw [heq] at h1
  exact h1.smul c
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z284 (i j : Fin n) (c : R) (g : z1 R m) (x : z0 R m n) :
    transvOp i j c (z0.mulA g x) = z0.mulA g (transvOp i j c x) := by
  simp only [z117, z0.iota_mulA, z0.eps_mulA, z0.z36,
    z0.z89]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma transvOp_conj_eps {i j : Fin n} (hij : i ≠ j) (c : R) (k : Fin n) (x : z0 R m n) :
    transvOp i j c (z0.eps k (transvOp i j (-c) x)) =
      z0.eps k x + if k = j then c • z0.eps i x else 0 := by
  have hcomm : z0.eps i (z0.iota j (z0.eps k x)) -
      z0.eps k (z0.eps i (z0.iota j x)) =
      if k = j then z0.eps i x else 0 := by
    have h1 : z0.iota j (z0.eps k x) = (if k = j then x else 0) - z0.eps k (z0.iota j x) :=
      eq_sub_of_add_eq' (z0.z53 k j x)
    have h2 : z0.eps i (z0.eps k (z0.iota j x)) =
        -z0.eps k (z0.eps i (z0.iota j x)) :=
      eq_neg_of_add_eq_zero_left (z0.z259 i k (z0.iota j x))
    rw [h1, map_sub, h2, sub_neg_eq_add]
    split_ifs <;> simp
  have hquad : z0.eps i (z0.iota j (z0.eps k (z0.eps i (z0.iota j x)))) = 0 := by
    have h1 : z0.iota j (z0.eps k (z0.eps i (z0.iota j x))) =
        (if k = j then z0.eps i (z0.iota j x) else 0) -
          z0.eps k (z0.iota j (z0.eps i (z0.iota j x))) :=
      eq_sub_of_add_eq' (z0.z53 k j _)
    rw [h1, map_sub]
    have h2 : z0.eps i (z0.eps k (z0.iota j (z0.eps i (z0.iota j x)))) = 0 := by
      have ha : z0.eps i (z0.eps k (z0.iota j (z0.eps i (z0.iota j x)))) =
          -z0.eps k (z0.eps i (z0.iota j (z0.eps i (z0.iota j x)))) :=
        eq_neg_of_add_eq_zero_left (z0.z259 i k _)
      rw [ha, z222 hij, map_zero, neg_zero]
    rw [h2, sub_zero]
    split_ifs
    · rw [z0.eps_self]
    · rw [map_zero]
  simp only [z117, map_add, neg_smul, map_neg, map_smul, hquad, smul_zero, add_zero]
  have hstep : z0.eps k x + c • z0.eps i (z0.iota j (z0.eps k x)) +
      -(c • z0.eps k (z0.eps i (z0.iota j x))) =
      z0.eps k x + c • (z0.eps i (z0.iota j (z0.eps k x)) -
        z0.eps k (z0.eps i (z0.iota j x))) := by
    rw [smul_sub]; abel
  rw [hstep, hcomm]
  split_ifs <;> simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z285 {i j : Fin n} (hij : i ≠ j) (c : R) (k : Fin n) (x : z0 R m n) :
    transvOp i j c (z0.iota k (transvOp i j (-c) x)) =
      z0.iota k x - if k = i then c • z0.iota j x else 0 := by
  have hcomm : z0.eps i (z0.iota j (z0.iota k x)) -
      z0.iota k (z0.eps i (z0.iota j x)) =
      -(if k = i then z0.iota j x else 0) := by
    have h1 : z0.iota j (z0.iota k x) = -z0.iota k (z0.iota j x) :=
      eq_neg_of_add_eq_zero_left (z0.z139 j k x)
    have h2 : z0.eps i (z0.iota k (z0.iota j x)) =
        (if i = k then z0.iota j x else 0) - z0.iota k (z0.eps i (z0.iota j x)) :=
      eq_sub_of_add_eq (z0.z53 i k (z0.iota j x))
    rw [h1, map_neg, h2]
    by_cases hki : k = i
    · subst hki; simp
    · have hik : ¬i = k := fun h => hki h.symm
      simp [hki, hik]
  have hquad : z0.eps i (z0.iota j (z0.iota k (z0.eps i (z0.iota j x)))) = 0 := by
    have h1 : z0.iota j (z0.iota k (z0.eps i (z0.iota j x))) =
        -z0.iota k (z0.iota j (z0.eps i (z0.iota j x))) :=
      eq_neg_of_add_eq_zero_left (z0.z139 j k _)
    have h2 : z0.iota j (z0.eps i (z0.iota j x)) =
        -z0.eps i (z0.iota j (z0.iota j x)) := by
      have h := z0.z53 i j (z0.iota j x)
      rw [if_neg hij] at h
      exact eq_neg_of_add_eq_zero_right h
    rw [h1, h2, z0.iota_self, map_zero, neg_zero, map_zero, neg_zero, map_zero]
  simp only [z117, map_add, neg_smul, map_neg, map_smul, hquad, smul_zero, add_zero]
  have hstep : z0.iota k x + c • z0.eps i (z0.iota j (z0.iota k x)) +
      -(c • z0.iota k (z0.eps i (z0.iota j x))) =
      z0.iota k x + c • (z0.eps i (z0.iota j (z0.iota k x)) -
        z0.iota k (z0.eps i (z0.iota j x))) := by
    rw [smul_sub]; abel
  rw [hstep, hcomm, smul_neg, sub_eq_add_neg]
  split_ifs <;> simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z246 {i j : Fin n} (hij : i ≠ j) (c : R)
    (a b : Fin n → z1 R m) (x : z0 R m n) :
    transvOp i j c (z60 a b (transvOp i j (-c) x)) =
      z60 (fun k => a k + if k = i then c • a j else 0)
              (fun k => b k - if k = j then c • b i else 0) x := by
  rw [z84, z84, map_sum]
  have h1 : ∑ k : Fin n, transvOp i j c (z0.mulA (a k) (z0.eps k (transvOp i j (-c) x)) +
      z0.mulA (b k) (z0.iota k (transvOp i j (-c) x))) =
      (∑ k : Fin n, z0.mulA (a k) (z0.eps k x)) +
      z0.mulA (c • a j) (z0.eps i x) +
      ((∑ k : Fin n, z0.mulA (b k) (z0.iota k x)) -
       z0.mulA (c • b i) (z0.iota j x)) := by
    have hsplit : ∀ k : Fin n,
        transvOp i j c (z0.mulA (a k) (z0.eps k (transvOp i j (-c) x)) +
          z0.mulA (b k) (z0.iota k (transvOp i j (-c) x))) =
        (z0.mulA (a k) (z0.eps k x) +
          if k = j then z0.mulA (c • a j) (z0.eps i x) else 0) +
        (z0.mulA (b k) (z0.iota k x) -
          if k = i then z0.mulA (c • b i) (z0.iota j x) else 0) := by
      intro k
      rw [map_add, z284, z284, transvOp_conj_eps hij, z285 hij,
          z0.z36, sub_eq_add_neg (z0.iota k x), z0.z36]
      congr 1
      · congr 1
        split_ifs with hkj
        · subst hkj; rw [z0.z89, z0.z102]
        · rw [z0.z25]
      · rw [sub_eq_add_neg]
        congr 1
        have hneg : ∀ y : z0 R m n, z0.mulA (b k) (-y) = -z0.mulA (b k) y := fun y => by
          have := z0.z36 (b k) y (-y)
          rw [add_neg_cancel, z0.z25] at this
          exact eq_neg_of_add_eq_zero_right this.symm
        rw [hneg]
        congr 1
        split_ifs with hki
        · subst hki; rw [z0.z89, z0.z102]
        · rw [z0.z25]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [h1]
  have h2 : ∑ k : Fin n, (z0.mulA (a k + if k = i then c • a j else 0) (z0.eps k x) +
      z0.mulA (b k - if k = j then c • b i else 0) (z0.iota k x)) =
      (∑ k : Fin n, z0.mulA (a k) (z0.eps k x)) +
      z0.mulA (c • a j) (z0.eps i x) +
      ((∑ k : Fin n, z0.mulA (b k) (z0.iota k x)) -
       z0.mulA (c • b i) (z0.iota j x)) := by
    have hsplit : ∀ k : Fin n,
        z0.mulA (a k + if k = i then c • a j else 0) (z0.eps k x) +
          z0.mulA (b k - if k = j then c • b i else 0) (z0.iota k x) =
        (z0.mulA (a k) (z0.eps k x) +
          if k = i then z0.mulA (c • a j) (z0.eps i x) else 0) +
        (z0.mulA (b k) (z0.iota k x) -
          if k = j then z0.mulA (c • b i) (z0.iota j x) else 0) := by
      intro k
      rw [z0.z79, sub_eq_add_neg (b k), z0.z79]
      congr 1
      · congr 1
        split_ifs with hki
        · subst hki; rfl
        · rw [z0.z54]
      · rw [sub_eq_add_neg]
        congr 1
        have hneg : ∀ g : z1 R m, z0.mulA (-g) (z0.iota k x) = -z0.mulA g (z0.iota k x) :=
          fun g => by
            have := z0.z79 g (-g) (z0.iota k x)
            rw [add_neg_cancel, z0.z54] at this
            exact eq_neg_of_add_eq_zero_right this.symm
        rw [hneg]
        congr 1
        split_ifs with hkj
        · subst hkj; rfl
        · rw [z0.z54]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [h2]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def diagAllOp (D : Fin n → R) : z0 R m n →ₗ[R] z0 R m n where
  toFun x q := (∏ i ∈ q.2, D i) * x q
  map_add' x y := by ext ⟨S, I⟩; simp [mul_add]
  map_smul' r x := by ext ⟨S, I⟩; simp [mul_left_comm]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z90 (D : Fin n → R) (x : z0 R m n)
    (S : Finset (Fin m)) (I : Finset (Fin n)) :
    diagAllOp D x (S, I) = (∏ i ∈ I, D i) * x (S, I) := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z201 {p : ℕ} {h : ℤ} (D : Fin n → R)
    {x : z0 R m n} (hx : z0.z6 p h x) :
    z0.z6 p h (diagAllOp D x) := fun S I hne => by
  simp [z90, hx S I hne]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z273 (D : Fin n → R) (g : z1 R m) (x : z0 R m n) :
    diagAllOp D (z0.mulA g x) = z0.mulA g (diagAllOp D x) := by
  ext ⟨S, I⟩
  simp only [z90, z0.z35, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => by ring
section FieldBasisChange
variable {K : Type*} [Field K]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z221 {p : ℕ} (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) :
    ∃ (e : z0 K m n ≃ₗ[K] z0 K m n),
      (∀ h x, z0.z6 p h x → z0.z6 p h (e x)) ∧
      (∀ h y, z0.z6 p h y → z0.z6 p h (e.symm y)) ∧
      (∀ (a b : Fin n → z1 K m) (x : z0 K m n),
        e (z60 a b (e.symm x)) =
          z60 (fun k => ∑ j : Fin n, M k j • a j)
                  (fun k => ∑ j : Fin n, M⁻¹ j k • b j) x) := by
  let PropM : Matrix (Fin n) (Fin n) K → Prop := fun N =>
    ∃ (e : z0 K m n ≃ₗ[K] z0 K m n),
      (∀ h x, z0.z6 p h x → z0.z6 p h (e x)) ∧
      (∀ h y, z0.z6 p h y → z0.z6 p h (e.symm y)) ∧
      (∀ (a b : Fin n → z1 K m) (x : z0 K m n),
        e (z60 a b (e.symm x)) =
          z60 (fun k => ∑ j : Fin n, N k j • a j)
                  (fun k => ∑ j : Fin n, N⁻¹ j k • b j) x)
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero PropM M hM ?_ ?_ ?_
  ·
    intro D hD
    have hDne : ∀ i : Fin n, D i ≠ 0 := by
      rw [Matrix.det_diagonal] at hD
      intro i hi
      exact hD (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    let e : z0 K m n ≃ₗ[K] z0 K m n :=
      LinearEquiv.ofLinearMap (diagAllOp D) (diagAllOp (fun i => (D i)⁻¹))
        (LinearMap.ext fun x => by
          ext ⟨S, I⟩
          simp only [LinearMap.comp_apply, LinearMap.id_apply, z90, ← mul_assoc,
            ← Finset.prod_mul_distrib]
          have h1 : ∏ i ∈ I, D i * (D i)⁻¹ = 1 :=
            Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hDne i)
          rw [h1, one_mul])
        (LinearMap.ext fun x => by
          ext ⟨S, I⟩
          simp only [LinearMap.comp_apply, LinearMap.id_apply, z90, ← mul_assoc,
            ← Finset.prod_mul_distrib]
          have h1 : ∏ i ∈ I, (D i)⁻¹ * D i = 1 :=
            Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (hDne i)
          rw [h1, one_mul])
    have hinv : (Matrix.diagonal D)⁻¹ = Matrix.diagonal (fun i => (D i)⁻¹) := by
      have hmul : Matrix.diagonal (fun i => (D i)⁻¹) * Matrix.diagonal D = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with h
        · exact inv_mul_cancel₀ (hDne i)
        · rfl
      exact Matrix.inv_eq_left_inv hmul
    refine ⟨e, fun h x hx => z201 D hx,
      fun h y hy => z201 (fun i => (D i)⁻¹) hy, fun a b x => ?_⟩
    change diagAllOp D (z60 a b (diagAllOp (fun i => (D i)⁻¹) x)) = _
    rw [z84, z84, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have ha_eq : ∑ j : Fin n, Matrix.diagonal D k j • a j = D k • a k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hb_eq : ∑ j : Fin n, (Matrix.diagonal D)⁻¹ j k • b j = (D k)⁻¹ • b k := by
      rw [hinv, Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [ha_eq, hb_eq, map_add, z273, z273]
    have heps : diagAllOp D (z0.eps k (diagAllOp (fun i => (D i)⁻¹) x)) =
        D k • z0.eps k x := by
      ext ⟨S, I⟩
      simp only [z90, z0.eps_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k ∈ I
      · rw [if_pos hk, if_pos hk]
        have hprod : (∏ i ∈ I, D i) * (∏ i ∈ I.erase k, (D i)⁻¹) = D k := by
          rw [← Finset.mul_prod_erase I D hk, mul_assoc, ← Finset.prod_mul_distrib]
          have h1 : ∏ i ∈ I.erase k, D i * (D i)⁻¹ = 1 :=
            Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hDne i)
          rw [h1, mul_one]
        calc (∏ i ∈ I, D i) * ((z0.extSign k I : K) * ((∏ i ∈ I.erase k, (D i)⁻¹) * x (S, I.erase k)))
            = ((∏ i ∈ I, D i) * (∏ i ∈ I.erase k, (D i)⁻¹)) * ((z0.extSign k I : K) * x (S, I.erase k)) := by ring
          _ = D k * ((z0.extSign k I : K) * x (S, I.erase k)) := by rw [hprod]
      · rw [if_neg hk, if_neg hk, mul_zero, mul_zero]
    have hiota : diagAllOp D (z0.iota k (diagAllOp (fun i => (D i)⁻¹) x)) =
        (D k)⁻¹ • z0.iota k x := by
      ext ⟨S, I⟩
      simp only [z90, z0.z52, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k ∉ I
      · rw [if_pos hk, if_pos hk]
        have hprod : (∏ i ∈ I, D i) * (∏ i ∈ insert k I, (D i)⁻¹) = (D k)⁻¹ := by
          rw [Finset.prod_insert hk, mul_left_comm, ← Finset.prod_mul_distrib]
          have h1 : ∏ i ∈ I, D i * (D i)⁻¹ = 1 :=
            Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hDne i)
          rw [h1, mul_one]
        calc (∏ i ∈ I, D i) * ((z0.extSign k I : K) * ((∏ i ∈ insert k I, (D i)⁻¹) * x (S, insert k I)))
            = ((∏ i ∈ I, D i) * (∏ i ∈ insert k I, (D i)⁻¹)) * ((z0.extSign k I : K) * x (S, insert k I)) := by ring
          _ = (D k)⁻¹ * ((z0.extSign k I : K) * x (S, insert k I)) := by rw [hprod]
      · rw [if_neg hk, if_neg hk, mul_zero, mul_zero]
    rw [heps, hiota, z0.z89, z0.z89,
        z0.z102, z0.z102]
  ·
    intro t
    refine ⟨transvEquiv t.hij t.c,
      fun h x hx => z212 t.i t.j t.c hx,
      fun h y hy => z212 t.i t.j (-t.c) hy,
      fun a b x => ?_⟩
    change transvOp t.i t.j t.c (z60 a b (transvOp t.i t.j (-t.c) x)) = _
    rw [z246 t.hij t.c a b x]
    have htinv : t.toMatrix⁻¹ = t.inv.toMatrix :=
      Matrix.inv_eq_left_inv t.inv_mul
    have ha_eq : (fun k => a k + if k = t.i then t.c • a t.j else 0) =
        fun k => ∑ l : Fin n, t.toMatrix k l • a l := by
      funext k; apply z1.ext; intro S
      have hsum : ∑ l : Fin n, t.toMatrix k l • a l = a k + if k = t.i then t.c • a t.j else 0 := by
        have hmat : ∀ l : Fin n, t.toMatrix k l • a l =
            (if k = l then a l else 0) + (if k = t.i ∧ l = t.j then t.c • a l else 0) := by
          intro l
          change ((1 : Matrix (Fin n) (Fin n) K) k l + Matrix.single t.i t.j t.c k l) • a l = _
          rw [add_smul, Matrix.one_apply, Matrix.single]
          simp only [Matrix.of_apply]
          congr 1
          · split_ifs <;> simp
          · by_cases h1 : k = t.i <;> by_cases h2 : l = t.j
            · subst h1; subst h2; simp
            · have h2' : ¬(t.j = l) := fun h => h2 h.symm
              simp [h1, h2, h2']
            · have h1' : ¬(t.i = k) := fun h => h1 h.symm
              simp [h1, h1', h2]
            · have h1' : ¬(t.i = k) := fun h => h1 h.symm
              simp [h1, h1', h2]
        simp_rw [hmat, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hl; simp [Ne.symm hl]
          · intro h; exact absurd (Finset.mem_univ k) h
        · rw [Finset.sum_eq_single t.j]
          · simp
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ t.j) h
      rw [hsum]
    have hb_eq : (fun k => b k - if k = t.j then t.c • b t.i else 0) =
        fun k => ∑ l : Fin n, t.toMatrix⁻¹ l k • b l := by
      funext k; apply z1.ext; intro S
      rw [htinv]
      have hsum : ∑ l : Fin n, t.inv.toMatrix l k • b l = b k - if k = t.j then t.c • b t.i else 0 := by
        have hmat : ∀ l : Fin n, t.inv.toMatrix l k • b l =
            (if l = k then b l else 0) + (if l = t.i ∧ k = t.j then (-t.c) • b l else 0) := by
          intro l
          change ((1 : Matrix (Fin n) (Fin n) K) l k + Matrix.single t.i t.j (-t.c) l k) • b l = _
          rw [add_smul, Matrix.one_apply, Matrix.single]
          simp only [Matrix.of_apply]
          congr 1
          · split_ifs <;> simp
          · by_cases h1 : l = t.i <;> by_cases h2 : k = t.j
            · subst h1; subst h2; simp
            · have h2' : ¬(t.j = k) := fun h => h2 h.symm
              simp [h1, h2, h2']
            · have h1' : ¬(t.i = l) := fun h => h1 h.symm
              simp [h1, h1', h2]
            · have h1' : ¬(t.i = l) := fun h => h1 h.symm
              simp [h1, h1', h2]
        simp_rw [hmat, Finset.sum_add_distrib]
        rw [sub_eq_add_neg]
        congr 1
        · rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ k) h
        · rw [Finset.sum_eq_single t.i]
          · simp; split_ifs <;> simp
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ t.i) h
      rw [hsum]
    rw [ha_eq, hb_eq]
  ·
    intro A B hA hB ⟨eA, hAwt, hAinv, hAconj⟩ ⟨eB, hBwt, hBinv, hBconj⟩
    refine ⟨eB.trans eA,
      fun h x hx => hAwt h _ (hBwt h x hx),
      fun h y hy => hBinv h _ (hAinv h y hy),
      fun a b x => ?_⟩
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
    rw [hBconj, hAconj]
    have hABinv : (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
      have hA_isUnit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
      have hB_isUnit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
      have hmul : (B⁻¹ * A⁻¹) * (A * B) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹ A B, Matrix.nonsing_inv_mul A hA_isUnit,
            Matrix.one_mul, Matrix.nonsing_inv_mul B hB_isUnit]
      exact Matrix.inv_eq_left_inv hmul
    have ha_eq : (fun k => ∑ r : Fin n, A k r • ∑ s : Fin n, B r s • a s) =
        fun k => ∑ s : Fin n, (A * B) k s • a s := by
      funext k; apply z1.ext; intro S
      simp only [z1.sum_coeff, z1.z76, Matrix.mul_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    have hb_eq : (fun k => ∑ r : Fin n, A⁻¹ r k • ∑ s : Fin n, B⁻¹ s r • b s) =
        fun k => ∑ s : Fin n, (A * B)⁻¹ s k • b s := by
      funext k; apply z1.ext; intro S
      rw [hABinv]
      simp only [z1.sum_coeff, z1.z76, Matrix.mul_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    rw [ha_eq, hb_eq]
end FieldBasisChange
end BasisChange
section PolySyzygy
variable {K : Type*} [CommRing K]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def evalLast0 {n : ℕ} : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun k : Fin (n + 1) =>
    if hk : k = Fin.last n then 0 else MvPolynomial.X (k.castPred hk)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def liftLast {n : ℕ} : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  MvPolynomial.rename Fin.castSucc
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z88 {n : ℕ} (i : Fin n) :
    evalLast0 (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) K) = MvPolynomial.X i := by
  simp [evalLast0, Fin.castSucc_ne_last]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma evalLast0_X_last {n : ℕ} :
    evalLast0 (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) K) = 0 := by
  simp [evalLast0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z298 {n : ℕ} (P : MvPolynomial (Fin n) K) :
    evalLast0 (liftLast P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalLast0, liftLast]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, map_mul, hp]
      simp [liftLast, z88]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma liftLast_eq_aeval {n : ℕ} (P : MvPolynomial (Fin n) K) :
    liftLast P = MvPolynomial.aeval (fun i : Fin n => (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) K)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [liftLast]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp]; simp [liftLast]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z149 {n d : ℕ} {P : MvPolynomial (Fin n) K}
    (hP : P.IsHomogeneous d) : (liftLast P).IsHomogeneous d := by
  rw [liftLast_eq_aeval]
  have h2 := MvPolynomial.IsHomogeneous.aeval hP
    (fun i : Fin n => (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) K))
    (fun i => MvPolynomial.isHomogeneous_X _ _)
  simpa [mul_one] using h2
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z233 {n d : ℕ} {P : MvPolynomial (Fin (n + 1)) K}
    (hP : P.IsHomogeneous d) : (evalLast0 P).IsHomogeneous d := by
  let g : Fin (n + 1) → MvPolynomial (Fin n) K :=
    fun k => if hk : k = Fin.last n then 0 else MvPolynomial.X (k.castPred hk)
  have h1 : ∀ k : Fin (n + 1), (g k).IsHomogeneous 1 := by
    intro k
    dsimp only [g]
    split_ifs
    · exact MvPolynomial.isHomogeneous_zero _ _ 1
    · exact MvPolynomial.isHomogeneous_X _ _
  have h2 := MvPolynomial.IsHomogeneous.aeval hP g h1
  simpa [evalLast0, g, mul_one] using h2
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def divLast {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) : MvPolynomial (Fin (n + 1)) K :=
  ∑ s ∈ P.support,
    if 0 < s (Fin.last n) then
      MvPolynomial.monomial (s - Finsupp.single (Fin.last n) 1) (P.coeff s)
    else 0
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z260 {n d : ℕ} {P : MvPolynomial (Fin (n + 1)) K}
    (hP : P.IsHomogeneous (d + 1)) : (divLast P).IsHomogeneous d := by
  unfold divLast
  refine MvPolynomial.IsHomogeneous.sum P.support _ d fun s hs => ?_
  split_ifs with hpos
  · apply MvPolynomial.isHomogeneous_monomial
    have hcoeff : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hdeg : s.degree = d + 1 := by
      by_contra hne
      exact hcoeff (hP.coeff_eq_zero hne)
    have hle : Finsupp.single (Fin.last n) 1 ≤ s := by
      intro k
      by_cases hk : k = Fin.last n
      · subst hk; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hk]; exact Nat.zero_le _
    have hadd : (s - Finsupp.single (Fin.last n) 1) + Finsupp.single (Fin.last n) 1 = s :=
      tsub_add_cancel_of_le hle
    have hdeg_add : (s - Finsupp.single (Fin.last n) 1).degree +
        (Finsupp.single (Fin.last n) 1).degree = s.degree := by
      rw [← map_add Finsupp.degree, hadd]
    have hdeg1 : (Finsupp.single (Fin.last n) 1).degree = 1 := by
      change ∑ i ∈ (Finsupp.single (Fin.last n) 1).support, Finsupp.single (Fin.last n) 1 i = 1
      simp
    omega
  · exact MvPolynomial.isHomogeneous_zero _ _ d
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z134 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) :
    P = liftLast (evalLast0 P) + MvPolynomial.X (Fin.last n) * divLast P := by
  have hP : P = ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s) := P.as_sum
  have hlift : liftLast (evalLast0 P) =
      ∑ s ∈ P.support, liftLast (evalLast0 (MvPolynomial.monomial s (P.coeff s))) := by
    conv_lhs => rw [hP]
    rw [map_sum, map_sum]
  conv_lhs => rw [hP]
  rw [hlift, divLast, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hpos : 0 < s (Fin.last n)
  · rw [if_pos hpos]
    have heval0 : evalLast0 (MvPolynomial.monomial s (P.coeff s)) = 0 := by
      rw [evalLast0, MvPolynomial.aeval_monomial, Finsupp.prod]
      have hmem : Fin.last n ∈ s.support := Finsupp.mem_support_iff.mpr (by omega)
      rw [← Finset.mul_prod_erase s.support _ hmem, dif_pos rfl, zero_pow (by omega),
          zero_mul, mul_zero]
    rw [heval0, map_zero, zero_add, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    refine congrArg (fun t => MvPolynomial.monomial t (P.coeff s)) ?_
    ext k
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hk : k = Fin.last n
    · subst hk; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hk, zero_add, Nat.sub_zero]
  · rw [if_neg hpos, mul_zero, add_zero]
    have hs0 : s (Fin.last n) = 0 := by omega
    rw [evalLast0, MvPolynomial.aeval_monomial, map_mul, map_finsuppProd]
    have hC : liftLast (algebraMap K (MvPolynomial (Fin n) K) (P.coeff s)) =
        MvPolynomial.C (P.coeff s) := by
      simp [liftLast]
    rw [hC, MvPolynomial.monomial_eq, Finsupp.prod, Finsupp.prod]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkne : k ≠ Fin.last n := by
      intro h; subst h
      exact (Finsupp.mem_support_iff.mp hk) hs0
    rw [dif_neg hkne, map_pow]
    simp [liftLast, Fin.castSucc_castPred k hkne]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma X_mul_eq_zero_iff {n : ℕ} (k : Fin n) (P : MvPolynomial (Fin n) K) :
    MvPolynomial.X k * P = 0 → P = 0 := by
  intro h
  ext s
  have h1 := congrArg (fun Q => Q.coeff (Finsupp.single k 1 + s)) h
  rw [MvPolynomial.coeff_X_mul] at h1
  simpa using h1
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z194 :
    ∀ (n d : ℕ) (C : Fin n → MvPolynomial (Fin n) K),
      (∀ k, (C k).IsHomogeneous (d + 1)) →
      (∑ k : Fin n, MvPolynomial.X k * C k = 0) →
      ∃ F : Fin n → Fin n → MvPolynomial (Fin n) K,
        (∀ i j, (F i j).IsHomogeneous d) ∧
        ∀ k : Fin n, C k = ∑ i : Fin n, ∑ j : Fin n,
          F i j * ((if k = i then MvPolynomial.X j else 0) -
                   (if k = j then MvPolynomial.X i else 0))
  | 0, d, C, _, _ => ⟨fun i _ => i.elim0, fun i => i.elim0, fun k => k.elim0⟩
  | n + 1, d, C, hhom, hrel => by
      let last : Fin (n + 1) := Fin.last n
      let C0 : Fin n → MvPolynomial (Fin n) K := fun i => evalLast0 (C i.castSucc)
      have hC0_hom : ∀ i : Fin n, (C0 i).IsHomogeneous (d + 1) :=
        fun i => z233 (hhom i.castSucc)
      have hC0_rel : ∑ i : Fin n, MvPolynomial.X i * C0 i = 0 := by
        have h := congrArg evalLast0 hrel
        rw [map_zero, map_sum, Fin.sum_univ_castSucc] at h
        simp only [map_mul, z88, evalLast0_X_last, zero_mul, add_zero] at h
        exact h
      obtain ⟨F0, hF0_hom, hF0_eq⟩ := z194 n d C0 hC0_hom hC0_rel
      let R : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K := fun k =>
        C k - ∑ a : Fin n, ∑ b : Fin n,
          liftLast (F0 a b) *
            ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
             (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))
      have hR_hom : ∀ k : Fin (n + 1), (R k).IsHomogeneous (d + 1) := by
        intro k
        refine (hhom k).sub (MvPolynomial.IsHomogeneous.sum Finset.univ _ (d + 1) fun a _ =>
          MvPolynomial.IsHomogeneous.sum Finset.univ _ (d + 1) fun b _ => ?_)
        have hterm : ((if k = a.castSucc then MvPolynomial.X b.castSucc else (0 : MvPolynomial (Fin (n + 1)) K)) -
            (if k = b.castSucc then MvPolynomial.X a.castSucc else 0)).IsHomogeneous 1 := by
          refine MvPolynomial.IsHomogeneous.sub ?_ ?_
          · split_ifs
            · exact MvPolynomial.isHomogeneous_X _ _
            · exact MvPolynomial.isHomogeneous_zero _ _ 1
          · split_ifs
            · exact MvPolynomial.isHomogeneous_X _ _
            · exact MvPolynomial.isHomogeneous_zero _ _ 1
        exact (z149 (hF0_hom a b)).mul hterm
      have hR_rel : ∑ k : Fin (n + 1), MvPolynomial.X k * R k = 0 := by
        have hsplit : ∑ k : Fin (n + 1), MvPolynomial.X k * R k =
            (∑ k : Fin (n + 1), MvPolynomial.X k * C k) -
            ∑ k : Fin (n + 1), MvPolynomial.X k *
              (∑ a : Fin n, ∑ b : Fin n, liftLast (F0 a b) *
                ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
                 (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by dsimp only [R]; rw [mul_sub]
        rw [hsplit, hrel, zero_sub, neg_eq_zero]
        have hswap : ∑ k : Fin (n + 1), MvPolynomial.X k *
            (∑ a : Fin n, ∑ b : Fin n, liftLast (F0 a b) *
              ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
               (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))) =
            ∑ a : Fin n, ∑ b : Fin n, liftLast (F0 a b) *
              ∑ k : Fin (n + 1), MvPolynomial.X k *
                ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
                 (if k = b.castSucc then MvPolynomial.X a.castSucc else 0)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hswap]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        have hinner : ∑ k : Fin (n + 1), MvPolynomial.X k *
            ((if k = a.castSucc then MvPolynomial.X b.castSucc else (0 : MvPolynomial (Fin (n + 1)) K)) -
             (if k = b.castSucc then MvPolynomial.X a.castSucc else 0)) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have h1 : ∑ k : Fin (n + 1), MvPolynomial.X k *
              (if k = a.castSucc then MvPolynomial.X b.castSucc else (0 : MvPolynomial (Fin (n + 1)) K)) =
              MvPolynomial.X a.castSucc * MvPolynomial.X b.castSucc := by
            rw [Finset.sum_eq_single a.castSucc]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h2 : ∑ k : Fin (n + 1), MvPolynomial.X k *
              (if k = b.castSucc then MvPolynomial.X a.castSucc else (0 : MvPolynomial (Fin (n + 1)) K)) =
              MvPolynomial.X b.castSucc * MvPolynomial.X a.castSucc := by
            rw [Finset.sum_eq_single b.castSucc]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1, h2, mul_comm, sub_self]
        rw [hinner, mul_zero]
      have hR_eval0 : ∀ i : Fin n, evalLast0 (R i.castSucc) = 0 := by
        intro i
        dsimp only [R]
        rw [map_sub, map_sum]
        have hsum : ∑ a : Fin n, evalLast0 (∑ b : Fin n, liftLast (F0 a b) *
            ((if i.castSucc = a.castSucc then MvPolynomial.X b.castSucc else 0) -
             (if i.castSucc = b.castSucc then MvPolynomial.X a.castSucc else 0))) = C0 i := by
          rw [hF0_eq i]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [map_mul, z298, map_sub]
          congr 1
          congr 1
          · by_cases hia : i = a
            · subst hia; simp [z88]
            · have hne : i.castSucc ≠ a.castSucc := fun h => hia (Fin.castSucc_injective n h)
              simp [hia, hne]
          · by_cases hib : i = b
            · subst hib; simp [z88]
            · have hne : i.castSucc ≠ b.castSucc := fun h => hib (Fin.castSucc_injective n h)
              simp [hib, hne]
        rw [hsum, sub_self]
      let Q : Fin n → MvPolynomial (Fin (n + 1)) K := fun i => divLast (R i.castSucc)
      have hQ_hom : ∀ i : Fin n, (Q i).IsHomogeneous d := fun i => z260 (hR_hom i.castSucc)
      have hQ_eq : ∀ i : Fin n, R i.castSucc = MvPolynomial.X last * Q i := by
        intro i
        have h := z134 (R i.castSucc)
        rw [hR_eval0 i, map_zero, zero_add] at h
        exact h
      have hR_last : R last = -∑ i : Fin n, MvPolynomial.X i.castSucc * Q i := by
        have hmul0 : MvPolynomial.X last * (R last + ∑ i : Fin n, MvPolynomial.X i.castSucc * Q i) = 0 := by
          rw [mul_add, Finset.mul_sum]
          have h1 : ∑ i : Fin n, MvPolynomial.X last * (MvPolynomial.X i.castSucc * Q i) =
              ∑ i : Fin n, MvPolynomial.X i.castSucc * R i.castSucc := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hQ_eq i]; ring
          rw [h1, add_comm (MvPolynomial.X last * R last)]
          simpa [Fin.sum_univ_castSucc, last] using hR_rel
        have hsum0 : R last + ∑ i : Fin n, MvPolynomial.X i.castSucc * Q i = 0 :=
          X_mul_eq_zero_iff last _ hmul0
        exact eq_neg_of_add_eq_zero_left hsum0
      let F : Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (n + 1)) K := fun u w =>
        if hu : u = last then 0
        else if hw : w = last then Q (u.castPred hu)
        else liftLast (F0 (u.castPred hu) (w.castPred hw))
      refine ⟨F, ?_, ?_⟩
      · intro u w
        dsimp only [F]
        split_ifs
        · exact MvPolynomial.isHomogeneous_zero _ _ d
        · exact hQ_hom _
        · exact z149 (hF0_hom _ _)
      · intro k
        have hF_sum : ∑ u : Fin (n + 1), ∑ w : Fin (n + 1),
            F u w * ((if k = u then MvPolynomial.X w else 0) - (if k = w then MvPolynomial.X u else 0)) =
            (∑ a : Fin n, ∑ b : Fin n,
              liftLast (F0 a b) *
                ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
                 (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))) +
            ∑ a : Fin n, Q a *
              ((if k = a.castSucc then MvPolynomial.X last else 0) -
               (if k = last then MvPolynomial.X a.castSucc else 0)) := by
          rw [Fin.sum_univ_castSucc]
          have hlast_u : ∑ w : Fin (n + 1), F last w *
              ((if k = last then MvPolynomial.X w else 0) - (if k = w then MvPolynomial.X last else 0)) = 0 := by
            refine Finset.sum_eq_zero fun w _ => ?_
            simp [F]
          rw [hlast_u, add_zero]
          have hsplit : ∀ a : Fin n,
              ∑ w : Fin (n + 1), F a.castSucc w *
                ((if k = a.castSucc then MvPolynomial.X w else 0) -
                 (if k = w then MvPolynomial.X a.castSucc else 0)) =
              (∑ b : Fin n, liftLast (F0 a b) *
                ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
                 (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))) +
              Q a * ((if k = a.castSucc then MvPolynomial.X last else 0) -
                (if k = last then MvPolynomial.X a.castSucc else 0)) := by
            intro a
            rw [Fin.sum_univ_castSucc]
            congr 1
            · refine Finset.sum_congr rfl fun b _ => ?_
              have ha : a.castSucc ≠ last := Fin.castSucc_ne_last a
              have hb : b.castSucc ≠ last := Fin.castSucc_ne_last b
              simp [F, ha, hb]
            · have ha : a.castSucc ≠ last := Fin.castSucc_ne_last a
              simp [F, ha, last]
          simp_rw [hsplit, Finset.sum_add_distrib]
        rw [hF_sum]
        have hC_eq : C k = (∑ a : Fin n, ∑ b : Fin n,
            liftLast (F0 a b) *
              ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
               (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))) + R k := by
          dsimp only [R]; abel
        rw [hC_eq]
        congr 1
        by_cases hk : k = last
        · subst hk
          rw [hR_last]
          have hsum_last : ∑ a : Fin n, Q a *
              ((if last = a.castSucc then MvPolynomial.X last else (0 : MvPolynomial (Fin (n + 1)) K)) -
               (if last = last then MvPolynomial.X a.castSucc else 0)) =
              -∑ a : Fin n, MvPolynomial.X a.castSucc * Q a := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hne : last ≠ a.castSucc := (Fin.castSucc_ne_last a).symm
            simp [hne, mul_comm]
          exact hsum_last.symm
        · let i : Fin n := k.castPred hk
          have hki : k = i.castSucc := (Fin.castSucc_castPred k hk).symm
          rw [hki, hQ_eq i]
          symm
          rw [Finset.sum_eq_single i]
          · have hne : i.castSucc ≠ last := Fin.castSucc_ne_last i
            simp [hne, mul_comm]
          · intro a _ ha
            have hne1 : i.castSucc ≠ a.castSucc := fun h => ha (Fin.castSucc_injective n h).symm
            have hne2 : i.castSucc ≠ last := Fin.castSucc_ne_last i
            simp [hne1, hne2]
          · intro h; exact absurd (Finset.mem_univ i) h
end PolySyzygy
section IotaIotaConj
variable {R : Type*} [CommRing R] {m n : ℕ}
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z32 (f : z1 R m) (i j : Fin n) : z0 R m n →ₗ[R] z0 R m n :=
  LinearMap.id + z0.mulALin f ∘ₗ z0.iota i ∘ₗ z0.iota j
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z126 (f : z1 R m) (i j : Fin n) (x : z0 R m n) :
    z32 f i j x = x + z0.mulA f (z0.iota i (z0.iota j x)) := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z130 (i j k : Fin n) (x : z0 R m n) :
    z0.iota i (z0.iota j (z0.iota k x)) =
      z0.iota k (z0.iota i (z0.iota j x)) := by
  have h1 : z0.iota j (z0.iota k x) = -z0.iota k (z0.iota j x) :=
    eq_neg_of_add_eq_zero_left (z0.z139 j k x)
  have h2 : z0.iota i (z0.iota k (z0.iota j x)) =
      -z0.iota k (z0.iota i (z0.iota j x)) :=
    eq_neg_of_add_eq_zero_left (z0.z139 i k (z0.iota j x))
  rw [h1, map_neg, h2, neg_neg]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma iota_iota_sq (i j : Fin n) (x : z0 R m n) :
    z0.iota i (z0.iota j (z0.iota i (z0.iota j x))) = 0 := by
  rw [z130 i j i, z0.iota_self]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z131 (f : z1 R m) (i j : Fin n) (x : z0 R m n) :
    z32 f i j (z32 (-f) i j x) = x := by
  have hneg : ∀ y : z0 R m n, z0.mulA (-f) y = -z0.mulA f y := fun y => by
    have := z0.z79 f (-f) y
    rw [add_neg_cancel, z0.z54] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  simp only [z126, map_add, z0.iota_mulA, hneg, map_neg, iota_iota_sq,
    z0.z25, add_zero, add_neg_cancel_right]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def iotaIotaEquiv (f : z1 R m) (i j : Fin n) : z0 R m n ≃ₗ[R] z0 R m n :=
  LinearEquiv.ofLinearMap (z32 f i j) (z32 (-f) i j)
    (LinearMap.ext fun x => z131 f i j x)
    (LinearMap.ext fun x => by simpa using z131 (-f) i j x)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z188 {p : ℕ} (hp2 : 2 ≤ p) {h : ℤ} {f : z1 R m}
    (hf : f.z14 (p - 2)) (i j : Fin n) {x : z0 R m n} (hx : z0.z6 p h x) :
    z0.z6 p h (z32 f i j x) := by
  rw [z126]
  refine hx.add ?_
  have h1 := ((hx.iota j).iota i).mulA hf
  have heq : h - ((p : ℤ) - 2) - ((p : ℤ) - 2) + 2 * ((p - 2 : ℕ) : ℤ) = h := by
    rw [Nat.cast_sub hp2]; push_cast; ring
  rwa [heq] at h1
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z228 (f : z1 R m) (i j : Fin n)
    (a b : Fin n → z1 R m) (x : z0 R m n) :
    z32 f i j (z60 a b (z32 (-f) i j x)) =
      z60 a (fun k => b k + f * ((if k = i then a j else 0) - (if k = j then a i else 0))) x := by
  have hnegA : ∀ (g : z1 R m) (y : z0 R m n), z0.mulA (-g) y = -z0.mulA g y :=
    fun g y => by
      have := z0.z79 g (-g) y
      rw [add_neg_cancel, z0.z54] at this
      exact eq_neg_of_add_eq_zero_right this.symm
  have hnegR : ∀ (g : z1 R m) (y : z0 R m n), z0.mulA g (-y) = -z0.mulA g y :=
    fun g y => by
      have := z0.z36 g y (-y)
      rw [add_neg_cancel, z0.z25] at this
      exact eq_neg_of_add_eq_zero_right this.symm
  have hiota_fix : ∀ k : Fin n,
      z32 f i j (z0.mulA (b k) (z0.iota k (z32 (-f) i j x))) =
        z0.mulA (b k) (z0.iota k x) := by
    intro k
    have hcomm : ∀ y : z0 R m n,
        z32 f i j (z0.mulA (b k) (z0.iota k y)) =
        z0.mulA (b k) (z0.iota k (z32 f i j y)) := by
      intro y
      simp only [z126, map_add, z0.iota_mulA, z0.z36,
        ← z0.mulA_mul, mul_comm f (b k), z130]
    rw [hcomm, z131]
  have heps_conj : ∀ k : Fin n,
      z32 f i j (z0.mulA (a k) (z0.eps k (z32 (-f) i j x))) =
        z0.mulA (a k) (z0.eps k x) +
        ((if j = k then z0.mulA (f * a k) (z0.iota i x) else 0) -
         (if i = k then z0.mulA (f * a k) (z0.iota j x) else 0)) := by
    intro k
    have hquad : z0.iota i (z0.iota j (z0.eps k (z0.iota i (z0.iota j x)))) = 0 := by
      have h1 := z0.z202 i j k (z0.iota i (z0.iota j x))
      rw [iota_iota_sq, map_zero, sub_zero] at h1
      rw [h1]
      have hi0 : z0.iota i (z0.iota i (z0.iota j x)) = 0 := z0.iota_self i _
      have hj0 : z0.iota j (z0.iota i (z0.iota j x)) = 0 := by
        rw [← z130 i j j, z0.iota_self, map_zero]
      split_ifs <;> simp [hi0, hj0]
    simp only [z126, map_add, z0.eps_mulA, z0.iota_mulA, hnegA, map_neg,
      hnegR, z0.z36, ← z0.mulA_mul, hquad, z0.z25, add_zero]
    have hcomm_eq :
        z0.mulA (a k) (z0.eps k x) +
        z0.mulA (f * a k) (z0.iota i (z0.iota j (z0.eps k x))) +
        -(z0.mulA (a k * f) (z0.eps k (z0.iota i (z0.iota j x)))) =
        z0.mulA (a k) (z0.eps k x) +
        z0.mulA (f * a k) (z0.iota i (z0.iota j (z0.eps k x)) -
          z0.eps k (z0.iota i (z0.iota j x))) := by
      rw [mul_comm (a k) f, sub_eq_add_neg, z0.z36, hnegR]; abel
    rw [hcomm_eq, z0.z202, sub_eq_add_neg, z0.z36, hnegR, ← sub_eq_add_neg]
    congr 1
    congr 1
    · split_ifs <;> simp [z0.z25]
    · split_ifs <;> simp [z0.z25]
  rw [z84, z84, map_sum]
  have hL : ∑ k : Fin n, z32 f i j (z0.mulA (a k) (z0.eps k (z32 (-f) i j x)) +
      z0.mulA (b k) (z0.iota k (z32 (-f) i j x))) =
      (∑ k : Fin n, (z0.mulA (a k) (z0.eps k x) + z0.mulA (b k) (z0.iota k x))) +
      (z0.mulA (f * a j) (z0.iota i x) - z0.mulA (f * a i) (z0.iota j x)) := by
    have hterm : ∀ k : Fin n,
        z32 f i j (z0.mulA (a k) (z0.eps k (z32 (-f) i j x)) +
          z0.mulA (b k) (z0.iota k (z32 (-f) i j x))) =
        (z0.mulA (a k) (z0.eps k x) + z0.mulA (b k) (z0.iota k x)) +
        ((if j = k then z0.mulA (f * a k) (z0.iota i x) else 0) -
         (if i = k then z0.mulA (f * a k) (z0.iota j x) else 0)) := by
      intro k
      rw [map_add, heps_conj k, hiota_fix k]; abel
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hR : ∑ k : Fin n, (z0.mulA (a k) (z0.eps k x) +
      z0.mulA (b k + f * ((if k = i then a j else 0) - (if k = j then a i else 0))) (z0.iota k x)) =
      (∑ k : Fin n, (z0.mulA (a k) (z0.eps k x) + z0.mulA (b k) (z0.iota k x))) +
      (z0.mulA (f * a j) (z0.iota i x) - z0.mulA (f * a i) (z0.iota j x)) := by
    have hterm : ∀ k : Fin n,
        z0.mulA (a k) (z0.eps k x) +
          z0.mulA (b k + f * ((if k = i then a j else 0) - (if k = j then a i else 0))) (z0.iota k x) =
        (z0.mulA (a k) (z0.eps k x) + z0.mulA (b k) (z0.iota k x)) +
        ((if k = i then z0.mulA (f * a j) (z0.iota i x) else 0) -
         (if k = j then z0.mulA (f * a i) (z0.iota j x) else 0)) := by
      intro k
      rw [mul_sub, z0.z79, sub_eq_add_neg, z0.z79, hnegA, ← sub_eq_add_neg]
      have h1 : z0.mulA (f * if k = i then a j else 0) (z0.iota k x) =
          if k = i then z0.mulA (f * a j) (z0.iota i x) else 0 := by
        split_ifs with hki
        · subst hki; rfl
        · rw [mul_zero, z0.z54]
      have h2 : z0.mulA (f * if k = j then a i else 0) (z0.iota k x) =
          if k = j then z0.mulA (f * a i) (z0.iota j x) else 0 := by
        split_ifs with hkj
        · subst hkj; rfl
        · rw [mul_zero, z0.z54]
      rw [h1, h2]; abel
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [hL, hR]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z123 {p : ℕ} (hp2 : 2 ≤ p)
    (a b : Fin n → z1 R m) (f : Fin n → Fin n → z1 R m)
    (hf : ∀ i j, (f i j).z14 (p - 2)) :
    ∀ (L : List (Fin n × Fin n)),
      ∃ (e : z0 R m n ≃ₗ[R] z0 R m n),
        (∀ h x, z0.z6 p h x → z0.z6 p h (e x)) ∧
        (∀ h y, z0.z6 p h y → z0.z6 p h (e.symm y)) ∧
        (∀ x, e (z60 a b (e.symm x)) =
          z60 a (fun k => b k + (L.map fun q =>
            f q.1 q.2 * ((if k = q.1 then a q.2 else 0) - (if k = q.2 then a q.1 else 0))).sum) x)
  | [] => ⟨LinearEquiv.refl R _, fun _ _ hx => hx, fun _ _ hy => hy, fun x => by simp⟩
  | q :: L => by
      obtain ⟨eL, hLwt, hLinv, hLconj⟩ := z123 hp2 a b f hf L
      let eq := iotaIotaEquiv (f q.1 q.2) q.1 q.2
      refine ⟨eL.trans eq,
        fun h x hx => z188 hp2 (hf q.1 q.2) q.1 q.2 (hLwt h x hx),
        fun h y hy => hLinv h _ (z188 hp2 (hf q.1 q.2).neg q.1 q.2 hy),
        fun x => ?_⟩
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
      rw [hLconj]
      change z32 (f q.1 q.2) q.1 q.2 (z60 a _ (z32 (-f q.1 q.2) q.1 q.2 x)) = _
      rw [z228]
      have harg : (fun k => b k + (L.map fun q' =>
            f q'.1 q'.2 * ((if k = q'.1 then a q'.2 else 0) - (if k = q'.2 then a q'.1 else 0))).sum +
            f q.1 q.2 * ((if k = q.1 then a q.2 else 0) - (if k = q.2 then a q.1 else 0))) =
          (fun k => b k + ((q :: L).map fun q' =>
            f q'.1 q'.2 * ((if k = q'.1 then a q'.2 else 0) - (if k = q'.2 then a q'.1 else 0))).sum) := by
        funext k; apply z1.ext; intro S
        simp only [List.map_cons, List.sum_cons, z1.add_coeff]
        ring
      rw [harg]
end IotaIotaConj
section Kunneth
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def bSign {K : Type*} [Ring K] (b : Bool) : K :=
  if b then -1 else 1
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma bSign_mul_self {K : Type*} [Ring K] (b : Bool) : (bSign b : K) * bSign b = 1 := by
  cases b <;> simp [bSign]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
structure z22 (K : Type*) [Field K] (p : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  wt : ι → ℤ
  par : ι → Bool
  d : (ι → K) →ₗ[K] (ι → K)
  d_sq : ∀ x, d (d x) = 0
  d_shift : ∀ (h : ℤ) (b : Bool) (x : ι → K),
    (∀ i, wt i ≠ h ∨ par i ≠ b → x i = 0) →
    (∀ i, wt i ≠ h + (p : ℤ) ∨ par i ≠ !b → d x i = 0)
namespace z22
variable {K : Type*} [Field K] {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def Vanishes (C : z22 K p ι) (h : ℤ) : Prop :=
  ∀ x : ι → K,
    (∀ i, C.wt i ≠ h → x i = 0) →
    C.d x = 0 →
    ∃ y : ι → K, (∀ i, C.wt i ≠ h - (p : ℤ) → y i = 0) ∧ C.d y = x
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def VSub (C : z22 K p ι) (h : ℤ) (b : Bool) : Submodule K (ι → K) :=
  { add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
    carrier := {x | ∀ i, C.wt i ≠ h ∨ C.par i ≠ b → x i = 0}
    zero_mem' _ _ := rfl
    smul_mem' r _ ha i hi := by simp [ha i hi] }
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def projHB (C : z22 K p ι) (h : ℤ) (b : Bool) : (ι → K) →ₗ[K] (ι → K) where
  toFun x i := if C.wt i = h ∧ C.par i = b then x i else 0
  map_add' x y := by ext i; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z67 (C : z22 K p ι) (h : ℤ) (b : Bool) (x : ι → K) :
    C.projHB h b x ∈ C.VSub h b := by
  intro i hi
  change (if C.wt i = h ∧ C.par i = b then x i else 0) = 0
  have hnot : ¬(C.wt i = h ∧ C.par i = b) := by rcases hi with h1 | h2 <;> tauto
  rw [if_neg hnot]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z119 (C : z22 K p ι) {h : ℤ} {b : Bool} {x : ι → K}
    (hx : x ∈ C.VSub h b) : C.projHB h b x = x := by
  ext i
  change (if C.wt i = h ∧ C.par i = b then x i else 0) = x i
  by_cases hc : C.wt i = h ∧ C.par i = b
  · rw [if_pos hc]
  · rw [if_neg hc]
    have hor : C.wt i ≠ h ∨ C.par i ≠ b := by
      by_cases h1 : C.wt i = h
      · exact Or.inr fun h2 => hc ⟨h1, h2⟩
      · exact Or.inl h1
    exact (hx i hor).symm
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z115 (C : z22 K p ι) {h h' : ℤ} {b b' : Bool}
    (hne : (h, b) ≠ (h', b')) {x : ι → K} (hx : x ∈ C.VSub h b) :
    C.projHB h' b' x = 0 := by
  ext i
  change (if C.wt i = h' ∧ C.par i = b' then x i else 0) = 0
  split_ifs with hc
  · apply hx i
    by_contra hor
    push_neg at hor
    exact hne (Prod.ext (hor.1.symm.trans hc.1) (hor.2.symm.trans hc.2))
  · rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z142 (C : z22 K p ι) :
    ∃ (s π : (ι → K) →ₗ[K] (ι → K)),
      (∀ x, C.d (s x) + s (C.d x) = x - π x) ∧
      (∀ x, C.d (π x) = 0) ∧
      (∀ x, π (C.d x) = 0) ∧
      (∀ h b x, x ∈ C.VSub h b → π x ∈ C.VSub h b) ∧
      (∀ h b x, x ∈ C.VSub h b → s x ∈ C.VSub (h - (p : ℤ)) (!b)) ∧
      (∀ h, C.Vanishes h → ∀ b x, x ∈ C.VSub h b → π x = 0) := by
  let Z : ℤ → Bool → Submodule K (ι → K) := fun h b => C.VSub h b ⊓ LinearMap.ker C.d
  let B : ℤ → Bool → Submodule K (ι → K) := fun h b => Submodule.map C.d (C.VSub (h - (p : ℤ)) (!b))
  have hBZ : ∀ h b, B h b ≤ Z h b := by
    rintro h b _ ⟨y, hy, rfl⟩
    refine ⟨?_, C.d_sq y⟩
    have h1 := C.d_shift (h - (p : ℤ)) (!b) y hy
    have heq1 : h - (p : ℤ) + (p : ℤ) = h := sub_add_cancel h (p : ℤ)
    have heq2 : (!(!b)) = b := Bool.not_not b
    intro i hi
    apply h1 i
    rwa [heq1, heq2]
  have hex_H : ∀ h b, ∃ H0 : Submodule K (Z h b),
      IsCompl ((B h b).comap (Z h b).subtype) H0 :=
    fun h b => Submodule.exists_isCompl _
  let H0 : ∀ h b, Submodule K (Z h b) := fun h b => Classical.choose (hex_H h b)
  have hH0 : ∀ h b, IsCompl ((B h b).comap (Z h b).subtype) (H0 h b) :=
    fun h b => Classical.choose_spec (hex_H h b)
  have hex_C : ∀ h b, ∃ C0 : Submodule K (C.VSub h b),
      IsCompl ((Z h b).comap (C.VSub h b).subtype) C0 :=
    fun h b => Submodule.exists_isCompl _
  let C0 : ∀ h b, Submodule K (C.VSub h b) := fun h b => Classical.choose (hex_C h b)
  have hC0 : ∀ h b, IsCompl ((Z h b).comap (C.VSub h b).subtype) (C0 h b) :=
    fun h b => Classical.choose_spec (hex_C h b)
  let Csub : ℤ → Bool → Submodule K (ι → K) := fun h b => Submodule.map (C.VSub h b).subtype (C0 h b)
  have hd_Csub_mem : ∀ h b (c : Csub (h - (p : ℤ)) (!b)), C.d c.1 ∈ B h b := by
    rintro h b ⟨_, ⟨u, _, rfl⟩⟩
    exact ⟨u.1, u.2, rfl⟩
  let dRes : ∀ h b, Csub (h - (p : ℤ)) (!b) →ₗ[K] B h b := fun h b =>
    { toFun := fun c => ⟨C.d c.1, hd_Csub_mem h b c⟩
      map_add' := fun x y => Subtype.ext (map_add C.d x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul C.d r x.1) }
  have hdRes_inj : ∀ h b, Function.Injective (dRes h b) := by
    intro h b ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hd0 : C.d (x - y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
    have hsubC : x - y ∈ Csub (h - (p : ℤ)) (!b) := (Csub (h - (p : ℤ)) (!b)).sub_mem hx hy
    rcases hsubC with ⟨u, huC, hu_eq⟩
    have huZ : u ∈ (Z (h - (p : ℤ)) (!b)).comap (C.VSub (h - (p : ℤ)) (!b)).subtype :=
      ⟨u.2, by simpa [hu_eq] using hd0⟩
    have hu0 : u = 0 := by
      have hmem : u ∈ (Z (h - (p : ℤ)) (!b)).comap (C.VSub (h - (p : ℤ)) (!b)).subtype ⊓
          C0 (h - (p : ℤ)) (!b) := ⟨huZ, huC⟩
      rw [(hC0 (h - (p : ℤ)) (!b)).inf_eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    have hxy0 : x - y = 0 := by rw [← hu_eq, hu0]; rfl
    exact Subtype.ext (sub_eq_zero.mp hxy0)
  have hdRes_surj : ∀ h b, Function.Surjective (dRes h b) := by
    intro h b ⟨z, ⟨y, hyV, hy_eq⟩⟩
    let yv : C.VSub (h - (p : ℤ)) (!b) := ⟨y, hyV⟩
    let yZ := ((Z (h - (p : ℤ)) (!b)).comap (C.VSub (h - (p : ℤ)) (!b)).subtype).projection
      (C0 (h - (p : ℤ)) (!b)) (hC0 (h - (p : ℤ)) (!b)) yv
    let yC := (C0 (h - (p : ℤ)) (!b)).projection
      ((Z (h - (p : ℤ)) (!b)).comap (C.VSub (h - (p : ℤ)) (!b)).subtype)
      (hC0 (h - (p : ℤ)) (!b)).symm yv
    have hsum : yZ + yC = yv :=
      Submodule.projection_add_projection_eq_self (hC0 (h - (p : ℤ)) (!b)) yv
    have hyZ_ker : C.d yZ.1 = 0 := by
      have hmem := Submodule.projection_apply_mem (hC0 (h - (p : ℤ)) (!b)) yv
      exact hmem.2
    have hyC_mem : yC.1 ∈ Csub (h - (p : ℤ)) (!b) :=
      ⟨yC, Submodule.projection_apply_mem (hC0 (h - (p : ℤ)) (!b)).symm yv, rfl⟩
    refine ⟨⟨yC.1, hyC_mem⟩, Subtype.ext ?_⟩
    have hy_split : yZ.1 + yC.1 = y := congrArg Subtype.val hsum
    have := congrArg C.d hy_split
    rw [map_add, hyZ_ker, zero_add] at this
    exact this.trans hy_eq
  let dEquiv : ∀ h b, Csub (h - (p : ℤ)) (!b) ≃ₗ[K] B h b :=
    fun h b => LinearEquiv.ofBijective (dRes h b) ⟨hdRes_inj h b, hdRes_surj h b⟩
  let pV : ∀ h b, (ι → K) →ₗ[K] C.VSub h b := fun h b =>
    { toFun := fun x => ⟨C.projHB h b x, C.z67 h b x⟩
      map_add' := fun x y => Subtype.ext (map_add (C.projHB h b) x y)
      map_smul' := fun r x => Subtype.ext (map_smul (C.projHB h b) r x) }
  let toZ : ∀ h b, ((Z h b).comap (C.VSub h b).subtype) →ₗ[K] Z h b := fun h b =>
    { toFun := fun u => ⟨u.1.1, u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let toB : ∀ h b, ((B h b).comap (Z h b).subtype) →ₗ[K] B h b := fun h b =>
    { toFun := fun u => ⟨u.1.1, u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let projZ : ∀ h b, C.VSub h b →ₗ[K] Z h b := fun h b =>
    (toZ h b) ∘ₗ ((Z h b).comap (C.VSub h b).subtype).projectionOnto (C0 h b) (hC0 h b)
  let projH_val : ∀ h b, Z h b →ₗ[K] (ι → K) := fun h b =>
    (Z h b).subtype ∘ₗ (H0 h b).subtype ∘ₗ
      (H0 h b).projectionOnto ((B h b).comap (Z h b).subtype) (hH0 h b).symm
  let projB_val : ∀ h b, Z h b →ₗ[K] B h b := fun h b =>
    (toB h b) ∘ₗ ((B h b).comap (Z h b).subtype).projectionOnto (H0 h b) (hH0 h b)
  let π_hb : ∀ h b, (ι → K) →ₗ[K] (ι → K) := fun h b =>
    (projH_val h b) ∘ₗ (projZ h b) ∘ₗ (pV h b)
  let s_hb : ∀ h b, (ι → K) →ₗ[K] (ι → K) := fun h b =>
    (Csub (h - (p : ℤ)) (!b)).subtype ∘ₗ (dEquiv h b).symm.toLinearMap ∘ₗ
      (projB_val h b) ∘ₗ (projZ h b) ∘ₗ (pV h b)
  let Shb : Finset (ℤ × Bool) := Finset.univ.image (fun i : ι => (C.wt i, C.par i))
  let π : (ι → K) →ₗ[K] (ι → K) := ∑ hb ∈ Shb, π_hb hb.1 hb.2
  let s : (ι → K) →ₗ[K] (ι → K) := ∑ hb ∈ Shb, s_hb hb.1 hb.2
  have hπ_hb_mem : ∀ h b x, π_hb h b x ∈ C.VSub h b := fun h b x =>
    ((H0 h b).projectionOnto _ (hH0 h b).symm (projZ h b (pV h b x))).1.2.1
  have hπ_hb_ker : ∀ h b x, C.d (π_hb h b x) = 0 := fun h b x =>
    ((H0 h b).projectionOnto _ (hH0 h b).symm (projZ h b (pV h b x))).1.2.2
  have hs_hb_Csub : ∀ h b x, s_hb h b x ∈ Csub (h - (p : ℤ)) (!b) :=
    fun h b x => ((dEquiv h b).symm (projB_val h b (projZ h b (pV h b x)))).2
  have hs_hb_VSub : ∀ h b x, s_hb h b x ∈ C.VSub (h - (p : ℤ)) (!b) := fun h b x => by
    rcases hs_hb_Csub h b x with ⟨u, _, hu⟩
    exact hu ▸ u.2
  have hπ_hb_zero_of_ne : ∀ {h h' : ℤ} {b b' : Bool} (hne : (h, b) ≠ (h', b'))
      {x : ι → K}, x ∈ C.VSub h b → π_hb h' b' x = 0 := by
    intro h h' b b' hne x hx
    have hp0 : pV h' b' x = 0 := Subtype.ext (C.z115 hne hx)
    simp [π_hb, hp0]
  have hs_hb_zero_of_ne : ∀ {h h' : ℤ} {b b' : Bool} (hne : (h, b) ≠ (h', b'))
      {x : ι → K}, x ∈ C.VSub h b → s_hb h' b' x = 0 := by
    intro h h' b b' hne x hx
    have hp0 : pV h' b' x = 0 := Subtype.ext (C.z115 hne hx)
    change (((dEquiv h' b').symm (projB_val h' b' (projZ h' b' (pV h' b' x))) : Csub (h' - (p : ℤ)) (!b')) : ι → K) = 0
    rw [hp0, map_zero, map_zero, LinearEquiv.map_zero, Submodule.coe_zero]
  have hmem_Shb : ∀ {h : ℤ} {b : Bool} {x : ι → K}, x ∈ C.VSub h b → x ≠ 0 → (h, b) ∈ Shb := by
    intro h b x hx hxne
    have hex : ∃ i : ι, x i ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hxne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hwt : C.wt i = h := by
      by_contra hne; exact hi (hx i (Or.inl hne))
    have hpar : C.par i = b := by
      by_contra hne; exact hi (hx i (Or.inr hne))
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Prod.ext hwt hpar⟩
  have hπ_apply_V : ∀ {h : ℤ} {b : Bool} {x : ι → K}, x ∈ C.VSub h b → π x = π_hb h b x := by
    intro h b x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hmem := hmem_Shb hx hx0
      rw [LinearMap.sum_apply, Finset.sum_eq_single (h, b)]
      · intro hb _ hne; exact hπ_hb_zero_of_ne hne.symm hx
      · intro hnot; exact absurd hmem hnot
  have hs_apply_V : ∀ {h : ℤ} {b : Bool} {x : ι → K}, x ∈ C.VSub h b → s x = s_hb h b x := by
    intro h b x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hmem := hmem_Shb hx hx0
      rw [LinearMap.sum_apply, Finset.sum_eq_single (h, b)]
      · intro hb _ hne; exact hs_hb_zero_of_ne hne.symm hx
      · intro hnot; exact absurd hmem hnot
  have hsum_proj : ∀ x : ι → K, ∑ hb ∈ Shb, C.projHB hb.1 hb.2 x = x := by
    intro x
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single (C.wt i, C.par i)]
    · change (if C.wt i = C.wt i ∧ C.par i = C.par i then x i else 0) = x i
      simp
    · intro hb _ hne
      change (if C.wt i = hb.1 ∧ C.par i = hb.2 then x i else 0) = 0
      have hnot : ¬(C.wt i = hb.1 ∧ C.par i = hb.2) := fun hc =>
        hne (Prod.ext hc.1.symm hc.2.symm)
      rw [if_neg hnot]
    · intro hnot
      exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hnot
  have hhom_V : ∀ h b (x : ι → K), x ∈ C.VSub h b → C.d (s x) + s (C.d x) = x - π x := by
    intro h b x hx
    rw [hs_apply_V hx, hπ_apply_V hx]
    let xv : C.VSub h b := ⟨x, hx⟩
    have hpx : pV h b x = xv := Subtype.ext (C.z119 hx)
    let xZ := projZ h b xv
    let xC_sub := (C0 h b).projectionOnto ((Z h b).comap (C.VSub h b).subtype) (hC0 h b).symm xv
    have hsplit1 : xZ.1 + xC_sub.1.1 = x := by
      have h1 := Submodule.projection_add_projection_eq_self (hC0 h b) xv
      exact congrArg Subtype.val h1
    let xB := projB_val h b xZ
    let xH := projH_val h b xZ
    have hsplit2 : xB.1 + xH = xZ.1 := by
      have h2 := Submodule.projection_add_projection_eq_self (hH0 h b) xZ
      exact congrArg Subtype.val h2
    have hπ_eq : π_hb h b x = xH := by simp [π_hb, hpx, xZ, xH]
    have hds_eq : C.d (s_hb h b x) = xB.1 := by
      have h1 : dRes h b ((dEquiv h b).symm xB) = xB := (dEquiv h b).apply_symm_apply xB
      have h2 := congrArg Subtype.val h1
      simpa [s_hb, hpx, xZ, xB, dRes] using h2
    have hsd_eq : s (C.d x) = xC_sub.1.1 := by
      have hdx_V : C.d x ∈ C.VSub (h + (p : ℤ)) (!b) := C.d_shift h b x hx
      rw [hs_apply_V hdx_V]
      have hdx_eq : C.d x = C.d xC_sub.1.1 := by
        rw [← hsplit1, map_add, xZ.2.2, zero_add]
      have hdx_B : C.d x ∈ B (h + (p : ℤ)) (!b) := by
        refine ⟨x, ?_, rfl⟩
        have heq1 : h + (p : ℤ) - (p : ℤ) = h := add_sub_cancel_right h (p : ℤ)
        have heq2 : (!(!b)) = b := Bool.not_not b
        rw [heq1, heq2]; exact hx
      have hdx_Z : C.d x ∈ Z (h + (p : ℤ)) (!b) := hBZ (h + (p : ℤ)) (!b) hdx_B
      let y := s_hb (h + (p : ℤ)) (!b) (C.d x)
      have hy_Csub : y ∈ Csub h b := by
        have h1 := hs_hb_Csub (h + (p : ℤ)) (!b) (C.d x)
        have heq1 : h + (p : ℤ) - (p : ℤ) = h := add_sub_cancel_right h (p : ℤ)
        have heq2 : (!(!b)) = b := Bool.not_not b
        rw [heq1, heq2] at h1; exact h1
      have hdy_eq : C.d y = C.d x := by
        have hp_dx : pV (h + (p : ℤ)) (!b) (C.d x) = ⟨C.d x, hdx_V⟩ :=
          Subtype.ext (C.z119 hdx_V)
        have hz_dx : projZ (h + (p : ℤ)) (!b) ⟨C.d x, hdx_V⟩ = ⟨C.d x, hdx_Z⟩ := by
          apply Subtype.ext
          change ((((Z (h + (p : ℤ)) (!b)).comap (C.VSub (h + (p : ℤ)) (!b)).subtype).projectionOnto
            (C0 (h + (p : ℤ)) (!b)) (hC0 (h + (p : ℤ)) (!b)) ⟨C.d x, hdx_V⟩).1 : ι → K) = C.d x
          rw [Submodule.projectionOnto_apply_of_mem_left (hC0 (h + (p : ℤ)) (!b)) hdx_Z]
        have hb_dx : projB_val (h + (p : ℤ)) (!b) ⟨C.d x, hdx_Z⟩ = ⟨C.d x, hdx_B⟩ := by
          apply Subtype.ext
          change ((((B (h + (p : ℤ)) (!b)).comap (Z (h + (p : ℤ)) (!b)).subtype).projectionOnto
            (H0 (h + (p : ℤ)) (!b)) (hH0 (h + (p : ℤ)) (!b)) ⟨C.d x, hdx_Z⟩).1 : ι → K) = C.d x
          rw [Submodule.projectionOnto_apply_of_mem_left (hH0 (h + (p : ℤ)) (!b)) hdx_B]
        have h1 : dRes (h + (p : ℤ)) (!b) ((dEquiv (h + (p : ℤ)) (!b)).symm ⟨C.d x, hdx_B⟩) =
            ⟨C.d x, hdx_B⟩ := (dEquiv (h + (p : ℤ)) (!b)).apply_symm_apply _
        have h2 := congrArg Subtype.val h1
        simpa [y, s_hb, hp_dx, hz_dx, hb_dx, dRes] using h2
      have hdiff_C : y - xC_sub.1.1 ∈ Csub h b :=
        (Csub h b).sub_mem hy_Csub ⟨xC_sub.1, xC_sub.2, rfl⟩
      have hdiff_ker : C.d (y - xC_sub.1.1) = 0 := by
        rw [map_sub, hdy_eq, hdx_eq, sub_self]
      rcases hdiff_C with ⟨u, huC, hu_eq⟩
      have huZ : u ∈ (Z h b).comap (C.VSub h b).subtype := ⟨u.2, by simpa [hu_eq] using hdiff_ker⟩
      have hu0 : u = 0 := by
        have hmem : u ∈ (Z h b).comap (C.VSub h b).subtype ⊓ C0 h b := ⟨huZ, huC⟩
        rw [(hC0 h b).inf_eq_bot, Submodule.mem_bot] at hmem
        exact hmem
      have h0 : y - xC_sub.1.1 = 0 := by rw [← hu_eq, hu0]; rfl
      exact sub_eq_zero.mp h0
    rw [hπ_eq, hds_eq, hsd_eq, ← hsplit1, ← hsplit2]
    abel
  refine ⟨s, π, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    conv_lhs => rw [← hsum_proj x]
    conv_rhs => rw [← hsum_proj x]
    simp only [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun hb _ => hhom_V hb.1 hb.2 _ (C.z67 hb.1 hb.2 x)
  · intro x
    rw [LinearMap.sum_apply, map_sum]
    exact Finset.sum_eq_zero fun hb _ => hπ_hb_ker hb.1 hb.2 x
  · intro x
    conv_lhs => rw [← hsum_proj x]
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun hb _ => ?_
    have hV := C.z67 hb.1 hb.2 x
    have hdxV := C.d_shift hb.1 hb.2 _ hV
    rw [hπ_apply_V hdxV]
    have hdxB : C.d (C.projHB hb.1 hb.2 x) ∈ B (hb.1 + (p : ℤ)) (!hb.2) := by
      refine ⟨C.projHB hb.1 hb.2 x, ?_, rfl⟩
      have heq1 : hb.1 + (p : ℤ) - (p : ℤ) = hb.1 := add_sub_cancel_right hb.1 (p : ℤ)
      have heq2 : (!(!hb.2)) = hb.2 := Bool.not_not hb.2
      rw [heq1, heq2]; exact hV
    have hdxZ : C.d (C.projHB hb.1 hb.2 x) ∈ Z (hb.1 + (p : ℤ)) (!hb.2) := hBZ _ _ hdxB
    have hp_dx : pV (hb.1 + (p : ℤ)) (!hb.2) (C.d (C.projHB hb.1 hb.2 x)) = ⟨_, hdxV⟩ :=
      Subtype.ext (C.z119 hdxV)
    have hz_dx : projZ (hb.1 + (p : ℤ)) (!hb.2) ⟨_, hdxV⟩ = ⟨_, hdxZ⟩ := by
      apply Subtype.ext
      change ((((Z _ _).comap (C.VSub _ _).subtype).projectionOnto (C0 _ _) (hC0 _ _) ⟨_, hdxV⟩).1 : ι → K) = _
      rw [Submodule.projectionOnto_apply_of_mem_left (hC0 _ _) hdxZ]
    have hh_dx : (H0 (hb.1 + (p : ℤ)) (!hb.2)).projectionOnto
        ((B (hb.1 + (p : ℤ)) (!hb.2)).comap (Z (hb.1 + (p : ℤ)) (!hb.2)).subtype)
        (hH0 (hb.1 + (p : ℤ)) (!hb.2)).symm ⟨_, hdxZ⟩ = 0 :=
      Submodule.projectionOnto_apply_of_mem_right (hH0 _ _).symm hdxB
    simp [π_hb, projH_val, hp_dx, hz_dx, hh_dx]
  · intro h b x hx
    rw [hπ_apply_V hx]
    exact hπ_hb_mem h b x
  · intro h b x hx
    rw [hs_apply_V hx]
    exact hs_hb_VSub h b x
  · intro h hvan b x hx
    rw [hπ_apply_V hx]
    have hBZ_eq : (B h b).comap (Z h b).subtype = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz_wt : ∀ i, C.wt i ≠ h → z.1 i = 0 := fun i hi => z.2.1 i (Or.inl hi)
      obtain ⟨y, hy_wt, hy_eq⟩ := hvan z.1 hz_wt z.2.2
      let y1 := C.projHB (h - (p : ℤ)) (!b) y
      let y2 := C.projHB (h - (p : ℤ)) b y
      have hy_sum : y = y1 + y2 := by
        ext i
        change y i = (if C.wt i = h - (p : ℤ) ∧ C.par i = !b then y i else 0) +
          (if C.wt i = h - (p : ℤ) ∧ C.par i = b then y i else 0)
        by_cases hwi : C.wt i = h - (p : ℤ)
        · cases hpi : C.par i <;> cases b <;> simp [hwi]
        · simp [hwi, hy_wt i hwi]
      have hdy1_V : C.d y1 ∈ C.VSub h b := by
        have h1 := C.d_shift (h - (p : ℤ)) (!b) y1 (C.z67 _ _ y)
        have heq1 : h - (p : ℤ) + (p : ℤ) = h := sub_add_cancel h (p : ℤ)
        have heq2 : (!(!b)) = b := Bool.not_not b
        intro i hi; apply h1 i; rwa [heq1, heq2]
      have hdy2_V : C.d y2 ∈ C.VSub h (!b) := by
        have h1 := C.d_shift (h - (p : ℤ)) b y2 (C.z67 _ _ y)
        have heq1 : h - (p : ℤ) + (p : ℤ) = h := sub_add_cancel h (p : ℤ)
        intro i hi; apply h1 i; rwa [heq1]
      have hdy1_eq : C.d y1 = z.1 := by
        have h1 : C.d y1 + C.d y2 = z.1 := by rw [← map_add, ← hy_sum, hy_eq]
        have h2 := congrArg (C.projHB h b) h1
        have hne : (h, !b) ≠ (h, b) := by
          intro heq
          have hb := congrArg Prod.snd heq
          cases b <;> simp at hb
        rw [map_add, C.z119 hdy1_V, C.z115 hne hdy2_V,
            C.z119 z.2.1, add_zero] at h2
        exact h2
      exact ⟨y1, C.z67 _ _ y, hdy1_eq⟩
    have hH_bot : H0 h b = ⊥ := by
      have hinf := (hH0 h b).inf_eq_bot
      rw [hBZ_eq, top_inf_eq] at hinf
      exact hinf
    let u : Z h b := ((H0 h b).projectionOnto ((B h b).comap (Z h b).subtype) (hH0 h b).symm
        (projZ h b (pV h b x))).1
    have hu_mem : u ∈ H0 h b := Subtype.prop _
    rw [hH_bot, Submodule.mem_bot] at hu_mem
    change (u : ι → K) = 0
    rw [hu_mem]; rfl
end z22
section TensorComp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def mapLeft {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (f : (ι₁ → K) →ₗ[K] (ι₁ → K)) : (ι₁ × ι₂ → K) →ₗ[K] (ι₁ × ι₂ → K) where
  toFun x q := f (fun i => x (i, q.2)) q.1
  map_add' x y := by ext ⟨i, j⟩; exact congrFun (map_add f _ _) i
  map_smul' r x := by ext ⟨i, j⟩; exact congrFun (map_smul f r _) i
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def mapRight {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (g : (ι₂ → K) →ₗ[K] (ι₂ → K)) : (ι₁ × ι₂ → K) →ₗ[K] (ι₁ × ι₂ → K) where
  toFun x q := g (fun j => x (q.1, j)) q.2
  map_add' x y := by ext ⟨i, j⟩; exact congrFun (map_add g _ _) j
  map_smul' r x := by ext ⟨i, j⟩; exact congrFun (map_smul g r _) j
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def signLeft {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (par₁ : ι₁ → Bool) : (ι₁ × ι₂ → K) →ₗ[K] (ι₁ × ι₂ → K) where
  toFun x q := (bSign (par₁ q.1) : K) * x q
  map_add' x y := by ext ⟨i, j⟩; simp [mul_add]
  map_smul' r x := by ext ⟨i, j⟩; simp [mul_left_comm]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma mapLeft_comp {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (f₁ f₂ : (ι₁ → K) →ₗ[K] (ι₁ → K)) (x : ι₁ × ι₂ → K) :
    mapLeft f₁ (mapLeft f₂ x) = mapLeft (f₁ ∘ₗ f₂) x := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z290 {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (g₁ g₂ : (ι₂ → K) →ₗ[K] (ι₂ → K)) (x : ι₁ × ι₂ → K) :
    mapRight g₁ (mapRight g₂ x) = mapRight (g₁ ∘ₗ g₂) x := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z82 {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    [Fintype ι₂] [DecidableEq ι₂]
    (f : (ι₁ → K) →ₗ[K] (ι₁ → K))
    (g : (ι₂ → K) →ₗ[K] (ι₂ → K)) (x : ι₁ × ι₂ → K) :
    mapLeft f (mapRight g x) = mapRight g (mapLeft f x) := by
  have hg : ∀ (y : ι₂ → K) (j : ι₂),
      g y j = ∑ j' : ι₂, y j' * g (fun k => if k = j' then 1 else 0) j := by
    intro y j
    have hy : y = ∑ j' : ι₂, y j' • (fun k : ι₂ => if k = j' then (1 : K) else 0) := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j' _ hj'; simp [Ne.symm hj']
      · intro h; exact absurd (Finset.mem_univ k) h
    conv_lhs => rw [hy]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j' _ => by simp
  ext ⟨i, j⟩
  change f (fun i' => g (fun j' => x (i', j')) j) i = g (fun j' => f (fun i' => x (i', j')) i) j
  rw [hg (fun j' => f (fun i' => x (i', j')) i) j]
  have hfun : (fun i' => g (fun j' => x (i', j')) j) =
      ∑ j' : ι₂, g (fun k => if k = j' then 1 else 0) j • (fun i' => x (i', j')) := by
    ext i'
    rw [hg (fun j' => x (i', j')) j, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j' _ => by simp [mul_comm]
  rw [hfun, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j' _ => by simp [mul_comm]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z274 {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (par₁ : ι₁ → Bool) (x : ι₁ × ι₂ → K) :
    signLeft par₁ (signLeft par₁ x) = x := by
  ext ⟨i, j⟩
  change (bSign (par₁ i) : K) * ((bSign (par₁ i) : K) * x (i, j)) = x (i, j)
  rw [← mul_assoc, bSign_mul_self, one_mul]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z103 {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (par₁ : ι₁ → Bool) (g : (ι₂ → K) →ₗ[K] (ι₂ → K))
    (x : ι₁ × ι₂ → K) :
    signLeft par₁ (mapRight g x) = mapRight g (signLeft par₁ x) := by
  ext ⟨i, j⟩
  change (bSign (par₁ i) : K) * g (fun j' => x (i, j')) j =
    g (fun j' => (bSign (par₁ i) : K) * x (i, j')) j
  have h1 : (fun j' => (bSign (par₁ i) : K) * x (i, j')) = (bSign (par₁ i) : K) • (fun j' => x (i, j')) := rfl
  rw [h1, map_smul]; rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z86 {K : Type*} [Field K] {p : ℕ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (C₁ : z22 K p ι₁) (f : (ι₁ → K) →ₗ[K] (ι₁ → K))
    (hf : ∀ b (y : ι₁ → K), (∀ i, C₁.par i ≠ b → y i = 0) → (∀ i, C₁.par i ≠ !b → f y i = 0))
    (x : ι₁ × ι₂ → K) :
    signLeft C₁.par (mapLeft f x) = -mapLeft f (signLeft C₁.par x) := by
  ext ⟨i, j⟩
  let y : ι₁ → K := fun i' => x (i', j)
  let yf : ι₁ → K := fun i' => if C₁.par i' = false then y i' else 0
  let yt : ι₁ → K := fun i' => if C₁.par i' = true then y i' else 0
  have hy_split : y = yf + yt := by
    ext i'; cases h : C₁.par i' <;> simp [yf, yt, h]
  have hsy : (fun i' => (bSign (C₁.par i') : K) * y i') = yf - yt := by
    ext i'; cases h : C₁.par i' <;> simp [yf, yt, bSign, h]
  have hff : ∀ i', C₁.par i' ≠ false → yf i' = 0 := fun i' hi => by simp [yf, hi]
  have hft : ∀ i', C₁.par i' ≠ true → yt i' = 0 := fun i' hi => by simp [yt, hi]
  have hfyf : ∀ i', C₁.par i' ≠ true → f yf i' = 0 := fun i' hi => hf false yf hff i' hi
  have hfyt : ∀ i', C₁.par i' ≠ false → f yt i' = 0 := fun i' hi => hf true yt hft i' hi
  change (bSign (C₁.par i) : K) * f y i = -f (fun i' => (bSign (C₁.par i') : K) * y i') i
  rw [hsy, hy_split, map_add, map_sub]
  cases hi : C₁.par i with
  | false =>
      have h0 : f yf i = 0 := hfyf i (by simp [hi])
      simp [bSign, h0]
  | true =>
      have h0 : f yt i = 0 := hfyt i (by simp [hi])
      simp [bSign, h0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z248 {K : Type*} [Field K] {p : ℕ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (C₁ : z22 K p ι₁) (f : (ι₁ → K) →ₗ[K] (ι₁ → K))
    (hf : ∀ b (y : ι₁ → K), (∀ i, C₁.par i ≠ b → y i = 0) → (∀ i, C₁.par i ≠ b → f y i = 0))
    (x : ι₁ × ι₂ → K) :
    signLeft C₁.par (mapLeft f x) = mapLeft f (signLeft C₁.par x) := by
  ext ⟨i, j⟩
  let y : ι₁ → K := fun i' => x (i', j)
  let yf : ι₁ → K := fun i' => if C₁.par i' = false then y i' else 0
  let yt : ι₁ → K := fun i' => if C₁.par i' = true then y i' else 0
  have hy_split : y = yf + yt := by
    ext i'; cases h : C₁.par i' <;> simp [yf, yt, h]
  have hsy : (fun i' => (bSign (C₁.par i') : K) * y i') = yf - yt := by
    ext i'; cases h : C₁.par i' <;> simp [yf, yt, bSign, h]
  have hff : ∀ i', C₁.par i' ≠ false → yf i' = 0 := fun i' hi => by simp [yf, hi]
  have hft : ∀ i', C₁.par i' ≠ true → yt i' = 0 := fun i' hi => by simp [yt, hi]
  have hfyf : ∀ i', C₁.par i' ≠ false → f yf i' = 0 := fun i' hi => hf false yf hff i' hi
  have hfyt : ∀ i', C₁.par i' ≠ true → f yt i' = 0 := fun i' hi => hf true yt hft i' hi
  change (bSign (C₁.par i) : K) * f y i = f (fun i' => (bSign (C₁.par i') : K) * y i') i
  rw [hsy, hy_split, map_add, map_sub]
  cases hi : C₁.par i with
  | false =>
      have h0 : f yt i = 0 := hfyt i (by simp [hi])
      simp [bSign, h0]
  | true =>
      have h0 : f yf i = 0 := hfyf i (by simp [hi])
      simp [bSign, h0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z132 {K : Type*} [Field K] {p : ℕ}
    {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (C₁ : z22 K p ι₁) (f : (ι₁ → K) →ₗ[K] (ι₁ → K))
    (hf : ∀ h b y, y ∈ C₁.VSub h b → f y ∈ C₁.VSub (h + (p : ℤ)) (!b) ∨ f y ∈ C₁.VSub (h - (p : ℤ)) (!b))
    (b : Bool) (y : ι₁ → K) (hy : ∀ i, C₁.par i ≠ b → y i = 0) :
    ∀ i, C₁.par i ≠ !b → f y i = 0 := by
  let S : Finset ℤ := Finset.univ.image C₁.wt
  have hdecomp : y = ∑ h ∈ S, C₁.projHB h b y := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single (C₁.wt i)]
    · change y i = if C₁.wt i = C₁.wt i ∧ C₁.par i = b then y i else 0
      by_cases hp : C₁.par i = b
      · simp [hp]
      · simp [hp, hy i hp]
    · intro h _ hne
      change (if C₁.wt i = h ∧ C₁.par i = b then y i else 0) = 0
      simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hnot
  intro i hi
  rw [hdecomp, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun h _ => ?_
  rcases hf h b (C₁.projHB h b y) (C₁.z67 h b y) with h1 | h2
  · exact h1 i (Or.inr hi)
  · exact h2 i (Or.inr hi)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z281 {K : Type*} [Field K] {p : ℕ}
    {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (C₁ : z22 K p ι₁) (f : (ι₁ → K) →ₗ[K] (ι₁ → K))
    (hf : ∀ h b y, y ∈ C₁.VSub h b → f y ∈ C₁.VSub h b)
    (b : Bool) (y : ι₁ → K) (hy : ∀ i, C₁.par i ≠ b → y i = 0) :
    ∀ i, C₁.par i ≠ b → f y i = 0 := by
  let S : Finset ℤ := Finset.univ.image C₁.wt
  have hdecomp : y = ∑ h ∈ S, C₁.projHB h b y := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single (C₁.wt i)]
    · change y i = if C₁.wt i = C₁.wt i ∧ C₁.par i = b then y i else 0
      by_cases hp : C₁.par i = b
      · simp [hp]
      · simp [hp, hy i hp]
    · intro h _ hne
      change (if C₁.wt i = h ∧ C₁.par i = b then y i else 0) = 0
      simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hnot
  intro i hi
  rw [hdecomp, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun h _ => ?_
  exact hf h b (C₁.projHB h b y) (C₁.z67 h b y) i (Or.inr hi)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z135 {K : Type*} [Field K] {p : ℕ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (C₁ : z22 K p ι₁) (C₂ : z22 K p ι₂) :
    z22 K p (ι₁ × ι₂) where
  wt q := C₁.wt q.1 + C₂.wt q.2
  par q := xor (C₁.par q.1) (C₂.par q.2)
  d := mapLeft C₁.d + signLeft C₁.par ∘ₗ mapRight C₂.d
  d_sq x := by
    have hd1_par := z132 C₁ C₁.d (fun h b y hy => Or.inl (C₁.d_shift h b y hy))
    have hanti := z86 (ι₂ := ι₂) C₁ C₁.d hd1_par
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
    have h1 : mapLeft C₁.d (mapLeft C₁.d x) = 0 := by
      ext ⟨i, j⟩; exact congrFun (C₁.d_sq (fun i' => x (i', j))) i
    have h2 : signLeft C₁.par (mapRight C₂.d (signLeft C₁.par (mapRight C₂.d x))) = 0 := by
      rw [← z103, z274]
      ext ⟨i, j⟩; exact congrFun (C₂.d_sq (fun j' => x (i, j'))) j
    rw [h1, h2, zero_add, add_zero, ← z82, hanti (mapRight C₂.d x), neg_add_cancel]
  d_shift h b x hx := by
    intro ⟨i, j⟩ hij
    dsimp only at hij
    change mapLeft C₁.d x (i, j) + (bSign (C₁.par i) : K) * mapRight C₂.d x (i, j) = 0
    have h1 : mapLeft C₁.d x (i, j) = 0 := by
      change C₁.d (fun i' => x (i', j)) i = 0
      have hsupp : ∀ i', C₁.wt i' ≠ h - C₂.wt j ∨ C₁.par i' ≠ xor b (C₂.par j) → x (i', j) = 0 := by
        intro i' hi'
        apply hx (i', j)
        dsimp only
        rcases hi' with hw | hp
        · left; omega
        · right; intro hpar; apply hp
          rw [← hpar]; cases C₁.par i' <;> cases C₂.par j <;> rfl
      apply C₁.d_shift (h - C₂.wt j) (xor b (C₂.par j)) _ hsupp i
      rcases hij with hw | hp
      · left; omega
      · right; intro hpar; apply hp
        rw [hpar]; cases b <;> cases C₂.par j <;> rfl
    have h2 : mapRight C₂.d x (i, j) = 0 := by
      change C₂.d (fun j' => x (i, j')) j = 0
      have hsupp : ∀ j', C₂.wt j' ≠ h - C₁.wt i ∨ C₂.par j' ≠ xor (C₁.par i) b → x (i, j') = 0 := by
        intro j' hj'
        apply hx (i, j')
        dsimp only
        rcases hj' with hw | hp
        · left; omega
        · right; intro hpar; apply hp
          rw [← hpar]; cases C₁.par i <;> cases C₂.par j' <;> rfl
      apply C₂.d_shift (h - C₁.wt i) (xor (C₁.par i) b) _ hsupp j
      rcases hij with hw | hp
      · left; omega
      · right; intro hpar; apply hp
        rw [hpar]; cases C₁.par i <;> cases b <;> rfl
    rw [h1, h2, mul_zero, add_zero]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z183 {K : Type*} [Field K] {p : ℕ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (C₁ : z22 K p ι₁) (C₂ : z22 K p ι₂)
    (b₁ b₂ : ℤ)
    (h₁ : ∀ h < b₁, C₁.Vanishes h)
    (h₂ : ∀ h < b₂, C₂.Vanishes h) :
    ∀ h < b₁ + b₂, (z135 C₁ C₂).Vanishes h := by
  obtain ⟨s₁, π₁, hhom₁, hdπ₁, hπd₁, hπ₁V, hs₁V, hπ₁van⟩ := C₁.z142
  obtain ⟨s₂, π₂, hhom₂, hdπ₂, hπd₂, hπ₂V, hs₂V, hπ₂van⟩ := C₂.z142
  have hd1_par := z132 C₁ C₁.d (fun h b y hy => Or.inl (C₁.d_shift h b y hy))
  have hs1_par := z132 C₁ s₁ (fun h b y hy => Or.inr (hs₁V h b y hy))
  have hπ1_par := z281 C₁ π₁ hπ₁V
  let sT : (ι₁ × ι₂ → K) →ₗ[K] (ι₁ × ι₂ → K) :=
    mapLeft s₁ + signLeft C₁.par ∘ₗ mapLeft π₁ ∘ₗ mapRight s₂
  let πT : (ι₁ × ι₂ → K) →ₗ[K] (ι₁ × ι₂ → K) :=
    mapLeft π₁ ∘ₗ mapRight π₂
  have hhomT : ∀ x : ι₁ × ι₂ → K,
      (z135 C₁ C₂).d (sT x) + sT ((z135 C₁ C₂).d x) = x - πT x := by
    intro x
    simp only [z135, sT, πT, LinearMap.add_apply, LinearMap.comp_apply, map_add]
    have t1 : mapLeft C₁.d (signLeft C₁.par (mapLeft π₁ (mapRight s₂ x))) = 0 := by
      have hanti := z86 (ι₂ := ι₂) C₁ C₁.d hd1_par (mapLeft π₁ (mapRight s₂ x))
      have h0 : mapLeft C₁.d (mapLeft π₁ (mapRight s₂ x)) = 0 := by
        ext ⟨i, j⟩
        exact congrFun (hdπ₁ (fun i' => mapRight s₂ x (i', j))) i
      rw [h0, map_zero] at hanti
      exact neg_eq_zero.mp hanti.symm
    have t2 : signLeft C₁.par (mapRight C₂.d (mapLeft s₁ x)) +
        mapLeft s₁ (signLeft C₁.par (mapRight C₂.d x)) = 0 := by
      rw [← z82, z86 (ι₂ := ι₂) C₁ s₁ hs1_par, neg_add_cancel]
    have t3 : signLeft C₁.par (mapLeft π₁ (mapRight s₂ (mapLeft C₁.d x))) = 0 := by
      rw [← z82, mapLeft_comp]
      have h0 : mapLeft (π₁ ∘ₗ C₁.d) (mapRight s₂ x) = 0 := by
        ext ⟨i, j⟩
        exact congrFun (hπd₁ (fun i' => mapRight s₂ x (i', j))) i
      rw [h0, map_zero]
    have t4 : signLeft C₁.par (mapRight C₂.d (signLeft C₁.par (mapLeft π₁ (mapRight s₂ x)))) =
        mapLeft π₁ (mapRight (C₂.d ∘ₗ s₂) x) := by
      rw [← z103, z274, ← z82, z290]
    have t5 : signLeft C₁.par (mapLeft π₁ (mapRight s₂ (signLeft C₁.par (mapRight C₂.d x)))) =
        mapLeft π₁ (mapRight (s₂ ∘ₗ C₂.d) x) := by
      rw [← z103, ← z248 (ι₂ := ι₂) C₁ π₁ hπ1_par, z274, z290]
    have hD1 : mapLeft C₁.d (mapLeft s₁ x) + mapLeft s₁ (mapLeft C₁.d x) = x - mapLeft π₁ x := by
      ext ⟨i, j⟩; exact congrFun (hhom₁ (fun i' => x (i', j))) i
    have hD2 : mapLeft π₁ (mapRight (C₂.d ∘ₗ s₂) x) + mapLeft π₁ (mapRight (s₂ ∘ₗ C₂.d) x) =
        mapLeft π₁ x - mapLeft π₁ (mapRight π₂ x) := by
      rw [← map_add, ← map_sub]
      congr 1
      ext ⟨i, j⟩; exact congrFun (hhom₂ (fun j' => x (i, j'))) j
    rw [t1, t3, t4, t5, add_zero, zero_add]
    calc _ = (mapLeft C₁.d (mapLeft s₁ x) + mapLeft s₁ (mapLeft C₁.d x)) +
             (signLeft C₁.par (mapRight C₂.d (mapLeft s₁ x)) +
               mapLeft s₁ (signLeft C₁.par (mapRight C₂.d x))) +
             (mapLeft π₁ (mapRight (C₂.d ∘ₗ s₂) x) + mapLeft π₁ (mapRight (s₂ ∘ₗ C₂.d) x)) := by abel
         _ = (x - mapLeft π₁ x) + 0 + (mapLeft π₁ x - mapLeft π₁ (mapRight π₂ x)) := by
               rw [hD1, t2, hD2]
         _ = x - mapLeft π₁ (mapRight π₂ x) := by abel
  have hwt_pres : ∀ (C : z22 K p ι₁) (f : (ι₁ → K) →ₗ[K] (ι₁ → K)) (δ : ℤ),
      (∀ h b y, y ∈ C.VSub h b → f y ∈ C.VSub (h + δ) b ∨ f y ∈ C.VSub (h + δ) (!b)) →
      ∀ h (y : ι₁ → K), (∀ i, C.wt i ≠ h → y i = 0) → (∀ i, C.wt i ≠ h + δ → f y i = 0) := by
    intro C f δ hf h y hy i hi
    have hdecomp : y = C.projHB h false y + C.projHB h true y := by
      ext i'
      by_cases hwi : C.wt i' = h
      · cases hpi : C.par i' <;> simp [z22.projHB, hwi, hpi]
      · simp [z22.projHB, hwi, hy i' hwi]
    rw [hdecomp, map_add, Pi.add_apply]
    have h0 : ∀ b : Bool, f (C.projHB h b y) i = 0 := fun b => by
      rcases hf h b _ (C.z67 h b y) with h1 | h2
      · exact h1 i (Or.inl hi)
      · exact h2 i (Or.inl hi)
    rw [h0 false, h0 true, add_zero]
  have hwt_pres₂ : ∀ (f : (ι₂ → K) →ₗ[K] (ι₂ → K)) (δ : ℤ),
      (∀ h b y, y ∈ C₂.VSub h b → f y ∈ C₂.VSub (h + δ) b ∨ f y ∈ C₂.VSub (h + δ) (!b)) →
      ∀ h (y : ι₂ → K), (∀ j, C₂.wt j ≠ h → y j = 0) → (∀ j, C₂.wt j ≠ h + δ → f y j = 0) := by
    intro f δ hf h y hy j hj
    have hdecomp : y = C₂.projHB h false y + C₂.projHB h true y := by
      ext j'
      by_cases hwj : C₂.wt j' = h
      · cases hpj : C₂.par j' <;> simp [z22.projHB, hwj, hpj]
      · simp [z22.projHB, hwj, hy j' hwj]
    rw [hdecomp, map_add, Pi.add_apply]
    have h0 : ∀ b : Bool, f (C₂.projHB h b y) j = 0 := fun b => by
      rcases hf h b _ (C₂.z67 h b y) with h1 | h2
      · exact h1 j (Or.inl hj)
      · exact h2 j (Or.inl hj)
    rw [h0 false, h0 true, add_zero]
  have hπ₁_zero_wt : ∀ h < b₁, ∀ y : ι₁ → K, (∀ i, C₁.wt i ≠ h → y i = 0) → π₁ y = 0 := by
    intro h hlt y hy
    have hdecomp : y = C₁.projHB h false y + C₁.projHB h true y := by
      ext i'
      by_cases hwi : C₁.wt i' = h
      · cases hpi : C₁.par i' <;> simp [z22.projHB, hwi, hpi]
      · simp [z22.projHB, hwi, hy i' hwi]
    rw [hdecomp, map_add, hπ₁van h (h₁ h hlt) false _ (C₁.z67 _ _ _),
        hπ₁van h (h₁ h hlt) true _ (C₁.z67 _ _ _), add_zero]
  have hπ₂_zero_wt : ∀ h < b₂, ∀ y : ι₂ → K, (∀ j, C₂.wt j ≠ h → y j = 0) → π₂ y = 0 := by
    intro h hlt y hy
    have hdecomp : y = C₂.projHB h false y + C₂.projHB h true y := by
      ext j'
      by_cases hwj : C₂.wt j' = h
      · cases hpj : C₂.par j' <;> simp [z22.projHB, hwj, hpj]
      · simp [z22.projHB, hwj, hy j' hwj]
    rw [hdecomp, map_add, hπ₂van h (h₂ h hlt) false _ (C₂.z67 _ _ _),
        hπ₂van h (h₂ h hlt) true _ (C₂.z67 _ _ _), add_zero]
  intro h hh x hx_wt hx_cyc
  have hx_wt' : ∀ i' j', C₁.wt i' + C₂.wt j' ≠ h → x (i', j') = 0 :=
    fun i' j' hne => hx_wt (i', j') hne
  have hπT0 : πT x = 0 := by
    ext ⟨i, j⟩
    change π₁ (fun i' => π₂ (fun j' => x (i', j')) j) i = 0
    by_cases hsum : C₁.wt i + C₂.wt j = h
    · by_cases hlt2 : C₂.wt j < b₂
      · have hzero : (fun i' : ι₁ => π₂ (fun j' => x (i', j')) j) = 0 := by
          ext i'
          let y : ι₂ → K := fun j' => x (i', j')
          by_cases heq : h - C₁.wt i' = C₂.wt j
          · have h0 := hπ₂_zero_wt (C₂.wt j) hlt2 y (fun j' hj' => hx_wt' i' j' (by omega))
            exact congrFun h0 j
          · exact hwt_pres₂ π₂ 0 (fun h' b' u hu => Or.inl (by simpa using hπ₂V h' b' u hu))
              (h - C₁.wt i') y (fun j' hj' => hx_wt' i' j' (by omega)) j (by omega)
        rw [hzero, map_zero]; rfl
      · have hlt1 : C₁.wt i < b₁ := by omega
        have hsupp : ∀ i', C₁.wt i' ≠ C₁.wt i → π₂ (fun j' => x (i', j')) j = 0 := by
          intro i' hi'
          exact hwt_pres₂ π₂ 0 (fun h' b' u hu => Or.inl (by simpa using hπ₂V h' b' u hu))
            (h - C₁.wt i') (fun j' => x (i', j')) (fun j' hj' => hx_wt' i' j' (by omega)) j (by omega)
        exact congrFun (hπ₁_zero_wt (C₁.wt i) hlt1 _ hsupp) i
    · have hsupp : ∀ i', C₁.wt i' ≠ h - C₂.wt j → π₂ (fun j' => x (i', j')) j = 0 := by
        intro i' hi'
        exact hwt_pres₂ π₂ 0 (fun h' b' u hu => Or.inl (by simpa using hπ₂V h' b' u hu))
          (h - C₁.wt i') (fun j' => x (i', j')) (fun j' hj' => hx_wt' i' j' (by omega)) j (by omega)
      exact hwt_pres C₁ π₁ 0 (fun h' b' u hu => Or.inl (by simpa using hπ₁V h' b' u hu))
        (h - C₂.wt j) _ hsupp i (by omega)
  refine ⟨sT x, ?_, ?_⟩
  · intro ⟨i, j⟩ hij
    change C₁.wt i + C₂.wt j ≠ h - (p : ℤ) at hij
    change s₁ (fun i' => x (i', j)) i +
      (bSign (C₁.par i) : K) * π₁ (fun i' => s₂ (fun j' => x (i', j')) j) i = 0
    have h1 : s₁ (fun i' => x (i', j)) i = 0 := by
      refine hwt_pres C₁ s₁ (-(p : ℤ))
        (fun h' b' u hu => Or.inr (by simpa [sub_eq_add_neg] using hs₁V h' b' u hu))
        (h - C₂.wt j) _ (fun i' hi' => hx_wt' i' j (by omega)) i (by omega)
    have h2 : π₁ (fun i' => s₂ (fun j' => x (i', j')) j) i = 0 := by
      have hsupp : ∀ i', C₁.wt i' ≠ h - (p : ℤ) - C₂.wt j → s₂ (fun j' => x (i', j')) j = 0 := by
        intro i' hi'
        refine hwt_pres₂ s₂ (-(p : ℤ))
          (fun h' b' u hu => Or.inr (by simpa [sub_eq_add_neg] using hs₂V h' b' u hu))
          (h - C₁.wt i') _ (fun j' hj' => hx_wt' i' j' (by omega)) j (by omega)
      exact hwt_pres C₁ π₁ 0 (fun h' b' u hu => Or.inl (by simpa using hπ₁V h' b' u hu))
        (h - (p : ℤ) - C₂.wt j) _ hsupp i (by omega)
    rw [h1, h2, mul_zero, add_zero]
  · have h := hhomT x
    rw [hx_cyc, map_zero, add_zero, hπT0, sub_zero] at h
    exact h
end TensorComp
end Kunneth
end z145
end
