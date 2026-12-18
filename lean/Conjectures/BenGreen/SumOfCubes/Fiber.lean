import Conjectures.BenGreen.SumOfCubes.Tensor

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
section FiberProof
variable {L' : Type*} [Field L']
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def filDeg (p : ℕ) {m n : ℕ} (S : Finset (Fin m)) (i₀ : Fin n)
    (M : Finset (Fin m)) (I : Finset (Fin n)) : ℤ :=
  2 * ((M ∩ S).card : ℤ) + ((p : ℤ) - 2) * (if i₀ ∈ I then 1 else 0) +
    (p : ℤ) * ((I.erase i₀).card : ℤ)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def filProj (p : ℕ) {m n : ℕ} (S : Finset (Fin m)) (i₀ : Fin n) (f : ℤ) :
    z0 L' m n →ₗ[L'] z0 L' m n where
  toFun x q := if filDeg p S i₀ q.1 q.2 = f then x q else 0
  map_add' x y := by ext ⟨M, I⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by ext ⟨M, I⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z63 (p : ℕ) {m n : ℕ} (S : Finset (Fin m)) (i₀ : Fin n) (f : ℤ)
    (x : z0 L' m n) (M : Finset (Fin m)) (I : Finset (Fin n)) :
    filProj (L' := L') p S i₀ f x (M, I) = if filDeg p S i₀ M I = f then x (M, I) else 0 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z235 {p m n : ℕ} (S : Finset (Fin m)) (i₀ : Fin n) (f h : ℤ)
    {x : z0 L' m n} (hx : z0.z6 p h x) :
    z0.z6 p h (filProj (L' := L') p S i₀ f x) := fun M I hne => by
  simp [z63, hx M I hne]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma filDeg_nonneg {p m n : ℕ} (hp2 : 2 < p) (S : Finset (Fin m)) (i₀ : Fin n)
    (M : Finset (Fin m)) (I : Finset (Fin n)) :
    0 ≤ filDeg p S i₀ M I := by
  unfold filDeg
  have hterm : (0 : ℤ) ≤ (p : ℤ) * ((I.erase i₀).card : ℤ) :=
    mul_nonneg (by omega) (Nat.cast_nonneg _)
  split_ifs <;> omega
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma filDeg_le {p m n : ℕ} (hp2 : 2 < p) (S : Finset (Fin m)) (i₀ : Fin n)
    (M : Finset (Fin m)) (I : Finset (Fin n)) :
    filDeg p S i₀ M I ≤ 2 * (m : ℤ) + (p : ℤ) * (n : ℤ) := by
  unfold filDeg
  have hM : (M ∩ S).card ≤ m := (Finset.card_le_univ _).trans (by simp)
  have hI : I.card ≤ n := (Finset.card_le_univ _).trans (by simp)
  split_ifs with hi
  · have herase : (I.erase i₀).card + 1 = I.card := Finset.card_erase_add_one hi
    have h1 : ((p : ℤ) - 2) * 1 + (p : ℤ) * ((I.erase i₀).card : ℤ) ≤ (p : ℤ) * (I.card : ℤ) := by
      have : ((I.erase i₀).card : ℤ) + 1 = (I.card : ℤ) := by exact_mod_cast herase
      nlinarith
    have h2 : (p : ℤ) * (I.card : ℤ) ≤ (p : ℤ) * (n : ℤ) := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hI) (by omega)
    omega
  · have herase : (I.erase i₀).card = I.card := by rw [Finset.erase_eq_of_notMem hi]
    have h2 : (p : ℤ) * ((I.erase i₀).card : ℤ) ≤ (p : ℤ) * (n : ℤ) := by
      rw [herase]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hI) (by omega)
    omega
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z127 {p m n : ℕ} [CharP L' p] (hp : p.Prime)
    (u : Fin n → Fin m → L') (τ : Fin n → L') :
    z22 L' p (Finset (Fin m) × Finset (Fin n)) where
  wt q := z0.z18 p q.1 q.2
  par q := decide (q.2.card % 2 = 1)
  d := z0.z2 p u τ
  d_sq := z0.z83 hp u τ
  d_shift h b x hx := by
    intro ⟨M, I⟩ hMI
    dsimp only at hMI
    rw [z0.z21, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z0.z35]
    have hterm1 : ∑ J ∈ M.powerset, (z1.z3 (u k)).coeff J *
        z0.eps k x (M \ J, I) = 0 := by
      refine Finset.sum_eq_zero fun J hJ => ?_
      by_cases hJ1 : J.card = 1
      · rw [z0.eps_apply]
        by_cases hk : k ∈ I
        · rw [if_pos hk]
          have hsub := Finset.mem_powerset.mp hJ
          have hcardM := Finset.card_sdiff_add_card_eq_card hsub
          have hcardI := Finset.card_erase_add_one hk
          have h0 : x (M \ J, I.erase k) = 0 := by
            apply hx (M \ J, I.erase k)
            dsimp only
            rcases hMI with hw | hpar
            · left
              unfold z0.z18 at hw ⊢
              have hcM : ((M \ J).card : ℤ) + 1 = (M.card : ℤ) := by omega
              have hcI : ((I.erase k).card : ℤ) + 1 = (I.card : ℤ) := by omega
              intro heq; apply hw; nlinarith
            · right
              intro heq
              apply hpar
              cases b <;> simp at heq ⊢ <;> omega
          rw [h0, mul_zero, mul_zero]
        · rw [if_neg hk, mul_zero]
      · rw [z1.z7 (u k) hJ1, zero_mul]
    have hterm2 : ∑ J ∈ M.powerset, ((z1.z3 (u k)) ^ (p - 1)).coeff J *
        z0.iota k x (M \ J, I) = 0 := by
      refine Finset.sum_eq_zero fun J hJ => ?_
      rw [z1.z42]
      split_ifs with hJp
      · rw [z0.z52]
        by_cases hk : k ∉ I
        · rw [if_pos hk]
          have hsub := Finset.mem_powerset.mp hJ
          have hcardM := Finset.card_sdiff_add_card_eq_card hsub
          have hcardI := Finset.card_insert_of_notMem hk
          have hp1 := hp.one_le
          have h0 : x (M \ J, insert k I) = 0 := by
            apply hx (M \ J, insert k I)
            dsimp only
            rcases hMI with hw | hpar
            · left
              unfold z0.z18 at hw ⊢
              have hcM : ((M \ J).card : ℤ) + ((p : ℤ) - 1) = (M.card : ℤ) := by omega
              have hcI : ((insert k I).card : ℤ) = (I.card : ℤ) + 1 := by omega
              intro heq; apply hw; nlinarith
            · right
              intro heq
              apply hpar
              cases b <;> simp at heq ⊢ <;> omega
          rw [h0, mul_zero, mul_zero]
        · rw [if_neg hk, mul_zero]
      · rw [zero_mul]
    rw [hterm1, hterm2, mul_zero, add_zero]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z193 (p d : ℕ) : z22 L' p (Finset (Fin d)) where
  wt I := ((p : ℤ) - 2) * (I.card : ℤ)
  par I := decide (I.card % 2 = 1)
  d := 0
  d_sq _ := rfl
  d_shift _ _ _ _ _ _ := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z182 {p d : ℕ} (hp2 : 2 < p) :
    ∀ h < (0 : ℤ), (z193 (L' := L') p d).Vanishes h := by
  intro h hh x hx _
  refine ⟨0, fun _ _ => rfl, ?_⟩
  ext I
  symm
  apply hx I
  change ((p : ℤ) - 2) * (I.card : ℤ) ≠ h
  have : 0 ≤ ((p : ℤ) - 2) * (I.card : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg _)
  omega
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z263 {m n d : ℕ} (v : Fin n → Fin m → L')
    {P : MvPolynomial (Fin n) L'} (hP : P.IsHomogeneous d) :
    (MvPolynomial.aeval (fun k => z1.z3 (v k)) P).z14 d := by
  rw [P.as_sum, map_sum]
  intro T hT
  rw [z1.sum_coeff]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs_deg : s.degree = d := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hs) (hP.coeff_eq_zero hne)
  have hmon : (MvPolynomial.aeval (fun k => z1.z3 (v k))
      (MvPolynomial.monomial s (P.coeff s))).z14 s.degree := by
    rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
    apply z1.z14.smul
    rw [Finsupp.prod, Finsupp.degree]
    have hprod : ∀ (t : Finset (Fin n)),
        (∏ k ∈ t, (z1.z3 (v k)) ^ s k).z14 (∑ k ∈ t, s k) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using z1.z14.one
      | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          have h1 : ((z1.z3 (v a)) ^ s a).z14 (s a) := by
            simpa [mul_one] using (z1.z14.z3 (v a)).pow (s a)
          exact h1.mul ih
    exact hprod s.support
  rw [hs_deg] at hmon
  exact hmon T hT
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z230 {V : Type*} [AddCommGroup V] [Module L' V]
    [Module.Finite L' V] {r : ℕ} (hr : Module.finrank L' V = r)
    (v0 : V) (hv0 : v0 ≠ 0) :
    ∃ (hr_pos : 1 ≤ r) (w : Fin r → V),
      w ⟨0, by omega⟩ = v0 ∧ LinearIndependent L' w := by
  let V0 : Submodule L' V := Submodule.span L' ({v0} : Set V)
  have hV0_dim : Module.finrank L' V0 = 1 := finrank_span_singleton hv0
  have hr_pos : 1 ≤ r := by
    have hle : Module.finrank L' V0 ≤ Module.finrank L' V := Submodule.finrank_le V0
    omega
  obtain ⟨V1, hcompl⟩ := Submodule.exists_isCompl V0
  have hV1_dim : Module.finrank L' V1 = r - 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hV0_dim, hr] at hsum
    omega
  let b0 := Module.Basis.ofVectorSpace L' V1
  have hfin : Finite (Module.Basis.ofVectorSpaceIndex L' V1) := Module.Finite.finite_basis b0
  let : Fintype (Module.Basis.ofVectorSpaceIndex L' V1) := Fintype.ofFinite _
  have hcard : Fintype.card (Module.Basis.ofVectorSpaceIndex L' V1) = r - 1 := by
    rw [← Module.finrank_eq_card_basis b0, hV1_dim]
  let bV1 : Module.Basis (Fin (r - 1)) L' V1 := b0.reindex (Fintype.equivFinOfCardEq hcard)
  let w : Fin r → V := fun k =>
    if hk : (k : ℕ) = 0 then v0 else (bV1 ⟨(k : ℕ) - 1, by omega⟩ : V)
  refine ⟨hr_pos, w, by simp [w], ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsplit : ∑ k : Fin r, c k • w k =
      c ⟨0, by omega⟩ • v0 +
      ∑ j : Fin (r - 1), c ⟨(j : ℕ) + 1, by omega⟩ • (bV1 j : V) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin r))]
    refine congrArg₂ (· + ·) (by simp [w]) ?_
    symm
    refine Finset.sum_nbij
      (fun j : Fin (r - 1) => (⟨(j : ℕ) + 1, by omega⟩ : Fin r)) ?_ ?_ ?_ ?_
    · intro j _; simp [Fin.ext_iff]
    · intro a _ b _ hab
      ext; have := congrArg Fin.val hab; dsimp at this; omega
    · intro k hk
      have hne : (k : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
      exact ⟨⟨(k : ℕ) - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro j _
      have hne : (j : ℕ) + 1 ≠ 0 := by omega
      simp only [w, dif_neg hne]
      have hjeq : (⟨(j : ℕ) + 1 - 1, by omega⟩ : Fin (r - 1)) = j := Fin.ext rfl
      rw [hjeq]
  rw [hsplit] at hc
  have hmem0 : c ⟨0, by omega⟩ • v0 ∈ V0 :=
    Submodule.smul_mem V0 _ (Submodule.subset_span (Set.mem_singleton v0))
  have hmem1 : ∑ j : Fin (r - 1), c ⟨(j : ℕ) + 1, by omega⟩ • (bV1 j : V) ∈ V1 :=
    Submodule.sum_mem V1 fun j _ => Submodule.smul_mem V1 _ (bV1 j).2
  have hneg : c ⟨0, by omega⟩ • v0 =
      -(∑ j : Fin (r - 1), c ⟨(j : ℕ) + 1, by omega⟩ • (bV1 j : V)) :=
    eq_neg_of_add_eq_zero_left hc
  have hboth : c ⟨0, by omega⟩ • v0 ∈ V0 ⊓ V1 := ⟨hmem0, hneg ▸ V1.neg_mem hmem1⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hboth
  have hc0 : c ⟨0, by omega⟩ = 0 := (smul_eq_zero.mp hboth).resolve_right hv0
  have hsum0 : ∑ j : Fin (r - 1), c ⟨(j : ℕ) + 1, by omega⟩ • bV1 j = 0 := by
    apply Subtype.ext
    rw [hboth, zero_add] at hc
    simpa using hc
  have hcj : ∀ j : Fin (r - 1), c ⟨(j : ℕ) + 1, by omega⟩ = 0 :=
    Fintype.linearIndependent_iff.mp bV1.linearIndependent _ hsum0
  intro k
  by_cases hk : (k : ℕ) = 0
  · have : k = ⟨0, by omega⟩ := Fin.ext hk
    rw [this]; exact hc0
  · have : k = ⟨((k : ℕ) - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [this]; exact hcj ⟨(k : ℕ) - 1, by omega⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z269 {m n m' r : ℕ}
    (u : Fin n → Fin m → L')
    (hli : LinearIndependent L' u)
    (β : Fin n → L')
    (hβ : ∃ i, β i ≠ 0)
    (S : Finset (Fin m))
    (hS : S = vecSupp (fun a => ∑ i : Fin n, β i * u i a))
    (hr : r = Module.finrank L' (z16 (z11 (Matrix.of u)) S))
    (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (u' : Fin (n - r) → Fin m' → L')
    (hu'_li : LinearIndependent L' u')
    (hu'_span : z11 (Matrix.of u') =
      Submodule.map
        ({ toFun := fun v j => v (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          (Fin m → L') →ₗ[L'] (Fin m' → L'))
        (z11 (Matrix.of u))) :
    ∃ (hr_pos : 1 ≤ r) (hr_le : r ≤ n) (v : Fin n → Fin m → L')
      (P Q : Matrix (Fin n) (Fin n) L'),
      v ⟨0, by omega⟩ = (fun a => ∑ i : Fin n, β i * u i a) ∧
      (∀ k : Fin n, (k : ℕ) < r → ∀ a, a ∉ S → v k a = 0) ∧
      (∀ k : Fin (n - r), ∀ j : Fin m', v ⟨r + (k : ℕ), by omega⟩ (eI j).1 = u' k j) ∧
      (∀ i : Fin n, v i = ∑ j : Fin n, P i j • u j) ∧
      (∀ i : Fin n, u i = ∑ j : Fin n, Q i j • v j) ∧
      P * Q = 1 ∧ Q * P = 1 ∧
      (∀ j : Fin n, P ⟨0, by omega⟩ j = β j) := by
  let U : Submodule L' (Fin m → L') := z11 (Matrix.of u)
  let W : Submodule L' (Fin m → L') := z16 U S
  let projI : (Fin m → L') →ₗ[L'] (Fin m' → L') :=
    { toFun := fun f j => f (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Lvec : Fin m → L' := fun a => ∑ i : Fin n, β i * u i a
  have hLvec_sum : Lvec = ∑ i : Fin n, β i • u i := by
    ext a; simp [Lvec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hLvec_ne : Lvec ≠ 0 := by
    intro h0
    obtain ⟨i₀, hi₀⟩ := hβ
    exact hi₀ (Fintype.linearIndependent_iff.mp hli β (hLvec_sum.symm.trans h0) i₀)
  have hLvec_U : Lvec ∈ U := by
    rw [hLvec_sum]
    exact Submodule.sum_mem U fun i _ => Submodule.smul_mem U (β i) (Submodule.subset_span ⟨i, rfl⟩)
  have hLvec_W : Lvec ∈ W := by
    refine ⟨hLvec_U, fun a ha => ?_⟩
    rw [hS] at ha
    by_contra hne
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
  have hU_dim : Module.finrank L' U = n := by
    change Module.finrank L' (Submodule.span L' (Set.range u)) = n
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hW_dim : Module.finrank L' W = r := hr.symm
  have hr_le : r ≤ n := by
    have hle : Module.finrank L' W ≤ Module.finrank L' U := Submodule.finrank_mono (z118 U S)
    omega
  obtain ⟨hr_pos, wSub, hwSub_0, hwSub_li⟩ :=
    z230 (L' := L') hW_dim (⟨Lvec, hLvec_W⟩ : W)
      (fun h => hLvec_ne (congrArg Subtype.val h))
  let w : Fin r → Fin m → L' := fun k => (wSub k).1
  have hw_0 : w ⟨0, by omega⟩ = Lvec := congrArg Subtype.val hwSub_0
  have hw_W : ∀ k : Fin r, w k ∈ W := fun k => (wSub k).2
  have hw_li : LinearIndependent L' w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hwSub_li c ?_
    apply Subtype.ext
    simpa [w] using hc
  have hz_ex : ∀ k : Fin (n - r), ∃ y ∈ U, projI y = u' k := by
    intro k
    have hmem : u' k ∈ z11 (Matrix.of u') := Submodule.subset_span ⟨k, rfl⟩
    rw [hu'_span, Submodule.mem_map] at hmem
    exact hmem
  let z : Fin (n - r) → Fin m → L' := fun k => Classical.choose (hz_ex k)
  have hz_U : ∀ k : Fin (n - r), z k ∈ U := fun k => (Classical.choose_spec (hz_ex k)).1
  have hz_proj : ∀ k : Fin (n - r), projI (z k) = u' k := fun k => (Classical.choose_spec (hz_ex k)).2
  let v : Fin n → Fin m → L' := fun k =>
    if hk : (k : ℕ) < r then w ⟨k, hk⟩ else z ⟨(k : ℕ) - r, by omega⟩
  have hv_0 : v ⟨0, by omega⟩ = Lvec := by
    have hlt : (0 : ℕ) < r := by omega
    simp only [v, dif_pos hlt]
    exact hw_0
  have hv_U : ∀ k : Fin n, v k ∈ U := by
    intro k; dsimp only [v]; split_ifs
    · exact (hw_W _).1
    · exact hz_U _
  have hv_W : ∀ k : Fin n, (k : ℕ) < r → v k ∈ W := fun k hk => by
    simp only [v, dif_pos hk]; exact hw_W ⟨k, hk⟩
  have hv_proj : ∀ k : Fin (n - r), projI (v ⟨r + (k : ℕ), by omega⟩) = u' k := by
    intro k
    have hnot : ¬(r + (k : ℕ) < r) := by omega
    simp only [v, dif_neg hnot]
    have hfin : (⟨r + (k : ℕ) - r, by omega⟩ : Fin (n - r)) = k := Fin.ext (by dsimp; omega)
    rw [hfin, hz_proj k]
  have hv_li : LinearIndependent L' v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hproj : projI (∑ k : Fin n, c k • v k) = 0 := by rw [hc, map_zero]
    rw [map_sum] at hproj
    have hproj_u' : ∑ k : Fin (n - r), c ⟨r + (k : ℕ), by omega⟩ • u' k = 0 := by
      have hsplit : ∑ k : Fin n, projI (c k • v k) =
          ∑ k : Fin (n - r), c ⟨r + (k : ℕ), by omega⟩ • u' k := by
        have hlt0 : ∀ k : Fin n, (k : ℕ) < r → projI (c k • v k) = 0 := fun k hk => by
          rw [map_smul]
          have h0 : projI (v k) = 0 := by
            ext j; exact (hv_W k hk).2 (eI j).1 (eI j).2
          rw [h0, smul_zero]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => (k : ℕ) < r)]
        rw [Finset.sum_eq_zero (fun k hk => hlt0 k (Finset.mem_filter.mp hk).2), zero_add]
        symm
        refine Finset.sum_nbij
          (fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro j _; simp
        · intro a _ b _ hab
          ext; have := congrArg Fin.val hab; dsimp at this; omega
        · intro k hk
          have hge := (Finset.mem_filter.mp hk).2
          exact ⟨⟨(k : ℕ) - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro j _
          rw [map_smul, hv_proj j]
      rwa [hsplit] at hproj
    have hc_hi : ∀ j : Fin (n - r), c ⟨r + (j : ℕ), by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp hu'_li _ hproj_u'
    have hc_ge : ∀ k : Fin n, ¬((k : ℕ) < r) → c k = 0 := fun k hk => by
      have hkeq : k = ⟨r + ((k : ℕ) - r), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hkeq]; exact hc_hi ⟨(k : ℕ) - r, by omega⟩
    have hw_sum : ∑ j : Fin r, c ⟨(j : ℕ), by omega⟩ • w j = 0 := by
      rw [← hc]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => (k : ℕ) < r)]
      have hhi0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬((k : ℕ) < r)), c k • v k = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hc_ge k (Finset.mem_filter.mp hk).2, zero_smul]
      rw [hhi0, add_zero]
      refine Finset.sum_nbij'
        (fun k => if hk : (k : ℕ) < r then ⟨k, hk⟩ else ⟨0, by omega⟩)
        (fun j => ⟨(j : ℕ), by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro j _; simp [j.2]
      · intro k hk
        have hlt := (Finset.mem_filter.mp hk).2
        rw [dif_pos hlt]
      · intro j _
        have hlt : (j : ℕ) < r := j.2
        rw [dif_pos hlt]
      · intro k hk
        have hlt := (Finset.mem_filter.mp hk).2
        rw [dif_pos hlt]
        simp only [v, dif_pos hlt]
    have hc_lo : ∀ j : Fin r, c ⟨(j : ℕ), by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp hw_li _ hw_sum
    intro k
    by_cases hk : (k : ℕ) < r
    · exact hc_lo ⟨k, hk⟩
    · exact hc_ge k hk
  have hU_eq_span_v : U = Submodule.span L' (Set.range v) := by
    have hle : Submodule.span L' (Set.range v) ≤ U := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hv_U k
    have hdim : Module.finrank L' (Submodule.span L' (Set.range v)) = Module.finrank L' U := by
      rw [finrank_span_eq_card hv_li, Fintype.card_fin, hU_dim]
    exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm
  have hP_ex : ∀ i : Fin n, ∃ row : Fin n → L', v i = ∑ j : Fin n, row j • u j := by
    intro i
    have hmem : v i ∈ Submodule.span L' (Set.range u) := hv_U i
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨row, hrow⟩ := hmem
    exact ⟨row, hrow.symm⟩
  have hQ_ex : ∀ i : Fin n, ∃ row : Fin n → L', u i = ∑ j : Fin n, row j • v j := by
    intro i
    have hmem : u i ∈ Submodule.span L' (Set.range v) := by
      rw [← hU_eq_span_v]; exact Submodule.subset_span ⟨i, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨row, hrow⟩ := hmem
    exact ⟨row, hrow.symm⟩
  let P : Matrix (Fin n) (Fin n) L' := Matrix.of fun i j => Classical.choose (hP_ex i) j
  let Q : Matrix (Fin n) (Fin n) L' := Matrix.of fun i j => Classical.choose (hQ_ex i) j
  have hv_eq_Pu : ∀ i : Fin n, v i = ∑ j : Fin n, P i j • u j :=
    fun i => Classical.choose_spec (hP_ex i)
  have hu_eq_Qv : ∀ i : Fin n, u i = ∑ j : Fin n, Q i j • v j :=
    fun i => Classical.choose_spec (hQ_ex i)
  have hPQ : P * Q = 1 := by
    ext i k
    have hv1 : ∑ l : Fin n, (P * Q) i l • v l = ∑ l : Fin n, (1 : Matrix (Fin n) (Fin n) L') i l • v l := by
      have hL : ∑ l : Fin n, (P * Q) i l • v l = v i := by
        rw [hv_eq_Pu i]
        simp_rw [hu_eq_Qv, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_smul]; rfl
      have hR : ∑ l : Fin n, (1 : Matrix (Fin n) (Fin n) L') i l • v l = v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hL, hR]
    have h0 : ∑ l : Fin n, ((P * Q) i l - (1 : Matrix (Fin n) (Fin n) L') i l) • v l = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hv1, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv_li _ h0 k)
  have hQP : Q * P = 1 := by
    ext i k
    have hu1 : ∑ l : Fin n, (Q * P) i l • u l = ∑ l : Fin n, (1 : Matrix (Fin n) (Fin n) L') i l • u l := by
      have hL : ∑ l : Fin n, (Q * P) i l • u l = u i := by
        rw [hu_eq_Qv i]
        simp_rw [hv_eq_Pu, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_smul]; rfl
      have hR : ∑ l : Fin n, (1 : Matrix (Fin n) (Fin n) L') i l • u l = u i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hL, hR]
    have h0 : ∑ l : Fin n, ((Q * P) i l - (1 : Matrix (Fin n) (Fin n) L') i l) • u l = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hu1, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 k)
  have hP0_eq_β : ∀ j : Fin n, P ⟨0, by omega⟩ j = β j := by
    have h1 : ∑ j : Fin n, P ⟨0, by omega⟩ j • u j = ∑ j : Fin n, β j • u j := by
      rw [← hv_eq_Pu ⟨0, by omega⟩, hv_0, hLvec_sum]
    have h0 : ∑ j : Fin n, (P ⟨0, by omega⟩ j - β j) • u j = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
    exact fun j => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 j)
  exact ⟨hr_pos, hr_le, v, P, Q, hv_0, fun k hk => (hv_W k hk).2,
    fun k j => congrFun (hv_proj k) j, hv_eq_Pu, hu_eq_Qv, hPQ, hQP, hP0_eq_β⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z261 {p m n : ℕ} [CharP L' p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u v : Fin n → Fin m → L') (β : Fin n → L') (i₀ : Fin n)
    (P Q : Matrix (Fin n) (Fin n) L')
    (hv_eq_Pu : ∀ i : Fin n, v i = ∑ j : Fin n, P i j • u j)
    (hu_eq_Qv : ∀ i : Fin n, u i = ∑ j : Fin n, Q i j • v j)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP0_eq_β : ∀ j : Fin n, P i₀ j = β j) :
    ∃ Ψ : z0 L' m n ≃ₗ[L'] z0 L' m n,
      (∀ h x, z0.z6 p h x → z0.z6 p h (Ψ x)) ∧
      (∀ h y, z0.z6 p h y → z0.z6 p h (Ψ.symm y)) ∧
      (∀ x, Ψ (z0.z2 p u (fun i => (β i) ^ p) x) =
        z60 (fun k => z1.z3 (v k))
                (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0) (Ψ x)) := by
  have hPdet : P.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hPQ
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hPinv : P⁻¹ = Q := Matrix.inv_eq_left_inv hQP
  have hβQ : ∀ k : Fin n, ∑ j : Fin n, β j * Q j k = if k = i₀ then 1 else 0 := by
    intro k
    have h1 := congrFun (congrFun hPQ i₀) k
    simp only [Matrix.mul_apply, Matrix.one_apply, hP0_eq_β] at h1
    rw [h1]
    by_cases hk : k = i₀
    · simp [hk]
    · simp [hk, Ne.symm hk]
  obtain ⟨e1, he1_wt, he1_inv, he1_conj⟩ := z221 (m := m) (p := p) P hPdet
  let evalV : MvPolynomial (Fin n) L' →ₐ[L'] z1 L' m :=
    MvPolynomial.aeval (fun k => z1.z3 (v k))
  let U_poly : Fin n → MvPolynomial (Fin n) L' :=
    fun j => ∑ k : Fin n, MvPolynomial.C (Q j k) * MvPolynomial.X k
  let B_poly : Fin n → MvPolynomial (Fin n) L' :=
    fun k => ∑ j : Fin n, MvPolynomial.C (Q j k * (β j) ^ p) * (U_poly j) ^ (p - 1)
  have hevalV_U : ∀ j : Fin n, evalV (U_poly j) = z1.z3 (u j) := by
    intro j
    simp only [U_poly, map_sum, map_mul, evalV, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      ← Algebra.smul_def, ← z1.linForm_smul, ← z1.linForm_sum, ← hu_eq_Qv j]
  have hlinForm_v : ∀ k : Fin n,
      ∑ j : Fin n, P k j • z1.z3 (u j) = z1.z3 (v k) := by
    intro k
    simp only [← z1.linForm_smul, ← z1.linForm_sum, ← hv_eq_Pu k]
  have hevalV_B : ∀ k : Fin n,
      evalV (B_poly k) = ∑ j : Fin n, P⁻¹ j k • ((β j) ^ p • (z1.z3 (u j)) ^ (p - 1)) := by
    intro k
    rw [hPinv]
    simp only [B_poly, map_sum, map_mul, map_pow, hevalV_U]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [evalV]
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← map_pow, ← map_mul, ← Algebra.smul_def, mul_smul]
  have hU_hom : ∀ j : Fin n, (U_poly j).IsHomogeneous 1 := fun j =>
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun k _ =>
      MvPolynomial.isHomogeneous_C_mul_X (Q j k) k
  have hB_hom : ∀ k : Fin n, (B_poly k).IsHomogeneous (p - 1) := fun k =>
    MvPolynomial.IsHomogeneous.sum Finset.univ _ (p - 1) fun j _ => by
      have h1 := (hU_hom j).pow (p - 1)
      rw [one_mul] at h1
      exact h1.C_mul _
  have : CharP (MvPolynomial (Fin n) L') p :=
    ⟨fun x => by
      rw [← CharP.cast_eq_zero_iff L' p x, ← map_natCast MvPolynomial.C x]
      exact ⟨fun h => MvPolynomial.C_injective (Fin n) L' (h.trans (map_zero MvPolynomial.C).symm),
             fun h => by rw [h, map_zero]⟩⟩
  have : ExpChar (MvPolynomial (Fin n) L') p := ExpChar.prime hp
  have hXB_eq : ∑ k : Fin n, MvPolynomial.X k * B_poly k = (MvPolynomial.X i₀) ^ p := by
    have h1 : ∑ k : Fin n, MvPolynomial.X k * B_poly k =
        ∑ j : Fin n, (MvPolynomial.C (β j) * U_poly j) ^ p := by
      simp_rw [B_poly, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hstep : ∑ k : Fin n, MvPolynomial.X k * (MvPolynomial.C (Q j k * (β j) ^ p) * U_poly j ^ (p - 1)) =
          (∑ k : Fin n, MvPolynomial.C (Q j k) * MvPolynomial.X k) *
            (MvPolynomial.C ((β j) ^ p) * U_poly j ^ (p - 1)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul]; ring
      rw [hstep]
      change U_poly j * (MvPolynomial.C ((β j) ^ p) * U_poly j ^ (p - 1)) = _
      rw [mul_pow, ← map_pow, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hp.one_le]
    rw [h1, ← sum_pow_char]
    refine congrArg (· ^ p) ?_
    simp_rw [U_poly, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin n,
        ∑ j : Fin n, MvPolynomial.C (β j) * (MvPolynomial.C (Q j k) * MvPolynomial.X k) =
          if k = i₀ then MvPolynomial.X i₀ else 0 := by
      intro k
      have h2 : ∑ j : Fin n, MvPolynomial.C (β j) * (MvPolynomial.C (Q j k) * MvPolynomial.X k) =
          MvPolynomial.C (∑ j : Fin n, β j * Q j k) * MvPolynomial.X k := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
      rw [h2, hβQ k]
      split_ifs with hk
      · subst hk; simp
      · simp
    simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let C_poly : Fin n → MvPolynomial (Fin n) L' := fun k =>
    B_poly k - if k = i₀ then (MvPolynomial.X i₀) ^ (p - 1) else 0
  have hC_hom : ∀ k : Fin n, (C_poly k).IsHomogeneous ((p - 2) + 1) := by
    intro k
    have hp_eq : p - 2 + 1 = p - 1 := by omega
    rw [hp_eq]
    refine (hB_hom k).sub ?_
    split_ifs
    · exact MvPolynomial.isHomogeneous_X_pow i₀ (p - 1)
    · exact MvPolynomial.isHomogeneous_zero _ _ (p - 1)
  have hC_rel : ∑ k : Fin n, MvPolynomial.X k * C_poly k = 0 := by
    simp only [C_poly, mul_sub, Finset.sum_sub_distrib, hXB_eq]
    have h2 : ∑ k : Fin n, MvPolynomial.X k *
        (if k = i₀ then (MvPolynomial.X i₀) ^ (p - 1) else (0 : MvPolynomial (Fin n) L')) =
        (MvPolynomial.X i₀) ^ p := by
      rw [Finset.sum_eq_single i₀]
      · simp [← pow_succ', Nat.sub_add_cancel hp.one_le]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [h2, sub_self]
  obtain ⟨F_poly, hF_hom, hF_eq⟩ := z194 n (p - 2) C_poly hC_hom hC_rel
  let fSq : Fin n → Fin n → z1 L' m := fun i j => -evalV (F_poly i j)
  have hfSq_hom : ∀ i j, (fSq i j).z14 (p - 2) := fun i j =>
    (z263 v (hF_hom i j)).neg
  let allPairs : List (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).toList
  obtain ⟨e2, he2_wt, he2_inv, he2_conj⟩ :=
    z123 (by omega : 2 ≤ p)
      (fun k => z1.z3 (v k))
      (fun k => evalV (B_poly k))
      fSq hfSq_hom allPairs
  let Ψ : z0 L' m n ≃ₗ[L'] z0 L' m n := e1.trans e2
  refine ⟨Ψ, fun h x hx => he2_wt h _ (he1_wt h x hx),
    fun h y hy => he1_inv h _ (he2_inv h y hy), fun x => ?_⟩
  have hconj_symm : ∀ y, Ψ (z0.z2 p u (fun i => (β i) ^ p) (Ψ.symm y)) =
      z60 (fun k => z1.z3 (v k))
              (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0) y := by
    intro y
    rw [z255]
    simp only [Ψ, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
    rw [he1_conj]
    have ha_eq : (fun k => ∑ j : Fin n, P k j • z1.z3 (u j)) =
        fun k => z1.z3 (v k) := funext hlinForm_v
    have hb_eq : (fun k => ∑ j : Fin n, P⁻¹ j k • ((β j) ^ p • (z1.z3 (u j)) ^ (p - 1))) =
        fun k => evalV (B_poly k) := funext (fun k => (hevalV_B k).symm)
    rw [ha_eq, hb_eq, he2_conj]
    have hb_final : (fun k => evalV (B_poly k) + (allPairs.map fun q : Fin n × Fin n =>
          fSq q.1 q.2 * ((if k = q.1 then z1.z3 (v q.2) else 0) -
                         (if k = q.2 then z1.z3 (v q.1) else 0))).sum) =
        fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0 := by
      funext k; apply z1.ext; intro T
      have hlist_sum : (allPairs.map fun q : Fin n × Fin n =>
          fSq q.1 q.2 * ((if k = q.1 then z1.z3 (v q.2) else 0) -
                         (if k = q.2 then z1.z3 (v q.1) else 0))).sum =
          -evalV (C_poly k) := by
        have hnd : allPairs.Nodup := Finset.nodup_toList _
        rw [← List.sum_toFinset _ hnd]
        have hfin : allPairs.toFinset = Finset.univ := by
          ext x; simp [allPairs]
        rw [hfin, Fintype.sum_prod_type, hF_eq k, map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [fSq]
        rw [map_mul, map_sub, neg_mul]
        congr 1; congr 1; congr 1
        · split_ifs <;> simp [evalV]
        · split_ifs <;> simp [evalV]
      rw [hlist_sum]
      have hdiff : evalV (B_poly k) + -evalV (C_poly k) =
          if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0 := by
        dsimp only [C_poly]
        rw [map_sub]
        split_ifs with hk
        · subst hk; simp [evalV]
        · simp
      rw [hdiff]
    rw [hb_final]
  have := hconj_symm (Ψ x)
  rwa [Ψ.symm_apply_apply] at this
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z154 {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (M : Finset (Fin m)) : Finset (Fin S.card) × Finset (Fin m') :=
  (Finset.univ.filter (fun j : Fin S.card => (eS j).1 ∈ M),
   Finset.univ.filter (fun j : Fin m' => (eI j).1 ∈ M))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z69 {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (pM : Finset (Fin S.card) × Finset (Fin m')) : Finset (Fin m) :=
  pM.1.image (fun j => (eS j).1) ∪ pM.2.image (fun j => (eI j).1)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma fiberSplitM_joinM {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (pM : Finset (Fin S.card) × Finset (Fin m')) :
    z154 eS eI (z69 eS eI pM) = pM := by
  rcases pM with ⟨M1, M2⟩
  refine Prod.ext ?_ ?_
  · ext j
    simp only [z154, z69, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨j', hj', heq⟩ | ⟨j', _, heq⟩)
      · have : j' = j := eS.injective (Subtype.ext heq)
        rwa [← this]
      · exact absurd (heq ▸ (eS j).2) (eI j').2
    · intro hj; exact Or.inl ⟨j, hj, rfl⟩
  · ext j
    simp only [z154, z69, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨j', _, heq⟩ | ⟨j', hj', heq⟩)
      · exact absurd (heq ▸ (eS j').2) (eI j).2
      · have : j' = j := eI.injective (Subtype.ext heq)
        rwa [← this]
    · intro hj; exact Or.inr ⟨j, hj, rfl⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma fiberJoinM_splitM {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (M : Finset (Fin m)) :
    z69 eS eI (z154 eS eI M) = M := by
  ext a
  simp only [z69, z154, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> exact hj
  · intro ha
    by_cases hS_a : a ∈ S
    · left; refine ⟨eS.symm ⟨a, hS_a⟩, ?_, by simp⟩; simp [ha]
    · right; refine ⟨eI.symm ⟨a, hS_a⟩, ?_, by simp⟩; simp [ha]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma fiberJoinM_card {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (M1 : Finset (Fin S.card)) (M2 : Finset (Fin m')) :
    (z69 eS eI (M1, M2)).card = M1.card + M2.card := by
  have hdisj : Disjoint (M1.image fun j => (eS j).1) (M2.image fun j => (eI j).1) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_image.mp ha1 with ⟨j1, _, rfl⟩
    rcases Finset.mem_image.mp ha2 with ⟨j2, _, heq⟩
    exact (eI j2).2 (heq ▸ (eS j1).2)
  rw [z69, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => eS.injective (Subtype.ext h)),
      Finset.card_image_of_injective _ (fun a b h => eI.injective (Subtype.ext h))]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z293 {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (M1 : Finset (Fin S.card)) (M2 : Finset (Fin m')) (J1 : Finset (Fin S.card)) :
    z69 eS eI (M1, M2) \ J1.image (fun j => (eS j).1) = z69 eS eI (M1 \ J1, M2) := by
  ext a
  simp only [z69, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩), hnot⟩
    · left; exact ⟨j, ⟨hj, fun hjJ => hnot ⟨j, hjJ, rfl⟩⟩, rfl⟩
    · right; exact ⟨j, hj, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine ⟨Or.inl ⟨j, hj.1, rfl⟩, fun ⟨j', hj', heq⟩ => ?_⟩
      have : j' = j := eS.injective (Subtype.ext heq)
      exact hj.2 (this ▸ hj')
    · refine ⟨Or.inr ⟨j, hj, rfl⟩, fun ⟨j', _, heq⟩ => ?_⟩
      exact (eI j).2 (heq ▸ (eS j').2)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z294 {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (M1 : Finset (Fin S.card)) (M2 : Finset (Fin m')) (J2 : Finset (Fin m')) :
    z69 eS eI (M1, M2) \ J2.image (fun j => (eI j).1) = z69 eS eI (M1, M2 \ J2) := by
  ext a
  simp only [z69, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩), hnot⟩
    · left; exact ⟨j, hj, rfl⟩
    · right; exact ⟨j, ⟨hj, fun hjJ => hnot ⟨j, hjJ, rfl⟩⟩, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine ⟨Or.inl ⟨j, hj, rfl⟩, fun ⟨j', _, heq⟩ => ?_⟩
      exact (eI j').2 (heq.symm ▸ (eS j).2)
    · refine ⟨Or.inr ⟨j, hj.1, rfl⟩, fun ⟨j', hj', heq⟩ => ?_⟩
      have : j' = j := eI.injective (Subtype.ext heq)
      exact hj.2 (this ▸ hj')
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z133 {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (I : Finset (Fin n)) : Finset (Fin 1) × Finset (Fin (r - 1)) × Finset (Fin (n - r)) :=
  (Finset.univ.filter (fun _ : Fin 1 => (⟨0, by omega⟩ : Fin n) ∈ I),
   Finset.univ.filter (fun j : Fin (r - 1) => (⟨1 + (j : ℕ), by omega⟩ : Fin n) ∈ I),
   Finset.univ.filter (fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n) ∈ I))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z61 {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (pI : Finset (Fin 1) × Finset (Fin (r - 1)) × Finset (Fin (n - r))) : Finset (Fin n) :=
  (if (0 : Fin 1) ∈ pI.1 then {(⟨0, by omega⟩ : Fin n)} else ∅) ∪
  pI.2.1.image (fun j : Fin (r - 1) => (⟨1 + (j : ℕ), by omega⟩ : Fin n)) ∪
  pI.2.2.image (fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma fiberSplitI_joinI {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (pI : Finset (Fin 1) × Finset (Fin (r - 1)) × Finset (Fin (n - r))) :
    z133 hr_pos hr_le (z61 hr_pos hr_le pI) = pI := by
  rcases pI with ⟨I1, I2, I3⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    simp only [z133, z61, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h1 | ⟨j, _, heq⟩) | ⟨j, _, heq⟩)
      · split_ifs at h1 with h0
        · exact h0
        · simp at h1
      · have := congrArg Fin.val heq; dsimp at this; omega
      · have := congrArg Fin.val heq; dsimp at this; omega
    · intro h0; left; left; simp [h0]
  · ext j
    simp only [z133, z61, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h1 | ⟨j', hj', heq⟩) | ⟨j', _, heq⟩)
      · split_ifs at h1 with h0
        · have := congrArg Fin.val (Finset.mem_singleton.mp h1); dsimp at this; omega
        · simp at h1
      · have : j' = j := Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        rwa [← this]
      · have := congrArg Fin.val heq; dsimp at this; omega
    · intro hj; left; right; exact ⟨j, hj, rfl⟩
  · ext j
    simp only [z133, z61, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h1 | ⟨j', _, heq⟩) | ⟨j', hj', heq⟩)
      · split_ifs at h1 with h0
        · have := congrArg Fin.val (Finset.mem_singleton.mp h1); dsimp at this; omega
        · simp at h1
      · have := congrArg Fin.val heq; dsimp at this; omega
      · have : j' = j := Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        rwa [← this]
    · intro hj; right; exact ⟨j, hj, rfl⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma fiberJoinI_splitI {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (I : Finset (Fin n)) :
    z61 hr_pos hr_le (z133 hr_pos hr_le I) = I := by
  ext k
  simp only [z61, z133, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((h1 | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
    · split_ifs at h1 with h0
      · rw [Finset.mem_singleton.mp h1]; exact h0
      · simp at h1
    · exact hj
    · exact hj
  · intro hk
    by_cases h0 : (k : ℕ) = 0
    · left; left
      have hkeq : k = ⟨0, by omega⟩ := Fin.ext h0
      rw [hkeq] at hk ⊢; simp [hk]
    · by_cases hlt : (k : ℕ) < r
      · left; right
        refine ⟨⟨(k : ℕ) - 1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        have : (⟨1 + ((k : ℕ) - 1), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        rwa [this]
      · right
        refine ⟨⟨(k : ℕ) - r, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        have : (⟨r + ((k : ℕ) - r), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        rwa [this]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma fiberJoinI_card {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (I1 : Finset (Fin 1)) (I2 : Finset (Fin (r - 1))) (I3 : Finset (Fin (n - r))) :
    (z61 hr_pos hr_le (I1, I2, I3)).card = I1.card + I2.card + I3.card := by
  have h1 : (if (0 : Fin 1) ∈ I1 then ({(⟨0, by omega⟩ : Fin n)} : Finset (Fin n)) else ∅).card = I1.card := by
    by_cases h0 : (0 : Fin 1) ∈ I1
    · have hI1 : I1 = {0} := by
        ext a; have := Subsingleton.elim a 0; subst this; simp [h0]
      rw [if_pos h0, hI1]; simp
    · have hI1 : I1 = ∅ := by
        ext a; have := Subsingleton.elim a 0; subst this; simp [h0]
      rw [if_neg h0, hI1]; simp
  have hd12 : Disjoint (if (0 : Fin 1) ∈ I1 then ({(⟨0, by omega⟩ : Fin n)} : Finset (Fin n)) else ∅)
      (I2.image fun j : Fin (r - 1) => (⟨1 + (j : ℕ), by omega⟩ : Fin n)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_image.mp ha2 with ⟨j, _, rfl⟩
    split_ifs at ha1 with h0
    · have := congrArg Fin.val (Finset.mem_singleton.mp ha1); dsimp at this; omega
    · simp at ha1
  have hd123 : Disjoint ((if (0 : Fin 1) ∈ I1 then ({(⟨0, by omega⟩ : Fin n)} : Finset (Fin n)) else ∅) ∪
      I2.image fun j : Fin (r - 1) => (⟨1 + (j : ℕ), by omega⟩ : Fin n))
      (I3.image fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n)) := by
    rw [Finset.disjoint_left]
    intro a ha12 ha3
    rcases Finset.mem_image.mp ha3 with ⟨j, _, rfl⟩
    rcases Finset.mem_union.mp ha12 with ha1 | ha2
    · split_ifs at ha1 with h0
      · have := congrArg Fin.val (Finset.mem_singleton.mp ha1); dsimp at this; omega
      · simp at ha1
    · rcases Finset.mem_image.mp ha2 with ⟨j', _, heq⟩
      have := congrArg Fin.val heq; dsimp at this; omega
  rw [z61, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, h1,
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z241 {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (I1 : Finset (Fin 1)) (I2 : Finset (Fin (r - 1))) (I3 : Finset (Fin (n - r))) :
    insert (⟨0, by omega⟩ : Fin n) (z61 hr_pos hr_le (I1, I2, I3)) =
      z61 hr_pos hr_le (insert 0 I1, I2, I3) := by
  have h0ins : (0 : Fin 1) ∈ insert 0 I1 := Finset.mem_insert_self 0 I1
  dsimp only [z61]
  rw [if_pos h0ins]
  by_cases h0 : (0 : Fin 1) ∈ I1
  · rw [if_pos h0]
    ext k; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (rfl | ((rfl | h) | h))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((rfl | h) | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr h)
  · rw [if_neg h0, Finset.empty_union]
    ext k; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (rfl | (h | h))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((rfl | h) | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z191 {p m n m' r : ℕ} [CharP L' p]
    (hp : p.Prime) (hp2 : 2 < p)
    (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (S : Finset (Fin m))
    (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (v : Fin n → Fin m → L')
    (u' : Fin (n - r) → Fin m' → L')
    (hS_supp : ∀ a : Fin m, a ∈ S ↔ v ⟨0, by omega⟩ a ≠ 0)
    (hv_W : ∀ k : Fin n, (k : ℕ) < r → ∀ a, a ∉ S → v k a = 0)
    (hv_proj : ∀ k : Fin (n - r), ∀ j : Fin m', v ⟨r + (k : ℕ), by omega⟩ (eI j).1 = u' k j)
    (b' : ℤ)
    (hC0 : ∀ h < b', z8 p (z0.z2 p u' (fun _ => (0 : L'))) h) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let v_out : Fin n → Fin m → L' := fun k a => if a ∈ S then 0 else v k a
    let D_0 : z0 L' m n →ₗ[L'] z0 L' m n :=
      z0.mulALin (z1.z3 (v i₀)) ∘ₗ z0.eps i₀ +
      z0.mulALin ((z1.z3 (v i₀)) ^ (p - 1)) ∘ₗ z0.iota i₀ +
      ∑ k : Fin n, if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0
    ∀ h < (S.card : ℤ) + b', z8 p D_0 h := by
  intro i₀ v_out D_0
  let Lvec : Fin m → L' := v i₀
  have hLvec_zero_out : ∀ a, a ∉ S → Lvec a = 0 := fun a ha => by
    by_contra hne; exact ha ((hS_supp a).mpr hne)
  have hv_out_lt : ∀ k : Fin n, (k : ℕ) < r → v_out k = 0 := by
    intro k hk; ext a; simp only [v_out, Pi.zero_apply]
    split_ifs with ha
    · rfl
    · exact hv_W k hk a ha
  let eS : Fin S.card ≃ {a : Fin m // a ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let vS : Fin S.card → L' := fun j => Lvec (eS j).1
  have hvS : ∀ j : Fin S.card, vS j ≠ 0 := fun j => (hS_supp (eS j).1).mp (eS j).2
  let C_one : z22 L' p (Finset (Fin S.card) × Finset (Fin 1)) :=
    z127 hp (fun (_ : Fin 1) => vS) (fun _ => (1 : L'))
  let C_mid : z22 L' p (Finset (Fin (r - 1))) := z193 p (r - 1)
  let C_zero : z22 L' p (Finset (Fin m') × Finset (Fin (n - r))) :=
    z127 hp u' (fun _ => (0 : L'))
  let C_tot := z135 C_one (z135 C_mid C_zero)
  let splitM := z154 eS eI
  let joinM := z69 eS eI
  have hsplit_join_M : ∀ pM, splitM (joinM pM) = pM := fiberSplitM_joinM eS eI
  have hjoin_split_M : ∀ M, joinM (splitM M) = M := fiberJoinM_splitM eS eI
  let splitI := z133 hr_pos hr_le
  let joinI := z61 hr_pos hr_le
  have hsplit_join_I : ∀ pI, splitI (joinI pI) = pI := fiberSplitI_joinI hr_pos hr_le
  have hjoin_split_I : ∀ I, joinI (splitI I) = I := fiberJoinI_splitI hr_pos hr_le
  let idxEquiv : (Finset (Fin m) × Finset (Fin n)) ≃
      ((Finset (Fin S.card) × Finset (Fin 1)) ×
       (Finset (Fin (r - 1)) × (Finset (Fin m') × Finset (Fin (n - r))))) :=
    { toFun := fun q => (((splitM q.1).1, (splitI q.2).1),
                         ((splitI q.2).2.1, ((splitM q.1).2, (splitI q.2).2.2)))
      invFun := fun t => (joinM (t.1.1, t.2.2.1), joinI (t.1.2, t.2.1, t.2.2.2))
      left_inv := fun ⟨M, I⟩ => Prod.ext (hjoin_split_M M) (hjoin_split_I I)
      right_inv := fun ⟨⟨M1, I1⟩, ⟨I2, ⟨M2, I3⟩⟩⟩ => by
        have hM := hsplit_join_M (M1, M2)
        have hI := hsplit_join_I (I1, I2, I3)
        simp only [hM, hI] }
  have hcard_joinM : ∀ M1 M2, (joinM (M1, M2)).card = M1.card + M2.card := fiberJoinM_card eS eI
  have hcard_joinI : ∀ I1 I2 I3, (joinI (I1, I2, I3)).card = I1.card + I2.card + I3.card :=
    fiberJoinI_card hr_pos hr_le
  have hwt_idx : ∀ q, C_tot.wt (idxEquiv q) = z0.z18 p q.1 q.2 := by
    intro ⟨M, I⟩
    have hM := hcard_joinM (splitM M).1 (splitM M).2
    rw [hjoin_split_M M] at hM
    have hI := hcard_joinI (splitI I).1 (splitI I).2.1 (splitI I).2.2
    rw [hjoin_split_I I] at hI
    change z0.z18 p (splitM M).1 (splitI I).1 +
      (((p : ℤ) - 2) * ((splitI I).2.1.card : ℤ) +
        z0.z18 p (splitM M).2 (splitI I).2.2) = z0.z18 p M I
    unfold z0.z18
    rw [hM, hI]; push_cast; ring
  let T_eq : z0 L' m n ≃ₗ[L']
      (((Finset (Fin S.card) × Finset (Fin 1)) ×
        (Finset (Fin (r - 1)) × (Finset (Fin m') × Finset (Fin (n - r))))) → L') :=
    LinearEquiv.funCongrLeft L' L' idxEquiv.symm
  have hjoinM_sdiff_S : ∀ M1 M2 J1, J1 ⊆ M1 →
      joinM (M1, M2) \ J1.image (fun j => (eS j).1) = joinM (M1 \ J1, M2) :=
    fun M1 M2 J1 _ => z293 eS eI M1 M2 J1
  have hjoinM_sdiff_I : ∀ M1 M2 J2, J2 ⊆ M2 →
      joinM (M1, M2) \ J2.image (fun j => (eI j).1) = joinM (M1, M2 \ J2) :=
    fun M1 M2 J2 _ => z294 eS eI M1 M2 J2
  have hTeq_conj : ∀ x : z0 L' m n, T_eq (D_0 x) = C_tot.d (T_eq x) := by
    intro x
    ext ⟨⟨M1, I1⟩, ⟨I2, ⟨M2, I3⟩⟩⟩
    let M := joinM (M1, M2)
    let I := joinI (I1, I2, I3)
    have hTeq_apply : ∀ (y : z0 L' m n) M1' I1' I2' M2' I3',
        T_eq y ((M1', I1'), (I2', (M2', I3'))) = y (joinM (M1', M2'), joinI (I1', I2', I3')) :=
      fun _ _ _ _ _ _ => rfl
    rw [hTeq_apply]
    have hRHS : C_tot.d (T_eq x) ((M1, I1), (I2, (M2, I3))) =
        (z0.mulA (z1.z3 vS) (z0.eps 0 (fun p => T_eq x (p, (I2, (M2, I3))))) (M1, I1) +
         z0.mulA ((z1.z3 vS) ^ (p - 1)) (z0.iota 0 (fun p => T_eq x (p, (I2, (M2, I3))))) (M1, I1)) +
        (bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
          ∑ k : Fin (n - r),
            z0.mulA (z1.z3 (u' k)) (z0.eps k (fun p => T_eq x ((M1, I1), (I2, p)))) (M2, I3) := by
      change C_one.d (fun p => T_eq x (p, (I2, (M2, I3)))) (M1, I1) +
        (bSign (C_one.par (M1, I1)) : L') *
          (0 + (bSign (C_mid.par I2) : L') * C_zero.d (fun p => T_eq x ((M1, I1), (I2, p))) (M2, I3)) = _
      rw [zero_add, ← mul_assoc]
      congr 1
      · dsimp only [C_one, z127]
        rw [z0.z21]
        simp
      · congr 1
        dsimp only [C_zero, z127]
        rw [z0.z21]
        simp [Finset.sum_apply]
    rw [hRHS]
    have hLHS : D_0 x (M, I) =
        (z0.mulA (z1.z3 Lvec) (z0.eps i₀ x) (M, I) +
         z0.mulA ((z1.z3 Lvec) ^ (p - 1)) (z0.iota i₀ x) (M, I)) +
        ∑ k : Fin (n - r),
          z0.mulA (z1.z3 (v_out ⟨r + (k : ℕ), by omega⟩))
            (z0.eps ⟨r + (k : ℕ), by omega⟩ x) (M, I) := by
      dsimp only [D_0]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        z0.z80, Pi.add_apply, Finset.sum_apply]
      congr 1
      have hterm0 : ∀ k : Fin n, (k : ℕ) < r →
          (if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0) x (M, I) = 0 := by
        intro k hk
        split_ifs
        · change z0.mulA (z1.z3 (v_out k)) (z0.eps k x) (M, I) = 0
          rw [hv_out_lt k hk]
          have h0 : z1.z3 (0 : Fin m → L') = 0 := by
            apply z1.ext; intro T; simp [z1.z93]
          rw [h0, z0.z54]; rfl
        · rfl
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => (k : ℕ) < r)]
      rw [Finset.sum_eq_zero (fun k hk => hterm0 k (Finset.mem_filter.mp hk).2), zero_add]
      symm
      refine Finset.sum_nbij
        (fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro j _; simp
      · intro a _ b _ hab
        ext; have := congrArg Fin.val hab; dsimp at this; omega
      · intro k hk
        have hge := (Finset.mem_filter.mp hk).2
        exact ⟨⟨(k : ℕ) - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro j _
        have hne : (⟨r + (j : ℕ), by omega⟩ : Fin n) ≠ i₀ := fun h => by
          have := congrArg Fin.val h; dsimp [i₀] at this; omega
        rw [if_pos hne]; rfl
    rw [hLHS]
    have hLvec_pow_match : ∀ (d : ℕ) (g : Finset (Fin m) → L'),
        ∑ J ∈ M.powerset, ((z1.z3 Lvec) ^ d).coeff J * g (M \ J) =
        ∑ J1 ∈ M1.powerset, ((z1.z3 vS) ^ d).coeff J1 * g (joinM (M1 \ J1, M2)) := by
      intro d g
      have hsub : M1.powerset.image (fun J1 => J1.image fun j => (eS j).1) ⊆ M.powerset := by
        intro J hJ
        rcases Finset.mem_image.mp hJ with ⟨J1, hJ1, rfl⟩
        rw [Finset.mem_powerset] at hJ1 ⊢
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hJ1 hj, rfl⟩)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun J1 hJ1 => ?_
          rw [hjoinM_sdiff_S M1 M2 J1 (Finset.mem_powerset.mp hJ1)]
          congr 1
          rw [z1.z42, z1.z42]
          have hinj : Function.Injective (fun j : Fin S.card => (eS j).1) :=
            fun a b h => eS.injective (Subtype.ext h)
          rw [Finset.card_image_of_injective _ hinj, Finset.prod_image (fun a _ b _ h => hinj h)]
        · intro A _ B _ hAB
          dsimp only at hAB
          ext j
          have hmem : (eS j).1 ∈ A.image (fun j => (eS j).1) ↔ (eS j).1 ∈ B.image (fun j => (eS j).1) := by
            rw [hAB]
          simp only [Finset.mem_image] at hmem
          constructor
          · intro hj
            rcases hmem.mp ⟨j, hj, rfl⟩ with ⟨j', hj', heq⟩
            rwa [← eS.injective (Subtype.ext heq)]
          · intro hj
            rcases hmem.mpr ⟨j, hj, rfl⟩ with ⟨j', hj', heq⟩
            rwa [← eS.injective (Subtype.ext heq)]
      · intro J hJ hnot
        rw [z1.z42]
        split_ifs with hcard
        · by_cases hJS : ∀ a ∈ J, a ∈ S
          · exfalso
            let J1 : Finset (Fin S.card) := Finset.univ.filter (fun j => (eS j).1 ∈ J)
            have hJ1_sub : J1 ⊆ M1 := by
              intro j hj
              have hJM : (eS j).1 ∈ M := Finset.mem_powerset.mp hJ (Finset.mem_filter.mp hj).2
              have hsp := hsplit_join_M (M1, M2)
              have hj1 : j ∈ (splitM M).1 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hJM⟩
              simpa [M, hsp] using hj1
            have hJeq : J1.image (fun j => (eS j).1) = J := by
              ext a
              simp only [Finset.mem_image, J1, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨j, hj, rfl⟩; exact hj
              · intro ha; exact ⟨eS.symm ⟨a, hJS a ha⟩, by simp [ha], by simp⟩
            exact hnot (Finset.mem_image.mpr ⟨J1, Finset.mem_powerset.mpr hJ1_sub, hJeq⟩)
          · push_neg at hJS
            obtain ⟨a, haJ, haS⟩ := hJS
            rw [Finset.prod_eq_zero haJ (hLvec_zero_out a haS), mul_zero, zero_mul]
        · rw [zero_mul]
    have hsign_i0 : z0.extSign i₀ I = 1 := by
      unfold z0.extSign
      have : I.filter (· < i₀) = ∅ := by ext k; simp [i₀, Fin.lt_def]
      rw [this, Finset.card_empty, pow_zero]
    have hsign_0 : z0.extSign (0 : Fin 1) I1 = 1 := by
      unfold z0.extSign
      have : I1.filter (· < (0 : Fin 1)) = ∅ := by ext k; simp
      rw [this, Finset.card_empty, pow_zero]
    have hi0_mem : i₀ ∈ I ↔ (0 : Fin 1) ∈ I1 := by
      have hsp := congrArg Prod.fst (hsplit_join_I (I1, I2, I3))
      change (Finset.univ.filter fun _ : Fin 1 => i₀ ∈ I) = I1 at hsp
      have h0 := Finset.ext_iff.mp hsp 0
      rw [Finset.mem_filter] at h0
      exact ⟨fun h => h0.mp ⟨Finset.mem_univ 0, h⟩, fun h => (h0.mpr h).2⟩
    have hi0_erase : I.erase i₀ = joinI (I1.erase 0, I2, I3) := by
      ext k
      simp only [I, joinI, z61, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hne, (h1 | h2) | h3⟩
        · split_ifs at h1 with h0
          · exact absurd (Finset.mem_singleton.mp h1) hne
          · simp at h1
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
      · rintro ((h1 | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
        · simp at h1
        · exact ⟨fun h => by have := congrArg Fin.val h; dsimp [i₀] at this; omega,
            Or.inl (Or.inr ⟨j, hj, rfl⟩)⟩
        · exact ⟨fun h => by have := congrArg Fin.val h; dsimp [i₀] at this; omega,
            Or.inr ⟨j, hj, rfl⟩⟩
    have hi0_insert : insert i₀ I = joinI (insert 0 I1, I2, I3) :=
      z241 hr_pos hr_le I1 I2 I3
    congr 1
    · congr 1
      · simp only [z0.z35]
        have h1 := hLvec_pow_match 1 (fun M' => z0.eps i₀ x (M', I))
        simp only [pow_one] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun J1 _ => ?_
        congr 1
        simp only [z0.eps_apply, hsign_i0, hsign_0, Int.cast_one, one_mul, hi0_mem, hi0_erase]
        rfl
      · simp only [z0.z35]
        rw [hLvec_pow_match (p - 1) (fun M' => z0.iota i₀ x (M', I))]
        refine Finset.sum_congr rfl fun J1 _ => ?_
        congr 1
        simp only [z0.z52, hsign_i0, hsign_0, Int.cast_one, one_mul, hi0_mem, hi0_insert]
        rfl
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      let kf : Fin n := ⟨r + (k : ℕ), by omega⟩
      have hkf_mem : kf ∈ I ↔ k ∈ I3 := by
        have hsp := congrArg (fun t => t.2.2) (hsplit_join_I (I1, I2, I3))
        change (Finset.univ.filter fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n) ∈ I) = I3 at hsp
        have := Finset.ext_iff.mp hsp k
        simpa [kf] using this
      have hkf_erase : I.erase kf = joinI (I1, I2, I3.erase k) := by
        ext a
        simp only [I, joinI, z61, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hne, (h1 | h2) | ⟨j, hj, rfl⟩⟩
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · right
            refine ⟨j, ⟨fun hjk => hne (by subst hjk; rfl), hj⟩, rfl⟩
        · rintro ((h1 | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
          · refine ⟨?_, Or.inl (Or.inl h1)⟩
            split_ifs at h1 with h0
            · intro heq; rw [Finset.mem_singleton.mp h1] at heq
              have := congrArg Fin.val heq; dsimp [kf] at this; omega
            · simp at h1
          · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [kf] at this; omega,
              Or.inl (Or.inr ⟨j, hj, rfl⟩)⟩
          · exact ⟨fun heq => hj.1 (Fin.ext (by have := congrArg Fin.val heq; dsimp [kf] at this; omega)),
              Or.inr ⟨j, hj.2, rfl⟩⟩
      have hsign_kf : (z0.extSign kf I : L') =
          (bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
            (z0.extSign k I3 : L') := by
        have hfilt : I.filter (· < kf) = joinI (I1, I2, I3.filter (· < k)) := by
          ext a
          simp only [I, joinI, z61, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨((h1 | h2) | ⟨j, hj, rfl⟩), hlt⟩
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
            · right
              refine ⟨j, ⟨hj, ?_⟩, rfl⟩
              rw [Fin.lt_def] at hlt ⊢; dsimp [kf] at hlt; omega
          · rintro ((h1 | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
            · refine ⟨Or.inl (Or.inl h1), ?_⟩
              split_ifs at h1 with h0
              · rw [Finset.mem_singleton.mp h1, Fin.lt_def]; dsimp [kf]; omega
              · simp at h1
            · refine ⟨Or.inl (Or.inr ⟨j, hj, rfl⟩), ?_⟩
              rw [Fin.lt_def]; dsimp [kf]; omega
            · refine ⟨Or.inr ⟨j, hj.1, rfl⟩, ?_⟩
              have hjk := hj.2
              rw [Fin.lt_def] at hjk ⊢; dsimp [kf]; omega
        have hcard : (I.filter (· < kf)).card = I1.card + I2.card + (I3.filter (· < k)).card := by
          rw [hfilt, hcard_joinI]
        have hbSign_pow : ∀ d : ℕ, ((-1 : L') ^ d) = (bSign (decide (d % 2 = 1)) : L') := by
          intro d
          rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
          · have hmod : d % 2 = 0 := by omega
            simp only [bSign, hmod, show ¬(0 = 1) by decide, decide_false]
            rw [ht, ← two_mul, pow_mul]; norm_num
          · have hmod : d % 2 = 1 := by omega
            simp only [bSign, hmod, decide_true, ite_true]
            rw [ht, pow_succ, pow_mul]; norm_num
        unfold z0.extSign
        rw [hcard, Int.cast_pow, Int.cast_pow, Int.cast_neg, Int.cast_one,
            pow_add, pow_add, hbSign_pow I1.card, hbSign_pow I2.card]
      simp only [z0.z35, Finset.mul_sum]
      have hsub : M2.powerset.image (fun J2 => J2.image fun j => (eI j).1) ⊆ M.powerset := by
        intro J hJ
        rcases Finset.mem_image.mp hJ with ⟨J2, hJ2, rfl⟩
        rw [Finset.mem_powerset] at hJ2 ⊢
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hJ2 hj, rfl⟩)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun J2 hJ2 => ?_
          rw [hjoinM_sdiff_I M1 M2 J2 (Finset.mem_powerset.mp hJ2)]
          have hcoeff_eq : (z1.z3 (v_out kf)).coeff (J2.image fun j => (eI j).1) =
              (z1.z3 (u' k)).coeff J2 := by
            have hinj : Function.Injective (fun j : Fin m' => (eI j).1) :=
              fun a b h => eI.injective (Subtype.ext h)
            by_cases h1 : J2.card = 1
            · obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp h1
              simp only [Finset.image_singleton, z1.z24, v_out,
                if_neg (eI l).2]
              exact hv_proj k l
            · have h1' : (J2.image fun j => (eI j).1).card ≠ 1 := by
                rwa [Finset.card_image_of_injective _ hinj]
              rw [z1.z7 _ h1',
                  z1.z7 _ h1]
          rw [hcoeff_eq]
          dsimp only [kf] at hkf_mem hkf_erase hsign_kf
          simp only [z0.eps_apply, hkf_mem, hkf_erase, hsign_kf]
          split_ifs
          · change (z1.z3 (u' k)).coeff J2 *
              ((bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
                (z0.extSign k I3 : L') * x (joinM (M1, M2 \ J2), joinI (I1, I2, I3.erase k))) =
              (bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
              ((z1.z3 (u' k)).coeff J2 *
                ((z0.extSign k I3 : L') * x (joinM (M1, M2 \ J2), joinI (I1, I2, I3.erase k))))
            ring
          · ring
        · intro A _ B _ hAB
          dsimp only at hAB
          ext j
          have hmem : (eI j).1 ∈ A.image (fun j => (eI j).1) ↔ (eI j).1 ∈ B.image (fun j => (eI j).1) := by
            rw [hAB]
          simp only [Finset.mem_image] at hmem
          constructor
          · intro hj
            rcases hmem.mp ⟨j, hj, rfl⟩ with ⟨j', hj', heq⟩
            rwa [← eI.injective (Subtype.ext heq)]
          · intro hj
            rcases hmem.mpr ⟨j, hj, rfl⟩ with ⟨j', hj', heq⟩
            rwa [← eI.injective (Subtype.ext heq)]
      · intro J hJ hnot
        by_cases hcard : J.card = 1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
          rw [z1.z24]
          by_cases haS : a ∈ S
          · simp [v_out, haS]
          · exfalso
            let l : Fin m' := eI.symm ⟨a, haS⟩
            have hlM2 : ({l} : Finset (Fin m')) ⊆ M2 := by
              rw [Finset.singleton_subset_iff]
              have haM : a ∈ M := Finset.mem_powerset.mp hJ (Finset.mem_singleton_self a)
              have hsp := hsplit_join_M (M1, M2)
              have hl2 : l ∈ (splitM M).2 := Finset.mem_filter.mpr ⟨Finset.mem_univ l, by simpa [l] using haM⟩
              simpa [M, hsp] using hl2
            have himg : ({l} : Finset (Fin m')).image (fun j => (eI j).1) = {a} := by
              simp [l]
            exact hnot (Finset.mem_image.mpr ⟨{l}, Finset.mem_powerset.mpr hlM2, himg⟩)
        · rw [z1.z7 _ hcard, zero_mul]
  have hC1_van : ∀ h' < (S.card : ℤ), C_one.Vanishes h' := fun h' hh' x hx_wt hx_cyc => by
    obtain ⟨y, hy_wt, hy_eq⟩ :=
      z267 hp hp2 vS hvS h' hh' x ⟨fun M I hne => hx_wt (M, I) hne, hx_cyc⟩
    exact ⟨y, fun ⟨M, I⟩ hne => hy_wt M I hne, hy_eq⟩
  have hC2_van : ∀ h' < (0 : ℤ), C_mid.Vanishes h' := z182 hp2
  have hC3_van : ∀ h' < b', C_zero.Vanishes h' := fun h' hh' x hx_wt hx_cyc => by
    obtain ⟨y, hy_wt, hy_eq⟩ :=
      hC0 h' hh' x ⟨fun M I hne => hx_wt (M, I) hne, hx_cyc⟩
    exact ⟨y, fun ⟨M, I⟩ hne => hy_wt M I hne, hy_eq⟩
  have hC23_van : ∀ h' < (0 : ℤ) + b', (z135 C_mid C_zero).Vanishes h' :=
    z183 C_mid C_zero 0 b' hC2_van hC3_van
  have hCtot_van : ∀ h' < (S.card : ℤ) + ((0 : ℤ) + b'), C_tot.Vanishes h' :=
    z183 C_one (z135 C_mid C_zero) (S.card : ℤ) (0 + b') hC1_van hC23_van
  intro h hh x ⟨hx_wt, hx_cyc⟩
  have hTx_wt : ∀ t, C_tot.wt t ≠ h → T_eq x t = 0 := by
    intro t ht
    change x (idxEquiv.symm t) = 0
    apply hx_wt (idxEquiv.symm t).1 (idxEquiv.symm t).2
    rw [← hwt_idx (idxEquiv.symm t), idxEquiv.apply_symm_apply]
    exact ht
  have hTx_cyc : C_tot.d (T_eq x) = 0 := by
    rw [← hTeq_conj x, hx_cyc, map_zero]
  obtain ⟨y, hy_wt, hy_eq⟩ := hCtot_van h (by omega) (T_eq x) hTx_wt hTx_cyc
  refine ⟨T_eq.symm y, ?_, ?_⟩
  · intro M I hne
    change y (idxEquiv (M, I)) = 0
    apply hy_wt (idxEquiv (M, I))
    rw [hwt_idx (M, I)]
    exact hne
  · apply T_eq.injective
    rw [hTeq_conj, T_eq.apply_symm_apply, hy_eq]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z179 {p m n : ℕ}
    (hp2 : 2 < p)
    (S : Finset (Fin m)) (i₀ : Fin n)
    (v : Fin n → Fin m → L')
    (hLvec_out : ∀ a, a ∉ S → v i₀ a = 0)
    (hDstd_sq : ∀ y : z0 L' m n,
      z60 (fun k => z1.z3 (v k))
              (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0)
        (z60 (fun k => z1.z3 (v k))
                 (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0) y) = 0)
    (hDstd_wt : ∀ h' (y : z0 L' m n), z0.z6 p h' y →
      z0.z6 p (h' + (p : ℤ))
        (z60 (fun k => z1.z3 (v k))
                 (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0) y))
    {h : ℤ}
    (hD0_van :
      let v_out : Fin n → Fin m → L' := fun k a => if a ∈ S then 0 else v k a
      let D_0 : z0 L' m n →ₗ[L'] z0 L' m n :=
        z0.mulALin (z1.z3 (v i₀)) ∘ₗ z0.eps i₀ +
        z0.mulALin ((z1.z3 (v i₀)) ^ (p - 1)) ∘ₗ z0.iota i₀ +
        ∑ k : Fin n, if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0
      z8 p D_0 h) :
    z8 p
      (z60 (fun k => z1.z3 (v k))
               (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0)) h := by
  let Lvec : Fin m → L' := v i₀
  have hLvec_out' : ∀ a, a ∉ S → Lvec a = 0 := hLvec_out
  let v_in : Fin n → Fin m → L' := fun k a => if a ∈ S then v k a else 0
  let v_out : Fin n → Fin m → L' := fun k a => if a ∈ S then 0 else v k a
  let D_std : z0 L' m n →ₗ[L'] z0 L' m n :=
    z60 (fun k => z1.z3 (v k))
            (fun k => if k = i₀ then (z1.z3 Lvec) ^ (p - 1) else 0)
  let D_0 : z0 L' m n →ₗ[L'] z0 L' m n :=
    z0.mulALin (z1.z3 Lvec) ∘ₗ z0.eps i₀ +
    z0.mulALin ((z1.z3 Lvec) ^ (p - 1)) ∘ₗ z0.iota i₀ +
    ∑ k : Fin n, if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0
  let D_plus : z0 L' m n →ₗ[L'] z0 L' m n :=
    ∑ k : Fin n, if k ≠ i₀ then z0.mulALin (z1.z3 (v_in k)) ∘ₗ z0.eps k else 0
  have hv_split : ∀ k : Fin n, z1.z3 (v k) =
      z1.z3 (v_out k) + z1.z3 (v_in k) := by
    intro k
    rw [← z1.linForm_add]
    congr 1; ext a; simp only [Pi.add_apply, v_out, v_in]; split_ifs <;> simp
  have hD_std_split : D_std = D_0 + D_plus := by
    refine LinearMap.ext fun x => ?_
    dsimp only [D_std, D_0, D_plus]
    rw [z84]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      z0.z80]
    have hsplit : ∀ k : Fin n,
        z0.mulA (z1.z3 (v k)) (z0.eps k x) +
          z0.mulA (if k = i₀ then (z1.z3 Lvec) ^ (p - 1) else 0) (z0.iota k x) =
        (if k = i₀ then z0.mulA (z1.z3 Lvec) (z0.eps i₀ x) +
          z0.mulA ((z1.z3 Lvec) ^ (p - 1)) (z0.iota i₀ x) else 0) +
        (if k ≠ i₀ then z0.mulA (z1.z3 (v_out k)) (z0.eps k x) else 0) +
        (if k ≠ i₀ then z0.mulA (z1.z3 (v_in k)) (z0.eps k x) else 0) := by
      intro k
      by_cases hk : k = i₀
      · subst hk; simp [Lvec]
      · simp only [hk, ite_false, ne_eq, not_false_eq_true, ite_true, zero_add,
          z0.z54, add_zero, hv_split k, z0.z79]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hsum1 : (∑ k : Fin n, (if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0) x) =
        ∑ k : Fin n, if k ≠ i₀ then z0.mulA (z1.z3 (v_out k)) (z0.eps k x) else 0 := by
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
    have hsum2 : (∑ k : Fin n, (if k ≠ i₀ then z0.mulALin (z1.z3 (v_in k)) ∘ₗ z0.eps k else 0) x) =
        ∑ k : Fin n, if k ≠ i₀ then z0.mulA (z1.z3 (v_in k)) (z0.eps k x) else 0 := by
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
    rw [hsum1, hsum2]
  have hD0_filProj : ∀ (f : ℤ) (x : z0 L' m n),
      filProj (L' := L') p S i₀ (f + (p : ℤ)) (D_0 x) = D_0 (filProj (L' := L') p S i₀ f x) := by
    intro f x
    ext ⟨M, I⟩
    rw [z63]
    dsimp only [D_0]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      z0.z80, Pi.add_apply, Finset.sum_apply]
    have h1 : (if filDeg p S i₀ M I = f + (p : ℤ) then
          z0.mulA (z1.z3 Lvec) (z0.eps i₀ x) (M, I) else 0) =
        z0.mulA (z1.z3 Lvec) (z0.eps i₀ (filProj (L' := L') p S i₀ f x)) (M, I) := by
      simp only [z0.z35, z0.eps_apply, z63]
      by_cases hf : filDeg p S i₀ M I = f + (p : ℤ)
      · rw [if_pos hf]
        refine Finset.sum_congr rfl fun J hJ => ?_
        by_cases hJ1 : J.card = 1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ1
          rw [z1.z24]
          by_cases haS : a ∈ S
          · split_ifs with hi hdeg
            · rfl
            · exfalso; apply hdeg
              have haM : a ∈ M := Finset.mem_powerset.mp hJ (Finset.mem_singleton_self a)
              have hcap : (M \ {a}) ∩ S = (M ∩ S).erase a := by
                ext b; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
              have hcard_cap : ((M \ {a}) ∩ S).card + 1 = (M ∩ S).card := by
                rw [hcap]; exact Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨haM, haS⟩)
              have herase : (I.erase i₀).erase i₀ = I.erase i₀ := Finset.erase_idem
              have hnot : i₀ ∉ I.erase i₀ := Finset.notMem_erase i₀ I
              unfold filDeg at hf ⊢
              rw [if_pos hi] at hf
              rw [if_neg hnot, herase]
              omega
            · rfl
          · rw [hLvec_out' a haS, zero_mul, zero_mul]
        · rw [z1.z7 _ hJ1, zero_mul, zero_mul]
      · rw [if_neg hf]
        symm
        refine Finset.sum_eq_zero fun J hJ => ?_
        by_cases hJ1 : J.card = 1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ1
          rw [z1.z24]
          by_cases haS : a ∈ S
          · split_ifs with hi hdeg
            · exfalso; apply hf
              have haM : a ∈ M := Finset.mem_powerset.mp hJ (Finset.mem_singleton_self a)
              have hcap : (M \ {a}) ∩ S = (M ∩ S).erase a := by
                ext b; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
              have hcard_cap : ((M \ {a}) ∩ S).card + 1 = (M ∩ S).card := by
                rw [hcap]; exact Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨haM, haS⟩)
              have herase : (I.erase i₀).erase i₀ = I.erase i₀ := Finset.erase_idem
              have hnot : i₀ ∉ I.erase i₀ := Finset.notMem_erase i₀ I
              unfold filDeg at hdeg ⊢
              rw [if_neg hnot, herase] at hdeg
              rw [if_pos hi]
              omega
            · simp
            · simp
          · rw [hLvec_out' a haS, zero_mul]
        · rw [z1.z7 _ hJ1, zero_mul]
    have h2 : (if filDeg p S i₀ M I = f + (p : ℤ) then
          z0.mulA ((z1.z3 Lvec) ^ (p - 1)) (z0.iota i₀ x) (M, I) else 0) =
        z0.mulA ((z1.z3 Lvec) ^ (p - 1)) (z0.iota i₀ (filProj (L' := L') p S i₀ f x)) (M, I) := by
      simp only [z0.z35, z0.z52, z63]
      have hfil_shift : ∀ J ∈ M.powerset, J.card = p - 1 → J ⊆ S → i₀ ∉ I →
          filDeg p S i₀ (M \ J) (insert i₀ I) + (p : ℤ) = filDeg p S i₀ M I := by
        intro J hJ hJcard hJS hi
        have hJsubM : J ⊆ M := Finset.mem_powerset.mp hJ
        have hJsubCap : J ⊆ M ∩ S := Finset.subset_inter hJsubM hJS
        have hcap : (M \ J) ∩ S = (M ∩ S) \ J := by
          ext b; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hcard_cap : ((M \ J) ∩ S).card + J.card = (M ∩ S).card := by
          rw [hcap]; exact Finset.card_sdiff_add_card_eq_card hJsubCap
        have hins : i₀ ∈ insert i₀ I := Finset.mem_insert_self i₀ I
        have herase : (insert i₀ I).erase i₀ = I.erase i₀ := by
          rw [Finset.erase_insert hi, Finset.erase_eq_of_notMem hi]
        unfold filDeg
        rw [if_pos hins, if_neg hi, herase]
        omega
      by_cases hf : filDeg p S i₀ M I = f + (p : ℤ)
      · rw [if_pos hf]
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [z1.z42]
        by_cases hJcard : J.card = p - 1
        · rw [if_pos hJcard]
          by_cases hJS : J ⊆ S
          · by_cases hi : i₀ ∉ I
            · rw [if_pos hi, if_pos hi]
              have hdeg : filDeg p S i₀ (M \ J) (insert i₀ I) = f := by
                have := hfil_shift J hJ hJcard hJS hi
                omega
              rw [if_pos hdeg]
            · rw [if_neg hi, if_neg hi]
          · rw [Finset.not_subset] at hJS
            obtain ⟨a, haJ, haS⟩ := hJS
            rw [Finset.prod_eq_zero haJ (hLvec_out' a haS), mul_zero, zero_mul, zero_mul]
        · rw [if_neg hJcard, zero_mul, zero_mul]
      · rw [if_neg hf]
        symm
        refine Finset.sum_eq_zero fun J hJ => ?_
        rw [z1.z42]
        by_cases hJcard : J.card = p - 1
        · rw [if_pos hJcard]
          by_cases hJS : J ⊆ S
          · by_cases hi : i₀ ∉ I
            · rw [if_pos hi]
              have hdeg : filDeg p S i₀ (M \ J) (insert i₀ I) ≠ f := by
                intro heq; apply hf
                have := hfil_shift J hJ hJcard hJS hi
                omega
              rw [if_neg hdeg, mul_zero, mul_zero]
            · rw [if_neg hi, mul_zero]
          · rw [Finset.not_subset] at hJS
            obtain ⟨a, haJ, haS⟩ := hJS
            rw [Finset.prod_eq_zero haJ (hLvec_out' a haS), mul_zero, zero_mul]
        · rw [if_neg hJcard, zero_mul]
    have h3 : (if filDeg p S i₀ M I = f + (p : ℤ) then
          ∑ k : Fin n, (if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0) x (M, I) else 0) =
        ∑ k : Fin n, (if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0)
          (filProj (L' := L') p S i₀ f x) (M, I) := by
      have hite_sum : (if filDeg p S i₀ M I = f + (p : ℤ) then
            ∑ k : Fin n, (if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0) x (M, I) else 0) =
          ∑ k : Fin n, if filDeg p S i₀ M I = f + (p : ℤ) then
            (if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0) x (M, I) else 0 := by
        split_ifs <;> simp
      rw [hite_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ≠ i₀
      · rw [if_pos hk]
        change (if filDeg p S i₀ M I = f + (p : ℤ) then
          z0.mulA (z1.z3 (v_out k)) (z0.eps k x) (M, I) else 0) =
          z0.mulA (z1.z3 (v_out k)) (z0.eps k (filProj (L' := L') p S i₀ f x)) (M, I)
        simp only [z0.z35, z0.eps_apply, z63]
        have hfil_out : ∀ a : Fin m, a ∉ S → k ∈ I →
            filDeg p S i₀ (M \ {a}) (I.erase k) + (p : ℤ) = filDeg p S i₀ M I := by
          intro a haS hkI
          have hcap : (M \ {a}) ∩ S = M ∩ S := by
            ext b; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hbM, _⟩, hbS⟩; exact ⟨hbM, hbS⟩
            · rintro ⟨hbM, hbS⟩; exact ⟨⟨hbM, fun hba => haS (hba ▸ hbS)⟩, hbS⟩
          have hi0_iff : i₀ ∈ I.erase k ↔ i₀ ∈ I := by
            simp [Finset.mem_erase, hk.symm]
          have herase_comm : (I.erase k).erase i₀ = (I.erase i₀).erase k := Finset.erase_right_comm
          have hk_in : k ∈ I.erase i₀ := Finset.mem_erase.mpr ⟨hk, hkI⟩
          have hcard_er : ((I.erase k).erase i₀).card + 1 = (I.erase i₀).card := by
            rw [herase_comm]; exact Finset.card_erase_add_one hk_in
          unfold filDeg
          rw [hcap]
          simp only [hi0_iff]
          have hcard_z : (((I.erase k).erase i₀).card : ℤ) + 1 = ((I.erase i₀).card : ℤ) := by
            exact_mod_cast hcard_er
          rw [← hcard_z]
          split_ifs <;> ring
        by_cases hf : filDeg p S i₀ M I = f + (p : ℤ)
        · rw [if_pos hf]
          refine Finset.sum_congr rfl fun J hJ => ?_
          by_cases hJ1 : J.card = 1
          · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ1
            rw [z1.z24]
            by_cases haS : a ∈ S
            · simp [v_out, haS]
            · split_ifs with hkI hdeg
              · rfl
              · exfalso; apply hdeg; have := hfil_out a haS hkI; omega
              · rfl
          · rw [z1.z7 _ hJ1, zero_mul, zero_mul]
        · rw [if_neg hf]
          symm
          refine Finset.sum_eq_zero fun J hJ => ?_
          by_cases hJ1 : J.card = 1
          · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ1
            rw [z1.z24]
            by_cases haS : a ∈ S
            · simp [v_out, haS]
            · split_ifs with hkI hdeg
              · exfalso; apply hf; have := hfil_out a haS hkI; omega
              · simp
              · simp
          · rw [z1.z7 _ hJ1, zero_mul]
      · simp [hk]
    have hite_add : (if filDeg p S i₀ M I = f + (p : ℤ) then
          z0.mulA (z1.z3 Lvec) (z0.eps i₀ x) (M, I) +
          z0.mulA ((z1.z3 Lvec) ^ (p - 1)) (z0.iota i₀ x) (M, I) +
          ∑ k : Fin n, (if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0) x (M, I)
        else 0) =
        (if filDeg p S i₀ M I = f + (p : ℤ) then z0.mulA (z1.z3 Lvec) (z0.eps i₀ x) (M, I) else 0) +
        (if filDeg p S i₀ M I = f + (p : ℤ) then z0.mulA ((z1.z3 Lvec) ^ (p - 1)) (z0.iota i₀ x) (M, I) else 0) +
        (if filDeg p S i₀ M I = f + (p : ℤ) then
          ∑ k : Fin n, (if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0) x (M, I) else 0) := by
      split_ifs <;> ring
    rw [hite_add, h1, h2, h3]
  have hDplus_shift : ∀ (f : ℤ) (x : z0 L' m n),
      (∀ M I, filDeg p S i₀ M I < f → x (M, I) = 0) →
      (∀ M I, filDeg p S i₀ M I < f + (p : ℤ) + 2 → D_plus x (M, I) = 0) := by
    intro f x hx M I hMI
    dsimp only [D_plus]
    rw [LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ≠ i₀
    · rw [if_pos hk]
      change z0.mulA (z1.z3 (v_in k)) (z0.eps k x) (M, I) = 0
      rw [z0.z35]
      refine Finset.sum_eq_zero fun J hJ => ?_
      by_cases hJ1 : J.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ1
        rw [z1.z24]
        by_cases haS : a ∈ S
        · rw [z0.eps_apply]
          split_ifs with hkI
          · have haM : a ∈ M := Finset.mem_powerset.mp hJ (Finset.mem_singleton_self a)
            have hcap : (M \ {a}) ∩ S = (M ∩ S).erase a := by
              ext b; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
            have hi0_iff : i₀ ∈ I.erase k ↔ i₀ ∈ I := by
              simp [Finset.mem_erase, hk.symm]
            have herase_comm : (I.erase k).erase i₀ = (I.erase i₀).erase k := Finset.erase_right_comm
            have hk_in : k ∈ I.erase i₀ := Finset.mem_erase.mpr ⟨hk, hkI⟩
            have hcard_er : ((I.erase k).erase i₀).card + 1 = (I.erase i₀).card := by
              rw [herase_comm]; exact Finset.card_erase_add_one hk_in
            have hlt : filDeg p S i₀ (M \ {a}) (I.erase k) < f := by
              unfold filDeg at hMI ⊢
              rw [hcap]
              simp only [hi0_iff]
              have hc1 : (((M ∩ S).erase a).card : ℤ) + 1 = ((M ∩ S).card : ℤ) := by
                have := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨haM, haS⟩)
                exact_mod_cast this
              have hc2 : (((I.erase k).erase i₀).card : ℤ) + 1 = ((I.erase i₀).card : ℤ) := by
                exact_mod_cast hcard_er
              rw [← hc1, ← hc2, mul_add, mul_one, mul_add, mul_one] at hMI
              split_ifs at hMI ⊢ <;> linarith
            rw [hx (M \ {a}) (I.erase k) hlt, mul_zero, mul_zero]
          · rw [mul_zero]
        · simp [v_in, haS]
      · rw [z1.z7 _ hJ1, zero_mul]
    · simp [hk]
  let Fmax : ℤ := 2 * (m : ℤ) + (p : ℤ) * (n : ℤ) + 1
  have hclimb : ∀ k : ℕ, ∀ x : z0 L' m n,
      z28 p D_std h x →
      (∀ M I, filDeg p S i₀ M I < Fmax - (k : ℤ) → x (M, I) = 0) →
      z5 p D_std h x := by
    intro k
    induction k with
    | zero =>
        intro x _ hx_low
        refine ⟨0, z0.z6.zero p (h - (p : ℤ)), ?_⟩
        rw [map_zero]
        ext ⟨M, I⟩
        symm
        apply hx_low M I
        have := filDeg_le hp2 S i₀ M I
        dsimp only [Fmax]; omega
    | succ k ih =>
        intro x ⟨hx_wt, hx_cyc⟩ hx_low
        let f : ℤ := Fmax - ((k + 1 : ℕ) : ℤ)
        let xf := filProj (L' := L') p S i₀ f x
        have hxf_wt : z0.z6 p h xf := z235 S i₀ f h hx_wt
        have hD0_xf : D_0 xf = 0 := by
          rw [← hD0_filProj f x]
          have hD0_eq : D_0 x = -D_plus x := by
            have h1 : D_0 x + D_plus x = 0 := by
              have := congrFun (congrArg DFunLike.coe hD_std_split) x
              rw [LinearMap.add_apply] at this
              rw [← this, hx_cyc]
            exact eq_neg_of_add_eq_zero_left h1
          rw [hD0_eq, map_neg, neg_eq_zero]
          ext ⟨M, I⟩
          rw [z63]
          split_ifs with hMI
          · exact hDplus_shift f x hx_low M I (by omega)
          · rfl
        obtain ⟨y0, hy0_wt, hy0_eq⟩ := hD0_van xf ⟨hxf_wt, hD0_xf⟩
        let y := filProj (L' := L') p S i₀ (f - (p : ℤ)) y0
        have hy_wt : z0.z6 p (h - (p : ℤ)) y :=
          z235 S i₀ (f - (p : ℤ)) (h - (p : ℤ)) hy0_wt
        have hD0_y : D_0 y = xf := by
          rw [← hD0_filProj (f - (p : ℤ)) y0, sub_add_cancel, hy0_eq]
          ext ⟨M, I⟩
          simp only [xf, z63]
          split_ifs <;> rfl
        have hy_low : ∀ M I, filDeg p S i₀ M I < f - (p : ℤ) → y (M, I) = 0 := by
          intro M I hlt
          dsimp only [y]
          rw [z63, if_neg (by omega)]
        have hDplus_y_low : ∀ M I, filDeg p S i₀ M I < f + 2 → D_plus y (M, I) = 0 := by
          intro M I hlt
          exact hDplus_shift (f - (p : ℤ)) y hy_low M I (by omega)
        let x' := x - D_std y
        have hx'_cyc : z28 p D_std h x' := by
          refine ⟨hx_wt.sub ?_, ?_⟩
          · have h1 := hDstd_wt (h - (p : ℤ)) y hy_wt
            rwa [sub_add_cancel] at h1
          · rw [map_sub, hx_cyc, hDstd_sq y, sub_self]
        have hx'_low : ∀ M I, filDeg p S i₀ M I < Fmax - (k : ℤ) → x' (M, I) = 0 := by
          intro M I hlt
          have hstep : x' = (x - xf) - D_plus y := by
            dsimp only [x']
            have h1 : D_std y = xf + D_plus y := by
              rw [hD_std_split, LinearMap.add_apply, hD0_y]
            rw [h1]; abel
          rw [hstep, Pi.sub_apply, Pi.sub_apply]
          have hle_f : filDeg p S i₀ M I ≤ f := by
            dsimp only [f] at hlt ⊢; push_cast; omega
          have hDp0 : D_plus y (M, I) = 0 := hDplus_y_low M I (by omega)
          rw [hDp0, sub_zero]
          by_cases heq : filDeg p S i₀ M I = f
          · simp [xf, z63, heq]
          · have hlt_f : filDeg p S i₀ M I < f := by omega
            dsimp only [xf]
            rw [hx_low M I hlt_f, z63, if_neg heq, sub_self]
        obtain ⟨z, hz_wt, hz_eq⟩ := ih x' hx'_cyc hx'_low
        refine ⟨z + y, hz_wt.add hy_wt, ?_⟩
        rw [map_add, hz_eq]
        dsimp only [x']; abel
  intro x hx_cyc
  refine hclimb Fmax.toNat x hx_cyc fun M I hlt => ?_
  exfalso
  have hnn := filDeg_nonneg hp2 S i₀ M I
  have hFnn : 0 ≤ Fmax := by dsimp only [Fmax]; omega
  have htoNat : (Fmax.toNat : ℤ) = Fmax := Int.toNat_of_nonneg hFnn
  omega
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem lemma6_fiber {p m n m' r : ℕ} [CharP L' p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → L')
    (hli : LinearIndependent L' u)
    (β : Fin n → L')
    (hβ : ∃ i, β i ≠ 0)
    (S : Finset (Fin m))
    (hS : S = vecSupp (fun a => ∑ i : Fin n, β i * u i a))
    (hr : r = Module.finrank L' (z16 (z11 (Matrix.of u)) S))
    (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (u' : Fin (n - r) → Fin m' → L')
    (hu'_li : LinearIndependent L' u')
    (hu'_span : z11 (Matrix.of u') =
      Submodule.map
        ({ toFun := fun v j => v (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          (Fin m → L') →ₗ[L'] (Fin m' → L'))
        (z11 (Matrix.of u)))
    (b' : ℤ)
    (hC0 : ∀ h < b', z8 p (z0.z2 p u' (fun _ => (0 : L'))) h) :
    ∀ h < (S.card : ℤ) + b',
      z8 p (z0.z2 p u (fun i => (β i) ^ p)) h := by
  obtain ⟨hr_pos, hr_le, v, P, Q, hv_0, hv_W, hv_proj, hv_eq_Pu, hu_eq_Qv, hPQ, hQP, hP0_eq_β⟩ :=
    z269 u hli β hβ S hS hr eI u' hu'_li hu'_span
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨Ψ, hΨ_wt, hΨ_inv, hΨ_conj⟩ :=
    z261 hp hp2 u v β i₀ P Q hv_eq_Pu hu_eq_Qv hPQ hQP hP0_eq_β
  have hS_supp : ∀ a : Fin m, a ∈ S ↔ v i₀ a ≠ 0 := by
    intro a; rw [hS, hv_0]; simp [vecSupp]
  have hD0_van := z191 hp hp2 hr_pos hr_le S eI v u' hS_supp hv_W hv_proj b' hC0
  have hΨ_conj_symm : ∀ y, Ψ (z0.z2 p u (fun i => (β i) ^ p) (Ψ.symm y)) =
      z60 (fun k => z1.z3 (v k))
              (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0) y := by
    intro y
    rw [hΨ_conj, Ψ.apply_symm_apply]
  have hDstd_sq : ∀ y,
      z60 (fun k => z1.z3 (v k))
              (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0)
        (z60 (fun k => z1.z3 (v k))
                 (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0) y) = 0 := by
    intro y
    rw [← hΨ_conj_symm y, ← hΨ_conj_symm, Ψ.symm_apply_apply, z0.z83 hp, map_zero]
  have hDstd_wt : ∀ h' y, z0.z6 p h' y →
      z0.z6 p (h' + (p : ℤ))
        (z60 (fun k => z1.z3 (v k))
                 (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0) y) := by
    intro h' y hy
    rw [← hΨ_conj_symm y]
    exact hΨ_wt _ _ (z0.z49 hp.one_le _ _ (hΨ_inv h' y hy))
  intro h hh
  have hDstd_van := z179 hp2 S i₀ v (hv_W i₀ (by dsimp [i₀]; omega))
    hDstd_sq hDstd_wt (hD0_van h hh)
  exact z172 Ψ hΨ_wt hΨ_inv hΨ_conj hDstd_van
end FiberProof

section PolyEquiv
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z17 (K : Type*) [CommRing K] {σ τ : Type*} (e : σ ≃ τ) :
    MvPolynomial σ K ≃+* MvPolynomial τ K :=
  (MvPolynomial.renameEquiv K e).toRingEquiv
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z251 {K : Type*} [CommRing K] {σ τ : Type*} (e : σ ≃ τ)
    (f : MvPolynomial σ K) :
    z17 K e f = MvPolynomial.rename e f := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma renameRingEquiv_C {K : Type*} [CommRing K] {σ τ : Type*} (e : σ ≃ τ) (c : K) :
    z17 K e (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [z17]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z40 {K : Type*} [CommRing K] {σ τ : Type*} (e : σ ≃ τ) (i : σ) :
    z17 K e (MvPolynomial.X i) = MvPolynomial.X (e i) := by
  simp [z17]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z165 {K : Type*} [CommRing K] {σ τ : Type*} (e : σ ≃ τ)
    (f : MvPolynomial σ K) (deg : τ →₀ ℕ) :
    (z17 K e f).coeff deg = f.coeff (deg.mapDomain e.symm) := by
  rw [z251]
  have h1 := MvPolynomial.coeff_rename_mapDomain e e.injective f (deg.mapDomain e.symm)
  have h2 : Finsupp.mapDomain e (deg.mapDomain e.symm) = deg := by
    rw [← Finsupp.mapDomain_comp]
    have hid : (e ∘ e.symm) = id := funext e.apply_symm_apply
    rw [hid, Finsupp.mapDomain_id]
  rwa [h2] at h1
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z184 {K : Type*} [CommRing K] {σ τ : Type*} (e : σ ≃ τ) {b : ℕ}
    {f : MvPolynomial σ K} (hf : z10 b f) :
    z10 b (z17 K e f) := by
  intro deg hdeg
  rw [z165]
  apply hf
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  exact hdeg
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z104 {K : Type*} [CommRing K] {d₁ d₂ m n j : ℕ} (e : Fin d₁ ≃ Fin d₂)
    {x : z0 (MvPolynomial (Fin d₁) K) m n} (hx : z108 j x) :
    z108 j (z0.z19 (z17 K e).toRingHom x) := by
  intro S I deg hne
  simp only [z0.z56, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    z165] at hne
  have h1 := hx S I (deg.mapDomain e.symm) hne
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h1
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z41 {K : Type*} [CommRing K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin n) K :=
  let f : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun i => ∑ j : Fin n, MvPolynomial.C (Q i j) * MvPolynomial.X j
  let g : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun j => ∑ i : Fin n, MvPolynomial.C (P j i) * MvPolynomial.X i
  have hgf : g.comp f = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f, g]
    · intro i
      simp only [RingHom.comp_apply, RingHom.id_apply, f, g, MvPolynomial.eval₂Hom_X',
        map_sum, map_mul, MvPolynomial.eval₂Hom_C, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ k : Fin n,
          ∑ j : Fin n, MvPolynomial.C (Q i j) * (MvPolynomial.C (P j k) * MvPolynomial.X k) =
          MvPolynomial.C ((Q * P) i k) * MvPolynomial.X k := by
        intro k
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
      simp_rw [hterm, hQP, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hfg : f.comp g = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f, g]
    · intro j
      simp only [RingHom.comp_apply, RingHom.id_apply, f, g, MvPolynomial.eval₂Hom_X',
        map_sum, map_mul, MvPolynomial.eval₂Hom_C, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ k : Fin n,
          ∑ i : Fin n, MvPolynomial.C (P j i) * (MvPolynomial.C (Q i k) * MvPolynomial.X k) =
          MvPolynomial.C ((P * Q) j k) * MvPolynomial.X k := by
        intro k
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
      simp_rw [hterm, hPQ, Matrix.one_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
  { toFun := f
    invFun := g
    left_inv := fun x => congrArg (fun h : MvPolynomial (Fin n) K →+* _ => h x) hgf
    right_inv := fun x => congrArg (fun h : MvPolynomial (Fin n) K →+* _ => h x) hfg
    map_mul' := f.map_mul
    map_add' := f.map_add }
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma mvPolyLinearEquiv_C {K : Type*} [CommRing K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) (hPQ : P * Q = 1) (hQP : Q * P = 1) (c : K) :
    z41 P Q hPQ hQP (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [z41]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z276 {K : Type*} [CommRing K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) (hPQ : P * Q = 1) (hQP : Q * P = 1) (i : Fin n) :
    z41 P Q hPQ hQP (MvPolynomial.X i) =
      ∑ j : Fin n, MvPolynomial.C (Q i j) * MvPolynomial.X j := by
  simp [z41]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z120 {K : Type*} [CommRing K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) (hPQ : P * Q = 1) (hQP : Q * P = 1) (k : Fin n) :
    z41 P Q hPQ hQP (∑ i : Fin n, MvPolynomial.C (P k i) * MvPolynomial.X i) =
      MvPolynomial.X k := by
  have h1 : (z41 P Q hPQ hQP).symm (MvPolynomial.X k) =
      ∑ i : Fin n, MvPolynomial.C (P k i) * MvPolynomial.X i := by
    simp [z41]
  rw [← h1]
  exact (z41 P Q hPQ hQP).apply_symm_apply (MvPolynomial.X k)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma isPolyHomog_sum {K : Type*} [CommRing K] {σ ι : Type*} {b : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial σ K) (hf : ∀ i ∈ s, z10 b (f i)) :
    z10 b (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using z10.zero b
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z278 {K : Type*} [CommRing K] {σ : Type*} (c : K) (i : σ) :
    z10 1 (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial σ K) := by
  simpa using (z10.C c).mul (z10.X i)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z12 {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {m n p : ℕ} {u : Fin n → Fin m → R} {τ : Fin n → R} {h : ℤ}
    {x : z0 R m n} :
    z5 p (z0.z2 p (fun i a => e (u i a)) (fun i => e (τ i))) h
      (z0.z19 e.toRingHom x) ↔
    z5 p (z0.z2 p u τ) h x := by
  have hcomp_l : ∀ z : z0 R m n, z0.z19 e.symm.toRingHom (z0.z19 e.toRingHom z) = z := by
    intro z; ext q; simp
  constructor
  · rintro ⟨y', hy'_wt, hDy'⟩
    refine ⟨z0.z19 e.symm.toRingHom y', z0.z47 _ hy'_wt, ?_⟩
    have h1 := z0.z31 e.symm.toRingHom p
      (fun i a => e (u i a)) (fun i => e (τ i)) y'
    have hu : (fun i a => e.symm.toRingHom (e (u i a))) = u := by
      ext i a; exact e.symm_apply_apply (u i a)
    have hτ : (fun i => e.symm.toRingHom (e (τ i))) = τ := by
      ext i; exact e.symm_apply_apply (τ i)
    rw [hu, hτ] at h1
    rw [← h1, hDy', hcomp_l]
  · rintro ⟨y, hy_wt, hDy⟩
    refine ⟨z0.z19 e.toRingHom y, z0.z47 _ hy_wt, ?_⟩
    have h1 := z0.z31 e.toRingHom p u τ y
    have hu : (fun i a => e.toRingHom (u i a)) = fun i a => e (u i a) := rfl
    have hτ : (fun i => e.toRingHom (τ i)) = fun i => e (τ i) := rfl
    rw [hu, hτ] at h1
    rw [← h1, hDy]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z51 {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {m n p : ℕ} {u : Fin n → Fin m → R} {τ : Fin n → R} {h : ℤ}
    {x : z0 R m n} :
    z28 p (z0.z2 p (fun i a => e (u i a)) (fun i => e (τ i))) h
      (z0.z19 e.toRingHom x) ↔
    z28 p (z0.z2 p u τ) h x := by
  constructor
  · rintro ⟨hw, hD⟩
    refine ⟨?_, ?_⟩
    · have h1 := z0.z47 e.symm.toRingHom hw
      have h2 : z0.z19 e.symm.toRingHom (z0.z19 e.toRingHom x) = x := by ext q; simp
      rwa [h2] at h1
    · have h1 := congrArg (z0.z19 e.symm.toRingHom) hD
      have hcomm := z0.z31 e.toRingHom p u τ x
      have hu : (fun i a => e.toRingHom (u i a)) = fun i a => e (u i a) := rfl
      have hτ : (fun i => e.toRingHom (τ i)) = fun i => e (τ i) := rfl
      rw [hu, hτ] at hcomm
      rw [← hcomm] at h1
      have h2 : z0.z19 e.symm.toRingHom (z0.z19 e.toRingHom (z0.z2 p u τ x)) =
          z0.z2 p u τ x := by ext q; simp
      rw [h2, z0.z277] at h1
      exact h1
  · rintro ⟨hw, hD⟩
    refine ⟨z0.z47 e.toRingHom hw, ?_⟩
    have hcomm := z0.z31 e.toRingHom p u τ x
    have hu : (fun i a => e.toRingHom (u i a)) = fun i a => e (u i a) := rfl
    have hτ : (fun i => e.toRingHom (τ i)) = fun i => e (τ i) := rfl
    rw [hu, hτ] at hcomm
    rw [← hcomm, hD, z0.z277]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z20 {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {m n p : ℕ} {u : Fin n → Fin m → R} {τ : Fin n → R} {h : ℤ} :
    z8 p (z0.z2 p (fun i a => e (u i a)) (fun i => e (τ i))) h ↔
    z8 p (z0.z2 p u τ) h := by
  constructor
  · intro hS x hx
    exact (z12 e).mp (hS _ ((z51 e).mpr hx))
  · intro hR x' hx'
    have hx_eq : z0.z19 e.toRingHom (z0.z19 e.symm.toRingHom x') = x' := by ext q; simp
    rw [← hx_eq] at hx' ⊢
    exact (z12 e).mpr (hR _ ((z51 e).mp hx'))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z13 (K : Type*) [CommRing K] :
    (k r : ℕ) → MvPolynomial (Fin (k + r)) K →+* MvPolynomial (Fin r) K
  | 0, r =>
    (z17 K (finCongr (zero_add r))).toRingHom
  | k + 1, r =>
    (z13 K k r).comp
      ((z9 K (k + r)).comp
        (z17 K (finCongr (Nat.succ_add k r))).toRingHom)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z299 (K : Type*) [CommRing K] (k r : ℕ) (c : K) :
    z13 K k r (MvPolynomial.C c) = MvPolynomial.C c := by
  induction k with
  | zero => simp [z13]
  | succ k ih => simp [z13, ih]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z234 (K : Type*) [CommRing K] :
    ∀ (k r : ℕ) (i : Fin (k + r)),
      z13 K k r (MvPolynomial.X i) =
        if h : (i : ℕ) < k then 0 else MvPolynomial.X ⟨(i : ℕ) - k, by omega⟩
  | 0, r, i => by
    have hnot : ¬ (i : ℕ) < 0 := Nat.not_lt_zero _
    rw [dif_neg hnot]
    simp only [z13, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, z40]
    congr 1
  | k + 1, r, i => by
    simp only [z13, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      z40]
    by_cases h0 : (i : ℕ) = 0
    · have hi0 : finCongr (Nat.succ_add k r) i = (0 : Fin ((k + r) + 1)) := by
        ext; simpa using h0
      rw [hi0, z199, map_zero, dif_pos (by omega)]
    · have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero h0
      let j' : Fin (k + r) := ⟨(i : ℕ) - 1, by omega⟩
      have hisucc : finCongr (Nat.succ_add k r) i = j'.succ := by
        ext; simp [j']; omega
      rw [hisucc, z107, z234 K k r j']
      by_cases hlt : (i : ℕ) < k + 1
      · have hlt' : (j' : ℕ) < k := by simp [j']; omega
        rw [dif_pos hlt', dif_pos hlt]
      · have hlt' : ¬ (j' : ℕ) < k := by simp [j']; omega
        rw [dif_neg hlt', dif_neg hlt]
        congr 1
        ext; simp [j']; omega
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z236 (K : Type*) [CommRing K]
    (k r : ℕ) (i : Fin (k + r)) (hi : (i : ℕ) < k) :
    z13 K k r (MvPolynomial.X i) = 0 := by
  rw [z234, dif_pos hi]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z110 {K : Type*} [CommRing K] {m n p : ℕ} [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) :
    ∀ (k r : ℕ) (τ : Fin n → MvPolynomial (Fin (k + r)) K) (B : ℤ),
      (∀ h < B, z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) h) →
      ∀ h < B - (p : ℤ) * (k : ℤ),
        z8 p
          (z0.z2 p (fun i a => MvPolynomial.C (u i a))
            (fun i => z13 K k r (τ i))) h
  | 0, r, τ, B, hvan, h, hh => by
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hh
    let e := z17 K (finCongr (zero_add r))
    have h1 := (z20 e (p := p)
      (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := h)).mpr (hvan h hh)
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    simpa only [z13, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu] using h1
  | k + 1, r, τ, B, hvan, h, hh => by
    let e := z17 K (finCongr (Nat.succ_add k r))
    let τ₁ : Fin n → MvPolynomial (Fin ((k + r) + 1)) K := fun i => e (τ i)
    let τ₂ : Fin n → MvPolynomial (Fin (k + r)) K := fun i => z9 K (k + r) (τ₁ i)
    have hvan₁ : ∀ h' < B, z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) h' := by
      intro h' hh'
      have h1 := (z20 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := h')).mpr (hvan h' hh')
      have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
        ext i a; simp [e]
      simpa only [hu] using h1
    have hvan₂ : ∀ h' < B - (p : ℤ), z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₂) h' := by
      intro h' hh'
      let _ : CharP (MvPolynomial (Fin ((k + r) + 1)) K) p := z167
      have hcomm : ∀ x, z0.z19 (z9 K (k + r))
          (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁ x) =
          z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₂
            (z0.z19 (z9 K (k + r)) x) := by
        intro x
        have h1 := z0.z31 (z9 K (k + r)) p
          (fun i a => MvPolynomial.C (u i a)) τ₁ x
        simpa only [z180] using h1
      exact z173
        (z9 K (k + r)) (z59 K (k + r))
        (MvPolynomial.X (0 : Fin ((k + r) + 1))) (z96 _)
        (z109 K (k + r)) _ _
        (fun _ _ hx => z0.z49 hp.one_le _ _ hx)
        (fun x => z0.z83 hp _ _ x)
        hcomm
        (hvan₁ h' (by linarith [Nat.cast_nonneg (α := ℤ) p]))
        (hvan₁ (h' + (p : ℤ)) (by linarith))
    have hh' : h < (B - (p : ℤ)) - (p : ℤ) * (k : ℤ) := by
      push_cast at hh; linarith
    have hrec := z110 hp u k r τ₂ (B - (p : ℤ)) hvan₂ h hh'
    simpa only [z13, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      τ₁, τ₂, e] using hrec
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z111 {K : Type*} [CommRing K] {m n p : ℕ} [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) :
    ∀ (k r : ℕ) (τ : Fin n → MvPolynomial (Fin (k + r)) K) (b : ℤ)
      (w : z0 (MvPolynomial (Fin (k + r)) K) m n),
      (∀ h < b, z8 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) h) →
      z28 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) b w →
      (∀ (i : Fin (k + r)), (i : ℕ) < k →
        z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) b
          ((MvPolynomial.X i : MvPolynomial (Fin (k + r)) K) • w)) →
      let D := z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ
      let D' := z0.z2 p (fun i a => MvPolynomial.C (u i a))
                  (fun i => z13 K k r (τ i))
      ∃ w' : z0 (MvPolynomial (Fin r) K) m n,
        z28 p D' (b - (p : ℤ) * (k : ℤ)) w' ∧
        ∀ f : MvPolynomial (Fin (k + r)) K,
          z5 p D' (b - (p : ℤ) * (k : ℤ)) (z13 K k r f • w') ↔
            z5 p D b (f • w)
  | 0, r, τ, b, w, _, hw_cyc, _ => by
    dsimp only
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    let e := z17 K (finCongr (zero_add r))
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    refine ⟨z0.z19 e.toRingHom w, ?_, ?_⟩
    · have h1 := (z51 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := w)).mpr hw_cyc
      simpa only [z13, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu, e] using h1
    · intro f
      have h1 := z12 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := f • w)
      rw [z0.z48] at h1
      simpa only [z13, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu, e] using h1
  | k + 1, r, τ, b, w, hvan, hw_cyc, hkill => by
    dsimp only
    let e := z17 K (finCongr (Nat.succ_add k r))
    let τ₁ : Fin n → MvPolynomial (Fin ((k + r) + 1)) K := fun i => e (τ i)
    let τ₂ : Fin n → MvPolynomial (Fin (k + r)) K := fun i => z9 K (k + r) (τ₁ i)
    let w₁ : z0 (MvPolynomial (Fin ((k + r) + 1)) K) m n := z0.z19 e.toRingHom w
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    have hvan₁ : ∀ h' < b, z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) h' := by
      intro h' hh'
      have h1 := (z20 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := h')).mpr (hvan h' hh')
      simpa only [hu] using h1
    have hkill0 : z5 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) b
        ((MvPolynomial.X (0 : Fin ((k + r) + 1)) : MvPolynomial (Fin ((k + r) + 1)) K) • w₁) := by
      have hk0 := hkill ⟨0, by omega⟩ (by simp)
      have h1 := (z12 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b)
        (x := (MvPolynomial.X (⟨0, by omega⟩ : Fin ((k + 1) + r)) : MvPolynomial (Fin ((k + 1) + r)) K) • w)).mpr hk0
      rw [z0.z48] at h1
      have hX0 : e.toRingHom (MvPolynomial.X (⟨0, by omega⟩ : Fin ((k + 1) + r))) =
          MvPolynomial.X (0 : Fin ((k + r) + 1)) := by
        simp [e]
      simpa only [hu, hX0, w₁] using h1
    let _ : CharP (MvPolynomial (Fin ((k + r) + 1)) K) p := z167
    have hcomm : ∀ x, z0.z19 (z9 K (k + r))
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁ x) =
        z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₂
          (z0.z19 (z9 K (k + r)) x) := by
      intro x
      have h1 := z0.z31 (z9 K (k + r)) p
        (fun i a => MvPolynomial.C (u i a)) τ₁ x
      simpa only [z180] using h1
    have hvan_bp : z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) (b - (p : ℤ)) :=
      hvan₁ (b - (p : ℤ)) (by have := hp.pos; omega)
    obtain ⟨z₁, _, _, hw₂_cyc, hw₂_ann⟩ := z239
      (z9 K (k + r)) (z59 K (k + r))
      (MvPolynomial.X (0 : Fin ((k + r) + 1))) (z96 _)
      (z109 K (k + r)) _ _
      (fun _ _ hx => z0.z49 hp.one_le _ _ hx)
      (fun x => z0.z83 hp _ _ x)
      hcomm hvan_bp hkill0
    let w₂ : z0 (MvPolynomial (Fin (k + r)) K) m n := z0.z19 (z9 K (k + r)) z₁
    have hvan₂ : ∀ h' < b - (p : ℤ), z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₂) h' := by
      intro h' hh'
      exact z173
        (z9 K (k + r)) (z59 K (k + r))
        (MvPolynomial.X (0 : Fin ((k + r) + 1))) (z96 _)
        (z109 K (k + r)) _ _
        (fun _ _ hx => z0.z49 hp.one_le _ _ hx)
        (fun x => z0.z83 hp _ _ x)
        hcomm
        (hvan₁ h' (by have := hp.pos; omega))
        (hvan₁ (h' + (p : ℤ)) (by omega))
    have hkill₂ : ∀ (j : Fin (k + r)), (j : ℕ) < k →
        z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₂) (b - (p : ℤ))
          ((MvPolynomial.X j : MvPolynomial (Fin (k + r)) K) • w₂) := by
      intro j hj
      have hXeq : (MvPolynomial.X j : MvPolynomial (Fin (k + r)) K) =
          z9 K (k + r) (MvPolynomial.X j.succ) := (z107 K (k + r) j).symm
      rw [hXeq, hw₂_ann]
      let i_orig : Fin ((k + 1) + r) := ⟨(j : ℕ) + 1, by omega⟩
      have hki := hkill i_orig (by simp [i_orig]; omega)
      have h1 := (z12 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b)
        (x := (MvPolynomial.X i_orig : MvPolynomial (Fin ((k + 1) + r)) K) • w)).mpr hki
      rw [z0.z48] at h1
      have hXi : e.toRingHom (MvPolynomial.X i_orig) = MvPolynomial.X j.succ := by
        simp only [e, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, z40]
        congr 1
      simpa only [hu, hXi, w₁] using h1
    obtain ⟨w', hw'_cyc, hw'_ann⟩ :=
      z111 hp u k r τ₂ (b - (p : ℤ)) w₂ hvan₂ hw₂_cyc hkill₂
    have hb_eq : (b - (p : ℤ)) - (p : ℤ) * (k : ℤ) = b - (p : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      push_cast; ring
    refine ⟨w', ?_, ?_⟩
    · rw [← hb_eq]
      simpa only [z13, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        τ₁, τ₂, e] using hw'_cyc
    · intro f
      rw [← hb_eq]
      have h1 := hw'_ann (z9 K (k + r) (e.toRingHom f))
      have h2 := hw₂_ann (e.toRingHom f)
      have h3 := z12 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := f • w)
      rw [z0.z48] at h3
      have h3' : z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) b
          (e.toRingHom f • w₁) ↔
          z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) b (f • w) := by
        simpa only [hu, w₁] using h3
      simpa only [z13, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        τ₁, τ₂, e] using h1.trans (h2.trans h3')
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z87 {K : Type*} [CommRing K] {m n p : ℕ} [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) :
    ∀ (k r jw : ℕ) (τ : Fin n → MvPolynomial (Fin (k + r)) K),
      (∀ i, z10 1 (τ i)) → ∀ (b : ℤ)
      (w : z0 (MvPolynomial (Fin (k + r)) K) m n),
      z108 jw w →
      (∀ h < b, z8 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) h) →
      z28 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) b w →
      (∀ (i : Fin (k + r)), (i : ℕ) < k →
        z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) b
          ((MvPolynomial.X i : MvPolynomial (Fin (k + r)) K) • w)) →
      let D := z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ
      let D' := z0.z2 p (fun i a => MvPolynomial.C (u i a))
                  (fun i => z13 K k r (τ i))
      ∃ w' : z0 (MvPolynomial (Fin r) K) m n,
        z28 p D' (b - (p : ℤ) * (k : ℤ)) w' ∧
        z108 (jw + k) w' ∧
        ∀ f : MvPolynomial (Fin (k + r)) K,
          z5 p D' (b - (p : ℤ) * (k : ℤ)) (z13 K k r f • w') ↔
            z5 p D b (f • w)
  | 0, r, jw, τ, _, b, w, hjw, _, hw_cyc, _ => by
    dsimp only
    simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero]
    let e := z17 K (finCongr (zero_add r))
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    refine ⟨z0.z19 e.toRingHom w, ?_, z104 (finCongr (zero_add r)) hjw, ?_⟩
    · have h1 := (z51 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := w)).mpr hw_cyc
      simpa only [z13, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu, e] using h1
    · intro f
      have h1 := z12 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := f • w)
      rw [z0.z48] at h1
      simpa only [z13, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu, e] using h1
  | k + 1, r, jw, τ, hτ, b, w, hjw, hvan, hw_cyc, hkill => by
    dsimp only
    let e := z17 K (finCongr (Nat.succ_add k r))
    let τ₁ : Fin n → MvPolynomial (Fin ((k + r) + 1)) K := fun i => e (τ i)
    let τ₂ : Fin n → MvPolynomial (Fin (k + r)) K := fun i => z9 K (k + r) (τ₁ i)
    let w₁ : z0 (MvPolynomial (Fin ((k + r) + 1)) K) m n := z0.z19 e.toRingHom w
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    have hτ₁ : ∀ i, z10 1 (τ₁ i) := fun i =>
      z184 (finCongr (Nat.succ_add k r)) (hτ i)
    have hτ₂ : ∀ i, z10 1 (τ₂ i) := fun i => z232 (hτ₁ i)
    have hjw₁ : z108 jw w₁ := z104 (finCongr (Nat.succ_add k r)) hjw
    have hvan₁ : ∀ h' < b, z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) h' := by
      intro h' hh'
      have h1 := (z20 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := h')).mpr (hvan h' hh')
      simpa only [hu] using h1
    have hkill0 : z5 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) b
        ((MvPolynomial.X (0 : Fin ((k + r) + 1)) : MvPolynomial (Fin ((k + r) + 1)) K) • w₁) := by
      have hk0 := hkill ⟨0, by omega⟩ (by simp)
      have h1 := (z12 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b)
        (x := (MvPolynomial.X (⟨0, by omega⟩ : Fin ((k + 1) + r)) : MvPolynomial (Fin ((k + 1) + r)) K) • w)).mpr hk0
      rw [z0.z48] at h1
      have hX0 : e.toRingHom (MvPolynomial.X (⟨0, by omega⟩ : Fin ((k + 1) + r))) =
          MvPolynomial.X (0 : Fin ((k + r) + 1)) := by
        simp [e]
      simpa only [hu, hX0, w₁] using h1
    have hvan_bp : z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) (b - (p : ℤ)) :=
      hvan₁ (b - (p : ℤ)) (by have := hp.pos; omega)
    obtain ⟨z₁, _, _, _, hw₂_cyc, hw₂_j, hw₂_ann⟩ :=
      z185 hp u τ₁ hτ₁ hjw₁ hvan_bp hkill0
    let w₂ : z0 (MvPolynomial (Fin (k + r)) K) m n := z0.z19 (z9 K (k + r)) z₁
    let _ : CharP (MvPolynomial (Fin ((k + r) + 1)) K) p := z167
    have hcomm : ∀ x, z0.z19 (z9 K (k + r))
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁ x) =
        z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₂
          (z0.z19 (z9 K (k + r)) x) := by
      intro x
      have h1 := z0.z31 (z9 K (k + r)) p
        (fun i a => MvPolynomial.C (u i a)) τ₁ x
      simpa only [z180] using h1
    have hvan₂ : ∀ h' < b - (p : ℤ), z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₂) h' := by
      intro h' hh'
      exact z173
        (z9 K (k + r)) (z59 K (k + r))
        (MvPolynomial.X (0 : Fin ((k + r) + 1))) (z96 _)
        (z109 K (k + r)) _ _
        (fun _ _ hx => z0.z49 hp.one_le _ _ hx)
        (fun x => z0.z83 hp _ _ x)
        hcomm
        (hvan₁ h' (by have := hp.pos; omega))
        (hvan₁ (h' + (p : ℤ)) (by omega))
    have hkill₂ : ∀ (j : Fin (k + r)), (j : ℕ) < k →
        z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₂) (b - (p : ℤ))
          ((MvPolynomial.X j : MvPolynomial (Fin (k + r)) K) • w₂) := by
      intro j hj
      have hXeq : (MvPolynomial.X j : MvPolynomial (Fin (k + r)) K) =
          z9 K (k + r) (MvPolynomial.X j.succ) := (z107 K (k + r) j).symm
      rw [hXeq, hw₂_ann]
      let i_orig : Fin ((k + 1) + r) := ⟨(j : ℕ) + 1, by omega⟩
      have hki := hkill i_orig (by simp [i_orig]; omega)
      have h1 := (z12 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b)
        (x := (MvPolynomial.X i_orig : MvPolynomial (Fin ((k + 1) + r)) K) • w)).mpr hki
      rw [z0.z48] at h1
      have hXi : e.toRingHom (MvPolynomial.X i_orig) = MvPolynomial.X j.succ := by
        simp only [e, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, z40]
        congr 1
      simpa only [hu, hXi, w₁] using h1
    obtain ⟨w', hw'_cyc, hw'_j, hw'_ann⟩ :=
      z87 hp u k r (jw + 1) τ₂ hτ₂ (b - (p : ℤ)) w₂ hw₂_j hvan₂ hw₂_cyc hkill₂
    have hb_eq : (b - (p : ℤ)) - (p : ℤ) * (k : ℤ) = b - (p : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have hj_eq : (jw + 1) + k = jw + (k + 1) := by omega
    refine ⟨w', ?_, hj_eq ▸ hw'_j, ?_⟩
    · rw [← hb_eq]
      simpa only [z13, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        τ₁, τ₂, e] using hw'_cyc
    · intro f
      rw [← hb_eq]
      have h1 := hw'_ann (z9 K (k + r) (e.toRingHom f))
      have h2 := hw₂_ann (e.toRingHom f)
      have h3 := z12 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := f • w)
      rw [z0.z48] at h3
      have h3' : z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) b
          (e.toRingHom f • w₁) ↔
          z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) b (f • w) := by
        simpa only [hu, w₁] using h3
      simpa only [z13, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        τ₁, τ₂, e] using h1.trans (h2.trans h3')
end PolyEquiv
end z145
end
