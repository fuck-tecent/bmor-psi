import Conjectures.BenGreen.SumOfCubes.Fiber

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
section Prop7Helpers
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z262 {K : Type*} [Field K] {m n p : ℕ} [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) (B : ℤ)
    (hC : ∀ h < B, z8 p
      (z0.z2 p
        (fun i a => MvPolynomial.C (u i a))
        (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K))) h) :
    ∀ h < B - (p : ℤ) * (n : ℤ),
      z8 p (z0.z2 p u (fun _ => (0 : K))) h := by
  intro h hh
  let e_cong := z17 K (finCongr (Nat.add_zero n).symm)
  have hC' : ∀ h' < B, z8 p
      (z0.z2 p (fun i a => MvPolynomial.C (u i a))
        (fun i => e_cong (MvPolynomial.X i))) h' := by
    intro h' hh'
    have h1 := (z20 e_cong (p := p)
      (u := fun i a => MvPolynomial.C (u i a))
      (τ := fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K)) (h := h')).mpr (hC h' hh')
    have hu : (fun i a => e_cong (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e_cong]
    simpa only [hu] using h1
  have hdrop := z110 hp u n 0 (fun i => e_cong (MvPolynomial.X i)) B hC' h hh
  have hτ0 : (fun i => z13 K n 0 (e_cong (MvPolynomial.X i))) =
      fun _ => (0 : MvPolynomial (Fin 0) K) := by
    funext i
    simp only [e_cong, z40]
    exact z236 K n 0 (finCongr (Nat.add_zero n).symm i) (by simp)
  rw [hτ0] at hdrop
  let e0 : MvPolynomial (Fin 0) K ≃+* K := MvPolynomial.isEmptyRingEquiv K (Fin 0)
  have hfinal := (z20 e0 (p := p)
    (u := fun i a => MvPolynomial.C (u i a))
    (τ := fun _ => (0 : MvPolynomial (Fin 0) K)) (h := h)).mpr hdrop
  have hu0 : (fun i a => e0 (MvPolynomial.C (u i a))) = u := by
    funext i a; dsimp only [e0]; rw [← MvPolynomial.isEmptyRingEquiv_symm_apply K (Fin 0), RingEquiv.apply_symm_apply]
  have hτ0' : (fun (_ : Fin n) => e0 (0 : MvPolynomial (Fin 0) K)) = fun _ => (0 : K) := by
    ext i; simp
  simpa only [hu0, hτ0'] using hfinal
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z209 {F : Type*} [Field F] [IsAlgClosed F]
    {p : ℕ} (hp : p.Prime) (a : F) : ∃ β : F, β ^ p = a := by
  let q : Polynomial F := Polynomial.X ^ p - Polynomial.C a
  have hdeg : q.degree ≠ 0 := by
    have hd : q.natDegree = p := by
      have hlt : (Polynomial.C a).natDegree < (Polynomial.X ^ p : Polynomial F).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        exact hp.pos
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have := hp.pos
    omega
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root q hdeg
  refine ⟨β, ?_⟩
  simp only [q, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hβ
  exact hβ
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z282 {R : Type*} [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z229 {R : Type*} [CommRing R] {m n p : ℕ}
    (D : z0 R m n →ₗ[R] z0 R m n) (h : ℤ)
    (l : Fin m → R) (z : z0 R m n)
    (hz_cyc : z28 p D h z) (hz_nb : ¬ z5 p D h z)
    (S : Finset (Fin m)) (L : List (Fin m)) (hL : ∀ a ∈ L, a ∈ S)
    (hkill : z5 p D h ((L.map l).prod • z)) :
    ∃ (a₀ : Fin m) (y : z0 R m n),
      a₀ ∈ S ∧ z28 p D h y ∧ ¬ z5 p D h y ∧
      z265 p D h z ≤ z265 p D h y ∧
      z5 p D h (l a₀ • y) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_smul] at hkill
    exact absurd hkill hz_nb
  | cons a t ih =>
    have haS : a ∈ S := hL a (List.mem_cons_self ..)
    have htS : ∀ b ∈ t, b ∈ S := fun b hb => hL b (List.mem_cons_of_mem a hb)
    by_cases htb : z5 p D h ((t.map l).prod • z)
    · exact ih htS htb
    · refine ⟨a, (t.map l).prod • z, haS, hz_cyc.smul _, htb, ?_, ?_⟩
      · intro r hr
        rw [z195] at hr ⊢
        rw [smul_comm]
        exact hr.smul _
      · simpa only [List.map_cons, List.prod_cons, mul_smul] using hkill
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z245 {F : Type*} [Field F] {p m n m' r : ℕ}
    (u : Fin n → Fin m → F) (hli : LinearIndependent F u)
    (S : Finset (Fin m))
    (hr : r = Module.finrank F (z16 (z11 (Matrix.of u)) S))
    (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (u' : Fin (n - r) → Fin m' → F)
    (hu'_li : LinearIndependent F u')
    (hu'_span : z11 (Matrix.of u') =
      Submodule.map
        ({ toFun := fun v j => v (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          (Fin m → F) →ₗ[F] (Fin m' → F))
        (z11 (Matrix.of u))) :
    BU p (z11 (Matrix.of u)) ≤ S.card + BU p (z11 (Matrix.of u')) := by
  let U := z11 (Matrix.of u)
  let U' := z11 (Matrix.of u')
  let projI : (Fin m → F) →ₗ[F] (Fin m' → F) :=
    { toFun := fun v j => v (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hdimU : Module.finrank F U = n := by
    rw [show U = Submodule.span F (Set.range u) from rfl, finrank_span_eq_card hli, Fintype.card_fin]
  have hdimU' : Module.finrank F U' = n - r := by
    rw [show U' = Submodule.span F (Set.range u') from rfl, finrank_span_eq_card hu'_li, Fintype.card_fin]
  have hr_le : r ≤ n := by
    have hle : Module.finrank F (z16 U S) ≤ Module.finrank F U :=
      Submodule.finrank_mono (z118 U S)
    rw [hdimU, ← hr] at hle
    exact hle
  obtain ⟨W', hW'U', hW'eq⟩ := z169 p U'
  let W_lift : Submodule F (Fin m → F) := U ⊓ Submodule.comap projI W'
  have hW_lift_le : W_lift ≤ U := inf_le_left
  let f : W_lift →ₗ[F] (Fin m' → F) := projI.domRestrict W_lift
  have hrange_f : LinearMap.range f = W' := by
    ext v
    simp only [LinearMap.mem_range, f, LinearMap.domRestrict_apply]
    constructor
    · rintro ⟨⟨w, _, hw2⟩, rfl⟩
      exact hw2
    · intro hv
      have hvU' : v ∈ z11 (Matrix.of u') := hW'U' hv
      rw [hu'_span, Submodule.mem_map] at hvU'
      rcases hvU' with ⟨w, hwU, rfl⟩
      exact ⟨⟨w, hwU, hv⟩, rfl⟩
  have hker_f : Submodule.map W_lift.subtype (LinearMap.ker f) = z16 U S := by
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.domRestrict_apply,
      Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨w0, hw0U, _⟩, h0, rfl⟩
      refine ⟨hw0U, fun a ha => ?_⟩
      have hja := congrFun h0 (eI.symm ⟨a, ha⟩)
      simpa [projI] using hja
    · intro ⟨hwU, hwS⟩
      have h0 : projI w = 0 := by
        ext j
        exact hwS (eI j).1 (eI j).2
      have hmem : w ∈ W_lift := ⟨hwU, by change projI w ∈ W'; rw [h0]; exact W'.zero_mem⟩
      exact ⟨⟨w, hmem⟩, h0, rfl⟩
  have hfin_ker : Module.finrank F (LinearMap.ker f) = r := by
    rw [hr, ← hker_f]
    have hdom : LinearMap.range (W_lift.subtype.domRestrict (LinearMap.ker f)) =
        Submodule.map W_lift.subtype (LinearMap.ker f) := by
      ext v; simp [Submodule.mem_map]
    rw [← hdom]
    exact (LinearEquiv.ofInjective (W_lift.subtype.domRestrict (LinearMap.ker f))
      (fun a b h => Subtype.ext (Subtype.ext h))).finrank_eq
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange_f, hfin_ker] at hnull
  have hsupp_sub : z23 W_lift ⊆ S ∪ (z23 W').image (fun j => (eI j).1) := by
    intro a ha
    rw [Finset.mem_union]
    by_cases haS : a ∈ S
    · exact Or.inl haS
    · right
      rw [Finset.mem_image]
      obtain ⟨w, hw, hwa⟩ := (Finset.mem_filter.mp ha).2
      refine ⟨eI.symm ⟨a, haS⟩, ?_, by simp⟩
      rw [z23, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, projI w, hw.2, ?_⟩
      simpa [projI] using hwa
  have hcard_le : (z23 W_lift).card ≤ S.card + (z23 W').card := by
    calc (z23 W_lift).card
        ≤ (S ∪ (z23 W').image (fun j => (eI j).1)).card := Finset.card_le_card hsupp_sub
      _ ≤ S.card + ((z23 W').image (fun j => (eI j).1)).card := Finset.card_union_le _ _
      _ ≤ S.card + (z23 W').card := Nat.add_le_add_left Finset.card_image_le _
  have h1 := z163 p hW_lift_le
  rw [hdimU] at h1
  have hsub_eq : n - Module.finrank F W_lift = Module.finrank F U' - Module.finrank F W' := by
    rw [hdimU']; omega
  rw [hsub_eq] at h1
  change BU p U ≤ S.card + BU p U'
  rw [← hW'eq]
  omega
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z147 {K : Type*} [Field K] {n : ℕ}
    (L : Submodule K (Fin n → K)) :
    let q := Module.finrank K L
    ∃ (P Q : Matrix (Fin n) (Fin n) K),
      P * Q = 1 ∧ Q * P = 1 ∧
      (∀ k : Fin n, (k : ℕ) < q → (fun i => P k i) ∈ L) ∧
      (∀ v ∈ L, ∃ c : Fin n → K, (∀ k : Fin n, ¬ (k : ℕ) < q → c k = 0) ∧
        v = ∑ k : Fin n, c k • (fun i => P k i)) := by
  intro q
  obtain ⟨L', hcompl⟩ := Submodule.exists_isCompl L
  have hdim_sum : Module.finrank K L + Module.finrank K L' = n := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
    rwa [Module.finrank_fin_fun] at h1
  let bL : Module.Basis (Fin q) K L := Module.finBasisOfFinrankEq K L rfl
  let bL' : Module.Basis (Fin (n - q)) K L' :=
    Module.finBasisOfFinrankEq K L' (by omega)
  let e_sum : Fin q ⊕ Fin (n - q) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (by omega)))
  let v_fun : Fin n → (Fin n → K) := fun k =>
    match e_sum.symm k with
    | Sum.inl i => (bL i : Fin n → K)
    | Sum.inr j => (bL' j : Fin n → K)
  have hv_li : LinearIndependent K v_fun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : ∑ i : Fin q, c (e_sum (Sum.inl i)) • (bL i : Fin n → K) +
        ∑ j : Fin (n - q), c (e_sum (Sum.inr j)) • (bL' j : Fin n → K) = 0 := by
      have h1 : ∑ k : Fin n, c k • v_fun k =
          ∑ x : Fin q ⊕ Fin (n - q), c (e_sum x) • v_fun (e_sum x) :=
        (Fintype.sum_equiv e_sum _ _ fun _ => rfl).symm
      rw [h1, Fintype.sum_sum_type] at hc
      simpa [v_fun] using hc
    have hmemL : ∑ i : Fin q, c (e_sum (Sum.inl i)) • (bL i : Fin n → K) ∈ L :=
      Submodule.sum_mem L fun i _ => Submodule.smul_mem L _ (bL i).2
    have hmemL' : ∑ j : Fin (n - q), c (e_sum (Sum.inr j)) • (bL' j : Fin n → K) ∈ L' :=
      Submodule.sum_mem L' fun j _ => Submodule.smul_mem L' _ (bL' j).2
    have hL0 : ∑ i : Fin q, c (e_sum (Sum.inl i)) • (bL i : Fin n → K) = 0 := by
      have hneg : ∑ i : Fin q, c (e_sum (Sum.inl i)) • (bL i : Fin n → K) =
          -(∑ j : Fin (n - q), c (e_sum (Sum.inr j)) • (bL' j : Fin n → K)) :=
        eq_neg_of_add_eq_zero_left hsplit
      have hboth : ∑ i : Fin q, c (e_sum (Sum.inl i)) • (bL i : Fin n → K) ∈ L ⊓ L' :=
        ⟨hmemL, hneg ▸ L'.neg_mem hmemL'⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hboth
      exact hboth
    have hL'0 : ∑ j : Fin (n - q), c (e_sum (Sum.inr j)) • (bL' j : Fin n → K) = 0 := by
      rw [hL0, zero_add] at hsplit; exact hsplit
    have hcL : ∀ i : Fin q, c (e_sum (Sum.inl i)) = 0 := by
      have hsub : ∑ i : Fin q, c (e_sum (Sum.inl i)) • bL i = 0 :=
        Subtype.ext (by simpa [Submodule.coe_sum] using hL0)
      exact Fintype.linearIndependent_iff.mp bL.linearIndependent _ hsub
    have hcL' : ∀ j : Fin (n - q), c (e_sum (Sum.inr j)) = 0 := by
      have hsub : ∑ j : Fin (n - q), c (e_sum (Sum.inr j)) • bL' j = 0 :=
        Subtype.ext (by simpa [Submodule.coe_sum] using hL'0)
      exact Fintype.linearIndependent_iff.mp bL'.linearIndependent _ hsub
    intro k
    cases h : e_sum.symm k with
    | inl i =>
      have hk : k = e_sum (Sum.inl i) := by rw [← h, Equiv.apply_symm_apply]
      rw [hk]; exact hcL i
    | inr j =>
      have hk : k = e_sum (Sum.inr j) := by rw [← h, Equiv.apply_symm_apply]
      rw [hk]; exact hcL' j
  let P : Matrix (Fin n) (Fin n) K := Matrix.of v_fun
  let f : (Fin n → K) →ₗ[K] (Fin n → K) := Pᵀ.mulVecLin
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : ∑ k : Fin n, c k • v_fun k = 0 := by
      ext a
      have ha := congrFun hc a
      simpa [f, P, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ha
    exact funext (Fintype.linearIndependent_iff.mp hv_li c hsum)
  have hf_bij : Function.Bijective f :=
    ⟨hf_inj, LinearMap.injective_iff_surjective.mp hf_inj⟩
  let e_lin : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.ofBijective f hf_bij
  let Q_T : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => e_lin.symm (Pi.single j 1) i
  have hQ_T_mulVec : ∀ w : Fin n → K, Q_T *ᵥ w = e_lin.symm w := by
    intro w
    have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : K) := by
      ext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    conv_rhs => rw [hw]
    rw [map_sum]
    ext i
    simp only [Matrix.mulVec, dotProduct, Q_T, Matrix.of_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e_lin.symm.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hPT_QT : Pᵀ * Q_T = 1 := by
    ext i j
    have h1 : (Pᵀ * Q_T) i j = ((Pᵀ * Q_T) *ᵥ Pi.single j 1) i := by
      simp [Matrix.mulVec_single]
    rw [h1, ← Matrix.mulVec_mulVec, hQ_T_mulVec]
    change e_lin (e_lin.symm (Pi.single j 1)) i = (1 : Matrix (Fin n) (Fin n) K) i j
    rw [e_lin.apply_symm_apply, Matrix.one_apply, Pi.single_apply]
  have hQT_PT : Q_T * Pᵀ = 1 := by
    ext i j
    have h1 : (Q_T * Pᵀ) i j = ((Q_T * Pᵀ) *ᵥ Pi.single j 1) i := by
      simp [Matrix.mulVec_single]
    rw [h1, ← Matrix.mulVec_mulVec, hQ_T_mulVec]
    change e_lin.symm (e_lin (Pi.single j 1)) i = (1 : Matrix (Fin n) (Fin n) K) i j
    rw [e_lin.symm_apply_apply, Matrix.one_apply, Pi.single_apply]
  let Q : Matrix (Fin n) (Fin n) K := Q_Tᵀ
  have hPQ : P * Q = 1 := by
    have h1 := congrArg Matrix.transpose hQT_PT
    simpa [Q, Matrix.transpose_mul] using h1
  have hQP : Q * P = 1 := by
    have h1 := congrArg Matrix.transpose hPT_QT
    simpa [Q, Matrix.transpose_mul] using h1
  refine ⟨P, Q, hPQ, hQP, ?_, ?_⟩
  · intro k hk
    have hsymm : e_sum.symm k = Sum.inl ⟨(k : ℕ), hk⟩ := by
      apply e_sum.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp [e_sum, finSumFinEquiv]
    change v_fun k ∈ L
    simp only [v_fun, hsymm]
    exact (bL ⟨(k : ℕ), hk⟩).2
  · intro v hv
    let coeffs : Fin q → K := fun i => bL.repr ⟨v, hv⟩ i
    refine ⟨fun k => if hk : (k : ℕ) < q then coeffs ⟨(k : ℕ), hk⟩ else 0,
      fun k hk => dif_neg hk, ?_⟩
    have hrepr := congrArg Subtype.val (bL.sum_repr ⟨v, hv⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hrepr
    rw [← hrepr]
    have hsum_eq : ∑ k : Fin n,
        (if hk : (k : ℕ) < q then coeffs ⟨(k : ℕ), hk⟩ else 0) • (fun i => P k i) =
        ∑ x : Fin q ⊕ Fin (n - q),
          (if hk : ((e_sum x : Fin n) : ℕ) < q then coeffs ⟨(e_sum x : ℕ), hk⟩ else 0) •
            v_fun (e_sum x) :=
      (Fintype.sum_equiv e_sum _ _ fun _ => rfl).symm
    rw [hsum_eq, Fintype.sum_sum_type]
    have hright0 : ∑ j : Fin (n - q),
        (if hk : ((e_sum (Sum.inr j) : Fin n) : ℕ) < q then
          coeffs ⟨(e_sum (Sum.inr j) : ℕ), hk⟩ else 0) • v_fun (e_sum (Sum.inr j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hge : ¬ ((e_sum (Sum.inr j) : Fin n) : ℕ) < q := by
        simp [e_sum, finSumFinEquiv]
      rw [dif_neg hge, zero_smul]
    rw [hright0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : ((e_sum (Sum.inl i) : Fin n) : ℕ) < q := by
      simp [e_sum, finSumFinEquiv]
    have hfin : (⟨((e_sum (Sum.inl i) : Fin n) : ℕ), hlt⟩ : Fin q) = i := by
      ext; simp [e_sum, finSumFinEquiv]
    rw [dif_pos hlt, hfin]
    simp only [v_fun, Equiv.symm_apply_apply, coeffs]
end Prop7Helpers
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem proposition7.{u} {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∀ (n : ℕ) {K : Type u} [Field K] [CharP K p] {m : ℕ}
      (u : Fin n → Fin m → K),
      LinearIndependent K u →
      (∀ h : ℤ, h < (BU p (z11 (Matrix.of u)) : ℤ) →
        z8 p
          (z0.z2 p
            (fun i a => MvPolynomial.C (u i a))
            (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K))) h) ∧
      (∀ h : ℤ, h < (BU p (z11 (Matrix.of u)) : ℤ) - (p : ℤ) * (n : ℤ) →
        z8 p
          (z0.z2 p u (fun _ => (0 : K))) h) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  intro K _ _ m u hli
  have hPart1 : ∀ h : ℤ, h < (BU p (z11 (Matrix.of u)) : ℤ) →
      z8 p
        (z0.z2 p
          (fun i a => MvPolynomial.C (u i a))
          (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K))) h := by
    let U := z11 (Matrix.of u)
    let D := z0.z2 p
      (fun i a => MvPolynomial.C (u i a))
      (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K))
    have hdimU : Module.finrank K U = n := by
      rw [show U = Submodule.span K (Set.range u) from rfl, finrank_span_eq_card hli, Fintype.card_fin]
    have hneg_van : ∀ h : ℤ, h < 0 → z8 p D h := by
      intro h hh x hx
      have hx0 : x = 0 := by
        funext ⟨S, I⟩
        apply hx.1 S I
        unfold z0.z18
        have h1 : (0 : ℤ) ≤ (p : ℤ) - 2 := by omega
        have h2 : (0 : ℤ) ≤ 2 * (S.card : ℤ) + ((p : ℤ) - 2) * (I.card : ℤ) := by
          nlinarith [Nat.cast_nonneg (α := ℤ) S.card, Nat.cast_nonneg (α := ℤ) I.card]
        omega
      rw [hx0]
      exact z5.zero
    intro h_target hh_target
    by_contra hnot_van
    have hbad_nonneg : 0 ≤ h_target := by
      by_contra hlt
      push_neg at hlt
      exact hnot_van (hneg_van h_target hlt)
    have hex_nat : ∃ k : ℕ, z55 p D (k : ℤ) := by
      refine ⟨h_target.toNat, ?_⟩
      rw [Int.toNat_of_nonneg hbad_nonneg]
      exact (z78 p D h_target).mp hnot_van
    let h₀ : ℕ := Nat.find hex_nat
    have hh₀_nz : z55 p D (h₀ : ℤ) := Nat.find_spec hex_nat
    have hh₀_lt : (h₀ : ℤ) < (BU p U : ℤ) := by
      have hle : h₀ ≤ h_target.toNat := Nat.find_min' hex_nat (by
        rw [Int.toNat_of_nonneg hbad_nonneg]
        exact (z78 p D h_target).mp hnot_van)
      have hleZ : (h₀ : ℤ) ≤ h_target := by
        have h1 : (h₀ : ℤ) ≤ (h_target.toNat : ℤ) := by exact_mod_cast hle
        rwa [Int.toNat_of_nonneg hbad_nonneg] at h1
      exact lt_of_le_of_lt hleZ hh_target
    have hh₀_min : ∀ h < (h₀ : ℤ), z8 p D h := by
      intro h hh
      by_cases hneg : h < 0
      · exact hneg_van h hneg
      · push_neg at hneg
        by_contra hnv
        have hlt_nat : h.toNat < h₀ := by
          have h1 : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hneg
          omega
        exact Nat.find_min hex_nat hlt_nat (by
          rw [Int.toNat_of_nonneg hneg]
          exact (z78 p D h).mp hnv)
    let l : Fin m → MvPolynomial (Fin n) K :=
      fun a => ∑ i : Fin n, MvPolynomial.C ((u i a) ^ p) * MvPolynomial.X i
    let killSet : z0 (MvPolynomial (Fin n) K) m n → Finset (Fin m) :=
      fun z => Finset.univ.filter fun a => z5 p D (h₀ : ℤ) (l a • z)
    let sizes : Finset ℕ := (Finset.range (m + 1)).filter fun k =>
      ∃ z, z28 p D (h₀ : ℤ) z ∧ ¬ z5 p D (h₀ : ℤ) z ∧ (killSet z).card = k
    have hsizes_ne : sizes.Nonempty := by
      rcases hh₀_nz with ⟨z₀, hz₀_cyc, hz₀_nb⟩
      refine ⟨(killSet z₀).card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, z₀, hz₀_cyc, hz₀_nb, rfl⟩⟩
      have hle : (killSet z₀).card ≤ m :=
        (Finset.card_le_univ _).trans (by simp)
      omega
    let kmax : ℕ := sizes.max' hsizes_ne
    have hkmax_mem : kmax ∈ sizes := Finset.max'_mem sizes hsizes_ne
    obtain ⟨z, hz_cyc, hz_nb, hz_card⟩ := (Finset.mem_filter.mp hkmax_mem).2
    have hz_max : ∀ y, z28 p D (h₀ : ℤ) y → ¬ z5 p D (h₀ : ℤ) y →
        (killSet y).card ≤ (killSet z).card := by
      intro y hy_cyc hy_nb
      rw [hz_card]
      refine Finset.le_max' sizes (killSet y).card (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, y, hy_cyc, hy_nb, rfl⟩)
      have hle : (killSet y).card ≤ m := (Finset.card_le_univ _).trans (by simp)
      omega
    let I : Finset (Fin m) := killSet z
    let S : Finset (Fin m) := Finset.univ \ I
    let W := z16 U S
    let r : ℕ := Module.finrank K W
    let lVec : Fin m → (Fin n → K) := fun a i => (u i a) ^ p
    let L_span : Submodule K (Fin n → K) := Submodule.span K (lVec '' (I : Set (Fin m)))
    have hdimL : Module.finrank K L_span = n - r := by
      let M_I : Matrix (Fin n) (Fin m) K :=
        Matrix.of fun i a => if a ∈ S then 0 else u i a
      have hnull := z38 (Matrix.of u) hli S
      simp only [Matrix.of_apply] at hnull
      have hrank_M_I : M_I.rank = n - r := by
        change Module.finrank K W + M_I.rank = n at hnull
        change M_I.rank = n - Module.finrank K W
        omega
      have : Fact p.Prime := ⟨hp⟩
      let frob : K →+* K :=
        { toFun := fun x => x ^ p
          map_one' := one_pow p
          map_mul' := fun x y => mul_pow x y p
          map_zero' := zero_pow hp.ne_zero
          map_add' := fun x y => add_pow_char x y p }
      have hrank_frob : (M_I.map frob).rank = n - r := by
        rw [z81 frob M_I, hrank_M_I]
      have hspan_eq : z11 (M_I.map frob)ᵀ = L_span := by
        apply le_antisymm
        · rw [z11, Submodule.span_le]
          rintro _ ⟨a, rfl⟩
          change (fun i => frob (M_I i a)) ∈ L_span
          by_cases haS : a ∈ S
          · have h0 : (fun i => frob (M_I i a)) = 0 := by
              ext i; simp [M_I, haS]
            rw [h0]; exact L_span.zero_mem
          · have haI : a ∈ I := by
              simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and] at haS
              exact not_not.mp haS
            have heq : (fun i => frob (M_I i a)) = lVec a := by
              ext i; simp [M_I, haS, frob, lVec]
            rw [heq]
            exact Submodule.subset_span ⟨a, haI, rfl⟩
        · rw [Submodule.span_le]
          rintro _ ⟨a, haI, rfl⟩
          have haS : a ∉ S := by
            simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
            exact haI
          have heq : lVec a = (fun i => ((M_I.map frob)ᵀ) a i) := by
            ext i; simp [M_I, haS, frob, lVec]
          rw [heq]
          exact Submodule.subset_span ⟨a, rfl⟩
      rw [← hspan_eq, z97, Matrix.rank_transpose, hrank_frob]
    have hr_le : r ≤ n := by
      have hle : Module.finrank K W ≤ Module.finrank K U := Submodule.finrank_mono (z118 U S)
      rw [hdimU] at hle
      exact hle
    let q : ℕ := n - r
    have hqr : q + r = n := Nat.sub_add_cancel hr_le
    obtain ⟨P, Q, hPQ, hQP, hP_mem, hP_span⟩ := z147 L_span
    have hP_mem' : ∀ k : Fin n, (k : ℕ) < q → (fun i => P k i) ∈ L_span := by
      intro k hk; exact hP_mem k (by rwa [hdimL])
    have hP_span' : ∀ v ∈ L_span, ∃ c : Fin n → K, (∀ k : Fin n, ¬ (k : ℕ) < q → c k = 0) ∧
        v = ∑ k : Fin n, c k • (fun i => P k i) := by
      intro v hv
      obtain ⟨c, hc0, hceq⟩ := hP_span v hv
      exact ⟨c, fun k hk => hc0 k (by rwa [hdimL]), hceq⟩
    let Φ₀ : MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin n) K :=
      z41 P Q hPQ hQP
    let e_qr : MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin (q + r)) K :=
      z17 K (finCongr hqr.symm)
    let Φ : MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin (q + r)) K := Φ₀.trans e_qr
    let τ_Φ : Fin n → MvPolynomial (Fin (q + r)) K := fun i => Φ (MvPolynomial.X i)
    have hΦ_C : ∀ c : K, Φ (MvPolynomial.C c) = MvPolynomial.C c := by
      intro c; simp [Φ, Φ₀, e_qr]
    have hτ_Φ_homog : ∀ i : Fin n, z10 1 (τ_Φ i) := by
      intro i
      simp only [τ_Φ, Φ, Φ₀, e_qr, RingEquiv.trans_apply, z276,
        map_sum, map_mul, renameRingEquiv_C, z40]
      exact isPolyHomog_sum Finset.univ _ fun j _ => z278 _ _
    let D_Φ := z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ_Φ
    have hu_Φ : (fun i a => Φ (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      funext i a; exact hΦ_C (u i a)
    let z_Φ : z0 (MvPolynomial (Fin (q + r)) K) m n := z0.z19 Φ.toRingHom z
    have hz_Φ_cyc : z28 p D_Φ (h₀ : ℤ) z_Φ := by
      have h1 := (z51 Φ (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := (h₀ : ℤ))
        (x := z)).mpr hz_cyc
      simpa only [hu_Φ] using h1
    have hz_Φ_nb : ¬ z5 p D_Φ (h₀ : ℤ) z_Φ := by
      intro hb
      apply hz_nb
      exact (z12 Φ (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := (h₀ : ℤ))
        (x := z)).mp (by simpa only [hu_Φ] using hb)
    have hvan_Φ : ∀ h' < (h₀ : ℤ), z8 p D_Φ h' := by
      intro h' hh'
      have h1 := (z20 Φ (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := h')).mpr (hh₀_min h' hh')
      simpa only [hu_Φ] using h1
    have hbdry_Φ_iff : ∀ f : MvPolynomial (Fin n) K,
        z5 p D_Φ (h₀ : ℤ) (Φ f • z_Φ) ↔ z5 p D (h₀ : ℤ) (f • z) := by
      intro f
      have h1 := z12 Φ (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := (h₀ : ℤ))
        (x := f • z)
      rw [z0.z48] at h1
      have h2 : Φ.toRingHom f = Φ f := rfl
      rw [h2, hu_Φ] at h1
      exact h1
    have hL_span_kill : ∀ v ∈ L_span,
        z5 p D (h₀ : ℤ) ((∑ i : Fin n, MvPolynomial.C (v i) * MvPolynomial.X i) • z) := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨a, haI, rfl⟩
        exact (Finset.mem_filter.mp haI).2
      · simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_smul]
        exact z5.zero
      · intro x y _ _ hx hy
        have hadd : (∑ i : Fin n, MvPolynomial.C ((x + y) i) * MvPolynomial.X i) =
            (∑ i : Fin n, MvPolynomial.C (x i) * MvPolynomial.X i) +
            (∑ i : Fin n, MvPolynomial.C (y i) * MvPolynomial.X i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp [add_mul]
        rw [hadd, add_smul]
        exact hx.add hy
      · intro c x _ hx
        have hsmul : (∑ i : Fin n, MvPolynomial.C ((c • x) i) * MvPolynomial.X i) =
            MvPolynomial.C c * (∑ i : Fin n, MvPolynomial.C (x i) * MvPolynomial.X i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
        rw [hsmul, mul_smul]
        exact hx.smul _
    have hkill_Φ : ∀ k : Fin (q + r), (k : ℕ) < q →
        z5 p D_Φ (h₀ : ℤ) ((MvPolynomial.X k : MvPolynomial (Fin (q + r)) K) • z_Φ) := by
      intro k hk
      let k' : Fin n := finCongr hqr k
      have hk' : (k' : ℕ) < q := hk
      have hX_eq : (MvPolynomial.X k : MvPolynomial (Fin (q + r)) K) =
          Φ (∑ i : Fin n, MvPolynomial.C (P k' i) * MvPolynomial.X i) := by
        simp only [Φ, RingEquiv.trans_apply, Φ₀, z120, e_qr, z40]
        congr 1
      rw [hX_eq, hbdry_Φ_iff]
      exact hL_span_kill (fun i => P k' i) (hP_mem' k' hk')
    have hdrop_I_zero : ∀ a ∈ I, z13 K q r (Φ (l a)) = 0 := by
      intro a haI
      have hmem : lVec a ∈ L_span := Submodule.subset_span ⟨a, haI, rfl⟩
      obtain ⟨c, hc0, hceq⟩ := hP_span' (lVec a) hmem
      have hla_eq : l a = ∑ k : Fin n, MvPolynomial.C (c k) *
          (∑ i : Fin n, MvPolynomial.C (P k i) * MvPolynomial.X i) := by
        simp only [l, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi := congrFun hceq i
        simp only [lVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
        rw [hi, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_assoc]
      rw [hla_eq, map_sum, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_mul, map_mul, hΦ_C, z299]
      by_cases hkq : (k : ℕ) < q
      · have hΦk : Φ (∑ i : Fin n, MvPolynomial.C (P k i) * MvPolynomial.X i) =
            MvPolynomial.X (finCongr hqr.symm k) := by
          simp only [Φ, RingEquiv.trans_apply, Φ₀, z120, e_qr, z40]
        rw [hΦk, z236 K q r _ hkq, mul_zero]
      · rw [hc0 k hkq, map_zero, zero_mul]
    by_cases hS_empty : S = ∅
    ·
      have hr0 : r = 0 := by
        change Module.finrank K (z16 U S) = 0
        rw [hS_empty]
        have hbot : z16 U (∅ : Finset (Fin m)) = ⊥ := by
          ext v; simp only [Submodule.mem_bot]
          constructor
          · intro hv; ext a; exact hv.2 a (Finset.notMem_empty a)
          · rintro rfl; exact ⟨U.zero_mem, fun _ _ => rfl⟩
        rw [hbot, finrank_bot]
      have hqn : q = n := by omega
      obtain ⟨j₀, hz'_cyc, hz'_j, hz'_nb, hz'_kill⟩ :=
        z141 u τ_Φ hτ_Φ_homog hz_Φ_cyc hz_Φ_nb
      let z' := z75 j₀ z_Φ
      have hkill_z' : ∀ k : Fin (q + r), (k : ℕ) < q →
          z5 p D_Φ (h₀ : ℤ) ((MvPolynomial.X k : MvPolynomial (Fin (q + r)) K) • z') := by
        intro k hk
        exact hz'_kill (MvPolynomial.X k) (z10.X k) (hkill_Φ k hk)
      obtain ⟨w_bar, hw_bar_cyc, hw_bar_j, hw_bar_ann⟩ :=
        z87 hp u q r j₀ τ_Φ hτ_Φ_homog (h₀ : ℤ) z'
          hz'_j hvan_Φ hz'_cyc hkill_z'
      have hw_bar_nb : ¬ z5 p
          (z0.z2 p (fun i a => MvPolynomial.C (u i a))
            (fun i => z13 K q r (τ_Φ i))) ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) w_bar := by
        have h1 := hw_bar_ann 1
        rw [map_one, one_smul, one_smul] at h1
        exact fun hb => hz'_nb (h1.mp hb)
      have hw_bar_ne : w_bar ≠ 0 := by
        intro h0
        apply hw_bar_nb
        rw [h0]
        exact z5.zero
      let e_r0 : MvPolynomial (Fin r) K ≃+* MvPolynomial (Fin 0) K :=
        z17 K (finCongr hr0)
      let w0 : z0 (MvPolynomial (Fin 0) K) m n := z0.z19 e_r0.toRingHom w_bar
      have hw0_ne : w0 ≠ 0 := by
        intro h0
        apply hw_bar_ne
        funext idx
        have hq := congrFun h0 idx
        simp only [w0, z0.z56, Pi.zero_apply] at hq
        exact e_r0.injective (by simpa using hq)
      have hw0_wt : z0.z6 p ((h₀ : ℤ) - (p : ℤ) * (n : ℤ)) w0 := by
        have h1 := z0.z47 e_r0.toRingHom hw_bar_cyc.1
        rwa [hqn] at h1
      have hw0_j : z108 (j₀ + n) w0 := by
        have h1 := z104 (finCongr hr0) hw_bar_j
        rwa [hqn] at h1
      have hj_le : j₀ + n ≤ n := (z220 hw0_j hw0_ne).1
      have hj0 : j₀ = 0 := by omega
      rw [hj0, zero_add] at hw0_j
      have hwt_ge : ((p : ℤ) - 2) * (n : ℤ) ≤ (h₀ : ℤ) - (p : ℤ) * (n : ℤ) :=
        z258 hw0_j hw0_wt hw0_ne
      have hBU_le : BU p U ≤ 2 * (p - 1) * n := by
        simpa only [hdimU] using BU_le_top p U
      have hBU_leZ : (BU p U : ℤ) ≤ 2 * ((p : ℤ) - 1) * (n : ℤ) := by
        have h1 : (BU p U : ℤ) ≤ ((2 * (p - 1) * n : ℕ) : ℤ) := by exact_mod_cast hBU_le
        have h2 : ((2 * (p - 1) * n : ℕ) : ℤ) = 2 * ((p : ℤ) - 1) * (n : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.one_le]; push_cast; ring
        linarith
      linarith
    ·
      have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      obtain ⟨w_bar, hw_bar_cyc, hw_bar_ann⟩ :=
        z111 hp u q r τ_Φ (h₀ : ℤ) z_Φ hvan_Φ hz_Φ_cyc hkill_Φ
      let D_bar := z0.z2 p (fun i a => MvPolynomial.C (u i a))
        (fun i => z13 K q r (τ_Φ i))
      let f_orig : MvPolynomial (Fin n) K := ∏ a ∈ S, l a
      let f_bar : MvPolynomial (Fin r) K := z13 K q r (Φ f_orig)
      have hf_not_mem : ∀ k : ℕ, f_bar ^ k ∉ z265 p D_bar ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) w_bar := by
        intro k hk
        rw [z195] at hk
        have h1 : f_bar ^ k = z13 K q r (Φ (f_orig ^ k)) := by
          simp [f_bar]
        rw [h1, hw_bar_ann, hbdry_Φ_iff] at hk
        let L_list : List (Fin m) := (List.replicate k S.toList).flatten
        have hL_mem : ∀ a ∈ L_list, a ∈ S := by
          intro a ha
          simp only [L_list, List.mem_flatten, List.mem_replicate] at ha
          rcases ha with ⟨t, ⟨_, rfl⟩, hat⟩
          exact Finset.mem_toList.mp hat
        have hL_prod : (L_list.map l).prod = f_orig ^ k := by
          simp only [L_list, List.map_flatten, List.prod_flatten, List.map_replicate,
            List.prod_replicate]
          congr 1
          change (S.toList.map l).prod = ∏ a ∈ S, l a
          rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        rw [← hL_prod] at hk
        obtain ⟨a₀, y, ha₀S, hy_cyc, hy_nb, hy_ann, ha₀_kill⟩ :=
          z229 D (h₀ : ℤ) l z hz_cyc hz_nb S L_list hL_mem hk
        have hsub : I ⊆ killSet y := by
          intro a haI
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ a, hy_ann (Finset.mem_filter.mp haI).2⟩
        have ha₀_not_I : a₀ ∉ I := (Finset.mem_sdiff.mp ha₀S).2
        have ha₀_in_y : a₀ ∈ killSet y := Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀_kill⟩
        have hssub : I ⊂ killSet y := Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq => ha₀_not_I (heq ▸ ha₀_in_y)⟩
        have hlt := Finset.card_lt_card hssub
        have hle : (killSet y).card ≤ I.card := hz_max y hy_cyc hy_nb
        omega
      obtain ⟨P, hP_prime, hAnn_le, hf_notP⟩ :=
        z189 (z265 p D_bar ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) w_bar) f_bar hf_not_mem
      have : P.IsPrime := hP_prime
      let _ : CharP (MvPolynomial (Fin r) K) p := z167
      have hres_nz := z292 hp hp2
        (fun i a => MvPolynomial.C (u i a)) (fun i => z13 K q r (τ_Φ i))
        ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) w_bar hw_bar_cyc P hAnn_le
      let L_res := IsLocalRing.ResidueField (Localization.AtPrime P)
      let ψ_res : MvPolynomial (Fin r) K →+* L_res :=
        (IsLocalRing.residue (Localization.AtPrime P)).comp
          (algebraMap (MvPolynomial (Fin r) K) (Localization.AtPrime P))
      let L' : Type u := AlgebraicClosure L_res
      let ι_alg : L_res →+* L' := algebraMap L_res L'
      let ψ_r : MvPolynomial (Fin r) K →+* L' := ι_alg.comp ψ_res
      let ψ_full : MvPolynomial (Fin n) K →+* L' :=
        ψ_r.comp ((z13 K q r).comp Φ.toRingHom)
      let φ_K : K →+* L' := ψ_full.comp MvPolynomial.C
      let u_ext : Fin n → Fin m → L' := fun i a => φ_K (u i a)
      let lam : Fin n → L' := fun i => ψ_full (MvPolynomial.X i)
      let _ : CharP L' p :=
        ⟨fun k => by
          rw [← map_natCast φ_K, map_eq_zero_iff φ_K φ_K.injective, CharP.cast_eq_zero_iff K p k]⟩
      have hL'_nz : z55 p (z0.z2 p u_ext lam)
          ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) := by
        have h1 := z208 ι_alg hres_nz
        have hu_eq : (fun i a => ι_alg (ψ_res (MvPolynomial.C (u i a)))) = u_ext := by
          ext i a
          simp only [u_ext, φ_K, ψ_full, ψ_r, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
            RingHom.coe_coe, hΦ_C, z299]
        have hτ_eq : (fun i => ι_alg (ψ_res (z13 K q r (τ_Φ i)))) = lam := by
          ext i; rfl
        rwa [hu_eq, hτ_eq] at h1
      have hψ_I : ∀ a ∈ I, ψ_full (l a) = 0 := by
        intro a haI
        simp only [ψ_full, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          hdrop_I_zero a haI, map_zero]
      have hψ_f_ne : ψ_full f_orig ≠ 0 := by
        change ι_alg (ψ_res f_bar) ≠ 0
        intro h0
        have hres0 : ψ_res f_bar = 0 := ι_alg.injective (by rwa [map_zero])
        have hmem_max : algebraMap (MvPolynomial (Fin r) K) (Localization.AtPrime P) f_bar ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
          (IsLocalRing.residue_eq_zero_iff _).mp hres0
        have hnot_unit : ¬ IsUnit (algebraMap (MvPolynomial (Fin r) K) (Localization.AtPrime P) f_bar) :=
          (IsLocalRing.mem_maximalIdeal _).mp hmem_max
        exact hnot_unit (IsLocalization.map_units (Localization.AtPrime P) (⟨f_bar, hf_notP⟩ : P.primeCompl))
      have hψ_S : ∀ a ∈ S, ψ_full (l a) ≠ 0 := by
        intro a haS h0
        apply hψ_f_ne
        simp only [f_orig, map_prod]
        exact Finset.prod_eq_zero haS h0
      have hroot : ∀ i : Fin n, ∃ β : L', β ^ p = lam i :=
        fun i => z209 hp (lam i)
      let β : Fin n → L' := fun i => Classical.choose (hroot i)
      have hβ_pow : ∀ i : Fin n, (β i) ^ p = lam i :=
        fun i => Classical.choose_spec (hroot i)
      let L_vec : Fin m → L' := fun a => ∑ i : Fin n, β i * u_ext i a
      have hL_pow : ∀ a : Fin m, (L_vec a) ^ p = ψ_full (l a) := by
        intro a
        rw [show L_vec a = ∑ i : Fin n, β i * u_ext i a from rfl, z282 hp]
        simp only [l, map_sum, map_mul, map_pow]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, hβ_pow i, mul_comm]
        rfl
      have hS_eq : S = vecSupp L_vec := by
        ext a
        simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro haS h0
          apply hψ_S a haS
          rw [← hL_pow a, h0, zero_pow hp.ne_zero]
        · intro hne
          by_contra haS
          have haI : a ∈ I := by
            simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and] at haS
            exact not_not.mp haS
          have hpow0 : (L_vec a) ^ p = 0 := by rw [hL_pow a, hψ_I a haI]
          exact hne (eq_zero_of_pow_eq_zero hpow0)
      have hβ_ne : ∃ i : Fin n, β i ≠ 0 := by
        rcases hS_ne with ⟨a, haS⟩
        rw [hS_eq, vecSupp, Finset.mem_filter] at haS
        by_contra hall
        push_neg at hall
        apply haS.2
        simp [L_vec, hall]
      have hu_ext_li : LinearIndependent L' u_ext := by
        have h1 := z114 φ_K (Matrix.of u) hli
        simpa only [Matrix.map_apply, Matrix.of_apply] using h1
      have hr_ext : r = Module.finrank L' (z16 (z11 (Matrix.of u_ext)) S) := by
        have h1 := z38 (Matrix.of u) hli S
        have h2 := z38 (Matrix.of u_ext) hu_ext_li S
        simp only [Matrix.of_apply] at h1 h2
        have hM_eq : (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then (0 : L') else u_ext i a) =
            (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then (0 : K) else u i a).map φ_K := by
          ext i a; simp only [Matrix.of_apply, Matrix.map_apply, u_ext]; split_ifs <;> simp
        rw [hM_eq, z81] at h2
        change Module.finrank K (z16 (z11 (Matrix.of u)) S) = _
        omega
      have hr_pos : 1 ≤ r := by
        have hL_mem : L_vec ∈ z16 (z11 (Matrix.of u_ext)) S := by
          refine ⟨?_, fun a haS => ?_⟩
          · have hlin : L_vec = ∑ i : Fin n, β i • u_ext i := by
              ext a; simp [L_vec]
            rw [hlin]
            exact Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          · by_contra hne
            exact haS (hS_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
        have hL_ne0 : L_vec ≠ 0 := by
          rcases hS_ne with ⟨a, haS⟩
          rw [hS_eq, vecSupp, Finset.mem_filter] at haS
          intro h0; exact haS.2 (congrFun h0 a)
        have hne_bot : z16 (z11 (Matrix.of u_ext)) S ≠ ⊥ := by
          intro hbot; rw [hbot, Submodule.mem_bot] at hL_mem; exact hL_ne0 hL_mem
        have hne0 : Module.finrank L' (z16 (z11 (Matrix.of u_ext)) S) ≠ 0 :=
          fun hz => hne_bot (Submodule.finrank_eq_zero.mp hz)
        omega
      let m' : ℕ := Fintype.card {a : Fin m // a ∉ S}
      let eI : Fin m' ≃ {a : Fin m // a ∉ S} := (Fintype.equivFin {a : Fin m // a ∉ S}).symm
      let projI : (Fin m → L') →ₗ[L'] (Fin m' → L') :=
        { toFun := fun v j => v (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let U_ext := z11 (Matrix.of u_ext)
      let U' := Submodule.map projI U_ext
      have hdimU_ext : Module.finrank L' U_ext = n := by
        rw [show U_ext = Submodule.span L' (Set.range u_ext) from rfl,
            finrank_span_eq_card hu_ext_li, Fintype.card_fin]
      have hdimU' : Module.finrank L' U' = n - r := by
        let g : U_ext →ₗ[L'] (Fin m' → L') := projI.domRestrict U_ext
        have hrg : LinearMap.range g = U' := by
          ext v; simp [g, U', Submodule.mem_map]
        have hkg : Submodule.map U_ext.subtype (LinearMap.ker g) = z16 U_ext S := by
          ext v
          simp only [Submodule.mem_map, LinearMap.mem_ker, g, LinearMap.domRestrict_apply,
            Submodule.coe_subtype]
          constructor
          · rintro ⟨⟨w, hwU⟩, hw0, rfl⟩
            refine ⟨hwU, fun a ha => ?_⟩
            have := congrFun hw0 (eI.symm ⟨a, ha⟩)
            simpa [projI] using this
          · intro ⟨hwU, hwS⟩
            refine ⟨⟨v, hwU⟩, ?_, rfl⟩
            ext j; exact hwS (eI j).1 (eI j).2
        have hfin_k : Module.finrank L' (LinearMap.ker g) = Module.finrank L' (z16 U_ext S) := by
          rw [← hkg]
          have hdom : LinearMap.range (U_ext.subtype.domRestrict (LinearMap.ker g)) =
              Submodule.map U_ext.subtype (LinearMap.ker g) := by
            ext v; simp [Submodule.mem_map]
          rw [← hdom]
          exact (LinearEquiv.ofInjective (U_ext.subtype.domRestrict (LinearMap.ker g))
            (fun a b h => Subtype.ext (Subtype.ext h))).finrank_eq
        have hnull := LinearMap.finrank_range_add_finrank_ker g
        rw [hrg, hfin_k, ← hr_ext, hdimU_ext] at hnull
        omega
      let bU' : Module.Basis (Fin (n - r)) L' U' := Module.finBasisOfFinrankEq L' U' hdimU'
      let u' : Fin (n - r) → Fin m' → L' := fun k => (bU' k : Fin m' → L')
      have hu'_li : LinearIndependent L' u' := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsub : ∑ k : Fin (n - r), c k • bU' k = 0 :=
          Subtype.ext (by simpa [Submodule.coe_sum, u'] using hc)
        exact Fintype.linearIndependent_iff.mp bU'.linearIndependent c hsub
      have hu'_span : z11 (Matrix.of u') = U' := by
        apply le_antisymm
        · rw [z11, Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          exact (bU' k).2
        · intro v hv
          have hr := congrArg Subtype.val (bU'.sum_repr ⟨v, hv⟩)
          simp only [Submodule.coe_sum, SetLike.val_smul] at hr
          rw [← hr]
          exact Submodule.sum_mem _ fun k _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      have hnr_lt : n - r < n := by omega
      have hIH_C0 := (ih (n - r) hnr_lt u' hu'_li).2
      have hL6 := lemma6_fiber hp hp2 u_ext hu_ext_li β hβ_ne S hS_eq hr_ext eI u' hu'_li hu'_span
        ((BU p (z11 (Matrix.of u')) : ℤ) - (p : ℤ) * ((n - r : ℕ) : ℤ)) hIH_C0
      have hL'_nz' : z55 p (z0.z2 p u_ext (fun i => (β i) ^ p))
          ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) := by
        have hlam_eq : (fun i => (β i) ^ p) = lam := funext hβ_pow
        rwa [hlam_eq]
      have hge : (S.card : ℤ) + ((BU p (z11 (Matrix.of u')) : ℤ) - (p : ℤ) * ((n - r : ℕ) : ℤ)) ≤
          (h₀ : ℤ) - (p : ℤ) * (q : ℤ) := by
        by_contra hlt
        push_neg at hlt
        exact (z78 _ _ _).mpr hL'_nz' (hL6 _ hlt)
      have hBU_ext : BU p U_ext = BU p U := by
        have hM : Matrix.of u_ext = (Matrix.of u).map φ_K := rfl
        rw [show U_ext = z11 (Matrix.of u_ext) from rfl, hM]
        exact z303 φ_K p (Matrix.of u) hli
      have hBU_le : BU p U ≤ S.card + BU p (z11 (Matrix.of u')) := by
        rw [← hBU_ext]
        exact z245 u_ext hu_ext_li S hr_ext eI u' hu'_li hu'_span
      have hBU_leZ : (BU p U : ℤ) ≤ (S.card : ℤ) + (BU p (z11 (Matrix.of u')) : ℤ) := by
        exact_mod_cast hBU_le
      have hq_eq : ((n - r : ℕ) : ℤ) = (q : ℤ) := rfl
      rw [hq_eq] at hge
      linarith
  exact ⟨hPart1, z262 hp u (BU p (z11 (Matrix.of u)) : ℤ) hPart1⟩

section ProdPow
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def prodPow (p : ℕ) {R : Type*} [CommRing R] {n m : ℕ} (u : Fin n → Fin m → R) :
    z1 R m :=
  ∏ i : Fin n, (z1.z3 (u i)) ^ (p - 1)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z1.z14.prod {R : Type*} [CommRing R] {m : ℕ} {ι : Type*}
    (s : Finset ι) (e : ι → ℕ) (f : ι → z1 R m)
    (hf : ∀ i ∈ s, z1.z14 (e i) (f i)) :
    z1.z14 (∑ i ∈ s, e i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty]
      exact z1.z14.one
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma prodPow_isHomog (p : ℕ) {R : Type*} [CommRing R] {n m : ℕ} (u : Fin n → Fin m → R) :
    (prodPow p u).z14 (n * (p - 1)) := by
  have h := z1.z14.prod Finset.univ (fun _ : Fin n => (p - 1) * 1)
    (fun i : Fin n => (z1.z3 (u i)) ^ (p - 1))
    (fun i _ => (z1.z14.z3 (u i)).pow (p - 1))
  simpa [prodPow] using h
end ProdPow
section TargetPoly
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z140 (q : ℕ) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) : MvPolynomial (Fin m) R :=
  ∏ i : Fin n, (∑ j : Fin m, MvPolynomial.C (u i j) * MvPolynomial.X j) ^ q
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z112 (q : ℕ) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) (y : Fin n → R) : MvPolynomial (Fin m) R :=
  ∏ i : Fin n,
    (1 - (∑ j : Fin m, MvPolynomial.C (u i j) * MvPolynomial.X j - MvPolynomial.C (y i)) ^ q)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z238 (p : ℕ) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) :
    z1.toSqZero (z140 (p - 1) u) = prodPow p u := by
  simp only [z140, prodPow, map_prod, map_pow, z1.toSqZero_linForm]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z192 (p : ℕ) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) (J : Finset (Fin m)) :
    (z140 (p - 1) u).coeff (z1.sqfreeDeg J) = (prodPow p u).coeff J := by
  rw [← z1.z203, z238]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z159 {R : Type*} [CommRing R] {m : ℕ}
    {f : MvPolynomial (Fin m) R} {d : Fin m →₀ ℕ}
    (h : f.totalDegree < d.sum fun _ k => k) : f.coeff d = 0 := by
  by_contra hne
  have hmem : d ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : d.sum (fun _ k => k) ≤ f.totalDegree :=
    Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ k => k) hmem
  omega
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z286 {R : Type*} [CommRing R] {m : ℕ}
    (a b : MvPolynomial (Fin m) R) :
    (a - b).totalDegree ≤ max a.totalDegree b.totalDegree := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add a (-b)).trans ?_
  have hneg : (-b).totalDegree ≤ b.totalDegree := by
    apply MvPolynomial.totalDegree_le_of_support_subset
    intro d hd
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    simpa using hd
  exact max_le_max_left _ hneg
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z237 {R : Type*} [CommRing R] {m : ℕ}
    (r : R) (j : Fin m) :
    (MvPolynomial.C r * MvPolynomial.X j : MvPolynomial (Fin m) R).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hX : (MvPolynomial.X j : MvPolynomial (Fin m) R).totalDegree ≤ 1 := by
    rw [MvPolynomial.X]
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    simp
  exact hX
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z73 {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m → R) :
    (∑ j : Fin m, MvPolynomial.C (v j) * MvPolynomial.X j).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro j _
  exact z237 (v j) j
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z166 {R : Type*} [CommRing R] {m : ℕ} {ι : Type*}
    {q : ℕ} (hq : 1 ≤ q) (s : Finset ι)
    (H E : ι → MvPolynomial (Fin m) R)
    (hH : ∀ i ∈ s, (H i).totalDegree ≤ q)
    (hE : ∀ i ∈ s, (E i).totalDegree ≤ q - 1) :
    (∏ i ∈ s, (H i + E i)).totalDegree ≤ s.card * q ∧
    (∏ i ∈ s, H i).totalDegree ≤ s.card * q ∧
    ∀ d : Fin m →₀ ℕ, s.card * q ≤ (d.sum fun _ k => k) →
      (∏ i ∈ s, (H i + E i)).coeff d = (∏ i ∈ s, H i).coeff d := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨?_, ?_, ?_⟩
      · simp [MvPolynomial.totalDegree_one]
      · simp [MvPolynomial.totalDegree_one]
      · intro d _; simp
  | insert a s ha ih =>
      have hH' : ∀ i ∈ s, (H i).totalDegree ≤ q :=
        fun i hi => hH i (Finset.mem_insert_of_mem hi)
      have hE' : ∀ i ∈ s, (E i).totalDegree ≤ q - 1 :=
        fun i hi => hE i (Finset.mem_insert_of_mem hi)
      obtain ⟨hdegP, hdegQ, hcoeff⟩ := ih hH' hE'
      have hHa : (H a).totalDegree ≤ q := hH a (Finset.mem_insert_self a s)
      have hEa : (E a).totalDegree ≤ q - 1 := hE a (Finset.mem_insert_self a s)
      have hHEa : (H a + E a).totalDegree ≤ q := by
        refine (MvPolynomial.totalDegree_add _ _).trans ?_
        exact max_le hHa (by omega)
      rw [Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul,
          Finset.prod_insert ha, Finset.prod_insert ha]
      refine ⟨?_, ?_, ?_⟩
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        omega
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        omega
      · intro d hd
        set P := ∏ i ∈ s, (H i + E i)
        set Q := ∏ i ∈ s, H i
        rw [add_mul]
        have hEP_deg : (E a * P).totalDegree < d.sum fun _ k => k := by
          have h1 := MvPolynomial.totalDegree_mul (E a) P
          omega
        have hEP0 : (E a * P).coeff d = 0 := z159 hEP_deg
        have hadd : (H a * P + E a * P).coeff d = (H a * P).coeff d + (E a * P).coeff d :=
          congrArg (fun f => f d) (AddMonoidAlgebra.coeff_add (H a * P) (E a * P))
        rw [hadd, hEP0, add_zero]
        have hdiff0 : (H a * (P - Q)).coeff d = 0 := by
          rw [MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxadd : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have hsum : (x.1.sum fun _ k => k) + (x.2.sum fun _ k => k) = d.sum fun _ k => k := by
            rw [← hxadd]
            exact (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
          by_cases h1 : (H a).coeff x.1 = 0
          · rw [h1, zero_mul]
          · have hmem1 : x.1 ∈ (H a).support := MvPolynomial.mem_support_iff.mpr h1
            have hle1 : (x.1.sum fun _ k => k) ≤ (H a).totalDegree :=
              Finset.le_sup (f := fun t : Fin m →₀ ℕ => t.sum fun _ k => k) hmem1
            have hge2 : s.card * q ≤ x.2.sum fun _ k => k := by omega
            have hPQ : (P - Q).coeff x.2 = 0 := by
              rw [MvPolynomial.coeff_sub, hcoeff x.2 hge2, sub_self]
            rw [hPQ, mul_zero]
        have hsub : (H a * P).coeff d - (H a * Q).coeff d = 0 := by
          rw [← MvPolynomial.coeff_sub, ← mul_sub, hdiff0]
        exact sub_eq_zero.mp hsub
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z295 {q : ℕ} (hq : 1 ≤ q) {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m → R) (r : R) :
    let L : MvPolynomial (Fin m) R := ∑ j : Fin m, MvPolynomial.C (v j) * MvPolynomial.X j
    ∃ E : MvPolynomial (Fin m) R,
      E.totalDegree ≤ q - 1 ∧
      (1 - (L - MvPolynomial.C r) ^ q) = (-(L ^ q)) + E := by
  intro L
  let E : MvPolynomial (Fin m) R :=
    1 - ∑ k ∈ Finset.range q,
      L ^ k * (MvPolynomial.C (-r)) ^ (q - k) * ((q.choose k : ℕ) : MvPolynomial (Fin m) R)
  refine ⟨E, ?_, ?_⟩
  · refine (z286 _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_one]; omega
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro k hk
      have hklt : k < q := Finset.mem_range.mp hk
      have h1 : (L ^ k).totalDegree ≤ k := by
        refine (MvPolynomial.totalDegree_pow L k).trans ?_
        have hL := z73 v
        calc k * L.totalDegree ≤ k * 1 := Nat.mul_le_mul_left k hL
          _ = k := mul_one k
      have h2 : ((MvPolynomial.C (-r) : MvPolynomial (Fin m) R) ^ (q - k)).totalDegree = 0 := by
        rw [← map_pow, MvPolynomial.totalDegree_C]
      have h3 : (((q.choose k : ℕ) : MvPolynomial (Fin m) R)).totalDegree = 0 := by
        have : (((q.choose k : ℕ) : MvPolynomial (Fin m) R)) = MvPolynomial.C (q.choose k : R) := by
          simp
        rw [this, MvPolynomial.totalDegree_C]
      have hm1 := MvPolynomial.totalDegree_mul (L ^ k * (MvPolynomial.C (-r)) ^ (q - k))
        ((q.choose k : ℕ) : MvPolynomial (Fin m) R)
      have hm2 := MvPolynomial.totalDegree_mul (L ^ k) ((MvPolynomial.C (-r)) ^ (q - k))
      omega
  · have hpow : (L - MvPolynomial.C r) ^ q =
        (∑ k ∈ Finset.range q,
          L ^ k * (MvPolynomial.C (-r)) ^ (q - k) * ((q.choose k : ℕ) : MvPolynomial (Fin m) R)) +
          L ^ q := by
      have hsub : L - MvPolynomial.C r = L + MvPolynomial.C (-r) := by
        rw [map_neg, sub_eq_add_neg]
      rw [hsub, add_pow, Finset.sum_range_succ]
      simp
    rw [hpow]
    dsimp only [E]
    ring
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z204 {q : ℕ} (hq : 1 ≤ q) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) (y : Fin n → R) :
    (z112 q u y).totalDegree ≤ n * q := by
  let L : Fin n → MvPolynomial (Fin m) R :=
    fun i => ∑ j : Fin m, MvPolynomial.C (u i j) * MvPolynomial.X j
  have hex : ∀ i : Fin n, ∃ E : MvPolynomial (Fin m) R,
      E.totalDegree ≤ q - 1 ∧
      (1 - (L i - MvPolynomial.C (y i)) ^ q) = (-(L i ^ q)) + E :=
    fun i => z295 hq (u i) (y i)
  choose E hEdeg hEeq using hex
  have hHdeg : ∀ i ∈ (Finset.univ : Finset (Fin n)), (-(L i ^ q)).totalDegree ≤ q := by
    intro i _
    have hneg : (-(L i ^ q)).totalDegree ≤ (L i ^ q).totalDegree := by
      apply MvPolynomial.totalDegree_le_of_support_subset
      intro d hd
      rw [MvPolynomial.mem_support_iff] at hd ⊢
      simpa using hd
    refine hneg.trans ((MvPolynomial.totalDegree_pow (L i) q).trans ?_)
    have hL := z73 (u i)
    calc q * (L i).totalDegree ≤ q * 1 := Nat.mul_le_mul_left q hL
      _ = q := mul_one q
  have hmain := z166 hq (Finset.univ : Finset (Fin n))
    (fun i => -(L i ^ q)) E hHdeg (fun i _ => hEdeg i)
  have hprod_eq : z112 q u y = ∏ i : Fin n, (-(L i ^ q) + E i) := by
    unfold z112
    refine Finset.prod_congr rfl fun i _ => hEeq i
  rw [hprod_eq]
  simpa using hmain.1
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z266 {q : ℕ} (hq : 1 ≤ q) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) (y : Fin n → R) {d : Fin m →₀ ℕ}
    (hd : n * q ≤ d.sum fun _ k => k) :
    (z112 q u y).coeff d = (-1 : R) ^ n * (z140 q u).coeff d := by
  let L : Fin n → MvPolynomial (Fin m) R :=
    fun i => ∑ j : Fin m, MvPolynomial.C (u i j) * MvPolynomial.X j
  have hex : ∀ i : Fin n, ∃ E : MvPolynomial (Fin m) R,
      E.totalDegree ≤ q - 1 ∧
      (1 - (L i - MvPolynomial.C (y i)) ^ q) = (-(L i ^ q)) + E :=
    fun i => z295 hq (u i) (y i)
  choose E hEdeg hEeq using hex
  have hHdeg : ∀ i ∈ (Finset.univ : Finset (Fin n)), (-(L i ^ q)).totalDegree ≤ q := by
    intro i _
    have hneg : (-(L i ^ q)).totalDegree ≤ (L i ^ q).totalDegree := by
      apply MvPolynomial.totalDegree_le_of_support_subset
      intro e he
      rw [MvPolynomial.mem_support_iff] at he ⊢
      simpa using he
    refine hneg.trans ((MvPolynomial.totalDegree_pow (L i) q).trans ?_)
    have hL := z73 (u i)
    calc q * (L i).totalDegree ≤ q * 1 := Nat.mul_le_mul_left q hL
      _ = q := mul_one q
  have hmain := z166 hq (Finset.univ : Finset (Fin n))
    (fun i => -(L i ^ q)) E hHdeg (fun i _ => hEdeg i)
  have hprod_eq : z112 q u y = ∏ i : Fin n, (-(L i ^ q) + E i) := by
    unfold z112
    refine Finset.prod_congr rfl fun i _ => hEeq i
  have hcard : (Finset.univ : Finset (Fin n)).card * q ≤ d.sum fun _ k => k := by
    simpa using hd
  rw [hprod_eq, hmain.2.2 d hcard]
  have hneg_prod : (∏ i : Fin n, -(L i ^ q)) =
      MvPolynomial.C ((-1 : R) ^ n) * z140 q u := by
    have h1 : (∏ i : Fin n, -(L i ^ q)) =
        ∏ i : Fin n, ((-1 : MvPolynomial (Fin m) R) * L i ^ q) := by
      refine Finset.prod_congr rfl fun i _ => by ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hC : ((-1 : MvPolynomial (Fin m) R) ^ n) = MvPolynomial.C ((-1 : R) ^ n) := by
      simp
    rw [hC]
    rfl
  rw [hneg_prod, MvPolynomial.coeff_C_mul]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z170 {p n m : ℕ} [Fact p.Prime]
    (v : Fin m → (Fin n → ZMod p)) (y : Fin n → ZMod p) (x : Fin m → ZMod p)
    (heval : MvPolynomial.eval x (z112 (p - 1) (fun i j => v j i) y) ≠ 0) :
    ∑ j : Fin m, x j • v j = y := by
  ext i
  have hi : MvPolynomial.eval x
      (1 - (∑ j : Fin m, MvPolynomial.C (v j i) * MvPolynomial.X j - MvPolynomial.C (y i)) ^
        (p - 1)) ≠ 0 := by
    intro h0
    apply heval
    unfold z112
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  simp only [map_sub, map_one, map_pow, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X] at hi
  set z : ZMod p := (∑ j : Fin m, v j i * x j) - y i
  have hz : z = 0 := by
    by_contra hzne
    have hflt : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hzne
    exact hi (by rw [hflt, sub_self])
  have heq : ∑ j : Fin m, v j i * x j = y i := sub_eq_zero.mp hz
  rw [← heq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => mul_comm (x j) (v j i)
end TargetPoly
section Section2
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z226 {R : Type*} [CommRing R] {α : Type*} (A : Finset α) :
    ∑ K ∈ A.powerset, (-1 : R) ^ (A.card - K.card) = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha _ =>
      rw [if_neg (Finset.insert_ne_empty a s)]
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun K hK => ?_
          have hKsub : K ⊆ s := Finset.mem_powerset.mp hK
          have haK : a ∉ K := fun h => ha (hKsub h)
          have hKle : K.card ≤ s.card := Finset.card_le_card hKsub
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haK]
          have h1 : s.card + 1 - K.card = (s.card - K.card) + 1 := by omega
          have h2 : s.card + 1 - (K.card + 1) = s.card - K.card := by omega
          rw [h1, h2, pow_succ]
          ring
        · intro K₁ hK₁ K₂ hK₂ heq
          have ha₁ : a ∉ K₁ := fun h => ha (Finset.mem_powerset.mp hK₁ h)
          have ha₂ : a ∉ K₂ := fun h => ha (Finset.mem_powerset.mp hK₂ h)
          ext x
          by_cases hxa : x = a
          · subst hxa; simp [ha₁, ha₂]
          · have hmem := Finset.ext_iff.mp heq x
            simpa [Finset.mem_insert, hxa] using hmem
      · rw [Finset.disjoint_left]
        intro K hK1 hK2
        rcases Finset.mem_image.mp hK2 with ⟨K', _, rfl⟩
        exact ha (Finset.mem_powerset.mp hK1 (Finset.mem_insert_self a K'))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z288 {R : Type*} [CommRing R] {m : ℕ}
    (e : Fin m →₀ ℕ) (I : Finset (Fin m)) :
    (∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j)) =
      if e.support ⊆ I then 1 else 0 := by
  by_cases hsub : e.support ⊆ I
  · rw [if_pos hsub]
    refine Finset.prod_eq_one fun j hj => ?_
    rw [if_pos (hsub hj), one_pow]
  · rw [if_neg hsub]
    rw [Finset.not_subset] at hsub
    obtain ⟨j, hj_supp, hjI⟩ := hsub
    refine Finset.prod_eq_zero hj_supp ?_
    rw [if_neg hjI]
    exact zero_pow (Finsupp.mem_support_iff.mp hj_supp)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z211 {R : Type*} [CommRing R] {m : ℕ}
    (J : Finset (Fin m)) (e : Fin m →₀ ℕ) :
    ∑ I ∈ J.powerset, (-1 : R) ^ (J.card - I.card) *
        (∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j)) =
      if e.support = J then 1 else 0 := by
  simp_rw [z288]
  by_cases hsub : e.support ⊆ J
  · have hsum :
        ∑ I ∈ J.powerset, (-1 : R) ^ (J.card - I.card) * (if e.support ⊆ I then (1 : R) else 0) =
        ∑ K ∈ (J \ e.support).powerset, (-1 : R) ^ ((J \ e.support).card - K.card) := by
      have h1 :
          ∑ I ∈ J.powerset, (-1 : R) ^ (J.card - I.card) * (if e.support ⊆ I then (1 : R) else 0) =
          ∑ I ∈ J.powerset.filter (fun I => e.support ⊆ I), (-1 : R) ^ (J.card - I.card) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun I _ => ?_
        split_ifs <;> simp
      rw [h1]
      refine Finset.sum_nbij' (fun I => I \ e.support) (fun K => e.support ∪ K)
        ?_ ?_ ?_ ?_ ?_
      · intro I hI
        rcases Finset.mem_filter.mp hI with ⟨hIJ, _⟩
        exact Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hIJ) (Finset.Subset.refl _))
      · intro K hK
        have hKsub : K ⊆ J \ e.support := Finset.mem_powerset.mp hK
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩
        exact Finset.union_subset hsub (hKsub.trans Finset.sdiff_subset)
      · intro I hI
        exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hI).2
      · intro K hK
        have hdisj : Disjoint e.support K :=
          Disjoint.mono_right (Finset.mem_powerset.mp hK) disjoint_sdiff_self_right
        exact Finset.union_sdiff_cancel_left hdisj
      · intro I hI
        rcases Finset.mem_filter.mp hI with ⟨hIJ, heI⟩
        have hIJ' : I ⊆ J := Finset.mem_powerset.mp hIJ
        have hc1 := Finset.card_sdiff_add_card_eq_card hsub
        have hc2 := Finset.card_sdiff_add_card_eq_card heI
        have hcard_eq : J.card - I.card = (J \ e.support).card - (I \ e.support).card := by omega
        rw [hcard_eq]
    rw [hsum, z226]
    by_cases heq : e.support = J
    · have hemp : J \ e.support = ∅ := by rw [heq, Finset.sdiff_self]
      rw [if_pos hemp, if_pos heq]
    · have hne : J \ e.support ≠ ∅ := by
        intro hemp
        exact heq (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      rw [if_neg hne, if_neg heq]
  · have hne : e.support ≠ J := fun h => hsub (h ▸ Finset.Subset.refl J)
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun I hI => ?_
    have hnot : ¬ e.support ⊆ I := fun h => hsub (h.trans (Finset.mem_powerset.mp hI))
    rw [if_neg hnot, mul_zero]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z181 {R : Type*} [CommRing R] {m : ℕ}
    (J : Finset (Fin m)) (P : MvPolynomial (Fin m) R) (hdeg : P.totalDegree ≤ J.card) :
    ∑ I ∈ J.powerset, (-1 : R) ^ (J.card - I.card) *
        MvPolynomial.eval (fun j => if j ∈ I then (1 : R) else 0) P =
      P.coeff (z1.sqfreeDeg J) := by
  have heval : ∀ I : Finset (Fin m),
      MvPolynomial.eval (fun j => if j ∈ I then (1 : R) else 0) P =
        ∑ e ∈ P.support, P.coeff e *
          ∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j) := by
    intro I
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    symm
    refine Finset.prod_subset (Finset.subset_univ e.support) fun j _ hj => ?_
    rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ e ∈ P.support,
      ∑ I ∈ J.powerset,
          (-1 : R) ^ (J.card - I.card) *
            (P.coeff e * ∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j)) =
        if e = z1.sqfreeDeg J then P.coeff e else 0 := by
    intro e he
    have hpull :
        ∑ I ∈ J.powerset,
            (-1 : R) ^ (J.card - I.card) *
              (P.coeff e * ∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j)) =
          P.coeff e * ∑ I ∈ J.powerset,
            (-1 : R) ^ (J.card - I.card) *
              ∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => by ring
    rw [hpull, z211]
    have hle : (e.sum fun _ k => k) ≤ J.card :=
      (Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ k => k) he).trans hdeg
    by_cases heq : e = z1.sqfreeDeg J
    · subst heq
      have hsupp : (z1.sqfreeDeg J).support = J := by
        ext j; simp [Finsupp.mem_support_iff, z1.z71]
      rw [if_pos hsupp, if_pos rfl, mul_one]
    · rw [if_neg heq]
      by_cases hsupp : e.support = J
      · exfalso
        apply heq
        have hsum_le : ∑ j ∈ e.support, e j ≤ ∑ _j ∈ e.support, (1 : ℕ) := by
          simpa [Finsupp.sum, hsupp] using hle
        have h1_le : ∀ j ∈ e.support, 1 ≤ e j := fun j hj =>
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        have hsum_ge : ∑ _j ∈ e.support, (1 : ℕ) ≤ ∑ j ∈ e.support, e j :=
          Finset.sum_le_sum h1_le
        have hsum_eq : ∑ j ∈ e.support, e j = ∑ _j ∈ e.support, (1 : ℕ) :=
          le_antisymm hsum_le hsum_ge
        have hall1 : ∀ j ∈ e.support, e j = 1 := by
          intro j hj
          have hlt_false : ¬ (1 < e j) := by
            intro hlt
            have hstrict : ∑ _k ∈ e.support, (1 : ℕ) < ∑ k ∈ e.support, e k :=
              Finset.sum_lt_sum h1_le ⟨j, hj, hlt⟩
            omega
          have := h1_le j hj
          omega
        ext j
        rw [z1.z71, ← hsupp]
        by_cases hj : j ∈ e.support
        · rw [if_pos hj, hall1 j hj]
        · rw [if_neg hj]
          exact Finsupp.notMem_support_iff.mp hj
      · rw [if_neg hsupp, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : z1.sqfreeDeg J ∈ P.support
  · rw [Finset.sum_eq_single (z1.sqfreeDeg J)]
    · simp
    · intro e _ hne; simp [hne]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
    · intro e he
      have hne : e ≠ z1.sqfreeDeg J := fun h => hmem (h ▸ he)
      simp [hne]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem z164 {p n m : ℕ} (hp : p.Prime)
    (v : Fin m → (Fin n → ZMod p))
    (hprod : prodPow p (fun i j => v j i) ≠ 0) :
    ∀ y : Fin n → ZMod p, ∃ I : Finset (Fin m), ∑ j ∈ I, v j = y := by
  have : Fact p.Prime := ⟨hp⟩
  have hq : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hex : ∃ J : Finset (Fin m), (prodPow p (fun i j => v j i)).coeff J ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hprod
    apply z1.ext; intro S
    exact hall S
  obtain ⟨J, hJne⟩ := hex
  have hJcard : J.card = n * (p - 1) := by
    by_contra hne
    exact hJne (prodPow_isHomog p (fun i j => v j i) J hne)
  intro y
  let u : Fin n → Fin m → ZMod p := fun i j => v j i
  let Fy : MvPolynomial (Fin m) (ZMod p) := z112 (p - 1) u y
  have hdeg : Fy.totalDegree ≤ J.card := by
    rw [hJcard]
    exact z204 hq u y
  have hsum_deg : (z1.sqfreeDeg J).sum (fun _ k => k) = J.card := by
    have hsupp : (z1.sqfreeDeg J).support = J := by
      ext j; simp [Finsupp.mem_support_iff, z1.z71]
    rw [Finsupp.sum, hsupp]
    have h1 : ∀ j ∈ J, z1.sqfreeDeg J j = 1 := fun j hj => by
      rw [z1.z71, if_pos hj]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hcoeff_ne : Fy.coeff (z1.sqfreeDeg J) ≠ 0 := by
    have htop := z266 hq u y (d := z1.sqfreeDeg J) (by omega)
    rw [htop, z192]
    refine mul_ne_zero (pow_ne_zero n ?_) hJne
    exact neg_ne_zero.mpr one_ne_zero
  have halt := z181 J Fy hdeg
  have hexI : ∃ I ∈ J.powerset,
      MvPolynomial.eval (fun j => if j ∈ I then (1 : ZMod p) else 0) Fy ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hzero : Fy.coeff (z1.sqfreeDeg J) = 0 := by
      rw [← halt]
      refine Finset.sum_eq_zero fun I hI => ?_
      rw [hall I hI, mul_zero]
    exact hcoeff_ne hzero
  obtain ⟨I, _, hIeval⟩ := hexI
  refine ⟨I, ?_⟩
  have hv_eq := z170 v y
    (fun j => if j ∈ I then (1 : ZMod p) else 0) (by simpa [Fy, u] using hIeval)
  rw [← hv_eq]
  have hf : Finset.univ.filter (fun j : Fin m => j ∈ I) = I := by ext j; simp
  calc ∑ j ∈ I, v j = ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ∈ I), v j := by rw [hf]
    _ = ∑ j : Fin m, if j ∈ I then v j else 0 := Finset.sum_filter _ _
    _ = ∑ j : Fin m, (if j ∈ I then (1 : ZMod p) else 0) • v j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
end Section2
section SupportBridge
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z153 {F : Type*} [Field F] {n : ℕ}
    (b : Fin n → (Fin n → F)) (hb : LinearIndependent F b)
    (V : Submodule F (Fin n → F)) :
    Module.finrank F V ≤
      (Finset.univ.filter fun i : Fin n => ∃ v ∈ V, ∑ t : Fin n, v t * b i t ≠ 0).card := by
  let S : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n => ∃ v ∈ V, ∑ t : Fin n, v t * b i t ≠ 0
  let φ : (Fin n → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun v i => ∑ t : Fin n, v t * b i t
      map_add' := fun u v => by
        ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        ext i; simp [mul_assoc, Finset.mul_sum] }
  have hspan : Submodule.span F (Set.range b) = ⊤ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [eq_top_iff]
      intro x _
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0]
      exact Submodule.zero_mem _
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hcard : Fintype.card (Fin n) = Module.finrank F (Fin n → F) := by
        rw [Fintype.card_fin, Module.finrank_fin_fun]
      simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using
        (basisOfLinearIndependentOfCardEqFinrank hb hcard).span_eq
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    ext s
    have hs : (Pi.single s (1 : F) : Fin n → F) ∈ Submodule.span F (Set.range b) :=
      hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hs
    obtain ⟨c, hc⟩ := hs
    have h1 : v s = ∑ t : Fin n, v t * (Pi.single s (1 : F) : Fin n → F) t := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts; simp [Pi.single_eq_of_ne hts]
      · intro h; exact absurd (Finset.mem_univ s) h
    rw [h1, ← hc]
    calc
      ∑ t : Fin n, v t * (∑ i : Fin n, c i • b i) t
          = ∑ t : Fin n, ∑ i : Fin n, c i * (v t * b i t) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, c i * (∑ t : Fin n, v t * b i t) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin n, c i * (φ v i) := rfl
      _ = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [hv, Pi.zero_apply, mul_zero]
  let ψ : V →ₗ[F] ({i : Fin n // i ∈ S} → F) :=
    { toFun := fun v i => φ v.1 i.1
      map_add' := fun u v => by ext i; exact congrFun (φ.map_add u.1 v.1) i.1
      map_smul' := fun r v => by ext i; exact congrFun (φ.map_smul r v.1) i.1 }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply Subtype.ext
    apply hφ_inj
    rw [Submodule.coe_zero, map_zero]
    ext i
    by_cases hi : i ∈ S
    · exact congrFun hv ⟨i, hi⟩
    · by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, v.1, v.2, hne⟩)
  have hfin := LinearMap.finrank_le_finrank_of_injective hψ_inj
  simpa [Module.finrank_pi, Fintype.card_coe] using hfin
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z146 {F : Type*} [Field F] {p n m : ℕ} (hp : 2 ≤ p)
    (M : Matrix (Fin n) (Fin m) F)
    (hcond : ∀ V : Submodule F (Fin n → F), V ≠ ⊥ →
      (2 * Module.finrank F V - 1) * (p - 1) ≤
        (Finset.univ.filter fun j : Fin m => ∃ v ∈ V, ∑ i : Fin n, v i * M i j ≠ 0).card) :
    LinearIndependent F (fun i : Fin n => fun j : Fin m => M i j) ∧
      2 * (p - 1) * n < BU p (z11 M) + p := by
  let f : (Fin n → F) →ₗ[F] (Fin m → F) :=
    { toFun := fun v j => ∑ i : Fin n, v i * M i j
      map_add' := fun u v => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hvne
    let V : Submodule F (Fin n → F) := Submodule.span F {v}
    have hVne : V ≠ ⊥ := by
      intro hbot
      have hmem : v ∈ V := Submodule.subset_span (Set.mem_singleton v)
      rw [hbot, Submodule.mem_bot] at hmem
      exact hvne hmem
    have hVpos : 1 ≤ Module.finrank F V := by
      have hne0 : Module.finrank F V ≠ 0 := fun hz => hVne (Submodule.finrank_eq_zero.mp hz)
      omega
    have hge := hcond V hVne
    have hpos : 0 < (Finset.univ.filter fun j : Fin m =>
        ∃ w ∈ V, ∑ i : Fin n, w i * M i j ≠ 0).card := by
      have h3 : 0 < (2 * Module.finrank F V - 1) * (p - 1) :=
        Nat.mul_pos (by omega) (by omega)
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    obtain ⟨w, hwV, hwne⟩ := (Finset.mem_filter.mp hj).2
    rw [Submodule.mem_span_singleton] at hwV
    obtain ⟨α, rfl⟩ := hwV
    apply hwne
    have hfj : f v j = 0 := congrFun hv j
    calc
      ∑ i : Fin n, (α • v) i * M i j = α * f v j := by
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, mul_assoc]
      _ = 0 := by rw [hfj, mul_zero]
  have hli : LinearIndependent F (fun i : Fin n => fun j : Fin m => M i j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hfc : f c = 0 := by
      ext j
      have hj := congrFun hc j
      simpa [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    have hc0 : c = 0 := hf_inj (by rw [hfc, map_zero])
    exact fun i => congrFun hc0 i
  have hrange : LinearMap.range f = z11 M := by
    ext w
    simp only [LinearMap.mem_range, z11, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      ext j
      simp [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      ext j
      simp [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hfinU : Module.finrank F (z11 M) = n := by
    rw [z11, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨hli, ?_⟩
  have hbu : 2 * (p - 1) * Module.finrank F (z11 M) < BU p (z11 M) + p := by
    rw [BU_gt_iff hp (z11 M)]
    intro W hWU hWne
    let V : Submodule F (Fin n → F) := W.comap f
    have hmap : Submodule.map f V = W := by
      ext w
      simp only [Submodule.mem_map, Submodule.mem_comap, V]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · intro hw
        have hw_range : w ∈ LinearMap.range f := hrange ▸ hWU hw
        rcases hw_range with ⟨v, rfl⟩
        exact ⟨v, hw, rfl⟩
    have hVne : V ≠ ⊥ := by
      intro hbot
      apply hWne
      rw [← hmap, hbot, Submodule.map_bot]
    have hfinVW : Module.finrank F V = Module.finrank F W := by
      rw [← hmap]
      have hdom : LinearMap.range (f.domRestrict V) = Submodule.map f V := by
        ext w; simp [Submodule.mem_map]
      rw [← hdom]
      exact (LinearEquiv.ofInjective (f.domRestrict V)
        (fun a b h => Subtype.ext (hf_inj h))).finrank_eq
    have hsupp : z23 W =
        Finset.univ.filter (fun j : Fin m => ∃ v ∈ V, ∑ i : Fin n, v i * M i j ≠ 0) := by
      ext j
      simp only [z23, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, hwj⟩
        rw [← hmap, Submodule.mem_map] at hw
        rcases hw with ⟨v, hv, rfl⟩
        exact ⟨v, hv, hwj⟩
      · rintro ⟨v, hv, hvj⟩
        exact ⟨f v, hmap ▸ Submodule.mem_map_of_mem hv, hvj⟩
    rw [hsupp, ← hfinVW]
    exact hcond V hVne
  rwa [hfinU] at hbu
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z190 {p n m : ℕ} [Fact p.Prime]
    (B : Fin (2 * p - 2) → Fin n → (Fin n → ZMod p))
    (hB : ∀ b : Fin (2 * p - 2), LinearIndependent (ZMod p) (B b))
    (del : Finset (Fin (2 * p - 2) × Fin n))
    (hdel : del.card ≤ p - 1)
    (e : Fin m ≃
      {q : Fin (2 * p - 2) × Fin n //
        q ∈ (Finset.univ : Finset (Fin (2 * p - 2) × Fin n)) \ del}) :
    let M : Matrix (Fin n) (Fin m) (ZMod p) :=
      Matrix.of fun i j => B (e j).1.1 (e j).1.2 i
    LinearIndependent (ZMod p) (fun i : Fin n => fun j : Fin m => M i j) ∧
      2 * (p - 1) * n < BU p (z11 M) + p := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro M
  refine z146 hp M fun V hVne => ?_
  set r := Module.finrank (ZMod p) V
  have hr : 1 ≤ r := by
    have hne0 : r ≠ 0 := fun hz => hVne (Submodule.finrank_eq_zero.mp hz)
    omega
  let Sall : Finset (Fin (2 * p - 2) × Fin n) :=
    Finset.univ.filter fun q => ∃ v ∈ V, ∑ i : Fin n, v i * B q.1 q.2 i ≠ 0
  have hSall_card : (2 * p - 2) * r ≤ Sall.card := by
    have hfib : Sall.card =
        ∑ b : Fin (2 * p - 2),
          (Finset.univ.filter fun t : Fin n =>
            ∃ v ∈ V, ∑ i : Fin n, v i * B b t i ≠ 0).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := Prod.fst) (s := Sall) (t := (Finset.univ : Finset (Fin (2 * p - 2))))
        (fun _ _ => Finset.mem_univ _)
      rw [h1]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqS, hqb⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have := (Finset.mem_filter.mp hqS).2
        simpa [hqb] using this
      · intro q₁ hq₁ q₂ hq₂ heq
        have hb₁ := (Finset.mem_filter.mp hq₁).2
        have hb₂ := (Finset.mem_filter.mp hq₂).2
        exact Prod.ext (hb₁.trans hb₂.symm) heq
      · intro t ht
        refine ⟨(b, t), ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, rfl⟩
    rw [hfib]
    calc
      (2 * p - 2) * r = ∑ _b : Fin (2 * p - 2), r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ b : Fin (2 * p - 2),
            (Finset.univ.filter fun t : Fin n =>
              ∃ v ∈ V, ∑ i : Fin n, v i * B b t i ≠ 0).card := by
          refine Finset.sum_le_sum fun b _ => ?_
          exact le_trans (z153 (B b) (hB b) V) (le_of_eq (congrArg Finset.card (Finset.ext fun t => by simp)))
  have hsdiff_card : Sall.card ≤ (Sall \ del).card + del.card := by
    have hsub : Sall ⊆ (Sall \ del) ∪ del := by
      intro q hq
      by_cases hqd : q ∈ del
      · exact Finset.mem_union_right _ hqd
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hqd⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hrem_eq :
      (Finset.univ.filter fun j : Fin m => ∃ v ∈ V, ∑ i : Fin n, v i * M i j ≠ 0).card =
        (Sall \ del).card := by
    refine Finset.card_bij (fun j _ => (e j).1) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_sdiff.mp (e j).2).2⟩
      simpa [M] using (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ heq
      exact e.injective (Subtype.ext heq)
    · intro q hq
      rcases Finset.mem_sdiff.mp hq with ⟨hqS, hqdel⟩
      have hqrem : q ∈ (Finset.univ : Finset (Fin (2 * p - 2) × Fin n)) \ del :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqdel⟩
      refine ⟨e.symm ⟨q, hqrem⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hpair := (Finset.mem_filter.mp hqS).2
      simpa [M] using hpair
  have halg : (2 * r - 1) * (p - 1) + (p - 1) = (2 * p - 2) * r := by
    zify [hr, show 1 ≤ p by omega, show 1 ≤ 2 * r by omega, show 2 ≤ 2 * p by omega]
    ring
  have hgoal_eq :
      (Finset.univ.filter fun j : Fin m => ∃ v ∈ V, ∑ i : Fin n, v i * M i j ≠ 0).card =
        (Sall \ del).card := hrem_eq
  calc
    (2 * r - 1) * (p - 1) ≤ (Sall \ del).card := by omega
    _ = _ := by rw [← hgoal_eq]; congr 1; ext; simp
end SupportBridge

section Section7
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z62 (K : Type*) [CommRing K] (i : ℕ) :
    MvPolynomial (Fin (i + 1)) K →+* MvPolynomial (Fin i) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma evalLastHom_C (K : Type*) [CommRing K] (i : ℕ) (c : K) :
    z62 K i (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [z62]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z200 (K : Type*) [CommRing K] (i : ℕ) :
    z62 K i (MvPolynomial.X (Fin.last i)) = 0 := by
  simp [z62]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z243 (K : Type*) [CommRing K] (i : ℕ) (j : Fin i) :
    z62 K i (MvPolynomial.X j.castSucc) = MvPolynomial.X j := by
  simp [z62]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z34 (K : Type*) [CommRing K] {n : ℕ} (i : ℕ) : Fin n → MvPolynomial (Fin i) K :=
  fun j => if h : (j : ℕ) < i then MvPolynomial.X ⟨(j : ℕ), h⟩ else 0
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z242 (K : Type*) [CommRing K] {n : ℕ} (i : ℕ) (j : Fin n) :
    z62 K i (z34 K (i + 1) j) = z34 K i j := by
  unfold z34
  by_cases h1 : (j : ℕ) < i
  · have h2 : (j : ℕ) < i + 1 := by omega
    rw [dif_pos h2, dif_pos h1]
    have hcast : (⟨(j : ℕ), h2⟩ : Fin (i + 1)) = (⟨(j : ℕ), h1⟩ : Fin i).castSucc := by
      ext; simp
    rw [hcast, z243]
  · by_cases h2 : (j : ℕ) < i + 1
    · rw [dif_pos h2, dif_neg h1]
      have hlast : (⟨(j : ℕ), h2⟩ : Fin (i + 1)) = Fin.last i := by
        ext; simp; omega
      rw [hlast, z200]
    · rw [dif_neg h2, dif_neg h1, map_zero]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z225 {K : Type*} [Field K] {m n p : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → K) (hli : LinearIndependent K u)
    (i : ℕ) (hi : i ≤ n) :
    ∀ h : ℤ, h < (BU p (z11 (Matrix.of u)) : ℤ) - (p : ℤ) * ((n - i : ℕ) : ℤ) →
      z8 p
        (z0.z2 p (fun j a => MvPolynomial.C (u j a)) (z34 K i)) h := by
  have hC := (proposition7 hp hp2 n u hli).1
  let e_split : Fin n ≃ Fin ((n - i) + i) :=
    { toFun := fun j =>
        if h : (j : ℕ) < i then ⟨(n - i) + (j : ℕ), by omega⟩
        else ⟨(j : ℕ) - i, by omega⟩
      invFun := fun k =>
        if h : (k : ℕ) < n - i then ⟨i + (k : ℕ), by omega⟩
        else ⟨(k : ℕ) - (n - i), by omega⟩
      left_inv := fun j => by
        ext
        by_cases h : (j : ℕ) < i
        · simp only [dif_pos h]
          have hge : ¬ (n - i) + (j : ℕ) < n - i := by omega
          simp only [dif_neg hge]; omega
        · simp only [dif_neg h]
          have hlt : (j : ℕ) - i < n - i := by omega
          simp only [dif_pos hlt]; omega
      right_inv := fun k => by
        ext
        by_cases h : (k : ℕ) < n - i
        · simp only [dif_pos h]
          have hge : ¬ i + (k : ℕ) < i := by omega
          simp only [dif_neg hge]; omega
        · simp only [dif_neg h]
          have hlt : (k : ℕ) - (n - i) < i := by omega
          simp only [dif_pos hlt]; omega }
  let e := z17 K e_split
  have hC' : ∀ h' < (BU p (z11 (Matrix.of u)) : ℤ),
      z8 p
        (z0.z2 p (fun j a => MvPolynomial.C (u j a)) (fun j => e (MvPolynomial.X j))) h' := by
    intro h' hh'
    have h1 := (z20 e (p := p)
      (u := fun j a => MvPolynomial.C (u j a)) (τ := MvPolynomial.X) (h := h')).mpr (hC h' hh')
    have hu : (fun j a => e (MvPolynomial.C (u j a))) = fun j a => MvPolynomial.C (u j a) := by
      ext j a; simp [e]
    simpa only [hu] using h1
  have hdrop := z110 hp u (n - i) i (fun j => e (MvPolynomial.X j))
    (BU p (z11 (Matrix.of u)) : ℤ) hC'
  have hτ_eq : (fun j => z13 K (n - i) i (e (MvPolynomial.X j))) = z34 K i := by
    funext j
    simp only [e, z40, z234, z34]
    by_cases hj : (j : ℕ) < i
    · have hej : (e_split j : ℕ) = (n - i) + (j : ℕ) := by simp [e_split, dif_pos hj]
      have hge : ¬ (e_split j : ℕ) < n - i := by omega
      rw [dif_neg hge, dif_pos hj]
      congr 1; ext; simp [hej]
    · have hej : (e_split j : ℕ) = (j : ℕ) - i := by simp [e_split, dif_neg hj]
      have hlt : (e_split j : ℕ) < n - i := by omega
      rw [dif_pos hlt, dif_neg hj]
  rwa [hτ_eq] at hdrop
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z43 (n i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => i ≤ (j : ℕ)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma tailSet_card {n i : ℕ} (hi : i ≤ n) : (z43 n i).card = n - i := by
  have hbij : (z43 n i).card = (Finset.univ : Finset (Fin (n - i))).card := by
    refine Finset.card_bij (fun (j : Fin n) (hj : j ∈ z43 n i) =>
      (⟨(j : ℕ) - i, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (n - i)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv : (a : ℕ) - i = (b : ℕ) - i := congrArg Fin.val hab
      ext; omega
    · intro b _
      refine ⟨⟨i + (b : ℕ), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      ext; simp
  simpa using hbij
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z39 {K : Type*} [CommRing K] {m n : ℕ} (p : ℕ)
    (u : Fin n → Fin m → K) (f : z1 K m) (i : ℕ) : z1 K m :=
  f * ∏ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < i),
        (z1.z3 (u j)) ^ (p - 1)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma prefixProd_zero {K : Type*} [CommRing K] {m n : ℕ} (p : ℕ)
    (u : Fin n → Fin m → K) (f : z1 K m) :
    z39 p u f 0 = f := by
  unfold z39
  have hempty : (Finset.univ.filter fun j : Fin n => (j : ℕ) < 0) = ∅ := by
    ext j; simp
  rw [hempty, Finset.prod_empty, mul_one]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma prefixProd_full {K : Type*} [CommRing K] {m n : ℕ} (p : ℕ)
    (u : Fin n → Fin m → K) (f : z1 K m) :
    z39 p u f n = f * prodPow p u := by
  unfold z39 prodPow
  have huniv : (Finset.univ.filter fun j : Fin n => (j : ℕ) < n) = Finset.univ := by
    ext j; simp
  rw [huniv]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma prefixProd_succ {K : Type*} [CommRing K] {m n : ℕ} (p : ℕ)
    (u : Fin n → Fin m → K) (f : z1 K m) {i : ℕ} (hi : i < n) :
    z39 p u f (i + 1) =
      (z1.z3 (u ⟨i, hi⟩)) ^ (p - 1) * z39 p u f i := by
  unfold z39
  have hset : (Finset.univ.filter fun j : Fin n => (j : ℕ) < i + 1) =
      insert (⟨i, hi⟩ : Fin n) (Finset.univ.filter fun j : Fin n => (j : ℕ) < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨i, hi⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => (j : ℕ) < i) := by
    simp
  rw [hset, Finset.prod_insert hnot]
  ring
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z289 {K : Type*} [CommRing K] {m n : ℕ} (p k : ℕ)
    (u : Fin n → Fin m → K) {f : z1 K m} (hf : f.z14 k) {i : ℕ} (hi : i ≤ n) :
    (z39 p u f i).z14 (k + i * (p - 1)) := by
  unfold z39
  have hcard : (Finset.univ.filter fun j : Fin n => (j : ℕ) < i).card = i := by
    have hbij : (Finset.univ.filter fun j : Fin n => (j : ℕ) < i).card =
        (Finset.univ : Finset (Fin i)).card := by
      refine Finset.card_bij (fun (j : Fin n) (hj : j ∈ Finset.univ.filter fun j : Fin n => (j : ℕ) < i) =>
        (⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩ : Fin i))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a _ b _ hab
        exact Fin.ext (congrArg (fun x : Fin i => (x : ℕ)) hab)
      · intro b _
        refine ⟨⟨(b : ℕ), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, by ext; simp⟩
    simpa using hbij
  have hprod : (∏ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < i),
      (z1.z3 (u j)) ^ (p - 1)).z14 (i * (p - 1)) := by
    have h1 := z1.z14.prod
      (Finset.univ.filter fun j : Fin n => (j : ℕ) < i)
      (fun _ => p - 1)
      (fun j => (z1.z3 (u j)) ^ (p - 1))
      (fun j _ => by simpa using (z1.z14.z3 (u j)).pow (p - 1))
    simpa [Finset.sum_const, smul_eq_mul, hcard] using h1
  exact hf.mul hprod
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z27 {K : Type*} [CommRing K] {m n : ℕ} (d : ℕ)
    (a : z1 K m) (I : Finset (Fin n)) : z0 (MvPolynomial (Fin d) K) m n :=
  fun q => if q.2 = I then MvPolynomial.C (a.coeff q.1) else 0
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z301 {K : Type*} [CommRing K] {m n p e : ℕ} (d : ℕ)
    {a : z1 K m} (ha : a.z14 e) (I : Finset (Fin n)) :
    z0.z6 p (2 * (e : ℤ) + ((p : ℤ) - 2) * (I.card : ℤ)) (z27 d a I) := by
  intro S J hne
  simp only [z27]
  split_ifs with hJI
  · subst hJI
    have hSe : S.card ≠ e := by
      intro hcard
      apply hne
      unfold z0.z18
      rw [hcard]
    rw [ha S hSe, map_zero]
  · rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z178 {K : Type*} [CommRing K] {m n : ℕ} (i : ℕ)
    (a : z1 K m) (I : Finset (Fin n)) :
    z0.z19 (z62 K i) (z27 (i + 1) a I) = z27 i a I := by
  ext ⟨S, J⟩
  simp only [z0.z56, z27]
  split_ifs <;> simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z272 {K : Type*} [CommRing K] {m n : ℕ} (d : ℕ)
    (b a : z1 K m) (I : Finset (Fin n)) :
    z0.mulA (z1.map MvPolynomial.C b) (z27 d a I) = z27 d (b * a) I := by
  ext ⟨S, J⟩
  simp only [z0.z35, z1.map_coeff, z27, z1.mul_coeff, map_sum,
    map_mul]
  split_ifs with hJI
  · rfl
  · simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z270 {K : Type*} [CommRing K] {m n : ℕ} (d : ℕ)
    (a : z1 K m) {I : Finset (Fin n)} {j : Fin n} (hj : j ∈ I) :
    z0.eps j (z27 d a I) = 0 := by
  ext ⟨S, J⟩
  simp only [z0.eps_apply, z27, Pi.zero_apply]
  split_ifs with hjJ hJI
  · exfalso
    have hnot : j ∉ J.erase j := Finset.notMem_erase j J
    rw [hJI] at hnot
    exact hnot hj
  · simp
  · rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z218 {K : Type*} [CommRing K] {m n : ℕ} (d : ℕ)
    (a : z1 K m) {I : Finset (Fin n)} {j : Fin n} (hj : j ∉ I) :
    z0.iota j (z27 d a I) = 0 := by
  ext ⟨S, J⟩
  simp only [z0.z52, z27, Pi.zero_apply]
  by_cases hjJ : j ∉ J
  · rw [if_pos hjJ]
    have hne : insert j J ≠ I := fun heq => hj (heq ▸ Finset.mem_insert_self j J)
    rw [if_neg hne, mul_zero]
  · rw [if_neg hjJ]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z240 {K : Type*} [CommRing K] {m n : ℕ} (d : ℕ)
    (a : z1 K m) {i : ℕ} (hi : i < n) :
    z0.iota (⟨i, hi⟩ : Fin n) (z27 d a (z43 n i)) =
      z27 d a (z43 n (i + 1)) := by
  ext ⟨S, J⟩
  simp only [z0.z52, z27]
  have hins : insert (⟨i, hi⟩ : Fin n) (z43 n (i + 1)) = z43 n i := by
    ext x
    simp only [Finset.mem_insert, z43, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  have hnot_mem : (⟨i, hi⟩ : Fin n) ∉ z43 n (i + 1) := by
    simp [z43]
  by_cases hJ : J = z43 n (i + 1)
  · subst hJ
    rw [if_pos hnot_mem, if_pos hins, if_pos rfl]
    have hfilt : ((z43 n (i + 1)).filter (· < (⟨i, hi⟩ : Fin n))) = ∅ := by
      ext x
      simp only [Finset.mem_filter, z43, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hx hlt
      have : (x : ℕ) < i := hlt
      omega
    have hsign : z0.extSign (⟨i, hi⟩ : Fin n) (z43 n (i + 1)) = 1 := by
      unfold z0.extSign
      rw [hfilt, Finset.card_empty, pow_zero]
    rw [hsign, Int.cast_one, one_mul]
  · rw [if_neg hJ]
    by_cases hjJ : (⟨i, hi⟩ : Fin n) ∉ J
    · rw [if_pos hjJ]
      have hne : insert (⟨i, hi⟩ : Fin n) J ≠ z43 n i := by
        intro heq
        apply hJ
        have h1 := congrArg (fun T : Finset (Fin n) => T.erase (⟨i, hi⟩ : Fin n)) heq
        rw [Finset.erase_insert hjJ, ← hins, Finset.erase_insert hnot_mem] at h1
        exact h1
      rw [if_neg hne, mul_zero]
    · rw [if_neg hjJ]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z206 {K : Type*} [CommRing K] {m n p : ℕ}
    [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) (f : z1 K m) {i : ℕ} (hi : i < n) :
    z0.z2 p (fun j a => MvPolynomial.C (u j a)) (z34 K (i + 1))
      (z27 (i + 1) (z39 p u f i) (z43 n i)) =
    (MvPolynomial.X (Fin.last i) : MvPolynomial (Fin (i + 1)) K) •
      z27 (i + 1) (z39 p u f (i + 1)) (z43 n (i + 1)) := by
  rw [z0.z21]
  have heps_zero : ∀ j : Fin n,
      z0.mulA (z1.z3 (fun a => MvPolynomial.C (u j a)))
        (z0.eps j (z27 (i + 1) (z39 p u f i) (z43 n i))) = 0 := by
    intro j
    by_cases hji : (j : ℕ) < i
    ·
      rw [← z0.eps_mulA, ← z1.z92 MvPolynomial.C (u j), z272]
      have hmul0 : z1.z3 (u j) * z39 p u f i = 0 := by
        unfold z39
        have hjmem : j ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩
        rw [← Finset.mul_prod_erase _ _ hjmem]
        have hpow0 : z1.z3 (u j) * (z1.z3 (u j)) ^ (p - 1) = 0 := by
          rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
          exact z1.z68 hp (u j)
        calc z1.z3 (u j) *
              (f * ((z1.z3 (u j)) ^ (p - 1) *
                ∏ k ∈ (Finset.univ.filter fun k : Fin n => (k : ℕ) < i).erase j,
                  (z1.z3 (u k)) ^ (p - 1)))
            = (z1.z3 (u j) * (z1.z3 (u j)) ^ (p - 1)) *
              (f * ∏ k ∈ (Finset.univ.filter fun k : Fin n => (k : ℕ) < i).erase j,
                (z1.z3 (u k)) ^ (p - 1)) := by ring
          _ = 0 := by rw [hpow0, zero_mul]
      rw [hmul0]
      have hconst0 : z27 (i + 1) (0 : z1 K m) (z43 n i) = 0 := by
        ext ⟨S, J⟩; simp [z27]
      rw [hconst0, map_zero]
    ·
      have hjmem : j ∈ z43 n i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
      rw [z270 (i + 1) _ hjmem, z0.z25]
  have hsum_single :
      ∑ j : Fin n,
        (z0.mulA (z1.z3 (fun a => MvPolynomial.C (u j a)))
          (z0.eps j (z27 (i + 1) (z39 p u f i) (z43 n i))) +
        z34 K (i + 1) j •
          z0.mulA ((z1.z3 (fun a => MvPolynomial.C (u j a))) ^ (p - 1))
            (z0.iota j (z27 (i + 1) (z39 p u f i) (z43 n i)))) =
      z34 K (i + 1) ⟨i, hi⟩ •
        z0.mulA ((z1.z3 (fun a => MvPolynomial.C (u ⟨i, hi⟩ a))) ^ (p - 1))
          (z0.iota ⟨i, hi⟩ (z27 (i + 1) (z39 p u f i) (z43 n i))) := by
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin n)]
    · rw [heps_zero, zero_add]
    · intro j _ hjne
      rw [heps_zero, zero_add]
      by_cases hlt : (j : ℕ) < i
      · have hnot : j ∉ z43 n i := by simp [z43]; omega
        rw [z218 (i + 1) _ hnot, z0.z25, smul_zero]
      · have hge : ¬ (j : ℕ) < i + 1 := by
          have : (j : ℕ) ≠ i := fun h => hjne (Fin.ext h)
          omega
        simp only [z34, dif_neg hge, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsum_single]
  have hτ_last : z34 K (i + 1) ⟨i, hi⟩ = MvPolynomial.X (Fin.last i) := by
    simp only [z34, dif_pos (Nat.lt_succ_self i)]
    rfl
  rw [hτ_last, z240 (i + 1) _ hi,
      ← z1.z92 MvPolynomial.C (u ⟨i, hi⟩), ← map_pow,
      z272, ← prefixProd_succ p u f hi]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z121 {K : Type*} [CommRing K] {m n p : ℕ}
    (u : Fin n → Fin m → K) (f : z1 K m) (h : ℤ)
    (hbdry : z5 p
      (z0.z2 p (fun j a => MvPolynomial.C (u j a)) (z34 K 0)) h
      (z27 0 f (z43 n 0))) :
    f ∈ Ideal.span (Set.range fun j : Fin n => z1.z3 (u j)) := by
  rcases hbdry with ⟨y, _, hDy⟩
  let e0 : MvPolynomial (Fin 0) K ≃+* K := MvPolynomial.isEmptyRingEquiv K (Fin 0)
  have htail0 : z43 n 0 = Finset.univ := by ext j; simp [z43]
  have hτ0 : z34 K (n := n) 0 = fun (_ : Fin n) => (0 : MvPolynomial (Fin 0) K) := by
    funext j; simp [z34]
  let y_comp : Fin n → z1 K m := fun j =>
    ⟨fun S => e0 (y (S, (Finset.univ : Finset (Fin n)).erase j))⟩
  have he0_C : ∀ c : K, e0 (MvPolynomial.C c) = c := fun c => by dsimp only [e0]; rw [← MvPolynomial.isEmptyRingEquiv_symm_apply K (Fin 0), RingEquiv.apply_symm_apply]
  have hf_eq : f = ∑ j : Fin n,
      (((z0.extSign j Finset.univ : ℤ) : K) • y_comp j) * z1.z3 (u j) := by
    apply z1.ext; intro S
    have hq := congrArg e0 (congrFun hDy (S, Finset.univ))
    rw [z0.z21] at hq
    simp only [z27, htail0, ite_true, he0_C] at hq
    rw [← hq]
    simp only [Finset.sum_apply, hτ0, zero_smul, add_zero, z0.z35,
      z0.eps_apply, Finset.mem_univ, ite_true, z1.sum_coeff,
      z1.mul_coeff, z1.z76, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomm : ∑ J ∈ S.powerset,
        e0 ((z1.z3 (fun a => MvPolynomial.C (u j a))).coeff J) *
        (e0 ((z0.extSign j Finset.univ : ℤ) : MvPolynomial (Fin 0) K) *
          e0 (y (S \ J, Finset.univ.erase j))) =
        ∑ J ∈ S.powerset,
          ((z0.extSign j Finset.univ : ℤ) : K) * (y_comp j).coeff (S \ J) *
            (z1.z3 (u j)).coeff J := by
      refine Finset.sum_congr rfl fun J _ => ?_
      have hlin : e0 ((z1.z3 (fun a => MvPolynomial.C (u j a))).coeff J) =
          (z1.z3 (u j)).coeff J := by
        rw [← z1.z92 MvPolynomial.C (u j), z1.map_coeff, he0_C]
      have hsign : e0 ((z0.extSign j Finset.univ : ℤ) : MvPolynomial (Fin 0) K) =
          ((z0.extSign j Finset.univ : ℤ) : K) := by
        rw [map_intCast]
      rw [hlin, hsign]
      change _ = ((z0.extSign j Finset.univ : ℤ) : K) *
        e0 (y (S \ J, Finset.univ.erase j)) * _
      ring
    rw [hcomm]
    refine Finset.sum_nbij' (fun J => S \ J) (fun J => S \ J) ?_ ?_ ?_ ?_ ?_
    · intro J _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro J _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro J hJ; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)
    · intro J hJ; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)
    · intro J hJ
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)]
  rw [hf_eq]
  refine Ideal.sum_mem _ fun j _ => ?_
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem theorem2_general {K : Type*} [Field K] {m n p k : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → K) (hli : LinearIndependent K u)
    (f : z1 K m) (hf : f.z14 k)
    (hBU : 2 * (p - 1) * n + 2 * k < BU p (z11 (Matrix.of u)) + p)
    (hf_not_mem : f ∉ Ideal.span (Set.range fun j : Fin n => z1.z3 (u j))) :
    f * prodPow p u ≠ 0 := by
  let h : ℕ → ℤ := fun i => 2 * (k : ℤ) + ((p : ℤ) - 2) * (n : ℤ) + (p : ℤ) * (i : ℤ)
  have hstep : ∀ i ≤ n,
      ¬ z5 p
        (z0.z2 p (fun j a => MvPolynomial.C (u j a)) (z34 K i))
        (h i)
        (z27 i (z39 p u f i) (z43 n i)) := by
    intro i
    induction i with
    | zero =>
      intro _ hbdry
      rw [prefixProd_zero] at hbdry
      exact hf_not_mem (z121 u f (h 0) hbdry)
    | succ i ih =>
      intro hi1
      have hi : i < n := hi1
      have hnot_i := ih (Nat.le_of_lt hi)
      have hcomm : ∀ x, z0.z19 (z62 K i)
          (z0.z2 p (fun j a => MvPolynomial.C (u j a)) (z34 K (i + 1)) x) =
          z0.z2 p (fun j a => MvPolynomial.C (u j a)) (z34 K i)
            (z0.z19 (z62 K i) x) := by
        intro x
        have h1 := z0.z31 (z62 K i) p
          (fun j a => MvPolynomial.C (u j a)) (z34 K (i + 1)) x
        simp only [evalLastHom_C, z242] at h1
        exact h1
      have hvan : z8 p
          (z0.z2 p (fun j a => MvPolynomial.C (u j a)) (z34 K (i + 1)))
          (h i) := by
        apply z225 hp hp2 u hli (i + 1) hi1
        have hBUZ : (2 * (p - 1) * n + 2 * k : ℤ) < (BU p (z11 (Matrix.of u)) : ℤ) + (p : ℤ) := by
          have h1 : ((2 * (p - 1) * n + 2 * k : ℕ) : ℤ) < ((BU p (z11 (Matrix.of u)) + p : ℕ) : ℤ) := by
            exact_mod_cast hBU
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_sub hp.one_le] at h1
          simpa using h1
        have hsubZ : ((n - (i + 1) : ℕ) : ℤ) = (n : ℤ) - ((i : ℤ) + 1) := by
          rw [Nat.cast_sub hi1]; push_cast; ring
        rw [hsubZ]
        dsimp only [h]
        linarith
      have hz_wt : z0.z6 p (h i)
          (z27 (i + 1) (z39 p u f i) (z43 n i)) := by
        have hw := z301 (p := p) (i + 1)
          (z289 p k u hf (Nat.le_of_lt hi)) (z43 n i)
        rw [tailSet_card (Nat.le_of_lt hi)] at hw
        have heq : 2 * ((k + i * (p - 1) : ℕ) : ℤ) + ((p : ℤ) - 2) * ((n - i : ℕ) : ℤ) = h i := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_sub (Nat.le_of_lt hi)]
          dsimp only [h]; push_cast; ring
        rwa [heq] at hw
      have hDz := z206 hp u f hi
      have hnot_map : ¬ z5 p
          (z0.z2 p (fun j a => MvPolynomial.C (u j a)) (z34 K i))
          (h i)
          (z0.z19 (z62 K i) (z27 (i + 1) (z39 p u f i) (z43 n i))) := by
        rwa [z178]
      have hnext := z254
        (z62 K i) (MvPolynomial.X (Fin.last i)) (z200 K i)
        _ _ hcomm hvan hz_wt hDz hnot_map
      have hhi : h i + (p : ℤ) = h (i + 1) := by dsimp only [h]; push_cast; ring
      rwa [hhi] at hnext
  have hwn_nb := hstep n le_rfl
  intro hprod0
  apply hwn_nb
  rw [prefixProd_full, hprod0]
  have hconst0 : z27 n (0 : z1 K m) (z43 n n) = 0 := by
    ext ⟨S, J⟩; simp [z27]
  rw [hconst0]
  exact z5.zero
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem z214 {K : Type*} [Field K] {m n p : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → K) (hli : LinearIndependent K u)
    (hBU : 2 * (p - 1) * n < BU p (z11 (Matrix.of u)) + p) :
    prodPow p u ≠ 0 := by
  have h1_not_mem : (1 : z1 K m) ∉
      Ideal.span (Set.range fun j : Fin n => z1.z3 (u j)) := by
    intro hmem
    have hcoeff0 : ∀ a ∈ Ideal.span (Set.range fun j : Fin n => z1.z3 (u j)),
        a.coeff ∅ = 0 := by
      intro a ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨j, rfl⟩
        exact z1.z7 (u j) (by simp)
      · rfl
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro r x _ hx
        change (r * x).coeff ∅ = 0
        simp [z1.mul_coeff, hx]
    have h0 := hcoeff0 1 hmem
    simp at h0
  have hne := theorem2_general hp hp2 u hli 1 z1.z14.one (by omega) h1_not_mem
  rwa [one_mul] at hne
end Section7

end z145
end
