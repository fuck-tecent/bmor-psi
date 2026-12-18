import Conjectures.Erdos.P269.Part05
noncomputable section
/- Inlined local module continuation. -/
section
/- Public source module StrongSix.M2.HDim -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Hilbert dimension of ideals of `K[σ]`

* `hfun_section_s`: the section inequality for `P` of block degree `≤ s • D`:
  `hfun (J + (P)) (t + s) ≤ hfun J (t + s) − hfun J t`.
* `hdata J`: the data `(dimension, degree)` of `hfun J`. For `J ≠ ⊤` it is genuine data
  (`hdata_spec`), with positive degree.
* `hdim_bot_le`: `hdim ⊥ ≤ card σ`, by a growth bound.
* `hdim_section_lt`: a non-zero-divisor (of any degree) strictly lowers the dimension of a proper
  ideal containing the section.
* `hdim_lt_of_lt`: `q ⊊ q'` with `q` prime and `q' ≠ ⊤` gives `hdim q' < hdim q`.
Throughout, `D i ≥ 1` for every block, so every polynomial has block degree `≤ s • D` for some `s`.
-/

open MvPolynomial Module Submodule

namespace StrongSix.M2

/-! ### Pure lemmas on data -/

theorem HasData.le_of_iter_zero {g : ℕ → ℤ} {b n : ℕ} {d : ℤ} (hg : HasData g b d)
    (hz : ∀ᶠ k in Filter.atTop, (Δ^[n + 1] g) k = 0) : b ≤ n := by
  by_contra hlt
  push Not at hlt
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hlt
  have := iter_Δ_eventually_zero_le (show n + 1 ≤ n + 1 + j by omega) hz
  obtain ⟨k, h1, h2⟩ := (this.and hg.2).exists
  exact hg.1 (h2 ▸ h1)

theorem HasData.dim_le {f g : ℕ → ℤ} {a n : ℕ} {c : ℤ} (hf : HasData f a c)
    (hnn : ∀ᶠ k in Filter.atTop, 0 ≤ f k) (hfg : ∀ᶠ k in Filter.atTop, f k ≤ g k)
    (hz : ∀ᶠ k in Filter.atTop, (Δ^[n + 1] g) k = 0) : a ≤ n := by
  have hc := hf.pos hnn
  have hgz : ¬ ∀ᶠ k in Filter.atTop, g k = 0 := fun h => by
    obtain ⟨k, h1, h2, h3⟩ := ((hf.eventually_pos hc).and (hfg.and h)).exists
    linarith
  obtain ⟨b, d, hgd⟩ := HasData.exists ⟨n + 1, hz⟩ hgz
  have hb := hgd.le_of_iter_zero hz
  rcases hf.compare hgd hfg hnn with h | ⟨rfl, -⟩ <;> omega

theorem iter_Δ_comp_cast (F : ℤ → ℤ) (k : ℕ) :
    (Δ^[k] fun t : ℕ => F t) = fun t : ℕ => ((fwdDiff 1)^[k] F) (t : ℤ) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : Δ (fun t : ℕ => F t) = fun t : ℕ => fwdDiff 1 F (t : ℤ) := by
      funext t; simp [fwdDiff]
    rw [this, ih]

/-- `t ↦ (N t + 1)^n` has vanishing `(n+1)`-st difference. -/
theorem iter_Δ_pow_zero (N n : ℕ) :
    (Δ^[n + 1] fun t : ℕ => ((N * t + 1 : ℕ) : ℤ) ^ n) = 0 := by
  let P : Polynomial ℤ := (Polynomial.C (N : ℤ) * Polynomial.X + Polynomial.C 1) ^ n
  have hP : P.natDegree < n + 1 := by
    have : P.natDegree ≤ n := by
      apply (Polynomial.natDegree_pow_le).trans
      have : (Polynomial.C (N : ℤ) * Polynomial.X + Polynomial.C 1).natDegree ≤ 1 :=
        Polynomial.natDegree_linear_le
      calc n * (Polynomial.C (N : ℤ) * Polynomial.X + Polynomial.C 1).natDegree ≤ n * 1 :=
            Nat.mul_le_mul_left _ this
        _ = n := by ring
    omega
  have h := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP
  have e : (fun t : ℕ => ((N * t + 1 : ℕ) : ℤ) ^ n) = fun t : ℕ => P.eval (t : ℤ) := by
    funext t; simp [P]
  rw [e, iter_Δ_comp_cast (fun x => P.eval x), h]
  rfl

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
variable (β : σ → ι) (D : ι → ℕ) (K : Type*) [Field K]

/-! ### The step-`s` section inequality -/

theorem hfun_section_s {J : Ideal (MvPolynomial σ K)} {P : MvPolynomial σ K} {s : ℕ}
    (hP : P ∈ FLE K β (s • D)) (hnzd : ∀ Q, P * Q ∈ J → Q ∈ J) (t : ℕ) :
    (hfun β D K (J ⊔ Ideal.span {P}) (t + s) : ℤ) ≤ hfun β D K J (t + s) - hfun β D K J t := by
  by_cases hP0 : P = 0
  · have htop : J = ⊤ := (Ideal.eq_top_iff_one _).mpr (hnzd 1 (by simp [hP0]))
    have h0 : ∀ t, hfun β D K (⊤ : Ideal (MvPolynomial σ K)) t = 0 := fun t => by
      unfold hfun; rw [Submodule.restrictScalars_top, top_inf_eq, Nat.sub_self]
    simp [htop, h0]
  set F0 := FLE K β (t • D)
  set F1 := FLE K β ((t + s) • D)
  letI : FiniteDimensional K F0 := finiteDimensional_FLE K β (t • D)
  letI : FiniteDimensional K F1 := finiteDimensional_FLE K β ((t + s) • D)
  let mP : MvPolynomial σ K →ₗ[K] MvPolynomial σ K := LinearMap.mulLeft K P
  have hinj : Function.Injective mP := fun x y hxy => mul_left_cancel₀ hP0 hxy
  set M := F0.map mP
  have hM : M ≤ F1 := by
    rintro _ ⟨Q, hQ, rfl⟩
    have := mul_mem_FLE K hP hQ
    rwa [show s • D + t • D = (t + s) • D by rw [add_nsmul, add_comm]] at this
  set J1 := J.restrictScalars K ⊓ F1
  set J0 := J.restrictScalars K ⊓ F0
  set J2 := (J ⊔ Ideal.span {P}).restrictScalars K ⊓ F1
  haveI : FiniteDimensional K J1 := Submodule.finiteDimensional_of_le inf_le_right
  haveI : FiniteDimensional K M := Submodule.finiteDimensional_of_le hM
  haveI : FiniteDimensional K J2 := Submodule.finiteDimensional_of_le inf_le_right
  have hsup : J1 ⊔ M ≤ J2 := by
    apply sup_le (inf_le_inf_right _ (Submodule.restrictScalars_mono K le_sup_left))
    intro x hx
    refine ⟨?_, hM hx⟩
    obtain ⟨Q, -, rfl⟩ := hx
    exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self P))
  have hinf : J1 ⊓ M = J0.map mP := by
    apply le_antisymm
    · rintro x ⟨⟨hxJ, -⟩, Q, hQ, rfl⟩
      exact ⟨Q, ⟨hnzd Q hxJ, hQ⟩, rfl⟩
    · rintro _ ⟨Q, ⟨hQJ, hQ⟩, rfl⟩
      exact ⟨⟨J.mul_mem_left P hQJ, hM ⟨Q, hQ, rfl⟩⟩, Q, hQ, rfl⟩
  have e1 : ∀ (U : Submodule K (MvPolynomial σ K)) [FiniteDimensional K U],
      finrank K (U.map mP) = finrank K U :=
    fun U _ => LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U).symm
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq J1 M
  rw [hinf] at h1
  have eM : finrank K M = finrank K F0 := e1 F0
  have eJ0 : finrank K (J0.map mP) = finrank K J0 := e1 J0
  have h2 := Submodule.finrank_mono hsup
  have h3 : finrank K J2 ≤ finrank K F1 := Submodule.finrank_mono inf_le_right
  have h4 : finrank K J0 ≤ finrank K F0 := Submodule.finrank_mono inf_le_right
  have h5 : finrank K J1 ≤ finrank K F1 := Submodule.finrank_mono inf_le_right
  have f1 : hfun β D K (J ⊔ Ideal.span {P}) (t + s) = finrank K F1 - finrank K J2 := rfl
  have f2 : hfun β D K J (t + s) = finrank K F1 - finrank K J1 := rfl
  have f3 : hfun β D K J t = finrank K F0 - finrank K J0 := rfl
  rw [f1, f2, f3, Nat.cast_sub h3, Nat.cast_sub h4, Nat.cast_sub h5]
  omega

/-! ### Data of an ideal -/

/-- The data `(dimension, degree)` of `hfun J` (junk `(0, 0)` if there is none). -/
noncomputable def hdata (J : Ideal (MvPolynomial σ K)) : ℕ × ℤ := by
  classical
  exact if h : ∃ p : ℕ × ℤ, HasData (fun t => (hfun β D K J t : ℤ)) p.1 p.2 then
    Classical.choose h else (0, 0)

theorem one_le_hfun {J : Ideal (MvPolynomial σ K)} (hJ : J ≠ ⊤) (t : ℕ) : 1 ≤ hfun β D K J t := by
  letI := finiteDimensional_FLE K β (t • D)
  unfold hfun
  have h1 : (1 : MvPolynomial σ K) ∈ FLE K β (t • D) := by
    rw [show (1 : MvPolynomial σ K) = monomial 0 1 from rfl, FLE, monomial_mem_restrictSupport]
    exact Or.inl fun i => by simp [bdeg_zero]
  have hlt : J.restrictScalars K ⊓ FLE K β (t • D) < FLE K β (t • D) := by
    refine lt_of_le_of_ne inf_le_right fun h => hJ ?_
    have : (1 : MvPolynomial σ K) ∈ J.restrictScalars K ⊓ FLE K β (t • D) := by rw [h]; exact h1
    exact (Ideal.eq_top_iff_one _).mpr this.1
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

theorem hdata_spec {J : Ideal (MvPolynomial σ K)} (hJ : J ≠ ⊤) :
    HasData (fun t => (hfun β D K J t : ℤ)) (hdata β D K J).1 (hdata β D K J).2 := by
  have hz : ¬ ∀ᶠ k in Filter.atTop, (hfun β D K J k : ℤ) = 0 := fun h => by
    obtain ⟨k, hk⟩ := h.exists
    have := one_le_hfun β D K hJ k
    omega
  obtain ⟨a, c, hac⟩ := HasData.exists (hfun_evPoly β D K J) hz
  have hex : ∃ p : ℕ × ℤ, HasData (fun t => (hfun β D K J t : ℤ)) p.1 p.2 := ⟨(a, c), hac⟩
  unfold hdata
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem hdata_pos {J : Ideal (MvPolynomial σ K)} (hJ : J ≠ ⊤) : 0 < (hdata β D K J).2 :=
  (hdata_spec β D K hJ).pos (Filter.Eventually.of_forall fun _ => by positivity)

theorem hdata_eq {J : Ideal (MvPolynomial σ K)} (hJ : J ≠ ⊤) {a : ℕ} {c : ℤ}
    (h : HasData (fun t => (hfun β D K J t : ℤ)) a c) : hdata β D K J = (a, c) := by
  obtain ⟨h1, h2⟩ := (hdata_spec β D K hJ).unique h
  exact Prod.ext h1 h2

/-- Comparison of data under inclusion of proper ideals. -/
theorem hdata_le_of_le {J J' : Ideal (MvPolynomial σ K)} (h : J ≤ J') (hJ' : J' ≠ ⊤) :
    (hdata β D K J').1 < (hdata β D K J).1 ∨
      ((hdata β D K J').1 = (hdata β D K J).1 ∧ (hdata β D K J').2 ≤ (hdata β D K J).2) :=
  (hdata_spec β D K hJ').compare (hdata_spec β D K (ne_top_of_le_ne_top hJ' h))
    (Filter.Eventually.of_forall fun t => by exact_mod_cast hfun_mono β D K h t)
    (Filter.Eventually.of_forall fun _ => by positivity)

/-! ### The dimension of the zero ideal -/

theorem finrank_FLE_le (t : ℕ) :
    finrank K (FLE K β (t • D)) ≤ (t * (∑ i, D i) + 1) ^ Fintype.card σ := by
  set N := t * ∑ i, D i
  haveI : Finite (S β (t • D)) := (S_finite β (t • D)).to_subtype
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport K (S β (t • D)))]
  have hbd : ∀ m ∈ S β (t • D), ∀ s, m s < N + 1 := fun m hm s => by
    have := (le_bdeg β m s).trans (hm (β s))
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have : D (β s) ≤ ∑ i, D i := Finset.single_le_sum (f := D) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
    have : t * D (β s) ≤ N := Nat.mul_le_mul_left _ this
    omega
  let f : S β (t • D) → (σ → Fin (N + 1)) := fun m s => ⟨m.1 s, hbd m.1 m.2 s⟩
  have hf : Function.Injective f := fun m m' h => by
    apply Subtype.ext
    ext s
    have := congrFun h s
    simpa [f] using congrArg Fin.val this
  calc Nat.card (S β (t • D)) ≤ Nat.card (σ → Fin (N + 1)) := Nat.card_le_card_of_injective f hf
    _ = (N + 1) ^ Fintype.card σ := by simp [Nat.card_eq_fintype_card, Fintype.card_fun]

theorem hdim_bot_le : (hdata β D K (⊥ : Ideal (MvPolynomial σ K))).1 ≤ Fintype.card σ := by
  have hb : (⊥ : Ideal (MvPolynomial σ K)) ≠ ⊤ := bot_ne_top
  apply HasData.dim_le (hdata_spec β D K hb) (Filter.Eventually.of_forall fun _ => by positivity)
    (g := fun t : ℕ => (((∑ i, D i) * t + 1 : ℕ) : ℤ) ^ Fintype.card σ)
  · refine Filter.Eventually.of_forall fun t => ?_
    have := finrank_FLE_le β D K t
    have e : hfun β D K ⊥ t ≤ finrank K (FLE K β (t • D)) := hfun_le β D K _ t
    rw [mul_comm (∑ i, D i) t]
    exact_mod_cast e.trans this
  · exact Filter.Eventually.of_forall fun t => by
      rw [iter_Δ_pow_zero]; rfl

/-! ### Strict decrease -/

theorem mem_FLE_totalDegree (hD : ∀ i, 1 ≤ D i) (P : MvPolynomial σ K) :
    P ∈ FLE K β (P.totalDegree • D) := by
  rw [FLE, mem_restrictSupport_iff]
  intro m hm i
  have h1 : bdeg β m i ≤ m.degree := by
    calc bdeg β m i ≤ ∑ s, m s := Finset.sum_le_sum fun s _ => by split_ifs <;> simp
      _ = m.degree := by
        show _ = ∑ s ∈ m.support, m s
        exact (Finset.sum_subset (Finset.subset_univ _)
          (fun s _ hs => Finsupp.notMem_support_iff.mp hs)).symm
  have h2 : m.degree ≤ P.totalDegree := le_totalDegree hm
  simp only [Pi.smul_apply, smul_eq_mul]
  calc bdeg β m i ≤ P.totalDegree := h1.trans h2
    _ ≤ P.totalDegree * D i := Nat.le_mul_of_pos_right _ (hD i)

/-- **A non-zero-divisor strictly lowers the dimension.** If `P` is a non-zero-divisor modulo the
proper ideal `J` and `J + (P) ≤ L` with `L ≠ ⊤`, then `hdim L < hdim J`. -/
theorem hdim_section_lt (hD : ∀ i, 1 ≤ D i) {J L : Ideal (MvPolynomial σ K)} {P : MvPolynomial σ K}
    (hnzd : ∀ Q, P * Q ∈ J → Q ∈ J) (hL : J ⊔ Ideal.span {P} ≤ L) (hLt : L ≠ ⊤) :
    (hdata β D K L).1 < (hdata β D K J).1 := by
  have hJ : J ≠ ⊤ := ne_top_of_le_ne_top hLt (le_sup_left.trans hL)
  have hJP : J ⊔ Ideal.span {P} ≠ ⊤ := ne_top_of_le_ne_top hLt hL
  set s := P.totalDegree + 1
  have hP : P ∈ FLE K β (s • D) :=
    FLE_mono K β (fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]; exact Nat.mul_le_mul_right (D i) (Nat.le_succ _))
      (mem_FLE_totalDegree β D K hD P)
  have hsec := hfun_section_s β D K hP hnzd
  -- data of `J + (P)`
  have hJd := hdata_spec β D K hJ
  have hJPd := hdata_spec β D K hJP
  have hcmp := hdata_le_of_le β D K hL hLt
  -- `hdim (J + (P)) < hdim J`
  have key : (hdata β D K (J ⊔ Ideal.span {P})).1 < (hdata β D K J).1 := by
    set aJ := (hdata β D K J).1
    rcases Nat.eq_zero_or_pos aJ with h0 | hpos
    · exfalso
      -- in dimension 0 the section is eventually zero
      obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp (h0 ▸ hJd).2
      have := one_le_hfun β D K hJP (k0 + s)
      have h1 := hsec k0
      have h2 : (hfun β D K J (k0 + s) : ℤ) = (hdata β D K J).2 := hk0 _ (by omega)
      have h3 : (hfun β D K J k0 : ℤ) = (hdata β D K J).2 := hk0 _ (by omega)
      omega
    · obtain ⟨b, hb⟩ : ∃ b, aJ = b + 1 := ⟨aJ - 1, by omega⟩
      have hf : HasData (fun t => (hfun β D K J t : ℤ)) (b + 1) (hdata β D K J).2 := hb ▸ hJd
      let h : ℕ → ℤ := fun k => (hfun β D K J k : ℤ) - hfun β D K J (k - s)
      have hh : HasData h b (s * (hdata β D K J).2) :=
        HasData.of_sub_shift (by omega) hf fun k => by simp [h]
      have hcomp := hJPd.compare hh
        (Filter.eventually_atTop.mpr ⟨s, fun k hk => by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
          have := hsec t
          simp only [h, show s + t - s = t by omega]
          rw [show s + t = t + s by ring]
          exact this⟩)
        (Filter.Eventually.of_forall fun _ => by positivity)
      omega
  rcases hcmp with h | ⟨h, -⟩ <;> omega

/-- **Strict decrease along prime inclusions.** -/
theorem hdim_lt_of_lt (hD : ∀ i, 1 ≤ D i) {q q' : Ideal (MvPolynomial σ K)} [hq : q.IsPrime]
    (hq' : q' ≠ ⊤) (hlt : q < q') : (hdata β D K q').1 < (hdata β D K q).1 := by
  obtain ⟨f, hf', hf⟩ := IsConcreteLE.exists_of_lt hlt
  refine hdim_section_lt β D K hD (P := f) (fun Q hQ => ?_) (sup_le hlt.le ?_) hq'
  · exact (hq.mem_or_mem hQ).resolve_left hf
  · rw [Ideal.span_le]; simpa using hf'

end StrongSix.M2

end


/- Public source module StrongSix.M2.Transl -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Translations on `B = K[X, Y, Z]`

* `blk`: the two blocks, `X` and `(Y, Z)`.
* `transl g`: the `K`-algebra map with `(transl g P)(pt h) = P(pt (g h))`. It sends `X ↦ X + g_x`,
  `Y ↦ g_y Y`, `Z ↦ g_y⁻¹ Z`.
* `transl_mem_FLE`: it preserves block degrees.
* `transl_comp_inv`: `transl (g⁻¹) ∘ transl g = id`.
* **`hfun_vanish_transl`**: `hfun (vanish (g·E)) = hfun (vanish E)`.
-/

open MvPolynomial Module Submodule StrongSix.Thm1

namespace StrongSix.M2

variable {K : Type*} [Field K] [CharZero K] {d0 d1 : ℕ}

/-- The blocks: `X` is block `0`; `Y` and `Z` are block `1`. -/
def blk : V3 d0 d1 → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)

/-- The images of the variables under translation by `g`. -/
noncomputable def translVar (g : GPt K d0 d1) : V3 d0 d1 → MvPolynomial (V3 d0 d1) K :=
  Sum.elim (fun k => X (Sum.inl k) + C (g.1 k))
    (Sum.elim (fun j => C ((g.2 j : Kˣ) : K) * X (Sum.inr (Sum.inl j)))
      (fun j => C (((g.2 j)⁻¹ : Kˣ) : K) * X (Sum.inr (Sum.inr j))))

/-- Translation by `g`. -/
noncomputable def transl (g : GPt K d0 d1) : MvPolynomial (V3 d0 d1) K →ₐ[K] MvPolynomial (V3 d0 d1) K :=
  aeval (translVar g)

theorem eval_translVar (g h : GPt K d0 d1) (v : V3 d0 d1) :
    eval (pt h) (translVar g v) = pt (gmul g h) v := by
  rcases v with k | j | j
  · simp [translVar, pt, gmul, add_comm]
  · simp [translVar, pt, gmul, mul_comm]
  · simp [translVar, pt, gmul, mul_comm, mul_inv]

theorem eval_transl (g h : GPt K d0 d1) (P : MvPolynomial (V3 d0 d1) K) :
    eval (pt h) (transl g P) = eval (pt (gmul g h)) P := by
  rw [transl, mv_eval_aeval]
  apply congrArg (fun f => eval f P)
  funext v
  exact eval_translVar g h v

theorem gmul_assoc (a b c : GPt K d0 d1) : gmul (gmul a b) c = gmul a (gmul b c) := by
  simp [gmul, add_assoc, mul_assoc]

theorem gmul_ginv (g : GPt K d0 d1) : gmul (ginv g) g = GPt.zero := by
  simp [gmul, ginv, GPt.zero]

theorem gmul_ginv' (g : GPt K d0 d1) : gmul g (ginv g) = GPt.zero := by
  simp [gmul, ginv, GPt.zero]

theorem gzero_gmul (g : GPt K d0 d1) : gmul GPt.zero g = g := by
  simp [gmul, GPt.zero]

theorem transl_comp (g g' : GPt K d0 d1) (P : MvPolynomial (V3 d0 d1) K) :
    transl g (transl g' P) = transl (gmul g' g) P := by
  apply MvPolynomial.funext
  intro u
  -- reduce to evaluation at arbitrary points: use the variable images
  rw [transl, transl, transl, mv_eval_aeval, mv_eval_aeval, mv_eval_aeval]
  apply congrArg (fun f => eval f P)
  funext v
  rcases v with k | j | j
  · simp [translVar, gmul]; ring
  · simp [translVar, gmul]; ring
  · simp [translVar, gmul, mul_inv]; ring

theorem transl_zero (P : MvPolynomial (V3 d0 d1) K) : transl GPt.zero P = P := by
  have : transl (K := K) (d0 := d0) (d1 := d1) GPt.zero = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro v
    rcases v with k | j | j <;> simp [transl, translVar, GPt.zero]
  rw [this]; rfl

theorem transl_comp_inv (g : GPt K d0 d1) (P : MvPolynomial (V3 d0 d1) K) :
    transl (ginv g) (transl g P) = P := by
  rw [transl_comp, gmul_ginv', transl_zero]

theorem transl_inv_comp (g : GPt K d0 d1) (P : MvPolynomial (V3 d0 d1) K) :
    transl g (transl (ginv g) P) = P := by
  rw [transl_comp, gmul_ginv, transl_zero]

/-! ### Block degrees -/

variable (D : Fin 2 → ℕ)

theorem translVar_mem (g : GPt K d0 d1) (v : V3 d0 d1) :
    translVar g v ∈ FLE K blk (Pi.single (blk v) 1) := by
  classical
  rw [FLE, mem_restrictSupport_iff]
  intro m hm i
  rcases v with k | j | j
  · simp only [translVar, Sum.elim_inl] at hm
    rcases Finset.mem_union.mp (support_add hm) with h | h
    · rw [support_X, Finset.mem_singleton] at h
      subst h
      simp only [bdeg_single, blk, Sum.elim_inl, Pi.single_apply]
      split_ifs <;> simp_all
    · rw [support_C] at h
      split_ifs at h <;> simp_all [bdeg_zero]
  · simp only [translVar, Sum.elim_inr, Sum.elim_inl] at hm
    rw [C_mul_X_eq_monomial] at hm
    have := support_monomial_subset hm
    simp only [Finset.mem_singleton] at this
    subst this
    simp only [bdeg_single, blk, Sum.elim_inr, Pi.single_apply]
    split_ifs <;> simp_all
  · simp only [translVar, Sum.elim_inr] at hm
    rw [C_mul_X_eq_monomial] at hm
    have := support_monomial_subset hm
    simp only [Finset.mem_singleton] at this
    subst this
    simp only [bdeg_single, blk, Sum.elim_inr, Pi.single_apply]
    split_ifs <;> simp_all

omit [CharZero K] in
theorem one_mem_FLE (E : Fin 2 → ℕ) : (1 : MvPolynomial (V3 d0 d1) K) ∈ FLE K blk E := by
  rw [show (1 : MvPolynomial (V3 d0 d1) K) = monomial 0 1 from rfl, FLE, monomial_mem_restrictSupport]
  exact Or.inl fun i => by simp [bdeg_zero]

omit [CharZero K] in
theorem pow_mem_FLE {f : MvPolynomial (V3 d0 d1) K} {e : Fin 2 → ℕ} (hf : f ∈ FLE K blk e) (n : ℕ) :
    f ^ n ∈ FLE K blk (n • e) := by
  induction n with
  | zero => simpa using one_mem_FLE (K := K) (d0 := d0) (d1 := d1) 0
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact mul_mem_FLE K ih hf

omit [CharZero K] in
theorem prod_mem_FLE {ι' : Type*} (s : Finset ι') (f : ι' → MvPolynomial (V3 d0 d1) K)
    (e : ι' → Fin 2 → ℕ) (h : ∀ i ∈ s, f i ∈ FLE K blk (e i)) :
    ∏ i ∈ s, f i ∈ FLE K blk (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_FLE (K := K) (d0 := d0) (d1 := d1) 0
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact mul_mem_FLE K (h x (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Translation preserves block degrees. -/
theorem transl_mem_FLE (g : GPt K d0 d1) {P : MvPolynomial (V3 d0 d1) K}
    (hP : P ∈ FLE K blk D) : transl g P ∈ FLE K blk D := by
  classical
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hmS : m ∈ S blk D := by
    rw [FLE, mem_restrictSupport_iff] at hP; exact hP hm
  rw [transl, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), algebraMap_eq]
  have hprod := prod_mem_FLE Finset.univ (fun v => translVar g v ^ m v)
    (fun v => m v • Pi.single (blk v) 1) fun v _ => pow_mem_FLE (translVar_mem g v) (m v)
  have hle : (∑ v, m v • (Pi.single (blk v) 1 : Fin 2 → ℕ)) ≤ D := by
    intro i
    have := hmS i
    simp only [bdeg] at this
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    convert this using 2 with v
    simp [eq_comm]
  have := FLE_mono K blk hle hprod
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ this

theorem transl_injective (g : GPt K d0 d1) : Function.Injective (transl g) := fun P Q h => by
  rw [← transl_comp_inv g P, h, transl_comp_inv]

/-- The image of `E` under translation by `g`. -/
def gtransl (g : GPt K d0 d1) (E : Set (GPt K d0 d1)) : Set (GPt K d0 d1) := gmul g '' E

theorem transl_mem_vanish {g : GPt K d0 d1} {E : Set (GPt K d0 d1)} {P : MvPolynomial (V3 d0 d1) K} :
    transl g P ∈ vanish E ↔ P ∈ vanish (gtransl g E) := by
  constructor
  · rintro h _ ⟨e, he, rfl⟩
    rw [← eval_transl]; exact h e he
  · intro h e he
    rw [eval_transl]; exact h _ ⟨e, he, rfl⟩

/-- **Translation invariance of Hilbert functions.** -/
theorem hfun_vanish_transl (g : GPt K d0 d1) (E : Set (GPt K d0 d1)) (t : ℕ) :
    hfun blk D K (vanish (gtransl g E)) t = hfun blk D K (vanish E) t := by
  unfold hfun
  set F := FLE K blk (t • D)
  letI : FiniteDimensional K F := finiteDimensional_FLE K blk (t • D)
  congr 1
  let φ : MvPolynomial (V3 d0 d1) K →ₗ[K] MvPolynomial (V3 d0 d1) K := (transl g).toLinearMap
  have hmap : ((vanish (gtransl g E)).restrictScalars K ⊓ F).map φ = (vanish E).restrictScalars K ⊓ F := by
    apply le_antisymm
    · rintro _ ⟨P, ⟨hP1, hP2⟩, rfl⟩
      exact ⟨transl_mem_vanish.mpr hP1, transl_mem_FLE _ g hP2⟩
    · rintro Q ⟨hQ1, hQ2⟩
      refine ⟨transl (ginv g) Q, ⟨?_, transl_mem_FLE _ (ginv g) hQ2⟩, transl_inv_comp g Q⟩
      apply transl_mem_vanish.mp
      show transl g (transl (ginv g) Q) ∈ vanish E
      rw [transl_inv_comp]; exact hQ1
  rw [← hmap]
  haveI : FiniteDimensional K ↥((vanish (gtransl g E)).restrictScalars K ⊓ F) :=
    Submodule.finiteDimensional_of_le inf_le_right
  exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective φ (transl_injective g)
    ((vanish (gtransl g E)).restrictScalars K ⊓ F))

end StrongSix.M2

end


/- Public source module StrongSix.M2.Classify -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Algebraic subgroups of `G_a^{d₀} × G_m^{d₁}` (Roy, DALAG Prop. 5.6)

For a subset `E` of `G`:
* `linV E` is the subspace cut out by the linear forms that vanish on `E_x`;
* `latt E` is the lattice of `λ ∈ ℤ^{d₁}` with `y^λ = 1` on `E`;
* `prodSet V Λ = V × T_Λ`.

**`classify`**: an algebraic subgroup `E` (a subgroup that is the zero set of polynomials) equals
`linV E × T_{latt E}`. For `x ∈ V`, write `P(x, y, y⁻¹) = Σ_γ A_γ(L x) y^γ`, with `γ` ranging over
representatives of `ℤ^{d₁}/Λ` and `L` coordinates on `V`. Then apply `expPoly_indep_subgroup`.
-/

open MvPolynomial Module StrongSix.Thm1

namespace StrongSix.M2

variable {K : Type*} [Field K] [CharZero K] {d0 d1 : ℕ}

theorem chr_zero (y : Fin d1 → Kˣ) : chr y (0 : Fin d1 → ℤ) = 1 := by simp [chr]

/-- The lattice of characters trivial on `E`. -/
def latt (E : Set (GPt K d0 d1)) : AddSubgroup (Fin d1 → ℤ) := {
  carrier := {l | ∀ g ∈ E, chr g.2 l = 1}, add_mem' {a b} ha hb g hg := by rw [chr_add, ha g hg, hb g hg, one_mul]

  zero_mem' g _ := chr_zero g.2
  neg_mem' {a} ha g hg := by
    have h := chr_add g.2 (-a) a
    rw [neg_add_cancel, chr_zero, ha g hg, mul_one] at h
    exact h.symm }

/-- The subspace cut out by the linear forms vanishing on `E_x`. -/
def linV (E : Set (GPt K d0 d1)) : Submodule K (Fin d0 → K) := {
  carrier := {x | ∀ μ : (Fin d0 → K) →ₗ[K] K, (∀ g ∈ E, μ g.1 = 0) → μ x = 0}, add_mem' ha hb μ hμ := by rw [map_add, ha μ hμ, hb μ hμ, add_zero]

  zero_mem' μ _ := map_zero μ
  smul_mem' c x hx μ hμ := by rw [map_smul, hx μ hμ, smul_zero] }

/-- `V × T_Λ`. -/
def prodSet (V : Submodule K (Fin d0 → K)) (Λ : AddSubgroup (Fin d1 → ℤ)) : Set (GPt K d0 d1) :=
  {g | g.1 ∈ V ∧ ∀ l ∈ Λ, chr g.2 l = 1}

theorem subset_prodSet (E : Set (GPt K d0 d1)) : E ⊆ prodSet (linV E) (latt E) :=
  fun g hg => ⟨fun μ hμ => hμ g hg, fun l hl => hl g hg⟩

theorem chr_eq_of_sub_mem {Λ : AddSubgroup (Fin d1 → ℤ)} {y : Fin d1 → Kˣ}
    (hy : ∀ l ∈ Λ, chr y l = 1) {a b : Fin d1 → ℤ} (h : -a + b ∈ Λ) : chr y a = chr y b := by
  have := chr_add y a (-a + b)
  rw [add_neg_cancel_left, hy _ h, mul_one] at this
  exact this.symm

/-- **Roy, Prop. 5.6.** An algebraic subgroup of `G` is `V × T_Λ`. -/
theorem classify {E : Set (GPt K d0 d1)} (hE : IsSubgroupG E)
    {Ps : Set (MvPolynomial (V3 d0 d1) K)} (hzero : E = zeros Ps) :
    E = prodSet (linV E) (latt E) := by
  classical
  apply le_antisymm (subset_prodSet E)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [hzero]
  intro P hP
  -- coordinates on `V`
  set V := linV E
  set s := finrank K V
  let bV := Module.finBasis K V
  have hLex : ∀ i : Fin s, ∃ Li : (Fin d0 → K) →ₗ[K] K, Li.comp V.subtype = bV.coord i :=
    fun i => LinearMap.exists_extend _
  choose Li hLi using hLex
  let L : (Fin d0 → K) →ₗ[K] (Fin s → K) := LinearMap.pi Li
  have hLb : ∀ i k, L (bV k : Fin d0 → K) i = if k = i then 1 else 0 := by
    intro i k
    have := congrArg (fun f => f (bV k)) (hLi i)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    simp only [L, LinearMap.pi_apply, this, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  have hxV : ∀ x' ∈ V, x' = ∑ i, L x' i • (bV i : Fin d0 → K) := by
    intro x' hx'
    have h1 : (⟨x', hx'⟩ : V) = ∑ i, bV.repr ⟨x', hx'⟩ i • bV i := (bV.sum_repr _).symm
    have h2 := congrArg Subtype.val h1
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    convert h2 using 3 with i
    have := congrArg (fun f => f ⟨x', hx'⟩) (hLi i)
    simpa [L] using this
  -- `L(E_x)` spans
  have hspan : Submodule.span K ((fun g : GPt K d0 d1 => L g.1) '' E) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hφker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    apply hφ
    ext i
    have hμ : ∀ g ∈ E, (φ.comp L) g.1 = 0 := fun g hg =>
      hφker (Submodule.subset_span ⟨g, hg, rfl⟩)
    have := (bV i).2 (φ.comp L) hμ
    simp only [LinearMap.comp_apply] at this
    have hLbi : L (bV i : Fin d0 → K) = Pi.single i 1 := by
      funext j; rw [hLb]; simp [Pi.single_apply, eq_comm]
    simpa [hLbi] using this
  -- representatives of `ℤ^{d₁} / Λ`
  let Λ := latt E
  let rep : (Fin d1 → ℤ) → (Fin d1 → ℤ) := fun v => Quotient.out (QuotientAddGroup.mk v : (Fin d1 → ℤ) ⧸ Λ)
  have hrep : ∀ v, (QuotientAddGroup.mk (rep v) : (Fin d1 → ℤ) ⧸ Λ) = QuotientAddGroup.mk v :=
    fun v => Quotient.out_eq _
  have hchr : ∀ {y' : Fin d1 → Kˣ}, (∀ l ∈ Λ, chr y' l = 1) → ∀ v, chr y' v = chr y' (rep v) :=
    fun hy' v => chr_eq_of_sub_mem hy' (QuotientAddGroup.eq.mp (hrep v).symm)
  -- the expansion
  let δ : (V3 d0 d1 →₀ ℕ) → Fin d1 → ℤ :=
    fun m j => (m (Sum.inr (Sum.inl j)) : ℤ) - m (Sum.inr (Sum.inr j))
  let Qm : (V3 d0 d1 →₀ ℕ) → MvPolynomial (Fin s) K :=
    fun m => ∏ k, (∑ i, C ((bV i : Fin d0 → K) k) * X i) ^ m (Sum.inl k)
  have hQm : ∀ x' ∈ V, ∀ m, eval (L x') (Qm m) = ∏ k, x' k ^ m (Sum.inl k) := by
    intro x' hx' m
    simp only [Qm, map_prod, map_pow, map_sum, map_mul, eval_C, eval_X]
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 1
    have e := congrFun (hxV x' hx').symm k
    rw [← e]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  let Γ := P.support.image fun m => rep (δ m)
  let A : (Fin d1 → ℤ) → MvPolynomial (Fin s) K :=
    fun γ => ∑ m ∈ P.support.filter (fun m => rep (δ m) = γ), C (P.coeff m) * Qm m
  have hexp : ∀ g : GPt K d0 d1, g.1 ∈ V → (∀ l ∈ Λ, chr g.2 l = 1) →
      eval (pt g) P = ∑ γ ∈ Γ, eval (L g.1) (A γ) * chr g.2 γ := by
    intro g hg1 hg2
    rw [eval_pt]
    symm
    simp only [A, map_sum, Finset.sum_mul]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := P.support) (t := Γ)
      (g := fun m => rep (δ m)) (fun m hm => Finset.mem_image_of_mem (fun m => rep (δ m)) hm)
      (fun m => eval (L g.1) (C (P.coeff m) * Qm m) * chr g.2 (rep (δ m)))
    trans ∑ m ∈ P.support, eval (L g.1) (C (P.coeff m) * Qm m) * chr g.2 (rep (δ m))
    · rw [← hfib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, eval_C, hQm g.1 hg1, ← hchr hg2]
      ring
  -- the coefficients vanish
  have hA : ∀ γ ∈ Γ, A γ = 0 := by
    apply expPoly_indep_subgroup hE.toSubmonoidG L hspan Γ A id
    · intro i hi j hj hij
      by_contra hcon
      push Not at hcon
      simp only [id] at hcon
      apply hij
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hj
      have hab : -rep (δ a) + rep (δ b) ∈ Λ := fun g hg => by
        rw [chr_add, ← hcon g hg, ← chr_add, neg_add_cancel, chr_zero]
      have : (QuotientAddGroup.mk (rep (δ a)) : (Fin d1 → ℤ) ⧸ Λ) = QuotientAddGroup.mk (rep (δ b)) :=
        QuotientAddGroup.eq.mpr hab
      rw [hrep, hrep] at this
      simp only [rep, this]
    · intro g hg
      have := hexp g ((subset_prodSet E hg).1) ((subset_prodSet E hg).2)
      simp only [id]
      rw [← this]
      have hgz : g ∈ zeros Ps := hzero ▸ hg
      exact hgz P hP
  rw [hexp (x, y) hx hy]
  exact Finset.sum_eq_zero fun γ hγ => by rw [hA γ hγ, map_zero, zero_mul]

end StrongSix.M2

end


/- Public source module StrongSix.M2.Separate -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Restriction spaces and separation of cosets (Roy Ex. 8.5, Lemma 8.15)

* `restrE E`: polynomials ↦ their values on `E` (extended by `0`).
* `hfun_vanish_eq`: `hfun (vanish E) t = dim (restrictions of FLE(tD) to E)`.
* `hfun_union2`: if `B` has block degree `≤ c • D`, `B ≡ 0` on `E₁` and `B ≡ 1` on `E₂`, then
  `hfun I(E₁) t + hfun I(E₂) t ≤ hfun I(E₁ ∪ E₂) (t + c)`.
* `exists_sep`: for `γ ∉ V × T_Λ` there is `A ∈ I(V × T_Λ)` with `A ≡ 1` on `γ·(V × T_Λ)`.
* **`hfun_cosets_ge`**: for finitely many distinct cosets `gᵢ·G₀` of `G₀ = V × T_Λ`,
  `number of cosets · hfun I(G₀) t ≤ hfun I(⋃ gᵢ·G₀) (t + c)` for some `c`.
-/

open MvPolynomial Module Submodule StrongSix.Thm1

namespace StrongSix.M2

variable {K : Type*} [Field K] [CharZero K] {d0 d1 : ℕ}



/-- The restriction of a polynomial to `E`, as a function on `G` vanishing off `E`. -/
noncomputable def restrE (E : Set (GPt K d0 d1)) : (MvPolynomial (V3 d0 d1) K) →ₗ[K] (GPt K d0 d1 → K) where
  toFun P := E.indicator fun g => eval (pt g) P
  map_add' P Q := by
    funext g; by_cases hg : g ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hg]
  map_smul' c P := by
    funext g; by_cases hg : g ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hg]

open Classical in
theorem restrE_apply (E : Set (GPt K d0 d1)) (P : (MvPolynomial (V3 d0 d1) K)) (g : GPt K d0 d1) :
    restrE E P g = if g ∈ E then eval (pt g) P else 0 := by
  simp only [restrE, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_apply]

/-- The indicator projection on functions. -/
noncomputable def indE (E : Set (GPt K d0 d1)) : (GPt K d0 d1 → K) →ₗ[K] (GPt K d0 d1 → K) where
  toFun f := E.indicator f
  map_add' f f' := by
    funext g; by_cases hg : g ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hg]
  map_smul' c f := by
    funext g; by_cases hg : g ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hg]

open Classical in
theorem indE_apply (E : Set (GPt K d0 d1)) (f : GPt K d0 d1 → K) (g : GPt K d0 d1) :
    indE E f g = if g ∈ E then f g else 0 := by
  simp only [indE, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_apply]

variable (D : Fin 2 → ℕ)

/-- `hfun` as the dimension of a restriction space. -/
theorem hfun_vanish_eq (E : Set (GPt K d0 d1)) (t : ℕ) :
    hfun blk D K (vanish E) t = finrank K ((FLE K blk (t • D)).map (restrE E)) := by
  classical
  set F := FLE K blk (t • D)
  letI : FiniteDimensional K F := finiteDimensional_FLE K blk (t • D)
  let ρ := (restrE E).domRestrict F
  have h1 := LinearMap.finrank_range_add_finrank_ker ρ
  have hrange : LinearMap.range ρ = F.map (restrE E) := LinearMap.range_domRestrict _ _
  have hker : LinearMap.ker ρ = ((vanish E).restrictScalars K).comap F.subtype := by
    ext ⟨P, hP⟩
    simp only [LinearMap.mem_ker, ρ, LinearMap.domRestrict_apply, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.restrictScalars_mem]
    constructor
    · intro h g hg
      have := congrFun h g
      rwa [restrE_apply, if_pos hg] at this
    · intro h
      funext g
      rw [restrE_apply]
      split_ifs with hg
      · exact h g hg
      · rfl
  rw [hrange, hker, finrank_comap_subtype, inf_comm] at h1
  have e : hfun blk D K (vanish E) t = finrank K F - finrank K ↥((vanish E).restrictScalars K ⊓ F) :=
    rfl
  rw [e]
  omega

/-- **Two separated sets.** -/
theorem hfun_union2 {E1 E2 : Set (GPt K d0 d1)} {Bp : (MvPolynomial (V3 d0 d1) K)} {c : ℕ}
    (hB : Bp ∈ FLE K blk (c • D)) (hB1 : ∀ g ∈ E1, eval (pt g) Bp = 0)
    (hB2 : ∀ g ∈ E2, eval (pt g) Bp = 1) (t : ℕ) :
    hfun blk D K (vanish E1) t + hfun blk D K (vanish E2) t ≤
      hfun blk D K (vanish (E1 ∪ E2)) (t + c) := by
  classical
  rw [hfun_vanish_eq, hfun_vanish_eq, hfun_vanish_eq]
  set F0 := FLE K blk (t • D)
  set F1 := FLE K blk ((t + c) • D)
  set R := F1.map (restrE (E1 ∪ E2))
  have hdeg : ∀ {P Q : (MvPolynomial (V3 d0 d1) K)}, P ∈ FLE K blk (c • D) → Q ∈ F0 → P * Q ∈ F1 := fun hP hQ => by
    have := mul_mem_FLE K hP hQ
    rwa [show c • D + t • D = (t + c) • D by rw [add_nsmul, add_comm]] at this
  have h1mem : (1 : (MvPolynomial (V3 d0 d1) K)) - Bp ∈ FLE K blk (c • D) :=
    Submodule.sub_mem _ (one_mem_FLE (K := K) (d0 := d0) (d1 := d1) (c • D)) hB
  -- `R` surjects onto the restrictions to `E₁`
  have hR1 : F0.map (restrE E1) ≤ R.map (indE E1) := by
    rintro _ ⟨P, hP, rfl⟩
    refine ⟨restrE (E1 ∪ E2) ((1 - Bp) * P), ⟨(1 - Bp) * P, hdeg h1mem hP, rfl⟩, ?_⟩
    funext g
    rw [indE_apply, restrE_apply, restrE_apply]
    by_cases hg : g ∈ E1
    · simp only [hg, Set.mem_union, true_or, if_true, map_mul, map_sub, map_one, hB1 g hg, sub_zero,
        one_mul]
    · rw [if_neg hg, if_neg hg]
  -- the kernel of `indE E₁` on `R` contains `B · F₀`
  let K2 := F0.map ((restrE (E1 ∪ E2)).comp (LinearMap.mulLeft K Bp))
  have hK2 : K2 ≤ R ⊓ LinearMap.ker (indE E1) := by
    rintro _ ⟨P, hP, rfl⟩
    refine ⟨⟨Bp * P, hdeg hB hP, rfl⟩, LinearMap.mem_ker.mpr ?_⟩
    funext g
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, indE_apply, restrE_apply,
      Pi.zero_apply]
    split_ifs with hg hg'
    · rw [map_mul, hB1 g hg, zero_mul]
    · exact absurd (Set.mem_union_left _ hg) hg'
    · rfl
  have hK2E2 : F0.map (restrE E2) ≤ K2.map (indE E2) := by
    rintro _ ⟨P, hP, rfl⟩
    refine ⟨_, ⟨P, hP, rfl⟩, ?_⟩
    funext g
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, indE_apply, restrE_apply]
    by_cases hg : g ∈ E2
    · rw [if_pos hg, if_pos (Set.mem_union_right _ hg), if_pos hg, map_mul, hB2 g hg, one_mul]
    · rw [if_neg hg, if_neg hg]
  -- dimension count
  letI : FiniteDimensional K F1 := finiteDimensional_FLE K blk ((t + c) • D)
  have : FiniteDimensional K R := Module.Finite.map _ _
  let π := (indE E1).domRestrict R
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_domRestrict] at hrn
  have hkerπ : finrank K (LinearMap.ker π) = finrank K ↥(R ⊓ LinearMap.ker (indE E1)) := by
    have : LinearMap.ker π = (LinearMap.ker (indE E1)).comap R.subtype := by
      ext x; simp [π]
    rw [this, finrank_comap_subtype]
  have e1 := Submodule.finrank_mono hR1
  have e2 := Submodule.finrank_mono hK2
  haveI : FiniteDimensional K K2 := Submodule.finiteDimensional_of_le (hK2.trans inf_le_left)
  have e3 := Submodule.finrank_mono hK2E2
  have e4 := Submodule.finrank_map_le (indE E2) K2
  omega

/-! ### Monotonicity and an upper bound for unions -/

theorem hfun_vanish_mono (E : Set (GPt K d0 d1)) {t t' : ℕ} (h : t ≤ t') :
    hfun blk D K (vanish E) t ≤ hfun blk D K (vanish E) t' := by
  letI := finiteDimensional_FLE K (blk (d0 := d0) (d1 := d1)) (t' • D)
  rw [hfun_vanish_eq, hfun_vanish_eq]
  apply Submodule.finrank_mono
  apply Submodule.map_mono
  apply FLE_mono
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Nat.mul_le_mul_right _ h

/-- **Unions**: `hfun I(E₁ ∪ E₂) ≤ hfun I(E₁) + hfun I(E₂)`. -/
theorem hfun_union_le (E1 E2 : Set (GPt K d0 d1)) (t : ℕ) :
    hfun blk D K (vanish (E1 ∪ E2)) t ≤ hfun blk D K (vanish E1) t + hfun blk D K (vanish E2) t := by
  classical
  rw [hfun_vanish_eq, hfun_vanish_eq, hfun_vanish_eq]
  set F := FLE K blk (t • D)
  letI : FiniteDimensional K F := finiteDimensional_FLE K blk (t • D)
  have hsplit : F.map (restrE (E1 ∪ E2)) ≤
      F.map (restrE E1) ⊔ (F.map (restrE E2)).map (indE (E2 \ E1)) := by
    rintro _ ⟨P, hP, rfl⟩
    refine Submodule.mem_sup.mpr ⟨restrE E1 P, ⟨P, hP, rfl⟩, indE (E2 \ E1) (restrE E2 P),
      ⟨restrE E2 P, ⟨P, hP, rfl⟩, rfl⟩, ?_⟩
    funext g
    simp only [Pi.add_apply, restrE_apply, indE_apply, Set.mem_union, Set.mem_diff]
    by_cases h1 : g ∈ E1 <;> by_cases h2 : g ∈ E2 <;> simp [h1, h2]
  calc finrank K (F.map (restrE (E1 ∪ E2)))
      ≤ finrank K ↥(F.map (restrE E1) ⊔ (F.map (restrE E2)).map (indE (E2 \ E1))) :=
        Submodule.finrank_mono hsplit
    _ ≤ finrank K (F.map (restrE E1)) + finrank K ((F.map (restrE E2)).map (indE (E2 \ E1))) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ finrank K (F.map (restrE E1)) + finrank K (F.map (restrE E2)) := by
        gcongr; exact Submodule.finrank_map_le _ _

/-! ### Separating polynomials -/

/-- The monomial `Y^{λ⁺} Z^{λ⁻}`, which is `y^λ` on `G`. -/
noncomputable def monoChr (l : Fin d1 → ℤ) : (MvPolynomial (V3 d0 d1) K) :=
  ∏ j, if 0 ≤ l j then X (Sum.inr (Sum.inl j)) ^ (l j).toNat else X (Sum.inr (Sum.inr j)) ^ (-l j).toNat

theorem eval_monoChr (g : GPt K d0 d1) (l : Fin d1 → ℤ) :
    eval (pt g) (monoChr l) = chr g.2 l := by
  simp only [monoChr, map_prod, chr]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [map_pow, eval_X]
    simp only [pt, Sum.elim_inr, Sum.elim_inl]
    rw [← zpow_natCast, Int.toNat_of_nonneg h]
  · rw [map_pow, eval_X]
    simp only [pt, Sum.elim_inr]
    rw [Units.val_inv_eq_inv_val, ← zpow_natCast, Int.toNat_of_nonneg (by omega), inv_zpow',
      neg_neg]

/-- A polynomial vanishing on `V × T_Λ` and equal to `1` on `γ·(V × T_Λ)`, when `γ ∉ V × T_Λ`. -/
theorem exists_sep (V : Submodule K (Fin d0 → K)) (Λ : AddSubgroup (Fin d1 → ℤ)) (γ : GPt K d0 d1)
    (hγ : γ ∉ prodSet V Λ) : ∃ A : (MvPolynomial (V3 d0 d1) K), A ∈ vanish (prodSet V Λ) ∧
      ∀ g ∈ prodSet V Λ, eval (pt (gmul γ g)) A = 1 := by
  by_cases hx : γ.1 ∈ V
  · have : ∃ l ∈ Λ, chr γ.2 l ≠ 1 := by
      by_contra h; push Not at h; exact hγ ⟨hx, h⟩
    obtain ⟨l, hl, hne⟩ := this
    have hne' : chr γ.2 l - 1 ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨C ((chr γ.2 l - 1)⁻¹) * (monoChr l - 1), fun g hg => ?_, fun g hg => ?_⟩
    · simp [eval_monoChr, hg.2 l hl]
    · simp only [map_mul, eval_C, map_sub, eval_monoChr, map_one, gmul, chr_mul, hg.2 l hl,
        mul_one]
      exact inv_mul_cancel₀ hne'
  · obtain ⟨μ, hμγ, hVμ⟩ := Submodule.exists_le_ker_of_notMem hx
    let lin : (MvPolynomial (V3 d0 d1) K) := ∑ k, C (μ (Pi.single k 1)) * X (Sum.inl k)
    have hlin : ∀ h : GPt K d0 d1, eval (pt h) lin = μ h.1 := by
      intro h
      simp only [lin, map_sum, map_mul, eval_C, eval_X, pt, Sum.elim_inl]
      rw [LinearMap.pi_apply_eq_sum_univ μ h.1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul, mul_comm]
      congr 2
      funext i; simp [Pi.single_apply, eq_comm]
    refine ⟨C ((μ γ.1)⁻¹) * lin, fun g hg => ?_, fun g hg => ?_⟩
    · simp only [map_mul, eval_C, hlin]
      rw [hVμ hg.1, mul_zero]
    · simp only [map_mul, eval_C, hlin, gmul, map_add]
      rw [hVμ hg.1, add_zero]
      exact inv_mul_cancel₀ hμγ

/-- **Separation of cosets.** -/
theorem hfun_cosets_ge (hD : ∀ i, 1 ≤ D i) (V : Submodule K (Fin d0 → K))
    (Λ : AddSubgroup (Fin d1 → ℤ)) (s : Finset (GPt K d0 d1))
    (hdist : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → gmul (ginv b) a ∉ prodSet V Λ) :
    ∃ c : ℕ, ∀ t, s.card * hfun blk D K (vanish (prodSet V Λ)) t ≤
      hfun blk D K (vanish (⋃ a ∈ s, gtransl a (prodSet V Λ))) (t + c) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun t => by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih fun x hx y hy hxy =>
      hdist x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    -- the separating polynomial
    have hsep : ∀ b ∈ s, ∃ A : (MvPolynomial (V3 d0 d1) K), A ∈ vanish (prodSet V Λ) ∧
        ∀ g ∈ prodSet V Λ, eval (pt (gmul (gmul (ginv b) a) g)) A = 1 := fun b hb =>
      exists_sep V Λ _ (hdist a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb)))
    choose! Asep hAvan hAone using hsep
    let Bp : (MvPolynomial (V3 d0 d1) K) := ∏ b ∈ s, transl (ginv b) (Asep b)
    have hB1 : ∀ h ∈ ⋃ b ∈ s, gtransl b (prodSet V Λ), eval (pt h) Bp = 0 := by
      intro h hh
      simp only [Set.mem_iUnion] at hh
      obtain ⟨b, hb, g, hg, rfl⟩ := hh
      simp only [Bp, map_prod]
      apply Finset.prod_eq_zero hb
      rw [eval_transl, ← gmul_assoc, gmul_ginv, gzero_gmul]
      exact hAvan b hb g hg
    have hB2 : ∀ h ∈ gtransl a (prodSet V Λ), eval (pt h) Bp = 1 := by
      rintro _ ⟨g, hg, rfl⟩
      simp only [Bp, map_prod]
      apply Finset.prod_eq_one
      intro b hb
      rw [eval_transl, ← gmul_assoc]
      exact hAone b hb g hg
    set cB := Bp.totalDegree
    have hBp : Bp ∈ FLE K blk (cB • D) := mem_FLE_totalDegree blk D K hD Bp
    refine ⟨c + cB, fun t => ?_⟩
    have h2 := hfun_union2 D hBp hB1 hB2 (t + c)
    have h3 := hfun_vanish_transl D a (prodSet V Λ) (t + c)
    have h4 := hfun_vanish_mono D (prodSet V Λ) (show t ≤ t + c by omega)
    have h5 := hc t
    have hU : (⋃ x ∈ insert a s, gtransl x (prodSet V Λ)) =
        (⋃ b ∈ s, gtransl b (prodSet V Λ)) ∪ gtransl a (prodSet V Λ) := by
      rw [Finset.set_biUnion_insert, Set.union_comm]
    rw [hU, Finset.card_insert_of_notMem ha, ← add_assoc]
    nlinarith

end StrongSix.M2

end


/- Public source module StrongSix.M2.Subgroup -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The obstruction subgroups `h₀ × T_U` and their Hilbert functions

For a `K`-subspace `h₀ ⊆ K^{d₀}` and a `ℚ`-subspace `U ⊆ ℚ^{d₁}`, `TU U ⊆ (K^×)^{d₁}` is the subtorus cut
out by the characters `y^φ`, `φ ∈ U ∩ ℤ^{d₁}`. The subgroup `h₀ × T_U` has dimension
`h = dim h₀` plus `r = d₁ − dim U`.

* `exists_torus_pt`: for integral `c ∉ U` there is `y ∈ T_U` with `y^c ≠ 1` (char 0).
* **`exists_indep_restr`**: there are `(N₀/h + 1)^h · (N₁/r + 1)^r` polynomials of bidegree
  `≤ (N₀, N₁)` whose restrictions to `h₀ × T_U` are linearly independent. This is the lower bound
  `H(h₀ × T_U; D) ≫ D₀^h D₁^r` (Roy, LIL Prop. 8.3; here by a direct count). The proof uses
  coordinates on `h₀`, independent characters on `T_U`, and Dedekind's lemma.
-/

open MvPolynomial Module StrongSix.Thm1

section

variable {K : Type*} [Field K] {d0 d1 : ℕ}

/-! ### Bidegree bookkeeping -/

theorem StrongSix.Thm1.BidegLE.mono {P : MvPolynomial (Var d0 d1) K} {a b a' b' : ℕ} (h : BidegLE P a b)
    (ha : a ≤ a') (hb : b ≤ b') : BidegLE P a' b' := fun m hm =>
  ⟨(h m hm).1.trans ha, (h m hm).2.trans hb⟩

theorem StrongSix.Thm1.BidegLE.one (a b : ℕ) : BidegLE (1 : MvPolynomial (Var d0 d1) K) a b := by
  intro m hm
  classical
  rw [show (1 : MvPolynomial (Var d0 d1) K) = monomial 0 1 from rfl] at hm
  have := support_monomial_subset hm
  simp at this; subst this; simp

theorem StrongSix.Thm1.BidegLE.add {P Q : MvPolynomial (Var d0 d1) K} {a b : ℕ} (hP : BidegLE P a b)
    (hQ : BidegLE Q a b) : BidegLE (P + Q) a b := fun m hm => by
  classical
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

theorem StrongSix.Thm1.BidegLE.smul {P : MvPolynomial (Var d0 d1) K} {a b : ℕ} (hP : BidegLE P a b) (c : K) :
    BidegLE (c • P) a b := fun m hm => hP m (support_smul hm)

theorem StrongSix.Thm1.BidegLE.sum {ι : Type*} (s : Finset ι) {P : ι → MvPolynomial (Var d0 d1) K} {a b : ℕ}
    (h : ∀ i ∈ s, BidegLE (P i) a b) : BidegLE (∑ i ∈ s, P i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp at hm
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem StrongSix.Thm1.BidegLE.mul {P Q : MvPolynomial (Var d0 d1) K} {a b a' b' : ℕ} (hP : BidegLE P a b)
    (hQ : BidegLE Q a' b') : BidegLE (P * Q) (a + a') (b + b') := fun m hm => by
  classical
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul P Q hm)
  simp only [Finsupp.add_apply, Finset.sum_add_distrib]
  exact ⟨add_le_add (hP u hu).1 (hQ v hv).1, add_le_add (hP u hu).2 (hQ v hv).2⟩

theorem StrongSix.Thm1.BidegLE.pow {P : MvPolynomial (Var d0 d1) K} {a b : ℕ} (hP : BidegLE P a b) (n : ℕ) :
    BidegLE (P ^ n) (n * a) (n * b) := by
  induction n with
  | zero => simpa using BidegLE.one 0 0
  | succ n ih => rw [pow_succ, add_mul, add_mul, one_mul, one_mul]; exact ih.mul hP

theorem StrongSix.Thm1.BidegLE.prod {ι : Type*} (s : Finset ι) {P : ι → MvPolynomial (Var d0 d1) K} {a b : ι → ℕ}
    (h : ∀ i ∈ s, BidegLE (P i) (a i) (b i)) :
    BidegLE (∏ i ∈ s, P i) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BidegLE.one 0 0
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem StrongSix.Thm1.BidegLE.X_inl (i : Fin d0) : BidegLE (X (Sum.inl i) : MvPolynomial (Var d0 d1) K) 1 0 := by
  intro m hm
  classical
  rw [X, support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
  subst hm
  simp [Finsupp.single_apply]

theorem StrongSix.Thm1.BidegLE.X_inr (j : Fin d1) : BidegLE (X (Sum.inr j) : MvPolynomial (Var d0 d1) K) 0 1 := by
  intro m hm
  classical
  rw [X, support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
  subst hm
  simp [Finsupp.single_apply]

theorem StrongSix.Thm1.BidegLE.C_mul {P : MvPolynomial (Var d0 d1) K} {a b : ℕ} (hP : BidegLE P a b) (c : K) :
    BidegLE (C c * P) a b := by
  rw [← smul_eq_C_mul]; exact hP.smul c

end
namespace StrongSix.M2
variable {K : Type*} [Field K] {d0 d1 : ℕ}

/-- The subtorus `T_U = {y : y^φ = 1 for all integral φ ∈ U}`. -/
def TU (K : Type*) [Field K] (U : Submodule ℚ (Fin d1 → ℚ)) : Subgroup (Fin d1 → Kˣ) where
  carrier := {y | ∀ φ : Fin d1 → ℤ, (fun j => (φ j : ℚ)) ∈ U → ∏ j, y j ^ φ j = 1}
  one_mem' φ _ := by simp
  mul_mem' {y z} hy hz φ hφ := by
    simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib, hy φ hφ, hz φ hφ, mul_one]
  inv_mem' {y} hy φ hφ := by
    simp only [Pi.inv_apply, inv_zpow', zpow_neg, Finset.prod_inv_distrib, hy φ hφ, inv_one]

theorem prod_zpow_eq {G : Type*} [CommGroup G] (u : G) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ j ∈ s, u ^ f j = u ^ ∑ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]

/-- Points of `T_U` separate characters outside `U` (char 0). -/
theorem exists_torus_pt [CharZero K] (U : Submodule ℚ (Fin d1 → ℚ)) {c : Fin d1 → ℤ}
    (hc : (fun j => (c j : ℚ)) ∉ U) : ∃ y ∈ TU K U, ∏ j, y j ^ c j ≠ 1 := by
  obtain ⟨f, hfc, hUf⟩ := Submodule.exists_le_ker_of_notMem hc
  let β : Fin d1 → ℚ := fun j => f (Pi.single j 1)
  let N : ℕ := ∏ j, (β j).den
  have hden : ∀ j, (β j).den ∣ N := fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  let b : Fin d1 → ℤ := fun j => (β j).num * ((N / (β j).den : ℕ) : ℤ)
  have hb : ∀ j, (b j : ℚ) = N * β j := by
    intro j
    simp only [b, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div (hden j) (by exact_mod_cast (β j).den_nz)]
    nth_rewrite 3 [← Rat.num_div_den (β j)]
    field_simp
  have hN : (N : ℚ) ≠ 0 := by
    simp only [N, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast (β j).den_nz
  -- `Σ b_j ψ_j = N f(ψ)`
  have hlin : ∀ ψ : Fin d1 → ℤ, ((∑ j, b j * ψ j : ℤ) : ℚ) = N * f (fun j => (ψ j : ℚ)) := by
    intro ψ
    rw [LinearMap.pi_apply_eq_sum_univ f, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb j]
    simp only [β, smul_eq_mul]
    have : (fun i => if j = i then (1 : ℚ) else 0) = Pi.single j 1 := by
      funext i; simp [Pi.single_apply, eq_comm]
    rw [this]; ring
  let u : Kˣ := Units.mk0 2 two_ne_zero
  have hu : ∀ n : ℤ, u ^ n = 1 → n = 0 := by
    intro n hn
    have h2 : ((2 : ℚ) ^ n : ℚ) = 1 := by
      have : ((u ^ n : Kˣ) : K) = 1 := by rw [hn]; rfl
      rw [Units.val_zpow_eq_zpow_val] at this
      have : (((2 : ℚ) ^ n : ℚ) : K) = ((1 : ℚ) : K) := by push_cast; exact this
      exact_mod_cast this
    exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp h2
  refine ⟨fun j => u ^ b j, fun φ hφ => ?_, fun h => ?_⟩
  · simp only [← zpow_mul]
    rw [prod_zpow_eq]
    have : ((∑ j, b j * φ j : ℤ) : ℚ) = 0 := by rw [hlin, hUf hφ, mul_zero]
    rw [show ∑ j, b j * φ j = 0 by exact_mod_cast this, zpow_zero]
  · simp only [← zpow_mul] at h
    rw [prod_zpow_eq] at h
    have h0 := hu _ h
    have : ((∑ j, b j * c j : ℤ) : ℚ) = 0 := by rw [h0]; rfl
    rw [hlin] at this
    exact hfc ((mul_eq_zero.mp this).resolve_left hN)

/-! ### Independent characters -/

/-- The character `y ↦ ∏ₖ y_{j k}^{b k}` of `T_U`. -/
def torusChar (U : Submodule ℚ (Fin d1 → ℚ)) {κ : Type*} [Fintype κ] (jj : κ → Fin d1) (b : κ → ℕ) :
    TU K U →* K where
  toFun y := ∏ k, ((y.1 (jj k) : Kˣ) : K) ^ b k
  map_one' := by simp
  map_mul' y z := by
    simp only [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, mul_pow, Finset.prod_mul_distrib]

theorem torusChar_injective [CharZero K] (U : Submodule ℚ (Fin d1 → ℚ)) {κ : Type*} [Fintype κ]
    (jj : κ → Fin d1) (hj : Function.Injective jj)
    (hind : LinearIndependent ℚ fun k => U.mkQ (Pi.single (jj k) 1)) :
    Function.Injective (torusChar (K := K) U jj) := by
  classical
  intro b b' hbb
  let c : Fin d1 → ℤ := fun i => ∑ k, if jj k = i then ((b k : ℤ) - b' k) else 0
  have hcU : (fun i => (c i : ℚ)) ∈ U := by
    by_contra hc
    obtain ⟨y, hy, hne⟩ := exists_torus_pt (K := K) U hc
    apply hne
    have hyc : ∏ i, y i ^ c i = ∏ k, y (jj k) ^ ((b k : ℤ) - b' k) := by
      simp only [c, ← prod_zpow_eq]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Finset.prod_eq_single (jj k) (fun i _ hi => by rw [if_neg (Ne.symm hi), zpow_zero])
        (by simp)]
      simp
    rw [hyc]
    have := congrArg (fun χ : TU K U →* K => χ ⟨y, hy⟩) hbb
    simp only [torusChar, MonoidHom.coe_mk, OneHom.coe_mk] at this
    have e : ∏ k, y (jj k) ^ ((b k : ℤ) - b' k) =
        (∏ k, y (jj k) ^ b k) / ∏ k, y (jj k) ^ b' k := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [zpow_sub, zpow_natCast, zpow_natCast, div_eq_mul_inv]
    rw [e, div_eq_one]
    apply Units.val_injective
    simp only [Units.coe_prod, Units.val_pow_eq_pow_val]
    exact this
  -- `π(c) = Σ (b k − b' k) π(e_{j k}) = 0`
  have hvec : (fun i => (c i : ℚ)) =
      ∑ k, (((b k : ℤ) - b' k : ℤ) : ℚ) • Pi.single (jj k) (1 : ℚ) := by
    funext i
    simp only [c, Int.cast_sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : jj k = i
    · simp [h]
    · simp [h, Ne.symm h]
  have hsum : ∑ k, (((b k : ℤ) - b' k : ℤ) : ℚ) • U.mkQ (Pi.single (jj k) 1) = 0 := by
    have : U.mkQ (fun i => (c i : ℚ)) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hcU
    rw [hvec, map_sum] at this
    simpa only [map_smul] using this
  have := (Fintype.linearIndependent_iff.mp hind) _ hsum
  funext k
  have hk := this k
  have : ((b k : ℤ) : ℚ) = ((b' k : ℤ) : ℚ) := by push_cast at hk ⊢; linarith
  exact_mod_cast this

/-! ### The main count -/

/-- The points of `h₀ × T_U`. -/
abbrev HPts (h0 : Submodule K (Fin d0 → K)) (U : Submodule ℚ (Fin d1 → ℚ)) :=
  {g : GPt K d0 d1 // g.1 ∈ h0 ∧ g.2 ∈ TU K U}

/-- The restriction of a polynomial to `h₀ × T_U`. -/
noncomputable def restr (h0 : Submodule K (Fin d0 → K)) (U : Submodule ℚ (Fin d1 → ℚ))
    (P : MvPolynomial (Var d0 d1) K) : HPts h0 U → K := fun g => eval g.1.coords P

theorem exists_indep_quot (U : Submodule ℚ (Fin d1 → ℚ)) :
    ∃ (κ : Type) (_ : Fintype κ) (jj : κ → Fin d1), Function.Injective jj ∧
      Fintype.card κ = d1 - finrank ℚ U ∧
      LinearIndependent ℚ fun k => U.mkQ (Pi.single (jj k) 1) := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ :=
    exists_linearIndependent' ℚ (fun i : Fin d1 => U.mkQ (Pi.single i (1 : ℚ)))
  haveI : Fintype κ := Fintype.ofInjective a ha
  refine ⟨κ, inferInstance, a, ha, ?_, hli⟩
  have hspan : Submodule.span ℚ (Set.range fun i : Fin d1 => U.mkQ (Pi.single i (1 : ℚ))) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective U x
    have hv : v = ∑ i, v i • Pi.single i (1 : ℚ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [LinearMap.map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h1 := finrank_span_eq_card hli
  rw [hsp, hspan, finrank_top] at h1
  have h2 := Submodule.finrank_quotient_add_finrank U
  simp only [Module.finrank_fin_fun] at h2
  omega

/-- **Lower bound for the Hilbert function of `h₀ × T_U`.** -/
theorem exists_indep_restr [CharZero K] (h0 : Submodule K (Fin d0 → K))
    (U : Submodule ℚ (Fin d1 → ℚ)) (N0 N1 : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → MvPolynomial (Var d0 d1) K),
      Fintype.card ι = (N0 / finrank K h0 + 1) ^ finrank K h0 *
        (N1 / (d1 - finrank ℚ U) + 1) ^ (d1 - finrank ℚ U) ∧
      (∀ i, BidegLE (P i) N0 N1) ∧ LinearIndependent K fun i => restr h0 U (P i) := by
  classical
  set h := finrank K h0 with hh
  obtain ⟨κ, _, jj, hj, hκ, hind⟩ := exists_indep_quot U
  set r := d1 - finrank ℚ U with hr
  -- coordinates on `h₀`
  let v := Module.finBasis K h0
  have hL : ∀ i : Fin h, ∃ L : (Fin d0 → K) →ₗ[K] K, L.comp h0.subtype = v.coord i :=
    fun i => LinearMap.exists_extend _
  choose L hLv using hL
  have hLk : ∀ i k, L i (v k : Fin d0 → K) = if k = i then 1 else 0 := by
    intro i k
    have := congrArg (fun f => f (v k)) (hLv i)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [this, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  let lpoly : Fin h → MvPolynomial (Var d0 d1) K :=
    fun i => ∑ j, C (L i (Pi.single j 1)) * X (Sum.inl j)
  have hlpoly : ∀ i (g : GPt K d0 d1), eval g.coords (lpoly i) = L i g.1 := by
    intro i g
    simp only [lpoly, map_sum, map_mul, eval_C, eval_X, GPt.coords, Sum.elim_inl]
    rw [LinearMap.pi_apply_eq_sum_univ (L i) g.1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    funext i'; simp [Pi.single_apply, eq_comm]
  have hlpolyB : ∀ i, BidegLE (lpoly i) 1 0 := fun i =>
    BidegLE.sum _ fun j _ => (BidegLE.X_inl j).C_mul _
  -- the family
  let M0 := N0 / h + 1
  let M1 := N1 / r + 1
  let ι := (Fin h → Fin M0) × (κ → Fin M1)
  let P : ι → MvPolynomial (Var d0 d1) K := fun ab =>
    (∏ i, lpoly i ^ (ab.1 i : ℕ)) * ∏ k, X (Sum.inr (jj k)) ^ (ab.2 k : ℕ)
  refine ⟨ι, inferInstance, P, ?_, ?_, ?_⟩
  · simp [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hκ, M0, M1]
  · intro ab
    have hA := BidegLE.prod Finset.univ (a := fun i => (ab.1 i : ℕ) * 1) (b := fun _ => (ab.1 _ : ℕ) * 0)
      (P := fun i => lpoly i ^ (ab.1 i : ℕ)) fun i _ => (hlpolyB i).pow _
    have hB := BidegLE.prod Finset.univ (a := fun k => (ab.2 k : ℕ) * 0) (b := fun k => (ab.2 k : ℕ) * 1)
      (P := fun k => (X (Sum.inr (jj k)) : MvPolynomial (Var d0 d1) K) ^ (ab.2 k : ℕ))
      fun k _ => (BidegLE.X_inr (jj k)).pow _
    refine (hA.mul hB).mono ?_ ?_
    · simp only [mul_one, mul_zero, Finset.sum_const_zero, add_zero]
      calc ∑ i, (ab.1 i : ℕ) ≤ ∑ _i : Fin h, N0 / h :=
            Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (ab.1 i).2
        _ = h * (N0 / h) := by simp
        _ ≤ N0 := Nat.mul_div_le N0 h
    · simp only [mul_one, mul_zero, Finset.sum_const_zero, zero_add]
      calc ∑ k, (ab.2 k : ℕ) ≤ ∑ _k : κ, N1 / r :=
            Finset.sum_le_sum fun k _ => Nat.lt_succ_iff.mp (ab.2 k).2
        _ = r * (N1 / r) := by simp [hκ]
        _ ≤ N1 := Nat.mul_div_le N1 r
  · rw [Fintype.linearIndependent_iff]
    intro w hw
    -- evaluate at the points `(Σ sᵢ vᵢ, y)`
    let χ := torusChar (K := K) U jj
    have hχinj := torusChar_injective (K := K) U jj hj hind
    have hval : ∀ (s : Fin h → K) (y : TU K U),
        ∑ ab : ι, w ab * ((∏ i, s i ^ (ab.1 i : ℕ)) * χ (fun k => (ab.2 k : ℕ)) y) = 0 := by
      intro s y
      let x : Fin d0 → K := ∑ k, s k • (v k : Fin d0 → K)
      have hx : x ∈ h0 := Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (v k).2
      have hLx : ∀ i, L i x = s i := by
        intro i
        simp only [x, map_sum, map_smul, hLk, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have := congrFun hw ⟨(x, y.1), hx, y.2⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, restr] at this
      rw [← this]
      refine Finset.sum_congr rfl fun ab _ => ?_
      simp only [P, map_mul, map_prod, map_pow, hlpoly, hLx]
      simp only [eval_X, GPt.coords, Sum.elim_inr, χ, torusChar, MonoidHom.coe_mk, OneHom.coe_mk]
    -- step 1: for each `y`, the coefficient of each monomial in `s` vanishes
    have hstep : ∀ (a : Fin h → Fin M0) (y : TU K U),
        ∑ b : κ → Fin M1, w (a, b) * χ (fun k => (b k : ℕ)) y = 0 := by
      intro a y
      let mono : (Fin h → Fin M0) → (Fin h →₀ ℕ) :=
        fun a => Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ)
      have hmono : Function.Injective mono := by
        intro a a' haa
        funext i
        have := congrArg (fun m : Fin h →₀ ℕ => m i) haa
        simp only [mono, Finsupp.coe_equivFunOnFinite_symm] at this
        exact Fin.ext this
      let Q : MvPolynomial (Fin h) K :=
        ∑ a : Fin h → Fin M0, monomial (mono a) (∑ b : κ → Fin M1, w (a, b) * χ (fun k => (b k : ℕ)) y)
      have hQ : Q = 0 := by
        apply MvPolynomial.funext
        intro s
        rw [map_zero, ← hval s y, Fintype.sum_prod_type]
        simp only [Q, map_sum, eval_monomial]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [mono, Finsupp.coe_equivFunOnFinite_symm]
        ring
      have := congrArg (fun p : MvPolynomial (Fin h) K => p.coeff (mono a)) hQ
      simp only [Q, coeff_sum, coeff_monomial] at this
      rw [Finset.sum_eq_single a (fun a' _ ha' => by rw [if_neg (hmono.ne ha')])
        (by simp)] at this
      simpa using this
    -- step 2: Dedekind
    have hded : LinearIndependent K fun b : κ → Fin M1 => (χ (fun k => (b k : ℕ)) : TU K U → K) := by
      have := (linearIndependent_monoidHom (TU K U) K).comp (fun b : κ → Fin M1 => χ fun k => (b k : ℕ))
        (hχinj.comp fun b b' hb => funext fun k => Fin.ext (congrFun hb k))
      exact this
    rintro ⟨a, b⟩
    have := (Fintype.linearIndependent_iff.mp hded) (fun b => w (a, b)) (by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hstep a y)
    exact this b

end StrongSix.M2

end


/- Public source module StrongSix.M2.Dims -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Dimension bounds for `V × T_U`

* `lsat U`: the saturated lattice `U ∩ ℤ^{d₁}`. `prodSet h₀ (lsat U)` is the connected subgroup
  `h₀ × T_U` of MultEst.
* `liftP`: polynomials in `X, Y` (`StrongSix.Thm1.Var`) viewed in `B = K[X, Y, Z]`.
* `hfun_prodSet_ge`: the lower bound
  `(tD₀/h + 1)^h (tD₁/r + 1)^r ≤ hfun I(h₀ × T_U) t`, with `h = dim h₀` and `r = d₁ − dim U`, from `exists_indep_restr` (`Subgroup.lean`).
-/

open MvPolynomial Module Submodule StrongSix.Thm1

namespace StrongSix.M2

variable {K : Type*} [Field K] [CharZero K] {d0 d1 : ℕ}

/-- The saturated lattice `U ∩ ℤ^{d₁}`. -/
def lsat (U : Submodule ℚ (Fin d1 → ℚ)) : AddSubgroup (Fin d1 → ℤ) := {
  carrier := {φ | (fun j => (φ j : ℚ)) ∈ U}, add_mem' {a b} ha hb := by

    have := U.add_mem ha hb
    simpa [Pi.add_def] using this
  zero_mem' := by
    show (fun j => (((0 : Fin d1 → ℤ) j : ℤ) : ℚ)) ∈ U
    rw [show (fun j => (((0 : Fin d1 → ℤ) j : ℤ) : ℚ)) = 0 from by funext j; simp]
    exact U.zero_mem
  neg_mem' {a} ha := by
    have := U.neg_mem ha
    simpa [Pi.neg_def] using this }

theorem chr_eq_units (y : Fin d1 → Kˣ) (φ : Fin d1 → ℤ) :
    chr y φ = ((∏ j, y j ^ φ j : Kˣ) : K) := by
  rw [chr, Units.coe_prod]
  simp [Units.val_zpow_eq_zpow_val]

theorem chr_eq_one_iff (y : Fin d1 → Kˣ) (φ : Fin d1 → ℤ) :
    chr y φ = 1 ↔ ∏ j, y j ^ φ j = 1 := by
  rw [chr_eq_units, Units.val_eq_one]

theorem mem_prodSet_lsat_iff (h0 : Submodule K (Fin d0 → K)) (U : Submodule ℚ (Fin d1 → ℚ))
    (g : GPt K d0 d1) : g ∈ prodSet h0 (lsat U) ↔ g.1 ∈ h0 ∧ g.2 ∈ TU K U := by
  simp only [prodSet, Set.mem_setOf_eq]
  refine and_congr Iff.rfl ⟨fun h φ hφ => (chr_eq_one_iff _ _).mp (h φ hφ),
    fun h φ hφ => (chr_eq_one_iff _ _).mpr (h φ hφ)⟩

/-- Polynomials in `X, Y` as polynomials in `X, Y, Z`. -/
noncomputable def liftP : MvPolynomial (Var d0 d1) K →ₐ[K] MvPolynomial (V3 d0 d1) K :=
  rename (Sum.elim Sum.inl fun j => Sum.inr (Sum.inl j))

theorem liftP_injective_map :
    Function.Injective (Sum.elim Sum.inl fun j => Sum.inr (Sum.inl j) : Var d0 d1 → V3 d0 d1) := by
  rintro (a | a) (b | b) h <;> simp_all

theorem eval_liftP (g : GPt K d0 d1) (P : MvPolynomial (Var d0 d1) K) :
    eval (pt g) (liftP P) = eval g.coords P := by
  rw [liftP, eval_rename]
  apply congrArg (fun f => eval f P)
  funext v
  rcases v with k | j <;> rfl

theorem liftP_mem_FLE {P : MvPolynomial (Var d0 d1) K} {N0 N1 : ℕ} (h : BidegLE P N0 N1) :
    liftP P ∈ FLE K blk ![N0, N1] := by
  classical
  rw [FLE, mem_restrictSupport_iff, liftP, support_rename_of_injective liftP_injective_map]
  intro m' hm' i
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hm'
  obtain ⟨m, hm, rfl⟩ := hm'
  obtain ⟨h0, h1⟩ := h m hm
  have hv : ∀ v : Var d0 d1, Finsupp.mapDomain (Sum.elim Sum.inl fun j => Sum.inr (Sum.inl j)) m
      ((Sum.elim Sum.inl fun j => Sum.inr (Sum.inl j)) v) = m v :=
    fun v => Finsupp.mapDomain_apply_of_injective liftP_injective_map m v
  have hz : ∀ j : Fin d1, Finsupp.mapDomain (Sum.elim Sum.inl fun j => Sum.inr (Sum.inl j)) m
      (Sum.inr (Sum.inr j) : V3 d0 d1) = 0 := by
    intro j
    apply Finsupp.mapDomain_notin_range
    rintro ⟨v, hv⟩
    rcases v with k | k <;> simp at hv
  unfold bdeg
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  fin_cases i
  · simp only [blk, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.isValue, if_true,
      Matrix.cons_val_zero, one_ne_zero, if_false, Finset.sum_const_zero, add_zero]
    calc ∑ k, Finsupp.mapDomain _ m (Sum.inl k) = ∑ k, m (Sum.inl k) :=
          Finset.sum_congr rfl fun k _ => hv (Sum.inl k)
      _ ≤ N0 := h0
  · simp only [blk, Sum.elim_inl, Sum.elim_inr, Fin.mk_one, Fin.isValue, zero_ne_one, if_false,
      Finset.sum_const_zero, zero_add, if_true, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc (∑ j, Finsupp.mapDomain _ m (Sum.inr (Sum.inl j))) +
          ∑ j, Finsupp.mapDomain _ m (Sum.inr (Sum.inr j))
        = ∑ j, m (Sum.inr j) + 0 := by
          congr 1
          · exact Finset.sum_congr rfl fun j _ => hv (Sum.inr j)
          · exact Finset.sum_eq_zero fun j _ => hz j
      _ ≤ N1 := by simpa using h1

theorem smul_D (D0 D1 t : ℕ) : t • (![D0, D1] : Fin 2 → ℕ) = ![t * D0, t * D1] := by
  funext i; fin_cases i <;> simp

/-- **Lower bound** for `hfun I(h₀ × T_U)`. -/
theorem hfun_prodSet_ge (h0 : Submodule K (Fin d0 → K)) (U : Submodule ℚ (Fin d1 → ℚ))
    (D0 D1 t : ℕ) :
    (t * D0 / finrank K h0 + 1) ^ finrank K h0 *
        (t * D1 / (d1 - finrank ℚ U) + 1) ^ (d1 - finrank ℚ U) ≤
      hfun blk ![D0, D1] K (vanish (prodSet h0 (lsat U))) t := by
  classical
  obtain ⟨ι, _, P, hcard, hdeg, hind⟩ := exists_indep_restr h0 U (t * D0) (t * D1)
  rw [hfun_vanish_eq, ← hcard]
  set G0 := prodSet h0 (lsat U)
  set R := (FLE K blk (t • ![D0, D1])).map (restrE G0)
  letI := finiteDimensional_FLE K (blk (d0 := d0) (d1 := d1)) (t • ![D0, D1])
  have hmem : ∀ i, restrE G0 (liftP (P i)) ∈ R := fun i =>
    ⟨liftP (P i), by rw [smul_D]; exact liftP_mem_FLE (hdeg i), rfl⟩
  let f : ι → R := fun i => ⟨restrE G0 (liftP (P i)), hmem i⟩
  have hf : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ i, c i • restr h0 U (P i) = 0 := by
      funext g
      have := congrArg (fun x : R => (x : GPt K d0 d1 → K) g.1) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, f] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, restr]
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hg : g.1 ∈ G0 := (mem_prodSet_lsat_iff h0 U g.1).mpr g.2
      rw [restrE_apply, if_pos hg, eval_liftP]
    exact (Fintype.linearIndependent_iff.mp hind) c hc'
  exact hf.fintype_card_le_finrank

/-! ### Upper bound for `hfun I(h₀ × T_U)` -/

/-- Linear coordinates on a subspace. -/
theorem exists_coords (V : Submodule K (Fin d0 → K)) :
    ∃ L : (Fin d0 → K) →ₗ[K] (Fin (finrank K V) → K),
      ∀ x ∈ V, x = ∑ i, L x i • ((Module.finBasis K V i : V) : Fin d0 → K) := by
  classical
  let bV := Module.finBasis K V
  have hLex : ∀ i, ∃ Li : (Fin d0 → K) →ₗ[K] K, Li.comp V.subtype = bV.coord i :=
    fun i => LinearMap.exists_extend _
  choose Li hLi using hLex
  refine ⟨LinearMap.pi Li, fun x hx => ?_⟩
  have h1 : (⟨x, hx⟩ : V) = ∑ i, bV.repr ⟨x, hx⟩ i • bV i := (bV.sum_repr _).symm
  have h2 := congrArg Subtype.val h1
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
  convert h2 using 3 with i
  have := congrArg (fun f => f ⟨x, hx⟩) (hLi i)
  simpa using this

/-- Integer ’rational coordinates’ modulo `U`: a map `ℤ^{d₁} → ℤ^{r}` (`r = d₁ − dim U`) whose fibres
are the classes modulo `lsat U`, bounded linearly by `Σ |mⱼ|`. -/
theorem exists_wv (U : Submodule ℚ (Fin d1 → ℚ)) :
    ∃ (wv : (Fin d1 → ℤ) → Fin (d1 - finrank ℚ U) → ℤ) (M : ℕ),
      (∀ m m', wv m = wv m' → m - m' ∈ lsat U) ∧
      (∀ m k, |wv m k| ≤ M * ∑ j, |m j|) := by
  classical
  set r := d1 - finrank ℚ U
  have hr : finrank ℚ ((Fin d1 → ℚ) ⧸ U) = r := by
    have := Submodule.finrank_quotient_add_finrank U
    simp only [Module.finrank_fin_fun] at this
    omega
  let bq := (Module.finBasis ℚ ((Fin d1 → ℚ) ⧸ U)).reindex (finCongr hr)
  let q : (Fin d1 → ℚ) →ₗ[ℚ] (Fin r → ℚ) := bq.equivFun.toLinearMap ∘ₗ U.mkQ
  have hq : ∀ v, q v = 0 → v ∈ U := by
    intro v hv
    have : U.mkQ v = 0 := by
      apply bq.equivFun.injective
      simpa [q] using hv
    simpa using this
  let qe : Fin d1 → Fin r → ℚ := fun i => q (Pi.single i 1)
  let δ : ℕ := ∏ i, ∏ k, (qe i k).den
  have hδ : (δ : ℚ) ≠ 0 := by
    simp only [δ, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun k _ => by
      exact_mod_cast (qe i k).den_nz
  have hden : ∀ i k, (qe i k).den ∣ δ := fun i k =>
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ k, (qe i k).den) (Finset.mem_univ i))
  let W : Fin d1 → Fin r → ℤ := fun i k => (qe i k).num * ((δ / (qe i k).den : ℕ) : ℤ)
  have hW : ∀ i k, (W i k : ℚ) = δ * qe i k := by
    intro i k
    simp only [W, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div (hden i k) (by exact_mod_cast (qe i k).den_nz)]
    nth_rewrite 3 [← Rat.num_div_den (qe i k)]
    field_simp
  let wv : (Fin d1 → ℤ) → Fin r → ℤ := fun m k => ∑ i, m i * W i k
  have hwv : ∀ m k, (wv m k : ℚ) = δ * q (fun j => (m j : ℚ)) k := by
    intro m k
    have hm : (fun j => (m j : ℚ)) = ∑ i, (m i : ℚ) • Pi.single i (1 : ℚ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hm, map_sum, Finset.sum_apply, Finset.mul_sum]
    push_cast [wv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hW]
    simp only [qe]; ring
  refine ⟨wv, ∑ i, ∑ k, (W i k).natAbs, fun m m' h => ?_, fun m k => ?_⟩
  · apply hq
    funext k
    have h1 := hwv m k
    have h2 := hwv m' k
    rw [h] at h1
    have : q (fun j => (m j : ℚ)) k = q (fun j => (m' j : ℚ)) k := by
      have := h1.symm.trans h2
      exact mul_left_cancel₀ hδ this
    rw [show (fun j => (((m - m') j : ℤ) : ℚ)) = (fun j => (m j : ℚ)) - fun j => (m' j : ℚ) by
      funext j; simp, map_sub, Pi.sub_apply, this, sub_self]
    rfl
  · simp only [wv]
    calc |∑ i, m i * W i k| ≤ ∑ i, |m i * W i k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |m i| * |W i k| := by simp [abs_mul]
      _ ≤ ∑ i, |m i| * ((∑ i, ∑ k, (W i k).natAbs : ℕ) : ℤ) := by
          gcongr with i
          rw [Int.abs_eq_natAbs]
          exact_mod_cast (Finset.single_le_sum (f := fun k => (W i k).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans
            (Finset.single_le_sum (f := fun i => ∑ k, (W i k).natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      _ = _ := by rw [← Finset.sum_mul, mul_comm]

theorem totalDegree_prod_le' {σ' : Type*} {ι' : Type*} (s : Finset ι') (f : ι' → MvPolynomial σ' K) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact (totalDegree_mul _ _).trans (add_le_add le_rfl ih)

theorem eval_monomial_pt (g : GPt K d0 d1) (e : V3 d0 d1 →₀ ℕ) (c : K) :
    eval (pt g) (monomial e c) = c * ((∏ k, g.1 k ^ e (Sum.inl k)) *
      chr g.2 (fun j => (e (Sum.inr (Sum.inl j)) : ℤ) - e (Sum.inr (Sum.inr j)))) := by
  rw [eval_monomial, ← prod_pt]
  congr 1
  exact Finsupp.prod_fintype e (fun i k => pt g i ^ k) (fun _ => pow_zero _)

/-- **Upper bound** for `hfun I(h₀ × T_U)`. -/
theorem hfun_prodSet_le (h0 : Submodule K (Fin d0 → K)) (U : Submodule ℚ (Fin d1 → ℚ))
    (D0 D1 : ℕ) : ∃ M : ℕ, ∀ t, hfun blk ![D0, D1] K (vanish (prodSet h0 (lsat U))) t ≤
      (t * D0 + 1) ^ finrank K h0 * (2 * M * (t * D1) + 1) ^ (d1 - finrank ℚ U) := by
  classical
  obtain ⟨L, hL⟩ := exists_coords h0
  obtain ⟨wv, M, hwv1, hwv2⟩ := exists_wv U
  refine ⟨M, fun t => ?_⟩
  set N0 := t * D0
  set N1 := t * D1
  set G0 := prodSet h0 (lsat U)
  let bV := Module.finBasis K h0
  let pick : (Fin (d1 - finrank ℚ U) → ℤ) → (Fin d1 → ℤ) :=
    fun w => if hw : ∃ m, wv m = w then hw.choose else 0
  have hpick : ∀ m, m - pick (wv m) ∈ lsat U := by
    intro m
    have hex : ∃ m', wv m' = wv m := ⟨m, rfl⟩
    have : wv (pick (wv m)) = wv m := by simp only [pick, dif_pos hex]; exact hex.choose_spec
    exact hwv1 m _ this.symm
  let Φ : (Fin (finrank K h0) → Fin (N0 + 1)) × (Fin (d1 - finrank ℚ U) → Fin (2 * M * N1 + 1)) →
      (GPt K d0 d1 → K) :=
    fun bw g => if g ∈ G0 then (∏ i, L g.1 i ^ (bw.1 i : ℕ)) *
      chr g.2 (pick fun k => (bw.2 k : ℤ) - (M * N1 : ℕ)) else 0
  have hspan : (FLE K blk (t • ![D0, D1])).map (restrE G0) ≤ Submodule.span K (Set.range Φ) := by
    rintro _ ⟨P, hP, rfl⟩
    rw [P.as_sum, map_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    have heS : e ∈ S blk (t • ![D0, D1]) := by
      have hP' : P ∈ FLE K blk (t • ![D0, D1]) := hP
      rw [FLE, mem_restrictSupport_iff] at hP'; exact hP' he
    rw [smul_D] at heS
    -- the data of the monomial
    set α : Fin d0 → ℕ := fun k => e (Sum.inl k)
    set m : Fin d1 → ℤ := fun j => (e (Sum.inr (Sum.inl j)) : ℤ) - e (Sum.inr (Sum.inr j))
    have hα : ∑ k, α k ≤ N0 := by
      have := heS 0
      unfold bdeg at this
      rw [Fintype.sum_sum_type] at this
      simpa [blk] using this
    have hm : ∑ j, |m j| ≤ N1 := by
      have := heS 1
      unfold bdeg at this
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
      simp only [blk, Sum.elim_inl, Sum.elim_inr, Fin.isValue, zero_ne_one, if_false,
        Finset.sum_const_zero, zero_add, if_true, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      have hb : ∀ j, |m j| ≤ (e (Sum.inr (Sum.inl j)) : ℤ) + e (Sum.inr (Sum.inr j)) := fun j => by
        simp only [m]; rw [abs_le]; constructor <;> omega
      calc ∑ j, |m j| ≤ ∑ j, ((e (Sum.inr (Sum.inl j)) : ℤ) + e (Sum.inr (Sum.inr j))) :=
            Finset.sum_le_sum fun j _ => hb j
        _ ≤ N1 := by rw [Finset.sum_add_distrib]; exact_mod_cast this
    -- the polynomial in the coordinates
    let Qα : MvPolynomial (Fin (finrank K h0)) K := ∏ k, (∑ i, C ((bV i : Fin d0 → K) k) * X i) ^ α k
    have hQdeg : Qα.totalDegree ≤ N0 := by
      refine (totalDegree_prod_le' _ _).trans ?_
      calc ∑ k, ((∑ i, C ((bV i : Fin d0 → K) k) * X i) ^ α k).totalDegree ≤ ∑ k, α k * 1 := by
            refine Finset.sum_le_sum fun k _ => (totalDegree_pow _ _).trans ?_
            apply Nat.mul_le_mul_left
            refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
            exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
        _ ≤ N0 := by simpa using hα
    have hQeval : ∀ x ∈ h0, eval (L x) Qα = ∏ k, x k ^ α k := by
      intro x hx
      simp only [Qα, map_prod, map_pow, map_sum, map_mul, eval_C, eval_X]
      refine Finset.prod_congr rfl fun k _ => ?_
      congr 1
      have e := congrFun (hL x hx).symm k
      rw [← e]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    -- the restricted monomial as a combination of `Φ`
    have hw : ∀ k, 0 ≤ wv m k + (M * N1 : ℕ) ∧ wv m k + (M * N1 : ℕ) ≤ 2 * (M : ℤ) * N1 := by
      intro k
      have h1 := hwv2 m k
      have h2 : (M : ℤ) * ∑ j, |m j| ≤ M * N1 := by gcongr
      rw [abs_le] at h1
      push_cast
      constructor <;> nlinarith
    let w' : Fin (d1 - finrank ℚ U) → Fin (2 * M * N1 + 1) := fun k =>
      ⟨(wv m k + (M * N1 : ℕ)).toNat, by
        have := hw k
        push_cast at this
        zify
        rw [Int.toNat_of_nonneg this.1]
        linarith [this.2]⟩
    have hw' : (fun k => ((w' k : ℕ) : ℤ) - (M * N1 : ℕ)) = wv m := by
      funext k
      simp only [w']
      rw [Int.toNat_of_nonneg (hw k).1]
      ring
    have hβ : ∀ β ∈ Qα.support, ∀ i, β i < N0 + 1 := fun β hβ i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i β).trans ((le_totalDegree hβ).trans hQdeg))
    have hrep : restrE G0 (monomial e (P.coeff e)) = ∑ β ∈ Qα.support.attach,
        (P.coeff e * Qα.coeff β.1) • Φ (fun i => ⟨β.1 i, hβ β.1 β.2 i⟩, w') := by
      funext g
      rw [restrE_apply, Finset.sum_apply]
      by_cases hg : g ∈ G0
      · rw [if_pos hg, eval_monomial_pt]
        simp only [Pi.smul_apply, smul_eq_mul, Φ, if_pos hg]
        have hx : g.1 ∈ h0 := hg.1
        have hchr : chr g.2 m = chr g.2 (pick (wv m)) := by
          apply chr_eq_of_sub_mem hg.2
          have := (lsat U).neg_mem (hpick m)
          simpa [neg_sub, sub_eq_neg_add] using this
        rw [hw', ← hchr, ← hQeval g.1 hx, eval_eq]
        rw [show (fun j => (e (Sum.inr (Sum.inl j)) : ℤ) - e (Sum.inr (Sum.inr j))) = m from rfl]
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_attach]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [show (∏ i ∈ β.1.support, L g.1 i ^ β.1 i) = ∏ i, L g.1 i ^ β.1 i from
          Finsupp.prod_fintype β.1 (fun i k => L g.1 i ^ k) (fun _ => pow_zero _)]
        ring
      · rw [if_neg hg]
        simp [Φ, hg]
    rw [hrep]
    exact Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  rw [hfun_vanish_eq]
  have : FiniteDimensional K (Submodule.span K (Set.range Φ)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range Φ)
  calc finrank K ((FLE K blk (t • ![D0, D1])).map (restrE G0))
      ≤ finrank K (Submodule.span K (Set.range Φ)) := Submodule.finrank_mono hspan
    _ ≤ Fintype.card ((Fin (finrank K h0) → Fin (N0 + 1)) ×
          (Fin (d1 - finrank ℚ U) → Fin (2 * M * N1 + 1))) :=
        finrank_range_le_card Φ
    _ = (N0 + 1) ^ finrank K h0 * (2 * M * N1 + 1) ^ (d1 - finrank ℚ U) := by
        simp [Fintype.card_prod, Fintype.card_fun]

/-! ### The base complete intersection `I_G = (Y_j Z_j − 1)` -/

/-- The generators `Y_j Z_j − 1`. -/
noncomputable def lG : List (MvPolynomial (V3 d0 d1) K) :=
  List.ofFn fun j : Fin d1 => X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j)) - 1

/-- The ideal `I_G` of `G` in `K[X, Y, Z]`. -/
noncomputable def IG : Ideal (MvPolynomial (V3 d0 d1) K) := Ideal.ofList (lG (K := K) (d0 := d0))

theorem lG_length : (lG (K := K) (d0 := d0) (d1 := d1)).length = d1 := by simp [lG]

theorem YZ_mem_IG (j : Fin d1) :
    X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j)) - 1 ∈ (IG : Ideal (MvPolynomial (V3 d0 d1) K)) :=
  Ideal.subset_span (by simp [lG])

omit [CharZero K] in
theorem pow_mul_pow_of_mul_eq_one {R : Type*} [CommRing R] {y z : R} (h : y * z = 1) (a b : ℕ) :
    y ^ a * z ^ b = if b ≤ a then y ^ (a - b) else z ^ (b - a) := by
  split_ifs with hab
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [show b + c - b = c by omega, pow_add, mul_comm (y ^ b), mul_assoc, ← mul_pow, h, one_pow,
      mul_one]
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp hab)
    rw [show a + c + 1 - a = c + 1 by omega, show a + c + 1 = a + (c + 1) by ring, pow_add,
      ← mul_assoc, ← mul_pow, h, one_pow, one_mul]

/-- **Upper bound** for `hfun I_G`: reduction modulo `Y_j Z_j ≡ 1`. -/
theorem hfun_IG_le (D0 D1 t : ℕ) :
    hfun blk ![D0, D1] K (IG (K := K) (d0 := d0) (d1 := d1)) t ≤
      (t * D0 + 1) ^ d0 * (2 * (t * D1) + 1) ^ d1 := by
  classical
  set N0 := t * D0
  set N1 := t * D1
  set F := FLE K (blk (d0 := d0) (d1 := d1)) (t • ![D0, D1])
  letI : FiniteDimensional K F := finiteDimensional_FLE K blk (t • ![D0, D1])
  let Ψ : (Fin d0 → Fin (N0 + 1)) × (Fin d1 → Fin (2 * N1 + 1)) → MvPolynomial (V3 d0 d1) K :=
    fun aw => (∏ k, X (Sum.inl k) ^ (aw.1 k : ℕ)) * monoChr fun j => (aw.2 j : ℤ) - N1
  let π := Ideal.Quotient.mk (IG (K := K) (d0 := d0) (d1 := d1))
  have hπ : ∀ j : Fin d1, π (X (Sum.inr (Sum.inl j))) * π (X (Sum.inr (Sum.inr j))) = 1 := by
    intro j
    rw [← map_mul, ← sub_eq_zero, ← map_one π, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (YZ_mem_IG j)
  have hcover : F ≤ Submodule.span K (Set.range Ψ) ⊔ ((IG (K := K) (d0 := d0) (d1 := d1)).restrictScalars K ⊓ F) := by
    intro P hP
    rw [P.as_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    have heS : e ∈ S blk (t • ![D0, D1]) := by
      have hP' : P ∈ FLE K blk (t • ![D0, D1]) := hP
      rw [FLE, mem_restrictSupport_iff] at hP'; exact hP' he
    rw [smul_D] at heS
    set α : Fin d0 → ℕ := fun k => e (Sum.inl k)
    set a : Fin d1 → ℕ := fun j => e (Sum.inr (Sum.inl j))
    set b : Fin d1 → ℕ := fun j => e (Sum.inr (Sum.inr j))
    have hα : ∑ k, α k ≤ N0 := by
      have := heS 0
      unfold bdeg at this
      rw [Fintype.sum_sum_type] at this
      simpa [blk] using this
    have hab : ∑ j, (a j + b j) ≤ N1 := by
      have := heS 1
      unfold bdeg at this
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
      simp only [blk, Sum.elim_inl, Sum.elim_inr, Fin.isValue, zero_ne_one, if_false,
        Finset.sum_const_zero, zero_add, if_true, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      rw [Finset.sum_add_distrib]; exact this
    have hαk : ∀ k, α k < N0 + 1 := fun k => Nat.lt_succ_of_le ((Finset.single_le_sum
      (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hα)
    have habj : ∀ j, a j + b j ≤ N1 := fun j => (Finset.single_le_sum
      (f := fun j => a j + b j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hab
    let w : Fin d1 → Fin (2 * N1 + 1) := fun j =>
      ⟨((a j : ℤ) - b j + N1).toNat, by have := habj j; omega⟩
    have hw : (fun j => ((w j : ℕ) : ℤ) - N1) = fun j => (a j : ℤ) - b j := by
      funext j; have := habj j; simp only [w]; omega
    set R := Ψ (fun k => ⟨α k, hαk k⟩, w)
    have hRF : R ∈ F := by
      simp only [R, Ψ, hw]
      have h1 : (∏ k, X (Sum.inl k) ^ α k : MvPolynomial (V3 d0 d1) K) ∈
          FLE K blk (∑ k, α k • (Pi.single 0 1 : Fin 2 → ℕ)) :=
        prod_mem_FLE _ _ _ fun k _ => pow_mem_FLE (translVar_mem (K := K) GPt.zero (Sum.inl k) |>
          fun h => by simpa [translVar, GPt.zero, blk] using h) _
      have h2 : monoChr (K := K) (d0 := d0) (fun j => (a j : ℤ) - b j) ∈
          FLE K blk (∑ j, (a j + b j) • (Pi.single 1 1 : Fin 2 → ℕ)) := by
        apply prod_mem_FLE
        intro j _
        have hY := pow_mem_FLE (translVar_mem (K := K) (d0 := d0) GPt.zero (Sum.inr (Sum.inl j)))
        have hZ := pow_mem_FLE (translVar_mem (K := K) (d0 := d0) GPt.zero (Sum.inr (Sum.inr j)))
        simp only [translVar, GPt.zero, blk, Sum.elim_inr, Sum.elim_inl, Pi.one_apply,
          Units.val_one, map_one, one_mul, inv_one] at hY hZ
        split_ifs with hj
        · refine FLE_mono K blk ?_ (hY ((a j : ℤ) - b j).toNat)
          intro i; fin_cases i <;> simp [Pi.single_apply] <;> omega
        · refine FLE_mono K blk ?_ (hZ (-((a j : ℤ) - b j)).toNat)
          intro i; fin_cases i <;> simp [Pi.single_apply] <;> omega
      have := mul_mem_FLE K h1 h2
      refine FLE_mono K blk ?_ this
      rw [smul_D]
      intro i
      fin_cases i
      · simp [Finset.sum_apply, Pi.single_apply]; exact hα
      · simp [Finset.sum_apply, Pi.single_apply]; exact hab
    have hR : R = (∏ k, X (Sum.inl k) ^ α k) * monoChr (fun j => (a j : ℤ) - b j) := by
      simp only [R, Ψ]; rw [hw]
    have hdiff : monomial e (1 : K) - R ∈ IG (K := K) (d0 := d0) (d1 := d1) := by
      rw [← Ideal.Quotient.eq, hR]
      simp only [monomial_eq, C_1, one_mul, map_mul, map_prod, map_pow, monoChr]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
      simp only [map_pow]
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [pow_mul_pow_of_mul_eq_one (hπ j), apply_ite (Ideal.Quotient.mk _)]
      simp only [map_pow]
      have ha : a j = e (Sum.inr (Sum.inl j)) := rfl
      have hb : b j = e (Sum.inr (Sum.inr j)) := rfl
      split_ifs with h1 h2 h2
      · congr 1; omega
      · exfalso; omega
      · exfalso; omega
      · congr 1; omega
    have hmono : monomial e (P.coeff e) = P.coeff e • R + P.coeff e • (monomial e 1 - R) := by
      rw [← smul_add, add_sub_cancel, smul_monomial, smul_eq_mul, mul_one]
    rw [hmono]
    apply Submodule.add_mem
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    · apply Submodule.mem_sup_right
      refine Submodule.smul_mem _ _ ⟨hdiff, ?_⟩
      apply Submodule.sub_mem _ _ hRF
      exact (monomial_mem_restrictSupport (R := K)).mpr (Or.inl (by rw [smul_D]; exact heS))
  have : FiniteDimensional K (Submodule.span K (Set.range Ψ)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range Ψ)
  have : FiniteDimensional K ↥((IG (K := K) (d0 := d0) (d1 := d1)).restrictScalars K ⊓ F) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have h1 := Submodule.finrank_mono hcover
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span K (Set.range Ψ))
    ((IG (K := K) (d0 := d0) (d1 := d1)).restrictScalars K ⊓ F)
  have h3 : finrank K (Submodule.span K (Set.range Ψ)) ≤ (N0 + 1) ^ d0 * (2 * N1 + 1) ^ d1 := by
    refine (finrank_range_le_card Ψ).trans (le_of_eq ?_)
    simp [Fintype.card_prod, Fintype.card_fun]
  have e : hfun blk ![D0, D1] K (IG (K := K) (d0 := d0) (d1 := d1)) t =
      finrank K F - finrank K ↥((IG (K := K) (d0 := d0) (d1 := d1)).restrictScalars K ⊓ F) := rfl
  rw [e]
  omega

end StrongSix.M2

end


/- Public source module StrongSix.M2.DimsData -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Dimensions and degrees of `h₀ × T_U` and of `I_G`

* `hasData_poly`: an integer polynomial `P ≠ 0` gives `t ↦ P(t)` the data `(deg P, lc P · (deg P)!)`.
* **`hdata_prodSet`**: `hdim I(h₀ × T_U) = dim h₀ + (d₁ − dim U)`, and
  `(h+r)! D₀^h D₁^r ≤ h^h r^r · deg I(h₀ × T_U)`.
* **`hdata_IG`**: `hdim I_G = d₀ + d₁` and `deg I_G ≤ (d₀+d₁)! D₀^{d₀} (2D₁)^{d₁}`.
* **`height_IG`**: `ht I_G = d₁`, so `I_G` is a complete intersection.
-/

open MvPolynomial Module Submodule StrongSix.Thm1

namespace StrongSix.M2

/-! ### Data of polynomial functions -/

theorem hasData_poly {P : Polynomial ℤ} (hP : P ≠ 0) :
    HasData (fun t : ℕ => P.eval (t : ℤ)) P.natDegree (P.leadingCoeff * P.natDegree.factorial) := by
  refine ⟨mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP) (by exact_mod_cast
    (Nat.factorial_pos _).ne'), Filter.Eventually.of_forall fun t => ?_⟩
  rw [iter_Δ_comp_cast (fun x => P.eval x), Polynomial.fwdDiff_iter_degree_eq_factorial]
  simp [mul_comm]

theorem HasData.smul {f : ℕ → ℤ} {a : ℕ} {c κ : ℤ} (h : HasData f a c) (hκ : κ ≠ 0) :
    HasData (fun t => κ * f t) a (κ * c) := by
  refine ⟨mul_ne_zero hκ h.1, ?_⟩
  have hlin : ∀ n (g : ℕ → ℤ), (Δ^[n] fun t => κ * g t) = fun t => κ * (Δ^[n] g) t := by
    intro n
    induction n with
    | zero => intro g; rfl
    | succ n ih =>
      intro g
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show Δ (fun t => κ * g t) = fun t => κ * Δ g t from by funext t; simp [fwdDiff]; ring, ih]
  rw [hlin]
  filter_upwards [h.2] with t ht
  rw [ht]

/-- `(a t + 1)^h (b t + 1)^r` as an integer polynomial. -/
noncomputable def linProd (a b h r : ℕ) : Polynomial ℤ :=
  (Polynomial.C (a : ℤ) * Polynomial.X + Polynomial.C 1) ^ h *
    (Polynomial.C (b : ℤ) * Polynomial.X + Polynomial.C 1) ^ r

theorem linProd_eval (a b h r t : ℕ) :
    (linProd a b h r).eval (t : ℤ) = (((a * t + 1) ^ h * (b * t + 1) ^ r : ℕ) : ℤ) := by
  simp [linProd]

theorem lin_data {c : ℕ} (hc : 1 ≤ c) :
    (Polynomial.C (c : ℤ) * Polynomial.X + Polynomial.C 1).natDegree = 1 ∧
      (Polynomial.C (c : ℤ) * Polynomial.X + Polynomial.C 1).leadingCoeff = (c : ℤ) ∧
      Polynomial.C (c : ℤ) * Polynomial.X + Polynomial.C 1 ≠ 0 := by
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have h1 := Polynomial.natDegree_linear (b := (1 : ℤ)) hc0
  refine ⟨h1, Polynomial.leadingCoeff_linear hc0, fun h0 => ?_⟩
  rw [h0, Polynomial.natDegree_zero] at h1
  omega

theorem linProd_ne_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h r : ℕ) : linProd a b h r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (lin_data ha).2.2) (pow_ne_zero _ (lin_data hb).2.2)

theorem linProd_data {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h r : ℕ) :
    (linProd a b h r).natDegree = h + r ∧ (linProd a b h r).leadingCoeff = (a : ℤ) ^ h * b ^ r := by
  obtain ⟨ha1, ha2, ha3⟩ := lin_data ha
  obtain ⟨hb1, hb2, hb3⟩ := lin_data hb
  unfold linProd
  constructor
  · rw [Polynomial.natDegree_mul (pow_ne_zero _ ha3) (pow_ne_zero _ hb3), Polynomial.natDegree_pow,
      Polynomial.natDegree_pow, ha1, hb1]
    ring
  · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_pow, ha2,
      hb2]

theorem pow_div_bound (x h : ℕ) : (x + 1) ^ h ≤ (h * (x / h + 1)) ^ h := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · simp
  · apply Nat.pow_le_pow_left
    have := Nat.div_add_mod x h
    have := Nat.mod_lt x hpos
    nlinarith

variable {K : Type*} [Field K] [CharZero K] {d0 d1 : ℕ}

theorem one_notMem_vanish {E : Set (GPt K d0 d1)} (hE : E.Nonempty) : vanish E ≠ ⊤ := by
  intro h
  obtain ⟨g, hg⟩ := hE
  have : (1 : MvPolynomial (V3 d0 d1) K) ∈ vanish E := h ▸ Submodule.mem_top
  simpa using this g hg

theorem zero_mem_prodSet (V : Submodule K (Fin d0 → K)) (Λ : AddSubgroup (Fin d1 → ℤ)) :
    GPt.zero ∈ prodSet V Λ := ⟨V.zero_mem, fun l _ => by simp [GPt.zero, chr]⟩

/-- **Dimension and degree of `h₀ × T_U`.** -/
theorem hdata_prodSet (h0 : Submodule K (Fin d0 → K)) (U : Submodule ℚ (Fin d1 → ℚ))
    {D0 D1 : ℕ} (hD0 : 1 ≤ D0) (hD1 : 1 ≤ D1) :
    (hdata blk ![D0, D1] K (vanish (prodSet h0 (lsat U)))).1 = finrank K h0 + (d1 - finrank ℚ U) ∧
    (((finrank K h0 + (d1 - finrank ℚ U)).factorial * D0 ^ finrank K h0 *
        D1 ^ (d1 - finrank ℚ U) : ℕ) : ℤ) ≤
      ((finrank K h0) ^ finrank K h0 * (d1 - finrank ℚ U) ^ (d1 - finrank ℚ U) : ℕ) *
        (hdata blk ![D0, D1] K (vanish (prodSet h0 (lsat U)))).2 := by
  set h := finrank K h0
  set r := d1 - finrank ℚ U
  set G0 := prodSet h0 (lsat U)
  have hne : vanish G0 ≠ ⊤ := one_notMem_vanish ⟨_, zero_mem_prodSet h0 (lsat U)⟩
  have hspec := hdata_spec blk ![D0, D1] K hne
  set a := (hdata blk ![D0, D1] K (vanish G0)).1
  set c := (hdata blk ![D0, D1] K (vanish G0)).2
  -- upper bound on the dimension
  obtain ⟨M, hM⟩ := hfun_prodSet_le h0 U D0 D1
  set B := D0 + 2 * M * D1
  have hup : a ≤ h + r := by
    apply hspec.dim_le (Filter.Eventually.of_forall fun _ => by positivity)
      (g := fun t : ℕ => ((B * t + 1 : ℕ) : ℤ) ^ (h + r))
    · refine Filter.Eventually.of_forall fun t => ?_
      have h1 := hM t
      have h2 : (t * D0 + 1) ^ h * (2 * M * (t * D1) + 1) ^ r ≤ (B * t + 1) ^ (h + r) := by
        rw [pow_add]
        have hB : B * t = D0 * t + 2 * M * D1 * t := by simp only [B]; ring
        apply Nat.mul_le_mul <;> apply Nat.pow_le_pow_left
        · rw [hB, mul_comm t D0]; omega
        · rw [hB, show 2 * M * (t * D1) = 2 * M * D1 * t by ring]; omega
      exact_mod_cast h1.trans h2
    · exact Filter.Eventually.of_forall fun t => by rw [iter_Δ_pow_zero]; rfl
  -- lower bound
  set κ : ℕ := h ^ h * r ^ r
  have hκ : (κ : ℤ) ≠ 0 := by
    have hpow : ∀ n : ℕ, 0 < n ^ n := fun n => by
      rcases Nat.eq_zero_or_pos n with h' | h'
      · rw [h']; simp
      · exact Nat.pow_pos h'
    have : 0 < κ := Nat.mul_pos (hpow h) (hpow r)
    exact_mod_cast this.ne'
  have hlow : ∀ t : ℕ, (linProd D0 D1 h r).eval (t : ℤ) ≤
      κ * (hfun blk ![D0, D1] K (vanish G0) t : ℤ) := by
    intro t
    rw [linProd_eval]
    have h1 := hfun_prodSet_ge h0 U D0 D1 t
    have h2 : (D0 * t + 1) ^ h * (D1 * t + 1) ^ r ≤
        κ * ((t * D0 / h + 1) ^ h * (t * D1 / r + 1) ^ r) := by
      have e1 := pow_div_bound (t * D0) h
      have e2 := pow_div_bound (t * D1) r
      rw [mul_pow] at e1 e2
      calc (D0 * t + 1) ^ h * (D1 * t + 1) ^ r = (t * D0 + 1) ^ h * (t * D1 + 1) ^ r := by ring
        _ ≤ (h ^ h * (t * D0 / h + 1) ^ h) * (r ^ r * (t * D1 / r + 1) ^ r) :=
          Nat.mul_le_mul e1 e2
        _ = κ * ((t * D0 / h + 1) ^ h * (t * D1 / r + 1) ^ r) := by ring
    exact_mod_cast h2.trans (Nat.mul_le_mul_left _ h1)
  obtain ⟨hdeg, hlc⟩ := linProd_data hD0 hD1 h r
  have hg := hasData_poly (linProd_ne_zero hD0 hD1 h r)
  rw [hdeg, hlc] at hg
  have hκf := hspec.smul hκ
  have hcmp := hg.compare hκf (Filter.Eventually.of_forall hlow)
    (Filter.Eventually.of_forall fun t => by rw [linProd_eval]; positivity)
  rcases hcmp with hlt | ⟨heq, hle⟩
  · omega
  · refine ⟨heq.symm, ?_⟩
    push_cast
    calc ((h + r).factorial : ℤ) * D0 ^ h * D1 ^ r = (D0 : ℤ) ^ h * D1 ^ r * (h + r).factorial := by
          ring
      _ ≤ κ * c := hle
      _ = _ := by push_cast [κ]; ring

end StrongSix.M2

end




end

/- Inlined local module QuantLogFixedOrbit. -/
section


/-! Orbit points for the additive–toric fixed-base interpolation argument. -/

namespace Erdos269Proof

open Finset StrongSix.Thm1

/-- The node indexed by `s`: an additive integer coordinate and the toric powers of `α`. -/
def quantLogOrbitPoint {n : ℕ} (α : Fin n → ℂˣ) (s : ℕ) : GPt ℂ 1 n :=
  (fun _ => (s : ℂ), fun i => α i ^ s)

theorem quantLogOrbitPoint_injective {n : ℕ} (α : Fin n → ℂˣ) :
    Function.Injective (quantLogOrbitPoint α) := by
  intro s t h
  exact Nat.cast_inj.mp (congrArg (fun g : GPt ℂ 1 n => g.1 0) h)

theorem quantLogOrbitPoint_zero {n : ℕ} (α : Fin n → ℂˣ) :
    quantLogOrbitPoint α 0 = GPt.zero := by
  simp [quantLogOrbitPoint, GPt.zero, Pi.zero_def, Pi.one_def]

/-- The first `S + 1` points of the orbit. -/
noncomputable def quantLogOrbit {n : ℕ} (α : Fin n → ℂˣ) (S : ℕ) : Finset (GPt ℂ 1 n) :=
  (range (S + 1)).map ⟨quantLogOrbitPoint α, quantLogOrbitPoint_injective α⟩

theorem mem_quantLogOrbit_iff {n : ℕ} (α : Fin n → ℂˣ) (S : ℕ) (g : GPt ℂ 1 n) :
    g ∈ quantLogOrbit α S ↔ ∃ s ≤ S, quantLogOrbitPoint α s = g := by
  simp only [quantLogOrbit, mem_map, mem_range, Nat.lt_succ_iff, Function.Embedding.coeFn_mk]

theorem quantLogOrbit_card {n : ℕ} (α : Fin n → ℂˣ) (S : ℕ) :
    (quantLogOrbit α S).card = S + 1 := by
  rw [quantLogOrbit, card_map, card_range]

theorem zero_mem_quantLogOrbit {n : ℕ} (α : Fin n → ℂˣ) (S : ℕ) :
    GPt.zero ∈ quantLogOrbit α S :=
  (mem_quantLogOrbit_iff _ _ _).mpr ⟨0, Nat.zero_le _, quantLogOrbitPoint_zero _⟩

theorem quantLogOrbit_gsum {n j S : ℕ} (α : Fin n → ℂˣ) (σ : Fin j → GPt ℂ 1 n)
    (hσ : ∀ i, σ i ∈ quantLogOrbit α S) :
    ∃ s ≤ j * S, quantLogOrbitPoint α s = gsum σ := by
  choose k hk hEq using fun i => (mem_quantLogOrbit_iff α S (σ i)).mp (hσ i)
  refine ⟨∑ i, k i, ?_, ?_⟩
  · simpa using (sum_le_sum fun i (_ : i ∈ univ) => hk i)
  · have e : σ = fun i => quantLogOrbitPoint α (k i) := funext fun i => (hEq i).symm
    rw [e]
    apply Prod.ext <;> funext i
    · simp [quantLogOrbitPoint, gsum]
    · simp [quantLogOrbitPoint, gsum, Finset.prod_pow_eq_pow_sum]

theorem nonzero_integral_character_of_ne_bot {n : ℕ} (U : Submodule ℚ (Fin n → ℚ))
    (hU : U ≠ ⊥) : ∃ x : Fin n → ℤ, x ≠ 0 ∧ (fun i => (x i : ℚ)) ∈ U := by
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) u
  choose x hx using hD
  have hd : ((D : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp D.property)
  have heq : (fun i => (x i : ℚ)) = ((D : ℤ) : ℚ) • u := funext hx
  refine ⟨x, ?_, by rw [heq]; exact U.smul_mem _ hu⟩
  intro hx0
  have hleft : (fun i => (x i : ℚ)) = 0 := by simp [hx0, Pi.zero_def]
  rw [hleft] at heq
  exact hne ((smul_eq_zero.mp heq.symm).resolve_left hd)

theorem quantLogOrbitPoint_eq_of_equivMod {n : ℕ} (α : Fin n → ℂˣ)
    (hα : ∀ x : Fin n → ℤ, (∏ i, α i ^ x i) = 1 → x = 0)
    (h0 : Submodule ℂ (Fin 1 → ℂ)) (U : Submodule ℚ (Fin n → ℚ))
    (hproper : h0 ≠ ⊤ ∨ U ≠ ⊥) {s t : ℕ}
    (hequiv : EquivMod h0 U (quantLogOrbitPoint α s) (quantLogOrbitPoint α t)) : s = t := by
  rcases hproper with h0' | hU
  · have hbot : h0 = ⊥ := by
      apply (Submodule.finrank_eq_zero).mp
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h0')
      rw [finrank_top, Module.finrank_fin_fun] at hlt
      omega
    have h := hequiv.1
    rw [hbot, Submodule.mem_bot] at h
    exact Nat.cast_inj.mp (sub_eq_zero.mp (congrFun h 0))
  · obtain ⟨x, hx, hxU⟩ := nonzero_integral_character_of_ne_bot U hU
    have heq := hequiv.2 x hxU
    have hp : ∏ i, α i ^ (((s : ℤ) - t) * x i) = 1 := by
      convert heq using 1
      apply prod_congr rfl
      intro i _
      simp only [quantLogOrbitPoint, zpow_mul, zpow_sub, zpow_natCast, div_eq_mul_inv]
    have hz := hα (fun i => ((s : ℤ) - t) * x i) hp
    by_contra hst
    have hst' : (s : ℤ) - t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hst)
    apply hx
    funext i
    exact (mul_eq_zero.mp (congrFun hz i)).resolve_left hst'

theorem quantLogOrbit_distinct_mod_proper {n : ℕ} (α : Fin n → ℂˣ)
    (hα : ∀ x : Fin n → ℤ, (∏ i, α i ^ x i) = 1 → x = 0)
    (h0 : Submodule ℂ (Fin 1 → ℂ)) (U : Submodule ℚ (Fin n → ℚ))
    (hproper : h0 ≠ ⊤ ∨ U ≠ ⊥) {S : ℕ} :
    ∀ g ∈ quantLogOrbit α S, ∀ g' ∈ quantLogOrbit α S, EquivMod h0 U g g' → g = g' := by
  intro g hg g' hg' hEq
  obtain ⟨s, _, rfl⟩ := (mem_quantLogOrbit_iff _ _ _).mp hg
  obtain ⟨t, _, rfl⟩ := (mem_quantLogOrbit_iff _ _ _).mp hg'
  exact congrArg (quantLogOrbitPoint α) (quantLogOrbitPoint_eq_of_equivMod α hα h0 U hproper hEq)



end Erdos269Proof

end

/- Inlined local module QuantLogFixedLie. -/
section


/-! Lie codimensions for the fixed-base interpolation argument. -/

namespace Erdos269Proof

open Finset Matrix Module StrongSix.Thm1

private noncomputable def rationalCharacterPairing {n : ℕ} (v : Fin n → ℂ) :
    (Fin n → ℚ) →ₗ[ℚ] ℂ where
  toFun φ := ∑ j, (φ j : ℂ) * v j
  map_add' x y := by simp [add_mul, sum_add_distrib]
  map_smul' c x := by simp [Algebra.smul_def, Rat.cast_mul, Finset.mul_sum, mul_assoc]

private theorem mem_torusLie_iff_le_characterPairing_ker {n : ℕ}
    (U : Submodule ℚ (Fin n → ℚ)) (v : Fin n → ℂ) :
    v ∈ torusLie ℂ U ↔ U ≤ (rationalCharacterPairing v).ker := Iff.rfl

theorem quantLogTorusLie_sup {n : ℕ} (U V : Submodule ℚ (Fin n → ℚ)) :
    torusLie ℂ (U ⊔ V) = torusLie ℂ U ⊓ torusLie ℂ V := by
  ext v
  rw [Submodule.mem_inf, mem_torusLie_iff_le_characterPairing_ker,
    mem_torusLie_iff_le_characterPairing_ker, mem_torusLie_iff_le_characterPairing_ker, sup_le_iff]

theorem quantLogTorusLie_finrank {n : ℕ} (U : Submodule ℚ (Fin n → ℚ)) :
    finrank ℂ (torusLie ℂ U) + finrank ℚ U = n := by
  classical
  let r := finrank ℚ U
  let b := Module.finBasis ℚ U
  let M : Matrix (Fin r) (Fin n) ℚ := fun i j => (b i : Fin n → ℚ) j
  have hb : LinearIndependent ℚ M.row := b.linearIndependent.map' U.subtype U.ker_subtype
  have hr : M.rank = r := by simpa using hb.rank_matrix
  have hsp : Submodule.span ℚ (Set.range M.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin]
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hr
  obtain ⟨κ, f, hf, hspan, hli⟩ := exists_linearIndependent' ℚ M.col
  let : Fintype κ := Fintype.ofInjective f hf
  have hcard := finrank_span_eq_card hli
  rw [hspan, hsp, finrank_top, Module.finrank_fin_fun] at hcard
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard.symm).symm
  let p : Fin r → Fin n := f ∘ e
  let P : Matrix (Fin r) (Fin r) ℚ := M.submatrix id p
  have hP : LinearIndependent ℚ P.col := hli.comp e e.injective
  have hdet : P.det ≠ 0 := (P.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_cols_iff_isUnit.mp hP)).ne_zero
  let M' := M.map (Rat.castHom ℂ)
  let P' := M'.submatrix id p
  have hdet' : P'.det ≠ 0 := by
    change ((Rat.castHom ℂ).mapMatrix P).det ≠ 0
    rw [← RingHom.map_det]
    exact Rat.cast_ne_zero.mpr hdet
  have hPrank := P'.rank_of_isUnit (P'.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet'))
  have hrank : M'.rank = r := le_antisymm (by simpa using M'.rank_le_card_height)
    (by
      have hle : P'.rank ≤ M'.rank := M'.rank_submatrix_le id p
      rw [hPrank, Fintype.card_fin] at hle
      exact hle)
  have hker : M'.mulVecLin.ker = torusLie ℂ U := by
    ext v
    rw [mem_torusLie_iff_le_characterPairing_ker, LinearMap.mem_ker]
    constructor
    · intro hv
      have hbasis : ∀ i, (b i : Fin n → ℚ) ∈ (rationalCharacterPairing v).ker := by
        intro i
        exact congrFun hv i
      rw [← Submodule.map_subtype_top U, ← b.span_eq, Submodule.map_span]
      exact Submodule.span_le.mpr (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hbasis i)
    · intro h
      funext i
      exact h (b i).property
  have hdim := M'.mulVecLin.finrank_range_add_finrank_ker
  change M'.rank + finrank ℂ M'.mulVecLin.ker = finrank ℂ (Fin n → ℂ) at hdim
  rw [hrank, hker, Module.finrank_fin_fun] at hdim
  omega

/-- The full additive line times the toric tangent hyperplane of `a`. -/
noncomputable def quantLogLie {n : ℕ} (a : Fin n → ℚ) : Submodule ℂ (LieG ℂ 1 n) :=
  (⊤ : Submodule ℂ (Fin 1 → ℂ)).prod (torusLie ℂ (Submodule.span ℚ {a}))

theorem quantLogLie_toric_condition {n : ℕ} (a : Fin n → ℚ) (w : LieG ℂ 1 n) :
    w ∈ quantLogLie a ↔ ∑ i, (a i : ℂ) * w.2 i = 0 := by
  change (w.1 ∈ (⊤ : Submodule ℂ (Fin 1 → ℂ)) ∧ w.2 ∈ torusLie ℂ (Submodule.span ℚ {a})) ↔ _
  simp only [Submodule.mem_top, true_and, mem_torusLie_iff_le_characterPairing_ker,
    Submodule.span_le, Set.singleton_subset_iff]
  rfl

theorem quantLogLie_finrank {n : ℕ} (a : Fin n → ℚ) (ha : a ≠ 0) :
    finrank ℂ (quantLogLie a) = n := by
  have hdim := quantLogTorusLie_finrank (Submodule.span ℚ {a})
  rw [finrank_span_singleton ha] at hdim
  change finrank ℂ ((⊤ : Submodule ℂ (Fin 1 → ℂ)).prod (torusLie ℂ (Submodule.span ℚ {a}))) = n
  rw [((⊤ : Submodule ℂ (Fin 1 → ℂ)).prodEquiv _).finrank_eq,
    Module.finrank_prod, finrank_top, Module.finrank_fin_fun]
  omega

theorem quantLogLie_inf_bot_additive_finrank {n : ℕ} (a : Fin n → ℚ)
    (U : Submodule ℚ (Fin n → ℚ)) :
    finrank ℂ ↥(quantLogLie a ⊓ (⊥ : Submodule ℂ (Fin 1 → ℂ)).prod (torusLie ℂ U)) +
      finrank ℚ ↥(Submodule.span ℚ {a} ⊔ U) = n := by
  rw [quantLogLie, Submodule.prod_inf_prod, top_inf_eq, ← quantLogTorusLie_sup,
    ((⊥ : Submodule ℂ (Fin 1 → ℂ)).prodEquiv _).finrank_eq,
    Module.finrank_prod, finrank_bot, zero_add]
  exact quantLogTorusLie_finrank _

theorem quantLogLie_codim_outside {n : ℕ} (a : Fin n → ℚ) (U : Submodule ℚ (Fin n → ℚ))
    (ha : a ∉ U) :
    finrank ℂ (quantLogLie a) -
      finrank ℂ ↥(quantLogLie a ⊓ (⊥ : Submodule ℂ (Fin 1 → ℂ)).prod (torusLie ℂ U)) =
      finrank ℚ U + 1 := by
  have h0 : a ≠ 0 := fun h => ha (h ▸ U.zero_mem)
  have hdisj : Disjoint (Submodule.span ℚ {a}) U := (Submodule.disjoint_span_singleton_of_notMem ha).symm
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℚ {a}) U
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton h0] at hsup
  have hdim := quantLogLie_inf_bot_additive_finrank a U
  rw [quantLogLie_finrank a h0]
  omega

theorem quantLogLie_codim_full_characters {n : ℕ} (a : Fin n → ℚ) (ha : a ≠ 0) :
    finrank ℂ (quantLogLie a) -
      finrank ℂ ↥(quantLogLie a ⊓ (⊥ : Submodule ℂ (Fin 1 → ℂ)).prod (torusLie ℂ ⊤)) = n := by
  have hdim := quantLogLie_inf_bot_additive_finrank a (⊤ : Submodule ℚ (Fin n → ℚ))
  rw [sup_top_eq, finrank_top, Module.finrank_fin_fun] at hdim
  rw [quantLogLie_finrank a ha]
  omega



end Erdos269Proof

end
