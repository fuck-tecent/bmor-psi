import Conjectures.Erdos.P269.Part08
noncomputable section
/- Inlined local module continuation. -/
section
/- Public source module StrongSix.M2.Component -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Components without component theory (Roy §8.4.1, first half)

Everything is phrased with prime ideals and the bridge `hdim + ht = card σ`.

* `hdim_radical`, `exists_prime_hdim`, **`mem_minimalPrimes_of_hdim`**: a prime `p ⊇ L` with
  `hdim p = hdim L` is a minimal prime of `L` (strictness of `hdim` along primes).
* `vanish_zeros_eq` (Nullstellensatz on `G`, `K` algebraically closed): `I(Z(L)) = √L` for `I_G ≤ L`.
* `hdim_vanish_cosets`: a finite union of translates of `E` has the Hilbert dimension of `E`.
* **`component`** (Roy §8.4.1): let `L = I_G + (gens)`, and `p ⊇ L` prime with `hdim p = hdim L`,
  `V = Z(p)`. Then `G_V = {h : hV ⊆ V}` is an algebraic subgroup, and the zero set of
  `{P ∘ τ_v : P ∈ gens, v ∈ V}` is covered by finitely many cosets of `G_V`.
-/

open MvPolynomial Module Submodule StrongSix.Thm1

namespace StrongSix.M2

/-! ### Height and Hilbert dimension -/

section Generic

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (β : σ → ι) (D : ι → ℕ)

theorem height_eq_sub (hD : ∀ i, 1 ≤ D i) {L : Ideal (MvPolynomial σ K)} (hL : L ≠ ⊤) :
    (hdata β D K L).1 ≤ Fintype.card σ ∧
      L.height = ((Fintype.card σ - (hdata β D K L).1 : ℕ) : ℕ∞) := by
  have h := hdim_add_height_eq β D hD hL
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hL)
  rw [← hn] at h
  have h' : (hdata β D K L).1 + n = Fintype.card σ := by exact_mod_cast h
  refine ⟨by omega, ?_⟩
  rw [← hn]
  exact_mod_cast (by omega : n = Fintype.card σ - (hdata β D K L).1)

theorem hdim_le_of_height_le (hD : ∀ i, 1 ≤ D i) {L L' : Ideal (MvPolynomial σ K)} (hL : L ≠ ⊤)
    (hL' : L' ≠ ⊤) (h : L.height ≤ L'.height) : (hdata β D K L').1 ≤ (hdata β D K L).1 := by
  obtain ⟨h1, e1⟩ := height_eq_sub β D hD hL
  obtain ⟨h2, e2⟩ := height_eq_sub β D hD hL'
  rw [e1, e2] at h
  have := Nat.cast_le.mp h
  omega

theorem hdim_radical (hD : ∀ i, 1 ≤ D i) {L : Ideal (MvPolynomial σ K)} (hL : L ≠ ⊤) :
    (hdata β D K L.radical).1 = (hdata β D K L).1 := by
  have hr : L.radical ≠ ⊤ := fun h => hL (Ideal.radical_eq_top.mp h)
  have : L.radical.height = L.height := by
    rw [Ideal.height_eq_inf_minimalPrimes, Ideal.height_eq_inf_minimalPrimes L,
      Ideal.radical_minimalPrimes]
  exact le_antisymm (hdim_le_of_height_le β D hD hL hr this.ge)
    (hdim_le_of_height_le β D hD hr hL this.le)

theorem exists_prime_hdim (hD : ∀ i, 1 ≤ D i) {L : Ideal (MvPolynomial σ K)} (hL : L ≠ ⊤) :
    ∃ p : Ideal (MvPolynomial σ K), p.IsPrime ∧ L ≤ p ∧ (hdata β D K p).1 = (hdata β D K L).1 := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hL)
  obtain ⟨p, hp, hLp, hpn⟩ := Ideal.exists_isPrime_height_eq hn.symm
  exact ⟨p, hp, hLp, le_antisymm (hdim_le_of_height_le β D hD hL hp.ne_top (by rw [hpn, hn]))
    (hdim_le_of_height_le β D hD hp.ne_top hL (by rw [hpn, hn]))⟩

/-- **A prime over `L` with the Hilbert dimension of `L` is minimal over `L`.** -/
theorem mem_minimalPrimes_of_hdim (hD : ∀ i, 1 ≤ D i) {L p : Ideal (MvPolynomial σ K)}
    [hp : p.IsPrime] (hLp : L ≤ p) (h : (hdata β D K p).1 = (hdata β D K L).1) :
    p ∈ L.minimalPrimes := by
  have hL : L ≠ ⊤ := ne_top_of_le_ne_top hp.ne_top hLp
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hLp
  have hqprime : q.IsPrime := hq.1.1
  have hqh : L.height ≤ q.height := by
    rw [Ideal.height_eq_inf_minimalPrimes L]; exact iInf₂_le q hq
  have h1 := hdim_le_of_height_le β D hD hL hqprime.ne_top hqh
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · exact hq
  · have := hdim_lt_of_lt β D K hD (q := q) (q' := p) hp.ne_top hlt
    omega

theorem hdata_congr {J J' : Ideal (MvPolynomial σ K)} (hJ : J ≠ ⊤) (hJ' : J' ≠ ⊤)
    (h : ∀ t, hfun β D K J t = hfun β D K J' t) : hdata β D K J = hdata β D K J' := by
  refine (hdata_eq β D K hJ' ?_).symm
  have := hdata_spec β D K hJ
  simp only [h] at this
  exact this

end Generic

variable {K : Type*} [Field K] [CharZero K] {d0 d1 : ℕ}



/-! ### The Nullstellensatz on `G` -/

omit [CharZero K] in
theorem gmul_comm (g h : GPt K d0 d1) : gmul g h = gmul h g := by
  simp only [gmul, add_comm, mul_comm]

theorem IG_le_vanish' (E : Set (GPt K d0 d1)) : (IG : Ideal (MvPolynomial (V3 d0 d1) K)) ≤ vanish E :=
  IG_le_vanish.trans fun _ hP g _ => hP g (Set.mem_univ g)

theorem exists_pt_of_mem_zeroLocus {L : Ideal (MvPolynomial (V3 d0 d1) K)} (hL : IG ≤ L) {x : V3 d0 d1 → K}
    (hx : x ∈ zeroLocus K L) : ∃ g : GPt K d0 d1, pt g = x := by
  have hyz : ∀ j, x (Sum.inr (Sum.inl j)) * x (Sum.inr (Sum.inr j)) = 1 := by
    intro j
    have := hx _ (hL (YZ_mem_IG j))
    simpa [sub_eq_zero] using this
  refine ⟨(fun k => x (Sum.inl k), fun j => Units.mkOfMulEqOne _ _ (hyz j)), ?_⟩
  funext v
  rcases v with k | j | j
  · rfl
  · rfl
  · simpa [pt] using inv_eq_of_mul_eq_one_right (hyz j)

/-- **Hilbert's Nullstellensatz on `G`.** -/
theorem vanish_zeros_eq [IsAlgClosed K] {L : Ideal (MvPolynomial (V3 d0 d1) K)} (hL : IG ≤ L) :
    vanish (zeros (L : Set (MvPolynomial (V3 d0 d1) K))) = L.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
  ext P
  constructor
  · intro hP x hx
    obtain ⟨g, rfl⟩ := exists_pt_of_mem_zeroLocus hL hx
    exact hP g fun Q hQ => hx Q hQ
  · intro hP g hg
    exact hP (pt g) (fun Q hQ => hg Q hQ)

theorem vanish_zeros_prime [IsAlgClosed K] {p : Ideal (MvPolynomial (V3 d0 d1) K)} [hp : p.IsPrime] (h : IG ≤ p) :
    vanish (zeros (p : Set (MvPolynomial (V3 d0 d1) K))) = p := by
  rw [vanish_zeros_eq h, hp.radical]

omit [CharZero K] in
theorem vanish_empty : vanish (∅ : Set (GPt K d0 d1)) = ⊤ :=
  eq_top_iff.mpr fun _ _ _ hg => absurd hg (Set.notMem_empty _)

theorem zeros_nonempty [IsAlgClosed K] {L : Ideal (MvPolynomial (V3 d0 d1) K)} (hL : IG ≤ L) (hne : L ≠ ⊤) :
    (zeros (L : Set (MvPolynomial (V3 d0 d1) K))).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have := vanish_zeros_eq hL
  rw [h, vanish_empty] at this
  exact hne (Ideal.radical_eq_top.mp this.symm)

/-! ### Finite unions of translates -/

variable (D : Fin 2 → ℕ)

theorem hfun_vanish_biUnion_le (E : Set (GPt K d0 d1)) (R : Finset (GPt K d0 d1)) (t : ℕ) :
    hfun blk D K (vanish (⋃ a ∈ R, gtransl a E)) t ≤ R.card * hfun blk D K (vanish E) t := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.card_empty,
      zero_mul, vanish_empty]
    unfold hfun
    rw [inf_eq_right.mpr (fun x _ => by simp), Nat.sub_self]
  | insert a R ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    calc hfun blk D K (vanish (gtransl a E ∪ ⋃ x ∈ R, gtransl x E)) t
        ≤ hfun blk D K (vanish (gtransl a E)) t + hfun blk D K (vanish (⋃ x ∈ R, gtransl x E)) t :=
          hfun_union_le D _ _ t
      _ ≤ hfun blk D K (vanish E) t + R.card * hfun blk D K (vanish E) t := by
          rw [hfun_vanish_transl]; omega
      _ = (R.card + 1) * hfun blk D K (vanish E) t := by ring

/-- A nonempty finite union of translates of `E` has the Hilbert dimension of `E`. -/
theorem hdim_vanish_cosets (E : Set (GPt K d0 d1)) (hE : E.Nonempty) (R : Finset (GPt K d0 d1))
    (hR : R.Nonempty) :
    (hdata blk D K (vanish (⋃ a ∈ R, gtransl a E))).1 = (hdata blk D K (vanish E)).1 := by
  obtain ⟨a, ha⟩ := hR
  obtain ⟨e, he⟩ := hE
  have hUne : vanish (⋃ a ∈ R, gtransl a E) ≠ ⊤ := one_notMem_vanish
    ⟨gmul a e, Set.mem_biUnion ha ⟨e, he, rfl⟩⟩
  have hEne : vanish E ≠ ⊤ := one_notMem_vanish ⟨e, he⟩
  have hf := hdata_spec blk D K hEne
  have hg := hdata_spec blk D K hUne
  -- lower bound: `I(⋃) ⊆ I(aE)`
  have hlow : ∀ t, hfun blk D K (vanish E) t ≤ hfun blk D K (vanish (⋃ a ∈ R, gtransl a E)) t := by
    intro t
    rw [← hfun_vanish_transl D a E t]
    exact hfun_mono blk D K (J := vanish (⋃ a ∈ R, gtransl a E)) (J' := vanish (gtransl a E))
      (fun P hP g hg => hP g (Set.mem_biUnion ha hg)) t
  have hcard : (R.card : ℤ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨a, ha⟩).ne'
  have hfs := hf.smul hcard
  have c1 := hf.compare hg (Filter.Eventually.of_forall fun t => by exact_mod_cast hlow t)
    (Filter.Eventually.of_forall fun _ => by positivity)
  have c2 := hg.compare hfs (Filter.Eventually.of_forall fun t => by
      exact_mod_cast hfun_vanish_biUnion_le D E R t)
    (Filter.Eventually.of_forall fun _ => by positivity)
  omega

/-! ### Roy's component argument -/

/-- The stabilizer `{h : hV ⊆ V}`. -/
def stabG (V : Set (GPt K d0 d1)) : Set (GPt K d0 d1) := {h | ∀ v ∈ V, gmul h v ∈ V}

theorem ginv_gmul_cancel (a g : GPt K d0 d1) : gmul (ginv a) (gmul a g) = g := by
  rw [← gmul_assoc, gmul_ginv, gzero_gmul]

theorem gmul_ginv_cancel (a g : GPt K d0 d1) : gmul a (gmul (ginv a) g) = g := by
  rw [← gmul_assoc, gmul_ginv', gzero_gmul]

theorem mem_vanish_gtransl_iff {h : GPt K d0 d1} {V : Set (GPt K d0 d1)} {P : (MvPolynomial (V3 d0 d1) K)} :
    P ∈ vanish (gtransl h V) ↔ transl h P ∈ vanish V := transl_mem_vanish.symm

section Comp

variable [IsAlgClosed K] {p : Ideal (MvPolynomial (V3 d0 d1) K)} [hp : p.IsPrime] (hIGp : IG (K := K) (d0 := d0) (d1 := d1) ≤ p)
include hIGp

theorem vanish_gtransl_isPrime (h : GPt K d0 d1) :
    (vanish (gtransl h (zeros (p : Set (MvPolynomial (V3 d0 d1) K))))).IsPrime := by
  have e : vanish (gtransl h (zeros (p : Set (MvPolynomial (V3 d0 d1) K)))) = Ideal.comap (transl h : (MvPolynomial (V3 d0 d1) K) →+* (MvPolynomial (V3 d0 d1) K)) p := by
    ext P
    rw [mem_vanish_gtransl_iff, vanish_zeros_prime hIGp]
    rfl
  rw [e]; exact Ideal.comap_isPrime _ _

omit [IsAlgClosed K] hp hIGp in
/-- Translates of `Z(p)` are closed. -/
theorem zeros_vanish_gtransl (h : GPt K d0 d1) :
    zeros (vanish (gtransl h (zeros (p : Set (MvPolynomial (V3 d0 d1) K)))) : Set (MvPolynomial (V3 d0 d1) K)) = gtransl h (zeros (p : Set (MvPolynomial (V3 d0 d1) K))) := by
  apply le_antisymm
  · intro g hg
    refine ⟨gmul (ginv h) g, fun Q hQ => ?_, gmul_ginv_cancel h g⟩
    have hmem : transl (ginv h) Q ∈ vanish (gtransl h (zeros (p : Set (MvPolynomial (V3 d0 d1) K)))) := by
      rintro _ ⟨v, hv, rfl⟩
      rw [eval_transl, ginv_gmul_cancel]
      exact hv Q hQ
    have := hg _ hmem
    rwa [eval_transl] at this
  · intro g hg P hP
    exact hP g hg

theorem hdim_vanish_gtransl (h : GPt K d0 d1) :
    (hdata blk D K (vanish (gtransl h (zeros (p : Set (MvPolynomial (V3 d0 d1) K)))))).1 = (hdata blk D K p).1 := by
  have hne : (zeros (p : Set (MvPolynomial (V3 d0 d1) K))).Nonempty := zeros_nonempty hIGp hp.ne_top
  obtain ⟨v, hv⟩ := hne
  have h1 : vanish (gtransl h (zeros (p : Set (MvPolynomial (V3 d0 d1) K)))) ≠ ⊤ := one_notMem_vanish ⟨gmul h v, v, hv, rfl⟩
  have h2 : vanish (zeros (p : Set (MvPolynomial (V3 d0 d1) K))) ≠ ⊤ := one_notMem_vanish ⟨v, hv⟩
  rw [hdata_congr blk D h1 h2 (fun t => hfun_vanish_transl D h _ t), vanish_zeros_prime hIGp]

/-- If `hV ⊆ V` then `hV = V`. -/
theorem gtransl_eq_of_subset (hD : ∀ i, 1 ≤ D i) {h : GPt K d0 d1}
    (hsub : gtransl h (zeros (p : Set (MvPolynomial (V3 d0 d1) K))) ⊆ zeros (p : Set (MvPolynomial (V3 d0 d1) K))) :
    gtransl h (zeros (p : Set (MvPolynomial (V3 d0 d1) K))) = zeros (p : Set (MvPolynomial (V3 d0 d1) K)) := by
  haveI := vanish_gtransl_isPrime hIGp h
  have hle : p ≤ vanish (gtransl h (zeros (p : Set (MvPolynomial (V3 d0 d1) K)))) := fun P hP g hg => hsub hg P hP
  have heq : p = vanish (gtransl h (zeros (p : Set (MvPolynomial (V3 d0 d1) K)))) := by
    rcases eq_or_lt_of_le hle with e | hlt
    · exact e
    · have := hdim_lt_of_lt blk D K hD (q := p) (Ideal.IsPrime.ne_top inferInstance) hlt
      rw [hdim_vanish_gtransl D hIGp h] at this
      omega
  rw [← zeros_vanish_gtransl h, ← heq]

theorem stabG_isSubgroup (hD : ∀ i, 1 ≤ D i) : IsSubgroupG (stabG (zeros (p : Set (MvPolynomial (V3 d0 d1) K)))) where
  one_mem v hv := by rwa [gzero_gmul]
  mul_mem g hg h hh v hv := by rw [gmul_assoc]; exact hg _ (hh v hv)
  inv_mem g hg v hv := by
    have heq := gtransl_eq_of_subset D hIGp hD (h := g) (by rintro _ ⟨u, hu, rfl⟩; exact hg u hu)
    rw [← heq] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rwa [ginv_gmul_cancel]

omit [IsAlgClosed K] hp hIGp in
theorem stabG_eq_zeros :
    stabG (zeros (p : Set (MvPolynomial (V3 d0 d1) K))) =
      zeros {Q | ∃ v ∈ zeros (p : Set (MvPolynomial (V3 d0 d1) K)), ∃ P ∈ p, Q = transl v P} := by
  ext h
  constructor
  · rintro hh _ ⟨v, hv, P, hP, rfl⟩
    rw [eval_transl, gmul_comm]
    exact hh v hv P hP
  · intro hh v hv P hP
    have := hh _ ⟨v, hv, P, hP, rfl⟩
    rwa [eval_transl, gmul_comm] at this

/-- **Roy's component step.** -/
theorem component (hD : ∀ i, 1 ≤ D i) {L : Ideal (MvPolynomial (V3 d0 d1) K)} (gens : Set (MvPolynomial (V3 d0 d1) K)) (hLg : L = IG ⊔ Ideal.span gens)
    (hLp : L ≤ p) (hdim : (hdata blk D K p).1 = (hdata blk D K L).1) :
    ∃ R : Finset (GPt K d0 d1), (∀ a ∈ R, ∀ v ∈ zeros (p : Set (MvPolynomial (V3 d0 d1) K)), ∀ P ∈ gens,
        eval (pt (gmul a v)) P = 0) ∧
      zeros {Q | ∃ P ∈ gens, ∃ v ∈ zeros (p : Set (MvPolynomial (V3 d0 d1) K)), Q = transl v P} ⊆
        ⋃ a ∈ R, gtransl a (stabG (zeros (p : Set (MvPolynomial (V3 d0 d1) K)))) := by
  classical
  set V := zeros (p : Set (MvPolynomial (V3 d0 d1) K))
  set Z := zeros {Q | ∃ P ∈ gens, ∃ v ∈ V, Q = transl v P}
  -- `I(hV)` is a minimal prime of `L` for `h ∈ Z`
  have hmin : ∀ h ∈ Z, vanish (gtransl h V) ∈ L.minimalPrimes := by
    intro h hh
    haveI := vanish_gtransl_isPrime hIGp h
    refine mem_minimalPrimes_of_hdim blk D hD ?_ ?_
    · rw [hLg]
      refine sup_le (IG_le_vanish' _) (Ideal.span_le.mpr fun P hP => ?_)
      rintro _ ⟨v, hv, rfl⟩
      have := hh _ ⟨P, hP, v, hv, rfl⟩
      rwa [eval_transl, gmul_comm] at this
    · rw [hdim_vanish_gtransl D hIGp h, hdim]
  have hfinM : L.minimalPrimes.Finite := L.finite_minimalPrimes_of_isNoetherianRing
  let φ : GPt K d0 d1 → Ideal (MvPolynomial (V3 d0 d1) K) := fun h => vanish (gtransl h V)
  have hfin : (φ '' Z).Finite := hfinM.subset (by rintro _ ⟨h, hh, rfl⟩; exact hmin h hh)
  have hrep : ∀ q ∈ φ '' Z, ∃ a ∈ Z, φ a = q := fun q hq => hq
  choose! rep hrepZ hrepφ using hrep
  refine ⟨hfin.toFinset.image rep, fun a ha v hv P hP => ?_, fun h hh => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
    have hZ := hrepZ q ((Set.Finite.mem_toFinset _).mp hq)
    have := hZ _ ⟨P, hP, v, hv, rfl⟩
    rwa [eval_transl, gmul_comm] at this
  · have hq : φ h ∈ φ '' Z := ⟨h, hh, rfl⟩
    set a := rep (φ h)
    have haZ : a ∈ Z := hrepZ _ hq
    have haφ : φ a = φ h := hrepφ _ hq
    have hV : gtransl a V = gtransl h V := by
      rw [← zeros_vanish_gtransl a, ← zeros_vanish_gtransl h]
      exact congrArg (fun J : Ideal (MvPolynomial (V3 d0 d1) K) => zeros (J : Set (MvPolynomial (V3 d0 d1) K))) haφ
    simp only [Set.mem_iUnion]
    refine ⟨a, Finset.mem_image.mpr ⟨φ h, (Set.Finite.mem_toFinset _).mpr hq, rfl⟩,
      gmul (ginv a) h, fun v hv => ?_, gmul_ginv_cancel a h⟩
    have : gmul h v ∈ gtransl a V := hV ▸ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, hu'⟩ := this
    rw [gmul_assoc, ← hu', ginv_gmul_cancel]
    exact hu

/-- If the stabilizer is all of `G`, then `L ⊆ I(G)`. -/
theorem le_vanish_univ_of_stabG {L : Ideal (MvPolynomial (V3 d0 d1) K)} (hLp : L ≤ p)
    (h : stabG (zeros (p : Set (MvPolynomial (V3 d0 d1) K))) = Set.univ) : L ≤ vanish Set.univ := by
  obtain ⟨v0, hv0⟩ := zeros_nonempty hIGp hp.ne_top
  have hV : zeros (p : Set (MvPolynomial (V3 d0 d1) K)) = Set.univ := by
    refine Set.eq_univ_of_forall fun g => ?_
    have hmem : gmul g (ginv v0) ∈ stabG (zeros (p : Set (MvPolynomial (V3 d0 d1) K))) := h ▸ Set.mem_univ _
    have := hmem v0 hv0
    rwa [gmul_assoc, gmul_ginv, gmul_comm, gzero_gmul] at this
  rw [← hV, vanish_zeros_prime hIGp]
  exact hLp

end Comp

end StrongSix.M2

end


/- Public source module StrongSix.M2.Torus -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The torus is irreducible

* `eq_zero_of_eval_coords`: a polynomial in `K[X, Y]` vanishing on `K^{d₀} × (K^×)^{d₁}` is zero
  (`K` infinite).
* `ψ : K[X, Y, Z] → K[X, Y][1/∏Y]`, `Z_j ↦ Y_j⁻¹`. Evaluation at `g ∈ G` factors through `ψ`
  (`ev_comp_ψ`), and `I(G) = ker ψ` (`vanish_univ_eq_ker`).
* **`vanish_univ_isPrime`**: `I(G)` is prime, because `K[X, Y][1/∏Y]` is a domain.
-/

open MvPolynomial Module Submodule StrongSix.Thm1

namespace StrongSix.M2

variable {K : Type*} [Field K] [CharZero K] {d0 d1 : ℕ}




/-- `∏ Y_j ∈ K[X, Y]`. -/
noncomputable def yprod : MvPolynomial (Var d0 d1) K := ∏ j, X (Sum.inr j)

omit [CharZero K] in
theorem eval_yprod (g : GPt K d0 d1) : eval g.coords (yprod : (MvPolynomial (Var d0 d1) K)) = ∏ j, ((g.2 j : Kˣ) : K) := by
  simp [yprod, GPt.coords]

omit [CharZero K] in
theorem yprod_ne_zero : (yprod : (MvPolynomial (Var d0 d1) K)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => X_ne_zero _

/-- **Zariski density of the torus.** -/
theorem eq_zero_of_eval_coords {a : (MvPolynomial (Var d0 d1) K)} (h : ∀ g : GPt K d0 d1, eval g.coords a = 0) : a = 0 := by
  have : a * yprod = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_zero]
    by_cases hx : ∀ j, x (Sum.inr j) ≠ 0
    · let g : GPt K d0 d1 := (fun k => x (Sum.inl k), fun j => Units.mk0 _ (hx j))
      have hgx : g.coords = x := by funext v; rcases v with k | j <;> rfl
      rw [← hgx, h g, zero_mul]
    · push Not at hx
      obtain ⟨j, hj⟩ := hx
      have : eval x (yprod : (MvPolynomial (Var d0 d1) K)) = 0 := by
        simp only [yprod, map_prod, eval_X]
        exact Finset.prod_eq_zero (Finset.mem_univ j) hj
      rw [this, mul_zero]
  exact (mul_eq_zero.mp this).resolve_right yprod_ne_zero

theorem exists_coords_ne_zero {a : (MvPolynomial (Var d0 d1) K)} (ha : a ≠ 0) : ∃ g : GPt K d0 d1, eval g.coords a ≠ 0 := by
  by_contra h; push Not at h; exact ha (eq_zero_of_eval_coords h)

/-! ### The Laurent model -/



/-- `Z_j ↦ Y_j⁻¹ = (∏_{k ≠ j} Y_k) / ∏ Y`. -/
noncomputable def ψv : V3 d0 d1 → Localization.Away (yprod : MvPolynomial (Var d0 d1) K) :=
  Sum.elim (fun k => algebraMap (MvPolynomial (Var d0 d1) K) (Localization.Away (yprod : MvPolynomial (Var d0 d1) K)) (X (Sum.inl k)))
    (Sum.elim (fun j => algebraMap (MvPolynomial (Var d0 d1) K) (Localization.Away (yprod : MvPolynomial (Var d0 d1) K)) (X (Sum.inr j)))
      (fun j => algebraMap (MvPolynomial (Var d0 d1) K) (Localization.Away (yprod : MvPolynomial (Var d0 d1) K)) (∏ k ∈ Finset.univ.erase j, X (Sum.inr k)) *
        IsLocalization.Away.invSelf (yprod : (MvPolynomial (Var d0 d1) K))))

/-- `ψ : K[X, Y, Z] → K[X, Y][1/∏Y]`. -/
noncomputable def ψ : (MvPolynomial (V3 d0 d1) K) →+* Localization.Away (yprod : MvPolynomial (Var d0 d1) K) :=
  eval₂Hom ((algebraMap (MvPolynomial (Var d0 d1) K) (Localization.Away (yprod : MvPolynomial (Var d0 d1) K))).comp C) ψv

omit [CharZero K] in
theorem isUnit_eval_yprod (g : GPt K d0 d1) : IsUnit (eval g.coords (yprod : (MvPolynomial (Var d0 d1) K))) := by
  rw [eval_yprod]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun j _ => (g.2 j).ne_zero)

/-- Evaluation at `g`, extended to the localization. -/
noncomputable def ev (g : GPt K d0 d1) : Localization.Away (yprod : MvPolynomial (Var d0 d1) K) →+* K :=
  IsLocalization.Away.lift (yprod : (MvPolynomial (Var d0 d1) K)) (isUnit_eval_yprod g)

omit [CharZero K] in
theorem ev_algebraMap (g : GPt K d0 d1) (a : (MvPolynomial (Var d0 d1) K)) : ev g (algebraMap (MvPolynomial (Var d0 d1) K) (Localization.Away (yprod : MvPolynomial (Var d0 d1) K)) a) = eval g.coords a :=
  IsLocalization.Away.lift_eq _ _ _

omit [CharZero K] in
theorem ev_invSelf (g : GPt K d0 d1) :
    ev g (IsLocalization.Away.invSelf (yprod : (MvPolynomial (Var d0 d1) K))) = (∏ j, ((g.2 j : Kˣ) : K))⁻¹ := by
  have h := congrArg (ev g) (IsLocalization.Away.mul_invSelf (S := (Localization.Away (yprod : MvPolynomial (Var d0 d1) K))) (yprod : (MvPolynomial (Var d0 d1) K)))
  rw [map_mul, ev_algebraMap, map_one, eval_yprod] at h
  exact eq_inv_of_mul_eq_one_right h

omit [CharZero K] in
theorem ev_comp_ψ (g : GPt K d0 d1) : (ev g).comp ψ = eval (pt g) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [ψ, ev_algebraMap]
  · intro v
    rcases v with k | j | j
    · simp [ψ, ψv, ev_algebraMap, pt, GPt.coords]
    · simp [ψ, ψv, ev_algebraMap, pt, GPt.coords]
    · simp only [ψ, ψv, RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, eval₂_X,
        Sum.elim_inr, map_mul, ev_algebraMap, ev_invSelf, map_prod, eval_X, eval_X, pt]
      simp only [GPt.coords, Sum.elim_inr, Units.val_inv_eq_inv_val]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun k _ => (g.2 k).ne_zero), one_mul]

theorem vanish_univ_eq_ker : vanish (Set.univ : Set (GPt K d0 d1)) = RingHom.ker ψ := by
  ext F
  constructor
  · intro hF
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (yprod : (MvPolynomial (Var d0 d1) K))) (ψ F)
    have ha : a = 0 := eq_zero_of_eval_coords fun g => by
      have := congrArg (ev g) hs
      simp only [map_mul, ev_algebraMap] at this
      rw [← RingHom.comp_apply (ev g) ψ, ev_comp_ψ, hF g (Set.mem_univ _), zero_mul] at this
      exact this.symm
    simp only [ha, map_zero] at hs
    have hu : IsUnit (algebraMap (MvPolynomial (Var d0 d1) K) (Localization.Away (yprod : MvPolynomial (Var d0 d1) K)) s) := IsLocalization.map_units (Localization.Away (yprod : MvPolynomial (Var d0 d1) K)) s
    exact RingHom.mem_ker.mpr (hu.mul_left_eq_zero.mp hs)
  · intro hF g _
    rw [← ev_comp_ψ g, RingHom.comp_apply, RingHom.mem_ker.mp hF, map_zero]

/-- **`I(G)` is prime.** -/
theorem vanish_univ_isPrime : (vanish (Set.univ : Set (GPt K d0 d1))).IsPrime := by
  rw [vanish_univ_eq_ker]
  haveI : IsDomain (Localization.Away (yprod : MvPolynomial (Var d0 d1) K)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors yprod_ne_zero)
  exact RingHom.ker_isPrime ψ

end StrongSix.M2

end


/- Public source module StrongSix.M2.Chain -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Roy's chain of ideals (Roy §8.4.1)

* `DwL l Q`: the derivations `D_w` along a list `l` (first element applied first).
* `VO W n J`: the ideal of `x` with `D_l x ∈ J` for every list `l ⊆ W` with `|l| ≤ n` (’vanishing to
  order `> n` along `W` modulo `J`’). It is an ideal by Leibniz (`VO_mul`), so Roy's vanishing claim
  can be checked on generators.
* `sig S r = Σ[r]`, `gensR`, `Lr r = I_G + (τ_σ D_l P : σ ∈ Σ[r], |l| ≤ rS₀)`: an increasing chain.
* `hdim_L0_lt`: `hdim L₀ < d₀ + d₁`, since `I(G)` is prime (`vanish_univ_isPrime`).
* **`exists_flat`** (pigeonhole): some `r < d₀ + d₁` has `hdim L_r = hdim L_{r+1}`.
-/

open MvPolynomial Module Submodule StrongSix.Thm1

namespace StrongSix.M2

variable {K : Type*} [Field K] [CharZero K] {d0 d1 : ℕ}



/-! ### Iterated invariant derivations -/

/-- `D_{w_r} ⋯ D_{w_1} Q` for `l = [w₁, …, w_r]`. -/
noncomputable def DwL (l : List (LieG K d0 d1)) (Q : (MvPolynomial (V3 d0 d1) K)) : (MvPolynomial (V3 d0 d1) K) := l.foldl (fun Q w => Dw w Q) Q

theorem DwL_nil (Q : (MvPolynomial (V3 d0 d1) K)) : DwL [] Q = Q := rfl

theorem DwL_cons (w : LieG K d0 d1) (l : List (LieG K d0 d1)) (Q : (MvPolynomial (V3 d0 d1) K)) :
    DwL (w :: l) Q = DwL l (Dw w Q) := rfl

theorem DwL_append (l l' : List (LieG K d0 d1)) (Q : (MvPolynomial (V3 d0 d1) K)) : DwL (l ++ l') Q = DwL l' (DwL l Q) :=
  List.foldl_append ..

theorem DwL_add (l : List (LieG K d0 d1)) (Q Q' : (MvPolynomial (V3 d0 d1) K)) : DwL l (Q + Q') = DwL l Q + DwL l Q' := by
  induction l generalizing Q Q' with
  | nil => rfl
  | cons w l ih => rw [DwL_cons, DwL_cons, DwL_cons, map_add, ih]

theorem DwL_zero (l : List (LieG K d0 d1)) : DwL l (0 : (MvPolynomial (V3 d0 d1) K)) = 0 := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [DwL_cons, map_zero, ih]

theorem DwL_transl (l : List (LieG K d0 d1)) (g : GPt K d0 d1) (Q : (MvPolynomial (V3 d0 d1) K)) :
    DwL l (transl g Q) = transl g (DwL l Q) := by
  induction l generalizing Q with
  | nil => rfl
  | cons w l ih => rw [DwL_cons, DwL_cons, Dw_transl, ih]

theorem DwL_IG (l : List (LieG K d0 d1)) {Q : (MvPolynomial (V3 d0 d1) K)} (hQ : Q ∈ (IG : Ideal (MvPolynomial (V3 d0 d1) K))) : DwL l Q ∈ (IG : Ideal (MvPolynomial (V3 d0 d1) K)) := by
  induction l generalizing Q with
  | nil => exact hQ
  | cons w l ih => exact ih (Dw_IG w hQ)

theorem DwL_mem_FLE (l : List (LieG K d0 d1)) {D : Fin 2 → ℕ} {Q : (MvPolynomial (V3 d0 d1) K)} (hQ : Q ∈ FLE K blk D) :
    DwL l Q ∈ FLE K blk D := by
  induction l generalizing Q with
  | nil => exact hQ
  | cons w l ih => exact ih (Dw_mem_FLE w hQ)

theorem DL_eq_DwL {ℓ : ℕ} (w : Fin ℓ → LieG K d0 d1) (l : List (Fin ℓ)) (x : (MvPolynomial (V3 d0 d1) K)) :
    DL (fun i => Dw (w i)) l x = DwL (l.map w) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [DL_cons, ih, List.map_cons, DwL_cons]

/-! ### Vanishing to order `> n` -/

theorem VO_mul (W : Submodule K (LieG K d0 d1)) (J : Ideal (MvPolynomial (V3 d0 d1) K)) :
    ∀ (n : ℕ) (a x : (MvPolynomial (V3 d0 d1) K)), (∀ l : List (LieG K d0 d1), (∀ w ∈ l, w ∈ W) → l.length ≤ n → DwL l x ∈ J) →
      ∀ l : List (LieG K d0 d1), (∀ w ∈ l, w ∈ W) → l.length ≤ n → DwL l (a * x) ∈ J := by
  intro n
  induction n with
  | zero =>
    intro a x hx l _ hl
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)]
    exact J.mul_mem_left a (hx [] (by simp) le_rfl)
  | succ n ih =>
    intro a x hx l hlW hl
    cases l with
    | nil => exact J.mul_mem_left a (hx [] (by simp) (Nat.zero_le _))
    | cons w l =>
      have hw : w ∈ W := hlW w List.mem_cons_self
      have hlW' : ∀ w ∈ l, w ∈ W := fun v hv => hlW v (List.mem_cons_of_mem _ hv)
      have hl' : l.length ≤ n := by simpa using hl
      rw [DwL_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul, DwL_add]
      refine J.add_mem (ih a (Dw w x) (fun l' hl'W hl'n => ?_) l hlW' hl')
        (by rw [mul_comm]; exact ih (Dw w a) x (fun l' hl'W hl'n => hx l' hl'W (by omega)) l hlW' hl')
      rw [← DwL_cons]
      exact hx _ (fun v hv => (List.mem_cons.mp hv).elim (· ▸ hw) (hl'W v))
        (by simp only [List.length_cons]; omega)

/-- Elements vanishing to order `> n` along `W` modulo `J`. -/
def VO (W : Submodule K (LieG K d0 d1)) (n : ℕ) (J : Ideal (MvPolynomial (V3 d0 d1) K)) : Ideal (MvPolynomial (V3 d0 d1) K) := {
  carrier := {x | ∀ l : List (LieG K d0 d1), (∀ w ∈ l, w ∈ W) → l.length ≤ n → DwL l x ∈ J}, add_mem' hx hy l hlW hl := by rw [DwL_add]; exact J.add_mem (hx l hlW hl) (hy l hlW hl)

  zero_mem' l _ _ := by rw [DwL_zero]; exact J.zero_mem
  smul_mem' a x hx := VO_mul W J n a x hx }

theorem VO_le (W : Submodule K (LieG K d0 d1)) (n : ℕ) (J : Ideal (MvPolynomial (V3 d0 d1) K)) : VO W n J ≤ J :=
  fun x hx => hx [] (by simp) (Nat.zero_le _)

theorem VO_mono (W : Submodule K (LieG K d0 d1)) (n : ℕ) {J J' : Ideal (MvPolynomial (V3 d0 d1) K)} (h : J ≤ J') :
    VO W n J ≤ VO W n J' := fun _ hx l hlW hl => h (hx l hlW hl)

theorem IG_le_VO (W : Submodule K (LieG K d0 d1)) (n : ℕ) (E : Set (GPt K d0 d1)) :
    (IG : Ideal (MvPolynomial (V3 d0 d1) K)) ≤ VO W n (vanish E) :=
  fun _ hx l _ _ => IG_le_vanish' E (DwL_IG l hx)

/-! ### The sets `Σ[r]` -/

/-- `Σ[r] = {σ₁ + ⋯ + σ_r : σᵢ ∈ S}`. -/
def sig (S : Finset (GPt K d0 d1)) (r : ℕ) : Set (GPt K d0 d1) :=
  {g | ∃ σ : Fin r → GPt K d0 d1, (∀ i, σ i ∈ S) ∧ g = gsum σ}

omit [CharZero K] in
theorem gsum_snoc {r : ℕ} (σ : Fin r → GPt K d0 d1) (s : GPt K d0 d1) :
    gsum (Fin.snoc σ s : Fin (r + 1) → GPt K d0 d1) = gmul (gsum σ) s := by
  simp only [gsum, gmul, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]

omit [CharZero K] in
theorem zero_mem_sig (S : Finset (GPt K d0 d1)) : GPt.zero ∈ sig S 0 :=
  ⟨Fin.elim0, fun i => i.elim0, by simp [gsum, GPt.zero]⟩

omit [CharZero K] in
theorem gmul_mem_sig {S : Finset (GPt K d0 d1)} {r : ℕ} {g s : GPt K d0 d1} (hg : g ∈ sig S r)
    (hs : s ∈ S) : gmul g s ∈ sig S (r + 1) := by
  obtain ⟨σ, hσ, rfl⟩ := hg
  refine ⟨Fin.snoc σ s, fun i => ?_, (gsum_snoc σ s).symm⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa using hs
  · simpa using hσ i

omit [CharZero K] in
theorem gmul_zero (g : GPt K d0 d1) : gmul g GPt.zero = g := by
  simp [gmul, GPt.zero]

omit [CharZero K] in
theorem sig_mono {S : Finset (GPt K d0 d1)} (hS : GPt.zero ∈ S) (r : ℕ) : sig S r ⊆ sig S (r + 1) :=
  fun g hg => by simpa [gmul_zero] using gmul_mem_sig hg hS

/-! ### The chain -/

variable (W : Submodule K (LieG K d0 d1)) (S : Finset (GPt K d0 d1))
  (Pt : MvPolynomial (V3 d0 d1) K) (S0 : ℕ)

/-- Generators of `L_r`: `τ_σ D_l P` with `σ ∈ Σ[r]`, `l ⊆ W`, `|l| ≤ r S₀`. -/
def gensR (r : ℕ) : Set (MvPolynomial (V3 d0 d1) K) :=
  {Q | ∃ σ ∈ sig S r, ∃ l : List (LieG K d0 d1), (∀ w ∈ l, w ∈ W) ∧ l.length ≤ r * S0 ∧
    Q = transl σ (DwL l Pt)}

/-- Roy's ideal `I_{r+1}`. -/
noncomputable def Lr (r : ℕ) : Ideal (MvPolynomial (V3 d0 d1) K) := IG ⊔ Ideal.span (gensR W S Pt S0 r)

theorem gensR_mono (hS : GPt.zero ∈ S) (r : ℕ) : gensR W S Pt S0 r ⊆ gensR W S Pt S0 (r + 1) := by
  rintro _ ⟨σ, hσ, l, hlW, hl, rfl⟩
  exact ⟨σ, sig_mono hS r hσ, l, hlW, by nlinarith, rfl⟩

theorem Lr_mono (hS : GPt.zero ∈ S) (r : ℕ) : Lr W S Pt S0 r ≤ Lr W S Pt S0 (r + 1) :=
  sup_le_sup_left (Ideal.span_mono (gensR_mono W S Pt S0 hS r)) _

theorem Pt_mem_L0 : Pt ∈ Lr W S Pt S0 0 := by
  refine Ideal.mem_sup_right (Ideal.subset_span ⟨GPt.zero, zero_mem_sig S, [], by simp, by simp, ?_⟩)
  rw [DwL_nil, transl_zero]

theorem gensR_mem_FLE {D : Fin 2 → ℕ} (hPD : Pt ∈ FLE K blk D) (r : ℕ) :
    ∀ Q ∈ gensR W S Pt S0 r, Q ∈ FLE K blk D := by
  rintro _ ⟨σ, _, l, _, _, rfl⟩
  exact transl_mem_FLE D σ (DwL_mem_FLE l hPD)

/-- The last ideal is proper: everything vanishes at `e`. -/
theorem Lr_le_vanish_zero {r : ℕ}
    (hvan : ∀ g ∈ sig S r, ∀ l : List (LieG K d0 d1), (∀ w ∈ l, w ∈ W) → l.length ≤ r * S0 →
      eval (pt g) (DwL l Pt) = 0) :
    Lr W S Pt S0 r ≤ vanish {GPt.zero} := by
  refine sup_le (IG_le_vanish' _) (Ideal.span_le.mpr ?_)
  rintro _ ⟨σ, hσ, l, hlW, hl, rfl⟩ g hg
  rw [Set.mem_singleton_iff.mp hg, eval_transl, gmul_zero]
  exact hvan σ hσ l hlW hl

theorem Lr_mono' (hS : GPt.zero ∈ S) {r r' : ℕ} (h : r ≤ r') : Lr W S Pt S0 r ≤ Lr W S Pt S0 r' := by
  induction r', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (Lr_mono W S Pt S0 hS n)

variable (D : Fin 2 → ℕ)

/-- `hdim L₀ < d₀ + d₁`. -/
theorem hdim_L0_lt [IsAlgClosed K] (hD : ∀ i, 1 ≤ D i) {D0 D1 : ℕ} (hDD : D = ![D0, D1])
    (hPt : Pt ∉ vanish (Set.univ : Set (GPt K d0 d1))) (hL0 : Lr W S Pt S0 0 ≠ ⊤) :
    (hdata blk D K (Lr W S Pt S0 0)).1 < d0 + d1 := by
  set L := Lr W S Pt S0 0
  have hIGL : (IG : Ideal (MvPolynomial (V3 d0 d1) K)) ≤ L := le_sup_left
  have hrad : L.radical ≠ ⊤ := fun h => hL0 (Ideal.radical_eq_top.mp h)
  -- `I(G) = √I_G`
  have hIGrad : vanish (Set.univ : Set (GPt K d0 d1)) = (IG : Ideal (MvPolynomial (V3 d0 d1) K)).radical := by
    rw [← vanish_zeros_eq le_rfl]
    congr 1
    exact (Set.eq_univ_of_forall fun g P hP => IG_le_vanish hP g (Set.mem_univ g)).symm
  have hle : vanish (Set.univ : Set (GPt K d0 d1)) ⊔ Ideal.span {Pt} ≤ L.radical := by
    refine sup_le ?_ ?_
    · rw [hIGrad]; exact Ideal.radical_mono hIGL
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.le_radical (Pt_mem_L0 W S Pt S0)
  have := vanish_univ_isPrime (K := K) (d0 := d0) (d1 := d1)
  have hlt := hdim_section_lt blk D K hD (J := vanish Set.univ) (P := Pt)
    (fun Q hQ => (Ideal.IsPrime.mem_or_mem inferInstance hQ).resolve_left hPt) hle hrad
  rw [hdim_radical blk D hD hL0] at hlt
  have hIGne : (IG : Ideal (MvPolynomial (V3 d0 d1) K)) ≠ ⊤ := ne_top_of_le_ne_top hL0 hIGL
  rw [hIGrad, hdim_radical blk D hD hIGne] at hlt
  subst hDD
  have hD0 : 1 ≤ D0 := by simpa using hD 0
  have hD1 : 1 ≤ D1 := by simpa using hD 1
  rw [(hdata_IG (K := K) (d0 := d0) (d1 := d1) hD0 hD1).2.1] at hlt
  exact hlt

/-- **Pigeonhole**: two consecutive ideals of the chain have the same Hilbert dimension. -/
theorem exists_flat [IsAlgClosed K] (hD : ∀ i, 1 ≤ D i) {D0 D1 : ℕ} (hDD : D = ![D0, D1])
    (hS : GPt.zero ∈ S) (hPt : Pt ∉ vanish (Set.univ : Set (GPt K d0 d1)))
    (hlast : Lr W S Pt S0 (d0 + d1) ≠ ⊤) :
    ∃ r < d0 + d1, (hdata blk D K (Lr W S Pt S0 (r + 1))).1 = (hdata blk D K (Lr W S Pt S0 r)).1 := by
  have hne : ∀ r ≤ d0 + d1, Lr W S Pt S0 r ≠ ⊤ := fun r hr =>
    ne_top_of_le_ne_top hlast (Lr_mono' W S Pt S0 hS hr)
  by_contra hcon
  push Not at hcon
  have hstep : ∀ r < d0 + d1,
      (hdata blk D K (Lr W S Pt S0 (r + 1))).1 < (hdata blk D K (Lr W S Pt S0 r)).1 := by
    intro r hr
    rcases hdata_le_of_le blk D K (Lr_mono W S Pt S0 hS r) (hne (r + 1) (by omega)) with h | ⟨h, -⟩
    · exact h
    · exact absurd h (hcon r hr)
  have hdec : ∀ r ≤ d0 + d1,
      (hdata blk D K (Lr W S Pt S0 r)).1 + r ≤ (hdata blk D K (Lr W S Pt S0 0)).1 := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have := hstep r (by omega)
      have := ih (by omega)
      omega
  have h0 := hdim_L0_lt W S Pt S0 D hD hDD hPt (hne 0 (Nat.zero_le _))
  have := hdec (d0 + d1) le_rfl
  omega

end StrongSix.M2

end


/- Public source module StrongSix.M2.Bezout -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Philippon's upper bound for `H` (Roy, DALAG Thm 8.4)

Let `I = (l)` be a complete intersection in `A = K[σ]` (`ht I = length l`). Let `F` be a set of
polynomials of block degree `≤ D`, and `J = I + (F) ≠ (1)`. Then

  `deg_D J ≤ deg_D I`   (`bezout`),

where `deg_D` is the degree in the data of `hfun` (Roy's `H(·; D)`).

Proof (Roy): build complete intersections `I = I_0 ⊆ I_1 ⊆ ⋯ ⊆ I_s ⊆ J` with `ht I_k = ht I + k`. At each
step choose `P ∈ span_K F`, of block degree `≤ D`, outside every associated prime of `I_k`. This is
possible because `I_k` is unmixed (Macaulay) of height `< ht J`, and a vector space over an infinite
field is not a finite union of proper subspaces. Then `P` is a non-zero-divisor. The section inequality
(Lemma 8.5), with the dimension drop pinned by `hdim + ht = card σ`, keeps the degree from increasing.
At `ht I_s = ht J` the dimensions agree and `I_s ⊆ J` finishes the proof.
-/

open MvPolynomial Module Submodule

namespace StrongSix.M2

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (β : σ → ι) (D : ι → ℕ)



/-- **Avoidance for a span.** If each associated prime of `I` misses some element of `F`, some
`K`-linear combination of `F` misses all of them. -/
theorem exists_avoid_span [Infinite K] {I : Ideal (MvPolynomial σ K)} {F : Set (MvPolynomial σ K)}
    (hF : ∀ q ∈ associatedPrimes (MvPolynomial σ K) ((MvPolynomial σ K) ⧸ I), ∃ f ∈ F, f ∉ q) :
    ∃ P ∈ Submodule.span K F, ∀ q ∈ associatedPrimes (MvPolynomial σ K) ((MvPolynomial σ K) ⧸ I), P ∉ q := by
  let V := Submodule.span K F
  let S := associatedPrimes (MvPolynomial σ K) ((MvPolynomial σ K) ⧸ I)
  haveI : Finite S := (associatedPrimes.finite (MvPolynomial σ K) ((MvPolynomial σ K) ⧸ I)).to_subtype
  let p : S → Submodule K V := fun q => (q.1.restrictScalars K).comap V.subtype
  have hp : ∀ q, p q ≠ ⊤ := fun q h => by
    obtain ⟨f, hfF, hfq⟩ := hF q.1 q.2
    have : (⟨f, Submodule.subset_span hfF⟩ : V) ∈ p q := h ▸ Submodule.mem_top
    exact hfq this
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  exact ⟨x.1, x.2, fun q hq => hx ⟨q, hq⟩⟩

/-- The bridge with a known height. -/
theorem hdim_of_height (hD : ∀ i, 1 ≤ D i) {L : Ideal (MvPolynomial σ K)} (hL : L ≠ ⊤) {h : ℕ}
    (hh : L.height = h) : (hdata β D K L).1 + h = Fintype.card σ := by
  have := hdim_add_height_eq β D hD hL
  rw [hh] at this
  exact_mod_cast this

/-- **Roy, Theorem 8.4.** -/
theorem bezout [Infinite K] (hD : ∀ i, 1 ≤ D i) {l : List (MvPolynomial σ K)}
    (hl : (Ideal.ofList l).height = l.length) {F : Set (MvPolynomial σ K)} (hFD : F ⊆ FLE K β D)
    (hJ : Ideal.ofList l ⊔ Ideal.span F ≠ ⊤) :
    (hdata β D K (Ideal.ofList l ⊔ Ideal.span F)).2 ≤ (hdata β D K (Ideal.ofList l)).2 := by
  set J := Ideal.ofList l ⊔ Ideal.span F
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hJ)
  have hJdim := hdim_of_height β D hD hJ hN.symm
  have hlJ : Ideal.ofList l ≤ J := le_sup_left
  have hlN : l.length ≤ N := by
    have := Ideal.height_mono hlJ
    rw [hl, ← hN] at this
    exact_mod_cast this
  have hspanJ : (Submodule.span K F) ≤ J.restrictScalars K := by
    rw [Submodule.span_le]
    intro f hf
    exact Ideal.mem_sup_right (Ideal.subset_span hf)
  have hspanD : Submodule.span K F ≤ FLE K β D := Submodule.span_le.mpr hFD
  -- the chain
  have chain : ∀ k, l.length + k ≤ N → ∃ rs : List (MvPolynomial σ K), Ideal.ofList l ≤ Ideal.ofList rs ∧
      Ideal.ofList rs ≤ J ∧ rs.length = l.length + k ∧
      (Ideal.ofList rs).height = rs.length ∧
      (hdata β D K (Ideal.ofList rs)).2 ≤ (hdata β D K (Ideal.ofList l)).2 := by
    intro k
    induction k with
    | zero => intro _; exact ⟨l, le_rfl, hlJ, rfl, hl, le_rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨rs, hl_rs, hrsJ, hlen, hht, hdeg⟩ := ih (by omega)
      set Ik := Ideal.ofList rs
      have hIk : Ik ≠ ⊤ := ne_top_of_le_ne_top hJ hrsJ
      have hunmix := ofList_isUnmixed K hht
      -- every associated prime misses some element of `F`
      have hF : ∀ q ∈ associatedPrimes (MvPolynomial σ K) ((MvPolynomial σ K) ⧸ Ik), ∃ f ∈ F, f ∉ q := by
        intro q hq
        by_contra hcon
        push Not at hcon
        have hqI : Ik ≤ q := by
          have := (AssociatedPrimes.mem_iff.mp hq).annihilator_le
          rwa [Submodule.annihilator_top, Ideal.annihilator_quotient] at this
        have hJq : J ≤ q := sup_le (hl_rs.trans hqI) (Ideal.span_le.mpr hcon)
        have h1 : q.height = Ik.height := hunmix.height_eq hq
        have h2 := Ideal.height_mono hJq
        rw [h1, hht, hlen, ← hN] at h2
        norm_cast at h2
        omega
      obtain ⟨P, hPspan, hPass⟩ := exists_avoid_span hF
      have hPD : P ∈ FLE K β D := hspanD hPspan
      have hPJ : P ∈ J := hspanJ hPspan
      have hnzd := nzd_of_not_mem_ass hPass
      have hmin : ∀ q ∈ Ik.minimalPrimes, P ∉ q := fun q hq => by
        rw [← associatedPrimes_eq_minimalPrimes_of_isUnmixed hunmix] at hq
        exact hPass q hq
      have heq : Ideal.ofList (rs ++ [P]) = Ik ⊔ Ideal.span {P} := by
        rw [Ideal.ofList_append, Ideal.ofList_singleton]
      have hnewJ : Ideal.ofList (rs ++ [P]) ≤ J := by
        rw [heq]; exact sup_le hrsJ (Ideal.span_le.mpr (by simpa using hPJ))
      have hne : Ideal.ofList (rs ++ [P]) ≠ ⊤ := ne_top_of_le_ne_top hJ hnewJ
      have hht' := height_append hht hmin hne
      refine ⟨rs ++ [P], hl_rs.trans (by rw [heq]; exact le_sup_left), hnewJ,
        by simp [hlen]; ring, hht', ?_⟩
      -- degrees: the dimension drops by exactly one, so the degree does not increase
      have hdk := hdim_of_height β D hD hIk (h := l.length + k) (hht.trans (by rw [hlen]))
      have hdk1 := hdim_of_height β D hD hne (h := l.length + k + 1)
        (hht'.trans (by simp [hlen]))
      have hspec := hdata_spec β D K hIk
      obtain ⟨b, hb⟩ : ∃ b, (hdata β D K Ik).1 = b + 1 := ⟨(hdata β D K Ik).1 - 1, by omega⟩
      rw [hb] at hspec
      have hsec : ∀ t, (hfun β D K (Ideal.ofList (rs ++ [P])) (t + 1) : ℤ) ≤
          hfun β D K Ik (t + 1) - hfun β D K Ik t := fun t => by
        rw [heq]; exact hfun_section β D K hPD hnzd t
      rcases HasData.of_le_Δ hspec (hfun_evPoly β D K _) (fun _ => by positivity) hsec with
        hz | ⟨b', d, hd, hcmp⟩
      · exfalso
        obtain ⟨k0, hk0⟩ := hz.exists
        have := one_le_hfun β D K hne k0
        omega
      · have hd' := hdata_eq β D K hne hd
        have hb' : b' = b := by
          have : (hdata β D K (Ideal.ofList (rs ++ [P]))).1 = b' := by rw [hd']
          omega
        rw [hd']
        rcases hcmp with h | ⟨-, h⟩
        · omega
        · exact h.trans hdeg
  -- the end of the chain
  obtain ⟨rs, -, hrsJ, hlen, hht, hdeg⟩ := chain (N - l.length) (by omega)
  have hIs : Ideal.ofList rs ≠ ⊤ := ne_top_of_le_ne_top hJ hrsJ
  have hsdim := hdim_of_height β D hD hIs hht
  rw [hlen] at hsdim
  rcases hdata_le_of_le β D K hrsJ hJ with h | ⟨-, h⟩
  · omega
  · exact h.trans hdeg

end StrongSix.M2

end


/- Public source module StrongSix.M2.MainB -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The multiplicity estimate in `K[X, Y, Z]` (Roy §8.4.1)

**`multEstB`**: Philippon's multiplicity estimate for `G = G_a^{d₀} × G_m^{d₁}` over an algebraically
closed field of characteristic `0`, in the ideal-theoretic language of `M2`.

Proof (Roy §8.4.1):
* the chain `L_r` and the pigeonhole (`exists_flat`);
* a prime `p ⊇ L_{r+1}` with `hdim p = hdim L_r`, `V = Z(p)`, the stabilizer `G_V = V₀ × T_{Λ₀}`
  (`component`, `classify`), and `G⁰ = V₀ × T_{lsat(qspan Λ₀)}`;
* `A = I_G + (τ_v Q : Q ∈ gens L_r, v ∈ V)`, which vanishes to order `> T` along `W` on `S·G_V`
  (`VO`);
* `bezout` (`deg A ≤ deg I_G`), `wustholz` with `lemma815`, `hfun_cosets_ge`, `hdata_prodSet`,
  `hdata_IG`.
-/

open MvPolynomial Module Submodule StrongSix.Thm1

namespace StrongSix.M2

variable {K : Type*} [Field K] [CharZero K] {d0 d1 : ℕ}



/-! ### Cosets -/

theorem prodSet_isSubgroup (V : Submodule K (Fin d0 → K)) (Λ : AddSubgroup (Fin d1 → ℤ)) :
    IsSubgroupG (prodSet V Λ) where
  one_mem := zero_mem_prodSet V Λ
  mul_mem g hg h hh := ⟨V.add_mem hg.1 hh.1, fun l hl => by
    simp only [gmul]; rw [chr_mul, hg.2 l hl, hh.2 l hl, one_mul]⟩
  inv_mem g hg := ⟨V.neg_mem hg.1, fun l hl => by
    simp only [ginv]; rw [chr_inv, hg.2 l hl, inv_one]⟩

theorem gtransl_gtransl (a b : GPt K d0 d1) (E : Set (GPt K d0 d1)) :
    gtransl a (gtransl b E) = gtransl (gmul a b) E := by
  simp only [gtransl, Set.image_image]
  congr 1
  funext x
  rw [gmul_assoc]

theorem gtransl_self {H : Set (GPt K d0 d1)} (hH : IsSubgroupG H) {c : GPt K d0 d1} (hc : c ∈ H) :
    gtransl c H = H := by
  apply le_antisymm
  · rintro _ ⟨h, hh, rfl⟩; exact hH.mul_mem c hc h hh
  · intro h hh
    exact ⟨gmul (ginv c) h, hH.mul_mem _ (hH.inv_mem c hc) h hh, gmul_ginv_cancel c h⟩

theorem gtransl_eq_of_mem {H : Set (GPt K d0 d1)} (hH : IsSubgroupG H) {a b : GPt K d0 d1}
    (h : gmul (ginv b) a ∈ H) : gtransl a H = gtransl b H := by
  rw [← gmul_ginv_cancel b a, ← gtransl_gtransl, gtransl_self hH h]

omit [CharZero K] in
theorem ginv_gmul_ginv (a t : GPt K d0 d1) : ginv (gmul (ginv t) a) = gmul (ginv a) t := by
  refine Prod.ext ?_ ?_
  · simp only [ginv, gmul]; abel
  · simp only [ginv, gmul, mul_inv, inv_inv, mul_comm]

/-- Distinct coset representatives. -/
theorem exists_reps {H : Set (GPt K d0 d1)} (hH : IsSubgroupG H) (T' : Finset (GPt K d0 d1)) :
    ∃ Rs ⊆ T', (⋃ a ∈ Rs, gtransl a H) = (⋃ a ∈ T', gtransl a H) ∧
      ∀ a ∈ Rs, ∀ b ∈ Rs, a ≠ b → gmul (ginv b) a ∉ H := by
  classical
  induction T' using Finset.induction_on with
  | empty => exact ⟨∅, subset_refl _, by simp, by simp⟩
  | insert t T' ht ih =>
    obtain ⟨Rs, hsub, hU, hd⟩ := ih
    by_cases hc : ∃ a ∈ Rs, gmul (ginv a) t ∈ H
    · obtain ⟨a, ha, hat⟩ := hc
      refine ⟨Rs, hsub.trans (Finset.subset_insert _ _), ?_, hd⟩
      rw [Finset.set_biUnion_insert, ← hU, gtransl_eq_of_mem hH hat]
      exact (Set.union_eq_right.mpr
        (Set.subset_iUnion₂ (s := fun a (_ : a ∈ Rs) => gtransl a H) a ha)).symm
    · push Not at hc
      refine ⟨insert t Rs, Finset.insert_subset_insert _ hsub, ?_, ?_⟩
      · rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, hU]
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hab
          · exact hc b hb'
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · intro hmem
            apply hc a ha'
            have := hH.inv_mem _ hmem
            rwa [ginv_gmul_ginv] at this
          · exact hd a ha' b hb' hab

theorem qspan_lsat (Λ : AddSubgroup (Fin d1 → ℤ)) : qspan (lsat (qspan Λ)) = qspan Λ := by
  apply le_antisymm
  · rw [qspan, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact hl
  · exact Submodule.span_mono (Set.image_mono (le_lsat_qspan Λ))

theorem equivMod_of_cosets {V0 : Submodule K (Fin d0 → K)} {U : Submodule ℚ (Fin d1 → ℚ)}
    {a u u' f f' : GPt K d0 d1} (hu : u ∈ prodSet V0 (lsat U)) (hu' : u' ∈ prodSet V0 (lsat U))
    (hf : gmul a u = f) (hf' : gmul a u' = f') : EquivMod V0 U f f' := by
  subst hf hf'
  refine ⟨?_, fun φ hφ => ?_⟩
  · simp only [gmul]
    rw [add_sub_add_left_eq_sub]
    exact V0.sub_mem hu.1 hu'.1
  · have h1 := hu.2 φ hφ
    have h2 := hu'.2 φ hφ
    rw [chr_eq_units] at h1 h2
    have h1' : ∏ j, u.2 j ^ φ j = 1 := Units.ext (by simpa using h1)
    have h2' : ∏ j, u'.2 j ^ φ j = 1 := Units.ext (by simpa using h2)
    have e : ∀ j, (gmul a u).2 j / (gmul a u').2 j = u.2 j / u'.2 j := fun j => by
      simp only [gmul, Pi.mul_apply]; exact mul_div_mul_left_eq_div _ _ _
    simp only [e, div_zpow, Finset.prod_div_distrib, h1', h2', div_one]

/-! ### Comparison of degrees -/

theorem HasData.addShift {f : ℕ → ℤ} {a : ℕ} {c : ℤ} (h : HasData f a c) (e : ℕ) :
    HasData (fun k => f (k + e)) a c := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    refine hasData_congr ih.shift (Filter.Eventually.of_forall fun k => ?_)
    show f (k + 1 + e) = f (k + (e + 1))
    congr 1
    omega

variable (D : Fin 2 → ℕ)

omit [CharZero K] in
theorem deg_le_of_hfun {J A : Ideal (MvPolynomial (V3 d0 d1) K)} (hJ : J ≠ ⊤) (hA : A ≠ ⊤)
    (hdimEq : (hdata blk D K A).1 = (hdata blk D K J).1) {κ c : ℕ} (hκ : 1 ≤ κ)
    (h : ∀ t, κ * hfun blk D K J t ≤ hfun blk D K A (t + c)) :
    (κ : ℤ) * (hdata blk D K J).2 ≤ (hdata blk D K A).2 := by
  have hf := (hdata_spec blk D K hJ).smul (κ := (κ : ℤ)) (by exact_mod_cast (by omega : κ ≠ 0))
  have hg := (hdata_spec blk D K hA).addShift c
  rcases hf.compare hg (Filter.Eventually.of_forall fun t => by exact_mod_cast h t)
      (Filter.Eventually.of_forall fun _ => by positivity) with h1 | ⟨-, h2⟩
  · omega
  · exact h2

/-! ### Arithmetic -/

/-- The constant of the multiplicity estimate. -/
def Cst (d0 d1 : ℕ) : ℕ :=
  (d0 + d1) ^ (d0 + d1) * d0 ^ d0 * d1 ^ d1 * (d0 + d1).factorial * 2 ^ d1

theorem pow_self_le_pow_self {a b : ℕ} (h : a ≤ b) : a ^ a ≤ b ^ b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [pow_zero]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · exact Nat.one_le_pow _ _ hb
  · exact (Nat.pow_le_pow_left h a).trans (Nat.pow_le_pow_right (by omega) h)

theorem pow_le_div_bound (T ℓ : ℕ) : T ^ ℓ ≤ ℓ ^ ℓ * (T / ℓ + 1) ^ ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · rw [← mul_pow]
    exact Nat.pow_le_pow_left (Nat.lt_mul_div_succ T hℓ).le ℓ

theorem final_arith {d0 d1 ℓ h r k T nF nR D0 D1 : ℕ} {deg0 degJ degA degIG : ℤ}
    (hℓ : ℓ ≤ d0 + d1) (hh : h ≤ d0) (hr : r ≤ d1)
    (hT : T ^ ℓ ≤ ℓ ^ ℓ * (k + 1) ^ ℓ) (hF : nF ≤ nR) (h0pos : 0 ≤ deg0)
    (A1 : (((k + 1) ^ ℓ : ℕ) : ℤ) * degJ ≤ degA) (A2 : (nR : ℤ) * deg0 ≤ degJ) (A3 : degA ≤ degIG)
    (A4 : degIG ≤ (((d0 + d1).factorial * D0 ^ d0 * (2 * D1) ^ d1 : ℕ) : ℤ))
    (A5 : (((h + r).factorial * D0 ^ h * D1 ^ r : ℕ) : ℤ) ≤ ((h ^ h * r ^ r : ℕ) : ℤ) * deg0) :
    ((T ^ ℓ * nF * D0 ^ h * D1 ^ r : ℕ) : ℤ) ≤ ((Cst d0 d1 * D0 ^ d0 * D1 ^ d1 : ℕ) : ℤ) := by
  set X : ℕ := D0 ^ h * D1 ^ r
  set H : ℕ := h ^ h * r ^ r
  set M : ℕ := ℓ ^ ℓ
  set P : ℕ := (k + 1) ^ ℓ
  have hfac : (X : ℤ) ≤ (H : ℤ) * deg0 := by
    refine le_trans ?_ A5
    have := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (h + r))
    have : X ≤ (h + r).factorial * D0 ^ h * D1 ^ r := by
      simp only [X, mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast this
  have hJ0 : 0 ≤ degJ := le_trans (mul_nonneg (by positivity) h0pos) A2
  have hA0 : 0 ≤ degA := le_trans (mul_nonneg (by positivity) hJ0) A1
  have step1 : ((T ^ ℓ * nF * D0 ^ h * D1 ^ r : ℕ) : ℤ) ≤ (M : ℤ) * P * nR * X := by
    have : T ^ ℓ * nF * D0 ^ h * D1 ^ r ≤ M * P * nR * X := by
      simp only [X, mul_assoc]
      exact Nat.mul_le_mul hT (Nat.mul_le_mul hF le_rfl) |>.trans_eq (by ring)
    exact_mod_cast this
  have step2 : (M : ℤ) * P * nR * X ≤ (M : ℤ) * H * degIG := by
    calc (M : ℤ) * P * nR * X ≤ (M : ℤ) * P * nR * (H * deg0) := by gcongr
      _ = (M : ℤ) * H * (P * (nR * deg0)) := by ring
      _ ≤ (M : ℤ) * H * (P * degJ) := by gcongr
      _ ≤ (M : ℤ) * H * degA := by gcongr
      _ ≤ (M : ℤ) * H * degIG := by gcongr
  have step3 : (M : ℤ) * H * degIG ≤ ((Cst d0 d1 * D0 ^ d0 * D1 ^ d1 : ℕ) : ℤ) := by
    have hMH : M * H ≤ (d0 + d1) ^ (d0 + d1) * d0 ^ d0 * d1 ^ d1 := by
      simp only [M, H, mul_assoc]
      exact Nat.mul_le_mul (pow_self_le_pow_self hℓ)
        (Nat.mul_le_mul (pow_self_le_pow_self hh) (pow_self_le_pow_self hr))
    calc (M : ℤ) * H * degIG ≤ (M : ℤ) * H * (((d0 + d1).factorial * D0 ^ d0 * (2 * D1) ^ d1 : ℕ) : ℤ) := by
          gcongr
      _ = (((M * H) * ((d0 + d1).factorial * D0 ^ d0 * (2 * D1) ^ d1) : ℕ) : ℤ) := by push_cast; ring
      _ ≤ ((Cst d0 d1 * D0 ^ d0 * D1 ^ d1 : ℕ) : ℤ) := by
          apply Nat.cast_le.mpr
          rw [Cst, mul_pow]
          calc M * H * ((d0 + d1).factorial * D0 ^ d0 * (2 ^ d1 * D1 ^ d1))
              = (M * H) * (d0 + d1).factorial * 2 ^ d1 * D0 ^ d0 * D1 ^ d1 := by ring
            _ ≤ ((d0 + d1) ^ (d0 + d1) * d0 ^ d0 * d1 ^ d1) * (d0 + d1).factorial * 2 ^ d1 *
                D0 ^ d0 * D1 ^ d1 := by gcongr
            _ = _ := by ring
  linarith

/-! ### The main theorem -/

/-- **Philippon's multiplicity estimate, in `K[X, Y, Z]`.** -/
theorem multEstBWithSubgroupDegree [IsAlgClosed K] (W : Submodule K (LieG K d0 d1)) (S : Finset (GPt K d0 d1))
    (hS : GPt.zero ∈ S) (Pt : (MvPolynomial (V3 d0 d1) K)) (hPt : Pt ∉ vanish (Set.univ : Set (GPt K d0 d1)))
    {D0 D1 T : ℕ} (hD0 : 1 ≤ D0) (hD1 : 1 ≤ D1) (hPD : Pt ∈ FLE K blk ![D0, D1])
    (hvan : ∀ g ∈ sig S (d0 + d1), ∀ l : List (LieG K d0 d1), (∀ w ∈ l, w ∈ W) →
      l.length ≤ (d0 + d1) * T → eval (pt g) (DwL l Pt) = 0) :
    ∃ (h0 : Submodule K (Fin d0 → K)) (U : Submodule ℚ (Fin d1 → ℚ)), (h0 ≠ ⊤ ∨ U ≠ ⊥) ∧
      ∀ F : Finset (GPt K d0 d1), F ⊆ S → (∀ g ∈ F, ∀ g' ∈ F, EquivMod h0 U g g' → g = g') →
        (((T ^ (finrank K W - finrank K ↥(W ⊓ h0.prod (torusLie K U))) * F.card : ℕ) : ℤ) *
          (hdata blk ![D0, D1] K (vanish (prodSet h0 (lsat U)))).2) ≤
        (((d0 + d1) ^ (d0 + d1) : ℕ) : ℤ) *
          (((d0 + d1).factorial * D0 ^ d0 * (2 * D1) ^ d1 : ℕ) : ℤ) := by
  classical
  set D : Fin 2 → ℕ := ![D0, D1] with hDdef
  have hD : ∀ i, 1 ≤ D i := fun i => by fin_cases i <;> simp [D, hD0, hD1]
  /- 1. The chain. -/
  have hlast : Lr W S Pt T (d0 + d1) ≠ ⊤ := ne_top_of_le_ne_top
    (one_notMem_vanish ⟨GPt.zero, Set.mem_singleton _⟩) (Lr_le_vanish_zero W S Pt T hvan)
  obtain ⟨r, hr, hflat⟩ := exists_flat W S Pt T D hD hDdef hS hPt hlast
  have hLne : Lr W S Pt T (r + 1) ≠ ⊤ :=
    ne_top_of_le_ne_top hlast (Lr_mono' W S Pt T hS (by omega))
  obtain ⟨p, hp, hLp, hpdim⟩ := exists_prime_hdim blk D hD hLne
  haveI := hp
  have hIGp : (IG : Ideal (MvPolynomial (V3 d0 d1) K)) ≤ p := le_sup_left.trans hLp
  have hLrp : Lr W S Pt T r ≤ p := (Lr_mono W S Pt T hS r).trans hLp
  have hpdim' : (hdata blk D K p).1 = (hdata blk D K (Lr W S Pt T r)).1 := hpdim.trans hflat
  /- 2. The stabilizer of `V = Z(p)`. -/
  have hGVsub : IsSubgroupG (stabG (zeros (p : Set (MvPolynomial (V3 d0 d1) K)))) := stabG_isSubgroup D hIGp hD
  obtain ⟨R, -, hZR⟩ := component D hIGp hD (gensR W S Pt T r) rfl hLrp hpdim'
  obtain ⟨V0, Λ0, hGVcl⟩ : ∃ V0 Λ0, stabG (zeros (p : Set (MvPolynomial (V3 d0 d1) K))) = prodSet V0 Λ0 :=
    ⟨_, _, classify hGVsub (stabG_eq_zeros (p := p))⟩
  set GV := stabG (zeros (p : Set (MvPolynomial (V3 d0 d1) K))) with hGV
  set U := qspan Λ0 with hU
  set G0 := prodSet V0 (lsat U) with hG0
  have hG0sub : IsSubgroupG G0 := prodSet_isSubgroup V0 (lsat U)
  have hG0GV : G0 ⊆ GV := by rw [hGVcl]; exact prodSet_sat_subset V0 Λ0
  obtain ⟨Rc, hRcG, hcov⟩ := finite_cosets V0 Λ0
  have hGV_eq : GV = ⋃ c ∈ Rc, gtransl c G0 := by
    apply le_antisymm
    · rw [hGVcl]; exact hcov
    · intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨c, hc, y, hy, rfl⟩ := hx
      exact hGVsub.mul_mem c (by rw [hGVcl]; exact hRcG c hc) y (hG0GV hy)
  have hRc_ne : Rc.Nonempty := by
    have : GPt.zero ∈ GV := hGVsub.one_mem
    rw [hGV_eq] at this
    simp only [Set.mem_iUnion] at this
    obtain ⟨c, hc, -⟩ := this
    exact ⟨c, hc⟩
  have hdimGV : (hdata blk D K (vanish GV)).1 = (hdata blk D K (vanish G0)).1 := by
    rw [hGV_eq]; exact hdim_vanish_cosets D G0 ⟨_, zero_mem_prodSet _ _⟩ Rc hRc_ne
  /- 3. The ideal `A` and Roy's vanishing claim. -/
  set Fs : Set (MvPolynomial (V3 d0 d1) K) := {Q | ∃ P ∈ gensR W S Pt T r, ∃ v ∈ zeros (p : Set (MvPolynomial (V3 d0 d1) K)), Q = transl v P} with hFs
  set A : Ideal (MvPolynomial (V3 d0 d1) K) := IG ⊔ Ideal.span Fs with hA
  set SG : Set (GPt K d0 d1) := ⋃ s ∈ S, gtransl s GV with hSGdef
  have hAVO : A ≤ VO W T (vanish SG) := by
    refine sup_le (IG_le_VO W T SG) (Ideal.span_le.mpr ?_)
    rintro _ ⟨P, ⟨σ, hσ, l0, hl0W, hl0, rfl⟩, v, hv, rfl⟩ l hlW hl x hx
    simp only [SG, Set.mem_iUnion] at hx
    obtain ⟨s, hs, u, hu, rfl⟩ := hx
    rw [DwL_transl, DwL_transl, ← DwL_append, eval_transl, eval_transl]
    have hpt : gmul σ (gmul v (gmul s u)) = gmul (gmul σ s) (gmul u v) := by
      refine Prod.ext ?_ ?_
      · simp only [gmul]; abel
      · simp only [gmul]; ac_rfl
    rw [hpt, ← eval_transl]
    have hgen : transl (gmul σ s) (DwL (l0 ++ l) Pt) ∈ gensR W S Pt T (r + 1) :=
      ⟨gmul σ s, gmul_mem_sig hσ hs, l0 ++ l,
        fun w hw => (List.mem_append.mp hw).elim (hl0W w) (hlW w),
        by rw [List.length_append, Nat.succ_mul]; omega, rfl⟩
    exact (hu v hv) _ (hLp (Ideal.mem_sup_right (Ideal.subset_span hgen)))
  have hSGne : SG.Nonempty :=
    ⟨GPt.zero, Set.mem_biUnion hS ⟨GPt.zero, hGVsub.one_mem, gmul_zero _⟩⟩
  have hAne : A ≠ ⊤ :=
    ne_top_of_le_ne_top (one_notMem_vanish hSGne) (hAVO.trans (VO_le W T _))
  have hIGA : (IG : Ideal (MvPolynomial (V3 d0 d1) K)) ≤ A := le_sup_left
  /- 4. `hdim A ≤ hdim G_V`. -/
  have hzA : zeros (A : Set (MvPolynomial (V3 d0 d1) K)) ⊆ ⋃ a ∈ R, gtransl a GV := fun g hg =>
    hZR (fun Q hQ => hg Q (Ideal.mem_sup_right (Ideal.subset_span hQ)))
  have hradA : vanish (⋃ a ∈ R, gtransl a GV) ≤ A.radical := by
    rw [← vanish_zeros_eq hIGA]; exact fun P hP g hg => hP g (hzA hg)
  have hradne : A.radical ≠ ⊤ := fun h => hAne (Ideal.radical_eq_top.mp h)
  have hRne : R.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    apply hradne
    rw [eq_top_iff]
    refine le_trans ?_ hradA
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, vanish_empty, le_refl]
  have hdimA_le : (hdata blk D K A).1 ≤ (hdata blk D K (vanish G0)).1 := by
    have h1 := hdata_le_of_le blk D K hradA hradne
    rw [hdim_radical blk D hD hAne] at h1
    have h2 := hdim_vanish_cosets D GV ⟨_, hGVsub.one_mem⟩ R hRne
    rcases h1 with h1 | ⟨h1, -⟩ <;> omega
  /- 5. Cosets of `G⁰` covering `S·G_V`. -/
  set T' : Finset (GPt K d0 d1) := (S ×ˢ Rc).image fun x => gmul x.1 x.2 with hT'
  have hSG : SG = ⋃ a ∈ T', gtransl a G0 := by
    ext x
    simp only [SG, T', Set.mem_iUnion, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨s, hs, y, hy, rfl⟩
      rw [hGV_eq] at hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨c, hc, z, hz, rfl⟩ := hy
      exact ⟨gmul s c, ⟨(s, c), ⟨hs, hc⟩, rfl⟩, z, hz, by rw [gmul_assoc]⟩
    · rintro ⟨a, ⟨⟨s, c⟩, ⟨hs, hc⟩, rfl⟩, z, hz, rfl⟩
      refine ⟨s, hs, gmul c z, ?_, by rw [gmul_assoc]⟩
      rw [hGV_eq]
      exact Set.mem_biUnion hc ⟨z, hz, rfl⟩
  obtain ⟨Rs, -, hRsU, hdist⟩ := exists_reps hG0sub T'
  have hESG : (⋃ a ∈ Rs, gtransl a G0) = SG := hRsU.trans hSG.symm
  have hRs_ne : Rs.Nonempty := by
    obtain ⟨x, hx⟩ := hSGne
    rw [← hESG] at hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨a, ha, -⟩ := hx
    exact ⟨a, ha⟩
  set J := vanish (⋃ a ∈ Rs, gtransl a G0) with hJdef
  have hJSG : J = vanish SG := by rw [hJdef, hESG]
  have hJne : J ≠ ⊤ := by rw [hJSG]; exact one_notMem_vanish hSGne
  have hdimJ : (hdata blk D K J).1 = (hdata blk D K (vanish G0)).1 :=
    hdim_vanish_cosets D G0 ⟨_, zero_mem_prodSet _ _⟩ Rs hRs_ne
  have hAVO' : A ≤ VO W T J := by rw [hJSG]; exact hAVO
  have hAJ : A ≤ J := hAVO'.trans (VO_le W T J)
  have hdimA : (hdata blk D K A).1 = (hdata blk D K J).1 := by
    rcases hdata_le_of_le blk D K hAJ hJne with h | ⟨h, -⟩
    · omega
    · exact h.symm
  /- 6. Wüstholz. -/
  have h815 := lemma815 V0 (lsat U) W Rs hdist
  rw [qspan_lsat Λ0] at h815
  obtain ⟨w, Q, hwW, hQJ, hδ⟩ := h815
  obtain ⟨c0, hQdeg⟩ := exists_c0 hD Q
  have hk := Nat.mul_div_le T (finrank K W - finrank K ↥(W ⊓ V0.prod (torusLie K (qspan Λ0))))
  have hAW : ∀ x ∈ A, ∀ l : List (Fin (finrank K W - finrank K ↥(W ⊓ V0.prod (torusLie K (qspan Λ0))))),
      l.length ≤ T → DL (fun i => Dw (w i)) l x ∈ J := by
    intro x hx l hl
    rw [DL_eq_DwL]
    exact hAVO' hx (l.map w) (fun v hv => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv; exact hwW i) (by simpa using hl)
  have A1 :=
    deg_le_of_hfun D hJne hAne hdimA (Nat.one_le_pow _ _ (Nat.succ_pos _))
      (fun t => wustholz (fun i => Dw (w i)) hQJ hδ hQdeg hk hAW t)
  /- 7. Cosets, Bézout, and the two dimension computations. -/
  obtain ⟨c1, hc1⟩ := hfun_cosets_ge D hD V0 (lsat U) Rs hdist
  have A2 : (Rs.card : ℤ) * (hdata blk D K (vanish G0)).2 ≤ (hdata blk D K J).2 :=
    deg_le_of_hfun D (one_notMem_vanish ⟨_, zero_mem_prodSet _ _⟩) hJne hdimJ
      (Finset.card_pos.mpr hRs_ne) hc1
  have hFD : ∀ Q ∈ Fs, Q ∈ FLE K blk D := by
    rintro _ ⟨P, hP, v, -, rfl⟩
    exact transl_mem_FLE D v (gensR_mem_FLE W S Pt T hPD r P hP)
  have hl : (Ideal.ofList (lG (K := K) (d0 := d0) (d1 := d1))).height =
      (lG (K := K) (d0 := d0) (d1 := d1)).length := by
    rw [lG_length]; exact height_IG
  have A3 : (hdata blk D K A).2 ≤ (hdata blk D K (IG : Ideal (MvPolynomial (V3 d0 d1) K))).2 :=
    bezout blk D hD hl hFD hAne
  have A4 := (hdata_IG (K := K) (d0 := d0) (d1 := d1) hD0 hD1).2.2
  have h0pos : 0 ≤ (hdata blk D K (vanish G0)).2 :=
    (hdata_pos blk D K (one_notMem_vanish ⟨_, zero_mem_prodSet V0 (lsat U)⟩)).le
  /- 8. Properness of the obstruction. -/
  have hproper : V0 ≠ ⊤ ∨ U ≠ ⊥ := by
    by_contra hc
    push Not at hc
    obtain ⟨hV0, hU0⟩ := hc
    have huniv : GV = Set.univ := by
      rw [hGVcl, hV0]
      refine Set.eq_univ_of_forall fun g => ?_
      have : g ∈ prodSet (⊤ : Submodule K (Fin d0 → K)) (lsat (⊥ : Submodule ℚ (Fin d1 → ℚ))) := by
        rw [prodSet_top_bot]; trivial
      refine prodSet_antitone ⊤ ?_ this
      rw [← hU0]; exact le_lsat_qspan Λ0
    have := le_vanish_univ_of_stabG hIGp hLrp huniv
    exact hPt (this (Lr_mono' W S Pt T hS (Nat.zero_le r) (Pt_mem_L0 W S Pt T)))
  /- 9. Conclusion. -/
  refine ⟨V0, U, hproper, fun F hFS hFd => ?_⟩
  have hcardF : F.card ≤ Rs.card := by
    have hmem : ∀ f ∈ F, ∃ a ∈ Rs, f ∈ gtransl a G0 := by
      intro f hf
      have : f ∈ ⋃ a ∈ Rs, gtransl a G0 := by
        rw [hESG]; exact Set.mem_biUnion (hFS hf) ⟨GPt.zero, hGVsub.one_mem, gmul_zero f⟩
      simpa only [Set.mem_iUnion, exists_prop] using this
    choose! φ hφR hφf using hmem
    refine Finset.card_le_card_of_injOn φ (fun f hf => hφR f hf) (fun f hf f' hf' heq => ?_)
    apply hFd f hf f' hf'
    obtain ⟨u, hu, hfu⟩ := hφf f hf
    obtain ⟨u', hu', hfu'⟩ := hφf f' hf'
    rw [heq] at hfu
    exact equivMod_of_cosets hu hu' hfu hfu'
  have hℓle : finrank K W - finrank K ↥(W ⊓ V0.prod (torusLie K (qspan Λ0))) ≤ d0 + d1 := by
    have h1 : finrank K (LieG K d0 d1) = d0 + d1 := by
      simp [LieG, Module.finrank_prod]
    have := Submodule.finrank_le W
    omega
  have hraw := Erdos269Proof.multiplicity_preserve_stabilizer_degree (T := T)
    hℓle hcardF h0pos A1 A2 A3
  exact hraw.trans (mul_le_mul_of_nonneg_left A4 (by positivity))

end StrongSix.M2

end




end

/- Inlined local module QuantLogMultiplicityJets. -/
section


/-! The degree-preserving multiplicity estimate for invariant derivatives in ordinary coordinates. -/

namespace Erdos269Proof

open MvPolynomial Module Submodule StrongSix.Thm1 StrongSix.M2

private theorem quantLog_DwL_liftP {K : Type*} [Field K] [CharZero K] {d0 d1 : ℕ}
    (l : List (LieG K d0 d1)) (P : MvPolynomial (Var d0 d1) K) :
    DwL l (liftP P) = liftP (invDers l.reverse P) := by
  induction l generalizing P with
  | nil => rfl
  | cons w l ih =>
    rw [DwL_cons, Dw_liftP, ih, List.reverse_cons]
    simp only [invDers, List.foldr_append, List.foldr_cons, List.foldr_nil]

theorem multiplicity_with_stabilizer_degree_of_invariant_jets
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {d0 d1 D0 D1 T : ℕ}
    (W : Submodule K (LieG K d0 d1)) (S : Finset (GPt K d0 d1)) (hS : GPt.zero ∈ S)
    (P : MvPolynomial (Var d0 d1) K) (hP : P ≠ 0)
    (hD0 : 1 ≤ D0) (hD1 : 1 ≤ D1) (hPD : BidegLE P D0 D1)
    (hvan : ∀ σ : Fin (d0 + d1) → GPt K d0 d1, (∀ i, σ i ∈ S) →
      VanishesAlong W P ((d0 + d1) * T + 1) (gsum σ)) :
    ∃ (h0 : Submodule K (Fin d0 → K)) (U : Submodule ℚ (Fin d1 → ℚ)), (h0 ≠ ⊤ ∨ U ≠ ⊥) ∧
      ∀ F : Finset (GPt K d0 d1), F ⊆ S → (∀ g ∈ F, ∀ g' ∈ F, EquivMod h0 U g g' → g = g') →
        (((T ^ (finrank K W - finrank K ↥(W ⊓ h0.prod (torusLie K U))) * F.card : ℕ) : ℤ) *
          (hdata blk ![D0, D1] K (vanish (prodSet h0 (lsat U)))).2) ≤
        (((d0 + d1) ^ (d0 + d1) : ℕ) : ℤ) *
          (((d0 + d1).factorial * D0 ^ d0 * (2 * D1) ^ d1 : ℕ) : ℤ) := by
  have hPt : liftP P ∉ vanish (Set.univ : Set (GPt K d0 d1)) := by
    obtain ⟨g, hg⟩ := exists_coords_ne_zero hP
    intro h
    exact hg (by rw [← eval_liftP]; exact h g (Set.mem_univ _))
  have hvan' : ∀ g ∈ sig S (d0 + d1), ∀ l : List (LieG K d0 d1), (∀ w ∈ l, w ∈ W) →
      l.length ≤ (d0 + d1) * T → eval (pt g) (DwL l (liftP P)) = 0 := by
    rintro _ ⟨σ, hσ, rfl⟩ l hlW hl
    rw [quantLog_DwL_liftP, eval_liftP]
    exact hvan σ hσ l.reverse (fun w hw => hlW w (List.mem_reverse.mp hw)) (by simp; omega)
  exact multEstBWithSubgroupDegree W S hS (liftP P) hPt hD0 hD1 (liftP_mem_FLE hPD) hvan'



end Erdos269Proof

end

/- Inlined local module QuantLogInterpolationParameters. -/
section


/-! An integral parameter choice for the fixed-base interpolation proof. -/

namespace Erdos269Proof

theorem fixed_base_interpolation_integer_parameters (n A Q C k : ℕ)
    (hn : 2 ≤ n) (hA : 4 * (n + 2) ≤ A) (hQA : A ≤ Q)
    (hQ : C * A ^ (n + 1) ≤ Q) (hk : 1 ≤ k) :
    let E := A ^ n
    let T := Q ^ n
    let L := A * Q ^ (n - 1)
    let K := E * T * k
    let S := C * A ^ n * E * k
    let H := C * A ^ n * k
    let J := (n + 1) * T
    let N := (K + 1) * (L + 1) ^ n
    let M := A * K
    H * E = S ∧ H * T = C * K ∧ L * S ≤ K ∧ T ^ n * S = C * K * L ^ n ∧
      (∀ r : ℕ, C * K * L ^ r ≤ T ^ (r + 1) * S) ∧
      2 * ((J + M) * (J + 1) ^ (n - 1)) ≤ N ∧
      N * M ≤ 2 * (M * (N - (J + M) * (J + 1) ^ (n - 1))) := by
  let E := A ^ n
  let T := Q ^ n
  let L := A * Q ^ (n - 1)
  let K := E * T * k
  let S := C * A ^ n * E * k
  let H := C * A ^ n * k
  let J := (n + 1) * T
  let N := (K + 1) * (L + 1) ^ n
  let M := A * K
  change H * E = S ∧ H * T = C * K ∧ L * S ≤ K ∧ T ^ n * S = C * K * L ^ n ∧
    (∀ r : ℕ, C * K * L ^ r ≤ T ^ (r + 1) * S) ∧
    2 * ((J + M) * (J + 1) ^ (n - 1)) ≤ N ∧
    N * M ≤ 2 * (M * (N - (J + M) * (J + 1) ^ (n - 1)))
  have hn' : n - 1 + 1 = n := by omega
  have hApos : 0 < A := by omega
  have hTpos : 0 < T := Nat.pow_pos (hApos.trans_le hQA)
  have hTQ : T = Q * Q ^ (n - 1) := by rw [← pow_succ', hn']
  have hLT : L ≤ T := by
    rw [hTQ]
    exact Nat.mul_le_mul_right _ hQA
  have hTK : T ≤ K := by
    dsimp only [K]
    exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos hApos)).trans
      (Nat.le_mul_of_pos_right _ (by omega : 0 < k))
  have hLE : L ^ n = E * T ^ (n - 1) := by
    dsimp [L, E, T]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (n - 1)]
  have hTS : T * S = C * E * K := by dsimp [S, E, K]; ring
  have hLS : L * S ≤ K := by
    calc
      L * S = (C * A ^ (n + 1)) * Q ^ (n - 1) * E * k := by dsimp [L, S, E]; rw [pow_succ]; ring
      _ ≤ Q * Q ^ (n - 1) * E * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQ))
      _ = K := by dsimp [K]; rw [hTQ]; ring
  have hcount : 2 * ((J + M) * (J + 1) ^ (n - 1)) ≤ N := by
    have hJM : J + M ≤ 2 * A * K := by
      have hJ : J ≤ A * K := Nat.mul_le_mul (by omega) hTK
      calc
        J + M ≤ A * K + M := Nat.add_le_add_right hJ _
        _ = 2 * A * K := by dsimp [M]; ring
    have hJT : J + 1 ≤ (n + 2) * T := by
      calc
        J + 1 ≤ J + T := Nat.add_le_add_left hTpos J
        _ = (n + 2) * T := by dsimp [J]; ring
    have h4 : 4 * (n + 2) ^ (n - 1) ≤ A ^ (n - 1) := by
      have hpow : 4 ≤ 4 ^ (n - 1) := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 1 ≤ n - 1)
      calc
        4 * (n + 2) ^ (n - 1) ≤ 4 ^ (n - 1) * (n + 2) ^ (n - 1) := Nat.mul_le_mul_right _ hpow
        _ = (4 * (n + 2)) ^ (n - 1) := (mul_pow _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_left hA _
    calc
      2 * ((J + M) * (J + 1) ^ (n - 1)) ≤ 2 * ((2 * A * K) * ((n + 2) * T) ^ (n - 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hJM (Nat.pow_le_pow_left hJT _))
      _ = K * (A * (4 * (n + 2) ^ (n - 1))) * T ^ (n - 1) := by rw [mul_pow]; ring
      _ ≤ K * (A * A ^ (n - 1)) * T ^ (n - 1) := by gcongr
      _ = K * L ^ n := by rw [hLE, ← pow_succ', hn']; dsimp [E]; ring
      _ ≤ N := Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (Nat.le_succ _) _)
  refine ⟨by dsimp [H, S]; ring, by dsimp [H, K, E]; ring, hLS, ?_, ?_, hcount, ?_⟩
  · calc
      T ^ n * S = T ^ (n - 1) * (T * S) := by
        have he : T ^ n = T ^ (n - 1) * T := by rw [← pow_succ, hn']
        rw [he, mul_assoc]
      _ = C * K * L ^ n := by rw [hTS, hLE]; ring
  · intro r
    have hE : 1 ≤ E := Nat.one_le_pow _ _ hApos
    calc
      C * K * L ^ r ≤ C * E * K * T ^ r := by
        have hCL : C * K ≤ C * E * K := by
          exact Nat.mul_le_mul_right K (by simpa only [mul_one] using Nat.mul_le_mul_left C hE)
        exact Nat.mul_le_mul hCL (Nat.pow_le_pow_left hLT r)
      _ = T ^ (r + 1) * S := by rw [← hTS, pow_succ]; ring
  · have hgap : N ≤ 2 * (N - (J + M) * (J + 1) ^ (n - 1)) := by omega
    calc
      N * M ≤ (2 * (N - (J + M) * (J + 1) ^ (n - 1))) * M := Nat.mul_le_mul_right M hgap
      _ = _ := by ring

end Erdos269Proof

end

/- Inlined local module QuantLogMultiplicityMargins. -/
section



/-! The parameter inequalities that exclude large stabilizers. -/

namespace Erdos269Proof

/-- The dimension constant in the degree-preserving estimate in additive dimension one. -/
def quantLogMultiplicityConstant (n : ℕ) : ℕ :=
  (1 + n) ^ (1 + n) * (1 + n).factorial * 2 ^ n

theorem quantLogMultiplicityMargin {n K D S T h r c degree : ℕ}
    (hK : 0 < K) (hD : 0 < D) (hT : 0 < T) (hh : h ≤ 1) (hr : r ≤ n)
    (hlow : K ^ h * D ^ (n - r) ≤ (n - r) ^ (n - r) * degree)
    (hupp : T ^ c * (S + 1) * degree ≤ quantLogMultiplicityConstant n * K * D ^ n)
    (hlarge : n ^ n * quantLogMultiplicityConstant n * D ^ n < S + 1)
    (hTn : n ^ n * quantLogMultiplicityConstant n * K * D ^ n < T ^ n * S)
    (hTr : n ^ n * quantLogMultiplicityConstant n * K * D ^ r < T ^ (r + 1) * S)
    (hcn : h = 0 → r = n → c = n) :
    h = 0 ∧ r < n ∧ c ≠ r + 1 := by
  have hpow : D ^ r * D ^ (n - r) = D ^ n := by rw [← pow_add, Nat.add_sub_of_le hr]
  have hcancel : T ^ c * (S + 1) * K ^ h ≤ n ^ n * quantLogMultiplicityConstant n * K * D ^ r := by
    apply Nat.le_of_mul_le_mul_right (c := D ^ (n - r)) _ (Nat.pow_pos hD)
    calc
      (T ^ c * (S + 1) * K ^ h) * D ^ (n - r) =
          (T ^ c * (S + 1)) * (K ^ h * D ^ (n - r)) := by ring
      _ ≤ (T ^ c * (S + 1)) * ((n - r) ^ (n - r) * degree) := Nat.mul_le_mul_left _ hlow
      _ = (n - r) ^ (n - r) * (T ^ c * (S + 1) * degree) := by ring
      _ ≤ n ^ n * (quantLogMultiplicityConstant n * K * D ^ n) := Nat.mul_le_mul
        (StrongSix.M2.pow_self_le_pow_self (Nat.sub_le n r)) hupp
      _ = (n ^ n * quantLogMultiplicityConstant n * K * D ^ r) * D ^ (n - r) := by
        rw [← hpow]
        ring
  have hzero : h = 0 := by
    by_contra hne
    have h1 : h = 1 := by omega
    have hSK : (S + 1) * K ≤ T ^ c * (S + 1) * K :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos hT))
    have hle : S + 1 ≤ n ^ n * quantLogMultiplicityConstant n * D ^ r := by
      apply Nat.le_of_mul_le_mul_right (c := K) _ hK
      rw [h1, pow_one] at hcancel
      calc
        (S + 1) * K ≤ n ^ n * quantLogMultiplicityConstant n * K * D ^ r := hSK.trans hcancel
        _ = (n ^ n * quantLogMultiplicityConstant n * D ^ r) * K := by ring
    exact (not_le_of_gt hlarge) (hle.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD hr)))
  rw [hzero, pow_zero, mul_one] at hcancel
  have hSlower : T ^ c * S ≤ T ^ c * (S + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hlt : r < n := by
    by_contra! h
    have heq : r = n := le_antisymm hr h
    have hh := hSlower.trans hcancel
    rw [hcn hzero heq, heq] at hh
    exact (not_le_of_gt hTn) hh
  refine ⟨hzero, hlt, fun hc => ?_⟩
  have hh := hSlower.trans hcancel
  rw [hc] at hh
  exact (not_le_of_gt hTr) hh

theorem quantLogMultiplicityDegreeBound {n K0 k D S T c degree : ℕ}
    (hk : 0 < k) (hS : k ≤ S) (hT : 0 < T)
    (hupper : T ^ c * (S + 1) * degree ≤ quantLogMultiplicityConstant n * (K0 * k) * D ^ n) :
    degree ≤ quantLogMultiplicityConstant n * K0 * D ^ n := by
  apply Nat.le_of_mul_le_mul_left (c := k) _ hk
  calc
    k * degree ≤ (T ^ c * (S + 1)) * degree := Nat.mul_le_mul_right _
      ((hS.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hT)))
    _ ≤ quantLogMultiplicityConstant n * (K0 * k) * D ^ n := hupper
    _ = k * (quantLogMultiplicityConstant n * K0 * D ^ n) := by ring

theorem quantLogMultiplicityScheduleMargins {n A Q C k : ℕ}
    (hn : 2 ≤ n) (hA : 4 * (n + 2) ≤ A) (hQA : A ≤ Q)
    (hQ : C * A ^ (n + 1) ≤ Q) (hk : 1 ≤ k)
    (hC : n ^ n * n ^ n * quantLogMultiplicityConstant n < C) :
    let T := Q ^ n
    let L := A * Q ^ (n - 1)
    let K := A ^ n * T * k
    let S := C * A ^ n * A ^ n * k
    n ^ n * quantLogMultiplicityConstant n * K * (n * L) ^ n < T ^ n * S ∧
    ∀ r ≤ n, n ^ n * quantLogMultiplicityConstant n * K * (n * L) ^ r < T ^ (r + 1) * S := by
  dsimp only
  obtain ⟨_, _, _, hTn, hTr, _, _⟩ := fixed_base_interpolation_integer_parameters n A Q C k hn hA hQA hQ hk
  have hposA : 0 < A := by omega
  have hposQ : 0 < Q := hposA.trans_le hQA
  have hposK : 0 < A ^ n * Q ^ n * k := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hposA) (Nat.pow_pos hposQ)) hk
  have hposL : 0 < A * Q ^ (n - 1) := Nat.mul_pos hposA (Nat.pow_pos hposQ)
  have hbound r (hr : r ≤ n) :
      n ^ n * quantLogMultiplicityConstant n * (A ^ n * Q ^ n * k) * (n * (A * Q ^ (n - 1))) ^ r <
        C * (A ^ n * Q ^ n * k) * (A * Q ^ (n - 1)) ^ r := by
    rw [mul_pow]
    calc
      _ = (n ^ n * n ^ r * quantLogMultiplicityConstant n) * (A ^ n * Q ^ n * k) *
          (A * Q ^ (n - 1)) ^ r := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
          ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hr))).trans_lt hC)
          hposK) (Nat.pow_pos hposL)
  exact ⟨(hbound n le_rfl).trans_le hTn.ge, fun r hr => (hbound r hr).trans_le (hTr r)⟩



end Erdos269Proof

end

/- Inlined local module QuantLogCharacterHeight. -/
section


/-! Recovering bounded character generators from quotient-coordinate minors. -/

namespace Erdos269Proof

open Matrix

/-- Integral relations obtained by adjoining a single nonpivot column. -/
noncomputable def quotientCharacterRelation {d : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Matrix (Fin d) (Fin d ⊕ ι) ℤ) (j : ι) : (Fin d ⊕ ι) → ℤ :=
  let P := A.submatrix id Sum.inl
  Sum.elim (fun k => -Matrix.cramer P (fun i => A i (.inr j)) k)
    (fun k => if k = j then P.det else 0)

theorem quotient_characterRelation_mulVec {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin d) (Fin d ⊕ ι) ℤ) (j : ι) :
    A *ᵥ quotientCharacterRelation A j = 0 := by
  funext i
  let P := A.submatrix id Sum.inl
  have h := congrFun (Matrix.mulVec_cramer P (fun i => A i (.inr j))) i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
    Pi.smul_apply, smul_eq_mul, P] at h
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, quotientCharacterRelation,
    Sum.elim_inl, Sum.elim_inr, mul_neg, Finset.sum_neg_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply, h]
  ring

theorem quotient_characterRelation_height {d : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Matrix (Fin d) (Fin d ⊕ ι) ℤ) {H : ℤ} (hH : 0 ≤ H)
    (hminors : ∀ f : Fin d → Fin d ⊕ ι, |(A.submatrix id f).det| ≤ H) :
    ∀ j k, |quotientCharacterRelation A j k| ≤ H := by
  intro j k
  cases k with
  | inl k =>
    have hcol : (A.submatrix id Sum.inl).updateCol k (fun i => A i (.inr j)) =
        A.submatrix id (Function.update Sum.inl k (.inr j)) := by
      ext i l
      by_cases h : l = k <;> simp [Matrix.updateCol, h]
    simpa only [quotientCharacterRelation, Sum.elim_inl, abs_neg, Matrix.cramer_apply, hcol]
      using hminors (Function.update Sum.inl k (.inr j))
  | inr k =>
    by_cases h : k = j
    · simpa [quotientCharacterRelation, h] using hminors Sum.inl
    · simpa [quotientCharacterRelation, h] using hH

theorem quotient_characterRelation_span {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin d) (Fin d ⊕ ι) ℤ) (hdet : (A.submatrix id Sum.inl).det ≠ 0) :
    Submodule.span ℚ (Set.range fun j : ι =>
      fun k => (quotientCharacterRelation A j k : ℚ)) =
      (A.map (Int.castRingHom ℚ)).mulVecLin.ker := by
  let AQ := A.map (Int.castRingHom ℚ)
  let P := AQ.submatrix id Sum.inl
  let D : ℚ := (A.submatrix id Sum.inl).det
  let g (j : ι) (k : Fin d ⊕ ι) : ℚ := quotientCharacterRelation A j k
  have hD : D ≠ 0 := by exact Int.cast_ne_zero.mpr hdet
  have hd : P.det = D := by
    change ((A.submatrix id Sum.inl).map (Int.castRingHom ℚ)).det = D
    exact ((Int.castRingHom ℚ).map_det _).symm
  have htail (j k : ι) : g j (.inr k) = if k = j then D else 0 := by
    by_cases h : k = j <;> simp [g, quotientCharacterRelation, D, h]
  have hg (j : ι) : AQ.mulVecLin (g j) = 0 := by
    funext i
    have h := (Int.castRingHom ℚ).map_mulVec A (quotientCharacterRelation A j) i
    rw [quotient_characterRelation_mulVec] at h
    change (0 : ℚ) = (AQ *ᵥ g j) i at h
    exact h.symm
  change Submodule.span ℚ (Set.range g) = AQ.mulVecLin.ker
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact hg j
  · intro x hx
    change AQ.mulVecLin x = 0 at hx
    let y := ∑ j : ι, (x (.inr j) / D) • g j
    have hy : AQ.mulVecLin y = 0 := by
      simp [y, map_smul, hg]
    have ht (k : ι) : y (.inr k) = x (.inr k) := by
      simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, htail,
        mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact div_mul_cancel₀ _ hD
    have hp : P *ᵥ (fun i => x (.inl i)) = P *ᵥ (fun i => y (.inl i)) := by
      funext i
      have hxy := congrFun (hx.trans hy.symm) i
      change (AQ *ᵥ x) i = (AQ *ᵥ y) i at hxy
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ht] at hxy
      exact add_right_cancel hxy
    have hp' := Matrix.mulVec_injective_of_det_ne_zero (hd ▸ hD) hp
    have hxy : x = y := by
      funext i
      cases i with
      | inl i => exact congrFun hp' i
      | inr i => exact (ht i).symm
    rw [hxy]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem quotient_coordinate_index_eq_maximal_minor {d : ℕ} (P : Matrix (Fin d) (Fin d) ℤ)
    (hdet : P.det ≠ 0) :
    Nat.card ((Fin d → ℤ) ⧸ P.mulVecLin.range) = P.det.natAbs := by
  let F := P.mulVecLin
  let e := LinearEquiv.ofInjective F (Matrix.mulVec_injective_of_det_ne_zero hdet)
  have he : F.range.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e.toAddEquiv : _ →+ _) = F := by
    ext x i
    rfl
  have h := Submodule.natAbs_det_equiv F.range e.toAddEquiv
  rw [he, show LinearMap.det F = P.det from LinearMap.det_toLin' P] at h
  exact h.symm

/-- There are finitely many rational kernels with a uniform maximal-minor bound
in this quotient-coordinate chart. -/
theorem finite_bounded_quotient_character_spans {d : ℕ} {ι : Type*} [Fintype ι]
    (H : ℤ) : {U : Submodule ℚ ((Fin d ⊕ ι) → ℚ) |
      ∃ (g : ι → Fin d ⊕ ι → ℤ), (∀ j k, |g j k| ≤ H) ∧
        U = Submodule.span ℚ (Set.range fun j => fun k => (g j k : ℚ))}.Finite := by
  classical
  let G := ι → Fin d ⊕ ι → ↥(Finset.Icc (-H) H)
  let S (g : G) : Submodule ℚ ((Fin d ⊕ ι) → ℚ) :=
    Submodule.span ℚ (Set.range fun j : ι => fun k => ((g j k : ℤ) : ℚ))
  refine (Set.finite_range S).subset ?_
  rintro U ⟨g, hg, hU⟩
  refine ⟨fun j k => ⟨g j k, Finset.mem_Icc.mpr (abs_le.mp (hg j k))⟩, hU.symm⟩

end Erdos269Proof

end

/- Inlined local module QuantLogCharacterGrid. -/
section


/-! Exponent grids realizing every coset of a quotient-coordinate maximal minor. -/

namespace Erdos269Proof

open Finset Matrix

def characterExponentLength {ι : Type*} [Fintype ι] (u : ι → ℤ) : ℕ := ∑ j, (u j).natAbs

private theorem characterExponentLength_add_le {ι : Type*} [Fintype ι] (u v : ι → ℤ) :
    characterExponentLength (u + v) ≤ characterExponentLength u + characterExponentLength v := by
  rw [characterExponentLength, characterExponentLength, characterExponentLength, ← sum_add_distrib]
  exact sum_le_sum fun j _ => Int.natAbs_add_le (u j) (v j)

private theorem characterExponentLength_sum_le {ι κ : Type*} [Fintype ι]
    (s : Finset κ) (u : κ → ι → ℤ) :
    characterExponentLength (∑ k ∈ s, u k) ≤ ∑ k ∈ s, characterExponentLength (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [characterExponentLength]
  | insert k s hk ih =>
    rw [sum_insert hk, sum_insert hk]
    exact (characterExponentLength_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem characterExponentLength_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (x : ℕ) : characterExponentLength ((x : ℤ) • Pi.single j (1 : ℤ)) = x := by
  simp [characterExponentLength, Pi.single_apply, apply_ite]

/-- In a quotient lattice with coordinate matrix `A`, each maximal minor
of size `m` supplies `m * (L + 1)^d` distinct characters of length `O(1) + d*L`. -/
theorem quotient_character_grids {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin d) ι ℤ) (hA : Function.Surjective A.mulVec) (pivot : Fin d → ι)
    (hdet : (A.submatrix id pivot).det ≠ 0) :
    ∃ C : ℕ, ∀ L : ℕ, ∃ grid :
        (Fin (A.submatrix id pivot).det.natAbs × (Fin d → Fin (L + 1))) → (ι → ℤ),
      (Function.Injective fun a => A *ᵥ grid a) ∧
      ∀ a, characterExponentLength (grid a) ≤ C + d * L := by
  classical
  let P := A.submatrix id pivot
  let q := P.mulVecLin.range.mkQ
  let n := P.det.natAbs
  have hcard : Nat.card ((Fin d → ℤ) ⧸ P.mulVecLin.range) = n :=
    quotient_coordinate_index_eq_maximal_minor P hdet
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hdet
  let : Finite ((Fin d → ℤ) ⧸ P.mulVecLin.range) := Nat.finite_of_card_ne_zero (hcard ▸ hn)
  let : Fintype ((Fin d → ℤ) ⧸ P.mulVecLin.range) := Fintype.ofFinite _
  let index : Fin n ≃ ((Fin d → ℤ) ⧸ P.mulVecLin.range) :=
    (Fintype.equivFinOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hcard)).symm
  have hrep (k : Fin n) : ∃ z : ι → ℤ, q (A *ᵥ z) = index k :=
    P.mulVecLin.range.mkQ_surjective.comp hA (index k)
  choose rep hrep using hrep
  let C := ∑ k, characterExponentLength (rep k)
  refine ⟨C, fun L => ?_⟩
  let z (v : Fin d → Fin (L + 1)) (i : Fin d) : ℤ := (v i).val
  let shift (v : Fin d → Fin (L + 1)) : ι → ℤ :=
    ∑ k : Fin d, z v k • Pi.single (pivot k) (1 : ℤ)
  let grid (a : Fin n × (Fin d → Fin (L + 1))) := rep a.1 + shift a.2
  have hshift (v : Fin d → Fin (L + 1)) : A *ᵥ shift v = P *ᵥ z v := by
    change A.mulVecLin (∑ k : Fin d, z v k • Pi.single (pivot k) (1 : ℤ)) = _
    rw [map_sum]
    funext i
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mulVec, dotProduct, P,
      Matrix.submatrix_apply, id_eq]
    exact sum_congr rfl fun k _ => mul_comm _ _
  have hpart (a : Fin n × (Fin d → Fin (L + 1))) :
      A *ᵥ grid a = A *ᵥ rep a.1 + P *ᵥ z a.2 := by
    change A *ᵥ (rep a.1 + shift a.2) = _
    rw [Matrix.mulVec_add, hshift]
  have hq (v : Fin d → Fin (L + 1)) : q (P *ᵥ z v) = 0 := by
    change P.mulVecLin.range.mkQ (P.mulVecLin (z v)) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact LinearMap.mem_range_self _ _
  refine ⟨grid, ?_, ?_⟩
  · intro a b hab
    change A *ᵥ grid a = A *ᵥ grid b at hab
    rw [hpart, hpart] at hab
    have hi := congrArg q hab
    rw [map_add, map_add, hq, hq, add_zero, add_zero, hrep, hrep] at hi
    have h1 : a.1 = b.1 := index.injective hi
    rw [h1] at hab
    have hz := Matrix.mulVec_injective_of_det_ne_zero hdet (add_left_cancel hab)
    refine Prod.ext h1 (funext fun k => Fin.ext ?_)
    have hk := congrFun hz k
    dsimp [z] at hk
    exact_mod_cast hk
  · intro a
    have hbase : characterExponentLength (rep a.1) ≤ C := by
      exact single_le_sum (f := fun k => characterExponentLength (rep k))
        (fun _ _ => Nat.zero_le _) (mem_univ a.1)
    have hstep : characterExponentLength (shift a.2) ≤ d * L := by
      dsimp only [shift]
      refine (characterExponentLength_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _k : Fin d, L := sum_le_sum fun k _ => by
          rw [characterExponentLength_single]
          exact Nat.le_of_lt_succ (a.2 k).isLt
        _ = _ := by simp
    exact (characterExponentLength_add_le _ _).trans (Nat.add_le_add hbase hstep)

end Erdos269Proof

end

/- Inlined local module QuantLogCharacterMonomials. -/
section


/-! Signed character monomials and their independent restrictions. -/

namespace Erdos269Proof

open Finset MvPolynomial

noncomputable def signedCharacterExponents {ι : Type*} [Fintype ι] (v : ι → ℤ) :
    (ι ⊕ ι) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun i => (v i).toNat) (fun i => (-v i).toNat))

theorem signed_character_exponent_total {ι : Type*} [Fintype ι] (v : ι → ℤ) :
    ∑ j, signedCharacterExponents v j = characterExponentLength v := by
  unfold signedCharacterExponents characterExponentLength
  rw [Finsupp.coe_equivFunOnFinite_symm, Fintype.sum_sum_type, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => Int.toNat_add_toNat_neg_eq_natAbs _

def latticeCharacter {ι K : Type*} [Fintype ι] [CommRing K] (v : ι → ℤ) : (ι → Kˣ) →* K where
  toFun u := ↑(∏ i, u i ^ v i : Kˣ)
  map_one' := by simp
  map_mul' u w := by
    simp [mul_zpow, Finset.prod_mul_distrib]

theorem eval_signed_character_monomial {ι K : Type*} [Fintype ι] [CommRing K]
    (v : ι → ℤ) (u : ι → Kˣ) :
    MvPolynomial.eval (Sum.elim (fun j => (u j : K)) (fun j => (↑((u j)⁻¹) : K)))
      (MvPolynomial.monomial (signedCharacterExponents v) (1 : K)) = latticeCharacter v u := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  unfold signedCharacterExponents
  rw [Finsupp.coe_equivFunOnFinite_symm, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  change (∏ j, (u j : K) ^ (v j).toNat * (↑((u j)⁻¹) : K) ^ (-v j).toNat) =
    ↑(∏ j, u j ^ v j : Kˣ)
  rw [Units.coe_prod]
  apply prod_congr rfl
  intro j _
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  have h : ((v j).toNat : ℤ) - ((-v j).toNat : ℤ) = v j := by omega
  have heq : u j ^ v j = u j ^ (v j).toNat * (u j ^ (-v j).toNat)⁻¹ := by
    calc
      u j ^ v j = u j ^ (((v j).toNat : ℤ) - ((-v j).toNat : ℤ)) := congrArg (u j ^ ·) h.symm
      _ = _ := by rw [zpow_sub, zpow_natCast, zpow_natCast]
  rw [inv_pow]
  exact heq.symm

/-- A separated family of lattice characters gives independent restrictions
of its signed Laurent monomials. -/
theorem linearIndependent_restricted_signed_character_monomials {ι κ K : Type*}
    [Fintype ι] [CommRing K] [IsDomain K] (G : Subgroup (ι → Kˣ)) (v : κ → ι → ℤ)
    (hsep : ∀ i j, i ≠ j → ∃ u : G, latticeCharacter (v i) u.val ≠ latticeCharacter (v j) u.val) :
    LinearIndependent K (fun i : κ => fun u : G =>
      MvPolynomial.eval (Sum.elim (fun j => (u.val j : K)) (fun j => (↑((u.val j)⁻¹) : K)))
        (MvPolynomial.monomial (signedCharacterExponents (v i)) (1 : K))) := by
  let χ (i : κ) : G →* K := (latticeCharacter (v i)).comp G.subtype
  have hi : Function.Injective χ := by
    intro i j h
    by_contra hne
    obtain ⟨u, hu⟩ := hsep i j hne
    exact hu (congrArg (fun f : G →* K => f u) h)
  have h := (linearIndependent_monoidHom G K).comp χ hi
  simp_rw [eval_signed_character_monomial]
  exact h

end Erdos269Proof

end

/- Inlined local module QuantLogCharacterSeparation. -/
section


/-! Distinct integral quotient characters separate on their complex torus. -/

namespace Erdos269Proof

open Finset
open Matrix hiding inv_zpow zpow_add zpow_mul

def quotientCharacterTorus {d : ℕ} {ι K : Type*} [Fintype ι] [CommRing K]
    (A : Matrix (Fin d) ι ℤ) : Subgroup (ι → Kˣ) where
  carrier := {u | ∀ x : ι → ℤ, A *ᵥ x = 0 → ∏ j, u j ^ x j = 1}
  one_mem' := by simp
  mul_mem' := by
    intro u v hu hv x hx
    simp [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib, hu x hx, hv x hx]
  inv_mem' := by
    intro u hu x hx
    simp only [Pi.inv_apply, inv_zpow, Finset.prod_inv_distrib, hu x hx, inv_one]

private theorem prod_zpow_eq_zpow_sum {ι G : Type*} [CommGroup G]
    (s : Finset ι) (u : G) (e : ι → ℤ) : (∏ i ∈ s, u ^ e i) = u ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add]

private theorem complex_two_zpow_injective : Function.Injective (fun n : ℤ => (2 : ℂ) ^ n) := by
  intro x y h
  have h' : (((2 : ℝ) ^ x : ℝ) : ℂ) = (((2 : ℝ) ^ y : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using h
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    (Complex.ofReal_injective h')

theorem quotient_character_torus_separates {d : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin d) ι ℤ) {x y : ι → ℤ} (hxy : A *ᵥ x ≠ A *ᵥ y) :
    ∃ u : quotientCharacterTorus (K := ℂ) A, latticeCharacter x u.val ≠ latticeCharacter y u.val := by
  obtain ⟨i, hi⟩ : ∃ i, (A *ᵥ x) i ≠ (A *ᵥ y) i := by
    by_contra! h
    exact hxy (funext h)
  let two : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
  let u (j : ι) := two ^ A i j
  have hprod (z : ι → ℤ) : (∏ j, u j ^ z j) = two ^ (A *ᵥ z) i := by
    simp only [u, ← zpow_mul, prod_zpow_eq_zpow_sum, Matrix.mulVec, dotProduct]
  have hu : u ∈ quotientCharacterTorus (K := ℂ) A := by
    intro z hz
    rw [hprod, hz, Pi.zero_apply, zpow_zero]
  refine ⟨⟨u, hu⟩, ?_⟩
  intro h
  change (↑(∏ j, u j ^ x j) : ℂ) = ↑(∏ j, u j ^ y j) at h
  rw [hprod, hprod, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at h
  exact hi (complex_two_zpow_injective h)

/-- The quotient grids yield independent Laurent monomial restrictions on
the torus, with the sum of the signed exponent degrees bounded uniformly. -/
theorem quotient_character_monomial_grids {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin d) ι ℤ) (hA : Function.Surjective A.mulVec) (pivot : Fin d → ι)
    (hdet : (A.submatrix id pivot).det ≠ 0) :
    ∃ C : ℕ, ∀ L : ℕ, ∃ v : (Fin (A.submatrix id pivot).det.natAbs × (Fin d → Fin (L + 1))) → (ι → ℤ),
      (∀ i, ∑ j, signedCharacterExponents (v i) j ≤ C + d * L) ∧
      LinearIndependent ℂ (fun i => fun u : quotientCharacterTorus (K := ℂ) A =>
        MvPolynomial.eval (Sum.elim (fun j => (u.val j : ℂ)) (fun j => (↑((u.val j)⁻¹) : ℂ)))
          (MvPolynomial.monomial (signedCharacterExponents (v i)) (1 : ℂ))) := by
  obtain ⟨C, hC⟩ := quotient_character_grids A hA pivot hdet
  refine ⟨C, fun L => ?_⟩
  obtain ⟨v, hv, hbound⟩ := hC L
  refine ⟨v, fun i => ?_, ?_⟩
  · rw [signed_character_exponent_total]
    exact hbound i
  · exact linearIndependent_restricted_signed_character_monomials _ v fun i j hij =>
      quotient_character_torus_separates A (hv.ne hij)

end Erdos269Proof

end

/- Inlined local module QuantLogCharacterHilbert. -/
section



/-! The Hilbert function lower bound of the embedded quotient torus. -/

namespace Erdos269Proof

open Finset Matrix Module MvPolynomial

noncomputable def quotientTorusRestrict {d : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin d) ι ℤ) : MvPolynomial (ι ⊕ ι) ℂ →ₗ[ℂ]
      quotientCharacterTorus (K := ℂ) A → ℂ where
  toFun P u := MvPolynomial.eval
    (Sum.elim (fun j => (u.val j : ℂ)) (fun j => (↑((u.val j)⁻¹) : ℂ))) P
  map_add' P Q := by funext u; simp
  map_smul' c P := by funext u; simp

noncomputable def quotientTorusHilbertFunction {d : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin d) ι ℤ) (t : ℕ) : ℕ :=
  finrank ℂ ((MvPolynomial.restrictTotalDegree (ι ⊕ ι) ℂ t).map (quotientTorusRestrict A))

theorem quotient_torus_hilbert_grid_bound {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin d) ι ℤ) (hA : Function.Surjective A.mulVec) (pivot : Fin d → ι)
    (hdet : (A.submatrix id pivot).det ≠ 0) :
    ∃ C : ℕ, ∀ L t : ℕ, C + d * L ≤ t →
      (A.submatrix id pivot).det.natAbs * (L + 1) ^ d ≤ quotientTorusHilbertFunction A t := by
  classical
  obtain ⟨C, hC⟩ := quotient_character_monomial_grids A hA pivot hdet
  refine ⟨C, fun L t ht => ?_⟩
  obtain ⟨v, hv, hind⟩ := hC L
  let I := Fin (A.submatrix id pivot).det.natAbs × (Fin d → Fin (L + 1))
  let P (i : I) := MvPolynomial.monomial (signedCharacterExponents (v i)) (1 : ℂ)
  let V := MvPolynomial.restrictTotalDegree (ι ⊕ ι) ℂ t
  let S := V.map (quotientTorusRestrict A)
  have hp (i : I) : P i ∈ V := by
    apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    have hh := MvPolynomial.totalDegree_monomial_le (signedCharacterExponents (v i)) (1 : ℂ)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hh
    exact hh.trans ((hv i).trans ht)
  let rows (i : I) : S := ⟨quotientTorusRestrict A (P i), ⟨P i, hp i, rfl⟩⟩
  have hlin : LinearIndependent ℂ rows := by
    apply LinearIndependent.of_comp S.subtype
    exact hind
  have hcard := hlin.fintype_card_le_finrank
  simpa [I, S, V, quotientTorusHilbertFunction, Fintype.card_fun] using hcard

theorem quotient_torus_hilbert_polynomial_growth {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin d) ι ℤ) (hA : Function.Surjective A.mulVec) (pivot : Fin d → ι)
    (hdet : (A.submatrix id pivot).det ≠ 0) (hd : 0 < d) :
    ∀ᶠ t : ℕ in Filter.atTop,
      (A.submatrix id pivot).det.natAbs * t ^ d ≤ (2 * d) ^ d * quotientTorusHilbertFunction A t := by
  obtain ⟨_, hgrid⟩ := quotient_torus_hilbert_grid_bound A hA pivot hdet
  exact character_grid_polynomial_growth hd _ hgrid

end Erdos269Proof

end

/- Inlined local module QuantLogCharacterQuotient. -/
section


/-! Integral quotient coordinates for a rational character subspace. -/

namespace Erdos269Proof

open Matrix Module

private def characterIntCast {n : ℕ} : (Fin n → ℤ) →ₗ[ℤ] Fin n → ℚ :=
  LinearMap.pi fun i => (Int.castAddHom ℚ).toIntLinearMap ∘ₗ LinearMap.proj i

/-- The torsion-free quotient by the integral points of `U`, represented by a
surjective integer matrix whose rational kernel is exactly `U`. -/
theorem rational_character_quotient_coordinates {n : ℕ} (U : Submodule ℚ (Fin n → ℚ)) :
    ∃ d : ℕ, ∃ A : Matrix (Fin d) (Fin n) ℤ,
      Function.Surjective A.mulVec ∧ (A.map (Int.castRingHom ℚ)).mulVecLin.ker = U := by
  let F := U.mkQ.restrictScalars ℤ ∘ₗ (characterIntCast (n := n))
  let Q := F.range
  let : IsTorsionFree ℤ ((Fin n → ℚ) ⧸ U) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro z x h
    by_cases hz : z = 0
    · exact Or.inl hz
    · have hx : (z : ℚ) • x = 0 := by simpa only [Int.cast_smul_eq_zsmul] using h
      exact Or.inr ((smul_eq_zero.mp hx).resolve_left (Int.cast_ne_zero.mpr hz))
  let : Module.Finite ℤ Q := Module.Finite.range F
  let d := finrank ℤ Q
  let b := Module.finBasis ℤ Q
  let G : (Fin n → ℤ) →ₗ[ℤ] Fin d → ℤ := b.equivFun.toLinearMap ∘ₗ F.rangeRestrict
  let A := LinearMap.toMatrix' G
  let AQ := A.map (Int.castRingHom ℚ)
  have hG : Function.Surjective G := b.equivFun.surjective.comp
    (LinearMap.range_eq_top.mp F.range_rangeRestrict)
  have hmul (x : Fin n → ℤ) : A *ᵥ x = G x := LinearMap.toMatrix'_mulVec G x
  have hkerInt (x : Fin n → ℤ) : A *ᵥ x = 0 ↔ (fun i => (x i : ℚ)) ∈ U := by
    rw [hmul x]
    have hzero : G x = 0 ↔ F x = 0 := by
      change b.equivFun (F.rangeRestrict x) = 0 ↔ F x = 0
      rw [← map_zero b.equivFun, b.equivFun.injective.eq_iff]
      exact Subtype.ext_iff
    rw [hzero]
    change U.mkQ (characterIntCast x) = 0 ↔ _
    simp only [← LinearMap.mem_ker, Submodule.ker_mkQ]
    rfl
  have hkerCast (x : Fin n → ℤ) : AQ.mulVecLin (fun i => (x i : ℚ)) = 0 ↔
      (fun i => (x i : ℚ)) ∈ U := by
    rw [← hkerInt x]
    constructor
    · intro h
      funext i
      have hmap := (Int.castRingHom ℚ).map_mulVec A x i
      change ((A *ᵥ x) i : ℚ) = (AQ.mulVecLin (fun i => (x i : ℚ))) i at hmap
      rw [h, Pi.zero_apply] at hmap
      exact Int.cast_eq_zero.mp hmap
    · intro h
      funext i
      have hmap := (Int.castRingHom ℚ).map_mulVec A x i
      change ((A *ᵥ x) i : ℚ) = (AQ.mulVecLin (fun i => (x i : ℚ))) i at hmap
      rw [h, Pi.zero_apply, Int.cast_zero] at hmap
      exact hmap.symm
  refine ⟨d, A, fun y => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hG y
    exact ⟨x, (hmul x).trans hx⟩
  · ext x
    change AQ.mulVecLin x = 0 ↔ x ∈ U
    obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
    choose z hz using hD
    have hDnonzero : ((D : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp D.property)
    have heq : (fun i => (z i : ℚ)) = ((D : ℤ) : ℚ) • x := by
      funext i
      exact hz i
    have hh := hkerCast z
    rw [heq, map_smul] at hh
    constructor
    · intro h
      have hmem := hh.mp (by rw [h, smul_zero])
      have := U.smul_mem (((D : ℤ) : ℚ)⁻¹) hmem
      simpa only [smul_smul, inv_mul_cancel₀ hDnonzero, one_smul] using this
    · intro h
      exact (smul_eq_zero.mp (hh.mpr (U.smul_mem _ h))).resolve_left hDnonzero

end Erdos269Proof

end

/- Inlined local module QuantLogCharacterRank. -/
section


/-! Rank and maximal minors of the integral quotient coordinates. -/

namespace Erdos269Proof

open Finset Matrix Module

private theorem rational_mulVec_surjective_of_integral {d n : ℕ}
    (A : Matrix (Fin d) (Fin n) ℤ) (hA : Function.Surjective A.mulVec) :
    Function.Surjective (A.map (Int.castRingHom ℚ)).mulVecLin := by
  let AQ := A.map (Int.castRingHom ℚ)
  apply LinearMap.range_eq_top.mp
  apply le_antisymm le_top
  rw [← (Pi.basisFun ℚ (Fin d)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  obtain ⟨x, hx⟩ := hA (Pi.single j (1 : ℤ))
  refine ⟨fun i => (x i : ℚ), ?_⟩
  funext i
  have h := (Int.castRingHom ℚ).map_mulVec A x i
  rw [hx] at h
  change (((Pi.single j (1 : ℤ) : Fin d → ℤ) i : ℤ) : ℚ) = (AQ *ᵥ fun k => (x k : ℚ)) i at h
  rw [Matrix.mulVecLin_apply, Pi.basisFun_apply]
  change (AQ *ᵥ fun k => (x k : ℚ)) i = (Pi.single j (1 : ℚ) : Fin d → ℚ) i
  rw [← h]
  by_cases hi : i = j <;> simp [Pi.single_apply, hi]

theorem integral_quotient_has_maximal_minor {d n : ℕ}
    (A : Matrix (Fin d) (Fin n) ℤ) (hA : Function.Surjective A.mulVec) :
    ∃ pivot : Fin d → Fin n, (A.submatrix id pivot).det ≠ 0 := by
  classical
  let AQ := A.map (Int.castRingHom ℚ)
  have hspan : Submodule.span ℚ (Set.range AQ.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.mpr (rational_mulVec_surjective_of_integral A hA)
  obtain ⟨κ, a, ha, haSpan, hlin⟩ := exists_linearIndependent' ℚ AQ.col
  let : Fintype κ := Fintype.ofInjective a ha
  have hcard := finrank_span_eq_card hlin
  rw [haSpan, hspan, finrank_top, Module.finrank_fin_fun] at hcard
  let e : Fin d ≃ κ := (Fintype.equivFinOfCardEq hcard.symm).symm
  refine ⟨a ∘ e, ?_⟩
  let P := AQ.submatrix id (a ∘ e)
  have hp : LinearIndependent ℚ P.col := hlin.comp e e.injective
  have hunit : IsUnit P.det := (P.isUnit_iff_isUnit_det).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hp)
  intro hz
  apply hunit.ne_zero
  have hm := (Int.castRingHom ℚ).map_det (A.submatrix id (a ∘ e))
  rw [hz, map_zero] at hm
  exact hm.symm

theorem rational_character_quotient_rank_coordinates {n : ℕ} (U : Submodule ℚ (Fin n → ℚ)) :
    ∃ d : ℕ, ∃ A : Matrix (Fin d) (Fin n) ℤ,
      d + finrank ℚ U = n ∧ Function.Surjective A.mulVec ∧
      (A.map (Int.castRingHom ℚ)).mulVecLin.ker = U ∧
      ∃ pivot : Fin d → Fin n, (A.submatrix id pivot).det ≠ 0 := by
  obtain ⟨d, A, hA, hker⟩ := rational_character_quotient_coordinates U
  let AQ := A.map (Int.castRingHom ℚ)
  have hdim := LinearMap.finrank_range_add_finrank_ker AQ.mulVecLin
  rw [LinearMap.range_eq_top.mpr (rational_mulVec_surjective_of_integral A hA), hker,
    finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hdim
  exact ⟨d, A, hdim, hA, hker, integral_quotient_has_maximal_minor A hA⟩

end Erdos269Proof

end

/- Inlined local module QuantLogStrongSixHilbert. -/
section




/-! Comparison of the concrete quotient-torus count with StrongSix degree. -/

namespace Erdos269Proof

open Finset Matrix Module MvPolynomial StrongSix.M2 StrongSix.Thm1

private theorem int_mulVec_zero_of_mem_character_kernel {n d : ℕ}
    (A : Matrix (Fin d) (Fin n) ℤ) (U : Submodule ℚ (Fin n → ℚ))
    (hker : (A.map (Int.castRingHom ℚ)).mulVecLin.ker = U)
    (x : Fin n → ℤ) (hx : (fun i => (x i : ℚ)) ∈ U) : A *ᵥ x = 0 := by
  rw [← hker] at hx
  change (A.map (Int.castRingHom ℚ)).mulVecLin (fun i => (x i : ℚ)) = 0 at hx
  funext i
  have h := (Int.castRingHom ℚ).map_mulVec A x i
  change ((A *ᵥ x) i : ℚ) = ((A.map (Int.castRingHom ℚ)).mulVecLin (fun j => (x j : ℚ))) i at h
  rw [hx, Pi.zero_apply] at h
  exact Int.cast_eq_zero.mp h

private theorem rename_torus_totalDegree_mem_FLE {n : ℕ} (D0 D1 t : ℕ) (hD1 : 1 ≤ D1)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin n ⊕ Fin n) ℂ t) :
    (MvPolynomial.rename (Sum.inr : Fin n ⊕ Fin n → V3 1 n) P) ∈ FLE ℂ blk (t • ![D0, D1]) := by
  classical
  have htotal := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP
  rw [FLE, mem_restrictSupport_iff, support_rename_of_injective Sum.inr_injective]
  intro m hm
  obtain ⟨m', hm', rfl⟩ := mem_image.mp hm
  have hleft (i : Fin 1) : Finsupp.mapDomain (Sum.inr : Fin n ⊕ Fin n → V3 1 n) m' (.inl i) = 0 :=
    Finsupp.mapDomain_of_notMem_range m' _ (by simp)
  have hright (i : Fin n ⊕ Fin n) :
      Finsupp.mapDomain (Sum.inr : Fin n ⊕ Fin n → V3 1 n) m' (.inr i) = m' i :=
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective m' i
  change ∀ b, bdeg blk (Finsupp.mapDomain (Sum.inr : Fin n ⊕ Fin n → V3 1 n) m') b ≤
    (t • ![D0, D1]) b
  intro b
  rw [smul_D, bdeg, Fintype.sum_sum_type]
  fin_cases b
  · simp [blk, hleft]
  · have hs := MvPolynomial.le_totalDegree hm'
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hs
    simpa [blk, hleft, hright] using (hs.trans htotal).trans (Nat.le_mul_of_pos_right t hD1)

theorem quotient_torus_hilbert_le_strongSix_hfun {n d : ℕ}
    (A : Matrix (Fin d) (Fin n) ℤ) (U : Submodule ℚ (Fin n → ℚ))
    (hker : (A.map (Int.castRingHom ℚ)).mulVecLin.ker = U)
    (D0 D1 t : ℕ) (hD1 : 1 ≤ D1) :
    quotientTorusHilbertFunction A t ≤
      hfun blk ![D0, D1] ℂ (vanish (prodSet (⊥ : Submodule ℂ (Fin 1 → ℂ)) (lsat U))) t := by
  classical
  let G := quotientCharacterTorus (K := ℂ) A
  let E := prodSet (⊥ : Submodule ℂ (Fin 1 → ℂ)) (lsat U)
  let θ (u : G) : GPt ℂ 1 n := (0, u.val)
  have hθ (u : G) : θ u ∈ E := by
    refine ⟨Submodule.zero_mem _, fun x hx => ?_⟩
    have hxu := int_mulVec_zero_of_mem_character_kernel A U hker x hx
    rw [chr_eq_units]
    exact congrArg (fun v : ℂˣ => (v : ℂ)) (u.property x hxu)
  let π := LinearMap.funLeft ℂ ℂ θ
  let V := MvPolynomial.restrictTotalDegree (Fin n ⊕ Fin n) ℂ t
  let W := (FLE ℂ blk (t • ![D0, D1])).map (restrE E)
  letI := finiteDimensional_FLE ℂ (blk (d0 := 1) (d1 := n)) (t • ![D0, D1])
  have hle : V.map (quotientTorusRestrict A) ≤ W.map π := by
    rintro _ ⟨P, hP, rfl⟩
    let P' := MvPolynomial.rename (Sum.inr : Fin n ⊕ Fin n → V3 1 n) P
    refine ⟨restrE E P', ⟨P', rename_torus_totalDegree_mem_FLE D0 D1 t hD1 P hP, rfl⟩, ?_⟩
    funext u
    change restrE E P' (θ u) = _
    rw [restrE_apply, ite_eq_left (hθ u)]
    exact eval_rename _ _ _
  rw [hfun_vanish_eq]
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le π W)

/-- A maximal minor's absolute value is bounded by the stabilizer degree. -/
theorem quotient_coordinate_minor_bounded_by_stabilizer_degree {n d : ℕ}
    (A : Matrix (Fin d) (Fin n) ℤ) (U : Submodule ℚ (Fin n → ℚ))
    (hker : (A.map (Int.castRingHom ℚ)).mulVecLin.ker = U)
    (hd : d + finrank ℚ U = n) (hA : Function.Surjective A.mulVec)
    (pivot : Fin d → Fin n) (hdet : (A.submatrix id pivot).det ≠ 0)
    (D0 D1 : ℕ) (hD0 : 1 ≤ D0) (hD1 : 1 ≤ D1) :
    let I := vanish (prodSet (⊥ : Submodule ℂ (Fin 1 → ℂ)) (lsat U))
    (((A.submatrix id pivot).det.natAbs * d.factorial : ℕ) : ℤ) ≤
      (((2 * d) ^ d : ℕ) : ℤ) * (hdata blk ![D0, D1] ℂ I).2 := by
  let I := vanish (prodSet (⊥ : Submodule ℂ (Fin 1 → ℂ)) (lsat U))
  let m := (A.submatrix id pivot).det.natAbs
  have hm : m ≠ 0 := Int.natAbs_ne_zero.mpr hdet
  have hI : I ≠ ⊤ := one_notMem_vanish ⟨_, zero_mem_prodSet _ _⟩
  have hdim := (hdata_prodSet (K := ℂ) (⊥ : Submodule ℂ (Fin 1 → ℂ)) U hD0 hD1).1
  simp only [finrank_bot, zero_add] at hdim
  change (hdata blk ![D0, D1] ℂ I).1 = n - finrank ℚ U at hdim
  have hdim' : (hdata blk ![D0, D1] ℂ I).1 = d := by omega
  change ((m * d.factorial : ℕ) : ℤ) ≤ (((2 * d) ^ d : ℕ) : ℤ) * (hdata blk ![D0, D1] ℂ I).2
  by_cases hdz : d = 0
  · clear hdim hdim'
    subst d
    have hminor : (A.submatrix id pivot).det = 1 := Matrix.det_isEmpty
    have hpos := hdata_pos blk ![D0, D1] ℂ hI
    dsimp only [m]
    rw [hminor]
    simp only [Int.natAbs_one, Nat.factorial_zero, mul_one, Nat.cast_one, pow_zero, one_mul]
    omega
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hdz
    have hpowPos : 0 < (2 * d) ^ d := pow_pos (by omega : 0 < 2 * d) _
    have hbound := quotient_torus_hilbert_polynomial_growth A hA pivot hdet hdpos
    have hbound' : ∀ᶠ t : ℕ in Filter.atTop,
        ((m : ℤ) * (t : ℤ) ^ d) ≤ (((2 * d) ^ d : ℕ) : ℤ) * hfun blk ![D0, D1] ℂ I t := by
      filter_upwards [hbound] with t ht
      have hh := ht.trans (Nat.mul_le_mul_left _
        (quotient_torus_hilbert_le_strongSix_hfun A U hker D0 D1 t hD1))
      exact_mod_cast hh
    let P : Polynomial ℤ := Polynomial.monomial d (m : ℤ)
    have hmInt : (m : ℤ) ≠ 0 := by exact_mod_cast hm
    have hP : P ≠ 0 := (Polynomial.monomial_eq_zero_iff (m : ℤ) d).not.mpr hmInt
    have hdataP := hasData_poly hP
    simp only [P, Polynomial.eval_monomial, Polynomial.natDegree_monomial, Polynomial.leadingCoeff_monomial,
      hmInt, ite_false] at hdataP
    have hdataI := (hdata_spec blk ![D0, D1] ℂ hI).smul
      (κ := (((2 * d) ^ d : ℕ) : ℤ)) (by exact_mod_cast hpowPos.ne')
    rw [hdim'] at hdataI
    rcases hdataP.compare hdataI hbound' (Filter.Eventually.of_forall fun _ => by positivity) with h | ⟨_, h⟩
    · exact (lt_irrefl _ h).elim
    · simpa only [Nat.cast_mul] using h



end Erdos269Proof

end

/- Inlined local module QuantLogCharacterBounds. -/
section


/-! Bounded character spans in arbitrary quotient coordinates. -/

namespace Erdos269Proof

open Matrix

theorem bounded_character_relations_of_maximal_minors {d n : ℕ}
    (A : Matrix (Fin d) (Fin n) ℤ) (pivot : Fin d → Fin n)
    (hdet : (A.submatrix id pivot).det ≠ 0) {H : ℤ} (hH : 0 ≤ H)
    (hminors : ∀ f : Fin d → Fin n, |(A.submatrix id f).det| ≤ H) :
    ∃ g : Fin n → Fin n → ℤ, (∀ j k, |g j k| ≤ H) ∧
      Submodule.span ℚ (Set.range fun j => fun k => (g j k : ℚ)) =
        (A.map (Int.castRingHom ℚ)).mulVecLin.ker := by
  classical
  have hp : Function.Injective pivot := by
    intro i j hij
    by_contra hne
    apply hdet
    exact Matrix.det_zero_of_column_eq hne (fun k => by simp [hij])
  let κ := ↥(Set.range pivot)ᶜ
  let e : Fin d ⊕ κ ≃ Fin n := ((Equiv.ofInjective pivot hp).sumCongr (Equiv.refl κ)).trans
    (Equiv.Set.sumCompl (Set.range pivot))
  have he (i : Fin d) : e (.inl i) = pivot i := rfl
  let B := A.submatrix id e
  have hP : B.submatrix id Sum.inl = A.submatrix id pivot := by ext i j; exact congrArg (A i) (he j)
  have hbd := quotient_characterRelation_height B hH (fun f => hminors (e ∘ f))
  have hspan := quotient_characterRelation_span B (by rwa [hP])
  let L := LinearEquiv.funCongrLeft ℚ ℚ e.symm
  let AQ := A.map (Int.castRingHom ℚ)
  let BQ := B.map (Int.castRingHom ℚ)
  let r (j : κ) (k : Fin d ⊕ κ) : ℚ := (quotientCharacterRelation B j k : ℚ)
  have hrel (x : (Fin d ⊕ κ) → ℚ) : AQ.mulVecLin (L x) = BQ.mulVecLin x := by
    funext i
    change (∑ j, AQ i j * x (e.symm j)) = ∑ j, AQ i (e j) * x j
    exact Fintype.sum_equiv e.symm _ _ (fun j => by rw [e.apply_symm_apply])
  have hmap : BQ.mulVecLin.ker.map L.toLinearMap = AQ.mulVecLin.ker := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change BQ.mulVecLin y = 0 at hy
      exact (hrel y).trans hy
    · intro hx
      change AQ.mulVecLin x = 0 at hx
      refine ⟨L.symm x, ?_, L.apply_symm_apply x⟩
      change BQ.mulVecLin (L.symm x) = 0
      rw [← hrel, L.apply_symm_apply, hx]
  let g (j k : Fin n) : ℤ := (e.symm j).elim (fun _ => 0)
    (fun a => quotientCharacterRelation B a (e.symm k))
  refine ⟨g, fun j k => ?_, ?_⟩
  · cases h : e.symm j with
    | inl i => simpa [g, h] using hH
    | inr i => simpa [g, h] using hbd i (e.symm k)
  have hg : Submodule.span ℚ (Set.range fun j => fun k => (g j k : ℚ)) =
      Submodule.span ℚ (Set.range fun j : κ => L (r j)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      cases h : e.symm j with
      | inl i =>
        have hz : (fun k => (g j k : ℚ)) = 0 := by funext k; simp [g, h]
        change (fun k => (g j k : ℚ)) ∈ Submodule.span ℚ (Set.range fun j : κ => L (r j))
        rw [hz]
        exact Submodule.zero_mem _
      | inr i =>
        apply Submodule.subset_span
        exact ⟨i, by funext k; simp [g, h, L, r]⟩
    · rintro _ ⟨j, rfl⟩
      apply Submodule.subset_span
      exact ⟨e (.inr j), by funext k; simp [g, L, r]⟩
  have hR : L.toLinearMap '' Set.range r = Set.range (fun j : κ => L (r j)) :=
    (Set.range_comp L.toLinearMap r).symm
  rw [hg, ← hR, ← Submodule.map_span]
  exact congrArg (fun S => S.map L.toLinearMap) hspan |>.trans hmap

theorem finite_character_subspaces_of_index_bound (n H : ℕ) :
    {U : Submodule ℚ (Fin n → ℚ) | ∃ d : ℕ, ∃ A : Matrix (Fin d) (Fin n) ℤ,
      (A.map (Int.castRingHom ℚ)).mulVecLin.ker = U ∧
      (∃ pivot : Fin d → Fin n, (A.submatrix id pivot).det ≠ 0) ∧
      ∀ f : Fin d → Fin n, (A.submatrix id f).det ≠ 0 →
        Nat.card ((Fin d → ℤ) ⧸ (A.submatrix id f).mulVecLin.range) ≤ H}.Finite := by
  classical
  let G := Fin n → Fin n → ↥(Finset.Icc (-(H : ℤ)) (H : ℤ))
  let S (g : G) : Submodule ℚ (Fin n → ℚ) :=
    Submodule.span ℚ (Set.range fun j : Fin n => fun k => ((g j k : ℤ) : ℚ))
  refine (Set.finite_range S).subset ?_
  rintro U ⟨d, A, rfl, ⟨pivot, hdet⟩, hidx⟩
  have hminors (f : Fin d → Fin n) : |(A.submatrix id f).det| ≤ (H : ℤ) := by
    by_cases hf : (A.submatrix id f).det = 0
    · simp [hf]
    · specialize hidx f hf
      rw [quotient_coordinate_index_eq_maximal_minor _ hf] at hidx
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hidx
  obtain ⟨g, hg, hspan⟩ := bounded_character_relations_of_maximal_minors A pivot hdet
    (Int.natCast_nonneg H) hminors
  exact ⟨fun j k => ⟨g j k, Finset.mem_Icc.mpr (abs_le.mp (hg j k))⟩, hspan⟩

end Erdos269Proof

end

/- Inlined local module QuantLogFixedMultiplicity. -/
section







/-! The finite exceptional character spaces for fixed-base interpolation. -/

namespace Erdos269Proof

open Finset Matrix Module MvPolynomial StrongSix.Thm1 StrongSix.M2

/-- Proper rational character spaces whose saturated quotient presentation has bounded minors. -/
def quantLogExceptionalCharacters (n B : ℕ) : Set (Submodule ℚ (Fin n → ℚ)) :=
  {U | U ≠ ⊤ ∧ ∃ d : ℕ, ∃ A : Matrix (Fin d) (Fin n) ℤ,
    (A.map (Int.castRingHom ℚ)).mulVecLin.ker = U ∧
      (∃ p : Fin d → Fin n, (A.submatrix id p).det ≠ 0) ∧
      ∀ f : Fin d → Fin n, (A.submatrix id f).det ≠ 0 →
        Nat.card ((Fin d → ℤ) ⧸ (A.submatrix id f).mulVecLin.range) ≤ B}

theorem quantLogExceptionalCharacters_finite (n B : ℕ) : (quantLogExceptionalCharacters n B).Finite :=
  (finite_character_subspaces_of_index_bound n B).subset fun _ h => h.2

theorem quantLogExceptionalCharacters_ne_top {n B : ℕ} {U : Submodule ℚ (Fin n → ℚ)}
    (hU : U ∈ quantLogExceptionalCharacters n B) : U ≠ ⊤ := hU.1

/-- A vanishing polynomial under the interpolation margins forces a bounded proper character space. -/
theorem quantLog_multiplicity_exception {n K₀ k D S T : ℕ}
    (hk : 0 < k) (hK : 0 < K₀ * k) (hS : k ≤ S) (hD : 0 < D) (hT : 0 < T)
    (hlarge : n ^ n * quantLogMultiplicityConstant n * D ^ n < S + 1)
    (hTn : n ^ n * quantLogMultiplicityConstant n * (K₀ * k) * D ^ n < T ^ n * S)
    (hTr : ∀ r ≤ n, n ^ n * quantLogMultiplicityConstant n * (K₀ * k) * D ^ r < T ^ (r + 1) * S)
    (α : Fin n → ℂˣ) (hα : ∀ x : Fin n → ℤ, (∏ i, α i ^ x i) = 1 → x = 0)
    (a : Fin n → ℚ) (ha : a ≠ 0)
    (P : MvPolynomial (Var 1 n) ℂ) (hP : P ≠ 0) (hdegP : BidegLE P (K₀ * k) D)
    (hvan : ∀ s ≤ (1 + n) * S,
      VanishesAlong (quantLogLie a) P ((1 + n) * T + 1) (quantLogOrbitPoint α s)) :
    ∃ U ∈ quantLogExceptionalCharacters n ((2 * n) ^ n * (quantLogMultiplicityConstant n * K₀ * D ^ n)),
      a ∈ U := by
  classical
  let W := quantLogLie a
  let F := quantLogOrbit α S
  have hvanSum : ∀ σ : Fin (1 + n) → GPt ℂ 1 n, (∀ i, σ i ∈ F) →
      VanishesAlong W P ((1 + n) * T + 1) (gsum σ) := by
    intro σ hσ
    obtain ⟨s, hs, heq⟩ := quantLogOrbit_gsum α σ hσ
    rw [← heq]
    exact hvan s hs
  obtain ⟨h₀, U, hproper, hbound⟩ := multiplicity_with_stabilizer_degree_of_invariant_jets
    W F (zero_mem_quantLogOrbit α S) P hP hK hD hdegP hvanSum
  specialize hbound F (subset_refl _) (quantLogOrbit_distinct_mod_proper α hα h₀ U hproper)
  let h := finrank ℂ h₀
  let r := finrank ℚ U
  let c := finrank ℂ W - finrank ℂ ↥(W ⊓ h₀.prod (torusLie ℂ U))
  let I := vanish (prodSet h₀ (lsat U))
  let deg := (hdata blk ![K₀ * k, D] ℂ I).2.toNat
  have hI : I ≠ ⊤ := one_notMem_vanish ⟨_, zero_mem_prodSet h₀ (lsat U)⟩
  have hdeg : (deg : ℤ) = (hdata blk ![K₀ * k, D] ℂ I).2 :=
    Int.toNat_of_nonneg (hdata_pos blk ![K₀ * k, D] ℂ hI).le
  have hh : h ≤ 1 := by simpa only [Module.finrank_fin_fun] using Submodule.finrank_le h₀
  have hr : r ≤ n := by simpa only [Module.finrank_fin_fun] using Submodule.finrank_le U
  have hhPow : h ^ h = 1 := by
    have hCases : h = 0 ∨ h = 1 := by omega
    rcases hCases with hz | h1
    · simp [hz]
    · simp [h1]
  have hlowZ := (hdata_prodSet (K := ℂ) h₀ U hK hD).2
  change (((h + (n - r)).factorial * (K₀ * k) ^ h * D ^ (n - r) : ℕ) : ℤ) ≤
    ((h ^ h * (n - r) ^ (n - r) : ℕ) : ℤ) * (hdata blk ![K₀ * k, D] ℂ I).2 at hlowZ
  rw [← hdeg, hhPow, one_mul] at hlowZ
  have hlowNat : (h + (n - r)).factorial * (K₀ * k) ^ h * D ^ (n - r) ≤ (n - r) ^ (n - r) * deg := by
    exact_mod_cast hlowZ
  have hlow : (K₀ * k) ^ h * D ^ (n - r) ≤ (n - r) ^ (n - r) * deg := by
    have hl : 1 * (K₀ * k) ^ h * D ^ (n - r) ≤ (h + (n - r)).factorial * (K₀ * k) ^ h * D ^ (n - r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.factorial_pos _))
    simpa only [one_mul] using hl.trans hlowNat
  have hupperZ : (((T ^ c * (S + 1) : ℕ) : ℤ) * (deg : ℤ)) ≤
      ((quantLogMultiplicityConstant n * (K₀ * k) * D ^ n : ℕ) : ℤ) := by
    have hF : F.card = S + 1 := quantLogOrbit_card α S
    change (((T ^ c * F.card : ℕ) : ℤ) * (hdata blk ![K₀ * k, D] ℂ I).2) ≤ _ at hbound
    rw [hF, ← hdeg] at hbound
    convert hbound using 1
    simp only [quantLogMultiplicityConstant, Nat.cast_mul, Nat.cast_pow, pow_one, mul_pow]
    ring
  have hupper : T ^ c * (S + 1) * deg ≤ quantLogMultiplicityConstant n * (K₀ * k) * D ^ n := by
    exact_mod_cast hupperZ
  have hcTop (hz : h = 0) (hrn : r = n) : c = n := by
    have hbot : h₀ = ⊥ := Submodule.finrank_eq_zero.mp hz
    have htop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hrn)
    dsimp only [c, W]
    rw [hbot, htop]
    exact quantLogLie_codim_full_characters a ha
  obtain ⟨hh0, hrlt, hc⟩ := quantLogMultiplicityMargin hK hD hT hh hr hlow hupper hlarge hTn (hTr r hr) hcTop
  have hbot : h₀ = ⊥ := Submodule.finrank_eq_zero.mp hh0
  have htop : U ≠ ⊤ := by
    intro hu
    change finrank ℚ U < n at hrlt
    rw [hu, finrank_top, Module.finrank_fin_fun] at hrlt
    exact (lt_irrefl n) hrlt
  refine ⟨U, ⟨htop, ?_⟩, ?_⟩
  · obtain ⟨d, A, hd, hA, hker, hp⟩ := rational_character_quotient_rank_coordinates U
    refine ⟨d, A, hker, hp, fun p hp' => ?_⟩
    rw [quotient_coordinate_index_eq_maximal_minor _ hp']
    have hminor := quotient_coordinate_minor_bounded_by_stabilizer_degree A U hker hd hA p hp' _ _ hK hD
    have hminorZ : (((A.submatrix id p).det.natAbs * d.factorial : ℕ) : ℤ) ≤
        (((2 * d) ^ d : ℕ) : ℤ) * (deg : ℤ) := by
      rw [hdeg]
      simpa only [I, hbot] using hminor
    have hminorNat : (A.submatrix id p).det.natAbs * d.factorial ≤ (2 * d) ^ d * deg := by
      exact_mod_cast hminorZ
    have hdle : d ≤ n := by omega
    have hpow : (2 * d) ^ d ≤ (2 * n) ^ n := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · have hd0 : d = 0 := by omega
        simp [hn, hd0]
      · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hdle) d).trans
          (Nat.pow_le_pow_right (Nat.mul_pos (by decide) hn) hdle)
    exact (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans
      (hminorNat.trans (Nat.mul_le_mul hpow (quantLogMultiplicityDegreeBound hk hS hT hupper)))
  · by_contra hout
    apply hc
    dsimp only [c, W, r]
    rw [hbot]
    exact quantLogLie_codim_outside a U hout



end Erdos269Proof

end

/- Inlined local module QuantLogWordRows. -/
section


/-! Finite invariant-derivative words for additive–toric interpolation. -/

namespace Erdos269Proof

open Finset Module MvPolynomial StrongSix.Thm1

section Words

variable {K : Type*} [Field K] {d₀ d₁ : ℕ}

theorem quantLog_invDers_cons (w : LieG K d₀ d₁) (l : List (LieG K d₀ d₁))
    (P : MvPolynomial (Var d₀ d₁) K) : invDers (w :: l) P = invDer w (invDers l P) := rfl

private theorem invDer_add_direction (w w' : LieG K d₀ d₁) (P : MvPolynomial (Var d₀ d₁) K) :
    invDer (w + w') P = invDer w P + invDer w' P := by
  simp only [invDer, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

private theorem invDer_smul_direction (c : K) (w : LieG K d₀ d₁) (P : MvPolynomial (Var d₀ d₁) K) :
    invDer (c • w) P = c • invDer w P := by
  simp only [invDer, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, smul_add]

noncomputable def quantLogInvDerLinear (w : LieG K d₀ d₁) :
    MvPolynomial (Var d₀ d₁) K →ₗ[K] MvPolynomial (Var d₀ d₁) K where
  toFun := invDer w
  map_add' P Q := by simp only [invDer, Derivation.map_add, mul_add, smul_add, Finset.sum_add_distrib]; abel
  map_smul' c P := by
    simp only [invDer, Derivation.map_smul, mul_smul_comm, Finset.smul_sum, smul_add, RingHom.id_apply]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

noncomputable def quantLogInvDersLinear (l : List (LieG K d₀ d₁)) :
    MvPolynomial (Var d₀ d₁) K →ₗ[K] MvPolynomial (Var d₀ d₁) K :=
  l.foldr (fun v f => (quantLogInvDerLinear v).comp f) LinearMap.id

theorem quantLogInvDersLinear_apply (l : List (LieG K d₀ d₁))
    (P : MvPolynomial (Var d₀ d₁) K) : quantLogInvDersLinear l P = invDers l P := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    change invDer v (quantLogInvDersLinear l P) = invDer v (invDers l P)
    rw [ih]

private noncomputable def quantLogWordSpan {ι : Type*} (directions : ι → LieG K d₀ d₁)
    (P : MvPolynomial (Var d₀ d₁) K) (k : ℕ) : Submodule K (MvPolynomial (Var d₀ d₁) K) :=
  Submodule.span K {Q | ∃ word : List ι, word.length = k ∧ Q = invDers (word.map directions) P}

private theorem quantLog_invDer_mem_wordSpan {ι : Type*} [Fintype ι]
    (directions : ι → LieG K d₀ d₁) (P : MvPolynomial (Var d₀ d₁) K)
    {k : ℕ} {w : LieG K d₀ d₁} (hw : w ∈ Submodule.span K (Set.range directions))
    {Q : MvPolynomial (Var d₀ d₁) K} (hQ : Q ∈ quantLogWordSpan directions P k) :
    invDer w Q ∈ quantLogWordSpan directions P (k + 1) := by
  classical
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hw
  have hlin : ∀ Q', invDer (∑ j, c j • directions j) Q' = ∑ j, c j • invDer (directions j) Q' := by
    intro Q'
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp [invDer]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, invDer_add_direction, invDer_smul_direction, ih]
  rw [hlin]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  change quantLogInvDerLinear (directions j) Q ∈ quantLogWordSpan directions P (k + 1)
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨word, hlen, rfl⟩ := hx
    exact Submodule.subset_span ⟨j :: word, by simp [hlen], rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

private theorem quantLog_invDers_mem_wordSpan {ι : Type*} [Fintype ι]
    (directions : ι → LieG K d₀ d₁) (P : MvPolynomial (Var d₀ d₁) K)
    (l : List (LieG K d₀ d₁)) (hl : ∀ w ∈ l, w ∈ Submodule.span K (Set.range directions)) :
    invDers l P ∈ quantLogWordSpan directions P l.length := by
  induction l with
  | nil => exact Submodule.subset_span ⟨[], rfl, rfl⟩
  | cons w l ih =>
    rw [quantLog_invDers_cons, List.length_cons]
    exact quantLog_invDer_mem_wordSpan directions P (hl w List.mem_cons_self)
      (ih fun w' hw' => hl w' (List.mem_cons_of_mem _ hw'))

theorem quantLog_vanishesAlong_of_words {ι : Type*} [Fintype ι] (W : Submodule K (LieG K d₀ d₁))
    (directions : ι → LieG K d₀ d₁) (hW : W = Submodule.span K (Set.range directions))
    (P : MvPolynomial (Var d₀ d₁) K) (k : ℕ) (g : GPt K d₀ d₁)
    (h : ∀ word : List ι, word.length < k → eval g.coords (invDers (word.map directions) P) = 0) :
    VanishesAlong W P k g := by
  intro l hl hlen
  have hmem := quantLog_invDers_mem_wordSpan directions P l (fun w hw => hW ▸ hl w hw)
  let ev : MvPolynomial (Var d₀ d₁) K →ₗ[K] K := (MvPolynomial.aeval g.coords).toLinearMap
  have hle : quantLogWordSpan directions P l.length ≤ LinearMap.ker ev := by
    rw [quantLogWordSpan, Submodule.span_le]
    rintro _ ⟨word, hw, rfl⟩
    change MvPolynomial.eval g.coords (invDers (word.map directions) P) = 0
    exact h word (hw ▸ hlen)
  exact hle hmem

end Words

end Erdos269Proof

end
