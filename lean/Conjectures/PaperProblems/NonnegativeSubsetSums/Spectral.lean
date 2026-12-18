import Conjectures.PaperProblems.NonnegativeSubsetSums.Moments

namespace MMSProof

open Finset BigOperators

/- ### Section 3: Spectral filtration bounds, operators P / U / K, Prop 2.1, Lemma 2.2 -/

/-- General spectral bound for a symmetric linear operator preserving a filtration
`V 0 ≤ V 1 ≤ ... ≤ V k = ⊤` on a finite-dimensional Euclidean space `EuclideanSpace ℝ ι`. -/
lemma spectral_bound_of_filtration {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (hSym : ∀ u v, inner ℝ u (A v) = inner ℝ (A u) v)
    (k : ℕ) (V : ℕ → Submodule ℝ (EuclideanSpace ℝ ι)) (μ : ℕ → ℝ)
    (hMono : ∀ j, j < k → V j ≤ V (j + 1))
    (hTop : V k = ⊤)
    (hV0 : ∀ v ∈ V 0, A v = μ 0 • v)
    (hStep : ∀ j, 1 ≤ j → j ≤ k → ∀ v ∈ V j, A v - μ j • v ∈ V (j - 1)) :
    (∀ M : ℝ, (∀ j, 1 ≤ j → j ≤ k → μ j ≤ M) →
      ∀ v ∈ (V 0)ᗮ, inner ℝ v (A v) ≤ M * inner ℝ v v) ∧
    (∀ M : ℝ, (∀ j, 1 ≤ j → j ≤ k → (μ j) ^ 2 ≤ M) →
      ∀ v ∈ (V 0)ᗮ, inner ℝ (A v) (A v) ≤ M * inner ℝ v v) := by
  have hMonoLe : ∀ {a b}, a ≤ b → b ≤ k → V a ≤ V b := by
    intro a b hab hbk
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ m ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hMono m (by omega))
  have hPres : ∀ j, j ≤ k → ∀ v ∈ V j, A v ∈ V j := by
    intro j hj
    induction j with
    | zero =>
      intro v hv
      rw [hV0 v hv]
      exact (V 0).smul_mem (μ 0) hv
    | succ m _ =>
      intro v hv
      have hsub : A v - μ (m + 1) • v ∈ V m := hStep (m + 1) (by omega) hj v hv
      have hsub' : A v - μ (m + 1) • v ∈ V (m + 1) := hMono m (by omega) hsub
      have heq : A v = (A v - μ (m + 1) • v) + μ (m + 1) • v := by abel
      rw [heq]
      exact (V (m + 1)).add_mem hsub' ((V (m + 1)).smul_mem _ hv)
  have hEig : ∀ j, 1 ≤ j → j ≤ k → ∀ v ∈ V j, v ∈ (V (j - 1))ᗮ → A v = μ j • v := by
    intro j hj1 hjk v hvj hvperp
    have hmem1 : A v - μ j • v ∈ V (j - 1) := hStep j hj1 hjk v hvj
    have hmem2 : A v - μ j • v ∈ (V (j - 1))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [inner_sub_right, inner_smul_right, hSym w v]
      have hAw : A w ∈ V (j - 1) := hPres (j - 1) (by omega) w hw
      have h1 : inner ℝ (A w) v = 0 := hvperp (A w) hAw
      have h2 : inner ℝ w v = 0 := hvperp w hw
      rw [h1, h2, mul_zero, sub_zero]
    have hzero : inner ℝ (A v - μ j • v) (A v - μ j • v) = 0 :=
      hmem2 _ hmem1
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  have hInd : ∀ j, j ≤ k →
      (∀ M : ℝ, (∀ i, 1 ≤ i → i ≤ j → μ i ≤ M) →
        ∀ v ∈ V j, v ∈ (V 0)ᗮ → inner ℝ v (A v) ≤ M * inner ℝ v v) ∧
      (∀ M : ℝ, (∀ i, 1 ≤ i → i ≤ j → (μ i) ^ 2 ≤ M) →
        ∀ v ∈ V j, v ∈ (V 0)ᗮ → inner ℝ (A v) (A v) ≤ M * inner ℝ v v) := by
    intro j hj
    induction j with
    | zero =>
      constructor <;> intro M _ v hv0 hvperp
      · have hvz : v = 0 := inner_self_eq_zero.mp (hvperp v hv0)
        simp [hvz]
      · have hvz : v = 0 := inner_self_eq_zero.mp (hvperp v hv0)
        simp [hvz]
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have decomp : ∀ v ∈ V (m + 1), v ∈ (V 0)ᗮ →
          ∃ v₁ v₂, v = v₁ + v₂ ∧ v₁ ∈ V m ∧ v₁ ∈ (V 0)ᗮ ∧ v₂ ∈ (V m)ᗮ ∧ A v₂ = μ (m + 1) • v₂ := by
        intro v hv hv0
        have hsup : V m ⊔ (V m)ᗮ = ⊤ := (V m).isCompl_orthogonal.codisjoint.eq_top
        have hv_mem : v ∈ V m ⊔ (V m)ᗮ := hsup.symm ▸ Submodule.mem_top
        obtain ⟨v₁, hv₁_mem, v₂, hv₂_perp, hv_eq⟩ := Submodule.mem_sup.mp hv_mem
        have hv₂_eq : v₂ = v - v₁ := by rw [← hv_eq]; abel
        have hv₂_mem : v₂ ∈ V (m + 1) := by
          rw [hv₂_eq]; exact (V (m + 1)).sub_mem hv (hMono m (by omega) hv₁_mem)
        have hv₂_0 : v₂ ∈ (V 0)ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro w hw
          exact hv₂_perp w (hMonoLe (Nat.zero_le m) (by omega) hw)
        have hv₁_0 : v₁ ∈ (V 0)ᗮ := by
          have : v₁ = v - v₂ := by rw [← hv_eq]; abel
          rw [this]
          exact (V 0)ᗮ.sub_mem hv0 hv₂_0
        have hAv₂ : A v₂ = μ (m + 1) • v₂ := hEig (m + 1) (by omega) hj v₂ hv₂_mem hv₂_perp
        exact ⟨v₁, v₂, hv_eq.symm, hv₁_mem, hv₁_0, hv₂_perp, hAv₂⟩
      constructor
      · intro M hM v hv hv0
        obtain ⟨v₁, v₂, rfl, hv₁m, hv₁0, hv₂p, hAv₂⟩ := decomp v hv hv0
        have hAv₁m : A v₁ ∈ V m := hPres m (by omega) v₁ hv₁m
        have h12 : inner ℝ v₁ v₂ = 0 := hv₂p v₁ hv₁m
        have h21 : inner ℝ v₂ v₁ = 0 := by rw [real_inner_comm]; exact h12
        have hA12 : inner ℝ (A v₁) v₂ = 0 := hv₂p (A v₁) hAv₁m
        have h1A2 : inner ℝ v₁ (A v₂) = 0 := by rw [hAv₂, inner_smul_right, h12, mul_zero]
        have h2A1 : inner ℝ v₂ (A v₁) = 0 := by rw [real_inner_comm]; exact hA12
        have hvv : inner ℝ (v₁ + v₂) (v₁ + v₂) = inner ℝ v₁ v₁ + inner ℝ v₂ v₂ := by
          rw [inner_add_left, inner_add_right, inner_add_right, h12, h21]; ring
        have hvAv : inner ℝ (v₁ + v₂) (A (v₁ + v₂)) =
            inner ℝ v₁ (A v₁) + μ (m + 1) * inner ℝ v₂ v₂ := by
          rw [map_add, inner_add_left, inner_add_right, inner_add_right, h1A2, h2A1, hAv₂,
            inner_smul_right]
          ring
        have hle1 : inner ℝ v₁ (A v₁) ≤ M * inner ℝ v₁ v₁ :=
          ih1 M (fun i hi1 him => hM i hi1 (by omega)) v₁ hv₁m hv₁0
        have hle2 : μ (m + 1) * inner ℝ v₂ v₂ ≤ M * inner ℝ v₂ v₂ :=
          mul_le_mul_of_nonneg_right (hM (m + 1) (by omega) le_rfl) real_inner_self_nonneg
        rw [hvAv, hvv]; linarith
      · intro M hM v hv hv0
        obtain ⟨v₁, v₂, rfl, hv₁m, hv₁0, hv₂p, hAv₂⟩ := decomp v hv hv0
        have hAv₁m : A v₁ ∈ V m := hPres m (by omega) v₁ hv₁m
        have h12 : inner ℝ v₁ v₂ = 0 := hv₂p v₁ hv₁m
        have h21 : inner ℝ v₂ v₁ = 0 := by rw [real_inner_comm]; exact h12
        have hA12 : inner ℝ (A v₁) (A v₂) = 0 := by
          rw [hAv₂, inner_smul_right, hv₂p (A v₁) hAv₁m, mul_zero]
        have hA21 : inner ℝ (A v₂) (A v₁) = 0 := by rw [real_inner_comm]; exact hA12
        have hvv : inner ℝ (v₁ + v₂) (v₁ + v₂) = inner ℝ v₁ v₁ + inner ℝ v₂ v₂ := by
          rw [inner_add_left, inner_add_right, inner_add_right, h12, h21]; ring
        have hAvAv : inner ℝ (A (v₁ + v₂)) (A (v₁ + v₂)) =
            inner ℝ (A v₁) (A v₁) + (μ (m + 1)) ^ 2 * inner ℝ v₂ v₂ := by
          rw [map_add, inner_add_left, inner_add_right, inner_add_right, hA12, hA21, hAv₂,
            inner_smul_left, inner_smul_right]
          simp only [conj_trivial]; ring
        have hle1 : inner ℝ (A v₁) (A v₁) ≤ M * inner ℝ v₁ v₁ :=
          ih2 M (fun i hi1 him => hM i hi1 (by omega)) v₁ hv₁m hv₁0
        have hle2 : (μ (m + 1)) ^ 2 * inner ℝ v₂ v₂ ≤ M * inner ℝ v₂ v₂ :=
          mul_le_mul_of_nonneg_right (hM (m + 1) (by omega) le_rfl) real_inner_self_nonneg
        rw [hAvAv, hvv]; linarith
  obtain ⟨h1, h2⟩ := hInd k le_rfl
  exact ⟨fun M hM v hv0 => h1 M hM v (by rw [hTop]; trivial) hv0,
         fun M hM v hv0 => h2 M hM v (by rw [hTop]; trivial) hv0⟩

/-- Subtype of `k`-element subsets of `Fin N`. -/
abbrev KSet (N k : ℕ) := { S : Finset (Fin N) // S ∈ kSets N k }

/-- Indicator vector `e_H(T) = 1_{H ⊆ T}` in `EuclideanSpace ℝ (KSet N k)`. -/
noncomputable def eInd {N k : ℕ} (H : Finset (Fin N)) : EuclideanSpace ℝ (KSet N k) :=
  WithLp.toLp 2 (fun T : KSet N k => if H ⊆ T.1 then (1 : ℝ) else 0)

/-- Filtration `V_j = span { e_H : |H| ≤ j }` on `k`-sets of `Fin N`. -/
noncomputable def Vfilt (N k j : ℕ) : Submodule ℝ (EuclideanSpace ℝ (KSet N k)) :=
  Submodule.span ℝ { v | ∃ H : Finset (Fin N), H.card ≤ j ∧ v = eInd H }

lemma Vfilt_mono (N k : ℕ) {a b : ℕ} (hab : a ≤ b) : Vfilt N k a ≤ Vfilt N k b := by
  refine Submodule.span_mono ?_
  rintro v ⟨H, hH, rfl⟩
  exact ⟨H, hH.trans hab, rfl⟩

lemma Vfilt_top (N k : ℕ) : Vfilt N k k = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ S : KSet N k, v.ofLp S • eInd S.1 := by
    ext T
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      eInd]
    rw [Finset.sum_eq_single T]
    · simp
    · intro S _ hne
      have hnsub : ¬ S.1 ⊆ T.1 := by
        intro hsub
        have hSc : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
        have hTc : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
        have heq : S.1 = T.1 := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact hne (Subtype.ext heq)
      simp [hnsub]
    · intro h; exact absurd (Finset.mem_univ T) h
  rw [hv]
  refine Submodule.sum_mem _ (fun S _ => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨S.1, (Finset.mem_powersetCard.mp S.2).2.le, rfl⟩

lemma mem_Vfilt0_iff {N k : ℕ} (v : EuclideanSpace ℝ (KSet N k)) :
    v ∈ Vfilt N k 0 ↔ ∃ c : ℝ, v = c • eInd (∅ : Finset (Fin N)) := by
  have hset : { w : EuclideanSpace ℝ (KSet N k) | ∃ H : Finset (Fin N), H.card ≤ 0 ∧ w = eInd H } =
      {eInd (∅ : Finset (Fin N))} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.le_zero, Finset.card_eq_zero]
    constructor
    · rintro ⟨H, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨∅, rfl, rfl⟩
  rw [Vfilt, hset, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

lemma mem_Vfilt0_orth_iff {N k : ℕ} (v : EuclideanSpace ℝ (KSet N k)) :
    v ∈ (Vfilt N k 0)ᗮ ↔ ∑ T : KSet N k, v.ofLp T = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    have h0 := h (eInd ∅) ((mem_Vfilt0_iff _).mpr ⟨1, by simp⟩)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, eInd,
      Finset.empty_subset, ↓reduceIte, mul_one] at h0
    exact h0
  · intro hsum w hw
    obtain ⟨c, rfl⟩ := (mem_Vfilt0_iff w).mp hw
    rw [inner_smul_left]
    simp only [conj_trivial, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      eInd, Finset.empty_subset, ↓reduceIte, mul_one]
    rw [hsum, mul_zero]

/-- Disjointness averaging operator `P` on `k`-sets of `Fin N` (`N ≥ 2k`). -/
noncomputable def opP (N k : ℕ) :
    EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] EuclideanSpace ℝ (KSet N k) where
  toFun v := WithLp.toLp 2 (fun T : KSet N k =>
    (∑ T' : KSet N k, if Disjoint T.1 T'.1 then v.ofLp T' else 0) / ((N - k).choose k : ℝ))
  map_add' u v := by
    ext T
    simp only [WithLp.ofLp_add, Pi.add_apply, ← add_div, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl (fun T' _ => by split_ifs <;> ring)
  map_smul' c v := by
    ext T
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_div_assoc,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun T' _ => by split_ifs <;> ring)

lemma opP_symm (N k : ℕ) (u v : EuclideanSpace ℝ (KSet N k)) :
    inner ℝ u (opP N k v) = inner ℝ (opP N k u) v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, opP,
    LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [← mul_div_assoc, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun T' _ => ?_))
  by_cases h : Disjoint T.1 T'.1
  · simp [h, h.symm, mul_comm]
  · have h' : ¬ Disjoint T'.1 T.1 := fun hs => h hs.symm
    simp [h, h']

/-- The eigenvalue ratio `q_j = (k)_j / (N - k)_j = C(N - k - j, k - j) / C(N - k, k)`. -/
noncomputable def qEig (N k j : ℕ) : ℝ :=
  ((N - k - j).choose (k - j) : ℝ) / ((N - k).choose k : ℝ)

lemma qEig_zero {N k : ℕ} (h2k : 2 * k ≤ N) : qEig N k 0 = 1 := by
  unfold qEig
  have hpos : ((N - k).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ N - k)).ne'
  simp [div_self hpos]

lemma qEig_one {N k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ N) :
    qEig N k 1 = (k : ℝ) / ((N : ℝ) - (k : ℝ)) := by
  unfold qEig
  have h1 : (N - k) * (N - k - 1).choose (k - 1) = k * (N - k).choose k := by
    have := Nat.add_one_mul_choose_eq (N - k - 1) (k - 1)
    have ha : N - k - 1 + 1 = N - k := by omega
    have hb : k - 1 + 1 = k := by omega
    rw [ha, hb] at this; linarith
  have h1r : ((N : ℝ) - (k : ℝ)) * ((N - k - 1).choose (k - 1) : ℝ) =
      (k : ℝ) * ((N - k).choose k : ℝ) := by
    have hcast : ((N - k : ℕ) : ℝ) * ((N - k - 1).choose (k - 1) : ℝ) =
        (k : ℝ) * ((N - k).choose k : ℝ) := by exact_mod_cast h1
    rwa [Nat.cast_sub (by omega : k ≤ N)] at hcast
  have hC : ((N - k).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ N - k)).ne'
  have hNk : ((N : ℝ) - (k : ℝ)) ≠ 0 := by
    have : (k : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : k < N)
    linarith
  field_simp [hC, hNk]
  linarith

lemma qEig_two {N k : ℕ} (hk : 2 ≤ k) (h2k : 2 * k ≤ N) :
    qEig N k 2 = ((k : ℝ) * ((k : ℝ) - 1)) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - (k : ℝ) - 1)) := by
  unfold qEig
  have h1 : (N - k) * (N - k - 1).choose (k - 1) = k * (N - k).choose k := by
    have := Nat.add_one_mul_choose_eq (N - k - 1) (k - 1)
    have ha : N - k - 1 + 1 = N - k := by omega
    have hb : k - 1 + 1 = k := by omega
    rw [ha, hb] at this; linarith
  have h2 : (N - k - 1) * (N - k - 2).choose (k - 2) = (k - 1) * (N - k - 1).choose (k - 1) := by
    have := Nat.add_one_mul_choose_eq (N - k - 2) (k - 2)
    have ha : N - k - 2 + 1 = N - k - 1 := by omega
    have hb : k - 2 + 1 = k - 1 := by omega
    rw [ha, hb] at this; linarith
  have hprod : (N - k) * (N - k - 1) * (N - k - 2).choose (k - 2) =
      k * (k - 1) * (N - k).choose k := by
    calc (N - k) * (N - k - 1) * (N - k - 2).choose (k - 2)
        = (N - k) * ((N - k - 1) * (N - k - 2).choose (k - 2)) := by ring
      _ = (N - k) * ((k - 1) * (N - k - 1).choose (k - 1)) := by rw [h2]
      _ = (k - 1) * ((N - k) * (N - k - 1).choose (k - 1)) := by ring
      _ = (k - 1) * (k * (N - k).choose k) := by rw [h1]
      _ = k * (k - 1) * (N - k).choose k := by ring
  have hcast : ((N - k : ℕ) : ℝ) * ((N - k - 1 : ℕ) : ℝ) * ((N - k - 2).choose (k - 2) : ℝ) =
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((N - k).choose k : ℝ) := by exact_mod_cast hprod
  rw [Nat.cast_sub (by omega : k ≤ N), Nat.cast_sub (by omega : 1 ≤ N - k),
      Nat.cast_sub (by omega : k ≤ N), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
  have hC : ((N - k).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ N - k)).ne'
  have hNk : ((N : ℝ) - (k : ℝ)) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ k))
  have hNk1 : ((N : ℝ) - (k : ℝ) - 1) ≠ 0 := by
    have hlt : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (by omega : k + 1 < N)
    linarith
  field_simp [hC, hNk, hNk1]
  linarith

lemma qEig_nonneg (N k j : ℕ) : 0 ≤ qEig N k j := by
  unfold qEig; positivity

lemma qEig_antitone {N k : ℕ} (h2k : 2 * k ≤ N) {a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k) :
    qEig N k b ≤ qEig N k a := by
  unfold qEig
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hnat : (N - k - b).choose (k - b) ≤ (N - k - a).choose (k - a) := by
    have hstep : ∀ j, j < k → (N - k - (j + 1)).choose (k - (j + 1)) ≤ (N - k - j).choose (k - j) := by
      intro j hj
      have h1 : (N - k - j) * (N - k - (j + 1)).choose (k - (j + 1)) =
          (k - j) * (N - k - j).choose (k - j) := by
        have := Nat.add_one_mul_choose_eq (N - k - (j + 1)) (k - (j + 1))
        have ha : N - k - (j + 1) + 1 = N - k - j := by omega
        have hb : k - (j + 1) + 1 = k - j := by omega
        rw [ha, hb] at this; linarith
      have h2 : k - j ≤ N - k - j := by omega
      have hpos : 0 < N - k - j := by omega
      have h3 : (N - k - j) * (N - k - (j + 1)).choose (k - (j + 1)) ≤
          (N - k - j) * (N - k - j).choose (k - j) := by
        rw [h1]; exact Nat.mul_le_mul_right _ h2
      exact Nat.le_of_mul_le_mul_left h3 hpos
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]
    | succ m ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (hstep m (by omega)).trans (ih (by omega) (by omega))
  exact_mod_cast hnat

/-- Action of `opP` on `eInd H` by inclusion-exclusion (Section 2 of Fan-Chen). -/
lemma opP_eInd {N k : ℕ} (_h2k : 2 * k ≤ N) (H : Finset (Fin N)) (hHk : H.card ≤ k) :
    opP N k (eInd H) = ∑ J ∈ H.powerset, (qEig N k H.card * (-1 : ℝ) ^ J.card) • eInd J := by
  ext T
  simp only [opP, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, eInd]
  have hlhs : ∑ T' : KSet N k, (if Disjoint T.1 T'.1 then if H ⊆ T'.1 then (1 : ℝ) else 0 else 0) =
      if Disjoint H T.1 then ((N - k - H.card).choose (k - H.card) : ℝ) else 0 := by
    by_cases hdisj : Disjoint H T.1
    · rw [if_pos hdisj]
      have hfilt : (univ.filter (fun T' : KSet N k => Disjoint T.1 T'.1 ∧ H ⊆ T'.1)).card =
          (N - k - H.card).choose (k - H.card) := by
        have hbij : (univ.filter (fun T' : KSet N k => Disjoint T.1 T'.1 ∧ H ⊆ T'.1)).card =
            (((T.1 ∪ H)ᶜ : Finset (Fin N)).powersetCard (k - H.card)).card := by
          refine Finset.card_bij (fun T' _ => T'.1 \ H) ?_ ?_ ?_
          · intro T' hT'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT'
            rw [Finset.mem_powersetCard]
            refine ⟨?_, ?_⟩
            · intro a ha
              rw [Finset.mem_sdiff] at ha
              rw [Finset.mem_compl, Finset.mem_union]
              push Not
              exact ⟨Finset.disjoint_right.mp hT'.1 ha.1, ha.2⟩
            · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT'.2,
                (Finset.mem_powersetCard.mp T'.2).2]
          · intro T₁ hT₁ T₂ hT₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
            apply Subtype.ext
            rw [← Finset.sdiff_union_of_subset hT₁.2, ← Finset.sdiff_union_of_subset hT₂.2, heq]
          · intro R hR
            rw [Finset.mem_powersetCard] at hR
            have hR_disj_H : Disjoint R H := by
              rw [Finset.disjoint_left]
              intro a ha
              have := Finset.mem_compl.mp (hR.1 ha)
              rw [Finset.mem_union] at this
              push Not at this
              exact this.2
            have hR_disj_T : Disjoint T.1 R := by
              rw [Finset.disjoint_right]
              intro a ha
              have := Finset.mem_compl.mp (hR.1 ha)
              rw [Finset.mem_union] at this
              push Not at this
              exact this.1
            have hRH_card : (R ∪ H).card = k := by
              rw [Finset.card_union_of_disjoint hR_disj_H, hR.2]
              omega
            refine ⟨⟨R ∪ H, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hRH_card⟩⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨Finset.disjoint_union_right.mpr ⟨hR_disj_T, hdisj.symm⟩, Finset.subset_union_right⟩
            · exact Finset.union_sdiff_cancel_right hR_disj_H
        rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
          Finset.card_union_of_disjoint hdisj.symm, (Finset.mem_powersetCard.mp T.2).2]
        congr 1; omega
      calc ∑ T' : KSet N k, (if Disjoint T.1 T'.1 then if H ⊆ T'.1 then (1 : ℝ) else 0 else 0)
          = ∑ T' : KSet N k, if Disjoint T.1 T'.1 ∧ H ⊆ T'.1 then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl (fun T' _ => by split_ifs <;> tauto)
        _ = ((univ.filter (fun T' : KSet N k => Disjoint T.1 T'.1 ∧ H ⊆ T'.1)).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ((N - k - H.card).choose (k - H.card) : ℝ) := by rw [hfilt]
    · rw [if_neg hdisj]
      refine Finset.sum_eq_zero (fun T' _ => ?_)
      split_ifs with h1 h2
      · exfalso
        exact hdisj (Finset.disjoint_of_subset_left h2 h1.symm)
      · rfl
      · rfl
  have hrhs : ∑ J ∈ H.powerset, qEig N k H.card * (-1 : ℝ) ^ J.card *
        (if J ⊆ T.1 then (1 : ℝ) else 0) =
      if Disjoint H T.1 then qEig N k H.card else 0 := by
    have h1 : ∑ J ∈ H.powerset, qEig N k H.card * (-1 : ℝ) ^ J.card *
          (if J ⊆ T.1 then (1 : ℝ) else 0) =
        qEig N k H.card * ∑ J ∈ (H ∩ T.1).powerset, (-1 : ℝ) ^ J.card := by
      rw [Finset.mul_sum]
      calc ∑ J ∈ H.powerset, qEig N k H.card * (-1 : ℝ) ^ J.card *
              (if J ⊆ T.1 then (1 : ℝ) else 0)
          = ∑ J ∈ H.powerset, if J ⊆ T.1 then qEig N k H.card * (-1 : ℝ) ^ J.card else 0 := by
              refine Finset.sum_congr rfl (fun J _ => by split_ifs <;> ring)
        _ = ∑ J ∈ H.powerset.filter (fun J => J ⊆ T.1),
              qEig N k H.card * (-1 : ℝ) ^ J.card := (Finset.sum_filter _ _).symm
        _ = ∑ J ∈ (H ∩ T.1).powerset, qEig N k H.card * (-1 : ℝ) ^ J.card := by
              congr 1
              ext J
              simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    rw [h1]
    have hie : ∑ J ∈ (H ∩ T.1).powerset, (-1 : ℝ) ^ J.card =
        if H ∩ T.1 = ∅ then (1 : ℝ) else 0 := by
      by_cases hemp : H ∩ T.1 = ∅
      · simp [hemp]
      · rw [if_neg hemp]
        have hne : (H ∩ T.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        have hbin : ∑ J ∈ (H ∩ T.1).powerset, ((-1 : ℝ) ^ J.card * (1 : ℝ) ^ ((H ∩ T.1).card - J.card)) =
            (-1 + 1 : ℝ) ^ (H ∩ T.1).card := by
          have h2 := Finset.sum_powerset_apply_card (x := H ∩ T.1)
            (f := fun j => (-1 : ℝ) ^ j * (1 : ℝ) ^ ((H ∩ T.1).card - j))
          rw [h2]
          simp only [nsmul_eq_mul, mul_comm ((#(H ∩ T.1)).choose _ : ℝ)]
          exact (add_pow (-1 : ℝ) 1 (H ∩ T.1).card).symm
        simp only [one_pow, mul_one, neg_add_cancel] at hbin
        rw [hbin, zero_pow hne.card_pos.ne']
    rw [hie]
    by_cases hdisj : Disjoint H T.1
    · have hemp : H ∩ T.1 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
      simp [hdisj, hemp]
    · have hemp : H ∩ T.1 ≠ ∅ := fun h => hdisj (Finset.disjoint_iff_inter_eq_empty.mpr h)
      simp [hdisj, hemp]
  rw [hlhs, hrhs]
  unfold qEig
  split_ifs <;> simp

lemma opP_filtration {N k : ℕ} (h2k : 2 * k ≤ N) :
    (∀ v ∈ Vfilt N k 0, opP N k v = (1 : ℝ) • v) ∧
    (∀ j, 1 ≤ j → j ≤ k → ∀ v ∈ Vfilt N k j,
      opP N k v - ((-1 : ℝ) ^ j * qEig N k j) • v ∈ Vfilt N k (j - 1)) := by
  constructor
  · intro v hv
    obtain ⟨c, rfl⟩ := (mem_Vfilt0_iff v).mp hv
    rw [map_smul, opP_eInd h2k ∅ (Nat.zero_le k)]
    simp [qEig_zero h2k]
  · intro j hj1 hjk v hv
    let L : EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] EuclideanSpace ℝ (KSet N k) :=
      opP N k - ((-1 : ℝ) ^ j * qEig N k j) • LinearMap.id
    change L v ∈ Vfilt N k (j - 1)
    have hgen : ∀ w ∈ { w : EuclideanSpace ℝ (KSet N k) | ∃ H : Finset (Fin N), H.card ≤ j ∧ w = eInd H },
        L w ∈ Vfilt N k (j - 1) := by
      rintro w ⟨H, hHj, rfl⟩
      dsimp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      rw [opP_eInd h2k H (hHj.trans hjk)]
      rcases lt_or_eq_of_le hHj with hlt | heq
      · refine (Vfilt N k (j - 1)).sub_mem ?_ ?_
        · refine Submodule.sum_mem _ (fun J hJ => Submodule.smul_mem _ _ ?_)
          have hJle : J.card ≤ j - 1 := by
            have := Finset.card_le_card (Finset.mem_powerset.mp hJ)
            omega
          exact Submodule.subset_span ⟨J, hJle, rfl⟩
        · exact (Vfilt N k (j - 1)).smul_mem _ (Submodule.subset_span ⟨H, by omega, rfl⟩)
      · rw [heq]
        have hsplit : ∑ J ∈ H.powerset, (qEig N k j * (-1 : ℝ) ^ J.card) • eInd (k := k) J =
            (qEig N k j * (-1 : ℝ) ^ j) • eInd H +
            ∑ J ∈ H.powerset.erase H, (qEig N k j * (-1 : ℝ) ^ J.card) • eInd (k := k) J := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self H), heq]
        rw [hsplit]
        have hcancel : (qEig N k j * (-1 : ℝ) ^ j) • eInd (k := k) H +
            (∑ J ∈ H.powerset.erase H, (qEig N k j * (-1 : ℝ) ^ J.card) • eInd (k := k) J) -
            ((-1 : ℝ) ^ j * qEig N k j) • eInd (k := k) H =
            ∑ J ∈ H.powerset.erase H, (qEig N k j * (-1 : ℝ) ^ J.card) • eInd (k := k) J := by
          rw [mul_comm (qEig N k j) ((-1 : ℝ) ^ j)]
          abel
        rw [hcancel]
        refine Submodule.sum_mem _ (fun J hJ => Submodule.smul_mem _ _ ?_)
        have hJss : J ⊂ H := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.mem_powerset.mp (Finset.mem_of_mem_erase hJ), (Finset.mem_erase.mp hJ).1⟩
        have hJlt : J.card < j := heq ▸ Finset.card_lt_card hJss
        exact Submodule.subset_span ⟨J, by omega, rfl⟩
    have hle : Vfilt N k j ≤ (Vfilt N k (j - 1)).comap L :=
      Submodule.span_le.mpr (fun w hw => hgen w hw)
    exact hle hv

/-- Spectral upper bound for `P` on mean-zero vectors (used in Proposition 3.3). -/
lemma opP_rayleigh_le {N k : ℕ} (_hk : 2 ≤ k) (h2k : 2 * k ≤ N)
    (v : EuclideanSpace ℝ (KSet N k)) (hmean : ∑ T : KSet N k, v.ofLp T = 0) :
    inner ℝ v (opP N k v) ≤ qEig N k 2 * inner ℝ v v := by
  have hspec := (spectral_bound_of_filtration (opP N k) (opP_symm N k) k (Vfilt N k)
    (fun j => (-1 : ℝ) ^ j * qEig N k j)
    (fun j _ => Vfilt_mono N k (Nat.le_succ j))
    (Vfilt_top N k)
    (by intro u hu; simpa [qEig_zero h2k] using (opP_filtration h2k).1 u hu)
    (opP_filtration h2k).2).1
  refine hspec (qEig N k 2) (fun j hj1 hjk => ?_) v ((mem_Vfilt0_orth_iff v).mpr hmean)
  by_cases hj : j = 1
  · subst hj
    simp only [pow_one, neg_mul, one_mul]
    have h1 : 0 ≤ qEig N k 1 := qEig_nonneg N k 1
    have h2 : 0 ≤ qEig N k 2 := qEig_nonneg N k 2
    linarith
  · have hj2 : 2 ≤ j := by omega
    have hq : qEig N k j ≤ qEig N k 2 := qEig_antitone h2k hj2 hjk
    have hq0 : 0 ≤ qEig N k j := qEig_nonneg N k j
    rcases neg_one_pow_eq_or ℝ j with hpow | hpow <;> rw [hpow] <;> linarith

/-- Spectral norm bound for `P + ω I` on mean-zero vectors (used in Proposition 2.1). -/
lemma opP_add_smul_norm_sq_le {N k : ℕ} (_hk : 2 ≤ k) (h2k : 2 * k ≤ N)
    (ω M : ℝ) (hω0 : 0 ≤ ω) (hω1 : ω ≤ qEig N k 1)
    (hM1 : qEig N k 1 - ω ≤ M) (hM2 : qEig N k 2 + ω ≤ M)
    (v : EuclideanSpace ℝ (KSet N k)) (hmean : ∑ T : KSet N k, v.ofLp T = 0) :
    inner ℝ ((opP N k + ω • (LinearMap.id : EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] _)) v)
            ((opP N k + ω • (LinearMap.id : EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] _)) v) ≤
      M ^ 2 * inner ℝ v v := by
  let A : EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] EuclideanSpace ℝ (KSet N k) :=
    opP N k + ω • LinearMap.id
  have hSym : ∀ u w, inner ℝ u (A w) = inner ℝ (A u) w := by
    intro u w
    dsimp only [A, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [inner_add_right, inner_add_left, opP_symm, inner_smul_right, inner_smul_left]
    simp only [conj_trivial]
  have hspec := (spectral_bound_of_filtration A hSym k (Vfilt N k)
    (fun j => (-1 : ℝ) ^ j * qEig N k j + ω)
    (fun j _ => Vfilt_mono N k (Nat.le_succ j))
    (Vfilt_top N k)
    (by
      intro u hu
      dsimp only [A, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
      rw [(opP_filtration h2k).1 u hu, pow_zero, one_mul, qEig_zero h2k, add_smul])
    (by
      intro j hj1 hjk u hu
      dsimp only [A, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
      have heq : opP N k u + ω • u - ((-1 : ℝ) ^ j * qEig N k j + ω) • u =
          opP N k u - ((-1 : ℝ) ^ j * qEig N k j) • u := by
        rw [add_smul]; abel
      rw [heq]
      exact (opP_filtration h2k).2 j hj1 hjk u hu)).2
  refine hspec (M ^ 2) (fun j hj1 hjk => ?_) v ((mem_Vfilt0_orth_iff v).mpr hmean)
  have hM0 : 0 ≤ M := by linarith
  by_cases hj : j = 1
  · subst hj
    simp only [pow_one, neg_mul, one_mul]
    have habs : |-qEig N k 1 + ω| ≤ M := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [sq_abs (-qEig N k 1 + ω)]
  · have hj2 : 2 ≤ j := by omega
    have hq : qEig N k j ≤ qEig N k 2 := qEig_antitone h2k hj2 hjk
    have hq0 : 0 ≤ qEig N k j := qEig_nonneg N k j
    have habs : |(-1 : ℝ) ^ j * qEig N k j + ω| ≤ M := by
      rcases neg_one_pow_eq_or ℝ j with hpow | hpow
      · rw [hpow, one_mul, abs_le]; constructor <;> linarith
      · rw [hpow, neg_one_mul, abs_le]; constructor <;> linarith
    nlinarith only [sq_abs ((-1 : ℝ) ^ j * qEig N k j + ω), habs,
      abs_nonneg ((-1 : ℝ) ^ j * qEig N k j + ω), hM0]

/-- Extension operator `U` from `k`-sets to `(k-1)`-sets, and its adjoint `U*`. -/
noncomputable def opU (N k : ℕ) :
    EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] EuclideanSpace ℝ (KSet N (k - 1)) where
  toFun v := WithLp.toLp 2 (fun R : KSet N (k - 1) =>
    (∑ T : KSet N k, if R.1 ⊆ T.1 then v.ofLp T else 0) / (((N - k + 1 : ℕ) : ℝ)))
  map_add' u v := by
    ext R; simp only [WithLp.ofLp_add, Pi.add_apply, ← add_div, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl (fun T _ => by split_ifs <;> ring)
  map_smul' c v := by
    ext R; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_div_assoc,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun T _ => by split_ifs <;> ring)

noncomputable def opUAdj (N k : ℕ) :
    EuclideanSpace ℝ (KSet N (k - 1)) →ₗ[ℝ] EuclideanSpace ℝ (KSet N k) where
  toFun u := WithLp.toLp 2 (fun T : KSet N k =>
    (∑ R : KSet N (k - 1), if R.1 ⊆ T.1 then u.ofLp R else 0) / (k : ℝ))
  map_add' u v := by
    ext T; simp only [WithLp.ofLp_add, Pi.add_apply, ← add_div, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl (fun R _ => by split_ifs <;> ring)
  map_smul' c u := by
    ext T; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_div_assoc,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun R _ => by split_ifs <;> ring)

lemma opU_adjoint {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (u : EuclideanSpace ℝ (KSet N (k - 1))) (v : EuclideanSpace ℝ (KSet N k)) :
    inner ℝ u (opU N k v) / (N.choose (k - 1) : ℝ) =
      inner ℝ (opUAdj N k u) v / (N.choose k : ℝ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, opU, opUAdj,
    LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [← mul_div_assoc, div_mul_eq_mul_div, ← Finset.sum_div, div_div]
  have hid : (N.choose (k - 1) : ℝ) * ((N - k + 1 : ℕ) : ℝ) = (N.choose k : ℝ) * (k : ℝ) := by
    have hnat : N.choose (k - 1) * (N - k + 1) = N.choose k * k := by
      have := Nat.choose_succ_right_eq N (k - 1)
      have hk1 : k - 1 + 1 = k := by omega
      have hsub : N - (k - 1) = N - k + 1 := by omega
      rw [hk1, hsub] at this
      linarith
    exact_mod_cast hnat
  have hden : ((N - k + 1 : ℕ) : ℝ) * (N.choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
    linarith
  rw [hden]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun R _ => by split_ifs <;> ring))

lemma opUAdj_comp_opU_symm {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (u v : EuclideanSpace ℝ (KSet N k)) :
    inner ℝ u ((opUAdj N k ∘ₗ opU N k) v) = inner ℝ ((opUAdj N k ∘ₗ opU N k) u) v := by
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkN
  have h1 := opU_adjoint hk hkN (opU N k u) v
  have h2 := opU_adjoint hk hkN (opU N k v) u
  have hsym : inner ℝ (opU N k u) (opU N k v) = inner ℝ (opU N k v) (opU N k u) := real_inner_comm _ _
  have h3 : inner ℝ ((opUAdj N k ∘ₗ opU N k) u) v / (N.choose k : ℝ) =
      inner ℝ ((opUAdj N k ∘ₗ opU N k) v) u / (N.choose k : ℝ) := by
    change inner ℝ (opUAdj N k (opU N k u)) v / (N.choose k : ℝ) =
      inner ℝ (opUAdj N k (opU N k v)) u / (N.choose k : ℝ)
    rw [← h1, ← h2, hsym]
  have h4 := (div_left_inj' hC_pos.ne').mp h3
  rw [real_inner_comm u ((opUAdj N k ∘ₗ opU N k) v)] at h4
  exact h4.symm

/-- Action of `U` on `eInd H`: `(1 - j/m) e_H + (1/m) ∑_{h ∈ H} e_{H \ {h}}`. -/
lemma opU_eInd {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) (H : Finset (Fin N)) (_hHk : H.card ≤ k) :
    opU N k (eInd (k := k) H) =
      (1 - (H.card : ℝ) / ((N - k + 1 : ℕ) : ℝ)) • eInd (k := k - 1) H +
      ∑ h ∈ H, (1 / ((N - k + 1 : ℕ) : ℝ)) • eInd (k := k - 1) (H.erase h) := by
  have hm_pos : (0 : ℝ) < ((N - k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - k + 1)
  ext R
  simp only [opU, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, eInd]
  have hRcard : R.1.card = k - 1 := (Finset.mem_powersetCard.mp R.2).2
  have hlhs_eq : ∑ T : KSet N k, (if R.1 ⊆ T.1 then if H ⊆ T.1 then (1 : ℝ) else 0 else 0) =
      ((univ.filter (fun T : KSet N k => R.1 ⊆ T.1 ∧ H ⊆ T.1)).card : ℝ) := by
    calc ∑ T : KSet N k, (if R.1 ⊆ T.1 then if H ⊆ T.1 then (1 : ℝ) else 0 else 0)
        = ∑ T : KSet N k, if R.1 ⊆ T.1 ∧ H ⊆ T.1 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl (fun T _ => by split_ifs <;> tauto)
      _ = ((univ.filter (fun T : KSet N k => R.1 ⊆ T.1 ∧ H ⊆ T.1)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hlhs_eq]
  by_cases hHR : H ⊆ R.1
  · -- Case 1: `H ⊆ R.1`. Every `a ∈ R.1ᶜ` gives a valid `T = insert a R.1`.
    have hcnt : (univ.filter (fun T : KSet N k => R.1 ⊆ T.1 ∧ H ⊆ T.1)).card = N - k + 1 := by
      have hbij : (R.1ᶜ : Finset (Fin N)).card =
          (univ.filter (fun T : KSet N k => R.1 ⊆ T.1 ∧ H ⊆ T.1)).card := by
        refine Finset.card_bij (fun a ha =>
          (⟨insert a R.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp ha), hRcard]; omega⟩⟩ : KSet N k))
          ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Finset.subset_insert a R.1, hHR.trans (Finset.subset_insert a R.1)⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 : insert a₁ R.1 = insert a₂ R.1 := congrArg Subtype.val heq
          have ha₁_in : a₁ ∈ insert a₂ R.1 := h1 ▸ Finset.mem_insert_self a₁ R.1
          exact (Finset.mem_insert.mp ha₁_in).resolve_right (Finset.mem_compl.mp ha₁)
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
          have hcard_sdiff : (T.1 \ R.1).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT.1,
              (Finset.mem_powersetCard.mp T.2).2, hRcard]
            omega
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard_sdiff
          have ha_mem : a ∈ T.1 \ R.1 := ha ▸ Finset.mem_singleton_self a
          refine ⟨a, Finset.mem_compl.mpr (Finset.mem_sdiff.mp ha_mem).2, Subtype.ext ?_⟩
          have hunion : T.1 \ R.1 ∪ R.1 = T.1 := Finset.sdiff_union_of_subset hT.1
          rw [ha, Finset.singleton_union] at hunion
          exact hunion
      rw [← hbij, Finset.card_compl, Fintype.card_fin, hRcard]
      omega
    rw [hcnt, div_self hm_pos.ne', if_pos hHR]
    have hsumH : ∑ h ∈ H, (1 / ((N - k + 1 : ℕ) : ℝ)) * (if H.erase h ⊆ R.1 then (1 : ℝ) else 0) =
        (H.card : ℝ) / ((N - k + 1 : ℕ) : ℝ) := by
      calc ∑ h ∈ H, (1 / ((N - k + 1 : ℕ) : ℝ)) * (if H.erase h ⊆ R.1 then (1 : ℝ) else 0)
          = ∑ _h ∈ H, (1 / ((N - k + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_congr rfl (fun h _ => ?_)
              rw [if_pos ((Finset.erase_subset h H).trans hHR), mul_one]
        _ = (H.card : ℝ) / ((N - k + 1 : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsumH]; ring
  · rw [if_neg hHR, mul_zero, zero_add]
    by_cases h1 : (H \ R.1).card = 1
    · -- Case 2: `H \ R.1 = {h0}`. Unique extension is `insert h0 R.1`.
      obtain ⟨h0, hh0_eq⟩ := Finset.card_eq_one.mp h1
      have hh0_sdiff : h0 ∈ H \ R.1 := hh0_eq ▸ Finset.mem_singleton_self h0
      have hh0_H : h0 ∈ H := (Finset.mem_sdiff.mp hh0_sdiff).1
      have hh0_notR : h0 ∉ R.1 := (Finset.mem_sdiff.mp hh0_sdiff).2
      have hT0_card : (insert h0 R.1).card = k := by
        rw [Finset.card_insert_of_notMem hh0_notR, hRcard]; omega
      let T0 : KSet N k := ⟨insert h0 R.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT0_card⟩⟩
      have hH_sub_T0 : H ⊆ T0.1 := by
        intro a ha
        by_cases haR : a ∈ R.1
        · exact Finset.mem_insert_of_mem haR
        · have : a ∈ ({h0} : Finset (Fin N)) := hh0_eq ▸ Finset.mem_sdiff.mpr ⟨ha, haR⟩
          rw [Finset.mem_singleton.mp this]
          exact Finset.mem_insert_self h0 R.1
      have hfilt_eq : univ.filter (fun T : KSet N k => R.1 ⊆ T.1 ∧ H ⊆ T.1) = {T0} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hRT, hHT⟩
          apply Subtype.ext
          have hsub : T0.1 ⊆ T.1 := Finset.insert_subset (hHT hh0_H) hRT
          exact (Finset.eq_of_subset_of_card_le hsub (by
            rw [(Finset.mem_powersetCard.mp T.2).2, hT0_card])).symm
        · rintro rfl
          exact ⟨Finset.subset_insert h0 R.1, hH_sub_T0⟩
      rw [hfilt_eq, Finset.card_singleton, Nat.cast_one]
      rw [Finset.sum_eq_single h0]
      · have herase : H.erase h0 ⊆ R.1 := by
          intro a ha
          have hne : a ≠ h0 := (Finset.mem_erase.mp ha).1
          have haH : a ∈ H := (Finset.mem_erase.mp ha).2
          by_contra haR
          have : a ∈ ({h0} : Finset (Fin N)) := hh0_eq ▸ Finset.mem_sdiff.mpr ⟨haH, haR⟩
          exact hne (Finset.mem_singleton.mp this)
        simp [herase]
      · intro h _ hne
        have hnsub : ¬ H.erase h ⊆ R.1 := fun hsub =>
          hh0_notR (hsub (Finset.mem_erase.mpr ⟨hne.symm, hh0_H⟩))
        simp [hnsub]
      · intro habs; exact absurd hh0_H habs
    · -- Case 3: `|H \ R.1| ≥ 2`. No extension contains `H`, and no `H.erase h` is in `R.1`.
      have hge2 : 2 ≤ (H \ R.1).card := by
        have hpos : 0 < (H \ R.1).card := by
          rw [Finset.card_pos]
          exact Finset.sdiff_nonempty.mpr hHR
        omega
      have hfilt_emp : univ.filter (fun T : KSet N k => R.1 ⊆ T.1 ∧ H ⊆ T.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro T _ ⟨hRT, hHT⟩
        have hsub : H \ R.1 ⊆ T.1 \ R.1 := Finset.sdiff_subset_sdiff hHT le_rfl
        have hcardT : (T.1 \ R.1).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRT,
            (Finset.mem_powersetCard.mp T.2).2, hRcard]
          omega
        have := Finset.card_le_card hsub
        omega
      rw [hfilt_emp, Finset.card_empty, Nat.cast_zero, zero_div]
      symm
      refine Finset.sum_eq_zero (fun h _ => ?_)
      have hnsub : ¬ H.erase h ⊆ R.1 := by
        intro hsub
        have hsdiff_sub : H \ R.1 ⊆ {h} := by
          intro a ha
          simp only [Finset.mem_singleton]
          by_contra hne
          exact (Finset.mem_sdiff.mp ha).2 (hsub (Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp ha).1⟩))
        have := Finset.card_le_card hsdiff_sub
        simp at this
        omega
      simp [hnsub]

/-- Action of `U*` on `eInd_{k-1} H`: `(1 - j / k) e_H`. -/
lemma opUAdj_eInd {N k : ℕ} (hk : 1 ≤ k) (H : Finset (Fin N)) (hHk : H.card ≤ k) :
    opUAdj N k (eInd (k := k - 1) H) = (1 - (H.card : ℝ) / (k : ℝ)) • eInd (k := k) H := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  ext T
  simp only [opUAdj, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    eInd]
  have hTcard : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
  have hlhs_eq : ∑ R : KSet N (k - 1), (if R.1 ⊆ T.1 then if H ⊆ R.1 then (1 : ℝ) else 0 else 0) =
      ((univ.filter (fun R : KSet N (k - 1) => R.1 ⊆ T.1 ∧ H ⊆ R.1)).card : ℝ) := by
    calc ∑ R : KSet N (k - 1), (if R.1 ⊆ T.1 then if H ⊆ R.1 then (1 : ℝ) else 0 else 0)
        = ∑ R : KSet N (k - 1), if R.1 ⊆ T.1 ∧ H ⊆ R.1 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl (fun R _ => by split_ifs <;> tauto)
      _ = ((univ.filter (fun R : KSet N (k - 1) => R.1 ⊆ T.1 ∧ H ⊆ R.1)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hlhs_eq]
  by_cases hHT : H ⊆ T.1
  · rw [if_pos hHT, mul_one]
    have hcnt : (univ.filter (fun R : KSet N (k - 1) => R.1 ⊆ T.1 ∧ H ⊆ R.1)).card = k - H.card := by
      have hbij : (T.1 \ H).card = (univ.filter (fun R : KSet N (k - 1) => R.1 ⊆ T.1 ∧ H ⊆ R.1)).card := by
        refine Finset.card_bij (fun a ha =>
          (⟨T.1.erase a, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp ha).1, hTcard]⟩⟩ : KSet N (k - 1)))
          ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Finset.erase_subset a T.1, fun b hb => Finset.mem_erase.mpr ⟨?_, hHT hb⟩⟩
          intro hba
          exact (Finset.mem_sdiff.mp ha).2 (hba ▸ hb)
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 : T.1.erase a₁ = T.1.erase a₂ := congrArg Subtype.val heq
          by_contra hne
          have : a₁ ∈ T.1.erase a₂ := Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp ha₁).1⟩
          rw [← h1] at this
          exact (Finset.mem_erase.mp this).1 rfl
        · intro R hR
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
          have hcard_sdiff : (T.1 \ R.1).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hR.1, hTcard,
              (Finset.mem_powersetCard.mp R.2).2]
            omega
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard_sdiff
          have ha_mem : a ∈ T.1 \ R.1 := ha ▸ Finset.mem_singleton_self a
          have ha_notH : a ∉ H := fun h => (Finset.mem_sdiff.mp ha_mem).2 (hR.2 h)
          refine ⟨a, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha_mem).1, ha_notH⟩, Subtype.ext ?_⟩
          ext b
          simp only [Finset.mem_erase]
          constructor
          · rintro ⟨hne, hbT⟩
            by_contra hbR
            have : b ∈ ({a} : Finset (Fin N)) := ha ▸ Finset.mem_sdiff.mpr ⟨hbT, hbR⟩
            exact hne (Finset.mem_singleton.mp this)
          · intro hbR
            exact ⟨fun h => (Finset.mem_sdiff.mp ha_mem).2 (h ▸ hbR), hR.1 hbR⟩
      rw [← hbij, Finset.card_sdiff, Finset.inter_eq_left.mpr hHT, hTcard]
    rw [hcnt, Nat.cast_sub hHk]
    field_simp [hk_pos.ne']
  · rw [if_neg hHT, mul_zero]
    have hemp : univ.filter (fun R : KSet N (k - 1) => R.1 ⊆ T.1 ∧ H ⊆ R.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro R _ ⟨hRT, hHR⟩
      exact hHT (hHR.trans hRT)
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Operator norm bound for `U` on mean-zero vectors (Section 2 of Fan-Chen):
`avg_{k-1} (U v)^2 ≤ (1 - 1/k)(1 - 1/m) * avg_k v^2` where `m = N - k + 1`. -/
lemma opU_norm_sq_le {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (v : EuclideanSpace ℝ (KSet N k)) (hmean : ∑ T : KSet N k, v.ofLp T = 0) :
    inner ℝ (opU N k v) (opU N k v) / (N.choose (k - 1) : ℝ) ≤
      (1 - 1 / (k : ℝ)) * (1 - 1 / ((N - k + 1 : ℕ) : ℝ)) *
        (inner ℝ v v / (N.choose k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_pos : (0 : ℝ) < ((N - k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - k + 1)
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkN
  rw [opU_adjoint hk hkN (opU N k v) v]
  have hdiv : inner ℝ (opUAdj N k (opU N k v)) v = inner ℝ v ((opUAdj N k ∘ₗ opU N k) v) := by
    rw [real_inner_comm]; rfl
  rw [hdiv, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hC_pos)
  let A := opUAdj N k ∘ₗ opU N k
  let μ : ℕ → ℝ := fun j => (1 - (j : ℝ) / (k : ℝ)) * (1 - (j : ℝ) / ((N - k + 1 : ℕ) : ℝ))
  have hspec := (spectral_bound_of_filtration A (opUAdj_comp_opU_symm hk hkN) k (Vfilt N k) μ
    (fun j _ => Vfilt_mono N k (Nat.le_succ j))
    (Vfilt_top N k)
    (by
      intro u hu
      obtain ⟨c, rfl⟩ := (mem_Vfilt0_iff u).mp hu
      dsimp only [A, LinearMap.comp_apply, μ]
      rw [map_smul, map_smul, opU_eInd hk hkN ∅ (Nat.zero_le k)]
      simp only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, one_smul, Finset.sum_empty, add_zero,
        opUAdj_eInd hk ∅ (Nat.zero_le k), mul_one])
    (by
      intro j hj1 hjk u hu
      let L := A - μ j • LinearMap.id
      change L u ∈ Vfilt N k (j - 1)
      have hgen : ∀ w ∈ { w : EuclideanSpace ℝ (KSet N k) | ∃ H : Finset (Fin N), H.card ≤ j ∧ w = eInd H },
          L w ∈ Vfilt N k (j - 1) := by
        rintro w ⟨H, hHj, rfl⟩
        dsimp only [L, A, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          LinearMap.id_apply]
        rw [opU_eInd hk hkN H (hHj.trans hjk), map_add, map_smul, map_sum,
          opUAdj_eInd hk H (hHj.trans hjk), smul_smul]
        have hsum_mem : ∑ h ∈ H, opUAdj N k ((1 / ((N - k + 1 : ℕ) : ℝ)) • eInd (k := k - 1) (H.erase h)) ∈
            Vfilt N k (j - 1) := by
          refine Submodule.sum_mem _ (fun h hh => ?_)
          rw [map_smul, opUAdj_eInd hk (H.erase h) ((Finset.card_erase_le).trans (hHj.trans hjk)), smul_smul]
          refine (Vfilt N k (j - 1)).smul_mem _ (Submodule.subset_span ⟨H.erase h, ?_, rfl⟩)
          rw [Finset.card_erase_of_mem hh]; omega
        rcases lt_or_eq_of_le hHj with hlt | heq
        · have hHmem : eInd (k := k) H ∈ Vfilt N k (j - 1) :=
            Submodule.subset_span ⟨H, by omega, rfl⟩
          refine (Vfilt N k (j - 1)).sub_mem ((Vfilt N k (j - 1)).add_mem ?_ hsum_mem) ?_
          · exact (Vfilt N k (j - 1)).smul_mem _ hHmem
          · exact (Vfilt N k (j - 1)).smul_mem _ hHmem
        · have hcoef : (1 - (H.card : ℝ) / ((N - k + 1 : ℕ) : ℝ)) * (1 - (H.card : ℝ) / (k : ℝ)) = μ j := by
            rw [heq]; dsimp only [μ]; ring
          rw [hcoef]
          have hcancel : μ j • eInd (k := k) H +
              (∑ h ∈ H, opUAdj N k ((1 / ((N - k + 1 : ℕ) : ℝ)) • eInd (k := k - 1) (H.erase h))) -
              μ j • eInd (k := k) H =
              ∑ h ∈ H, opUAdj N k ((1 / ((N - k + 1 : ℕ) : ℝ)) • eInd (k := k - 1) (H.erase h)) := by
            abel
          rw [hcancel]
          exact hsum_mem
      have hle : Vfilt N k j ≤ (Vfilt N k (j - 1)).comap L := Submodule.span_le.mpr hgen
      exact hle hu)).1
  have hbound : inner ℝ v (A v) ≤ μ 1 * inner ℝ v v := by
    refine hspec (μ 1) (fun j hj1 hjk => ?_) v ((mem_Vfilt0_orth_iff v).mpr hmean)
    dsimp only [μ]
    have h1j : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hjk' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    have ha1 : 0 ≤ 1 - (j : ℝ) / (k : ℝ) := by
      rw [sub_nonneg, div_le_one hk_pos]; exact hjk'
    have ha2 : 1 - (j : ℝ) / (k : ℝ) ≤ 1 - 1 / (k : ℝ) := by gcongr
    have hb1 : 0 ≤ 1 - 1 / ((N - k + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast (by omega : 1 ≤ N - k + 1)
    have hb2 : 1 - (j : ℝ) / ((N - k + 1 : ℕ) : ℝ) ≤ 1 - 1 / ((N - k + 1 : ℕ) : ℝ) := by gcongr
    by_cases hbm : 0 ≤ 1 - (j : ℝ) / ((N - k + 1 : ℕ) : ℝ)
    · simp only [Nat.cast_one]
      exact mul_le_mul ha2 hb2 hbm (by linarith)
    · simp only [Nat.cast_one]
      have hlhs : (1 - (j : ℝ) / (k : ℝ)) * (1 - (j : ℝ) / ((N - k + 1 : ℕ) : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha1 (le_of_not_ge hbm)
      have hrhs : 0 ≤ (1 - 1 / (k : ℝ)) * (1 - 1 / ((N - k + 1 : ℕ) : ℝ)) :=
        mul_nonneg (by linarith) hb1
      linarith
  simpa [A, μ] using hbound

/-- Disjointness operator `K` from `k`-sets to `(k-1)`-sets, and identity `K = U ∘ P`. -/
noncomputable def opK (N k : ℕ) :
    EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] EuclideanSpace ℝ (KSet N (k - 1)) where
  toFun v := WithLp.toLp 2 (fun R : KSet N (k - 1) =>
    (∑ T' : KSet N k, if Disjoint R.1 T'.1 then v.ofLp T' else 0) / ((N - k + 1).choose k : ℝ))
  map_add' u v := by
    ext R; simp only [WithLp.ofLp_add, Pi.add_apply, ← add_div, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl (fun T' _ => by split_ifs <;> ring)
  map_smul' c v := by
    ext R; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_div_assoc,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun T' _ => by split_ifs <;> ring)

lemma opK_eq_opU_comp_opP {N k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ N) :
    opK N k = opU N k ∘ₗ opP N k := by
  ext v R
  simp only [opK, opU, opP, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have hRcard : R.1.card = k - 1 := (Finset.mem_powersetCard.mp R.2).2
  have hsum_swap : ∑ T : KSet N k, (if R.1 ⊆ T.1 then
        (∑ T' : KSet N k, if Disjoint T.1 T'.1 then v.ofLp T' else 0) / ((N - k).choose k : ℝ)
        else 0) =
      (∑ T' : KSet N k, if Disjoint R.1 T'.1 then
        (((N - 2 * k + 1 : ℕ) : ℝ) * v.ofLp T') else 0) / ((N - k).choose k : ℝ) := by
    have h1 : ∀ T : KSet N k,
        (if R.1 ⊆ T.1 then
          (∑ T' : KSet N k, if Disjoint T.1 T'.1 then v.ofLp T' else 0) / ((N - k).choose k : ℝ)
        else 0) =
        (∑ T' : KSet N k, if R.1 ⊆ T.1 ∧ Disjoint T.1 T'.1 then v.ofLp T' else 0) / ((N - k).choose k : ℝ) := by
      intro T
      by_cases hRT : R.1 ⊆ T.1
      · simp [hRT]
      · simp [hRT]
    simp_rw [h1]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun T' _ => ?_)
    by_cases hdisj : Disjoint R.1 T'.1
    · rw [if_pos hdisj]
      have hcnt : (univ.filter (fun T : KSet N k => R.1 ⊆ T.1 ∧ Disjoint T.1 T'.1)).card =
          N - 2 * k + 1 := by
        have hbij : ((R.1 ∪ T'.1)ᶜ : Finset (Fin N)).card =
            (univ.filter (fun T : KSet N k => R.1 ⊆ T.1 ∧ Disjoint T.1 T'.1)).card := by
          refine Finset.card_bij (fun a ha =>
            (⟨insert a R.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
              have ha' := Finset.mem_compl.mp ha
              rw [Finset.mem_union] at ha'; push Not at ha'
              rw [Finset.card_insert_of_notMem ha'.1, hRcard]; omega⟩⟩ : KSet N k))
            ?_ ?_ ?_
          · intro a ha
            have ha' := Finset.mem_compl.mp ha
            rw [Finset.mem_union] at ha'; push Not at ha'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨Finset.subset_insert a R.1, Finset.disjoint_insert_left.mpr ⟨ha'.2, hdisj⟩⟩
          · intro a₁ ha₁ a₂ ha₂ heq
            have ha₁' := Finset.mem_compl.mp ha₁
            rw [Finset.mem_union] at ha₁'; push Not at ha₁'
            have h1 : insert a₁ R.1 = insert a₂ R.1 := congrArg Subtype.val heq
            exact (Finset.mem_insert.mp (h1 ▸ Finset.mem_insert_self a₁ R.1)).resolve_right ha₁'.1
          · intro T hT
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
            have hcard_sdiff : (T.1 \ R.1).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT.1,
                (Finset.mem_powersetCard.mp T.2).2, hRcard]; omega
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard_sdiff
            have ha_mem : a ∈ T.1 \ R.1 := ha ▸ Finset.mem_singleton_self a
            have ha_notT' : a ∉ T'.1 := Finset.disjoint_left.mp hT.2 (Finset.mem_sdiff.mp ha_mem).1
            refine ⟨a, Finset.mem_compl.mpr (by
              rw [Finset.mem_union]; push Not; exact ⟨(Finset.mem_sdiff.mp ha_mem).2, ha_notT'⟩),
              Subtype.ext ?_⟩
            have hunion := Finset.sdiff_union_of_subset hT.1
            rw [ha, Finset.singleton_union] at hunion
            exact hunion
        rw [← hbij, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj,
          hRcard, (Finset.mem_powersetCard.mp T'.2).2]
        omega
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
    · rw [if_neg hdisj]
      refine Finset.sum_eq_zero (fun T _ => ?_)
      split_ifs with h
      · exact absurd (Finset.disjoint_of_subset_left h.1 h.2) hdisj
      · rfl
  rw [hsum_swap, div_div]
  have hfac : ∑ T' : KSet N k, (if Disjoint R.1 T'.1 then ((N - 2 * k + 1 : ℕ) : ℝ) * v.ofLp T' else 0) =
      ((N - 2 * k + 1 : ℕ) : ℝ) * ∑ T' : KSet N k, if Disjoint R.1 T'.1 then v.ofLp T' else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun T' _ => by split_ifs <;> ring)
  rw [hfac]
  have hid : ((N - k + 1).choose k : ℝ) * ((N - 2 * k + 1 : ℕ) : ℝ) =
      ((N - k).choose k : ℝ) * ((N - k + 1 : ℕ) : ℝ) := by
    have hnat : (N - k + 1).choose k * (N - 2 * k + 1) = (N - k).choose k * (N - k + 1) := by
      have hsym1 : (N - k + 1).choose k = (N - k + 1).choose (N - 2 * k + 1) := by
        rw [← Nat.choose_symm (by omega : k ≤ N - k + 1)]
        congr 1; omega
      have hsym2 : (N - k).choose k = (N - k).choose (N - 2 * k) := by
        rw [← Nat.choose_symm (by omega : k ≤ N - k)]
        congr 1; omega
      have hrec := Nat.add_one_mul_choose_eq (N - k) (N - 2 * k)
      rw [hsym1, hsym2]
      linarith
    exact_mod_cast hnat
  have h1 : ((N - k + 1).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ N - k + 1)).ne'
  have h2 : ((N - k).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ N - k)).ne'
  have h3 : ((N - k + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N - k + 1 ≠ 0)
  field_simp [h1, h2, h3]
  linear_combination -(∑ T' : KSet N k, if Disjoint R.1 T'.1 then v.ofLp T' else 0) * hid

/-- Operator norm bound for `K + ω U = U (P + ω I)` on mean-zero vectors when `N = n - 1`, `m = n - k ≥ 3k`. -/
lemma opM_norm_sq_le {n k : ℕ} (hk : 2 ≤ k) (hn : 4 * k ≤ n)
    (v : EuclideanSpace ℝ (KSet (n - 1) k)) (hmean : ∑ T : KSet (n - 1) k, v.ofLp T = 0) :
    let N := n - 1
    let r : ℝ := (k : ℝ) / ((n : ℝ) - (k : ℝ))
    let ω : ℝ := r * (1 - r) / 2
    let opM := opK N k + ω • opU N k
    inner ℝ (opM v) (opM v) / (N.choose (k - 1) : ℝ) ≤
      (r * (1 + r) / 2) ^ 2 * (inner ℝ v v / (N.choose k : ℝ)) := by
  intro N r ω opM
  set m := n - k with hm_def
  have h2kN : 2 * k ≤ N := by dsimp [N]; omega
  have hkN : k ≤ N := by dsimp [N]; omega
  have hm_eq : N - k + 1 = m := by dsimp [N, m]; omega
  have h3km : 3 * k ≤ m := by dsimp [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hCNk_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkN
  have h3km' : 3 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3km
  have hr_eq_m : r = (k : ℝ) / (m : ℝ) := by
    dsimp only [r]
    have hnat : m + k = n := by omega
    have hcast : (m : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast hnat
    have : (n : ℝ) - (k : ℝ) = (m : ℝ) := by linarith
    rw [this]
  have hr_pos : 0 < r := by rw [hr_eq_m]; positivity
  have hr_le : r ≤ 1 / 3 := by
    rw [hr_eq_m, div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  let opPω : EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] EuclideanSpace ℝ (KSet N k) :=
    opP N k + ω • (LinearMap.id : EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] _)
  let w := opPω v
  have hMw : opM v = opU N k w := by
    ext R
    simp only [opM, opPω, w, opK_eq_opU_comp_opP (by omega) h2kN, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add, map_smul]
  have hmean_w : ∑ T : KSet N k, w.ofLp T = 0 := by
    rw [← mem_Vfilt0_orth_iff, Submodule.mem_orthogonal]
    intro z hz
    obtain ⟨c0, rfl⟩ := (mem_Vfilt0_iff z).mp hz
    have hP1 : opP N k (eInd ∅) = eInd ∅ := by
      simpa using (opP_filtration h2kN).1 (eInd ∅) ((mem_Vfilt0_iff _).mpr ⟨1, by simp⟩)
    dsimp only [w, opPω, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [inner_add_right, inner_smul_right, inner_smul_left, inner_smul_left, opP_symm, hP1]
    have hv0 : inner ℝ (eInd (k := k) ∅) v = 0 :=
      ((mem_Vfilt0_orth_iff v).mpr hmean) _ ((mem_Vfilt0_iff _).mpr ⟨1, by simp⟩)
    simp only [conj_trivial, hv0, mul_zero, add_zero]
  have hstepU := opU_norm_sq_le (by omega : 1 ≤ k) hkN w hmean_w
  have hU_fac : (1 - 1 / (k : ℝ)) * (1 - 1 / ((N - k + 1 : ℕ) : ℝ)) ≤ (1 - 2 / (m : ℝ)) ^ 2 := by
    rw [hm_eq]
    have hamgm : (1 - 1 / (k : ℝ)) * (1 - 1 / (m : ℝ)) ≤
        (1 - 1 / (2 * (k : ℝ)) - 1 / (2 * (m : ℝ))) ^ 2 := by
      have hsq : 0 ≤ (1 / (2 * (k : ℝ)) - 1 / (2 * (m : ℝ))) ^ 2 := sq_nonneg _
      have hdiff : (1 - 1 / (2 * (k : ℝ)) - 1 / (2 * (m : ℝ))) ^ 2 - (1 - 1 / (k : ℝ)) * (1 - 1 / (m : ℝ)) =
          (1 / (2 * (k : ℝ)) - 1 / (2 * (m : ℝ))) ^ 2 := by ring
      linarith only [hsq, hdiff]
    have hcmp : 1 - 1 / (2 * (k : ℝ)) - 1 / (2 * (m : ℝ)) ≤ 1 - 2 / (m : ℝ) := by
      have h3 : 3 / (2 * (m : ℝ)) ≤ 1 / (2 * (k : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [h3km']
      have h4 : 2 / (m : ℝ) = 1 / (2 * (m : ℝ)) + 3 / (2 * (m : ℝ)) := by ring
      linarith only [h3, h4]
    have hnn : 0 ≤ 1 - 1 / (2 * (k : ℝ)) - 1 / (2 * (m : ℝ)) := by
      have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h2k_ge : (4 : ℝ) ≤ 2 * (k : ℝ) := by linarith only [hk2']
      have h2m_ge : (12 : ℝ) ≤ 2 * (m : ℝ) := by linarith only [h3km', hk2']
      have h1' : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith only [h2k_ge]
      have h2' : 1 / (2 * (m : ℝ)) ≤ 1 / 12 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith only [h2m_ge]
      linarith only [h1', h2']
    nlinarith only [hamgm, hcmp, hnn]
  have hNk_eq : (N : ℝ) - (k : ℝ) = (m : ℝ) - 1 := by
    have hnat : N + 1 = m + k := by dsimp [N, m]; omega
    have hcast : (N : ℝ) + 1 = (m : ℝ) + (k : ℝ) := by exact_mod_cast hnat
    linarith
  have hm6 : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 6 ≤ m by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith only [hm6]
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith only [hm6]
  have hq1_eq : qEig N k 1 = (k : ℝ) / ((m : ℝ) - 1) := by
    rw [qEig_one (by omega) h2kN, hNk_eq]
  have hq2_eq : qEig N k 2 = ((k : ℝ) * ((k : ℝ) - 1)) / (((m : ℝ) - 1) * ((m : ℝ) - 2)) := by
    rw [qEig_two hk h2kN, hNk_eq]; congr 1; ring
  have hq1_ge_r : r ≤ qEig N k 1 := by
    rw [hr_eq_m, hq1_eq, div_le_div_iff₀ hm_pos hm1_pos]; nlinarith only [hk_pos, hm_pos]
  have hq2_le_r2 : qEig N k 2 ≤ r ^ 2 := by
    rw [hr_eq_m, hq2_eq, div_pow, div_le_div_iff₀ (mul_pos hm1_pos hm2_pos) (sq_pos_of_pos hm_pos)]
    have hm_sub : 0 ≤ (m : ℝ) - 3 * (k : ℝ) := by linarith only [h3km']
    have hfac : 0 ≤ (k : ℝ) * ((m : ℝ) * ((m : ℝ) - 3 * (k : ℝ)) + 2 * (k : ℝ)) := by positivity
    have hdiff : (k : ℝ) ^ 2 * (((m : ℝ) - 1) * ((m : ℝ) - 2)) - (k : ℝ) * ((k : ℝ) - 1) * (m : ℝ) ^ 2 =
        (k : ℝ) * ((m : ℝ) * ((m : ℝ) - 3 * (k : ℝ)) + 2 * (k : ℝ)) := by ring
    linarith only [hfac, hdiff]
  have hω0 : 0 ≤ ω := by dsimp only [ω]; nlinarith only [hr_pos, hr_le]
  have hω1 : ω ≤ qEig N k 1 := by dsimp only [ω]; nlinarith only [hr_pos, hr_le, hq1_ge_r]
  have hq2_add : qEig N k 2 + ω ≤ qEig N k 1 - ω := by
    dsimp only [ω]; nlinarith only [hr_pos, hr_le, hq1_ge_r, hq2_le_r2]
  have hP_norm := opP_add_smul_norm_sq_le hk h2kN ω (qEig N k 1 - ω) hω0 hω1 le_rfl hq2_add v hmean
  have hprod_le : (1 - 2 / (m : ℝ)) * (qEig N k 1 - ω) ≤ r * (1 + r) / 2 := by
    have h1m_q1 : (1 - 1 / (m : ℝ)) * qEig N k 1 = r := by
      rw [hq1_eq, hr_eq_m]; field_simp [hm_pos.ne', hm1_pos.ne']
    have h2ω_le : 2 * ω ≤ qEig N k 1 := by dsimp only [ω]; nlinarith only [hr_pos, hr_le, hq1_ge_r]
    have h1 : (1 - 2 / (m : ℝ)) * (qEig N k 1 - ω) =
        (1 - 1 / (m : ℝ)) * qEig N k 1 - ω - (qEig N k 1 - 2 * ω) / (m : ℝ) := by ring
    rw [h1, h1m_q1]
    have hterm : 0 ≤ (qEig N k 1 - 2 * ω) / (m : ℝ) := div_nonneg (by linarith only [h2ω_le]) (le_of_lt hm_pos)
    dsimp only [ω]; linarith only [hterm]
  have hfac_nonneg : 0 ≤ (1 - 2 / (m : ℝ)) * (qEig N k 1 - ω) := by
    have h1 : 0 ≤ 1 - 2 / (m : ℝ) := by
      rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast (by omega : 2 ≤ m)
    exact mul_nonneg h1 (by linarith)
  have hsq_le : (1 - 2 / (m : ℝ)) ^ 2 * (qEig N k 1 - ω) ^ 2 ≤ (r * (1 + r) / 2) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hfac_nonneg hprod_le 2
  have hw_nn : 0 ≤ inner ℝ w w / (N.choose k : ℝ) :=
    div_nonneg real_inner_self_nonneg (le_of_lt hCNk_pos)
  have hv_nn : 0 ≤ inner ℝ v v / (N.choose k : ℝ) :=
    div_nonneg real_inner_self_nonneg (le_of_lt hCNk_pos)
  rw [hMw]
  calc inner ℝ (opU N k w) (opU N k w) / (N.choose (k - 1) : ℝ)
      ≤ (1 - 1 / (k : ℝ)) * (1 - 1 / ((N - k + 1 : ℕ) : ℝ)) * (inner ℝ w w / (N.choose k : ℝ)) := hstepU
    _ ≤ (1 - 2 / (m : ℝ)) ^ 2 * (inner ℝ w w / (N.choose k : ℝ)) :=
          mul_le_mul_of_nonneg_right hU_fac hw_nn
    _ ≤ (1 - 2 / (m : ℝ)) ^ 2 * ((qEig N k 1 - ω) ^ 2 * (inner ℝ v v / (N.choose k : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hP_norm (le_of_lt hCNk_pos)
    _ = ((1 - 2 / (m : ℝ)) ^ 2 * (qEig N k 1 - ω) ^ 2) * (inner ℝ v v / (N.choose k : ℝ)) := by ring
    _ ≤ (r * (1 + r) / 2) ^ 2 * (inner ℝ v v / (N.choose k : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq_le hv_nn

/-- Helper for Proposition 2.1: mean-preservation and constant-vector action of `K + ω U`. -/
lemma opM_const_and_mean {n k : ℕ} (hk : 2 ≤ k) (hn : 4 * k ≤ n) (ω : ℝ) :
    let N := n - 1
    let opM := opK N k + ω • opU N k
    opM (eInd (k := k) ∅) = (1 + ω) • eInd (k := k - 1) ∅ ∧
    ∀ v : EuclideanSpace ℝ (KSet N k),
      (∑ T : KSet N k, v.ofLp T = 0) → ∑ R : KSet N (k - 1), (opM v).ofLp R = 0 := by
  intro N opM
  have h2kN : 2 * k ≤ N := by dsimp [N]; omega
  have hkN : k ≤ N := by dsimp [N]; omega
  have hCNk1_pos : (0 : ℝ) < (N.choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ N)
  let opPω : EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] EuclideanSpace ℝ (KSet N k) :=
    opP N k + ω • (LinearMap.id : EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] _)
  have hM_eq : ∀ v, opM v = opU N k (opPω v) := by
    intro v; ext R
    simp only [opM, opPω, opK_eq_opU_comp_opP (by omega) h2kN, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add, map_smul]
  have hP1 : opP N k (eInd (k := k) ∅) = eInd (k := k) ∅ := by
    simpa using (opP_filtration h2kN).1 (eInd ∅) ((mem_Vfilt0_iff _).mpr ⟨1, by simp⟩)
  have hU1 : opU N k (eInd (k := k) ∅) = eInd (k := k - 1) ∅ := by
    have := opU_eInd (by omega : 1 ≤ k) hkN ∅ (Nat.zero_le k)
    simpa using this
  constructor
  · rw [hM_eq]
    dsimp only [opPω, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [hP1, map_add, map_smul, hU1, add_smul, one_smul]
  · intro v hv
    rw [hM_eq]
    have hsum_P : ∑ T : KSet N k, (opPω v).ofLp T = 0 := by
      rw [← mem_Vfilt0_orth_iff, Submodule.mem_orthogonal]
      intro w hw
      obtain ⟨c0, rfl⟩ := (mem_Vfilt0_iff w).mp hw
      dsimp only [opPω, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
      rw [inner_add_right, inner_smul_right, inner_smul_left, inner_smul_left, opP_symm, hP1]
      have hv0 : inner ℝ (eInd (k := k) ∅) v = 0 :=
        ((mem_Vfilt0_orth_iff v).mpr hv) _ ((mem_Vfilt0_iff _).mpr ⟨1, by simp⟩)
      simp only [conj_trivial, hv0, mul_zero, add_zero]
    have hadj := opU_adjoint (by omega : 1 ≤ k) hkN (eInd (k := k - 1) ∅) (opPω v)
    have hUadj1 : opUAdj N k (eInd (k := k - 1) ∅) = eInd (k := k) ∅ := by
      have := opUAdj_eInd (by omega : 1 ≤ k) (∅ : Finset (Fin N)) (Nat.zero_le k)
      simpa using this
    rw [hUadj1] at hadj
    have hrhs0 : inner ℝ (eInd (k := k) ∅) (opPω v) = 0 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, eInd,
        Finset.empty_subset, ↓reduceIte, mul_one]
      exact hsum_P
    rw [hrhs0, zero_div, div_eq_zero_iff] at hadj
    have h0 := hadj.resolve_right hCNk1_pos.ne'
    simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, eInd,
      Finset.empty_subset, mul_one] using h0

/-- Algebraic conclusion of Proposition 2.1 from the spectral Cauchy-Schwarz bound. -/
lemma prop_2_1_algebra (r β γ gr ip : ℝ) (hr_pos : 0 < r) (hr_le : r ≤ 1 / 3)
    (hβ_pos : 0 < β) (hβ_le1 : β ≤ 1) (_hγ_nn : 0 ≤ γ) (hγ_le : γ ≤ r * β)
    (hlb : β * (r * gr) ≤ (1 + r * (1 - r) / 2) * β * γ + ip)
    (hCS : ip ^ 2 ≤ β * (1 - β) * ((r * (1 + r) / 2) ^ 2 * (γ * (1 - γ)))) :
    let ω := r * (1 - r) / 2
    (0 ≤ gr - (1 + ω) * β →
      (gr - (1 + ω) * β) ^ 2 ≤ ((1 + r) / 2) ^ 2 * r * (1 - β) * (1 - r * β)) ∧
    gr ≤ ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * β) := by
  intro ω
  have hγ_quad : γ * (1 - γ) ≤ r * β * (1 - r * β) := by
    have hrβ_le : r * β ≤ 1 / 3 := by nlinarith only [hr_pos, hr_le, hβ_pos, hβ_le1]
    nlinarith only [hγ_le, hrβ_le]
  have hdiff_le : r * β * (gr - (1 + ω) * β) ≤ ip := by
    have h1ω : 0 ≤ (1 + ω) * β := by
      dsimp only [ω]
      have : 0 ≤ 1 - r := by linarith only [hr_le]
      positivity
    have h2 : (1 + ω) * β * γ ≤ (1 + ω) * β * (r * β) := mul_le_mul_of_nonneg_left hγ_le h1ω
    have h3 : r * β * (gr - (1 + ω) * β) = β * (r * gr) - (1 + ω) * β * (r * β) := by ring
    dsimp only [ω] at h2 h3 ⊢; linarith only [hlb, h2, h3]
  have hsq_bound : 0 ≤ gr - (1 + ω) * β →
      (gr - (1 + ω) * β) ^ 2 ≤ ((1 + r) / 2) ^ 2 * r * (1 - β) * (1 - r * β) := by
    intro hnn
    have hrβ_pos : 0 < r * β := mul_pos hr_pos hβ_pos
    have hsq1 := pow_le_pow_left₀ (mul_nonneg (le_of_lt hrβ_pos) hnn) hdiff_le 2
    have hsq2 : (r * β * (gr - (1 + ω) * β)) ^ 2 ≤
        β * (1 - β) * ((r * (1 + r) / 2) ^ 2 * (r * β * (1 - r * β))) :=
      hsq1.trans (hCS.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hγ_quad (sq_nonneg _))
        (mul_nonneg (le_of_lt hβ_pos) (by linarith only [hβ_le1]))))
    have hfac : (r * β) ^ 2 * (gr - (1 + ω) * β) ^ 2 ≤
        (r * β) ^ 2 * (((1 + r) / 2) ^ 2 * r * (1 - β) * (1 - r * β)) := by
      have hL : (r * β * (gr - (1 + ω) * β)) ^ 2 = (r * β) ^ 2 * (gr - (1 + ω) * β) ^ 2 := by ring
      have hR : β * (1 - β) * ((r * (1 + r) / 2) ^ 2 * (r * β * (1 - r * β))) =
          (r * β) ^ 2 * (((1 + r) / 2) ^ 2 * r * (1 - β) * (1 - r * β)) := by ring
      rwa [← hL, ← hR]
    exact le_of_mul_le_mul_left hfac (sq_pos_of_pos hrβ_pos)
  refine ⟨hsq_bound, ?_⟩
  by_cases hnn : 0 ≤ gr - (1 + ω) * β
  · have hsq := hsq_bound hnn
    set A := r * (1 - β)
    set B := 1 - r * β
    have hA : 0 ≤ A := mul_nonneg (le_of_lt hr_pos) (by linarith only [hβ_le1])
    have hB : 0 ≤ B := by dsimp only [B]; nlinarith only [hr_pos, hr_le, hβ_pos, hβ_le1]
    have hamgm : ((1 + r) / 2) ^ 2 * A * B ≤ (((1 + r) / 4) * (2 * A + B / 2)) ^ 2 := by
      have h0 : 0 ≤ (2 * A - B / 2) ^ 2 := sq_nonneg _
      have h1 : 0 ≤ ((1 + r) / 4) ^ 2 := sq_nonneg _
      nlinarith only [h0, h1]
    have hle_sq : (gr - (1 + ω) * β) ^ 2 ≤ (((1 + r) / 4) * (2 * A + B / 2)) ^ 2 := by
      linarith only [hsq, hamgm]
    have hrhs_nn : 0 ≤ ((1 + r) / 4) * (2 * A + B / 2) := by positivity
    have hlin : gr - (1 + ω) * β ≤ ((1 + r) / 4) * (2 * A + B / 2) := by
      nlinarith only [hle_sq, hnn, hrhs_nn]
    dsimp only [A, B, ω] at hlin; linarith only [hlin]
  · push Not at hnn
    dsimp only [ω] at hnn ⊢
    have hident : ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * β) - (1 + r * (1 - r) / 2) * β =
        (1 + r) * (1 + 4 * r) * (1 - β) / 8 + (1 - r ^ 2) * β / 8 := by ring
    have hpos1 : 0 ≤ (1 + r) * (1 + 4 * r) * (1 - β) / 8 := by
      have : 0 ≤ 1 - β := by linarith only [hβ_le1]
      positivity
    have hpos2 : 0 ≤ (1 - r ^ 2) * β / 8 := by
      have : r ^ 2 ≤ 1 := by nlinarith only [hr_pos, hr_le]
      nlinarith only [this, hβ_pos]
    linarith only [hnn, hident, hpos1, hpos2]

end MMSProof
