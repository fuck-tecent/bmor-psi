import Mathlib

/-! Pure algebra for the base change block B2 of the pluriform rank problem. -/

namespace PluriRank.B2

open scoped Pointwise

noncomputable section

/-- scalarized m-pluriforms with coefficients in `S` -/
def P (k : Type) {K : Type} [Field k] [CommRing K] [Algebra k K] (δ : K → K) (m : ℕ) (S : Set K) :
    Submodule k K :=
  Submodule.span k {x | ∃ c ∈ S, ∃ u : Fin m → K, (∀ j, u j ∈ S) ∧ x = c * ∏ j, δ (u j)}

/-- products of spans -/
lemma prod_mem_span {k L : Type} [Field k] [CommRing L] [Algebra k L] (X : ℕ → Set L) (Y : Set L)
    (hXY : ∀ m, X m * Y ⊆ X (m + 1)) :
    ∀ (m : ℕ) (c : L) (y : Fin m → L), c ∈ Submodule.span k (X 0) →
      (∀ j, y j ∈ Submodule.span k Y) → c * ∏ j, y j ∈ Submodule.span k (X m) := by
  intro m
  induction m with
  | zero => intro c y hc _; simpa using hc
  | succ m ih =>
    intro c y hc hy
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    have h1 := ih c (fun j => y (Fin.castSucc j)) hc (fun j => hy _)
    have h2 := Submodule.mul_mem_mul h1 (hy (Fin.last m))
    rw [Submodule.span_mul_span] at h2
    exact Submodule.span_mono (hXY m) h2

lemma gens_mul_subset {K : Type} [CommRing K] (δ : K → K) (S : Set K)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (m : ℕ) :
    {x | ∃ c ∈ S, ∃ u : Fin m → K, (∀ j, u j ∈ S) ∧ x = c * ∏ j, δ (u j)} *
      {x | ∃ s ∈ S, ∃ b ∈ S, x = s * δ b} ⊆
      {x | ∃ c ∈ S, ∃ u : Fin (m + 1) → K, (∀ j, u j ∈ S) ∧ x = c * ∏ j, δ (u j)} := by
  rintro _ ⟨x, ⟨c, hc, u, hu, rfl⟩, y, ⟨s, hs, b, hb, rfl⟩, rfl⟩
  refine ⟨c * s, hS _ hc _ hs, Fin.snoc u b, fun j => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using hb
    · simpa using hu j
  · simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    ring

/-- `a * ∏ x_j ∈ P m S` when each `x_j` is a combination of `s * δ b`. -/
lemma prod_mem_P {k K : Type} [Field k] [CommRing K] [Algebra k K] (δ : K → K) (S : Set K)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (m : ℕ) (a : K) (ha : a ∈ S) (x : Fin m → K)
    (hx : ∀ j, x j ∈ Submodule.span k {x | ∃ s ∈ S, ∃ b ∈ S, x = s * δ b}) :
    a * ∏ j, x j ∈ P k δ m S := by
  refine prod_mem_span (k := k)
    (fun m => {x | ∃ c ∈ S, ∃ u : Fin m → K, (∀ j, u j ∈ S) ∧ x = c * ∏ j, δ (u j)}) _
    (gens_mul_subset δ S hS) m a x (Submodule.subset_span ⟨a, ha, Fin.elim0, fun j => j.elim0, by simp⟩) hx

lemma P_mul_mem {k K : Type} [Field k] [CommRing K] [Algebra k K] (δ : K → K) (S : Set K)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (m : ℕ) {s : K} (hs : s ∈ S) {v : K} (hv : v ∈ P k δ m S) :
    s * v ∈ P k δ m S := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    exact Submodule.subset_span ⟨s * c, hS _ hs _ hc, u, hu, by ring⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

lemma P_mono {k K : Type} [Field k] [CommRing K] [Algebra k K] (δ : K → K) (m : ℕ) {S T : Set K}
    (h : S ⊆ T) : P k δ m S ≤ P k δ m T :=
  Submodule.span_mono (by
    rintro _ ⟨c, hc, u, hu, rfl⟩
    exact ⟨c, h hc, u, fun j => h (hu j), rfl⟩)

/-- localization step: elements of `P m T` become elements of `P m A` after multiplying by
a good denominator. -/
lemma P_clear {k K : Type} [Field k] [Field K] [Algebra k K] (δ : Derivation k K K) (m : ℕ)
    (A T : Set K) (hA : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) (G : Submonoid K) (hGA : ∀ g ∈ G, g ∈ A)
    (hT : ∀ t ∈ T, ∃ g ∈ G, t * g ∈ A) (v : K) (hv : v ∈ P k δ m T) :
    ∃ g ∈ G, g * v ∈ P k δ m A := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    obtain ⟨g0, hg0, ha0⟩ := hT c hc
    choose g hg ha using fun j => hT (u j) (hu j)
    refine ⟨g0 * ∏ j, g j ^ 2, mul_mem hg0 (prod_mem fun j _ => pow_mem (hg j) 2), ?_⟩
    have key : ∀ j, g j ^ 2 * δ (u j) = g j * δ (u j * g j) - (u j * g j) * δ (g j) := by
      intro j
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    have : (g0 * ∏ j, g j ^ 2) * (c * ∏ j, δ (u j)) =
        (c * g0) * ∏ j, (g j * δ (u j * g j) - (u j * g j) * δ (g j)) := by
      rw [← Finset.prod_congr rfl (fun j _ => key j), Finset.prod_mul_distrib]
      ring
    rw [this]
    refine prod_mem_P δ A hA m _ ha0 _ fun j => ?_
    refine sub_mem (Submodule.subset_span ⟨g j, hGA _ (hg j), _, ha j, rfl⟩)
      (Submodule.subset_span ⟨u j * g j, ha j, g j, hGA _ (hg j), rfl⟩)
  | zero => exact ⟨1, one_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g1, hg1, h1⟩ := hx
    obtain ⟨g2, hg2, h2⟩ := hy
    refine ⟨g1 * g2, mul_mem hg1 hg2, ?_⟩
    have : g1 * g2 * (x + y) = g2 * (g1 * x) + g1 * (g2 * y) := by ring
    rw [this]
    exact add_mem (P_mul_mem _ A hA m (hGA _ hg2) h1) (P_mul_mem _ A hA m (hGA _ hg1) h2)
  | smul r x _ hx =>
    obtain ⟨g1, hg1, h1⟩ := hx
    exact ⟨g1, hg1, by rw [mul_smul_comm]; exact Submodule.smul_mem _ r h1⟩


section BaseChange

variable {F E K L : Type} [Field F] [Field E] [Field K] [Field L] [Algebra F E] [Algebra F K]
  [Algebra E L] (φ : K →+* L)
  (hc : ∀ r : F, φ (algebraMap F K r) = algebraMap E L (algebraMap F E r))

include hc in
lemma phi_smul (r : F) (x : K) : φ (r • x) = (algebraMap F E r) • φ x := by
  rw [Algebra.smul_def, map_mul, hc, Algebra.smul_def]

include hc in
/-- base change of the scalarized pluriforms of an affine piece -/
lemma P_baseChange (δK : Derivation F K K) (δL : Derivation E L L)
    (hδ : ∀ a, δL (φ a) = φ (δK a)) (m : ℕ) (A : Set K) (hA : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A)
    (h1 : (1 : K) ∈ A) (B : Set L) (hB : B ⊆ Submodule.span E (φ '' A)) (hAB : φ '' A ⊆ B) :
    P E δL m B = Submodule.span E (φ '' P F δK m A) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨c, hc', u, hu, rfl⟩
    have key := prod_mem_span (k := E)
      (fun m => φ '' {x | ∃ c ∈ A, ∃ u : Fin m → K, (∀ j, u j ∈ A) ∧ x = c * ∏ j, δK (u j)})
      (φ '' {x | ∃ s ∈ A, ∃ b ∈ A, x = s * δK b}) ?_ m c (fun j => δL (u j)) ?_ ?_
    · refine Submodule.span_mono ?_ key
      exact Set.image_mono Submodule.subset_span
    · intro m
      rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x * y, gens_mul_subset δK A hA m ⟨x, hx, y, hy, rfl⟩, map_mul φ x y⟩
    · refine Submodule.span_mono ?_ (hB hc')
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, ⟨a, ha, Fin.elim0, fun j => j.elim0, by simp⟩, rfl⟩
    · intro j
      suffices H : ∀ z ∈ Submodule.span E (φ '' A), δL z ∈ Submodule.span E
          (φ '' {x | ∃ s ∈ A, ∃ b ∈ A, x = s * δK b}) from H _ (hB (hu j))
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        rw [hδ]
        exact Submodule.subset_span ⟨δK a, ⟨1, h1, a, ha, by ring⟩, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul e x _ hx => rw [Derivation.map_smul]; exact Submodule.smul_mem _ e hx
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc', u, hu, rfl⟩ := hx
      refine Submodule.subset_span ⟨φ c, hAB ⟨c, hc', rfl⟩, fun j => φ (u j),
        fun j => hAB ⟨u j, hu j, rfl⟩, ?_⟩
      simp only [map_mul, map_prod, hδ]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [phi_smul φ hc]; exact Submodule.smul_mem _ _ hx

variable {ι : Type} [Fintype ι] (b : Module.Basis ι F E)

include hc in
lemma smul_phi (e : E) (n : K) : algebraMap E L e * φ n =
    ∑ j, algebraMap E L (b j) * φ (algebraMap F K (b.repr e j) * n) := by
  conv_lhs => rw [← b.sum_repr e]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Algebra.smul_def, map_mul, hc]
  ring

include hc in
lemma mem_span_iff (N : Submodule F K) (x : L) : x ∈ Submodule.span E (φ '' N) ↔
    ∃ n : ι → K, (∀ i, n i ∈ N) ∧ x = ∑ i, algebraMap E L (b i) * φ (n i) := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n0, hn0, rfl⟩ := hx
      refine ⟨fun j => algebraMap F K (b.repr 1 j) * n0, fun j => ?_, ?_⟩
      · show algebraMap F K (b.repr 1 j) * n0 ∈ N
        rw [← Algebra.smul_def]; exact N.smul_mem _ hn0
      · rw [← smul_phi φ hc b, map_one, one_mul]
    | zero => exact ⟨0, fun _ => N.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n1, h1, rfl⟩ := hx
      obtain ⟨n2, h2, rfl⟩ := hy
      refine ⟨n1 + n2, fun i => N.add_mem (h1 i) (h2 i), ?_⟩
      simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
    | smul e x _ hx =>
      obtain ⟨n, hn, rfl⟩ := hx
      refine ⟨fun j => ∑ i, algebraMap F K (b.repr (e * b i) j) * n i, fun j => ?_, ?_⟩
      · exact N.sum_mem fun i _ => by rw [← Algebra.smul_def]; exact N.smul_mem _ (hn i)
      · rw [Algebra.smul_def, Finset.mul_sum]
        have h : ∀ i, algebraMap E L e * (algebraMap E L (b i) * φ (n i)) =
            ∑ j, algebraMap E L (b j) * φ (algebraMap F K (b.repr (e * b i) j) * n i) := fun i => by
          rw [← mul_assoc, ← map_mul, smul_phi φ hc b]
        simp only [h, map_sum, Finset.mul_sum]
        exact Finset.sum_comm
  · rintro ⟨n, hn, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n i, hn i, rfl⟩)

variable (hLD : ∀ n : ι → K, ∑ i, algebraMap E L (b i) * φ (n i) = 0 → ∀ i, n i = 0)

include hc hLD in
lemma iInf_span {U : Type} [Nonempty U] (N : U → Submodule F K) :
    ⨅ V, Submodule.span E (φ '' (N V : Set K)) = Submodule.span E (φ '' ((⨅ V, N V : Submodule F K) : Set K)) := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_iInf] at hx
    obtain ⟨V0⟩ := ‹Nonempty U›
    obtain ⟨n, hn, rfl⟩ := (mem_span_iff φ hc b _ _).mp (hx V0)
    refine (mem_span_iff φ hc b _ _).mpr ⟨n, fun i => ?_, rfl⟩
    rw [Submodule.mem_iInf]
    intro V
    obtain ⟨n', hn', he⟩ := (mem_span_iff φ hc b _ _).mp (hx V)
    have h0 := hLD (n - n') (by
      simp only [Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]
      rw [← he, sub_self])
    have : n i = n' i := sub_eq_zero.mp (h0 i)
    rw [this]; exact hn' i
  · exact le_iInf fun V => Submodule.span_mono (Set.image_mono (iInf_le N V))

include hc hLD in
lemma finrank_span_eq (N : Submodule F K) :
    Module.finrank E (Submodule.span E (φ '' (N : Set K))) = Module.finrank F N := by
  let v := Module.Basis.ofVectorSpace F N
  let w : Module.Basis.ofVectorSpaceIndex F N → L := fun α => φ (v α : K)
  have hspan : Submodule.span E (Set.range w) = Submodule.span E (φ '' (N : Set K)) := by
    apply le_antisymm
    · exact Submodule.span_mono (by rintro _ ⟨α, rfl⟩; exact ⟨v α, (v α).2, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, hn, rfl⟩
      suffices H : ∀ y : N, y ∈ Submodule.span F (Set.range v) →
          φ (y : K) ∈ Submodule.span E (Set.range w) from
        H ⟨n, hn⟩ (by rw [v.span_eq]; trivial)
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨α, rfl⟩ := hy
        exact Submodule.subset_span ⟨α, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => simp only [Submodule.coe_add, map_add]; exact add_mem hx hy
      | smul r x _ hx =>
        simp only [Submodule.coe_smul]
        rw [phi_smul φ hc]
        exact Submodule.smul_mem _ _ hx
  have hli : LinearIndependent E w := by
    rw [linearIndependent_iff']
    intro s g hg α hα
    have hsum : ∑ j, algebraMap E L (b j) *
        φ (∑ β ∈ s, algebraMap F K (b.repr (g β) j) * (v β : K)) = 0 := by
      rw [← hg]
      simp only [map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Algebra.smul_def, smul_phi φ hc b]
    have hj := hLD _ hsum
    have hv0 : ∀ j, ∑ β ∈ s, b.repr (g β) j • v β = 0 := by
      intro j
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, Algebra.smul_def, Submodule.coe_zero]
      exact hj j
    have h2 : ∀ j, b.repr (g α) j = 0 := fun j =>
      (linearIndependent_iff'.mp v.linearIndependent) s (fun β => b.repr (g β) j) (hv0 j) α hα
    have : b.repr (g α) = 0 := Finsupp.ext h2
    simpa using this
  have h1 := rank_span hli
  rw [hspan, Cardinal.mk_range_eq w hli.injective] at h1
  have h2 := v.mk_eq_rank''
  rw [Module.finrank, Module.finrank, h1, h2]

end BaseChange

section Scal

variable {k K : Type} [Field k] [Field K] [Algebra k K] (ω0 : KaehlerDifferential k K)

/-- a coordinate functional with value one at `ω0` -/
def coord (h0 : ω0 ≠ 0) : Module.Dual K (KaehlerDifferential k K) :=
  (Classical.choose (Module.Projective.exists_dual_ne_zero K h0) ω0)⁻¹ •
    Classical.choose (Module.Projective.exists_dual_ne_zero K h0)

lemma coord_self (h0 : ω0 ≠ 0) : coord ω0 h0 ω0 = 1 := by
  have := Classical.choose_spec (Module.Projective.exists_dual_ne_zero K h0)
  simp only [coord, LinearMap.smul_apply, smul_eq_mul]
  exact inv_mul_cancel₀ this

/-- the derivation `d/dω0` -/
def coordD (h0 : ω0 ≠ 0) : Derivation k K K :=
  (coord ω0 h0).compDer (KaehlerDifferential.D k K)

lemma D_eq (h0 : ω0 ≠ 0) (hω : ∀ ω : KaehlerDifferential k K, ∃ c : K, ω = c • ω0) (a : K) :
    KaehlerDifferential.D k K a = coordD ω0 h0 a • ω0 := by
  obtain ⟨c, hc⟩ := hω (KaehlerDifferential.D k K a)
  have : coordD ω0 h0 a = c := by
    show coord ω0 h0 (KaehlerDifferential.D k K a) = c
    rw [hc, map_smul, coord_self, smul_eq_mul, mul_one]
  rw [this, hc]

/-- `x ↦ x • ω0^{⊗ m}` -/
def Lam (m : ℕ) : K →ₗ[k] TensorPower K m (KaehlerDifferential k K) where
  toFun x := x • PiTensorProduct.tprod K (fun _ : Fin m => ω0)
  map_add' x y := add_smul _ _ _
  map_smul' r x := by
    simp only [RingHom.id_apply]
    rw [Algebra.smul_def, mul_smul, algebraMap_smul]

lemma Lam_injective (h0 : ω0 ≠ 0) (m : ℕ) : Function.Injective (Lam ω0 m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  by_contra hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K h0
  let ml := (MultilinearMap.mkPiAlgebra K (Fin m) K).compLinearMap (fun _ => φ)
  let Ψ : TensorPower K m (KaehlerDifferential k K) →ₗ[K] K := PiTensorProduct.lift ml
  have hval : Ψ (Lam ω0 m x) = x * (φ ω0) ^ m := by
    simp [Ψ, ml, Lam]
  rw [hx, map_zero] at hval
  exact mul_ne_zero hne (pow_ne_zero m hφ) hval.symm

lemma span_eq_map (h0 : ω0 ≠ 0) (hω : ∀ ω : KaehlerDifferential k K, ∃ c : K, ω = c • ω0)
    (m : ℕ) (S : Set K) :
    Submodule.span k {ω : TensorPower K m (KaehlerDifferential k K) | ∃ c ∈ S, ∃ u : Fin m → K,
      (∀ j, u j ∈ S) ∧ ω = c • PiTensorProduct.tprod K (fun j => KaehlerDifferential.D k K (u j))} =
      (P k (coordD ω0 h0) m S).map (Lam ω0 m) := by
  rw [P, Submodule.map_span]
  congr 1
  ext ω
  constructor
  · rintro ⟨c, hc, u, hu, rfl⟩
    refine ⟨c * ∏ j, coordD ω0 h0 (u j), ⟨c, hc, u, hu, rfl⟩, ?_⟩
    have h2 := (PiTensorProduct.tprod K (s := fun _ : Fin m => KaehlerDifferential k K)).map_smul_univ
      (fun j => coordD ω0 h0 (u j)) (fun _ => ω0)
    simp only [Lam, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show (fun j => KaehlerDifferential.D k K (u j)) = fun j => coordD ω0 h0 (u j) • ω0 from
      funext fun j => D_eq ω0 h0 hω (u j), h2, smul_smul]
    rfl
  · rintro ⟨_, ⟨c, hc, u, hu, rfl⟩, rfl⟩
    refine ⟨c, hc, u, hu, ?_⟩
    have h2 := (PiTensorProduct.tprod K (s := fun _ : Fin m => KaehlerDifferential k K)).map_smul_univ
      (fun j => coordD ω0 h0 (u j)) (fun _ => ω0)
    simp only [Lam, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show (fun j => KaehlerDifferential.D k K (u j)) = fun j => coordD ω0 h0 (u j) • ω0 from
      funext fun j => D_eq ω0 h0 hω (u j), h2, smul_smul]
    rfl

lemma finrank_iInf_eq (h0 : ω0 ≠ 0) (hω : ∀ ω : KaehlerDifferential k K, ∃ c : K, ω = c • ω0)
    (m : ℕ) {ι : Type} [Nonempty ι] (S : ι → Set K) :
    Module.finrank k ↥(⨅ i, Submodule.span k {ω : TensorPower K m (KaehlerDifferential k K) |
      ∃ c ∈ S i, ∃ u : Fin m → K, (∀ j, u j ∈ S i) ∧
        ω = c • PiTensorProduct.tprod K (fun j => KaehlerDifferential.D k K (u j))}) =
      Module.finrank k ↥(⨅ i, P k (coordD ω0 h0) m (S i)) := by
  rw [iInf_congr fun i => span_eq_map ω0 h0 hω m (S i)]
  rw [← Submodule.map_iInf _ (Lam_injective ω0 h0 m)]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Lam_injective ω0 h0 m) _)).symm

end Scal

end

end PluriRank.B2
