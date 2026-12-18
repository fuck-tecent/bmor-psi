import Mathlib
import Conjectures.BenGreen.U4Quadratic.Entropy
import Conjectures.BenGreen.U4Transfer.QuadLift
import Conjectures.BenGreen.U4Transfer.SubspaceSelect
import Conjectures.BenGreen.U4Transfer.MatrixExact
import Conjectures.BenGreen.U4Transfer.InterCoverAndSchedule
import Conjectures.BenGreen.U4Transfer.TripleExact
import Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge

/-!
# TripleExact Bridge Discharging `U4Steps1to4Bridge.TripleExactUpstreamHyp`

Connects `TripleExact.build_triple_exact_config` directly into
`U4Steps1to4Bridge.TripleExactUpstreamHyp`:
- Section 1: Exact bijection from `U4Steps1to4Bridge` low-rank triples into `TripleExact.quads`.
- Section 2: Pure `LinearMap` / `Submodule` orthogonal complement and `J(x, y)` decomposition
  (`exists_proj_avoid`, `extract_J_decomp`, double-orthogonal `ortho_ortho_eq`).
- Section 3: Single local selection step (`local_step_2B5`) via fiberwise
  `SubspaceSelect.subspace_inter_cover_of_single`, Cauchy-Schwarz on `z`- and `y`-fibers,
  and pullback along any linear equivalence `Config V ≃ (V × V) × V`.
- Section 4: Sequential 72-step local fold (all 6 permutations × 4 `configPair`s × 3 cyclic
  triangle projections) + 12 `V0` steps + 3 `V1` steps = 87 sequential nesting steps (well
  inside the 162-step `Dstar R` budget), exporting `triple_exact_bridge : TripleExactUpstreamHyp p`.
-/

open scoped BigOperators
open Finset Classical PFRLogM

namespace Conjectures.BenGreen.U4Transfer.TripleExactBridgeCore

noncomputable section

open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.SubspaceSelect
open Conjectures.BenGreen.U4Transfer.MatrixExact hiding dotV_comm inS_add inS_neg inS_sub
open Conjectures.BenGreen.U4Transfer.InterCoverAndSchedule
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge

/-! ## Section 1: Compatibility with `TripleExact` and Quadruple Bijection -/

lemma isSymMat_of_dotV {p n : ℕ} [Fact p.Prime] {M : MatSpace p n}
    (hM : ∀ x y, dotV (M x) y = dotV (M y) x) :
    TripleExact.isSymMat M := by
  intro x y
  change dotV (M x) y = dotV x (M y)
  rw [hM x y, dotV_comm]

lemma dotV_of_isSymMat {p n : ℕ} [Fact p.Prime] {M : MatSpace p n}
    (hM : TripleExact.isSymMat M) :
    ∀ x y, dotV (M x) y = dotV (M y) x := by
  intro x y
  have h := hM x y
  change dotV (M x) y = dotV x (M y) at h
  rw [h, dotV_comm]

lemma filter_triples_le_quads_card {p n : ℕ} [Fact p.Prime]
    (H' : Finset (VSpace p n)) (M : VSpace p n → MatSpace p n) (r0 : ℕ) :
    ((Finset.univ.filter (fun q : VSpace p n × VSpace p n × VSpace p n =>
      q.1 ∈ H' ∧ q.2.1 ∈ H' ∧ q.2.2 ∈ H' ∧ (q.1 + q.2.1 - q.2.2) ∈ H' ∧
      Module.finrank (ZMod p)
        (LinearMap.range (M q.1 + M q.2.1 - M q.2.2 - M (q.1 + q.2.1 - q.2.2))) ≤ r0)).card : ℝ) ≤
      ((TripleExact.quads H' (fun a b c d =>
        TripleExact.rk (M a + M d - M b - M c) ≤ r0)).card : ℝ) := by
  exact_mod_cast Finset.card_le_card_of_injOn
    (fun q : VSpace p n × VSpace p n × VSpace p n => (q.1, q.2.2, q.1 + q.2.1 - q.2.2, q.2.1))
    (by
      intro q hq
      have h := (Finset.mem_filter.mp hq).2
      rcases h with ⟨h1, h2, h3, h4, hrk⟩
      have into {G : Type} [AddCommGroup G] (S : Finset G) (P : G → G → G → G → Prop)
          (a b c d : G) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
          (he : a + d = b + c) (hP : P a b c d) : (a,b,c,d) ∈ TripleExact.quads S P :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr
          ⟨hb, Finset.mem_product.mpr ⟨hc, hd⟩⟩⟩, he, hP⟩
      exact into H' (fun a b c d => TripleExact.rk (M a + M d - M b - M c) ≤ r0)
        _ _ _ _ h1 h3 h4 h2 (by abel) hrk)
    (by
      intro q1 _ q2 _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1 (Prod.ext heq.2.2.2 heq.2.1))

/-! ## Section 2: Pure Linear Algebra for `ortho`, `inS`, and `J(x, y)` -/

lemma ortho_ortho_eq {p n : ℕ} [Fact p.Prime]
    (U : Submodule (ZMod p) (VSpace p n)) :
    ortho (ortho U) = U := by
  have hle : U ≤ ortho (ortho U) := by
    intro u hu v hv
    rw [dotV_comm]
    exact hv u hu
  have hdim_eq : ∀ A : Submodule (ZMod p) (VSpace p n),
      Module.finrank (ZMod p) (ortho A) + Module.finrank (ZMod p) A = n := by
    intro A
    have hrn := LinearMap.finrank_range_add_finrank_ker (orthoRestrictLinear A)
    rw [ker_orthoRestrictLinear] at hrn
    have hsurj : Function.Surjective (orthoRestrictLinear A) := by
      intro φ
      obtain ⟨ψ, hψ⟩ := LinearMap.dualMap_surjective_of_injective A.injective_subtype φ
      obtain ⟨v, hv⟩ := (dotDualLinear_bijective p n).2 ψ
      refine ⟨v, ?_⟩
      change A.subtype.dualMap (dotDualLinear p n v) = φ
      rw [hv, hψ]
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq] at hrn
    have hV : Module.finrank (ZMod p) (VSpace p n) = n := by simp [VSpace]
    rw [hV] at hrn
    omega
  have h1 := hdim_eq U
  have h2 := hdim_eq (ortho U)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

lemma inS_of_range_le {p n : ℕ} [Fact p.Prime]
    {U W : Submodule (ZMod p) (VSpace p n)} {M : MatSpace p n}
    (h : LinearMap.range M ≤ U) : inS U W M := by
  intro x y hy _
  exact hy (M x) (h ⟨x, rfl⟩)

lemma inS_of_transpose_range_le {p n : ℕ} [Fact p.Prime]
    {U W : Submodule (ZMod p) (VSpace p n)} {M : MatSpace p n}
    (h : LinearMap.range (transposeLinear M) ≤ W) : inS U W M := by
  intro x y _ hx
  rw [← dotV_transposeLinear]
  exact hx (transposeLinear M y) (h ⟨y, rfl⟩)

lemma inS_symm_swap {p n : ℕ} [Fact p.Prime]
    {U W : Submodule (ZMod p) (VSpace p n)} {M : MatSpace p n}
    (hM : ∀ x y, dotV (M x) y = dotV (M y) x) (h : inS U W M) : inS W U M := by
  intro x y hy hx
  rw [hM x y]
  exact h y x hx hy

lemma inS_add {p n : ℕ} [Fact p.Prime]
    {U W : Submodule (ZMod p) (VSpace p n)} {M1 M2 : MatSpace p n}
    (h1 : inS U W M1) (h2 : inS U W M2) : inS U W (M1 + M2) := by
  intro x y hy hx
  rw [LinearMap.add_apply, dotV_add_left, h1 x y hy hx, h2 x y hy hx, add_zero]

lemma inS_neg {p n : ℕ} [Fact p.Prime]
    {U W : Submodule (ZMod p) (VSpace p n)} {M : MatSpace p n}
    (h : inS U W M) : inS U W (-M) := by
  intro x y hy hx
  have hneg : dotV (-M x) y = -dotV (M x) y := by
    simp [dotV, Finset.sum_neg_distrib]
  rw [LinearMap.neg_apply, hneg, h x y hy hx, neg_zero]

lemma inS_sub {p n : ℕ} [Fact p.Prime]
    {U W : Submodule (ZMod p) (VSpace p n)} {M1 M2 : MatSpace p n}
    (h1 : inS U W M1) (h2 : inS U W M2) : inS U W (M1 - M2) := by
  rw [sub_eq_add_neg]
  exact inS_add h1 (inS_neg h2)

lemma transposeLinear_symm_eq {p n : ℕ} [Fact p.Prime] {M : MatSpace p n}
    (hM : ∀ x y, dotV (M x) y = dotV (M y) x) :
    transposeLinear M = M := by
  apply LinearMap.ext
  intro x
  funext i
  have h1 := dotV_transposeLinear M x (Pi.single i 1)
  have h2 := hM x (Pi.single i 1)
  have h3 : ∀ v : VSpace p n, dotV v (Pi.single i 1) = v i := by
    intro v; simp only [dotV]; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  rw [h3] at h1
  rw [h3] at h2
  exact h1.trans h2.symm

lemma transposeLinear_comp {p n : ℕ} [Fact p.Prime] (A B : MatSpace p n) :
    transposeLinear (A.comp B) = (transposeLinear B).comp (transposeLinear A) := by
  apply LinearMap.ext
  intro x
  funext i
  have h3 : ∀ v : VSpace p n, dotV v (Pi.single i 1) = v i := by
    intro v; simp only [dotV]; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have h1 := dotV_transposeLinear (A.comp B) x (Pi.single i 1)
  have h2 := dotV_transposeLinear B (transposeLinear A x) (Pi.single i 1)
  have h4 := dotV_transposeLinear A x (B (Pi.single i 1))
  rw [h3] at h1 h2
  rw [LinearMap.comp_apply] at h1 ⊢
  rw [h1, ← h4, h2, dotV_comm]

lemma transposeLinear_invol {p n : ℕ} [Fact p.Prime] (A : MatSpace p n) :
    transposeLinear (transposeLinear A) = A := by
  apply LinearMap.ext
  intro x
  funext i
  have h3 : ∀ v : VSpace p n, dotV v (Pi.single i 1) = v i := by
    intro v; simp only [dotV]; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have h1 := dotV_transposeLinear (transposeLinear A) x (Pi.single i 1)
  have h2 := dotV_transposeLinear A (Pi.single i 1) x
  rw [h3] at h1
  rw [h1, h2, h3]

set_option maxHeartbeats 1000000 in
/-- Given subspaces `U, Y`, constructs a linear projection `P` with `range P <= U`,
    `Y <= ker P`, and `(id - P)(U sup Y) <= Y`. -/
lemma exists_proj_avoid {p n : ℕ} [Fact p.Prime]
    (U Y : Submodule (ZMod p) (VSpace p n)) :
    ∃ P : MatSpace p n,
      LinearMap.range P ≤ U ∧
      (∀ y ∈ Y, P y = 0) ∧
      (∀ w ∈ U ⊔ Y, w - P w ∈ Y) := by
  -- Choose a complement `C0` of `(U ⊓ Y)` inside `U`.
  let K : Submodule (ZMod p) U := (U ⊓ Y).comap U.subtype
  obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl K
  let C : Submodule (ZMod p) (VSpace p n) := C0.map U.subtype
  have hCU : C ≤ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hCY_disj : Disjoint C Y := by
    rw [Submodule.disjoint_def]
    intro v hvC hvY
    rcases hvC with ⟨⟨x, hxU⟩, hxC0, rfl⟩
    have hxK : (⟨x, hxU⟩ : U) ∈ K := ⟨hxU, hvY⟩
    have hx0 : (⟨x, hxU⟩ : U) = 0 := Submodule.disjoint_def.mp hC0.disjoint _ hxK hxC0
    exact congrArg Subtype.val hx0
  have hCY_sup : C ⊔ Y = U ⊔ Y := by
    apply le_antisymm (sup_le (hCU.trans le_sup_left) le_sup_right)
    apply sup_le _ le_sup_right
    intro u huU
    have hmem : (⟨u, huU⟩ : U) ∈ C0 ⊔ K := by
      rw [sup_comm, hC0.codisjoint.eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨c, hc, k, hk, hck⟩
    have hval : c.1 + k.1 = u := congrArg Subtype.val hck
    rw [← hval]
    exact Submodule.add_mem_sup ⟨c, hc, rfl⟩ hk.2
  -- Extend `C ⊔ Y` to all of `V` via a complement `D`.
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (C ⊔ Y)
  have hcompl : IsCompl C (Y ⊔ D) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro v hvC hvYD
      rcases Submodule.mem_sup.mp hvYD with ⟨y, hy, d, hd, rfl⟩
      have hdCY : d ∈ C ⊔ Y := by
        have h1 : y + d - y ∈ C ⊔ Y :=
          Submodule.sub_mem _ (Submodule.mem_sup_left hvC) (Submodule.mem_sup_right hy)
        simpa using h1
      have hd0 : d = 0 := Submodule.disjoint_def.mp hD.disjoint d hdCY hd
      subst hd0
      rw [add_zero] at hvC ⊢
      exact Submodule.disjoint_def.mp hCY_disj y hvC hy
    · rw [codisjoint_iff, ← sup_assoc, hD.codisjoint.eq_top]
  let P : MatSpace p n := C.subtype.comp (Submodule.projectionOnto C (Y ⊔ D) hcompl)
  refine ⟨P, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact hCU (Submodule.projectionOnto C (Y ⊔ D) hcompl v).2
  · intro y hy
    change ((Submodule.projectionOnto C (Y ⊔ D) hcompl y : C) : VSpace p n) = 0
    have hyYD : y ∈ Y ⊔ D := Submodule.mem_sup_left hy
    change ((Submodule.projectionOnto C (Y ⊔ D) hcompl (⟨y, hyYD⟩ : (Y ⊔ D : Submodule (ZMod p) (VSpace p n))) : C) : VSpace p n) = 0
    rw [Submodule.projectionOnto_apply_right hcompl ⟨y, hyYD⟩]
    rfl
  · intro w hw
    rw [← hCY_sup] at hw
    rcases Submodule.mem_sup.mp hw with ⟨c, hc, y, hy, rfl⟩
    have hPc : P c = c := by
      change ((Submodule.projectionOnto C (Y ⊔ D) hcompl c : C) : VSpace p n) = c
      rw [Submodule.projectionOnto_apply_of_mem_left hcompl hc]
    have hPy : P y = 0 := by
      have hyYD : y ∈ Y ⊔ D := Submodule.mem_sup_left hy
      change ((Submodule.projectionOnto C (Y ⊔ D) hcompl (⟨y, hyYD⟩ : (Y ⊔ D : Submodule (ZMod p) (VSpace p n))) : C) : VSpace p n) = 0
      rw [Submodule.projectionOnto_apply_right hcompl ⟨y, hyYD⟩]
      rfl
    rw [map_add, hPc, hPy, add_zero]
    simpa using hy

set_option maxHeartbeats 1000000 in
/-- Extracts `J` with `range J <= Ux`, `range (J^T) <= Ux`, and `K - J ∈ inS Uy Uz`
    from `K ∈ inS (Ux ⊔ Uy) Uz ∩ inS Uy (Ux ⊔ Uz)`. -/
lemma extract_J_decomp {p n : ℕ} [Fact p.Prime]
    {Ux Uy Uz : Submodule (ZMod p) (VSpace p n)} {K : MatSpace p n}
    (hK_symm : ∀ x y, dotV (K x) y = dotV (K y) x)
    (hK1 : inS (Ux ⊔ Uy) Uz K) (hK2 : inS Uy (Ux ⊔ Uz) K) :
    ∃ J : MatSpace p n,
      LinearMap.range J ≤ Ux ∧
      LinearMap.range (transposeLinear J) ≤ Ux ∧
      inS Uy Uz (K - J) := by
  obtain ⟨pL, hpL_rng, hpL_ker, hpL_id⟩ := exists_proj_avoid Ux Uy
  obtain ⟨pR, hpR_rng, hpR_ker, hpR_id⟩ := exists_proj_avoid Ux Uz
  let J : MatSpace p n := pL.comp (K.comp (transposeLinear pR))
  refine ⟨J, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact hpL_rng ⟨_, rfl⟩
  · rintro _ ⟨v, rfl⟩
    have htr : transposeLinear J = pR.comp (K.comp (transposeLinear pL)) := by
      simp only [J, transposeLinear_comp, transposeLinear_invol, transposeLinear_symm_eq hK_symm]
      rfl
    rw [htr]
    exact hpR_rng ⟨_, rfl⟩
  · intro u v hv hu
    -- Step 1: `K u ∈ Ux ⊔ Uy` since `u ∈ ortho Uz` and `hK1`.
    have hKu_mem : K u ∈ Ux ⊔ Uy := by
      rw [← ortho_ortho_eq (Ux ⊔ Uy)]
      intro w hw
      rw [dotV_comm]
      exact hK1 u w hw hu
    have h1 : dotV (K u) v = dotV (pL (K u)) v := by
      have hdiff : dotV (K u - pL (K u)) v = 0 := by
        exact hv _ (hpL_id (K u) hKu_mem)
      have hsub : dotV (K u - pL (K u)) v = dotV (K u) v - dotV (pL (K u)) v := by
        simp [dotV, sub_mul, Finset.sum_sub_distrib]
      rw [hsub, sub_eq_zero] at hdiff
      exact hdiff
    -- Step 2: `pL^T v ∈ ortho Uy`.
    have hpLv : transposeLinear pL v ∈ ortho Uy := by
      intro y hy
      rw [dotV_comm, dotV_transposeLinear, hpL_ker y hy]
      simp [dotV]
    -- Step 3: `K (pL^T v) ∈ Ux ⊔ Uz` since `pL^T v ∈ ortho Uy` and `hK2`.
    have hKpLv_mem : K (transposeLinear pL v) ∈ Ux ⊔ Uz := by
      rw [← ortho_ortho_eq (Ux ⊔ Uz)]
      intro w hw
      rw [dotV_comm, hK_symm]
      exact hK2 w (transposeLinear pL v) hpLv hw
    have h2 : dotV (K (transposeLinear pL v)) u = dotV (pR (K (transposeLinear pL v))) u := by
      have hdiff : dotV (K (transposeLinear pL v) - pR (K (transposeLinear pL v))) u = 0 := by
        exact hu _ (hpR_id _ hKpLv_mem)
      have hsub : dotV (K (transposeLinear pL v) - pR (K (transposeLinear pL v))) u =
          dotV (K (transposeLinear pL v)) u - dotV (pR (K (transposeLinear pL v))) u := by
        simp [dotV, sub_mul, Finset.sum_sub_distrib]
      rw [hsub, sub_eq_zero] at hdiff
      exact hdiff
    -- Combine Steps 1 and 2 to obtain `dotV (K u) v = dotV (J u) v`.
    have heq : dotV (K u) v = dotV (J u) v := by
      calc
        dotV (K u) v = dotV (pL (K u)) v := h1
        _ = dotV (K u) (transposeLinear pL v) := by
              rw [dotV_comm _ (transposeLinear _ _), dotV_transposeLinear]
        _ = dotV (K (transposeLinear pL v)) u := hK_symm u _
        _ = dotV (pR (K (transposeLinear pL v))) u := h2
        _ = dotV (K (transposeLinear pL v)) (transposeLinear pR u) := by
              rw [dotV_comm _ (transposeLinear _ _), dotV_transposeLinear]
        _ = dotV (K (transposeLinear pR u)) (transposeLinear pL v) := hK_symm _ _
        _ = dotV (pL (K (transposeLinear pR u))) v := by
              rw [dotV_comm, dotV_transposeLinear, dotV_comm]
        _ = dotV (J u) v := rfl
    have hsub : dotV ((K - J) u) v = dotV (K u) v - dotV (J u) v := by
      simp [dotV, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, heq, sub_self]

/-! ## Section 3: Single Local Selection Step (Blueprint §2B.5 Eq. (12)) -/

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
/-- Fiberwise subspace intersection covering on a nonempty finite set `F`:
    produces a single subspace `W` of dimension `<= floor(2 * C0 * r1)` covering
    `A x ⊓ A x'` for at least `p^(-2 * C0 * r1) * |F|^2` pairs `(x, x') ∈ F × F`. -/
lemma fiber_inter_cover {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hSingle : SingleCoverHyp p)
    (F : Finset (VSpace p n)) (hF : F.Nonempty)
    (A : VSpace p n → Submodule (ZMod p) (VSpace p n)) (r1 : ℕ)
    (hA : ∀ x ∈ F, Module.finrank (ZMod p) (A x) ≤ r1) :
    ∃ W : Submodule (ZMod p) (VSpace p n),
      Module.finrank (ZMod p) W ≤ Nat.floor (2 * C0 * (r1 : ℝ)) ∧
      (p : ℝ) ^ (-(2 * C0 * (r1 : ℝ))) * (F.card : ℝ) ^ 2 ≤
        (((F ×ˢ F).filter (fun xx => A xx.1 ⊓ A xx.2 ≤ W)).card : ℝ) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  let A' : VSpace p n → Submodule (ZMod p) (VSpace p n) := fun x => if x ∈ F then A x else ⊥
  let μF : PFRLogM.Dist (VSpace p n) := Dist.uniform F hF
  let νU : PFRLogM.Dist (Submodule (ZMod p) (VSpace p n)) := μF.map A'
  have hν_dim : ∀ U, 0 < νU.p U → Module.finrank (ZMod p) U ≤ r1 := by
    intro U hpos
    simp only [νU, Dist.map_p] at hpos
    have hex : ∃ x ∈ Finset.univ.filter (fun x => A' x = U), 0 < μF.p x := by
      by_contra hnone; push_neg at hnone
      have h0 : ∑ x ∈ Finset.univ.filter (fun x => A' x = U), μF.p x ≤ 0 :=
        Finset.sum_nonpos fun x hx => hnone x hx
      exact (not_lt_of_ge h0) (by convert hpos using 2; congr 1)
    rcases hex with ⟨x, hx, hxpos⟩
    have hxF : x ∈ F := by
      by_contra hnot
      have : μF.p x = 0 := by simp [μF, Dist.uniform, hnot]
      linarith
    have hEq : A' x = U := (Finset.mem_filter.mp hx).2
    rw [← hEq, show A' x = A x from if_pos hxF]
    exact hA x hxF
  -- Event `E = univ` (probability 1, `d = 0`).
  let E : Finset (Submodule (ZMod p) (VSpace p n) × Submodule (ZMod p) (VSpace p n)) := Finset.univ
  have hE : (p : ℝ) ^ (-(0 : ℝ)) ≤ ∑ uv ∈ E, (νU.prod νU).p uv := by
    rw [neg_zero, Real.rpow_zero]; exact (νU.prod νU).sum_eq_one.ge
  obtain ⟨W, hW_dim, hW_mass⟩ :=
    subspace_inter_cover_of_single hp hSingle νU νU r1 r1 0 le_rfl hν_dim hν_dim E hE
  have h2r : C0 * ((r1 : ℝ) + (r1 : ℝ) + 0) = 2 * C0 * (r1 : ℝ) := by ring
  rw [h2r] at hW_dim hW_mass
  refine ⟨W, Nat.le_floor hW_dim, ?_⟩
  -- Translate the `νU.prod νU` probability into the `F ×ˢ F` cardinality bound.
  have hmass_eq :
      (∑ uv ∈ E.filter (fun uv => uv.1 ⊓ uv.2 ≤ W), (νU.prod νU).p uv) =
        (((F ×ˢ F).filter (fun xx => A xx.1 ⊓ A xx.2 ≤ W)).card : ℝ) / (F.card : ℝ) ^ 2 := by
    let P := fun uv : Submodule (ZMod p) (VSpace p n) × Submodule (ZMod p) (VSpace p n) =>
      if uv.1 ⊓ uv.2 ≤ W then (1 : ℝ) else 0
    have hprod : νU.prod νU = (μF.prod μF).map (fun xy => (A' xy.1, A' xy.2)) :=
      (Dist.prod_map μF μF A' A').symm
    trans ∑ uv, (νU.prod νU).p uv * P uv
    · simp only [P, E, Finset.sum_filter, mul_ite, mul_one, mul_zero]
    rw [hprod, Dist.sum_map]
    trans ∑ xy ∈ F ×ˢ F, if A xy.1 ⊓ A xy.2 ≤ W then (F.card : ℝ)⁻¹ * (F.card : ℝ)⁻¹ else 0
    · symm
      rw [← Finset.sum_subset (Finset.subset_univ (F ×ˢ F))]
      · refine Finset.sum_congr rfl fun xy hxy => ?_
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
        simp [P, Dist.prod, μF, Dist.uniform_p, A', hx, hy, mul_ite]
      · intro xy _ h
        simp only [Finset.mem_product, not_and] at h
        by_cases hx : xy.1 ∈ F
        · simp [Dist.prod, μF, Dist.uniform_p, h hx]
        · simp [Dist.prod, μF, Dist.uniform_p, hx]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv, sq, mul_inv]
  rw [hmass_eq] at hW_mass
  have hFpos2 : (0 : ℝ) < (F.card : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hF.card_pos)
  rw [show (∑ uv ∈ E, (νU.prod νU).p uv) = 1 from (νU.prod νU).sum_eq_one,
    one_mul, le_div_iff₀ hFpos2] at hW_mass
  exact hW_mass

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- Single local selection step on `Ω ⊆ Config (VSpace p n)` along a linear equivalence
    `e : Config V ≃ (V × V) × V`, implementing Blueprint §2B.5 Eq. (12). -/
lemma local_step_2B5 {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hSingle : SingleCoverHyp p)
    (M0 : VSpace p n → MatSpace p n)
    (hM0_odd : ∀ h, M0 (-h) = -M0 h)
    (hM0_symm : ∀ h x y, dotV (M0 h x) y = dotV (M0 h y) x)
    (r1 : ℕ)
    (Ω : Finset (VSpace p n × VSpace p n × VSpace p n))
    (e : (VSpace p n × VSpace p n × VSpace p n) ≃ (VSpace p n × VSpace p n) × VSpace p n)
    (d : ℝ) (hd : 0 ≤ d)
    (hΩ_card : ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-d) ≤ (Ω.card : ℝ))
    (hΩ_rk : ∀ q ∈ Ω,
      Module.finrank (ZMod p) (LinearMap.range (triDefect M0 (e q).1.1 (e q).1.2)) ≤ r1) :
    ∃ (Ω' : Finset (VSpace p n × VSpace p n × VSpace p n))
      (U : VSpace p n → Submodule (ZMod p) (VSpace p n)),
      Ω' ⊆ Ω ∧
      (∀ g, U (-g) = U g) ∧
      (∀ g, Module.finrank (ZMod p) (U g) ≤ 8 * r1 + 2 * Nat.floor (2 * C0 * (r1 : ℝ))) ∧
      ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-(5 * d + 4 * C0 * (r1 : ℝ) + 5)) ≤ (Ω'.card : ℝ) ∧
      (∀ q ∈ Ω',
        inS (U (e q).1.1 ⊔ U (e q).1.2) (U ((e q).1.1 + (e q).1.2))
          (triDefect M0 (e q).1.1 (e q).1.2)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp0 n
  have hVcard : (Fintype.card (VSpace p n) : ℝ) = (p : ℝ) ^ n := by
    simp [VSpace, Fintype.card_fun, ZMod.card]
  let ρ : ℝ := (p : ℝ) ^ (-d)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hp0 _
  -- Step 1: Heavy-fiber pair set `H ⊆ V × V`.
  let fib (xy : VSpace p n × VSpace p n) : Finset (VSpace p n) :=
    Finset.univ.filter (fun w => e.symm (xy, w) ∈ Ω)
  let H : Finset (VSpace p n × VSpace p n) :=
    Finset.univ.filter (fun xy => (p : ℝ) ^ n * ρ / 2 ≤ ((fib xy).card : ℝ))
  have hsum_fib : (∑ xy : VSpace p n × VSpace p n, ((fib xy).card : ℝ)) = (Ω.card : ℝ) := by
    have h1 : (∑ xy : VSpace p n × VSpace p n, (fib xy).card) = Ω.card := by
      simp only [fib, Finset.card_filter]
      rw [← Fintype.sum_prod_type']
      rw [Equiv.sum_comp e.symm (fun q => if q ∈ Ω then 1 else 0)]
      simp
    exact_mod_cast h1
  have hH_card : ((p : ℝ) ^ n) ^ 2 * (ρ / 2) ≤ (H.card : ℝ) := by
    have hsplit : (Ω.card : ℝ) ≤ (H.card : ℝ) * (p : ℝ) ^ n +
        ((p : ℝ) ^ n) ^ 2 * ((p : ℝ) ^ n * ρ / 2) := by
      rw [← hsum_fib]
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (VSpace p n × VSpace p n))
        (fun xy => (p : ℝ) ^ n * ρ / 2 ≤ ((fib xy).card : ℝ)) (fun xy => ((fib xy).card : ℝ))).symm
      rw [hpart]
      apply add_le_add
      · calc
          ∑ xy ∈ H, ((fib xy).card : ℝ)
              ≤ ∑ _xy ∈ H, (p : ℝ) ^ n := Finset.sum_le_sum fun xy _ => by
                have hle : (fib xy).card ≤ Fintype.card (VSpace p n) := Finset.card_le_univ _
                rw [← hVcard]; exact_mod_cast hle
          _ = (H.card : ℝ) * (p : ℝ) ^ n := by simp
      · calc
          ∑ xy ∈ Finset.univ.filter (fun xy => ¬ ((p : ℝ) ^ n * ρ / 2 ≤ ((fib xy).card : ℝ))),
              ((fib xy).card : ℝ)
              ≤ ∑ _xy ∈ Finset.univ.filter (fun xy => ¬ ((p : ℝ) ^ n * ρ / 2 ≤ ((fib xy).card : ℝ))),
                  ((p : ℝ) ^ n * ρ / 2) := Finset.sum_le_sum fun xy hxy =>
                    le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hxy).2)
          _ ≤ ∑ _xy : VSpace p n × VSpace p n, ((p : ℝ) ^ n * ρ / 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ = ((p : ℝ) ^ n) ^ 2 * ((p : ℝ) ^ n * ρ / 2) := by
                simp [Fintype.card_prod, hVcard, pow_two]
    nlinarith
  have hH_rk : ∀ xy ∈ H, Module.finrank (ZMod p) (LinearMap.range (triDefect M0 xy.1 xy.2)) ≤ r1 := by
    intro xy hxy
    have hpos : (0 : ℝ) < ((fib xy).card : ℝ) := lt_of_lt_of_le (by positivity) (Finset.mem_filter.mp hxy).2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    have hmem : e.symm (xy, w) ∈ Ω := (Finset.mem_filter.mp hw).2
    have hrk := hΩ_rk (e.symm (xy, w)) hmem
    rw [Equiv.apply_symm_apply] at hrk
    exact hrk
  -- Step 2: Fiberwise subspace cover on `z = -x - y`.
  let Fz (z : VSpace p n) : Finset (VSpace p n) :=
    Finset.univ.filter (fun x => (x, -z - x) ∈ H)
  let K : VSpace p n → VSpace p n → MatSpace p n := triDefect M0
  have hW_exists : ∀ z : VSpace p n,
      ∃ W : Submodule (ZMod p) (VSpace p n),
        Module.finrank (ZMod p) W ≤ Nat.floor (2 * C0 * (r1 : ℝ)) ∧
        (p : ℝ) ^ (-(2 * C0 * (r1 : ℝ))) * ((Fz z).card : ℝ) ^ 2 ≤
          (((Fz z ×ˢ Fz z).filter (fun xx =>
            LinearMap.range (K xx.1 (-z - xx.1)) ⊓
            LinearMap.range (K xx.2 (-z - xx.2)) ≤ W)).card : ℝ) := by
    intro z
    by_cases hne : (Fz z).Nonempty
    · exact fiber_inter_cover hp hSingle (Fz z) hne
        (fun x => LinearMap.range (K x (-z - x))) r1
        (fun x hx => hH_rk (x, -z - x) (Finset.mem_filter.mp hx).2)
    · refine ⟨⊥, by simp, ?_⟩
      have h0 : (Fz z).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      simp [h0]
  choose W hW_dim hW_cnt using hW_exists
  -- Cauchy-Schwarz on `z`-fibers + pigeonhole over shift `k = x' - x`.
  have hsum_Fz : (∑ z : VSpace p n, ((Fz z).card : ℝ)) = (H.card : ℝ) := by
    have h1 : (∑ z : VSpace p n, (Fz z).card) = H.card := by
      simp only [Fz, Finset.card_filter]
      let eZ : VSpace p n × VSpace p n ≃ VSpace p n × VSpace p n :=
        { toFun := fun zx => (zx.2, -zx.1 - zx.2)
          invFun := fun xy => (-xy.1 - xy.2, xy.1)
          left_inv := fun ⟨z, x⟩ => by ext <;> simp <;> abel
          right_inv := fun ⟨x, y⟩ => by ext <;> simp <;> abel }
      rw [← Fintype.sum_prod_type']
      exact (Equiv.sum_comp eZ (fun xy => if xy ∈ H then (1 : ℕ) else 0)).trans (by simp)
    exact_mod_cast h1
  let goodK (k : VSpace p n) (xy : VSpace p n × VSpace p n) : Prop :=
    xy ∈ H ∧ (xy.1 + k, xy.2 - k) ∈ H ∧
      LinearMap.range (K xy.1 xy.2) ⊓ LinearMap.range (K (xy.1 + k) (xy.2 - k)) ≤ W (-xy.1 - xy.2)
  have hsum_goodK :
      (p : ℝ) ^ (-(2 * C0 * (r1 : ℝ))) * ((H.card : ℝ) ^ 2 / (p : ℝ) ^ n) ≤
        ∑ k : VSpace p n, ((Finset.univ.filter (fun xy => goodK k xy)).card : ℝ) := by
    have hcs : (H.card : ℝ) ^ 2 / (p : ℝ) ^ n ≤ ∑ z : VSpace p n, ((Fz z).card : ℝ) ^ 2 := by
      rw [div_le_iff₀ hNpos, ← hsum_Fz]
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (VSpace p n)))
        (f := fun z => ((Fz z).card : ℝ))
      simpa [hVcard, mul_comm] using h
    have hstep1 :
        (p : ℝ) ^ (-(2 * C0 * (r1 : ℝ))) * ((H.card : ℝ) ^ 2 / (p : ℝ) ^ n) ≤
          ∑ z : VSpace p n,
            (((Fz z ×ˢ Fz z).filter (fun xx =>
              LinearMap.range (K xx.1 (-z - xx.1)) ⊓
              LinearMap.range (K xx.2 (-z - xx.2)) ≤ W z)).card : ℝ) := by
      calc
        (p : ℝ) ^ (-(2 * C0 * (r1 : ℝ))) * ((H.card : ℝ) ^ 2 / (p : ℝ) ^ n)
            ≤ (p : ℝ) ^ (-(2 * C0 * (r1 : ℝ))) * ∑ z : VSpace p n, ((Fz z).card : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg (le_of_lt hp0) _)
        _ = ∑ z : VSpace p n, (p : ℝ) ^ (-(2 * C0 * (r1 : ℝ))) * ((Fz z).card : ℝ) ^ 2 :=
              Finset.mul_sum _ _ _
        _ ≤ _ := Finset.sum_le_sum fun z _ => hW_cnt z
    refine le_trans hstep1 (le_of_eq ?_)
    -- Bijection `(z, (x, x')) ↦ (x' - x, (x, -z - x))`.
    have hnat :
        ∑ z : VSpace p n,
          ((Fz z ×ˢ Fz z).filter (fun xx =>
            LinearMap.range (K xx.1 (-z - xx.1)) ⊓
            LinearMap.range (K xx.2 (-z - xx.2)) ≤ W z)).card =
        ∑ k : VSpace p n, (Finset.univ.filter (fun xy => goodK k xy)).card := by
      let eT : VSpace p n × (VSpace p n × VSpace p n) ≃ VSpace p n × (VSpace p n × VSpace p n) :=
        { toFun := fun zxx => (zxx.2.2 - zxx.2.1, (zxx.2.1, -zxx.1 - zxx.2.1))
          invFun := fun kxy => (-kxy.2.1 - kxy.2.2, (kxy.2.1, kxy.2.1 + kxy.1))
          left_inv := fun ⟨z, x, x'⟩ => by ext <;> simp <;> abel
          right_inv := fun ⟨k, x, y⟩ => by ext <;> simp <;> abel }
      have hL :
          ∑ z : VSpace p n,
            ((Fz z ×ˢ Fz z).filter (fun xx =>
              LinearMap.range (K xx.1 (-z - xx.1)) ⊓
              LinearMap.range (K xx.2 (-z - xx.2)) ≤ W z)).card =
          ∑ zxx : VSpace p n × (VSpace p n × VSpace p n),
            if (zxx.2.1, -zxx.1 - zxx.2.1) ∈ H ∧ (zxx.2.2, -zxx.1 - zxx.2.2) ∈ H ∧
               LinearMap.range (K zxx.2.1 (-zxx.1 - zxx.2.1)) ⊓
               LinearMap.range (K zxx.2.2 (-zxx.1 - zxx.2.2)) ≤ W zxx.1 then 1 else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.card_filter, ← Finset.sum_subset (Finset.subset_univ (Fz z ×ˢ Fz z))]
        · refine Finset.sum_congr rfl fun xx hxx => ?_
          have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hxx).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hxx).2).2
          simp [h1, h2]
        · intro xx _ hnot
          have : ¬ ((xx.1, -z - xx.1) ∈ H ∧ (xx.2, -z - xx.2) ∈ H) := by
            intro ⟨h1, h2⟩
            exact hnot (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩)
          rw [if_neg (fun h => this ⟨h.1, h.2.1⟩)]
      rw [hL, ← Equiv.sum_comp eT.symm]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun xy _ => ?_
      have h1 : -(-xy.1 - xy.2) - xy.1 = xy.2 := by abel
      have h2 : -(-xy.1 - xy.2) - (xy.1 + k) = xy.2 - k := by abel
      simp only [eT, Equiv.coe_fn_symm_mk, goodK, h1, h2]
    exact_mod_cast hnat
  -- Fix `k` with above-average `H1`.
  have hpick_k : ∃ k : VSpace p n,
      (p : ℝ) ^ (-(2 * C0 * (r1 : ℝ))) * (H.card : ℝ) ^ 2 / ((p : ℝ) ^ n) ^ 2 ≤
        ((Finset.univ.filter (fun xy => goodK k xy)).card : ℝ) := by
    by_contra hnone; push_neg at hnone
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := VSpace p n))
      (fun k _ => hnone k)
    have hrhs : (∑ _k : VSpace p n,
        (p : ℝ) ^ (-(2 * C0 * (r1 : ℝ))) * (H.card : ℝ) ^ 2 / ((p : ℝ) ^ n) ^ 2) =
        (p : ℝ) ^ (-(2 * C0 * (r1 : ℝ))) * ((H.card : ℝ) ^ 2 / (p : ℝ) ^ n) := by
      simp [hVcard]; field_simp
    linarith
  obtain ⟨k, hk_card⟩ := hpick_k
  let H1 : Finset (VSpace p n × VSpace p n) := Finset.univ.filter (fun xy => goodK k xy)
  -- Step 3: Cauchy-Schwarz on `y`-fibers of `H1` + pigeonhole to fix `x0`.
  let H1y (y : VSpace p n) : Finset (VSpace p n) := Finset.univ.filter (fun x => (x, y) ∈ H1)
  have hsum_H1y : (∑ y : VSpace p n, ((H1y y).card : ℝ)) = (H1.card : ℝ) := by
    have h1 : (∑ y : VSpace p n, (H1y y).card) = H1.card := by
      simp only [H1y, Finset.card_filter]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      simp
    exact_mod_cast h1
  have hsum_H2 : (H1.card : ℝ) ^ 2 / (p : ℝ) ^ n ≤
      ∑ x0 : VSpace p n, ((H1.filter (fun xy => (x0, xy.2) ∈ H1)).card : ℝ) := by
    have hcs : (H1.card : ℝ) ^ 2 / (p : ℝ) ^ n ≤ ∑ y : VSpace p n, ((H1y y).card : ℝ) ^ 2 := by
      rw [div_le_iff₀ hNpos, ← hsum_H1y]
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (VSpace p n)))
        (f := fun y => ((H1y y).card : ℝ))
      simpa [hVcard, mul_comm] using h
    refine le_trans hcs (le_of_eq ?_)
    have hnat : ∑ y : VSpace p n, (H1y y).card ^ 2 =
        ∑ x0 : VSpace p n, (H1.filter (fun xy => (x0, xy.2) ∈ H1)).card := by
      calc
        ∑ y : VSpace p n, (H1y y).card ^ 2
            = ∑ y : VSpace p n, ∑ x0 : VSpace p n, ∑ x : VSpace p n,
                if (x, y) ∈ H1 ∧ (x0, y) ∈ H1 then 1 else 0 := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [sq, Finset.card_filter, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x0 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by by_cases hx : (x, y) ∈ H1 <;> by_cases hy : (x0, y) ∈ H1 <;> simp [hx, hy]
        _ = ∑ x0 : VSpace p n, ∑ xy : VSpace p n × VSpace p n,
              if xy ∈ H1 ∧ (x0, xy.2) ∈ H1 then 1 else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x0 _ => ?_
              rw [Fintype.sum_prod_type, Finset.sum_comm]
        _ = ∑ x0 : VSpace p n, (H1.filter (fun xy => (x0, xy.2) ∈ H1)).card := by
              refine Finset.sum_congr rfl fun x0 _ => ?_
              rw [Finset.card_filter, ← Finset.sum_subset (Finset.subset_univ H1)]
              · refine Finset.sum_congr rfl fun xy hxy => by simp [hxy]
              · intro xy _ hnot; simp [hnot]
    exact_mod_cast hnat
  have hpick_x0 : ∃ x0 : VSpace p n,
      (H1.card : ℝ) ^ 2 / ((p : ℝ) ^ n) ^ 2 ≤
        ((H1.filter (fun xy => (x0, xy.2) ∈ H1)).card : ℝ) := by
    by_contra hnone; push_neg at hnone
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := VSpace p n))
      (fun x0 _ => hnone x0)
    have hrhs : (∑ _x0 : VSpace p n, (H1.card : ℝ) ^ 2 / ((p : ℝ) ^ n) ^ 2) =
        (H1.card : ℝ) ^ 2 / (p : ℝ) ^ n := by
      simp [hVcard]; field_simp
    linarith
  obtain ⟨x0, hx0_card⟩ := hpick_x0
  let H2 : Finset (VSpace p n × VSpace p n) := H1.filter (fun xy => (x0, xy.2) ∈ H1)
  -- Step 4: Define `V_g` and even `U_g`.
  let Dk (g : VSpace p n) : MatSpace p n := M0 g - M0 (g + k)
  let Vg (g : VSpace p n) : Submodule (ZMod p) (VSpace p n) :=
    if Module.finrank (ZMod p) (LinearMap.range (Dk g - Dk x0)) ≤ 4 * r1
    then LinearMap.range (Dk g - Dk x0) else ⊥
  let U (g : VSpace p n) : Submodule (ZMod p) (VSpace p n) :=
    Vg g ⊔ Vg (-g) ⊔ W g ⊔ W (-g)
  have hU_even : ∀ g, U (-g) = U g := by
    intro g
    simp only [U, neg_neg]
    ac_rfl
  have hU_dim : ∀ g, Module.finrank (ZMod p) (U g) ≤ 8 * r1 + 2 * Nat.floor (2 * C0 * (r1 : ℝ)) := by
    intro g
    have hVg : ∀ h, Module.finrank (ZMod p) (Vg h) ≤ 4 * r1 := by
      intro h
      by_cases hc : Module.finrank (ZMod p) (LinearMap.range (Dk h - Dk x0)) ≤ 4 * r1
      · rw [show Vg h = LinearMap.range (Dk h - Dk x0) from if_pos hc]; exact hc
      · rw [show Vg h = ⊥ from if_neg hc]; simp
    have h1 := finrank_sup_le_add (Vg g ⊔ Vg (-g) ⊔ W g) (W (-g))
    have h2 := finrank_sup_le_add (Vg g ⊔ Vg (-g)) (W g)
    have h3 := finrank_sup_le_add (Vg g) (Vg (-g))
    have h4 := hVg g; have h5 := hVg (-g); have h6 := hW_dim g; have h7 := hW_dim (-g)
    unfold U
    exact h1.trans (by omega)
  -- Key algebraic identity: `K x y - K (x + k) (y - k) = Dk x - Dk (-y)`.
  have hK_diff : ∀ x y : VSpace p n, K x y - K (x + k) (y - k) = Dk x - Dk (-y) := by
    intro x y
    have h1 : -(x + k) - (y - k) = -x - y := by abel
    have h2 : -y + k = -(y - k) := by abel
    simp only [K, triDefect, Dk, h1, h2, hM0_odd]
    abel
  have hH2_inS : ∀ xy ∈ H2, inS (U xy.1 ⊔ U xy.2) (U (xy.1 + xy.2)) (K xy.1 xy.2) := by
    intro ⟨x, y⟩ hxy
    have h1 : (x, y) ∈ H1 := (Finset.mem_filter.mp hxy).1
    have h2 : (x0, y) ∈ H1 := (Finset.mem_filter.mp hxy).2
    have hg1 : goodK k (x, y) := (Finset.mem_filter.mp h1).2
    have hg2 : goodK k (x0, y) := (Finset.mem_filter.mp h2).2
    have hrk_sub : ∀ (A B : MatSpace p n),
        Module.finrank (ZMod p) (LinearMap.range (A - B)) ≤
          Module.finrank (ZMod p) (LinearMap.range A) + Module.finrank (ZMod p) (LinearMap.range B) := by
      intro A B
      have hle : LinearMap.range (A - B) ≤ LinearMap.range A ⊔ LinearMap.range B := by
        rintro _ ⟨v, rfl⟩
        rw [LinearMap.sub_apply, sub_eq_add_neg]
        exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨-v, by simp⟩
      exact le_trans (Submodule.finrank_mono hle) (finrank_sup_le_add _ _)
    have hrk_xy : Module.finrank (ZMod p) (LinearMap.range (Dk x - Dk (-y))) ≤ 2 * r1 := by
      rw [← hK_diff x y]
      have ha := hH_rk (x, y) hg1.1
      have hb := hH_rk (x + k, y - k) hg1.2.1
      have hc := hrk_sub (K x y) (K (x + k) (y - k))
      exact hc.trans ((Nat.add_le_add ha hb).trans_eq (two_mul _).symm)
    have hrk_x0y : Module.finrank (ZMod p) (LinearMap.range (Dk x0 - Dk (-y))) ≤ 2 * r1 := by
      rw [← hK_diff x0 y]
      have ha := hH_rk (x0, y) hg2.1
      have hb := hH_rk (x0 + k, y - k) hg2.2.1
      have hc := hrk_sub (K x0 y) (K (x0 + k) (y - k))
      exact hc.trans ((Nat.add_le_add ha hb).trans_eq (two_mul _).symm)
    have hrk_x : Module.finrank (ZMod p) (LinearMap.range (Dk x - Dk x0)) ≤ 4 * r1 := by
      have heq : Dk x - Dk x0 = (Dk x - Dk (-y)) - (Dk x0 - Dk (-y)) := by abel
      rw [heq]
      have hc := hrk_sub (Dk x - Dk (-y)) (Dk x0 - Dk (-y))
      omega
    have hrk_ny : Module.finrank (ZMod p) (LinearMap.range (Dk (-y) - Dk x0)) ≤ 4 * r1 := by
      have hneg : Dk (-y) - Dk x0 = -(Dk x0 - Dk (-y)) := by abel
      rw [hneg]
      have hEqRng : LinearMap.range (-(Dk x0 - Dk (-y))) = LinearMap.range (Dk x0 - Dk (-y)) := by
        ext v; constructor
        · rintro ⟨w, hw⟩; exact ⟨-w, by simpa [sub_eq_add_neg, add_comm] using hw⟩
        · rintro ⟨w, hw⟩; exact ⟨-w, by simpa [sub_eq_add_neg, add_comm] using hw⟩
      rw [hEqRng]; omega
    -- Symmetry of `Dk g - Dk x0` and `K x y`.
    have hDk_symm : ∀ g u v, dotV ((Dk g - Dk x0) u) v = dotV ((Dk g - Dk x0) v) u := by
      intro g u v
      simp only [Dk, LinearMap.sub_apply, dotV, Pi.sub_apply]
      have hs : ∀ (A : MatSpace p n), (∀ a b, dotV (A a) b = dotV (A b) a) →
          ∑ i : Fin n, A u i * v i = ∑ i : Fin n, A v i * u i := fun A hA => hA u v
      have h1 := hs (M0 g) (hM0_symm g)
      have h2 := hs (M0 (g + k)) (hM0_symm (g + k))
      have h3 := hs (M0 x0) (hM0_symm x0)
      have h4 := hs (M0 (x0 + k)) (hM0_symm (x0 + k))
      have hL : ∑ i : Fin n, (M0 g u i - M0 (g + k) u i - (M0 x0 u i - M0 (x0 + k) u i)) * v i =
          (∑ i, M0 g u i * v i) - (∑ i, M0 (g + k) u i * v i) -
          ((∑ i, M0 x0 u i * v i) - (∑ i, M0 (x0 + k) u i * v i)) := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      have hR : ∑ i : Fin n, (M0 g v i - M0 (g + k) v i - (M0 x0 v i - M0 (x0 + k) v i)) * u i =
          (∑ i, M0 g v i * u i) - (∑ i, M0 (g + k) v i * u i) -
          ((∑ i, M0 x0 v i * u i) - (∑ i, M0 (x0 + k) v i * u i)) := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      rw [hL, hR, h1, h2, h3, h4]
    have hK_symm : ∀ u v, dotV (K x y u) v = dotV (K x y v) u := by
      intro u v
      simp only [K, triDefect, LinearMap.add_apply, dotV_add_left]
      rw [hM0_symm x u v, hM0_symm y u v, hM0_symm (-x - y) u v]
    -- Show `inS (U (x + y)) (U x ⊔ U y) (K x y)`, then swap by symmetry.
    apply inS_symm_swap hK_symm
    intro u v hv hu
    -- `u ∈ ortho (U x ⊔ U y)` implies `(Dk x - Dk x0) u = 0` and `(Dk (-y) - Dk x0) u = 0`.
    have hDx0 : (Dk x - Dk x0) u = 0 := by
      have hor : ∀ w : VSpace p n, dotV ((Dk x - Dk x0) u) w = 0 := by
        intro w
        rw [hDk_symm x u w]
        have hmem : (Dk x - Dk x0) w ∈ U x ⊔ U y := by
          apply Submodule.mem_sup_left
          simp only [U, Vg, hrk_x, ↓reduceIte]
          exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨w, rfl⟩))
        exact hu _ hmem
      ext i
      have h0 := hor (Pi.single i 1)
      have h3 : ∀ z : VSpace p n, dotV z (Pi.single i 1) = z i := by
        intro z; simp only [dotV]; rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rwa [h3] at h0
    have hDy0 : (Dk (-y) - Dk x0) u = 0 := by
      have hor : ∀ w : VSpace p n, dotV ((Dk (-y) - Dk x0) u) w = 0 := by
        intro w
        rw [hDk_symm (-y) u w]
        have hmem : (Dk (-y) - Dk x0) w ∈ U x ⊔ U y := by
          apply Submodule.mem_sup_right
          simp only [U, Vg, hrk_ny, ↓reduceIte]
          exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨w, rfl⟩))
        exact hu _ hmem
      ext i
      have h0 := hor (Pi.single i 1)
      have h3 : ∀ z : VSpace p n, dotV z (Pi.single i 1) = z i := by
        intro z; simp only [dotV]; rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rwa [h3] at h0
    have hKeq : K x y u = K (x + k) (y - k) u := by
      have h0 : (K x y - K (x + k) (y - k)) u = 0 := by
        rw [hK_diff x y]
        have heq : (Dk x - Dk (-y)) u = (Dk x - Dk x0) u - (Dk (-y) - Dk x0) u := by
          simp [LinearMap.sub_apply]
        rw [heq, hDx0, hDy0, sub_self]
      exact sub_eq_zero.mp h0
    have hKmemW : K x y u ∈ W (-x - y) := by
      apply hg1.2.2
      exact ⟨⟨u, rfl⟩, ⟨u, hKeq.symm⟩⟩
    have hWle : W (-x - y) ≤ U (x + y) := by
      have hneg : -x - y = -(x + y) := by abel
      rw [hneg]
      exact le_sup_right
    exact hv _ (hWle hKmemW)
  -- Step 5: Pull `H2` back to `Ω' ⊆ Ω` and bound `|Ω'|`.
  let Ω' : Finset (VSpace p n × VSpace p n × VSpace p n) := Ω.filter (fun q => (e q).1 ∈ H2)
  refine ⟨Ω', U, Finset.filter_subset _ _, hU_even, hU_dim, ?_, ?_⟩
  · -- Cardinality bound: `|Ω'| >= |H2| * (N * ρ / 2) >= N^3 * p^(-(5 * d + 4 * C0 * r1 + 5))`.
    have hΩ'_ge : (H2.card : ℝ) * ((p : ℝ) ^ n * ρ / 2) ≤ (Ω'.card : ℝ) := by
      have hsum : (∑ xy ∈ H2, ((fib xy).card : ℝ)) = (Ω'.card : ℝ) := by
        have h1 : (∑ xy ∈ H2, (fib xy).card) = Ω'.card := by
          simp only [fib, Ω', Finset.card_filter]
          trans ∑ xy : VSpace p n × VSpace p n, ∑ w : VSpace p n,
            if e.symm (xy,w) ∈ Ω ∧ xy ∈ H2 then (1 : ℕ) else 0
          · rw [← Finset.sum_subset (Finset.subset_univ H2)]
            · exact Finset.sum_congr rfl (fun xy hxy => by simp only [hxy, and_true])
            · intro xy _ hnot; simp [hnot]
          · rw [← Fintype.sum_prod_type']
            rw [← Equiv.sum_comp e]
            simp only [Prod.mk.eta, Equiv.symm_apply_apply]
            rw [← Finset.sum_subset (Finset.subset_univ Ω)]
            · exact Finset.sum_congr rfl (fun q hq => by simp [hq])
            · intro q _ hq; simp [hq]
        exact_mod_cast h1
      rw [← hsum]
      calc
        (H2.card : ℝ) * ((p : ℝ) ^ n * ρ / 2)
            = ∑ _xy ∈ H2, ((p : ℝ) ^ n * ρ / 2) := by simp
        _ ≤ ∑ xy ∈ H2, ((fib xy).card : ℝ) := Finset.sum_le_sum fun xy hxy => by
            have h1 : xy ∈ H1 := (Finset.mem_filter.mp hxy).1
            have hHmem : xy ∈ H := (Finset.mem_filter.mp h1).2.1
            exact (Finset.mem_filter.mp hHmem).2
    have hH2_ge : (p : ℝ) ^ (-(4 * C0 * (r1 : ℝ))) * (ρ / 2) ^ 4 * ((p : ℝ) ^ n) ^ 2 ≤ (H2.card : ℝ) := by
      have hH1_ge : (p : ℝ) ^ (-(2 * C0 * (r1 : ℝ))) * (ρ / 2) ^ 2 * ((p : ℝ) ^ n) ^ 2 ≤ (H1.card : ℝ) := by
        refine le_trans ?_ hk_card
        rw [le_div_iff₀ (sq_pos_of_pos hNpos)]
        have hsq : (((p : ℝ) ^ n) ^ 2 * (ρ / 2)) ^ 2 ≤ (H.card : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hH_card 2
        have hm := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (le_of_lt hp0) (-(2 * C0 * (r1 : ℝ))))
        nlinarith
      refine le_trans ?_ hx0_card
      rw [le_div_iff₀ (sq_pos_of_pos hNpos)]
      have hsq : ((p : ℝ) ^ (-(2 * C0 * (r1 : ℝ))) * (ρ / 2) ^ 2 * ((p : ℝ) ^ n) ^ 2) ^ 2 ≤
          (H1.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hH1_ge 2
      have hpow : ((p : ℝ) ^ (-(2 * C0 * (r1 : ℝ)))) ^ 2 = (p : ℝ) ^ (-(4 * C0 * (r1 : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp0)]
        congr 1; push_cast; ring
      calc
        (p : ℝ) ^ (-(4 * C0 * (r1 : ℝ))) * (ρ / 2) ^ 4 * ((p : ℝ) ^ n) ^ 2 * ((p : ℝ) ^ n) ^ 2
            = ((p : ℝ) ^ (-(2 * C0 * (r1 : ℝ))) * (ρ / 2) ^ 2 * ((p : ℝ) ^ n) ^ 2) ^ 2 := by
              rw [mul_pow, mul_pow, hpow]; ring
        _ ≤ (H1.card : ℝ) ^ 2 := hsq
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right hH2_ge (by positivity)) hΩ'_ge)
    have h2_5 : (p : ℝ) ^ (-(5 : ℝ)) ≤ (1 / 2 : ℝ) ^ 5 := by
      have h2le : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
      rw [Real.rpow_neg (le_of_lt hp0)]
      have h5 : (2 : ℝ) ^ (5 : ℕ) ≤ (p : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) h2le 5
      have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (5 : ℕ)) h5
      rw [show (p : ℝ) ^ (5 : ℝ) = (p : ℝ) ^ (5 : ℕ) by exact_mod_cast Real.rpow_natCast (p : ℝ) 5]
      simpa [one_div, inv_pow] using hinv
    have hρ5 : ρ ^ 5 = (p : ℝ) ^ (-(5 * d)) := by
      simp only [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp0)]
      congr 1; push_cast; ring
    have hexp : (p : ℝ) ^ (-(5 * d + 4 * C0 * (r1 : ℝ) + 5)) =
        (p : ℝ) ^ (-(4 * C0 * (r1 : ℝ))) * (p : ℝ) ^ (-(5 * d)) * (p : ℝ) ^ (-(5 : ℝ)) := by
      rw [← Real.rpow_add hp0, ← Real.rpow_add hp0]
      congr 1; ring
    rw [hexp, ← hρ5]
    have hrhs : (p : ℝ) ^ (-(4 * C0 * (r1 : ℝ))) * (ρ / 2) ^ 4 * ((p : ℝ) ^ n) ^ 2 *
        ((p : ℝ) ^ n * ρ / 2) =
        ((p : ℝ) ^ n) ^ 3 * ((p : ℝ) ^ (-(4 * C0 * (r1 : ℝ))) * ρ ^ 5 * (1 / 2 : ℝ) ^ 5) := by
      ring
    rw [hrhs]
    have hmul : (p : ℝ) ^ (-(4 * C0 * (r1 : ℝ))) * ρ ^ 5 * (p : ℝ) ^ (-(5 : ℝ)) ≤
        (p : ℝ) ^ (-(4 * C0 * (r1 : ℝ))) * ρ ^ 5 * (1 / 2 : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_left h2_5 (by positivity)
    nlinarith [pow_pos hNpos 3]
  · intro q hq
    exact hH2_inS (e q).1 (Finset.mem_filter.mp hq).2


end

end Conjectures.BenGreen.U4Transfer.TripleExactBridgeCore
