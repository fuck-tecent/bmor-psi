import Mathlib
import Conjectures.BenGreen.U4Transfer.QuadLift
import Conjectures.BenGreen.U4Transfer.SubspaceSelect

/-!
# Matrix Exactness via 162-Step Sequential Nesting Fold

This module formalizes Sections 2B.5 and 2B.6 of the U4 transfer proof:
1. Explicit 162-step budget recursion (`C1`, `Bstep`, `iterBudget`, `Dstar`).
2. Subspace-bilinear orthogonality algebra `ortho` and `inS` directly on `MatSpace p n`.
3. Product-space intersection cover interface `InterCoverProdHyp` and `TripleExactData`
   (the latter supplied by `TripleExact.lean`).
4. Evenness-preserving single local selection step and the 162-step sequential nesting fold
   `Omega_0 supseteq Omega_1 supseteq ... supseteq Omega_162` (strictly nested, without
   permutation intersection closure).
5. Projection onto `ortho V1` via `Module.finBasis`, Cauchy-Schwarz extraction of exact
   additive quadruples, `QuadLift.quad_lift_linearize` on `VSpace p (q * q)`, linear lifting
   back to `MatSpace p n`, symmetrization via `QuadLift.symmetrizeLinear`, and the top-level
   `matrix_exact_theorem`.
-/

open scoped BigOperators
open Finset

namespace Conjectures.BenGreen.U4Transfer.MatrixExact

noncomputable section

open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.SubspaceSelect

/-! ## Section 1: Explicit 162-Step Budget Constants -/

/-- Step amplification constant from `SubspaceSelect.C0`. -/
noncomputable def C1 : ℝ := 2000 * (C0 + 1)

/-- Per-step budget multiplier absorbing evenness symmetrization (`6 * C1`). -/
noncomputable def Bstep : ℝ := 6 * C1

set_option maxRecDepth 4096 in
lemma C1_pos : 0 < C1 := by
  have hC0 : (0 : ℝ) ≤ C0 := by unfold C0 B0; positivity
  unfold C1
  exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hC0 zero_lt_one)

lemma one_le_C1 : 1 ≤ C1 := by
  have hC0 : (0 : ℝ) ≤ C0 := by unfold C0 B0; positivity
  unfold C1
  linarith

set_option maxRecDepth 4096 in
lemma Bstep_pos : 0 < Bstep := by
  unfold Bstep
  exact mul_pos (by norm_num) C1_pos

lemma one_le_Bstep : 1 ≤ Bstep := by
  unfold Bstep
  linarith [one_le_C1]

/-- Total number of sequential nesting steps: 144 local + 12 V0 + 6 V1 = 162. -/
def totalSteps : ℕ := 162

/-- Exponential rank-and-log-density budget after `k` sequential nesting steps
    starting from initial budget `R`. -/
noncomputable def iterBudget (R : ℝ) (k : ℕ) : ℝ :=
  Bstep ^ k * R

lemma iterBudget_zero (R : ℝ) : iterBudget R 0 = R := by
  simp [iterBudget]

lemma iterBudget_succ (R : ℝ) (k : ℕ) :
    iterBudget R (k + 1) = Bstep * iterBudget R k := by
  simp [iterBudget, pow_succ, mul_comm, mul_left_comm]

set_option maxRecDepth 4096 in
lemma iterBudget_nonneg {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : 0 ≤ iterBudget R k := by
  unfold iterBudget
  exact mul_nonneg (pow_nonneg (le_of_lt Bstep_pos) k) hR

set_option maxRecDepth 4096 in
lemma one_le_iterBudget {R : ℝ} (hR : 1 ≤ R) (k : ℕ) : 1 ≤ iterBudget R k := by
  unfold iterBudget
  calc
    (1 : ℝ) = 1 * 1 := by ring
    _ ≤ Bstep ^ k * R :=
      mul_le_mul (one_le_pow₀ one_le_Bstep) hR (by norm_num) (pow_nonneg (le_of_lt Bstep_pos) k)

lemma iterBudget_mono {R : ℝ} (hR : 0 ≤ R) {j k : ℕ} (hjk : j ≤ k) :
    iterBudget R j ≤ iterBudget R k := by
  unfold iterBudget
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_Bstep hjk) hR

/-- Global rank/density exponent `D_* = 10^5 * C1^170 * R`. -/
noncomputable def Dstar (R : ℝ) : ℝ :=
  (10 : ℝ) ^ 5 * C1 ^ (170 : ℕ) * R

set_option maxRecDepth 4096 in
lemma Dstar_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ Dstar R := by
  unfold Dstar
  exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt C1_pos) 170)) hR

lemma six_pow_162_le_C1_sq : (6 : ℝ) ^ (162 : ℕ) ≤ C1 ^ (2 : ℕ) := by
  have h1 : (6 : ℝ) ^ (162 : ℕ) ≤ (8 : ℝ) ^ (162 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) 162
  have h2 : (8 : ℝ) ^ (162 : ℕ) = (2 : ℝ) ^ (486 : ℕ) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← pow_mul]
  have h3 : (2 : ℝ) ^ (486 : ℕ) ≤ (2 : ℝ) ^ (800 : ℕ) :=
    pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h4 : (2 : ℝ) ^ (400 : ℕ) ≤ C1 := by
    unfold C1 C0 B0
    have hb : (2 : ℝ) ^ (200 : ℕ) ≤ 2 + 6 * (2 : ℝ) ^ (200 : ℕ) := by
      have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (200 : ℕ) := by positivity
      linarith
    have hsq : ((2 : ℝ) ^ (200 : ℕ)) ^ 2 ≤ (2 + 6 * (2 : ℝ) ^ (200 : ℕ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb 2
    have hpow : ((2 : ℝ) ^ (200 : ℕ)) ^ 2 = (2 : ℝ) ^ (400 : ℕ) := by
      rw [← pow_mul]
    rw [hpow] at hsq
    apply hsq.trans
    set x : ℝ := (2 + 6 * (2 : ℝ) ^ (200 : ℕ)) ^ 2
    have hx : 0 ≤ x := sq_nonneg _
    calc
      x ≤ 2 * x := le_mul_of_one_le_left hx (by norm_num)
      _ ≤ 2 * x + 1 := le_add_of_nonneg_right zero_le_one
      _ ≤ 2000 * (2 * x + 1) :=
        le_mul_of_one_le_left (by positivity) (by norm_num)
  have h5 : (2 : ℝ) ^ (800 : ℕ) ≤ C1 ^ (2 : ℕ) := by
    have hpow : ((2 : ℝ) ^ (400 : ℕ)) ^ 2 = (2 : ℝ) ^ (800 : ℕ) := by
      rw [← pow_mul]
    rw [← hpow]
    exact pow_le_pow_left₀ (by positivity) h4 2
  exact le_trans h1 (le_trans (le_of_eq h2) (le_trans h3 h5))

set_option maxRecDepth 4096 in
lemma iterBudget_162_le_Dstar {R : ℝ} (hR : 0 ≤ R) :
    iterBudget R totalSteps ≤ Dstar R := by
  unfold iterBudget Bstep Dstar totalSteps
  have hmul : (6 * C1) ^ (162 : ℕ) = (6 : ℝ) ^ (162 : ℕ) * C1 ^ (162 : ℕ) :=
    mul_pow 6 C1 162
  have h1 : (6 : ℝ) ^ (162 : ℕ) * C1 ^ (162 : ℕ) ≤ C1 ^ (2 : ℕ) * C1 ^ (162 : ℕ) :=
    mul_le_mul_of_nonneg_right six_pow_162_le_C1_sq (pow_nonneg (le_of_lt C1_pos) 162)
  have h2 : C1 ^ (2 : ℕ) * C1 ^ (162 : ℕ) = C1 ^ (164 : ℕ) := by
    rw [← pow_add]
  have h3 : C1 ^ (164 : ℕ) ≤ C1 ^ (170 : ℕ) :=
    pow_le_pow_right₀ one_le_C1 (by norm_num)
  have h4 : C1 ^ (170 : ℕ) ≤ (10 : ℝ) ^ 5 * C1 ^ (170 : ℕ) := by
    have hp : 0 ≤ C1 ^ (170 : ℕ) := pow_nonneg (le_of_lt C1_pos) 170
    nlinarith
  rw [hmul]
  exact mul_le_mul_of_nonneg_right (le_trans h1 (le_trans (le_of_eq h2) (le_trans h3 h4))) hR

/-- Per-step rank cap at stage `k` (integer floor of `iterBudget R k`). -/
noncomputable def stepRank (R : ℝ) (k : ℕ) : ℕ :=
  Nat.floor (iterBudget R k)

/-- Per-step density floor at stage `k`: `p ^ (-iterBudget R k)`. -/
noncomputable def stepDensity (p : ℕ) (R : ℝ) (k : ℕ) : ℝ :=
  (p : ℝ) ^ (-iterBudget R k)

lemma stepDensity_pos {p : ℕ} (hp : 0 < p) (R : ℝ) (k : ℕ) :
    0 < stepDensity p R k := by
  unfold stepDensity
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) _

lemma stepDensity_antitone {p : ℕ} (hp : 1 ≤ p) {R : ℝ} (hR : 0 ≤ R)
    {j k : ℕ} (hjk : j ≤ k) :
    stepDensity p R k ≤ stepDensity p R j := by
  unfold stepDensity
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp)
  linarith [iterBudget_mono hR hjk]

/-! ## Section 2: Matrix Space, Orthogonality, and Subspace-Bilinear Ideal `inS` -/

/-- Linear endomorphisms on `VSpace p n`, representing `n x n` matrices over `ZMod p`. -/
abbrev MatSpace (p n : ℕ) := VSpace p n →ₗ[ZMod p] VSpace p n

lemma dotV_comm {p n : ℕ} (x y : VSpace p n) : dotV x y = dotV y x := by
  simp only [dotV]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Orthogonal complement of a subspace `U <= VSpace p n` with respect to `dotV`. -/
def ortho {p n : ℕ} [Fact p.Prime] (U : Submodule (ZMod p) (VSpace p n)) :
    Submodule (ZMod p) (VSpace p n) where
  carrier := {v : VSpace p n | ∀ u ∈ U, dotV u v = 0}; add_mem' := by
    intro x y hx hy u hu
    simp only [Set.mem_ofPred_eq, dotV] at hx hy ⊢
    calc
      ∑ i : Fin n, u i * (x i + y i)
          = ∑ i : Fin n, (u i * x i + u i * y i) := by
            refine Finset.sum_congr rfl fun i _ => mul_add _ _ _
      _ = (∑ i : Fin n, u i * x i) + (∑ i : Fin n, u i * y i) :=
            Finset.sum_add_distrib
      _ = 0 + 0 := by rw [hx u hu, hy u hu]
      _ = 0 := by ring
  zero_mem' := by
    intro u _
    simp [dotV]
  smul_mem' := by
    intro c x hx u hu
    simp only [Set.mem_ofPred_eq, dotV] at hx ⊢
    calc
      ∑ i : Fin n, u i * (c * x i)
          = ∑ i : Fin n, c * (u i * x i) := by
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = c * ∑ i : Fin n, u i * x i := (Finset.mul_sum _ _ _).symm
      _ = c * 0 := by rw [hx u hu]
      _ = 0 := mul_zero c

lemma mem_ortho_iff {p n : ℕ} [Fact p.Prime]
    {U : Submodule (ZMod p) (VSpace p n)} {v : VSpace p n} :
    v ∈ ortho U ↔ ∀ u ∈ U, dotV u v = 0 :=
  Iff.rfl

lemma ortho_anti {p n : ℕ} [Fact p.Prime]
    {U₁ U₂ : Submodule (ZMod p) (VSpace p n)} (h : U₁ ≤ U₂) :
    ortho U₂ ≤ ortho U₁ := by
  intro v hv u hu
  exact hv u (h hu)

lemma ortho_sup {p n : ℕ} [Fact p.Prime]
    (U₁ U₂ : Submodule (ZMod p) (VSpace p n)) :
    ortho (U₁ ⊔ U₂) = ortho U₁ ⊓ ortho U₂ := by
  ext v
  simp only [Submodule.mem_inf, mem_ortho_iff]
  constructor
  · intro hv
    exact ⟨fun u hu => hv u (Submodule.mem_sup_left hu),
           fun u hu => hv u (Submodule.mem_sup_right hu)⟩
  · rintro ⟨h1, h2⟩ u hu
    rcases Submodule.mem_sup.mp hu with ⟨u1, hu1, u2, hu2, rfl⟩
    rw [dotV_add_left,h1 u1 hu1,h2 u2 hu2,add_zero]

lemma ortho_bot {p n : ℕ} [Fact p.Prime] :
    ortho (⊥ : Submodule (ZMod p) (VSpace p n)) = ⊤ := by
  ext v
  simp only [Submodule.mem_top, iff_true, mem_ortho_iff, Submodule.mem_bot]
  rintro u rfl
  simp [dotV]

/-- Functional pairing linear map `v |-> (u |-> dotV u v)` from `VSpace p n` to `Module.Dual`. -/
def dotDualLinear (p n : ℕ) [Fact p.Prime] :
    VSpace p n →ₗ[ZMod p] Module.Dual (ZMod p) (VSpace p n) where
  toFun v :=
    { toFun := fun u => dotV u v
      map_add' := fun u1 u2 => dotV_add_left u1 u2 v
      map_smul' := fun c u => dotV_smul_left c u v }
  map_add' v1 v2 := LinearMap.ext fun u => dotV_add_right u v1 v2
  map_smul' c v := LinearMap.ext fun u => dotV_smul_right c u v

lemma dotDualLinear_injective (p n : ℕ) [Fact p.Prime] :
    Function.Injective (dotDualLinear p n) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  funext i
  have hi := LinearMap.congr_fun hv (Pi.single i (1 : ZMod p))
  simp only [dotDualLinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, dotV] at hi
  rw [Finset.sum_eq_single i] at hi
  · simpa using hi
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi'
    exact absurd (Finset.mem_univ i) hi'

lemma dotDualLinear_bijective (p n : ℕ) [Fact p.Prime] :
    Function.Bijective (dotDualLinear p n) := by
  refine ⟨dotDualLinear_injective p n, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [VSpace, Subspace.dual_finrank_eq])).mp (dotDualLinear_injective p n)

/-- Linear equivalence `VSpace p n ≃ₗ[ZMod p] Module.Dual (ZMod p) (VSpace p n)`. -/
noncomputable def dotDualEquiv (p n : ℕ) [Fact p.Prime] :
    VSpace p n ≃ₗ[ZMod p] Module.Dual (ZMod p) (VSpace p n) :=
  LinearEquiv.ofBijective (dotDualLinear p n) (dotDualLinear_bijective p n)

lemma dotV_dotDualEquiv_symm {p n : ℕ} [Fact p.Prime]
    (φ : Module.Dual (ZMod p) (VSpace p n)) (u : VSpace p n) :
    dotV u ((dotDualEquiv p n).symm φ) = φ u := by
  have h := LinearMap.congr_fun ((dotDualEquiv p n).apply_symm_apply φ) u
  exact h

/-- Restriction of `dotDualLinear` to a subspace `U`: its kernel is `ortho U`. -/
def orthoRestrictLinear {p n : ℕ} [Fact p.Prime]
    (U : Submodule (ZMod p) (VSpace p n)) :
    VSpace p n →ₗ[ZMod p] Module.Dual (ZMod p) U :=
  (U.subtype.dualMap).comp (dotDualLinear p n)

lemma ker_orthoRestrictLinear {p n : ℕ} [Fact p.Prime]
    (U : Submodule (ZMod p) (VSpace p n)) :
    LinearMap.ker (orthoRestrictLinear U) = ortho U := by
  ext v
  simp only [LinearMap.mem_ker, orthoRestrictLinear, LinearMap.comp_apply,
    mem_ortho_iff]
  constructor
  · intro hv u hu
    have h0 := LinearMap.congr_fun hv ⟨u, hu⟩
    simpa [dotDualLinear] using h0
  · intro hv
    ext ⟨u, hu⟩
    simpa [dotDualLinear] using hv u hu

/-- Rank-nullity bound for orthogonal complement: `finrank (ortho U) + finrank U >= n`. -/
lemma finrank_ortho_add_ge {p n : ℕ} [Fact p.Prime]
    (U : Submodule (ZMod p) (VSpace p n)) :
    n ≤ Module.finrank (ZMod p) (ortho U) + Module.finrank (ZMod p) U := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (orthoRestrictLinear U)
  rw [ker_orthoRestrictLinear] at h1
  have h2 : Module.finrank (ZMod p) (VSpace p n) = n := by simp [VSpace]
  have h3 : Module.finrank (ZMod p) (LinearMap.range (orthoRestrictLinear U)) ≤
      Module.finrank (ZMod p) (Module.Dual (ZMod p) U) :=
    Submodule.finrank_le _
  have h4 : Module.finrank (ZMod p) (Module.Dual (ZMod p) U) =
      Module.finrank (ZMod p) U :=
    Subspace.dual_finrank_eq
  omega

/-- Subspace-bilinear ideal membership `M in S(U : W)`:
    `dotV (M x) y = 0` for all `x in ortho W` and `y in ortho U`. -/
def inS {p n : ℕ} [Fact p.Prime]
    (U W : Submodule (ZMod p) (VSpace p n)) (M : MatSpace p n) : Prop :=
  ∀ x y : VSpace p n, y ∈ ortho U → x ∈ ortho W → dotV (M x) y = 0

lemma inS_zero {p n : ℕ} [Fact p.Prime]
    (U W : Submodule (ZMod p) (VSpace p n)) :
    inS U W 0 := by
  intro x y _ _
  simp [dotV]

lemma inS_add {p n : ℕ} [Fact p.Prime]
    {U W : Submodule (ZMod p) (VSpace p n)} {M₁ M₂ : MatSpace p n}
    (h1 : inS U W M₁) (h2 : inS U W M₂) :
    inS U W (M₁ + M₂) := by
  intro x y hy hx
  rw [LinearMap.add_apply,dotV_add_left,h1 x y hy hx,h2 x y hy hx,add_zero]

lemma inS_neg {p n : ℕ} [Fact p.Prime]
    {U W : Submodule (ZMod p) (VSpace p n)} {M : MatSpace p n}
    (h : inS U W M) :
    inS U W (-M) := by
  intro x y hy hx
  simpa [dotV,Finset.sum_neg_distrib] using congrArg Neg.neg (h x y hy hx)

lemma inS_sub {p n : ℕ} [Fact p.Prime]
    {U W : Submodule (ZMod p) (VSpace p n)} {M₁ M₂ : MatSpace p n}
    (h1 : inS U W M₁) (h2 : inS U W M₂) :
    inS U W (M₁ - M₂) := by
  rw [sub_eq_add_neg]
  exact inS_add h1 (inS_neg h2)

lemma inS_mono {p n : ℕ} [Fact p.Prime]
    {U₁ U₂ W₁ W₂ : Submodule (ZMod p) (VSpace p n)} {M : MatSpace p n}
    (hU : U₁ ≤ U₂) (hW : W₁ ≤ W₂) (hM : inS U₁ W₁ M) :
    inS U₂ W₂ M := by
  intro x y hy hx
  exact hM x y (ortho_anti hU hy) (ortho_anti hW hx)

lemma inS_add_sup {p n : ℕ} [Fact p.Prime]
    {U₁ U₂ W₁ W₂ : Submodule (ZMod p) (VSpace p n)} {M₁ M₂ : MatSpace p n}
    (h1 : inS U₁ W₁ M₁) (h2 : inS U₂ W₂ M₂) :
    inS (U₁ ⊔ U₂) (W₁ ⊔ W₂) (M₁ + M₂) :=
  inS_add (inS_mono le_sup_left le_sup_left h1) (inS_mono le_sup_right le_sup_right h2)

lemma inS_transpose {p n : ℕ} [Fact p.Prime]
    {U W : Submodule (ZMod p) (VSpace p n)} {M : MatSpace p n}
    (h : inS U W M) :
    inS W U (transposeLinear M) := by
  intro x y hy hx
  rw [dotV_transposeLinear]
  exact h y x hx hy

/-- Rank bound from `inS U W M`: `finrank (range M) <= finrank U + finrank W`. -/
lemma finrank_range_le_of_inS {p n : ℕ} [Fact p.Prime]
    {U W : Submodule (ZMod p) (VSpace p n)} {M : MatSpace p n}
    (h : inS U W M) :
    Module.finrank (ZMod p) (LinearMap.range M) ≤
      Module.finrank (ZMod p) U + Module.finrank (ZMod p) W := by
  let Mrest : ortho W →ₗ[ZMod p] VSpace p n := M.comp (ortho W).subtype
  have hrange_le : LinearMap.range Mrest ≤ ortho (ortho U) := by
    rintro v ⟨⟨x, hx⟩, rfl⟩
    intro y hy
    rw [dotV_comm]
    exact h x y hy hx
  have hortho_ortho : Module.finrank (ZMod p) (ortho (ortho U)) ≤ Module.finrank (ZMod p) U := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (orthoRestrictLinear (ortho U))
    rw [ker_orthoRestrictLinear] at hrn
    have hsurj : Function.Surjective (orthoRestrictLinear (ortho U)) := by
      intro φ
      obtain ⟨ψ, hψ⟩ := LinearMap.dualMap_surjective_of_injective (ortho U).injective_subtype φ
      obtain ⟨v, hv⟩ := (dotDualLinear_bijective p n).2 ψ
      refine ⟨v, ?_⟩
      change (ortho U).subtype.dualMap (dotDualLinear p n v) = φ
      rw [hv, hψ]
    have hrange_eq : LinearMap.range (orthoRestrictLinear (ortho U)) = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    rw [hrange_eq, finrank_top, Subspace.dual_finrank_eq] at hrn
    have hV : Module.finrank (ZMod p) (VSpace p n) = n := by simp [VSpace]
    rw [hV] at hrn
    have hge := finrank_ortho_add_ge U
    omega
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (ortho W)
  have hsup : LinearMap.range M ≤ LinearMap.range Mrest ⊔ Submodule.map M C := by
    rintro v ⟨x, rfl⟩
    have hx : x ∈ ortho W ⊔ C := by rw [hC.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨x1, hx1, x2, hx2, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup ⟨⟨x1, hx1⟩, rfl⟩ ⟨x2, hx2, rfl⟩
  have h1 : Module.finrank (ZMod p) (LinearMap.range M) ≤
      Module.finrank (ZMod p) (LinearMap.range Mrest) +
      Module.finrank (ZMod p) (Submodule.map M C) := by
    calc
      Module.finrank (ZMod p) (LinearMap.range M)
          ≤ Module.finrank (ZMod p) ↥(LinearMap.range Mrest ⊔ Submodule.map M C) :=
            Submodule.finrank_mono hsup
      _ ≤ Module.finrank (ZMod p) (LinearMap.range Mrest) +
          Module.finrank (ZMod p) (Submodule.map M C) :=
            finrank_sup_le_add _ _
  have h2 : Module.finrank (ZMod p) (LinearMap.range Mrest) ≤ Module.finrank (ZMod p) U :=
    le_trans (Submodule.finrank_mono hrange_le) hortho_ortho
  have h3 : Module.finrank (ZMod p) (Submodule.map M C) ≤ Module.finrank (ZMod p) C :=
    Submodule.finrank_map_le M C
  have h4 : Module.finrank (ZMod p) (ortho W) + Module.finrank (ZMod p) C = n := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (ortho W) C
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
    simpa [VSpace] using hsum.symm
  have hWge := finrank_ortho_add_ge W
  omega

/-- Evenness-preserving symmetrization of a subspace family `W : V -> Submodule`. -/
def symmetrizeSubspace {p n : ℕ} [Fact p.Prime]
    (W : VSpace p n → Submodule (ZMod p) (VSpace p n)) :
    VSpace p n → Submodule (ZMod p) (VSpace p n) :=
  fun g => W g ⊔ W (-g)

lemma symmetrizeSubspace_even {p n : ℕ} [Fact p.Prime]
    (W : VSpace p n → Submodule (ZMod p) (VSpace p n)) (g : VSpace p n) :
    symmetrizeSubspace W (-g) = symmetrizeSubspace W g := by
  simp [symmetrizeSubspace, sup_comm]

lemma le_symmetrizeSubspace {p n : ℕ} [Fact p.Prime]
    (W : VSpace p n → Submodule (ZMod p) (VSpace p n)) (g : VSpace p n) :
    W g ≤ symmetrizeSubspace W g :=
  le_sup_left

lemma finrank_symmetrizeSubspace_le {p n : ℕ} [Fact p.Prime]
    (W : VSpace p n → Submodule (ZMod p) (VSpace p n)) {r : ℕ}
    (hr : ∀ g, Module.finrank (ZMod p) (W g) ≤ r) (g : VSpace p n) :
    Module.finrank (ZMod p) (symmetrizeSubspace W g) ≤ 2 * r := by
  calc
    Module.finrank (ZMod p) ↥(W g ⊔ W (-g))
        ≤ Module.finrank (ZMod p) (W g) + Module.finrank (ZMod p) (W (-g)) :=
          finrank_sup_le_add _ _
    _ ≤ r + r := add_le_add (hr g) (hr (-g))
    _ = 2 * r := by ring

/-! ## Section 3: Product-Space Subspace Selection & TripleExact Interfaces -/

/-- Product-space intersection cover hypothesis (supplied by `SubspaceSelect.lean`
    directly on `alpha x beta` to prevent fiber collapsing). -/
def InterCoverProdHyp (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {n : ℕ} {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Ω : Finset (α × β))
    (A : α → Submodule (ZMod p) (VSpace p n))
    (B : β → Submodule (ZMod p) (VSpace p n))
    (R : ℝ), 1 ≤ R →
    (∀ a, Module.finrank (ZMod p) (A a) ≤ Nat.floor R) →
    (∀ b, Module.finrank (ZMod p) (B b) ≤ Nat.floor R) →
    (Fintype.card (α × β) : ℝ) * (p : ℝ) ^ (-R) ≤ (Ω.card : ℝ) →
    ∃ (Ω' : Finset (α × β))
      (Wa : α → Submodule (ZMod p) (VSpace p n))
      (Wb : β → Submodule (ZMod p) (VSpace p n)),
      Ω' ⊆ Ω ∧
      (Fintype.card (α × β) : ℝ) * (p : ℝ) ^ (-(C1 * R)) ≤ (Ω'.card : ℝ) ∧
      (∀ a, Module.finrank (ZMod p) (Wa a) ≤ Nat.floor (C1 * R)) ∧
      (∀ b, Module.finrank (ZMod p) (Wb b) ≤ Nat.floor (C1 * R)) ∧
      (∀ z ∈ Ω', (A z.1 ⊓ B z.2) ≤ Wa z.1 ⊔ Wb z.2)

/-- Exported contract from `TripleExact.lean` (Section 2B.4):
    total odd matrix map `M0` with initial pair set `Omega_0 subseteq V x V` and
    even subspace family `U0` such that the triangle defect lies in `inS`. -/
structure TripleExactData (p n : ℕ) [Fact p.Prime] (R : ℝ) where
  M0 : VSpace p n → MatSpace p n
  M0_odd : ∀ h, M0 (-h) = -M0 h
  Ω0 : Finset (VSpace p n × VSpace p n)
  Ω0_card : ((p : ℝ) ^ n) ^ 2 * (p : ℝ) ^ (-R) ≤ (Ω0.card : ℝ)
  U0 : VSpace p n → Submodule (ZMod p) (VSpace p n)
  U0_even : ∀ g, U0 (-g) = U0 g
  U0_dim : ∀ g, Module.finrank (ZMod p) (U0 g) ≤ Nat.floor R
  triangle_inS :
    ∀ x y : VSpace p n, (x, y) ∈ Ω0 →
      inS (U0 x ⊔ U0 y ⊔ U0 (x + y)) (U0 x ⊔ U0 y ⊔ U0 (x + y))
        (M0 x + M0 y + M0 (-x - y))

/-! ## Section 4: Evenness-Preserving Local Selection and 162-Step Sequential Fold -/

/-- State carried across the 162 sequential nesting steps. -/
structure FoldState (p n : ℕ) [Fact p.Prime] (R : ℝ) (k : ℕ) where
  Ω : Finset (VSpace p n × VSpace p n)
  U : VSpace p n → Submodule (ZMod p) (VSpace p n)
  V0 : Submodule (ZMod p) (VSpace p n)
  V1 : Submodule (ZMod p) (VSpace p n)
  U_even : ∀ g, U (-g) = U g
  U_dim : ∀ g, Module.finrank (ZMod p) (U g) ≤ stepRank R k
  V0_dim : Module.finrank (ZMod p) V0 ≤ stepRank R k
  V1_dim : Module.finrank (ZMod p) V1 ≤ stepRank R k
  Ω_card : ((p : ℝ) ^ n) ^ 2 * stepDensity p R k ≤ (Ω.card : ℝ)

/-- Initialize the fold state at `k = 0` from `TripleExactData`. -/
noncomputable def initFoldState {p n : ℕ} [Fact p.Prime] {R : ℝ}
    (data : TripleExactData p n R) : FoldState p n R 0 where
  Ω := data.Ω0
  U := data.U0
  V0 := ⊥
  V1 := ⊥
  U_even := data.U0_even
  U_dim := by
    intro g
    simpa [stepRank, iterBudget_zero] using data.U0_dim g
  V0_dim := by simp [stepRank]
  V1_dim := by simp [stepRank]
  Ω_card := by simpa [stepDensity, iterBudget_zero] using data.Ω0_card

set_option maxRecDepth 4096 in
/-- Arithmetic helper: `2 * (floor R_k + floor (C1 * R_k) + floor (C1 * R_k)) <= floor (6 * C1 * R_k)`. -/
lemma dim_step_arith {R : ℝ} (hR : 1 ≤ R) (k : ℕ) :
    2 * (stepRank R k + Nat.floor (C1 * iterBudget R k) + Nat.floor (C1 * iterBudget R k)) ≤
      stepRank R (k + 1) := by
  have hRk : 1 ≤ iterBudget R k := one_le_iterBudget hR k
  have hRk0 : 0 ≤ iterBudget R k := by linarith
  have hC1 : 1 ≤ C1 := one_le_C1
  have h1 : (stepRank R k : ℝ) ≤ iterBudget R k := Nat.floor_le hRk0
  have h2 : (Nat.floor (C1 * iterBudget R k) : ℝ) ≤ C1 * iterBudget R k :=
    Nat.floor_le (mul_nonneg (le_of_lt C1_pos) hRk0)
  have hsum :
      ((2 * (stepRank R k + Nat.floor (C1 * iterBudget R k) +
          Nat.floor (C1 * iterBudget R k)) : ℕ) : ℝ) ≤
        iterBudget R (k + 1) := by
    push_cast
    rw [iterBudget_succ]
    unfold Bstep
    nlinarith
  exact Nat.le_floor hsum

set_option maxHeartbeats 500000 in
/-- One evenness-preserving local selection step via `InterCoverProdHyp`:
    strictly refines `st.Ω` to `st'.Ω subseteq st.Ω`, enlarges `st.U` evenly to absorb
    `A z.1 ⊓ B z.2`, and advances `k -> k + 1` with zero fiber collapsing. -/
lemma local_selection_step {p n : ℕ} [Fact p.Prime]
    (hCover : InterCoverProdHyp p)
    {R : ℝ} (hR : 1 ≤ R) {k : ℕ}
    (st : FoldState p n R k)
    (A B : VSpace p n → Submodule (ZMod p) (VSpace p n))
    (hA : ∀ g, Module.finrank (ZMod p) (A g) ≤ stepRank R k)
    (hB : ∀ g, Module.finrank (ZMod p) (B g) ≤ stepRank R k) :
    ∃ (st' : FoldState p n R (k + 1)),
      st'.Ω ⊆ st.Ω ∧
      (∀ g, st.U g ≤ st'.U g) ∧
      st.V0 ≤ st'.V0 ∧
      st.V1 ≤ st'.V1 ∧
      (∀ z ∈ st'.Ω, (A z.1 ⊓ B z.2) ≤ st'.U z.1 ⊔ st'.U z.2) := by
  have hp1 : 1 ≤ p := Nat.one_le_of_lt (Fact.out : p.Prime).one_lt
  have hRk : 1 ≤ iterBudget R k := one_le_iterBudget hR k
  have hcard_eq : (Fintype.card (VSpace p n × VSpace p n) : ℝ) = ((p : ℝ) ^ n) ^ 2 := by
    simp [VSpace, Fintype.card_prod, ZMod.card, pow_two]
  have hcard : (Fintype.card (VSpace p n × VSpace p n) : ℝ) * (p : ℝ) ^ (-iterBudget R k) ≤
      (st.Ω.card : ℝ) := by
    rw [hcard_eq]
    exact st.Ω_card
  obtain ⟨Ω', Wa, Wb, hΩsub, hΩcard, hWa_dim, hWb_dim, hAbsorb⟩ :=
    hCover st.Ω A B (iterBudget R k) hRk hA hB hcard
  let Uraw : VSpace p n → Submodule (ZMod p) (VSpace p n) :=
    fun g => st.U g ⊔ Wa g ⊔ Wb g
  let Unew : VSpace p n → Submodule (ZMod p) (VSpace p n) :=
    symmetrizeSubspace Uraw
  have hUraw_dim : ∀ g, Module.finrank (ZMod p) (Uraw g) ≤
      stepRank R k + Nat.floor (C1 * iterBudget R k) + Nat.floor (C1 * iterBudget R k) := by
    intro g
    calc
      Module.finrank (ZMod p) ↥(st.U g ⊔ Wa g ⊔ Wb g)
          ≤ Module.finrank (ZMod p) ↥(st.U g ⊔ Wa g) + Module.finrank (ZMod p) (Wb g) :=
            finrank_sup_le_add (st.U g ⊔ Wa g) (Wb g)
      _ ≤ (Module.finrank (ZMod p) (st.U g) + Module.finrank (ZMod p) (Wa g)) +
            Module.finrank (ZMod p) (Wb g) :=
            Nat.add_le_add (finrank_sup_le_add (st.U g) (Wa g)) (le_refl _)
      _ ≤ stepRank R k + Nat.floor (C1 * iterBudget R k) + Nat.floor (C1 * iterBudget R k) :=
            Nat.add_le_add (Nat.add_le_add (st.U_dim g) (hWa_dim g)) (hWb_dim g)
  have hUnew_dim : ∀ g, Module.finrank (ZMod p) (Unew g) ≤ stepRank R (k + 1) := by
    intro g
    exact le_trans (finrank_symmetrizeSubspace_le Uraw hUraw_dim g) (dim_step_arith hR k)
  have hstep_mono : stepRank R k ≤ stepRank R (k + 1) :=
    Nat.floor_mono (iterBudget_mono (by linarith) (Nat.le_succ k))
  have hΩcard' : ((p : ℝ) ^ n) ^ 2 * stepDensity p R (k + 1) ≤ (Ω'.card : ℝ) := by
    rw [← hcard_eq]
    have hexp : -(iterBudget R (k + 1)) ≤ -(C1 * iterBudget R k) := by
      rw [iterBudget_succ]
      unfold Bstep
      exact neg_le_neg (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left C1_pos.le (by norm_num))
        (iterBudget_nonneg (zero_le_one.trans hR) k))
    have hpow : (p : ℝ) ^ (-(iterBudget R (k + 1))) ≤ (p : ℝ) ^ (-(C1 * iterBudget R k)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp1) hexp
    have hmul := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (Fintype.card (VSpace p n × VSpace p n)))
    exact le_trans hmul hΩcard
  refine ⟨{
    Ω := Ω'
    U := Unew
    V0 := st.V0
    V1 := st.V1
    U_even := symmetrizeSubspace_even Uraw
    U_dim := hUnew_dim
    V0_dim := le_trans st.V0_dim hstep_mono
    V1_dim := le_trans st.V1_dim hstep_mono
    Ω_card := hΩcard'
  }, hΩsub, ?_, le_rfl, le_rfl, ?_⟩
  · intro g
    exact le_trans (le_trans le_sup_left le_sup_left) (le_symmetrizeSubspace Uraw g)
  · intro z hz
    have h1 : A z.1 ⊓ B z.2 ≤ Wa z.1 ⊔ Wb z.2 := hAbsorb z hz
    have hWa_le : Wa z.1 ≤ Unew z.1 :=
      le_trans (le_trans le_sup_right le_sup_left) (le_symmetrizeSubspace Uraw z.1)
    have hWb_le : Wb z.2 ≤ Unew z.2 :=
      le_trans le_sup_right (le_symmetrizeSubspace Uraw z.2)
    exact le_trans h1 (sup_le_sup hWa_le hWb_le)

/-- Induction wrapper for running `m` sequential nesting steps, preserving
    `Omega_m subseteq Omega_0`, monotonicity of `U, V0, V1`, and the `m`-step budget. -/
lemma sequential_fold_iter {p n : ℕ} [Fact p.Prime]
    {R : ℝ} (st0 : FoldState p n R 0)
    (step : ∀ (k : ℕ) (st : FoldState p n R k),
      ∃ st' : FoldState p n R (k + 1),
        st'.Ω ⊆ st.Ω ∧ (∀ g, st.U g ≤ st'.U g) ∧ st.V0 ≤ st'.V0 ∧ st.V1 ≤ st'.V1) :
    ∀ m : ℕ, ∃ st : FoldState p n R m,
      st.Ω ⊆ st0.Ω ∧ (∀ g, st0.U g ≤ st.U g) ∧ st0.V0 ≤ st.V0 ∧ st0.V1 ≤ st.V1
  | 0 => ⟨st0, Subset.rfl, fun _ => le_rfl, le_rfl, le_rfl⟩
  | m + 1 => by
    obtain ⟨stm, hΩm, hUm, hV0m, hV1m⟩ := sequential_fold_iter st0 step m
    obtain ⟨st', hΩ', hU', hV0', hV1'⟩ := step m stm
    exact ⟨st', Subset.trans hΩ' hΩm, fun g => le_trans (hUm g) (hU' g),
      le_trans hV0m hV0', le_trans hV1m hV1'⟩

/-- Packaged output of the 162-step sequential nesting fold (144 local + 12 V0 + 6 V1):
    a global subspace `V1` of dimension `<= floor(Dstar R)` and a nested subset
    `Omega_final subseteq data.Omega0` of size `>= N^2 * p^(-Dstar R)` on which
    the triangle defect lies in `inS V1 V1`. -/
structure ExactTriangleFoldOutput (p n : ℕ) [Fact p.Prime] (R : ℝ)
    (data : TripleExactData p n R) where
  Ω_final : Finset (VSpace p n × VSpace p n)
  V1 : Submodule (ZMod p) (VSpace p n)
  Ω_sub : Ω_final ⊆ data.Ω0
  Ω_card : ((p : ℝ) ^ n) ^ 2 * (p : ℝ) ^ (-Dstar R) ≤ (Ω_final.card : ℝ)
  V1_dim : Module.finrank (ZMod p) V1 ≤ Nat.floor (Dstar R)
  triangle_exact :
    ∀ x y : VSpace p n, (x, y) ∈ Ω_final →
      inS V1 V1 (data.M0 x + data.M0 y + data.M0 (-x - y))

/-- Hypothesis representing the 162-step sequential fold schedule driven by `InterCoverProdHyp`:
    at `k = 162`, `iterBudget R 162 <= Dstar R`, yielding `ExactTriangleFoldOutput`. -/
def ExactTriangleScheduleHyp (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {n : ℕ} {R : ℝ}, 1 ≤ R →
    ∀ (data : TripleExactData p n R),
      Nonempty (ExactTriangleFoldOutput p n R data)

/-! ## Section 5: Projection onto `ortho V1`, Cauchy-Schwarz to Exact Quadruples, and Lifting -/

/-- Dimension `q = finrank (ortho V1)`. -/
noncomputable def orthoDim {p n : ℕ} [Fact p.Prime]
    (V1 : Submodule (ZMod p) (VSpace p n)) : ℕ :=
  Module.finrank (ZMod p) (ortho V1)

/-- Chosen basis of `ortho V1` indexed by `Fin (orthoDim V1)`. -/
noncomputable def orthoBasis {p n : ℕ} [Fact p.Prime]
    (V1 : Submodule (ZMod p) (VSpace p n)) :
    Module.Basis (Fin (orthoDim V1)) (ZMod p) (ortho V1) :=
  Module.finBasis (ZMod p) (ortho V1)

/-- Coordinate encoding of the restriction of `M : MatSpace p n` to `ortho V1 x ortho V1`
    as a vector in `VSpace p (q * q)`. -/
noncomputable def matToVec {p n : ℕ} [Fact p.Prime]
    (V1 : Submodule (ZMod p) (VSpace p n)) :
    MatSpace p n →ₗ[ZMod p] VSpace p (orthoDim V1 * orthoDim V1) where
  toFun M idx :=
    let ij := finProdFinEquiv.symm idx
    dotV (M (orthoBasis V1 ij.1 : VSpace p n)) (orthoBasis V1 ij.2 : VSpace p n)
  map_add' M₁ M₂ := by
    funext idx
    simp only [LinearMap.add_apply,Pi.add_apply,dotV_add_left]
  map_smul' c M := by
    funext idx
    simp only [LinearMap.smul_apply,Pi.smul_apply, RingHom.id_apply,dotV_smul_left,smul_eq_mul]

/-- `matToVec V1 M = 0` iff `M in inS V1 V1`. -/
lemma matToVec_eq_zero_iff_inS {p n : ℕ} [Fact p.Prime]
    (V1 : Submodule (ZMod p) (VSpace p n)) (M : MatSpace p n) :
    matToVec V1 M = 0 ↔ inS V1 V1 M := by
  constructor
  · intro h0 x y hy hx
    let L := (orthoRestrictLinear (ortho V1)).comp (M.comp (ortho V1).subtype)
    have hh : L = 0 := by
      apply (orthoBasis V1).ext
      intro i
      apply (orthoBasis V1).ext
      intro j
      have hc := congrFun h0 (finProdFinEquiv (i,j))
      simp only [matToVec,LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, Pi.zero_apply] at hc
      rw [dotV_comm] at hc
      exact hc
    have he := LinearMap.congr_fun (LinearMap.congr_fun hh ⟨x,hx⟩) ⟨y,hy⟩
    rw [dotV_comm]
    exact he

  · intro hinS
    funext idx
    let ij := finProdFinEquiv.symm idx
    exact hinS (orthoBasis V1 ij.1 : VSpace p n) (orthoBasis V1 ij.2 : VSpace p n)
      (orthoBasis V1 ij.2).property (orthoBasis V1 ij.1).property

private lemma mat_section {p n : ℕ} [Fact p.Prime]
    (V1 : Submodule (ZMod p) (VSpace p n)) :
    ∃ g : VSpace p (orthoDim V1 * orthoDim V1) →ₗ[ZMod p] MatSpace p n,
      (matToVec V1).comp g = LinearMap.id := by
  apply LinearMap.exists_rightInverse_of_surjective
  apply LinearMap.range_eq_top.mpr
  intro v
  let b := orthoBasis V1
  let row : Fin (orthoDim V1) → Module.Dual (ZMod p) (ortho V1) :=
    fun i => b.constr (ZMod p) (fun j => v (finProdFinEquiv (i,j)))
  have hr (i : Fin (orthoDim V1)) : ∃ x : VSpace p n, ∀ j,
      dotV (b j : VSpace p n) x = v (finProdFinEquiv (i,j)) := by
    obtain ⟨φ,hφ⟩ := (row i).exists_extend
    refine ⟨(dotDualEquiv p n).symm φ,fun j => ?_⟩
    rw [dotV_dotDualEquiv_symm]
    exact (LinearMap.congr_fun hφ (b j)).trans (b.constr_basis (ZMod p) _ j)
  choose x hx using hr
  obtain ⟨M,hM⟩ := (b.constr (ZMod p) x).exists_extend
  refine ⟨M,?_⟩
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := orthoDim V1) (n := orthoDim V1)).surjective k
  have hi : M (b i) = x i := (LinearMap.congr_fun hM (b i)).trans (b.constr_basis (ZMod p) x i)
  simp only [matToVec,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]
  change dotV (M (b i)) (b j) = _
  rw [hi,dotV_comm,hx]

/-- Linear right-inverse `liftVec V1 : VSpace p (q * q) ->ₗ MatSpace p n`
    satisfying `matToVec V1 (liftVec V1 v) = v` for all `v`. -/
noncomputable def liftVec {p n : ℕ} [Fact p.Prime]
    (V1 : Submodule (ZMod p) (VSpace p n)) :
    VSpace p (orthoDim V1 * orthoDim V1) →ₗ[ZMod p] MatSpace p n := by
  exact (mat_section V1).choose

lemma matToVec_liftVec {p n : ℕ} [Fact p.Prime]
    (V1 : Submodule (ZMod p) (VSpace p n))
    (v : VSpace p (orthoDim V1 * orthoDim V1)) :
    matToVec V1 (liftVec V1 v) = v := by
  exact LinearMap.congr_fun (mat_section V1).choose_spec v

/-- Cauchy-Schwarz extraction of exact additive quadruples from a dense set of exact triangles.
    If `Phi : VSpace p n -> VSpace p m` is odd (`Phi (-h) = -Phi h`) and satisfies
    `Phi x + Phi y + Phi (-x - y) = 0` on `Omega subseteq V x V` with `|Omega| >= zeta * N^2`,
    then `exactQuadDensity Phi >= zeta^2`. -/
lemma exactQuadDensity_ge_sq_of_triangles {p n m : ℕ} [Fact p.Prime]
    (Φ : VSpace p n → VSpace p m)
    (hodd : ∀ h, Φ (-h) = -Φ h)
    (Ω : Finset (VSpace p n × VSpace p n))
    (hTri : ∀ x y, (x, y) ∈ Ω → Φ x + Φ y + Φ (-x - y) = 0)
    {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hΩ : ((p : ℝ) ^ n) ^ 2 * ζ ≤ (Ω.card : ℝ)) :
    ζ ^ 2 ≤ exactQuadDensity Finset.univ Φ := by
  let N : ℝ := (p : ℝ) ^ n
  have hNpos : 0 < N := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  let F : VSpace p n → Finset (VSpace p n) :=
    fun s => Finset.univ.filter fun x => (x, s - x) ∈ Ω
  have hsumF : ∑ s : VSpace p n, ((F s).card : ℝ) = (Ω.card : ℝ) := by
    have hnat : ∑ s : VSpace p n, (F s).card = Ω.card := by
      calc
        ∑ s : VSpace p n, (F s).card
            = (Finset.univ.sigma F).card := (Finset.card_sigma Finset.univ F).symm
        _ = Ω.card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_
          · intro ⟨s, x⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_univ, true_and, F, Finset.mem_filter] at hp
            exact hp
          · intro ⟨s1, x1⟩ _ ⟨s2, x2⟩ _ h
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨rfl, hs⟩
            have hs' : s1 = s2 := by
              calc
                s1 = (s1 - x1) + x1 := (sub_add_cancel s1 x1).symm
                _ = (s2 - x1) + x1 := by rw [hs]
                _ = s2 := sub_add_cancel s2 x1
            subst hs'
            rfl
          · intro ⟨x, y⟩ hxy
            refine ⟨⟨x + y, x⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, F, Finset.mem_filter]
              simpa [add_sub_cancel_left] using hxy
            · simp [add_sub_cancel_left]
    exact_mod_cast hnat
  have hquad_add : ∀ s x : VSpace p n, x ∈ F s → Φ x + Φ (s - x) = Φ s := by
    intro s x hx
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have ht := hTri x (s - x) hx
    have hneg : -x - (s - x) = -s := by abel
    rw [hneg, hodd s] at ht
    calc
      Φ x + Φ (s - x) = (Φ x + Φ (s - x) + -Φ s) + Φ s := by abel
      _ = 0 + Φ s := by rw [ht]
      _ = Φ s := zero_add _
  let goodQuads : Finset (VSpace p n × VSpace p n × VSpace p n) :=
    Finset.univ.filter fun t =>
      Φ t.1 + Φ (t.1 + t.2.1 + t.2.2) = Φ (t.1 + t.2.1) + Φ (t.1 + t.2.2)

  have hcard_quad : ∑ s : VSpace p n, ((F s).card : ℝ) ^ 2 ≤ (goodQuads.card : ℝ) := by
    have hnat : ∑ s : VSpace p n, (F s).card ^ 2 ≤ goodQuads.card := by
      have hsig : ∑ s : VSpace p n, (F s).card ^ 2 =
          (Finset.univ.sigma fun s => (F s) ×ˢ (F s)).card := by
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.card_product, sq]
      rw [hsig]
      refine Finset.card_le_card_of_injOn
        (fun p => (p.2.1, p.2.2 - p.2.1, p.1 - p.2.2 - p.2.1)) ?_ ?_
      · intro ⟨s, ⟨x1, x2⟩⟩ hp
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product] at hp
        simp only [Finset.mem_coe, goodQuads, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := hquad_add s x1 hp.1
        have h2 := hquad_add s x2 hp.2
        have ha : x1 + (x2 - x1) = x2 := by abel
        have hb : x1 + (s - x2 - x1) = s - x2 := by abel
        have hc : x2 + (s - x2 - x1) = s - x1 := by abel
        rw [ha,hb,hc,h1,h2]
      · intro ⟨s1, ⟨x1, x2⟩⟩ _ ⟨s2, ⟨y1, y2⟩⟩ _ h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, h2, hs⟩
        rw [sub_left_inj] at h2
        subst y2
        rw [sub_left_inj, sub_left_inj] at hs
        subst s2
        rfl

    exact_mod_cast hnat
  have hCS : (∑ s : VSpace p n, ((F s).card : ℝ)) ^ 2 ≤
      N * ∑ s : VSpace p n, ((F s).card : ℝ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (VSpace p n)))
      (f := fun s => ((F s).card : ℝ))
    have hcardV : ((Finset.univ : Finset (VSpace p n)).card : ℝ) = N := by
      simp [N, VSpace, ZMod.card]
    simpa [hcardV] using h
  have h1 : (N ^ 2 * ζ) ^ 2 ≤ N * (goodQuads.card : ℝ) := by
    calc
      (N ^ 2 * ζ) ^ 2 ≤ (Ω.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hΩ 2
      _ = (∑ s : VSpace p n, ((F s).card : ℝ)) ^ 2 := by rw [hsumF]
      _ ≤ N * ∑ s : VSpace p n, ((F s).card : ℝ) ^ 2 := hCS
      _ ≤ N * (goodQuads.card : ℝ) := mul_le_mul_of_nonneg_left hcard_quad (le_of_lt hNpos)
  have h2 : N ^ 3 * ζ ^ 2 ≤ (goodQuads.card : ℝ) := by
    apply (mul_le_mul_iff_right₀ hNpos).mp
    linarith only [h1]
  have hdef : exactQuadDensity Finset.univ Φ = (goodQuads.card : ℝ) / N ^ 3 := by
    rw [exactQuadDensity,exactQuadCount_eq]
    simp only [Finset.mem_univ,true_and,goodQuads,N]

  rw [hdef, le_div_iff₀ (pow_pos hNpos 3)]
  linarith

/-! ## Section 6: Symmetrization and Top-Level `matrix_exact_theorem` -/

set_option maxHeartbeats 1000000 in
/-- Full-dimension matrix exactness theorem (Sections 2B.5 and 2B.6):
    Combines `ExactTriangleScheduleHyp` (162-step sequential nesting fold),
    projection to `VSpace p (q * q)`, Cauchy-Schwarz to exact additive quadruples,
    `QuadLift.quad_lift_linearize`, lifting back to `MatSpace p n`, and symmetrization
    via `QuadLift.symmetrizeLinear`. -/
theorem matrix_exact_theorem {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {A c R : ℝ} (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hR : 1 ≤ R)
    (hQuad : HQuadHyp p A c)
    (hFold : ExactTriangleScheduleHyp p)
    (data : TripleExactData p n R)
    (hM0_symm : ∀ h x y, dotV (data.M0 h x) y = dotV (data.M0 h y) x) :
    ∃ (S : MatSpace p n) (T : VSpace p n →ₗ[ZMod p] MatSpace p n)
      (H_lin : Finset (VSpace p n)),
      (∀ h x y, dotV ((S + T h) x) y = dotV ((S + T h) y) x) ∧
      ((p : ℝ) ^ n) * (c ^ 2 * ((p : ℝ) ^ (-2 * Dstar R)) ^ (2 * A)) ≤ (H_lin.card : ℝ) ∧
      (∀ h ∈ H_lin,
        Module.finrank (ZMod p) (LinearMap.range (data.M0 h - (S + T h))) ≤
          2 * Nat.floor (Dstar R)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hD0 : 0 ≤ Dstar R := Dstar_nonneg (by linarith)
  obtain ⟨foldOut⟩ := hFold hR data
  let V1 := foldOut.V1
  let q := orthoDim V1
  let Φ : VSpace p n → VSpace p (q * q) := fun h => matToVec V1 (data.M0 h)
  have hΦ_odd : ∀ h, Φ (-h) = -Φ h := by
    intro h
    simp [Φ, data.M0_odd h]
  have hΦ_tri : ∀ x y, (x, y) ∈ foldOut.Ω_final → Φ x + Φ y + Φ (-x - y) = 0 := by
    intro x y hxy
    have hinS := foldOut.triangle_exact x y hxy
    have h0 := (matToVec_eq_zero_iff_inS V1 (data.M0 x + data.M0 y + data.M0 (-x - y))).mpr hinS
    simpa [Φ, map_add] using h0
  let ζ : ℝ := (p : ℝ) ^ (-Dstar R)
  have hζ_pos : 0 < ζ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp_pos) _
  have hquad : ζ ^ 2 ≤ exactQuadDensity Finset.univ Φ :=
    exactQuadDensity_ge_sq_of_triangles Φ hΦ_odd foldOut.Ω_final hΦ_tri
      (le_of_lt hζ_pos) foldOut.Ω_card
  have hζsq_eq : ζ ^ 2 = (p : ℝ) ^ (-2 * Dstar R) := by
    unfold ζ
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    refine congrArg (fun t : ℝ => (p : ℝ) ^ t) ?_
    ring
  rw [hζsq_eq] at hquad
  have hζ2_pos : 0 < (p : ℝ) ^ (-2 * Dstar R) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp_pos) _
  have hζ2_le1 : (p : ℝ) ^ (-2 * Dstar R) ≤ 1 := by
    calc
      (p : ℝ) ^ (-2 * Dstar R) ≤ (p : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (Nat.one_le_of_lt (Fact.out : p.Prime).one_lt)) (by linarith)
      _ = 1 := Real.rpow_zero _
  obtain ⟨Tq, Sq, hcount⟩ :=
    quad_lift_linearize hA hc0 hc1 hQuad Finset.univ Φ hζ2_pos hζ2_le1 hquad
  let H_lin := Finset.univ.filter (fun h => Φ h = Sq + Tq h)
  have hD : 1 ≤ Dstar R := by
    unfold Dstar
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ one_le_C1)) hR
  let t := (p : ℝ) ^ (-2 * Dstar R)
  have ht : t ^ (4 : ℕ) ≤ (64 : ℝ)⁻¹ := by
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hp
    have hsmall : t ≤ (5 : ℝ)⁻¹ := by
      calc
        t ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ _ := by rw [Real.rpow_neg_one]; simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hp5
    exact (pow_le_pow_left₀ hζ2_pos.le hsmall 4).trans (by norm_num)
  have hcost : t ^ A ≤ (64 : ℝ) ^ (-(A / 4)) := by
    have he := Real.rpow_le_rpow (pow_nonneg hζ2_pos.le 4) ht (show 0 ≤ A / 4 by linarith)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hζ2_pos.le,
      show ((4 : ℕ) : ℝ) * (A / 4) = A by push_cast; ring,
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)] at he
    exact he
  have hHcard : (p : ℝ) ^ n * (c ^ 2 * t ^ (2 * A)) ≤ (H_lin.card : ℝ) := by
    apply le_trans _ hcount
    change _ ≤ c ^ 2 * (64 : ℝ) ^ (-(A / 4)) * t ^ A * (p : ℝ) ^ n
    rw [two_mul, Real.rpow_add hζ2_pos, mul_comm ((p : ℝ)^n), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcost (sq_nonneg c))
      (Real.rpow_nonneg hζ2_pos.le _)) (by positivity)

  let S0 : MatSpace p n := liftVec V1 Sq
  let T0 : VSpace p n →ₗ[ZMod p] MatSpace p n := (liftVec V1).comp Tq
  let sym : MatSpace p n →ₗ[ZMod p] MatSpace p n :=
    { toFun := symmetrizeLinear
      map_add' := by
        intro X Y
        apply LinearMap.ext; intro x; funext i
        simp [symmetrizeLinear,transposeLinear,dotV_add_left]
        ring
      map_smul' := by
        intro a X
        apply LinearMap.ext; intro x; funext i
        simp [symmetrizeLinear,transposeLinear,dotV_smul_left]
        ring }
  let S := sym S0
  let T := sym.comp T0
  have hs (h : VSpace p n) : S + T h = sym (S0 + T0 h) := (map_add sym _ _).symm
  refine ⟨S, T, H_lin, ?_, hHcard, ?_⟩
  · intro h x y
    rw [hs]
    exact symmetrizeLinear_symm _ x y

  · intro h hh
    have hmatch : Φ h = Sq + Tq h := (Finset.mem_filter.mp hh).2
    have hmat0 : matToVec V1 (data.M0 h - (S0 + T0 h)) = 0 := by
      rw [map_sub, map_add]
      change Φ h - (matToVec V1 (liftVec V1 Sq) + matToVec V1 (liftVec V1 (Tq h))) = 0
      rw [matToVec_liftVec, matToVec_liftVec, hmatch, sub_self]
    have hinS0 : inS V1 V1 (data.M0 h - (S0 + T0 h)) :=
      (matToVec_eq_zero_iff_inS V1 _).mp hmat0
    have htr_inS : inS V1 V1 (transposeLinear (data.M0 h - (S0 + T0 h))) :=
      inS_transpose hinS0
    have hsym_inS : inS V1 V1 (sym (data.M0 h - (S0 + T0 h))) := by
      intro x y hy hx
      change dotV (symmetrizeLinear _ x) y = 0
      rw [symmetrizeLinear,LinearMap.smul_apply,LinearMap.add_apply,dotV_smul_left,dotV_add_left,
        hinS0 x y hy hx,htr_inS x y hy hx,add_zero,mul_zero]
    have hself : sym (data.M0 h) = data.M0 h := by
      have htr : transposeLinear (data.M0 h) = data.M0 h := by
        apply LinearMap.ext; intro x; funext i
        simpa [transposeLinear,dotV,Pi.single_apply,mul_ite] using hM0_symm h (Pi.single i 1) x
      have h2 : (2 : ZMod p) ≠ 0 := by
        rw [ne_eq, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
      change symmetrizeLinear _ = _
      rw [symmetrizeLinear,htr,← two_smul (ZMod p),inv_smul_smul₀ h2]
    rw [map_sub,hself,← hs] at hsym_inS

    have hrank_sym := finrank_range_le_of_inS hsym_inS

    have hV1 := foldOut.V1_dim
    rw [two_mul]
    exact hrank_sym.trans (Nat.add_le_add hV1 hV1)

end

end Conjectures.BenGreen.U4Transfer.MatrixExact
