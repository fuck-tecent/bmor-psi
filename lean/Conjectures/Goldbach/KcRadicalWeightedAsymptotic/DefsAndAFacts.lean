import Mathlib
import Conjectures.Goldbach.KcRadicalWeightedAsymptotic.LocalSieveHelpers
import Conjectures.Goldbach.KcTargetThm12Existence.FixedKRectangularDefs

namespace KcRadWAsym

open Finset Filter
open scoped BigOperators Classical

noncomputable section

/-- Polylogarithmic scale `7 ^ (j - 1) * B * log (log N)` for `j ≥ 1`. -/
def polyLam (B : ℝ) (N j : ℕ) : ℝ :=
  (7 : ℝ) ^ (((j - 1 : ℕ) : ℝ)) * B * Real.log (Real.log (N : ℝ))

/-- The `i`-th marking prime band with polylogarithmic scale `B`. -/
def PsetB (B : ℝ) (N k : ℕ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
    Real.exp (polyLam B N ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
    (ℓ : ℝ) ≤ Real.exp (2 * polyLam B N ((i : ℕ) + 1)))

/-- Membership predicate for the polylogarithmic multiplier set. -/
def inAB (B : ℝ) (N k a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ PsetB B N k i)).card = 1)

/-- The polylogarithmic multiplier set `A_N`. -/
def AsetB (B : ℝ) (N k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (inAB B N k)

/-- The normalization `V` of the polylogarithmic multiplier set. -/
def VnB (B : ℝ) (N k : ℕ) : ℝ :=
  ∏ i : Fin k, ∑ ℓ ∈ PsetB B N k i, (1 : ℝ) / (ℓ : ℝ)

/-- The divisor-averaged weight `G`. -/
def GfB (B : ℝ) (N k : ℕ) (c : ℕ → ℂ) (u : ℕ) : ℂ :=
  (1 / ((VnB B N k : ℝ) : ℂ)) *
    ∑ a ∈ (Finset.Icc 1 N).filter (fun a => inAB B N k a ∧ a ∣ u), c (u / a)

/-- The middle-range restricted divisor weight. -/
def FcB (B η : ℝ) (N k : ℕ) (c : ℕ → ℂ) (v : ℕ) : ℂ :=
  if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N then
    GfB B N k c (N - v)
  else 0

/-- Full weighted count over the multiplier set. -/
def TfullB (B : ℝ) (N k : ℕ) : ℝ :=
  ∑ a ∈ AsetB B N k,
    ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)

/-- Middle-range weighted count. -/
def TmidB (B η : ℝ) (N k : ℕ) : ℝ :=
  ∑ a ∈ AsetB B N k,
    ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧
      KcSieveInterior.u0 η N ≤ p ∧ p ≤ KcSieveInterior.v0 η N ∧
      a ∣ (N - p) ∧ ((N - p) / a).Prime),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)

/-- Edge weighted count. -/
def TedgeB (B η : ℝ) (N k : ℕ) : ℝ :=
  ∑ a ∈ AsetB B N k,
    ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧
      (p < KcSieveInterior.u0 η N ∨ KcSieveInterior.v0 η N < p) ∧
      a ∣ (N - p) ∧ ((N - p) / a).Prime),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)

/-- Frozen prime band from the target statement. -/
def Pfrozen (N : ℕ) (B : ℝ) (i : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌈(Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ (i : ℝ) * B)⌉₊).filter (fun p =>
    Nat.Prime p ∧ (Real.log (N : ℝ)) ^ ((7 : ℝ) ^ (i : ℝ) * B) < (p : ℝ) ∧
      (p : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ (i : ℝ) * B) ∧ ¬ p ∣ N)

/-- Frozen multiplier set from the target statement. -/
def Afrozen (k : ℕ) (B : ℝ) (N : ℕ) : Finset ℕ :=
  (Fintype.piFinset (fun i : Fin k => Pfrozen N B i.val)).image (fun f => ∏ i : Fin k, f i)

/-- Frozen weighted prime-pair count for a single multiplier `a`. -/
def Wfrozen (N a : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 N, if a * q ≤ N ∧ Nat.Prime q ∧ Nat.Prime (N - a * q) then
    Real.log ((N - a * q : ℕ) : ℝ) * Real.log (q : ℝ) else 0

/-- Good structural properties of `AsetB B N k` for large even `N`. -/
structure ABGood (ζ B : ℝ) (N k : ℕ) : Prop where
  cop : ∀ a ∈ AsetB B N k, Nat.Coprime a N
  small : ∀ a ∈ AsetB B N k, (a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100)
  pf_lo : ∀ a ∈ AsetB B N k, ∀ p ∈ a.primeFactors, (Real.log (N : ℝ)) ^ B < (p : ℝ)
  pf_hi : ∀ a ∈ AsetB B N k, ∀ p ∈ a.primeFactors, (p : ℝ) ≤ KcSieveInterior.zz ζ N
  card_le : ((AsetB B N k).card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100)
  prod_formula : ∀ f : ℕ → ℝ,
    ∑ a ∈ AsetB B N k, ∏ p ∈ a.primeFactors, f p =
      ∏ i : Fin k, ∑ ℓ ∈ PsetB B N k i, f ℓ
  sum_inv : ∑ a ∈ AsetB B N k, (1 : ℝ) / (a : ℝ) = VnB B N k
  V_lo : (1 / 2 : ℝ) ^ k ≤ VnB B N k
  V_hi : VnB B N k ≤ 1

/-! ### Basic scale identities -/

theorem polyLam_eq (B : ℝ) (N j : ℕ) :
    polyLam B N j = (7 : ℝ) ^ (j - 1) * B * Real.log (Real.log (N : ℝ)) := by
  unfold polyLam
  rw [Real.rpow_natCast]

theorem polyLam_one (B : ℝ) (N : ℕ) :
    polyLam B N 1 = B * Real.log (Real.log (N : ℝ)) := by
  rw [polyLam_eq]
  simp

theorem polyLam_succ (B : ℝ) (N j : ℕ) (hj : 1 ≤ j) :
    polyLam B N (j + 1) = 7 * polyLam B N j := by
  rw [polyLam_eq, polyLam_eq]
  have h1 : j + 1 - 1 = (j - 1) + 1 := by omega
  rw [h1, pow_succ]
  ring

theorem polyLam_pos (B : ℝ) (hB : 0 < B) (N j : ℕ) (hL : 1 < Real.log (N : ℝ)) :
    0 < polyLam B N j := by
  rw [polyLam_eq]
  have hll : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hL
  positivity

theorem polyLam_mono (B : ℝ) (hB : 0 < B) (N : ℕ) (hL : 1 < Real.log (N : ℝ))
    {i j : ℕ} (hij : i ≤ j) : polyLam B N i ≤ polyLam B N j := by
  rw [polyLam_eq, polyLam_eq]
  have h1 : (7 : ℝ) ^ (i - 1) ≤ (7 : ℝ) ^ (j - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : 0 < B * Real.log (Real.log (N : ℝ)) := mul_pos hB (Real.log_pos hL)
  nlinarith

theorem exp_polyLam_eq (B : ℝ) (N i : ℕ) (hL : 0 < Real.log (N : ℝ)) :
    Real.exp (polyLam B N (i + 1)) = (Real.log (N : ℝ)) ^ ((7 : ℝ) ^ (i : ℝ) * B) := by
  unfold polyLam
  have h1 : i + 1 - 1 = i := by omega
  rw [h1, Real.rpow_def_of_pos hL]
  congr 1
  ring

theorem exp_two_polyLam_eq (B : ℝ) (N i : ℕ) (hL : 0 < Real.log (N : ℝ)) :
    Real.exp (2 * polyLam B N (i + 1)) = (Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ (i : ℝ) * B) := by
  unfold polyLam
  have h1 : i + 1 - 1 = i := by omega
  rw [h1, Real.rpow_def_of_pos hL]
  congr 1
  ring

/-! ### Compatibility with `KcThm26` -/

theorem PsetB_eq_markSet (B : ℝ) (N k : ℕ) (i : Fin k) :
    PsetB B N k i = KcThm26.markSet N k (polyLam B N) i := by
  ext p
  simp only [PsetB, KcThm26.markSet, Finset.mem_filter]

theorem inAB_iff_InA (B : ℝ) (N k a : ℕ) :
    inAB B N k a ↔ KcThm26.InA N k (polyLam B N) a := by
  simp only [inAB, KcThm26.InA, PsetB_eq_markSet]

theorem VnB_eq_Vmass (B : ℝ) (N k : ℕ) :
    VnB B N k = KcThm26.Vmass N k (polyLam B N) := by
  simp only [VnB, KcThm26.Vmass, PsetB_eq_markSet]

theorem GfB_eq_fixedKDivisorWeight (B : ℝ) (N k : ℕ) (c : ℕ → ℂ) (u : ℕ) :
    GfB B N k c u = KcThm26.MinRed.fixedKDivisorWeight N k (polyLam B N) c u := by
  unfold GfB KcThm26.MinRed.fixedKDivisorWeight
  rw [VnB_eq_Vmass]
  congr 1

theorem GfB_eq_sum_AsetB (B : ℝ) (N k : ℕ) (c : ℕ → ℂ) (u : ℕ) :
    GfB B N k c u =
      (1 / ((VnB B N k : ℝ) : ℂ)) * ∑ a ∈ (AsetB B N k).filter (fun a => a ∣ u), c (u / a) := by
  unfold GfB AsetB
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [Finset.mem_filter]
  tauto

/-! ### Basic membership facts -/

theorem AsetB_pos {B : ℝ} {N k a : ℕ} (ha : a ∈ AsetB B N k) : 1 ≤ a :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1

theorem AsetB_le {B : ℝ} {N k a : ℕ} (ha : a ∈ AsetB B N k) : a ≤ N :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2

theorem AsetB_squarefree {B : ℝ} {N k a : ℕ} (ha : a ∈ AsetB B N k) : Squarefree a :=
  (Finset.mem_filter.mp ha).2.1

theorem AsetB_card_pf {B : ℝ} {N k a : ℕ} (ha : a ∈ AsetB B N k) : a.primeFactors.card = k :=
  (Finset.mem_filter.mp ha).2.2.1

theorem PsetB_disjoint (B : ℝ) (hB : 0 < B) (N k : ℕ) (hL : 1 < Real.log (N : ℝ)) :
    ∀ i j : Fin k, i ≠ j → Disjoint (PsetB B N k i) (PsetB B N k j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have h1 := (Finset.mem_filter.mp hpi).2
  have h2 := (Finset.mem_filter.mp hpj).2
  have hlt_or : (i : ℕ) < (j : ℕ) ∨ (j : ℕ) < (i : ℕ) :=
    lt_or_gt_of_ne (fun h => hij (Fin.ext h))
  have step : ∀ a b : ℕ, a < b → 2 * polyLam B N (a + 1) ≤ polyLam B N (b + 1) := by
    intro a b hab
    have hpos := polyLam_pos B hB N (a + 1) hL
    have hs := polyLam_succ B N (a + 1) (by omega)
    have hm := polyLam_mono B hB N hL (show a + 1 + 1 ≤ b + 1 by omega)
    linarith
  rcases hlt_or with h | h
  · have hle : Real.exp (2 * polyLam B N ((i : ℕ) + 1)) ≤ Real.exp (polyLam B N ((j : ℕ) + 1)) :=
      Real.exp_le_exp.mpr (step i j h)
    linarith [h1.2.2.2, h2.2.2.1]
  · have hle : Real.exp (2 * polyLam B N ((j : ℕ) + 1)) ≤ Real.exp (polyLam B N ((i : ℕ) + 1)) :=
      Real.exp_le_exp.mpr (step j i h)
    linarith [h2.2.2.2, h1.2.2.1]

theorem PsetB_bounds {B : ℝ} (hB : 0 < B) {N k : ℕ} (hL : 1 < Real.log (N : ℝ))
    {i : Fin k} {ℓ : ℕ} (hℓ : ℓ ∈ PsetB B N k i) :
    ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ (Real.log (N : ℝ)) ^ B < (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ Real.exp (2 * polyLam B N k) := by
  obtain ⟨_, hp, hnd, hlo, hhi⟩ := Finset.mem_filter.mp hℓ
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have h1 : polyLam B N 1 ≤ polyLam B N ((i : ℕ) + 1) :=
    polyLam_mono B hB N hL (by omega)
  have h2 : polyLam B N ((i : ℕ) + 1) ≤ polyLam B N k :=
    polyLam_mono B hB N hL i.isLt
  have hexp1 : (Real.log (N : ℝ)) ^ B = Real.exp (polyLam B N 1) := by
    rw [polyLam_one, Real.rpow_def_of_pos hL0]
    ring_nf
  refine ⟨hp, hnd, ?_, ?_⟩
  · rw [hexp1]
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr h1) hlo
  · exact hhi.trans (Real.exp_le_exp.mpr (by linarith))

theorem AsetB_primeFactor_mem {B : ℝ} {N k : ℕ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (PsetB B N k i) (PsetB B N k j))
    {a : ℕ} (ha : a ∈ AsetB B N k) {p : ℕ} (hp : p ∈ a.primeFactors) :
    ∃ i : Fin k, p ∈ PsetB B N k i := by
  obtain ⟨_, _, hcard, hone⟩ := Finset.mem_filter.mp ha
  let S : Finset ℕ := Finset.univ.biUnion (fun i : Fin k => a.primeFactors.filter (fun ℓ => ℓ ∈ PsetB B N k i))
  have hsub : S ⊆ a.primeFactors := by
    intro q hq
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hi).1
  have hpw : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i => a.primeFactors.filter (fun ℓ => ℓ ∈ PsetB B N k i)) := by
    intro i _ j _ hij
    exact Finset.disjoint_filter.mpr
      (fun _ _ hqi hqj => Finset.disjoint_left.mp (hdisj i j hij) hqi hqj)
  have hScard : S.card = k := by
    rw [Finset.card_biUnion hpw]
    simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have heq : S = a.primeFactors := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← heq] at hp
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

theorem AsetB_cast_eq_prod {a : ℕ} (hsq : Squarefree a) :
    (a : ℝ) = ∏ p ∈ a.primeFactors, (p : ℝ) := by
  have h1 : ∏ p ∈ a.primeFactors, p = a := Nat.prod_primeFactors_of_squarefree hsq
  calc (a : ℝ) = ((∏ p ∈ a.primeFactors, p : ℕ) : ℝ) := by rw [h1]
    _ = ∏ p ∈ a.primeFactors, (p : ℝ) := by push_cast; rfl

theorem AsetB_small {B : ℝ} (hB : 0 < B) {N k : ℕ} (hL : 1 < Real.log (N : ℝ))
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (PsetB B N k i) (PsetB B N k j))
    {a : ℕ} (ha : a ∈ AsetB B N k) :
    (a : ℝ) ≤ Real.exp (2 * polyLam B N k) ^ k := by
  rw [AsetB_cast_eq_prod (AsetB_squarefree ha)]
  calc ∏ p ∈ a.primeFactors, (p : ℝ)
      ≤ ∏ _p ∈ a.primeFactors, Real.exp (2 * polyLam B N k) := by
        refine Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) (fun p hp => ?_)
        obtain ⟨i, hi⟩ := AsetB_primeFactor_mem hdisj ha hp
        exact (PsetB_bounds hB hL hi).2.2.2
    _ = Real.exp (2 * polyLam B N k) ^ k := by
        rw [Finset.prod_const, AsetB_card_pf ha]

theorem AsetB_card_le_of_nonneg {B : ℝ} {N k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a ∈ AsetB B N k, (a : ℝ) ≤ M) :
    ((AsetB B N k).card : ℝ) ≤ M := by
  have hsub : AsetB B N k ⊆ Finset.Icc 1 (Nat.floor M) := by
    intro a ha
    exact Finset.mem_Icc.mpr ⟨AsetB_pos ha, Nat.le_floor (h a ha)⟩
  have hc1 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc1
  have hc : (AsetB B N k).card ≤ Nat.floor M := by omega
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hM)

/-! ### Product formula and equivalence with frozen definitions -/

theorem AsetB_prod_formula {B : ℝ} (hB : 0 < B) {N k : ℕ} (hL : 1 < Real.log (N : ℝ))
    (hbound : Real.exp (2 * polyLam B N k) ^ k ≤ (N : ℝ)) (f : ℕ → ℝ) :
    ∑ a ∈ AsetB B N k, ∏ p ∈ a.primeFactors, f p =
      ∏ i : Fin k, ∑ ℓ ∈ PsetB B N k i, f ℓ := by
  have hdisj := PsetB_disjoint B hB N k hL
  have hP : ∀ i : Fin k, ∀ p ∈ PsetB B N k i, p.Prime :=
    fun i p hp => (PsetB_bounds hB hL hp).1
  have hfb : ∀ g ∈ Fintype.piFinset (PsetB B N k), ∏ i, g i ≤ N := by
    intro g hg
    have hg' := Fintype.mem_piFinset.mp hg
    have hreal : ((∏ i : Fin k, g i : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      calc ∏ i : Fin k, (g i : ℝ)
          ≤ ∏ _i : Fin k, Real.exp (2 * polyLam B N k) :=
            Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
              (fun i _ => (PsetB_bounds hB hL (hg' i)).2.2.2)
        _ = Real.exp (2 * polyLam B N k) ^ k := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (N : ℝ) := hbound
    exact_mod_cast hreal
  have hcomb := KcRadWAsym.Loc.kc_comb k N (PsetB B N k) hP hdisj hfb
    (fun a => ∏ p ∈ a.primeFactors, f p)
  have hAeq : AsetB B N k = (Finset.Icc 1 N).filter (fun a : ℕ => Squarefree a ∧
      a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ PsetB B N k i)).card = 1)) := by
    ext a
    simp only [AsetB, inAB, Finset.mem_filter]
  rw [hAeq, hcomb, Finset.prod_univ_sum (PsetB B N k) (fun _ ℓ => f ℓ)]
  refine Finset.sum_congr rfl (fun g hg => ?_)
  have hg' := Fintype.mem_piFinset.mp hg
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hj : g i ∈ PsetB B N k j := by rw [hij]; exact hg' j
    exact Finset.disjoint_left.mp (hdisj i j hne) (hg' i) hj
  have h1 : ∏ i, g i = ∏ p ∈ Finset.univ.image g, p :=
    (Finset.prod_image (s := Finset.univ) (g := g) (f := fun p => p)
      (fun i _ j _ h => hinj h)).symm
  have h2 : (∏ i, g i).primeFactors = Finset.univ.image g := by
    rw [h1]
    apply Nat.primeFactors_prod
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hP i _ (hg' i)
  rw [h2, Finset.prod_image (s := Finset.univ) (g := g) (f := f) (fun i _ j _ h => hinj h)]

theorem AsetB_sum_inv {B : ℝ} (hB : 0 < B) {N k : ℕ} (hL : 1 < Real.log (N : ℝ))
    (hbound : Real.exp (2 * polyLam B N k) ^ k ≤ (N : ℝ)) :
    ∑ a ∈ AsetB B N k, (1 : ℝ) / (a : ℝ) = VnB B N k := by
  have h := AsetB_prod_formula hB hL hbound (fun p => (1 : ℝ) / (p : ℝ))
  unfold VnB
  rw [← h]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [AsetB_cast_eq_prod (AsetB_squarefree ha), Finset.prod_div_distrib, Finset.prod_const_one]

theorem Pfrozen_eq_PsetB {B : ℝ} (hB : 0 < B) {N k : ℕ} (hL : 1 < Real.log (N : ℝ))
    (hhi : Real.exp (2 * polyLam B N k) ≤ (N : ℝ)) (i : Fin k) :
    Pfrozen N B i.val = PsetB B N k i := by
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have h1 := exp_polyLam_eq B N i.val hL0
  have h2 := exp_two_polyLam_eq B N i.val hL0
  have hleN : Real.exp (2 * polyLam B N (i.val + 1)) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith [polyLam_mono B hB N hL i.isLt])).trans hhi
  ext p
  simp only [Pfrozen, PsetB, Finset.mem_filter, Finset.mem_Icc, ← h1, ← h2]
  constructor
  · rintro ⟨⟨hp1, _⟩, hpr, hlo, hup, hnd⟩
    have hpN : p ≤ N := by exact_mod_cast hup.trans hleN
    exact ⟨⟨hp1, hpN⟩, hpr, hnd, hlo, hup⟩
  · rintro ⟨⟨hp1, _⟩, hpr, hnd, hlo, hup⟩
    have hpC : p ≤ ⌈Real.exp (2 * polyLam B N (i.val + 1))⌉₊ := by
      exact_mod_cast hup.trans (Nat.le_ceil _)
    exact ⟨⟨hp1, hpC⟩, hpr, hlo, hup, hnd⟩

theorem AsetB_eq_Afrozen {B : ℝ} (hB : 0 < B) {N k : ℕ} (hk : 1 ≤ k) (hL : 1 < Real.log (N : ℝ))
    (hbound : Real.exp (2 * polyLam B N k) ^ k ≤ (N : ℝ)) :
    AsetB B N k = Afrozen k B N := by
  have hdisj := PsetB_disjoint B hB N k hL
  have hP : ∀ i : Fin k, ∀ p ∈ PsetB B N k i, p.Prime :=
    fun i p hp => (PsetB_bounds hB hL hp).1
  have he1 : (1 : ℝ) ≤ Real.exp (2 * polyLam B N k) :=
    Real.one_le_exp (by linarith [polyLam_pos B hB N k hL])
  have hhi1 : Real.exp (2 * polyLam B N k) ≤ (N : ℝ) := by
    calc Real.exp (2 * polyLam B N k) = Real.exp (2 * polyLam B N k) ^ 1 := (pow_one _).symm
      _ ≤ Real.exp (2 * polyLam B N k) ^ k := pow_le_pow_right₀ he1 hk
      _ ≤ (N : ℝ) := hbound
  have hPeq : (fun i : Fin k => Pfrozen N B i.val) = PsetB B N k :=
    funext (Pfrozen_eq_PsetB hB hL hhi1)
  unfold Afrozen
  rw [hPeq]
  ext a
  simp only [AsetB, inAB, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨_, hsq, hcard, hone⟩
    let g : Fin k → ℕ := fun i => ∑ p ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ PsetB B N k i), p
    have hgmem : ∀ i, g i ∈ a.primeFactors ∧ g i ∈ PsetB B N k i := by
      intro i
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hone i)
      have hxm : x ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ PsetB B N k i) := by rw [hx]; simp
      have hgx : g i = x := by simp only [g, hx, Finset.sum_singleton]
      rw [hgx]
      exact Finset.mem_filter.mp hxm
    have hginj : Function.Injective g := by
      intro i j hij
      by_contra hne
      have h1 := (hgmem i).2
      rw [hij] at h1
      exact Finset.disjoint_left.mp (hdisj i j hne) h1 (hgmem j).2
    have himg : Finset.univ.image g = a.primeFactors := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact (hgmem i).1
      · rw [Finset.card_image_of_injective _ hginj, hcard]; simp
    refine ⟨g, fun i => (hgmem i).2, ?_⟩
    rw [show ∏ i, g i = ∏ p ∈ Finset.univ.image g, p from
      (Finset.prod_image (f := fun p : ℕ => p) (s := Finset.univ) (fun _ _ _ _ h => hginj h)).symm,
      himg, Nat.prod_primeFactors_of_squarefree hsq]
  · rintro ⟨g, hg, rfl⟩
    have hinj : Function.Injective g := by
      intro i j hij
      by_contra hne
      have hj : g i ∈ PsetB B N k j := by rw [hij]; exact hg j
      exact Finset.disjoint_left.mp (hdisj i j hne) (hg i) hj
    have hprime : ∀ p ∈ Finset.univ.image g, p.Prime := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact hP i _ (hg i)
    have hprodeq : ∏ i, g i = ∏ p ∈ Finset.univ.image g, p :=
      (Finset.prod_image (f := fun p : ℕ => p) (s := Finset.univ) (fun _ _ _ _ h => hinj h)).symm
    have hpf : (∏ i, g i).primeFactors = Finset.univ.image g := by
      rw [hprodeq, Nat.primeFactors_prod hprime]
    have h1 : 1 ≤ ∏ i, g i := by
      rw [hprodeq]
      exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => (hprime p hp).ne_zero)
    have hN : ∏ i, g i ≤ N := by
      have hreal : ((∏ i : Fin k, g i : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast
        calc ∏ i : Fin k, (g i : ℝ)
            ≤ ∏ _i : Fin k, Real.exp (2 * polyLam B N k) :=
              Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
                (fun i _ => (PsetB_bounds hB hL (hg i)).2.2.2)
          _ = Real.exp (2 * polyLam B N k) ^ k := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ (N : ℝ) := hbound
      exact_mod_cast hreal
    refine ⟨⟨h1, hN⟩, by rw [hprodeq]; exact KcRadWAsym.Loc.kc_sqf_prod _ hprime, ?_, ?_⟩
    · rw [hpf, Finset.card_image_of_injective _ hinj]; simp
    · intro i
      have hfilt : (Finset.univ.image g).filter (fun ℓ => ℓ ∈ PsetB B N k i) = {g i} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, rfl⟩, hj⟩
          by_contra hne
          have hji : j ≠ i := fun h => hne (h ▸ rfl)
          exact Finset.disjoint_left.mp (hdisj j i hji) (hg j) hj
        · rintro rfl
          exact ⟨⟨i, rfl⟩, hg i⟩
      rw [hpf, hfilt]; simp

theorem Wfrozen_eq_inner (N a : ℕ) (ha : 1 ≤ a) :
    Wfrozen N a =
      ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
        Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) := by
  unfold Wfrozen
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun q => N - a * q) (fun p => (N - p) / a) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hqI, haq, hqp, hpp⟩ := Finset.mem_filter.mp hq
    have hq1 := (Finset.mem_Icc.mp hqI).1
    have hp1 : 1 ≤ N - a * q := hpp.one_le
    have hpN : N - a * q ≤ N := Nat.sub_le N (a * q)
    have hsub : N - (N - a * q) = a * q := Nat.sub_sub_self haq
    have hdiv : (N - (N - a * q)) / a = q := by rw [hsub, Nat.mul_div_cancel_left q ha]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, hpN⟩, hpp,
      by rw [hsub]; exact dvd_mul_right a q, by rw [hdiv]; exact hqp⟩
  · intro p hp
    obtain ⟨hpI, hpp, hdvd, hqp⟩ := Finset.mem_filter.mp hp
    have hpN := (Finset.mem_Icc.mp hpI).2
    have hq1 : 1 ≤ (N - p) / a := hqp.one_le
    have hqN : (N - p) / a ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hmul : a * ((N - p) / a) = N - p := Nat.mul_div_cancel' hdvd
    have hle : a * ((N - p) / a) ≤ N := by rw [hmul]; exact Nat.sub_le N p
    have hsub : N - a * ((N - p) / a) = p := by rw [hmul, Nat.sub_sub_self hpN]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqN⟩, hle, hqp, by rw [hsub]; exact hpp⟩
  · intro q hq
    obtain ⟨_, haq, _, _⟩ := Finset.mem_filter.mp hq
    rw [Nat.sub_sub_self haq, Nat.mul_div_cancel_left q ha]
  · intro p hp
    obtain ⟨hpI, _, hdvd, _⟩ := Finset.mem_filter.mp hp
    rw [Nat.mul_div_cancel' hdvd, Nat.sub_sub_self (Finset.mem_Icc.mp hpI).2]
  · intro q hq
    obtain ⟨_, haq, _, _⟩ := Finset.mem_filter.mp hq
    rw [Nat.sub_sub_self haq, Nat.mul_div_cancel_left q ha]

theorem TfullB_eq_frozen {B : ℝ} (hB : 0 < B) {N k : ℕ} (hk : 1 ≤ k) (hL : 1 < Real.log (N : ℝ))
    (hbound : Real.exp (2 * polyLam B N k) ^ k ≤ (N : ℝ)) :
    ∑ a ∈ Afrozen k B N, Wfrozen N a = TfullB B N k := by
  rw [← AsetB_eq_Afrozen hB hk hL hbound]
  unfold TfullB
  exact Finset.sum_congr rfl fun a ha => Wfrozen_eq_inner N a (AsetB_pos ha)

theorem TfullB_split (B η : ℝ) (N k : ℕ) :
    TfullB B N k = TmidB B η N k + TedgeB B η N k := by
  unfold TfullB TmidB TedgeB
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime))
    (fun p => KcSieveInterior.u0 η N ≤ p ∧ p ≤ KcSieveInterior.v0 η N)
    (fun p => Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ))
  rw [← hsplit]
  congr 1
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter]; tauto
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hI, hp, hd, hq⟩, hr⟩
      refine ⟨hI, hp, ?_, hd, hq⟩
      by_cases h1 : p < KcSieveInterior.u0 η N
      · exact Or.inl h1
      · exact Or.inr (by omega)
    · rintro ⟨hI, hp, hr, hd, hq⟩
      refine ⟨⟨hI, hp, hd, hq⟩, ?_⟩
      rintro ⟨h1, h2⟩
      rcases hr with h | h <;> omega

theorem TedgeB_nonneg (B η : ℝ) (N k : ℕ) : 0 ≤ TedgeB B η N k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

/-! ### Eventual asymptotic bounds for polylogarithmic scales -/

theorem eventually_log_log_le_rpow (K α : ℝ) (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      K * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ α := by
  have h1 := (isLittleO_log_rpow_atTop hα).bound (show (0 : ℝ) < 1 / (|K| + 1) by positivity)
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hL.eventually h1).and (hL.eventually (eventually_ge_atTop (1 : ℝ))))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hbound, hL1⟩ := hN₀ N hN
  have hnn : 0 ≤ Real.log (N : ℝ) ^ α := Real.rpow_nonneg (zero_le_one.trans hL1) α
  have hll_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hL1
  have hbd : Real.log (Real.log (N : ℝ)) ≤ (1 / (|K| + 1)) * Real.log (N : ℝ) ^ α := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg hll_nn] using hbound
  calc K * Real.log (Real.log (N : ℝ))
      ≤ |K| * Real.log (Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) hll_nn
    _ ≤ |K| * ((1 / (|K| + 1)) * Real.log (N : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_left hbd (abs_nonneg K)
    _ = (|K| / (|K| + 1)) * Real.log (N : ℝ) ^ α := by ring
    _ ≤ 1 * Real.log (N : ℝ) ^ α := by
        refine mul_le_mul_of_nonneg_right ?_ hnn
        rw [div_le_one (by positivity)]
        linarith
    _ = Real.log (N : ℝ) ^ α := one_mul _

theorem eventually_polyLam_scales (ζ B : ℝ) (hζ : 0 < ζ) (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      1 < Real.log (N : ℝ) ∧
      2 * polyLam B N k ≤ Real.log (N : ℝ) ^ ζ ∧
      2 * (k : ℝ) * polyLam B N k ≤ Real.log (N : ℝ) / 100 ∧
      2 * polyLam B N k ≤ Real.log (N : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := KcRadWAsym.Loc.aFacts_eventually_log_gt 1
  obtain ⟨N₂, hN₂⟩ := eventually_log_log_le_rpow (2 * (7 : ℝ) ^ (k - 1) * B) ζ hζ
  obtain ⟨N₃, hN₃⟩ := eventually_log_log_le_rpow (200 * (k : ℝ) * (7 : ℝ) ^ (k - 1) * B) 1 one_pos
  obtain ⟨N₄, hN₄⟩ := eventually_log_log_le_rpow (2 * (7 : ℝ) ^ (k - 1) * B) 1 one_pos
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun N hN => ?_⟩
  have h1 := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
  have h2 := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have h3 := hN₃ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have h4 := hN₄ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  rw [Real.rpow_one] at h3 h4
  rw [polyLam_eq]
  refine ⟨h1, ?_, ?_, ?_⟩ <;> linarith

theorem eventually_rpow_ge (B T : ℝ) (hB : 0 < B) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → T ≤ (Real.log (N : ℝ)) ^ B := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact eventually_atTop.mp (((tendsto_rpow_atTop hB).comp hL).eventually (eventually_ge_atTop T))

theorem eventually_log_div_rpow (B τ : ℝ) (hB : 2 ≤ B) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ B ≤ τ := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hB1 : 0 < B - 1 := by linarith
  have h1 := ((tendsto_rpow_atTop hB1).comp hL).eventually (eventually_ge_atTop (2 / τ))
  have h2 := hL.eventually (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h1.and h2)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hge, hL1⟩ := hN₀ N hN
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hLB : 0 < Real.log (N : ℝ) ^ B := Real.rpow_pos_of_pos hL0 B
  have hsplit : Real.log (N : ℝ) ^ B = Real.log (N : ℝ) * Real.log (N : ℝ) ^ (B - 1) := by
    nth_rw 2 [← Real.rpow_one (Real.log (N : ℝ))]
    rw [← Real.rpow_add hL0]
    congr 1; ring
  rw [div_le_iff₀ hLB, hsplit]
  have hmul := (div_le_iff₀ hτ).mp hge
  dsimp only [Function.comp] at hmul
  nlinarith [mul_le_mul_of_nonneg_left hmul hL0.le]

theorem PsetB_sum_close (hMertens : KcRadWAsym.Loc.MertensBand) (B : ℝ) (hB : 2 ≤ B) (k : ℕ)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ i : Fin k, |∑ ℓ ∈ PsetB B N k i, (1 : ℝ) / (ℓ : ℝ) - Real.log 2| ≤ τ := by
  have hB0 : 0 < B := by linarith
  obtain ⟨T, _, hT⟩ := hMertens (τ / 2) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_polyLam_scales 1 B one_pos k
  obtain ⟨N₂, hN₂⟩ := eventually_rpow_ge B T hB0
  obtain ⟨N₃, hN₃⟩ := eventually_log_div_rpow B (τ / 2) hB (by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun N hN i => ?_⟩
  obtain ⟨hL1, _, _, hlamL⟩ := hN₁ N (le_trans (le_max_left _ _) hN)
  have hTy := hN₂ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hrem := hN₃ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hL1; linarith
    · exact h
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  let y : ℝ := Real.exp (polyLam B N ((i : ℕ) + 1))
  have hy0 : (Real.log (N : ℝ)) ^ B ≤ y := by
    have hmono := polyLam_mono B hB0 N hL1 (show 1 ≤ (i : ℕ) + 1 by omega)
    have he1 : (Real.log (N : ℝ)) ^ B = Real.exp (polyLam B N 1) := by
      rw [polyLam_one, Real.rpow_def_of_pos hL0]; ring_nf
    rw [he1]
    exact Real.exp_le_exp.mpr hmono
  have hyT : T ≤ y := hTy.trans hy0
  have hypos : 0 < y := Real.exp_pos _
  have hy2 : y ^ 2 = Real.exp (2 * polyLam B N ((i : ℕ) + 1)) := by
    dsimp only [y]
    rw [← Real.exp_nat_mul]; norm_num
  have hyN : y ^ 2 ≤ (N : ℝ) := by
    rw [hy2]
    have h1 : polyLam B N ((i : ℕ) + 1) ≤ polyLam B N k := polyLam_mono B hB0 N hL1 i.isLt
    calc Real.exp (2 * polyLam B N ((i : ℕ) + 1))
        ≤ Real.exp (Real.log (N : ℝ)) :=
          Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans hlamL)
      _ = (N : ℝ) := Real.exp_log hN'
  have hP : PsetB B N k i = (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
      y < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ y ^ 2) := by
    ext ℓ
    simp only [PsetB, Finset.mem_filter, hy2, y]
  have h1 := KcRadWAsym.Loc.aFacts_range_sum N hNpos y hypos hyN
  rw [← hP] at h1
  have h2 := hT y hyT
  have hLBpos : 0 < (Real.log (N : ℝ)) ^ B := Real.rpow_pos_of_pos hL0 B
  have h3 : 2 * Real.log (N : ℝ) / y ≤ τ / 2 :=
    (div_le_div_of_nonneg_left (by positivity) hLBpos hy0).trans hrem
  have h4 := abs_sub_le (∑ ℓ ∈ PsetB B N k i, (1 : ℝ) / (ℓ : ℝ))
    (∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter
      (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)) (Real.log 2)
  linarith

theorem VnB_bounds {B : ℝ} {N k : ℕ}
    (h : ∀ i : Fin k, |∑ ℓ ∈ PsetB B N k i, (1 : ℝ) / (ℓ : ℝ) - Real.log 2| ≤ 1 / 10) :
    (1 / 2 : ℝ) ^ k ≤ VnB B N k ∧ VnB B N k ≤ 1 := by
  have hlog1 : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2 : Real.log 2 < (7 / 10 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlo : ∀ i : Fin k, (1 / 2 : ℝ) ≤ ∑ ℓ ∈ PsetB B N k i, (1 : ℝ) / (ℓ : ℝ) := by
    intro i; linarith [(abs_le.mp (h i)).1]
  have hhi : ∀ i : Fin k, ∑ ℓ ∈ PsetB B N k i, (1 : ℝ) / (ℓ : ℝ) ≤ 1 := by
    intro i; linarith [(abs_le.mp (h i)).2]
  unfold VnB
  constructor
  · calc (1 / 2 : ℝ) ^ k = ∏ _i : Fin k, (1 / 2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin k, ∑ ℓ ∈ PsetB B N k i, (1 : ℝ) / (ℓ : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hlo i)
  · exact Finset.prod_le_one₀ (fun i _ => le_trans (by norm_num) (hlo i)) (fun i _ => hhi i)

theorem aBGood_eventually (hMertens : KcRadWAsym.Loc.MertensBand)
    (ζ B : ℝ) (hζ : 0 < ζ) (hB : 2 ≤ B) (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ABGood ζ B N k := by
  have hB0 : 0 < B := by linarith
  obtain ⟨N₁, hN₁⟩ := eventually_polyLam_scales ζ B hζ k
  obtain ⟨N₂, hN₂⟩ := PsetB_sum_close hMertens B hB k (1 / 10) (by norm_num)
  refine ⟨max N₁ N₂, fun N hN _ => ?_⟩
  obtain ⟨hL1, hzz, hsmall, _⟩ := hN₁ N (le_trans (le_max_left _ _) hN)
  have hV := hN₂ N (le_trans (le_max_right _ _) hN)
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hL1; linarith
    · exact h
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
  have hdisj := PsetB_disjoint B hB0 N k hL1
  have hpow : Real.exp (2 * polyLam B N k) ^ k ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (N : ℝ))]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpowN : Real.exp (2 * polyLam B N k) ^ k ≤ (N : ℝ) := by
    refine hpow.trans ?_
    calc (N : ℝ) ^ ((1 : ℝ) / 100) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hmem : ∀ a ∈ AsetB B N k, ∀ p ∈ a.primeFactors, p.Prime ∧ ¬ (p ∣ N) ∧
      (Real.log (N : ℝ)) ^ B < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * polyLam B N k) := by
    intro a ha p hp
    obtain ⟨i, hi⟩ := AsetB_primeFactor_mem hdisj ha hp
    exact PsetB_bounds hB0 hL1 hi
  have hsm : ∀ a ∈ AsetB B N k, (a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) :=
    fun a ha => (AsetB_small hB0 hL1 hdisj ha).trans hpow
  obtain ⟨hVlo, hVhi⟩ := VnB_bounds hV
  exact
    { cop := fun a ha => Nat.coprime_of_dvd (fun p hp hpa =>
        (hmem a ha p (Nat.mem_primeFactors.mpr ⟨hp, hpa, Nat.pos_iff_ne_zero.mp (AsetB_pos ha)⟩)).2.1)
      small := hsm
      pf_lo := fun a ha p hp => (hmem a ha p hp).2.2.1
      pf_hi := fun a ha p hp => (hmem a ha p hp).2.2.2.trans (Real.exp_le_exp.mpr hzz)
      card_le := AsetB_card_le_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) hsm
      prod_formula := AsetB_prod_formula hB0 hL1 hpowN
      sum_inv := AsetB_sum_inv hB0 hL1 hpowN
      V_lo := hVlo
      V_hi := hVhi }

/-! ### Main term factor identities: `∑ 1 / φ(a)` and `∑ (1 / a) ∏ (p - 1)/(p - 2)` -/

theorem prod_close_of_factors {k : ℕ} (s : Fin k → ℝ) (c θ : ℝ)
    (hc0 : 0 < c) (_hc1 : c ≤ 1) (hθ0 : 0 < θ) (hθc : θ ≤ c / 2)
    (hs : ∀ i : Fin k, |s i - c| ≤ θ) :
    |∏ i : Fin k, s i - c ^ k| ≤ (k : ℝ) * (c + θ) ^ k * (θ / c) := by
  have hsub : ∀ i : Fin k, 0 ≤ s i ∧ s i ≤ c + θ := by
    intro i
    obtain ⟨hl, hu⟩ := abs_le.mp (hs i)
    exact ⟨by linarith, by linarith⟩
  have hgen : ∀ n : ℕ, ∀ f : Fin n → ℝ,
      (∀ i, 0 ≤ f i ∧ f i ≤ c + θ) → (∀ i, |f i - c| ≤ θ) →
      |∏ i : Fin n, f i - c ^ n| ≤ (n : ℝ) * (c + θ) ^ n * (θ / c) := by
    intro n
    induction n with
    | zero => intros; simp
    | succ m ih =>
      intro f hf hfc
      rw [Fin.prod_univ_castSucc, pow_succ]
      let P := ∏ i : Fin m, f i.castSucc
      have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => (hf i.castSucc).1
      have hP_le : P ≤ (c + θ) ^ m := by
        calc P ≤ ∏ _i : Fin m, (c + θ) := Finset.prod_le_prod₀
                (fun i _ => (hf i.castSucc).1) (fun i _ => (hf i.castSucc).2)
          _ = (c + θ) ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hih := ih (fun i => f i.castSucc) (fun i => hf i.castSucc) (fun i => hfc i.castSucc)
      have hdiff : P * f (Fin.last m) - c ^ m * c =
          (P - c ^ m) * f (Fin.last m) + c ^ m * (f (Fin.last m) - c) := by ring
      rw [hdiff]
      have htri := abs_add_le ((P - c ^ m) * f (Fin.last m)) (c ^ m * (f (Fin.last m) - c))
      rw [abs_mul, abs_mul, abs_of_nonneg (hf (Fin.last m)).1, abs_of_nonneg (pow_nonneg hc0.le m)] at htri
      have h1 : |P - c ^ m| * f (Fin.last m) ≤
          ((m : ℝ) * (c + θ) ^ m * (θ / c)) * (c + θ) :=
        mul_le_mul hih (hf (Fin.last m)).2 (hf (Fin.last m)).1 (by positivity)
      have h2 : c ^ m * |f (Fin.last m) - c| ≤ (c + θ) ^ m * θ :=
        mul_le_mul (pow_le_pow_left₀ hc0.le (by linarith) m) (hfc (Fin.last m)) (abs_nonneg _) (by positivity)
      have h3 : (c + θ) ^ m * θ ≤ (c + θ) ^ (m + 1) * (θ / c) := by
        rw [pow_succ]
        have hc_le : c ≤ c + θ := by linarith
        have h1' : θ = c * (θ / c) := by field_simp
        calc (c + θ) ^ m * θ = (c + θ) ^ m * c * (θ / c) := by nth_rw 2 [h1']; ring
          _ ≤ (c + θ) ^ m * (c + θ) * (θ / c) := by gcongr
      calc |((P - c ^ m) * f (Fin.last m)) + c ^ m * (f (Fin.last m) - c)|
          ≤ ((m : ℝ) * (c + θ) ^ m * (θ / c)) * (c + θ) + (c + θ) ^ (m + 1) * (θ / c) := by linarith
        _ = ((m + 1 : ℕ) : ℝ) * (c + θ) ^ (m + 1) * (θ / c) := by
            push_cast; rw [pow_succ]; ring
  exact hgen k s hsub hs

theorem sum_mult_B_close (hMertens : KcRadWAsym.Loc.MertensBand)
    (B : ℝ) (hB : 2 ≤ B) (k : ℕ) (hk : 1 ≤ k) (τ : ℝ) (hτ : 0 < τ)
    (w : ℕ → ℝ) (hw : ∀ p : ℕ, 4 ≤ (p : ℝ) → |w p - 1 / (p : ℝ)| ≤ 2 / ((p : ℝ) * (p : ℝ))) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ABGood (99 / 100) B N k →
      |∑ a ∈ AsetB B N k, (∏ p ∈ a.primeFactors, w p) - (Real.log 2) ^ k| ≤
        τ * (Real.log 2) ^ k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  let c := Real.log 2
  let θ := min (c / 2) (τ * c ^ (k + 1) / (2 * (k : ℝ) * (2 : ℝ) ^ k))
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hθpos : 0 < θ := lt_min (by positivity) (by positivity)
  have hθc : θ ≤ c / 2 := min_le_left _ _
  have hθb : θ ≤ τ * c ^ (k + 1) / (2 * (k : ℝ) * (2 : ℝ) ^ k) := min_le_right _ _
  obtain ⟨N₁, hN₁⟩ := PsetB_sum_close hMertens B hB k (θ / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_rpow_ge B (max 4 (4 / θ)) (by linarith)
  obtain ⟨N₃, hN₃⟩ := KcRadWAsym.Loc.aFacts_eventually_log_gt 1
  refine ⟨max N₁ (max N₂ N₃), fun N hN _ hG => ?_⟩
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNN₃ : N₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hL1 := hN₃ N hNN₃
  have hLB := hN₂ N hNN₂
  have hLB4 : 4 ≤ (Real.log (N : ℝ)) ^ B := (le_max_left _ _).trans hLB
  have hLBθ : 4 / θ ≤ (Real.log (N : ℝ)) ^ B := (le_max_right _ _).trans hLB
  rw [hG.prod_formula w]
  have hfac : ∀ i : Fin k, |∑ ℓ ∈ PsetB B N k i, w ℓ - c| ≤ θ := by
    intro i
    have h1 := hN₁ N hNN₁ i
    have h2 : |∑ ℓ ∈ PsetB B N k i, (w ℓ - 1 / (ℓ : ℝ))| ≤ θ / 2 := by
      calc |∑ ℓ ∈ PsetB B N k i, (w ℓ - 1 / (ℓ : ℝ))|
          ≤ ∑ ℓ ∈ PsetB B N k i, |w ℓ - 1 / (ℓ : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ℓ ∈ PsetB B N k i, 2 / ((ℓ : ℝ) * (ℓ : ℝ)) := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            have hℓlo := (PsetB_bounds (by linarith) hL1 hℓ).2.2.1
            exact hw ℓ (by linarith)
        _ ≤ ∑ ℓ ∈ PsetB B N k i, (2 / (Real.log (N : ℝ)) ^ B) * (1 / (ℓ : ℝ)) := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            have hℓlo := (PsetB_bounds (by linarith) hL1 hℓ).2.2.1
            have hℓpos : 0 < (ℓ : ℝ) := by linarith
            have hinv : 1 / (ℓ : ℝ) ≤ 1 / (Real.log (N : ℝ)) ^ B :=
              one_div_le_one_div_of_le (by linarith) hℓlo.le
            calc 2 / ((ℓ : ℝ) * (ℓ : ℝ)) = 2 * (1 / (ℓ : ℝ)) * (1 / (ℓ : ℝ)) := by ring
              _ ≤ 2 * (1 / (Real.log (N : ℝ)) ^ B) * (1 / (ℓ : ℝ)) := by gcongr
              _ = (2 / (Real.log (N : ℝ)) ^ B) * (1 / (ℓ : ℝ)) := by ring
        _ = (2 / (Real.log (N : ℝ)) ^ B) * ∑ ℓ ∈ PsetB B N k i, (1 : ℝ) / (ℓ : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (2 / (Real.log (N : ℝ)) ^ B) * 1 := by
            have hsum1 : ∑ ℓ ∈ PsetB B N k i, (1 : ℝ) / (ℓ : ℝ) ≤ 1 := by
              have := (abs_le.mp h1).2
              have hclt : c < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
              linarith
            exact mul_le_mul_of_nonneg_left hsum1 (by positivity)
        _ = 2 / (Real.log (N : ℝ)) ^ B := mul_one _
        _ ≤ θ / 2 := by
            rw [div_le_iff₀ (by linarith : (0 : ℝ) < (Real.log (N : ℝ)) ^ B)]
            have hmul := (div_le_iff₀ hθpos).mp hLBθ
            linarith
    rw [Finset.sum_sub_distrib] at h2
    have htri := abs_sub_le (∑ ℓ ∈ PsetB B N k i, w ℓ)
      (∑ ℓ ∈ PsetB B N k i, (1 : ℝ) / (ℓ : ℝ)) c
    linarith
  have hprod := prod_close_of_factors (fun i => ∑ ℓ ∈ PsetB B N k i, w ℓ) c θ hlog2 hlog2le hθpos hθc hfac
  refine hprod.trans ?_
  have hcθ2 : c + θ ≤ 2 := by linarith
  have hpow2 : (c + θ) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hcθ2 k
  have hstep1 : (k : ℝ) * (c + θ) ^ k * (θ / c) ≤ (k : ℝ) * (2 : ℝ) ^ k * (θ / c) := by gcongr
  refine hstep1.trans ?_
  have hθm : θ * (2 * (k : ℝ) * (2 : ℝ) ^ k) ≤ τ * c ^ (k + 1) :=
    (le_div_iff₀ (by positivity)).mp hθb
  rw [pow_succ] at hθm
  have hden : 0 < c := hlog2
  rw [mul_div_assoc', div_le_iff₀ hden]
  dsimp only [c] at hθm ⊢
  have hposk : 0 ≤ (k : ℝ) * (2 : ℝ) ^ k * θ := by positivity
  linarith

theorem sum_inv_totient_B_close (hMertens : KcRadWAsym.Loc.MertensBand)
    (B : ℝ) (hB : 2 ≤ B) (k : ℕ) (hk : 1 ≤ k) (τ : ℝ) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ABGood (99 / 100) B N k →
      |∑ a ∈ AsetB B N k, (1 : ℝ) / (Nat.totient a : ℝ) - (Real.log 2) ^ k| ≤
        τ * (Real.log 2) ^ k := by
  obtain ⟨N₀, hN₀⟩ := sum_mult_B_close hMertens B hB k hk τ hτ
    (fun p => (1 : ℝ) / ((p : ℝ) - 1)) (fun p hp => by
      have hp1 : 0 < (p : ℝ) - 1 := by linarith
      have hp0 : 0 < (p : ℝ) := by linarith
      have hdiff : (1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / (((p : ℝ) - 1) * (p : ℝ)) := by
        field_simp; ring
      rw [hdiff, abs_of_pos (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith)
  refine ⟨N₀, fun N hN hE hG => ?_⟩
  have h := hN₀ N hN hE hG
  have heq : ∑ a ∈ AsetB B N k, (1 : ℝ) / (Nat.totient a : ℝ) =
      ∑ a ∈ AsetB B N k, ∏ p ∈ a.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hsq := AsetB_squarefree ha
    have hphi : (Nat.totient a : ℝ) = ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) := by
      have hnat : Nat.totient a = ∏ p ∈ a.primeFactors, (p - 1) := by
        rw [Nat.totient_eq_prod_factorization (Nat.pos_iff_ne_zero.mp (AsetB_pos ha)),
          Finsupp.prod, Nat.support_factorization]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hfac1 : a.factorization p = 1 := by
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hge1 : 1 ≤ a.factorization p :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
          have hle1 : a.factorization p ≤ 1 := by
            by_contra hgt
            have h2 : 2 ≤ a.factorization p := by omega
            have hp2 : p ^ 2 ∣ a := (hp_pr.pow_dvd_iff_le_factorization (Nat.pos_iff_ne_zero.mp (AsetB_pos ha))).mpr h2
            exact hp_pr.not_isUnit (hsq p (by simpa [sq] using hp2))
          omega
        simp [hfac1]
      rw [hnat, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
      exact Nat.cast_sub hp1
    rw [hphi, Finset.prod_div_distrib, Finset.prod_const_one]
  rwa [heq]

theorem sum_inv_rho_B_close (hMertens : KcRadWAsym.Loc.MertensBand)
    (B : ℝ) (hB : 2 ≤ B) (k : ℕ) (hk : 1 ≤ k) (τ : ℝ) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ABGood (99 / 100) B N k →
      |∑ a ∈ AsetB B N k, (1 / (a : ℝ)) * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) -
          (Real.log 2) ^ k| ≤ τ * (Real.log 2) ^ k := by
  obtain ⟨N₀, hN₀⟩ := sum_mult_B_close hMertens B hB k hk τ hτ
    (fun p => ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2))) (fun p hp => by
      have hp2 : 0 < (p : ℝ) - 2 := by linarith
      have hp0 : 0 < (p : ℝ) := by linarith
      have hdiff : ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2)) - 1 / (p : ℝ) =
          1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
        field_simp; ring
      rw [hdiff, abs_of_pos (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith)
  refine ⟨N₀, fun N hN hE hG => ?_⟩
  have h := hN₀ N hN hE hG
  have heq : ∑ a ∈ AsetB B N k, (1 / (a : ℝ)) * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
      ∑ a ∈ AsetB B N k, ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2)) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [AsetB_cast_eq_prod (AsetB_squarefree ha), one_div, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  rwa [heq]

end

end KcRadWAsym
