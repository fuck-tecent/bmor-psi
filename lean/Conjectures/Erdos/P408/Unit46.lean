import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit23
import Conjectures.Erdos.P408.Unit24
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit44
import Conjectures.Erdos.P408.Unit45
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fintype
import Mathlib.NumberTheory.DiophantineApproximation.Basic

section
open scoped BigOperators Classical
open Filter
namespace Erdos821.Blueprint.Analytic
noncomputable section
open Erdos821.S34Core
theorem comparison_kernel_proof: Erdos821.Blueprint.Analytic.comparison_kernel_statement := by
  intro P m A C₄ hA hC₄
  have hd : 0 < P.d := by rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩; linarith
  let κ := atomExponent P m
  let B := A + 2 * (P.d + 1) + 20
  let q := comparisonPowerQ B κ P.d
  let hExp := comparisonPowerH B q C₄
  let ξExp := comparisonPowerXi B P.d hExp
  let DExp := comparisonPowerD B q ξExp
  have hκ : 0 ≤ κ := atomExponent_nonneg P m
  have hB : 0 < B := by dsimp [B]; linarith
  have hq1 : 1 ≤ q := by dsimp [q, comparisonPowerQ]; linarith
  have hq : 0 < q := by linarith
  have hhExp : 0 < hExp := by dsimp [hExp, comparisonPowerH]; linarith
  have hξExp : 0 < ξExp := by dsimp [ξExp, comparisonPowerXi]; linarith
  have hDExp : 0 < DExp := by dsimp [DExp, comparisonPowerD]; linarith
  obtain ⟨K, hK, hCharacter⟩ := characterCellTask_proof Erdos821.Blueprint.HarmonicCharacters_proof P m q DExp hq hDExp
  let threshold := 3 + 60 * integerBilinearConstant + 3 * K + 2 * (1 + 64 * Real.pi)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  refine ⟨q, hExp, ξExp, hq, hhExp, hξExp, ?_⟩
  filter_upwards [product_atom_bound_proof P m,
    cell_operator_norm_eventual P m q ξExp hq hξExp, hCharacter,
    eventually_product_cell_count P m hExp hhExp,
    eventually_product_dyad_count P m, eventually_product_dyad_scale P m q,
    eventually_dyad_denominator_log P m, eventually_big_prime_power P q,
    eventually_cell_width hExp hhExp, hL.eventually_ge_atTop threshold]
    with x hAtom hFrame hGram hCells hDyads hScales hLog hPrimes hWidth hx
  have hL3 : 3 ≤ L x := by dsimp [threshold] at hx; linarith [integerBilinearConstant_pos, Real.pi_pos]
  have hL1 : 1 ≤ L x := by linarith
  have hLp : 0 < L x := by linarith
  have hIntK : 60 * integerBilinearConstant ≤ L x := by dsimp [threshold] at hx; linarith [Real.pi_pos]
  have hCharK : 3 * K ≤ L x := by dsimp [threshold] at hx; linarith [integerBilinearConstant_pos, Real.pi_pos]
  have hπ : 2 * (1 + 64 * Real.pi) ≤ L x := by dsimp [threshold] at hx; linarith [integerBilinearConstant_pos]
  intro G hG a b ha hb θ ζ f g hζ
  let Q := ⌊L x ^ q⌋₊
  let h := L x ^ (-hExp)
  let ξ := L x ^ (-ξExp)
  let S := L x ^ q
  let δ := K * L x ^ (-DExp)
  have hQ : (Q : ℝ) ≤ L x ^ q := Nat.floor_le (Real.rpow_nonneg hLp.le _)
  have hξ : 0 < ξ := Real.rpow_pos_of_pos hLp _
  have hδ : 0 ≤ δ := mul_nonneg hK.le (Real.rpow_nonneg hLp.le _)
  have hS : 0 < S := Real.rpow_pos_of_pos hLp _
  have hS1 : 1 ≤ S := Real.one_le_rpow hL1 hq.le
  have hρa (n : ℕ) (hn : 0 < n) : rho G a n ≤ L x ^ κ / n := hAtom G hG a ha n hn
  have hρb (n : ℕ) (hn : 0 < n) : rho G b n ≤ L x ^ κ / n := hAtom G hG b hb n hn
  have hMass (j : Fin G.size) : 0 < mass G j := P.positive.2.2.1.trans_le (hG.2.2.1 j).1
  have primeCap (k : Fin G.size → ℕ) (hk : bigSlots G k m) (j : Fin G.size)
      (hj : 0 < k j) (p : ℕ) (hp : p ∈ G.primes j) : Q < p := by
    have hs : j ∉ G.small := by intro hs; have hz := (hk.2 j).2 hs; omega
    have hjB : j ∈ G.big := by simp [PrimeGroups.big, hs]
    exact_mod_cast hQ.trans_lt (hPrimes G hG j hjB p hp)
  have Gram (k : Fin G.size → ℕ) (hk : bigSlots G k m) (j : ℤ) (χ ψ : CharacterIndex Q)
      (hχ : χ ∈ primitiveCharacters Q) (hψ : ψ ∈ primitiveCharacters Q) (hne : χ ≠ ψ) :
      ‖expect G k (fun z => if cell h (product G k z) = j then
        star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0)‖ ≤ δ :=
    hGram G hG k hk Q h j χ ψ hQ hWidth.1 hχ hψ hne
  have hCA : (occupiedProductCells G a h : ℝ) ≤ L x ^ (P.d + 1 + hExp) := hCells G hG a ha
  have hCB : (occupiedProductCells G b h : ℝ) ≤ L x ^ (P.d + 1 + hExp) := hCells G hG b hb
  have hmajorPower := major_power_precision (L x) K B q P.d C₄ hExp ξExp DExp ζ
    (occupiedProductCells G a h) (occupiedProductCells G b h) Q
    hL3 hK hCharK hπ hB.le hq.le hC₄ rfl rfl rfl hQ hζ hCA hCB
  have hE : 0 ≤ L x ^ (-B) := Real.rpow_nonneg hLp.le _
  have hdyadic : ∀ j ∈ occupiedDyads G a, ∀ k ∈ occupiedDyads G b,
      ‖comparisonError G a b Q h ξ θ ζ (dyadRestriction G b k f) (dyadRestriction G a j g)‖ ≤
        L x ^ (-B) * tupleNorm G b (dyadRestriction G b k f) * tupleNorm G a (dyadRestriction G a j g) := by
    intro j hj k hk
    obtain ⟨X, _, hX⟩ := Finset.mem_image.mp hj
    obtain ⟨Y, _, hY⟩ := Finset.mem_image.mp hk
    let U := dyadScale j
    let V := dyadScale k
    have hU : L x ^ q ≤ U := by simpa only [hX, U] using hScales G hG a ha X
    have hV : L x ^ q ≤ V := by simpa only [hY, V] using hScales G hG b hb Y
    have hU1 : 1 ≤ U := hS1.trans hU
    have hV1 : 1 ≤ V := hS1.trans hV
    have hUp : 0 < U := hS.trans_le hU
    have hVp : 0 < V := hS.trans_le hV
    have hUV : 0 < U * V := mul_pos hUp hVp
    have hZS : 1 ≤ U * V / S := by
      apply (le_div_iff₀ hS).mpr
      have hm := mul_le_mul hU hV hS.le hUp.le
      nlinarith
    obtain ⟨u, r, β, hr, hcop, hrS, hθ, hβ, hβZ⟩ := scaled_dirichlet_approximation θ (U * V) S hUV hS hZS
    have hrR : 1 ≤ (r : ℝ) := by exact_mod_cast hr
    have hrp : 0 < (r : ℝ) := by linarith
    have hf := dyadRestriction_support G b k f
    have hg := dyadRestriction_support G a j g
    by_cases hrQ : r ≤ Q
    · have hβZ' : |β| * (U * V) ≤ 2 * S := by
        apply hβZ.trans
        exact (div_le_iff₀ hrp).mpr (by nlinarith)
      have hm := dyadic_major_comparison rationalFourierTask_proof primitiveInductionTask_proof
        G a b Q r u h ξ U V S θ β ζ δ hr hrQ hWidth.1 hWidth.2 hξ
        hU1 hV1 hS.le hθ hβZ' hδ hmajorPower.1 hMass
        (primeCap a ha) (primeCap b hb) (Gram a ha) (Gram b hb)
        (dyadRestriction G b k f) (dyadRestriction G a j g) hg hf
      exact hm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmajorPower.2 (tuple_norm_nonneg G b (dyadRestriction G b k f)))
        (tuple_norm_nonneg G a (dyadRestriction G a j g)))
    · have hrQ' : (Q : ℝ) < r := by exact_mod_cast (Nat.lt_of_not_ge hrQ)
      have hrUV : (r : ℝ) ≤ U * V := hrS.trans (div_le_self hUV.le hS1)
      have hlog : Real.log (2 * r) ≤ L x ^ (P.d + 1) := by
        have ht := hLog G hG a b ha hb X Y r hrR
        apply ht
        simpa only [hX, hY, U, V] using hrUV
      have hm := dyadic_comparison_bilinear G a b Q h ξ U V (L x ^ κ) θ β ζ u r
        (dyadRestriction G b k f) (dyadRestriction G a j g)
        hU1 hV1 (Real.rpow_nonneg hLp.le _) hr hcop hθ hβ hWidth.1 hWidth.2 hg hf hρa hρb
        (fun F => (hFrame G hG a ha Q h hQ hWidth.1 F).2)
        (fun F => (hFrame G hG b hb Q h hQ hWidth.1 F).2)
      have hcost := minor_power_precision (L x) integerBilinearConstant B κ P.d U V r
        (by linarith) integerBilinearConstant_pos hIntK hB.le hκ hd.le hU hV hrR hrQ' hrS hlog
      have hcost' : 20 * integerBilinearConstant * L x ^ κ * Real.sqrt (bilinearDecay U V r) ≤ L x ^ (-B) :=
        hcost.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
      exact hm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcost' (tuple_norm_nonneg G b (dyadRestriction G b k f)))
        (tuple_norm_nonneg G a (dyadRestriction G a j g)))
  have hbound := comparison_bound_from_dyads G a b Q h ξ θ ζ (L x ^ (-B)) f g hE hdyadic
  have hNA : ((occupiedDyads G a).card : ℝ) ≤ L x ^ (P.d + 1) := hDyads G hG a ha
  have hNB : ((occupiedDyads G b).card : ℝ) ≤ L x ^ (P.d + 1) := hDyads G hG b hb
  have hcard := mul_le_mul hNA hNB (Nat.cast_nonneg _) (Real.rpow_nonneg hLp.le _)
  have hcost : ((occupiedDyads G a).card : ℝ) * (occupiedDyads G b).card * L x ^ (-B) ≤ L x ^ (-A) := by
    calc
      _ ≤ (L x ^ (P.d + 1) * L x ^ (P.d + 1)) * L x ^ (-B) := mul_le_mul_of_nonneg_right hcard hE
      _ = L x ^ (2 * (P.d + 1) - B) := by
        rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [B]; linarith)
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcost (tuple_norm_nonneg G b f)) (tuple_norm_nonneg G a g))
example : Erdos821.Blueprint.Analytic.comparison_kernel_statement := @comparison_kernel_proof
end
end Erdos821.Blueprint.Analytic
end

section
namespace Erdos821.S34Core
def SymmetricProbeTask: Prop :=
  Blueprint.ComparisonEstimate → Blueprint.Graph.IdealConstruction
end Erdos821.S34Core
end

section
namespace Erdos821.S34Core
theorem comparisonEstimate_proof: Blueprint.ComparisonEstimate :=
  @Blueprint.Analytic.comparison_kernel_proof
theorem ideal_inputs_of_probe (hprobe: SymmetricProbeTask): Blueprint.IdealInputs :=
  ⟨comparisonEstimate_proof, hprobe comparisonEstimate_proof⟩
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.P4Probe
open Blueprint.Graph
noncomputable section
variable {P: PrimeGroups} {J ell m: ℕ}
lemma selectedProduct_aux_ext (ν: Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (u v : P.BigAux J)
    (huv : ∀ g i, i ∈ ν.changed g.val → u g i = v g i) :
    selectedProduct ν block side u = selectedProduct ν block side v := by
  unfold selectedProduct
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  split_ifs with h
  · rw [huv g i h.2]
  · rfl
def ProbeChoice (P: PrimeGroups) (m: ℕ) (block: P.BigGroup → Bool) :=
  {c : P.BigGroup → Finset (Fin m) //
    ∀ side : Bool, ∃ g : P.BigGroup, block g = side ∧ (c g).Nonempty}
instance (P : PrimeGroups) (m : ℕ) (block : P.BigGroup → Bool) :
    Fintype (ProbeChoice P m block) :=
  inferInstanceAs (Fintype {c : P.BigGroup → Finset (Fin m) //
    ∀ side : Bool, ∃ g : P.BigGroup, block g = side ∧ (c g).Nonempty})
instance (P : PrimeGroups) (m : ℕ) (block : P.BigGroup → Bool) :
    DecidableEq (ProbeChoice P m block) := Classical.decEq _
def liftChoice (hj: m ≤ J) (c: P.BigGroup → Finset (Fin m))
    (g : P.Group) : Finset (Fin J) :=
  if hg : P.big g = true then (c ⟨g, hg⟩).image (Fin.castLE hj) else ∅
@[simp] lemma liftChoice_big (hj : m ≤ J) (c : P.BigGroup → Finset (Fin m))
    (g : P.BigGroup) :
    liftChoice hj c g.val = (c g).image (Fin.castLE hj) := by
  simp [liftChoice, g.property]
lemma liftChoice_small (hj: m ≤ J) (c: P.BigGroup → Finset (Fin m))
    (g : P.Group) (hg : P.big g = false) : liftChoice hj c g = ∅ := by
  simp [liftChoice, hg]
lemma liftChoice_bound (hj: m ≤ J) (c: P.BigGroup → Finset (Fin m))
    (g : P.Group) : (liftChoice hj c g).card ≤ m := by
  unfold liftChoice
  split_ifs
  · exact Finset.card_image_le.trans (by simpa using Finset.card_le_univ (c ⟨g, by assumption⟩))
  · simp
lemma liftChoice_probe (hj: m ≤ J) (c: P.BigGroup → Finset (Fin m))
    (g : P.Group) (i : Fin J) (hi : i ∈ liftChoice hj c g) : i.val < m := by
  unfold liftChoice at hi
  split_ifs at hi with hg
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact j.isLt
  · simp at hi
def rawPattern (P: PrimeGroups) (J ell m: ℕ): Pattern P J ell m where
  changed := fun _ => ∅
  small := by intros; rfl
  bound := by intros; simp
  coefficient := fun _ _ _ => 1
  coefficient_aux_ext := by intros; rfl
def choiceBase (hj: m ≤ J) (c: P.BigGroup → Finset (Fin m)) :
    Pattern P J ell m where
  changed := liftChoice hj c
  small := liftChoice_small hj c
  bound := liftChoice_bound hj c
  coefficient := fun _ _ _ => 0
  coefficient_aux_ext := by intros; rfl
def signedPattern (hj: m ≤ J) (block: P.BigGroup → Bool)
    (Q : ℕ) (h ξ : ℝ) (c : ProbeChoice P m block) : Pattern P J ell m :=
  let ν : Pattern P J ell m := choiceBase hj c.val
  { ν with
    coefficient := fun a b u =>
      -((-1 : ℂ) ^ (∑ g, (ν.changed g).card)) *
      selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
        (selectedEndpoint ν block false b) *
      selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
        (selectedEndpoint ν block true a)
    coefficient_aux_ext := by
      intro a b u v huv
      rw [selectedProduct_aux_ext ν block false u v huv,
        selectedProduct_aux_ext ν block true u v huv] }
def probeFamily (F: FixedData) (P: PrimeGroups) (J m: ℕ) (hj: m ≤ J)
    (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ) : Family F P J m where
  count := Fintype.card (Option (ProbeChoice P m block))
  pattern := fun v =>
    match (Fintype.equivFin (Option (ProbeChoice P m block))).symm v with
    | none => rawPattern P J F.ell m
    | some c => signedPattern hj block Q h ξ c
theorem probeFamily_residual (F: FixedData) (P: PrimeGroups) (J m: ℕ)
    (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ) :
    (probeFamily F P J m hj block Q h ξ).Residual Q h ξ := by
  let e := Fintype.equivFin (Option (ProbeChoice P m block))
  refine ⟨e none, block, ?_, ?_, ?_⟩
  · intro g
    simp [probeFamily, e, rawPattern]
  · intro a b u
    simp [probeFamily, e, rawPattern]
  · intro v hv
    have hn : e.symm v ≠ none := by
      intro he
      apply hv
      apply e.symm.injective
      simpa using he
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hn
    have hp : (probeFamily F P J m hj block Q h ξ).pattern v =
        signedPattern hj block Q h ξ c := by
      change (match e.symm v with
        | none => rawPattern P J F.ell m
        | some c => signedPattern hj block Q h ξ c) = _
      rw [hc]
    rw [hp]
    refine ⟨?_, ?_, ?_⟩
    · intro g i hi
      exact liftChoice_probe hj c.val g i hi
    · intro side
      obtain ⟨g, hg, hc⟩ := c.property side
      refine ⟨g, hg, ?_⟩
      simpa [signedPattern, choiceBase] using hc.image (Fin.castLE hj)
    · intro a b u
      rfl
end
end Erdos821.P4Probe
end

section
open scoped BigOperators Classical
namespace Erdos821.P4Probe
noncomputable section
abbrev ProbeSample {s: ℕ} (α: Fin s → Type) (M: ℕ) :=
  ∀ g, Fin M → α g
def sampleWeight {s M: ℕ} {α: Fin s → Type}
    (w : ∀ g, α g → ℝ) (x : ProbeSample α M) : ℝ :=
  ∏ g, ∏ i, w g (x g i)
def sampleSqNorm {s M: ℕ} {α: Fin s → Type} [∀ g, Fintype (α g)]
    (w : ∀ g, α g → ℝ) (f : ProbeSample α M → ℂ) : ℝ :=
  ∑ x, sampleWeight w x * ‖f x‖ ^ 2
def replaceCoords {s M: ℕ} {α: Fin s → Type}
    (I : Finset (Fin s × Fin M)) (x y : ProbeSample α M) : ProbeSample α M :=
  fun g i => if (g, i) ∈ I then y g i else x g i
def averageCoords {s M: ℕ} {α: Fin s → Type} [∀ g, Fintype (α g)]
    (w : ∀ g, α g → ℝ) (I : Finset (Fin s × Fin M))
    (f : ProbeSample α M → ℂ) (x : ProbeSample α M) : ℂ :=
  ∑ y, (sampleWeight w y : ℂ) * f (replaceCoords I x y)
def fullProbeComponent {s M: ℕ} {α: Fin s → Type} [∀ g, Fintype (α g)]
    (w : ∀ g, α g → ℝ) (tail I : Finset (Fin s × Fin M))
    (f : ProbeSample α M → ℂ) (x : ProbeSample α M) : ℂ :=
  ∑ U ∈ I.powerset, (-1 : ℂ) ^ U.card * averageCoords w (tail ∪ U) f x
def SymmetricFullComponentTask: Prop :=
  ∀ (s J ell m : ℕ) (α : Fin s → Type) [∀ g, Fintype (α g)]
    (w : ∀ g, α g → ℝ) (block : Finset (Fin s))
    (f : ProbeSample α (J + ell) → ℂ),
    (∀ g x, 0 ≤ w g x) → (∀ g, ∑ x, w g x = 1) →
    1 ≤ m → 1 ≤ ell → m ≤ J →
    (m + ell) * (m + ell - 1) ≤ J + ell →
    (∀ (π : Fin s → Equiv.Perm (Fin (J + ell))) x,
      f (fun g i => x g (π g i)) = f x) →
    let tail := Finset.univ.filter (fun z : Fin s × Fin (J + ell) => J ≤ z.2.val)
    let I := Finset.univ.filter
      (fun z : Fin s × Fin (J + ell) => z.1 ∈ block ∧ z.2.val < m)
    sampleSqNorm w (fullProbeComponent w tail I f) ≤
      (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card * sampleSqNorm w f
end
end Erdos821.P4Probe
end

section
open scoped BigOperators Classical
namespace Erdos821.P4Probe
open Blueprint.Graph
noncomputable section
def analyticGroups (P: PrimeGroups): Blueprint.Analytic.PrimeGroups where
  size := P.count
  primes := P.primes
  small := P.smallGroups
  prime := P.prime
  disjoint := P.disjoint
def LocalComparison (P: PrimeGroups) (m Q: ℕ) (h ξ ζ ε: ℝ): Prop :=
  let G := analyticGroups P
  ∀ a b, Blueprint.Analytic.bigSlots G a m → Blueprint.Analytic.bigSlots G b m →
    ∀ (α : ℝ) (f : Blueprint.Analytic.Tuple G b → ℂ)
      (g : Blueprint.Analytic.Tuple G a → ℂ),
      ‖Blueprint.Analytic.comparisonError G a b Q h ξ α ζ f g‖ ≤
        ε * Blueprint.Analytic.tupleNorm G b f * Blueprint.Analytic.tupleNorm G a g
def FiniteProbeCancellationTask: Prop :=
  SymmetricFullComponentTask →
  ∀ (F : FixedData) (P : PrimeGroups) (J m : ℕ) (hj : m ≤ J)
    (block : P.BigGroup → Bool) (Q : ℕ) (h ξ θ ζ ε : ℝ),
    (∀ g, 0 < P.V g) → 1 ≤ m →
    (m + F.ell) * (m + F.ell - 1) ≤ J + F.ell →
    0 ≤ ε → LocalComparison P m Q h ξ ζ ε →
    let beta := 2 * (F.ell : ℝ) ^ F.ell / (m : ℝ) ^ F.ell
    let b₁ := (Finset.univ.filter (fun g : P.BigGroup => block g = false)).card
    let b₂ := (Finset.univ.filter (fun g : P.BigGroup => block g = true)).card
    NormBound (P.idealMass (M := J + F.ell))
      (((probeFamily F P J m hj block Q h ξ).model 1 ζ).idealKernel θ)
      (Real.sqrt (beta ^ b₁) + Real.sqrt (beta ^ b₂) +
        (3 : ℝ) ^ (m * Fintype.card P.BigGroup) * ε)
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Probe
open Blueprint.Graph
noncomputable section
def SymmetricProbeTask: Prop :=
  Blueprint.ComparisonEstimate → Blueprint.Graph.IdealConstruction
def analyticGeometry (F: FixedData): Blueprint.Analytic.Geometry where
  a := F.a
  b := F.b
  c := F.c
  d := F.d
  c₀ := F.c₀
  C₀ := F.C₀
  vmin := F.vMin
  vmax := max F.vMin F.vMax
  q := F.q
  ell := F.ell
  ordered := ⟨F.a_pos, F.ab, F.bc, F.cd, by convert F.d_lt using 1; norm_num⟩
  positive := ⟨F.c₀_pos, F.C₀_pos, F.vMin_pos, le_max_left ..⟩
  damping := ⟨F.q_pos, F.q_lt⟩
  marks := F.ell_pos
@[simp] lemma analyticGroups_mass (P : PrimeGroups) (g : P.Group) :
    Blueprint.Analytic.mass (analyticGroups P) g = P.V g := by
  simp [Blueprint.Analytic.mass, PrimeGroups.V, analyticGroups, one_div]
@[simp] lemma analyticGroups_big (P : PrimeGroups) :
    (analyticGroups P).big = P.bigGroups := by
  change Finset.univ \ P.smallGroups = P.bigGroups
  ext g
  simp only [PrimeGroups.smallGroups, PrimeGroups.bigGroups,
    Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Bool.not_eq_false]
@[simp] lemma bigGroup_card (P : PrimeGroups) :
    Fintype.card P.BigGroup = P.bigGroups.card := by
  exact (Fintype.card_subtype _).trans (by
    simp only [PrimeGroups.bigGroups])
lemma admissible_analytic (F: FixedData) (P: PrimeGroups) (x: ℝ)
    (hP : P.Admissible F x) (hint : intervalBigGroups P) :
    Blueprint.Analytic.Admissible (analyticGeometry F) x (analyticGroups P) := by
  unfold Blueprint.Analytic.Admissible
  dsimp only [analyticGroups, analyticGeometry, Blueprint.Analytic.PrimeGroups.big]
  have hbig : Finset.univ \ P.smallGroups = P.bigGroups := analyticGroups_big P
  rw [hbig]
  refine ⟨⟨hP.1, hP.2.1⟩, ⟨hP.2.2.1, hP.2.2.2.1⟩, ?_, ?_, ?_⟩
  · intro g
    change F.vMin ≤ (∑ p ∈ P.primes g, 1 / (p : ℝ)) ∧
      (∑ p ∈ P.primes g, 1 / (p : ℝ)) ≤ max F.vMin F.vMax
    simp only [one_div]
    exact ⟨(hP.2.2.2.2.1 g).1,
      (hP.2.2.2.2.1 g).2.trans (le_max_right F.vMin F.vMax)⟩
  · intro g p hp
    change (if g ∈ P.smallGroups then
      Real.exp (L x ^ F.a) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (L x ^ F.b)
      else Real.exp (L x ^ F.c) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (L x ^ F.d))
    have h := hP.2.2.2.2.2 g p hp
    have hsmall : g ∈ P.smallGroups ↔ P.big g = false := by
      exact Finset.mem_filter.trans (by simp only [Finset.mem_univ, true_and])
    simp only [hsmall]
    cases hb : P.big g <;>
      simpa only [hb, Bool.false_eq_true, Bool.true_eq_false,
        ite_true, ite_false, Blueprint.Analytic.L, L] using h
  · intro g hg
    have hb : P.big g = true := (Finset.mem_filter.mp hg).2
    exact hint ⟨g, hb⟩
lemma localComparison_of_estimate (F: FixedData) (m: ℕ) (A C₄: ℝ)
    (hA : 0 < A) (hC₄ : 0 ≤ C₄) (hc : Blueprint.ComparisonEstimate) :
    ∃ qexp hexp ξexp : ℝ, 0 < qexp ∧ 0 < hexp ∧ 0 < ξexp ∧
      ∀ᶠ x : ℝ in Filter.atTop,
        ∀ P : PrimeGroups, P.Admissible F x → intervalBigGroups P →
          ∀ ζ : ℝ, |ζ| ≤ L x ^ C₄ →
            LocalComparison P m ⌊L x ^ qexp⌋₊ (L x ^ (-hexp))
              (L x ^ (-ξexp)) ζ (L x ^ (-A)) := by
  obtain ⟨q, h, ξ, hq, hh, hξ, he⟩ := hc (analyticGeometry F) m A C₄ hA hC₄
  refine ⟨q, h, ξ, hq, hh, hξ, ?_⟩
  filter_upwards [he] with x hx
  intro P hP hint ζ hζ a b ha hb α f g
  exact hx (analyticGroups P) (admissible_analytic F P x hP hint) a b ha hb
    α ζ f g hζ
end
end Erdos821.P4Probe
end

section
open scoped BigOperators Classical
namespace Erdos821.P4Probe
open Blueprint.Graph
noncomputable section
lemma balanced_blocks {α: Type*} [Fintype α] [DecidableEq α] :
    ∃ block : α → Bool,
      (Finset.univ.filter (fun g => block g = false)).card = Fintype.card α / 2 ∧
      (Finset.univ.filter (fun g => block g = true)).card =
        Fintype.card α - Fintype.card α / 2 := by
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset α))
    (show Fintype.card α / 2 ≤ Finset.univ.card by simp; omega)
  let block : α → Bool := fun g => if g ∈ s then false else true
  have hfalse : Finset.univ.filter (fun g => block g = false) = s := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, block]
    by_cases hg : g ∈ s <;> simp [hg]
  have htrue : Finset.univ.filter (fun g => block g = true) = Finset.univ \ s := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, block]
    by_cases hg : g ∈ s <;> simp [hg]
  exact ⟨block, hfalse ▸ hcard, by rw [htrue, Finset.card_sdiff_of_subset hs]; simp [hcard]⟩
lemma balanced_block_lower {α: Type*} [Fintype α] [DecidableEq α]
    (hn : 3 ≤ Fintype.card α) :
    ∃ block : α → Bool, ∀ side : Bool,
      (Fintype.card α : ℝ) / 3 ≤
        ((Finset.univ.filter (fun g => block g = side)).card : ℝ) := by
  obtain ⟨block, hfalse, htrue⟩ := balanced_blocks (α := α)
  refine ⟨block, ?_⟩
  intro side
  cases side
  · rw [hfalse]
    have h : Fintype.card α ≤ 3 * (Fintype.card α / 2) := by omega
    have h' : (Fintype.card α : ℝ) ≤ 3 * (Fintype.card α / 2 : ℕ) := by exact_mod_cast h
    linarith
  · rw [htrue]
    have h : Fintype.card α ≤ 3 * (Fintype.card α - Fintype.card α / 2) := by omega
    have h' : (Fintype.card α : ℝ) ≤ 3 * (Fintype.card α - Fintype.card α / 2 : ℕ) := by exact_mod_cast h
    linarith
end
end Erdos821.P4Probe
end

section
open scoped BigOperators Classical
namespace Erdos821.P4Probe
open Blueprint.Graph
noncomputable section
lemma selectedKernel_bound {P: PrimeGroups} {J ell m: ℕ} (ν: Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (Q : ℕ) (h ξ : ℝ)
    (hξ : 0 < ξ) (D X : ℕ) :
    ‖selectedKernel ν block side Q h ξ D X‖ ≤ (Q : ℝ) ^ 2 / ξ := by
  let v := selectedCellMass ν block side h (Blueprint.Analytic.cell h X)
  have hs : ‖∑ χ ∈ Blueprint.Analytic.primitiveCharacters Q,
      star (Blueprint.Analytic.charValue χ D) * Blueprint.Analytic.charValue χ X‖ ≤
      (Q : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ χ ∈ Blueprint.Analytic.primitiveCharacters Q,
          ‖star (Blueprint.Analytic.charValue χ D) * Blueprint.Analytic.charValue χ X‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _χ ∈ Blueprint.Analytic.primitiveCharacters Q, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro χ _
        rw [norm_mul, norm_star]
        simpa using mul_le_mul (Erdos821.P4Char.norm_part Q χ D)
          (Erdos821.P4Char.norm_part Q χ X) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      _ ≤ (Q : ℝ) ^ 2 := by
        simpa using (Nat.cast_le (α := ℝ)).mpr (Erdos821.P4Char.count_part Q)
  unfold selectedKernel
  dsimp only
  split_ifs with hc
  · have hv : 0 < v := hξ.trans_le hc.2
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hv]
    calc
      _ ≤ v⁻¹ * (Q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hv.le)
      _ ≤ ξ⁻¹ * (Q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (inv_le_inv₀ hv hξ |>.mpr hc.2) (sq_nonneg _)
      _ = _ := by ring
  · simp only [norm_zero]
    positivity
lemma signedPattern_bound {P: PrimeGroups} {J ell m: ℕ} (hj: m ≤ J)
    (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ)
    (c : ProbeChoice P m block) (a b : P.BigLabels (J + ell)) (u : P.BigAux J) :
    ‖(signedPattern hj block Q h ξ c).coefficient a b u‖ ≤
      ((Q : ℝ) ^ 2 / ξ) ^ 2 := by
  dsimp [signedPattern]
  rw [norm_mul, norm_mul, norm_neg, norm_pow]
  norm_num only [norm_neg, norm_one, one_pow, one_mul]
  have hb : 0 ≤ (Q : ℝ) ^ 2 / ξ := by positivity
  simpa [pow_two] using mul_le_mul
    (selectedKernel_bound (choiceBase hj c.val) block false Q h ξ hξ _ _)
    (selectedKernel_bound (choiceBase hj c.val) block true Q h ξ hξ _ _)
    (norm_nonneg _) hb
lemma probeChoice_card_le (P: PrimeGroups) (m: ℕ) (block: P.BigGroup → Bool) :
    Fintype.card (ProbeChoice P m block) ≤ 2 ^ (m * Fintype.card P.BigGroup) := by
  calc
    _ ≤ Fintype.card (P.BigGroup → Finset (Fin m)) := Fintype.card_subtype_le _
    _ = _ := by simp [Fintype.card_pi, ← pow_mul]
lemma probeFamily_count_le (F: FixedData) (P: PrimeGroups) (J m: ℕ)
    (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ) :
    (probeFamily F P J m hj block Q h ξ).count ≤
      2 ^ (m * Fintype.card P.BigGroup) + 1 := by
  simpa [probeFamily, Fintype.card_option] using
    Nat.add_le_add_right (probeChoice_card_le P m block) 1
lemma sSup_range_le_nonneg {α: Type*} (f: α → ℝ) (C: ℝ)
    (hC : 0 ≤ C) (hf : ∀ a, f a ≤ C) : sSup (Set.range f) ≤ C := by
  rcases (Set.range f).eq_empty_or_nonempty with he | hn
  · simp [he, hC]
  · exact csSup_le hn (by rintro _ ⟨a, rfl⟩; exact hf a)
lemma probeFamily_patternMass_le (F: FixedData) (P: PrimeGroups) (J m: ℕ)
    (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ) :
    ((probeFamily F P J m hj block Q h ξ).model 1 0).patternMass ≤
      ((2 : ℝ) ^ (m * Fintype.card P.BigGroup) + 1) *
        max 1 (((Q : ℝ) ^ 2 / ξ) ^ 2) := by
  let C : ℝ := max 1 (((Q : ℝ) ^ 2 / ξ) ^ 2)
  have hC : 0 ≤ C := le_trans (by norm_num) (le_max_left ..)
  have hp (v : Fin (probeFamily F P J m hj block Q h ξ).count)
      (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J) :
      ‖((probeFamily F P J m hj block Q h ξ).pattern v).coefficient a b u‖ ≤ C := by
    dsimp [probeFamily]
    split
    · simp only [rawPattern, norm_one]
      exact le_max_left ..
    · exact (signedPattern_bound hj block Q h ξ hξ _ a b u).trans (le_max_right ..)
  calc
    _ ≤ ∑ _v : Fin (probeFamily F P J m hj block Q h ξ).count, C := by
      apply Finset.sum_le_sum
      intro v _
      exact sSup_range_le_nonneg _ C hC (fun z => hp v z.1 z.2.1 z.2.2)
    _ = ((probeFamily F P J m hj block Q h ξ).count : ℝ) * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast probeFamily_count_le F P J m hj block Q h ξ) hC
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open Filter
open scoped Classical
namespace Erdos821.P4Probe
open Blueprint.Graph
noncomputable section
def probeBeta (ell m: ℕ): ℝ := 2 * (ell: ℝ) ^ ell / (m: ℝ) ^ ell
lemma exists_small_probe_beta (ell: ℕ) (hell: 1 ≤ ell) (c₀ E: ℝ)
    (hc₀ : 0 < c₀) (hE : 0 < E) :
    ∃ m : ℕ, 1 ≤ m ∧ 0 < probeBeta ell m ∧ probeBeta ell m < 1 ∧
      (c₀ / 6) * Real.log (probeBeta ell m) ≤ -(E + 2) := by
  let delta := Real.exp (-6 * (E + 2) / c₀)
  have hd : 0 < delta := Real.exp_pos _
  have hd1 : delta < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (by nlinarith) hc₀
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (2 * (ell : ℝ) ^ ell / delta))
  have hm1 : 1 < (m : ℝ) := (le_max_left ..).trans_lt hm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hmn : 1 ≤ m := by exact_mod_cast hm1.le
  have hp : 0 < probeBeta ell m := by
    unfold probeBeta
    have : 0 < (ell : ℝ) := by exact_mod_cast hell
    positivity
  have hbd : probeBeta ell m < delta := by
    have hpow : (m : ℝ) ≤ (m : ℝ) ^ ell := le_self_pow₀ hm1.le (by omega)
    have hfrac : 2 * (ell : ℝ) ^ ell / delta < (m : ℝ) :=
      (le_max_right ..).trans_lt hm
    have hnum : 2 * (ell : ℝ) ^ ell < delta * (m : ℝ) :=
      by simpa only [mul_comm] using (div_lt_iff₀ hd).mp hfrac
    unfold probeBeta
    apply (div_lt_iff₀ (pow_pos hmpos ell)).mpr
    exact hnum.trans_le (mul_le_mul_of_nonneg_left hpow hd.le)
  refine ⟨m, hmn, hp, hbd.trans hd1, ?_⟩
  have hl : Real.log (probeBeta ell m) ≤ -6 * (E + 2) / c₀ := by
    have := Real.log_le_log hp hbd.le
    simpa only [delta, Real.log_exp] using this
  calc
    _ ≤ (c₀ / 6) * (-6 * (E + 2) / c₀) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by field_simp
lemma sqrt_beta_power_le (beta c₀ E L: ℝ) (b: ℕ)
    (hb : 0 < beta) (hb1 : beta < 1) (hL : 1 ≤ L)
    (hlog : c₀ / 6 * Real.log beta ≤ -(E + 2))
    (hsize : c₀ * Real.log L / 3 ≤ (b : ℝ)) :
    Real.sqrt (beta ^ b) ≤ L ^ (-(E + 2)) := by
  have hlb : Real.log beta < 0 := Real.log_neg hb hb1
  have hlL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hsq : Real.sqrt (beta ^ b) = Real.exp (Real.log beta * (b : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hb.le,
      Real.rpow_def_of_pos hb]
    congr 1
    ring
  rw [hsq, Real.rpow_def_of_pos hLpos]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ Real.log beta * (c₀ * Real.log L / 3) / 2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonpos_left hsize hlb.le) (by norm_num)
    _ = (c₀ / 6 * Real.log beta) * Real.log L := by ring
    _ ≤ -(E + 2) * Real.log L := mul_le_mul_of_nonneg_right hlog hlL
    _ = _ := by ring
lemma probe_power_le (a C: ℝ) (m n: ℕ) (L: ℝ)
    (ha : 1 ≤ a) (hL : 1 ≤ L) (hn : (n : ℝ) ≤ C * Real.log L) :
    a ^ (m * n) ≤ L ^ ((m : ℝ) * C * Real.log a) := by
  have hapos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hapos, Real.rpow_def_of_pos hLpos]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hn
    (mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg ha))
  simpa only [Nat.cast_mul] using (show Real.log a * ((m : ℝ) * (n : ℝ)) ≤
    Real.log L * ((m : ℝ) * C * Real.log a) by nlinarith [h])
lemma three_errors_le (L E: ℝ) (hL: 2 ≤ L) :
    3 * L ^ (-(E + 2)) ≤ L ^ (-E) := by
  have hp : 0 < L := by linarith
  have hLp : 0 ≤ L := hp.le
  have hpow : (3 : ℝ) ≤ L ^ (2 : ℕ) := by nlinarith
  calc
    _ ≤ L ^ (2 : ℕ) * L ^ (-(E + 2)) :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hLp _)
    _ = L ^ (-E) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hp]
      congr 1
      norm_num
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Probe
open Blueprint.Graph
noncomputable section
lemma kernel_cost_power (L q ξ: ℝ) (hL: 1 ≤ L) (hq: 0 < q) (hξ: 0 < ξ) :
    max 1 ((((⌊L ^ q⌋₊ : ℕ) : ℝ) ^ 2 / (L ^ (-ξ))) ^ 2) ≤
      L ^ (4 * q + 2 * ξ) := by
  have hp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hf : ((⌊L ^ q⌋₊ : ℕ) : ℝ) ≤ L ^ q := Nat.floor_le (Real.rpow_nonneg hp.le _)
  have hb : (((⌊L ^ q⌋₊ : ℕ) : ℝ) ^ 2 / (L ^ (-ξ))) ^ 2 ≤
      ((L ^ q) ^ (2 : ℕ) / L ^ (-ξ)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2)
        (Real.rpow_nonneg hp.le _)) 2
  have he : ((L ^ q) ^ (2 : ℕ) / L ^ (-ξ)) ^ (2 : ℕ) =
      L ^ (4 * q + 2 * ξ) := by
    rw [← Real.rpow_natCast (L ^ q) 2, ← Real.rpow_mul hp.le,
      ← Real.rpow_sub hp, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hp.le]
    congr 1
    norm_num
    ring
  apply max_le
  · exact Real.one_le_rpow hL (by positivity)
  · exact hb.trans_eq he
lemma family_cost_power (F: FixedData) (P: PrimeGroups) (J m: ℕ)
    (hj : m ≤ J) (block : P.BigGroup → Bool) (x q h ξ : ℝ)
    (hL : 2 ≤ L x) (hq : 0 < q) (hξ : 0 < ξ)
    (hn : (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * T x) :
    ((probeFamily F P J m hj block ⌊L x ^ q⌋₊ (L x ^ (-h))
      (L x ^ (-ξ))).model 1 0).patternMass ≤
        L x ^ ((m : ℝ) * F.C₀ * Real.log 2 + 4 * q + 2 * ξ + 1) := by
  have hp : 0 < L x := by linarith
  have hL1 : 1 ≤ L x := by linarith
  have hC₀ : 0 < F.C₀ := F.C₀_pos
  have hcost := probeFamily_patternMass_le F P J m hj block ⌊L x ^ q⌋₊
    (L x ^ (-h)) (L x ^ (-ξ)) (Real.rpow_pos_of_pos hp _)
  have hnum := probe_power_le 2 F.C₀ m (Fintype.card P.BigGroup) (L x)
    (by norm_num) hL1 hn
  have hkernel := kernel_cost_power (L x) q ξ hL1 hq hξ
  calc
    _ ≤ ((2 : ℝ) ^ (m * Fintype.card P.BigGroup) + 1) *
        max 1 ((((⌊L x ^ q⌋₊ : ℕ) : ℝ) ^ 2 / L x ^ (-ξ)) ^ 2) := hcost
    _ ≤ (L x ^ ((m : ℝ) * F.C₀ * Real.log 2) + 1) *
        L x ^ (4 * q + 2 * ξ) :=
      mul_le_mul (add_le_add hnum le_rfl) hkernel
        (le_trans zero_le_one (le_max_left ..))
        (by positivity)
    _ ≤ (2 * L x ^ ((m : ℝ) * F.C₀ * Real.log 2)) *
        L x ^ (4 * q + 2 * ξ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hp.le _)
      have hone : 1 ≤ L x ^ ((m : ℝ) * F.C₀ * Real.log 2) :=
        Real.one_le_rpow hL1 (mul_nonneg (by positivity)
          (Real.log_nonneg (by norm_num)))
      linarith
    _ = 2 * L x ^ ((m : ℝ) * F.C₀ * Real.log 2 + 4 * q + 2 * ξ) := by
      rw [mul_assoc, ← Real.rpow_add hp]
      congr 2
      ring
    _ ≤ L x * L x ^ ((m : ℝ) * F.C₀ * Real.log 2 + 4 * q + 2 * ξ) :=
      mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hp.le _)
    _ = _ := by
      rw [Real.rpow_add hp ((m : ℝ) * F.C₀ * Real.log 2 + 4 * q + 2 * ξ) 1,
        Real.rpow_one]
      ring
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open Filter
open scoped Classical
namespace Erdos821.P4Probe
open Blueprint.Graph
noncomputable section
lemma normBound_mono {α: Type*} (mass: α → ℝ) (K: α → α → ℂ)
    {C D : ℝ} (hK : NormBound mass K C) (hCD : C ≤ D) : NormBound mass K D := by
  intro s t f g
  exact (hK s t f g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCD (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
lemma eventual_group_bounds (F: FixedData) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ L x ∧
      ∀ P : PrimeGroups, P.Admissible F x →
        3 ≤ Fintype.card P.BigGroup ∧
        (∀ g, 0 < P.V g) ∧
        (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * T x := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have hT : Tendsto T atTop atTop := Real.tendsto_log_atTop.comp hL
  filter_upwards [hL.eventually_ge_atTop 2, hT.eventually_ge_atTop (3 / F.c₀)] with x hx htx
  refine ⟨hx, ?_⟩
  intro P hP
  have hn : (3 : ℝ) ≤ (Fintype.card P.BigGroup : ℝ) := by
    rw [bigGroup_card]
    calc
      _ = F.c₀ * (3 / F.c₀) := by field_simp [F.c₀_pos.ne']
      _ ≤ F.c₀ * T x := mul_le_mul_of_nonneg_left htx F.c₀_pos.le
      _ ≤ _ := hP.2.2.1
  exact ⟨by exact_mod_cast hn,
    fun g => F.vMin_pos.trans_le (hP.2.2.2.2.1 g).1,
    by simpa only [bigGroup_card] using hP.2.2.2.1⟩
theorem symmetricProbeTask_of_finite (hsym: SymmetricFullComponentTask)
    (hcancel : FiniteProbeCancellationTask) : SymmetricProbeTask := by
  intro hc F E C₄ hE hC₄
  obtain ⟨m, hm, hbpos, hb1, hblog⟩ :=
    exists_small_probe_beta F.ell F.ell_pos F.c₀ E F.c₀_pos hE
  let A : ℝ := E + 2 + (m : ℝ) * F.C₀ * Real.log 3
  have hC₀ : 0 < F.C₀ := F.C₀_pos
  have hA : 0 < A := by
    have : 0 ≤ (m : ℝ) * F.C₀ * Real.log 3 :=
      mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    dsimp [A]
    linarith
  obtain ⟨q, h, ξ, hq, hh, hξ, hcomp⟩ :=
    localComparison_of_estimate F m A C₄ hA hC₄ hc
  let J₀ := m + (m + F.ell) * (m + F.ell - 1)
  let C₁ : ℝ := (m : ℝ) * F.C₀ * Real.log 2 + 4 * q + 2 * ξ + 1
  refine ⟨m, J₀, C₁, q, h, ξ, hq, hh, hξ, ?_⟩
  intro J hJ
  have hmJ : m ≤ J := by dsimp [J₀] at hJ; omega
  have hlarge : (m + F.ell) * (m + F.ell - 1) ≤ J + F.ell := by
    dsimp [J₀] at hJ
    omega
  filter_upwards [hcomp, eventual_group_bounds F] with x hx hbounds
  intro P hP hint
  obtain ⟨hn, hv, hnupper⟩ := hbounds.2 P hP
  obtain ⟨block, hblock⟩ := balanced_block_lower (α := P.BigGroup) hn
  let B := probeFamily F P J m hmJ block ⌊L x ^ q⌋₊ (L x ^ (-h)) (L x ^ (-ξ))
  refine ⟨B, probeFamily_residual F P J m hmJ block _ _ _, ?_, ?_⟩
  · exact family_cost_power F P J m hmJ block x q h ξ hbounds.1 hq hξ hnupper
  · intro θ ζ hζ
    have hB := hcancel hsym F P J m hmJ block ⌊L x ^ q⌋₊
      (L x ^ (-h)) (L x ^ (-ξ)) θ ζ (L x ^ (-A)) hv hm hlarge
      (Real.rpow_nonneg (by linarith [hbounds.1]) _) (hx P hP hint ζ hζ)
    apply normBound_mono _ _ hB
    have hfull (side : Bool) :
        Real.sqrt (probeBeta F.ell m ^
          (Finset.univ.filter (fun g : P.BigGroup => block g = side)).card) ≤
        L x ^ (-(E + 2)) := by
      apply sqrt_beta_power_le _ F.c₀ E _ _ hbpos hb1
        (by linarith [hbounds.1]) hblog
      calc
        _ ≤ (Fintype.card P.BigGroup : ℝ) / 3 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          simpa only [bigGroup_card, T] using hP.2.2.1
        _ ≤ _ := hblock side
    have herr : (3 : ℝ) ^ (m * Fintype.card P.BigGroup) * L x ^ (-A) ≤
        L x ^ (-(E + 2)) := by
      have hpow := probe_power_le 3 F.C₀ m (Fintype.card P.BigGroup) (L x)
        (by norm_num) (by linarith [hbounds.1]) hnupper
      calc
        _ ≤ L x ^ ((m : ℝ) * F.C₀ * Real.log 3) * L x ^ (-A) :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by linarith [hbounds.1]) _)
        _ = _ := by
          rw [← Real.rpow_add (by linarith [hbounds.1] : 0 < L x)]
          congr 1
          dsimp [A]
          ring
    have hsum := add_le_add (add_le_add (hfull false) (hfull true)) herr
    exact hsum.trans (by
      convert three_errors_le (L x) E hbounds.1 using 1; ring)
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Probe
noncomputable section
variable {ι: Type*} [Fintype ι] {α: ι → Type*} [∀ i, Fintype (α i)]
abbrev ProductSample (α: ι → Type*) := ∀ i, α i
def productWeight (w: ∀ i, α i → ℝ) (x: ProductSample α): ℝ := ∏ i, w i (x i)
def mixCoords (S: Finset ι) (x y: ProductSample α): ProductSample α :=
  fun i => if i ∈ S then y i else x i
def productAverage (w: ∀ i, α i → ℝ) (S: Finset ι)
    (f : ProductSample α → ℂ) (x : ProductSample α) : ℂ :=
  ∑ y, (productWeight w y : ℂ) * f (mixCoords S x y)
omit [Fintype ι] [(i : ι) → Fintype (α i)] in
lemma mixCoords_involution (S: Finset ι) (x y: ProductSample α) :
    mixCoords S (mixCoords S x y) (mixCoords S y x) = x := by
  funext i
  by_cases hi : i ∈ S <;> simp [mixCoords, hi]
def swapCoords (S: Finset ι) :
    ProductSample α × ProductSample α ≃ ProductSample α × ProductSample α where
  toFun z := (mixCoords S z.1 z.2, mixCoords S z.2 z.1)
  invFun z := (mixCoords S z.1 z.2, mixCoords S z.2 z.1)
  left_inv z := by ext <;> simp only [mixCoords_involution]
  right_inv z := by ext <;> simp only [mixCoords_involution]
omit [(i : ι) → Fintype (α i)] in
lemma productWeight_swap (w: ∀ i, α i → ℝ) (S: Finset ι)
    (x y : ProductSample α) :
    productWeight w (mixCoords S x y) * productWeight w (mixCoords S y x) =
      productWeight w x * productWeight w y := by
  unfold productWeight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [mixCoords, hi, mul_comm]
lemma productWeight_total (w: ∀ i, α i → ℝ) (hsum: ∀ i, ∑ a, w i a = 1) :
    ∑ x : ProductSample α, productWeight w x = 1 := by
  change (∑ x : ProductSample α, ∏ i, w i (x i)) = 1
  trans ∏ i, ∑ a : α i, w i a
  · exact (Fintype.prod_sum w).symm
  · simp only [hsum, Finset.prod_const_one]
omit [Fintype ι] [(i : ι) → Fintype (α i)] in
lemma mixCoords_union (A B: Finset ι) (x y z: ProductSample α) :
    mixCoords B (mixCoords A x y) z = mixCoords (A ∪ B) x (mixCoords B y z) := by
  funext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [mixCoords, ha, hb]
lemma productAverage_union (w: ∀ i, α i → ℝ) (hsum: ∀ i, ∑ a, w i a = 1)
    (A B : Finset ι) (f : ProductSample α → ℂ) (x : ProductSample α) :
    productAverage w A (productAverage w B f) x = productAverage w (A ∪ B) f x := by
  have htotal : ∑ y : ProductSample α, (productWeight w y : ℂ) = 1 := by
    exact_mod_cast productWeight_total w hsum
  let H : ProductSample α × ProductSample α → ℂ := fun z =>
    (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) * f (mixCoords (A ∪ B) x z.1)
  have heq : (∑ y : ProductSample α, ∑ z : ProductSample α,
      (productWeight w y : ℂ) * (productWeight w z : ℂ) *
        f (mixCoords B (mixCoords A x y) z)) = ∑ z, H z := by
    rw [← Fintype.sum_prod_type (fun z : ProductSample α × ProductSample α =>
      (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) *
        f (mixCoords B (mixCoords A x z.1) z.2))]
    apply Fintype.sum_equiv (swapCoords B)
    intro z
    dsimp [H, swapCoords]
    rw [mixCoords_union]
    have hw : (productWeight w (mixCoords B z.1 z.2) : ℂ) *
        (productWeight w (mixCoords B z.2 z.1) : ℂ) =
        (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) := by
      exact_mod_cast productWeight_swap w B z.1 z.2
    rw [hw]
  unfold productAverage
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [heq, Fintype.sum_prod_type]
  dsimp [H]
  apply Finset.sum_congr rfl
  intro y _
  calc
    (∑ z : ProductSample α, (productWeight w y : ℂ) * (productWeight w z : ℂ) *
        f (mixCoords (A ∪ B) x y)) =
      (productWeight w y : ℂ) * f (mixCoords (A ∪ B) x y) *
        ∑ z : ProductSample α, (productWeight w z : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by rw [htotal, mul_one]
lemma productAverage_duality (w: ∀ i, α i → ℝ) (S: Finset ι)
    (f g : ProductSample α → ℂ) :
    (∑ x, (productWeight w x : ℂ) * star (f x) * productAverage w S g x) =
      ∑ x, (productWeight w x : ℂ) * star (productAverage w S f x) * g x := by
  let R : ProductSample α × ProductSample α → ℂ := fun z =>
    (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) *
      star (f (mixCoords S z.1 z.2)) * g z.1
  have heq : (∑ x : ProductSample α, ∑ y : ProductSample α,
      (productWeight w x : ℂ) * (productWeight w y : ℂ) *
        star (f x) * g (mixCoords S x y)) = ∑ z, R z := by
    rw [← Fintype.sum_prod_type (fun z : ProductSample α × ProductSample α =>
      (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) *
        star (f z.1) * g (mixCoords S z.1 z.2))]
    apply Fintype.sum_equiv (swapCoords S)
    intro z
    dsimp [R, swapCoords]
    rw [mixCoords_involution]
    have hw : (productWeight w (mixCoords S z.1 z.2) : ℂ) *
        (productWeight w (mixCoords S z.2 z.1) : ℂ) =
        (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) := by
      exact_mod_cast productWeight_swap w S z.1 z.2
    rw [hw]
  unfold productAverage
  simp_rw [Finset.mul_sum]
  have hleft : (∑ x : ProductSample α, ∑ y : ProductSample α,
      (productWeight w x : ℂ) * star (f x) *
        ((productWeight w y : ℂ) * g (mixCoords S x y))) =
      ∑ x : ProductSample α, ∑ y : ProductSample α,
        (productWeight w x : ℂ) * (productWeight w y : ℂ) *
          star (f x) * g (mixCoords S x y) := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hleft, heq, Fintype.sum_prod_type]
  simp only [R, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Probe
noncomputable section
variable {ι: Type*} [Fintype ι] {α: ι → Type*} [∀ i, Fintype (α i)]
def productPair (w: ∀ i, α i → ℝ) (f g: ProductSample α → ℂ): ℂ :=
  ∑ x, (productWeight w x : ℂ) * star (f x) * g x
def productSqNorm (w: ∀ i, α i → ℝ) (f: ProductSample α → ℂ): ℝ :=
  ∑ x, productWeight w x * ‖f x‖ ^ 2
lemma productPair_self_re (w: ∀ i, α i → ℝ) (f: ProductSample α → ℂ) :
    (productPair w f f).re = productSqNorm w f := by
  unfold productPair productSqNorm
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_assoc, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  simpa only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add, Complex.normSq_apply] using Complex.normSq_eq_norm_sq (f x)
lemma productPair_sub_sub (w: ∀ i, α i → ℝ) (f g: ProductSample α → ℂ) :
    productPair w (fun x => f x - g x) (fun x => f x - g x) =
      productPair w f f - productPair w f g - productPair w g f + productPair w g g := by
  unfold productPair
  simp only [star_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring
lemma productAverage_idempotent (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (S : Finset ι) (f : ProductSample α → ℂ) :
    productAverage w S (productAverage w S f) = productAverage w S f := by
  funext x
  simpa only [Finset.union_self] using productAverage_union w hsum S S f x
lemma productAverage_pair_self (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (S : Finset ι) (f : ProductSample α → ℂ) :
    productPair w f (productAverage w S f) =
      productPair w (productAverage w S f) (productAverage w S f) := by
  have h := productAverage_duality w S f (productAverage w S f)
  rw [productAverage_idempotent w hsum S f] at h
  exact h
lemma productAverage_energy_split (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (S : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (fun x => f x - productAverage w S f x) +
        productSqNorm w (productAverage w S f) = productSqNorm w f := by
  have hfg := productAverage_pair_self w hsum S f
  have hgf : productPair w (productAverage w S f) f =
      productPair w (productAverage w S f) (productAverage w S f) := by
    exact (productAverage_duality w S f f).symm.trans hfg
  have h := productPair_sub_sub w f (productAverage w S f)
  rw [hfg, hgf] at h
  have hre := congrArg Complex.re h
  simp only [productPair_self_re, Complex.sub_re, Complex.add_re] at hre
  linarith
lemma productSqNorm_nonneg (w: ∀ i, α i → ℝ) (hw: ∀ i a, 0 ≤ w i a)
    (f : ProductSample α → ℂ) : 0 ≤ productSqNorm w f := by
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg _ (sq_nonneg _)
  exact Finset.prod_nonneg (fun i _ => hw i (x i))
lemma productAverage_sqNorm_le (w: ∀ i, α i → ℝ) (hw: ∀ i a, 0 ≤ w i a)
    (hsum : ∀ i, ∑ a, w i a = 1) (S : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (productAverage w S f) ≤ productSqNorm w f := by
  have he := productAverage_energy_split w hsum S f
  have hn := productSqNorm_nonneg w hw (fun x => f x - productAverage w S f x)
  linarith
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Probe
noncomputable section
variable {ι: Type*} [Fintype ι] {α: ι → Type*} [∀ i, Fintype (α i)]
lemma productAverage_empty (w: ∀ i, α i → ℝ) (hsum: ∀ i, ∑ a, w i a = 1)
    (f : ProductSample α → ℂ) : productAverage w ∅ f = f := by
  funext x
  have ht : ∑ y : ProductSample α, (productWeight w y : ℂ) = 1 := by
    exact_mod_cast productWeight_total w hsum
  have hm (y : ProductSample α) : mixCoords (∅ : Finset ι) x y = x := by
    funext i
    simp [mixCoords]
  simp only [productAverage, hm]
  rw [← Finset.sum_mul, ht, one_mul]
lemma productAverage_sum {β: Type*} (w: ∀ i, α i → ℝ) (S: Finset ι)
    (V : Finset β) (c : β → ℂ) (f : β → ProductSample α → ℂ) (x : ProductSample α) :
    productAverage w S (fun y => ∑ v ∈ V, c v * f v y) x =
      ∑ v ∈ V, c v * productAverage w S (f v) x := by
  unfold productAverage
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro y _
  ring
def productFull (w: ∀ i, α i → ℝ) (I: Finset ι)
    (f : ProductSample α → ℂ) (x : ProductSample α) : ℂ :=
  ∑ U ∈ I.powerset, (-1 : ℂ) ^ U.card * productAverage w U f x
lemma productFull_empty (w: ∀ i, α i → ℝ) (hsum: ∀ i, ∑ a, w i a = 1)
    (f : ProductSample α → ℂ) : productFull w ∅ f = f := by
  funext x
  simp only [productFull, Finset.powerset_empty, Finset.sum_singleton,
    Finset.card_empty, pow_zero, one_mul, productAverage_empty w hsum f]
lemma productFull_insert (w: ∀ i, α i → ℝ) (hsum: ∀ i, ∑ a, w i a = 1)
    (I : Finset ι) (i : ι) (hi : i ∉ I) (f : ProductSample α → ℂ) :
    productFull w (insert i I) f =
      fun x => productFull w I f x - productAverage w {i} (productFull w I f) x := by
  funext x
  unfold productFull
  rw [Finset.sum_powerset_insert hi, productAverage_sum]
  have ht : (∑ U ∈ I.powerset, (-1 : ℂ) ^ (insert i U).card *
      productAverage w (insert i U) f x) =
      -(∑ U ∈ I.powerset, (-1 : ℂ) ^ U.card *
        productAverage w {i} (productAverage w U f) x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro U hU
    have hiU : i ∉ U := fun h => hi (Finset.mem_powerset.mp hU h)
    rw [Finset.card_insert_of_notMem hiU,
      productAverage_union w hsum {i} U, Finset.singleton_union, pow_succ]
    ring
  rw [ht]
  ring
lemma productFull_average_commute (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I S : Finset ι) (f : ProductSample α → ℂ) :
    productFull w I (productAverage w S f) = productAverage w S (productFull w I f) := by
  funext x
  unfold productFull
  rw [productAverage_sum]
  apply Finset.sum_congr rfl
  intro U _
  rw [productAverage_union w hsum U S, productAverage_union w hsum S U,
    Finset.union_comm]
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Probe
noncomputable section
variable {ι: Type*} [Fintype ι] {α: ι → Type*} [∀ i, Fintype (α i)]
lemma productAverage_sub (w: ∀ i, α i → ℝ) (S: Finset ι)
    (f g : ProductSample α → ℂ) :
    productAverage w S (fun x => f x - g x) =
      fun x => productAverage w S f x - productAverage w S g x := by
  funext x
  simp only [productAverage, mul_sub, Finset.sum_sub_distrib]
lemma productAverage_zero (w: ∀ i, α i → ℝ) (S: Finset ι) :
    productAverage w S (fun _ : ProductSample α => 0) = (fun _ => 0) := by
  funext x
  simp [productAverage]
lemma productFull_mean_zero (w: ∀ i, α i → ℝ) (hsum: ∀ i, ∑ a, w i a = 1)
    (I : Finset ι) (i : ι) (hi : i ∈ I) (f : ProductSample α → ℂ) :
    productAverage w {i} (productFull w I f) = (fun _ => 0) := by
  rw [← Finset.insert_erase hi, productFull_insert w hsum (I.erase i) i (by simp)]
  rw [productAverage_sub, productAverage_idempotent w hsum {i}]
  funext x
  simp
lemma productFull_average_subset_zero (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I U : Finset ι) (hU : U ⊆ I)
    (hn : U.Nonempty) (f : ProductSample α → ℂ) :
    productAverage w U (productFull w I f) = (fun _ => 0) := by
  obtain ⟨i, hi⟩ := hn
  have hu : U ∪ {i} = U := by
    apply Finset.union_eq_left.mpr
    simpa only [Finset.singleton_subset_iff] using hi
  have h : productAverage w U (productAverage w {i} (productFull w I f)) =
      productAverage w U (productFull w I f) := by
    funext x
    rw [productAverage_union w hsum U {i}, hu]
  rw [productFull_mean_zero w hsum I i (hU hi), productAverage_zero] at h
  exact h.symm
lemma productFull_idempotent (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I : Finset ι) (f : ProductSample α → ℂ) :
    productFull w I (productFull w I f) = productFull w I f := by
  funext x
  change (∑ U ∈ I.powerset, (-1 : ℂ) ^ U.card *
    productAverage w U (productFull w I f) x) = _
  rw [Finset.sum_eq_single ∅]
  · simp only [Finset.card_empty, pow_zero, one_mul, productAverage_empty w hsum]
  · intro U hU hne
    rw [productFull_average_subset_zero w hsum I U (Finset.mem_powerset.mp hU)
      (Finset.nonempty_iff_ne_empty.mpr hne), mul_zero]
  · simp
lemma productFull_duality (w: ∀ i, α i → ℝ) (I: Finset ι)
    (f g : ProductSample α → ℂ) :
    productPair w f (productFull w I g) = productPair w (productFull w I f) g := by
  unfold productPair productFull
  simp only [star_sum, star_mul, star_pow, star_neg, star_one]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := I.powerset),
    Finset.sum_comm (s := Finset.univ) (t := I.powerset)]
  apply Finset.sum_congr rfl
  intro U _
  have h := productAverage_duality w U f g
  have hleft : (∑ x : ProductSample α,
      (productWeight w x : ℂ) * star (f x) *
        ((-1 : ℂ) ^ U.card * productAverage w U g x)) =
      (-1 : ℂ) ^ U.card *
        ∑ x, (productWeight w x : ℂ) * star (f x) * productAverage w U g x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hright : (∑ x : ProductSample α,
      (productWeight w x : ℂ) *
        (star (productAverage w U f x) * (-1 : ℂ) ^ U.card) * g x) =
      (-1 : ℂ) ^ U.card *
        ∑ x, (productWeight w x : ℂ) * star (productAverage w U f x) * g x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hleft, hright, h]
lemma productFull_pair_self (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I : Finset ι) (f : ProductSample α → ℂ) :
    productPair w f (productFull w I f) =
      productPair w (productFull w I f) (productFull w I f) := by
  have h := productFull_duality w I f (productFull w I f)
  rw [productFull_idempotent w hsum I f] at h
  exact h
lemma productFull_energy_split (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (fun x => f x - productFull w I f x) +
        productSqNorm w (productFull w I f) = productSqNorm w f := by
  have hfg := productFull_pair_self w hsum I f
  have hgf : productPair w (productFull w I f) f =
      productPair w (productFull w I f) (productFull w I f) :=
    (productFull_duality w I f f).symm.trans hfg
  have h := productPair_sub_sub w f (productFull w I f)
  rw [hfg, hgf] at h
  have hre := congrArg Complex.re h
  simp only [productPair_self_re, Complex.sub_re, Complex.add_re] at hre
  linarith
lemma productFull_complement_sqNorm_le (w: ∀ i, α i → ℝ) (hw: ∀ i a, 0 ≤ w i a)
    (hsum : ∀ i, ∑ a, w i a = 1) (I : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (fun x => f x - productFull w I f x) ≤ productSqNorm w f := by
  have he := productFull_energy_split w hsum I f
  have hn := productSqNorm_nonneg w hw (productFull w I f)
  linarith
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Probe
noncomputable section
variable {ι: Type*} [Fintype ι] {α: ι → Type*} [∀ i, Fintype (α i)]
def productAnova (w: ∀ i, α i → ℝ) (I S: Finset ι)
    (f : ProductSample α → ℂ) : ProductSample α → ℂ :=
  productFull w S (productAverage w (I \ S) f)
lemma productAnova_empty (w: ∀ i, α i → ℝ) (hsum: ∀ i, ∑ a, w i a = 1)
    (f : ProductSample α → ℂ) : productAnova w ∅ ∅ f = f := by
  rw [productAnova, Finset.sdiff_empty, productAverage_empty w hsum,
    productFull_empty w hsum]
lemma productAnova_insert_unselected (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I S : Finset ι) (i : ι)
    (hi : i ∉ I) (hS : S ⊆ I) (f : ProductSample α → ℂ) :
    productAnova w (insert i I) S f = productAverage w {i} (productAnova w I S f) := by
  have hiS : i ∉ S := fun h => hi (hS h)
  have hdiff : insert i I \ S = {i} ∪ (I \ S) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [hi, hiS]
    · simp [hj]
  have havg : productAverage w (insert i I \ S) f =
      productAverage w {i} (productAverage w (I \ S) f) := by
    funext x
    rw [productAverage_union w hsum {i} (I \ S), hdiff]
  unfold productAnova
  rw [havg, productFull_average_commute w hsum S {i}]
lemma productAnova_insert_selected (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I S : Finset ι) (i : ι)
    (hi : i ∉ I) (hS : S ⊆ I) (f : ProductSample α → ℂ) :
    productAnova w (insert i I) (insert i S) f =
      fun x => productAnova w I S f x - productAverage w {i} (productAnova w I S f) x := by
  have hiS : i ∉ S := fun h => hi (hS h)
  have hdiff : insert i I \ insert i S = I \ S := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [hi, hiS]
    · simp [hj]
  unfold productAnova
  rw [hdiff, productFull_insert w hsum S i hiS]
lemma productAnova_energy (w: ∀ i, α i → ℝ) (hsum: ∀ i, ∑ a, w i a = 1)
    (I : Finset ι) (f : ProductSample α → ℂ) :
    (∑ S ∈ I.powerset, productSqNorm w (productAnova w I S f)) = productSqNorm w f := by
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.powerset_empty, Finset.sum_singleton, productAnova_empty w hsum]
  | @insert i I hi hI =>
      rw [Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
      trans ∑ S ∈ I.powerset, productSqNorm w (productAnova w I S f)
      · apply Finset.sum_congr rfl
        intro S hS
        rw [productAnova_insert_unselected w hsum I S i hi (Finset.mem_powerset.mp hS),
          productAnova_insert_selected w hsum I S i hi (Finset.mem_powerset.mp hS)]
        have he := productAverage_energy_split w hsum {i} (productAnova w I S f)
        linarith
      · exact hI
lemma productAnova_mean_zero (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I S : Finset ι) (i : ι)
    (hi : i ∈ S) (f : ProductSample α → ℂ) :
    productAverage w {i} (productAnova w I S f) = (fun _ => 0) :=
  productFull_mean_zero w hsum S i hi _
lemma productAnova_independent (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I S : Finset ι) (i : ι)
    (hi : i ∈ I) (hiS : i ∉ S) (f : ProductSample α → ℂ) :
    productAverage w {i} (productAnova w I S f) = productAnova w I S f := by
  have hin : i ∈ I \ S := Finset.mem_sdiff.mpr ⟨hi, hiS⟩
  have hu : {i} ∪ (I \ S) = I \ S := by
    apply Finset.union_eq_right.mpr
    simpa only [Finset.singleton_subset_iff] using hin
  unfold productAnova
  rw [← productFull_average_commute w hsum S {i}]
  congr 1
  funext x
  rw [productAverage_union w hsum {i} (I \ S), hu]
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Probe
noncomputable section
variable {ι: Type*} [Fintype ι] {α: ι → Type*} [∀ i, Fintype (α i)]
lemma productFull_zero (w: ∀ i, α i → ℝ) (I: Finset ι) :
    productFull w I (fun _ : ProductSample α => 0) = (fun _ => 0) := by
  funext x
  simp [productFull, productAverage]
lemma productFull_anova_eq (w: ∀ i, α i → ℝ) (hsum: ∀ i, ∑ a, w i a = 1)
    (I S : Finset ι) (hIS : I ⊆ S) (f : ProductSample α → ℂ) :
    productFull w I (productAnova w Finset.univ S f) = productAnova w Finset.univ S f := by
  induction I using Finset.induction_on with
  | empty => exact productFull_empty w hsum _
  | @insert i I hi hI =>
      have hiS : i ∈ S := hIS (Finset.mem_insert_self _ _)
      have hIS' : I ⊆ S := fun j hj => hIS (Finset.mem_insert_of_mem hj)
      rw [productFull_insert w hsum I i hi, hI hIS',
        productAnova_mean_zero w hsum Finset.univ S i hiS]
      funext x
      simp
lemma productFull_anova_zero (w: ∀ i, α i → ℝ) (hsum: ∀ i, ∑ a, w i a = 1)
    (I S : Finset ι) (hIS : ¬I ⊆ S) (f : ProductSample α → ℂ) :
    productFull w I (productAnova w Finset.univ S f) = (fun _ => 0) := by
  obtain ⟨i, hiI, hiS⟩ := Finset.not_subset.mp hIS
  calc
    _ = productFull w I (productAverage w {i} (productAnova w Finset.univ S f)) := by
      rw [productAnova_independent w hsum Finset.univ S i (Finset.mem_univ _) hiS]
    _ = productAverage w {i} (productFull w I (productAnova w Finset.univ S f)) :=
      productFull_average_commute w hsum I {i} _
    _ = _ := productFull_mean_zero w hsum I i hiI _
lemma productAverage_anova_eq (w: ∀ i, α i → ℝ) (hsum: ∀ i, ∑ a, w i a = 1)
    (A S : Finset ι) (hAS : Disjoint A S) (f : ProductSample α → ℂ) :
    productAverage w A (productAnova w Finset.univ S f) = productAnova w Finset.univ S f := by
  induction A using Finset.induction_on with
  | empty => exact productAverage_empty w hsum _
  | @insert i A hi hA =>
      have hiS : i ∉ S := fun h => Finset.disjoint_left.mp hAS
        (Finset.mem_insert_self _ _) h
      have hAS' : Disjoint A S := hAS.mono_left (Finset.subset_insert _ _)
      have havg : productAverage w (insert i A) (productAnova w Finset.univ S f) =
          productAverage w {i} (productAverage w A (productAnova w Finset.univ S f)) := by
        funext x
        rw [productAverage_union w hsum {i} A, Finset.singleton_union]
      rw [havg, hA hAS']
      exact productAnova_independent w hsum Finset.univ S i (Finset.mem_univ _) hiS f
lemma productAverage_anova_zero (w: ∀ i, α i → ℝ) (hsum: ∀ i, ∑ a, w i a = 1)
    (A S : Finset ι) (hAS : ¬Disjoint A S) (f : ProductSample α → ℂ) :
    productAverage w A (productAnova w Finset.univ S f) = (fun _ => 0) := by
  obtain ⟨i, hiA, hiS⟩ := Finset.not_disjoint_iff.mp hAS
  have hu : A ∪ {i} = A := by
    apply Finset.union_eq_left.mpr
    simpa only [Finset.singleton_subset_iff] using hiA
  have havg : productAverage w A (productAverage w {i} (productAnova w Finset.univ S f)) =
      productAverage w A (productAnova w Finset.univ S f) := by
    funext x
    rw [productAverage_union w hsum A {i}, hu]
  rw [productAnova_mean_zero w hsum Finset.univ S i hiS, productAverage_zero] at havg
  exact havg.symm
lemma productFull_sum {β: Type*} (w: ∀ i, α i → ℝ) (I: Finset ι)
    (V : Finset β) (c : β → ℂ) (f : β → ProductSample α → ℂ) (x : ProductSample α) :
    productFull w I (fun y => ∑ v ∈ V, c v * f v y) x =
      ∑ v ∈ V, c v * productFull w I (f v) x := by
  unfold productFull
  simp_rw [productAverage_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := I.powerset) (t := V)]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro U _
  ring
lemma productFull_full_commute (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I S : Finset ι) (f : ProductSample α → ℂ) :
    productFull w I (productFull w S f) = productFull w S (productFull w I f) := by
  funext x
  change productFull w I
    (fun y => ∑ U ∈ S.powerset, (-1 : ℂ) ^ U.card * productAverage w U f y) x = _
  rw [productFull_sum]
  change (∑ U ∈ S.powerset, (-1 : ℂ) ^ U.card *
    productFull w I (productAverage w U f) x) =
      ∑ U ∈ S.powerset, (-1 : ℂ) ^ U.card * productAverage w U (productFull w I f) x
  apply Finset.sum_congr rfl
  intro U _
  rw [productFull_average_commute w hsum I U]
lemma productAverage_commute (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I S : Finset ι) (f : ProductSample α → ℂ) :
    productAverage w I (productAverage w S f) = productAverage w S (productAverage w I f) := by
  funext x
  rw [productAverage_union w hsum I S, productAverage_union w hsum S I,
    Finset.union_comm]
def productProbeProjection (w: ∀ i, α i → ℝ) (tail I: Finset ι)
    (f : ProductSample α → ℂ) : ProductSample α → ℂ :=
  productFull w I (productAverage w tail f)
lemma productAnova_probe_commute (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (tail I S : Finset ι) (f : ProductSample α → ℂ) :
    productAnova w Finset.univ S (productProbeProjection w tail I f) =
      productProbeProjection w tail I (productAnova w Finset.univ S f) := by
  unfold productAnova productProbeProjection
  rw [← productFull_average_commute w hsum I (Finset.univ \ S),
    productFull_full_commute w hsum S I,
    productAverage_commute w hsum (Finset.univ \ S) tail,
    productFull_average_commute w hsum S tail]
lemma productAnova_probe_selector (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (tail I S : Finset ι) (f : ProductSample α → ℂ) :
    productAnova w Finset.univ S (productProbeProjection w tail I f) =
      if I ⊆ S ∧ Disjoint tail S then productAnova w Finset.univ S f else (fun _ => 0) := by
  rw [productAnova_probe_commute w hsum tail I S]
  unfold productProbeProjection
  by_cases ht : Disjoint tail S
  · rw [productAverage_anova_eq w hsum tail S ht]
    by_cases hI : I ⊆ S
    · rw [productFull_anova_eq w hsum I S hI]
      simp [hI, ht]
    · rw [productFull_anova_zero w hsum I S hI]
      simp [hI]
  · rw [productAverage_anova_zero w hsum tail S ht, productFull_zero]
    simp [ht]
lemma productProbeProjection_energy (w: ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (tail I : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (productProbeProjection w tail I f) =
      ∑ S ∈ (Finset.univ : Finset ι).powerset,
        if I ⊆ S ∧ Disjoint tail S then productSqNorm w (productAnova w Finset.univ S f) else 0 := by
  rw [← productAnova_energy w hsum Finset.univ (productProbeProjection w tail I f)]
  apply Finset.sum_congr rfl
  intro S _
  rw [productAnova_probe_selector w hsum tail I S]
  split_ifs
  · rfl
  · simp [productSqNorm]
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Probe
noncomputable section
variable {s M: ℕ} {α: Fin s → Type} [∀ g, Fintype (α g)]
abbrev RowSite (s M: ℕ) := Fin s × Fin M
abbrev FlatAlphabet (α: Fin s → Type) (M: ℕ): RowSite s M → Type := fun z => α z.1
local instance rowSiteDecidableEq (s M : ℕ) : DecidableEq (RowSite s M) := Classical.decEq _
def flattenRows: ProbeSample α M ≃ ProductSample (FlatAlphabet α M) where
  toFun x := fun z => x z.1 z.2
  invFun x := fun g i => x (g, i)
  left_inv _ := rfl
  right_inv _ := rfl
def flatWeight (w: ∀ g, α g → ℝ): ∀ z: RowSite s M, FlatAlphabet α M z → ℝ :=
  fun z => w z.1
omit [(g : Fin s) → Fintype (α g)] in
lemma flatWeight_eq (w: ∀ g, α g → ℝ) (x: ProbeSample α M) :
    productWeight (flatWeight w) (flattenRows x) = sampleWeight w x := by
  exact Fintype.prod_prod_type (fun z : RowSite s M => w z.1 (x z.1 z.2))
lemma flatSqNorm_eq (w: ∀ g, α g → ℝ) (f: ProbeSample α M → ℂ) :
    productSqNorm (flatWeight w) (fun x => f (flattenRows.symm x)) = sampleSqNorm w f := by
  unfold productSqNorm sampleSqNorm
  symm
  apply Fintype.sum_equiv flattenRows
  intro x
  rw [flatWeight_eq]
  simp [flattenRows]
omit [(g : Fin s) → Fintype (α g)] in
lemma flat_replace (I: Finset (RowSite s M)) (x y: ProbeSample α M) :
    flattenRows.symm (mixCoords I (flattenRows x) (flattenRows y)) = replaceCoords I x y := by
  funext g i
  by_cases hi : (g, i) ∈ I <;> simp [flattenRows, mixCoords, replaceCoords, hi]
lemma flat_average (w: ∀ g, α g → ℝ) (I: Finset (RowSite s M))
    (f : ProbeSample α M → ℂ) (x : ProbeSample α M) :
    productAverage (flatWeight w) I (fun y => f (flattenRows.symm y)) (flattenRows x) =
      averageCoords w I f x := by
  unfold productAverage averageCoords
  symm
  apply Fintype.sum_equiv flattenRows
  intro y
  simp only [flatWeight_eq, flat_replace]
lemma flat_fullProbe (w: ∀ g, α g → ℝ) (hsum: ∀ g, ∑ a, w g a = 1)
    (tail I : Finset (RowSite s M)) (f : ProbeSample α M → ℂ) (x : ProbeSample α M) :
    productProbeProjection (flatWeight w) tail I (fun y => f (flattenRows.symm y)) (flattenRows x) =
      fullProbeComponent w tail I f x := by
  unfold productProbeProjection productFull fullProbeComponent
  apply Finset.sum_congr rfl
  intro U _
  rw [productAverage_union (flatWeight w) (fun z => hsum z.1) U tail]
  rw [Finset.union_comm U tail, flat_average]
  congr!
lemma flat_fullProbe_energy (w: ∀ g, α g → ℝ) (hsum: ∀ g, ∑ a, w g a = 1)
    (tail I : Finset (RowSite s M)) (f : ProbeSample α M → ℂ) :
    sampleSqNorm w (fullProbeComponent w tail I f) =
      ∑ S ∈ (Finset.univ : Finset (RowSite s M)).powerset,
        if I ⊆ S ∧ Disjoint tail S then
          productSqNorm (flatWeight w)
            (productAnova (flatWeight w) Finset.univ S (fun y => f (flattenRows.symm y))) else 0 := by
  have hfun : (fun y => fullProbeComponent w tail I f (flattenRows.symm y)) =
      productProbeProjection (flatWeight w) tail I (fun y => f (flattenRows.symm y)) := by
    funext y
    have h := flat_fullProbe w hsum tail I f (flattenRows.symm y)
    simpa only [Equiv.apply_symm_apply] using h.symm
  rw [← flatSqNorm_eq, hfun]
  convert productProbeProjection_energy (flatWeight w) (fun z => hsum z.1) tail I
    (fun y => f (flattenRows.symm y)) using 1
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Probe
noncomputable section
def rowPermutation (s M: ℕ) (π: Fin s → Equiv.Perm (Fin M)) :
    Equiv.Perm (Fin s × Fin M) where
  toFun z := (z.1, π z.1 z.2)
  invFun z := (z.1, (π z.1).symm z.2)
  left_inv z := by simp
  right_inv z := by simp
def ProbeCountingTask: Prop :=
  ∀ (s J ell m : ℕ) (block : Finset (Fin s))
    (E : Finset (Fin s × Fin (J + ell)) → ℝ),
    1 ≤ m → 1 ≤ ell → m ≤ J →
    (m + ell) * (m + ell - 1) ≤ J + ell →
    (∀ S, 0 ≤ E S) →
    (∀ (π : Fin s → Equiv.Perm (Fin (J + ell))) S,
      E (S.map (rowPermutation s (J + ell) π).toEmbedding) = E S) →
    let tail := Finset.univ.filter (fun z : Fin s × Fin (J + ell) => J ≤ z.2.val)
    let I := Finset.univ.filter
      (fun z : Fin s × Fin (J + ell) => z.1 ∈ block ∧ z.2.val < m)
    (∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset,
      if I ⊆ S ∧ Disjoint tail S then E S else 0) ≤
        (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          ∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset, E S
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Probe
noncomputable section
local instance invariantSiteDecidableEq (s M : ℕ) : DecidableEq (RowSite s M) := Classical.decEq _
def RowAnovaInvariantTask: Prop :=
  ∀ (s M : ℕ) (α : Fin s → Type) [∀ g, Fintype (α g)]
    (w : ∀ g, α g → ℝ) (f : ProbeSample α M → ℂ),
    (∀ (π : Fin s → Equiv.Perm (Fin M)) x,
      f (fun g i => x g (π g i)) = f x) →
    ∀ (π : Fin s → Equiv.Perm (Fin M)) (S : Finset (RowSite s M)),
      productSqNorm (flatWeight w)
        (productAnova (flatWeight w) Finset.univ
          (S.map (rowPermutation s M π).toEmbedding) (fun y => f (flattenRows.symm y))) =
      productSqNorm (flatWeight w)
        (productAnova (flatWeight w) Finset.univ S (fun y => f (flattenRows.symm y)))
set_option maxHeartbeats 1000000 in
theorem symmetricFullComponentTask_of_counting (hcount: ProbeCountingTask)
    (hinv : RowAnovaInvariantTask) : SymmetricFullComponentTask := by
  intro s J ell m α _ w block f hw hsum hm hell hmJ hM hsym
  let E : Finset (RowSite s (J + ell)) → ℝ := fun S =>
    productSqNorm (flatWeight w)
      (productAnova (flatWeight w) Finset.univ S (fun y => f (flattenRows.symm y)))
  have hE : ∀ S, 0 ≤ E S := fun S =>
    productSqNorm_nonneg (flatWeight w) (fun z a => hw z.1 a) _
  have hEinv : ∀ (π : Fin s → Equiv.Perm (Fin (J + ell))) S,
      E (S.map (rowPermutation s (J + ell) π).toEmbedding) = E S :=
    hinv s (J + ell) α w f hsym
  have hc := hcount s J ell m block E hm hell hmJ hM hE hEinv
  dsimp only at hc ⊢
  rw [flat_fullProbe_energy w hsum]
  have ht : (∑ S ∈ (Finset.univ : Finset (RowSite s (J + ell))).powerset, E S) =
      sampleSqNorm w f := by
    rw [show (∑ S ∈ (Finset.univ : Finset (RowSite s (J + ell))).powerset, E S) =
      productSqNorm (flatWeight w) (fun y => f (flattenRows.symm y)) from
        productAnova_energy (flatWeight w) (fun z => hsum z.1) Finset.univ _, flatSqNorm_eq]
  rw [ht] at hc
  convert hc using 1; congr! 2
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Count
noncomputable section
abbrev RowFamily (s M: ℕ) := Fin s → Finset (Fin M)
def rowsToFinset {s M: ℕ} (A: RowFamily s M): Finset (Fin s × Fin M) :=
  Finset.univ.filter (fun z => z.2 ∈ A z.1)
def finsetToRows {s M: ℕ} (S: Finset (Fin s × Fin M)): RowFamily s M :=
  fun i => Finset.univ.filter (fun a => (i, a) ∈ S)
lemma mem_rowsToFinset {s M: ℕ} (A: RowFamily s M) (z: Fin s × Fin M) :
    z ∈ rowsToFinset A ↔ z.2 ∈ A z.1 := by
  simp [rowsToFinset]
lemma rowsToFinset_finsetToRows {s M: ℕ} (S: Finset (Fin s × Fin M)) :
    rowsToFinset (finsetToRows S) = S := by
  ext z
  simp [rowsToFinset, finsetToRows]
lemma finsetToRows_rowsToFinset {s M: ℕ} (A: RowFamily s M) :
    finsetToRows (rowsToFinset A) = A := by
  funext i
  ext a
  simp [finsetToRows, rowsToFinset]
lemma sum_powerset_eq_rows {s M: ℕ}
    (f : Finset (Fin s × Fin M) → ℝ) (g : RowFamily s M → ℝ)
    (hfg : ∀ S, S ⊆ (Finset.univ : Finset (Fin s × Fin M)) →
      f S = g (finsetToRows S)) :
    (∑ S ∈ (Finset.univ : Finset (Fin s × Fin M)).powerset, f S) =
      ∑ A ∈ (Finset.univ : Finset (RowFamily s M)), g A := by
  classical
  apply Finset.sum_bij (fun S _ => finsetToRows S)
  · intro S hS
    simp
  · intro S hS T hT hEq
    calc
      S = rowsToFinset (finsetToRows S) :=
        (rowsToFinset_finsetToRows S).symm
      _ = rowsToFinset (finsetToRows T) := congrArg rowsToFinset hEq
      _ = T := rowsToFinset_finsetToRows T
  · intro A hA
    refine ⟨rowsToFinset A, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    exact finsetToRows_rowsToFinset A
  · intro S hS
    exact hfg S (Finset.mem_powerset.mp hS)
noncomputable def permFinsetOfCardEq {M : ℕ} (A B : Finset (Fin M))
    (h : A.card = B.card) : Equiv.Perm (Fin M) := by
  let e : A ≃ B := Fintype.equivOfCardEq (by simpa using h)
  exact Equiv.extendSubtype e
lemma map_permFinsetOfCardEq {M: ℕ} (A B: Finset (Fin M))
    (h : A.card = B.card) :
    A.map (permFinsetOfCardEq A B h).toEmbedding = B := by
  classical
  unfold permFinsetOfCardEq
  let e : A ≃ B := Fintype.equivOfCardEq (by simpa using h)
  change A.map (Equiv.extendSubtype e).toEmbedding = B
  ext x
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact Equiv.extendSubtype_mem e a ha
  · intro hx
    let a : A := e.symm ⟨x, hx⟩
    refine ⟨a, a.2, ?_⟩
    change Equiv.extendSubtype e a = x
    rw [Equiv.extendSubtype_apply_of_mem]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
lemma rowsToFinset_map {s M: ℕ} (A: RowFamily s M)
    (π : Fin s → Equiv.Perm (Fin M)) :
    (rowsToFinset A).map
        (Erdos821.P4Probe.rowPermutation s M π).toEmbedding =
      rowsToFinset (fun i => (A i).map (π i).toEmbedding) := by
  classical
  ext z
  simp only [Finset.mem_map, mem_rowsToFinset,
    Erdos821.P4Probe.rowPermutation]
  constructor
  · rintro ⟨⟨i, a⟩, ha, hz⟩
    change (i, π i a) = z at hz
    cases z with
    | mk j b =>
      simp only [Prod.mk.injEq] at hz
      rcases hz with ⟨rfl, rfl⟩
      change ∃ a' ∈ A i, (π i).toEmbedding a' = π i a
      exact ⟨a, ha, rfl⟩
  · intro hb
    rcases hb with ⟨a, ha, hz⟩
    refine ⟨(z.1, a), ?_, ?_⟩
    · change a ∈ A z.1
      exact ha
    · change (z.1, π z.1 a) = z
      apply Prod.ext
      · rfl
      · exact hz
lemma energy_eq_of_rowCard_eq {s M: ℕ}
    (E : Finset (Fin s × Fin M) → ℝ)
    (hinv : ∀ (π : Fin s → Equiv.Perm (Fin M)) S,
      E (S.map (Erdos821.P4Probe.rowPermutation s M π).toEmbedding) = E S)
    (A B : RowFamily s M) (hcard : ∀ i, (A i).card = (B i).card) :
    E (rowsToFinset A) = E (rowsToFinset B) := by
  let π : Fin s → Equiv.Perm (Fin M) := fun i =>
    permFinsetOfCardEq (A i) (B i) (hcard i)
  have hmapi : ∀ i, (A i).map (π i).toEmbedding = B i := by
    intro i
    exact map_permFinsetOfCardEq (A i) (B i) (hcard i)
  calc
    E (rowsToFinset A) =
        E ((rowsToFinset A).map
          (Erdos821.P4Probe.rowPermutation s M π).toEmbedding) :=
            (hinv π (rowsToFinset A)).symm
    _ = E (rowsToFinset B) := by
      rw [rowsToFinset_map]
      exact congrArg E (congrArg rowsToFinset (funext hmapi))
def rowProfile {s M: ℕ} (A: RowFamily s M): Fin s → Fin (M + 1) :=
  fun i => ⟨(A i).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (A i))⟩
abbrev FullFiber {s M: ℕ} (k: Fin s → Fin (M + 1)) :=
  {A : RowFamily s M // rowProfile A = k}
noncomputable def fullFiberEquiv {s M : ℕ} (k : Fin s → Fin (M + 1)) :
    FullFiber k ≃ ∀ i, {A : Finset (Fin M) //
      A ∈ (Finset.univ : Finset (Fin M)).powersetCard (k i).val} where
  toFun A i := ⟨A.val i, by
    have hcard := congrArg Fin.val (congrFun A.property i)
    change (A.val i).card = (k i).val at hcard
    simp [Finset.mem_powersetCard, hcard]
  ⟩
  invFun B := ⟨fun i => (B i).val, by
    funext i
    apply Fin.ext
    exact (Finset.mem_powersetCard.mp (B i).property).2
  ⟩
  left_inv A := by
    apply Subtype.ext
    funext i
    rfl
  right_inv B := by
    funext i
    apply Subtype.ext
    rfl
lemma card_fullFiber {s M: ℕ} (k: Fin s → Fin (M + 1)) :
    Fintype.card (FullFiber k) = ∏ i, Nat.choose M (k i).val := by
  rw [Fintype.card_congr (fullFiberEquiv k)]
  simp [Fintype.card_pi]
def allowedCoords (J ell: ℕ): Finset (Fin (J + ell)) :=
  (Finset.univ : Finset (Fin J)).map (Fin.castLEEmb (by omega))
def probeCoords (m J ell: ℕ): Finset (Fin (J + ell)) :=
  Finset.univ.filter (fun a => a.val < m)
def probePoints {s J ell: ℕ} (block: Finset (Fin s)) (m: ℕ) :
    Finset (Fin s × Fin (J + ell)) :=
  Finset.univ.filter (fun z => z.1 ∈ block ∧ z.2.val < m)
def tailPoints {s ell: ℕ} (J: ℕ): Finset (Fin s × Fin (J + ell)) :=
  Finset.univ.filter (fun z => J ≤ z.2.val)
def rowChoices {s J ell: ℕ} (block: Finset (Fin s)) (m: ℕ)
    (i : Fin s) (j : ℕ) : Finset (Finset (Fin (J + ell))) :=
  ((Finset.univ : Finset (Fin (J + ell))).powersetCard j).filter
    (fun A => A ⊆ allowedCoords J ell ∧ (i ∈ block → probeCoords m J ell ⊆ A))
def selectedRows {s J ell: ℕ} (block: Finset (Fin s)) (m: ℕ)
    (A : RowFamily s (J + ell)) : Prop :=
  ∀ i, A i ⊆ allowedCoords J ell ∧ (i ∈ block → probeCoords m J ell ⊆ A i)
lemma mem_allowedCoords {J ell: ℕ} (a: Fin (J + ell)) :
    a ∈ allowedCoords J ell ↔ a.val < J := by
  constructor
  · intro ha
    rcases Finset.mem_map.mp ha with ⟨b, _, hb⟩
    have : b.val = a.val := by simpa [Fin.castLEEmb_apply] using congrArg Fin.val hb
    omega
  · intro ha
    refine Finset.mem_map.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    rfl
lemma card_allowedCoords (J ell: ℕ): (allowedCoords J ell).card = J := by
  simp [allowedCoords]
lemma mem_probeCoords {m J ell: ℕ} (a: Fin (J + ell)) :
    a ∈ probeCoords m J ell ↔ a.val < m := by
  simp [probeCoords]
lemma probeCoords_subset_allowedCoords {m J ell: ℕ} (hmJ: m ≤ J) :
    probeCoords m J ell ⊆ allowedCoords J ell := by
  intro a ha
  rw [mem_probeCoords] at ha
  rw [mem_allowedCoords]
  exact lt_of_lt_of_le ha hmJ
lemma selectedRows_iff {s J ell: ℕ} (block: Finset (Fin s)) (m: ℕ)
    (S : Finset (Fin s × Fin (J + ell))) :
    (probePoints block m ⊆ S ∧ Disjoint (tailPoints J) S) ↔
      selectedRows block m (finsetToRows S) := by
  classical
  constructor
  · rintro ⟨hprobe, htail⟩ i
    constructor
    · intro a ha
      have hS : (i, a) ∈ S := by simpa [finsetToRows] using ha
      have hnot : (i, a) ∉ tailPoints J :=
        (Finset.disjoint_right.mp htail) hS
      rw [mem_allowedCoords]
      by_contra hlt
      have hle : J ≤ a.val := Nat.le_of_not_gt hlt
      apply hnot
      simpa [tailPoints] using hle
    · intro hi a ha
      have hav : a.val < m :=
        (mem_probeCoords (m := m) (J := J) (ell := ell) a).mp ha
      have hp : (i, a) ∈ probePoints block m := by
        simp [probePoints, hi, hav]
      have hS := hprobe hp
      simpa [finsetToRows] using hS
  · intro h
    constructor
    · intro z hz
      rcases z with ⟨i, a⟩
      have hz' := Finset.mem_filter.mp hz
      have hi := hz'.2.1
      have ha : a.val < m := hz'.2.2
      have hrow := (h i).2 hi
      have hmem : a ∈ probeCoords m J ell := by
        rw [mem_probeCoords]
        exact ha
      have hS := hrow hmem
      simpa [finsetToRows] using hS
    · apply Finset.disjoint_right.mpr
      intro z hzS hzT
      rcases z with ⟨i, a⟩
      have hrow : a ∈ finsetToRows S i := by
        simpa [finsetToRows] using hzS
      have ha := (h i).1 hrow
      rw [mem_allowedCoords] at ha
      have hJ : J ≤ a.val := by simpa [tailPoints] using hzT
      omega
lemma probeCoords_eq_map {m J ell: ℕ} (hm: m ≤ J + ell) :
    probeCoords m J ell =
      (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hm) := by
  ext a
  rw [mem_probeCoords, Finset.mem_map]
  constructor
  · intro ha
    refine ⟨⟨a.val, ha⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    rfl
  · rintro ⟨b, _, hb⟩
    have hval : b.val = a.val := by
      simpa [Fin.castLEEmb_apply] using congrArg Fin.val hb
    omega
lemma card_probeCoords {m J ell: ℕ} (hm: m ≤ J + ell) :
    (probeCoords m J ell).card = m := by
  rw [probeCoords_eq_map hm]
  simp
lemma rowChoices_eq_block {s J ell: ℕ} (block: Finset (Fin s)) (m: ℕ)
    (i : Fin s) (j : ℕ) (hi : i ∈ block) :
    rowChoices block m i j =
      ((allowedCoords J ell).powersetCard j).filter
        (fun A => probeCoords m J ell ⊆ A) := by
  ext A
  simp [rowChoices, Finset.mem_filter, Finset.mem_powersetCard, hi,
    and_comm, and_assoc]
lemma rowChoices_eq_outside {s J ell: ℕ} (block: Finset (Fin s)) (m: ℕ)
    (i : Fin s) (j : ℕ) (hi : i ∉ block) :
    rowChoices block m i j = (allowedCoords J ell).powersetCard j := by
  ext A
  simp [rowChoices, Finset.mem_filter, Finset.mem_powersetCard, hi,
    and_comm]
lemma card_rowChoices_block {s J ell: ℕ} (block: Finset (Fin s)) (m: ℕ)
    (i : Fin s) (j : ℕ) (hi : i ∈ block) (hmJ : m ≤ J)
    (hmj : m ≤ j) :
    (rowChoices (s := s) (J := J) (ell := ell) block m i j).card =
      Nat.choose (J - m) (j - m) := by
  rw [rowChoices_eq_block block m i j hi]
  rw [Finset.card_filter_powersetCard_subset
    (probeCoords m J ell) (allowedCoords J ell) j
    (probeCoords_subset_allowedCoords hmJ) (by
      rw [card_probeCoords (by omega : m ≤ J + ell)]
      exact hmj)]
  rw [card_allowedCoords, card_probeCoords (by omega : m ≤ J + ell)]
lemma card_rowChoices_block_zero {s J ell: ℕ} (block: Finset (Fin s))
    (m : ℕ) (i : Fin s) (j : ℕ) (hi : i ∈ block)
    (hm : m ≤ J + ell) (hjm : j < m) :
    (rowChoices (s := s) (J := J) (ell := ell) block m i j).card = 0 := by
  rw [rowChoices_eq_block block m i j hi]
  apply Finset.card_eq_zero.mpr
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨A, hA⟩
  have hparts := Finset.mem_filter.mp hA
  have hcard := (Finset.mem_powersetCard.mp hparts.1).2
  have hle := Finset.card_le_card hparts.2
  rw [card_probeCoords hm] at hle
  omega
lemma rowChoices_card_le {s J ell: ℕ} (block: Finset (Fin s)) (m: ℕ)
    (hm : 1 ≤ m) (he : 1 ≤ ell) (hmJ : m ≤ J)
    (hM : (m + ell) * (m + ell - 1) ≤ J + ell)
    (i : Fin s) (j : ℕ) (hj : j ≤ J + ell) :
    ((rowChoices (s := s) (J := J) (ell := ell) block m i j).card : ℝ) ≤
      (if i ∈ block then 2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell else 1) *
        (Nat.choose (J + ell) j : ℝ) := by
  classical
  by_cases hi : i ∈ block
  · simp only [ite_eq_left hi]
    by_cases hmj : m ≤ j
    · by_cases hjJ : j ≤ J
      · rw [card_rowChoices_block (s := s) (J := J) (ell := ell)
          block m i j hi hmJ hmj]
        have hml : m + ell ≤ J + ell := by omega
        have hje : j + ell ≤ J + ell := by omega
        have hf := Erdos821.S34.Proofs.hoeffding_fraction
          (J + ell) m ell j hml hmj hje
        have hnum : (J + ell) - m - ell = J - m := by omega
        rw [hnum] at hf
        have hb := Erdos821.S34.Proofs.hoeffding_fraction_bound
          (J + ell) m ell j hm he hM (by omega)
        have hratio :
            (Nat.choose (J - m) (j - m) : ℝ) /
              Nat.choose (J + ell) j ≤ 2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell :=
          hf.trans_le hb
        have hden : 0 < (Nat.choose (J + ell) j : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega)
        exact (div_le_iff₀ hden).mp hratio
      · rw [card_rowChoices_block (s := s) (J := J) (ell := ell)
          block m i j hi hmJ hmj]
        have hzero : Nat.choose (J - m) (j - m) = 0 := by
          apply Nat.choose_eq_zero_of_lt
          omega
        simp [hzero]
        positivity
    · have hzero := card_rowChoices_block_zero (s := s) (J := J) (ell := ell)
        block m i j hi (by omega) (by omega)
      rw [hzero]
      have hnum : (0 : ℝ) ≤ 2 * (ell : ℝ) ^ ell := by positivity
      have hden : (0 : ℝ) ≤ (m : ℝ) ^ ell := by positivity
      have hchoose : (0 : ℝ) ≤ (Nat.choose (J + ell) j : ℝ) := by positivity
      simpa using mul_nonneg (div_nonneg hnum hden) hchoose
  · simp only [ite_eq_right hi, one_mul]
    rw [rowChoices_eq_outside (s := s) (J := J) (ell := ell) block m i j hi]
    have hsub :
        (allowedCoords J ell).powersetCard j ⊆
          (Finset.univ : Finset (Fin (J + ell))).powersetCard j :=
      Finset.powersetCard_mono (Finset.subset_univ _)
    have hcard := Finset.card_le_card hsub
    have hcard' :
        ((allowedCoords J ell).powersetCard j).card ≤
          ((Finset.univ : Finset (Fin (J + ell))).powersetCard j).card := hcard
    exact_mod_cast (by simpa [Finset.card_powersetCard, card_allowedCoords] using hcard')
abbrev SelectedFiber {s J ell: ℕ} (block: Finset (Fin s)) (m: ℕ)
    (k : Fin s → Fin (J + ell + 1)) :=
  {A : RowFamily s (J + ell) // rowProfile A = k ∧ selectedRows block m A}
noncomputable def selectedFiberEquiv {s J ell : ℕ} (block : Finset (Fin s))
    (m : ℕ) (k : Fin s → Fin (J + ell + 1)) :
    SelectedFiber block m k ≃ ∀ i, {A : Finset (Fin (J + ell)) //
      A ∈ rowChoices block m i (k i).val} where
  toFun A i := ⟨A.val i, by
    have hcard := congrArg Fin.val (congrFun A.property.1 i)
    change (A.val i).card = (k i).val at hcard
    simp only [rowChoices, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hcard⟩, A.property.2 i⟩
  ⟩
  invFun B := ⟨fun i => (B i).val, by
    constructor
    · funext i
      apply Fin.ext
      exact (Finset.mem_powersetCard.mp
        (Finset.mem_filter.mp (B i).property).1).2
    · intro i
      exact (Finset.mem_filter.mp (B i).property).2
  ⟩
  left_inv A := by
    apply Subtype.ext
    funext i
    rfl
  right_inv B := by
    funext i
    apply Subtype.ext
    rfl
lemma card_selectedFiber {s J ell: ℕ} (block: Finset (Fin s)) (m: ℕ)
    (k : Fin s → Fin (J + ell + 1)) :
    Fintype.card (SelectedFiber block m k) =
      ∏ i, (rowChoices (s := s) (J := J) (ell := ell) block m i (k i).val).card := by
  rw [Fintype.card_congr (selectedFiberEquiv block m k)]
  simp [Fintype.card_pi, Fintype.card_coe]
def canonicalRows {s M: ℕ} (k: Fin s → Fin (M + 1)): RowFamily s M :=
  fun i => (Finset.univ : Finset (Fin (k i).val)).map
    (Fin.castLEEmb (by omega : (k i).val ≤ M))
lemma canonicalRows_card {s M: ℕ} (k: Fin s → Fin (M + 1)) (i: Fin s) :
    (canonicalRows k i).card = (k i).val := by
  simp [canonicalRows]
def profileFinset {s M: ℕ} (k: Fin s → Fin (M + 1)) :
    Finset (RowFamily s M) :=
  Finset.univ.filter (fun A => rowProfile A = k)
def selectedProfileFinset {s J ell: ℕ} (block: Finset (Fin s)) (m: ℕ)
    (k : Fin s → Fin (J + ell + 1)) : Finset (RowFamily s (J + ell)) :=
  Finset.univ.filter (fun A => rowProfile A = k ∧ selectedRows block m A)
noncomputable def fullFiberFinsetEquiv {s M : ℕ} (k : Fin s → Fin (M + 1)) :
    FullFiber k ≃ ↥(profileFinset k) where
  toFun A := ⟨A.val, by simp [profileFinset, A.property]⟩
  invFun A := ⟨A.val, by simpa [profileFinset] using A.property⟩
  left_inv A := by apply Subtype.ext; rfl
  right_inv A := by apply Subtype.ext; rfl
lemma card_profileFinset {s M: ℕ} (k: Fin s → Fin (M + 1)) :
    (profileFinset k).card = Fintype.card (FullFiber k) := by
  calc
    (profileFinset k).card = Fintype.card ↥(profileFinset k) := by simp
    _ = Fintype.card (FullFiber k) :=
      (Fintype.card_congr (fullFiberFinsetEquiv k)).symm
noncomputable def selectedFiberFinsetEquiv {s J ell : ℕ}
    (block : Finset (Fin s)) (m : ℕ) (k : Fin s → Fin (J + ell + 1)) :
    SelectedFiber block m k ≃ ↥(selectedProfileFinset block m k) where
  toFun A := ⟨A.val, by simp [selectedProfileFinset, A.property]⟩
  invFun A := ⟨A.val, by simpa [selectedProfileFinset] using A.property⟩
  left_inv A := by apply Subtype.ext; rfl
  right_inv A := by apply Subtype.ext; rfl
lemma card_selectedProfileFinset {s J ell: ℕ} (block: Finset (Fin s))
    (m : ℕ) (k : Fin s → Fin (J + ell + 1)) :
    (selectedProfileFinset block m k).card =
      Fintype.card (SelectedFiber block m k) := by
  calc
    (selectedProfileFinset block m k).card =
        Fintype.card ↥(selectedProfileFinset block m k) := by simp
    _ = Fintype.card (SelectedFiber block m k) :=
      (Fintype.card_congr (selectedFiberFinsetEquiv block m k)).symm
lemma selectedFiber_card_le {s J ell: ℕ} (block: Finset (Fin s))
    (m : ℕ) (hm : 1 ≤ m) (he : 1 ≤ ell) (hmJ : m ≤ J)
    (hM : (m + ell) * (m + ell - 1) ≤ J + ell)
    (k : Fin s → Fin (J + ell + 1)) :
    (Fintype.card (SelectedFiber block m k) : ℝ) ≤
      (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
        (Fintype.card (FullFiber k) : ℝ) := by
  classical
  let β : ℝ := 2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell
  have hprod :
      (∏ i : Fin s, (rowChoices (s := s) (J := J) (ell := ell)
          block m i (k i).val).card : ℝ) ≤
        ∏ i : Fin s,
          (if i ∈ block then β else 1) *
            (Nat.choose (J + ell) (k i).val : ℝ) := by
    apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i _
      simpa [β] using rowChoices_card_le block m hm he hmJ hM i (k i).val
        (Nat.le_of_lt_succ (k i).isLt)
  have hsplit :
      (∏ i : Fin s,
        (if i ∈ block then β else 1) * (Nat.choose (J + ell) (k i).val : ℝ)) =
        (∏ i : Fin s, if i ∈ block then β else 1) *
          ∏ i : Fin s, (Nat.choose (J + ell) (k i).val : ℝ) :=
    Finset.prod_mul_distrib
  have hfactor :
      (∏ i : Fin s, if i ∈ block then β else (1 : ℝ)) = β ^ block.card := by
    rw [Finset.prod_ite]
    simp
  have hsel :
      (Fintype.card (SelectedFiber block m k) : ℝ) =
        ∏ i : Fin s,
          ((rowChoices (s := s) (J := J) (ell := ell)
            block m i (k i).val).card : ℝ) := by
    rw [card_selectedFiber]
    simp only [Nat.cast_prod]
  have hfull :
      (Fintype.card (FullFiber k) : ℝ) =
        ∏ i : Fin s, (Nat.choose (J + ell) (k i).val : ℝ) := by
    rw [card_fullFiber]
    simp
  calc
    (Fintype.card (SelectedFiber block m k) : ℝ) =
        ∏ i : Fin s,
          ((rowChoices (s := s) (J := J) (ell := ell)
            block m i (k i).val).card : ℝ) := hsel
    _ ≤ ∏ i : Fin s,
          (if i ∈ block then β else 1) *
            (Nat.choose (J + ell) (k i).val : ℝ) := hprod
    _ = β ^ block.card * (Fintype.card (FullFiber k) : ℝ) := by
      rw [hsplit, hfactor, hfull]
lemma selectedProfileFinset_eq_filter {s J ell: ℕ}
    (block : Finset (Fin s)) (m : ℕ) (k : Fin s → Fin (J + ell + 1)) :
    selectedProfileFinset block m k =
      (profileFinset k).filter (selectedRows block m) := by
  ext A
  simp [selectedProfileFinset, profileFinset, and_comm]
lemma profileSum_total {s M: ℕ}
    (E : Finset (Fin s × Fin M) → ℝ)
    (hinv : ∀ (π : Fin s → Equiv.Perm (Fin M)) S,
      E (S.map (Erdos821.P4Probe.rowPermutation s M π).toEmbedding) = E S)
    (k : Fin s → Fin (M + 1)) :
    (∑ A ∈ profileFinset k, E (rowsToFinset A)) =
      (profileFinset k).card • E (rowsToFinset (canonicalRows k)) := by
  apply Finset.sum_eq_card_nsmul
  intro A hA
  have hprof : rowProfile A = k := (Finset.mem_filter.mp hA).2
  apply energy_eq_of_rowCard_eq E hinv A (canonicalRows k)
  intro i
  have hcard := congrArg Fin.val (congrFun hprof i)
  change (A i).card = (k i).val at hcard
  rw [canonicalRows_card]
  exact hcard
lemma profileSum_selected {s J ell: ℕ}
    (E : Finset (Fin s × Fin (J + ell)) → ℝ)
    (hinv : ∀ (π : Fin s → Equiv.Perm (Fin (J + ell))) S,
      E (S.map (Erdos821.P4Probe.rowPermutation s (J + ell) π).toEmbedding) = E S)
    (block : Finset (Fin s)) (m : ℕ) (k : Fin s → Fin (J + ell + 1)) :
    (∑ A ∈ profileFinset k,
      if selectedRows block m A then E (rowsToFinset A) else 0) =
      (selectedProfileFinset block m k).card •
        E (rowsToFinset (canonicalRows k)) := by
  calc
    (∑ A ∈ profileFinset k,
      if selectedRows block m A then E (rowsToFinset A) else 0) =
        ∑ A ∈ (profileFinset k).filter (selectedRows block m), E (rowsToFinset A) :=
          (Finset.sum_filter (s := profileFinset k)
            (p := selectedRows block m) (f := fun A => E (rowsToFinset A))).symm
    _ = ∑ A ∈ selectedProfileFinset block m k, E (rowsToFinset A) := by
      rw [selectedProfileFinset_eq_filter]
    _ = (selectedProfileFinset block m k).card •
          E (rowsToFinset (canonicalRows k)) := by
      apply Finset.sum_eq_card_nsmul
      intro A hA
      have hprof : rowProfile A = k := (Finset.mem_filter.mp hA).2.1
      apply energy_eq_of_rowCard_eq E hinv A (canonicalRows k)
      intro i
      have hcard := congrArg Fin.val (congrFun hprof i)
      change (A i).card = (k i).val at hcard
      rw [canonicalRows_card]
      exact hcard
lemma profileContribution_le {s J ell: ℕ}
    (E : Finset (Fin s × Fin (J + ell)) → ℝ)
    (hnonneg : ∀ S, 0 ≤ E S)
    (hinv : ∀ (π : Fin s → Equiv.Perm (Fin (J + ell))) S,
      E (S.map (Erdos821.P4Probe.rowPermutation s (J + ell) π).toEmbedding) = E S)
    (block : Finset (Fin s)) (m : ℕ) (hm : 1 ≤ m) (he : 1 ≤ ell)
    (hmJ : m ≤ J) (hM : (m + ell) * (m + ell - 1) ≤ J + ell)
    (k : Fin s → Fin (J + ell + 1)) :
    (∑ A ∈ profileFinset k,
      if selectedRows block m A then E (rowsToFinset A) else 0) ≤
      (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
        ∑ A ∈ profileFinset k, E (rowsToFinset A) := by
  have hcount :
      ((selectedProfileFinset block m k).card : ℝ) ≤
        (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          ((profileFinset k).card : ℝ) := by
    simpa [card_selectedProfileFinset, card_profileFinset] using
      selectedFiber_card_le block m hm he hmJ hM k
  let e : ℝ := E (rowsToFinset (canonicalRows k))
  have he0 : 0 ≤ e := by dsimp [e]; exact hnonneg _
  rw [profileSum_selected E hinv block m k, profileSum_total E hinv k]
  simp only [nsmul_eq_mul]
  calc
    ((selectedProfileFinset block m k).card : ℝ) * e =
        ((selectedProfileFinset block m k).card : ℝ) * e := rfl
    _ ≤ ((2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          ((profileFinset k).card : ℝ)) * e :=
        mul_le_mul_of_nonneg_right hcount he0
    _ = (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          (((profileFinset k).card : ℝ) * e) := by ring
lemma sum_eq_profileFibers {s M: ℕ} (f: RowFamily s M → ℝ) :
    (∑ A ∈ (Finset.univ : Finset (RowFamily s M)), f A) =
      ∑ k : Fin s → Fin (M + 1), ∑ A ∈ profileFinset k, f A := by
  classical
  have h := Finset.sum_fiberwise
    (s := (Finset.univ : Finset (RowFamily s M))) (g := rowProfile) (f := f)
  simpa [profileFinset] using h.symm
end
end Erdos821.P4Count
theorem Erdos821.P4Probe.ProbeCountingTask_proof :
    Erdos821.P4Probe.ProbeCountingTask := by
  classical
  intro s J ell m block E hm he hmJ hM hnonneg hinv
  change
    (∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset,
      if Erdos821.P4Count.probePoints block m ⊆ S ∧
          Disjoint (Erdos821.P4Count.tailPoints J) S then E S else 0) ≤
      (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
        ∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset, E S
  have hleft :
      (∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset,
        if Erdos821.P4Count.probePoints block m ⊆ S ∧
            Disjoint (Erdos821.P4Count.tailPoints J) S then E S else 0) =
        ∑ A ∈ (Finset.univ : Finset
            (Erdos821.P4Count.RowFamily s (J + ell))),
          if Erdos821.P4Count.selectedRows block m A then
            E (Erdos821.P4Count.rowsToFinset A) else 0 := by
    apply Erdos821.P4Count.sum_powerset_eq_rows
    intro S hS
    rw [Erdos821.P4Count.rowsToFinset_finsetToRows]
    let hs := Erdos821.P4Count.selectedRows_iff block m S
    by_cases hp : Erdos821.P4Count.probePoints block m ⊆ S ∧
        Disjoint (Erdos821.P4Count.tailPoints J) S
    · have hq := hs.mp hp
      simp [hp, hq]
    · have hq : ¬ Erdos821.P4Count.selectedRows block m
          (Erdos821.P4Count.finsetToRows S) := by
        intro hq
        exact hp (hs.mpr hq)
      simp [hp, hq]
  have htotal :
      (∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset, E S) =
        ∑ A ∈ (Finset.univ : Finset
            (Erdos821.P4Count.RowFamily s (J + ell))),
          E (Erdos821.P4Count.rowsToFinset A) := by
    apply Erdos821.P4Count.sum_powerset_eq_rows
    intro S hS
    exact congrArg E
      (Erdos821.P4Count.rowsToFinset_finsetToRows S).symm
  have hfamily :
      (∑ A ∈ (Finset.univ : Finset
          (Erdos821.P4Count.RowFamily s (J + ell))),
        if Erdos821.P4Count.selectedRows block m A then
          E (Erdos821.P4Count.rowsToFinset A) else 0) ≤
        (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          ∑ A ∈ (Finset.univ : Finset
              (Erdos821.P4Count.RowFamily s (J + ell))),
            E (Erdos821.P4Count.rowsToFinset A) := by
    let fsel : Erdos821.P4Count.RowFamily s (J + ell) → ℝ := fun A =>
      if Erdos821.P4Count.selectedRows block m A then
        E (Erdos821.P4Count.rowsToFinset A) else 0
    let ftotal : Erdos821.P4Count.RowFamily s (J + ell) → ℝ := fun A =>
      E (Erdos821.P4Count.rowsToFinset A)
    change (∑ A ∈ (Finset.univ : Finset
          (Erdos821.P4Count.RowFamily s (J + ell))), fsel A) ≤
        (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          ∑ A ∈ (Finset.univ : Finset
            (Erdos821.P4Count.RowFamily s (J + ell))), ftotal A
    calc
      (∑ A ∈ (Finset.univ : Finset
          (Erdos821.P4Count.RowFamily s (J + ell))), fsel A) =
        ∑ k : Fin s → Fin (J + ell + 1),
          ∑ A ∈ Erdos821.P4Count.profileFinset k, fsel A :=
            Erdos821.P4Count.sum_eq_profileFibers fsel
      _ ≤
        ∑ k : Fin s → Fin (J + ell + 1),
          (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
            ∑ A ∈ Erdos821.P4Count.profileFinset k, ftotal A := by
              apply Finset.sum_le_sum
              intro k hk
              simpa [fsel, ftotal] using
                Erdos821.P4Count.profileContribution_le E hnonneg hinv
                  block m hm he hmJ hM k
      _ = (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          ∑ k : Fin s → Fin (J + ell + 1),
            ∑ A ∈ Erdos821.P4Count.profileFinset k, ftotal A := by
              rw [Finset.mul_sum]
      _ = (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          ∑ A ∈ (Finset.univ : Finset
              (Erdos821.P4Count.RowFamily s (J + ell))), ftotal A := by
              rw [← Erdos821.P4Count.sum_eq_profileFibers ftotal]
  rw [hleft, htotal]
  exact hfamily
end

section
open scoped BigOperators Classical
open scoped Classical
namespace Erdos821.P4Proj
open Erdos821.P4Probe
noncomputable section
variable {s M: ℕ} {α: Fin s → Type} [∀ g, Fintype (α g)]
local instance rowSiteDecidableEq' (s M : ℕ) : DecidableEq (RowSite s M) :=
  Classical.decEq _
def rowPush (π: Fin s → Equiv.Perm (Fin M))
    (y : ProductSample (FlatAlphabet α M)) : ProductSample (FlatAlphabet α M) :=
  fun z => y ((rowPermutation s M π).symm z)
def rowSampleEquiv (π: Fin s → Equiv.Perm (Fin M)) :
    ProductSample (FlatAlphabet α M) ≃ ProductSample (FlatAlphabet α M) where
  toFun y := rowPush (s := s) (M := M) (α := α) π y
  invFun y := fun z => y ((rowPermutation s M π) z)
  left_inv y := by
    funext ⟨g, i⟩
    show y (g, (π g).symm ((π g) i)) = y (g, i)
    rw [Equiv.symm_apply_apply]
  right_inv y := by
    funext ⟨g, i⟩
    show y (g, (π g) ((π g).symm i)) = y (g, i)
    rw [Equiv.apply_symm_apply]
omit [(g : Fin s) → Fintype (α g)] in
lemma flatWeight_pushforward (w: ∀ g, α g → ℝ)
    (π : Fin s → Equiv.Perm (Fin M)) (y : ProductSample (FlatAlphabet α M)) :
    productWeight (flatWeight w) (rowPush (s := s) (M := M) (α := α) π y) =
      productWeight (flatWeight w) y := by
  exact Equiv.prod_comp (rowPermutation s M π).symm
    (fun j => (flatWeight w) j (y j))
omit [(g : Fin s) → Fintype (α g)] in
lemma symmetric_pushforward_invariant
    (f : ProbeSample α M → ℂ)
    (hsym : ∀ (π : Fin s → Equiv.Perm (Fin M)) x,
      f (fun g i => x g (π g i)) = f x)
    (π : Fin s → Equiv.Perm (Fin M)) (y : ProductSample (FlatAlphabet α M)) :
    (fun y => f (flattenRows.symm y)) (rowPush (s := s) (M := M) (α := α) π y) =
      (fun y => f (flattenRows.symm y)) y := by
  show f (flattenRows.symm (rowPush (s := s) (M := M) (α := α) π y)) =
    f (flattenRows.symm y)
  have hx : flattenRows.symm (rowPush (s := s) (M := M) (α := α) π y) =
      fun g i => (flattenRows.symm y) g ((π g).symm i) := by
    funext g i
    rfl
  rw [hx]
  exact hsym (fun g => (π g).symm) _
lemma mem_map_rowPerm (π: Fin s → Equiv.Perm (Fin M))
    (S : Finset (RowSite s M)) (z : RowSite s M) :
    z ∈ S.map (rowPermutation s M π).toEmbedding ↔
      (rowPermutation s M π).symm z ∈ S := by
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨a, ha, heq⟩
    have hba : a = (rowPermutation s M π).symm z := by
      rw [← heq]
      exact (Equiv.symm_apply_apply _ _).symm
    rw [hba] at ha
    exact ha
  · intro h
    exact Finset.mem_map.mpr
      ⟨_, h, Equiv.apply_symm_apply _ _⟩
omit [(g : Fin s) → Fintype (α g)] in
lemma mix_pushforward (π: Fin s → Equiv.Perm (Fin M))
    (S : Finset (RowSite s M))
    (x y : ProductSample (FlatAlphabet α M)) :
    mixCoords (S.map (rowPermutation s M π).toEmbedding)
        (rowPush (s := s) (M := M) (α := α) π x)
        (rowPush (s := s) (M := M) (α := α) π y) =
      rowPush (s := s) (M := M) (α := α) π (mixCoords S x y) := by
  funext ⟨g, i⟩
  have hiff : ((g, i) ∈ S.map (rowPermutation s M π).toEmbedding) ↔
      ((rowPermutation s M π).symm (g, i) ∈ S) :=
    mem_map_rowPerm π S (g, i)
  by_cases hz : (g, i) ∈ S.map (rowPermutation s M π).toEmbedding
  · have hS : (rowPermutation s M π).symm (g, i) ∈ S := hiff.mp hz
    have h1 : mixCoords (S.map (rowPermutation s M π).toEmbedding)
        (rowPush (s := s) (M := M) (α := α) π x)
        (rowPush (s := s) (M := M) (α := α) π y) (g, i) =
        (rowPush (s := s) (M := M) (α := α) π y) (g, i) := by
      simp only [mixCoords]
      exact ite_eq_left hz
    have h2 : (mixCoords S x y) ((rowPermutation s M π).symm (g, i)) =
        y ((rowPermutation s M π).symm (g, i)) := by
      simp only [mixCoords]
      exact ite_eq_left hS
    have h3 : (rowPush (s := s) (M := M) (α := α) π (mixCoords S x y)) (g, i) =
        (mixCoords S x y) ((rowPermutation s M π).symm (g, i)) := rfl
    have h4 : (rowPush (s := s) (M := M) (α := α) π y) (g, i) =
        y ((rowPermutation s M π).symm (g, i)) := rfl
    rw [h1, h3, h2, ← h4]
  · have hS : (rowPermutation s M π).symm (g, i) ∉ S :=
      fun h => hz (hiff.mpr h)
    have h1 : mixCoords (S.map (rowPermutation s M π).toEmbedding)
        (rowPush (s := s) (M := M) (α := α) π x)
        (rowPush (s := s) (M := M) (α := α) π y) (g, i) =
        (rowPush (s := s) (M := M) (α := α) π x) (g, i) := by
      simp only [mixCoords]
      exact ite_eq_right hz
    have h2 : (mixCoords S x y) ((rowPermutation s M π).symm (g, i)) =
        x ((rowPermutation s M π).symm (g, i)) := by
      simp only [mixCoords]
      exact ite_eq_right hS
    have h3 : (rowPush (s := s) (M := M) (α := α) π (mixCoords S x y)) (g, i) =
        (mixCoords S x y) ((rowPermutation s M π).symm (g, i)) := rfl
    have h4 : (rowPush (s := s) (M := M) (α := α) π x) (g, i) =
        x ((rowPermutation s M π).symm (g, i)) := rfl
    rw [h1, h3, h2, ← h4]
lemma avg_pullback (w: ∀ g, α g → ℝ)
    (π : Fin s → Equiv.Perm (Fin M))
    (U : Finset (RowSite s M)) (G : ProductSample (FlatAlphabet α M) → ℂ)
    (x : ProductSample (FlatAlphabet α M)) :
    productAverage (flatWeight w) (U.map (rowPermutation s M π).toEmbedding) G
        (rowPush (s := s) (M := M) (α := α) π x) =
      productAverage (flatWeight w) U
        (fun z => G (rowPush (s := s) (M := M) (α := α) π z)) x := by
  unfold productAverage
  symm
  apply Fintype.sum_equiv (rowSampleEquiv (s := s) (M := M) (α := α) π)
  intro y'
  show (productWeight (flatWeight w) y' : ℂ) *
      (fun z => G (rowPush (s := s) (M := M) (α := α) π z))
        (mixCoords U x y') =
    (productWeight (flatWeight w)
        (rowPush (s := s) (M := M) (α := α) π y') : ℂ) *
      G (mixCoords (U.map (rowPermutation s M π).toEmbedding)
        (rowPush (s := s) (M := M) (α := α) π x)
        (rowPush (s := s) (M := M) (α := α) π y'))
  rw [flatWeight_pushforward, mix_pushforward]
lemma map_symm_map (π: Fin s → Equiv.Perm (Fin M))
    (S : Finset (RowSite s M)) :
    (S.map (rowPermutation s M π).symm.toEmbedding).map
      (rowPermutation s M π).toEmbedding = S := by
  ext a
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨b, hb_mem, hb_eq⟩
    rcases Finset.mem_map.mp hb_mem with ⟨c, hc, hc_eq⟩
    have hb_eq' : (rowPermutation s M π) b = a := hb_eq
    have hc_eq' : (rowPermutation s M π).symm c = b := hc_eq
    rw [← hc_eq'] at hb_eq'
    have h0 : (rowPermutation s M π)
        ((rowPermutation s M π).symm c) = c :=
      Equiv.apply_symm_apply _ _
    have hca : c = a := h0.symm.trans hb_eq'
    rwa [hca] at hc
  · intro ha
    exact Finset.mem_map.mpr ⟨(rowPermutation s M π).symm a,
      Finset.mem_map.mpr ⟨a, ha, rfl⟩, Equiv.apply_symm_apply _ _⟩
lemma map_map_symm (π: Fin s → Equiv.Perm (Fin M))
    (S : Finset (RowSite s M)) :
    (S.map (rowPermutation s M π).toEmbedding).map
      (rowPermutation s M π).symm.toEmbedding = S := by
  ext a
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨b, hb_mem, hb_eq⟩
    rcases Finset.mem_map.mp hb_mem with ⟨c, hc, hc_eq⟩
    have hb_eq' : (rowPermutation s M π).symm b = a := hb_eq
    have hc_eq' : (rowPermutation s M π) c = b := hc_eq
    rw [← hc_eq'] at hb_eq'
    have h0 : (rowPermutation s M π).symm
        ((rowPermutation s M π) c) = c :=
      Equiv.symm_apply_apply _ _
    have hca : c = a := h0.symm.trans hb_eq'
    rwa [hca] at hc
  · intro ha
    exact Finset.mem_map.mpr ⟨(rowPermutation s M π) a,
      Finset.mem_map.mpr ⟨a, ha, rfl⟩, Equiv.symm_apply_apply _ _⟩
lemma full_pullback (w: ∀ g, α g → ℝ)
    (π : Fin s → Equiv.Perm (Fin M))
    (I : Finset (RowSite s M)) (G : ProductSample (FlatAlphabet α M) → ℂ)
    (x : ProductSample (FlatAlphabet α M)) :
    productFull (flatWeight w) (I.map (rowPermutation s M π).toEmbedding) G
        (rowPush (s := s) (M := M) (α := α) π x) =
      productFull (flatWeight w) I
        (fun z => G (rowPush (s := s) (M := M) (α := α) π z)) x := by
  unfold productFull
  symm
  refine Finset.sum_bij (fun V _ => V.map (rowPermutation s M π).toEmbedding)
    ?_ ?_ ?_ ?_
  · intro V hV
    simp only [Finset.mem_powerset] at hV ⊢
    exact Finset.map_subset_map.mpr hV
  · intro V₁ _ V₂ _ hEq
    have hsub12 : V₁.map (rowPermutation s M π).toEmbedding ⊆
        V₂.map (rowPermutation s M π).toEmbedding := by
      rw [hEq]
    have h12 : V₁ ⊆ V₂ :=
      Finset.map_subset_map.mp hsub12
    have hsub21 : V₂.map (rowPermutation s M π).toEmbedding ⊆
        V₁.map (rowPermutation s M π).toEmbedding := by
      rw [← hEq]
    have h21 : V₂ ⊆ V₁ :=
      Finset.map_subset_map.mp hsub21
    exact Finset.Subset.antisymm h12 h21
  · intro U hU
    simp only [Finset.mem_powerset] at hU
    refine ⟨U.map (rowPermutation s M π).symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_powerset]
      have hsub : U.map (rowPermutation s M π).symm.toEmbedding ⊆
          (I.map (rowPermutation s M π).toEmbedding).map
            (rowPermutation s M π).symm.toEmbedding :=
        Finset.map_subset_map.mpr hU
      rwa [map_map_symm] at hsub
    · exact map_symm_map π U
  · intro V hV
    have hcard : (V.map (rowPermutation s M π).toEmbedding).card = V.card :=
      Finset.card_map _
    rw [hcard]
    congr 1
    exact (avg_pullback w π V G x).symm
lemma univ_sdiff_map (π: Fin s → Equiv.Perm (Fin M))
    (S : Finset (RowSite s M)) :
    (Finset.univ \ S.map (rowPermutation s M π).toEmbedding) =
      (Finset.univ \ S).map (rowPermutation s M π).toEmbedding := by
  ext z
  have h1 : z ∈ Finset.univ \ S.map (rowPermutation s M π).toEmbedding ↔
      z ∉ S.map (rowPermutation s M π).toEmbedding := by
    simp
  have h2 : z ∈ (Finset.univ \ S).map (rowPermutation s M π).toEmbedding ↔
      (rowPermutation s M π).symm z ∉ S := by
    rw [mem_map_rowPerm]
    simp
  exact h1.trans ((mem_map_rowPerm π S z).not.trans h2.symm)
lemma anova_pullback (w: ∀ g, α g → ℝ)
    (π : Fin s → Equiv.Perm (Fin M))
    (S : Finset (RowSite s M)) (G : ProductSample (FlatAlphabet α M) → ℂ)
    (x : ProductSample (FlatAlphabet α M)) :
    productAnova (flatWeight w) Finset.univ
        (S.map (rowPermutation s M π).toEmbedding) G
        (rowPush (s := s) (M := M) (α := α) π x) =
      productAnova (flatWeight w) Finset.univ S
        (fun z => G (rowPush (s := s) (M := M) (α := α) π z)) x := by
  unfold productAnova
  have hcompl : (Finset.univ \ S.map (rowPermutation s M π).toEmbedding) =
      (Finset.univ \ S).map (rowPermutation s M π).toEmbedding :=
    univ_sdiff_map π S
  rw [hcompl]
  have hcomp : (fun z => productAverage (flatWeight w)
      ((Finset.univ \ S).map (rowPermutation s M π).toEmbedding) G
      (rowPush (s := s) (M := M) (α := α) π z)) =
      productAverage (flatWeight w) (Finset.univ \ S)
        (fun z => G (rowPush (s := s) (M := M) (α := α) π z)) := by
    funext y
    exact avg_pullback w π (Finset.univ \ S) G y
  calc productFull (flatWeight w) (S.map (rowPermutation s M π).toEmbedding)
        (productAverage (flatWeight w)
          ((Finset.univ \ S).map (rowPermutation s M π).toEmbedding) G)
        (rowPush (s := s) (M := M) (α := α) π x)
      = productFull (flatWeight w) S
        (fun z => productAverage (flatWeight w)
          ((Finset.univ \ S).map (rowPermutation s M π).toEmbedding) G
          (rowPush (s := s) (M := M) (α := α) π z))
        x := full_pullback w π S _ _
    _ = productFull (flatWeight w) S
        (productAverage (flatWeight w) (Finset.univ \ S)
          (fun z => G (rowPush (s := s) (M := M) (α := α) π z))) x := by
        rw [hcomp]
lemma anova_energy_invariant (w: ∀ g, α g → ℝ)
    (f : ProbeSample α M → ℂ)
    (hsym : ∀ (π : Fin s → Equiv.Perm (Fin M)) x,
      f (fun g i => x g (π g i)) = f x)
    (π : Fin s → Equiv.Perm (Fin M)) (S : Finset (RowSite s M)) :
    productSqNorm (flatWeight w)
        (productAnova (flatWeight w) Finset.univ
          (S.map (rowPermutation s M π).toEmbedding)
          (fun y => f (flattenRows.symm y))) =
      productSqNorm (flatWeight w)
        (productAnova (flatWeight w) Finset.univ S
          (fun y => f (flattenRows.symm y))) := by
  let G : ProductSample (FlatAlphabet α M) → ℂ :=
    fun y => f (flattenRows.symm y)
  have hG : (fun z => G (rowPush (s := s) (M := M) (α := α) π z)) = G := by
    funext y
    exact symmetric_pushforward_invariant f hsym π y
  have hpoint : ∀ y, productAnova (flatWeight w) Finset.univ
      (S.map (rowPermutation s M π).toEmbedding) G
      (rowPush (s := s) (M := M) (α := α) π y) =
      productAnova (flatWeight w) Finset.univ S G y := by
    intro y
    have h := anova_pullback (s := s) (M := M) (α := α) w π S G y
    rwa [hG] at h
  unfold productSqNorm
  symm
  apply Fintype.sum_equiv (rowSampleEquiv (s := s) (M := M) (α := α) π)
  intro y
  show productWeight (flatWeight w) y *
      ‖productAnova (flatWeight w) Finset.univ S G y‖ ^ 2 =
    productWeight (flatWeight w) (rowPush (s := s) (M := M) (α := α) π y) *
      ‖productAnova (flatWeight w) Finset.univ
        (S.map (rowPermutation s M π).toEmbedding) G
        (rowPush (s := s) (M := M) (α := α) π y)‖ ^ 2
  rw [flatWeight_pushforward, hpoint]
end
end Erdos821.P4Proj
theorem Erdos821.P4Probe.RowAnovaInvariantTask_proof :
    Erdos821.P4Probe.RowAnovaInvariantTask := by
  intro s M α _ w f hsym π S
  exact Erdos821.P4Proj.anova_energy_invariant w f hsym π S
end

section
namespace Erdos821.S34Core
theorem ideal_inputs_of_finite_tasks
    (hcount : P4Probe.ProbeCountingTask)
    (hinvariant : P4Probe.RowAnovaInvariantTask)
    (hcancel : P4Probe.FiniteProbeCancellationTask) : Blueprint.IdealInputs :=
  ideal_inputs_of_probe (P4Probe.symmetricProbeTask_of_finite
    (P4Probe.symmetricFullComponentTask_of_counting hcount hinvariant) hcancel)
theorem ideal_inputs_of_remaining_tasks
    (hinvariant : P4Probe.RowAnovaInvariantTask)
    (hcancel : P4Probe.FiniteProbeCancellationTask) : Blueprint.IdealInputs :=
  ideal_inputs_of_finite_tasks P4Probe.ProbeCountingTask_proof hinvariant hcancel
theorem ideal_inputs_of_cancellation_task
    (hcancel : P4Probe.FiniteProbeCancellationTask) : Blueprint.IdealInputs :=
  ideal_inputs_of_remaining_tasks P4Probe.RowAnovaInvariantTask_proof hcancel
end Erdos821.S34Core
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Probe
open Blueprint.Graph
noncomputable section
lemma graph_mu_pos (P: PrimeGroups) (g: P.Group) (hV: 0 < P.V g)
    (p : P.Prime g) : 0 < P.mu g p := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast (P.prime g p.val p.property).pos
  exact inv_pos.mpr (mul_pos hV hp)
lemma graph_mu_sum (P: PrimeGroups) (g: P.Group) (hV: 0 < P.V g) :
    ∑ p : P.Prime g, P.mu g p = 1 := by
  have hs : ∑ p : P.Prime g, (p.val : ℝ)⁻¹ = P.V g := by
    change (∑ p ∈ (P.primes g).attach, (p.val : ℝ)⁻¹) =
      ∑ p ∈ P.primes g, (p : ℝ)⁻¹
    exact Finset.sum_attach (P.primes g) (fun p : ℕ => (p : ℝ)⁻¹)
  simp only [PrimeGroups.mu, mul_inv_rev]
  rw [← Finset.sum_mul, hs, mul_inv_cancel₀ hV.ne']
lemma idealMass_pos (P: PrimeGroups) (M: ℕ) (hV: ∀ g, 0 < P.V g)
    (a : P.BigLabels M) : 0 < P.idealMass a := by
  apply Finset.prod_pos
  intro g _
  exact Finset.prod_pos (fun i _ => graph_mu_pos P g.val (hV g.val) (a g i))
lemma idealMass_sum (P: PrimeGroups) (M: ℕ) (hV: ∀ g, 0 < P.V g) :
    ∑ a : P.BigLabels M, P.idealMass a = 1 := by
  unfold PrimeGroups.idealMass
  trans ∏ g : P.BigGroup, ∑ a : Fin M → P.Prime g.val, ∏ i, P.mu g.val (a i)
  · exact (Fintype.prod_sum (fun (g : P.BigGroup) (a : Fin M → P.Prime g.val) =>
      ∏ i, P.mu g.val (a i))).symm
  apply Finset.prod_eq_one
  intro g _
  trans ∏ _i : Fin M, ∑ a : P.Prime g.val, P.mu g.val a
  · exact (Fintype.prod_sum (fun (_i : Fin M) (a : P.Prime g.val) => P.mu g.val a)).symm
  · simp only [graph_mu_sum P g.val (hV g.val), Finset.prod_const_one]
lemma bigAuxMass_sum {P: PrimeGroups} {J ell m: ℕ} (ν: Pattern P J ell m)
    (hV : ∀ g, 0 < P.V g) : ∑ u : P.BigAux J, ν.bigAuxMass u = 1 :=
  idealMass_sum P J hV
lemma idealMass_act (P: PrimeGroups) {M: ℕ} (π: P.BigPermutations M)
    (a : P.BigLabels M) : P.idealMass (P.actBig π a) = P.idealMass a := by
  unfold PrimeGroups.idealMass PrimeGroups.actBig
  apply Finset.prod_congr rfl
  intro g _
  exact Equiv.prod_comp (π g) (fun i => P.mu g.val (a g i))
lemma weighted_sqrt_cauchy {β: Type*} [Fintype β]
    (w a b : β → ℝ) (hw : ∀ z, 0 ≤ w z) (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z) :
    (∑ z, w z * Real.sqrt (a z) * Real.sqrt (b z)) ≤
      Real.sqrt (∑ z, w z * a z) * Real.sqrt (∑ z, w z * b z) := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun z => w z * Real.sqrt (a z) * Real.sqrt (b z))
    (f := fun z => w z * a z) (g := fun z => w z * b z)
    (fun z _ => mul_nonneg (hw z) (ha z))
    (fun z _ => mul_nonneg (hw z) (hb z))
    (fun z _ => le_of_eq (by
      rw [mul_pow, mul_pow, Real.sq_sqrt (ha z), Real.sq_sqrt (hb z)]
      ring))
  have hsa : 0 ≤ ∑ z, w z * a z := Finset.sum_nonneg (fun z _ => mul_nonneg (hw z) (ha z))
  have hsb : 0 ≤ ∑ z, w z * b z := Finset.sum_nonneg (fun z _ => mul_nonneg (hw z) (hb z))
  have hsq : (Real.sqrt (∑ z, w z * a z) * Real.sqrt (∑ z, w z * b z)) ^ 2 =
      (∑ z, w z * a z) * (∑ z, w z * b z) := by
    rw [mul_pow, Real.sq_sqrt hsa, Real.sq_sqrt hsb]
  have hn : 0 ≤ Real.sqrt (∑ z, w z * a z) * Real.sqrt (∑ z, w z * b z) := by positivity
  nlinarith
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Probe
open Blueprint.Graph
noncomputable section
def splitBigLabels (P: PrimeGroups) (J ell: ℕ) :
    P.BigLabels (J + ell) ≃ P.BigLabels J × P.BigLabels ell where
  toFun a := (fun g i => a g (Fin.castAdd ell i), fun g i => a g (Fin.natAdd J i))
  invFun a := fun g => Fin.addCases (a.1 g) (a.2 g)
  left_inv a := by
    funext g i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  right_inv a := by
    apply Prod.ext <;> funext g i <;> simp
lemma idealMass_split (P: PrimeGroups) (J ell: ℕ) (a: P.BigLabels (J + ell)) :
    P.idealMass a = P.idealMass ((splitBigLabels P J ell a).1) *
      P.idealMass ((splitBigLabels P J ell a).2) := by
  unfold PrimeGroups.idealMass
  simp only [Fin.prod_univ_add]
  rw [Finset.prod_mul_distrib]
  rfl
lemma raw_shared_iff {P: PrimeGroups} {J ell m: ℕ} (g: P.Group) (i: Fin (J + ell)) :
    (rawPattern P J ell m).shared g i ↔ i.val < J := by
  constructor
  · rintro ⟨j, hj, _⟩
    have h := congrArg Fin.val hj
    exact h ▸ j.isLt
  · intro hi
    refine ⟨⟨i.val, hi⟩, ?_, ?_⟩
    · apply Fin.ext
      rfl
    · simp [rawPattern]
lemma raw_matches_prefix {P: PrimeGroups} {J ell m: ℕ}
    (a b : P.BigLabels (J + ell)) :
    (rawPattern P J ell m).matchesBig a b ↔
      (splitBigLabels P J ell a).1 = (splitBigLabels P J ell b).1 := by
  constructor
  · intro h
    funext g j
    exact h g (Fin.castAdd ell j) ((raw_shared_iff g.val _).mpr j.isLt)
  · intro h g i hi
    have hj : i.val < J := (raw_shared_iff g.val i).mp hi
    let j : Fin J := ⟨i.val, hj⟩
    have he : Fin.castAdd ell j = i := by apply Fin.ext; rfl
    have hv := congrFun (congrFun h g) j
    change a g (Fin.castAdd ell j) = b g (Fin.castAdd ell j) at hv
    rwa [he] at hv
lemma raw_freshMass_tail {P: PrimeGroups} {J ell m: ℕ} (b: P.BigLabels (J + ell)) :
    (rawPattern P J ell m).freshMass b = P.idealMass ((splitBigLabels P J ell b).2) := by
  unfold Pattern.freshMass PrimeGroups.idealMass
  apply Finset.prod_congr rfl
  intro g _
  rw [Fin.prod_univ_add]
  have hp : (∏ i : Fin J, if (rawPattern P J ell m).shared g.val (Fin.castAdd ell i)
      then (1 : ℝ) else P.mu g.val (b g (Fin.castAdd ell i))) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    rw [ite_eq_left ((raw_shared_iff g.val _).mpr i.isLt)]
  rw [hp, one_mul]
  apply Finset.prod_congr rfl
  intro i _
  have hi : ¬(rawPattern P J ell m).shared g.val (Fin.natAdd J i) := by
    rw [raw_shared_iff]
    change ¬J + i.val < J
    omega
  rw [ite_eq_right hi]
  rfl
def prefixProduct {P: PrimeGroups} {J: ℕ} (a: P.BigLabels J): ℕ :=
  ∏ g, ∏ i, (a g i).val
lemma raw_DBig_prefix {P: PrimeGroups} {J ell m: ℕ}
    (a : P.BigLabels (J + ell)) (u : P.BigAux J) :
    (rawPattern P J ell m).DBig a u = prefixProduct ((splitBigLabels P J ell a).1) := by
  unfold Pattern.DBig prefixProduct
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  simp only [rawPattern, Finset.notMem_empty, ite_false]
  rfl
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Probe
open Blueprint.Graph
noncomputable section
lemma weighted_pair_le {β: Type*} [Fintype β]
    (w : β → ℝ) (hw : ∀ z, 0 ≤ w z) (f g multiplier : β → ℂ)
    (hm : ∀ z, ‖multiplier z‖ ≤ 1) :
    ‖∑ z, (w z : ℂ) * star (f z) * g z * multiplier z‖ ≤
      Real.sqrt (∑ z, w z * ‖f z‖ ^ 2) * Real.sqrt (∑ z, w z * ‖g z‖ ^ 2) := by
  have hcs := weighted_sqrt_cauchy w (fun z => ‖f z‖ ^ 2) (fun z => ‖g z‖ ^ 2)
    hw (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have hc : (∑ z, w z * ‖f z‖ * ‖g z‖) ≤
      Real.sqrt (∑ z, w z * ‖f z‖ ^ 2) * Real.sqrt (∑ z, w z * ‖g z‖ ^ 2) := by
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hcs
  calc
    _ ≤ ∑ z, ‖(w z : ℂ) * star (f z) * g z * multiplier z‖ := norm_sum_le _ _
    _ ≤ ∑ z, w z * ‖f z‖ * ‖g z‖ := by
      apply Finset.sum_le_sum
      intro z _
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw z)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hm z)
        (mul_nonneg (mul_nonneg (hw z) (norm_nonneg _)) (norm_nonneg _))
    _ ≤ _ := hc
def finiteRestrict {β: Type*} (s: Finset β) (f: β → ℂ) (z: β): ℂ :=
  if z ∈ s then f z else 0
lemma finiteRestrict_sqNorm {β: Type*} [Fintype β] (w: β → ℝ)
    (s : Finset β) (f : β → ℂ) :
    (∑ z, w z * ‖finiteRestrict s f z‖ ^ 2) = ∑ z ∈ s, w z * ‖f z‖ ^ 2 := by
  simp only [finiteRestrict, apply_ite, norm_zero]
  simp [Finset.univ_inter]
lemma normBound_of_full_pair {β: Type*} [Fintype β] (w: β → ℝ)
    (K : β → β → ℂ) (C : ℝ)
    (hK : ∀ f g : β → ℂ,
      ‖∑ a, ∑ b, (w a : ℂ) * star (f a) * K a b * g b‖ ≤
        C * Real.sqrt (∑ a, w a * ‖f a‖ ^ 2) * Real.sqrt (∑ b, w b * ‖g b‖ ^ 2)) :
    NormBound w K C := by
  intro s t f g
  have h := hK (finiteRestrict s f) (finiteRestrict t g)
  rw [finiteRestrict_sqNorm, finiteRestrict_sqNorm] at h
  have hp : (∑ a, ∑ b, (w a : ℂ) * star (finiteRestrict s f a) * K a b * finiteRestrict t g b) =
      ∑ a ∈ s, ∑ b ∈ t, (w a : ℂ) * star (f a) * K a b * g b := by
    simp only [finiteRestrict, apply_ite, star_zero, ite_mul, mul_zero, zero_mul]
    simp [Finset.univ_inter]
  rw [hp] at h
  exact h
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Probe
open Blueprint.Graph
noncomputable section
lemma finite_schur {β: Type*} [Fintype β] (mass: β → ℝ) (K: β → β → ℂ) (C: ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C)
    (hrow : ∀ a, ∑ b, ‖K a b‖ ≤ C)
    (hcol : ∀ b, ∑ a, mass a * ‖K a b‖ ≤ C * mass b) :
    NormBound mass K C := by
  apply normBound_of_full_pair
  intro f g
  let w : β × β → ℝ := fun z => mass z.1 * ‖K z.1 z.2‖
  have hw : ∀ z, 0 ≤ w z := fun z => mul_nonneg (hm z.1) (norm_nonneg _)
  have hu : (∑ z : β × β, w z * ‖f z.1‖ ^ 2) ≤ C * ∑ a, mass a * ‖f a‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    dsimp [w]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    calc
      (∑ b, mass a * ‖K a b‖ * ‖f a‖ ^ 2) =
          mass a * ‖f a‖ ^ 2 * ∑ b, ‖K a b‖ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ ≤ mass a * ‖f a‖ ^ 2 * C :=
        mul_le_mul_of_nonneg_left (hrow a) (mul_nonneg (hm a) (sq_nonneg _))
      _ = _ := by ring
  have hv : (∑ z : β × β, w z * ‖g z.2‖ ^ 2) ≤ C * ∑ b, mass b * ‖g b‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    dsimp [w]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    calc
      (∑ a, mass a * ‖K a b‖ * ‖g b‖ ^ 2) =
          (∑ a, mass a * ‖K a b‖) * ‖g b‖ ^ 2 := by rw [Finset.sum_mul]
      _ ≤ (C * mass b) * ‖g b‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hcol b) (sq_nonneg _)
      _ = _ := by ring
  have hcs := weighted_sqrt_cauchy w (fun z => ‖f z.1‖ ^ 2) (fun z => ‖g z.2‖ ^ 2)
    hw (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have hnorm : ‖∑ a, ∑ b, (mass a : ℂ) * star (f a) * K a b * g b‖ ≤
      ∑ z : β × β, w z * Real.sqrt (‖f z.1‖ ^ 2) * Real.sqrt (‖g z.2‖ ^ 2) := by
    rw [Fintype.sum_prod_type]
    simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    calc
      _ ≤ ∑ a, ∑ b, ‖(mass a : ℂ) * star (f a) * K a b * g b‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hm a), w]
        ring
  have hNF : 0 ≤ ∑ a, mass a * ‖f a‖ ^ 2 :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hm a) (sq_nonneg _))
  have hNG : 0 ≤ ∑ b, mass b * ‖g b‖ ^ 2 :=
    Finset.sum_nonneg (fun b _ => mul_nonneg (hm b) (sq_nonneg _))
  calc
    _ ≤ Real.sqrt (∑ z : β × β, w z * ‖f z.1‖ ^ 2) *
        Real.sqrt (∑ z : β × β, w z * ‖g z.2‖ ^ 2) := hnorm.trans hcs
    _ ≤ Real.sqrt (C * ∑ a, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (C * ∑ b, mass b * ‖g b‖ ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hC, Real.sqrt_mul hC]
      calc
        _ = (Real.sqrt C) ^ 2 * Real.sqrt (∑ a, mass a * ‖f a‖ ^ 2) *
            Real.sqrt (∑ b, mass b * ‖g b‖ ^ 2) := by ring
        _ = _ := by rw [Real.sq_sqrt hC]
end
end Erdos821.P4Probe
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
