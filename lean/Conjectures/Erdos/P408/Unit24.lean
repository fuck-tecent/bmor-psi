import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit17
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit19
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit20
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit22
import Conjectures.Erdos.P408.Unit23
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Int.Star
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.Rat.Star
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.UniformSpace.Uniformizable

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Lowrank
open Erdos821.Blueprint.Graph Erdos821.S2Core
open scoped Erdos821.P3Lowrank
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
variable (A: Model F P J m) (n B: ℕ)
def initF (w: Fin (Fintype.card (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)) → Prop → ℕ → ℂ)
    (U : Finset (Fin (Fintype.card (Erdos821.S2Core.BirthAddress P (J + F.ell) n B))))
    (s : P.MemoryState (J + F.ell)) : ℂ :=
  ∏ j ∈ U.filter (fun j => addrLoc (addrIdx P (J + F.ell) n B j) = .inl ()),
    w j True (initVal (addrIdx P (J + F.ell) n B j) s)
def ghostF (w: Fin (Fintype.card (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)) → Prop → ℕ → ℂ)
    (U : Finset (Fin (Fintype.card (Erdos821.S2Core.BirthAddress P (J + F.ell) n B))))
    (i : Fin (n + 1)) (s t : P.MemoryState (J + F.ell)) (c : Erdos821.S2Core.GhostChoice s t) : ℂ :=
  ∏ j ∈ U.filter (fun j => addrLoc (addrIdx P (J + F.ell) n B j) = .inr (.inr i)),
    w j (ghostPerf (addrIdx P (J + F.ell) n B j) c) (ghostVal (addrIdx P (J + F.ell) n B j) c)
def edgeF (w: Fin (Fintype.card (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)) → Prop → ℕ → ℂ)
    (U : Finset (Fin (Fintype.card (Erdos821.S2Core.BirthAddress P (J + F.ell) n B))))
    (i : Fin n) (s t : P.MemoryState (J + F.ell)) (c : Erdos821.S2Core.EdgeChoice A s) : ℂ :=
  ∏ j ∈ U.filter (fun j => addrLoc (addrIdx P (J + F.ell) n B j) = .inr (.inl i)),
    w j (edgePerf A (addrIdx P (J + F.ell) n B j) c)
      (edgeVal A (addrIdx P (J + F.ell) n B j) t c)
theorem mem_performedFin (H: Erdos821.S2Core.MemoryHistory A n)
    (j : Fin (Fintype.card (Erdos821.S2Core.BirthAddress P (J + F.ell) n B))) :
    j ∈ H.performedFin B ↔ H.addressPerformed B (addrIdx P (J + F.ell) n B j) := by
  simp [Erdos821.S2Core.MemoryHistory.performedFin, addrIdx]
theorem phi_factor (w: Fin (Fintype.card (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)) → Prop → ℕ → ℂ)
    (U : Finset (Fin (Fintype.card (Erdos821.S2Core.BirthAddress P (J + F.ell) n B))))
    (H : Erdos821.S2Core.MemoryHistory A n) :
    ∏ j ∈ U, w j (j ∈ H.performedFin B) (H.valueFin B j) =
      localFactor A n (initF n B w U) (ghostF n B w U) (edgeF A n B w U) H := by
  rw [← Finset.prod_fiberwise U (fun j => addrLoc (addrIdx P (J + F.ell) n B j)),
    Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique]
  have h1 : (∏ j ∈ U.filter (fun j => addrLoc (addrIdx P (J + F.ell) n B j) = .inl default),
      w j (j ∈ H.performedFin B) (H.valueFin B j)) = initF n B w U (H.before 0) := by
    unfold initF
    apply Finset.prod_congr (Finset.filter_congr (fun _ _ => Iff.rfl))
    intro j hj
    have hl := (Finset.mem_filter.mp hj).2
    have hloc := loc_init H B _ hl
    have hp : (j ∈ H.performedFin B) = True :=
      propext ⟨fun _ => trivial, fun _ => (mem_performedFin A n B H j).mpr hloc.1⟩
    rw [hp]
    exact congrArg _ hloc.2
  have h2 : ∀ i : Fin (n + 1),
      (∏ j ∈ U.filter (fun j => addrLoc (addrIdx P (J + F.ell) n B j) = .inr (.inr i)),
        w j (j ∈ H.performedFin B) (H.valueFin B j)) =
        ghostF n B w U i (H.before i) (H.after i) (H.ghost i) := by
    intro i
    unfold ghostF
    apply Finset.prod_congr (Finset.filter_congr (fun _ _ => Iff.rfl))
    intro j hj
    have hl := (Finset.mem_filter.mp hj).2
    have hloc := loc_ghost H B _ i hl
    have hp : (j ∈ H.performedFin B) = ghostPerf (addrIdx P (J + F.ell) n B j) (H.ghost i) :=
      propext ((mem_performedFin A n B H j).trans hloc.1)
    rw [hp]
    exact congrArg _ hloc.2
  have h3 : ∀ i : Fin n,
      (∏ j ∈ U.filter (fun j => addrLoc (addrIdx P (J + F.ell) n B j) = .inr (.inl i)),
        w j (j ∈ H.performedFin B) (H.valueFin B j)) =
        edgeF A n B w U i (H.after i.castSucc) (H.before i.succ) (H.edge i) := by
    intro i
    unfold edgeF
    apply Finset.prod_congr (Finset.filter_congr (fun _ _ => Iff.rfl))
    intro j hj
    have hl := (Finset.mem_filter.mp hj).2
    have hloc := loc_edge H B _ i hl
    have hp : (j ∈ H.performedFin B) = edgePerf A (addrIdx P (J + F.ell) n B j) (H.edge i) :=
      propext ((mem_performedFin A n B H j).trans hloc.1)
    rw [hp]
    exact congrArg _ hloc.2
  rw [h1]
  simp only [h2, h3, localFactor]
  ring
theorem addressValue_lt (H: Erdos821.S2Core.MemoryHistory A n) (x: Erdos821.S2Core.BirthAddress P (J + F.ell) n B) :
    H.addressValue B x < P.allPrimes.sup id + 1 := by
  have hp : ∀ (g : P.Group) (p : P.Prime g), p.val < P.allPrimes.sup id + 1 := fun g p =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (group_prime_mem_all g p))
  rcases x with ⟨g, h⟩ | ⟨i, g, h⟩ | ⟨i, g, h⟩
  · exact hp _ _
  · exact hp _ _
  · simp only [Erdos821.S2Core.MemoryHistory.addressValue]
    split_ifs
    · exact hp _ _
    · omega
def affected (U: Finset (Fin (Fintype.card (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)))): Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃ j ∈ U, addrLoc (addrIdx P (J + F.ell) n B j) = .inr (.inl i))
theorem card_affected_le (U: Finset (Fin (Fintype.card (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)))) :
    (affected (F := F) (J := J) n B U).card ≤ U.card := by
  let emb : Fin n ↪ Unit ⊕ (Fin n ⊕ Fin (n + 1)) :=
    ⟨fun i => .inr (.inl i), fun a b h => by simpa using h⟩
  calc (affected (F := F) (J := J) n B U).card
      = ((affected (F := F) (J := J) n B U).map emb).card := (Finset.card_map _).symm
    _ ≤ (U.image (fun j => addrLoc (addrIdx P (J + F.ell) n B j))).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨j, hj, hl⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_image.mpr ⟨j, hj, hl⟩
    _ ≤ U.card := Finset.card_image_le
theorem edgeF_unaffected (w: Fin (Fintype.card (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)) → Prop → ℕ → ℂ)
    (U : Finset (Fin (Fintype.card (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)))) (i : Fin n)
    (hi : i ∉ affected (F := F) (J := J) n B U) :
    edgeF A n B w U i = fun _ _ _ => 1 := by
  funext s t c
  unfold edgeF
  rw [Finset.filter_eq_empty_iff.mpr, Finset.prod_empty]
  intro j hj hl
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, hl⟩)
theorem norm_prod_le_one {ι: Type*} (S: Finset ι) (f: ι → ℂ) (hf: ∀ i ∈ S, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ S, f i‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) hf
end Erdos821.P3Lowrank
open Erdos821.Blueprint.Graph Erdos821.S2Core Erdos821.P3Lowrank in
open scoped Erdos821.P3Lowrank in
theorem Erdos821.S2Core.LowRankMemoryTask_proof: Erdos821.S2Core.LowRankMemoryTask := by
  intro F P J m n B A rho theta CG CE CA hCG hCE hCEA hmass hG hEA hE pi hpi
  obtain ⟨Ξ, hΞ, mm, hnorm, hcard, hrep⟩ :=
    exists_represents (P.allPrimes.sup id + 1) (Nat.succ_pos _) pi hpi
  let U := pi.biUnion id
  let Aff := affected (F := F) (J := J) n B U
  let c : Fin n → ℝ := fun i => if i ∈ Aff then CA else CE
  let LF : Ξ → Erdos821.S2Core.MemoryHistory A n → ℂ := fun ξ =>
    localFactor A n (initF n B (mm ξ) U) (ghostF n B (mm ξ) U) (edgeF A n B (mm ξ) U)
  have hcardC : (Fintype.card Ξ : ℂ) ≠ 0 := by exact_mod_cast hcard.ne'
  have hexpr : lowRankHistoryExpression A n B rho theta pi =
      (Fintype.card Ξ : ℂ)⁻¹ * ∑ ξ, ∑ d : BoundedHistoryData A n B,
        (if (mkH d).Valid then (mkH d).Weight rho theta * LF ξ (mkH d) else 0) := by
    unfold lowRankHistoryExpression
    rw [tsum_trunc A n B _ (fun H hH => ite_eq_right (fun h => hH h.2.1))]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    have hT := mkH_truncated d
    have hr := hrep ((mkH d).performedFin B) ((mkH d).valueFin B)
      (fun j => addressValue_lt A n B (mkH d) _)
    have key : (Fintype.card Ξ : ℂ)⁻¹ * ∑ ξ, LF ξ (mkH d) =
        if birthEvent ((mkH d).performedFin B) ((mkH d).valueFin B) pi then 1 else 0 := by
      rw [hr]
      congr 1
      apply Finset.sum_congr rfl
      intro ξ _
      exact (phi_factor A n B (mm ξ) U (mkH d)).symm
    by_cases hV : (mkH d).Valid
    · simp only [ite_eq_left hV]
      calc (if (mkH d).Valid ∧ (mkH d).Truncated B ∧
            birthEvent ((mkH d).performedFin B) ((mkH d).valueFin B) pi then
            (mkH d).Weight rho theta else 0)
          = (mkH d).Weight rho theta *
              (if birthEvent ((mkH d).performedFin B) ((mkH d).valueFin B) pi then 1 else 0) := by
            by_cases hev : birthEvent ((mkH d).performedFin B) ((mkH d).valueFin B) pi
            · rw [ite_eq_left ⟨hV, hT, hev⟩, ite_eq_left hev, mul_one]
            · rw [ite_eq_right (fun h => hev h.2.2), ite_eq_right hev, mul_zero]
        _ = (mkH d).Weight rho theta * ((Fintype.card Ξ : ℂ)⁻¹ * ∑ ξ, LF ξ (mkH d)) := by
            rw [key]
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ξ _
            ring
    · rw [ite_eq_right (fun h => hV h.1)]
      simp only [ite_eq_right hV, Finset.sum_const_zero, mul_zero]
  have hc : ∀ i, 0 ≤ c i := by
    intro i
    simp only [c]
    split_ifs <;> linarith
  have hloc : ∀ ξ, ‖∑ d : BoundedHistoryData A n B,
      (if (mkH d).Valid then (mkH d).Weight rho theta * LF ξ (mkH d) else 0)‖ ≤
        initialMemoryBoundaryMass A n * CG ^ (n + 1) * ∏ i, c i := by
    intro ξ
    apply local_history_bound A n B rho theta CG c _ _ _ hmass hCG hc
    · intro s
      exact norm_prod_le_one _ _ fun j _ => hnorm _ _ _ _
    · intro i
      exact hG i _ (fun s t c' => norm_prod_le_one _ _ fun j _ => hnorm _ _ _ _)
    · intro i
      by_cases hi : i ∈ Aff
      · have hci : c i = CA := ite_eq_left hi
        rw [hci]
        exact hEA i _ (fun s t c' => norm_prod_le_one _ _ fun j _ => hnorm _ _ _ _)
      · have hci : c i = CE := ite_eq_right hi
        rw [hci, edgeF_unaffected A n B (mm ξ) U i hi]
        exact hE i
  have hk : Aff.card ≤ 2 * birthRank pi :=
    (card_affected_le n B U).trans (birth_support_le pi hpi)
  have hratio : 1 ≤ CA / CE := (one_le_div hCE).mpr hCEA
  have hprod : ∏ i, c i = CE ^ n * (CA / CE) ^ Aff.card := by
    have hci : ∀ i, c i = CE * (if i ∈ Aff then CA / CE else 1) := by
      intro i
      simp only [c]
      split_ifs
      · field_simp
      · ring
    simp only [hci]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_ite_mem_univ, Finset.prod_const]
  have hM : 0 ≤ initialMemoryBoundaryMass A n :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hfinal : initialMemoryBoundaryMass A n * CG ^ (n + 1) * ∏ i, c i ≤
      initialMemoryBoundaryMass A n * CG ^ (n + 1) * CE ^ n * (CA / CE) ^ (2 * birthRank pi) := by
    rw [hprod, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hratio hk)
    exact mul_nonneg (mul_nonneg hM (pow_nonneg hCG _)) (pow_nonneg hCE.le _)
  rw [hexpr]
  calc ‖(Fintype.card Ξ : ℂ)⁻¹ * ∑ ξ, ∑ d : BoundedHistoryData A n B,
        (if (mkH d).Valid then (mkH d).Weight rho theta * LF ξ (mkH d) else 0)‖
      ≤ (Fintype.card Ξ : ℝ)⁻¹ * ∑ ξ : Ξ,
          (initialMemoryBoundaryMass A n * CG ^ (n + 1) * ∏ i, c i) := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => hloc ξ)
    _ = initialMemoryBoundaryMass A n * CG ^ (n + 1) * ∏ i, c i := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by exact_mod_cast hcard.ne'), one_mul]
    _ ≤ _ := hfinal
end
end

section
open Filter
open Erdos821.Blueprint.Graph
noncomputable section
namespace Erdos821.S2Contr
theorem normBound_mono {α: Type*} {mass: α → ℝ} {K: α → α → ℂ}
    {C D : ℝ} (hCD : C ≤ D) (hK : NormBound mass K C) :
    NormBound mass K D := by
  intro s t f g
  calc
    _ ≤ C * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2) := hK s t f g
    _ ≤ D * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_right
      · apply mul_le_mul_of_nonneg_right hCD
        exact Real.sqrt_nonneg _
      · exact Real.sqrt_nonneg _
private theorem choose_lower_linear (ell: ℕ) (hell: 0 < ell) (J: ℕ) :
    J + 1 ≤ Nat.choose (J + ell) ell := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hrec : Nat.choose (J + 1 + ell) ell =
        Nat.choose (J + ell) (ell - 1) + Nat.choose (J + ell) ell := by
      calc
        Nat.choose (J + 1 + ell) ell =
            Nat.choose (J + ell).succ (ell - 1).succ := by
              congr 2 <;> omega
        _ = Nat.choose (J + ell) (ell - 1) +
            Nat.choose (J + ell) (ell - 1).succ := Nat.choose_succ_succ _ _
        _ = _ := by rw [show (ell - 1).succ = ell by omega]
    have hpos : 0 < Nat.choose (J + ell) (ell - 1) :=
      Nat.choose_pos (by omega)
    rw [hrec]
    omega
private theorem log_choose_tendsto (ell: ℕ) (hell: 0 < ell) :
    Tendsto (fun J : ℕ => Real.log (Nat.choose (J + ell) ell : ℝ)) atTop atTop := by
  have hsucc : Tendsto (fun J : ℕ => J + 1) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [Filter.eventually_ge_atTop b] with J hJ
    omega
  have hcast : Tendsto (fun J : ℕ => ((J + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hsucc
  apply Filter.tendsto_atTop_mono ?_ (Real.tendsto_log_atTop.comp hcast)
  intro J
  change Real.log ((J + 1 : ℕ) : ℝ) ≤
    Real.log (Nat.choose (J + ell) ell : ℝ)
  apply Real.log_le_log
  · positivity
  · exact_mod_cast choose_lower_linear ell hell J
private theorem omission_power_lower (F: FixedData) (P: PrimeGroups)
    (J : ℕ) (x : ℝ) (hL : 0 < L x)
    (hsmall : F.c₀ * T x ≤ (P.smallGroups.card : ℝ)) :
    (L x) ^ (F.c₀ * Real.log (Nat.choose (J + F.ell) F.ell : ℝ)) ≤
      (omissionNumber F P J : ℝ) := by
  let c : ℕ := Nat.choose (J + F.ell) F.ell
  have hcposN : 0 < c := by
    dsimp [c]
    exact Nat.choose_pos (by omega)
  have hcpos : 0 < (c : ℝ) := by exact_mod_cast hcposN
  have hcOne : 1 ≤ (c : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hcposN)
  have hOpos : 0 < (omissionNumber F P J : ℝ) := by
    unfold omissionNumber
    positivity
  have hlogc : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hcOne
  have hlogO : Real.log (omissionNumber F P J : ℝ) =
      (P.smallGroups.card : ℝ) * Real.log (c : ℝ) := by
    simp [omissionNumber, c, Nat.cast_pow, Real.log_pow]
  have hlog : Real.log (L x) * (F.c₀ * Real.log (c : ℝ)) ≤
      Real.log (omissionNumber F P J : ℝ) := by
    rw [show Real.log (L x) = T x by rfl, hlogO]
    have hmul := mul_le_mul_of_nonneg_right hsmall hlogc
    calc
      T x * (F.c₀ * Real.log (c : ℝ)) =
          (F.c₀ * T x) * Real.log (c : ℝ) := by ring
      _ ≤ (P.smallGroups.card : ℝ) * Real.log (c : ℝ) := hmul
  rw [Real.rpow_def_of_pos hL]
  calc
    Real.exp (Real.log (L x) * (F.c₀ * Real.log (c : ℝ))) ≤
        Real.exp (Real.log (omissionNumber F P J : ℝ)) :=
      Real.exp_le_exp.mpr hlog
    _ = (omissionNumber F P J : ℝ) := Real.exp_log hOpos
private theorem rpow_mono_exp {x a b: ℝ} (hx: 1 ≤ x) (hab: a ≤ b) :
    x ^ a ≤ x ^ b := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos hxpos]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left hab (Real.log_nonneg hx)
private theorem gap_two_bound (x G: ℝ) (hx: 4 ≤ x) :
    4 * x ^ (-G - 2) ≤ (1 / 2 : ℝ) * x ^ (-G) := by
  have hxpos : 0 < x := by linarith
  have hx2 : 8 ≤ x ^ (2 : ℕ) := by nlinarith [sq_nonneg (x - 4)]
  have hfrac : 4 / x ^ (2 : ℕ) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < x ^ (2 : ℕ))).2
    nlinarith
  have hpow2 : x ^ (-2 : ℝ) = (x ^ (2 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hxpos.le]
    exact congrArg (fun z : ℝ => z⁻¹) (Real.rpow_natCast x 2)
  have hadd : x ^ (-G - 2) = x ^ (-G) * x ^ (-2 : ℝ) := by
    rw [show -G - 2 = -G + (-2) by ring, Real.rpow_add hxpos]
  calc
    4 * x ^ (-G - 2) = (4 / x ^ (2 : ℕ)) * x ^ (-G) := by
      rw [hadd, hpow2]
      ring
    _ ≤ (1 / 2 : ℝ) * x ^ (-G) :=
      mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg hxpos.le _)
private theorem gap_four_bound (x G: ℝ) (hx: 4 ≤ x) :
    2 * x ^ (-G - 4) ≤ (1 / 2 : ℝ) * x ^ (-G) := by
  have hxpos : 0 < x := by linarith
  have hx2 : 8 ≤ x ^ (2 : ℕ) := by nlinarith [sq_nonneg (x - 4)]
  have hx4 : 4 ≤ x ^ (4 : ℕ) := by
    nlinarith [sq_nonneg (x ^ (2 : ℕ) - 4)]
  have hfrac : 2 / x ^ (4 : ℕ) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < x ^ (4 : ℕ))).2
    nlinarith
  have hpow4 : x ^ (-4 : ℝ) = (x ^ (4 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hxpos.le]
    exact congrArg (fun z : ℝ => z⁻¹) (Real.rpow_natCast x 4)
  have hadd : x ^ (-G - 4) = x ^ (-G) * x ^ (-4 : ℝ) := by
    rw [show -G - 4 = -G + (-4) by ring, Real.rpow_add hxpos]
  calc
    2 * x ^ (-G - 4) = (2 / x ^ (4 : ℕ)) * x ^ (-G) := by
      rw [hadd, hpow4]
      ring
    _ ≤ (1 / 2 : ℝ) * x ^ (-G) :=
      mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg hxpos.le _)
private theorem rare_decay_bound (F: FixedData) (P: PrimeGroups) (J: ℕ)
    (Ca G : ℝ) (x : ℝ) (hL : 4 ≤ L x)
    (hsmall : F.c₀ * T x ≤ (P.smallGroups.card : ℝ))
    (hgain : Ca + G + 3 < (F.c₀ / 2) *
      Real.log (Nat.choose (J + F.ell) F.ell : ℝ)) :
    2 * (L x) ^ Ca * Real.sqrt ((memoryCutoff x : ℝ) / omissionNumber F P J) ≤
      (1 / 2 : ℝ) * (L x) ^ (-G) := by
  let c : ℝ := Nat.choose (J + F.ell) F.ell
  let d : ℝ := (F.c₀ / 2) * Real.log c
  have hLpos : 0 < L x := by linarith
  have hcut : (memoryCutoff x : ℝ) ≤ 2 * (L x) ^ (2 : ℕ) := by
    have hceil : (memoryCutoff x : ℝ) < (L x) ^ (2 : ℕ) + 1 := by
      simpa only [memoryCutoff] using
        (Nat.ceil_lt_add_one (sq_nonneg (L x)))
    have hLsq : 1 ≤ (L x) ^ (2 : ℕ) := by
      nlinarith [sq_nonneg (L x - 4)]
    linarith
  have hO : (L x) ^ (F.c₀ * Real.log c) ≤ (omissionNumber F P J : ℝ) := by
    simpa [c] using omission_power_lower F P J x hLpos hsmall
  have hE : (L x) ^ d ≤ Real.sqrt (omissionNumber F P J : ℝ) := by
    have hs := Real.sqrt_le_sqrt hO
    have hsEq : Real.sqrt ((L x) ^ (F.c₀ * Real.log c)) = (L x) ^ d := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]
      congr 1
      dsimp [d]
      ring
    rw [← hsEq]
    exact hs
  have hdiv : (memoryCutoff x : ℝ) / (omissionNumber F P J : ℝ) ≤
      (2 * (L x) ^ (2 : ℕ)) / (L x) ^ (F.c₀ * Real.log c) := by
    exact div_le_div₀ (by positivity) hcut
      (Real.rpow_pos_of_pos hLpos _) hO
  have hsqrtCut : Real.sqrt (2 * (L x) ^ (2 : ℕ)) =
      Real.sqrt 2 * L x := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs,
      abs_of_pos hLpos]
  have hsqrtO : Real.sqrt ((L x) ^ (F.c₀ * Real.log c)) = (L x) ^ d := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]
    congr 1
    dsimp [d]
    ring
  have hsqrtDiv : Real.sqrt ((2 * (L x) ^ (2 : ℕ)) /
      (L x) ^ (F.c₀ * Real.log c)) =
      Real.sqrt 2 * L x / (L x) ^ d := by
    rw [Real.sqrt_div (by positivity), hsqrtCut, hsqrtO]
  have hratio : Real.sqrt ((memoryCutoff x : ℝ) /
      (omissionNumber F P J : ℝ)) ≤ Real.sqrt 2 * L x / (L x) ^ d := by
    calc
      _ ≤ Real.sqrt ((2 * (L x) ^ (2 : ℕ)) /
          (L x) ^ (F.c₀ * Real.log c)) := Real.sqrt_le_sqrt hdiv
      _ = _ := hsqrtDiv
  have hcombine : (L x) ^ Ca * (Real.sqrt 2 * L x / (L x) ^ d) =
      Real.sqrt 2 * (L x) ^ (Ca + 1 - d) := by
    calc
      _ = Real.sqrt 2 * ((L x) ^ Ca * (L x) ^ (1 : ℝ)) / (L x) ^ d := by
        rw [Real.rpow_one]
        ring
      _ = Real.sqrt 2 * (L x) ^ (Ca + 1) / (L x) ^ d := by
        rw [← Real.rpow_add hLpos]
      _ = _ := by rw [Real.rpow_sub hLpos]; ring
  have hExp : Ca + 1 - d ≤ -G - 2 := by
    dsimp [d] at hgain ⊢
    linarith
  have hpow : (L x) ^ (Ca + 1 - d) ≤ (L x) ^ (-G - 2) :=
    rpow_mono_exp (by linarith) hExp
  have hs2 : 2 * Real.sqrt 2 ≤ (4 : ℝ) := by
    have hs : Real.sqrt 2 ≤ 2 := by
      calc
        Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by norm_num
    nlinarith
  calc
    2 * (L x) ^ Ca * Real.sqrt ((memoryCutoff x : ℝ) /
        omissionNumber F P J)
        ≤ 2 * (L x) ^ Ca * (Real.sqrt 2 * L x / (L x) ^ d) := by
          exact mul_le_mul_of_nonneg_left hratio
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))
    _ = 2 * Real.sqrt 2 * (L x) ^ (Ca + 1 - d) := by
      calc
        _ = 2 * ((L x) ^ Ca * (Real.sqrt 2 * L x / (L x) ^ d)) := by ring
        _ = 2 * (Real.sqrt 2 * (L x) ^ (Ca + 1 - d)) :=
          congrArg (fun z : ℝ => 2 * z) hcombine
        _ = _ := by ring
    _ ≤ 4 * (L x) ^ (-G - 2) := by
      calc
        _ ≤ 4 * (L x) ^ (Ca + 1 - d) :=
          mul_le_mul_of_nonneg_right hs2 (Real.rpow_nonneg hLpos.le _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ ≤ _ := gap_two_bound (L x) G hL
private theorem clean_decay_bound (G Eid Cs x: ℝ) (hL: 4 ≤ x)
    (hEid : G + Cs + 4 ≤ Eid) :
    2 * x ^ (-Eid + Cs) ≤ (1 / 2 : ℝ) * x ^ (-G) := by
  have hExp : -Eid + Cs ≤ -G - 4 := by linarith
  calc
    2 * x ^ (-Eid + Cs) ≤ 2 * x ^ (-G - 4) := by
      exact mul_le_mul_of_nonneg_left
        (rpow_mono_exp (by linarith) hExp) (by norm_num)
    _ ≤ _ := gap_four_bound x G hL
theorem WholeEdgeContractionTask_proof (F: FixedData) (r: MemoryParameters F) :
    Erdos821.S2Core.WholeEdgeContractionTask F r := by
  intro hRare hClean G hG
  obtain ⟨Cs, hCleanBound⟩ := hClean
  let Eid : ℝ := max 1 (G + Cs + 4)
  have hEid : 0 < Eid := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hEidLower : G + Cs + 4 ≤ Eid := le_max_right _ _
  refine ⟨Eid, hEid, ?_⟩
  intro m C₁
  obtain ⟨Ca, hRareBound⟩ := hRare m C₁
  have hChoose := log_choose_tendsto F.ell
    (lt_of_lt_of_le (by norm_num : 0 < (1 : ℕ)) F.ell_pos)
  let Jgain : ℝ := (2 / F.c₀) * (Ca + G + 4)
  have hJEventually : ∀ᶠ J : ℕ in atTop,
      Jgain ≤ Real.log (Nat.choose (J + F.ell) F.ell : ℝ) :=
    Filter.tendsto_atTop.1 hChoose Jgain
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.1 hJEventually
  have hScaleEventually : ∀ᶠ x : ℝ in atTop, 4 ≤ L x := by
    simpa [L] using (Filter.tendsto_atTop.1 Real.tendsto_log_atTop (4 : ℝ))
  obtain ⟨xScale, hScale⟩ := Filter.eventually_atTop.1 hScaleEventually
  refine ⟨J₀, ?_⟩
  intro J hJ C₂
  obtain ⟨xRare, hRareX⟩ := hRareBound J C₂
  obtain ⟨xClean, hCleanX⟩ := hCleanBound m C₁ J C₂ Eid hEid
  refine ⟨max xScale (max xRare xClean), ?_⟩
  intro x hx P hP A hA hk hk' hIdeal theta i
  have hxScale : 4 ≤ L x := hScale x (le_trans (le_max_left _ _) hx)
  have hsmall : F.c₀ * T x ≤ (P.smallGroups.card : ℝ) := hP.1
  have hJgain : Ca + G + 3 < (F.c₀ / 2) *
      Real.log (Nat.choose (J + F.ell) F.ell : ℝ) := by
    have h := hJ₀ J hJ
    have hc₀ : 0 < F.c₀ := F.c₀_pos
    have hscaled : Ca + G + 4 ≤ (F.c₀ / 2) *
        Real.log (Nat.choose (J + F.ell) F.ell : ℝ) := by
      calc
        _ = (F.c₀ / 2) * Jgain := by
          dsimp [Jgain]
          field_simp [ne_of_gt hc₀]
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    linarith
  have hxRare : xRare ≤ x := by
    apply le_trans _ hx
    exact le_trans (le_max_left xRare xClean)
      (le_max_right xScale (max xRare xClean))
  have hxClean : xClean ≤ x := by
    apply le_trans _ hx
    exact le_trans (le_max_right xRare xClean)
      (le_max_right xScale (max xRare xClean))
  have hRareAt := hRareX x hxRare P hP A hA hk hk' theta i
    (fun _ _ _ => (1 : ℂ)) (by intro s t c; simp)
  have hCleanAt := hCleanX x hxClean P hP A hA hk hk' hIdeal theta i
  have hrareConst := rare_decay_bound F P J Ca G x hxScale hsmall hJgain
  have hcleanConst := clean_decay_bound G Eid Cs (L x) hxScale hEidLower
  let keep : P.MemoryState (J + F.ell) → Prop :=
    fun s => P.memorySize s ≤ memoryCutoff x
  let Kclean : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℂ :=
    projectKernel keep (Erdos821.S2Core.memoryEdgeKernel A (N x) r.rho theta i .clean
      (fun _ _ _ => 1))
  let Kdirty : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℂ :=
    projectKernel keep (Erdos821.S2Core.memoryEdgeKernel A (N x) r.rho theta i .dirty
      (fun _ _ _ => 1))
  let Kall : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℂ :=
    projectKernel keep (Erdos821.S2Core.memoryEdgeKernel A (N x) r.rho theta i .all
      (fun _ _ _ => 1))
  have hKernel : Kall = fun s t => Kclean s t + Kdirty s t := by
    funext s t
    simp only [Kall, Kclean, Kdirty]
    have hAll := Erdos821.S2Core.memoryEdgeKernel_all A (N x) r.rho theta i
      (fun _ _ _ => (1 : ℂ)) s t
    by_cases hkeep : keep s ∧ keep t
    · simp only [projectKernel, ite_eq_left hkeep]
      exact hAll
    · simp [projectKernel, hkeep]
  have hCleanNorm : NormBound (P.memoryMass F J (N x)) Kclean
      (2 * (L x) ^ (-Eid + Cs)) := by
    simpa only [Kclean] using hCleanAt
  have hDirtyNorm : NormBound (P.memoryMass F J (N x)) Kdirty
      (2 * (L x) ^ Ca * Real.sqrt ((memoryCutoff x : ℝ) / omissionNumber F P J)) := by
    simpa only [Kdirty] using hRareAt
  have hSumNorm := Erdos821.S2Core.normBound_add (P.memoryMass F J (N x)) Kclean Kdirty
    (2 * (L x) ^ (-Eid + Cs))
    (2 * (L x) ^ Ca * Real.sqrt ((memoryCutoff x : ℝ) / omissionNumber F P J))
    hCleanNorm hDirtyNorm
  have hconst : 2 * (L x) ^ (-Eid + Cs) +
      2 * (L x) ^ Ca * Real.sqrt ((memoryCutoff x : ℝ) / omissionNumber F P J) ≤
        (L x) ^ (-G) := by
    linarith
  have hTargetNorm := normBound_mono hconst hSumNorm
  change NormBound (P.memoryMass F J (N x)) Kall ((L x) ^ (-G))
  rw [hKernel]
  exact hTargetNorm
example (F : FixedData) (r : MemoryParameters F) :
    Erdos821.S2Core.WholeEdgeContractionTask F r :=
  Erdos821.S2Contr.WholeEdgeContractionTask_proof F r
end Erdos821.S2Contr
end
end

section
open scoped BigOperators Classical
namespace Erdos821.S34.Core
noncomputable section
def e (t: ℝ): ℂ := Complex.exp (2 * Real.pi * t * Complex.I)
structure PrimeGroups where
  size : ℕ
  primes : Fin size → Finset ℕ
  small : Finset (Fin size)
  prime : ∀ g p, p ∈ primes g → p.Prime
  disjoint : ∀ g h, g ≠ h → Disjoint (primes g) (primes h)
def mass (G: PrimeGroups) (g: Fin G.size): ℝ := ∑ p ∈ G.primes g, 1 / (p: ℝ)
def mu (G: PrimeGroups) (g: Fin G.size) (p: ℕ): ℝ := 1 / (mass G g * p)
def Label (G: PrimeGroups) (g: Fin G.size) := {p: ℕ // p ∈ G.primes g}
def Tuple (G: PrimeGroups) (k: Fin G.size → ℕ) := ∀ g, Fin (k g) → Label G g
instance (G : PrimeGroups) (g : Fin G.size) : Fintype (Label G g) :=
  inferInstanceAs (Fintype ↥(G.primes g))
instance (G : PrimeGroups) (k : Fin G.size → ℕ) : Fintype (Tuple G k) :=
  inferInstanceAs (Fintype (∀ g, Fin (k g) → Label G g))
def product (G: PrimeGroups) (k: Fin G.size → ℕ) (z: Tuple G k): ℕ :=
  ∏ g, ∏ j, (z g j).val
def tupleWeight (G: PrimeGroups) (k: Fin G.size → ℕ) (z: Tuple G k): ℝ :=
  ∏ g, ∏ j, mu G g (z g j).val
def expect (G: PrimeGroups) (k: Fin G.size → ℕ) (f: Tuple G k → ℂ): ℂ :=
  ∑ z, (tupleWeight G k z : ℂ) * f z
def tupleNorm (G: PrimeGroups) (k: Fin G.size → ℕ) (f: Tuple G k → ℂ): ℝ :=
  Real.sqrt (∑ z, tupleWeight G k z * ‖f z‖ ^ 2)
def rho (G: PrimeGroups) (k: Fin G.size → ℕ) (n: ℕ): ℝ :=
  ∑ z, if product G k z = n then tupleWeight G k z else 0
def collapse (G: PrimeGroups) (k: Fin G.size → ℕ)
    (f : Tuple G k → ℂ) (n : ℕ) : ℂ :=
  expect G k (fun z => if product G k z = n then f z else 0)
def sqNorm (s: Finset ℕ) (c: ℕ → ℂ): ℝ := ∑ n ∈ s, ‖c n‖ ^ 2
end
end Erdos821.S34.Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34.Proofs
theorem norm_weighted_sum_sq {α: Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (f : α → ℂ) :
    ‖∑ x, (w x : ℂ) * f x‖ ^ 2 ≤ (∑ x, w x) * (∑ x, w x * ‖f x‖ ^ 2) := by
  have hn : ‖∑ x, (w x : ℂ) * f x‖ ≤ ∑ x, w x * ‖f x‖ := by
    calc
      _ ≤ ∑ x, ‖(w x : ℂ) * f x‖ := norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        simp [abs_of_nonneg (hw x)]
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => w x * ‖f x‖) (f := w) (g := fun x => w x * ‖f x‖ ^ 2)
    (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => le_of_eq (by ring))
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hc
theorem finite_collapse_l2 {α β: Type*} [Fintype α] [DecidableEq β]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (P : α → β) (f : α → ℂ)
    (s : Finset β) (R : ℝ) (hR : 0 ≤ R)
    (hρ : ∀ n ∈ s, (∑ x, if P x = n then w x else 0) ≤ R) :
    (∑ n ∈ s, ‖∑ x, if P x = n then (w x : ℂ) * f x else 0‖ ^ 2) ≤
      R * (∑ x, w x * ‖f x‖ ^ 2) := by
  have hcs (n : β) :
      ‖∑ x, if P x = n then (w x : ℂ) * f x else 0‖ ^ 2 ≤
        (∑ x, if P x = n then w x else 0) *
          (∑ x, if P x = n then w x * ‖f x‖ ^ 2 else 0) := by
    have h := norm_weighted_sum_sq (fun x => if P x = n then w x else 0)
      (fun x => by split_ifs <;> first | exact hw x | exact le_rfl) f
    simpa [apply_ite, ite_mul] using h
  have henergy :
      (∑ n ∈ s, ∑ x, if P x = n then w x * ‖f x‖ ^ 2 else 0) ≤
        ∑ x, w x * ‖f x‖ ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    have hwf : 0 ≤ w x * ‖f x‖ ^ 2 := mul_nonneg (hw x) (sq_nonneg _)
    by_cases hx : P x ∈ s
    · simp [hx]
    · simp [hx, hwf]
  calc
    _ ≤ ∑ n ∈ s, R * (∑ x, if P x = n then w x * ‖f x‖ ^ 2 else 0) := by
      apply Finset.sum_le_sum
      intro n hn
      exact (hcs n).trans (mul_le_mul_of_nonneg_right (hρ n hn)
        (Finset.sum_nonneg (fun x _ => by
          split_ifs
          · exact mul_nonneg (hw x) (sq_nonneg _)
          · exact le_rfl)))
    _ = R * (∑ n ∈ s, ∑ x, if P x = n then w x * ‖f x‖ ^ 2 else 0) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy hR
theorem mass_nonneg (G: Core.PrimeGroups) (g: Fin G.size): 0 ≤ Core.mass G g := by
  exact Finset.sum_nonneg fun _ _ => by positivity
theorem mu_nonneg (G: Core.PrimeGroups) (g: Fin G.size) (p: ℕ): 0 ≤ Core.mu G g p := by
  have h := mass_nonneg G g
  unfold Core.mu
  positivity
theorem tupleWeight_nonneg (G: Core.PrimeGroups) (k: Fin G.size → ℕ) (z: Core.Tuple G k) :
    0 ≤ Core.tupleWeight G k z := by
  exact Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun j _ => mu_nonneg G g (z g j).val
theorem tupleNorm_sq (G: Core.PrimeGroups) (k: Fin G.size → ℕ) (f: Core.Tuple G k → ℂ) :
    Core.tupleNorm G k f ^ 2 = ∑ z, Core.tupleWeight G k z * ‖f z‖ ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun z _ =>
    mul_nonneg (tupleWeight_nonneg G k z) (sq_nonneg _))
theorem collapse_l2 (G: Core.PrimeGroups) (k: Fin G.size → ℕ)
    (f : Core.Tuple G k → ℂ) (s : Finset ℕ) (R : ℝ)
    (hR : 0 ≤ R) (hρ : ∀ n ∈ s, Core.rho G k n ≤ R) :
    Core.sqNorm s (Core.collapse G k f) ≤ R * (Core.tupleNorm G k f) ^ 2 := by
  rw [tupleNorm_sq]
  have h := finite_collapse_l2 (Core.tupleWeight G k) (tupleWeight_nonneg G k)
    (Core.product G k) f s R hR hρ
  simpa [Core.sqNorm, Core.collapse, Core.expect, mul_ite] using h
end Erdos821.S34.Proofs
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
theorem group_law_sum (G: S34.Core.PrimeGroups) (g: Fin G.size)
    (hV : 0 < S34.Core.mass G g) :
    (∑ p : S34.Core.Label G g, S34.Core.mu G g p.val) = 1 := by
  simp only [S34.Core.mu, one_div, mul_inv_rev]
  rw [← Finset.sum_mul]
  have hs : (∑ p : S34.Core.Label G g, (p.val : ℝ)⁻¹) = S34.Core.mass G g := by
    change (∑ p : ↥(G.primes g), (p.val : ℝ)⁻¹) = _
    simp [S34.Core.mass, one_div]
    exact Finset.sum_attach (G.primes g) (fun p : ℕ => (p : ℝ)⁻¹)
  rw [hs, mul_inv_cancel₀ hV.ne']
theorem tuple_law_sum (G: S34.Core.PrimeGroups) (k: Fin G.size → ℕ)
    (hV : ∀ g, 0 < S34.Core.mass G g) :
    (∑ z : S34.Core.Tuple G k, S34.Core.tupleWeight G k z) = 1 := by
  have hrow (g : Fin G.size) :
      (∑ row : Fin (k g) → S34.Core.Label G g, ∏ j, S34.Core.mu G g (row j).val) = 1 := by
    calc
      _ = ∏ j : Fin (k g), ∑ p : S34.Core.Label G g, S34.Core.mu G g p.val :=
        (Fintype.prod_sum (fun _j : Fin (k g) => fun p : S34.Core.Label G g => S34.Core.mu G g p.val)).symm
      _ = 1 := by simp [group_law_sum G g (hV g)]
  change (∑ z : ∀ g, Fin (k g) → S34.Core.Label G g,
    ∏ g, ∏ j, S34.Core.mu G g (z g j).val) = 1
  calc
    _ = ∏ g, ∑ row : Fin (k g) → S34.Core.Label G g,
        ∏ j, S34.Core.mu G g (row j).val :=
      (Fintype.prod_sum (fun g => fun row : Fin (k g) → S34.Core.Label G g =>
        ∏ j, S34.Core.mu G g (row j).val)).symm
    _ = 1 := by simp only [hrow, Finset.prod_const_one]
end
end Erdos821.S34Core
end

section
open scoped BigOperators
namespace Erdos821.S34.Proofs
theorem hoeffding_fraction (M m ell j: ℕ) (hml: m + ell ≤ M)
    (hmj : m ≤ j) (hje : j + ell ≤ M) :
    (Nat.choose (M - m - ell) (j - m) : ℝ) / Nat.choose M j =
      ((Nat.descFactorial j m : ℝ) * Nat.descFactorial (M - j) ell) /
        Nat.descFactorial M (m + ell) := by
  have hjM : j ≤ M := by omega
  have he : ell ≤ M - j := by omega
  have hsub : j - m ≤ M - m - ell := by omega
  have hdiff : M - m - ell - (j - m) = M - j - ell := by omega
  have hdiff' : M - (m + ell) = M - m - ell := by omega
  have hc := Nat.choose_mul_factorial_mul_factorial hsub
  rw [hdiff] at hc
  have hM := Nat.factorial_mul_descFactorial hml
  rw [hdiff'] at hM
  have hj := Nat.factorial_mul_descFactorial hmj
  have hl := Nat.factorial_mul_descFactorial he
  have hcM := Nat.choose_mul_factorial_mul_factorial hjM
  have hcross :
      Nat.choose (M - m - ell) (j - m) * Nat.descFactorial M (m + ell) =
        Nat.choose M j * Nat.descFactorial j m * Nat.descFactorial (M - j) ell := by
    apply Nat.mul_right_cancel
      (Nat.mul_pos (Nat.factorial_pos (j - m)) (Nat.factorial_pos (M - j - ell)))
    calc
      _ = Nat.descFactorial M (m + ell) *
          (Nat.choose (M - m - ell) (j - m) *
            Nat.factorial (j - m) * Nat.factorial (M - j - ell)) := by ring
      _ = Nat.descFactorial M (m + ell) * Nat.factorial (M - m - ell) := by rw [hc]
      _ = Nat.factorial M := by simpa [Nat.mul_comm] using hM
      _ = Nat.choose M j * (Nat.factorial (j - m) * Nat.descFactorial j m) *
          (Nat.factorial (M - j - ell) * Nat.descFactorial (M - j) ell) := by
        rw [hj, hl]
        exact hcM.symm
      _ = _ := by ring
  have hchoose : (Nat.choose M j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hjM).ne'
  have hfall : (Nat.descFactorial M (m + ell) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hml).ne'
  apply (div_eq_div_iff hchoose hfall).mpr
  have hcross' :
      (Nat.choose (M - m - ell) (j - m) : ℝ) * Nat.descFactorial M (m + ell) =
        Nat.choose M j * Nat.descFactorial j m * Nat.descFactorial (M - j) ell := by
    exact_mod_cast hcross
  calc
    _ = _ := hcross'
    _ = _ := by ring
private theorem prod_one_sub_lower {ι: Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (h₀ : ∀ i ∈ s, 0 ≤ a i)
    (h₁ : ∀ i ∈ s, a i ≤ 1) :
    1 - (∑ i ∈ s, a i) ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx₀ := h₀ x (Finset.mem_insert_self x s)
    have hx₁ := h₁ x (Finset.mem_insert_self x s)
    have hs₀ : ∀ i ∈ s, 0 ≤ a i := fun i hi => h₀ i (Finset.mem_insert_of_mem hi)
    have hs₁ : ∀ i ∈ s, a i ≤ 1 := fun i hi => h₁ i (Finset.mem_insert_of_mem hi)
    have hs := Finset.sum_nonneg hs₀
    have hi := ih hs₀ hs₁
    simp only [Finset.sum_insert hx, Finset.prod_insert hx]
    calc
      1 - (a x + ∑ i ∈ s, a i) ≤ (1 - a x) * (1 - ∑ i ∈ s, a i) := by
        nlinarith
      _ ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
        mul_le_mul_of_nonneg_left hi (by linarith)
theorem descFactorial_half (M k: ℕ) (hk: 2 ≤ k) (hM: k * (k - 1) ≤ M) :
    (M : ℝ) ^ k / 2 ≤ (Nat.descFactorial M k : ℝ) := by
  have hkM : k ≤ M := calc
    k = k * 1 := by simp
    _ ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
    _ ≤ M := hM
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hsum : (∑ i ∈ Finset.range k, (i : ℝ)) * 2 =
      (k : ℝ) * (k - 1 : ℕ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two k)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using h
  have hM' : (k : ℝ) * (k - 1 : ℕ) ≤ M := by exact_mod_cast hM
  have hsum_div : (∑ i ∈ Finset.range k, (i : ℝ) / M) ≤ 1 / 2 := by
    rw [← Finset.sum_div]
    apply (div_le_iff₀ hMpos).mpr
    nlinarith
  have hprod : (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / M) := by
    have hp := prod_one_sub_lower (Finset.range k) (fun i => (i : ℝ) / M)
      (fun i _ => by positivity) (fun i hi => (div_le_one hMpos).mpr (by
        exact_mod_cast (Nat.le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) hkM)))
    linarith
  have hfall : (Nat.descFactorial M k : ℝ) =
      (M : ℝ) ^ k * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / M) := by
    calc
      _ = ∏ i ∈ Finset.range k, ((M : ℝ) - i) := by
        simp only [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro i hi
        exact Nat.cast_sub (Nat.le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) hkM)
      _ = ∏ i ∈ Finset.range k, ((M : ℝ) * (1 - (i : ℝ) / M)) := by
        apply Finset.prod_congr rfl
        intro i _
        field_simp
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  calc
    (M : ℝ) ^ k / 2 = (M : ℝ) ^ k * (1 / 2) := by ring
    _ ≤ (M : ℝ) ^ k * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / M) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := hfall.symm
private theorem rpow_weight_pow (p w: ℝ) (hp: 0 ≤ p) (k j: ℕ)
    (he : w * (k : ℝ) = j) : (p ^ w) ^ k = p ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp, he, Real.rpow_natCast]
theorem beta_power_bound (m ell: ℕ) (hm: 1 ≤ m) (he: 1 ≤ ell)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t ^ m * (1 - t) ^ ell ≤ (ell : ℝ) ^ ell / (m : ℝ) ^ ell := by
  let S : ℝ := (m : ℝ) + ell
  let wm : ℝ := (m : ℝ) / S
  let we : ℝ := (ell : ℝ) / S
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hepos : 0 < (ell : ℝ) := by exact_mod_cast (show 0 < ell by omega)
  have hSpos : 0 < S := by dsimp [S]; positivity
  have hwmpos : 0 < wm := div_pos hmpos hSpos
  have hwepos : 0 < we := div_pos hepos hSpos
  have hw : wm + we = 1 := by
    dsimp [wm, we]
    rw [← add_div]
    exact div_self (ne_of_gt hSpos)
  have hp₁ : 0 ≤ t / wm := div_nonneg ht₀ hwmpos.le
  have hp₂ : 0 ≤ (1 - t) / we := div_nonneg (by linarith) hwepos.le
  have harith : wm * (t / wm) + we * ((1 - t) / we) = 1 := by
    field_simp [ne_of_gt hwmpos, ne_of_gt hwepos]
    ring
  have ham : (t / wm) ^ wm * ((1 - t) / we) ^ we ≤ 1 :=
    (Real.geom_mean_le_arith_mean2_weighted hwmpos.le hwepos.le hp₁ hp₂ hw).trans_eq harith
  have hexpm : wm * ((m + ell : ℕ) : ℝ) = m := by
    simp only [Nat.cast_add]
    change ((m : ℝ) / S) * S = m
    exact div_mul_cancel₀ _ (ne_of_gt hSpos)
  have hexpe : we * ((m + ell : ℕ) : ℝ) = ell := by
    simp only [Nat.cast_add]
    change ((ell : ℝ) / S) * S = ell
    exact div_mul_cancel₀ _ (ne_of_gt hSpos)
  have hpow := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg hp₁ wm) (Real.rpow_nonneg hp₂ we)) ham (m + ell)
  rw [mul_pow, rpow_weight_pow _ _ hp₁ _ _ hexpm,
    rpow_weight_pow _ _ hp₂ _ _ hexpe, one_pow] at hpow
  rw [div_pow t wm m, div_pow (1 - t) we ell, div_mul_div_comm] at hpow
  have hbeta : t ^ m * (1 - t) ^ ell ≤ wm ^ m * we ^ ell :=
    (div_le_one (mul_pos (pow_pos hwmpos m) (pow_pos hwepos ell))).mp hpow
  have hwm : wm ≤ 1 := (div_le_one hSpos).mpr (by dsimp [S]; linarith)
  have hwe : we ≤ (ell : ℝ) / m :=
    div_le_div_of_nonneg_left hepos.le hmpos (by dsimp [S]; linarith)
  have hbound := mul_le_mul (pow_le_one₀ (n := m) hwmpos.le hwm)
    (pow_le_pow_left₀ hwepos.le hwe ell) (pow_nonneg hwepos.le ell) (by norm_num : (0 : ℝ) ≤ 1)
  simpa only [one_mul, div_pow] using hbeta.trans hbound
theorem hoeffding_fraction_bound (M m ell j: ℕ) (hm: 1 ≤ m) (he: 1 ≤ ell)
    (hM : (m + ell) * (m + ell - 1) ≤ M) (hj : j ≤ M) :
    ((Nat.descFactorial j m : ℝ) * Nat.descFactorial (M - j) ell) /
      Nat.descFactorial M (m + ell) ≤ 2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell := by
  have hk : 2 ≤ m + ell := by omega
  have hkM : m + ell ≤ M := calc
    m + ell = (m + ell) * 1 := by simp
    _ ≤ (m + ell) * (m + ell - 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ M := hM
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hdpos : 0 < (Nat.descFactorial M (m + ell) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hkM
  let c : ℝ := (ell : ℝ) ^ ell / (m : ℝ) ^ ell
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb := beta_power_bound m ell hm he ((j : ℝ) / M)
    (by positivity) ((div_le_one hMpos).mpr (by exact_mod_cast hj))
  have hscale : ((j : ℝ) / M) ^ m * (1 - (j : ℝ) / M) ^ ell =
      ((j : ℝ) ^ m * (M - j : ℕ) ^ ell) / (M : ℝ) ^ (m + ell) := by
    rw [Nat.cast_sub hj, pow_add]
    have hsub : 1 - (j : ℝ) / M = ((M : ℝ) - j) / M := by
      field_simp
    rw [hsub, div_pow, div_pow, div_mul_div_comm]
  rw [hscale] at hb
  have hnpow : (j : ℝ) ^ m * (M - j : ℕ) ^ ell ≤ c * (M : ℝ) ^ (m + ell) :=
    (div_le_iff₀ (pow_pos hMpos (m + ell))).mp hb
  have hjpow : (Nat.descFactorial j m : ℝ) ≤ (j : ℝ) ^ m := by
    exact_mod_cast Nat.descFactorial_le_pow j m
  have hepow : (Nat.descFactorial (M - j) ell : ℝ) ≤ (M - j : ℕ) ^ ell := by
    exact_mod_cast Nat.descFactorial_le_pow (M - j) ell
  have hnum := mul_le_mul hjpow hepow (by positivity) (by positivity)
  have hn := hnum.trans hnpow
  have hd := mul_le_mul_of_nonneg_left (descFactorial_half M (m + ell) hk hM) hc
  apply (div_le_iff₀ hdpos).mpr
  have hfinal : (Nat.descFactorial j m : ℝ) * Nat.descFactorial (M - j) ell ≤
      2 * c * Nat.descFactorial M (m + ell) := by
    nlinarith [hn, hd]
  simpa only [c, div_eq_mul_inv, mul_assoc] using hfinal
end Erdos821.S34.Proofs
end

section
namespace OAI
namespace LargePrimeGaps
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)
noncomputable def largeGapIndices (C : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun n =>
    C * Real.log (prime n : ℝ) < (prime (n + 1) : ℝ) - (prime n : ℝ)
def primeIndex (p: ℕ): ℕ := Nat.primeCounting' p + 1
noncomputable def successor (p : ℕ) : ℕ := prime (primeIndex p + 1)
noncomputable def goodStarts (X h : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (2 * X)).filter fun m =>
    (∃ p, Nat.Prime p ∧ m < p ∧ p ≤ m + h) ∧
      ∀ q, m + h < q → q ≤ m + 2 * h → ¬ Nat.Prime q
noncomputable def gapPrimes (X h : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (2 * X + h)).filter fun p =>
    Nat.Prime p ∧ p + h < successor p
noncomputable def theta (n : ℕ) : ℝ := if Nat.Prime n then Real.log n else 0
noncomputable def average (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ m ∈ Finset.Ioc X (2 * X), f m) / (X : ℝ)
noncomputable def detector (X : ℕ) (B : Finset ℕ) (m : ℕ) : ℝ :=
  (∑ b ∈ B, theta (m + b)) / Real.log (X : ℝ)
noncomputable def blockLength (lam : ℝ) (X : ℕ) : ℕ :=
  ⌊lam * Real.log (X : ℝ)⌋₊
open Filter
noncomputable def indexScale (N : ℕ) : ℕ := prime N / 3
end LargePrimeGaps
end OAI
end

section
namespace OAI
namespace LargePrimeGaps
open Filter
noncomputable def logCoordinates {ι : Type*} (X : ℕ) (d : ι → ℕ) : ι → ℝ :=
  fun i => Real.log (d i : ℝ) / Real.log (X : ℝ)
noncomputable def divisorCoefficient {ι : Type*} [Fintype ι]
    (X : ℕ) (F : (ι → ℝ) → ℝ) (d : ι → ℕ) : ℝ :=
  (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) * F (logCoordinates X d)
noncomputable def divisorSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ℕ) (F : (ι → ℝ) → ℝ) (m : ℕ) (b : ι → ℕ) : ℝ :=
  ∑ d ∈ Fintype.piFinset (fun i => (m + b i).divisors), divisorCoefficient X F d
def HasBudget {ι: Type*} [Fintype ι] (F: (ι → ℝ) → ℝ) (rho: ℝ): Prop :=
  ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → rho < ∑ i, v i → F v = 0
def residueStarts (X q c: ℕ): Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter fun m => m % q = c
def tupleModulus {ι: Type*} [Fintype ι] (d: ι → ℕ): ℕ := Finset.univ.lcm d
def tupleCompatible {ι: Type*} [Fintype ι] (d b: ι → ℕ): Prop :=
  ∃ c < tupleModulus d, ∀ i, d i ∣ c + b i
def localCompatible {ι: Type*} [Fintype ι] (d b: ι → ℕ): Prop :=
  ∀ p, Nat.Prime p → p ∣ tupleModulus d →
    ∀ i j, p ∣ d i → p ∣ d j → Nat.ModEq p (b i) (b j)
noncomputable def tupleStarts {ι : Type*} [Fintype ι] (X : ℕ) (d b : ι → ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter fun m => ∀ i, d i ∣ m + b i
noncomputable def tupleDensity {ι : Type*} [Fintype ι] (d b : ι → ℕ) : ℝ := by
  classical
  exact if tupleCompatible d b then (tupleModulus d : ℝ)⁻¹ else 0
def positiveProductTuples (n Y: ℕ): Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 Y)).filter fun d => ∏ i, d i ≤ Y
end LargePrimeGaps
end OAI
end

section
namespace OAI
namespace LargePrimeGaps
open Filter
noncomputable def unmarkedDensitySum {n : ℕ} (X : ℕ) (F : (Fin n → ℝ) → ℝ)
    (rho : ℝ) (b : Fin n → ℕ) : ℝ :=
  ∑ d ∈ positiveProductTuples n ⌊Real.exp (rho * Real.log (X : ℝ))⌋₊,
    divisorCoefficient X F d * tupleDensity d b
def squarefreeModulusFiber (n Y q: ℕ): Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 Y)).filter
    fun d => (∀ i, Squarefree (d i)) ∧ tupleModulus d = q
def markedTupleCompatible {ι: Type*} [Fintype ι] (d b: ι → ℕ) (a: ℕ): Prop :=
  ∃ c < tupleModulus d, (∀ i, d i ∣ c + b i) ∧ Nat.Coprime (c + a) (tupleModulus d)
noncomputable def markedTupleDensity {ι : Type*} [Fintype ι] (d b : ι → ℕ) (a : ℕ) : ℝ := by
  classical
  exact if markedTupleCompatible d b a then ((tupleModulus d).totient : ℝ)⁻¹ else 0
noncomputable def markedError (X H q : ℕ) : NNReal :=
  ((Finset.range (H + 1)) ×ˢ (Finset.range q)).sup fun ac =>
    if Nat.Coprime (ac.2 + ac.1) q then
      NNReal.mk (|(∑ m ∈ residueStarts X q ac.2, theta (m + ac.1)) - (X : ℝ) / q.totient|)
        (abs_nonneg _) else 0
def markedLocalCompatible {ι: Type*} [Fintype ι] (d b: ι → ℕ) (a: ℕ): Prop :=
  localCompatible d b ∧ ∀ p, Nat.Prime p → p ∣ tupleModulus d →
    ∀ i, p ∣ d i → ¬ Nat.ModEq p (b i) a
def squarefreeProductTuples (n Y: ℕ): Finset (Fin n → ℕ) :=
  (positiveProductTuples n Y).filter fun d => ∀ i, Squarefree (d i)
noncomputable def markedDensitySum {n : ℕ} (X : ℕ)
    (F : (Fin n → ℝ) → ℝ) (rho : ℝ) (b : Fin n → ℕ) (a : ℕ) : ℝ :=
  ∑ d ∈ squarefreeProductTuples n ⌊Real.exp (rho * Real.log (X : ℝ))⌋₊,
    divisorCoefficient X F d * markedTupleDensity d b a
end LargePrimeGaps
end OAI
end

section
namespace OAI
namespace LargePrimeGaps
open Filter
noncomputable def weightedMarkedError (n X H Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q,
    if Squarefree q then (((2 ^ n) ^ q.primeFactors.card : ℕ) : ℝ) *
      (markedError X H q : ℝ) else 0
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def reciprocalBump (R : ℝ) (hR : 2 ≤ R) :
    ContDiffBump ((R + 1) / 2) where
  rIn := (R - 1) / 2
  rOut := R / 2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith
noncomputable def reciprocalProfile (R : ℝ) (hR : 2 ≤ R) (u : ℝ) : ℝ :=
  reciprocalBump R hR u / u
noncomputable def scaledProfileDensity (g : ℝ → ℝ) (k : ℝ) (u : ℝ) : ℝ :=
  k * g (k * u) ^ 2
noncomputable def productProfile (g : ℝ → ℝ) (k : ℝ) (j : ℕ) (t : Fin j → ℝ) : ℝ :=
  ∏ i, Real.sqrt k * g (k * t i)
noncomputable def productDensity (p : ℝ → ℝ) (j : ℕ) (t : Fin j → ℝ) : ℝ :=
  ∏ i, p (t i)
def coordinateSum {j: ℕ} (t: Fin j → ℝ): ℝ := ∑ i, t i
end LargePrimeGaps
end OAI
end

section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def simplexCutoff (beta gamma : ℝ) (s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s-beta)/(gamma-beta))
noncomputable def cutoffDeletion (g chi : ℝ → ℝ) (k s : ℝ) : ℝ :=
  ∫ u, g u * chi (s+u/k)
noncomputable def cancellationBracket (g chi : ℝ → ℝ) (lambda k : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  chi s - (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * cutoffDeletion g chi k s
noncomputable def alpha (lambda : ℝ) (j : ℕ) : ℝ := lambda^j / j.factorial
noncomputable def levelFunction (g chi : ℝ → ℝ) (lambda k r : ℝ)
    (j : ℕ) (t : Fin j → ℝ) : ℝ :=
  ((-1:ℝ)^j / (Real.sqrt r * Real.sqrt (alpha lambda j))) *
    productProfile g k j t * chi (coordinateSum t)
noncomputable def deleteCoordinate {j : ℕ} (f : (Fin (j+1) → ℝ) → ℝ)
    (t : Fin j → ℝ) : ℝ := ∫ u : ℝ, f (Fin.snoc t u)
end LargePrimeGaps
end OAI
end

section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def l2Mass {j : ℕ} (f : (Fin j → ℝ) → ℝ) : ℝ := ∫ t, f t^2
def activeLevels (k r: ℕ): Finset ℕ := Finset.Icc (k-r+1) k
noncomputable def cancellationFamily (g chi : ℝ → ℝ) (lambda : ℝ) (k r j : ℕ) :
    (Fin j → ℝ) → ℝ :=
  if j ∈ activeLevels k r then levelFunction g chi lambda k r j else 0
noncomputable def familyW (lambda : ℝ) (k : ℕ)
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), alpha lambda j * l2Mass (f j)
noncomputable def familyV (lambda : ℝ) (k : ℕ)
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) : ℝ :=
  lambda * ∑ j ∈ Finset.range (k+1), alpha lambda j *
    l2Mass (fun t => f j t + deleteCoordinate (f (j+1)) t)
@[simp] theorem l2Mass_zero (j : ℕ) : l2Mass (0 : (Fin j → ℝ) → ℝ) = 0 := by
  simp [l2Mass]
@[simp] theorem deleteCoordinate_zero (j : ℕ) :
    deleteCoordinate (0 : (Fin (j+1) → ℝ) → ℝ) = 0 := by
  funext t
  simp [deleteCoordinate]
def SymmetricFunction {j: ℕ} (f: (Fin j → ℝ) → ℝ): Prop :=
  ∀ (e : Equiv.Perm (Fin j)) (t : Fin j → ℝ), f (t ∘ e) = f t
def positiveSimplex (j: ℕ) (tau: ℝ): Set (Fin j → ℝ) :=
  {t | (∀ i, 0 < t i) ∧ coordinateSum t < tau}
end LargePrimeGaps
end OAI
end

section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def squareDimension (m: ℕ): ℕ := (m+1)^2
def AdmissibleFamily (tau: ℝ) (k: ℕ) (f: (j: ℕ) → (Fin j → ℝ) → ℝ): Prop :=
  0 < k ∧
  (∀ j, j ≤ k → ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
    tsupport (f j) ⊆ positiveSimplex j tau ∧ SymmetricFunction (f j)) ∧
  (∀ j, k < j → f j = 0)
def divisorMultiplicity (k n: ℕ): ℕ := (ArithmeticFunction.zeta ^ k) n
noncomputable def residueSlice (f : ℕ → ℝ) (L U q c : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc L U).filter (fun n => n % q = c), f n
noncomputable def residuePrefix (f : ℕ → ℝ) (Y q c : ℕ) : ℝ :=
  residueSlice f 0 Y q c
end LargePrimeGaps
end OAI
end

section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
theorem theta_le_vonMangoldt (n: ℕ): theta n ≤ ArithmeticFunction.vonMangoldt n := by
  by_cases hn : Nat.Prime n
  · simp [theta, hn, ArithmeticFunction.vonMangoldt_apply_prime hn]
  · simp [theta, hn]
theorem sum_vonMangoldt_sub_theta (Y: ℕ) :
    (∑ n ∈ Finset.Ioc 0 Y, (ArithmeticFunction.vonMangoldt n - theta n)) =
      Chebyshev.psi Y - Chebyshev.theta Y := by
  simp only [Finset.sum_sub_distrib, Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast,
    theta, Finset.sum_filter]
noncomputable def endpointError (x : ℝ) (q : ℕ) : NNReal :=
  (Finset.range q).sup fun c => if Nat.Coprime c q then
    NNReal.mk (|residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c - x/q.totient|)
      (abs_nonneg _) else 0
def BombieriVinogradov: Prop :=
  ∀ A : ℝ, 0 < A → ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x →
      (∑ q ∈ Finset.Icc 1 ⌊x^(1/2:ℝ) * (Real.log x)^(-b)⌋₊,
        (endpointError x q : ℝ)) ≤ M*x*(Real.log x)^(-A)
noncomputable def powerModulus (rho : ℝ) (X : ℕ) : ℕ := ⌊(X:ℝ)^rho⌋₊
noncomputable def weightedErrorSum (K X H Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, if Squarefree q then (K:ℝ)^q.primeFactors.card *
    (markedError X H q : ℝ) else 0
end LargePrimeGaps
end OAI
end

section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
noncomputable def primeCharacterPrefix (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)
noncomputable def primeCharacterError (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  primeCharacterPrefix x χ-if χ=1 then (x:ℂ) else 0
noncomputable def characterMeanError (x : ℝ) (q : ℕ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ)
noncomputable def primitiveErrorMass (x : ℝ) (d : ℕ) : ℝ :=
  ∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
    ‖primeCharacterError x χ‖
noncomputable def arithmeticCutoff (T : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n≤T then f n else 0,by simp⟩
@[simp] theorem arithmeticCutoff_apply (T n : ℕ) (f : ArithmeticFunction ℝ) :
    arithmeticCutoff T f n=if n≤T then f n else 0 := rfl
noncomputable def vaughanSecondCoefficient (U : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.vonMangoldt-arithmeticCutoff U ArithmeticFunction.vonMangoldt)*
    (ArithmeticFunction.zeta:ArithmeticFunction ℝ)
end LargePrimeGaps
end OAI
end

section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem symmetric_kernel_quadratic_le {ι: Type*} (s: Finset ι) (a: ι→ℝ)
    (w : ι→ι→ℝ) (hw : ∀ i∈s,∀ j∈s,0≤w i j)
    (hs : ∀ i∈s,∀ j∈s,w i j=w j i) :
    (∑ i∈s,∑ j∈s,a i*a j*w i j)≤∑ i∈s,a i^2*(∑ j∈s,w i j) := by
  have hh : (∑ i∈s,∑ j∈s,a i*a j*w i j)≤
      ∑ i∈s,∑ j∈s,(a i^2*w i j+a j^2*w i j)/2 := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    have h := mul_nonneg (sq_nonneg (a i-a j)) (hw i hi j hj)
    nlinarith
  have hswap : (∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j hj i hi]
  calc
    _ ≤ _ := hh
    _ = _ := by
      simp_rw [←Finset.sum_div,Finset.sum_add_distrib]
      rw [hswap]
      simp only [Finset.mul_sum]
      ring
theorem norm_sum_smul_sq_le_gram {ι E: Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (v : ι→E) (c : ι→ℂ) :
    ‖∑ i∈s,c i • v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖) := by
  calc
    _ = ∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
      simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum,map_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change (c j * (conj (c i) * inner ℂ (v i) (v j))).re = _
      congr 1
      ring
    _ ≤ ∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simpa only [norm_mul,Complex.norm_conj,mul_assoc] using
        Complex.re_le_norm (conj (c i)*(c j*inner ℂ (v i) (v j)))
    _ ≤ _ := symmetric_kernel_quadratic_le s (fun i => ‖c i‖)
      (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ _ _ _ => norm_nonneg _)
      (fun i _ j _ => by rw [←inner_conj_symm,Complex.norm_conj])
theorem gram_large_sieve {ι E: Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (v : ι→E) {B : ℝ} (hB : 0≤B)
    (hrows : ∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x : E) :
    (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2 := by
  let c : ι→ℂ := fun i => inner ℂ (v i) x
  let y : E := ∑ i∈s,c i • v i
  let A : ℝ := ∑ i∈s,‖c i‖^2
  have hA : 0≤A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hy : ‖y‖^2≤B*A := by
    apply (norm_sum_smul_sq_le_gram s v c).trans
    calc
      _ ≤ ∑ i∈s,‖c i‖^2*B := Finset.sum_le_sum
        (fun i hi => mul_le_mul_of_nonneg_left (hrows i hi) (sq_nonneg _))
      _ = B*A := by rw [←Finset.sum_mul,mul_comm]
  have hxy : inner ℂ x y=(A:ℂ) := by
    simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℂ (v i) x * inner ℂ x (v i)=_
    rw [←inner_conj_symm x (v i)]
    simpa only [Complex.normSq_eq_norm_sq,c] using Complex.mul_conj (inner ℂ (v i) x)
  have hn := norm_inner_le_norm (𝕜:=ℂ) x y
  rw [hxy,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA] at hn
  have hn2 : A^2≤‖x‖^2*‖y‖^2 := by
    nlinarith [norm_nonneg x,norm_nonneg y]
  have hprod := mul_le_mul_of_nonneg_left hy (sq_nonneg ‖x‖)
  change A≤B*‖x‖^2
  by_cases hA0 : A=0
  · rw [hA0]
    exact mul_nonneg hB (sq_nonneg _)
  · apply le_of_mul_le_mul_right (a := A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
    calc
      A*A = A^2 := by ring
      _ ≤ _ := hn2.trans hprod
      _ = (B*‖x‖^2)*A := by ring
noncomputable def bvExp (x : ℝ) : ℂ := Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] theorem bvExp_zero : bvExp 0=1 := by simp [bvExp]
@[simp] theorem norm_bvExp (x : ℝ) : ‖bvExp x‖=1 := by simp [bvExp,Complex.norm_exp]
theorem bvExp_add (x y: ℝ): bvExp (x+y)=bvExp x*bvExp y := by
  unfold bvExp
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring
theorem conj_bvExp (x: ℝ): conj (bvExp x)=bvExp (-x) := by
  unfold bvExp
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring
theorem bvExp_nat_mul (n: ℕ) (x: ℝ): bvExp ((n:ℝ)*x)=bvExp x^n := by
  unfold bvExp
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
theorem bvExp_sub_one_lower {x: ℝ} (hx: |x|≤1/2) :
    4*|x|≤‖bvExp x-1‖ := by
  rw [bvExp,Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs : |Real.pi*x|≤Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have h := Real.mul_abs_le_abs_sin hs
  rw [abs_mul,abs_of_pos Real.pi_pos] at h
  have hpi : Real.pi≠0 := ne_of_gt Real.pi_pos
  have he : 2/Real.pi*(Real.pi*|x|)=2*|x| := by field_simp
  rw [he] at h
  have hid : 2*Real.pi*x/2=Real.pi*x := by ring
  rw [hid,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith
theorem exponential_sum_bound (N: ℕ) {x: ℝ} (hx: |x|≤1/2) (hx0: x≠0) :
    ‖∑ n∈Finset.range N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|) := by
  have ha : 0 < |x| := abs_pos.mpr hx0
  have hden := bvExp_sub_one_lower hx
  have hn : 0<‖bvExp x-1‖ := lt_of_lt_of_le (by positivity : 0<4*|x|) hden
  have he := geom_sum_mul (bvExp x) N
  have hnorm := congrArg norm he
  rw [norm_mul] at hnorm
  have hu : ‖bvExp x^N-1‖≤2 := by
    calc
      _ ≤ ‖bvExp x^N‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow]; norm_num
  have htimes : ‖∑ n∈Finset.range N,bvExp x^n‖*(4*|x|)≤2 := by
    exact (mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans (hnorm.trans_le hu)
  simp_rw [bvExp_nat_mul]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*|x|)).mpr
  nlinarith
theorem reciprocal_sum_le_harmonic {ι: Type*} (s: Finset ι) (t: ι→ℝ) (D: ℕ)
    (ht : ∀ i∈s,1≤t i ∧ t i≤D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
    (∑ i∈s,1/t i)≤(harmonic D:ℝ) := by
  classical
  let r : ι→ℕ := fun i => ⌊t i⌋₊
  have hr : ∀ i∈s,r i∈Finset.Icc 1 D := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨Nat.le_floor (by simpa using (ht i hi).1),
      Nat.floor_le_of_le (ht i hi).2⟩
  have hinj : Set.InjOn r s := by
    intro i hi j hj he
    by_contra hij
    have h := hsep i hi j hj hij
    have hil := Nat.floor_le (le_trans (by norm_num : (0:ℝ)≤1) (ht i hi).1)
    have hjl := Nat.floor_le (le_trans (by norm_num : (0:ℝ)≤1) (ht j hj).1)
    have hiu := Nat.lt_floor_add_one (t i)
    have hju := Nat.lt_floor_add_one (t j)
    change ⌊t i⌋₊=⌊t j⌋₊ at he
    rw [he] at hil hiu
    rcases le_abs.mp h with h|h <;> linarith
  calc
    _ ≤ ∑ i∈s,1/(r i:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply one_div_le_one_div_of_le
      · exact_mod_cast (Finset.mem_Icc.mp (hr i hi)).1
      · exact Nat.floor_le (le_trans (by norm_num : (0:ℝ)≤1) (ht i hi).1)
    _ = ∑ k∈s.image r,1/(k:ℝ) := (Finset.sum_image (f := fun k : ℕ => (1:ℝ)/k) hinj).symm
    _ ≤ ∑ k∈Finset.Icc 1 D,1/(k:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hr)
        (fun _ _ _ => by positivity)
    _ = _ := by simp [harmonic_eq_sum_Icc]
theorem reciprocal_sum_le_scaled_harmonic {ι: Type*} (s: Finset ι) (t: ι→ℝ)
    {D : ℕ} (hD : 0<D) (ht : ∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
    (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ) := by
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have hh := reciprocal_sum_le_harmonic s (fun i => (D:ℝ)*t i) D
    (fun i hi => ⟨by have h := mul_le_mul_of_nonneg_left (ht i hi).1 hDr.le
                     field_simp at h
                     nlinarith,
      by nlinarith [(ht i hi).2]⟩)
    (fun i hi j hj hij => by
      rw [←mul_sub,abs_mul,abs_of_pos hDr]
      have h := (div_le_iff₀ hDr).mp (hsep i hi j hj hij)
      nlinarith)
  have hm := mul_le_mul_of_nonneg_left hh hDr.le
  rw [Finset.mul_sum] at hm
  calc
    _ = ∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)) := by
      apply Finset.sum_congr rfl
      intro i _
      field_simp
    _ ≤ _ := hm
@[simp] theorem bvExp_int (m : ℤ) : bvExp m=1 := by
  unfold bvExp
  have he : Complex.I * ((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
theorem bvExp_sub_int (x: ℝ) (m: ℤ): bvExp (x-m)=bvExp x := by
  rw [sub_eq_add_neg,bvExp_add]
  have h : bvExp (-(m:ℝ))=1 := by simpa using bvExp_int (-m)
  rw [h,mul_one]
noncomputable def bvCentered (x : ℝ) : ℝ := x-(⌊x+1/2⌋:ℤ)
theorem abs_bvCentered_le (x: ℝ): |bvCentered x|≤1/2 := by
  have hl := Int.floor_le (x+1/2)
  have hu := Int.lt_floor_add_one (x+1/2)
  dsimp [bvCentered]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem bvExp_centered (x: ℝ): bvExp (bvCentered x)=bvExp x := bvExp_sub_int _ _
theorem exponential_sum_centered (N: ℕ) (x: ℝ) :
    (∑ n∈Finset.range N,bvExp ((n:ℝ)*bvCentered x))=
      ∑ n∈Finset.range N,bvExp ((n:ℝ)*x) := by
  simp_rw [bvExp_nat_mul,bvExp_centered]
theorem centered_difference_separated {ι: Type*} (s: Finset ι) (θ: ι→ℝ) {D: ℕ}
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (a : ℝ) {i j : ι} (hi : i∈s) (hj : j∈s) (hij : i≠j) :
    1/(D:ℝ)≤|bvCentered (θ i-a)-bvCentered (θ j-a)| := by
  have h := hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
  dsimp [bvCentered]
  convert h using 2
  push_cast
  ring
theorem exponential_kernel_row_bound {ι: Type*} (s: Finset ι) (θ: ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) {i : ι} (hi : i∈s) :
    (∑ j∈s,‖∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by
  classical
  let t := s.erase i
  let r := fun j => bvCentered (θ j-θ i)
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have hr : ∀ j∈t,1/(D:ℝ)≤|r j| := by
    intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hji,hjs⟩
    exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
  have hn : ∀ j∈t,r j≠0 := by
    intro j hj hj0
    have h := hr j hj
    rw [hj0,abs_zero] at h
    exact (not_le_of_gt (one_div_pos.mpr hDr)) h
  have hpair : ∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k| := by
    intro j hj k hk hjk
    exact centered_difference_separated s θ hsep (θ i)
      (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
  have hhalf : ∀ b:Bool,
      (∑ j∈t.filter (fun j => decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ) := by
    intro b
    apply reciprocal_sum_le_scaled_harmonic _ _ hD
    · intro j hj
      exact ⟨hr j ((Finset.mem_filter.mp hj).1),(abs_bvCentered_le _).trans (by norm_num)⟩
    · intro j hj k hk hjk
      have h := hpair j ((Finset.mem_filter.mp hj).1) k ((Finset.mem_filter.mp hk).1) hjk
      have hjb := (Finset.mem_filter.mp hj).2
      have hkb := (Finset.mem_filter.mp hk).2
      cases b <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
      · simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
      · simpa only [abs_of_nonneg hjb,abs_of_nonneg hkb] using h
  have hrec : (∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ) := by
    have hp := hhalf true
    have hm := hhalf false
    simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
    have he := Finset.sum_filter_add_sum_filter_not t (fun j => 0≤r j) (fun j => 1/|r j|)
    linarith
  have hoff : (∑ j∈t,‖∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (D:ℝ)*(harmonic D:ℝ) := by
    calc
      _ ≤ ∑ j∈t,1/(2*|r j|) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [←exponential_sum_centered]
        exact exponential_sum_bound N (abs_bvCentered_le _) (hn j hj)
      _ = (∑ j∈t,1/|r j|)/2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ _ := by linarith
  rw [←Finset.sum_erase_add _ _ hi]
  have hd : ‖∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ) := by simp
  rw [hd]
  linarith
noncomputable def bvExponentialVector (N : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun n => bvExp (-((n:ℕ):ℝ)*θ))
theorem inner_bvExponentialVector (N: ℕ) (θ η: ℝ) :
    inner ℂ (bvExponentialVector N θ) (bvExponentialVector N η)=
      ∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ-η)) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,bvExponentialVector]
  simp_rw [mul_comm (bvExp _)]
  simp_rw [conj_bvExp,←bvExp_add]
  have he : ∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η) := by
    intro n
    ring
  simp_rw [he]
  exact Fin.sum_univ_eq_sum_range (fun n : ℕ => bvExp ((n:ℝ)*(θ-η))) N
theorem inner_bvExponentialVector_coefficients (N: ℕ) (θ: ℝ) (a: Fin N→ℂ) :
    inner ℂ (bvExponentialVector N θ) (WithLp.toLp 2 a)=
      ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,bvExponentialVector]
  apply Finset.sum_congr rfl
  intro n _
  rw [conj_bvExp]
  congr 2
  ring
theorem additive_large_sieve {ι: Type*} (s: Finset ι) (θ: ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) (a : Fin N→ℂ) :
    (∑ i∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ i)‖^2)≤
      ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2) := by
  have hH : 0≤(harmonic D:ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    exact Finset.sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
  have hB : 0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by positivity
  have hr : ∀ i∈s,(∑ j∈s,‖inner ℂ (bvExponentialVector N (θ i))
      (bvExponentialVector N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by
    intro i hi
    simp_rw [inner_bvExponentialVector]
    have hh := exponential_kernel_row_bound s (fun i => -θ i) hD
      (fun j hj k hk hjk m => by
        have h := hsep j hj k hk hjk (-m)
        have he : -θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)) := by
          push_cast
          ring
        rw [he,abs_neg]
        exact h) N hi
    convert hh using 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    ring
  have h := gram_large_sieve s (fun i => bvExponentialVector N (θ i)) hB hr (WithLp.toLp 2 a)
  simpa only [inner_bvExponentialVector_coefficients,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
theorem rat_abs_lower (r: ℚ) (hr: r≠0): 1/(r.den:ℝ)≤|(r:ℝ)| := by
  have hn : r.num≠0 := fun h => hr (Rat.zero_of_num_zero h)
  have ha : (1:ℝ)≤|(r.num:ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos : (0:ℝ)<r.den)]
  exact div_le_div_of_nonneg_right ha (Nat.cast_nonneg _)
theorem rational_frequency_separation {r t: ℚ} {Q: ℕ}
    (hr : 0≤r ∧ r<1) (ht : 0≤t ∧ t<1) (hrt : r≠t)
    (hrQ : r.den≤Q) (htQ : t.den≤Q) (m : ℤ) :
    1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m| := by
  have hu0 : r-t-(m:ℚ)≠0 := by
    intro he
    have hm0 : m=0 := by
      have hlo : (-1:ℚ)<(m:ℚ) := by linarith [hr.1,ht.2]
      have hup : (m:ℚ)<1 := by linarith [ht.1,hr.2]
      have h1 : (-1:ℤ) < m := by exact_mod_cast hlo
      have h2 : m<1 := by exact_mod_cast hup
      omega
    simp only [hm0,Int.cast_zero,sub_zero,sub_eq_zero] at he
    exact hrt he
  have hd : (r-t-(m:ℚ)).den≤Q^2 := by
    rw [Rat.sub_intCast_den]
    calc
      _ ≤ r.den*t.den := Nat.le_of_dvd (Nat.mul_pos r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
      _ ≤ Q*Q := Nat.mul_le_mul hrQ htQ
      _ = _ := by ring
  have hl := rat_abs_lower (r-t-(m:ℚ)) hu0
  push_cast at hl
  exact (one_div_le_one_div_of_le
    (by exact_mod_cast (r-t-(m:ℚ)).den_pos : (0:ℝ)<(r-t-(m:ℚ)).den)
    (by exact_mod_cast hd)).trans hl
end LargePrimeGaps
end OAI
end

section
open scoped BigOperators
namespace Erdos821.S34.Proofs
theorem rational_frequency_separation (α β: ℝ) (u d q: ℤ) (r: ℕ)
    (hr : 1 ≤ r) (hu : Nat.Coprime u.natAbs r)
    (hα : α = (u : ℝ) / r + β) (hβ : |β| ≤ 1 / (r : ℝ) ^ 2)
    (hd : d ≠ 0) (hspan : |(d : ℝ)| ≤ (r : ℝ) / 2) :
    1 / (2 * (r : ℝ)) ≤ |α * d - q| := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
  have hdabs : d.natAbs < r := by
    have h : |(d : ℝ)| < (r : ℝ) := by linarith
    have hi : |d| < (r : ℤ) := by exact_mod_cast h
    have hi' : (d.natAbs : ℤ) < r := by simpa only [Int.natCast_natAbs] using hi
    exact_mod_cast hi'
  have hnum : u * d - q * (r : ℤ) ≠ 0 := by
    intro hz
    have hdiv : (r : ℤ) ∣ u * d := ⟨q, by nlinarith [hz]⟩
    have hdiv' : r ∣ u.natAbs * d.natAbs := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv
    have hrd := hu.symm.dvd_of_dvd_mul_left hdiv'
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hrd
    omega
  have hnumabs : (1 : ℝ) ≤ |((u * d - q * (r : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hnum
  have hbase : 1 / (r : ℝ) ≤ |(u : ℝ) / r * d - q| := by
    have heq : (u : ℝ) / r * d - q = ((u * d - q * (r : ℤ) : ℤ) : ℝ) / r := by
      push_cast
      field_simp
    rw [heq, abs_div, abs_of_pos hrpos]
    exact div_le_div_of_nonneg_right hnumabs hrpos.le
  have herror : |β * (d : ℝ)| ≤ 1 / (2 * (r : ℝ)) := by
    calc
      _ = |β| * |(d : ℝ)| := abs_mul _ _
      _ ≤ (1 / (r : ℝ) ^ 2) * ((r : ℝ) / 2) :=
        mul_le_mul hβ hspan (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have heq : (u : ℝ) / r * d - q = (α * d - q) - β * d := by rw [hα]; ring
  rw [heq] at hbase
  have htri : |α * d - q - β * d| ≤ |α * d - q| + |β * d| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (α * d - q) 0 (β * d)
  have hhalf : 1 / (r : ℝ) = 2 * (1 / (2 * (r : ℝ))) := by field_simp
  linarith
end Erdos821.S34.Proofs
end

section
open scoped BigOperators Classical
open OAI.LargePrimeGaps
namespace Erdos821.S34.Proofs
theorem sum_interval_extension {E: Type*} [AddCommMonoid E]
    (s : Finset ℤ) (lo : ℤ) (N : ℕ)
    (hs : ∀ n ∈ s, lo ≤ n ∧ n < lo + N) (f : ℤ → E) :
    (∑ i : Fin N, if lo + (i : ℤ) ∈ s then f (lo + (i : ℤ)) else 0) =
      ∑ n ∈ s, f n := by
  let index : Fin N → ℤ := fun i => lo + (i : ℤ)
  have hinj : Function.Injective index := by
    intro i j h
    apply Fin.ext
    dsimp [index] at h
    exact_mod_cast add_left_cancel h
  have him : s ⊆ Finset.univ.image index := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := hs n hn
    refine Finset.mem_image.mpr ⟨⟨(n - lo).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp [index]
    omega
  calc
    _ = ∑ n ∈ Finset.univ.image index, if n ∈ s then f n else 0 :=
      (Finset.sum_image (f := fun n => if n ∈ s then f n else 0)
        (fun i _ j _ h => hinj h)).symm
    _ = ∑ n ∈ s, f n := by
      symm
      calc
        _ = ∑ n ∈ s, if n ∈ s then f n else 0 := by
          apply Finset.sum_congr rfl
          intro n hn
          simp [hn]
        _ = _ := Finset.sum_subset him (fun n _ hn => by simp [hn])
theorem integer_additive_large_sieve {ι: Type*} (frequencies: Finset ι) (θ: ι → ℝ)
    (D : ℕ) (hD : 0 < D)
    (hsep : ∀ i ∈ frequencies, ∀ j ∈ frequencies, i ≠ j →
      ∀ m : ℤ, 1 / (D : ℝ) ≤ |θ i - θ j - m|)
    (s : Finset ℤ) (lo : ℤ) (N : ℕ) (a : ℤ → ℂ)
    (hs : ∀ n ∈ s, lo ≤ n ∧ n < lo + N) :
    (∑ i ∈ frequencies, ‖∑ n ∈ s, a n * bvExp ((n : ℝ) * θ i)‖ ^ 2) ≤
      ((N : ℝ) + (D : ℝ) * (harmonic D : ℝ)) * (∑ n ∈ s, ‖a n‖ ^ 2) := by
  let a' : Fin N → ℂ := fun i => if lo + (i : ℤ) ∈ s then a (lo + (i : ℤ)) else 0
  have hsq : (∑ i : Fin N, ‖a' i‖ ^ 2) = ∑ n ∈ s, ‖a n‖ ^ 2 := by
    simpa [a', apply_ite] using sum_interval_extension s lo N hs (fun n => ‖a n‖ ^ 2)
  have hsum (t : ℝ) : (∑ n ∈ s, a n * bvExp ((n : ℝ) * t)) =
      bvExp ((lo : ℝ) * t) * (∑ i : Fin N, a' i * bvExp (((i : ℕ) : ℝ) * t)) := by
    calc
      _ = ∑ i : Fin N, a' i * bvExp (((lo + (i : ℤ) : ℤ) : ℝ) * t) := by
        symm
        simpa [a', ite_mul] using
          sum_interval_extension s lo N hs (fun n => a n * bvExp ((n : ℝ) * t))
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        push_cast
        rw [add_mul, bvExp_add]
        ring
  calc
    _ = ∑ i ∈ frequencies, ‖∑ n : Fin N, a' n * bvExp (((n : ℕ) : ℝ) * θ i)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hsum, norm_mul]
      simp
    _ ≤ _ := additive_large_sieve frequencies θ hD hsep N a'
    _ = _ := by rw [hsq]
end Erdos821.S34.Proofs
end

section
open scoped BigOperators Classical
open OAI.LargePrimeGaps
namespace Erdos821.S34.Proofs
def shortBlockStep (r: ℕ): ℕ := (r + 1) / 2
def shortBlock (start: ℤ) (r: ℕ) (t: ℤ): ℕ :=
  (t - start).toNat / shortBlockStep r
theorem shortBlockStep_pos (r: ℕ) (hr: 1 ≤ r): 0 < shortBlockStep r := by
  unfold shortBlockStep
  omega
theorem shortBlock_span (start i j: ℤ) (r: ℕ) (hr: 1 ≤ r)
    (hi : start ≤ i) (hj : start ≤ j) (hblock : shortBlock start r i = shortBlock start r j) :
    |((i - j : ℤ) : ℝ)| ≤ (r : ℝ) / 2 := by
  have hstep := shortBlockStep_pos r hr
  have hmi := Nat.mod_lt (i - start).toNat hstep
  have hmj := Nat.mod_lt (j - start).toNat hstep
  have hdi := Nat.mod_add_div (i - start).toNat (shortBlockStep r)
  have hdj := Nat.mod_add_div (j - start).toNat (shortBlockStep r)
  change (i - start).toNat / shortBlockStep r = (j - start).toNat / shortBlockStep r at hblock
  rw [hblock] at hdi
  have hpi : (i : ℝ) - j ≤ (shortBlockStep r : ℝ) - 1 := by
    exact_mod_cast (show i - j ≤ (shortBlockStep r : ℤ) - 1 by omega)
  have hpj : (j : ℝ) - i ≤ (shortBlockStep r : ℝ) - 1 := by
    exact_mod_cast (show j - i ≤ (shortBlockStep r : ℤ) - 1 by omega)
  have hu : 2 * shortBlockStep r ≤ r + 1 := by unfold shortBlockStep; omega
  have hu' : 2 * (shortBlockStep r : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hu
  push_cast
  apply abs_le.mpr
  constructor <;> linarith
theorem shortBlock_count (s: Finset ℤ) (start: ℤ) (r: ℕ) (hr: 1 ≤ r)
    (A : ℝ) (hA : 0 ≤ A)
    (hs : ∀ t ∈ s, start ≤ t ∧ (t : ℝ) - start ≤ A) :
    ((s.image (shortBlock start r)).card : ℝ) ≤ 2 * A / r + 1 := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hlow : r ≤ 2 * shortBlockStep r := by unfold shortBlockStep; omega
  have hlow' : (r : ℝ) ≤ 2 * (shortBlockStep r : ℝ) := by exact_mod_cast hlow
  have hindex (t : ℤ) (ht : t ∈ s) : (shortBlock start r t : ℝ) ≤ 2 * A / r := by
    obtain ⟨hstart, hbound⟩ := hs t ht
    have hoff : ((t - start).toNat : ℝ) = (t : ℝ) - start := by
      exact_mod_cast (show ((t - start).toNat : ℤ) = t - start by omega)
    have hquot : (shortBlock start r t : ℝ) * (shortBlockStep r : ℝ) ≤ A := by
      have h : (shortBlock start r t : ℝ) * (shortBlockStep r : ℝ) ≤
          ((t - start).toNat : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (t - start).toNat (shortBlockStep r)
      exact h.trans (hoff ▸ hbound)
    have hmul := mul_le_mul_of_nonneg_left hlow' (Nat.cast_nonneg (shortBlock start r t))
    apply (le_div_iff₀ hrpos).mpr
    nlinarith
  have hsub : s.image (shortBlock start r) ⊆ Finset.range (⌊2 * A / r⌋₊ + 1) := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have h := Nat.le_floor (hindex t ht)
    exact Finset.mem_range.mpr (by omega)
  have hcard : ((s.image (shortBlock start r)).card : ℝ) ≤ (⌊2 * A / r⌋₊ : ℝ) + 1 := by
    exact_mod_cast (by simpa only [Finset.card_range] using Finset.card_le_card hsub)
  have hfloor := Nat.floor_le (show 0 ≤ 2 * A / (r : ℝ) by positivity)
  linarith
theorem sum_filter_partition {ι κ E: Type*} [DecidableEq κ] [AddCommMonoid E]
    (s : Finset ι) (index : ι → κ) (f : ι → E) :
    (∑ i ∈ s, f i) = ∑ b ∈ s.image index, ∑ i ∈ s.filter (fun i => index i = b), f i := by
  calc
    _ = ∑ b ∈ s.image index, ∑ i ∈ s, if index i = b then f i else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      have hb := Finset.mem_image_of_mem index hi
      simp [hb]
    _ = _ := by simp only [Finset.sum_filter]
theorem norm_sum_mul_sq {ι: Type*} (s: Finset ι) (a b: ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤
      (∑ i ∈ s, ‖a i‖ ^ 2) * (∑ i ∈ s, ‖b i‖ ^ 2) := by
  have h : ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖b i‖ := by
    simpa only [norm_mul] using norm_sum_le s (fun i => a i * b i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖))
set_option maxHeartbeats 800000 in
theorem rational_block_large_sieve (α β: ℝ) (u: ℤ) (r: ℕ)
    (hr : 1 ≤ r) (hu : Nat.Coprime u.natAbs r)
    (hα : α = (u : ℝ) / r + β) (hβ : |β| ≤ 1 / (r : ℝ) ^ 2)
    (t : Finset ℤ) (start : ℤ) (A : ℝ) (hA : 0 ≤ A)
    (ht : ∀ v ∈ t, start ≤ v ∧ (v : ℝ) - start ≤ A)
    (s : Finset ℤ) (lo : ℤ) (N : ℕ) (a : ℤ → ℂ)
    (hs : ∀ n ∈ s, lo ≤ n ∧ n < lo + N) :
    (∑ v ∈ t, ‖∑ n ∈ s, a n * bvExp (α * n * v)‖ ^ 2) ≤
      (2 * A / r + 1) * ((N : ℝ) + 2 * r * (harmonic (2 * r) : ℝ)) *
        (∑ n ∈ s, ‖a n‖ ^ 2) := by
  let K : ℝ := (N : ℝ) + 2 * r * (harmonic (2 * r) : ℝ)
  let E : ℝ := ∑ n ∈ s, ‖a n‖ ^ 2
  have hH : 0 ≤ (harmonic (2 * r) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    exact Finset.sum_nonneg (fun _ _ => by
      simp only [Rat.cast_inv, Rat.cast_natCast]
      positivity)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hblock (b : ℕ) :
      (∑ v ∈ t.filter (fun v => shortBlock start r v = b),
        ‖∑ n ∈ s, a n * bvExp (α * n * v)‖ ^ 2) ≤ K * E := by
    have hsep : ∀ i ∈ t.filter (fun v => shortBlock start r v = b),
        ∀ j ∈ t.filter (fun v => shortBlock start r v = b), i ≠ j →
        ∀ q : ℤ, 1 / ((2 * r : ℕ) : ℝ) ≤ |α * i - α * j - q| := by
      intro i hi j hj hij q
      obtain ⟨hi, hbi⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj, hbj⟩ := Finset.mem_filter.mp hj
      have hspan := shortBlock_span start i j r hr (ht i hi).1 (ht j hj).1
        (hbi.trans hbj.symm)
      have h := rational_frequency_separation α β u (i - j) q r hr hu hα hβ
        (sub_ne_zero.mpr hij) hspan
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.cast_sub, mul_sub] using h
    have h := integer_additive_large_sieve
      (t.filter (fun v => shortBlock start r v = b)) (fun v => α * (v : ℝ))
      (2 * r) (by omega) hsep s lo N a hs
    convert h using 1
    · apply Finset.sum_congr rfl
      intro v _
      congr 2
      apply Finset.sum_congr rfl
      intro n _
      congr 2
      ring
    · simp only [K, E, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ = ∑ b ∈ t.image (shortBlock start r),
        ∑ v ∈ t.filter (fun v => shortBlock start r v = b),
          ‖∑ n ∈ s, a n * bvExp (α * n * v)‖ ^ 2 :=
      sum_filter_partition t (shortBlock start r) _
    _ ≤ ∑ _ ∈ t.image (shortBlock start r), K * E :=
      Finset.sum_le_sum fun b _ => hblock b
    _ = ((t.image (shortBlock start r)).card : ℝ) * (K * E) := by simp
    _ ≤ (2 * A / r + 1) * (K * E) :=
      mul_le_mul_of_nonneg_right (shortBlock_count t start r hr A hA ht) (mul_nonneg hK hE)
    _ = _ := by dsimp [K, E]; ring
end Erdos821.S34.Proofs
end

section
open scoped BigOperators Classical
open OAI.LargePrimeGaps
namespace Erdos821.S34.Proofs
theorem e_eq_bvExp (t: ℝ): Core.e t = bvExp t := by
  unfold Core.e bvExp
  congr 1
  push_cast
  ring
private theorem interval_from_real_bounds (s: Finset ℤ) (X H: ℝ)
    (hs : ∀ n ∈ s, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + H) :
    ∀ n ∈ s, ⌈X⌉ ≤ n ∧ n < ⌈X⌉ + (⌊H⌋₊ + 1 : ℕ) := by
  intro n hn
  have hlo : ⌈X⌉ ≤ n := Int.ceil_le.mpr (hs n hn).1
  have hceil : X ≤ (⌈X⌉ : ℝ) := Int.le_ceil X
  have hoff : ((n - ⌈X⌉).toNat : ℝ) = (n : ℝ) - ⌈X⌉ := by
    exact_mod_cast (show ((n - ⌈X⌉).toNat : ℤ) = n - ⌈X⌉ by omega)
  have hnat : (n - ⌈X⌉).toNat ≤ ⌊H⌋₊ := Nat.le_floor (by rw [hoff]; linarith [(hs n hn).2])
  exact ⟨hlo, by omega⟩
theorem integer_bilinear (C: ℝ) (hC: 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (U V N M α β : ℝ) (u : ℤ) (r : ℕ)
      (s t : Finset ℤ) (a b : ℤ → ℂ),
      1 ≤ U → 1 ≤ V → 1 ≤ r → Nat.Coprime u.natAbs r →
      α = (u : ℝ) / r + β → |β| ≤ (r : ℝ) ^ (-2 : ℤ) →
      (∀ n ∈ s, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ N + C * U) →
      (∀ v ∈ t, M ≤ (v : ℝ) ∧ (v : ℝ) ≤ M + C * V) →
      ‖∑ n ∈ s, ∑ v ∈ t, a n * b v * Core.e (α * n * v)‖ ≤
        K * Real.sqrt (∑ n ∈ s, ‖a n‖ ^ 2) * Real.sqrt (∑ v ∈ t, ‖b v‖ ^ 2) *
          Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) := by
  let B : ℝ := max (C + 1) (2 * (1 + (Real.log 2)⁻¹))
  let K₂ : ℝ := (2 * C + 1) * B
  have hB₁ : C + 1 ≤ B := le_max_left _ _
  have hB₂ : 2 * (1 + (Real.log 2)⁻¹) ≤ B := le_max_right _ _
  have hBpos : 0 < B := lt_of_lt_of_le (by linarith) hB₁
  have hKpos : 0 < K₂ := mul_pos (by linarith) hBpos
  refine ⟨Real.sqrt K₂, Real.sqrt_pos.mpr hKpos, ?_⟩
  intro U V N M α β u r s t a b hU hV hr hu hα hβ hs ht
  have hUpos : 0 < U := by linarith
  have hVpos : 0 < V := by linarith
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hβ' : |β| ≤ 1 / (r : ℝ) ^ 2 := by
    simpa only [zpow_neg, zpow_ofNat, one_div] using hβ
  have hti : ∀ v ∈ t, ⌈M⌉ ≤ v ∧ (v : ℝ) - ⌈M⌉ ≤ C * V := by
    intro v hv
    exact ⟨Int.ceil_le.mpr (ht v hv).1, by linarith [(ht v hv).2, Int.le_ceil M]⟩
  have hsi := interval_from_real_bounds s N (C * U) hs
  let Ea : ℝ := ∑ n ∈ s, ‖a n‖ ^ 2
  let Eb : ℝ := ∑ v ∈ t, ‖b v‖ ^ 2
  let F : ℝ := U + (1 + V / r) * (U + r * Real.log (2 * r))
  have hEa : 0 ≤ Ea := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEb : 0 ≤ Eb := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (2 * (r : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogpos : 0 < Real.log (2 * (r : ℝ)) := hlog₂.trans_le hlog
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hcount : 2 * (C * V) / r + 1 ≤ (2 * C + 1) * (1 + V / r) := by
    have hvr : 0 ≤ V / (r : ℝ) := by positivity
    rw [show 2 * (C * V) / (r : ℝ) = 2 * C * (V / r) by ring]
    nlinarith
  have hlen : ((⌊C * U⌋₊ + 1 : ℕ) : ℝ) ≤ B * U := by
    have hf := Nat.floor_le (show 0 ≤ C * U by positivity)
    have hcu : (C + 1) * U ≤ B * U := mul_le_mul_of_nonneg_right hB₁ hUpos.le
    push_cast
    linarith
  have hH : (harmonic (2 * r) : ℝ) ≤ 1 + Real.log (2 * (r : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using harmonic_le_one_add_log (2 * r)
  have hlogcost : 1 + Real.log (2 * (r : ℝ)) ≤
      (1 + (Real.log 2)⁻¹) * Real.log (2 * (r : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hlog₂.le)
    rw [inv_mul_cancel₀ (ne_of_gt hlog₂)] at hh
    nlinarith
  have hHbound : 2 * (r : ℝ) * (harmonic (2 * r) : ℝ) ≤
      B * ((r : ℝ) * Real.log (2 * (r : ℝ))) := by
    have hh := mul_le_mul_of_nonneg_left (hH.trans hlogcost) (show 0 ≤ 2 * (r : ℝ) by positivity)
    have hb := mul_le_mul_of_nonneg_right hB₂
      (show 0 ≤ (r : ℝ) * Real.log (2 * (r : ℝ)) by positivity)
    nlinarith
  have hkernel : ((⌊C * U⌋₊ + 1 : ℕ) : ℝ) + 2 * r * (harmonic (2 * r) : ℝ) ≤
      B * (U + r * Real.log (2 * r)) := by
    nlinarith [hlen, hHbound]
  have henergy : (∑ v ∈ t, ‖∑ n ∈ s, a n * bvExp (α * n * v)‖ ^ 2) ≤ K₂ * F * Ea := by
    have he := rational_block_large_sieve α β u r hr hu hα hβ' t ⌈M⌉ (C * V)
      (by positivity) hti s ⌈N⌉ (⌊C * U⌋₊ + 1) a hsi
    calc
      _ ≤ (2 * (C * V) / r + 1) *
          (((⌊C * U⌋₊ + 1 : ℕ) : ℝ) + 2 * r * (harmonic (2 * r) : ℝ)) * Ea := he
      _ ≤ (2 * (C * V) / r + 1) * (B * (U + r * Real.log (2 * r))) * Ea := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkernel (by positivity)) hEa
      _ ≤ ((2 * C + 1) * (1 + V / r)) * (B * (U + r * Real.log (2 * r))) * Ea := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcount (by positivity)) hEa
      _ = K₂ * ((1 + V / r) * (U + r * Real.log (2 * r))) * Ea := by dsimp [K₂]; ring
      _ ≤ K₂ * F * Ea := by
        apply mul_le_mul_of_nonneg_right _ hEa
        apply mul_le_mul_of_nonneg_left _ hKpos.le
        dsimp [F]
        linarith
  have heq : (∑ n ∈ s, ∑ v ∈ t, a n * b v * Core.e (α * n * v)) =
      ∑ v ∈ t, b v * (∑ n ∈ s, a n * bvExp (α * n * v)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [e_eq_bvExp]
    ring
  have hsq : ‖∑ n ∈ s, ∑ v ∈ t, a n * b v * Core.e (α * n * v)‖ ^ 2 ≤ K₂ * Ea * Eb * F := by
    rw [heq]
    have hc := norm_sum_mul_sq t b (fun v => ∑ n ∈ s, a n * bvExp (α * n * v))
    have he := mul_le_mul_of_nonneg_left henergy hEb
    have hh := hc.trans he
    convert hh using 1; dsimp [Eb]; ring
  have hrhs : 0 ≤ Real.sqrt K₂ * Real.sqrt Ea * Real.sqrt Eb * Real.sqrt F := by positivity
  have hrhssq : (Real.sqrt K₂ * Real.sqrt Ea * Real.sqrt Eb * Real.sqrt F) ^ 2 = K₂ * Ea * Eb * F := by
    simp only [mul_pow, Real.sq_sqrt hKpos.le, Real.sq_sqrt hEa, Real.sq_sqrt hEb, Real.sq_sqrt hF]
  change ‖∑ n ∈ s, ∑ v ∈ t, a n * b v * Core.e (α * n * v)‖ ≤
    Real.sqrt K₂ * Real.sqrt Ea * Real.sqrt Eb * Real.sqrt F
  apply (sq_le_sq₀ (norm_nonneg _) hrhs).mp
  simpa only [hrhssq] using hsq
end Erdos821.S34.Proofs
end

section
namespace Erdos821.S34Core
def coreGroups (G: Blueprint.Analytic.PrimeGroups): S34.Core.PrimeGroups where
  size := G.size
  primes := G.primes
  small := G.small
  prime := G.prime
  disjoint := G.disjoint
end Erdos821.S34Core
namespace Erdos821.Blueprint.Analytic
theorem hoeffding_fraction_proof: Erdos821.Blueprint.Analytic.hoeffding_fraction_statement :=
  @Erdos821.S34.Proofs.hoeffding_fraction
example : Erdos821.Blueprint.Analytic.hoeffding_fraction_statement := @hoeffding_fraction_proof
theorem hoeffding_fraction_bound_proof: Erdos821.Blueprint.Analytic.hoeffding_fraction_bound_statement :=
  @Erdos821.S34.Proofs.hoeffding_fraction_bound
example : Erdos821.Blueprint.Analytic.hoeffding_fraction_bound_statement := @hoeffding_fraction_bound_proof
theorem integer_bilinear_proof: Erdos821.Blueprint.Analytic.integer_bilinear_statement :=
  @Erdos821.S34.Proofs.integer_bilinear
example : Erdos821.Blueprint.Analytic.integer_bilinear_statement := @integer_bilinear_proof
theorem collapse_l2_proof: Erdos821.Blueprint.Analytic.collapse_l2_statement := by
  intro G k f s R hR hρ
  exact Erdos821.S34.Proofs.collapse_l2 (Erdos821.S34Core.coreGroups G) k f s R hR hρ
example : Erdos821.Blueprint.Analytic.collapse_l2_statement := @collapse_l2_proof
end Erdos821.Blueprint.Analytic
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
open Erdos821.Blueprint.Analytic (PrimeGroups L T)
theorem tuple_product_pos (G: PrimeGroups) (k: Fin G.size → ℕ) (z: Tuple G k) :
    0 < product G k z := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro j _
  exact (G.prime g (z g j).val (z g j).property).pos
theorem log_tuple_product (G: PrimeGroups) (k: Fin G.size → ℕ) (z: Tuple G k) :
    Real.log (product G k z) = ∑ g, ∑ j, Real.log (z g j).val := by
  simp only [product, Nat.cast_prod]
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro g _
    rw [Real.log_prod]
    intro j _
    exact_mod_cast (G.prime g (z g j).val (z g j).property).ne_zero
  · intro g _
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact_mod_cast (G.prime g (z g j).val (z g j).property).ne_zero
theorem slot_count_bound (G: PrimeGroups) (k: Fin G.size → ℕ) (m: ℕ)
    (hk : bigSlots G k m) : (∑ g, k g) ≤ m * G.big.card := by
  calc
    _ = ∑ g ∈ G.big, k g := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro g _ hg
      apply (hk.2 g).2
      simpa [PrimeGroups.big] using hg
    _ ≤ ∑ _g ∈ G.big, m := Finset.sum_le_sum fun g _ => (hk.2 g).1
    _ = _ := by simp [mul_comm]
theorem log_product_bounds (P: Geometry) (x: ℝ) (G: PrimeGroups)
    (hL : 0 ≤ L x) (hG : Admissible P x G) (k : Fin G.size → ℕ) (m : ℕ)
    (hk : bigSlots G k m) (z : Tuple G k) :
    L x ^ P.c ≤ Real.log (product G k z) ∧
      Real.log (product G k z) ≤ (m : ℝ) * P.C₀ * T x * L x ^ P.d := by
  have hlabel (g : Fin G.size) (j : Fin (k g)) :
      L x ^ P.c ≤ Real.log (z g j).val ∧ Real.log (z g j).val ≤ L x ^ P.d := by
    have hbig : g ∉ G.small := by
      intro hg
      have hz := (hk.2 g).2 hg
      have hj := j.isLt
      omega
    have hp := hG.2.2.2.1 g (z g j).val (z g j).property
    rw [ite_eq_right hbig] at hp
    have hpos : (0 : ℝ) < (z g j).val := by
      exact_mod_cast (G.prime g (z g j).val (z g j).property).pos
    constructor
    · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hp.1
    · simpa only [Real.log_exp] using Real.log_le_log hpos hp.2
  rw [log_tuple_product]
  have hnonneg (g : Fin G.size) (j : Fin (k g)) : 0 ≤ Real.log (z g j).val :=
    Real.log_natCast_nonneg _
  constructor
  · have hex : ∃ g, 0 < k g := by
      by_contra! h
      have hz : (∑ g, k g) = 0 := Finset.sum_eq_zero fun g _ => Nat.eq_zero_of_le_zero (h g)
      have hspos := hk.1
      omega
    obtain ⟨g, hg⟩ := hex
    let j : Fin (k g) := ⟨0, hg⟩
    exact (hlabel g j).1.trans ((Finset.single_le_sum (fun j _ => hnonneg g j)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun g => ∑ j, Real.log (z g j).val)
        (fun g _ => Finset.sum_nonneg fun j _ => hnonneg g j) (Finset.mem_univ g)))
  · calc
      _ ≤ ∑ g, ∑ _j : Fin (k g), L x ^ P.d :=
        Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun j _ => (hlabel g j).2
      _ = (∑ g, (k g : ℝ)) * L x ^ P.d := by simp [← Finset.sum_mul]
      _ ≤ ((m : ℝ) * (G.big.card : ℝ)) * L x ^ P.d := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL _)
        exact_mod_cast slot_count_bound G k m hk
      _ ≤ _ := by
        have hb := hG.2.1.2
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hd : 0 ≤ L x ^ P.d := Real.rpow_nonneg hL _
        nlinarith [mul_le_mul_of_nonneg_left hb hm,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hm) hd]
end
end Erdos821.S34Core
end

section
open Filter
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
theorem eventually_power_le_label_scale (A c ε: ℝ) (hc: 0 < c) (hε: 0 < ε) :
    ∀ᶠ x : ℝ in atTop, L x ^ A ≤ ε * Real.exp (L x ^ c) := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have ht : Tendsto (fun x => L x ^ c) atTop atTop := (tendsto_rpow_atTop hc).comp hL
  have ho := (isLittleO_rpow_exp_atTop (A / c)).comp_tendsto ht
  have hb := ho.bound hε
  filter_upwards [hb, hL.eventually_gt_atTop 0] with x hx hLx
  have he : (L x ^ c) ^ (A / c) = L x ^ A := by
    rw [← Real.rpow_mul hLx.le]
    congr 1
    field_simp
  change ‖(L x ^ c) ^ (A / c)‖ ≤ ε * ‖Real.exp (L x ^ c)‖ at hx
  rw [he] at hx
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLx A),
    abs_of_pos (Real.exp_pos _)] using hx
theorem eventually_log_count_bound (C: ℝ) (hC: 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, C * T x + 1 ≤ L x := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).comp_tendsto hL
  have hε : 0 < 1 / (2 * (C + 1)) := by positivity
  filter_upwards [hsmall.bound hε, hL.eventually_ge_atTop 2] with x hx hLx
  have ht : 0 ≤ T x := Real.log_nonneg (by linarith : 1 ≤ L x)
  have hLpos : 0 < L x := by linarith
  have hb : T x ≤ (1 / (2 * (C + 1))) * L x := by
    change ‖T x‖ ≤ (1 / (2 * (C + 1))) * ‖L x ^ (1 : ℝ)‖ at hx
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg ht, abs_of_pos hLpos] using hx
  have hm := (le_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp (by
    simpa only [one_div_mul_eq_div] using hb)
  nlinarith
end
end Erdos821.S34Core
end

section
noncomputable section
open Filter
open scoped BigOperators
namespace Erdos821.S2Gpar
open Erdos821.Blueprint.Graph
theorem eventually_N_plus_one_le_half_exp (F: FixedData) :
    ∀ᶠ x : ℝ in atTop,
      (N x : ℝ) + 1 ≤ (1 / 2) * Real.exp ((L x) ^ F.c) := by
  have hc : 0 < F.c := lt_trans F.a_pos (lt_trans F.ab F.bc)
  have hscale₀ := Erdos821.S34Core.eventually_power_le_label_scale
    1 F.c (1 / 10) hc (by norm_num : (0 : ℝ) < 1 / 10)
  have hscale : ∀ᶠ x : ℝ in atTop,
      (L x) ^ (1 : ℝ) ≤ (1 / 10) * Real.exp ((L x) ^ F.c) := by
    filter_upwards [hscale₀] with x hx
    simpa [Erdos821.Blueprint.Analytic.L, Erdos821.Blueprint.Graph.L] using hx
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [hscale, hL.eventually_ge_atTop 1] with x hx hLx
  have hLpow : (L x) ^ (1 : ℝ) = L x := Real.rpow_one _
  have hscale' : L x ≤ (1 / 10) * Real.exp ((L x) ^ F.c) := by
    simpa only [hLpow] using hx
  have hpow₀ : (L x) ^ ((52 : ℝ) / 100) ≤ (L x) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hLx (by norm_num : (52 : ℝ) / 100 ≤ 1)
  have hpow : (L x) ^ ((52 : ℝ) / 100) ≤ L x := by
    simpa only [Real.rpow_one] using hpow₀
  have hceil : (R x : ℝ) < (L x) ^ ((52 : ℝ) / 100) + 1 := by
    dsimp [R]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
  have hR : (R x : ℝ) ≤ L x + 1 := by
    calc
      (R x : ℝ) ≤ (L x) ^ ((52 : ℝ) / 100) + 1 := hceil.le
      _ ≤ L x + 1 := by simpa [add_comm] using add_le_add_right hpow 1
  have hN : (N x : ℝ) + 1 ≤ 5 * L x := by
    dsimp [N]
    push_cast
    calc
      2 * (R x : ℝ) + 1 ≤ 2 * (L x + 1) + 1 := by
        gcongr
      _ ≤ 5 * L x := by nlinarith [hLx]
  calc
    (N x : ℝ) + 1 ≤ 5 * L x := hN
    _ ≤ (1 / 2) * Real.exp ((L x) ^ F.c) := by
      calc
        5 * L x ≤ 5 * ((1 / 10) * Real.exp ((L x) ^ F.c)) :=
          mul_le_mul_of_nonneg_left hscale' (by norm_num)
        _ = (1 / 2) * Real.exp ((L x) ^ F.c) := by ring
theorem baselinePrime_ge_half_of_scale
    (F : FixedData) (x : ℝ) (p : ℕ)
    (_hL : 1 ≤ L x)
    (hN : (N x : ℝ) + 1 ≤ (1 / 2) * Real.exp ((L x) ^ F.c))
    (hp : Real.exp ((L x) ^ F.c) ≤ (p : ℝ))
    (hppos : 0 < (p : ℝ)) :
    1 / 2 ≤ baselinePrime F (N x) p := by
  have heta (i : Fin (N x + 1)) : eta F (N x) i ≤ 1 := by
    unfold eta
    have hv : 0 ≤ visitQ F.q (N x) i := by
      unfold visitQ
      split
      · exact Real.sqrt_nonneg _
      · exact F.q_pos.le
    linarith
  have hsum :
      (∑ i : Fin (N x + 1), eta F (N x) i) ≤ ((N x + 1 : ℕ) : ℝ) := by
    calc
      (∑ i : Fin (N x + 1), eta F (N x) i) ≤
          ∑ _i : Fin (N x + 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => heta i)
      _ = ((N x + 1 : ℕ) : ℝ) := by simp
  have hN' : ((N x + 1 : ℕ) : ℝ) ≤ (1 / 2) * Real.exp ((L x) ^ F.c) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hN
  have hpHalf : ((N x + 1 : ℕ) : ℝ) ≤ (p : ℝ) / 2 := by
    calc
      ((N x + 1 : ℕ) : ℝ) ≤ Real.exp ((L x) ^ F.c) / 2 := by nlinarith [hN']
      _ ≤ (p : ℝ) / 2 := div_le_div_of_nonneg_right hp (by norm_num)
  have hinvprod : (p : ℝ)⁻¹ * ((N x + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hpHalf (inv_nonneg.mpr hppos.le)
    have heq : (p : ℝ)⁻¹ * ((p : ℝ) / 2) = 1 / 2 := by
      field_simp [ne_of_gt hppos]
    rw [heq] at hmul
    exact hmul
  have hprod :
      (p : ℝ)⁻¹ * (∑ i : Fin (N x + 1), eta F (N x) i) ≤ 1 / 2 := by
    calc
      _ ≤ (p : ℝ)⁻¹ * ((N x + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hppos.le)
      _ ≤ 1 / 2 := hinvprod
  unfold baselinePrime
  linarith
theorem GhostAnalyticParametersTask_proof :
    ∀ (F : FixedData) (r : MemoryParameters F),
      Erdos821.S2Core.GhostAnalyticParametersTask F r := by
  intro F r
  let Acoef : ℝ := 4 * max 1 F.vMax * r.v / r.rho
  let Cv : ℝ := Acoef * F.C₀
  have hmax : 0 < max 1 F.vMax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hv : 0 < r.v := lt_trans zero_lt_one r.v_gt
  have hAcoefPos : 0 < Acoef := by
    dsimp [Acoef]
    exact div_pos (mul_pos (mul_pos (by norm_num) hmax) hv) r.rho_pos
  have hAcoef : 0 ≤ Acoef := hAcoefPos.le
  have hCv : 0 ≤ Cv := by dsimp [Cv]; exact mul_nonneg hAcoef F.C₀_pos.le
  have hscale := eventually_N_plus_one_le_half_exp F
  have hgood : ∀ᶠ x : ℝ in atTop,
      Real.exp 1 ≤ x ∧ (N x : ℝ) + 1 ≤ (1 / 2) * Real.exp ((L x) ^ F.c) := by
    filter_upwards [hscale, eventually_ge_atTop (Real.exp 1)] with x hxscale hxexp
    exact ⟨hxexp, hxscale⟩
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hgood
  refine ⟨Cv, hCv, x₀, ?_⟩
  intro x hx P hP
  rcases hx₀ x hx with ⟨hxexp, hN⟩
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hL : 1 ≤ L x := by
    have hlog := Real.log_le_log (Real.exp_pos 1) hxexp
    simpa only [L, Real.log_exp] using hlog
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL
  rcases hP with ⟨_, _, _, hBigCount, hV, hPrime⟩
  have hVpos : ∀ g : P.Group, 0 < P.V g ∧ P.V g ≤ F.vMax := by
    intro g
    rcases hV g with ⟨hlo, hhi⟩
    exact ⟨lt_of_lt_of_le F.vMin_pos hlo, hhi⟩
  have hBaselineHalf : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      (1 / 2 : ℝ) ≤ baselinePrime F (N x) p.val := by
    intro g p
    have hrange := hPrime g.val p.val p.property
    rw [g.property] at hrange
    have hpLower : Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) := hrange.1
    have hpPos : 0 < (p.val : ℝ) := by
      exact_mod_cast (P.prime g.val p.val p.property).pos
    exact baselinePrime_ge_half_of_scale F x p.val hL hN hpLower hpPos
  have hBaseline : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      0 < baselinePrime F (N x) p.val := by
    intro g p
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hBaselineHalf g p)
  refine ⟨hVpos, ?_, ?_, ?_⟩
  · exact hBaseline
  · intro g
    have hVg : 0 < P.V g.val := (hVpos g.val).1
    calc
      (∑ p : P.Prime g.val, tiltedMu F P (N x) g.val p) ≤
          ∑ p : P.Prime g.val,
            2 * (P.V g.val)⁻¹ * (p.val : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p _
        have hpPos : 0 < (p.val : ℝ) := by
          exact_mod_cast (P.prime g.val p.val p.property).pos
        have hbase := hBaselineHalf g p
        have hden : P.V g.val * (p.val : ℝ) * (1 / 2) ≤
            P.V g.val * (p.val : ℝ) * baselinePrime F (N x) p.val := by
          have hmul := mul_le_mul_of_nonneg_left hbase
            (mul_nonneg hVg.le hpPos.le)
          simpa [mul_assoc] using hmul
        have hminPos : 0 < P.V g.val * (p.val : ℝ) * (1 / 2) := by positivity
        have hmaxPos : 0 < P.V g.val * (p.val : ℝ) *
            baselinePrime F (N x) p.val := by positivity
        calc
          tiltedMu F P (N x) g.val p =
              (P.V g.val * (p.val : ℝ) * baselinePrime F (N x) p.val)⁻¹ := rfl
          _ ≤ (P.V g.val * (p.val : ℝ) * (1 / 2))⁻¹ :=
            (inv_le_inv₀ hmaxPos hminPos).mpr hden
          _ = 2 * (P.V g.val)⁻¹ * (p.val : ℝ)⁻¹ := by
            field_simp [ne_of_gt hVg, ne_of_gt hpPos]
      _ = 2 * (P.V g.val)⁻¹ *
          (∑ p : P.Prime g.val, (p.val : ℝ)⁻¹) := by
        rw [← Finset.mul_sum]
      _ = 2 := by
        have hVsum : (∑ p : P.Prime g.val, (p.val : ℝ)⁻¹) = P.V g.val := by
          change (∑ p ∈ (P.primes g.val).attach, (p.val : ℝ)⁻¹) =
            ∑ p ∈ P.primes g.val, (p : ℝ)⁻¹
          exact Finset.sum_attach (P.primes g.val) (fun p : ℕ => (p : ℝ)⁻¹)
        rw [hVsum]
        field_simp [ne_of_gt hVg]
  · calc
      (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card =
          Real.exp (Acoef * (P.bigGroups.card : ℝ)) := by
            dsimp [Acoef]
            rw [← Real.exp_nat_mul]
            congr 1; ring
      _ ≤ Real.exp (Acoef * (F.C₀ * T x)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hBigCount hAcoef
      _ = (L x) ^ Cv := by
        rw [Real.rpow_def_of_pos hLpos]
        congr 1
        dsimp [Cv, Acoef, T, L]
        ring
example (F : FixedData) (r : MemoryParameters F) :
    Erdos821.S2Core.GhostAnalyticParametersTask F r :=
  GhostAnalyticParametersTask_proof F r
end Erdos821.S2Gpar
end
end

section
open Filter
namespace Erdos821.S2Tail
open Erdos821.Blueprint.Graph
theorem tail_scale_bounds: ∀ᶠ x: ℝ in atTop,
    1 ≤ L x ∧ 0 ≤ T x ∧ T x ≤ (L x) ^ ((1 : ℝ) / 10) ∧
      (N x : ℝ) * T x ≤ 4 * L x ∧
      ((N x + 1 : ℕ) : ℝ) * T x ≤ 5 * L x := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have hsmall : (fun x : ℝ => Real.log (L x)) =o[atTop]
      fun x => (L x) ^ ((1 : ℝ) / 10) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 10)).comp_tendsto hL
  filter_upwards [hL.eventually_ge_atTop 1, hsmall.bound (by norm_num : (0 : ℝ) < 1)] with x hx hsmallx
  have hLpos : 0 < L x := by linarith
  have hLnonneg : 0 ≤ L x := hLpos.le
  have hTnonneg : 0 ≤ T x := Real.log_nonneg hx
  have hlogNonneg : 0 ≤ Real.log (L x) := Real.log_nonneg hx
  have hpowNonneg : 0 ≤ (L x) ^ ((1 : ℝ) / 10) := Real.rpow_nonneg hLnonneg _
  have hTle : T x ≤ (L x) ^ ((1 : ℝ) / 10) := by
    change ‖Real.log (L x)‖ ≤ 1 * ‖(L x) ^ ((1 : ℝ) / 10)‖ at hsmallx
    have habs : |Real.log (L x)| ≤ 1 * |(L x) ^ ((1 : ℝ) / 10)| := by
      simpa only [Real.norm_eq_abs] using hsmallx
    rw [abs_of_nonneg hlogNonneg, abs_of_nonneg hpowNonneg] at habs
    simpa [T] using habs
  let w : ℝ := (L x) ^ ((52 : ℝ) / 100)
  have hwge : 1 ≤ w := by
    dsimp [w]
    exact Real.one_le_rpow hx (by norm_num)
  have hceil : (R x : ℝ) < w + 1 := by
    dsimp [R, w]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hLnonneg _)
  have hN : (N x : ℝ) ≤ 4 * w := by
    calc
      (N x : ℝ) = 2 * (R x : ℝ) := by simp [N]
      _ ≤ 2 * (w + 1) := by nlinarith
      _ ≤ 4 * w := by nlinarith
  have hNplus : ((N x + 1 : ℕ) : ℝ) ≤ 5 * w := by
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith
  have hwpow : w * (L x) ^ ((1 : ℝ) / 10) ≤ L x := by
    have hadd : (52 : ℝ) / 100 + (1 : ℝ) / 10 ≤ 1 := by norm_num
    calc
      w * (L x) ^ ((1 : ℝ) / 10) = (L x) ^ ((52 : ℝ) / 100 + (1 : ℝ) / 10) := by
        dsimp [w]
        rw [← Real.rpow_add hLpos]
      _ ≤ (L x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hadd
      _ = L x := Real.rpow_one _
  have hwt : w * T x ≤ L x := by
    calc
      w * T x ≤ w * (L x) ^ ((1 : ℝ) / 10) := mul_le_mul_of_nonneg_left hTle (by positivity)
      _ ≤ L x := hwpow
  have hNT : (N x : ℝ) * T x ≤ 4 * L x := by
    calc
      (N x : ℝ) * T x ≤ (4 * w) * T x := mul_le_mul_of_nonneg_right hN hTnonneg
      _ = 4 * (w * T x) := by ring
      _ ≤ 4 * L x := mul_le_mul_of_nonneg_left hwt (by norm_num)
  have hNplusT : ((N x + 1 : ℕ) : ℝ) * T x ≤ 5 * L x := by
    calc
      ((N x + 1 : ℕ) : ℝ) * T x ≤ (5 * w) * T x := mul_le_mul_of_nonneg_right hNplus hTnonneg
      _ = 5 * (w * T x) := by ring
      _ ≤ 5 * L x := mul_le_mul_of_nonneg_left hwt (by norm_num)
  exact ⟨hx, hTnonneg, hTle, hNT, hNplusT⟩
theorem TailAbsorptionTask_proof: Erdos821.S2Core.TailAbsorptionTask := by
  intro Ccap Cpath E hCcap hCpath hE
  let D : ℝ := 4 * Ccap * Real.log 2 + 5 * Cpath + 4 * E
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hDnonneg : 0 ≤ D := by
    dsimp [D]
    positivity
  have hDsmall : ∀ᶠ x : ℝ in atTop, D / Real.log 2 ≤ L x := by
    exact Real.tendsto_log_atTop.eventually_ge_atTop (D / Real.log 2)
  have hgood : ∀ᶠ x : ℝ in atTop, ∀ cap : ℕ,
      (cap : ℝ) ≤ Ccap * (N x : ℝ) * T x →
      (2 : ℝ) ^ ((cap : ℤ) - (memoryCutoff x : ℤ)) *
          (L x) ^ (Cpath * (N x + 1 : ℕ)) ≤
        (L x) ^ (-E * (N x : ℝ)) := by
    filter_upwards [tail_scale_bounds, hDsmall] with x hs hsD cap hcap
    rcases hs with ⟨hLone, hTnonneg, hTle, hNT, hNplusT⟩
    let n : ℝ := (N x : ℝ)
    let n1 : ℝ := ((N x + 1 : ℕ) : ℝ)
    let l : ℝ := L x
    let t : ℝ := T x
    have hnT : n * t ≤ 4 * l := by simpa [n, l, t] using hNT
    have hn1T : n1 * t ≤ 5 * l := by simpa [n1, l, t] using hNplusT
    have hcap' : (cap : ℝ) ≤ Ccap * n * t := by simpa [n, t] using hcap
    have hLpos : 0 < l := by dsimp [l]; linarith
    have hcut : l ^ (2 : ℕ) ≤ (memoryCutoff x : ℝ) := by
      dsimp [l, memoryCutoff]
      exact Nat.le_ceil _
    have hCcapLog : 0 ≤ Ccap * Real.log 2 := mul_nonneg hCcap.le hlog2.le
    have hE : 0 ≤ E := hE.le
    have htermCap : Ccap * n * t * Real.log 2 ≤ 4 * Ccap * Real.log 2 * l := by
      calc
        Ccap * n * t * Real.log 2 = (Ccap * Real.log 2) * (n * t) := by ring
        _ ≤ (Ccap * Real.log 2) * (4 * l) :=
          mul_le_mul_of_nonneg_left hnT hCcapLog
        _ = 4 * Ccap * Real.log 2 * l := by ring
    have htermPath : Cpath * n1 * t ≤ 5 * Cpath * l := by
      calc
        Cpath * n1 * t = Cpath * (n1 * t) := by ring
        _ ≤ Cpath * (5 * l) := mul_le_mul_of_nonneg_left hn1T hCpath
        _ = 5 * Cpath * l := by ring
    have htermE : E * n * t ≤ 4 * E * l := by
      calc
        E * n * t = E * (n * t) := by ring
        _ ≤ E * (4 * l) := mul_le_mul_of_nonneg_left hnT hE
        _ = 4 * E * l := by ring
    have hsum : Ccap * n * t * Real.log 2 + Cpath * n1 * t + E * n * t ≤ D * l := by
      dsimp [D]
      linarith [htermCap, htermPath, htermE]
    have hcapLog : (cap : ℝ) * Real.log 2 ≤ Ccap * n * t * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcap' hlog2.le
    have hcutLog : l ^ (2 : ℕ) * Real.log 2 ≤
        (memoryCutoff x : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcut hlog2.le
    have hDle : D ≤ Real.log 2 * l := by
      calc
        D ≤ l * Real.log 2 := (div_le_iff₀ hlog2).mp (by simpa [l] using hsD)
        _ = Real.log 2 * l := by ring
    have hDmul : D * l ≤ l ^ (2 : ℕ) * Real.log 2 := by
      calc
        D * l ≤ (Real.log 2 * l) * l := mul_le_mul_of_nonneg_right hDle hLpos.le
        _ = l ^ (2 : ℕ) * Real.log 2 := by ring
    have hExponent :
        (((cap : ℤ) - (memoryCutoff x : ℤ) : ℤ) : ℝ) * Real.log 2 +
          Cpath * n1 * t + E * n * t ≤ 0 := by
      have hcast : (((cap : ℤ) - (memoryCutoff x : ℤ) : ℤ) : ℝ) =
          (cap : ℝ) - (memoryCutoff x : ℝ) := by simp
      calc
        _ = ((cap : ℝ) - (memoryCutoff x : ℝ)) * Real.log 2 +
              Cpath * n1 * t + E * n * t := by rw [hcast]
        _ ≤ Ccap * n * t * Real.log 2 + Cpath * n1 * t + E * n * t -
              l ^ (2 : ℕ) * Real.log 2 := by nlinarith [hcapLog, hcutLog]
        _ ≤ D * l - l ^ (2 : ℕ) * Real.log 2 := by linarith [hsum]
        _ ≤ 0 := sub_nonpos.mpr hDmul
    have hBase : (2 : ℝ) ^ ((cap : ℤ) - (memoryCutoff x : ℤ)) =
        Real.exp (Real.log 2 *
          (((cap : ℤ) - (memoryCutoff x : ℤ) : ℤ) : ℝ)) := by
      rw [← Real.rpow_intCast (2 : ℝ) ((cap : ℤ) - (memoryCutoff x : ℤ))]
      exact Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) _
    have hPowL (a : ℝ) : l ^ a = Real.exp (Real.log l * a) :=
      Real.rpow_def_of_pos hLpos a
    rw [hBase, hPowL, hPowL, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [show Real.log l = t by rfl]
    dsimp [n, n1, t, l] at hExponent ⊢
    nlinarith [hExponent]
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hgood
  exact ⟨x₀, fun x hx cap hcap => hx₀ x hx cap hcap⟩
end Erdos821.S2Tail
end

section
noncomputable section
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
theorem concrete_truncated_memory_estimate (F: FixedData) (r: MemoryParameters F)
    (hBoundary : EmptyBoundaryMassTask) (hRare : MemoryRareTask F r)
    (hHigh : HighRankMemoryTask F r) : UniformTruncatedMemoryEstimate F r :=
  RestoredMemoryNormTask_proof F r
    (Erdos821.S2Gpar.GhostAnalyticParametersTask_proof F r) hBoundary
    (MemoryEdgeAbsoluteTask_proof F r) hRare (MemoryCleanTask_proof F r)
    (Erdos821.S2Contr.WholeEdgeContractionTask_proof F r) LowRankMemoryTask_proof hHigh
theorem concrete_full_memory_estimate (F: FixedData) (r: MemoryParameters F)
    (hBoundary : EmptyBoundaryMassTask) (hRare : MemoryRareTask F r)
    (hHigh : HighRankMemoryTask F r) (hFull : FullMemoryNormTask F r) :
    UniformFullMemoryEstimate F r :=
  hFull (Erdos821.S2Gpar.GhostAnalyticParametersTask_proof F r) hBoundary
    (MemoryEdgeAbsoluteTask_proof F r) (concrete_truncated_memory_estimate F r hBoundary hRare hHigh)
    Erdos821.S2Tail.TailAbsorptionTask_proof
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def closedPhysicalExpression {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (n : ℕ) (z : ℤ) : ℂ :=
  ∑ Q : ResiduePath A n,
    if Q.Valid ∧ Q.offset (Fin.last n) = 0 then
      (P.markMass (J + F.ell) : ℂ) * (∏ i : Fin n, Q.edgeCoefficient 0 i) *
        (P.pathFactor n (visitQ F.q n) Q.offset Q.active z : ℂ)
    else 0
def PhysicalPathExpansionTask: Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m r : ℕ) (A : Model F P J m),
    0 < r → ∀ z : ℤ,
      A.rootMoment r z = (closedPhysicalExpression A (2 * r) z).re
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
theorem finite_average_product {α β: Type*} [Fintype α] (s: Finset β)
    (d : ℝ) (c : α → ℂ) (f : β → α → ℝ) :
    (d : ℂ) * (∑ z ∈ s, ∑ a : α, c a * (f z a : ℂ)) =
      ∑ a : α, c a * ((d * ∑ z ∈ s, f z a : ℝ) : ℂ) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  ring
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ} (A: Model F P J m) (n: ℕ)
def closedPathCoefficient (Q: ResiduePath A n): ℂ :=
  if Q.Valid ∧ Q.offset (Fin.last n) = 0 then
    (P.markMass (J + F.ell) : ℂ) * ∏ i : Fin n, Q.edgeCoefficient 0 i
  else 0
def closedResidueExpression: ℂ :=
  ∑ Q : ResiduePath A n, closedPathCoefficient A n Q *
    (P.residueExpectation n (visitQ F.q n) Q.offset Q.active : ℂ)
def closedAbsoluteResidueExpression: ℝ :=
  ∑ Q : ResiduePath A n, ‖closedPathCoefficient A n Q‖ *
    P.residueExpectation n (visitQ F.q n) Q.offset Q.active
theorem closedPhysicalExpression_eq :
    ∀ z, closedPhysicalExpression A n z =
      ∑ Q : ResiduePath A n, closedPathCoefficient A n Q *
        (P.pathFactor n (visitQ F.q n) Q.offset Q.active z : ℂ) := by
  intro z
  apply Finset.sum_congr rfl
  intro Q _
  by_cases h : Q.Valid ∧ Q.offset (Fin.last n) = 0 <;>
    simp [closedPathCoefficient, h]
theorem closed_replacement_bound (X epsilon: ℝ)
    (hreplace : ∀ Q : ResiduePath A n, Q.Valid →
      |((dyad X).card : ℝ)⁻¹ * ∑ z ∈ dyad X,
          P.pathFactor n (visitQ F.q n) Q.offset Q.active z -
        P.residueExpectation n (visitQ F.q n) Q.offset Q.active| ≤
      epsilon * P.residueExpectation n (visitQ F.q n) Q.offset Q.active) :
    ‖Complex.ofReal (((dyad X).card : ℝ)⁻¹) *
        (∑ z ∈ dyad X, closedPhysicalExpression A n z) - closedResidueExpression A n‖ ≤
      epsilon * closedAbsoluteResidueExpression A n := by
  let avg (Q : ResiduePath A n) : ℝ := ((dyad X).card : ℝ)⁻¹ *
    ∑ z ∈ dyad X, P.pathFactor n (visitQ F.q n) Q.offset Q.active z
  let res (Q : ResiduePath A n) : ℝ :=
    P.residueExpectation n (visitQ F.q n) Q.offset Q.active
  have he : Complex.ofReal (((dyad X).card : ℝ)⁻¹) *
        (∑ z ∈ dyad X, closedPhysicalExpression A n z) - closedResidueExpression A n =
      ∑ Q : ResiduePath A n, closedPathCoefficient A n Q * ((avg Q - res Q : ℝ) : ℂ) := by
    simp_rw [closedPhysicalExpression_eq]
    rw [finite_average_product]
    unfold closedResidueExpression
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro Q _
    simp only [Complex.ofReal_sub]
    ring
  rw [he]
  calc
    _ ≤ ∑ Q : ResiduePath A n,
        ‖closedPathCoefficient A n Q * ((avg Q - res Q : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ Q : ResiduePath A n,
        ‖closedPathCoefficient A n Q‖ * (epsilon * res Q) := by
      apply Finset.sum_le_sum
      intro Q _
      by_cases hv : Q.Valid ∧ Q.offset (Fin.last n) = 0
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hreplace Q hv.1) (norm_nonneg _)
      · simp only [closedPathCoefficient, ite_eq_right hv, norm_zero, zero_mul, le_refl]
    _ = epsilon * closedAbsoluteResidueExpression A n := by
      unfold closedAbsoluteResidueExpression
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Q _
      dsimp only [res]
      ring
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def AbsoluteClosedRootTask: Prop :=
  HistoryStructureProofs → SpanGhostWeightTask → SpanMarkWeightTask → SpanSumTask →
  ResidueFactorizationTask →
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m), 0 < n →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) →
    (∀ g, P.V g ≠ 0) →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) →
    ∀ rho v CG CE : ℝ, rho ≠ 0 → 1 ≤ v → 0 ≤ CG → 0 ≤ CE →
    (∀ (i : Fin (n + 1)) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ≤
        CG * P.memoryWeight v s) →
    (∀ (i : Fin n) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteMemoryEdgeKernel A n rho 0 i .all s t * P.memoryWeight v t) ∧
      (∑' t, absoluteMemoryEdgeKernel A n rho 0 i .all s t * P.memoryWeight v t) ≤
        CE * P.memoryWeight v s) →
      closedAbsoluteResidueExpression A n ≤
        CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n
end Erdos821.S2Core
end
end

section
noncomputable section
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
structure MemoryTransferenceProofs : Prop where
  ghostParameters : ∀ (F : FixedData) (r : MemoryParameters F), GhostAnalyticParametersTask F r
  emptyBoundary : EmptyBoundaryMassTask
  nondiv : BigPrimeNondivTask
  absoluteEdge : ∀ (F : FixedData) (r : MemoryParameters F), MemoryEdgeAbsoluteTask F r
  fullMemory : ∀ (F : FixedData) (r : MemoryParameters F), UniformFullMemoryEstimate F r
  structureProofs : HistoryStructureProofs
  ghostWeights : SpanGhostWeightTask
  markWeights : SpanMarkWeightTask
  spanSum : SpanSumTask
  residues : ResidueFactorizationTask
  physicalPaths : PhysicalPathExpansionTask
  absoluteRoot : AbsoluteClosedRootTask
  crt : Erdos821.Blueprint.Graph.uniform_residue_replacement_statement
def LocalTransferenceAssemblyTask: Prop :=
  MemoryTransferenceProofs → Erdos821.Blueprint.Graph.local_transference_statement
def AbsolutePhysicalPacketTask: Prop := AbsolutePhysicalBounds
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open Filter
open Erdos821.Blueprint.Graph
open scoped Classical
namespace Erdos821.P3Core
lemma group_count_le_two_C0_mul_T {F: FixedData} {P: PrimeGroups} {x: ℝ}
    (hP : P.Admissible F x) :
    (P.count : ℝ) ≤ 2 * F.C₀ * T x := by
  classical
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset P.Group)) (p := fun g => P.big g = false)
  have hgroups : P.smallGroups.card + P.bigGroups.card = P.count := by
    simpa [PrimeGroups.smallGroups, PrimeGroups.bigGroups] using hcard
  rcases hP with ⟨_, hsmall, _, hbig, _⟩
  have hgroupsR : (P.smallGroups.card : ℝ) + (P.bigGroups.card : ℝ) = P.count := by
    exact_mod_cast hgroups
  calc
    (P.count : ℝ) = (P.smallGroups.card : ℝ) + (P.bigGroups.card : ℝ) := hgroupsR.symm
    _ ≤ F.C₀ * T x + F.C₀ * T x := add_le_add hsmall hbig
    _ = 2 * F.C₀ * T x := by ring
lemma allPrimes_sum_le_exp_bound {F: FixedData} {P: PrimeGroups} {x: ℝ}
    (hP : P.Admissible F x) (hL : 1 ≤ L x) :
    (∑ p ∈ P.allPrimes, (p : ℝ)) ≤
      3 * (P.count : ℝ) * Real.exp (2 * (L x) ^ F.d) := by
  classical
  let M : ℝ := Real.exp ((L x) ^ F.d)
  have hMpos : 0 < M := Real.exp_pos _
  have hMge1 : 1 ≤ M := by
    apply Real.one_le_exp_iff.mpr
    positivity
  have hceil : (Nat.ceil M : ℝ) < M + 1 := by
    exact Nat.ceil_lt_add_one (by positivity)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset P.Group)) P.primes := by
    intro g hg k hk hne
    exact P.disjoint g k hne
  have hsumParts :
      (∑ p ∈ P.allPrimes, (p : ℝ)) =
        ∑ g : P.Group, ∑ p ∈ P.primes g, (p : ℝ) := by
    simpa [PrimeGroups.allPrimes] using
      (Finset.sum_biUnion hdisj (f := fun p : ℕ => (p : ℝ)))
  have hgroup : ∀ g : P.Group,
      (∑ p ∈ P.primes g, (p : ℝ)) ≤ 3 * M ^ 2 := by
    intro g
    have hsubset : P.primes g ⊆ Finset.Iic (Nat.ceil M) := by
      intro p hp
      have hpM := groupPrime_upper_of_admissible hP hL
        (⟨p, Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, hp⟩⟩ : P.GroupPrime)
      have hpnat : p ≤ Nat.ceil M := by
        have hreal : (p : ℝ) ≤ (Nat.ceil M : ℝ) := by
          dsimp [M] at hpM ⊢
          exact hpM.trans (Nat.le_ceil _)
        exact_mod_cast hreal
      exact Finset.mem_Iic.mpr hpnat
    have hcard : (P.primes g).card ≤ Nat.ceil M + 1 := by
      calc
        (P.primes g).card ≤ (Finset.Iic (Nat.ceil M)).card := Finset.card_le_card hsubset
        _ = Nat.ceil M + 1 := by simp
    calc
      (∑ p ∈ P.primes g, (p : ℝ)) ≤
          ∑ p ∈ P.primes g, M := by
            apply Finset.sum_le_sum
            intro p hp
            have hpM := groupPrime_upper_of_admissible hP hL
              (⟨p, Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, hp⟩⟩ : P.GroupPrime)
            simpa [M] using hpM
      _ = (P.primes g).card * M := by simp [mul_comm]
      _ ≤ ((Nat.ceil M + 1 : ℕ) : ℝ) * M := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hMpos.le
      _ ≤ 3 * M ^ 2 := by
            have hcardR : ((Nat.ceil M + 1 : ℕ) : ℝ) ≤ M + 2 := by
              push_cast
              linarith [hceil]
            nlinarith [hMge1]
  calc
    (∑ p ∈ P.allPrimes, (p : ℝ)) =
        ∑ g : P.Group, ∑ p ∈ P.primes g, (p : ℝ) := hsumParts
    _ ≤ ∑ _g : P.Group, 3 * M ^ 2 := Finset.sum_le_sum fun g hg => hgroup g
    _ = 3 * (P.count : ℝ) * (Real.exp ((L x) ^ F.d) * Real.exp ((L x) ^ F.d)) := by
          simp [M]
          ring
    _ = 3 * (P.count : ℝ) * Real.exp ((L x) ^ F.d + (L x) ^ F.d) := by
          rw [← Real.exp_add]
    _ = 3 * (P.count : ℝ) * Real.exp (2 * (L x) ^ F.d) := by
          congr 2; ring
lemma groupPrime_sum_eq_allPrimes {P: PrimeGroups} (f: ℕ → ℝ) :
    (∑ p : P.GroupPrime, f p.val) = ∑ p ∈ P.allPrimes, f p := by
  classical
  change (∑ p ∈ P.allPrimes.attach, f p.val) = _
  rw [Finset.sum_attach]
lemma tendsto_T_div_L_rpow (r: ℝ) (hr: 0 < r) :
    Tendsto (fun x : ℝ => T x / (L x) ^ r) atTop (nhds 0) := by
  have hL : Tendsto L atTop atTop := by
    change Tendsto Real.log atTop atTop
    exact Real.tendsto_log_atTop
  have hratio : Tendsto (fun y : ℝ => Real.log y / y ^ r) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  simpa [T, L, Function.comp_def] using hratio.comp hL
lemma eventually_const_mul_L_le_exp_Lpow (c d: ℝ) (hd: 0 < d) :
    ∀ᶠ x : ℝ in atTop, c * L x ≤ Real.exp ((L x) ^ d) := by
  have hL : Tendsto L atTop atTop := by
    change Tendsto Real.log atTop atTop
    exact Real.tendsto_log_atTop
  have hpow : Tendsto (fun x : ℝ => (L x) ^ d) atTop atTop :=
    (tendsto_rpow_atTop hd).comp hL
  have hdecay :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d⁻¹ 1 (by norm_num)).comp hpow
  have hsmall : ∀ᶠ x : ℝ in atTop,
      c * (((L x) ^ d) ^ d⁻¹ * Real.exp (-((L x) ^ d))) < 1 := by
    have hcT : Tendsto (fun x : ℝ =>
        c * ((L x) ^ d) ^ d⁻¹ * Real.exp (-((L x) ^ d))) atTop (nhds 0) := by
      simpa [mul_assoc] using (tendsto_const_nhds.mul hdecay)
    simpa [mul_assoc] using
      hcT.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hsmall, hL.eventually_ge_atTop 1] with x hx hLx
  have hpowEq : ((L x) ^ d) ^ d⁻¹ = L x :=
    Real.rpow_rpow_inv (le_trans (by norm_num) hLx) hd.ne'
  have hsmall' : c * L x * Real.exp (-((L x) ^ d)) < 1 := by
    simpa [hpowEq, mul_assoc] using hx
  have hdiv : c * L x / Real.exp ((L x) ^ d) < 1 := by
    rw [div_eq_mul_inv, ← Real.exp_neg]
    simpa [mul_assoc] using hsmall'
  exact (div_lt_one (Real.exp_pos _)).mp hdiv |>.le
lemma eventually_const_mul_L_rpow_le_exp_L_rpow
    (c s d : ℝ) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, c * (L x) ^ s ≤ Real.exp ((L x) ^ d) := by
  have hL : Tendsto L atTop atTop := by
    change Tendsto Real.log atTop atTop
    exact Real.tendsto_log_atTop
  have hpow : Tendsto (fun x : ℝ => (L x) ^ d) atTop atTop :=
    (tendsto_rpow_atTop hd).comp hL
  have hdecay :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / d) 1 (by norm_num)).comp hpow
  have hsmall : ∀ᶠ x : ℝ in atTop,
      c * (((L x) ^ d) ^ (s / d) * Real.exp (-((L x) ^ d))) < 1 := by
    have hcT : Tendsto (fun x : ℝ =>
        c * ((L x) ^ d) ^ (s / d) * Real.exp (-((L x) ^ d))) atTop (nhds 0) := by
      simpa [mul_assoc] using (tendsto_const_nhds.mul hdecay)
    simpa [mul_assoc] using
      hcT.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hsmall, hL.eventually_gt_atTop 0] with x hx hLx
  have hpowEq : ((L x) ^ d) ^ (s / d) = (L x) ^ s := by
    rw [← Real.rpow_mul (le_of_lt hLx) d (s / d)]
    congr 1
    field_simp [hd.ne']
  have hsmall' : c * (L x) ^ s * Real.exp (-((L x) ^ d)) < 1 := by
    simpa [hpowEq, mul_assoc] using hx
  have hdiv : c * (L x) ^ s / Real.exp ((L x) ^ d) < 1 := by
    rw [div_eq_mul_inv, ← Real.exp_neg]
    simpa [mul_assoc] using hsmall'
  exact (div_lt_one (Real.exp_pos _)).mp hdiv |>.le
end Erdos821.P3Core
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
