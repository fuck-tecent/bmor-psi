import Conjectures.Goldbach.Ogp14SecondUnion14.Rank
import Conjectures.Goldbach.Ogp14SieveLimit

open Finset Filter Topology FiniteLevel
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

abbrev Points := Fin 7 → curve.Point

def parameter (pts : Points) (param : ℤ) : curve.Point :=
  ∑ idx : Fin 7, param ^ idx.val • pts idx

def packet (pts : Points) (param : ℤ) : Fin 1 → curve.Point := fun _ => parameter pts param

def joint (pts : Points) (params : Finset ℤ) (level prime : ℕ) : Prop :=
  ∀ param ∈ params, pass (W := model) (packet pts param) level prime

def generates (pt : curve.Point) (prime : ℕ) : Prop :=
  ∃ hp : Nat.Prime prime,
    letI : Fact (Nat.Prime prime) := ⟨hp⟩
    (red model prime).Δ ≠ 0 ∧ ∃ pts : Fin 1 → Pt model prime,
      (∀ idx, reduces (W := model) pt (pts idx)) ∧
      ∀ target : Pt model prime, ∃ coeff : Fin 1 → ℤ, ∑ idx, coeff idx • pts idx = target

def success (pts : Points) (params : Finset ℤ) (prime : ℕ) : Prop :=
  ∃ param ∈ params, generates (parameter pts param) prime

lemma packet_independent {pts : Points} (hp : GivenPoints pts) (param : ℤ)
    (coeff : Fin 1 → ℤ) (eq : ∑ idx, coeff idx • packet pts param idx = 0) :
    ∀ idx, coeff idx = 0 := by
  simp only [Fin.sum_univ_one, packet, parameter, Finset.smul_sum, ← mul_smul] at eq
  have hz := independent hp _ eq 0
  intro idx
  simpa [Subsingleton.elim idx 0] using hz

lemma bounded {pts : Points} (hp : GivenPoints pts) (param : ℤ) (level : ℕ) :
    FiberBound (W := model) (packet pts param) level :=
  box_of_fibers _ (division_of_almost _ (Generic.almostDivision _ le_rfl
    (packet_independent hp param))) level

lemma bounded_bad {pts : Points} (hp : GivenPoints pts) (param : ℤ) (level : ℕ) :
    ∃ poly : Polynomial ℤ, poly ≠ 0 ∧ ∀ prime : Nat.Primes,
      ¬ pass (W := model) (packet pts param) level prime.val →
      ∃ assignment : Slots 1 level → ZMod prime.val,
        (∀ idx, Polynomial.aeval (assignment idx) poly = 0) ∧
        bad (W := model) (packet pts param) level ⟨prime,assignment⟩ := by
  obtain ⟨poly, hn, bound⟩ := bounded hp param level
  refine ⟨poly, hn, fun prime fail => ?_⟩
  obtain ⟨assignment, witness⟩ := (bad_iff (W := model) _ _ prime).mpr fail
  obtain ⟨zero, one, roots⟩ := bound prime
  rcases witness with disc | invalid | ⟨small, coeff, inj, eq⟩
  · exact ⟨0, fun _ => zero, Or.inl disc⟩
  · exact ⟨0, fun _ => zero, Or.inr (Or.inl invalid)⟩
  let points := fun idx => readPt model small idx ⟨prime,assignment⟩
  obtain ⟨alt, ha, agree⟩ := read_box small prime points poly zero one
    (fun idx => roots small (coeff idx) _ (eq idx))
  refine ⟨alt,ha,Or.inr (Or.inr ⟨small,coeff,?_,?_⟩)⟩
  · intro left right h
    apply inj
    simpa only [agree, points] using h
  · intro idx
    rw [agree]
    exact eq idx

theorem joint_fixed {pts : Points} (hp : GivenPoints pts) (params : Finset ℤ) (level : ℕ) :
    HasDensity (joint pts params level) := by
  choose poly hn hpoly using fun param : params => bounded_bad hp param.val level
  let total := ∏ param : params, poly param
  have nonzero : total ≠ 0 := prod_ne_zero_iff.mpr fun param _ => hn param
  let test := fun input : Input (Slots 1 level) =>
    ∃ param : params, bad (W := model) (packet pts param.val) level input
  have ht : Test (coord (Slots 1 level)) test :=
    .ex fun param => testBad (W := model) (packet pts param.val) level
  let _ : Finite (geom (box (Slots 1 level) total)) := box_finite total nonzero
  apply complement _ (restricted_density ht (box (Slots 1 level) total))
  intro prime
  constructor
  · rintro ⟨_,assignment,_,param,fail⟩ allPass
    exact (bad_iff (W := model) _ _ prime).mp ⟨assignment, fail⟩
      (allPass param.val param.property)
  · intro fail
    unfold joint at fail
    push Not at fail
    obtain ⟨param, mem, fail⟩ := fail
    let pos : params := ⟨param,mem⟩
    obtain ⟨assignment, roots, badPoint⟩ := hpoly pos prime fail
    refine ⟨prime.property, assignment, (box_iff _ _).mpr ?_, pos, badPoint⟩
    intro idx
    unfold total
    rw [map_prod, prod_eq_zero (mem_univ pos) (roots idx)]

theorem joint_limit {pts : Points} (hp : GivenPoints pts) (params : Finset ℤ) :
    ∃ density : ℕ → ℝ, ∃ limit : ℝ,
      (∀ level, Tendsto (ratio (joint pts params level)) atTop (𝓝 (density level))) ∧
      Tendsto density atTop (𝓝 limit) ∧ 0 ≤ limit ∧ limit ≤ 1 := by
  refine limit_of_fixed _ ?_ (joint_fixed hp params)
  intro small large le prime passed param mem
  exact nested (W := model) _ small large le prime (passed param mem)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
