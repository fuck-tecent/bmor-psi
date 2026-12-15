import Conjectures.Goldbach.Anon16Fermat7p11.Part13HeightBound
import Conjectures.Goldbach.Anon16Fermat7p11.Part13HeightCompare

noncomputable section
namespace F711.HeightData
open Polynomial Height Valuative

namespace Pair
variable {p : K[X]} (a : Pair p)

abbrev Idx := Fin 7 ⊕ (Fin 5 → Fin 11 ⊕ Fin 5)

def index : Idx → Fin 7 ⊕ a.MinorIndex :=
  Sum.map id (fun s => s ∘ Fin.castLE a.small)

theorem index_surj : Function.Surjective a.index := by
  rintro (i|s)
  · exact ⟨.inl i,rfl⟩
  let f := Fin.castLE a.small
  have hi : Function.Injective f := Fin.castLE_injective _
  exact ⟨.inr (Function.extend f s (fun _ => .inl 0)),
    congrArg Sum.inr (funext fun i => hi.extend_apply s _ i)⟩

def minors : Idx → K := a.tuple ∘ a.index

theorem minors_height : logHeight a.minors = logHeight a.tuple := by
  apply le_antisymm (logHeight_comp_le _ _)
  obtain ⟨g,hg⟩ := Function.surjective_iff_hasRightInverse.mp a.index_surj
  have eq : a.tuple = a.minors ∘ g := funext fun i => (congrArg a.tuple (hg i)).symm
  exact le_trans (le_of_eq (congrArg logHeight eq)) (logHeight_comp_le g a.minors)

def powers : Fin 7 → K := coeffs a.u ^ (16 - a.u.natDegree)

theorem powers_height : logHeight a.powers =
    (16 - (a.u.natDegree : ℝ)) * logHeight (coeffs a.u) := by
  rw [powers,logHeight_pow,Nat.cast_sub (by have := a.small; omega),Nat.cast_ofNat]

theorem minors_ne : a.minors ≠ 0 := by
  intro h
  have he := congrFun h (.inl 0)
  change coeffs a.u 0 ^ (11 - a.u.natDegree) = (0:K) at he
  simp [coeffs] at he

theorem powers_ne : a.powers ≠ 0 := by
  intro h
  have he := congrFun h 0
  change coeffs a.u 0 ^ (16 - a.u.natDegree) = (0:K) at he
  simp [coeffs] at he

end Pair

/-- A parallelogram of reduced divisors cut out by two principal sections. -/
structure Frame (p : K[X]) where
  a : Pair p
  b : Pair p
  c : Pair p
  d : Pair p
  s : Coord p
  t : Coord p
  sum : Pair.Section a b c.bar s
  diff : Pair.Section b a.bar d.bar t

namespace Frame
variable {p : K[X]} (w : Frame p)

def join {ι κ : Type} (x : ι → K) (y : κ → K) (i : ι × κ) := x i.1 * y i.2

theorem join_ne {ι κ : Type} {x : ι → K} {y : κ → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    join x y ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  exact fun h => mul_ne_zero hi hj (congrFun h (i,j))

theorem power_ne {ι : Type} {x : ι → K} (hx : x ≠ 0) (n : ℕ) : x ^ n ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact fun h => pow_ne_zero n hi (congrFun h i)

abbrev Ix := (Pair.Idx × Pair.Idx) × (Fin 7 × Fin 7)

def lhs : Ix → K :=
  join (join (w.a.minors ^ 4) (w.b.minors ^ 4)) (join w.c.powers w.d.powers)

def rhs : Ix → K :=
  join (join (w.c.minors ^ 2) (w.d.minors ^ 2)) (join (w.a.powers ^ 2) (w.b.powers ^ 2))

theorem join_height {ι κ : Type} [Finite ι] [Finite κ]
    {x : ι → K} {y : κ → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    logHeight (join x y) = logHeight x + logHeight y :=
  logHeight_fun_mul_eq hx hy

theorem defect :
    logHeight w.lhs - logHeight w.rhs =
      2 * w.a.weight + 2 * w.b.weight - w.c.weight - w.d.weight := by
  unfold lhs rhs
  rw [join_height (join_ne (power_ne w.a.minors_ne 4) (power_ne w.b.minors_ne 4))
       (join_ne w.c.powers_ne w.d.powers_ne),
    join_height (join_ne (power_ne w.c.minors_ne 2) (power_ne w.d.minors_ne 2))
       (join_ne (power_ne w.a.powers_ne 2) (power_ne w.b.powers_ne 2)),
    join_height (power_ne w.a.minors_ne 4) (power_ne w.b.minors_ne 4),
    join_height w.c.powers_ne w.d.powers_ne,
    join_height (power_ne w.c.minors_ne 2) (power_ne w.d.minors_ne 2),
    join_height (power_ne w.a.powers_ne 2) (power_ne w.b.powers_ne 2)]
  simp only [logHeight_pow,Pair.minors_height,Pair.powers_height,Pair.weight]
  push_cast
  ring

end Frame

def LocalComparison (p : K[X]) : Prop :=
  Dominates (Frame.lhs (p := p)) Frame.rhs

theorem minor_bound_of_local {p : K[X]} (h : LocalComparison p) : MinorBound p := by
  obtain ⟨B,hB⟩ := height_le h
  intro d
  refine ⟨B + d.weight,fun a b c s t hs ht => ?_⟩
  let w : Frame p := ⟨a,b,c,d,s,t,hs,ht⟩
  have he := sub_le_iff_le_add'.mpr (hB w)
  rw [Frame.defect] at he
  change 2 * a.weight + 2 * b.weight - c.weight - d.weight ≤ B at he
  linarith

theorem models_of_local (hc : LocalComparison c3) (h0 : LocalComparison d0)
    (h4 : LocalComparison d4) :
    Nonempty (Model c3) ∧ Nonempty (Model d0) ∧ Nonempty (Model d4) :=
  models_of_minor_bounds (minor_bound_of_local hc) (minor_bound_of_local h0)
    (minor_bound_of_local h4)

end F711.HeightData
end
