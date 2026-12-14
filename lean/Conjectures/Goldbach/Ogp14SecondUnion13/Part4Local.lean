import Conjectures.Goldbach.Ogp14SecondUnion13.Part4Count
import Conjectures.Goldbach.Ogp14SecondUnion13.Part4Window

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Finset Filter Real
open scoped Classical Topology
noncomputable section

namespace SecondUnion
namespace Small

lemma discriminant : W.Δ = -1829517077483 := by
  norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma curve_elliptic : (Artin.Rational W).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [Artin.Rational, WeierstrassCurve.map_Δ, discriminant]
  norm_num

def passes (P : Fin 6 → E.Point) (T : Finset ℤ) (S : Finset ℕ) (p : ℕ) : Prop :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    ∃ Q : ℤ → Pt p, valid P T p Q ∧ ∀ l ∈ S, ∀ t ∈ T, localGen (Q t) l

def miss (P : Fin 6 → E.Point) (t : ℤ) (l p : ℕ) : Prop :=
  passes P {t} ∅ p ∧ ¬ passes P {t} {l} p

def layers (a b : ℕ) := (Ioc a b).filter Nat.Prime

def cost (P : Fin 6 → E.Point) (t : ℤ) (H : ℝ) (a b X : ℕ) :=
  ∑ l ∈ layers a b, mass H X (miss P t l)

def point (P : Fin 6 → E.Point) (t : ℤ) : Fin 1 → E.Point :=
  fun _ => ∑ i : Fin 6, t ^ i.val • P i

lemma local_iff {G : Type} [AddCommGroup G] (x : G) (l : ℕ) :
    localGen x l ↔ FiniteLevel.onto (fun _ : Fin 1 => x) l := by
  constructor
  · intro h y
    obtain ⟨a,u,hu⟩ := h y
    exact ⟨fun _ => a,u,by simpa using hu⟩
  · intro h y
    obtain ⟨a,u,hu⟩ := h y
    exact ⟨a 0,u,by simpa using hu⟩

lemma passes_iff (P : Fin 6 → E.Point) (T : Finset ℤ) (ht : T.Nonempty)
    (S : Finset ℕ) (p : ℕ) :
    passes P T S p ↔ ∀ t ∈ T, FiniteLevel.pass (W := W) (point P t) 0 p ∧
      ∀ l ∈ S, Cutoff.ok (W := W) (point P t) l p := by
  constructor
  · rintro ⟨hp,Q,⟨hd,hQ⟩,hall⟩ t h
    let : Fact p.Prime := ⟨hp⟩
    refine ⟨⟨hp,hd,fun _ => Q t,fun _ => hQ t h,fun l hl h0 => (hl.pos.not_ge h0).elim⟩,?_⟩
    intro l hl
    have he := ((FiniteLevel.reduces_iff (W := W) _ _).mp (hQ t h)).2
    exact ⟨hp,(local_iff _ _).mp (he ▸ hall l hl t h)⟩
  · intro h
    obtain ⟨t₀,ht₀⟩ := ht
    obtain ⟨hp,hd,_⟩ := (h t₀ ht₀).1
    let : Fact p.Prime := ⟨hp⟩
    refine ⟨hp,fun t => FiniteLevel.canonical (W := W) p (point P t 0),⟨hd,?_⟩,?_⟩
    · intro t ht'
      have hv := ((FiniteLevel.pass_iff (W := W) _ _ _).mp (h t ht').1).2.1 0
      exact (FiniteLevel.reduces_iff (W := W) _ _).mpr ⟨hv,rfl⟩
    · intro l hl t ht'
      obtain ⟨_,ho⟩ := (h t ht').2 l hl
      exact (local_iff _ _).mpr ho

lemma miss_event (P : Fin 6 → E.Point) (t : ℤ) (l : ℕ) :
    miss P t l = Cutoff.event (W := W) (point P t) {l} ∅ := by
  funext p
  apply propext
  simp only [miss, passes_iff P {t} (singleton_nonempty _), Cutoff.event,
    mem_singleton, forall_eq, notMem_empty, false_implies, forall_const, and_true]
  tauto

open SieveBalance in
theorem count_from_density (P : Fin 6 → E.Point) (t : ℤ)
    (hd : ∀ l : ℕ, 3001 < l → l.Prime → ∃ d : ℝ,
      Tendsto (fun X => mass 1 X (miss P t l)) atTop (𝓝 d) ∧
      d ≤ 1 / ((l : ℝ) * (l - 1 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ l ∈ layers 3001 (cutoff X),
      (((primes X).filter (miss P t l)).card : ℝ) ≤
      C * (1 / ((l : ℝ) * (l - 1 : ℝ)) * (X / log X) + l * √X * (log X)^2) := by
  let : (Artin.Rational W).IsElliptic := curve_elliptic
  obtain ⟨C,hC,hcount⟩ := single_error (W' := W) (point P t)
  let K := 2 / log 2 + 2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨max K C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4] with X hX
  have hx : 4 ≤ (X:ℝ) := by exact_mod_cast hX
  have hlog := log_pos (show 1 < (X:ℝ) by linarith)
  intro l hl
  obtain ⟨hm,hp⟩ := mem_filter.mp hl
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hm
  obtain ⟨d,hd',hb⟩ := hd l hlo hp
  obtain ⟨e,he,hr⟩ := hcount l hp
  rw [miss_event] at hd' ⊢
  have eq := tendsto_nhds_unique (window_limit _ he 1 zero_lt_one) hd'
  rw [mul_one] at eq
  have hli : 0 ≤ li X := le_trans (by positivity) (li_bounds hx).1
  have hl1 : 1 < (l:ℝ) := by exact_mod_cast hp.one_lt
  have hpos : 0 < (l:ℝ)-1 := sub_pos.mpr hl1
  have hs := (abs_le.mp (hr X hx (hhi.trans (cutoff_le X hx)))).2
  rw [mul_add]
  refine (sub_le_iff_le_add'.mp hs).trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_right (eq.le.trans hb) hli).trans ?_
    refine (mul_le_mul_of_nonneg_left (li_upper hx)
      (by positivity : 0 ≤ 1 / ((l:ℝ)*((l:ℝ)-1)))).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left K C) (by positivity)
  · exact mul_le_mul_of_nonneg_right (le_max_right K C) (by positivity)

end Small
end SecondUnion
