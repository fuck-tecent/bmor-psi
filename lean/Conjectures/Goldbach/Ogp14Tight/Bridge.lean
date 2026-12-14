import Mathlib
import Conjectures.Goldbach.Ogp14Tight.Special
import Conjectures.Goldbach.Ogp14Tight.Degree
import Conjectures.Goldbach.Ogp14Tight.Fiber
import Conjectures.Goldbach.Ogp14Tight.Fields

open scoped Classical
open Filter Topology Finset FiniteLevel SieveBalance SieveIndex IdealCount Artin
open OAI.NumberTheory.Transcendence Arith Local
open Artin.DivisionAux
noncomputable section
namespace Tight

def orders (G : Type) [AddCommGroup G] (d : ℕ) : ℝ :=
  Nat.card {x : G // addOrderOf x = d}

lemma orders_sum (G : Type) [AddCommGroup G] [Finite G] (s : Finset ℕ) :
    ∑ d ∈ s, orders G d = (Nat.card {x : G // addOrderOf x ∈ s} : ℝ) := by
  let e : {x : G // addOrderOf x ∈ s} ≃ Σ d : s, {x : G // addOrderOf x = d.val} :=
    { toFun := fun x => ⟨⟨addOrderOf x.val,x.property⟩,x.val,rfl⟩
      invFun := fun x => ⟨x.2.val,x.2.property.symm ▸ x.1.property⟩
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨d,hd⟩,x,hx⟩; change addOrderOf x = d at hx; subst d; rfl }
  rw [Nat.card_congr e,Nat.card_sigma,Nat.cast_sum,← sum_coe_sort]
  rfl

variable {r n : ℕ} {W : WeierstrassCurve ℤ} (P : Fin r → (Curve W).Point)
def bad := W.Δ.natAbs.primeFactors ∪ univ.biUnion (fun i =>
    (px (P i)).den.primeFactors ∪ (py (P i)).den.primeFactors)

abbrev quotient (p : ℕ) [Fact p.Prime] := Pt W p ⧸ (comb (reduced P p)).range

def mass (p d : ℕ) : ℝ :=
  if h : p.Prime ∧ p ∉ bad P then
    let : Fact p.Prime := ⟨h.1⟩
    orders (quotient P p) d
  else 0

def index (p : ℕ) : ℕ :=
  if h : p.Prime ∧ p ∉ bad P then
    let : Fact p.Prime := ⟨h.1⟩
    Nat.card (quotient P p)
  else 0

def tors (n p : ℕ) := ∑ d ∈ n.divisors, mass P p d

lemma nonneg (p d : ℕ) : 0 ≤ mass P p d := by
  unfold mass
  split
  · unfold orders; positivity
  · exact le_rfl

lemma tors_eq (hn : 0 < n) (p : ℕ) [hp : Fact p.Prime] (hb : p ∉ bad P) :
    tors P n p = (Nat.card (Tor (quotient P p) n) : ℝ) := by
  have := ptFinite W p
  unfold tors
  simp only [mass,dite_eq_left (And.intro hp.out hb)]
  rw [orders_sum]
  apply congrArg (Nat.cast : ℕ → ℝ)
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
    rw [Nat.mem_divisors,addOrderOf_dvd_iff_nsmul_eq_zero,and_iff_left hn.ne']; rfl)

lemma mass_sum (p : ℕ) :
    ∑ d ∈ Icc 1 (index P p), mass P p d = (index P p : ℝ) := by
  by_cases h : p.Prime ∧ p ∉ bad P
  · let : Fact p.Prime := ⟨h.1⟩
    have := ptFinite W p
    simp only [index,mass,dite_eq_left h]
    rw [orders_sum]
    exact congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr
      (Equiv.subtypeUnivEquiv fun x => mem_Icc.mpr
        ⟨addOrderOf_pos x,Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard x)⟩))
  · simp [index,mass,h]

lemma support (p d : ℕ) (hd : d ∉ Icc 1 (index P p)) : mass P p d = 0 := by
  by_cases h : p.Prime ∧ p ∉ bad P
  · let : Fact p.Prime := ⟨h.1⟩
    have := ptFinite W p
    rw [index,dite_eq_left h] at hd
    simp only [mass,dite_eq_left h,orders]
    have : IsEmpty {x : quotient P p // addOrderOf x = d} :=
      ⟨fun x => hd (x.property ▸ mem_Icc.mpr ⟨addOrderOf_pos x.val,
        Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard x.val)⟩)⟩
    simp
  · simp [mass,h]

lemma index_le (p : ℕ) : index P p ≤ 3*p := by
  unfold index
  split
  · rename_i h
    let : Fact p.Prime := ⟨h.1⟩
    have := ptFinite W p
    exact (Nat.card_le_card_of_surjective _ (QuotientAddGroup.mk'_surjective
      (comb (reduced P p)).range)).trans (Tail.points_card W p)
  · omega

variable [(Rational W).IsElliptic]

-- The exceptional set is the same one used for the Artin reduction.
lemma clean (p : Nat.Primes) (hp : p.val ∉ bad P) :
    (red W p.val).Δ ≠ 0 ∧ (∀ i, valid p.val (P i)) ∧
    ∃ R : Reduction W p.val, ∀ i, specialize R (Prime.PIT.Cyclic.emb p) (pts P i) =
      incl W p.val (reduced P p.val i) := by
  have hd : (red W p.val).Δ ≠ 0 := by
    change (W.map (Int.castRingHom (ZMod p.val))).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    change (W.Δ : ZMod p.val) ≠ 0
    rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have he := (Rational W).isUnit_Δ.ne_zero
    rw [Rational,WeierstrassCurve.map_Δ] at he
    have hn : W.Δ ≠ 0 := fun e => he (by rw [e,map_zero])
    exact hp (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
      ⟨p.property,by simpa using Int.natAbs_dvd_natAbs.mpr h,by simpa using hn⟩))
  obtain ⟨R⟩ := red_exists hd
  have h (i : Fin r) : valid p.val (P i) ∧
      specialize R (Prime.PIT.Cyclic.emb p) (liftQ W (P i)) =
        incl W p.val (canonical p.val (P i)) := by
    have hi : p.val ∉ (px (P i)).den.primeFactors ∪ (py (P i)).den.primeFactors :=
      fun h => hp (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩))
    apply rational
    · exact fun hx => hi (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨p.property,hx,Rat.den_ne_zero _⟩))
    · exact fun hy => hi (Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨p.property,hy,Rat.den_ne_zero _⟩))
  exact ⟨hd,fun i => (h i).1,R,fun i => (h i).2⟩

variable [NeZero n]
lemma trace_eq (p : Nat.Primes) (hb : p.val ∉ bad P) (hl : ¬ p.val ∣ n) :
    (n:ℝ)^r * tors P n p.val = (space P n).fixed (Prime.PIT.Cyclic.F p) := by
  obtain ⟨hd,_,R,hR⟩ := clean P p hb
  have := ptFinite W p.val
  rw [tors_eq P (NeZero.pos n) p.val hb,Space.fixed,compare P R hd hl hR,
    fiber_card,Nat.cast_mul,Nat.cast_pow]

lemma space_size : (space P n).size = (n:ℝ)^r * (n:ℝ)^2 := by
  change (Nat.card (Y P n):ℝ) = _
  rw [sizeY,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]

lemma tors_le (p : ℕ) (hp : p.Prime) : |tors P n p| ≤ 3*(n:ℝ)^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have := ptFinite W p
  have hn := NeZero.pos n
  rw [abs_of_nonneg (show 0 ≤ tors P n p from sum_nonneg fun i _ => nonneg P p i)]
  by_cases hb : p ∈ bad P
  · simp [tors,mass,hb]
  by_cases hl : p ∣ n
  · rw [tors_eq P hn p hb]
    have hi := index_le P p
    rw [index,dite_eq_left (And.intro hp hb)] at hi
    have h := Nat.card_le_card_of_injective (fun x : Tor (quotient P p) n => x.val)
      Subtype.val_injective
    exact_mod_cast h.trans (hi.trans (Nat.mul_le_mul_left 3
      ((Nat.le_of_dvd hn hl).trans (Nat.le_self_pow two_ne_zero _))))
  · have h : (space P n).fixed (Prime.PIT.Cyclic.F ⟨p,hp⟩) ≤ (space P n).size :=
      Nat.cast_le.mpr (Nat.card_le_card_of_injective _ Subtype.val_injective)
    rw [← trace_eq P ⟨p,hp⟩ hb hl,space_size] at h
    have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
    exact (le_of_mul_le_mul_left h (pow_pos hpos _)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))

lemma mass_le (p : ℕ) (hp : p.Prime) (hn : 0 < n) :
    mass P p n ≤ 3*(n:ℝ)^2 := by
  exact (single_le_sum (f := mass P p) (fun i _ => nonneg P p i)
    (Nat.mem_divisors.mpr ⟨dvd_refl n,hn.ne'⟩)).trans
    ((le_abs_self _).trans (tors_le P p hp))
