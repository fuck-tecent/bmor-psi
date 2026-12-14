import Mathlib
import Conjectures.Goldbach.Ogp14SieveLimit
import Conjectures.Erdos.EllipticArtinExplicit13PointDensity
import Conjectures.Erdos.EllipticArtinRank6IntersectionBound

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

-- Adapted from local first-union13 scratch 2486, Local, Window and Reduction.
open Finset Filter Real Artin188
open scoped Classical
noncomputable section
namespace SecondUnion

def residueCount (T : Finset ℤ) (s : ℕ) := (T.image fun a : ℤ => (a : ZMod s)).card
def model (T : Finset ℤ) : ℚ :=
  (∏ s ∈ (Icc 2 3001).filter Nat.Prime, q s (residueCount T s)) - 13/3001

lemma model_gt (T : Finset ℤ) (hT : T.card = 13)
    (h6 : ∀ a ∈ T, ∀ b ∈ T, a ≡ b [ZMOD 6]) :
    (2661848 : ℚ)/10^7 < model T := by
  apply lt_of_lt_of_le numerical
  refine sub_le_sub ?_ le_rfl
  apply Finset.prod_le_prod₀
  · intro s hs
    have hp := (mem_filter.mp hs).2
    exact (monotoneQ s 0 _ hp (Nat.zero_le _) (by split <;> first | exact hp.one_lt.le | exact min_le_right _ _)).1
  intro s hs
  have hp := (mem_filter.mp hs).2
  have : Fact s.Prime := ⟨hp⟩
  have hbound : residueCount T s ≤ if s ≤ 3 then 1 else min 13 s := by
    unfold residueCount
    split
    · rename_i h
      have h2 := hp.two_le
      have hd : (s : ℤ) ∣ 6 := by
        rcases (show s = 2 ∨ s = 3 by omega) with rfl | rfl <;> decide
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      exact (ZMod.intCast_eq_intCast_iff x y s).2 ((h6 x hx y hy).of_dvd hd)
    · exact le_min (card_image_le.trans_eq hT) ((card_le_univ _).trans_eq (ZMod.card s))
  exact (monotoneQ s _ _ hp hbound (by split <;> first | exact hp.one_lt.le | exact min_le_right _ _)).2.1

variable {G : Type} [AddCommGroup G]
def localGen (Q : G) (l : ℕ) : Prop := ∀ z : G, ∃ (a : ℤ) (u : G), a • Q + l • u = z

lemma gen_of_local [Finite G] (Q : G)
    (h : ∀ l ∈ (Nat.card G).primeFactors, localGen Q l) : ∀ z : G, ∃ a : ℤ, a • Q = z := by
  have step : ∀ n : ℕ, n ≠ 0 → n ∣ Nat.card G → localGen Q n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hd z
      by_cases hn1 : n = 1
      · exact ⟨0, z, by simp [hn1]⟩
      obtain ⟨l,hl,hl'⟩ := Nat.exists_prime_and_dvd hn1
      obtain ⟨a,u,hu⟩ := h l (Nat.mem_primeFactors.mpr ⟨hl,hl'.trans hd,Nat.card_pos.ne'⟩) z
      obtain ⟨m,rfl⟩ := hl'
      have hm : m ≠ 0 := right_ne_zero_of_mul hn
      obtain ⟨b,v,hb⟩ := ih m (by nlinarith [hl.two_le, Nat.pos_of_ne_zero hm]) hm
        ((dvd_mul_left m l).trans hd) u
      refine ⟨a + (l : ℤ) * b, v, ?_⟩
      rw [add_smul, mul_smul, natCast_zsmul, mul_smul, add_assoc, ← smul_add, hb, hu]
  intro z
  obtain ⟨a,u,ha⟩ := step _ Nat.card_pos.ne' dvd_rfl z
  let := Fintype.ofFinite G
  exact ⟨a, by simpa [Nat.card_eq_fintype_card, card_nsmul_eq_zero] using ha⟩

def losses (T : Finset ℤ) (Q : ℤ → G) (l : ℕ) :=
  T.filter (fun t => ¬ localGen (Q t) l)

def large (G : Type) (z : ℕ) := (Nat.card G).primeFactors.filter (z < ·)

def safe (T : Finset ℤ) (Q : ℤ → G) (z : ℕ) : Prop :=
  (large G z).card ≤ 3 ∧
  (∀ l ∈ large G z, (losses T Q l).card ≤ 5) ∧
  ∀ i ∈ large G z, ∀ j ∈ large G z, i ≠ j →
    (losses T Q i).card + (losses T Q j).card ≤ 8

lemma survivor [Finite G] (T : Finset ℤ) (hT : T.card = 13)
    (Q : ℤ → G) (z : ℕ) (hs : ∀ l : ℕ, l.Prime → l ≤ z → ∀ t ∈ T, localGen (Q t) l)
    (hl : safe T Q z) : ∃ t ∈ T, ∀ x : G, ∃ a : ℤ, a • Q t = x := by
  obtain ⟨h3,h5,h8⟩ := hl
  have hex : ∃ t ∈ T, t ∉ (large G z).biUnion (losses T Q) := by
    by_cases h : (large G z).card = 3
    · obtain ⟨i,j,k,hij,hik,hjk,e⟩ := card_eq_three.mp h
      have hi : i ∈ large G z := by simp [e]
      have hj : j ∈ large G z := by simp [e]
      have hk : k ∈ large G z := by simp [e]
      obtain ⟨t,ht,ht'⟩ :=
        Conjectures.Erdos.EllipticArtinRank6IntersectionBound.2.2.1.2 ℤ T
          (losses T Q i) (losses T Q j) (losses T Q k) (by omega)
          (filter_subset _ _) (filter_subset _ _) (filter_subset _ _)
          (h8 i hi j hj hij) (h8 i hi k hk hik) (h8 j hj k hk hjk)
      exact ⟨t,ht,by simpa [e, or_assoc] using ht'⟩
    by_contra! hbad
    have hb := (Finset.card_le_card (show T ⊆ (large G z).biUnion (losses T Q) from hbad)).trans
      ((card_biUnion_le).trans (sum_le_card_nsmul _ _ 5 h5))
    rw [smul_eq_mul] at hb
    omega
  obtain ⟨t,ht,ht'⟩ := hex
  refine ⟨t,ht,gen_of_local (Q t) ?_⟩
  intro l hl
  by_cases he : l ≤ z
  · exact hs l (Nat.mem_primeFactors.mp hl).1 he t ht
  by_contra h
  exact ht' (mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨hl,lt_of_not_ge he⟩,mem_filter.mpr ⟨ht,h⟩⟩)

end SecondUnion
end


open Finset Filter Real
open scoped Classical
noncomputable section
namespace SecondUnion

def primes (X : ℕ) := (Icc 2 X).filter Nat.Prime
def window (H : ℝ) (X : ℕ) := (primes X).filter fun p : ℕ => (X : ℝ) / exp H < p
def w (p : ℕ) := log p / p
def mass (H : ℝ) (X : ℕ) (f : ℕ → Prop) := ∑ p ∈ (window H X).filter f, w p

lemma wpos {X p : ℕ} {H : ℝ} (h : p ∈ window H X) : 0 ≤ w p := by
  have hp := (mem_filter.mp (mem_filter.mp h).1).2
  exact div_nonneg (log_nonneg (by exact_mod_cast hp.one_lt.le)) (by positivity)

lemma weight_count (H : ℝ) (X : ℕ) (hX : 2 ≤ X) (g : ℕ → Prop) :
    mass H X g ≤ ((primes X).filter g).card * (exp H * log X / X) := by
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  have hlog := log_pos hx
  have hw (p) (hp : p ∈ (window H X).filter g) : w p ≤ exp H * log X / X := by
    obtain ⟨hmem, _⟩ := mem_filter.mp hp
    obtain ⟨hpr,hp'⟩ := mem_filter.mp hmem
    have hlo : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hpr).2.pos
    have hhi : (p : ℝ) ≤ X := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hpr).1).2
    apply (div_le_div_iff₀ hlo hx0).mpr
    calc
      _ ≤ log X * (X : ℝ) := mul_le_mul_of_nonneg_right (log_le_log hlo hhi) hx0.le
      _ ≤ log X * ((p : ℝ) * exp H) :=
        mul_le_mul_of_nonneg_left ((div_lt_iff₀ (exp_pos H)).mp hp').le hlog.le
      _ = _ := by ring
  have h := sum_le_card_nsmul _ _ _ hw
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter g (filter_subset _ _)))) (by positivity))

lemma subtract_mass (H : ℝ) (X : ℕ) (f b g : ℕ → Prop) (imp : ∀ p, f p → ¬ b p → g p) :
    mass H X f ≤ mass H X b + mass H X g := by
  unfold mass
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have := wpos hp
  specialize imp p
  split_ifs <;> first | linarith | tauto

lemma primes_card (X : ℕ) : (primes X).card = X.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  simp only [primes, mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩⟩

lemma positive_density (g : ℕ → Prop) (H : ℝ) (hH : 0 < H)
    (hm : ∀ᶠ X : ℕ in atTop, H / 1000 ≤ mass H X g) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      c * (primes X).card ≤ (((primes X).filter g).card : ℝ) := by
  have hL : 0 < log 4 + 1 := by positivity
  refine ⟨H / 1000 / ((log 4 + 1) * exp H), by positivity, eventually_atTop.1 ?_⟩
  have hπ := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hm,hπ,eventually_ge_atTop 2] with X hm hπ hX
  rw [Nat.floor_natCast] at hπ
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  have hlog := log_pos hx
  rw [primes_card]
  calc
    _ ≤ H / 1000 / ((log 4 + 1) * exp H) * ((log 4 + 1) * X / log X) :=
      mul_le_mul_of_nonneg_left hπ (by positivity)
    _ ≤ (((primes X).filter g).card * (exp H * log X / X)) /
        ((log 4 + 1) * exp H) * ((log 4 + 1) * X / log X) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (hm.trans (weight_count H X hX g)) (by positivity)) (by positivity)
    _ = _ := by field_simp
end SecondUnion
end


open Finset Real Filter WeierstrassCurve Affine
open scoped Classical
noncomputable section
namespace SecondUnion

def W : WeierstrassCurve ℤ := ⟨0,0,1,-1387,68046⟩
abbrev E := (W.map (Int.castRingHom ℚ)).toAffine
abbrev red (p : ℕ) := (W.map (Int.castRingHom (ZMod p))).toAffine
abbrev Pt (p : ℕ) := (red p).Point
def xy : Fin 6 → ℚ × ℚ := ![(-49, 135),(-47, 171),(-44, 209),(-16, 293),(13, 228),(21, 219)]
def coords (P : Fin 6 → E.Point) :=
  ∀ i, ∃ h : E.Nonsingular (xy i).1 (xy i).2, P i = Point.some _ _ h

-- Reduction predicate and finite parametrization adapted from Ogp14SieveLimit.Base.
def reduces (P : E.Point) {p : ℕ} [Fact p.Prime] (Q : Pt p) : Prop :=
  (P = 0 ∧ Q = 0) ∨ ∃ (x y : ℚ) (h : E.Nonsingular x y),
    P = Point.some x y h ∧
    ((p ∣ x.den ∧ Q = 0) ∨ (¬ p ∣ x.den ∧ ¬ p ∣ y.den ∧
      ∃ h' : (red p).Nonsingular (x : ZMod p) (y : ZMod p), Q = Point.some _ _ h'))

lemma ptFinite (p : ℕ) [Fact p.Prime] : Finite (Pt p) := by
  let f (v : Fin 3 → ZMod p) : Pt p :=
    if v 0 = 0 then 0 else if h : (red p).Nonsingular (v 1) (v 2)
    then .some _ _ h else 0
  apply Finite.of_surjective f
  rintro (_ | ⟨x,y,h⟩)
  · exact ⟨fun _ => 0, by simp [f, Point.zero_def]⟩
  · exact ⟨![1,x,y], by simp [f,h]⟩

def cutoff (X : ℕ) := ⌊(X : ℝ) ^ ((1:ℝ)/4) / (log X)^2⌋₊

def valid (P : Fin 6 → E.Point) (T : Finset ℤ) (p : ℕ) [Fact p.Prime] (Q : ℤ → Pt p) :=
  (red p).Δ ≠ 0 ∧ ∀ t ∈ T, reduces (∑ i : Fin 6, t^i.val • P i) (Q t)

def sift (P : Fin 6 → E.Point) (T : Finset ℤ) (X p : ℕ) : Prop :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    ∃ Q : ℤ → Pt p, valid P T p Q ∧
      ∀ l : ℕ, l.Prime → l ≤ cutoff X → ∀ t ∈ T, localGen (Q t) l

def exceptional (P : Fin 6 → E.Point) (T : Finset ℤ) (X p : ℕ) : Prop :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    ∃ Q : ℤ → Pt p, valid P T p Q ∧ ¬ safe T Q (cutoff X)


def Independent (P : Fin 6 → E.Point) : Prop :=
  ∀ a : Fin 6 → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0

def Saturated (P : Fin 6 → E.Point) : Prop :=
  ∀ l : ℕ, l.Prime → ∀ a : Fin 6 → ℤ, ∀ Q : E.Point,
    (∑ i, a i • P i) = l • Q → ∀ i, (l : ℤ) ∣ a i

def fails (P : Fin 6 → E.Point) (p l : ℕ) : Prop :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    (red p).Δ ≠ 0 ∧ ∃ Q : Fin 6 → Pt p, (∀ i, reduces (P i) (Q i)) ∧
      ¬ FiniteLevel.onto Q l

def whole (P : Fin 6 → E.Point) (X p : ℕ) : Prop :=
  ∃ l : ℕ, l.Prime ∧ cutoff X < l ∧ fails P p l

end SecondUnion
end
