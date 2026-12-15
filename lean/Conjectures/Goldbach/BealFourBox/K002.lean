import Mathlib
import Conjectures.Goldbach.BealFourBox.K000
import Conjectures.Goldbach.BealFourBox.K001

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Klein.Theory
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Klein
def delta : ℝ := Real.sqrt 108
def Mat.vol (X : Mat ℝ) : ℝ := X.det / delta
namespace Phys
section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]
def K (v : Vec R) :=
  v.x^3 * v.y + v.y^3 * v.z + v.z^3 * v.x
def h (v : Vec R) :=
  5*v.x^2*v.y^2*v.z^2 - (v.x^5*v.z + v.y^5*v.x + v.z^5*v.y)
def G (v : Vec R) : Vec R :=
  let f := fun x y z => 10*x*y^2*z^2 - (5*x^4*z + y^5)
  ⟨f v.x v.y v.z, f v.y v.z v.x, f v.z v.x v.y⟩
def C (v : Vec R) : Mat R :=
  .ofSymm (2*v.x*v.y) (v.x^2) (v.z^2) (2*v.y*v.z) (v.y^2) (2*v.z*v.x)
def D (v : Vec R) := (C v).mulVec v
def T (v : Vec R) := (G v).dot ((C v).adj.mulVec (G v))
end
def q (v : Vec ℝ) := -(K v) / 3
def t (v : Vec ℝ) := T v / 12
def k (v : Vec ℝ) := ((C v).adj.mulVec (G v)).scale (1/2)
def w (v : Vec ℝ) := ((D v).cross (G v)).scale (-delta/36)
def l (v : Vec ℝ) := ((C (D v)).mulVec (G v)).scale (1/2)
def j (v : Vec ℝ) := Mat.vol ⟨v, k v, l v⟩
def invs (v : Vec ℝ) : InvData ℝ := ⟨q v, h v, t v, j v⟩
def tensor : Form ℝ :=
  ⟨0,-1/6,0,0,0,0,0,0,0,-1/6,0,-1/6,0,0,0⟩
def mainBasis (v : Vec ℝ) (r s : ℝ) : Mat ℝ :=
  ⟨v, k v, (w v).scale r + (l v).scale s⟩
def sideBasis (v : Vec ℝ) : Mat ℝ := ⟨v, w v, l v⟩
end Phys
open Phys
def Model (X : Mat ℝ) (g : ℝ) (A : Form ℝ) : Prop :=
  (tensor.pull X).scale g = A
def IsZ (x : ℝ) : Prop := ∃ z : ℤ, x = z
def InL (L : Mat ℝ) (v : Vec ℝ) : Prop :=
  ∃ u : Vec ℤ, L.mulVec u.cast = v
def InQ (L : Mat ℝ) (v : Vec ℝ) : Prop :=
  ∃ n : ℤ, n ≠ 0 ∧ InL L (v.scale n)
def Mat.Cols (X : Mat ℝ) (p : Vec ℝ → Prop) : Prop :=
  p X.a ∧ p X.b ∧ p X.c
class PhysicalTheory : Prop where
  syzygy (v : Vec ℝ) :
    (j v)^2 = InvData.rhs (q v) (h v) (t v)
  hom (s : ℝ) (v : Vec ℝ) :
    invs (v.scale s) = ⟨s^4 * q v, s^6 * h v, s^14 * t v, s^21 * j v⟩
  upper (v : Vec ℝ) :
    |q v| ≤ 0.114 * v.sq^2 ∧ |h v| ≤ 0.27 * v.sq^3 ∧
      -(0.10 * v.sq^7) ≤ t v ∧ t v ≤ 0.06 * v.sq^7
  lower (v : Vec ℝ) :
    v.sq^2 ≤ 18 * |q v| ∨ v.sq^3 ≤ 10 * |h v| ∨ v.sq^7 ≤ 100 * |t v|
  mainVol (v : Vec ℝ) (r s : ℝ) :
    (mainBasis v r s).vol = r * (invs v).m + s * j v
  sideVol (v : Vec ℝ) :
    (sideBasis v).vol = (invs v).n
  mainModel (v : Vec ℝ) (r s : ℝ) :
    Model (mainBasis v r s) 1 ((invs v).mainForm r s)
  sideModel (v : Vec ℝ) :
    Model (sideBasis v) 1 (invs v).sideForm
  eval {X : Mat ℝ} {g} {A} (vol : X.vol ≠ 0) (m : Model X g A) (u : Vec ℝ) :
    A.q u = g * q (X.mulVec u) ∧
    A.h u = g^3 * X.vol^2 * h (X.mulVec u) ∧
    A.t9 u = 9 * g^8 * X.vol^6 * t (X.mulVec u)
  changeModel {X Y P : Mat ℝ} {r g : ℝ} {A B}
      (nr : r ≠ 0) (rel : X * P = Y.scale r)
      (m : Model X 1 A) (coeffs : (A.pull P).scale g = B.scale (r^4)) :
    Model Y g B
  frameQ {L : Mat ℝ} {A : Form ℤ} {v}
      (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v) :
    InQ L (k v) ∧ InQ L (w v) ∧ InQ L (l v)
  integral_j {L : Mat ℝ} {A : Form ℤ} {v}
      (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v)
      (hq : IsZ (q v)) (hh : IsZ (h v)) (ht : IsZ (t v)) :
    IsZ (j v)
def Lifted (s : Solution) (v : Vec ℝ) : Prop :=
  invs v = ⟨0, s.z, s.v, (s.u:ℝ)^2⟩ ∧ v.sq ≤ 78^2
def Test (v : Vec ℝ) : Prop := IsZ (K v) ∧ IsZ (h v) ∧ IsZ (T v)
structure Ready (L : Mat ℝ) : Prop where
  vol : L.vol = 1
  test : ∀ v, InL L v → Test v
def Gamma (L : Mat ℝ) (v : Vec ℝ) : Prop :=
  InQ L v ∧ Test v
def Blocked (X : Mat ℝ) (p : ℕ) : Prop :=
  ∀ a b c : ℕ, a < p → b < p → c < p →
    Test ((X.mulVec ⟨a, b, c⟩).scale (p:ℝ)⁻¹) →
    a = 0 ∧ b = 0 ∧ c = 0
class GeometryTheory : Prop where
  lift (s : Solution) : ∃ v, Lifted s v
  short (L : Mat ℝ) (vol : L.vol = 1) :
    ∃ U : Mat ℤ, U.det = 1 ∧
      (L.mulVec U.a.cast).sq ≤ 7.72 ∧
      (1 ≤ |q (L.mulVec U.a.cast)| → (L.mulVec U.b.cast).sq ≤ 7.72)
  good {L : Mat ℝ} {v} {p : ℕ}
      (pp : p.Prime) (p5 : 5 ≤ p) (p7 : p ≠ 7)
      (ready : Ready L) (rat : InQ L v)
      (test : IsZ (K v / p) ∧ IsZ (h v / p) ∧ IsZ (T v / p)) :
    Test (v.scale (p:ℝ)⁻¹)
  obstruction {L X : Mat ℝ} {p : ℕ} {n d : ℤ}
      (ready : Ready L) (basis : X.Cols (Gamma L))
      (pp : p.Prime) (block : Blocked X p)
      (vol : X.vol * d = n) (n0 : n ≠ 0) (pn : (p:ℤ) ∣ n) (pd : ¬(p:ℤ) ∣ d) :
    False
  coords {L X : Mat ℝ} {d : ℤ}
      (ready : Ready L) (basis : X.Cols (Gamma L))
      (vol : X.vol * d = 1) (b2 : Blocked X 2) (b3 : Blocked X 3) :
    ∃ u : Vec ℤ, X.mulVec u.cast = L.a ∧ (u.content : ℤ) ∣ d
def CandidateGoal : Prop :=
  ∀ s : Solution,
  ∃ (L : Mat ℝ) (A : Form ℤ) (v : Vec ℝ) (a : InvData ℤ),
    Ready L ∧ Lifted s L.a ∧ Model L 1 A.cast ∧
    InL L v ∧ a ∈ candidates ∧ invs v = a.cast
end OAI.NumberTheory.Beal.Klein
end
end
end

-- OAI.NumberTheory.Beal.Klein.PhysicalPackPositive
section
noncomputable section
namespace OAI.NumberTheory.Beal.Klein.Pack
open Multiset
private def digit (B x k : ℕ) := x / B ^ k % B
private lemma digit_sum {B : ℕ} (k : ℕ) (s : Multiset ℕ) (hb : s.card < B) :
    digit B ((s.map (B ^ ·)).sum) k = s.count k := by
  have split (t : Multiset ℕ) : ∃ n u, t = replicate n 0 + map Nat.succ u := by
    induction t using Multiset.induction with
    | empty => exact ⟨0, 0, by simp⟩
    | cons i _ ih =>
      obtain ⟨n,u,rfl⟩ := ih
      cases i with
      | zero => exact ⟨n+1,u,by simp [replicate_succ]⟩
      | succ i => exact ⟨n,i ::ₘ u,by simp⟩
  unfold digit
  induction k generalizing s <;> obtain ⟨n,u,rfl⟩ := split s <;>
    simp only [card_add, card_replicate, card_map, map_add, map_replicate, pow_zero, map_map,
      Function.comp_def, pow_succ', sum_add, sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_one,
      sum_map_mul_left, count_add] at *
  case zero =>
    simp [Nat.mod_eq_of_lt (show n < B by omega)]
  case succ k ih =>
    rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (show n < B by omega),
      zero_add, ih u (by omega), count_map_eq_count' _ _ Nat.succ_injective]
    simp [mem_replicate]
private lemma digit_below {B x k : ℕ} (h : x < B ^ k) : digit B x k = 0 := by
  simp [digit, Nat.div_eq_of_lt h]
private lemma digit_region {B x k l u : ℕ} (hB : 0 < B)
    (hl : x % (B ^ l) = 0) (hu : x < B ^ u) (h : digit B x k ≠ 0) :
    l ≤ k ∧ k < u := by
  constructor
  · by_contra! hkl
    apply h
    have : x % (B ^ (k+1)) = 0 :=
      Nat.mod_eq_zero_of_dvd ((pow_dvd_pow B hkl).trans (Nat.dvd_of_mod_eq_zero hl))
    unfold digit
    rw [← Nat.mod_mul_right_div_self, ← pow_succ, this, Nat.zero_div]
  · by_contra! hku
    exact h (digit_below (hu.trans_le (Nat.pow_le_pow_right hB hku)))
section
def digitLE (B : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun x y => x ≤ y && y < B) (fun n recFn x y =>
    x == y || x == 0 ||
    let D := B ^ (2 ^ n)
    recFn (x % D) (y % D) && recFn (x / D) (y / D))
end
private lemma digitLE_ok {B n x y : ℕ}
    (h : digitLE B n x y = true) (k : ℕ) : digit B x k ≤ digit B y k := by
  unfold digitLE at h
  induction n generalizing x y k with
  | zero =>
    simp at h
    obtain ⟨hxy,hy⟩ := h
    cases k with
    | zero => simpa [digit, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (hxy.trans_lt hy)] using hxy
    | succ k =>
      have hx : x < B ^ k.succ :=
        (hxy.trans_lt hy).trans_le (Nat.le_self_pow (by omega) _)
      rw [digit_below hx]
      exact Nat.zero_le _
  | succ n ih =>
    simp at h
    rcases h with (rfl|rfl)|⟨ha,hb⟩
    · exact le_rfl
    · simp [digit]
    · rcases lt_or_ge k (2 ^ n) with hk|hk
      · have aux (t : ℕ) : digit B (t % B ^ (2 ^ n)) k = digit B t k := by
          unfold digit
          rw [← Nat.mod_mul_right_div_self, ← pow_succ,
            Nat.mod_mod_of_dvd _ (pow_dvd_pow B hk), pow_succ, Nat.mod_mul_right_div_self]
        simpa only [aux] using ih ha k
      · simpa only [digit, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hk]
          using ih hb (k - 2 ^ n)
section
inductive P
| zero
| var (i : ℕ)
| num (k : ℕ)
| add (p q : P)
| mul (p q : P)
def P.eval {R : Type} [CommSemiring R] (f : ℕ → R) : P → R :=
  P.rec 0 f Nat.cast (fun _ _ a b => a + b) (fun _ _ a b => a * b)
def P.val (f : ℕ → ℕ) : P → ℕ :=
  P.rec 0 f id (fun _ _ => Nat.add) (fun _ _ => Nat.mul)
def P.pack (p : P) (B : ℕ) (w : ℕ → ℕ) : ℕ := p.val (fun i => B ^ w i)
end
private theorem P.val_eq (p : P) (f : ℕ → ℕ) : p.val f = p.eval f := by rfl
private abbrev Mono := Multiset ℕ
private def P.terms : P → Multiset Mono
  | .zero => 0
  | .var i => {{i}}
  | .num k => replicate k 0
  | .add p q => p.terms + q.terms
  | .mul p q => p.terms.bind fun m => q.terms.map (m + ·)
private lemma P.expand {R : Type} [CommSemiring R] (p : P) (f : ℕ → R) :
    p.eval f = (p.terms.map (fun m => (m.map f).prod)).sum := by
  unfold eval
  induction p <;> simp [terms, *, map_bind, sum_bind, sum_map_mul_left, sum_map_mul_right]
private lemma P.mass (p : P) : p.val (fun _ => 1) = p.terms.card := by
  simp [val_eq, expand]
private def wt (w : ℕ → ℕ) (m : Mono) := (m.map w).sum
private lemma P.digit_pack {B : ℕ} (p : P) (h : p.terms.card < B) (w : ℕ → ℕ) (k : ℕ) :
    digit B (p.pack B w) k = (p.terms.map (wt w)).count k := by
  have prod (m : Mono) : (m.map (fun i => B ^ w i)).prod = B ^ wt w m := by
    induction m using Multiset.induction <;> simp_all [wt, pow_add]
  rw [← digit_sum (B := B) _ _ (by simpa)]
  simp [pack, val_eq, expand, prod]
section
inductive Step
| place (n : ℕ) (c : ℕ) (taps : List ℕ)
| slot (n : ℕ)
def Step.len : Step → ℕ
  | .place .. => 1
  | .slot n => n
def Step.base : Step → ℕ
  | .place n .. | .slot n => n+1
def Step.code (s : Step) (k i : ℕ) : ℕ :=
  match s with
  | .place n .. => if k = i then (if n = 0 then 0 else 1) else 0
  | .slot n => if k ≤ i ∧ i < k+n then i-k+1 else 0
def encoding : List Step → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | s :: ss, k, i => s.code k i + s.base * encoding ss (k+s.len) i
structure Band where
  w : ℕ → ℕ
  width : ℕ
  floating : Bool
def Band.lower (b : Band) (ℓ : ℕ) := if b.floating then ℓ else 0
def Band.guess (b : Band) (p : P) (B : ℕ) :=
  (p.pack B b.w).log2 / B.log2 + 1 - b.width
def Band.check (p : P) (B : ℕ) (b : Band) : Bool :=
  let x := p.pack B b.w
  let ℓ := b.lower (b.guess p B)
  x % B ^ ℓ == 0 && x < B ^ (ℓ+b.width)
def last (k : ℕ) : Band := ⟨fun i => if k ≤ i then 1 else 0, 1, false⟩
def Step.band (s : Step) (k : ℕ) : Band :=
  match s with
  | .place n c taps =>
    ⟨fun i => (if i < k then taps.getD i 0 else 0) + (if k = i then c else 0), c*(n+1), true⟩
  | .slot n =>
    ⟨fun i => if k ≤ i ∧ i < k+n then 1 else 0, 2, false⟩
def verify (p : P) (B : ℕ) : List Step → ℕ → Bool
  | [], k => (last k).check p B
  | s :: ss, k => (s.band k).check p B && verify p B ss (k+s.len)
end
private def Band.fits (b : Band) (ℓ : ℕ) (m : Mono) : Prop :=
  b.lower ℓ ≤ wt b.w m ∧ wt b.w m < b.lower ℓ + b.width
private theorem Band.ok {b : Band} {p : P} {B : ℕ} (hb : p.terms.card < B)
    (h : b.check p B = true) {m : Mono} (hm : m ∈ p.terms) : b.fits (b.guess p B) m := by
  simp [check] at h
  apply digit_region (by omega) h.1 h.2
  rw [p.digit_pack hb]
  exact count_pos.mpr (mem_map_of_mem _ hm) |>.ne'
private def Agree (k : ℕ) (x y : Mono) : Prop := ∀ i < k, x.count i = y.count i
private lemma wt_if (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) (m : Mono) :
    wt (fun i => if p i then f i else 0) m = wt f (m.filter p) := by
  induction m using Multiset.induction with
  | empty => simp [wt]
  | cons i _ ih =>
    by_cases h : p i <;> simp_all [wt]
private lemma last_tail {ℓ k : ℕ} {x : Mono} (h : (last k).fits ℓ x)
    (i : ℕ) (hi : k ≤ i) : x.count i = 0 := by
  simp only [Band.fits, Band.lower, last, wt_if] at h
  simp [wt] at h
  exact count_eq_zero.mpr fun hx => (h i hx).not_ge hi
private lemma slot_info {ℓ n k : ℕ} {x : Mono} (h : ((Step.slot n).band k).fits ℓ x) :
    let r := wt ((Step.slot n).code k) x
    r ≤ n ∧ ∀ i, k ≤ i → i < k+n → (x.count i = 1 ∧ r = i-k+1 ∨ x.count i = 0 ∧ r ≠ i-k+1) := by
  simp only [Band.fits, Band.lower, Step.band, wt_if] at h
  simp [wt] at h
  unfold Step.code
  simp only [wt_if]
  generalize hs : x.filter (fun i => k ≤ i ∧ i < k+n) = s at *
  have aux (i : ℕ) (h₁ : k ≤ i) (h₂ : i < k+n) : x.count i = s.count i := by
    simp [← hs, h₁, h₂]
  rcases Nat.eq_zero_or_pos s.card with hz|hp
  · obtain rfl := card_eq_zero.mp hz
    simpa [wt] using aux
  · obtain ⟨j,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    have hj : k ≤ j ∧ j < k+n := (mem_filter.mp (show j ∈ _ by rw [hs]; simp)).2
    simp only [wt, map_singleton, sum_singleton]
    refine ⟨by omega, fun i h₁ h₂ => ?_⟩
    rw [aux i h₁ h₂, count_singleton]
    split <;> omega
private lemma place_width {n c ℓ k : ℕ} {taps : List ℕ} {x y : Mono}
    (prev : Agree k x y)
    (hx : ((Step.place n c taps).band k).fits ℓ x)
    (hy : ((Step.place n c taps).band k).fits ℓ y) :
    x.count k ≤ y.count k + n := by
  have add (f g : ℕ → ℕ) (m : Mono) :
      wt (fun i => f i + g i) m = wt f m + wt g m := by simp [wt]
  have same : x.filter (· < k) = y.filter (· < k) := by
    ext i; rw [count_filter,count_filter]
    split
    · exact prev _ ‹_›
    · rfl
  simp only [Step.band, Band.fits, add, wt_if, filter_eq, same] at hx hy
  simp only [wt, map_replicate, sum_replicate, smul_eq_mul] at hx hy
  by_contra! bad
  have := Nat.mul_le_mul_right c (show y.count k + (n+1) ≤ x.count k by omega)
  rw [add_mul, mul_comm (n+1)] at this
  omega
private lemma radix_inj {a b r t n : ℕ}
    (h : a + (n+1)*r = b + (n+1)*t)
    (h₁ : a ≤ b+n) (h₂ : b ≤ a+n) : a = b ∧ r = t := by
  have : r = t := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hrt | hrt <;>
      have := Nat.mul_le_mul_left (n+1) hrt <;>
      rw [Nat.mul_succ] at this <;> omega
  subst r; omega
private lemma Step.recover {s : Step} {ℓ k r t : ℕ} {x y : Mono} (prev : Agree k x y)
    (hx : (s.band k).fits ℓ x) (hy : (s.band k).fits ℓ y)
    (h : wt (s.code k) x + s.base*r = wt (s.code k) y + s.base*t) :
    Agree (k+s.len) x y ∧ r = t := by
  cases s with
  | place n c taps =>
    have wx := place_width prev hx hy
    have wy := place_width (fun i hi => (prev i hi).symm) hy hx
    unfold code at h
    simp only [wt_if, filter_eq] at h
    have hp : x.count k = y.count k ∧ r = t := by
      by_cases hn : n = 0
      · subst n
        simp [wt, base] at h
        omega
      · simp [wt, base, hn] at h
        exact radix_inj h wx wy
    refine ⟨fun i hi => ?_, hp.2⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt|rfl
    · exact prev i lt
    · exact hp.1
  | slot n =>
    obtain ⟨bx, fx⟩ := slot_info hx
    obtain ⟨by', fy⟩ := slot_info hy
    simp only [base] at h
    obtain ⟨hw,hrt⟩ := radix_inj h (by omega) (by omega)
    refine ⟨fun i hi => ?_, hrt⟩
    rcases lt_or_ge i k with lt|ge
    · exact prev i lt
    · specialize fx i ge hi
      specialize fy i ge hi
      omega
private lemma encoding_inj {p : P} {B : ℕ} (hb : p.terms.card < B)
    {ss : List Step} {k : ℕ} (hv : verify p B ss k = true)
    {x y : Mono} (hx : x ∈ p.terms) (hy : y ∈ p.terms) (prev : Agree k x y)
    (h : wt (encoding ss k) x = wt (encoding ss k) y) : x = y := by
  induction ss generalizing k with
  | nil =>
    simp [verify] at hv
    ext i
    rcases lt_or_ge i k with lt|ge
    · exact prev i lt
    · rw [last_tail (Band.ok hb hv hx) i ge, last_tail (Band.ok hb hv hy) i ge]
  | cons s ss ih =>
    simp only [verify, Bool.and_eq_true] at hv
    have form (m : Mono) :
        wt (encoding (s :: ss) k) m = wt (s.code k) m +
          s.base * wt (encoding ss (k+s.len)) m := by
      rw [show encoding (s :: ss) k =
        (fun i => s.code k i + s.base * encoding ss (k+s.len) i)
          from funext fun i => by rw [encoding]]
      simp [wt, sum_map_mul_left]
    rw [form, form] at h
    obtain ⟨prev', h'⟩ := Step.recover prev (Band.ok hb hv.1 hx) (Band.ok hb hv.1 hy) h
    exact ih hv.2 prev' h'
section
structure Plan where
  steps : List Step
  base : ℕ := 2 ^ 32
def P.check (plan : Plan) (mode : Option ℕ) (p q : P) : Bool :=
  let s := P.add p q
  let B := plan.base
  s.val (fun _ => 1) < B && verify s B plan.steps 0 &&
    let x := p.pack B (encoding plan.steps 0)
    let y := q.pack B (encoding plan.steps 0)
    mode.elim (x == y) (fun fuel => digitLE B fuel x y)
end
private lemma check_ok {plan : Plan} {mode : Option ℕ} {p q : P}
    (h : P.check plan mode p q = true) :
    p.terms ≤ q.terms ∧ (mode = none → p.terms = q.terms) := by
  simp only [P.check, Bool.and_eq_true, decide_eq_true_eq, P.mass] at h
  obtain ⟨⟨hb,hv⟩,hc⟩ := h
  let B := plan.base
  let w := encoding plan.steps 0
  let S := {m | m ∈ (P.add p q).terms}
  let g := Function.invFunOn (wt w) S
  have inj : Set.InjOn (wt w) S := fun _ hx _ hy =>
    encoding_inj hb hv hx hy (fun _ lt => (Nat.not_lt_zero _ lt).elim)
  have undo (r : P) (hr : ∀ m ∈ r.terms, m ∈ S) :
      (r.terms.map (wt w)).map g = r.terms := by
    rw [map_map]
    exact (map_congr rfl (g := id)
      (fun m hm => inj.leftInvOn_invFunOn (hr m hm))).trans (map_id _)
  rw [← undo p (fun m hm => by simp [S, P.terms, hm]),
    ← undo q (fun m hm => by simp [S, P.terms, hm])]
  rw [P.terms, card_add] at hb
  have hp : p.terms.card < B := by unfold B; omega
  have hq : q.terms.card < B := by unfold B; omega
  cases mode with
  | none =>
    have eqv : p.pack B w = q.pack B w := eq_of_beq hc
    have eqm : p.terms.map (wt w) = q.terms.map (wt w) := by
      ext
      rw [← p.digit_pack hp, ← q.digit_pack hq, eqv]
    rw [eqm]
    exact ⟨le_rfl, fun _ => rfl⟩
  | some fuel =>
    refine ⟨map_le_map (le_iff_count.mpr (fun k => ?_)), by simp⟩
    rw [← p.digit_pack hp, ← q.digit_pack hq]
    exact digitLE_ok (n := fuel) hc _
theorem P.equal (f : ℕ → ℝ) {plan : Plan} {p q : P}
    (h : P.check plan none p q = true) : p.eval f = q.eval f := by
  rw [p.expand, q.expand, (check_ok h).2 rfl]
theorem P.le {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    {plan : Plan} {fuel : ℕ} {p q : P}
    (h : P.check plan (some fuel) p q = true) : p.eval f ≤ q.eval f := by
  obtain ⟨t, ht⟩ := exists_add_of_le (check_ok h).1
  rw [p.expand, q.expand, ht, map_add, sum_add]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  simp only [mem_map, forall_exists_index, and_imp]
  rintro _ m _ rfl
  apply prod_nonneg
  simp [hf]
end OAI.NumberTheory.Beal.Klein.Pack
end
end

-- OAI.NumberTheory.Beal.Klein.PhysicalPackSurd
section
noncomputable section
namespace OAI.NumberTheory.Beal.Klein.Pack
section
inductive Signed
| z
| pos (p : P)
| neg (p : P)
| diff (p q : P)
namespace Signed
def left : Signed → P := Signed.rec .zero id (fun _ => .zero) (fun a _ => a)
def right : Signed → P := Signed.rec .zero (fun _ => .zero) id (fun _ a => a)
def eval (x : ℕ → ℝ) (a : Signed) := a.left.eval x - a.right.eval x
def opposite : Signed → Signed := Signed.rec z neg pos (fun a b => diff b a)
def add : Signed → Signed → Signed :=
  Signed.rec id
    (fun a => Signed.rec
      (pos a)
      (fun c => pos (a.add c))
      (fun d => diff a d)
      (fun c d => diff (a.add c) d))
    (fun b => Signed.rec
      (neg b)
      (fun c => diff c b)
      (fun d => neg (b.add d))
      (fun c d => diff c (b.add d)))
    (fun a b => Signed.rec
      (diff a b)
      (fun c => diff (a.add c) b)
      (fun d => diff a (b.add d))
      (fun c d => diff (a.add c) (b.add d)))
def mul : Signed → Signed → Signed :=
  Signed.rec (fun _ => z)
    (fun a => Signed.rec z
      (fun c => pos (a.mul c))
      (fun d => neg (a.mul d))
      (fun c d => diff (a.mul c) (a.mul d)))
    (fun b => Signed.rec z
      (fun c => neg (b.mul c))
      (fun d => pos (b.mul d))
      (fun c d => diff (b.mul d) (b.mul c)))
    (fun a b => Signed.rec z
      (fun c => diff (a.mul c) (b.mul c))
      (fun d => diff (b.mul d) (a.mul d))
      (fun c d => diff ((a.mul c).add (b.mul d)) ((a.mul d).add (b.mul c))))
def num (n : ℕ) : Signed := if n = 0 then .z else .pos (.num n)
end Signed
end
namespace Signed
variable (x : ℕ → ℝ)
@[simp] private theorem eval_z : z.eval x = 0 := by
  simp [eval, left, right]
@[simp] private theorem eval_num (n : ℕ) : (num n).eval x = n := by
  by_cases h : n = 0
  · simp [num, h, eval_z]
  · simp [num, h, eval, left, right, P.eval]
@[simp] private theorem eval_opposite (a : Signed) :
    a.opposite.eval x = - a.eval x := by
  cases a <;> simp [eval, left, right, opposite]
@[simp] private theorem eval_add (a b : Signed) :
    (a.add b).eval x = a.eval x + b.eval x := by
  cases a <;> cases b <;> simp [eval, left, right, add, P.eval] <;> ring
@[simp] private theorem eval_mul (a b : Signed) :
    (a.mul b).eval x = a.eval x * b.eval x := by
  cases a <;> cases b <;> simp [eval, left, right, mul, P.eval] <;> ring
end Signed
section
def root : ℝ := Real.sqrt 108
structure Frac where
  d : ℕ
  a : Signed
  b : Signed
namespace Frac
def eval (x : ℕ → ℝ) (u : Frac) :=
  (u.a.eval x + u.b.eval x * root) / ((u.d+1 : ℕ) : ℝ)
def num (n : ℕ) : Frac := ⟨0, .num n, .z⟩
def neg (u : Frac) : Frac := ⟨u.d, u.a.opposite, u.b.opposite⟩
def add (u v : Frac) : Frac :=
  bif u.d == v.d then ⟨u.d, u.a.add v.a, u.b.add v.b⟩
  else
    let d := Nat.lcm (u.d+1) (v.d+1)
    let m := Signed.num (d/(u.d+1))
    let n := Signed.num (d/(v.d+1))
    ⟨d-1, (m.mul u.a).add (n.mul v.a), (m.mul u.b).add (n.mul v.b)⟩
def mul (u v : Frac) : Frac :=
  ⟨(u.d+1)*(v.d+1)-1, (u.a.mul v.a).add ((u.b.mul v.b).mul (.num 108)),
    (u.b.mul v.a).add (u.a.mul v.b)⟩
def pow (u : Frac) : ℕ → Frac :=
  Nat.rec (.num 1) (fun _ v => v.mul u)
end Frac
end
private theorem root_sq : root ^ 2 = 108 := Real.sq_sqrt (by norm_num)
namespace Frac
variable (x : ℕ → ℝ) (u v : Frac)
private theorem eval_num (n : ℕ) : (num n).eval x = n := by simp [num, eval]
private theorem eval_neg : u.neg.eval x = -u.eval x := by
  simp [neg, eval]
  ring
private theorem eval_add : (u.add v).eval x = u.eval x + v.eval x := by
  unfold add
  cases h : (u.d == v.d)
  case true =>
    simp [eval, eq_of_beq h]
    ring
  have hp : 0 < Nat.lcm (u.d+1) (v.d+1) := Nat.lcm_pos (by omega) (by omega)
  simp only [Bool.cond_false, eval, Signed.eval_add, Signed.eval_mul, Signed.eval_num,
    Nat.sub_add_cancel hp]
  rw [Nat.cast_div_charZero (Nat.dvd_lcm_left ..), Nat.cast_div_charZero (Nat.dvd_lcm_right ..)]
  field_simp
  ring
private theorem eval_mul : (u.mul v).eval x = u.eval x * v.eval x := by
  have hp : 0 < (u.d+1)*(v.d+1) := by positivity
  simp only [eval, mul, Signed.eval_add, Signed.eval_mul, Signed.eval_num, Nat.sub_add_cancel hp,
    Nat.cast_mul, div_mul_div_comm]
  congr 1
  push_cast
  linear_combination -(u.b.eval x) * v.b.eval x * root_sq
private theorem eval_pow (n : ℕ) : (u.pow n).eval x = u.eval x ^ n := by
  unfold pow
  induction n <;> simp [eval_num, eval_mul, pow_succ, *]
end Frac
section
inductive E
| var (i : ℕ)
| num (n : ℕ)
| radical
| neg (u : E)
| add (u v : E)
| sub (u v : E)
| mul (u v : E)
| pow (u : E) (n : ℕ)
| divN (u : E) (d : ℕ)
| divR (u : E)
namespace E
def lit (n : ℕ) : ℝ := if n = 0 then 0 else if n = 1 then 1 else n
def eval (x : ℕ → ℝ) : E → ℝ :=
  E.rec x lit root
    (fun _ a => -a)
    (fun _ _ a b => a + b)
    (fun _ _ a b => a - b)
    (fun _ _ a b => a * b)
    (fun _ n a => a ^ n)
    (fun _ d a => a / lit (d+1))
    (fun _ a => a / root)
def frac : E → Frac :=
  E.rec
    (fun i => ⟨0, .pos (.var i), .z⟩)
    Frac.num
    ⟨0, .z, .num 1⟩
    (fun _ => Frac.neg)
    (fun _ _ => Frac.add)
    (fun _ _ a b => a.add b.neg)
    (fun _ _ => Frac.mul)
    (fun _ n a => a.pow n)
    (fun _ d a => a.mul ⟨d, .num 1, .z⟩)
    (fun _ a => a.mul ⟨107, .z, .num 1⟩)
def check (plan : Plan) (mode : Option ℕ) (u v : E) : Bool :=
  let f := (u.sub v).frac
  P.check plan mode f.a.left f.a.right &&
    P.check plan mode f.b.left f.b.right
end E
end
namespace E
private lemma lit_eq (n : ℕ) : lit n = n := by unfold lit; split_ifs <;> simp_all
private theorem frac_ok (x : ℕ → ℝ) (u : E) :
    u.frac.eval x = u.eval x := by
  unfold frac eval
  induction u <;> simp only [Frac.eval_add, Frac.eval_neg, Frac.eval_num, lit_eq,
    Frac.eval_mul, Frac.eval_pow, sub_eq_add_neg, *]
  case var => simp [Frac.eval, Signed.eval, Signed.left, Signed.right, P.eval]
  case radical => simp [Frac.eval]
  case divN => simp [Frac.eval, div_eq_mul_inv]
  case divR =>
    have hr : root / 108 = root⁻¹ := by
      have hp : 0 < root := by unfold root; positivity
      field_simp
      linear_combination root_sq
    simp only [Frac.eval, Signed.eval_num, Signed.eval_z]
    push_cast
    rw [one_mul, zero_add, hr, ← div_eq_mul_inv]
theorem equal (plan : Plan) (x : ℕ → ℝ) (u v : E)
    (h : check plan none u v = true) : u.eval x = v.eval x := by
  simp only [check, Bool.and_eq_true] at h
  apply sub_eq_zero.mp
  change (u.sub v).eval x = 0
  rw [← frac_ok, Frac.eval]
  simp only [Signed.eval, P.equal x h.1, P.equal x h.2]
  simp
theorem le (plan : Plan) (fuel : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (u v : E)
    (h : check plan (some fuel) u v = true) : u.eval x ≤ v.eval x := by
  simp only [check, Bool.and_eq_true] at h
  apply sub_nonpos.mp
  change (u.sub v).eval x ≤ 0
  rw [← frac_ok, Frac.eval]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  exact add_nonpos (sub_nonpos.mpr (P.le hx h.1))
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (P.le hx h.2)) (Real.sqrt_nonneg _))
end E
end OAI.NumberTheory.Beal.Klein.Pack
end
end

-- OAI.NumberTheory.Beal.Klein.PhysicalPackTactic
section
namespace OAI.NumberTheory.Beal.Klein.Pack
section
def deg (n : ℕ) : Step := .place n 1 []
def skip (w : List ℕ) : Step := .place 0 1 w
def ternary (n bits : ℕ) : Plan := ⟨[deg n, deg n, skip [1,1]], 2 ^ bits⟩
def env (xs : List ℝ) (i : ℕ) := xs.getD i 0
def vec (v : Vec ℝ) : List ℝ := [v.x, v.y, v.z]
def mat (m : Mat ℝ) : List ℝ := vec m.a ++ vec m.b ++ vec m.c
def form (a : Form ℝ) : List ℝ :=
  [a.xxxx, a.xxxy, a.xxxz, a.xxyy, a.xxyz, a.xxzz, a.xyyy, a.xyyz, a.xyzz, a.xzzz,
    a.yyyy, a.yyyz, a.yyzz, a.yzzz, a.zzzz]
end
end OAI.NumberTheory.Beal.Klein.Pack
end
