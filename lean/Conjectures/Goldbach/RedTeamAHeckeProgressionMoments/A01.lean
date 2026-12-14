import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.NormNum

-- The block Fourier estimate adapts the chain argument in Zhang, arXiv 2611.30749.

-- R28Generic
section
namespace R28Linear
variable {I A R : Type}
def sigma [Zero A] [Add A] (s : List I) (f : I → A) : A := (s.map f).sum
section Sums
variable [CommRing A]
theorem sCons (x : I) (s : List I) (f : I → A) :
    sigma (x :: s) f = f x + sigma s f := by
  simp [sigma]
theorem sAdd (s : List I) (f g : I → A) :
    sigma s (fun x => f x + g x) = sigma s f + sigma s g := by
  induction s with
  | nil => simp [sigma]
  | cons x s ih => rw [sCons, sCons, sCons, ih]; grind
theorem sSub (s : List I) (f g : I → A) :
    sigma s (fun x => f x - g x) = sigma s f - sigma s g := by
  induction s with
  | nil => simp [sigma]
  | cons x s ih => rw [sCons, sCons, sCons, ih]; grind
theorem sLeft (s : List I) (c : A) (f : I → A) :
    sigma s (fun x => c * f x) = c * sigma s f := by
  induction s with
  | nil => simp [sigma, mul_zero]
  | cons x s ih => rw [sCons, sCons, ih]; grind
theorem sRight (s : List I) (c : A) (f : I → A) :
    sigma s (fun x => f x * c) = sigma s f * c := by
  induction s with
  | nil => simp [sigma, zero_mul]
  | cons x s ih => rw [sCons, sCons, ih]; grind
theorem sZero (s : List I) : sigma s (fun _ => (0 : A)) = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [sCons, ih, zero_add]
theorem sSwap {J : Type} (s : List I) (t : List J) (f : I → J → A) :
    sigma s (fun i => sigma t (f i)) = sigma t (fun j => sigma s (fun i => f i j)) := by
  induction s with
  | nil => simp only [show ∀ g : I → A, sigma [] g = 0 from fun _ => rfl, sZero]
  | cons x s ih =>
    rw [sCons, ih]
    simp only [sCons, sAdd]
theorem sConst (s : List I) (c : A) :
    sigma s (fun _ => c) = sigma s (fun _ => (1 : A)) * c := by
  rw [← sRight]
  simp only [one_mul]
end Sums
section Ordered
variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
theorem sLe (s : List I) (f g : I → R) (h : ∀ i, f i ≤ g i) :
    sigma s f ≤ sigma s g := by
  induction s with
  | nil => exact le_refl _
  | cons x s ih => rw [sCons, sCons]; exact add_le_add (h x) ih
theorem sNonneg (s : List I) (f : I → R) (h : ∀ i, 0 ≤ f i) : 0 ≤ sigma s f := by
  rw [← sZero (A := R) s]
  exact sLe s _ _ h
theorem sPoint (s : List I) (f : I → R) (h : ∀ i, 0 ≤ f i) (x : I) (hx : x ∈ s) :
    f x ≤ sigma s f := by
  induction s with
  | nil => cases hx
  | cons y s ih =>
    rw [sCons]
    rcases List.mem_cons.mp hx with hxy | hh
    · subst y
      have hn := sNonneg s f h
      exact le_trans (show f x ≤ f x + 0 by rw [add_zero])
        (add_le_add (le_refl _) hn)
    · have h' := add_le_add (h y) (ih hh)
      rw [zero_add] at h'
      exact h'
end Ordered
structure StarModel (A R : Type) [CommRing A] [CommRing R] [LinearOrder R] where
  star : A → A
  emb : R → A
  sq : A → R
  star0 : star 0 = 0
  starAdd : ∀ a b, star (a + b) = star a + star b
  starMul : ∀ a b, star (a * b) = star a * star b
  twice : ∀ a, star (star a) = a
  emb0 : emb 0 = 0
  emb1 : emb 1 = 1
  embAdd : ∀ a b, emb (a+b) = emb a + emb b
  embMul : ∀ a b, emb (a*b) = emb a * emb b
  inj : ∀ a b, emb a = emb b → a = b
  value : ∀ a, emb (sq a) = star a * a
  nonneg : ∀ a, 0 ≤ sq a
namespace StarModel
variable [CommRing A] [CommRing R] [LinearOrder R] (M : StarModel A R)
theorem starSigma (s : List I) (f : I → A) :
    M.star (sigma s f) = sigma s (fun i => M.star (f i)) := by
  induction s with
  | nil => exact M.star0
  | cons x s ih => rw [sCons, sCons, M.starAdd, ih]
theorem embSigma (s : List I) (f : I → R) :
    M.emb (sigma s f) = sigma s (fun i => M.emb (f i)) := by
  induction s with
  | nil => exact M.emb0
  | cons x s ih => rw [sCons, sCons, M.embAdd, ih]
theorem starSub (x y : A) : M.star (x-y) = M.star x - M.star y := by
  have H := M.starAdd (x-y) y
  rw [show x-y+y = x by grind] at H
  grind
theorem sqMul (x y : A) : M.sq (x*y) = M.sq x * M.sq y := by
  apply M.inj
  rw [M.value, M.starMul, M.embMul, M.value, M.value]
  grind
theorem sqUnit : M.sq 1 = 1 := by
  have h : M.star (1:A) = 1 := by
    have h' := M.starMul 1 (M.star 1)
    rw [one_mul, M.twice, mul_one] at h'
    exact h'.symm
  apply M.inj
  rw [M.value, h, M.emb1, one_mul]
variable [IsStrictOrderedRing R]
end StarModel
end R28Linear
namespace R28Linear
structure Grid (I : Type) where
  points : List I
  nodup : points.Nodup
  full : ∀ i : I, i ∈ points
variable {I A R : Type}
def weight (D : Grid I) (R : Type) [CommRing R] : R :=
  sigma D.points fun _ => (1 : R)
def transform [CommRing A] (D : Grid I) (K : I → I → A) (v : I → A) (i : I) : A :=
  sigma D.points fun j => K i j * v j
section Pick
variable [DecidableEq I] [CommRing A]
omit [DecidableEq I] in
theorem sVanish (s : List I) (f : I → A) (h : ∀ i, i ∈ s → f i = 0) :
    sigma s f = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [sCons, h x (List.mem_cons_self ..), zero_add]
    exact ih fun i hi => h i (List.mem_cons_of_mem x hi)
theorem sPickAux (s : List I) (x : I) (a : A) (hd : s.Nodup) (hx : x ∈ s) :
    sigma s (fun y => if y = x then a else 0) = a := by
  induction s with
  | nil => cases hx
  | cons y s ih =>
    rw [List.nodup_cons] at hd
    rw [sCons]
    by_cases he : y = x
    · subst y
      rw [ite_eq_left rfl, sVanish _ _ (fun i hi => ite_eq_right (show i ≠ x from
        fun e => hd.1 (e ▸ hi))), add_zero]
    · rw [ite_eq_right he, zero_add]
      exact ih hd.2 ((List.mem_cons.mp hx).resolve_left (Ne.symm he))
theorem sPick (D : Grid I) (x : I) (a : A) :
    sigma D.points (fun y => if y = x then a else 0) = a :=
  sPickAux _ x a D.nodup (D.full x)
end Pick
namespace StarModel
variable [CommRing A] [CommRing R] [LinearOrder R] (M : StarModel A R)
def energy (D : Grid I) (v : I → A) : R :=
  sigma D.points fun i => M.sq (v i)
def Orth [DecidableEq I] (D : Grid I) (K : I → I → A) : Prop :=
  ∀ i j, sigma D.points (fun x => M.star (K x i) * K x j) =
    if j = i then M.emb (weight D R) else 0
theorem energyCast (D : Grid I) (v : I → A) :
    M.emb (M.energy D v) = sigma D.points (fun i => M.star (v i) * v i) := by
  simp only [energy, M.embSigma, M.value]
theorem orthoAct [DecidableEq I] (D : Grid I) (K : I → I → A) (o : M.Orth D K)
    (v : I → A) (i : I) :
    sigma D.points (fun x => M.star (K x i) * transform D K v x) =
      M.emb (weight D R) * v i := by
  simp only [transform, ← sLeft, ← mul_assoc]
  rw [sSwap]
  unfold Orth at o
  simp only [sRight, o]
  have h : ∀ j, (if j = i then M.emb (weight D R) else 0) * v j =
      if j = i then M.emb (weight D R) * v i else 0 := by
    intro j
    by_cases hji : j = i
    · subst j; simp
    · simp [hji, zero_mul]
  simp only [h, sPick]
theorem parseval [DecidableEq I] (D : Grid I) (K : I → I → A) (o : M.Orth D K)
    (v : I → A) : M.energy D (transform D K v) = weight D R * M.energy D v := by
  apply M.inj
  rw [M.energyCast, M.embMul, M.energyCast]
  have aux (x : I) : M.star (transform D K v x) * transform D K v x =
      sigma D.points (fun i => M.star (v i) * (M.star (K x i) * transform D K v x)) := by
    unfold transform
    rw [M.starSigma, ← sRight]
    apply congrArg (sigma D.points)
    funext i
    rw [M.starMul]
    grind
  simp only [aux]
  rw [sSwap, ← sLeft]
  apply congrArg (sigma D.points)
  funext i
  rw [sLeft, M.orthoAct D K o]
  grind
variable [IsStrictOrderedRing R]
theorem energyAt (D : Grid I) (v : I → A) (i : I) : M.sq (v i) ≤ M.energy D v :=
  sPoint _ _ (fun _ => M.nonneg _) i (D.full i)
omit [IsStrictOrderedRing R] in
theorem energyOne (D : Grid I) :
    M.energy D (fun _ => (1 : A)) = weight D R := by
  simp only [weight, energy, M.sqUnit]
theorem energyMul (D : Grid I) (f v : I → A) {B : R} (hb : ∀ i, M.sq (f i) ≤ B) :
    M.energy D (fun i => f i * v i) ≤ B * M.energy D v := by
  unfold energy
  rw [← sLeft]
  apply sLe
  intro i
  rw [M.sqMul]
  exact mul_le_mul_of_nonneg_right (hb i) (M.nonneg _)
theorem weightPos (D : Grid I) : 0 ≤ weight D R :=
  sNonneg _ _ fun _ => zero_le_one
theorem energyBound (D : Grid I) (v : I → A) {B : R} (h : ∀ i, M.sq (v i) ≤ B) :
    M.energy D v ≤ weight D R * B := by
  unfold weight energy
  rw [← sConst]
  exact sLe _ _ _ h
end StarModel
end R28Linear
namespace R28Linear
variable {I A R : Type}
theorem sPerm [CommRing A] {s t : List I} (h : List.Perm s t) (f : I → A) :
    sigma s f = sigma t f := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [sCons, sCons, ih]
  | swap a b s => rw [sCons, sCons, sCons, sCons]; grind
  | trans h g ih ig => exact Eq.trans ih ig
theorem sMap {J : Type} [CommRing A] (s : List I) (g : I → J) (f : J → A) :
    sigma s (fun i => f (g i)) = sigma (s.map g) f := by
  simp [sigma, Function.comp_def]
theorem noDups {J : Type} (s : List I) (g : I → J)
    (inj : ∀ a b, g a = g b → a = b) (h : s.Nodup) : (s.map g).Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons x s ih =>
    rw [List.map_cons, List.nodup_cons]
    rw [List.nodup_cons] at h
    refine ⟨?_, ih h.2⟩
    intro hx
    obtain ⟨a, ha, e⟩ := List.mem_map.mp hx
    exact h.1 (inj a x e ▸ ha)
theorem replaceIndex [CommRing A] (D : Grid I) (g : I → I)
    (inj : ∀ a b, g a = g b → a = b) (sur : ∀ b, ∃ a, g a = b) (f : I → A) :
    sigma D.points (fun i => f (g i)) = sigma D.points f := by
  rw [sMap]
  apply sPerm
  apply (List.perm_ext_iff_of_nodup (noDups _ g inj D.nodup) D.nodup).mpr
  intro i
  refine ⟨fun _ => D.full i, fun _ => ?_⟩
  obtain ⟨a, ha⟩ := sur i
  exact List.mem_map.mpr ⟨a, D.full a, ha⟩
variable [Field I] [Field A] [CommRing R] [LinearOrder R]
structure Additive (M : StarModel A R) (χ : I → A) : Prop where
  atZero : χ 0 = 1
  plus : ∀ x y, χ (x+y) = χ x * χ y
  neg : ∀ x, χ (-x) = M.star (χ x)
  nontriv : ∃ x, χ x ≠ 1
namespace StarModel
variable (M : StarModel A R) {χ : I → A}
theorem charSum (D : Grid I) (e : Additive M χ) : sigma D.points χ = 0 := by
  obtain ⟨a, ha⟩ := e.nontriv
  have h := replaceIndex D (fun i => a + i) (fun i j h => by grind)
    (fun i => ⟨i-a, by grind⟩) χ
  simp only [e.plus, sLeft] at h
  have n : χ a - 1 ≠ 0 := by grind
  have eq : (χ a - 1) * sigma D.points χ = 0 := by grind
  calc
    _ = ((χ a - 1)⁻¹ * (χ a - 1)) * sigma D.points χ := by
      rw [inv_mul_cancel₀ n, one_mul]
    _ = 0 := by rw [mul_assoc, eq, mul_zero]
theorem orthNonzero (D : Grid I) (e : Additive M χ) {b : I} (hb : b ≠ 0) :
    sigma D.points (fun i => χ (i*b)) = 0 := by
  have h : ∀ i : I, i * b * b⁻¹ = i := by
    intro i; rw [mul_assoc, mul_inv_cancel₀ hb, mul_one]
  have hinj : ∀ i j : I, i * b = j * b → i = j := by
    intro i j hij
    exact (h i).symm.trans ((congrArg (fun z => z * b⁻¹) hij).trans (h j))
  have hsur : ∀ i : I, ∃ j, j * b = i := by
    intro i
    exact ⟨i * b⁻¹, by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]⟩
  exact (replaceIndex D (fun i => i*b) hinj hsur χ).trans (M.charSum D e)
theorem charInner (D : Grid I) (e : Additive M χ) (i j : I) [DecidableEq I] :
    sigma D.points (fun x => M.star (χ (x*i)) * χ (x*j)) =
      if j = i then M.emb (weight D R) else 0 := by
  have step : ∀ x, M.star (χ (x*i)) * χ (x*j) = χ (x*(j-i)) := by
    intro x; rw [← e.neg, ← e.plus, show -(x*i) + x*j = x*(j-i) by grind]
  simp only [step]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl]
    simp only [show i-i=0 by grind, mul_zero, e.atZero,
      weight, M.embSigma, M.emb1]
  · rw [ite_eq_right h]
    exact M.orthNonzero D e (show j-i ≠ 0 by grind)
theorem charSq (e : Additive M χ) (i : I) : M.sq (χ i) = 1 := by
  apply M.inj
  rw [M.value, ← e.neg, ← e.plus, show -i + i = 0 by grind, e.atZero, M.emb1]
theorem charScale (e : Additive M χ) {h : I} (hh : h ≠ 0) :
    Additive M (fun i => χ (h*i)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_zero, e.atZero]
  · intro i j; rw [mul_add, e.plus]
  · intro i; rw [show h * -i = -(h*i) by grind, e.neg]
  · obtain ⟨i,t⟩ := e.nontriv
    exact ⟨h⁻¹*i, by rw [← mul_assoc, mul_inv_cancel₀ hh, one_mul]; exact t⟩
end StarModel
end R28Linear
namespace R28Linear
variable {I A R : Type} [Field I] [Field A]
def kernel (χ : I → A) (x y : I) : A := χ (x*y)
namespace StarModel
variable [CommRing R] [LinearOrder R] (M : StarModel A R) {χ : I → A}
variable [DecidableEq I]
theorem energyFT (D : Grid I) (e : Additive M χ) (u : I → A) :
    M.energy D (transform D (kernel χ) u) = weight D R * M.energy D u :=
  M.parseval D (kernel χ) (fun i j => M.charInner D e i j) u
variable [IsStrictOrderedRing R]
theorem sumSq (D : Grid I) (e : Additive M χ) (f : I → A) :
    M.sq (sigma D.points f) ≤ weight D R * M.energy D f := by
  have h := M.energyAt D (transform D (kernel χ) f) 0
  rw [M.energyFT D e] at h
  simpa only [transform, kernel, zero_mul, e.atZero, one_mul] using h
end StarModel
end R28Linear
namespace R28Linear
variable {I A R : Type} [Field I] [Field A] [DecidableEq I]
namespace StarModel
variable [CommRing R] [LinearOrder R] (M : StarModel A R) {χ : I → A}
end StarModel
end R28Linear
namespace R28Linear
variable {I A R : Type}
theorem powerProduct [CommRing R] (a : R) (n k : Nat) :
    a ^ (n*k) = (a ^ n) ^ k := by
  induction k with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_succ (a^n) k, ih]
end R28Linear
namespace R28Linear
variable {R : Type} [CommRing R]
def copies : Nat → R
  | 0 => 0
  | n+1 => copies n + 1
variable [LinearOrder R] [IsStrictOrderedRing R]
theorem powPos {x : R} (h : 0 < x) (n : Nat) : 0 < x^n := by
  induction n with
  | zero => rw [pow_zero]; exact zero_lt_one
  | succ n ih => rw [pow_succ]; exact mul_pos ih h
theorem powNN {x : R} (h : 0 ≤ x) (n : Nat) : 0 ≤ x^n := by
  induction n with
  | zero => rw [pow_zero]; exact zero_le_one
  | succ n ih => rw [pow_succ]; exact mul_nonneg ih h
theorem powMono {x y : R} (hx : 0 ≤ x) (h : x ≤ y) (n : Nat) : x^n ≤ y^n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (mul_le_mul_of_nonneg_right ih hx)
      (mul_le_mul_of_nonneg_left h (powNN (le_trans hx h) n))
theorem cutRight {x y z : R} (h : x*z ≤ y*z) (hz : 0 < z) : x ≤ y := by
  apply Classical.byContradiction
  intro hn
  exact not_lt_of_ge h (mul_lt_mul_of_pos_right (not_le.mp hn) hz)
theorem cutPow {x y : R} {d : Nat} (h : x^d ≤ y^d) (hy : 0 ≤ y) (hd : 0 < d) :
    x ≤ y := by
  apply Classical.byContradiction
  intro hn
  have t := not_le.mp hn
  cases d with
  | zero => omega
  | succ d =>
    have u := mul_lt_mul_of_pos_left t (powPos (lt_of_le_of_lt hy t) d)
    have v := mul_le_mul_of_nonneg_right (powMono hy (le_of_lt t) d) hy
    rw [pow_succ, pow_succ] at h
    exact not_lt_of_ge h (lt_of_le_of_lt v u)
end R28Linear
namespace R28Linear
variable {A R : Type} [Field A]
theorem prodNZ {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro h
  apply hb
  calc
    _ = (a⁻¹ * a) * b := by rw [inv_mul_cancel₀ ha, one_mul]
    _ = 0 := by rw [mul_assoc, h, mul_zero]
theorem sOn {I : Type} {s : List I} {f g : I → A} (h : ∀ x ∈ s, f x = g x) :
    sigma s f = sigma s g := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [sCons, sCons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
namespace StarModel
variable [CommRing R] [LinearOrder R] (M : StarModel A R)
variable [IsStrictOrderedRing R]
end StarModel
end R28Linear
namespace R28Linear
variable {I A R : Type} [Field I] [Field A]
theorem sScale (D : Grid I) {t : I} (ht : t ≠ 0) (f : I → A) :
    sigma D.points (fun i => f (t*i)) = sigma D.points f := by
  have cancel (i : I) : t⁻¹ * (t * i) = i := by
    rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  apply replaceIndex D (fun i => t*i) _ _ f
  · exact fun i j h => (cancel i).symm.trans
      ((congrArg (fun x => t⁻¹ * x) h).trans (cancel j))
  · exact fun i => ⟨t⁻¹ * i, by rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]⟩
variable [CommRing R] [LinearOrder R]
namespace StarModel
variable (M : StarModel A R) {χ μ : I → A}
theorem sqZero : M.sq 0 = 0 := by
  apply M.inj
  rw [M.value, mul_zero, M.emb0]
end StarModel
end R28Linear
namespace R28Linear
variable {A R : Type} [Field A]
end R28Linear
namespace R28Linear
variable {A R : Type} [Field A] [CommRing R] [LinearOrder R]
namespace StarModel
variable (M : StarModel A R)
variable [IsStrictOrderedRing R]
end StarModel
end R28Linear
namespace R28Linear
variable {R A : Type} [CommRing R]
variable [LinearOrder R] [IsStrictOrderedRing R]
end R28Linear
namespace R28Linear
variable {A R : Type} [CommRing A]
def symTrace (t q : A) : Nat → A
  | 0 => 1
  | 1 => t
  | n+2 => t * symTrace t q (n+1) - q * symTrace t q n
end R28Linear
namespace R28Linear.StarModel
variable {A R : Type} [Field A] [CommRing R] [LinearOrder R] (M : StarModel A R)
theorem realSquare (x : R) (h : M.star (M.emb x) = M.emb x) :
    M.sq (M.emb x) = x^2 := by
  apply M.inj
  rw [M.value, h, show x^2 = x*x by grind, M.embMul]
end R28Linear.StarModel
namespace R28Linear
variable {I R : Type} [CommRing R]
def mass (s : List I) (R : Type) [CommRing R] : R :=
  sigma s (fun _ => (1:R))
variable [LinearOrder R] [IsStrictOrderedRing R]
theorem sLeOn (s : List I) (f g : I → R) (h : ∀ i ∈ s, f i ≤ g i) :
    sigma s f ≤ sigma s g := by
  induction s with
  | nil => exact le_refl _
  | cons i s ih =>
    rw [sCons, sCons]
    exact add_le_add (h _ (List.mem_cons_self ..))
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
end R28Linear
namespace R28Linear.StarModel
variable {I A R : Type} [Field A] [CommRing R] [LinearOrder R] (M : StarModel A R)
def cross (x y : A) := M.sq (x+y) - M.sq x - M.sq y
theorem embSub (x y : R) : M.emb (x-y) = M.emb x - M.emb y := by
  have h := M.embAdd (x-y) y
  rw [show x-y+y=x by grind] at h
  grind
theorem crossCast (x y : A) : M.emb (M.cross x y) = M.star x * y + M.star y * x := by
  unfold cross
  rw [M.embSub, M.embSub, M.value, M.value, M.value, M.starAdd]
  grind
theorem crossBound {x y : A} : M.cross x y = M.sq x + M.sq y - M.sq (x-y) := by
  apply M.inj
  rw [M.crossCast, M.embSub, M.embAdd, M.value, M.value, M.value, M.starSub]
  grind
theorem crossDouble (x : A) : M.cross x x = 2 * M.sq x := by
  rw [M.crossBound, show x-x=0 by grind, M.sqZero]
  grind
theorem crossSum (s : List I) (f : I → A) (y : A) :
    sigma s (fun x => M.cross (f x) y) = M.cross (sigma s f) y := by
  apply M.inj
  simp only [M.embSigma, M.crossCast, sAdd, sRight, sLeft, M.starSigma]
theorem doubleSum (s : List I) (f : I → A) :
    sigma s (fun x => sigma s (fun y => M.cross (f x) (f y))) = 2 * M.sq (sigma s f) := by
  rw [sSwap]
  simp only [M.crossSum]
  have sym (x y : A) : M.cross x y = M.cross y x := by
    apply M.inj
    rw [M.crossCast, M.crossCast]
    grind
  simp only [sym (sigma s f), M.crossSum, M.crossDouble]
variable [IsStrictOrderedRing R]
theorem boundedSum {s : List I} {f : I → A} {B : R} (h : ∀ i ∈ s, M.sq (f i) ≤ B) :
    M.sq (sigma s f) ≤ (mass s R)^2 * B := by
  have le : sigma s (fun i => sigma s (fun j => M.cross (f i) (f j))) ≤
      sigma s (fun _ => sigma s (fun _ => B+B)) := by
    apply sLeOn
    intro i hi
    apply sLeOn
    intro j hj
    rw [M.crossBound]
    have u := M.nonneg (f i - f j)
    have v := add_le_add (h i hi) (h j hj)
    grind
  rw [M.doubleSum, sConst, sConst s (B+B)] at le
  change 2 * M.sq (sigma s f) ≤ mass s R * (mass s R * (B+B)) at le
  have two : 0 < (2:R) := by
    have p : (0:R) < 1 := zero_lt_one
    grind
  apply cutRight _ two
  rw [mul_comm _ 2]
  apply le_trans le
  exact le_of_eq (by grind)
omit [IsStrictOrderedRing R] in
theorem massSq (s : List I) : M.sq (mass s A) = (mass s R)^2 := by
  have h : M.emb (mass s R) = mass s A := by simp only [mass, M.embSigma, M.emb1]
  have k : M.star (1:A) = 1 := by
    have v := M.starMul 1 (M.star 1)
    rw [one_mul, M.twice, mul_one] at v
    exact v.symm
  rw [← h]
  apply M.realSquare
  rw [h]
  simp only [mass, M.starSigma, k]
theorem meanBound {s : List I} {f : I → A} {B : R} {z : A} {a : I}
    (ha : a ∈ s) (h : ∀ i ∈ s, M.sq (f i) ≤ B) (e : mass s A * z = sigma s f) :
    M.sq z ≤ B := by
  have pos : 0 < mass s R := lt_of_lt_of_le zero_lt_one
    (sPoint s (fun _ => 1) (fun _ => zero_le_one) a ha)
  have le := M.boundedSum h
  rw [← e, M.sqMul, M.massSq, mul_comm, mul_comm _ B] at le
  exact cutRight le (powPos pos 2)
end R28Linear.StarModel
namespace R28Linear
variable {R : Type} [CommRing R]
theorem invariant (t q : R) (n : Nat) :
    symTrace t q (n+1)^2 - t*symTrace t q n*symTrace t q (n+1) + q*symTrace t q n^2 =
      q^(n+1) := by
  induction n with
  | zero =>
    rw [symTrace.eq_2, symTrace.eq_1, pow_succ q 0, pow_zero]
    grind
  | succ n ih =>
    rw [symTrace.eq_3 t q n, pow_succ q (n+1), ← ih]
    grind
theorem traceDiff (t q : R) (n : Nat) :
    (symTrace t q (n+2) - q*symTrace t q n)^2 +
    (4*q - t^2) * symTrace t q (n+1)^2 = 4*q^(n+2) := by
  rw [symTrace.eq_3 t q n, pow_succ q (n+1), ← invariant t q n]
  grind
def Within (x b : R) [LinearOrder R] : Prop := 0-b ≤ x ∧ x ≤ b
variable [LinearOrder R] [IsStrictOrderedRing R]
theorem bySquare {x b : R} (hb : 0 ≤ b) (h : x^2 ≤ b^2) : Within x b := by
  have t := cutPow h hb (by decide)
  have u := cutPow (show (0-x)^2 ≤ b^2 by rw [show (0-x)^2=x^2 by grind]; exact h)
    hb (by decide)
  exact ⟨by grind, t⟩
theorem withinSq {x b : R} (h : Within x b) : x^2 ≤ b^2 := by
  have t := mul_nonneg (sub_nonneg.mpr h.2)
    (sub_nonneg.mpr h.1)
  rw [show (b-x)*(x-(0-b))=b^2-x^2 by grind] at t
  exact sub_nonneg.mp t
theorem evenHasse {t q : R} (hq : 0 ≤ q) (ht : t^2 ≤ 4*q) (n : Nat) :
    Within (symTrace t q (2*n)) ((2 * copies n + 1) * q^n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, symTrace.eq_1, copies, pow_zero]
    have h : (0:R) ≤ 1 := zero_le_one
    unfold Within
    grind
  | succ n ih =>
    have inv := traceDiff t q (2*n)
    have hn := mul_nonneg (sub_nonneg.mpr ht)
      (sq_nonneg (a := symTrace t q (2*n+1)))
    have diff : (symTrace t q (2*n+2) - q*symTrace t q (2*n))^2 ≤ (2*q^(n+1))^2 := by
      rw [show (2*q^(n+1))^2=4*q^(2*n+2) by
        rw [mul_pow, ← powerProduct, show (n+1)*2=2*n+2 by omega]
        grind]
      grind
    obtain ⟨lo,hi⟩ := bySquare (mul_nonneg (show (0:R) ≤ 2 by norm_num) (powNN hq _)) diff
    have lt := mul_le_mul_of_nonneg_left ih.1 hq
    have gt := mul_le_mul_of_nonneg_left ih.2 hq
    rw [Nat.mul_succ, copies, pow_succ q n]
    rw [pow_succ q n] at lo hi
    unfold Within
    constructor <;> grind
theorem tenthHasse {t q : R} (hq : 0 ≤ q) (ht : t^2 ≤ 4*q) :
    Within (symTrace t q 10) (11*q^5) := by
  have h := evenHasse hq ht 5
  have he : (2 * copies 5 + 1 : R) = 11 := by simp only [copies]; grind
  rw [he] at h
  exact h
end R28Linear
namespace R28Linear
variable {I A : Type} [Field I] [Field A] [DecidableEq I]
def nz (D : Grid I) : List I := D.points.erase 0
theorem memNZ (D : Grid I) (x : I) : x ∈ nz D ↔ x ≠ 0 := by
  constructor
  · intro hx h
    subst x
    exact D.nodup.not_mem_erase hx
  · intro h
    exact (List.mem_erase_of_ne h).mpr (D.full x)
theorem sSplit (D : Grid I) (f : I → A) :
    sigma D.points f = f 0 + sigma (nz D) f := by
  rw [sPerm (List.perm_cons_erase (D.full 0)), sCons]
  rfl
theorem nzScale (D : Grid I) {c : I} (hc : c ≠ 0) (f : I → A) :
    sigma (nz D) (fun x => f (c*x)) = sigma (nz D) f := by
  have h := sScale D hc f
  rw [sSplit, sSplit D f, mul_zero] at h
  grind
theorem raySum (D : Grid I) (F : I → I → A)
    (h : ∀ c, c ≠ 0 → ∀ x, F (c^2*x) (c^3*x) = F x x) :
    sigma (nz D) (fun a => sigma (nz D) (fun b => F a b)) =
      mass (nz D) A * sigma (nz D) (fun x => F x x) := by
  have eq (c : I) (hc : c ∈ nz D) :
      sigma (nz D) (fun a => F a (a*c)) = sigma (nz D) (fun x => F x x) := by
    have pos := (memNZ D c).mp hc
    have pos2 : c^2 ≠ 0 := by rw [show c^2=c*c by grind]; exact prodNZ pos pos
    rw [← nzScale D pos2 (fun a => F a (a*c))]
    apply congrArg (sigma (nz D))
    funext x
    rw [show c^2*x*c=c^3*x by grind, h c pos]
  calc
    _ = sigma (nz D) (fun a => sigma (nz D) (fun c => F a (a*c))) := by
      apply sOn
      intro a ha
      exact (nzScale D ((memNZ D a).mp ha) (F a)).symm
    _ = sigma (nz D) (fun _ => sigma (nz D) (fun x => F x x)) := by
      rw [sSwap]
      exact sOn eq
    _ = _ := sConst _ _
theorem diagonalSum (D : Grid I) (F : I → I → A) (hz : F 0 0 = 0)
    (h : ∀ c, c ≠ 0 → ∀ x, F (c^2*x) (c^3*x) = F x x) :
    sigma D.points (fun a => sigma D.points (fun b => F a b)) =
      mass (nz D) A * sigma D.points (fun x => F x x) +
        sigma (nz D) (fun x => F x 0 + F 0 x) := by
  have diag : sigma D.points (fun x => F x x) = sigma (nz D) (fun x => F x x) := by
    rw [sSplit, hz, zero_add]
  rw [diag, sSplit]
  simp only [sSplit, sAdd, hz, zero_add, raySum D F h]
  grind
end R28Linear
namespace R28Linear
variable {I R : Type} [Field I] [Field R]
structure Quadratic (ν : I → R) : Prop where
  mul : ∀ x y, ν (x*y) = ν x * ν y
  unit : ∀ x, x ≠ 0 → ν x ^ 2 = 1
  zero : ν 0 = 0
def curveTrace (D : Grid I) (ν : I → R) (a b : I) :=
  sigma D.points fun x => 0 - ν (x^3 + a*x + b)
def delta (a b : I) := 4*a^3 + 27*b^2
def tenth [DecidableEq I] (D : Grid I) (ν : I → R) (a b : I) :=
  if delta a b = 0 then 0 else symTrace (curveTrace D ν a b) (weight D R) 10
theorem quadraticTwist (D : Grid I) {ν : I → R} (quad : Quadratic ν) {c : I} (hc : c ≠ 0)
    (a b : I) :
    curveTrace D ν (c^2*a) (c^3*b) = ν c * curveTrace D ν a b := by
  have cube : ν (c^3) = ν c := by
    rw [show c^3 = c*c*c by grind, quad.mul, quad.mul, ← show ν c^2 = ν c * ν c by grind,
      quad.unit c hc, one_mul]
  unfold curveTrace
  rw [← sScale D hc (fun x => 0 - ν (x^3 + c^2*a*x + c^3*b)), ← sLeft]
  apply congrArg (sigma D.points)
  funext x
  rw [show (c*x)^3 + c^2*a*(c*x) + c^3*b = c^3*(x^3 + a*x + b) by grind,
    quad.mul, cube]
  grind
theorem traceTwist (t q w : R) (hw : w^2 = 1) (n : Nat) :
    symTrace (w*t) q (2*n) = symTrace t q (2*n) ∧
      symTrace (w*t) q (2*n+1) = w*symTrace t q (2*n+1) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, symTrace.eq_1, symTrace.eq_1, symTrace.eq_2, symTrace.eq_2]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h : symTrace (w*t) q (2*n+2) = symTrace t q (2*n+2) := by
      rw [symTrace.eq_3, symTrace.eq_3 t q, ih.1, ih.2]
      grind
    rw [Nat.mul_succ]
    refine ⟨h, ?_⟩
    rw [show 2*n+2+1=2*n+1+2 by omega, symTrace.eq_3 _ _ (2*n+1),
      symTrace.eq_3 t q (2*n+1), ih.2, h]
    grind
theorem twistDelta {c : I} (hc : c ≠ 0) (a b : I) :
    delta (c^2*a) (c^3*b) = 0 ↔ delta a b = 0 := by
  rw [show delta (c^2*a) (c^3*b) = c^6 * delta a b by unfold delta; grind]
  have h (n : Nat) : c^n ≠ 0 := by
    induction n with
    | zero => rw [pow_zero]; exact Ne.symm zero_ne_one
    | succ n ih => rw [pow_succ]; exact prodNZ ih hc
  constructor
  · intro eq
    exact Classical.byContradiction fun ne => prodNZ (h 6) ne eq
  · intro eq
    rw [eq, mul_zero]
variable [DecidableEq I]
theorem tenthTwist (D : Grid I) {ν : I → R} (quad : Quadratic ν) {c : I} (hc : c ≠ 0)
    (a b : I) : tenth D ν (c^2*a) (c^3*b) = tenth D ν a b := by
  unfold tenth
  simp only [twistDelta hc, quadraticTwist D quad hc]
  rw [(traceTwist (curveTrace D ν a b) (weight D R) (ν c) (quad.unit c hc) 5).1]
theorem tenthZero (D : Grid I) (ν : I → R) : tenth D ν 0 0 = 0 := by
  unfold tenth
  rw [ite_eq_left (show delta (0:I) 0 = 0 by unfold delta; grind)]
theorem modelSum (D : Grid I) {ν : I → R} (quad : Quadratic ν) :
    sigma D.points (fun a => sigma D.points (fun b => tenth D ν a b)) =
      mass (nz D) R * sigma D.points (fun x => tenth D ν x x) +
      sigma (nz D) (fun x => tenth D ν x 0 + tenth D ν 0 x) :=
  diagonalSum D _ (tenthZero D ν) (fun _ hc x => tenthTwist D quad hc x x)
end R28Linear
namespace R28Linear
variable {I R A : Type} [Field I] [Field R] [Field A] [DecidableEq I] [LinearOrder R]
def Hasse (D : Grid I) (ν : I → R) : Prop :=
  ∀ a b, delta a b ≠ 0 → (curveTrace D ν a b)^2 ≤ 4 * weight D R
namespace StarModel
variable (M : StarModel A R)
def Fixed : Prop := ∀ x : R, M.star (M.emb x) = M.emb x
def diagonalCurve (D : Grid I) (ν : I → R) (x : I) := M.emb (tenth D ν x x)
def TraceFormula (D : Grid I) (ν : I → R) (a b : A) : Prop :=
  M.emb (sigma D.points (fun x => sigma D.points (fun y => tenth D ν x y))) =
    mass (nz D) A * (0 - 1 - a - b)
def axis (D : Grid I) (ν : I → R) (x : I) := M.emb (0 - 1 - tenth D ν x 0 - tenth D ν 0 x)
theorem axisMean (D : Grid I) {ν : I → R} (quad : Quadratic ν) {a b : A}
    (tr : M.TraceFormula D ν a b) :
    mass (nz D) A * (sigma D.points (M.diagonalCurve D ν) + a + b) =
      sigma (nz D) (M.axis D ν) := by
  unfold TraceFormula at tr
  have e : M.emb (mass (nz D) R) = mass (nz D) A := by simp only [mass, M.embSigma, M.emb1]
  rw [modelSum D quad, M.embAdd, M.embMul, e, M.embSigma, M.embSigma] at tr
  simp only [M.embAdd, sAdd] at tr
  unfold diagonalCurve axis
  simp only [M.embSub, M.emb0, M.emb1, sSub, sZero]
  unfold mass at *
  grind
variable [IsStrictOrderedRing R]
omit [DecidableEq I] in
theorem weightAtLeast (D : Grid I) : (1:R) ≤ weight D R :=
  sPoint D.points (fun _ => 1) (fun _ => zero_le_one) 0 (D.full 0)
theorem tenthSmall (D : Grid I) {ν : I → R} (ht : Hasse D ν) (a b : I) :
    Within (tenth D ν a b) (11 * (weight D R)^5) := by
  unfold tenth
  split
  next =>
    have h := mul_nonneg (show (0:R) ≤ 11 by norm_num) (powNN (weightPos D) 5)
    unfold Within
    grind
  next h => exact tenthHasse (weightPos D) (ht a b h)
theorem axisSmall (fixed : M.Fixed) (D : Grid I) {ν : I → R} (ht : Hasse D ν) (x : I) :
    M.sq (M.axis D ν x) ≤ (23 * (weight D R)^5)^2 := by
  unfold axis
  rw [M.realSquare _ (fixed _)]
  apply withinSq
  have one : 1 ≤ (weight D R)^5 := by
    have h := powMono zero_le_one (weightAtLeast (R := R) D) 5
    rw [show (1:R)^5=1 by grind] at h
    exact h
  obtain ⟨h1,h2⟩ := tenthSmall D ht x 0
  obtain ⟨h3,h4⟩ := tenthSmall D ht 0 x
  unfold Within
  constructor <;> grind
theorem diagonalError (fixed : M.Fixed) (D : Grid I) {ν : I → R} (quad : Quadratic ν)
    (ht : Hasse D ν) {a b : A} (tr : M.TraceFormula D ν a b) :
    M.sq (sigma D.points (M.diagonalCurve D ν) + a + b) ≤ 23^2 * (weight D R)^10 := by
  have hn := (memNZ D 1).mpr (Ne.symm zero_ne_one)
  have h := M.meanBound hn (fun x _ => M.axisSmall fixed D ht x) (M.axisMean D quad tr)
  rw [mul_pow, ← powerProduct (weight D R)] at h
  exact h
end StarModel
end R28Linear
namespace R28Linear
variable {I R A : Type} [Field I] [Field R] [Field A] [DecidableEq I]
theorem nzWeight (D : Grid I) : mass (nz D) R = weight D R - 1 := by
  unfold weight mass
  rw [sSplit]
  grind
namespace StarModel
variable [LinearOrder R] (M : StarModel A R)
end StarModel
end R28Linear
namespace R28Linear
variable {I A R : Type} [Field I] [Field A]
variable [DecidableEq I]
namespace StarModel
variable [CommRing R] [LinearOrder R] (M : StarModel A R) {χ : I → A}
variable [IsStrictOrderedRing R]
end StarModel
end R28Linear
namespace R28Linear
variable {A R : Type} [Field A] [Field R] [LinearOrder R]
namespace StarModel
variable (M : StarModel A R)
variable [IsStrictOrderedRing R]
end StarModel
end R28Linear
namespace R28Linear.StarModel
variable {R A : Type} [Field A] [Field R] [LinearOrder R] (M : StarModel A R)
    [IsStrictOrderedRing R]
variable {I : Type} [Field I] [DecidableEq I]
end R28Linear.StarModel
end

-- R30Block
section
namespace R28Linear
variable {I J A R : Type} [Field I] [Field A]
def Spans (P : J → J → I) : Prop :=
  ∀ i j, j ≠ i → ∀ a : I, ∃ g : J → J,
    (∀ u v, g u = g v → u = v) ∧ (∀ v, ∃ u, g u = v) ∧
      ∀ x, -(P (g x) i) + P (g x) j = a + (-P x i + P x j)
def blockKernel (P : J → J → I) (χ : I → A) (b : I) (x y : J) : A :=
  χ (b * P x y)
def blockChain (D : Grid J) (P : J → J → I) (χ : I → A) (f : I → J → I)
    (b : I) : Nat → J → A
  | 0 => fun _ => 1
  | k+1 => transform D (blockKernel P χ b) fun x => χ (f b x) * blockChain D P χ f b k x
variable [DecidableEq I]
def amplified (G : Grid I) (D : Grid J) (P : J → J → I) (χ : I → A) (f : I → J → I)
    (u : I → I) (start : J) (k : Nat) :=
  sigma G.points fun b => if b = 0 then 0 else χ (u b) * blockChain D P χ f b k start
namespace StarModel
variable [CommRing R] [LinearOrder R] (M : StarModel A R) {χ : I → A} [DecidableEq J]
omit [DecidableEq I] in
theorem blockOrth (D : Grid J) (e : Additive M χ) {P : J → J → I} (hp : Spans P)
    {b : I} (hb : b ≠ 0) : M.Orth D (blockKernel P χ b) := by
  have e' := M.charScale e hb
  let t : I → A := fun z => χ (b*z)
  intro i j
  have step (x : J) :
      M.star (blockKernel P χ b x i) * blockKernel P χ b x j =
        t (-P x i + P x j) := by
    change M.star (t (P x i)) * t (P x j) = _
    have et : Additive M t := e'
    rw [← et.neg,← et.plus]
  simp only [step]
  have et : Additive M t := e'
  by_cases eq : j = i
  · subst j
    rw [ite_eq_left rfl]
    simp only [show ∀ z : I, -z+z=0 from fun z => by grind,et.atZero,weight,M.embSigma,M.emb1]
  rw [ite_eq_right eq]
  obtain ⟨a,ha⟩ := et.nontriv
  obtain ⟨g,inj,sur,tr⟩ := hp i j eq a
  let v (x : J) := t (-P x i + P x j)
  have h := replaceIndex D g inj sur v
  change sigma D.points v = 0
  have c : t a * sigma D.points v = sigma D.points v := by
    rw [← sLeft]
    refine Eq.trans ?_ h
    apply congrArg (sigma D.points)
    funext x
    dsimp only [v]
    rw [tr,et.plus a]
  have n : t a - 1 ≠ 0 := by grind
  have eq' : (t a - 1) * sigma D.points v = 0 := by grind
  calc
    _ = ((t a - 1)⁻¹ * (t a - 1)) * sigma D.points v := by
      rw [inv_mul_cancel₀ n, one_mul]
    _ = 0 := by rw [mul_assoc,eq',mul_zero]
variable [IsStrictOrderedRing R]
omit [DecidableEq I] in
theorem blockBound (D : Grid J) (e : Additive M χ) {P : J → J → I} (hp : Spans P)
    (f : I → J → I) {b : I} (hb : b ≠ 0) (k : Nat) :
    M.energy D (blockChain D P χ f b k) ≤ (weight D R)^k * weight D R := by
  induction k with
  | zero =>
    rw [blockChain,pow_zero,one_mul,M.energyOne]
  | succ k ih =>
    have hv (x : J) : M.sq (χ (f b x)) ≤ 1 := le_of_eq (M.charSq e _)
    have hq : 0 ≤ weight D R := weightPos D
    rw [blockChain,M.parseval D _ (M.blockOrth D e hp hb),pow_succ]
    apply le_trans (mul_le_mul_of_nonneg_left (M.energyMul D _ _ hv) hq)
    rw [one_mul]
    exact le_trans (mul_le_mul_of_nonneg_left ih hq) (le_of_eq (by grind))
theorem amplifiedBound (G : Grid I) (D : Grid J) (e : Additive M χ)
    {P : J → J → I} (hp : Spans P) (f : I → J → I)
    (u : I → I) (start : J) (k : Nat) (dim : Nat) (size : weight D R = (weight G R)^dim) :
    M.sq (amplified G D P χ f u start k) ≤ (weight G R)^(dim*k+(dim+2)) := by
  have hv : 0 ≤ weight D R := weightPos D
  have hg : 0 ≤ weight G R := weightPos G
  have step (b : I) :
      M.sq (if b = 0 then 0 else χ (u b) * blockChain D P χ f b k start) ≤
        (weight D R)^k * weight D R := by
    by_cases hb : b = 0
    · rw [ite_eq_left hb,M.sqZero]
      exact mul_nonneg (powNN hv k) hv
    rw [ite_eq_right hb,M.sqMul,M.charSq e,one_mul]
    exact le_trans (M.energyAt _ _ _) (M.blockBound D e hp f hb k)
  apply le_trans (M.sumSq G e _)
  apply le_trans (mul_le_mul_of_nonneg_left (M.energyBound G _ step) hg)
  rw [size,pow_add,pow_add,powerProduct]
  exact le_of_eq (by grind)
end StarModel
end R28Linear
end

-- R30Dot
section
namespace R28Linear
variable {I : Type} [Field I]
def blockDot : (n : Nat) → (Fin n → I) → (Fin n → I) → I
  | 0, _, _ => 0
  | n+1, x, y => x 0*y 0 +
      blockDot n (fun i => x i.succ) (fun i => y i.succ)
theorem blockDotAdd {n : Nat} (x y z : Fin n → I) :
    blockDot n (fun j => x j + y j) z = blockDot n x z + blockDot n y z := by
  induction n with
  | zero => simp [blockDot]
  | succ n ih =>
    rw [blockDot, blockDot, blockDot,
      ih (fun i => x i.succ) (fun i => y i.succ)]
    grind
theorem blockDotZero (n : Nat) (x : Fin n → I) :
    blockDot n (fun _ => 0) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blockDot,ih]
    grind
theorem blockVector {n : Nat} (i j : Fin n → I) (neq : j ≠ i) (a : I) :
    ∃ z : Fin n → I, -blockDot n z i + blockDot n z j = a := by
  induction n with
  | zero => exact False.elim (neq (funext fun u => Fin.elim0 u))
  | succ n ih =>
    by_cases h : j 0 = i 0
    · have ht : (fun u : Fin n => j u.succ) ≠ (fun u : Fin n => i u.succ) := by
        intro e
        apply neq
        funext k
        cases k using Fin.cases with
        | zero => exact h
        | succ u => exact congrFun e u
      obtain ⟨z,hz⟩ := ih _ _ ht
      refine ⟨Fin.cases 0 z,?_⟩
      rw [blockDot,blockDot]
      change -(0*i 0+blockDot n z (fun u => i u.succ)) +
        (0*j 0+blockDot n z (fun u => j u.succ)) = a
      grind
    · let x := a * (j 0 - i 0)⁻¹
      refine ⟨Fin.cases x (fun _ => 0),?_⟩
      rw [blockDot,blockDot]
      change -(x*i 0+blockDot n (fun _ => 0) (fun u => i u.succ)) +
        (x*j 0+blockDot n (fun _ => 0) (fun u => j u.succ)) = a
      rw [blockDotZero,blockDotZero]
      have hi := inv_mul_cancel₀ (show j 0 - i 0 ≠ 0 by grind)
      dsimp only [x]
      grind
theorem blockDotSpans (n : Nat) : Spans (blockDot (I:=I) n) := by
  intro i j ne a
  obtain ⟨z,hz⟩ := blockVector i j ne a
  refine ⟨fun x k => z k + x k, ?_, ?_, ?_⟩
  · intro u v he
    funext k
    have e : z k + u k = z k + v k := congrFun he k
    grind
  · intro v
    refine ⟨fun k => v k - z k,?_⟩
    funext k
    change z k + (v k - z k) = v k
    grind
  · intro x
    rw [blockDotAdd,blockDotAdd]
    grind
end R28Linear
end

-- R30Grid
section
namespace R28Linear
variable {I J A : Type}
def unshiftVector {n : Nat} (x : I) (t : Fin n → I) : Fin (n+1) → I :=
  Fin.cases x t
def vectorRows {n : Nat} (s : List I) (t : List (Fin n → I)) :=
  s.flatMap fun x => t.map (unshiftVector x)
theorem vectorNodup {n : Nat} (s : List I) (t : List (Fin n → I))
    (hs : s.Nodup) (ht : t.Nodup) : (vectorRows s t).Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons x s ih =>
    rw [List.nodup_cons] at hs
    change (t.map (unshiftVector x) ++ vectorRows s t).Nodup
    rw [List.Nodup, List.pairwise_append]
    refine ⟨noDups _ _ ?_ ht, ih hs.2, ?_⟩
    · intro a b h
      funext i
      exact congrFun h i.succ
    · intro a ha b hb e
      obtain ⟨u,_,hu⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨v,_,hv⟩ := List.mem_map.mp hb
      have eq : unshiftVector x u = unshiftVector y v := hu.trans (e.trans hv.symm)
      have he : x = y := congrFun eq 0
      exact hs.1 (he.symm ▸ hy)
def vectorGrid (D : Grid I) : (n : Nat) → Grid (Fin n → I)
  | 0 => ⟨[fun i => Fin.elim0 i], by simp, by
             intro x
             exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)⟩
  | n+1 =>
    let t := vectorGrid D n
    ⟨vectorRows D.points t.points,vectorNodup _ _ D.nodup t.nodup,by
      intro x
      refine List.mem_flatMap.mpr ⟨x 0,D.full (x 0),List.mem_map.mpr ?_⟩
      refine ⟨fun i => x i.succ,t.full _,?_⟩
      funext k
      cases k using Fin.cases <;> rfl⟩
theorem sigmaConcat [CommRing A] (s t : List I) (f : I → A) :
    sigma (s++t) f = sigma s f + sigma t f := by
  induction s with
  | nil => simp [sigma,zero_add]
  | cons i s ih => rw [List.cons_append,sCons,sCons,ih]; grind
theorem sumRows [CommRing A] {n : Nat} (s : List I) (t : List (Fin n → I))
    (f : (Fin (n+1) → I) → A) :
    sigma (vectorRows s t) f =
      sigma s (fun x => sigma t (fun v => f (unshiftVector x v))) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    change sigma (t.map (unshiftVector x) ++ vectorRows s t) f = _
    rw [sigmaConcat,ih,sCons,← sMap]
theorem vectorSize [CommRing A] (D : Grid I) (n : Nat) :
    weight (vectorGrid D n) A = (weight D A)^n := by
  induction n with
  | zero => simp [weight,vectorGrid,sigma,pow_zero,add_zero]
  | succ n ih =>
    change sigma (vectorRows D.points (vectorGrid D n).points) (fun _ => (1:A)) = _
    rw [sumRows,sConst,pow_succ,← ih]
    exact mul_comm _ _
end R28Linear
end

-- R30Count
section
open R28Linear
noncomputable section
namespace R33
variable {I J R : Type}
def rect (D : Grid I) (G : Grid J) : Grid (I × J) where
  points := D.points.flatMap fun x => G.points.map (Prod.mk x)
  nodup := by
    have aux (s : List I) (hs : s.Nodup) :
        (s.flatMap fun x => G.points.map (Prod.mk x)).Nodup := by
      induction s with
      | nil => exact List.nodup_nil
      | cons x s ih =>
        rw [List.nodup_cons] at hs
        rw [List.flatMap_cons,List.Nodup,List.pairwise_append]
        refine ⟨noDups _ _ (by intro a b h; exact congrArg Prod.snd h) G.nodup,ih hs.2,?_⟩
        intro a ha b hb eq
        obtain ⟨u,_,hu⟩ := List.mem_map.mp ha
        obtain ⟨y,hy,hy'⟩ := List.mem_flatMap.mp hb
        obtain ⟨v,_,hv⟩ := List.mem_map.mp hy'
        have he : x = y := congrArg Prod.fst (hu.trans (eq.trans hv.symm))
        exact hs.1 (he.symm ▸ hy)
    exact aux _ D.nodup
  full x := List.mem_flatMap.mpr ⟨x.1,D.full _,List.mem_map.mpr ⟨x.2,G.full _,rfl⟩⟩
variable [CommRing R]
def mask (p : Prop) (a : R) : R := by
  classical
  exact if p then a else 0
def tally (D : Grid I) (p : I → Prop) (R : Type) [CommRing R] : R :=
  sigma D.points fun x => mask (p x) 1
theorem rectSum (D : Grid I) (G : Grid J) (f : I × J → R) :
    sigma (rect D G).points f = sigma D.points fun x => sigma G.points fun y => f (x,y) := by
  change sigma (D.points.flatMap fun x => G.points.map (Prod.mk x)) f = _
  induction D.points with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,sigmaConcat,ih,sCons,← sMap]
theorem hold (l : List I) (p : Prop) (f : I → R) :
    sigma l (fun i => mask p (f i)) = mask p (sigma l f) := by
  by_cases h : p <;> simp [mask,h,sZero]
theorem mask_and (p q : Prop) (a : R) :
    mask (p ∧ q) a = mask p (mask q a) := by
  unfold mask
  split <;> split <;> grind
theorem mask_ext {p q : Prop} (e : p ↔ q) {a b : R} (ha : p → a = b) :
    mask p a = mask q b := by
  by_cases h : p
  · simp [mask,h,e.mp h,ha h]
  · simp [mask,h,mt e.mpr h]
theorem only (D : Grid I) (a : I) (w : I → R) :
    sigma D.points (fun x => mask (x = a) (w x)) = w a := by
  classical
  rw [← sPick D a (w a)]
  apply congrArg (sigma D.points)
  funext x
  by_cases h : x = a <;> simp [mask,h]
theorem biject (D : Grid I) (G : Grid J) (p : I → Prop) (q : J → Prop)
    (f : I → J) (g : J → I)
    (hf : ∀ x, p x → q (f x) ∧ g (f x) = x)
    (hg : ∀ y, q y → p (g y) ∧ f (g y) = y) :
    tally D p R = tally G q R := by
  have h (x : I) (y : J) :
      mask (y = f x) (mask (p x) (1:R)) =
        mask (x = g y) (mask (q y) (1:R)) := by
    rw [← mask_and,← mask_and]
    apply mask_ext _ (fun _ => rfl)
    constructor
    · rintro ⟨rfl,hx⟩
      exact ⟨(hf x hx).2.symm,(hf x hx).1⟩
    · rintro ⟨rfl,hy⟩
      exact ⟨(hg y hy).2.symm,(hg y hy).1⟩
  calc
    tally D p R = sigma D.points (fun x => sigma G.points fun y =>
        mask (y = f x) (mask (p x) (1:R))) := by
      simp only [only,tally]
    _ = tally G q R := by
      rw [sSwap]
      simp only [h,only,tally]
theorem zeroRoots [Field I] {x : I} (h : x^2 = 0) : x = 0 := by
  by_cases e : x = 0
  · exact e
  exact False.elim (prodNZ e e (by grind))
theorem twoRoots [Field I] {x y : I} :
    x^2 = y^2 ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    by_cases a : x-y = 0
    · exact .inl (by grind)
    by_cases b : x+y = 0
    · exact .inr (by grind)
    exact False.elim (prodNZ a b (by grind))
  · rintro (rfl|rfl) <;> grind
theorem rootSum [Field I] (D : Grid I) (two : (2:I) ≠ 0)
    {a : I} (na : a ≠ 0) (w : I → R) :
    sigma D.points (fun x => mask (x^2 = a^2) (w x)) = w a + w (-a) := by
  have ne : a ≠ -a := by intro h; exact prodNZ two na (by grind)
  have split (x : I) : mask (x^2 = a^2) (w x) =
      mask (x = a) (w x) + mask (x = -a) (w x) := by
    rw [twoRoots]
    by_cases u : x = a
    · subst x; simp [mask,ne,add_zero]
    unfold mask
    split <;> split <;> grind
  simp only [split,sAdd,only]
end R33
end
end

-- R30Residue
section
open R28Linear
noncomputable section
namespace R33
variable {I R : Type} [Field I] [Field R] {D : Grid I} {ν : I → R}
structure RootChar (D : Grid I) (ν : I → R) : Prop extends Quadratic ν where
  roots : ∀ a : I, tally D (fun x => x^2 = a) R = 1 + ν a
def residues (d a b : I) (x : I × I) : Prop :=
  2*x.1*x.2 = a ∧ d*x.1^2 + x.2^2 = b
def count (D : Grid I) (R : Type) [Field R] (d a b : I) :=
  tally (rect D D) (residues d a b) R
def correction (D : Grid I) (ν : I → R) (d a b : I) :=
  sigma D.points fun x => mask (x^2 = d) (ν (b + a*x))
def expected (D : Grid I) (ν : I → R) (d a b : I) :=
  1 + ν (b^2-d*a^2) + correction D ν d a b - mask (d = 0) 1
theorem solve {x : I} (h : x ≠ 0) (y : I) : x * (x⁻¹ * y) = y := by
  rw [← mul_assoc,mul_inv_cancel₀ h,one_mul]
theorem cancel {x y z : I} (h : x ≠ 0) (eq : x*y = x*z) : y = z := by
  have r := congrArg (fun a => x⁻¹ * a) eq
  simp only [← mul_assoc, inv_mul_cancel₀ h, one_mul] at r
  exact r
theorem correction_zero (D : Grid I) (ν : I → R) (a b : I) :
    correction D ν 0 a b = ν b := by
  have e (x : I) : mask (x^2 = 0) (ν (b + a*x)) = mask (x = 0) (ν b) := by
    apply mask_ext ⟨zeroRoots,by intro h; grind⟩
    intro h; have := zeroRoots h; grind
  simp only [correction,e,only]
theorem repeated (Q : RootChar D ν) (two : (2:I) ≠ 0)
    {a b : I} (nd : a = 0 → b ≠ 0) :
    count D R 0 a b = expected D ν 0 a b := by
  unfold expected
  rw [correction_zero]
  by_cases hb : b = 0
  · subst b
    have na := fun e => nd e rfl
    have vanish (z : I × I) : ¬residues 0 a 0 z := by
      rintro ⟨h,g⟩
      have := zeroRoots (x := z.2) (by grind)
      exact na (by grind)
    simp only [count,tally,mask,vanish,ite_false,sZero,ite_true]
    rw [show (0:I)^2 - 0*a^2 = 0 by grind,Q.zero]
    grind
  have eq : count D R 0 a b = tally D (fun x => x^2 = b) R := by
    apply biject _ _ _ _ Prod.snd (fun y => ((2*y)⁻¹*a,y))
    · rintro ⟨x,y⟩ ⟨h,g⟩
      change 2*x*y = a at h
      change 0*x^2 + y^2 = b at g
      have hy : y ≠ 0 := by intro e; apply hb; grind
      have nz := prodNZ two hy
      have v : (2*y)⁻¹*a = x := cancel nz ((solve nz a).trans (by grind))
      exact ⟨by change y^2 = b; grind, Prod.ext v rfl⟩
    · intro y hy
      have nz := prodNZ two (show y ≠ 0 by intro e; apply hb; grind)
      have s := solve nz a
      change (2*((2*y)⁻¹*a)*y = a ∧ 0*((2*y)⁻¹*a)^2 + y^2 = b) ∧ y = y
      grind
  rw [eq,Q.roots,show b^2 - 0*a^2 = b*b by grind,Q.mul]
  have h := Q.unit b hb
  simp only [mask,ite_true]
  grind
theorem split_count (Q : RootChar D ν) (two : (2:I) ≠ 0)
    {v : I} (hv : v ≠ 0) (a b : I) :
    count D R (v^2) a b = expected D ν (v^2) a b := by
  have u := prodNZ two hv
  let f : I × I → I × I := fun z => (z.2 + v*z.1,z.2 - v*z.1)
  let g : I × I → I × I := fun z => ((2*v)⁻¹*(z.1-z.2), (2:I)⁻¹*(z.1+z.2))
  let p : I × I → Prop := fun z => z.1^2 = b + a*v ∧ z.2^2 = b + a*(-v)
  have proj (z : I × I) : p (f z) ↔ residues (v^2) a b z := by
    change ((z.2+v*z.1)^2=b+a*v ∧ (z.2-v*z.1)^2=b+a*(-v)) ↔
      (2*z.1*z.2=a ∧ v^2*z.1^2+z.2^2=b)
    constructor
    · rintro ⟨e,h⟩
      exact ⟨cancel u (by grind),cancel two (by grind)⟩
    · rintro ⟨e,h⟩; constructor <;> grind
  have back (z) : g (f z) = z := by
    apply Prod.ext
    · apply cancel u
      change 2*v*((2*v)⁻¹*((z.2+v*z.1)-(z.2-v*z.1))) = _
      rw [solve u]; grind
    · apply cancel two
      change 2*((2:I)⁻¹*((z.2+v*z.1)+(z.2-v*z.1))) = _
      rw [solve two]; grind
  have forth (z) : f (g z) = z := by
    have h : 2*v*(g z).1 = z.1-z.2 := solve u _
    have k : 2*(g z).2 = z.1+z.2 := solve two _
    apply Prod.ext
    · change (g z).2+v*(g z).1 = z.1
      apply cancel two; grind
    · change (g z).2-v*(g z).1 = z.2
      apply cancel two; grind
  have e : count D R (v^2) a b = tally (rect D D) p R := by
    apply biject _ _ _ _ f g
    · exact fun z hz => ⟨(proj z).mpr hz,back z⟩
    · exact fun z hz => ⟨(proj _).mp ((forth z).symm ▸ hz),forth z⟩
  have product (x y : I) : mask (x^2 = b+a*v ∧ y^2 = b+a*(-v)) (1:R) =
      mask (x^2 = b+a*v) 1 * mask (y^2 = b+a*(-v)) 1 := by
    unfold mask
    split <;> split <;> split <;> grind
  rw [e]
  unfold tally
  rw [rectSum]
  simp only [p,product,sLeft,sRight]
  change tally D (fun x => x^2 = b+a*v) R * tally D (fun x => x^2 = b+a*(-v)) R = _
  unfold expected correction
  rw [Q.roots,Q.roots,rootSum D two hv,show b^2-v^2*a^2 = (b+a*v)*(b+a*(-v)) by grind,Q.mul]
  rw [show mask (v^2=0) (1:R) = 0 from ite_eq_right (fun h => hv (zeroRoots h))]
  grind
end R33
end
end

-- R30Inert
section
open R28Linear
noncomputable section
namespace R33
variable {I R : Type} [Field I] [Field R] {D : Grid I} {ν : I → R}
theorem nonresidue (Q : RootChar D ν) {d : I} (h : ∀ x : I, x^2 ≠ d) : ν d = -1 := by
  have eq := Q.roots d
  simp only [tally,mask,h,ite_false,sZero] at eq
  grind
theorem correction_inert (D : Grid I) (ν : I → R) {d : I} (a b : I)
    (h : ∀ x : I, x^2 ≠ d) : correction D ν d a b = 0 := by
  simp only [correction,mask,h,ite_false,sZero]
theorem nonroot_ne_zero {d : I} (h : ∀ x : I, x^2 ≠ d) : d ≠ 0 := by
  intro e
  exact h 0 (by grind)
theorem inert_none (Q : RootChar D ν) (two : (2:I) ≠ 0)
    {d : I} (h : ∀ x : I, x^2 ≠ d) (b : I) :
    count D R d 0 b = expected D ν d 0 b := by
  have dn := nonroot_ne_zero h
  have hr (x y : I) : mask (residues d 0 b (x,y)) (1:R) =
      mask (x = 0) (mask (y^2=b) 1) + mask (y = 0) (mask (x^2=d⁻¹*b) 1) -
        mask (x = 0) (mask (y = 0) (mask (b = 0) 1)) := by
    have hv : x^2 = d⁻¹*b ↔ d*x^2 = b :=
      ⟨fun e => e.symm ▸ solve dn b,fun e => cancel dn (e.trans (solve dn b).symm)⟩
    have hz : 2*x*y = 0 → x = 0 ∨ y = 0 := by
      intro e
      by_cases u : x = 0
      · exact .inl u
      by_cases v : y = 0
      · exact .inr v
      exact False.elim (prodNZ (prodNZ two u) v e)
    unfold residues mask
    simp only [hv]
    by_cases ux : x = 0
    · subst x
      by_cases uy : y = 0
      · subst y
        by_cases hb : b = 0 <;> grind
      grind
    by_cases uy : y = 0
    · subst y; grind
    grind
  have eq : count D R d 0 b =
      tally D (fun y => y^2=b) R + tally D (fun x => x^2=d⁻¹*b) R - mask (b=0) 1 := by
    unfold count tally
    rw [rectSum]
    simp only [hr,sSub,sAdd,hold,only]
  have ev := Q.mul d (d⁻¹*b)
  rw [solve dn,nonresidue Q h] at ev
  rw [eq,Q.roots,Q.roots,expected,correction_inert _ _ _ _ h,show b^2-d*0^2 = b*b by grind,
      Q.mul b b,show mask (d=0) (1:R)=0 from ite_eq_right dn]
  by_cases hb : b=0
  · have w := Q.zero
    simp only [mask,hb,ite_true]
    grind
  rw [show mask (b=0) (1:R)=0 from ite_eq_right hb]
  have f := Q.unit b hb
  grind
theorem inert_nonzero_bijection (D : Grid I) (two : (2:I) ≠ 0)
    {a d : I} (ha : a ≠ 0) (dn : d ≠ 0) (b : I) :
    count D R d a b =
      tally (rect D D) (fun z => z.1^2=b^2-d*a^2 ∧ z.2^2=(2:I)⁻¹*(b+z.1)) R := by
  apply biject _ _ _ _ (fun x => (2*x.2^2-b,x.2)) (fun z => ((2*z.2)⁻¹*a,z.2))
  · rintro ⟨x,y⟩ ⟨e,f⟩
    change 2*x*y=a at e
    change d*x^2+y^2=b at f
    have ny : y ≠ 0 := by intro g; apply ha; grind
    have nz := prodNZ two ny
    change ((2*y^2-b)^2=b^2-d*a^2 ∧ y^2=(2:I)⁻¹*(b+(2*y^2-b))) ∧ ((2*y)⁻¹*a,y)=(x,y)
    exact ⟨⟨by rw [← e,← f]; grind,cancel two (by rw [solve two];grind)⟩,
      Prod.ext (cancel nz ((solve nz a).trans (by grind))) rfl⟩
  · rintro ⟨t,y⟩ ⟨e,f⟩
    change t^2=b^2-d*a^2 at e
    change y^2=(2:I)⁻¹*(b+t) at f
    have h : 2*y^2=b+t := by rw [f,solve two]
    have ny : y ≠ 0 := by
      intro g
      exact prodNZ dn (prodNZ ha ha) (by grind)
    let c := (2*y)⁻¹*a
    have ey : 2*y*c=a := solve (prodNZ two ny) _
    change (2*c*y=a ∧ d*c^2+y^2=b) ∧ (2*y^2-b,y)=(t,y)
    refine ⟨⟨by grind,?_⟩,Prod.ext (by change 2*y^2-b=t;grind) rfl⟩
    have u : (2*y)*(2*y) ≠ 0 := prodNZ (prodNZ two ny) (prodNZ two ny)
    apply cancel u
    rw [← ey,show t=2*y^2-b by grind] at e
    grind
theorem inert_opposite (Q : RootChar D ν) (two : (2:I) ≠ 0)
    {a d : I} (ha : a ≠ 0) (h : ∀ x : I, x^2 ≠ d)
    (b t : I) (e : t^2=b^2-d*a^2) :
    ν ((2:I)⁻¹*(b+t)) + ν ((2:I)⁻¹*(b+ -t)) = 0 := by
  let x := (2:I)⁻¹*(b+t)
  let y := (2:I)⁻¹*(b+ -t)
  let w := (2:I)⁻¹*a
  have ex : 2*x=b+t := solve two _
  have ey : 2*y=b+ -t := solve two _
  have ew : 2*w=a := solve two _
  have eq : x*y=d*(w*w) := by
    apply cancel (prodNZ two two)
    rw [show 2*2*(x*y)=(2*x)*(2*y) by grind,show 2*2*(d*(w*w))=d*((2*w)*(2*w)) by grind,ex,ey,ew]
    grind
  have hw : w ≠ 0 := by intro g; apply ha;grind
  have hv := nonroot_ne_zero h
  have hx : x ≠ 0 := by
    intro g
    exact prodNZ hv (prodNZ hw hw) (by grind)
  have eqv := congrArg ν eq
  rw [Q.mul x y,Q.mul d,Q.mul w,nonresidue Q h] at eqv
  have k := Q.unit w hw
  have l := Q.unit x hx
  change ν x + ν y = 0
  grind
theorem inert_count (Q : RootChar D ν) (two : (2:I) ≠ 0) (r2 : (2:R) ≠ 0)
    {d : I} (h : ∀ x : I, x^2 ≠ d) (a b : I) :
    count D R d a b = expected D ν d a b := by
  by_cases ha : a = 0
  · subst a; exact inert_none Q two h b
  have hd := nonroot_ne_zero h
  let r := b^2-d*a^2
  let f (t : I) := mask (t^2=r) (ν ((2:I)⁻¹*(b+t)))
  have drop : sigma D.points f = 0 := by
    have z (t : I) : f t + f (-t) = 0 := by
      unfold f
      rw [show (-t)^2=t^2 by grind]
      by_cases e : t^2 = r
      · simp only [mask,e,ite_true]
        exact inert_opposite Q two ha h b t e
      simp [mask,e,add_zero]
    have s := congrArg (sigma D.points) (funext z)
    have o := replaceIndex D (fun t => -t) (by intro a b e;grind)
      (fun y => ⟨-y,by grind⟩) f
    rw [sAdd,o,sZero] at s
    apply cancel r2
    grind
  have arg (t : I) : sigma D.points
      (fun y => mask (t^2=r ∧ y^2=(2:I)⁻¹*(b+t)) (1:R)) =
      mask (t^2=r) (1:R) + f t := by
    simp only [mask_and,hold]
    change mask (t^2=r) (tally D (fun y => y^2=(2:I)⁻¹*(b+t)) R) = _
    rw [Q.roots]
    unfold f mask
    split <;> grind
  rw [inert_nonzero_bijection D two ha hd b,expected,correction_inert _ _ _ _ h,
    show mask (d=0) (1:R) = 0 from ite_eq_right hd]
  unfold tally
  rw [rectSum]
  change sigma D.points (fun t => sigma D.points (fun y => mask
    (t^2=r ∧ y^2=(2:I)⁻¹*(b+t)) (1:R))) = _
  simp only [arg,sAdd,drop]
  change tally D (fun t => t^2=r) R + 0 = _
  rw [Q.roots]
  grind
theorem residue_count (Q : RootChar D ν) (two : (2:I) ≠ 0) (r2 : (2:R) ≠ 0)
    (d a b : I) (nd : d = 0 → a = 0 → b ≠ 0) :
    count D R d a b = expected D ν d a b := by
  by_cases z : d = 0
  · subst d; exact repeated Q two (nd rfl)
  by_cases sq : ∃ x : I, x^2 = d
  · obtain ⟨x,rfl⟩ := sq
    exact split_count Q two (by intro g;apply z;grind) a b
  exact inert_count Q two r2 (fun x g => sq ⟨x,g⟩) a b
end R33
end
end

-- R30Cubic
section
open R28Linear
noncomputable section
namespace R33
variable {I R : Type} [Field I] [Field R] {D : Grid I} {ν : I → R}
def poly (s t x : I) := x^3+s*x+t
def lin (s u d : I) := 3*u^2+d+s
def con (s t u d : I) := poly s t u + 3*u*d
def res (s t u d : I) := (con s t u d)^2 - d*(lin s u d)^2
theorem regular {s t : I} (sep : delta s t ≠ 0) (u d : I) :
    d = 0 → lin s u d = 0 → con s t u d ≠ 0 := by
  intro hd ha hb
  unfold lin at ha
  unfold con poly at hb
  apply sep
  unfold delta
  have hs : s = -3*u^2 := by grind
  have ht : t = 2*u^3 := by grind
  rw [hs,ht]
  grind
theorem root_eval (s t u z : I) :
    con s t u (z^2) + lin s u (z^2)*z = poly s t (u+z) := by
  unfold con lin poly
  grind
theorem third_eval (s t u d c e : I) (h : 2*c*e=lin s u d) :
    (c*(c^2-3*u)+e)^2 = poly s t (c^2-2*u) ↔
    d*c^2+e^2 = con s t u d := by
  have id : (c*(c^2-3*u)+e)^2 - poly s t (c^2-2*u) =
      d*c^2+e^2 - con s t u d + (2*c*e-lin s u d)*(c^2-3*u) := by
    unfold con lin poly
    grind
  rw [h] at id
  grind
def third (v : (I × I) × (I × I)) : I × (I × I) :=
  let u := v.1.1
  let c := v.2.1
  let e := v.2.2
  (c^2-2*u, c, c*(c^2-3*u)+e)
def line (s : I) (w : I × (I × I)) : (I × I) × (I × I) :=
  let c := w.2.1
  let u := (2:I)⁻¹*(c^2-w.1)
  let e := w.2.2-c*(c^2-3*u)
  ((u,2*c*e-3*u^2-s),c,e)
def pairsOn (s t : I) (v : (I × I) × (I × I)) : Prop :=
  residues v.1.2 (lin s v.1.1 v.1.2) (con s t v.1.1 v.1.2) v.2
def linesOn (s t : I) (w : I × (I × I)) : Prop :=
  w.2.2^2 = poly s t w.1
theorem point_forward (two : (2:I) ≠ 0) (s t : I)
    (v : (I × I) × (I × I)) (h : pairsOn s t v) :
    linesOn s t (third v) ∧ line s (third v) = v := by
  obtain ⟨⟨u,d⟩,c,e⟩ := v
  change 2*c*e=lin s u d ∧ d*c^2+e^2=con s t u d at h
  refine ⟨(third_eval s t u d c e h.1).mpr h.2,?_⟩
  have hu : (2:I)⁻¹*(c^2-(c^2-2*u)) = u := cancel two ((solve two _).trans (by grind))
  have hd : 2*c*e-3*u^2-s=d := by have l := h.1; unfold lin at l;grind
  simp only [line,third,hu,show c*(c^2-3*u)+e-c*(c^2-3*u)=e by grind,hd]
theorem point_back (two : (2:I) ≠ 0) (s t : I)
    (v : I × (I × I)) (h : linesOn s t v) :
    pairsOn s t (line s v) ∧ third (line s v) = v := by
  obtain ⟨x,c,y⟩ := v
  change y^2=poly s t x at h
  let u := (2:I)⁻¹*(c^2-x)
  let e := y-c*(c^2-3*u)
  let d := 2*c*e-3*u^2-s
  have hx : c^2-2*u=x := by have z : 2*u=c^2-x := solve two _;grind
  have hy : c*(c^2-3*u)+e=y := by unfold e; grind
  have ha : 2*c*e = lin s u d := by unfold lin d;grind
  change (2*c*e=lin s u d ∧ d*c^2+e^2=con s t u d) ∧
    (c^2-2*u,c,c*(c^2-3*u)+e)=(x,c,y)
  exact ⟨⟨ha,(third_eval s t u d c e ha).mp (by rw [hx,hy,h])⟩,by rw [hx,hy]⟩
theorem incidence (Q : RootChar D ν) (two : (2:I) ≠ 0) (s t : I) :
    sigma D.points (fun u => sigma D.points fun d =>
      count D R d (lin s u d) (con s t u d)) =
      weight D R * sigma D.points (fun x => 1 + ν (poly s t x)) := by
  have h : tally (rect (rect D D) (rect D D)) (pairsOn s t) R =
      tally (rect D (rect D D)) (linesOn s t) R :=
    biject _ _ _ _ third (line s) (point_forward two s t) (point_back two s t)
  have eq (x : I) : sigma D.points (fun _ => sigma D.points
      (fun y => mask (y^2 = poly s t x) (1:R))) = weight D R * (1+ν (poly s t x)) := by
    rw [sConst]
    exact congrArg (fun z => weight D R * z) (Q.roots (poly s t x))
  unfold tally at h
  rw [rectSum,rectSum,rectSum] at h
  simp only [rectSum,linesOn,eq,sLeft] at h
  simpa only [count,tally,rectSum,pairsOn] using h
end R33
end
end

-- R30Double
section
open R28Linear
noncomputable section
namespace R33
variable {I R : Type} [Field I] [Field R] {D : Grid I} {ν : I → R}
def coefficientTwo (D : Grid I) (ν : I → R) (s t : I) :=
  sigma D.points (fun u => sigma D.points fun d => ν (res s t u d))
theorem correction_sum (D : Grid I) (ν : I → R) (s t u : I) :
    sigma D.points (fun d => correction D ν d (lin s u d) (con s t u d)) =
      sigma D.points fun x => ν (poly s t x) := by
  unfold correction
  rw [sSwap]
  have ht (z : I) :
      sigma D.points (fun d => mask (z^2=d) (ν (con s t u d + lin s u d*z))) =
      ν (poly s t (u+z)) := by
    have e (d : I) : mask (z^2=d) (ν (con s t u d + lin s u d*z)) =
        mask (d=z^2) (ν (poly s t (u+z))) := by
      apply mask_ext eq_comm
      rintro rfl
      rw [root_eval]
    simp only [e,only]
  simp only [ht]
  exact replaceIndex D (fun z => u+z) (by intro a b e;grind) (fun y => ⟨y-u,by grind⟩)
    (fun x => ν (poly s t x))
theorem resultant_second (Q : RootChar D ν) (two : (2:I) ≠ 0) (r2 : (2:R) ≠ 0)
    {s t : I} (sep : delta s t ≠ 0) :
    coefficientTwo D ν s t = weight D R := by
  have h := incidence Q two s t
  have cast (u d : I) :
      count D R d (lin s u d) (con s t u d) =
        1 + ν (res s t u d) + correction D ν d (lin s u d) (con s t u d) - mask (d=0) 1 :=
    residue_count Q two r2 _ _ _ (regular sep u d)
  have off : sigma D.points (fun d => mask (d=0) (1:R)) = 1 :=
    only D 0 (fun _ => 1)
  simp only [cast,sSub,sAdd,correction_sum,off] at h
  have z := sConst D.points (sigma D.points fun x => ν (poly s t x))
  have v := sConst D.points (weight D R)
  unfold coefficientTwo weight
  unfold weight at v h
  rw [v,z] at h
  clear cast off z v
  grind
theorem root_product (s t u z : I) :
    poly s t (u+z)*poly s t (u-z) = res s t u (z^2) := by
  have hn := root_eval s t u (-z)
  rw [show (-z)^2=z^2 by grind,show u+ -z=u-z by grind] at hn
  rw [← root_eval,← hn]
  unfold res
  grind
end R33
end
end

-- R30Sign
section
open R28Linear
noncomputable section
namespace R33
variable {I R : Type} [Field I]
def sq (x : I) : Prop := ∃ y, y^2=x
def sign (R : Type) [CommRing R] (x : I) : R := by
  classical
  exact if x=0 then 0 else if sq x then 1 else -1
theorem zero_sign [CommRing R] : sign R (0:I) = 0 := by simp [sign]
theorem pos_sign [CommRing R] {x : I} (h : x ≠ 0) (e : sq x) : sign R x = 1 := by
  simp [sign,h,e]
theorem neg_sign [CommRing R] {x : I} (h : x ≠ 0) (e : ¬ sq x) : sign R x = -1 := by
  simp [sign,h,e]
theorem sign_count [CommRing R] (D : Grid I) (two : (2:I) ≠ 0) (x : I) :
    tally D (fun y => y^2=x) R = 1 + sign R x := by
  by_cases z : x=0
  · subst x
    have e (y : I) : mask (y^2=0) (1:R) = mask (y=0) 1 :=
      mask_ext ⟨zeroRoots,by rintro rfl;grind⟩ (fun _ => rfl)
    simp only [tally,e,only,zero_sign,add_zero]
  by_cases s : sq x
  · rw [pos_sign z s]
    obtain ⟨y,rfl⟩ := s
    exact rootSum D two (by intro h;apply z;grind) (fun _ => 1)
  · have h (y : I) : y^2 ≠ x := fun e => s ⟨y,e⟩
    rw [neg_sign z s]
    simp only [tally,mask,h,ite_false,sZero]
    grind
theorem sum_sign [CommRing R] (D : Grid I) (two : (2:I) ≠ 0) :
    sigma D.points (sign R) = 0 := by
  have h : sigma D.points (fun y => tally D (fun x => x^2=y) R) =
      sigma D.points (fun _ => (1:R)) := by
    unfold tally
    rw [sSwap]
    apply congrArg (sigma D.points)
    funext x
    have eq (y : I) : mask (x^2=y) (1:R) = mask (y=x^2) 1 :=
      mask_ext eq_comm (fun _ => rfl)
    simp only [eq,only]
  simp only [sign_count D two,sAdd] at h
  grind
theorem undo_square {x y : I} (hy : y ≠ 0) (h : sq y) (p : sq (x*y)) : sq x := by
  obtain ⟨b,rfl⟩ := h
  obtain ⟨a,ha⟩ := p
  have nb : b ≠ 0 := fun e => hy (by grind)
  refine ⟨b⁻¹*a,cancel hy ?_⟩
  rw [show b^2*(b⁻¹*a)^2=(b*(b⁻¹*a))^2 by grind,solve nb]
  grind
theorem sign_pair (D : Grid I) (two : (2:I) ≠ 0) {x : I} (hx : x ≠ 0) (nx : ¬sq x)
    (y : I) : sign Int y + sign Int (x*y) = 0 := by
  let f (z : I) := (0:Int)-sign Int z - sign Int (x*z)
  have h (z : I) : 0 ≤ f z := by
    unfold f
    by_cases hz : z=0
    · subst z; rw [mul_zero,zero_sign];exact le_of_eq (by grind)
    by_cases s : sq z
    · have p : ¬sq (x*z) := fun a => nx (undo_square hz s a)
      rw [pos_sign hz s,neg_sign (prodNZ hx hz) p]
      decide
    rw [neg_sign hz s]
    by_cases p : sq (x*z)
    · rw [pos_sign (prodNZ hx hz) p]; decide
    rw [neg_sign (prodNZ hx hz) p];decide
  have eq := replaceIndex D (fun z => x*z) (fun _ _ e => cancel hx e)
    (fun z => ⟨x⁻¹*z,solve hx z⟩) (sign Int)
  have h0 : sigma D.points f = 0 := by
    simp only [f,sSub,sZero,eq,sum_sign D two]
    grind
  have b := sPoint D.points f h y (D.full y)
  rw [h0] at b
  have v := h y
  unfold f at b v
  omega
theorem sign_mul [CommRing R] (D : Grid I) (two : (2:I) ≠ 0) (x y : I) :
    sign R (x*y) = sign R x * sign R y := by
  by_cases hx : x = 0
  · subst x;rw [zero_mul,zero_sign,zero_mul]
  by_cases hy : y = 0
  · subst y; rw [mul_zero,zero_sign,mul_zero]
  have hxy := prodNZ hx hy
  by_cases sx : sq x
  · rw [pos_sign hx sx,one_mul]
    by_cases sy : sq y
    · have sp : sq (x*y) := by
        obtain ⟨a,rfl⟩ := sx
        obtain ⟨b,rfl⟩ := sy
        exact ⟨a*b,by grind⟩
      rw [pos_sign hxy sp,pos_sign hy sy]
    have np : ¬sq (x*y) := fun e => sy (undo_square hx sx (by rwa [mul_comm]))
    rw [neg_sign hxy np,neg_sign hy sy]
  rw [neg_sign hx sx]
  by_cases sy : sq y
  · rw [pos_sign hy sy,neg_sign hxy (fun a => sx (undo_square hy sy a))]
    grind
  have sp : sq (x*y) := by
    apply Classical.byContradiction
    intro np
    have v := sign_pair D two hx sx y
    rw [neg_sign hy sy,neg_sign hxy np] at v
    omega
  rw [pos_sign hxy sp,neg_sign hy sy]
  grind
theorem signed [Field R] (D : Grid I) (two : (2:I) ≠ 0) :
    RootChar D (sign R) := by
  refine ⟨⟨sign_mul D two,?_,zero_sign⟩,sign_count D two⟩
  intro x hx
  by_cases s : sq x
  · rw [pos_sign hx s]; grind
  rw [neg_sign hx s];grind
end R33
end
end

-- R30Gauss
section
open R28Linear
noncomputable section
namespace R33
variable {I R A : Type} [Field I] [Field A]
def quadGauss (D : Grid I) (χ : I → A) := sigma D.points fun y => χ (y^2)
theorem regroup (D : Grid I) (two : (2:I) ≠ 0) (f : I → A) :
    sigma D.points (fun y => f (y^2)) =
      sigma D.points f + sigma D.points (fun x => f x * sign A x) := by
  have q (y x : I) :
      mask (x=y^2) (f x) = f x * mask (y^2=x) (1:A) := by
    unfold mask
    split <;> split <;> grind
  have eq (x : I) : sigma D.points (fun y => f x * mask (y^2=x) (1:A)) =
      f x + f x * sign A x := by
    rw [sLeft]
    change f x * tally D (fun y => y^2=x) A = _
    rw [sign_count D two]
    grind
  calc
    _ = sigma D.points (fun y => sigma D.points fun x => mask (x=y^2) (f x)) := by
      simp only [only]
    _ = _ := by
      rw [sSwap]
      simp only [q,eq,sAdd]
variable [CommRing R] [LinearOrder R] {M : StarModel A R} {χ : I → A}
theorem gauss_formula (D : Grid I) (two : (2:I) ≠ 0) (e : Additive M χ) :
    quadGauss D χ = sigma D.points (fun x => χ x * sign A x) := by
  classical
  rw [quadGauss,regroup D two,M.charSum D e,zero_add]
theorem gauss_linear (D : Grid I) (two : (2:I) ≠ 0) (e : Additive M χ) (a : I) :
    sigma D.points (fun x => χ (a*x)*sign A x) = sign A a * quadGauss D χ := by
  classical
  by_cases ha : a=0
  · subst a
    simp only [zero_mul,e.atZero,one_mul,sum_sign D two,zero_sign]
  have eq (x : I) : χ (a*x)*sign A x = sign A a * (χ (a*x)*sign A (a*x)) := by
    rw [sign_mul D two]
    have h := (signed (R := A) D two).unit a ha
    grind
  rw [gauss_formula D two e,← sScale D ha (fun x => χ x*sign A x),← sLeft]
  exact congrArg (sigma D.points) (funext eq)
theorem additive_line (D : Grid I) (e : Additive M χ) (a : I) :
    sigma D.points (fun x => χ (a*x)) = mask (a=0) (weight D A) := by
  classical
  by_cases h : a=0
  · subst a; simp [mask,weight,zero_mul,e.atZero]
  rw [sScale D h,M.charSum D e]
  simp [mask,h]
theorem gauss_phase (D : Grid I) (two : (2:I) ≠ 0) (e : Additive M χ) (a : I) :
    sigma D.points (fun y => χ (a*y^2)) =
      mask (a=0) (weight D A) + sign A a * quadGauss D χ := by
  rw [regroup D two (fun x => χ (a*x)),additive_line D e,gauss_linear D two e]
theorem gauss_square (D : Grid I) (two : (2:I) ≠ 0) (e : Additive M χ) :
    quadGauss D χ ^ 2 = sign A (-1:I) * weight D A := by
  have inside (a : I) : χ a*sign A a*quadGauss D χ =
      sigma D.points (fun x => sign A x * χ ((1+x)*a)) := by
    rw [mul_assoc,← gauss_linear D two e,← sLeft]
    apply congrArg (sigma D.points)
    funext x
    rw [show (1+x)*a=a+a*x by grind,e.plus]
    grind
  have last (x : I) : sign A x*mask (1+x=0) (weight D A) =
      mask (x = -1) (sign A (-1:I) * weight D A) := by
    unfold mask;split <;> split <;> grind
  calc
    _ = sigma D.points (fun a => χ a*sign A a*quadGauss D χ) := by
      rw [sRight,← gauss_formula D two e]; grind
    _ = sigma D.points (fun x => sigma D.points (fun a => sign A x * χ ((1+x)*a))) := by
      simp only [inside]
      rw [sSwap]
    _ = _ := by simp only [sLeft,additive_line D e,last,only]
end R33
end
end

-- R30Phase
section
namespace R28Linear
variable {I J A R : Type} [Field I] [Field A]
def rowsPhase (P : J → J → I) (f : I → J → I) (t : I) :
    (k : Nat) → J → (Fin k → J) → I
  | 0, _, _ => 0
  | k+1, a, z => t*P a (z 0) + (f t (z 0) +
      rowsPhase P f t k (z 0) (fun i => z i.succ))
def coordinates : (k : Nat) → (Fin k → I) → I
  | 0, _ => 0
  | k+1, z => z 0 + coordinates k (fun i => z i.succ)
namespace StarModel
variable [CommRing R] [LinearOrder R] (M : StarModel A R) {χ : I → A}
theorem rowsPhaseTrace (D : Grid J) (e : Additive M χ)
    (P : J → J → I) (f : I → J → I) (t : I) (k : Nat) (a : J) :
    sigma (vectorGrid D k).points (fun z => χ (rowsPhase P f t k a z)) =
    blockChain D P χ f t k a := by
  induction k generalizing a with
  | zero =>
    simp [vectorGrid,sigma,rowsPhase,blockChain,e.atZero,add_zero]
  | succ k ih =>
    change sigma (vectorRows D.points (vectorGrid D k).points) _ = _
    rw [sumRows,blockChain,transform]
    apply congrArg (sigma D.points)
    funext x
    change sigma (vectorGrid D k).points (fun v =>
      χ (t * P a x + (f t x + rowsPhase P f t k x v))) =
      χ (t * P a x) * (χ (f t x) * blockChain D P χ f t k x)
    simp only [e.plus,sLeft,ih]
variable [DecidableEq I]
variable [IsStrictOrderedRing R]
end StarModel
end R28Linear
end

-- Twin
section
open R28Linear R33
noncomputable section
namespace R40
variable {I A : Type} [Field I] [Field A]
def twin (D : Grid I) (A : Type) [Field A] (s t z : I) :=
  sigma D.points fun u => sigma D.points fun v => sign A (res s t u (z * v^2))
theorem split_eval (D : Grid I) (two : (2:I) ≠ 0) (s t : I) :
    twin D A s t 1 = curveTrace D (sign A) s t ^ 2 := by
  let g (v : I × I) := (v.1 + v.2, v.1 - v.2)
  have inj : ∀ a b, g a = g b → a = b := by
    rintro ⟨u,v⟩ ⟨x,y⟩ he
    simp only [g,Prod.mk.injEq] at he
    exact Prod.ext (cancel two (by change 2*u=2*x;grind)) (cancel two (by change 2*v=2*y;grind))
  have sur : ∀ b, ∃ a, g a = b := by
    rintro ⟨u,v⟩
    refine ⟨((2:I)⁻¹*(u+v),(2:I)⁻¹*(u-v)),?_⟩
    dsimp only [g]
    apply Prod.ext <;> dsimp only <;> apply cancel two <;>
      grind [solve two (u+v),solve two (u-v)]
  let w (x : I) := sign A (poly s t x)
  have h := replaceIndex (rect D D) g inj sur (fun v => w v.1 * w v.2)
  rw [rectSum,rectSum] at h
  simp only [g,w,← sign_mul D two,root_product] at h
  unfold twin
  simp only [one_mul]
  rw [h]
  simp only [sign_mul D two,sLeft,sRight,poly]
  simp only [curveTrace,sSub,sZero]
  grind
theorem change_class (D : Grid I) (two : (2:I) ≠ 0)
    {z : I} (hz : z ≠ 0) (ns : ¬sq z) (f : I → A) :
    sigma D.points (fun v => f (v^2)) + sigma D.points (fun v => f (z*v^2)) =
      2 * sigma D.points f := by
  rw [regroup D two f,regroup D two (fun u => f (z*u)),sScale D hz f]
  have a := sScale D hz (fun u => f u * sign A u)
  simp only [sign_mul D two,neg_sign hz ns] at a
  have h (u : I) : f (z*u) * (-1 * sign A u) = 0 - f (z*u)*sign A u := by grind
  simp only [h,sSub,sZero] at a
  grind
theorem twin_sum (D : Grid I) (two : (2:I) ≠ 0)
    {z : I} (hz : z ≠ 0) (ns : ¬sq z) (s t : I) :
    twin D A s t 1 + twin D A s t z = 2 * coefficientTwo D (sign A) s t := by
  simp only [twin,one_mul,coefficientTwo]
  rw [← sAdd,← sLeft]
  exact congrArg (sigma D.points) (funext (fun u =>
    change_class D two hz ns (fun d => sign A (res s t u d))))
theorem nonsplit_eval (D : Grid I) (two : (2:I) ≠ 0) (a2 : (2:A) ≠ 0)
    {z : I} (hz : z ≠ 0) (ns : ¬sq z) {s t : I} (sep : delta s t ≠ 0) :
    0 - twin D A s t z = curveTrace D (sign A) s t ^ 2 - 2 * weight D A := by
  have h := twin_sum (A := A) D two hz ns s t
  rw [split_eval D two, resultant_second (signed D two) two a2 sep] at h
  grind
end R40
end
end

-- Weighted
section
open R28Linear R33
noncomputable section
namespace R40
variable {I R A : Type} [Field I] [Field A] [CommRing R] [LinearOrder R]
variable {M : StarModel A R} {χ : I → A}
def form (s t x u : I) := x^3 + s*x*u^4 + t*u^6
def gaussExt (D : Grid I) (χ : I → A) (z : I) :=
  sigma D.points fun u => sigma D.points fun v => χ (2 * (u^2+z*v^2))
theorem gaussExt_eq (D : Grid I) (two : (2:I) ≠ 0) (e : Additive M χ)
    {z : I} (hz : z ≠ 0) (ns : ¬sq z) :
    gaussExt D χ z = 0 - quadGauss D χ ^ 2 := by
  have h (u v : I) : χ (2 * (u^2+z*v^2)) = χ (2*u^2) * χ (2*z*v^2) := by
    rw [show 2 * (u^2+z*v^2) = 2*u^2+2*z*v^2 by grind,e.plus]
  unfold gaussExt
  simp only [h,sLeft,sRight]
  rw [gauss_phase D two e,gauss_phase D two e,sign_mul D two,neg_sign hz ns]
  have v := (signed (R:=A) D two).unit 2 two
  simp only [mask,two,prodNZ two hz,ite_false]
  grind
def firstPower (D : Grid I) (χ : I → A) (s t : I) :=
  sigma D.points fun x => sigma D.points fun a => χ (poly s t x*a)*sign A a
def nextPower (D : Grid I) (χ : I → A) (s t z : I) :=
  gaussExt D χ z * twin D A s t z
theorem firstPower_eq (D : Grid I) (two : (2:I) ≠ 0) (e : Additive M χ)
    (s t : I) : firstPower D χ s t = -quadGauss D χ * curveTrace D (sign A) s t := by
  simp only [firstPower,gauss_linear D two e,sRight,poly,curveTrace,sSub,sZero]
  grind
theorem nextPower_eq (D : Grid I) (two : (2:I) ≠ 0) (a2 : (2:A) ≠ 0) (e : Additive M χ)
    {z : I} (hz : z ≠ 0) (ns : ¬sq z) {s t : I} (sep : delta s t ≠ 0) :
    nextPower D χ s t z =
      quadGauss D χ ^ 2 * (curveTrace D (sign A) s t ^ 2 - 2*weight D A) := by
  rw [nextPower,gaussExt_eq D two e hz ns,← nonsplit_eval D two a2 hz ns sep]
  grind
end R40
end
end

-- TraceTen
section
open R28Linear R33
noncomputable section
namespace R40
variable {I R A : Type} [Field I] [Field A] [CommRing R] [LinearOrder R]
variable {M : StarModel A R} {χ : I → A}
def detFromTwo (a b : A) := (2:A)⁻¹*(a^2-b)
theorem det_eq (D : Grid I) (two : (2:I) ≠ 0) (a2 : (2:A) ≠ 0) (e : Additive M χ)
    {z : I} (hz : z ≠ 0) (ns : ¬sq z) {s t : I} (sep : delta s t ≠ 0) :
    detFromTwo (firstPower D χ s t) (nextPower D χ s t z) =
      quadGauss D χ ^ 2 * weight D A := by
  apply cancel a2
  rw [detFromTwo,solve a2,firstPower_eq D two e,nextPower_eq D two a2 e hz ns sep]
  grind
theorem scale_trace (a t q : A) (n : Nat) :
    symTrace (a*t) (a^2*q) n = a^n*symTrace t q n := by
  suffices pair : symTrace (a*t) (a^2*q) n = a^n*symTrace t q n ∧
      symTrace (a*t) (a^2*q) (n+1) = a^(n+1)*symTrace t q (n+1) from pair.1
  induction n with
  | zero =>
    constructor
    · rw [symTrace.eq_1,symTrace.eq_1,pow_zero,one_mul]
    · rw [pow_succ a 0,pow_zero,one_mul]
      rfl
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [symTrace.eq_3,symTrace.eq_3 t q,ih.1,ih.2,pow_succ a (n+1),pow_succ a n]
    grind
theorem gauss12 (D : Grid I) (two : (2:I) ≠ 0) (e : Additive M χ) :
    quadGauss D χ ^ 12 = weight D A ^ 6 := by
  have n : (-1:I) ≠ 0 := by
    intro h
    apply two
    grind
  have s := (signed (R:=A) D two).unit (-1) n
  have step : quadGauss D χ ^ 4 = weight D A ^ 2 := by
    rw [show quadGauss D χ ^ 4=(quadGauss D χ ^ 2)^2 by grind,gauss_square D two e]
    grind
  rw [show quadGauss D χ ^ 12=(quadGauss D χ ^ 4)^3 by grind,step]
  grind
def cutoff (D : Grid I) (χ : I → A) (d : I) :=
  sigma D.points fun a => χ (d*a) * sign A a
def traceTen (D : Grid I) (χ : I → A) (s t z : I) :=
  let a := firstPower D χ s t
  let b := nextPower D χ s t z
  cutoff D χ (delta s t) ^ 2 * symTrace a (detFromTwo a b) 10
theorem traceTen_eq [DecidableEq I] (D : Grid I) (two : (2:I) ≠ 0)
    (a2 : (2:A) ≠ 0) (e : Additive M χ) {z : I} (hz : z ≠ 0) (ns : ¬sq z) (s t : I) :
    traceTen D χ s t z = weight D A ^ 6 * tenth D (sign A) s t := by
  dsimp only [traceTen,cutoff]
  rw [gauss_linear D two e]
  by_cases sep : delta s t = 0
  · rw [tenth,ite_eq_left sep,sep,zero_sign]
    grind
  rw [tenth,ite_eq_right sep,det_eq D two a2 e hz ns sep,firstPower_eq D two e]
  have u := (signed (R := A) D two).unit (delta s t) sep
  have h : (sign A (delta s t) * quadGauss D χ)^2 = quadGauss D χ ^ 2 := by grind
  rw [h,show quadGauss D χ ^ 2 = (-quadGauss D χ)^2 by grind,scale_trace]
  rw [← gauss12 D two e]
  grind
end R40
end
end

-- Phase
section
open R28Linear R33
noncomputable section
namespace R40
variable {I A R : Type} [Field I] [Field A] [CommRing R] [LinearOrder R]
def phase (z : Fin 23 → I) :=
  let s := z 0
  delta s s * ((z 1)^2 + (z 2)^2) + coordinates 10 fun i =>
    form s s (z ⟨2*i.val+3,by omega⟩) (z ⟨2*i.val+4,by omega⟩)
def perturb (b : I) (z : Fin 23 → I) :=
  phase z + b * coordinates 23 (fun i => (z i)^18)
def liftPhase (k : Nat) (b : I) (z : Fin k → Fin 23 → I) :=
  b^7 + rowsPhase (blockDot 23) perturb b k (fun _ => 0) z
def moment [DecidableEq I] (D : Grid I) (χ : I → A) (k : Nat) :=
  sigma D.points fun b => if b = 0 then 0 else
    sigma (vectorGrid (vectorGrid D 23) k).points fun z => χ (liftPhase k b z)
variable [DecidableEq I] (M : StarModel A R) {χ : I → A}
theorem moment_eq (D : Grid I) (e : Additive M χ) (k : Nat) :
    moment D χ k = amplified D (vectorGrid D 23) (blockDot 23) χ perturb
      (fun b => b^7) (fun _ => 0) k := by
  unfold moment amplified liftPhase
  apply congrArg (sigma D.points)
  funext b
  simp only [e.plus,sLeft,M.rowsPhaseTrace _ e]
variable [IsStrictOrderedRing R]
theorem moment_bound (D : Grid I) (e : Additive M χ) (k : Nat) :
    M.sq (moment D χ k) ≤ (weight D R)^(23*k+25) := by
  classical
  rw [moment_eq M D e]
  exact M.amplifiedBound D (vectorGrid D 23) e (blockDotSpans 23) _ _ _ _ 23 (vectorSize D 23)
end R40
end
end
