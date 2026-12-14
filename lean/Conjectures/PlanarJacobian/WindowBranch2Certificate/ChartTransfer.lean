import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

open Polynomial

namespace W2BranchTerminal

theorem transfer {F K : Type*} [Field F] [Field K] [CharZero K]
    (H D : ℤ[X]) (x : K)
    (hH : H.map (Int.castRingHom F) ≠ 0)
    (hdeg : (H.map (Int.castRingHom F)).natDegree = H.natDegree)
    (hs : (H.map (Int.castRingHom F)).Splits)
    (hd : ∀ t ∈ (H.map (Int.castRingHom F)).roots,
      (D.map (Int.castRingHom F)).eval t ≠ 0)
    (hx : (H.map (Int.castRingHom K)).eval x = 0) :
    (D.map (Int.castRingHom K)).eval x ≠ 0 := by
  let f := Int.castRingHom F
  let g := Int.castRingHom K
  have hf : f (H.resultant D) ≠ 0 := by
    rw [← resultant_map_map, ← hdeg, resultant_eq_prod_eval _ _ _ natDegree_map_le hs]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hH))
      (Multiset.prod_ne_zero (by simpa using hd))
  have hz : H.resultant D ≠ 0 := fun h => hf (h ▸ map_zero f)
  have hg : Function.Injective g := Int.cast_injective
  have hK : (H.map g).resultant (D.map g) ≠ 0 := by
    rw [natDegree_map_eq_of_injective hg, natDegree_map_eq_of_injective hg, resultant_map_map]
    exact fun h => hz (hg (h.trans (map_zero g).symm))
  have hH' : H.map g ≠ 0 := fun h => hH (by simpa [((Polynomial.map_eq_zero_iff hg).mp h)] )
  have hc : IsCoprime (H.map g) (D.map g) := by
    by_contra h
    exact hK (resultant_eq_zero_iff.mpr ⟨Or.inl hH', h⟩)
  obtain ⟨a,b,hab⟩ := hc
  intro h
  have hh := congrArg (Polynomial.eval x) hab
  change (H.map g).eval x = 0 at hx
  change (D.map g).eval x = 0 at h
  exact (zero_ne_one : (0 : K) ≠ 1) (by simpa [Polynomial.eval_add, Polynomial.eval_mul, hx, h] using hh)

noncomputable def specialize {F : Type*} [Field F] (t : F) : ℤ[X] →+* F :=
  (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (Int.castRingHom F))

theorem noCommon {F K : Type*} [Field F] [Field K] [CharZero K]
    (H : ℤ[X]) (P Q : Polynomial ℤ[X]) (m n : ℕ) (x y : K)
    (hH : H.map (Int.castRingHom F) ≠ 0)
    (hdeg : (H.map (Int.castRingHom F)).natDegree = H.natDegree)
    (hs : (H.map (Int.castRingHom F)).Splits)
    (hf : ∀ t ∈ (H.map (Int.castRingHom F)).roots,
      (P.map (specialize t)).resultant (Q.map (specialize t)) m n ≠ 0)
    (hx : (H.map (Int.castRingHom K)).eval x = 0)
    (hp : (P.map (specialize x)).natDegree ≤ m) (hq : (Q.map (specialize x)).natDegree ≤ n)
    (hmn : m ≠ 0 ∨ n ≠ 0)
    (ep : (P.map (specialize x)).eval y = 0) (eq : (Q.map (specialize x)).eval y = 0) : False := by
  have ht := transfer H (P.resultant Q m n) x hH hdeg hs (fun t h ↦ by
    change specialize t _ ≠ 0
    simpa only [resultant_map_map] using hf t h) hx
  apply ht
  change specialize x _ = 0
  rw [← resultant_map_map]
  obtain ⟨a,b,_,_,hab⟩ := exists_mul_add_mul_eq_C_resultant _ _ hp hq hmn
  have h := congrArg (Polynomial.eval y) hab
  simpa [Polynomial.eval_add, Polynomial.eval_mul, ep, eq, eq_comm] using h

end W2BranchTerminal

namespace W2Terminal
variable {R : Type*} [CommRing R]

def low (c : Fin 44 → R) (second : Bool) (n : Fin 8) :=
  c ⟨n.val + (if second then 8 else 0), by cases second <;> simp <;> omega⟩
def high (c : Fin 44 → R) (second : Bool) (n : Fin 14) :=
  c ⟨n.val + (if second then 30 else 16), by cases second <;> simp <;> omega⟩

def A (c : Fin 44 → R) (o : Bool) (x y : R) :=
  low c o 7*x^3+low c o 6*x^2*y+low c o 0*x*y^2+low c o 2*y^3
def B (c : Fin 44 → R) (o : Bool) (x y : R) :=
  low c o 4*x+low c o 5*y
def D (c : Fin 44 → R) (o : Bool) (x y : R) :=
  low c o 1*x+low c o 3*y

def simple (c : Fin 44 → R) (o : Bool) (x y k h : R) :=
  A c o x y*k+B c o x y*h+D c o x y

def quart (c : Fin 44 → R) (o : Bool) (x y : R) :=
  high c o 0*x^4+high c o 1*x^3*y+high c o 2*x^2*y^2+high c o 5*x*y^3+high c o 8*y^4
def quadratic (c : Fin 44 → R) (o : Bool) (x y : R) :=
  high c o 3*x^2+high c o 6*x*y+high c o 9*y^2
def quadraticH (c : Fin 44 → R) (o : Bool) (x y : R) :=
  high c o 4*x^2+high c o 7*x*y+high c o 10*y^2

def large (c : Fin 44 → R) (o : Bool) (x y k h l : R) :=
  quart c o x y*k^2+quadratic c o x y*k*l+quadraticH c o x y*k*h+
  high c o 11*l^2+high c o 12*h*l+high c o 13*h^2

def rows (c : Fin 44 → R) (s r h : R) : Fin 4 → R :=
  ![simple c false s r 1 h,simple c true s r 1 h,
    large c false s r 1 h 1,large c true s r 1 h 1]

def det (c : Fin 44 → R) (x y : R) :=
  A c false x y*B c true x y-B c false x y*A c true x y
def sk (c : Fin 44 → R) (x y : R) :=
  B c false x y*D c true x y-D c false x y*B c true x y
def hv (c : Fin 44 → R) (x y : R) :=
  D c false x y*A c true x y-A c false x y*D c true x y

def chartXY (c : Fin 44 → R) (x y : R) : R × R :=
  (large c false x y (sk c x y) (hv c x y) (det c x y),
   large c true x y (sk c x y) (hv c x y) (det c x y))

def chartOp (c : Fin 44 → R) (T : R) (orientation : Bool) : R × R :=
  chartXY c (if orientation then T else 1) (if orientation then 1 else T)

def atOrigin (c : Fin 44 → R) (o : Bool) (h : R) :=
  high c o 11+high c o 12*h+high c o 13*h^2
def originOp (c : Fin 44 → R) (h : R) : R × R :=
  (atOrigin c false h,atOrigin c true h)

theorem origin_zero (c : Fin 44 → R) (h : R) (hz : ∀ i, rows c 0 0 h i=0) :
    originOp c h=(0,0) := by
  apply Prod.ext
  · simpa [rows,large,quart,quadratic,quadraticH,originOp,atOrigin] using hz 2
  · simpa [rows,large,quart,quadratic,quadraticH,originOp,atOrigin] using hz 3

private theorem scaleSimple (c : Fin 44 → R) (o : Bool) (x y z h : R) :
    simple c o (z*x) (z*y) 1 h = z*simple c o x y (z^2) h := by
  unfold simple A B D
  ring

private theorem scaleLarge (c : Fin 44 → R) (o : Bool) (x y z h : R) :
    large c o (z*x) (z*y) 1 h 1 = large c o x y (z^2) h 1 := by
  unfold large quart quadratic quadraticH
  ring

private theorem clearLarge (c : Fin 44 → R) (o : Bool) (x y k h l : R) :
    large c o x y (l*k) (l*h) l = l^2*large c o x y k h 1 := by
  unfold large
  ring

private theorem of_scaled {K : Type*} [Field K] (c : Fin 44 → K) (x y z h : K)
    (hn : z ≠ 0) (hz : ∀ i, rows c (z*x) (z*y) h i=0) : chartXY c x y=(0,0) := by
  have sm (o : Bool) : simple c o x y (z^2) h=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hn
    rw [← scaleSimple]
    cases o
    · exact hz 0
    · exact hz 1
  have lg (o : Bool) : large c o x y (z^2) h 1 = 0 := by
    rw [← scaleLarge]
    cases o
    · exact hz 2
    · exact hz 3
  have s0 := sm false
  have s1 := sm true
  unfold simple at s0 s1
  have hsk : sk c x y=det c x y*z^2 := by
    unfold sk det
    linear_combination B c false x y*s1 - B c true x y*s0
  have hhv : hv c x y=det c x y*h := by
    unfold hv det
    linear_combination A c true x y*s0 - A c false x y*s1
  simp only [chartXY,hsk,hhv,clearLarge,lg,mul_zero]

theorem chart_ratio_false {K : Type*} [Field K] (c : Fin 44 → K) (s r h : K)
    (hrows : ∀ i, rows c s r h i = 0) (hs : s ≠ 0) : chartOp c (r/s) false=(0,0) := by
  apply of_scaled c 1 (r/s) s h hs
  simpa [mul_div_cancel₀ _ hs] using hrows

theorem chart_ratio_true {K : Type*} [Field K] (c : Fin 44 → K) (s r h : K)
    (hrows : ∀ i, rows c s r h i = 0) (hr : r ≠ 0) : chartOp c (s/r) true=(0,0) := by
  apply of_scaled c (s/r) 1 r h hr
  simpa [mul_div_cancel₀ _ hr] using hrows

theorem map_chartOp {S : Type*} [CommRing S] (f : R →+* S) (c : Fin 44 → R) (T : R) (o : Bool) :
    (f (chartOp c T o).1,f (chartOp c T o).2) = chartOp (fun i => f (c i)) (f T) o := by
  cases o <;> simp [chartOp,chartXY,large,sk,hv,det,quart,quadratic,quadraticH,A,B,D,low,high]

theorem map_originOp {S : Type*} [CommRing S] (f : R →+* S) (c : Fin 44 → R) (h : R) :
    (f (originOp c h).1,f (originOp c h).2) = originOp (fun i => f (c i)) (f h) := by
  simp [originOp,atOrigin,high]

theorem map_rows {S : Type*} [CommRing S] (f : R →+* S) (c : Fin 44 → R) (s r h : R) (i : Fin 4) :
    f (rows c s r h i)=rows (fun j => f (c j)) (f s) (f r) (f h) i := by
  fin_cases i <;> simp [rows,simple,large,quart,quadratic,quadraticH,A,B,D,low,high]

open Polynomial
theorem natDegree_chartOp (c : Fin 44 → R) (o : Bool) :
    let p := chartOp (fun i => C (c i)) X o
    p.1.natDegree ≤ 8 ∧ p.2.natDegree ≤ 8 := by
  cases o <;> dsimp [chartOp,chartXY,large,sk,hv,det,quart,quadratic,quadraticH,A,B,D,low,high] <;>
    constructor <;> compute_degree

theorem natDegree_originOp (c : Fin 44 → R) :
    let p := originOp (fun i => C (c i)) X
    p.1.natDegree ≤ 2 ∧ p.2.natDegree ≤ 2 := by
  dsimp [originOp,atOrigin,high]
  constructor <;> compute_degree

end W2Terminal

namespace W2Terminal
open Polynomial W2BranchTerminal

private def chooseOp {R : Type*} [CommRing R] (c : Fin 44 → R) (T : R)
    (o : Option Bool) : R × R :=
  match o with
  | none => originOp c T
  | some v => chartOp c T v

private theorem choose_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c : Fin 44 → R) (T : R) (o : Option Bool) :
    (f (chooseOp c T o).1,f (chooseOp c T o).2) =
      chooseOp (fun i => f (c i)) (f T) o := by
  cases o with
  | none => exact map_originOp f c T
  | some v => exact map_chartOp f c T v

private noncomputable def formalPair {R : Type*} [CommRing R] (c : Fin 44 → R) (o : Option Bool) : R[X] × R[X] :=
  chooseOp (fun i => C (c i)) X o

private def boundOf (o : Option Bool) : ℕ :=
  match o with
  | none => 2
  | some _ => 8

private theorem formal_degs {R : Type*} [CommRing R] (c : Fin 44 → R) (o : Option Bool) :
    (formalPair c o).1.natDegree ≤ boundOf o ∧ (formalPair c o).2.natDegree ≤ boundOf o := by
  cases o with
  | none => exact natDegree_originOp c
  | some v => exact natDegree_chartOp c v

private theorem formal_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c : Fin 44 → R) (o : Option Bool) :
    ((formalPair c o).1.map f, (formalPair c o).2.map f) =
      formalPair (fun i => f (c i)) o := by
  simpa [formalPair] using
    (choose_map (mapRingHom f) (fun i => C (c i)) X o)

private theorem formal_eval {R : Type*} [CommRing R] (c : Fin 44 → R) (o : Option Bool) (y : R) :
    ((formalPair c o).1.eval y, (formalPair c o).2.eval y) = chooseOp c y o := by
  simpa [formalPair] using (choose_map (evalRingHom y) (fun i => C (c i)) X o)

theorem w2NoPoint {F K : Type*} [Field F] [Field K] [CharZero K]
    (H : ℤ[X]) (c : Fin 44 → ℤ[X]) (U s r h : K)
    (hH : H.map (Int.castRingHom F) ≠ 0)
    (hdeg : (H.map (Int.castRingHom F)).natDegree = H.natDegree)
    (hs : (H.map (Int.castRingHom F)).Splits)
    (hCharts : ∀ t ∈ (H.map (Int.castRingHom F)).roots, ∀ o : Bool,
      let v := chartOp (fun i => C (specialize t (c i))) X o
      v.1.resultant v.2 8 8 ≠ 0)
    (hOrigin : ∀ t ∈ (H.map (Int.castRingHom F)).roots,
      let v := originOp (fun i => C (specialize t (c i))) X
      v.1.resultant v.2 2 2 ≠ 0)
    (hU : (H.map (Int.castRingHom K)).eval U = 0)
    (hRows : ∀ i, rows (fun j => specialize U (c j)) s r h i = 0) : False := by
  have contradiction (o : Option Bool) (y : K)
      (hy : chooseOp (fun j => specialize U (c j)) y o = (0,0)) : False := by
    let p := formalPair c o
    have mpK := formal_map (specialize U) c o
    have p1 : p.1.map (specialize U) = (formalPair (fun j => specialize U (c j)) o).1 :=
      congrArg Prod.fst mpK
    have p2 : p.2.map (specialize U) = (formalPair (fun j => specialize U (c j)) o).2 :=
      congrArg Prod.snd mpK
    have degs := formal_degs (fun j => specialize U (c j)) o
    have zero := (formal_eval (fun j => specialize U (c j)) o y).trans hy
    refine noCommon H p.1 p.2 (boundOf o) (boundOf o) U y hH hdeg hs ?_ hU ?_ ?_ ?_ ?_ ?_
    · intro t ht
      have mpF := formal_map (specialize t) c o
      have f1 : p.1.map (specialize t) = (formalPair (fun j => specialize t (c j)) o).1 :=
        congrArg Prod.fst mpF
      have f2 : p.2.map (specialize t) = (formalPair (fun j => specialize t (c j)) o).2 :=
        congrArg Prod.snd mpF
      rw [f1,f2]
      cases o with
      | none => exact hOrigin t ht
      | some v => exact hCharts t ht v
    · rw [p1]
      exact degs.1
    · rw [p2]
      exact degs.2
    · cases o <;> simp [boundOf]
    · rw [p1]
      exact congrArg Prod.fst zero
    · rw [p2]
      exact congrArg Prod.snd zero
  by_cases hs0 : s=0
  · by_cases hr0 : r=0
    · subst s; subst r
      exact contradiction none h (origin_zero _ _ hRows)
    · exact contradiction (some true) (s/r) (chart_ratio_true _ _ _ _ hRows hr0)
  · exact contradiction (some false) (r/s) (chart_ratio_false _ _ _ _ hRows hs0)

end W2Terminal
