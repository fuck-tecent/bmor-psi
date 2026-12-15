import Conjectures.Goldbach.Anon16Fermat7p5.Part4Height

noncomputable section
namespace Fermat75
open Polynomial

namespace Descent

/-- The affine ideal quotient in reduced Mumford coordinates. The inverse
sends a pair (u,v) to the class of the ideal (u,y-v). -/
def mumfordEquiv {p : K[X]} (h : Target p) :
    Jac p ≃ {w : K[X] × K[X] // w.1.Monic ∧ w.1.natDegree ≤ 2 ∧
        (w.2 = 0 ∨ w.2.natDegree < w.1.natDegree) ∧ w.1 ∣ p - w.2^2} where
  toFun P := ⟨(U h P, V h P), (UV h P).mon, (UV h P).bound, (UV h P).small, (UV h P).dvd⟩
  invFun w := cls (mum p w.val.1 w.val.2)
  left_inv P := (UV h P).eq
  right_inv := by
    rintro ⟨⟨u,v⟩,hm,hd,hv,he⟩
    have hr : Reduced (cls (mum p u v)) u v := ⟨hm,hd,hv,he,rfl⟩
    obtain ⟨hu,hz⟩ := (UV h _).unique h hr
    exact Subtype.ext (Prod.ext hu hz)

end Descent

namespace Descent.Kum
open MvPolynomial Height
variable {L : Type} [Field L]

def form0 (l : L) : MvPolynomial (Fin 4) L :=
  term (-8*l) 2 1 0 1 +
  term (4*l^2) 2 0 2 0 +
  term (-4*l^2) 1 2 1 0 +
  term (1) 1 0 0 3 +
  term (l^2) 0 4 0 0 +
  term (-l) 0 1 1 2 +
  term (2*l^2) 0 0 3 1

theorem homogeneous0 (l : L) : (form0 l).IsHomogeneous 4 :=
  (((((((hterm _ 2 1 0 1 rfl).add
    (hterm _ 2 0 2 0 rfl)).add
    (hterm _ 1 2 1 0 rfl)).add
    (hterm _ 1 0 0 3 rfl)).add
    (hterm _ 0 4 0 0 rfl)).add
    (hterm _ 0 1 1 2 rfl)).add
    (hterm _ 0 0 3 1 rfl))

def form1 (l : L) : MvPolynomial (Fin 4) L :=
  term (4*l) 4 0 0 0 +
  term (-4*l) 2 0 1 1 +
  term (2*l) 1 2 0 1 +
  term (8*l^2) 1 1 2 0 +
  term (2*l^2) 0 3 1 0 +
  term (1) 0 1 0 3 +
  term (l) 0 0 2 2

theorem homogeneous1 (l : L) : (form1 l).IsHomogeneous 4 :=
  (((((((hterm _ 4 0 0 0 rfl).add
    (hterm _ 2 0 1 1 rfl)).add
    (hterm _ 1 2 0 1 rfl)).add
    (hterm _ 1 1 2 0 rfl)).add
    (hterm _ 0 3 1 0 rfl)).add
    (hterm _ 0 1 0 3 rfl)).add
    (hterm _ 0 0 2 2 rfl))

def form2 (l : L) : MvPolynomial (Fin 4) L :=
  term (-8*l) 3 1 0 0 +
  term (-3) 2 0 0 2 +
  term (-6*l) 1 1 1 1 +
  term (-4*l^2) 1 0 3 0 +
  term (-2*l) 0 3 0 1 +
  term (3*l^2) 0 2 2 0 +
  term (1) 0 0 1 3

theorem homogeneous2 (l : L) : (form2 l).IsHomogeneous 4 :=
  (((((((hterm _ 3 1 0 0 rfl).add
    (hterm _ 2 0 0 2 rfl)).add
    (hterm _ 1 1 1 1 rfl)).add
    (hterm _ 1 0 3 0 rfl)).add
    (hterm _ 0 3 0 1 rfl)).add
    (hterm _ 0 2 2 0 rfl)).add
    (hterm _ 0 0 1 3 rfl))

def form3 (l : L) : MvPolynomial (Fin 4) L :=
  term (8*l^2) 3 0 1 0 +
  term (4*l^2) 2 2 0 0 +
  term (2*l) 1 1 0 2 +
  term (-2*l^2) 1 0 2 1 +
  term (-4*l^2) 0 2 1 1 +
  term (-2*l^3) 0 1 3 0 +
  term (1/4) 0 0 0 4

theorem homogeneous3 (l : L) : (form3 l).IsHomogeneous 4 :=
  (((((((hterm _ 3 0 1 0 rfl).add
    (hterm _ 2 2 0 0 rfl)).add
    (hterm _ 1 1 0 2 rfl)).add
    (hterm _ 1 0 2 1 rfl)).add
    (hterm _ 0 2 1 1 rfl)).add
    (hterm _ 0 1 3 0 rfl)).add
    (hterm _ 0 0 0 4 rfl))

theorem upper [CharZero L] [AdmissibleAbsValues L] (l : L) :
    ∃ C : ℝ, ∀ v : Fin 4 → L, logHeight (dup l v) ≤ C + 4 * logHeight v := by
  let F := ![form0 l,form1 l,form2 l,form3 l]
  have hf : ∀ j : Fin 4, (F j).IsHomogeneous 4 := by
    intro j
    fin_cases j
    · exact homogeneous0 l
    · exact homogeneous1 l
    · exact homogeneous2 l
    · exact homogeneous3 l
  obtain ⟨c,hc⟩ := logHeight_eval_le' hf
  refine ⟨c,fun v => ?_⟩
  have he : dup l v = fun j => (F j).eval v := by
    ext j
    fin_cases j <;> simp [dup,D0,D1,D2,D3,F,form0,form1,form2,form3,term] <;> ring
  rw [he]
  simpa using hc v

end Descent.Kum

namespace Descent
open Height
local instance heightField : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f

theorem ht_upper {p : K[X]} {l : K} (h : Target p) (hl : p = 1+C l*X^5) (hl0 : l ≠ 0) :
    ∃ c : ℝ, ∀ P : Jac p, ht h l (2 • P) ≤ c + 4 * ht h l P := by
  obtain ⟨c,hc⟩ := Kum.upper l
  refine ⟨c,fun P => ?_⟩
  obtain ⟨_,u,z,a,hr,ha,he⟩ := image_all h hl hl0 (UV h P)
  have hh := hc (chart l (U h P) (V h P))
  rw [he,logHeight_smul_eq_logHeight _ ha, ← ht_eq h hr] at hh
  exact hh

section
variable {G : Type} [AddCommGroup G]

/-- The canonical height associated to duplication, in Kummer normalization.
Subtracting the error bound before rescaling gives an increasing sequence. -/
def canonical (H : G → ℝ) (C : ℝ) (x : G) : ℝ :=
  ⨆ n : ℕ, (H ((2^n:ℕ) • x) - C) / 4^n

theorem canonical_spec (H : G → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h₁ : ∀ x, 4 * H x - C ≤ H ((2:ℕ) • x))
    (h₂ : ∀ x, H ((2:ℕ) • x) ≤ C + 4 * H x) :
    (∀ x, H x - C ≤ canonical H C x ∧ canonical H C x ≤ H x + C) ∧
      ∀ x, canonical H C ((2:ℕ) • x) = 4 * canonical H C x := by
  let f (x : G) (n : ℕ) := (H ((2^n:ℕ) • x) - C) / 4^n
  have up (x : G) (n : ℕ) : f x n ≤ H x + C := by
    have aux (k : ℕ) : H ((2^k:ℕ) • x) + C ≤ (H x + C) * 4^k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ',pow_succ',mul_smul]
        linarith only [hC,ih,h₂ ((2^k:ℕ) • x)]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < 4^n)).mpr (by linarith only [aux n,hC])
  have hb (x : G) : BddAbove (Set.range (f x)) :=
    ⟨H x+C,by rintro _ ⟨n,rfl⟩; exact up x n⟩
  have le (x : G) (n : ℕ) : f x n ≤ canonical H C x := le_ciSup (hb x) n
  have h0 (x : G) : H x-C ≤ canonical H C x := by simpa [f] using le x 0
  have hs (x : G) (n : ℕ) : f ((2:ℕ) • x) n = 4 * f x (n+1) := by
    dsimp only [f]
    rw [pow_succ,pow_succ,mul_smul]
    ring
  refine ⟨fun x => ⟨h0 x,ciSup_le (up x)⟩,fun x => le_antisymm ?_ ?_⟩
  · apply ciSup_le (f := f ((2:ℕ) • x))
    intro n
    rw [hs]
    exact mul_le_mul_of_nonneg_left (le x _) (by norm_num)
  · rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    apply ciSup_le (f := f x)
    intro n
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    cases n with
    | zero =>
      simp only [f,pow_zero,one_smul,div_one]
      linarith only [h₁ x,hC,h0 ((2:ℕ) • x)]
    | succ n => rw [mul_comm,← hs]; exact le _ _

theorem canonical_descent (H : G → ℝ) (hn : Northcott H)
    (hf : (nsmulAddMonoidHom (α := G) 2).range.FiniteIndex)
    (hg : ∃ c : ℝ, ∀ x, 4*H x-c ≤ H ((2:ℕ) • x))
    (hu : ∃ d : ℝ, ∀ x, H ((2:ℕ) • x) ≤ d+4*H x)
    (ha : ∃ a : ℝ, 0 ≤ a ∧ ∀ x y, H (x+y) ≤ a*(1+H x+H y))
    (hpos : ∀ x, 0 ≤ H x) : Module.Finite ℤ G := by
  obtain ⟨c,hc⟩ := hg
  obtain ⟨d,hd⟩ := hu
  obtain ⟨a,ha,hadd⟩ := ha
  let C := |c|+|d|
  have hC : 0 ≤ C := by unfold C; positivity
  have h1 : c ≤ C := (le_abs_self c).trans (le_add_of_nonneg_right (abs_nonneg d))
  have h2 : d ≤ C := (le_abs_self d).trans (le_add_of_nonneg_left (abs_nonneg c))
  obtain ⟨hb,he⟩ := canonical_spec H hC
    (fun x => (sub_le_sub_left h1 _).trans (hc x))
    (fun x => (hd x).trans (add_le_add_left h2 _))
  let F x := canonical H C x + C
  have hl (x : G) : H x ≤ F x := sub_le_iff_le_add.mp (hb x).1
  have hn' : Northcott F := ⟨fun R => (Northcott.finite_le (h := H) R).subset
    (fun x hx => (hl x).trans hx)⟩
  refine descent F hn' hf ⟨3*C,fun x => ?_⟩ ⟨a+2*C,by positivity,fun x y => ?_⟩
  · unfold F
    rw [he]
    linarith
  · have hl' : F (x+y) ≤ H (x+y)+2*C := by
      unfold F; linarith only [(hb (x+y)).2]
    have ht : 1 ≤ 1 + F x + F y := by linarith only [hl x,hl y,hpos x,hpos y]
    have hr := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add_right (hl x) 1) (hl y)) ha
    linarith only [hl',hadd x y,hr,mul_le_mul_of_nonneg_left ht hC]

end
end Descent

/-- Finite generation of the degree zero class group. -/
theorem mordellWeil {p : K[X]} (h : Target p) : Module.Finite ℤ (Jac p) := by
  obtain ⟨l,hl⟩ := Descent.binomial_shape h
  have h0 : l ≠ 0 := by
    intro e
    have hd := Descent.quintic h
    simp [hl,e] at hd
  exact Descent.canonical_descent (Descent.ht h l) (Descent.northcott_ht h hl)
    (weakMordellWeil h) (Descent.ht_growth h hl h0) (Descent.ht_upper h hl h0)
    (Descent.coarse_add h hl) (fun _ => Height.logHeight_nonneg _)

theorem smallOfTwo {p : K[X]} (h : Target p) (h2 : TwoClasses p) : Small (Jac p) := by
  obtain ⟨r,h0,hr,hk⟩ := kummer h
  have zero (P : Jac p) (hP : Same p (r P) 1) : ∃ T : Jac p, P = (2:ℕ) • T := by
    simpa only [zero_add] using hk P 0 (by rw [h0]; exact hP)
  by_cases hex : ∃ R : Jac p, ¬ Same p (r R) 1
  · obtain ⟨R,hR⟩ := hex
    refine ⟨R, fun P => ?_⟩
    rcases h2 _ _ (hr P) (hr R) with hp | hb | hd
    · obtain ⟨T,hT⟩ := zero P hp
      exact ⟨T,Or.inl hT⟩
    · exact (hR hb).elim
    · obtain ⟨T,hT⟩ := hk P R hd
      exact ⟨T,Or.inr hT⟩
  · push Not at hex
    refine ⟨0, fun P => ?_⟩
    obtain ⟨T,hT⟩ := zero P (hex P)
    exact ⟨T,Or.inl hT⟩

theorem relationOfTwo {p : K[X]} (h : Target p) (h2 : TwoClasses p) (P Q : Jac p) :
    Dependent P Q := small_relation (mordellWeil h) (smallOfTwo h h2) P Q

theorem torsionOfOne (h1 : ∀ u, Represents d2 u → Same d2 u 1) (P : Jac d2) : Torsion P := by
  have hd : Target d2 := Or.inr (Or.inl rfl)
  obtain ⟨r,h0,hr,hk⟩ := kummer hd
  apply trivial_torsion (mordellWeil hd) _ P
  intro A
  simpa only [zero_add] using hk A 0 (by rw [h0]; exact h1 _ (hr A))

end Fermat75
end
