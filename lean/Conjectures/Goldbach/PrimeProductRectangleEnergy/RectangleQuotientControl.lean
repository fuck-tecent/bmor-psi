import Mathlib

namespace RectangleQuotientControl
open Finset
open scoped Classical

def basis (V : Finset ℤ) (a r : ℤ) : Finset ℤ :=
  (V.filter (fun y => y % a = r)).image (fun y => y / a)

def row (B V : Finset ℤ) (a D : ℤ) : Finset (ℤ × ℤ) :=
  (B ×ˢ V).filter (fun v => a*v.1-v.2=D)

def addRow (B U : Finset ℤ) (d : ℤ) : Finset (ℤ × ℤ) :=
  (B ×ˢ U).filter (fun v => v.1-v.2=d)

theorem key_quotient {a D : ℤ} : D=a*(-((-D)/a))-((-D) % a) := by
  have h := Int.emod_add_mul_ediv (-D) a
  linear_combination h

theorem basis_card (V : Finset ℤ) (a r : ℤ) :
    (basis V a r).card = (V.filter (fun y => y % a = r)).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy ee
  obtain ⟨_,hx⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,hy⟩ := Finset.mem_filter.mp hy
  have hX := Int.emod_add_mul_ediv x a
  have hY := Int.emod_add_mul_ediv y a
  change x / a=y / a at ee
  rw [hx,ee] at hX
  rw [hy] at hY
  exact hX.symm.trans hY

theorem row_eq (B V : Finset ℤ) {a r d : ℤ} (ha : 0 < a) (hr₀ : 0 ≤ r) (hr : r < a) :
    (row B V a (a*d-r)).card = (addRow B (basis V a r) d).card := by
  have hh (y : ℤ) (hy : y % a=r) : y = r+a*(y/a) := by
    have h := Int.emod_add_mul_ediv y a
    rw [hy] at h
    exact h.symm
  let f (z : ℤ × ℤ) := (z.1, z.2/a)
  have e : (row B V a (a*d-r)).image f = addRow B (basis V a r) d := by
    ext z
    constructor
    · intro hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
      obtain ⟨hb,hv⟩ := Finset.mem_product.mp hw
      have hy : w.2 % a=r := by
        change a*w.1-w.2=a*d-r at he
        have hz : w.2 = r+(w.1-d)*a := by linear_combination -he
        rw [hz,Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr₀ hr]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,
        Finset.mem_image.mpr ⟨w.2,Finset.mem_filter.mpr ⟨hv,hy⟩,rfl⟩⟩,?_⟩
      have aux : a*(w.1-w.2/a) = a*d := by linear_combination (he : a*w.1-w.2=a*d-r) + hh _ hy
      exact mul_left_cancel₀ ha.ne' aux
    · intro hz
      obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
      obtain ⟨hb,hu⟩ := Finset.mem_product.mp hz
      obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hu
      obtain ⟨hy,hr'⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_image.mpr ⟨(z.1,y),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hb,hy⟩,?_⟩,Prod.ext rfl ey⟩
      change z.1-z.2=d at he
      have he' : z.1-y/a=d := by rw [ey,he]
      change a*z.1-y=a*d-r
      rw [hh _ hr']
      linear_combination a*he'
  rw [←e]
  symm
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  obtain hx := (Finset.mem_filter.mp hx).2
  obtain hy := (Finset.mem_filter.mp hy).2
  change a*x.1-x.2=a*d-r at hx
  change a*y.1-y.2=a*d-r at hy
  have e1 : x.1=y.1 := by
    simpa only [f] using (congrArg (fun z : ℤ × ℤ => z.1) he)
  rw [e1] at hx
  exact Prod.ext e1 (by linarith)


theorem control_per_class (B V : Finset ℤ) {a r : ℤ} (ha : 0 < a)
    (hr₀ : 0 ≤ r) (hr : r < a) (D : Finset ℤ) (L : ℕ)
    (hC : ∀ U S : Finset ℤ,
      (∑ d ∈ S, ((addRow B U d).card)^3) ≤ L*U.card^2) :
    (∑ d ∈ D, ((row B V a (a*d-r)).card)^3) ≤
      L*((V.filter (fun y => y % a=r)).card)^2 := by
  simpa [row_eq B V ha hr₀ hr,basis_card] using hC (basis V a r) D

theorem reverse_budget {q t n a b u w c : ℝ}
    (h : q≤n+a+b) (hA : n+3*a≤1+w) (hM : n+b≤3+t)
    (hQ : n+3*b≤u+c) :
    3*q≤(11:ℝ)/2+w+(u+c)/2+(3:ℝ)*t/2 := by linarith

theorem join_cuts {n a b u w c y t : ℝ}
    (hl : 3*n+6*b≤(17:ℝ)/2+w+(u+c)/2+(3:ℝ)*t/2)
    (hh : 6*n+6*b+3*a+2*t≤10+3*y) :
    30*n+9*a+42*b≤64+4*w+2*u+2*c+9*y := by linarith

theorem new_orientation {θ x y n a b u w c : ℝ}
    (hE : x≤1+n+a+b) (h3 : n+3*a≤1+u) (h2 : n+2*a≤4-θ*(4-u))
    (hQ : 30*n+9*a+42*b≤64+4*w+2*u+2*c+9*y) :
    42*x-9*y≤127-12*θ+(11+3*θ)*u+4*w+2*c := by nlinarith only [hE,h3,h2,hQ]

theorem new_join {θ x y g e u w c : ℝ}
    (hG : u+w=2*g) (hC : c≤4+3*θ-θ*g) (hx : e≤x) (hy : e≤y)
    (hA : 42*x-9*y≤127-12*θ+(11+3*θ)*u+4*w+2*c)
    (hB : 42*y-9*x≤127-12*θ+(11+3*θ)*w+4*u+2*c) :
    33*e≤135-6*θ+(15+θ)*g := by
  have hh : θ*(u+w)=θ*(2*g) := congrArg (fun z : ℝ => θ*z) hG
  nlinarith only [hA,hB,hG,hC,hx,hy,hh]

theorem balance {δ e g : ℝ} (hδ : 0≤δ) (hg : 0≤g) (hP : e≤23/3-(2/3)*g)
    (hQ : 33*e≤135-6*((27:ℝ)/50-δ)+(15+((27:ℝ)/50-δ))*g) :
    e≤(10349:ℝ)/1877+δ := by
  have h := mul_nonneg hδ hg
  nlinarith only [hP,hQ,h,hδ]

theorem accuracy :
    (10349:ℚ)/1877 < (246355:ℚ)/44611 ∧
      (10349:ℚ)/1877-11/2=51/3754 ∧
      (2*((10349:ℚ)/1877-11/2))*(3/25)=153/46925 := by norm_num


theorem necessary_savings {e g : ℝ}
    (hP : e≤23/3-(2/3)*g-(10:ℝ)/303)
    (hQ : 33*e≤135-6*((7:ℝ)/13)+(15+((7:ℝ)/13))*g) :
    e≤11/2 := by linarith

theorem row_saving_suffices {e g : ℝ}
    (hP : e≤23/3-(2/3)*g)
    (hQ : 33*e≤135-6*((7:ℝ)/13)+(15+((7:ℝ)/13))*g-2*((5:ℝ)/13)) :
    e≤11/2 := by linarith

end RectangleQuotientControl
