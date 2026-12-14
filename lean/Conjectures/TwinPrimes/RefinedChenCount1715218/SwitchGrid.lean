import Mathlib
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule

section PartPriceData

namespace ChenTriangle.Price

/-- Coarse level and pair-sum coordinates are measured in units of 1/scale. -/
def scale : ℕ := 1376256

/-- Absolute unit for the two factors of each local product. -/
def unit : ℕ := 1000000000000

/-- The four sorts of nonnegative remainder weights are
0 for the uncovered region, 1 for the upper part of the fourth integral,
2 for its lower part, and 3 for the remaining third weight. -/
structure Row where
  stage : ℕ
  lo : ℕ
  hi : ℕ
  den : ℕ
  mass : ℕ
  center : ℕ
  ratio : ℕ

structure Box where
  row : Row
  k₀ : ℕ
  k₁ : ℕ
  p₀ : ℕ
  p₁ : ℕ
  j : ℕ
  n : ℕ

def Box.scale (b : Box) : ℕ := 120 * ChenTriangle.Price.scale * b.row.den * b.n

def Box.late (b : Box) : Bool := b.row.stage == 1 || b.row.stage == 2

def Box.vNumer (b : Box) : ℕ := if b.row.stage == 2 then 3 * b.j + 2 else 1

def Box.vDen (b : Box) : ℕ := if b.row.stage == 2 then 6 * b.j + 3 else 2

def Box.weight (b : Box) : ℕ := 262144 * b.vDen

def Box.full (b : Box) : ℕ := b.scale * b.weight

def Box.rNumer (b : Box) : ℕ := b.p₀ * (60 * b.row.den * b.n) * b.weight

def Box.variance (b : Box) : ℕ := max b.row.ratio 334

/-- Packed directions and the two reverse weight vectors. -/
structure Frame where
  scale : ℕ
  k : ℕ
  p : ℕ
  z : ℕ
  w : ℕ
  weight : ℕ
  w₁ : ℕ
  w₂ : ℕ
  late : Bool

abbrev Bands := List (ℕ × ℕ)

/-- A coordinate estimate in units of the reciprocal of Box.full. -/
structure End where
  mean : ℕ
  sigma : ℕ

abbrev Estimates := List (End × End)

end ChenTriangle.Price

end PartPriceData

section PartAngleGrid

namespace ChenTriangle.Angle

open Finset

abbrev Triple := ℕ × ℕ × ℕ

/-- All ordered triples of integer indices with sum N. -/
def tri (N : ℕ) : Finset Triple :=
  ((range (N+1)) ×ˢ (range (N+1)) ×ˢ (range (N+1))).filter
    (fun p => p.1 + p.2.1 + p.2.2 = N)

theorem mem_tri_iff {N : ℕ} {p : Triple} : p ∈ tri N ↔ p.1+p.2.1+p.2.2 = N := by
  simp only [tri,mem_filter,mem_product,mem_range]
  omega

noncomputable section

def moment (a b c : ℝ) := (a-1/3)^2+(b-1/3)^2+(c-1/3)^2

def major (a b c : ℝ) := 27*(1+5*moment a b c)

/-- The polynomial envelope evaluated at a grid point. -/
def cost (N : ℕ) (p : Triple) : ℝ :=
  major ((p.1:ℝ)/N) ((p.2.1:ℝ)/N) ((p.2.2:ℝ)/N)

abbrev above (p b : Triple) : Prop :=
  b.1 ≤ p.1 ∧ b.2.1 ≤ p.2.1 ∧ b.2.2 ≤ p.2.2


end

end ChenTriangle.Angle

end PartAngleGrid

section PartAngleStars

namespace ChenTriangle.Angle
open Finset
noncomputable section

/-- Count the ordered tail simplex using one of the three coordinates. -/
theorem sum_left (m : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ tri m, f p.1 =
      ∑ i ∈ range (m+1), ((m:ℝ)+1-i)*f i := by
  let I := (range (m+1)).sigma fun i => range (m+1-i)
  have he : ∑ z ∈ I, f z.1 = ∑ p ∈ tri m, f p.1 := by
    apply sum_bij (fun z _ => (z.1,z.2,m-z.1-z.2))
    · rintro ⟨i,j⟩ hz
      simp only [I,mem_sigma,mem_range] at hz
      rw [mem_tri_iff]
      dsimp
      omega
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,_⟩ := he
      rfl
    · rintro ⟨i,j,k⟩ hp
      rw [mem_tri_iff] at hp
      dsimp at hp
      refine ⟨⟨i,j⟩,?_,?_⟩
      · simp only [I,mem_sigma,mem_range]
        omega
      simp only [Prod.mk.injEq]
      exact ⟨True.intro,True.intro,by omega⟩
    · intros
      rfl
  rw [← he]
  unfold I
  rw [sum_sigma]
  refine sum_congr rfl fun i hi => ?_
  change ∑ _ ∈ range (m+1-i), f i = _
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_sub (mem_range.mp hi).le]
  rw [Nat.cast_add,Nat.cast_one]

theorem sum_middle (m : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ tri m, f p.2.1 = ∑ p ∈ tri m, f p.1 := by
  apply sum_bij (fun p _ => (p.2.1,p.1,p.2.2))
  · rintro ⟨i,j,k⟩ hp
    simpa only [mem_tri_iff,add_comm j i] using hp
  · rintro ⟨i,j,k⟩ _ ⟨i',j',k'⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨he.2.1,he.1,he.2.2⟩
  · rintro ⟨i,j,k⟩ hp
    exact ⟨(j,i,k),by simpa only [mem_tri_iff,add_comm j i] using hp,rfl⟩
  · intros
    rfl

theorem sum_right (m : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ tri m, f p.2.2 = ∑ p ∈ tri m, f p.1 := by
  apply sum_bij (fun p _ => (p.2.2,p.2.1,p.1))
  · rintro ⟨i,j,k⟩ hp
    simp only [mem_tri_iff] at hp ⊢
    omega
  · rintro ⟨i,j,k⟩ _ ⟨i',j',k'⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨he.2.2,he.2.1,he.1⟩
  · rintro ⟨i,j,k⟩ hp
    refine ⟨(k,j,i),?_,rfl⟩
    simp only [mem_tri_iff] at hp ⊢
    omega
  · intros
    rfl

def ways (m : ℕ) : ℝ := ((m:ℝ)+1)*(m+2)/2

/-- Simultaneous zeroth, first and second moments. -/
theorem quadratic (m : ℕ) (a b c : ℝ) :
    ∑ p ∈ tri m, (a+b*p.1+c*(p.1:ℝ)^2) =
      ways m * (a+b*m/3+c*m*((m:ℝ)+1)/6) := by
  let F : ℝ → ℝ := fun t =>
    ((m:ℝ)+1)*(a*t+b*t*(t-1)/2+c*t*(t-1)*(2*t-1)/6)
      - (a*t*(t-1)/2+b*t*(t-1)*(2*t-1)/6+c*(t*(t-1)/2)^2)
  have step (i : ℕ) : ((m:ℝ)+1-i)*(a+b*i+c*(i:ℝ)^2) = F (↑(i+1:ℕ))-F i := by
    dsimp [F]
    push_cast
    ring
  have telesc (n : ℕ) :
      ∑ i ∈ range n, ((m:ℝ)+1-i)*(a+b*i+c*(i:ℝ)^2) = F n := by
    induction n with
    | zero => simp [F]
    | succ n ih =>
      rw [sum_range_succ,ih,step]
      ring
  rw [sum_left m (fun i => a+b*i+c*(i:ℝ)^2),telesc]
  dsimp [ways,F]
  push_cast
  ring

end
end ChenTriangle.Angle

end PartAngleStars

section PartAngleMoment

namespace ChenTriangle.Angle
open Finset
noncomputable section

theorem count (m : ℕ) : ((tri m).card:ℝ) = ways m := by
  simpa using quadratic m 1 0 0

private theorem square_left (m : ℕ) (a h : ℝ) :
    ∑ p ∈ tri m, (a+p.1*h-1/3)^2 =
    ways m*((a-1/3)^2+2*(a-1/3)*h*m/3+h^2*m*((m:ℝ)+1)/6) := by
  refine Eq.trans ?_ (quadratic m ((a-1/3)^2) (2*(a-1/3)*h) (h^2))
  apply sum_congr rfl
  intros
  ring

/-- Exact finite-grid correction for the continuous moment on a tail simplex. -/
theorem sum_major (m : ℕ) (a b c h : ℝ) (he : a+b+c+m*h=1) :
    ∑ p ∈ tri m, major (a+p.1*h) (b+p.2.1*h) (c+p.2.2*h) =
      27*ways m*(1+5*(moment a b c-((m:ℝ)*h)^2/6+m*h^2/2)) := by
  unfold major moment
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib]
  rw [sum_middle m (fun i => (b+i*h-1/3)^2),sum_right m (fun i => (c+i*h-1/3)^2)]
  rw [square_left,square_left,square_left,sum_const,nsmul_eq_mul,count]
  rw [show c = 1-a-b-m*h by linarith]
  ring

def translate (b p : Triple) : Triple :=
  (b.1+p.1,b.2.1+p.2.1,b.2.2+p.2.2)

/-- Subtract the three lower endpoints to return to an unrestricted triangle. -/
theorem shift_sum (N m : ℕ) (b : Triple)
    (he : b.1+b.2.1+b.2.2+m=N) (f : Triple → ℝ) :
    ∑ p ∈ tri N, (if above p b then f p else 0) =
      ∑ p ∈ tri m, f (translate b p) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun p _ => translate b p)
  · intro p hp
    simp only [mem_filter,mem_tri_iff,above,translate] at hp ⊢
    omega
  · rintro ⟨i,j,k⟩ _ ⟨i',j',k'⟩ _ h
    simpa [translate] using h
  · rintro ⟨i,j,k⟩ hp
    simp only [mem_filter,mem_tri_iff,above] at hp
    refine ⟨(i-b.1,j-b.2.1,k-b.2.2),?_,?_⟩
    · rw [mem_tri_iff]
      dsimp
      omega
    simp only [translate,Prod.mk.injEq]
    omega
  · intros
    rfl

theorem empty_tail (N : ℕ) (b : Triple)
    (he : N < b.1+b.2.1+b.2.2) (f : Triple → ℝ) :
    ∑ p ∈ tri N, (if above p b then f p else 0) = 0 := by
  apply sum_eq_zero
  intro p hp
  apply ite_eq_right
  rw [mem_tri_iff] at hp
  unfold above
  omega

end
end ChenTriangle.Angle

end PartAngleMoment

section PartAngleWeight

namespace ChenTriangle.Angle

noncomputable section

private theorem same_sign (x y z : ℝ) : 0 ≤ x*y ∨ 0 ≤ x*z ∨ 0 ≤ y*z := by
  rcases le_total 0 x with hx | hx
  · rcases le_total 0 y with hy | hy
    · exact Or.inl (mul_nonneg hx hy)
    rcases le_total 0 z with hz | hz
    · exact Or.inr (Or.inl (mul_nonneg hx hz))
    exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos hy hz))
  rcases le_total 0 y with hy | hy
  · rcases le_total 0 z with hz | hz
    · exact Or.inr (Or.inr (mul_nonneg hy hz))
    exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos hx hz))
  exact Or.inl (mul_nonneg_of_nonpos_of_nonpos hx hy)

private theorem centered_pair {x y z : ℝ} (hxy : 0 ≤ x*y)
    (h : x+y+z=0) (hl : -(1/21:ℝ) ≤ z) (hu : z ≤ 2/21) :
    -(x^2+y^2+z^2)/126 ≤ x*y*z ∧ x*y*z ≤ (x^2+y^2+z^2)/63 := by
  have he : 6*x*y ≤ x^2+y^2+z^2 := by
    rw [show z = -(x+y) by linarith]
    nlinarith [sq_nonneg (x-y)]
  exact ⟨by linarith only [he,mul_le_mul_of_nonneg_left hl hxy],
    by linarith only [he,mul_le_mul_of_nonneg_left hu hxy]⟩

private theorem centered {x y z : ℝ} (h : x+y+z=0)
    (hx : -(1/21:ℝ) ≤ x) (hy : -(1/21:ℝ) ≤ y) (hz : -(1/21:ℝ) ≤ z) :
    -(x^2+y^2+z^2)/126 ≤ x*y*z ∧ x*y*z ≤ (x^2+y^2+z^2)/63 := by
  rcases same_sign x y z with hp|hp|hp
  · exact centered_pair hp h hz (by linarith)
  · obtain ⟨h₁,h₂⟩ := centered_pair hp (by linarith) hy (by linarith)
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  obtain ⟨h₁,h₂⟩ := centered_pair hp (by linarith) hx (by linarith)
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

/-- Pointwise polynomial majorant for the angular integrand. -/
theorem envelope {a b c : ℝ} (ha : 2/7 ≤ a) (hb : 2/7 ≤ b) (hc : 2/7 ≤ c)
    (h : a+b+c=1) : 27 ≤ 1/(a*b*c) ∧ 1/(a*b*c) ≤ major a b c := by
  have hmin : 12/343 ≤ a*b*c := by
    have h₁ := mul_nonneg (by linarith : 0 ≤ a)
      (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc))
    have h₂ := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    have h₃ := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc)
    linarith
  have hp : 0 < a*b*c := by linarith
  have hs : 0 ≤ moment a b c := by unfold moment; positivity
  have he : a*b*c = 1/27 - moment a b c / 6 + (a-1/3)*(b-1/3)*(c-1/3) := by
    rw [show c = 1-a-b by linarith]
    unfold moment
    ring
  obtain ⟨hl,hu⟩ := centered (x:=a-1/3) (y:=b-1/3) (z:=c-1/3)
    (by linarith) (by linarith) (by linarith) (by linarith)
  change -moment a b c/126 ≤ _ at hl
  change _ ≤ moment a b c/63 at hu
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  refine ⟨by linarith only [hu,he,hs],?_⟩
  unfold major
  linarith only [hl,he,hs,mul_le_mul_of_nonneg_left hmin hs]

theorem cost_bounds {N : ℕ} {p : Triple} (hn : 0 < N) (hp : p ∈ tri N)
    (hi : 2*N ≤ 7*p.1) (hj : 2*N ≤ 7*p.2.1) (hk : 2*N ≤ 7*p.2.2) :
    27 ≤ 1/(((p.1:ℝ)/N)*(p.2.1/N)*(p.2.2/N)) ∧
    1/(((p.1:ℝ)/N)*(p.2.1/N)*(p.2.2/N)) ≤ cost N p := by
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hlo (i : ℕ) (h : 2*N ≤ 7*i) : (2:ℝ)/7 ≤ i/N := by
    rw [div_le_div_iff₀ (by norm_num) hN, mul_comm (i:ℝ)]
    exact_mod_cast h
  refine envelope (hlo _ hi) (hlo _ hj) (hlo _ hk) ?_
  rw [← add_div,← add_div,div_eq_iff hN.ne',one_mul]
  exact_mod_cast mem_tri_iff.mp hp

end
end ChenTriangle.Angle

end PartAngleWeight

section PartAngleInteger

namespace ChenTriangle.Angle
open Finset

def sqdist (N i : ℕ) := ((3*i:ℤ)-N).natAbs^2

def threeDist (N : ℕ) (p : Triple) := sqdist N p.1 + sqdist N p.2.1 + sqdist N p.2.2

def pointNumer (N : ℕ) (p : Triple) := 27*N^2+15*threeDist N p

def idxSum (p : Triple) := p.1+p.2.1+p.2.2

/-- Integer numerator of the polynomial upper mass on a tail simplex.
With the factor 1/6 for permutation symmetry, the denominator is 8N^4. -/
def tailNumer (N : ℕ) (p : Triple) :=
  let m := N-idxSum p
  if idxSum p ≤ N then
    (m+1)*(m+2)*(18*N^2+10*threeDist N p-15*m^2+45*m)
  else 0

noncomputable section

theorem cast_sqdist (N i : ℕ) :
    (sqdist N i : ℝ) = (3*(i:ℝ)-N)^2 := by
  rw [sqdist,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs,sq_abs]
  push_cast
  rfl

theorem cast_threeDist {N : ℕ} (hn : 0 < N) (p : Triple) :
    (threeDist N p : ℝ) =
      9*(N:ℝ)^2*moment (p.1/N) (p.2.1/N) (p.2.2/N) := by
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  rw [threeDist,Nat.cast_add,Nat.cast_add,cast_sqdist,cast_sqdist,cast_sqdist]
  unfold moment
  field_simp
  ring

theorem cast_pointNumer {N : ℕ} (hn : 0 < N) (p : Triple) :
    (pointNumer N p : ℝ) = (N:ℝ)^2*cost N p := by
  rw [pointNumer,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,cast_threeDist hn]
  unfold cost major
  push_cast
  ring

theorem cast_tailNumer {N : ℕ} (p : Triple) {m : ℕ} (he : idxSum p+m=N) :
    (tailNumer N p : ℝ) =
      ((m:ℝ)+1)*(m+2)*(18*N^2+10*(threeDist N p:ℝ)-15*m^2+45*m) := by
  have hmn : m ≤ N := by omega
  have he' : 15*m^2 ≤ 18*N^2+10*threeDist N p := by
    have hh : m^2 ≤ N^2 := Nat.pow_le_pow_left hmn _
    omega
  simp only [tailNumer,ite_eq_left (show idxSum p ≤ N by omega),
    show N-idxSum p=m by omega,Nat.cast_mul,Nat.cast_add,Nat.cast_sub he']
  push_cast
  rfl

private theorem tail_formula_aux {N : ℕ} (hn : 0 < N) (p : Triple)
    {m : ℕ} (he : idxSum p+m=N) :
    4*((N:ℝ)^2*(27*ways m*(1+5*(moment (p.1/N) (p.2.1/N) (p.2.2/N)
        - ((m:ℝ)*(1/N))^2/6 + m*(1/(N:ℝ))^2/2)))) =
    3*(tailNumer N p:ℝ) := by
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  rw [cast_tailNumer p he,cast_threeDist hn]
  generalize moment (p.1/N) (p.2.1/N) (p.2.2/N) = s
  unfold ways
  field_simp
  ring

theorem tail_formula {N : ℕ} (hn : 0 < N) (p : Triple) :
    4*((N:ℝ)^2*∑ q ∈ tri N, (if above q p then cost N q else 0)) =
    3*(tailNumer N p:ℝ) := by
  by_cases h : idxSum p ≤ N
  · let m := N - idxSum p
    have he : idxSum p + m = N := by unfold m; omega
    have hN : (0:ℝ) < N := by exact_mod_cast hn
    have hsum : (p.1:ℝ)/N+p.2.1/N+p.2.2/N+m*(1/(N:ℝ))=1 := by
      have hi : (p.1:ℝ)+p.2.1+p.2.2+m=N := by unfold idxSum at he; exact_mod_cast he
      field_simp
      exact hi
    rw [shift_sum N m p he]
    have ht (q : Triple) : cost N (translate p q) =
        major ((p.1:ℝ)/N+q.1*(1/(N:ℝ))) (p.2.1/N+q.2.1*(1/(N:ℝ)))
          (p.2.2/N+q.2.2*(1/(N:ℝ))) := by
      simp only [cost,translate,Nat.cast_add,add_div,mul_one_div]
    simp_rw [ht]
    rw [sum_major m _ _ _ _ hsum]
    exact tail_formula_aux hn p he
  rw [empty_tail N p (lt_of_not_ge h)]
  simp [tailNumer,h]

theorem sum_pointNumer {N : ℕ} (hn : 0 < N) (p : Triple) :
    4 * (∑ q ∈ tri N, if above q p then pointNumer N q else 0) =
      3 * tailNumer N p := by
  have h := tail_formula hn p
  rw [mul_sum] at h
  have he (q : Triple) : (N:ℝ)^2*(if above q p then cost N q else 0) =
      ((if above q p then pointNumer N q else 0 : ℕ):ℝ) := by
    split <;> simp [cast_pointNumer hn]
  simp_rw [he] at h
  exact_mod_cast h

end
end ChenTriangle.Angle

end PartAngleInteger

section PartAngleLimit

namespace ChenTriangle.Angle
open Finset Filter
open scoped Topology
noncomputable section

/-- Common expression for finite mesh h and the limiting mesh h=0.
The factor 1/6 accounting for permutations is included. -/
def cell (h x y z : ℝ) : ℝ :=
  let t := 1-x-y-z
  27/12 * max 0 (t+h) * max 0 (t+2*h) *
    (1+5*(moment x y z - t^2/6 + t*h/2))

def angleMass (x y z : ℝ) : ℝ :=
  let t := max 0 (1-x-y-z)
  27/12*t^2*(1+5*(moment x y z-t^2/6))

theorem cell_zero (x y z : ℝ) : cell 0 x y z = angleMass x y z := by
  unfold cell angleMass
  simp only [mul_zero,add_zero,zero_div]
  rcases le_total (1-x-y-z) 0 with h|h
  · rw [max_eq_left h]
    ring
  rw [max_eq_right h]
  ring

theorem tail_cell {N : ℕ} (hn : 0 < N) (p : Triple) :
    (tailNumer N p:ℝ)/(8*(N:ℝ)^4) =
      cell (1/(N:ℝ)) ((p.1:ℝ)/N) (p.2.1/N) (p.2.2/N) := by
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hi : (idxSum p:ℝ)=(p.1:ℝ)+p.2.1+p.2.2 := by unfold idxSum; push_cast; rfl
  unfold cell
  dsimp only
  by_cases hp : idxSum p ≤ N
  · let m := N-idxSum p
    have he : idxSum p+m=N := by unfold m; omega
    have hre : (idxSum p:ℝ)+m=N := by exact_mod_cast he
    have hv : 1-(p.1:ℝ)/N-p.2.1/N-p.2.2/N=m/N := by
      field_simp
      linarith
    rw [cast_tailNumer p he,cast_threeDist hn,hv,max_eq_right (by positivity),
      max_eq_right (by positivity)]
    generalize moment (p.1/N) (p.2.1/N) (p.2.2/N) = s
    field_simp
    ring
  have hq : (N:ℝ)+1 ≤ idxSum p := by exact_mod_cast (show N+1 ≤ idxSum p by omega)
  have he : 1-(p.1:ℝ)/N-p.2.1/N-p.2.2/N+1/N ≤ 0 := by
    field_simp
    linarith
  rw [max_eq_left he]
  simp [tailNumer,hp]

theorem tail_tendsto {N : ℕ → ℕ} {p : ℕ → Triple} {x y z : ℝ}
    (hn : Tendsto N atTop atTop)
    (hx : Tendsto (fun n => ((p n).1:ℝ)/N n) atTop (𝓝 x))
    (hy : Tendsto (fun n => ((p n).2.1:ℝ)/N n) atTop (𝓝 y))
    (hz : Tendsto (fun n => ((p n).2.2:ℝ)/N n) atTop (𝓝 z)) :
    Tendsto (fun n => (tailNumer (N n) (p n):ℝ)/(8*(N n:ℝ)^4))
      atTop (𝓝 (angleMass x y z)) := by
  have hh : Tendsto (fun n => (1:ℝ)/N n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hcell : Continuous (fun w : ℝ × ℝ × ℝ × ℝ =>
      cell w.1 w.2.1 w.2.2.1 w.2.2.2) := by
    unfold cell moment
    fun_prop
  rw [← cell_zero]
  have hc := (hcell.tendsto (0,x,y,z)).comp
    (hh.prodMk_nhds (hx.prodMk_nhds (hy.prodMk_nhds hz)))
  apply hc.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n hn'
  exact (tail_cell hn' (p n)).symm

end
end ChenTriangle.Angle

end PartAngleLimit

section PartPriceAngleKernel

namespace ChenTriangle.Price

abbrev Band := ℕ × ℕ

/-- The integer numerator for one triple of tail endpoints. -/
def tail (n a b c : ℕ) : ℕ :=
  let s := Nat.add (Nat.add a b) c
  if Nat.ble n s then 0 else
    let d := Nat.sub n s
    let e := Nat.mul d d
    let r := Nat.add (Nat.add (Nat.mul a a) (Nat.mul b b)) (Nat.mul c c)
    Nat.mul e (Nat.sub (Nat.add (Nat.mul 48 (Nat.mul n n)) (Nat.mul 90 r))
      (Nat.add (Nat.mul 60 (Nat.mul n s)) (Nat.mul 15 e)))

/-- Alternating three differences of the continuous angular tail. -/
def triple (n : ℕ) (a b c : Band) : ℕ :=
  let p := Nat.add
    (Nat.add (tail n a.1 b.1 c.1) (tail n a.1 b.2 c.2))
    (Nat.add (tail n a.2 b.1 c.2) (tail n a.2 b.2 c.1))
  let m := Nat.add
    (Nat.add (tail n a.2 b.2 c.2) (tail n a.2 b.1 c.1))
    (Nat.add (tail n a.1 b.2 c.1) (tail n a.1 b.1 c.2))
  Nat.sub p m

/-- Symmetry accumulates repeated arguments once. -/
def twice (n : ℕ) (a b : Band) : ℕ :=
  let p := Nat.add (Nat.add (tail n a.1 a.1 b.1) (tail n a.2 a.2 b.1))
     (Nat.mul 2 (tail n a.1 a.2 b.2))
  let m := Nat.add (Nat.add (tail n a.1 a.1 b.2) (tail n a.2 a.2 b.2))
     (Nat.mul 2 (tail n a.1 a.2 b.1))
  Nat.sub p m

def diag (n : ℕ) (a : Band) : ℕ :=
  Nat.sub (Nat.add (tail n a.1 a.1 a.1) (Nat.mul 3 (tail n a.1 a.2 a.2)))
    (Nat.add (tail n a.2 a.2 a.2) (Nat.mul 3 (tail n a.1 a.1 a.2)))

def onceSum (n : ℕ) (a b : Band) : Bands → ℕ
  | [] => 0
  | c :: t => Nat.add (triple n a b c) (onceSum n a b t)

def pairSum (n : ℕ) (a : Band) : Bands → ℕ
  | [] => 0
  | b :: t => Nat.add
      (Nat.add (twice n a b) (twice n b a))
      (Nat.add (Nat.mul 2 (onceSum n a b t)) (pairSum n a t))

def angleSum (n : ℕ) : Bands → ℕ
  | [] => 0
  | a :: t => Nat.add (diag n a)
      (Nat.add (Nat.mul 3 (pairSum n a t)) (angleSum n t))

noncomputable section
open ChenTriangle.Angle

def M (n x y z : ℕ) : ℝ :=
  angleMass ((x:ℝ)/n) ((y:ℝ)/n) ((z:ℝ)/n)

theorem M_comm (n a b c : ℕ) : M n a b c = M n b a c := by
  unfold M angleMass moment
  dsimp only
  rw [show (1:ℝ)-a/n-b/n-c/n=1-b/n-a/n-c/n by ring]
  ring

theorem M_swap (n a b c : ℕ) : M n a b c = M n a c b := by
  unfold M angleMass moment
  dsimp only
  rw [show (1:ℝ)-a/n-b/n-c/n=1-a/n-c/n-b/n by ring]
  ring

theorem tail_bound {n : ℕ} (hn : 0 < n) (a b c : ℕ) :
    8 * (n:ℝ)^4 * M n a b c = (tail n a b c : ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold tail M angleMass moment
  dsimp only
  simp only [Nat.ble_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  split
  next h =>
    have he : 1 - (a:ℝ)/n-b/n-c/n ≤ 0 := by
      have hi : (n:ℝ) ≤ a+b+c := by exact_mod_cast h
      field_simp
      linarith
    rw [max_eq_left he]
    simp
  next h =>
    have hx : a+b+c ≤ n := by omega
    have hi : (a:ℝ)+b+c ≤ n := by exact_mod_cast hx
    have he : 0 ≤ 1 - (a:ℝ)/n-b/n-c/n := by
      field_simp
      linarith
    rw [max_eq_right he]
    have hp : 60 * (n * (a+b+c)) + 15 * ((n-(a+b+c)) * (n-(a+b+c))) ≤
        48 * (n*n) + 90 * (a*a + b*b + c*c) := by
      have e : n-(a+b+c)+(a+b+c)=n := by omega
      have h1 : (a:ℤ)^2+b^2+c^2 ≥ 0 := by positivity
      have h2 : (a:ℤ) + b + c ≤ n := by exact_mod_cast hx
      zify [hx]
      nlinarith [sq_nonneg ((n:ℤ)-3*a),sq_nonneg ((n:ℤ)-3*b),
        sq_nonneg ((n:ℤ)-3*c),sq_nonneg ((a:ℤ)+b+c),
        mul_nonneg (show 0 ≤ (n:ℤ)-(a+b+c) by omega) (show 0 ≤ (a:ℤ)+b+c by positivity)]
    rw [Nat.cast_mul, Nat.cast_sub hp]
    push_cast [Nat.cast_sub hx]
    field_simp
    ring

def mixed (n : ℕ) (a b c : Band) : ℝ :=
  M n a.1 b.1 c.1 + M n a.1 b.2 c.2 + M n a.2 b.1 c.2 + M n a.2 b.2 c.1 -
  (M n a.2 b.2 c.2 + M n a.2 b.1 c.1 + M n a.1 b.2 c.1 + M n a.1 b.1 c.2)

theorem mixed_comm (n : ℕ) (a b c : Band) : mixed n a b c = mixed n b a c := by
  unfold mixed
  simp only [M_comm n a.1, M_comm n a.2]
  ring

theorem mixed_swap (n : ℕ) (a b c : Band) : mixed n a b c = mixed n a c b := by
  unfold mixed
  simp only [M_swap n _ b.1, M_swap n _ b.2]
  ring

theorem mixed_cycle (n : ℕ) (a b c : Band) : mixed n a b c = mixed n c a b := by
  rw [mixed_swap, mixed_comm]

theorem nat_sub_bound (a b : ℕ) : (a:ℝ) - b ≤ ((a-b:ℕ):ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (show a ≤ a - b + b by omega)

theorem triple_bound {n : ℕ} (hn : 0 < n) (a b c : Band) :
    8 * (n:ℝ)^4 * mixed n a b c ≤ triple n a b c := by
  unfold triple mixed
  simp only [Nat.sub_eq, Nat.add_eq]
  refine le_trans ?_ (nat_sub_bound _ _)
  simp only [mul_sub, mul_add, tail_bound hn, Nat.cast_add]
  exact le_of_eq (by ring)

theorem twice_bound {n : ℕ} (hn : 0 < n) (a b : Band) :
    8 * (n:ℝ)^4 * mixed n a a b ≤ twice n a b := by
  unfold twice mixed
  simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq]
  refine le_trans ?_ (nat_sub_bound _ _)
  simp only [mul_sub, mul_add, M_comm n a.2 a.1, tail_bound hn, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem diag_bound {n : ℕ} (hn : 0 < n) (a : Band) :
    8 * (n:ℝ)^4 * mixed n a a a ≤ diag n a := by
  unfold diag mixed
  simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq]
  refine le_trans ?_ (nat_sub_bound _ _)
  simp only [mul_sub, mul_add, M_comm n a.2 a.1, M_swap n _ a.2 a.1,
    tail_bound hn, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)

end
end ChenTriangle.Price

end PartPriceAngleKernel

section PartSimd

namespace ChenTriangle.Simd

open Finset

/-- Guard bit in a field of width b. -/
def guard (b : ℕ) := Nat.shiftLeft 1 (b-1)

/-- One guard bit in every active field. -/
def heads (b G : ℕ) := Nat.shiftLeft G (b-1)

/-- All occupied lanes satisfy X ≤ Y. -/
def allLE (b G X Y : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add Y (heads b G)) X) (heads b G)) (heads b G)

/-- Select the lower bits of guarded, nonnegative differences. -/
def positive (b G Z : ℕ) : ℕ :=
  Nat.land Z (Nat.mul (Nat.sub (guard b) 1)
    (Nat.shiftRight (Nat.land Z (heads b G)) (b-1)))

def pdiff (b G X Y : ℕ) : ℕ :=
  positive b G (Nat.sub (Nat.add X (heads b G)) Y)

def pmin (b G X Y : ℕ) : ℕ := Nat.sub X (pdiff b G X Y)

def pmax (b G X Y : ℕ) : ℕ := Nat.add Y (pdiff b G X Y)

/-- Extract an unsigned digit in radix 2^b. -/
def fetch (b offset X : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight X (b*offset)) (Nat.sub (Nat.shiftLeft 1 b) 1)

def firstMoment (b h X W₁ : ℕ) := fetch b h (Nat.mul X W₁)

def secondMoment (b h X W₂ : ℕ) := fetch b (2*h) (Nat.mul (Nat.mul X X) W₂)

def variance (total c E E₂ : ℕ) :=
  Nat.sub (Nat.add E₂ (Nat.mul total (Nat.mul c c))) (Nat.mul (Nat.mul 2 c) E)

/-- Addresses obtained by interpreting four binary digits in base three. -/
def position (i : ℕ) : ℕ := (Nat.mod i 2) + 3*((Nat.mod (i/2) 2)) + 9*((Nat.mod (i/4) 2)) + 27*((Nat.mod (i/8) 2))

variable {ι : Type*}

/-- A specification for either contiguous or sparse packed vectors. -/
def pack (b : ℕ) (I : Finset ι) (e x : ι → ℕ) : ℕ :=
  ∑ i ∈ I, x i * (2^b)^(e i)

def unit (b : ℕ) (I : Finset ι) (e : ι → ℕ) := pack b I e (fun _ => 1)

def weights (b h r : ℕ) (I : Finset ι) (e w : ι → ℕ) :=
  pack b I (fun i => r*(h-e i)) w

structure Layout (h : ℕ) (I : Finset ι) (e : ι → ℕ) : Prop where
  bound : ∀ i ∈ I, e i ≤ h
  diagonal : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
    e i + e j = 2 * e k → i = k ∧ j = k

theorem Layout.injOn {h : ℕ} {I : Finset ι} {e : ι → ℕ} (a : Layout h I e) :
    Set.InjOn e I := by
  intro i hi j hj hij
  exact (a.diagonal i hi i hi j hj (by omega)).1

private theorem trit {x y z a b c : ℕ}
    (h : (Nat.mod x 2) + 3*a + ((Nat.mod y 2) + 3*b) = 2*((Nat.mod z 2) + 3*c)) :
    (Nat.mod x 2) = (Nat.mod z 2) ∧ (Nat.mod y 2) = (Nat.mod z 2) ∧ a+b=2*c := by
  have two (n : ℕ) : (Nat.mod n 2) = 0 ∨ (Nat.mod n 2) = 1 := by
    have h : Nat.mod n 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  rcases two x with hx|hx <;> rcases two y with hy|hy <;> rcases two z with hz|hz <;>
    rw [hx,hy,hz] at h ⊢ <;> omega

private theorem restore (n : ℕ) (hn : n < 16) :
    n = (Nat.mod n 2) + 2*((Nat.mod (n/2) 2)) + 4*((Nat.mod (n/4) 2)) + 8*((Nat.mod (n/8) 2)) := by
  interval_cases n <;> decide

theorem vertices16 : Layout 40 (range 16) position := by
  constructor
  · intro i hi
    simp only [mem_range] at hi
    interval_cases i <;> decide
  · intro i hi j hj k hk
    simp only [mem_range] at hi hj hk
    intro heq
    let lane (n : ℕ) := (Nat.mod n 2) + 3*((Nat.mod (n/2) 2) + 3*((Nat.mod (n/4) 2) + 3*((Nat.mod (n/8) 2))))
    have h₀ : lane i + lane j = 2*lane k := by
      have hl (n : ℕ) : lane n = position n := by unfold lane position; ring
      simpa only [hl] using heq
    unfold lane at h₀
    obtain ⟨a₀,b₀,h₁⟩ := trit h₀
    obtain ⟨a₁,b₁,h₂⟩ := trit h₁
    obtain ⟨a₂,b₂,h₃⟩ := trit h₂
    obtain ⟨a₃,b₃,_⟩ := trit (x := i/8) (y := j/8) (z := k/8)
      (a := 0) (b := 0) (c := 0) (by simpa using h₃)
    constructor
    · rw [restore i hi, a₀, a₁, a₂, a₃, ← restore k hk]
    · rw [restore j hj, b₀, b₁, b₂, b₃, ← restore k hk]

theorem vertices8 : Layout 13 (range 8) position := by
  constructor
  · intro i hi
    simp only [mem_range] at hi
    interval_cases i <;> decide
  · intro i hi j hj k hk
    exact vertices16.diagonal i (mem_range.mpr ((mem_range.mp hi).trans (by decide)))
      j (mem_range.mpr ((mem_range.mp hj).trans (by decide)))
      k (mem_range.mpr ((mem_range.mp hk).trans (by decide)))

end ChenTriangle.Simd

end PartSimd

section PartSimdPack

namespace ChenTriangle.Simd

open Finset

variable {ι : Type*} {b : ℕ} {I : Finset ι} {e x y : ι → ℕ}

theorem pack_congr (h : ∀ i ∈ I, x i = y i) : pack b I e x = pack b I e y :=
  sum_congr rfl fun i hi => by rw [h i hi]

theorem pack_add (b : ℕ) (I : Finset ι) (e x y : ι → ℕ) :
    pack b I e x + pack b I e y = pack b I e (fun i => x i + y i) := by
  simp only [pack, add_mul, sum_add_distrib]

theorem pack_mul (b c : ℕ) (I : Finset ι) (e x : ι → ℕ) :
    c * pack b I e x = pack b I e (fun i => c * x i) := by
  simp only [pack, mul_sum, mul_assoc]

theorem pack_const (b c : ℕ) (I : Finset ι) (e : ι → ℕ) :
    c * unit b I e = pack b I e (fun _ => c) := by
  simp only [unit, pack_mul, mul_one]

theorem pack_sub (h : ∀ i ∈ I, y i ≤ x i) :
    pack b I e x - pack b I e y = pack b I e (fun i => x i - y i) := by
  unfold pack
  rw [← sum_tsub_distrib I (fun i hi => Nat.mul_le_mul_right _ (h i hi))]
  simp only [Nat.sub_mul]

private theorem lift_land (a c j : ℕ) :
    ((a * 2^j) &&& (c * 2^j)) = (a &&& c)*2^j := by
  simp only [← Nat.shiftLeft_eq, Nat.shiftLeft_and_distrib]

private theorem step_land {u v b : ℕ} (hu : u < 2^b) (hv : v < 2^b) (a c : ℕ) :
    ((u + 2^b*a) &&& (v + 2^b*c)) = (u &&& v) + 2^b*(a &&& c) := by
  have hb : 0 < 2^b := by positivity
  rw [← Nat.div_add_mod ((u + 2^b*a) &&& (v + 2^b*c)) (2^b)]
  simp only [Nat.and_div_two_pow, Nat.and_mod_two_pow,
    Nat.add_mul_div_left _ _ hb, Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv, Nat.mod_eq_of_lt hu,
    Nat.mod_eq_of_lt hv, zero_add]
  exact add_comm _ _

private theorem strip {i : ι} [DecidableEq ι] (hi : i ∈ I)
    (hmin : ∀ j ∈ I.erase i, e i < e j) (b : ℕ) (x : ι → ℕ) :
    pack b I e x = (x i + 2^b *
      pack b (I.erase i) (fun j => e j - (e i+1)) x) * 2^(b*e i) := by
  unfold pack
  rw [← add_sum_erase I _ hi, add_mul, mul_sum, sum_mul, pow_mul]
  refine congrArg (_+·) (sum_congr rfl ?_)
  intro j hj
  have h : e j - (e i+1) + 1 + e i = e j := by have := hmin j hj; omega
  calc
    x j * (2^b)^(e j) =
        x j * (2^b)^(e j - (e i+1) + 1 + e i) := congrArg (fun z => x j*(2^b)^z) h.symm
    _ = _ := by rw [pow_add, pow_succ]; ring

theorem pack_land (he : Set.InjOn e I) (hx : ∀ i ∈ I, x i < 2^b)
    (hy : ∀ i ∈ I, y i < 2^b) :
    (pack b I e x &&& pack b I e y) = pack b I e (fun i => x i &&& y i) := by
  classical
  induction I using Finset.strongInductionOn generalizing e with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with h|h
    · simp [h, pack]
    obtain ⟨i,hi,hmin⟩ := exists_min_image I e h
    have hm (j : ι) (hj : j ∈ I.erase i) : e i < e j := by
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      exact (hmin j hj).lt_of_ne fun h => hne (he hj hi h.symm)
    have hinj : Set.InjOn (fun j => e j - (e i+1)) (I.erase i) := by
      intro j hj k hk heq
      apply he (mem_of_mem_erase hj) (mem_of_mem_erase hk)
      have hj' := hm j hj
      have hk' := hm k hk
      dsimp only at heq
      omega
    rw [strip hi hm b x, strip hi hm b y, strip hi hm b (fun j => x j &&& y j),
      lift_land, step_land (hx i hi) (hy i hi),
      ih (I.erase i) (erase_ssubset hi) hinj
        (fun j hj => hx j (mem_of_mem_erase hj)) (fun j hj => hy j (mem_of_mem_erase hj))]

end ChenTriangle.Simd

end PartSimdPack

section PartSimdCompare

namespace ChenTriangle.Simd

open Finset

variable {ι : Type*} {b : ℕ} {I : Finset ι} {e x y : ι → ℕ}

theorem guard_eq (b : ℕ) : guard b = 2^(b-1) := by
  change (1:ℕ) <<< (b-1) = _
  simp only [Nat.shiftLeft_eq, one_mul]

theorem radix_eq (hb : 0 < b) : 2^b = guard b + guard b := by
  rw [guard_eq, ← two_mul, ← pow_succ', Nat.sub_add_cancel hb]

theorem heads_eq (b G : ℕ) : heads b G = guard b * G := by
  change G <<< (b-1) = _
  rw [Nat.shiftLeft_eq, guard_eq, mul_comm]

private theorem head_test {z : ℕ} (hz : z < guard b + guard b) :
    (z &&& guard b) = if guard b ≤ z then guard b else 0 := by
  rw [guard_eq] at hz ⊢

  have hp : 0 < 2^(b-1) := by positivity
  rw [← Nat.div_add_mod (z &&& 2^(b-1)) (2^(b-1)),
    Nat.and_div_two_pow, Nat.and_mod_two_pow, Nat.mod_self,
    Nat.div_self hp, Nat.and_zero, add_zero]
  split
  next h =>
    have h₁ : z / 2^(b-1) = 1 := by
      have := Nat.div_eq_of_lt (show z-2^(b-1) < 2^(b-1) from by omega)
      have hh := Nat.add_mul_div_left (z-2^(b-1)) 1 hp
      rw [this, zero_add, mul_one, Nat.sub_add_cancel h] at hh
      exact hh
    simp only [h₁, Nat.and_self, mul_one]
  next h =>
    simp [Nat.div_eq_of_lt (Nat.lt_of_not_ge h)]

private theorem guarded {x y : ℕ} (hx : x < guard b) (hy : y < guard b) :
    ((x + guard b - y) &&& guard b) = guard b * (if y ≤ x then 1 else 0) := by
  rw [head_test (by omega)]
  split_ifs <;> omega

private theorem select {x y : ℕ} (hx : x < guard b) (_hy : y < guard b) :
    ((x + guard b - y) &&& ((guard b - 1) * (if y ≤ x then 1 else 0))) = x-y := by
  by_cases h : y ≤ x
  · rw [ite_eq_left h, mul_one, guard_eq, Nat.and_two_pow_sub_one_eq_mod,
      ← guard_eq, show x + guard b - y = (x-y) + guard b from by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [ite_eq_right h,mul_zero,Nat.and_zero]
    omega

private theorem flags (hb : 0 < b) (he : Set.InjOn e I)
    (hx : ∀ i ∈ I, x i < guard b) (hy : ∀ i ∈ I, y i < guard b) :
    ((pack b I e x + heads b (unit b I e) - pack b I e y) &&& heads b (unit b I e)) =
      guard b * pack b I e (fun i => if y i ≤ x i then 1 else 0) := by
  rw [heads_eq, pack_const, pack_add, pack_sub (fun i hi => by have := hy i hi; omega),
    pack_land he (fun i hi => by rw [radix_eq hb]; have := hx i hi; omega)
      (fun i hi => by rw [radix_eq hb]; have := hx i hi; omega), pack_mul]
  exact pack_congr fun i hi => guarded (hx i hi) (hy i hi)

theorem allLE_iff (hb : 0 < b) (he : Set.InjOn e I)
    (hx : ∀ i ∈ I, x i < guard b) (hy : ∀ i ∈ I, y i < guard b) :
    allLE b (unit b I e) (pack b I e x) (pack b I e y) = true ↔ ∀ i ∈ I, x i ≤ y i := by
  change (((pack b I e y + heads b (unit b I e) - pack b I e x) &&&
    heads b (unit b I e)) == heads b (unit b I e)) = true ↔ _
  rw [Nat.beq_eq_true_eq, flags hb he hy hx, heads_eq]
  constructor
  · intro h i hi
    by_contra h₁
    have h₂ : pack b I e (fun j => if x j ≤ y j then 1 else 0) < unit b I e := by
      refine sum_lt_sum (fun j _ => Nat.mul_le_mul_right _ (by dsimp only; split <;> omega)) ⟨i,hi,?_⟩
      dsimp only
      rw [ite_eq_right h₁, zero_mul, one_mul]
      positivity
    have hg : 0 < guard b := by rw [guard_eq]; positivity
    exact (Nat.mul_lt_mul_of_pos_left h₂ hg).ne h
  · intro h
    exact congrArg (guard b * ·) (pack_congr fun i hi => ite_eq_left (h i hi))

theorem pdiff_pack (hb : 0 < b) (he : Set.InjOn e I)
    (hx : ∀ i ∈ I, x i < guard b) (hy : ∀ i ∈ I, y i < guard b) :
    pdiff b (unit b I e) (pack b I e x) (pack b I e y) =
      pack b I e (fun i => x i - y i) := by
  let Z := pack b I e x + heads b (unit b I e) - pack b I e y
  change (Z &&& ((guard b - 1) * ((Z &&& heads b (unit b I e)) >>> (b-1)))) = _
  have hf := flags hb he hx hy
  change (Z &&& heads b (unit b I e)) = _ at hf
  rw [hf, Nat.shiftRight_eq_div_pow, ← guard_eq, Nat.mul_div_right _ (by rw [guard_eq]; positivity),
    pack_mul]
  unfold Z
  rw [heads_eq, pack_const, pack_add, pack_sub (fun i hi => by have := hy i hi; omega),
    pack_land he (fun i hi => by rw [radix_eq hb]; have := hx i hi; omega)
      (fun i hi => by
       have := hx i hi
       rw [radix_eq hb]
       split <;> simp only [mul_one,mul_zero] <;> omega)]
  exact pack_congr fun i hi => select (hx i hi) (hy i hi)

theorem pmin_pack (hb : 0 < b) (he : Set.InjOn e I)
    (hx : ∀ i ∈ I, x i < guard b) (hy : ∀ i ∈ I, y i < guard b) :
    pmin b (unit b I e) (pack b I e x) (pack b I e y) =
      pack b I e (fun i => min (x i) (y i)) := by
  change pack b I e x - pdiff _ _ _ _ = _
  rw [pdiff_pack hb he hx hy, pack_sub (fun _ _ => Nat.sub_le _ _)]
  exact pack_congr fun i _ => by omega

theorem pmax_pack (hb : 0 < b) (he : Set.InjOn e I)
    (hx : ∀ i ∈ I, x i < guard b) (hy : ∀ i ∈ I, y i < guard b) :
    pmax b (unit b I e) (pack b I e x) (pack b I e y) =
      pack b I e (fun i => max (x i) (y i)) := by
  change pack b I e y + pdiff _ _ _ _ = _
  rw [pdiff_pack hb he hx hy, pack_add]
  exact pack_congr fun i _ => by omega

end ChenTriangle.Simd

end PartSimdCompare

section PartSieveLayerBox

namespace ChenTriangle.LayerBox

noncomputable section

/-- Coordinates k, p, u, v used for the level and the three sieve ratios. -/
structure Point where
  k : ℝ
  p : ℝ
  u : ℝ
  v : ℝ

abbrev Vertex := Bool × Bool × Bool × Bool

def UnitPoint (s : Point) : Prop :=
  s.k ∈ Set.Icc 0 1 ∧ s.p ∈ Set.Icc 0 1 ∧ s.u ∈ Set.Icc 0 1 ∧ s.v ∈ Set.Icc 0 1

def Inside (lo hi r : Point) : Prop :=
  r.k ∈ Set.Icc lo.k hi.k ∧ r.p ∈ Set.Icc lo.p hi.p ∧
    r.u ∈ Set.Icc lo.u hi.u ∧ r.v ∈ Set.Icc lo.v hi.v

def edge (s a b : ℝ) : ℝ := s*b+(1-s)*a

def coord (lo hi s : Point) : Point :=
  ⟨edge s.k lo.k hi.k,edge s.p lo.p hi.p,edge s.u lo.u hi.u,edge s.v lo.v hi.v⟩

def corner (lo hi : Point) (i : Vertex) : Point :=
  ⟨if i.1 then hi.k else lo.k,if i.2.1 then hi.p else lo.p,
    if i.2.2.1 then hi.u else lo.u,if i.2.2.2 then hi.v else lo.v⟩

def bit (s : ℝ) (b : Bool) : ℝ := if b then s else 1-s

def basis (s : Point) (i : Vertex) : ℝ :=
  bit s.k i.1 * bit s.p i.2.1 * bit s.u i.2.2.1 * bit s.v i.2.2.2

/-- Multiaffine interpolation of the sixteen prescribed vertex values. -/
def interp (f : Vertex → ℝ) (s : Point) : ℝ := ∑ i, basis s i * f i

def MultiAffine (f : Point → ℝ) : Prop :=
  ∀ lo hi s, f (coord lo hi s) = interp (fun i => f (corner lo hi i)) s

private theorem edge_exists {a b x : ℝ} (h : x ∈ Set.Icc a b) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, edge t a b = x := by
  obtain ⟨ha,hb⟩ := h
  rcases (ha.trans hb).eq_or_lt with he|hlt
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by unfold edge; linarith⟩
  have hpos := sub_pos.mpr hlt
  refine ⟨(x-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr ha) hpos.le,
    (div_le_one hpos).mpr (by linarith)⟩,?_⟩
  unfold edge
  field_simp
  ring

theorem Inside.exists_coord {lo hi r : Point} (h : Inside lo hi r) :
    ∃ s, UnitPoint s ∧ coord lo hi s = r := by
  obtain ⟨hk,hp,hu,hv⟩ := h
  obtain ⟨k,hk,ek⟩ := edge_exists hk
  obtain ⟨p,hp,ep⟩ := edge_exists hp
  obtain ⟨u,hu,eu⟩ := edge_exists hu
  obtain ⟨v,hv,ev⟩ := edge_exists hv
  refine ⟨⟨k,p,u,v⟩,⟨hk,hp,hu,hv⟩,?_⟩
  simp only [coord,ek,ep,eu,ev]

theorem basis_nonneg {s : Point} (hs : UnitPoint s) (i : Vertex) : 0 ≤ basis s i := by
  have hbit {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) (j : Bool) : 0 ≤ bit t j := by
    cases j
    · exact sub_nonneg.mpr h.2
    · exact h.1
  exact mul_nonneg (mul_nonneg (mul_nonneg (hbit hs.1 _) (hbit hs.2.1 _))
    (hbit hs.2.2.1 _)) (hbit hs.2.2.2 _)

private def blendV (f : Vertex → ℝ) (s : Point) (i j k : Bool) :=
  edge s.v (f (i,j,k,false)) (f (i,j,k,true))

private def blendU (f : Vertex → ℝ) (s : Point) (i j : Bool) :=
  edge s.u (blendV f s i j false) (blendV f s i j true)

private def blendP (f : Vertex → ℝ) (s : Point) (i : Bool) :=
  edge s.p (blendU f s i false) (blendU f s i true)

private theorem interp_expand (f : Vertex → ℝ) (s : Point) :
    interp f s = edge s.k (blendP f s false) (blendP f s true) := by
  simp only [interp,Fintype.sum_prod_type,Fintype.sum_bool,basis,bit,ite_true,
    Bool.false_eq_true,ite_false,blendP,blendU,blendV,edge,mul_add,mul_assoc]

theorem interp_const (c : ℝ) (s : Point) : interp (fun _ => c) s = c := by
  have he (t : ℝ) : edge t c c = c := by unfold edge; ring
  simp only [interp_expand,blendP,blendU,blendV,he]

theorem basis_sum (s : Point) : ∑ i, basis s i = 1 := by
  simpa [interp] using interp_const 1 s

theorem interp_mono {f g : Vertex → ℝ} {s : Point} (hs : UnitPoint s)
    (h : ∀ i, f i ≤ g i) : interp f s ≤ interp g s :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (basis_nonneg hs i)

theorem interp_add (f g : Vertex → ℝ) (s : Point) :
    interp (fun i => f i + g i) s = interp f s + interp g s := by
  simp only [interp,mul_add,Finset.sum_add_distrib]

theorem interp_sub (f g : Vertex → ℝ) (s : Point) :
    interp (fun i => f i - g i) s = interp f s - interp g s := by
  simp only [interp,mul_sub,Finset.sum_sub_distrib]

theorem interp_mul (c : ℝ) (f : Vertex → ℝ) (s : Point) :
    interp (fun i => c*f i) s = c * interp f s := by
  unfold interp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem interp_div (f : Vertex → ℝ) (c : ℝ) (s : Point) :
    interp (fun i => f i/c) s = interp f s / c := by
  simp only [interp,Finset.sum_div,mul_div_assoc]

/-- Affinity in each variable implies the explicit product expansion.
Degenerate boxes are allowed in every coordinate. -/
theorem MultiAffine.of_axes {f : Point → ℝ}
    (hk : ∀ t a b p u v, f ⟨edge t a b,p,u,v⟩ = edge t (f ⟨a,p,u,v⟩) (f ⟨b,p,u,v⟩))
    (hp : ∀ t a b k u v, f ⟨k,edge t a b,u,v⟩ = edge t (f ⟨k,a,u,v⟩) (f ⟨k,b,u,v⟩))
    (hu : ∀ t a b k p v, f ⟨k,p,edge t a b,v⟩ = edge t (f ⟨k,p,a,v⟩) (f ⟨k,p,b,v⟩))
    (hv : ∀ t a b k p u, f ⟨k,p,u,edge t a b⟩ = edge t (f ⟨k,p,u,a⟩) (f ⟨k,p,u,b⟩)) :
    MultiAffine f := by
  intro lo hi s
  simp only [coord,interp_expand,blendP,blendU,blendV,corner,
    ite_true,Bool.false_eq_true,ite_false,hk,hp,hu,hv]

theorem MultiAffine.le_of_corners {f g : Point → ℝ} {lo hi r : Point}
    (hf : MultiAffine f) (hg : MultiAffine g) (hr : Inside lo hi r)
    (h : ∀ i, f (corner lo hi i) ≤ g (corner lo hi i)) :
    f r ≤ g r := by
  obtain ⟨s,hs,rfl⟩ := hr.exists_coord
  rw [hf,hg]
  exact interp_mono hs h

def level (r : Point) : ℝ := 5/8-r.k

def third (r : Point) : ℝ := r.u*(level r-r.p)

def fourth (r : Point) : ℝ := r.v*(level r-r.p-third r)

def safety (r : Point) : ℝ := r.p+3*third r

theorem level_affine : MultiAffine level := by
  apply MultiAffine.of_axes <;> intros <;> simp only [level,edge] <;> ring

theorem p_affine : MultiAffine Point.p := by
  apply MultiAffine.of_axes <;> intros <;> simp only [edge] <;> ring

theorem third_affine : MultiAffine third := by
  apply MultiAffine.of_axes <;> intros <;> simp only [third,level,edge] <;> ring

theorem fourth_affine : MultiAffine fourth := by
  apply MultiAffine.of_axes <;> intros <;> simp only [fourth,third,level,edge] <;> ring

theorem safety_affine : MultiAffine safety := by
  apply MultiAffine.of_axes <;> intros <;> simp only [safety,third,level,edge] <;> ring

end
end ChenTriangle.LayerBox

end PartSieveLayerBox

section PartSimdVertex

namespace ChenTriangle.Simd

open Finset LayerBox

def width : ℕ := 160

def address (i : Vertex) : ℕ :=
  i.1.toNat + 3 * i.2.1.toNat + 9 * i.2.2.1.toNat + 27 * i.2.2.2.toNat

def number (i : Vertex) : ℕ :=
  i.1.toNat + 2 * i.2.1.toNat + 4 * i.2.2.1.toNat + 8 * i.2.2.2.toNat

def vec (x : Vertex → ℕ) := pack width univ address x

def G : ℕ :=
  Nat.mul (Nat.mul (Nat.add 1 (Nat.shiftLeft 1 width)) (Nat.add 1 (Nat.shiftLeft 1 (3*width))))
    (Nat.mul (Nat.add 1 (Nat.shiftLeft 1 (9*width))) (Nat.add 1 (Nat.shiftLeft 1 (27*width))))

def fill (x : ℕ) := Nat.mul x G
def lower (X Y : ℕ) := pmin width G X Y
def upper (X Y : ℕ) := pmax width G X Y
def cut (X Y : ℕ) := pdiff width G X Y
def below (X Y : ℕ) := allLE width G X Y

private theorem number_spec (i : Vertex) :
    number i < 16 ∧ position (number i) = address i := by
  rcases i with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem number_inj : Function.Injective number := by
  intro i j h
  rcases i with ⟨a,b,c,d⟩
  rcases j with ⟨w,x,y,z⟩
  have hb (t : Bool) : t.toNat < 2 := by cases t <;> decide
  have hb' : ∀ n m : Bool, n.toNat = m.toNat → n = m := by decide
  have ha := hb a
  have hc := hb b
  have hd := hb c
  have he := hb d
  have hw := hb w
  have hx := hb x
  have hy := hb y
  have hz := hb z
  simp only [number] at h
  have eq₁ := hb' a w (by omega)
  have eq₂ := hb' b x (by omega)
  have eq₃ := hb' c y (by omega)
  have eq₄ := hb' d z (by omega)
  rw [eq₁,eq₂,eq₃,eq₄]

theorem vertexLayout : Layout 40 univ address := by
  have hmem (i : Vertex) : number i ∈ range 16 := mem_range.mpr (number_spec i).1
  constructor
  · intro i _
    rw [← (number_spec i).2]
    exact vertices16.bound _ (hmem i)
  · intro i _ j _ k _ h
    rw [← (number_spec i).2, ← (number_spec j).2, ← (number_spec k).2] at h
    have hh := vertices16.diagonal _ (hmem i) _ (hmem j) _ (hmem k) h
    exact ⟨number_inj hh.1, number_inj hh.2⟩

theorem G_eq : G = unit width univ address := by
  simp only [unit,pack,Fintype.sum_prod_type,Fintype.sum_bool]
  decide +kernel

theorem fill_vec (c : ℕ) : fill c = vec (fun _ => c) := by
  change c*G = _
  rw [G_eq,pack_const]
  rfl

theorem add_vec (x y : Vertex → ℕ) :
    vec x + vec y = vec (fun i => x i + y i) := pack_add _ _ _ _ _

theorem mul_vec (c : ℕ) (x : Vertex → ℕ) :
    c * vec x = vec (fun i => c * x i) := pack_mul _ _ _ _ _

theorem sub_vec {x y : Vertex → ℕ} (h : ∀ i, y i ≤ x i) :
    vec x - vec y = vec (fun i => x i - y i) := pack_sub (fun i _ => h i)

theorem div_vec {d : ℕ} {x : Vertex → ℕ} (hd : 0 < d) (hx : ∀ i, d ∣ x i) :
    vec x / d = vec (fun i => x i / d) := by
  have h : d * vec (fun i => x i / d) = vec x := by
    rw [mul_vec]
    exact congrArg vec (funext fun i => Nat.mul_div_cancel' (hx i))
  exact congrArg (· / d) h.symm |>.trans (Nat.mul_div_right _ hd)

variable {x y : Vertex → ℕ}

def Small (x : Vertex → ℕ) := ∀ i, x i < guard width

theorem cut_vec (hx : Small x) (hy : Small y) :
    cut (vec x) (vec y) = vec (fun i => x i - y i) := by
  unfold cut vec
  rw [G_eq]
  exact pdiff_pack (by decide) vertexLayout.injOn (fun i _ => hx i) (fun i _ => hy i)

theorem lower_vec (hx : Small x) (hy : Small y) :
    lower (vec x) (vec y) = vec (fun i => min (x i) (y i)) := by
  unfold lower vec
  rw [G_eq]
  exact pmin_pack (by decide) vertexLayout.injOn (fun i _ => hx i) (fun i _ => hy i)

theorem upper_vec (hx : Small x) (hy : Small y) :
    upper (vec x) (vec y) = vec (fun i => max (x i) (y i)) := by
  unfold upper vec
  rw [G_eq]
  exact pmax_pack (by decide) vertexLayout.injOn (fun i _ => hx i) (fun i _ => hy i)

theorem below_vec (hx : Small x) (hy : Small y) :
    below (vec x) (vec y) = true ↔ ∀ i, x i ≤ y i := by
  unfold below vec
  rw [G_eq, allLE_iff (by decide) vertexLayout.injOn
    (fun i _ => hx i) (fun i _ => hy i)]
  simp

end ChenTriangle.Simd

end PartSimdVertex

section PartPackWindows

namespace ChenTriangle.Price

namespace Win

open Simd

/-- Endpoint words, with their two integer ordering keys. -/
structure Item where
  a : ℕ
  b : ℕ
  left : ℕ
  right : ℕ

def score (F : Frame) (x : ℕ) : ℕ := firstMoment width 40 x F.w₁

def prefer (a b : Item) : Bool :=
  Nat.ble (Nat.succ a.left) b.left ||
  (Nat.beq a.left b.left && Nat.ble (Nat.succ b.right) a.right)

def put (a : Item) : List Item → List Item
  | [] => [a]
  | b::bs => if prefer a b then a::b::bs else b::put a bs

/-- Clamp while shifted. A negative upper endpoint makes the all-lane
test fail before subtracting the offset. -/
def offer (F : Frame) (low high a b off : ℕ) (xs : List Item) : List Item :=
  let u := upper a (Nat.add low off)
  let v := lower b (Nat.add high off)
  if below u v then
    let l := Nat.sub u off
    let r := Nat.sub v off
    put ⟨l,r,score F l,score F r⟩ xs
  else xs

def retain (headKey lastLeft : ℕ) : List Item → Bands
  | [] => []
  | x::xs =>
    if Nat.ble headKey x.right && below lastLeft x.b then
      (x.a,x.b) :: retain (Nat.succ x.right) (upper lastLeft x.a) xs
    else retain headKey lastLeft xs

/-- The second output stores the current left endpoint and the suffix
minimum of right endpoints, in the original order. -/
def suffix (high : ℕ) : Bands → ℕ × Bands
  | [] => (high,[])
  | x::xs =>
    let y := suffix high xs
    let b := lower x.2 y.1
    (b,(x.1,b)::y.2)

def keepGap (a b : ℕ) (xs : Bands) : Bands :=
  if below b a then xs else (a,upper a b)::xs

def forward (low high : ℕ) : Bands → Bands
  | [] => keepGap low high []
  | x::xs => keepGap low x.1 (forward x.2 high xs)

def collect (low high : ℕ) (xs : List Item) : Bands :=
  forward low high (suffix high (retain 0 low xs)).2

def pick (F : Frame) (a b c : ℕ) : ℕ :=
  let m := score F a
  let n := score F b
  let p := score F c
  if Nat.ble m n then (if Nat.ble m p then a else c)
  else (if Nat.ble n p then b else c)

def alpha (F : Frame) := Nat.sub (fill (Nat.div F.scale 4)) (Nat.mul 2 F.k)

def beta (F : Frame) := Nat.add (fill (Nat.div F.scale 4)) (Nat.mul 2 (Nat.div F.k 3))

def twoSevenths (F : Frame) := fill (Nat.mul 2 (Nat.div F.scale 7))

def threeSevenths (F : Frame) := fill (Nat.mul 3 (Nat.div F.scale 7))

def ell (F : Frame) := Nat.sub (fill (Nat.mul 3 (Nat.div F.scale 8))) (Nat.mul 5 (Nat.div F.k 3))

def rho (F : Frame) := Nat.add (fill (Nat.mul 3 (Nat.div F.scale 8))) F.k

def half (F : Frame) := Nat.div F.p 2

def height (F : Frame) : ℕ :=
  pick F (cut (half F) F.z)
    (cut (fill (Nat.mul 5 (Nat.div F.scale 24))) (half F))
    (cut (alpha F) (half F))

/-- Insert both reflections of an interval around m. -/
def reflectPair (F : Frame) (high l r m : ℕ) (xs : List Item) : List Item :=
  let ys := offer F 0 high l r m xs
  offer F 0 high (Nat.add m l) (Nat.add m r) (Nat.add l r) ys

def dWindows (F : Frame) : List Item :=
  let l := alpha F
  let r := beta F
  let high := height F
  let xs := reflectPair F high l r (Nat.add (half F) F.z) []
  if F.late then
    let lower4 := upper l (cut (Nat.add (Nat.add F.p F.z) F.w) (twoSevenths F))
    let m := Nat.add (half F) F.w
    let ys := reflectPair F high lower4 r m xs
    reflectPair F high lower4 r (Nat.add m F.z) ys
  else xs

def sourcePair (F : Frame) (q : ℕ) (xs : List Item) : List Item :=
  offer F (twoSevenths F) (threeSevenths F) q (lower (Nat.add q F.k) (ell F)) 0 xs

def tWindows (F : Frame) : List Item :=
  let low := twoSevenths F
  let high := threeSevenths F
  let l := ell F
  let r := rho F
  let xs := offer F low high l r 0 []
  let ys := offer F low high l r F.z xs
  let zs := sourcePair F F.p ys
  let ts := sourcePair F (Nat.add F.p F.z) zs
  if F.late then
    let us := offer F low high l r F.w ts
    sourcePair F (Nat.add F.p F.w) us
  else ts

end Win

def dBands (f : Frame) : ℕ × Bands :=
  (Win.height f,Win.collect 0 (Win.height f) (Win.dWindows f))

def tBands (f : Frame) : Bands :=
  Win.collect (Win.twoSevenths f) (Win.threeSevenths f) (Win.tWindows f)

end ChenTriangle.Price

end PartPackWindows

section PartSimdFrame

namespace ChenTriangle.Price

open LayerBox Simd

/-- Two low-order and two high-order binary choices. -/
def plane (r a b c d : ℕ) :=
  Nat.add (Nat.add a (Nat.shiftLeft b (width*r)))
    (Nat.shiftLeft (Nat.add c (Nat.shiftLeft d (width*r))) (width*(3*r)))

def flat (r : ℕ) := plane r 1 1 1 1

def budget : ℕ := 860160

def Box.rawK (b : Box) := plane 1 b.k₀ b.k₁ b.k₀ b.k₁

def Box.rawP (b : Box) := plane 1 b.p₀ b.p₀ b.p₁ b.p₁

def Box.rest (b : Box) := plane 1 (budget-b.k₀-b.p₀) (budget-b.k₁-b.p₀)
  (budget-b.k₀-b.p₁) (budget-b.k₁-b.p₁)

def Box.uAxis (b : Box) := plane 9 b.row.lo b.row.hi b.row.lo b.row.hi

def Box.laterTop (b : Box) (u : ℕ) : ℕ :=
  if b.row.stage == 1 || 5*b.row.hi ≤ b.row.den then 120*u else 30*(b.row.den-u)

def Box.later (b : Box) (u j : ℕ) :=
  ((if b.row.stage == 1 then 30 else 24)*(b.row.den-u))*(b.n-j) + b.laterTop u*j

def Box.wAxis (b : Box) := plane 9 (b.later b.row.lo b.j) (b.later b.row.hi b.j)
  (b.later b.row.lo (b.j+1)) (b.later b.row.hi (b.j+1))

def Box.coords (b : Box) := 120*b.row.den*b.n

def Box.kDir (b : Box) (p z : ℕ) : ℕ :=
  if b.row.stage == 0 then (fill (budget*b.coords)-p)-3*z
  else b.coords*(b.rawK*flat 9)

def Box.weights (b : Box) (r : ℕ) : ℕ :=
  let u := b.row.center
  let v := b.vNumer
  let v' := b.vDen-v
  flat r * plane (9*r) (u*v) ((65536-u)*v) (u*v') ((65536-u)*v')

def frame (b : Box) : Frame :=
  let p := b.coords*(b.rawP*flat 9)
  let r := b.rest
  let z := (120*b.n)*(r*b.uAxis)
  let w := if b.late then r*b.wAxis else 0
  ⟨b.scale,b.kDir p z,p,z,w,b.weight,b.weights 1,b.weights 2,b.late⟩

def v₂ (x d : ℕ) := max (fetch width d x) (fetch width (d+1) x)
def v₄ (x d : ℕ) := max (v₂ x d) (v₂ x (d+3))
def v₈ (x d : ℕ) := max (v₄ x d) (v₄ x (d+9))
def vmax (x : ℕ) := max (v₈ x 0) (v₈ x 27)

noncomputable section

def Box.lo (b : Box) : Point :=
  ⟨(b.k₀:ℝ)/ChenTriangle.Price.scale, (b.p₀:ℝ)/ChenTriangle.Price.scale, (b.row.lo:ℝ)/b.row.den, (b.j:ℝ)/b.n⟩

def Box.hi (b : Box) : Point :=
  ⟨(b.k₁:ℝ)/ChenTriangle.Price.scale, (b.p₁:ℝ)/ChenTriangle.Price.scale, (b.row.hi:ℝ)/b.row.den, ((b.j:ℝ)+1)/b.n⟩

def Box.L (b : Box) : Point → ℝ :=
  if b.row.stage = 0 then safety else level

def Box.W (b : Box) (r : Point) : ℝ :=
  let X := level r-r.p-third r
  if b.row.stage = 1 then edge r.v (X/4) (third r)
  else if b.row.stage = 2 then edge r.v (X/5) (if 5*b.row.hi ≤ b.row.den then third r else X/4)
  else 0

def Box.mean (b : Box) : Point :=
  ⟨1/2,1/2,(b.row.center:ℝ)/65536,(b.vNumer:ℝ)/b.vDen⟩

end

end ChenTriangle.Price

end PartSimdFrame

section PartSieveHarmonicStrip

open MeasureTheory Real Set intervalIntegral
open scoped Interval

namespace ChenTriangle

noncomputable section

def stripKernel (p d : ℝ) : ℝ := 1/((p/2)^2-d^2)

def harmonicStrip (p d : ℝ) : ℝ := (log (p/2+d)-log (p/2-d))/p

private theorem strip_den_pos {p d : ℝ} (hd : 0 ≤ d) (hp : d < p/2) :
    0 < (p/2)^2-d^2 := by
  rw [show (p/2)^2-d^2 = (p/2-d)*(p/2+d) by ring]
  exact mul_pos (by linarith) (by linarith)

theorem stripKernel_continuousOn {p l u : ℝ} (hl : 0 ≤ l) (hu : u < p/2) :
    ContinuousOn (stripKernel p) (Icc l u) := by
  unfold stripKernel
  refine continuousOn_const.div (continuousOn_const.sub (continuous_id.pow 2).continuousOn) (fun d hd =>
    (strip_den_pos (hl.trans hd.1) (hd.2.trans_lt hu)).ne')

theorem harmonicStrip_deriv {p d : ℝ} (hd : 0 ≤ d) (hp : d < p/2) :
    HasDerivAt (harmonicStrip p) (stripKernel p d) d := by
  have hl : 0 < p/2+d := by linarith
  have hr : 0 < p/2-d := by linarith
  have h₁ := ((hasDerivAt_const d (p/2)).add (hasDerivAt_id d)).log hl.ne'
  have h₂ := ((hasDerivAt_const d (p/2)).sub (hasDerivAt_id d)).log hr.ne'
  have h := (h₁.sub h₂).div_const p
  refine h.congr_deriv ?_
  simp only [Pi.add_apply,Pi.sub_apply,id_eq,zero_add,zero_sub]
  unfold stripKernel
  have hp₀ : p ≠ 0 := by linarith
  rw [neg_div,sub_neg_eq_add,div_add_div 1 1 hl.ne' hr.ne',
    show 1*(p/2-d)+(p/2+d)*1 = p by ring,
    show (p/2)^2-d^2 = (p/2+d)*(p/2-d) by ring,
    div_div,mul_comm ((p/2+d)*(p/2-d)) p,← div_div,div_self hp₀]

theorem harmonicStrip_integral {p l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u < p/2) :
    (∫ d in l..u, stripKernel p d) = harmonicStrip p u-harmonicStrip p l := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [uIcc_of_le hlu]
    exact fun d hd => harmonicStrip_deriv (hl.trans hd.1) (hd.2.trans_lt hu)
  · exact (stripKernel_continuousOn hl hu).intervalIntegrable_of_Icc hlu

theorem harmonicStrip_eq_log {p d : ℝ} (hd : 0 ≤ d) (hp : d < p/2) :
    harmonicStrip p d = log ((p/2+d)/(p/2-d))/p := by
  rw [harmonicStrip,log_div (by linarith : p/2+d ≠ 0) (by linarith : p/2-d ≠ 0)]

/-- The exponent p is fixed while the larger of the two prime exponents
runs from p/2+l to p/2+u. -/
theorem harmonicStrip_pair_integral {p l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u < p/2) :
    (∫ x in (p/2+l)..(p/2+u), 1/(x*(p-x))) =
      harmonicStrip p u-harmonicStrip p l := by
  rw [← harmonicStrip_integral hl hlu hu]
  rw [show p/2+l = l+p/2 by ring,show p/2+u = u+p/2 by ring,
    ← intervalIntegral.integral_comp_add_right (fun x : ℝ => 1/(x*(p-x))) (p/2)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [stripKernel]
  congr 1
  ring

theorem stripKernel_convex {p : ℝ} : ConvexOn ℝ (Ico 0 (p/2)) (stripKernel p) := by
  refine ⟨convex_Ico _ _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hz : a*x+b*y ∈ Ico 0 (p/2) :=
    (convex_Ico (0:ℝ) (p/2)) hx hy ha hb hab
  have hx₀ := strip_den_pos hx.1 hx.2
  have hy₀ := strip_den_pos hy.1 hy.2
  have hz₀ := strip_den_pos hz.1 hz.2
  have hsq := (convexOn_pow (𝕜:=ℝ) 2).2 (show x ∈ Ici 0 from hx.1)
    (show y ∈ Ici 0 from hy.1) ha hb hab
  simp only [smul_eq_mul] at hsq
  have hden : a*((p/2)^2-x^2) + b*((p/2)^2-y^2) ≤ (p/2)^2-(a*x+b*y)^2 := by
    have he : (a+b)*(p/2)^2 = (p/2)^2 := by rw [hab,one_mul]
    nlinarith only [he,hsq]
  have hd : 0 < a*((p/2)^2-x^2) + b*((p/2)^2-y^2) := by
    rcases eq_or_lt_of_le ha with he|h
    · have hb' : b = 1 := by linarith
      simpa only [show a=0 from he.symm,hb',zero_mul,one_mul,zero_add] using hy₀
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx₀) (mul_nonneg hb hy₀.le)
  have invConvex : ConvexOn ℝ (Ioi (0:ℝ)) (fun x : ℝ => 1/x) := by
    simpa only [zpow_neg,zpow_one,one_div] using (convexOn_zpow (𝕜:=ℝ) (-1))
  unfold stripKernel
  exact (one_div_le_one_div_of_le hd hden).trans
    (by
      have hi := invConvex.2 (mem_Ioi.mpr hx₀) (mem_Ioi.mpr hy₀) ha hb hab
      simpa only [smul_eq_mul] using hi)

private theorem convex_trapezoid {f : ℝ → ℝ} {l u : ℝ} (hlu : l ≤ u)
    (hc : ConvexOn ℝ (Icc l u) f) (hf : ContinuousOn f (Icc l u)) :
    (∫ d in l..u, f d) ≤ (u-l)*(f l+f u)/2 := by
  rcases eq_or_lt_of_le hlu with rfl|h
  · simp
  have hs : 0 < u-l := sub_pos.mpr h
  let g : ℝ → ℝ := fun d => f l + (d-l)*((f u-f l)/(u-l))
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hmajor (d : ℝ) (hd : d ∈ Icc l u) : f d ≤ g d := by
    let a := (u-d)/(u-l)
    let b := (d-l)/(u-l)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hd.2) hs.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hd.1) hs.le
    have hab : a+b=1 := by dsimp only [a,b]; field_simp; ring
    have he : a*l+b*u=d := by dsimp only [a,b]; field_simp; ring
    have hp := hc.2 (show l ∈ Icc l u from ⟨le_rfl,hlu⟩)
      (show u ∈ Icc l u from ⟨hlu,le_rfl⟩) ha hb hab
    rw [smul_eq_mul,smul_eq_mul,he,smul_eq_mul,smul_eq_mul] at hp
    refine hp.trans_eq ?_
    dsimp only [a,b,g]
    field_simp
    ring
  refine (intervalIntegral.integral_mono_on hlu (hf.intervalIntegrable_of_Icc hlu)
    (hg.intervalIntegrable l u) hmajor).trans_eq ?_
  let V : ℝ → ℝ := fun d => f l*d + ((d-l)^2/2)*((f u-f l)/(u-l))
  have hd (d : ℝ) : HasDerivAt V (g d) d := by
    have hc₁ := (hasDerivAt_id d).const_mul (f l)
    have hc₂ := ((((hasDerivAt_id d).sub_const l).pow 2).div_const 2).mul_const ((f u-f l)/(u-l))
    have hsum := hc₁.add hc₂
    refine hsum.congr_deriv ?_
    dsimp only [g]
    norm_num [id]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun d _ => hd d) (hg.intervalIntegrable l u)]
  unfold V
  field_simp
  ring

theorem harmonicStrip_trapezoid {p l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u < p/2) :
    harmonicStrip p u-harmonicStrip p l ≤ (u-l)*(stripKernel p l+stripKernel p u)/2 := by
  rw [← harmonicStrip_integral hl hlu hu]
  refine convex_trapezoid hlu (stripKernel_convex.subset ?_ (convex_Icc _ _))
    (stripKernel_continuousOn hl hu)
  exact fun d hd => ⟨hl.trans hd.1,hd.2.trans_lt hu⟩

end

end ChenTriangle

end PartSieveHarmonicStrip

section PartStripIntegerCore

namespace ChenTriangle.Price

/-- Round a nonnegative quotient upward in one integer division. -/
def ceilRatio (a d : ℕ) : ℕ := (a+d-1)/d

def stripNominal (N R A B : ℕ) : ℕ :=
  let a := R^2-A^2
  let b := R^2-B^2
  let m := 4*R^2-(A+B)^2
  ceilRatio (unit*(B-A)*N*((a+b)*m+8*a*b)) (4*a*b*m)

def strips (N R U : ℕ) (ds : Estimates) : ℕ × ℕ :=
  let d := R^2-U^2
  let sums := ds.foldl (fun acc ab =>
    (acc.1+stripNominal N R ab.1.mean ab.2.mean,
      acc.2.1+ab.2.sigma^2,acc.2.2+(ab.1.sigma+ab.2.sigma))) (0,0,0)
  (sums.1+ceilRatio (unit*N*U*sums.2.1) (d^2),
    ceilRatio (unit*N*sums.2.2) d)

theorem ceilRatio_ge {a d : ℕ} (hd : 0 < d) : (a:ℝ)/(d:ℝ) ≤ ceilRatio a d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply (div_le_iff₀ hd').mpr
  have hmod := Nat.mod_lt (a+d-1) hd
  have hsum := Nat.mod_add_div (a+d-1) d
  have h : a ≤ d*((a+d-1)/d) := by omega
  simpa only [ceilRatio,Nat.cast_mul,mul_comm] using (Nat.cast_le.mpr h : (a:ℝ) ≤ ((d*((a+d-1)/d):ℕ):ℝ))

theorem harmonicStrip_two_trapezoids {r a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < r) :
    harmonicStrip (2*r) b-harmonicStrip (2*r) a ≤
      (b-a)*(stripKernel (2*r) a+2*stripKernel (2*r) ((a+b)/2)+stripKernel (2*r) b)/4 := by
  let m := (a+b)/2
  have hscale : 2*r/2 = r := by ring
  have h₁ := harmonicStrip_trapezoid (p:=2*r) (u:=m) ha
    (by dsimp [m]; linarith : a ≤ m) (by rw [hscale]; dsimp [m]; linarith)
  have h₂ := harmonicStrip_trapezoid (p:=2*r) (l:=m) (by dsimp [m]; linarith : 0 ≤ m)
    (by dsimp [m]; linarith : m ≤ b) (by simpa only [hscale] using hb)
  calc
    _ ≤ (m-a)*(stripKernel (2*r) a+stripKernel (2*r) m)/2 +
         (b-m)*(stripKernel (2*r) m+stripKernel (2*r) b)/2 := by linarith only [h₁,h₂]
    _ = _ := by rw [show m-a = (b-a)/2 by dsimp [m]; ring,
      show b-m = (b-a)/2 by dsimp [m]; ring]; ring

private theorem square_mono_strict {x y : ℕ} (hxy : x < y) : x^2 < y^2 := by
  exact Nat.pow_lt_pow_left hxy (by decide)

theorem stripNominal_upper {N R A B : ℕ} (hN : 0 < N) (hAB : A ≤ B) (hBR : B < R) :
    (unit:ℝ)*(harmonicStrip (2*((R:ℝ)/N)) ((B:ℝ)/N) -
      harmonicStrip (2*((R:ℝ)/N)) ((A:ℝ)/N)) ≤ stripNominal N R A B := by
  let a := (A:ℝ)/N
  let b := (B:ℝ)/N
  let r := (R:ℝ)/N
  let dA := R^2-A^2
  let dB := R^2-B^2
  let dM := 4*R^2-(A+B)^2
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hAR := hAB.trans_lt hBR
  have hTot : A+B < 2*R := by omega
  have hda : 0 < dA := Nat.sub_pos_of_lt (square_mono_strict hAR)
  have hdb : 0 < dB := Nat.sub_pos_of_lt (square_mono_strict hBR)
  have hsq : (A+B)^2 < 4*R^2 := by
    calc
      _ < (2*R)^2 := square_mono_strict hTot
      _ = _ := by ring
  have hdm : 0 < dM := Nat.sub_pos_of_lt hsq
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.mpr hAB) hN'.le
  have hb : b < r := div_lt_div_of_pos_right (Nat.cast_lt.mpr hBR) hN'
  have hscale : 2*r/2 = r := by ring
  have hda' : (dA:ℝ) = (R:ℝ)^2-(A:ℝ)^2 := by
    dsimp [dA]
    rw [Nat.cast_sub (square_mono_strict hAR).le]
    norm_cast
  have hdb' : (dB:ℝ) = (R:ℝ)^2-(B:ℝ)^2 := by
    dsimp [dB]
    rw [Nat.cast_sub (square_mono_strict hBR).le]
    norm_cast
  have hdm' : (dM:ℝ) = 4*(R:ℝ)^2-((A:ℝ)+(B:ℝ))^2 := by
    dsimp [dM]
    rw [Nat.cast_sub hsq.le]
    norm_cast
  have hKa : stripKernel (2*r) a = (N:ℝ)^2/dA := by
    rw [stripKernel,hscale,hda']
    dsimp only [r,a]
    rw [div_pow,div_pow,← sub_div,one_div_div]
  have hKb : stripKernel (2*r) b = (N:ℝ)^2/dB := by
    rw [stripKernel,hscale,hdb']
    dsimp only [r,b]
    rw [div_pow,div_pow,← sub_div,one_div_div]
  have hKm : stripKernel (2*r) ((a+b)/2) = 4*(N:ℝ)^2/dM := by
    rw [stripKernel,hscale,hdm']
    dsimp only [r,a,b]
    have hden :
        ((R:ℝ)/N)^2-((A/N+(B:ℝ)/N)/2)^2 =
          (4*(R:ℝ)^2-((A:ℝ)+B)^2)/(4*(N:ℝ)^2) := by
      field_simp [hN'.ne']
      ring
    rw [hden,one_div_div]
  have hwidth : b-a = ((B-A:ℕ):ℝ)/N := by dsimp [b,a]; rw [Nat.cast_sub hAB,sub_div]
  change (unit:ℝ)*(harmonicStrip (2*r) b-harmonicStrip (2*r) a) ≤ _
  refine (mul_le_mul_of_nonneg_left (harmonicStrip_two_trapezoids ha hab hb) (Nat.cast_nonneg _)).trans ?_
  rw [hKa,hKb,hKm,hwidth]
  change _ ≤ (ceilRatio (unit*(B-A)*N*((dA+dB)*dM+8*dA*dB)) (4*dA*dB*dM):ℝ)
  refine le_trans ?_ (ceilRatio_ge (by positivity : 0 < 4*dA*dB*dM))
  push_cast
  apply le_of_eq
  field_simp [hN'.ne',Nat.cast_ne_zero.mpr hda.ne',Nat.cast_ne_zero.mpr hdb.ne',
    Nat.cast_ne_zero.mpr hdm.ne']
  ring

end ChenTriangle.Price

end PartStripIntegerCore

section PartPriceCharge

namespace ChenTriangle.Price

open Simd

def rootStep (v a : ℕ) : ℕ :=
  ceilRatio (Nat.add (Nat.mul a a) v) (Nat.mul 2 a)

def rad (v n : ℕ) : ℕ :=
  if Nat.beq v 0 then 0 else
    let a := Nat.succ (Nat.div n 1250)
    rootStep v (rootStep v (rootStep v a))

def endEstimate (f : Frame) (V X : ℕ) : End :=
  let s := firstMoment width 40 X f.w₁
  let q := secondMoment width 40 X f.w₂
  let var := Nat.sub (Nat.mul q f.weight) (Nat.mul s s)
  ⟨s,rad (ceilRatio (Nat.mul V var) 1000) (Nat.mul f.scale f.weight)⟩

def estimates (f : Frame) (V : ℕ) (xs : Bands) : Estimates :=
  xs.map (fun ab => (endEstimate f V ab.1, endEstimate f V ab.2))

def lengthWord (xs : Bands) : ℕ :=
  xs.foldl (fun t x => Nat.add t (Nat.sub x.2 x.1)) 0

def angleTerms (xs : Estimates) : Bands :=
  xs.map (fun ab => (ab.1.mean,ab.2.mean))

def angleSums (xs : Estimates) : ℕ × ℕ :=
  xs.foldl (fun t ab =>
    let a := ab.1.sigma
    let b := ab.2.sigma
    (Nat.add t.1 (Nat.add a b),
     Nat.add t.2 (Nat.add (Nat.mul a a) (Nat.mul b b)))) (0,0)

/-- First and second moment charges, rounded in units of 10 to the minus twelve. -/
def angles (N U : ℕ) (xs : Estimates) : ℕ × ℕ :=
  let y := angleSums xs
  let d := Nat.mul N N
  let t := Nat.add (Nat.mul 2140 (Nat.mul y.1 y.1))
    (Nat.mul (Nat.add 205 (Nat.mul 1070 xs.length)) y.2)
  let mean := ceilRatio (Nat.mul unit (angleSum N (angleTerms xs))) (Nat.mul 8 (Nat.mul d d))
  let err := ceilRatio (Nat.mul (Nat.mul unit 27) t) (Nat.mul 4000 d)
  let rms := ceilRatio (Nat.mul (Nat.mul (Nat.mul unit 2889) U) y.1) (Nat.mul 200 d)
  (Nat.add mean err,rms)

/-- Product of the two scaled means plus the covariance bound. -/
def joint (f : Frame) (N V R : ℕ) (dh : ℕ × Bands) (t : Bands) : ℕ :=
  let U := Nat.mul (vmax dh.1) f.weight
  let W := Nat.mul (vmax (lengthWord t)) f.weight
  let a := angles N W (estimates f V t)
  let b := strips N R U (estimates f V dh.2)
  Nat.add (Nat.mul a.1 b.1) (Nat.mul a.2 b.2)

def Box.mult (b : Box) : ℕ :=
  if b.row.stage == 2 then Nat.succ (Nat.mul 2 b.j) else 1

def Box.subdiv (b : Box) : ℕ :=
  if b.row.stage == 2 then Nat.mul b.n b.n else b.n

def Box.delta (b : Box) : ℕ := Nat.sub (Nat.sub budget b.k₁) b.p₁

/-- Unit of a cell is 10 to the minus eighteen. -/
def Box.multiply (b : Box) (a : ℕ) : ℕ :=
  let num := Nat.mul (Nat.mul (Nat.sub b.k₁ b.k₀) (Nat.sub b.p₁ b.p₀))
    (Nat.mul (Nat.mul b.row.mass b.mult) a)
  let den := Nat.mul (Nat.mul 100000000000000000000 b.subdiv) (Nat.mul b.delta b.delta)
  ceilRatio num den

def cellCharge (b : Box) : ℕ :=
  let f := frame b
  let ds := dBands f
  if ds.2.isEmpty then 0 else
  let ts := tBands f
  if ts.isEmpty then 0 else
  b.multiply (joint f b.full b.variance b.rNumer ds ts)

def column (r : Row) (kl kh pl ph n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => Nat.add (cellCharge ⟨r,kl,kh,pl,ph,j,n⟩) (column r kl kh pl ph n j)

def stripe (r : Row) (kl kh p delta n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let a := Nat.add p (Nat.mul i delta)
    Nat.add (column r kl kh a (Nat.add a delta) n n) (stripe r kl kh p delta n i)

end ChenTriangle.Price

end PartPriceCharge

section PartPriceRanges

namespace ChenTriangle.Price

def pBudget : ℕ := 860160

def pAlpha (k : ℕ) : ℕ := Nat.sub (Nat.div scale 4) (Nat.mul 2 k)

def pBeta (k : ℕ) : ℕ := Nat.add (Nat.div scale 4) (Nat.div (Nat.mul 2 k) 3)

def pFloor (r : Row) (kh : ℕ) : ℕ :=
  Nat.div (Nat.mul (Nat.mul 2 r.lo) (Nat.sub pBudget kh)) (Nat.add r.den (Nat.mul 2 r.lo))

def pCeiling (kl : ℕ) : ℕ := min (Nat.mul 10 (Nat.div scale 24)) (Nat.mul 2 (pAlpha kl))

def pCutLo (r : Row) (kl : ℕ) : ℕ :=
  let d := Nat.sub r.den r.lo
  let n := Nat.sub (Nat.mul r.den (pAlpha kl)) (Nat.mul r.lo (Nat.sub pBudget kl))
  Nat.div (Nat.sub (Nat.add n d) 1) d

def pCutHi (r : Row) (kl : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.mul r.den (pBeta kl)) (Nat.mul r.hi (Nat.sub pBudget kl)))
    (Nat.sub r.den r.hi)

private def keepRange (a b : ℕ) : Bands :=
  if Nat.ble (Nat.succ a) b then [(a,b)] else []

private def removeRange (lo hi : ℕ) (ab : ℕ × ℕ) : Bands :=
  if Nat.ble lo hi then
    keepRange ab.1 (min ab.2 lo) ++ keepRange (max ab.1 hi) ab.2
  else keepRange ab.1 ab.2

/-- The complement of both certified p intervals within the outer p window. -/
def pRanges (r : Row) (kl kh : ℕ) : Bands :=
  (removeRange (pAlpha kl) (pBeta kl) (pFloor r kh,pCeiling kl)).flatMap
    (removeRange (pCutLo r kl) (pCutHi r kl))

private theorem mem_keepRange {a b : ℕ} {j : ℕ × ℕ} :
    j ∈ keepRange a b ↔ a < b ∧ j = (a,b) := by
  unfold keepRange
  simp only [Nat.ble_eq,Nat.succ_le_iff]
  split <;> simp_all

private theorem removeRange_bounds {l h : ℕ} {i j : ℕ × ℕ}
    (hm : j ∈ removeRange l h i) :
    i.1 ≤ j.1 ∧ j.1 < j.2 ∧ j.2 ≤ i.2 := by
  unfold removeRange at hm
  split at hm
  · rcases List.mem_append.mp hm with hm|hm
    · obtain ⟨h₁,rfl⟩ := mem_keepRange.mp hm
      exact ⟨le_rfl,h₁,min_le_left _ _⟩
    · obtain ⟨h₁,rfl⟩ := mem_keepRange.mp hm
      exact ⟨le_max_left _ _,h₁,le_rfl⟩
  · obtain ⟨h₁,rfl⟩ := mem_keepRange.mp hm
    exact ⟨le_rfl,h₁,le_rfl⟩

private theorem keepRange_pairwise (a b : ℕ) :
    (keepRange a b).Pairwise (fun i j => i.2 ≤ j.1) := by
  unfold keepRange
  split <;> simp

private theorem removeRange_pairwise (l h : ℕ) (i : ℕ × ℕ) :
    (removeRange l h i).Pairwise (fun i j => i.2 ≤ j.1) := by
  unfold removeRange
  split
  · rename_i he
    have hle : l ≤ h := Nat.ble_eq.mp he
    apply List.pairwise_append.mpr
    refine ⟨keepRange_pairwise _ _,keepRange_pairwise _ _,?_⟩
    intro a ha b hb
    obtain ⟨_,rfl⟩ := mem_keepRange.mp ha
    obtain ⟨_,rfl⟩ := mem_keepRange.mp hb
    exact (min_le_right _ _).trans (hle.trans (le_max_right _ _))
  · exact keepRange_pairwise _ _

theorem pRanges_pairwise (r : Row) (kl kh : ℕ) :
    (pRanges r kl kh).Pairwise (fun i j => i.2 ≤ j.1) := by
  unfold pRanges
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => removeRange_pairwise _ _ i,?_⟩
  have h := removeRange_pairwise (pAlpha kl) (pBeta kl) (pFloor r kh,pCeiling kl)
  apply h.imp
  intro i j hij a ha b hb
  exact (removeRange_bounds ha).2.2.trans (hij.trans (removeRange_bounds hb).1)

theorem pRanges_positive {r : Row} {kl kh : ℕ} {i : ℕ × ℕ}
    (hi : i ∈ pRanges r kl kh) : i.1 < i.2 := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  exact (removeRange_bounds hj).2.1

private theorem removeRange_cover {l h a b : ℕ} {p : ℝ}
    (hab : a < b) (hpa : (a:ℝ) ≤ p) (hpb : p ≤ (b:ℝ))
    (hp : ¬ ((l:ℝ) ≤ p ∧ p ≤ (h:ℝ))) :
    ∃ j ∈ removeRange l h (a,b), (j.1:ℝ) ≤ p ∧ p ≤ (j.2:ℝ) := by
  unfold removeRange
  split
  · by_cases hl : p < (l:ℝ)
    · refine ⟨(a,min b l),List.mem_append_left _ (mem_keepRange.mpr ⟨?_,rfl⟩),hpa,?_⟩
      · exact lt_min hab (by exact_mod_cast hpa.trans_lt hl)
      · simpa only [Nat.cast_min] using le_min hpb hl.le
    · have hh : (h:ℝ) < p := lt_of_not_ge (fun ph => hp ⟨le_of_not_gt hl,ph⟩)
      refine ⟨(max a h,b),List.mem_append_right _ (mem_keepRange.mpr ⟨?_,rfl⟩),?_,hpb⟩
      · exact max_lt hab (by exact_mod_cast hh.trans_le hpb)
      · simpa only [Nat.cast_max] using max_le hpa hh.le
  · exact ⟨(a,b),mem_keepRange.mpr ⟨hab,rfl⟩,hpa,hpb⟩

theorem pRanges_cover_of_bounds {r : Row} {kl kh : ℕ} {p : ℝ}
    (hwindow : pFloor r kh < pCeiling kl)
    (hpa : (pFloor r kh:ℝ) ≤ p) (hpb : p ≤ (pCeiling kl:ℝ))
    (hfirst : ¬ ((pAlpha kl:ℝ) ≤ p ∧ p ≤ (pBeta kl:ℝ)))
    (hsecond : ¬ ((pCutLo r kl:ℝ) ≤ p ∧ p ≤ (pCutHi r kl:ℝ))) :
    ∃ j ∈ pRanges r kl kh, (j.1:ℝ) ≤ p ∧ p ≤ (j.2:ℝ) := by
  obtain ⟨i,hi,hia,hib⟩ := removeRange_cover hwindow hpa hpb hfirst
  obtain ⟨j,hj,hja,hjb⟩ := removeRange_cover (removeRange_bounds hi).2.1 hia hib hsecond
  exact ⟨j,List.mem_flatMap.mpr ⟨i,hi,hj⟩,hja,hjb⟩

noncomputable def pAlphaReal (k : ℝ) : ℝ := (scale:ℝ)/4-2*k
noncomputable def pBetaReal (k : ℝ) : ℝ := (scale:ℝ)/4+2*k/3

private theorem cast_sub_lower (a b : ℕ) : (a:ℝ)-b ≤ ((a-b:ℕ):ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · have hba : a ≤ b := by omega
    simpa only [Nat.sub_eq_zero_of_le hba,Nat.cast_zero] using
      sub_nonpos.mpr (Nat.cast_le.mpr hba : (a:ℝ) ≤ b)

theorem alpha_round (k : ℕ) : pAlphaReal k ≤ (pAlpha k:ℝ) := by
  have hh := cast_sub_lower (scale/4) (2*k)
  dsimp only [pAlphaReal,pAlpha]
  rw [Nat.cast_mul] at hh
  norm_num [scale] at hh ⊢
  exact hh

theorem beta_round (k : ℕ) : (pBeta k:ℝ) ≤ pBetaReal k := by
  have hh := Nat.cast_div_le (α:=ℝ) (m:=2*k) (n:=3)
  change ((scale/4+(2*k)/3:ℕ):ℝ) ≤ (scale:ℝ)/4+2*(k:ℝ)/3
  rw [Nat.cast_add]
  rw [Nat.cast_mul] at hh
  norm_num [scale] at hh ⊢
  linarith only [hh]

private theorem floor_lower {r : Row} {kh : ℕ} {k u p : ℝ}
    (hden : 0 < r.den) (hkh : kh ≤ pBudget) (hk : k ≤ kh)
    (hu : (r.lo:ℝ)/r.den ≤ u) (hp : 2*u*((pBudget:ℝ)-k)/(1+2*u) ≤ p) :
    (pFloor r kh:ℝ) ≤ p := by
  let v := (r.lo:ℝ)/r.den
  have hden' : (0:ℝ) < r.den := Nat.cast_pos.mpr hden
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hu₀ : 0 ≤ u := hv.trans hu
  have hmono : 2*v/(1+2*v) ≤ 2*u/(1+2*u) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 1+2*v) (by positivity : 0 < 1+2*u)).mpr
    nlinarith only [hu]
  have he :
      ((2*r.lo*(pBudget-kh):ℕ):ℝ)/((r.den+2*r.lo:ℕ):ℝ) =
        (2*v/(1+2*v))*((pBudget:ℝ)-kh) := by
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub hkh,v]
    field_simp [hden'.ne', show (r.den:ℝ)+2*r.lo ≠ 0 by positivity]
  calc
    _ ≤ ((2*r.lo*(pBudget-kh):ℕ):ℝ)/((r.den+2*r.lo:ℕ):ℝ) := Nat.cast_div_le
    _ = _ := he
    _ ≤ (2*u/(1+2*u))*((pBudget:ℝ)-k) :=
      mul_le_mul hmono (sub_le_sub_left hk _) (sub_nonneg.mpr (Nat.cast_le.mpr hkh)) (by positivity)
    _ ≤ _ := by simpa only [div_mul_eq_mul_div] using hp

private theorem ceiling_upper {kl : ℕ} {k p : ℝ} (hk : (kl:ℝ) ≤ k)
    (hp : p ≤ (5:ℝ)/12*scale) (ha : p ≤ 2*pAlphaReal k) :
    p ≤ (pCeiling kl:ℝ) := by
  change p ≤ ((min (10*(scale/24)) (2*pAlpha kl):ℕ):ℝ)
  rw [Nat.cast_min,Nat.cast_mul,Nat.cast_mul]
  refine le_min ?_ ?_
  · norm_num [scale] at hp ⊢
    exact hp
  · have hr := alpha_round kl
    unfold pAlphaReal at ha hr
    norm_num only [Nat.cast_ofNat]
    linarith only [ha,hr,hk]

private theorem ceil_mul_lower {a d : ℕ} (hd : 0 < d) :
    a ≤ ((a+d-1)/d)*d := by
  rw [Nat.mul_comm]
  have ham := Nat.mod_lt (a+d-1) hd
  have has := Nat.mod_add_div (a+d-1) d
  omega

private theorem cut_contains {r : Row} {kl : ℕ} {k u p : ℝ}
    (hrow : r.lo ≤ r.hi) (hhi : r.hi < r.den) (hkl : kl ≤ pBudget)
    (hk : (kl:ℝ) ≤ k) (hpl : 0 < p) (hpk : p ≤ (pBudget:ℝ)-k)
    (hu₁ : (r.lo:ℝ)/r.den ≤ u) (hu₂ : u ≤ (r.hi:ℝ)/r.den)
    (hlo : (pCutLo r kl:ℝ) ≤ p) (hup : p ≤ (pCutHi r kl:ℝ)) :
    let P := p+u*((pBudget:ℝ)-k-p)
    pAlphaReal k ≤ P ∧ P ≤ pBetaReal k := by
  intro P
  let T := (pBudget:ℝ)-kl
  let Tn := pBudget-kl
  have hT : (Tn:ℝ) = T := Nat.cast_sub hkl
  have hden : (0:ℝ) < r.den := by exact_mod_cast (show 0 < r.den by omega)
  have hv₀ : 0 ≤ u := (div_nonneg (Nat.cast_nonneg _) hden.le).trans hu₁
  have hv₁ : u ≤ 1 := hu₂.trans ((div_le_one hden).mpr (Nat.cast_le.mpr hhi.le))
  have hTp : 0 ≤ T-p := by dsimp [T]; linarith
  have hlowMon := mul_le_mul_of_nonneg_right hu₁ hTp
  have hupMon := mul_le_mul_of_nonneg_right hu₂ hTp
  have hcorner (v : ℕ) :
      p+(v:ℝ)/r.den*(T-p) = (((r.den:ℝ)-v)*p+v*T)/(r.den:ℝ) := by
    field_simp [hden.ne']
    ring
  have hal : pAlphaReal (kl:ℝ) ≤ p+(r.lo:ℝ)/r.den*(T-p) := by
    let d := r.den-r.lo
    let n := r.den*pAlpha kl-r.lo*Tn
    have hd : 0 < d := Nat.sub_pos_of_lt (hrow.trans_lt hhi)
    have hm := (Nat.cast_le.mpr (ceil_mul_lower (a:=n) hd) : (n:ℝ) ≤ (((n+d-1)/d)*d:ℕ))
    rw [Nat.cast_mul] at hm
    have hlo' : (((n+d-1)/d:ℕ):ℝ) ≤ p := hlo
    have hcl := hm.trans (mul_le_mul_of_nonneg_right hlo' (Nat.cast_nonneg d))
    have hraw := cast_sub_lower (r.den*pAlpha kl) (r.lo*Tn)
    simp only [Nat.cast_mul,hT] at hraw
    have hd' : (d:ℝ) = (r.den:ℝ)-r.lo := Nat.cast_sub (hrow.trans hhi.le)
    rw [hd'] at hcl
    have hα := alpha_round kl
    rw [hcorner]
    apply (le_div_iff₀ hden).mpr
    have hα' := mul_le_mul_of_nonneg_right hα hden.le
    nlinarith only [hα',hraw,hcl]
  have hbe : p+(r.hi:ℝ)/r.den*(T-p) ≤ pBetaReal (kl:ℝ) := by
    let d := r.den-r.hi
    let A := r.den*pBeta kl
    let B := r.hi*Tn
    have hd : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hhi)
    have hsub : B ≤ A := by
      by_contra! hh
      have hzero : pCutHi r kl = 0 := by
        change (A-B)/d = 0
        rw [Nat.sub_eq_zero_of_le hh.le,Nat.zero_div]
      rw [hzero,Nat.cast_zero] at hup
      exact (not_le_of_gt hpl) hup
    have hCast := Nat.cast_div_le (α:=ℝ) (m:=A-B) (n:=d)
    have hup' : p ≤ (((A-B)/d:ℕ):ℝ) := hup
    have hcl := (le_div_iff₀ hd).mp (hup'.trans hCast)
    rw [Nat.cast_sub hsub] at hcl
    have hd' : (d:ℝ) = (r.den:ℝ)-r.hi := Nat.cast_sub hhi.le
    rw [hd'] at hcl
    simp only [A,B,Nat.cast_mul,hT] at hcl
    have hβ := mul_le_mul_of_nonneg_right (beta_round kl) hden.le
    rw [hcorner]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hcl,hβ]
  have he : P = (p+u*(T-p))-u*(k-kl) := by dsimp only [P,T]; ring
  have hΔ : 0 ≤ k-(kl:ℝ) := sub_nonneg.mpr hk
  have hvd := mul_nonneg hv₀ hΔ
  have hαd := mul_nonneg (show 0 ≤ 2-u by linarith) hΔ
  rw [he]
  simp only [pAlphaReal,pBetaReal] at hal hbe ⊢
  constructor <;> linarith only [hal,hbe,hlowMon,hupMon,hvd,hαd,hΔ]

/-- Coordinates k, p and P are in units of 1/scale. An eligible p either
lies in one of the recorded positive-length intervals or is the singleton
of a degenerate outer interval. -/
theorem pRanges_cover {r : Row} {kl kh : ℕ} {k u p : ℝ}
    (hrow : r.lo ≤ r.hi) (hhi : r.hi < r.den) (hkh : kh ≤ pBudget)
    (hk₀ : (kl:ℝ) ≤ k) (hk₁ : k ≤ kh)
    (hp₀ : 0 < p) (hpk : p ≤ (pBudget:ℝ)-k)
    (hu₁ : (r.lo:ℝ)/r.den ≤ u) (hu₂ : u ≤ (r.hi:ℝ)/r.den)
    (hpp : p ≤ (5:ℝ)/12*scale) (hpa : p ≤ 2*pAlphaReal k)
    (hguard : 2*u*((pBudget:ℝ)-k)/(1+2*u) ≤ p)
    (hfirst : ¬ (pAlphaReal k ≤ p ∧ p ≤ pBetaReal k))
    (hsecond : ¬ (pAlphaReal k ≤ p+u*((pBudget:ℝ)-k-p) ∧
      p+u*((pBudget:ℝ)-k-p) ≤ pBetaReal k)) :
    (∃ j ∈ pRanges r kl kh, (j.1:ℝ) ≤ p ∧ p ≤ (j.2:ℝ)) ∨
      (pFloor r kh:ℝ) = p ∧ p = (pCeiling kl:ℝ) := by
  have hkl : kl ≤ pBudget := le_trans (Nat.cast_le.mp (hk₀.trans hk₁)) hkh
  have hfl := floor_lower (show 0 < r.den by omega) hkh hk₁ hu₁ hguard
  have hce := ceiling_upper hk₀ hpp hpa
  by_cases hw : pFloor r kh < pCeiling kl
  · refine Or.inl (pRanges_cover_of_bounds hw hfl hce ?_ ?_)
    · rintro ⟨ha,hb⟩
      have h₁ := alpha_round kl
      have h₂ := beta_round kl
      unfold pAlphaReal pBetaReal at *
      exact hfirst ⟨by linarith only [h₁,ha,hk₀],by linarith only [h₂,hb,hk₀]⟩
    · rintro ⟨ha,hb⟩
      exact hsecond (cut_contains hrow hhi hkl hk₀ hp₀ hpk hu₁ hu₂ ha hb)
  · have hh : (pCeiling kl:ℝ) ≤ pFloor r kh := Nat.cast_le.mpr (le_of_not_gt hw)
    exact Or.inr ⟨le_antisymm hfl (hce.trans hh),le_antisymm hce (hh.trans hfl)⟩

end ChenTriangle.Price

end PartPriceRanges

section PartPriceUnsafe

namespace ChenTriangle.Price

def boundaryLevel (r : Row) (kl ph : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul (Nat.sub pBudget ph) (Nat.sub r.den (Nat.mul 3 r.hi)))
    (Nat.mul (Nat.mul 3 r.hi) kl)) r.den

def prefixLower (r : Row) (kh pl : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.sub r.den r.lo) pl) (Nat.mul r.lo (Nat.sub pBudget kh))

def prefixUpper (r : Row) (kl ph : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.sub r.den r.hi) ph) (Nat.mul r.hi (Nat.sub pBudget kl))

/-- The uncovered contribution vanishes when the second level or either
of the two entire initial product intervals already meets the placement test. -/
def skipUnsafe (r : Row) (kl kh pl ph : ℕ) : Bool :=
  if Nat.beq r.stage 0 && (Nat.ble (Nat.mul 3 r.hi) r.den && Nat.ble (Nat.add kh ph) pBudget) then
    let k := boundaryLevel r kl ph
    let a := pAlpha k
    let b := pBeta k
    Nat.ble (Nat.mul 3 (Nat.div scale 56)) k ||
      ((Nat.ble a pl && Nat.ble ph b) ||
      (Nat.ble (Nat.mul r.den a) (prefixLower r kh pl) &&
        Nat.ble (prefixUpper r kl ph) (Nat.mul r.den b)))
  else false

end ChenTriangle.Price

end PartPriceUnsafe

section PartPriceWork

namespace ChenTriangle.Price

/-- The unit for the total budget of all residual cells. -/
def whole : ℕ := 1000000000000000000

/-- A short level grid and two controls on the maximum pair and last-factor widths. -/
structure Mesh where
  count : ℕ
  density : ℕ
  fine : ℕ

def Mesh.cut (m : Mesh) (i : ℕ) : ℕ :=
  Nat.div (Nat.mul (Nat.mul 73728 i) (Nat.add m.count (Nat.mul 3 i)))
    (Nat.mul 4 (Nat.mul m.count m.count))

def Mesh.num (m : Mesh) (a b : ℕ) : ℕ :=
  ceilRatio (Nat.mul (Nat.sub b a) m.density) scale

def place (a b n j : ℕ) : ℕ := Nat.add a (Nat.div (Nat.mul (Nat.sub b a) j) n)

def spanFactor (r : Row) : ℕ :=
  let t := Nat.add r.lo r.hi
  let d := Nat.mul 2 r.den
  if r.stage == 1 then Nat.mul 5 (Nat.sub (Nat.mul 5 t) d)
  else min (Nat.mul 4 (Nat.sub (Nat.mul 6 t) d)) (Nat.sub d t)

def Mesh.parts (m : Mesh) (r : Row) (kl pl : ℕ) : ℕ :=
  if (r.stage == 1 || r.stage == 2) then
    min 64 (max 1 (ceilRatio
      (Nat.mul (Nat.mul m.fine (spanFactor r)) (Nat.sub (Nat.sub budget kl) pl))
      (Nat.mul (Nat.mul 40 scale) r.den)))
  else 1

/-- All geometric side conditions shared by the last-coordinate bins. -/
def domain (r : Row) (kl kh pl ph : ℕ) : Bool :=
  Nat.ble 1 r.den && Nat.ble r.den 2000 && Nat.ble r.lo r.hi &&
  Nat.ble (Nat.mul 3 r.hi) r.den &&
  Nat.ble kl kh && Nat.ble (Nat.mul 8 kh) scale && Nat.ble pl ph &&
  Nat.ble (Nat.add ph kh) (Nat.pred budget) &&
  (!(r.stage == 0) || Nat.ble
    (Nat.mul 8 (Nat.add (Nat.mul (Nat.sub budget pl) (Nat.sub r.den (Nat.mul 3 r.lo)))
      (Nat.mul (Nat.mul 3 kh) r.lo))) (Nat.mul scale r.den))

/-- A failed side condition charges the entire allowance. -/
def checkedCell (b : Box) : ℕ :=
  let f := frame b
  let ds := dBands f
  if ds.2.isEmpty then 0 else
  let ts := tBands f
  if ts.isEmpty then 0 else
  if Nat.ble b.rNumer (Nat.mul (vmax ds.1) f.weight) then whole
  else b.multiply (joint f b.full b.variance b.rNumer ds ts)

def checkedColumn (r : Row) (kl kh pl ph n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => Nat.add (checkedCell ⟨r,kl,kh,pl,ph,j,n⟩) (checkedColumn r kl kh pl ph n j)

def slab (r : Row) (m : Mesh) (kl kh pl ph : ℕ) : ℕ :=
  if (r.stage == 0 && skipUnsafe r kl kh pl ph) then 0
  else if domain r kl kh pl ph then
    let n := m.parts r kl pl
    checkedColumn r kl kh pl ph n n
  else whole

def rowSum (r : Row) (m : Mesh) (kl kh a b n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
      let pl := place a b n i
      let ph := place a b n (i+1)
      Nat.add (slab r m kl kh pl ph) (rowSum r m kl kh a b n i)

def segment (r : Row) (m : Mesh) (kl kh : ℕ) (ab : Band) : ℕ :=
  let n := m.num ab.1 ab.2
  rowSum r m kl kh ab.1 ab.2 n n

def levelCost (r : Row) (m : Mesh) (i : ℕ) : ℕ :=
  let kl := m.cut i
  let kh := m.cut (i+1)
  ((pRanges r kl kh).map (segment r m kl kh)).sum

def block (r : Row) (m : Mesh) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (levelCost r m (Nat.add i n)) (block r m i n)

def totalCost (r : Row) (m : Mesh) := block r m 0 m.count

end ChenTriangle.Price

end PartPriceWork

section PartPriceConcat

namespace ChenTriangle.Price

private theorem block_add (r : Row) (m : Mesh) (i n k : ℕ) :
    block r m i (n+k) = block r m i n + block r m (i+n) k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [Nat.add_succ,block,block,ih]
    simp only [Nat.add_eq, Nat.add_assoc]
    omega

theorem block_join {r : Row} {m : Mesh} {i n k x y : ℕ}
    (h : block r m i n = x) (g : block r m (i+n) k = y) :
    block r m i (n+k) = x+y := by
  rw [block_add,h,g]

/-- A certificate can be subdivided horizontally inside a single level. -/
def prefixSum (r : Row) (m : Mesh) (i j : ℕ) : ℕ :=
  let kl := m.cut i
  let kh := m.cut (i+1)
  ((pRanges r kl kh).map (fun ab =>
    let n := m.num ab.1 ab.2
    rowSum r m kl kh ab.1 ab.2 n (min j n))).sum

def sliceCost (r : Row) (m : Mesh) (i j : ℕ) : ℕ :=
  let kl := m.cut i
  let kh := m.cut (i+1)
  ((pRanges r kl kh).map (fun ab =>
    let n := m.num ab.1 ab.2
    if Nat.ble (Nat.succ j) n then
      slab r m kl kh (place ab.1 ab.2 n j) (place ab.1 ab.2 n (j+1))
    else 0)).sum

def slice (r : Row) (m : Mesh) (i j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (sliceCost r m i (j+n)) (slice r m i j n)

def covered (r : Row) (m : Mesh) (i j : ℕ) : Bool :=
  (pRanges r (m.cut i) (m.cut (i+1))).all (fun ab => Nat.ble (m.num ab.1 ab.2) j)

private theorem prefixSum_succ (r : Row) (m : Mesh) (i j : ℕ) :
    prefixSum r m i (j+1) = sliceCost r m i j + prefixSum r m i j := by
  unfold prefixSum sliceCost
  dsimp only
  induction pRanges r (m.cut i) (m.cut (i+1)) with
  | nil => simp
  | cons ab t ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.ble_eq,Nat.succ_le_iff]
    by_cases h : j < m.num ab.1 ab.2
    · rw [ite_eq_left h,min_eq_left (Nat.succ_le_of_lt h),min_eq_left h.le,rowSum]
      simp only [Nat.add_eq]
      omega
    · rw [ite_eq_right h,min_eq_right (Nat.le_of_not_lt h),
        min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_lt h))]
      omega

private theorem slice_add (r : Row) (m : Mesh) (i j n k : ℕ) :
    slice r m i j (n+k) = slice r m i j n + slice r m i (j+n) k := by
  induction k with
  | zero => simp [slice]
  | succ k ih =>
    rw [Nat.add_succ,slice,slice,ih]
    simp only [Nat.add_eq, Nat.add_assoc]
    omega

theorem slice_join {r : Row} {m : Mesh} {i j n k x y : ℕ}
    (h : slice r m i j n = x) (g : slice r m i (j+n) k = y) :
    slice r m i j (n+k) = x+y := by
  rw [slice_add,h,g]

private theorem slice_eq (r : Row) (m : Mesh) (i n : ℕ) :
    slice r m i 0 n = prefixSum r m i n := by
  induction n with
  | zero =>
    unfold prefixSum
    dsimp only
    induction pRanges r (m.cut i) (m.cut (i+1)) with
    | nil => simp [slice]
    | cons ab t ih =>
      simp [slice,rowSum] at *
  | succ n ih =>
    rw [slice,ih,prefixSum_succ,zero_add]
    rfl

theorem slice_full {r : Row} {m : Mesh} {i n x : ℕ}
    (h : slice r m i 0 n = x) (g : covered r m i n = true) :
    block r m i 1 = x := by
  rw [← h,slice_eq]
  change levelCost r m i + 0 = _
  rw [add_zero]
  unfold covered at g
  unfold levelCost prefixSum
  dsimp only
  congr 1
  apply List.map_congr_left
  intro ab ha
  have hn := Nat.ble_eq.mp (List.all_eq_true.mp g ab ha)
  simp only [segment,min_eq_right hn]

/-- A verified mesh exists for this row, with the given total charge. -/
def Paid (r : Row) (x : ℕ) : Prop :=
  ∃ m : Mesh, 0 < m.count ∧ 0 < m.density ∧ totalCost r m = x

theorem pay {r : Row} {m : Mesh} {x : ℕ}
    (h : block r m 0 m.count = x) (hc : 0 < m.count) (hd : 0 < m.density) : Paid r x :=
  ⟨m,hc,hd,h⟩

inductive Invoice : List Row → ℕ → Prop where
  | nil : Invoice [] 0
  | cons {r : Row} {rs : List Row} {x y : ℕ} :
    Paid r x → Invoice rs y → Invoice (r :: rs) (x+y)

end ChenTriangle.Price

end PartPriceConcat

namespace ChenTriangle

def uRows : List Price.Row := [
  ⟨3, 27, 29, 378, 318724, 31995, 1000⟩,
  ⟨3, 29, 31, 378, 317855, 32112, 1000⟩,
  ⟨3, 31, 33, 378, 335248, 32915, 1000⟩,
  ⟨3, 33, 35, 378, 526227, 36764, 1000⟩,
  ⟨3, 35, 37, 378, 1848298, 40687, 904⟩,
  ⟨3, 37, 39, 378, 8976096, 41005, 578⟩,
  ⟨3, 39, 41, 378, 39744874, 40257, 401⟩,
  ⟨3, 41, 43, 378, 149268814, 39436, 351⟩,
  ⟨3, 43, 45, 378, 482532343, 38724, 340⟩,
  ⟨3, 45, 47, 378, 1370902493, 38085, 338⟩,
  ⟨3, 47, 49, 378, 3463358386, 37493, 339⟩,
  ⟨3, 49, 51, 378, 7880359614, 36976, 339⟩,
  ⟨3, 51, 53, 378, 16409952574, 36544, 340⟩,
  ⟨3, 53, 55, 378, 31785135166, 36194, 341⟩,
  ⟨3, 55, 57, 378, 57951644748, 35880, 341⟩,
  ⟨3, 57, 59, 378, 99545527220, 35554, 342⟩,
  ⟨3, 59, 61, 378, 161207107595, 35247, 342⟩,
  ⟨3, 61, 63, 378, 247626943713, 34981, 343⟩,
  ⟨3, 35, 36, 210, 312503141018, 34165, 342⟩,
  ⟨3, 36, 37, 210, 379987557283, 33567, 343⟩,
  ⟨3, 37, 38, 210, 425361885213, 33227, 344⟩,
  ⟨3, 38, 39, 210, 453271646780, 33018, 344⟩,
  ⟨3, 39, 40, 210, 468713067978, 32895, 344⟩,
  ⟨3, 40, 41, 210, 477259599867, 32848, 344⟩,
  ⟨3, 41, 42, 210, 485249783666, 32880, 344⟩,
  ⟨3, 45, 46, 225, 463803748104, 32896, 344⟩,
  ⟨3, 46, 47, 225, 473274462147, 32862, 344⟩,
  ⟨3, 47, 48, 225, 480214577743, 32834, 344⟩,
  ⟨3, 48, 49, 225, 484929478805, 32810, 344⟩,
  ⟨3, 49, 50, 225, 487732622369, 32790, 344⟩,
  ⟨3, 50, 51, 225, 488909282366, 32773, 344⟩,
  ⟨3, 51, 52, 225, 488749145337, 32760, 344⟩,
  ⟨3, 52, 53, 225, 487510333594, 32749, 344⟩,
  ⟨3, 53, 54, 225, 485477571931, 32741, 344⟩,
  ⟨3, 54, 55, 225, 482897384189, 32737, 344⟩,
  ⟨3, 55, 56, 225, 480046377632, 32735, 344⟩,
  ⟨3, 56, 57, 225, 477200325236, 32736, 344⟩,
  ⟨3, 57, 58, 225, 474617478170, 32741, 344⟩,
  ⟨3, 58, 59, 225, 472592939915, 32749, 344⟩,
  ⟨3, 59, 60, 225, 471418298581, 32760, 344⟩,
  ⟨3, 60, 61, 225, 471395138239, 32776, 344⟩,
  ⟨3, 61, 62, 225, 472848633842, 32795, 344⟩,
  ⟨3, 62, 63, 225, 476118756436, 32817, 344⟩,
  ⟨3, 63, 64, 225, 481577567273, 32844, 344⟩,
  ⟨3, 64, 65, 225, 489614739928, 32873, 344⟩,
  ⟨3, 65, 66, 225, 500647602421, 32906, 344⟩,
  ⟨3, 66, 67, 225, 515142756700, 32942, 344⟩,
  ⟨3, 67, 68, 225, 533589716884, 32979, 344⟩,
  ⟨3, 68, 69, 225, 556537745736, 33017, 344⟩,
  ⟨3, 69, 70, 225, 584587527896, 33056, 344⟩,
  ⟨3, 70, 71, 225, 618382411390, 33094, 344⟩,
  ⟨3, 71, 72, 225, 658655133698, 33131, 344⟩,
  ⟨3, 72, 73, 225, 706197914787, 33166, 344⟩,
  ⟨3, 73, 74, 225, 761908647470, 33199, 344⟩,
  ⟨3, 74, 75, 225, 826759468923, 33229, 344⟩,
  ⟨0, 35, 36, 210, 8670782435, 49139, 201⟩,
  ⟨0, 36, 37, 210, 60455979196, 39769, 312⟩,
  ⟨0, 37, 38, 210, 163493857487, 37061, 326⟩,
  ⟨0, 38, 39, 210, 317442101945, 35854, 330⟩,
  ⟨0, 39, 40, 210, 522201070565, 35175, 331⟩,
  ⟨0, 40, 41, 210, 777903722248, 34743, 332⟩,
  ⟨0, 41, 42, 210, 1084878753632, 34443, 333⟩,
  ⟨0, 45, 46, 225, 1327678141285, 34048, 333⟩,
  ⟨0, 46, 47, 225, 1637675102818, 33798, 333⟩,
  ⟨0, 47, 48, 225, 1945636462366, 33630, 333⟩,
  ⟨0, 48, 49, 225, 2252087480240, 33510, 333⟩,
  ⟨0, 49, 50, 225, 2557427743978, 33419, 334⟩,
  ⟨0, 50, 51, 225, 2862140433152, 33349, 334⟩,
  ⟨0, 51, 52, 225, 3166666821535, 33293, 334⟩,
  ⟨0, 52, 53, 225, 3471385682069, 33248, 334⟩,
  ⟨0, 53, 54, 225, 3776668570265, 33210, 334⟩,
  ⟨0, 54, 55, 225, 4082981082384, 33178, 334⟩,
  ⟨0, 55, 56, 225, 4390576038627, 33152, 334⟩,
  ⟨0, 56, 57, 225, 4699872819972, 33129, 334⟩,
  ⟨0, 57, 58, 225, 5011190835431, 33109, 334⟩,
  ⟨0, 58, 59, 225, 5324812525030, 33091, 334⟩,
  ⟨0, 59, 60, 225, 5641248706683, 33076, 334⟩,
  ⟨0, 60, 61, 225, 5960668126001, 33062, 334⟩,
  ⟨0, 61, 62, 225, 6283467561517, 33050, 334⟩,
  ⟨0, 62, 63, 225, 6610019684582, 33039, 334⟩,
  ⟨0, 63, 64, 225, 6940519737311, 33030, 334⟩,
  ⟨0, 64, 65, 225, 7275348522610, 33021, 334⟩,
  ⟨0, 65, 66, 225, 7614929131301, 33013, 334⟩,
  ⟨0, 66, 67, 225, 7959451703126, 33006, 334⟩,
  ⟨0, 67, 68, 225, 8309331445901, 33000, 334⟩,
  ⟨0, 68, 69, 225, 8664823133070, 32994, 334⟩,
  ⟨0, 69, 70, 225, 9026448810383, 32989, 334⟩,
  ⟨0, 70, 71, 225, 9394295946205, 32984, 334⟩,
  ⟨0, 71, 72, 225, 9768922056814, 32979, 334⟩,
  ⟨0, 72, 73, 225, 10150551593892, 32975, 334⟩,
  ⟨0, 73, 74, 225, 10539656235485, 32972, 334⟩,
  ⟨0, 74, 75, 225, 10936440254889, 32968, 334⟩,
  ⟨1, 45, 46, 225, 162184624807, 43672, 251⟩,
  ⟨1, 46, 47, 225, 484431523367, 36384, 326⟩,
  ⟨1, 47, 48, 225, 803919508675, 34930, 331⟩,
  ⟨1, 48, 49, 225, 1121183073563, 34309, 332⟩,
  ⟨1, 49, 50, 225, 1436721616823, 33965, 333⟩,
  ⟨1, 50, 51, 225, 1751010786641, 33747, 333⟩,
  ⟨1, 51, 52, 225, 2064516974166, 33597, 333⟩,
  ⟨1, 52, 53, 225, 2377639089760, 33487, 334⟩,
  ⟨1, 53, 54, 225, 2690822042559, 33404, 334⟩,
  ⟨1, 54, 55, 225, 3004491102909, 33339, 334⟩,
  ⟨1, 55, 56, 225, 3319004301384, 33286, 334⟩,
  ⟨1, 56, 57, 225, 3634734045403, 33243, 334⟩,
  ⟨1, 57, 58, 225, 3952017797754, 33208, 334⟩,
  ⟨1, 58, 59, 225, 4271291663397, 33178, 334⟩,
  ⟨1, 59, 60, 225, 4592807362973, 33152, 334⟩,
  ⟨1, 60, 61, 225, 4917029399876, 33130, 334⟩,
  ⟨1, 61, 62, 225, 5244221618948, 33110, 334⟩,
  ⟨1, 62, 63, 225, 5574745981834, 33094, 334⟩,
  ⟨1, 63, 64, 225, 5908893619512, 33079, 334⟩,
  ⟨1, 64, 65, 225, 6247085029098, 33065, 334⟩,
  ⟨1, 65, 66, 225, 6589546562641, 33054, 334⟩,
  ⟨1, 66, 67, 225, 6936722067309, 33043, 334⟩,
  ⟨1, 67, 68, 225, 7288888486315, 33034, 334⟩,
  ⟨1, 68, 69, 225, 7646475137898, 33025, 334⟩,
  ⟨1, 69, 70, 225, 8009708149064, 33018, 334⟩,
  ⟨1, 70, 71, 225, 8378989326277, 33011, 334⟩,
  ⟨1, 71, 72, 225, 8754740820230, 33004, 334⟩,
  ⟨1, 72, 73, 225, 9137178864023, 32999, 334⟩,
  ⟨1, 73, 74, 225, 9526839340674, 32993, 334⟩,
  ⟨1, 74, 75, 225, 9923929537134, 32989, 334⟩,
  ⟨2, 35, 36, 210, 8670782435, 49139, 201⟩,
  ⟨2, 36, 37, 210, 60455979196, 39769, 312⟩,
  ⟨2, 37, 38, 210, 163493857487, 37061, 326⟩,
  ⟨2, 38, 39, 210, 317442101945, 35854, 330⟩,
  ⟨2, 39, 40, 210, 522201070565, 35175, 331⟩,
  ⟨2, 40, 41, 210, 777903722248, 34743, 332⟩,
  ⟨2, 41, 42, 210, 1084878753632, 34443, 333⟩,
  ⟨2, 45, 46, 225, 1165501711274, 32709, 334⟩,
  ⟨2, 46, 47, 225, 1153252186611, 32712, 334⟩,
  ⟨2, 47, 48, 225, 1141734822235, 32715, 334⟩,
  ⟨2, 48, 49, 225, 1130893602733, 32717, 334⟩,
  ⟨2, 49, 50, 225, 1120703167137, 32720, 334⟩,
  ⟨2, 50, 51, 225, 1111148330766, 32722, 334⟩,
  ⟨2, 51, 52, 225, 1102155845133, 32725, 334⟩,
  ⟨2, 52, 53, 225, 1093739695281, 32727, 334⟩,
  ⟨2, 53, 54, 225, 1085851530248, 32730, 334⟩,
  ⟨2, 54, 55, 225, 1078458968614, 32732, 334⟩,
  ⟨2, 55, 56, 225, 1071555673101, 32734, 334⟩,
  ⟨2, 56, 57, 225, 1065124173978, 32736, 334⟩,
  ⟨2, 57, 58, 225, 1059135875821, 32738, 334⟩,
  ⟨2, 58, 59, 225, 1053573328211, 32740, 334⟩,
  ⟨2, 59, 60, 225, 1048420406139, 32742, 334⟩,
  ⟨2, 60, 61, 225, 1043662206353, 32744, 334⟩,
  ⟨2, 61, 62, 225, 1039284954034, 32746, 334⟩,
  ⟨2, 62, 63, 225, 1035286416336, 32748, 334⟩,
  ⟨2, 63, 64, 225, 1031646872828, 32750, 334⟩,
  ⟨2, 64, 65, 225, 1028347747489, 32751, 334⟩,
  ⟨2, 65, 66, 225, 1025376233534, 32753, 334⟩,
  ⟨2, 66, 67, 225, 1022744381286, 32755, 334⟩,
  ⟨2, 67, 68, 225, 1020434844178, 32756, 334⟩,
  ⟨2, 68, 69, 225, 1018417410649, 32758, 334⟩,
  ⟨2, 69, 70, 225, 1016723817436, 32760, 334⟩,
  ⟨2, 70, 71, 225, 1015315388861, 32761, 334⟩,
  ⟨2, 71, 72, 225, 1014201135296, 32763, 334⟩,
  ⟨2, 72, 73, 225, 1013374643369, 32764, 334⟩,
  ⟨2, 73, 74, 225, 1012823779466, 32766, 334⟩,
  ⟨2, 74, 75, 225, 1012553461888, 32767, 334⟩
]

end ChenTriangle
