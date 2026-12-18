import Conjectures.MathEncyclopedia.SumnerTournament.Part062

section
open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset
namespace SumnerCut
variable {V : Type*} {R : V → V → Prop} [DecidableRel R] {U : Finset V}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Tournament.crossMin (tour : Tournament R U) {x : V} (hx : x ∈ U)
    {N u : ℤ} (size : (U.card : ℤ) = 2*N)
    (top : ((wins R U x).card : ℤ) = N+u)
    (mx : ∀ y ∈ U, ((wins R U y).card : ℤ) ≤ N+u) :
    (N-1-u)*(N-u) ≤ 2 * arcs R (wins R U x) (wins (flip R) U x) := by
  let A := wins R U x
  let B := wins (flip R) U x
  have sub : B ⊆ U := filter_subset _ _
  have r : (B.card : ℤ) = N-1-u := by
    have := tour.degrees hx
    dsimp [B]
    omega
  have hd := (tour.split_wins hx).2
  have each : ∀ y ∈ B, N-1-u ≤
      ((wins (flip R) A y).card : ℤ) + ((wins (flip R) B y).card : ℤ) := by
    intro y hy
    have := tour.degrees (sub hy)
    have hm := mx y (sub hy)
    dsimp [A,B]
    rw [←hd y hy]
    omega
  have tot := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at tot
  change (B.card : ℤ)*(N-1-u) ≤ arcs (flip R) B A + arcs (flip R) B B at tot
  have inn := (tour.restrict sub).internal
  rw [arcs_flip,arcs_flip,r] at tot
  rw [r] at inn
  change _ ≤ 2*arcs R A B
  linarith only [tot,inn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Tournament.countByFan (tour : Tournament R U) {x : V} (hx : x ∈ U)
    {z b t f g : ℤ} (top : ((wins R U x).card : ℤ) = z)
    (small : f ≤ b) (pos : 0 ≤ f)
    (direct : ∀ y ∈ wins R U x, 2*f ≤ ((wins R U y).card : ℤ) →
      ((wins R (wins (flip R) U x) y).card : ℤ) < f+t)
    (num : ((good R U x b t).card : ℤ) ≤ g) :
    2 * arcs R (wins R U x) (wins (flip R) U x) ≤ 2*z*t + 2*g*f + (b-t)^2 := by
  classical
  let A := wins R U x
  let B := wins (flip R) U x
  let G := good R U x b t
  have sub : G ⊆ A := filter_subset _ _
  let allow := fun y => t + if y ∈ G then f else 0
  have cap : ∀ y ∈ A, allow y < ((wins R B y).card : ℤ) →
      ((wins R U y).card : ℤ) ≤ allow y + (b-t)-1 := by
    intro y hy e
    by_cases h : y ∈ G
    · simp only [allow,if_pos h] at *
      have d := direct y hy
      dsimp [B] at e
      omega
    · simp only [allow,if_neg h] at *
      have weak : ¬(b-1 ≤ ((wins R U y).card : ℤ) ∧ t ≤ ((wins R B y).card : ℤ)) :=
        fun n => h (mem_filter.mpr ⟨hy,n⟩)
      omega
  have result := tour.allowance (filter_subset _ _) (filter_subset _ _)
    (tour.split_wins hx).1 allow (b-t) cap
  have eq : (∑ y ∈ A, allow y) = z*t+(G.card : ℤ)*f := by
    dsimp [allow]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_on_subset sub]
    dsimp [A]
    rw [top]
  change 2 * arcs R A B ≤ 2*(∑ y ∈ A, allow y)+(b-t)^2 at result
  rw [eq] at result
  change 2 * arcs R A B ≤ _
  have mul := mul_le_mul_of_nonneg_right num pos
  dsimp [G] at result
  linarith only [result,mul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem fanGap (S b p u j f : ℤ)
    (bound : 2*p+2 ≤ b-1) (wide : b ≤ S+1)
    (nn : 0 ≤ u) (small : u < p) (nj : j ≤ b) (nf : 0 ≤ f)
    (charge : 2*(f-j)+2*p+(b-1)+2 ≤ 2*b)
    (lo : (b+S-1-u)*(b+S-u) ≤ 2*(b+S+u)*(p-u)+4*(b-j)*f+(b-(p-u))^2) : False := by
  have am := sq_nonneg (b-j-f)
  have c1 := mul_nonneg (show 0 ≤ b-2*p-1-2*(f-j) by omega)
    (show 0 ≤ 5*b-2*p-1+2*(f-j) by omega)
  have c2 := mul_nonneg (show 0 ≤ S+1-b by omega) (show 0 ≤ 3*b+S-2-2*p by omega)
  have c3 := mul_nonneg (show 0 ≤ p-u-1 by omega) (show 0 ≤ 2*(b-1)-2*p-2*u+1 by omega)
  have c4 := mul_nonneg (show 0 ≤ b-1-2*p-2 by omega) (show 0 ≤ b-1 by omega)
  have c5 := sq_nonneg (b-1-4)
  linarith only [am,c1,c2,c3,c4,c5,nn,show u+1 ≤ p by omega,bound,lo]
end SumnerCut
end
