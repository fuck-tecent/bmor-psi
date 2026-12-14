import Conjectures.TwinPrimes.JointQuadraticPriceForTwoPairsWithLiveColumnWeights.Basics
import Conjectures.TwinPrimes.JointQuadraticPriceForTwoPairsWithLiveColumnWeights.Parameters
import Conjectures.TwinPrimes.JointQuadraticPriceForTwoPairsWithLiveColumnWeights.Optimal
import Conjectures.TwinPrimes.JointQuadraticPriceForTwoPairsWithLiveColumnWeights.Rows
import Conjectures.TwinPrimes.JointQuadraticPriceForTwoPairsWithLiveColumnWeights.Boundary
import Conjectures.TwinPrimes.JointQuadraticPriceForTwoPairsWithLiveColumnWeights.Square
import Conjectures.TwinPrimes.JointQuadraticPriceForTwoPairsWithLiveColumnWeights.Interior


namespace Joint
open Finset
noncomputable section
open scoped Classical

theorem cert {s b R h C : ℝ} (P : Params s b R h C) :
    ∀ u v : ℝ, 0 ≤ v → v ≤ u → u+v ≤ 1 →
      0 ≤ det s R h C u v ∧ (det s R h C u v = 0 → v=0 ∧ (u=0 ∨ u=s)) := by
  intro u v hv hu hm
  have hx : 0 ≤ 1-u-v := by linarith
  have hy : 0 ≤ u-v := by linarith
  have ed := edge P hx hy
  have h1 := mul_nonneg (sq_nonneg (u-v)) ed.1
  have h2 := tj_incr P hx hy hv
  rw [expand_det]
  refine ⟨add_nonneg h1 (le_trans (by positivity) h2),?_⟩
  intro hh
  have vz : v = 0 := by
    by_contra vv
    have vp := lt_of_le_of_ne hv (Ne.symm vv)
    have hm' : 0 < v^6/2 := by positivity
    linarith only [hh,h1,h2,hm']
  have eq : (u-v)^2 * core s R h C (1-u-v) (u-v) = 0 :=
    le_antisymm (by linarith only [hh,h2,show (0:ℝ) ≤ v^6/2 by positivity]) h1
  refine ⟨vz,?_⟩
  rcases mul_eq_zero.mp eq with h|h
  · exact Or.inl (by linarith [sq_eq_zero_iff.mp h])
  · right
    have e := ed.2 h
    rw [show 1-u-v+(u-v) = 1 by linarith,mul_one] at e
    linarith

end
end Joint


theorem Conjectures.TwinPrimes.JointQuadraticPriceForTwoPairsWithLiveColumnWeights : (by
  classical
  exact
    let m := (25/64:ℝ)
    let I := Set.Icc (0:ℝ) 1
    let x := fun a b : ℝ => ![a,1-a,b,1-b]
    let y := fun u v : ℝ => ![u,v,1-u,1-v]
    let ok := fun (a b u v : ℝ) (q : Fin 4 → ℝ) =>
     a ∈ I ∧ b ∈ I ∧ u ∈ I ∧ v ∈ I ∧ ∀ i, q i ∈ Set.Icc 0 (x a b i*y u v i)
    let loss := fun (R h C u v : ℝ) (q : Fin 4 → ℝ) =>
     (∑ i, q i^2)+h*2*(q 0*q 1+q 2*q 3)-R*(∑ i, y u v i*q i)-C*(∑ i, q i)-m*(1-R)*(1+h)+5*C/4
    let good := fun R h C => R ∈ I ∧ h ∈ Set.Icc (-1:ℝ) 1 ∧ ∀ a b u v q, ok a b u v q → 0 ≤ loss R h C u v q
    ∃ s ∈ Set.Ioo (0.495338848675:ℝ) 0.495338848677,
    let b := 1/(4*s)
    let t := 1-s
    let c := t*(1-b)
    let R := (s^2+b^2+c^2-m)/(s^2+b+t*c-m)
    let p := 2*(1-R)*s-2*t*(1-b)^2+2*R*t*(1-b)
    let r := 2*b-2*c*t-R*(1-t^2)
    let j := -2*(1-b)*b
    let k := 2*t*(1-2*b)
    let h := (b*r-s*p)/(s*j-b*k)
    let C := (p+h*j)/b
    R=1-2*c*b/m ∧ 0 < h ∧ good R h C ∧
    (∀ R' h' C', good R' h' C' → R' ≤ R ∧ (R'=R → h'=h ∧ C'=C)) ∧
    ∀ a d u v q, ok a d u v q →
    (loss R h C u v q=0 ↔ ((∀ i, q i=x a d i*y u v i) ∧
     ((a=1 ∧ d=1-b ∧ u=s ∧ v=0) ∨ (a=0 ∧ d=b ∧ u=0 ∧ v=s) ∨
     (a=1-b ∧ d=1 ∧ u=t ∧ v=1) ∨ (a=b ∧ d=0 ∧ u=1 ∧ v=t))))) := by
  classical
  obtain ⟨s,hs,P⟩ := Joint.params
  refine ⟨s,hs,?_⟩
  intro b t c R p r j k h C
  change Joint.Params s b R h C at P
  obtain ⟨hg,he⟩ := Joint.reduce P (Joint.bound P (Joint.cert P))
  exact ⟨P.eqR,lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.13616) P.hb.1,
    hg,Joint.unique P,he⟩
