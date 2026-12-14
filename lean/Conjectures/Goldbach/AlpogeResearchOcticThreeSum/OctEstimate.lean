import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.OctRatio
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part063CurveEstimate
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part088DivisorTheory
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part051HeightMachine

noncomputable section
namespace Goldbach.Octic

open Filter Real
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.Four

theorem Solution.excess (s : Solution) (t : Bool) {j : ℕ} {c A : ℝ} (hc : 0 < c)
    (hj : 36*c ≤ 8*j) (hh : 9*A < hgt (s.pt j t)) :
    c * rad Q (s.pt j t) + A < hgt (s.pt j t) := by
  have hd : 0 ≤ log (s.d : ℝ) := log_nonneg (by exact_mod_cast s.hd)
  have h := mul_le_mul_of_nonneg_right hj hd
  have hr := mul_le_mul_of_nonneg_left (s.pt_rad j t) hc.le
  rw [s.pt_height] at hh ⊢
  linarith

theorem polynomial : ∃ p : Poly, p ≠ 0 ∧ ∃ A : ℝ, ∀ s : Solution,
    A < hgt (s.pt s.k true) →
    MvPolynomial.eval ![-s.ratio s.k s.a, -s.ratio s.k s.b] p = 0 := by
  have hi := initial (computableExceptionalDegree_of_forms LinearForms.uniformFormsBound
    (n := 3) (by decide))
  obtain ⟨p, hp, _, he⟩ := hi.2 1 le_rfl 2 (by norm_num)
  obtain ⟨C, hC⟩ := he 1 one_pos
  refine ⟨p,hp,9*(C*cost 1 Q),fun s hs => ?_⟩
  let t := ![-s.ratio s.k s.a, -s.ratio s.k s.b]
  have e : coords t = s.pt s.k true := s.chart_eq
  have hu : U t := by rw [U,e]; exact s.pt_ne _ _
  have mem : ∀ i, coords t i ∈ Q := by rw [e]; exact s.pt_mem _ _
  by_contra hn
  have hb := hC Q t hu (fun h => hn h.2) mem
  rw [e] at hb
  have hk : (9 : ℝ) ≤ s.k := by exact_mod_cast s.hk
  exact (s.excess true (by norm_num : (0:ℝ) < 2) (by linarith) hs).not_ge hb

theorem curve_estimate [FunctionFieldTheory] : Sufficiency := by
  have := heightMachine
  have tr : Triple := triple (absoluteTriple_of_computableExceptionalDegree
    (computableExceptionalDegree_of_forms LinearForms.uniformFormsBound (n := 2) le_rfl))
  exact suff tr

variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [FunctionFieldTheory]

theorem curve_bound {x y z : F} {m : ℕ} (hm : m = 1 ∨ 9 ≤ m) (h : Shape m x y z)
    (nc : Nonconstant x ∨ Nonconstant y ∨ Nonconstant z)
    (gen : IntermediateField.adjoin K (Set.range ![1,x,y,z]) = ⊤) :
    ∃ c : ℝ, 0 < c ∧ (m = 1 ∨ c = 1/8) ∧ ∃ A : ℝ,
      ∀ P : Place F, (∀ i, P.res (![1,x,y,z] i) ∈ Q) →
        hgt (P.res ∘ ![1,x,y,z]) ≤ c * rad Q (P.res ∘ ![1,x,y,z]) + A := by
  let f := ![1,x,y,z]
  have hn : ∀ i, f i ≠ 0 := by intro i; fin_cases i <;> simp [f,h.hx,h.hy,h.hz]
  obtain ⟨c,hc,hc',test⟩ : ∃ c : ℝ, 0 < c ∧ (m = 1 ∨ c = 1/8) ∧
      (2 ≤ genus F ∨ (deg (lineDiv f) : ℝ) <
        c * (2 * (genus F : ℝ) - 2 + (marks f).ncard)) := by
    rcases hm with rfl|hm
    · have count : 3 ≤ (marks f).ncard := three_marks h.hx h.hy h.hz
        (by simpa using h.nx) (by simpa using h.ny) (by simpa using h.nz) (by simpa using h.eq) nc
      let D := (deg (lineDiv f) : ℝ)
      refine ⟨|D|+1,by positivity,Or.inl rfl,Or.inr ?_⟩
      have hr : (3 : ℝ) ≤ (marks f).ncard := by exact_mod_cast count
      have hg : 0 ≤ (genus F : ℝ) := by positivity
      exact lt_of_lt_of_le (show D < |D|+1 by linarith [le_abs_self D])
        (le_mul_of_one_le_right (by positivity) (by linarith))
    · exact ⟨1/8,by norm_num,Or.inr rfl, Or.inl
        (high_genus hm h.hx h.hy h.hz h.nx h.ny h.nz h.eq nc)⟩
  obtain ⟨C,H⟩ := curve_estimate F f hn gen c hc test 1 one_pos
  exact ⟨c,hc,hc',C * cost 1 Q,fun P => H P Q⟩

end Goldbach.Octic
