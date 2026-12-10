import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.SmoothedBounds
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ConductorDecomposition
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Delta
open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GoldbachDensity GouSmoothedBounds GouConductorDecomposition GouConductorProjection
namespace GouInductionError
noncomputable section

theorem product_difference {a b c d:ℂ} {D E:ℝ} (hD:0 ≤ D) (hE:0 ≤ E)
    (ha:‖a-c‖ ≤ D) (hb:‖b-d‖ ≤ D) (hc:‖c‖ ≤ E) (hd:‖d‖ ≤ E) :
    ‖a*b-c*d‖ ≤ D*(2*E+D) := by
  have he:a*b-c*d=(a-c)*(b-d)+(a-c)*d+c*(b-d):=by ring
  rw [he]
  calc
    _ ≤ ‖a-c‖*‖b-d‖+‖a-c‖*‖d‖+‖c‖*‖b-d‖ := by
      apply (norm_add_le _ _).trans
      apply add_le_add ((norm_add_le _ _).trans_eq (by simp only [norm_mul]))
      rw [norm_mul]
    _ ≤ D*D+D*E+E*D := by gcongr
    _ = _ := by ring

def pairs (q:ℕ) (z:ℂ) : ℂ := if hq:q=0 then 0 else
  letI:NeZero q:=⟨hq⟩
  ∑ψ∈Finset.univ.filter (fun ψ:DirichletCharacter ℂ q=>ψ.IsPrimitive),
    ψ (-1)*smoothedTwist ψ z*smoothedTwist ψ⁻¹ z

theorem pairs_eq (q:ℕ) [NeZero q] (z:ℂ) : pairs q z=
    ∑ψ∈Finset.univ.filter (fun ψ:DirichletCharacter ℂ q=>ψ.IsPrimitive),
      ψ (-1)*smoothedTwist ψ z*smoothedTwist ψ⁻¹ z := by
  rw [pairs,dif_neg (NeZero.ne q)]

theorem principal_norm {q:ℕ} [NeZero q] (ψ:DirichletCharacter ℂ q) (hp:ψ.IsPrimitive)
    {N v:ℝ} (hN:32 ≤ N) (hv:|v| ≤ 2*Real.pi) :
    ‖(if ψ=1 then (scaled N v)⁻¹ else 0)‖ ≤ if q=1 then N else 0 := by
  by_cases hψ:ψ=1
  · have hq:q=1:=by simpa [hψ,DirichletCharacter.conductor_one] using hp.symm
    simp only [hψ,hq,ite_true,norm_inv]
    obtain ⟨hz,_,hl,_⟩:=scaled_geometry hN hv
    have hh:=inv_anti₀ (by positivity : 0<1/N) hl
    simpa using hh
  · simp only [hψ,ite_false,norm_zero]
    split_ifs <;> linarith

theorem primitive_bound (hGRH:GouRatioBounds.GRH) : ∃ B:ℝ,0<B ∧
    ∀ (N q:ℕ) [NeZero q],32 ≤ N → q ≤ N → ∀ψ:DirichletCharacter ℂ q,ψ.IsPrimitive →
    ∀v:ℝ,|v| ≤ 2*Real.pi →
      ‖smoothedTwist ψ (scaled N v)‖ ≤ B*(N:ℝ)^(1/2:ℝ)*(Real.log (4*(N:ℝ))+2)+(if q=1 then (N:ℝ) else 0) := by
  obtain ⟨B,hB,hb⟩:=primitive_scaled_bound hGRH
  refine ⟨B,hB,?_⟩
  intro N q _ hN hq ψ hp v hv
  have hNR:32 ≤ (N:ℝ):=by exact_mod_cast hN
  have hh:=hb q ψ hp N v hNR hv
  have hl:Real.log (4*(q:ℝ)) ≤ Real.log (4*(N:ℝ)):=by
    apply Real.log_le_log (by have := NeZero.pos q; positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (by norm_num)
  exact (norm_le_norm_sub_add (smoothedTwist ψ (scaled N v)) (if ψ=1 then (scaled N v)⁻¹ else 0)).trans
    (add_le_add (hh.trans (by gcongr)) (principal_norm ψ hp hNR hv))

theorem induced_pair_bound (N q:ℕ) [NeZero N] [NeZero q] (hq:q∣N) (z:ℂ) {D E P:ℝ}
    (hD:0 ≤ D) (hE:0 ≤ E) (hP:0 ≤ P)
    (hd:∀ψ:DirichletCharacter ℂ q,‖smoothedTwist (ψ.changeLevel hq) z-smoothedTwist ψ z‖ ≤ D)
    (hb:∀ψ:DirichletCharacter ℂ q,ψ.IsPrimitive → ‖smoothedTwist ψ z‖ ≤ E+P) :
    ‖inducedSum N (fun χ=>χ (-1)*smoothedTwist χ z*smoothedTwist χ⁻¹ z) q-pairs q z‖ ≤
      (count q:ℝ)*D*(2*(E+P)+D) := by
  rw [inducedSum,dif_pos hq,pairs_eq,← Finset.sum_sub_distrib]
  have he (ψ:DirichletCharacter ℂ q):
      (ψ.changeLevel hq) (-1)*smoothedTwist (ψ.changeLevel hq) z*smoothedTwist (ψ.changeLevel hq)⁻¹ z-
        ψ (-1)*smoothedTwist ψ z*smoothedTwist ψ⁻¹ z=
      ψ (-1)*(smoothedTwist (ψ.changeLevel hq) z*smoothedTwist (ψ⁻¹.changeLevel hq) z-smoothedTwist ψ z*smoothedTwist ψ⁻¹ z):=by
    rw [GouDelta.level_neg_one,MonoidHom.map_inv]
    ring
  calc
    _ ≤ ∑ψ∈Finset.univ.filter (fun ψ:DirichletCharacter ℂ q=>ψ.IsPrimitive),D*(2*(E+P)+D) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro ψ hψ
      have hp:= (Finset.mem_filter.mp hψ).2
      rw [he,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans
        (product_difference hD (add_nonneg hE hP) (hd ψ) (hd ψ⁻¹) (hb ψ hp) (hb ψ⁻¹ hp.inv))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,count_eq]; ring


def omission (N:ℝ) : ℝ := (Real.log N/Real.log 2)*(Real.log (N/20)+1)
def envelope (B N:ℝ) : ℝ := B*N^(1/2:ℝ)*(Real.log (4*N)+2)

theorem omission_nonneg {N:ℝ} (hN:32 ≤ N) : 0 ≤ omission N := by
  have h1:=Real.log_nonneg (show 1 ≤ N by linarith)
  have h2:=Real.log_nonneg (show 1 ≤ N/20 by linarith)
  unfold omission
  positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]

theorem envelope_nonneg {B N:ℝ} (hB:0 ≤ B) (hN:32 ≤ N) : 0 ≤ envelope B N := by
  have hl:=Real.log_nonneg (show 1 ≤ 4*N by linarith)
  unfold envelope
  positivity

theorem all_induction_bound (hGRH:GouRatioBounds.GRH) : ∃ B:ℝ,0<B ∧ ∀ (N:ℕ) [NeZero N],32 ≤ N →
    ∀v:ℝ,|v| ≤ 2*Real.pi →
    ‖(∑χ:DirichletCharacter ℂ N,χ (-1)*smoothedTwist χ (scaled N v)*smoothedTwist χ⁻¹ (scaled N v))-
      (∑q∈N.divisors,pairs q (scaled N v))‖ ≤
      (N.totient:ℝ)*omission N*(2*envelope B N+omission N)+2*omission N*N := by
  obtain ⟨B,hB,hb⟩:=primitive_bound hGRH
  refine ⟨B,hB,?_⟩
  intro N _ hN v hv
  have hNR:32 ≤ (N:ℝ):=by exact_mod_cast hN
  have hD:=omission_nonneg hNR
  have hE:=envelope_nonneg hB.le hNR
  rw [← sum_induced N,← Finset.sum_sub_distrib]
  have hp (q:ℕ) (hq:q∈N.divisors):
      ‖inducedSum N (fun χ=>χ (-1)*smoothedTwist χ (scaled N v)*smoothedTwist χ⁻¹ (scaled N v)) q-pairs q (scaled N v)‖ ≤
        (count q:ℝ)*omission N*(2*envelope B N+omission N)+(if q=1 then 2*omission N*N else 0):=by
    letI:NeZero q:=⟨(Nat.pos_of_mem_divisors hq).ne'⟩
    have hd:=Nat.dvd_of_mem_divisors hq
    have hqN:=Nat.le_of_dvd (NeZero.pos N) hd
    have hh:=induced_pair_bound N q hd (scaled N v) hD hE
      (show 0 ≤ (if q=1 then (N:ℝ) else 0) by split_ifs <;> positivity)
      (fun ψ=>changeLevel_bound hd ψ hNR v) (fun ψ hp=>hb N q hN hqN ψ hp v hv)
    apply hh.trans_eq
    by_cases hq1:q=1
    · simp [hq1,count]; ring
    · simp [hq1]
  calc
    _ ≤ ∑q∈N.divisors,((count q:ℝ)*omission N*(2*envelope B N+omission N)+(if q=1 then 2*omission N*N else 0)) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hp)
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
      have hc:(∑q∈N.divisors,(count q:ℝ))=N.totient:=by
        have hh:=congrArg Complex.re (count_sum N)
        simpa using hh
      rw [hc]
      simp [Nat.one_mem_divisors.mpr (NeZero.ne N)]

end
end GouInductionError
