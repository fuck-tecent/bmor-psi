import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Gaps
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Progression

/-!
After stabilization, take simultaneous limits of the normalized
coefficients in the common progression. Both directions are infinite
since each fixed translate is eventually present.
-/

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

namespace Profile
variable (P : Profile)

def slope (j : ℕ) := P.a (P.idx j) / P.a (P.idx (j+1))

def sampleTerm (j : ℕ) (n : ℤ) :=
  extend P.a (P.idx j+(P.gap j:ℤ)*n) * P.slope j ^ n / P.a (P.idx j)

def rotation (j : ℕ) := P.slope j / (P.rad j : ℂ) ^ P.gap j

theorem slope_ne (j : ℕ) : P.slope j ≠ 0 :=
  div_ne_zero (P.knot_ne_zero _) (P.knot_ne_zero _)

theorem rad_ne (j : ℕ) : (P.rad j:ℂ) ≠ 0 := by exact_mod_cast (P.rad_pos j).ne'

theorem rotation_norm (j : ℕ) : ‖P.rotation j‖ = 1 := by
  have h := P.knot_eq j
  unfold weight at h
  have he : P.rad j ^ P.idx (j+1) = P.rad j ^ P.idx j * P.rad j ^ P.gap j := by
    rw [P.idx_succ j,pow_add]
  rw [he,← mul_assoc,mul_right_comm] at h
  have h1 := mul_right_cancel₀ (pow_ne_zero _ (P.rad_pos j).ne') h
  rw [rotation,slope,norm_div,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (P.rad_pos j).le,← h1]
  field_simp [norm_ne_zero_iff.mpr (P.knot_ne_zero _),(P.rad_pos j).ne']

theorem term_repr (j : ℕ) :
    P.sampleTerm j = slice (normSeq P.a (P.rad j) (P.idx j) (P.idx j))
      (P.gap j) 0 1 (P.rotation j) := by
  funext n
  have hr := P.rad_ne j
  rw [sampleTerm,slice,one_mul,zero_add,normSeq,term_nat,term,zpow_add₀ hr,zpow_natCast,
    zpow_mul,zpow_natCast,rotation,div_zpow]
  field_simp

theorem sample_abs (j : ℕ) (n : ℤ) :
    ‖P.sampleTerm j n‖ =
      ‖normSeq P.a (P.rad j) (P.idx j) (P.idx j) ((P.gap j:ℤ)*n)‖ := by
  rw [term_repr,slice,one_mul,zero_add,norm_mul,norm_zpow,P.rotation_norm,one_zpow,one_mul]

theorem sample_bound (j : ℕ) (n : ℤ) : ‖P.sampleTerm j n‖ ≤ 1 := by
  rw [sample_abs]
  exact P.norm_seq (P.rad_pos j) (P.left j) _

theorem sample_tie (j : ℕ) : P.sampleTerm j 0 = 1 ∧ P.sampleTerm j 1 = 1 := by
  constructor
  · simp [sampleTerm,extend,P.knot_ne_zero]
  have he : (P.idx j:ℤ) + P.gap j = P.idx (j+1) := by
    exact_mod_cast (P.idx_succ j).symm
  rw [sampleTerm,zpow_one,mul_one,he,extend,ite_eq_left (by omega),Int.toNat_natCast,slope]
  field_simp [P.knot_ne_zero]

theorem sample_view (j : ℕ) (W : Window) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖W.view (P.sampleTerm j) z‖ ≤ c₀ := by
  have hv := P.spectral_seq (n := P.idx j) (P.rad_late j) (P.left j)
  have he := hv.energy (show (0:ℤ) < P.gap j by exact_mod_cast P.gap_pos j)
    (fun _ : Fin 1 => 0) (by intro i k hi; exact (hi (Subsingleton.elim i k)).elim)
    cap_pos.le W (show ‖z*P.rotation j‖ = 1 by rw [norm_mul,hz,rotation_norm,one_mul])
  simp only [Fin.sum_univ_one] at he
  rw [term_repr,Window.view_slice,one_mul]
  nlinarith only [he,cap_pos]

theorem sample_energy (j : ℕ) :
    ‖P.sampleTerm j (-1)‖^2 + ‖P.sampleTerm j 2‖^2 ≤ c₀^2-2 := by
  have hv := P.spectral_seq (n := P.idx j) (P.rad_late j) (P.left j)
  let d : ℤ := P.gap j
  have hd : 0 < d := by dsimp only [d]; exact_mod_cast P.gap_pos j
  have he := hv.four (show d*(-1) < d*0 by omega) (show d*0 < d*1 by omega)
    (show d*1 < d*2 by omega)
  simp only [d,← P.sample_abs, (P.sample_tie j).1, (P.sample_tie j).2,norm_one] at he
  linarith only [he]

theorem sample_relate (j : ℕ) (hh : P.gap j = P.gap (j+1)) (n : ℤ) :
    P.sampleTerm j (n+1) = (P.slope j / P.slope (j+1))^n * P.sampleTerm (j+1) n := by
  have hi : (P.idx j:ℤ) + P.gap j*(n+1) = P.idx (j+1) + P.gap (j+1)*n := by
    have he : (P.idx j:ℤ)+P.gap j=P.idx (j+1) := by exact_mod_cast (P.idx_succ j).symm
    rw [mul_add,mul_one,← hh]
    omega
  rw [sampleTerm,hi,sampleTerm,zpow_add₀ (P.slope_ne _),zpow_one,div_zpow]
  have h := P.slope_ne (j+1)
  have e : P.slope j * P.a (P.idx (j+1)) = P.a (P.idx j) :=
    div_mul_cancel₀ _ (P.knot_ne_zero _)
  field_simp [P.knot_ne_zero]
  rw [← e,mul_assoc]

theorem sample_left (j : ℕ) (hh : P.gap j = P.gap (j+1)) (n : ℕ) :
    P.sampleTerm (j+1) (-(n:ℤ)) =
      (P.slope j / P.slope (j+1))^n * P.sampleTerm j (1-(n:ℤ)) := by
  have h := P.sample_relate j hh (-(n:ℤ))
  rw [add_comm,← sub_eq_add_neg,zpow_neg,zpow_natCast] at h
  rw [h,mul_inv_cancel_left₀ (pow_ne_zero _ (div_ne_zero (P.slope_ne _) (P.slope_ne _)))]

theorem sample_curv (j : ℕ) (hh : P.gap j = P.gap (j+1)) :
    P.sampleTerm (j+1) (-1) = P.slope j / P.slope (j+1) := by
  simpa only [Nat.cast_one,sub_self,pow_one,(P.sample_tie j).1,mul_one] using P.sample_left j hh 1

end Profile
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

namespace Profile
variable (P : Profile)

def stage (j : ℤ) (i : ℕ) := ((i:ℤ)+j).toNat

theorem next_stage (j : ℤ) : ∀ᶠ i in along, stage (j+1) i = stage j i + 1 := by
  filter_upwards [(eventually_ge_atTop j.natAbs).filter_mono along_top] with i hi
  unfold stage
  omega

theorem stage_late (j : ℤ) : Tendsto (stage j) along atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [(eventually_ge_atTop (j.natAbs+a)).filter_mono along_top] with i hi
  unfold stage
  omega

theorem step_eq (j : ℤ) :
    ∀ᶠ i in along, P.gap (stage j i) = P.gap (stage j i+1) := by
  obtain ⟨_,_,hd⟩ := P.stabilized
  obtain ⟨n,hn⟩ := eventually_atTop.mp hd
  filter_upwards [(stage_late j).eventually (eventually_ge_atTop n)] with i hi
  exact (hn _ hi).trans (hn _ (by omega)).symm

include P in
theorem bilateral : Nonempty Bilateral := by
  have hv (j n : ℤ) : ∃ w : ℂ, Tendsto (fun i => P.sampleTerm (stage j i) n) along (𝓝 w) :=
    choose_complex (.of_forall fun i => P.sample_bound _ _)
  choose X hX using hv
  refine ⟨⟨X,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j
    exact ⟨tendsto_nhds_unique (hX j 0) (by simp only [(P.sample_tie _).1]; exact tendsto_const_nhds),
      tendsto_nhds_unique (hX j 1) (by simp only [(P.sample_tie _).2]; exact tendsto_const_nhds)⟩
  · intro j n
    exact le_of_tendsto (hX j n).norm (.of_forall fun i => P.sample_bound _ _)
  · intro j W z hz
    have hw : Tendsto (fun i => W.view (P.sampleTerm (stage j i)) z) along
        (𝓝 (W.view (X j) z)) := by
      unfold Window.view
      exact tendsto_finsetSum _ (fun n _ => tendsto_const_nhds.mul (hX j n))
    exact le_of_tendsto hw.norm (.of_forall fun i => P.sample_view _ W hz)
  · intro j n
    refine tendsto_nhds_unique_of_eventuallyEq (hX _ _)
      (((hX _ _).pow n).mul (hX _ _)) ?_
    filter_upwards [P.step_eq (j-1),next_stage (j-1)] with i hi he
    rw [sub_add_cancel] at he
    rw [he,P.sample_curv _ hi]
    exact P.sample_left _ hi _
  · intro j n
    refine tendsto_nhds_unique_of_eventuallyEq (hX _ _)
      (((hX _ _).pow n).mul (hX _ _)) ?_
    filter_upwards [P.step_eq j,next_stage j] with i hi he
    rw [he,P.sample_curv _ hi,P.sample_relate _ hi,zpow_natCast]
  intro j
  exact le_of_tendsto (((hX j (-1)).norm.pow 2).add ((hX j 2).norm.pow 2))
    (.of_forall fun i => P.sample_energy _)

end Profile

end MaxTerm513
end
