import Conjectures.Goldbach.Ogp07CancellationFull.VPCor38
import Conjectures.Goldbach.Ogp07CancellationFull.VPScalar
import Conjectures.Goldbach.Ogp07CancellationFull.VPDist
import Conjectures.Goldbach.Ogp07CancellationFull.VPFlat

open Finset OGPWindow
open scoped Classical
namespace Conjectures.Goldbach.Ogp07.Peluse.Varied

def Uniform : Prop := ∀ s : ℕ, 2 ≤ s → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ M : ℕ, ∀ f : ℕ → ℂ, 16 ≤ M → B f → f 1 = 1 →
      U s M f ≤ C * Real.exp (-c * m₀ M f)

lemma combine (hg : Uniform) {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (P : Fin (k+1) → Polynomial ℤ) (hp : P 0 = 0) (hinj : Function.Injective P)
    (he : ∀ i, (P i).eval 0 = 0) (hdeg : ∀ i, (P i).natDegree ≤ d)
    (htop : (P (Fin.last k)).natDegree = d)
    (hdiff : ∀ i, i ≠ Fin.last k → (P (Fin.last k) - P i).natDegree = d)
    (R : ℕ) (hR : 1 ≤ R) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧
      ∀ (X Y : ℕ) (M : Fin (k+1) → ℕ) (f : Fin (k+1) → ℕ → ℂ) (w : ℤ → ℂ) (ρ : ℝ),
      Y₀ ≤ Y → Y^d ≤ X → X ≤ R*Y^d → (∀ i, M i ≤ X) →
      16 ≤ M (Fin.last k) → X ≤ R*M (Fin.last k) →
      B (f (Fin.last k)) → f (Fin.last k) 1 = 1 →
      (∀ i n, 0 < n → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
      0 < ρ → ρ ≤ 1 →
      ρ * ((X:ℝ)*Y) ≤ ‖∑ y ∈ Icc (1:ℤ) Y, w y *
        ∑ x ∈ Icc (1:ℤ) X, ∏ i, cut (M i) (f i) (x + (P i).eval y)‖ →
      ρ ≤ D * Real.exp (-δ * m₀ X (f (Fin.last k))) := by
  subst d
  obtain ⟨top,hdesc⟩ := varied_descends hk P hp hinj he hdeg hdiff
  obtain ⟨s,q,a,b,t,Y₀,hs,_,ha,hb,ht,hY₀,hpet⟩ :=
    peluse_cor38_phase_box k P 0 hk hp he hdeg hd hk top hdesc
  obtain ⟨C,c,hC,hc,hu⟩ := hg (s+1) (by omega)
  let d := (P (Fin.last k)).natDegree
  let v := a / (R:ℝ)
  have hv : 0 < v := by unfold v; positivity
  have hb' : 0 < b := by linarith
  refine ⟨Real.exp (max (t / (2*d) * (2*(1 + Real.log R)))
    ((Real.log C + c*(4*R) + (↑(s+1:ℕ):ℝ)*Real.log 3 - (↑(s+2:ℕ):ℝ)*Real.log v) /
    ((↑(s+2:ℕ):ℝ)*b))), min (t/(2*d)) (c/((↑(s+2:ℕ):ℝ)*b)),Real.exp_pos _,?_,Y₀,hY₀,?_⟩
  · unfold d; positivity
  intro X Y M f w ρ hY hy hx hm hM hX hf h1 hw hw' hr hr1 hcorr
  have hxm : 16 ≤ X := hM.trans (hm _)
  have hpy : 1 ≤ Y := hY₀.trans hY
  have hsup (i) (x : ℤ) (hu : x ∉ Icc (1:ℤ) X) : cut (M i) (f i) x = 0 := by
    have hi := hm i
    rw [mem_Icc] at hu
    rw [cut,ite_eq_right (by omega)]
  have hnorm (i) (x : ℤ) : ‖cut (M i) (f i) x‖ ≤ 1 := by
    rw [cut]
    split
    · next h => exact hw _ _ (by omega)
    · simp
  have hcase := hpet Y hY X hy w hw' (fun i => cut (M i) (f i)) ρ hr hr1 hnorm
    (hsup 0) (by
      intro i x hu
      apply hsup
      rw [mem_Icc] at hu ⊢
      have h : ∀ A : ℕ, X ≤ (A+1)*X := fun _ => Nat.le_mul_of_pos_left _ (by omega)
      intro hmem
      apply hu
      constructor
      · omega
      · exact hmem.2.trans (by exact_mod_cast h _)) hcorr
  refine exp_cost (s := s) (d := d) (Y := (Y:ℝ)) (R := (R:ℝ)) (n := m₀ (M (Fin.last k)) (f (Fin.last k)))
    hr (by positivity) (by positivity) (by positivity) hd hv hb' ht hC hc
    (m₀_nonneg hxm hf) (cost_log hxm hf) (by exact_mod_cast hx)
    (cost_compare hM (hm _) hX hf) ?_
  rcases hcase with hsmall|⟨H,hH,hl,_,μ,hμ,hbox⟩
  · exact Or.inl hsmall
  right
  have hl' : v * ρ^b * (X:ℝ) ≤ H := by
    refine le_trans ?_ hl
    have hXR : (X:ℝ) / R ≤ ((Y^d:ℕ):ℝ) := by
      rw [div_le_iff₀ (by positivity),mul_comm]
      exact_mod_cast hx
    calc
      _ = a * ρ^b * ((X:ℝ)/R) := by unfold v; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hXR (by positivity)
  have hv' : v ≤ a := div_le_self ha.le (by exact_mod_cast hR)
  have hlo : v * ρ^b * (X:ℝ) ≤ boxPowR μ (cut (M (Fin.last k)) (f (Fin.last k))) :=
    le_trans (by gcongr) hbox
  have hupp := box_upper (by omega : 1 ≤ M (Fin.last k)) _ hf μ hμ
  have hmain := norm_cancel s (by positivity) (by positivity)
    (show (M (Fin.last k):ℝ) ≤ X by exact_mod_cast hm _) (by positivity)
    (U_nonneg _ _ _) (by positivity) hl' hlo hupp
  exact hmain.trans (mul_le_mul_of_nonneg_right (hu _ _ hM hf h1) (by positivity))

end Conjectures.Goldbach.Ogp07.Peluse.Varied
