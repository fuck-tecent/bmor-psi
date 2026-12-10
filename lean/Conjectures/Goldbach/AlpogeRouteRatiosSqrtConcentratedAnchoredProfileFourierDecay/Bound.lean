import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchoredProfileFourierDecay.Atom
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchoredProfileFourierDecay.Fourier

open Set MeasureTheory
namespace AnchoredDecay
noncomputable section

private theorem dom {f : ℝ → ℂ} {g : ℝ → ℝ} (hf : Continuous f) (hg : IntegrableOn g (Ioi 0))
    (hh : ∀ u, 0≤u → ‖f u‖≤g u) : IntegrableOn f (Ioi 0) := by
  apply hg.mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
  exact hh u hu.out.le

theorem major_int {N p : ℝ} (hN : 0<N) (hp : 0<p) :
    IntegrableOn (major N p) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), major N p u) ≤ mass p*
      ((p+5/2)^2+(2*(p+5/2)+1)*91*p/84+91^2*p*(p+1)/84^2) := by
  have h := moment hN hp
  have h' := moment hN (show 0<p+1 by linarith)
  have h'' := moment hN (show 0<p+1+1 by linarith)
  let A := p+5/2
  let K := (2*A+1)*91
  have hK : 0≤K := by dsimp [K,A];positivity
  have h0 := h.1.const_mul (A^2)
  have h1 := h'.1.const_mul K
  have h2 := h''.1.const_mul (91^2:ℝ)
  refine ⟨(h0.add h1).add h2,?_⟩
  have h01 : IntegrableOn (fun u => A^2*E N p u+K*E N (p+1) u) (Ioi 0) := h0.add h1
  change (∫ u in Ioi (0:ℝ), A^2*E N p u+K*E N (p+1) u+91^2*E N (p+1+1) u) ≤ _
  rw [integral_add h01 h2,integral_add h0 h1]
  simp only [integral_const_mul]
  have hh := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h.2 (sq_nonneg A))
    (mul_le_mul_of_nonneg_left h'.2 hK)) (mul_le_mul_of_nonneg_left h''.2 (by norm_num : (0:ℝ)≤91^2))
  refine hh.trans_eq ?_
  rw [step (show 0<p+1 by linarith),step hp]
  dsimp [A,K];ring

private theorem ints {N p d θ : ℝ} (hN : 0<N) (hp : 0<p) (hd : 0≤d) (hd' : d≤5/2) (ht : |θ|≤1) :
    IntegrableOn (atom N p d θ) (Ioi 0) ∧ IntegrableOn (v N p d θ) (Ioi 0) ∧
    IntegrableOn (a N p d θ) (Ioi 0) := by
  have h := moment hN hp
  have h' := moment hN (show 0<p+1 by linarith)
  have hm := major_int hN hp
  constructor
  · exact dom (continuous_iff_continuousAt.mpr fun u => (atom_deriv N p d θ u).continuousAt) h.1
      (fun u hu => atom_le hN p d θ u hd hu)
  constructor
  · exact dom (continuous_iff_continuousAt.mpr fun u => (v_deriv N p d θ u).continuousAt)
      ((h.1.const_mul (p+5/2)).add (h'.1.const_mul 91))
      (fun u hu => first_le hN hp hd hd' ht hu)
  · exact dom (by unfold a atom fac X;fun_prop) hm.1 (fun u hu => second_le hN hp hd hd' ht hu)

theorem result {N p η θ γ : ℝ} (hN : 0<N) (hp : 0<p) (he : 0<η) (he' : η≤1/16)
    (ht : |θ|≤1) (hγ : γ≠0) :
    let g := fun u => atom N p η θ u - atom N p (5/2) θ u
    IntegrableOn (fun u => g u*osc γ u) (Ioi 0) ∧
    ‖FT γ g‖ ≤ ((5/2-η)*(1/N)^p*Real.exp (-84/N) +
      2*mass p*((p+5/2)^2+(2*(p+5/2)+1)*91*p/84+91^2*p*(p+1)/84^2))/γ^2 := by
  intro g
  let b := fun u => v N p η θ u-v N p (5/2) θ u
  let h := fun u => a N p η θ u-a N p (5/2) θ u
  have he2 : η≤5/2 := by linarith
  have i := ints hN hp he.le he2 ht
  have j := ints (d:=(5/2)) hN hp (by norm_num) le_rfl ht
  have ig : IntegrableOn g (Ioi 0) := i.1.sub j.1
  have ib : IntegrableOn b (Ioi 0) := i.2.1.sub j.2.1
  have ih : IntegrableOn h (Ioi 0) := i.2.2.sub j.2.2
  have eq0 : atom N p η θ 0 = atom N p (5/2) θ 0 := by simp [atom]
  have h0 : g 0 = 0 := sub_eq_zero.mpr eq0
  have hb : b 0 = atom N p η θ 0 * ((5/2-η:ℝ):ℂ) := by
    dsimp only [b,v];rw [← eq0];unfold fac;push_cast;ring
  have hn : ‖b 0‖ = (5/2-η)*(1/N)^p*Real.exp (-84/N) := by
    rw [hb,norm_mul,atom_norm hN,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr he2)]
    simp only [mul_zero,Real.exp_zero,one_mul,E,X]
    rw [show -(84*(1/N)) = -84/N by ring];ring
  have hh : (∫ u in Ioi (0:ℝ), ‖h u‖) ≤
    2*(mass p*((p+5/2)^2+(2*(p+5/2)+1)*91*p/84+91^2*p*(p+1)/84^2)) := by
    have m := major_int hN hp
    calc
      _ ≤ ∫ u in Ioi (0:ℝ), (2:ℝ)*major N p u := by
        apply setIntegral_mono_on ih.norm (m.1.const_mul 2) measurableSet_Ioi
        intro u hu
        have h1 := second_le (d:=η) hN hp he.le he2 ht hu.out.le
        have h2 := second_le (d:=(5/2)) hN hp (by norm_num) le_rfl ht hu.out.le
        exact (norm_sub_le _ _).trans (by linarith only [h1,h2])
      _ = 2*∫ u in Ioi (0:ℝ),major N p u := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left m.2 (by norm_num)
  refine ⟨osc_int ig γ,?_⟩
  have t := twice (fun u => (atom_deriv N p η θ u).sub (atom_deriv N p (5/2) θ u))
    (fun u => (v_deriv N p η θ u).sub (v_deriv N p (5/2) θ u)) ig ib ih h0 hγ
  apply t.trans
  change (‖b 0‖ + ∫ u in Ioi (0:ℝ), ‖h u‖)/γ^2 ≤ _
  rw [hn]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [hh]
end
end AnchoredDecay
