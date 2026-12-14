import Conjectures.Goldbach.PcSingleStepFourierMoments.Costs
import Conjectures.Goldbach.PcSingleStepFourierMoments.Energy
import Conjectures.Goldbach.PcSingleStepFourierMoments.Cover

noncomputable section
open Real Finset
namespace PCMom
variable {b m q : ℕ}

theorem fall (hb : 0 < b) (hm : 24*b ≤ 25*m) {x y : ℝ}
    (hy : |y| ≤ b/2) (hx : S (y/b) ≤ S x) :
    G m x * |y| ≤ 521/1000 := by
  have hb' : (0:ℝ) < b := by positivity
  have hmp : 0 < m := by omega
  have hmb : 24*(b:ℝ) ≤ 25*m := by exact_mod_cast hm
  have hz : |π*(y/b)| = π*(|y|/b) := by
    rw [abs_mul,abs_of_pos pi_pos,abs_div,show |(b:ℝ)| = b from abs_of_pos hb']
  have hs : 2*(|y|/b) ≤ S x := by
    apply le_trans _ hx
    have hh : |y|/b ≤ 1/2 := (div_le_iff₀ hb').mpr (by linarith)
    have ht := mul_abs_le_abs_sin (show |π*(y/b)| ≤ π/2 by rw [hz]; nlinarith [pi_pos])
    rw [hz,← mul_assoc,div_mul_cancel₀ _ pi_pos.ne'] at ht
    exact ht
  have hn := mul_le_mul_of_nonneg_left hs (gn m x)
  rw [sineK] at hn
  have h1 := hn.trans (mul_le_of_le_one_right (by positivity) (su _))
  have hm' : (0:ℝ) < m := by positivity
  field_simp at h1
  apply le_of_mul_le_mul_right _ hm'
  linarith only [h1,hmb,hm']

theorem scalarPeak (m : ℕ) (hq : 0 < q) :
    Peak m 0 q 431 1 0 (fun x => loss (val q) (G m x)) := by
  refine ⟨hq,Or.inl rfl,by norm_num,le_rfl,by norm_num,fun _ => rfl,?_,
    fun x => loss_cap (vp hq) (gn m x),?_,?_⟩
  · intro x k
    rw [G,Kper,G]
  · intro _ b hb hm y hy hz
    exact loss_fade (vp hq) (gn _ _) hy (fall hb hm hz le_rfl) (by norm_num)
  · intro x r F Z _ hr hn hf _ _
    have h := young (gn m x) ((vp hq).trans_le hr)
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hf 2)
      (sub_nonneg.mpr (Cmono (vp hq) hr))
    unfold loss cap
    unfold C at *
    linarith only [h,hh]

theorem scalarEnergy (hm : m ≤ b) (hp : 0 < m) (q : ℕ) (t : ℝ) :
    samples b t (W m) ≤ samples b t (fun x => loss (val q) (G m x)) +
      (C (val q)*((b:ℝ)/m) + (b:ℝ)*P ((m:ℝ)⁻¹)/5) := by
  have he := gsumSq hm hp t
  unfold samples at *
  simp only [loss,sum_sub_distrib,← mul_sum,he,Wsplit,sum_add_distrib]
  have hs : (∑ i ∈ range b, P ((m:ℝ)⁻¹*S (m*((i+t)/b)))/5) ≤
      (b:ℝ)*P ((m:ℝ)⁻¹)/5 := by
    refine le_trans (b := ∑ _i ∈ range b, P ((m:ℝ)⁻¹)/5) (sum_le_sum ?_) ?_
    · intro i _
      exact div_le_div_of_nonneg_right
        (pm (mul_nonneg (by positivity) (sn _)) (mul_le_of_le_one_right (by positivity) (su _)))
        (by norm_num)
    · rw [sum_const,card_range,nsmul_eq_mul,mul_div_assoc]
  linarith only [hs]

def Scalar (b m : ℕ) := ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 →
  samples b t (W m) ≤ (b:ℝ)^(8/625:ℝ) * w t

theorem viaDirect {R : ℕ} (hb : 0 < b) (hp : 0 < m) (hm : m ≤ b)
    (hr : R^625 ≤ b^8*D^625)
    (hc : Covers (fun i j => directOK b m R i j = true) 0 5000000000) :
    Scalar b m := by
  intro t ht ht'
  obtain ⟨l,u,h,hl,hu⟩ := covered hc ht ht'
  exact directSound hb hp hm (rateS hr) h t hl hu ht'

theorem viaScalar {a A J b₀ B r R Z : ℕ} (h : Radix b m 0 a A J) (ha : 0 < a)
    (hq : 0 < q) (hb : 0 < b₀) (hb' : b₀ ≤ b) (hB : r = 0 → b ≤ B)
    (hr : r = 0 ∨ J ≤ r^2+1)
    (hz : sCost b₀ B a q J r = Z) (hR : R^625 ≤ b₀^8*D^625)
    (hc : Covers (fun l u => scalarTest a A q J R Z l u = true) 0 5000000000) :
    Scalar b m := by
  intro t ht ht'
  obtain ⟨l,u,hc',hl,hu⟩ := covered hc ht ht'
  rw [scalarTest,decide_eq_true_eq] at hc'
  have hR' := rateS (R := R) (b := b) (hR.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb' 8)))
  have h1 := vle hc'
  rw [va,va] at h1
  have h2 := scalarCost h ha hq hb hb' hB
  rw [hz] at h2
  have h3 := (scalarPeak m hq).bound h D (r := r) (t := t)
    (hr.imp_right fun h => ⟨h,by decide⟩) (by rwa [abs_of_nonneg ht] : val l ≤ |t|)
    (by rwa [abs_of_nonneg ht] : |t| ≤ val u) (by rwa [abs_of_nonneg ht])
  rw [sbill,mul_one] at h3
  linarith only [scalarEnergy h.mb h.mp q t,h1,h2,h3,target_le hR' hl ht']

theorem scalarAll (hb : 0 < b) (h : Scalar b m) (v : ℝ) :
    samples b v (W m) ≤ (b:ℝ)^(8/625:ℝ) * w v := by
  let t := v - round v
  have ht : |t| ≤ 1/2 := abs_sub_round _
  have he : v = t + round v := by unfold t; ring
  conv => lhs; rw [he,sample_shift hb (Wper m)]
  conv => rhs; rw [he,wper]
  have hh := h |t| (abs_nonneg t) ht
  rcases le_total 0 t with h0|h0
  · rwa [abs_of_nonneg h0] at hh
  · rw [abs_of_nonpos h0,w,sneg] at hh
    rw [← flipSum hb (Wper m),w]
    simpa only [Wneg] using hh

end PCMom
