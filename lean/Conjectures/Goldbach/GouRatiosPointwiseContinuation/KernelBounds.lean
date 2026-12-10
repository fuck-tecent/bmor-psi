import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.GammaCrude
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ZetaCrude
open scoped Topology
open Complex
open GouMainAnalytic GouReciprocalKernel
namespace GouKernelBounds
noncomputable section

theorem R_bound : ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ), 0<q → ∀ z:ℂ,
    1/2≤z.re → z.re≤3/2 → ‖R q z‖≤K*(q:ℝ)*(1+|z.im|)^3 := by
  obtain ⟨K,hK,hZ⟩ := GouZetaCrude.zetaReg_bound
  refine ⟨K,hK,?_⟩
  intro q hq z hz0 hz1
  rw [R,norm_mul]
  calc
    _ ≤ (K*(1+|z.im|)^3)*(q:ℝ) := mul_le_mul (hZ z hz0 hz1)
      (GouEulerCrude.finiteEuler_bound q hq (by linarith)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem invZetaQ_bound (hGRH:GouRatioBounds.GRH) : ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ), 0<q →
    ∀ z:ℂ, 3/4≤z.re → ‖invZetaQ q z‖≤K*(q:ℝ)^2*(1+|z.im|) := by
  obtain ⟨K,hK,hZ⟩ := GoldbachSquareRatios.invZeta_bound_of_RH (grh_implies_rh hGRH)
    (1/4) 1 (by norm_num) (by norm_num)
  refine ⟨K,hK,?_⟩
  intro q hq z hz
  have hi : ‖GouReciprocalKernel.invZeta z‖≤K*(1+|z.im|) := by
    simpa only [GouReciprocalKernel.invZeta,GoldbachSquareRatios.invZeta,Real.rpow_one] using hZ z (by linarith)
  rw [invZetaQ,div_eq_mul_inv,norm_mul]
  calc
    _ ≤ (K*(1+|z.im|))*(q:ℝ)^2 := mul_le_mul hi (GouEulerCrude.finiteEuler_inv_bound q hq hz)
      (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem Z_line_bound (η:ℝ) (hη:0<η) (q:ℕ) (hq:0<q) (s t:ℂ)
    (hs:s.re=1/2+η) (ht:t.re=1/2+η) :
    ‖Z q (s+t)‖≤((1+2*η)/(2*η))*(q:ℝ) := by
  have hh := AnalyticNumberTheory.RiemannZeta.norm_riemannZeta_le_of_one_lt_re
    (show 1<(s+t).re by rw [Complex.add_re,hs,ht]; linarith) (s+t).im
  rw [Complex.re_add_im] at hh
  have he : (s+t).re=1+2*η := by rw [Complex.add_re,hs,ht]; ring
  rw [he] at hh
  have hsub : 1+2*η-1=2*η := by ring
  rw [hsub] at hh
  rw [Z,norm_mul]
  exact mul_le_mul hh (GouEulerCrude.finiteEuler_bound q hq (by rw [he]; linarith))
    (norm_nonneg _) (by positivity)

theorem B_bound (hGRH:GouRatioBounds.GRH) (η:ℝ) (hη:0<η) :
    ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ), 0<q → ∀ a b s t:ℂ,
      3/4≤(a+t).re → 3/4≤(b+s).re → s.re=1/2+η → t.re=1/2+η →
      ‖B q a b s t‖≤K*(q:ℝ)^5*(1+|(a+t).im|)*(1+|(b+s).im|) := by
  obtain ⟨K,hK,hInv⟩ := invZetaQ_bound hGRH
  let ZC : ℝ := (1+2*η)/(2*η)
  refine ⟨ZC*K^2*GouEulerStrip.boundConstant,?_,?_⟩
  · unfold ZC GouEulerStrip.boundConstant
    positivity
  · intro q hq a b s t ha hb hs ht
    have hZ := Z_line_bound η hη q hq s t hs ht
    have hA := GouEulerStrip.A_norm_bound q a b s t ha hb (by rw [Complex.add_re,hs,ht]; linarith)
    rw [B]
    simp only [norm_mul]
    calc
      _ ≤ (ZC*q)*(K*q^2*(1+|(a+t).im|))*(K*q^2*(1+|(b+s).im|))*GouEulerStrip.boundConstant := by
        apply mul_le_mul ?_ hA (norm_nonneg _) (by positivity)
        apply mul_le_mul ?_ (hInv q hq _ hb) (norm_nonneg _) (by positivity)
        exact mul_le_mul hZ (hInv q hq _ ha) (norm_nonneg _) (by dsimp [ZC]; positivity)
      _ = _ := by ring

def height (a b s t:ℂ) : ℝ := 1+|a.im|+|b.im|+|s.im|+|t.im|

theorem numerator_bound (hGRH:GouRatioBounds.GRH) (η:ℝ) (hη:0<η) :
    ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ) [NeZero q], ∀ a b s t:ℂ,
      1/4≤a.re → a.re≤3/4 → 1/4≤b.re → b.re≤3/4 → s.re=1/2+η → t.re=1/2+η →
      ‖numerator q a b s t‖≤K*(q:ℝ)^9*(height a b s t)^9 := by
  obtain ⟨KR,hKR,hR⟩ := R_bound
  obtain ⟨KB,hKB,hB⟩ := B_bound hGRH η hη
  obtain ⟨KH,hKH,hH⟩ := GouGammaCrude.H_bound
  refine ⟨KR*KB*(1+KH),by positivity,?_⟩
  intro q _ a b s t ha0 ha1 hb0 hb1 hs ht
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  let W : ℝ := height a b s t
  have hW : 1≤W := by dsimp [W,height]; linarith [abs_nonneg a.im,abs_nonneg b.im,abs_nonneg s.im,abs_nonneg t.im]
  have haim : 1+|a.im|≤W := by dsimp [W,height]; linarith [abs_nonneg b.im,abs_nonneg s.im,abs_nonneg t.im]
  have hbim : 1+|b.im|≤W := by dsimp [W,height]; linarith [abs_nonneg a.im,abs_nonneg s.im,abs_nonneg t.im]
  have habim : 1+|a.im+b.im|≤W := by dsimp [W,height]; linarith [abs_add_le a.im b.im,abs_nonneg s.im,abs_nonneg t.im]
  have hatim : 1+|a.im+t.im|≤W := by dsimp [W,height]; linarith [abs_add_le a.im t.im,abs_nonneg b.im,abs_nonneg s.im]
  have hbsim : 1+|b.im+s.im|≤W := by dsimp [W,height]; linarith [abs_add_le b.im s.im,abs_nonneg a.im,abs_nonneg t.im]
  have hbtim : 1+|-b.im+t.im|≤W := by
    dsimp [W,height]
    have hh:=abs_add_le (-b.im) t.im
    rw [abs_neg] at hh
    linarith [abs_nonneg a.im,abs_nonneg s.im]
  have hasim : 1+|-a.im+s.im|≤W := by
    dsimp [W,height]
    have hh:=abs_add_le (-a.im) s.im
    rw [abs_neg] at hh
    linarith [abs_nonneg b.im,abs_nonneg t.im]
  have hRa : ‖R q (a+b)‖≤KR*q*W^3 := by
    apply (hR q hq (a+b) (by rw [Complex.add_re]; linarith) (by rw [Complex.add_re]; linarith)).trans
    rw [Complex.add_im]
    gcongr
  have hRr : ‖R q (2-a-b)‖≤KR*q*W^3 := by
    have hre : (2-a-b).re=2-a.re-b.re := by simp
    have him : (2-a-b).im= -(a.im+b.im) := by simp; ring
    apply (hR q hq (2-a-b) (by rw [hre]; linarith) (by rw [hre]; linarith)).trans
    rw [him,abs_neg]
    gcongr
  have hBa : ‖B q a b s t‖≤KB*q^5*W^2 := by
    have hh:=hB q hq a b s t (by rw [Complex.add_re,ht]; linarith)
      (by rw [Complex.add_re,hs]; linarith) hs ht
    apply hh.trans
    rw [Complex.add_im,Complex.add_im]
    calc
      _ ≤ KB*q^5*W*W := by gcongr
      _ = _ := by ring
  have hBr : ‖B q (1-b) (1-a) s t‖≤KB*q^5*W^2 := by
    have hh:=hB q hq (1-b) (1-a) s t
      (by simp only [Complex.add_re,Complex.sub_re,Complex.one_re,ht]; linarith)
      (by simp only [Complex.add_re,Complex.sub_re,Complex.one_re,hs]; linarith) hs ht
    apply hh.trans
    simp only [Complex.add_im,Complex.sub_im,Complex.one_im,zero_sub]
    calc
      _ ≤ KB*q^5*W*W := by gcongr
      _ = _ := by ring
  have hHH : ‖H q a b‖≤KH*q^3*W^4 := by
    apply (hH q a b ha0 ha1 hb0 hb1).trans
    calc
      _ ≤ KH*q^3*W^2*W^2 := by gcongr
      _ = _ := by ring
  have hP : ((P q).card:ℝ)≤q := by exact_mod_cast GouRatioBounds.prim_card_le q
  have hT1 : ‖((P q).card:ℂ)*R q (a+b)*B q a b s t‖≤KR*KB*(q:ℝ)^9*W^9 := by
    simp only [norm_mul,Complex.norm_natCast]
    calc
      _ ≤ (q:ℝ)*(KR*q*W^3)*(KB*q^5*W^2) := by
        apply mul_le_mul ?_ hBa (norm_nonneg _) (by positivity)
        exact mul_le_mul hP hRa (norm_nonneg _) (by positivity)
      _ = KR*KB*(q:ℝ)^7*W^5 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  have hT2 : ‖H q a b*R q (2-a-b)*B q (1-b) (1-a) s t‖≤KH*KR*KB*(q:ℝ)^9*W^9 := by
    simp only [norm_mul]
    calc
      _ ≤ (KH*q^3*W^4)*(KR*q*W^3)*(KB*q^5*W^2) := by gcongr
      _ = _ := by ring
  unfold numerator
  calc
    _ ≤ ‖((P q).card:ℂ)*R q (a+b)*B q a b s t‖+
      ‖H q a b*R q (2-a-b)*B q (1-b) (1-a) s t‖ := norm_sub_le _ _
    _ ≤ KR*KB*(q:ℝ)^9*W^9+KH*KR*KB*(q:ℝ)^9*W^9 := add_le_add hT1 hT2
    _ = _ := by ring

end
end GouKernelBounds
