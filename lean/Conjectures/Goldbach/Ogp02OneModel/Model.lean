import Conjectures.Goldbach.Ogp02OneModel.Progression
import Conjectures.Goldbach.Ogp02GowersShort.Progressions

noncomputable section
namespace SingleApprox
open Finset OGPWindow Conjectures.Goldbach.Ogp07.Common Conjectures.Goldbach.Ogp07.L4
open scoped Classical

def Model (X : ℕ) (f g : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, g n = 0) ∨ ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 2*calY X ∧
    ∃ (χ : DirichletCharacter ℂ q) (c : ℂ) (t : ℝ),
      ‖c‖ ≤ 1 ∧ |t| ≤ 2*(calY X)^10 ∧ ∀ d k : ℕ, 0 < d → 0 < k →
      (∀ p ∈ d.primeFactors, (p : ℝ) ≤ 4*calY X) → (∀ p ∈ k.primeFactors, 4*calY X < (p : ℝ)) →
      g (d*k) = f d * c * χ k * Complex.exp (Complex.I * t * Real.log k)

def Good (X : ℕ) (f : ℕ → ℂ) (K : ℝ) :=
  ∃ g : ℕ → ℂ, Model X f g ∧ AP X (fun n => f n - g n) K ∧
    Pair (fun n => (f n - g n) / 2)

lemma zero_case {X : ℕ} {f : ℕ → ℂ} {K : ℝ} (hf : B f) (hap : AP X f K) : Good X f K := by
  refine ⟨fun _ => 0, Or.inl (fun _ => rfl), ?_, f, f, 0, hf, hf, by simp, ?_⟩
  · simpa only [sub_zero] using hap
  · intro n
    simp

lemma twist_bounds {X : ℕ} (hx : 16 ≤ X) (hy : 4 ≤ calY X) :
    calY X ≤ Real.log X ^ (1/125 : ℝ) / 4 ∧ (calY X)^10 ≤ Real.log X := by
  have hl := log_one (show (16:ℝ) ≤ X by exact_mod_cast hx)
  have hp : 0 ≤ Real.log X := by linarith
  constructor
  · have h2 : (calY X)^2 ≤ Real.log X ^ (1/125 : ℝ) := by
      unfold calY
      rw [← Real.rpow_mul_natCast hp]
      exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    nlinarith
  · unfold calY
    rw [← Real.rpow_mul_natCast hp]
    exact (Real.rpow_le_rpow_of_exponent_le hl (by norm_num :
      (1/1000000:ℝ) * ((10:ℕ):ℝ) ≤ 1)).trans_eq (Real.rpow_one _)

set_option maxHeartbeats 900000 in
theorem uniform_model : ∃ K : ℝ, 1 ≤ K ∧ ∀ (X : ℕ) (f : ℕ → ℂ), 16 ≤ X → B f → f 1 = 1 →
    Good X f K := by
  obtain ⟨P,_,hperiod⟩ := periodic
  obtain ⟨A,C,hA,N,ht⟩ := Conjectures.Goldbach.Anon02Twist
  let K : ℝ := 4 + P + N + A + Real.exp C + errorK
  have he : 0 ≤ errorK := by unfold errorK; positivity
  have hep := Real.exp_pos C
  have hp := Nat.cast_nonneg (α := ℝ) P
  have hn := Nat.cast_nonneg (α := ℝ) N
  have hk : 2 ≤ K := by unfold K; linarith
  refine ⟨2*K,by linarith,?_⟩
  intro X f hx hf hf1
  obtain ⟨hy,hyx⟩ := y_bounds hx
  have hyp : 0 < calY X := by linarith
  by_cases hsmall : calY X ≤ 2*K
  · exact zero_case hf (ap_trivial hx hsmall hf)
  have hPX : P ≤ X := by exact_mod_cast (show (P:ℝ) ≤ X by unfold K at hsmall; linarith)
  have hNX : N ≤ X := by exact_mod_cast (show (N:ℝ) ≤ X by unfold K at hsmall; linarith)
  have hAY : A ≤ calY X := by unfold K at hsmall; linarith
  have hC : C ≤ Real.log (calY X) := (Real.le_log_iff_exp_le hyp).mpr (by unfold K at hsmall; linarith)
  obtain ⟨hyL,hyt⟩ := twist_bounds hx (by linarith)
  by_cases hlarge : LargeAP X f (calY X)
  · obtain ⟨u,d,k,hu,hd,hk',hend,hbig⟩ := hlarge.ext
    obtain ⟨q,hq,hqy,χ,t,hty,hcost⟩ :=
      ht X u d k (calY X) (extZero f) hNX hAY hyL hu hd hk' hend hf.ext_bound
        ((ext_pos Nat.one_pos f).trans hf1) hf.ext_mul hbig
    have hrough : calDistRough X f q χ t ≤ 48 * Real.log (calY X) := by
      refine (calDistRough_le_calDist X hf q χ t).trans ?_
      have heq : calDist X f q χ t = calDist X (extZero f) q χ t := by
        refine sum_congr rfl fun p hp' => ?_
        rw [ext_pos (mem_filter.mp hp').2.pos]
      rw [heq]
      exact hcost.trans (by linarith [Real.log_nonneg hy])
    let b := calB X f q χ t
    let a := calModelMult X f q χ t
    let g := fun n => b * a n
    have hb : ‖b‖ ≤ 1 := norm_calB_le_one (by omega) hf χ t
    have ha : B a := isBoundedMult_calModelMult X hf q χ t
    have hg : ∀ n, 0 < n → ‖g n‖ ≤ 1 := by
      intro n hn'
      rw [show g n = b * a n by rfl, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (ha.1 n hn')
    have heq : ∀ i j : ℕ, 0 < i → 0 < j →
        (∀ p ∈ i.primeFactors, (p:ℝ) ≤ 4*calY X) → (∀ p ∈ j.primeFactors, 4*calY X < (p:ℝ)) →
        g (i*j) = f i * b * χ j * Complex.exp (Complex.I * t * Real.log j) := by
      intro i j hi hj his hjr
      obtain ⟨hs,hr⟩ := smoothPart_roughPart_unique _ hi hj his hjr
      dsimp only [g,a,calModelMult]
      rw [hs,hr]
      ring
    refine ⟨g, Or.inr ⟨q,hq,hqy,χ,b,t,hb,by linarith [abs_nonneg t],heq⟩, ?_,
      f,a,b,hf,ha,hb,fun _ => rfl⟩
    apply ap_of_periodic hx hk (by unfold K; linarith)
    · intro n hn'
      exact (norm_sub_le _ _).trans (by linarith [hf.1 n hn', hg n hn'])
    intro M r hM hl hr hry v
    refine hperiod hPX hM hl hf hf1 (fun n h _ => hg n h) hq hqy (hty.trans hyt) hrough
      ?_ hr hry (mask v r) (mask_one _ _) (mask_period _ _)
    intro i j hi hj _ his
    obtain ⟨hji,hjr⟩ := mem_filter.mp hj
    exact heq i j hi (mem_Icc.mp hji).1 his hjr
  · apply zero_case hf
    intro u d k hu hd hk' hend
    apply le_of_not_gt
    intro hlt
    apply hlarge
    exact ⟨u,d,k,hu,hd,hk',hend,le_trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 2*K)) hyp.le) hlt.le⟩

end SingleApprox
