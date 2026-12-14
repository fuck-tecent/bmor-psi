import Conjectures.Goldbach.Ogp12FactorWeighted.FwAFrozenLine

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset
open PDisp (Point M D T Rough)
noncomputable section

structure FwResidual (X B P G : ℝ) (a r s : ℕ) : Prop where
  pos : 1 ≤ s
  size : (s:ℝ) ≤ X
  unit : a.Coprime s
  cop : r.Coprime s
  sf : Squarefree s
  rough : Rough P s
  fit : ((r*s*s:ℕ):ℝ) ≤ B
  multi : T s ≤ G^4

lemma fwFibre_data {X B P G : ℝ} {Q : Finset ℕ} {a r : ℕ} {d : ℕ → ℕ}
    (h : FwFactors X B P G Q a d) {s : ℕ} (hs : s ∈ fwFibre Q d r) :
    FwResidual X B P G a r s := by
  obtain ⟨q, hqf, rfl⟩ := mem_image.mp hs
  obtain ⟨hq, rfl⟩ := mem_filter.mp hqf
  obtain ⟨hp, hu⟩ := h.size q hq
  have hd := Nat.div_dvd_of_dvd (h.divisor q hq)
  exact ⟨Nat.pos_of_dvd_of_pos hd hp, (Nat.cast_le.mpr (Nat.le_of_dvd hp hd)).trans hu,
    (h.unit q hq).of_dvd_right hd, h.cop q hq, h.sf q hq, h.rough q hq, h.fit q hq,
    (fwT_dvd hp hd).trans (h.multi q hq)⟩

lemma fwFibre_le {X B P G : ℝ} {Q : Finset ℕ} {a r : ℕ} {d : ℕ → ℕ}
    (h : FwFactors X B P G Q a d) (hr : r ∈ Q.image d) :
    1 ≤ r ∧ (r:ℝ) ≤ X := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
  obtain ⟨hp, hu⟩ := h.size q hq
  exact ⟨Nat.pos_of_dvd_of_pos (h.divisor q hq) hp,
    (Nat.cast_le.mpr (Nat.le_of_dvd hp (h.divisor q hq))).trans hu⟩

lemma fwScalar_bound {X B P G : ℝ} {Q : Finset ℕ} {a r : ℕ} {d : ℕ → ℕ}
    (h : FwFactors X B P G Q a d) (hx : 1 ≤ X) (hg : 1 + Real.log X ≤ G)
    {η : ℕ → ℂ} (hη : ∀ q, ‖η q‖ ≤ 1) : ‖fwScalar (fwFibre Q d r) r η‖ ≤ G := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (fwHarmonic hx hg (S := fwFibre Q d r)
    (fun _ hs => ⟨(fwFibre_data h hs).pos, (fwFibre_data h hs).size⟩)))
  refine sum_le_sum fun s _ => ?_
  rw [norm_mul, norm_inv, Complex.norm_natCast, one_div]
  exact mul_le_of_le_one_left (by positivity) (hη _)

lemma fwFrozen_point {X A B P G : ℝ} {Q : Finset ℕ} {a r : ℕ} {d : ℕ → ℕ}
    (h : FwFactors X B P G Q a d) (hx : 1 ≤ X) (hg : 1 + Real.log X ≤ G)
    {η : ℕ → ℂ} (hη : ∀ q, ‖η q‖ ≤ 1) {p : ℤ → ℂ} (hp : (Function.support p).Finite)
    {f : Point → ℂ} (hf' : ∀ z ∉ fwBox A, f z = 0) (W : Finset Point) :
    (∑ w ∈ W, fwEnergy r w p (fwFrozen Q a η d r w f)) ≤
    2 * G^2 * (∑ w ∈ W, fwEnergy r w p (mask r a w f)) +
      2 * (∑ w ∈ W, fwEnergy r w p (fwRest (fwFibre Q d r) r a η w f)) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  have hd (q : ℕ) (hq : q ∈ Q) (he : d q = r) : r ∣ q ∧ r.Coprime (q/r) := by
    rw [← he]
    exact ⟨h.divisor q hq, h.cop q hq⟩
  have hz (z : Point) (hz : z ∉ fwBox A) : mask r a w f z = 0 := by rw [fwMask_eq, hf' _ hz, mul_zero]
  rw [fwFrozen_split f hd]
  refine (fwEnergy_add_box hp (A := A) (fun z h => by rw [hz z h, mul_zero])
    (fun z h => by rw [fwRest, hz z h, zero_mul])).trans ?_
  rw [fwEnergy_scale, mul_assoc 2 (G^2)]
  have he := fwEnergy_nn r w p (mask r a w f)
  have hc := fwScalar_bound (r := r) h hx hg hη
  gcongr

theorem fwFrozen_rest {X A B C G L K H : ℝ} {Q : Finset ℕ} {a r : ℕ} {d : ℕ → ℕ}
    (h : FwFactors X B (L^100) G Q a d) (hx : A^2 * B^2 ≤ X) (hg : 1 + Real.log X ≤ G)
    (hG : 1000000 ≤ G) (hL : G ^ 100 ≤ L)
    (hb : PDisp.CircleBound) (hi : PDisp.Inter) (hc : 0 ≤ C) (hc' : C ≤ G) (hs : PDisp.Spec C)
    (hK : 0 < K) (hH : 0 ≤ H) (hk' : 1/K ≤ 1/L^100) (hH' : H/K ≤ L)
    (hb' : 1 ≤ B) (ha : B ≤ A) (hh' : 4*H*r*B ≤ 4*A)
    (f : Point → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (hf' : ∀ z ∉ fwBox A, f z = 0)
    (p : ℤ → ℂ) (hp : (Function.support p).Finite) (hp' : (∑' k, ‖p k‖) ≤ 1)
    (hk : ∀ k, p k ≠ 0 → ‖p k‖ ≤ 1/K) (hh : ∀ k, p k ≠ 0 → |(k:ℝ)| ≤ H)
    (η : ℕ → ℂ) (hη : ∀ q, ‖η q‖ ≤ 1)
    {W : Finset Point} (hw : W ⊆ fwBox B) (hr : r ∈ Q.image d) :
    (∑ w ∈ W, fwEnergy r w p (fwRest (fwFibre Q d r) r a η w f)) ≤ X/L * (1/(r:ℝ)) := by
  have h₁ := (fwFibre_le h hr).1
  let _ : NeZero r := ⟨by omega⟩
  have hG₁ : 1 ≤ G := by linarith
  have hL₁ : 1 ≤ L := (one_le_pow₀ hG₁).trans hL
  have hs₁ : (fwFibre Q d r).Nonempty ∧ a.Coprime r ∧ T r ≤ G^4 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    exact ⟨⟨q / d q, mem_image.mpr ⟨q, mem_filter.mpr ⟨hq,rfl⟩, rfl⟩⟩,
      (h.unit q hq).of_dvd_right (h.divisor q hq),
      (fwT_dvd (h.size q hq).1 (h.divisor q hq)).trans (h.multi q hq)⟩
  obtain ⟨N,hN,hmax⟩ := exists_max_image (fwFibre Q d r) id hs₁.1
  have hn := fwFibre_data h hN
  have hN' : 1 + Real.log N ≤ G := by
    exact le_trans (add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hn.pos) hn.size) 1) hg
  have hS : fwFibre Q d r ⊆ Icc 1 N := fun s ht => mem_Icc.mpr ⟨(fwFibre_data h ht).pos, hmax s ht⟩
  refine (fwDisp_bound (P := L^100) (G := G^4) hb hi hc hs hn.pos (one_le_pow₀ hL₁) (one_le_pow₀ hG₁) hK hH
    hs₁.2.1 hS (fun _ ht => (fwFibre_data h ht).unit)
    (fun _ ht => (fwFibre_data h ht).cop) (fun _ ht => (fwFibre_data h ht).sf)
    (fun _ ht => (fwFibre_data h ht).rough) (fun _ ht => (fwFibre_data h ht).multi)
    hb' ha hn.fit hh' f hf hf' p hp hp' hk hh η hη hw).trans ?_
  have hE := fwLarge_saving (G := G) (L := L) (C := C) (H := H) (K := K) (N := N)
    hG hL hc hc' hH hK hH' hk' hn.pos hN'
  exact fwNumeric (G := G) (L := L) (X := X) (A := A) (B := B) (r := r)
    hG hL hs₁.2.2 hx hE

theorem fwFrozen_bound {X A B C G L K H : ℝ} {Q : Finset ℕ} {a : ℕ} {d : ℕ → ℕ}
    (h : FwFactors X B (L^100) G Q a d) (hx : A^2 * B^2 ≤ X) (hg : 1 + Real.log X ≤ G)
    (hG : 1000000 ≤ G) (hL : G ^ 100 ≤ L)
    (hb : PDisp.CircleBound) (hi : PDisp.Inter) (hc : 0 ≤ C) (hc' : C ≤ G) (hs : PDisp.Spec C)
    (hK : 0 < K) (hH : 0 ≤ H) (hk' : 1/K ≤ 1/L^100) (hH' : H/K ≤ L)
    (hb' : 1 ≤ B) (ha : B ≤ A) (hh' : ∀ r ∈ Q.image d, 4*H*r*B ≤ 4*A)
    (f : Point → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (hf' : ∀ z ∉ fwBox A, f z = 0)
    (p : ℤ → ℂ) (hp : (Function.support p).Finite) (hp' : (∑' k, ‖p k‖) ≤ 1)
    (hk : ∀ k, p k ≠ 0 → ‖p k‖ ≤ 1/K) (hh : ∀ k, p k ≠ 0 → |(k:ℝ)| ≤ H)
    (η : ℕ → ℂ) (hη : ∀ q, ‖η q‖ ≤ 1)
    {W : Finset Point} (hw : W ⊆ fwBox B)
    (hmain : (∑ r ∈ Q.image d, ∑ w ∈ W, fwEnergy r w p (mask r a w f)) ≤ X/L)
    (I : Finset ℕ) :
    (∑ r ∈ I, ∑ w ∈ W, fwEnergy r w p (fwFrozen Q a η d r w f)) ≤ 4*G^2*(X/L) := by
  have hG₁ : 1 ≤ G := by linarith
  have hL₁ : 1 ≤ L := (one_le_pow₀ hG₁).trans hL
  have hx₁ : 1 ≤ X := (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (hb'.trans ha)) (one_le_pow₀ hb')).trans hx
  have hx₀ : 0 ≤ X/L := by positivity
  have hu : (∑ r ∈ Q.image d, X/L * (1/(r:ℝ))) ≤ X/L * G := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (fwHarmonic hx₁ hg fun _ hr => fwFibre_le h hr) hx₀
  have he : (∑ r ∈ Q.image d, ∑ w ∈ W,
      fwEnergy r w p (fwRest (fwFibre Q d r) r a η w f)) ≤ X/L * G := by
    refine le_trans (sum_le_sum fun r hr => ?_) hu
    exact fwFrozen_rest h hx hg hG hL hb hi hc hc' hs hK hH hk' hH' hb' ha
      (hh' r hr) f hf hf' p hp hp' hk hh η hη hw hr
  refine (fwFrozen_restrict Q I a d W η p f).trans ?_
  refine (sum_le_sum fun r _ => fwFrozen_point (r := r) h hx₁ hg hη hp hf' W).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 2*G^2))
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left (le_self_pow₀ hG₁ (by decide : 2 ≠ 0)) hx₀]

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
