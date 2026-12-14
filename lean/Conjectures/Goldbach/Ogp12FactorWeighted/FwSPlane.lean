import Conjectures.Goldbach.Ogp12FactorWeighted.FwSProjection
import Conjectures.Goldbach.Ogp12FiWeighted.RationalRows

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
noncomputable section

def fiveDet (i j : Fin 5) : ℤ := (fiveDirs i).1*(fiveDirs j).2 - (fiveDirs j).1*(fiveDirs i).2

def fiveScaled (u : ℕ) (s : ℝ × ℝ) :=
  ∃ x y : ℤ, (u:ℝ)*s.1 = x ∧ (u:ℝ)*s.2 = y

def fiveApprox (F Δ : ℝ) (H : ℕ) (t : ℝ × ℝ) :=
  ∃ (u : ℕ) (s : ℝ × ℝ), 0 < u ∧ (u:ℝ) ≤ F^30 * (H:ℝ)^15 ∧ fiveScaled u s ∧
    (u:ℝ)*|t.1-s.1| ≤ F^40 * (H:ℝ)^14 * Δ ∧
    (u:ℝ)*|t.2-s.2| ≤ F^40 * (H:ℝ)^14 * Δ

lemma five_det_info (i j : Fin 5) : |(fiveDet i j : ℝ)| ≤ 3 ∧
    (i ≠ j → 1 ≤ |(fiveDet i j : ℝ)|) := by
  have h : ∀ i j, |fiveDet i j| ≤ 3 ∧ (i ≠ j → 1 ≤ |fiveDet i j|) := by decide
  exact ⟨by exact_mod_cast (h i j).1, fun he => by exact_mod_cast (h i j).2 he⟩

lemma five_det_ne {i j : Fin 5} (h : i ≠ j) : (fiveDet i j:ℝ) ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le zero_lt_one ((five_det_info i j).2 h))

lemma five_dir_size (i : Fin 5) :
    |((fiveDirs i).1:ℝ)| ≤ 3 ∧ |((fiveDirs i).2:ℝ)| ≤ 3 := by
  have h : ∀ i, |(fiveDirs i).1| ≤ 3 ∧ |(fiveDirs i).2| ≤ 3 := by decide
  exact ⟨by exact_mod_cast (h i).1,by exact_mod_cast (h i).2⟩

def fiveCramer (i j : Fin 5) (a b : ℝ) : ℝ × ℝ :=
  ((a*(fiveDirs j).2 - b*(fiveDirs i).2)/fiveDet i j,
   (b*(fiveDirs i).1 - a*(fiveDirs j).1)/fiveDet i j)

lemma five_cramer_spec {i j : Fin 5} (h : i ≠ j) (a b : ℝ) :
    fiveSlope i (fiveCramer i j a b) = a ∧ fiveSlope j (fiveCramer i j a b) = b := by
  have hn := five_det_ne h
  unfold fiveSlope fiveDot fiveCramer
  simp only
  constructor <;> field_simp <;> unfold fiveDet <;> push_cast <;> ring

lemma five_cramer_bound {i j : Fin 5} (h : i ≠ j) {s t : ℝ × ℝ} {U E : ℝ}
    (hi : U*|fiveSlope i t - fiveSlope i s| ≤ E)
    (hj : U*|fiveSlope j t - fiveSlope j s| ≤ E) (hu : 0 ≤ U) :
    U*|t.1-s.1| ≤ 6*E ∧ U*|t.2-s.2| ≤ 6*E := by
  have hv := (five_det_info i j).2 h
  have hn := (mul_nonneg hu (abs_nonneg _)).trans hi
  let a := fiveSlope i t - fiveSlope i s
  let b := fiveSlope j t - fiveSlope j s
  have aux (w x y : ℝ) (hx : |x| ≤ 3) (hy : |y| ≤ 3)
      (he : (fiveDet i j:ℝ) * w = a*x-b*y) : U*|w| ≤ 6*E := by
    calc
      _ ≤ U*(|(fiveDet i j:ℝ)| * |w|) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) hv) hu
      _ = U*|a*x-b*y| := by rw [← abs_mul, he]
      _ ≤ U*(|a*x|+|b*y|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hu
      _ ≤ E*3+E*3 := by
        rw [mul_add,abs_mul,abs_mul,← mul_assoc,← mul_assoc]
        exact add_le_add (mul_le_mul hi hx (abs_nonneg _) hn) (mul_le_mul hj hy (abs_nonneg _) hn)
      _ = _ := by ring
  constructor
  · exact aux _ _ _ (five_dir_size j).2 (five_dir_size i).2 (by
      unfold fiveDet a b fiveSlope fiveDot; push_cast; ring)
  · rw [abs_sub_comm]
    exact aux _ _ _ (five_dir_size j).1 (five_dir_size i).1 (by
      unfold fiveDet a b fiveSlope fiveDot; push_cast; ring)

lemma five_cramer_scaled {i j : Fin 5} (h : i ≠ j) (n : ℕ) {a b : ℝ} {x y : ℤ}
    (hx : (n:ℝ)*a = x) (hy : (n:ℝ)*b = y) :
    fiveScaled ((fiveDet i j).natAbs * n) (fiveCramer i j a b) := by
  have hn := five_det_ne h
  have hsign : ∃ z : ℤ, ((fiveDet i j).natAbs:ℝ) = z*(fiveDet i j : ℝ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rcases lt_or_gt_of_ne hn with h1|h1
    · exact ⟨-1,by simp [abs_of_neg h1]⟩
    · exact ⟨1,by simp [abs_of_pos h1]⟩
  obtain ⟨z,hz⟩ := hsign
  refine ⟨z*(x*(fiveDirs j).2-y*(fiveDirs i).2),z*(y*(fiveDirs i).1-x*(fiveDirs j).1),?_,?_⟩
  all_goals
    unfold fiveCramer
    simp only [Nat.cast_mul,Int.cast_mul,Int.cast_sub,← hx,← hy,hz]
    field_simp

lemma five_cyclic (t : ℝ × ℝ) (i j k : Fin 5) :
    (fiveDet j k : ℝ) * fiveSlope i t + fiveDet k i * fiveSlope j t +
      fiveDet i j * fiveSlope k t = 0 := by
  unfold fiveDet fiveSlope fiveDot
  push_cast
  ring

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux


namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
noncomputable section

lemma five_reduce_scaled (s : ℝ × ℝ) {n : ℕ} (hn : 0 < n) (h : fiveScaled n s) :
    ∃ (u : ℕ) (x y : ℤ), 0 < u ∧ u.gcd (x.gcd y) = 1 ∧
       (u:ℝ)*s.1 = x ∧ (u:ℝ)*s.2 = y := by
  classical
  have hh : ∃ u : ℕ, 0 < u ∧ fiveScaled u s := ⟨n,hn,h⟩
  let u := Nat.find hh
  obtain ⟨hu, x,y,hx,hy⟩ : 0 < u ∧ fiveScaled u s := Nat.find_spec hh
  refine ⟨u,x,y,hu,?_,hx,hy⟩
  let g := u.gcd (x.gcd y)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have hdu : g ∣ u := Nat.gcd_dvd_left _ _
  have hd : (g:ℤ) ∣ (x.gcd y:ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  obtain ⟨v,hv⟩ := hdu
  obtain ⟨a,ha⟩ := hd.trans (Int.gcd_dvd_left x y)
  obtain ⟨b,hb⟩ := hd.trans (Int.gcd_dvd_right x y)
  have hvp : 0 < v := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hv; omega)
  have hv' : fiveScaled v s := by
    rw [hv, Nat.cast_mul,ha,Int.cast_mul,mul_assoc] at hx
    rw [hv, Nat.cast_mul,hb,Int.cast_mul,mul_assoc] at hy
    exact ⟨a,b,mul_left_cancel₀ (by positivity : (g:ℝ) ≠ 0) hx,
      mul_left_cancel₀ (by positivity : (g:ℝ) ≠ 0) hy⟩
  have hle : u ≤ v := Nat.find_min' hh ⟨hvp,hv'⟩
  have h : g ≤ 1 := (Nat.mul_le_mul_right_iff hvp).mp (by rw [← hv,one_mul];exact hle)
  exact le_antisymm h hg

lemma five_divisor_bound {u m : ℕ} {p a : ℤ} (hu : 0 < u) (h : (m:ℝ)*p = (u:ℝ)*a) :
    (u / u.gcd p.natAbs) ∣ m := by
  have he : m*p.natAbs = u*a.natAbs := by
    have h' : (m:ℤ)*p = (u:ℤ)*a := by exact_mod_cast h
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs h'
  have hd : u ∣ m * p.natAbs := by rw [he]; exact dvd_mul_right _ _
  have hd' : u ∣ m * (u.gcd p.natAbs) := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) hd
  have hg := Nat.gcd_pos_of_pos_left p.natAbs hu
  have he' := Nat.div_mul_cancel (Nat.gcd_dvd_left u p.natAbs)
  exact (Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < u.gcd p.natAbs)) (by rw [he']; exact hd')

lemma five_consistency (t : ℝ × ℝ) (i j k : Fin 5)
    {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r)
    {M E : ℝ} (hm' : (m:ℝ) ≤ M) (hn' : (n:ℝ) ≤ M) (hr' : (r:ℝ) ≤ M)
    {a b c : ℤ} (ha : |fiveSlope i t * m - a| ≤ E)
    (hb : |fiveSlope j t * n - b| ≤ E) (hc : |fiveSlope k t * r - c| ≤ E)
    (hsmall : 9*M^2*E < 1) :
    (fiveDet j k:ℝ) * ((a:ℝ)/m) + fiveDet k i * ((b:ℝ)/n) + fiveDet i j * ((c:ℝ)/r) = 0 := by
  let J := fiveDet j k * a * n * r + fiveDet k i * b * m * r + fiveDet i j * c * m * n
  have hp := (Nat.cast_pos.mpr hm).trans_le hm'
  have he := (abs_nonneg _).trans ha
  have aux {x : ℝ} (hx : |x| ≤ E) (l p : Fin 5) {u v : ℕ} (hu : (u:ℝ) ≤ M) (hv : (v:ℝ) ≤ M) :
      |(fiveDet l p:ℝ)*x*u*v| ≤ 3*E*M*M := by
    simp only [abs_mul,Nat.abs_cast]
    have hδ := (five_det_info l p).1
    gcongr
  have hh : (J:ℝ) = 0 := by
    suffices h : |(J:ℝ)| < 1 by
      exact_mod_cast Int.abs_lt_one_iff.mp (show |J| < 1 by exact_mod_cast h)
    have hid : -(J:ℝ) = fiveDet j k*(fiveSlope i t*m - a)*n*r +
        fiveDet k i*(fiveSlope j t*n - b)*m*r + fiveDet i j*(fiveSlope k t*r - c)*m*n := by
      unfold J
      push_cast
      linear_combination - (m:ℝ)*n*r * five_cyclic t i j k
    rw [← abs_neg,hid]
    refine lt_of_le_of_lt (abs_add_le _ _) (lt_of_le_of_lt (add_le_add (abs_add_le _ _) (aux hc i j hm' hn')) ?_)
    linarith only [hsmall,aux ha j k hn' hr',aux hb k i hm' hr']
  unfold J at hh
  push_cast at hh
  field_simp
  linear_combination hh

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
noncomputable section

variable {B R Δ F Z : ℝ} {H : ℕ} {t : ℝ × ℝ}

lemma five_det_abs (i j : Fin 5) : ((fiveDet i j).natAbs:ℝ) = |(fiveDet i j : ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

lemma five_det_pos {i j : Fin 5} (h : i ≠ j) : 0 < (fiveDet i j).natAbs :=
  Int.natAbs_pos.mpr (by exact_mod_cast (five_det_ne h))

set_option maxRecDepth 4096 in
lemma five_affine_plane (h : FiveRange B R Δ F Z H) {v : ℚ} (hr : (v.den:ℝ) ≤ R)
    {i j : Fin 5} (hne : i ≠ j) (hi : fiveAffine F Δ (fiveSlope i t) v)
    (hj : fiveAffine F Δ (fiveSlope j t) v) : fiveApprox F Δ H t := by
  obtain ⟨k,hk,hk',x,hx⟩ := hi
  obtain ⟨l,hl,hl',y,hy⟩ := hj
  obtain ⟨hf,_,_,hh,hR,_⟩ := h.ones
  have hd := h.width
  have hp := v.den_pos
  let a := (x:ℝ)/((v.den:ℝ)*k)
  let b := (y:ℝ)/((v.den:ℝ)*l)
  let n := v.den*k*l
  let u := (fiveDet i j).natAbs*n
  let s := fiveCramer i j a b
  have hu : 0 < u := Nat.mul_pos (five_det_pos hne) (Nat.mul_pos (Nat.mul_pos hp hk) hl)
  have hu' : (u:ℝ) ≤ F^11 * (H:ℝ)^12 := by
    unfold u n
    push_cast
    rw [five_det_abs]
    calc
      _ ≤ 3 * ((2*(H:ℝ))^12 * F^5 * F^5) := by
        have hb := hr.trans h.upper
        have he := (five_det_info i j).1
        gcongr
      _ = (3*2^12:ℝ)*F^10*(H:ℝ)^12 := by ring
      _ ≤ F*F^10*(H:ℝ)^12 := by gcongr; linarith only [h.base]
      _ = _ := by ring
  refine ⟨u,s,hu,hu'.trans (by gcongr <;> norm_num),five_cramer_scaled hne n
    (x:=x*l) (y:=y*k) (by unfold n a; push_cast; field_simp)
    (by unfold n b; push_cast; field_simp),?_⟩
  have ha : fiveSlope i s = a := (five_cramer_spec hne a b).1
  have hb : fiveSlope j s = b := (five_cramer_spec hne a b).2
  have hh' := five_cramer_bound hne (s:=s) (t:=t) (U:=(u:ℝ)) (E:=(u:ℝ)*(2*Δ))
    (by rw [ha]; exact mul_le_mul_of_nonneg_left hx (by positivity))
    (by rw [hb]; exact mul_le_mul_of_nonneg_left hy (by positivity)) (by positivity)
  have he : 6*((u:ℝ)*(2*Δ)) ≤ F^40*(H:ℝ)^14*Δ := by
    calc
      _ = 12*(u:ℝ)*Δ := by ring
      _ ≤ F*(F^11*(H:ℝ)^12)*Δ := by gcongr; linarith only [h.base]
      _ = F^12*(H:ℝ)^12*Δ := by ring
      _ ≤ _ := by gcongr <;> norm_num
  exact ⟨hh'.1.trans he, hh'.2.trans he⟩

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
noncomputable section

variable {B R Δ F Z : ℝ} {H : ℕ}

/- Apply the four-direction product divisibility in
   Conjectures.QuadraticPrimes.FiLemmaGDeterminantAndLp to the reduced
   common denominator. We sort the original unreduced denominators. -/
lemma five_scale_cube {s : ℝ × ℝ} {u : ℕ} {x y : ℤ} {σ : Fin 4 → Fin 5}
    (hu : 0 < u) (hc : u.gcd (x.gcd y) = 1) (hx : (u:ℝ)*s.1 = x)
    (hy : (u:ℝ)*s.2 = y) (hσ : Function.Injective σ)
    (m : Fin 4 → ℕ) (p : Fin 4 → ℤ) (hm : ∀ i, 0 < m i) (hsort : Antitone m)
    (he : ∀ i, fiveSlope (σ i) s = (p i:ℝ)/m i) :
    u^3 ≤ (6*m 1)^3 * m 0 := by
  let v := ![x,y,x+y,x+2*y,x+3*y]
  have hv (i : Fin 5) : (v i:ℝ) = (u:ℝ)*fiveSlope i s := by
    fin_cases i <;> norm_num [fiveSlope,fiveDot,fiveDirs,v] <;>
      simp only [← hx, ← hy] <;> ring
  have hd (i) : u / Nat.gcd u (v (σ i)).natAbs ∣ m i := by
    apply five_divisor_bound (a:=p i) hu
    rw [hv,he i]
    have hi := hm i
    field_simp
  have hv' := (Conjectures.QuadraticPrimes.FiLemmaGDeterminantAndLp.2.2.2.1
    u x y σ hu hc hσ).1
  have hdiv : (u / Nat.gcd u 6)^3 ∣ ∏ i, m i :=
    hv'.trans (prod_dvd_prod_of_dvd _ _ fun i _ => hd i)
  have hb : u^3 ≤ 6^3 * ∏ i, m i := by
    calc
      _ = ((u / Nat.gcd u 6) * Nat.gcd u 6)^3 := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
      _ = Nat.gcd u 6 ^ 3 * (u / Nat.gcd u 6)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.gcd_le_right _ (by decide)) 3)
        (Nat.le_of_dvd (prod_pos fun i _ => hm i) hdiv)
  rw [Fin.prod_univ_four] at hb
  calc
    _ ≤ _ := hb
    _ ≤ 6^3 * (m 0 * m 1 * m 1 * m 1) := by gcongr <;> exact hsort (by decide)
    _ = _ := by ring

set_option maxRecDepth 4096 in
lemma five_scale_bound (h : FiveRange B R Δ F Z H) {u : ℕ} {m : Fin 4 → ℕ}
    (hc : u^3 ≤ (6*m 1)^3*m 0) (hm : ∀ i, (m i:ℝ) ≤ fiveUpper F H) :
    (u:ℝ) ≤ F^9*(H:ℝ)^4*m 1 ∧ (u:ℝ) ≤ F^30*(H:ℝ)^15 := by
  obtain ⟨hf,_,_,hh,_⟩ := h.ones
  have hp : (u:ℝ) ≤ F^9*(H:ℝ)^4*m 1 := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    calc
      _ ≤ (6*(m 1:ℝ))^3*m 0 := by exact_mod_cast hc
      _ ≤ (6*(m 1:ℝ))^3*(F^21*(H:ℝ)^11) :=
        mul_le_mul_of_nonneg_left (hm 0) (by positivity)
      _ = 216*F^21*(H:ℝ)^11*(m 1:ℝ)^3 := by ring
      _ ≤ F^6*F^21*(H:ℝ)^12*(m 1:ℝ)^3 := by
        have ha : 216 ≤ F^6 := (show 216 ≤ F by linarith only [h.base]).trans
          (le_self_pow₀ hf (by decide))
        gcongr; norm_num
      _ = _ := by ring
  refine ⟨hp,hp.trans ?_⟩
  calc
    _ ≤ F^9*(H:ℝ)^4*(F^21*(H:ℝ)^11) := mul_le_mul_of_nonneg_left (hm 1) (by positivity)
    _ = _ := by ring

set_option maxRecDepth 4096 in
lemma five_consistency_small (h : FiveRange B R Δ F Z H) :
    9*(fiveUpper F H)^2*fiveError F Δ H < 1 := by
  obtain ⟨hf,_,_,hh,_⟩ := h.ones
  have hd := h.width
  calc
    _ = 9*F^71*(H:ℝ)^32*Δ := by unfold fiveUpper fiveError; ring
    _ ≤ F^29*F^71*(H:ℝ)^32*Δ := by
      gcongr
      exact (show 9 ≤ F by linarith only [h.base]).trans (le_self_pow₀ hf (by decide))
    _ = F^100*(H:ℝ)^32*Δ := by ring
    _ < _ := h.thin

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
noncomputable section

variable {B R Δ F Z : ℝ} {H : ℕ} {t : ℝ × ℝ}

set_option maxRecDepth 4096 in
lemma five_sorted_plane (h : FiveRange B R Δ F Z H) (σ : Fin 4 → Fin 5)
    (hσ : Function.Injective σ) (m : Fin 4 → ℕ) (p : Fin 4 → ℤ) (hord : Antitone m)
    (hm : ∀ i, 0 < m i) (hm' : ∀ i, (m i:ℝ) ≤ fiveUpper F H)
    (he : ∀ i, |fiveSlope (σ i) t*m i - p i| ≤ fiveError F Δ H) : fiveApprox F Δ H t := by
  have hn : σ 0 ≠ σ 1 := hσ.ne (by decide)
  let z := fun i => (p i:ℝ)/m i
  let s := fiveCramer (σ 0) (σ 1) (z 0) (z 1)
  have hs (i) : fiveSlope (σ i) s = z i := by
    obtain ⟨ha,hb⟩ := five_cramer_spec hn (z 0) (z 1)
    have h1 := five_cyclic s (σ 0) (σ 1) (σ i)
    have h2 := five_consistency t (σ 0) (σ 1) (σ i) (hm 0) (hm 1) (hm i)
      (hm' 0) (hm' 1) (hm' i) (he 0) (he 1) (he i) (five_consistency_small h)
    change fiveSlope (σ 0) s = z 0 at ha
    change fiveSlope (σ 1) s = z 1 at hb
    rw [ha,hb] at h1
    apply mul_left_cancel₀ (five_det_ne hn)
    exact add_left_cancel (h1.trans h2.symm)
  have h0 := hm 0
  have h1 := hm 1
  have hscaled : fiveScaled ((fiveDet (σ 0) (σ 1)).natAbs * (m 0 * m 1)) s :=
    five_cramer_scaled hn _ (x:=p 0*m 1) (y:=p 1*m 0)
      (by unfold z; push_cast; field_simp) (by unfold z; push_cast; field_simp)
  obtain ⟨u,x,y,hu,hc,hx,hy⟩ := five_reduce_scaled s
    (Nat.mul_pos (five_det_pos hn) (Nat.mul_pos h0 h1)) hscaled
  obtain ⟨hsmall,hbound⟩ := five_scale_bound h (five_scale_cube hu hc hx hy hσ m p hm hord hs) hm'
  obtain ⟨hf,_,_,hh,_⟩ := h.ones
  have hd := h.width
  let E := F^9*(H:ℝ)^4*fiveError F Δ H
  have herr (i : Fin 4) (hi : i ≤ 1) : (u:ℝ)*|fiveSlope (σ i) t - fiveSlope (σ i) s| ≤ E := by
    have hpos := hm i
    rw [hs]
    calc
      _ ≤ F^9*(H:ℝ)^4*(m i:ℝ)*|fiveSlope (σ i) t - z i| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact hsmall.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hord hi)) (by positivity))
      _ = F^9*(H:ℝ)^4*|fiveSlope (σ i) t*m i-p i| := by
        rw [mul_assoc, ← abs_of_pos (Nat.cast_pos.mpr hpos : (0:ℝ)< m i),← abs_mul, Nat.abs_cast]
        congr 2
        unfold z
        field_simp
      _ ≤ E := mul_le_mul_of_nonneg_left (he i) (by positivity)
  obtain ⟨he1,he2⟩ := five_cramer_bound hn (herr 0 (by decide)) (herr 1 (by decide)) (by positivity)
  have hE : 6*E ≤ F^40*(H:ℝ)^14*Δ := by
    calc
      _ = 6*F^38*(H:ℝ)^14*Δ := by unfold E fiveError; ring
      _ ≤ F^2*F^38*(H:ℝ)^14*Δ := by
        gcongr
        exact (show 6 ≤ F by linarith only [h.base]).trans (le_self_pow₀ hf (by decide))
      _ = _ := by ring
  exact ⟨u,s,hu,hbound,⟨x,y,hx,hy⟩,he1.trans hE,he2.trans hE⟩

lemma five_strong_plane (h : FiveRange B R Δ F Z H) (σ : Fin 4 → Fin 5)
    (hσ : Function.Injective σ) (hg : ∀ i, fiveStrong F Δ (fiveSlope (σ i) t) H) :
    fiveApprox F Δ H t := by
  choose m hm hm' ha using hg
  choose p he using ha
  let e := Tuple.sortDesc m
  exact five_sorted_plane h (σ ∘ e) (hσ.comp e.injective) (m ∘ e) (p ∘ e)
    (Tuple.antitone_sortDesc m) (fun i => hm (e i)) (fun i => hm' (e i)) (fun i => he (e i))

/- Either two directions are affine or four directions are strong. -/
lemma five_plane (h : FiveRange B R Δ F Z H) {v : ℚ} (hr : (v.den:ℝ) ≤ R)
    (hg : ∀ i, fiveAffine F Δ (fiveSlope i t) v ∨ fiveStrong F Δ (fiveSlope i t) H) :
    fiveApprox F Δ H t := by
  by_cases ha : ∃ i, fiveAffine F Δ (fiveSlope i t) v
  · obtain ⟨i,hi⟩ := ha
    by_cases hb : ∃ j, j ≠ i ∧ fiveAffine F Δ (fiveSlope j t) v
    · obtain ⟨j,hj,hj'⟩ := hb
      exact five_affine_plane h hr hj hj' hi
    apply five_strong_plane h i.succAbove Fin.succAbove_right_injective
    exact fun j => (hg _).resolve_left (fun he => hb ⟨_,i.succAbove_ne j,he⟩)
  · apply five_strong_plane h Fin.castSucc (Fin.castSucc_injective 4)
    exact fun j => (hg _).resolve_left (fun he => ha ⟨_,he⟩)

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset Conjectures.Goldbach.Ogp12FiWeighted_aux
noncomputable section

variable {B R Δ F Z : ℝ} {H : ℕ} {s t : ℝ × ℝ}

set_option maxRecDepth 4096 in
lemma FiveRange.lock_cond (h : FiveRange B R Δ F Z H) :
    (F^30*(H:ℝ)^15*Δ + 2*B*(F^40*(H:ℝ)^14*Δ))*R < 1 := by
  obtain ⟨hf,_,_,hh,hr,hb⟩ := h.ones
  have hd := h.width
  calc
    _ ≤ (F^41*(H:ℝ)^20*Δ + 2*(F*H^6)*(F^40*(H:ℝ)^14*Δ))*(2*(H:ℝ))^12 := by
      have hl := h.box
      have hr' := h.upper
      gcongr <;> norm_num
    _ = 12288*F^41*(H:ℝ)^32*Δ := by ring
    _ ≤ F^59*F^41*(H:ℝ)^32*Δ := by
      gcongr
      exact (show 12288 ≤ F by linarith only [h.base]).trans (le_self_pow₀ hf (by decide))
    _ = F^100*(H:ℝ)^32*Δ := by ring
    _ < _ := h.thin

set_option maxRecDepth 4096 in
lemma five_label_bound (h : FiveRange B R Δ F Z H) {w : ℤ × ℤ} {a : ℚ}
    (ht : |t.1| ≤ 1 ∧ |t.2| ≤ 1) (hw : |(w.1:ℝ)| ≤ B ∧ |(w.2:ℝ)| ≤ B)
    (he : |(a:ℝ) - fiveDot w t| ≤ Δ) : |(a:ℝ)| ≤ R^2 := by
  obtain ⟨hf,hf',hh',hh,hr,hb⟩ := h.ones
  have hd : Δ ≤ 1 := by
    refine le_trans ?_ h.thin.le
    exact le_mul_of_one_le_left h.width (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hf) (one_le_pow₀ hh))
  have hbr : B ≤ R := by
    refine h.box.trans (le_trans ?_ h.radius)
    calc
      _ ≤ (H:ℝ)*H^6 := by gcongr
      _ = (H:ℝ)^7 := by ring
      _ ≤ (H:ℝ)^12 := pow_le_pow_right₀ hh (by decide)
  have ht' : |fiveDot w t| ≤ B*1 + B*1 := by
    unfold fiveDot
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul hw.1 ht.1 (abs_nonneg _) (by positivity))
      (mul_le_mul hw.2 ht.2 (abs_nonneg _) (by positivity))
  calc
    _ ≤ |(a:ℝ)-fiveDot w t| + |fiveDot w t| := by linarith only [abs_sub_abs_le_abs_sub (a:ℝ) (fiveDot w t)]
    _ ≤ Δ + (B*1+B*1) := add_le_add he ht'
    _ ≤ 3*R := by linarith
    _ ≤ R^2 := by rw [sq]; gcongr; linarith only [h.base,hf',hh']

lemma five_dilation (h : FiveRange B R Δ F Z H) {u : ℕ}
    (hu : (u:ℝ) ≤ F^30*(H:ℝ)^15) : (u:ℝ) ≤ R^1000 := by
  obtain ⟨hf,hf',hh',hh,hr,_⟩ := h.ones
  have hfr := hf'.trans hh'
  refine hu.trans ?_
  calc
    _ ≤ R^30*R^15 := by gcongr
    _ = R^45 := by ring
    _ ≤ _ := pow_le_pow_right₀ hr (by decide)

/- The rational separation estimate holds for every point of the original set. -/
lemma five_lock_one (h : FiveRange B R Δ F Z H) {u : ℕ}
    (hu : 0 < u) (hu' : (u:ℝ) ≤ F^30*(H:ℝ)^15) (hs : fiveScaled u s)
    (hx : (u:ℝ)*|t.1-s.1| ≤ F^40*(H:ℝ)^14*Δ)
    (hy : (u:ℝ)*|t.2-s.2| ≤ F^40*(H:ℝ)^14*Δ)
    {w : ℤ × ℤ} {a : ℚ} (hw : |(w.1:ℝ)| ≤ B ∧ |(w.2:ℝ)| ≤ B)
    (ha : (a.den:ℝ) ≤ R) (he : |(a:ℝ)-fiveDot w t| ≤ Δ) :
    fiveDot w s = a ∧ a.den ∣ u := by
  obtain ⟨x,y,hx',hy'⟩ := hs
  have hf := h.ones.1
  have hb := h.ones.2.2.2.2.2
  have hd := h.width
  let J := w.1*x+w.2*y
  have hj : (J:ℝ) = (u:ℝ)*fiveDot w s := by
    unfold J fiveDot
    push_cast
    rw [← hx', ← hy']
    ring
  have heq : (u:ℝ)*a = (J:ℝ) := by
    apply rational_lock
    refine lt_of_le_of_lt (mul_le_mul ?_ ha (by positivity) (by positivity)) h.lock_cond
    rw [hj, show (u:ℝ)*a-u*fiveDot w s = u*((a:ℝ)-fiveDot w t) +
        (w.1*(u*(t.1-s.1)) + w.2*(u*(t.2-s.2))) by unfold fiveDot; ring]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ ((abs_add_le _ _).trans ?_)
    · rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul hu' he (abs_nonneg _) (by positivity)
    · simp only [abs_mul,Nat.abs_cast]
      rw [two_mul,add_mul]
      exact add_le_add (mul_le_mul hw.1 hx (by positivity) (by positivity))
        (mul_le_mul hw.2 hy (by positivity) (by positivity))
  exact ⟨mul_left_cancel₀ (by positivity : (u:ℝ) ≠ 0) (hj.symm.trans heq.symm),
    rat_denominator hu heq⟩

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
