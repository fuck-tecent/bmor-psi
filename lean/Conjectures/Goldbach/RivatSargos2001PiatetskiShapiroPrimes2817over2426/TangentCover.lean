import Conjectures.Cuts.Task31e1f893f221331ee19710f3

/-! Count points near a convex graph after classifying the derivative relative
to a reduced rational slope. -/

namespace RivatSargos2001
open Finset
noncomputable section
open scoped Classical

theorem velocity_diameter_card {ι : Type*} (s : Finset ι) (u : ι → ℝ) {W d : ℝ}
    (hW : 0 ≤ W) (hd : 0 < d)
    (hw : ∀ x ∈ s, ∀ y ∈ s, |u x-u y| ≤ W)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d ≤ |u x-u y|) :
    (s.card:ℝ) ≤ 1+2*W/d := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
  · simp only [card_empty,Nat.cast_zero]; positivity
  exact PSScratch.HBSpacing.card_le_of_separated s u hW hd (fun x hx => hw x hx y hy) hs

private theorem int_gap {q x y : ℤ} (hq : 0 < q) (hxy : x ≠ y) (hd : q ∣ x-y) :
    (q:ℝ) ≤ |(x:ℝ)-y| := by
  have hh := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hxy)
  have hi : (q:ℤ) ≤ |x-y| := by
    rw [← Int.natCast_natAbs, ← abs_of_pos hq, ← Int.natCast_natAbs]
    exact_mod_cast hh
  exact_mod_cast hi

/-- In one coefficient band, the line labels are integers. Two different
abscissae with the same label are separated by a multiple of the denominator. -/
theorem rational_graph_band_count (S : Finset ℤ) (nearest : ℤ → ℤ)
    (q p : ℤ) (hq : 0 < q) (hpq : IsCoprime q p) (F : ℤ → ℝ)
    {δ W V Z : ℝ} (hδ : 0 ≤ δ) (hW : 0 ≤ W) (hV : 0 ≤ V) (hZ : 0 ≤ Z)
    (hclose : ∀ x ∈ S, |F x-nearest x| ≤ δ)
    (hwidth : ∀ x ∈ S, ∀ y ∈ S, |(x:ℝ)-y| ≤ W)
    (hu : ∀ x ∈ S, ∀ y ∈ S,
      |(F x-F y)-(p:ℝ)/q*((x:ℝ)-y)| ≤ V*|(x:ℝ)-y|)
    (hz : ∀ x ∈ S, ∀ y ∈ S, q*nearest x-p*x = q*nearest y-p*y → |(x:ℝ)-y| ≤ Z) :
    (S.card:ℝ) ≤ (1+2*((q:ℝ)*(V*W+2*δ)))*(1+2*Z/q) := by
  let label := fun x => q*nearest x-p*x
  let T := S.image label
  let B := fun r => S.filter (fun x => label x = r)
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hlin (x y : ℤ) :
      ((label x:ℤ):ℝ)-(label y:ℝ) =
        (q:ℝ)*(((nearest x:ℝ)-F x) + ((F x-F y) - (p:ℝ)/q*((x:ℝ)-y)) + (F y-nearest y)) := by
    dsimp [label]; push_cast; field_simp; ring
  have ht : (T.card:ℝ) ≤ 1+2*((q:ℝ)*(V*W+2*δ)) := by
    apply le_trans (velocity_diameter_card T (fun r : ℤ => (r:ℝ)) (d := 1) (W := (q:ℝ)*(V*W+2*δ))
      (by positivity) zero_lt_one ?_ ?_) (by simp)
    · intro r hr s hs
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
      rw [hlin,abs_mul,abs_of_pos hqr]
      apply mul_le_mul_of_nonneg_left _ hqr.le
      have h1 : |(nearest x:ℝ)-F x| ≤ δ := by rw [abs_sub_comm]; exact hclose _ hx
      have h2 := (hu x hx y hy).trans (mul_le_mul_of_nonneg_left (hwidth x hx y hy) hV)
      exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add h1 h2)) (hclose y hy))).trans_eq (by ring)
    · intro x _ y _ hxy
      exact_mod_cast int_gap (q := 1) (by decide) hxy (one_dvd _)
  have hB (r : ℤ) : ((B r).card:ℝ) ≤ 1+2*Z/q := by
    apply velocity_diameter_card (B r) (fun x : ℤ => (x:ℝ)) hZ hqr
    · intro x hx y hy
      obtain ⟨hx,hrx⟩ := mem_filter.mp hx
      obtain ⟨hy,hry⟩ := mem_filter.mp hy
      exact hz x hx y hy (hrx.trans hry.symm)
    · intro x hx y hy hxy
      have hlabel : label x = label y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      apply int_gap hq hxy
      apply hpq.dvd_of_dvd_mul_left
      refine ⟨nearest x-nearest y,?_⟩
      dsimp [label] at hlabel
      linarith only [hlabel]
  have hsum : S.card = ∑ r ∈ T, (B r).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem label hx)
  rw [hsum,Nat.cast_sum]
  calc
    _ ≤ ∑ _r ∈ T, (1+2*Z/(q:ℝ)) := sum_le_sum fun r _ => hB r
    _ = (T.card:ℝ)*(1+2*Z/q) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)

/-- If the residual secants have absolute slope at least v, a fixed line label
contains points only within a horizontal interval of length 2δ/v. -/
theorem rational_graph_moving_count (S : Finset ℤ) (nearest : ℤ → ℤ)
    (q p : ℤ) (hq : 0 < q) (hpq : IsCoprime q p) (F : ℤ → ℝ)
    {δ W v : ℝ} (hδ : 0 ≤ δ) (hW : 0 ≤ W) (hv : 0 < v)
    (hclose : ∀ x ∈ S, |F x-nearest x| ≤ δ)
    (hwidth : ∀ x ∈ S, ∀ y ∈ S, |(x:ℝ)-y| ≤ W)
    (hsec : ∀ x ∈ S, ∀ y ∈ S, let u := |(F x-F y)-(p:ℝ)/q*((x:ℝ)-y)|
      v*|(x:ℝ)-y| ≤ u ∧ u ≤ (2*v)*|(x:ℝ)-y|) :
    (S.card:ℝ) ≤ (1+2*((q:ℝ)*(2*v*W+2*δ)))*(1+2*(2*δ/v)/q) := by
  apply rational_graph_band_count S nearest q p hq hpq F hδ hW (by positivity)
    (by positivity) hclose hwidth (fun x hx y hy => (hsec x hx y hy).2)
  intro x hx y hy he
  have hr : (p:ℝ)/q*((x:ℝ)-y) = (nearest x:ℝ)-nearest y := by
    have hg : (q:ℝ)*(nearest x:ℝ)-p*x = (q:ℝ)*(nearest y:ℝ)-p*y := by exact_mod_cast he
    field_simp [show (q:ℝ) ≠ 0 by exact_mod_cast hq.ne']
    linarith only [hg]
  have hh := (hsec x hx y hy).1
  rw [hr,show F x-F y-((nearest x:ℝ)-nearest y) =
    (F x-nearest x) + ((nearest y:ℝ)-F y) by ring] at hh
  rw [le_div_iff₀ hv]
  have hy' : |(nearest y:ℝ)-F y| ≤ δ := by rw [abs_sub_comm]; exact hclose y hy
  linarith only [hh,abs_add_le (F x-nearest x) ((nearest y:ℝ)-F y),hclose x hx,hy']

/-- On an interval where the first derivative is monotone, every secant slope
lies between the derivatives at its endpoints. -/
private theorem secant_between {F D : ℝ → ℝ} (hf : ∀ t, HasDerivAt F (D t) t)
    (hd : Monotone D) {x y : ℝ} (hxy : x < y) :
    (F y-F x)/(y-x) ∈ Set.Icc (D x) (D y) := by
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope F hxy
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
  rw [(hf z).deriv] at he
  rw [← he]
  exact ⟨hd hz.1.le,hd hz.2.le⟩

private theorem derivative_grows {D E : ℝ → ℝ} {μ : ℝ} (hd : ∀ t, HasDerivAt D (E t) t)
    (hm : ∀ t, μ ≤ E t) {x y : ℝ} (hxy : x < y) :
    μ*(y-x) ≤ D y-D x := by
  obtain ⟨z,_,he⟩ := exists_deriv_eq_slope D hxy
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  rw [(hd z).deriv] at he
  exact (le_div_iff₀ (sub_pos.mpr hxy)).mp (he ▸ hm z)

/-- A genuine moving derivative band, using just the curvature lower bound
and the rational slope. Reflection of the horizontal variable gives the opposite band. -/
theorem convex_graph_rational_velocity (S : Finset ℤ) (nearest : ℤ → ℤ)
    (q p : ℤ) (hq : 0 < q) (hpq : IsCoprime q p) (F D E : ℝ → ℝ)
    {δ μ v : ℝ} (hδ : 0 ≤ δ) (hμ : 0 < μ) (hv : 0 < v)
    (hf : ∀ x, HasDerivAt F (D x) x) (hd : ∀ x, HasDerivAt D (E x) x) (he : ∀ x, μ ≤ E x)
    (hclose : ∀ x ∈ S, |F x-nearest x| ≤ δ)
    (hband : ∀ x ∈ S, D x-(p:ℝ)/q ∈ Set.Icc v (2*v)) :
    (S.card:ℝ) ≤ (1+2*((q:ℝ)*(2*v*(v/μ)+2*δ)))*(1+2*(2*δ/v)/q) := by
  have hmono := (strictMono_of_deriv_pos (f := D) (fun x => by rw [(hd x).deriv]; exact hμ.trans_le (he x))).monotone
  have hmove (x y : ℤ) (hx : x ∈ S) (hy : y ∈ S) (hlt : x < y) :
      (y:ℝ)-x ≤ v/μ ∧
      v*((y:ℝ)-x) ≤ (F y-F x)-(p:ℝ)/q*((y:ℝ)-x) ∧
      (F y-F x)-(p:ℝ)/q*((y:ℝ)-x) ≤ (2*v)*((y:ℝ)-x) := by
    have hlt' : (x:ℝ) < y := by exact_mod_cast hlt
    have hpos := sub_pos.mpr hlt'
    obtain ⟨h1,h2⟩ := secant_between hf hmono hlt'
    have hlo := (le_div_iff₀ hpos).mp h1
    have hup := (div_le_iff₀ hpos).mp h2
    have hx' := (hband x hx).1
    have hy' := (hband y hy).2
    refine ⟨(le_div_iff₀ hμ).mpr ?_,?_,?_⟩
    · linarith only [derivative_grows hd he hlt',hx',hy']
    · linarith only [hlo,mul_le_mul_of_nonneg_right hx' hpos.le]
    · linarith only [hup,mul_le_mul_of_nonneg_right hy' hpos.le]
  have hboth (x y : ℤ) (hx : x ∈ S) (hy : y ∈ S) :
      |(x:ℝ)-y| ≤ v/μ ∧
      v*|(x:ℝ)-y| ≤ |F x-F y-(p:ℝ)/q*((x:ℝ)-y)| ∧
      |F x-F y-(p:ℝ)/q*((x:ℝ)-y)| ≤ (2*v)*|(x:ℝ)-y| := by
    wlog hle : y ≤ x generalizing x y
    · have hh := this y x hy hx (by omega)
      rw [abs_sub_comm (x:ℝ) y,show F x-F y-(p:ℝ)/q*((x:ℝ)-y) =
        -(F y-F x-(p:ℝ)/q*((y:ℝ)-x)) by ring,abs_neg]
      exact hh
    rcases hle.eq_or_lt with rfl | hlt
    · simp [div_nonneg hv.le hμ.le]
    obtain ⟨hw,hlo,hhi⟩ := hmove y x hy hx hlt
    have hpos : 0 ≤ (x:ℝ)-y := sub_nonneg.mpr (by exact_mod_cast hlt.le)
    rw [abs_of_nonneg hpos,abs_of_nonneg ((mul_nonneg hv.le hpos).trans hlo)]
    exact ⟨hw,hlo,hhi⟩
  exact rational_graph_moving_count S nearest q p hq hpq (fun x => F x) hδ
    (div_nonneg hv.le hμ.le) hv hclose (fun x hx y hy => (hboth x y hx hy).1)
    (fun x hx y hy => (hboth x y hx hy).2)

/-- Without a lower bound on the residual velocity, the curvature still limits
the width of the band and hence bounds each rational-line population. -/
theorem convex_graph_rational_central (S : Finset ℤ) (nearest : ℤ → ℤ)
    (q p : ℤ) (hq : 0 < q) (hpq : IsCoprime q p) (F D E : ℝ → ℝ)
    {δ μ v : ℝ} (hδ : 0 ≤ δ) (hμ : 0 < μ) (hv : 0 ≤ v)
    (hf : ∀ x, HasDerivAt F (D x) x) (hd : ∀ x, HasDerivAt D (E x) x) (he : ∀ x, μ ≤ E x)
    (hclose : ∀ x ∈ S, |F x-nearest x| ≤ δ)
    (hband : ∀ x ∈ S, |D x-(p:ℝ)/q| ≤ v) :
    (S.card:ℝ) ≤ (1+2*((q:ℝ)*(v*(2*v/μ)+2*δ)))*(1+2*(2*v/μ)/q) := by
  have hmono := (strictMono_of_deriv_pos (f := D)
    (fun x => by rw [(hd x).deriv]; exact hμ.trans_le (he x))).monotone
  have hb (x y : ℤ) (hx : x ∈ S) (hy : y ∈ S) :
      |(x:ℝ)-y| ≤ 2*v/μ ∧ |F x-F y-(p:ℝ)/q*((x:ℝ)-y)| ≤ v*|(x:ℝ)-y| := by
    wlog hle : y ≤ x generalizing x y
    · have h := this y x hy hx (by omega)
      rw [abs_sub_comm (x:ℝ) y,show F x-F y-(p:ℝ)/q*((x:ℝ)-y) =
        -(F y-F x-(p:ℝ)/q*((y:ℝ)-x)) by ring,abs_neg]
      exact h
    rcases hle.eq_or_lt with rfl | hlt
    · simp [show 0 ≤ 2*v/μ by positivity]
    have hlt' : (y:ℝ) < x := by exact_mod_cast hlt
    have hpos := sub_pos.mpr hlt'
    have hy' := (abs_le.mp (hband y hy)).1
    have hx' := (abs_le.mp (hband x hx)).2
    obtain ⟨h1,h2⟩ := secant_between hf hmono hlt'
    rw [abs_of_pos hpos,le_div_iff₀ hμ,abs_le]
    constructor
    · linarith only [derivative_grows hd he hlt',hy',hx']
    · constructor
      · linarith only [(le_div_iff₀ hpos).mp h1,mul_le_mul_of_nonneg_right hy' hpos.le]
      · linarith only [(div_le_iff₀ hpos).mp h2,mul_le_mul_of_nonneg_right hx' hpos.le]
  exact rational_graph_band_count S nearest q p hq hpq (fun x => F x) hδ (by positivity)
    hv (by positivity) hclose (fun x hx y hy => (hb x y hx hy).1)
    (fun x hx y hy => (hb x y hx hy).2) (fun x hx y hy _ => (hb x y hx hy).1)

/-- A second nearby integer sample determines a rational chord slope. Under a
curvature upper bound, the tangent at the first sample lies in the corresponding
rational slope band. -/
theorem rational_chord_tangent (F D E : ℝ → ℝ) {x y : ℤ} (hxy : x < y)
    (a b : ℤ) {δ μ W : ℝ} (hμ : 0 ≤ μ)
    (hf : ∀ t, HasDerivAt F (D t) t) (hd : ∀ t, HasDerivAt D (E t) t)
    (he : ∀ t, |E t| ≤ μ) (hx : |F x-a| ≤ δ) (hy : |F y-b| ≤ δ)
    (hW : (y:ℝ)-x ≤ W) :
    |D x-((b:ℝ)-a)/((y:ℝ)-x)| ≤ μ*W+2*δ/((y:ℝ)-x) := by
  have hlt : (x:ℝ) < y := by exact_mod_cast hxy
  have hpos := sub_pos.mpr hlt
  obtain ⟨c,hc,hs⟩ := exists_deriv_eq_slope F hlt
    (fun z _ => (hf z).continuousAt.continuousWithinAt)
    (fun z _ => (hf z).differentiableAt.differentiableWithinAt)
  rw [(hf c).deriv] at hs
  have hD : |D x-D c| ≤ μ*W := by
    have hL := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z (_ : z ∈ Set.univ) => (hd z).hasDerivWithinAt)
      (fun z _ => (show ‖E z‖ ≤ μ from he z)) convex_univ
      (Set.mem_univ c) (Set.mem_univ (x:ℝ))
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hc.1.le)] at hL
    exact hL.trans (mul_le_mul_of_nonneg_left (by linarith only [hW,hc.2.le]) hμ)
  have hsec : |D c-((b:ℝ)-a)/((y:ℝ)-x)| ≤ 2*δ/((y:ℝ)-x) := by
    rw [hs,← sub_div,abs_div,abs_of_pos hpos]
    apply div_le_div_of_nonneg_right _ hpos.le
    rw [show F y-F x-((b:ℝ)-a) = (F y-b) + ((a:ℝ)-F x) by ring]
    have hx' : |(a:ℝ)-F x| ≤ δ := by rw [abs_sub_comm]; exact hx
    linarith only [abs_add_le (F y-b) ((a:ℝ)-F x),hx',hy]
  exact (abs_sub_le _ (D c) _).trans (add_le_add hD hsec)

/-- At the critical sizes a moving dyadic band costs only the stationary
horizontal length divided by the rational denominator, plus a constant.
B represents sqrt(δ/μ). -/
theorem moving_band_cost {q δ μ v D B A : ℝ}
    (hq : 0 < q) (hδ : 0 ≤ δ) (hμ : 0 < μ) (hv : 0 < v)
    (hB : 0 ≤ B) (hA : 1 ≤ A) (hb : μ*B^2 = δ)
    (hlo : μ*B ≤ v) (hhi : v ≤ μ*D+2*δ/q)
    (hqD : q*μ*D^2 ≤ A) (hδD : δ*D ≤ A) (hqδ : q*δ ≤ A) (hδB : δ*B ≤ 1) :
    (1+2*(q*(2*v*(v/μ)+2*δ)))*(1+2*(2*δ/v)/q) ≤ 100*A*(1+B/q) := by
  have hA0 : 0 ≤ A := by linarith
  have hBq : 0 ≤ B/q := div_nonneg hB hq.le
  have hAB : B/q ≤ A*(B/q) := le_mul_of_one_le_left hBq hA
  have hs : δ^2/(q*μ) ≤ B/q := by
    calc
      _ = (δ*B)*(B/q) := by rw [← hb]; field_simp
      _ ≤ _ := mul_le_of_le_one_left hBq hδB
  have hδv : δ/v ≤ B := (div_le_iff₀ hv).mpr (by
    linarith only [mul_le_mul_of_nonneg_right hlo hB,hb])
  have hp : δ/(q*v) ≤ B/q := by
    rw [show δ/(q*v)=(δ/v)/q by ring]
    exact div_le_div_of_nonneg_right hδv hq.le
  have hqv : q*v^2/μ ≤ 5*A+4*(B/q) := by
    calc
      _ ≤ q*(μ*D+2*δ/q)^2/μ := by gcongr
      _ = q*μ*D^2+4*(δ*D)+4*(δ^2/(q*μ)) := by field_simp; ring
      _ ≤ _ := by linarith only [hqD,hδD,hs]
  have hmix : δ*v/μ ≤ A+2*(B/q) := by
    calc
      _ ≤ δ*(μ*D+2*δ/q)/μ := by gcongr
      _ = δ*D+2*(δ^2/(q*μ)) := by field_simp
      _ ≤ _ := by linarith only [hδD,hs]
  have hsq : δ^2/v ≤ A*(B/q) := by
    calc
      _ = (q*δ)*(δ/(q*v)) := by field_simp
      _ ≤ A*(B/q) := mul_le_mul hqδ hp (by positivity) hA0
  rw [show (1+2*(q*(2*v*(v/μ)+2*δ)))*(1+2*(2*δ/v)/q) =
    1+4*(q*v^2/μ)+4*(q*δ)+4*(δ/(q*v))+16*(δ*v/μ)+16*(δ^2/v) by field_simp; ring]
  linarith only [hqv,hqδ,hp,hmix,hsq,hAB,hA,mul_nonneg hA0 hBq]

/-- Farey spacing with no restriction on the numerator. It applies also on
derivative windows centred far from zero. -/
theorem rational_band_card (A : Finset ℚ) {P y W : ℝ} (hP : 0 < P) (hW : 0 ≤ W)
    (hden : ∀ r ∈ A, (r.den:ℝ) ≤ P) (hr : ∀ r ∈ A, |(r:ℝ)-y| ≤ W) :
    (A.card:ℝ) ≤ 1+2*W*P^2 := by
  have hh := PSScratch.HBSpacing.card_le_of_separated A (fun r : ℚ => (r:ℝ))
    (y := y) (V := W) (d := 1/P^2) hW (by positivity) hr
  have hs (r : ℚ) (hr' : r ∈ A) (s : ℚ) (hs' : s ∈ A) (hne : r ≠ s) :
      1/P^2 ≤ |(r:ℝ)-s| := by
    let n : ℤ := r.num*(s.den:ℤ)-s.num*(r.den:ℤ)
    have h₁ : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
    have h₂ : 0 < (s.den:ℝ) := by exact_mod_cast s.pos
    have hdet : (r:ℝ)-s = (n:ℝ)/((r.den:ℝ)*s.den) := by
      rw [Rat.cast_def r,Rat.cast_def s]
      dsimp [n]; push_cast; field_simp
    have hn : n ≠ 0 := by
      intro h
      rw [h,Int.cast_zero,zero_div,sub_eq_zero] at hdet
      exact hne (by exact_mod_cast hdet)
    have hwidth : (r.den:ℝ)*s.den ≤ P^2 := by
      rw [sq]; exact mul_le_mul (hden r hr') (hden s hs') h₂.le hP.le
    have habs : (1:ℝ) ≤ |(n:ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |n| by have := abs_pos.mpr hn; omega)
    rw [hdet,abs_div,abs_of_pos (mul_pos h₁ h₂)]
    calc
      _ ≤ 1/((r.den:ℝ)*s.den) := one_div_le_one_div_of_le (mul_pos h₁ h₂) hwidth
      _ ≤ _ := div_le_div_of_nonneg_right habs (mul_pos h₁ h₂).le
  simpa [div_eq_mul_inv] using hh hs

/-- Summing equal-quality velocity estimates over a group of comparable
denominators. The dependence on a small denominator is retained. -/
theorem denominator_band_cost (A : Finset ℚ) {Q y W B C : ℝ}
    (hQ : 0 < Q) (hW : 0 ≤ W) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hden : ∀ r ∈ A, (r.den:ℝ) ∈ Set.Icc Q (2*Q))
    (hrange : ∀ r ∈ A, |(r:ℝ)-y| ≤ W) (X : ℚ → ℝ)
    (hX : ∀ r ∈ A, X r ≤ C*(1+B/r.den)) :
    ∑ r ∈ A, X r ≤ C*(1+8*W*Q^2+B/Q+8*W*Q*B) := by
  have hh := rational_band_card A (by positivity : 0 < 2*Q) hW
    (fun r hr => (hden r hr).2) hrange
  calc
    _ ≤ ∑ _r ∈ A, C*(1+B/Q) := by
      apply sum_le_sum
      intro r hr
      apply (hX r hr).trans
      gcongr
      exact (hden r hr).1
    _ = (A.card:ℝ)*(C*(1+B/Q)) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ (1+2*W*(2*Q)^2)*(C*(1+B/Q)) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by field_simp; ring

/-- The negative velocity band follows by reflecting the horizontal coordinate.
Reflection preserves the second derivative lower bound. -/
theorem convex_graph_rational_velocity_neg (S : Finset ℤ) (nearest : ℤ → ℤ)
    (q p : ℤ) (hq : 0 < q) (hpq : IsCoprime q p) (F D E : ℝ → ℝ)
    {δ μ v : ℝ} (hδ : 0 ≤ δ) (hμ : 0 < μ) (hv : 0 < v)
    (hf : ∀ x, HasDerivAt F (D x) x) (hd : ∀ x, HasDerivAt D (E x) x) (he : ∀ x, μ ≤ E x)
    (hclose : ∀ x ∈ S, |F x-nearest x| ≤ δ)
    (hband : ∀ x ∈ S, D x-(p:ℝ)/q ∈ Set.Icc (-(2*v)) (-v)) :
    (S.card:ℝ) ≤ (1+2*((q:ℝ)*(2*v*(v/μ)+2*δ)))*(1+2*(2*δ/v)/q) := by
  let S' := S.image (fun x => -x)
  have hf' (x : ℝ) : HasDerivAt (fun z => F (-z)) (-D (-x)) x := by
    simpa [Function.comp_def] using (hf (-x)).comp x (hasDerivAt_id x).neg
  have hd' (x : ℝ) : HasDerivAt (fun z => -D (-z)) (E (-x)) x := by
    simpa [Function.comp_def,Pi.neg_def] using ((hd (-x)).comp x (hasDerivAt_id x).neg).neg
  have h := convex_graph_rational_velocity S' (fun x => nearest (-x)) q (-p) hq hpq.neg_right
    (fun x => F (-x)) (fun x => -D (-x)) (fun x => E (-x)) hδ hμ hv hf' hd' (fun x => he (-x))
    (by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      simpa using hclose z hz)
    (by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨hlo,hhi⟩ := hband z hz
      simp only [Int.cast_neg,neg_neg,neg_div]
      constructor <;> linarith only [hlo,hhi])
  have hs : S'.card = S.card := card_image_of_injective _ neg_injective
  rw [hs] at h
  exact h

theorem velocity_dyadic_position {v x : ℝ} (hv : 0 < v) (hx : v ≤ x) (n : ℕ)
    (hup : x ≤ v*2^n) :
    ∃ j ∈ Finset.range (n+1), v*2^j ≤ x ∧ x ≤ 2*(v*2^j) := by
  induction n with
  | zero =>
    refine ⟨0,by simp,by simpa using hx,?_⟩
    simp at hup ⊢
    linarith
  | succ n ih =>
    by_cases h : x ≤ v*2^n
    · obtain ⟨j,hj,h1,h2⟩ := ih h
      exact ⟨j,mem_range.mpr (lt_trans (mem_range.mp hj) (Nat.lt_succ_self _)),h1,h2⟩
    · refine ⟨n,mem_range.mpr (by omega),le_of_not_ge h,?_⟩
      simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using hup

/-- All points approaching one reduced rational tangent, including a possible
stationary point. The only growth from partitioning the velocities is the
number of dyadic scales. -/
theorem rational_velocity_layers (S : Finset ℤ) (nearest : ℤ → ℤ)
    (q p : ℤ) (hq : 0 < q) (hpq : IsCoprime q p)
    (F D E : ℝ → ℝ) {δ μ W B A : ℝ} (hδ : 0 ≤ δ) (hμ : 0 < μ)
    (hB : 0 < B) (hA : 1 ≤ A) (hb : μ*B^2 = δ)
    (hqW : (q:ℝ)*μ*W^2 ≤ A) (hδW : δ*W ≤ A) (hqδ : (q:ℝ)*δ ≤ A) (hδB : δ*B ≤ 1)
    (hf : ∀ x, HasDerivAt F (D x) x) (hd : ∀ x, HasDerivAt D (E x) x) (he : ∀ x, μ ≤ E x)
    (hclose : ∀ x ∈ S, |F x-nearest x| ≤ δ)
    (hnear : ∀ x ∈ S, |D x-(p:ℝ)/q| ≤ μ*W+2*δ/q)
    (J : ℕ) (hJ : μ*W+2*δ/q ≤ μ*B*2^J) :
    (S.card:ℝ) ≤ (1+2*((J:ℝ)+1))*(100*A*(1+B/q)) := by
  classical
  let d := fun x : ℤ => D x-(p:ℝ)/q
  let v := fun j : ℕ => μ*B*2^j
  let H := 100*A*(1+B/q)
  let Z := S.filter (fun x => |d x| ≤ μ*B)
  let P := fun j => S.filter (fun x => d x ∈ Set.Icc (v j) (2*v j))
  let N := fun j => S.filter (fun x => d x ∈ Set.Icc (-(2*v j)) (-(v j)))
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hA0 : 0 ≤ A := by linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hZ : (Z.card:ℝ) ≤ H := by
    have hc := convex_graph_rational_central Z nearest q p hq hpq F D E hδ hμ
      (mul_nonneg hμ.le hB.le) hf hd he (fun _ hx => hclose _ (mem_filter.mp hx).1)
      (fun _ hx => (mem_filter.mp hx).2)
    apply hc.trans
    rw [show μ*B*(2*(μ*B)/μ) = 2*δ by rw [←hb]; field_simp,
      show 2*(2*(μ*B)/μ)/(q:ℝ) = 4*(B/q) by field_simp; ring]
    dsimp only [H]
    have h1 : 1+2*((q:ℝ)*(2*δ+2*δ)) ≤ 9*A := by linarith only [hqδ,hA]
    have h2 : 1+4*(B/(q:ℝ)) ≤ 4*(1+B/q) := by linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith only [h3,mul_nonneg hA0 (div_nonneg hB.le hqr.le),hA]
  have hbnd (j : ℕ) : ((P j).card:ℝ) ≤ H ∧ ((N j).card:ℝ) ≤ H := by
    have hv : 0 < v j := by dsimp [v]; positivity
    by_cases hu : v j ≤ μ*W+2*δ/q
    · have hlow : μ*B ≤ v j := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      have hc := moving_band_cost hqr hδ hμ hv hB.le hA hb hlow hu hqW hδW hqδ hδB
      exact ⟨(convex_graph_rational_velocity (P j) nearest q p hq hpq F D E hδ hμ hv hf hd he
        (fun _ hx => hclose _ (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)).trans hc,
        (convex_graph_rational_velocity_neg (N j) nearest q p hq hpq F D E hδ hμ hv hf hd he
        (fun _ hx => hclose _ (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)).trans hc⟩
    · have h0 : P j = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        hu (((mem_filter.mp hx).2.1.trans (le_abs_self _)).trans (hnear x (mem_filter.mp hx).1))
      have h1 : N j = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        obtain ⟨hx,hlo,hhi⟩ := mem_filter.mp hx
        have hh := (abs_le.mp (hnear x hx)).1
        change d x ≤ -v j at hhi
        dsimp [d] at hhi
        exact hu (by linarith only [hhi,hh])
      simpa [h0,h1] using And.intro hH hH
  let T := range (J+1)
  have hcover : S ⊆ Z ∪ T.biUnion P ∪ T.biUnion N := by
    intro x hx
    by_cases h : |d x| ≤ μ*B
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
    · obtain ⟨j,hj,h1,h2⟩ := velocity_dyadic_position (mul_pos hμ hB) (le_of_not_ge h) J
        ((hnear x hx).trans hJ)
      by_cases hpos : 0 ≤ d x
      · rw [abs_of_nonneg hpos] at h1 h2
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,h1,h2⟩⟩))
      · rw [abs_of_nonpos (le_of_not_ge hpos)] at h1 h2
        exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,by
          change -(2*v j) ≤ d x ∧ d x ≤ -v j
          exact ⟨neg_le.mp h2,le_neg.mp h1⟩⟩⟩)
  have hcard := (card_le_card hcover).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le ..) _))
      (card_biUnion_le ..)))
  have hr := (Nat.cast_le (α := ℝ)).mpr hcard
  push_cast at hr
  have hP := sum_le_sum (s := T) (fun j _ => (hbnd j).1)
  have hN := sum_le_sum (s := T) (fun j _ => (hbnd j).2)
  simp only [T,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hP hN
  change (S.card:ℝ) ≤ (1+2*((J:ℝ)+1))*H
  linarith only [hZ,hr,hP,hN]

end
end RivatSargos2001

namespace RivatSargos2001
open Finset
noncomputable section
/-- Two close integer samples give a reduced rational tangent approximation at
either endpoint. The denominator is at most the horizontal separation. -/
theorem exists_rational_tangent (F D E : ℝ → ℝ) {x y : ℤ} (hxy : x ≠ y)
    (a b : ℤ) {δ μ W : ℝ} (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    (hf : ∀ t, HasDerivAt F (D t) t) (hd : ∀ t, HasDerivAt D (E t) t)
    (he : ∀ t, |E t| ≤ μ) (hx : |F x-a| ≤ δ) (hy : |F y-b| ≤ δ)
    (hW : |(x:ℝ)-y| ≤ W) :
    ∃ r : ℚ, (r.den:ℝ) ≤ W ∧ |D x-(r:ℝ)| ≤ 2*μ*W+2*δ/r.den := by
  have hW0 := (abs_nonneg _).trans hW
  have ordered (x y a b : ℤ) (hxy : x < y) (hx : |F x-a| ≤ δ) (hy : |F y-b| ≤ δ)
      (hlen : (y:ℝ)-x ≤ W) :
      ∃ r : ℚ, (r.den:ℝ) ≤ W ∧ |D x-(r:ℝ)| ≤ μ*W+2*δ/r.den := by
    let r := Rat.divInt (b-a) (y-x)
    have hdvd := Rat.den_dvd (b-a) (y-x)
    have hrd : (r.den:ℤ) ≤ y-x := Int.le_of_dvd (sub_pos.mpr hxy) hdvd
    have hrR : (r.den:ℝ) ≤ (y:ℝ)-x := by exact_mod_cast hrd
    have hcast : (r:ℝ) = ((b:ℝ)-a)/((y:ℝ)-x) := by simp [r,Rat.cast_divInt]
    have hden : (0:ℝ) < r.den := by exact_mod_cast r.pos
    have ht := rational_chord_tangent F D E hxy a b hμ hf hd he hx hy hlen
    refine ⟨r,hrR.trans hlen,?_⟩
    rw [hcast]
    exact ht.trans (add_le_add_right (div_le_div_of_nonneg_left (by positivity) hden hrR) _)
  rcases lt_or_gt_of_ne hxy with h|h
  · have hr : (x:ℝ) < y := by exact_mod_cast h
    rw [abs_of_nonpos (sub_nonpos.mpr hr.le)] at hW
    obtain ⟨r,hden,hh⟩ := ordered x y a b h hx hy (by linarith only [hW])
    exact ⟨r,hden,by linarith only [hh,mul_nonneg hμ hW0]⟩
  · have hr : (y:ℝ) < x := by exact_mod_cast h
    rw [abs_of_nonneg (sub_nonneg.mpr hr.le)] at hW
    obtain ⟨r,hden,hh⟩ := ordered y x b a h hy hx hW
    have hL := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z (_ : z ∈ Set.univ) => (hd z).hasDerivWithinAt)
      (fun z _ => (show ‖E z‖ ≤ μ from he z)) convex_univ
      (Set.mem_univ (y:ℝ)) (Set.mem_univ (x:ℝ))
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr.le)] at hL
    refine ⟨r,hden,?_⟩
    linarith only [abs_sub_le (D x) (D y) (r:ℝ),hh,hL,mul_le_mul_of_nonneg_left hW hμ]

/-- Cover all the integer samples by rational tangent bands and a separated
exceptional set. The numerator can have any size. -/
theorem rational_tangent_cover (S : Finset ℤ) (nearest : ℤ → ℤ)
    (F D E : ℝ → ℝ) {δ μ W M R c : ℝ} (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hW : 0 < W)
    (hM : 0 ≤ M) (hf : ∀ t, HasDerivAt F (D t) t) (hd : ∀ t, HasDerivAt D (E t) t)
    (he : ∀ t, |E t| ≤ μ) (hclose : ∀ x ∈ S, |F x-nearest x| ≤ δ)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |(x:ℝ)-y| ≤ M) (hwin : ∀ x ∈ S, |D x-c| ≤ R) :
    ∃ Z : Finset ℤ, ∃ T : Finset ℚ, (Z.card:ℝ) ≤ 1+2*M/W ∧
      (∀ r ∈ T, (r.den:ℝ) ≤ W ∧ |(r:ℝ)-c| ≤ R+2*μ*W+2*δ) ∧
      S ⊆ Z ∪ T.biUnion (fun r => S.filter (fun x : ℤ => |D x-(r:ℝ)| ≤ 2*μ*W+2*δ/r.den)) := by
  classical
  let Z := S.filter (fun x => ∀ y ∈ S, x ≠ y → W < |(x:ℝ)-y|)
  let U := S \ Z
  have hz : (Z.card:ℝ) ≤ 1+2*M/W := velocity_diameter_card Z (fun x => (x:ℝ)) hM hW
    (fun x hx y hy => hdiam x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    (fun x hx y hy hxy => ((mem_filter.mp hx).2 y (mem_filter.mp hy).1 hxy).le)
  have hasR (x : ℤ) (hx : x ∈ U) : ∃ r : ℚ,
      (r.den:ℝ) ≤ W ∧ |D x-(r:ℝ)| ≤ 2*μ*W+2*δ/r.den := by
    obtain ⟨hx,hz⟩ := mem_sdiff.mp hx
    change x ∉ S.filter _ at hz
    simp only [mem_filter,hx,true_and,not_forall,not_lt] at hz
    obtain ⟨y,hy,hxy,hnear⟩ := hz
    exact exists_rational_tangent F D E hxy (nearest x) (nearest y) hδ hμ hf hd he
      (hclose x hx) (hclose y hy) hnear
  let r := fun x => if hx : x ∈ U then (hasR x hx).choose else (0:ℚ)
  have hr (x : ℤ) (hx : x ∈ U) :
      ((r x).den:ℝ) ≤ W ∧ |D x-(r x:ℝ)| ≤ 2*μ*W+2*δ/(r x).den := by
    simpa [r,hx] using (hasR x hx).choose_spec
  refine ⟨Z,U.image r,hz,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hq,hh⟩ := hr x hx
    have h1 : 1 ≤ ((r x).den:ℝ) := by exact_mod_cast (r x).pos
    have hdiv : 2*δ/((r x).den:ℝ) ≤ 2*δ := div_le_self (by positivity) h1
    rw [abs_sub_comm] at hh
    exact ⟨hq,by linarith only [hh,hdiv,abs_sub_le (r x:ℝ) (D x) c,hwin x (mem_sdiff.mp hx).1]⟩
  · intro x hx
    by_cases hz : x ∈ Z
    · exact mem_union_left _ hz
    · have hu : x ∈ U := mem_sdiff.mpr ⟨hx,hz⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨r x,mem_image_of_mem r hu,mem_filter.mpr ⟨hx,(hr x hu).2⟩⟩)


/-- Sum any nonnegative rational weights over the denominator bins of a single
slope interval. Keeping the inverse denominator is essential near a stationary
tangent. -/
theorem rational_band_layers (T : Finset ℚ) {W R c B C : ℝ} (K : ℕ)
    (hW : W ≤ (2:ℝ)^K) (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ht : ∀ r ∈ T, (r.den:ℝ) ≤ W ∧ |(r:ℝ)-c| ≤ R) (X : ℚ → ℝ)
    (hx : ∀ r ∈ T, X r ≤ C*(1+B/r.den)) :
    ∑ r ∈ T, X r ≤ ((K:ℝ)+1)*C*(1+8*R*((2:ℝ)^K)^2+B+8*R*(2:ℝ)^K*B) := by
  classical
  have ex (r : ℚ) (hr : r ∈ T) : ∃ j ∈ range (K+1),
      (r.den:ℝ) ∈ Set.Icc ((2:ℝ)^j) (2*2^j) := by
    have h1 : 1 ≤ (r.den:ℝ) := by exact_mod_cast r.pos
    simpa using velocity_dyadic_position (show (0:ℝ)<1 by norm_num) h1 K
      (by simpa using (ht r hr).1.trans hW)
  let bin := fun r => if hr : r ∈ T then (ex r hr).choose else 0
  have bh (r : ℚ) (hr : r ∈ T) : bin r ∈ range (K+1) ∧
      (r.den:ℝ) ∈ Set.Icc ((2:ℝ)^(bin r)) (2*2^(bin r)) := by
    simpa [bin,hr] using (ex r hr).choose_spec
  let U := fun j => T.filter (fun r => bin r = j)
  have hbin (j : ℕ) (hj : j ∈ range (K+1)) :
      ∑ r ∈ U j, X r ≤ C*(1+8*R*((2:ℝ)^K)^2+B+8*R*(2:ℝ)^K*B) := by
    have h := denominator_band_cost (U j) (Q := (2:ℝ)^j) (by positivity) hR hB hC
      (fun r hr => by
        obtain ⟨hr',he⟩ := mem_filter.mp hr
        simpa [← he] using (bh r hr').2)
      (fun r hr => (ht r (mem_filter.mp hr).1).2) X (fun r hr => hx r (mem_filter.mp hr).1)
    have h1 : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have h2 : (2:ℝ)^j ≤ 2^K := pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.mp hj))
    have h3 := div_le_self hB h1
    apply h.trans
    gcongr
  rw [←sum_fiberwise_of_maps_to (fun r hr => (bh r hr).1) X]
  apply (sum_le_sum hbin).trans_eq
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

/-- An integer-near-curve estimate from the curvature bounds and two dyadic
cutoffs, with absolute constants. This combines the separated samples and all
reduced rational tangents of the other samples. -/
theorem curvature_strip_count (S : Finset ℤ) (nearest : ℤ → ℤ) (F D E : ℝ → ℝ)
    {δ μ U W M B A R c : ℝ} (hδ : 0 ≤ δ) (hμ : 0 < μ) (hU : 0 ≤ U) (hW : 0 < W)
    (hM : 0 ≤ M) (hB : 0 < B) (hA : 1 ≤ A) (hR : 0 ≤ R) (hb : μ*B^2 = δ)
    (h1 : W*μ*(2*U*W/μ)^2 ≤ A) (h2 : δ*(2*U*W/μ) ≤ A) (h3 : W*δ ≤ A) (h4 : δ*B ≤ 1)
    (hf : ∀ t, HasDerivAt F (D t) t) (hd : ∀ t, HasDerivAt D (E t) t)
    (he : ∀ t, E t ∈ Set.Icc μ U)
    (hclose : ∀ x ∈ S, |F x-nearest x| ≤ δ)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |(x:ℝ)-y| ≤ M) (hwin : ∀ x ∈ S, |D x-c| ≤ R)
    (J K : ℕ) (hJ : 2*U*W+2*δ ≤ μ*B*2^J) (hK : W ≤ (2:ℝ)^K) :
    (S.card:ℝ) ≤ 1+2*M/W+
      ((K:ℝ)+1)*((1+2*((J:ℝ)+1))*(100*A))*
      (1+8*(R+2*U*W+2*δ)*((2:ℝ)^K)^2+B+8*(R+2*U*W+2*δ)*(2:ℝ)^K*B) := by
  classical
  have hA0 := zero_le_one.trans hA
  have hU' (x : ℝ) : |E x| ≤ U := by rw [abs_of_nonneg (hμ.le.trans (he x).1)]; exact (he x).2
  obtain ⟨Z,T,hZ,hT,hs⟩ := rational_tangent_cover S nearest F D E hδ hU hW hM hf hd hU'
    hclose hdiam hwin
  let FIB := fun r : ℚ => S.filter (fun x : ℤ => |D x-(r:ℝ)| ≤ 2*U*W+2*δ/r.den)
  let C := (1+2*((J:ℝ)+1))*(100*A)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcost (r : ℚ) (hr : r ∈ T) : ((FIB r).card:ℝ) ≤ C*(1+B/r.den) := by
    let q : ℤ := r.den
    have hq : (0:ℤ) < q := by dsimp [q]; exact_mod_cast r.pos
    have hqr : (q:ℝ) = (r.den:ℝ) := by simp [q]
    have hqpos : (0:ℝ) < r.den := by exact_mod_cast r.pos
    have hq1 : (1:ℝ) ≤ r.den := by exact_mod_cast r.pos
    have hc : IsCoprime q r.num := by
      symm
      apply Int.isCoprime_iff_nat_coprime.mpr
      simpa [q] using r.reduced
    have hm : μ*(2*U*W/μ) = 2*U*W := by field_simp
    have hu : 2*δ/(r.den:ℝ) ≤ 2*δ := div_le_self (by positivity) hq1
    have hh := rational_velocity_layers (FIB r) nearest q r.num hq hc F D E hδ hμ hB hA hb
      (W := 2*U*W/μ) (by rw [hqr]; apply le_trans _ h1; gcongr; exact (hT r hr).1)
      h2 (by rw [hqr]; apply le_trans _ h3; gcongr; exact (hT r hr).1) h4 hf hd (fun t => (he t).1)
      (fun x hx => hclose x (mem_filter.mp hx).1) (fun x hx => by
        rw [hqr,←Rat.cast_def r,hm]; exact (mem_filter.mp hx).2)
      J (by rw [hqr,hm]; linarith only [hu,hJ])
    simpa only [hqr,C,mul_assoc] using hh
  have hall := rational_band_layers T K hK (by positivity : 0 ≤ R+2*U*W+2*δ) hB.le hC hT
    (fun r => ((FIB r).card:ℝ)) hcost
  have hcard := (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_biUnion_le ..) _))
  have hr := (Nat.cast_le (α := ℝ)).mpr hcard
  push_cast at hr
  exact hr.trans (add_le_add hZ hall)

end
end RivatSargos2001
