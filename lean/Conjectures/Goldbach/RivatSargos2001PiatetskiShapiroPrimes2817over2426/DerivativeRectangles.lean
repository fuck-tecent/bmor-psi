import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.FifthDerivativeTest
import Mathlib.Analysis.Calculus.MeanValue
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.CriticalCurve

/-! The even fourth-order Taylor phase and removal of its remainder in the
Sargos fifth-derivative test. -/

namespace RivatSargos2001
open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm eK_add)
noncomputable section

/-- The symmetric Taylor polynomial, including its constant phase. -/
def evenQuartic (f : ℕ → ℝ → ℝ) (m t : ℝ) : ℝ :=
  2*f 0 m + f 2 m*t^2 + (f 4 m/12)*t^4

def evenQuarticRest (f : ℕ → ℝ → ℝ) (m t : ℝ) : ℝ :=
  f 0 (m+t)+f 0 (m-t) - evenQuartic f m t

private theorem bound_by_derivative {g g' : ℝ → ℝ} {H C : ℝ} (hH : 0 ≤ H)
    (hC : 0 ≤ C) (h0 : g 0 = 0) (hd : ∀ t, HasDerivAt g (g' t) t)
    (hb : ∀ t ∈ Set.Icc 0 H, |g' t| ≤ C) :
    ∀ t ∈ Set.Icc 0 H, |g t| ≤ C*H := by
  intro t ht
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x ∈ Set.Icc 0 H) => (hd x).hasDerivWithinAt)
    (fun x hx => (show ‖g' x‖ ≤ C from hb x hx)) (convex_Icc _ _)
    (Set.left_mem_Icc.mpr hH) ht
  simpa [h0,Real.norm_eq_abs,abs_of_nonneg ht.1] using h.trans
    (show C*‖t-(0:ℝ)‖ ≤ C*H by simpa [Real.norm_eq_abs,abs_of_nonneg ht.1] using
      mul_le_mul_of_nonneg_left ht.2 hC)

/-- Only a bound on the fifth derivative is needed for the differentiated Taylor
remainder. This applies to a half-integral midpoint as well. -/
theorem even_quartic_remainder_slope (f : ℕ → ℝ → ℝ) (m H V : ℝ)
    (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hf : ∀ j < 5, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (h5 : ∀ x ∈ Set.Icc (m-H) (m+H), |f 5 x| ≤ V) :
    ∃ r : ℝ → ℝ, (∀ t, HasDerivAt (evenQuarticRest f m) (r t) t) ∧
      ∀ t ∈ Set.Icc 0 H, |r t| ≤ 2*V*H^4 := by
  let R1 := fun t : ℝ => f 1 (m+t)-f 1 (m-t)-(2*f 2 m)*t-(f 4 m/3)*t^3
  let R2 := fun t : ℝ => f 2 (m+t)+f 2 (m-t)-2*f 2 m-f 4 m*t^2
  let R3 := fun t : ℝ => f 3 (m+t)-f 3 (m-t)-(2*f 4 m)*t
  let R4 := fun t : ℝ => f 4 (m+t)+f 4 (m-t)-2*f 4 m
  let R5 := fun t : ℝ => f 5 (m+t)-f 5 (m-t)
  have hp (j : ℕ) (hj : j < 5) (t : ℝ) :
      HasDerivAt (fun z => f j (m+z)) (f (j+1) (m+t)) t := by
    simpa [Function.comp_def] using (hf j hj (m+t)).comp t ((hasDerivAt_id t).const_add m)
  have hn (j : ℕ) (hj : j < 5) (t : ℝ) :
      HasDerivAt (fun z => f j (m-z)) (-f (j+1) (m-t)) t := by
    simpa [Function.comp_def] using (hf j hj (m-t)).comp t ((hasDerivAt_id t).const_sub m)
  have h0 (t : ℝ) : HasDerivAt (evenQuarticRest f m) (R1 t) t := by
    dsimp [evenQuarticRest,evenQuartic,R1]
    convert! ((hp 0 (by decide) t).add (hn 0 (by decide) t)).sub
      (((hasDerivAt_const t (2*f 0 m)).add (((hasDerivAt_id t).pow 2).const_mul (f 2 m))).add
        (((hasDerivAt_id t).pow 4).const_mul (f 4 m/12))) using 1
    simp only [id_eq]
    ring
  have h1 (t : ℝ) : HasDerivAt R1 (R2 t) t := by
    dsimp [R1,R2]
    convert! (((hp 1 (by decide) t).sub (hn 1 (by decide) t)).sub
      ((hasDerivAt_id t).const_mul (2*f 2 m))).sub
        (((hasDerivAt_id t).pow 3).const_mul (f 4 m/3)) using 1
    simp only [id_eq]
    ring
  have h2 (t : ℝ) : HasDerivAt R2 (R3 t) t := by
    dsimp [R2,R3]
    convert! (((hp 2 (by decide) t).add (hn 2 (by decide) t)).sub_const (2*f 2 m)).sub
      (((hasDerivAt_id t).pow 2).const_mul (f 4 m)) using 1
    simp only [id_eq]
    ring
  have h3 (t : ℝ) : HasDerivAt R3 (R4 t) t := by
    dsimp [R3,R4]
    convert! ((hp 3 (by decide) t).sub (hn 3 (by decide) t)).sub
      ((hasDerivAt_id t).const_mul (2*f 4 m)) using 1
    ring
  have h4 (t : ℝ) : HasDerivAt R4 (R5 t) t := by
    dsimp [R4,R5]
    convert! ((hp 4 (by decide) t).add (hn 4 (by decide) t)).sub_const (2*f 4 m) using 1
  have hr5 (t : ℝ) (ht : t ∈ Set.Icc 0 H) : |R5 t| ≤ 2*V := by
    apply (abs_sub _ _).trans
    linarith only [h5 (m+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩,
      h5 (m-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩]
  have b4 := bound_by_derivative hH (by positivity) (show R4 0 = 0 by simp [R4]; ring) h4 hr5
  have b3 := bound_by_derivative hH (by positivity) (show R3 0 = 0 by simp [R3]) h3 b4
  have b2 := bound_by_derivative hH (by positivity) (show R2 0 = 0 by simp [R2]; ring) h2 b3
  have b1 := bound_by_derivative hH (by positivity) (show R1 0 = 0 by simp [R1]) h1 b2
  exact ⟨R1,h0,fun t ht => (b1 t ht).trans_eq (by ring)⟩

/-- Compare the actual positive symmetric pair sum to prefixes of a fixed quadratic–
quartic polynomial at the representative of its coefficient box. The cutoff parameters
may follow any nondecreasing sequence in [0,H]. -/
theorem symmetric_quartic_prefix_bound (f : ℕ → ℝ → ℝ) (m H V a b : ℝ)
    (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hf : ∀ j < 5, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (h5 : ∀ x ∈ Set.Icc (m-H) (m+H), |f 5 x| ≤ V)
    (L : ℕ) (t : ℕ → ℝ) (ht : ∀ j ≤ L, t j ∈ Set.Icc 0 H) (hm : Monotone t)
    {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ k ≤ L+1, ‖∑ j ∈ range k, eK (a*(t j)^2+b*(t j)^4)‖ ≤ P) :
    ‖∑ j ∈ range (L+1), eK (f 0 (m+t j)+f 0 (m-t j))‖ ≤
      (1+2*Real.pi*(2*V*H^5+2* |f 2 m-a| *H^2+4* |f 4 m/12-b| *H^4))*P := by
  obtain ⟨r,hr,hrb⟩ := even_quartic_remainder_slope f m H V hH hV hf h5
  let E := fun z : ℝ => evenQuarticRest f m z + 2*f 0 m +
    (f 2 m-a)*z^2+(f 4 m/12-b)*z^4
  let d := fun z : ℝ => r z+2*(f 2 m-a)*z+4*(f 4 m/12-b)*z^3
  let C := 2*V*H^4+2* |f 2 m-a| *H+4* |f 4 m/12-b| *H^3
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hd (z : ℝ) : HasDerivAt E (d z) z := by
    dsimp [E,d]
    convert! ((((hr z).add_const (2*f 0 m)).add
      (((hasDerivAt_id z).pow 2).const_mul (f 2 m-a))).add
      (((hasDerivAt_id z).pow 4).const_mul (f 4 m/12-b))) using 1
    simp only [id_eq]
    ring
  have hb (z : ℝ) (hz : z ∈ Set.Icc 0 H) : |d z| ≤ C := by
    have h1 : |2*(f 2 m-a)*z| ≤ 2* |f 2 m-a| *H := by
      rw [abs_mul,abs_mul,abs_of_nonneg hz.1,abs_of_pos zero_lt_two]
      gcongr
      exact hz.2
    have h2 : |4*(f 4 m/12-b)*z^3| ≤ 4* |f 4 m/12-b| *H^3 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hz.1 3),abs_of_pos (by norm_num : (0:ℝ)<4)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 3) (by positivity)
    exact (abs_add_le _ _).trans <| add_le_add ((abs_add_le _ _).trans
      (add_le_add (hrb z hz) h1)) h2
  have hchar (u v : ℝ) : ‖eK u-eK v‖ ≤ (2*Real.pi)* |u-v| := by
    have he : eK u-eK v = eK v*(eK (u-v)-1) := by
      rw [mul_sub,mul_one,← eK_add]; congr 2; ring
    rw [he,norm_mul,eK_norm,one_mul]
    simpa only [eK,mul_comm Complex.I,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(u-v)))
  let w := fun j => eK (E (t j))
  let u := fun j => eK (a*(t j)^2+b*(t j)^4)
  have hstep (j : ℕ) (hj : j ∈ range L) :
      ‖w (j+1)-w j‖ ≤ 2*Real.pi*C*(t (j+1)-t j) := by
    have hle : j+1 ≤ L := mem_range.mp hj
    have hs := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x (_ : x ∈ Set.Icc 0 H) => (hd x).hasDerivWithinAt)
      (fun x hx => (show ‖d x‖ ≤ C from hb x hx)) (convex_Icc _ _)
      (ht j (by omega)) (ht (j+1) hle)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ j)))] at hs
    apply (hchar _ _).trans
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*Real.pi by positivity)
  have hvar : ∑ j ∈ range L, ‖w (j+1)-w j‖ ≤ 2*Real.pi*C*H := by
    apply (sum_le_sum hstep).trans
    rw [←mul_sum,sum_range_sub]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [(ht L le_rfl).2,(ht 0 (Nat.zero_le L)).1]
  have hprod (j : ℕ) : eK (f 0 (m+t j)+f 0 (m-t j)) = w j*u j := by
    dsimp [w,u,E,evenQuarticRest,evenQuartic]
    rw [← eK_add]; congr 1; ring
  simp_rw [hprod]
  have hs := Finset.sum_range_by_parts w u (L+1)
  simp only [smul_eq_mul,Nat.add_sub_cancel] at hs
  rw [hs]
  have hx : ‖w L*∑ j ∈ range (L+1),u j‖ ≤ P := by simpa [w,eK_norm,norm_mul] using hp (L+1) le_rfl
  have hy : ‖∑ j ∈ range L, (w (j+1)-w j)*∑ k ∈ range (j+1), u k‖ ≤
      (2*Real.pi*C*H)*P := by
    apply (norm_sum_le _ _).trans
    apply (le_trans ?_ (mul_le_mul_of_nonneg_right hvar hP))
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hp (j+1) (by have := mem_range.mp hj; omega)) (norm_nonneg _)
  apply ((norm_sub_le _ _).trans (add_le_add hx hy)).trans_eq
  dsimp [C]
  ring

end
end RivatSargos2001

/-! Rectangles for the sampled quadratic and quartic Taylor coefficients. -/

namespace RivatSargos2001
open Finset MeasureTheory Set
noncomputable section
open scoped Classical

def coefficientInterval (w : ℝ) (i : ℤ) : Set ℝ :=
  Set.Ioc ((i:ℝ)*w) (((i:ℝ)+1)*w)

def coefficientRectangle (δ ρ : ℝ) (q : ℤ × ℤ) : Set (ℝ × ℝ) :=
  coefficientInterval ρ q.2 ×ˢ coefficientInterval δ q.1

private theorem interval_disjoint {w : ℝ} (hw : 0 < w) {i j : ℤ} (hne : i ≠ j) :
    Disjoint (coefficientInterval w i) (coefficientInterval w j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rw [coefficientInterval,Set.mem_Ioc] at hx hy
  rcases lt_or_gt_of_ne hne with hd | hd
  · have he : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    linarith only [hx.2,hy.1,mul_le_mul_of_nonneg_right he hw.le]
  · have he : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    linarith only [hy.2,hx.1,mul_le_mul_of_nonneg_right he hw.le]

theorem coefficient_rectangles_disjoint {δ ρ : ℝ} (hd : 0 < δ) (hr : 0 < ρ)
    {p q : ℤ × ℤ} (hne : p ≠ q) :
    Disjoint (coefficientRectangle δ ρ p) (coefficientRectangle δ ρ q) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  by_cases h : p.1 = q.1
  · have h' : p.2 ≠ q.2 := fun e => hne (Prod.ext h e)
    exact Set.disjoint_left.mp (interval_disjoint hr h') hx.1 hy.1
  · exact Set.disjoint_left.mp (interval_disjoint hd h) hx.2 hy.2

theorem coefficient_rectangle_volume {δ ρ : ℝ} (hd : 0 < δ) (hr : 0 < ρ) (q : ℤ × ℤ) :
    volume.real (coefficientRectangle δ ρ q) = ρ*δ := by
  rw [coefficientRectangle,Measure.real_def,Measure.volume_eq_prod,Measure.prod_prod,
    ENNReal.toReal_mul,← Measure.real_def,← Measure.real_def]
  dsimp only [coefficientInterval]
  rw [Real.volume_real_Ioc_of_le (by linarith),Real.volume_real_Ioc_of_le (by linarith)]
  ring

private theorem coefficient_location {u w : ℝ} (hw : 0 < w) :
    (⌊u/w⌋:ℝ)*w ≤ u ∧ u < ((⌊u/w⌋:ℝ)+1)*w :=
  ⟨(le_div_iff₀ hw).mp (Int.floor_le _),(div_lt_iff₀ hw).mp (Int.lt_floor_add_one _)⟩

private theorem coefficient_distance {u w x : ℝ} (hw : 0 < w)
    (hx : x ∈ coefficientInterval w ⌊u/w⌋) : |u-x| ≤ w := by
  have h := coefficient_location (u := u) hw
  rw [coefficientInterval,Set.mem_Ioc] at hx
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,hx.1,hx.2]

theorem derivative_rectangle_distance (D₂ D₄ : ℝ → ℝ) {δ ρ : ℝ}
    (hd : 0 < δ) (hr : 0 < ρ) (n : ℤ) {p : ℝ × ℝ}
    (hp : p ∈ coefficientRectangle δ ρ (derivativeCell D₂ D₄ δ ρ n)) :
    |D₂ n-(p.2+(⌊D₂ n⌋:ℝ))| ≤ δ ∧ |D₄ n/12-p.1| ≤ ρ := by
  have hy := hp.1
  have hx := hp.2
  change p.2 ∈ coefficientInterval δ ⌊Int.fract (D₂ n)/δ⌋ at hx
  change p.1 ∈ coefficientInterval ρ ⌊D₄ n/(12*ρ)⌋ at hy
  rw [← div_div] at hy
  refine ⟨?_,coefficient_distance hr hy⟩
  rw [show D₂ n-(p.2+⌊D₂ n⌋) = Int.fract (D₂ n)-p.2 by linarith only [Int.floor_add_fract (D₂ n)]]
  exact coefficient_distance hd hx

private theorem quadratic_rectangle_unit (u : ℝ) (N : ℕ) (hN : 0 < N)
    {x : ℝ} (hx : x ∈ coefficientInterval (1/(N:ℝ)) ⌊Int.fract u/(1/(N:ℝ))⌋) :
    x ∈ Set.Ioc 0 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hδ : (0:ℝ) < 1/(N:ℝ) := by positivity
  let i := ⌊Int.fract u/(1/(N:ℝ))⌋
  have hi : 0 ≤ i := Int.floor_nonneg.mpr (div_nonneg (Int.fract_nonneg _) hδ.le)
  have hi' : i < (N:ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    rw [show Int.fract u/(1/(N:ℝ)) = Int.fract u*(N:ℝ) by field_simp]
    simpa using (mul_lt_mul_of_pos_right (Int.fract_lt_one u) hn)
  have hilo : 0 ≤ (i:ℝ) := by exact_mod_cast hi
  have hihi : (i:ℝ)+1 ≤ N := by exact_mod_cast (show i+1 ≤ (N:ℤ) by omega)
  change (i:ℝ)*(1/(N:ℝ)) < x ∧ x ≤ ((i:ℝ)+1)*(1/(N:ℝ)) at hx
  refine ⟨(mul_nonneg hilo hδ.le).trans_lt hx.1,hx.2.trans ?_⟩
  rw [mul_one_div]
  exact (div_le_iff₀ hn).mpr (by simpa using hihi)

/-- The actual occupied derivative rectangles lie in a single translated quartic
window; the full squared and fourth-power coefficient area is accounted for. -/
theorem sampled_derivative_rectangles (rows : Finset ℤ) (D₂ D₄ : ℝ → ℝ) (N : ℕ)
    (hN : 0 < N) {ρ w c : ℝ} (hr : 0 < ρ) (hw : 0 ≤ w)
    (hwin : ∀ n ∈ rows, |D₄ n/12-c| ≤ w)
    (S : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1) (K : ℕ)
    (B : ℤ × ℤ → ℝ)
    (hB : ∀ n ∈ rows, ∀ p ∈ coefficientRectangle (1/(N:ℝ)) ρ
      (derivativeCell D₂ D₄ (1/(N:ℝ)) ρ n), B (derivativeCell D₂ D₄ (1/(N:ℝ)) ρ n)^6 ≤
        rsMaxSixth S a K p) :
    ∑ q ∈ rows.image (derivativeCell D₂ D₄ (1/(N:ℝ)) ρ), B q^6 ≤
      ((N:ℝ)/ρ)*(8*(K:ℝ)^6*∫ y : ℝ in -(w+2*ρ)..(w+2*ρ), rsProfile S (fun _ => 1) y) := by
  let δ := 1/(N:ℝ)
  let box := derivativeCell D₂ D₄ δ ρ
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hd : 0 < δ := by dsimp [δ]; positivity
  apply sargos_sampled_sixth S a ha K (by linarith : 0 < w+2*ρ) (c-(w+2*ρ))
    (rows.image box) (coefficientRectangle δ ρ)
  · exact fun _ _ => measurableSet_Ioc.prod measurableSet_Ioc
  · exact fun _ _ _ _ h => coefficient_rectangles_disjoint hd hr h
  · intro q hq p hp
    obtain ⟨n,hn',rfl⟩ := mem_image.mp hq
    have hy := (abs_le.mp (derivative_rectangle_distance D₂ D₄ hd hr n hp).2)
    have hw' := abs_le.mp (hwin n hn')
    refine ⟨⟨by linarith only [hy.2,hw'.1,hr],by linarith only [hy.1,hw'.2,hr]⟩,
      quadratic_rectangle_unit (D₂ n) N hN hp.2⟩
  · positivity
  · intro q _
    rw [coefficient_rectangle_volume hd hr]
    dsimp [δ]
    exact le_of_eq (by field_simp)
  · intro q hq
    obtain ⟨n,hn',rfl⟩ := mem_image.mp hq
    exact hB n hn'

open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_add_intCast)

private theorem sampled_progression (t : ℕ → ℕ) (ht : StrictMono t)
    {k J : ℕ} (hk : k ≤ J) (p : ℝ × ℝ) (v : ℤ) :
    ∑ j ∈ range k, eK ((p.2+(v:ℝ))*(t j:ℝ)^2+p.1*(t j:ℝ)^4) =
      rsPrefix ((range J).image t) (rsWave (fun _ => 1) p) (t k) := by
  have he : ((range J).image t).filter (· < t k) = (range k).image t := by
    ext n
    constructor
    · intro hn
      obtain ⟨hin,hlt⟩ := mem_filter.mp hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hin
      exact mem_image.mpr ⟨j,mem_range.mpr (ht.lt_iff_lt.mp hlt),rfl⟩
    · intro hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
      exact mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_range.mpr ((mem_range.mp hj).trans_le hk),rfl⟩,
        ht (mem_range.mp hj)⟩
  rw [rsPrefix,he,sum_image (fun _ _ _ _ h => ht.injective h)]
  apply sum_congr rfl
  intro j _
  rw [rsWave,one_mul]
  change _ = eK _
  rw [←eK_add_intCast ((t j:ℝ)^2*p.2+(t j:ℝ)^4*p.1) (v*(t j:ℤ)^2)]
  push_cast
  congr 1
  ring

/-- At every point of the derivative rectangle a varying-length symmetric Taylor
row is bounded by the same fixed-weight quadratic and quartic maximal sixth moment.
The integer part of the quadratic Taylor coefficient cancels by periodicity. -/
theorem symmetric_rectangle_sixth (f : ℕ → ℝ → ℝ) (m : ℤ) {H V δ ρ : ℝ}
    (hH : 0 ≤ H) (hV : 0 ≤ V) (hd : 0 < δ) (hr : 0 < ρ)
    (hf : ∀ j < 5, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (h5 : ∀ x ∈ Set.Icc ((m:ℝ)-H) ((m:ℝ)+H), |f 5 x| ≤ V)
    (t : ℕ → ℕ) (ht : StrictMono t) (L J K : ℕ) (hL : L+1 ≤ J)
    (htime : (t L:ℝ) ≤ H) (hK : t J < 2^K) {p : ℝ × ℝ}
    (hp : p ∈ coefficientRectangle δ ρ (derivativeCell (f 2) (f 4) δ ρ m)) :
    ‖∑ j ∈ range (L+1), eK (f 0 ((m:ℝ)+(t j:ℝ))+f 0 ((m:ℝ)-(t j:ℝ)))‖^6 ≤
      (1+2*Real.pi*(2*V*H^5+2*δ*H^2+4*ρ*H^4))^6*
        rsMaxSixth ((range J).image t) (fun _ => 1) K p := by
  let S := (range J).image t
  let g := rsWave (fun _ => 1) p
  let Q := range (2^K)
  have hQ : Q.Nonempty := nonempty_range_iff.mpr (by positivity)
  obtain ⟨q,hq,hmax⟩ := Q.exists_max_image (fun k => ‖rsPrefix S g k‖) hQ
  have hm := derivative_rectangle_distance (f 2) (f 4) hd hr m hp
  have hh := symmetric_quartic_prefix_bound f m H V (p.2+(⌊f 2 m⌋:ℝ)) p.1 hH hV hf h5 L
    (fun j => (t j:ℝ)) (fun j hj => ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr (ht.monotone hj)).trans htime⟩)
    (fun _ _ h => Nat.cast_le.mpr (ht.monotone h)) (norm_nonneg (rsPrefix S g q))
    (fun k hk => by
      rw [sampled_progression t ht (hk.trans hL)]
      exact hmax _ (mem_range.mpr ((ht.monotone (hk.trans hL)).trans_lt hK)))
  have hfac : 1+2*Real.pi*(2*V*H^5+2* |f 2 m-(p.2+⌊f 2 m⌋)| *H^2+
      4* |f 4 m/12-p.1| *H^4) ≤ 1+2*Real.pi*(2*V*H^5+2*δ*H^2+4*ρ*H^4) := by
    gcongr
    · exact hm.1
    · exact hm.2
  have hmain := hh.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hmain 6
  rw [mul_pow] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.le_sup' (fun k => ‖rsPrefix S g k‖^6) hq


/-- The largest sampled row among the integer centres in a coefficient cell. -/
def rowMaximum {ν : Type*} [DecidableEq ν] (rows : Finset ℤ)
    (box : ℤ → ν) (v : ℤ → ℝ) (q : ν) : ℝ :=
  if h : (rows.filter (fun m => box m=q)).Nonempty then
    (rows.filter (fun m => box m=q)).sup' h v else 0

theorem rowMaximum_witness {ν : Type*} [DecidableEq ν] (rows : Finset ℤ)
    (box : ℤ → ν) (v : ℤ → ℝ) {q : ν} (hq : q ∈ rows.image box) :
    ∃ m ∈ rows, box m=q ∧ rowMaximum rows box v q=v m := by
  obtain ⟨m,hm,he⟩ := mem_image.mp hq
  have hs : (rows.filter (fun n => box n=q)).Nonempty := ⟨m,mem_filter.mpr ⟨hm,he⟩⟩
  obtain ⟨n,hn,hmax⟩ := (rows.filter (fun n => box n=q)).exists_mem_eq_sup' hs v
  exact ⟨n,(mem_filter.mp hn).1,(mem_filter.mp hn).2,by simpa [rowMaximum,hs] using hmax⟩

theorem row_le_maximum {ν : Type*} [DecidableEq ν] (rows : Finset ℤ)
    (box : ℤ → ν) (v : ℤ → ℝ) {m : ℤ} (hm : m ∈ rows) :
    v m ≤ rowMaximum rows box v (box m) := by
  have hm' : m ∈ rows.filter (fun n => box n=box m) := mem_filter.mpr ⟨hm,rfl⟩
  unfold rowMaximum
  split
  · exact le_sup' v hm'
  · rename_i h
    exact False.elim (h ⟨m,hm'⟩)

def symmetricRowNorm (f : ℕ → ℝ → ℝ) (t : ℕ → ℕ) (l : ℤ → ℕ) (m : ℤ) : ℝ :=
  ‖∑ j ∈ range (l m+1), eK (f 0 ((m:ℝ)+(t j:ℝ))+f 0 ((m:ℝ)-(t j:ℝ)))‖

/-- The sixth moment over occupied cells of the largest genuine Taylor row per
cell. Even or odd strictly increasing integer shifts may be used, and the end of
each individual row can depend on its centre. -/
theorem symmetric_rows_moment (rows : Finset ℤ) (f : ℕ → ℝ → ℝ)
    (N : ℕ) (hN : 0 < N) {H V ρ M anchor : ℝ} (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hr : 0 < ρ) (hM : 0 ≤ M)
    (hf : ∀ j < 5, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (h5 : ∀ x, |f 5 x| ≤ V) (hdiam : ∀ m ∈ rows, |(m:ℝ)-anchor| ≤ M)
    (t : ℕ → ℕ) (ht : StrictMono t) (l : ℤ → ℕ) (J K : ℕ)
    (hL : ∀ m ∈ rows, l m+1 ≤ J) (htime : ∀ m ∈ rows, (t (l m):ℝ) ≤ H) (hK : t J < 2^K) :
    let δ := 1/(N:ℝ)
    let box := derivativeCell (f 2) (f 4) δ ρ
    let C := 1+2*Real.pi*(2*V*H^5+2*δ*H^2+4*ρ*H^4)
    let L := V*M/12+2*ρ
    ∑ q ∈ rows.image box, (rowMaximum rows box (symmetricRowNorm f t l) q)^6 ≤
      C^6*((N:ℝ)/ρ)*(8*(K:ℝ)^6*∫ y : ℝ in -L..L, rsProfile ((range J).image t) (fun _ => 1) y) := by
  let δ := 1/(N:ℝ)
  let box := derivativeCell (f 2) (f 4) δ ρ
  let C := 1+2*Real.pi*(2*V*H^5+2*δ*H^2+4*ρ*H^4)
  let B := rowMaximum rows box (symmetricRowNorm f t l)
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hwin (m : ℤ) (hm : m ∈ rows) : |f 4 m/12-f 4 anchor/12| ≤ V*M/12 := by
    have hy := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x (_ : x ∈ (Set.univ : Set ℝ)) => (hf 4 (by decide) x).hasDerivWithinAt)
      (fun x _ => (show ‖f 5 x‖ ≤ V from h5 x)) convex_univ
      (Set.mem_univ anchor) (Set.mem_univ (m:ℝ))
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at hy
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<12)]
    exact div_le_div_of_nonneg_right (hy.trans (mul_le_mul_of_nonneg_left (hdiam m hm) hV)) (by norm_num)
  have hw (m : ℤ) (hm : m ∈ rows) (p : ℝ × ℝ) (hp : p ∈ coefficientRectangle δ ρ (box m)) :
      (B (box m)/C)^6 ≤ rsMaxSixth ((range J).image t) (fun _ => 1) K p := by
    obtain ⟨m',hm',he,hB⟩ := rowMaximum_witness rows box (symmetricRowNorm f t l) (mem_image_of_mem box hm)
    change rowMaximum rows box (symmetricRowNorm f t l) (box m) = _ at hB
    have hrow := symmetric_rectangle_sixth f m' hH hV hd hr hf (fun x _ => h5 x) t ht
      (l m') J K (hL m' hm') (htime m' hm') hK (he.symm ▸ hp)
    change (symmetricRowNorm f t l m')^6 ≤ C^6*_ at hrow
    dsimp only [B]
    rw [hB,div_pow]
    exact (div_le_iff₀ (pow_pos hC 6)).mpr (by simpa only [mul_comm] using hrow)
  have hs := sampled_derivative_rectangles rows (f 2) (f 4) N hN hr (show 0 ≤ V*M/12 by positivity)
    hwin ((range J).image t) (fun _ => 1) (by simp) K (fun q => B q/C) hw
  dsimp only
  change ∑ q ∈ rows.image box, (B q)^6 ≤ _
  have hnrm (q : ℤ × ℤ) : (B q)^6 = C^6*((B q/C)^6) := by field_simp
  simp_rw [hnrm]
  rw [←mul_sum]
  simpa only [C,δ,box,mul_assoc] using mul_le_mul_of_nonneg_left hs (pow_nonneg hC.le 6)


/-- Sampling the actual symmetric Taylor rows at the critical fifth-derivative
scale. All arithmetic collision and coefficient-window conditions are discharged. -/
theorem critical_symmetric_row_sum (k j₀ : ℕ) {A : ℝ} (hA : 1 ≤ A) (hA' : 2*A+2 ≤ (2:ℝ)^j₀)
    (rows : Finset ℤ) (f : ℕ → ℝ → ℝ) (hf : ∀ j < 5, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (h5 : ∀ x, f 5 x ∈ Set.Icc (1/((2:ℝ)^k)^16) (A*(1/((2:ℝ)^k)^16)))
    (hdiam : ∀ m ∈ rows, ∀ n ∈ rows, |(m:ℝ)-n| ≤ ((2:ℝ)^k)^7)
    (t : ℕ → ℕ) (ht : StrictMono t) (l : ℤ → ℕ) (J K : ℕ)
    (hL : ∀ m ∈ rows, l m+1 ≤ J) (htime : ∀ m ∈ rows, (t (l m):ℝ) ≤ ((2:ℝ)^k)^3)
    (hK : t J < 2^K) :
    let T := (2:ℝ)^k
    let G := ((4*k:ℕ)+1:ℝ)*(1+2*((j₀+5*k:ℕ)+1:ℝ))*(400*A^2)
    let C := 1+2*Real.pi*(2*(A/T)+2+1/6)
    let L := A/(12*T^9)+1/(12*T^12)
    (∑ m ∈ rows, symmetricRowNorm f t l m)^6 ≤
      (rows.card:ℝ)^4*((rows.card:ℝ)+600*G*A*T^7)*
        (C^6*(24*T^18)*(8*(K:ℝ)^6*∫ y : ℝ in -L..L, rsProfile ((range J).image t) (fun _ => 1) y)) := by
  let T := (2:ℝ)^k
  let V := A*(1/T^16)
  let N := (2^k:ℕ)^6
  let δ := 1/(N:ℝ)
  let ρ := 1/(24*T^12)
  let box := derivativeCell (f 2) (f 4) δ ρ
  let B := rowMaximum rows box (symmetricRowNorm f t l)
  let Q := rows.image box
  let G := ((4*k:ℕ)+1:ℝ)*(1+2*((j₀+5*k:ℕ)+1:ℝ))*(400*A^2)
  have hT : 0 < T := by dsimp [T]; positivity
  have hn : 0 < N := by dsimp [N]; positivity
  have hnT : (N:ℝ) = T^6 := by simp [N,T]
  have hv : 0 ≤ V := by dsimp [V]; positivity
  have hr : 0 < ρ := by dsimp [ρ]; positivity
  have hM : 0 ≤ T^7 := by positivity
  have hB (q : ℤ × ℤ) (hq : q ∈ Q) : 0 ≤ B q := by
    obtain ⟨m,_,_,he⟩ := rowMaximum_witness rows box (symmetricRowNorm f t l) hq
    dsimp only [B]
    rw [he]
    exact norm_nonneg _
  have hbox (m : ℤ) (hm : m ∈ rows) : box m ∈ Q := mem_image_of_mem box hm
  have hs := sixth_sampling_energy rows Q box hbox B hB
  have hb : (∑ m ∈ rows,symmetricRowNorm f t l m)^6 ≤ (∑ m ∈ rows,B (box m))^6 := by
    apply pow_le_pow_left₀ (sum_nonneg (fun _ _ => norm_nonneg _))
    exact sum_le_sum (fun m hm => row_le_maximum rows box (symmetricRowNorm f t l) hm)
  have hcol := fifth_critical_collision_count k j₀ hA hA' rows f hf h5 hdiam
  have hpop : (∑ q ∈ Q,((rows.filter (fun m => box m=q)).card:ℝ)^2) ≤
      (rows.card:ℝ)+600*G*A*T^7 := by
    have he := congrArg ((↑):ℕ → ℝ) (sampling_collision_count rows Q box hbox)
    push_cast at he
    rw [he]
    simpa only [box,δ,hnT] using hcol
  have hw : ∃ anchor : ℝ, ∀ m ∈ rows, |(m:ℝ)-anchor| ≤ T^7 := by
    by_cases h : rows.Nonempty
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,fun m hm => hdiam m hm a ha⟩
    · exact ⟨0,fun m hm => False.elim (h ⟨m,hm⟩)⟩
  obtain ⟨anchor,hanchor⟩ := hw
  have hm := symmetric_rows_moment rows f N hn (show 0 ≤ T^3 by positivity) hv hr hM hf
    (fun x => by rw [abs_of_nonneg (le_trans (by positivity) (h5 x).1)]; exact (h5 x).2)
    hanchor t ht l J K hL htime hK
  let C := 1+2*Real.pi*(2*(A/T)+2+1/6)
  let L := A/(12*T^9)+1/(12*T^12)
  have hC : 1+2*Real.pi*(2*V*(T^3)^5+2*δ*(T^3)^2+4*ρ*(T^3)^4) = C := by
    dsimp [C,V,δ,ρ]
    rw [hnT]
    field_simp
    ring
  have hL' : V*T^7/12+2*ρ=L := by dsimp [V,ρ,L]; field_simp; ring
  have hvol : (N:ℝ)/ρ=24*T^18 := by rw [hnT]; dsimp [ρ]; field_simp
  change (∑ q ∈ Q, (B q)^6) ≤ _ at hm
  change _ ≤ (1+2*Real.pi*(2*V*(T^3)^5+2*δ*(T^3)^2+4*ρ*(T^3)^4))^6*
    ((N:ℝ)/ρ)*(8*(K:ℝ)^6*∫ y : ℝ in -(V*T^7/12+2*ρ)..(V*T^7/12+2*ρ),
      rsProfile ((range J).image t) (fun _ => 1) y) at hm
  rw [hC,hL',hvol] at hm
  apply (hb.trans hs).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpop (show 0 ≤ (rows.card:ℝ)^4 by positivity)) hm
    (sum_nonneg (fun _ _ => by positivity)) (by positivity)


end
end RivatSargos2001
