import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankLongCompletion

/-! Long free-variable cells, including the isolated complementary value m=1. -/
namespace RivatSargos2001
open Finset Filter
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK)
noncomputable section

private theorem hb_twist_singleton {g d x y : ℝ} (hg0 : 0<g) (hg : g<1) (hd : 0<d)
    (hmargin : 4*d≤(3/2:ℝ)*g-1) (hx : 16≤x) (hxy : x≤y) (hy : y≤2*x) (β : ℝ)
    {H : ℕ} (hH : 1≤H) (hf : (H:ℝ)≤x^(1-g+d)) :
    (∑ h ∈ Ico H (2*H), ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, eK (β*(n:ℝ)+(h:ℝ)*(n:ℝ)^g)‖) ≤
      3*(256+64/Real.sqrt (g*(1-g)))*x^(1-2*d) := by
  let C := 256+64/Real.sqrt (g*(1-g))
  let p := 1-g+d
  have hx1 : 1≤x := by linarith
  have hxp := zero_lt_one.trans_le hx1
  have hc : 0<C := by dsimp [C]; positivity
  have hrow (h : ℕ) (hh : h ∈ Ico H (2*H)) :
      ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, eK (β*(n:ℝ)+(h:ℝ)*(n:ℝ)^g)‖ ≤ C*(2*x^p*x^(g/2)+x^(1-g/2)) := by
    have hlo : 1≤h := hH.trans (mem_Ico.mp hh).1
    have hhr : 1≤(h:ℝ) := by exact_mod_cast hlo
    have hr : (h:ℝ) ≤ 2*(H:ℝ) := by exact_mod_cast (mem_Ico.mp hh).2.le
    have hs : Real.sqrt (h:ℝ) ≤ 2*x^p := by
      exact (((Real.sqrt_le_left (by positivity)).mpr (by nlinarith [sq_nonneg ((h:ℝ)-1)]): Real.sqrt (h:ℝ)≤h).trans hr).trans (mul_le_mul_of_nonneg_left hf (by norm_num))
    have his : 1/(Real.sqrt (h:ℝ)) ≤ 1 := (div_le_one (by positivity : 0<Real.sqrt (h:ℝ))).mpr (Real.one_le_sqrt.mpr hhr)
    have hdx := PSScratch.TypeI.typeI_method1_inner (α := β) (u := 0) (m := 1) hg0 hg
      (by norm_num) (by norm_num) hx hlo (by norm_num) (Nat.floor_mono hxy)
      (by push_cast; linarith [Nat.lt_floor_add_one x])
      (by push_cast; simpa only [div_one] using (Nat.floor_le (show 0≤y by linarith)).trans hy)
      (by push_cast; linarith)
    simp only [Nat.cast_one,mul_one,one_mul,add_zero] at hdx
    apply hdx.trans
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact add_le_add (mul_le_mul_of_nonneg_right hs (by positivity)) ((mul_le_mul_of_nonneg_right his (by positivity)).trans_eq (one_mul _))
  have hh := sum_le_sum hrow
  rw [sum_const,Nat.card_Ico,show 2*H-H=H by omega,nsmul_eq_mul] at hh
  apply hh.trans
  calc
    _ ≤ x^p*(C*(2*x^p*x^(g/2)+x^(1-g/2))) := mul_le_mul_of_nonneg_right hf (by positivity)
    _ = C*(2*x^(p+p+g/2)+x^(p+(1-g/2))) := by rw [Real.rpow_add hxp (p+p) (g/2),Real.rpow_add hxp p p,Real.rpow_add hxp p (1-g/2)]; ring
    _ ≤ C*(2*x^(1-2*d)+x^(1-2*d)) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.rpow_le_rpow_of_exponent_le hx1; dsimp [p]; linarith
      · apply Real.rpow_le_rpow_of_exponent_le hx1; dsimp [p]; linarith
    _ = _ := by dsimp [C]; ring

private theorem hb_unweight_long {S A H g d x : ℝ} (hx : 1≤x) (hH : 0<H) (hd : 0<d)
    (hf : H≤x^(1-g+d)) (hS : 0≤S) (hb : min 1 (x^(1-g)/H)*S ≤ A*x^(1-3*d)) :
    S ≤ A*x^(1-2*d) := by
  have hp := zero_lt_one.trans_le hx
  have hl : x^(-d) ≤ min 1 (x^(1-g)/H) := by
    apply le_min (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith))
    apply (le_div_iff₀ hH).mpr
    exact (mul_le_mul_of_nonneg_left hf (by positivity : 0≤x^(-d))).trans_eq (by rw [←Real.rpow_add hp]; congr 1; ring)
  have hh := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hl hS).trans hb) (show 0≤x^d by positivity)
  calc
    S = x^d*(x^(-d)*S) := by rw [←mul_assoc,←Real.rpow_add hp]; simp
    _ ≤ _ := hh
    _ = _ := by rw [mul_left_comm,←Real.rpow_add hp]; congr 2; ring

private theorem hb_twist_large {g d : ℝ} (hg : 6/7<g) (hg' : g≤9/10) (hd : 0<d) (hmargin : 100*d≤27*g-23) :
    ∃ A R : ℝ, 0<A ∧ 16≤R ∧ ∀ {X r H M : ℕ}, R≤(X:ℝ)/2 → r ∈ Ioc (X/2) X →
      1≤H → (H:ℝ)≤((X:ℝ)/2)^(1-g+d) → ((max 1 M:ℕ):ℝ)≤((X:ℝ)/2)^(1-4*(1-g)-20*d) →
      ∀ (β : ℝ) (a : ℕ → ℂ), hbUnit X a → hbTwistNorm g X r H M β a ≤ A*((X:ℝ)/2)^(1-2*d) := by
  obtain ⟨C,R,hC,hR,hc⟩ := typeI_weighted_cutoff hg' hd hmargin
  let V := 3*(256+64/Real.sqrt (g*(1-g)))
  have hV : 0<V := by dsimp [V]; positivity
  refine ⟨max C V,R,hC.trans_le (le_max_left _ _),hR,?_⟩
  intro X r H M hX hr hH hf hm β a ha
  let x := (X:ℝ)/2
  have hx : 16≤x := hR.trans hX
  have hx1 : 1≤x := by linarith
  have hxpos := zero_lt_one.trans_le hx1
  have hxr : x≤(r:ℝ) := by
    have h : X < r*2 := by have := (mem_Ioc.mp hr).1; omega
    apply (div_le_iff₀ (by norm_num : 0<(2:ℝ))).mpr
    exact_mod_cast h.le
  have hrx : (r:ℝ)≤2*x := by rw [show 2*x=(X:ℝ) by dsimp [x]; ring]; exact_mod_cast (mem_Ioc.mp hr).2
  let c := fun m : ℕ => if m ∈ Icc 1 X then a m else 0
  have hcu (m : ℕ) : ‖c m‖≤1 := by dsimp only [c]; split_ifs with h; exact ha m h; simp
  by_cases hz : M=0
  · have h1x : (1:ℕ) ∈ Icc 1 X := by
      apply mem_Icc.mpr; refine ⟨le_rfl,?_⟩
      have hxr1 : (1:ℝ)≤X := by dsimp [x] at hx; linarith
      exact_mod_cast hxr1
    have hs := hb_twist_singleton (g := g) (d := d) (by linarith only [hg]) (by linarith) hd (by linarith) hx hxr hrx β hH hf
    apply le_trans _ (hs.trans (mul_le_mul_of_nonneg_right (show V≤ max C V from le_max_right _ _) (by positivity)))
    unfold hbTwistNorm
    simp only [hbOuterInterval,hz,ite_true,sum_singleton,Nat.cast_one,div_one,one_mul,norm_mul]
    exact sum_le_sum fun h _ => (mul_le_mul_of_nonneg_right (ha 1 h1x) (norm_nonneg _)).trans_eq (one_mul _)
  · have hm1 : 1≤M := Nat.one_le_iff_ne_zero.mpr hz
    have hI := hc (x := x) (α := 0) (β := β) (u := 0) (H := H) (M := M) (fun _ => (r:ℝ))
      hX (by norm_num) (by norm_num) hH (hf.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)))
      hm1 (by simpa only [max_eq_right hm1] using hm) (fun _ _ => ⟨hxr,hrx⟩) c hcu
    have hnorm : hbTwistNorm g X r H M β a=hbTwistNorm g X r H M β c := by
      unfold hbTwistNorm
      apply sum_congr rfl; intro h _
      congr 1
      apply sum_congr rfl; intro m hmem
      by_cases hmx : m ∈ Icc 1 X
      · simp only [c,ite_eq_left hmx]
      · have hm' : m ∈ Ioc M (2*M) := by simpa [hbOuterInterval,hz] using hmem
        have hpos : 1 ≤ m := hm1.trans (mem_Ioc.mp hm').1.le
        have hgt : X < m := by by_contra! h; exact hmx (mem_Icc.mpr ⟨hpos,h⟩)
        have hmm : 0<(m:ℝ) := by exact_mod_cast hpos
        have hh : (r:ℝ)/(m:ℝ)<1 := (div_lt_one hmm).mpr (by exact_mod_cast (mem_Ioc.mp hr).2.trans_lt hgt)
        have he : ⌊(r:ℝ)/(m:ℝ)⌋₊=0 := Nat.floor_eq_zero.mpr hh
        simp [he,c]
    rw [hnorm]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left C V) (by positivity))
    apply hb_unweight_long hx1 (by exact_mod_cast hH) hd hf (sum_nonneg fun _ _ => norm_nonneg _)
    simpa only [hbTwistNorm,hbOuterInterval,ite_eq_right hz,zero_mul,zero_add,add_zero,x] using hI

/-- On the long Type I range every original dyadic free bin, for both
admissible weights, has a uniform power saving. -/
theorem hb_long_free_cells {g d : ℝ} (hg : 6/7<g) (hg' : g≤9/10) (hd : 0<d) (hmargin : 100*d≤27*g-23) :
    ∃ A : ℝ, 0<A ∧ ∃ N : ℕ, ∀ X ≥ N, ∀ r ∈ Ioc (X/2) X, ∀ H : ℕ, 1≤H →
      (H:ℝ)≤((X:ℝ)+1)^(1-g+d/4) → ∀ M : ℕ, ((max 1 M:ℕ):ℝ)≤((X:ℝ)/2)^(1-4*(1-g)-20*d) →
      ∀ (e : ℕ) (a : ℕ → ℂ), hbUnit X a → ∀ w : Bool,
      hbCellNorm g X r H M a (hbFreeWeight e w) ≤ A*((X:ℝ)+1)^(1-d/2) := by
  obtain ⟨C,R,hC,hR,ht⟩ := hb_twist_large hg hg' hd hmargin
  have hsmall := (tendsto_rpow_atTop (show 0 < 3*d/4 by positivity)).eventually_ge_atTop 3
  obtain ⟨R',hR'⟩ := eventually_atTop.mp hsmall
  let u := 3*d/4
  have hu : 0<u := by dsimp [u]; positivity
  let V := (1+1/u)*(2+1/u)*C
  have hV : 0<V := by dsimp [V]; positivity
  refine ⟨V,hV,⌈2*max R R'⌉₊,?_⟩
  intro X hX r hr H hH hf M hm e a ha w
  let x := (X:ℝ)/2
  let Z := (X:ℝ)+1
  have hxR : max R R'≤x := by
    have h : (⌈2*max R R'⌉₊:ℝ) ≤ X := by exact_mod_cast hX
    dsimp [x]; linarith [Nat.le_ceil (2*max R R')]
  have hx16 := hR.trans ((le_max_left _ _).trans hxR)
  have hx1 : 1≤x := by linarith
  have hxp := zero_lt_one.trans_le hx1
  have hX1 : 1≤X := by exact_mod_cast (show (1:ℝ) ≤ X by dsimp [x] at hx16; linarith)
  have hZ1 : 1≤Z := by dsimp [Z]; linarith [Nat.cast_nonneg (α := ℝ) X]
  have hZp := zero_lt_one.trans_le hZ1
  have hf' : (H:ℝ)≤x^(1-g+d) := by
    have he : 0≤1-g+d/4 := by linarith
    have he1 : 1-g+d/4≤1 := by linarith
    have hle : Z≤3*x := by dsimp [Z,x]; dsimp [x] at hx16; linarith
    have h := hf.trans (Real.rpow_le_rpow hZp.le hle he)
    rw [Real.mul_rpow (by norm_num) hxp.le] at h
    apply h.trans
    have h3 := (Real.rpow_le_rpow_of_exponent_le (by norm_num: 1≤(3:ℝ)) he1).trans_eq (Real.rpow_one _)
    have h3' := h3.trans (hR' x ((le_max_right _ _).trans hxR))
    exact (mul_le_mul_of_nonneg_right h3' (by positivity)).trans_eq (by rw [←Real.rpow_add hxp]; congr 1; ring)
  have hc := hb_free_from_twists hX1 (mem_Ioc.mp hr).2 g a (show 0≤C*x^(1-2*d) by positivity)
    (fun β => ht ((le_max_left _ _).trans hxR) hr hH hf' hm β a ha) e w
  have hlog := Real.log_le_rpow_div hZp.le hu
  have h1 := Real.one_le_rpow hZ1 hu.le
  have hlogX := Real.log_le_log (show 0<(X:ℝ) by exact_mod_cast hX1) (show (X:ℝ)≤Z by dsimp [Z]; linarith)
  have ha1 : 1+Real.log X ≤ (1+1/u)*Z^u := by rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]; linarith
  have ha2 : 2+Real.log Z ≤ (2+1/u)*Z^u := by rw [add_mul,div_mul_eq_mul_div,one_mul]; linarith
  have hp := Real.rpow_le_rpow hxp.le (show x≤Z by dsimp [x,Z]; linarith [Nat.cast_nonneg (α := ℝ) X])
    (show 0≤1-2*d by linarith)
  have hpos := Real.log_nonneg hZ1
  apply hc.trans
  change (1+Real.log X)*(2+Real.log Z)*(C*x^(1-2*d)) ≤ V*Z^(1-d/2)
  calc
    _ ≤ ((1+1/u)*Z^u)*((2+1/u)*Z^u)*(C*Z^(1-2*d)) := by gcongr
    _ = _ := by
      dsimp only [V]; rw [show 1-d/2=u+u+(1-2*d) by dsimp [u]; ring,
        Real.rpow_add hZp (u+u) (1-2*d),Real.rpow_add hZp u u]; ring

end
end RivatSargos2001
