import Conjectures.ArxivProblems.MaxwellThree.Part018

section

noncomputable section

open Set
open scoped NNReal ENNReal

namespace MaxwellCausticExtremum.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
abbrev Weights := Fin 3 → ℝ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def mass (p : Weights) := p 0 + p 1 + p 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def X (s : ℝ) (p : Weights) := p 1 + s*p 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Y (h : ℝ) (p : Weights) := h*p 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def U (s : ℝ) (p : Weights) (i : Fin 3) :=
  X s p - mass p * (![0,1,s] : Weights) i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def V (h : ℝ) (p : Weights) (i : Fin 3) :=
  Y h p - mass p * (![0,0,h] : Weights) i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def R (s h : ℝ) (p : Weights) (i : Fin 3) := U s p i ^ 2 + V h p i ^ 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def W (s h : ℝ) (p : Weights) :=
  p 0*p 1 + p 0*p 2*(s^2+h^2) + p 1*p 2*((s-1)^2+h^2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def major (s h : ℝ) := 1 + h^2 + s^2 + (s-1)^2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linear_sq (a b x y : ℝ) :
    (a*x+b*y)^2 ≤ (a^2+b^2)*(x^2+y^2) := by
  nlinarith only [sq_nonneg (a*y-b*x)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem weight_bound (s h : ℝ) (p : Weights) (i j : Fin 3) (hne : i ≠ j) :
    (h*p j)^2 ≤ major s h * R s h p i := by
  let a : Weights := ![-h,h,0]
  let b : Weights := ![s-1,-s,1]
  have eq : h*p j = a j*U s p i + b j*V h p i := by
    fin_cases i <;> fin_cases j <;> first | contradiction |
      simp [a,b,U,V,X,Y,mass] <;> ring
  have hM : a j^2+b j^2 ≤ major s h := by
    fin_cases j <;> simp [a,b,major] <;> nlinarith [sq_nonneg h,sq_nonneg s,sq_nonneg (s-1)]
  rw [eq]
  exact (linear_sq ..).trans (mul_le_mul_of_nonneg_right hM (by positivity))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem product_bound (s h : ℝ) (p : Weights) (i : Fin 3) :
    |h^2*p (i+1)*p (i+2)| ≤ major s h * R s h p i := by
  have a := weight_bound s h p i (i+1) (by fin_cases i <;> decide)
  have b := weight_bound s h p i (i+2) (by fin_cases i <;> decide)
  apply abs_le.mpr
  constructor <;> nlinarith only [a,b,sq_nonneg (h*p (i+1)+h*p (i+2)),
    sq_nonneg (h*p (i+1)-h*p (i+2))]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def raw (s h : ℝ) (p : Weights) : Prop :=
  2*R s h p 0*R s h p 1*R s h p 2 ≤ 9*h^2*p 0*p 1*p 2*mass p*W s h p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def safe (s h : ℝ) (p : Weights) : Prop :=
  ∀ i : Fin 3, 2*R s h p (i+1)*R s h p (i+2) ≤
    9*|p i*mass p*W s h p| * major s h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem safe_of_raw {s h : ℝ} {p : Weights} (hr : ∀ i, 0 < R s h p i)
    (he : raw s h p) : safe s h p := by
  intro i
  apply le_of_mul_le_mul_right _ (hr i)
  calc
    _ = 2*R s h p 0*R s h p 1*R s h p 2 := by fin_cases i <;> dsimp <;> ring
    _ ≤ _ := he
    _ = 9*(p i*mass p*W s h p)*(h^2*p (i+1)*p (i+2)) := by fin_cases i <;> dsimp <;> ring
    _ ≤ |9*(p i*mass p*W s h p)*(h^2*p (i+1)*p (i+2))| := le_abs_self _
    _ = 9*|p i*mass p*W s h p| * |h^2*p (i+1)*p (i+2)| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 9)]
    _ ≤ 9*|p i*mass p*W s h p| * (major s h*R s h p i) :=
      mul_le_mul_of_nonneg_left (product_bound s h p i) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem at_infinity {s h : ℝ} {p : Weights} (hh : h ≠ 0) (hp : mass p = 0)
    (he : raw s h p) : ∀ i, p i = 0 := by
  simp [raw,R,U,V,hp] at he
  have hz : X s p ^ 2 + Y h p ^ 2 = 0 := by
    by_contra ne
    have pos : 0 < X s p ^ 2 + Y h p ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm ne)
    exact (not_lt_of_ge he) (by positivity)
  have hy : Y h p = 0 := by nlinarith [sq_nonneg (X s p),sq_nonneg (Y h p)]
  have hx : X s p = 0 := by nlinarith [sq_nonneg (X s p),sq_nonneg (Y h p)]
  have hc : p 2 = 0 := (mul_eq_zero.mp hy).resolve_left hh
  simp [X,hc] at hx
  simp [mass,hx,hc] at hp
  intro i
  fin_cases i <;> assumption

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem at_site {s h : ℝ} {p : Weights} {i : Fin 3} (hh : h ≠ 0)
    (ht : 0 < mass p) (he : safe s h p) : 0 < R s h p i := by
  by_contra! hn
  have hu : U s p i = 0 := by dsimp [R] at hn; nlinarith [sq_nonneg (V h p i)]
  have hv : V h p i = 0 := by dsimp [R] at hn; nlinarith [sq_nonneg (U s p i)]
  have others (j : Fin 3) (hnj : i ≠ j) : p j = 0 := by
    have hb := weight_bound s h p i j hnj
    simp [R,hu,hv] at hb
    exact hb.resolve_left hh
  have hW : W s h p = 0 := by
    fin_cases i
    · simp [W,others 1 (by decide),others 2 (by decide)]
    · simp [W,others 0 (by decide),others 2 (by decide)]
    · simp [W,others 0 (by decide),others 1 (by decide)]
  have ne (j : Fin 3) (hnj : i ≠ j) : 0 < R s h p j := by
    have hu' := sub_eq_zero.mp hu
    have hv' := sub_eq_zero.mp hv
    dsimp only [R,U,V]
    rw [hu',hv']
    fin_cases i <;> fin_cases j <;> first | contradiction |
      (simp; positivity)
  have hn' := he i
  rw [hW] at hn'
  simp at hn'
  exact (not_lt_of_ge hn') (by have := ne (i+1) (by fin_cases i <;> decide)
                               have := ne (i+2) (by fin_cases i <;> decide)
                               positivity)

end MaxwellCausticExtremum.Compact

namespace MaxwellCausticExtremum.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
abbrev Shape := ℝ × ℝ
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
abbrev State := Shape × Weights

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def size (p : Weights) := |p 0| + |p 1| + |p 2|

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem size_scale (k : ℝ) (p : Weights) : size (k • p) = |k| * size p := by
  simp [size,abs_mul,mul_add]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem size_bound (p : Weights) (i : Fin 3) : |p i| ≤ size p := by
  fin_cases i <;> dsimp [size] <;> linarith [abs_nonneg (p 0),abs_nonneg (p 1),abs_nonneg (p 2)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem mass_scale (k : ℝ) (p : Weights) : mass (k • p) = k*mass p := by
  simp [mass,mul_add]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem R_scale (s h k : ℝ) (p : Weights) (i : Fin 3) :
    R s h (k • p) i = k^2*R s h p i := by
  simp [R,U,V,X,Y,mass_scale]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem W_scale (s h k : ℝ) (p : Weights) : W s h (k • p) = k^2*W s h p := by
  simp [W]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem raw_scale {s h : ℝ} {p : Weights} (k : ℝ) (hr : raw s h p) :
    raw s h (k • p) := by
  unfold raw at *
  simp only [R_scale,W_scale,mass_scale,Pi.smul_apply,smul_eq_mul]
  linear_combination (norm := ring_nf) k^6 * hr
  exact le_rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def model (K : Set Shape) (sign : Weights) : Set State :=
  {z | z.1 ∈ K ∧ size z.2 = 1 ∧ 0 ≤ mass z.2 ∧
    (∀ i, 0 ≤ sign i*z.2 i) ∧ raw z.1.1 z.1.2 z.2 ∧ safe z.1.1 z.1.2 z.2}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem model_compact {K : Set Shape} (hc : IsCompact K) (sign : Weights) :
    IsCompact (model K sign) := by
  have closed : IsClosed (model K sign) := by
    simp only [model,raw,safe,ofPred_and,ofPred_forall]
    refine (hc.isClosed.preimage continuous_fst).inter ?_
    refine (isClosed_eq (by unfold size; fun_prop) continuous_const).inter ?_
    refine (isClosed_le continuous_const (by unfold mass; fun_prop)).inter ?_
    refine (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter ?_
    refine (isClosed_le ?_ ?_).inter ?_
    · dsimp [R,U,V,X,Y,mass]
      fun_prop
    · dsimp [W,mass]
      fun_prop
    · apply isClosed_iInter
      intro i
      apply isClosed_le
      · fin_cases i <;> dsimp [R,U,V,X,Y,mass] <;> fun_prop
      · dsimp [W,mass,major]
        fun_prop
  apply (hc.prod (isCompact_Icc (a := fun _ : Fin 3 => (-1 : ℝ)) (b := fun _ => (1:ℝ)))).of_isClosed_subset closed
  intro z hz
  refine ⟨hz.1, (fun i => ?_), (fun i => ?_)⟩
  all_goals have hb := size_bound z.2 i
            rw [hz.2.1] at hb
  · exact (abs_le.mp hb).1
  · exact (abs_le.mp hb).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem model_regular {K : Set Shape} {sign : Weights} {z : State}
    (hn : ∀ a ∈ K, a.2 ≠ 0) (hsgn : ∀ i, sign i ≠ 0) (hz : z ∈ model K sign) :
    0 < mass z.2 ∧ (∀ i, 0 < R z.1.1 z.1.2 z.2 i) ∧ ∀ i, 0 < sign i*z.2 i := by
  obtain ⟨hk,hs,ht,hsg,hr,he⟩ := hz
  have hm : 0 < mass z.2 := by
    apply lt_of_le_of_ne ht
    intro h
    have e := at_infinity (hn _ hk) h.symm hr
    simp [size,e] at hs
  have rad (i : Fin 3) := at_site (i := i) (hn _ hk) hm he
  refine ⟨hm,rad,fun i => lt_of_le_of_ne (hsg i) ?_⟩
  intro h
  have rhs : z.2 i ≠ 0 := by
    intro e
    have lt : 0 < 2*R z.1.1 z.1.2 z.2 0*R z.1.1 z.1.2 z.2 1*R z.1.1 z.1.2 z.2 2 := mul_pos (mul_pos (mul_pos (by norm_num) (rad 0)) (rad 1)) (rad 2)
    unfold raw at hr
    fin_cases i <;> dsimp at e <;> rw [e] at hr <;> simp at hr <;> linarith
  exact mul_ne_zero (hsgn i) rhs h.symm

end MaxwellCausticExtremum.Compact

namespace MaxwellCausticExtremum.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def sheet (K : Set Shape) (sign : Weights) : Set State :=
  {z | z.1 ∈ K ∧ mass z.2 = 1 ∧ (∀ i, 0 < sign i*z.2 i) ∧ raw z.1.1 z.1.2 z.2}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem positive_radii {s h : ℝ} {p : Weights} (hh : h ≠ 0)
    (nz : ∀ i, p i ≠ 0) (i : Fin 3) : 0 < R s h p i := by
  have b := weight_bound s h p i (i+1) (by fin_cases i <;> decide)
  have u := sq_pos_of_ne_zero (mul_ne_zero hh (nz (i+1)))
  exact pos_of_mul_pos_right (u.trans_le b) (by unfold major; positivity)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sheet_compact {K : Set Shape} (hc : IsCompact K) (hn : ∀ a ∈ K, a.2 ≠ 0)
    (sign : Weights) (hsgn : ∀ i, sign i ≠ 0) : IsCompact (sheet K sign) := by
  let f (z : State) : State := (z.1,(mass z.2)⁻¹ • z.2)
  have hf : ContinuousOn f (model K sign) := by
    intro z hz
    have hm := (model_regular hn hsgn hz).1.ne'
    exact continuousWithinAt_fst.prodMk
      (((show Continuous (fun w : State => mass w.2) by unfold mass; fun_prop).continuousWithinAt.inv₀ hm).smul
      continuousWithinAt_snd)
  have eq : f '' model K sign = sheet K sign := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨hm,_,hs⟩ := model_regular hn hsgn hw
      obtain ⟨hk,_,_,_,hr,_⟩ := hw
      refine ⟨hk,?_,?_,raw_scale _ hr⟩
      · simp [f,mass_scale,hm.ne']
      · intro i
        change 0 < sign i*((mass w.2)⁻¹*w.2 i)
        rw [mul_left_comm]
        exact mul_pos (inv_pos.mpr hm) (hs i)
    · rintro ⟨hk,hm,hsi,hr⟩
      have nz (i : Fin 3) : z.2 i ≠ 0 := right_ne_zero_of_mul (hsi i).ne'
      have hsz : 0 < size z.2 := (abs_pos.mpr (nz 0)).trans_le (size_bound _ _)
      let k := (size z.2)⁻¹
      have hp : 0 < k := inv_pos.mpr hsz
      let w : State := (z.1,k • z.2)
      have mw : mass w.2 = k := by simp [w,mass_scale,hm]
      have wr : raw w.1.1 w.1.2 w.2 := raw_scale k hr
      refine ⟨w,⟨hk,?_,mw.symm ▸ hp.le,?_,wr,safe_of_raw ?_ wr⟩,?_⟩
      · simp [w,size_scale,abs_of_pos hp,k,hsz.ne']
      · intro i
        change 0 ≤ sign i*(k*z.2 i)
        rw [mul_left_comm]
        exact (mul_pos hp (hsi i)).le
      · intro i
        exact positive_radii (hn _ hk) (fun j => mul_ne_zero hp.ne' (nz j)) i
      · refine Prod.ext ?_ ?_
        · rfl
        · change (mass w.2)⁻¹ • (k • z.2) = _
          rw [mw,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
  exact eq ▸ (model_compact hc sign).image_of_continuousOn hf

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def physical (z : State) : Shape × (ℝ × ℝ) := (z.1,X z.1.1 z.2,Y z.1.2 z.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical_sheet_compact {K : Set Shape} (hc : IsCompact K)
    (hn : ∀ a ∈ K, a.2 ≠ 0) (sign : Weights) (hsgn : ∀ i, sign i ≠ 0) :
    IsCompact (physical '' sheet K sign) :=
  (sheet_compact hc hn sign hsgn).image (by unfold physical X Y; fun_prop)

end MaxwellCausticExtremum.Compact

namespace MaxwellCausticExtremum.Compact

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def bary (s h x y : ℝ) : Weights := ![1-x+(s-1)*y/h,x-s*y/h,y/h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def distSq (s h x y : ℝ) : Weights := ![x^2+y^2,(x-1)^2+y^2,(x-s)^2+(y-h)^2]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem mass_bary (s h x y : ℝ) (hh : h ≠ 0) : mass (bary s h x y) = 1 := by
  simp [mass,bary]
  field_simp
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical_bary (s h x y : ℝ) (hh : h ≠ 0) :
    X s (bary s h x y) = x ∧ Y h (bary s h x y) = y := by
  constructor <;> simp [X,Y,bary]
  field_simp
  ring
  field_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bary_physical (s h : ℝ) (p : Weights) (ht : mass p = 1) (hh : h ≠ 0) :
    bary s h (X s p) (Y h p) = p := by
  funext i
  dsimp [mass] at ht
  fin_cases i <;> simp [bary,X,Y] <;> field_simp <;> nlinarith only [ht,congrArg (fun t : ℝ => h*t) ht]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem radii_physical (s h : ℝ) (p : Weights) (ht : mass p = 1) (i : Fin 3) :
    R s h p i = distSq s h (X s p) (Y h p) i := by
  fin_cases i <;> simp [R,U,V,distSq,ht]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem moment (s h : ℝ) (p : Weights) :
    (∑ i, p i*R s h p i) = mass p*W s h p := by
  simp [Fin.sum_univ_three,R,U,V,mass,W,X,Y]
  ring

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem compact_of_det_formula (J : ℝ → ℝ → ℝ → ℝ → ℝ)
    (formula : ∀ s h x y, h ≠ 0 → (∀ i, distSq s h x y i ≠ 0) →
      let l := bary s h x y
      let r := distSq s h x y
      J s h x y = 9*h^2*l 0*l 1*l 2*(∑ i, l i*r i)/(r 0*r 1*r 2)-2)
    {K : Set Shape} (hc : IsCompact K) (hn : ∀ a ∈ K, a.2 ≠ 0)
    (sign : Weights) (hsign : ∀ i, sign i ≠ 0) :
    IsCompact {z : Shape × (ℝ × ℝ) | z.1 ∈ K ∧
      (∀ i, 0 < sign i*bary z.1.1 z.1.2 z.2.1 z.2.2 i) ∧
      0 ≤ J z.1.1 z.1.2 z.2.1 z.2.2} := by
  have crit (s h : ℝ) (p : Weights) (hh : h ≠ 0) (hm : mass p = 1)
      (hz : ∀ i, 0 < sign i*p i) :
      0 ≤ J s h (X s p) (Y h p) ↔ raw s h p := by
    have hr := positive_radii (s := s) hh (fun i => right_ne_zero_of_mul (hz i).ne')
    have e := formula s h (X s p) (Y h p) hh (fun i => (radii_physical s h p hm i) ▸ (hr i).ne')
    dsimp only at e
    simp only [bary_physical s h p hm hh,← radii_physical s h p hm,moment] at e
    rw [e,sub_nonneg,le_div_iff₀ (mul_pos (mul_pos (hr 0) (hr 1)) (hr 2))]
    unfold raw
    ring_nf
  have eq : physical '' sheet K sign = {z : Shape × (ℝ × ℝ) | z.1 ∈ K ∧
      (∀ i, 0 < sign i*bary z.1.1 z.1.2 z.2.1 z.2.2 i) ∧
      0 ≤ J z.1.1 z.1.2 z.2.1 z.2.2} := by
    ext z
    constructor
    · rintro ⟨w,⟨hk,hm,hz,hr⟩,rfl⟩
      change w.1 ∈ K ∧ (∀ i, 0 < sign i*bary w.1.1 w.1.2 (X w.1.1 w.2) (Y w.1.2 w.2) i) ∧ _
      rw [bary_physical _ _ _ hm (hn _ hk)]
      exact ⟨hk,hz,(crit _ _ _ (hn _ hk) hm hz).mpr hr⟩
    · rintro ⟨hk,hz,hr⟩
      let p := bary z.1.1 z.1.2 z.2.1 z.2.2
      have hh := hn _ hk
      have hm := mass_bary z.1.1 _ z.2.1 z.2.2 hh
      obtain ⟨hx,hy⟩ := physical_bary z.1.1 _ z.2.1 z.2.2 hh
      refine ⟨(z.1,p),⟨hk,hm,hz,(crit _ _ p hh hm hz).mp ?_⟩,?_⟩
      · simpa only [p,hx,hy] using hr
      · exact Prod.ext rfl (Prod.ext hx hy)
  exact eq ▸ physical_sheet_compact hc hn sign hsign

end MaxwellCausticExtremum.Compact

end
end
