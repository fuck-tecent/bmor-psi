import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjPoissonBasic

/- ProjLineRiemann -/
section SourceProjLineRiemann

namespace WangSieve.Line
open Finset RPoint
noncomputable section

variable {c x y : ℝ}

def poly (c x : ℝ) : ℝ :=
  x - (3*(1+c)/2)*x^2 + (1+3*c+c^2)*x^3 - ((1+9*c+9*c^2+c^3)/4)*x^4 +
  (3*c*(1+3*c+c^2)/5)*x^5 - (c^2*(1+c)/2)*x^6 + (c^3/7)*x^7

lemma poly_zero (c : ℝ) : poly c 0 = 0 := by simp [poly]

lemma poly_one (c : ℝ) : poly c 1 = rayIntegral c / 2 := by
  unfold poly rayIntegral
  ring

lemma deriv_poly (hc : 0 ≤ c) (hc' : c ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    HasDerivAt (poly c) (profile c x) x := by
  rw [profile,tent3_at hx hx',tent3_at (mul_nonneg hc hx)
    ((mul_le_of_le_one_left hx hc').trans hx')]
  have h := hasDerivAt_id' x
  have h₂ := h.sub ((h.pow 2).const_mul (3*(1+c)/2))
  have h₃ := h₂.add ((h.pow 3).const_mul (1+3*c+c^2))
  have h₄ := h₃.sub ((h.pow 4).const_mul ((1+9*c+9*c^2+c^3)/4))
  have h₅ := h₄.add ((h.pow 5).const_mul (3*c*(1+3*c+c^2)/5))
  have h₆ := h₅.sub ((h.pow 6).const_mul (c^2*(1+c)/2))
  have h₇ := h₆.add ((h.pow 7).const_mul (c^3/7))
  convert h₇ using 1
  · rfl
  norm_num
  ring

lemma poly_bounds (hc : 0 ≤ c) (hc' : c ≤ 1) (hx : 0 ≤ x) (hy : y ≤ 1) (h : x < y) :
    profile c y * (y-x) ≤ poly c y - poly c x ∧
    poly c y - poly c x ≤ profile c x * (y-x) := by
  have hd (t) (ht : t ∈ Set.Icc x y) :=
    deriv_poly hc hc' (hx.trans ht.1) (ht.2.trans hy)
  have hcont : ContinuousOn (poly c) (Set.Icc x y) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (poly c) (profile c) h hcont
    (fun t ht => hd t ⟨ht.1.le,ht.2.le⟩)
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he]
  exact ⟨mul_le_mul_of_nonneg_right (profile_mono hc (hx.trans ht.1.le) ht.2.le)
      (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_right (profile_mono hc hx ht.1.le) (sub_nonneg.mpr h.le)⟩

def primitive (c x : ℝ) : ℝ := poly c (min x 1)

lemma primitive_bounds (hc : 0 ≤ c) (hc' : c ≤ 1) (hx : 0 ≤ x) (h : x < y) :
    profile c y * (y-x) ≤ primitive c y - primitive c x ∧
    primitive c y - primitive c x ≤ profile c x * (y-x) := by
  unfold primitive
  rcases le_or_gt y 1 with hy|hy
  · rw [min_eq_left hy,min_eq_left (h.le.trans hy)]
    exact poly_bounds hc hc' hx hy h
  rw [min_eq_right hy.le,profile_zero hy.le,zero_mul]
  rcases le_or_gt 1 x with h₁|h₁
  · rw [min_eq_right h₁,profile_zero h₁,zero_mul,sub_self]
    exact ⟨le_rfl,le_rfl⟩
  rw [min_eq_left h₁.le]
  obtain ⟨hl,hr⟩ := poly_bounds hc hc' hx le_rfl h₁
  rw [profile_zero le_rfl,zero_mul] at hl
  exact ⟨hl,hr.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hy.le _) (profile_nonneg _ _))⟩

lemma sum_Icc_eq_range {R : Type} [AddCommMonoid R] (f : ℕ → R) (P : ℕ) :
    (∑ m ∈ Icc 1 P, f m) = ∑ m ∈ range P, f (m+1) := by
  rw [show Icc 1 P = Ico 1 (P+1) by ext m; rw [mem_Icc,mem_Ico]; omega,
    sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  exact sum_congr rfl fun m _ => congrArg f (Nat.add_comm _ _)

lemma profile_sums (hc : 0 ≤ c) (hc' : c ≤ 1) {D : ℝ} (hd : 0 < D) {P : ℕ} (hp : D ≤ P) :
    let S := ∑ m ∈ Icc 1 P, profile c (m/D)
    S ≤ D * (rayIntegral c / 2) ∧ D * (rayIntegral c / 2) ≤ 1 + S := by
  let F := fun m : ℕ => D * primitive c (m/D)
  let g := fun m : ℕ => profile c (m/D)
  have h (m : ℕ) :
      g (m+1) ≤ F (m+1)-F m ∧ F (m+1)-F m ≤ g m := by
    have hlt : (m:ℝ)/D < ((m+1:ℕ):ℝ)/D := by
      rw [div_lt_div_iff_of_pos_right hd]
      exact_mod_cast Nat.lt_succ_self _
    obtain ⟨h₁,h₂⟩ := primitive_bounds hc hc' (by positivity) hlt
    have hh (z : ℝ) : z * (((m+1:ℕ):ℝ)/D - (m:ℝ)/D) = z/D := by
      push_cast
      field_simp
      ring
    rw [hh] at h₁ h₂
    unfold F g
    rw [← mul_sub,mul_comm D]
    exact ⟨(div_le_iff₀ hd).mp h₁,(le_div_iff₀ hd).mp h₂⟩
  have hs := sum_le_sum (s:=range P) (fun m _ => (h m).1)
  have ht := sum_le_sum (s:=range P) (fun m _ => (h m).2)
  have he : F P - F 0 = D * (rayIntegral c / 2) := by
    unfold F primitive
    rw [min_eq_right ((one_le_div hd).mpr hp),Nat.cast_zero,zero_div,min_eq_left zero_le_one,
      poly_zero,poly_one,mul_zero,sub_zero]
  have hu : (∑ m ∈ range P, g m) = 1 + ∑ m ∈ range P, g (m+1) := by
    have hh := sum_range_succ g P
    rw [sum_range_succ'] at hh
    have hy : g P = 0 := profile_zero ((one_le_div hd).mpr hp) c
    have hz : g 0 = 1 := by simp [g]
    rw [hy,hz,add_zero,add_comm] at hh
    exact hh.symm
  rw [sum_range_sub,he] at hs ht
  rw [hu] at ht
  dsimp only
  rw [sum_Icc_eq_range]
  exact ⟨hs,ht⟩

end
end WangSieve.Line

end SourceProjLineRiemann

/- ProjLineDecay -/
section SourceProjLineDecay

namespace WangSieve
open Finset RPoint
open scoped Classical
noncomputable section

variable {P q M L e : ℕ} {W Z : ZMod P → ℝ} {u v : ZPoint}

lemma lineMass_eq (W Z : ZMod P → ℝ) (u : ZPoint) (e : ℕ) :
    lineMass W Z u e = 2 * ∑ m ∈ lineRange P u with e ∣ m,
      W (red P (timesZ m u)).1 * Z (red P (timesZ m u)).2 := by
  simp only [lineMass,timesZ,red,Int.cast_mul,Int.cast_natCast]

variable [NeZero P]

lemma LineWindow.even (hw : LineWindow M W) (x : ZMod P) : W (-x) = W x := by
  let G := fun a : ZMod P => ((M:ℝ)*tent3 ((M:ℝ)*(a.valMinAbs:ℝ)/P) : ℝ)
  have hg (a : ZMod P) : G (-a) = G a := by
    unfold G
    rw [← Window.freq_eq,Window.freq_neg,Window.freq_eq]
  have h (t : ZMod P) : (∑ a : ZMod P, (G a:ℂ) * ZMod.stdAddChar (t*a)) =
      (W (-t):ℂ) * P := by
    have he (y : ZMod P) : (∑ a, ZMod.stdAddChar (a*(y+t))) =
        if y = -t then (P:ℂ) else 0 := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar P),ZMod.card]
      simp [Nat.cast_ite,add_eq_zero_iff_eq_neg]
    unfold G
    simp_rw [← hw.spectrum,sum_mul,mul_assoc,← AddChar.map_add_eq_mul,← add_mul]
    rw [sum_comm]
    simp_rw [← mul_sum,mul_comm (_+t),he,mul_ite,mul_zero]
    rw [sum_ite_eq',ite_eq_left (mem_univ _)]
  have hP : (P:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ hP
  rw [← h]
  have h' := h (-x)
  rw [neg_neg] at h'
  rw [← h']
  refine Fintype.sum_equiv (Equiv.neg (ZMod P)) _ _ (fun a => ?_)
  simp [hg]

namespace Line

def weight (W Z : ZMod P → ℝ) (v : RPoint P) : ℝ := W v.1 * Z v.2

lemma weight_nonneg (hw : LineWindow M W) (hz : LineWindow L Z) (v : RPoint P) :
    0 ≤ weight W Z v := mul_nonneg (hw.bounds _).1 (hz.bounds _).1

lemma weight_upper (hw : LineWindow M W) (hz : LineWindow L Z) (v : RPoint P) :
    weight W Z v ≤ 100 :=
  (mul_le_mul (hw.bounds _).2 (hz.bounds _).2 (hz.bounds _).1 (by norm_num)).trans (by norm_num)

lemma weight_neg (hw : LineWindow M W) (hz : LineWindow L Z) (v : RPoint P) :
    weight W Z (-v) = weight W Z v := by
  simp only [weight,Prod.fst_neg,Prod.snd_neg,hw.even,hz.even]

lemma weight_decay (hw : LineWindow M W) (hz : LineWindow L Z) (v : RPoint P) :
    weight W Z v * (rayLength M L (center v))^2 ≤ 1000*((M:ℝ)*L)^2 := by
  let x := v.1
  let y := v.2
  have h (M L : ℕ) (W Z : ZMod P → ℝ) (hw : LineWindow M W) (hz : LineWindow L Z)
      (x y : ZMod P) :
      W x * Z y * ((L:ℝ)*|(x.valMinAbs:ℝ)|)^2 ≤ 1000*((M:ℝ)*L)^2 := by
    rw [mul_pow, sq_abs,show W x * Z y * ((L:ℝ)^2 * (x.valMinAbs:ℝ)^2) =
        W x * (x.valMinAbs:ℝ)^2 * Z y * (L:ℝ)^2 by ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (hw.decay x) (hz.bounds y).2
      (hz.bounds y).1 (by positivity)) (sq_nonneg _)).trans (le_of_eq (by ring))
  unfold weight rayLength center
  dsimp
  rcases le_total ((L:ℝ)*|(x.valMinAbs:ℝ)|) ((M:ℝ)*|(y.valMinAbs:ℝ)|) with he|he
  · rw [max_eq_right he,mul_comm (W _),mul_comm (M:ℝ) (L:ℝ)]
    exact h L M Z W hz hw y x
  · rw [max_eq_left he]
    exact h M L W Z hw hz x y

lemma line_weight_decay (hw : LineWindow M W) (hz : LineWindow L Z) {m : ℕ}
    (hm : m ∈ lineRange P u) (hv : 0 < rayLength M L u) :
    weight W Z (red P (timesZ m u)) ≤ 1000*((M:ℝ)*L/(m*rayLength M L u))^2 := by
  have h := weight_decay hw hz (red P (timesZ m u))
  have ht := (mem_filter.mp hm).2
  have hc : center (red P (timesZ m u)) = timesZ m u := by
    have := NeZero.pos P
    unfold centerBox at ht
    exact center_red (by omega)
  have hm0 := lineRange_pos P u m hm
  rw [hc,rayLength_timesZ] at h
  rw [div_pow,← mul_div_assoc]
  exact (le_div_iff₀ (by positivity)).mpr h

lemma invsq_sum (P : ℕ) : (∑ m ∈ Icc 1 P, 1/(m:ℝ)^2) ≤ 2 := by
  let f := fun m : ℕ => 2 / ((m:ℝ)+1)
  rw [sum_Icc_eq_range]
  calc
    _ ≤ ∑ m ∈ range P, (f m - f (m+1)) := by
      refine sum_le_sum fun m _ => ?_
      unfold f
      push_cast
      field_simp
      linarith [Nat.cast_nonneg (α:=ℝ) m]
    _ = f 0 - f P := sum_range_sub' _ _
    _ ≤ 2 := by
      have hf : 0 ≤ f P := by unfold f; positivity
      exact (sub_le_self _ hf).trans (by norm_num [f])

end Line
end
end WangSieve

end SourceProjLineDecay

/- ProjLineLarge -/
section SourceProjLineLarge

namespace WangSieve.Line
open Finset RPoint
open scoped Classical
noncomputable section

variable {P M L e : ℕ} {W Z : ZMod P → ℝ} {u : ZPoint}

lemma lineMass_reindex (W Z : ZMod P → ℝ) (e : ℕ) (u : ZPoint) :
    lineMass W Z u e =
      2 * ∑ k ∈ ((lineRange P u).filter fun m => e ∣ m).image (fun m => m/e),
        weight W Z (red P (timesZ ((e*k:ℕ):ℤ) u)) := by
  let S := (lineRange P u).filter (fun m => e ∣ m)
  have h (m) (hm : m ∈ S) := Nat.mul_div_cancel' (mem_filter.mp hm).2
  have hi : Set.InjOn (fun m => m/e) S := by
    intro m hm n hn he
    exact (h m hm).symm.trans ((congrArg (e * ·) he).trans (h n hn))
  rw [lineMass_eq,sum_image hi]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [h m hm,weight]

lemma reindex_info {k : ℕ} (hk : k ∈ ((lineRange P u).filter fun m => e ∣ m).image
    (fun m => m/e)) : k ∈ Icc 1 P ∧ e*k ∈ lineRange P u := by
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
  obtain ⟨hl,hd⟩ := mem_filter.mp hm
  rw [Nat.mul_div_cancel' hd]
  have hm0 := lineRange_pos P u m hl
  refine ⟨mem_Icc.mpr ⟨?_,(Nat.div_le_self _ _).trans (mem_Icc.mp (mem_filter.mp hl).1).2⟩,hl⟩
  exact Nat.pos_of_ne_zero (fun h => hm0.ne' ((Nat.mul_div_cancel' hd).symm.trans
    (by rw [h,mul_zero])))

variable [NeZero P]

lemma mass_estimate (hw : LineWindow M W) (hz : LineWindow L Z)
    (hv : 0 < rayLength M L u) :
    0 ≤ lineMass W Z u e ∧
      lineMass W Z u e ≤ 4000*((M:ℝ)*L/((e:ℝ)*rayLength M L u))^2 := by
  rw [lineMass_reindex]
  constructor
  · exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => weight_nonneg hw hz _)
  let B := 1000*((M:ℝ)*L/((e:ℝ)*rayLength M L u))^2
  let S := ((lineRange P u).filter fun m => e ∣ m).image (fun m => m/e)
  have hb : 0 ≤ B := by unfold B; positivity
  have hs : S ⊆ Icc 1 P := fun k hk => (reindex_info hk).1
  calc
    _ ≤ 2 * ∑ k ∈ S, B * (1 / (k:ℝ)^2) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) (by norm_num)
      apply (line_weight_decay hw hz (reindex_info hk).2 hv).trans
      have h : (↑(e*k:ℕ):ℝ)*rayLength M L u = ((e:ℝ)*rayLength M L u)*k := by
        push_cast
        ring
      rw [h,← div_div,div_pow]
      unfold B
      exact le_of_eq (by ring)
    _ ≤ 2 * ∑ k ∈ Icc 1 P, B * (1 / (k:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
        (fun k _ _ => by positivity)) (by norm_num)
    _ ≤ 2 * (B * 2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (invsq_sum P) hb)
        (by norm_num)
    _ = _ := by unfold B; ring

lemma large_step (hw : LineWindow M W) (hz : LineWindow L Z) (hv : 1 ≤ rayLength M L u)
    (he : 0 < e) (hlarge : (M:ℝ)*L ≤ 2*e*rayLength M L u) :
    |lineMass W Z u e - ((M:ℝ)*L / ((e:ℝ)*rayLength M L u)) * rayIntegral (rayRatio M L u)| ≤
      100000 * min 1 ((M:ℝ)*L / ((e:ℝ)*rayLength M L u)) := by
  let X := (M:ℝ)*L / ((e:ℝ)*rayLength M L u)
  have hv0 := zero_lt_one.trans_le hv
  have hx : 0 ≤ X := by unfold X; positivity
  have hx' : X ≤ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < (e:ℝ)*rayLength M L u)).mpr
    rwa [← mul_assoc]
  obtain ⟨h₁,h₂⟩ := rayRatio_bounds M L u
  obtain ⟨hi,hi'⟩ := rayIntegral_bounds h₁ h₂
  obtain ⟨h,h'⟩ := mass_estimate (e:=e) hw hz hv0
  have hm : 0 ≤ X*rayIntegral (rayRatio M L u) := mul_nonneg hx hi
  have hm' : X*rayIntegral (rayRatio M L u) ≤ X := mul_le_of_le_one_right hx hi'
  have hX : X^2 ≤ 2*X := by nlinarith only [hx,hx']
  change |lineMass W Z u e - X*rayIntegral (rayRatio M L u)| ≤ 100000 * min 1 X
  change lineMass W Z u e ≤ 4000*X^2 at h'
  rcases le_total 1 X with ht|ht
  · rw [min_eq_left ht]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [min_eq_right ht]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end WangSieve.Line

end SourceProjLineLarge

/- ProjLineGroup -/
section SourceProjLineGroup

namespace WangSieve.Line
open Finset RPoint
open scoped Classical
noncomputable section

variable {P M L e d : ℕ} {W Z : ZMod P → ℝ} {u v : ZPoint}

lemma det_timesZ (n : ℤ) (u v : ZPoint) : det (timesZ n u) v = n*det u v := by
  simp only [det,timesZ]
  ring

lemma det_timesZ_self (n : ℤ) (u : ZPoint) : det u (timesZ n u) = 0 := by
  simp only [det,timesZ]
  ring

lemma timesZ_neg (n : ℤ) (u : ZPoint) : timesZ (-n) u = -timesZ n u := by
  apply Prod.ext <;> simp [timesZ]

lemma red_timesZ_int (P : ℕ) (n : ℤ) (u : ZPoint) :
    red P (timesZ n u) = scaleP (n:ZMod P) (red P u) := by
  simp [timesZ,red,scaleP]

lemma red_timesZ_inj (P : ℕ) (hu : prim u) (n k : ℤ) :
    red P (timesZ n u) = red P (timesZ k u) ↔ (n:ZMod P) = (k:ZMod P) := by
  rw [red_timesZ_int,red_timesZ_int]
  exact (hu.red_primitive P).scalar_inj.eq_iff

lemma exists_timesZ_of_det_zero (hu : prim u) (h : det u v = 0) :
    ∃ n : ℤ, timesZ n u = v := by
  obtain ⟨r,s,hr⟩ := hu
  refine ⟨r*v.1+s*v.2,Prod.ext ?_ ?_⟩
  · change (r*v.1+s*v.2)*u.1 = v.1
    unfold det at h
    linear_combination v.1 * hr + s * h
  · change (r*v.1+s*v.2)*u.2 = v.2
    unfold det at h
    linear_combination v.2 * hr - r * h

lemma cast_mul_iff (h : P = e*d) (he : 0 < e) (n k : ℤ) :
    (↑((e:ℤ)*n):ZMod P) = (↑((e:ℤ)*k):ZMod P) ↔ (n:ZMod d) = (k:ZMod d) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,ZMod.intCast_eq_intCast_iff_dvd_sub,
    ← mul_sub,h,Int.natCast_mul,mul_dvd_mul_iff_left (by positivity : (e:ℤ) ≠ 0)]

def embed (P e : ℕ) (u : ZPoint) {d : ℕ} (k : ZMod d) : RPoint P :=
  red P (timesZ ((e:ℤ)*k.valMinAbs) u)

lemma embed_inj (h : P = e*d) (he : 0 < e) (hu : prim u) :
    Function.Injective (embed P e u (d:=d)) := by
  intro k t hkt
  rw [embed,embed,red_timesZ_inj P hu,cast_mul_iff h he,
    ZMod.coe_valMinAbs,ZMod.coe_valMinAbs] at hkt
  exact hkt

variable [NeZero d]

def groupLine (P e d : ℕ) [NeZero d] (u : ZPoint) : Finset (RPoint P) :=
  (univ : Finset (ZMod d)).image (embed P e u)

lemma mem_groupLine (h : P = e*d) (he : 0 < e) (hu : prim u) {v : RPoint P} :
    v ∈ groupLine P e d u ↔ ∃ n : ℤ, (e:ℤ) ∣ n ∧ red P (timesZ n u) = v := by
  constructor
  · intro hv
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    exact ⟨(e:ℤ)*k.valMinAbs,dvd_mul_right _ _,rfl⟩
  · rintro ⟨n,⟨k,rfl⟩,rfl⟩
    refine mem_image.mpr ⟨(k:ZMod d),mem_univ _,?_⟩
    rw [embed,red_timesZ_inj P hu,cast_mul_iff h he,ZMod.coe_valMinAbs]

lemma groupLine_dvd (h : P = e*d) (he : 0 < e) (hu : prim u) {n : ℤ}
    (hm : red P (timesZ n u) ∈ groupLine P e d u) : (e:ℤ) ∣ n := by
  obtain ⟨m,hd,heq⟩ := (mem_groupLine h he hu).mp hm
  rw [red_timesZ_inj P hu,ZMod.intCast_eq_intCast_iff_dvd_sub,h,Int.natCast_mul] at heq
  exact (dvd_sub_left hd).mp (dvd_trans (dvd_mul_right _ _) heq)

lemma groupLine_card (h : P = e*d) (he : 0 < e) (hu : prim u) :
    (groupLine P e d u).card = d := by
  rw [groupLine,card_image_of_injective _ (embed_inj h he hu),card_univ,ZMod.card]

variable [NeZero P]

lemma char_embed (h : P = e*d) (he : 0 < e) (u v : ZPoint) (k : ZMod d) :
    ZMod.stdAddChar (crossP (embed P e u k) (red P v)) =
      ZMod.stdAddChar (k * (det u v:ZMod d)) := by
  have he' : (e:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hd' : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hh : k * (det u v:ZMod d) = (↑(k.valMinAbs * det u v):ZMod d) := by
    rw [Int.cast_mul,ZMod.coe_valMinAbs]
  rw [embed,red_cross,det_timesZ,hh,
    ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
  congr 1
  rw [h]
  push_cast
  field_simp

def test (P e d : ℕ) [NeZero d] (u : ZPoint) (v : RPoint P) : ℂ :=
  if v ∈ groupLine P e d u then 1 else 0

lemma fft_test (h : P = e*d) (he : 0 < e) (hu : prim u) (v : ZPoint) :
    fft (test P e d u) (red P v) = if (d:ℤ) ∣ det u v then (d:ℂ) else 0 := by
  unfold fft test
  simp only [ite_mul,one_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,groupLine,
    sum_image (embed_inj h he hu).injOn]
  simp_rw [char_embed h he]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d),ZMod.card]
  simp [Nat.cast_ite,ZMod.intCast_zmod_eq_zero_iff_dvd]

end
end WangSieve.Line

end SourceProjLineGroup

/- ProjLineAxis -/
section SourceProjLineAxis

namespace WangSieve.Line
open Finset RPoint
open scoped Classical
noncomputable section

variable {P M L e d : ℕ} {W Z : ZMod P → ℝ} {u v : ZPoint} {B : Finset ℕ}

def axis (u : ZPoint) (B : Finset ℕ) : Finset ZPoint :=
  folded (B.image fun m : ℕ => timesZ m u)

lemma mem_axis :
    v ∈ axis u B ↔ ∃ n : ℤ, n.natAbs ∈ B ∧ timesZ n u = v := by
  rw [axis,mem_folded,mem_image,mem_image]
  constructor
  · rintro (⟨m,h,rfl⟩|⟨m,h,he⟩)
    · exact ⟨m,by simpa using h,rfl⟩
    · exact ⟨-(m:ℤ),by simpa using h,by rw [timesZ_neg,he,neg_neg]⟩
  · rintro ⟨n,h,rfl⟩
    rcases le_total 0 n with hn|hn
    · exact Or.inl ⟨n.natAbs,h,by rw [Int.natAbs_of_nonneg hn]⟩
    · exact Or.inr ⟨n.natAbs,h,by rw [show (n.natAbs:ℤ) = -n by omega,timesZ_neg]⟩

lemma axis_oriented (hu : oriented u) (hb : ∀ m ∈ B, 0 < m)
    (hv : v ∈ B.image fun m : ℕ => timesZ m u) : oriented v := by
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hv
  exact (oriented_times_iff (Int.natCast_pos.mpr (hb m hm))).mpr hu

lemma zero_not_axis (hu : oriented u) (hb : ∀ m ∈ B, 0 < m) : (0:ZPoint) ∉ axis u B := by
  rw [axis,mem_folded,neg_zero,or_self]
  exact fun h => (axis_oriented hu hb h).ne_zero rfl

lemma sum_axis (hu : prim u) (ho : oriented u) (hb : ∀ m ∈ B, 0 < m)
    (f : ZPoint → ℝ) (he : ∀ v, f (-v) = f v) :
    (∑ v ∈ axis u B, f v) = 2 * ∑ m ∈ B, f (timesZ m u) := by
  rw [axis,sum_folded f he (fun _ h => axis_oriented ho hb h),sum_image]
  exact fun m hm _ _ h => (hu.times_inj hu (hb m hm) h).2

lemma coeff_le_of_mem_dual (ho : oriented u) {n : ℤ}
    (h : timesZ n u ∈ dualBox P) : n.natAbs ≤ P := by
  rw [mem_dualBox,timesZ] at h
  simp only [Int.natAbs_mul] at h
  rcases ho with h₁|⟨_,h₁⟩
  · exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr h₁.ne')).trans h.2
  · exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr h₁.ne')).trans h.1

def shortAxis (P e : ℕ) (u : ZPoint) : Finset ZPoint :=
  axis u ((lineRange P u).filter (fun m => e ∣ m))

lemma mem_shortAxis (ho : oriented u) :
    v ∈ shortAxis P e u ↔ centerBox P v ∧
      ∃ n : ℤ, n ≠ 0 ∧ (e:ℤ) ∣ n ∧ timesZ n u = v := by
  rw [shortAxis,mem_axis]
  have hc (n : ℤ) : centerBox P (timesZ (n.natAbs:ℤ) u) ↔ centerBox P (timesZ n u) := by
    simp only [centerBox,timesZ,Int.natAbs_mul,Int.natAbs_natCast]
  constructor
  · rintro ⟨n,h,rfl⟩
    obtain ⟨hm,he⟩ := mem_filter.mp h
    exact ⟨(hc n).mp (mem_filter.mp hm).2,n,Int.natAbs_pos.mp (lineRange_pos P u _ hm),
      Int.natCast_dvd.mpr he,rfl⟩
  · rintro ⟨hc',n,hn,hd,rfl⟩
    have hb : timesZ n u ∈ dualBox P := by
      rw [mem_dualBox]
      unfold centerBox at hc'
      omega
    exact ⟨n,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Int.natAbs_pos.mpr hn,coeff_le_of_mem_dual ho hb⟩,(hc n).mpr hc'⟩,
      Int.natCast_dvd.mp hd⟩,rfl⟩

lemma axis_mem_zeroDet (hu : prim u) (ho : oriented u) (hv : v ∈ dualBox P)
    (hd : det u v = 0) :
    v ∈ insert 0 (axis u (Icc 1 P)) := by
  obtain ⟨n,rfl⟩ := exists_timesZ_of_det_zero hu hd
  rw [mem_insert,mem_axis]
  by_cases hn : n = 0
  · exact Or.inl (by rw [hn]; apply Prod.ext <;> simp [timesZ])
  exact Or.inr ⟨n,mem_Icc.mpr ⟨Int.natAbs_pos.mpr hn,coeff_le_of_mem_dual ho hv⟩,rfl⟩

lemma zeroDet_of_mem_axis (hv : v ∈ insert 0 (axis u B)) : det u v = 0 := by
  rcases mem_insert.mp hv with rfl|h
  · simp [det]
  obtain ⟨n,_,rfl⟩ := mem_axis.mp h
  exact det_timesZ_self _ _

lemma shortAxis_sum [NeZero P] (hw : LineWindow M W) (hz : LineWindow L Z)
    (hu : prim u) (ho : oriented u) (e : ℕ) :
    (∑ v ∈ (shortAxis P e u).image (red P), weight W Z v) = lineMass W Z u e := by
  have h (v) (hv : v ∈ shortAxis P e u) := ((mem_shortAxis ho).mp hv).1
  have hi : Set.InjOn (red P) (shortAxis P e u) :=
    fun v hv w hw => (h v hv).red_inj (h w hw)
  rw [sum_image hi,shortAxis,sum_axis hu ho,lineMass_eq]
  · rfl
  · exact fun m hm => lineRange_pos P u m (mem_filter.mp hm).1
  · exact fun v => by rw [red_neg,weight_neg hw hz]

end
end WangSieve.Line

end SourceProjLineAxis

/- ProjLineGeom -/
section SourceProjLineGeom

namespace WangSieve.Line
open Finset RPoint
open scoped Classical
noncomputable section

variable {P M L e d : ℕ} {W Z : ZMod P → ℝ} {u v : ZPoint}

lemma rayLength_nonneg (M L : ℕ) (u : ZPoint) : 0 ≤ rayLength M L u := by
  unfold rayLength
  positivity

lemma det_rayLength (M L : ℕ) (u v : ZPoint) :
    |(det u v:ℝ)| * ((M:ℝ)*L) ≤ 2 * rayLength M L u * rayLength M L v := by
  have h (x y : ZPoint) :
      |(x.1:ℝ) * (y.2:ℝ)| * ((M:ℝ)*L) ≤ rayLength M L x * rayLength M L y := by
    rw [abs_mul,show |(x.1:ℝ)| * |(y.2:ℝ)| * ((M:ℝ)*L) =
      (L:ℝ)*|(x.1:ℝ)| * ((M:ℝ)*|(y.2:ℝ)|) by ring]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (by positivity)
      (rayLength_nonneg _ _ _)
  rw [det,Int.cast_sub,Int.cast_mul,Int.cast_mul,mul_comm (u.2:ℝ)]
  apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans
  rw [add_mul,mul_assoc (2:ℝ),two_mul]
  exact add_le_add (h u v) ((h v u).trans (le_of_eq (mul_comm _ _)))

lemma modulus_le_det (hd : (d:ℤ) ∣ det u v) (hn : det u v ≠ 0) :
    (d:ℝ) ≤ |(det u v:ℝ)| := by
  rw [← Int.cast_abs,← Nat.cast_natAbs,Nat.cast_le]
  simpa using Int.natAbs_le_of_dvd_ne_zero hd hn

lemma area_lower (hm : 0 < M) (hl : 0 < L) : (1:ℝ) ≤ (M:ℝ)*L :=
  Nat.one_le_cast (α:=ℝ) |>.mpr (Nat.mul_pos hm hl) |>.trans (le_of_eq (Nat.cast_mul _ _))

lemma effective_size {T : ℝ} (hm : 0 < M) (hl : 0 < L)
    (hu : u ∈ rays T M L) (hP : (16 * ((M:ℝ)*L) * max 1 T)^4 ≤ P) :
    (16 * ((M:ℝ)*L) * rayLength M L u)^4 ≤ P := by
  have hh : u ∈ rays (max 1 T) M L := by
    have h (D : ℕ) (n : ℤ) (h : n ∈ Icc (-(⌊T/D⌋₊:ℤ)) (⌊T/D⌋₊:ℤ)) :
        n ∈ Icc (-(⌊max 1 T/D⌋₊:ℤ)) (⌊max 1 T/D⌋₊:ℤ) := by
      have hf := Nat.floor_mono (div_le_div_of_nonneg_right (le_max_right (1:ℝ) T)
        (Nat.cast_nonneg D))
      rw [mem_Icc] at *
      omega
    obtain ⟨ht,hf⟩ := mem_filter.mp hu
    obtain ⟨h₁,h₂⟩ := mem_product.mp ht
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h _ _ h₁,h _ _ h₂⟩,hf⟩
  have hv := ((mem_rays_iff (zero_le_one.trans (le_max_left _ _)) hm hl).mp hh).2.2
  have := rayLength_nonneg M L u
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hv (by positivity)) _).trans hP

lemma size_bounds {A V P : ℝ} (ha : 1 ≤ A) (hv : 1 ≤ V) (hp : (16*A*V)^4 ≤ P) :
    A ≤ P ∧ 1000*A^2*(4*V)^2 ≤ P := by
  have h : 1 ≤ (A*V)^2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le ha hv)
  have h₁ : 1000*A^2*(4*V)^2 ≤ P := by
    apply le_trans _ hp
    have hs : 0 ≤ (A*V)^2 * ((A*V)^2-1) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h)
    linarith only [hs,sq_nonneg (A*V)]
  have h₂ : A ≤ A*V := le_mul_of_one_le_right (zero_le_one.trans ha) hv
  have h₃ : A*V ≤ (A*V)^2 := le_self_pow₀ (one_le_mul_of_one_le_of_one_le ha hv) (by decide)
  exact ⟨h₂.trans (h₃.trans (le_trans (by linarith only [h]) h₁)),h₁⟩

lemma centerBox_of_small (hm : 0 < M) (hl : 0 < L) (h : 4*rayLength M L v < (P:ℝ)) :
    centerBox P v := by
  rw [rayLength_nat] at h
  have hh : 4*max (L*v.1.natAbs) (M*v.2.natAbs) < P := by exact_mod_cast h
  have h₁ := (Nat.le_mul_of_pos_left v.1.natAbs hl).trans (le_max_left _ (M*v.2.natAbs))
  have h₂ := (Nat.le_mul_of_pos_left v.2.natAbs hm).trans (le_max_right (L*v.1.natAbs) _)
  unfold centerBox
  omega

lemma small_det [NeZero P] (h : P = e*d)
    (hs : 2*(e:ℝ)*rayLength M L u < (M:ℝ)*L) (hd : (d:ℤ) ∣ det u v)
    (hw : dualWeight P M L v ≠ 0) : det u v = 0 := by
  by_contra hn
  have hp := NeZero.pos P
  have hd0 : 0 < d := Nat.pos_of_mul_pos_left (h ▸ hp : 0 < e*d)
  have hh := mul_lt_mul_of_pos_left hs (show (0:ℝ)<d by positivity)
  have h₁ := mul_le_mul_of_nonneg_right (modulus_le_det hd hn)
    (show (0:ℝ) ≤ (M:ℝ)*L by positivity)
  have h₂ := det_rayLength M L u v
  have h₃ := mul_le_mul_of_nonneg_left (dualWeight_rayLength hw).le
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (rayLength_nonneg M L u))
  rw [h,Nat.cast_mul] at h₃
  linarith only [hh,h₁,h₂,h₃]

end
end WangSieve.Line

end SourceProjLineGeom

/- ProjLineMain -/
section SourceProjLineMain

namespace WangSieve
open Finset RPoint
noncomputable section

variable {q m e M L : ℕ} {u : ZPoint}

lemma dualWeight_sum_bounds [NeZero q] (he : 0 < e) (hv : 1 ≤ rayLength M L u) :
    let S := ∑ m ∈ Icc 1 q, dualWeight q M L (timesZ (↑(e*m:ℕ)) u)
    let I := (q:ℝ)/((e:ℝ)*rayLength M L u) * (rayIntegral (rayRatio M L u)/2)
    S ≤ I ∧ I ≤ 1 + S := by
  let D := (q:ℝ)/((e:ℝ)*rayLength M L u)
  have hv0 : 0 < rayLength M L u := zero_lt_one.trans_le hv
  have hq := NeZero.pos q
  have hd : 0 < D := by unfold D; positivity
  have hp : D ≤ q := div_le_self (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.mpr he) hv)
  obtain ⟨hc,hc'⟩ := rayRatio_bounds M L u
  have h (m : ℕ) : dualWeight q M L (timesZ (↑(e*m:ℕ)) u) =
      Line.profile (rayRatio M L u) (m/D) := by
    rw [dualWeight_rayRatio q M L (e*m) u hv0,Line.profile]
    have h : (↑(e*m:ℕ):ℝ)*rayLength M L u/q = (m:ℝ)/D := by
      rw [Nat.cast_mul]
      unfold D
      field_simp
    rw [h]
  dsimp only
  simp_rw [h]
  exact Line.profile_sums hc hc' hd hp

lemma abs_dualWeight_sum [NeZero q] (hv : 1 ≤ rayLength M L u) :
    |1 + 2*(∑ m ∈ Icc 1 q, dualWeight q M L (timesZ m u)) -
      (q:ℝ)/rayLength M L u * rayIntegral (rayRatio M L u)| ≤ 1 := by
  have h := dualWeight_sum_bounds (q:=q) (e:=1) (by decide) hv
  simp only [one_mul,Nat.cast_one] at h
  exact abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩

end
end WangSieve

end SourceProjLineMain

/- ProjLinePoisson -/
section SourceProjLinePoisson

namespace WangSieve.Line
open Finset RPoint
open scoped Classical
noncomputable section

variable {P M L e d : ℕ} {W Z : ZMod P → ℝ} {u : ZPoint}

def sample (P M L : ℕ) (u : ZPoint) : ℝ :=
  1 + 2 * ∑ m ∈ Icc 1 P, dualWeight P M L (timesZ m u)

variable [NeZero P]

lemma sample_eq (h : P = e*d) (hm : 0 < M) (hl : 0 < L) (hu : prim u) (ho : oriented u)
    (hs : 2*(e:ℝ)*rayLength M L u < (M:ℝ)*L) :
    (∑ v ∈ dualBox P, if (d:ℤ) ∣ det u v then dualWeight P M L v else 0) =
      sample P M L u := by
  let f := fun v => if (d:ℤ) ∣ det u v then dualWeight P M L v else 0
  let S := insert 0 (axis u (Icc 1 P))
  have hf (v) (hv : f v ≠ 0) : (d:ℤ) ∣ det u v ∧ dualWeight P M L v ≠ 0 := by
    simpa [f] using hv
  have h₁ (v) (hv : f v ≠ 0) := dualWeight_mem_box hm hl (hf v hv).2
  have h₂ (v) (hv : f v ≠ 0) : v ∈ S :=
    axis_mem_zeroDet hu ho (h₁ v hv) (small_det h hs (hf v hv).1 (hf v hv).2)
  have hp (m : ℕ) (hm : m ∈ Icc 1 P) : 0 < m := (mem_Icc.mp hm).1
  rw [equal_sums_by_support f h₁ h₂]
  calc
    _ = ∑ v ∈ S, dualWeight P M L v := by
      refine sum_congr rfl fun v hv => ?_
      simp only [f,zeroDet_of_mem_axis hv,dvd_zero,ite_true]
    _ = _ := by
      unfold S sample
      rw [sum_insert (zero_not_axis ho hp),dualWeight_zero,
        sum_axis hu ho hp _ (dualWeight_neg P M L)]

variable [NeZero d]

def closed (W Z : ZMod P → ℝ) (e d : ℕ) [NeZero d] (u : ZPoint) : ℝ :=
  ∑ v ∈ groupLine P e d u, weight W Z v

lemma closed_eq_test (W Z : ZMod P → ℝ) (e d : ℕ) [NeZero d] (u : ZPoint) :
    (closed W Z e d u:ℂ) =
    ∑ v : RPoint P, (W v.1:ℂ) * (Z v.2:ℂ) * test P e d u (shrink (dvd_refl P) v) := by
  simp only [closed,weight,Complex.ofReal_sum,Complex.ofReal_mul,shrink_self,
    test,mul_ite,mul_one,mul_zero]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

lemma line_poisson (h : P = e*d) (he : 0 < e) (hm : 2 ≤ M) (hl : 2 ≤ L)
    (hu : prim u) (ho : oriented u) (hs : 2*(e:ℝ)*rayLength M L u < (M:ℝ)*L)
    (hw : LineWindow M W) (hz : LineWindow L Z) :
    closed W Z e d u = (M:ℝ)*L/((P:ℝ)*e) * sample P M L u := by
  have h₁ (v) : (dualWeight P M L v:ℂ) * fft (test P e d u) (red P v) =
      ((if (d:ℤ) ∣ det u v then dualWeight P M L v else 0:ℝ):ℂ) * (d:ℂ) := by
    rw [fft_test h he hu]
    split <;> simp
  apply Complex.ofReal_injective
  rw [closed_eq_test,finite_poisson (dvd_refl P) hm hl hw.spectrum hz.spectrum]
  simp_rw [h₁]
  rw [← sum_mul,← Complex.ofReal_sum,sample_eq h (by omega) (by omega) hu ho hs]
  have hP : (P:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have hE : (e:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hD : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  push_cast
  rw [show (P:ℂ) = (e:ℂ)*d by exact_mod_cast h]
  field_simp

lemma closed_estimate (h : P = e*d) (he : 0 < e) (hm : 2 ≤ M) (hl : 2 ≤ L)
    (hu : prim u) (ho : oriented u) (hs : 2*(e:ℝ)*rayLength M L u < (M:ℝ)*L)
    (hw : LineWindow M W) (hz : LineWindow L Z) (ha : (M:ℝ)*L ≤ P) :
    |closed W Z e d u - ((M:ℝ)*L / ((e:ℝ)*rayLength M L u)) * rayIntegral (rayRatio M L u)| ≤
      1 := by
  have hv := ho.rayLength_ge_one (by omega : 0 < M) (by omega : 0 < L)
  have hv0 := zero_lt_one.trans_le hv
  have hp := NeZero.pos P
  have hh : (M:ℝ)*L/((P:ℝ)*e) ≤ 1 := (div_le_one (by positivity)).mpr
    (ha.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr he)))
  have heq : (M:ℝ)*L / ((e:ℝ)*rayLength M L u) * rayIntegral (rayRatio M L u) =
      (M:ℝ)*L/((P:ℝ)*e) * ((P:ℝ)/rayLength M L u * rayIntegral (rayRatio M L u)) := by
    field_simp
  rw [line_poisson h he hm hl hu ho hs hw hz,heq,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (M:ℝ)*L/((P:ℝ)*e))]
  exact (mul_le_of_le_one_right (by positivity) (abs_dualWeight_sum hv)).trans hh

end
end WangSieve.Line

end SourceProjLinePoisson

/- ProjLineAlias -/
section SourceProjLineAlias

namespace WangSieve.Line
open Finset RPoint
open scoped Classical
noncomputable section

variable {P M L e d : ℕ} {W Z : ZMod P → ℝ} {u : ZPoint} [NeZero d]

lemma shortAxis_subset (h : P = e*d) (he : 0 < e) (hu : prim u) (ho : oriented u) :
    (shortAxis P e u).image (red P) ⊆ groupLine P e d u := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  obtain ⟨_,n,_,hn,rfl⟩ := (mem_shortAxis ho).mp hw
  exact (mem_groupLine h he hu).mpr ⟨n,hn,rfl⟩

lemma groupLine_cross (h : P = e*d) (he : 0 < e) (hu : prim u) {v : RPoint P}
    (hv : v ∈ groupLine P e d u) : (P:ℤ) ∣ det u (center v) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← red_cross,red_center]
  obtain ⟨n,_,rfl⟩ := (mem_groupLine h he hu).mp hv
  rw [red_cross,det_timesZ_self,Int.cast_zero]

lemma groupLine_short (h : P = e*d) (he : 0 < e) (hu : prim u) (ho : oriented u)
    {v : RPoint P} (hv : v ∈ groupLine P e d u) (hn : v ≠ 0)
    (hc : centerBox P (center v)) (hd : det u (center v) = 0) :
    v ∈ (shortAxis P e u).image (red P) := by
  refine mem_image.mpr ⟨center v,(mem_shortAxis ho).mpr ⟨hc,?_⟩,red_center _⟩
  obtain ⟨n,heq⟩ := exists_timesZ_of_det_zero hu hd
  refine ⟨n,?_,groupLine_dvd h he hu ?_,heq⟩
  · rintro rfl
    have e := congrArg (red P) heq
    rw [red_center] at e
    apply hn
    rw [← e]
    apply Prod.ext <;> simp [timesZ,red]
  · rwa [heq,red_center]

lemma alias_length (h : P = e*d) (he : 0 < e) (hm : 0 < M) (hl : 0 < L)
    (hu : prim u) (ho : oriented u) {v : RPoint P}
    (hv : v ∈ groupLine P e d u) (hn : v ≠ 0)
    (hs : v ∉ (shortAxis P e u).image (red P)) :
    (P:ℝ) ≤ 4 * rayLength M L u * rayLength M L (center v) := by
  have hv₁ := ho.rayLength_ge_one hm hl
  have hv₂ := rayLength_nonneg M L (center v)
  by_cases hd : det u (center v) = 0
  · have hg : ¬centerBox P (center v) :=
      fun hc => hs (groupLine_short h he hu ho hv hn hc hd)
    have ht : (P:ℝ) ≤ 4*rayLength M L (center v) :=
      le_of_not_gt fun hk => hg (centerBox_of_small hm hl hk)
    exact ht.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hv₁) hv₂)
  · have hh := modulus_le_det (groupLine_cross h he hu hv) hd
    have hb := le_mul_of_one_le_right (abs_nonneg (det u (center v):ℝ)) (area_lower hm hl)
    apply (hh.trans (hb.trans (det_rayLength M L u (center v)))).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (zero_le_one.trans hv₁)) hv₂

variable [NeZero P]

lemma alias_decay (h : P = e*d) (he : 0 < e) (hm : 0 < M) (hl : 0 < L)
    (hu : prim u) (ho : oriented u) (hw : LineWindow M W) (hz : LineWindow L Z)
    (hp : (16 * ((M:ℝ)*L) * rayLength M L u)^4 ≤ P)
    {v : RPoint P} (hv : v ∈ groupLine P e d u) (hn : v ≠ 0)
    (hs : v ∉ (shortAxis P e u).image (red P)) : weight W Z v ≤ 1/(P:ℝ) := by
  have hp0 : (0:ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have h₁ := alias_length h he hm hl hu ho hv hn hs
  have h₂ := (size_bounds (area_lower hm hl) (ho.rayLength_ge_one hm hl) hp).2
  have h₃ : weight W Z v * (P:ℝ)^2 ≤ P := calc
    _ ≤ weight W Z v * (4 * rayLength M L u * rayLength M L (center v))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0.le h₁ _) (weight_nonneg hw hz v)
    _ = weight W Z v * rayLength M L (center v)^2 * (4 * rayLength M L u)^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (weight_decay hw hz v) (sq_nonneg _)).trans h₂
  apply (le_div_iff₀ hp0).mpr
  apply (mul_le_mul_iff_left₀ hp0).mp
  simpa only [one_mul,mul_assoc,sq] using h₃

lemma closed_minus_mass (h : P = e*d) (he : 0 < e) (hm : 0 < M) (hl : 0 < L)
    (hu : prim u) (ho : oriented u) (hw : LineWindow M W) (hz : LineWindow L Z)
    (hp : (16 * ((M:ℝ)*L) * rayLength M L u)^4 ≤ P) :
    |closed W Z e d u - lineMass W Z u e| ≤ 101 := by
  let S := groupLine P e d u
  let B := (shortAxis P e u).image (red P)
  have hsub := shortAxis_subset h he hu ho
  have h₁ : (↑(S \ B).card:ℝ) ≤ P := by
    have ht : (S \ B).card ≤ d :=
      (card_le_card sdiff_subset).trans (groupLine_card h he hu).le
    exact Nat.cast_le.mpr (ht.trans (Nat.le_of_dvd (NeZero.pos P) ⟨e,h.trans (Nat.mul_comm _ _)⟩))
  have h₂ : ∑ v ∈ S \ B, weight W Z v ≤ 101 := calc
    _ ≤ ∑ v ∈ S \ B, ((if v = 0 then (100:ℝ) else 0) + 1/(P:ℝ)) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨hs,hb⟩ := mem_sdiff.mp hv
      by_cases hn : v = 0
      · rw [ite_eq_left hn]
        exact (weight_upper hw hz v).trans (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right hn,zero_add]
        exact alias_decay h he hm hl hu ho hw hz hp hs hn hb
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,mul_one_div]
      have h₃ := (div_le_one (Nat.cast_pos.mpr (NeZero.pos P) : (0:ℝ) < P)).mpr h₁
      split <;> linarith only [h₃]
  rw [closed,← shortAxis_sum hw hz hu ho,← sum_sdiff hsub,add_sub_cancel_right,
    abs_of_nonneg (sum_nonneg fun _ _ => weight_nonneg hw hz _)]
  exact h₂

end
end WangSieve.Line

end SourceProjLineAlias

/- ProjLine -/
section SourceProjLine

namespace WangSieve
open Finset RPoint Line
open scoped Classical

/-- A uniform one-dimensional mean-value estimate on each primitive ray.
The cubic-tent main term is shared by the original and Fourier sides. -/
theorem line_estimate : LineEstimate := by
  intro P M L e _ T W Z u hm hl he hp hu hw hz
  have hp0 := NeZero.pos P
  have he0 := Nat.pos_of_dvd_of_pos he hp0
  obtain ⟨hpr,ho⟩ := ray_facts hu
  have hm0 : 0 < M := by omega
  have hl0 : 0 < L := by omega
  have hv := ho.rayLength_ge_one hm0 hl0
  rcases lt_or_ge (2*(e:ℝ)*rayLength M L u) ((M:ℝ)*L) with hs|hs
  · obtain ⟨d,hd⟩ := he
    have hd0 := Nat.pos_of_mul_pos_left (hd ▸ hp0 : 0 < e*d)
    have : NeZero d := ⟨hd0.ne'⟩
    have hh := effective_size hm0 hl0 hu hp
    have ha := (size_bounds (area_lower hm0 hl0) hv hh).1
    have h₁ := closed_minus_mass hd he0 hm0 hl0 hpr ho hw hz hh
    have h₂ := closed_estimate hd he0 hm hl hpr ho hs hw hz ha
    have hv0 := zero_lt_one.trans_le hv
    have hr : 1 ≤ (M:ℝ)*L / ((e:ℝ)*rayLength M L u) := by
      apply (one_le_div (by positivity)).mpr
      linarith only [hs,mul_nonneg (Nat.cast_nonneg e) hv0.le]
    rw [min_eq_left hr,mul_one]
    rw [abs_sub_comm] at h₁
    exact (abs_sub_le _ (closed W Z e d u) _).trans
      ((add_le_add h₁ h₂).trans (by norm_num))
  · exact large_step hw hz hv he0 hs

end WangSieve

end SourceProjLine
