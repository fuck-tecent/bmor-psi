import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.EllRealDefs
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.EllScalingRatio

/- EllHeightDefs -/
section

/-! The subgroup of rational points with abscissa numerator coprime to the
parameter, and a height weighted by its cube root. -/

noncomputable section
namespace MixPow.Ell
open WeierstrassCurve

def good (n : ℕ) : AddSubgroup (EP (n:ℚ)) := by
  refine { carrier := {P | IsCoprime (ax P) (n:ℤ)}, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }
  · intro P Q hP hQ
    change IsCoprime (ax P) (n:ℤ) at hP
    change IsCoprime (ax Q) (n:ℤ) at hQ
    obtain ⟨k,_,_,_,he⟩ := primitive_pair P Q
    have he' := f2_coprime (B:=bx P) (D:=bx Q) hP hQ
    rw [he] at he'
    exact he'.of_mul_left_right.of_mul_left_left
  · change IsCoprime (ax (0 : EP (n:ℚ))) (n:ℤ)
    simpa [ax] using (isCoprime_one_left (x:=(n:ℤ)))
  · intro P hP
    change IsCoprime (ax (-P)) (n:ℤ)
    rw [show ax (-P) = ax P by simp [ax]]
    exact hP

def cubeScale (n : ℕ) : ℝ := (n:ℝ)^(1/3:ℝ)

def sz {n : ℕ} (P : EP (n:ℚ)) : ℝ := size (cubeScale n) (ax P) (bx P)

def height {n : ℕ} (P : good n) : ℝ := Real.log (sz P.val)

variable {n : ℕ}

theorem cubeScale_cube (n : ℕ) : cubeScale n ^ 3 = (n:ℝ) := by
  rw [cubeScale,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem cubeScale_pos (hn : 0 < n) : 0 < cubeScale n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

private theorem cubeScale_log (hn : 0 < n) : Real.log (cubeScale n) = Real.log n / 3 := by
  rw [cubeScale,Real.log_rpow (Nat.cast_pos.mpr hn)]
  ring

private theorem sz_zero (n : ℕ) : sz (0 : EP (n:ℚ)) = 1 := by
  simp [sz,size,ax,bx]

theorem height_zero (n : ℕ) : height (0 : good n) = 0 := by
  change Real.log (sz (0 : EP (n:ℚ))) = 0
  rw [sz_zero,Real.log_one]

private theorem sz_lower (hn : 0 < n) (P : EP (n:ℚ)) (hp : P ≠ 0) : cubeScale n ≤ sz P := by
  cases P with
  | zero => exact False.elim (hp rfl)
  | some x y h =>
    refine le_trans ?_ (le_max_right _ _)
    simp only [bx,Affine.Point.xRep_some,Matrix.cons_val_one,Matrix.cons_val_zero,
      Rat.num_one,one_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
    exact le_mul_of_one_le_right (cubeScale_pos hn).le (by exact_mod_cast x.den_pos)

theorem sz_pos (hn : 0 < n) (P : EP (n:ℚ)) : 0 < sz P := by
  rcases eq_or_ne P 0 with rfl | h
  · rw [sz_zero]; exact zero_lt_one
  · exact (cubeScale_pos hn).trans_le (sz_lower hn P h)

theorem height_lower (hn : 0 < n) (P : good n) (hp : P ≠ 0) :
    Real.log n / 3 ≤ height P := by
  rw [← cubeScale_log hn]
  exact Real.log_le_log (cubeScale_pos hn) (sz_lower hn _ (fun h => hp (Subtype.ext h)))

theorem point_mem {a b : ℕ} (hp : a.Coprime b) (he : a^2+b^3=n)
    (h : (mordell (n:ℚ)).Nonsingular (-(b:ℚ)) a) :
    Affine.Point.some _ _ h ∈ good n := by
  change IsCoprime (ax (Affine.Point.some _ _ h)) (n:ℤ)
  rw [Int.isCoprime_iff_nat_coprime]
  have hb : b.Coprime n := by
    rw [← he, pow_succ b 2, Nat.coprime_add_mul_right_right]
    exact (hp.pow_left _).symm
  simpa [ax] using hb

theorem point_height {a b : ℕ} (hn : 0 < n) (he : a^2+b^3=n)
    (h : (mordell (n:ℚ)).Nonsingular (-(b:ℚ)) a)
    (hmem : Affine.Point.some _ _ h ∈ good n) :
    height (n:=n) ⟨_,hmem⟩ = Real.log n / 3 := by
  have hb : (b:ℝ) ≤ cubeScale n := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (cubeScale_pos hn).le
    rw [cubeScale_cube]
    exact_mod_cast (by omega : b^3 ≤ n)
  change Real.log (sz (Affine.Point.some _ _ h)) = _
  rw [← cubeScale_log hn]
  congr 1
  simp [sz,size,ax,bx,max_eq_right hb]

end MixPow.Ell
end

end

/- EllReal -/
section

/-! Archimedean comparison of the biquadratic addition law and products
of two linear forms. Both comparisons follow by compactness after rescaling
the second coordinate of each input by the real cube root. -/

namespace MixPow.Ell
noncomputable section

private abbrev PairR := ℝ × ℝ

private theorem unit_pair (x : PairR) :
    ∃ z : PairR, ‖z‖ = 1 ∧ ‖x‖ • z = x := by
  by_cases h : x = 0
  · exact ⟨(1,0), by simp [Prod.norm_def], by simp [h]⟩
  have hx := norm_pos_iff.mpr h
  refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']
  · rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]

private theorem compare_homogeneous (d : ℕ) (f : PairR → PairR → ℝ)
    (hc : Continuous (fun z : PairR × PairR => f z.1 z.2))
    (hp : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → 0 < f x y)
    (hs : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ x y, f (a • x) (b • y) = a^d * b^d * f x y) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x y, ‖x‖^d * ‖y‖^d ≤ K * f x y ∧ f x y ≤ K * (‖x‖^d * ‖y‖^d) := by
  let S := Metric.sphere (0 : PairR) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hmem (z : PairR) : z ∈ S ↔ ‖z‖ = 1 := by rw [Metric.mem_sphere,dist_zero_right]
  obtain ⟨p,hp1,-⟩ := unit_pair 0
  have hne : (S ×ˢ S).Nonempty := ⟨(p,p), (hmem p).mpr hp1, (hmem p).mpr hp1⟩
  obtain ⟨u,hu,hmin⟩ := (hS.prod hS).exists_isMinOn hne hc.continuousOn
  obtain ⟨v,-,hmax⟩ := (hS.prod hS).exists_isMaxOn hne hc.continuousOn
  let K := max 1 (max (f u.1 u.2)⁻¹ (f v.1 v.2))
  have hk : 1 ≤ K := le_max_left _ _
  have hpos : 0 < f u.1 u.2 := hp _ _ ((hmem _).mp hu.1) ((hmem _).mp hu.2)
  have hlo : 1 ≤ K * f u.1 u.2 :=
    (inv_le_iff_one_le_mul₀ hpos).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hhi : f v.1 v.2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hk,?_⟩
  intro x y
  obtain ⟨z,hz,hxz⟩ := unit_pair x
  obtain ⟨w,hw,hyw⟩ := unit_pair y
  have hzw : (z,w) ∈ S ×ˢ S := ⟨(hmem _).mpr hz,(hmem _).mpr hw⟩
  have he : f x y = ‖x‖^d * ‖y‖^d * f z w := by
    simpa only [hxz,hyw] using hs ‖x‖ ‖y‖ (norm_nonneg _) (norm_nonneg _) z w
  rw [he, mul_left_comm K, mul_comm K (‖x‖^d * ‖y‖^d)]
  exact ⟨le_mul_of_one_le_right (by positivity)
    (hlo.trans (mul_le_mul_of_nonneg_left (hmin hzw) (zero_le_one.trans hk))),
    mul_le_mul_of_nonneg_left ((hmax hzw).trans hhi) (by positivity)⟩

private theorem qsize_pos {u v w : ℝ} (h : u = 0 → v = 0 → w = 0 → False) :
    0 < qsize 1 u v w := by
  by_contra! hz
  simp only [qsize,one_pow,one_mul,max_le_iff,abs_nonpos_iff] at hz
  exact h hz.1 hz.2.1 hz.2.2

private theorem product_nonzero {a b c d : ℝ} (hx : ‖(a,b)‖ = 1) (hy : ‖(c,d)‖ = 1)
    (hbd : b*d = 0) (he : a*d+b*c = 0) (hac : a*c = 0) : False := by
  have hbx : a = 0 → b ≠ 0 := fun ha hb => by simp [ha,hb,Prod.norm_def] at hx
  have hdy : c = 0 → d ≠ 0 := fun hc hd => by simp [hc,hd,Prod.norm_def] at hy
  rcases mul_eq_zero.mp hac with ha|hc
  · have hb := hbx ha
    have hd := (mul_eq_zero.mp hbd).resolve_left hb
    have hc : c = 0 := (mul_eq_zero.mp (by simpa [ha] using he : b*c = 0)).resolve_left hb
    exact hdy hc hd
  · have hd := hdy hc
    have hb := (mul_eq_zero.mp hbd).resolve_right hd
    have ha : a = 0 := (mul_eq_zero.mp (by simpa [hc] using he : a*d = 0)).resolve_right hd
    exact hbx ha hb

private theorem unit_coprime {a b : ℝ} (hx : ‖(a,b)‖ = 1) : IsCoprime a b := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => by simp [ha,hb,Prod.norm_def] at hx
    exact ⟨0,b⁻¹, by simp [hb]⟩
  · exact ⟨a⁻¹,0, by simp [ha]⟩

private theorem forms_nonzero {a b c d : ℝ} (hx : ‖(a,b)‖ = 1) (hy : ‖(c,d)‖ = 1)
    (h₀ : f0 a b c d = 0) (h₁ : f1 1 a b c d = 0) (h₂ : f2 1 a b c d = 0) : False := by
  have h := content_dvd_ring (n:=1) (unit_coprime hx) (unit_coprime hy)
    (by simp) (by simp) 0 (by rw [h₀]) (by rw [h₁]) (by rw [h₂])
  norm_num at h

private def formsNorm (x y : PairR) : ℝ :=
  qsize 1 (f0 x.1 x.2 y.1 y.2) (f1 1 x.1 x.2 y.1 y.2) (f2 1 x.1 x.2 y.1 y.2)

private def productNorm (x y : PairR) : ℝ :=
  qsize 1 (x.2*y.2) (x.1*y.2+x.2*y.1) (x.1*y.1)

private theorem forms_smul (a b : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) (x y : PairR) :
    formsNorm (a • x) (b • y) = a^2 * b^2 * formsNorm x y := by
  simp only [formsNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  conv => rhs; rw [← abs_of_nonneg (by positivity : 0 ≤ a^2*b^2), ← qsize_mul]
  unfold f0 f1 f2
  congr 1 <;> ring

private theorem product_smul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : PairR) :
    productNorm (a • x) (b • y) = a^1 * b^1 * productNorm x y := by
  simp only [productNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, pow_one]
  conv => rhs; rw [← abs_of_nonneg (mul_nonneg ha hb), ← qsize_mul]
  congr 1 <;> ring

private theorem rescale {R : ℝ} (hR : 0 ≤ R) (u v w : ℝ) :
    qsize 1 (R^2*u) (R*v) w = qsize R u v w := by
  simp only [qsize, one_pow, one_mul, abs_mul, abs_of_nonneg (sq_nonneg R), abs_of_nonneg hR]

private theorem size_norm {R : ℝ} (hR : 0 ≤ R) (a b : ℝ) :
    ‖(a,R*b)‖ = size R a b := by
  rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hR, size]

private theorem forms_scale {R : ℝ} (hR : 0 ≤ R) (a b c d : ℝ) :
    formsNorm (a,R*b) (c,R*d) = qsize R (f0 a b c d) (f1 (R^3) a b c d) (f2 (R^3) a b c d) := by
  rw [← rescale hR]
  simp only [formsNorm, f0, f1, f2]
  congr 1 <;> ring

private theorem product_scale {R : ℝ} (hR : 0 ≤ R) (a b c d : ℝ) :
    productNorm (a,R*b) (c,R*d) = qsize R (b*d) (a*d+b*c) (a*c) := by
  rw [← rescale hR]
  simp only [productNorm]
  congr 1 <;> ring

theorem real_forms :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {R n : ℝ}, 0 ≤ R → n = R^3 → ∀ A B C D : ℝ,
      let F := qsize R (f0 A B C D) (f1 n A B C D) (f2 n A B C D)
      size R A B ^ 2 * size R C D ^ 2 ≤ K * F ∧ F ≤ K * (size R A B ^ 2 * size R C D ^ 2) := by
  have hc : Continuous (fun z : PairR × PairR => formsNorm z.1 z.2) := by
    unfold formsNorm qsize f0 f1 f2
    fun_prop
  have hp : ∀ x y : PairR, ‖x‖ = 1 → ‖y‖ = 1 → 0 < formsNorm x y := by
    rintro ⟨a,b⟩ ⟨c,d⟩ hx hy
    exact qsize_pos (forms_nonzero hx hy)
  obtain ⟨K,hK,h⟩ := compare_homogeneous 2 formsNorm hc hp forms_smul
  refine ⟨K,hK,?_⟩
  intro R n hR hn A B C D
  subst n
  simpa only [size_norm hR, forms_scale hR] using h (A,R*B) (C,R*D)

theorem real_prod :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {R : ℝ}, 0 ≤ R → ∀ A B C D : ℝ,
      let F := qsize R (B*D) (A*D+B*C) (A*C)
      size R A B * size R C D ≤ K * F ∧ F ≤ K * (size R A B * size R C D) := by
  have hc : Continuous (fun z : PairR × PairR => productNorm z.1 z.2) := by
    unfold productNorm qsize
    fun_prop
  have hp : ∀ x y : PairR, ‖x‖ = 1 → ‖y‖ = 1 → 0 < productNorm x y := by
    rintro ⟨a,b⟩ ⟨c,d⟩ hx hy
    exact qsize_pos (product_nonzero hx hy)
  obtain ⟨K,hK,h⟩ := compare_homogeneous 1 productNorm hc hp product_smul
  refine ⟨K,hK,?_⟩
  intro R hR A B C D
  simpa only [pow_one, size_norm hR, product_scale hR] using h (A,R*B) (C,R*D)

end
end MixPow.Ell

end

/- EllHeight -/
section

/-! Uniformity in the Mordell parameter. The content and both real comparison
constants are bounded independently of the parameter. -/

namespace MixPow.Ell
open Real

private theorem factor_range {k : ℤ} (hk : k ≠ 0) (hd : k ∣ (36:ℤ)^2) :
    1 ≤ |(k:ℝ)| ∧ |(k:ℝ)| ≤ 1296 := by
  have hl : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
  have hu : k.natAbs ≤ 1296 := Nat.le_of_dvd (by decide) (by
    simpa using Int.natAbs_dvd_natAbs.mpr hd)
  rw [← Int.cast_abs,← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast And.intro hl hu

private theorem compare_logs {A B C D K J F G t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hK : 1 ≤ K) (hJ : 1 ≤ J) (ht : 1 ≤ t ∧ t ≤ 1296)
    (hF : A^2 * B^2 ≤ K * F ∧ F ≤ K * (A^2 * B^2))
    (hG : C * D ≤ J * G ∧ G ≤ J * (C * D)) (he : F = t * G) :
    |log C + log D - 2 * log A - 2 * log B| ≤ log (1296*K*J) := by
  have hK' := zero_lt_one.trans_le hK
  have hJ' := zero_lt_one.trans_le hJ
  have hg : 0 < G := pos_of_mul_pos_right ((mul_pos hC hD).trans_le hG.1) hJ'.le
  have hu : C*D ≤ 1296*K*J * (A^2*B^2) := by
    calc
      _ ≤ J * G := hG.1
      _ ≤ J * (t * G) := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hg.le ht.1) hJ'.le
      _ ≤ J * (K * (A^2 * B^2)) := by rw [← he]; exact mul_le_mul_of_nonneg_left hF.2 hJ'.le
      _ = 1*K*J * (A^2*B^2) := by ring
      _ ≤ _ := by gcongr; norm_num
  have hl : A^2*B^2 ≤ 1296*K*J * (C*D) := by
    calc
      _ ≤ K * F := hF.1
      _ = K * (t * G) := by rw [he]
      _ ≤ K * (1296 * (J * (C * D))) := by gcongr; exact ht.2; exact hG.2
      _ = _ := by ring
  have hu' := log_le_log (by positivity) hu
  have hl' := log_le_log (by positivity) hl
  have lhs : log (A^2*B^2) = 2 * log A + 2 * log B := by
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
    norm_num
  rw [log_mul hC.ne' hD.ne',log_mul (by positivity) (by positivity),lhs] at hu'
  rw [lhs,log_mul (by positivity) (by positivity),log_mul hC.ne' hD.ne'] at hl'
  exact abs_le.mpr ⟨by linarith only [hl'], by linarith only [hu']⟩

theorem height_law :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ}, 0 < n → ∀ P Q : good n,
      |height (P+Q) + height (P-Q) - 2 * height P - 2 * height Q| ≤ K := by
  obtain ⟨K,hK,hF⟩ := real_forms
  obtain ⟨J,hJ,hG⟩ := real_prod
  refine ⟨log (1296*K*J),log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hK) hJ),?_⟩
  intro n hn P Q
  obtain ⟨k,hk,h0,h1,h2⟩ := primitive_pair P.val Q.val
  have hd := content_dvd (n:=(n:ℤ)) (ab_primitive P.val) (ab_primitive Q.val)
    P.property Q.property k ⟨_,h0⟩ ⟨_,h1⟩ ⟨_,h2⟩
  have hs := (cubeScale_pos hn).le
  refine compare_logs (sz_pos hn P.val) (sz_pos hn Q.val)
    (sz_pos hn (P.val + Q.val)) (sz_pos hn (P.val - Q.val)) hK hJ (factor_range hk hd)
    (hF hs (cubeScale_cube n).symm (ax P.val) (bx P.val) (ax Q.val) (bx Q.val))
    (hG hs (ax (P.val + Q.val)) (bx (P.val + Q.val))
      (ax (P.val - Q.val)) (bx (P.val - Q.val))) ?_
  rw [← qsize_mul]
  unfold f0 f1 f2 at *
  congr 1
  · exact_mod_cast h0
  · exact_mod_cast h1
  · exact_mod_cast h2

end MixPow.Ell

end

/- EllIndependent -/
section

/-! Integer independence of all three rational points and regular
coordinates for every nonzero integer combination. -/

namespace MixPow.Ell
open Filter WeierstrassCurve.Affine
noncomputable section

theorem independent : ∀ᶠ n : ℕ in atTop, ∀ (a b : Slot → ℕ) (h : Rep n a b)
    (u : Slot → ℤ), u ≠ 0 → (∑ i, u i • RP h i) ≠ 0 := by
  obtain ⟨C,hC,hlaw⟩ := height_law
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    hlog.eventually (eventually_gt_atTop (6*C))] with n hn hL
  intro a b h u hu
  have hmem (i : Slot) : RP h i ∈ good n := point_mem (h.cop i) (h.eqn i) (RP_ns h i)
  let P (i : Slot) : good n := ⟨RP h i,hmem i⟩
  have hheight (i : Slot) : height (P i) = Real.log n / 3 :=
    point_height hn (h.eqn i) (RP_ns h i) (hmem i)
  have hpair (i j : Slot) (hne : i ≠ j) : P i + P j ≠ 0 ∧ P i - P j ≠ 0 :=
    ⟨fun he => (RP_pair h i j hne).1 (congrArg (good n).subtype he),
      fun he => (RP_pair h i j hne).2 (congrArg (good n).subtype he)⟩
  have hs (i : Slot) (X : good n) (hx : X = P i ∨ X = -P i) :
      (X : EP (n:ℚ)) = RP h i ∨ (X : EP (n:ℚ)) = -RP h i := by
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have htri (X Y Z : good n) (hX : X = P 0 ∨ X = -P 0)
      (hY : Y = P 1 ∨ Y = -P 1) (hZ : Z = P 2 ∨ Z = -P 2) :
      X + Y + Z ≠ 0 := fun he =>
    RP_tri h X Y Z (hs _ X hX) (hs _ Y hY) (hs _ Z hZ) (congrArg (good n).subtype he)
  have hlarge : 2*C < Real.log n / 3 := by linarith
  have hi := repulsion_of_two height P hC hlarge (height_zero n) (hlaw hn)
    (height_lower hn) hheight hpair htri u hu
  intro he
  apply hi
  apply (good n).subtype_injective
  rw [map_sum, map_zero]
  simp only [map_zsmul]
  exact he

theorem sum_finite : ∀ᶠ n : ℕ in atTop, ∀ (a b : Slot → ℕ) (h : Rep n a b)
    (u : Slot → ℤ), u ≠ 0 →
    ∃ (x y : ℚ) (hn : (mordell (n:ℚ)).Nonsingular x y),
      x ≠ 0 ∧ y ≠ 0 ∧ (∑ i, u i • RP h i) = Point.some x y hn := by
  filter_upwards [independent] with n hi
  intro a b h
  exact sum_finite_of (hi a b h)

end
end MixPow.Ell

end

/- EllScaling -/
section

/-! For every sufficiently large n and every nonzero integer triple, the
normalized sum has both coordinates nonzero. Equality of two such sums pins
down the sixth-power class of n. -/

namespace MixPow.Ell
open WeierstrassCurve.Affine Filter
noncomputable section

theorem norm_sum_finite :
    ∀ᶠ n : ℕ in atTop, ∀ (a b : Slot → ℕ) (h : Rep n a b) (t : ℂ) (ht : t^6 = (n:ℂ))
      (u : Slot → ℤ), u ≠ 0 → ∃ x y : ℚ, x ≠ 0 ∧ y ≠ 0 ∧
        ∃ hn : (mordell (1:ℂ)).Nonsingular ((x:ℂ)/t^2) ((y:ℂ)/t^3),
          (∑ i, u i • NP h t ht i) = Point.some _ _ hn := by
  filter_upwards [sum_finite] with n hn
  intro a b h t ht u hu
  exact norm_sum_finite_of h t ht u (hn a b h u hu)

theorem norm_sum_eq_threshold :
    ∃ N : ℕ, ∀ {n n' : ℕ}, N ≤ n → N ≤ n' →
      ∀ {a b a' b' : Slot → ℕ} (h : Rep n a b) (h' : Rep n' a' b')
        {t t' : ℂ} (ht : t^6 = (n:ℂ)) (ht' : t'^6 = (n':ℂ))
        {u u' : Slot → ℤ}, u ≠ 0 → u' ≠ 0 →
        (∑ i, u i • NP h t ht i) = (∑ i, u' i • NP h' t' ht' i) →
        ∃ q : ℚ, q^6 * n = n' := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 norm_sum_finite
  refine ⟨N,?_⟩
  intro n n' hn hn' a b a' b' h h' t t' ht ht' u u' hu hu' he
  exact norm_sum_eq_of ht ht' (root_ne_zero h ht) (root_ne_zero h' ht')
    (hN n hn a b h t ht u hu) (hN n' hn' a' b' h' t' ht' u' hu') he

theorem norm_sum_eq :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ n' : ℕ in atTop,
      ∀ {a b a' b' : Slot → ℕ} (h : Rep n a b) (h' : Rep n' a' b')
        {t t' : ℂ} (ht : t^6 = (n:ℂ)) (ht' : t'^6 = (n':ℂ))
        {u : Slot → ℤ}, u ≠ 0 →
        (∑ i, u i • NP h t ht i) = (∑ i, u i • NP h' t' ht' i) →
        ∃ q : ℚ, q^6 * n = n' := by
  obtain ⟨N,hN⟩ := norm_sum_eq_threshold
  filter_upwards [eventually_ge_atTop N] with n hn
  filter_upwards [eventually_ge_atTop N] with n' hn'
  intro a b a' b' h h' t t' ht ht' u hu he
  exact hN hn hn' h h' ht ht' hu hu he

end
end MixPow.Ell

end
