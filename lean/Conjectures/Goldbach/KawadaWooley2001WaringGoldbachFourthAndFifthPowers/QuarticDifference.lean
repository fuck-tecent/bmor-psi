import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticRanges

noncomputable section
open Finset MeasureTheory
open AnalyticNumberTheory.AdditiveNumberTheory
open AnalyticNumberTheory.ExponentialSums
open KawadaWooley.QuarticRanges

namespace KawadaWooley.QuarticDifference

private def atom (d : ℤ) (α : ℝ) : ℂ := AnalyticNumberTheory.AdditiveNumberTheory.e (α * (d:ℝ))

private theorem continuous_atom (d : ℤ) : Continuous (atom d) :=
  AnalyticNumberTheory.AdditiveNumberTheory.continuous_e.comp (continuous_id.mul continuous_const)

private theorem atom_add (m n : ℤ) (α : ℝ) : atom (m+n) α = atom m α * atom n α := by
  simp [atom, mul_add, AnalyticNumberTheory.AdditiveNumberTheory.e_add]

private theorem atom_sub (m n : ℤ) (α : ℝ) : atom (m-n) α = atom m α * star (atom n α) := by
  simp [atom, mul_sub, e_sub_eq_mul_neg]

private theorem weighted_normSq {ι : Type*} (B : Finset ι) (w : ι → ℂ) (φ : ι → ℤ) (α : ℝ) :
    ((‖genExpSum w φ B α‖^2 : ℝ) : ℂ) =
      ∑ b ∈ B ×ˢ B, (w b.1 * star (w b.2)) * atom (φ b.1 - φ b.2) α := by
  rw [hlWaring_vmv_norm_sq_eq_mul_star]
  simp only [genExpSum, star_sum, Finset.sum_mul_sum, Finset.sum_product, atom_sub, star_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold atom
  ring

/-- A tail with frequency diameter W has no squared-modulus Fourier coefficient beyond W. -/
theorem correlation_zero {ι : Type*} (B : Finset ι) (w : ι → ℂ) (φ : ι → ℤ) {W : ℝ}
    (hs : ∀ u ∈ B, ∀ v ∈ B, |((φ u - φ v : ℤ) : ℝ)| ≤ W) {d : ℤ} (hd : W < |(d:ℝ)|) :
    (∫ α in (0:ℝ)..1, AnalyticNumberTheory.AdditiveNumberTheory.e (α*(d:ℝ)) * ((‖genExpSum w φ B α‖^2 : ℝ) : ℂ)) = 0 := by
  classical
  change (∫ α in (0:ℝ)..1, atom d α * _) = 0
  have expand (α : ℝ) : atom d α * ((‖genExpSum w φ B α‖^2 : ℝ) : ℂ) =
      ∑ b ∈ B ×ˢ B, (w b.1 * star (w b.2)) * atom (d+(φ b.1 - φ b.2)) α := by
    rw [weighted_normSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [atom_add]
    ring
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro b hb
    have hz : d+(φ b.1-φ b.2) ≠ 0 := by
      intro he
      have ht : d = -(φ b.1-φ b.2) := by omega
      rw [ht, Int.cast_neg, abs_neg] at hd
      exact (not_lt_of_ge (hs _ (mem_product.mp hb).1 _ (mem_product.mp hb).2)) hd
    rw [intervalIntegral.integral_const_mul]
    simp only [atom, intervalIntegral_e_mul_int, ite_eq_right hz, mul_zero]
  · intro b _
    exact (continuous_const.mul (continuous_atom _)).intervalIntegrable _ _

private theorem dyadic_mem {P : ℝ} (hP : 0 ≤ P) {x : ℕ} (hx : x ∈ dyadic P) :
    P < (x:ℝ) ∧ (x:ℝ) ≤ 2*P := by
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hx
  exact ⟨Nat.lt_of_floor_lt hl, (Nat.le_floor_iff (by linarith : 0 ≤ 2*P)).mp hr⟩

private theorem quartic_spacing_pos {P x y : ℝ} (hp : 0 ≤ P) (hx : P ≤ x) (hxy : x ≤ y) :
    4 * P^3 * (y-x) ≤ y^4-x^4 := by
  have hy := hx.trans hxy
  have hx2 := pow_le_pow_left₀ hp hx 2
  have hy2 := pow_le_pow_left₀ hp hy 2
  have hm : (2*P)*(2*P^2) ≤ (y+x)*(y^2+x^2) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hxy)]

theorem quartic_spacing {P x y : ℝ} (hP : 0 ≤ P) (hx : P ≤ x) (hy : P ≤ y) :
    4*P^3*|x-y| ≤ |x^4-y^4| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y, abs_sub_comm (x^4), abs_of_nonneg (sub_nonneg.mpr h),
       abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hP.trans hx) h 4))]
    exact quartic_spacing_pos hP hx h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
       abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hP.trans hy) h 4))]
    exact quartic_spacing_pos hP hy h

/-- Vaughan's (2.2) cutoff for the outer quartic range with tail frequency span W. -/
def cutoff (P W : ℝ) : ℝ := min P (W/(4*P^3))

private def gap (p : ℕ × ℕ) : ℝ := |(p.1:ℝ) - (p.2:ℝ)|
private def diff (p : ℕ × ℕ) : ℤ := (p.1:ℤ)^4 - (p.2:ℤ)^4

theorem large_shift {P W : ℝ} (hP : 0 < P) {p : ℕ × ℕ}
    (hp : p ∈ dyadic P ×ˢ dyadic P) (hgap : cutoff P W < gap p) : W < |(diff p : ℝ)| := by
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨ha,ha'⟩ := dyadic_mem hP.le ha
  obtain ⟨hb,hb'⟩ := dyadic_mem hP.le hb
  have hs := quartic_spacing hP.le ha.le hb.le
  by_contra! h
  apply (not_le_of_gt hgap)
  apply le_min
  · apply abs_le.mpr
    constructor <;> linarith
  · apply (le_div_iff₀ (by positivity : 0 < 4*P^3)).mpr
    unfold diff at h
    push_cast at h
    unfold gap
    linarith

/-- Symmetrized short-shift version of Vaughan's G from (2.6). -/
def shortKernel (P W : ℝ) (α : ℝ) : ℂ :=
  ∑ p ∈ (dyadic P ×ˢ dyadic P).filter (fun p => p.1 ≠ p.2 ∧ gap p ≤ cutoff P W),
      atom (diff p) α

/-- The same signed shifts as in the symmetrized kernel, indexed by starting point and shift. -/
def shifts (P W : ℝ) : Finset (ℕ × ℤ) :=
  (dyadic P ×ˢ Finset.Icc (-⌊cutoff P W⌋) ⌊cutoff P W⌋).filter
    (fun z => z.2 ≠ 0 ∧ (z.1:ℤ) + z.2 ∈ (dyadic P).image (fun x : ℕ => (x:ℤ)))

/-- The degree-three polynomial in the starting point after one Weyl difference. -/
def cubicPhase (x h : ℤ) : ℤ := 4*h*x^3 + 6*h^2*x^2 + 4*h^3*x + h^4

private theorem mem_signed_range {H : ℝ} {h : ℤ} :
    h ∈ Finset.Icc (-⌊H⌋) ⌊H⌋ ↔ |(h:ℝ)| ≤ H := by
  rw [Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨hl,hu⟩
    have ha := Int.le_floor.mp (show -h ≤ ⌊H⌋ by omega)
    have hb := Int.le_floor.mp hu
    push_cast at ha
    exact ⟨by linarith,hb⟩
  · rintro ⟨hl,hu⟩
    have ha : -h ≤ ⌊H⌋ := Int.le_floor.mpr (by push_cast; linarith)
    exact ⟨by omega,Int.le_floor.mpr hu⟩

theorem kernel_eq_cubic (P W α : ℝ) :
    shortKernel P W α = ∑ z ∈ shifts P W, AnalyticNumberTheory.AdditiveNumberTheory.e (α * (cubicPhase (z.1:ℤ) z.2:ℝ)) := by
  classical
  unfold shortKernel shifts
  refine Finset.sum_nbij' (fun p : ℕ × ℕ => (p.2,(p.1:ℤ)-p.2))
    (fun z : ℕ × ℤ => (((z.1:ℤ)+z.2).toNat,z.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hp
    obtain ⟨hab,hn,hH⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hb,mem_signed_range.mpr ?_⟩,?_,?_⟩
    · simpa [gap] using hH
    · change (a:ℤ)-b ≠ 0
      change a ≠ b at hn
      omega
    · apply mem_image.mpr
      exact ⟨a,ha,by dsimp; ring⟩
  · rintro ⟨b,h⟩ hz
    obtain ⟨hz,hn,ht⟩ := mem_filter.mp hz
    obtain ⟨hb,hH⟩ := mem_product.mp hz
    obtain ⟨a,ha,he⟩ := mem_image.mp ht
    change (a:ℤ) = (b:ℤ)+h at he
    have hz' : ((b:ℤ)+h).toNat=a := by rw [← he]; simp
    change ((((b:ℤ)+h).toNat,b) : ℕ × ℕ) ∈ _
    rw [hz']
    refine mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,?_,?_⟩
    · intro hEq
      change a = b at hEq
      subst a
      exact hn (by dsimp; omega)
    · have hr := mem_signed_range.mp hH
      have he' : (a:ℝ)-(b:ℝ) = (h:ℝ) := by exact_mod_cast (show (a:ℤ)-b=h by omega)
      simpa [gap, he'] using hr
  · rintro ⟨a,b⟩ _
    simp
  · rintro ⟨b,h⟩ hz
    obtain ⟨a,_,he⟩ := mem_image.mp (mem_filter.mp hz).2.2
    change (a:ℤ) = (b:ℤ)+h at he
    change (b, (Int.ofNat (((b:ℤ)+h).toNat) - (b:ℤ))) = (b,h)
    rw [← he]
    simp only [Int.toNat_natCast, Prod.mk.injEq, true_and]
    change (a:ℤ)-b=h
    omega
  · rintro ⟨a,b⟩ _
    have hpoly : diff (a,b) = cubicPhase (b:ℤ) ((a:ℤ)-b) := by
      unfold diff cubicPhase
      dsimp
      ring
    exact congrArg (fun z : ℤ => AnalyticNumberTheory.AdditiveNumberTheory.e (α*(z:ℝ))) hpoly

/-- Vaughan's decomposition (2.1), (2.2), (2.8), with both orientations of the shift.
The diagonal is exact and the off-diagonal integral contains only short shifts. -/
theorem quartic_short_shift {ι : Type*} (B : Finset ι) (w : ι → ℂ) (φ : ι → ℤ) {P W : ℝ}
    (hP : 0 < P) (hs : ∀ u ∈ B, ∀ v ∈ B, |((φ u - φ v : ℤ) : ℝ)| ≤ W) :
    (∫ α in (0:ℝ)..1, ‖genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^4) (dyadic P) α *
      genExpSum w φ B α‖^2) =
    cardinality P * (∫ α in (0:ℝ)..1, ‖genExpSum w φ B α‖^2) +
    (∫ α in (0:ℝ)..1, shortKernel P W α * ((‖genExpSum w φ B α‖^2 : ℝ):ℂ)).re := by
  classical
  let A := dyadic P
  let S := A ×ˢ A
  let t := genExpSum w φ B
  let T := fun α : ℝ => ((‖t α‖^2 : ℝ) : ℂ)
  let c := fun p : ℕ × ℕ => ∫ α in (0:ℝ)..1, atom (diff p) α * T α
  have it (p : ℕ × ℕ) : IntervalIntegrable (fun α => atom (diff p) α * T α) volume 0 1 :=
    ((continuous_atom _).mul (Complex.continuous_ofReal.comp ((continuous_genExpSum _ _ _).norm.pow 2))).intervalIntegrable _ _
  have hpoint (α : ℝ) :
      ((‖genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^4) A α * t α‖^2:ℝ):ℂ) =
      ∑ p ∈ S, atom (diff p) α * T α := by
    rw [norm_mul, mul_pow, Complex.ofReal_mul, weighted_normSq]
    simp only [star_one, mul_one, one_mul, Finset.sum_mul]
    rfl
  have he : ((∫ α in (0:ℝ)..1, ‖genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^4) A α * t α‖^2 : ℝ):ℂ)
      = ∑ p ∈ S, c p := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpoint]
    exact intervalIntegral.integral_finsetSum fun p _ => it p
  let Q := fun p : ℕ × ℕ => p.1 ≠ p.2 ∧ gap p ≤ cutoff P W
  have hker : (∫ α in (0:ℝ)..1, shortKernel P W α * T α) = ∑ p ∈ S.filter Q, c p := by
    simp only [shortKernel, Finset.sum_mul]
    exact intervalIntegral.integral_finsetSum fun p _ => it p
  have hd : (∑ p ∈ S, if p.1 = p.2 then (∫ α in (0:ℝ)..1, T α) else 0) =
      (A.card:ℂ) * ∫ α in (0:ℝ)..1, T α := by
    unfold S
    rw [Finset.sum_product]
    simp
  have hc : (∑ p ∈ S, c p) = (A.card:ℂ) * (∫ α in (0:ℝ)..1, T α) +
      ∫ α in (0:ℝ)..1, shortKernel P W α * T α := by
    rw [← hd, hker, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases heq : p.1 = p.2
    · simp [heq, c, diff, atom]
    · by_cases hcut : gap p ≤ cutoff P W
      · simp [heq,hcut]
      · have hzero : c p = 0 := by
          unfold c T t atom
          exact correlation_zero B w φ hs (large_shift hP hp (lt_of_not_ge hcut))
        simp [heq, hcut, hzero]
  have hInt : (∫ α in (0:ℝ)..1, T α) = ((∫ α in (0:ℝ)..1, ‖t α‖^2 : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hInt] at hc
  have hf := congrArg Complex.re (he.trans hc)
  simpa [T, t, A, intervalIntegral.integral_ofReal, cardinality] using hf

def quarticSum (P : ℝ) := genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^4) (dyadic P)

private def tupleFrequency {r : ℕ} (v : Fin r → ℕ) : ℤ := ∑ i, (v i:ℤ)^4

private theorem product_expansion {r : ℕ} (Q : Fin r → ℝ) (α : ℝ) :
    (∏ i, quarticSum (Q i) α) = genExpSum (fun _ => 1) tupleFrequency
      (Fintype.piFinset (fun i => dyadic (Q i))) α := by
  simp only [quarticSum, genExpSum, one_mul, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← e_sum, ← Finset.mul_sum]
  simp [tupleFrequency]

private theorem tail_span {r : ℕ} (Q : Fin r → ℝ) {M : ℝ} (hQ : ∀ i, 0 ≤ Q i ∧ Q i ≤ M)
    (u : Fin r → ℕ) (hu : u ∈ Fintype.piFinset (fun i => dyadic (Q i))) :
    0 ≤ (tupleFrequency u:ℝ) ∧ (tupleFrequency u:ℝ) ≤ r*(2*M)^4 := by
  simp only [tupleFrequency, Int.cast_sum, Int.cast_pow, Int.cast_natCast]
  constructor
  · positivity
  · calc _ ≤ ∑ _ : Fin r, (2*M)^4 := by
           apply Finset.sum_le_sum
           intro i _
           have hi := (dyadic_mem (hQ i).1 (Fintype.mem_piFinset.mp hu i)).2
           exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [(hQ i).2]) 4
         _ = _ := by simp

private theorem continuous_kernel (P W : ℝ) : Continuous (shortKernel P W) :=
  continuous_finsetSum _ fun _ _ => continuous_atom _

/-- Splitting the short-shift mean value at an arbitrary system of major arcs,
as in Vaughan (2.15)–(2.16). The minor-arc input is only the displayed
pointwise estimate on the cubic kernel. -/
theorem kernel_arc_bound (P W : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (M : Set ℝ)
    (hM : MeasurableSet M) (hi : M ⊆ Set.Ioc 0 1) {L : ℝ} (hL : 0 ≤ L)
    (hminor : ∀ α ∈ Set.Ioc 0 1 \ M, ‖shortKernel P W α‖ ≤ L) :
    (∫ α in (0:ℝ)..1, shortKernel P W α * ((‖f α‖^2 : ℝ):ℂ)).re ≤
    L * (∫ α in (0:ℝ)..1, ‖f α‖^2) + ∫ α in M, ‖shortKernel P W α‖ * ‖f α‖^2 := by
  let T := fun α => ‖f α‖^2
  let F := fun α => ‖shortKernel P W α‖ * T α
  let m := Set.Ioc (0:ℝ) 1 \ M
  have ht : Continuous T := hf.norm.pow 2
  have hc : Continuous F := (continuous_kernel P W).norm.mul ht
  have hmi : m ⊆ Set.Ioc 0 1 := Set.sdiff_subset
  have hm : MeasurableSet m := measurableSet_Ioc.diff hM
  have iF : IntegrableOn F (Set.Ioc 0 1) := (hc.intervalIntegrable 0 1).1
  have iT : IntegrableOn T (Set.Ioc 0 1) := (ht.intervalIntegrable 0 1).1
  have hdecomp : (∫ α in Set.Ioc (0:ℝ) 1, F α) = (∫ α in M, F α) + ∫ α in m, F α := by
    have hu : M ∪ m = Set.Ioc 0 1 := by
      ext x
      change x ∈ M ∨ (x ∈ Set.Ioc 0 1 ∧ x ∉ M) ↔ x ∈ Set.Ioc 0 1
      constructor
      · rintro (h | ⟨h,_⟩)
        · exact hi h
        · exact h
      · intro h
        by_cases hx : x ∈ M
        · exact Or.inl hx
        · exact Or.inr ⟨h,hx⟩
    rw [← setIntegral_union disjoint_sdiff_self_right hm (iF.mono_set hi) (iF.mono_set hmi),hu]
  have hsmall : (∫ α in m, F α) ≤ L * ∫ α in Set.Ioc (0:ℝ) 1, T α := by
    calc
      _ ≤ ∫ α in m, L * T α := setIntegral_mono_on (iF.mono_set hmi)
        ((iT.mono_set hmi).const_mul L) hm (fun α hα => mul_le_mul_of_nonneg_right
          (hminor _ hα) (sq_nonneg _))
      _ = L * ∫ α in m, T α := integral_const_mul L T
      _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_mono_set iT
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hmi)) hL
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun α =>
    shortKernel P W α * ((‖f α‖^2:ℝ):ℂ)) (by norm_num : (0:ℝ) ≤ 1)
  have hn : (∫ α in (0:ℝ)..1, shortKernel P W α * ((‖f α‖^2:ℝ):ℂ)).re ≤
      ∫ α in Set.Ioc (0:ℝ) 1, F α := by
    apply (Complex.re_le_norm _).trans
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_norm, F, T,
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] using hnorm
  rw [hdecomp] at hn
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] at hn ⊢
  change _ ≤ L * (∫ α in Set.Ioc (0:ℝ) 1, T α) + ∫ α in M, F α
  linarith

/-- One differencing step on a product of quartic sums over unequal dyadic intervals. -/
theorem product_short_shift {r : ℕ} (Q : Fin r → ℝ) {P M : ℝ} (hP : 0 < P)
    (hQ : ∀ i, 0 ≤ Q i ∧ Q i ≤ M) :
    (∫ α in (0:ℝ)..1, ‖quarticSum P α * (∏ i, quarticSum (Q i) α)‖^2) =
    cardinality P * (∫ α in (0:ℝ)..1, ‖∏ i, quarticSum (Q i) α‖^2) +
    (∫ α in (0:ℝ)..1, shortKernel P (r*(2*M)^4) α *
      ((‖∏ i, quarticSum (Q i) α‖^2 : ℝ):ℂ)).re := by
  simp_rw [product_expansion]
  apply quartic_short_shift _ _ _ hP
  intro u hu v hv
  rw [Int.cast_sub, abs_le]
  obtain ⟨hu₀,hu₁⟩ := tail_span Q hQ u hu
  obtain ⟨hv₀,hv₁⟩ := tail_span Q hQ v hv
  constructor <;> linarith

/-- For a largest remaining scale P^μ the shift is O(P^(4μ-3)), as in Vaughan (2.2). -/
theorem cutoff_power {P : ℝ} (hP : 0 < P) (r : ℕ) (μ : ℝ) :
    cutoff P (r*(2*P^μ)^4) ≤ 4*r*P^(4*μ-3) := by
  apply (min_le_right _ _).trans_eq
  rw [Real.rpow_sub hP, mul_comm (4:ℝ) μ,
    show P^(μ*4) = (P^μ)^4 from Real.rpow_mul_natCast hP.le μ 4,
    show P^(3:ℝ) = P^(3:ℕ) by norm_num]
  field_simp
  ring

private def firstTailScales (P : ℝ) : Fin 6 → ℝ := ![
  size P 1, size P 2, size P 3, size P 4, size P 4, size P 4]

def firstTail (P α : ℝ) := fj P 1 α * fj P 2 α * fj P 3 α * fj P 4 α ^ 3

private theorem firstTail_eq (P α : ℝ) :
    (∏ i, quarticSum (firstTailScales P i) α) = firstTail P α := by
  simp [firstTailScales, firstTail, fj, quarticSum, Fin.prod_univ_succ]
  ring

/-- First differencing of the actual I₅ in (4.11). -/
theorem first_I5_step {P : ℝ} (hP : 1 ≤ P) :
    (∫ α in (0:ℝ)..1, ‖fj P 0 α * firstTail P α‖^2) =
    cardinality P * (∫ α in (0:ℝ)..1, ‖firstTail P α‖^2) +
    (∫ α in (0:ℝ)..1, shortKernel P (6*(2*size P 1)^4) α * ((‖firstTail P α‖^2 : ℝ):ℂ)).re := by
  have hsize (i : Fin 5) (hi : i ≠ 0) : 0 ≤ size P i ∧ size P i ≤ size P 1 := by
    refine ⟨(size_ge_one hP i).trans' zero_le_one, Real.rpow_le_rpow_of_exponent_le hP ?_⟩
    fin_cases i <;> norm_num [rangeExponent] at *
  have ht (i : Fin 6) : 0 ≤ firstTailScales P i ∧ firstTailScales P i ≤ size P 1 := by
    fin_cases i <;> dsimp [firstTailScales] <;> apply hsize <;> decide
  have h := product_short_shift (firstTailScales P) (show 0 < P by linarith) ht
  have h0 (α : ℝ) : fj P 0 α = quarticSum P α := by simp [fj, quarticSum, size, rangeExponent]
  simp only [h0]
  simpa only [firstTail_eq, Nat.cast_ofNat] using h

/-- The first leftover major-arc integral and the first minor-arc supremum
for the actual product from (4.11). -/
theorem first_I5_arc_bound {P L : ℝ} (hP : 1 ≤ P) (hL : 0 ≤ L) (M : Set ℝ)
    (hM : MeasurableSet M) (hi : M ⊆ Set.Ioc 0 1)
    (hminor : ∀ α ∈ Set.Ioc 0 1 \ M, ‖shortKernel P (6*(2*size P 1)^4) α‖ ≤ L) :
    (∫ α in (0:ℝ)..1, ‖fj P 0 α * firstTail P α‖^2) ≤
    (cardinality P + L) * (∫ α in (0:ℝ)..1, ‖firstTail P α‖^2) +
    ∫ α in M, ‖shortKernel P (6*(2*size P 1)^4) α‖ * ‖firstTail P α‖^2 := by
  have hc (i : Fin 5) : Continuous (fj P i) := continuous_genExpSum _ _ _
  have ht : Continuous (firstTail P) := (((hc 1).mul (hc 2)).mul (hc 3)).mul ((hc 4).pow 3)
  have h := kernel_arc_bound P (6*(2*size P 1)^4) (firstTail P) ht M hM hi hL hminor
  rw [first_I5_step hP]
  linarith only [h]

theorem first_I5_cutoff {P : ℝ} (hP : 0 < P) :
    cutoff P (6*(2*size P 1)^4) ≤ 24 * P^(1/4:ℝ) := by
  simpa [size,rangeExponent,show (4:ℝ)*(13/16)-3 = 1/4 by norm_num,
    show (4:ℝ)*6 = 24 by norm_num] using
    cutoff_power hP 6 (13/16)

end KawadaWooley.QuarticDifference
