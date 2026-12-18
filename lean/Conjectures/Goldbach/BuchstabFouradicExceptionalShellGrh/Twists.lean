import Conjectures.Goldbach.BuchstabFouradicExceptionalShellGrh.Nested

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real GoldbachDensityCircle AddCircle
open scoped Topology
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def S (Z : ℝ) := √(√Z)
def cap (Z : ℝ) := 23/10*√Z
def height (Z : ℝ) (q : ℕ) (b : ℝ) := (q:ℝ)*Z*|b|
def localError (Z : ℝ) (i : ℕ × ℕ) (b : ℝ) :=
  ‖F Z ((b + arcCenter i:ℝ):AddCircle (1:ℝ)) - majorProfile Z i.1 b‖

/-- A sufficient rational approximation estimate in the source normalization.
    The numerical hypotheses here are not consequences of the qualitative bound. -/
def Envelope (Z : ℝ) :=
  ∀ (i : ℕ × ℕ) (b : ℝ), 0 < i.1 → i.2.Coprime i.1 →
    (i.1:ℝ) ≤ cap Z → height Z i.1 b ≤ √Z/(23/10) →
      localError Z i b ≤ 777/1000*T Z ∧
      localError Z i b * S Z ≤
        (52/100*√(i.1:ℝ) + 118/100*√(height Z i.1 b) + 1/2000*S Z)*T Z

lemma S_lower {Z : ℝ} (hz : Large Z) : 38000 ≤ S Z :=
  (show (38000:ℝ) ≤ outer Z from by exact_mod_cast outer_min hz).trans (outer_max _)

lemma S_pos {Z : ℝ} (hz : Large Z) : 0 < S Z := lt_of_lt_of_le (by norm_num) (S_lower hz)

lemma T_nonneg {Z : ℝ} (hz : Large Z) : 0 ≤ T Z :=
  mul_nonneg (sqrt_nonneg _) (log_nonneg (large_one hz))

lemma T_factor {Z : ℝ} (hz : Large Z) : T Z * S Z = Z * log Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  rw [T,Real.sqrt_mul hp.le]
  unfold S
  calc
    _ = √Z * (√(√Z)*√(√Z)) * log Z := by ring
    _ = _ := by rw [← sq,sq_sqrt (by positivity),← sq,sq_sqrt hp.le]

lemma S_log {Z : ℝ} (hz : Large Z) : 850 * log Z ≤ S Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have hl := base_log hz
  have he : 35700 ≤ exp (42/4) := by
    rw [show (42:ℝ)/4 = (10:ℕ)*(1:ℝ)+1/2 by norm_num,exp_add,exp_nat_mul]
    have h0 := exp_one_gt_d9
    have h1 : (164/100:ℝ) ≤ exp (1/2) := by
      have ht : exp (1/2)^2 = exp 1 := by rw [sq,← exp_add]; norm_num
      nlinarith [exp_pos (1/2)]
    exact (by norm_num : (35700:ℝ) ≤ (2718/1000)^10*(164/100)).trans
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith : 2718/1000 ≤ exp 1) 10)
      h1 (by norm_num) (by positivity))
  have hu := mul_le_mul he (add_one_le_exp ((log Z-42)/4)) (by linarith) (by positivity)
  rw [← exp_add,show (42:ℝ)/4+(log Z-42)/4 = log Z/4 by ring] at hu
  have hh : exp (log Z/4) = S Z := by
    rw [S,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,
      Real.rpow_def_of_pos hp]
    ring_nf
  rw [hh] at hu
  linarith

lemma S_square {Z : ℝ} : S Z ^ 2 = √Z := sq_sqrt (by positivity)

lemma radius_cap {Z : ℝ} (hz : Large Z) :
    width Z ≤ (264/100000)*(S Z)^2 := by
  have h := (log_upper hz).trans (show 28/100*log Z ≤ 28/100*(S Z/850) from
    by linarith [S_log hz])
  have h1 := mul_le_mul h (outer_max Z) (Nat.cast_nonneg _) (by have := S_pos hz; positivity)
  change (log (outer Z)+1)*(outer Z:ℝ) ≤ 28/100*(S Z/850)*S Z at h1
  unfold width
  linarith only [h1,sq_nonneg (S Z)]

lemma radius_valid {Z : ℝ} (hz : Large Z) :
    width Z ≤ √Z/(23/10) := by
  have hh := radius_cap hz
  rw [S_square] at hh
  linarith [sqrt_nonneg Z]

lemma root_bounds {Z : ℝ} (hz : Large Z) :
    194 ≤ √(S Z) ∧ S Z ≤ cap Z := by
  have hp := S_pos hz
  have hh := S_lower hz
  constructor
  · rw [Real.le_sqrt (by norm_num) hp.le]
    linarith
  unfold cap
  rw [← S_square]
  nlinarith

lemma from_shape {Z q w e a : ℝ} (hz : Large Z)
    (hs : e * S Z ≤ (52/100*√q + 118/100*√w + 1/2000*S Z)*T Z)
    (hb : 52/100*√q + 118/100*√w + 1/2000*S Z ≤ a * S Z) :
    e ≤ a*T Z := by
  apply le_of_mul_le_mul_right _ (S_pos hz)
  apply (hs.trans (mul_le_mul_of_nonneg_right hb (T_nonneg hz))).trans_eq
  ring

lemma core_shape {Z q w : ℝ} (hz : Large Z) (hq : q ≤ S Z) (hw : w ≤ S Z) :
    52/100*√q + 118/100*√w + 1/2000*S Z ≤ 2/100 * S Z := by
  have hh := mul_le_mul_of_nonneg_right (root_bounds hz).1 (sqrt_nonneg (S Z))
  rw [← sq,sq_sqrt (S_pos hz).le] at hh
  linarith [sqrt_le_sqrt hq,sqrt_le_sqrt hw,sqrt_nonneg (S Z)]

lemma major_shape {Z q w : ℝ} (hz : Large Z) (hq : q ≤ S Z) (hw : w ≤ width Z) :
    52/100*√q + 118/100*√w + 1/2000*S Z ≤ 65/1000 * S Z := by
  have hp := S_pos hz
  have hr : √w ≤ 52/1000*S Z := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, (hw.trans (radius_cap hz)).trans ?_⟩
    linarith [sq_nonneg (S Z)]
  have hh := mul_le_mul_of_nonneg_right (root_bounds hz).1 (sqrt_nonneg (S Z))
  rw [← sq,sq_sqrt (S_pos hz).le] at hh
  linarith [hr,sqrt_le_sqrt hq,sqrt_nonneg (S Z)]

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real GoldbachDensityCircle

lemma ratio_global {Z : ℝ} {q : ℕ} (hz : Large Z) (hq : 0 < q) (h : (q:ℝ) ≤ cap Z) :
    (q:ℝ)/q.totient ≤ 12/10 * log Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  apply (totient_ratio_log hq h).trans
  rw [cap,log_mul (by norm_num) (by positivity),log_sqrt hp.le]
  linarith [base_log hz,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 23/10)]

lemma ratio_inner {Z : ℝ} {q : ℕ} (hz : Large Z) (hq : 0 < q) (h : (q:ℝ) ≤ 4*S Z) :
    (q:ℝ)/q.totient ≤ 665/1000 * log Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  apply (totient_ratio_log hq h).trans
  rw [S,log_mul (by norm_num) (by positivity),log_sqrt (by positivity),log_sqrt hp.le,
    show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast
  linarith [base_log hz,log_two_lt_d9]

lemma pole_product {Z : ℝ} (hz : Large Z) (q : ℕ) (b : ℝ) :
    ‖majorProfile Z q b‖ * max (q:ℝ) (height Z q b) ≤ (q:ℝ)/q.totient * Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  let z : ℂ := ((Z⁻¹:ℝ):ℂ)-2*(π:ℂ)*(b:ℂ)*Complex.I
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (phase_den_ne hp b)
  have hr : Z⁻¹ ≤ ‖z‖ := by simpa [z] using Complex.re_le_norm z
  have hi : |b| ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    simp [z,abs_mul,abs_of_pos Real.pi_pos] at h
    simpa [z] using (le_mul_of_one_le_left (abs_nonneg b) (by linarith [pi_gt_three] : 1 ≤ 2*π)).trans h
  have hmax : max (q:ℝ) (height Z q b) ≤ (q:ℝ)*Z*‖z‖ := by
    apply max_le
    · apply le_trans _ (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (q:ℝ)*Z))
      exact le_of_eq (by field_simp)
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  have hb : ‖majorProfile Z q b‖ ≤ (1/(q.totient:ℝ))/‖z‖ := by
    rw [majorProfile,norm_div,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (norm_moebius_le q)
      (Nat.cast_nonneg _)) hn.le
  apply (mul_le_mul hb hmax (le_max_of_le_left (by positivity)) (by positivity)).trans_eq
  field_simp

lemma pole_bound {Z a c : ℝ} {q : ℕ} {b : ℝ} (hz : Large Z) (ha : 0 < a)
    (h : a*S Z ≤ max (q:ℝ) (height Z q b))
    (hφ : (q:ℝ)/q.totient ≤ c*log Z) : ‖majorProfile Z q b‖ ≤ c/a*T Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have hs := S_pos hz
  apply le_of_mul_le_mul_right _ (mul_pos ha hs)
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
  apply (pole_product hz q b).trans
  apply (mul_le_mul_of_nonneg_right hφ hp.le).trans_eq
  rw [show c/a*T Z*(a*S Z) = c*(T Z*S Z) by field_simp,T_factor hz]
  ring

lemma small_shape {Z q w : ℝ} (hz : Large Z) (hq : q ≤ 4*S Z) (hw : w ≤ 4*S Z) :
    52/100*√q + 118/100*√w + 1/2000*S Z ≤ 11/100 * S Z := by
  have hs := (S_pos hz).le
  have hr := mul_le_mul_of_nonneg_right (root_bounds hz).1 (sqrt_nonneg (S Z))
  rw [← sq,sq_sqrt hs] at hr
  have h1 : √q ≤ 2*√(S Z) := (Real.sqrt_le_iff).mpr
    ⟨by positivity,by rw [mul_pow,sq_sqrt hs]; linarith⟩
  have h2 : √w ≤ 2*√(S Z) := (Real.sqrt_le_iff).mpr
    ⟨by positivity,by rw [mul_pow,sq_sqrt hs]; linarith⟩
  linarith [sqrt_nonneg (S Z)]

lemma medium_shape {Z q w : ℝ} (hz : Large Z) (hq : q ≤ 400*S Z) (hw : w ≤ 400*S Z) :
    52/100*√q + 118/100*√w + 1/2000*S Z ≤ 4/10 * S Z := by
  have hs := (S_pos hz).le
  have hr := mul_le_mul_of_nonneg_right (root_bounds hz).1 (sqrt_nonneg (S Z))
  rw [← sq,sq_sqrt hs] at hr
  have hk (x : ℝ) (hx : x ≤ 400*S Z) : √x ≤ 20*√(S Z) := (Real.sqrt_le_iff).mpr
    ⟨by positivity,by rw [mul_pow,sq_sqrt hs]; linarith⟩
  linarith [hk q hq,hk w hw,sqrt_nonneg (S Z)]

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real GoldbachDensityCircle AddCircle
open scoped Topology
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

lemma minor_shape {Z : ℝ} (hz : Large Z) (ha : Envelope Z) (i : ℕ × ℕ)
    (b : ℝ) (hq : 0 < i.1) (hc : i.2.Coprime i.1)
    (hu : (i.1:ℝ) ≤ cap Z) (hw : height Z i.1 b ≤ √Z/(23/10))
    (he : S Z ≤ max (i.1:ℝ) (height Z i.1 b)) :
    ‖F Z ((b+arcCenter i:ℝ):AddCircle (1:ℝ))‖ ≤ 78/100*T Z := by
  obtain ⟨h1,h2⟩ := ha i b hq hc hu hw
  have ht := T_nonneg hz
  apply (norm_le_norm_sub_add _ (majorProfile Z i.1 b)).trans
  change localError Z i b + _ ≤ _
  rcases le_total (400*S Z) (max (i.1:ℝ) (height Z i.1 b)) with hbig|hsmall
  · have hp := pole_bound hz (by norm_num : (0:ℝ)<400) hbig (ratio_global hz hq hu)
    linarith only [h1,hp]
  obtain ⟨hs,hw'⟩ := max_le_iff.mp hsmall
  rcases le_total (4*S Z) (max (i.1:ℝ) (height Z i.1 b)) with hmid|hshort
  · have hp := pole_bound (b:=b) hz (by norm_num : (0:ℝ)<4)
      hmid (ratio_global hz hq hu)
    have hb := from_shape hz h2 (medium_shape hz hs hw')
    linarith only [hb,hp,ht]
  have hp := pole_bound hz zero_lt_one ((one_mul _).le.trans he) (ratio_inner hz hq (max_le_iff.mp hshort).1)
  have hb := from_shape hz h2 (small_shape hz (max_le_iff.mp hshort).1 (max_le_iff.mp hshort).2)
  linarith only [hb,hp,ht]

lemma cover_minor {Z : ℝ} (hz : Large Z) (ha : Envelope Z)
    (x : AddCircle (1:ℝ)) (h : ¬ onArc Z (width Z) (outer Z) x) :
    ‖F Z x‖ ≤ 78/100 * T Z := by
  let M := ⌊cap Z⌋₊
  have hp := zero_lt_one.trans_le (large_one hz)
  have hM : 0 < M := Nat.floor_pos.mpr ((le_trans (by norm_num) (S_lower hz)).trans (root_bounds hz).2)
  obtain ⟨i,hi,b,hx,hb⟩ := exists_rational_arc_approximation x M hM
  obtain ⟨hq,hqM,hnum,hcop⟩ := mem_majorArcIndices.mp hi
  have hq' : 0 < (i.1:ℝ) := Nat.cast_pos.mpr hq
  have hc : 0 < cap Z := by unfold cap; positivity
  have hqcap : (i.1:ℝ) ≤ cap Z := (Nat.cast_le.mpr hqM).trans (Nat.floor_le hc.le)
  have hh : cap Z ≤ (M:ℝ) + 1 := by simpa [M] using (Nat.lt_succ_floor (cap Z)).le
  have hσ : height Z i.1 b ≤ √Z/(23/10) := by
    have hβ := hb.trans (one_div_le_one_div_of_le (mul_pos hc hq')
      (mul_le_mul_of_nonneg_right hh hq'.le))
    apply (mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ (i.1:ℝ)*Z)).trans_eq
    unfold cap
    field_simp
    rw [sq_sqrt hp.le]
  rw [hx]
  apply minor_shape hz ha i b hq hcop hqcap hσ
  by_cases hd : outer Z < i.1
  · exact le_max_of_le_left (Nat.lt_of_floor_lt hd).le
  apply le_max_of_le_right
  have hden : i.1 ≤ outer Z := le_of_not_gt hd
  have hwidth : S Z ≤ width Z := by
    have hS : S Z ≤ (outer Z:ℝ)+1 := by
      simpa [outer,S] using (Nat.lt_succ_floor (S Z)).le
    have hlo : 38000 ≤ (outer Z:ℝ) := by exact_mod_cast outer_min hz
    apply hS.trans
    unfold width
    linarith [mul_nonneg (log_natCast_nonneg (outer Z)) (Nat.cast_nonneg (α:=ℝ) (outer Z))]
  apply hwidth.trans
  by_contra! hlt
  have hw : |b| ≤ arcWidth Z (width Z) i.1 := (le_div_iff₀ (mul_pos hq' hp)).mpr
    (by unfold height at hlt; linarith)
  have hN := chosen_nest hz
  have hr := (Nat.cast_nonneg _).trans hN.radius
  have he := arcCoordinate_of_lift (hw.trans_lt (arcWidth_lt_half hp hr hN.sep hq hden)) hx
  exact h ⟨i,mem_majorArcIndices.mpr ⟨hq,hden,hnum,hcop⟩,by rwa [he]⟩

lemma local_arc {Z R : ℝ} {Q : ℕ} (hz : Large Z) (ha : Envelope Z)
    (hr : 0 ≤ R) (hd : 2*R*Q < Z) (hq : (Q:ℝ) ≤ S Z) (hR : R ≤ width Z)
    (x : AddCircle (1:ℝ)) (hx : onArc Z R Q x) :
    ‖F Z x - V Z R Q x‖ * S Z ≤
      (52/100*√(Q:ℝ) + 118/100*√R + 1/2000*S Z)*T Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  obtain ⟨i,hi,hw⟩ := hx
  obtain ⟨hi0,hiQ,_,hc⟩ := mem_majorArcIndices.mp hi
  have h₁ : (i.1:ℝ) ≤ Q := Nat.cast_le.mpr hiQ
  have h₂ : height Z i.1 (arcCoordinate i x) ≤ R := by
    rw [height,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (i.1:ℝ)*Z)).mp hw
  have he := (ha i (arcCoordinate i x) hi0 hc ((h₁.trans hq).trans (root_bounds hz).2)
    ((h₂.trans hR).trans (radius_valid hz))).2
  rw [localError,lift_arcCoordinate] at he
  rw [V,arcModel_eq_of_mem _ hp hr hd x hi hw]
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (T_nonneg hz)
  linarith [sqrt_le_sqrt h₁,sqrt_le_sqrt h₂]

theorem pointwise_of_envelope {Z : ℝ} (hz : Large Z) (ha : Envelope Z) : Pointwise Z := by
  have g := chosen_nest hz
  have hp : (inner Z:ℝ) ≤ S Z := (Nat.cast_le.mpr g.ordered).trans (outer_max Z)
  refine ⟨cover_minor hz ha,?_,?_⟩
  · intro x hx
    exact from_shape hz (local_arc hz ha ((Nat.cast_nonneg _).trans g.radius)
      g.sep (outer_max Z) le_rfl x hx) (major_shape hz (outer_max Z) le_rfl)
  intro x hx
  exact from_shape hz (local_arc hz ha (Nat.cast_nonneg _) (inner_sep g) hp
    g.radius x hx) (core_shape hz hp hp)

theorem shell_of_envelope {Y : ℝ} (hy : ((4*10^18:ℕ):ℝ) ≤ Y)
    (ha : Envelope (scale Y)) :
    E Y - E (Y/4) ≤ 145/100*√Y*log Y^3 :=
  shell_of_three_bounds hy (pointwise_of_envelope (scale_large hy) ha)

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

/- Based on GrhGoldbachExceptionDensity by subfish-zhou, revision
   944da691d2d02f918c8112399310a7a406da20d1, Apache-2.0. -/
open Complex GoldbachDensityCircle
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q]

def coeff (g : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) :=
  charCoefficient (fun u => g (u:ZMod q)) χ

lemma coeff_flip (g : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) :
    coeff (fun u => g (-u)) χ = conj (χ (-1))*coeff g χ := by
  let _ : DecidableEq (ZMod q) := ZMod.decidableEq q
  rw [coeff,coeff,charCoefficient,charCoefficient,← mul_div_assoc,mul_sum]
  congr 1
  apply Finset.sum_bij (fun (u : (ZMod q)ˣ) _ => -u)
  · intro u _
    exact mem_univ _
  · intro u _ v _ h
    exact neg_injective h
  · intro u _
    exact ⟨-u,mem_univ _,neg_neg _⟩
  intro u _
  change g (-(u:ZMod q)) * _ = conj (χ (-1)) * (g ((-u : (ZMod q)ˣ):ZMod q) * _)
  have he : (-1:ZMod q) * ((-u : (ZMod q)ˣ):ZMod q) = (u:ZMod q) := by simp
  have hc := congrArg (fun x => conj (χ x)) he
  simp only [map_mul] at hc
  rw [← hc]
  simp
  ring

lemma coeff_flip_norm (g : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) :
    ‖coeff (fun u => g (-u)) χ‖ = ‖coeff g χ‖ := by
  have h : ‖χ (-1)‖ = 1 := by
    simp
  rw [coeff_flip,norm_mul,Complex.norm_conj,h,one_mul]

def distTwist {d : ℕ} (χ : DirichletCharacter ℂ d) (w : ℕ → ℂ) (M : ℂ) :=
    ‖sequenceTwist χ w - (if χ = 1 then M else 0)‖

def addErr (g : ZMod q → ℂ) (w : ℕ → ℂ) (M : ℂ) :=
    ‖(∑' n : ℕ, g (n:ZMod q)*w n)-coeff g 1*M‖

lemma twist_total (g : ZMod q → ℂ) (hg : ∀ u, ‖g u‖ = 1) {Z : ℝ} (hz : 1 ≤ Z)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = ‖mangoldtWeight Z n‖) (M : ℂ) :
    addErr g w M ≤ badMass q Z +
      ∑ χ : DirichletCharacter ℂ q, ‖coeff g χ‖ * distTwist χ w M := by
  let L := ∑ χ : DirichletCharacter ℂ q, coeff g χ * sequenceTwist χ w
  apply (norm_sub_le_norm_sub_add_norm_sub _ L _).trans
  apply add_le_add (rational_expansion_error q g hg hz w hw)
  have h : coeff g 1*M = ∑ χ, coeff g χ*(if χ=1 then M else 0) := by simp [mul_ite]
  rw [h]
  unfold L
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le ..).trans_eq
  simp [distTwist]
  apply sum_congr rfl
  intro χ _
  by_cases hx : χ = 1 <;> simp [hx]

lemma conductor_cost (χ : DirichletCharacter ℂ q) {Z : ℝ} (hz : 1 ≤ Z)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = ‖mangoldtWeight Z n‖) (M : ℂ) :
    distTwist χ w M ≤ badMass q Z + distTwist χ.primitiveCharacter w M := by
  have : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)).ne'⟩
  have hc := sequenceTwist_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hz w hw
  rw [χ.changeLevel_primitiveCharacter] at hc
  have h₁ : χ = 1 ↔ χ.primitiveCharacter = 1 := by
    simpa only [χ.changeLevel_primitiveCharacter] using
      (DirichletCharacter.changeLevel_eq_one_iff (χ := χ.primitiveCharacter) χ.conductor_dvd_level)
  simp only [distTwist,h₁]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (sequenceTwist χ.primitiveCharacter w) _).trans
    (add_le_add hc (by by_cases hx : χ.primitiveCharacter = 1 <;> simp [hx]))

theorem paired_cost (g : ZMod q → ℂ) (hg : ∀ u, ‖g u‖ = 1) {Z : ℝ} (hz : 1 ≤ Z)
    (w v : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = ‖mangoldtWeight Z n‖)
    (hv : ∀ n, ‖v n‖ = ‖mangoldtWeight Z n‖) (M N : ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ (d : ℕ) [NeZero d], d ∣ q → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
      distTwist χ w M + distTwist χ v N ≤ 2*B) :
    addErr g w M + addErr (fun u => g (-u)) v N ≤
      2*(badMass q Z + Real.sqrt q.totient*(badMass q Z+B)) := by
  have a := twist_total g hg hz w hw M
  have b := twist_total (fun u => g (-u)) (fun u => hg _) hz v hv N
  simp_rw [coeff_flip_norm] at b
  have hb : 0 ≤ badMass q Z := tsum_nonneg fun n => by
    split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n:=n)]
  have hu : (∑ χ : DirichletCharacter ℂ q, ‖coeff g χ‖ * distTwist χ w M) +
      (∑ χ : DirichletCharacter ℂ q, ‖coeff g χ‖ * distTwist χ v N) ≤
        Real.sqrt q.totient * (2*(badMass q Z+B)) := by
    have hs : (∑ χ : DirichletCharacter ℂ q, ‖coeff g χ‖) ≤ Real.sqrt q.totient :=
      charCoefficient_abs_sum _ (fun u => hg _)
    apply le_trans _ (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 2*(badMass q Z+B)))
    rw [← sum_add_distrib,sum_mul]
    apply sum_le_sum
    intro χ _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)).ne'⟩
    have ht := hp _ χ.conductor_dvd_level _ χ.primitiveCharacter_isPrimitive
    linarith only [ht,conductor_cost χ hz w hw M,conductor_cost χ hz v hv N]
  linarith only [a,b,hu]

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

lemma S_cube {Z : ℝ} (hz : Large Z) : T Z = S Z ^ 3 * log Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  unfold T
  rw [Real.sqrt_mul hp.le]
  rw [pow_succ,S_square]
  rfl

lemma cap_log {Z : ℝ} (hz : Large Z) : log (cap Z) ≤ 6/10 * log Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  rw [cap,log_mul (by norm_num) (by positivity),log_sqrt hp.le]
  linarith [base_log hz,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 23/10)]

theorem bad_level {Z : ℝ} {q : ℕ} [NeZero q] (hz : Large Z) (h : (q:ℝ) ≤ cap Z) :
    0 ≤ badMass q Z ∧ badMass q Z ≤ (log Z)^2 := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hl := base_log hz
  have hq' := (log_le_log hq h).trans (cap_log hz)
  have hv : log q/log 2 ≤ 9/10 * log Z := by
    rw [div_le_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)]
    nlinarith [log_two_gt_d9]
  constructor
  · exact tsum_nonneg fun n => by
      split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n:=n)]
  apply (badMass_bound q (large_one hz)).trans
  apply (mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ log Z+1)).trans
  nlinarith

theorem bad_cost {Z : ℝ} {q : ℕ} [NeZero q] (hz : Large Z) (h : (q:ℝ) ≤ cap Z) :
    (1+√(q.totient:ℝ))*badMass q Z ≤ 1/1000000 * T Z := by
  have h0 := S_pos hz
  have hh := S_lower hz
  have hr : 1 + √(q.totient:ℝ) ≤ 2*S Z := by
    have hq : (q.totient:ℝ) ≤ cap Z := (Nat.cast_le.mpr (Nat.totient_le q)).trans h
    rw [cap,← S_square] at hq
    have he : √(q.totient:ℝ) ≤ 8/5*S Z := by
      rw [sqrt_le_iff]
      exact ⟨by positivity,by linarith [sq_nonneg (S Z)]⟩
    linarith
  obtain ⟨hn,hu⟩ := bad_level hz h
  apply (mul_le_mul hr hu hn (by positivity)).trans
  rw [S_cube hz]
  have h1 := S_log hz
  have h2 := log_nonneg (large_one hz)
  have hh' : 2000000 * log Z ≤ S Z^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hh' (mul_nonneg h0.le h2)]

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Complex GoldbachDensityCircle AddCircle
open scoped ComplexConjugate Topology
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def lap (Z b : ℝ) : ℂ := ((Z⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*b*I

def deviation {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (Z b : ℝ) :=
  ‖smoothedTwist χ (lap Z b) - (if χ=1 then (lap Z b)⁻¹ else 0)‖

lemma twist_eq {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (Z b : ℝ) :
    distTwist χ (arcDampedWeight (lap Z b)) (lap Z b)⁻¹ = deviation χ Z b := by
  have heq : sequenceTwist χ (arcDampedWeight (lap Z b)) = smoothedTwist χ (lap Z b) := by
    simp only [sequenceTwist,smoothedTwist,arcDampedWeight,mul_assoc]
  rw [distTwist,heq,deviation]
  by_cases hx : χ = 1 <;> simp [hx]

lemma mirror_lap (Z b : ℝ) : lap Z (-b) = conj (lap Z b) := by
  simp only [lap,map_sub,map_mul,Complex.conj_ofReal,map_ofNat,Complex.conj_I,Complex.ofReal_neg]
  ring

lemma mirror_weight (Z b : ℝ) (n : ℕ) :
    arcDampedWeight (lap Z (-b)) n = conj (arcDampedWeight (lap Z b) n) := by
  rw [arcDampedWeight,arcDampedWeight,mirror_lap,map_mul,← Complex.exp_conj]
  simp

lemma mirror_phase (q a : ℕ) [NeZero q] (t : ZMod q) :
    rationalAdditivePhase q a (-t) = conj (rationalAdditivePhase q a t) := by
  rw [rationalAdditivePhase,mul_neg,AddChar.map_neg_eq_inv]
  exact Complex.inv_eq_conj (norm_rationalAdditivePhase q a t)

lemma add_forward {q a : ℕ} [NeZero q] (hc : a.Coprime q) (Z b : ℝ) :
    addErr (rationalAdditivePhase q a) (arcDampedWeight (lap Z b)) (lap Z b)⁻¹ =
      localError Z (q,a) b := by
  rw [localError,F,local_mangoldt_sum,addErr,coeff,rationalAdditive_principal q a hc]
  rw [majorProfile,div_eq_mul_inv _ (((Z⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*b*I)]
  rfl

lemma add_backward {q a : ℕ} [NeZero q] (hc : a.Coprime q) (Z b : ℝ) :
    addErr (fun t => rationalAdditivePhase q a (-t)) (arcDampedWeight (lap Z (-b))) (lap Z (-b))⁻¹ =
      localError Z (q,a) b := by
  rw [← add_forward hc,addErr,addErr,coeff_flip]
  have ht : coeff (rationalAdditivePhase q a) 1 =
      ((ArithmeticFunction.moebius q:ℤ):ℂ)/q.totient := rationalAdditive_principal q a hc
  rw [ht,← Complex.norm_conj ((∑' n : ℕ, rationalAdditivePhase q a (n:ZMod q)*
    arcDampedWeight (lap Z b) n) - _)]
  simp_rw [mirror_weight,mirror_phase]
  simp only [map_sub,map_mul,map_inv₀,map_div₀,map_natCast,map_intCast,
    Complex.conj_tsum,mirror_lap]
  rw [MulChar.one_apply (show IsUnit (-1:ZMod q) from isUnit_one.neg),map_one,one_mul]

theorem additive_pair {q a : ℕ} [NeZero q] (hc : a.Coprime q) {Z b : ℝ} (hz : Large Z)
    (hu : (q:ℝ) ≤ cap Z) {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ (d : ℕ) [NeZero d], d ∣ q → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
      deviation χ Z b + deviation χ Z (-b) ≤ 2*B) :
    localError Z (q,a) b ≤ 1/1000000*T Z + Real.sqrt q * B := by
  have ht := paired_cost (rationalAdditivePhase q a) (norm_rationalAdditivePhase q a)
    (large_one hz) (arcDampedWeight (lap Z b)) (arcDampedWeight (lap Z (-b)))
    (norm_arcDampedWeight Z b) (norm_arcDampedWeight Z (-b)) (lap Z b)⁻¹ (lap Z (-b))⁻¹ hB
    (by
      intro d inst hd χ hχ
      rw [twist_eq,twist_eq]
      exact hp d hd χ hχ)
  rw [add_forward hc,add_backward hc] at ht
  have hh : Real.sqrt q.totient ≤ Real.sqrt q := Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.totient_le _))
  linarith only [ht,bad_cost hz hu,mul_le_mul_of_nonneg_right hh hB]

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real GoldbachDensityCircle

def PrimitiveTest (Z : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ cap Z → ∀ b : ℝ, height Z q b ≤ √Z/(23/10) →
    ∃ B : ℝ, 0 ≤ B ∧ √(q:ℝ)*B ≤ 776999/1000000*T Z ∧
      √(q:ℝ)*B*S Z ≤ (52/100*√(q:ℝ) + 118/100*√(height Z q b) + 499/1000000*S Z)*T Z ∧
      ∀ (d : ℕ) [NeZero d], d ∣ q → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        deviation χ Z b + deviation χ Z (-b) ≤ 2*B

theorem envelope_from_twists {Z : ℝ} (hz : Large Z) (ht : PrimitiveTest Z) : Envelope Z := by
  rintro ⟨q,a⟩ b hq hc hu hw
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨B,hB,h1,h2,hp⟩ := ht q hq hu b hw
  have hh := additive_pair hc hz hu hB hp
  constructor
  · linarith only [hh,h1]
  have hmul := mul_le_mul_of_nonneg_right hh (S_pos hz).le
  linarith only [hmul,h2]

theorem shell_from_twists {Y : ℝ} (hy : ((4*10^18:ℕ):ℝ) ≤ Y)
    (ht : PrimitiveTest (scale Y)) :
    E Y - E (Y/4) ≤ 145/100*√Y*log Y^3 :=
  shell_of_envelope hy (envelope_from_twists (scale_large hy) ht)

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

/-- Uniform majorant with no auxiliary rational denominator. -/
def allowance (Z b : ℝ) :=
  5123/10000 * √Z * log Z * max 1 (23/10*√(Z*|b|))

def PairedEstimate (Z : ℝ) :=
  ∀ (d : ℕ) [NeZero d], (d:ℝ) ≤ cap Z →
    ∀ (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ b : ℝ, height Z d b ≤ √Z/(23/10) →
      deviation χ Z b + deviation χ Z (-b) ≤ 2 * allowance Z b

lemma allowance_id {Z : ℝ} (hz : Large Z) (q : ℕ) (b : ℝ) :
    √(q:ℝ) * allowance Z b * S Z =
      5123/10000 * max (√(q:ℝ)) (23/10 * √(height Z q b)) * T Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have he : max (√(q:ℝ)) (23/10*√(height Z q b)) =
      √(q:ℝ) * max 1 (23/10*√(Z*|b|)) := by
    rw [mul_max_of_nonneg _ _ (sqrt_nonneg _),mul_one,height,mul_assoc,
      Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  rw [he,T,Real.sqrt_mul hp.le (√Z),allowance,S]
  ring

lemma allowance_uniform {Z b : ℝ} {q : ℕ} (hz : Large Z) (hq : (q:ℝ) ≤ cap Z)
    (hb : height Z q b ≤ √Z/(23/10)) :
    √(q:ℝ)*allowance Z b ≤ 776999/1000000*T Z := by
  have hs := S_pos hz
  have ht := T_nonneg hz
  have hu : max (√(q:ℝ)) (23/10 * √(height Z q b)) ≤ 15166/10000 * S Z := by
    rw [cap,← S_square] at hq
    rw [← S_square] at hb
    apply max_le
    · rw [sqrt_le_iff]
      exact ⟨by positivity,by linarith [sq_nonneg (S Z)]⟩
    · rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 23/10),sqrt_le_iff]
      exact ⟨by positivity,by linarith [sq_nonneg (S Z)]⟩
  apply le_of_mul_le_mul_right _ hs
  rw [allowance_id hz]
  linarith only [mul_le_mul_of_nonneg_right hu ht,mul_nonneg hs.le ht]

lemma allowance_shape {Z : ℝ} (hz : Large Z) (q : ℕ) (b : ℝ) :
    √(q:ℝ)*allowance Z b*S Z ≤
      (52/100*√(q:ℝ) + 118/100*√(height Z q b) + 499/1000000*S Z)*T Z := by
  rw [allowance_id hz]
  apply mul_le_mul_of_nonneg_right _ (T_nonneg hz)
  rcases le_total (√(q:ℝ)) (23/10 * √(height Z q b)) with h|h
  · rw [max_eq_right h]
    linarith [S_pos hz,sqrt_nonneg (q:ℝ),sqrt_nonneg (height Z q b)]
  rw [max_eq_left h]
  linarith [S_pos hz,sqrt_nonneg (q:ℝ),sqrt_nonneg (height Z q b)]

theorem primitive_of_paired {Z : ℝ} (hz : Large Z) (ha : PairedEstimate Z) : PrimitiveTest Z := by
  intro q hq hcap b hb
  have hp := zero_lt_one.trans_le (large_one hz)
  have hl := log_nonneg (large_one hz)
  refine ⟨allowance Z b,by unfold allowance; positivity,allowance_uniform hz hcap hb,
    allowance_shape hz q b,?_⟩
  intro d inst hd χ hχ
  have hdq : (d:ℝ) ≤ q := Nat.cast_le.mpr (Nat.le_of_dvd hq hd)
  exact ha d (hdq.trans hcap) χ hχ b ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdq hp.le) (abs_nonneg b)).trans hb)

theorem shell_of_paired {Y : ℝ} (hy : ((4*10^18:ℕ):ℝ) ≤ Y)
    (ha : PairedEstimate (scale Y)) :
    E Y - E (Y/4) ≤ 145/100*√Y*log Y^3 :=
  shell_from_twists hy (primitive_of_paired (scale_large hy) ha)

end
end PrimePairSieve.Shell
