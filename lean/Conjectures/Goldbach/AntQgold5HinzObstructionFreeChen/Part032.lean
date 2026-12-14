import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part020
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part017
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part021
import Mathlib.NumberTheory.LSeries.WienerIkehara
import Mathlib.NumberTheory.LSeries.Linearity
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part025

section
namespace GoldbachDot.HinzAngularHorizontal
open Complex Set Metric Filter MeromorphicOn
open HinzAngularDiskData HinzHorizontalZeroBound HinzGoldenSlope HinzGoldenEulerBoundary HinzGoldenEuler
open HinzMitsuiAngularContinuation HinzMitsuiAngularSeries HinzMitsuiNormGrouping HinzAbelContinuation
open scoped Classical BigOperators Topology

noncomputable def uniformError (k : ℤ) (y : ℝ) : ℝ :=
  diskConstant*(Real.log (diskMajorant k y) + (∑' p : PS, (N p)^(-2:ℝ)) + 1)

theorem angular_horizontal_bounds {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {k : ℤ} (hk : k≠0) (y : ℝ) {x : ℝ} (hx : 1<x) (hx2 : x≤2) :
    -(logDeriv (angularL ht hn hr k) ((x:ℂ)+I*(y:ℂ))).re ≤ uniformError k y ∧
      ∀ β : ℝ, (9/10:ℝ)≤β → β≤1 →
        continued (centeredCoeff ht hn hr k) ((β:ℂ)+I*(y:ℂ)) = 0 →
        -(logDeriv (angularL ht hn hr k) ((x:ℂ)+I*(y:ℂ))).re ≤
          uniformError k y-(x-β)⁻¹ := by
  let f := onDisk ht hn hr k y
  let X := x-2
  have hh0 : f 0≠0 := onDisk_nonzero_right ht hn hr hk y (by norm_num)
  obtain ⟨S,hS,d,hd,hzero,he⟩ := horizontal_logderiv_data (onDisk_majorant_ge_one k y)
    (onDisk_analytic ht hn hr k y) (fun _ hz => onDisk_bound ht hn hr hk y hz) hh0
    (fun _ _ hp => onDisk_nonzero_right ht hn hr hk y hp)
  have hX1 : |X|≤1 := by rw [abs_le]; dsimp [X]; constructor <;> linarith
  have hXr : -1<X := by dsimp [X]; linarith
  have h := he X hX1 hXr
  have hnorm := onDisk_center_lower ht hn hr hk y
  have hlog : Real.log (diskMajorant k y / ‖f 0‖) ≤
      Real.log (diskMajorant k y)+(∑' p : PS, (N p)^(-2:ℝ)) := by
    rw [Real.log_div (by linarith [onDisk_majorant_ge_one k y]) (norm_ne_zero_iff.mpr hh0)]
    have hle := Real.log_le_log (Real.exp_pos _) hnorm
    rw [Real.log_exp] at hle
    linarith
  have hU : -(logDeriv f (X:ℂ)).re ≤ uniformError k y -
      ∑ a ∈ S, (d a:ℝ)*(((X:ℂ)-a)⁻¹).re := by
    apply h.trans
    unfold uniformError
    have hh := mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) diskConstant_pos.le
    linarith
  let G := continued (centeredCoeff ht hn hr k)
  let z := (x:ℂ)+I*(y:ℂ)
  have hz : 1<z.re := by simpa [z,Complex.mul_re] using hx
  have heq : (X:ℂ)+(2+I*(y:ℂ))=z := by dsimp [X,z]; push_cast; ring
  have hloc : z ∈ {u : ℂ | (1:ℝ)/2 < u.re} := by change (1:ℝ)/2<z.re; linarith
  have hdf := (angular_centered_holomorphic ht hn hr k).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hloc)
  have hshift : logDeriv f (X:ℂ)=logDeriv G z := by
    let α := fun w : ℂ => w+(2+I*(y:ℂ))
    have cal : α (X:ℂ)=z := heq
    have hA : HasDerivAt α 1 (X:ℂ) := (hasDerivAt_id _).add_const _
    change logDeriv (G ∘ α) (X:ℂ) = _
    rw [logDeriv_comp (by simpa only [cal] using hdf) hA.differentiableAt,cal,hA.deriv,mul_one]
  have heq' : logDeriv G z = logDeriv (angularL ht hn hr k) z := by
    apply Filter.EventuallyEq.eq_of_nhds
    apply logDeriv_congr_nhds
    have hzloc : z ∈ {u : ℂ | 1 < u.re} := hz
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hzloc] with w hw
    rw [show G w = _ from nonzero_mode_agrees ht hn hr k hk hw,angularL,
      angularCoeff_tsum_eq ht hn hr k w hw]
  rw [hshift,heq'] at hU
  have hnon (a : ℂ) (ha : a∈S) : 0 ≤ (d a:ℝ)*(((X:ℂ)-a)⁻¹).re := by
    apply mul_nonneg (by exact_mod_cast (le_trans (by norm_num : (0:ℤ)≤1) (hd a ha)))
    rw [Complex.inv_re,Complex.sub_re,Complex.ofReal_re]
    exact div_nonneg (by linarith [(hS a ha).1]) (Complex.normSq_nonneg _)
  refine ⟨hU.trans (sub_le_self _ (Finset.sum_nonneg hnon)),?_⟩
  intro β hβ hβ1 hzero'
  let b : ℂ := ((β-2:ℝ):ℂ)
  have hb0 : f b=0 := by
    change G (b+(2+I*(y:ℂ)))=0
    have hb1 : b+(2+I*(y:ℂ))=(β:ℂ)+I*(y:ℂ) := by dsimp [b]; push_cast; ring
    rw [hb1]
    exact hzero'
  have hbS : b∈S := hzero (β-2) (by linarith) (by linarith) hb0
  have hd' : (1:ℝ)≤d b := by exact_mod_cast hd b hbS
  have hval : (((X:ℂ)-b)⁻¹).re = (x-β)⁻¹ := by
    have hB : (X:ℂ)-b=((x-β:ℝ):ℂ) := by dsimp [X,b]; push_cast; ring
    rw [hB,← Complex.ofReal_inv,Complex.ofReal_re]
  have hpos' : 0≤(x-β)⁻¹ := inv_nonneg.mpr (by linarith)
  have hL : (x-β)⁻¹ ≤ ∑ a ∈ S, (d a:ℝ)*(((X:ℂ)-a)⁻¹).re := calc
    _ ≤ (d b:ℝ)*(x-β)⁻¹ := le_mul_of_one_le_left hpos' hd'
    _ = _ := congrArg _ hval.symm
    _ ≤ _ := Finset.single_le_sum hnon hbS
  exact hU.trans (by linarith only [hL])

end GoldbachDot.HinzAngularHorizontal

end

section
namespace GoldbachDot.HinzAngularZeroFreeStrip
open Complex Metric Set Filter
open HinzAngularDiskData HinzHorizontalZeroBound HinzAngularHorizontal HinzPrincipalPole
open HinzGoldenSlope HinzGoldenEulerBoundary HinzMitsuiNormGrouping HinzAbelContinuation HinzMitsuiAngularSeries
open scoped Topology

theorem uniformError_nonneg (k : ℤ) (y : ℝ) : 0≤uniformError k y := by
  unfold uniformError
  have hlog := Real.log_nonneg (onDisk_majorant_ge_one k y)
  have hsum : 0≤(∑' p : PS,(N p)^(-2:ℝ)) :=
    tsum_nonneg fun p => Real.rpow_nonneg (by linarith [N_ge_two p]) _
  exact mul_nonneg diskConstant_pos.le (by linarith)

theorem strip_arithmetic {η gap E : ℝ} (hη : 0<η) (hgap : 0<gap)
    (hs : gap ≤ (9/8)*η) (hE : E*η ≤ 1/16)
    (h : 4*gap⁻¹ ≤ 3*η⁻¹+E) : False := by
  have h1 : (8/9:ℝ)*η⁻¹≤gap⁻¹ := by
    rw [← one_div η,← one_div gap,mul_one_div, div_le_div_iff₀ hη hgap]
    linarith
  have h2 : E ≤ (1/16:ℝ)*η⁻¹ := by
    rw [← one_div η,mul_one_div]
    exact (le_div_iff₀ hη).mpr hE
  linarith [inv_pos.mpr hη]

 


theorem nonzero_integer_mode_zero_free_strip {r s : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ C D : ℝ, 0<C ∧ 0<D ∧ ∀ (k : ℤ) (y β : ℝ), k≠0 →
      1-D/(1+3*C+4*uniformError k y+uniformError (2*k) (2*y))≤β →
      continued (centeredCoeff ht hn hr k) ((β:ℂ)+I*(y:ℂ)) ≠ 0 := by
  obtain ⟨C,hC,hCbound⟩ := principal_logDeriv_remainder ht hn hr
  obtain ⟨U,hU,hUi⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hCbound
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp hU
  let d := min (δ/2) (1/16)
  have hd : 0<d := lt_min (by linarith) (by norm_num)
  have hds : d≤1/16 := min_le_right _ _
  have hdδ : d<δ := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨C,d/8,hC,by positivity,?_⟩
  intro k y β hk hβ hzero
  by_cases hβr : 1<β
  · have hz : 1<((β:ℂ)+I*(y:ℂ)).re := by simpa [mul_re] using hβr
    have H := angularL_ne_zero_right ht hn hr k hz
    apply H
    rw [angularL, HinzGoldenEuler.angularCoeff_tsum_eq ht hn hr k _ hz,
      ← nonzero_mode_agrees ht hn hr k hk hz]
    exact hzero
  push_neg at hβr
  let M := 1+3*C+4*uniformError k y+uniformError (2*k) (2*y)
  have hM : 1≤M := by dsimp [M]; linarith [uniformError_nonneg k y,uniformError_nonneg (2*k) (2*y)]
  have hMp : 0<M := by linarith
  let η := d/M
  have hηp : 0<η := div_pos hd hMp
  have hηd : η ≤ d := (div_le_self hd.le hM)
  have hηM : M*η=d := by dsimp [η]; field_simp
  have hηδ : η<δ := hηd.trans_lt hdδ
  let x := 1+η
  have hx : 1<x := by dsimp [x]; linarith
  have hx2 : x≤2 := by dsimp [x]; linarith
  have hxU : x∈U := by
    apply hδU
    rw [mem_ball,Real.dist_eq,show x-1=η by dsimp [x]; ring,abs_of_pos hηp]
    exact hηδ
  have hP : |(logDeriv (angularL ht hn hr 0) (x:ℂ)).re + (x-1)⁻¹| ≤ C :=
    hUi ⟨hxU,hx⟩
  have hxη : x-1=η := by dsimp [x]; ring
  have hP' : -(logDeriv (angularL ht hn hr 0) (x:ℂ)).re ≤ η⁻¹+C := by
    rw [hxη,abs_le] at hP
    linarith only [hP.1]
  have hβη : 1-η/8≤β := by
    change 1-(d/8)/M≤β at hβ
    have he : (d/8)/M=η/8 := by dsimp [η]; ring
    rwa [he] at hβ
  have hβl : (9/10:ℝ)≤β := by linarith
  have h1 := (angular_horizontal_bounds ht hn hr hk y hx hx2).2 β hβl hβr hzero
  have hk2 : 2*k≠0 := mul_ne_zero (by norm_num) hk
  have h2 := (angular_horizontal_bounds ht hn hr hk2 (2*y) hx hx2).1
  push_cast at h2
  have heq : (x:ℂ)+I*(2*(y:ℂ))=(x:ℂ)+2*I*(y:ℂ) := by ring
  rw [heq] at h2
  have h341 := angularL_logDeriv_three_four_one ht hn hr k hx y
  have hend : 4*(x-β)⁻¹ ≤ 3*η⁻¹+M := by
    dsimp [M]
    linarith only [hP',h1,h2,h341]
  exact strip_arithmetic hηp (by linarith) (by dsimp [x]; linarith) (by rw [hηM]; exact hds) hend

end GoldbachDot.HinzAngularZeroFreeStrip

end

section
namespace GoldbachDot.HinzAngularMangoldt
open Complex Set Filter
open HinzGoldenEuler HinzGoldenSlope HinzGoldenEulerBoundary HinzEulerDerivative HinzEulerPrimePowers
open HinzDirichletGrouping HinzPrincipalMangoldt HinzAngularZeroFreeStrip HinzAngularDiskData
open HinzMitsuiNormGrouping HinzAbelContinuation HinzMitsuiAngularContinuation HinzMitsuiAngularSeries
open scoped Classical NumberField Topology
noncomputable section
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

def twistWeight (w : PS → ℂ) (j : PP) : ℂ := (ppLog j:ℂ) * w j.1^(j.2+1)

def twistedCoeff (w : PS → ℂ) (n : ℕ) : ℂ :=
  ∑' j : {j : PP // ppNorm j=n}, twistWeight w j.1

theorem twist_powerTerm (w : PS → ℂ) (j : PP) (z : ℂ) :
    powerTerm (N j.1) (w j.1) z j.2 = twistWeight w j*(ppNorm j:ℂ)^(-z) := by
  have h : localPower (N j.1) (w j.1) z =
      w j.1 * localPower (N j.1) 1 z := by simp [localPower]
  rw [powerTerm,h,mul_pow,← mul_assoc]
  have he := ppTerm_eq j z
  simp only [powerTerm] at he
  unfold twistWeight
  calc
    _ = w j.1^(j.2+1)*((ppLog j:ℂ)*localPower (N j.1) 1 z^(j.2+1)) := by
      change _ = w j.1^(j.2+1)*((Real.log (N j.1):ℂ)*localPower (N j.1) 1 z^(j.2+1))
      ring
    _ = _ := by rw [show (ppLog j:ℂ)*localPower (N j.1) 1 z^(j.2+1)=_ from he]; ring

theorem angular_mangoldt_LSeries {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) {z : ℂ} (hz : 1<z.re) :
    -logDeriv (angularL ht hn hr k) z = LSeries (twistedCoeff (W ht hn hr k)) z := by
  let w := W ht hn hr k
  have hw p : ‖w p‖≤1 := (Wnorm ht hn hr k p).le
  have he : logDeriv (angularL ht hn hr k) z =
      logDeriv (fun s => exp (∑' p : PS, localLog (N p) (w p) s)) z := by
    have hopen : IsOpen {w : ℂ | 1<w.re} := isOpen_lt continuous_const Complex.continuous_re
    apply Filter.EventuallyEq.eq_of_nhds
    apply logDeriv_congr_nhds
    filter_upwards [hopen.mem_nhds (show z ∈ {w : ℂ | 1<w.re} from hz)] with u hu
    exact angularL_logEuler_eq ht hn hr k hu
  rw [he,negative_logDeriv_eq_prime_powers N w N_ge_two hw (N_summable ht hn hr) hz]
  simp_rw [twist_powerTerm]
  have hs : Summable (fun j : PP => ‖twistWeight w j*(ppNorm j:ℂ)^(-z)‖) := by
    simpa only [twist_powerTerm] using powerTerm_summable_sigma N w N_ge_two hw
      (N_summable ht hn hr) hz
  exact group_tsum_eq_LSeries ppNorm (twistWeight w) ppNorm_ne_zero z hs

end
end GoldbachDot.HinzAngularMangoldt

end

section
namespace GoldbachDot.HinzTwistedTauberian
open Complex Filter Set
open scoped BigOperators Topology

noncomputable def countDiv (f : ℕ → ℝ) (x : ℝ) :=
  (∑ n ∈ Finset.Icc 0 ⌊x⌋₊,f n)/x

 


theorem real_twist_zero {f a : ℕ → ℝ} {C A : ℝ} {G H : ℂ → ℂ}
    (hbound : ∀ n, ∑ i ∈ Finset.range n,a i ≤ C*n)
    (hdom : ∀ n, |f n|≤a n)
    (hGc : ContinuousOn G {z : ℂ | 1≤z.re})
    (hHc : ContinuousOn H {z : ℂ | 1≤z.re})
    (hG : EqOn G (fun z => LSeries (fun n => (a n:ℂ)) z-(A:ℂ)/(z-1)) {z : ℂ | 1<z.re})
    (hH : EqOn H (LSeries (fun n => (f n:ℂ))) {z : ℂ | 1<z.re})
    (hsa : ∀ {z : ℂ}, 1<z.re → LSeriesSummable (fun n => (a n:ℂ)) z)
    (hsf : ∀ {z : ℂ}, 1<z.re → LSeriesSummable (fun n => (f n:ℂ)) z) :
    Tendsto (countDiv f) atTop (𝓝 0) := by
  let b n := a n + f n
  have ha n : 0≤a n := (abs_nonneg _).trans (hdom n)
  have hb n : 0≤b n := by dsimp [b]; linarith [(abs_le.mp (hdom n)).1]
  have hbupper n : b n ≤ 2*a n := by dsimp [b]; linarith [(abs_le.mp (hdom n)).2]
  have hbb (n : ℕ) : ∑ i ∈ Finset.range n,b i ≤ (2*C)*n := by
    calc
      _ ≤ ∑ i ∈ Finset.range n,2*a i := Finset.sum_le_sum (fun i _ => hbupper i)
      _ = 2*(∑ i ∈ Finset.range n,a i) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2*(C*n) := mul_le_mul_of_nonneg_left (hbound n) (by norm_num)
      _ = _ := by ring
  have hAB : Tendsto (countDiv a) atTop (𝓝 A) :=
    WienerIkehara.tendsto_sum_div hbound hGc hG ha
  have hGB : EqOn (fun z => G z+H z) (fun z => LSeries (fun n => (b n:ℂ)) z-
      (A:ℂ)/(z-1)) {z : ℂ | 1<z.re} := by
    intro z hz
    have e : (fun n => (b n:ℂ))=(fun n => (a n:ℂ))+(fun n => (f n:ℂ)) := by
      funext n
      exact Complex.ofReal_add _ _
    change G z+H z=LSeries (fun n => (b n:ℂ)) z-_
    rw [hG hz,hH hz,e,LSeries_add (hsa hz) (hsf hz)]
    ring
  have hBB : Tendsto (countDiv b) atTop (𝓝 A) :=
    WienerIkehara.tendsto_sum_div hbb (hGc.add hHc) hGB hb
  convert hBB.sub hAB using 1
  · funext x
    simp [countDiv,b,Finset.sum_add_distrib,add_div]
  · rw [sub_self]

open scoped ComplexConjugate
private theorem conj_term (f : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    LSeries.term (fun k => conj (f k)) z n = conj (LSeries.term f (conj z) n) := by
  by_cases hn : n=0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,map_div₀]
  rw [Complex.cpow_conj (n:ℂ) z (by
    rw [show (n:ℂ)=((n:ℝ):ℂ) by simp, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
    exact Real.pi_ne_zero.symm)]
  simp

theorem re_twist_zero {f : ℕ → ℂ} {a : ℕ → ℝ} {C A : ℝ} {G H : ℂ → ℂ}
    (hbound : ∀ n, ∑ i ∈ Finset.range n,a i ≤ C*n)
    (hdom : ∀ n, ‖f n‖≤a n)
    (hGc : ContinuousOn G {z : ℂ | 1≤z.re})
    (hHc : ContinuousOn H {z : ℂ | 1≤z.re})
    (hG : EqOn G (fun z => LSeries (fun n => (a n:ℂ)) z-(A:ℂ)/(z-1)) {z : ℂ | 1<z.re})
    (hH : EqOn H (LSeries f) {z : ℂ | 1<z.re})
    (hsa : ∀ {z : ℂ}, 1<z.re → LSeriesSummable (fun n => (a n:ℂ)) z)
    (hsf : ∀ {z : ℂ}, 1<z.re → LSeriesSummable f z) :
    Tendsto (countDiv (fun n => (f n).re)) atTop (𝓝 0) := by
  let fbar n := conj (f n)
  let Hbar z := conj (H (conj z))
  have hsbar {z : ℂ} (hz : 1<z.re) : LSeriesSummable fbar z := by
    have h := (hsf (z := conj z) (by simpa using hz)).hasSum
    exact (Complex.hasSum_conj'.2 h).summable.congr (fun n => (conj_term f z n).symm)
  have hebar : EqOn Hbar (LSeries fbar) {z : ℂ | 1<z.re} := by
    intro z hz
    change conj (H (conj z)) = _
    rw [hH (show conj z ∈ {u : ℂ | 1<u.re} from by simpa using hz)]
    exact ((Complex.hasSum_conj'.2 (hsf (z := conj z) (by simpa using hz)).hasSum).congr_fun
      (fun n => conj_term f z n)).tsum_eq.symm
  have he : (fun n => ((f n).re:ℂ)) = (1/2:ℂ) • (f+fbar) := by
    funext n
    apply Complex.ext <;> simp [fbar,div_re, div_im] <;> ring
  have hHC : ContinuousOn Hbar {z : ℂ | 1≤z.re} :=
    (Complex.continuous_conj.continuousOn.comp hHc (mapsTo_image H _)).comp
      Complex.continuous_conj.continuousOn (fun z hz => by simpa using hz)
  apply real_twist_zero hbound (fun n => (abs_re_le_norm _).trans (hdom n)) hGc
    ((continuousOn_const.mul (hHc.add hHC)) : ContinuousOn (fun z => (1/2:ℂ)*(H z+Hbar z)) _)
    hG ?_ hsa (fun hz => by rw [he]; exact ((hsf hz).add (hsbar hz)).smul (1/2))
  intro z hz
  change (1/2:ℂ)*(H z+Hbar z) = _
  rw [he,LSeries_smul,LSeries_add (hsf hz) (hsbar hz),hH hz,hebar hz]

theorem im_twist_zero {f : ℕ → ℂ} {a : ℕ → ℝ} {C A : ℝ} {G H : ℂ → ℂ}
    (hbound : ∀ n, ∑ i ∈ Finset.range n,a i ≤ C*n)
    (hdom : ∀ n, ‖f n‖≤a n)
    (hGc : ContinuousOn G {z : ℂ | 1≤z.re})
    (hHc : ContinuousOn H {z : ℂ | 1≤z.re})
    (hG : EqOn G (fun z => LSeries (fun n => (a n:ℂ)) z-(A:ℂ)/(z-1)) {z : ℂ | 1<z.re})
    (hH : EqOn H (LSeries f) {z : ℂ | 1<z.re})
    (hsa : ∀ {z : ℂ}, 1<z.re → LSeriesSummable (fun n => (a n:ℂ)) z)
    (hsf : ∀ {z : ℂ}, 1<z.re → LSeriesSummable f z) :
    Tendsto (countDiv (fun n => (f n).im)) atTop (𝓝 0) := by
  let F : ℕ→ℂ := (-I : ℂ) • f
  have he : (fun n => (F n).re) = fun n => (f n).im := by
    funext n
    simp [F,Complex.mul_re]
  rw [←he]
  apply re_twist_zero hbound (f := F) (H := fun z => -I*H z) ?_ hGc
    (continuousOn_const.mul hHc) hG ?_ hsa (fun hz => (hsf hz).smul _)
  · intro n
    simpa [F] using hdom n
  · intro z hz
    rw [LSeries_smul,←hH hz]

end GoldbachDot.HinzTwistedTauberian

end

section
namespace GoldbachDot.HinzAngularIdealPNT
open Complex Set Filter Asymptotics
open HinzGoldenSlope HinzAbelContinuation HinzMitsuiNormGrouping HinzMitsuiAngularContinuation
open HinzMitsuiAngularSeries HinzAngularZeroFreeStrip HinzGoldenEulerBoundary HinzAngularDiskData HinzAngularHorizontal HinzGoldenEuler
open HinzPrincipalMangoldt HinzPrimeNormArithmetic HinzAngularMangoldt HinzTwistedTauberian
open HinzPrimePsiBridge
open scoped Topology Classical

theorem twistedCoeff_le {w : PS→ℂ} (hw : ∀ p, ‖w p‖≤1) (n : ℕ) :
    ‖twistedCoeff w n‖≤mangoldtCoeff n := by
  let e := primePowerFiberEquiv n
  letI := Fintype.ofEquiv _ e.symm
  unfold twistedCoeff mangoldtCoeff
  rw [tsum_fintype,tsum_fintype]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [twistWeight,norm_mul,norm_pow,Complex.norm_of_nonneg (ppLog_nonneg j.1)]
  exact mul_le_of_le_one_right (ppLog_nonneg j.1) (pow_le_one₀ (norm_nonneg _) (hw _))

theorem summable_of_dominated {f : ℕ→ℂ} (hf : ∀ n, ‖f n‖≤mangoldtCoeff n)
    {z : ℂ} (hz : 1<z.re) : LSeriesSummable f z := by
  apply LSeriesSummable_of_sum_norm_bigO (r:=1) _ zero_le_one hz
  refine IsBigO.of_bound (2*(2*(Real.log 4+4))) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hsum : (∑ i∈Finset.Icc 1 n,‖f i‖) ≤ (2*(Real.log 4+4))*((n:ℝ)+1) := by
    have hh := Finset.sum_le_sum (s:=Finset.Icc 1 n) (fun i _ => hf i)
    have hs : Finset.Icc 1 n ⊆ Finset.range (n+1) := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
    refine hh.trans ((Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun i _ _ => mangoldtCoeff_nonneg i)).trans ?_)
    simpa using mangoldtCoeff_sum_range_le (n+1)
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  rw [Real.rpow_one,Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  nlinarith only [hsum, mul_nonneg (show 0≤Real.log 4+4 by
    linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤4)]) (sub_nonneg.mpr hn')]

theorem angular_boundary {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) {k : ℤ}
    (hk : k≠0) :
    ∃ H : ℂ→ℂ, ContinuousOn H {z : ℂ | 1≤z.re} ∧
      Set.EqOn H (LSeries (twistedCoeff (W ht hn hr k))) {z : ℂ | 1<z.re} := by
  let F := continued (centeredCoeff ht hn hr k)
  obtain ⟨C,D,hC,hD,hz⟩ := nonzero_integer_mode_zero_free_strip ht hn hr
  have hnz (z : ℂ) (h : 1≤z.re) : F z≠0 := by
    have hpos : 0 < 1+3*C+4*uniformError k z.im+uniformError (2*k) (2*z.im) := by
      nlinarith [uniformError_nonneg k z.im,uniformError_nonneg (2*k) (2*z.im)]
    have hge : 1-D/(1+3*C+4*uniformError k z.im+uniformError (2*k) (2*z.im))≤z.re :=
      (sub_le_self _ (div_nonneg hD.le hpos.le)).trans h
    have he : (z.re:ℂ)+I*(z.im:ℂ)=z := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    simpa only [F,he] using hz k z.im z.re hk hge
  refine ⟨fun z => -logDeriv F z,?_,?_⟩
  · have hop : IsOpen {z : ℂ | (1:ℝ)/2<z.re} := isOpen_lt continuous_const Complex.continuous_re
    intro z hz'
    have hloc : z∈{u : ℂ | (1:ℝ)/2<u.re} := by
      change (1:ℝ)/2<z.re; linarith [show 1≤z.re from hz']
    have ha := (angular_centered_holomorphic ht hn hr k).analyticOnNhd hop z hloc
    have hc : ContinuousAt (logDeriv F) z := by
      rw [show logDeriv F = fun z => deriv F z / F z from rfl]
      exact ha.deriv.continuousAt.div ha.continuousAt (hnz z hz')
    exact hc.neg.continuousWithinAt
  · intro z hz'
    have hlog : logDeriv F z = logDeriv (angularL ht hn hr k) z := by
      apply Filter.EventuallyEq.eq_of_nhds
      apply logDeriv_congr_nhds
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz'] with w hw
      rw [show F w = _ from nonzero_mode_agrees ht hn hr k hk hw,angularL,
        angularCoeff_tsum_eq ht hn hr k w hw]
    exact (congrArg Neg.neg hlog).trans (angular_mangoldt_LSeries ht hn hr k hz')

 

theorem angular_modes_zero {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) {k : ℤ}
    (hk : k≠0) :
    Tendsto (countDiv (fun n => (twistedCoeff (W ht hn hr k) n).re)) atTop (𝓝 0) ∧
    Tendsto (countDiv (fun n => (twistedCoeff (W ht hn hr k) n).im)) atTop (𝓝 0) := by
  obtain ⟨G,hGc,hG⟩ := tauberian_boundary_condition ht hn hr
  obtain ⟨H,hHc,hH⟩ := angular_boundary ht hn hr hk
  have hdom := twistedCoeff_le (fun p => (Wnorm ht hn hr k p).le)
  have hsa {z : ℂ} (hz : 1<z.re) :
      LSeriesSummable (fun n => (mangoldtCoeff n:ℂ)) z :=
    summable_of_dominated (fun n => by rw [Complex.norm_of_nonneg (mangoldtCoeff_nonneg n)]) hz
  exact ⟨re_twist_zero mangoldtCoeff_sum_range_le hdom hGc hHc hG hH hsa
    (summable_of_dominated hdom), im_twist_zero mangoldtCoeff_sum_range_le hdom hGc hHc hG hH
    hsa (summable_of_dominated hdom)⟩

end GoldbachDot.HinzAngularIdealPNT

end
