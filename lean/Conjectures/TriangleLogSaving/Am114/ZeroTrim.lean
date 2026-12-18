import Conjectures.TriangleLogSaving.Am114.KernelBound
namespace MEdge
open MeasureTheory Set AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
noncomputable section

def J2 : ℝ := ∑' n : ℕ, 1/((n:ℝ)+1)^2

theorem J2_nonneg : 0 ≤ J2 := tsum_nonneg (fun _ => by positivity)

theorem scalar_aux {x : ℝ} (hx : 1 ≤ x) :
    tiny (Real.log x) ≤ 6 ∧ tiny (Real.log x) * Real.log (x+3) ≤ 36 ∧
      Real.log (x+3) ≤ 6*Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hl := (root_power hx).2
  have hh : Real.log (x+3) ≤ 6*Real.sqrt x := by
    have h := Real.log_le_log (by positivity : 0 < x+3)
      (by linarith : x+3 ≤ 4*x)
    rw [Real.log_mul (by norm_num) hx0.ne'] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  rw [tiny,Real.exp_neg,Real.exp_log hx0,←div_eq_mul_inv]
  refine ⟨(div_le_iff₀ hx0).mpr ?_,?_,hh⟩
  · nlinarith [Real.sq_sqrt hx0.le]
  · rw [div_mul_eq_mul_div,div_le_iff₀ hx0]
    have h := mul_le_mul (show 2+2*Real.log x ≤ 6*Real.sqrt x by linarith) hh
      (Real.log_nonneg (by linarith : 1 ≤ x+3)) (by positivity)
    nlinarith [Real.sq_sqrt hx0.le]

theorem zsum_le {f : ℕ → ℂ} {g : ℕ → ℝ} (hg : Summable g) (h : ∀ n, ‖f n‖ ≤ g n) :
    ‖∑' n, f n‖ ≤ ∑' n, g n := by
  have hn := Summable.of_nonneg_of_le (fun i => norm_nonneg (f i)) h hg
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum h hg)

theorem trivial_bound {x : ℝ} (hx : 1 ≤ x) (s : ℝ) :
    ‖∑' n, plot (Real.log x) (-s) (trivialZetaZero n)‖ ≤ 12*J2 := by
  have hg : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<(2:ℕ))))
  refine (zsum_le (hg.mul_left (2*tiny (Real.log x)))
    (trivial_size (Real.log_nonneg hx) s)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_right (by linarith [(scalar_aux hx).1]) J2_nonneg

def cut (Z : ZetaZeroEnumeration) (L T s : ℝ) :=
  ∑ n ∈ posNum Z T, core L s (Z.zero n).im

def exterior (Z : ZetaZeroEnumeration) (T s : ℝ) (n : ℕ) :=
  if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then (0:ℝ)
  else 4/(4+((Z.zero n).im-s)^2)

def lor (Z : ZetaZeroEnumeration) (s : ℝ) (n : ℕ) := 1/(4+((Z.zero n).im-s)^2)

theorem trim (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis)
    {L : ℝ} (hl : 0 ≤ L) (T s : ℝ) (hs : Summable (lor Z s))
    (hz : Summable (fun n => plot L (-s) (Z.zero n))) :
    ‖(∑' n, plot L (-s) (Z.zero n)) - cut Z L T s‖ ≤
      4*tiny L * (∑' n, lor Z s n) + 2 * (∑' n, exterior Z T s n) := by
  classical
  let keep (n : ℕ) := if n ∈ posNum Z T then core L s (Z.zero n).im else 0
  have hk (n) (hn : n ∉ posNum Z T) : keep n = 0 := by simp [keep,hn]
  have hk' : Summable keep := summable_of_ne_finset_zero hk
  have he : Summable (exterior Z T s) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (hs.mul_left 4)
    · intro n; unfold exterior; split <;> positivity
    · intro n
      unfold exterior lor
      split
      · positivity
      · rw [←mul_div_assoc,mul_one]
  have hcut : cut Z L T s = ∑' n, keep n := by
    rw [tsum_eq_sum hk]
    exact Finset.sum_congr rfl (fun n hn => by simp [keep,hn])
  rw [hcut,←hz.tsum_sub hk',←tsum_mul_left,←tsum_mul_left,
     ← (hs.mul_left (4*tiny L)).tsum_add (he.mul_left 2)]
  apply zsum_le ((hs.mul_left _).add (he.mul_left _))
  intro n
  have h := critical_bound hl s (Z.zero n).im
  rw [critPt_eta (root_re rh (Z.mem_strip n))] at h
  have hv : ‖core L s (Z.zero n).im - keep n‖ ≤ 2*exterior Z T s n := by
    unfold keep exterior
    simp only [mem_posNum_iff]
    split_ifs
    · simp
    · simpa only [sub_zero] using core_bound L s (Z.zero n).im
  exact (norm_sub_le_norm_sub_add_norm_sub _ (core L s (Z.zero n).im) _).trans
    (add_le_add h hv)

def capAt (T s : ℝ) := 1/(1+|s|) + 1/(1+|s-T|)

theorem capAt_nn (T s : ℝ) : 0 ≤ capAt T s := by unfold capAt; positivity

theorem inner_estimate (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ T x : ℝ, 3 ≤ T → T ≤ x → ∀ s ∈ Icc (0:ℝ) T,
    ‖primes x (-s) + cut Z (Real.log x) T s‖ ≤
      K*(1+Real.sqrt x*capAt T s) := by
  obtain ⟨C,hC,hZ⟩ := zero_cauchy_sum_le Z rh
  obtain ⟨D,hD,hO⟩ := out_cauchy_pointwise Z rh
  have hj := J2_nonneg
  refine ⟨90+144*C+12*D+12*J2,by positivity,?_⟩
  intro T x hT htx s hs
  have h3 : 2 ≤ T := by linarith
  have hx : 1 ≤ x := by linarith
  have ht0 : 1 ≤ Real.sqrt T := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ T by linarith)
  have hs0 := hs.1
  have hst := hs.2
  have hlog := scalar_aux hx
  have hlog2 := Real.log_le_log (by linarith : (0:ℝ) < T+3) (add_le_add_left htx 3)
  have hnon := capAt_nn T s
  have hcap : capAt T s = 1/(1+s) + 1/(1+(T-s)) := by
    unfold capAt
    rw [abs_of_nonneg hs0,abs_of_nonpos (sub_nonpos.mpr hst),neg_sub]
  obtain ⟨hz,_,hf⟩ := formula Z hx (-s)
  obtain ⟨hl,hl'⟩ := hZ s
  have hrest := trim Z rh (Real.log_nonneg hx) T s hl hz
  have hinner : 4*tiny (Real.log x)*(∑' n, lor Z s n) ≤ 144*C := by
    have hZ' : (∑' n, lor Z s n) ≤ C*Real.log (x+3) := by
      apply hl'.trans
      rw [abs_of_nonneg hs0]
      gcongr
      linarith
    have hn := tiny_nn (Real.log_nonneg hx)
    apply (mul_le_mul_of_nonneg_left hZ' (show 0 ≤ 4*tiny (Real.log x) by positivity)).trans
    nlinarith [mul_le_mul_of_nonneg_right hlog.2.1 hC.le]
  have houter : 2*(∑' n, exterior Z T s n) ≤ 2*D*(6*Real.sqrt x*capAt T s+1) := by
    apply (mul_le_mul_of_nonneg_left (hO T h3 s hs) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply add_le_add _ ((div_le_one (by linarith : 0 < Real.sqrt T)).mpr ht0)
    rw [show Real.log (T+3)/(1+s)+Real.log (T+3)/(1+(T-s)) = Real.log (T+3)*capAt T s
      by rw [hcap];ring]
    exact mul_le_mul_of_nonneg_right (hlog2.trans hlog.2.2) hnon
  have hp : ‖plot (Real.log x) (-s) 1‖ ≤ 90*Real.sqrt x * capAt T s := by
    apply (pole_size hx s).trans
    rw [capAt,mul_add,←mul_div_assoc,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  rw [hf,show ∀ a b c d : ℂ, a-b-c+d = a-(b-d)-c from fun a b c d => by ring]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add hp (hrest.trans
    (add_le_add hinner houter)))) (trivial_bound hx s)).trans
  have hn : 0 ≤ Real.sqrt x * capAt T s := by positivity
  nlinarith [mul_nonneg hC.le hn,mul_nonneg hj hn]

end
end MEdge
