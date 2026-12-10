import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.EntropyMinimizer

open Finset Real
open scoped Pointwise
namespace ShortIntervalExceptions.Spectrum
noncomputable section

/-- Round the entropy scale up to a power of sixteen so its fourth root is
already a power of two. -/
private lemma choose_scale {K : ℝ} (hK : 1 ≤ K) :
    ∃ n : ℕ, let g := (2:ℝ)^n
      10^9 ≤ g ∧ 400*Real.log K ≤ g^4 ∧ g^4 ≤ 10^44*Real.log (2*K) := by
  let u : ℝ := max (10^40) (400*Real.log K)
  have hu : 1 ≤ u := (by norm_num : (1:ℝ) ≤ 10^40).trans (le_max_left ..)
  obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near hu (by norm_num : (1:ℝ)<16)
  refine ⟨k+1,?_⟩
  dsimp only
  have he (j : ℕ) : ((2:ℝ)^j)^4=16^j := by rw [← pow_mul,Nat.mul_comm j 4,pow_mul]; norm_num
  rw [he]
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ 2*K by linarith)
  have hk := Real.log_le_log (by linarith : 0<K) (show K ≤ 2*K by linarith)
  have hlog : 1/2 ≤ Real.log (2*K) := by linarith [Real.log_two_gt_d9]
  have hb : u ≤ (10^44/16)*Real.log (2*K) := by
    apply max_le <;> linarith
  refine ⟨?_,(le_max_right ..).trans hhi.le,?_⟩
  · by_contra! h
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^(k+1)) h.le 4
    rw [he] at hh
    have hlow : (10:ℝ)^40 ≤ u := le_max_left ..
    linarith
  · rw [pow_succ]
    linarith

private lemma cover_at_scale (A : Finset ℤ) (hA : A.Nonempty) {K : ℝ} (hK : 1 ≤ K)
    (hdbl : ((A+A).card:ℝ) ≤ K*A.card) (n : ℕ)
    (hg : (10:ℝ)^9 ≤ 2^n) (hKD : 400*Real.log K ≤ ((2:ℝ)^n)^4)
    (hC : ((2:ℝ)^n)^4 ≤ 10^44*Real.log (2*K)) :
    let d := ((2:ℝ)^n)^4
    ∃ (r : ℕ) (body : ProgressionLine.Body r) (φ : RankPacking.Lattice r →+ ℤ) (T : Finset ℤ),
      (r:ℝ) ≤ 400*10^44*Real.log (2*K) ∧ T ⊆ A ∧ (T.card:ℝ) ≤ 4*K*Real.exp (60*d*Real.log d) ∧
      ((ProgressionLine.image body φ).card:ℝ) ≤ 4*A.card*Real.exp (21*d*Real.log d) ∧
      A ⊆ T + ProgressionLine.image body φ := by
  let a : ℕ := 2^n
  let g := (a:ℝ)
  let d := g^4
  let D := d/400
  let e := 1/(4000*g^5)
  have eg : g = (2:ℝ)^n := by simp [g,a]
  rw [← eg] at hg hKD hC ⊢
  have gp : 0 < g := by linarith
  have g1 : 1 ≤ g := by linarith
  have gd : 10^9 ≤ d := hg.trans (le_self_pow₀ g1 (by decide : 4≠0))
  have eD : 400*D=d := by dsimp [D]; ring
  have Dp : 0 < D := by dsimp [D]; positivity
  have hlog : 1 ≤ Real.log D := by
    have h4 : 4 ≤ D := by dsimp [D]; linarith
    have ht := Real.log_le_log (by norm_num : (0:ℝ)<4) h4
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at ht
    norm_num at ht
    linarith [Real.log_two_gt_d9]
  have hlong : g^24 ≤ D^8 := by
    rw [show (24:ℕ)=3*8 by decide,pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    dsimp [D,d]
    rw [le_div_iff₀ (by norm_num)]
    calc
      _ ≤ g^3*g := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hshort : g^8+1 ≤ D^8 := by
    apply le_trans _ hlong
    have h8 := one_le_pow₀ g1 (n := 8)
    have h16 : 2 ≤ g^16 := (show 2 ≤ g by linarith).trans (le_self_pow₀ g1 (by decide : 16≠0))
    calc
      _ ≤ g^8*2 := by linarith
      _ ≤ g^8*g^16 := by gcongr
      _ = _ := by ring
  have havg : d*Real.log (g^8+1) ≤ g^8/32 := by
    have h8 := one_le_pow₀ g1 (n := 8)
    have hh : g^8+1 ≤ g^9 := by
      rw [pow_succ]
      nlinarith [mul_nonneg (show 0 ≤ g-2 by linarith) (show 0 ≤ g^8 by positivity)]
    have hl := Real.log_le_log (by positivity) hh
    rw [Real.log_pow] at hl
    norm_num at hl
    have hl' : Real.log (g^8+1) ≤ 9*g := by linarith [Real.log_le_sub_one_of_pos gp]
    have h3 : 288 ≤ g^3 := (show 288 ≤ g by linarith).trans (le_self_pow₀ g1 (by decide : 3≠0))
    have h := mul_le_mul_of_nonneg_left h3 (show 0 ≤ g^5 by positivity)
    dsimp only [d]
    nlinarith only [mul_le_mul_of_nonneg_left hl' (show 0 ≤ g^4 by positivity),h]
  have hcut : 21*d*Real.log d+Real.log 2 ≤ 2*g^16*e^2 := by
    have hl : Real.log d ≤ 4*g := by
      rw [show d=g^4 from rfl,Real.log_pow]; norm_num; linarith [Real.log_le_sub_one_of_pos gp]
    have he : 2*g^16*e^2 = g^6/8000000 := by
      dsimp [e]; field_simp; ring
    rw [he]
    have h5 := one_le_pow₀ g1 (n := 5)
    have h6 := mul_le_mul_of_nonneg_left hg (show 0 ≤ g^5 by positivity)
    have h := mul_le_mul_of_nonneg_left hl (show 0 ≤ d by positivity)
    dsimp only [d] at h ⊢
    nlinarith only [h5,h6,h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ceil_eq : (⌈400*d⌉₊:ℝ)=400*d := by
    have eq : 400*d = ((400*a^4 : ℕ):ℝ) := by simp [d,g]
    rw [eq,Nat.ceil_natCast]
  have hw : (g+(⌈400*d⌉₊:ℝ)*g)*e ≤ 1/8 := by
    rw [ceil_eq]
    dsimp [e,d]
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    have hh := le_self_pow₀ g1 (by decide : (5:ℕ)≠0)
    nlinarith only [hh,show 0 ≤ g by positivity]
  have root : d^(1/4:ℝ)=g := by
    rw [show d=g^4 from rfl,← Real.rpow_natCast,← Real.rpow_mul gp.le]
    norm_num
  have h := small_doubling_cover A hA (l := a^8) (m := a^16) (n := n) (D := D)
    (C := 10^44) (ε := e) (by dsimp [a]; positivity) (by dsimp [a]; positivity)
    (by linarith : 0<K) hdbl (by dsimp [D,d]; linarith) Dp hlog
  simp only [Nat.cast_pow,← show (a:ℝ)=g from rfl,eD,← eg] at h
  apply h
  · exact hshort
  · simpa only [← pow_add] using hlong
  · exact havg
  · change Real.log (g^8*g^16) ≤ 6*Real.log (g^4)
    rw [← pow_add,Real.log_pow,Real.log_pow]
    norm_num
    linarith
  · dsimp [e]; positivity
  · exact hcut
  · linarith
  · exact hC
  · exact root.le
  · exact hw

/-- A lattice cover with absolute rank and loss constants for every small-doubling set. -/
theorem concrete_cover (A : Finset ℤ) (hA : A.Nonempty) {K : ℝ} (hK : 1 ≤ K)
    (hdbl : ((A+A).card:ℝ) ≤ K*A.card) :
    ∃ d : ℝ, 1 ≤ d ∧ d ≤ 10^44*Real.log (2*K) ∧
    ∃ (r : ℕ) (body : ProgressionLine.Body r) (φ : RankPacking.Lattice r →+ ℤ) (T : Finset ℤ),
      (r:ℝ) ≤ 400*10^44*Real.log (2*K) ∧ T ⊆ A ∧ (T.card:ℝ) ≤ 4*K*Real.exp (60*d*Real.log d) ∧
      ((ProgressionLine.image body φ).card:ℝ) ≤ 4*A.card*Real.exp (21*d*Real.log d) ∧
      A ⊆ T + ProgressionLine.image body φ := by
  obtain ⟨n,hg,hKD,hC⟩ := choose_scale hK
  exact ⟨_,one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) ,hC,
    cover_at_scale A hA hK hdbl n hg hKD hC⟩

end
end ShortIntervalExceptions.Spectrum
