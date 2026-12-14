import Conjectures.Goldbach.PcSingleStepFourierMoments.VectorPole

noncomputable section
open Real Finset
namespace PCMom

variable {b m q M J a A B Y Z r : ℕ}

theorem rateV {b R : ℕ} (hc : R^50 ≤ b^3 * D^50) : val R ≤ (b:ℝ)^(3/50:ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (50:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),show (3/50:ℝ)*↑(50:ℕ) = ↑(3:ℕ) by norm_num,
    Real.rpow_natCast,val,div_pow,div_le_iff₀ (pow_pos dpos _)]
  exact_mod_cast hc

theorem pair_pay {U V : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V)
    (h : (M:ℝ) ≤ (M+1:ℝ)*(U+V)) (x y : ℕ) :
    val (M * min x y / (M+1)) ≤ val x*U + val y*V := by
  have hm : (0:ℝ) < M+1 := by positivity
  refine (fl _ (Nat.succ_pos M)).trans ?_
  rw [vm,Nat.cast_succ]
  refine le_trans (b := val (min x y)*(U+V)) ?_ ?_
  · rw [div_le_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_right h (nn (min x y))]
  · rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (vle (min_le_left _ _)) hu)
      (mul_le_mul_of_nonneg_right (vle (min_le_right _ _)) hv)

theorem phase_complement {s t : ℝ} {l u : ℕ} (h : |s|+|t| = 1/2)
    (hl : val l ≤ |s|) (hu : |s| ≤ val u) :
    val (5000000000-u) ≤ |t| ∧ |t| ≤ val (5000000000-l) := by
  constructor
  · exact subLo (abs_nonneg _) (by rw [half]; linarith)
  · exact le_trans (by rw [half]; linarith) (subHi _ _)

theorem rd (q J b r : ℕ) :
    remainderN b q J r (decay r) = remainderN b q J r 1320 := by
  by_cases h : r = 0
  · simp [remainderN,h]
  · rw [decay,ite_eq_right h]

def VCover (a A M q J Y Z : ℕ) :=
  Covers (fun i j => ∃ k k', vecTest a A M q J Y Z i j k k' = true) 0 2500000000

theorem pair_peak {U V H : ℝ} {f g : ℝ → ℝ}
    (h : Radix b m M a A J) (hp : 0 < M)
    (hr : r = 0 ∨ J ≤ r^2+1)
    (hf : Peak m M q (decay r) U H f) (hg : Peak m M q (decay r) V H g)
    (hlow : (M:ℝ) ≤ (M+1:ℝ)*(U+V)) (hc : VCover a A M q J Y Z)
    {s t : ℝ} (hs : |s| ≤ 1/4) (hst : |s|+|t| = 1/2) :
    val Z + samples b s f + samples b t g ≤ val Y + 2*remainderN b q J r 1320 := by
  obtain ⟨i,j,⟨k,k',hk⟩,hi,hj⟩ := vcovered hc (abs_nonneg _) hs
  obtain ⟨hi',hj'⟩ := phase_complement hst hi hj
  have hr' : r = 0 ∨ J ≤ r^2+1 ∧ decay r ≠ 0 := by
    by_cases he : r = 0
    · exact Or.inl he
    · exact Or.inr ⟨hr.resolve_left he,by simp [decay,he]⟩
  have h1 := hf.bound h k hr' hi hj (by linarith)
  have h2 := hg.bound h k' hr' hi' hj' (by linarith [abs_nonneg s])
  rw [vbill _ _ _ _ _ _ _ _ hp,rd] at h1 h2
  unfold vecTest at hk
  dsimp only at hk
  rw [decide_eq_true_eq] at hk
  have hh := vle hk
  rw [va,va,va] at hh
  have ht := hh.trans (add_le_add le_rfl (pair_pay hf.un hg.un hlow _ _))
  linarith only [ht,h1,h2]

theorem pair_both {U V H : ℝ} {f g : ℝ → ℝ}
    (h : Radix b m M a A J) (hp : 0 < M) (hr : r = 0 ∨ J ≤ r^2+1)
    (hf : Peak m M q (decay r) U H f) (hg : Peak m M q (decay r) V H g)
    (hlow : (M:ℝ) ≤ (M+1:ℝ)*(U+V)) (hc : VCover a A M q J Y Z)
    {s t : ℝ} (hst : |s|+|t| = 1/2) :
    val Z + samples b s f + samples b t g ≤ val Y + 2*remainderN b q J r 1320 := by
  by_cases hs : |s| ≤ 1/4
  · exact pair_peak h hp hr hf hg hlow hc hs hst
  rw [add_right_comm]
  exact pair_peak h hp hr hg hf (by rwa [add_comm V U]) hc (by linarith) (by linarith)

theorem phase_pair (hb : Odd b) (v : ℝ) :
    ∃ s t : ℝ, ∃ i j : ℤ, v = s+i ∧ v+(b:ℝ)/2 = t+j ∧ |s|+|t|=1/2 := by
  obtain ⟨k,rfl⟩ := hb
  let s := v - round v
  have hs : |s| ≤ 1/2 := abs_sub_round v
  have he : v = s+round v := by unfold s; ring
  by_cases h : 0 ≤ s
  · rw [abs_of_nonneg h] at hs
    refine ⟨s,s-1/2,round v,round v+k+1,he,?_,?_⟩
    · push_cast
      linarith
    · rw [abs_of_nonneg h,abs_of_nonpos (by linarith : s-1/2 ≤ 0)]
      ring
  · rw [abs_of_neg (lt_of_not_ge h)] at hs
    refine ⟨s,s+1/2,round v,round v+k,he,?_,?_⟩
    · push_cast
      linarith
    · rw [abs_of_neg (lt_of_not_ge h),abs_of_nonneg (by linarith : 0 ≤ s+1/2)]
      ring

theorem Two.lowM {u v : ℝ} {X : ℝ → ℝ} (h : Two m u v X) (hm : M ≤ m) :
    (M:ℝ) ≤ (M+1:ℝ)*(u^2+v^2) := by
  have he : (M:ℝ) ≤ m := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m+1 by positivity)
  linarith only [he,mul_le_mul_of_nonneg_left h.low (show (0:ℝ) ≤ M+1 by positivity)]

def Vector (b m : ℕ) := ∀ (u v : ℝ) (X : ℝ → ℝ), Two m u v X →
  ∀ t : ℝ, samples b t (fun x => X x ^ 2) = (b:ℝ)/m →
    samples b t (fun x => P (X x)) ≤ (b:ℝ)^(3/50:ℝ)

theorem viaVector {b₀ : ℕ} (h : Radix b m M a A J) (ha : 0 < a)
    (hq : 0 < q) (hp : 0 < M) (hb' : b₀ ≤ b) (hB : r = 0 → b ≤ B)
    (hr : r = 0 ∨ J ≤ r^2+1)
    (hz : vCost B a q J r = Z) (hY : Y^50 ≤ b₀^3*D^50)
    (hc : VCover a A M q J Y Z)
    (ho : Odd b) (hm : Odd m) (hM : M ≤ m) (hm' : 99 ≤ m) (hj : 2*(2*J+1) ≤ b) :
    Vector b m := by
  intro u v X hX w hw
  have hY' := rateV (R := Y) (b := b) (hY.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb' 3)))
  have h1 := sidePeak true hX hm hm' hp hM hq r
  have h2 := sidePeak false hX.swap hm hm' hp hM hq r
  rw [add_comm (v^2) (u^2)] at h2
  have he := vector_energy hX h.bp w hw q r
  obtain ⟨s,t,i,j,h0,h3,h4⟩ := phase_pair ho w
  have hs : samples b w (side true q r X) = samples b s (side true q r X) := by
    rw [h0,sample_shift h.bp h1.per]
  rw [hs,h3,sample_shift h.bp h2.per] at he
  have hh := pair_both h hp hr h1 h2 (hX.lowM hM) hc h4
  have hu := vectorCost h ha hq hj hB
  rw [hz,show (if r = 0 then (b:ℝ)*cap (val q) else 0) = (b:ℝ)*base q r by
    unfold base
    split <;> simp] at hu
  linarith only [he,hu,hh,hY']

end PCMom
