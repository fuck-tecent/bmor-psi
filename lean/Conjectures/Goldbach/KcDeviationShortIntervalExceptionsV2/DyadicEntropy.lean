import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.ConditionalLaw

open Finset Real
namespace ShortIntervalExceptions.Spectrum
noncomputable section

def entropyGain (X : Law) (n : ℕ) := entropy (X^n)-entropy X
def jointGain (X Y : Law) (n : ℕ) := entropyGain X n + entropyGain Y n

lemma entropyGain_mono (X : Law) (hX : total X=1) {u v : ℕ} (huv : u ≤ v) :
    entropyGain X u ≤ entropyGain X v := by
  have h := entropy_mul_mono (X^(v-u)) (X^u) (total_pow X hX _)
  rw [← pow_add,Nat.sub_add_cancel huv] at h
  exact sub_le_sub_right h _

/-- The two inequalities for the conditional competitors telescope to (78).
The auxiliary sequence c represents their average conditional distance. -/
theorem telescope_distance (b c G : ℕ → ℝ) (lam : ℝ) (hG : G 1=0)
    (hchain : ∀ n, 1 ≤ n → b (n+1)+c n ≤ b 1+b n)
    (hmin : ∀ n, 1 ≤ n → b 1-(lam/2)*(G (n+1)-G n) ≤ c n)
    {n : ℕ} (hn : 1 ≤ n) : b n ≤ b 1+(lam/2)*G n := by
  induction n, hn using Nat.le_induction with
  | base => simp [hG]
  | succ n hn ih => linarith [hchain n hn,hmin n hn]

private theorem dyadic_envelope (G : ℕ → ℝ) {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hG : G 1=0) (hstep : ∀ n, 1 ≤ n → G (2*n) ≤ a*G n+b) (j : ℕ) :
    G (2^j) ≤ b*j*a^j := by
  induction j with
  | zero => simp [hG]
  | succ j ih =>
    rw [pow_succ',Nat.cast_succ]
    calc
      _ ≤ a*G (2^j)+b := hstep _ (Nat.one_le_pow _ _ (by decide))
      _ ≤ a*(b*j*a^j)+b := by gcongr
      _ ≤ _ := by
        rw [pow_succ]
        have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ ha (n := j+1)) hb
        rw [pow_succ] at hh
        linarith only [hh]

/-- From (78) and the one-step sum/difference inequality to the growth half of
(79), uniformly for *all* n in the stated range, not just powers of two. -/
theorem growth_of_distance (X Y : Law) (hX : total X=1) (hY : total Y=1)
    (b : ℕ → ℝ) {D : ℝ} (hD : 1 ≤ Real.log D) (hDp : 0 < D)
    (hb : 0 ≤ b 1) (hbase : b 1 ≤ 3*D)
    (h78 : ∀ n, 1 ≤ n → b n ≤ b 1+ (1/(2000*Real.log D)/2)*jointGain X Y n)
    (hdouble : ∀ n, 1 ≤ n → jointGain X Y (2*n)-jointGain X Y n ≤ 12*b n)
    {n : ℕ} (hn : 1 ≤ n) (hN : (n:ℝ) ≤ D^8) :
    entropyGain X n ≤ (400*D)*Real.log n := by
  have hlog : 0 < Real.log D := by linarith
  by_cases he : n=1
  · simp [he,entropyGain]
  have hn₂ : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have htwo : 1/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hn₂
  let j := ⌈Real.log n / Real.log 2⌉₊
  have hfrac : 0 ≤ Real.log n/Real.log 2 := by apply div_nonneg <;> linarith
  have hround : (n:ℝ) ≤ (2:ℝ)^j := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ (by linarith)).mp (Nat.le_ceil _)
  have hfrac' : Real.log n / Real.log 2 ≤ 2*Real.log n := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg (show 0 ≤ Real.log n by linarith) (show 0 ≤ Real.log 2-1/2 by linarith)]
  have hj₁ := Nat.ceil_lt_add_one hfrac
  change (j:ℝ) < _ at hj₁
  have hjshort : (j:ℝ) ≤ 4*Real.log n := by linarith
  have hl := Real.log_le_log (by positivity) hN
  rw [Real.log_pow] at hl
  have hjlong : (j:ℝ) ≤ 17*Real.log D := by norm_num at hl; linarith
  let lam := 1/(2000*Real.log D)
  let a := 1+6*lam
  have hlam : 0 ≤ lam := by dsimp [lam]; positivity
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hsmall : a^j ≤ 2 := calc
    _ ≤ (Real.exp (6*lam))^j := pow_le_pow_left₀ (by linarith) (by dsimp [a]; linarith [Real.add_one_le_exp (6*lam)]) _
    _ = Real.exp ((j:ℝ)*(6*lam)) := (Real.exp_nat_mul ..).symm
    _ ≤ Real.exp (Real.log 2) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (17*Real.log D)*(6*lam) := by gcongr
        _ = 102/2000 := by dsimp [lam]; field_simp; ring
        _ ≤ _ := by linarith
    _ = _ := Real.exp_log (by norm_num)
  have step (k : ℕ) (hk : 1 ≤ k) : jointGain X Y (2*k) ≤ a*jointGain X Y k+12*b 1 := by
    have h := h78 k hk
    change b k ≤ b 1+lam/2*jointGain X Y k at h
    dsimp only [a]
    linarith [hdouble k hk]
  have henv := dyadic_envelope (jointGain X Y) ha (show 0 ≤ 12*b 1 by positivity)
    (by simp [jointGain,entropyGain]) step j
  have hnon := entropyGain_mono Y hY (show 1 ≤ 2^j from Nat.one_le_pow _ _ (by decide))
  simp [entropyGain] at hnon
  calc
    _ ≤ entropyGain X (2^j) := entropyGain_mono X hX (by exact_mod_cast hround)
    _ ≤ jointGain X Y (2^j) := by unfold jointGain entropyGain; linarith
    _ ≤ 12*b 1*j*a^j := henv
    _ ≤ 12*(3*D)*(4*Real.log n)*2 := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hDp.le (show 0 ≤ Real.log n by linarith)]

/-- The comparison at the uniform law gives the other half of (79). -/
lemma reference_of_penalty {D u : ℝ} (hD : 0 < D) (hlog : 0 < Real.log D)
    (hcomp : (1/(2000*Real.log D))*u ≤ 3*D) :
    u ≤ 15*(400*D)*Real.log (400*D) := by
  have hden : 0 < 2000*Real.log D := by positivity
  have hh : u/(2000*Real.log D) ≤ 3*D := by simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul] using hcomp
  have hl := (div_le_iff₀ hden).mp hh
  have he := Real.log_le_log hD (show D ≤ 400*D by linarith)
  nlinarith [mul_le_mul_of_nonneg_left he hD.le]


def conditionalCost (cost : Law → Law → ℝ) (X Y : Law) (n : ℕ) :=
  mean (X*X^n) (fun s => mean (Y*Y^n) (fun t =>
    cost (givenSum X (X^n) s) (givenSum Y (Y^n) t)))

/-- For a minimizing pair, the conditional chain inequality is the one
remaining input to the telescope. No conditional entropy penalty is assumed. -/
theorem distance_of_chain (A : Finset ℤ) (X Y : Law) (cost : Law → Law → ℝ)
    (hX : total X=1) (hY : total Y=1) (hxA : atoms X ⊆ A) (hyA : atoms Y ⊆ A)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hmin : ∀ P Q : Law, total P=1 → total Q=1 → atoms P ⊆ A → atoms Q ⊆ A →
      cost X Y+lam*(distUniform X A+distUniform Y A) ≤
      cost P Q+lam*(distUniform P A+distUniform Q A))
    (hchain : ∀ k, 1 ≤ k → cost (X^(k+1)) (Y^(k+1)) + conditionalCost cost X Y k ≤
        cost X Y + cost (X^k) (Y^k)) {n : ℕ} (hn : 1 ≤ n) :
    cost (X^n) (Y^n) ≤ cost X Y+(lam/2)*jointGain X Y n := by
  let b := fun k : ℕ => cost (X^k) (Y^k)
  have hb : b 1=cost X Y := by simp [b]
  rw [← hb]
  apply telescope_distance b (conditionalCost cost X Y) (jointGain X Y) lam (by simp [jointGain,entropyGain]) _ _ hn
  · intro k hk; rw [hb]; exact hchain k hk
  · intro k _
    rw [hb]
    have hh := conditional_competitors A X Y (X^k) (Y^k) cost hX hY (total_pow X hX _) (total_pow Y hY _)
      hxA hyA hlam hmin
    unfold jointGain entropyGain
    calc
      _ = cost X Y-lam/2*((entropy (X*X^k)-entropy (X^k))+(entropy (Y*Y^k)-entropy (Y^k))) := by
        rw [pow_succ' X k,pow_succ' Y k]; ring
      _ ≤ _ := hh


end
end ShortIntervalExceptions.Spectrum
