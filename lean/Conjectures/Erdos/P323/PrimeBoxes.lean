import Mathlib
/-
Erdős 323. Peilin Liu and OpenAI Dot, adapted for Goldbach and v4.36.0.
https://github.com/peilinliu66-dev/number-theory-notes/tree/4806cba98f15e64781335a06422da12e14761411/Erdos323
Arithmetic Jacobian results by OpenAI Math, with community ports on Goldbach.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
Count and statement copyright 2025–2026 The Formal Conjectures Authors.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes include grouping files, expanding local abbreviations, making instances
explicit, updating proofs, and identifying the two counting functions.
-/
-- PrimeBandsDot
section
open Filter Finset Real
open scoped Asymptotics
noncomputable section
namespace JSP269.PrimeBandsDot

lemma theta_half_eventually :
    ∀ᶠ x : ℝ in atTop, (log 2 / 2) * x ≤ Chebyshev.theta x := by
  have hε : 0 < log 2 / 16 := by positivity
  have hsm := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound hε
  filter_upwards [hsm, eventually_ge_atTop (4 : ℝ)] with x hs hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hl : 0 ≤ log x := log_nonneg hx1
  have hroot : 1 ≤ √x := Real.one_le_sqrt.mpr hx1
  have hroot_sq : (√x)^2 = x := Real.sq_sqrt hx0
  change ‖log x‖ ≤ (log 2 / 16) * ‖x ^ ((1 : ℝ) / 2)‖ at hs
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg x),
    Real.norm_of_nonneg hl] at hs
  have hxp : x + 2 ≤ x^2 := by nlinarith
  have hlog2 : log (x + 2) ≤ 2 * log x := by
    calc
      log (x + 2) ≤ log (x^2) := Real.log_le_log (by positivity) hxp
      _ = 2 * log x := by rw [Real.log_pow]; norm_num
  have h4 : log (x + 2) + 2 * √x * log x ≤ 4 * √x * log x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hroot) hl]
  have hprod := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * √x by positivity)
  have htheta := Chebyshev.theta_ge' hx1
  have hmain := mul_nonneg (show 0 ≤ x / 4 - 1 by linarith) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  nlinarith [hprod, h4, htheta, hmain, hroot_sq]

def harmonicPrimes (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, (p : ℝ)⁻¹

lemma harmonic_shell (n : ℕ) (hn : 2 ≤ n)
    (hθ : (log 2 / 2) * ((16*n : ℕ) : ℝ) ≤ Chebyshev.theta (16*n : ℕ)) :
    log 2 / (4 * log ((16*n : ℕ) : ℝ)) ≤
      harmonicPrimes (16*n) - harmonicPrimes n := by
  let b : ℕ := 16*n
  have hnb : n ≤ b := by dsimp [b]; omega
  have hb : (1 : ℝ) < b := by
    exact_mod_cast (show 1 < b from (by omega : 1 < n).trans_le hnb)
  have hLb : 0 < log (b : ℝ) := log_pos hb
  have hs : Nat.primesLE n ⊆ Nat.primesLE b := Nat.primesLE_mono hnb
  let s := Nat.primesLE b \ Nat.primesLE n
  have hS : ∑ p ∈ s, log (p : ℝ) =
      Chebyshev.theta b - Chebyshev.theta n := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    exact Finset.sum_sdiff_eq_sub hs
  have hH : ∑ p ∈ s, (p : ℝ)⁻¹ = harmonicPrimes b - harmonicPrimes n := by
    unfold harmonicPrimes
    exact Finset.sum_sdiff_eq_sub hs
  have hm : ∑ p ∈ s, log (p : ℝ) ≤
      ((b : ℝ) * log (b : ℝ)) * ∑ p ∈ s, (p : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp' := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp'.2.pos
    have hpb : (p : ℝ) ≤ b := by exact_mod_cast hp'.1
    have hlog := Real.log_le_log hp0 hpb
    calc
      log (p : ℝ) ≤ log (b : ℝ) := hlog
      _ ≤ ((b : ℝ) * log (b : ℝ)) * (p : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hp0]
        nlinarith [mul_le_mul_of_nonneg_right hpb hLb.le]
  rw [hS, hH] at hm
  have hl4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
  have hu := Chebyshev.theta_le_log4_mul_x (show 0 ≤ (n : ℝ) by positivity)
  rw [hl4] at hu
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb0 : 0 < (b : ℝ) := zero_lt_one.trans hb
  have hbEq : (b : ℝ) = 16 * (n : ℝ) := by simp [b]
  have hl₂ : 0 < log (2 : ℝ) := by positivity
  change log 2 / (4 * log (b : ℝ)) ≤ harmonicPrimes b - harmonicPrimes n
  rw [div_le_iff₀ (by positivity)]
  have hlow : (log 2 / 2) * (b : ℝ) ≤ Chebyshev.theta b := hθ
  have hnL : 0 ≤ (n : ℝ) * log 2 :=
    mul_nonneg hn0.le hl₂.le
  have hpaid : (b : ℝ) * log 2 ≤
      4 * (Chebyshev.theta b - Chebyshev.theta n) := by
    rw [hbEq] at hlow ⊢
    nlinarith [hlow, hu, hnL]
  have hstep := hpaid.trans
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 4))
  apply (le_of_mul_le_mul_left · hb0)
  convert hstep using 1
  ring

lemma harmonic_pow_step_eventually :
    ∀ᶠ j : ℕ in atTop, 1 / (16 * ((j+1 : ℕ) : ℝ)) ≤
      harmonicPrimes (16^(j+1)) - harmonicPrimes (16^j) := by
  have ht : Tendsto (fun j : ℕ => (16:ℝ)^(j+1)) atTop atTop := by
    rw [show (fun j : ℕ => (16:ℝ)^(j+1)) = (fun j : ℕ => (16:ℝ)^j) ∘ (fun j : ℕ => j+1) by rfl]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (16:ℝ))).comp
      (tendsto_add_atTop_nat 1)
  filter_upwards [theta_half_eventually.filter_mono ht, eventually_ge_atTop (1:ℕ)] with j hj hj1
  have hn : 2 ≤ (16:ℕ)^j := by
    calc
      2 ≤ (16:ℕ)^1 := by norm_num
      _ ≤ (16:ℕ)^j := Nat.pow_le_pow_right (by norm_num) hj1
  have hj' : (log 2 / 2) * ((16*(16^j) : ℕ) : ℝ) ≤
      Chebyshev.theta (16*(16^j) : ℕ) := by
    have he : ((16*(16^j) : ℕ) : ℝ) = (16:ℝ)^(j+1) := by
      push_cast
      rw [pow_succ, mul_comm]
    rw [he]
    exact hj
  have hs := harmonic_shell _ hn hj'
  have heq : 16*(16^j) = (16:ℕ)^(j+1) := by rw [pow_succ, mul_comm]
  rw [heq] at hs
  have hlog : log (16:ℝ) = 4 * log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, hlog] at hs
  have hlog2 : log (2:ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  convert hs using 1
  field_simp
  ring

lemma harmonic_pow_block {a b : ℕ} (hab : a ≤ b) (_hb : 0 < b)
    (hs : ∀ j ≥ a, 1 / (16 * ((j+1:ℕ):ℝ)) ≤
      harmonicPrimes (16^(j+1)) - harmonicPrimes (16^j)) :
    ((b-a:ℕ):ℝ) / (16 * (b:ℝ)) ≤
      harmonicPrimes (16^b) - harmonicPrimes (16^a) := by
  let c : ℝ := 1 / (16 * (b:ℝ))
  have hc (j : ℕ) (hj : a ≤ j) (hjb : j+1 ≤ b) :
      c ≤ harmonicPrimes (16^(j+1)) - harmonicPrimes (16^j) := by
    have h0 : (0:ℝ) < 16 * ((j+1:ℕ):ℝ) := by positivity
    have hle : (16:ℝ) * ((j+1:ℕ):ℝ) ≤ 16 * (b:ℝ) := by
      gcongr
    exact (one_div_le_one_div_of_le h0 hle).trans (hs j hj)
  have grow (t : ℕ) (ht : t ≤ b-a) :
      c * (t:ℝ) ≤ harmonicPrimes (16^(a+t)) - harmonicPrimes (16^a) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hprev := ih (by omega)
      have hn := hc (a+t) (by omega) (by omega)
      push_cast
      rw [show a + (t+1) = a+t+1 by omega]
      linarith
  have h := grow (b-a) le_rfl
  rw [Nat.add_sub_of_le hab] at h
  simpa [c, div_eq_mul_inv, mul_comm] using h

theorem prime_power_band {A B : ℕ} (hA : 1 ≤ A) (hAB : A < B) :
    ∀ᶠ J : ℕ in atTop,
      ((B-A:ℕ):ℝ) / (16 * (B:ℝ)) ≤ harmonicPrimes (16^(B*J)) - harmonicPrimes (16^(A*J)) := by
  obtain ⟨a₀,ha₀⟩ := eventually_atTop.mp harmonic_pow_step_eventually
  filter_upwards [eventually_ge_atTop (max 1 a₀)] with J hJ
  have hJ1 : 1 ≤ J := (le_max_left _ _).trans hJ
  have hJ0 : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hJmul : J ≤ A*J := by
    simpa using (Nat.mul_le_mul_right J hA)
  have haJ : a₀ ≤ A*J := (le_max_right _ _).trans (hJ.trans hJmul)
  have habJ : A*J ≤ B*J := Nat.mul_le_mul_right J hAB.le
  have hbJ : 0 < B*J := Nat.mul_pos (by omega) (by omega)
  have h := harmonic_pow_block habJ hbJ (fun j hj => ha₀ j (haJ.trans hj))
  have he : ((B*J-A*J:ℕ):ℝ)/(16*((B*J:ℕ):ℝ)) =
      ((B-A:ℕ):ℝ)/(16*(B:ℝ)) := by
    rw [← Nat.sub_mul, Nat.cast_mul, Nat.cast_mul]
    have hB0 : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
    field_simp
  rwa [he] at h

end JSP269.PrimeBandsDot
end
end

-- PrimeBoxesDot
section
open Finset
noncomputable section
namespace JSP269.PrimeBoxesDot

def letterProduct {L : ℕ} (h : Fin L → ℕ) : ℕ := ∏ i, h i

def factorReps {L : ℕ} (B : ℕ) (p : Fin L → Finset ℕ) :
    Finset ((Fin L → ℕ) × ℕ) :=
  (Fintype.piFinset p).biUnion (fun h => (range (B / letterProduct h)).image (fun a => (h,a)))

def represented {L : ℕ} (B : ℕ) (p : Fin L → Finset ℕ) : Finset ℕ :=
  (factorReps B p).image (fun w => (w.2+1) * letterProduct w.1)

lemma half_div_le (B H : ℕ) (hH : 0 < H) (hsize : 2*H ≤ B) :
    (B:ℝ) / (2*(H:ℝ)) ≤ (B / H : ℕ) := by
  have hQ : 1 ≤ B / H := (Nat.le_div_iff_mul_le hH).2 (by omega)
  have hRem := Nat.mod_lt B hH
  have hEq := Nat.div_add_mod B H
  have hB : B ≤ 2*H*(B/H) := by
    nlinarith [Nat.mul_le_mul_left H hQ]
  apply (div_le_iff₀ (by positivity)).2
  exact_mod_cast (show B ≤ (B/H)*(2*H) by simpa [mul_comm] using hB)

lemma factorReps_card {L : ℕ} (B : ℕ) (p : Fin L → Finset ℕ) :
    (factorReps B p).card = ∑ h ∈ Fintype.piFinset p, B / letterProduct h := by
  classical
  unfold factorReps
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ hh => (Prod.mk.inj hh).2),
       Finset.card_range]
  · intro h hh h' hh' hne
    refine Finset.disjoint_left.mpr fun w hw hw' => ?_
    obtain ⟨a, _, he⟩ := Finset.mem_image.mp hw
    obtain ⟨a', _, he'⟩ := Finset.mem_image.mp hw'
    exact hne ((Prod.mk.inj (he.trans he'.symm)).1)

theorem factorReps_mass {L : ℕ} (B : ℕ) (p : Fin L → Finset ℕ)
    (hprime : ∀ i, ∀ a ∈ p i, a.Prime)
    (hsize : ∀ h ∈ Fintype.piFinset p, 2*letterProduct h ≤ B) :
    (B : ℝ)/2 * (∏ i, ∑ a ∈ p i, (a : ℝ)⁻¹) ≤
      ((factorReps B p).card : ℝ) := by
  classical
  rw [factorReps_card, Nat.cast_sum, Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun h hh => ?_
  have hHp : 0 < letterProduct h := by
    unfold letterProduct
    exact Finset.prod_pos (fun i _ => (hprime i (h i) ((Fintype.mem_piFinset.mp hh) i)).pos)
  have hh' := half_div_le B _ hHp (hsize h hh)
  rw [Finset.prod_inv_distrib, ← Nat.cast_prod]
  change (B:ℝ)/2 * ((letterProduct h:ℕ):ℝ)⁻¹ ≤ (B / letterProduct h : ℕ)
  have hcast : (letterProduct h : ℝ) ≠ 0 := by positivity
  convert hh' using 1
  field_simp

def largeFactors (T x : ℕ) : Finset ℕ :=
  x.primeFactors.filter (fun p => T ≤ p)

lemma largeFactors_card {T x B K : ℕ} (hT : 1 < T) (hx : 0 < x)
    (hxB : x ≤ B) (hBK : B < T^(K+1)) :
    (largeFactors T x).card ≤ K := by
  let S := largeFactors T x
  have hsub : S ⊆ x.primeFactors := Finset.filter_subset _ _
  have hp : T^S.card ≤ ∏ p ∈ S, p := by
    simpa using (Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp hp).2) :
      (∏ _p ∈ S, T) ≤ ∏ p ∈ S, p)
  have hd : (∏ p ∈ S, p) ∣ x :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd x)
  by_contra h
  change ¬ S.card ≤ K at h
  have hK : K+1 ≤ S.card := by omega
  exact (not_le_of_gt hBK)
    ((Nat.pow_le_pow_right (by omega) hK).trans (hp.trans ((Nat.le_of_dvd hx hd).trans hxB)))

lemma mem_factorReps {L B : ℕ} {p : Fin L → Finset ℕ}
    {w : (Fin L → ℕ) × ℕ} (hw : w ∈ factorReps B p) :
    w.1 ∈ Fintype.piFinset p ∧ w.2 < B / letterProduct w.1 := by
  classical
  unfold factorReps at hw
  obtain ⟨h,hh,hwt⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hwt
  subst w
  exact ⟨hh, Finset.mem_range.mp ha⟩

lemma represented_fiber_le {L B T K x : ℕ} {p : Fin L → Finset ℕ}
    (hT : 1 < T) (hBK : B < T^(K+1))
    (hprime : ∀ i a, a ∈ p i → a.Prime)
    (hTbound : ∀ i a, a ∈ p i → T ≤ a) :
    ((factorReps B p).filter (fun w => (w.2+1)*letterProduct w.1=x)).card ≤ K^L := by
  classical
  let S := (factorReps B p).filter (fun w => (w.2+1)*letterProduct w.1=x)
  by_cases hs : S.Nonempty
  · obtain ⟨w,hw⟩ := hs
    obtain ⟨hwr,he⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwp,hwB⟩ := mem_factorReps hwr
    have hp0 : 0 < letterProduct w.1 :=
      Finset.prod_pos (fun i _ => (hprime i (w.1 i) (Fintype.mem_piFinset.mp hwp i)).pos)
    have hx : 0 < x := he ▸ Nat.mul_pos (Nat.succ_pos _) hp0
    have hxB : x ≤ B := by
      rw [← he]
      exact (Nat.le_div_iff_mul_le hp0).mp (by omega)
    have hcard : S.card ≤ (Fintype.piFinset (fun _ : Fin L => largeFactors T x)).card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro z hz
        obtain ⟨hzr,hez⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzp,_⟩ := mem_factorReps hzr
        apply Fintype.mem_piFinset.mpr
        intro i
        have hip := Fintype.mem_piFinset.mp hzp i
        have hd : z.1 i ∣ x := by
          rw [← hez, letterProduct]
          exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (dvd_mul_left _ _)
        exact Finset.mem_filter.mpr ⟨(Nat.mem_primeFactors.mpr
          ⟨hprime i _ hip,hd,hx.ne'⟩),hTbound i _ hip⟩
      · intro z hz w' hw' hze
        obtain ⟨hzr,hez⟩ := Finset.mem_filter.mp hz
        obtain ⟨hwr',hew⟩ := Finset.mem_filter.mp hw'
        obtain ⟨hzp,_⟩ := mem_factorReps hzr
        have hh0 : letterProduct z.1 ≠ 0 := (Finset.prod_pos
          (fun i _ => (hprime i (z.1 i) (Fintype.mem_piFinset.mp hzp i)).pos)).ne'
        have hmul := hez.trans hew.symm
        change z.1 = w'.1 at hze
        rw [← hze] at hmul
        exact Prod.ext hze (Nat.succ.inj (mul_right_cancel₀ hh0 hmul))
    refine hcard.trans ?_
    rw [Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left (largeFactors_card hT hx hxB hBK) _
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simpa [S, hempty]

theorem represented_mass {L B T K : ℕ} (p : Fin L → Finset ℕ)
    (hT : 1 < T) (hBK : B < T^(K+1))
    (hprime : ∀ i a, a ∈ p i → a.Prime)
    (hTbound : ∀ i a, a ∈ p i → T ≤ a)
    (hsize : ∀ h ∈ Fintype.piFinset p, 2*letterProduct h ≤ B) :
    (B : ℝ)/2 * (∏ i, ∑ a ∈ p i, (a : ℝ)⁻¹) ≤
    ((K^L : ℕ) : ℝ) * ((represented B p).card : ℝ) := by
  have hr : (factorReps B p).card ≤ K^L * (represented B p).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (fun _ h => Finset.mem_image_of_mem _ h) (K^L)
    intro b _
    exact represented_fiber_le hT hBK hprime hTbound
  exact (factorReps_mass B p hprime hsize).trans (by exact_mod_cast hr)

lemma mem_represented {L B x : ℕ} {p : Fin L → Finset ℕ}
    (hprime : ∀ i a, a ∈ p i → a.Prime) (hx : x ∈ represented B p) :
    0 < x ∧ x ≤ B ∧ ∀ i, ∃ h ∈ p i, h ∣ x := by
  classical
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hx
  obtain ⟨hwp,hwB⟩ := mem_factorReps hw
  have hH : 0 < letterProduct w.1 :=
    Finset.prod_pos fun i _ => (hprime i _ (Fintype.mem_piFinset.mp hwp i)).pos
  rw [← he]
  refine ⟨Nat.mul_pos (Nat.succ_pos _) hH,
    (Nat.le_div_iff_mul_le hH).mp (by omega), ?_⟩
  intro i
  exact ⟨w.1 i, Fintype.mem_piFinset.mp hwp i,
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (dvd_mul_left _ _)⟩

def powerWindows {L : ℕ} (a b : Fin L → ℕ) (J : ℕ) (i : Fin L) : Finset ℕ :=
  Nat.primesLE (16^(b i * J)) \ Nat.primesLE (16^(a i * J))

theorem geometric_prime_box {L q : ℕ} (a b : Fin L → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hab : ∀ i, a i < b i) (hsumb : ∑ i, b i < q) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ J : ℕ in Filter.atTop,
        c * (16^(q*J) : ℕ) ≤
          ((represented (16^(q*J)) (powerWindows a b J)).card : ℝ) := by
  classical
  let g : Fin L → ℝ := fun i => ((b i - a i : ℕ):ℝ) / (16*(b i:ℝ))
  have hg (i : Fin L) : 0 < g i := by
    have hi := hab i
    have hnum : 0 < ((b i-a i:ℕ):ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hi)
    have hden : 0 < (b i : ℝ) := by exact_mod_cast (show 0 < b i by omega)
    unfold g
    exact div_pos hnum (by positivity)
  let c : ℝ := (∏ i, g i) / (2*((q^L : ℕ):ℝ))
  have hq : 0 < q := Nat.zero_lt_of_lt hsumb
  have hc : 0 < c := by
    unfold c
    have hp : 0 < ∏ i, g i := Finset.prod_pos (fun i _ => hg i)
    positivity
  refine ⟨c,hc,?_⟩
  have hharm : ∀ᶠ J : ℕ in Filter.atTop, ∀ i,
      g i ≤ ∑ h ∈ powerWindows a b J i, (h:ℝ)⁻¹ := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [PrimeBandsDot.prime_power_band (ha i) (hab i)] with J hJ
    unfold powerWindows
    rw [Finset.sum_sdiff_eq_sub
      (Nat.primesLE_mono (Nat.pow_le_pow_right (by norm_num : 0 < (16:ℕ))
        (Nat.mul_le_mul_right J (hab i).le)))]
    exact hJ
  filter_upwards [hharm, Filter.eventually_ge_atTop (1:ℕ)] with J hJ hJ1
  let B : ℕ := 16^(q*J)
  have hJ0 : 0 < J := by omega
  have hp (i : Fin L) (v : ℕ) (hv : v ∈ powerWindows a b J i) : v.Prime :=
    (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hv).1).2
  have hT (i : Fin L) (v : ℕ) (hv : v ∈ powerWindows a b J i) : 16^J ≤ v := by
    have hvp := hp i v hv
    have hgt : 16^(a i*J) < v := by
      have hh := (Finset.mem_sdiff.mp hv).2
      rw [Nat.mem_primesLE] at hh
      exact lt_of_not_ge (fun h => hh ⟨h,hvp⟩)
    refine (Nat.pow_le_pow_right (by norm_num : 0 < (16:ℕ)) ?_).trans hgt.le
    simpa using (Nat.mul_le_mul_right J (ha i))
  have hsize : ∀ h ∈ Fintype.piFinset (powerWindows a b J), 2*letterProduct h ≤ B := by
    intro h hh
    have hprod : letterProduct h ≤ ∏ i, (16:ℕ)^(b i*J) := by
      apply Finset.prod_le_prod'
      intro i _
      exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp hh i)).1).1
    have he : (∏ i : Fin L, (16:ℕ)^(b i*J)) = 16^((∑ i,b i)*J) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_mul]
    rw [he] at hprod
    calc
      2*letterProduct h ≤ 16*16^((∑ i,b i)*J) :=
        Nat.mul_le_mul (by norm_num) hprod
      _ = 16^((∑ i,b i)*J+1) := by rw [pow_succ, mul_comm]
      _ ≤ B := by
        apply Nat.pow_le_pow_right (by norm_num)
        calc
          (∑ i,b i)*J+1 ≤ (∑ i,b i)*J+J := by omega
          _ = ((∑ i, b i)+1)*J := by ring
          _ ≤ q*J := Nat.mul_le_mul_right J (by omega)
  have hT1 : 1 < (16:ℕ)^J := one_lt_pow₀ (by norm_num) (by omega)
  have hBK : B < ((16:ℕ)^J)^(q+1) := by
    unfold B
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by norm_num)
    rw [Nat.mul_succ, Nat.mul_comm J q]
    omega
  have hr := represented_mass (B := B) (T := 16^J) (K := q)
    (powerWindows a b J) hT1 hBK hp hT hsize
  have hs : (∏ i, g i) ≤ ∏ i, ∑ h ∈ powerWindows a b J i, (h:ℝ)⁻¹ :=
    Finset.prod_le_prod₀ (fun i _ => (hg i).le) (fun i _ => hJ i)
  have hbound := (mul_le_mul_of_nonneg_left hs (show 0 ≤ (B:ℝ)/2 by positivity)).trans hr
  change c * (B:ℝ) ≤ _
  unfold c
  have hqL : 0 < ((q^L:ℕ):ℝ) := by positivity
  apply (le_of_mul_le_mul_left · hqL)
  convert hbound using 1
  field_simp <;> ring

theorem prime_subset_of_every_P {L q : ℕ} (a b : Fin L → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hab : ∀ i, a i < b i) (hsumb : ∑ i, b i < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℕ in Filter.atTop, ∃ J : ℕ,
       0 < J ∧ 16^(q*J) ≤ P ∧ P < 16^q * 16^(q*J) ∧
       c * (P:ℝ) ≤ ((represented (16^(q*J)) (powerWindows a b J)).card : ℝ) := by
  obtain ⟨c,hc,hev⟩ := geometric_prime_box a b ha hab hsumb
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hev
  let base : ℕ := 16^q
  have hq : 0 < q := Nat.zero_lt_of_lt hsumb
  have hbase : 1 < base := by
    unfold base
    exact Nat.one_lt_pow (by omega) (by norm_num)
  have hbaseR : 0 < (base:ℝ) := by exact_mod_cast (show 0 < base by omega)
  refine ⟨c/(base:ℝ),div_pos hc hbaseR,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (base^(max 1 N))] with P hP
  have hP0 : 0 < P := (Nat.pow_pos (by omega)).trans_le hP
  let J := Nat.log base P
  have hJ : max 1 N ≤ J := (Nat.le_log_iff_pow_le hbase hP0.ne').mpr hP
  have hJ0 : 0 < J := (show 0 < max 1 N by omega).trans_le hJ
  have hbasePow : base^J = 16^(q*J) := by unfold base; rw [pow_mul]
  have hlow : 16^(q*J) ≤ P := hbasePow ▸ Nat.pow_log_le_self base hP0.ne'
  have hhigh : P < 16^q * 16^(q*J) := by
    have hx := Nat.lt_pow_succ_log_self hbase P
    change P < base^(J+1) at hx
    rw [pow_succ, hbasePow, mul_comm] at hx
    exact hx
  have hhighR : (P:ℝ) ≤ (base:ℝ) * ((16^(q*J):ℕ):ℝ) := by
    exact_mod_cast hhigh.le
  refine ⟨J,hJ0,hlow,hhigh,?_⟩
  have hp := hN J ((le_max_right _ _).trans hJ)
  refine (mul_le_mul_of_nonneg_left hhighR (div_pos hc hbaseR).le).trans ?_
  convert hp using 1
  field_simp

lemma prime_mem_window {L : ℕ} {a b : Fin L → ℕ} {J : ℕ}
    {i : Fin L} {p : ℕ} (hp : p ∈ powerWindows a b J i) :
    p.Prime ∧ 16^(a i*J) < p ∧ p ≤ 16^(b i*J) := by
  obtain ⟨hb,ha⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hb,pprime⟩ := Nat.mem_primesLE.mp hb
  exact ⟨pprime,lt_of_not_ge (fun h => ha (Nat.mem_primesLE.mpr ⟨h,pprime⟩)),hb⟩

lemma prime_windows_disjoint {L : ℕ} {a b : Fin L → ℕ} {J : ℕ}
    {i j : Fin L} (h : b i ≤ a j) :
    Disjoint (powerWindows a b J i) (powerWindows a b J j) := by
  refine Finset.disjoint_left.mpr fun p hpi hpj => ?_
  have hp₁ := (prime_mem_window hpi).2.2
  have hp₂ := (prime_mem_window hpj).2.1
  have hpow : (16:ℕ)^(b i*J) ≤ 16^(a j*J) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right J h)
  exact (not_lt_of_ge (hp₁.trans hpow)) hp₂

end JSP269.PrimeBoxesDot
end
end

-- PrimeBoxProductDot
section
open Finset
noncomputable section
namespace JSP269.PrimeBoxesDot

def mixedBox {m : ℕ} (i₀ : Fin m) (B : Fin m → ℕ) (S : Finset ℕ) :
    Finset (Fin m → ℕ) :=
  Fintype.piFinset (fun i => if i = i₀ then Icc 1 (B i) else S)

def mixedDensity {m : ℕ} (i₀ : Fin m) (c : ℝ) : ℝ :=
  ∏ i : Fin m, if i = i₀ then 1 else c

lemma mixedDensity_pos {m : ℕ} (i₀ : Fin m) {c : ℝ} (hc : 0 < c) :
    0 < mixedDensity i₀ c := by
  unfold mixedDensity
  refine Finset.prod_pos fun i _ => ?_
  split_ifs <;> positivity

theorem mixedBox_mass {m P₀ : ℕ} (i₀ : Fin m) (B : Fin m → ℕ) (S : Finset ℕ)
    {c : ℝ} (hc : 0 < c) (hB : ∀ i, i ≠ i₀ → B i = P₀)
    (hS : c * (P₀:ℝ) ≤ S.card) :
    mixedDensity i₀ c * (∏ i, (B i:ℝ)) ≤ ((mixedBox i₀ B S).card : ℝ) := by
  unfold mixedBox mixedDensity
  rw [Fintype.card_piFinset, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · split_ifs <;> positivity
  · by_cases hi : i = i₀
    · simp [hi, Nat.card_Icc]
    · simpa [hi, hB i hi] using hS

lemma mem_mixedBox_long {m : ℕ} {i₀ : Fin m} {B : Fin m → ℕ} {S : Finset ℕ}
    {x : Fin m → ℕ} (hx : x ∈ mixedBox i₀ B S) {i : Fin m} (hi : i ≠ i₀) :
    x i ∈ S := by
  simpa [hi] using (Fintype.mem_piFinset.mp hx i)

theorem mixedBox_pos_bounds {m : ℕ} {i₀ : Fin m} {B : Fin m → ℕ} {S : Finset ℕ}
    (hS : ∀ v ∈ S, ∀ i ≠ i₀, 0 < v ∧ v ≤ B i)
    {x : Fin m → ℕ} (hx : x ∈ mixedBox i₀ B S) : ∀ i, 0 < x i ∧ x i ≤ B i := by
  intro i
  by_cases hi : i = i₀
  · have h := Fintype.mem_piFinset.mp hx i
    have h' : 1 ≤ x i ∧ x i ≤ B i := by simpa [hi, Finset.mem_Icc] using h
    exact ⟨by omega, h'.2⟩
  · exact hS _ (mem_mixedBox_long hx hi) _ hi

theorem mixed_box_with_factors {m L J Q A₀ B₀ : ℕ}
    (i₀ : Fin m) (B : Fin m → ℕ) (a b : Fin L → ℕ)
    (hB : ∀ i, i ≠ i₀ → B i = 16^(Q*J))
    (h0 : ∀ t, A₀ ≤ a t) (h1 : ∀ t, b t ≤ B₀)
    (hsep : ∀ t t', t < t' → b t ≤ a t')
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hS : c * ((16^(Q*J) : ℕ):ℝ) ≤
      ((represented (16^(Q*J)) (powerWindows a b J)).card : ℝ)) :
    ∃ S : Finset (Fin m → ℕ), ∃ p : Fin L → (Fin m → ℕ) → Fin m → ℕ,
      c^m * (∏ i : Fin m, (B i : ℝ)) ≤ (S.card : ℝ) ∧
      (∀ x ∈ S, ∀ i, 0 < x i ∧ x i ≤ B i) ∧
      (∀ t x, x ∈ S → ∀ i, i ≠ i₀ →
        (p t x i).Prime ∧ p t x i ∣ x i ∧
          ((16^(A₀*J) : ℕ):ℝ) ≤ (p t x i : ℝ) ∧
          (p t x i : ℝ) ≤ ((16^(B₀*J) : ℕ):ℝ)) ∧
      (∀ t t', t ≠ t' → ∀ x ∈ S, ∀ y ∈ S, ∀ i,
        i ≠ i₀ → p t x i ≠ p t' y i) := by
  classical
  let D := represented (16^(Q*J)) (powerWindows a b J)
  let S := mixedBox i₀ B D
  have hp0 (t : Fin L) (v : ℕ) (hv : v ∈ powerWindows a b J t) :
      v.Prime := (prime_mem_window hv).1
  have ho (t : Fin L) (x : Fin m → ℕ) (i : Fin m) (hx : x ∈ S) (hi : i ≠ i₀) :
      ∃ v ∈ powerWindows a b J t, v ∣ x i :=
    (mem_represented hp0 (mem_mixedBox_long hx hi)).2.2 t
  let p (t : Fin L) (x : Fin m → ℕ) (i : Fin m) : ℕ :=
    if h : x ∈ S ∧ i ≠ i₀ then (ho t x i h.1 h.2).choose else 1
  have hpp (t : Fin L) (x : Fin m → ℕ) (i : Fin m) (hx : x ∈ S) (hi : i ≠ i₀) :
      p t x i ∈ powerWindows a b J t ∧ p t x i ∣ x i := by
    unfold p
    rw [dif_pos ⟨hx,hi⟩]
    exact (ho t x i hx hi).choose_spec
  refine ⟨S,p,?_,?_,?_,?_⟩
  · have hmass := mixedBox_mass i₀ B D hc hB hS
    have hpc : c^m ≤ mixedDensity i₀ c := by
      unfold mixedDensity
      simpa using (Finset.prod_le_prod₀ (s := (univ : Finset (Fin m)))
        (f := fun _ => c) (g := fun i => if i=i₀ then 1 else c)
        (fun _ _ => hc.le) (fun i _ => by split_ifs <;> linarith))
    exact (mul_le_mul_of_nonneg_right hpc (by positivity)).trans hmass
  · apply mixedBox_pos_bounds
    intro v hv i hi
    obtain ⟨hpv,hub,_⟩ := mem_represented hp0 hv
    rw [hB i hi]
    exact ⟨hpv,hub⟩
  · intro t x hx i hi
    obtain ⟨hh,hd⟩ := hpp t x i hx hi
    obtain ⟨hprime,hl,hu⟩ := prime_mem_window hh
    have hlo : (16:ℕ)^(A₀*J) ≤ p t x i :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right J (h0 t))).trans hl.le
    have hhi : p t x i ≤ (16:ℕ)^(B₀*J) :=
      hu.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right J (h1 t)))
    exact ⟨hprime,hd,by exact_mod_cast hlo,by exact_mod_cast hhi⟩
  · intro t t' htt x hx y hy i hi hEq
    have hx' := (hpp t x i hx hi).1
    have hy' := (hpp t' y i hy hi).1
    rcases lt_or_gt_of_ne htt with h | h
    · rw [← hEq] at hy'
      exact (Finset.disjoint_left.mp (prime_windows_disjoint (hsep _ _ h))) hx' hy'
    · rw [hEq] at hx'
      exact (Finset.disjoint_left.mp (prime_windows_disjoint (hsep _ _ h))) hy' hx'

end JSP269.PrimeBoxesDot
end
end

