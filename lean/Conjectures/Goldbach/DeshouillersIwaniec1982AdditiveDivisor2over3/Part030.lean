import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part028
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part029
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part027

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979
noncomputable section

set_option maxHeartbeats 650000 in
def frequencyBlock (W : ℝ → ℂ) (h g i N : ℕ) (M R : ℝ) (k l : ℤ) : ℂ :=
  ∫ x in (M/2)..(4*M), ∑ a ∈ Finset.Icc 1 N, (radialWeight i a:ℂ)*modeAt W h g a k l R x

set_option maxHeartbeats 650000 in
theorem modeAt_integrable (W : ℝ → ℂ) (hW : ContDiff ℝ 2 W) (h g a : ℕ)
    (hg : 0 < g) (ha : 0 < a) {M R : ℝ} (hM : 0 < M) (hR : 0 < R) (k l : ℤ) :
    IntervalIntegrable (fun x => modeAt W h g a k l R x) volume (M/2) (4*M) := by
  letI : NeZero a := ⟨ha.ne'⟩
  simp only [modeAt,dif_neg ha.ne']
  exact (dualMode_continuousOn W hW h g a hg hM hR k l).intervalIntegrable_of_Icc (by linarith)

set_option maxHeartbeats 650000 in
theorem integrated_weak_modulus_block {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (h g i N : ℕ) (k l : ℤ) (M R : ℝ),
      0 < g → 1 ≤ N → 0 < M → 0 < R → k*((h/g:ℕ):ℤ) ≠ 0 → l ≠ 0 →
      let p := k*((h/g:ℕ):ℤ)
      let Z := boxOscillation M (2^i) R g k l
      ‖frequencyBlock W h g i N M R k l‖ ≤ C*((p.natAbs:ℝ)*l.natAbs)^3*(N:ℝ)^(1/6+ε)*R*(1+Z)*
        ∫ x in (M/2)..(4*M), ‖deriv W x‖ + ‖W x‖/x := by
  obtain ⟨C,hC,H⟩ := original_weak_modulus_block hε
  refine ⟨C,hC,?_⟩
  intro W hW h g i N k l M R hg hN hM hR hp hl
  let B := C*(((k*((h/g:ℕ):ℤ)).natAbs:ℝ)*l.natAbs)^3*(N:ℝ)^(1/6+ε)*R*(1+boxOscillation M (2^i) R g k l)
  let V (x:ℝ) := ‖deriv W x‖ + ‖W x‖/x
  let F (x:ℝ) := ∑ a ∈ Finset.Icc 1 N, (radialWeight i a:ℂ)*modeAt W h g a k l R x
  have hab : M/2 ≤ 4*M := by linarith
  have hV : IntervalIntegrable V volume (M/2) (4*M) :=
    (((hW.continuous_deriv (by norm_num)).norm.continuousOn).add (hW.continuous.norm.continuousOn.div continuousOn_id
      (fun x hx => ne_of_gt (by linarith [hx.1] : 0 < x)))).intervalIntegrable_of_Icc hab
  have hF : IntervalIntegrable F volume (M/2) (4*M) := by
    have hs := IntervalIntegrable.sum (Finset.Icc 1 N) (fun a ha =>
      (modeAt_integrable W hW h g a hg (Finset.mem_Icc.mp ha).1 hM hR k l).const_mul (radialWeight i a:ℂ))
    have equ : F = ∑ a ∈ Finset.Icc 1 N, (fun x => (radialWeight i a:ℂ)*modeAt W h g a k l R x) := by
      funext x; simp only [F,Finset.sum_apply]
    rw [equ]
    exact hs
  change ‖∫ x in (M/2)..(4*M), F x‖ ≤ B * ∫ x in (M/2)..(4*M), V x
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans (intervalIntegral.integral_mono_on hab
    hF.norm (hV.const_mul B) (fun x hx => H W (hW.of_le (by norm_num)) h g i N k l M R x hg hN hM hR hx hp hl))

set_option maxHeartbeats 650000 in
theorem finite_dual_frequency_blocks (W : ℝ → ℂ) (hW : ContDiff ℝ 2 W) (h : ℕ) {M : ℝ} (hM : 0 < M) (Δ η : ℝ) :
    finiteDualBoxSum h M Δ η W =
    4*∑ g ∈ h.divisors, ∑ s ∈ radialGrid (weilDivisorLimit M h g), ∑ k ∈ boxFrequencies (gridCutoff M Δ η g s),
      (2*(Real.pi:ℂ)*I*k)⁻¹ * ∑ l ∈ Finset.Icc (-⌊transverseCutoff M η (2^s.2) g s.1 k⌋) ⌊transverseCutoff M η (2^s.2) g s.1 k⌋,
        frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k l := by
  unfold finiteDualBoxSum weightedBoxSum
  congr 1
  refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun s _hs => ?_
  let N := weilDivisorLimit M h g
  let S := Finset.Icc 1 N
  let R := (2:ℝ)^s.2
  let K (k : ℤ) := transverseCutoff M η R g s.1 k
  let T (k : ℤ) := Finset.Icc (-⌊K k⌋) ⌊K k⌋
  let α (a : ℕ) := (radialWeight s.1 a:ℂ)
  let β (k : ℤ) := (2*(Real.pi:ℂ)*I*k)⁻¹
  let F (a : ℕ) (k l : ℤ) := ∫ x in (M/2)..(4*M), modeAt W h g a k l R x
  have hR : 0 < R := by dsimp [R]; positivity
  have hg' := Nat.pos_of_mem_divisors hg
  have hi (a : ℕ) (ha : a ∈ S) (k l : ℤ) := modeAt_integrable W hW h g a hg' (Finset.mem_Icc.mp ha).1 hM hR k l
  have inner (a : ℕ) (ha : a ∈ S) (k : ℤ) :
      (∫ x in (M/2)..(4*M), finiteRadialDual W h g a k R x (K k)) = ∑ l ∈ T k, F a k l := by
    have ha0 : a ≠ 0 := by have hpos := (Finset.mem_Icc.mp ha).1; omega
    letI : NeZero a := ⟨ha0⟩
    simp only [F,finiteRadialDual,modeAt,dif_neg ha0]
    exact intervalIntegral.integral_finsetSum (s:=T k) (fun l _ => by simpa only [modeAt,dif_neg ha0] using hi a ha k l)
  have block (k l : ℤ) : frequencyBlock W h g s.1 N M R k l = ∑ a ∈ S, α a*F a k l := by
    unfold frequencyBlock
    rw [intervalIntegral.integral_finsetSum (f:=fun a x => α a*modeAt W h g a k l R x)
      (fun a ha => (hi a ha k l).const_mul (α a))]
    simp only [intervalIntegral.integral_const_mul,F]
  let H := boxFrequencies (gridCutoff M Δ η g s)
  change (∑ a ∈ S, α a*∑ k ∈ H, β k * (∫ x in (M/2)..(4*M), finiteRadialDual W h g a k R x (K k))) =
      ∑ k ∈ H, β k*∑ l ∈ T k, frequencyBlock W h g s.1 N M R k l
  simp only [block]
  calc _ = ∑ a ∈ S, ∑ k ∈ H, β k*∑ l ∈ T k, α a*F a k l := by
             apply Finset.sum_congr rfl; intro a ha
             rw [Finset.mul_sum]
             apply Finset.sum_congr rfl; intro k _
             rw [inner a ha k,← Finset.mul_sum];ring
       _ = _ := by
             rw [Finset.sum_comm]
             apply Finset.sum_congr rfl; intro k _
             rw [← Finset.mul_sum,Finset.sum_comm (s:=S) (t:=T k)]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Real Set
noncomputable section

/-- The two small-frequency counts and a uniform cubic Kloosterman cost. -/
theorem weak_count_cost {g d T K L : ℝ} (hg : 1 ≤ g) (hd : 1 ≤ d) (ht : 1 ≤ T)
    (hk : 0 ≤ K) (hl : 0 ≤ L) (hK : K ≤ 200*g*T) (hL : L ≤ 200*g*T^2) :
    (2*K+1)*(2*L+1)*(K*d*L)^3*(1+T) ≤
    (2*401^2*40000^3*g^8*d^3)*T^13 := by
  have hgT : 1 ≤ g*T := one_le_mul_of_one_le_of_one_le hg ht
  have hgT2 : 1 ≤ g*T^2 := one_le_mul_of_one_le_of_one_le hg (one_le_pow₀ ht)
  have h1 : 2*K+1 ≤ 401*g*T := by linarith only [hK,hgT]
  have h2 : 2*L+1 ≤ 401*g*T^2 := by linarith only [hL,hgT2]
  have h3 : K*d*L ≤ 40000*g^2*d*T^3 := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hK (by linarith)) hL hl (by positivity)).trans_eq (by ring)
  have h4 : 1+T ≤ 2*T := by linarith
  calc _ ≤ (401*g*T)*(401*g*T^2)*(40000*g^2*d*T^3)^3*(2*T) := by gcongr
       _ = _ := by ring

/-- With a fixed 1/30 Perron slack, the small-modulation blocks have
room for both logarithmic scale counts below the requested two-thirds. -/
theorem weak_exponent_budget {M ν R X T : ℝ} (hm : 1 ≤ M) (hn : ν ≤ 1/300)
    (hR : 0 ≤ R) (hX : 0 ≤ X) (hR2 : R^2 ≤ 200*M) (hX2 : X^2 ≤ 200*M)
    (hT : T = M^ν) :
    R * X^(1/6+1/30:ℝ) * T^15 ≤ 225 * M^(2/3:ℝ) := by
  have hm0 := zero_lt_one.trans_le hm
  have root (y : ℝ) (hy : 0 ≤ y) (he : y^2 ≤ 200*M) : y ≤ 15*M^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h := Real.sq_sqrt hm0.le
    apply (sq_le_sq₀ hy (by positivity : 0 ≤ 15*Real.sqrt M)).mp
    nlinarith only [he,h,mul_nonneg (show (0:ℝ) ≤ 25 by norm_num) hm0.le]
  have hx := Real.rpow_le_rpow hX (root X hX hX2) (by norm_num : 0 ≤ (1/5:ℝ))
  have hC : (15:ℝ)^(1/5:ℝ) ≤ 15 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤15)
    (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  rw [show (1/6+1/30:ℝ)=1/5 by norm_num,hT]
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hm0.le] at hx
  have hA := mul_le_mul (root R hR hR2) (hx.trans (mul_le_mul_of_nonneg_right hC (by positivity)))
    (Real.rpow_nonneg hX _) (by positivity)
  refine (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (M^ν)^15)).trans ?_
  rw [← Real.rpow_mul_natCast hm0.le]
  calc _ = 225*M^(1/2+(1/2)*(1/5)+ν*15:ℝ) := by
            rw [Real.rpow_add hm0,Real.rpow_add hm0]; push_cast; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm (by linarith)) (by norm_num)
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Real Complex Set MeasureTheory HeathBrown1979
noncomputable section

theorem frequency_set_count (S : Finset ℤ) {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ k ∈ S, |(k:ℝ)| ≤ K) : (S.card:ℝ) ≤ 2*K+1 := by
  have sub : S ⊆ Finset.Icc (-⌊K⌋) ⌊K⌋ := by
    intro k hk
    have h := abs_le.mp (hs k hk)
    apply Finset.mem_Icc.mpr
    exact ⟨by have hh : -k ≤ ⌊K⌋ := Int.le_floor.mpr (by push_cast; linarith only [h.1]); omega,
      Int.le_floor.mpr h.2⟩
  have H := Finset.card_le_card sub
  rw [Int.card_Icc] at H
  have hf := Int.floor_nonneg.mpr hK
  have hc : (S.card:ℤ) ≤ ⌊K⌋+1-(-⌊K⌋) := (Int.ofNat_le.mpr H).trans_eq (Int.toNat_of_nonneg (by omega))
  have ht : (S.card:ℝ) ≤ (⌊K⌋:ℝ)+1-(-(⌊K⌋:ℝ)) := by exact_mod_cast hc
  linarith only [ht,Int.floor_le K]

theorem summed_small_box {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (h g i j N : ℕ) (M H T : ℝ),
      0 < g → g ∣ h → 1 ≤ h → 1 ≤ N → 1 ≤ M → (h:ℝ) ≤ M → 1 ≤ T →
      (i,j) ∈ radialGrid (weilDivisorLimit M h g) →
      ∀ (K : Finset ℤ) (L : ℤ → Finset ℤ), K ⊆ boxFrequencies H →
      (∀ k ∈ K, (L k).Nonempty) →
      (∀ k ∈ K, ∀ l ∈ L k, l ≠ 0 ∧ boxOscillation M (2^i) (2^j) g k l ≤ T) →
      ‖∑ k ∈ K, (2*(Real.pi:ℂ)*I*k)⁻¹ * ∑ l ∈ L k, frequencyBlock W h g i N M (2^j) k l‖ ≤
        C*(2*401^2*40000^3*(g:ℝ)^8*((h/g:ℕ):ℝ)^3)*T^13 * (N:ℝ)^(1/6+ε)*(2:ℝ)^j *
        ∫ x in (M/2)..(4*M), ‖deriv W x‖ + ‖W x‖/x := by
  obtain ⟨C,hC,Hblock⟩ := integrated_weak_modulus_block hε
  refine ⟨C,hC,?_⟩
  intro W hW h g i j N M H T hg hd hh hN hM hhM hT hs K L hK hne hS
  let d := h/g
  have hd1 : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hh hd) hg
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hgR : (1:ℝ) ≤ g := by exact_mod_cast hg
  let P := 200*(g:ℝ)*T
  let Q := 200*(g:ℝ)*T^2
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have axes := actual_box_scales hM hhM hg hs
  have rr (k : ℤ) (hk : k ∈ K) (l : ℤ) (hl : l ∈ L k) :
      |(k:ℝ)| ≤ P ∧ |(l:ℝ)| ≤ Q := small_box_frequencies (zero_lt_one.trans_le hM)
        (by positivity) (by positivity) hg (zero_le_one.trans hT) (Finset.mem_erase.mp (hK hk)).1
        axes.1 axes.2.2 (hS k hk l hl).2
  have cardK := frequency_set_count K hP (fun k hk => let ⟨l,hl⟩ := hne k hk; (rr k hk l hl).1)
  have cardL (k : ℤ) (hk : k ∈ K) := frequency_set_count (L k) hQ (fun l hl => (rr k hk l hl).2)
  let V := ∫ x in (M/2)..(4*M), ‖deriv W x‖ + ‖W x‖/x
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg (by linarith)
    (fun x hx => add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (by linarith [hx.1])))
  let E := C*(P*(d:ℝ)*Q)^3*(N:ℝ)^(1/6+ε)*(2:ℝ)^j*(1+T)*V
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have single (k : ℤ) (hk : k ∈ K) (l : ℤ) (hl : l ∈ L k) : ‖frequencyBlock W h g i N M (2^j) k l‖ ≤ E := by
    have kn := (Finset.mem_erase.mp (hK hk)).1
    have kp : k*((h/g:ℕ):ℤ) ≠ 0 := mul_ne_zero kn (by exact_mod_cast (show d ≠ 0 by omega))
    have hb := Hblock W hW h g i N k l M (2^j) hg hN (zero_lt_one.trans_le hM) (by positivity) kp (hS k hk l hl).1
    have eq (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
      cases n with
      | ofNat t => simp [abs_of_nonneg]
      | negSucc t =>
        simp only [Int.natAbs_negSucc,Nat.cast_succ,Int.cast_negSucc]
        rw [abs_of_nonpos (by have := Nat.cast_nonneg (α:=ℝ) t; linarith)]
        ring
    simp only [Int.natAbs_mul,Nat.cast_mul,Int.natAbs_natCast,eq] at hb
    dsimp only [E]
    apply hb.trans
    gcongr
    · unfold boxOscillation; positivity
    · exact (rr k hk l hl).1
    · exact (rr k hk l hl).2
    · exact (hS k hk l hl).2
  have row (k : ℤ) (hk : k ∈ K) : ‖(2*(Real.pi:ℂ)*I*k)⁻¹*∑ l ∈ L k, frequencyBlock W h g i N M (2^j) k l‖ ≤ (2*Q+1)*E := by
    rw [norm_mul]
    apply (mul_le_mul (freq_coefficient_norm (hK hk)) (norm_sum_le ..) (norm_nonneg _) zero_le_one).trans
    rw [one_mul]
    apply (Finset.sum_le_sum (fun l hl => single k hk l hl)).trans
    simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right (cardL k hk) hE
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (fun k hk => row k hk)).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right cardK (by positivity : 0 ≤ (2*Q+1)*E)).trans
  have cost := weak_count_cost hgR hdR hT hP hQ (le_refl P) (le_refl Q)
  calc _ = ((2*P+1)*(2*Q+1)*(P*d*Q)^3*(1+T))*(C*(N:ℝ)^(1/6+ε)*2^j*V) := by dsimp only [E]; ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right cost (by positivity : 0 ≤ C*(N:ℝ)^(1/6+ε)*2^j*V)).trans_eq (by dsimp only [V,d];ring)
end
end DiAdditiveResearch.Arithmetic
end
