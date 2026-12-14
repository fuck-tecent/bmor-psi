import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDichotomy
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticDyadicWindows
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticTypeIError
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDyadicWindows
import Conjectures.Goldbach.UnconditionalMinorFiveSixths

section
namespace KawadaWooley.Vaughan
open Finset AnalyticNumberTheory.ExponentialSums KawadaWooley.QuarticMonomial KawadaWooley.QuarticWeight
noncomputable section

private theorem scaled_cross_error {P X α : ℝ} {m a q c s : ℕ}
    (hP : 0 < P) (hX : 0 < X) (hs : 0 < s)
    (hm : (m:ℝ)*X=P) (hq : (q:ℝ) ≤ P^2) (ha : |(q:ℝ)*α-a| ≤ 1/P^2)
    (hsmall : X^(1/2:ℝ)*P^2 ≤ X^4)
    (hnear : (s:ℝ)*(1+|(m:ℝ)^4*α-(c:ℝ)/s| *X^4) < X^(1/2:ℝ)) :
    (s:ℝ)*(m^4:ℕ)*|(q:ℝ)*α-a| + q*|(s:ℝ)*(m^4:ℕ)*α-c| < 1 := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  let v := |(m:ℝ)^4*α-(c:ℝ)/s|
  have hv : 0 ≤ v := abs_nonneg _
  have herr : |(s:ℝ)*(m^4:ℕ)*α-c| = s*v := by
    dsimp [v]
    rw [show (s:ℝ)*(m^4:ℕ)*α-c = (s:ℝ)*((m:ℝ)^4*α-(c:ℝ)/s) by push_cast; field_simp <;> ring, abs_mul,abs_of_pos hs']
  have hfac : (m:ℝ)^4/P^2 = P^2/X^4 := by
    rw [←hm]
    field_simp <;> ring
  have hb : (s:ℝ)*(1+v*X^4)*P^2 < X^4 :=
    (mul_lt_mul_of_pos_right hnear (pow_pos hP _)).trans_le hsmall
  rw [herr,Nat.cast_pow]
  calc _ ≤ (s:ℝ)*m^4*(1/P^2)+P^2*(s*v) := by
            exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
              (mul_le_mul_of_nonneg_right hq (by positivity))
       _ = (s:ℝ)*(1+v*X^4)*P^2/X^4 := by
         rw [show (s:ℝ)*m^4*(1/P^2) = s*((m:ℝ)^4/P^2) by ring,hfac]
         field_simp <;> ring
       _ < 1 := (div_lt_iff₀ (pow_pos hX _)).mpr (by simpa using hb)

/-- The small-variable condition required to identify the reduced fraction in each Type I row. -/
theorem quartic_typeI_scale {P X : ℝ} {m : ℕ} (hP : 0 < P) (hX : 0 < X)
    (hm : (m:ℝ)*X=P) (hsmall : (m:ℝ)^7 ≤ P^3) : X^(1/2:ℝ)*P^2 ≤ X^4 := by
  have hm0 : 0 < (m:ℝ) := (mul_pos_iff_of_pos_right hX).mp (hm.symm ▸ hP)
  have h4 : (m:ℝ)^4 ≤ X^3 := by
    apply (le_of_mul_le_mul_left ?_ (pow_pos hm0 3))
    calc (m:ℝ)^3*m^4 = (m:ℝ)^7 := by ring
         _ ≤ P^3 := hsmall
         _ = (m:ℝ)^3*X^3 := by rw [←hm,mul_pow]
  have hp4 : P^4 ≤ X^7 := by
    rw [←hm,mul_pow]
    exact (mul_le_mul_of_nonneg_right h4 (pow_nonneg hX.le 4)).trans_eq (by ring)
  rw [←Real.sqrt_eq_rpow]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow,Real.sq_sqrt hX.le]
  nlinarith only [mul_le_mul_of_nonneg_left hp4 hX.le]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- A Type I inner interval, including the weighted contribution at the reduced denominator. -/
theorem quartic_typeI_interval {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P X α : ℝ} {m a q A L : ℕ},
      0 < P → 1 ≤ X → 0 ≤ α → (m:ℝ)*X=P → 0 < q → a.Coprime q →
      (q:ℝ) ≤ P^2 → |(q:ℝ)*α-a| ≤ 1/P^2 → X^(1/2:ℝ)*P^2 ≤ X^4 →
      X ≤ (A:ℝ)+1 → ((A+L:ℕ):ℝ) ≤ 2*X →
      ‖∑ n ∈ Ioc A (A+L), e ((m:ℝ)^4*α*(n:ℝ)^4)‖ ≤
        C*X^(7/8+ε) + C*w4 (q/((m^4).gcd q))*X/(1+|α-(a:ℝ)/q| *P^4) := by
  obtain ⟨C,hC,hw⟩ := quartic_dichotomy hε
  refine ⟨C,hC,?_⟩
  intro P X α m a q A L hP hX hα hm hq hcop hqhi happ hsmall hA hL
  have hX0 := zero_lt_one.trans_le hX
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hweight := w4_nonneg (q/((m^4).gcd q))
  rcases hw hX (show 0 ≤ (m:ℝ)^4*α by positivity) hA hL with h | ⟨c,s,hs,hcs,hn,hsum⟩
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have he := rational_agreement α (scaled_cross_error hP hX0 hs hm hqhi happ hsmall hn)
  have hden := rational_denominator hq hcop hcs he
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have he' : (s:ℝ)*m^4*a=(q:ℝ)*c := by exact_mod_cast he
  have hf : (c:ℝ)/s=(m:ℝ)^4*((a:ℝ)/q) := by field_simp; linarith only [he']
  have ht : |(m:ℝ)^4*α-(c:ℝ)/s| *X^4 = |α-(a:ℝ)/q| *P^4 := by
    rw [hf,←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^4),←hm,mul_pow]
    ring
  rw [ht,hden] at hsum
  exact hsum.trans (le_add_of_nonneg_left (by positivity))

end
end KawadaWooley.Vaughan
end

section
namespace KawadaWooley.Vaughan
open Finset AnalyticNumberTheory.ExponentialSums KawadaWooley.QuarticWeight
noncomputable section

private theorem double_weight_envelope {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℝ) {q M N : ℕ}, 2 ≤ P → 0 < q → (M:ℝ) ≤ P → (N:ℝ) ≤ P →
      (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, w4 (q/q.gcd ((m*n)^4))/((m:ℝ)*n)) ≤
        C*(q:ℝ)^ε*w4 q*(1+Real.log (2*P))^2 := by
  obtain ⟨C,hC,hs⟩ := double_gcd_weight_average hε
  refine ⟨C,hC,fun P q M N hP hq hM hN => ?_⟩
  let f := fun m n : ℕ => w4 (q/q.gcd ((m*n)^4))/((m:ℝ)*n)
  have hf (m n : ℕ) : 0 ≤ f m n := div_nonneg (w4_nonneg _) (by positivity)
  have hss (j : ℕ) : Icc 1 j ⊆ Icc 1 (max 2 j) := Icc_subset_Icc le_rfl (le_max_right ..)
  have hlog (j : ℕ) (hj : (j:ℝ) ≤ P) : Real.log (max 2 j:ℕ) ≤ 1+Real.log (2*P) := by
    have hjp : ((max 2 j:ℕ):ℝ) ≤ P := by push_cast; exact max_le hP hj
    have hpos : 0 < max 2 j := lt_of_lt_of_le (by decide : 0<2) (le_max_left ..)
    have ht := Real.log_le_log (Nat.cast_pos.mpr hpos) (by linarith : ((max 2 j:ℕ):ℝ) ≤ 2*P)
    linarith only [ht]
  calc _ ≤ ∑ m ∈ Icc 1 (max 2 M), ∑ n ∈ Icc 1 (max 2 N), f m n := by
           apply (sum_le_sum fun m _ => sum_le_sum_of_subset_of_nonneg (hss N)
             (fun n _ _ => hf m n)).trans
           exact sum_le_sum_of_subset_of_nonneg (hss M) (fun m _ _ => sum_nonneg fun n _ => hf m n)
       _ ≤ _ := (hs q _ _ hq (le_max_left ..) (le_max_left ..)).trans (by
           rw [sq,mul_assoc]
           apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hC.le
             (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (w4_nonneg _))
           apply mul_le_mul (hlog M hM) (hlog N hN)
           · exact Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1≤2) (le_max_left 2 N))
           · linarith [Real.log_nonneg (by linarith : 1 ≤ 2*P)])

private theorem log_or_one_interval {P : ℝ} {A L : ℕ} {z c : ℕ → ℂ} {E : ℝ}
    (hP : 2 ≤ P) (hB : ((A+L:ℕ):ℝ) ≤ 2*P) (hE : 0 ≤ E)
    (hc : c=(fun _ => 1) ∨ c=(fun l : ℕ => (Real.log l:ℂ)))
    (h : ∀ ℓ ≤ L, ‖∑ j ∈ Ioc A (A+ℓ), z j‖ ≤ E) :
    ‖∑ j ∈ Ioc A (A+L), c j*z j‖ ≤ 2*(1+Real.log (2*P))*E := by
  have hl : 0 ≤ Real.log (2*P) := Real.log_nonneg (by linarith)
  rcases hc with rfl|rfl
  · simp only [one_mul]
    exact (h L le_rfl).trans (le_mul_of_one_le_left hE (by linarith))
  obtain rfl|hL := Nat.eq_zero_or_pos L
  · simpa using (show 0 ≤ 2*(1+Real.log (2*P))*E by positivity)
  have hb : 1 ≤ A+L := by omega
  have hb' := Real.log_le_log (Nat.cast_pos.mpr hb) hB
  apply (log_inner_of_unweighted (Nat.le_add_right ..) hb z hE fun t hat ht => ?_).trans
  · exact mul_le_mul_of_nonneg_right (by linarith only [hb']) hE
  · simpa only [Nat.add_sub_of_le hat] using h (t-A) (by omega)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 6000 in
/-- Summation of the quartic Type I rows for the range (MN)⁷ ≤ P³.
The inner coefficient can be one or log l, as in Lemma 3.2. -/
theorem quartic_typeI_double {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P α : ℝ} {q a M N : ℕ} (u v c : ℕ → ℂ) (A L : ℕ → ℕ → ℕ),
      2 ≤ P → 0 ≤ α → 0 < q → a.Coprime q → (q:ℝ) ≤ P^2 → |(q:ℝ)*α-a| ≤ 1/P^2 →
      1 ≤ M → 1 ≤ N → ((M*N:ℕ):ℝ)^7 ≤ P^3 →
      (∀ m ∈ Icc 1 M, ‖u m‖ ≤ 1+Real.log m) → (∀ n ∈ Icc 1 N, ‖v n‖ ≤ 1) →
      (c=(fun _ => 1) ∨ c=(fun l : ℕ => (Real.log l:ℂ))) →
      (∀ m ∈ Icc 1 M, ∀ n ∈ Icc 1 N,
        P/((m:ℝ)*n) ≤ (A m n:ℝ)+1 ∧ ((A m n+L m n:ℕ):ℝ) ≤ 2*(P/((m:ℝ)*n))) →
      ‖∑ m ∈ Icc 1 M, u m * ∑ n ∈ Icc 1 N, v n *
          ∑ l ∈ Ioc (A m n) (A m n+L m n), c l*e (α*((m:ℝ)*n*l)^4)‖ ≤
        C*(P^(7/8+ε)*((M*N:ℕ):ℝ)^(1/8:ℝ) +
          (q:ℝ)^ε*w4 q*P*(1+Real.log (2*P))^4/(1+|α-(a:ℝ)/q| *P^4)) := by
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B,hB,hrow⟩ := quartic_typeI_interval hδ
  obtain ⟨D,hD,hw⟩ := double_weight_envelope hε
  obtain ⟨F,hF,habs⟩ := typeI_log_absorb hδ
  refine ⟨2*B*(F+D),by positivity,?_⟩
  intro P α q a M N u v c A L hP hα hq haq hqhi harr hM hN hMN hu hv hc hlimits
  have hp : 0 < P := by linarith
  have hp1 : 1 ≤ P := by linarith
  have hmnp : ((M*N:ℕ):ℝ) ≤ P := (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hp.le
    (by decide : 7 ≠ 0)).mp (hMN.trans (pow_le_pow_right₀ hp1 (by decide : 3≤7)))
  have hmP := (show (M:ℝ) ≤ ((M*N:ℕ):ℝ) by exact_mod_cast Nat.le_mul_of_pos_right M hN).trans hmnp
  have hnP := (show (N:ℝ) ≤ ((M*N:ℕ):ℝ) by exact_mod_cast Nat.le_mul_of_pos_left N hM).trans hmnp
  let H := 1+Real.log (2*P)
  let Z := 1+|α-(a:ℝ)/q| *P^4
  have hH : 0 < H := by dsimp [H]; linarith [Real.log_nonneg (by linarith : 1 ≤ 2*P)]
  have hZ : 0 < Z := by dsimp [Z]; positivity
  let W := fun m n : ℕ => w4 (q/q.gcd ((m*n)^4))/((m:ℝ)*n)
  let X := fun m n : ℕ => P/((m:ℝ)*n)
  let E := fun m n : ℕ => (X m n)^(7/8+δ)+P/Z*W m n
  let row := fun m n : ℕ => ∑ l ∈ Ioc (A m n) (A m n+L m n), c l*e (α*((m:ℝ)*n*l)^4)
  have hsum {m n : ℕ} (hm : m ∈ Icc 1 M) (hn : n ∈ Icc 1 N) : ‖row m n‖ ≤ 2*H*(B*E m n) := by
    have hmn : m*n ≤ M*N := Nat.mul_le_mul (mem_Icc.mp hm).2 (mem_Icc.mp hn).2
    have hd1 : 1 ≤ ((m*n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (mem_Icc.mp hm).1 (mem_Icc.mp hn).1
    have hd : 0 < ((m*n:ℕ):ℝ) := zero_lt_one.trans_le hd1
    have hdin : ((m*n:ℕ):ℝ) ≤ ((M*N:ℕ):ℝ) := by exact_mod_cast hmn
    have hx : 1 ≤ X m n := by dsimp [X]; rw [← Nat.cast_mul]; exact (one_le_div hd).2 (hdin.trans hmnp)
    have hh : ((m*n:ℕ):ℝ)*X m n=P := by dsimp [X]; rw [← Nat.cast_mul]; field_simp
    have hxp : X m n ≤ P := by
      dsimp [X]; rw [←Nat.cast_mul]; exact div_le_self hp.le hd1
    have hE : 0 ≤ E m n := by dsimp [E,W]; positivity [w4_nonneg (q/q.gcd ((m*n)^4))]
    have hl := hlimits m hm n hn
    have hscale := quartic_typeI_scale hp (zero_lt_one.trans_le hx) hh
        ((pow_le_pow_left₀ (Nat.cast_nonneg _) hdin 7).trans hMN)
    apply log_or_one_interval hP (hl.2.trans (mul_le_mul_of_nonneg_left hxp (by norm_num))) (mul_nonneg hB.le hE) hc
    intro ℓ hℓ
    have hupper : ((A m n + ℓ:ℕ):ℝ) ≤ 2*X m n := (by exact_mod_cast Nat.add_le_add_left hℓ (A m n) :
      ((A m n+ℓ:ℕ):ℝ) ≤ ((A m n+L m n:ℕ):ℝ)).trans hl.2
    have hhrow := hrow hp hx hα hh hq haq hqhi harr hscale hl.1 hupper
    have hphase (l : ℕ) : α*((m:ℝ)*n*l)^4 = ((m*n:ℕ):ℝ)^4*α*(l:ℝ)^4 := by
      push_cast
      ring
    simp only [hphase]
    apply hhrow.trans_eq
    dsimp [E,W,X,Z]
    rw [Nat.gcd_comm ((m*n)^4)]
    ring
  have hterm {m n : ℕ} (hm : m ∈ Icc 1 M) (hn : n ∈ Icc 1 N) :
      ‖u m * (v n * row m n)‖ ≤ (2*B*H^2)*E m n := by
    have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hm).1
    have hmp : (m:ℝ) ≤ P := (by exact_mod_cast (mem_Icc.mp hm).2 : (m:ℝ) ≤ M).trans hmP
    have hup : ‖u m‖ ≤ H := (hu m hm).trans (add_le_add le_rfl
      (Real.log_le_log hm' (by linarith : (m:ℝ) ≤ 2*P)))
    rw [norm_mul,norm_mul]
    calc _ ≤ H*(1*(2*H*(B*E m n))) := mul_le_mul hup
           (mul_le_mul (hv n hn) (hsum hm hn) (norm_nonneg _) zero_le_one)
           (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hH.le
         _ = _ := by ring
  let K := ((M*N:ℕ):ℝ)^(1/8:ℝ)
  let Q := (q:ℝ)^ε*w4 q*P*H^4/Z
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity [w4_nonneg q]
  have hraw : (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, E m n) ≤
      P^(7/8+δ)*K*H^2 + P/Z*(D*(q:ℝ)^ε*w4 q*H^2) := by
    simp only [E,sum_add_distrib,← Finset.mul_sum]
    exact add_le_add (typeI_error_sum hP hδ.le hM hN hmnp)
      (mul_le_mul_of_nonneg_left (hw P hP hq hmP hnP) (div_nonneg hp.le hZ.le))
  have hshift : P^(7/8+δ)*P^δ=P^(7/8+ε) := by
    rw [← Real.rpow_add hp]; congr 1; dsimp [δ]; ring
  have hminor : (P^(7/8+δ)*K)*H^4 ≤ F*(P^(7/8+ε)*K) := by
    calc _ ≤ (P^(7/8+δ)*K)*(F*P^δ) :=
            mul_le_mul_of_nonneg_left (habs P hP) (mul_nonneg (Real.rpow_nonneg hp.le _) hK)
         _ = _ := by rw [← hshift]; ring
  change ‖∑ m ∈ Icc 1 M, u m*∑ n ∈ Icc 1 N, v n*row m n‖ ≤
    2*B*(F+D)*(P^(7/8+ε)*K+Q)
  simp_rw [Finset.mul_sum]
  calc _ ≤ ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, (2*B*H^2)*E m n := by
           exact (norm_sum_le ..).trans (sum_le_sum fun m hm => (norm_sum_le ..).trans
             (sum_le_sum fun n hn => hterm hm hn))
       _ = (2*B*H^2)*(∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, E m n) := by simp only [Finset.mul_sum]
       _ ≤ (2*B*H^2)*(P^(7/8+δ)*K*H^2+P/Z*(D*(q:ℝ)^ε*w4 q*H^2)) :=
         mul_le_mul_of_nonneg_left hraw (by positivity)
       _ = 2*B*((P^(7/8+δ)*K)*H^4+D*Q) := by dsimp [Q]; ring
       _ ≤ 2*B*(F*(P^(7/8+ε)*K)+D*Q) :=
         mul_le_mul_of_nonneg_left (add_le_add hminor le_rfl) (by positivity)
       _ ≤ _ := by
         have hslack : 0 ≤ 2*B*(D*(P^(7/8+ε)*K)+F*Q) := by positivity
         linarith only [hslack]

/-- The genuine hyperbola cutoffs P < mnl ≤ P' of Lemma 3.2 in the small-product range. -/
theorem quartic_typeI_hyperbola {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P P' α : ℝ} {q a M N : ℕ} (u v c : ℕ → ℂ),
      2 ≤ P → P ≤ P' → P' ≤ 2*P → 0 ≤ α → 0 < q → a.Coprime q →
      (q:ℝ) ≤ P^2 → |(q:ℝ)*α-a| ≤ 1/P^2 → 1 ≤ M → 1 ≤ N → ((M*N:ℕ):ℝ)^7 ≤ P^3 →
      (∀ m ∈ Icc 1 M, ‖u m‖ ≤ 1+Real.log m) → (∀ n ∈ Icc 1 N, ‖v n‖ ≤ 1) →
      (c=(fun _ => 1) ∨ c=(fun l : ℕ => (Real.log l:ℂ))) →
      ‖∑ m ∈ Icc 1 M, u m * ∑ n ∈ Icc 1 N, v n *
        ∑ l ∈ Ioc ⌊P/((m:ℝ)*n)⌋₊ ⌊P'/((m:ℝ)*n)⌋₊, c l*e (α*((m:ℝ)*n*l)^4)‖ ≤
        C*(P^(7/8+ε)*((M*N:ℕ):ℝ)^(1/8:ℝ) +
           (q:ℝ)^ε*w4 q*P*(1+Real.log (2*P))^4/(1+|α-(a:ℝ)/q| *P^4)) := by
  obtain ⟨C,hC,hs⟩ := quartic_typeI_double hε
  refine ⟨C,hC,?_⟩
  intro P P' α q a M N u v c hP hPP' hP' hα hq haq hqhi harr hM hN hMN hu hv hc
  let A := fun m n : ℕ => ⌊P/((m:ℝ)*n)⌋₊
  let B := fun m n : ℕ => ⌊P'/((m:ℝ)*n)⌋₊
  let L := fun m n : ℕ => B m n - A m n
  have hend (m n : ℕ) : A m n+L m n=B m n := by
    have hle : A m n ≤ B m n := Nat.floor_mono (div_le_div_of_nonneg_right hPP' (by positivity))
    dsimp only [L]
    omega
  have hlimits (m n : ℕ) : P/((m:ℝ)*n) ≤ (A m n:ℝ)+1 ∧
      ((A m n+L m n:ℕ):ℝ) ≤ 2*(P/((m:ℝ)*n)) := by
    rw [hend]
    refine ⟨(Nat.lt_floor_add_one _).le,?_⟩
    have hpos : 0 ≤ P' := by linarith
    calc (B m n:ℝ) ≤ P'/((m:ℝ)*n) := Nat.floor_le (by positivity)
         _ ≤ (2*P)/((m:ℝ)*n) := div_le_div_of_nonneg_right hP' (by positivity)
         _ = _ := by ring
  simpa only [hend,A,B] using hs u v c A L hP hα hq haq hqhi harr hM hN hMN hu hv hc
    (fun m _ n _ => hlimits m n)

/-- The corresponding single-dilation bound, allowing logarithmic coefficients in either row. -/
theorem quartic_typeI_single {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P P' α : ℝ} {q a M : ℕ} (u c : ℕ → ℂ),
      2 ≤ P → P ≤ P' → P' ≤ 2*P → 0 ≤ α → 0 < q → a.Coprime q →
      (q:ℝ) ≤ P^2 → |(q:ℝ)*α-a| ≤ 1/P^2 → 1 ≤ M → (M:ℝ)^7 ≤ P^3 →
      (∀ m ∈ Icc 1 M, ‖u m‖ ≤ 1+Real.log m) →
      (c=(fun _ => 1) ∨ c=(fun l : ℕ => (Real.log l:ℂ))) →
      ‖∑ m ∈ Icc 1 M, u m * ∑ l ∈ Ioc ⌊P/(m:ℝ)⌋₊ ⌊P'/(m:ℝ)⌋₊, c l*e (α*((m:ℝ)*l)^4)‖ ≤
        C*(P^(7/8+ε)*(M:ℝ)^(1/8:ℝ) +
           (q:ℝ)^ε*w4 q*P*(1+Real.log (2*P))^4/(1+|α-(a:ℝ)/q| *P^4)) := by
  obtain ⟨C,hC,hs⟩ := quartic_typeI_hyperbola hε
  refine ⟨C,hC,?_⟩
  intro P P' α q a M u c hP hPP' hP' hα hq haq hqhi harr hM hMN hu hc
  simpa using hs (N := 1) u (fun _ => 1) c hP hPP' hP' hα hq haq hqhi harr hM le_rfl
    (by simpa using hMN) hu (fun _ _ => by simp) hc

end
end KawadaWooley.Vaughan
end

section
namespace KawadaWooley.Vaughan
open Finset AnalyticNumberTheory.ExponentialSums KawadaWooley.QuarticWeight
noncomputable section

/-- The small segments S₄(0,U) and S₅(0,U) in (3.43) and (3.47), with U = ⌊P^(1/4)⌋. -/
theorem quartic_small_vaughan {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P P' α : ℝ} {q a V : ℕ},
      2 ≤ P → P ≤ P' → P' ≤ 2*P → 0 ≤ α → 0 < q → a.Coprime q →
      (q:ℝ) ≤ P^2 → |(q:ℝ)*α-a| ≤ 1/P^2 →
      let U := ⌊P^(1/4:ℝ)⌋₊
      let E := C*(P^(29/32+ε)+(q:ℝ)^ε*w4 q*P*(1+Real.log (2*P))^4/(1+|α-(a:ℝ)/q| *P^4))
      (‖∑ m ∈ Icc 1 U, (lambdaZero U V m : ℂ) *
        ∑ l ∈ Ioc (⌊P⌋₊/m) (⌊P'⌋₊/m), KawadaWooley.oscillation 3 α (m*l:ℕ)‖ ≤ E) ∧
      (‖∑ m ∈ Icc 1 U, (smallMu V m : ℂ) *
        ∑ l ∈ Ioc (⌊P⌋₊/m) (⌊P'⌋₊/m), (Real.log l:ℂ)*KawadaWooley.oscillation 3 α (m*l:ℕ)‖ ≤ E) := by
  obtain ⟨C,hC,hS⟩ := quartic_typeI_single hε
  refine ⟨C,hC,?_⟩
  intro P P' α q a V hP hPP' hP' hα hq haq hqhi harr
  let U := ⌊P^(1/4:ℝ)⌋₊
  have hp : 0<P := by linarith
  have hroot : 1 ≤ P^(1/4:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hU : 1 ≤ U := Nat.le_floor (by simpa using hroot)
  have hUf : (U:ℝ) ≤ P^(1/4:ℝ) := Nat.floor_le (Real.rpow_nonneg hp.le _)
  have hU7 : (U:ℝ)^7 ≤ P^3 := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hUf 7).trans
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast P 3]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hA : P^(7/8+ε)*(U:ℝ)^(1/8:ℝ) ≤ P^(29/32+ε) := by
    calc _ ≤ P^(7/8+ε)*(P^(1/4:ℝ))^(1/8:ℝ) := mul_le_mul_of_nonneg_left
               (Real.rpow_le_rpow (Nat.cast_nonneg _) hUf (by norm_num)) (Real.rpow_nonneg hp.le _)
         _ = _ := by rw [← Real.rpow_mul hp.le,← Real.rpow_add hp]; congr 1; ring
  have hcoeff₄ (m : ℕ) (_ : m ∈ Icc 1 U) : ‖(lambdaZero U V m:ℂ)‖ ≤ 1+Real.log m := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [lambdaZero_abs_le U V m]
  have hcoeff₅ (m : ℕ) (hm : m ∈ Icc 1 U) : ‖(smallMu V m:ℂ)‖ ≤ 1+Real.log m := by
    rw [Complex.norm_real,Real.norm_eq_abs,smallMu_eq]
    have hl : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hm).1)
    split_ifs
    · have hb : |(ArithmeticFunction.moebius m:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      linarith only [hl,hb]
    · simp; linarith
  have h4 := hS (fun m => (lambdaZero U V m:ℂ)) (fun _ => 1) hP hPP' hP' hα hq haq hqhi harr
    hU hU7 hcoeff₄ (Or.inl rfl)
  have h5 := hS (fun m => (smallMu V m:ℂ)) (fun l : ℕ => (Real.log l:ℂ)) hP hPP' hP' hα hq haq hqhi harr
    hU hU7 hcoeff₅ (Or.inr rfl)
  have h4' := h4.trans (mul_le_mul_of_nonneg_left (add_le_add hA le_rfl) hC.le)
  have h5' := h5.trans (mul_le_mul_of_nonneg_left (add_le_add hA le_rfl) hC.le)
  simpa only [U,oscillation_eq,Nat.cast_mul,Nat.floor_div_natCast,one_mul,show 3+1=4 by rfl]
    using And.intro h4' h5'

end
end KawadaWooley.Vaughan
end

section
namespace KawadaWooley.Vaughan
open Finset ArithmeticFunction
noncomputable section

abbrev realRectangle (P B X Y U V : ℕ) (α : ℝ) (a b : ℕ → ℝ) :=
  rectangle P B X Y U V α (fun m => (a m:ℂ)) (fun n => (b n:ℂ))

private theorem lambdaZero_support {U V v : ℕ} (hv : U*V < v) : lambdaZero U V v=0 := by
  rw [lambdaZero,ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro d hd
  have hpair := (Nat.mem_divisorsAntidiagonal.mp hd).1
  by_cases h : d.1 ≤ V
  · have h' : ¬ d.2 ≤ U := by
      intro hz
      have hw := Nat.mul_le_mul h hz
      rw [hpair,Nat.mul_comm V U] at hw
      omega
    simp [smallLambda,truncation,h']
  · simp [smallMu_eq,h]

private theorem flip_middle (P B U V : ℕ) (α : ℝ) (a b : ℕ → ℝ) :
    realRectangle P B U V 0 B α a b =
      realRectangle P B (P/V) (B/(U+1)) U V α b a := by
  unfold realRectangle
  rw [rectangle_clip,rectangle_transpose]
  simp only [Nat.zero_max,min_eq_right (Nat.div_le_self B (U+1))]

private theorem truncate_large {P B U V : ℕ} (hPB : P ≤ B) (hV : 1 ≤ V)
    (α : ℝ) (a b : ℕ → ℝ) :
    realRectangle P B V B U B α a b =
      realRectangle P B V (B/(U+1)) U B α a b := by
  unfold realRectangle
  rw [rectangle_transpose,rectangle_clip,rectangle_transpose]
  have hdiv : P/B ≤ V := by
    obtain rfl|hb := Nat.eq_zero_or_pos B
    · simp
    · exact ((Nat.div_le_div_right hPB).trans_eq (Nat.div_self hb)).trans hV
  simp only [max_eq_left hdiv,min_eq_right (Nat.div_le_self B (U+1))]

/-- The three exact equalities used in (3.39)–(3.47). The medium pieces
are transposed, and the Type II longer variable ends at B/(U+1). -/
theorem vaughan_rectangle_dissection {P B U V : ℕ} (hPB : P ≤ B) (hU : 1 ≤ U)
    (hUV : U ≤ V) (hUVB : U*V ≤ B) (α : ℝ) :
    let W := B/(U+1)
    let J := P/V
    let logW := fun n : ℕ => Real.log n
    let oneW := fun _ : ℕ => (1:ℝ)
    (block P B (smallMu V) logW 3 α =
      realRectangle P B 0 U 0 B α (smallMu V) logW +
      realRectangle P B J W U V α logW (smallMu V)) ∧
    (block P B (lambdaZero U V) oneW 3 α =
      (realRectangle P B 0 U 0 B α (lambdaZero U V) oneW +
       realRectangle P B J W U V α oneW (lambdaZero U V)) +
      realRectangle P B V (U*V) 0 B α (lambdaZero U V) oneW) ∧
    (block P B (fun m => if V < m then lambdaOne V m else 0)
        (fun n => if U < n then vonMangoldt n else 0) 3 α =
      realRectangle P B V W U B α (lambdaOne V) vonMangoldt) := by
  dsimp only
  have hV : 1 ≤ V := hU.trans hUV
  have hVV : V ≤ U*V := Nat.le_mul_of_pos_left V hU
  have hVB := hVV.trans hUVB
  have hsub (x y : ℕ) (hy : y ≤ B) : Ioc x y ⊆ Ioc 0 B := Ioc_subset_Ioc (Nat.zero_le x) hy
  constructor
  · rw [block_as_rectangle]
    rw [rectangle_support (C := 0) (D := V) α _ _ (hsub 0 V hVB) (by
      intro m hm hn
      have hh : ¬m ≤ V := fun hv => hn (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,hv⟩)
      simp [smallMu_eq,hh])]
    rw [rectangle_split (Nat.zero_le U) hUV,← flip_middle P B U V α (smallMu V) (fun n => Real.log n)]
  constructor
  · rw [block_as_rectangle]
    rw [rectangle_support (C := 0) (D := U*V) α _ _ (hsub 0 _ hUVB) (by
      intro m hm hn
      have hh : U*V < m := lt_of_not_ge (fun hv => hn (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,hv⟩))
      simp only [lambdaZero_support hh,Complex.ofReal_zero])]
    rw [rectangle_split (Nat.zero_le V) hVV,rectangle_split (Nat.zero_le U) hUV,
      ← flip_middle P B U V α (lambdaZero U V) (fun _ => 1)]
  · let A := fun m : ℕ => (lambdaOne V m:ℂ)
    let G := fun n : ℕ => (vonMangoldt n:ℂ)
    let maskA := fun m : ℕ => if m ∈ Ioc V B then A m else 0
    let maskG := fun n : ℕ => if n ∈ Ioc U B then G n else 0
    rw [block_as_rectangle]
    calc _ = rectangle P B 0 B 0 B α maskA maskG := by
              unfold rectangle
              apply sum_congr rfl
              intro m hm
              apply sum_congr rfl
              intro n hn
              dsimp only [maskA,maskG,A,G]
              by_cases hm' : V < m <;> by_cases hn' : U < n <;>
                simp [mem_Ioc,(mem_Ioc.mp hm).2,(mem_Ioc.mp hn).2,hm',hn']
         _ = rectangle P B V B 0 B α A maskG := rectangle_mask_outer α A maskG (hsub V B le_rfl)
         _ = rectangle P B 0 B V B α maskG A := rectangle_transpose ..
         _ = rectangle P B U B V B α G A := rectangle_mask_outer α G A (hsub U B le_rfl)
         _ = rectangle P B V B U B α A G := rectangle_transpose ..
         _ = _ := truncate_large hPB hV α (lambdaOne V) vonMangoldt

/-- A uniform absolute bound on a clipped Type II bilinear sum in one dyadic interval. -/
def dyadicEstimate (P B X Y U V : ℕ) (α : ℝ) (a b : ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ m u : ℕ, X ≤ m → m < u → u ≤ min Y (2*m) →
    ‖KawadaWooley.Bilinear.bilinear 4 α m u (Ioc (max U (P/u)) (min V (B/(m+1))))
      (fun n => P/n) (fun n => B/n) (fun n => (a n:ℂ)) (fun n => (b n:ℂ))‖ ≤ E

/-- The four dyadic dissections (3.39), (3.41), (3.42), and (3.46), with a common
number of intervals. The two initial short sums are precisely the Type I pieces. -/
theorem vaughan_dyadic_reduction {P B U V : ℕ} (hPB : P ≤ B) (hU : 1 ≤ U)
    (hUV : U ≤ V) (hVP : V ≤ P) (hUVB : U*V ≤ B) (α : ℝ) {I E : ℝ}
    (hE : 0 ≤ E)
    (hI₁ : ‖realRectangle P B 0 U 0 B α (smallMu V) (fun n => Real.log n)‖ ≤ I)
    (hI₂ : ‖realRectangle P B 0 U 0 B α (lambdaZero U V) (fun _ => 1)‖ ≤ I)
    (h₁ : dyadicEstimate P B (P/V) (B/(U+1)) U V α (fun n => Real.log n) (smallMu V) E)
    (h₂ : dyadicEstimate P B (P/V) (B/(U+1)) U V α (fun _ => 1) (lambdaZero U V) E)
    (h₃ : dyadicEstimate P B V (U*V) 0 B α (lambdaZero U V) (fun _ => 1) E)
    (h₄ : dyadicEstimate P B V (B/(U+1)) U B α (lambdaOne V) vonMangoldt E) :
    let J := ((Nat.log 2 B+1:ℕ):ℝ)*E
    (‖block P B (smallMu V) (fun n => Real.log n) 3 α‖ ≤ I+J) ∧
    (‖block P B (lambdaZero U V) (fun _ => 1) 3 α‖ ≤ I+2*J) ∧
    (‖block P B (fun m => if V < m then lambdaOne V m else 0)
       (fun n => if U < n then vonMangoldt n else 0) 3 α‖ ≤ J) := by
  let J := ((Nat.log 2 B+1:ℕ):ℝ)*E
  have hV := hU.trans hUV
  have hJ : 0 < P/V := Nat.div_pos hVP hV
  have hb {X Y U' V' : ℕ} {a b : ℕ → ℝ} (hx : 0 < X) (hy : Y≤B)
      (h : dyadicEstimate P B X Y U' V' α a b E) : ‖realRectangle P B X Y U' V' α a b‖ ≤ J := by
    apply (rectangle_dyadic_bound α _ _ hE hx h).trans
    apply mul_le_mul_of_nonneg_right _ hE
    exact_mod_cast Nat.add_le_add_right (Nat.log_monotone hy) 1
  obtain ⟨h₁',h₂',h₃'⟩ := vaughan_rectangle_dissection hPB hU hUV hUVB α
  rw [h₁',h₂',h₃']
  refine ⟨(norm_add_le ..).trans (add_le_add hI₁ (hb hJ (Nat.div_le_self ..) h₁)),?_,
    hb hV (Nat.div_le_self ..) h₄⟩
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add hI₂ (hb hJ (Nat.div_le_self ..) h₂)))
    (hb hV hUVB h₃)).trans_eq
  ring

end
end KawadaWooley.Vaughan
end

section
namespace KawadaWooley.Vaughan
open Finset ArithmeticFunction
noncomputable section

set_option maxHeartbeats 900000 in
/-- The thresholds at which Vaughan's three blocks are split, including all floors. -/
theorem vaughan_thresholds {P : ℝ} (hP : 256 ≤ P) :
    let U := ⌊P^(1/4:ℝ)⌋₊
    let V := ⌊Real.sqrt P⌋₊
    1 ≤ U ∧ U ≤ V ∧ V ≤ ⌊P⌋₊ ∧ U*V ≤ ⌊P⌋₊ ∧ V ≤ ⌊P⌋₊/V ∧
    P ≤ 2*(V:ℝ)^2 ∧ (U*V:ℕ) ≤ P^(3/4:ℝ) ∧
    2*P^(3/4:ℝ) ≤ P := by
  dsimp only
  let U := ⌊P^(1/4:ℝ)⌋₊
  let V := ⌊Real.sqrt P⌋₊
  have hp : 0 < P := by linarith
  have hp1 : 1 ≤ P := by linarith
  have hvf : (V:ℝ) ≤ Real.sqrt P := Nat.floor_le (Real.sqrt_nonneg _)
  have huf : (U:ℝ) ≤ P^(1/4:ℝ) := Nat.floor_le (Real.rpow_nonneg hp.le _)
  have hs : Real.sqrt P=P^(1/2:ℝ) := Real.sqrt_eq_rpow _
  have hquarter : 2 ≤ P^(1/4:ℝ) := by
    calc (2:ℝ) = ((2:ℝ)^4)^(1/4:ℝ) := by
           rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]; norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by norm_num; linarith) (by norm_num)
  have hu : 1 ≤ U := Nat.le_floor (by push_cast; linarith)
  have huv : U ≤ V := by
    apply Nat.floor_mono
    rw [hs]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  have hsquare : Real.sqrt P ^ 2 = P := Real.sq_sqrt hp.le
  have hvfloor : Real.sqrt P < (V:ℝ)+1 := Nat.lt_floor_add_one _
  have hvlarge : 3 ≤ (V:ℝ) := by
    have hs3 : (3:ℝ) ≤ Real.sqrt P := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
    exact_mod_cast (Nat.le_floor (by simpa using hs3) : 3 ≤ V)
  have hhalf : P ≤ 2*(V:ℝ)^2 := by
    have hsle := pow_le_pow_left₀ (Real.sqrt_nonneg _) hvfloor.le 2
    nlinarith [sq_nonneg ((V:ℝ)-2)]
  have hVV : V*V ≤ ⌊P⌋₊ := by
    apply Nat.le_floor
    push_cast
    simpa only [← sq,hsquare] using mul_le_mul hvf hvf (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hUVscale : (U*V:ℕ) ≤ P^(3/4:ℝ) := by
    push_cast
    apply (mul_le_mul huf hvf (Nat.cast_nonneg _) (Real.rpow_nonneg hp.le _)).trans_eq
    rw [hs,← Real.rpow_add hp]; congr 1; norm_num
  have hupper : 2*P^(3/4:ℝ) ≤ P := by
    apply (mul_le_mul_of_nonneg_right hquarter (Real.rpow_nonneg hp.le _)).trans_eq
    rw [← Real.rpow_add hp]; norm_num
  have hv : 0 < V := hu.trans huv
  exact ⟨hu,huv,(Nat.le_mul_of_pos_left V hv).trans hVV,(Nat.mul_le_mul_right V huv).trans hVV,
    (Nat.le_div_iff_mul_le hv).mpr hVV,hhalf,hUVscale,hupper⟩

/-- Every long-variable interval in (3.39)–(3.46) lies in the admissible Type II range. -/
theorem vaughan_typeII_range {P : ℝ} {B X Y m u : ℕ} (hP : 256 ≤ P) (hB : (B:ℝ) ≤ 2*P)
    (hl : ⌊Real.sqrt P⌋₊ ≤ X) (hm : X ≤ m) (hmu : m < u) (hut : u ≤ min Y (2*m))
    (hY : Y ≤ max (⌊P^(1/4:ℝ)⌋₊ * ⌊Real.sqrt P⌋₊) (B/(⌊P^(1/4:ℝ)⌋₊+1))) :
    0 < m ∧ (m:ℝ) ≤ 2*P^(3/4:ℝ) ∧ (m:ℝ) ≤ P ∧ P ≤ 2*(m:ℝ)^2 := by
  obtain ⟨hU,hUV,_,_,_,hs,huv,hupper⟩ := vaughan_thresholds hP
  have hp : 0 < P := by linarith
  have hvm := hl.trans hm
  have hmpos : 0 < m := hU.trans (hUV.trans hvm)
  have htop : (m:ℝ) ≤ 2*P^(3/4:ℝ) := by
    apply (Nat.cast_le.mpr ((hmu.le.trans (hut.trans (min_le_left ..))).trans hY) : (m:ℝ) ≤ _).trans
    rw [Nat.cast_max]
    apply max_le
    · exact huv.trans (by linarith [Real.rpow_nonneg hp.le (3/4:ℝ)])
    · apply (Nat.cast_div_le (α := ℝ)).trans
      apply (div_le_iff₀ (by positivity)).mpr
      have h := Nat.lt_floor_add_one (P^(1/4:ℝ))
      have hscale : 2*P^(3/4:ℝ)*P^(1/4:ℝ) = 2*P := by
        rw [mul_assoc,← Real.rpow_add hp]; norm_num
      apply hB.trans
      rw [← hscale]
      push_cast
      exact mul_le_mul_of_nonneg_left h.le (by positivity)
  exact ⟨hmpos,htop,htop.trans hupper,hs.trans (by gcongr)⟩

/-- The clipped columns are contained in (N,4N] for N=P/(2m), even at real endpoints. -/
theorem vaughan_columns {P : ℝ} {B U V m u : ℕ} (hm : 0 < m) (hmu : m < u)
    (hut : u ≤ 2*m) (hB : (B:ℝ) ≤ 2*P) {n : ℕ}
    (hn : n ∈ Ioc (max U (⌊P⌋₊/u)) (min V (B/(m+1)))) :
    P/(2*m) < (n:ℝ) ∧ (n:ℝ) ≤ 4*(P/(2*m)) := by
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hn
  have hu : 0 < u := hm.trans hmu
  have hlow := (Nat.div_lt_iff_lt_mul hu).mp ((le_max_right ..).trans_lt hl)
  have hhigh := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mp (hh.trans (min_le_right ..))
  have hlow' : P < (n*u:ℕ) := (Nat.floor_lt' (by omega : n*u ≠ 0)).mp hlow
  have hhigh' : (n:ℝ)*m ≤ 2*P := by
    simpa only [Nat.cast_mul] using (Nat.cast_le.mpr ((Nat.mul_le_mul_left n (Nat.le_succ m)).trans hhigh) : _ ≤ (B:ℝ)).trans hB
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  constructor
  · apply (div_lt_iff₀ (by positivity)).mpr
    push_cast at hlow'
    have h := Nat.cast_le (α := ℝ).mpr hut
    push_cast at h
    linarith only [hlow',(mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))]
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith

/-- A single coefficient energy and column norm bound for all four Vaughan dyadic pieces. -/
theorem vaughan_coefficients {P : ℝ} {m u B : ℕ} (hP : 1 ≤ P) (hmu : m < u)
    (hu : u ≤ 2*m) (hub : (u:ℝ) ≤ 2*P) (hB : (B:ℝ) ≤ 2*P)
    (U V : ℕ) {a b : ℕ → ℝ}
    (ha : a = (fun n : ℕ => Real.log n) ∨ a = (fun _ => 1) ∨ a = lambdaZero U V ∨ a = lambdaOne V)
    (hb : b = smallMu V ∨ b = lambdaZero U V ∨ b = (fun _ => 1) ∨ b = vonMangoldt) :
    (∑ r ∈ Ioc m u, ‖(a r:ℂ)‖^2) ≤ (2*m:ℕ)*(1+Real.log (2*P))^3 ∧
    ∀ n ∈ Ioc 0 B, ‖(b n:ℂ)‖ ≤ 1+Real.log (2*P) := by
  let L := 1+Real.log (2*P)
  have hlog : 0 ≤ Real.log (2*P) := Real.log_nonneg (by linarith)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have log_le {n : ℕ} (hn : 0 < n) (h : (n:ℝ) ≤ 2*P) : |Real.log n| ≤ Real.log (2*P) := by
    rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn))]
    exact Real.log_le_log (by positivity) h
  have row (h : ∀ r ∈ Ioc m u, |a r| ≤ L) : (∑ r ∈ Ioc m u, ‖(a r:ℂ)‖^2) ≤ (2*m:ℕ)*L^3 := by
    calc _ ≤ ∑ _r ∈ Ioc m u, L^2 := by
           apply sum_le_sum; intro r hr
           rw [Complex.norm_real,Real.norm_eq_abs]
           exact pow_le_pow_left₀ (abs_nonneg _) (h r hr) 2
         _ = ((u-m:ℕ):ℝ)*L^2 := by simp
         _ ≤ (2*m:ℕ)*L^3 := by
           apply mul_le_mul (by exact_mod_cast (Nat.sub_le u m).trans hu) _ (sq_nonneg _) (Nat.cast_nonneg _)
           exact (le_mul_of_one_le_right (sq_nonneg L) hL).trans_eq (pow_succ L 2).symm
  have le_r {r : ℕ} (hr : r ∈ Ioc m u) : |Real.log r| ≤ Real.log (2*P) :=
    log_le ((Nat.zero_le m).trans_lt (mem_Ioc.mp hr).1)
      ((Nat.cast_le.mpr (mem_Ioc.mp hr).2).trans hub)
  constructor
  · rcases ha with rfl|rfl|rfl|rfl
    · exact row fun r hr => (le_r hr).trans (by dsimp [L]; linarith)
    · exact row fun _ _ => by simpa using hL
    · apply row
      intro r hr
      exact (lambdaZero_abs_le U V r).trans ((le_abs_self _).trans ((le_r hr).trans (by dsimp [L]; linarith)))
    · have h := OAI.Problem337.DivisorSquareMean.sum_norm_sq_le_log_of_subset
          (fun r : ℕ => (lambdaOne V r:ℂ)) (Ioc m u) u 1
          (Ioc_subset_Ioc (Nat.zero_le m) le_rfl) (by
            intro r hr; rw [Complex.norm_real,Real.norm_eq_abs,one_mul]; exact lambdaOne_abs_le V r)
      simp only [one_pow,one_mul] at h
      apply h.trans
      apply mul_le_mul (Nat.cast_le.mpr hu) _ (by positivity) (Nat.cast_nonneg _)
      have hlu := log_le (Nat.zero_lt_of_lt hmu) hub
      apply pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast Nat.zero_lt_of_lt hmu : (1:ℝ) ≤ u)]) _ 3
      linarith only [(le_abs_self _).trans hlu]
  · intro n hn
    rw [Complex.norm_real,Real.norm_eq_abs]
    have hln := log_le (mem_Ioc.mp hn).1 ((Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans hB)
    rcases hb with rfl|rfl|rfl|rfl
    · rw [smallMu_eq]
      split_ifs
      · exact (by exact_mod_cast abs_moebius_le_one : |(moebius n:ℝ)| ≤ 1).trans hL
      · simpa using (zero_le_one.trans hL)
    · exact (lambdaZero_abs_le U V n).trans ((le_abs_self _).trans (by linarith))
    · simpa using hlog
    · rw [abs_of_nonneg vonMangoldt_nonneg]
      exact (vonMangoldt_le_log).trans ((le_abs_self _).trans (by linarith))

end
end KawadaWooley.Vaughan
end
