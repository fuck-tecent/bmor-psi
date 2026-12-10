import Conjectures.Goldbach.KcTargetThm113Powers.TypeICombined

namespace GoldbachPreparation.TypeICenter
open Finset Filter TypeICombined TypeIWeights TypeIRows TypeIMain TypeIBrun ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

def primeCenterF (N : ℕ) (fam : Finset ℕ) (v : ℕ) : ℝ :=
  if N ≤ 4*v ∧ 4*v ≤ 3*N then
    ∑ a ∈ fam, if a ∣ N-v ∧ ((N-v)/a).Prime then Real.log (((N-v)/a:ℕ):ℝ) else 0
  else 0

def Wset (N a : ℕ) := (Icc 1 N).filter (fun v =>
  (N ≤ 4*v ∧ 4*v ≤ 3*N) ∧ a ∣ N-v ∧ ((N-v)/a).Prime)

lemma image_center {N a : ℕ} (hN : 0 < N) (ha : 0 < a) :
    Wset N a = (sample (N/a) (loCenter N a) (hiCenter N a)).image (fun q => N-a*q) := by
  ext v
  constructor
  · intro hv
    obtain ⟨hi,⟨hv1,hv2⟩,had,hq⟩ := Finset.mem_filter.mp hv
    have vn := (Finset.mem_Icc.mp hi).2
    have eq := Nat.mul_div_cancel' had
    refine Finset.mem_image.mpr ⟨(N-v)/a,(central_sample ha hN).mpr ⟨hq,by rw [eq]; omega,by rw [eq]; omega⟩,?_⟩
    rw [eq]; omega
  · intro him; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp him
    obtain ⟨hp,hl,hh⟩ := (central_sample ha hN).mp hq
    have hv : a*q ≤ N := by omega
    have diff : N-(N-a*q)=a*q := by omega
    apply Finset.mem_filter.mpr
    rw [diff,Nat.mul_div_cancel_left _ ha]
    exact ⟨mem_Icc.mpr ⟨by omega,Nat.sub_le ..⟩,⟨by omega,by omega⟩,dvd_mul_right ..,hp⟩

/-- Exact transposition from the q-sample to the prime-only central F(v).
No exception is lost at either rational endpoint. -/
theorem transpose_center (N : ℕ) (hN : 0 < N) (fam : Finset ℕ)
    (hA : ∀ a ∈ fam, 0 < a) (G : ℕ → ℝ) :
    ∑ v ∈ Icc 1 N, primeCenterF N fam v*G v =
    ∑ a ∈ fam, ∑ q ∈ sample (N/a) (loCenter N a) (hiCenter N a), Real.log q*G (N-a*q) := by
  have expr (v : ℕ) : primeCenterF N fam v * G v =
    ∑ a ∈ fam, if (N ≤ 4*v ∧ 4*v ≤ 3*N) ∧ a ∣ N-v ∧ ((N-v)/a).Prime then
      Real.log (((N-v)/a:ℕ):ℝ) * G v else 0 := by
    by_cases hv : N ≤ 4*v ∧ 4*v ≤ 3*N
    · simp only [primeCenterF,hv,ite_true,true_and,Finset.sum_mul,ite_mul,zero_mul]
    · simp [primeCenterF,hv]
  simp_rw [expr]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_filter]
  change (∑ v ∈ Wset N a, Real.log (((N-v)/a:ℕ):ℝ)*G v) = _
  rw [image_center hN (hA a ha)]
  have facts (q) (hq : q ∈ sample (N/a) (loCenter N a) (hiCenter N a)) : a*q ≤ N := by
    have hr := ((central_sample (hA a ha) hN).mp hq).2.2; omega
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl; intro q hq
    simp only [Nat.sub_sub_self (facts q hq),Nat.mul_div_cancel_left _ (hA a ha)]
  · intro q hq t ht e
    change N-a*q=N-a*t at e
    have d : a*q=a*t := by have h₁ := facts q hq; have h₂ := facts t ht; omega
    exact Nat.eq_of_mul_eq_mul_left (hA a ha) d

def rowValue (N Z U V v : ℕ) : ℝ :=
  (∑ d ∈ domain N Z U, (μ d:ℝ)*(Real.log v-Real.log d)*hit v d) -
  (∑ t ∈ pairSet N Z U V, ((μ t.1:ℝ)*vonMangoldt t.2)*hit v (product t))

def roughInd (Z v : ℕ) : ℝ := if Rough Z v then 1 else 0

lemma exact_sieve {N a Z q : ℕ} (ha : a.Coprime N) (hq : q.Prime) (hz : Z < q)
    (hqn : a*q ≤ N) : avoid (primes N a Z) (N-a*q) = roughInd Z (N-a*q) := by
  have eq : N = 1*(N-a*q) + a*q := by omega
  have hr : Rough Z 1 := fun p hp _ => hp.not_dvd_one
  simpa only [one_mul,roughInd] using avoid_is_rough eq hq hz ha hr

lemma raw_sample {N a Z U V lo hi : ℕ} (hu : U ≤ N-a*hi) :
    rawI N a Z U V lo hi = ∑ q ∈ sample (N/a) lo hi,
      (Real.log q*avoid (primes N a Z) (N-a*q))*rowValue N Z U V (N-a*q) := by
  let Q := sample (N/a) lo hi
  let F q := avoid (primes N a Z) (N-a*q)
  let v q := N-a*q
  have qs (q) (hq : q ∈ Icc 1 (N/a)) : 1 ≤ q ∧ q ≤ N :=
    ⟨(Finset.mem_Icc.mp hq).1,(Finset.mem_Icc.mp hq).2.trans (Nat.div_le_self ..)⟩
  have c (h) (w : ℕ → ℝ) : (∑ i ∈ range (N/a), w (i+1)*primeWeight (i+1)*hit (v (i+1)) h*F (i+1)) =
      testSum (N/a) (fun q => w q*hit (v q) h*F q) := by
    apply Finset.sum_congr rfl; intro i hi; ring
  have e1 (h) (hh : h ∈ domain N Z U) : testSum (N/a) (fun q => first N a lo hi h q*hit (v q) h*F q) =
      ∑ q ∈ Q, (Real.log q*F q)*((μ h:ℝ)*(Real.log ((v q):ℝ)-Real.log h)*hit (v q) h) := by
    apply test_to_sample
    · intro q hq hl hr
      have hf := domain_facts hh
      have hv : h ≤ v q := hf.2.1.trans (hu.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left a hr) N))
      have logle := Real.log_le_log (by exact_mod_cast hf.1 : (0:ℝ)<h) (show (h:ℝ) ≤ v q by exact_mod_cast hv)
      simp only [first,left,right,hl,hr,ite_true,← show v q = N-a*q from rfl,
        cap_eq (qs q hq).1 (qs q hq).2,cap_eq (hf.1.trans hv) (Nat.sub_le ..),
        cap_eq hf.1 (hv.trans (Nat.sub_le ..)), max_eq_right (sub_nonneg.mpr logle)]
      ring
    · intro q _ hn; by_cases hl : lo < q
      · have hr : ¬q ≤ hi := fun e => hn ⟨hl,e⟩
        simp [first,right,hr]
      · simp [first,left,hl]
  have e2 (h) : testSum (N/a) (fun q => second N lo hi (beta N Z U V) h q*hit (v q) h*F q) =
      ∑ q ∈ Q, (Real.log q*F q)*(beta N Z U V h*hit (v q) h) := by
    apply test_to_sample
    · intro q hq hl hr; simp only [second,left,upTo,hl,hr,ite_true,cap_eq (qs q hq).1 (qs q hq).2]; ring
    · intro q _ hn; by_cases hl : lo < q
      · have hr : ¬q ≤ hi := fun e => hn ⟨hl,e⟩
        simp [second,upTo,hr]
      · simp [second,left,hl]
  unfold rawI raw
  change (∑ h ∈ _, ∑ i ∈ range _, first N a lo hi h (i+1)*primeWeight (i+1)*hit (v (i+1)) h*F (i+1))
    - (∑ h ∈ _, ∑ i ∈ range _, second N lo hi (beta N Z U V) h (i+1)*primeWeight (i+1)*hit (v (i+1)) h*F (i+1)) = _
  simp_rw [c]
  rw [Finset.sum_congr rfl e1,Finset.sum_congr rfl (fun h _ => e2 h),Finset.sum_comm (s := domain N Z U),
      Finset.sum_comm (s := support N Z U V),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← Finset.mul_sum,← Finset.mul_sum,← mul_sub,beta_ungroup]
  rfl

lemma large_q (ζ D : ℝ) (hζ : ζ < 1) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      ∀ a q : ℕ, (a:ℝ) ≤ L^D → N ≤ 4*(a*q) → ⌊Real.exp (L^ζ)⌋₊ < q := by
  have gr := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have power := (tendsto_rpow_atTop (sub_pos.mpr hζ)).comp gr
  have logbd := (isLittleO_log_rpow_rpow_atTop D (by norm_num : (0:ℝ)<1/4)).bound zero_lt_one
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [power.eventually_ge_atTop 4,gr.eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually logbd,grows.eventually_gt_atTop 4,
    eventually_ge_atTop (1:ℕ)] with N h4 hl ha hbig hN
  let L := Real.log (N:ℝ)
  change 4 ≤ L^(1-ζ) at h4
  change 0 < L at hl
  change 4 < (N:ℝ)^(1/2:ℝ) at hbig
  have np : (0:ℝ)<N := by exact_mod_cast hN
  have logpow : L^(1-ζ)*L^ζ = L := by rw [← Real.rpow_add hl,sub_add_cancel,Real.rpow_one]
  have e : Real.exp (L^ζ) ≤ (N:ℝ)^(1/4:ℝ) := by
    rw [Real.rpow_def_of_pos np]
    apply Real.exp_le_exp.mpr
    change L^ζ ≤ L*(1/4)
    linarith [mul_le_mul_of_nonneg_right h4 (Real.rpow_pos_of_pos hl ζ).le]
  have ab : L^D ≤ (N:ℝ)^(1/4:ℝ) := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hl.le D),
      abs_of_nonneg (Real.rpow_nonneg np.le (1/4:ℝ)),one_mul] at ha
    exact ha
  dsimp only
  intro a q hsa hq; by_contra! hz
  have zb : (q:ℝ) ≤ (N:ℝ)^(1/4:ℝ) := (show (q:ℝ) ≤ ⌊Real.exp (L^ζ)⌋₊ by exact_mod_cast hz).trans
        ((Nat.floor_le (Real.exp_pos _).le).trans e)
  have abq : (a:ℝ)*q ≤ (N:ℝ)^(1/2:ℝ) := by
    apply (mul_le_mul (hsa.trans ab) zb (by positivity) (by positivity)).trans_eq
    rw [← Real.rpow_add np]; norm_num
  have eq : (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/2:ℝ) = N := by rw [← Real.rpow_add np]; norm_num
  have lim := (mul_le_mul_of_nonneg_left abq (by norm_num : (0:ℝ)≤4)).trans_lt
    (mul_lt_mul_of_pos_right hbig (Real.rpow_pos_of_pos np _))
  exact (not_lt_of_ge (by exact_mod_cast hq : (N:ℝ) ≤ 4*((a:ℝ)*q))) (lim.trans_eq eq)

open KcOmegaTargetModmV2.PrincipalMuPhi
/-- Type I with the actual prime central weight F and the integer cutoff
in the roughness test. All noncoprime d,m rows are handled separately. -/
theorem prime_F_typeI (ζ A D : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hA : 0 < A) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L^ζ)⌋₊
      ∀ fam : Finset ℕ, Even N → (∀ a ∈ fam, 0 < a ∧ a.Coprime N ∧ (a:ℝ) ≤ L^D) →
      |(∑ v ∈ Icc 1 N, primeCenterF N fam v * (roughInd Z v * rowValue N Z (Ucut N) (Vcut N) v)) -
       (∑ a ∈ fam, S0 (N*a) * ∑ q ∈ sample (N/a) (loCenter N a) (hiCenter N a), Real.log q)| ≤
        C*(N:ℝ)*L^(-A)*(∑ a ∈ fam, 1/(a:ℝ)) := by
  obtain ⟨C,hC,h⟩ := vaughan_prime_rows ζ A D hζ hζ1 hA hD
  refine ⟨C,hC,?_⟩
  filter_upwards [h,large_q ζ D hζ1,vaughan_cutoffs,eventually_ge_atTop (1:ℕ)] with N hs hq hu hN
  dsimp only
  intro fam he hf
  have f := hs fam he hf
  rw [transpose_center N hN fam (fun a hm => (hf a hm).1)]
  convert f using 4 with a
  rw [raw_sample ((hu.2.2.2.2 a (hf a ‹_›).1).1)]
  refine Finset.sum_congr rfl fun q hm => ?_
  have inc := (central_sample (hf a ‹_›).1 hN).mp hm
  have eq := exact_sieve (hf a ‹_›).2.1 inc.1 (hq a q (hf a ‹_›).2.2 inc.2.1) (by omega)
  rw [eq]; ring

end
end GoldbachPreparation.TypeICenter
