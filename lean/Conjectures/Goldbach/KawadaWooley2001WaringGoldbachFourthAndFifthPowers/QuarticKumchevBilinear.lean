import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevEnvelope
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticTypeIIBudget
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.ShiftApprox

namespace KawadaWooley.QuarticKumchev
open Finset Filter QuarticWeight QuarticShift Bilinear
noncomputable section

/-- Transfer a Kumchev minor-arc center of height at least P^(1/3) to a
Dirichlet center at cutoff P², with the same lower bound on height. -/
theorem minor_approximant {P x : ℝ} {a q : ℕ} (hp : 1≤P) (hx : 0≤x) (hq : 0<q)
    (hc : a.Coprime q) (hQ : (q:ℝ)≤P^(47/21:ℝ)) (he : |(q:ℝ)*x-a|<1/P^(47/21:ℝ))
    (hhigh : P^(1/3:ℝ)≤height P x a q) :
    ∃ b r : ℕ,0<r ∧ b.Coprime r ∧ (r:ℝ)≤P^2 ∧ |(r:ℝ)*x-b|≤1/P^2 ∧
      P^(1/3:ℝ)≤height P x b r := by
  have hp0 := zero_lt_one.trans_le hp
  have h2 : P^2≤P^(47/21:ℝ) := by
    rw [←Real.rpow_natCast];apply Real.rpow_le_rpow_of_exponent_le hp;norm_num
  by_cases hq₂ : (q:ℝ)≤P^2
  · exact ⟨a,q,hq,hc,hq₂,he.le.trans (one_div_le_one_div_of_le (pow_pos hp0 _) h2),hhigh⟩
  obtain ⟨b,r,hr,hb,hr2,herr⟩ := approximant hx (one_le_pow₀ hp : 1≤P^2)
  refine ⟨b,r,hr,hb,hr2,herr,?_⟩
  by_contra! hh
  have hcut : (q:ℝ)*P^(1/3:ℝ)≤P^4 := by
    apply (mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg hp0.le _)).trans
    rw [←Real.rpow_add hp0,←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hp
    norm_num
  have he' : |(q:ℝ)*x-a|≤1/P^(1/3:ℝ) := he.le.trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp0 _)
    (Real.rpow_le_rpow_of_exponent_le hp (by norm_num)))
  have hlock := lock_shift (D := 1) hq hr hc hb (pow_pos hp0 4) (Real.rpow_pos_of_pos hp0 (1/3:ℝ))
    (by simpa only [Nat.cast_one,one_mul] using he') hcut (by simpa only [Nat.cast_one,one_mul,height,mul_comm (P^4)] using hh)
  have hident : r=q := by simpa using hlock.1
  exact hq₂ (hident ▸ hr2)

/-- All denominators of height at least P^(1/3) save P^(1/12) on the squared
rational correction, uniformly in the quartic weight w₄. -/
theorem minor_weight {P x : ℝ} {a q : ℕ} (hp : 0<P) (hq : 0<q)
    (hhigh : P^(1/3:ℝ)≤height P x a q) :
    typeIIRationalWeight P x a q ≤ 4^256*P^(-(1/12):ℝ) := by
  let D := 1+P^4*|x-(a:ℝ)/q|
  have hd : 1≤D := le_add_of_nonneg_right (by positivity)
  have hd0 := zero_lt_one.trans_le hd
  have hr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have ht := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp _) hhigh (by norm_num : (-(1/4):ℝ)≤0)
  rw [←Real.rpow_mul hp.le,show (1/3:ℝ)*(-(1/4)) = -(1/12) by norm_num] at ht
  change w4 q/D≤_
  calc
    _ ≤ ((4:ℝ)^256*(q:ℝ)^(-(1/4):ℝ))/D := div_le_div_of_nonneg_right (w4_bounds hq).2 hd0.le
    _ ≤ ((4:ℝ)^256*(q:ℝ)^(-(1/4):ℝ))*D^(-(1/4):ℝ) := by
      rw [div_eq_mul_inv,←Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)) (by positivity)
    _ = (4:ℝ)^256*(height P x a q)^(-(1/4):ℝ) := by
      change _= (4:ℝ)^256*((q:ℝ)*D)^(-(1/4):ℝ)
      rw [Real.mul_rpow hr.le hd0.le,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

/-- The unbalanced Type II blocks in Kumchev's Lemma 3.1 already satisfy
the required squared saving P^(23/12+ε) over the full minor-arc range. -/
theorem unbalanced_typeII_square_wide {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {M M' : ℕ} {P N x : ℝ} {q a : ℕ} (T : Finset ℕ)
      (lo hi : ℕ → ℕ) (A b : ℕ → ℂ),
      1024≤P → 0<M → M'≤2*M → (M:ℝ)≤P → 0<N → N≤M → 2*(M:ℝ)*N=P →
      P^(2/3:ℝ)≤4*(M:ℝ) → (M:ℝ)≤2*P^(11/12:ℝ) →
      0≤x → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*x-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P x a q →
      (∀ n ∈ T,N≤(n:ℝ) ∧ (n:ℝ)≤4*N) → (∀ n ∈ T,‖b n‖≤1) →
      (∑ m ∈ Ioc M M', ‖A m‖^2)≤M →
      ‖bilinear 4 x M M' T lo hi A b‖^2 ≤ C*P^(23/12+ε)*(1+Real.log (2*P))^2 := by
  obtain ⟨K,hK,hh⟩ := quartic_typeII_square_sharp hε
  refine ⟨K*(6+4^256),by positivity,?_⟩
  intro M M' P N x q a T lo hi A b hP hM hM' hMP hN hNM hscale hmlo hmhi hx hq hc hQ he hhigh hT hb hrow
  have hp : 1≤P := by linarith
  have hp0 := zero_lt_one.trans_le hp
  have hm : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  obtain ⟨a₀,r,hr,hc₀,hrP,he₀,hheight⟩ := minor_approximant hp hx hq hc hQ he hhigh
  have hW := minor_weight hp0 hr hheight
  let W := typeIIRationalWeight P x a₀ r
  let L := 1+Real.log (2*P)
  let D := P^(23/12:ℝ)
  have hW0 : 0≤W := div_nonneg (w4_nonneg _) (by positivity)
  have hD : 0<D := Real.rpow_pos_of_pos hp0 _
  have hL : 1≤L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hU : 0<(M:ℝ)^(1/8:ℝ) := Real.rpow_pos_of_pos hm _
  have hENV : 0≤typeIIEnvelope ε P M N r W := by unfold typeIIEnvelope;positivity
  have hs := hh T lo hi A b 1 hP hM hM' hMP hN hNM hscale hx hr hc₀ hrP he₀ zero_le_one hT hb
  have hs' : ‖bilinear 4 x M M' T lo hi A b‖^2 ≤ K*(M:ℝ)^2*typeIIEnvelope ε P M N r W := by
    apply hs.trans
    simp only [one_pow,mul_one]
    rw [pow_two,←mul_assoc K]
    gcongr
  have hmN : (M:ℝ)*N≤P := by linarith only [hscale,mul_pos hm hN]
  have hmN2 : (M:ℝ)^2*N^2≤P^2 := by
    rw [←mul_pow];exact pow_le_pow_left₀ (mul_pos hm hN).le hmN _
  have hd₁ : (M:ℝ)^2*N≤2*D := by
    calc _=(M:ℝ)*((M:ℝ)*N) := by ring
         _ ≤ (2*P^(11/12:ℝ))*P := mul_le_mul hmhi hmN (mul_pos hm hN).le (by positivity)
         _ = 2*D := by dsimp [D];rw [show (23/12:ℝ)=11/12+1 by norm_num,Real.rpow_add hp0,Real.rpow_one];ring
  have hden : P^(1/12:ℝ)≤4*(M:ℝ)^(1/8:ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hp0.le _) hmlo (by norm_num : (0:ℝ)≤1/8)
    rw [←Real.rpow_mul hp0.le,show (2/3:ℝ)*(1/8)=1/12 by norm_num,Real.mul_rpow (by norm_num : (0:ℝ)≤4) hm.le] at h
    apply h.trans (mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hm.le _))
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) (by norm_num : (1/8:ℝ)≤1)
  have hpow : P^2=D*P^(1/12:ℝ) := by dsimp [D];rw [←Real.rpow_add hp0];norm_num
  have hd₂ : (M:ℝ)^2*(N^2/(M:ℝ)^(1/8:ℝ))≤4*D := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hU).mpr
    convert hmN2.trans (hpow.le.trans (mul_le_mul_of_nonneg_left hden hD.le)) using 1 <;> ring
  have hrε : (r:ℝ)^(ε/4)≤P^ε := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hrP (by linarith : 0≤ε/4)).trans
    rw [←Real.rpow_natCast_mul hp0.le]
    apply Real.rpow_le_rpow_of_exponent_le hp
    push_cast;linarith
  have hR : (M:ℝ)^2*N^2*W≤4^256*D := by
    calc _ ≤ P^2*(4^256*P^(-(1/12):ℝ)) := mul_le_mul hmN2 hW hW0 (sq_nonneg _)
         _ = _ := by rw [hpow,Real.rpow_neg hp0.le];field_simp
  have hM₁ : (M:ℝ)^2*(N+N^2/(M:ℝ)^(1/8:ℝ))≤6*D := by linarith only [hd₁,hd₂]
  have hM₂ := mul_le_mul hR hrε (Real.rpow_nonneg (Nat.cast_nonneg r) _) (by positivity)
  have hL' : 1≤L^2 := one_le_pow₀ hL
  have hab : 6*D*P^ε≤(6*D)*P^ε*L^2 := le_mul_of_one_le_right (by positivity) hL'
  apply hs'.trans
  rw [Real.rpow_add hp0]
  change K*(M:ℝ)^2*(P^ε*(N+N^2/(M:ℝ)^(1/8:ℝ))+N^2*(r:ℝ)^(ε/4)*L^2*W) ≤ K*(6+4^256)*(D*P^ε)*L^2
  have h₁ := mul_le_mul_of_nonneg_right hM₁ (Real.rpow_nonneg hp0.le ε)
  have h₂ := mul_le_mul_of_nonneg_right hM₂ (sq_nonneg L)
  have h₃ := add_le_add (h₁.trans hab) h₂
  convert mul_le_mul_of_nonneg_left h₃ hK.le using 1 <;> ring

theorem unbalanced_typeII_square_scaled {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {M M' : ℕ} {P N x : ℝ} {q a : ℕ} (T : Finset ℕ)
      (lo hi : ℕ → ℕ) (A b : ℕ → ℂ),
      1024≤P → 0<M → M'≤2*M → (M:ℝ)≤P → 0<N → N≤M → 2*(M:ℝ)*N=P →
      P^(2/3:ℝ)≤2*(M:ℝ) → (M:ℝ)≤2*P^(11/12:ℝ) →
      0≤x → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*x-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P x a q →
      (∀ n ∈ T,N≤(n:ℝ) ∧ (n:ℝ)≤4*N) → (∀ n ∈ T,‖b n‖≤1) →
      (∑ m ∈ Ioc M M', ‖A m‖^2)≤M →
      ‖bilinear 4 x M M' T lo hi A b‖^2 ≤ C*P^(23/12+ε)*(1+Real.log (2*P))^2 := by
  obtain ⟨C,hC,h⟩ := unbalanced_typeII_square_wide hε
  refine ⟨C,hC,?_⟩
  intro M M' P N x q a T lo hi A b hp hm hM hMP hN hNM hsc hlow
  exact h T lo hi A b hp hm hM hMP hN hNM hsc (by linarith only [hlow,Nat.cast_nonneg (α:=ℝ) M])

theorem unbalanced_typeII_square {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {M M' : ℕ} {P N x : ℝ} {q a : ℕ} (T : Finset ℕ)
      (lo hi : ℕ → ℕ) (A b : ℕ → ℂ),
      1024≤P → 0<M → M'≤2*M → (M:ℝ)≤P → 0<N → N≤M → 2*(M:ℝ)*N=P →
      P^(2/3:ℝ)≤(M:ℝ) → (M:ℝ)≤P^(11/12:ℝ) →
      0≤x → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*x-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P x a q →
      (∀ n ∈ T,N≤(n:ℝ) ∧ (n:ℝ)≤4*N) → (∀ n ∈ T,‖b n‖≤1) →
      (∑ m ∈ Ioc M M', ‖A m‖^2)≤M →
      ‖bilinear 4 x M M' T lo hi A b‖^2 ≤ C*P^(23/12+ε)*(1+Real.log (2*P))^2 := by
  obtain ⟨C,hC,h⟩ := unbalanced_typeII_square_scaled hε
  refine ⟨C,hC,?_⟩
  intro M M' P N x q a T lo hi A b hp hm hm' hMP hN hNM hscale h₁ h₂
  exact h T lo hi A b hp hm hm' hMP hN hNM hscale (by linarith only [h₁,Nat.cast_nonneg (α := ℝ) M])
    (by linarith only [h₂,Real.rpow_nonneg (by linarith only [hp] : 0≤P) (11/12:ℝ)])

end
end KawadaWooley.QuarticKumchev
