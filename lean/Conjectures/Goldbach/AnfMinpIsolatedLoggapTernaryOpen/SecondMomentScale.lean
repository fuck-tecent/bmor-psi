import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.ModFourScale
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.SameStepSecondMoment
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CrossStepSecondMoment

namespace Goldbach.IsolatedLoggap

open Finset Filter
open scoped BigOperators Topology

theorem log_sieveDensity_lower (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    -(2*∑ p ∈ P, 1/(p:ℝ)) ≤ Real.log (sieveDensity P) := by
  have hp2 (p : ℕ) (hp : p ∈ P) : (2:ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  have hlocal (p : ℕ) (hp : p ∈ P) : (1:ℝ)/2 ≤ 1-1/(p:ℝ) := by
    have hp0 : 0 < (p:ℝ) := by linarith [hp2 p hp]
    have hb : (1:ℝ)/(p:ℝ) ≤ 1/2 := (div_le_iff₀ hp0).mpr (by linarith [hp2 p hp])
    linarith
  rw [sieveDensity,Real.log_prod (s := P) (f := fun p : ℕ => 1-1/(p:ℝ))
    (fun p hp => (show 0 < 1-1/(p:ℝ) by linarith [hlocal p hp]).ne')]
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro p hp
  let v := 1/(p:ℝ)
  have hhalf : (1:ℝ)/2 ≤ 1-v := hlocal p hp
  have hx : 0 < 1-v := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hx
  have he : (1-v)⁻¹ - 1 = v/(1-v) := by field_simp [hx.ne']; ring
  have hv : v/(1-v) ≤ 2*v := (div_le_iff₀ hx).mpr (by
    nlinarith [mul_nonneg (show 0 ≤ v by dsimp [v]; positivity)
      (show 0 ≤ 1-2*v by linarith)])
  change -(2*v) ≤ Real.log (1-v)
  linarith



private theorem eventually_second_moment_reserve {K a M δ : ℝ}
    (hK : 0 < K) (ha : 0 < a) (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∀ᶠ U : ℕ in atTop, ∀ (P : Finset ℕ) (J : ℕ) (H A : ℝ),
      (∀ p ∈ P, p.Prime ∧ p ≤ U) → 1 ≤ H → (J:ℝ) ≤ K*H →
      H^2*Real.log (Real.log (U:ℝ))^2 ≤ 8*Real.log (U:ℝ) →
      0 ≤ A → A ≤ a*H^2 →
      H ≤ Real.log (U:ℝ) ∧
      (Real.exp (A*∑ p ∈ P, 1/(p:ℝ)) ≤ (U:ℝ)^(1/8:ℝ)) ∧
      (1/sieveDensity P^(2*J) ≤ (U:ℝ)^(1/8:ℝ)) ∧
      (max 2 (4*K))*Real.log (U:ℝ)*(U:ℝ)^(1/8:ℝ) ≤
        (δ*(U:ℝ)/(4*Real.log (U:ℝ)))*(H^2/H^M) := by
  let c := max 2 (4*K)
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hl : Tendsto (fun U : ℕ => Real.log (U:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb := Real.tendsto_log_atTop.comp hl
  filter_upwards [eventually_ge_atTop (2:ℕ), hl.eventually_ge_atTop (max 8 ((192*K)^2)),
    hb.eventually_ge_atTop (max 1 (128*a)), eventually_reciprocal_sum,
    eventually_log_rpow_bound (M+2) (7/8) (δ/(4*c)) (by norm_num) (by positivity)] with
    U hU hlu hbu hmert hreserve
  intro P J H A hP hH hJ hcap hA haH
  let u : ℝ := U
  let l := Real.log u
  let b := Real.log l
  let σ := sieveDensity P
  let S := ∑ p ∈ P, 1/(p:ℝ)
  have hu : 0 < u := Nat.cast_pos.mpr (by omega)
  have hl8 : 8 ≤ l := (le_max_left _ _).trans hlu
  have hl0 : 0 < l := by linarith
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hbu
  have hb0 : 0 < b := by linarith
  have hba : 128*a ≤ b := (le_max_right _ _).trans hbu
  have hσ : 0 < σ := (sieveDensity_pos_le_one P fun p hp => (hP p hp).1).1
  have hS : S ≤ 2*b := hmert P hP
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hHle : H ≤ l := by
    have hb2 : 1 ≤ b^2 := by nlinarith [sq_nonneg (b-1)]
    have hsq : H^2 ≤ 8*l := calc
      _ = H^2*1 := by ring
      _ ≤ H^2*b^2 := mul_le_mul_of_nonneg_left hb2 (sq_nonneg H)
      _ ≤ _ := hcap
    have hll := mul_nonneg (sub_nonneg.mpr hl8) hl0.le
    have hsq' : H^2 ≤ l^2 := by nlinarith only [hsq,hll]
    exact (sq_le_sq₀ (by linarith) hl0.le).mp hsq'
  have he : A*S ≤ l/8 := by
    have hmul : A*S ≤ (a*H^2)*(2*b) := mul_le_mul haH hS hS0 (by positivity)
    have hAS : A*S ≤ 2*a*H^2*b := by linarith only [hmul]
    apply hAS.trans
    apply (mul_le_mul_iff_of_pos_right hb0).mp
    calc
      _ = (2*a)*(H^2*b^2) := by ring
      _ ≤ (2*a)*(8*l) := mul_le_mul_of_nonneg_left hcap (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hba hl0.le]
  refine ⟨hHle,?_,?_,?_⟩
  · rw [Real.rpow_def_of_pos hu]
    exact Real.exp_le_exp.mpr (by linarith)
  · have hHb : H*b ≤ 3*Real.sqrt l := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      nlinarith only [hcap,Real.sq_sqrt hl0.le]
    have hsqrt : 192*K ≤ Real.sqrt l :=
      (Real.le_sqrt (by positivity) hl0.le).mpr ((le_max_right _ _).trans hlu)
    have hσlog : -Real.log σ ≤ 2*S := by linarith [log_sieveDensity_lower P fun p hp => (hP p hp).1]
    have hpower : -((2*J:ℕ):ℝ)*Real.log σ ≤ l/8 := by
      calc
        _ = ((2*J:ℕ):ℝ)*(-Real.log σ) := by ring
        _ ≤ ((2*J:ℕ):ℝ)*(2*S) := mul_le_mul_of_nonneg_left hσlog (by positivity)
        _ ≤ (2*K*H)*(4*b) := by
          apply mul_le_mul
          · push_cast; linarith
          · linarith
          · positivity
          · positivity
        _ = (8*K)*(H*b) := by ring
        _ ≤ (8*K)*(3*Real.sqrt l) := mul_le_mul_of_nonneg_left hHb (by positivity)
        _ ≤ _ := by nlinarith only [Real.sq_sqrt hl0.le,
          mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg l)]
    rw [show 1/σ^(2*J) = Real.exp (-((2*J:ℕ):ℝ)*Real.log σ) by
      rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hσ,one_div],
      Real.rpow_def_of_pos hu]
    exact Real.exp_le_exp.mpr (by linarith)
  · have hpw : 0 < H^M := Real.rpow_pos_of_pos (by linarith) _
    have hlpw : 0 < l^M := Real.rpow_pos_of_pos hl0 _
    have hHpow : H^M ≤ l^M := Real.rpow_le_rpow (by linarith) hHle hM
    have hmain : c*l*u^(1/8:ℝ) ≤ (δ/4)*u/l^(M+1) := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hl0 _)).mpr
      have hcprod : c*u^(1/8:ℝ)*l^(M+2) ≤ (δ/4)*u := by
        calc
          _ ≤ c*u^(1/8:ℝ)*(δ/(4*c)*u^(7/8:ℝ)) :=
            mul_le_mul_of_nonneg_left hreserve (by positivity)
          _ = _ := by
            have he : u^(1/8:ℝ)*u^(7/8:ℝ)=u := by rw [← Real.rpow_add hu]; norm_num
            calc
              _ = (c*(δ/(4*c)))*(u^(1/8:ℝ)*u^(7/8:ℝ)) := by ring
              _ = _ := by rw [he]; field_simp [hc.ne']
      have heq : l^(M+2)=l*l^(M+1) := by
        calc
          _ = l^(1+(M+1)) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add hl0,Real.rpow_one]
      rw [heq] at hcprod
      convert hcprod using 1; ring
    calc
      _ ≤ (δ/4)*u/l^(M+1) := hmain
      _ = (δ*u/(4*l))/l^M := by rw [Real.rpow_add hl0,Real.rpow_one]; ring
      _ ≤ (δ*u/(4*l))/H^M := div_le_div_of_nonneg_left (by positivity) hpw hHpow
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hpw.le
        nlinarith only [mul_nonneg (show 0 ≤ δ*u/(4*l) by positivity)
          (show 0 ≤ H^2-1 by nlinarith [sq_nonneg (H-1)])]

private theorem eventually_second_length_budget {K M : ℝ} (hK : 0 < K) (hM : 2 < M) :
    ∀ᶠ H : ℝ in atTop,
      let J := ⌊K*H⌋₊; let B := ⌊H^M⌋₊
      2 ≤ J ∧ 32*J^2 ≤ B ∧ H^M/2 ≤ (B:ℝ) ∧ (J:ℝ) ≤ K*H := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (2/K),
    (tendsto_rpow_atTop (show 0 < M-2 by linarith)).eventually_ge_atTop (64*K^2)]
    with H hH hKJ hlarge
  dsimp only
  let J := ⌊K*H⌋₊
  let B := ⌊H^M⌋₊
  have hH0 : 0 < H := by linarith
  have hHp : H^2 ≤ H^M := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hM.le
  have hB : H^M/2 ≤ (B:ℝ) := by
    nlinarith only [hHp,hH,sq_nonneg (H-2),Nat.lt_floor_add_one (H^M)]
  have hJ2 : 2 ≤ J := (Nat.le_floor_iff (by positivity)).mpr (by
    push_cast
    have h := (div_le_iff₀ hK).mp hKJ
    simpa only [mul_comm] using h)
  have hJ : (J:ℝ) ≤ K*H := Nat.floor_le (by positivity)
  have hp : (64:ℝ)*(J:ℝ)^2 ≤ H^M := by
    calc
      _ ≤ 64*(K*H)^2 := by gcongr
      _ = (64*K^2)*H^2 := by ring
      _ ≤ H^(M-2)*H^2 := mul_le_mul_of_nonneg_right hlarge (sq_nonneg H)
      _ = _ := by rw [← Real.rpow_two,← Real.rpow_add hH0]; ring_nf
  refine ⟨hJ2,?_,hB,hJ⟩
  exact_mod_cast (show (32:ℝ)*(J:ℝ)^2 ≤ B by linarith)

noncomputable def sameStepMoment (P₁ P₂ : Finset ℕ)
    [∀ p : P₁, NeZero (p:ℕ)] [∀ p : P₂, NeZero (p:ℕ)]
    (Y : ℕ) (Q : Finset ℕ) (l : ℤ) (J : ℕ) : ℝ :=
  mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
    ∑ z ∈ range Y ×ˢ (range Y ×ˢ Q), weight P₂ a₂ (retained P₁ a₁ z.2.2 (l+z.1) J) *
      weight P₂ a₂ (retained P₁ a₁ z.2.2 (l+z.2.1) J)))

noncomputable def crossStepMoment (P₁ P₂ : Finset ℕ)
    [∀ p : P₁, NeZero (p:ℕ)] [∀ p : P₂, NeZero (p:ℕ)]
    (N : Finset ℤ) (Q : Finset ℕ) (J : ℕ) : ℝ :=
  mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
    ∑ h ∈ (Icc 1 J) ×ˢ (Icc 1 J), ∑ z ∈ N ×ˢ (Q ×ˢ Q),
      anchoredWeight P₁ P₂ a₁ a₂ z.2.1 z.1 J h.1 *
        anchoredWeight P₁ P₂ a₁ a₂ z.2.2 z.1 J h.2))

private theorem normalize_same_budget {b t d c a θ y q : ℝ}
    (_ha : 0 ≤ a) (hθ : 0 ≤ θ) (hy : 0 ≤ y) (hq : 0 ≤ q)
    (hb : b ≤ c*θ) (ht : t ≤ (4*a+1)*y*θ) (hd : d ≤ y*θ) :
    b*(y*(y*q))+4*t*y*q+d*y*q ≤ (c+16*a+6)*θ*(y*(y*q)) := by
  have h1 := mul_le_mul_of_nonneg_right hb (show 0 ≤ y*(y*q) by positivity)
  have h2 := mul_le_mul_of_nonneg_right ht (show 0 ≤ 4*y*q by positivity)
  have h3 := mul_le_mul_of_nonneg_right hd (show 0 ≤ y*q by positivity)
  nlinarith only [h1,h2,h3,show 0 ≤ θ*y*y*q by positivity]

private theorem normalize_cross_budget {b d c a θ μ n q j : ℝ}
    (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hμ : 0 ≤ μ) (hn : 0 ≤ n) (hq : 0 ≤ q)
    (hb : b ≤ c*θ) (hd : d ≤ μ*q*θ) :
    j^2*(b*μ*(n*(q*q))+d*n*q) ≤ (c+16*a+6)*θ*(j^2*(μ*(n*(q*q)))) := by
  calc
    _ ≤ j^2*((c+16*a+6)*θ*(μ*(n*(q*q)))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg j)
      have h1 := mul_le_mul_of_nonneg_right hb (show 0 ≤ μ*n*q*q by positivity)
      have h2 := mul_le_mul_of_nonneg_right hd (show 0 ≤ n*q by positivity)
      nlinarith only [h1,h2, show 0 ≤ (16*a+5)*θ*μ*n*q*q by positivity]
    _ = _ := by ring

set_option maxHeartbeats 800000 in


theorem eventually_gabdullin_second_moments {ξ M K : ℝ}
    (hξ : 1 < ξ) (hM : 2 < M) (hK : 0 < K) :
    ∃ C H₀ : ℝ, 0 < C ∧ 2 ≤ H₀ ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (y H : ℝ) (P₁ P₂ : Finset ℕ) (N : Finset ℤ) (Y : ℕ) (l : ℤ) (i : ℕ)
        [∀ p : P₁, NeZero (p:ℕ)] [∀ p : P₂, NeZero (p:ℕ)],
        x ≤ y → y ≤ x^2 → H₀ ≤ H → H^2*Real.log (Real.log x)^2 ≤ Real.log x →
        (i = 1 ∨ i = 3) → (∀ p ∈ P₁, p.Prime) →
        (∀ p ∈ P₂, p.Prime ∧ ⌊H^M⌋₊ < p ∧ p ≤ ⌊(y/H)/ξ⌋₊) → ⌊y/H⌋₊ ≤ Y →
        let Q := primeClass 4 i ⌊(y/H)/ξ⌋₊ ⌊y/H⌋₊
        let J := ⌊K*H⌋₊
        let m₁ := (Y:ℝ)^2*Q.card
        let m₂ := (J:ℝ)^2 * (sieveDensity P₁/sieveDensity P₂) * N.card * (Q.card:ℝ)^2
        |sameStepMoment P₁ P₂ Y Q l J-m₁| ≤ C*(H^2/H^M)*m₁ ∧
        |crossStepMoment P₁ P₂ N Q J-m₂| ≤ C*(H^2/H^M)*m₂ := by
  classical
  let a := 16*K^2+K+1
  let δ := (1-1/ξ)/2
  let C := 16*K^2+144*a+10
  have ha : 0 < a := by dsimp [a]; positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < ξ)).mpr (by linarith))) (by norm_num)
  obtain ⟨Hc,hHc,h64⟩ := eventually_gabdullin_64 hξ hM ha
  obtain ⟨Hd,hHd⟩ := eventually_atTop.mp (eventually_second_length_budget hK hM)
  obtain ⟨U₀,hU₀⟩ := eventually_atTop.mp
    ((eventually_window_floors hξ).and ((eventually_modFour_normalization hδ).and
      ((eventually_second_moment_reserve hK ha (show 0 ≤ M by linarith) hδ).and
        (eventually_log_rpow_bound 1 (1/2) (1/K) (by norm_num) (by positivity)))))
  refine ⟨C,max Hc Hd, by dsimp [C]; positivity,hHc.trans (le_max_left _ _),?_⟩
  filter_upwards [h64,eventually_prime_endpoint_change,eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (show 0 < (1/2:ℝ) by norm_num)).eventually_ge_atTop (U₀:ℝ)]
    with x hcollision hx hxtwo hbound
  intro y H P₁ P₂ N Y l i _ _ hxy hy hH hcap hi hP₁ hP₂ hY
  dsimp only
  let U := ⌊y/H⌋₊
  let L := ⌊(y/H)/ξ⌋₊
  let B := ⌊H^M⌋₊
  let J := ⌊K*H⌋₊
  let Q := primeClass 4 i L U
  let θ := H^2/H^M
  let A := 16*(J:ℝ)^2
  let η := (32*a+1)*θ
  let σ := sieveDensity P₂
  let σ₁ := sieveDensity P₁
  let μ := σ₁/σ
  let c := max 2 (4*K)
  let v := (U:ℝ)^(1/8:ℝ)
  have hHc' : Hc ≤ H := (le_max_left _ _).trans hH
  have hH2 : 2 ≤ H := hHc.trans hHc'
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  obtain ⟨hJ2,hB,hBval,hJ⟩ := hHd H ((le_max_right _ _).trans hH)
  have hB0 : 0 < (B:ℝ) := by linarith [Real.rpow_pos_of_pos hH0 M]
  obtain ⟨hUlow,hUcap⟩ := hx y H hxy hy hH1 hcap
  have hU : U₀ ≤ U := by exact_mod_cast hbound.trans hUlow
  obtain ⟨hwindow,hnorm,hreserve,hJwindow⟩ := hU₀ U hU
  have hwlow : (U:ℝ) ≤ y/H := Nat.floor_le (by apply div_nonneg <;> linarith)
  have hwup : y/H ≤ (U:ℝ)+1 := (Nat.lt_floor_add_one _).le
  obtain ⟨hL,hLU,hDL,_,_,_,hwidth⟩ := hwindow (y/H) hwlow hwup
  have hP (p : ℕ) (hp : p ∈ P₂) : p.Prime ∧ p ≤ U :=
    ⟨(hP₂ p hp).1,(hP₂ p hp).2.2.trans hLU⟩
  have hA : A ≤ a*H^2 := by
    have hh : (J:ℝ)^2 ≤ (K*H)^2 := by gcongr
    dsimp [A,a]
    nlinarith only [hh, mul_nonneg (show 0 ≤ K+1 by linarith) (sq_nonneg H)]
  have havg (r s : ℤ) (hr : 0 < r.natAbs) (hrJ : r.natAbs ≤ J) :
      (∑ q ∈ Q, collisionError P₂ A ((q:ℤ)*r+s)) ≤ η*Q.card := by
    have hrA : (r.natAbs:ℝ) ≤ a*H^2 := by
      calc
        _ ≤ (J:ℝ) := by exact_mod_cast hrJ
        _ ≤ K*H := hJ
        _ ≤ K*H^2 := mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg (sub_nonneg.mpr hH1) hH0.le]) hK.le
        _ ≤ _ := by dsimp [a]; nlinarith [mul_nonneg (show 0 ≤ 16*K^2+1 by positivity) (sq_nonneg H)]
    have hh := hcollision y H A P₂ i r s hxy hy hHc' hcap hi hr hrA (by dsimp [A]; positivity) hA
      (fun p hp => ⟨(hP₂ p hp).1,(hP₂ p hp).2.1,(hP p hp).2⟩)
    exact hh.trans_eq (by dsimp [η,θ,Q,L,U]; ring)
  obtain ⟨hHlog,hexp,hpow,hsmall⟩ :=
    hreserve P₂ J H A hP hH1 hJ hUcap (by dsimp [A]; positivity) hA
  have hqLower := hnorm L i hL hLU hi hwidth
  have hlogU : 0 < Real.log (U:ℝ) := by linarith
  have hqθ : c*Real.log (U:ℝ)*v ≤ (Q.card:ℝ)*θ := hsmall.trans
    (mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right hwidth (by positivity)).trans hqLower) hθ)
  have hqle : (Q.card:ℝ) ≤ Y := by
    have hcard : Q.card ≤ U := (card_le_card (filter_subset _ _)).trans (by simp [Nat.card_Ioc])
    exact_mod_cast hcard.trans hY
  have hv : 1 ≤ v := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ U by omega)) (by norm_num)
  have hc : (2:ℝ) ≤ c := le_max_left _ _
  have hcl : 2 ≤ c*Real.log (U:ℝ) :=
    hc.trans (le_mul_of_one_le_right (by linarith) (hH1.trans hHlog))
  have hvY : v ≤ (Y:ℝ)*θ := by
    calc
      _ ≤ c*Real.log (U:ℝ)*v := le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ (Q.card:ℝ)*θ := hqθ
      _ ≤ _ := mul_le_mul_of_nonneg_right hqle hθ
  have hpq (q : ℕ) (hq : q ∈ Q) (p : ℕ) (hp : p ∈ P₂) : p < q :=
    (hP₂ p hp).2.2.trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1
  have hqprime (q : ℕ) (hq : q ∈ Q) : q.Prime := (mem_filter.mp hq).2.2
  have hjq (q : ℕ) (hq : q ∈ Q) : J < q := by
    have h := (mem_Ioc.mp (mem_filter.mp hq).1).1
    have hJlog : (J:ℝ) ≤ K*Real.log (U:ℝ) := hJ.trans
      (mul_le_mul_of_nonneg_left hHlog hK.le)
    have hJroot : (J:ℝ) ≤ Real.sqrt (U:ℝ) := by
      rw [Real.rpow_one,← Real.sqrt_eq_rpow] at hJwindow
      have hh : Real.log (U:ℝ) ≤ Real.sqrt (U:ℝ)/K := by
        simpa only [one_div,inv_mul_eq_div] using hJwindow
      exact hJlog.trans (by linarith only [(le_div_iff₀ hK).mp hh])
    have hJL : J ≤ L := by
      exact_mod_cast hJroot.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hDL))
    exact hJL.trans_lt h
  have hb0 : 8*(J:ℝ)^2/(B:ℝ) ≤ (16*K^2)*θ := by
    calc
      _ ≤ 8*(K*H)^2/(B:ℝ) := by gcongr
      _ ≤ 8*(K*H)^2/(H^M/2) := div_le_div_of_nonneg_left (by positivity)
        (by positivity) hBval
      _ = _ := by dsimp [θ]; ring
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hσ := sieveDensity_pos_le_one P₂ (fun p hp => (hP p hp).1)
  have hσ0 : 0 < σ := hσ.1
  have hσ₁ : 0 < σ₁ := (sieveDensity_pos_le_one P₁ hP₁).1
  have hμ : 0 ≤ μ := div_nonneg hσ₁.le hσ0.le
  let T := 2*(Y:ℝ)*A/(B:ℝ)+(Real.exp (A*∑ p ∈ P₂, 1/(p:ℝ))-1)
  have ht : T ≤ (4*a+1)*(Y:ℝ)*θ := by
    have hprincipal : 2*(Y:ℝ)*A/(B:ℝ) ≤ (4*a)*(Y:ℝ)*θ := by
      calc
        _ ≤ 2*(Y:ℝ)*(a*H^2)/(B:ℝ) := by gcongr
        _ ≤ 2*(Y:ℝ)*(a*H^2)/(H^M/2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hBval
        _ = _ := by dsimp [θ]; ring
    dsimp only [T]
    linarith only [hprincipal,hexp,hvY]
  have hoverlap : (1+1/σ^(2*J))*((2*J:ℕ):ℝ) ≤ (Y:ℝ)*θ := by
    calc
      _ ≤ (2*v)*((2*J:ℕ):ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = (4*(J:ℝ))*v := by push_cast; ring
      _ ≤ (4*K*Real.log (U:ℝ))*v := by
        have hj : (J:ℝ) ≤ K*Real.log (U:ℝ) := hJ.trans (mul_le_mul_of_nonneg_left hHlog hK.le)
        have h4 : 4*(J:ℝ) ≤ 4*K*Real.log (U:ℝ) := by linarith only [hj]
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
      _ ≤ c*Real.log (U:ℝ)*v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogU.le) (by positivity)
      _ ≤ _ := hqθ.trans (mul_le_mul_of_nonneg_right hqle hθ)
  have hdiag : (1/σ^(2*J)+1/σ)*σ₁ ≤ μ*(Q.card:ℝ)*θ := by
    have h : (1/σ^(2*J))*σ ≤ v := (mul_le_mul_of_nonneg_right hpow hσ0.le).trans
      (mul_le_of_le_one_right (by positivity : 0 ≤ v) hσ.2)
    have hd : (1/σ^(2*J)+1/σ)*σ ≤ 2*v := by
      rw [add_mul,one_div_mul_cancel hσ0.ne']
      linarith
    calc
      _ = μ*((1/σ^(2*J)+1/σ)*σ) := by
        conv_rhs => rw [mul_comm (1/σ^(2*J)+1/σ), ← mul_assoc]
        rw [show μ*σ=σ₁ by exact div_mul_cancel₀ _ hσ0.ne',mul_comm]
      _ ≤ μ*(2*v) := mul_le_mul_of_nonneg_left hd hμ
      _ ≤ μ*(c*Real.log (U:ℝ)*v) := by gcongr
      _ ≤ _ := (mul_le_mul_of_nonneg_left hqθ hμ).trans_eq (mul_assoc _ _ _).symm
  have hsame := same_step_second_moment P₁ P₂ (range Y) Q l J B Y hη hJ2 hB
    (fun u hu => (mem_range.mp hu).le) hqprime
    (fun q hq p hp => ⟨(hP p hp).1,(hP₂ p hp).2.1,hpq q hq p hp⟩)
    (fun p hp => ⟨(hP p hp).1,(hP₂ p hp).2.1⟩) havg
  have hcross := summed_cross_step_second_moment P₁ P₂ N Q J B hη hJ2
    (by nlinarith [sq_nonneg (J:ℝ)] : 16*J^2 ≤ B)
    (fun q hq => ⟨hqprime q hq,hjq q hq⟩) hP₁
    (fun p hp => ⟨(hP p hp).1,(hP₂ p hp).2.1⟩) hpq havg
  have hbase : 8*(J:ℝ)^2/(B:ℝ)+4*η ≤ (16*K^2+128*a+4)*θ := by
    dsimp [η]
    linarith only [hb0]
  dsimp only at hsame hcross
  simp only [card_range,card_product,Nat.cast_mul] at hsame hcross
  change |sameStepMoment P₁ P₂ Y Q l J - (Y:ℝ)^2*Q.card| ≤ C*θ*((Y:ℝ)^2*Q.card) ∧
    |crossStepMoment P₁ P₂ N Q J-(J:ℝ)^2*μ*N.card*(Q.card:ℝ)^2| ≤
      C*θ*((J:ℝ)^2*μ*N.card*(Q.card:ℝ)^2)
  constructor
  · rw [show (Y:ℝ)^2*Q.card = (Y:ℝ)*((Y:ℝ)*Q.card) by ring]
    refine hsame.trans ?_
    have hh := normalize_same_budget ha.le hθ (Nat.cast_nonneg Y) (Nat.cast_nonneg Q.card)
      hbase ht hoverlap
    rw [show (16*K^2+128*a+4)+16*a+6 = C by dsimp [C]; ring] at hh
    simpa only [Nat.cast_mul] using hh
  · rw [show (J:ℝ)^2*μ*N.card*(Q.card:ℝ)^2 = (J:ℝ)^2*(μ*(N.card:ℝ)*(Q.card:ℝ)*(Q.card:ℝ))
      by ring]
    have heq : (J:ℝ)^2*(μ*((N.card:ℝ)*((Q.card:ℝ)*Q.card))) =
        (J:ℝ)^2*(μ*(N.card:ℝ)*(Q.card:ℝ)*(Q.card:ℝ)) := by ring
    rw [← heq]
    refine hcross.trans ?_
    have hh := normalize_cross_budget (j := (J:ℝ)) ha.le hθ hμ (Nat.cast_nonneg N.card)
      (Nat.cast_nonneg Q.card) hbase hdiag
    rw [show (16*K^2+128*a+4)+16*a+6 = C by dsimp [C]; ring] at hh
    exact hh

end Goldbach.IsolatedLoggap
