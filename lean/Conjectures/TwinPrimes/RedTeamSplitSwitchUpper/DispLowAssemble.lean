import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispSmall
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispScales
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.FinishShape
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.RI.NarrowStripReduction

open Filter Finset Dyadic2k.RI
open scoped Classical

namespace TwinSwitch.Disp

private theorem divisors_card_mono {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) :
    m.divisors.card ≤ n.divisors.card :=
  card_le_card (Nat.divisors_subset_of_dvd hn h)

private theorem norm_three_divisor_majorant (X D₁ D₂ D₃ B : ℕ)
    (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ) (f : ℕ → ℂ) (E : ℝ)
    (hX : 1 ≤ X) (hD : D₁*D₂*D₃ ≤ X) (hE : 0 ≤ E)
    (ha : ∀ n, ‖a n‖ ≤ (n.divisors.card : ℝ)^B)
    (hb : ∀ v w, ‖b v w‖ ≤ ((v*w).divisors.card : ℝ)^B)
    (hf : ∀ d ∈ Icc 1 X, ‖f d‖ ≤ E/(d.totient : ℝ)) :
    ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      a u * b v w * f (u*v*w)‖ ≤
      E * (2 * (1 + Real.log (X : ℝ))^(2^(2*B+2)+1 : ℕ)) := by
  let T := oddModuli D₁ ×ˢ (oddModuli D₂ ×ˢ oddModuli D₃)
  let prod (p : ℕ × ℕ × ℕ) := p.1*p.2.1*p.2.2
  have hmap (p : ℕ × ℕ × ℕ) (hp : p ∈ T) : prod p ∈ Icc 1 X := by
    obtain ⟨hu, hvw⟩ := mem_product.mp hp
    obtain ⟨hv, hw⟩ := mem_product.mp hvw
    have hu' := mem_Icc.mp (mem_filter.mp hu).1
    have hv' := mem_Icc.mp (mem_filter.mp hv).1
    have hw' := mem_Icc.mp (mem_filter.mp hw).1
    exact mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos hu'.1 hv'.1) hw'.1,
      (Nat.mul_le_mul (Nat.mul_le_mul hu'.2 hv'.2) hw'.2).trans hD⟩
  have hcard (d : ℕ) (hd : d ∈ Icc 1 X) :
      (T.filter (fun p => prod p = d)).card ≤ d.divisors.card^2 := by
    have hd0 := Nat.ne_of_gt (mem_Icc.mp hd).1
    rw [pow_two, ← card_product]
    apply card_le_card_of_injOn (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1))
    · intro p hp
      have h := (mem_filter.mp hp).2
      change (p.1,p.2.1) ∈ d.divisors ×ˢ d.divisors
      simp only [mem_product, Nat.mem_divisors]
      exact ⟨⟨⟨p.2.1*p.2.2, by rw [← h]; simp [prod, mul_assoc]⟩, hd0⟩,
        ⟨⟨p.1*p.2.2, by rw [← h]; simp [prod, mul_left_comm, mul_assoc]⟩, hd0⟩⟩
    · rintro ⟨u,v,w⟩ hp ⟨u',v',w'⟩ hp' h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have he : u*v*w = u*v*w' :=
        (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
      have hpos : 0 < u*v := by
        have hdp : 0 < u*v*w := (mem_Icc.mp (hmap (u,v,w) (mem_filter.mp hp).1)).1
        exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at hdp)
      have hw := Nat.eq_of_mul_eq_mul_left hpos he
      rw [hw]
  have hpt (p : ℕ × ℕ × ℕ) (hp : p ∈ T) :
      ‖a p.1 * b p.2.1 p.2.2 * f (prod p)‖ ≤
        E * ((prod p).divisors.card : ℝ)^(2*B)/(prod p).totient := by
    have hd := hmap p hp
    have hd0 := Nat.ne_of_gt (mem_Icc.mp hd).1
    have hu : p.1 ∣ prod p := ⟨p.2.1*p.2.2, by simp [prod, mul_assoc]⟩
    have hvw : p.2.1*p.2.2 ∣ prod p := ⟨p.1, by dsimp [prod]; ring⟩
    have ha' : ‖a p.1‖ ≤ ((prod p).divisors.card : ℝ)^B :=
      (ha _).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast divisors_card_mono hd0 hu) _)
    have hb' : ‖b p.2.1 p.2.2‖ ≤ ((prod p).divisors.card : ℝ)^B :=
      (hb _ _).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast divisors_card_mono hd0 hvw) _)
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ((prod p).divisors.card : ℝ)^B * ((prod p).divisors.card : ℝ)^B *
          (E/(prod p).totient) := by gcongr; exact hf _ hd
      _ = _ := by rw [two_mul, pow_add]; ring
  have hprod :
      (∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
        a u * b v w * f (u*v*w)) = ∑ p ∈ T, a p.1*b p.2.1 p.2.2*f (prod p) := by
    simp only [T, prod, sum_product]
  rw [hprod]
  calc
    _ ≤ ∑ p ∈ T, E * ((prod p).divisors.card : ℝ)^(2*B)/(prod p).totient :=
      (norm_sum_le _ _).trans (sum_le_sum hpt)
    _ = ∑ d ∈ Icc 1 X, ∑ _p ∈ T.filter (fun p => prod p = d),
        E*(d.divisors.card : ℝ)^(2*B)/d.totient := by
      rw [← sum_fiberwise_of_maps_to hmap]
      exact sum_congr rfl fun d _ => sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ ≤ ∑ d ∈ Icc 1 X, E*((d.divisors.card : ℝ)^(2*B+2)/d.totient) := by
      apply sum_le_sum
      intro d hd
      rw [sum_const, nsmul_eq_mul]
      calc
        _ ≤ ((d.divisors.card : ℝ)^2) * (E*(d.divisors.card : ℝ)^(2*B)/d.totient) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard d hd) (by positivity)
        _ = _ := by rw [pow_add]; ring
    _ = E * (∑ d ∈ Icc 1 X, (d.divisors.card : ℝ)^(2*B+2)/d.totient) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ExceptionalModuli.sum_divisors_pow_div_totient_le _ _ hX) hE

private lemma long_ge_sqrt {X N U : ℕ} (hX : 1 ≤ X)
    (hh : 6 ≤ (X : ℝ)^(1/100 : ℝ))
    (hN : (N : ℝ) ≤ 2*(X : ℝ)^(49/100 : ℝ)) (hprod : X ≤ 3*(N*U)) :
    (X : ℝ)^(1/2 : ℝ) ≤ U := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have h1 : (X : ℝ) ≤ 6*((X : ℝ)^(49/100 : ℝ))*(U : ℝ) := calc
    _ ≤ 3*((N : ℝ)*U) := by exact_mod_cast hprod
    _ = (3*(N : ℝ))*(U : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hN]) (by positivity)
  have h2 : 6*(X : ℝ)^(49/100 : ℝ)*(X : ℝ)^(1/2 : ℝ) ≤ X := calc
    _ ≤ (X : ℝ)^(1/100 : ℝ)*(X : ℝ)^(49/100 : ℝ)*(X : ℝ)^(1/2 : ℝ) := by gcongr
    _ = (X : ℝ)^(1 : ℝ) := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
    _ = _ := Real.rpow_one _
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 6*(X : ℝ)^(49/100 : ℝ))).mp (h2.trans h1)

set_option maxHeartbeats 1400000 in
theorem norm_lowRect_three (A B C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (N U V D₁ D₂ D₃ L : ℕ) (I : Finset ℕ),
        (N : ℝ) ≤ 2*(X : ℝ)^(49/100 : ℝ) →
        X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
        I ⊆ Ioc N (2*N) → D₁*D₂*D₃ ≤ X → (L : ℝ) ≤ (Real.log (X : ℝ))^C →
        ∀ (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ),
          (∀ n, ‖a n‖ ≤ (n.divisors.card : ℝ)^B) →
          (∀ v w, ‖b v w‖ ≤ ((v*w).divisors.card : ℝ)^B) →
          ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
            a u * b v w * lowRect I (Sieve.ordinary U V) (u*v*w) L‖ ≤
            K * (X : ℝ) / (Real.log (X : ℝ))^A := by
  let J : ℕ := 2^(2*B+2)+1
  let P : ℕ := A+J+2*C
  have hP : 0 < (P : ℝ) := by
    exact_mod_cast (show 0 < P by dsimp [P, J]; positivity)
  obtain ⟨K₀, U₀, hK₀, hU₀, hSW⟩ :=
    norm_lowRect_siegelWalfisz (P : ℝ) ((2*C+2 : ℕ) : ℝ) hP (by positivity)
  let K₁ : ℝ := K₀ * 2^P + 1
  have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
  refine ⟨8*K₁*2^J, by positivity, ?_⟩
  have hxcast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).comp hxcast).eventually
      (eventually_ge_atTop (6 : ℝ)),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hxcast).eventually
      (eventually_ge_atTop (U₀ : ℝ)),
    (Real.tendsto_log_atTop.comp hxcast).eventually (eventually_ge_atTop (4 : ℝ)),
    log_le_power (P : ℝ) (1/2) (by norm_num)] with X hX hpow hUbase hlogbase hlogP
  intro N U V D₁ D₂ D₃ L I hN hprodLo hprodHi hUV hUV' hI hD hL a b ha hb
  change 4 ≤ Real.log (X : ℝ) at hlogbase
  have hx0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hV2 : V ≤ 2*U := by omega
  have hsqrt := long_ge_sqrt hX hpow hN hprodLo
  have hUl : U₀ ≤ U := by exact_mod_cast hUbase.trans hsqrt
  have hVlo : (X : ℝ)^(1/2 : ℝ) ≤ V := hsqrt.trans (by exact_mod_cast hUV)
  have hlogUV : Real.log (X : ℝ) ≤ 2*Real.log (V : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hVlo
    rw [Real.log_rpow hx0] at h
    linarith only [h]
  have hlogV : 2 ≤ Real.log (V : ℝ) := by linarith only [hlogbase, hlogUV]
  have hlogX : 0 < Real.log (X : ℝ) := by linarith only [hlogbase]
  have hUsq : X ≤ U^2 := by
    have h : ((X : ℝ)^(1/2 : ℝ))^2 ≤ (U : ℝ)^2 := by gcongr
    rw [← Real.rpow_mul_natCast hx0.le] at h
    norm_num [Real.rpow_one] at h
    exact_mod_cast h
  have hDsize (d : ℕ) (hd : d ∈ Icc 1 X) : d < (U+1)^2 :=
    ((mem_Icc.mp hd).2.trans hUsq).trans_lt (by gcongr; omega)
  have hLsw : (L : ℝ) ≤ Real.log (V : ℝ) ^ ((2*C+2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    calc
      _ ≤ (Real.log (X : ℝ))^C := hL
      _ ≤ ((Real.log (V : ℝ))^2)^C := by
        gcongr
        nlinarith only [hlogUV, hlogV, mul_nonneg (sub_nonneg.mpr hlogV)
          (show 0 ≤ Real.log (V : ℝ) by linarith only [hlogV])]
      _ = (Real.log (V : ℝ))^(2*C) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by linarith only [hlogV]) (by omega)
  have hratio : K₀ * (V : ℝ) / (Real.log (V : ℝ))^(P : ℝ) + 1 ≤
      K₁ * (V : ℝ)/(Real.log (X : ℝ))^P := by
    have hden : 0 < (Real.log (V : ℝ))^P := by positivity
    have hXden : 0 < (Real.log (X : ℝ))^P := pow_pos hlogX _
    have hdp : (Real.log (X : ℝ))^P ≤ 2^P*(Real.log (V : ℝ))^P :=
      (pow_le_pow_left₀ hlogX.le hlogUV _).trans_eq (mul_pow _ _ _)
    have hA : K₀*(V : ℝ)/(Real.log (V : ℝ))^P ≤
        (K₀*2^P)*(V : ℝ)/(Real.log (X : ℝ))^P := by
      rw [div_le_div_iff₀ hden hXden]
      calc
        _ ≤ (K₀*(V : ℝ))*(2^P*(Real.log (V : ℝ))^P) :=
          mul_le_mul_of_nonneg_left hdp (by positivity)
        _ = _ := by ring
    have hB' : (1 : ℝ) ≤ (V : ℝ)/(Real.log (X : ℝ))^P := by
      rw [le_div_iff₀ hXden, one_mul]
      rw [Real.rpow_natCast] at hlogP
      exact hlogP.trans hVlo
    rw [Real.rpow_natCast]
    exact (add_le_add hA hB').trans_eq (by dsimp [K₁]; ring)
  let E : ℝ := (I.card : ℝ)*(L : ℝ)^2*(K₁*(V : ℝ)/(Real.log (X : ℝ))^P)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hpt (d : ℕ) (hd : d ∈ Icc 1 X) :
      ‖lowRect I (Sieve.ordinary U V) d L‖ ≤ E/(d.totient : ℝ) := by
    let : NeZero d := ⟨Nat.ne_of_gt (mem_Icc.mp hd).1⟩
    refine (hSW I U V d L hUl hUV hV2 (hDsize d hd) hLsw).trans ?_
    dsimp [E]
    gcongr
  have hIcard : I.card ≤ N := by
    have h := card_le_card hI
    rw [Nat.card_Ioc] at h
    omega
  have hIV : (I.card : ℝ)*V ≤ 4*(X : ℝ) := by
    have hNum : I.card*V ≤ 4*X := calc
      _ ≤ N*(2*U) := Nat.mul_le_mul hIcard hV2
      _ = 2*(N*U) := by ring
      _ ≤ 2*(2*X) := Nat.mul_le_mul_left _ hprodHi
      _ = _ := by ring
    exact_mod_cast hNum
  have hL2 : (L : ℝ)^2 ≤ (Real.log (X : ℝ))^(2*C) := by
    rw [Nat.mul_comm 2 C, pow_mul]
    gcongr
  have hJ : (1+Real.log (X : ℝ))^J ≤ 2^J*(Real.log (X : ℝ))^J :=
    (pow_le_pow_left₀ (by positivity) (by linarith only [hlogbase] :
      1+Real.log (X : ℝ) ≤ 2*Real.log (X : ℝ)) _).trans_eq (mul_pow _ _ _)
  refine (norm_three_divisor_majorant X D₁ D₂ D₃ B a b _ E hX hD hE ha hb hpt).trans ?_
  change E * (2*(1+Real.log (X : ℝ))^J) ≤ _
  calc
    _ = 2*K₁*((I.card : ℝ)*V)*(L : ℝ)^2*(1+Real.log (X : ℝ))^J /
        (Real.log (X : ℝ))^P := by dsimp [E]; ring
    _ ≤ 2*K₁*(4*(X : ℝ))*(Real.log (X : ℝ))^(2*C)*(2^J*(Real.log (X : ℝ))^J) /
        (Real.log (X : ℝ))^P := by gcongr
    _ = _ := by
      dsimp [P]
      rw [pow_add, pow_add]
      field_simp
      ring

theorem shape_cutoff_product {X : ℕ} {margin t q r s : ℝ}
    (hX : 1 ≤ X) (ht : t ≤ 49/100) (hmargin : 0 ≤ margin)
    (shape : Sieve.AnalyticShape margin t q r s) :
    ⌊(X : ℝ)^q⌋₊ * ⌊(X : ℝ)^r⌋₊ * ⌊(X : ℝ)^s⌋₊ ≤ X := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  have hrs : r+s ≤ 1/2-3*t/5 :=
    by linarith only [shape.third, shape.secondSpectral, shape.q_nonneg, hmargin]
  have hexp : q+r+s ≤ 1 := by linarith only [hrs, shape.short, ht, hmargin]
  have h : ((⌊(X : ℝ)^q⌋₊ : ℕ) : ℝ) * ((⌊(X : ℝ)^r⌋₊ : ℕ) : ℝ) *
      ((⌊(X : ℝ)^s⌋₊ : ℕ) : ℝ) ≤ X := calc
    _ ≤ (X : ℝ)^q * (X : ℝ)^r * (X : ℝ)^s := by
      gcongr <;> exact Nat.floor_le (by positivity)
    _ = (X : ℝ)^(q+r+s) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    _ ≤ (X : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hexp
    _ = _ := Real.rpow_one _
  exact_mod_cast h

theorem norm_lowRect_shape (A B C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (t q r s : ℝ) (N U V : ℕ) (I : Finset ℕ) (L : ℕ) {margin : ℝ},
        9/20 ≤ t → t ≤ 49/100 → Sieve.AnalyticShape margin t q r s → 0 ≤ margin →
        (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
        X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
        (∀ p ∈ I, p.Prime ∧ N < p ∧ p ≤ 2*N) → (L : ℝ) ≤ (Real.log (X : ℝ))^C →
        ∀ (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ),
          (∀ n, ‖a n‖ ≤ (n.divisors.card : ℝ)^B) →
          (∀ v w, ‖b v w‖ ≤ ((v*w).divisors.card : ℝ)^B) →
          ‖∑ u ∈ oddModuli ⌊(X : ℝ)^q⌋₊, ∑ v ∈ oddModuli ⌊(X : ℝ)^r⌋₊,
            ∑ w ∈ oddModuli ⌊(X : ℝ)^s⌋₊,
              a u * b v w * lowRect I (Sieve.ordinary U V) (u*v*w) L‖ ≤
            K * (X : ℝ) / (Real.log (X : ℝ))^A := by
  obtain ⟨K, hK, hbnd⟩ := norm_lowRect_three A B C
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hbnd] with X hX hbnd
  intro t q r s N U V I L margin _ htu hshape hmargin _ hN hNUlo hNUhi hUV hUV'
    hI hL a b ha hb
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hN' := hN.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx htu) (by norm_num : (0 : ℝ) ≤ 2))
  have hI' : I ⊆ Ioc N (2*N) := fun p hp => mem_Ioc.mpr (hI p hp).2
  exact hbnd N U V _ _ _ L I hN' hNUlo hNUhi hUV hUV' hI'
    (shape_cutoff_product hX htu hmargin hshape) hL a b ha hb

end TwinSwitch.Disp
