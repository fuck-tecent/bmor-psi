import Conjectures.TwinPrimes.RefinedChenCount1715218.LirawPack071
import Conjectures.TwinPrimes.RefinedChenCount1715218.LirawPack068

section PartRawMass

open Finset Real TwinSwitch.RChenETwo
open scoped Classical

namespace Chen1715.Li

noncomputable section

set_option maxHeartbeats 1000000 in
theorem norm_kernel_le {e : ℕ} {N : ℝ} (he : 1 ≤ e) (heN : (e:ℝ) ≤ N) (hn : 1 ≤ N)
    (u v : ℕ) (w : ℤ) : ‖kernel e N u v w‖ ≤ 42*N^2/e := by
  let I := Icc 1 ⌈5*N⌉₊
  let J (i : ℕ) := I.filter fun j => i % e = j % e
  have heR : (0:ℝ) < e := Nat.cast_pos.mpr he
  have hI : (I.card:ℝ) ≤ 6*N := by
    simp only [I,Nat.card_Icc,Nat.add_sub_cancel]
    linarith only [Nat.ceil_lt_add_one (by linarith : 0 ≤ 5*N),hn]
  have hJe (i : ℕ) : (J i).card ≤ ⌈5*N⌉₊/e+1 := by
    rw [← card_range (⌈5*N⌉₊/e+1)]
    refine card_le_card_of_injOn (fun j => j/e) ?_ ?_
    · intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hj).1).2))
    · intro j hj k hk h
      have hm := ((mem_filter.mp hj).2).symm.trans ((mem_filter.mp hk).2)
      have hj' := Nat.mod_add_div j e
      have hk' := Nat.mod_add_div k e
      change j/e = k/e at h
      rw [hm,h] at hj'
      exact hj'.symm.trans hk'
  have hJ (i : ℕ) : ((J i).card:ℝ) ≤ 7*N/e := by
    have hd : ((⌈5*N⌉₊/e:ℕ):ℝ) ≤ ((⌈5*N⌉₊:ℕ):ℝ)/e :=
      (le_div_iff₀ heR).mpr (by exact_mod_cast Nat.div_mul_le_self ⌈5*N⌉₊ e)
    have hcard : ((J i).card:ℝ) ≤ ((⌈5*N⌉₊/e:ℕ):ℝ)+1 := by exact_mod_cast hJe i
    rw [le_div_iff₀ heR]
    have h := (le_div_iff₀ heR).mp hd
    nlinarith only [mul_le_mul_of_nonneg_right hcard heR.le,h,
      Nat.ceil_lt_add_one (by linarith : 0 ≤ 5*N),heN,hn]
  have hterm (i j : ℕ) :
      ‖if (lift e i j v*u).Coprime (i*v) then
        (spectralWeight N i:ℂ)*(spectralWeight N j:ℂ) *
          phaseInv (lift e i j v*u) (i*v) w else 0‖ ≤ 1 := by
    split
    · rw [norm_mul,norm_mul,phaseInv,SwitchSqrt.norm_eC,mul_one,Complex.norm_real,
        Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (spectralWeight_bounds N i).1,
        abs_of_nonneg (spectralWeight_bounds N j).1]
      exact (mul_le_of_le_one_right (spectralWeight_bounds N i).1
        (spectralWeight_bounds N j).2).trans (spectralWeight_bounds N i).2
    · norm_num
  unfold kernel kernelWith
  split
  · have hnJ (i : ℕ) :
        ‖∑ j ∈ J i, if (lift e i j v*u).Coprime (i*v) then
          (spectralWeight N i:ℂ)*(spectralWeight N j:ℂ) *
            phaseInv (lift e i j v*u) (i*v) w else 0‖ ≤ 7*N/e := by
      refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => hterm i j)).trans ?_)
      simpa only [sum_const,nsmul_eq_mul,mul_one] using hJ i
    calc
      _ = ‖∑ i ∈ I, ∑ j ∈ J i, if (lift e i j v*u).Coprime (i*v) then
        (spectralWeight N i:ℂ)*(spectralWeight N j:ℂ) *
          phaseInv (lift e i j v*u) (i*v) w else 0‖ := by
        congr 1
        apply sum_congr rfl
        intro i _
        dsimp only [J]
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        split_ifs <;> simp_all
      _ ≤ ∑ _i ∈ I, 7*N/e := (norm_sum_le _ _).trans (sum_le_sum fun i _ => hnJ i)
      _ = (I.card : ℝ)*(7*N/e) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (6*N)*(7*N/e) := mul_le_mul_of_nonneg_right hI (by positivity)
      _ = 42*N^2/e := by ring
  · rw [norm_zero]
    positivity

theorem reference_scales {T R S H F : ℕ} (hT : 4 ≤ T) (hR : 1 ≤ R) (hS : 1 ≤ S)
    (hH : 1 ≤ H) (hF : 1 ≤ F) (hTRS : T = R*S) (hsmall : 256*H*F ≤ T^2) :
    MassScales (16*(T:ℝ)^2) T R S H F := by
  have hT' : (4:ℝ) ≤ T := by exact_mod_cast hT
  have hT₀ : (0:ℝ) < T := by linarith
  refine ⟨by omega,hR,hS,hH,hF,hTRS,?_,le_rfl,?_,hsmall⟩
  · have h16 : (16:ℝ)^(1/4:ℝ) = 2 := by
      rw [show (16:ℝ) = (2:ℝ)^4 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc
      _ ≤ (16*(T:ℝ)^2)^(1/4:ℝ) :=
        rpow_le_rpow_of_exponent_le (by nlinarith only [hT']) (by norm_num)
      _ = 2*(T:ℝ)^(1/2:ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),h16, ← Real.rpow_natCast, ← Real.rpow_mul hT₀.le]
        norm_num
      _ ≤ 2*(T:ℝ) := by
        have h := rpow_le_rpow_of_exponent_le (show 1 ≤ (T:ℝ) by linarith) (show (1/2:ℝ) ≤ 1 by norm_num)
        simp only [rpow_one] at h
        gcongr
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hT' hT₀.le
        nlinarith only [hh]
  · have hS₁ : (1:ℝ) ≤ S := by exact_mod_cast hS
    rw [hTRS,Nat.cast_mul,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left hS₁ (show 0 ≤ 8*(R:ℝ)^2*S by positivity)]

private theorem massControl_mono {T R S H F : ℕ} {a b : ℝ}
    (hc : MassControl T R S H F a) (h : a ≤ b) : MassControl T R S H F b := by
  refine ⟨fun U hU => (hc.tiles U hU).trans h, ?_, ?_⟩
  · intro U hU
    exact (hc.diag U hU).trans (mul_le_mul_of_nonneg_right h (by unfold diagVolume; positivity))
  · intro U hU f B hB hf J hJ
    exact (hc.off U hU f B hB hf J hJ).trans (by unfold squareVolume; gcongr)

def massBudgetE (e : ℕ) (N : ℝ) (T R S H F : ℕ) : ℝ :=
  diagVolume T R S H F * N^2/e + (e:ℝ)^3 * sqrt (massCost N R S * squareVolume T R S H F)

theorem mass_diE (ε C : ℝ) (hε : 0 < ε) (hC : 1 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (x y N : ℝ) (e : ℕ), 1 ≤ x → 1 ≤ N → 1 ≤ e → (e:ℝ) ≤ N →
      SpectralAt e x N C → ∀ (T R S H F : ℕ), MassScales y T R S H F →
        y ≤ x → x^(1/10^8:ℝ) ≤ (T:ℝ)^2/2 →
      ∀ (U : Finset MassPoint), (∀ p ∈ U, p.InBox T R S H F) →
      ∀ (v : MassPoint → ℂ) (B : ℝ), 0 ≤ B → (∀ p ∈ U, ‖v p‖ ≤ B) →
      ‖∑ p ∈ U, v p * kernel e N p.ρ p.σ p.w‖ ≤
        A*B*x^(ε+1/10^12:ℝ)*massBudgetE e N T R S H F := by
  obtain ⟨A,hA,hc⟩ := exists_mass_control (ε/2) (by positivity)
  let K : ℝ := 42*A+A*sqrt (81920*C*A)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro x y N e hx hn he heN hspec T R S H F m hy hlo U hU v B hB hv
  have hyy : 0 ≤ y := (by positivity : (0:ℝ) ≤ 16*(T:ℝ)^2).trans m.upper
  have hP : 1 ≤ x^(ε/2) := Real.one_le_rpow hx (by positivity)
  have hE : 1 ≤ x^(1/10^12:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hX : 0 < x := zero_lt_one.trans_le hx
  have hA' : 0 ≤ A := zero_le_one.trans hA
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let P := x^(ε/2)
  let Y := x^(1/10^12:ℝ)
  let V := A*P
  let D := diagVolume T R S H F * N^2/e
  let Z := sqrt (massCost N R S * squareVolume T R S H F)
  have hV : 0 ≤ V := by dsimp [V,P]; positivity
  have hnr : 0 < (e:ℝ) := Nat.cast_pos.mpr he
  have hD : 0 ≤ D := by dsimp [D,diagVolume]; positivity
  have hZ : 0 ≤ Z := sqrt_nonneg _
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hp : 1 ≤ P := hP
  have hy₁ : 1 ≤ Y := hE
  have c : MassControl T R S H F V := massControl_mono (hc y T R S H F m)
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hyy hy (by positivity)) hA')
  have hd : ‖∑ p ∈ U.filter (fun p => p.w = 0), v p*kernel e N p.ρ p.σ p.w‖ ≤
      42*V*B*D := by
    let W := U.filter (fun p => p.w = 0)
    calc
      _ ≤ ∑ _p ∈ W, B*(42*N^2/e) := by
        refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro p hp
        rw [norm_mul]
        exact mul_le_mul (hv p (mem_filter.mp hp).1) (norm_kernel_le he heN hn _ _ _)
          (norm_nonneg _) hB
      _ = (W.card:ℝ)*(B*(42*N^2/e)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (V*diagVolume T R S H F)*(B*(42*N^2/e)) :=
        mul_le_mul_of_nonneg_right (c.diag U hU) (by positivity)
      _ = _ := by dsimp [D]; ring
  have ho := mass_di_nonzeroE hn hC hspec m hy hlo hV c U hU v hB hv
  have hp' : P ≤ P^2*Y := by
    have hP₂ : P ≤ P^2 := by nlinarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ P by linarith)]
    exact hP₂.trans (le_mul_of_one_le_right (sq_nonneg _) hy₁)
  have hsqrt (r : ℝ) (hr : 1 ≤ r) : sqrt r ≤ r :=
    (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ r by linarith)]⟩)
  have hsqrtP := hsqrt P hp
  have hsqrtY := hsqrt Y hy₁
  have he3 : sqrt ((e:ℝ)^6) = (e:ℝ)^3 := by
    rw [show (e:ℝ)^6 = ((e:ℝ)^3)^2 by ring,Real.sqrt_sq (by positivity)]
  have hrewrite : sqrt (81920*C*V*(Y*(e:ℝ)^6)) =
      sqrt (81920*C*A)*sqrt P*sqrt Y*(e:ℝ)^3 := by
    rw [show 81920*C*V*(Y*(e:ℝ)^6) = ((81920*C*A)*P)*(Y*(e:ℝ)^6) by dsimp [V]; ring]
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity : 0 ≤ 81920*C*A),
      Real.sqrt_mul hY,he3]
    ring
  change ‖∑ p ∈ U.filter (fun p => ¬ p.w = 0), v p*kernel e N p.ρ p.σ p.w‖ ≤
    V*(sqrt (81920*C*V*(Y*(e:ℝ)^6))*B*Z) at ho
  rw [hrewrite] at ho
  have hdiag : 42*V*B*D ≤ (42*A)*B*(P^2*Y)*D := by
    dsimp only [V]
    calc
      _ = 42*A*B*D*P := by ring
      _ ≤ 42*A*B*D*(P^2*Y) := mul_le_mul_of_nonneg_left hp' (by positivity)
      _ = _ := by ring
  have hoff : V*(sqrt (81920*C*A)*sqrt P*sqrt Y*(e:ℝ)^3*B*Z) ≤
    (A*sqrt (81920*C*A))*B*(P^2*Y)*((e:ℝ)^3*Z) := by
    dsimp only [V]
    calc
      _ ≤ A*P*(sqrt (81920*C*A)*P*Y*(e:ℝ)^3*B*Z) := by gcongr
      _ = _ := by ring
  have hcoef₁ : 42*A ≤ K := by dsimp [K]; exact le_add_of_nonneg_right (by positivity)
  have hcoef₂ : A*sqrt (81920*C*A) ≤ K := by dsimp [K]; exact le_add_of_nonneg_left (by positivity)
  rw [← sum_filter_add_sum_filter_not U (fun p => p.w = 0)]
  refine ((norm_add_le _ _).trans (add_le_add (hd.trans hdiag) (ho.trans hoff))).trans ?_
  have hpow : P^2*Y = x^(ε+1/10^12:ℝ) := by
    dsimp [P,Y]
    rw [← Real.rpow_mul_natCast hX.le,← Real.rpow_add hX]
    congr 1
    norm_num
  rw [← hpow]
  rw [massBudgetE]
  change _ ≤ K*B*(P^2*Y)*(D+(e:ℝ)^3*Z)
  rw [mul_add]
  exact add_le_add (by gcongr) (by gcongr)

end
end Chen1715.Li

end PartRawMass

section PartRawBudget

open Real TwinSwitch.RChenETwo

namespace Chen1715.Li

theorem massBudgetE_le {x Y Z : ℝ} {e M N Q R S H F : ℕ}
    (m : RangesE x Y Z e M N Q R S H) (hF : F*(Q*e) ≤ 3*N) :
    (S:ℝ) * massBudgetE e N (R*S) R S H F ≤
      10*Y*((R*S:ℕ):ℝ)^4*(N:ℝ)^2/(Z*e) := by
  let T : ℝ := ↑(R*S:ℕ)
  have hTe : T = (R:ℝ)*S := by simp [T]
  have hm : 0 < (M:ℝ) := by exact_mod_cast m.hm
  have hn : 0 < (N:ℝ) := by exact_mod_cast m.hn.pos
  have hq : 0 < (Q:ℝ) := by exact_mod_cast m.hq
  have hr : 0 < (R:ℝ) := by exact_mod_cast m.hr
  have hs : 0 < (S:ℝ) := by exact_mod_cast m.hs
  have ht : 0 < T := by rw [hTe]; positivity
  have he : 0 < (e:ℝ) := by exact_mod_cast m.he
  have hY : 0 < Y := zero_lt_one.trans_le m.hy
  have hZ : 0 < Z := hY.trans_le m.hyz
  have hf : (F:ℝ) ≤ 3*N/(Q*e) := (le_div_iff₀ (mul_pos hq he)).mpr (by exact_mod_cast hF)
  have hH : (H:ℝ) ≤ Y*Q*T^2/M := m.hh
  have hQN : (Q:ℝ)*e ≤ N := by exact_mod_cast m.hqn
  have hQSY : (Q:ℝ)*S*Y ≤ M := by
    apply (mul_le_mul_iff_of_pos_right he).mp
    calc
      _ = ((Q:ℝ)*e)*S*Y := by ring
      _ ≤ (N:ℝ)*S*Z := by gcongr; exact m.hyz
      _ ≤ _ := m.hnsz
  have hratio : 1+(H:ℝ)/(T*R) ≤ 2 := by
    have h : (H:ℝ)/(T*R) ≤ 1 := calc
      _ ≤ (Y*Q*T^2/M)/(T*R) := by gcongr
      _ = Q*S*Y/M := by rw [hTe]; field_simp
      _ ≤ 1 := (div_le_one hm).mpr hQSY
    linarith only [h]
  let C := massCost N R S
  have hC : 0 ≤ C := by unfold C massCost; positivity
  have hbudget : (Q:ℝ)*S*Z^2*(e:ℝ)^7*C ≤ 2*(M:ℝ)^2*(N:ℝ)^3 := by
    dsimp only [C,massCost]
    calc
      _ = (N:ℝ)^2*((Q:ℝ)*(R:ℝ)^8*(S:ℝ)^7*Z^2*(e:ℝ)^7) +
          (N:ℝ)^3*((Q:ℝ)*(R:ℝ)^5*(S:ℝ)^4*Real.sqrt S*Z^2*(e:ℝ)^7) := by ring
      _ ≤ (N:ℝ)^2*((M:ℝ)^2*N)+(N:ℝ)^3*(M:ℝ)^2 :=
        (add_le_add) (mul_le_mul_of_nonneg_left m.h8 (by positivity))
          (mul_le_mul_of_nonneg_left m.h5 (by positivity))
      _ = _ := by ring
  have hdiag : (S:ℝ)*(diagVolume (R*S) R S H F*(N:ℝ)^2/e) ≤ 3*Y*T^4*(N:ℝ)^2/(Z*e) := by
    change (S:ℝ)*((F:ℝ)*S*H*T*R*(N:ℝ)^2/e) ≤ _
    calc
      _ ≤ (S:ℝ)*((3*N/(Q*e))*S*(Y*Q*T^2/M)*T*R*(N:ℝ)^2/e) := by gcongr
      _ = (3*Y*T^4*(N:ℝ)^2/(Z*e))*((N:ℝ)*S*Z/((M:ℝ)*e)) := by
        rw [hTe]
        field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (mul_pos hm he)).mpr m.hnsz)
  have hspec : (S:ℝ)*((e:ℝ)^3*sqrt (C*squareVolume (R*S) R S H F)) ≤
      4*Y*T^4*(N:ℝ)^2/(Z*e) := by
    apply le_of_sq_le_sq _ (by positivity)
    dsimp only [squareVolume]
    change ((S:ℝ)*((e:ℝ)^3*sqrt (C*((F:ℝ)*S*(H:ℝ)^2*T^2*(R:ℝ)^2*(1+H/(T*R))))))^2 ≤ _
    rw [mul_pow (S:ℝ) _, mul_pow ((e:ℝ)^3) _, Real.sq_sqrt (by positivity), ← mul_assoc]
    calc
      _ ≤ (S:ℝ)^2*((e:ℝ)^3)^2 *
          (C*((3*N/(Q*e))*S*(Y*Q*T^2/M)^2*T^2*(R:ℝ)^2*2)) := by gcongr
      _ = ((Q:ℝ)*S*Z^2*(e:ℝ)^7*C) *
          (6*Y^2*T^8*(N:ℝ)/((M:ℝ)^2*Z^2*(e:ℝ)^2)) := by
        rw [hTe]
        field_simp
        ring
      _ ≤ (2*(M:ℝ)^2*(N:ℝ)^3) *
          (6*Y^2*T^8*(N:ℝ)/((M:ℝ)^2*Z^2*(e:ℝ)^2)) :=
        mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = 12*(Y*T^4*(N:ℝ)^2/(Z*e))^2 := by field_simp; ring
      _ ≤ 16*(Y*T^4*(N:ℝ)^2/(Z*e))^2 := by gcongr; norm_num
      _ = _ := by ring
  unfold massBudgetE
  rw [mul_add]
  refine (add_le_add hdiag hspec).trans ?_
  change 3*Y*T^4*(N:ℝ)^2/(Z*e) + 4*Y*T^4*(N:ℝ)^2/(Z*e) ≤ 10*Y*T^4*(N:ℝ)^2/(Z*e)
  have hpos : 0 ≤ Y*T^4*(N:ℝ)^2/(Z*e) := by positivity
  rw [show 3*Y*T^4*(N:ℝ)^2/(Z*e) + 4*Y*T^4*(N:ℝ)^2/(Z*e) =
    7*(Y*T^4*(N:ℝ)^2/(Z*e)) by ring,
    show 10*Y*T^4*(N:ℝ)^2/(Z*e) = 10*(Y*T^4*(N:ℝ)^2/(Z*e)) by ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) hpos

end Chen1715.Li

end PartRawBudget

section PartRawFinal

open Finset Filter Real TwinSwitch.RChenETwo
open scoped Classical

namespace Chen1715.Li

private lemma absorbE (C D : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      1728000*C*(D*x^(1/10^12:ℝ))^6*x^(1/10^12+1/10^12:ℝ) ≤
        (x^(1/10^10:ℝ))^2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 192/10^12)).eventually
      (eventually_ge_atTop (1728000*C*D^6))] with x hx h
  change 1728000*C*D^6 ≤ x^(192/10^12:ℝ) at h
  calc
    _ = (1728000*C*D^6) * (x^(1/10^12:ℝ))^6 * x^(1/10^12+1/10^12:ℝ) := by ring
    _ ≤ x^(192/10^12:ℝ) * (x^(1/10^12:ℝ))^6 * x^(1/10^12+1/10^12:ℝ) := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le,
        ← Real.rpow_add hx, ← Real.rpow_add hx]
      norm_num

private lemma scale_sqE {N T S Y Z C B D P E U e : ℝ}
    (hT : 0 < T) (hY : 0 < Y) (hZ : 0 < Z) (hC : 0 < C) (hP : 0 < P) (he : 0 < e)
    (hU : S*U ≤ 10*Y*T^4*N^2/(Z*e))
    (habs : 1728000*C*D^6*P ≤ E^2) :
    108*N^2*S/e * (C*(D^3*B^2/T^2)^2*P*U) ≤
      (B^2*N^2*E*Real.sqrt (Y/Z)/(40*e))^2 := by
  calc
    _ = (108*N^2*C*(D^3*B^2/T^2)^2*P/e) * (S*U) := by ring
    _ ≤ (108*N^2*C*(D^3*B^2/T^2)^2*P/e) * (10*Y*T^4*N^2/(Z*e)) :=
      mul_le_mul_of_nonneg_left hU (by positivity)
    _ = (1728000*C*D^6*P) * ((B^2*N^2/(40*e))^2*(Y/Z)) := by field_simp; ring
    _ ≤ E^2 * ((B^2*N^2/(40*e))^2*(Y/Z)) :=
      mul_le_mul_of_nonneg_right habs (by positivity)
    _ = _ := by
      rw [div_pow, div_pow, mul_pow _ (Real.sqrt _), Real.sq_sqrt (by positivity)]
      ring

set_option maxHeartbeats 800000 in
 
theorem rawE_le (hspec : SpectralInput) :
    ∀ᶠ x : ℝ in atTop, ∀ {Y Z : ℝ} {e M N Q R S H : ℕ},
      RangesE x Y Z e M N Q R S H →
      ∀ {M₀ A B : ℝ} {α : ℕ → ℂ} {w : ℕ → ℕ → ℂ},
      |M₀| ≤ 4*M → 0 ≤ B →
      (∀ n ∈ Icc N (2*N), ‖α n‖ ≤ A) →
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ B) →
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ¬(r*s).Coprime e → w r s = 0) →
      ‖rawE α (splitWeight R S w) e M N Q R S H M₀‖ ≤
        A^2*B^2*(N:ℝ)^2/(Q*e)*x^(1/10^10:ℝ)*Real.sqrt (Y/Z) := by
  obtain ⟨C,hC,hsp⟩ := hspec
  obtain ⟨L,hL,hdi⟩ := mass_diE (1/10^12) C (by norm_num) hC
  obtain ⟨D,hD,hτ⟩ := SwitchSqrt.tau_le_const_rpow (1/10^12) (by norm_num)
  have htbig := (tendsto_rpow_atTop (show (0:ℝ) < 1/10^8 by norm_num)).eventually_ge_atTop (8:ℝ)
  filter_upwards [eventually_ge_atTop (1:ℝ), hsp, absorbE L D, htbig] with x hx hψ habs hbig
  intro Y Z e M N Q R S H m M₀ A B α w hM₀ hB hα hw hwE
  by_cases hH : 1 ≤ H
  · obtain ⟨F,hF1,hF,hF'⟩ := m.choose_F
    have hlox := m.htlo hH
    have ht4 : 4 ≤ R*S := by
      have ht : (4:ℝ) ≤ ((R*S:ℕ):ℝ) := by
        by_contra! hh
        nlinarith only [hlox,hbig,mul_lt_mul_of_pos_right hh (show 0 < ((R*S:ℕ):ℝ) by exact_mod_cast m.tpos),
          mul_lt_mul_of_pos_left hh (show (0:ℝ) < 4 by norm_num)]
      exact_mod_cast ht
    have hmS := reference_scales ht4 m.hr m.hs hH hF1 rfl (m.short_product hF')
    have ht : 0 < ((R*S:ℕ):ℝ) := by exact_mod_cast m.tpos
    have hY : 0 < Y := zero_lt_one.trans_le m.hy
    have hZ : 0 < Z := hY.trans_le m.hyz
    have he : 0 < (e:ℝ) := by exact_mod_cast m.he
    have hspecE := hψ e m.he m.hex N (by exact_mod_cast m.hn) m.hnlo m.hnhi
    have hd (t : ℕ) (ht' : t ∈ Icc 1 (4*(R*S))) :
        (t.divisors.card:ℝ) ≤ D*x^(1/10^12:ℝ) :=
      (hτ _ (mem_Icc.mp ht').1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (le_trans (by exact_mod_cast (mem_Icc.mp ht').2) m.tbound) (by norm_num)) hD.le)
    have hmass := hdi x (16*((R*S:ℕ):ℝ)^2) N e hx (by exact_mod_cast m.hn.le) m.he
      (by exact_mod_cast m.e_le_N) hspecE (R*S) R S H F hmS m.hthi hlox
    have hsum (τ : ℝ) : ∑ p ∈ outerE e N Q,
        ‖bare (splitWeight R S w) M H (R*S) ((quotientE e p).1*e) p.2.1 p.2.2 τ‖ ≤
        B^2*(N:ℝ)^2*x^(1/10^10:ℝ)*Real.sqrt (Y/Z)/(40*e) := by
      obtain ⟨U,v,hU,hv,hle⟩ := exists_pack_coeffE m.he N M R S H F w τ B
        (D*x^(1/10^12:ℝ)) m.hr m.hs hB (by positivity) hd hw
      have hc := hle.trans (hmass U hU v _ (sq_nonneg _) hv)
      apply le_of_sq_le_sq _ (by positivity)
      refine (bare_sum_sqE m.he m.hn.le m.hq m.hr m.hs hF hF' hF1 w hwE M H τ).trans ?_
      refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
      exact scale_sqE ht hY hZ hL (by positivity) he (massBudgetE_le m hF') habs
    refine (rawE_bound (splitWeight R S w) m.hm hM₀ m.hn.le m.tpos hα hsum).trans_eq ?_
    have hq : (0:ℝ) < Q := by exact_mod_cast m.hq
    field_simp
  · have h : H = 0 := by omega
    rw [h,rawE_zero,norm_zero]
    positivity

end Chen1715.Li

end PartRawFinal
