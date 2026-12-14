import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime045
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime073
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime075
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime067
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Two076
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime072

-- Fixed-residue adaptation of PrimeSmoothBudget, PrimeMaskBudget, PrimeSmoothAtoms, PrimeSmoothTriple, PrimeLongBudget.
section SourcePrimeSmoothBudget

namespace Pascal.Prime

open Finset Filter Real
open Goldbach.Dyadic2k.HighModulus
open SingleSmoothHighModulus.Task3.Bonferroni
open scoped Classical

noncomputable section

theorem one_row_sum {a : ℕ} {Q : ℝ} {c : ℕ → ℝ}
    (hc : ∀ q ∈ sourceModuli a Q, |c q| ≤ 1)
    (P w D u L U : ℕ) (hw : 0 < w) (hP : ∀ p ∈ P.primeFactors, p ≤ w)
    (F : ℕ → ℝ) (hm : Monotone F) (hF0 : F 0 = 0) :
    |∑ q ∈ sourceModuli a Q, c q *
      ∑ v ∈ Ico L U, (trunc P D (u*v):ℝ)*(F v*hbKernel a q (u*v))| ≤
      (⌊Q⌋₊:ℝ) * ((D+1:ℝ)*(w:ℝ)^D*(4*F U)) := by
  let E := (D+1:ℝ)*(w:ℝ)^D*(4*F U)
  have hE : 0 ≤ E := by
    have h := hF0 ▸ hm (Nat.zero_le U)
    unfold E; positivity
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ sourceModuli a Q, E := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq₁,ha⟩ := mem_filter.mp hq
      let : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq₁).1⟩
      rw [abs_mul]
      exact (mul_le_mul (hc q hq) (truncated_one_row ha.symm P w D u L U hw hP F hm hF0)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = ((sourceModuli a Q).card:ℝ)*E := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hE
      exact_mod_cast ((card_filter_le _ _).trans (show (Icc 1 ⌊Q⌋₊).card ≤ ⌊Q⌋₊ by simp))

theorem two_row_sum {a : ℕ} {Q : ℝ} {c : ℕ → ℝ}
    (hc : ∀ q ∈ sourceModuli a Q, |c q| ≤ 1) {B : ℕ → ℝ}
    (hB : ∀ q ∈ sourceModuli a Q, 0 < B q ∧ RectangleBound a q (B q))
    (P w D u L U L' U' : ℕ) (hw : 0 < w) (hP : ∀ p ∈ P.primeFactors, p ≤ w)
    (F G : ℕ → ℝ) (hF : Monotone F) (hG : Monotone G) (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    |∑ q ∈ sourceModuli a Q, c q *
      ∑ v ∈ Ico L U, ∑ w' ∈ Ico L' U',
        (trunc P D v:ℝ)*(trunc P D w':ℝ)*(F v*G w'*hbKernel a q (u*v*w'))| ≤
      ((D+1:ℝ)*(w:ℝ)^D)^2*(4*F U*G U') * (∑ q ∈ sourceModuli a Q, B q) := by
  let R := ((D+1:ℝ)*(w:ℝ)^D)^2*(4*F U*G U')
  calc
    _ ≤ ∑ q ∈ sourceModuli a Q, |c q *
      ∑ v ∈ Ico L U, ∑ w' ∈ Ico L' U',
        (trunc P D v:ℝ)*(trunc P D w':ℝ)*(F v*G w'*hbKernel a q (u*v*w'))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ sourceModuli a Q, R*B q := by
      refine sum_le_sum fun q hq => ?_
      rw [abs_mul]
      obtain ⟨hpos,hrect⟩ := hB q hq
      refine (mul_le_mul (hc q hq) (truncated_two_row hpos hrect P w D u L U L' U'
        hw hP F G hF hG hF0 hG0) (abs_nonneg _) zero_le_one).trans_eq ?_
      dsimp [R]; ring
    _ = _ := by rw [mul_sum]

theorem two_row_weil (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ {a : ℕ} {Q : ℝ} {c : ℕ → ℝ}, 0 < Q →
    (∀ q ∈ sourceModuli a Q, |c q| ≤ 1) →
    ∀ (P w D u L U L' U' : ℕ), 0 < w → (∀ p ∈ P.primeFactors, p ≤ w) →
    ∀ (F G : ℕ → ℝ), Monotone F → Monotone G → F 0 = 0 → G 0 = 0 →
    |∑ q ∈ sourceModuli a Q, c q *
      ∑ v ∈ Ico L U, ∑ w' ∈ Ico L' U',
        (trunc P D v:ℝ)*(trunc P D w':ℝ)*(F v*G w'*hbKernel a q (u*v*w'))| ≤
      C*Q^(3/2+ε)*((D+1:ℝ)*(w:ℝ)^D)^2*(4*F U*G U') := by
  obtain ⟨C,hC,hpow⟩ := Pascal.Two.rectangle_bound_rpow ε hε
  refine ⟨C,hC,?_⟩
  intro a Q c hQ hc P w D u L U L' U' hw hP F G hF hG hF0 hG0
  let B (q : ℕ) := C*(q:ℝ)^(1/2+ε)
  have hB (q : ℕ) (hq : q ∈ sourceModuli a Q) : 0 < B q ∧ RectangleBound a q (B q) := by
    obtain ⟨hQq,ha⟩ := mem_filter.mp hq
    have hp : 0 < q := (mem_Icc.mp hQq).1
    have hq' : (0:ℝ) < q := by exact_mod_cast hp
    refine ⟨mul_pos hC (rpow_pos_of_pos hq' _),?_⟩
    intro z L1 U1 L2 U2
    let V1 := Ico L1 U1
    let V2 := Ico L2 U2
    have he (L U : ℕ) : (Ico L U).erase 0 = Ioc (L-1) (U-1) := by
      ext n
      simp only [mem_erase,mem_Ico,mem_Ioc]
      omega
    have hzero : hbKernel a q 0 = 0 := by
      rcases eq_or_ne q 1 with rfl | hq₁
      · simp [hbKernel,Nat.mod_one]
      have hz : ¬ 0 = a % q := by
        intro h
        have hd : q ∣ a := Nat.dvd_iff_mod_eq_zero.mpr h.symm
        exact hq₁ (by simpa [Nat.gcd_eq_right hd] using ha.symm.gcd_eq_one)
      simp [hbKernel,hz,hq₁]
    have hI : (∑ v ∈ V1, ∑ w ∈ V2, hbKernel a q (z*v*w)) =
        ∑ v ∈ V1.erase 0, ∑ w ∈ V2.erase 0, hbKernel a q (z*v*w) := by
      rw [sum_subset (erase_subset _ _)]
      · refine sum_congr rfl fun v _ => ?_
        exact (sum_subset (erase_subset _ _) (fun w hw h => by
          have hz : w = 0 := by by_contra hn; exact h (mem_erase.mpr ⟨hn,hw⟩)
          simp [hz,hzero])).symm
      · intro v hv h
        have hz : v = 0 := by by_contra hn; exact h (mem_erase.mpr ⟨hn,hv⟩)
        simp [hz,hzero]
    change |∑ v ∈ V1, ∑ w ∈ V2, hbKernel a q (z*v*w)| ≤ B q
    rw [hI,show V1.erase 0 = Ioc (L1-1) (U1-1) from he _ _,
      show V2.erase 0 = Ioc (L2-1) (U2-1) from he _ _]
    exact hpow a q z _ _ _ _ hp ha.symm
  refine (two_row_sum hc hB P w D u L U L' U' hw hP F G hF hG hF0 hG0).trans ?_
  have hsum : ∑ q ∈ sourceModuli a Q, B q ≤ C*Q^(3/2+ε) := by
    have hc' : ((sourceModuli a Q).card:ℝ) ≤ Q := (by exact_mod_cast
      ((card_filter_le _ _).trans (show (Icc 1 ⌊Q⌋₊).card ≤ ⌊Q⌋₊ by simp)) :
        ((sourceModuli a Q).card:ℝ) ≤ ⌊Q⌋₊).trans (Nat.floor_le hQ.le)
    calc
      _ ≤ ∑ _q ∈ sourceModuli a Q, C*Q^(1/2+ε) := by
        refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ hC.le
        apply rpow_le_rpow (by positivity) _ (by positivity)
        exact (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).2 :
          (q:ℝ) ≤ ⌊Q⌋₊).trans (Nat.floor_le hQ.le)
      _ = ((sourceModuli a Q).card:ℝ)*(C*Q^(1/2+ε)) := by simp
      _ ≤ Q*(C*Q^(1/2+ε)) := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = _ := by
        rw [show (3/2+ε:ℝ) = (1/2+ε)+1 by ring, rpow_add_one hQ.ne']
        ring
  have h1 : 0 ≤ F U := hF0 ▸ hF (Nat.zero_le _)
  have h2 : 0 ≤ G U' := hG0 ▸ hG (Nat.zero_le _)
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

end

end Pascal.Prime

end SourcePrimeSmoothBudget

section SourcePrimeMaskBudget

namespace Pascal.Prime

open Finset Filter Real
open Goldbach.Dyadic2k.HighModulus
open SingleSmoothHighModulus.Task3Boundary (L)

noncomputable section

def maskDepth (H J : ℕ) : ℕ := ⌈(J:ℝ)*Real.log (L H)/Real.log 2⌉₊

theorem maskDepth_pays (H J : ℕ) : L H^J ≤ (2:ℝ)^maskDepth H J := by
  have hL : 0 < L H := by unfold L; linarith [Real.log_natCast_nonneg H]
  have hd := Nat.le_ceil ((J:ℝ)*Real.log (L H)/Real.log 2)
  have hlog : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hm := (div_le_iff₀ hlog).mp hd
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  exact hm

theorem eventually_maskCost (J : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop,
      1 ≤ ablRoughPrimeBound H ∧
      ((maskDepth H J+1:ℕ):ℝ)*(ablRoughPrimeBound H:ℝ)^(maskDepth H J) ≤ (H:ℝ)^δ := by
  let U := fun H : ℕ => Real.log (Real.log (H:ℝ))
  let C := (2:ℝ)*J / Real.log 2 + 1
  have hc : 0 < C := by
    have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
    dsimp [C]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have htL := Real.tendsto_log_atTop.comp ht
  have htU := Real.tendsto_log_atTop.comp htL
  filter_upwards [htU.eventually_ge_atTop 1, htU.eventually_ge_atTop (2*C/δ),
    htL.eventually_ge_atTop 2, eventually_gt_atTop (0:ℕ),
    ht.eventually (abl_eventually_logPower_le_roughCutoff 0 (C := 2) (by norm_num)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow 1 (C := C+1) (η := δ/2) (by positivity) (by positivity))]
    with H hU hU' hL hHnat hrough hcheap
  change 1 ≤ U H at hU
  change 2*C/δ ≤ U H at hU'
  change 2 ≤ Real.log H at hL
  change (C+1) * Real.log H^1 ≤ (H:ℝ)^(δ/2) at hcheap
  have hL' : 0 < Real.log H := by linarith
  have hU₀ : 0 < U H := by linarith
  have hH : (0:ℝ) < H := by exact_mod_cast hHnat
  have hUlog : U H ≤ Real.log H :=
    (Real.log_le_sub_one_of_pos hL').trans (by linarith)
  have hL1 : 1 ≤ L H := by unfold L; linarith
  have hLbound : Real.log (L H) ≤ 2*U H := by
    have he : L H ≤ (Real.log H)^2 := by unfold L; nlinarith [sq_nonneg (Real.log H - 2)]
    refine (Real.log_le_log (zero_lt_one.trans_le hL1) he).trans_eq ?_
    rw [Real.log_pow]
    rfl
  have hD : (maskDepth H J:ℝ) ≤ C*U H := by
    have harg : 0 ≤ (J:ℝ)*Real.log (L H)/Real.log 2 := by
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL1)) hlog2.le
    have he := (Nat.ceil_lt_add_one harg).le
    have hf := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLbound
      (Nat.cast_nonneg (α := ℝ) J)) hlog2.le
    unfold maskDepth
    calc
      _ ≤ (J:ℝ)*Real.log (L H)/Real.log 2+1 := he
      _ ≤ (J:ℝ)*(2*U H)/Real.log 2+1 := add_le_add_left hf 1
      _ = (2*(J:ℝ)/Real.log 2)*U H+1 := by ring
      _ ≤ _ := by dsimp [C]; linarith
  have hcut : 2 ≤ ablRoughCutoff H := by simpa using hrough
  have hw : 1 ≤ ablRoughPrimeBound H := Nat.le_floor (one_le_two.trans hcut)
  refine ⟨hw,?_⟩
  have hcheap' : ((maskDepth H J+1:ℕ):ℝ) ≤ (H:ℝ)^(δ/2) := by
    rw [pow_one] at hcheap
    push_cast
    exact (add_le_add_left hD 1).trans
      ((show C*U H+1 ≤ (C+1)*Real.log H by nlinarith [mul_le_mul_of_nonneg_left hUlog hc.le]).trans hcheap)
  have hbound : (ablRoughPrimeBound H:ℝ) ^ maskDepth H J ≤ (H:ℝ)^(δ/2) := by
    have hw0 : (0:ℝ) < ablRoughPrimeBound H := by exact_mod_cast hw
    apply (Real.log_le_log_iff (pow_pos hw0 _) (by positivity)).mp
    rw [Real.log_pow,Real.log_rpow hH]
    have hd : Real.log (ablRoughPrimeBound H : ℝ) ≤ Real.log H / (U H)^2 := by
      have hh := Real.log_le_log hw0 (Nat.floor_le (Real.exp_nonneg _))
      change Real.log (ablRoughPrimeBound H : ℝ) ≤
        Real.log (Real.exp (Real.log H / (U H)^2)) at hh
      simpa only [Real.log_exp] using hh
    calc
      _ ≤ (C*U H)*(Real.log H/(U H)^2) :=
        mul_le_mul hD hd (Real.log_nonneg (by exact_mod_cast hw)) (by positivity)
      _ = (C/U H)*Real.log H := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hU₀).mpr (by
          have hx := (div_le_iff₀ hδ).mp hU'
          linarith)) hL'.le
  exact (mul_le_mul hcheap' hbound (by positivity) (by positivity)).trans_eq
    (by rw [← Real.rpow_add hH]; congr 1; ring)

end

end Pascal.Prime

end SourcePrimeMaskBudget

section SourcePrimeSmoothAtoms

namespace Pascal.Prime

open Finset Filter ArithmeticFunction Real
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open SingleSmoothHighModulus.Task3Boundary (L tau loss)
open SingleSmoothHighModulus.Task3.Bonferroni (indicator trunc pointwise_tau_remainder_of_dvd)
open scoped Classical

noncomputable section

theorem meshAtom_smooth {H T P j W : ℕ} (hH : 1 < H) (b : Slot j → Fin (depth H))
    (k : Slot j → Fin (r3Count H W)) (i : Slot j) (hi : smoothSlot i) :
    ∃ L U : ℕ, ∃ A : Arith, Monotone A ∧ A 0 = 0 ∧ U ≤ H+1 ∧
      (∀ n, A n ≤ 1+Real.log n) ∧
      (Ico L U ⊆ r3Fiber H W (k i).val) ∧
      (∀ n, hbMeshAtom (T := T) (P := P) W b k i n =
        if n ∈ Ico L U then sift P A n else 0) := by
  let L := max (2^(b i).val) ⌈r3Base H W (k i).val⌉₊
  let U := min (2*2^(b i).val) (min (H+1) ⌈r3Base H W ((k i).val+1)⌉₊)
  have hU : U ≤ H+1 := (min_le_right _ _).trans (min_le_left _ _)
  have he (n : ℕ) (hn : 0 < n) :
      n ∈ Ico L U ↔ n ∈ r3Fiber H W (k i).val ∧ Nat.log 2 n = (b i).val := by
    rw [r3_fiber_interval hH, Nat.log_eq_iff (Or.inr ⟨by decide, hn.ne'⟩), pow_succ, mul_comm _ 2]
    simp only [L,U,mem_Ico,max_le_iff,lt_min_iff]
    tauto
  refine ⟨L,U,hbAtom T j i,?_,ArithmeticFunction.map_zero,hU,?_,?_,?_⟩
  · rcases smooth_atom i hi with h|h
    · rw [h]; exact fun a b hab => by
        by_cases h₀ : a = 0
        · simp [h₀, Real.log_natCast_nonneg]
        · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h₀) (by exact_mod_cast hab)
    · rw [h]
      intro a b hab
      by_cases ha : a = 0
      · simp [ha, zeta_apply]
        split <;> norm_num
      · have hb : b ≠ 0 := (Nat.pos_of_ne_zero ha).trans_le hab |>.ne'
        norm_num [zeta_apply_ne ha,zeta_apply_ne hb]
  · intro n
    rcases smooth_atom i hi with h|h
    · rw [h]
      simp [log_apply]
    · by_cases hn : n = 0
      · subst n; simp
      · rw [h]
        have hz : (zeta:Arith) n = 1 := by simp [zeta_apply_ne hn,hn]
        rw [hz]
        linarith [Real.log_natCast_nonneg n]
  · intro n hn
    have hpos : 0 < n := (Nat.two_pow_pos (b i).val).trans_le
      ((le_max_left _ _).trans (mem_Ico.mp hn).1)
    exact ((he n hpos).mp hn).1
  · intro n
    by_cases hn : n = 0
    · subst n; simp
    change (if n ∈ r3Fiber H W (k i).val then band (sift P (hbAtom T j i)) (b i).val n else 0) = _
    rw [show band (sift P (hbAtom T j i)) (b i).val n =
      (if Nat.log 2 n = (b i).val then sift P (hbAtom T j i) n else 0) from rfl]
    simp only [he n (Nat.pos_of_ne_zero hn), ite_and]

theorem primeRoughProduct_ne (H : ℕ) : primeRoughProduct H ≠ 0 :=
  Nat.factorial_ne_zero _

theorem primeRoughProduct_factors (H : ℕ) :
    ∀ p ∈ (primeRoughProduct H).primeFactors, p ≤ ablRoughPrimeBound H := by
  intro p hp
  obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact hprime.dvd_factorial.mp hd

theorem sift_smooth_indicator (P : ℕ) (A : Arith) (n : ℕ) :
    sift P A n = A n * (indicator P n : ℝ) := by
  simp only [sift_apply,indicator,Int.cast_ite,Int.cast_zero,Int.cast_one,mul_ite,mul_zero,mul_one]

theorem rough_indicator_coprime {P u v : ℕ} (hc : u.Coprime P) :
    indicator P (u*v) = indicator P v := by
  by_cases hv : v.Coprime P
  · have h : (u*v).Coprime P := Nat.coprime_mul_iff_left.mpr ⟨hc,hv⟩
    simp only [indicator,if_pos h,if_pos hv]
  · have h : ¬ (u*v).Coprime P := fun hh => hv (Nat.coprime_mul_iff_left.mp hh).2
    simp only [indicator,if_neg h,if_neg hv]

theorem approx_indicator {n d P D : ℕ} (hn : n ≠ 0) (hP : P ≠ 0) (hd : d ∣ n) :
    |(indicator P d : ℝ) - (trunc P D d : ℝ)| ≤ (n.divisors.card:ℝ)^2/(2:ℝ)^D := by
  exact_mod_cast pointwise_tau_remainder_of_dvd hn hd hP D

theorem approx_indicator_pair {n d e P D : ℕ} (hn : n ≠ 0) (hP : P ≠ 0)
    (hd : d ∣ n) (he : e ∣ n) :
    |(indicator P d : ℝ)*(indicator P e : ℝ) - (trunc P D d : ℝ)*(trunc P D e : ℝ)| ≤
      3*((n.divisors.card:ℝ)^4/(2:ℝ)^D) := by
  let Z := (n.divisors.card:ℝ)
  have hZ : 1 ≤ Z := by
    unfold Z
    exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨n,Nat.mem_divisors_self _ hn⟩)
  have hi (u : ℕ) : |(indicator P u:ℝ)| ≤ 1 := by unfold indicator; split <;> norm_num
  have hd' := approx_indicator (D := D) hn hP hd
  have he' := approx_indicator (D := D) hn hP he
  have htr : |(trunc P D d:ℝ)| ≤ Z^2+1 := by
    calc
      _ ≤ |(indicator P d:ℝ)-(trunc P D d:ℝ)| + |(indicator P d:ℝ)| := by
        have ha := abs_sub (indicator P d:ℝ) ((indicator P d:ℝ)-(trunc P D d:ℝ))
        rw [sub_sub_cancel] at ha
        exact ha.trans_eq (add_comm ..)
      _ ≤ Z^2/(2:ℝ)^D+1 := add_le_add hd' (hi _)
      _ ≤ _ := add_le_add_left (div_le_self (by positivity) (one_le_pow₀ (by norm_num))) 1
  have h1 := mul_le_mul hd' (hi e) (abs_nonneg _) (by positivity : 0 ≤ Z^2/(2:ℝ)^D)
  have h2 := mul_le_mul htr he' (abs_nonneg _) (by positivity : 0 ≤ Z^2+1)
  have heq : (indicator P d : ℝ)*(indicator P e : ℝ) - (trunc P D d : ℝ)*(trunc P D e : ℝ) =
      ((indicator P d : ℝ)-(trunc P D d:ℝ))*(indicator P e:ℝ) +
      (trunc P D d:ℝ)*((indicator P e:ℝ)-(trunc P D e:ℝ)) := by ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add h1 h2).trans ?_
  field_simp
  have h₃ : Z^3 ≤ Z^4 := pow_le_pow_right₀ hZ (by decide)
  have h₂ : Z^2 ≤ Z^4 := pow_le_pow_right₀ hZ (by decide)
  nlinarith

end

end Pascal.Prime

end SourcePrimeSmoothAtoms

section SourcePrimeSmoothTriple

namespace Pascal.Prime

open Finset Filter ArithmeticFunction Real
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open SingleSmoothHighModulus.Task3Boundary (L tau loss)
open SingleSmoothHighModulus.Task3.Bonferroni (indicator trunc)
open scoped Classical Pointwise

noncomputable section

def signedInterval (D P l u : ℕ) (F : Arith) : Arith :=
  ⟨fun n => if n ∈ Ico l u then (trunc P D n:ℝ)*F n else 0, by simp⟩

def roughInterval (P l u : ℕ) (F : Arith) : Arith :=
  ⟨fun n => if n ∈ Ico l u then (indicator P n:ℝ)*F n else 0, by simp⟩

theorem tri_apply (F G B : Arith) (n : ℕ) :
    (B*(F*G)) n = ∑ u ∈ n.divisors, ∑ v ∈ (n/u).divisors,
      B u * F v * G (n/u/v) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun k z => B k * (F * G) z)]
  refine sum_congr rfl fun u _ => ?_
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => F a * G b),mul_sum]
  exact sum_congr rfl fun v _ => by ring

theorem weighted_convolution {V S T : Finset ℕ} {F B : Arith} (W : ℕ → ℝ)
    (hS : ∀ m, B m ≠ 0 → m ∈ S) (hT : ∀ n, F n ≠ 0 → n ∈ T)
    (hP : ∀ m n, B m ≠ 0 → F n ≠ 0 → m*n ∈ V) :
    (∑ k ∈ V, (B*F) k*W k) = ∑ m ∈ S, ∑ n ∈ T, B m*F n*W (m*n) := by
  let K := fun m n => B m * F n * W (m*n)
  calc
    _ = ∑ k ∈ V, ∑ p ∈ (S ×ˢ T).filter (fun p => p.1*p.2=k ∧ p.1 ≠ 0 ∧ p.2 ≠ 0), K p.1 p.2 := by
      refine sum_congr rfl fun k _ => ?_
      rw [ArithmeticFunction.mul_apply, sum_mul]
      have hsub : (S ×ˢ T).filter (fun p => p.1*p.2=k ∧ p.1 ≠ 0 ∧ p.2 ≠ 0) ⊆
          k.divisorsAntidiagonal := by
        intro p hp
        obtain ⟨_,he,h₁,h₂⟩ := mem_filter.mp hp
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨he,he ▸ mul_ne_zero h₁ h₂⟩
      have heq : (∑ p ∈ k.divisorsAntidiagonal, B p.1*F p.2*W k) =
          ∑ p ∈ k.divisorsAntidiagonal, K p.1 p.2 := by
        refine sum_congr rfl fun p hp => ?_
        simp only [K,(Nat.mem_divisorsAntidiagonal.mp hp).1]
      rw [heq]
      apply (sum_subset hsub ?_).symm
      intro p hp hz
      by_contra hne
      have hp' := left_ne_zero_of_mul hne
      have hp₁ := left_ne_zero_of_mul hp'
      have hp₂ := right_ne_zero_of_mul hp'
      exact hz (mem_filter.mpr ⟨mem_product.mpr ⟨hS _ hp₁,hT _ hp₂⟩,
        (Nat.mem_divisorsAntidiagonal.mp hp).1,
        (fun hv => hp₁ (by simp [hv])),(fun hv => hp₂ (by simp [hv]))⟩)
    _ = ∑ p ∈ S ×ˢ T, K p.1 p.2 := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      by_cases h₁ : p.1 = 0
      · simp [K,h₁]
      by_cases h₂ : p.2 = 0
      · simp [K,h₂]
      rw [show (∑ k ∈ V, if p.1*p.2=k ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then K p.1 p.2 else 0) =
          ∑ k ∈ V, if p.1*p.2=k then K p.1 p.2 else 0 by
        refine sum_congr rfl fun k _ => ?_
        by_cases hk : p.1*p.2=k <;> simp [hk,h₁,h₂],
        sum_ite_eq]
      split
      · rfl
      · next hnot =>
        by_contra hne
        have hp := left_ne_zero_of_mul (Ne.symm hne)
        exact hnot (hP _ _ (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp))
    _ = _ := by rw [sum_product']

theorem centered_triple {a q : ℕ} {V S T U : Finset ℕ} {F G B : Arith}
    (hS : ∀ m, B m ≠ 0 → m ∈ S) (hT : ∀ v, F v ≠ 0 → v ∈ T)
    (hU : ∀ w, G w ≠ 0 → w ∈ U)
    (hP : ∀ m v w, B m ≠ 0 → F v ≠ 0 → G w ≠ 0 → m*v*w ∈ V) :
    centeredOn a q V (B*(F*G)) =
      ∑ m ∈ S, ∑ v ∈ T, ∑ w ∈ U, B m*F v*G w*hbKernel a q (m*v*w) := by
  let W := T * U
  have hW (n : ℕ) (hn : (F*G) n ≠ 0) : n ∈ W := by
    obtain ⟨v,w,hvw,hv,hw⟩ := pair_nonzero hn
    rw [← hvw]
    exact mem_mul.mpr ⟨v,hT v hv,w,hU w hw,rfl⟩
  unfold centeredOn
  rw [weighted_convolution (fun n => hbKernel a q n) hS hW]
  · refine sum_congr rfl fun m _ => ?_
    simp_rw [mul_comm (B m),mul_assoc]
    rw [weighted_convolution (fun k => B m*hbKernel a q (m*k)) hT hU]
    · refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
      rw [← mul_assoc m v w]
      ring
    · exact fun v w hv hw => mem_mul.mpr ⟨v,hT v hv,w,hU w hw,rfl⟩
  · intro m n hm hn
    obtain ⟨v,w,hvw,hv,hw⟩ := pair_nonzero hn
    rw [← hvw,← mul_assoc]
    exact hP _ _ _ hm hv hw

theorem triple_mask_error {H n P D l₁ u₁ l₂ u₂ b : ℕ} {B F G : Arith}
    (hn : 0 < n) (hH : n ≤ H) (hP : P ≠ 0)
    (hB : ∀ u, 0 < u → u ≤ H → |B u| ≤ L H^b*tau u^b)
    (hF : ∀ v, 0 < v → v ≤ H → |F v| ≤ L H)
    (hG : ∀ w, 0 < w → w ≤ H → |G w| ≤ L H) :
    |(B*(roughInterval P l₁ u₁ F * roughInterval P l₂ u₂ G)) n -
      (B*(signedInterval D P l₁ u₁ F * signedInterval D P l₂ u₂ G)) n| ≤
      (3*L H^(b+2)/(2:ℝ)^D)*tau n^(b+6) := by
  have hL : 0 ≤ L H := by unfold L; linarith [Real.log_natCast_nonneg H]
  have tau_mono {v : ℕ} (hv : v ∣ n) : tau v ≤ tau n := by
    unfold tau
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hn.ne' hv)
  simp only [tri_apply, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let C := (3*L H^(b+2)/(2:ℝ)^D)*tau n^(b+4)
  have hC : 0 ≤ C := by unfold C tau; positivity
  calc
    _ ≤ ∑ _u ∈ n.divisors, tau n*C := by
      refine sum_le_sum fun u hu => (abs_sum_le_sum_abs _ _).trans ?_
      have hu' := Nat.dvd_of_mem_divisors hu
      have hup := Nat.pos_of_mem_divisors hu
      have hqu := Nat.div_pos (Nat.le_of_dvd hn hu') hup
      have hnorm (v : ℕ) (hv : v ∈ (n/u).divisors) :
          |B u * roughInterval P l₁ u₁ F v * roughInterval P l₂ u₂ G (n/u/v) -
            B u * signedInterval D P l₁ u₁ F v * signedInterval D P l₂ u₂ G (n/u/v)| ≤ C := by
        let w := n/u/v
        have hv' := Nat.dvd_of_mem_divisors hv
        have hvp := Nat.pos_of_mem_divisors hv
        have hwp : 0 < w := Nat.div_pos (Nat.le_of_dvd hqu hv') hvp
        have hdu : n/u ∣ n := Nat.div_dvd_of_dvd hu'
        have hdv : v ∣ n := hv'.trans hdu
        have hdw : w ∣ n := (Nat.div_dvd_of_dvd hv').trans hdu
        have hB' := (hB u hup ((Nat.le_of_dvd hn hu').trans hH)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (tau_mono hu') _) (by positivity))
        have hF' := hF v hvp ((Nat.le_of_dvd hn hdv).trans hH)
        have hG' := hG w hwp ((Nat.le_of_dvd hn hdw).trans hH)
        change |B u * (if v ∈ Ico l₁ u₁ then _ else 0) * (if w ∈ Ico l₂ u₂ then _ else 0) -
          B u * (if v ∈ Ico l₁ u₁ then _ else 0) * (if w ∈ Ico l₂ u₂ then _ else 0)| ≤ C
        split_ifs
        · have heq :
              B u*((indicator P v:ℝ)*F v)*((indicator P w:ℝ)*G w) -
                B u*((trunc P D v:ℝ)*F v)*((trunc P D w:ℝ)*G w) =
              (B u*F v*G w)*((indicator P v:ℝ)*(indicator P w:ℝ) -
                (trunc P D v:ℝ)*(trunc P D w:ℝ)) := by ring
          rw [heq,abs_mul,abs_mul,abs_mul]
          have ht : 0 ≤ tau n := Nat.cast_nonneg _
          refine (mul_le_mul (mul_le_mul (mul_le_mul hB' hF' (abs_nonneg _) (by positivity))
            hG' (abs_nonneg _) (by positivity)) (approx_indicator_pair (D := D) hn.ne' hP hdv hdw)
            (abs_nonneg _) (by positivity)).trans_eq ?_
          dsimp [C,tau] at *
          rw [pow_add (L H) b 2, pow_add _ b 4]
          ring
        all_goals simpa using hC
      calc
        _ ≤ ∑ _v ∈ (n/u).divisors, C := sum_le_sum fun v hv => hnorm v hv
        _ = (((n/u).divisors.card:ℕ):ℝ)*C := by simp
        _ ≤ tau n*C := mul_le_mul_of_nonneg_right (tau_mono (Nat.div_dvd_of_dvd hu')) hC
    _ = tau n*(tau n*C) := by simp [tau]
    _ = _ := by unfold C; rw [show b+6 = (b+4)+1+1 by omega]; simp only [pow_succ]; ring

theorem centered_diff_mask {a H P D l₁ u₁ l₂ u₂ b A : ℕ} {B F G : Arith} {Q : ℝ}
    {c : ℕ → ℝ} {V : Finset ℕ} (hH : 1 ≤ H) (hP : P ≠ 0)
    (hV : V ⊆ Ioc a H) (hQ : sourceModuli a Q ⊆ Icc 1 H)
    (hc : ∀ q ∈ sourceModuli a Q, |c q| ≤ 1)
    (hB : ∀ u, 0 < u → u ≤ H → |B u| ≤ L H^b*tau u^b)
    (hF : ∀ v, 0 < v → v ≤ H → |F v| ≤ L H)
    (hG : ∀ w, 0 < w → w ≤ H → |G w| ≤ L H)
    (hD : L H^(b+2+loss (b+6) 0+A) ≤ (2:ℝ)^D) :
    |∑ q ∈ sourceModuli a Q, c q *
      (centeredOn a q V (B*(roughInterval P l₁ u₁ F * roughInterval P l₂ u₂ G)) -
       centeredOn a q V (B*(signedInterval D P l₁ u₁ F * signedInterval D P l₂ u₂ G)))| ≤
      9*H / L H^A := by
  let Z : ℝ := 3*L H^(b+2)/(2:ℝ)^D
  let f := fun n => (B*(roughInterval P l₁ u₁ F * roughInterval P l₂ u₂ G)) n -
    (B*(signedInterval D P l₁ u₁ F * signedInterval D P l₂ u₂ G)) n
  have he : (∑ q ∈ sourceModuli a Q, c q *
      (centeredOn a q V (B*(roughInterval P l₁ u₁ F * roughInterval P l₂ u₂ G)) -
       centeredOn a q V (B*(signedInterval D P l₁ u₁ F * signedInterval D P l₂ u₂ G)))) =
      ∑ n ∈ V, f n * weightedKernel a (sourceModuli a Q) c n := by
    simp only [centeredOn, ← sum_sub_distrib, ← sub_mul, mul_sum]
    rw [sum_comm]
    simp only [weightedKernel, f, mul_sum]
    exact sum_congr rfl fun n _ => sum_congr rfl fun q _ => by ring
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((weightedKernel_sparse (W := Z) hH hV hQ
    (by unfold Z L; positivity) hc (b := b+6) (f := f) (fun n hn => ?_)).trans ?_)
  · have hh := mem_Ioc.mp (hV hn)
    exact triple_mask_error ((Nat.zero_le a).trans_lt hh.1) hh.2 hP hB hF hG
  have hL : 0 < L H := by unfold L; linarith [Real.log_natCast_nonneg H]
  have hcard : V.card ≤ H := (card_le_card (show V ⊆ Icc 1 H from fun n hn =>
    let h := mem_Ioc.mp (hV hn)
    mem_Icc.mpr ⟨by omega,h.2⟩)).trans (by simp)
  have hs : Real.sqrt (V.card*(H:ℝ)) ≤ H := by
    apply (Real.sqrt_le_left (Nat.cast_nonneg _)).mpr
    rw [sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)
  apply (le_div_iff₀ (pow_pos hL _)).mpr
  calc
    _ ≤ 3*Z*H*L H^loss (b+6) 0*L H^A := by gcongr
    _ = (9*H/(2:ℝ)^D)*L H^(b+2+loss (b+6) 0+A) := by
      simp only [Z,pow_add]
      ring
    _ ≤ (9*H/(2:ℝ)^D)*(2:ℝ)^D := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = _ := by field_simp

end

end Pascal.Prime

end SourcePrimeSmoothTriple

section SourcePrimeLongBudget

namespace Pascal.Prime

open Finset Filter ArithmeticFunction Real
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open SingleSmoothHighModulus.Task3Boundary (L tau loss)
open scoped Classical

noncomputable section

set_option maxHeartbeats 700000 in

 
theorem eventually_long_saving (a A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (l u l₁ u₁ l₂ u₂ : ℕ) (C Q : ℝ) (lam : ℕ → ℝ) (B F G : Arith),
      a ≤ l → u ≤ H → 0 < Q → Q ≤ (H:ℝ)^(5/8:ℝ) → TriplyFactorable Q lam →
      (∀ t, B t ≠ 0 → t ∈ Ioc 0 H) →
      (∀ t, 0 < t → t ≤ H → |B t| ≤ L H^6*tau t^6) →
      (∑ t ∈ Ioc 0 H, |B t|) ≤ C*(H:ℝ)^(6/100:ℝ)*L H^6 → C ≤ 1 →
      Monotone F → Monotone G → F 0 = 0 → G 0 = 0 →
      (∀ n, F n ≤ 1+Real.log n) → (∀ n, G n ≤ 1+Real.log n) →
      u₁ ≤ H+1 → u₂ ≤ H+1 →
      (∀ m v w, B m ≠ 0 → v ∈ Ico l₁ u₁ → w ∈ Ico l₂ u₂ →
        F v ≠ 0 → G w ≠ 0 → m*v*w ∈ Ioc l u) →
      |∑ q ∈ sourceModuli a Q, lam q *
        centeredOn a q (Ioc l u)
          (B*(roughInterval (primeRoughProduct H) l₁ u₁ F *
            roughInterval (primeRoughProduct H) l₂ u₂ G))| ≤ (H:ℝ)/Real.log H^A := by
  let J := 6+2+loss (6+6) 0+(A+1)
  obtain ⟨K,hK,hweil⟩ := two_row_weil (1/2000) (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  let δ : ℝ := 1/2000
  let θ : ℝ := (5/8)*(3/2+δ)+2*δ+6/100
  have hθ : θ < 1 := by norm_num [θ,δ]
  filter_upwards [eventually_maskCost J (δ := δ) (by norm_num [δ]), hlog.eventually_ge_atTop 18,
    eventually_ge_atTop 2,
    ht.eventually (abl_eventually_logPower_mul_le_rpow (A+8) (C := 2^13*K)
      (η := 1-θ) (by positivity) (by linarith))]
    with H hmask hL hH hcost
  intro l u l₁ u₁ l₂ u₂ C Q lam B F G ha hu hQ hQ' hlam hBS hB hmass hC
    hF hG hF0 hG0 hF' hG' hU₁ hU₂ hP
  let P := primeRoughProduct H
  let D := maskDepth H J
  let w := ablRoughPrimeBound H
  let V := Ioc l u
  let R := sourceModuli a Q
  let old := fun q => centeredOn a q V (B*(roughInterval P l₁ u₁ F * roughInterval P l₂ u₂ G))
  let new := fun q => centeredOn a q V (B*(signedInterval D P l₁ u₁ F * signedInterval D P l₂ u₂ G))
  have hV : V ⊆ Ioc a H := fun _ hn =>
    mem_Ioc.mpr ⟨ha.trans_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans hu⟩
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hH₀ := zero_lt_one.trans_le hH₁
  have hll : 18 ≤ Real.log H := hL
  have hlog₀ : 0 < Real.log H := by linarith
  have hlog₁ : 1 ≤ Real.log H := by linarith
  have hQH : Q ≤ H := hQ'.trans (Real.rpow_le_self_of_one_le hH₁ (by norm_num))
  have hR : R ⊆ Icc 1 H := fun q hq =>
    mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hq).1).1,
      (mem_Icc.mp (mem_filter.mp hq).1).2.trans (Nat.floor_le_of_le hQH)⟩
  have hcm (q : ℕ) (hq : q ∈ R) : |lam q| ≤ 1 := hlam.abs_le q (mem_Icc.mp (hR hq)).1
  have hbase (X : Arith) (hx : Monotone X) (hx₀ : X 0 = 0)
      (h : ∀ n, X n ≤ 1+Real.log n) : ∀ n, 0 < n → n ≤ H → |X n| ≤ L H := by
    intro n hn hn'
    rw [abs_of_nonneg (hx₀ ▸ hx (Nat.zero_le n))]
    exact (h n).trans (add_le_add_right
      (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hn')) 1)
  have he := centered_diff_mask (A := A+1) (b := 6) (D := D) (P := P)
    (F := F) (G := G) (B := B) (l₁ := l₁) (u₁ := u₁) (l₂ := l₂) (u₂ := u₂)
    (by omega : 1 ≤ H) (primeRoughProduct_ne H) hV hR hcm hB
    (hbase F hF hF0 hF') (hbase G hG hG0 hG') (maskDepth_pays H J)
  have hshift : |∑ q ∈ R, lam q*(old q-new q)| ≤ (1/2:ℝ)*(H:ℝ)/Real.log H^A := by
    refine he.trans ?_
    have hpow : Real.log H^A ≤ L H^A := pow_le_pow_left₀ hlog₀.le (by unfold L; linarith) _
    rw [pow_succ]
    apply (div_le_div_iff₀ (by unfold L; positivity) (by positivity)).mpr
    have hl9 : (9:ℝ) ≤ (1/2)*L H := by unfold L; linarith
    have hP0 := mul_le_mul hpow hl9 (by norm_num : (0:ℝ) ≤ 9)
      (pow_nonneg (zero_le_one.trans (SingleSmoothHighModulus.Task3Boundary.one_le_L H (by omega))) _)
    exact (by convert mul_le_mul_of_nonneg_left hP0 (Nat.cast_nonneg (α:=ℝ) H) using 1 <;> ring)
  let S := Ioc 0 H
  let row (q m : ℕ) : ℝ := ∑ v ∈ Ico l₁ u₁, ∑ w' ∈ Ico l₂ u₂,
        (SingleSmoothHighModulus.Task3.Bonferroni.trunc P D v:ℝ) *
        (SingleSmoothHighModulus.Task3.Bonferroni.trunc P D w':ℝ) *
        (F v*G w'*hbKernel a q (m*v*w'))
  have hnew (q : ℕ) : new q = ∑ m ∈ S, B m * row q m := by
    dsimp only [new,row]
    have hf (n : ℕ) (hn : signedInterval D P l₁ u₁ F n ≠ 0) : n ∈ Ico l₁ u₁ := by
      by_contra h; exact hn (by simp only [signedInterval,coe_mk,ite_eq_right h])
    have hg (n : ℕ) (hn : signedInterval D P l₂ u₂ G n ≠ 0) : n ∈ Ico l₂ u₂ := by
      by_contra h; exact hn (by simp only [signedInterval,coe_mk,ite_eq_right h])
    have hp (m v w' : ℕ) (hm : B m ≠ 0) (hv : signedInterval D P l₁ u₁ F v ≠ 0)
        (hw : signedInterval D P l₂ u₂ G w' ≠ 0) : m*v*w' ∈ V :=
      hP m v w' hm (hf _ hv) (hg _ hw) (fun h => hv (by simp [signedInterval,h]))
        (fun h => hw (by simp [signedInterval,h]))
    rw [centered_triple hBS hf hg hp]
    refine sum_congr rfl fun m _ => ?_
    simp only [mul_sum]
    refine sum_congr rfl fun v hv => sum_congr rfl fun w' hw => ?_
    simp only [signedInterval,coe_mk,ite_eq_left hv,ite_eq_left hw]
    ring
  have hnorm (X : Arith) (h : ∀ n, X n ≤ 1+Real.log n) (y : ℕ) (hy : y ≤ H+1) :
      X y ≤ 2*L H := by
    by_cases hy₀ : y=0
    · subst y
      simp only [ArithmeticFunction.map_zero]
      unfold L
      positivity
    have h1 := Real.log_le_log (show 0 < (y:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hy₀)
      (show (y:ℝ) ≤ 2*H by exact_mod_cast (hy.trans (by omega : H+1 ≤ 2*H)))
    rw [Real.log_mul (by norm_num) hH₀.ne'] at h1
    unfold L
    linarith [h y,Real.log_two_lt_d9]
  have hWpos : 0 ≤ F u₁ ∧ 0 ≤ G u₂ := ⟨hF0 ▸ hF (Nat.zero_le _),hG0 ▸ hG (Nat.zero_le _)⟩
  have hL0 : 0 ≤ L H := by unfold L; linarith
  have hNew : |∑ q ∈ R, lam q*new q| ≤ (1/2:ℝ)*(H:ℝ)/Real.log H^A := by
    have hs : (∑ q ∈ R, lam q * new q) = ∑ m ∈ S, ∑ q ∈ R, lam q * (B m * row q m) := by
      simp_rw [hnew,mul_sum]
      rw [sum_comm]
    rw [hs]
    have hU (m : ℕ) (_ : m ∈ S) :
        |∑ q ∈ R, lam q * (B m * row q m)| ≤
          |B m| * (16*K*Q^(3/2+δ)*((H:ℝ)^δ)^2*L H^2) := by
      have he : (∑ q ∈ R, lam q * (B m * row q m)) = B m * ∑ q ∈ R, lam q * row q m := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [he,abs_mul]
      refine mul_le_mul_of_nonneg_left ((hweil hQ hcm P w D m l₁ u₁ l₂ u₂
        (lt_of_lt_of_le Nat.zero_lt_one hmask.1) (primeRoughProduct_factors H) F G hF hG hF0 hG0).trans ?_)
        (abs_nonneg _)
      have hco : ((D+1:ℝ)*(w:ℝ)^D)^2 ≤ ((H:ℝ)^δ)^2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        simpa [D,w] using hmask.2
      calc
        _ ≤ K*Q^(3/2+δ)*((H:ℝ)^δ)^2*(4*(2*L H)*(2*L H)) := by
          dsimp [δ] at hco ⊢
          gcongr <;> first | positivity | exact hnorm F hF' u₁ hU₁ | exact hnorm G hG' u₂ hU₂ | exact hWpos.2 | exact mul_nonneg (mul_nonneg (by norm_num) hWpos.1) hWpos.2
        _ = _ := by ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hU).trans ?_)
    rw [← sum_mul]
    have hp : (∑ t ∈ S, |B t|) ≤ (H:ℝ)^(6/100:ℝ)*L H^6 :=
      hmass.trans (calc
        C*(H:ℝ)^(6/100:ℝ)*L H^6 ≤ 1*(H:ℝ)^(6/100:ℝ)*L H^6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hH₀.le _))
            (pow_nonneg hL0 _)
        _ = _ := by rw [one_mul])
    have hqpow : Q^(3/2+δ) ≤ (H:ℝ)^((5/8)*(3/2+δ)) := by
      rw [Real.rpow_mul hH₀.le]
      exact Real.rpow_le_rpow hQ.le hQ' (by dsimp [δ]; positivity)
    have hpoly : L H^8 ≤ 2^8*Real.log H^8 := by
      have h : L H ≤ 2*Real.log H := by unfold L; linarith
      exact (pow_le_pow_left₀ (by unfold L; positivity) h 8).trans_eq (by rw [mul_pow])
    calc
      _ ≤ (H:ℝ)^(6/100:ℝ)*L H^6 * (16*K*(H:ℝ)^((5/8)*(3/2+δ))*((H:ℝ)^δ)^2*L H^2) := by
        gcongr
      _ = (16*K)*L H^8*(H:ℝ)^θ := by
        have hh : (H:ℝ)^θ = (H:ℝ)^(6/100:ℝ)*(H:ℝ)^((5/8)*(3/2+δ))*((H:ℝ)^δ)^2 := by
          rw [← Real.rpow_mul_natCast hH₀.le, ← Real.rpow_add hH₀, ← Real.rpow_add hH₀]
          congr 1
          dsimp [θ]
          push_cast
          ring
        rw [hh,show (8:ℕ)=6+2 by decide,pow_add]
        ring
      _ ≤ (2^12*K)*Real.log H^8*(H:ℝ)^θ := by
        have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 16*K by positivity))
          (Real.rpow_nonneg hH₀.le θ)
        exact hh.trans_eq (by ring)
      _ ≤ _ := by
        apply (le_div_iff₀ (pow_pos hlog₀ _)).mpr
        change (2:ℝ)^13*K*Real.log H^(A+8) ≤ (H:ℝ)^(1-θ) at hcost
        have he := mul_le_mul_of_nonneg_right hcost (Real.rpow_nonneg hH₀.le θ)
        rw [← Real.rpow_add hH₀,sub_add_cancel,Real.rpow_one,pow_add] at he
        have hhalf := mul_le_mul_of_nonneg_left he (show 0 ≤ (1/2:ℝ) by norm_num)
        convert hhalf using 1 <;> ring
  have hs : (∑ q ∈ R, lam q*old q) =
      (∑ q ∈ R, lam q*(old q-new q)) + (∑ q ∈ R, lam q*new q) := by
    simp only [mul_sub,sum_sub_distrib,sub_add_cancel]
  change |∑ q ∈ R, lam q*old q| ≤ _
  rw [hs]
  exact (abs_add_le _ _).trans ((add_le_add hshift hNew).trans_eq (by ring))

end

end Pascal.Prime

end SourcePrimeLongBudget
