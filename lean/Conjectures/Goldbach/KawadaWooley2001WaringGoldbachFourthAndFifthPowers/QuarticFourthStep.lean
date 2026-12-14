import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDavenportTerminalCount

noncomputable section
namespace KawadaWooley.QuarticDavenport
open Finset
open scoped Classical

/-- Pass from the unweighted collision estimate on each subsupport to arbitrary
integer representation multiplicities. A dyadic decomposition costs one logarithm. -/
theorem weighted_from_subsupports {ι κ : Type*} (T : Finset ι) (A : Finset κ)
    (u : ι → κ → ℝ) (w : κ → ℕ) (M : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hu : ∀ t ∈ T, ∀ a ∈ A, 0 ≤ u t a)
    (hw : ∀ a ∈ A, 1 ≤ w a ∧ w a ≤ M)
    (hE : ∀ B ⊆ A, (∑ t ∈ T,(∑ a ∈ B,u t a)^2) ≤ K*B.card) :
    (∑ t ∈ T,(∑ a ∈ A,u t a*(w a:ℝ))^2) ≤
      4*(Nat.log 2 M+1:ℕ)*K*(∑ a ∈ A,(w a:ℝ)^2) := by
  let lev (a : κ) := Nat.log 2 (w a)
  let J := range (Nat.log 2 M+1)
  let B (j : ℕ) := A.filter (fun a => lev a=j)
  have hJ : ∀ a ∈ A, lev a ∈ J := fun a ha =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hw a ha).2))
  have hr {a : κ} {j : ℕ} (ha : a ∈ B j) : (2:ℝ)^j ≤ w a ∧ (w a:ℝ) ≤ 2*2^j := by
    obtain ⟨haA,hj⟩ := mem_filter.mp ha
    subst j
    have hlo := Nat.pow_log_le_self 2 (Nat.ne_of_gt (hw a haA).1)
    have hhi := Nat.lt_pow_succ_log_self (by decide : 1<2) (w a)
    rw [pow_succ,mul_comm] at hhi
    exact ⟨by exact_mod_cast hlo,by exact_mod_cast hhi.le⟩
  let W (j : ℕ) (t : ι) := ∑ a ∈ B j,u t a*(w a:ℝ)
  have ht (t : ι) (ht : t ∈ T) : (∑ a ∈ A,u t a*(w a:ℝ))^2 ≤
      (J.card:ℝ)*(∑ j ∈ J,(W j t)^2) := by
    rw [←sum_fiberwise_of_maps_to hJ (fun a => u t a*(w a:ℝ))]
    exact sq_sum_le_card_mul_sum_sq
  have hj (j : ℕ) : (∑ t ∈ T,(W j t)^2) ≤ 4*K*(∑ a ∈ B j,(w a:ℝ)^2) := by
    have hb : B j ⊆ A := filter_subset ..
    have hupper (t : ι) (ht : t ∈ T) : W j t ≤ (2*2^j)*(∑ a ∈ B j,u t a) := by
      rw [mul_sum]
      apply sum_le_sum
      intro a ha
      rw [mul_comm (2*2^j)]
      exact mul_le_mul_of_nonneg_left (hr ha).2 (hu _ ht _ (hb ha))
    have hmass : ((B j).card:ℝ)*((2:ℝ)^j)^2 ≤ ∑ a ∈ B j,(w a:ℝ)^2 := by
      calc
        _ = ∑ _ ∈ B j,((2:ℝ)^j)^2 := by simp
        _ ≤ _ := sum_le_sum (fun a ha => pow_le_pow_left₀ (by positivity) (hr ha).1 2)
    calc
      _ ≤ ∑ t ∈ T,((2*2^j)*(∑ a ∈ B j,u t a))^2 := by
        apply sum_le_sum;intro t ht
        apply pow_le_pow_left₀ _ (hupper _ ht)
        exact sum_nonneg fun a ha => mul_nonneg (hu _ ht _ (hb ha)) (by positivity)
      _ = (2*2^j)^2*(∑ t ∈ T,(∑ a ∈ B j,u t a)^2) := by rw [mul_sum];apply sum_congr rfl;intro t _;exact mul_pow ..
      _ ≤ (2*2^j)^2*(K*(B j).card) := by gcongr;exact hE _ hb
      _ = 4*K*((B j).card*((2:ℝ)^j)^2) := by ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ ∑ t ∈ T,(J.card:ℝ)*∑ j ∈ J,(W j t)^2 := sum_le_sum ht
    _ = (J.card:ℝ)*(∑ j ∈ J,∑ t ∈ T,(W j t)^2) := by rw [←mul_sum,sum_comm]
    _ ≤ (J.card:ℝ)*(∑ j ∈ J,4*K*∑ a ∈ B j,(w a:ℝ)^2) := by gcongr with j; exact hj j
    _ = _ := by
      rw [←mul_sum,show (∑ j ∈ J,∑ a ∈ B j,(w a:ℝ)^2)=∑ a ∈ A,(w a:ℝ)^2 from
        sum_fiberwise_of_maps_to hJ _]
      simp only [J,card_range];ring

end KawadaWooley.QuarticDavenport

noncomputable section
namespace KawadaWooley.QuarticDavenport
open Finset
open scoped Classical

def total (p : ℕ × ℕ) := p.1^4+p.2
def slice (X A : Finset ℕ) (t : ℕ) := (X ×ˢ A).filter (fun p => total p=t)
def kernel (X : Finset ℕ) (t a : ℕ) : ℝ := (X.filter (fun x => x^4+a=t)).card

private theorem slice_card (X A : Finset ℕ) (t : ℕ) :
    ((slice X A t).card:ℝ)=∑ a ∈ A,kernel X t a := by
  classical
  have hm : ∀ p ∈ slice X A t, p.2 ∈ A := fun _ hp => (mem_product.mp (mem_filter.mp hp).1).2
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  apply sum_congr rfl
  intro a ha
  congr 1
  apply card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    obtain ⟨hx,_⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨hx,he ▸ ht⟩
  · intro p hp q hq he
    exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  · intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    exact ⟨(x,a),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,ha⟩,ht⟩,rfl⟩,rfl⟩

/-- Parseval's finite counting identity, written as a positive matrix in
the tail coefficients. -/
theorem support_energy_eq (X A V : Finset ℕ) (hV : ∀ p ∈ X ×ˢ A, total p ∈ V) :
    (∑ t ∈ V,(∑ a ∈ A,kernel X t a)^2)=((energyPairs X A).card:ℝ) := by
  let E := energyPairs X A
  have hm : ∀ p ∈ E, total p.1 ∈ V := fun _ hp =>
    hV _ (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  apply sum_congr rfl
  intro t ht
  rw [←slice_card]
  have he : E.filter (fun p => total p.1=t)=(slice X A t) ×ˢ (slice X A t) := by
    ext p
    constructor
    · intro h
      obtain ⟨hz,ht⟩ := mem_filter.mp h
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hz
      have he' : total p.1=total p.2 := he
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,ht⟩,mem_filter.mpr ⟨hy,he'.symm.trans ht⟩⟩
    · intro h
      obtain ⟨hx,hy⟩ := mem_product.mp h
      obtain ⟨hx,ht⟩ := mem_filter.mp hx
      obtain ⟨hy,ht'⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,ht.trans ht'.symm⟩,ht⟩
  rw [he,card_product,Nat.cast_mul,sq]

theorem weighted_support_energy (S A V : Finset ℕ) (H N : ℕ) (D X : ℝ)
    (M : ℕ) (w : ℕ → ℕ)
    (hV : ∀ p ∈ S ×ˢ A, total p ∈ V)
    (hw : ∀ a ∈ A, 1 ≤ w a ∧ w a ≤ M)
    (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ A, ∀ b ∈ A,
      x < y → x^4+a=y^4+b → y-x ≤ H)
    (hN : ∀ x ∈ S, x ≤ N)
    (hS : (S.card:ℝ) ≤ X) (hH₁ : (H:ℝ) ≤ X)
    (hH₂ : (H:ℝ)^2*N ≤ X^2) (hH₃ : (H:ℝ)^3*N*A.card ≤ X^4)
    (hτ : ∀ a ∈ A, ∀ b ∈ A, ((b-a).divisors.card:ℝ) ≤ D) :
    (∑ t ∈ V,(∑ a ∈ A,kernel S t a*(w a:ℝ))^2) ≤
      4*(Nat.log 2 M+1:ℕ)*(9*X*D)*(∑ a ∈ A,(w a:ℝ)^2) := by
  apply weighted_from_subsupports _ _ _ _ _ _ (by positivity)
    (fun t _ a _ => by unfold kernel;positivity) hw
  intro B hB
  have hV' : ∀ p ∈ S ×ˢ B, total p ∈ V := fun p hp =>
    hV _ (mem_product.mpr ⟨(mem_product.mp hp).1,hB (mem_product.mp hp).2⟩)
  rw [support_energy_eq _ _ _ hV']
  have hB' : (B.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card hB
  have hb := support_energy S B H N D X hD hX
    (fun x hx y hy a ha b hb => hgap x hx y hy a (hB ha) b (hB hb)) hN hS hH₁ hH₂
    ((mul_le_mul_of_nonneg_left hB' (by positivity)).trans hH₃)
    (fun a ha b hb => hτ a (hB ha) b (hB hb))
  linarith

end KawadaWooley.QuarticDavenport

noncomputable section
namespace KawadaWooley.QuarticDavenport
open Finset QuarticRanges QuarticDifference
open AnalyticNumberTheory.ExponentialSums (card_divisors_le_rpow)
open scoped Classical

theorem layer_bound {ε : ℝ} (hε : 0 < ε) (M : ℕ) {P : ℝ} (hP : 1 ≤ P)
    (hM : (M:ℝ) ≤ 8*P^3) :
    ((Nat.log 2 M+1:ℕ):ℝ) ≤ (1+(8+3/ε)/Real.log 2)*P^ε := by
  have hp : 0 < P := by linarith
  have hpow := Real.one_le_rpow hP hε.le
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : (Nat.log 2 M:ℝ)*Real.log 2 ≤ Real.log 8+3*Real.log P := by
    by_cases hm : M=0
    · subst M
      have h := Real.log_nonneg hP
      norm_num
      linarith [Real.log_nonneg (show 1 ≤ (8:ℝ) by norm_num)]
    have hh : (2:ℝ)^(Nat.log 2 M) ≤ M := by exact_mod_cast Nat.pow_log_le_self 2 hm
    have he := Real.log_le_log (by positivity) (hh.trans hM)
    rwa [Real.log_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at he
  have hs := Real.log_le_rpow_div hp.le hε
  push_cast
  have h8 : Real.log 8 ≤ 8 := Real.log_le_self (by norm_num)
  have h1 : (Nat.log 2 M:ℝ)*Real.log 2 ≤ (8+3/ε)*P^ε := by
    calc
      _ ≤ Real.log 8+3*Real.log P := hlog
      _ ≤ 8*P^ε+3*(P^ε/ε) := by nlinarith only [h8,hpow,hs]
      _ = _ := by ring
  calc
    _ ≤ ((8+3/ε)*P^ε)/Real.log 2+P^ε := add_le_add ((le_div_iff₀ hl).2 h1) hpow
    _ = _ := by ring

/-- After the terminal endpoint, the second Cauchy iteration on the ranges
(1,91/111,78/111,78/111) gives the precise excess exponent 7/444.
The constants are uniform in the tail support and its positive weights. -/
theorem fourth_step {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℝ), 1 ≤ P → ∀ (A V : Finset ℕ) (w : ℕ → ℕ) (M : ℕ),
      (∀ p ∈ dyadic P ×ˢ A, total p ∈ V) →
      (∀ a ∈ A,1 ≤ w a ∧ w a ≤ M) → (M:ℝ) ≤ 8*P^3 →
      ((A.card:ℝ) ≤ 8*P^(247/111:ℝ)) →
      (∀ a ∈ A, (a:ℝ) ≤ 48*P^(364/111:ℝ)) →
      (∑ t ∈ V,(∑ a ∈ A,kernel (dyadic P) t a*(w a:ℝ))^2) ≤
        C*P^(1+7/444+ε)*(∑ a ∈ A,(w a:ℝ)^2) := by
  obtain ⟨C,hC,hdiv⟩ := card_divisors_le_rpow (show 0 < ε/8 by positivity)
  let K := max 1 (C*48^(ε/8))
  let L := 1+(8+3/(ε/2))/Real.log 2
  have hK : 1 ≤ K := le_max_left ..
  have hL : 0 < L := by dsimp [L];positivity
  refine ⟨1152*L*K,by positivity,?_⟩
  intro P hP A V w M hV hw hM hA hspan
  have hp : 0 < P := by linarith
  let X := 32*P^(1+7/444:ℝ)
  let H := ⌊12*P^(31/111:ℝ)⌋₊
  let N := ⌊2*P⌋₊
  let D := K*P^(ε/2)
  have hX : 1 ≤ X := by
    have he := Real.one_le_rpow hP (show 0 ≤ (1+7/444:ℝ) by norm_num)
    dsimp [X];linarith
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hP (by positivity))
  have hH : (H:ℝ) ≤ 12*P^(31/111:ℝ) := Nat.floor_le (by positivity)
  have hN : (N:ℝ) ≤ 2*P := Nat.floor_le (by positivity)
  have hPow (r : ℝ) (n : ℕ) : (P^r)^n=P^(r*(n:ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hp.le]
  have h1 : P ≤ P^(1+7/444:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP (show (1:ℝ) ≤ 1+7/444 by norm_num)
  have hgap : ∀ x ∈ dyadic P, ∀ y ∈ dyadic P, ∀ a ∈ A, ∀ b ∈ A,
      x<y → x^4+a=y^4+b → y-x≤H := by
    intro x hx y hy a ha b hb hxy he
    have hxr : P ≤ (x:ℝ) := (Nat.lt_of_floor_lt (mem_Ioc.mp hx).1).le
    have hyr : P ≤ (y:ℝ) := (Nat.lt_of_floor_lt (mem_Ioc.mp hy).1).le
    have hxy' : (x:ℝ) ≤ y := by exact_mod_cast hxy.le
    have hs := quartic_spacing hp.le hyr hxr
    rw [abs_of_nonneg (sub_nonneg.mpr hxy'),abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hxy' 4))] at hs
    have hspan' := hspan a ha
    have he' : (x:ℝ)^4+a=(y:ℝ)^4+b := by exact_mod_cast he
    apply Nat.le_floor
    rw [Nat.cast_sub hxy.le]
    apply le_of_mul_le_mul_left (a := 4*P^3) _ (by positivity)
    have hpow : P^3*P^(31/111:ℝ)=P^(364/111:ℝ) := by
      rw [←Real.rpow_natCast P 3,←Real.rpow_add hp];norm_num
    nlinarith [hpow,show 0 ≤ (b:ℝ) by positivity]
  have hτ : ∀ a ∈ A, ∀ b ∈ A, ((b-a).divisors.card:ℝ) ≤ D := by
    intro a ha b hb
    by_cases he : b-a=0
    · simp [he];linarith
    have hba : ((b-a:ℕ):ℝ) ≤ 48*P^4 := by
      calc
        _ ≤ (b:ℝ) := by exact_mod_cast Nat.sub_le b a
        _ ≤ 48*P^(364/111:ℝ) := hspan _ hb
        _ ≤ 48*P^4 := by rw [←Real.rpow_natCast P 4];gcongr; norm_num
    calc
      _ ≤ C*((b-a:ℕ):ℝ)^(ε/8) := hdiv _ (Nat.pos_of_ne_zero he)
      _ ≤ C*(48*P^4)^(ε/8) := by gcongr
      _ = (C*48^(ε/8))*P^(ε/2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast P 4,←Real.rpow_mul hp.le]
        norm_num only [Nat.cast_ofNat]
        rw [show (4:ℝ)*(ε/8)=ε/2 by ring]
        ring
      _ ≤ D := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  have hH₁ : (H:ℝ) ≤ X := by
    apply hH.trans
    dsimp [X]
    gcongr <;> norm_num
  have hH₂ : (H:ℝ)^2*N ≤ X^2 := by
    calc
      _ ≤ (12*P^(31/111:ℝ))^2*(2*P) := by gcongr
      _ = 288*P^(173/111:ℝ) := by
        rw [mul_pow,hPow,show (173/111:ℝ)=(31/111)*2+1 by norm_num,Real.rpow_add hp,Real.rpow_one]
        norm_num;ring
      _ ≤ X^2 := by
        dsimp [X];rw [mul_pow,hPow]
        exact mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hP (by norm_num)) (by positivity) (by norm_num)
  have hH₃ : (H:ℝ)^3*N*A.card ≤ X^4 := by
    calc
      _ ≤ (12*P^(31/111:ℝ))^3*(2*P)*(8*P^(247/111:ℝ)) := by gcongr
      _ = 27648*P^(451/111:ℝ) := by
        rw [mul_pow,hPow,show (451/111:ℝ)=31/111*3+1+247/111 by norm_num,Real.rpow_add hp,Real.rpow_add hp,Real.rpow_one]
        norm_num;ring
      _ ≤ X^4 := by
        dsimp [X];rw [mul_pow,hPow]
        exact mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hP (by norm_num)) (by positivity) (by norm_num)
  have hsc : ((dyadic P).card:ℝ) ≤ X := by
    apply (dyadic_card_bounds hP).2.trans
    dsimp [X];linarith
  have h := weighted_support_energy (dyadic P) A V H N D X M w hV hw hD hX hgap
    (fun x hx => (mem_Ioc.mp hx).2) hsc hH₁ hH₂ hH₃ hτ
  apply h.trans
  have hJ := layer_bound (show 0<ε/2 by positivity) M hP hM
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ 4*(L*P^(ε/2))*(9*X*D) := by gcongr
    _ = 1152*L*K*P^(1+7/444+ε) := by
      dsimp only [X,D]
      have he : P^(1+7/444+ε) = P^(1+7/444:ℝ)*(P^(ε/2)*P^(ε/2)) := by
        rw [←Real.rpow_add hp,←Real.rpow_add hp]
        congr 1
        ring
      rw [he];ring

end KawadaWooley.QuarticDavenport
