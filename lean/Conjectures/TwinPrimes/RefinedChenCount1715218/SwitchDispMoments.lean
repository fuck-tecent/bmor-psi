import Mathlib
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedScale
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedEnergy
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedBox
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad

open TwinSwitch.Disp

section PartDispGeometry

namespace ChenTriangle

/-- Modulus shape for a triple switch, with the two secondary slots in the
same order as Pascadi's Lemma 4.2. -/
structure TripleShape (margin t q r s : ℝ) : Prop where
  q_nonneg : 0 ≤ q
  r_nonneg : 0 ≤ r
  s_nonneg : 0 ≤ s
  short : q + margin ≤ t
  diagonal : 2*t + 2*r + s + margin ≤ 1
  offDiagonal : 2*t + 2*r + 5*s + margin ≤ 2

end ChenTriangle

end PartDispGeometry

section PartDispMoments

open TwinSwitch TwinSwitch.RChenDisp Finset

namespace ChenTriangle

/-- Common size and truncation conditions on the smooth moments.
Coprimality with the secondary modulus is specified on the active support. -/
structure MomentBounds (x Y : ℝ) (M N Q R S : ℕ) : Prop where
  hq : 1 ≤ Q
  hm : 1 ≤ M
  hr : 1 ≤ R
  hs : 1 ≤ S
  hq_lt : 3 * Q < N
  hNM : N ≤ M
  hTM : 4 * (R*S) ≤ M
  hnhi : (N : ℝ) ≤ x
  hthi : 16 * ((R*S : ℕ) : ℝ)^2 ≤ x
  hOne_lt : 4 * truncationOne Y M Q R S < N
  poissonOne : 12 * (Q : ℝ) * ((R*S : ℕ) : ℝ) /
    (((truncationOne Y M Q R S : ℝ) + 1) * M) ≤ 12 / Y
  hMbig : x^(1/20 : ℝ) ≤ M

namespace MomentBounds

variable {x Y : ℝ} {M N Q R S : ℕ} (sc : MomentBounds x Y M N Q R S)

include sc

lemma hn : 2 < N := by have := sc.hq_lt; have := sc.hq; omega

lemma hqn : Q ≤ N := by have := sc.hq_lt; omega

lemma tpos : 1 ≤ R*S := Nat.mul_pos sc.hr sc.hs

lemma tbound : ((4*(R*S) : ℕ) : ℝ) ≤ x := by
  have h₁ : (1:ℝ) ≤ ((R*S:ℕ):ℝ) := by exact_mod_cast sc.tpos
  refine le_trans ?_ sc.hthi
  rw [Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

end MomentBounds

/-- The active secondary moduli may exceed the short prime. Their prime
factors are required to avoid the short support. -/
structure MomentSupport (I T : Finset ℕ) (Q R L W : ℕ) : Prop where
  hQ : 1 ≤ Q
  hR : 1 ≤ R
  hW : L < W
  short : ∀ i ∈ I, Nat.Prime i ∧ 3*Q < i ∧ ∀ s ∈ T, Nat.Coprime i s
  secondary : ∀ s ∈ T, s ∈ Icc R (4*R) ∧ Odd s ∧ ∀ p : ℕ, p.Prime → p ∣ s → W ≤ p

namespace MomentSupport

variable {I T : Finset ℕ} {Q R L W : ℕ}

lemma mod_pos {q : ℕ} (hq : q ∈ RChenETwo.qWindow Q) : 0 < q := S2Good.mod_pos hq

lemma secondary_only (g : MomentSupport I T Q R L W) : S2Good ∅ T Q R L W :=
  ⟨g.hQ, g.hR, g.hW, by simp, g.secondary⟩

lemma sec_pos (g : MomentSupport I T Q R L W) {s : ℕ} (hs : s ∈ T) : 0 < s :=
  g.secondary_only.sec_pos hs

lemma short_main (g : MomentSupport I T Q R L W) {q : ℕ} (hq : q ∈ RChenETwo.qWindow Q)
    (i : ℕ) (hi : i ∈ I) : Nat.Coprime i q :=
  (g.short i hi).1.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (mod_pos hq) ((mem_Icc.mp (mem_filter.mp hq).1).2.trans_lt
      (g.short i hi).2.1))

lemma short_both (g : MomentSupport I T Q R L W) {q s : ℕ} (hq : q ∈ RChenETwo.qWindow Q)
    (hs : s ∈ T) (i : ℕ) (hi : i ∈ I) : Nat.Coprime i (q*s) :=
  Nat.coprime_mul_iff_right.mpr ⟨g.short_main hq i hi, (g.short i hi).2.2 s hs⟩

end MomentSupport

lemma MomentBounds.support {x Y : ℝ} {M N Q R S L W : ℕ} {I T : Finset ℕ}
    (sc : MomentBounds x Y M N Q R S) (hl : L < W)
    (hi : ∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N)
    (hT : T ⊆ bulkT R S) (hc : ∀ i ∈ I, ∀ t ∈ T, Nat.Coprime i t)
    (hr : ∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p) :
    MomentSupport I T Q (R*S) L W := by
  refine ⟨sc.hq, sc.tpos, hl, ?_, ?_⟩
  · exact fun i h => ⟨(hi i h).1, sc.hq_lt.trans (hi i h).2.1, hc i h⟩
  · intro s h
    obtain ⟨hs,hs'⟩ := mem_filter.mp (hT h)
    exact ⟨hs,hs',hr s h⟩

end ChenTriangle

end PartDispMoments

section PartEOneScale

namespace ChenTriangle

/-- Combine the two product inequalities of the triply factorable range. -/
theorem shortProduct_le {x N R S : ℝ} (hx : 1 ≤ x)
    (hN : 0 ≤ N) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (h₁ : N^2*R^2*S ≤ x) (h₂ : N^2*R^2*S^5 ≤ x^2) :
    N*(R*S) ≤ x^(5/8:ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
  calc
    (N*(R*S))^8 = (N^2*R^2*S)^3*(N^2*R^2*S^5) := by ring
    _ ≤ x^3*x^2 := by gcongr
    _ = x^5 := by ring
    _ = (x^(5/8:ℝ))^8 := by
      rw [← Real.rpow_mul_natCast (zero_le_one.trans hx), show (5/8:ℝ)*(8:ℕ) = 5 by norm_num]
      simp

private lemma div_rpow_bound {x a b N Z : ℝ} (hx : 1 ≤ x) (hZ : 0 ≤ Z)
    (hN : x^b ≤ N) (hZN : N*Z ≤ x^a) :
    Z ≤ x^(a-b) := by
  rw [Real.rpow_sub (zero_lt_one.trans_le hx)]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _)).mpr (by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hN hZ).trans hZN)

lemma secondary_sq_le {x N T : ℝ} (hx : 1 ≤ x) (hT : 0 ≤ T)
    (hN : x^(2/7:ℝ) ≤ N) (hNT : N*T ≤ x^(5/8:ℝ)) :
    T^2 ≤ x^(19/28:ℝ) := by
  have h := div_rpow_bound hx hT hN hNT
  have hp := pow_le_pow_left₀ hT h 2
  refine hp.trans_eq ?_
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hx)]
  norm_num

private lemma saving_from_product {x z N M a : ℝ} (hx : 1 ≤ x)
    (hM : 0 < M) (hNM : x/3 ≤ N*M) (ha : z*N ≤ x^a) :
    z/M ≤ 3*x^(a-1) := by
  have hx0 := zero_lt_one.trans_le hx
  have hN : 0 < N := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity : 0 < x/3) hNM) hM.le
  calc
    _ = z*N/(N*M) := by field_simp
    _ ≤ x^a/(N*M) := div_le_div_of_nonneg_right ha (by positivity)
    _ ≤ x^a/(x/3) := div_le_div_of_nonneg_left (by positivity) (by positivity) hNM
    _ = 3*x^(a-1) := by
      rw [Real.rpow_sub hx0, Real.rpow_one]
      ring

/-- The mixed frequency has a fixed margin throughout the three-prime range. -/
lemma firstFrequency_ratio_le {x N M T : ℝ} (hx : 1 ≤ x)
    (hN : 0 ≤ N) (hM : 0 < M) (hT : 0 ≤ T)
    (hNhi : N ≤ x^(3/7:ℝ)) (hNM : x/3 ≤ N*M) (hNT : N*T ≤ x^(5/8:ℝ)) :
    T*Real.sqrt N/M ≤ 3*x^(-(9/56:ℝ)) := by
  have hs : Real.sqrt N ≤ x^(3/14:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← show (3/7:ℝ)*(1/2) = 3/14 by norm_num,
      Real.rpow_mul (zero_le_one.trans hx)]
    exact Real.rpow_le_rpow hN hNhi (by norm_num)
  have h : T*Real.sqrt N*N ≤ x^(47/56:ℝ) := by
    rw [show T*Real.sqrt N*N = (N*T)*Real.sqrt N by ring,
      show (47/56:ℝ) = 5/8+3/14 by norm_num, Real.rpow_add (zero_lt_one.trans_le hx)]
    gcongr
  convert saving_from_product hx hM hNM h using 2
  norm_num

/-- The first Poisson cutoff is small relative to the short variable. -/
lemma oneFrequency_ratio_le {x N M Q T Y : ℝ} (hx : 1 ≤ x)
    (hM : 0 < M) (hQ : 0 ≤ Q) (hT : 0 ≤ T) (hY : 0 ≤ Y)
    (hQN : Q ≤ N) (hNM : x/3 ≤ N*M) (hNT : N*T ≤ x^(5/8:ℝ)) :
    Y*Q*T/M ≤ (3*Y*x^(-(3/8:ℝ)))*N := by
  have hN0 := hQ.trans hQN
  have h := saving_from_product hx hM hNM (z := T) (by simpa [mul_comm] using hNT)
  have he : (5/8:ℝ)-1 = -(3/8:ℝ) := by norm_num
  rw [he] at h
  calc
    _ = Y*Q*(T/M) := by ring
    _ ≤ Y*N*(3*x^(-(3/8:ℝ))) := by gcongr
    _ = _ := by ring

/-- The second Poisson cutoff also lies strictly below the short variable
as soon as the real cutoff multiplier is a sufficiently small power. -/
lemma twoFrequency_ratio_le {x N M Q T Y : ℝ} (hx : 1 ≤ x)
    (hM : 0 < M) (hQ : 0 ≤ Q) (hT : 0 ≤ T) (hY : 0 ≤ Y)
    (hQN : Q ≤ N) (hNM : x/3 ≤ N*M) (hN : x^(2/7:ℝ) ≤ N)
    (hNT : N*T ≤ x^(5/8:ℝ)) :
    Y*Q*T^2/M ≤ (3*Y*x^(-(1/28:ℝ)))*N := by
  have hnT : N*T^2 ≤ x^(27/28:ℝ) := by
    have h := div_rpow_bound hx hT hN hNT
    rw [show N*T^2 = (N*T)*T by ring,
      show (27/28:ℝ) = (5/8)+(5/8-2/7) by norm_num, Real.rpow_add (zero_lt_one.trans_le hx)]
    gcongr
  have hN0 := hQ.trans hQN
  have h := saving_from_product hx hM hNM (z := T^2) (by simpa [mul_comm] using hnT)
  have he : (27/28:ℝ)-1 = -(1/28:ℝ) := by norm_num
  rw [he] at h
  calc
    _ = Y*Q*(T^2/M) := by ring
    _ ≤ Y*N*(3*x^(-(1/28:ℝ))) := by gcongr
    _ = _ := by ring

end ChenTriangle

end PartEOneScale

section PartEOneGeometry

open Filter TwinSwitch.RChenDisp

namespace ChenTriangle

/-- The size constraints of the first two moments and their cutoffs hold
throughout the three-prime range, with room for dyadic endpoint factors. -/
theorem eventually_momentBounds {margin : ℝ} (hmarg : 0 < margin) :
    ∀ᶠ x : ℝ in atTop, ∀ {Y : ℝ} {M N Q R S : ℕ},
      1 ≤ M → 1 ≤ N → 1 ≤ Q → 1 ≤ R → 1 ≤ S →
      x^(28/100:ℝ)/2 ≤ (N:ℝ) → (N:ℝ) ≤ 2*x^(44/100:ℝ) →
      (Q:ℝ) ≤ 2*(N:ℝ)*x^(-margin) → x/3 ≤ (N:ℝ)*M →
      (N:ℝ)*((R*S:ℕ):ℝ) ≤ 8*x^(5/8:ℝ) → 1 ≤ Y → Y ≤ x^(1/100:ℝ) →
      MomentBounds x Y M N Q R S ∧
        ((R*S:ℕ):ℝ)*Real.sqrt (N:ℝ)/M ≤ 3*x^(-(1/20:ℝ)) ∧
        4*truncationTwo Y M Q R S < N := by
  let ε := min margin (1/100:ℝ)
  have hε : 0 < ε := lt_min hmarg (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop hε).eventually
    (eventually_ge_atTop (4096:ℝ))] with x hx hlarge
  intro Y M N Q R S hM hN hQ hR hS hnlo hnhi hq hNM hnt hY hY'
  have hx0 := zero_lt_one.trans_le hx
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  let T := ((R*S:ℕ):ℝ)
  have hT : 0 < T := by
    dsimp [T]
    exact_mod_cast (Nat.mul_pos hR hS)
  have hc (a : ℝ) (ha : ε ≤ a) : (4096:ℝ) ≤ x^a :=
    hlarge.trans (Real.rpow_le_rpow_of_exponent_le hx ha)
  have absorb {a b c : ℝ} (hh : c ≤ 4096) (hab : ε ≤ b-a) :
      c*x^a ≤ x^b := by
    rw [show b = (b-a)+a by ring, Real.rpow_add hx0]
    exact mul_le_mul_of_nonneg_right (hh.trans (hc _ hab)) (by positivity)
  have hqN : 3*Q < N := by
    have hcM := hc margin (min_le_left _ _)
    rw [Real.rpow_neg hx0.le] at hq
    have harg : (6:ℝ)*((N:ℝ)*(x^margin)⁻¹) < N := by
      rw [← mul_assoc, ← div_eq_mul_inv]
      apply (div_lt_iff₀ (Real.rpow_pos_of_pos hx0 _)).mpr
      have h6 : (6:ℝ) < x^margin := lt_of_lt_of_le (by norm_num) hcM
      simpa [mul_comm] using mul_lt_mul_of_pos_left h6 hN0
    exact_mod_cast (show 3*(Q:ℝ) < N by
      calc
        _ ≤ 3*(2*(N:ℝ)*(x^margin)⁻¹) := by gcongr
        _ = _ := by ring
        _ < _ := harg)
  have hQN : (Q:ℝ) ≤ N := by exact_mod_cast (show Q ≤ N by omega)
  have hTb : T ≤ 16*x^(69/200:ℝ) := by
    have he : x^(28/100:ℝ)*T ≤ 16*x^(5/8:ℝ) := by
      have h := mul_le_mul_of_nonneg_right hnlo hT.le
      have h' : (N:ℝ)*T ≤ 8*x^(5/8:ℝ) := hnt
      linarith only [h,h']
    rw [show (69/200:ℝ) = 5/8-28/100 by norm_num, Real.rpow_sub hx0, ← mul_div_assoc]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hx0 _)).mpr (by simpa [mul_comm] using he)
  have hMb : x^(56/100:ℝ) ≤ 6*(M:ℝ) := by
    have h : x ≤ 6*(M:ℝ)*x^(44/100:ℝ) := by
      have h' := mul_le_mul_of_nonneg_right hnhi hM0.le
      linarith only [h',hNM]
    rw [show (56/100:ℝ) = 1-44/100 by norm_num, Real.rpow_sub hx0, Real.rpow_one]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)).mpr h
  have hNhM : N ≤ M := by
    exact_mod_cast (show (N:ℝ) ≤ M by
      have h := absorb (a:=44/100) (b:=56/100) (c:=12) (by norm_num)
        ((min_le_right _ _).trans (by norm_num))
      linarith only [hnhi,h,hMb])
  have hThM : 4*(R*S) ≤ M := by
    have ht : 4*T ≤ M := by
      have h := absorb (a:=69/200) (b:=56/100) (c:=384) (by norm_num)
        ((min_le_right _ _).trans (by norm_num))
      linarith only [hTb,h,hMb]
    dsimp [T] at ht
    exact_mod_cast ht
  have hNx : (N:ℝ) ≤ x := by
    rw [← Real.rpow_one x]
    exact hnhi.trans (absorb (by norm_num) ((min_le_right _ _).trans (by norm_num)))
  have hTsq : 16*T^2 ≤ x := by
    have hp := pow_le_pow_left₀ hT.le hTb 2
    rw [mul_pow, ← Real.rpow_mul_natCast hx0.le] at hp
    norm_num at hp
    have hb := absorb (a:=69/100) (b:=1) (c:=4096) (by norm_num)
      ((min_le_right _ _).trans (by norm_num))
    rw [Real.rpow_one] at hb
    linarith only [hp,hb]
  have hMbig : x^(1/20:ℝ) ≤ M := by
    have h := absorb (a:=1/20) (b:=56/100) (c:=6) (by norm_num)
      ((min_le_right _ _).trans (by norm_num))
    linarith only [h,hMb]
  have hratio {z a c : ℝ} (hz : 0 ≤ z) (hh : (N:ℝ)*z ≤ c*x^a) :
      z/(M:ℝ) ≤ (3*c)*x^(a-1) := by
    calc
      _ = (N:ℝ)*z/((N:ℝ)*M) := by field_simp
      _ ≤ (c*x^a)/((N:ℝ)*M) := div_le_div_of_nonneg_right hh (by positivity)
      _ ≤ (c*x^a)/(x/3) :=
        div_le_div_of_nonneg_left ((mul_nonneg hN0.le hz).trans hh) (by positivity) hNM
      _ = _ := by rw [Real.rpow_sub hx0, Real.rpow_one]; ring
  have hCut {z a c : ℝ} (hz : 0 ≤ z) (hca : 0 ≤ c) (hh : (N:ℝ)*z ≤ c*x^a)
      (hconst : 24*c ≤ 4096) (hexp : (1/100:ℝ) ≤ 1-(a+1/100)) :
      4*(Y*(Q:ℝ)*z/(M:ℝ)) < N := by
    have hu : 4*(Y*(Q:ℝ)*z/(M:ℝ)) ≤ (12*c*x^(a-1+1/100))*(N:ℝ) := by
      calc
        _ = 4*Y*(Q:ℝ)*(z/M) := by ring
        _ ≤ 4*x^(1/100:ℝ)*(N:ℝ)*((3*c)*x^(a-1)) := by gcongr; exact hratio hz hh
        _ = _ := by rw [Real.rpow_add hx0]; ring
    have hb := absorb (a:=a-1+1/100) (b:=0) hconst
      ((min_le_right _ _).trans (by linarith only [hexp]))
    rw [Real.rpow_zero] at hb
    refine hu.trans_lt ?_
    have hb' : 12*c*x^(a-1+1/100) < 1 := by linarith only [hb]
    simpa using (mul_lt_mul_of_pos_right hb' hN0)
  have hH₁ : 4*truncationOne Y M Q R S < N := by
    have hf : (truncationOne Y M Q R S:ℝ) ≤ Y*(Q:ℝ)*T/M := by
      apply Nat.floor_le
      positivity
    exact_mod_cast (show 4*(truncationOne Y M Q R S:ℝ) < N from
      (mul_le_mul_of_nonneg_left hf (by norm_num)).trans_lt
        (hCut hT.le (by norm_num) hnt (by norm_num) (by norm_num)))
  have ht2 : (N:ℝ)*T^2 ≤ 128*x^(97/100:ℝ) := by
    calc
      _ = ((N:ℝ)*T)*T := by ring
      _ ≤ (8*x^(5/8:ℝ))*(16*x^(69/200:ℝ)) := mul_le_mul hnt hTb hT.le (by positivity)
      _ = _ := by
        rw [show (97/100:ℝ) = 5/8+69/200 by norm_num, Real.rpow_add hx0]
        ring
  have hH₂ : 4*truncationTwo Y M Q R S < N := by
    have hf : (truncationTwo Y M Q R S:ℝ) ≤ Y*(Q:ℝ)*T^2/M := by
      apply Nat.floor_le
      positivity
    exact_mod_cast (show 4*(truncationTwo Y M Q R S:ℝ) < N from
      (mul_le_mul_of_nonneg_left hf (by norm_num)).trans_lt
        (hCut (sq_nonneg T) (by norm_num) ht2 (by norm_num) (by norm_num)))
  have hE : T*Real.sqrt (N:ℝ)/(M:ℝ) ≤ 3*x^(-(1/20:ℝ)) := by
    have hs : Real.sqrt (N:ℝ) ≤ 2*x^(22/100:ℝ) := by
      rw [Real.sqrt_eq_rpow, ← show (44/100:ℝ)*(1/2) = 22/100 by norm_num,
        Real.rpow_mul hx0.le]
      calc
        _ ≤ (2*x^(44/100:ℝ))^(1/2:ℝ) := Real.rpow_le_rpow hN0.le hnhi (by norm_num)
        _ = 2^(1/2:ℝ)*(x^(44/100:ℝ))^(1/2:ℝ) := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ _ := by gcongr; exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    have h : (N:ℝ)*(T*Real.sqrt (N:ℝ)) ≤ 16*x^(169/200:ℝ) := by
      calc
        _ = ((N:ℝ)*T)*Real.sqrt (N:ℝ) := by ring
        _ ≤ (8*x^(5/8:ℝ))*(2*x^(22/100:ℝ)) := mul_le_mul hnt hs (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by
          rw [show (169/200:ℝ) = 5/8+22/100 by norm_num, Real.rpow_add hx0]
          ring
    refine (hratio (mul_nonneg hT.le (Real.sqrt_nonneg _)) h).trans ?_
    rw [show (169/200:ℝ)-1 = -(31/200:ℝ) by norm_num]
    have hf := absorb (a:= -(31/200)) (b:= -(1/20)) (c:=16) (by norm_num)
      ((min_le_right _ _).trans (by norm_num))
    linarith only [hf]
  refine ⟨⟨hQ,hM,hR,hS,hqN,hNhM,hThM,hNx,hTsq,hH₁,?_,hMbig⟩,hE,hH₂⟩
  have hfloor : Y*(Q:ℝ)*T/M < (truncationOne Y M Q R S:ℝ)+1 := Nat.lt_floor_add_one _
  have hfloor' := (div_lt_iff₀ hM0).mp hfloor
  refine (div_le_div_iff₀ (by positivity) (zero_lt_one.trans_le hY)).mpr ?_
  linarith only [hfloor']

end ChenTriangle

end PartEOneGeometry

section PartDispMainShape

open Filter TwinSwitch.RChenDisp Finset
open scoped Classical

namespace ChenTriangle

lemma TripleShape.short_product {margin t q r s : ℝ}
    (h : TripleShape margin t q r s) (hm : 0 ≤ margin) :
    t+r+s ≤ 5/8 := by
  linarith only [h.diagonal,h.offDiagonal,hm]

lemma TripleShape.mod_product {margin t q r s : ℝ}
    (h : TripleShape margin t q r s) (hm : 0 ≤ margin) :
    q+r+s ≤ 5/8 := by
  linarith only [h.short_product hm,h.short,hm]

/-- Uniform consequences for one dyadic box, including the input to the
short-prime Siegel–Walfisz estimate. -/
theorem eventually_moments_shape {margin : ℝ} (hm : 0 < margin) (hm' : margin ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ {t q r s : ℝ} {M N Q R S : ℕ},
      28/100 ≤ t → t ≤ 44/100 → TripleShape margin t q r s →
      x^t/2 ≤ (N:ℝ) → (N:ℝ) ≤ 2*x^t → x/3 ≤ (N:ℝ)*M →
      1 ≤ Q → (Q:ℝ) ≤ 2*x^q → 1 ≤ R → (R:ℝ) ≤ 2*x^r → 1 ≤ S → (S:ℝ) ≤ 2*x^s →
      MomentBounds x (dispY x margin) M N Q R S ∧
        ((R*S:ℕ):ℝ)*Real.sqrt (N:ℝ)/M ≤ 3*x^(-(1/20:ℝ)) ∧
        4*truncationTwo (dispY x margin) M Q R S < N ∧
        x^(1/4:ℝ) ≤ N ∧ 8*(Q:ℝ)*R*S ≤ x := by
  filter_upwards [eventually_momentBounds (half_pos hm), eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/100)).eventually
      (eventually_ge_atTop (64:ℝ)),
    (tendsto_rpow_atTop (half_pos hm)).eventually
      (eventually_ge_atTop (2:ℝ))] with x hsc hx hx' h2
  intro t q r s M N Q R S ht ht' h hn hn' hprod hQ hq hR hr hS hs
  have hx0 := zero_lt_one.trans_le hx
  have hNlo : x^(28/100:ℝ)/2 ≤ (N:ℝ) :=
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx ht) (by norm_num)).trans hn
  have hNhi : (N:ℝ) ≤ 2*x^(44/100:ℝ) :=
    hn'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ht') (by norm_num))
  have hN : 1 ≤ N := by
    have hpos : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast hpos
  have hM : 1 ≤ M := by
    have hpos := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hprod) (Nat.cast_nonneg N)
    exact_mod_cast hpos
  have hQ' : (Q:ℝ) ≤ 2*N*x^(-(margin/2)) := by
    calc
      _ ≤ 2*x^q := hq
      _ ≤ x^(margin/2)*x^q := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ x^(t + -(margin/2)) := by
        rw [← Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [h.short])
      _ = x^t*x^(-(margin/2)) := Real.rpow_add hx0 _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hn]) (by positivity)
  have hT : (N:ℝ)*((R*S:ℕ):ℝ) ≤ 8*x^(5/8:ℝ) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (2*x^t)*(2*x^r*(2*x^s)) := by gcongr
      _ = 8*x^(t+r+s) := by rw [Real.rpow_add hx0, Real.rpow_add hx0]; ring
      _ ≤ _ := mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hx
        (h.short_product hm.le)) (by positivity) (by norm_num)
  have hY : 1 ≤ dispY x margin := Real.one_le_rpow hx (by positivity)
  have hY' : dispY x margin ≤ x^(1/100:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  obtain ⟨h₁,h₂,h₃⟩ := hsc hM hN hQ hR hS hNlo hNhi hQ' hprod hT hY hY'
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · refine le_trans ?_ hNlo
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ x^(1/4:ℝ)*x^(3/100:ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith only [hx']) (by positivity)
      _ = x^(28/100:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  · calc
      _ ≤ 8*(2*x^q)*(2*x^r)*(2*x^s) := by gcongr
      _ = 64*x^q*x^r*x^s := by ring
      _ ≤ x^(3/100:ℝ)*x^q*x^r*x^s := by gcongr
      _ = x^(3/100+q+r+s) := by rw [← Real.rpow_add hx0,← Real.rpow_add hx0,← Real.rpow_add hx0]
      _ ≤ x^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith [h.mod_product hm.le])
      _ = x := Real.rpow_one _

end ChenTriangle

end PartDispMainShape

section PartDispMomentsRows

open Finset TwinSwitch TwinSwitch.RChenDisp SwitchSqrt
open scoped Classical ComplexConjugate

namespace ChenTriangle

noncomputable section

namespace MomentSupport

variable {I T : Finset ℕ} {Q R L W : ℕ}

lemma projected (g : MomentSupport I T Q R L W) {q r s i m : ℕ}
    (hq : q ∈ RChenETwo.qWindow Q) (hs : s ∈ T) (hi : i ∈ I) (hmi : m*i ≡ 2 [MOD q*r]) :
    conj (dispLow I L (q*s) m) =
      if Nat.Coprime m s then s2Coeff I L q s i else 0 := by
  have hq0 := mod_pos hq
  let : NeZero q := ⟨hq0.ne'⟩
  let : NeZero (q*s) := ⟨(Nat.mul_pos hq0 (g.sec_pos hs)).ne'⟩
  have hodd := (mem_filter.mp hq).2.2
  have hmq : (m : ZMod q) * (i : ZMod q) = (2 : ZMod q) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmi.of_dvd (dvd_mul_right q r))
  have hut : IsUnit (2 : ZMod q) :=
    (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr hodd)
  have hum : IsUnit (m : ZMod q) := isUnit_of_mul_isUnit_left (hmq.symm ▸ hut)
  have hmc : Nat.Coprime m q := (ZMod.isUnit_iff_coprime _ _).mp hum
  have he : (2 : ZMod q) * (m : ZMod q)⁻¹ = (i : ZMod q) := by
    rw [← hmq,mul_comm (m : ZMod q),mul_assoc,ZMod.mul_inv_of_unit _ hum,mul_one]
  rw [dispLow_eq]
  split_ifs with hm
  · have hc : Nat.Coprime m (q*s) := Nat.coprime_mul_iff_right.mpr ⟨hmc,hm⟩
    have hu : IsUnit (i : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr (g.short_main hq i hi)
    rw [lowRow_changeLevel I (dvd_mul_right q s) (g.secondary_only.conductor hq hs)
      (hodd.mul (g.secondary s hs).2.1) (g.short_both hq hs) hc,
      lowRow_eq_lowClass_mul I L m hodd hmc, he, ← classPartial_eq_lowClass I L hu,
      s2Coeff,proj_eq,map_mul,map_div₀,map_natCast,map_natCast]
  · have hn : ¬ Nat.Coprime m (q*s) := fun h => hm (Nat.coprime_mul_iff_right.mp h).2
    rw [lowRow_eq_zero_of_not_coprime I L m hn,map_zero]

end MomentSupport

lemma mixedTwo_eq_coprime {I T : Finset ℕ} {Q R L W : ℕ} (g : MomentSupport I T Q R L W)
    (β : ℕ → ℂ) (M : ℕ) :
    mixedTwo I T β Q M L =
      s2Functional I T β Q L (fun q r s i => s2Progression M q r s i - s2Bad M q r s i) := by
  classical
  unfold mixedTwo s2Functional
  refine sum_congr rfl ?_
  intro q hq
  congr 1
  simp_rw [lin_comb_expand,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro r _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro s hs
  simp only [countRow,card_eq_sum_indicators, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  simp only [s2Progression,s2Bad,sum_filter,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro m _
  by_cases hmi : m*i ≡ 2 [MOD q*r]
  · rw [g.projected hq hs hi hmi]
    change m*i % (q*r) = 2 % (q*r) at hmi
    by_cases hc : Nat.Coprime m s
    · rw [ite_eq_left hc]
      simp [hmi,hc,Nat.ModEq]
      ring
    · rw [ite_eq_right hc]
      simp [hmi,hc,Nat.ModEq]
  · change ¬ m*i % (q*r) = 2 % (q*r) at hmi
    simp [hmi,Nat.ModEq]

private lemma frequency_order (I T : Finset ℕ) (Q H L : ℕ)
    (A : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℂ)
    (hz : ∀ q, 2*q < Q → ∀ r s i f j h, A q r s i f j h = 0) :
    (∑ q ∈ RChenETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I,
      ∑ f ∈ (Icc 1 L).filter (fun f => f ∣ q), ∑ j ∈ I,
      ∑ h ∈ firstFrequencyIndices H, A q r s i f j h) =
    ∑ f ∈ Icc 1 L, ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ T, ∑ s ∈ T,
      ∑ h ∈ firstFrequencyIndices H,
      ∑ q ∈ (Icc 1 (3*Q)).filter (fun q => Odd q ∧ f ∣ q), A q r s i f j h := by
  let J := firstFrequencyIndices H
  let F := fun q : ℕ => (Icc 1 L).filter (fun f => f ∣ q)
  have h₁ (q : ℕ) :
      (∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I, ∑ f ∈ F q, ∑ j ∈ I, ∑ h ∈ J, A q r s i f j h) =
      ∑ f ∈ F q, ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ T, ∑ s ∈ T, ∑ h ∈ J, A q r s i f j h := by
    calc
      _ = ∑ f ∈ F q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I, ∑ j ∈ I, ∑ h ∈ J,
          A q r s i f j h := by
        simpa only [sum_product] using
          (sum_comm (s := T ×ˢ T ×ˢ I) (t := F q)
            (f := fun a f => ∑ j ∈ I, ∑ h ∈ J, A q a.1 a.2.1 a.2.2 f j h))
      _ = _ := by
        refine sum_congr rfl ?_
        intro f _
        simpa only [sum_product] using
          (sum_comm (s := T ×ˢ T) (t := I ×ˢ I)
            (f := fun a b => ∑ h ∈ J, A q a.1 a.2 b.1 f b.2 h))
  change (∑ q ∈ RChenETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I,
    ∑ f ∈ F q, ∑ j ∈ I, ∑ h ∈ J, A q r s i f j h) = _
  simp_rw [h₁]
  unfold F
  conv_lhs =>
    arg 2; ext q; rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro f _
  rw [← sum_filter]
  let Qf := (RChenETwo.qWindow Q).filter (fun q => f ∣ q)
  let Df := (Icc 1 (3*Q)).filter (fun q => Odd q ∧ f ∣ q)
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ T, ∑ s ∈ T, ∑ h ∈ J, ∑ q ∈ Qf,
        A q r s i f j h := by
      simpa only [sum_product] using (sum_comm (s := Qf) (t := I ×ˢ I ×ˢ T ×ˢ T ×ˢ J)
        (f := fun q a => A q a.2.2.1 a.2.2.2.1 a.1 f a.2.1 a.2.2.2.2))
    _ = _ := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun h _ => ?_
      have hsub : Qf ⊆ Df := by
        intro q hq
        obtain ⟨hq,hf⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.2,hf⟩
      apply sum_subset hsub
      intro q hq hq'
      apply hz
      by_contra! hn
      obtain ⟨hqq,hodd,hf⟩ := mem_filter.mp hq
      exact hq' (mem_filter.mpr ⟨mem_filter.mpr ⟨hqq,hn,hodd⟩,hf⟩)

private lemma local_sum (I : Finset ℕ) (β : ℕ → ℂ) (Q M q r s i H L : ℕ)
    (hq : 0 < q) (hi : Nat.Coprime i q) (hI : ∀ j ∈ I, Nat.Coprime j q) :
    bumpC ((q : ℝ)/Q) * (β r * conj (β s) * (s2Coeff I L q s i * s2Freq M H q r s i)) =
      ∑ f ∈ (Icc 1 L).filter (fun f => f ∣ q), ∑ j ∈ I, ∑ h ∈ firstFrequencyIndices H,
        s2Summand β Q M q r s i f j h := by
  rw [s2Coeff_expansion I L q s i hq hi hI]
  simp only [mul_sum, sum_mul]
  simp only [s2Freq, mul_sum]
  refine sum_congr rfl fun f _ => sum_congr rfl fun j _ => sum_congr rfl fun h _ => ?_
  simp only [s2Summand,firstFrequencyWeightRaw,bumpC,mul_zero,zero_div,eC_zero,mul_one]
  ring

theorem s2_firstFrequency_coprime {I T : Finset ℕ} {Q R L W : ℕ} (g : MomentSupport I T Q R L W)
    (β : ℕ → ℂ) (M H : ℕ) :
    s2Functional I T β Q L (s2Freq M H) = firstFrequency I T β Q M H L 0 := by
  have hz (q : ℕ) (hq : 2*q < Q) (r s i f j : ℕ) (h : ℤ) :
      s2Summand β Q M q r s i f j h = 0 := by
    have hQ := g.hQ
    have hle : (q : ℝ)/Q ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 2*(q : ℝ) < Q := by exact_mod_cast hq
      linarith
    simp [s2Summand,firstFrequencyWeightRaw,bumpFun_eq_zero_of_le hle]
  refine Eq.trans ?_ ((frequency_order I T Q H L (s2Summand β Q M) hz).trans ?_)
  · unfold s2Functional
    simp only [mul_sum]
    refine sum_congr rfl fun q hq => sum_congr rfl fun r _ =>
      sum_congr rfl fun s _ => sum_congr rfl fun i hi => ?_
    exact local_sum I β Q M q r s i H L (MomentSupport.mod_pos hq) (g.short_main hq i hi) (g.short_main hq)
  · simp only [firstFrequency,mul_sum,s2Summand,mul_assoc]

/-- Exact mixed-term identity. The bad set records the second modulus
sharing a factor with the long variable. -/
theorem mixedTwo_identity_coprime {I T : Finset ℕ} {Q R L W : ℕ}
    (g : MomentSupport I T Q R L W) (β : ℕ → ℂ) (M H : ℕ) :
    mixedTwo I T β Q M L =
      zeroTwo I T β Q M L + (M : ℂ) * firstFrequency I T β Q M H L 0 +
        s2Functional I T β Q L (s2Tail M H) - s2Functional I T β Q L (s2Bad M) := by
  rw [mixedTwo_eq_coprime g,← s2_firstFrequency_coprime g,← s2_zero_functional]
  simp only [s2Functional,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_
  unfold s2Tail
  ring

end

end ChenTriangle

end PartDispMomentsRows

section PartDispMomentsNorm

open Finset TwinSwitch TwinSwitch.RChenDisp SwitchSqrt
open scoped Classical ComplexConjugate

namespace ChenTriangle

noncomputable section

namespace MomentSupport

variable {I T : Finset ℕ} {Q R L W : ℕ}

lemma coeff_bound (g : MomentSupport I T Q R L W)
    {Y : ℝ} {q s i : ℕ} (hq : q ∈ RChenETwo.qWindow Q) (hs : s ∈ T) (hi : i ∈ I)
    (hφ : (q : ℝ)*s / ((q*s).totient : ℝ) ≤ Y) :
    ‖s2Coeff I L q s i‖ ≤ 2 * I.card * (L : ℝ)^2 * Y / ((Q : ℝ)*R) := by
  refine (norm_s2Coeff_le I L q s i (mod_pos hq) (g.short_main hq i hi) (g.short_main hq)).trans ?_
  have hQ := g.hQ
  have hR := g.hR
  have hφp : (0 : ℝ) < (q*s).totient :=
    by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos (mod_pos hq) (g.sec_pos hs))
  rw [div_le_div_iff₀ hφp (by positivity)]
  calc
    _ ≤ (I.card : ℝ)*L^2 * (2*q*s) :=
      mul_le_mul_of_nonneg_left (g.secondary_only.low_size hq hs) (by positivity)
    _ = 2 * I.card * (L : ℝ)^2 * ((q : ℝ)*s) := by ring
    _ ≤ 2 * I.card * (L : ℝ)^2 * (Y * (q*s).totient) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hφp).mp hφ) (by positivity)
    _ = _ := by ring

end MomentSupport

theorem s2Functional_bound_coprime {I T : Finset ℕ} {Q R L W : ℕ} (g : MomentSupport I T Q R L W)
    (β : ℕ → ℂ) {B Y : ℝ} (hB : 0 ≤ B) (_hY : 0 ≤ Y)
    (hβ : ∀ r ∈ T, ‖β r‖ ≤ B)
    (hφ : ∀ q ∈ RChenETwo.qWindow Q, ∀ s ∈ T, (q : ℝ)*s / ((q*s).totient : ℝ) ≤ Y)
    (V : ℕ → ℕ → ℕ → ℕ → ℂ) :
    ‖s2Functional I T β Q L V‖ ≤
      B^2 * (2 * I.card * (L : ℝ)^2 * Y / ((Q : ℝ)*R)) * s2Norm I T Q V := by
  simp only [s2Functional,s2Norm,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  simp only [norm_mul,Complex.norm_conj]
  refine (mul_le_of_le_one_left (by positivity) (s2_bump_norm _)).trans ?_
  rw [← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul (hβ r hr) (hβ s hs) (norm_nonneg _) hB)
    (g.coeff_bound hq hs hi (hφ q hq s hs)) (norm_nonneg _) (by positivity)) (norm_nonneg _)

theorem s2TailBound_coprime (P : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {I T : Finset ℕ} {Q R L W : ℕ}, MomentSupport I T Q R L W →
      ∀ (M H : ℕ), 1 ≤ M →
        s2Norm I T Q (s2Tail M H) ≤
          48 * (Q : ℝ) * R^2 * I.card * (C * s2Remainder P Q R M H) := by
  obtain ⟨C,hC,hest⟩ := s2_tail_estimate P
  refine ⟨C,hC,?_⟩
  intro I T Q R L W g M H hm
  let E := C * s2Remainder P Q R M H
  have he : 0 ≤ E := by unfold E s2Remainder; positivity
  calc
    _ ≤ ∑ _q ∈ RChenETwo.qWindow Q, ∑ _r ∈ T, ∑ _s ∈ T, ∑ _i ∈ I, E := by
      refine sum_le_sum fun q hq => sum_le_sum fun r hr =>
        sum_le_sum fun s _ => sum_le_sum fun i hi => ?_
      refine (hest _ _ _ _ _ _ (MomentSupport.mod_pos hq) (g.sec_pos hr)
        (g.short_both hq hr i hi) hm).trans ?_
      have hqr := g.secondary_only.high_size hq hr
      unfold E s2Remainder
      rw [← mul_assoc C,Nat.cast_add,Nat.cast_one]
      gcongr
    _ = ((RChenETwo.qWindow Q).card : ℝ) * (T.card * (T.card * (I.card * E))) := by
      simp only [sum_const,nsmul_eq_mul]
    _ ≤ 3 * (Q : ℝ) * (4 * R * (4 * R * (I.card * E))) := by
      have h₁ := s2_card_q Q
      have h₂ := g.secondary_only.card_T
      gcongr
    _ = _ := by unfold E; ring

/-- For fixed i and m the two moduli q and r divide the same nonzero integer.
Roughness saves a factor W on the remaining modulus s. -/
lemma s2Bad_fixed_coprime {I T : Finset ℕ} {Q R L W : ℕ} (g : MomentSupport I T Q R L W)
    {m i K : ℕ} (hi : i ∈ I) (hm : 0 < m)
    (ht : (m*i-2).divisors.card ≤ K) (hu : m.divisors.card ≤ K) :
    (∑ q ∈ RChenETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T,
      if m*i ≡ 2 [MOD q*r] ∧ ¬Nat.Coprime m s then (1 : ℝ) else 0) ≤
        (K : ℝ)^3 * (4*R/W) := by
  let V := RChenETwo.qWindow Q ×ˢ T ×ˢ T
  let A := V.filter (fun p => m*i ≡ 2 [MOD p.1*p.2.1] ∧ ¬ Nat.Coprime m p.2.2)
  let D := (m*i-2).divisors
  let S := T.filter fun s => ¬Nat.Coprime m s
  have hmi : 2 < m*i := by
    have := (g.short i hi).2.1
    have := g.hQ
    exact (show 2 < i by omega).trans_le (Nat.le_mul_of_pos_left _ hm)
  have hsub : A ⊆ D ×ˢ D ×ˢ S := by
    rintro ⟨q,r,s⟩ h
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp h
    have hd : q*r ∣ m*i-2 := (Nat.modEq_iff_dvd' hmi.le).mp h₂.symm
    have hpos : m*i-2 ≠ 0 := by omega
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hd,hpos⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hd,hpos⟩,
        mem_filter.mpr ⟨(mem_product.mp (mem_product.mp h₁).2).2,h₃⟩⟩⟩
  have hS : (S.card : ℝ) ≤ (K : ℝ)*(4*R/W) := g.secondary_only.nonunit hm hu
  have hD : (D.card : ℝ) ≤ K := Nat.cast_le.mpr ht
  calc
    _ = (A.card : ℝ) := by
      symm
      rw [show (A.card : ℝ) = ∑ _a ∈ A, (1 : ℝ) by simp]
      unfold A V
      rw [sum_filter]
      simp only [sum_product]
    _ ≤ ((D ×ˢ D ×ˢ S).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ = (D.card : ℝ)*(D.card*(S.card : ℝ)) := by rw [card_product, card_product]; push_cast; rfl
    _ ≤ (K : ℝ)*(K*((K : ℝ)*(4*R/W))) := by gcongr
    _ = _ := by ring

theorem s2Bad_bound_coprime {I T : Finset ℕ} {Q R L W : ℕ}
    (g : MomentSupport I T Q R L W) (M N K : ℕ)
    (hI : ∀ i ∈ I, i ≤ N) (hK : ∀ n ≤ 3*M*N, n.divisors.card ≤ K) :
    s2Norm I T Q (s2Bad M) ≤ 12 * (M : ℝ) * R * I.card * (K : ℝ)^3 / W := by
  let A := fun (q r s i m : ℕ) =>
    if m*i ≡ 2 [MOD q*r] ∧ ¬ Nat.Coprime m s then (1 : ℝ) else 0
  let J := Icc 1 (3*M)
  calc
    _ ≤ ∑ q ∈ RChenETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I, ∑ m ∈ J, A q r s i m := by
      refine sum_le_sum fun q _ => sum_le_sum fun r _ => sum_le_sum fun s _ =>
        sum_le_sum fun i _ => ?_
      unfold s2Bad A
      rw [← sum_filter]
      exact (norm_sum_le _ _).trans (sum_le_sum fun m _ => s2_bump_norm _)
    _ = ∑ i ∈ I, ∑ m ∈ J, ∑ q ∈ RChenETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, A q r s i m := by
      simpa only [sum_product] using (sum_comm (s := RChenETwo.qWindow Q ×ˢ T ×ˢ T)
        (t := I ×ˢ J) (f := fun p a => A p.1 p.2.1 p.2.2 a.1 a.2))
    _ ≤ ∑ _i ∈ I, ∑ _m ∈ J, (K : ℝ)^3 * (4*R/W) := by
      refine sum_le_sum fun i hi => sum_le_sum fun m hm => ?_
      obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
      have hmi := Nat.mul_le_mul hm2 (hI i hi)
      exact s2Bad_fixed_coprime g hi hm1
        (hK _ ((Nat.sub_le _ _).trans hmi))
        (hK _ ((Nat.le_mul_of_pos_right _ (g.short i hi).1.pos).trans hmi))
    _ = _ := by
      simp only [J,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      push_cast
      ring

lemma zeroTwo_adjust_coprime {I T : Finset ℕ} {Q R L W : ℕ} (g : MomentSupport I T Q R L W)
    (β : ℕ → ℂ) (M : ℕ) :
    zeroTwo I T β Q M L - fixedZero2 I T β Q M L =
      s2Functional I T β Q L (s2Adjustment M) := by
  unfold zeroTwo fixedZero2 s2Functional
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro q hq
  rw [← mul_sub,← sum_sub_distrib]
  apply congrArg (_ * ·)
  refine sum_congr rfl ?_
  intro r _
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro s hs
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (MomentSupport.mod_pos hq)).ne'
  have hφ' : ((q*s).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos (MomentSupport.mod_pos hq) (g.sec_pos hs))).ne'
  by_cases hc : Nat.Coprime r s
  · rw [ite_eq_left hc]
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i _
    simp only [s2Adjustment,s2Zero,s2Coeff,s2Scale,ite_eq_left hc]
    field_simp
  · rw [ite_eq_right hc,sub_zero]
    simp only [mul_sum]
    refine sum_congr rfl ?_
    intro i _
    simp only [s2Adjustment,s2Zero,s2Coeff,s2Scale,ite_eq_right hc,sub_zero,mul_one]
    ring

lemma s2Adjustment_bound_coprime {I T : Finset ℕ} {Q R L W K : ℕ}
    (g : MomentSupport I T Q R L W)
    (hK : ∀ r ∈ T, r.divisors.card ≤ K) (M : ℕ) :
    s2Norm I T Q (s2Adjustment M) ≤
      384 * (M : ℝ) * R * I.card * K / W := by
  let V := (I.card : ℝ) * (4 * (M : ℝ) / ((Q : ℝ)*R)) * (8 * (R : ℝ)*K/W)
  have hV : 0 ≤ V := by unfold V; positivity
  have hQ := g.hQ
  have hR := g.hR
  calc
    _ ≤ ∑ _q ∈ RChenETwo.qWindow Q, ∑ _r ∈ T, V := by
      refine sum_le_sum fun q hq => sum_le_sum fun r hr => ?_
      calc
        _ ≤ ∑ s ∈ T, (I.card : ℝ) * (4 * (M : ℝ)/((Q : ℝ)*R)) *
              ‖1 - s2Scale q r s‖ := by
          refine sum_le_sum ?_
          intro s hs
          calc
            _ ≤ ∑ _i ∈ I, 4*(M : ℝ)/((Q : ℝ)*R)*‖1 - s2Scale q r s‖ := by
              refine sum_le_sum ?_
              intro i _
              rw [s2Adjustment,norm_mul]
              exact mul_le_mul_of_nonneg_right (g.secondary_only.norm_zero M hq hr s i) (norm_nonneg _)
            _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]
        _ ≤ V := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (g.secondary_only.scale_sum hK hq hr) (by positivity)
    _ = ((RChenETwo.qWindow Q).card : ℝ) * (T.card * V) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ 3 * (Q : ℝ) * (4 * R * V) := by
      have h₁ := s2_card_q Q
      have h₂ := g.secondary_only.card_T
      gcongr
    _ = _ := by
      unfold V
      field_simp
      ring

private lemma s2_bound_algebra {B Y I L C K M Q R W F : ℝ}
    (hY : 0 ≤ Y) (hI : 0 ≤ I) (hC : 0 ≤ C) (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hQ : 0 < Q) (hR : 0 < R) (hW : 0 < W) (hF : 0 ≤ F) :
    B^2 * (2 * I * L^2 * Y / (Q*R)) * (384*M*R*I*K/W) +
    B^2 * (2 * I * L^2 * Y / (Q*R)) * (48*Q*R^2*I*(C*F)) +
    B^2 * (2 * I * L^2 * Y / (Q*R)) * (12*M*R*I*K^3/W) ≤
      (792+96*C)*B^2*Y*I^2*L^2*(M/Q*K^3/W + R*F) := by
  have hk : K ≤ K^3 := (pow_one K).symm.le.trans (pow_le_pow_right₀ hK (by norm_num))
  calc
    _ ≤ B^2 * (2 * I * L^2 * Y / (Q*R)) * (384*M*R*I*K^3/W) +
        B^2 * (2 * I * L^2 * Y / (Q*R)) * (48*Q*R^2*I*(C*F)) +
        B^2 * (2 * I * L^2 * Y / (Q*R)) * (12*M*R*I*K^3/W) := by gcongr
    _ = B^2*Y*I^2*L^2*(792*(M/Q*K^3/W) + 96*C*(R*F)) := by
      field_simp
      ring
    _ ≤ B^2*Y*I^2*L^2*((792+96*C)*(M/Q*K^3/W) + (792+96*C)*(R*F)) := by
      gcongr
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by norm_num)
    _ = _ := by ring

/-- The mixed sum with the same coprime zero mode as the two square sums.
The errors account for shared prime factors and for truncation of the Fourier sum. -/
theorem mixedTwo_bound_coprime (P : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {I T : Finset ℕ} {Q R L W : ℕ}, MomentSupport I T Q R L W →
    ∀ (β : ℕ → ℂ) (M N H K : ℕ) (B Y : ℝ), 1 ≤ M → 1 ≤ K → 0 ≤ B → 0 ≤ Y →
    (∀ i ∈ I, i ≤ N) → (∀ r ∈ T, ‖β r‖ ≤ B) →
    (∀ n ≤ max (3*M*N) (12*Q*R), n.divisors.card ≤ K) →
    (∀ q ∈ RChenETwo.qWindow Q, ∀ s ∈ T, (q : ℝ)*s / ((q*s).totient : ℝ) ≤ Y) →
    ‖mixedTwo I T β Q M L - (fixedZero2 I T β Q M L +
      (M : ℂ)*firstFrequency I T β Q M H L 0)‖ ≤
      C * B^2 * Y * (I.card : ℝ)^2 * (L : ℝ)^2 *
         ((M : ℝ)/Q * (K : ℝ)^3/W + R * s2Remainder P Q R M H) := by
  obtain ⟨C,hC,ht⟩ := s2TailBound_coprime P
  refine ⟨792+96*C, by positivity, ?_⟩
  intro I T Q R L W g β M N H K B Y hm hk hb hy hi hβ hK hφ
  have hKr : ∀ r ∈ T, r.divisors.card ≤ K := by
    intro r hr
    have hQ := g.hQ
    exact hK r (((mem_Icc.mp (g.secondary r hr).1).2.trans
      (Nat.mul_le_mul_right R (show 4 ≤ 12*Q by omega))).trans (le_max_right _ _))
  have hV (V : ℕ → ℕ → ℕ → ℕ → ℂ) {A : ℝ} (h : s2Norm I T Q V ≤ A) :
      ‖s2Functional I T β Q L V‖ ≤ B^2 * (2*I.card*(L : ℝ)^2*Y/((Q : ℝ)*R))*A :=
    (s2Functional_bound_coprime g β hb hy hβ hφ V).trans (mul_le_mul_of_nonneg_left h (by positivity))
  have ha := hV _ (s2Adjustment_bound_coprime g hKr M)
  have hd := hV _ (ht g M H hm)
  have he := hV _ (s2Bad_bound_coprime g M N K hi (fun n hn => hK n (hn.trans (le_max_left _ _))))
  have hmix : mixedTwo I T β Q M L - (fixedZero2 I T β Q M L +
      (M : ℂ)*firstFrequency I T β Q M H L 0) =
      s2Functional I T β Q L (s2Adjustment M) + s2Functional I T β Q L (s2Tail M H) -
        s2Functional I T β Q L (s2Bad M) := by
    rw [mixedTwo_identity_coprime g β M H, ← zeroTwo_adjust_coprime g β M]
    ring
  rw [hmix]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ha hd)) he).trans ?_)
  exact s2_bound_algebra hy (by positivity) hC.le (by exact_mod_cast hk) (by positivity)
    (by exact_mod_cast g.hQ) (by exact_mod_cast g.hR)
    (by exact_mod_cast (Nat.zero_le L).trans_lt g.hW) (by unfold s2Remainder; positivity)

end

end ChenTriangle

end PartDispMomentsNorm

section PartDispMain

open Finset Filter TwinSwitch TwinSwitch.RChenDisp SwitchSqrt
open scoped Classical

namespace ChenTriangle

private lemma main_absorb {l M N Q : ℝ} {A d L : ℕ}
    (hm : 0 ≤ M) (hq : 0 < Q) (hl : 1 ≤ l)
    (hc : 48384*((2:ℝ)^d)^2 ≤ l)
    (hL : A + 2*d + 8 ≤ L) :
    4*M/Q*(2*(2*l)^d)^2 * (3024*l^4*N^2/l^L) ≤ M*N^2/Q/l^A := by
  have hpoly : 48384*((2:ℝ)^d)^2 * l^(A+2*d+4) ≤ l^L := by
    calc
      _ ≤ l*l^(A+2*d+4) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = l^(A+2*d+4+1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hl (by omega)
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  rw [← mul_div_assoc]
  rw [div_le_div_iff₀ (show (0:ℝ) < l^L by positivity) (show (0:ℝ)<l^A by positivity)]
  calc
    _ = (M*N^2/Q)*(48384*(2^d:ℝ)^2*l^(A+2*d+4)) := by
      rw [mul_pow 2 l d, pow_add, pow_add, Nat.mul_comm 2 d, pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (by positivity)

/-- Harmonic second-modulus weights and the primitive large sieve retain
arbitrary logarithmic saving in the common variance term. -/
theorem main_power (A B Lpow : ℕ) (hL : A + 2*(2^(B+1)+1) + 8 ≤ Lpow) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {margin Y q t : ℝ} {M N Q R S : ℕ} {I : Finset ℕ} {w : ℕ → ℕ → ℂ},
      MomentBounds x Y M N Q R S → 1/10^8 ≤ margin → q+margin ≤ t →
      x^t/2 ≤ (N:ℝ) → (Q:ℝ) ≤ 2*x^q →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) →
      (∀ r s, ‖w r s‖ ≤ ((r*s).divisors.card:ℝ)^B) →
      ‖commonMain (RChenETwo.splitWeight R S w) M Q R S
          (fun b => (highVariance I ⌊(Real.log x)^Lpow⌋₊ b:ℂ))‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q/(Real.log x)^A := by
  let d := 2^(B+1)+1
  filter_upwards [eventual_main_cut Lpow,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (48384*((2:ℝ)^d)^2))]
    with x hcut hl hc
  intro margin Y q t M N Q R S I w sc hm hqt hn hq hi hw
  let l := Real.log x
  let L := ⌊l^Lpow⌋₊
  have h1 : 1 ≤ L := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ hl)
  have h2 : l^Lpow ≤ 2*L := by
    have hh : l^Lpow < (L:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hh, (show (1:ℝ) ≤ L by exact_mod_cast h1)]
  have hvar := main_variance_le hl (by positivity : 0 < (Real.log x)^Lpow) h1 h2
    sc.hq_lt sc.hnhi (hcut hm hqt hn hq) hi
  have hβ := secondaryMass_divisors w B sc.hr sc.hs hw
  have hT : 0 < ((R*S:ℕ):ℝ) := by exact_mod_cast sc.tpos
  have hT1 : (1:ℝ) ≤ 4*((R*S:ℕ):ℝ) := by
    have h := sc.tpos
    exact_mod_cast (show 1 ≤ 4*(R*S) by omega)
  have hT2 : 4*((R*S:ℕ):ℝ) ≤ x := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using sc.tbound
  have ht := Real.log_nonneg hT1
  have hh : 1 + Real.log (4*((R*S:ℕ):ℝ)) ≤ 2*l := by
    unfold l
    linarith only [hl, Real.log_le_log (by positivity) hT2]
  have hβ' : secondaryMass (RChenETwo.splitWeight R S w) R S ≤ 2*(2*l)^d :=
    hβ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh d) (by norm_num))
  have hβ₀ : 0 ≤ secondaryMass (RChenETwo.splitWeight R S w) R S :=
    sum_nonneg fun _ _ => by positivity
  refine (norm_commonMain_harmonic _ _ sc.hq sc.tpos).trans ?_
  refine le_trans ?_ (main_absorb (Nat.cast_nonneg M) (by exact_mod_cast sc.hq) hl hc hL)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ₀ hβ' 2) (by positivity))
    hvar (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)

private lemma s1_totient_inv_le {x : ℝ} {q t Q D : ℕ}
    (hq : 0 < q) (ht : 0 < t) (hQ : 0 < Q) (hD : 0 < D)
    (hq' : (q:ℝ) ≤ x) (ht' : (t:ℝ) ≤ x) (hqt : Q ≤ 2*q) (hdt : D ≤ t) :
    (1:ℝ)/((q*t).totient:ℝ) ≤ (8*(1+Real.log x))/((Q:ℝ)*D) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD
  have hφ : (0:ℝ) < (q*t).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq ht)
  have hlog : (q:ℝ)*t / ((q*t).totient:ℝ) ≤ 4*(1+Real.log x) := by
    rw [← Nat.cast_mul]
    refine (div_totient_le_two_log_add_one (q*t) (Nat.mul_pos hq ht)).trans ?_
    rw [Nat.cast_mul, Real.log_mul hq0.ne' ht0.ne']
    linarith [Real.log_le_log hq0 hq', Real.log_le_log ht0 ht']
  have hd : (Q:ℝ)*D ≤ 2*((q:ℝ)*t) := by
    calc
      _ ≤ (2*(q:ℝ))*t := mul_le_mul (by exact_mod_cast hqt) (by exact_mod_cast hdt)
        hD0.le (by positivity)
      _ = _ := by ring
  apply (div_le_div_iff₀ hφ (mul_pos hQ0 hD0)).mpr
  rw [one_mul]
  have hh := (div_le_iff₀ hφ).mp hlog
  linarith

/-- Both parts of the first smooth moment have the same dispersion scale. -/
theorem firstOne_normalized :
    ∃ C : ℝ, 0 < C ∧ ∀ {x Y B : ℝ} {M N Q R S L W K : ℕ}
      {I T : Finset ℕ} {β : ℕ → ℂ},
      MomentBounds x Y M N Q R S → L < W → 2 ≤ W →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) → T ⊆ bulkT R S →
      (∀ i ∈ I, ∀ t ∈ T, Nat.Coprime i t) →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p) →
      (∀ n : ℕ, (n:ℝ) ≤ x^10 → n.divisors.card ≤ K) →
      0 ≤ B → (∀ t ∈ T, ‖β t‖ ≤ B) →
      ‖firstOne I T β Q M L - fixedZero1 I T β Q M L‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q * C * B^2 * (1+(L:ℝ))^6 * (1+Real.log x)^2 *
          ((K:ℝ)/M + 1/W) := by
  obtain ⟨C,hC,h⟩ := norm_firstOne_sub_zeroOneFull
  refine ⟨3072*C+4608,by positivity,?_⟩
  intro x Y B M N Q R S L W K I T β sc hLW hW hi hT hc hr hτ hB hβ
  let D := R*S
  have g := sc.support hLW hi hT hc hr
  have hI : I ⊆ Ioc N (2*N) := fun i h => mem_Ioc.mpr (hi i h).2
  have hcI := s1_card_short hI
  have hcT : (T.card:ℝ) ≤ 4*(D:ℝ) := by
    exact_mod_cast (card_le_card (fun t ht => (g.secondary t ht).1 : T ⊆ Icc D (4*D))).trans
      (show (Icc D (4*D)).card ≤ 4*D by
        have := g.hR
        rw [Nat.card_Icc]
        omega)
  have hQ : (0:ℝ) < Q := by exact_mod_cast g.hQ
  have hD : (0:ℝ) < D := by exact_mod_cast g.hR
  have hM : (0:ℝ) < M := by exact_mod_cast sc.hm
  have hW0 : (0:ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hx : 1 ≤ x := (show 1 ≤ (N:ℝ) by exact_mod_cast (show 1 ≤ N by have := sc.hn; omega)).trans sc.hnhi
  have hlog := Real.log_nonneg hx
  let U := 1+Real.log x
  have hU : 1 ≤ U := by dsimp [U]; linarith
  have hqx (q : ℕ) (hq : q ∈ RChenETwo.qWindow Q) : (q:ℝ) ≤ x :=
    ((Nat.cast_le (α := ℝ)).mpr ((mem_Icc.mp (mem_filter.mp hq).1).2.trans sc.hq_lt.le)).trans
      sc.hnhi
  have hdx : ((4*D:ℕ):ℝ) ≤ x :=
    sc.tbound
  have htx (t : ℕ) (ht : t ∈ T) : (t:ℝ) ≤ x :=
    ((Nat.cast_le (α := ℝ)).mpr (mem_Icc.mp (g.secondary t ht).1).2).trans hdx
  have hφ (q : ℕ) (hq : q ∈ RChenETwo.qWindow Q) (t : ℕ) (ht : t ∈ T) :
      (1:ℝ)/((q*t).totient:ℝ) ≤ (8*U)/((Q:ℝ)*D) :=
    s1_totient_inv_le (S2Good.mod_pos hq) (g.sec_pos ht) g.hQ g.hR
      (hqx q hq) (htx t ht) (mem_filter.mp hq).2.1 (mem_Icc.mp (g.secondary t ht).1).1
  have hdv (q : ℕ) (hq : q ∈ RChenETwo.qWindow Q) (r : ℕ) (hr' : r ∈ T)
      (s : ℕ) (hs' : s ∈ T) :
      ((q*r).lcm (q*s)).divisors.card ≤ K := by
    apply hτ
    have hpos := Nat.mul_pos (Nat.mul_pos (S2Good.mod_pos hq) (g.sec_pos hr'))
      (Nat.mul_pos (S2Good.mod_pos hq) (g.sec_pos hs'))
    calc
      _ ≤ (((q*r)*(q*s):ℕ):ℝ) := by
        exact_mod_cast Nat.le_of_dvd hpos (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      _ ≤ x^4 := by
        push_cast
        rw [show x^4 = (x*x)*(x*x) by ring]
        gcongr
        · exact hqx q hq
        · exact htx r hr'
        · exact hqx q hq
        · exact htx s hs'
      _ ≤ x^10 := pow_le_pow_right₀ hx (by norm_num)
  let A := B^2*C*(L:ℝ)^6*(K:ℝ)*(N:ℝ)^2*((8*U)/((Q:ℝ)*D))^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE₁ : ‖firstOne I T β Q M L - zeroOneFull I T β Q M L‖ ≤
      (N:ℝ)^2/Q * (3072*C) * B^2 * (1+(L:ℝ))^6 * U^2 * (K:ℝ) := by
    refine (h I T β Q M L sc.hm (fun t ht => ⟨g.sec_pos ht,(g.secondary t ht).2.1⟩)
      (fun _ hq _ ht => g.secondary_only.conductor hq ht) (fun _ hq _ ht => g.short_both hq ht)).trans ?_
    calc
      _ ≤ ∑ _q ∈ RChenETwo.qWindow Q, ∑ _r ∈ T, ∑ _s ∈ T, A := by
        refine sum_le_sum fun q hq => sum_le_sum fun r hr' => sum_le_sum fun s hs' => ?_
        rw [show A = B*B*(C*(L:ℝ)^2*(K:ℝ)*((L:ℝ)^2*N)^2 *
          ((8*U)/((Q:ℝ)*D))*((8*U)/((Q:ℝ)*D))) by dsimp [A]; ring]
        rw [show ∀ a b c : ℝ, a / (b*c) = a * (1/b) * (1/c) by intros; ring]
        let V := (8*U)/((Q:ℝ)*D)
        let Vr := (1:ℝ)/((q*r).totient:ℝ)
        let Vs := (1:ℝ)/((q*s).totient:ℝ)
        have hVr : 0 ≤ Vr := by dsimp [Vr]; positivity
        have hVs : 0 ≤ Vs := by dsimp [Vs]; positivity
        have hV : 0 ≤ V := by dsimp [V,U]; positivity
        change ‖β r‖*‖β s‖*(C*(L:ℝ)^2*(((q*r).lcm (q*s)).divisors.card:ℝ)*
            ((L:ℝ)^2*I.card)^2*Vr*Vs) ≤
          B*B*(C*(L:ℝ)^2*(K:ℝ)*((L:ℝ)^2*N)^2*V*V)
        gcongr <;> first | exact hβ r hr' | exact hβ s hs' |
          exact_mod_cast hdv q hq r hr' s hs' | exact hφ q hq r hr' | exact hφ q hq s hs'
      _ ≤ 3*(Q:ℝ)*(4*(D:ℝ)*(4*(D:ℝ)*A)) := by
        simp only [sum_const, nsmul_eq_mul]
        gcongr
        exact s1_qWindow_card Q
      _ = (N:ℝ)^2/Q * (3072*C) * B^2 * (L:ℝ)^6 * U^2 * (K:ℝ) := by
        dsimp [A]
        field_simp
        ring
      _ ≤ _ := by gcongr; linarith
  have hE₂ : ‖zeroOneFull I T β Q M L - fixedZero1 I T β Q M L‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q * 4608 * B^2 * (1+(L:ℝ))^6 * U^2 * (1/W) := by
    refine (norm_zeroOneFull_sub_fixedZero1_le I T β Q M L D W
      (fun q => ‖s1Energy I L q‖) B g.hR hW hB (fun t ht => (g.secondary t ht).1)
      hβ hr (fun _ _ => le_rfl)).trans ?_
    have hb : ‖bumpHat 0‖ ≤ 2 := by
      obtain ⟨b,hb,hb',he⟩ := bumpHat_zero_real
      rw [he, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hb)]
      exact hb'
    have hD1n : 0 < 4*D := Nat.mul_pos (by decide) g.hR
    have hD1 : (0:ℝ) < ((4*D:ℕ):ℝ) := by exact_mod_cast hD1n
    have hDlog : 2*Real.log ((4*D:ℕ):ℝ)+1 ≤ 2*U := by
      dsimp [U]
      linarith [Real.log_le_log hD1 hdx]
    have hDlog0 : 0 ≤ 2*Real.log ((4*D:ℕ):ℝ)+1 := by
      have h' : (1:ℝ) ≤ ((4*D:ℕ):ℝ) := by exact_mod_cast hD1n
      linarith [Real.log_nonneg h']
    have hWinv : (1:ℝ)/((W-1:ℕ):ℝ) ≤ 2/W := by
      have h' : (0:ℝ) < ↑(W-1) := by exact_mod_cast (show 0 < W-1 by omega)
      have h'' : (2:ℝ) ≤ W := by exact_mod_cast hW
      rw [div_le_div_iff₀ h' hW0, one_mul, Nat.cast_sub (by omega : 1 ≤ W)]
      push_cast
      linarith
    calc
      _ = (16*(M:ℝ)*‖bumpHat 0‖*B^2*(2*Real.log ((4*D:ℕ):ℝ)+1)*
          (1/((W-1:ℕ):ℝ))) * (∑ q ∈ RChenETwo.qWindow Q, ‖s1Energy I L q‖/(q:ℝ)) := by ring
      _ ≤ (16*(M:ℝ)*2*B^2*(2*U)*(2/(W:ℝ)))*(36*(N:ℝ)^2/Q) := by
        gcongr
        exact s1Energy_div_sum_le I N Q L g.hQ hI sc.hq_lt.le (fun _ hq => g.short_main hq)
      _ = (M:ℝ)*(N:ℝ)^2/Q * 4608 * B^2 * U * (1/W) := by ring
      _ ≤ _ := by
        have hU' : U ≤ U^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ U by linarith)]
        have hL' : (1:ℝ) ≤ (1+(L:ℝ))^6 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) L])
        calc
          _ = (M:ℝ)*(N:ℝ)^2/Q * 4608 * B^2 * 1 * U * (1/W) := by ring
          _ ≤ _ := by gcongr
  calc
    _ ≤ ‖firstOne I T β Q M L - zeroOneFull I T β Q M L‖ +
        ‖zeroOneFull I T β Q M L - fixedZero1 I T β Q M L‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add hE₁ hE₂
    _ ≤ (N:ℝ)^2/Q * (3072*C+4608) * B^2 * (1+(L:ℝ))^6 * U^2 * (K:ℝ) +
        (M:ℝ)*(N:ℝ)^2/Q * (3072*C+4608) * B^2 * (1+(L:ℝ))^6 * U^2 * (1/W) := by
      apply add_le_add <;> gcongr <;> linarith
    _ = _ := by dsimp [U]; field_simp

private lemma s1_scaled_algebra {A C J K L M W U D : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hm : 0 ≤ M) (hw : 0 ≤ W)
    (hM : 1/M ≤ U) (hf : K^10*U ≤ D) (hr : K^10/W ≤ D) :
    K^2*(A*C*(K^2)^2*(1+L)^6*J^2*(K/M+1/W)) ≤ A*(128*C)*J^2*L^6*D := by
  have hL' : 1+L ≤ 2*L := by linarith
  have hfirst : K^7/M ≤ D := by
    rw [show K^7/M = K^7*(1/M) by ring]
    exact (mul_le_mul (pow_le_pow_right₀ hK (by norm_num)) hM (by positivity) (by positivity)).trans hf
  have hrough : K^6/W ≤ D :=
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) hw).trans hr
  calc
    _ ≤ K^2*(A*C*(K^2)^2*(2*L)^6*J^2*(K/M+1/W)) := by gcongr
    _ = A*(64*C)*J^2*L^6*(K^7/M + K^6/W) := by ring
    _ ≤ A*(64*C)*J^2*L^6*(D+D) := by gcongr
    _ = _ := by ring

/-- The first dispersion sum has the same power saving as the mixed and
second moments, with two powers of the divisor bound reserved for Cauchy. -/
theorem firstOne_power :
    ∃ C : ℝ, 0 < C ∧ ∀ {x margin u : ℝ} {M N Q R S L P : ℕ}
      {I T : Finset ℕ} {β : ℕ → ℂ},
      MomentBounds x (dispY x margin) M N Q R S → PowerBudget x margin u P →
      1 ≤ L → L < dispW x u →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) → T ⊆ bulkT R S →
      (∀ i ∈ I, ∀ t ∈ T, Nat.Coprime i t) →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → dispW x u ≤ p) →
      (∀ n : ℕ, (n:ℝ) ≤ x^10 → n.divisors.card ≤ dispK x margin u) →
      (∀ t ∈ T, ‖β t‖ ≤ (dispK x margin u:ℝ)^2) →
      (dispK x margin u:ℝ)^2 * ‖firstOne I T β Q M L - fixedZero1 I T β Q M L‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*C*(1+Real.log x)^2*(L:ℝ)^6*x^(-dispDelta margin u) := by
  obtain ⟨C,hC,h⟩ := ChenTriangle.firstOne_normalized
  refine ⟨128*C,by positivity,?_⟩
  intro x margin u M N Q R S L P I T β sc pb hL hLW hi hT hc hr hτ hβ
  have hh := h sc hLW (by omega) hi hT hc hr hτ (by positivity) hβ
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
    (s1_scaled_algebra (by positivity) hC.le (by exact_mod_cast pb.k_ge)
      (by exact_mod_cast hL) (by positivity) (by positivity)
      (by rw [Real.rpow_neg (zero_le_one.trans pb.x_ge),one_div]; exact inv_anti₀ (by have := pb.x_ge; positivity) sc.hMbig) pb.first pb.rough)

end ChenTriangle

end PartDispMain
