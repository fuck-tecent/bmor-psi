import Conjectures.TwinPrimes.RefinedChenCount1715218.TailPack017
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.FinishAssembly
import Conjectures.TwinPrimes.RefinedChenCount1715218.TailPack016
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartTailRectangle

open Finset Filter Real ChenCore Dyadic2k.RI TwinSwitch TwinSwitch.Sieve
open scoped BigOperators

namespace Chen1715.Tail

private theorem small_mem {X : ℕ} {u : ℝ} (hX : 1 < (X : ℝ)) {p : ℕ}
    (hp : p ∈ oddCoprimePrimesUpTo 2 (smallThreshold X u)) :
    p.Prime ∧ (p : ℝ) < (X : ℝ)^u := by
  simp only [oddCoprimePrimesUpTo, oddPrimesUpTo, mem_filter, mem_range, Nat.lt_succ_iff] at hp
  refine ⟨hp.1.2.1, Nat.lt_ceil.mp ?_⟩
  have hc : 0 < ⌈(X : ℝ)^u⌉₊ := Nat.ceil_pos.mpr (rpow_pos_of_pos (by linarith) _)
  have h := hp.1.1
  unfold smallThreshold at h
  omega

private theorem large_mem {θ : ℝ} {X : ℕ} {u : ℝ} {p : ℕ}
    (hp : p ∈ wideLarge θ X u) :
    p.Prime ∧ 2 < p ∧ (X : ℝ)^u ≤ (p : ℝ) ∧ (p : ℝ) < (X : ℝ)^(θ/2) := by
  simp only [wideLarge, largePrimes, siftPrimes, mem_filter, mem_range, Nat.lt_ceil, mul_one] at hp
  exact ⟨hp.1.2.1, hp.1.2.2.1, hp.2, hp.1.1⟩

private theorem mul_prime_support {P Q : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hf : HasPrimeSupport P f) (hg : HasPrimeSupport Q g) :
    HasPrimeSupport (P ∪ Q) (f*g) := by
  intro n hn p hp
  obtain ⟨hp, hpn, h0⟩ := Nat.mem_primeFactors.mp hp
  rw [ArithmeticFunction.mul_apply] at hn
  obtain ⟨⟨a,b⟩, hab, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have he : a*b = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hz
  rw [← he] at hpn
  rcases hp.dvd_mul.mp hpn with hpa | hpb
  · exact mem_union_left _ (hf a ha (Nat.mem_primeFactors.mpr ⟨hp,hpa,fun h => ha (by simp [h])⟩))
  · exact mem_union_right _ (hg b hb (Nat.mem_primeFactors.mpr ⟨hp,hpb,fun h => hb (by simp [h])⟩))

private theorem sift_domain {I J P : Finset ℕ} {X : ℕ} {D : ℕ} {w : ArithmeticFunction ℝ}
    (hP : ∀ p ∈ P, (p : ℝ) < (X : ℝ)^(31/100:ℝ))
    (hI : ∀ r ∈ I, r.Prime ∧ (X : ℝ)^(31/100:ℝ) < r)
    (hJ : ∀ q ∈ J, q.Prime ∧ (X : ℝ)^(31/100:ℝ) < q)
    (hw : HasPrimeSupport P w) :
    ∀ r ∈ I, ∀ q ∈ J, 2 < r*q ∧
      (∀ p ∈ P, p < r*q - 2) ∧ ∀ d ∈ oddModuli D, w d ≠ 0 → Nat.Coprime (r*q) d := by
  intro r hr q hq
  obtain ⟨hr₀, hr₁⟩ := hI r hr
  obtain ⟨hq₀, hq₁⟩ := hJ q hq
  have hr₂ := hr₀.two_le
  have hq₂ := hq₀.two_le
  have hmul := Nat.mul_le_mul_left r hq₂
  constructor
  · omega
  constructor
  · intro p hp
    have hp' : p < r := by exact_mod_cast (hP p hp).trans hr₁
    omega
  · intro d _ hd
    apply Nat.coprime_of_dvd
    intro p hp hpd hdd
    have hp' := hP p (hw d hd (Nat.mem_primeFactors.mpr ⟨hp,hdd,fun h => hd (by simp [h])⟩))
    rcases hp.dvd_mul.mp hpd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp hr₀).mp h] at hp'
      exact (not_lt_of_ge hr₁.le) hp'
    · rw [(Nat.prime_dvd_prime_iff_eq hp hq₀).mp h] at hp'
      exact (not_lt_of_ge hq₁.le) hp'

private theorem eventually_rectangle_large : ∀ᶠ X : ℕ in atTop, ∀ (t : ℝ) (N U : ℕ),
    41697/100000 ≤ t → t ≤ 1/2 → (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
    X ≤ 3*(N*U) → (X : ℝ)^(31/100:ℝ) < N ∧ (X : ℝ)^(31/100:ℝ) < U := by
  have hr (a : ℝ) (ha : 0 < a) : Tendsto (fun X : ℕ => (X : ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ),
    (hr (10697/100000) (by norm_num)).eventually_gt_atTop (2:ℝ),
    (hr (19/100) (by norm_num)).eventually_gt_atTop (6:ℝ)] with X hX h₂ h₆
  intro t N U htlo hthi hNlo hNhi hNU
  have hX₀ : 1 < (X:ℝ) := by exact_mod_cast hX
  have hXpos : 0 < (X:ℝ) := by linarith
  have hp : 0 < (X:ℝ)^(31/100:ℝ) := rpow_pos_of_pos hXpos _
  have hN : (X:ℝ)^(41697/100000:ℝ)/2 ≤ (N:ℝ) :=
    (div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hX₀.le htlo) (by norm_num)).trans hNlo
  have hN' : (N:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ) :=
    hNhi.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hX₀.le hthi) (by norm_num))
  have hl : (X:ℝ)^(41697/100000:ℝ) = (X:ℝ)^(10697/100000:ℝ) * (X:ℝ)^(31/100:ℝ) := by
    rw [← rpow_add hXpos]; norm_num
  have hu : (X:ℝ)^(1/2:ℝ) = (X:ℝ)^(19/100:ℝ) * (X:ℝ)^(31/100:ℝ) := by
    rw [← rpow_add hXpos]; norm_num
  have hU : (X:ℝ)^(1/2:ℝ) ≤ 6*(U:ℝ) := by
    have hNU' : (X:ℝ) ≤ 3*((N:ℝ)*(U:ℝ)) := by exact_mod_cast hNU
    have he : (X:ℝ)^(1/2:ℝ)*(X:ℝ)^(1/2:ℝ) = X := by
      rw [← rpow_add hXpos, show (1/2:ℝ)+1/2=1 by norm_num, rpow_one]
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hXpos (1/2))
    rw [he]
    nlinarith only [hNU', mul_le_mul_of_nonneg_right hN' (Nat.cast_nonneg U)]
  exact ⟨by rw [hl] at hN; nlinarith only [hN, mul_lt_mul_of_pos_right h₂ hp],
    by rw [hu] at hU; nlinarith only [hU, mul_lt_mul_of_pos_right h₆ hp]⟩

private theorem seed_bound {M : ℕ} {u : ℝ} (hu : 0 < u)
    (hMu : (M : ℝ)*u < tailSlack/100) (R : ℕ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ seedLevel X M u ∧
      ((seedLevel X M u * 2^R : ℕ) : ℝ) ≤ (X:ℝ)^(tailSlack/100) := by
  have hgap : 0 < tailSlack/100 - (M:ℝ)*u := sub_pos.mpr hMu
  have ht : Tendsto (fun X : ℕ => (X:ℝ)^(tailSlack/100-(M:ℝ)*u)) atTop atTop :=
    (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ), ht.eventually_ge_atTop ((2:ℝ)^R)] with X hX hX'
  have hX₁ : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hX₀ : 0 < (X:ℝ) := by linarith
  refine ⟨Nat.le_floor (one_le_rpow hX₁ (mul_nonneg (Nat.cast_nonneg M) hu.le)), ?_⟩
  push_cast
  calc
    _ ≤ (X:ℝ)^((M:ℝ)*u) * (2:ℝ)^R :=
      mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    _ ≤ (X:ℝ)^((M:ℝ)*u) * (X:ℝ)^(tailSlack/100-(M:ℝ)*u) :=
      mul_le_mul_of_nonneg_left hX' (by positivity)
    _ = _ := by rw [← rpow_add hX₀, add_sub_cancel]

theorem wide_rectUpper {θ η : ℝ} (hθ : 0 < θ) (hθ' : θ < 62/100) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ (t : ℝ) (N U V : ℕ) (I : Finset ℕ),
      41697/100000 ≤ t → t ≤ 99999997/200000000 → HasPacking t θ →
      (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
      X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
      (∀ r ∈ I, r.Prime ∧ N < r ∧ r ≤ 2*N) →
      ((selected I (ordinary U V)).card : ℝ) ≤
        ((I ×ˢ ordinary U V).card : ℝ) * ((wideRate θ + η) * twinConst / log X) + X / (log X)^4 := by
  obtain ⟨M,u,_,hu,hu',hMu,hmass⟩ :=
    wide_normalization hθ (by linarith) hη (u₁ := θ/4) (by positivity)
  have hlevel : ∀ᶠ X : ℕ in atTop, 2 ≤ wideLevel θ X := by
    have ht := (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop (2:ℝ)] with X hX
    exact Nat.le_floor hX
  let R := ⌈1/u⌉₊
  obtain ⟨C,hC,hdis⟩ := wideRectangleDistribution u hu ((R+1)^2+5) (2*(R+1))
  filter_upwards [hmass, hdis, seed_bound hu hMu R, hlevel,
    rChen_cost_absorbed R C hC.le, eventually_rectangle_large, eventually_gt_atTop (1:ℕ)] with
    X hm hdist hseedS hgran hcost hlarge hX
  intro t N U V I ht₀ ht₁ hpack hNlo hNhi hNU hNU' hUV hUV' hI
  obtain ⟨seed,hS,hS₁,hS₂,hS₃,hS₄⟩ := hm
  let P := wideLarge θ X u
  let Q := oddCoprimePrimesUpTo 2 (smallThreshold X u)
  let D := wideLevel θ X
  let W := seedLevel X M u
  let cut := ((X:ℝ)+1)
  let E := TwinSwitch.RChenDisp.discPrimeRect I (ordinary U V)
  have hX₁ : 1 < (X:ℝ) := by exact_mod_cast hX
  have hX₀ : 0 < (X:ℝ) := by linarith
  obtain ⟨hNG,hUG⟩ := hlarge t N U ht₀ (ht₁.trans (by norm_num)) hNlo hNhi hNU
  have hDa : (D:ℝ) ≤ (X:ℝ)^θ := Nat.floor_le (by positivity)
  have hDX : D ≤ X := by
    exact_mod_cast hDa.trans ((rpow_le_rpow_of_exponent_le hX₁.le (by linarith : θ ≤ 1)).trans_eq (rpow_one _))
  have hcut : 0 < cut := by unfold cut; positivity
  have hp' (p : ℕ) (hp : p ∈ P) := large_mem hp
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ 2 < p := ⟨(hp' p h).1,(hp' p h).2.1⟩
  have hQ (p : ℕ) (h : p ∈ Q) := small_mem hX₁ h
  have hPQ : Disjoint Q P := Finset.disjoint_left.mpr fun p hq hp =>
    (not_le.mpr (hQ p hq).2) (hp' p hp).2.2.1
  have hquant (p : ℕ) (hp₀ : p ∈ Q ∪ P) : p.Prime ∧ (p:ℝ) < (X:ℝ)^(31/100:ℝ) := by
    have ht' : θ/2 ≤ (31/100:ℝ) := by linarith
    rcases mem_union.mp hp₀ with hq | hp₁
    · exact ⟨(hQ p hq).1, (hQ p hq).2.trans_le (rpow_le_rpow_of_exponent_le hX₁.le (by linarith))⟩
    · exact ⟨(hp p hp₁).1, (hp' p hp₁).2.2.2.trans_le (rpow_le_rpow_of_exponent_le hX₁.le ht')⟩
  have hweight : HasPrimeSupport (Q ∪ P) (wideWeight θ X u seed) :=
    mul_prime_support hS₂ (rChen_pruned_hasPrimeSupport P D cut (fun p h => (hp p h).1))
  have hsupp (d : ℕ) (hd : d ∉ oddModuli (W*D)) : wideWeight θ X u seed d = 0 := by
    have hd' : ¬ (Odd d ∧ d ≤ W*D) := by
      intro ⟨ho,hl⟩
      have h0 : 1 ≤ d := by
        by_contra! h
        have he : d = 0 := by omega
        simp [he] at ho
      exact hd (mem_filter.mpr ⟨mem_Icc.mpr ⟨h0,hl⟩,ho⟩)
    exact (presievedRosser_support seed seed (prunedArithmetic P D cut) (prunedArithmetic P D cut)
      le_rfl hS hS (rChen_pruned_range P D cut hp) (rChen_pruned_range P D cut hp) d hd').2
  have hcount := rChen_count_from_weight (I := I) (J := ordinary U V)
    (fun p hp => (hquant p hp).1)
    (sift_domain (fun p hp => (hquant p hp).2)
      (fun r hr => ⟨(hI r hr).1, hNG.trans (by exact_mod_cast (hI r hr).2.1)⟩)
      (fun q hq => ⟨(mem_filter.mp hq).2, hUG.trans (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hq).1).1)⟩)
      hweight) hsupp
    (fun m hm => rChen_complete_pointwise (fun p hp₀ => (hp p hp₀).1) hPQ hgran hcut hS₂ hS₃ hm)
  have herr : 0 ≤ C*X/(log X)^((R+1)^2+5) := by positivity
  have hPₓ (p : ℕ) (h : p ∈ P) : p.Prime ∧ p ≤ X ∧ (X:ℝ)^u ≤ (p:ℝ) := by
    have hpx := hp' p h
    refine ⟨hpx.1, ?_, hpx.2.2.1⟩
    exact_mod_cast hpx.2.2.2.le.trans
      ((rpow_le_rpow_of_exponent_le hX₁.le (by linarith : θ/2 ≤ 1)).trans_eq (rpow_one _))
  have hb := wide_bound_pruned_remainder (J := 0) hX hgran hDX hu (le_rfl : ⌈1/u⌉₊ ≤ R)
    hDa hpack hPₓ hcut hseedS.2 hseedS.1 seed
    (fun n hn => hS n (fun h => (not_le_of_gt hn) h.2)) (fun n => by simpa using hS₁ n)
    E _ herr (fun q r s hshape htq => by
      simpa only [Nat.zero_add, E, R] using
        hdist t q r s N U V I ht₀ ht₁ hshape htq hNlo hNhi hNU hNU' hUV hUV' hI)
  apply hcount.trans
  exact add_le_add (mul_le_mul_of_nonneg_left hS₄ (Nat.cast_nonneg _))
    ((le_abs_self _).trans (hb.trans hcost))

end Chen1715.Tail

end PartTailRectangle

section PartTailMesh

open Finset Real Filter Topology ChenCore TwinSwitch TwinSwitch.Sieve TwinSwitch.Finish

namespace Chen1715.Tail

noncomputable def widePrice (θ η : ℝ) (X : ℕ) :=
  (wideRate θ + η) * twinConst / log X

noncomputable def wideCoef (θ η : ℝ) :=
  (wideRate θ + η) * (1 - ratio (1+η) + η) * (1+η)

theorem wideCoef_pos {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hη' : η ≤ 1/100) :
    0 < wideCoef θ η := by
  have hb := (ratio_bounds (show 1 < 1+η by linarith) (by linarith)).2
  unfold wideCoef wideRate
  exact mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)

def WideShort (X : ℕ) (a b : ℝ) (r : ℕ) : Prop :=
  r.Prime ∧ a * log X ≤ log r ∧ log r ≤ b * log X

def WideRectAt (a b θ η : ℝ) (X : ℕ) : Prop :=
  ∀ (t : ℝ) (N U V : ℕ) (I : Finset ℕ),
    a ≤ t → t ≤ b →
    (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
    X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
    (∀ r ∈ I, r.Prime ∧ N < r ∧ r ≤ 2*N) →
    ((selected I (ordinary U V)).card : ℝ) ≤
      (I.card : ℝ) * (ordinary U V).card * widePrice θ η X + err X

theorem wide_rect_at {a b θ η : ℝ}
    (ha : 41697/100000 ≤ a) (hb : b ≤ 99999997/200000000)
    (hθ : 0 < θ) (hθ' : θ < 62/100) (hη : 0 < η)
    (hpack : ∀ t : ℝ, a ≤ t → t ≤ b → HasPacking t θ) :
    ∀ᶠ X : ℕ in atTop, WideRectAt a b θ η X := by
  filter_upwards [wide_rectUpper hθ hθ' hη] with X hX
  intro t N U V I ht ht' hN hN' hX' hX'' huv hwidth hI
  simpa only [card_product, Nat.cast_mul, widePrice, err] using
    hX t N U V I (ha.trans ht) (ht'.trans hb) (hpack t ht ht') hN hN' hX' hX'' huv hwidth hI

private theorem selected_le (I : Finset ℕ) {U V W : ℕ} (hU : U ≤ V) (hV : V ≤ W) :
    (selected I (ordinary U W)).card ≤
    (selected I (ordinary U V)).card + (selected I (ordinary V W)).card := by
  rw [← ordinary_union hU hV]
  unfold selected
  rw [product_union, filter_union]
  exact card_union_le _ _

private theorem three {I : Finset ℕ} {A B C D : ℕ} {p e : ℝ}
    (hab : A ≤ B) (hbc : B ≤ C) (hcd : C ≤ D)
    (h₁ : ((selected I (ordinary A B)).card : ℝ) ≤ I.card * (ordinary A B).card * p + e)
    (h₂ : ((selected I (ordinary B C)).card : ℝ) ≤ I.card * (ordinary B C).card * p + e)
    (h₃ : ((selected I (ordinary C D)).card : ℝ) ≤ I.card * (ordinary C D).card * p + e) :
    ((selected I (ordinary A D)).card : ℝ) ≤ I.card * (ordinary A D).card * p + 3*e := by
  have hs : ((selected I (ordinary A D)).card : ℝ) ≤
      (selected I (ordinary A B)).card + (selected I (ordinary B C)).card +
      (selected I (ordinary C D)).card := by
    exact_mod_cast (selected_le I (hab.trans hbc) hcd).trans
      (Nat.add_le_add_right (selected_le I hab hbc) _)
  rw [ordinary_card (hab.trans hbc) hcd, ordinary_card hab hbc]
  linarith

private theorem fit_nat {R y ρ : ℝ} {X : ℕ} (hR : 100 ≤ R) (hy : 100 ≤ y)
    (hρ : 1 < ρ) (hρ' : ρ ≤ 101/100) (he : R*y = X)
    {U V : ℝ} (hu : ratio ρ*y ≤ U) (hu' : U ≤ y) (hv : U ≤ V) (hv' : 10*V ≤ 14*U) :
    X ≤ 3*(⌊9*R/10⌋₊ * ⌊U⌋₊) ∧ ⌊9*R/10⌋₊ * ⌊U⌋₊ ≤ 2*X ∧
      ⌊U⌋₊ ≤ ⌊V⌋₊ ∧ 2*(⌊V⌋₊-⌊U⌋₊) ≤ ⌊U⌋₊ := by
  have hlo : 49/100*y ≤ U :=
    (mul_le_mul_of_nonneg_right (ratio_bounds hρ hρ').1 (by linarith)).trans hu
  have h₁ : 8*R/10 ≤ (⌊9*R/10⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (9*R/10)]
  have h₂ : 48/100*y ≤ (⌊U⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one U]
  have h₃ := Nat.floor_le (show 0 ≤ 9*R/10 by linarith)
  have h₄ := Nat.floor_le (show 0 ≤ U by linarith)
  have h₅ := Nat.floor_le (show 0 ≤ V by linarith)
  refine ⟨?_, ?_, Nat.floor_mono hv, ?_⟩
  · have h := mul_le_mul h₁ h₂ (by linarith) (by positivity)
    have h' : (X : ℝ) ≤ 3*((⌊9*R/10⌋₊ : ℝ) * ⌊U⌋₊) := by linarith
    exact_mod_cast h'
  · have h := mul_le_mul h₃ (h₄.trans hu') (by positivity) (by linarith)
    have h' : (⌊9*R/10⌋₊ : ℝ) * ⌊U⌋₊ ≤ 2 * X := by linarith
    exact_mod_cast h'
  · have hh : 2 * ⌊V⌋₊ ≤ 3 * ⌊U⌋₊ := by
      have : 2 * (⌊V⌋₊ : ℝ) ≤ 3 * ⌊U⌋₊ := by linarith [Nat.lt_floor_add_one U]
      exact_mod_cast this
    omega

theorem wide_rectangle {X : ℕ} {a b θ : ℝ} {η ρ R y t : ℝ}
    (h : WideRectAt a b θ η X) (ht : a ≤ t) (ht' : t ≤ b)
    (hρ : 1 < ρ) (hρ' : ρ ≤ 101/100) (hR : 100 ≤ R) (hy : 100 ≤ y)
    (he : R*y = X) (hlo : R ≤ (X : ℝ)^t) (hhi : (X : ℝ)^t ≤ ρ*R)
    {I : Finset ℕ} (hI : ∀ r ∈ I, r.Prime ∧ R ≤ r ∧ (r : ℝ) ≤ ρ*R) :
    ((selected I (ordinary ⌊ratio ρ*y⌋₊ ⌊y⌋₊)).card : ℝ) ≤
      I.card * (ordinary ⌊ratio ρ*y⌋₊ ⌊y⌋₊).card * widePrice θ η X + 3*err X := by
  let N := ⌊9*R/10⌋₊
  have hN₁ : 8*R/10 ≤ (N : ℝ) := by unfold N; linarith [Nat.lt_floor_add_one (9*R/10)]
  have hN₂ : (N : ℝ) ≤ 9*R/10 := Nat.floor_le (by linarith)
  have hg := mul_le_mul_of_nonneg_right hρ' (by linarith : 0 ≤ R)
  have hs (r : ℕ) (hr : r ∈ I) : r.Prime ∧ N < r ∧ r ≤ 2*N := by
    obtain ⟨hpr,hl,hu⟩ := hI r hr
    have h₁ : (N : ℝ) < r := by linarith
    have h₂ : (r : ℝ) ≤ 2*N := by linarith
    exact ⟨hpr, by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  have hup (U V : ℝ) (hu : ratio ρ*y ≤ U) (hu' : U ≤ y) (hv : U ≤ V) (hv' : 10*V ≤ 14*U) :=
    let hh := fit_nat hR hy hρ hρ' he hu hu' hv hv'
    h t N ⌊U⌋₊ ⌊V⌋₊ I ht ht' (by linarith) (by linarith) hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 hs
  obtain ⟨ha,hb⟩ := ratio_bounds hρ hρ'
  have h₁ := mul_le_mul_of_nonneg_right ha (show 0 ≤ y by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hb (show 0 ≤ y by linarith)
  exact three (Nat.floor_mono (by linarith)) (Nat.floor_mono (by linarith))
    (Nat.floor_mono (by linarith))
    (hup (ratio ρ*y) (5*y/8) le_rfl (by linarith) (by linarith) (by linarith))
    (hup (5*y/8) (3*y/4) (by linarith) (by linarith) (by linarith) (by linarith))
    (hup (3*y/4) y (by linarith) (by linarith) (by linarith) (by linarith))

private theorem single_price {θ : ℝ} {X r : ℕ} {R y η : ℝ}
    (hθ : 0 < θ) (hη : 0 < η) (hη' : η ≤ 1/100) (hX : 1 < (X : ℝ))
    (hR : 0 < R) (hy : 0 < y) (he : R*y = X)
    (hl : R ≤ r) (hu : (r : ℝ) ≤ (1+η)*R) (hr : log r < log X)
    (hj : (ordinary ⌊ratio (1+η)*y⌋₊ ⌊y⌋₊).card * log y ≤
      (1-ratio (1+η)+η) * y) :
    (ordinary ⌊ratio (1+η)*y⌋₊ ⌊y⌋₊).card * widePrice θ η X ≤
      wideCoef θ η * TwinSwitch.Finish.mass X r * TwinSwitch.Finish.scale X := by
  let m : ℝ := (ordinary ⌊ratio (1+η)*y⌋₊ ⌊y⌋₊).card
  let c := 1-ratio (1+η)+η
  have hc : 0 < c := by
    have hb := (ratio_bounds (show 1 < 1+η by linarith) (by linarith)).2
    unfold c
    linarith
  have hlx := log_pos hX
  have hdiff := sub_pos.mpr hr
  have hr' := hR.trans_le hl
  have hlog : log X - log r ≤ log y := by
    rw [← he, log_mul hR.ne' hy.ne']
    linarith [log_le_log hR hl]
  have h₁ : m * (log X - log r) ≤ c * y :=
    (mul_le_mul_of_nonneg_left hlog (by unfold m; positivity)).trans hj
  have h₂ : m ≤ c * (1+η) * X / (r * (log X-log r)) := by
    rw [le_div_iff₀ (mul_pos hr' hdiff)]
    calc
      m * (r * (log X - log r)) = (m * (log X - log r)) * r := by ring
      _ ≤ c*y*((1+η)*R) := mul_le_mul h₁ hu hr'.le (mul_pos hc hy).le
      _ = _ := by rw [← he]; ring
  have hprice : 0 < widePrice θ η X := by
    unfold widePrice wideRate
    positivity [twinConst_pos]
  refine (mul_le_mul_of_nonneg_right h₂ hprice.le).trans_eq ?_
  have hker : 1 - log r / log X = (log X-log r)/log X := by field_simp
  unfold widePrice wideCoef TwinSwitch.Finish.mass kernel TwinSwitch.Finish.scale c
  rw [hker]
  field_simp

theorem wide_rectangle_price {θ : ℝ} {X : ℕ} {R y η : ℝ} {I : Finset ℕ}
    (hθ : 0 < θ) (hη : 0 < η) (hη' : η ≤ 1/100) (hX : 1 < (X : ℝ))
    (hR : 0 < R) (hy : 0 < y) (he : R*y = X)
    (hI : ∀ r ∈ I, R ≤ r ∧ (r : ℝ) ≤ (1+η)*R ∧ log r < log X)
    (hj : (ordinary ⌊ratio (1+η)*y⌋₊ ⌊y⌋₊).card * log y ≤
      (1-ratio (1+η)+η) * y) :
    I.card * (ordinary ⌊ratio (1+η)*y⌋₊ ⌊y⌋₊).card * widePrice θ η X ≤
      wideCoef θ η * (∑ r ∈ I, TwinSwitch.Finish.mass X r) * TwinSwitch.Finish.scale X := by
  rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro r hr
  obtain ⟨h₁,h₂,h₃⟩ := hI r hr
  exact single_price hθ hη hη' hX hR hy he h₁ h₂ h₃ hj

theorem WideShort.log_lt {X r : ℕ} {a b : ℝ} (h : WideShort X a b r) (hb : b < 1)
    (hX : 1 < (X : ℝ)) : log r < log X := by
  exact h.2.2.trans_lt (mul_lt_of_lt_one_left (log_pos hX) hb)

theorem WideShort.in_steps {X r : ℕ} {a b : ℝ} {η : ℝ} (h : WideShort X a b r)
    (hb : b < 1) (hX : 1 < (X : ℝ)) (hη : 0 < η) : key (1+η) r ∈ range (steps X η) := by
  rw [mem_range, steps, Nat.lt_succ_iff]
  exact Nat.floor_mono (div_le_div_of_nonneg_right (h.log_lt hb hX).le
    (log_nonneg (by linarith)))

theorem WideShort.exponent {X r : ℕ} {a b : ℝ} (h : WideShort X a b r)
    (hX : 1 < (X : ℝ)) :
    ∃ t : ℝ, a ≤ t ∧ t ≤ b ∧ (X : ℝ)^t = r := by
  have hx := log_pos hX
  refine ⟨log r / log X, (le_div_iff₀ hx).mpr h.2.1, (div_le_iff₀ hx).mpr h.2.2, ?_⟩
  rw [rpow_def_of_pos (by linarith : (0 : ℝ) < X), mul_div_cancel₀ _ hx.ne',
    exp_log (Nat.cast_pos.mpr h.1.pos)]

theorem WideShort.long {X r : ℕ} {a b : ℝ} {R y : ℝ} (h : WideShort X a b r)
    (hb : b ≤ 1/2) (hX : 1 < (X : ℝ)) (hR : 0 < R) (hy : 0 < y) (he : R*y = X) (hr : R ≤ r) :
    log X/2 ≤ log y := by
  have h₁ := log_le_log hR hr
  have h₂ : log X = log R + log y := by rw [← he, log_mul hR.ne' hy.ne']
  have h₃ := h.2.2.trans (mul_le_mul_of_nonneg_right hb (log_pos hX).le)
  linarith [log_pos hX]

def WideThreshold (X : ℕ) (η : ℝ) : Prop :=
  1 < (X : ℝ) ∧ log 101 ≤ 41697/100000 * log X ∧
  ∀ y : ℝ, 0 < y → log X/2 ≤ log y → 100 ≤ y ∧
    (ordinary ⌊ratio (1+η)*y⌋₊ ⌊y⌋₊).card * log y ≤
      (1 - ratio (1+η) + η) * y

theorem wide_thresholds {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/100) :
    ∀ᶠ X : ℕ in atTop, WideThreshold X η := by
  have hρ : 1 < 1+η := by linarith
  obtain ⟨m,hm⟩ := eventually_atTop.1 (prime_upper hρ (by linarith) hη)
  have hx : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually (eventually_ge_atTop (3 * log 101)),
    hx.eventually (eventually_ge_atTop (2*log (max 100 m))), eventually_ge_atTop 2]
    with X h₁ h₂ h₃
  refine ⟨by exact_mod_cast (show 1 < X by omega), by linarith [log_pos (show (1 : ℝ) < 101 by norm_num)], ?_⟩
  intro y hy hl
  have hmax : max 100 m ≤ y :=
    (log_le_log_iff (by have : (100 : ℝ) ≤ max 100 m := le_max_left _ _; linarith) hy).mp
      (by linarith)
  exact ⟨(le_max_left _ _).trans hmax, hm _ ((le_max_right _ _).trans hmax)⟩

private theorem wide_one_cell {a b θ : ℝ} {η : ℝ} {X : ℕ}
    (ha : 41697/100000 ≤ a) (hb : b ≤ 1/2) (hθ : 0 < θ) (hη : 0 < η) (hη' : η ≤ 1/100) (hX : WideThreshold X η)
    (h : WideRectAt a b θ η X) (j : ℕ) (I : Finset ℕ) (T : Finset (ℕ × ℕ))
    (hI : ∀ r ∈ I, WideShort X a b r ∧ key (1+η) r = j)
    (hT : ∀ z ∈ T, z.1 ∈ I ∧ Pair X z) :
    (T.card : ℝ) ≤ wideCoef θ η * (∑ r ∈ I, TwinSwitch.Finish.mass X r) * TwinSwitch.Finish.scale X + 3 * err X := by
  rcases I.eq_empty_or_nonempty with he | ⟨r₀,hr₀⟩
  · have ht : T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have := (hT z hz).1
      simp [he] at this
    rw [ht, he, sum_empty, card_empty, Nat.cast_zero, mul_zero, zero_mul, zero_add]
    unfold err
    positivity
  let R := (1+η)^j
  let y := (X : ℝ)/R
  have hR : 0 < R := by unfold R; positivity
  have hρ : 1 < 1+η := by linarith
  have hρ' : 1+η ≤ 101/100 := by linarith
  have hcell (r : ℕ) (hr : r ∈ I) : R ≤ r ∧ (r : ℝ) ≤ (1+η)*R := by
    obtain ⟨hs,hk⟩ := hI r hr
    simpa only [hk] using key_spec hρ hs.1
  have hX' := hX.1
  have hy : 0 < y := div_pos (by linarith) hR
  have he : R*y = X := mul_div_cancel₀ _ hR.ne'
  have hs := (hI r₀ hr₀).1
  have h₁ := hcell r₀ hr₀
  have hbig : 100 ≤ R := by
    have hp : log 101 ≤ log r₀ :=
      (hX.2.1.trans (mul_le_mul_of_nonneg_right ha (log_pos hX').le)).trans
        hs.2.1
    have hr : 101 ≤ (r₀ : ℝ) :=
      (log_le_log_iff (by norm_num) (Nat.cast_pos.mpr hs.1.pos)).mp hp
    linarith [h₁.2, mul_le_mul_of_nonneg_right hρ' hR.le]
  obtain ⟨hybig,hj⟩ := hX.2.2 y hy (hs.long hb hX' hR hy he h₁.1)
  obtain ⟨t,ht,ht',hrt⟩ := hs.exponent hX'
  let J := ordinary ⌊ratio (1+η)*y⌋₊ ⌊y⌋₊
  have hsub : T ⊆ selected I J := by
    rintro ⟨r,q⟩ hz
    obtain ⟨hr,hp⟩ := hT _ hz
    have hq := pair_in hη hR he (hcell r hr).1 (hcell r hr).2 hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,hq⟩,hp.2.1⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  have hrect := wide_rectangle h ht ht' hρ hρ' hbig hybig he (hrt ▸ h₁.1) (hrt ▸ h₁.2)
    (I := I) (fun r hr => ⟨(hI r hr).1.1, hcell r hr⟩)
  exact hrect.trans (add_le_add_left (wide_rectangle_price hθ hη hη' hX' hR hy he
    (fun r hr => ⟨(hcell r hr).1, (hcell r hr).2, (hI r hr).1.log_lt (by linarith only [hb]) hX'⟩) hj) _)

theorem wide_many_cells {a b θ : ℝ} {η : ℝ} {X : ℕ}
    (ha : 41697/100000 ≤ a) (hb : b ≤ 1/2) (hθ : 0 < θ) (hη : 0 < η) (hη' : η ≤ 1/100) (hX : WideThreshold X η)
    (h : WideRectAt a b θ η X) (T : Finset (ℕ × ℕ))
    (hT : ∀ z ∈ T, WideShort X a b z.1 ∧ Pair X z) :
    (T.card : ℝ) ≤ wideCoef θ η * (∑ r ∈ T.image Prod.fst, TwinSwitch.Finish.mass X r) * TwinSwitch.Finish.scale X +
      (steps X η : ℝ) * (3 * err X) := by
  let I := T.image Prod.fst
  let f := key (1+η)
  let S := range (steps X η)
  have hI (r : ℕ) (hr : r ∈ I) : WideShort X a b r := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    exact (hT z hz).1
  have ht : ∀ z ∈ T, f z.1 ∈ S := fun z hz => (hT z hz).1.in_steps (by linarith only [hb]) hX.1 hη
  have hi : ∀ r ∈ I, f r ∈ S := fun r hr => (hI r hr).in_steps (by linarith only [hb]) hX.1 hη
  have hcard : (T.card : ℝ) = ∑ j ∈ S, ((T.filter fun z => f z.1 = j).card : ℝ) := by
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter T S (fun z => f z.1),
      filter_true_of_mem ht]
  change (T.card : ℝ) ≤ wideCoef θ η * (∑ r ∈ I, TwinSwitch.Finish.mass X r) * TwinSwitch.Finish.scale X + _
  rw [hcard, ← sum_fiberwise_of_maps_to hi (TwinSwitch.Finish.mass X), mul_sum, sum_mul]
  have he : (steps X η : ℝ) * (3 * err X) = ∑ _j ∈ S, 3 * err X := by
    rw [sum_const, nsmul_eq_mul, show S.card = steps X η from card_range _]
  rw [he, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro j _
  apply wide_one_cell ha hb hθ hη hη' hX h j
  · intro r hr
    exact ⟨hI _ (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩
  · intro z hz
    obtain ⟨hz,hj⟩ := mem_filter.mp hz
    exact ⟨mem_filter.mpr ⟨mem_image_of_mem _ hz,hj⟩, (hT _ hz).2⟩

end Chen1715.Tail

end PartTailMesh

section PartTailGrid

open Finset Filter Real ChenCore
open scoped Classical

namespace Chen1715.Tail

def gridSize : ℕ := 512
def gridStart : ℚ := 41697/100000
def gridEnd : ℚ := 99999997/200000000
def gridStep : ℚ := (gridEnd-gridStart)/gridSize
def gridLo (i : Fin gridSize) : ℚ := gridStart + gridStep*i.val
def gridHi (i : Fin gridSize) : ℚ := gridLo i + gridStep
def gridLevel (i : Fin gridSize) : ℚ := policyLevel (gridLo i) (gridHi i)
def meshSlack : ℚ := 1/1000000

private theorem rat_cast_policy {a b : ℚ} :
    (policyLevel (K := ℚ) a b : ℝ) = policyLevel (a : ℝ) (b : ℝ) := by
  simp only [policyLevel, Rat.cast_max, Rat.cast_add, apply_ite, Rat.cast_zero]
  have hA : (shortCap (K := ℚ) a b : ℝ) = shortCap (a:ℝ) (b:ℝ) := by
    simp [shortCap, policySlack, Rat.cast_min]
  have hB : (thirdCap (K := ℚ) b : ℝ) = thirdCap (b:ℝ) := by
    simp [thirdCap, policySlack]
  have hF : (firstBudget (K := ℚ) a b : ℝ) = firstBudget (a:ℝ) (b:ℝ) := by
    simp [firstBudget, policySlack, hA]
  have hG : (secondBudget (K := ℚ) a b : ℝ) = secondBudget (a:ℝ) (b:ℝ) := by
    simp [secondBudget, policySlack, hA]
  have hJ : (jointBudget (K := ℚ) a b : ℝ) = jointBudget (a:ℝ) (b:ℝ) := by
    simp [jointBudget, hF,hG,hB,Rat.cast_min]
  have hTwo : (afterTwo (K := ℚ) a b : ℝ) = afterTwo (a:ℝ) (b:ℝ) := by
    simp [afterTwo,hJ,hF,hG,hA,Rat.cast_min]
  have hFour : (afterFour (K := ℚ) a b : ℝ) = afterFour (a:ℝ) (b:ℝ) := by
    simp [afterFour,hJ,hF,hG,hA,hB,Rat.cast_min]
  have hS : (secondOnly (K := ℚ) a b : ℝ) = secondOnly (a:ℝ) (b:ℝ) := by
    simp [secondOnly,hF,hG,Rat.cast_min]
  have hT : (thirdOnly (K := ℚ) a b : ℝ) = thirdOnly (a:ℝ) (b:ℝ) := by
    simp [thirdOnly,hB,hF,hG,Rat.cast_min]
  simp only [hA,hS,hT,hTwo,hFour]
  have h₁ : (thirdCap b ≤ afterTwo a b) ↔ thirdCap (b:ℝ) ≤ afterTwo (a:ℝ) (b:ℝ) := by
    rw [← hB, ← hTwo, Rat.cast_le]
  have h₂ : (thirdCap b ≤ afterFour a b) ↔ thirdCap (b:ℝ) ≤ afterFour (a:ℝ) (b:ℝ) := by
    rw [← hB, ← hFour, Rat.cast_le]
  simp only [h₁,h₂]
  by_cases h : thirdCap (b:ℝ) ≤ afterFour (a:ℝ) (b:ℝ) <;> simp [h]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem grid_level_rational : ∀ i : Fin gridSize, 0 < gridLevel i ∧ gridLevel i < 62/100 := by
  decide +kernel

theorem grid_level_pos (i : Fin gridSize) : 0 < (gridLevel i : ℝ) := by
  exact_mod_cast (grid_level_rational i).1

theorem grid_level_lt (i : Fin gridSize) : (gridLevel i : ℝ) < 62/100 := by
  have h : (gridLevel i : ℝ) < ((62/100 : ℚ):ℝ) := Rat.cast_lt.mpr (grid_level_rational i).2
  norm_num at h ⊢
  exact h

private theorem grid_step_pos : 0 < (gridStep : ℝ) := by
  norm_num [gridStep,gridStart,gridEnd,gridSize]

private theorem grid_lo_as_real (i : Fin gridSize) :
    (gridLo i : ℝ) = (gridStart : ℝ) + (gridStep : ℝ)*i.val := by
  simp [gridLo]

private theorem grid_hi_as_real (i : Fin gridSize) :
    (gridHi i : ℝ) = (gridLo i : ℝ) + (gridStep : ℝ) := by
  simp [gridHi]

theorem grid_lo_le_hi (i : Fin gridSize) : (gridLo i : ℝ) ≤ gridHi i := by
  rw [grid_hi_as_real]
  exact le_add_of_nonneg_right grid_step_pos.le

theorem grid_lo_ge (i : Fin gridSize) : (41697/100000 : ℝ) ≤ gridLo i := by
  rw [grid_lo_as_real]
  have h := mul_nonneg grid_step_pos.le (Nat.cast_nonneg (α := ℝ) i.val)
  norm_num [gridStart] at h ⊢
  linarith only [h]

theorem grid_hi_le (i : Fin gridSize) : (gridHi i : ℝ) ≤ 99999997/200000000 := by
  rw [grid_hi_as_real, grid_lo_as_real]
  have hi : (i.val : ℝ) ≤ 511 := by exact_mod_cast (show i.val ≤ 511 by have := i.isLt; simpa [gridSize, Nat.lt_succ_iff] using this)
  have h := mul_le_mul_of_nonneg_left hi grid_step_pos.le
  norm_num [gridStep, gridStart, gridEnd, gridSize] at h ⊢
  linarith only [h]

theorem grid_covers {x : ℝ} (ha : (41697/100000 : ℝ) ≤ x) (hb : x ≤ 99999997/200000000) :
    ∃ i : Fin gridSize, (gridLo i : ℝ) ≤ x ∧ x ≤ gridHi i := by
  let y := (x - (gridStart : ℝ))/(gridStep : ℝ)
  let n := ⌊y⌋₊
  have hy : 0 ≤ y := by dsimp [y]; exact div_nonneg (by norm_num [gridStart]; linarith only [ha]) grid_step_pos.le
  have hn := Nat.floor_le hy
  have hm := Nat.lt_floor_add_one y
  have hlow := (le_div_iff₀ grid_step_pos).mp hn
  have hhigh := (div_lt_iff₀ grid_step_pos).mp hm
  by_cases hn' : n < gridSize
  · refine ⟨⟨n,hn'⟩, ?_, ?_⟩
    · rw [grid_lo_as_real]
      show (gridStart : ℝ) + (gridStep : ℝ)*(n:ℝ) ≤ x
      linarith only [hlow]
    · rw [grid_hi_as_real,grid_lo_as_real]
      show x ≤ (gridStart : ℝ) + (gridStep : ℝ)*(n:ℝ) + gridStep
      linarith only [hhigh]
  · have hg : (512:ℝ) ≤ n := by
      exact_mod_cast (show 512 ≤ n from le_of_not_gt hn')
    have hh := mul_le_mul_of_nonneg_right hg grid_step_pos.le
    refine ⟨⟨511,by decide⟩,?_,?_⟩
    · rw [grid_lo_as_real]
      norm_num [gridStart,gridStep,gridEnd,gridSize] at hlow hh ⊢
      linarith only [hlow,hh]
    · rw [grid_hi_as_real,grid_lo_as_real]
      norm_num [gridStart,gridStep,gridEnd,gridSize]
      exact hb

theorem grid_packs (i : Fin gridSize) {t : ℝ}
    (ht : (gridLo i : ℝ) ≤ t) (ht' : t ≤ gridHi i) : HasPacking t (gridLevel i) := by
  rw [gridLevel, rat_cast_policy]
  refine policy_packs (grid_lo_ge i) (grid_hi_le i) ht ht' ?_
  rw [← rat_cast_policy]
  exact (grid_level_lt i).le

def massBoundQ (a b : ℚ) : ℚ := ((1+1/10^9)*((b+1/10^10)/a)-1)/(1-b)

noncomputable def wideMassBound (a b : ℝ) : ℝ :=
  ((1+1/10^9)*((b+1/10^10)/a)-1)/(1-b)

private theorem massBound_cast (a b : ℚ) :
    (massBoundQ a b : ℝ) = wideMassBound (a:ℝ) (b:ℝ) := by
  norm_num [massBoundQ,wideMassBound]

private def priceQ (i : Fin gridSize) : ℚ :=
  (4/gridLevel i + meshSlack)*(1-1/(2*(1+meshSlack))+meshSlack)*(1+meshSlack) *
    massBoundQ (gridLo i) (gridHi i)

noncomputable def gridPrice (i : Fin gridSize) : ℝ :=
  wideCoef (gridLevel i) meshSlack * wideMassBound (gridLo i) (gridHi i)

private theorem price_cast (i : Fin gridSize) : (priceQ i : ℝ) = gridPrice i := by
  norm_num [priceQ,gridPrice,wideCoef,wideRate,TwinSwitch.Finish.ratio,massBound_cast]

private def rounded (i : Fin gridSize) : ℤ := ⌈priceQ i * 10^10⌉

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem rounded_sum : (∑ i : Fin gridSize, rounded i) = 11459407524 := by
  decide +kernel

theorem grid_price_sum : (∑ i : Fin gridSize, gridPrice i) ≤ 11459407524/10^10 := by
  have hsum : (∑ i : Fin gridSize, (rounded i : ℝ)) = 11459407524 := by
    exact_mod_cast rounded_sum
  calc
    _ ≤ ∑ i : Fin gridSize, (rounded i : ℝ) / 10^10 := by
      apply sum_le_sum
      intro i _
      have h := Int.le_ceil (priceQ i * 10^10)
      have h' : (priceQ i : ℝ) * 10^10 ≤ (rounded i : ℝ) := by
        exact_mod_cast h
      rw [← price_cast, le_div_iff₀ (by norm_num : (0 : ℝ) < 10^10)]
      exact h'
    _ = _ := by rw [← sum_div, hsum]

end Chen1715.Tail

end PartTailGrid

section PartTailBandMass

open Finset Filter Real ChenCore TwinSwitch TwinSwitch.Sieve TwinSwitch.Finish
open scoped Classical

namespace Chen1715.Tail

theorem wide_windowMass {a b : ℝ} (ha₀ : 41697/100000 ≤ a) (hab : a ≤ b)
    (hb₀ : b ≤ 1/2) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, WideShort X a b p) →
      (∑ p ∈ S, TwinSwitch.Finish.mass X p) ≤ wideMassBound a b := by
  have ha : 0 < a := by linarith [ha₀]
  have hb : 0 < 1 - b := by linarith [hb₀]
  filter_upwards [wide_thresholds (η := 1/1000000) (by norm_num) (by norm_num),
    Cost.large_condition ha (by norm_num : (0:ℝ)<1/10^9)] with X hX hP
  intro S hS
  let w := (X:ℝ) ^ a
  let z := (X:ℝ) ^ (b + 1/10^10)
  have hx := hX.1
  have hx₀ : (0:ℝ) < X := by linarith
  have hl := Real.log_pos hx
  have hw : 1 < w := Real.one_lt_rpow hx ha
  have hwz : w ≤ z :=
    Real.rpow_le_rpow_of_exponent_le hx.le (by linarith [hab])
  have hspec (p : ℕ) (hp : p ∈ S) : 2 < p ∧ w ≤ (p:ℝ) ∧ (p:ℝ) < z := by
    have hs := hS p hp
    have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr hs.1.pos
    have hw' : w ≤ (p:ℝ) := by
      rw [← Real.log_le_log_iff (by unfold w; positivity) hp₀]
      unfold w
      rw [Real.log_rpow hx₀]
      exact hs.2.1
    have hz' : (p:ℝ) < z := by
      rw [← Real.log_lt_log_iff hp₀ (by unfold z; positivity)]
      unfold z
      rw [Real.log_rpow hx₀]
      linarith only [hl,hs.2.2]
    have hp' : 101 ≤ (p:ℝ) := by
      refine (Real.log_le_log_iff (by norm_num) hp₀).mp ?_
      exact hX.2.1.trans ((mul_le_mul_of_nonneg_right ha₀ hl.le).trans hs.2.1)
    have hp'' : 101 ≤ p := by exact_mod_cast hp'
    exact ⟨by omega,hw',hz'⟩
  have hs : 1 + ∑ p ∈ S, chenG p ≤ (1+1/10^9) * (Real.log z / Real.log w) := by
    apply Cost.sum_bound (hP z) hw hwz
    intro p hp
    obtain ⟨hp₂,hlo,hhi⟩ := hspec p hp
    have hd : ¬ p ∣ 2*1 := by
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 2*1) hd
      omega
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hhi),
      (hS p hp).1,hp₂,hd⟩,hlo⟩,hlo,hhi⟩
  have hz : Real.log z / Real.log w = (b + 1/10^10) / a := by
    unfold z w
    rw [Real.log_rpow hx₀, Real.log_rpow hx₀, mul_div_mul_right _ _ hl.ne']
  rw [hz] at hs
  unfold wideMassBound
  rw [div_eq_mul_inv]
  calc
    _ ≤ ∑ p ∈ S, chenG p * (1-b)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      have hp₂ := (hspec p hp).1
      have hp₂' : (2:ℝ) < p := by exact_mod_cast hp₂
      have hlo : (1:ℝ) < p := by linarith
      have hhi : Real.log p / Real.log X ≤ b := (div_le_iff₀ hl).mpr (hS p hp).2.2
      unfold TwinSwitch.Finish.mass TwinSwitch.Finish.kernel chenG
      rw [ite_eq_left hp₂, one_div]
      have hh : 0 < 1 - Real.log p / Real.log X := by linarith
      exact mul_le_mul (inv_anti₀ (by linarith : (0:ℝ)<p-1) (by linarith))
        (inv_anti₀ hb (by linarith)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith only [hs]

end Chen1715.Tail

end PartTailBandMass

section PartTailBand

open Finset Filter Real ChenCore TwinSwitch TwinSwitch.Sieve TwinSwitch.Finish
open scoped Classical

namespace Chen1715.Tail

theorem wide_windowCard (i : Fin gridSize) :
    ∀ᶠ X : ℕ in atTop, ∀ T : Finset (ℕ × ℕ),
      (∀ z ∈ T, WideShort X (gridLo i) (gridHi i) z.1 ∧ Pair X z) →
      (T.card : ℝ) ≤ gridPrice i * TwinSwitch.Finish.scale X + (steps X meshSlack : ℝ) * (3 * err X) := by
  have he : (0 : ℝ) < meshSlack := by norm_num [meshSlack]
  have he' : (meshSlack : ℝ) ≤ 1/100 := by norm_num [meshSlack]
  have ha := grid_lo_ge i
  have hb := grid_hi_le i
  have hb' := hb.trans (by norm_num : (99999997/200000000 : ℝ) ≤ 1/2)
  have hθ := grid_level_pos i
  filter_upwards [wide_thresholds he he',
    wide_rect_at ha hb hθ (grid_level_lt i) he (fun _ => grid_packs i),
    wide_windowMass ha (grid_lo_le_hi i) hb'] with X hX hr hw
  intro T ht
  have hu : (∑ p ∈ T.image Prod.fst, TwinSwitch.Finish.mass X p) ≤
      wideMassBound (gridLo i) (gridHi i) := by
    refine hw _ ?_
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact (ht z hz).1
  refine (wide_many_cells ha hb' hθ he he' hX hr T ht).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (wideCoef_pos hθ he he').le)
    (TwinSwitch.Finish.scale_pos hX.1).le) _

private theorem wide_overhead {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, (k : ℝ) * (steps X η * (3 * err X)) ≤ ε * TwinSwitch.Finish.scale X := by
  have hlog : 0 < log (1+η) := log_pos (by linarith)
  have hx : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually (eventually_ge_atTop 1),
    hx.eventually (eventually_ge_atTop ((6*k/ε) * ((log (1+η))⁻¹ + 1)))] with X h₁ h₂
  have hl : 0 < log X := by linarith
  have hk : (steps X η : ℝ) ≤ ((log (1+η))⁻¹ + 1)*log X := by
    unfold steps key
    rw [Nat.cast_add, Nat.cast_one]
    have hm := Nat.floor_le (div_pos hl hlog).le
    simp only [div_eq_mul_inv] at hm ⊢
    linarith
  have hmain : 3*k*(steps X η : ℝ) ≤ ε*twinConst*(log X)^2 := by
    have ht := mul_le_mul_of_nonneg_right twinConst_ge_half (sq_nonneg (log X))
    have h₂' : (6*(k:ℝ))*((log (1+η))⁻¹+1) ≤ log X*ε := by
      rw [div_mul_eq_mul_div] at h₂
      exact (div_le_iff₀ hε).mp h₂
    have ha := mul_le_mul_of_nonneg_right h₂' hl.le
    have hb := mul_le_mul_of_nonneg_left hk (show 0 ≤ 3*(k:ℝ) by positivity)
    have hc := mul_le_mul_of_nonneg_left ht hε.le
    nlinarith only [ha,hb,hc]
  unfold err TwinSwitch.Finish.scale
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hmain (Nat.cast_nonneg (α := ℝ) X)]

set_option maxRecDepth 4096 in
theorem wide_band_count :
    ∀ᶠ X : ℕ in atTop, ∀ T : Finset (ℕ × ℕ),
      (∀ z ∈ T, WideShort X (41697/100000) (99999997/200000000) z.1 ∧ Pair X z) →
      (T.card : ℝ) ≤ (57298/50000 : ℝ) * TwinSwitch.Finish.scale X := by
  have hb := eventually_all.mpr wide_windowCard
  have hη : (0:ℝ) < meshSlack := by norm_num [meshSlack]
  have he : (0:ℝ) < 1/100000 := by norm_num
  filter_upwards [hb, wide_overhead hη he gridSize, eventually_ge_atTop 2] with X hX hE h₂
  intro T hT
  have hx : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hl := log_pos hx
  let U := fun i : Fin gridSize => T.filter (fun z => WideShort X (gridLo i) (gridHi i) z.1)
  have hc : T ⊆ univ.biUnion U := by
    intro z hz
    have hf := (hT z hz).1
    obtain ⟨i,hi,hi'⟩ := grid_covers ((le_div_iff₀ hl).mpr hf.2.1) ((div_le_iff₀ hl).mpr hf.2.2)
    exact mem_biUnion.mpr ⟨i,mem_univ i,mem_filter.mpr
      ⟨hz,hf.1,(le_div_iff₀ hl).mp hi,(div_le_iff₀ hl).mp hi'⟩⟩
  have hsub : (T.card : ℝ) ≤ ∑ i : Fin gridSize, ((U i).card : ℝ) := by
    exact_mod_cast (card_le_card hc).trans (card_biUnion_le (s := univ) (t := U))
  have hsum := sum_le_sum (s := (univ : Finset (Fin gridSize)))
    (fun i _ => hX i (U i) (fun z hz => ⟨(mem_filter.mp hz).2,(hT z (mem_filter.mp hz).1).2⟩))
  rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hsum
  have hs := (TwinSwitch.Finish.scale_pos hx).le
  have hconst := mul_le_mul_of_nonneg_right grid_price_sum hs
  linarith only [hsub,hsum,hconst,hE, mul_nonneg hs (by norm_num : (0:ℝ) ≤
    57298/50000 - (11459407524/10^10+1/100000))]

end Chen1715.Tail

end PartTailBand
