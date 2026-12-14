import Conjectures.TwinPrimes.RefinedChenCount1715218.WeightPack027
import Conjectures.TwinPrimes.RefinedChenCount1715218.WeightPack029
import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack030
import Conjectures.TwinPrimes.RefinedChenCount1715218.NormalPack021
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartWeightReady

open Finset Filter Real Dyadic2k.RI TwinSwitch.Sieve
open Chen1715.Base Chen1715.Prime
open scoped Classical

namespace Chen1715.Weight

noncomputable def rank (u : ℝ) : ℕ := ⌈1/u⌉₊

noncomputable def admissible (u : ℝ) : ℕ → Finset ℕ → (ℕ → ℝ) → Prop :=
  Eligible (u/2) (rank u+2) ((rank u+1)^2+1) ((rank u+1:ℕ):ℝ)

 
noncomputable def highAdmissible (u : ℝ) : ℕ → Finset ℕ → (ℕ → ℝ) → Prop :=
  fun k Q c =>
    ∃ (Q₀ : Finset ℕ) (D : ℕ), admissible u k Q₀ c ∧
      Q = Q₀.filter (fun n => D < n) ∧
      (((2^k:ℕ):ℝ))^(1/2-1/10^14:ℝ) ≤ (D:ℝ)+1 ∧ D ≤ 2^k

private theorem rank_cost_lift {X H D K : ℕ}
    (hX : 1 < X) (hH : X ≤ H) {P : Finset ℕ} {b : Bool} {keep : Finset ℕ → Prop}
    (h : (∑ n : Fin (K+1), (keptBoxes P X n.val D b keep).card*rosserBoxPrice X n.val) ≤
      (K+1:ℕ)*(log (X:ℝ))^((K+1)^2+1)) :
    (∑ n : Fin (K+1), (keptBoxes P X n.val D b keep).card*rosserBoxPrice X n.val) ≤
      (K+1:ℕ)*(log (H:ℝ))^((K+1)^2+1) :=
  h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_natCast_nonneg _)
      (Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (Nat.cast_le.mpr hH)) _)
    (by positivity))

private theorem lower_support (X : ℕ) (u : ℝ) (n : ℕ)
    (h : baseWeight X u n ≠ 0) : Odd n ∧ n ≤ lowerLevel X := by
  have h₀ : ∀ p ∈ large X u, p.Prime ∧ Odd p := fun p hp =>
    let h := large_prime hp
    ⟨h.1,h.1.odd_of_ne_two h.2.ne'⟩
  exact let h := rosserArithmeticWeight_support (large X u) (lowerLevel X) false h₀ h
    ⟨h.2.1,h.2.2.1.le⟩

private theorem mark_support (X j : ℕ) (u : ℝ) (n : ℕ)
    (h : markedWeight X j u n ≠ 0) : Odd n ∧ n ≤ markLevel X j := by
  by_contra hn
  exact h (trimmed_range X j (large X u) (markLevel X j) (fun _ hp => large_prime hp) n hn)

private theorem lower_abs (X : ℕ) (u : ℝ) (n : ℕ) : |baseWeight X u n| ≤ 1 :=
  rosserArithmeticWeight_abs_le_one _ _ _ _

private theorem mark_abs (X j : ℕ) (u : ℝ) (n : ℕ) : |markedWeight X j u n| ≤ 1 :=
  trimmed_abs _ _ _ _ _

private theorem seed_abs_div {f : ArithmeticFunction ℝ} (h : ∀ n, |f n| ≤ 1)
    (n : ℕ) : ‖rChen_asComplex f n‖ ≤ (n.divisors.card:ℝ)^1 := by
  rw [asComplex_apply,Complex.norm_real,Real.norm_eq_abs,pow_one]
  by_cases hn : n = 0
  · simp [hn]
  exact (h n).trans (by exact_mod_cast
    (Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn⟩⟩))

private theorem bin_exists {X j : ℕ} (hj : j ∈ Chen1715.Normal.bins X) :
    (markBin X j).Nonempty := by
  obtain ⟨p,hp,h⟩ := mem_image.mp hj
  exact ⟨p,mem_filter.mpr ⟨hp,h⟩⟩

private theorem mark_seed_cap {X U j : ℕ} (hx : 1 < (X:ℝ)) (hU : (U:ℝ) ≤ (X:ℝ)^(1/10^7:ℝ)) :
    ((binEnd j*U:ℕ):ℝ) ≤ (X:ℝ)^(tag X j+1/10^7) := by
  rw [Nat.cast_mul,end_eq_rpow hx,Real.rpow_add (zero_lt_one.trans hx)]
  gcongr

set_option maxHeartbeats 1300000 in
theorem eligible_lower {X U k : ℕ} {u : ℝ} (hX : 4 ≤ X) (hXH : X ≤ 2^k)
    (hHX : 2^k ≤ 4*X) (hu : 0 < u)
    (hlevels : Levels X) (hfit : Geometry X u)
    (hcost : ∀ (P : Finset ℕ) (D : ℕ) (b : Bool) (keep : Finset ℕ → Prop),
      (∑ n : Fin (rank u+1), (keptBoxes P X n.val D b keep).card*rosserBoxPrice X n.val) ≤
        (rank u+1:ℕ)*(log (X:ℝ))^((rank u+1)^2+1))
    {seed : ArithmeticFunction ℝ} (hseed : Chen1715.Normal.Seed u X U seed)
    (hU : (U:ℝ) ≤ (X:ℝ)^(1/10^7:ℝ)) :
    admissible u k (oddModuli (U*lowerLevel X)) (fun n => (seed*baseWeight X u) n) := by
  intro t ht ht'
  let H := 2^k
  let P := large X u
  let D := lowerLevel X
  let K := rank u
  let keep := fun _ : Finset ℕ => True
  have hx : 1 < X := by omega
  have hH : X ≤ H := hXH
  have hp := prime_ranges hX hHX hu
  have hpack {n : ℕ} (j : Fin n → ℕ) (_ : n ≤ K) (hj : j ∈ keptBoxes P X n D false keep) :
      ∃ (L R S : Finset (Fin n)) (q r s : ℝ),
        L ∪ (R ∪ S) = univ ∧ Disjoint L (R ∪ S) ∧ Disjoint R S ∧ Shape t q r s ∧
        U*(∏ i ∈ L, binEnd (j i)) ≤ cutoff H q ∧
        (∏ i ∈ R, binEnd (j i)) ≤ cutoff H r ∧ (∏ i ∈ S, binEnd (j i)) ≤ cutoff H s := by
    obtain ⟨x,hxj,hxc,_⟩ := keptBox_witness hj
    have hxmem (i : Fin n) := (mem_filter.mp (Fintype.mem_piFinset.mp hxj i)).1
    have hjmem (i : Fin n) := (mem_filter.mp (Fintype.mem_piFinset.mp hxj i)).2
    obtain ⟨L,R,S,hL,hLR,hRS,hs⟩ := hfit.initial ht ht' hxmem hxc
    obtain ⟨hcL,hcR,hcS⟩ := dyadic_caps (by exact_mod_cast hx) hH
      (μ := 0) (κ := 1/10^7) (by simpa using hU) (by norm_num) hjmem L R S
    exact ⟨L,R,S,_,_,_,hL,hLR,hRS,hs,(by simpa only [zero_add] using hcL),hcR,hcS⟩
  have h := seeded_rank_expansion P false keep
    (fun _ _ _ _ _ _ => Iff.rfl) (rChen_asComplex seed) hu hx hlevels.initial.1 hlevels.initial.2 (K:=K)
    (le_refl _) hp (fun d hd => by simp [hseed.range d (fun h => hd.not_ge h.2)])
    (seed_abs_div hseed.bounded)
    (rank_cost_lift hx hH (hcost P D false keep)) hpack
  have he (n : ℕ) :
      oddRestriction (oddModuli (U*D)) (fun d => (seed*baseWeight X u) d) n =
        ∑ d ∈ n.divisors, rChen_asComplex seed d*(keptRosser P D false keep (n/d):ℂ) := by
    rw [oddRestriction_convolution (fun d hd => by by_contra h; exact hd (hseed.range d h))
      (lower_support X u) n,cast_convolution]
    simp only [baseWeight, rosserArithmeticWeight, ArithmeticFunction.coe_mk, keptRosser,
      D, P, keep, ite_true]
  have h' := h.congr (fun n _ => he n)
  have hK : 1 + K + 1 = rank u+2 := by dsimp [K]; omega
  rw [hK] at h'
  exact h'

set_option maxHeartbeats 1500000 in
theorem eligible_mark {X U j k : ℕ} {u : ℝ} (hX : 4 ≤ X) (hXH : X ≤ 2^k)
    (hHX : 2^k ≤ 4*X) (hu : 0 < u)
    (hlevels : Levels X) (hfit : Geometry X u) (hj : j ∈ Chen1715.Normal.bins X)
    (hcost : ∀ (P : Finset ℕ) (D : ℕ) (b : Bool) (keep : Finset ℕ → Prop),
      (∑ n : Fin (rank u+1), (keptBoxes P X n.val D b keep).card*rosserBoxPrice X n.val) ≤
        (rank u+1:ℕ)*(log (X:ℝ))^((rank u+1)^2+1))
    {seed : ArithmeticFunction ℝ} (hseed : Chen1715.Normal.Seed u X U seed)
    (hU : (U:ℝ) ≤ (X:ℝ)^(1/10^7:ℝ)) :
    admissible u k (productModuli (markBin X j) (oddModuli (U*markLevel X j)))
      (markCoefficient (markBin X j) (oddModuli (U*markLevel X j))
        (seed*markedWeight X j u : ArithmeticFunction ℝ)) := by
  intro t ht ht'
  let H := 2^k
  let P := large X u
  let D := markLevel X j
  let K := rank u
  let R₀ := markBin X j
  let U' := binEnd j*U
  let keep := survives X j
  let seed' := mark (· ∈ R₀)*seed
  have hx : 1 < X := by omega
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  have hH : X ≤ H := hXH
  have hp := prime_ranges hX hHX hu
  have hR₀ := bin_exists hj
  have hpack {n : ℕ} (i : Fin n → ℕ) (_ : n ≤ K) (hi : i ∈ keptBoxes P X n D true keep) :
      ∃ (L R S : Finset (Fin n)) (q r s : ℝ),
        L ∪ (R ∪ S) = univ ∧ Disjoint L (R ∪ S) ∧ Disjoint R S ∧ Shape t q r s ∧
        U'*(∏ k ∈ L, binEnd (i k)) ≤ cutoff H q ∧
        (∏ k ∈ R, binEnd (i k)) ≤ cutoff H r ∧ (∏ k ∈ S, binEnd (i k)) ≤ cutoff H s := by
    obtain ⟨x,hxj,hxc,hkeep⟩ := keptBox_witness hi
    have hxmem (i : Fin n) := (mem_filter.mp (Fintype.mem_piFinset.mp hxj i)).1
    have hjmem (i : Fin n) := (mem_filter.mp (Fintype.mem_piFinset.mp hxj i)).2
    obtain ⟨L,R,S,hL,hLR,hRS,hs⟩ := hfit.marked ht ht' hR₀ hxmem hxc hkeep
    obtain ⟨hcL,hcR,hcS⟩ := dyadic_caps hx' hH (μ := tag X j) (κ := 1/10^7) (mark_seed_cap hx' hU)
      (by linarith [label_nonneg hx' j]) hjmem L R S
    exact ⟨L,R,S,_,_,_,hL,hLR,hRS,hs,hcL,hcR,hcS⟩
  have hseed' (d : ℕ) (hd : U' < d) : rChen_asComplex seed' d = 0 := by
    rw [asComplex_apply, mark_convolution_support
      (fun p hp => markBin_end hp) (fun n hn => hseed.range n (fun h => hn.not_ge h.2)) hd,
      Complex.ofReal_zero]
  have hb' (d : ℕ) : ‖rChen_asComplex seed' d‖ ≤ (d.divisors.card:ℝ)^1 := by
    rw [asComplex_apply,Complex.norm_real,Real.norm_eq_abs,pow_one]
    exact mark_convolution_abs_le_divisors (· ∈ R₀) seed hseed.bounded _
  obtain ⟨hD,hDX⟩ := hlevels.marked j hR₀
  have h := seeded_rank_expansion P true keep (fun _ _ _ => survives_congr) (rChen_asComplex seed')
    hu hx hD hDX (K:=K) (le_refl _) hp hseed' hb'
    (rank_cost_lift hx hH (hcost P D true keep)) hpack
  have he (n : ℕ) (ho : Odd n) :
      oddRestriction (productModuli R₀ (oddModuli (U*D)))
        (markCoefficient R₀ (oddModuli (U*D)) (seed*markedWeight X j u : ArithmeticFunction ℝ)) n =
        ∑ d ∈ n.divisors, rChen_asComplex seed' d*(keptRosser P D true keep (n/d):ℂ) := by
    rw [oddRestriction_markCoefficient (fun _ hp => (markBin_prime hp).1) ho.pos
      (fun d hd => convolution_odd_le
        (fun d hd => by by_contra h; exact hd (hseed.range d h)) (mark_support X j u) hd),
      ← mul_assoc, cast_convolution]
    rfl
  have h' := h.congr he
  have hK : 1 + K + 1 = rank u+2 := by dsimp [K]; omega
  rw [hK] at h'
  exact h'

end Chen1715.Weight

end PartWeightReady

section PartWeightAP

open Finset Filter Real Dyadic2k.RI
open Chen1715.Base Chen1715.Prime
open scoped Classical

namespace Chen1715.Weight

 
def APInput (u : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∃ k : ℕ, X ≤ 2^k ∧ 2^k ≤ 4*X ∧
    ∀ (Q : Finset ℕ) (c : ℕ → ℝ), admissible u k Q c →
      (∀ q ∈ Q, Odd q ∧ (q:ℝ) ≤ (((2^k:ℕ):ℝ))^(5815/10000:ℝ)) →
      (∀ q ∈ Q, |c q| ≤ 3*(q.divisors.card:ℝ)^2) →
      |∑ q ∈ Q, c q*Prime.logError X q| ≤ (X:ℝ)/(log X)^4

private theorem lower_modulus {X H U d : ℕ} (hx : 1 < (X:ℝ)) (hH : X ≤ H)
    (hu : (U:ℝ) ≤ (X:ℝ)^(1/10^7:ℝ)) (hd : d ∈ oddModuli (U*lowerLevel X)) :
    Odd d ∧ (d:ℝ) ≤ (H:ℝ)^(5815/10000:ℝ) := by
  have hx0 := zero_lt_one.trans hx
  have hU : ((lowerLevel X:ℕ):ℝ) ≤ (X:ℝ)^dLower := Nat.floor_le (by positivity)
  refine ⟨(mem_filter.mp hd).2,?_⟩
  calc
    _ ≤ (U:ℝ)*lowerLevel X := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).2
    _ ≤ (X:ℝ)^(1/10^7:ℝ)*(X:ℝ)^dLower := by gcongr
    _ = (X:ℝ)^(1/10^7+dLower) := (Real.rpow_add hx0 _ _).symm
    _ ≤ (X:ℝ)^(5815/10000:ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num [dLower])
    _ ≤ _ := Real.rpow_le_rpow hx0.le (Nat.cast_le.mpr hH) (by norm_num)

private theorem marked_modulus {X H U j q : ℕ} (hx : 1 < (X:ℝ)) (hH : X ≤ H)
    (hu : (U:ℝ) ≤ (X:ℝ)^(1/10^7:ℝ))
    (hq : q ∈ productModuli (markBin X j) (oddModuli (U*markLevel X j))) :
    Odd q ∧ (q:ℝ) ≤ (H:ℝ)^(5815/10000:ℝ) := by
  obtain ⟨⟨r,d⟩,hrd,rfl⟩ := mem_image.mp hq
  obtain ⟨hr,hd⟩ := mem_product.mp hrd
  have hx0 := zero_lt_one.trans hx
  have hU : (markLevel X j:ℝ) ≤ (X:ℝ)^(dMark-tag X j) := Nat.floor_le (by positivity)
  have hr' : (r:ℝ) ≤ (X:ℝ)^tag X j := (Nat.cast_le.mpr (markBin_end hr)).trans_eq (end_eq_rpow hx _)
  have hd' : (d:ℝ) ≤ (U:ℝ)*markLevel X j := by
    exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).2
  refine ⟨(markBin_prime hr).2.mul (mem_filter.mp hd).2,?_⟩
  push_cast
  calc
    _ ≤ (X:ℝ)^(tag X j)*((X:ℝ)^(1/10^7:ℝ)*(X:ℝ)^(dMark-tag X j)) := by
      exact mul_le_mul hr' (hd'.trans (by gcongr)) (by positivity) (by positivity)
    _ = (X:ℝ)^(1/10^7+dMark) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1
      ring
    _ ≤ (X:ℝ)^(5815/10000:ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num [dMark])
    _ ≤ _ := Real.rpow_le_rpow hx0.le (Nat.cast_le.mpr hH) (by norm_num)

private theorem lower_coefficient {X U d : ℕ} {u : ℝ} {seed : ArithmeticFunction ℝ}
    (hs : Chen1715.Normal.Seed u X U seed) (hd : d ∈ oddModuli (U*lowerLevel X)) :
    |(seed*baseWeight X u) d| ≤ 3*(d.divisors.card:ℝ)^2 := by
  have h := convolution_abs (g := baseWeight X u) hs.bounded
    (rosserArithmeticWeight_abs_le_one (large X u) (lowerLevel X) false) d
  have hd₀ := (mem_filter.mp hd).2.pos.ne'
  have hcard : (1:ℝ) ≤ d.divisors.card := by exact_mod_cast
    (Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hd₀⟩⟩)
  exact h.trans (by nlinarith [mul_nonneg (zero_le_one.trans hcard) (sub_nonneg.mpr hcard)])

private theorem marked_coefficient {X U j q : ℕ} {u : ℝ} {seed : ArithmeticFunction ℝ}
    (hs : Chen1715.Normal.Seed u X U seed)
    (hq : q ∈ productModuli (markBin X j) (oddModuli (U*markLevel X j))) :
    |markCoefficient (markBin X j) (oddModuli (U*markLevel X j))
      (seed*markedWeight X j u : ArithmeticFunction ℝ) q| ≤ 3*(q.divisors.card:ℝ)^2 := by
  have hq₀ : 0 < q := by
    obtain ⟨⟨r,d⟩,hrd,rfl⟩ := mem_image.mp hq
    obtain ⟨hr,hd⟩ := mem_product.mp hrd
    exact Nat.mul_pos (markBin_prime hr).1.pos (mem_filter.mp hd).2.pos
  have hh := abs_markCoefficient_le (markBin X j) (oddModuli (U*markLevel X j))
    (seed*markedWeight X j u : ArithmeticFunction ℝ) 1 hq₀
    (fun d _ => by simpa only [pow_one,markedWeight] using
      convolution_abs hs.bounded (trimmed_abs _ _ _ _) d)
  norm_num at hh
  exact hh.trans (by nlinarith [sq_nonneg (q.divisors.card:ℝ)])

theorem AP_ready {u : ℝ} (hu : 0 < u)
    (hgeometry : ∀ᶠ X : ℕ in atTop, Geometry X u) (hAP : APInput u) :
    ∀ᶠ X : ℕ in atTop, ∀ U : ℕ, (U:ℝ) ≤ (X:ℝ)^(1/10^7:ℝ) →
      ∀ seed : ArithmeticFunction ℝ, Chen1715.Normal.Seed u X U seed →
        Chen1715.Normal.AP u X U seed := by
  filter_upwards [eventually_ge_atTop 4,eventually_levels,hgeometry,hAP,
    eventually_keptBoxes_cost (rank u)] with X hX hlevels hgeometry happ hcost
  obtain ⟨k,hXH,hHX,hsave⟩ := happ
  intro U hU seed hs
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  constructor
  · exact hsave _ _ (eligible_lower hX hXH hHX hu hlevels hgeometry hcost hs hU)
      (fun _ => lower_modulus hx hXH hU) (fun _ => lower_coefficient hs)
  · intro j hj
    exact hsave _ _ (eligible_mark hX hXH hHX hu hlevels hgeometry hj hcost hs hU)
      (fun _ => marked_modulus hx hXH hU) (fun _ => marked_coefficient hs)

end Chen1715.Weight

end PartWeightAP

section PartWeightHigh

open Finset Real Filter Dyadic2k.RI TwinSwitch.RChenDisp
open scoped Classical

namespace Chen1715.Weight

 
def HighTest (H : ℕ) (t u : ℝ) (B : ℕ) (E : ℕ → ℂ) (err : ℝ) : Prop :=
  ∀ {q r s : ℝ}, Shape t q r s →
    ∀ i ∈ dyadIndices (cutoff H q), ∀ j ∈ dyadIndices (cutoff H r),
      ∀ k ∈ dyadIndices (cutoff H s),
        (H:ℝ)^(1/2-1/10^14:ℝ) ≤ ((8*2^i*2^j*2^k:ℕ):ℝ) →
        ∀ a b c : ℕ → ℂ,
          (∀ n, ‖a n‖ ≤ (n.divisors.card:ℝ)^B) →
          (∀ n, ‖b n‖ ≤ (n.divisors.card:ℝ)^B) →
          (∀ n, ‖c n‖ ≤ (n.divisors.card:ℝ)^B) →
          (∀ n, a n ≠ 0 → dyadCut (cutoff H q) i n) →
          (∀ n, b n ≠ 0 → dyadCut (cutoff H r) j n) →
          (∀ n, c n ≠ 0 → dyadCut (cutoff H s) k n) →
          (∀ v ∈ dyadWindow j, ∀ w ∈ dyadWindow k, b v*c w ≠ 0 →
            ∀ p, p.Prime → p ∣ v*w → (H:ℝ)^u ≤ p) →
          ‖∑ p ∈ dyadWindow i, ∑ v ∈ dyadWindow j, ∑ w ∈ dyadWindow k,
            a p*b v*c w*E (p*v*w)‖ ≤ err

theorem integer_log_three_cut {p v w D U : ℕ} (hp : 0 < p) (hv : 0 < v) (hw : 0 < w)
    (hD : 2 ≤ D+1) (hU : 5*(D+1) ≤ U) :
    p*v*w ≤ D ↔ integerLog U p + integerLog U v + integerLog U w ≤ ⌊(U:ℝ)*log (D+1:ℕ)⌋₊ := by
  have h := integer_log_cut (univ : Finset (Fin 3)) ![p,v,w] (by
    intro i _
    fin_cases i <;> assumption) hD (by simpa using hU)
  rw [Fin.prod_univ_three, Fin.sum_univ_three] at h
  exact (show p*v*w ≤ D ↔ p*v*w < D+1 by omega).trans (by
    simpa [add_assoc,mul_assoc] using h)

private theorem log_grid_bound {H n U : ℕ} (hH : 1 ≤ H) (hn : n ≤ 2*H) :
    integerLog U n ≤ U*(2*H)+1 := by
  unfold integerLog
  apply Nat.add_le_add_right
  refine Nat.floor_le_of_le ?_
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (2*H:ℝ) by positivity)
  by_cases hz : n = 0
  · simp [hz]
  have hb : (n:ℝ) ≤ 2*(H:ℝ) := by exact_mod_cast hn
  exact (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) hb).trans (by linarith)

private theorem phase_norm {K : ℕ} [NeZero K] (f : ZMod K) (n : ℕ) :
    ‖boxPhase f n‖ = 1 := by simp [boxPhase,ZMod.stdAddChar_apply]

private theorem phase_add {K : ℕ} [NeZero K] (f : ZMod K) (p q : ℕ) :
    boxPhase f (p+q) = boxPhase f p*boxPhase f q := by
  unfold boxPhase
  rw [Nat.cast_add,add_mul,neg_add,AddChar.map_add_eq_mul]

private theorem nonzero_cut {D j n : ℕ} {a : ℕ → ℂ} (h : dyadWeight D j a n ≠ 0) :
    dyadCut D j n ∧ a n ≠ 0 := by
  by_cases hh : dyadCut D j n
  · exact ⟨hh, by simpa [dyadWeight,hh] using h⟩
  · exact (h (by simp [dyadWeight,hh])).elim

set_option maxHeartbeats 1300000 in
private theorem masked_high_box {H D i j k B : ℕ} {q r s t u err : ℝ} {E : ℕ → ℂ}
    (hH : 2 ≤ H) (hD : 1 ≤ D) (hDH : D ≤ H)
    (hcut : (H:ℝ)^(1/2-1/10^14:ℝ) ≤ (D:ℝ)+1)
    (htest : HighTest H t u B E err) (herr : 0 ≤ err) (hshape : Shape t q r s)
    (hi : i ∈ dyadIndices (cutoff H q)) (hj : j ∈ dyadIndices (cutoff H r))
    (hk : k ∈ dyadIndices (cutoff H s)) (a b c : ℕ → ℂ)
    (ha : ∀ n ∈ oddModuli (cutoff H q), ‖a n‖ ≤ (n.divisors.card:ℝ)^B)
    (hb : ∀ n ∈ oddModuli (cutoff H r), ‖b n‖ ≤ (n.divisors.card:ℝ)^B)
    (hc : ∀ n ∈ oddModuli (cutoff H s), ‖c n‖ ≤ (n.divisors.card:ℝ)^B)
    (hr : ∀ v ∈ oddModuli (cutoff H r), ∀ w ∈ oddModuli (cutoff H s), b v*c w ≠ 0 →
      ∀ p, p.Prime → p ∣ v*w → (H:ℝ)^u ≤ p) :
    ‖∑ p ∈ dyadWindow i, ∑ v ∈ dyadWindow j, ∑ w ∈ dyadWindow k,
      dyadWeight (cutoff H q) i a p * dyadWeight (cutoff H r) j b v *
        dyadWeight (cutoff H s) k c w * (if D < p*v*w then E (p*v*w) else 0)‖ ≤
      (4+2*log ((40:ℝ)*(H+1)^2))*err := by
  let a' := dyadWeight (cutoff H q) i a
  let b' := dyadWeight (cutoff H r) j b
  let c' := dyadWeight (cutoff H s) k c
  let A := dyadWindow i
  let C := dyadWindow j
  let F := dyadWindow k
  have hcoef (α : ℕ → ℂ) {T : ℕ} (m : ℕ)
      (hα : ∀ n ∈ oddModuli T, ‖α n‖ ≤ (n.divisors.card:ℝ)^B) :
      ∀ n, ‖dyadWeight T m α n‖ ≤ (n.divisors.card:ℝ)^B := by
    intro n
    by_cases hn : dyadWeight T m α n = 0
    · simp [hn]
    obtain ⟨hd,hα₀⟩ := nonzero_cut hn
    exact (norm_dyadWeight_le T m α n).trans
      (hα n (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd.2.2.pos,hd.1⟩,hd.2.2⟩))
  have ha' := hcoef a i ha
  have hb' := hcoef b j hb
  have hc' := hcoef c k hc
  have hr' : ∀ v ∈ C, ∀ w ∈ F, b' v*c' w ≠ 0 →
      ∀ p, p.Prime → p ∣ v*w → (H:ℝ)^u ≤ p := by
    intro v _ w _ h p hpr hpd
    obtain ⟨hv,hw⟩ := mul_ne_zero_iff.mp h
    obtain ⟨hv',hb₀⟩ := nonzero_cut hv
    obtain ⟨hw',hc₀⟩ := nonzero_cut hw
    exact hr v (mem_filter.mpr ⟨mem_Icc.mpr ⟨hv'.2.2.pos,hv'.1⟩,hv'.2.2⟩)
      w (mem_filter.mpr ⟨mem_Icc.mpr ⟨hw'.2.2.pos,hw'.1⟩,hw'.2.2⟩)
      (mul_ne_zero hb₀ hc₀) p hpr hpd
  have hx : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have hbnd {x : ℝ} (h : x ≤ 1) {m : ℕ} (hJ : m ∈ dyadIndices (cutoff H x)) :
      2^m ≤ H := by
    refine (dyad_scale_le hJ).trans (max_le (by omega) ?_)
    have hh : (cutoff H x : ℝ) ≤ (H:ℝ) := (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hx h).trans_eq (Real.rpow_one _))
    exact_mod_cast hh
  have hA : 2^i ≤ H := hbnd (by linarith [hshape.total,hshape.rNonneg,hshape.sNonneg]) hi
  have hC : 2^j ≤ H := hbnd (by linarith [hshape.linked,hshape.sNonneg]) hj
  have hF : 2^k ≤ H := hbnd (by linarith [hshape.linked,hshape.rNonneg]) hk
  have hlog : 0 ≤ log ((40:ℝ)*(H+1)^2) := Real.log_nonneg (by nlinarith)
  by_cases hsmall : 8*2^i*2^j*2^k ≤ D
  · have hz : ∑ p ∈ A, ∑ v ∈ C, ∑ w ∈ F, a' p*b' v*c' w*
        (if D < p*v*w then E (p*v*w) else 0) = 0 := by
      refine sum_eq_zero fun p hp => sum_eq_zero fun v hv => sum_eq_zero fun w hw => ?_
      have hh := Nat.mul_le_mul (Nat.mul_le_mul (mem_Icc.mp hp).2 (mem_Icc.mp hv).2) (mem_Icc.mp hw).2
      rw [show (2*2^i)*(2*2^j)*(2*2^k) = 8*2^i*2^j*2^k by ring] at hh
      simp [not_lt_of_ge (hh.trans hsmall)]
    change ‖_‖ ≤ _
    rw [hz,norm_zero]
    positivity
  have hlarge : (H:ℝ)^(1/2-1/10^14:ℝ) ≤ ((8*2^i*2^j*2^k:ℕ):ℝ) := hcut.trans (by
    exact_mod_cast (show D+1 ≤ 8*2^i*2^j*2^k by omega))
  have hbase := htest hshape i hi j hj k hk hlarge a' b' c' ha' hb' hc'
    (fun _ hn => (nonzero_cut hn).1) (fun _ hn => (nonzero_cut hn).1)
    (fun _ hn => (nonzero_cut hn).1) hr'
  let U := 5*(D+1)
  let K := 40*(H+1)^2
  let T := ⌊(U:ℝ)*log (D+1:ℕ)⌋₊
  have : NeZero K := ⟨by dsimp [K]; positivity⟩
  have hUk : U ≤ 5*(H+1) := by dsimp [U]; omega
  have hT : T+1 < K := by
    have hh := log_grid_bound (U := U) (by omega : 1 ≤ H)
      (show D+1 ≤ 2*H by omega)
    dsimp [integerLog] at hh
    dsimp [T,K]
    nlinarith [Nat.mul_le_mul_right (2*H) hUk]
  have hsum (p v w : ℕ) (hp : p ∈ A) (hv : v ∈ C) (hw : w ∈ F) :
      integerLog U p + integerLog U v + integerLog U w + 1 < K := by
    have hp' := log_grid_bound (U := U) (by omega : 1 ≤ H)
      ((mem_Icc.mp hp).2.trans (Nat.mul_le_mul_left 2 hA))
    have hv' := log_grid_bound (U := U) (by omega : 1 ≤ H)
      ((mem_Icc.mp hv).2.trans (Nat.mul_le_mul_left 2 hC))
    have hw' := log_grid_bound (U := U) (by omega : 1 ≤ H)
      ((mem_Icc.mp hw).2.trans (Nat.mul_le_mul_left 2 hF))
    dsimp [K]
    have hU : U*(2*H) ≤ 5*(H+1)*(2*H) := Nat.mul_le_mul_right _ hUk
    nlinarith
  obtain ⟨W,hW,hfour⟩ := box_cut_fourier hT
  let phase (f : ZMod K) (n : ℕ) := boxPhase f (integerLog U n)
  let a₀ (f : ZMod K) := fun n => a' n*phase f n
  let b₀ (f : ZMod K) := fun n => b' n*phase f n
  let c₀ (f : ZMod K) := fun n => c' n*phase f n
  have hmode (f : ZMod K) :
      ‖∑ p ∈ A, ∑ v ∈ C, ∑ w ∈ F, a₀ f p*b₀ f v*c₀ f w*E (p*v*w)‖ ≤ err := by
    apply htest hshape i hi j hj k hk hlarge (a₀ f) (b₀ f) (c₀ f)
    · intro n; simpa [a₀,phase,norm_mul,phase_norm] using ha' n
    · intro n; simpa [b₀,phase,norm_mul,phase_norm] using hb' n
    · intro n; simpa [c₀,phase,norm_mul,phase_norm] using hc' n
    · exact fun _ hn => (nonzero_cut (mul_ne_zero_iff.mp hn).1).1
    · exact fun _ hn => (nonzero_cut (mul_ne_zero_iff.mp hn).1).1
    · exact fun _ hn => (nonzero_cut (mul_ne_zero_iff.mp hn).1).1
    · intro v hv w hw h
      obtain ⟨hv₀,hw₀⟩ := mul_ne_zero_iff.mp h
      exact hr' v hv w hw (mul_ne_zero (mul_ne_zero_iff.mp hv₀).1 (mul_ne_zero_iff.mp hw₀).1)
  let low := ∑ p ∈ A, ∑ v ∈ C, ∑ w ∈ F, a' p*b' v*c' w*
    (if p*v*w ≤ D then E (p*v*w) else 0)
  have hlow : low =
      ∑ f, W f*(∑ p ∈ A, ∑ v ∈ C, ∑ w ∈ F, a₀ f p*b₀ f v*c₀ f w*E (p*v*w)) := by
    have hterm (p v w : ℕ) (hp : p ∈ A) (hv : v ∈ C) (hw : w ∈ F) :
        a' p*b' v*c' w*(if p*v*w ≤ D then E (p*v*w) else 0) =
          ∑ f, W f*(a₀ f p*b₀ f v*c₀ f w*E (p*v*w)) := by
      have hp₀ : 0 < p := (dyad_scale_pos i).trans (mem_Icc.mp hp).1
      have hv₀ : 0 < v := (dyad_scale_pos j).trans (mem_Icc.mp hv).1
      have hw₀ : 0 < w := (dyad_scale_pos k).trans (mem_Icc.mp hw).1
      have he := integer_log_three_cut hp₀ hv₀ hw₀ (by omega : 2 ≤ D+1)
        (show 5*(D+1) ≤ U by exact le_rfl)
      change p*v*w ≤ D ↔ _ ≤ T at he
      have hh := hfour _ (hsum p v w hp hv hw)
      have hind :
          (if p*v*w ≤ D then (1:ℂ) else 0) =
          (if integerLog U p + integerLog U v + integerLog U w ≤ T then (1:ℂ) else 0) := by
        by_cases h : p*v*w ≤ D
        · simp [h,he.mp h]
        · simp [h,mt he.mpr h]
      calc
        _ = a' p*b' v*c' w*((if p*v*w ≤ D then (1:ℂ) else 0)*E (p*v*w)) := by
          split <;> simp
        _ = _ := by
          rw [hind,hh,sum_mul,mul_sum]
          refine sum_congr rfl fun f _ => ?_
          simp only [phase_add,a₀,b₀,c₀,phase]
          ring
    unfold low
    rw [sum_congr rfl (fun p hp => sum_congr rfl (fun v hv => sum_congr rfl (fun w hw => hterm p v w hp hv hw)))]
    simp only [mul_sum]
    simp_rw [sum_comm (s := F) (t := (univ : Finset (ZMod K)))]
    simp_rw [sum_comm (s := C) (t := (univ : Finset (ZMod K)))]
    rw [sum_comm (s := A) (t := (univ : Finset (ZMod K)))]
  have hlow' : ‖low‖ ≤ (3+2*log (K:ℝ))*err := by
    rw [hlow]
    refine (norm_sum_le _ _).trans ?_
    have hh := mul_le_mul_of_nonneg_right hW herr
    rw [sum_mul] at hh
    refine (sum_le_sum (s := univ) (g := fun f => ‖W f‖*err) ?_).trans hh
    intro f _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hmode f) (norm_nonneg _)
  have heq :
      (∑ p ∈ A, ∑ v ∈ C, ∑ w ∈ F, a' p*b' v*c' w*(if D < p*v*w then E (p*v*w) else 0)) =
      (∑ p ∈ A, ∑ v ∈ C, ∑ w ∈ F, a' p*b' v*c' w*E (p*v*w))-low := by
    unfold low
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun p _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    by_cases h : p*v*w ≤ D
    · simp [h,not_lt_of_ge h]
    · simp [h,lt_of_not_ge h]
  change ‖_‖ ≤ _
  rw [heq]
  refine (norm_sub_le _ _).trans ((add_le_add hbase hlow').trans_eq ?_)
  simp only [K, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  ring

private theorem highTest_masked {H D B : ℕ} {t u err : ℝ} {E : ℕ → ℂ}
    (hH : 2 ≤ H) (hD : 1 ≤ D) (hDH : D ≤ H)
    (hcut : (H:ℝ)^(1/2-1/10^14:ℝ) ≤ (D:ℝ)+1)
    (htest : HighTest H t u B E err) (herr : 0 ≤ err)
    (hlog : 1 ≤ Real.log (H:ℝ)) :
    ∀ {q r s}, Shape t q r s →
      ChenTriangle.ColumnTest (fun d => if D < d then E d else 0)
        (cutoff H q) (cutoff H r) (cutoff H s) B ((H:ℝ)^u)
        ((28*(2+(log 2)⁻¹)^3)*((log (H:ℝ))^4)*err) := by
  intro q r s hs a b c ha hb hc hr
  have hx : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have h2 : 2 ≤ (H:ℝ) := by exact_mod_cast hH
  have hcard (a : ℝ) (ha : a ≤ 1) :
      ((dyadIndices (cutoff H a)).card:ℝ) ≤ (2+(log 2)⁻¹)*log H := by
    apply dyadIndices_card_le_log hx hlog
    exact (Nat.floor_le (by positivity)).trans
      (((Real.rpow_le_rpow_of_exponent_le hx ha).trans_eq (Real.rpow_one _)).trans (by linarith))
  have h1q := hcard q (by linarith [hs.total,hs.rNonneg,hs.sNonneg])
  have h1r := hcard r (by linarith [hs.linked,hs.sNonneg])
  have h1s := hcard s (by linarith [hs.linked,hs.rNonneg])
  let F := 4+2*log ((40:ℝ)*(H+1)^2)
  have hf : 0 ≤ F := by
    have hh := Real.log_nonneg (x := (40:ℝ)*(H+1)^2) (by nlinarith)
    dsimp [F]; linarith
  have hF : F ≤ 28*log H := by
    have hpow : (40:ℝ)*(H+1)^2 ≤ (H:ℝ)^10 := by
      have hbig : (160:ℝ) ≤ (H:ℝ)^8 :=
        (by norm_num : (160:ℝ) ≤ 2^8).trans (pow_le_pow_left₀ (by norm_num) h2 _)
      calc
        _ ≤ 40*(2*(H:ℝ))^2 := by gcongr; linarith
        _ = 160*(H:ℝ)^2 := by ring
        _ ≤ (H:ℝ)^8*(H:ℝ)^2 := by gcongr
        _ = _ := by rw [← pow_add]
    have he := Real.log_le_log (by positivity : 0 < (40:ℝ)*(H+1)^2) hpow
    rw [Real.log_pow] at he
    norm_num at he
    dsimp [F]
    linarith
  have hmain := norm_sum_dyad_three_le (cutoff H q) (cutoff H r) (cutoff H s) a b c
    (fun p v w => if D < p*v*w then E (p*v*w) else 0) (F*err)
    (fun i hi j hj k hk => masked_high_box hH hD hDH hcut htest herr hs hi hj hk a b c ha hb hc hr)
  refine hmain.trans ?_
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ ((2+(log 2)⁻¹)*log H)^3*((28*log H)*err) := by
      rw [pow_succ,pow_two]
      gcongr
    _ = _ := by ring

set_option maxHeartbeats 900000 in
theorem HighTest.abs_signed_le {k : ℕ} {u t err : ℝ} {Q : Finset ℕ} {c E : ℕ → ℝ}
    (hel : highAdmissible u k Q c)
    (hH : 2 ≤ 2^k) (hlog : 1 ≤ Real.log (((2^k:ℕ):ℝ)))
    (ht : 333/1000 ≤ t) (ht' : t ≤ 1/2)
    (htest : HighTest (2^k) t (u/2) (rank u+2) (fun n => (E n:ℂ)) err) (herr : 0 ≤ err)
    (hQ : Q ⊆ oddModuli (cutoff (2^k) (5815/10000))) :
    |∑ n ∈ Q, c n*E n| ≤
      (((rank u+1:ℕ):ℝ)*(log (((2^k:ℕ):ℝ)))^((rank u+1)^2+1)) *
        ((28*(2+(log 2)⁻¹)^3)*((log (((2^k:ℕ):ℝ)))^4)*err) := by
  rcases hel with ⟨Q₀,D₀,hfull,rfl,hd,hDH⟩
  let H : ℕ := 2^k
  let E' := fun n => if D₀<n then (E n:ℂ) else 0
  let P := (28*(2+(log 2)⁻¹)^3)*((log (H:ℝ))^4)*err
  let C : ℝ := ((rank u+1:ℕ):ℝ)*(log (H:ℝ))^((rank u+1)^2+1)
  have hD : 1 ≤ D₀ := by
    have h : 1 < (H:ℝ) := by exact_mod_cast (show 1 < H by omega)
    have hh := (Real.one_lt_rpow h (by norm_num : (0:ℝ)<1/2-1/10^14)).trans_le hd
    by_contra! hn
    have hz : D₀ = 0 := by omega
    simp [hz] at hh
  have hP : 0 ≤ P := by
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    dsimp only [P]
    positivity
  have hcol : ∀ {q r s}, Shape t q r s →
      ChenTriangle.ColumnTest E' (cutoff H q) (cutoff H r) (cutoff H s)
        (rank u+2) ((H:ℝ)^(u/2)) P :=
    highTest_masked (E := fun n => (E n:ℂ)) hH hD hDH hd htest herr hlog
  have hExpansion : Expansion H t (u/2) (rank u+2) C (oddRestriction Q₀ c) := hfull t ht ht'
  have hH₁ : 1 ≤ H := by omega
  have hmain : ‖∑ n ∈ oddModuli (cutoff H (5815/10000)), oddRestriction Q₀ c n*E' n‖ ≤ C*P :=
    Expansion.norm_le (E := E') hExpansion hH₁ hP hcol
  have heq :
      (∑ n ∈ oddModuli (cutoff H (5815/10000)), oddRestriction Q₀ c n * E' n) =
        ((∑ n ∈ Q₀.filter (fun n => D₀<n), c n*E n : ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul]
    have hs : Q₀.filter (fun n => D₀<n) ⊆ oddModuli (cutoff H (5815/10000)) := hQ
    refine (sum_subset (f := fun n => oddRestriction Q₀ c n*E' n) hs (fun n _ hn => ?_)).symm.trans
      (sum_congr rfl fun n hn => ?_)
    · by_cases hq : n ∈ Q₀ <;> by_cases hd₀ : D₀ < n
      · exact (hn (mem_filter.mpr ⟨hq,hd₀⟩)).elim
      all_goals simp [oddRestriction,E',hq,hd₀]
    · obtain ⟨hn₁, hn₂⟩ := mem_filter.mp hn
      simp [oddRestriction,E',hn₁,hn₂]
  rw [heq,Complex.norm_real,Real.norm_eq_abs] at hmain
  exact hmain

 
theorem HighTest.abs_signed_saving {k A : ℕ} {u t : ℝ} {Q : Finset ℕ} {c E : ℕ → ℝ}
    (hel : highAdmissible u k Q c) (hH : 2 ≤ 2^k)
    (hlog : (rank u+1:ℕ) * (28*(2+(log 2)⁻¹)^3) ≤ Real.log (((2^k:ℕ):ℝ)))
    (hlog₁ : 1 ≤ Real.log (((2^k:ℕ):ℝ)))
    (ht : 333/1000 ≤ t) (ht' : t ≤ 1/2)
    (htest : HighTest (2^k) t (u/2) (rank u+2) (fun n => (E n:ℂ))
      ((((2^k:ℕ):ℝ))/(log (((2^k:ℕ):ℝ)))^(A+((rank u+1)^2+1)+5)))
    (hQ : ∀ n ∈ Q, Odd n ∧ (n:ℝ) ≤ (((2^k:ℕ):ℝ))^(5815/10000:ℝ)) :
    |∑ n ∈ Q, c n*E n| ≤ ((2^k:ℕ):ℝ)/(Real.log (((2^k:ℕ):ℝ)))^A := by
  let H : ℕ := 2^k
  let l := log (H:ℝ)
  let B := (rank u+1)^2+1
  let C := (28*(2+(log 2)⁻¹)^3)
  have hl : 0 < l := zero_lt_one.trans_le hlog₁
  have hs : Q ⊆ oddModuli (cutoff H (5815/10000)) := by
    intro n hn
    obtain ⟨ho,hn⟩ := hQ n hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ho.pos,Nat.le_floor hn⟩,ho⟩
  have hh := htest.abs_signed_le hel hH hlog₁ ht ht' (by positivity) hs
  refine hh.trans ?_
  change ((rank u+1:ℕ):ℝ)*l^B*(C*l^4*((H:ℝ)/l^(A+B+5))) ≤ (H:ℝ)/l^A
  calc
    _ = (((rank u+1:ℕ):ℝ)*C)*(l^B*l^4*((H:ℝ)/l^(A+B+5))) := by ring
    _ ≤ l*(l^B*l^4*((H:ℝ)/l^(A+B+5))) := mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = _ := by rw [pow_add l (A+B) 5,pow_add l A B]; field_simp [hl.ne']

end Chen1715.Weight

end PartWeightHigh
