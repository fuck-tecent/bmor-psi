import Conjectures.TwinPrimes.RefinedChenCount1715218.WeightPack031
import Conjectures.TwinPrimes.RefinedChenCount1715218.PrimePack042
import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack058
import Conjectures.TwinPrimes.RefinedChenCount1715218.ZeroPack057
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedBox
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedEnergy
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartGeometryPhysical

namespace Chen1715.Geometry

open Finset Filter Real Goldbach.Dyadic2k.HighModulus Chen1715.Weight TwinSwitch.RChenDisp

 
structure Physical (H M N Q R S : ℕ) : Prop where
  mPos : 1 ≤ M
  nPos : 1 ≤ N
  qPos : 1 ≤ Q
  rPos : 1 ≤ R
  sPos : 1 ≤ S
  mLe : M ≤ H
  nLe : N ≤ H
  qLe : Q ≤ H
  rLe : R ≤ H
  sLe : S ≤ H
  shortSlack : (Q:ℝ)*(H:ℝ)^(1/10^7:ℝ) ≤ N
  shortOrder : N ≤ M
  shortLower : (H:ℝ)^(333/1000:ℝ) ≤ N
  shortUpper : 4*N ≤ H
  linkedUpper : 4*R*S ≤ H
  linkedSaving : (R:ℝ)*S*Real.sqrt N*(H:ℝ)^(1/1000:ℝ) ≤ M
  high : (H:ℝ)^(1/2-1/10^14:ℝ) ≤ ((8*Q*R*S:ℕ):ℝ)

theorem eventually_physical (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ {M N Q R S : ℕ} {B F : ℕ → ℝ} {q r s : ℝ},
      R4Physical H P M N B F → Shape (log N/log H) q r s →
      1 ≤ Q → 1 ≤ R → 1 ≤ S →
      (Q:ℝ) ≤ (H:ℝ)^q → (R:ℝ) ≤ (H:ℝ)^r → (S:ℝ) ≤ (H:ℝ)^s →
      (H:ℝ)^(1/2-1/10^14:ℝ) ≤ ((8*Q*R*S:ℕ):ℝ) → Physical H M N Q R S := by
  have hlog : ∀ᶠ H : ℕ in atTop, (4:ℝ)*log H^P ≤ (H:ℝ)^(1/50:ℝ) := by
    have ht := ((isLittleO_log_rpow_rpow_atTop (P:ℝ)
      (by norm_num : (0:ℝ) < 1/50)).const_mul_left 4).eventuallyLE
    have ht' := tendsto_natCast_atTop_atTop.eventually ht
    filter_upwards [ht', eventually_ge_atTop 1] with H h H₁
    have hh : 1 ≤ (H:ℝ) := by exact_mod_cast H₁
    simpa only [Real.rpow_natCast, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ (4:ℝ)*log H^P by positivity),
      abs_of_nonneg (show 0 ≤ (H:ℝ)^(1/50:ℝ) by positivity)] using h
  have hhalf : ∀ᶠ H : ℕ in atTop, (4:ℝ) ≤ (H:ℝ)^(1/2:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hthree : ∀ᶠ H : ℕ in atTop, (4:ℝ) ≤ (H:ℝ)^(3/4:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 2, hlog, hhalf, hthree] with H hH hlog hhalf hthree
  intro M N Q R S B F q r s hrect hshape hQ hR hS hq hr hs hhigh
  let t := log N/log H
  have hx : (1:ℝ) < H := by exact_mod_cast (show 1 < H by omega)
  have hx0 : (0:ℝ) < H := zero_lt_one.trans hx
  have hl : 0 < log H := Real.log_pos hx
  have hn : 1 ≤ N := by have := hrect.short; omega
  have hm : 1 ≤ M := hn.trans hrect.order
  have hmH : M ≤ H := by simpa using (Nat.mul_le_mul_left M hn).trans hrect.upper
  have hnH := hrect.order.trans hmH
  have hN : (H:ℝ)^t = (N:ℝ) := by
    rw [Real.rpow_def_of_pos hx0, mul_comm]
    dsimp [t]
    rw [div_mul_cancel₀ _ hl.ne', Real.exp_log (by positivity)]
  have hpow {e : ℝ} (he : e ≤ 1) : (H:ℝ)^e ≤ (H:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx.le he).trans_eq (Real.rpow_one _)
  have hqe : q ≤ 1 := by linarith [hshape.total,hshape.rNonneg,hshape.sNonneg]
  have hre : r ≤ 1 := by linarith [hshape.linked,hshape.sNonneg]
  have hse : s ≤ 1 := by linarith [hshape.linked,hshape.rNonneg]
  refine ⟨hm,hn,hQ,hR,hS,hmH,hnH,by exact_mod_cast hq.trans (hpow hqe),
    by exact_mod_cast hr.trans (hpow hre),by exact_mod_cast hs.trans (hpow hse),
    ?_,hrect.order,?_,?_,?_,?_,hhigh⟩
  · calc
      (Q:ℝ)*(H:ℝ)^(1/10^7:ℝ) ≤ (H:ℝ)^q*(H:ℝ)^(1/10^7:ℝ) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      _ = (H:ℝ)^(q+1/10^7) := (Real.rpow_add hx0 _ _).symm
      _ ≤ (H:ℝ)^t := Real.rpow_le_rpow_of_exponent_le hx.le hshape.short
      _ = N := hN
  · rw [← hN]
    exact Real.rpow_le_rpow_of_exponent_le hx.le hrect.exponent.1
  · have hb : (4:ℝ)*N ≤ (H:ℝ)^(1/2:ℝ)*(H:ℝ)^(1/2:ℝ) :=
      mul_le_mul hhalf hrect.half (by positivity) (by positivity)
    rw [← Real.rpow_add hx0, show (1/2:ℝ)+1/2 = 1 by norm_num, Real.rpow_one] at hb
    exact_mod_cast hb
  · have hrs : (R:ℝ)*S ≤ (H:ℝ)^(1/4:ℝ) := by
      refine (mul_le_mul hr hs (by positivity) (by positivity)).trans ?_
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx.le hshape.linked
    have hb : (4:ℝ)*((R:ℝ)*S) ≤ (H:ℝ)^(3/4:ℝ)*(H:ℝ)^(1/4:ℝ) :=
      mul_le_mul hthree hrs (by positivity) (by positivity)
    rw [← Real.rpow_add hx0, show (3/4:ℝ)+1/4 = 1 by norm_num, Real.rpow_one,
      ← mul_assoc] at hb
    exact_mod_cast hb
  · have hlimit : r+s+t/2+1/1000+t ≤ 49/50 := by
      rcases hshape.branch with hPas | hLi
      · linarith [hPas.1,hshape.linked]
      · linarith [hrect.exponent.2,hLi.2.2,hshape.qNonneg,hshape.rNonneg]
    have hrs : (R:ℝ)*S ≤ (H:ℝ)^(r+s) := by
      rw [Real.rpow_add hx0]
      exact mul_le_mul hr hs (by positivity) (by positivity)
    have hroot : Real.sqrt (N:ℝ) = (H:ℝ)^(t/2) := by
      rw [← hN,Real.sqrt_eq_rpow,← Real.rpow_mul hx0.le]
      congr 1
      ring
    let Z : ℝ := (R:ℝ)*S*Real.sqrt N*(H:ℝ)^(1/1000:ℝ)
    have hZ : Z*(4*(N:ℝ)*log H^P) ≤ H := by
      calc
        _ = (R:ℝ)*S*((H:ℝ)^(t/2))*((H:ℝ)^(1/1000:ℝ))*(H:ℝ)^t*
            (4*log H^P) := by dsimp [Z]; rw [hroot,hN]; ring
        _ ≤ (H:ℝ)^(r+s)*((H:ℝ)^(t/2))*((H:ℝ)^(1/1000:ℝ))*(H:ℝ)^t*
            (4*log H^P) := by gcongr
        _ ≤ (H:ℝ)^(r+s+t/2+1/1000+t)*(H:ℝ)^(1/50:ℝ) := by
          simp only [Real.rpow_add hx0]
          gcongr
        _ ≤ (H:ℝ)^(49/50:ℝ)*(H:ℝ)^(1/50:ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hx.le hlimit) (by positivity)
        _ = (H:ℝ) := by rw [← Real.rpow_add hx0,
          show (49/50:ℝ)+1/50=1 by norm_num, Real.rpow_one]
    refine le_of_mul_le_mul_right ?_ (show 0 < 4*(N:ℝ)*log H^P by positivity)
    exact hZ.trans (hrect.lower.trans_eq (by ring))

theorem dyad_scale_le_rpow {H i : ℕ} {q : ℝ} (hH : 1 ≤ H) (hq : 0 ≤ q)
    (hi : i ∈ dyadIndices (cutoff H q)) : ((2^i:ℕ):ℝ) ≤ (H:ℝ)^q := by
  have hx : (1:ℝ) ≤ H := by exact_mod_cast hH
  have h₁ : 1 ≤ cutoff H q := Nat.le_floor (Real.one_le_rpow hx hq)
  have h₂ := dyad_scale_le hi
  rw [max_eq_right h₁] at h₂
  exact (Nat.cast_le.mpr h₂).trans (Nat.floor_le (by positivity))

end Chen1715.Geometry

end PartGeometryPhysical

section PartGeometryColumn

namespace Chen1715.Geometry

open Finset Filter Chen1715.High Chen1715.Weight TwinSwitch.RChenDisp TwinSwitch.RChenETwo
open Goldbach.Dyadic2k.HighModulus
open scoped Classical

noncomputable section

def merged (R S : ℕ) (b c : ℕ → ℂ) : ℕ → ℂ :=
  splitWeight R S (fun v w => b v*c w)

private theorem pair_nonzero {R S t : ℕ} {b c : ℕ → ℂ} (ht : merged R S b c t ≠ 0) :
    ∃ v ∈ Icc R (2*R), ∃ w ∈ Icc S (2*S), t = v*w ∧ b v*c w ≠ 0 := by
  by_contra! h
  apply ht
  unfold merged splitWeight
  refine sum_eq_zero fun w hw => sum_eq_zero fun v hv => ?_
  by_cases he : t = v*w
  · simp [he, h v hv w hw he]
  · simp [he]

theorem merged_support {R S t : ℕ} {b c : ℕ → ℂ}
    (hb : ∀ n, b n ≠ 0 → Odd n) (hc : ∀ n, c n ≠ 0 → Odd n)
    (ht : merged R S b c t ≠ 0) : t ∈ bulkT R S := by
  obtain ⟨v,hv,w,hw,rfl,h⟩ := pair_nonzero ht
  obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp hv
  obtain ⟨hw₁,hw₂⟩ := mem_Icc.mp hw
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_le_mul hv₁ hw₁,
    (Nat.mul_le_mul hv₂ hw₂).trans_eq (by ring)⟩,
    (hb _ (mul_ne_zero_iff.mp h).1).mul (hc _ (mul_ne_zero_iff.mp h).2)⟩

theorem merged_bound {H R S B : ℕ} {u : ℝ} {b c : ℕ → ℂ}
    (hR : 1 ≤ R) (hS : 1 ≤ S)
    (hb : ∀ n, ‖b n‖ ≤ (n.divisors.card:ℝ)^B)
    (hc : ∀ n, ‖c n‖ ≤ (n.divisors.card:ℝ)^B)
    (hr : ∀ v ∈ Icc R (2*R), ∀ w ∈ Icc S (2*S), b v*c w ≠ 0 →
      RoughAt ((H:ℝ)^u) (v*w)) :
    ColumnWeight H R S (2*B+1) u (merged R S b c) := by
  refine ⟨?_,?_⟩
  · intro t ht
    have htpos : 0 < t := (Nat.mul_pos hR hS).trans_le (mem_Icc.mp (mem_filter.mp ht).1).1
    exact splitWeight_norm_divisors _ (2*B) hS htpos (by
      intro v w
      by_cases hpos : v*w = 0
      · rcases Nat.eq_zero_or_pos B with rfl | hB
        · simpa [norm_mul] using mul_le_mul (hb v) (hc w) (norm_nonneg _) (by positivity : (0:ℝ) ≤ v.divisors.card^0)
        · rcases mul_eq_zero.mp hpos with hv | hw
          · subst v
            have hz := hb 0
            simp [Nat.divisors_zero,zero_pow hB.ne'] at hz
            simp [hz]
          · subst w
            have hz := hc 0
            simp [Nat.divisors_zero,zero_pow hB.ne'] at hz
            simp [hz]
      have hv : (v.divisors.card:ℝ) ≤ ((v*w).divisors.card:ℝ) :=
        Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hpos (dvd_mul_right _ _)))
      have hw : (w.divisors.card:ℝ) ≤ ((v*w).divisors.card:ℝ) :=
        Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hpos (dvd_mul_left _ _)))
      rw [norm_mul, two_mul, pow_add]
      gcongr
      · exact (hb _).trans (pow_le_pow_left₀ (by positivity) hv B)
      · exact (hc _).trans (pow_le_pow_left₀ (by positivity) hw B))
  · intro t _ ht
    obtain ⟨v,hv,w,hw,rfl,h⟩ := pair_nonzero ht
    exact hr v hv w hw h

theorem exactColumn_eq_dyadic {M N i j k : ℕ} (a b c : ℕ → ℂ) (B F : ℕ → ℝ)
    (ha : ∀ n, a n ≠ 0 → Odd n) (hb : ∀ n, b n ≠ 0 → Odd n)
    (hc : ∀ n, c n ≠ 0 → Odd n) :
    exactColumn M N (sharpMods (2^i)) (bulkT (2^j) (2^k)) a (merged (2^j) (2^k) b c) B F =
      ∑ p ∈ dyadWindow i, ∑ v ∈ dyadWindow j, ∑ w ∈ dyadWindow k,
        a p*b v*c w*(r4Rect (Prime.residue (p*v*w)) M N B F (p*v*w):ℂ) := by
  rw [exactColumn_eq_rect (sharpMods (2^i)) (bulkT (2^j) (2^k)) a _ B F
    (fun p hp => (dyad_scale_pos i).trans (mem_Icc.mp (mem_filter.mp hp).1).1)
    (fun t ht => (Nat.mul_pos (dyad_scale_pos j) (dyad_scale_pos k)).trans_le
      (mem_Icc.mp (mem_filter.mp ht).1).1)]
  change (∑ p ∈ sharpMods (2^i), ∑ t ∈ bulkT (2^j) (2^k),
      a p * merged (2^j) (2^k) b c t * (r4Rect (Prime.residue (p*t)) M N B F (p*t):ℂ)) = _
  rw [← sum_subset (filter_subset Odd (dyadWindow i))]
  · refine sum_congr rfl fun p _ => ?_
    simp only [mul_assoc, ← mul_sum]
    rw [merged,splitWeight_fold]
    · simp only [dyadWindow,mul_assoc,mul_sum]
    · intro v _ w _ ht
      by_contra! hn
      exact ht ((hb _ (mul_ne_zero_iff.mp hn).1).mul (hc _ (mul_ne_zero_iff.mp hn).2))
  · intro p hp hnot
    have he : a p = 0 :=
      not_not.mp (fun h => hnot (mem_filter.mpr ⟨hp,ha p h⟩))
    simp [he]

end
end Chen1715.Geometry

end PartGeometryColumn

section PartGeometryHighTest

namespace Chen1715.Geometry

open Finset Filter Real Chen1715.High Chen1715.Weight TwinSwitch.RChenDisp
open Goldbach.Dyadic2k.HighModulus
open scoped Classical

 
theorem eventually_highTest_of_exact (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ {M N J : ℕ} {u err : ℝ} {B F : ℕ → ℝ},
      R4Physical H P M N B F →
      (∀ {q r s : ℝ}, Shape (log N/log H) q r s →
        ∀ {i j k : ℕ},
        Physical H M N (2^i) (2^j) (2^k) →
        ((2^i:ℕ):ℝ) ≤ (H:ℝ)^q → ((2^j:ℕ):ℝ) ≤ (H:ℝ)^r →
        ((2^k:ℕ):ℝ) ≤ (H:ℝ)^s →
        ∀ a b c : ℕ → ℂ,
          (∀ n, ‖a n‖ ≤ (n.divisors.card:ℝ)^J) →
          (∀ n, ‖b n‖ ≤ (n.divisors.card:ℝ)^J) →
          (∀ n, ‖c n‖ ≤ (n.divisors.card:ℝ)^J) →
          (∀ n, a n ≠ 0 → dyadCut (cutoff H q) i n) →
          (∀ n, b n ≠ 0 → dyadCut (cutoff H r) j n) →
          (∀ n, c n ≠ 0 → dyadCut (cutoff H s) k n) →
          (∀ v ∈ dyadWindow j, ∀ w ∈ dyadWindow k, b v*c w ≠ 0 →
            RoughAt ((H:ℝ)^u) (v*w)) →
          ColumnWeight H (2^j) (2^k) (2*J+1) u (merged (2^j) (2^k) b c) →
          ‖exactColumn M N (sharpMods (2^i)) (bulkT (2^j) (2^k)) a
            (merged (2^j) (2^k) b c) B F‖ ≤ err) →
      HighTest H (log N/log H) u J (fun d => (r4Rect (Prime.residue d) M N B F d:ℂ)) err := by
  filter_upwards [eventually_physical P, eventually_ge_atTop 1] with H hphysical hH
  intro M N J u err B F hr4 hx q r s hshape i hi j hj k hk hhigh a b c ha hb hc ha' hb' hc' hrough
  have hq := dyad_scale_le_rpow hH hshape.qNonneg hi
  have hr := dyad_scale_le_rpow hH hshape.rNonneg hj
  have hs := dyad_scale_le_rpow hH hshape.sNonneg hk
  have hphys := hphysical hr4 hshape (dyad_scale_pos i) (dyad_scale_pos j)
    (dyad_scale_pos k) hq hr hs hhigh
  have hw := merged_bound (H := H) (u := u)
    (dyad_scale_pos j) (dyad_scale_pos k) hb hc hrough
  have he := hx hshape hphys hq hr hs a b c ha hb hc ha' hb' hc' hrough hw
  rw [exactColumn_eq_dyadic _ _ _ _ _ (fun n hn => (ha' n hn).2.2)
    (fun n hn => (hb' n hn).2.2) (fun n hn => (hc' n hn).2.2)] at he
  exact he

end Chen1715.Geometry

end PartGeometryHighTest
