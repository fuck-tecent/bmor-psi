import Conjectures.Goldbach.R20RingRelationLatticeRank.Part029
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part038
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part069
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part070
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part071
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part072
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part073
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part074
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part075
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part076
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part077
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part095
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part098
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part099
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part100
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part101
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part102
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part103
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part104
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part105
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part106

section
namespace PrimeRelations.SignedBridge.Moment.Terminal
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def certifiedMask := ((((cert0.factors ||| (cert1.factors ||| cert2.factors)) ||| ((cert3.factors ||| cert4.factors) ||| (cert5.factors ||| cert6.factors))) ||| (((cert7.factors ||| cert8.factors) ||| (cert9.factors ||| cert10.factors)) ||| ((cert11.factors ||| cert12.factors) ||| (cert13.factors ||| cert14.factors)))) ||| ((((cert15.factors ||| cert16.factors) ||| (cert17.factors ||| cert18.factors)) ||| ((cert19.factors ||| cert20.factors) ||| (cert21.factors ||| cert22.factors))) ||| (((cert23.factors ||| cert24.factors) ||| (cert25.factors ||| cert26.factors)) ||| ((cert27.factors ||| cert28.factors) ||| (cert29.factors ||| cert30.factors)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem maskEquals : certifiedMask=baseMask := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all_strikes : CoversFactors 131072 certifiedMask (fun start => ((((group0 start ||| (group1 start ||| group2 start)) ||| ((group3 start ||| group4 start) ||| (group5 start ||| group6 start))) ||| (((group7 start ||| group8 start) ||| (group9 start ||| group10 start)) ||| ((group11 start ||| group12 start) ||| (group13 start ||| group14 start)))) ||| ((((group15 start ||| group16 start) ||| (group17 start ||| group18 start)) ||| ((group19 start ||| group20 start) ||| (group21 start ||| group22 start))) ||| (((group23 start ||| group24 start) ||| (group25 start ||| group26 start)) ||| ((group27 start ||| group28 start) ||| (group29 start ||| group30 start)))))) :=
  (covers_merge (covers_merge (covers_merge (covers_merge groupCert0 (covers_merge groupCert1 groupCert2)) (covers_merge (covers_merge groupCert3 groupCert4) (covers_merge groupCert5 groupCert6))) (covers_merge (covers_merge (covers_merge groupCert7 groupCert8) (covers_merge groupCert9 groupCert10)) (covers_merge (covers_merge groupCert11 groupCert12) (covers_merge groupCert13 groupCert14)))) (covers_merge (covers_merge (covers_merge (covers_merge groupCert15 groupCert16) (covers_merge groupCert17 groupCert18)) (covers_merge (covers_merge groupCert19 groupCert20) (covers_merge groupCert21 groupCert22))) (covers_merge (covers_merge (covers_merge groupCert23 groupCert24) (covers_merge groupCert25 groupCert26)) (covers_merge (covers_merge groupCert27 groupCert28) (covers_merge groupCert29 groupCert30)))))

theorem certified_sieve_prime {start i : ℕ} (range : i < 131072)
    (lo : 2≤30*(start+i)+1) (hi : 30*(start+i)+1≤125481^2)
    (hit : (tile start).testBit i=true) : (30*(start+i)+1).Prime := by
  have known := base_complete
  rw [←maskEquals] at known
  exact prime_of_sieved known all_strikes range lo hi hit

end PrimeRelations.SignedBridge.Moment.Terminal
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal

private theorem clear_hit {bits n i : ℕ} (hit : (clearPrefix bits n).testBit i=true) :
    n ≤ i ∧ bits.testBit i=true := by
  rw [clearPrefix,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight] at hit
  exact ⟨hit.1,by simpa only [show n+(i-n)=i by omega] using hit.2⟩

theorem micro_mask_prime {j k i : ℕ} (row : j<512) (slot : k<8) (range : i < microWidth)
    (mark : (microMask j k).testBit i=true) :
    let n := 30*(microStart j k+i)+1
    (2:ℕ)^17 < n ∧ n.Prime := by
  let start := microStart j k
  let raw := LowSieve.tile start &&& ones (microLength k)
  have facts : 8192 ≤ start+i ∧ (LowSieve.tile start).testBit i=true := by
    by_cases first : k=0
    · change (if k=0 then clearPrefix raw (if j=0 then 8192 else 2047) else raw).testBit i = true at mark
      rw [if_pos first] at mark
      obtain ⟨guard,bit⟩ := clear_hit mark
      rw [Nat.testBit_and,Bool.and_eq_true] at bit
      refine ⟨?_,bit.1⟩
      by_cases small : j=0
      · rw [if_pos small] at guard; omega
      · dsimp [start,microStart,lowLength,microWidth];omega
    · change (if k=0 then clearPrefix raw (if j=0 then 8192 else 2047) else raw).testBit i = true at mark
      rw [if_neg first] at mark
      rw [show raw=LowSieve.tile start &&& ones (microLength k) from rfl,
        Nat.testBit_and,Bool.and_eq_true] at mark
      exact ⟨by dsimp [start,microStart,lowLength,microWidth];omega,mark.1⟩
  have pos : 2^17 < 30*(start+i)+1 := by omega
  have hi : 30*(start+i)+1 ≤ 125481^2 := by
    dsimp [start,microStart,lowLength,microWidth] at *; omega
  exact ⟨pos,certified_sieve_prime range (by omega) hi facts.2⟩

theorem fast_micro_safe {j k : ℕ} (row : j<512) (slot : k<8)
    (ok : matchLanes 12 (microMask j k) (LowWord.forwardWord (microMask j k))=true) :
    (microProduct j k (microMask j k)).gcd Middle.smallFactorCover.val=1 := by
  apply marked_coprime
  intro i idx bit
  have mark := match_selected (k:=12) (by omega : i<32*2^12) ok bit
  obtain ⟨large,prime⟩ := micro_mask_prime row slot idx mark
  rw [show 30*microStart j k+1+30*i=30*(microStart j k+i)+1 by ring]
  apply prime.coprime_iff_not_dvd.mpr
  intro bad
  rw [Middle.smallFactorCover.property] at bad
  exact (not_le_of_gt large) (cover_factors_small prime bad)

theorem fast_micro_eq {j k : ℕ} (row : j<512) (slot : k<8)
    (ok : matchLanes 12 (microMask j k) (LowWord.forwardWord (microMask j k))=true) :
    fastMicro j k = microCode j k := by
  simp only [fastMicro,microCode,ok,fast_micro_safe row slot ok,beq_self_eq_true]

theorem fast_actual {j k : ℕ} (row : j<512) (slot : k<8)
    (c : Checked (fastMicro j k)) (valid : c.val.testBit 0=true) : c.val=microCode j k := by
  let pass := matchLanes 12 (microMask j k) (LowWord.forwardWord (microMask j k))
  have test : (fastMicro j k).testBit 0=true := (congrArg (fun x : ℕ => x.testBit 0) c.property).symm.trans valid
  change (((microMask j k <<< 1)+pass.toNat).testBit 0)=true at test
  rw [Nat.testBit_zero,Nat.shiftLeft_eq,Nat.add_comm,Nat.add_mul_mod_self_right] at test
  have yes : pass=true := by cases eq : pass <;> simp [eq] at test ⊢
  exact c.property.trans (fast_micro_eq row slot yes)

end PrimeRelations.SignedBridge.Moment.Terminal
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s104 : ReportFamily LowOK lowMeasure 104 1 t104.val :=
  certified_lower_tile (j:=104) (codes:=[c104_0.val, c104_1.val, c104_2.val, c104_3.val, c104_4.val, c104_5.val, c104_6.val, c104_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 104<512) (by decide : 0<8) c104_0 (by decide +kernel),fast_actual (by decide : 104<512) (by decide : 1<8) c104_1 (by decide +kernel),fast_actual (by decide : 104<512) (by decide : 2<8) c104_2 (by decide +kernel),fast_actual (by decide : 104<512) (by decide : 3<8) c104_3 (by decide +kernel),fast_actual (by decide : 104<512) (by decide : 4<8) c104_4 (by decide +kernel),fast_actual (by decide : 104<512) (by decide : 5<8) c104_5 (by decide +kernel),fast_actual (by decide : 104<512) (by decide : 6<8) c104_6 (by decide +kernel),fast_actual (by decide : 104<512) (by decide : 7<8) c104_7 (by decide +kernel),trivial⟩ t104 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s105 : ReportFamily LowOK lowMeasure 105 1 t105.val :=
  certified_lower_tile (j:=105) (codes:=[c105_0.val, c105_1.val, c105_2.val, c105_3.val, c105_4.val, c105_5.val, c105_6.val, c105_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 105<512) (by decide : 0<8) c105_0 (by decide +kernel),fast_actual (by decide : 105<512) (by decide : 1<8) c105_1 (by decide +kernel),fast_actual (by decide : 105<512) (by decide : 2<8) c105_2 (by decide +kernel),fast_actual (by decide : 105<512) (by decide : 3<8) c105_3 (by decide +kernel),fast_actual (by decide : 105<512) (by decide : 4<8) c105_4 (by decide +kernel),fast_actual (by decide : 105<512) (by decide : 5<8) c105_5 (by decide +kernel),fast_actual (by decide : 105<512) (by decide : 6<8) c105_6 (by decide +kernel),fast_actual (by decide : 105<512) (by decide : 7<8) c105_7 (by decide +kernel),trivial⟩ t105 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s106 : ReportFamily LowOK lowMeasure 106 1 t106.val :=
  certified_lower_tile (j:=106) (codes:=[c106_0.val, c106_1.val, c106_2.val, c106_3.val, c106_4.val, c106_5.val, c106_6.val, c106_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 106<512) (by decide : 0<8) c106_0 (by decide +kernel),fast_actual (by decide : 106<512) (by decide : 1<8) c106_1 (by decide +kernel),fast_actual (by decide : 106<512) (by decide : 2<8) c106_2 (by decide +kernel),fast_actual (by decide : 106<512) (by decide : 3<8) c106_3 (by decide +kernel),fast_actual (by decide : 106<512) (by decide : 4<8) c106_4 (by decide +kernel),fast_actual (by decide : 106<512) (by decide : 5<8) c106_5 (by decide +kernel),fast_actual (by decide : 106<512) (by decide : 6<8) c106_6 (by decide +kernel),fast_actual (by decide : 106<512) (by decide : 7<8) c106_7 (by decide +kernel),trivial⟩ t106 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s107 : ReportFamily LowOK lowMeasure 107 1 t107.val :=
  certified_lower_tile (j:=107) (codes:=[c107_0.val, c107_1.val, c107_2.val, c107_3.val, c107_4.val, c107_5.val, c107_6.val, c107_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 107<512) (by decide : 0<8) c107_0 (by decide +kernel),fast_actual (by decide : 107<512) (by decide : 1<8) c107_1 (by decide +kernel),fast_actual (by decide : 107<512) (by decide : 2<8) c107_2 (by decide +kernel),fast_actual (by decide : 107<512) (by decide : 3<8) c107_3 (by decide +kernel),fast_actual (by decide : 107<512) (by decide : 4<8) c107_4 (by decide +kernel),fast_actual (by decide : 107<512) (by decide : 5<8) c107_5 (by decide +kernel),fast_actual (by decide : 107<512) (by decide : 6<8) c107_6 (by decide +kernel),fast_actual (by decide : 107<512) (by decide : 7<8) c107_7 (by decide +kernel),trivial⟩ t107 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s108 : ReportFamily LowOK lowMeasure 108 1 t108.val :=
  certified_lower_tile (j:=108) (codes:=[c108_0.val, c108_1.val, c108_2.val, c108_3.val, c108_4.val, c108_5.val, c108_6.val, c108_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 108<512) (by decide : 0<8) c108_0 (by decide +kernel),fast_actual (by decide : 108<512) (by decide : 1<8) c108_1 (by decide +kernel),fast_actual (by decide : 108<512) (by decide : 2<8) c108_2 (by decide +kernel),fast_actual (by decide : 108<512) (by decide : 3<8) c108_3 (by decide +kernel),fast_actual (by decide : 108<512) (by decide : 4<8) c108_4 (by decide +kernel),fast_actual (by decide : 108<512) (by decide : 5<8) c108_5 (by decide +kernel),fast_actual (by decide : 108<512) (by decide : 6<8) c108_6 (by decide +kernel),fast_actual (by decide : 108<512) (by decide : 7<8) c108_7 (by decide +kernel),trivial⟩ t108 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s109 : ReportFamily LowOK lowMeasure 109 1 t109.val :=
  certified_lower_tile (j:=109) (codes:=[c109_0.val, c109_1.val, c109_2.val, c109_3.val, c109_4.val, c109_5.val, c109_6.val, c109_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 109<512) (by decide : 0<8) c109_0 (by decide +kernel),fast_actual (by decide : 109<512) (by decide : 1<8) c109_1 (by decide +kernel),fast_actual (by decide : 109<512) (by decide : 2<8) c109_2 (by decide +kernel),fast_actual (by decide : 109<512) (by decide : 3<8) c109_3 (by decide +kernel),fast_actual (by decide : 109<512) (by decide : 4<8) c109_4 (by decide +kernel),fast_actual (by decide : 109<512) (by decide : 5<8) c109_5 (by decide +kernel),fast_actual (by decide : 109<512) (by decide : 6<8) c109_6 (by decide +kernel),fast_actual (by decide : 109<512) (by decide : 7<8) c109_7 (by decide +kernel),trivial⟩ t109 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s110 : ReportFamily LowOK lowMeasure 110 1 t110.val :=
  certified_lower_tile (j:=110) (codes:=[c110_0.val, c110_1.val, c110_2.val, c110_3.val, c110_4.val, c110_5.val, c110_6.val, c110_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 110<512) (by decide : 0<8) c110_0 (by decide +kernel),fast_actual (by decide : 110<512) (by decide : 1<8) c110_1 (by decide +kernel),fast_actual (by decide : 110<512) (by decide : 2<8) c110_2 (by decide +kernel),fast_actual (by decide : 110<512) (by decide : 3<8) c110_3 (by decide +kernel),fast_actual (by decide : 110<512) (by decide : 4<8) c110_4 (by decide +kernel),fast_actual (by decide : 110<512) (by decide : 5<8) c110_5 (by decide +kernel),fast_actual (by decide : 110<512) (by decide : 6<8) c110_6 (by decide +kernel),fast_actual (by decide : 110<512) (by decide : 7<8) c110_7 (by decide +kernel),trivial⟩ t110 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s111 : ReportFamily LowOK lowMeasure 111 1 t111.val :=
  certified_lower_tile (j:=111) (codes:=[c111_0.val, c111_1.val, c111_2.val, c111_3.val, c111_4.val, c111_5.val, c111_6.val, c111_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 111<512) (by decide : 0<8) c111_0 (by decide +kernel),fast_actual (by decide : 111<512) (by decide : 1<8) c111_1 (by decide +kernel),fast_actual (by decide : 111<512) (by decide : 2<8) c111_2 (by decide +kernel),fast_actual (by decide : 111<512) (by decide : 3<8) c111_3 (by decide +kernel),fast_actual (by decide : 111<512) (by decide : 4<8) c111_4 (by decide +kernel),fast_actual (by decide : 111<512) (by decide : 5<8) c111_5 (by decide +kernel),fast_actual (by decide : 111<512) (by decide : 6<8) c111_6 (by decide +kernel),fast_actual (by decide : 111<512) (by decide : 7<8) c111_7 (by decide +kernel),trivial⟩ t111 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s112 : ReportFamily LowOK lowMeasure 112 1 t112.val :=
  certified_lower_tile (j:=112) (codes:=[c112_0.val, c112_1.val, c112_2.val, c112_3.val, c112_4.val, c112_5.val, c112_6.val, c112_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 112<512) (by decide : 0<8) c112_0 (by decide +kernel),fast_actual (by decide : 112<512) (by decide : 1<8) c112_1 (by decide +kernel),fast_actual (by decide : 112<512) (by decide : 2<8) c112_2 (by decide +kernel),fast_actual (by decide : 112<512) (by decide : 3<8) c112_3 (by decide +kernel),fast_actual (by decide : 112<512) (by decide : 4<8) c112_4 (by decide +kernel),fast_actual (by decide : 112<512) (by decide : 5<8) c112_5 (by decide +kernel),fast_actual (by decide : 112<512) (by decide : 6<8) c112_6 (by decide +kernel),fast_actual (by decide : 112<512) (by decide : 7<8) c112_7 (by decide +kernel),trivial⟩ t112 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s113 : ReportFamily LowOK lowMeasure 113 1 t113.val :=
  certified_lower_tile (j:=113) (codes:=[c113_0.val, c113_1.val, c113_2.val, c113_3.val, c113_4.val, c113_5.val, c113_6.val, c113_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 113<512) (by decide : 0<8) c113_0 (by decide +kernel),fast_actual (by decide : 113<512) (by decide : 1<8) c113_1 (by decide +kernel),fast_actual (by decide : 113<512) (by decide : 2<8) c113_2 (by decide +kernel),fast_actual (by decide : 113<512) (by decide : 3<8) c113_3 (by decide +kernel),fast_actual (by decide : 113<512) (by decide : 4<8) c113_4 (by decide +kernel),fast_actual (by decide : 113<512) (by decide : 5<8) c113_5 (by decide +kernel),fast_actual (by decide : 113<512) (by decide : 6<8) c113_6 (by decide +kernel),fast_actual (by decide : 113<512) (by decide : 7<8) c113_7 (by decide +kernel),trivial⟩ t113 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s114 : ReportFamily LowOK lowMeasure 114 1 t114.val :=
  certified_lower_tile (j:=114) (codes:=[c114_0.val, c114_1.val, c114_2.val, c114_3.val, c114_4.val, c114_5.val, c114_6.val, c114_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 114<512) (by decide : 0<8) c114_0 (by decide +kernel),fast_actual (by decide : 114<512) (by decide : 1<8) c114_1 (by decide +kernel),fast_actual (by decide : 114<512) (by decide : 2<8) c114_2 (by decide +kernel),fast_actual (by decide : 114<512) (by decide : 3<8) c114_3 (by decide +kernel),fast_actual (by decide : 114<512) (by decide : 4<8) c114_4 (by decide +kernel),fast_actual (by decide : 114<512) (by decide : 5<8) c114_5 (by decide +kernel),fast_actual (by decide : 114<512) (by decide : 6<8) c114_6 (by decide +kernel),fast_actual (by decide : 114<512) (by decide : 7<8) c114_7 (by decide +kernel),trivial⟩ t114 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s115 : ReportFamily LowOK lowMeasure 115 1 t115.val :=
  certified_lower_tile (j:=115) (codes:=[c115_0.val, c115_1.val, c115_2.val, c115_3.val, c115_4.val, c115_5.val, c115_6.val, c115_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 115<512) (by decide : 0<8) c115_0 (by decide +kernel),fast_actual (by decide : 115<512) (by decide : 1<8) c115_1 (by decide +kernel),fast_actual (by decide : 115<512) (by decide : 2<8) c115_2 (by decide +kernel),fast_actual (by decide : 115<512) (by decide : 3<8) c115_3 (by decide +kernel),fast_actual (by decide : 115<512) (by decide : 4<8) c115_4 (by decide +kernel),fast_actual (by decide : 115<512) (by decide : 5<8) c115_5 (by decide +kernel),fast_actual (by decide : 115<512) (by decide : 6<8) c115_6 (by decide +kernel),fast_actual (by decide : 115<512) (by decide : 7<8) c115_7 (by decide +kernel),trivial⟩ t115 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s116 : ReportFamily LowOK lowMeasure 116 1 t116.val :=
  certified_lower_tile (j:=116) (codes:=[c116_0.val, c116_1.val, c116_2.val, c116_3.val, c116_4.val, c116_5.val, c116_6.val, c116_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 116<512) (by decide : 0<8) c116_0 (by decide +kernel),fast_actual (by decide : 116<512) (by decide : 1<8) c116_1 (by decide +kernel),fast_actual (by decide : 116<512) (by decide : 2<8) c116_2 (by decide +kernel),fast_actual (by decide : 116<512) (by decide : 3<8) c116_3 (by decide +kernel),fast_actual (by decide : 116<512) (by decide : 4<8) c116_4 (by decide +kernel),fast_actual (by decide : 116<512) (by decide : 5<8) c116_5 (by decide +kernel),fast_actual (by decide : 116<512) (by decide : 6<8) c116_6 (by decide +kernel),fast_actual (by decide : 116<512) (by decide : 7<8) c116_7 (by decide +kernel),trivial⟩ t116 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s117 : ReportFamily LowOK lowMeasure 117 1 t117.val :=
  certified_lower_tile (j:=117) (codes:=[c117_0.val, c117_1.val, c117_2.val, c117_3.val, c117_4.val, c117_5.val, c117_6.val, c117_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 117<512) (by decide : 0<8) c117_0 (by decide +kernel),fast_actual (by decide : 117<512) (by decide : 1<8) c117_1 (by decide +kernel),fast_actual (by decide : 117<512) (by decide : 2<8) c117_2 (by decide +kernel),fast_actual (by decide : 117<512) (by decide : 3<8) c117_3 (by decide +kernel),fast_actual (by decide : 117<512) (by decide : 4<8) c117_4 (by decide +kernel),fast_actual (by decide : 117<512) (by decide : 5<8) c117_5 (by decide +kernel),fast_actual (by decide : 117<512) (by decide : 6<8) c117_6 (by decide +kernel),fast_actual (by decide : 117<512) (by decide : 7<8) c117_7 (by decide +kernel),trivial⟩ t117 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s118 : ReportFamily LowOK lowMeasure 118 1 t118.val :=
  certified_lower_tile (j:=118) (codes:=[c118_0.val, c118_1.val, c118_2.val, c118_3.val, c118_4.val, c118_5.val, c118_6.val, c118_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 118<512) (by decide : 0<8) c118_0 (by decide +kernel),fast_actual (by decide : 118<512) (by decide : 1<8) c118_1 (by decide +kernel),fast_actual (by decide : 118<512) (by decide : 2<8) c118_2 (by decide +kernel),fast_actual (by decide : 118<512) (by decide : 3<8) c118_3 (by decide +kernel),fast_actual (by decide : 118<512) (by decide : 4<8) c118_4 (by decide +kernel),fast_actual (by decide : 118<512) (by decide : 5<8) c118_5 (by decide +kernel),fast_actual (by decide : 118<512) (by decide : 6<8) c118_6 (by decide +kernel),fast_actual (by decide : 118<512) (by decide : 7<8) c118_7 (by decide +kernel),trivial⟩ t118 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s119 : ReportFamily LowOK lowMeasure 119 1 t119.val :=
  certified_lower_tile (j:=119) (codes:=[c119_0.val, c119_1.val, c119_2.val, c119_3.val, c119_4.val, c119_5.val, c119_6.val, c119_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 119<512) (by decide : 0<8) c119_0 (by decide +kernel),fast_actual (by decide : 119<512) (by decide : 1<8) c119_1 (by decide +kernel),fast_actual (by decide : 119<512) (by decide : 2<8) c119_2 (by decide +kernel),fast_actual (by decide : 119<512) (by decide : 3<8) c119_3 (by decide +kernel),fast_actual (by decide : 119<512) (by decide : 4<8) c119_4 (by decide +kernel),fast_actual (by decide : 119<512) (by decide : 5<8) c119_5 (by decide +kernel),fast_actual (by decide : 119<512) (by decide : 6<8) c119_6 (by decide +kernel),fast_actual (by decide : 119<512) (by decide : 7<8) c119_7 (by decide +kernel),trivial⟩ t119 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s120 : ReportFamily LowOK lowMeasure 120 1 t120.val :=
  certified_lower_tile (j:=120) (codes:=[c120_0.val, c120_1.val, c120_2.val, c120_3.val, c120_4.val, c120_5.val, c120_6.val, c120_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 120<512) (by decide : 0<8) c120_0 (by decide +kernel),fast_actual (by decide : 120<512) (by decide : 1<8) c120_1 (by decide +kernel),fast_actual (by decide : 120<512) (by decide : 2<8) c120_2 (by decide +kernel),fast_actual (by decide : 120<512) (by decide : 3<8) c120_3 (by decide +kernel),fast_actual (by decide : 120<512) (by decide : 4<8) c120_4 (by decide +kernel),fast_actual (by decide : 120<512) (by decide : 5<8) c120_5 (by decide +kernel),fast_actual (by decide : 120<512) (by decide : 6<8) c120_6 (by decide +kernel),fast_actual (by decide : 120<512) (by decide : 7<8) c120_7 (by decide +kernel),trivial⟩ t120 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s121 : ReportFamily LowOK lowMeasure 121 1 t121.val :=
  certified_lower_tile (j:=121) (codes:=[c121_0.val, c121_1.val, c121_2.val, c121_3.val, c121_4.val, c121_5.val, c121_6.val, c121_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 121<512) (by decide : 0<8) c121_0 (by decide +kernel),fast_actual (by decide : 121<512) (by decide : 1<8) c121_1 (by decide +kernel),fast_actual (by decide : 121<512) (by decide : 2<8) c121_2 (by decide +kernel),fast_actual (by decide : 121<512) (by decide : 3<8) c121_3 (by decide +kernel),fast_actual (by decide : 121<512) (by decide : 4<8) c121_4 (by decide +kernel),fast_actual (by decide : 121<512) (by decide : 5<8) c121_5 (by decide +kernel),fast_actual (by decide : 121<512) (by decide : 6<8) c121_6 (by decide +kernel),fast_actual (by decide : 121<512) (by decide : 7<8) c121_7 (by decide +kernel),trivial⟩ t121 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s122 : ReportFamily LowOK lowMeasure 122 1 t122.val :=
  certified_lower_tile (j:=122) (codes:=[c122_0.val, c122_1.val, c122_2.val, c122_3.val, c122_4.val, c122_5.val, c122_6.val, c122_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 122<512) (by decide : 0<8) c122_0 (by decide +kernel),fast_actual (by decide : 122<512) (by decide : 1<8) c122_1 (by decide +kernel),fast_actual (by decide : 122<512) (by decide : 2<8) c122_2 (by decide +kernel),fast_actual (by decide : 122<512) (by decide : 3<8) c122_3 (by decide +kernel),fast_actual (by decide : 122<512) (by decide : 4<8) c122_4 (by decide +kernel),fast_actual (by decide : 122<512) (by decide : 5<8) c122_5 (by decide +kernel),fast_actual (by decide : 122<512) (by decide : 6<8) c122_6 (by decide +kernel),fast_actual (by decide : 122<512) (by decide : 7<8) c122_7 (by decide +kernel),trivial⟩ t122 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s123 : ReportFamily LowOK lowMeasure 123 1 t123.val :=
  certified_lower_tile (j:=123) (codes:=[c123_0.val, c123_1.val, c123_2.val, c123_3.val, c123_4.val, c123_5.val, c123_6.val, c123_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 123<512) (by decide : 0<8) c123_0 (by decide +kernel),fast_actual (by decide : 123<512) (by decide : 1<8) c123_1 (by decide +kernel),fast_actual (by decide : 123<512) (by decide : 2<8) c123_2 (by decide +kernel),fast_actual (by decide : 123<512) (by decide : 3<8) c123_3 (by decide +kernel),fast_actual (by decide : 123<512) (by decide : 4<8) c123_4 (by decide +kernel),fast_actual (by decide : 123<512) (by decide : 5<8) c123_5 (by decide +kernel),fast_actual (by decide : 123<512) (by decide : 6<8) c123_6 (by decide +kernel),fast_actual (by decide : 123<512) (by decide : 7<8) c123_7 (by decide +kernel),trivial⟩ t123 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s124 : ReportFamily LowOK lowMeasure 124 1 t124.val :=
  certified_lower_tile (j:=124) (codes:=[c124_0.val, c124_1.val, c124_2.val, c124_3.val, c124_4.val, c124_5.val, c124_6.val, c124_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 124<512) (by decide : 0<8) c124_0 (by decide +kernel),fast_actual (by decide : 124<512) (by decide : 1<8) c124_1 (by decide +kernel),fast_actual (by decide : 124<512) (by decide : 2<8) c124_2 (by decide +kernel),fast_actual (by decide : 124<512) (by decide : 3<8) c124_3 (by decide +kernel),fast_actual (by decide : 124<512) (by decide : 4<8) c124_4 (by decide +kernel),fast_actual (by decide : 124<512) (by decide : 5<8) c124_5 (by decide +kernel),fast_actual (by decide : 124<512) (by decide : 6<8) c124_6 (by decide +kernel),fast_actual (by decide : 124<512) (by decide : 7<8) c124_7 (by decide +kernel),trivial⟩ t124 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s125 : ReportFamily LowOK lowMeasure 125 1 t125.val :=
  certified_lower_tile (j:=125) (codes:=[c125_0.val, c125_1.val, c125_2.val, c125_3.val, c125_4.val, c125_5.val, c125_6.val, c125_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 125<512) (by decide : 0<8) c125_0 (by decide +kernel),fast_actual (by decide : 125<512) (by decide : 1<8) c125_1 (by decide +kernel),fast_actual (by decide : 125<512) (by decide : 2<8) c125_2 (by decide +kernel),fast_actual (by decide : 125<512) (by decide : 3<8) c125_3 (by decide +kernel),fast_actual (by decide : 125<512) (by decide : 4<8) c125_4 (by decide +kernel),fast_actual (by decide : 125<512) (by decide : 5<8) c125_5 (by decide +kernel),fast_actual (by decide : 125<512) (by decide : 6<8) c125_6 (by decide +kernel),fast_actual (by decide : 125<512) (by decide : 7<8) c125_7 (by decide +kernel),trivial⟩ t125 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s126 : ReportFamily LowOK lowMeasure 126 1 t126.val :=
  certified_lower_tile (j:=126) (codes:=[c126_0.val, c126_1.val, c126_2.val, c126_3.val, c126_4.val, c126_5.val, c126_6.val, c126_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 126<512) (by decide : 0<8) c126_0 (by decide +kernel),fast_actual (by decide : 126<512) (by decide : 1<8) c126_1 (by decide +kernel),fast_actual (by decide : 126<512) (by decide : 2<8) c126_2 (by decide +kernel),fast_actual (by decide : 126<512) (by decide : 3<8) c126_3 (by decide +kernel),fast_actual (by decide : 126<512) (by decide : 4<8) c126_4 (by decide +kernel),fast_actual (by decide : 126<512) (by decide : 5<8) c126_5 (by decide +kernel),fast_actual (by decide : 126<512) (by decide : 6<8) c126_6 (by decide +kernel),fast_actual (by decide : 126<512) (by decide : 7<8) c126_7 (by decide +kernel),trivial⟩ t126 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s127 : ReportFamily LowOK lowMeasure 127 1 t127.val :=
  certified_lower_tile (j:=127) (codes:=[c127_0.val, c127_1.val, c127_2.val, c127_3.val, c127_4.val, c127_5.val, c127_6.val, c127_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 127<512) (by decide : 0<8) c127_0 (by decide +kernel),fast_actual (by decide : 127<512) (by decide : 1<8) c127_1 (by decide +kernel),fast_actual (by decide : 127<512) (by decide : 2<8) c127_2 (by decide +kernel),fast_actual (by decide : 127<512) (by decide : 3<8) c127_3 (by decide +kernel),fast_actual (by decide : 127<512) (by decide : 4<8) c127_4 (by decide +kernel),fast_actual (by decide : 127<512) (by decide : 5<8) c127_5 (by decide +kernel),fast_actual (by decide : 127<512) (by decide : 6<8) c127_6 (by decide +kernel),fast_actual (by decide : 127<512) (by decide : 7<8) c127_7 (by decide +kernel),trivial⟩ t127 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s128 : ReportFamily LowOK lowMeasure 128 1 t128.val :=
  certified_lower_tile (j:=128) (codes:=[c128_0.val, c128_1.val, c128_2.val, c128_3.val, c128_4.val, c128_5.val, c128_6.val, c128_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 128<512) (by decide : 0<8) c128_0 (by decide +kernel),fast_actual (by decide : 128<512) (by decide : 1<8) c128_1 (by decide +kernel),fast_actual (by decide : 128<512) (by decide : 2<8) c128_2 (by decide +kernel),fast_actual (by decide : 128<512) (by decide : 3<8) c128_3 (by decide +kernel),fast_actual (by decide : 128<512) (by decide : 4<8) c128_4 (by decide +kernel),fast_actual (by decide : 128<512) (by decide : 5<8) c128_5 (by decide +kernel),fast_actual (by decide : 128<512) (by decide : 6<8) c128_6 (by decide +kernel),fast_actual (by decide : 128<512) (by decide : 7<8) c128_7 (by decide +kernel),trivial⟩ t128 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s129 : ReportFamily LowOK lowMeasure 129 1 t129.val :=
  certified_lower_tile (j:=129) (codes:=[c129_0.val, c129_1.val, c129_2.val, c129_3.val, c129_4.val, c129_5.val, c129_6.val, c129_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 129<512) (by decide : 0<8) c129_0 (by decide +kernel),fast_actual (by decide : 129<512) (by decide : 1<8) c129_1 (by decide +kernel),fast_actual (by decide : 129<512) (by decide : 2<8) c129_2 (by decide +kernel),fast_actual (by decide : 129<512) (by decide : 3<8) c129_3 (by decide +kernel),fast_actual (by decide : 129<512) (by decide : 4<8) c129_4 (by decide +kernel),fast_actual (by decide : 129<512) (by decide : 5<8) c129_5 (by decide +kernel),fast_actual (by decide : 129<512) (by decide : 6<8) c129_6 (by decide +kernel),fast_actual (by decide : 129<512) (by decide : 7<8) c129_7 (by decide +kernel),trivial⟩ t129 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s130 : ReportFamily LowOK lowMeasure 130 1 t130.val :=
  certified_lower_tile (j:=130) (codes:=[c130_0.val, c130_1.val, c130_2.val, c130_3.val, c130_4.val, c130_5.val, c130_6.val, c130_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 130<512) (by decide : 0<8) c130_0 (by decide +kernel),fast_actual (by decide : 130<512) (by decide : 1<8) c130_1 (by decide +kernel),fast_actual (by decide : 130<512) (by decide : 2<8) c130_2 (by decide +kernel),fast_actual (by decide : 130<512) (by decide : 3<8) c130_3 (by decide +kernel),fast_actual (by decide : 130<512) (by decide : 4<8) c130_4 (by decide +kernel),fast_actual (by decide : 130<512) (by decide : 5<8) c130_5 (by decide +kernel),fast_actual (by decide : 130<512) (by decide : 6<8) c130_6 (by decide +kernel),fast_actual (by decide : 130<512) (by decide : 7<8) c130_7 (by decide +kernel),trivial⟩ t130 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s131 : ReportFamily LowOK lowMeasure 131 1 t131.val :=
  certified_lower_tile (j:=131) (codes:=[c131_0.val, c131_1.val, c131_2.val, c131_3.val, c131_4.val, c131_5.val, c131_6.val, c131_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 131<512) (by decide : 0<8) c131_0 (by decide +kernel),fast_actual (by decide : 131<512) (by decide : 1<8) c131_1 (by decide +kernel),fast_actual (by decide : 131<512) (by decide : 2<8) c131_2 (by decide +kernel),fast_actual (by decide : 131<512) (by decide : 3<8) c131_3 (by decide +kernel),fast_actual (by decide : 131<512) (by decide : 4<8) c131_4 (by decide +kernel),fast_actual (by decide : 131<512) (by decide : 5<8) c131_5 (by decide +kernel),fast_actual (by decide : 131<512) (by decide : 6<8) c131_6 (by decide +kernel),fast_actual (by decide : 131<512) (by decide : 7<8) c131_7 (by decide +kernel),trivial⟩ t131 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s132 : ReportFamily LowOK lowMeasure 132 1 t132.val :=
  certified_lower_tile (j:=132) (codes:=[c132_0.val, c132_1.val, c132_2.val, c132_3.val, c132_4.val, c132_5.val, c132_6.val, c132_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 132<512) (by decide : 0<8) c132_0 (by decide +kernel),fast_actual (by decide : 132<512) (by decide : 1<8) c132_1 (by decide +kernel),fast_actual (by decide : 132<512) (by decide : 2<8) c132_2 (by decide +kernel),fast_actual (by decide : 132<512) (by decide : 3<8) c132_3 (by decide +kernel),fast_actual (by decide : 132<512) (by decide : 4<8) c132_4 (by decide +kernel),fast_actual (by decide : 132<512) (by decide : 5<8) c132_5 (by decide +kernel),fast_actual (by decide : 132<512) (by decide : 6<8) c132_6 (by decide +kernel),fast_actual (by decide : 132<512) (by decide : 7<8) c132_7 (by decide +kernel),trivial⟩ t132 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s133 : ReportFamily LowOK lowMeasure 133 1 t133.val :=
  certified_lower_tile (j:=133) (codes:=[c133_0.val, c133_1.val, c133_2.val, c133_3.val, c133_4.val, c133_5.val, c133_6.val, c133_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 133<512) (by decide : 0<8) c133_0 (by decide +kernel),fast_actual (by decide : 133<512) (by decide : 1<8) c133_1 (by decide +kernel),fast_actual (by decide : 133<512) (by decide : 2<8) c133_2 (by decide +kernel),fast_actual (by decide : 133<512) (by decide : 3<8) c133_3 (by decide +kernel),fast_actual (by decide : 133<512) (by decide : 4<8) c133_4 (by decide +kernel),fast_actual (by decide : 133<512) (by decide : 5<8) c133_5 (by decide +kernel),fast_actual (by decide : 133<512) (by decide : 6<8) c133_6 (by decide +kernel),fast_actual (by decide : 133<512) (by decide : 7<8) c133_7 (by decide +kernel),trivial⟩ t133 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s134 : ReportFamily LowOK lowMeasure 134 1 t134.val :=
  certified_lower_tile (j:=134) (codes:=[c134_0.val, c134_1.val, c134_2.val, c134_3.val, c134_4.val, c134_5.val, c134_6.val, c134_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 134<512) (by decide : 0<8) c134_0 (by decide +kernel),fast_actual (by decide : 134<512) (by decide : 1<8) c134_1 (by decide +kernel),fast_actual (by decide : 134<512) (by decide : 2<8) c134_2 (by decide +kernel),fast_actual (by decide : 134<512) (by decide : 3<8) c134_3 (by decide +kernel),fast_actual (by decide : 134<512) (by decide : 4<8) c134_4 (by decide +kernel),fast_actual (by decide : 134<512) (by decide : 5<8) c134_5 (by decide +kernel),fast_actual (by decide : 134<512) (by decide : 6<8) c134_6 (by decide +kernel),fast_actual (by decide : 134<512) (by decide : 7<8) c134_7 (by decide +kernel),trivial⟩ t134 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s135 : ReportFamily LowOK lowMeasure 135 1 t135.val :=
  certified_lower_tile (j:=135) (codes:=[c135_0.val, c135_1.val, c135_2.val, c135_3.val, c135_4.val, c135_5.val, c135_6.val, c135_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 135<512) (by decide : 0<8) c135_0 (by decide +kernel),fast_actual (by decide : 135<512) (by decide : 1<8) c135_1 (by decide +kernel),fast_actual (by decide : 135<512) (by decide : 2<8) c135_2 (by decide +kernel),fast_actual (by decide : 135<512) (by decide : 3<8) c135_3 (by decide +kernel),fast_actual (by decide : 135<512) (by decide : 4<8) c135_4 (by decide +kernel),fast_actual (by decide : 135<512) (by decide : 5<8) c135_5 (by decide +kernel),fast_actual (by decide : 135<512) (by decide : 6<8) c135_6 (by decide +kernel),fast_actual (by decide : 135<512) (by decide : 7<8) c135_7 (by decide +kernel),trivial⟩ t135 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s136 : ReportFamily LowOK lowMeasure 136 1 t136.val :=
  certified_lower_tile (j:=136) (codes:=[c136_0.val, c136_1.val, c136_2.val, c136_3.val, c136_4.val, c136_5.val, c136_6.val, c136_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 136<512) (by decide : 0<8) c136_0 (by decide +kernel),fast_actual (by decide : 136<512) (by decide : 1<8) c136_1 (by decide +kernel),fast_actual (by decide : 136<512) (by decide : 2<8) c136_2 (by decide +kernel),fast_actual (by decide : 136<512) (by decide : 3<8) c136_3 (by decide +kernel),fast_actual (by decide : 136<512) (by decide : 4<8) c136_4 (by decide +kernel),fast_actual (by decide : 136<512) (by decide : 5<8) c136_5 (by decide +kernel),fast_actual (by decide : 136<512) (by decide : 6<8) c136_6 (by decide +kernel),fast_actual (by decide : 136<512) (by decide : 7<8) c136_7 (by decide +kernel),trivial⟩ t136 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s137 : ReportFamily LowOK lowMeasure 137 1 t137.val :=
  certified_lower_tile (j:=137) (codes:=[c137_0.val, c137_1.val, c137_2.val, c137_3.val, c137_4.val, c137_5.val, c137_6.val, c137_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 137<512) (by decide : 0<8) c137_0 (by decide +kernel),fast_actual (by decide : 137<512) (by decide : 1<8) c137_1 (by decide +kernel),fast_actual (by decide : 137<512) (by decide : 2<8) c137_2 (by decide +kernel),fast_actual (by decide : 137<512) (by decide : 3<8) c137_3 (by decide +kernel),fast_actual (by decide : 137<512) (by decide : 4<8) c137_4 (by decide +kernel),fast_actual (by decide : 137<512) (by decide : 5<8) c137_5 (by decide +kernel),fast_actual (by decide : 137<512) (by decide : 6<8) c137_6 (by decide +kernel),fast_actual (by decide : 137<512) (by decide : 7<8) c137_7 (by decide +kernel),trivial⟩ t137 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s138 : ReportFamily LowOK lowMeasure 138 1 t138.val :=
  certified_lower_tile (j:=138) (codes:=[c138_0.val, c138_1.val, c138_2.val, c138_3.val, c138_4.val, c138_5.val, c138_6.val, c138_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 138<512) (by decide : 0<8) c138_0 (by decide +kernel),fast_actual (by decide : 138<512) (by decide : 1<8) c138_1 (by decide +kernel),fast_actual (by decide : 138<512) (by decide : 2<8) c138_2 (by decide +kernel),fast_actual (by decide : 138<512) (by decide : 3<8) c138_3 (by decide +kernel),fast_actual (by decide : 138<512) (by decide : 4<8) c138_4 (by decide +kernel),fast_actual (by decide : 138<512) (by decide : 5<8) c138_5 (by decide +kernel),fast_actual (by decide : 138<512) (by decide : 6<8) c138_6 (by decide +kernel),fast_actual (by decide : 138<512) (by decide : 7<8) c138_7 (by decide +kernel),trivial⟩ t138 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s139 : ReportFamily LowOK lowMeasure 139 1 t139.val :=
  certified_lower_tile (j:=139) (codes:=[c139_0.val, c139_1.val, c139_2.val, c139_3.val, c139_4.val, c139_5.val, c139_6.val, c139_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 139<512) (by decide : 0<8) c139_0 (by decide +kernel),fast_actual (by decide : 139<512) (by decide : 1<8) c139_1 (by decide +kernel),fast_actual (by decide : 139<512) (by decide : 2<8) c139_2 (by decide +kernel),fast_actual (by decide : 139<512) (by decide : 3<8) c139_3 (by decide +kernel),fast_actual (by decide : 139<512) (by decide : 4<8) c139_4 (by decide +kernel),fast_actual (by decide : 139<512) (by decide : 5<8) c139_5 (by decide +kernel),fast_actual (by decide : 139<512) (by decide : 6<8) c139_6 (by decide +kernel),fast_actual (by decide : 139<512) (by decide : 7<8) c139_7 (by decide +kernel),trivial⟩ t139 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s140 : ReportFamily LowOK lowMeasure 140 1 t140.val :=
  certified_lower_tile (j:=140) (codes:=[c140_0.val, c140_1.val, c140_2.val, c140_3.val, c140_4.val, c140_5.val, c140_6.val, c140_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 140<512) (by decide : 0<8) c140_0 (by decide +kernel),fast_actual (by decide : 140<512) (by decide : 1<8) c140_1 (by decide +kernel),fast_actual (by decide : 140<512) (by decide : 2<8) c140_2 (by decide +kernel),fast_actual (by decide : 140<512) (by decide : 3<8) c140_3 (by decide +kernel),fast_actual (by decide : 140<512) (by decide : 4<8) c140_4 (by decide +kernel),fast_actual (by decide : 140<512) (by decide : 5<8) c140_5 (by decide +kernel),fast_actual (by decide : 140<512) (by decide : 6<8) c140_6 (by decide +kernel),fast_actual (by decide : 140<512) (by decide : 7<8) c140_7 (by decide +kernel),trivial⟩ t140 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s141 : ReportFamily LowOK lowMeasure 141 1 t141.val :=
  certified_lower_tile (j:=141) (codes:=[c141_0.val, c141_1.val, c141_2.val, c141_3.val, c141_4.val, c141_5.val, c141_6.val, c141_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 141<512) (by decide : 0<8) c141_0 (by decide +kernel),fast_actual (by decide : 141<512) (by decide : 1<8) c141_1 (by decide +kernel),fast_actual (by decide : 141<512) (by decide : 2<8) c141_2 (by decide +kernel),fast_actual (by decide : 141<512) (by decide : 3<8) c141_3 (by decide +kernel),fast_actual (by decide : 141<512) (by decide : 4<8) c141_4 (by decide +kernel),fast_actual (by decide : 141<512) (by decide : 5<8) c141_5 (by decide +kernel),fast_actual (by decide : 141<512) (by decide : 6<8) c141_6 (by decide +kernel),fast_actual (by decide : 141<512) (by decide : 7<8) c141_7 (by decide +kernel),trivial⟩ t141 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s142 : ReportFamily LowOK lowMeasure 142 1 t142.val :=
  certified_lower_tile (j:=142) (codes:=[c142_0.val, c142_1.val, c142_2.val, c142_3.val, c142_4.val, c142_5.val, c142_6.val, c142_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 142<512) (by decide : 0<8) c142_0 (by decide +kernel),fast_actual (by decide : 142<512) (by decide : 1<8) c142_1 (by decide +kernel),fast_actual (by decide : 142<512) (by decide : 2<8) c142_2 (by decide +kernel),fast_actual (by decide : 142<512) (by decide : 3<8) c142_3 (by decide +kernel),fast_actual (by decide : 142<512) (by decide : 4<8) c142_4 (by decide +kernel),fast_actual (by decide : 142<512) (by decide : 5<8) c142_5 (by decide +kernel),fast_actual (by decide : 142<512) (by decide : 6<8) c142_6 (by decide +kernel),fast_actual (by decide : 142<512) (by decide : 7<8) c142_7 (by decide +kernel),trivial⟩ t142 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s143 : ReportFamily LowOK lowMeasure 143 1 t143.val :=
  certified_lower_tile (j:=143) (codes:=[c143_0.val, c143_1.val, c143_2.val, c143_3.val, c143_4.val, c143_5.val, c143_6.val, c143_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 143<512) (by decide : 0<8) c143_0 (by decide +kernel),fast_actual (by decide : 143<512) (by decide : 1<8) c143_1 (by decide +kernel),fast_actual (by decide : 143<512) (by decide : 2<8) c143_2 (by decide +kernel),fast_actual (by decide : 143<512) (by decide : 3<8) c143_3 (by decide +kernel),fast_actual (by decide : 143<512) (by decide : 4<8) c143_4 (by decide +kernel),fast_actual (by decide : 143<512) (by decide : 5<8) c143_5 (by decide +kernel),fast_actual (by decide : 143<512) (by decide : 6<8) c143_6 (by decide +kernel),fast_actual (by decide : 143<512) (by decide : 7<8) c143_7 (by decide +kernel),trivial⟩ t143 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s144 : ReportFamily LowOK lowMeasure 144 1 t144.val :=
  certified_lower_tile (j:=144) (codes:=[c144_0.val, c144_1.val, c144_2.val, c144_3.val, c144_4.val, c144_5.val, c144_6.val, c144_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 144<512) (by decide : 0<8) c144_0 (by decide +kernel),fast_actual (by decide : 144<512) (by decide : 1<8) c144_1 (by decide +kernel),fast_actual (by decide : 144<512) (by decide : 2<8) c144_2 (by decide +kernel),fast_actual (by decide : 144<512) (by decide : 3<8) c144_3 (by decide +kernel),fast_actual (by decide : 144<512) (by decide : 4<8) c144_4 (by decide +kernel),fast_actual (by decide : 144<512) (by decide : 5<8) c144_5 (by decide +kernel),fast_actual (by decide : 144<512) (by decide : 6<8) c144_6 (by decide +kernel),fast_actual (by decide : 144<512) (by decide : 7<8) c144_7 (by decide +kernel),trivial⟩ t144 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s145 : ReportFamily LowOK lowMeasure 145 1 t145.val :=
  certified_lower_tile (j:=145) (codes:=[c145_0.val, c145_1.val, c145_2.val, c145_3.val, c145_4.val, c145_5.val, c145_6.val, c145_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 145<512) (by decide : 0<8) c145_0 (by decide +kernel),fast_actual (by decide : 145<512) (by decide : 1<8) c145_1 (by decide +kernel),fast_actual (by decide : 145<512) (by decide : 2<8) c145_2 (by decide +kernel),fast_actual (by decide : 145<512) (by decide : 3<8) c145_3 (by decide +kernel),fast_actual (by decide : 145<512) (by decide : 4<8) c145_4 (by decide +kernel),fast_actual (by decide : 145<512) (by decide : 5<8) c145_5 (by decide +kernel),fast_actual (by decide : 145<512) (by decide : 6<8) c145_6 (by decide +kernel),fast_actual (by decide : 145<512) (by decide : 7<8) c145_7 (by decide +kernel),trivial⟩ t145 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s146 : ReportFamily LowOK lowMeasure 146 1 t146.val :=
  certified_lower_tile (j:=146) (codes:=[c146_0.val, c146_1.val, c146_2.val, c146_3.val, c146_4.val, c146_5.val, c146_6.val, c146_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 146<512) (by decide : 0<8) c146_0 (by decide +kernel),fast_actual (by decide : 146<512) (by decide : 1<8) c146_1 (by decide +kernel),fast_actual (by decide : 146<512) (by decide : 2<8) c146_2 (by decide +kernel),fast_actual (by decide : 146<512) (by decide : 3<8) c146_3 (by decide +kernel),fast_actual (by decide : 146<512) (by decide : 4<8) c146_4 (by decide +kernel),fast_actual (by decide : 146<512) (by decide : 5<8) c146_5 (by decide +kernel),fast_actual (by decide : 146<512) (by decide : 6<8) c146_6 (by decide +kernel),fast_actual (by decide : 146<512) (by decide : 7<8) c146_7 (by decide +kernel),trivial⟩ t146 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s147 : ReportFamily LowOK lowMeasure 147 1 t147.val :=
  certified_lower_tile (j:=147) (codes:=[c147_0.val, c147_1.val, c147_2.val, c147_3.val, c147_4.val, c147_5.val, c147_6.val, c147_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 147<512) (by decide : 0<8) c147_0 (by decide +kernel),fast_actual (by decide : 147<512) (by decide : 1<8) c147_1 (by decide +kernel),fast_actual (by decide : 147<512) (by decide : 2<8) c147_2 (by decide +kernel),fast_actual (by decide : 147<512) (by decide : 3<8) c147_3 (by decide +kernel),fast_actual (by decide : 147<512) (by decide : 4<8) c147_4 (by decide +kernel),fast_actual (by decide : 147<512) (by decide : 5<8) c147_5 (by decide +kernel),fast_actual (by decide : 147<512) (by decide : 6<8) c147_6 (by decide +kernel),fast_actual (by decide : 147<512) (by decide : 7<8) c147_7 (by decide +kernel),trivial⟩ t147 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s148 : ReportFamily LowOK lowMeasure 148 1 t148.val :=
  certified_lower_tile (j:=148) (codes:=[c148_0.val, c148_1.val, c148_2.val, c148_3.val, c148_4.val, c148_5.val, c148_6.val, c148_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 148<512) (by decide : 0<8) c148_0 (by decide +kernel),fast_actual (by decide : 148<512) (by decide : 1<8) c148_1 (by decide +kernel),fast_actual (by decide : 148<512) (by decide : 2<8) c148_2 (by decide +kernel),fast_actual (by decide : 148<512) (by decide : 3<8) c148_3 (by decide +kernel),fast_actual (by decide : 148<512) (by decide : 4<8) c148_4 (by decide +kernel),fast_actual (by decide : 148<512) (by decide : 5<8) c148_5 (by decide +kernel),fast_actual (by decide : 148<512) (by decide : 6<8) c148_6 (by decide +kernel),fast_actual (by decide : 148<512) (by decide : 7<8) c148_7 (by decide +kernel),trivial⟩ t148 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s149 : ReportFamily LowOK lowMeasure 149 1 t149.val :=
  certified_lower_tile (j:=149) (codes:=[c149_0.val, c149_1.val, c149_2.val, c149_3.val, c149_4.val, c149_5.val, c149_6.val, c149_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 149<512) (by decide : 0<8) c149_0 (by decide +kernel),fast_actual (by decide : 149<512) (by decide : 1<8) c149_1 (by decide +kernel),fast_actual (by decide : 149<512) (by decide : 2<8) c149_2 (by decide +kernel),fast_actual (by decide : 149<512) (by decide : 3<8) c149_3 (by decide +kernel),fast_actual (by decide : 149<512) (by decide : 4<8) c149_4 (by decide +kernel),fast_actual (by decide : 149<512) (by decide : 5<8) c149_5 (by decide +kernel),fast_actual (by decide : 149<512) (by decide : 6<8) c149_6 (by decide +kernel),fast_actual (by decide : 149<512) (by decide : 7<8) c149_7 (by decide +kernel),trivial⟩ t149 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s150 : ReportFamily LowOK lowMeasure 150 1 t150.val :=
  certified_lower_tile (j:=150) (codes:=[c150_0.val, c150_1.val, c150_2.val, c150_3.val, c150_4.val, c150_5.val, c150_6.val, c150_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 150<512) (by decide : 0<8) c150_0 (by decide +kernel),fast_actual (by decide : 150<512) (by decide : 1<8) c150_1 (by decide +kernel),fast_actual (by decide : 150<512) (by decide : 2<8) c150_2 (by decide +kernel),fast_actual (by decide : 150<512) (by decide : 3<8) c150_3 (by decide +kernel),fast_actual (by decide : 150<512) (by decide : 4<8) c150_4 (by decide +kernel),fast_actual (by decide : 150<512) (by decide : 5<8) c150_5 (by decide +kernel),fast_actual (by decide : 150<512) (by decide : 6<8) c150_6 (by decide +kernel),fast_actual (by decide : 150<512) (by decide : 7<8) c150_7 (by decide +kernel),trivial⟩ t150 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s151 : ReportFamily LowOK lowMeasure 151 1 t151.val :=
  certified_lower_tile (j:=151) (codes:=[c151_0.val, c151_1.val, c151_2.val, c151_3.val, c151_4.val, c151_5.val, c151_6.val, c151_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 151<512) (by decide : 0<8) c151_0 (by decide +kernel),fast_actual (by decide : 151<512) (by decide : 1<8) c151_1 (by decide +kernel),fast_actual (by decide : 151<512) (by decide : 2<8) c151_2 (by decide +kernel),fast_actual (by decide : 151<512) (by decide : 3<8) c151_3 (by decide +kernel),fast_actual (by decide : 151<512) (by decide : 4<8) c151_4 (by decide +kernel),fast_actual (by decide : 151<512) (by decide : 5<8) c151_5 (by decide +kernel),fast_actual (by decide : 151<512) (by decide : 6<8) c151_6 (by decide +kernel),fast_actual (by decide : 151<512) (by decide : 7<8) c151_7 (by decide +kernel),trivial⟩ t151 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s152 : ReportFamily LowOK lowMeasure 152 1 t152.val :=
  certified_lower_tile (j:=152) (codes:=[c152_0.val, c152_1.val, c152_2.val, c152_3.val, c152_4.val, c152_5.val, c152_6.val, c152_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 152<512) (by decide : 0<8) c152_0 (by decide +kernel),fast_actual (by decide : 152<512) (by decide : 1<8) c152_1 (by decide +kernel),fast_actual (by decide : 152<512) (by decide : 2<8) c152_2 (by decide +kernel),fast_actual (by decide : 152<512) (by decide : 3<8) c152_3 (by decide +kernel),fast_actual (by decide : 152<512) (by decide : 4<8) c152_4 (by decide +kernel),fast_actual (by decide : 152<512) (by decide : 5<8) c152_5 (by decide +kernel),fast_actual (by decide : 152<512) (by decide : 6<8) c152_6 (by decide +kernel),fast_actual (by decide : 152<512) (by decide : 7<8) c152_7 (by decide +kernel),trivial⟩ t152 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s153 : ReportFamily LowOK lowMeasure 153 1 t153.val :=
  certified_lower_tile (j:=153) (codes:=[c153_0.val, c153_1.val, c153_2.val, c153_3.val, c153_4.val, c153_5.val, c153_6.val, c153_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 153<512) (by decide : 0<8) c153_0 (by decide +kernel),fast_actual (by decide : 153<512) (by decide : 1<8) c153_1 (by decide +kernel),fast_actual (by decide : 153<512) (by decide : 2<8) c153_2 (by decide +kernel),fast_actual (by decide : 153<512) (by decide : 3<8) c153_3 (by decide +kernel),fast_actual (by decide : 153<512) (by decide : 4<8) c153_4 (by decide +kernel),fast_actual (by decide : 153<512) (by decide : 5<8) c153_5 (by decide +kernel),fast_actual (by decide : 153<512) (by decide : 6<8) c153_6 (by decide +kernel),fast_actual (by decide : 153<512) (by decide : 7<8) c153_7 (by decide +kernel),trivial⟩ t153 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s154 : ReportFamily LowOK lowMeasure 154 1 t154.val :=
  certified_lower_tile (j:=154) (codes:=[c154_0.val, c154_1.val, c154_2.val, c154_3.val, c154_4.val, c154_5.val, c154_6.val, c154_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 154<512) (by decide : 0<8) c154_0 (by decide +kernel),fast_actual (by decide : 154<512) (by decide : 1<8) c154_1 (by decide +kernel),fast_actual (by decide : 154<512) (by decide : 2<8) c154_2 (by decide +kernel),fast_actual (by decide : 154<512) (by decide : 3<8) c154_3 (by decide +kernel),fast_actual (by decide : 154<512) (by decide : 4<8) c154_4 (by decide +kernel),fast_actual (by decide : 154<512) (by decide : 5<8) c154_5 (by decide +kernel),fast_actual (by decide : 154<512) (by decide : 6<8) c154_6 (by decide +kernel),fast_actual (by decide : 154<512) (by decide : 7<8) c154_7 (by decide +kernel),trivial⟩ t154 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s155 : ReportFamily LowOK lowMeasure 155 1 t155.val :=
  certified_lower_tile (j:=155) (codes:=[c155_0.val, c155_1.val, c155_2.val, c155_3.val, c155_4.val, c155_5.val, c155_6.val, c155_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 155<512) (by decide : 0<8) c155_0 (by decide +kernel),fast_actual (by decide : 155<512) (by decide : 1<8) c155_1 (by decide +kernel),fast_actual (by decide : 155<512) (by decide : 2<8) c155_2 (by decide +kernel),fast_actual (by decide : 155<512) (by decide : 3<8) c155_3 (by decide +kernel),fast_actual (by decide : 155<512) (by decide : 4<8) c155_4 (by decide +kernel),fast_actual (by decide : 155<512) (by decide : 5<8) c155_5 (by decide +kernel),fast_actual (by decide : 155<512) (by decide : 6<8) c155_6 (by decide +kernel),fast_actual (by decide : 155<512) (by decide : 7<8) c155_7 (by decide +kernel),trivial⟩ t155 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s156 : ReportFamily LowOK lowMeasure 156 1 t156.val :=
  certified_lower_tile (j:=156) (codes:=[c156_0.val, c156_1.val, c156_2.val, c156_3.val, c156_4.val, c156_5.val, c156_6.val, c156_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 156<512) (by decide : 0<8) c156_0 (by decide +kernel),fast_actual (by decide : 156<512) (by decide : 1<8) c156_1 (by decide +kernel),fast_actual (by decide : 156<512) (by decide : 2<8) c156_2 (by decide +kernel),fast_actual (by decide : 156<512) (by decide : 3<8) c156_3 (by decide +kernel),fast_actual (by decide : 156<512) (by decide : 4<8) c156_4 (by decide +kernel),fast_actual (by decide : 156<512) (by decide : 5<8) c156_5 (by decide +kernel),fast_actual (by decide : 156<512) (by decide : 6<8) c156_6 (by decide +kernel),fast_actual (by decide : 156<512) (by decide : 7<8) c156_7 (by decide +kernel),trivial⟩ t156 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s157 : ReportFamily LowOK lowMeasure 157 1 t157.val :=
  certified_lower_tile (j:=157) (codes:=[c157_0.val, c157_1.val, c157_2.val, c157_3.val, c157_4.val, c157_5.val, c157_6.val, c157_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 157<512) (by decide : 0<8) c157_0 (by decide +kernel),fast_actual (by decide : 157<512) (by decide : 1<8) c157_1 (by decide +kernel),fast_actual (by decide : 157<512) (by decide : 2<8) c157_2 (by decide +kernel),fast_actual (by decide : 157<512) (by decide : 3<8) c157_3 (by decide +kernel),fast_actual (by decide : 157<512) (by decide : 4<8) c157_4 (by decide +kernel),fast_actual (by decide : 157<512) (by decide : 5<8) c157_5 (by decide +kernel),fast_actual (by decide : 157<512) (by decide : 6<8) c157_6 (by decide +kernel),fast_actual (by decide : 157<512) (by decide : 7<8) c157_7 (by decide +kernel),trivial⟩ t157 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s158 : ReportFamily LowOK lowMeasure 158 1 t158.val :=
  certified_lower_tile (j:=158) (codes:=[c158_0.val, c158_1.val, c158_2.val, c158_3.val, c158_4.val, c158_5.val, c158_6.val, c158_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 158<512) (by decide : 0<8) c158_0 (by decide +kernel),fast_actual (by decide : 158<512) (by decide : 1<8) c158_1 (by decide +kernel),fast_actual (by decide : 158<512) (by decide : 2<8) c158_2 (by decide +kernel),fast_actual (by decide : 158<512) (by decide : 3<8) c158_3 (by decide +kernel),fast_actual (by decide : 158<512) (by decide : 4<8) c158_4 (by decide +kernel),fast_actual (by decide : 158<512) (by decide : 5<8) c158_5 (by decide +kernel),fast_actual (by decide : 158<512) (by decide : 6<8) c158_6 (by decide +kernel),fast_actual (by decide : 158<512) (by decide : 7<8) c158_7 (by decide +kernel),trivial⟩ t158 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s159 : ReportFamily LowOK lowMeasure 159 1 t159.val :=
  certified_lower_tile (j:=159) (codes:=[c159_0.val, c159_1.val, c159_2.val, c159_3.val, c159_4.val, c159_5.val, c159_6.val, c159_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 159<512) (by decide : 0<8) c159_0 (by decide +kernel),fast_actual (by decide : 159<512) (by decide : 1<8) c159_1 (by decide +kernel),fast_actual (by decide : 159<512) (by decide : 2<8) c159_2 (by decide +kernel),fast_actual (by decide : 159<512) (by decide : 3<8) c159_3 (by decide +kernel),fast_actual (by decide : 159<512) (by decide : 4<8) c159_4 (by decide +kernel),fast_actual (by decide : 159<512) (by decide : 5<8) c159_5 (by decide +kernel),fast_actual (by decide : 159<512) (by decide : 6<8) c159_6 (by decide +kernel),fast_actual (by decide : 159<512) (by decide : 7<8) c159_7 (by decide +kernel),trivial⟩ t159 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s160 : ReportFamily LowOK lowMeasure 160 1 t160.val :=
  certified_lower_tile (j:=160) (codes:=[c160_0.val, c160_1.val, c160_2.val, c160_3.val, c160_4.val, c160_5.val, c160_6.val, c160_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 160<512) (by decide : 0<8) c160_0 (by decide +kernel),fast_actual (by decide : 160<512) (by decide : 1<8) c160_1 (by decide +kernel),fast_actual (by decide : 160<512) (by decide : 2<8) c160_2 (by decide +kernel),fast_actual (by decide : 160<512) (by decide : 3<8) c160_3 (by decide +kernel),fast_actual (by decide : 160<512) (by decide : 4<8) c160_4 (by decide +kernel),fast_actual (by decide : 160<512) (by decide : 5<8) c160_5 (by decide +kernel),fast_actual (by decide : 160<512) (by decide : 6<8) c160_6 (by decide +kernel),fast_actual (by decide : 160<512) (by decide : 7<8) c160_7 (by decide +kernel),trivial⟩ t160 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s161 : ReportFamily LowOK lowMeasure 161 1 t161.val :=
  certified_lower_tile (j:=161) (codes:=[c161_0.val, c161_1.val, c161_2.val, c161_3.val, c161_4.val, c161_5.val, c161_6.val, c161_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 161<512) (by decide : 0<8) c161_0 (by decide +kernel),fast_actual (by decide : 161<512) (by decide : 1<8) c161_1 (by decide +kernel),fast_actual (by decide : 161<512) (by decide : 2<8) c161_2 (by decide +kernel),fast_actual (by decide : 161<512) (by decide : 3<8) c161_3 (by decide +kernel),fast_actual (by decide : 161<512) (by decide : 4<8) c161_4 (by decide +kernel),fast_actual (by decide : 161<512) (by decide : 5<8) c161_5 (by decide +kernel),fast_actual (by decide : 161<512) (by decide : 6<8) c161_6 (by decide +kernel),fast_actual (by decide : 161<512) (by decide : 7<8) c161_7 (by decide +kernel),trivial⟩ t161 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s162 : ReportFamily LowOK lowMeasure 162 1 t162.val :=
  certified_lower_tile (j:=162) (codes:=[c162_0.val, c162_1.val, c162_2.val, c162_3.val, c162_4.val, c162_5.val, c162_6.val, c162_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 162<512) (by decide : 0<8) c162_0 (by decide +kernel),fast_actual (by decide : 162<512) (by decide : 1<8) c162_1 (by decide +kernel),fast_actual (by decide : 162<512) (by decide : 2<8) c162_2 (by decide +kernel),fast_actual (by decide : 162<512) (by decide : 3<8) c162_3 (by decide +kernel),fast_actual (by decide : 162<512) (by decide : 4<8) c162_4 (by decide +kernel),fast_actual (by decide : 162<512) (by decide : 5<8) c162_5 (by decide +kernel),fast_actual (by decide : 162<512) (by decide : 6<8) c162_6 (by decide +kernel),fast_actual (by decide : 162<512) (by decide : 7<8) c162_7 (by decide +kernel),trivial⟩ t162 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s163 : ReportFamily LowOK lowMeasure 163 1 t163.val :=
  certified_lower_tile (j:=163) (codes:=[c163_0.val, c163_1.val, c163_2.val, c163_3.val, c163_4.val, c163_5.val, c163_6.val, c163_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 163<512) (by decide : 0<8) c163_0 (by decide +kernel),fast_actual (by decide : 163<512) (by decide : 1<8) c163_1 (by decide +kernel),fast_actual (by decide : 163<512) (by decide : 2<8) c163_2 (by decide +kernel),fast_actual (by decide : 163<512) (by decide : 3<8) c163_3 (by decide +kernel),fast_actual (by decide : 163<512) (by decide : 4<8) c163_4 (by decide +kernel),fast_actual (by decide : 163<512) (by decide : 5<8) c163_5 (by decide +kernel),fast_actual (by decide : 163<512) (by decide : 6<8) c163_6 (by decide +kernel),fast_actual (by decide : 163<512) (by decide : 7<8) c163_7 (by decide +kernel),trivial⟩ t163 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s164 : ReportFamily LowOK lowMeasure 164 1 t164.val :=
  certified_lower_tile (j:=164) (codes:=[c164_0.val, c164_1.val, c164_2.val, c164_3.val, c164_4.val, c164_5.val, c164_6.val, c164_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 164<512) (by decide : 0<8) c164_0 (by decide +kernel),fast_actual (by decide : 164<512) (by decide : 1<8) c164_1 (by decide +kernel),fast_actual (by decide : 164<512) (by decide : 2<8) c164_2 (by decide +kernel),fast_actual (by decide : 164<512) (by decide : 3<8) c164_3 (by decide +kernel),fast_actual (by decide : 164<512) (by decide : 4<8) c164_4 (by decide +kernel),fast_actual (by decide : 164<512) (by decide : 5<8) c164_5 (by decide +kernel),fast_actual (by decide : 164<512) (by decide : 6<8) c164_6 (by decide +kernel),fast_actual (by decide : 164<512) (by decide : 7<8) c164_7 (by decide +kernel),trivial⟩ t164 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s165 : ReportFamily LowOK lowMeasure 165 1 t165.val :=
  certified_lower_tile (j:=165) (codes:=[c165_0.val, c165_1.val, c165_2.val, c165_3.val, c165_4.val, c165_5.val, c165_6.val, c165_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 165<512) (by decide : 0<8) c165_0 (by decide +kernel),fast_actual (by decide : 165<512) (by decide : 1<8) c165_1 (by decide +kernel),fast_actual (by decide : 165<512) (by decide : 2<8) c165_2 (by decide +kernel),fast_actual (by decide : 165<512) (by decide : 3<8) c165_3 (by decide +kernel),fast_actual (by decide : 165<512) (by decide : 4<8) c165_4 (by decide +kernel),fast_actual (by decide : 165<512) (by decide : 5<8) c165_5 (by decide +kernel),fast_actual (by decide : 165<512) (by decide : 6<8) c165_6 (by decide +kernel),fast_actual (by decide : 165<512) (by decide : 7<8) c165_7 (by decide +kernel),trivial⟩ t165 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s166 : ReportFamily LowOK lowMeasure 166 1 t166.val :=
  certified_lower_tile (j:=166) (codes:=[c166_0.val, c166_1.val, c166_2.val, c166_3.val, c166_4.val, c166_5.val, c166_6.val, c166_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 166<512) (by decide : 0<8) c166_0 (by decide +kernel),fast_actual (by decide : 166<512) (by decide : 1<8) c166_1 (by decide +kernel),fast_actual (by decide : 166<512) (by decide : 2<8) c166_2 (by decide +kernel),fast_actual (by decide : 166<512) (by decide : 3<8) c166_3 (by decide +kernel),fast_actual (by decide : 166<512) (by decide : 4<8) c166_4 (by decide +kernel),fast_actual (by decide : 166<512) (by decide : 5<8) c166_5 (by decide +kernel),fast_actual (by decide : 166<512) (by decide : 6<8) c166_6 (by decide +kernel),fast_actual (by decide : 166<512) (by decide : 7<8) c166_7 (by decide +kernel),trivial⟩ t166 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s167 : ReportFamily LowOK lowMeasure 167 1 t167.val :=
  certified_lower_tile (j:=167) (codes:=[c167_0.val, c167_1.val, c167_2.val, c167_3.val, c167_4.val, c167_5.val, c167_6.val, c167_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 167<512) (by decide : 0<8) c167_0 (by decide +kernel),fast_actual (by decide : 167<512) (by decide : 1<8) c167_1 (by decide +kernel),fast_actual (by decide : 167<512) (by decide : 2<8) c167_2 (by decide +kernel),fast_actual (by decide : 167<512) (by decide : 3<8) c167_3 (by decide +kernel),fast_actual (by decide : 167<512) (by decide : 4<8) c167_4 (by decide +kernel),fast_actual (by decide : 167<512) (by decide : 5<8) c167_5 (by decide +kernel),fast_actual (by decide : 167<512) (by decide : 6<8) c167_6 (by decide +kernel),fast_actual (by decide : 167<512) (by decide : 7<8) c167_7 (by decide +kernel),trivial⟩ t167 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s168 : ReportFamily LowOK lowMeasure 168 1 t168.val :=
  certified_lower_tile (j:=168) (codes:=[c168_0.val, c168_1.val, c168_2.val, c168_3.val, c168_4.val, c168_5.val, c168_6.val, c168_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 168<512) (by decide : 0<8) c168_0 (by decide +kernel),fast_actual (by decide : 168<512) (by decide : 1<8) c168_1 (by decide +kernel),fast_actual (by decide : 168<512) (by decide : 2<8) c168_2 (by decide +kernel),fast_actual (by decide : 168<512) (by decide : 3<8) c168_3 (by decide +kernel),fast_actual (by decide : 168<512) (by decide : 4<8) c168_4 (by decide +kernel),fast_actual (by decide : 168<512) (by decide : 5<8) c168_5 (by decide +kernel),fast_actual (by decide : 168<512) (by decide : 6<8) c168_6 (by decide +kernel),fast_actual (by decide : 168<512) (by decide : 7<8) c168_7 (by decide +kernel),trivial⟩ t168 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s169 : ReportFamily LowOK lowMeasure 169 1 t169.val :=
  certified_lower_tile (j:=169) (codes:=[c169_0.val, c169_1.val, c169_2.val, c169_3.val, c169_4.val, c169_5.val, c169_6.val, c169_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 169<512) (by decide : 0<8) c169_0 (by decide +kernel),fast_actual (by decide : 169<512) (by decide : 1<8) c169_1 (by decide +kernel),fast_actual (by decide : 169<512) (by decide : 2<8) c169_2 (by decide +kernel),fast_actual (by decide : 169<512) (by decide : 3<8) c169_3 (by decide +kernel),fast_actual (by decide : 169<512) (by decide : 4<8) c169_4 (by decide +kernel),fast_actual (by decide : 169<512) (by decide : 5<8) c169_5 (by decide +kernel),fast_actual (by decide : 169<512) (by decide : 6<8) c169_6 (by decide +kernel),fast_actual (by decide : 169<512) (by decide : 7<8) c169_7 (by decide +kernel),trivial⟩ t169 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s170 : ReportFamily LowOK lowMeasure 170 1 t170.val :=
  certified_lower_tile (j:=170) (codes:=[c170_0.val, c170_1.val, c170_2.val, c170_3.val, c170_4.val, c170_5.val, c170_6.val, c170_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 170<512) (by decide : 0<8) c170_0 (by decide +kernel),fast_actual (by decide : 170<512) (by decide : 1<8) c170_1 (by decide +kernel),fast_actual (by decide : 170<512) (by decide : 2<8) c170_2 (by decide +kernel),fast_actual (by decide : 170<512) (by decide : 3<8) c170_3 (by decide +kernel),fast_actual (by decide : 170<512) (by decide : 4<8) c170_4 (by decide +kernel),fast_actual (by decide : 170<512) (by decide : 5<8) c170_5 (by decide +kernel),fast_actual (by decide : 170<512) (by decide : 6<8) c170_6 (by decide +kernel),fast_actual (by decide : 170<512) (by decide : 7<8) c170_7 (by decide +kernel),trivial⟩ t170 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s171 : ReportFamily LowOK lowMeasure 171 1 t171.val :=
  certified_lower_tile (j:=171) (codes:=[c171_0.val, c171_1.val, c171_2.val, c171_3.val, c171_4.val, c171_5.val, c171_6.val, c171_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 171<512) (by decide : 0<8) c171_0 (by decide +kernel),fast_actual (by decide : 171<512) (by decide : 1<8) c171_1 (by decide +kernel),fast_actual (by decide : 171<512) (by decide : 2<8) c171_2 (by decide +kernel),fast_actual (by decide : 171<512) (by decide : 3<8) c171_3 (by decide +kernel),fast_actual (by decide : 171<512) (by decide : 4<8) c171_4 (by decide +kernel),fast_actual (by decide : 171<512) (by decide : 5<8) c171_5 (by decide +kernel),fast_actual (by decide : 171<512) (by decide : 6<8) c171_6 (by decide +kernel),fast_actual (by decide : 171<512) (by decide : 7<8) c171_7 (by decide +kernel),trivial⟩ t171 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s172 : ReportFamily LowOK lowMeasure 172 1 t172.val :=
  certified_lower_tile (j:=172) (codes:=[c172_0.val, c172_1.val, c172_2.val, c172_3.val, c172_4.val, c172_5.val, c172_6.val, c172_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 172<512) (by decide : 0<8) c172_0 (by decide +kernel),fast_actual (by decide : 172<512) (by decide : 1<8) c172_1 (by decide +kernel),fast_actual (by decide : 172<512) (by decide : 2<8) c172_2 (by decide +kernel),fast_actual (by decide : 172<512) (by decide : 3<8) c172_3 (by decide +kernel),fast_actual (by decide : 172<512) (by decide : 4<8) c172_4 (by decide +kernel),fast_actual (by decide : 172<512) (by decide : 5<8) c172_5 (by decide +kernel),fast_actual (by decide : 172<512) (by decide : 6<8) c172_6 (by decide +kernel),fast_actual (by decide : 172<512) (by decide : 7<8) c172_7 (by decide +kernel),trivial⟩ t172 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s173 : ReportFamily LowOK lowMeasure 173 1 t173.val :=
  certified_lower_tile (j:=173) (codes:=[c173_0.val, c173_1.val, c173_2.val, c173_3.val, c173_4.val, c173_5.val, c173_6.val, c173_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 173<512) (by decide : 0<8) c173_0 (by decide +kernel),fast_actual (by decide : 173<512) (by decide : 1<8) c173_1 (by decide +kernel),fast_actual (by decide : 173<512) (by decide : 2<8) c173_2 (by decide +kernel),fast_actual (by decide : 173<512) (by decide : 3<8) c173_3 (by decide +kernel),fast_actual (by decide : 173<512) (by decide : 4<8) c173_4 (by decide +kernel),fast_actual (by decide : 173<512) (by decide : 5<8) c173_5 (by decide +kernel),fast_actual (by decide : 173<512) (by decide : 6<8) c173_6 (by decide +kernel),fast_actual (by decide : 173<512) (by decide : 7<8) c173_7 (by decide +kernel),trivial⟩ t173 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s174 : ReportFamily LowOK lowMeasure 174 1 t174.val :=
  certified_lower_tile (j:=174) (codes:=[c174_0.val, c174_1.val, c174_2.val, c174_3.val, c174_4.val, c174_5.val, c174_6.val, c174_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 174<512) (by decide : 0<8) c174_0 (by decide +kernel),fast_actual (by decide : 174<512) (by decide : 1<8) c174_1 (by decide +kernel),fast_actual (by decide : 174<512) (by decide : 2<8) c174_2 (by decide +kernel),fast_actual (by decide : 174<512) (by decide : 3<8) c174_3 (by decide +kernel),fast_actual (by decide : 174<512) (by decide : 4<8) c174_4 (by decide +kernel),fast_actual (by decide : 174<512) (by decide : 5<8) c174_5 (by decide +kernel),fast_actual (by decide : 174<512) (by decide : 6<8) c174_6 (by decide +kernel),fast_actual (by decide : 174<512) (by decide : 7<8) c174_7 (by decide +kernel),trivial⟩ t174 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s175 : ReportFamily LowOK lowMeasure 175 1 t175.val :=
  certified_lower_tile (j:=175) (codes:=[c175_0.val, c175_1.val, c175_2.val, c175_3.val, c175_4.val, c175_5.val, c175_6.val, c175_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 175<512) (by decide : 0<8) c175_0 (by decide +kernel),fast_actual (by decide : 175<512) (by decide : 1<8) c175_1 (by decide +kernel),fast_actual (by decide : 175<512) (by decide : 2<8) c175_2 (by decide +kernel),fast_actual (by decide : 175<512) (by decide : 3<8) c175_3 (by decide +kernel),fast_actual (by decide : 175<512) (by decide : 4<8) c175_4 (by decide +kernel),fast_actual (by decide : 175<512) (by decide : 5<8) c175_5 (by decide +kernel),fast_actual (by decide : 175<512) (by decide : 6<8) c175_6 (by decide +kernel),fast_actual (by decide : 175<512) (by decide : 7<8) c175_7 (by decide +kernel),trivial⟩ t175 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s176 : ReportFamily LowOK lowMeasure 176 1 t176.val :=
  certified_lower_tile (j:=176) (codes:=[c176_0.val, c176_1.val, c176_2.val, c176_3.val, c176_4.val, c176_5.val, c176_6.val, c176_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 176<512) (by decide : 0<8) c176_0 (by decide +kernel),fast_actual (by decide : 176<512) (by decide : 1<8) c176_1 (by decide +kernel),fast_actual (by decide : 176<512) (by decide : 2<8) c176_2 (by decide +kernel),fast_actual (by decide : 176<512) (by decide : 3<8) c176_3 (by decide +kernel),fast_actual (by decide : 176<512) (by decide : 4<8) c176_4 (by decide +kernel),fast_actual (by decide : 176<512) (by decide : 5<8) c176_5 (by decide +kernel),fast_actual (by decide : 176<512) (by decide : 6<8) c176_6 (by decide +kernel),fast_actual (by decide : 176<512) (by decide : 7<8) c176_7 (by decide +kernel),trivial⟩ t176 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s177 : ReportFamily LowOK lowMeasure 177 1 t177.val :=
  certified_lower_tile (j:=177) (codes:=[c177_0.val, c177_1.val, c177_2.val, c177_3.val, c177_4.val, c177_5.val, c177_6.val, c177_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 177<512) (by decide : 0<8) c177_0 (by decide +kernel),fast_actual (by decide : 177<512) (by decide : 1<8) c177_1 (by decide +kernel),fast_actual (by decide : 177<512) (by decide : 2<8) c177_2 (by decide +kernel),fast_actual (by decide : 177<512) (by decide : 3<8) c177_3 (by decide +kernel),fast_actual (by decide : 177<512) (by decide : 4<8) c177_4 (by decide +kernel),fast_actual (by decide : 177<512) (by decide : 5<8) c177_5 (by decide +kernel),fast_actual (by decide : 177<512) (by decide : 6<8) c177_6 (by decide +kernel),fast_actual (by decide : 177<512) (by decide : 7<8) c177_7 (by decide +kernel),trivial⟩ t177 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s178 : ReportFamily LowOK lowMeasure 178 1 t178.val :=
  certified_lower_tile (j:=178) (codes:=[c178_0.val, c178_1.val, c178_2.val, c178_3.val, c178_4.val, c178_5.val, c178_6.val, c178_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 178<512) (by decide : 0<8) c178_0 (by decide +kernel),fast_actual (by decide : 178<512) (by decide : 1<8) c178_1 (by decide +kernel),fast_actual (by decide : 178<512) (by decide : 2<8) c178_2 (by decide +kernel),fast_actual (by decide : 178<512) (by decide : 3<8) c178_3 (by decide +kernel),fast_actual (by decide : 178<512) (by decide : 4<8) c178_4 (by decide +kernel),fast_actual (by decide : 178<512) (by decide : 5<8) c178_5 (by decide +kernel),fast_actual (by decide : 178<512) (by decide : 6<8) c178_6 (by decide +kernel),fast_actual (by decide : 178<512) (by decide : 7<8) c178_7 (by decide +kernel),trivial⟩ t178 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s179 : ReportFamily LowOK lowMeasure 179 1 t179.val :=
  certified_lower_tile (j:=179) (codes:=[c179_0.val, c179_1.val, c179_2.val, c179_3.val, c179_4.val, c179_5.val, c179_6.val, c179_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 179<512) (by decide : 0<8) c179_0 (by decide +kernel),fast_actual (by decide : 179<512) (by decide : 1<8) c179_1 (by decide +kernel),fast_actual (by decide : 179<512) (by decide : 2<8) c179_2 (by decide +kernel),fast_actual (by decide : 179<512) (by decide : 3<8) c179_3 (by decide +kernel),fast_actual (by decide : 179<512) (by decide : 4<8) c179_4 (by decide +kernel),fast_actual (by decide : 179<512) (by decide : 5<8) c179_5 (by decide +kernel),fast_actual (by decide : 179<512) (by decide : 6<8) c179_6 (by decide +kernel),fast_actual (by decide : 179<512) (by decide : 7<8) c179_7 (by decide +kernel),trivial⟩ t179 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s180 : ReportFamily LowOK lowMeasure 180 1 t180.val :=
  certified_lower_tile (j:=180) (codes:=[c180_0.val, c180_1.val, c180_2.val, c180_3.val, c180_4.val, c180_5.val, c180_6.val, c180_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 180<512) (by decide : 0<8) c180_0 (by decide +kernel),fast_actual (by decide : 180<512) (by decide : 1<8) c180_1 (by decide +kernel),fast_actual (by decide : 180<512) (by decide : 2<8) c180_2 (by decide +kernel),fast_actual (by decide : 180<512) (by decide : 3<8) c180_3 (by decide +kernel),fast_actual (by decide : 180<512) (by decide : 4<8) c180_4 (by decide +kernel),fast_actual (by decide : 180<512) (by decide : 5<8) c180_5 (by decide +kernel),fast_actual (by decide : 180<512) (by decide : 6<8) c180_6 (by decide +kernel),fast_actual (by decide : 180<512) (by decide : 7<8) c180_7 (by decide +kernel),trivial⟩ t180 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s181 : ReportFamily LowOK lowMeasure 181 1 t181.val :=
  certified_lower_tile (j:=181) (codes:=[c181_0.val, c181_1.val, c181_2.val, c181_3.val, c181_4.val, c181_5.val, c181_6.val, c181_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 181<512) (by decide : 0<8) c181_0 (by decide +kernel),fast_actual (by decide : 181<512) (by decide : 1<8) c181_1 (by decide +kernel),fast_actual (by decide : 181<512) (by decide : 2<8) c181_2 (by decide +kernel),fast_actual (by decide : 181<512) (by decide : 3<8) c181_3 (by decide +kernel),fast_actual (by decide : 181<512) (by decide : 4<8) c181_4 (by decide +kernel),fast_actual (by decide : 181<512) (by decide : 5<8) c181_5 (by decide +kernel),fast_actual (by decide : 181<512) (by decide : 6<8) c181_6 (by decide +kernel),fast_actual (by decide : 181<512) (by decide : 7<8) c181_7 (by decide +kernel),trivial⟩ t181 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s182 : ReportFamily LowOK lowMeasure 182 1 t182.val :=
  certified_lower_tile (j:=182) (codes:=[c182_0.val, c182_1.val, c182_2.val, c182_3.val, c182_4.val, c182_5.val, c182_6.val, c182_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 182<512) (by decide : 0<8) c182_0 (by decide +kernel),fast_actual (by decide : 182<512) (by decide : 1<8) c182_1 (by decide +kernel),fast_actual (by decide : 182<512) (by decide : 2<8) c182_2 (by decide +kernel),fast_actual (by decide : 182<512) (by decide : 3<8) c182_3 (by decide +kernel),fast_actual (by decide : 182<512) (by decide : 4<8) c182_4 (by decide +kernel),fast_actual (by decide : 182<512) (by decide : 5<8) c182_5 (by decide +kernel),fast_actual (by decide : 182<512) (by decide : 6<8) c182_6 (by decide +kernel),fast_actual (by decide : 182<512) (by decide : 7<8) c182_7 (by decide +kernel),trivial⟩ t182 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s183 : ReportFamily LowOK lowMeasure 183 1 t183.val :=
  certified_lower_tile (j:=183) (codes:=[c183_0.val, c183_1.val, c183_2.val, c183_3.val, c183_4.val, c183_5.val, c183_6.val, c183_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 183<512) (by decide : 0<8) c183_0 (by decide +kernel),fast_actual (by decide : 183<512) (by decide : 1<8) c183_1 (by decide +kernel),fast_actual (by decide : 183<512) (by decide : 2<8) c183_2 (by decide +kernel),fast_actual (by decide : 183<512) (by decide : 3<8) c183_3 (by decide +kernel),fast_actual (by decide : 183<512) (by decide : 4<8) c183_4 (by decide +kernel),fast_actual (by decide : 183<512) (by decide : 5<8) c183_5 (by decide +kernel),fast_actual (by decide : 183<512) (by decide : 6<8) c183_6 (by decide +kernel),fast_actual (by decide : 183<512) (by decide : 7<8) c183_7 (by decide +kernel),trivial⟩ t183 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s184 : ReportFamily LowOK lowMeasure 184 1 t184.val :=
  certified_lower_tile (j:=184) (codes:=[c184_0.val, c184_1.val, c184_2.val, c184_3.val, c184_4.val, c184_5.val, c184_6.val, c184_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 184<512) (by decide : 0<8) c184_0 (by decide +kernel),fast_actual (by decide : 184<512) (by decide : 1<8) c184_1 (by decide +kernel),fast_actual (by decide : 184<512) (by decide : 2<8) c184_2 (by decide +kernel),fast_actual (by decide : 184<512) (by decide : 3<8) c184_3 (by decide +kernel),fast_actual (by decide : 184<512) (by decide : 4<8) c184_4 (by decide +kernel),fast_actual (by decide : 184<512) (by decide : 5<8) c184_5 (by decide +kernel),fast_actual (by decide : 184<512) (by decide : 6<8) c184_6 (by decide +kernel),fast_actual (by decide : 184<512) (by decide : 7<8) c184_7 (by decide +kernel),trivial⟩ t184 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s185 : ReportFamily LowOK lowMeasure 185 1 t185.val :=
  certified_lower_tile (j:=185) (codes:=[c185_0.val, c185_1.val, c185_2.val, c185_3.val, c185_4.val, c185_5.val, c185_6.val, c185_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 185<512) (by decide : 0<8) c185_0 (by decide +kernel),fast_actual (by decide : 185<512) (by decide : 1<8) c185_1 (by decide +kernel),fast_actual (by decide : 185<512) (by decide : 2<8) c185_2 (by decide +kernel),fast_actual (by decide : 185<512) (by decide : 3<8) c185_3 (by decide +kernel),fast_actual (by decide : 185<512) (by decide : 4<8) c185_4 (by decide +kernel),fast_actual (by decide : 185<512) (by decide : 5<8) c185_5 (by decide +kernel),fast_actual (by decide : 185<512) (by decide : 6<8) c185_6 (by decide +kernel),fast_actual (by decide : 185<512) (by decide : 7<8) c185_7 (by decide +kernel),trivial⟩ t185 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s186 : ReportFamily LowOK lowMeasure 186 1 t186.val :=
  certified_lower_tile (j:=186) (codes:=[c186_0.val, c186_1.val, c186_2.val, c186_3.val, c186_4.val, c186_5.val, c186_6.val, c186_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 186<512) (by decide : 0<8) c186_0 (by decide +kernel),fast_actual (by decide : 186<512) (by decide : 1<8) c186_1 (by decide +kernel),fast_actual (by decide : 186<512) (by decide : 2<8) c186_2 (by decide +kernel),fast_actual (by decide : 186<512) (by decide : 3<8) c186_3 (by decide +kernel),fast_actual (by decide : 186<512) (by decide : 4<8) c186_4 (by decide +kernel),fast_actual (by decide : 186<512) (by decide : 5<8) c186_5 (by decide +kernel),fast_actual (by decide : 186<512) (by decide : 6<8) c186_6 (by decide +kernel),fast_actual (by decide : 186<512) (by decide : 7<8) c186_7 (by decide +kernel),trivial⟩ t186 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s187 : ReportFamily LowOK lowMeasure 187 1 t187.val :=
  certified_lower_tile (j:=187) (codes:=[c187_0.val, c187_1.val, c187_2.val, c187_3.val, c187_4.val, c187_5.val, c187_6.val, c187_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 187<512) (by decide : 0<8) c187_0 (by decide +kernel),fast_actual (by decide : 187<512) (by decide : 1<8) c187_1 (by decide +kernel),fast_actual (by decide : 187<512) (by decide : 2<8) c187_2 (by decide +kernel),fast_actual (by decide : 187<512) (by decide : 3<8) c187_3 (by decide +kernel),fast_actual (by decide : 187<512) (by decide : 4<8) c187_4 (by decide +kernel),fast_actual (by decide : 187<512) (by decide : 5<8) c187_5 (by decide +kernel),fast_actual (by decide : 187<512) (by decide : 6<8) c187_6 (by decide +kernel),fast_actual (by decide : 187<512) (by decide : 7<8) c187_7 (by decide +kernel),trivial⟩ t187 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s188 : ReportFamily LowOK lowMeasure 188 1 t188.val :=
  certified_lower_tile (j:=188) (codes:=[c188_0.val, c188_1.val, c188_2.val, c188_3.val, c188_4.val, c188_5.val, c188_6.val, c188_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 188<512) (by decide : 0<8) c188_0 (by decide +kernel),fast_actual (by decide : 188<512) (by decide : 1<8) c188_1 (by decide +kernel),fast_actual (by decide : 188<512) (by decide : 2<8) c188_2 (by decide +kernel),fast_actual (by decide : 188<512) (by decide : 3<8) c188_3 (by decide +kernel),fast_actual (by decide : 188<512) (by decide : 4<8) c188_4 (by decide +kernel),fast_actual (by decide : 188<512) (by decide : 5<8) c188_5 (by decide +kernel),fast_actual (by decide : 188<512) (by decide : 6<8) c188_6 (by decide +kernel),fast_actual (by decide : 188<512) (by decide : 7<8) c188_7 (by decide +kernel),trivial⟩ t188 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s189 : ReportFamily LowOK lowMeasure 189 1 t189.val :=
  certified_lower_tile (j:=189) (codes:=[c189_0.val, c189_1.val, c189_2.val, c189_3.val, c189_4.val, c189_5.val, c189_6.val, c189_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 189<512) (by decide : 0<8) c189_0 (by decide +kernel),fast_actual (by decide : 189<512) (by decide : 1<8) c189_1 (by decide +kernel),fast_actual (by decide : 189<512) (by decide : 2<8) c189_2 (by decide +kernel),fast_actual (by decide : 189<512) (by decide : 3<8) c189_3 (by decide +kernel),fast_actual (by decide : 189<512) (by decide : 4<8) c189_4 (by decide +kernel),fast_actual (by decide : 189<512) (by decide : 5<8) c189_5 (by decide +kernel),fast_actual (by decide : 189<512) (by decide : 6<8) c189_6 (by decide +kernel),fast_actual (by decide : 189<512) (by decide : 7<8) c189_7 (by decide +kernel),trivial⟩ t189 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s190 : ReportFamily LowOK lowMeasure 190 1 t190.val :=
  certified_lower_tile (j:=190) (codes:=[c190_0.val, c190_1.val, c190_2.val, c190_3.val, c190_4.val, c190_5.val, c190_6.val, c190_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 190<512) (by decide : 0<8) c190_0 (by decide +kernel),fast_actual (by decide : 190<512) (by decide : 1<8) c190_1 (by decide +kernel),fast_actual (by decide : 190<512) (by decide : 2<8) c190_2 (by decide +kernel),fast_actual (by decide : 190<512) (by decide : 3<8) c190_3 (by decide +kernel),fast_actual (by decide : 190<512) (by decide : 4<8) c190_4 (by decide +kernel),fast_actual (by decide : 190<512) (by decide : 5<8) c190_5 (by decide +kernel),fast_actual (by decide : 190<512) (by decide : 6<8) c190_6 (by decide +kernel),fast_actual (by decide : 190<512) (by decide : 7<8) c190_7 (by decide +kernel),trivial⟩ t190 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s191 : ReportFamily LowOK lowMeasure 191 1 t191.val :=
  certified_lower_tile (j:=191) (codes:=[c191_0.val, c191_1.val, c191_2.val, c191_3.val, c191_4.val, c191_5.val, c191_6.val, c191_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 191<512) (by decide : 0<8) c191_0 (by decide +kernel),fast_actual (by decide : 191<512) (by decide : 1<8) c191_1 (by decide +kernel),fast_actual (by decide : 191<512) (by decide : 2<8) c191_2 (by decide +kernel),fast_actual (by decide : 191<512) (by decide : 3<8) c191_3 (by decide +kernel),fast_actual (by decide : 191<512) (by decide : 4<8) c191_4 (by decide +kernel),fast_actual (by decide : 191<512) (by decide : 5<8) c191_5 (by decide +kernel),fast_actual (by decide : 191<512) (by decide : 6<8) c191_6 (by decide +kernel),fast_actual (by decide : 191<512) (by decide : 7<8) c191_7 (by decide +kernel),trivial⟩ t191 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s192 : ReportFamily LowOK lowMeasure 192 1 t192.val :=
  certified_lower_tile (j:=192) (codes:=[c192_0.val, c192_1.val, c192_2.val, c192_3.val, c192_4.val, c192_5.val, c192_6.val, c192_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 192<512) (by decide : 0<8) c192_0 (by decide +kernel),fast_actual (by decide : 192<512) (by decide : 1<8) c192_1 (by decide +kernel),fast_actual (by decide : 192<512) (by decide : 2<8) c192_2 (by decide +kernel),fast_actual (by decide : 192<512) (by decide : 3<8) c192_3 (by decide +kernel),fast_actual (by decide : 192<512) (by decide : 4<8) c192_4 (by decide +kernel),fast_actual (by decide : 192<512) (by decide : 5<8) c192_5 (by decide +kernel),fast_actual (by decide : 192<512) (by decide : 6<8) c192_6 (by decide +kernel),fast_actual (by decide : 192<512) (by decide : 7<8) c192_7 (by decide +kernel),trivial⟩ t192 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s193 : ReportFamily LowOK lowMeasure 193 1 t193.val :=
  certified_lower_tile (j:=193) (codes:=[c193_0.val, c193_1.val, c193_2.val, c193_3.val, c193_4.val, c193_5.val, c193_6.val, c193_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 193<512) (by decide : 0<8) c193_0 (by decide +kernel),fast_actual (by decide : 193<512) (by decide : 1<8) c193_1 (by decide +kernel),fast_actual (by decide : 193<512) (by decide : 2<8) c193_2 (by decide +kernel),fast_actual (by decide : 193<512) (by decide : 3<8) c193_3 (by decide +kernel),fast_actual (by decide : 193<512) (by decide : 4<8) c193_4 (by decide +kernel),fast_actual (by decide : 193<512) (by decide : 5<8) c193_5 (by decide +kernel),fast_actual (by decide : 193<512) (by decide : 6<8) c193_6 (by decide +kernel),fast_actual (by decide : 193<512) (by decide : 7<8) c193_7 (by decide +kernel),trivial⟩ t193 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s194 : ReportFamily LowOK lowMeasure 194 1 t194.val :=
  certified_lower_tile (j:=194) (codes:=[c194_0.val, c194_1.val, c194_2.val, c194_3.val, c194_4.val, c194_5.val, c194_6.val, c194_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 194<512) (by decide : 0<8) c194_0 (by decide +kernel),fast_actual (by decide : 194<512) (by decide : 1<8) c194_1 (by decide +kernel),fast_actual (by decide : 194<512) (by decide : 2<8) c194_2 (by decide +kernel),fast_actual (by decide : 194<512) (by decide : 3<8) c194_3 (by decide +kernel),fast_actual (by decide : 194<512) (by decide : 4<8) c194_4 (by decide +kernel),fast_actual (by decide : 194<512) (by decide : 5<8) c194_5 (by decide +kernel),fast_actual (by decide : 194<512) (by decide : 6<8) c194_6 (by decide +kernel),fast_actual (by decide : 194<512) (by decide : 7<8) c194_7 (by decide +kernel),trivial⟩ t194 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s195 : ReportFamily LowOK lowMeasure 195 1 t195.val :=
  certified_lower_tile (j:=195) (codes:=[c195_0.val, c195_1.val, c195_2.val, c195_3.val, c195_4.val, c195_5.val, c195_6.val, c195_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 195<512) (by decide : 0<8) c195_0 (by decide +kernel),fast_actual (by decide : 195<512) (by decide : 1<8) c195_1 (by decide +kernel),fast_actual (by decide : 195<512) (by decide : 2<8) c195_2 (by decide +kernel),fast_actual (by decide : 195<512) (by decide : 3<8) c195_3 (by decide +kernel),fast_actual (by decide : 195<512) (by decide : 4<8) c195_4 (by decide +kernel),fast_actual (by decide : 195<512) (by decide : 5<8) c195_5 (by decide +kernel),fast_actual (by decide : 195<512) (by decide : 6<8) c195_6 (by decide +kernel),fast_actual (by decide : 195<512) (by decide : 7<8) c195_7 (by decide +kernel),trivial⟩ t195 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s196 : ReportFamily LowOK lowMeasure 196 1 t196.val :=
  certified_lower_tile (j:=196) (codes:=[c196_0.val, c196_1.val, c196_2.val, c196_3.val, c196_4.val, c196_5.val, c196_6.val, c196_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 196<512) (by decide : 0<8) c196_0 (by decide +kernel),fast_actual (by decide : 196<512) (by decide : 1<8) c196_1 (by decide +kernel),fast_actual (by decide : 196<512) (by decide : 2<8) c196_2 (by decide +kernel),fast_actual (by decide : 196<512) (by decide : 3<8) c196_3 (by decide +kernel),fast_actual (by decide : 196<512) (by decide : 4<8) c196_4 (by decide +kernel),fast_actual (by decide : 196<512) (by decide : 5<8) c196_5 (by decide +kernel),fast_actual (by decide : 196<512) (by decide : 6<8) c196_6 (by decide +kernel),fast_actual (by decide : 196<512) (by decide : 7<8) c196_7 (by decide +kernel),trivial⟩ t196 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s197 : ReportFamily LowOK lowMeasure 197 1 t197.val :=
  certified_lower_tile (j:=197) (codes:=[c197_0.val, c197_1.val, c197_2.val, c197_3.val, c197_4.val, c197_5.val, c197_6.val, c197_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 197<512) (by decide : 0<8) c197_0 (by decide +kernel),fast_actual (by decide : 197<512) (by decide : 1<8) c197_1 (by decide +kernel),fast_actual (by decide : 197<512) (by decide : 2<8) c197_2 (by decide +kernel),fast_actual (by decide : 197<512) (by decide : 3<8) c197_3 (by decide +kernel),fast_actual (by decide : 197<512) (by decide : 4<8) c197_4 (by decide +kernel),fast_actual (by decide : 197<512) (by decide : 5<8) c197_5 (by decide +kernel),fast_actual (by decide : 197<512) (by decide : 6<8) c197_6 (by decide +kernel),fast_actual (by decide : 197<512) (by decide : 7<8) c197_7 (by decide +kernel),trivial⟩ t197 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s198 : ReportFamily LowOK lowMeasure 198 1 t198.val :=
  certified_lower_tile (j:=198) (codes:=[c198_0.val, c198_1.val, c198_2.val, c198_3.val, c198_4.val, c198_5.val, c198_6.val, c198_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 198<512) (by decide : 0<8) c198_0 (by decide +kernel),fast_actual (by decide : 198<512) (by decide : 1<8) c198_1 (by decide +kernel),fast_actual (by decide : 198<512) (by decide : 2<8) c198_2 (by decide +kernel),fast_actual (by decide : 198<512) (by decide : 3<8) c198_3 (by decide +kernel),fast_actual (by decide : 198<512) (by decide : 4<8) c198_4 (by decide +kernel),fast_actual (by decide : 198<512) (by decide : 5<8) c198_5 (by decide +kernel),fast_actual (by decide : 198<512) (by decide : 6<8) c198_6 (by decide +kernel),fast_actual (by decide : 198<512) (by decide : 7<8) c198_7 (by decide +kernel),trivial⟩ t198 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s199 : ReportFamily LowOK lowMeasure 199 1 t199.val :=
  certified_lower_tile (j:=199) (codes:=[c199_0.val, c199_1.val, c199_2.val, c199_3.val, c199_4.val, c199_5.val, c199_6.val, c199_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 199<512) (by decide : 0<8) c199_0 (by decide +kernel),fast_actual (by decide : 199<512) (by decide : 1<8) c199_1 (by decide +kernel),fast_actual (by decide : 199<512) (by decide : 2<8) c199_2 (by decide +kernel),fast_actual (by decide : 199<512) (by decide : 3<8) c199_3 (by decide +kernel),fast_actual (by decide : 199<512) (by decide : 4<8) c199_4 (by decide +kernel),fast_actual (by decide : 199<512) (by decide : 5<8) c199_5 (by decide +kernel),fast_actual (by decide : 199<512) (by decide : 6<8) c199_6 (by decide +kernel),fast_actual (by decide : 199<512) (by decide : 7<8) c199_7 (by decide +kernel),trivial⟩ t199 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s200 : ReportFamily LowOK lowMeasure 200 1 t200.val :=
  certified_lower_tile (j:=200) (codes:=[c200_0.val, c200_1.val, c200_2.val, c200_3.val, c200_4.val, c200_5.val, c200_6.val, c200_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 200<512) (by decide : 0<8) c200_0 (by decide +kernel),fast_actual (by decide : 200<512) (by decide : 1<8) c200_1 (by decide +kernel),fast_actual (by decide : 200<512) (by decide : 2<8) c200_2 (by decide +kernel),fast_actual (by decide : 200<512) (by decide : 3<8) c200_3 (by decide +kernel),fast_actual (by decide : 200<512) (by decide : 4<8) c200_4 (by decide +kernel),fast_actual (by decide : 200<512) (by decide : 5<8) c200_5 (by decide +kernel),fast_actual (by decide : 200<512) (by decide : 6<8) c200_6 (by decide +kernel),fast_actual (by decide : 200<512) (by decide : 7<8) c200_7 (by decide +kernel),trivial⟩ t200 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s201 : ReportFamily LowOK lowMeasure 201 1 t201.val :=
  certified_lower_tile (j:=201) (codes:=[c201_0.val, c201_1.val, c201_2.val, c201_3.val, c201_4.val, c201_5.val, c201_6.val, c201_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 201<512) (by decide : 0<8) c201_0 (by decide +kernel),fast_actual (by decide : 201<512) (by decide : 1<8) c201_1 (by decide +kernel),fast_actual (by decide : 201<512) (by decide : 2<8) c201_2 (by decide +kernel),fast_actual (by decide : 201<512) (by decide : 3<8) c201_3 (by decide +kernel),fast_actual (by decide : 201<512) (by decide : 4<8) c201_4 (by decide +kernel),fast_actual (by decide : 201<512) (by decide : 5<8) c201_5 (by decide +kernel),fast_actual (by decide : 201<512) (by decide : 6<8) c201_6 (by decide +kernel),fast_actual (by decide : 201<512) (by decide : 7<8) c201_7 (by decide +kernel),trivial⟩ t201 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s202 : ReportFamily LowOK lowMeasure 202 1 t202.val :=
  certified_lower_tile (j:=202) (codes:=[c202_0.val, c202_1.val, c202_2.val, c202_3.val, c202_4.val, c202_5.val, c202_6.val, c202_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 202<512) (by decide : 0<8) c202_0 (by decide +kernel),fast_actual (by decide : 202<512) (by decide : 1<8) c202_1 (by decide +kernel),fast_actual (by decide : 202<512) (by decide : 2<8) c202_2 (by decide +kernel),fast_actual (by decide : 202<512) (by decide : 3<8) c202_3 (by decide +kernel),fast_actual (by decide : 202<512) (by decide : 4<8) c202_4 (by decide +kernel),fast_actual (by decide : 202<512) (by decide : 5<8) c202_5 (by decide +kernel),fast_actual (by decide : 202<512) (by decide : 6<8) c202_6 (by decide +kernel),fast_actual (by decide : 202<512) (by decide : 7<8) c202_7 (by decide +kernel),trivial⟩ t202 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s203 : ReportFamily LowOK lowMeasure 203 1 t203.val :=
  certified_lower_tile (j:=203) (codes:=[c203_0.val, c203_1.val, c203_2.val, c203_3.val, c203_4.val, c203_5.val, c203_6.val, c203_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 203<512) (by decide : 0<8) c203_0 (by decide +kernel),fast_actual (by decide : 203<512) (by decide : 1<8) c203_1 (by decide +kernel),fast_actual (by decide : 203<512) (by decide : 2<8) c203_2 (by decide +kernel),fast_actual (by decide : 203<512) (by decide : 3<8) c203_3 (by decide +kernel),fast_actual (by decide : 203<512) (by decide : 4<8) c203_4 (by decide +kernel),fast_actual (by decide : 203<512) (by decide : 5<8) c203_5 (by decide +kernel),fast_actual (by decide : 203<512) (by decide : 6<8) c203_6 (by decide +kernel),fast_actual (by decide : 203<512) (by decide : 7<8) c203_7 (by decide +kernel),trivial⟩ t203 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s204 : ReportFamily LowOK lowMeasure 204 1 t204.val :=
  certified_lower_tile (j:=204) (codes:=[c204_0.val, c204_1.val, c204_2.val, c204_3.val, c204_4.val, c204_5.val, c204_6.val, c204_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 204<512) (by decide : 0<8) c204_0 (by decide +kernel),fast_actual (by decide : 204<512) (by decide : 1<8) c204_1 (by decide +kernel),fast_actual (by decide : 204<512) (by decide : 2<8) c204_2 (by decide +kernel),fast_actual (by decide : 204<512) (by decide : 3<8) c204_3 (by decide +kernel),fast_actual (by decide : 204<512) (by decide : 4<8) c204_4 (by decide +kernel),fast_actual (by decide : 204<512) (by decide : 5<8) c204_5 (by decide +kernel),fast_actual (by decide : 204<512) (by decide : 6<8) c204_6 (by decide +kernel),fast_actual (by decide : 204<512) (by decide : 7<8) c204_7 (by decide +kernel),trivial⟩ t204 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s205 : ReportFamily LowOK lowMeasure 205 1 t205.val :=
  certified_lower_tile (j:=205) (codes:=[c205_0.val, c205_1.val, c205_2.val, c205_3.val, c205_4.val, c205_5.val, c205_6.val, c205_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 205<512) (by decide : 0<8) c205_0 (by decide +kernel),fast_actual (by decide : 205<512) (by decide : 1<8) c205_1 (by decide +kernel),fast_actual (by decide : 205<512) (by decide : 2<8) c205_2 (by decide +kernel),fast_actual (by decide : 205<512) (by decide : 3<8) c205_3 (by decide +kernel),fast_actual (by decide : 205<512) (by decide : 4<8) c205_4 (by decide +kernel),fast_actual (by decide : 205<512) (by decide : 5<8) c205_5 (by decide +kernel),fast_actual (by decide : 205<512) (by decide : 6<8) c205_6 (by decide +kernel),fast_actual (by decide : 205<512) (by decide : 7<8) c205_7 (by decide +kernel),trivial⟩ t205 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s206 : ReportFamily LowOK lowMeasure 206 1 t206.val :=
  certified_lower_tile (j:=206) (codes:=[c206_0.val, c206_1.val, c206_2.val, c206_3.val, c206_4.val, c206_5.val, c206_6.val, c206_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 206<512) (by decide : 0<8) c206_0 (by decide +kernel),fast_actual (by decide : 206<512) (by decide : 1<8) c206_1 (by decide +kernel),fast_actual (by decide : 206<512) (by decide : 2<8) c206_2 (by decide +kernel),fast_actual (by decide : 206<512) (by decide : 3<8) c206_3 (by decide +kernel),fast_actual (by decide : 206<512) (by decide : 4<8) c206_4 (by decide +kernel),fast_actual (by decide : 206<512) (by decide : 5<8) c206_5 (by decide +kernel),fast_actual (by decide : 206<512) (by decide : 6<8) c206_6 (by decide +kernel),fast_actual (by decide : 206<512) (by decide : 7<8) c206_7 (by decide +kernel),trivial⟩ t206 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s207 : ReportFamily LowOK lowMeasure 207 1 t207.val :=
  certified_lower_tile (j:=207) (codes:=[c207_0.val, c207_1.val, c207_2.val, c207_3.val, c207_4.val, c207_5.val, c207_6.val, c207_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 207<512) (by decide : 0<8) c207_0 (by decide +kernel),fast_actual (by decide : 207<512) (by decide : 1<8) c207_1 (by decide +kernel),fast_actual (by decide : 207<512) (by decide : 2<8) c207_2 (by decide +kernel),fast_actual (by decide : 207<512) (by decide : 3<8) c207_3 (by decide +kernel),fast_actual (by decide : 207<512) (by decide : 4<8) c207_4 (by decide +kernel),fast_actual (by decide : 207<512) (by decide : 5<8) c207_5 (by decide +kernel),fast_actual (by decide : 207<512) (by decide : 6<8) c207_6 (by decide +kernel),fast_actual (by decide : 207<512) (by decide : 7<8) c207_7 (by decide +kernel),trivial⟩ t207 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s208 : ReportFamily LowOK lowMeasure 208 1 t208.val :=
  certified_lower_tile (j:=208) (codes:=[c208_0.val, c208_1.val, c208_2.val, c208_3.val, c208_4.val, c208_5.val, c208_6.val, c208_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 208<512) (by decide : 0<8) c208_0 (by decide +kernel),fast_actual (by decide : 208<512) (by decide : 1<8) c208_1 (by decide +kernel),fast_actual (by decide : 208<512) (by decide : 2<8) c208_2 (by decide +kernel),fast_actual (by decide : 208<512) (by decide : 3<8) c208_3 (by decide +kernel),fast_actual (by decide : 208<512) (by decide : 4<8) c208_4 (by decide +kernel),fast_actual (by decide : 208<512) (by decide : 5<8) c208_5 (by decide +kernel),fast_actual (by decide : 208<512) (by decide : 6<8) c208_6 (by decide +kernel),fast_actual (by decide : 208<512) (by decide : 7<8) c208_7 (by decide +kernel),trivial⟩ t208 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s209 : ReportFamily LowOK lowMeasure 209 1 t209.val :=
  certified_lower_tile (j:=209) (codes:=[c209_0.val, c209_1.val, c209_2.val, c209_3.val, c209_4.val, c209_5.val, c209_6.val, c209_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 209<512) (by decide : 0<8) c209_0 (by decide +kernel),fast_actual (by decide : 209<512) (by decide : 1<8) c209_1 (by decide +kernel),fast_actual (by decide : 209<512) (by decide : 2<8) c209_2 (by decide +kernel),fast_actual (by decide : 209<512) (by decide : 3<8) c209_3 (by decide +kernel),fast_actual (by decide : 209<512) (by decide : 4<8) c209_4 (by decide +kernel),fast_actual (by decide : 209<512) (by decide : 5<8) c209_5 (by decide +kernel),fast_actual (by decide : 209<512) (by decide : 6<8) c209_6 (by decide +kernel),fast_actual (by decide : 209<512) (by decide : 7<8) c209_7 (by decide +kernel),trivial⟩ t209 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s210 : ReportFamily LowOK lowMeasure 210 1 t210.val :=
  certified_lower_tile (j:=210) (codes:=[c210_0.val, c210_1.val, c210_2.val, c210_3.val, c210_4.val, c210_5.val, c210_6.val, c210_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 210<512) (by decide : 0<8) c210_0 (by decide +kernel),fast_actual (by decide : 210<512) (by decide : 1<8) c210_1 (by decide +kernel),fast_actual (by decide : 210<512) (by decide : 2<8) c210_2 (by decide +kernel),fast_actual (by decide : 210<512) (by decide : 3<8) c210_3 (by decide +kernel),fast_actual (by decide : 210<512) (by decide : 4<8) c210_4 (by decide +kernel),fast_actual (by decide : 210<512) (by decide : 5<8) c210_5 (by decide +kernel),fast_actual (by decide : 210<512) (by decide : 6<8) c210_6 (by decide +kernel),fast_actual (by decide : 210<512) (by decide : 7<8) c210_7 (by decide +kernel),trivial⟩ t210 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s211 : ReportFamily LowOK lowMeasure 211 1 t211.val :=
  certified_lower_tile (j:=211) (codes:=[c211_0.val, c211_1.val, c211_2.val, c211_3.val, c211_4.val, c211_5.val, c211_6.val, c211_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 211<512) (by decide : 0<8) c211_0 (by decide +kernel),fast_actual (by decide : 211<512) (by decide : 1<8) c211_1 (by decide +kernel),fast_actual (by decide : 211<512) (by decide : 2<8) c211_2 (by decide +kernel),fast_actual (by decide : 211<512) (by decide : 3<8) c211_3 (by decide +kernel),fast_actual (by decide : 211<512) (by decide : 4<8) c211_4 (by decide +kernel),fast_actual (by decide : 211<512) (by decide : 5<8) c211_5 (by decide +kernel),fast_actual (by decide : 211<512) (by decide : 6<8) c211_6 (by decide +kernel),fast_actual (by decide : 211<512) (by decide : 7<8) c211_7 (by decide +kernel),trivial⟩ t211 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s212 : ReportFamily LowOK lowMeasure 212 1 t212.val :=
  certified_lower_tile (j:=212) (codes:=[c212_0.val, c212_1.val, c212_2.val, c212_3.val, c212_4.val, c212_5.val, c212_6.val, c212_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 212<512) (by decide : 0<8) c212_0 (by decide +kernel),fast_actual (by decide : 212<512) (by decide : 1<8) c212_1 (by decide +kernel),fast_actual (by decide : 212<512) (by decide : 2<8) c212_2 (by decide +kernel),fast_actual (by decide : 212<512) (by decide : 3<8) c212_3 (by decide +kernel),fast_actual (by decide : 212<512) (by decide : 4<8) c212_4 (by decide +kernel),fast_actual (by decide : 212<512) (by decide : 5<8) c212_5 (by decide +kernel),fast_actual (by decide : 212<512) (by decide : 6<8) c212_6 (by decide +kernel),fast_actual (by decide : 212<512) (by decide : 7<8) c212_7 (by decide +kernel),trivial⟩ t212 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s213 : ReportFamily LowOK lowMeasure 213 1 t213.val :=
  certified_lower_tile (j:=213) (codes:=[c213_0.val, c213_1.val, c213_2.val, c213_3.val, c213_4.val, c213_5.val, c213_6.val, c213_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 213<512) (by decide : 0<8) c213_0 (by decide +kernel),fast_actual (by decide : 213<512) (by decide : 1<8) c213_1 (by decide +kernel),fast_actual (by decide : 213<512) (by decide : 2<8) c213_2 (by decide +kernel),fast_actual (by decide : 213<512) (by decide : 3<8) c213_3 (by decide +kernel),fast_actual (by decide : 213<512) (by decide : 4<8) c213_4 (by decide +kernel),fast_actual (by decide : 213<512) (by decide : 5<8) c213_5 (by decide +kernel),fast_actual (by decide : 213<512) (by decide : 6<8) c213_6 (by decide +kernel),fast_actual (by decide : 213<512) (by decide : 7<8) c213_7 (by decide +kernel),trivial⟩ t213 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s214 : ReportFamily LowOK lowMeasure 214 1 t214.val :=
  certified_lower_tile (j:=214) (codes:=[c214_0.val, c214_1.val, c214_2.val, c214_3.val, c214_4.val, c214_5.val, c214_6.val, c214_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 214<512) (by decide : 0<8) c214_0 (by decide +kernel),fast_actual (by decide : 214<512) (by decide : 1<8) c214_1 (by decide +kernel),fast_actual (by decide : 214<512) (by decide : 2<8) c214_2 (by decide +kernel),fast_actual (by decide : 214<512) (by decide : 3<8) c214_3 (by decide +kernel),fast_actual (by decide : 214<512) (by decide : 4<8) c214_4 (by decide +kernel),fast_actual (by decide : 214<512) (by decide : 5<8) c214_5 (by decide +kernel),fast_actual (by decide : 214<512) (by decide : 6<8) c214_6 (by decide +kernel),fast_actual (by decide : 214<512) (by decide : 7<8) c214_7 (by decide +kernel),trivial⟩ t214 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s215 : ReportFamily LowOK lowMeasure 215 1 t215.val :=
  certified_lower_tile (j:=215) (codes:=[c215_0.val, c215_1.val, c215_2.val, c215_3.val, c215_4.val, c215_5.val, c215_6.val, c215_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 215<512) (by decide : 0<8) c215_0 (by decide +kernel),fast_actual (by decide : 215<512) (by decide : 1<8) c215_1 (by decide +kernel),fast_actual (by decide : 215<512) (by decide : 2<8) c215_2 (by decide +kernel),fast_actual (by decide : 215<512) (by decide : 3<8) c215_3 (by decide +kernel),fast_actual (by decide : 215<512) (by decide : 4<8) c215_4 (by decide +kernel),fast_actual (by decide : 215<512) (by decide : 5<8) c215_5 (by decide +kernel),fast_actual (by decide : 215<512) (by decide : 6<8) c215_6 (by decide +kernel),fast_actual (by decide : 215<512) (by decide : 7<8) c215_7 (by decide +kernel),trivial⟩ t215 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s216 : ReportFamily LowOK lowMeasure 216 1 t216.val :=
  certified_lower_tile (j:=216) (codes:=[c216_0.val, c216_1.val, c216_2.val, c216_3.val, c216_4.val, c216_5.val, c216_6.val, c216_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 216<512) (by decide : 0<8) c216_0 (by decide +kernel),fast_actual (by decide : 216<512) (by decide : 1<8) c216_1 (by decide +kernel),fast_actual (by decide : 216<512) (by decide : 2<8) c216_2 (by decide +kernel),fast_actual (by decide : 216<512) (by decide : 3<8) c216_3 (by decide +kernel),fast_actual (by decide : 216<512) (by decide : 4<8) c216_4 (by decide +kernel),fast_actual (by decide : 216<512) (by decide : 5<8) c216_5 (by decide +kernel),fast_actual (by decide : 216<512) (by decide : 6<8) c216_6 (by decide +kernel),fast_actual (by decide : 216<512) (by decide : 7<8) c216_7 (by decide +kernel),trivial⟩ t216 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s217 : ReportFamily LowOK lowMeasure 217 1 t217.val :=
  certified_lower_tile (j:=217) (codes:=[c217_0.val, c217_1.val, c217_2.val, c217_3.val, c217_4.val, c217_5.val, c217_6.val, c217_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 217<512) (by decide : 0<8) c217_0 (by decide +kernel),fast_actual (by decide : 217<512) (by decide : 1<8) c217_1 (by decide +kernel),fast_actual (by decide : 217<512) (by decide : 2<8) c217_2 (by decide +kernel),fast_actual (by decide : 217<512) (by decide : 3<8) c217_3 (by decide +kernel),fast_actual (by decide : 217<512) (by decide : 4<8) c217_4 (by decide +kernel),fast_actual (by decide : 217<512) (by decide : 5<8) c217_5 (by decide +kernel),fast_actual (by decide : 217<512) (by decide : 6<8) c217_6 (by decide +kernel),fast_actual (by decide : 217<512) (by decide : 7<8) c217_7 (by decide +kernel),trivial⟩ t217 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s218 : ReportFamily LowOK lowMeasure 218 1 t218.val :=
  certified_lower_tile (j:=218) (codes:=[c218_0.val, c218_1.val, c218_2.val, c218_3.val, c218_4.val, c218_5.val, c218_6.val, c218_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 218<512) (by decide : 0<8) c218_0 (by decide +kernel),fast_actual (by decide : 218<512) (by decide : 1<8) c218_1 (by decide +kernel),fast_actual (by decide : 218<512) (by decide : 2<8) c218_2 (by decide +kernel),fast_actual (by decide : 218<512) (by decide : 3<8) c218_3 (by decide +kernel),fast_actual (by decide : 218<512) (by decide : 4<8) c218_4 (by decide +kernel),fast_actual (by decide : 218<512) (by decide : 5<8) c218_5 (by decide +kernel),fast_actual (by decide : 218<512) (by decide : 6<8) c218_6 (by decide +kernel),fast_actual (by decide : 218<512) (by decide : 7<8) c218_7 (by decide +kernel),trivial⟩ t218 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s219 : ReportFamily LowOK lowMeasure 219 1 t219.val :=
  certified_lower_tile (j:=219) (codes:=[c219_0.val, c219_1.val, c219_2.val, c219_3.val, c219_4.val, c219_5.val, c219_6.val, c219_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 219<512) (by decide : 0<8) c219_0 (by decide +kernel),fast_actual (by decide : 219<512) (by decide : 1<8) c219_1 (by decide +kernel),fast_actual (by decide : 219<512) (by decide : 2<8) c219_2 (by decide +kernel),fast_actual (by decide : 219<512) (by decide : 3<8) c219_3 (by decide +kernel),fast_actual (by decide : 219<512) (by decide : 4<8) c219_4 (by decide +kernel),fast_actual (by decide : 219<512) (by decide : 5<8) c219_5 (by decide +kernel),fast_actual (by decide : 219<512) (by decide : 6<8) c219_6 (by decide +kernel),fast_actual (by decide : 219<512) (by decide : 7<8) c219_7 (by decide +kernel),trivial⟩ t219 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s220 : ReportFamily LowOK lowMeasure 220 1 t220.val :=
  certified_lower_tile (j:=220) (codes:=[c220_0.val, c220_1.val, c220_2.val, c220_3.val, c220_4.val, c220_5.val, c220_6.val, c220_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 220<512) (by decide : 0<8) c220_0 (by decide +kernel),fast_actual (by decide : 220<512) (by decide : 1<8) c220_1 (by decide +kernel),fast_actual (by decide : 220<512) (by decide : 2<8) c220_2 (by decide +kernel),fast_actual (by decide : 220<512) (by decide : 3<8) c220_3 (by decide +kernel),fast_actual (by decide : 220<512) (by decide : 4<8) c220_4 (by decide +kernel),fast_actual (by decide : 220<512) (by decide : 5<8) c220_5 (by decide +kernel),fast_actual (by decide : 220<512) (by decide : 6<8) c220_6 (by decide +kernel),fast_actual (by decide : 220<512) (by decide : 7<8) c220_7 (by decide +kernel),trivial⟩ t220 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s221 : ReportFamily LowOK lowMeasure 221 1 t221.val :=
  certified_lower_tile (j:=221) (codes:=[c221_0.val, c221_1.val, c221_2.val, c221_3.val, c221_4.val, c221_5.val, c221_6.val, c221_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 221<512) (by decide : 0<8) c221_0 (by decide +kernel),fast_actual (by decide : 221<512) (by decide : 1<8) c221_1 (by decide +kernel),fast_actual (by decide : 221<512) (by decide : 2<8) c221_2 (by decide +kernel),fast_actual (by decide : 221<512) (by decide : 3<8) c221_3 (by decide +kernel),fast_actual (by decide : 221<512) (by decide : 4<8) c221_4 (by decide +kernel),fast_actual (by decide : 221<512) (by decide : 5<8) c221_5 (by decide +kernel),fast_actual (by decide : 221<512) (by decide : 6<8) c221_6 (by decide +kernel),fast_actual (by decide : 221<512) (by decide : 7<8) c221_7 (by decide +kernel),trivial⟩ t221 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s222 : ReportFamily LowOK lowMeasure 222 1 t222.val :=
  certified_lower_tile (j:=222) (codes:=[c222_0.val, c222_1.val, c222_2.val, c222_3.val, c222_4.val, c222_5.val, c222_6.val, c222_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 222<512) (by decide : 0<8) c222_0 (by decide +kernel),fast_actual (by decide : 222<512) (by decide : 1<8) c222_1 (by decide +kernel),fast_actual (by decide : 222<512) (by decide : 2<8) c222_2 (by decide +kernel),fast_actual (by decide : 222<512) (by decide : 3<8) c222_3 (by decide +kernel),fast_actual (by decide : 222<512) (by decide : 4<8) c222_4 (by decide +kernel),fast_actual (by decide : 222<512) (by decide : 5<8) c222_5 (by decide +kernel),fast_actual (by decide : 222<512) (by decide : 6<8) c222_6 (by decide +kernel),fast_actual (by decide : 222<512) (by decide : 7<8) c222_7 (by decide +kernel),trivial⟩ t222 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s223 : ReportFamily LowOK lowMeasure 223 1 t223.val :=
  certified_lower_tile (j:=223) (codes:=[c223_0.val, c223_1.val, c223_2.val, c223_3.val, c223_4.val, c223_5.val, c223_6.val, c223_7.val]) (by decide) (by decide) ⟨fast_actual (by decide : 223<512) (by decide : 0<8) c223_0 (by decide +kernel),fast_actual (by decide : 223<512) (by decide : 1<8) c223_1 (by decide +kernel),fast_actual (by decide : 223<512) (by decide : 2<8) c223_2 (by decide +kernel),fast_actual (by decide : 223<512) (by decide : 3<8) c223_3 (by decide +kernel),fast_actual (by decide : 223<512) (by decide : 4<8) c223_4 (by decide +kernel),fast_actual (by decide : 223<512) (by decide : 5<8) c223_5 (by decide +kernel),fast_actual (by decide : 223<512) (by decide : 6<8) c223_6 (by decide +kernel),fast_actual (by decide : 223<512) (by decide : 7<8) c223_7 (by decide +kernel),trivial⟩ t223 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s32 : ReportFamily LowOK lowMeasure 32 1 t32.val :=
  certified_lower_tile (j:=32) (codes:=[c32_0.val, c32_1.val, c32_2.val, c32_3.val, c32_4.val, c32_5.val, c32_6.val, c32_7.val]) (by decide) (by decide) ⟨c32_0.property,c32_1.property,c32_2.property,c32_3.property,c32_4.property,c32_5.property,c32_6.property,c32_7.property,trivial⟩ t32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s33 : ReportFamily LowOK lowMeasure 33 1 t33.val :=
  certified_lower_tile (j:=33) (codes:=[c33_0.val, c33_1.val, c33_2.val, c33_3.val, c33_4.val, c33_5.val, c33_6.val, c33_7.val]) (by decide) (by decide) ⟨c33_0.property,c33_1.property,c33_2.property,c33_3.property,c33_4.property,c33_5.property,c33_6.property,c33_7.property,trivial⟩ t33 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s34 : ReportFamily LowOK lowMeasure 34 1 t34.val :=
  certified_lower_tile (j:=34) (codes:=[c34_0.val, c34_1.val, c34_2.val, c34_3.val, c34_4.val, c34_5.val, c34_6.val, c34_7.val]) (by decide) (by decide) ⟨c34_0.property,c34_1.property,c34_2.property,c34_3.property,c34_4.property,c34_5.property,c34_6.property,c34_7.property,trivial⟩ t34 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s35 : ReportFamily LowOK lowMeasure 35 1 t35.val :=
  certified_lower_tile (j:=35) (codes:=[c35_0.val, c35_1.val, c35_2.val, c35_3.val, c35_4.val, c35_5.val, c35_6.val, c35_7.val]) (by decide) (by decide) ⟨c35_0.property,c35_1.property,c35_2.property,c35_3.property,c35_4.property,c35_5.property,c35_6.property,c35_7.property,trivial⟩ t35 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s36 : ReportFamily LowOK lowMeasure 36 1 t36.val :=
  certified_lower_tile (j:=36) (codes:=[c36_0.val, c36_1.val, c36_2.val, c36_3.val, c36_4.val, c36_5.val, c36_6.val, c36_7.val]) (by decide) (by decide) ⟨c36_0.property,c36_1.property,c36_2.property,c36_3.property,c36_4.property,c36_5.property,c36_6.property,c36_7.property,trivial⟩ t36 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s37 : ReportFamily LowOK lowMeasure 37 1 t37.val :=
  certified_lower_tile (j:=37) (codes:=[c37_0.val, c37_1.val, c37_2.val, c37_3.val, c37_4.val, c37_5.val, c37_6.val, c37_7.val]) (by decide) (by decide) ⟨c37_0.property,c37_1.property,c37_2.property,c37_3.property,c37_4.property,c37_5.property,c37_6.property,c37_7.property,trivial⟩ t37 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s38 : ReportFamily LowOK lowMeasure 38 1 t38.val :=
  certified_lower_tile (j:=38) (codes:=[c38_0.val, c38_1.val, c38_2.val, c38_3.val, c38_4.val, c38_5.val, c38_6.val, c38_7.val]) (by decide) (by decide) ⟨c38_0.property,c38_1.property,c38_2.property,c38_3.property,c38_4.property,c38_5.property,c38_6.property,c38_7.property,trivial⟩ t38 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s39 : ReportFamily LowOK lowMeasure 39 1 t39.val :=
  certified_lower_tile (j:=39) (codes:=[c39_0.val, c39_1.val, c39_2.val, c39_3.val, c39_4.val, c39_5.val, c39_6.val, c39_7.val]) (by decide) (by decide) ⟨c39_0.property,c39_1.property,c39_2.property,c39_3.property,c39_4.property,c39_5.property,c39_6.property,c39_7.property,trivial⟩ t39 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end
