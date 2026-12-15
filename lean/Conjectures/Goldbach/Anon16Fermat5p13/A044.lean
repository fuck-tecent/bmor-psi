import Conjectures.Goldbach.Anon16Fermat5p13.A043
import Conjectures.Goldbach.Anon16Fermat5p13.NRaw
import Conjectures.Goldbach.Anon16Fermat5p13.NGroup0
import Conjectures.Goldbach.Anon16Fermat5p13.NGroup1
import Conjectures.Goldbach.Anon16Fermat5p13.NGroup2
import Conjectures.Goldbach.Anon16Fermat5p13.NGroup3
import Conjectures.Goldbach.Anon16Fermat5p13.NGroup4
import Conjectures.Goldbach.Anon16Fermat5p13.NGroup5
import Conjectures.Goldbach.Anon16Fermat5p13.NGroup6
import Conjectures.Goldbach.Anon16Fermat5p13.NGroup7

namespace Fermat513.NormCert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem raw_spec (u : Nat × List Int) (h : rawCheck u = true) : validNormFast u = true := by
  simp only [rawCheck,Bool.and_eq_true] at h
  have r : List.range 13 = [0,1,2,3,4,5,6,7,8,9,10,11,12] := rfl
  unfold validNormFast
  rw [r]
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨⟨h.1,h.2.1.1.1.1.1.1.1.1.1.1.1.1.1⟩,h.2.1.1.1.1.1.1.1.1.1.1.1.1.2, h.2.1.1.1.1.1.1.1.1.1.1.1.2, h.2.1.1.1.1.1.1.1.1.1.1.2, h.2.1.1.1.1.1.1.1.1.1.2, h.2.1.1.1.1.1.1.1.1.2, h.2.1.1.1.1.1.1.1.2, h.2.1.1.1.1.1.1.2, h.2.1.1.1.1.1.2, h.2.1.1.1.1.2, h.2.1.1.1.2, h.2.1.1.2, h.2.1.2, h.2.2, trivial⟩
end Fermat513.NormCert

namespace Fermat513.NormCert

/- Kronecker substitution for traces in ℤ[X]/(X^13-2).
For the range used by the certificates each coefficient is much smaller
than half the radix. Reducing the packed power modulo the packed relation
then taking its low digit recovers the constant term exactly. -/

theorem weight_add (u v : List ℤ) : weight (plus u v) ≤ weight u + weight v := by
  induction u generalizing v with
  | nil => simp [plus,weight]
  | cons a u ih =>
    cases v with
    | nil => simp [plus,weight]
    | cons b v =>
      rw [plus,weight,weight,weight]
      have := ih v
      have := Int.natAbs_add_le a b
      omega

theorem weight_scale (a : ℤ) (u : List ℤ) :
    weight (u.map (a * ·)) = a.natAbs * weight u := by
  induction u with
  | nil => simp [weight]
  | cons b u ih => rw [List.map_cons,weight,weight,Int.natAbs_mul,ih,Nat.mul_add]

theorem weight_times (u v : List ℤ) : weight (times u v) ≤ weight u * weight v := by
  induction u with
  | nil => simp [times,weight]
  | cons a u ih =>
    rw [times,weight,Nat.add_mul]
    refine le_trans (weight_add _ _) ?_
    rw [weight_scale,weight,Int.natAbs_zero,Nat.zero_add]
    exact Nat.add_le_add_left ih _

theorem weight_append (u v : List ℤ) : weight (u ++ v) = weight u + weight v := by
  induction u with
  | nil => simp [weight]
  | cons a u ih => rw [List.cons_append,weight,weight,ih,Nat.add_assoc]

theorem weight_reduce (u : List ℤ) : weight (reduceOnce u) ≤ 2 * weight u := by
  unfold reduceOnce
  refine le_trans (weight_add _ _) ?_
  have h := weight_append (u.take 13) (u.drop 13)
  rw [List.take_append_drop] at h
  rw [weight_scale,show (2 : ℤ).natAbs = 2 by rfl]
  omega

theorem weight_reps {a : List ℤ} (ha : weight a ≤ 2048) (k : ℕ) :
    weight (reps a k) ≤ 4096 ^ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [reps,pow_succ']
    refine le_trans (weight_reduce _) (le_trans (Nat.mul_le_mul_left _ (weight_times _ _)) ?_)
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

theorem atInt_bound (b : ℤ) (hb : 1 ≤ b.natAbs) (a : List ℤ) (n : ℕ)
    (h : a.length ≤ n+1) : (atInt a b).natAbs ≤ weight a * b.natAbs ^ n := by
  induction a generalizing n with
  | nil => simp [atInt,weight]
  | cons c u ih =>
    cases n with
    | zero =>
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h; omega)
      simp [hu,atInt,weight]
    | succ n =>
      change (c + b * atInt u b).natAbs ≤ _
      refine le_trans (Int.natAbs_add_le _ _) ?_
      rw [weight,Int.natAbs_mul,Nat.add_mul]
      refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb)) ?_
      refine le_trans (Nat.mul_le_mul_left _ (ih n (by simp only [List.length_cons] at h; omega))) ?_
      rw [pow_succ',Nat.mul_left_comm]

theorem centered_small {r b : ℤ} (h : 2 * (r.natAbs : ℤ) < b) : centered r b = r := by
  unfold centered
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem centered_congr {r s b : ℤ} (h : r ≡ s [ZMOD b]) :
    centered r b = centered s b := by
  unfold centered
  exact congrArg (· - b / 2) (show (r+b/2) % b=(s+b/2) % b from h.add_right _)

theorem centered_low (u : List ℤ) (hu : weight u ≤ 4096 ^ 13) :
    centered (atInt u Bpack) Bpack = u.headD 0 := by
  cases u with
  | nil => exact centered_small (by decide)
  | cons c u =>
    change centered (c+Bpack * atInt u Bpack) Bpack = c
    rw [centered_congr (r := c+Bpack * atInt u Bpack) (s := c) (by
      change (c+Bpack * atInt u Bpack) % Bpack = c % Bpack
      rw [Int.add_mul_emod_self_left])]
    rw [weight] at hu
    apply centered_small
    have : 2 * ((4096:ℤ)^13) < Bpack := by decide
    omega

theorem pack_power_aux (u : List ℤ) (k m : ℕ) (hm : Bpack ^ 13 - 2 = (m : ℤ)) :
    (atInt u Bpack)^k ≡ atInt (reps u k) Bpack [ZMOD Bpack^13-2] := by
  have hb : (Bpack : ZMod m)^13 = 2 := by
    have hz : ((Bpack^13-2 : ℤ) : ZMod m) = 0 := by rw [hm]; simp
    rw [Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at hz
    exact sub_eq_zero.mp hz
  have hcast (v : List ℤ) : (atInt v Bpack : ZMod m) = valAt (Bpack : ZMod m) v := by
    rw [←valAt_int]
    exact valAt_map (Int.castRingHom (ZMod m)) Bpack v
  rw [hm,←ZMod.intCast_eq_intCast_iff, Int.cast_pow,hcast,hcast,reps_val hb]

theorem pack_power (u : List ℤ) (k : ℕ) :
    (atInt u Bpack)^k ≡ atInt (reps u k) Bpack [ZMOD Bpack^13-2] :=
  pack_power_aux u k ((2 ^ 192)^13 - 2) (by decide +kernel)

theorem centered_power (u : List ℤ) (hu : u.length ≤ 13) (hw : weight u ≤ 2048)
    (k : ℕ) (hk : k ≤ 13) :
    centered (centered (atInt u Bpack ^ k) (Bpack^13 - 2)) Bpack = (reps u k).headD 0 := by
  have h1 : weight (reps u k) ≤ 4096 ^ 13 :=
    le_trans (weight_reps hw k) (Nat.pow_le_pow_right (by decide) hk)
  have h2 : (atInt (reps u k) Bpack).natAbs ≤ (4096^13) * (Bpack.natAbs ^ 12) :=
    le_trans (atInt_bound _ (by decide) _ 12 (reps_length hu k)) (Nat.mul_le_mul_right _ h1)
  have h3 : 2 * (((4096^13) * (Bpack.natAbs ^ 12) : ℕ) : ℤ) < Bpack ^ 13 - 2 := by decide
  rw [centered_congr (pack_power u k),centered_small (b:=Bpack^13-2) (r:=atInt (reps u k) Bpack) (by omega)]
  exact centered_low _ h1

theorem fastTrace_eq : fastTrace = directTrace := by
  funext u k
  unfold fastTrace
  split
  · rename_i h
    rw [centered_power u h.2.1 h.2.2 k h.1]
    rfl
  · rfl

theorem validNormFast_eq : validNormFast = validNorm := by
  unfold validNormFast newtonOkFast coeffFast newtonListFast
  rw [fastTrace_eq]
  rfl

theorem raw_sound (u : ℕ × List ℤ) (h : rawCheck u = true) : validNorm u = true :=
  validNormFast_eq ▸ raw_spec u h

end Fermat513.NormCert

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part044.
The proof of interval coverage uses the checked packed trace evaluation. -/
namespace Fermat513.NormCert

theorem run_prime {k p : ℕ} {ds : List ℕ} (ok : compositeRun k ds = true)
    (hp : p.Prime) (h : k ≤ p) : k + ds.length ≤ p := by
  induction ds generalizing k with
  | nil => simpa
  | cons d ds ih =>
    simp only [compositeRun, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    have hn : k ≠ p := by
      intro hkp
      subst k
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero ok.1.2) with he|he <;> omega
    have hv := ih ok.2 (by omega)
    simp only [List.length_cons]
    omega

theorem powers_sound {p q n : ℕ} {us : List (ℕ × List ℤ)} (hp : p.Prime)
    (ok : checkPowers p q us n = true) (f : ℕ) (hb : q*p^f ≤ 97564) :
    rootCheck p (q*p^f) us = true := by
  induction n generalizing q f with
  | zero =>
    have hh := Nat.le_mul_of_pos_right q (Nat.pow_pos (n:=f) hp.pos)
    simp only [checkPowers, decide_eq_true_eq] at ok
    omega
  | succ n ih =>
    have hh := Nat.le_mul_of_pos_right q (Nat.pow_pos (n:=f) hp.pos)
    simp only [checkPowers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with hh'|⟨hr,ht⟩
    · omega
    cases f with
    | zero => simpa using hr
    | succ f =>
      rw [pow_succ', ← mul_assoc] at hb ⊢
      exact ih ht f hb

def Covered (lo hi : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → lo ≤ p → p < hi → ∀ f : ℕ, p^(f+1) ≤ 97564 →
    ∃ us : List (ℕ × List ℤ), us.length ≤ 13 ∧
      (∀ u ∈ us, validNorm u = true) ∧ rootCheck p (p^(f+1)) us = true

theorem rows_sound {a b : ℕ} {rs : List (ℕ × List ℕ × List (ℕ × List ℤ))}
    (ok : rowsRaw a b rs = true) : Covered a b := by
  intro p hp hl hu f hf
  induction rs generalizing a with
  | nil =>
    simp only [rowsRaw, beq_iff_eq] at ok
    omega
  | cons r rs ih =>
    obtain ⟨r,ds,us⟩ := r
    simp only [rowsRaw, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨rfl, hds⟩,hlen⟩,hvs⟩,hpow⟩,htail⟩ := ok
    by_cases he : r = p
    · subst r
      refine ⟨us, hlen, fun u hu => raw_sound u (List.all_eq_true.mp hvs u hu), ?_⟩
      rw [pow_succ'] at hf ⊢
      exact powers_sound hp hpow f hf
    · exact ih htail (run_prime hds hp (by omega))

theorem Covered.join {a b c : ℕ} (u : Covered a b) (v : Covered b c) : Covered a c := by
  intro p hp hl hu
  by_cases h : p < b
  · exact u p hp hl h
  · exact v p hp (by omega) hu

end Fermat513.NormCert

namespace Fermat513.NormCert

private theorem section0 : Covered 2 3673 :=
  ((((rows_sound slice000_ok).join (rows_sound slice001_ok)).join ((rows_sound slice002_ok).join (rows_sound slice003_ok))).join (((rows_sound slice004_ok).join (rows_sound slice005_ok)).join ((rows_sound slice006_ok).join (rows_sound slice007_ok)))).join ((((rows_sound slice008_ok).join (rows_sound slice009_ok)).join ((rows_sound slice010_ok).join (rows_sound slice011_ok))).join (((rows_sound slice012_ok).join (rows_sound slice013_ok)).join ((rows_sound slice014_ok).join (rows_sound slice015_ok))))

private theorem section1 : Covered 3673 8167 :=
  ((((rows_sound slice016_ok).join (rows_sound slice017_ok)).join ((rows_sound slice018_ok).join (rows_sound slice019_ok))).join (((rows_sound slice020_ok).join (rows_sound slice021_ok)).join ((rows_sound slice022_ok).join (rows_sound slice023_ok)))).join ((((rows_sound slice024_ok).join (rows_sound slice025_ok)).join ((rows_sound slice026_ok).join (rows_sound slice027_ok))).join (((rows_sound slice028_ok).join (rows_sound slice029_ok)).join ((rows_sound slice030_ok).join (rows_sound slice031_ok))))

private theorem section2 : Covered 8167 12911 :=
  ((((rows_sound slice032_ok).join (rows_sound slice033_ok)).join ((rows_sound slice034_ok).join (rows_sound slice035_ok))).join (((rows_sound slice036_ok).join (rows_sound slice037_ok)).join ((rows_sound slice038_ok).join (rows_sound slice039_ok)))).join ((((rows_sound slice040_ok).join (rows_sound slice041_ok)).join ((rows_sound slice042_ok).join (rows_sound slice043_ok))).join (((rows_sound slice044_ok).join (rows_sound slice045_ok)).join ((rows_sound slice046_ok).join (rows_sound slice047_ok))))

private theorem section3 : Covered 12911 17881 :=
  ((((rows_sound slice048_ok).join (rows_sound slice049_ok)).join ((rows_sound slice050_ok).join (rows_sound slice051_ok))).join (((rows_sound slice052_ok).join (rows_sound slice053_ok)).join ((rows_sound slice054_ok).join (rows_sound slice055_ok)))).join ((((rows_sound slice056_ok).join (rows_sound slice057_ok)).join ((rows_sound slice058_ok).join (rows_sound slice059_ok))).join (((rows_sound slice060_ok).join (rows_sound slice061_ok)).join ((rows_sound slice062_ok).join (rows_sound slice063_ok))))

private theorem section4 : Covered 17881 22961 :=
  ((((rows_sound slice064_ok).join (rows_sound slice065_ok)).join ((rows_sound slice066_ok).join (rows_sound slice067_ok))).join (((rows_sound slice068_ok).join (rows_sound slice069_ok)).join ((rows_sound slice070_ok).join (rows_sound slice071_ok)))).join ((((rows_sound slice072_ok).join (rows_sound slice073_ok)).join ((rows_sound slice074_ok).join (rows_sound slice075_ok))).join (((rows_sound slice076_ok).join (rows_sound slice077_ok)).join ((rows_sound slice078_ok).join (rows_sound slice079_ok))))

private theorem section5 : Covered 22961 28183 :=
  ((((rows_sound slice080_ok).join (rows_sound slice081_ok)).join ((rows_sound slice082_ok).join (rows_sound slice083_ok))).join (((rows_sound slice084_ok).join (rows_sound slice085_ok)).join ((rows_sound slice086_ok).join (rows_sound slice087_ok)))).join ((((rows_sound slice088_ok).join (rows_sound slice089_ok)).join ((rows_sound slice090_ok).join (rows_sound slice091_ok))).join (((rows_sound slice092_ok).join (rows_sound slice093_ok)).join ((rows_sound slice094_ok).join (rows_sound slice095_ok))))

private theorem section6 : Covered 28183 33487 :=
  ((((rows_sound slice096_ok).join (rows_sound slice097_ok)).join ((rows_sound slice098_ok).join (rows_sound slice099_ok))).join (((rows_sound slice100_ok).join (rows_sound slice101_ok)).join ((rows_sound slice102_ok).join (rows_sound slice103_ok)))).join ((((rows_sound slice104_ok).join (rows_sound slice105_ok)).join ((rows_sound slice106_ok).join (rows_sound slice107_ok))).join (((rows_sound slice108_ok).join (rows_sound slice109_ok)).join ((rows_sound slice110_ok).join (rows_sound slice111_ok))))

private theorem section7 : Covered 33487 38891 :=
  ((((rows_sound slice112_ok).join (rows_sound slice113_ok)).join ((rows_sound slice114_ok).join (rows_sound slice115_ok))).join (((rows_sound slice116_ok).join (rows_sound slice117_ok)).join ((rows_sound slice118_ok).join (rows_sound slice119_ok)))).join ((((rows_sound slice120_ok).join (rows_sound slice121_ok)).join ((rows_sound slice122_ok).join (rows_sound slice123_ok))).join (((rows_sound slice124_ok).join (rows_sound slice125_ok)).join ((rows_sound slice126_ok).join (rows_sound slice127_ok))))

private theorem section8 : Covered 38891 44273 :=
  ((((rows_sound slice128_ok).join (rows_sound slice129_ok)).join ((rows_sound slice130_ok).join (rows_sound slice131_ok))).join (((rows_sound slice132_ok).join (rows_sound slice133_ok)).join ((rows_sound slice134_ok).join (rows_sound slice135_ok)))).join ((((rows_sound slice136_ok).join (rows_sound slice137_ok)).join ((rows_sound slice138_ok).join (rows_sound slice139_ok))).join (((rows_sound slice140_ok).join (rows_sound slice141_ok)).join ((rows_sound slice142_ok).join (rows_sound slice143_ok))))

private theorem section9 : Covered 44273 49871 :=
  ((((rows_sound slice144_ok).join (rows_sound slice145_ok)).join ((rows_sound slice146_ok).join (rows_sound slice147_ok))).join (((rows_sound slice148_ok).join (rows_sound slice149_ok)).join ((rows_sound slice150_ok).join (rows_sound slice151_ok)))).join ((((rows_sound slice152_ok).join (rows_sound slice153_ok)).join ((rows_sound slice154_ok).join (rows_sound slice155_ok))).join (((rows_sound slice156_ok).join (rows_sound slice157_ok)).join ((rows_sound slice158_ok).join (rows_sound slice159_ok))))

private theorem section10 : Covered 49871 55501 :=
  ((((rows_sound slice160_ok).join (rows_sound slice161_ok)).join ((rows_sound slice162_ok).join (rows_sound slice163_ok))).join (((rows_sound slice164_ok).join (rows_sound slice165_ok)).join ((rows_sound slice166_ok).join (rows_sound slice167_ok)))).join ((((rows_sound slice168_ok).join (rows_sound slice169_ok)).join ((rows_sound slice170_ok).join (rows_sound slice171_ok))).join (((rows_sound slice172_ok).join (rows_sound slice173_ok)).join ((rows_sound slice174_ok).join (rows_sound slice175_ok))))

private theorem section11 : Covered 55501 60961 :=
  ((((rows_sound slice176_ok).join (rows_sound slice177_ok)).join ((rows_sound slice178_ok).join (rows_sound slice179_ok))).join (((rows_sound slice180_ok).join (rows_sound slice181_ok)).join ((rows_sound slice182_ok).join (rows_sound slice183_ok)))).join ((((rows_sound slice184_ok).join (rows_sound slice185_ok)).join ((rows_sound slice186_ok).join (rows_sound slice187_ok))).join (((rows_sound slice188_ok).join (rows_sound slice189_ok)).join ((rows_sound slice190_ok).join (rows_sound slice191_ok))))

private theorem section12 : Covered 60961 66797 :=
  ((((rows_sound slice192_ok).join (rows_sound slice193_ok)).join ((rows_sound slice194_ok).join (rows_sound slice195_ok))).join (((rows_sound slice196_ok).join (rows_sound slice197_ok)).join ((rows_sound slice198_ok).join (rows_sound slice199_ok)))).join ((((rows_sound slice200_ok).join (rows_sound slice201_ok)).join ((rows_sound slice202_ok).join (rows_sound slice203_ok))).join (((rows_sound slice204_ok).join (rows_sound slice205_ok)).join ((rows_sound slice206_ok).join (rows_sound slice207_ok))))

private theorem section13 : Covered 66797 72469 :=
  ((((rows_sound slice208_ok).join (rows_sound slice209_ok)).join ((rows_sound slice210_ok).join (rows_sound slice211_ok))).join (((rows_sound slice212_ok).join (rows_sound slice213_ok)).join ((rows_sound slice214_ok).join (rows_sound slice215_ok)))).join ((((rows_sound slice216_ok).join (rows_sound slice217_ok)).join ((rows_sound slice218_ok).join (rows_sound slice219_ok))).join (((rows_sound slice220_ok).join (rows_sound slice221_ok)).join ((rows_sound slice222_ok).join (rows_sound slice223_ok))))

private theorem section14 : Covered 72469 78203 :=
  ((((rows_sound slice224_ok).join (rows_sound slice225_ok)).join ((rows_sound slice226_ok).join (rows_sound slice227_ok))).join (((rows_sound slice228_ok).join (rows_sound slice229_ok)).join ((rows_sound slice230_ok).join (rows_sound slice231_ok)))).join ((((rows_sound slice232_ok).join (rows_sound slice233_ok)).join ((rows_sound slice234_ok).join (rows_sound slice235_ok))).join (((rows_sound slice236_ok).join (rows_sound slice237_ok)).join ((rows_sound slice238_ok).join (rows_sound slice239_ok))))

private theorem section15 : Covered 78203 84047 :=
  ((((rows_sound slice240_ok).join (rows_sound slice241_ok)).join ((rows_sound slice242_ok).join (rows_sound slice243_ok))).join (((rows_sound slice244_ok).join (rows_sound slice245_ok)).join ((rows_sound slice246_ok).join (rows_sound slice247_ok)))).join ((((rows_sound slice248_ok).join (rows_sound slice249_ok)).join ((rows_sound slice250_ok).join (rows_sound slice251_ok))).join (((rows_sound slice252_ok).join (rows_sound slice253_ok)).join ((rows_sound slice254_ok).join (rows_sound slice255_ok))))

private theorem section16 : Covered 84047 89909 :=
  ((((rows_sound slice256_ok).join (rows_sound slice257_ok)).join ((rows_sound slice258_ok).join (rows_sound slice259_ok))).join (((rows_sound slice260_ok).join (rows_sound slice261_ok)).join ((rows_sound slice262_ok).join (rows_sound slice263_ok)))).join ((((rows_sound slice264_ok).join (rows_sound slice265_ok)).join ((rows_sound slice266_ok).join (rows_sound slice267_ok))).join (((rows_sound slice268_ok).join (rows_sound slice269_ok)).join ((rows_sound slice270_ok).join (rows_sound slice271_ok))))

private theorem section17 : Covered 89909 95617 :=
  ((((rows_sound slice272_ok).join (rows_sound slice273_ok)).join ((rows_sound slice274_ok).join (rows_sound slice275_ok))).join (((rows_sound slice276_ok).join (rows_sound slice277_ok)).join ((rows_sound slice278_ok).join (rows_sound slice279_ok)))).join ((((rows_sound slice280_ok).join (rows_sound slice281_ok)).join ((rows_sound slice282_ok).join (rows_sound slice283_ok))).join (((rows_sound slice284_ok).join (rows_sound slice285_ok)).join ((rows_sound slice286_ok).join (rows_sound slice287_ok))))

private theorem section18 : Covered 95617 97565 :=
  ((rows_sound slice288_ok).join ((rows_sound slice289_ok).join (rows_sound slice290_ok))).join ((rows_sound slice291_ok).join ((rows_sound slice292_ok).join (rows_sound slice293_ok)))

theorem full_coverage : Covered 2 97565 :=
  ((((section0).join (section1)).join ((section2).join (section3))).join (((section4).join (section5)).join ((section6).join ((section7).join (section8))))).join ((((section9).join (section10)).join ((section11).join ((section12).join (section13)))).join (((section14).join (section15)).join ((section16).join ((section17).join (section18)))))

end Fermat513.NormCert
