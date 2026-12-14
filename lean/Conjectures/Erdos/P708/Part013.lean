import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Conjectures.Erdos.P708.Part007
import Conjectures.Erdos.P708.Part008
import Conjectures.Erdos.P708.Part009
import Conjectures.Erdos.P708.Part010
import Conjectures.Erdos.P708.Part011
import Conjectures.Erdos.P708.Part012

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- RampEnumeration.lean
section
namespace Erdos708.ElementaryRamp
def endAt : ℕ → List ℕ → ℕ
  | a, [] => a
  | _, p::ps => endAt p ps
theorem noPrime_sound {a b x : ℕ} (ok : noPrime a b = true)
    (ha : a ≤ x) (hb : x < b) (hB : b ≤ limit+1) : ¬x.Prime := by
  intro h
  have hm : x-a ∈ List.range (b-a) := List.mem_range.mpr (by omega)
  have hq := (List.all_eq_true.mp ok) (x-a) hm
  rw [show a+(x-a)=x by omega] at hq
  have hx : fastPrime x = true := (fastPrime_iff (by unfold limit at hB; omega)).mpr h
  simp [hx] at hq
theorem enum_bounds {xs : List ℕ} {a : ℕ} (ok : enumerationPage a xs = true)
    (ha : a ≤ limit) : a ≤ endAt a xs ∧ endAt a xs ≤ limit := by
  induction xs generalizing a with
  | nil => exact ⟨le_rfl,ha⟩
  | cons p ps ih =>
    simp only [enumerationPage,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h1 : a < p := by tauto
    have h2 : p ≤ limit := by tauto
    have hop : enumerationPage p ps = true := by tauto
    obtain ⟨hlo,hhi⟩ := ih hop h2
    exact ⟨h1.le.trans hlo,hhi⟩
theorem enum_exact {xs : List ℕ} {a x : ℕ} (ok : enumerationPage a xs = true)
    (ha : a ≤ limit) : x ∈ xs ↔ a < x ∧ x ≤ endAt a xs ∧ x.Prime := by
  induction xs generalizing a with
  | nil => simp [endAt]; omega
  | cons p ps ih =>
    simp only [enumerationPage,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h1 : a < p := by tauto
    have h2 : p ≤ limit := by tauto
    have h3 : noPrime (a+1) p = true := by tauto
    have h4 : enumerationPage p ps = true := by tauto
    have hp : p.Prime := (fastPrime_iff (by simpa [limit] using h2)).mp (by tauto)
    obtain ⟨hlo,_⟩ := enum_bounds h4 h2
    simp only [endAt,List.mem_cons,ih h4 h2]
    constructor
    · rintro (rfl | ⟨hxp,hxy,hx⟩)
      · exact ⟨h1,hlo,hp⟩
      · exact ⟨h1.trans hxp,hxy,hx⟩
    · rintro ⟨hxa,hxy,hx⟩
      rcases lt_trichotomy x p with hl|he|hg
      · exact False.elim (noPrime_sound h3 (by omega) hl (by omega) hx)
      · exact Or.inl he
      · exact Or.inr ⟨hg,hxy,hx⟩
theorem endAt_append (a : ℕ) (xs ys : List ℕ) :
    endAt a (xs++ys) = endAt (endAt a xs) ys := by
  induction xs generalizing a <;> simp [endAt, *]
theorem enumeration_append (a : ℕ) (xs ys : List ℕ) :
    enumerationPage a (xs++ys) =
      (enumerationPage a xs && enumerationPage (endAt a xs) ys) := by
  induction xs generalizing a <;> simp [enumerationPage,endAt,Bool.and_assoc, *]
theorem numerical_append (s : RawState) (xs ys : List ℕ) :
    numericalPage s (xs++ys) =
      ((numericalPage (numericalPage s xs).1 ys).1,
        (numericalPage s xs).2 && (numericalPage (numericalPage s xs).1 ys).2) := by
  induction xs generalizing s <;> simp [numericalPage,Bool.and_assoc, *]
theorem noPrime_final {x : ℕ} (ha : 249989 < x) (hx : x ≤ limit) :
    ¬x.Prime :=
  noPrime_sound final_gap (by omega) (by unfold limit at hx; omega) (by decide)
end Erdos708.ElementaryRamp
end

-- RampJoin.lean
section
namespace Erdos708.ElementaryRamp
theorem endAt_getLastD (a : ℕ) (ps : List ℕ) :
    endAt a ps = ps.getLastD a := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simpa only [endAt,List.getLastD_cons] using ih p
def Links (last : ℕ) (finish : RawState) : ℕ → RawState → List Batch → Prop
  | a,s,[] => a = last ∧ s = finish
  | a,s,b::bs => b.prev = a ∧ b.start = s ∧ Links last finish b.last b.finish bs
instance (last : ℕ) (finish : RawState) (a : ℕ) (s : RawState) (bs : List Batch) :
    Decidable (Links last finish a s bs) := by
  induction bs generalizing a s <;> unfold Links <;> infer_instance
theorem join {last : ℕ} {finish s : RawState} {a : ℕ} {bs : List Batch}
    (hc : List.Forall Batch.checked bs) (hl : Links last finish a s bs) :
    let ps := bs.flatMap Batch.primes
    numericalPage s ps = (finish,true) ∧ enumerationPage a ps = true ∧
      endAt a ps = last := by
  induction bs generalizing a s with
  | nil =>
    obtain ⟨rfl,rfl⟩ := hl
    exact ⟨rfl,rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨hp,hs,hl'⟩ := hl
    obtain ⟨hB,hbs⟩ := (List.forall_cons _ _ _).mp hc
    obtain ⟨hN,hE,hLast⟩ := hB
    have hEnd : endAt b.prev b.primes = b.last := by
      rw [endAt_getLastD,List.getLastD_eq_getLast?,hLast]
      rfl
    obtain ⟨hN',hE',hL'⟩ := ih hbs hl'
    simp only [List.flatMap_cons]
    rw [← hp,← hs,numerical_append,enumeration_append,endAt_append,hN,hE,hEnd]
    simp [hN',hE',hL']
end Erdos708.ElementaryRamp
end

-- RampFullTrace.lean
section
namespace Erdos708.ElementaryRamp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def batches : List Batch := [batch000, batch001, batch002, batch003, batch004, batch005, batch006, batch007,
  batch008, batch009, batch010, batch011, batch012, batch013, batch014, batch015,
  batch016, batch017, batch018, batch019, batch020, batch021, batch022, batch023,
  batch024, batch025, batch026, batch027, batch028, batch029, batch030, batch031,
  batch032, batch033, batch034, batch035, batch036, batch037, batch038, batch039,
  batch040, batch041, batch042, batch043, batch044, batch045, batch046, batch047,
  batch048, batch049, batch050, batch051, batch052, batch053, batch054, batch055,
  batch056, batch057, batch058, batch059, batch060, batch061, batch062, batch063,
  batch064, batch065, batch066, batch067, batch068, batch069, batch070, batch071,
  batch072, batch073, batch074, batch075, batch076, batch077, batch078, batch079,
  batch080, batch081, batch082, batch083, batch084, batch085, batch086, batch087,
  batch088, batch089, batch090, batch091, batch092, batch093, batch094, batch095,
  batch096, batch097, batch098, batch099, batch100, batch101, batch102, batch103,
  batch104, batch105, batch106, batch107, batch108, batch109, batch110, batch111,
  batch112, batch113, batch114, batch115, batch116, batch117, batch118, batch119,
  batch120, batch121, batch122, batch123, batch124, batch125, batch126, batch127,
  batch128, batch129, batch130, batch131, batch132, batch133, batch134, batch135,
  batch136, batch137, batch138, batch139, batch140, batch141, batch142, batch143,
  batch144, batch145, batch146, batch147, batch148, batch149, batch150, batch151,
  batch152, batch153, batch154, batch155, batch156, batch157, batch158, batch159,
  batch160, batch161, batch162, batch163, batch164, batch165, batch166, batch167,
  batch168, batch169, batch170, batch171, batch172, batch173, batch174, batch175,
  batch176, batch177, batch178, batch179, batch180, batch181, batch182, batch183]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def finish : RawState := ⟨451640749193044, 451640749213074, 422202847932887, 422202847954822, 118524818979253525, 118524818979469050, 702559224613930132, 702559224618488681⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_checked : List.Forall Batch.checked batches := by
  unfold batches
  exact
    And.intro batch000_checked (
      And.intro batch001_checked (
      And.intro batch002_checked (
      And.intro batch003_checked (
      And.intro batch004_checked (
      And.intro batch005_checked (
      And.intro batch006_checked (
      And.intro batch007_checked (
      And.intro batch008_checked (
      And.intro batch009_checked (
      And.intro batch010_checked (
      And.intro batch011_checked (
      And.intro batch012_checked (
      And.intro batch013_checked (
      And.intro batch014_checked (
      And.intro batch015_checked (
      And.intro batch016_checked (
      And.intro batch017_checked (
      And.intro batch018_checked (
      And.intro batch019_checked (
      And.intro batch020_checked (
      And.intro batch021_checked (
      And.intro batch022_checked (
      And.intro batch023_checked (
      And.intro batch024_checked (
      And.intro batch025_checked (
      And.intro batch026_checked (
      And.intro batch027_checked (
      And.intro batch028_checked (
      And.intro batch029_checked (
      And.intro batch030_checked (
      And.intro batch031_checked (
      And.intro batch032_checked (
      And.intro batch033_checked (
      And.intro batch034_checked (
      And.intro batch035_checked (
      And.intro batch036_checked (
      And.intro batch037_checked (
      And.intro batch038_checked (
      And.intro batch039_checked (
      And.intro batch040_checked (
      And.intro batch041_checked (
      And.intro batch042_checked (
      And.intro batch043_checked (
      And.intro batch044_checked (
      And.intro batch045_checked (
      And.intro batch046_checked (
      And.intro batch047_checked (
      And.intro batch048_checked (
      And.intro batch049_checked (
      And.intro batch050_checked (
      And.intro batch051_checked (
      And.intro batch052_checked (
      And.intro batch053_checked (
      And.intro batch054_checked (
      And.intro batch055_checked (
      And.intro batch056_checked (
      And.intro batch057_checked (
      And.intro batch058_checked (
      And.intro batch059_checked (
      And.intro batch060_checked (
      And.intro batch061_checked (
      And.intro batch062_checked (
      And.intro batch063_checked (
      And.intro batch064_checked (
      And.intro batch065_checked (
      And.intro batch066_checked (
      And.intro batch067_checked (
      And.intro batch068_checked (
      And.intro batch069_checked (
      And.intro batch070_checked (
      And.intro batch071_checked (
      And.intro batch072_checked (
      And.intro batch073_checked (
      And.intro batch074_checked (
      And.intro batch075_checked (
      And.intro batch076_checked (
      And.intro batch077_checked (
      And.intro batch078_checked (
      And.intro batch079_checked (
      And.intro batch080_checked (
      And.intro batch081_checked (
      And.intro batch082_checked (
      And.intro batch083_checked (
      And.intro batch084_checked (
      And.intro batch085_checked (
      And.intro batch086_checked (
      And.intro batch087_checked (
      And.intro batch088_checked (
      And.intro batch089_checked (
      And.intro batch090_checked (
      And.intro batch091_checked (
      And.intro batch092_checked (
      And.intro batch093_checked (
      And.intro batch094_checked (
      And.intro batch095_checked (
      And.intro batch096_checked (
      And.intro batch097_checked (
      And.intro batch098_checked (
      And.intro batch099_checked (
      And.intro batch100_checked (
      And.intro batch101_checked (
      And.intro batch102_checked (
      And.intro batch103_checked (
      And.intro batch104_checked (
      And.intro batch105_checked (
      And.intro batch106_checked (
      And.intro batch107_checked (
      And.intro batch108_checked (
      And.intro batch109_checked (
      And.intro batch110_checked (
      And.intro batch111_checked (
      And.intro batch112_checked (
      And.intro batch113_checked (
      And.intro batch114_checked (
      And.intro batch115_checked (
      And.intro batch116_checked (
      And.intro batch117_checked (
      And.intro batch118_checked (
      And.intro batch119_checked (
      And.intro batch120_checked (
      And.intro batch121_checked (
      And.intro batch122_checked (
      And.intro batch123_checked (
      And.intro batch124_checked (
      And.intro batch125_checked (
      And.intro batch126_checked (
      And.intro batch127_checked (
      And.intro batch128_checked (
      And.intro batch129_checked (
      And.intro batch130_checked (
      And.intro batch131_checked (
      And.intro batch132_checked (
      And.intro batch133_checked (
      And.intro batch134_checked (
      And.intro batch135_checked (
      And.intro batch136_checked (
      And.intro batch137_checked (
      And.intro batch138_checked (
      And.intro batch139_checked (
      And.intro batch140_checked (
      And.intro batch141_checked (
      And.intro batch142_checked (
      And.intro batch143_checked (
      And.intro batch144_checked (
      And.intro batch145_checked (
      And.intro batch146_checked (
      And.intro batch147_checked (
      And.intro batch148_checked (
      And.intro batch149_checked (
      And.intro batch150_checked (
      And.intro batch151_checked (
      And.intro batch152_checked (
      And.intro batch153_checked (
      And.intro batch154_checked (
      And.intro batch155_checked (
      And.intro batch156_checked (
      And.intro batch157_checked (
      And.intro batch158_checked (
      And.intro batch159_checked (
      And.intro batch160_checked (
      And.intro batch161_checked (
      And.intro batch162_checked (
      And.intro batch163_checked (
      And.intro batch164_checked (
      And.intro batch165_checked (
      And.intro batch166_checked (
      And.intro batch167_checked (
      And.intro batch168_checked (
      And.intro batch169_checked (
      And.intro batch170_checked (
      And.intro batch171_checked (
      And.intro batch172_checked (
      And.intro batch173_checked (
      And.intro batch174_checked (
      And.intro batch175_checked (
      And.intro batch176_checked (
      And.intro batch177_checked (
      And.intro batch178_checked (
      And.intro batch179_checked (
      And.intro batch180_checked (
      And.intro batch181_checked (
      And.intro batch182_checked (
      batch183_checked)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem linked : Links 249989 finish 1 initial batches := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def allPrimes := batches.flatMap Batch.primes
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tape_state : numericalPage initial allPrimes = (finish,true) :=
  (join all_checked linked).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exact_labels (p : ℕ) : p ∈ allPrimes ↔ p.Prime ∧ p ≤ limit := by
  have hk := (join all_checked linked).2
  have h0 : 1 ≤ limit := by decide
  have he := enum_exact hk.1 h0 (x:=p)
  rw [hk.2] at he
  change p ∈ allPrimes ↔ _ at he
  rw [he]
  constructor
  · rintro ⟨_,hn,hp⟩
    exact ⟨hp,by unfold limit; omega⟩
  · rintro ⟨hp,hn⟩
    have hb : p ≤ 249989 := by
      by_contra! hg
      exact (noPrime_final hg hn) hp
    exact ⟨hp.one_lt,hb,hp⟩
end Erdos708.ElementaryRamp
end

-- StampEnumeration.lean
section
namespace Erdos708.Stamps
open Erdos708.ElementaryRamp Finset
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def extras : List ℕ :=
  ((List.range 501).filter fastPrime).flatMap fun p ↦
    (((List.range 17).map (fun i ↦ p^(i+2))).filter (fun q ↦ decide (q ≤ limit)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extra_size : extras.length = 147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_size : allPrimes.length = 22044 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def candidates := (allPrimes ++ extras).toFinset
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem includes {n : ℕ} (hn : n ≤ limit) (h : IsPrimePow n) : n ∈ candidates := by
  rw [candidates,List.mem_toFinset,List.mem_append]
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
  rcases (show 1 ≤ k from hk).eq_or_lt with h|h
  · subst k
    rw [pow_one] at hn ⊢
    exact Or.inl ((exact_labels p).mpr ⟨hp,hn⟩)
  right
  have h5 : p ≤ 500 := by
    by_contra! h'
    have hsq := (Nat.pow_le_pow_left (show 501 ≤ p by omega) 2).trans
      (Nat.pow_le_pow_right hp.pos (show 2 ≤ k from h))
    exact (by decide : ¬ (501:ℕ)^2 ≤ limit) (hsq.trans hn)
  have h18 : k < 18 := by
    by_contra! he
    exact (not_le_of_gt max_power_endpoint)
      (((Nat.pow_le_pow_left hp.two_le 18).trans (Nat.pow_le_pow_right hp.pos he)).trans hn)
  refine List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
    (fastPrime_iff (by omega)).mpr hp⟩,List.mem_filter.mpr ⟨?_,decide_eq_true hn⟩⟩
  exact List.mem_map.mpr ⟨k-2,List.mem_range.mpr (by omega),by simp [show k-2+2=k by omega]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem raw {s : State} {r : Mark} (h : valid s r = true) :
    r.1.Prime ∧ 0 < r.2 ∧ s.last < value r ∧ value r ≤ limit ∧ covers s (value r-1) = true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  have hb : r.1 ≤ limit := (Nat.le_self_pow h.1.2.1.ne' _).trans h.1.2.2.2
  exact ⟨(fastPrime_iff hb).mp h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,h.2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem run_facts {s t : State} {rs : List Mark} (H : run s rs = (t,true)) :
    s.size + rs.length = t.size ∧ (rs.map value).Nodup ∧
      ∀ n ∈ rs.map value, s.last < n ∧ n ≤ limit ∧ IsPrimePow n := by
  induction rs generalizing s with
  | nil =>
    change (s,true) = (t,true) at H
    simp [(Prod.mk.inj H).1]
  | cons r rs ih =>
    simp only [run,Prod.mk.injEq,Bool.and_eq_true] at H
    obtain ⟨hp,he,hq,hl,_⟩ := raw H.2.1
    obtain ⟨hs,hnd,hm⟩ := ih (s:=step s r) (Prod.ext H.1 H.2.2)
    have hx : ∀ n ∈ rs.map value, value r < n ∧ n ≤ limit ∧ IsPrimePow n := hm
    rw [List.length_cons,List.map_cons]
    refine ⟨?_,List.nodup_cons.mpr ⟨fun h ↦ (lt_irrefl _ (hx _ h).1),hnd⟩,?_⟩
    · change s.size + 1 + rs.length = t.size at hs
      omega
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hh
    · exact ⟨hq,hl,(isPrimePow_nat_iff _).mpr ⟨r.1,r.2,hp,he,rfl⟩⟩
    obtain ⟨hu,hv,hw⟩ := hx n hh
    exact ⟨hq.trans hu,hv,hw⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full {t : State} {rs : List Mark} (H : run initial rs = (t,true)) (ht : t.size = 22191)
    {n : ℕ} (hn : n ≤ limit) (hp : IsPrimePow n) : n ∈ rs.map value := by
  obtain ⟨hs,hnd,hsub⟩ := run_facts H
  have h1 : (rs.map value).toFinset ⊆ candidates := by
    intro n hm
    obtain ⟨_,hl,hp⟩ := hsub n (List.mem_toFinset.mp hm)
    exact includes hl hp
  have h2 : candidates.card ≤ (rs.map value).toFinset.card := by
    apply (List.toFinset_card_le (l:=allPrimes ++ extras)).trans
    rw [List.length_append,prime_size,extra_size,List.toFinset_card_of_nodup hnd,List.length_map]
    change 0 + rs.length = t.size at hs
    omega
  apply List.mem_toFinset.mp
  rw [eq_of_subset_of_card_le h1 h2]
  exact includes hn hp
end Erdos708.Stamps
end

-- RampProduct.lean
section
namespace Erdos708.ElementaryRamp
open List
noncomputable section
private theorem Spos : 0 < (scale:ℝ) := by
  norm_num [scale,Erdos708.Slim.S]
theorem floor_le (a b : ℕ) (hb : 0 < b) : ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)).mpr
  exact_mod_cast Nat.div_mul_le_self a b
theorem ceil_ge (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ ceilD a b := by
  apply (div_le_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)).mpr
  have hmod := Nat.mod_lt (a+b-1) hb
  have h := Nat.mod_add_div (a+b-1) b
  rw [Nat.mul_comm] at h
  change (a:ℝ) ≤ (ceilD a b:ℝ)*b
  exact_mod_cast (by unfold ceilD; omega :
    a ≤ ceilD a b*b)
def vFactor (p : ℕ) : ℝ := ((p-1:ℕ):ℝ)/p
def kFactor (p : ℕ) : ℝ := if 600 < p then (64/1000)/(p:ℝ) else 0
def realV (ps : List ℕ) : ℝ := (ps.map vFactor).prod
def realK (ps : List ℕ) : ℝ := (ps.map kFactor).sum
def VKBound (s : RawState) (v k : ℝ) : Prop :=
  (s.vlo:ℝ)/scale ≤ v ∧ v ≤ (s.vhi:ℝ)/scale ∧
  (s.klo:ℝ)/scale ≤ k ∧ k ≤ (s.khi:ℝ)/scale
private theorem power_keeps (p l h fuel e q : ℕ) (s : RawState) :
    let t := addPowers p l h fuel e q s
    t.vlo=s.vlo ∧ t.vhi=s.vhi ∧ t.klo=s.klo ∧ t.khi=s.khi := by
  induction fuel generalizing e q s with
  | zero => simp [addPowers]
  | succ z ih =>
    by_cases hq : limit < q
    · simp [addPowers, hq]
    · simpa [addPowers, hq] using
        ih (e+1) (q*p) ⟨s.vlo, s.vhi, s.klo, s.khi, s.rlo+l/q, s.rhi+ceilD h q,
          s.dlo+l*(logLo limit-e*h)/(q*scale),
          s.dhi+ceilD (h*(logHi limit-e*l)) (q*scale)⟩
theorem raw_fields (s : RawState) (p : ℕ) :
    let t := (rawStep s p).1
    t.vlo=s.vlo*(p-1)/p ∧ t.vhi=ceilD (s.vhi*(p-1)) p ∧
    t.klo=s.klo+(if 600<p then 64*scale/(1000*p) else 0) ∧
    t.khi=s.khi+(if 600<p then ceilD (64*scale) (1000*p) else 0) := by
  simp only [rawStep]
  apply power_keeps
theorem VKBound.step {s : RawState} {v k : ℝ} (H : VKBound s v k)
    {p : ℕ} (hp : 2 ≤ p) :
    VKBound (rawStep s p).1 (v*vFactor p) (k+kFactor p) := by
  have hp0 : 0 < p := by omega
  have hp1 : 0 < (p:ℝ) := by exact_mod_cast hp0
  have hh := raw_fields s p
  dsimp only at hh
  obtain ⟨hv0,hv1,hk0,hk1⟩ := hh
  have hfv : 0 ≤ vFactor p := by unfold vFactor; positivity
  constructor
  · rw [hv0]
    have h := div_le_div_of_nonneg_right (floor_le (s.vlo*(p-1)) p hp0) Spos.le
    push_cast at h
    have he : (s.vlo:ℝ)*((p-1:ℕ):ℝ)/p/scale = (s.vlo:ℝ)/scale*vFactor p := by unfold vFactor; ring
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right H.1 hfv)
  · constructor
    · rw [hv1]
      have h := div_le_div_of_nonneg_right (ceil_ge (s.vhi*(p-1)) p hp0) Spos.le
      push_cast at h
      have he : (s.vhi:ℝ)*((p-1:ℕ):ℝ)/p/scale = (s.vhi:ℝ)/scale*vFactor p := by unfold vFactor; ring
      rw [he] at h
      exact (mul_le_mul_of_nonneg_right H.2.1 hfv).trans h
    · unfold kFactor
      by_cases h : 600<p
      · rw [ite_eq_left h,hk0,hk1,ite_eq_left h,ite_eq_left h]
        have hl := div_le_div_of_nonneg_right (floor_le (64*scale) (1000*p) (by omega)) Spos.le
        have hu := div_le_div_of_nonneg_right (ceil_ge (64*scale) (1000*p) (by omega)) Spos.le
        push_cast at hl hu ⊢
        have e : (64:ℝ)*scale/(1000*(p:ℝ))/scale = (64/1000)/(p:ℝ) := by
          field_simp [Spos.ne',hp1.ne']
        rw [e] at hl hu
        simp only [add_div]
        constructor <;> linarith only [H.2.2.1,H.2.2.2,hl,hu]
      · rw [ite_eq_right h,hk0,hk1,ite_eq_right h,ite_eq_right h,Nat.add_zero,Nat.add_zero,add_zero]
        exact H.2.2
theorem VKBound.run {s : RawState} {v k : ℝ} (H : VKBound s v k)
    {ps : List ℕ} (hp : ∀ p ∈ ps, 2 ≤ p) :
    VKBound (numericalPage s ps).1 (v*realV ps) (k+realK ps) := by
  induction ps generalizing s v k with
  | nil => simpa [realV,realK,numericalPage] using H
  | cons p ps ih =>
    have hh := ih (H.step (hp p (by simp))) (fun a ha ↦ hp a (by simp [ha]))
    simpa [realV,realK,numericalPage,mul_assoc,add_assoc] using hh
theorem initial_sound (ps : List ℕ) (hp : ∀ p ∈ ps, 2 ≤ p) :
    VKBound (numericalPage initial ps).1 (realV ps) (realK ps) := by
  have h : VKBound initial 1 0 := by norm_num [VKBound,initial,scale,Erdos708.Slim.S]
  simpa using h.run hp
theorem numerical_step_ok {s : RawState} {a b : List ℕ} {p : ℕ}
    (H : (numericalPage s (a++p::b)).2 = true) :
    (rawStep (numericalPage s a).1 p).2 = true := by
  rw [numerical_append] at H
  simp only [numericalPage, Bool.and_eq_true] at H
  exact H.2.1
end
end Erdos708.ElementaryRamp
end

-- RampClockBounds.lean
section
namespace Erdos708.ElementaryRamp
open List
noncomputable section
structure LogEnclosure (L : ℝ → ℝ) : Prop where
  nonneg : ∀ p : ℕ, 1 ≤ p → 0 ≤ L p
  lower : ∀ p : ℕ, 1 ≤ p → p ≤ limit → (logLo p:ℝ) ≤ scale * L p
  upper : ∀ p : ℕ, 1 ≤ p → p ≤ limit → (scale:ℝ)*L p ≤ logHi p
private theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale,Erdos708.Slim.S]
private theorem pos_product {ps : List ℕ} (H : ∀ p ∈ ps, 2 ≤ p) :
    0 < realV ps := by
  induction ps with
  | nil => simp [realV]
  | cons p ps ih =>
    have hp := H p (by simp)
    have hf : 0 < vFactor p := by
      apply div_pos
      · exact_mod_cast (by omega : 0 < p-1)
      · exact_mod_cast (by omega : 0 < p)
    exact mul_pos hf (ih (fun a ha ↦ H a (by simp [ha])))
private theorem nonneg_sum (ps : List ℕ) : 0 ≤ realK ps := by
  induction ps with
  | nil => simp [realK]
  | cons p ps ih =>
    have hf : 0 ≤ kFactor p := by unfold kFactor; split_ifs <;> positivity
    exact add_nonneg hf ih
theorem finite_clock_bounds {L : ℝ → ℝ} (HL : LogEnclosure L) {κ : ℝ}
    (hklo : (5614589688958881:ℝ) ≤ scale*κ)
    (hkhi : scale*κ ≤ (5614595303608086:ℝ))
    {a b : List ℕ} {p : ℕ} (hAll : allPrimes = a ++ p::b)
    (hp6 : 600 < p) :
    L p ≤ κ / realV a ∧ κ / (realV a * vFactor p) ≤ L p + 6/100 := by
  have hp : p ∈ allPrimes := by rw [hAll]; simp
  have hpl := (exact_labels _).mp hp
  have ha : ∀ p ∈ a, 2 ≤ p := by
    intro q hq
    have hq' : q ∈ allPrimes := by rw [hAll]; simp [hq]
    exact ((exact_labels _).mp hq').1.two_le
  have hp2 : 2 ≤ p := hpl.1.two_le
  have h1 : 1 ≤ p := by omega
  let s := (numericalPage initial a).1
  let t := (rawStep s p).1
  have Hs : VKBound s (realV a) (realK a) := initial_sound a ha
  have Ht : VKBound t (realV a*vFactor p) (realK a+kFactor p) := Hs.step hp2
  have Hok : (rawStep s p).2 = true := by
    apply numerical_step_ok
    rw [← hAll,tape_state]
  unfold rawStep at Hok
  simp only [decide_eq_true_eq] at Hok
  obtain ⟨Hl,Hr⟩ := Hok hp6
  have Hr' : (5614595303608086:ℝ)*scale ≤
      ((logLo p:ℝ)+(6:ℝ)*scale/100)*(t.vlo:ℝ) := by
    have hg : (6*scale/100:ℕ)*100 = 6*scale := by decide
    have he : ((6*scale/100:ℕ):ℝ) = (6:ℝ)*scale/100 := by
      have he' : ((6*scale/100:ℕ):ℝ)*100 = (6:ℝ)*scale := by exact_mod_cast hg
      linarith only [he']
    rw [← he, (raw_fields s p).1]
    exact_mod_cast Hr
  have Hl' : (logHi p:ℝ)*(s.vhi:ℝ) ≤ (5614589688958881:ℝ)*scale := by exact_mod_cast Hl
  have v0 := pos_product ha
  have v1 : 0 < realV a * vFactor p :=
    mul_pos v0 (div_pos (by exact_mod_cast (by omega : 0 < p-1))
      (by exact_mod_cast (by omega : 0 < p)))
  have hx0 := HL.nonneg p h1
  have hH : L p ≤ (logHi p:ℝ)/scale :=
    (le_div_iff₀ scale_pos).mpr (by simpa [mul_comm] using HL.upper p h1 hpl.2)
  have hL : (logLo p:ℝ)/scale ≤ L p :=
    (div_le_iff₀ scale_pos).mpr (by simpa [mul_comm] using HL.lower p h1 hpl.2)
  constructor
  · apply (le_div_iff₀ v0).mpr
    have h := mul_le_mul hH Hs.2.1 v0.le
      (div_nonneg (Nat.cast_nonneg _) scale_pos.le)
    have he : (logHi p:ℝ)/scale*((s.vhi:ℝ)/scale) =
        ((logHi p:ℝ)*(s.vhi:ℝ))/(scale:ℝ)^2 := by ring
    rw [he] at h
    refine h.trans ((div_le_div_of_nonneg_right Hl' (sq_nonneg _)).trans ?_)
    have hl : (5614589688958881:ℝ)/scale ≤ κ :=
      (div_le_iff₀ scale_pos).mpr (by simpa [mul_comm] using hklo)
    have he' : 5614589688958881 * (scale:ℝ)/(scale:ℝ)^2 = 5614589688958881/(scale:ℝ) := by
      field_simp [scale_pos.ne']
    rw [he']
    exact hl
  · apply (div_le_iff₀ v1).mpr
    have hTop : κ ≤ (5614595303608086:ℝ)/scale :=
      (le_div_iff₀ scale_pos).mpr (by simpa [mul_comm] using hkhi)
    have H' := div_le_div_of_nonneg_right Hr' (sq_nonneg (scale:ℝ))
    have e₁ : ((5614595303608086:ℝ)*scale)/(scale:ℝ)^2 = (5614595303608086:ℝ)/scale := by
      field_simp [scale_pos.ne']
    have e₂ : (((logLo p:ℝ)+(6:ℝ)*scale/100)*t.vlo)/(scale:ℝ)^2 =
        ((logLo p:ℝ)/scale+6/100)*((t.vlo:ℝ)/scale) := by
      field_simp [scale_pos.ne']
    rw [e₁,e₂] at H'
    exact (hTop.trans H').trans (mul_le_mul (by linarith only [hL]) Ht.1
      (div_nonneg (Nat.cast_nonneg _) scale_pos.le) (by linarith))
theorem K_anchor : (41/1000:ℝ) ≤ realK allPrimes ∧ realK allPrimes ≤ (43/1000:ℝ) := by
  have H := initial_sound allPrimes (fun p hp ↦ ((exact_labels p).mp hp).1.two_le)
  rw [tape_state] at H
  have h1 : (41/1000:ℝ) ≤ (finish.klo:ℝ)/scale := by norm_num [finish,scale,Erdos708.Slim.S]
  have h2 : (finish.khi:ℝ)/scale ≤ (43/1000:ℝ) := by norm_num [finish,scale,Erdos708.Slim.S]
  exact ⟨h1.trans H.2.2.1,H.2.2.2.trans h2⟩
end
end Erdos708.ElementaryRamp
end

-- StampInvariant.lean
section
namespace Erdos708.Stamps
open Erdos708.ElementaryRamp Finset ArithmeticFunction
noncomputable section
def total (n : ℕ) := ∑ d ∈ Icc 1 n, vonMangoldt d / d
def center (γ : ℝ) (n : ℕ) := total n - Real.log n + γ
theorem total_step (n : ℕ) :
    total (n+1) = total n + vonMangoldt (n+1) / (n+1:ℕ) := by
  have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext a
    simp only [mem_insert,mem_Icc]
    omega
  rw [total,total,h,sum_insert (by simp),add_comm]
theorem prime_step (n : ℕ) :
    (n+1).primeCounting = n.primeCounting + if (n+1).Prime then 1 else 0 := by
  change Nat.count Nat.Prime ((n+1)+1) = Nat.count Nat.Prime (n+1) + if (n+1).Prime then 1 else 0
  rw [Nat.count_succ]
theorem still {a b : ℕ} (ha : a ≤ b)
    (h : ∀ n : ℕ, a < n → n ≤ b → ¬IsPrimePow n) :
    total b = total a ∧ b.primeCounting = a.primeCounting := by
  induction b, ha using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ n hn ih =>
    obtain ⟨ht,hp⟩ := ih (fun d h1 h2 ↦ h d h1 (by omega))
    have hh := h (n+1) (by omega) le_rfl
    have hnp : ¬(n+1).Prime := fun hp ↦ hh hp.prime.isPrimePow
    rw [total_step,prime_step,vonMangoldt_apply,ite_eq_right hh,ite_eq_right hnp,zero_div,add_zero,
      Nat.add_zero,ht,hp]
    exact ⟨rfl,rfl⟩
structure Invariant (s : State) : Prop where
  pos : 1 ≤ s.last
  num : s.count = s.last.primeCounting
  lo : (s.low:ℝ) ≤ scale * total s.last
  hi : (scale:ℝ) * total s.last ≤ s.high
theorem initial_ok : Invariant initial := by
  have ht : total 1 = 0 := by simp [total]
  have hp : Nat.primeCounting 1 = 0 := by decide
  constructor <;> norm_num [initial,ht,hp]
theorem Invariant.advance {s : State} {r : Mark} (I : Invariant s)
    (L : LogEnclosure Real.log) (H : valid s r = true)
    (hgap : ∀ n : ℕ, s.last < n → n < value r → ¬IsPrimePow n) :
    Invariant (step s r) := by
  obtain ⟨hp,he,hq,hl,_⟩ := raw H
  have hp' : r.1 ≤ limit := (Nat.le_self_pow he.ne' _).trans hl
  have hq' : 0 < (value r:ℝ) := by exact_mod_cast (show 0 < value r by omega)
  obtain ⟨ht,hn⟩ := still (a:=s.last) (b:=value r-1) (by omega)
    (fun n ha hb ↦ hgap n ha (by omega))
  have hd : value r - 1 + 1 = value r := by omega
  have hm : vonMangoldt (value r) = Real.log r.1 := by
    rw [value,vonMangoldt_apply_pow he.ne',vonMangoldt_apply_prime hp]
  have hc : (value r).Prime ↔ r.2 = 1 := by
    constructor
    · intro h
      exact ((Nat.Prime.pow_eq_iff h).mp (rfl : r.1^r.2 = value r)).2
    · intro h
      simpa only [value,h,pow_one] using hp
  have hx := total_step (value r-1)
  rw [hd,ht,hm] at hx
  have hy := prime_step (value r-1)
  rw [hd,hn,← I.num,if_congr hc rfl rfl] at hy
  refine ⟨show 1 ≤ value r by omega,hy.symm,?_,?_⟩
  · change ((s.low + logLo r.1/value r:ℕ):ℝ) ≤ scale * total (value r)
    rw [Nat.cast_add,hx,mul_add,←mul_div_assoc]
    exact add_le_add I.lo ((floor_le _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (L.lower _ hp.one_le hp') hq'.le))
  · change (scale:ℝ) * total (value r) ≤ ((s.high + ceilD (logHi r.1) (value r):ℕ):ℝ)
    rw [Nat.cast_add,hx,mul_add,←mul_div_assoc]
    exact add_le_add I.hi ((div_le_div_of_nonneg_right (L.upper _ hp.one_le hp') hq'.le).trans
      (ceil_ge _ _ (by omega)))
end
end Erdos708.Stamps
namespace Erdos708.Stamps
open Erdos708.ElementaryRamp Finset ArithmeticFunction
noncomputable section
def Window (γ : ℝ) (n : ℕ) : Prop :=
    |center γ n| ≤ 11/100 ∧
    (n.primeCounting:ℝ) * Real.log n ≤ 13/10*n ∧
    9/10*n ≤ (n.primeCounting:ℝ) * Real.log n
theorem Invariant.pay {s : State} {b n : ℕ} {γ : ℝ} (I : Invariant s)
    (L : LogEnclosure Real.log) (hg : 57/100 ≤ γ ∧ γ ≤ 58/100)
    (H : covers s b = true) (hb : b ≤ limit)
    (hn : 41 ≤ n) (hl : s.last ≤ n) (hu : n ≤ b)
    (hgap : ∀ d : ℕ, s.last < d → d ≤ n → ¬IsPrimePow d) : Window γ n := by
  obtain ⟨ht,hp⟩ := still hl hgap
  have hs : 0 < (scale:ℝ) := by norm_num [scale,Erdos708.Slim.S]
  obtain ⟨hle,ha,hc,hd,he⟩ := (of_decide_eq_true H) (hn.trans hu)
  have hpos := I.pos
  have hx : (logLo s.last:ℝ) ≤ scale*Real.log n := by
    apply (L.lower _ I.pos (by omega)).trans
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast hl)) hs.le
  have hy : (scale:ℝ)*Real.log n ≤ logHi b := by
    apply le_trans _ (L.upper b (by omega) hb)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast hu)) hs.le
  have ha' : 100 * (s.high:ℝ) + 47 * scale ≤ 100 * logLo s.last := by exact_mod_cast ha
  have hc' : 100 * (logHi b:ℝ) ≤ 100*s.low + 68 * scale := by exact_mod_cast hc
  have hd' : 10 * (s.count:ℝ) * logHi b ≤ 13 * s.last * scale := by exact_mod_cast hd
  have he' : 9 * (b:ℝ) * scale ≤ 10 * s.count * logLo s.last := by exact_mod_cast he
  unfold Window center
  rw [ht,hp,←I.num,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ hs
  · linarith only [I.lo,hc',hy,mul_le_mul_of_nonneg_left hg.1 hs.le]
  · linarith only [I.hi,ha',hx,mul_le_mul_of_nonneg_left hg.2 hs.le]
  · linarith only [hd',mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) s.count),
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hs.le]
  · linarith only [he',mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) s.count),
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hs.le]
theorem locate {s t : State} {rs : List Mark} {γ : ℝ}
    (L : LogEnclosure Real.log) (hg : 57/100 ≤ γ ∧ γ ≤ 58/100)
    (I : Invariant s) (H : run s rs = (t,true)) (ht : covers t limit = true)
    (hall : ∀ d : ℕ, s.last < d → d ≤ limit → IsPrimePow d → d ∈ rs.map value)
    {n : ℕ} (hn : 41 ≤ n) (hl : s.last ≤ n) (hu : n ≤ limit) : Window γ n := by
  induction rs generalizing s with
  | nil =>
    change (s,true) = (t,true) at H
    have he := (Prod.mk.inj H).1
    subst s
    exact I.pay L hg ht le_rfl hn hl hu fun d hd hd' hp ↦
      List.not_mem_nil (hall d hd (hd'.trans hu) hp)
  | cons r rs ih =>
    simp only [run,Prod.mk.injEq,Bool.and_eq_true] at H
    obtain ⟨_,_,hq,hb,hc⟩ := raw H.2.1
    have hr : run (step s r) rs = (t,true) := Prod.ext H.1 H.2.2
    have hm := (run_facts hr).2.2
    have hgap : ∀ d : ℕ, s.last < d → d < value r → ¬IsPrimePow d := by
      intro d hd hd' hp
      rcases List.mem_cons.mp (hall d hd (hd'.le.trans hb) hp) with he|he
      · exact hd'.ne he
      · exact (not_lt.mpr hd'.le) (hm d he).1
    rcases lt_or_ge n (value r) with hf|hf
    · exact I.pay L hg hc (by omega) hn hl (by omega) fun d hd hd' ↦ hgap d hd (hd'.trans_lt hf)
    refine ih (I.advance L H.2.1 hgap) hr ?_ hf
    intro d hd hd' hp
    change value r < d at hd
    exact (List.mem_cons.mp (hall d (hq.trans hd) hd' hp)).resolve_left hd.ne'
end
end Erdos708.Stamps
end

-- EPCounts.lean
section
namespace Erdos708.Elementary
open Finset Erdos708.Double.Problem Erdos708.ProductClock Erdos708.ProductClock.Recip
open scoped Classical
noncomputable section
variable {p n N : ℕ} {x y : ℝ} {L : ℝ → ℝ} {E : ℕ → ℝ}
structure Counts (L : ℝ → ℝ) (E : ℕ → ℝ) : Prop where
  upper : ∀ n : ℕ, 5 ≤ n → pc n * L n ≤ 13/10*n
  lower : ∀ n : ℕ, 27 ≤ n → 9/10*n ≤ pc n * L n
  bound : ∀ n : ℕ, 41 ≤ n → |E n| ≤ 11/100
  jumps : ∀ n : ℕ, 41 ≤ n →
    (if (n+1).Prime then L (n+1:ℕ)/(n+1:ℕ) else 0) ≤
      L (n+1:ℕ) - L n + E (n+1) - E n
theorem weights {Λ : ℕ → ℝ} {γ : ℝ}
    (nonneg : ∀ n, 0 ≤ Λ n) (prime : ∀ n : ℕ, n.Prime → Λ n = L n)
    (he : ∀ n : ℕ, 41 ≤ n → E n = (∑ d ∈ Icc 1 n, Λ d / d) - L n + γ)
    (n : ℕ) (hn : 41 ≤ n) :
    (if (n+1).Prime then L (n+1:ℕ)/(n+1:ℕ) else 0) ≤
      L (n+1:ℕ) - L n + E (n+1) - E n := by
  have eq : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext k
    simp only [mem_insert,mem_Icc]
    omega
  rw [he _ (by omega),he _ hn,eq,sum_insert (by simp)]
  split
  · rename_i hp
    rw [prime _ hp]
    linarith
  · linarith [div_nonneg (nonneg (n+1)) (Nat.cast_nonneg (α:=ℝ) (n+1))]
namespace Counts
variable (H : Counts L E) (D : LogRules L)
include H D
theorem local_step (hn : 41 ≤ n) :
    hs (n+1) - hs n ≤ L (L (n+1:ℕ)) - L (L n) +
      (E (n+1)-11/100) / L (n+1:ℕ) - (E n-11/100) / L n := by
  have hn0 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hx := D.pos _ hn0
  have hle := D.mono (show 0 < (n:ℝ) by linarith) (show (n:ℝ) ≤ (n+1:ℕ) by simp)
  have hy := hx.trans_le hle
  have hh : hs (n+1) - hs n ≤ (L (n+1:ℕ) - L n + E (n+1) - E n)/L (n+1:ℕ) := by
    rw [le_div_iff₀ hy]
    apply le_trans _ (H.jumps n hn)
    unfold hs harmonic
    rw [below_step]
    split
    · rw [sum_insert (fresh n),add_sub_cancel_right]
      exact le_of_eq (by ring)
    · simp
  have hm := div_le_div_of_nonneg_left
    (sub_nonneg.mpr (abs_le.mp (H.bound n hn)).2) hx hle
  have hmain := (contrast D hx hy).1
  rw [sub_div,add_div] at hh
  rw [sub_div,sub_div] at hm
  rw [sub_div (E _),sub_div (E _)]
  linarith only [hh,hm,hmain]
theorem telescope (hp : 41 ≤ p) (hle : p ≤ n) :
    harmonic n - harmonic p ≤ L (L n) - L (L p) +
      (E n-11/100) / L n - (E p-11/100) / L p := by
  induction n, hle using Nat.le_induction with
  | base => linarith
  | succ n hn ih =>
    have h := H.local_step D (n := n) (by omega)
    unfold hs at h
    linarith only [h,ih]
theorem reciprocal (hp : 41 ≤ p) (hle : (p:ℝ) ≤ y) :
    harmonic y - harmonic p ≤ L (L y / L p) + (11/100-E p)/L p := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hn := (Nat.le_floor_iff (show 0 ≤ y by linarith)).mpr hle
  have hg : (p:ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hn
  have hz := D.pos (⌊y⌋₊:ℝ) (by linarith)
  have hm := D.mono hz (D.mono (by linarith) (Nat.floor_le (by linarith)))
  have hh : (E ⌊y⌋₊-11/100) / L ⌊y⌋₊ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (abs_le.mp (H.bound _ (by omega))).2) hz.le
  have ht := H.telescope D hp hn
  rw [D.div (D.pos y (by linarith)) (D.pos p hp1),sub_div]
  rw [sub_div (E p)] at ht
  unfold harmonic
  rw [below_floor y]
  unfold harmonic at ht
  linarith only [hh,hm,ht]
end Counts
end
end Erdos708.Elementary
end

-- FloorCancel.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
namespace Cancel
open Real
theorem no_up {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hc : 0 ≤ C)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → f y - f x ≤ C*(y-x)^2) : f b ≤ f a := by
  have hh (n : ℕ) : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      (n+1:ℝ)*(f y - f x) ≤ C*(y-x)^2 := by
    induction n with
    | zero =>
      intro x y hx hxy hy
      simpa using h x y hx hxy hy
    | succ n ih =>
      intro x y hx hxy hy
      rw [Nat.cast_succ]
      rcases le_total (f y) (f x) with hle|hle
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)).trans
          (mul_nonneg hc (sq_nonneg _))
      have ha := ih x ((x+y)/2) hx (by linarith) (by linarith)
      have hb := ih ((x+y)/2) y (by linarith) (by linarith) hy
      linarith only [ha,hb,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr hle)]
  by_contra! hn
  obtain ⟨n,hg⟩ := exists_nat_gt (C*(b-a)^2/(f b-f a))
  have he := (div_lt_iff₀ (sub_pos.mpr hn)).mp hg
  linarith only [he,hh n a b le_rfl hab le_rfl, hn]
def curve (s d y : ℝ) := Real.log y-2*s*y+d*y^2
theorem sec_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s d : ℝ) :
    (b-a)*(1/b-2*s+2*d*b) - d*(b-a)^2 ≤ curve s d b-curve s d a ∧
    curve s d b-curve s d a ≤ (b-a)*(1/a-2*s+2*d*a) + d*(b-a)^2 := by
  have hb := ha.trans_le hab
  have ht := real_log_laws.tangent ha hb
  have ht' := real_log_laws.tangent hb ha
  have hl : (b-a)*(1/b) ≤ Real.log b-Real.log a := by
    rw [mul_one_div]
    apply (div_le_iff₀ hb).mpr
    linarith
  have hu : Real.log b-Real.log a ≤ (b-a)*(1/a) := by
    rw [mul_one_div]
    apply (le_div_iff₀ ha).mpr
    linarith
  unfold curve
  constructor <;> linarith only [hl,hu]
theorem curve_compare {a b s d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ y, a ≤ y → y ≤ b → 1/y-2*s+2*d*y ≤ 0) :
    curve s d b ≤ curve s d a := by
  apply no_up hab (abs_nonneg d)
  intro x y hx hxy hy
  apply (sec_bounds (ha.trans_le hx) hxy s d).2.trans
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (h x hx (hxy.trans hy)),
    mul_le_mul_of_nonneg_right (le_abs_self d) (sq_nonneg (y-x))]
theorem curve_reverse {a b s d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ y, a ≤ y → y ≤ b → 0 ≤ 1/y-2*s+2*d*y) :
    curve s d a ≤ curve s d b := by
  apply neg_le_neg_iff.mp
  apply no_up (f := fun y => -curve s d y) hab (abs_nonneg d)
  intro x y hx hxy hy
  linarith only [(sec_bounds (ha.trans_le hx) hxy s d).1,
    mul_nonneg (sub_nonneg.mpr hxy) (h y (hx.trans hxy) hy),
    mul_le_mul_of_nonneg_right (le_abs_self d) (sq_nonneg (y-x))]
def S (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) := (∑ k ∈ Icc 1 n, a k/k)+γ
def W (a : ℕ → ℝ) (n : ℕ) := ∑ k ∈ Icc 1 n, a k/k*Real.log k
def A (a : ℕ → ℝ) (n : ℕ) := ∑ k ∈ Icc 1 n, a k/((k:ℝ)*Real.log k)
def G (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) :=
  A a n-Real.log (Real.log n)-E a n (Real.log n) γ/Real.log n
def H (a : ℕ → ℝ) (γ c : ℝ) (n : ℕ) (x : ℝ) :=
  A a n + curve (S a γ n) (W a n+c) (1/x) + 3/2
theorem F_eq (a : ℕ → ℝ) (γ : ℝ) (X : ℝ) :
    F a (fun n => Real.log n) X (Real.log X) γ =
      Real.log X*S a γ ⌊X⌋₊ - W a ⌊X⌋₊ - (Real.log X)^2/2 := by
  unfold F S W rows
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  ring
theorem H_eq (a : ℕ → ℝ) (γ c : ℝ) (n : ℕ) (h : Real.log n ≠ 0) :
    H a γ c n (Real.log n) = G a γ n -
      (F a (fun j => Real.log j) n (Real.log n) γ-c)/(Real.log n)^2 := by
  rw [F_eq]
  unfold H G E rows curve
  rw [Nat.floor_natCast,one_div,Real.log_inv]
  unfold S
  field_simp
  ring
theorem step_eq (a : ℕ → ℝ) (γ c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    H a γ c n (Real.log (n+1)) = H a γ c (n+1) (Real.log (n+1)) := by
  have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos (show (1:ℝ)<n+1 by linarith)
  unfold H A curve S W
  simp only [he, sum_insert (show n+1 ∉ Icc 1 n by simp), Nat.cast_succ]
  field_simp
  ring
theorem slope_eq (a : ℕ → ℝ) (γ c : ℝ) {y : ℝ} (hy : 0 < y)
    {n : ℕ} (hfloor : ⌊Real.exp (1/y)⌋₊ = n) :
    1/y-2*S a γ n + 2*(W a n+c)*y =
      -2*y*(F a (fun j => Real.log j) (Real.exp (1/y)) (Real.log (Real.exp (1/y))) γ-c) := by
  rw [F_eq, hfloor, Real.log_exp]
  field_simp
  ring
theorem slope_slab (a : ℕ → ℝ) (γ c : ℝ) {n : ℕ} (hn : 1 < n)
    {y : ℝ} (h₁ : 1/Real.log (n+1) ≤ y) (h₂ : y ≤ 1/Real.log n) :
    (n:ℝ) ≤ Real.exp (1/y) ∧
    1/y-2*S a γ n + 2*(W a n+c)*y =
      -2*y*(F a (fun j => Real.log j) (Real.exp (1/y)) (Real.log (Real.exp (1/y))) γ-c) := by
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  have h0 : (0:ℝ)<n := by linarith
  have hp : 0 < (1:ℝ)/Real.log (n+1) := one_div_pos.mpr (Real.log_pos (by linarith))
  have hy := hp.trans_le h₁
  have hl : Real.log n ≤ 1/y := by
    simpa using one_div_le_one_div_of_le hy h₂
  have hu : 1/y ≤ Real.log (n+1) := by
    simpa using one_div_le_one_div_of_le hp h₁
  have hl' : (n:ℝ) ≤ Real.exp (1/y) := (Real.log_le_iff_le_exp h0).mp hl
  refine ⟨hl',?_⟩
  rcases hu.eq_or_lt with he|he
  · rw [he,Real.exp_log (by linarith : (0:ℝ)<n+1),F_eq,← Nat.cast_succ,Nat.floor_natCast]
    have hd : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    unfold S W
    simp only [hd,sum_insert (show n+1 ∉ Icc 1 n by simp),Nat.cast_succ]
    rw [← he]
    field_simp
    ring
  have hu' : Real.exp (1/y) < n+1 := (Real.lt_log_iff_exp_lt (by linarith : (0:ℝ)<n+1)).mp he
  exact slope_eq a γ c hy ((Nat.floor_eq_iff (Real.exp_pos _).le).mpr ⟨hl',hu'⟩)
def Within (a : ℕ → ℝ) (γ L R : ℝ) : Prop :=
  ∀ X : ℝ, 250000 ≤ X →
    L ≤ F a (fun j => Real.log j) X (Real.log X) γ ∧
    F a (fun j => Real.log j) X (Real.log X) γ ≤ R
theorem step {a : ℕ → ℝ} {γ L R : ℝ} (hw : Within a γ L R)
    {n : ℕ} (hn : 250000 ≤ n) :
    H a γ L n (Real.log n) ≤ H a γ L (n+1) (Real.log (n+1)) ∧
    H a γ R (n+1) (Real.log (n+1)) ≤ H a γ R n (Real.log n) := by
  have hn' : (250000:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 < n := by omega
  have h2 : (1:ℝ)<n := by linarith
  have hp : 0 < (1:ℝ)/Real.log (n+1) := one_div_pos.mpr (Real.log_pos (by linarith))
  have hle : 1/Real.log (n+1) ≤ 1/Real.log n :=
    one_div_le_one_div_of_le (Real.log_pos h2) (Real.log_le_log (by linarith) (by linarith))
  rw [← step_eq a γ L (by omega : 1 ≤ n),← step_eq a γ R (by omega : 1 ≤ n)]
  unfold H
  constructor
  · refine add_le_add (add_le_add le_rfl ?_) le_rfl
    apply curve_compare hp hle
    intro y hy hz
    obtain ⟨hl,hc⟩ := slope_slab a γ L h1 hy hz
    rw [hc]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr (hw _ (hn'.trans hl)).1)
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  apply curve_reverse hp hle
  intro y hy hz
  obtain ⟨hl,hc⟩ := slope_slab a γ R h1 hy hz
  rw [hc]
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (hw _ (hn'.trans hl)).2)
theorem propagate {a : ℕ → ℝ} {γ L R : ℝ} (hw : Within a γ L R)
    {n m : ℕ} (hn : 250000 ≤ n) (hm : n ≤ m) :
    H a γ L n (Real.log n) ≤ H a γ L m (Real.log m) ∧
    H a γ R m (Real.log m) ≤ H a γ R n (Real.log n) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ m hm ih =>
    obtain ⟨h₁,h₂⟩ := step hw (hn.trans hm)
    rw [Nat.cast_succ]
    exact ⟨ih.1.trans h₁,h₂.trans ih.2⟩
def Identified (a : ℕ → ℝ) (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |A a n-Real.log (Real.log n)-γ| ≤ ε
theorem log_large (d : ℝ) (M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧ d ≤ Real.log m := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp d)
  refine ⟨max M m, le_max_left _ _,?_⟩
  have h : Real.exp d ≤ ↑(max M m) := hm.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  exact (Real.le_log_iff_exp_le ((Real.exp_pos d).trans_le h)).mpr h
theorem near {a : ℕ → ℝ} {γ ε : ℝ} (h : Identified a γ)
    (he : ∀ m : ℕ, 250000 ≤ m → |E a m (Real.log m) γ| ≤ 0.11)
    (hε : 0 < ε) {n : ℕ} (hn : 250000 ≤ n) :
    ∃ m : ℕ, n ≤ m ∧ |G a γ m-γ| ≤ ε := by
  obtain ⟨N,hN⟩ := h (ε/2) (by linarith)
  obtain ⟨m,hm,hlog⟩ := log_large (1/ε) (max N n)
  have hmn := (le_max_right N n).trans hm
  have hpos := (one_div_pos.mpr hε).trans_le hlog
  have hl : 1 ≤ ε*Real.log m := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hlog
  have hh : |E a m (Real.log m) γ / Real.log m| ≤ ε/2 := by
    rw [abs_div, abs_of_pos hpos]
    apply (div_le_iff₀ hpos).mpr
    exact (he m (hn.trans hmn)).trans (by linarith)
  obtain ⟨hp,hq⟩ := abs_le.mp hh
  obtain ⟨ha,hb⟩ := abs_le.mp (hN m ((le_max_left N n).trans hm))
  refine ⟨m,hmn,abs_le.mpr ?_⟩
  unfold G
  constructor <;> linarith
theorem endpoints {a : ℕ → ℝ} {γ L R : ℝ} (hw : Within a γ L R)
    (h : Identified a γ) (he : ∀ m : ℕ, 250000 ≤ m → |E a m (Real.log m) γ| ≤ 0.11)
    {n : ℕ} (hn : 250000 ≤ n) :
    H a γ L n (Real.log n) ≤ γ ∧ γ ≤ H a γ R n (Real.log n) := by
  have hs (ε : ℝ) (hε : 0 < ε) :
      H a γ L n (Real.log n) ≤ γ+ε ∧ γ-ε ≤ H a γ R n (Real.log n) := by
    obtain ⟨m,hm,hh⟩ := near h he hε hn
    have hm' : (250000:ℝ) ≤ m := by exact_mod_cast hn.trans hm
    have hlog := Real.log_pos (show (1:ℝ)<m by linarith)
    obtain ⟨h₁,h₂⟩ := propagate hw hn hm
    obtain ⟨h₃,h₄⟩ := hw m hm'
    obtain ⟨h₅,h₆⟩ := abs_le.mp hh
    rw [H_eq _ _ _ _ hlog.ne'] at h₁ h₂
    have ht := div_nonneg (sub_nonneg.mpr h₃) (sq_nonneg (Real.log m))
    have ht' := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₄) (sq_nonneg (Real.log m))
    constructor <;> linarith
  constructor
  · by_contra! hu
    linarith [(hs ((H a γ L n (Real.log n)-γ)/2) (by linarith)).1]
  by_contra! hu
  linarith [(hs ((γ-H a γ R n (Real.log n))/2) (by linarith)).2]
theorem cancellation {a : ℕ → ℝ} {γ L R : ℝ} (hw : Within a γ L R)
    (h : Identified a γ) (he : ∀ m : ℕ, 250000 ≤ m → |E a m (Real.log m) γ| ≤ 0.11)
    {n : ℕ} (hn : 250000 ≤ n) :
    |Real.log n * (A a n - Real.log (Real.log n)-γ) - E a n (Real.log n) γ| ≤
      (R-L)/Real.log n := by
  obtain ⟨h₁,h₂⟩ := endpoints hw h he hn
  have hn' : (250000:ℝ) ≤ n := by exact_mod_cast hn
  have hp := Real.log_pos (show (1:ℝ)<n by linarith)
  rw [H_eq _ _ _ _ hp.ne'] at h₁ h₂
  obtain ⟨hl,hu⟩ := hw n hn'
  unfold G at h₁ h₂
  field_simp at h₁ h₂
  apply abs_le.mpr
  constructor
  · rw [← neg_div]
    apply (div_le_iff₀ hp).mpr
    linarith only [h₂,hl]
  apply (le_div_iff₀ hp).mpr
  linarith only [h₁,hu]
end Cancel
end
end Erdos708.FloorKernels
end

-- FloorIdentify.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
namespace Cancel
theorem identified_error {a : ℕ → ℝ} {γ : ℝ}
    (C : FloorCertificate Real.log γ) (H : Elementary a Real.log)
    (h : Identified a γ) {n : ℕ} (hn : 250000 ≤ n) :
    |Real.log n * ((∑ k ∈ Icc 1 n, a k/((k:ℝ)*Real.log k)) - Real.log (Real.log n) - γ)
      - E a n (Real.log n) γ| ≤ 0.061/Real.log n := by
  let η := tail Real.log 250000
  have hw : Within a γ (η+0.231) (η+0.292) := by
    intro X hx
    obtain ⟨hl,hu⟩ := (elementary_signed_bounds C H hx).2.1
    unfold η
    constructor <;> linarith
  have he (m : ℕ) (hm : 250000 ≤ m) : |E a m (Real.log m) γ| ≤ 0.11 :=
    C.first_bound H (by exact_mod_cast hm)
  have H' := cancellation hw h he hn
  rw [show η+0.292-(η+0.231) = 0.061 by ring] at H'
  exact H'
end Cancel
end
end Erdos708.FloorKernels
end

-- ClockRightLimit.lean
section
namespace Erdos708.ProductClock
open Set
noncomputable section
def RL (F : ℝ → ℝ) (x L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ioo x (x+δ), |F y - L| ≤ ε
def rate (F : ℝ → ℝ) (x y : ℝ) := (F y-F x)/(y-x)
def Jet (F : ℝ → ℝ) (x d : ℝ) := RL (rate F x) x d
namespace RL
variable {F G : ℝ → ℝ} {x u v : ℝ}
theorem congr (P : RL F x u) (he : ∀ y, x < y → G y = F y) : RL G x u := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := P ε hε
  exact ⟨δ,hδ,fun y hy ↦ by rw [he y hy.1]; exact h y hy⟩
theorem constant (x u : ℝ) : RL (fun _ ↦ u) x u := by
  intro ε hε
  exact ⟨1,by norm_num,fun _ _ ↦ by simp [hε.le]⟩
theorem identity (x : ℝ) : RL (fun y ↦ y) x x := by
  intro ε hε
  refine ⟨ε,hε,fun y hy ↦ ?_⟩
  rw [abs_of_pos (sub_pos.mpr hy.1)]
  linarith only [hy.2]
theorem nearby (P : RL F x u) (Q : RL G x v) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ioo x (x+δ), |F y-u| ≤ ε ∧ |G y-v| ≤ ε := by
  obtain ⟨r,hr,hF⟩ := P ε he
  obtain ⟨s,hs,hG⟩ := Q ε he
  refine ⟨min r s,lt_min hr hs,fun y hy ↦ ?_⟩
  exact ⟨hF y ⟨hy.1,hy.2.trans_le (by linarith only [min_le_left r s])⟩,
    hG y ⟨hy.1,hy.2.trans_le (by linarith only [min_le_right r s])⟩⟩
theorem add (P : RL F x u) (Q : RL G x v) : RL (fun y ↦ F y+G y) x (u+v) := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := P.nearby Q (show 0 < ε/2 by positivity)
  refine ⟨δ,hδ,fun y hy ↦ ?_⟩
  obtain ⟨h1,h2⟩ := h y hy
  rw [show F y+G y-(u+v)=(F y-u)+(G y-v) by ring]
  exact (abs_add_le _ _).trans (by linarith only [h1,h2])
theorem neg (P : RL F x u) : RL (fun y ↦ -F y) x (-u) := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := P ε hε
  refine ⟨δ,hδ,fun y hy ↦ ?_⟩
  rw [show -F y - -u = -(F y-u) by ring,abs_neg]
  exact h y hy
theorem mul (P : RL F x u) (Q : RL G x v) : RL (fun y ↦ F y*G y) x (u*v) := by
  intro ε hε
  let A := 1+|u|+|v|
  have hp : 0 < A := by unfold A; positivity
  let d := min 1 (ε/A)
  have hd : 0 < d := lt_min (by norm_num) (div_pos hε hp)
  obtain ⟨δ,hδ,h⟩ := P.nearby Q hd
  refine ⟨δ,hδ,fun y hy ↦ ?_⟩
  obtain ⟨h1,h2⟩ := h y hy
  have hg : |G y| ≤ 1+|v| := by
    have hh := abs_add_le (G y-v) v
    rw [sub_add_cancel] at hh
    exact hh.trans (add_le_add_left (h2.trans (min_le_left _ _)) _)
  rw [show F y*G y-u*v=(F y-u)*G y+u*(G y-v) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h3 : d*A ≤ ε := (le_div_iff₀ hp).mp (min_le_right _ _)
  unfold A at h3
  linarith only [mul_le_mul h1 hg (abs_nonneg _) hd.le,
    mul_le_mul_of_nonneg_left h2 (abs_nonneg u),h3]
theorem reciprocal (h : 0 < x) : RL (fun y ↦ 1/y) x (1/x) := by
  intro ε hε
  refine ⟨ε*x^2,by positivity,fun y hy ↦ ?_⟩
  have hy' := h.trans hy.1
  rw [abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le h hy.1.le)),neg_sub]
  have hp : 0 < x*y := by positivity
  rw [show 1/x-1/y=(y-x)/(x*y) by field_simp]
  apply (div_le_iff₀ hp).mpr
  linarith only [hy.2,mul_le_mul_of_nonneg_left hy.1.le (mul_pos hε h).le]
theorem comp (P : RL F u v) (Q : RL G x u) (h : ∀ y, x < y → u < G y) :
    RL (fun y ↦ F (G y)) x v := by
  intro ε hε
  obtain ⟨δ,hδ,hF⟩ := P ε hε
  obtain ⟨r,hr,hG⟩ := Q (δ/2) (by positivity)
  refine ⟨r,hr,fun y hy ↦ hF (G y) ⟨h y hy.1,?_⟩⟩
  linarith only [(abs_le.mp (hG y hy)).2,hδ]
end RL
end
end Erdos708.ProductClock
end

-- ClockJet.lean
section
namespace Erdos708.ProductClock
open Set
noncomputable section
namespace Jet
variable {F G : ℝ → ℝ} {x d e : ℝ}
theorem congr (P : Jet F x d) (he : ∀ y, x ≤ y → G y = F y) : Jet G x d := by
  apply RL.congr P
  intro y hy
  rw [rate,rate,he y hy.le,he x le_rfl]
theorem local_eq (P : Jet F x d) {r : ℝ} (hr : x < r)
    (he : ∀ y ∈ Ico x r, G y = F y) : Jet G x d := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := P ε hε
  refine ⟨min δ (r-x),lt_min hδ (sub_pos.mpr hr),fun y hy ↦ ?_⟩
  have hy1 : y < r := by linarith only [hy.2,min_le_right δ (r-x)]
  rw [rate, he y ⟨hy.1.le,hy1⟩,he x ⟨le_rfl,hr⟩]
  exact h y ⟨hy.1,by linarith only [hy.2,min_le_left δ (r-x)]⟩
theorem constant (x k : ℝ) : Jet (fun _ ↦ k) x 0 := by
  apply RL.congr (RL.constant x 0)
  intro y _
  simp [rate]
theorem identity (x : ℝ) : Jet (fun y ↦ y) x 1 := by
  apply RL.congr (RL.constant x 1)
  intro y h
  exact div_self (sub_pos.mpr h).ne'
theorem add (P : Jet F x d) (Q : Jet G x e) : Jet (fun y ↦ F y+G y) x (d+e) := by
  apply RL.congr (RL.add P Q)
  intro y _
  unfold rate
  ring
theorem sub (P : Jet F x d) (Q : Jet G x e) : Jet (fun y ↦ F y-G y) x (d-e) := by
  rw [sub_eq_add_neg d e]
  apply RL.congr (RL.add P (RL.neg Q))
  intro y _
  unfold rate
  ring
theorem lim (P : Jet F x d) : RL F x (F x) := by
  have h1 := RL.add (RL.identity x) (RL.constant x (-x))
  rw [add_neg_cancel] at h1
  have h2 := RL.add (RL.mul P h1) (RL.constant x (F x))
  rw [mul_zero,zero_add] at h2
  apply h2.congr
  intro y hy
  unfold rate
  rw [←sub_eq_add_neg,div_mul_cancel₀ _ (sub_pos.mpr hy).ne',sub_add_cancel]
theorem mul (P : Jet F x d) (Q : Jet G x e) :
    Jet (fun y ↦ F y*G y) x (d*G x+F x*e) := by
  apply RL.congr (RL.add (RL.mul P Q.lim) (RL.mul (RL.constant _ (F x)) Q))
  intro y _
  unfold rate
  ring
theorem reciprocal (hx : 0 < x) : Jet (fun y ↦ 1/y) x (-1/x^2) := by
  have h := RL.neg (RL.mul (RL.reciprocal hx) (RL.constant x (1/x)))
  rw [show -(1/x*(1/x))= -1/x^2 by ring] at h
  apply h.congr
  intro y hy
  have hy' := hx.trans hy
  unfold rate
  have hd := sub_pos.mpr hy
  field_simp
  ring
theorem comp (P : Jet F (G x) d) (Q : Jet G x e) (h : ∀ y, x < y → G x < G y) :
    Jet (fun y ↦ F (G y)) x (d*e) := by
  apply RL.congr (RL.mul (RL.comp P Q.lim h) Q)
  intro y hy
  unfold rate
  have hd := sub_pos.mpr (h y hy)
  rw [←mul_div_assoc,div_mul_cancel₀ _ hd.ne']
theorem decreases (P : Jet F x d) (hd : d < 0) {b : ℝ} (hb : x < b) :
    ∃ y ∈ Ioc x b, F y ≤ F x := by
  obtain ⟨δ,hδ,h⟩ := P _ (neg_pos.mpr hd)
  obtain ⟨y,hy,hu⟩ := exists_between (lt_min hb (lt_add_of_pos_right x hδ))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hu
  have h3 := (abs_le.mp (h y ⟨hy,h2⟩)).2
  have h4 : rate F x y ≤ 0 := by linarith only [h3]
  unfold rate at h4
  refine ⟨y,⟨hy,h1.le⟩,?_⟩
  linarith only [(div_le_iff₀ (sub_pos.mpr hy)).mp h4]
end Jet
end
end Erdos708.ProductClock
end
