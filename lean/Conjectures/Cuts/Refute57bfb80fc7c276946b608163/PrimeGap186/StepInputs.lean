import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.StepRows

section
/-! Verify the rational single-coordinate weights once. Recover each packed
angular input from the Dickman column and adjacent rounded coordinates. -/

open PrimeGap186 Finset

namespace Physical186.FaceCache
open ProfileInt PackedNat FaceAngular

def baseWeight (i : ℕ) :=
  ((1 <<< 252)*ProfileInt.S*(U i)^2) / ((V i)^2*zFixed)

def basePacked :=
  mapFields 1 448 (fun i _ => baseWeight i) 17 N 0 0

def massPacked (M : ℕ) :=
  widen 97 448 17 N (DickmanNat.grid M (2^96) 97 N).1

def highSeed (R : ℕ) :=
  floorPacked 124 (directProduct 448 N 250 R sharedWeight 97 + R) (highMask 448 124 N)

def seedCheck (M R : ℕ) : Prop := R = massPacked M ∧ quickSeed R = highSeed R

end Physical186.FaceCache
end

section
open PrimeGap186 Finset

namespace Physical186.FaceCache
open ProfileInt PackedNat FaceAngular

theorem baseWeight_bound (i : ℕ) (hi : i < N) : baseWeight i < 2^250 := by
  have h := (FiberTable.g_bounds i hi).2
  rw [g_eq,div_le_one (Nat.cast_pos.mpr (V_pos i))] at h
  have huv : U i ≤ V i := by exact_mod_cast h
  unfold baseWeight
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (pow_pos (V_pos i) 2) (show 0 < zFixed by decide))]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left huv 2)).trans_lt ?_
  rw [mul_comm ((V i)^2) zFixed,← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (V_pos i) _)

theorem basePacked_get (i : ℕ) (hi : i<N) : get 448 basePacked i = baseWeight i := by
  rw [basePacked,mapFields_eq (by decide) (by decide)]
  simp only [zero_add]
  exact get_pack hi _ (fun _ hj => (baseWeight_bound _ hj).trans_le (by decide))

theorem massPacked_get {M i : ℕ} (h : 0 < M ∧ M ≤ 68225) (hi : i < N) :
    get 448 (massPacked M) i = (DickmanNat.mass M (2^96) i).1 := by
  rw [massPacked,get_widen (by decide) (by decide) (by decide) hi]
  exact congrArg Prod.fst (DickmanNat.grid_digit h.1 h.2
    (by decide : 2^96 < (2:ℕ)^97) (by decide) hi)

theorem massPacked_bound {M i : ℕ} (hi : i<N) :
    get 448 (massPacked M) i < 2^97 := by
  rw [massPacked,get_widen (by decide) (by decide) (by decide) hi]
  exact get_lt ..

theorem div_mul_bounds (x d r : ℕ) (hd : 0 < d) :
    r*(x/d) ≤ r*x/d ∧ r*x/d ≤ r*(x/d)+r := by
  constructor
  · rw [Nat.le_div_iff_mul_le hd,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  · have hx := Nat.div_add_mod x d
    have hr := Nat.mod_lt x hd
    apply Nat.le_of_mul_le_mul_right _ hd
    refine (Nat.div_mul_le_self _ _).trans ?_
    rw [add_mul,mul_assoc,← mul_add]
    exact Nat.mul_le_mul_left _ (by rw [mul_comm (x/d) d];omega)

set_option maxRecDepth 8192 in
theorem seed_interval (i r : ℕ) :
    r*baseWeight i / 2^124 ≤ fineBase i r ∧
    fineBase i r ≤ (r*baseWeight i+r) / 2^124 := by
  let x := (1 <<< 252)*ProfileInt.S*(U i)^2
  let d := (V i)^2*zFixed
  have hd : 0 < d := by
    have h := V_pos i
    have hz : 0 < zFixed := by decide
    unfold d
    positivity
  have he : fineBase i r = r*x / d / 2^124 := by
    rw [fineBase,Nat.div_div_eq_div_mul,← Nat.mul_div_mul_right _ _ (by decide : 0 < (2:ℕ)^28)]
    unfold x d
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    apply congrArg₂ Nat.div <;> ring
  rw [he]
  exact ⟨Nat.div_le_div_right (div_mul_bounds x d r hd).1,Nat.div_le_div_right (div_mul_bounds x d r hd).2⟩

end Physical186.FaceCache
end

section
open PrimeGap186 Finset

namespace Physical186.FaceCache
open ProfileInt PackedNat FaceAngular

set_option maxRecDepth 8192 in
theorem certify_seed {M R : ℕ} (h : 0 < M ∧ M ≤ 68225)
    (h₀ : sharedWeight = basePacked) (hy : seedCheck M R) : quickSeed R = basic (input M h) := by
  obtain ⟨rfl',he⟩ := hy
  have hr (i : ℕ) (hi : i < N) : get 448 R i < 2^97 := by
    rw [rfl']
    exact massPacked_bound hi
  have hw (i : ℕ) (hi : i < N) : get 448 sharedWeight i < 2^250 := by
    rw [h₀,basePacked_get i hi]
    exact baseWeight_bound i hi
  have hc : directProduct 448 N 250 R sharedWeight 97 =
      pack (2^448) N (fun i => get 448 R i * get 448 sharedWeight i) :=
    mixedHadamard_eq (by decide) (by decide) hr hw
  have hc' : directProduct 448 N 250 R sharedWeight 97 + R =
      pack (2^448) N (fun i => get 448 R i * get 448 sharedWeight i + get 448 R i) := by
    rw [hc]
    have hh : R = pack (2^448) N (get 448 R) := by
      rw [rfl',pack_get,Nat.mod_eq_of_lt]
      rw [massPacked,widen_eq (by decide) (by decide) (by decide)]
      exact pack_lt _ (fun _ _ => (get_lt ..).trans_le (by decide))
    conv_lhs => rhs;rw [hh]
    simp only [pack,← sum_add_distrib,← add_mul]
  have hb (i : ℕ) (hi : i < N) : get 448 R i * get 448 sharedWeight i + get 448 R i < 2^448 :=
    (Nat.add_le_add (Nat.mul_le_mul (hr i hi).le (hw i hi).le) (hr i hi).le).trans_lt (by decide)
  have hsize : quickSeed R < (2^448)^N := by
    have hmask : highMask 448 124 N < (2^448)^N := by
      rw [highMask_eq_pack (by decide)]
      exact pack_lt _ (fun _ _ => Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    unfold quickSeed floorPacked
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt (Nat.and_le_right.trans_lt hmask)
  have eq (i : ℕ) (hi : i < N) : get 448 (quickSeed R) i = seed (input M h) i := by
    have hs := seed_interval i (get 448 R i)
    have hw' : get 448 sharedWeight i = baseWeight i := by rw [h₀,basePacked_get i hi]
    have hl : get 448 (quickSeed R) i = get 448 R i * baseWeight i / 2^124 := by
      rw [quickSeed,get_rounded (by decide) (by decide) hi,hc,
        get_pack hi _ (fun j hj => (Nat.le_add_right _ _).trans_lt (hb j hj)),hw']
    have hu : get 448 (quickSeed R) i = (get 448 R i * baseWeight i + get 448 R i) / 2^124 := by
      rw [he,highSeed,get_rounded (by decide) (by decide) hi,hc',get_pack hi _ hb,hw']
    have hm : get 448 (quickSeed R) i = fineBase i (get 448 R i) :=
      le_antisymm (hl.le.trans hs.1) (hs.2.trans hu.ge)
    rw [hm,rfl',massPacked_get h hi]
    rfl
  have hp : pack (2^448) N (get 448 (quickSeed R)) = quickSeed R := by
    rw [pack_get,Nat.mod_eq_of_lt hsize]
  rw [← hp,basic_eq]
  change pack (2^448) N _ = pack (2^448) N _
  exact sum_congr rfl fun i hi => by rw [eq i (mem_range.mp hi)]

end Physical186.FaceCache
end

section
namespace Physical186.FaceCache
open PackedNat ProfileInt FaceAngular

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem seedBounds :
    (sharedWeight = basePacked) ∧
    (seedCheck 68225 rho68225) ∧
    (seedCheck 49152 rho49152) ∧
    (seedCheck 46580 rho46580) ∧
    (seedCheck 35265 rho35265) ∧
    (seedCheck 35419 rho35419) ∧
    (seedCheck 44781 rho44781) ∧
    (seedCheck 44976 rho44976) := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · decide +kernel
  · unfold seedCheck
    decide +kernel
  · unfold seedCheck
    decide +kernel
  · unfold seedCheck
    decide +kernel
  · unfold seedCheck
    decide +kernel
  · unfold seedCheck
    decide +kernel
  · unfold seedCheck
    decide +kernel
  · unfold seedCheck
    decide +kernel

theorem rawSeed68225 : quickSeed rho68225 = basic (input 68225 (by decide)) :=
  certify_seed (by decide) seedBounds.1 seedBounds.2.1

theorem rawSeed49152 : quickSeed rho49152 = basic (input 49152 (by decide)) :=
  certify_seed (by decide) seedBounds.1 seedBounds.2.2.1

theorem rawSeed46580 : quickSeed rho46580 = basic (input 46580 (by decide)) :=
  certify_seed (by decide) seedBounds.1 seedBounds.2.2.2.1

theorem rawSeed35265 : quickSeed rho35265 = basic (input 35265 (by decide)) :=
  certify_seed (by decide) seedBounds.1 seedBounds.2.2.2.2.1

theorem rawSeed35419 : quickSeed rho35419 = basic (input 35419 (by decide)) :=
  certify_seed (by decide) seedBounds.1 seedBounds.2.2.2.2.2.1

theorem rawSeed44781 : quickSeed rho44781 = basic (input 44781 (by decide)) :=
  certify_seed (by decide) seedBounds.1 seedBounds.2.2.2.2.2.2.1

theorem rawSeed44976 : quickSeed rho44976 = basic (input 44976 (by decide)) :=
  certify_seed (by decide) seedBounds.1 seedBounds.2.2.2.2.2.2.2

end Physical186.FaceCache
end
