import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack001

noncomputable section
namespace Chen1715.Base
open Finset Real BuchstabSwitching Dyadic2k.RI
open scoped Classical

open private TwinSwitch.Sieve.desc_tuple_getD
  from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveBoxes

def firstTwo {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (if h : 0 < n then v ⟨0,h⟩ else 0) - (if h : 1 < n then v ⟨1,h⟩ else 0)

def valid {n : ℕ} (μ : ℝ) (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ¬gate i.val ((v i - eps)/3 -
      (dMark - μ - (∑ a ∈ Iio i, v a) - 3*v i)) (firstTwo v) (v i)

theorem strict_filter {n : ℕ} {x : Fin n → ℕ} (hx : StrictAnti x) (i : Fin n) :
    (tuplePrimes x).filter (x i < ·) = (Iio i).image x := by
  ext p
  constructor
  · intro hp
    obtain ⟨hm,hlt⟩ := mem_filter.mp hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨a,mem_Iio.mpr (hx.lt_iff_gt.mp hlt),rfl⟩
  · intro hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_image.mpr ⟨a,mem_univ _,rfl⟩,hx (mem_Iio.mp ha)⟩

theorem desc_Iio {n : ℕ} {x : Fin n → ℕ} (hx : StrictAnti x) (i : Fin n)
    (k : ℕ) (hk : k < i.val) :
    (descPrimes ((Iio i).image x)).getD k 0 = x ⟨k,hk.trans i.isLt⟩ := by
  let y : Fin i.val → ℕ := fun a => x ⟨a.val,a.isLt.trans i.isLt⟩
  have hy : StrictAnti y := fun _ _ h => hx h
  have he : (Iio i).image x = tuplePrimes y := by
    ext p
    constructor
    · intro hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨⟨a.val, show a < i from mem_Iio.mp ha⟩,mem_univ _,rfl⟩
    · intro hp
      obtain ⟨a,_,rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨⟨a.val,a.isLt.trans i.isLt⟩,mem_Iio.mpr a.isLt,rfl⟩
  rw [he,TwinSwitch.Sieve.desc_tuple_getD hy,dite_eq_left hk]

theorem survives_iff_valid {X j n : ℕ} {x : Fin n → ℕ} (hx : StrictAnti x) :
    survives X j (tuplePrimes x) ↔ valid (tag X j) (fun i => dyad X (x i)) := by
  have he (i : Fin n) :
      stop X j ((tuplePrimes x).filter (x i < ·)) (x i) ↔
      gate i.val ((dyad X (x i)-eps)/3 -
          (dMark-tag X j-(∑ a ∈ Iio i, dyad X (x a))-3*dyad X (x i)))
        (firstTwo (fun a => dyad X (x a))) (dyad X (x i)) := by
    rw [strict_filter hx i]
    unfold stop
    dsimp only
    rw [card_image_of_injective _ hx.injective, Fin.card_Iio, sum_image hx.injective.injOn]
    by_cases hi : 2 ≤ i.val
    · rw [desc_Iio hx i 0 (by omega),desc_Iio hx i 1 (by omega),firstTwo,
        dite_eq_left (show 0 < n by omega),dite_eq_left (show 1 < n by omega)]
    · simp only [gate,hi,false_and,and_false]
  constructor
  · intro h i
    exact mt (he i).mpr (h _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  · intro h p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mt (he i).mp (h i)

theorem survives_congr {X j n : ℕ} {x y : Fin n → ℕ} (hx : StrictAnti x)
    (hy : StrictAnti y) (h : ∀ i, Nat.log 2 (x i) = Nat.log 2 (y i)) :
    survives X j (tuplePrimes x) ↔ survives X j (tuplePrimes y) := by
  rw [survives_iff_valid hx, survives_iff_valid hy]
  simp only [dyad,h]

end Chen1715.Base
end
