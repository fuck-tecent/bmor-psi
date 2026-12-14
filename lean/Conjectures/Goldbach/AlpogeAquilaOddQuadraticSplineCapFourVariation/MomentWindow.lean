import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.WindowChecks

namespace AquilaSpline
namespace KernelCert

def momentWindowStart (N : ℤ) : ℕ := min 2081 (2081-N).toNat

theorem momentWindowStart_eq (N : ℤ) {r : ℕ} (hr : r < 33) :
    min 2049 (2081-(momentWindowStart N+r)) = min 2049 (N-(r:ℤ)).toNat := by
  unfold momentWindowStart
  omega

def readMomentBlock (p k off n : ℕ) : ℤ :=
  Packed.slice windowRadix (momentBlock p k) off n-windowBias p*Packed.units windowRadix n

theorem readMomentBlock_correct {p k off n : ℕ} (hp : p < 6) (hk : k < 34) (hn : off+n ≤ 64) :
    readMomentBlock p k off n =
      Packed.pack windowRadix n (fun r ↦ windowValue p (64*k+(off+r))) := by
  obtain ⟨he,hb⟩ := windowBlock_verified (windowProof hp hk)
  rw [readMomentBlock,he]
  exact Packed.slice_biased (by decide) hn hb

def packedMomentWindowCore (p : ℕ) (N : ℤ) (n : ℕ) : ℤ :=
  let j := momentWindowStart N
  let k := j/64
  let off := Nat.mod j 64
  if off+n ≤ 64 then readMomentBlock p k off n
  else
    let m := 64-off
    readMomentBlock p k off m + windowRadix^m*readMomentBlock p (k+1) 0 (n-m)

theorem packedMomentWindowCore_correct {p : ℕ} (hp : p < 6) (N : ℤ) {n : ℕ} (hn : n ≤ 33) :
    packedMomentWindowCore p N n = Packed.pack (2^256) n (fun r ↦ cumMoment (min 2049 (N-(r:ℤ)).toNat) p) := by
  let j := momentWindowStart N
  let k := j/64
  let off := Nat.mod j 64
  have hj : j ≤ 2081 := min_le_left _ _
  have ho : off < 64 := Nat.mod_lt _ (by decide)
  have hjk : 64*k+off=j := Nat.div_add_mod j 64
  have hk : k+1 < 34 := by omega
  have h_digit (r : ℕ) (hr : r < n) :
      windowValue p (j+r) = cumMoment (min 2049 (N-(r:ℤ)).toNat) p :=
    congrArg (fun z ↦ cumMoment z p) (momentWindowStart_eq N (r := r) (by omega))
  calc
    _ = Packed.pack windowRadix n (fun r ↦ windowValue p (j+r)) := by
      change (if off+n ≤ 64 then _ else _) = _
      split
      next h =>
        rw [readMomentBlock_correct hp (by omega : k < 34) h]
        exact Packed.pack_congr (fun i _ ↦ congrArg (windowValue p) (by omega))
      next h =>
        let m := 64-off
        have hm : m ≤ n := by dsimp only [m]; omega
        rw [Packed.pack_split windowRadix n m (fun r ↦ windowValue p (j+r)) hm]
        change readMomentBlock p k off m + windowRadix^m*readMomentBlock p (k+1) 0 (n-m) = _
        rw [readMomentBlock_correct hp (by omega : k < 34) (by dsimp only [m]; omega : off+m ≤ 64),
          readMomentBlock_correct hp hk (by omega : 0+(n-m) ≤ 64)]
        congr 1
        · exact Packed.pack_congr (fun i _ ↦ congrArg (windowValue p) (by omega))
        · apply congrArg (windowRadix^m*·)
          apply Packed.pack_congr
          intro i _
          apply congrArg (windowValue p)
          dsimp only [m]
          omega
    _ = _ := Packed.pack_congr h_digit

def momentTotal : ℕ → ℤ
  | 0 => 850096067178823936
  | 2 => -8457946032188172453687432
  | 4 => -2864785919849108040429024382152
  | _ => 0

theorem momentTotal_eq {p : ℕ} (hp : p < 6) : momentTotal p = cumMoment 2049 p := by
  interval_cases p <;> decide +kernel

def packedMomentWindow (p : ℕ) (N : ℤ) (n : ℕ) : ℤ :=
  if n=0 then 0 else if N ≤ 0 then 0 else
  if 2048+(n:ℤ) ≤ N then momentTotal p*Packed.units windowRadix n else
  if n=1 then cumMoment (min 2049 N.toNat) p else packedMomentWindowCore p N n

theorem packedMomentWindow_correct {p : ℕ} (hp : p < 6) (N : ℤ) {n : ℕ} (hn : n ≤ 33) :
    packedMomentWindow p N n = Packed.pack (2^256) n (fun r ↦ cumMoment (min 2049 (N-(r:ℤ)).toNat) p) := by
  unfold packedMomentWindow
  split
  next h => rw [h,Packed.pack_zero]
  next _ =>
    split
    next h =>
      have hz (r : ℕ) : (N-(r:ℤ)).toNat = 0 := by omega
      simp [hz,cumMoment,Packed.pack]
    next _ =>
      split
      next h =>
        rw [momentTotal_eq hp,← Packed.pack_const windowRadix (by decide)]
        apply Packed.pack_congr
        intro i hi
        rw [min_eq_left (by omega : 2049 ≤ (N-(i:ℤ)).toNat)]
      next _ =>
        split
        next h => simp [h,Packed.pack_one]
        next _ => exact packedMomentWindowCore_correct hp N hn

end KernelCert
end AquilaSpline
