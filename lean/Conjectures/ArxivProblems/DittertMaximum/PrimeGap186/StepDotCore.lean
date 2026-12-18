import Conjectures.OptimizationConstants.SidonAutoconvolutionLower.PrimeGap186.StepIntervals
import Conjectures.Cuts.Refute57bfb80fc7c276946b608163.PrimeGap186.StepInputs

section
open PrimeGap186 Finset
namespace Physical186.FaceMatrix
open PackedNat FaceCache FiberTable FaceAngular

def clippedP (s : Fin 3) (u v : Basis) (a n : ℕ) :=
  let X := revCenter s u a n
  let Y := revCenter s v a n
  widen 192 448 (n.log2+1) n (fastHadamard 192 n 96 X Y +
    (DickmanNat.rep 192 n <<< 191) - ((X+Y) <<< 95))

def clippedTrip (s : Fin 3) (u v : Basis) (a b z : ℕ) : ℤ :=
  let Z := window 448 a (b-a) z
  let P := clippedP s u v a (b-a)
  (get 448 (P*Z) (b-a-1):ℤ) - (center:ℤ)^2 * digitSum 448 Z

def clippedTerm (s : Fin 3) (Y a b : ℕ) (i j : Basis) :=
  clippedTrip s i j a b (angular Y (merge (i,j)))

def clippedWeight (s : Fin 3) (Y a b : ℕ) (i j : Basis) :=
  if i < j then 2 * clippedTerm s Y a b i j else
    if i=j then clippedTerm s Y a b i j else 0

def clipped (s : Fin 3) (Y a b : ℕ) :=
  ∑ i : Basis, ∑ j : Basis, clippedWeight s Y a b i j

end Physical186.FaceMatrix
end

section
open PrimeGap186 Finset
namespace Physical186.FaceMatrix
open PackedNat FaceCache FiberTable FaceAngular

set_option maxRecDepth 8192 in
theorem clipped_eq_window (s : Fin 3) (u v : Basis) {a n : ℕ} (h : a+n ≤ N) :
    clippedP s u v a n = window 448 (N-(a+n)) n
      (translateP (inflate (rawStrip s) u) (inflate (rawStrip s) v)) := by
  let X := revCenter s u a n
  let Y := revCenter s v a n
  let f (j : ℕ) := get 192 X j
  let g (j : ℕ) := get 192 Y j
  have hf (j : ℕ) (hj : j < n) : f j < 2^96 := revCenter_lt s u h hj
  have hg (j : ℕ) (hj : j < n) : g j < 2^96 := revCenter_lt s v h hj
  have hf' (j : ℕ) (hj : j < n) : f j ≤ 2*center := (hf j hj).le.trans (by decide)
  have hg' (j : ℕ) (hj : j < n) : g j ≤ 2*center := (hg j hj).le.trans (by decide)
  have he : fastHadamard 192 n 96 X Y + (DickmanNat.rep 192 n <<< 191)
      = pack (2^192) n (fun j => pairDot (f j) (g j)) + ((X+Y) <<< 95) := by
    have hx' : X = pack (2^192) n f := revCenter_packed s u a n
    have hy' : Y = pack (2^192) n g := revCenter_packed s v a n
    rw [fastHadamard_eq (by decide) hf hg,Nat.shiftLeft_eq,Nat.shiftLeft_eq,
      DickmanNat.rep_eq_pack (by decide),DickmanNat.pack_eq_packedNat]
    change pack (2^192) n (fun j => f j * g j) + _ = _ + (X+Y)*2^95
    rw [hx',hy']
    simp only [pack,← sum_add_distrib,sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have hh := pairDot_add (hf' j (mem_range.mp hj)) (hg' j (mem_range.mp hj))
    rw [show (2:ℕ)^191=2*center^2 by decide,show (2:ℕ)^95=center by rfl]
    rw [show f j * g j * (2^192)^j + 2*center^2*(2^192)^j = (2*center^2 + f j*g j)*(2^192)^j by ring,←hh]
    ring
  have hk : n ≤ 2^(n.log2+1) := Nat.lt_log2_self.le
  rw [clippedP,he,Nat.add_sub_cancel,widen_eq (by decide) (by decide) hk,window_pack]
  have inner := show ∀ i < n, get 192 (pack (2^192) n (fun j => pairDot (f j) (g j))) i =
      get 448 (translateP (inflate (rawStrip s) u) (inflate (rawStrip s) v)) (N-(a+n)+i) from by
    intro i hi
    have hx (r : ℕ) (hr : r < N) := width (rawStrip_valid s u) hr
    have hy (r : ℕ) (hr : r < N) := width (rawStrip_valid s v) hr
    rw [get_pack hi _ (fun j hj => (pairDot_le (hf' j hj) (hg' j hj)).trans_lt (by decide)),
      get_translateP hx hy (by omega)]
    unfold f g X Y
    rw [revCenter_get s u h hi,revCenter_get s v h hi,
      show N-1-(N-(a+n)+i)=a+(n-1-i) by omega]
  rw [pack,pack]
  exact sum_congr rfl fun i hi => congrArg (·*(2^448)^i) (inner i (mem_range.mp hi))

theorem clipped_eq_full {M : ℕ} (h : 0 < M ∧ M ≤ 68225) {Y : ℕ}
    (hY : Y = ProfileInt.basic (input M h)) (s : Fin 3) {a b : ℕ}
    (ha : a < b) (hb : b ≤ N) : clipped s Y a b = full (inflate (rawStrip s)) Y a b := by
  have he (i j : Basis) : clippedTerm s Y a b i j = term (inflate (rawStrip s)) Y a b i j := by
    have hz := (productRow_ready M h (merge (i,j)) (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)).small
    have hc (z : ℕ) : clippedTrip s i j a b z =
        vecTrip a b (inflate (rawStrip s) i) (inflate (rawStrip s) j) z := by
      rw [clippedTrip,vecTrip,clipped_eq_window s i j (by omega),Nat.add_sub_of_le ha.le]
    rw [clippedTerm,term,angular_eq h hY,hc]
    exact (rawTrip_lift _ _ _ _ _).symm.trans (rawTrip_eq ha hb
      (fun _ hr => width (rawStrip_valid s i) hr)
      (fun _ hr => width (rawStrip_valid s j) hr) hz)
  simp only [clipped,full,line,clippedWeight,weighted,he]

end Physical186.FaceMatrix
end
