import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series01
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series35
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series39
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series40
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series41
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series42
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series44
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series45
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series47
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series48
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series49

-- Adapted for this bundle from SuperPolyChar2.Part63S94SpliceExact. See entry for licenses and changes.
section Part63S94SpliceExact
namespace SuperPolyChar2.Part63.S94Splice
open Polynomial Finset Part46f Part46h1 GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part36b1b
open S86CaseTwo
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite50x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def gWeight (n d : ℕ) : ℝ := (n:ℝ)*splice ((d:ℝ)/n)
set_option maxHeartbeats 4000000 in
def uWeight (x : ℝ) (n d : ℕ) : ℝ := s86SmoothDegreeWeight x n d - gWeight n d
set_option maxHeartbeats 4000000 in
def hWeight (x : ℝ) (n d : ℕ) : ℝ := (n:ℝ)*S86.kernel x n d
set_option maxHeartbeats 4000000 in
def reverseWeight (n : ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ := w (n-d)

set_option maxHeartbeats 4000000 in
theorem cofactor_eq_divisor_reverse (n : ℕ) (w : ℕ → ℝ) (F : K[X]) :
    movingSmoothCofactor n w F = movingSmoothDivisor n (reverseWeight n w) F := by
  unfold movingSmoothCofactor movingSmoothDivisor reverseWeight
  apply sum_bij (fun d _ => n-d)
  · intro d hd
    have := mem_range.mp hd
    exact mem_range.mpr (by omega)
  · intro i hi j hj eq
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  · intro d hd
    have := mem_range.mp hd
    exact ⟨n-d,mem_range.mpr (by omega),by omega⟩
  · intro d hd
    have := mem_range.mp hd
    rw [show n-(n-d)=d by omega]

set_option maxHeartbeats 4000000 in
theorem actual_fixedGamma (n : ℕ) (hn : 0< n) {F : K[X]} (hF : F∈ monics K n) :
    movingSmoothCofactor n (gWeight n) F = fixedGammaUnnormalized n F := by
  have n0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hM := mem_monic_layer.mp hF
  rw [cofactor_eq_divisor_reverse, movingSmoothDivisor, S86.weighted_rows _ hF,
    fixedGammaUnnormalized, fixedGamma, mul_sum]
  apply sum_congr rfl
  intro D hD
  have dd : D.natDegree ≤ n := hM.2 ▸
    natDegree_le_of_dvd ((mem_monicDivisorsK hM.1.ne_zero).mp hD).2 hM.1.ne_zero
  have eq : ((n-D.natDegree : ℕ):ℝ)/n = 1-(D.natDegree:ℝ)/n := by
    rw [Nat.cast_sub dd, sub_div, div_self n0.ne']
  unfold reverseWeight gWeight
  rw [eq]
  ring

set_option maxHeartbeats 4000000 in
theorem actual_divisor_collar (x : ℝ) {n : ℕ} (hn : 0< n) {F : K[X]} (hF : F∈ monics K n) :
    movingSmoothCollar n (s86SmoothDegreeWeight x n) F =
      movingSmoothDivisor n (hWeight x n) F := by
  rw [S86.actual_collar x hn hF]
  unfold S86.profile movingSmoothDivisor
  rw [S86.weighted_rows _ hF, mul_sum]
  simp only [zero_add, hWeight]
  apply sum_congr rfl
  intro D _
  ring

set_option maxHeartbeats 4000000 in
theorem fixed_low_splice (x : ℝ) (n : ℕ) (F : K[X]) :
    movingSmoothWeight n (s86SmoothDegreeWeight x n) F =
      movingSmoothDivisor n (gWeight n) F - movingSmoothCofactor n (gWeight n) F +
      movingSmoothDivisor n (uWeight x n) F - movingSmoothCofactor n (uWeight x n) F := by
  rw [movingSmoothWeight_eq_sub]
  unfold movingSmoothDivisor movingSmoothCofactor uWeight
  simp only [sub_mul, sum_sub_distrib]
  ring

set_option maxHeartbeats 4000000 in
private theorem bracket_congr_left {n : ℕ} {h : K[X]} {A A' : K[X]→ℝ} (B : K[X]→ℝ)
    (hA : ∀ F∈ monics K n, A F = A' F) :
    movingGatedBracket n h A B = movingGatedBracket n h A' B := by
  unfold movingGatedBracket
  apply sum_congr rfl
  intro F _
  rw [hA F.val (mem_monic_layer.mpr F.prop)]

set_option maxHeartbeats 4000000 in
private theorem bracket_right_four (n : ℕ) (h : K[X])
    (H A B C D : K[X]→ℝ) :
    movingGatedBracket n h H (fun F => A F-B F+C F-D F) =
      movingGatedBracket n h H A - movingGatedBracket n h H B +
        movingGatedBracket n h H C - movingGatedBracket n h H D := by
  unfold movingGatedBracket
  simp only [←sum_sub_distrib, ←sum_add_distrib]
  apply sum_congr rfl
  intro F _
  by_cases t : IsCoprime h F.val
  · simp only [t,ite_true]
    ring
  · simp [t]

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
private theorem bracket_congr_right {n : ℕ} {h : K[X]} (hh : h.degree< n)
    (A : K[X]→ℝ) {B B' : K[X]→ℝ} (hB : ∀ F∈ monics K n, B F = B' F) :
    movingGatedBracket n h A B = movingGatedBracket n h A B' := by
  unfold movingGatedBracket
  apply sum_congr rfl
  intro F _
  have hf : F.val+h∈ monics K n := MovingPrimePower.shift_mem hh (mem_monic_layer.mpr F.prop)
  rw [hB _ hf]

set_option maxHeartbeats 4000000 in
theorem actual_difference_two (x : ℝ) {n : ℕ} (hn : 0< n) {h : K[X]} (hh : h.degree< n) :
    let V := movingSmoothWeight (K:=K) n (s86SmoothDegreeWeight x n)
    let H := movingSmoothCollar (K:=K) n (s86SmoothDegreeWeight x n)
    MovingPrimePower.gated n h - s86MovingCompact x n h =
      2*movingGatedBracket n h H V + movingGatedBracket n h H H := by
  dsimp only
  rw [moving_gated_eq_actual, s86MovingCompact]
  let V := movingSmoothWeight (K:=K) n (s86SmoothDegreeWeight x n)
  let H := movingSmoothCollar (K:=K) n (s86SmoothDegreeWeight x n)
  change movingGatedBracket n h movingLambda movingLambda - movingGatedBracket n h V V =
    2*movingGatedBracket n h H V + movingGatedBracket n h H H
  have three : movingGatedBracket n h movingLambda movingLambda - movingGatedBracket n h V V =
      movingGatedBracket n h V H + movingGatedBracket n h H V + movingGatedBracket n h H H := by
    unfold movingGatedBracket
    rw [←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro F _
    have hf : F.val∈ monics K n := mem_monic_layer.mpr F.prop
    have hg : F.val+h∈ monics K n := MovingPrimePower.shift_mem hh hf
    by_cases g : IsCoprime h F.val
    · simp only [g,ite_true]
      rw [movingSmoothWeight_complement hn hf (s86SmoothDegreeWeight x n),
        movingSmoothWeight_complement hn hg (s86SmoothDegreeWeight x n)]
      change (V F.val + H F.val) * (V (F.val+h) + H (F.val+h)) - V F.val * V (F.val+h) =
        V F.val * H (F.val+h) + H F.val * V (F.val+h) + H F.val * H (F.val+h)
      ring
    · simp [g]
  rw [three,movingGatedBracket_comm hh V H]
  ring

set_option maxHeartbeats 4000000 in
def divisorShell (x : ℝ) (n : ℕ) (h : K[X]) : ℝ :=
  let A := movingSmoothDivisor n (hWeight x n)
  2*movingGatedBracket n h A (movingSmoothDivisor n (gWeight n)) +
  2*movingGatedBracket n h A (movingSmoothDivisor n (uWeight x n)) -
  2*movingGatedBracket n h A (movingSmoothDivisor n (reverseWeight n (uWeight x n))) +
    movingGatedBracket n h A A

set_option maxHeartbeats 4000000 in
theorem actual_splice (x : ℝ) {n : ℕ} (hn : 0< n) {h : K[X]} (hh : h.degree< n) :
    MovingPrimePower.gated n h - s86MovingCompact x n h =
      -2 * movingGatedBracket n h
        (movingSmoothCollar n (s86SmoothDegreeWeight x n)) (fixedGammaUnnormalized n) +
      divisorShell x n h := by
  rw [actual_difference_two x hn hh]
  let V := movingSmoothWeight (K:=K) n (s86SmoothDegreeWeight x n)
  let H := movingSmoothCollar (K:=K) n (s86SmoothDegreeWeight x n)
  let A := movingSmoothDivisor (K:=K) n (hWeight x n)
  let M := movingSmoothDivisor (K:=K) n (gWeight n)
  let U := movingSmoothDivisor (K:=K) n (uWeight x n)
  let R := movingSmoothCofactor (K:=K) n (uWeight x n)
  let G := fixedGammaUnnormalized (K:=K) n
  let B := movingGatedBracket n h
  have vb : V = fun F => M F-movingSmoothCofactor n (gWeight n) F+U F-R F :=
    funext (fixed_low_splice x n)
  have gamma : B H (movingSmoothCofactor n (gWeight n)) = B H G :=
    bracket_congr_right hh H (fun _ hf => actual_fixedGamma n hn hf)
  have reverse : R = movingSmoothDivisor n (reverseWeight n (uWeight x n)) :=
    funext (cofactor_eq_divisor_reverse n (uWeight x n))
  have hb : ∀ F∈ monics K n, H F=A F := fun _ hf => actual_divisor_collar x hn hf
  have hhA : B H H = B A A :=
    (bracket_congr_left H hb).trans (bracket_congr_right hh A hb)
  change 2*B H V+B H H = -2*B H G+divisorShell x n h
  rw [vb, show B H (fun F => M F-movingSmoothCofactor n (gWeight n) F+U F-R F) =
      B H M-B H (movingSmoothCofactor n (gWeight n))+B H U-B H R from
    bracket_right_four n h H M _ U R, gamma, hhA, show B H M = B A M from bracket_congr_left (h:=h) M hb,
    show B H U = B A U from bracket_congr_left (h:=h) U hb, show B H R = B A R from bracket_congr_left (h:=h) R hb, reverse]
  unfold divisorShell
  ring

end
end SuperPolyChar2.Part63.S94Splice

end Part63S94SpliceExact

-- Adapted for this bundle from SuperPolyChar2.Part64AssemblyAlgebra. See entry for licenses and changes.
section Part64AssemblyAlgebra
namespace SuperPolyChar2.Part64
open Polynomial Finset Part63 Part63.S94Splice Part46f Part46h1
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite50x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def compactCorrelation (x : ℝ) (n : ℕ) (H : K[X]) : ℝ :=
  movingGatedBracket (n-1) H
    (movingSmoothWeight (n-1) (s86SmoothDegreeWeight x (n-1)))
    (movingSmoothWeight n (s86SmoothDegreeWeight x n))

set_option maxHeartbeats 4000000 in
theorem compactCorrelation_channels (x : ℝ) {n : ℕ} (hn : 1< n) {H : K[X]}
    (hm : H.Monic) (hd : H.natDegree=n) :
    let N := n-1
    let D₀ := movingSmoothDivisor (K:=K) N (s86SmoothDegreeWeight x N)
    let D₁ := movingSmoothDivisor (K:=K) n (s86SmoothDegreeWeight x n)
    let G₀ := movingSmoothCofactor (K:=K) N (s86SmoothDegreeWeight x N)
    let G₁ := movingSmoothCofactor (K:=K) n (s86SmoothDegreeWeight x n)
    let C₀ := movingSmoothDivisor (K:=K) N (hWeight x N)
    let C₁ := movingSmoothDivisor (K:=K) n (hWeight x n)
    let B := movingGatedBracket N H
    compactCorrelation x n H =
      B D₀ movingLambda + B movingLambda D₁ - B D₀ D₁ - B C₀ D₁ - B D₀ C₁ + B G₀ G₁ := by
  dsimp only
  unfold compactCorrelation movingGatedBracket
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro Q _
  by_cases hq : IsCoprime H Q.val
  · simp only [ite_eq_left hq]
    have hQ : Q.val ∈ monics K (n-1) := mem_monic_layer.mpr Q.property
    have hP := short_add_mem (by omega) hm hd hQ
    have a := movingSmoothWeight_complement (by omega : 0< n-1) hQ (s86SmoothDegreeWeight x (n-1))
    have b := movingSmoothWeight_complement (by omega : 0< n) hP (s86SmoothDegreeWeight x n)
    rw [movingSmoothWeight_eq_sub, actual_divisor_collar x (by omega) hQ] at a
    rw [movingSmoothWeight_eq_sub, actual_divisor_collar x (by omega) hP] at b
    rw [a,b,movingSmoothWeight_eq_sub,movingSmoothWeight_eq_sub]
    ring
  · simp [hq]
end
end SuperPolyChar2.Part64

end Part64AssemblyAlgebra

-- Adapted for this bundle from SuperPolyChar2.Part63S94SpliceSupport. See entry for licenses and changes.
section Part63S94SpliceSupport
namespace SuperPolyChar2.Part63.S94Splice
open Polynomial S86CaseTwo
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
theorem gWeight_support {n d : ℕ} (h : gWeight n d≠0) :
    (d:ℝ)/n < (4993:ℝ)/10000 := by
  apply lt_of_not_ge
  intro H
  exact h (by rw [gWeight, splice_right H, mul_zero])

set_option maxHeartbeats 4000000 in
theorem uWeight_support {x : ℝ} (hx : 20000< x) {n d : ℕ} (hn : 0< n)
    (h : uWeight x n d≠0) :
    (4991:ℝ)/10000 < (d:ℝ)/n ∧ (d:ℝ)/n < 1/2 := by
  have n0 : 0<(n:ℝ) := by exact_mod_cast hn
  have t0 : 0≤(d:ℝ)/n := by positivity
  constructor
  · apply lt_of_not_ge
    intro H
    have e : 2 ≤ (1/2 - (d:ℝ)/n)*x := by
      calc
        (2:ℝ) ≤ (9:ℝ)/10000*20000 := by norm_num
        _ ≤ (1/2-(d:ℝ)/n)*x := mul_le_mul (by linarith only [H]) hx.le
          (by norm_num) (by linarith only [H])
    have e' : 0≤(n:ℝ)/2-d := by
      have T := (div_le_iff₀ n0).mp H
      linarith only [T]
    have E : (n:ℝ)/2-d = (n:ℝ)*(1/2-(d:ℝ)/n) := by field_simp
    exact h (by rw [uWeight,s86SmoothDegreeWeight_eq_half_of_far _ _ _ e,gWeight,
      splice_left t0 H,halfWeight,max_eq_right e',E,sub_self])
  · apply lt_of_not_ge
    intro H
    have hp := (le_div_iff₀ n0).mp H
    have e : halfWeight n d = 0 := max_eq_left (by linarith only [hp])
    have g : splice ((d:ℝ)/n) = 0 := splice_right (by linarith only [H])
    exact h (by rw [uWeight,s86SmoothDegreeWeight,e,zero_mul,gWeight,g,mul_zero,sub_zero])

set_option maxHeartbeats 4000000 in
theorem reverse_uWeight_support {x : ℝ} (hx : 20000< x) {n d : ℕ} (hn : 0< n)
    (hd : d≤ n) (h : reverseWeight n (uWeight x n) d≠0) :
    (1:ℝ)/2 < (d:ℝ)/n ∧ (d:ℝ)/n < 5009/10000 := by
  have n0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hu := uWeight_support hx hn h
  have E : ((n-d:ℕ):ℝ)/n = 1-(d:ℝ)/n := by rw [Nat.cast_sub hd,sub_div,div_self n0.ne']
  rw [E] at hu
  exact ⟨by linarith only [hu.2],by linarith only [hu.1]⟩

set_option maxHeartbeats 4000000 in
theorem hWeight_support {x : ℝ} (hx : 20000< x) {n d : ℕ} (hn : 0< n) (hd : d≤ n)
    (h : hWeight x n d≠0) :
    (4999:ℝ)/10000 < (d:ℝ)/n ∧ (d:ℝ)/n < 5001/10000 := by
  let δ : ℝ := 1/x
  have x0 : 0< x := lt_trans (by norm_num) hx
  have dn : 0<(n:ℝ) := by exact_mod_cast hn
  have d0 : 0<δ := one_div_pos.mpr x0
  have db : δ<1/20000 := one_div_lt_one_div_of_lt (by norm_num) hx
  let u := ((d:ℝ)-n/2)/(δ*n)
  have E : hWeight x n d = (n:ℝ)*(δ*collarPsi u) := by
    have eq : x = 1/δ := (one_div_one_div x).symm
    unfold hWeight
    rw [show S86.kernel x n d = S86.kernel (1/δ) n d by rw [←eq],
      actual_kernel_eq hn hd d0]
  have uB : |u|<2 := by
    apply lt_of_not_ge
    intro T
    unfold collarPsi at E
    rw [Real.smoothTransition.one_of_one_le (by linarith only [T] : 1≤|u|-1),
      sub_self,mul_zero,mul_zero,mul_zero] at E
    exact h E
  have lu : (-2:ℝ)< u := (abs_lt.mp uB).1
  have ru : u<(2:ℝ) := (abs_lt.mp uB).2
  have p : 0<δ*n := mul_pos d0 dn
  have L := (lt_div_iff₀ p).mp lu
  have R := (div_lt_iff₀ p).mp ru
  have l' : (1/2-2*δ)*(n:ℝ)< d := by nlinarith only [L]
  have r' : (d:ℝ)<(1/2+2*δ)*n := by nlinarith only [R]
  constructor
  · apply (lt_div_iff₀ dn).mpr
    exact (mul_lt_mul_of_pos_right (by linarith only [db] : (4999:ℝ)/10000<1/2-2*δ) dn).trans l'
  · apply (div_lt_iff₀ dn).mpr
    exact r'.trans (mul_lt_mul_of_pos_right (by linarith only [db] : (1/2:ℝ)+2*δ<5001/10000) dn)

set_option maxHeartbeats 4000000 in
theorem pure_crt_margin {x : ℝ} (hx : 20000< x) {n i j : ℕ} (hn : 0< n)
    (hi : i≤ n) (hI : hWeight x n i≠0) (hJ : gWeight n j≠0) :
    (i:ℝ)+j+(n/2500:ℕ)<(9998:ℝ)/10000*n := by
  have n0 : 0<(n:ℝ) := by exact_mod_cast hn
  have I := (div_lt_iff₀ n0).mp (hWeight_support hx hn hi hI).2
  have J := (div_lt_iff₀ n0).mp (gWeight_support hJ)
  have calcN : 2500*(n/2500)≤ n := by omega
  have T : (2500:ℝ)*(n/2500:ℕ)≤ n := by exact_mod_cast calcN
  linarith only [I,J,T]

set_option maxHeartbeats 4000000 in
def InCorner (n d : ℕ) : Prop := (499:ℝ)/1000 ≤ (d:ℝ)/n ∧ (d:ℝ)/n ≤ 501/1000

set_option maxHeartbeats 4000000 in
theorem corner_hWeight {x : ℝ} (hx : 20000< x) {n d : ℕ} (hn : 0< n) (hd : d≤ n)
    (h : hWeight x n d≠0) : InCorner n d := by
  have I := hWeight_support hx hn hd h
  exact ⟨by linarith only [I.1],by linarith only [I.2]⟩

set_option maxHeartbeats 4000000 in
theorem corner_uWeight {x : ℝ} (hx : 20000< x) {n d : ℕ} (hn : 0< n)
    (h : uWeight x n d≠0) : InCorner n d := by
  have I := uWeight_support hx hn h
  exact ⟨by linarith only [I.1],by linarith only [I.2]⟩

set_option maxHeartbeats 4000000 in
theorem corner_reverse_uWeight {x : ℝ} (hx : 20000< x) {n d : ℕ} (hn : 0< n) (hd : d≤ n)
    (h : reverseWeight n (uWeight x n) d≠0) : InCorner n d := by
  have I := reverse_uWeight_support hx hn hd h
  exact ⟨by linarith only [I.1],by linarith only [I.2]⟩

end
end SuperPolyChar2.Part63.S94Splice

end Part63S94SpliceSupport

-- Adapted for this bundle from SuperPolyChar2.Part63S94SpliceLimit. See entry for licenses and changes.
section Part63S94SpliceLimit
namespace SuperPolyChar2.Part63.S94Splice
open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
open S86CaseTwo
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite50x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def lightActualCollar (x : ℝ) (n : ℕ) (F : K[X]) : ℝ :=
  if (2:ℝ)/5*n < ((smoothPart ((1/x)*n) F).natDegree:ℝ)
  then 0 else movingSmoothCollar n (s86SmoothDegreeWeight x n) F

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem actual_light_heavy (x : ℝ) (n : ℕ) (h : K[X]) :
    movingGatedBracket n h (movingSmoothCollar n (s86SmoothDegreeWeight x n)) (fixedGammaUnnormalized n) =
      movingGatedBracket n h (lightActualCollar x n) (fixedGammaUnnormalized n) +
      movingGatedBracket n h (heavyActualCollar (1/x) n) (fixedGammaUnnormalized n) := by
  unfold movingGatedBracket
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro F _
  unfold lightActualCollar heavyActualCollar
  rw [one_div_one_div]
  by_cases hF : IsCoprime h F.val <;> by_cases H : (2:ℝ)/5*n < ((smoothPart ((1/x)*n) F.val).natDegree:ℝ) <;>
    simp only [hF,H,ite_true,ite_false,zero_mul,zero_add,add_zero]

set_option maxHeartbeats 4000000 in
def expAbsorptionConst : ℝ := ((100:ℝ)/3)*(Real.log 2)⁻¹

set_option maxHeartbeats 4000000 in
theorem expAbsorptionConst_pos : 0< expAbsorptionConst := by
  unfold expAbsorptionConst
  exact mul_pos (by norm_num) (inv_pos.mpr (Real.log_pos (by norm_num)))

set_option maxHeartbeats 4000000 in
theorem rate_pos {x : ℝ} (hx : 1< x) : 0< smoothCollarRate x :=
  div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (lt_trans zero_lt_one hx) _)

set_option maxHeartbeats 4000000 in
theorem exp_absorb {x : ℝ} (hx : 2≤ x) :
    Real.exp (-(3:ℝ)/(100*(1/x))) ≤ expAbsorptionConst*smoothCollarRate x := by
  have x0 : 0< x := (by norm_num : (0:ℝ)<2).trans_le hx
  have x1 : 1≤ x := (by norm_num : (1:ℝ)≤2).trans hx
  have L0 : 0< Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have L := Real.log_le_log (by norm_num : (0:ℝ)<2) hx
  have E : smoothCollarExponent≤1 := by
    have s : 1≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    unfold smoothCollarExponent
    linarith only [s]
  have p : 0< x^smoothCollarExponent := Real.rpow_pos_of_pos x0 _
  have P : x^smoothCollarExponent≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le x1 E
  have a : 0<(3:ℝ)*x/100 := by positivity
  have e : (3:ℝ)*x/100≤ Real.exp ((3:ℝ)*x/100) := by
    have H := Real.add_one_le_exp ((3:ℝ)*x/100)
    linarith only [H]
  have invBound : 1/x≤(Real.log 2)⁻¹*smoothCollarRate x := calc
    _ ≤ 1/(x^smoothCollarExponent) := one_div_le_one_div_of_le p P
    _ = (Real.log 2 / x^smoothCollarExponent) / Real.log 2 := by field_simp
    _ ≤ (Real.log x / x^smoothCollarExponent) / Real.log 2 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right L p.le) L0.le
    _ = _ := by unfold smoothCollarRate; ring
  have e₁ : -(3:ℝ)/(100*(1/x)) = -((3:ℝ)*x/100) := by field_simp
  calc
    _ = 1/Real.exp ((3:ℝ)*x/100) := by rw [e₁,Real.exp_neg,one_div]
    _ ≤ 1/((3:ℝ)*x/100) := one_div_le_one_div_of_le a e
    _ = ((100:ℝ)/3)*(1/x) := by field_simp
    _ ≤ _ := by
      unfold expAbsorptionConst
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left invBound (by norm_num)

set_option maxHeartbeats 4000000 in
theorem scale_pos {n : ℕ} {h : K[X]} (ha : MovingPrimePower.Admissible n h) :
    0< s86MovingScale n h := by
  have q0 : 0<(qK K:ℝ) := by exact_mod_cast
    (lt_of_lt_of_le (by decide : 0<2) (two_le_qK (K:=K)))
  have S0 : 0< movingSingular h := (by norm_num : (0:ℝ)<1/9).trans_le (movingSingular_ge_ninth ha.2.2)
  exact mul_pos (pow_pos q0 _) S0

set_option maxHeartbeats 4000000 in
def CaseOneEstimate (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C : ℝ, 0≤ C ∧ ∀ x : ℝ, 20000< x → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      |movingGatedBracket n h (lightActualCollar x n) (fixedGammaUnnormalized n)| /
        s86MovingScale n h ≤ C*smoothCollarRate x

set_option maxHeartbeats 4000000 in
def DivisorShellEstimate (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000< x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      |divisorShell x n h|/s86MovingScale n h ≤ ε

set_option maxHeartbeats 4000000 in
theorem caseTwo_at_smooth_rate :
    ∃ C : ℝ, 0≤ C ∧ ∀ x : ℝ, 20000< x → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
        |movingGatedBracket n h (heavyActualCollar (1/x) n) (fixedGammaUnnormalized n)| /
          s86MovingScale n h ≤ C*smoothCollarRate x := by
  obtain ⟨C,c0,HC⟩ := s86_caseTwo_signed_uniform (K:=K)
  refine ⟨C*expAbsorptionConst,mul_nonneg c0.le expAbsorptionConst_pos.le,?_⟩
  intro x hx
  have h2 : 2≤ x := (by norm_num : (2:ℝ)≤20000).trans hx.le
  have h1 : 1≤ x := (by norm_num : (1:ℝ)≤2).trans h2
  have xp : 0< x := lt_of_lt_of_le zero_lt_one h1
  have d1 : 1/x≤1 := (div_le_iff₀ xp).mpr (by simpa only [one_mul] using h1)
  filter_upwards [HC (1/x) (one_div_pos.mpr xp) d1] with n H
  intro h hh
  exact (H h hh).trans ((mul_le_mul_of_nonneg_left (exp_absorb h2) c0.le).trans_eq (by ring))

set_option maxHeartbeats 4000000 in
theorem normalized_splice_bound {x : ℝ} {n : ℕ} (hn : 0< n) {h : K[X]}
    (ha : MovingPrimePower.Admissible n h) :
    dist (MovingPrimePower.gated n h / s86MovingScale n h)
      (s86MovingCompact x n h / s86MovingScale n h) ≤
      2*(|movingGatedBracket n h (lightActualCollar x n) (fixedGammaUnnormalized n)|/s86MovingScale n h +
        |movingGatedBracket n h (heavyActualCollar (1/x) n) (fixedGammaUnnormalized n)|/s86MovingScale n h) +
      |divisorShell x n h|/s86MovingScale n h := by
  let S := s86MovingScale n h
  let B := movingGatedBracket n h
  let G := fixedGammaUnnormalized (K:=K) n
  let L := B (lightActualCollar x n) G
  let H := B (heavyActualCollar (1/x) n) G
  let R := divisorShell x n h
  have sp : 0< S := scale_pos ha
  rw [Real.dist_eq,←sub_div,actual_splice x hn ha.2.1,actual_light_heavy x n h,
    abs_div,abs_of_pos sp]
  change |-2*(L+H)+R|/S ≤ 2*(|L|/S+|H|/S)+|R|/S
  have A := abs_add_le (-2*(L+H)) R
  have Bnd := abs_add_le L H
  rw [abs_mul,show |(-2:ℝ)|=2 by norm_num] at A
  have num : |-2*(L+H)+R| ≤ 2*(|L|+|H|)+|R| :=
    A.trans (add_le_add (mul_le_mul_of_nonneg_left Bnd (by norm_num)) (le_refl _))
  calc
    _ ≤ (2*(|L|+|H|)+|R|)/S := div_le_div_of_nonneg_right num sp.le
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem uniform_actual_collar (HC : CaseOneEstimate K) (HS : DivisorShellEstimate K) :
    ∃ C : ℝ, 0< C ∧ ∀ x : ℝ, 20000< x → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
        dist (MovingPrimePower.gated n h / s86MovingScale n h)
          (s86MovingCompact x n h / s86MovingScale n h) ≤ C*smoothCollarRate x := by
  obtain ⟨C1,c1,H1⟩ := HC
  obtain ⟨C2,c2,H2⟩ := caseTwo_at_smooth_rate (K:=K)
  refine ⟨2*(C1+C2)+1,by positivity,?_⟩
  intro x hx
  have pr : 0< smoothCollarRate x := rate_pos ((by norm_num : (1:ℝ)<20000).trans hx)
  filter_upwards [H1 x hx,H2 x hx,HS x hx _ pr,eventually_ge_atTop (1:ℕ)] with n Hn1 Hn2 HnR hn
  intro h ha
  apply (normalized_splice_bound (x:=x) hn ha).trans
  have H1' := Hn1 h ha
  have H2' := Hn2 h ha
  have HR' := HnR h ha
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add H1' H2') (by norm_num)) HR').trans_eq
  ring

set_option maxHeartbeats 4000000 in
theorem moving_estimates_of_splice
    (compact : ∀ x : ℝ, 20000< x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
        dist (s86MovingCompact x n h / s86MovingScale n h) 1 < ε)
    (HC : CaseOneEstimate K) (HS : DivisorShellEstimate K) : S86MovingEstimates K := by
  obtain ⟨C,_,H⟩ := uniform_actual_collar HC HS
  exact ⟨compact,⟨C,H⟩⟩

end
end SuperPolyChar2.Part63.S94Splice

end Part63S94SpliceLimit

-- Adapted for this bundle from SuperPolyChar2.Part63S94SpliceCaseOne. See entry for licenses and changes.
section Part63S94SpliceCaseOne
namespace SuperPolyChar2.Part63.S94Splice
open Polynomial Finset Filter Part46f Part46h1 Part36b1b
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open S86CaseTwo
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
theorem smoothPart_eq_cofactor {y : ℝ} {F : K[X]} (fm : F.Monic)
    (Hs : S86.CaseOne.Simple ⌈y⌉₊ F) :
    smoothPart y F = S86.CaseOne.cofactor ⌈y⌉₊ F := by
  let R := S86.CaseOne.rough ⌈y⌉₊ F
  have rM : (∏ P∈ R,P).Monic := monic_prod_of_monic _ _ (fun _ h =>
    (S86.CaseOne.rough_properties fm h).1)
  have r1 (P : K[X]) (hP : P∈ R) : multK F P=1 := by
    have m := S86.CaseOne.rough_properties fm hP
    have ip := m.2.1.prime
    have hP' := (mem_filter.mp hP).1
    have p := multK_pos_of_mem_irredSuppK hP'
    have h : ¬ 2≤ multK F P := fun t =>
      Hs P hP ((pow_dvd_iff_multK_le m.1 ip fm.ne_zero 2).mpr t)
    omega
  have R_eq : R = (irredSuppK F).filter (fun P => ¬ (P.natDegree:ℝ)< y) := by
    ext P
    simp only [R,S86.CaseOne.rough,mem_filter,Nat.ceil_le,not_lt]
  apply mul_right_cancel₀ rM.ne_zero
  rw [show S86.CaseOne.cofactor ⌈y⌉₊ F * (∏ P∈ R,P)=F from S86.CaseOne.split _ fm]
  calc
    _ = smoothPart y F*(∏ P∈ R,P^multK F P) := by
      congr 1
      apply prod_congr rfl
      intro Q hQ
      rw [r1 Q hQ,pow_one]
    _ = _ := by
      rw [R_eq, smoothPart, smoothSupport, prod_filter_mul_prod_filter_not]
      exact (monic_eq_prod_irredSuppK fm).symm

variable [Fintype K]
noncomputable local instance localFinite50x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private theorem entry_cap {x : ℝ} (hx : 20000< x) {n : ℕ} (hn : 0< n)
    {h F : K[X]} (fM : F.Monic) (fd : F.natDegree=n) :
    S86.CaseOne.entry x n h (fun G => |fixedGammaUnnormalized n G|) F ≤
      (n:ℝ)^2 * supBound collarSchwartz * supBound spliceSchwartz *
        ((monicDivisorsK F).card*(monicDivisorsK (F+h)).card) := by
  have xp : 0< x := (by norm_num : (0:ℝ)<20000).trans hx
  have x1 : 1≤ x := (by norm_num : (1:ℝ)≤20000).trans hx.le
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have d1 : 1/x≤1 := (div_le_iff₀ xp).mpr (by simpa only [one_mul] using x1)
  have E := normalized_collar_abs hn fM fd (one_div_pos.mpr xp)
  rw [one_div_one_div, abs_div,abs_of_pos hn'] at E
  have f1 := schwartzMu_divisor_bound collarSchwartz ((1/x)*n) (n/2) F
  have f2 := schwartzMu_divisor_bound spliceSchwartz n 0 (F+h)
  have fcap : |movingSmoothCollar n (s86SmoothDegreeWeight x n) F| ≤
      (n:ℝ)*supBound collarSchwartz*(monicDivisorsK F).card := by
    have H := (mul_le_of_le_one_left (norm_nonneg _) d1).trans f1
    calc
      _ ≤ supBound collarSchwartz*(monicDivisorsK F).card*(n:ℝ) :=
        (div_le_iff₀ hn').mp (E.trans_le H)
      _ = _ := by ring
  have gcap : |fixedGammaUnnormalized n (F+h)| ≤
      (n:ℝ)*supBound spliceSchwartz*(monicDivisorsK (F+h)).card := by
    rw [fixedGammaUnnormalized,abs_mul,abs_of_pos hn',fixedGamma_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left f2 hn'.le
  calc
    _ ≤ ((n:ℝ)*supBound collarSchwartz*(monicDivisorsK F).card) *
      ((n:ℝ)*supBound spliceSchwartz*(monicDivisorsK (F+h)).card) := by
      unfold S86.CaseOne.entry
      exact mul_le_mul fcap gcap (abs_nonneg _) (mul_nonneg (mul_nonneg hn'.le (supBound_nonneg _)) (Nat.cast_nonneg _))
    _ = _ := by ring

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem light_case_family_exception {x : ℝ} (hx : 20000< x) :
    ∃ D : ℝ, 0≤ D ∧ ∀ (n : ℕ) (h : K[X]), 0< n → MovingPrimePower.Admissible n h →
      |movingGatedBracket n h (lightActualCollar x n) (fixedGammaUnnormalized n)| / s86MovingScale n h ≤
      (∑ F∈ S86.CaseOne.family x n h, S86.CaseOne.entry x n h (fun G => |fixedGammaUnnormalized n G|) F) /
         s86MovingScale n h + D*(n:ℝ)^2*(qK K:ℝ)^(-(1/x)*n/4:ℝ) := by
  let δ := 1/x
  let A := supBound collarSchwartz
  let B := supBound spliceSchwartz
  have xp : 0< x := (by norm_num : (0:ℝ)<20000).trans hx
  have dp : 0<δ := one_div_pos.mpr xp
  have A0 : 0≤ A := supBound_nonneg _
  have B0 : 0≤ B := supBound_nonneg _
  obtain ⟨D,D0,ED⟩ := actual_exceptional_divisor_pair (K:=K) dp
  refine ⟨9*A*B*D,by positivity,?_⟩
  intro n h hn ha
  let S := s86MovingScale n h
  let σ := movingSingular h
  let q : ℝ := qK K
  let E := sqfullExceptional (K:=K) δ n
  let P := S86.CaseOne.family x n h
  let T := fun F : K[X] => S86.CaseOne.entry x n h (fun G => |fixedGammaUnnormalized n G|) F
  let τ := fun F : MonicDegK K n =>
    ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card
  let L := fun F : MonicDegK K n => |if IsCoprime h F.val then
    lightActualCollar x n F.val * fixedGammaUnnormalized n (F.val+h) else 0|
  let C := (n:ℝ)^2*A*B
  have P0 (F : K[X]) : 0≤ T F := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have T0 (F : MonicDegK K n) : 0≤ C*τ F := by unfold C τ; positivity
  have row (F : MonicDegK K n) :
      L F ≤ (if F.val∈ P then T F.val else 0) + (if F∈ E then C*τ F else 0) := by
    have t1 : 0≤(if F.val∈ P then T F.val else 0) := by split; exact P0 _; exact le_refl _
    have t2 : 0≤(if F∈ E then C*τ F else 0) := by split <;> positivity
    by_cases g : IsCoprime h F.val
    · by_cases s : (2:ℝ)/5*n < ((smoothPart (δ*n) F.val).natDegree:ℝ)
      · have z : L F=0 := by simp [L,g,lightActualCollar,show 1/x=δ by rfl,s]
        rw [z]
        exact add_nonneg t1 t2
      · have eq : L F = T F.val := by
          simp [L,T,g,lightActualCollar,show 1/x=δ by rfl,s,S86.CaseOne.entry,abs_mul]
        rw [eq]
        by_cases ss : S86.CaseOne.Simple ⌈(n:ℝ)/x⌉₊ F.val
        · have ff : F.val∈ P := by
            apply mem_filter.mpr
            refine ⟨mem_monic_layer.mpr F.prop,g,ss,?_⟩
            have id : (n:ℝ)/x = δ*n := by unfold δ; ring
            have ES : smoothPart (δ*n) F.val = S86.CaseOne.cofactor ⌈(n:ℝ)/x⌉₊ F.val := by
              rw [←id]
              exact smoothPart_eq_cofactor F.prop.1 ss
            have small : (5:ℝ)*(S86.CaseOne.cofactor ⌈(n:ℝ)/x⌉₊ F.val).natDegree ≤ 2*n := by
              rw [←ES]
              linarith only [le_of_not_gt s]
            exact_mod_cast small
          rw [ite_eq_left ff]
          exact le_add_of_nonneg_right t2
        · have fe : F∈ E := by
            by_contra ff
            apply ss
            intro p hp hdiv
            have pro := S86.CaseOne.rough_properties F.prop.1 hp
            have pr := pro.2.1.prime
            have pp : δ*n≤ p.natDegree := by
              rw [show δ*(n:ℝ)=(n:ℝ)/x by unfold δ; ring]
              exact Nat.ceil_le.mp pro.2.2.2
            have er := rough_repeat_exceptional F.prop.1.ne_zero pro.1 pr hdiv
              (mul_pos dp (by positivity)) pp
            exact ff (mem_filter.mpr ⟨mem_univ _,er⟩)
          rw [ite_eq_left fe]
          have hcap : T F.val≤ C*τ F := entry_cap hx hn F.prop.1 F.prop.2
          exact hcap.trans (le_add_of_nonneg_left t1)
    · have z : L F=0 := by simp [L,g]
      rw [z]
      exact add_nonneg t1 t2
  have sumGood : (∑ F : MonicDegK K n, if F.val∈ P then T F.val else 0) = ∑ F∈ P,T F := by
    rw [←sum_filter]
    apply sum_bij (fun F _ => F.val)
    · intro F t
      exact (mem_filter.mp t).2
    · intro F _ G _ eq
      exact Subtype.ext eq
    · intro F t
      have fm := (mem_filter.mp t).1
      refine ⟨⟨F,mem_monic_layer.mp fm⟩,mem_filter.mpr ⟨mem_univ _,t⟩,rfl⟩
    · intros
      rfl
  have sumExc : (∑ F : MonicDegK K n, if F∈ E then C*τ F else 0) = C*∑ F∈ E,τ F := by
    rw [←sum_filter]
    have e : (univ.filter fun F : MonicDegK K n => F∈ E)=E := by ext F; simp
    rw [e,←mul_sum]
  have mass := sum_le_sum (s:=univ) (fun F _=> row F)
  rw [sum_add_distrib,sumGood,sumExc] at mass
  have triangle : |movingGatedBracket n h (lightActualCollar x n) (fixedGammaUnnormalized n)| ≤
      (∑ F∈ P,T F)+C*∑ F∈ E,τ F := by
    unfold movingGatedBracket
    exact (abs_sum_le_sum_abs _ _).trans mass
  have Sp : 0< S := scale_pos ha
  have sig : (1:ℝ)/9≤σ := movingSingular_ge_ninth ha.2.2
  have sig0 : 0<σ := (by norm_num : (0:ℝ)<1/9).trans_le sig
  have qt : (∑ F∈ E,τ F)/q^n≤ D*q^(-δ*n/4:ℝ) := ED n h ha.2.1
  have et : ((∑ F∈ E,τ F)/q^n)/σ≤9*D*q^(-δ*n/4:ℝ) := by
    apply (div_le_iff₀ sig0).mpr
    apply qt.trans
    have m : 1≤9*σ := by linarith only [sig]
    calc
      _ = (D*q^(-δ*n/4:ℝ))*1 := by ring
      _ ≤ (D*q^(-δ*n/4:ℝ))*(9*σ) :=
        mul_le_mul_of_nonneg_left m (by unfold q; positivity)
      _ = _ := by ring
  change _/S ≤ (∑ F∈ P,T F)/S + (9*A*B*D)*(n:ℝ)^2*q^(-δ*n/4:ℝ)
  calc
    _ ≤ ((∑ F∈ P,T F)+C*∑ F∈ E,τ F)/S := div_le_div_of_nonneg_right triangle Sp.le
    _ = (∑ F∈ P,T F)/S+C*((∑ F∈ E,τ F)/q^n/σ) := by
      unfold S s86MovingScale
      change ((∑ F∈ P,T F)+C*∑ F∈ E,τ F)/(q^n*σ) = _
      ring
    _ ≤ _ := by
      apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left et (by unfold C; positivity))).trans_eq
      unfold C
      ring

set_option maxHeartbeats 4000000 in
def TupleFamilyEstimate (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C : ℝ, 0≤ C ∧ ∀ x : ℝ, 20000< x → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      (∑ F∈ S86.CaseOne.family x n h, S86.CaseOne.entry x n h
        (fun G => |fixedGammaUnnormalized n G|) F) ≤ s86MovingScale n h*(C*smoothCollarRate x)

set_option maxHeartbeats 4000000 in
theorem caseOne_of_tupleFamily (HT : TupleFamilyEstimate K) : CaseOneEstimate K := by
  obtain ⟨C,c0,HC⟩ := HT
  refine ⟨C+1,by positivity,?_⟩
  intro x hx
  have xp : 0< x := (by norm_num : (0:ℝ)<20000).trans hx
  have J : 0< smoothCollarRate x := rate_pos ((by norm_num : (1:ℝ)<20000).trans hx)
  obtain ⟨D,_,ED⟩ := light_case_family_exception (K:=K) hx
  have lim := exceptional_decay (K:=K) D (one_div_pos.mpr xp)
  have small := (tendsto_order.1 lim).2 (smoothCollarRate x) J
  filter_upwards [HC x hx,small,eventually_ge_atTop (1:ℕ)] with n H e n1
  intro h ha
  apply (ED n h n1 ha).trans
  have lb : (∑ F∈ S86.CaseOne.family x n h, S86.CaseOne.entry x n h
      (fun G => |fixedGammaUnnormalized n G|) F) / s86MovingScale n h ≤ C*smoothCollarRate x :=
    (div_le_iff₀ (scale_pos ha)).mpr (by rw [mul_comm (C*smoothCollarRate x)]; exact H h ha)
  exact (add_le_add lb e.le).trans_eq (by ring)

end
end SuperPolyChar2.Part63.S94Splice

end Part63S94SpliceCaseOne

-- Adapted for this bundle from SuperPolyChar2.Part63S94Ch2Smooth. See entry for licenses and changes.
section Part63S94Ch2Smooth
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem s94_baseField_dirichlet_trace {M : K[X]} (hm : M.Monic) (hp : 0 < M.natDegree)
    (χ : Part47c.PolynomialCharacter M) (hnp : ¬ χ.IsPrincipal) {j : ℕ} (hj : 0 < j) :
    ‖χ.eulerTrace j‖ ≤ ((M.natDegree : ℝ)-1) * (Real.sqrt (qK K))^j := by
  obtain ⟨d,a,hd,hf,ha⟩ := (weil1948Inputs_charTwo K).nonprincipal hm hp χ hnp
  rw [Part47i.hasEulerTraceIdentity hm χ hnp d a hf j hj, norm_neg]
  calc
    _ ≤ ∑ _ : Fin d, (Real.sqrt (qK K))^j :=
      (norm_sum_le ..).trans (sum_le_sum (fun i _ => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (ha i) _))
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr (by exact_mod_cast hd))
        (by positivity)

end
end SuperPolyChar2.Part63

namespace SuperPolyChar2.Part63

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part46h1 Part46l4
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem s94_baseField_mangoldt_AP {M a : K[X]} (hm : M.Monic) (hdeg : 0 < M.natDegree)
    (ha : IsCoprime a M) {n : ℕ} (hn : 0 < n) :
    |(∑ P ∈ monics K n, if M ∣ P-a then movingLambda P else 0) -
      (qK K : ℝ)^n / (Nat.card (AdjoinRoot M)ˣ : ℝ)| ≤
        (∑ d ∈ range (M.natDegree+1), 2*(d:ℝ)*(Iq K d:ℝ)) +
          (M.natDegree:ℝ) * (Real.sqrt (qK K))^n := by
  classical
  let : Fintype (AdjoinRoot M) := residueFintype hm
  let C := MulChar (AdjoinRoot M) ℂ
  let : Fintype C := Fintype.ofFinite _
  let : NeZero (Monoid.exponent (AdjoinRoot M)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let T (χ : C) := (liftCharacter M χ).eulerTrace n
  let u := ((unit_mk_iff M a).mpr ha).unit
  let w (χ : C) := χ (↑(u⁻¹) : AdjoinRoot M)
  let N := Nat.card (AdjoinRoot M)ˣ
  let P₀ := (qK K : ℂ)^n
  let B₀ : ℝ := ∑ d ∈ range (M.natDegree+1), 2*(d:ℝ)*(Iq K d:ℝ)
  let B := B₀ + (M.natDegree:ℝ) * (Real.sqrt (qK K))^n
  let L := ∑ P ∈ monics K n, if M ∣ P-a then movingLambda P else 0
  let R (χ : C) := T χ - (if χ=1 then P₀ else 0)
  have ht (χ : C) : T χ =
      ∑ P ∈ monics K n, χ (AdjoinRoot.mk M P) * (movingLambda P : ℂ) := by
    unfold T
    rw [← Part52PrimeVaughan.primePowerWeight_trace, Part47j.weightedCoeff]
    apply sum_congr rfl
    intro P hp
    change χ (AdjoinRoot.mk M P) * _ = χ (AdjoinRoot.mk M P) * _
    rw [movingLambda, Complex.ofReal_intCast, Part53AdditiveVaughanArithmetic.mangoldt,
      (mem_monic_layer.mp hp).2]
  have hsum : (∑ χ : C, w χ * T χ) = (N:ℂ) * (L:ℂ) := by
    simp_rw [ht, mul_sum, ← mul_assoc]
    rw [sum_comm]
    have hc (P : K[X]) : (∑ χ : C, w χ * χ (AdjoinRoot.mk M P)) =
        if M ∣ P-a then (N:ℂ) else 0 := class_fourier ha P
    simp_rw [← sum_mul, hc]
    rw [Complex.ofReal_sum, mul_sum]
    apply sum_congr rfl
    intro P _
    by_cases h : M ∣ P-a <;> simp [h]
  have hw (χ : C) : ‖w χ‖ = 1 :=
    Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity (u⁻¹))
  have hw₀ : w 1 = 1 := MulChar.one_apply (u⁻¹).isUnit
  have hbase : ‖T 1 - P₀‖ ≤ B₀ := by
    apply Part46l.principal_trace_error hm.ne_zero (liftCharacter M 1) _ hn
    intro f hf
    exact MulChar.one_apply ((unit_mk_iff M f).mpr hf)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hTr (χ : C) : ‖R χ‖ ≤ B := by
    by_cases hχ : χ=1
    · subst χ
      dsimp only [R]
      rw [ite_eq_left rfl]
      exact hbase.trans (le_add_of_nonneg_right (by positivity))
    · dsimp only [R]
      rw [ite_eq_right hχ, sub_zero]
      apply (s94_baseField_dirichlet_trace hm hdeg (liftCharacter M χ)
        (lifted_nonprincipal hχ) hn).trans
      exact (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)).trans
        (le_add_of_nonneg_left hB₀)
  have hprin : (∑ χ : C, w χ * (if χ=1 then P₀ else 0)) = P₀ := by
    rw [sum_eq_single 1]
    · rw [hw₀, ite_eq_left rfl, one_mul]
    · intro χ _ hχ
      rw [ite_eq_right hχ, mul_zero]
    · simp
  have hs : (∑ χ : C, w χ * R χ) = (N:ℂ) * (L:ℂ) - P₀ := by
    simp only [R, mul_sub, sum_sub_distrib, hsum, hprin]
  have hc : Fintype.card C = N := by
    rw [← Nat.card_eq_fintype_card]
    exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity (AdjoinRoot M) ℂ
  have hnorm : ‖(N:ℂ) * (L:ℂ) - P₀‖ ≤ (N:ℝ)*B := by
    rw [← hs]
    calc
      _ ≤ ∑ χ : C, ‖w χ * R χ‖ := norm_sum_le ..
      _ ≤ ∑ _χ : C, B := sum_le_sum fun χ _ => by
        rw [norm_mul, hw, one_mul]
        exact hTr χ
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hc]
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.card_pos (α := (AdjoinRoot M)ˣ)
  have hNz : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : (N:ℂ) * (L:ℂ) - P₀ = (N:ℂ) * ((L:ℂ) - P₀ / (N:ℂ)) := by
    rw [mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ hNz]
  rw [e, norm_mul, Complex.norm_natCast] at hnorm
  have H := le_of_mul_le_mul_left hnorm hN
  change ‖L - (qK K : ℝ)^n/(N:ℝ)‖ ≤ B
  rw [← Complex.norm_real]
  simpa only [P₀, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast] using H

set_option maxHeartbeats 4000000 in
theorem s94_baseField_mangoldt_AP_half {M a : K[X]} (hm : M.Monic) (hdeg : 0 < M.natDegree)
    (ha : IsCoprime a M) {n : ℕ} (hn : 0 < n) (hhalf : 2*M.natDegree ≤ n) :
    |(∑ P ∈ monics K n, if M ∣ P-a then movingLambda P else 0) -
      (qK K : ℝ)^n / (Nat.card (AdjoinRoot M)ˣ : ℝ)| ≤
        (3*(M.natDegree:ℝ)+2) * (Real.sqrt (qK K))^n := by
  apply (s94_baseField_mangoldt_AP hm hdeg ha hn).trans
  have hq : 1 ≤ (qK K : ℝ) := by linarith [qK_cast_ge_two (K := K)]
  have hr : 1 ≤ Real.sqrt (qK K) := Real.one_le_sqrt.mpr hq
  have hrows :
      (∑ d ∈ range (M.natDegree+1), 2*(d:ℝ)*(Iq K d:ℝ)) ≤
        2*((M.natDegree:ℝ)+1) * (Real.sqrt (qK K))^n := by
    calc
      _ ≤ ∑ _d ∈ range (M.natDegree+1), 2 * (Real.sqrt (qK K))^n := by
        refine sum_le_sum fun d hd => ?_
        have hd' : d ≤ M.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hd)
        have hp : (d:ℝ)*(Iq K d:ℝ) ≤ (qK K : ℝ)^d := by
          by_cases h : d=0
          · simp [h]
          · exact_mod_cast (Iq_upper_bound (K := K) (Nat.pos_of_ne_zero h))
        have hs : (qK K : ℝ)^d ≤ (Real.sqrt (qK K))^n := by
          calc
            _ = (Real.sqrt (qK K))^(2*d) := by rw [pow_mul, Real.sq_sqrt (by positivity)]
            _ ≤ _ := pow_le_pow_right₀ hr (by omega)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hp.trans hs) (by norm_num)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  calc
    _ ≤ 2*((M.natDegree:ℝ)+1) * (Real.sqrt (qK K))^n +
        (M.natDegree:ℝ) * (Real.sqrt (qK K))^n := add_le_add hrows le_rfl
    _ = (3*(M.natDegree:ℝ)+2) * (Real.sqrt (qK K))^n := by ring

set_option maxHeartbeats 4000000 in
theorem s94_baseField_mangoldt_modone {n : ℕ} (hn : 0 < n) :
    (∑ P ∈ monics K n, movingLambda P) = (qK K : ℝ)^n := by
  let χ : Part47c.PolynomialCharacter (1 : K[X]) :=
    { value := 1
      periodic := fun _ _ _ => rfl
      norm_eq := fun P => by
        have hc : IsCoprime P (1:K[X]) := ⟨0,1,by simp⟩
        simp [hc] }
  have H : χ.eulerTrace n = (qK K:ℂ)^n := by
    unfold Part47c.PolynomialCharacter.eulerTrace
    simp only [χ, MonoidHom.one_apply, one_pow, mul_one, sum_const, nsmul_eq_mul]
    change (∑ d ∈ n.divisors, (Iq K d : ℂ) * d) = _
    exact_mod_cast (by simpa only [mul_comm] using sum_divisors_mul_Iq_eq_pow (K := K) n hn :
      ∑ d ∈ n.divisors, Iq K d * d = qK K ^ n)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast, ← H,
    ← Part52PrimeVaughan.primePowerWeight_trace, Part47j.weightedCoeff]
  apply sum_congr rfl
  intro P hp
  rw [movingLambda, Complex.ofReal_intCast, Part53AdditiveVaughanArithmetic.mangoldt,
    (mem_monic_layer.mp hp).2]
  change _ = 1 * _
  rw [one_mul]

end
end SuperPolyChar2.Part63

namespace SuperPolyChar2.Part63

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part46h1 Part47e
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite50x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite50x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def ch2APraw (n : ℕ) (h M : K[X]) : ℝ :=
  ∑ G ∈ monics K n, if M ∣ G-h then movingLambda G else 0

set_option maxHeartbeats 4000000 in
def ch2APgated (n : ℕ) (h M : K[X]) : ℝ :=
  ∑ G ∈ monics K n, if IsCoprime h G ∧ M ∣ G-h then movingLambda G else 0

set_option maxHeartbeats 4000000 in
theorem ch2_gate_loss {h M : K[X]} (hh : h ≠ 0) (n : ℕ) :
    0 ≤ ch2APraw n h M - ch2APgated n h M ∧
    ch2APraw n h M - ch2APgated n h M ≤ h.natDegree := by
  let phase (G : K[X]) : ℝ := if M ∣ G-h ∧ ¬ IsCoprime h G then 1 else 0
  have e : ch2APraw n h M - ch2APgated n h M =
      ∑ G ∈ monics K n, (Part53AdditiveVaughanArithmetic.mangoldt G : ℝ) * phase G := by
    unfold ch2APraw ch2APgated
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun G _ => ?_
    by_cases hD : M ∣ G-h <;> by_cases hC : IsCoprime h G <;>
      simp [phase, movingLambda, hD, hC]
  rw [e, GenericPowerTail.mangoldt_phase_prime_powers]
  constructor
  · exact sum_nonneg fun d _ => sum_nonneg fun P _ =>
      mul_nonneg (Nat.cast_nonneg _) (by dsimp only [phase]; positivity)
  · let S (d : ℕ) := (monicIrredFinsetK K d).filter (fun P => P ∣ h)
    let U := n.divisors.biUnion S
    have hs : Set.PairwiseDisjoint (↑n.divisors : Set ℕ) S := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro P hi hj
      have hpi := (mem_monicIrredFinsetK_iff.mp (mem_filter.mp hi).1).2.2
      have hpj := (mem_monicIrredFinsetK_iff.mp (mem_filter.mp hj).1).2.2
      exact hij (hpi.symm.trans hpj)
    have bd (P : K[X]) (hp : P ∈ U) : P.Monic ∧ Prime P ∧ P ∣ h := by
      obtain ⟨d,_,hpd⟩ := mem_biUnion.mp hp
      obtain ⟨hm,hi,_⟩ := mem_monicIrredFinsetK_iff.mp (mem_filter.mp hpd).1
      exact ⟨hm,hi.prime,(mem_filter.mp hpd).2⟩
    have div : (∏ P ∈ U, P) ∣ h :=
      (prod_monic_primes_dvd_iff_K (fun P hP => (bd P hP).1)
        (fun P hP => (bd P hP).2.1) h).mpr (fun P hP => (bd P hP).2.2)
    have hU : (∑ P ∈ U, P.natDegree) ≤ h.natDegree :=
      (natDegree_prod_of_monic U (fun P => P) (fun P hP => (bd P hP).1)).symm.le.trans
        (natDegree_le_of_dvd div hh)
    calc
      _ ≤ ∑ d ∈ n.divisors, ∑ P ∈ monicIrredFinsetK K d,
          if P ∣ h then (P.natDegree:ℝ) else 0 := by
        refine sum_le_sum fun d _ => sum_le_sum fun P hp => ?_
        obtain ⟨_,hP,hPd⟩ := mem_monicIrredFinsetK_iff.mp hp
        rw [hPd]
        by_cases hhP : P ∣ h
        · rw [ite_eq_left hhP]
          exact mul_le_of_le_one_right (by positivity) (by dsimp only [phase]; split <;> norm_num)
        · rw [ite_eq_right hhP]
          have hC : IsCoprime h (P^(n/d)) := (hP.coprime_iff_not_dvd.mpr hhP).symm.pow_right
          simp [phase, hC]
      _ = ∑ P ∈ U, (P.natDegree:ℝ) := by
        simp_rw [← Finset.sum_filter]
        exact (Finset.sum_biUnion hs).symm
      _ ≤ _ := by exact_mod_cast hU

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem ch2_gated_AP_bound {h D : K[X]} (hh : h ≠ 0)
    (hD : D.Monic) (hDh : IsCoprime D h) {n : ℕ} (hn : 0 < n)
    (hhalf : 2*D.natDegree ≤ n) :
    |ch2APgated n h D - (qK K:ℝ)^n / (residueUnitCount D : ℝ)| ≤
      (3*(D.natDegree:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree := by
  have hraw :
      |ch2APraw n h D - (qK K:ℝ)^n / (residueUnitCount D : ℝ)| ≤
        (3*(D.natDegree:ℝ)+2) * (Real.sqrt (qK K))^n := by
    by_cases hdeg : 0 < D.natDegree
    · rw [ch2APraw, Part46l5.residue_unit_count_eq_card_units hD]
      exact s94_baseField_mangoldt_AP_half hD hdeg hDh.symm hn hhalf
    · have h1 : D = 1 := eq_one_of_monic_natDegree_zero hD (by omega)
      subst D
      have hφ : residueUnitCount (1:K[X]) = 1 := by
        rw [residueUnitCount, filter_true_of_mem (fun _ _ => isCoprime_one_right), card_univ,
          card_degreeLTK, natDegree_one, pow_zero]
      rw [ch2APraw, show (∑ G ∈ monics K n, if (1:K[X]) ∣ G-h then movingLambda G else 0)
        = ∑ G ∈ monics K n, movingLambda G by simp, s94_baseField_mangoldt_modone hn,
        hφ, Nat.cast_one, div_one, sub_self, abs_zero]
      positivity
  have hgate := ch2_gate_loss (M := D) hh n
  have he : |ch2APgated n h D - ch2APraw n h D| ≤ h.natDegree := by
    rw [abs_sub_comm, abs_of_nonneg hgate.1]
    exact hgate.2
  exact (abs_sub_le _ _ _).trans ((add_le_add he hraw).trans_eq (add_comm _ _))

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem ch2_char2_sub_eq_add (a h : K[X]) : a-h = a+h := by
  have hh : h + h = 0 := CharTwo.add_self_eq_zero h
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right hh]

set_option maxHeartbeats 4000000 in
theorem ch2_single_row {h : K[X]} {n : ℕ} (D : K[X]) :
    movingGatedBracket n h movingLambda (fun F => if D ∣ F then 1 else 0) =
      if IsCoprime D h then ch2APgated n h D else 0 := by
  unfold movingGatedBracket ch2APgated
  rw [monics, sum_image Subtype.val_injective.injOn]
  simp only [ch2_char2_sub_eq_add, mul_ite, mul_one, mul_zero]
  split_ifs with hDh
  · apply sum_congr rfl
    intro G _
    by_cases hh : IsCoprime h G.val <;> simp [hh]
  · apply sum_eq_zero
    intro G _
    by_cases hh : IsCoprime h G.val
    · have hb : ¬ D ∣ G.val+h := by
        intro hd
        exact hDh (((shift_unit_self.mpr hh).of_isCoprime_of_dvd_right hd).symm)
      simp [hh,hb]
    · simp [hh]

set_option maxHeartbeats 4000000 in
theorem ch2_bracket_expansion {n : ℕ} {h : K[X]} (hd : h.degree < n) (w : ℕ → ℝ) :
    movingGatedBracket n h (movingSmoothDivisor n w) movingLambda =
      ∑ d ∈ range (n+1), w d * ∑ D ∈ monics K d,
        if IsCoprime D h then (muK D:ℝ) * ch2APgated n h D else 0 := by
  rw [movingGatedBracket_comm hd (movingSmoothDivisor n w)]
  unfold movingSmoothDivisor
  rw [movingGatedBracket_linear_right n hd]
  apply sum_congr rfl
  intro d _
  congr 1
  have he : movingMuRow d (K := K) = fun F => ∑ D ∈ monics K d, (muK D:ℝ) *
      (if D ∣ F then 1 else 0) := by
    funext F
    unfold movingMuRow
    simp only [mul_ite, mul_one, mul_zero]
  rw [he, movingGatedBracket_linear_right n hd]
  apply sum_congr rfl
  intro D _
  rw [ch2_single_row (h := h) D, mul_ite, mul_zero]

end
end SuperPolyChar2.Part63

namespace SuperPolyChar2.Part63

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part46h1 Part47e
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite50x6 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite50x7 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def ch2Coeff (h : K[X]) (d : ℕ) : ℝ :=
  ∑ D ∈ monics K d, if IsCoprime D h then (muK D:ℝ) / (residueUnitCount D:ℝ) else 0

set_option maxHeartbeats 4000000 in
def ch2Cum (h : K[X]) (d : ℕ) : ℝ := ∑ i ∈ range (d+1), ch2Coeff h i

set_option maxHeartbeats 4000000 in
theorem ch2_coeff_cum (h : K[X]) (d : ℕ) :
    EulerSummation.coeff (ch2Cum h) d = ch2Coeff h d := by
  cases d with
  | zero => simp [ch2Cum, EulerSummation.coeff]
  | succ d => rw [EulerSummation.coeff, ch2Cum, ch2Cum, sum_range_succ, add_sub_cancel_left]

set_option maxHeartbeats 4000000 in
theorem ch2_sbp (h : K[X]) (w : ℕ → ℝ) {N : ℕ} (hw : w N = 0) :
    (∑ d ∈ range N, w d * ch2Coeff h d) =
      ∑ d ∈ range N, EulerSummation.diff w d * ch2Cum h d := by
  simpa only [ch2_coeff_cum] using EulerSummation.sum_identity (ch2Cum h) w hw

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
def ch2Row (n : ℕ) (h : K[X]) (d : ℕ) : ℝ :=
  ∑ D ∈ monics K d, if IsCoprime D h then (muK D:ℝ) * ch2APgated n h D else 0

set_option maxHeartbeats 4000000 in
theorem ch2_row_error {n d : ℕ} (hn : 0 < n) (hhalf : 2*d ≤ n) {h : K[X]} (hh : h ≠ 0) :
    |ch2Row n h d - (qK K:ℝ)^n * ch2Coeff h d| ≤
      (qK K:ℝ)^d * ((3*(d:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree) := by
  unfold ch2Row ch2Coeff
  rw [mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  let B := (3*(d:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree
  calc
    _ ≤ ∑ _D ∈ monics K d, B := by
      apply sum_le_sum
      intro D hD
      by_cases hc : IsCoprime D h
      · simp only [hc, ite_true]
        rw [show (muK D:ℝ) * ch2APgated n h D -
            (qK K:ℝ)^n * ((muK D:ℝ)/(residueUnitCount D:ℝ)) =
            (muK D:ℝ) * (ch2APgated n h D -
              (qK K:ℝ)^n/(residueUnitCount D:ℝ)) by ring, abs_mul]
        have hmu : |(muK D : ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one D
        apply (mul_le_of_le_one_left (abs_nonneg _) hmu).trans
        obtain ⟨hm,hd⟩ := mem_monic_layer.mp hD
        simpa only [hd] using ch2_gated_AP_bound hh hm hc hn (hd.symm ▸ hhalf)
      · simp [hc]
        dsimp only [B]
        positivity
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, monics, card_image_of_injective _ Subtype.val_injective,
        card_univ, card_monicDegK, Nat.cast_pow]

set_option maxHeartbeats 4000000 in
theorem ch2_weighted_error {n : ℕ} (hn : 0 < n) {h : K[X]} (hh : h ≠ 0)
    (hd : h.degree < n) (w : ℕ → ℝ) (hs : ∀ d, w d ≠ 0 → 2*d ≤ n) :
    |movingGatedBracket n h (movingSmoothDivisor n w) movingLambda -
      (qK K:ℝ)^n * ∑ d ∈ range (n+1), w d * ch2Coeff h d| ≤
      ∑ d ∈ range (n+1), |w d| * ((qK K:ℝ)^d *
        ((3*(d:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree)) := by
  rw [ch2_bracket_expansion hd w, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro d _
  by_cases hw : w d = 0
  · simp [hw]
  · change |w d * ch2Row n h d - (qK K:ℝ)^n * (w d * ch2Coeff h d)| ≤ _
    rw [show w d * ch2Row n h d - (qK K:ℝ)^n * (w d * ch2Coeff h d) =
      w d * (ch2Row n h d - (qK K:ℝ)^n * ch2Coeff h d) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (ch2_row_error hn (hs d hw) hh) (abs_nonneg _)

set_option maxHeartbeats 4000000 in
theorem ch2_weighted_cutoff_error {n k : ℕ} (hn : 0 < n)
    (hk : 2*k ≤ n) {h : K[X]} (hh : h ≠ 0) (hd : h.degree < n)
    (w : ℕ → ℝ) (hz : ∀ d, k < d → w d = 0)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ d, |w d| ≤ W) :
    |movingGatedBracket n h (movingSmoothDivisor n w) movingLambda -
      (qK K:ℝ)^n * ∑ d ∈ range (n+1), w d * ch2Coeff h d| ≤
      ((k:ℝ)+1) * W * (qK K:ℝ)^k *
        ((3*(k:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree) := by
  apply (ch2_weighted_error hn hh hd w (fun d hd => by
    have hdk : d ≤ k := Nat.le_of_not_gt fun hbad => hd (hz d hbad)
    omega)).trans
  have hs : range (k+1) ⊆ range (n+1) := range_mono (by omega)
  have ht : (∑ d ∈ range (n+1), |w d| * ((qK K:ℝ)^d *
      ((3*(d:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree))) =
        ∑ d ∈ range (k+1), |w d| * ((qK K:ℝ)^d *
          ((3*(d:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree)) :=
    (sum_subset hs (fun i _ hi => by
      have hik : k < i := by have hn' := not_lt.mp (mem_range.not.mp hi); omega
      simp only [hz i hik, abs_zero, zero_mul])).symm
  have hq : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K := K)]
  rw [ht]
  calc
    _ ≤ ∑ _d ∈ range (k+1), W * ((qK K:ℝ)^k *
          ((3*(k:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree)) := by
      refine sum_le_sum fun d hdm => ?_
      have hdk : d ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hdm)
      have hdkr : (d:ℝ) ≤ k := by exact_mod_cast hdk
      refine mul_le_mul (hw d) ?_ (by positivity) hW
      exact mul_le_mul (pow_le_pow_right₀ hq hdk) (by gcongr) (by positivity) (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

end
end SuperPolyChar2.Part63

namespace SuperPolyChar2.Part63

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
def ch2SmoothCut (x : ℝ) (n : ℕ) : ℕ := ⌊(1/2-1/x)*(n:ℝ)⌋₊

set_option maxHeartbeats 4000000 in
theorem ch2_smooth_cut_spec {x : ℝ} (hx : 12 ≤ x) {n : ℕ} (hn : 0 < n) :
    2*ch2SmoothCut x n ≤ n ∧
    ∀ d, ch2SmoothCut x n < d → s86SmoothDegreeWeight x n d = 0 := by
  have hxp : 0 < x := by linarith
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  let t : ℝ := (1/2-1/x)*(n:ℝ)
  have hsmall : 1/x ≤ (1:ℝ)/2 := (div_le_iff₀ hxp).mpr (by linarith)
  have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hsmall) hnp.le
  have hk : (ch2SmoothCut x n:ℝ) ≤ t := Nat.floor_le ht
  have htn : t ≤ (n:ℝ)/2 := by
    calc
      _ ≤ (1/2:ℝ)*(n:ℝ) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hnp.le
      _ = _ := by ring
  refine ⟨by exact_mod_cast (show 2 * (ch2SmoothCut x n:ℝ) ≤ n by linarith), ?_⟩
  intro d hd
  have hdf : (ch2SmoothCut x n:ℝ)+1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd
  have hf : t < (ch2SmoothCut x n:ℝ)+1 := Nat.lt_floor_add_one t
  have hlt : 1/2 - 1/x < (d:ℝ)/n := (lt_div_iff₀ hnp).mpr (hf.trans_le hdf)
  apply s86SmoothDegreeWeight_zero_of_near
  exact ((lt_div_iff₀ hxp).mp (by linarith only [hlt] :
    1/2 - (d:ℝ)/n < 1/x)).le

set_option maxHeartbeats 4000000 in
theorem ch2_smooth_early_diff {x : ℝ} (hx : 12 ≤ x) {n : ℕ} (hn : 0 < n)
    {i : ℕ} (hi : i < n/3) :
    EulerSummation.diff (s86SmoothDegreeWeight x n) i = 1 := by
  have hnat : 3*(i+1) ≤ n := by
    have h := Nat.mul_div_le n 3
    omega
  have hreal : (3:ℝ)*(((i+1:ℕ):ℝ)) ≤ n := by exact_mod_cast hnat
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hratio : (((i+1:ℕ):ℝ))/(n:ℝ) ≤ 1/3 :=
    (div_le_iff₀ hnp).mpr (by linarith only [hreal])
  have hfar : 2 ≤ (1/2 - (((i+1:ℕ):ℝ))/(n:ℝ))*x := by
    calc
      _ ≤ (1/6:ℝ)*x := by linarith only [hx]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hratio]) (by linarith only [hx])
  exact s94_smooth_degree_linear_diff (by linarith only [hx]) (by omega) hfar

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
theorem ch2_smooth_sbp_tail {x : ℝ} (hx : 12 ≤ x) {n : ℕ} (hn : 0 < n)
    (h : K[X]) {R : ℝ} (hR : 1 ≤ R) :
    |(∑ d ∈ range (n+1), s86SmoothDegreeWeight x n d * ch2Coeff h d) -
      ∑ d ∈ range (n+1), ch2Cum h d| * R ^ (n/3) ≤
        ((n:ℝ)/2+1) * ∑ d ∈ range (n+1), |ch2Cum h d| * R^d := by
  let w := s86SmoothDegreeWeight x n
  have hterm : w (n+1) = 0 := by
    unfold w s86SmoothDegreeWeight halfWeight
    rw [max_eq_left (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]), zero_mul]
  rw [ch2_sbp h w hterm, ← sum_sub_distrib]
  have hR₀ : 0 ≤ R := (by norm_num : 0 ≤ (1:ℝ)).trans hR
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)).trans
  rw [sum_mul, mul_sum]
  apply sum_le_sum
  intro d _
  by_cases hd : d < n/3
  · rw [ch2_smooth_early_diff hx hn hd, one_mul, sub_self, abs_zero, zero_mul]
    positivity
  · have hd' : n/3 ≤ d := le_of_not_gt hd
    have hl : 0 ≤ EulerSummation.diff w d :=
      s94_smooth_degree_diff_nonneg (by linarith only [hx]) n d
    have hu : EulerSummation.diff w d ≤ (n:ℝ)/2 :=
      (sub_le_self _ (s94_smooth_weight_nonneg x n (d+1))).trans (s94_smooth_weight_le_half x n d)
    have ht : |EulerSummation.diff w d - 1| ≤ (n:ℝ)/2+1 := abs_le.mpr
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith only [hu]⟩
    rw [show EulerSummation.diff w d * ch2Cum h d - ch2Cum h d =
      (EulerSummation.diff w d - 1) * ch2Cum h d by ring, abs_mul, mul_assoc]
    exact mul_le_mul ht (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hd') (abs_nonneg _))
      (by positivity) (by positivity)

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem ch2_actual_to_euler {x : ℝ} (hx : 12 ≤ x) {n : ℕ} (hn : 0 < n)
    {h : K[X]} (hh : h ≠ 0) (hd : h.degree < n) {R : ℝ} (hR : 1 ≤ R) :
    let k := ch2SmoothCut x n
    |movingGatedBracket n h (movingSmoothDivisor n (s86SmoothDegreeWeight x n)) movingLambda /
        (qK K:ℝ)^n - ∑ d ∈ range (n+1), ch2Cum h d| ≤
       ((k:ℝ)+1) * ((n:ℝ)/2) * (qK K:ℝ)^k *
         ((3*(k:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree) / (qK K:ℝ)^n +
       (((n:ℝ)/2+1) * ∑ d ∈ range (n+1), |ch2Cum h d| * R^d) / R^(n/3) := by
  let k := ch2SmoothCut x n
  let w := s86SmoothDegreeWeight x n
  obtain ⟨hk,hz⟩ := ch2_smooth_cut_spec hx hn
  have hW (d : ℕ) : |w d| ≤ (n:ℝ)/2 := by
    rw [abs_of_nonneg (s94_smooth_weight_nonneg x n d)]
    exact s94_smooth_weight_le_half x n d
  have ha := ch2_weighted_cutoff_error hn hk hh hd w hz (show 0 ≤ (n:ℝ)/2 by positivity) hW
  have hq := pow_pos (qK_cast_pos (K := K)) n
  let qn := (qK K : ℝ)^n
  let A := movingGatedBracket n h (movingSmoothDivisor n w) movingLambda
  let B := ∑ d ∈ range (n+1), w d * ch2Coeff h d
  have he : A/qn - B = (A-qn*B)/qn := by
    rw [sub_div, mul_div_cancel_left₀ _ hq.ne']
  have ha' : |A/qn - B| ≤
      ((k:ℝ)+1) * ((n:ℝ)/2) * (qK K:ℝ)^k *
        ((3*(k:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree) / qn := by
    rw [he, abs_div, abs_of_pos hq]
    exact div_le_div_of_nonneg_right ha hq.le
  have hb := (le_div_iff₀ (pow_pos ((by norm_num : 0 < (1:ℝ)).trans_le hR) (n/3))).mpr
    (ch2_smooth_sbp_tail hx hn h hR)
  exact (abs_sub_le _ (∑ d ∈ range (n+1), w d * ch2Coeff h d) _).trans (add_le_add ha' hb)

end
end SuperPolyChar2.Part63

namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite50x8 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite50x9 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem s94_baseField_v5_centered_uniform {J : ℕ} (hJ : 0 < J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ d l v : ℕ, l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+1 = r+m ∧ d+l+(n-d-l) = n ∧
      r+2*m = n-d-l+1 ∧ r+(n-d-l) = 2*k+1 ∧
    ∀ (s Q h : K[X]), s.Monic → Q.Monic → Squarefree Q → IsCoprime Q h →
      h.degree < (n : WithBot ℕ) → Q.natDegree+2*s.natDegree = d → 2*s.natDegree ≤ z →
    ∃ row : CompactAxisRows K r k m,
      (∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val) ∧
        ∃ E : RayAxis Δ.val r →
            (degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K (n-d-l)),
          ∀ b i x y, Part32a.axisD b.val.1 (E b (i,x,y)).val = (row Δ b (i,x)).val) ∧
      (∑ Δ, ∑ i ∈ compactRetained s Q h l row Δ,
        ‖compactCenteredError s Q h row (witnessDegree J (d+r+v)) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^(r-1) * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J (d+r+v)) (s^2 * Q))^2) ≤ C₁ / (n:ℝ)^A :=
  compact_axis_centered_uniform (hayesSqrtRoots_charTwo K) hJ

end
end SuperPolyChar2.Part63

end Part63S94Ch2Smooth

-- Adapted for this bundle from SuperPolyChar2.Part64HayesTraceMass. See entry for licenses and changes.
section Part64HayesTraceMass
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part46h1 Part52PrimeVaughan Part53AdditiveVaughanArithmetic
open Part53RayEuler Part53RayPrime
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
theorem trace_mangoldt_nonneg (F : K[X]) : 0 ≤ mangoldt F := by
  unfold mangoldt primePowerWeight
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity

set_option maxHeartbeats 4000000 in
theorem mangoldt_complex_prime_powers (phase : K[X] → ℂ) (n : ℕ) :
    (∑ G ∈ monics K n, (mangoldt G : ℂ)*phase G) =
    ∑ d ∈ n.divisors, ∑ P ∈ monicIrredFinsetK K d, (d:ℂ)*phase (P^(n/d)) := by
  have he (G) (hg : G∈ monics K n) : G.natDegree=n := (mem_monic_layer.mp hg).2
  rw [sum_congr rfl (fun G hg => by rw [mangoldt,he G hg])]
  simp only [primePowerWeight,Int.cast_sum,sum_mul,Int.cast_ite,Int.cast_natCast,Int.cast_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  apply sum_congr rfl
  intro P hp
  obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
  let Q := P^(n/d)
  have qm : Q.Monic := pm.pow _
  have qd : Q.natDegree=n := by
    dsimp [Q]
    rw [pm.natDegree_pow,pd,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  change (∑ G ∈ monics K n, (if Q ∣ G then (d:ℂ) else 0)*phase G) = (d:ℂ)*phase Q
  rw [sum_eq_single Q]
  · simp
  · intro G hg hne
    have nd : ¬ Q ∣ G := by
      intro h
      exact hne (eq_of_monic_of_dvd_of_natDegree_le qm (mem_monic_layer.mp hg).1 h
        (by rw [he G hg,qd]))
    simp [nd]
  · intro h
    exact (h (mem_monic_layer.mpr ⟨qm,qd⟩)).elim

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem weight_pow (v : MonicWeight K) (P : K[X]) (hm : P.Monic) (e : ℕ) :
    v.value (P^e) (hm.pow e) = (v.value P hm)^e := by
  induction e with
  | zero => simpa using v.one
  | succ e ih =>
    have h := congrArg (fun z : {F : K[X] // F.Monic} => v.value z.1 z.2)
      (Subtype.ext (pow_succ P e) :
        (⟨P^(e+1),hm.pow (e+1)⟩ : {F : K[X] // F.Monic}) = ⟨P^e*P,(hm.pow e).mul hm⟩)
    exact h.trans ((v.mul (hm.pow e) hm).trans (by rw [ih, pow_succ]))

set_option maxHeartbeats 4000000 in
theorem monicWeight_trace_mangoldt (v : MonicWeight K) (n : ℕ) :
    v.trace n = ∑ G∈ monics K n, (mangoldt G:ℂ)*valueOnMonics v G := by
  rw [mangoldt_complex_prime_powers, MonicWeight.trace]
  refine sum_congr rfl (fun d _ => sum_congr rfl (fun P hp => ?_))
  have pm := (mem_monicIrredFinsetK.mp hp).1
  rw [dite_eq_left pm, valueOnMonics, dite_eq_left (pm.pow _), weight_pow v P pm]

set_option maxHeartbeats 4000000 in
theorem mangoldt_coeffTrace_transform {r : ℕ} (hr : 0< r) (f : K → ℂ) :
    (∑ F∈ monics K r, (mangoldt F:ℂ)*f (coeffTrace F)) =
      (qK K : ℂ)^(r-1) * ∑ a : K, f a := by
  rw [← sum_fiberwise_of_maps_to
    (fun F (_ : F∈ monics K r) => mem_univ (coeffTrace F))]
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  have hS : (∑ F∈ traceStratum K r a, (mangoldt F:ℂ)) = (qK K:ℂ)^(r-1) := by
    exact_mod_cast mangoldt_traceStratum hr a
  change (∑ F∈ traceStratum K r a, (mangoldt F:ℂ)*f (coeffTrace F)) = _
  rw [sum_congr rfl (fun F hF => by rw [(mem_traceStratum.mp hF).2.2]),
    ← sum_mul, hS]

set_option maxHeartbeats 4000000 in
theorem mangoldt_nonunit_phase_bound {D : K[X]} (hD : D ≠ 0) (r : ℕ)
    (phase : K[X] → ℂ) (hp : ∀ G, ‖phase G‖≤1) :
    ‖∑ G∈ monics K r, if IsCoprime G D then 0 else (mangoldt G:ℂ)*phase G‖ ≤ D.natDegree := by
  have gate := (Part63.ch2_gate_loss (M := (1:K[X])) hD r).2
  have e : (∑ G∈ monics K r, if IsCoprime G D then 0 else (mangoldt G:ℝ)) =
      Part63.ch2APraw r D 1 - Part63.ch2APgated r D 1 := by
    rw [Part63.ch2APraw, Part63.ch2APgated, ← sum_sub_distrib]
    apply sum_congr rfl
    intro G _
    by_cases hg : IsCoprime G D
    · have hu := hg.symm
      simp [Part63.movingLambda, hg, hu]
    · have hu : ¬ IsCoprime D G := fun h => hg h.symm
      simp [Part63.movingLambda, hg, hu]
  calc
    _ ≤ ∑ G∈ monics K r, if IsCoprime G D then 0 else (mangoldt G:ℝ) := by
      apply (norm_sum_le ..).trans
      apply sum_le_sum
      intro G _
      by_cases hg : IsCoprime G D
      · simp [hg]
      · rw [ite_eq_right hg, ite_eq_right hg, norm_mul, Complex.norm_intCast,
          abs_of_nonneg (by exact_mod_cast trace_mangoldt_nonneg G)]
        exact mul_le_of_le_one_right (by exact_mod_cast trace_mangoldt_nonneg G) (hp G)
    _ ≤ _ := e ▸ gate

end
end SuperPolyChar2.Part64

end Part64HayesTraceMass

