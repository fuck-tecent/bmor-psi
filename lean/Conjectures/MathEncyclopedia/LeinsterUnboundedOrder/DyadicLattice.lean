import Mathlib

namespace LeinsterLattice

set_option maxHeartbeats 0 in
abbrev Plane := ℚ × ℚ

set_option maxHeartbeats 0 in
def Dyadic (e : ℕ) (z : Plane) : Prop :=
  (∃ T : ℤ, z.1=(T : ℚ)/2^e) ∧ (∃ Y : ℤ, z.2=(Y : ℚ))

set_option maxHeartbeats 0 in
def base0 : Plane := (1/2,1)
set_option maxHeartbeats 0 in
def base1 : Plane := (5/4,3)

set_option maxHeartbeats 0 in
theorem base_representation (z : Plane) (hz : Dyadic 2 z) :
    ∃ a b : ℤ, z=(a : ℚ) • base0+(b : ℚ) • base1 := by
  rcases hz with ⟨⟨T,hT⟩,⟨Y,hY⟩⟩
  refine ⟨3*T-5*Y,2*Y-T,?_⟩
  apply Prod.ext
  · change z.1=((3*T-5*Y : ℤ) : ℚ)*(1/2)+((2*Y-T : ℤ) : ℚ)*(5/4)
    rw [hT]
    push_cast
    norm_num
    ring
  · change z.2=((3*T-5*Y : ℤ) : ℚ)*1+((2*Y-T : ℤ) : ℚ)*3
    rw [hY]
    push_cast
    ring

set_option maxHeartbeats 0 in
theorem round_residue (M r : ℤ) (hM : 0<M) (A : ℚ) :
    ∃ a : ℤ, M∣a-r ∧ |A-(a : ℚ)|≤(M : ℚ) := by
  let k : ℤ := ⌊(A-(r : ℚ))/(M : ℚ)⌋
  let a : ℤ := r+M*k
  have hMQ : (0 : ℚ)<M := by exact_mod_cast hM
  have hf0 : (k : ℚ)≤(A-(r : ℚ))/(M : ℚ) := Int.floor_le _
  have hf1 : (A-(r : ℚ))/(M : ℚ)<(k : ℚ)+1 := Int.lt_floor_add_one _
  have h0 := (le_div_iff₀ hMQ).mp hf0
  have h1 := (div_lt_iff₀ hMQ).mp hf1
  refine ⟨a,⟨k,by dsimp [a]; ring⟩,?_⟩
  have haQ : (a : ℚ)=(r : ℚ)+(M : ℚ)*(k : ℚ) := by dsimp [a]; push_cast; rfl
  rw [haQ,abs_of_nonneg (by nlinarith only [h0])]
  nlinarith only [h1]

set_option maxHeartbeats 0 in
theorem odd_coprime_two_pow (N : ℤ) (hN : Odd N) (q : ℕ) :
    IsCoprime N ((2 : ℤ)^q) := by
  induction q with
  | zero => simpa using (isCoprime_one_right : IsCoprime N (1 : ℤ))
  | succ q ih => simpa only [pow_succ] using ih.mul_right hN.isCoprime_two

 
set_option maxHeartbeats 0 in
theorem dyadic_drop (e q : ℕ) (t w : Plane) (A : ℚ) (ht : Dyadic (e+q) t)
    (N W : ℤ) (hN : Odd N) (hwx : w.1=(N : ℚ)/2^(e+q)) (hwy : w.2=(W : ℚ)) :
    ∃ a : ℤ, Dyadic e (t-(a : ℚ) • w) ∧ |A-(a : ℚ)|≤(2 : ℚ)^q := by
  rcases ht with ⟨⟨T,hT⟩,⟨Y,hY⟩⟩
  obtain ⟨r,s,hrs⟩ := odd_coprime_two_pow N hN q
  obtain ⟨a,hmod,ha⟩ := round_residue ((2 : ℤ)^q) (T*r) (by positivity) A
  obtain ⟨k,hk⟩ := hmod
  let L : ℤ := T*s-k*N
  have hrel : T-a*N=(2 : ℤ)^q*L := by
    dsimp [L]
    linear_combination -T*hrs-N*hk
  have hrelQ : (T : ℚ)-(a : ℚ)*(N : ℚ)=(2 : ℚ)^q*(L : ℚ) := by exact_mod_cast hrel
  refine ⟨a,⟨⟨L,?_⟩,⟨Y-a*W,?_⟩⟩,?_⟩
  · change t.1-(a : ℚ)*w.1=(L : ℚ)/2^e
    rw [hT,hwx]
    calc
      (T : ℚ)/2^(e+q)-(a : ℚ)*((N : ℚ)/2^(e+q)) =
        ((T : ℚ)-(a : ℚ)*(N : ℚ))/2^(e+q) := by ring
      _ = ((2 : ℚ)^q*(L : ℚ))/((2 : ℚ)^e*(2 : ℚ)^q) := by rw [hrelQ,pow_add]
      _ = (L : ℚ)/2^e := by field_simp <;> ring
  · change t.2-(a : ℚ)*w.2=((Y-a*W : ℤ) : ℚ)
    rw [hY,hwy]
    push_cast
    rfl
  · exact_mod_cast ha


set_option maxHeartbeats 0 in
theorem base_coefficients_integral (A B : ℚ)
    (ht : Dyadic 2 (A • base1+B • base0)) : ∃ a b : ℤ, A=(a : ℚ) ∧ B=(b : ℚ) := by
  rcases ht with ⟨⟨T,hT⟩,⟨Y,hY⟩⟩
  change A*(5/4)+B*(1/2)=(T : ℚ)/2^2 at hT
  change A*3+B*1=(Y : ℚ) at hY
  refine ⟨2*Y-T,3*T-5*Y,?_,?_⟩ <;> push_cast <;> norm_num at hT <;> nlinarith only [hT,hY]

set_option maxHeartbeats 0 in
def level (q i : ℕ) : ℕ := 2+(i-1)*q

@[simp] theorem level_one (q : ℕ) : level q 1=2 := by simp [level]

set_option maxHeartbeats 0 in
theorem level_succ_succ (q n : ℕ) : level q (n+2)=level q (n+1)+q := by
  dsimp [level]
  ring

 
set_option maxHeartbeats 0 in
theorem bounded_rounding_expansion_finite (q J : ℕ) (w : ℕ → Plane)
    (hw0 : w 0=base0) (hw1 : w 1=base1) (α β : ℕ → ℚ)
    (hw : ∀ n, n < J → ∃ N W : ℤ, Odd N ∧
      (w (n+2)).1=(N : ℚ)/2^(level q (n+2)) ∧ (w (n+2)).2=(W : ℚ))
    (hrec : ∀ n, n < J → w (n+2)=α n • w (n+1)+β n • w n)
    (H L : ℚ) (hH : 0≤H) (hL : (2 : ℚ)^q*H≤L)
    (hα : ∀ n, n < J → |α n|≤H) (hβ : ∀ n, n < J → |β n|≤H) :
    ∀ n : ℕ, n ≤ J → ∀ t : Plane, ∀ A B : ℚ,
      Dyadic (level q (n+1)) t → t=A • w (n+1)+B • w n →
      |A|≤L+(2 : ℚ)^q*H → |B|≤L →
      ∃ a : Fin (n+2) → ℤ, t=∑ i, (a i : ℚ) • w i ∧
        ∀ i, |(a i : ℚ)|≤L+(2 : ℚ)^q*H+(2 : ℚ)^q := by
  have hR : 0≤(2 : ℚ)^q := by positivity
  have hL0 : 0≤L := le_trans (mul_nonneg hR hH) hL
  intro n
  induction n with
  | zero =>
    intro hn t A B ht hr hA hB
    simp only [Nat.reduceAdd,level_one] at ht hr
    rw [hw0,hw1] at hr
    obtain ⟨a,b,ha,hb⟩ := base_coefficients_integral A B (by rw [← hr]; exact ht)
    refine ⟨![b,a],?_,?_⟩
    · rw [Fin.sum_univ_two]
      simpa [hw0,hw1,← ha,← hb,add_comm] using hr
    · intro i
      fin_cases i
      · simpa [← hb] using (show |B|≤L+2^q*H+2^q by nlinarith)
      · simpa [← ha] using (show |A|≤L+2^q*H+2^q by nlinarith)
  | succ n ih =>
    intro hn t A B ht hr hA hB
    have hnJ : n < J := by omega
    obtain ⟨N,W,hN,hNx,hWy⟩ := hw n hnJ
    have ht' : Dyadic (level q (n+1)+q) t := by
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.reduceAdd,level_succ_succ] using ht
    have hNx' : (w (n+2)).1=(N : ℚ)/2^(level q (n+1)+q) := by rw [← level_succ_succ]; exact hNx
    obtain ⟨a,htPrev,heps⟩ := dyadic_drop (level q (n+1)) q t (w (n+2)) A ht' N W hN hNx' hWy
    let ε : ℚ := A-(a : ℚ)
    let Aprev : ℚ := B+ε*α n
    let Bprev : ℚ := ε*β n
    have hε : |ε|≤(2 : ℚ)^q := heps
    have hrPrev : t-(a : ℚ) • w (n+2)=Aprev • w (n+1)+Bprev • w n := by
      simp only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.reduceAdd] at hr
      rw [hr,hrec n hnJ]
      dsimp [Aprev,Bprev,ε]
      module
    have hAp : |Aprev|≤L+(2 : ℚ)^q*H := by
      dsimp [Aprev]
      calc
        _ ≤ |B|+|ε * α n| := abs_add_le _ _
        _ = |B|+|ε| * |α n| := by rw [abs_mul]
        _ ≤ L+(2 : ℚ)^q*H := add_le_add hB
          (mul_le_mul hε (hα n hnJ) (abs_nonneg _) hR)
    have hBp : |Bprev|≤L := by
      dsimp [Bprev]
      rw [abs_mul]
      exact le_trans (mul_le_mul hε (hβ n hnJ) (abs_nonneg _) hR) hL
    obtain ⟨aPrev,hSum,hBound⟩ := ih (by omega) (t-(a : ℚ) • w (n+2)) Aprev Bprev htPrev hrPrev hAp hBp
    have haBound : |(a : ℚ)|≤L+(2 : ℚ)^q*H+(2 : ℚ)^q := by
      calc
        _ = |A-(A-(a : ℚ))| := by congr 1; ring
        _ ≤ |A|+|A-(a : ℚ)| := abs_sub _ _
        _ ≤ _ := add_le_add hA heps
    refine ⟨Fin.snoc aPrev a,?_,?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last]
      rw [← hSum]
      module
    · intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa only [Fin.snoc_last] using haBound
      · simpa only [Fin.snoc_castSucc] using hBound k


end LeinsterLattice
