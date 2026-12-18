import Conjectures.Goldbach.Gh004ReciprocalEnergySecondCorrection.Moments
import Conjectures.Goldbach.Gh004ReciprocalEnergySecondCorrection.Coercive
open Finset Filter Topology
namespace GHE
noncomputable section

def one (_ : ℕ) : ℝ := 1
def e (n i : ℕ) := u i + u (rev n i)
def rho (n i : ℕ) := A n (b n) i - c n * b n i - r n i
def p (n i : ℕ) := 1 + X n i + Y n i
def d (n i j : ℕ) := |X n i-X n j| + |Y n i-Y n j|

lemma Asplit (i m : ℕ) (f : ℕ → ℝ) :
    A (i+1+m) f i = P f (i+1) + ∑ j ∈ range m, f (i+(j+1)) * u (j+1) := by
  unfold A P
  rw [sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro j hj
    unfold K rev
    rw [Nat.dist_eq_sub_of_le_right (by have := mem_range.mp hj; omega), Nat.add_sub_cancel, mul_comm]
  · apply sum_congr rfl
    intro j _
    unfold K
    rw [show Nat.dist i (i+1+j) = j+1 by unfold Nat.dist; omega,
      show i+1+j = i+(j+1) by omega, mul_comm]

lemma Arev {i n : ℕ} (hi : i < n) (f : ℕ → ℝ) :
    A n (fun j => f (rev n j)) i = A n f (rev n i) := by
  unfold A
  rw [← reflsum n (fun j => K (rev n i) j * f j)]
  apply sum_congr rfl
  intro j hj
  unfold K
  rw [show Nat.dist (rev n i) (rev n j) = Nat.dist i j by
    have := mem_range.mp hj; unfold Nat.dist rev; omega]

lemma idx {n i : ℕ} (hi : i < n) : i+1+rev n i = n := by unfold rev; omega
lemma row {n i : ℕ} (hi : i < n) :
    A n one i = c n - b n i + e n i := by
  have h := Asplit i (rev n i) one
  rw [idx hi] at h
  have hs (m : ℕ) : (∑ j ∈ range m, u (j+1)) = H (m+1) - 1 := by
    unfold H; rw [sum_range_succ']; norm_num [show u 0 = 1 by norm_num [u]]
  rw [h, P]
  simp only [one, one_mul, reflsum, hs]
  change H (i+1) + (H (rev n i+1)-1) = _
  rw [Hs,Hs]
  unfold c b e Y X
  ring

lemma ep (n i : ℕ) : 0 ≤ e n i := add_nonneg (up _).le (up _).le
lemma e2 (n i : ℕ) : e n i ≤ 2 := by unfold e; linarith [u1 i,u1 (rev n i)]
lemma em (n : ℕ) : av n (e n) = 2 * av n u := by
  unfold e
  rw [aa,ar]
  ring
lemma p1 {n i : ℕ} (hi : i < n) : 1 ≤ p n i := by
  unfold p Y; linarith [xp hi,xp (rv hi)]
lemma yp {n i : ℕ} (hi : i < n) : 0 ≤ Y n i := xp (rv hi)
lemma bbd {n i : ℕ} (hi : i < n) (hn : 1 ≤ H n) : |b n i| ≤ 2*H n := by
  unfold b Y
  exact abs_le.mpr ⟨by linarith [xp hi,xp (rv hi)], by linarith [xr n i,xr n (rev n i)]⟩
lemma rowbd {n i : ℕ} (hi : i < n) : |A n one i - c n| ≤ 4*p n i := by
  rw [row hi]
  unfold b p
  exact abs_le.mpr ⟨by linarith [xp hi,yp hi,ep n i],by linarith [xp hi,yp hi,e2 n i]⟩
lemma rowsup {n i : ℕ} (hi : i < n) (hn : 3 ≤ H n) : A n one i ≤ 4*c n := by
  rw [row hi]; unfold c b
  linarith [xp hi,yp hi,e2 n i]

lemma AHformula (i m : ℕ) :
    A (i+1+m) H i - (P H i + F i m - H i) =
      2*H i*u i + H (i+1+m)*u m - ∑ j ∈ range (m+1), u (i+j)*u j := by
  have hh := sum_range_sub (fun j => H (i+j)*u j) m
  simp only [Nat.add_zero,show u 0 = 1 by norm_num [u],mul_one] at hh
  have he : F i m = (∑ j ∈ range m, H (i+j) * u j) + ∑ j ∈ range m, u (i+j)*u j := by
    unfold F
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← Nat.add_assoc,Hs,add_mul]
  rw [sum_sub_distrib] at hh
  rw [Asplit, he, sum_range_succ (fun j => u (i+j)*u j),
      show i+1+m=i+m+1 by omega, Hs (i+m),PH,PH,Hs,Bs]
  linarith

lemma AHbd {n i : ℕ} (hi : i < n) :
    |A n H i - (P H i + F i (rev n i) - H i)| ≤ 3*H n*e n i := by
  have h := AHformula i (rev n i)
  rw [idx hi] at h
  rw [h]
  have hh : ∑ j ∈ range (rev n i+1), u (i+j)*u j ≤ u i * H n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm (show rev n i+1 ≤ n from rv hi)) (up i).le)
    rw [H, mul_sum]
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (up _).le
    unfold u
    gcongr
    omega
  have hl : 0 ≤ ∑ j ∈ range (rev n i+1), u (i+j)*u j :=
    sum_nonneg fun _ _ => mul_nonneg (up _).le (up _).le
  unfold e
  have h1 := mul_nonneg (hp n) (up i).le
  have h2 := mul_nonneg (hp n) (up (rev n i)).le
  have h3 := mul_nonneg (hp i) (up i).le
  have h4 := mul_le_mul_of_nonneg_right (hm hi.le) (up i).le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma Abform {n i : ℕ} (hi : i < n) :
    A n (b n) i = (2*H n-2) * A n one i - A n H i - A n H (rev n i) := by
  rw [← Arev hi H]
  unfold A
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold one b X Y
  unfold X
  ring

lemma rhobd {n i : ℕ} (hi : i < n) (hn : 1 ≤ H n) :
    |rho n i| ≤ 10 * H n * e n i := by
  have a := abs_le.mp (AHbd hi)
  have a' := abs_le.mp (AHbd (rv hi))
  rw [show e n (rev n i) = e n i by unfold e; rw [rr hi,add_comm],rr hi] at a'
  rw [PH] at a a'
  have h : -e n i ≤ (B i + B (rev n i))/2-z ∧ (B i+B (rev n i))/2-z ≤ 0 := by
    unfold e
    constructor <;> linarith [(Btail i).1,(Btail i).2,(Btail (rev n i)).1,(Btail (rev n i)).2]
  have he := mul_le_mul_of_nonneg_right hn (ep n i)
  have hf := Fsym i (rev n i)
  have hh := ep n i
  unfold rho
  rw [Abform hi, row hi]
  unfold r c b Y X
  apply abs_le.mpr
  constructor <;> linarith only [a.1,a.2,a'.1,a'.2,h.1,h.2,he,hf,hh]

lemma oscH (i m : ℕ) :
    A (i+1+m) (fun j => |H i - H j|) i ≤ B i + (F i m - H i * H m) := by
  have hlo : P (fun j => |H i - H j|) (i+1) ≤ B i := by
    unfold P
    simp only [sum_range_succ, sub_self, abs_zero, zero_mul, add_zero]
    calc
      _ ≤ ∑ j ∈ range i, (H i - H j) * u (rev i j) := by
        apply sum_le_sum
        intro j hj
        rw [abs_of_nonneg (sub_nonneg.mpr (hm (mem_range.mp hj).le))]
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hm (mem_range.mp hj).le))
        unfold u; gcongr
        unfold rev; omega
      _ = B i := by
        have h := PH i
        unfold P at h
        simp only [sub_mul,sum_sub_distrib,← mul_sum,reflsum,h]
        unfold H
        ring
  rw [Asplit]
  refine add_le_add hlo ?_
  unfold F
  rw [show H m = ∑ j ∈ range m, u j from rfl,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hm (by omega))), ← sub_mul]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hm (by omega)))
  unfold u; gcongr; omega

lemma osc {n i : ℕ} (hi : i < n) :
    A n (d n i) i ≤ 8 * p n i ^ 2 := by
  have h := oscH i (rev n i)
  rw [idx hi] at h
  have h' := oscH (rev n i) i
  rw [show rev n i+1+i=n by have := idx hi; omega] at h'
  have h0 : A n (d n i) i = A n (fun j => |H i-H j|) i +
      A n (fun j => |H (rev n i)-H j|) (rev n i) := by
    rw [← Arev hi (fun j => |H (rev n i)-H j|)]
    unfold A
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold d Y X
    rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_left,abs_sub_comm (H j),
      abs_sub_comm (H (rev n j)),mul_add]
  rw [h0]
  refine (add_le_add h h').trans ?_
  have hh := Fsym i (rev n i)
  have a : (H i - H (rev n i)) ^ 2 ≤ p n i ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (show 0 ≤ p n i by linarith [p1 hi])]
    unfold p Y X
    have h1 := xp hi
    have h2 := xp (rv hi)
    unfold X at h1 h2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  nlinarith only [hh,a,B2 i,B2 (rev n i),p1 hi]
