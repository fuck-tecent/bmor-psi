import Conjectures.Goldbach.Gh004ReciprocalEnergySecondCorrection.Regular
open Finset Filter Topology
namespace GHE
noncomputable section

def trial (n i : ℕ) := c n * one i + b n i
def ell (n i : ℕ) := rho n i + c n*e n i
def budget (n : ℕ) := 4000000000000/c n + 10000*(H n^2*av n u)

lemma cp {n : ℕ} (hh : 3 ≤ H n) : 0 < c n := by unfold c; linarith
lemma qpos (n : ℕ) (f : ℕ → ℝ) : 0 ≤ Q n f :=
  (mul_nonneg (by norm_num) (az (fun _ _ => sq_nonneg _))).trans (coercive n f)
lemma Alin (n : ℕ) (k : ℝ) (f g : ℕ → ℝ) (i : ℕ) :
    A n (fun j => k*f j+g j) i = k*A n f i + A n g i := by
  unfold A
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intros; ring
lemma Ascale (n : ℕ) (k : ℝ) (f : ℕ → ℝ) (i : ℕ) :
    A n (fun j => k*f j) i = k*A n f i := by
  unfold A
  rw [mul_sum]
  apply sum_congr rfl
  intros; ring
lemma Qscale (n : ℕ) (k : ℝ) (f : ℕ → ℝ) :
    Q n (fun i => k*f i) = k^2*Q n f := by
  rw [Q,Q,← ak]
  apply ac
  intro i _
  rw [Ascale]
  ring
lemma Qlin (n : ℕ) (k : ℝ) (f g : ℕ → ℝ) :
    Q n (fun i => k*f i+g i) = k^2 * Q n f + Q n g + 2*k*av n (fun i => g i*A n f i) := by
  calc
    _ = av n (fun i => k^2*(f i*A n f i) + g i*A n g i +
        k*(f i*A n g i) + k*(g i*A n f i)) := by
      unfold Q
      apply ac
      intro i _
      rw [Alin]
      ring
    _ = _ := by
      rw [aa,aa,aa,ak,ak,ak,symA n f g]
      unfold Q
      ring

lemma atTrial {n i : ℕ} (hi : i < n) :
    A n (trial n) i = c n ^ 2 + r n i + ell n i := by
  unfold trial
  rw [Alin,row hi]
  unfold ell rho
  ring

lemma trmean {n : ℕ} (hn : 0 < n) : av n (trial n) = c n := by
  unfold trial one
  rw [aa,ak,aconst hn,bmean hn]
  ring
lemma trpos {n i : ℕ} (hi : i < n) (hh : 3 ≤ H n) : 0 ≤ trial n i := by
  unfold trial c one b
  linarith [xp hi,yp hi]

lemma ellbd {n i : ℕ} (hi : i < n) (hh : 3 ≤ H n) :
    |ell n i| ≤ 12*H n*e n i := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (cp hh),abs_of_nonneg (ep n i)]
  have h := rhobd hi (by linarith)
  unfold c
  linarith [ep n i]

lemma ell2 {n : ℕ} (hh : 3 ≤ H n) :
    av n (fun i => ell n i ^ 2) ≤ 576*(H n^2*av n u) := by
  calc
    _ ≤ av n (fun i => (288 * H n^2)*e n i) := by
      apply am
      intro i hi
      have h := sq_le_sq.mpr ((ellbd hi hh).trans (le_abs_self _))
      have h' := mul_le_mul_of_nonneg_left (e2 n i) (mul_nonneg (sq_nonneg (H n)) (ep n i))
      linarith only [h,h']
    _ = _ := by rw [ak,em]; ring

lemma young (a w x l : ℝ) :
    2*a*w*x - 2*a^2*w*l ≤ a^2*w^2/8 + 16*x^2 + 16*a^2*l^2 := by
  linarith only [sq_nonneg (a*w - 16*x),sq_nonneg (a*w+16*a*l)]

lemma complete {n : ℕ} (y : ℕ → ℝ) :
    0 ≤ 2*Q n (r n) + (c n)^2 / 2 * Q n y +
      2*c n*av n (fun i => y i*A n (r n) i) := by
  have h := qpos n (fun i => 2*r n i + c n*y i)
  rw [Qlin,Qscale] at h
  have hx : av n (fun i => c n * y i * A n (r n) i) =
      c n * av n (fun i => y i * A n (r n) i) := by
    simp only [mul_assoc,ak]
  rw [hx] at h
  linarith

lemma ystep (n : ℕ) (y : ℕ → ℝ) :
    2*c n*av n (fun i => y i*A n (r n) i) -
      2*c n^2*av n (fun i => y i*(r n i+ell n i)) ≤
      (c n^2/2)*Q n y + 16*av n (fun i => err n i^2) +
        (16*c n^2)*av n (fun i => ell n i^2) := by
  have h := mul_le_mul_of_nonneg_left (coercive n y) (show 0 ≤ c n^2/2 by positivity)
  refine le_trans ?_ (add_le_add_left (add_le_add_left h _) _)
  simp only [← ak,← asub,← aa]
  apply am
  intro i _
  have a := young (c n) (y i) (err n i) (ell n i)
  unfold err at a ⊢
  linarith only [a]

lemma optbudget {n : ℕ} (hn : 0 < n) (hh : 3 ≤ H n) :
    2*Q n (r n) + 16*av n (fun i => err n i^2) +
      (16*c n^2)*av n (fun i => ell n i^2) ≤ c n^2 * budget n := by
  have hc := cp hh
  have ha : 0 ≤ av n u := az fun i _ => (up i).le
  have h0 : c n^2 * budget n =
      4000000000000*c n + c n^2*(10000*(H n^2*av n u)) := by
    unfold budget
    field_simp
  rw [h0]
  have h1 := mul_le_mul_of_nonneg_left (ell2 hh) (sq_nonneg (c n))
  have h2 : 0 ≤ c n^2*(H n^2*av n u) := by positivity
  linarith only [hc,h1,h2,qrbd hn hh,errbd hn hh]

lemma opt {n : ℕ} (hn : 0 < n) (hh : 3 ≤ H n) (f : ℕ → ℝ) (hf : av n f = c n) :
    Q n (trial n) - budget n ≤ Q n f := by
  let y := fun i => f i-trial n i
  have hy : av n y = 0 := by unfold y; rw [asub,hf,trmean hn,sub_self]
  have hy' : av n (fun i => y i*A n (trial n) i) =
      av n (fun i => y i*(r n i+ell n i)) := by
    calc
      _ = av n (fun i => c n^2*y i + y i*(r n i+ell n i)) :=
        ac fun i hi => by rw [atTrial hi]; ring
      _ = _ := by rw [aa,ak,hy]; ring
  have hq : Q n f = Q n (trial n) + Q n y + 2*av n (fun i => y i*(r n i+ell n i)) := by
    have h := Qlin n 1 (trial n) y
    rw [hy',show (fun i => 1*trial n i+y i) = f by funext i; unfold y; ring] at h
    simpa using h
  rw [hq]
  apply le_of_mul_le_mul_left _ (pow_pos (cp hh) 2)
  linarith only [complete (n := n) y, ystep n y, optbudget hn hh]
