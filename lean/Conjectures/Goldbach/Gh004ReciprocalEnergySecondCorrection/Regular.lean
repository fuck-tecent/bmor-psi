import Conjectures.Goldbach.Gh004ReciprocalEnergySecondCorrection.Rows
open Finset Filter Topology
namespace GHE
noncomputable section

lemma p6 {n : ℕ} (hn : 0 < n) :
    av n (fun i => p n i ^ 6) ≤ 2000000 := by
  have h : av n (fun i => X n i ^ 6) ≤ 720 := by
    rw [av,div_le_iff₀ (by positivity)]
    simpa [Nat.factorial] using Xm n 6
  have h1 : av n (fun i => Y n i ^ 6) ≤ 720 := (symav n (fun x _ => x^6)).trans_le h
  have h2 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (1+x+y)^6 ≤ 729*(1+x^6+y^6) := by
    let a := max 1 (max x y)
    have ha : 1 ≤ a := le_max_left _ _
    have hax : x ≤ a := (le_max_left _ y).trans (le_max_right _ _)
    have hay : y ≤ a := (le_max_right x _).trans (le_max_right _ _)
    have ht : a^6 ≤ 1+x^6+y^6 := by
      unfold a
      rcases le_total x y with hh|hh <;> first | rw [max_eq_right hh] | rw [max_eq_left hh]
      all_goals rw [max_def]; split <;> nlinarith [sq_nonneg (x^3),sq_nonneg (y^3)]
    have hv := pow_le_pow_left₀ (by positivity : 0 ≤ 1+x+y) (show 1+x+y ≤ 3*a by linarith) 6
    rw [mul_pow] at hv
    linarith
  calc
    _ ≤ av n (fun i => 729*(1+X n i^6+Y n i^6)) := am fun _ hi => h2 _ _ (xp hi) (yp hi)
    _ ≤ _ := by rw [ak,aa,aa,aconst hn]; linarith

lemma rbd {n i : ℕ} (hi : i < n) : |r n i| ≤ 16*p n i^2 := by
  unfold r p
  have x := xp hi
  have y := yp hi
  apply abs_le.mpr
  constructor <;> nlinarith [zbound.1,zbound.2]

lemma rdif {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (r n i-r n j)^2 ≤ 512*(p n i^3*d n i j + p n j^3*d n i j) := by
  let a := p n i + p n j
  have ha : 2 ≤ a := add_le_add (p1 hi) (p1 hj) |>.trans' (by norm_num)
  have ap' : 0 ≤ a := by linarith
  have h1 : d n i j ≤ a := by
    unfold d a p
    have h := abs_sub (X n i) (X n j)
    have h' := abs_sub (Y n i) (Y n j)
    rw [abs_of_nonneg (xp hi),abs_of_nonneg (xp hj)] at h
    rw [abs_of_nonneg (yp hi),abs_of_nonneg (yp hj)] at h'
    linarith
  have h2 : 0 ≤ d n i j := by unfold d; positivity
  have h3 : |r n i-r n j| ≤ 8*a*d n i j := by
    let l := fun x y w : ℝ => 4 - 3/2*(x+y) - w
    have hl (x y w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (hb : x+y+w ≤ a) :
        |l x y w| ≤ 8*a := by unfold l; exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hx := hl _ _ _ (xp hi) (xp hj) (yp hi) (by unfold a p; linarith [yp hj])
    have hy := hl _ _ _ (yp hi) (yp hj) (xp hj) (by unfold a p; linarith [xp hi])
    rw [show r n i - r n j = l (X n i) (X n j) (Y n i) * (X n i-X n j) +
        l (Y n i) (Y n j) (X n j) * (Y n i-Y n j) by unfold r l; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,d,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
  have h4 : a^3 ≤ 8*(p n i^3 + p n j^3) := by
    have hpi : 0 ≤ p n i := by linarith [p1 hi]
    have hpj : 0 ≤ p n j := by linarith [p1 hj]
    rcases le_total (p n i) (p n j) with h|h
    · have hh := pow_le_pow_left₀ ap' (show a ≤ 2*p n j by unfold a; linarith) 3
      linarith [pow_nonneg hpi 3]
    · have hh := pow_le_pow_left₀ ap' (show a ≤ 2*p n i by unfold a; linarith) 3
      linarith [pow_nonneg hpj 3]
  calc
    _ ≤ (8*a*d n i j)^2 := sq_le_sq.mpr (h3.trans (le_abs_self _))
    _ ≤ 64*a^3*d n i j := by
      linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ a^2*d n i j by positivity)]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h4 h2]

def grad (n i : ℕ) := ∑ j ∈ range n, K i j * (r n i - r n j)^2

lemma gradbd {n : ℕ} (hn : 0 < n) : av n (grad n) ≤ 20000000000 := by
  let g := fun i j => K i j * (p n i^3*d n i j)
  have h : av n (fun i => ∑ j ∈ range n, g i j) ≤ 8 * av n (fun i => p n i ^ 6) := by
    rw [← ak]
    apply am
    intro i hi
    have hp : 0 ≤ p n i := by linarith [p1 hi]
    calc
      _ = p n i ^ 3 * A n (d n i) i := by
        rw [A,mul_sum]
        apply sum_congr rfl
        intro j _
        unfold g
        ring
      _ ≤ p n i^3 * (8*p n i^2) := mul_le_mul_of_nonneg_left (osc hi) (by positivity)
      _ ≤ _ := by linarith only [pow_le_pow_right₀ (p1 hi) (by decide : 5 ≤ 6)]
  have h' : av n (fun i => ∑ j ∈ range n, g j i) = av n (fun i => ∑ j ∈ range n, g i j) := by
    unfold av; rw [sum_comm]
  calc
    _ ≤ av n (fun i => 512*((∑ j ∈ range n, g i j)+(∑ j ∈ range n, g j i))) := by
      apply am
      intro i hi
      rw [← sum_add_distrib,mul_sum]
      apply sum_le_sum
      intro j hj
      refine (mul_le_mul_of_nonneg_left (rdif hi (mem_range.mp hj)) (kp i j)).trans_eq ?_
      unfold g
      rw [ksym j i, show d n j i = d n i j by unfold d; rw [abs_sub_comm (X n j),abs_sub_comm (Y n j)]]
      ring
    _ ≤ _ := by rw [ak,aa,h']; linarith [p6 hn]

lemma kcs (n i : ℕ) (f : ℕ → ℝ) :
    (A n f i)^2 ≤ A n one i * A n (fun j => f j ^ 2) i := by
  have h := sum_mul_sq_le_sq_mul_sq (range n) (fun j => Real.sqrt (K i j))
    (fun j => Real.sqrt (K i j) * f j)
  simp only [mul_pow, ← mul_assoc, ← sq, Real.sq_sqrt (kp i _)] at h
  simpa only [A,one,mul_one] using h

lemma symA (n : ℕ) (f g : ℕ → ℝ) :
    av n (fun i => f i * A n g i) = av n (fun i => g i * A n f i) := by
  unfold av A
  simp only [mul_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [ksym]
  ring

lemma qrbd {n : ℕ} (hn : 0 < n) (hh : 3 ≤ H n) : Q n (r n) ≤ 3000000000 * c n := by
  have hc : 0 ≤ c n := by unfold c; linarith
  have h : av n (fun i => r n i ^ 2 * A n one i) ≤ 1024*c n*av n (fun i => p n i^6) := by
    rw [← ak]
    apply am
    intro i hi
    calc
      _ ≤ r n i^2 * (4*c n) := mul_le_mul_of_nonneg_left (rowsup hi hh) (sq_nonneg _)
      _ ≤ (16*p n i^2)^2 * (4*c n) := mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr ((rbd hi).trans (le_abs_self _))) (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (p1 hi) (by decide : 4 ≤ 6)) hc]
  have h' : av n (fun i => A n (fun j => r n j ^ 2) i) =
      av n (fun i => r n i ^ 2 * A n one i) := by
    rw [symA]
    simp [one]
  have h2 : 2*Q n (r n) ≤ av n (fun i => r n i^2*A n one i) +
      av n (fun i => A n (fun j => r n j^2) i) := by
    rw [Q, ← ak, ← aa]
    apply am
    intro i _
    unfold A one
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    linarith only [mul_nonneg (kp i j) (sq_nonneg (r n i-r n j))]
  rw [h'] at h2
  linarith only [h2,h,mul_le_mul_of_nonneg_left (p6 hn) hc,hc]

def err (n i : ℕ) := A n (r n) i - c n * r n i

lemma errbd {n : ℕ} (hn : 0 < n) (hh : 3 ≤ H n) :
    av n (fun i => err n i ^ 2) ≤ 200000000000 * c n := by
  have hc : 1 ≤ c n := by unfold c; linarith
  calc
    _ ≤ av n (fun i => 8192*p n i^6 + (8*c n)*grad n i) := by
      apply am
      intro i hi
      have h := kcs n i (fun j => r n i - r n j)
      have h0 : A n (fun j => r n i-r n j) i = A n one i * r n i - A n (r n) i := by
        simp [A,one,mul_sub,sum_sub_distrib,sum_mul]
      rw [h0] at h
      have hg : 0 ≤ grad n i := sum_nonneg fun j _ => mul_nonneg (kp _ _) (sq_nonneg _)
      have h1 := h.trans (mul_le_mul_of_nonneg_right (rowsup hi hh) hg)
      change _ ≤ 4*c n*grad n i at h1
      have h2 : |(A n one i - c n) * r n i| ≤ 4*p n i*(16*p n i^2) := by
        rw [abs_mul]
        exact mul_le_mul (rowbd hi) (rbd hi) (abs_nonneg _) ((abs_nonneg _).trans (rowbd hi))
      have h3 := sq_le_sq.mpr (h2.trans (le_abs_self _))
      unfold err
      linarith only [h1,h3,sq_nonneg ((A n one i-c n)*r n i+(A n one i*r n i-A n (r n) i))]
    _ ≤ _ := by
      rw [aa,ak,ak]
      linarith only [p6 hn,hc,mul_le_mul_of_nonneg_left (gradbd hn) (show 0 ≤ c n by linarith)]
