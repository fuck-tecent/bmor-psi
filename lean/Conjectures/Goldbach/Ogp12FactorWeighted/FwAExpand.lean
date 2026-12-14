import Conjectures.Goldbach.Ogp12FactorWeighted.FwAPair

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
open PDisp (Point M D atPt)
noncomputable section

def fwTerm (r a s : ℕ) (f : Point → ℂ) (z v : Point) :=
  M r a z v * D s a z v * f z

def fwStep (I : Finset ℤ) (S : Finset ℕ) (r a : ℕ) (p : ℤ → ℂ) (η : ℕ → ℂ)
    (f : Point → ℂ) (z v : Point) :=
  ∑ k ∈ I, ∑ s ∈ S, (p k * η (r*s)) * fwTerm r a s f (z + (k*(r:ℤ)) • v) v

lemma fwTerm_mul (r a s t : ℕ) (c : ℤ) (f : Point → ℂ) (z v : Point) :
    star (fwTerm r a s f z v) * fwTerm r a t f (z+(c*(r:ℤ))•v) v =
      M r a z v * D s a z v * D t a (z+(c*(r:ℤ))•v) v * (star (f z) * f (z+(c*(r:ℤ))•v)) := by
  have hm : M r a (z+(c*(r:ℤ))•v) v = M r a z v := by
    apply PDisp.M_per r a _ rfl
    rw [PDisp.red_add, PDisp.red_smul]
    simp
  have hD : star (D s a z v) = D s a z v := by
    unfold D M
    split <;> simp
  rw [fwTerm,fwTerm,hm,star_mul,star_mul,hD]
  unfold M
  split <;> simp
  ring

lemma fwCorr_fold {A B : ℝ} (r a s t : ℕ) (k l : ℤ) (hk : |(k:ℝ)| * r * B ≤ A)
    (f : Point → ℂ) (hf : ∀ z ∉ fwBox A, f z = 0) :
    (∑ z ∈ fwBox (5*A), ∑ v ∈ fwBox (4*B), (fwTriangle B v : ℂ) *
      (star (fwTerm r a s f (z+(k*(r:ℤ))•v) v) * fwTerm r a t f (z+(l*(r:ℤ))•v) v)) =
      fwCorr A B r a s t ((l-k)*(r:ℤ)) f := by
  rw [fwCorr, sum_comm, sum_comm (s := fwBox A)]
  refine sum_congr rfl fun v hv => ?_
  let d : Point := (k*(r:ℤ))•v
  have hd : d ∈ fwBox (4*A) := by
    refine fwBox_mono ?_ (fwBox_scale hv (k*r))
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
    linarith
  let W := (fwBox (5*A)).filter (fun z => z+d ∈ fwBox A)
  let F := fun z => (fwTriangle B v : ℂ) * (star (fwTerm r a s f (z+d) v) *
    fwTerm r a t f (z+(l*(r:ℤ))•v) v)
  calc
    _ = ∑ z ∈ W, F z := by
      symm
      refine sum_subset (filter_subset _ _) fun z hz hn => ?_
      have hzd : z+d ∉ fwBox A := fun h => hn (mem_filter.mpr ⟨hz,h⟩)
      simp [F, fwTerm, hf _ hzd]
    _ = _ := by
      refine sum_bij' (fun z _ => z+d) (fun x _ => x-d) (fun _ hz => (mem_filter.mp hz).2)
        ?_ (fun z _ => by simp) (fun x _ => by simp) ?_
      · intro x hx
        exact mem_filter.mpr ⟨fwBox_mono (by linarith : A+4*A ≤ 5*A) (fwBox_sub hx hd),
          by simpa using hx⟩
      intro z _
      have he : z+d+((l-k)*(r:ℤ))•v = z+(l*(r:ℤ))•v := by
        unfold d
        rw [sub_mul, sub_smul]
        abel
      unfold F
      rw [← fwTerm_mul, he]

lemma fwExpand_sum {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (x : ι → ℂ) (y : κ → ℂ) (F : ι → κ → ℂ) :
    (∑ j ∈ J, y j * ((‖∑ i ∈ I, x i * F i j‖ ^ 2 : ℝ) : ℂ)) =
      ∑ i ∈ I, ∑ k ∈ I, (star (x i) * x k) *
        ∑ j ∈ J, y j * (star (F i j) * F k j) := by
  have hc (a : ℂ) : ((‖a‖ ^ 2 : ℝ) : ℂ) = star a * a := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hc, star_sum, star_mul, sum_mul, mul_sum]
  rw [sum_comm (s := I) (t := I)]
  rw [sum_comm (s := J)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := J)]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  ring

lemma fwStep_bound {A B : ℝ} (r a : ℕ) (I : Finset ℤ) (S : Finset ℕ)
    (p : ℤ → ℂ) (η : ℕ → ℂ) (hη : ∀ q, ‖η q‖ ≤ 1)
    (hk : ∀ k ∈ I, |(k:ℝ)| * r * B ≤ A) (f : Point → ℂ) (hf : ∀ z ∉ fwBox A, f z = 0) :
    (∑ v ∈ fwBox (4*B), (fwTriangle B v : ℝ) *
      ∑ z ∈ fwBox (5*A), ‖fwStep I S r a p η f z v‖ ^ 2) ≤
    ∑ k ∈ I, ∑ l ∈ I, ‖p k‖ * ‖p l‖ *
      ∑ s ∈ S, ∑ t ∈ S, ‖fwCorr A B r a s t ((l-k)*(r:ℤ)) f‖ := by
  let x : ℤ × ℕ → ℂ := fun i => p i.1 * η (r*i.2)
  let y : Point × Point → ℂ := fun j => fwTriangle B j.2
  let F : ℤ × ℕ → Point × Point → ℂ := fun i j =>
    fwTerm r a i.2 f (j.1+(i.1*(r:ℤ))•j.2) j.2
  have he := fwExpand_sum (I ×ˢ S) (fwBox (5*A) ×ˢ fwBox (4*B)) x y F
  simp only [sum_product, x, y, F] at he
  have hnn : 0 ≤ ∑ v ∈ fwBox (4*B), (fwTriangle B v : ℝ) *
      ∑ z ∈ fwBox (5*A), ‖fwStep I S r a p η f z v‖ ^ 2 :=
    sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, mul_sum, fwStep]
  rw [sum_comm, he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk' => ?_)
  rw [sum_comm (s := S) (t := I)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
  rw [fwCorr_fold r a s t k l (hk k hk') f hf, norm_mul, norm_mul, norm_star, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_of_le_one_right (norm_nonneg _) (hη _))
    (mul_le_of_le_one_right (norm_nonneg _) (hη _)) (by positivity) (by positivity)) (norm_nonneg _)

lemma fwStep_zero {A B : ℝ} (ha : 1 ≤ A) (r a : ℕ) (I : Finset ℤ) (S : Finset ℕ)
    (p : ℤ → ℂ) (η : ℕ → ℂ) (hk : ∀ k ∈ I, |(k:ℝ)| * r * B ≤ A)
    (f : Point → ℂ) (hf : ∀ z ∉ fwBox A, f z = 0) {v : Point} (hv : v ∈ fwBox B)
    {z : Point} (hz : z ∉ fwBox (5*A)) : fwStep I S r a p η f z v = 0 := by
  refine sum_eq_zero fun k hki => sum_eq_zero fun s _ => ?_
  have hd : (k*(r:ℤ))•v ∈ fwBox A := by
    refine fwBox_mono ?_ (fwBox_scale hv (k*r))
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
    exact hk k hki
  have hf' : z + (k*(r:ℤ))•v ∉ fwBox A := by
    intro h
    apply hz
    have he := fwBox_mono (by linarith : A+A ≤ 5*A) (fwBox_sub h hd)
    simpa using he
  simp only [fwTerm, hf _ hf', mul_zero]

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
