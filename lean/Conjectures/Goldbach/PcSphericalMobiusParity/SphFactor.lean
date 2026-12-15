import Conjectures.Goldbach.PcSphericalMobiusParity.SphInversion

open Finset SpherePC
noncomputable section
namespace CheckDD

variable {h r b d : ℕ} {S T : Box h} {f g : (Fin h → ℕ) → ℝ} {U : Finset (Fin h)}

def theta (N : ℕ) (U : Finset (Fin h)) (j : Fin h → ℕ) (i : Fin h) :=
  if i ∈ U then (j i:ℝ)/N else 0

def phased (f : (Fin h → ℕ) → ℝ) (θ : Fin h → ℝ) (x : Fin h → ℕ) :=
  (f x:ℂ) * Dp.e (∑ i, θ i * (x i:ℝ))

theorem phased_pair (N : ℕ) (U : Finset (Fin h)) (j : Fin h → ℕ) (x : Two h) :
    ((tens f g x):ℂ) * chi N j (delta U x) =
    phased f (theta N U j) x.1 * phased g (-theta N U j) x.2 := by
  rw [phased,phased,mul_mul_mul_comm,← Dp.e_add',← sum_add_distrib,
    tens,Complex.ofReal_mul,chi]
  congr 2
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ U <;> simp [theta,delta,hi] <;> ring

theorem phased_all (N : ℕ) (U : Finset (Fin h)) (j : Fin h → ℕ) (x : Fin r → Two h) :
    ((copies (tens f g) x):ℂ) * chi N j (sumD U x) =
    ∏ i, phased f (theta N U j) (x i).1 * phased g (-theta N U j) (x i).2 := by
  simp only [← phased_pair,copies,Complex.ofReal_prod,prod_mul_distrib,chi,← e_sum]
  congr 2
  simp only [arg,sumD,Finset.sum_apply,Int.cast_sum,mul_sum]
  exact sum_comm

theorem sumD_pat (hs : ∀ x ∈ grid S, ∀ i, x i < b) (ht : ∀ x ∈ grid T, ∀ i, x i < b)
    {z : Fin r → Two h} (hz : z ∈ cube (grid S ×ˢ grid T) r) :
    sumD U z ∈ pat h (r*b) := by
  refine mem.mpr fun i => mem_Icc.mpr ?_
  have he (j) : |delta U (z j) i| ≤ (b:ℤ) := by
    obtain ⟨h1,h2⟩ := mem_product.mp (mem.mp hz j)
    have h1 := hs _ h1 i
    have h2 := ht _ h2 i
    rw [abs_le];unfold delta;split <;> omega
  rw [← abs_le,sumD,Finset.sum_apply]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun j _ => he j)).trans_eq (by simp))

def Small (S : Box h) (d : ℕ) (U : Finset (Fin h)) (f : (Fin h → ℕ) → ℝ) (M : ℝ) :=
  ∀ θ, mass (grid S) (narrow d U) (phased f θ) ≤ ((grid S).card:ℝ)*M

def cost (r b h : ℕ) (M : ℝ) := (((2*(r*b)+1)^h:ℕ):ℝ) * (M*M)^r

theorem factor {M : ℝ}
    (hs : ∀ x ∈ grid S, ∀ i, x i < b) (ht : ∀ x ∈ grid T, ∀ i, x i < b)
    (hf : ∀ x ∈ grid S, |f x| ≤ 1) (hg : ∀ x ∈ grid T, |g x| ≤ 1)
    (hm : 0 ≤ M) (hF : Small S d U f M) (hG : Small T d U g M) :
    Dual S T d r U (tens f g) (cost r b h M) := by
  unfold Dual
  intro W u hu
  have h0 (z) (hz : z ∈ W) : |copies (tens f g) z| ≤ 1 := by
    rw [copies,abs_prod]
    refine (prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun _ _ => abs_nonneg _) ?_).trans_eq (by simp)
    intro j _
    obtain ⟨h1,h2⟩ := mem_product.mp (mem.mp hz j)
    rw [tens,abs_mul]
    exact (mul_le_mul (hf _ h1) (hg _ h2) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  refine (dual_mass h0 hu).trans ?_
  rw [cost,mul_left_comm]
  apply invert_mass (multi (bucket d U)) (z := sumD U) (fun _ hz => sumD_pat hs ht hz)
  intro j _
  let θ := theta (2*(r*b)+1) U j
  simp only [phased_all]
  change mass (cube (grid S ×ˢ grid T) r) (multi (bucket d U))
    (fun z => ∏ i, phased f θ (z i).1 * phased g (-θ) (z i).2) ≤ _
  rw [mass_cube (grid S ×ˢ grid T) (bucket d U) (fun x => phased f θ x.1 * phased g (-θ) x.2)]
  unfold bucket
  rw [
mass_pair _ _ _ _ (phased f θ) (phased g (-θ))]
  have he : W.card = ((grid S).card * (grid T).card)^r := by
    simp [W,cube,grid,Fintype.card_piFinset]
  rw [he,Nat.cast_pow,Nat.cast_mul,← mul_pow,mul_mul_mul_comm]
  exact pow_le_pow_left₀ (by unfold mass;positivity)
    (mul_le_mul (hF θ) (hG (-θ)) (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) r

end CheckDD
