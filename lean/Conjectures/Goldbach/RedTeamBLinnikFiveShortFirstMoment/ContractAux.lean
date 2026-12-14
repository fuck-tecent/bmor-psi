import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ContractMeans

/-! Cauchy-Schwarz over the two auxiliary triples. -/

noncomputable section
open Classical Finset
open scoped BigOperators
namespace Five.Contract

variable {A B X ι J : Type} [Fintype A] [Fintype B]

private theorem pair_cs (f g : A → B → ℝ) :
    (𝔼 s, 𝔼 r, f s r * g s r) ≤
      Real.sqrt ((𝔼 s, 𝔼 r, f s r ^ 2) * (𝔼 s, 𝔼 r, g s r ^ 2)) := by
  apply Real.le_sqrt_of_sq_le
  simpa only [prod_mean] using
    expect_mul_sq_le_sq_mul_sq univ (fun p : A × B => f p.1 p.2)
      (fun p : A × B => g p.1 p.2)

def clip (Z : X → ℝ) (G : Tri B → Prop) (g : X → Tri B → J → ℝ)
    (x : X) (r : Tri B) (j : J) : ℝ :=
  if ok Z G x r then g x r j else 0

def row (Z : X → ℝ) (G : Tri B → Prop) (g : X → Tri B → J → ℝ)
    (j : J) (x : X) : ℝ :=
  𝔼 r, clip Z G g x r j ^ 2

def col (z : ι → A → B → J → ℝ) (j : J) (a : ι) : ℝ :=
  𝔼 s, 𝔼 r, z a s r j ^ 2

theorem row_nonneg (Z : X → ℝ) (G : Tri B → Prop) (g : X → Tri B → J → ℝ)
    (j : J) (x : X) : 0 ≤ row Z G g j x :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem col_nonneg (z : ι → A → B → J → ℝ) (j : J) (a : ι) : 0 ≤ col z j a :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

theorem piece_sq (z : ι → A → B → J → ℝ) (j : J) (a b c : ι) :
    (𝔼 s, 𝔼 r, piece z a b c s r j ^ 2) =
      col z j a * col z j b * col z j c := by
  simp_rw [piece, mul_pow]
  calc
    _ = 𝔼 s : Tri A, (𝔼 r, z a s.1 r j ^ 2) *
        (𝔼 r, z b s.2.1 r j ^ 2) * (𝔼 r, z c s.2.2 r j ^ 2) := by
      apply expect_congr rfl
      intro s _
      exact tri_product (fun r => z a s.1 r j ^ 2) (fun r => z b s.2.1 r j ^ 2)
        (fun r => z c s.2.2 r j ^ 2)
    _ = _ := tri_product (fun s => 𝔼 r, z a s r j ^ 2) (fun s => 𝔼 r, z b s r j ^ 2)
      (fun s => 𝔼 r, z c s r j ^ 2)

variable {Z : X → ℝ}

private theorem pair_sq (x y : X) (GA : Tri A → Prop) (GB : Tri B → Prop)
    (z : ι → A → B → J → ℝ) (g : X → Tri B → J → ℝ)
    (g' : X → Tri A → J → ℝ) (j : J) (a b c : ι) :
    (𝔼 s, 𝔼 r, clip Z GB g x r j * clip Z GA g' y s j * piece z a b c s r j) ≤
      Real.sqrt ((row Z GB g j x * col z j a) *
        (row Z GA g' j y * (col z j b * col z j c))) := by
  have h := pair_cs (fun s r => clip Z GB g x r j * clip Z GA g' y s j)
    (fun s r => piece z a b c s r j)
  rw [piece_sq] at h
  simp_rw [mul_pow, ← expect_mul, ← mul_expect] at h
  refine h.trans_eq ?_
  congr 1
  unfold row
  ring

variable [AddCommGroup X] [Fintype ι]

theorem aux_bound (v : ι → X) (n : X) (hZ : ∀ x, 0 ≤ Z x)
    (GA : Tri A → Prop) (GB : Tri B → Prop)
    (z : ι → A → B → J → ℝ) (g : X → Tri B → J → ℝ)
    (g' : X → Tri A → J → ℝ) (j : J) (t : X) (a b c : ι) :
    let x := t - v a
    let y := n - t - v b - v c
    (𝔼 s, 𝔼 r, weight Z v n GA GB t a b c s r *
      (g x r j * g' y s j * piece z a b c s r j)) ≤
      Z x * Z y / Real.sqrt (d2 Z v t * d3 Z v (n-t)) *
        Real.sqrt ((row Z GB g j x * col z j a) *
          (row Z GA g' j y * (col z j b * col z j c))) := by
  intro x y
  have h := mul_le_mul_of_nonneg_left (pair_sq (Z := Z) x y GA GB z g g' j a b c)
    (div_nonneg (mul_nonneg (hZ x) (hZ y)) (Real.sqrt_nonneg (d2 Z v t * d3 Z v (n-t))))
  simp_rw [mul_expect] at h
  refine Eq.trans_le ?_ h
  apply expect_congr rfl
  intro s _
  apply expect_congr rfl
  intro r _
  by_cases hx : ok Z GB x r <;> by_cases hy : ok Z GA y s <;>
    simp [weight, clip, x, y] at hx hy ⊢ <;> simp [hx, hy]

end Five.Contract
