import Conjectures.Goldbach.PcSphericalMobiusParity.SphLinks

open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β : Type} {h r d : ℕ} {π : Equiv.Perm (Fin r)} {s t : Box h} {V U : Finset (Fin h)}
  {f : Two h → ℝ}

theorem pr_abs [DecidableEq β] {T : Finset α} {g : α → ℝ}
    (hg : ∀ x ∈ T, |g x| ≤ 1) (k : α → β) {x} (hx : x ∈ T) :
    |pr T k g x| ≤ 1 := by
  have hn : (fiber T k x).Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  rw [pr,mean,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((fiber T k x).card:ℝ)⁻¹)]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)) ?_
  exact (mean_le (s := fiber T k x) (f := fun x => |g x|) (g := fun _ => 1)
    (fun z hz => hg z (mem_filter.mp hz).1)).trans_eq (mean_const hn 1)

theorem batch_en (hf : ∀ u ∈ grid s ×ˢ grid t, |f u| ≤ 1) :
    en (grid (rows r s t)) (batch s t d V π f) ≤ (grid (rows r s t)).card := by
  refine (sum_le_sum (g := fun _ => (1:ℝ)) (s := grid (rows r s t)) ?_).trans_eq (by simp)
  intro x hx
  have h : |batch s t d V π f x| ≤ 1 := by
    rw [batch,matrixVal,abs_prod]
    refine (prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun _ _ => abs_nonneg _) ?_).trans_eq (by simp)
    exact fun j _ => pr_abs hf _ (mem.mp ((matChart s t π).onV _ hx) j)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) h

theorem chart_tst {S : Finset α} {T : Finset β} (ch : Chart S T) (f g : α → ℝ) :
    tst S f g = tst T (fun x => f (ch.u x)) (fun x => g (ch.u x)) := ch.sum _

def Dual (s t : Box h) (d r : ℕ) (U : Finset (Fin h)) (f : Two h → ℝ) (M : ℝ) :=
  let T := cube (grid s ×ˢ grid t) r
  ∀ g, stable T (fullKey d U) g → tst T (copies f) g ≤ (T.card:ℝ) * M

theorem batch_dual {g : Mat h r → ℝ} {M : ℝ} (hp : Pinned s t V)
    (hg : fix (rows r s t) (axisW h d r) U g)
    (ha : fix (rows r s t) (axisK h d π) (Vᶜ \ U) g) (hd : Dual s t d r U f M) :
    tst (grid (rows r s t)) (batch s t d V π f) g ≤
      ((grid (rows r s t)).card:ℝ) * M := by
  let K := tags d V
  let C := grid s ×ˢ grid t
  have he : (fun x => batch s t d V π f ((matChart s t π).u x)) =
      pr (cube C r) (multi K) (copies f) := by
    funext x
    rw [pr_cube,batch,matrixVal]
    exact prod_congr rfl fun j _ => congrArg (pr C K f) (show
      cols π ((matChart s t π).u x) j = x j by ext <;> simp [cols,matChart,uncols])
  rw [chart_tst (matChart s t π),he,(matChart s t π).card]
  exact (tst_move (copies f) (batch_stable hp hg ha)).le.trans (hd _ (batch_high hg π))

theorem batch_low {M : ℝ} (hp : Pinned s t V) (hv : V.card ≤ h/20000)
    (hd : ∀ U : Finset (Fin h), Uᶜ.card ≤ h/10000 → U ⊆ Vᶜ → Dual s t d r U f M) :
    Low (rows r s t) (axisW h d r) Vᶜ (h/20000) (((grid (rows r s t)).card:ℝ) * M)
      (batch s t d V π f) := by
  intro U hu hu' g hg
  obtain ⟨u,h1,h2,h3⟩ := improve (fixed_batch π (s := s) (t := t) (f := f)
    (V := V) (d := d)) hg
  have hx : Uᶜ.card ≤ h/10000 := by
    simp only [card_compl,Fintype.card_fin] at hu' ⊢
    omega
  exact h3.trans (batch_dual hp h1 h2 (hd U hx hu))

end CheckDD
