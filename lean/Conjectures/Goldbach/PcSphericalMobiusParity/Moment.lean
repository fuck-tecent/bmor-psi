import Conjectures.Goldbach.PcSphericalMobiusParity.Supply
import Conjectures.Goldbach.PcUniformShiftMoments

open Finset Real PCDist
noncomputable section
namespace SpherePC

def singular (z : ℤ) := if z = 0 then 0 else Pc4.sing z.natAbs

def Moment (b d h : ℕ) (M : ℝ) :=
  ∀ (A : Finset (Fin h)) (x : ℤ) (sg : Fin h → ℤ), h ≤ 200000*A.card →
    (∀ i, (sg i).natAbs = 1) →
    (∀ i ∈ A, (x + (d:ℤ)*sg i * (b:ℤ)^i.val).natAbs ≤ 2*b^h) →
    ∑ i ∈ A, singular (x + (d:ℤ)*sg i * (b:ℤ)^i.val)^2 ≤ (A.card:ℝ)*M

theorem moment_exists {b d K : ℕ} (hbase : Cases b d K) :
    ∃ M : ℝ, 0 < M ∧ ∀ h : ℕ, 0 < h → Moment b d h M := by
  have hd : d = 1 ∨ d = 2 := by unfold Cases at hbase; omega
  obtain ⟨M,hM,ht⟩ := Conjectures.Goldbach.PcUniformShiftMoments.1 b d 1 2
    (1/200000) (base_large hbase) hd le_rfl (by norm_num) (by norm_num) (by norm_num)
  refine ⟨M,hM,?_⟩
  intro h hp A x sg ha hs he
  have hw : 1/200000*(h:ℝ) ≤ A.card := by
    have hw' : (h:ℝ) ≤ 200000*A.card := by exact_mod_cast ha
    linarith
  have hp' : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (by omega)
  have hu := ht h A x (fun i => {sg i}) hp hw (fun i _ => ⟨singleton_nonempty _,by
    intro u hu
    rw [mem_singleton] at hu
    subst u
    exact ⟨Int.natAbs_pos.mp (by rw [hs]; decide),(hs i).le⟩⟩)
    (by intro i hi u hu; rw [mem_singleton] at hu; subst u; exact he i hi)
  simp only [card_singleton,Nat.cast_one,inv_one,sum_singleton,one_mul,Real.rpow_two] at hu
  exact (inv_mul_le_iff₀ hp').mp hu

variable {h : ℕ} {a : Cfg h} (L : Blocks a)

theorem Blocks.mark_count : (L.marks.card:ℝ) ≤ (h:ℝ)^2 := by
  have h1 : L.A.card ≤ h := by simpa using card_le_univ L.A
  have h2 : L.B.card ≤ h := by simpa using card_le_univ L.B
  rw [marks,card_product,sq]
  exact_mod_cast Nat.mul_le_mul h1 h2

theorem Blocks.moment {M : ℝ} (hm : Moment a.b a.d h M) (σ) {r}
    (hr : r ∈ grid a.mdl.plans) {u} (hu : u ∈ L.marks) :
    ∑ v ∈ L.marks, singular (a.diff σ r u v)^2 ≤ (L.marks.card:ℝ)*M := by
  rw [marks,sum_product,sum_comm,card_product,Nat.cast_mul]
  calc
    _ ≤ ∑ _k ∈ L.B, (L.A.card:ℝ)*M := by
      refine sum_le_sum ?_
      intro k hk
      let x := a.jump σ r k - a.shift σ r u
      let sg := fun i => stepSign (σ i) (r i)
      have eq (i) : a.diff σ r u (i,k) = x + (a.d:ℤ) * sg i * (a.b:ℤ)^i.val := by
        dsimp only [x,sg,Cfg.diff,Cfg.shift,Cfg.jump]
        ring
      simp_rw [eq]
      refine hm L.A x sg L.wa (fun i => sign_abs ..) ?_
      intro i hi
      rw [← eq i]
      exact (Cfg.diff_size L σ hr hu (mem_product.mpr ⟨hi,hk⟩)).1
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end SpherePC
