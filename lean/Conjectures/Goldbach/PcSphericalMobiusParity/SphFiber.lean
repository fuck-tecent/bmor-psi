import Conjectures.Goldbach.PcSphericalMobiusParity.SphCycle

open Finset Function SpherePC CycleBox
noncomputable section
namespace CheckDD

variable {α β γ δ ν μ : Type} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
  [DecidableEq μ]

structure Chart (s : Finset α) (t : Finset ν) where
  u : ν → α
  v : α → ν
  onU : ∀ y ∈ t, u y ∈ s
  onV : ∀ x ∈ s, v x ∈ t
  uv : ∀ x ∈ s, u (v x) = x
  vu : ∀ y ∈ t, v (u y) = y

variable {s : Finset α} {t : Finset ν} {k : α → β} {l : ν → μ} {p : α → δ} {z : α}

theorem Chart.sum (c : Chart s t) (f : α → ℝ) :
    ∑ x ∈ s, f x = ∑ y ∈ t, f (c.u y) :=
  sum_bij' (fun x _ => c.v x) (fun y _ => c.u y) c.onV c.onU c.uv c.vu
    (fun x h => congrArg f (c.uv x h).symm)

def Refines (s : Finset α) (k : α → β) (p : α → δ) :=
  ∀ x ∈ s, ∀ y ∈ s, k y = k x → p y = p x

def Maps (c : Chart s t) (k : α → β) (l : ν → μ) :=
  ∀ x ∈ t, ∀ y ∈ t, k (c.u y) = k (c.u x) ↔ l y = l x

theorem pr_chart (c : Chart (fiber s p z) t) (hz : z ∈ s)
    (hk : Refines s k p) (hc : Maps c k l) (f : α → ℝ) {x} (hx : x ∈ t) :
    pr s k f (c.u x) = pr t l (fun y => f (c.u y)) x := by
  have hu := mem_filter.mp (c.onU x hx)
  have ha (w) (hw : w ∈ fiber s k (c.u x)) : w ∈ fiber s p z :=
    mem_filter.mpr ⟨(mem_filter.mp hw).1,(hk _ hu.1 w (mem_filter.mp hw).1
      (mem_filter.mp hw).2).trans hu.2⟩
  have h1 (w) (hw : w ∈ fiber s k (c.u x)) : c.v w ∈ fiber t l x :=
    mem_filter.mpr ⟨c.onV w (ha w hw),(hc x hx _ (c.onV _ (ha w hw))).mp
      (by rw [c.uv _ (ha w hw)];exact (mem_filter.mp hw).2)⟩
  have h2 (y) (hy : y ∈ fiber t l x) : c.u y ∈ fiber s k (c.u x) :=
    mem_filter.mpr ⟨(mem_filter.mp (c.onU y (mem_filter.mp hy).1)).1,
      (hc x hx _ (mem_filter.mp hy).1).mpr (mem_filter.mp hy).2⟩
  let d : Chart (fiber s k (c.u x)) (fiber t l x) :=
    ⟨c.u,c.v,h2,h1,fun w hw => c.uv _ (ha w hw),fun y hy => c.vu _ (mem_filter.mp hy).1⟩
  have eq : (fiber s k (c.u x)).card = (fiber t l x).card :=
    card_bij' (fun w _ => c.v w) (fun y _ => c.u y) h1 h2 d.uv d.vu
  rw [pr,pr,mean,mean,eq,d.sum f]

variable {a b : α → β} {w : α → γ} {r : ℕ} {hr : 2 ≤ r} {q : ℝ}

def LocalCharts (s : Finset α) (a b : α → β) (w : α → γ) (p : α → δ) (r : ℕ) (hr : 2 ≤ r) :=
  ∀ z ∈ s, ∃ L : Fin (2*r) → ℕ, (∀ i, 2 ≤ L i) ∧ (∀ i j, L i ≤ L j + 1) ∧
    ∃ c : Chart (fiber s p z) (cyc L), Maps c a (first r) ∧ Maps c b (second r hr) ∧
      Maps c w total

theorem chart_gap (hgap : CycleGap r hr q) (ha : Refines s a w) (hb : Refines s b w)
    (hw : Refines s w p) (h : LocalCharts s a b w p r hr) : Gap s a b w q := by
  refine ⟨ha,?_⟩
  intro f hf g
  have hg : stable s b g := by
    intro x hx y hy he
    exact congrArg₂ (· - ·) (hf x hx y hy he) (pr_same s w f (hb x hx y hy he))
  have hh : Refines s a p := fun x hx y hy e => hw x hx y hy (ha x hx y hy e)
  rw [en,en,← partition_sum s p,← partition_sum s p (fun x => g x ^ 2),mul_sum]
  refine sum_le_sum ?_
  intro v hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  obtain ⟨L,hL,hL',c,h₁,h₂,h₃⟩ := h z hz
  let u := fun x => g (c.u x)
  have ue (x) (hx : x ∈ cyc L) :
      u x = f (c.u x) - pr (cyc L) total (fun y => f (c.u y)) x := by
    exact congrArg (f (c.u x) - ·) (pr_chart c hz hw h₃ f hx)
  have hu (n : ℕ) : ∑ x ∈ (cyc L).filter (fun x => total x = n), u x = 0 :=
    (sum_congr rfl fun x hx => ue x (mem_filter.mp hx).1).trans (pr_cancel ..)
  have hs : stable (cyc L) (second r hr) u := by
    intro x hx y hy he
    exact hg _ (mem_filter.mp (c.onU _ hx)).1 _ (mem_filter.mp (c.onU _ hy)).1
      ((h₂ x hx y hy).mpr he)
  have eu (x) (hx : x ∈ cyc L) : pr s a g (c.u x) =
      pr (cyc L) (first r) (pr (cyc L) (second r hr) u) x := by
    rw [pr_chart c hz hh h₁ g hx]
    exact congrArg (_ * ·) (sum_congr rfl (fun y hy => (st_eq hs (mem_filter.mp hy).1).symm))
  change (∑ x ∈ fiber s p z, pr s a g x ^ 2) ≤ q * ∑ x ∈ fiber s p z, g x ^ 2
  rw [c.sum,c.sum (fun x => g x ^ 2)]
  exact le_trans (le_of_eq (sum_congr rfl (fun x hx => congrArg (· ^ 2) (eu x hx))))
    (hgap L hL hL' u hu)

end CheckDD
