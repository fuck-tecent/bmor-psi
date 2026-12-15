import Conjectures.Goldbach.PcSphericalMobiusParity.SphIndependent

open Finset SpherePC Real PCDist
noncomputable section
namespace CheckDD

variable {b d h K : ℕ} {s m x y : Fin h → ℕ} {V : Finset (Fin h)} {F : ℕ → ℝ}

theorem use_region {r : ℕ} (hb : 100 ≤ b)
    (hx : ∀ i ∈ V, x i < b ∧ y i < b)
    (hm : ∀ i ∉ V, s i + m i ≤ b ∧ Fits b d (m i)) (hf : Flat (b^h) F)
    {U : Finset (Fin h)} (hu : Uᶜ.card ≤ h/10000) (hs : U ⊆ Vᶜ) :
    Dual (region V x s m) (region V y s m) d r U
      (tens (read b F) (read b F)) (cost r b h (gain b h)) := by
  have h1 (i) (hi : i ∈ V) := (hx i hi).1
  have h2 (i) (hi : i ∈ V) := (hx i hi).2
  have h1' (z) (hz : z ∈ grid (region V x s m)) (i) := region_le h1 hm i _ (mem.mp hz i)
  have h2' (z) (hz : z ∈ grid (region V y s m)) (i) := region_le h2 hm i _ (mem.mp hz i)
  exact factor h1' h2' (fun z hz => hf.1 _ (value_lt _ _ (h1' z hz)))
    (fun z hz => hf.1 _ (value_lt _ _ (h2' z hz))) (by unfold gain; positivity)
    (region_small hb h1 hm hf hu hs) (region_small hb h2 hm hf hu hs)

theorem bounded {k : ℕ} {hr : 2 ≤ 2^(k+1)} {q A : ℝ} (hg : CycleGap (2^(k+1)) hr q)
    (hq : 0 < q) (hb : 100 ≤ b) (hd : d = 1 ∨ d = 2) (hp : 0 < A)
    (hc : q^(h/20000) + 2^h * cost (2^(k+1)) b h (gain b h) ≤ (((A^2)^(2^(k+1)))^2)) :
    DD b d h A := by
  intro V x y s m F hv hx hm hf t g hgn
  have h1 (i) (hi : i ∈ V) := (hx i hi).1
  have h2 (i) (hi : i ∈ V) := (hx i hi).2
  have h1' (z) (hz : z ∈ grid (region V x s m)) (i) := region_le h1 hm i _ (mem.mp hz i)
  have h2' (z) (hz : z ∈ grid (region V y s m)) (i) := region_le h2 hm i _ (mem.mp hz i)
  apply combine (k := k) (d := d) (f := read b F) (g := read b F) (all_pins V x y s m) hv
    (fun z hz => hf.1 _ (value_lt _ _ (h1' z hz)))
    (fun z hz => hf.1 _ (value_lt _ _ (h2' z hz)))
    (region_nonempty hb hm) (region_nonempty hb hm) hq.le hp
    (show 0 ≤ cost (2^(k+1)) b h (gain b h) by unfold cost gain; positivity)
    (all_gaps hg hb hd hm) (fun _ hu hs => use_region hb hx hm hf hu hs) hc g
  exact fun u h v h' e => hgn v h' u h e

theorem independent :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (b d K : ℕ), Cases b d K →
    ∃ C : ℝ, ∃ H : ℕ, 0 < C ∧ ∀ h ≥ H, DD b d h (C * exp (-κ * (h:ℝ))) := by
  have hr : 2 ≤ (2:ℕ)^(12+1) := by norm_num
  obtain ⟨q,hq,hq',hg⟩ := exists_gap _ hr
  obtain ⟨κ,hκ,hc⟩ := rate_ok (r := 2^(12+1)) hq hq' (by norm_num) (by norm_num)
  refine ⟨κ,hκ,?_⟩
  intro b d K hbase
  have hb := base_large hbase
  have hd : d = 1 ∨ d = 2 := by unfold Cases at hbase;omega
  refine ⟨2,40000,by norm_num,fun h hh => ?_⟩
  exact bounded (k := 12) hg hq hb hd (by positivity) (hc b h hb hh)

end CheckDD
