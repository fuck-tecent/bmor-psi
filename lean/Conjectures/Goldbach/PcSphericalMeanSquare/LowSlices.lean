import Conjectures.Goldbach.PcSphericalMeanSquare.CellEst

namespace SphMS.SpherePC
noncomputable section
open Finset Real Filter UniformPC PCSphere PCDist

variable {h b : ℕ} {t : Fin h → Finset ℕ} {N e : ℤ} {Y : Plan (Fin h) → Plan (Fin h)}

theorem low_stop (h : ℕ) : h_low h ≤ stop h := by
  unfold h_low stop; omega

theorem low_full (h : ℕ) : h_low h ≤ h := (low_stop _).trans (Nat.sub_le ..)

def atLow (i : Fin (h_low h)) : Fin h := ⟨i.val,i.isLt.trans_le (low_full h)⟩

def atHigh (i : Fin (h-h_low h)) : Fin h := ⟨h_low h + i.val,by omega⟩

def highD (x : Plan (Fin h)) := fun i => x (atHigh i)
def lowD (x : Plan (Fin h)) := fun i => x (atLow i)
def lowT (t : Fin h → Finset ℕ) := fun i => t (atLow i)
def liftD (x : Plan (Fin h)) (u : Plan (Fin (h_low h))) := join_hl h (h_low h) u (highD x)

theorem low_lift (x u) : lowD (liftD (h:=h) x u) = u := by
  funext i; simp [lowD,liftD,join_hl,atLow,i.isLt]

theorem high_lift (x u) : highD (liftD (h:=h) x u) = highD x := by
  funext i
  simp [highD,liftD,join_hl,atHigh]

theorem rebuild (x : Plan (Fin h)) : liftD x (lowD x) = x := by
  funext j
  unfold liftD join_hl
  split
  · rfl
  · next hj =>
    exact congrArg x (Fin.ext (Nat.add_sub_of_le (le_of_not_gt hj)))

theorem lift_mem {x : Plan (Fin h)} (hx : x ∈ grid t) {u}
    (hu : u ∈ grid (lowT t)) : liftD x u ∈ grid t := by
  refine mem.mpr fun j => ?_
  unfold liftD join_hl
  split
  · next hj => exact mem.mp hu ⟨j.val,hj⟩
  · next hj =>
    have he : atHigh (h:=h) ⟨j.val-h_low h,by omega⟩ = j :=
      Fin.ext (Nat.add_sub_of_le (le_of_not_gt hj))
    unfold highD
    rw [he]; exact mem.mp hx j

theorem mean_low {x} (hx : x ∈ grid t) (f : Plan (Fin h) → ℝ) :
    mean ((grid t).filter fun y => highD y = highD x) f =
      mean (grid (lowT t)) (fun u => f (liftD x u)) := by
  refine mean_bijection (liftD x) lowD (fun u hu =>
    ⟨mem_filter.mpr ⟨lift_mem hx hu,high_lift ..⟩,low_lift ..⟩) ?_ _
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  refine ⟨mem.mpr (fun i => mem.mp hy (atLow i)),?_⟩
  unfold liftD
  rw [← he]
  exact rebuild y

theorem lift_val (b) (x : Plan (Fin h)) (u) :
    value b (liftD x u) = valD b (highD x) * Y_cut b h + valD b u :=
  valD_join_hl b (low_full h) u (highD x)

theorem Frame.blocks (hf : Frame b t N e Y) {x} (hx : x ∈ grid t)
    {u} (hu : u ∈ grid (lowT t)) :
    (∃ j < Y_cut b h, value b (liftD x u) = valD b (highD x)*Y_cut b h+j) ∧
    (∃ j < Y_cut b h, value b (Y (liftD x u)) = valD b (highD (Y x))*Y_cut b h+j) := by
  have hm := lift_mem hx hu
  constructor
  · refine ⟨valD b u,?_,lift_val ..⟩
    have h1 : ∀ i, lowD (liftD x u) i < b := fun i => hf.cell.lt hm (atLow i)
    rw [low_lift] at h1
    exact value_lt _ _ h1
  · let y := Y (liftD x u)
    have he : highD y = highD (Y x) := funext fun i =>
      hf.digit _ _ (atHigh i) (congrFun (high_lift x u) i)
    have h1 : ∀ i, lowD y i < b := fun i => hf.bounds _ hm (atLow i)
    refine ⟨valD b (lowD y),value_lt _ _ h1,?_⟩
    have hh := lift_val b y (lowD y)
    rwa [rebuild,he] at hh

def lowPrice (b h : ℕ) (N : ℤ) :=
  ((rad_divs b).card:ℝ)^2 *
    (if N = 0 then 63 * (PCFourier.logs (b ^ h)) ^ 3 else 65/4 * sing N)

def LowCorr (b h : ℕ) :=
  ∀ (t : Fin h → Finset ℕ) (N e : ℤ) (Y : Plan (Fin h) → Plan (Fin h)),
    Frame b t N e Y → ∀ x ∈ grid t,
    |mean (grid (lowT t)) (fun u =>
      LambdaQR (Q_cut (b^h)) (value b (liftD x u)) *
      LambdaQR (Q_cut (b^h)) (value b (Y (liftD x u))))| ≤ lowPrice b h N

theorem low_corr (hb : 100 ≤ b) : ∀ᶠ h : ℕ in atTop, LowCorr b h := by
  obtain ⟨H,hH,ht⟩ := LambdaQZ_low_box_corr b hb
  filter_upwards [eventually_ge_atTop H] with h hh
  intro t N e Y hf x hx
  have hp : 1 ≤ h_low h := (cut_exponents_spec (hH.trans hh)).1
  choose l v hl using fun i => (hf.cell (atLow i)).1
  have he : lowT t = fun i => Icc (l i) (v i) := funext fun i => (hl i).1
  have hv (i) : l i ≤ v i := by
    have hm := (hf.cell (atLow i)).2.1
    rw [(hl i).1,Nat.card_Icc] at hm
    omega
  have hc := ht h hp l v e (↑(valD b (highD x) * Y_cut b h : ℕ)) N hh (hv _) hf.sign.symm
    (by
      intro i hi
      dsimp only
      rw [dite_eq_left hi,← (hl _).1]
      exact ((hf.cell (atLow (h:=h) ⟨i+1,by omega⟩)).2.2 (show i+1 < stop h from
        lt_of_lt_of_le (by omega : i+1 < h_low h) (low_stop _))).1)
  let F := fun (u : Plan (Fin (h_low h))) => LambdaQZ (Q_cut (b^h))
      (↑(valD b (highD x) * Y_cut b h : ℕ) + (valD b u:ℤ)) *
    LambdaQZ (Q_cut (b^h)) (N + e * (↑(valD b (highD x) * Y_cut b h : ℕ) + (valD b u:ℤ)))
  have hh' : |mean (grid (lowT t)) F| ≤ lowPrice b h N := by
    rw [he]; exact hc
  refine le_trans (le_of_eq (congrArg abs (mean_eq ?_))) hh'
  intro u hu
  rw [← LambdaQZ_nat,← LambdaQZ_nat,hf.affine _ (lift_mem hx hu),lift_val,Nat.cast_add]

end
end SphMS.SpherePC
