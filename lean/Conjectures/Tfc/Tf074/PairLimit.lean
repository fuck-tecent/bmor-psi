import Conjectures.Tfc.Tf074.Normalize

/- Two distinct centered states converging to a common hard cap
would give a nonzero bounded continuous radial Jacobi field. -/
open TF075Prior TF075Prior.TfcTf000 TF075Prior.Scout072 MeasureTheory Filter Set Near75
open scoped Topology ENNReal
noncomputable section
namespace Pair74
variable {a p q d : ℕ → ℝ} {v w : ℕ → X → ℝ} {u W : X → ℝ}

lemma density_limit (hv : Captured a p q v u) (hw : Captured a p q w u)
    (hl : ∀ y, Tendsto (fun n => fieldDiff (a n) (p n) (v n) (w n) (d n) y) atTop (𝓝 (W y))) :
    ∀ᵐ y ∂volume, Tendsto (fun n => density (p n) (v n) (w n) (d n) y)
      atTop (𝓝 (jdens u y * W y)) := by
  filter_upwards [pot_ne_one_ae hv.hard] with y hy
  have h := hv.prof.toWindow
  have hx (n : ℕ) : 0 < root (p n) (v n y) := root_pos (hv.prof.pos n y)
  have hz (n : ℕ) : 0 < root (p n) (w n y) := root_pos (hw.prof.pos n y)
  have lim := secantLimit (d:=d) (W:=W y) (times_top h) (times_large h)
    (exp_lim h) (fun n => (exp_bounds h n).1) hx hz (pot_pos hv.hard y) hy
    (hv.prof.scalar (x:=y) (hv.lim y)) (hw.prof.scalar (x:=y) (hw.lim y))
    ((hv.lim y).congr' (Eventually.of_forall fun n => hv.prof.law n y))
    ((hw.lim y).congr' (Eventually.of_forall fun n => hw.prof.law n y))
    ((hl y).congr' (Eventually.of_forall fun n => diff_law hv.prof hw.prof n (d n) y))
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [root_pow (h.pb n).2 (hv.prof.pos n y),root_pow (h.pb n).2 (hw.prof.pos n y)]
  rfl

lemma rigidity (hv : Captured a p q v u) (hw : Captured a p q w u)
    (hne : ∀ n, v n ≠ w n) (hj : JacobiGoal) : False := by
  choose d hd using fun n => normalize hv.prof hw.prof n (hne n)
  obtain ⟨m,hm⟩ := envelope hv.prof (moment_bound hv.prof)
  obtain ⟨k',hk⟩ := envelope hw.prof (moment_bound hw.prof)
  let g := fun n => density (p n) (v n) (w n) (d n)
  have hg : ∀ n, under (fun y => 2*(m y+k' y)) (g n) := dominate hv.prof hw.prof hm hk hd
  have hG := hm.guard.paired hk.guard
  obtain ⟨i,hi,Z,hZ,hl,hn⟩ := conv_compact hv.prof.al hG hg
  have hlim (x : X) : Tendsto
      (fun n => fieldDiff (a (i n)) (p (i n)) (v (i n)) (w (i n)) (d (i n)) x)
      atTop (𝓝 (Z x)) := hl x
  have hneZ : Z ≠ 0 := hn (fun n => (hd n).peak)
  have hr (x y : X) (he : ‖x‖ = ‖y‖) : Z x = Z y :=
    tendsto_nhds_unique ((hlim x).congr' (Eventually.of_forall fun n =>
      radial hv.prof hw.prof (i n) (d (i n)) x y he)) (hlim y)
  have hb (x : X) : |Z x| ≤ 1 :=
    le_of_tendsto (hlim x).abs (Eventually.of_forall fun n => (hd (i n)).bound x)
  have hdens := density_limit (W:=Z) (d:=d ∘ i) (hv.subseq hi) (hw.subseq hi) hlim
  apply hneZ
  apply hj u hv.hard Z hr hZ ⟨1,hb⟩
  intro x
  have ht := conv_tendsto (hv.prof.al.comp hi.tendsto_atTop) hG (fun n => hg (i n))
    (f:=fun y => jdens u y * Z y) hdens x
  refine (tendsto_nhds_unique (hl x) ht).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun y => (mul_assoc _ _ _).symm)

theorem uniform_uniqueness (hb : RowGoal) (hj : JacobiGoal) : Claim := by
  by_contra h
  obtain ⟨a,p,q,v,w,u,hv,hw,hne⟩ := common_limit h hb
  exact rigidity hv hw hne hj

end Pair74
