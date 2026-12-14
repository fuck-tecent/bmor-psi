import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridScore
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridCert
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridCard
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridCover

/-! Sum the individual bounds over a fixed finite subdivision. -/
open Filter Finset WangSieve
open scoped Classical
noncomputable section
namespace PM.Grid

theorem mesh_lower {r : Mesh} {a A b B : ℝ}
    (hr : r.Inside a A b B) :
    ∀ᶠ N : ℕ in atTop, Even N → 0.9988 * ((r.total:ℝ)/Q) ≤ whole a A b B N := by
  have hc : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range r.n, ∀ j ∈ range r.n, Even N →
      0.9988 * (((r.box i j).score : ℝ)/Q) ≤ Count.normal (r.box i j).cell N :=
    (eventually_all_finset _).mpr fun i _ => (eventually_all_finset _).mpr fun j _ =>
      Box.box_bound (r.box i j)
  filter_upwards [hc,eventually_ge_atTop 2] with N hc hN he
  refine le_trans ?_ (cover hr hN)
  simp only [Mesh.total, Nat.cast_sum, sum_div, mul_sum]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => hc i hi j hj he

private theorem card_far (N m : ℕ) (hN : 2 ≤ N) :
    (ordered N m (9/100) (31/200) (25/128) (29/125)).card =
    (interval N m (25/128) (29/125) ×ˢ interval N m (9/100) (31/200)).card := by
  have h : ordered N m (9/100) (31/200) (25/128) (29/125) =
      interval N m (9/100) (31/200) ×ˢ interval N m (25/128) (29/125) := by
    refine filter_true_of_mem fun z hz => ?_
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    have hlt : (z.1 : ℝ) < (N : ℝ) ^ (31/200 : ℝ) := (mem_filter.mp h1).2.2
    have hle : (N : ℝ) ^ (25/128 : ℝ) ≤ (z.2 : ℝ) := (mem_filter.mp h2).2.1
    exact Nat.cast_lt.mp (hlt.trans_le ((Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)).trans hle))
  rw [h, card_product, card_product, Nat.mul_comm]

def normalized (weight : ℕ → ℕ → ℝ) (N : ℕ) :=
  (∑ p ∈ range N, if p ∈ primeInputs N ∧ hasSurvived N (N-p)
      then weight N (N-p) else 0) / H N

def lowerLimit (a : ℝ) (f : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → a - ε ≤ f N

private theorem lower_of_mesh {r : Mesh} {a A b B v : ℝ}
    (hr : r.Inside a A b B) {w : ℕ → ℕ → ℝ}
    (hw : ∀ N m : ℕ, 2 ≤ N → ((ordered N m a A b B).card : ℝ) = w N m)
    (hv : v ≤ 0.9988 * ((r.total : ℝ)/Q)) :
    lowerLimit v (normalized w) := by
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [mesh_lower hr, eventually_ge_atTop 2] with N hn hN he
  refine (sub_le_self _ hε.le).trans (hv.trans ((hn he).trans ?_))
  simp only [whole,normalized,fun m => hw N m hN,le_refl]

theorem lower_aa :
    lowerLimit (872214265541087 / 500000000000000 + 1103947732167 / 62500000000000)
      (normalized fun N m => (((interval N m (9/100) (31/200)).powersetCard 2).card : ℝ)) := by
  refine lower_of_mesh (r:=aa) (a:=9/100) (A:=31/200) (b:=9/100) (B:=31/200)
    ?_ (fun N m _ => by rw [card_same]) ?_
  · constructor <;> norm_num [aa,Mesh.x,Mesh.y,M,K]
  · rw [aa_total]
    norm_num [Q]

theorem lower_ab :
    lowerLimit (1382621979308897 / 1000000000000000 + 5986965065431 / 1000000000000000)
      (normalized fun N m => ((interval N m (31/200) (25/128) ×ˢ interval N m (9/100) (31/200)).card : ℝ)) := by
  refine lower_of_mesh (r:=ab) (a:=9/100) (A:=31/200) (b:=31/200) (B:=25/128)
    ?_ (fun N m _ => by rw [card_sep]) ?_
  · constructor <;> norm_num [ab,Mesh.x,Mesh.y,M,K]
  · rw [ab_total]
    norm_num [Q]

theorem lower_ac :
    lowerLimit (178112306973303 / 250000000000000)
      (normalized fun N m => ((interval N m (25/128) (29/125) ×ˢ interval N m (9/100) (31/200)).card : ℝ)) := by
  refine lower_of_mesh (r:=ac) (a:=9/100) (A:=31/200) (b:=25/128) (B:=29/125)
    ?_ (fun N m hN => by rw [card_far N m hN]) ?_
  · constructor <;> norm_num [ac,Mesh.x,Mesh.y,M,K]
  · rw [ac_total]
    norm_num [Q]

end PM.Grid
end
