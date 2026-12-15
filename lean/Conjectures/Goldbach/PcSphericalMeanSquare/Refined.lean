import Conjectures.Goldbach.PcSphericalMeanSquare.Thin
import Conjectures.Goldbach.PcSphericalMeanSquare.Cyclic2
import Conjectures.Goldbach.PcSphericalMeanSquare.Product3

namespace SphMS.SpherePC
noncomputable section
open CarryGap Finset Real Function Filter PCDist

structure Tune where
  κ : ℝ
  k : ℕ
  T : ℕ
  pos : 0 < κ
  small : 4 * κ ≤ 1
  big : 100000 ≤ k
  fit : 4 ≤ κ * k
  cost : 16 ≤ (((k:ℝ)⁻¹)^2 * exp (-50000)) * T

def Tune.early (t : Tune) (b d h : ℕ) := DD b d h (exp (-8*t.κ*h))

theorem tune : ∃ t : Tune, ∀ (b d K : ℕ), Cases b d K →
    ∀ᶠ h : ℕ in atTop, t.early b d h := by
  obtain ⟨c,hc,he⟩ := CheckDD.independent
  let κ := min (c/16) (1/4)
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκc : 16*κ ≤ c := by linarith [show κ ≤ c/16 from min_le_left ..]
  have hκ1 : 4*κ ≤ 1 := by linarith [show κ ≤ 1/4 from min_le_right ..]
  obtain ⟨n,hn⟩ := exists_nat_gt (4/κ)
  let k := max 100000 n
  have hk : 100000 ≤ k := le_max_left _ _
  have hk0 : 0 < k := by omega
  have hfit : 4 ≤ κ * k := by
    have hnk : (n:ℝ) ≤ k := Nat.cast_le.mpr (le_max_right ..)
    rw [mul_comm]; exact ((div_lt_iff₀ hκ).mp (hn.trans_le hnk)).le
  let u := ((k:ℝ)⁻¹)^2 * exp (-50000)
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨T,hT⟩ := exists_nat_gt (16/u)
  refine ⟨⟨κ,k,T,hκ,hκ1,hk,hfit,by rw [mul_comm]; exact ((div_lt_iff₀ hu).mp hT).le⟩,?_⟩
  intro b d K hbase
  obtain ⟨C,H,hC,hdd⟩ := he b d K hbase
  obtain ⟨N,hN⟩ := exists_nat_gt (C/(8*κ))
  filter_upwards [eventually_ge_atTop (max H N)] with h hh
  have hl : C * exp (-c*h) ≤ exp (-8*κ*h) := by
    have hN' := (div_lt_iff₀ (by positivity : 0 < 8*κ)).mp
      (hN.trans_le (Nat.cast_le.mpr (show N ≤ h by omega)))
    refine (mul_le_mul_of_nonneg_right (show C ≤ exp (8*κ*h) by
      linarith [add_one_le_exp (8*κ*h)]) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hκc (Nat.cast_nonneg (α:=ℝ) h)]
  intro V x y s m F hv hx hy hf t g hg
  exact (hdd h (by omega) V x y s m F hv hx hy hf g hg).trans
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))

namespace Tune
variable (t : Tune)
theorem kp : 0 < t.k := lt_of_lt_of_le (by decide) t.big
theorem inv_le : (t.k:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr t.kp)
theorem inv_rate : (t.k:ℝ)⁻¹ ≤ t.κ := by
  rw [inv_le_iff_one_le_mul₀ (by exact_mod_cast t.kp : 0 < (t.k:ℝ))]
  linarith [t.fit]
def norm (h : ℕ) := exp (t.κ/4*h)
def Normal (b h : ℕ) (f : ℕ → ℝ) := Flat (b^h) (fun x => f x / t.norm h)

end Tune

theorem geometric {n h : ℕ} {X κ q : ℝ} (hκ : 4*κ ≤ 1)
    (hq : 0 < q) (hq1 : q ≤ 1)
    (ha : X ≤ (q^2 * exp (-50000))^n)
    (hb : n ≤ h/50000 → X ≤ exp (-8*κ*h)) :
    X ≤ q^n * exp (-4*κ*h) := by
  rw [mul_pow,← pow_mul,mul_comm 2 n,pow_mul,← exp_nat_mul] at ha
  by_cases hn : n ≤ h/50000
  · have hp : X ≤ (q^n)^2 := ha.trans (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])))
    have he : X ≤ exp (-4*κ*h)^2 := by
      rw [← exp_nat_mul,show (↑(2:ℕ):ℝ) * (-4*κ*h) = -8*κ*h by push_cast; ring]
      exact hb hn
    rcases le_total (q^n) (exp (-4*κ*h)) with h|h
    · exact hp.trans (by rw [sq]; gcongr)
    · exact he.trans (by rw [sq]; gcongr)
  · have hn' : (h:ℝ) ≤ 50000*(n:ℝ) := by exact_mod_cast (show h ≤ 50000*n by omega)
    refine ha.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · rw [sq]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq.le hq1)
    · rw [exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg (α:=ℝ) h)]

namespace Cfg
variable {h : ℕ} (a : Cfg h) (t : Tune)

theorem refined (hc : a.cutoff = t.T) (hd : t.early a.b a.d h)
    {F} (hf : Flat (a.b^h) F) (σ) {U : Finset (Fin h)}
    (hU : U ⊆ a.J) (hu : Uᶜ.card ≤ h/50000) {g} (hg : a.mdl.fixed U g) :
    a.mdl.test (a.both σ F) g ≤ exp (-3*t.κ*h) := by
  let q := (t.k:ℝ)⁻¹
  have hq : 0 < q := inv_pos.mpr (Nat.cast_pos.mpr t.kp)
  have hq1 : q ≤ 1 := t.inv_le
  have ht (i) (_ : i ∈ U) : 16 ≤ (q^2 * exp (-50000)) * (a.mdl.s i).cutoff := by
    change 16 ≤ _ * (a.cutoff:ℝ)
    rw [hc]; exact t.cost
  rw [a.mdl.sum_part U]
  calc
    _ ≤ ∑ V ∈ U.powerset, q^V.card * exp (-4*t.κ*h) := by
      refine sum_le_sum fun V hv => geometric t.small hq hq1
        (a.mdl.part_le (by positivity) (mem_powerset.mp hv) hU ht (a.both_le σ hf.1) g) ?_
      intro hn
      refine a.projected hd hf σ ?_ (a.mdl.part_whole hg V)
      have he : (U \ V)ᶜ ⊆ Uᶜ ∪ V := by
        intro i hi
        by_cases h : i ∈ U
        · exact mem_union_right _ (Classical.byContradiction fun hn => mem_compl.mp hi (Finset.mem_sdiff.mpr ⟨h,hn⟩))
        · exact mem_union_left _ (mem_compl.mpr h)
      have := (card_le_card he).trans (card_union_le ..)
      omega
    _ = (1+q)^U.card * exp (-4*t.κ*h) := by
      rw [← sum_mul]
      have e := prod_one_add (f := fun _ => q) U
      simp only [prod_const] at e
      rw [e]
    _ ≤ _ := by
      have hn := card_le_univ U
      rw [Fintype.card_fin] at hn
      have he : 1+q ≤ exp t.κ := by
        linarith [show q ≤ t.κ from t.inv_rate,add_one_le_exp t.κ]
      refine (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀
        (show 1 ≤ 1+q by linarith) hn).trans
          (pow_le_pow_left₀ (by positivity) he h)) (exp_pos _).le).trans ?_
      rw [← exp_nat_mul,← exp_add]
      exact le_of_eq (congrArg exp (by ring))

end Cfg
end
end SphMS.SpherePC
