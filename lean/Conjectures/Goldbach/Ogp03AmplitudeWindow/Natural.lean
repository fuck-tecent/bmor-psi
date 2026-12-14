import Mathlib
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Cancel
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Auxiliary
import Conjectures.Goldbach.Ogp03AmplitudeWindow.PairEstimate

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Ogp.Amp


/-- The same positive-shift bound applies on initial segments and on intervals
whose length is at least a fixed negative power of the logarithm times X. -/
def Estimate (D K C : ℝ) (R : ℕ) (z : Params) : Prop :=
  ∀ (a T h q : ℕ) (b : ℤ) (f g : ℕ → ℂ),
    1 ≤ a → ((a+T:ℕ):ℝ) ≤ 3*z.X → z.X/z.L^D/2 ≤ T →
    1 ≤ h → (h:ℝ) ≤ z.L^K → 1 ≤ q → (q:ℝ) ≤ z.L^K →
    Raw f → Raw g → f 1 = 1 → g 1 = 1 →
    ‖∑ n ∈ (Ico a (a+T)).filter (fun n : ℕ => (n:ℤ) ≡ b [ZMOD (q:ℤ)]), f n * g (n+h)‖ ≤
      C * (1+z.U)^R * total z T q f g

set_option maxHeartbeats 800000 in
theorem natural {D K δ θ κ c : ℝ}
    (hd : 0 < D) (hK : 0 < K) (hd0 : 0 < δ) (hd1 : δ < 1)
    (hk : 0 < κ) (hkd : κ < δ) (hc : 2 ≤ c) (hgap : 0 < 1/2-κ/4-θ) :
    ∃ (R : ℕ) (B : ℝ), 0 < B ∧
      ∀ᶠ X : ℝ in atTop, Estimate D K B R ⟨X,δ,θ,κ,c⟩ := by
  obtain ⟨C,hC,hm⟩ := have_mertens
  let A := depth D K
  have ha : 1 ≤ A := (depth_ge hd hK).1
  have ha' : K ≤ A := (depth_ge hd hK).2
  have hk1 := hkd.trans hd1
  obtain ⟨k,k',hk0,hk0',hpr⟩ := progress hk hk1 hK (zero_lt_one.trans_le ha)
  obtain ⟨N,hn⟩ := eventually_atTop.mp (hpr.and (shift_below hk hk1 hK))
  refine ⟨degree k k',factor C A k k',factor_pos ..,?_⟩
  have hu := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [Big.eventually C δ θ κ c,cap_growth K,growth A,eventually_ge_atTop (N:ℝ),
    hu.eventually_ge_atTop (1/(1/2-κ/4-θ))] with X hb hg hs hN hu
  let z : Params := ⟨X,δ,θ,κ,c⟩
  change Big z C at hb
  change 8*z.L^K ≤ z.X at hg
  change z.L^A ≤ Real.exp (z.L/2) at hs
  change Estimate D K (factor C A k k') (degree k k') z
  have hu' : 1 ≤ (1/2-z.κ/4-z.θ)*z.U := (div_le_iff₀' hgap).mp hu
  intro a T h q b f g hap ht ht' hh hh' hq hq' hf hg' hf1 hg1
  obtain ⟨H,hx,hP,hend,hdv,r⟩ :=
    auxiliary (z:=z) hb hk hk1 hc hu' hg ha ha' ht hh hh' hq hq'
  obtain ⟨hr,hz⟩ := hn H (Nat.cast_le.mp (hN.trans hx))
  have hp := hz h hh hdv (hh'.trans
    (Real.rpow_le_rpow hb.lp.le r.fit.lH hK.le))
  have hprice : (H:ℝ)/z.L^A ≤ budget z T q :=
    Big.scale (z:=z) hb hd hK hP ht' hq hq'
  have htail : Real.exp (z.L/2) ≤ budget z T q := (Big.sqrt (z:=z) hb hx hs).trans hprice
  have hcan := cancel (z:=z) (b:=(b % q).toNat) hr r.fit hd0 hd1 hkd.le hK ha
    hap hend hh hdv hh' hq hq' hp hprice hf hg' hf1 hg1
  have hrest := r.rest (b:=(b % q).toNat) hf hg' hk0 hk0' hap hend hq hC hm hb ha hprice htail
  simp_rw [reduce_b hq]
  refine (hcan.trans (add_le_add le_rfl hrest)).trans ?_
  exact finish r.fit hb hm hf hg' T q k k' A

lemma normalize {z : Params} {C H : ℝ} {R q T : ℕ} {f g : ℕ → ℂ} {Z : ℝ}
    (hx : 1 ≤ z.L) (hc : 0 < C) (hp : 0 < H)
    (hq : 1 ≤ q) (ht : (T:ℝ) ≤ 2*H)
    (hn : Z ≤ C * (1+z.U)^R * total z T q f g) :
    (q:ℝ)/H * Z ≤ (2*C) * (1+z.U)^R * target z f g := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hu : 0 ≤ z.U := Real.log_nonneg hx
  have ht' : (T:ℝ)/H ≤ 2 := (div_le_iff₀ hp).mpr ht
  apply (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (q:ℝ)/H)).trans
  have h := mul_le_mul_of_nonneg_right ht'
    (mul_nonneg (by positivity : 0 ≤ C * (1+z.U)^R) (target_pos z f g).le)
  unfold total
  convert h using 1
  · field_simp
  · ring
end Ogp.Amp
