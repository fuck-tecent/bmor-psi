import Mathlib
open Real Finset
namespace DyadicGeometricBudget
private theorem first (N p:ℕ) (hN:2≤N) (hp:2≤p) :
    let f := fun a:ℕ => exp (-((p^(a+1):ℕ):ℝ)/(N:ℝ))
    Summable f ∧ (∑' a, f a) ≤ 2*(1+log (N:ℝ)) := by
  intro f
  let k := Nat.log 2 N
  have hNr : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN0 : N≠0 := by omega
  have hk : (k:ℝ)≤2*log (N:ℝ) := by
    have hpow : (2:ℝ)^k ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN0
    have hh := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hh
    have hlog : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  have ht (a:ℕ) : f (a+k) ≤ (1/2:ℝ)^a := by
    have hpN := Nat.lt_pow_succ_log_self (b:=2) (by decide) N
    have h1 : a ≤ (2:ℕ)^a := Nat.le_of_lt (Nat.lt_two_pow_self)
    have h2 : a*N≤p^(a+k+1) := calc
      a*N ≤ 2^a*2^(k+1) := Nat.mul_le_mul h1 hpN.le
      _ = 2^(a+k+1) := by rw [←pow_add]; congr 1
      _ ≤ _ := Nat.pow_le_pow_left hp _
    have h3 : (a:ℝ)*N≤((p^(a+k+1):ℕ):ℝ) := by exact_mod_cast h2
    have he : exp (-1) ≤ 1/2 := by
      rw [exp_neg]
      exact inv_le_comm₀ (exp_pos 1) (by norm_num) |>.mpr (by linarith [add_one_le_exp (1:ℝ)])
    calc
      f (a+k) ≤ exp ((a:ℝ)*(-1)) := by
        apply exp_le_exp.mpr
        rw [div_le_iff₀ hNr];linarith only [h3]
      _ = exp (-1)^a := exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le he _
  have hg : Summable fun a:ℕ => (1/2:ℝ)^a := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htail : Summable (fun a => f (a+k)) := hg.of_nonneg_of_le (fun _=> (exp_pos _).le) ht
  have hf : Summable f := (summable_nat_add_iff k).mp htail
  refine ⟨hf,?_⟩
  rw [←hf.sum_add_tsum_nat_add k]
  have ht2 := htail.tsum_le_tsum ht hg
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ)<1)] at ht2
  have hf1 : ∑ a ∈ range k, f a ≤ (k:ℝ) := calc
    _ ≤ ∑ _a ∈ range k, (1:ℝ) := by
      apply sum_le_sum;intro a _
      exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hNr.le)
    _ = _ := by simp
  linarith only [hk,hf1,ht2]

private theorem second (N d n:ℕ) (hN:2≤N) (hd:0<d) (hdN:d≤N) :
    let f := fun m:ℕ => if d ∣ n+m then exp (-(m:ℝ)/(N:ℝ)) else 0
    Summable f ∧ (d.totient:ℝ)*(∑' m,f m) ≤ 2*(N:ℝ) := by
  classical
  intro f
  let s : Set ℕ := {m | d∣n+m}
  let idx := fun m:s => m.val/d
  let x := (d:ℝ)/(N:ℝ)
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hx : 0<x := by dsimp [x];positivity
  have hx' : x≤1 := (div_le_one hn).mpr (by exact_mod_cast hdN)
  have hinj : Function.Injective idx := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ he
    change a/d=b/d at he
    change d∣n+a at ha
    change d∣n+b at hb
    have hm : a % d = b % d := Nat.ModEq.add_left_cancel' n (ha.modEq_zero_nat.trans hb.zero_modEq_nat)
    apply Subtype.ext
    change a=b
    rw [← Nat.div_add_mod a d,←Nat.div_add_mod b d,he,hm]
  have hlt : exp (-x)<1 := exp_lt_one_iff.mpr (by linarith)
  have hp : Summable fun k:ℕ => exp (-x)^k := summable_geometric_of_lt_one (exp_pos _).le hlt
  let g := fun m:s => exp (-(m.val:ℝ)/(N:ℝ))
  have hbound (m:s) : g m ≤ exp (-x)^(idx m) := by
    rw [←exp_nat_mul]
    apply exp_le_exp.mpr
    have hh : ((idx m:ℕ):ℝ)*(d:ℝ) ≤ (m.val:ℝ) := by exact_mod_cast Nat.div_mul_le_self m.val d
    dsimp only [x,g];field_simp [hn.ne'];linarith
  have hg : Summable g := (hp.comp_injective hinj).of_nonneg_of_le (fun _=> (exp_pos _).le) hbound
  have heF : f = s.indicator (fun m:ℕ => exp (-(m:ℝ)/(N:ℝ))) := by
    funext m
    by_cases hm : d∣n+m <;> simp [s,Set.indicator,f,hm]
  have hS : Summable f := heF ▸ (summable_subtype_iff_indicator (s:=s) (f:=fun m:ℕ => exp (-(m:ℝ)/(N:ℝ)))).mp hg
  have heq : (∑' m, f m) = ∑' m:s,g m := by rw [heF]; exact (tsum_subtype s (fun m:ℕ => exp (-(m:ℝ)/(N:ℝ)))).symm
  have hle := hg.tsum_le_tsum_of_inj idx hinj (fun _ _ => by positivity) hbound hp
  rw [tsum_geometric_of_lt_one (exp_pos _).le hlt] at hle
  have ht : 0 < 1-exp (-x) := by linarith
  have hh : x ≤ 2*(1-exp (-x)) := by
    rw [exp_neg]
    field_simp [(exp_pos x).ne']
    have he := add_one_le_exp x
    nlinarith only [mul_nonneg (show 0≤2-x by linarith) (sub_nonneg.mpr he),
      mul_nonneg hx.le (sub_nonneg.mpr hx')]
  have hdn : (d:ℝ)=x*N := by dsimp only [x];field_simp
  have hphi : (d.totient:ℝ)≤d := by exact_mod_cast Nat.totient_le d
  refine ⟨hS,?_⟩
  rw [heq]
  calc
    _ ≤ (d:ℝ)*(1-exp (-x))⁻¹ := mul_le_mul hphi hle (tsum_nonneg (fun _=>(exp_pos _).le)) (Nat.cast_nonneg _)
    _ ≤ _ := by rw [←div_eq_mul_inv,div_le_iff₀ ht,hdn];nlinarith only [mul_le_mul_of_nonneg_right hh hn.le]
end DyadicGeometricBudget
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicPrimePowerGeometricBudget : (by
  classical
  exact
    let L := fun (N : ℕ) => 1+Real.log (N : ℝ)
    ∀ (N : ℕ), 2 ≤ N →
      (∀ p : ℕ, 2 ≤ p →
        let f := fun a : ℕ => Real.exp (-((p^(a+1) : ℕ) : ℝ)/(N : ℝ))
        Summable f ∧ (∑' a : ℕ, f a) ≤ 2*L N) ∧
      (∀ d n : ℕ, 0 < d → d ≤ N →
        let f := fun m : ℕ =>
          if d ∣ n+m then Real.exp (-(m : ℝ)/(N : ℝ)) else 0
        Summable f ∧ (d.totient : ℝ)*(∑' m : ℕ, f m) ≤ 2*(N : ℝ))) := by
  intro L N hN
  exact ⟨fun p hp => DyadicGeometricBudget.first N p hN hp, fun d n hd h => DyadicGeometricBudget.second N d n hN hd h⟩
