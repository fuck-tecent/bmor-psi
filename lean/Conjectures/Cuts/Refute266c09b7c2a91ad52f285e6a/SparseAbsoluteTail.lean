import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.AbsoluteRamanujan

open Finset
namespace SignedRamanujan
noncomputable def absRest (n Q d : ℕ) : ℝ :=
  ∑' e : AdmissibleRest n Q d,
    ‖(ArithmeticFunction.moebius e.val : ℝ)/(e.val.totient : ℝ)^2‖

theorem absRest_uniform (n Q d : ℕ) : absRest n Q d≤17 := by
  let f : ℕ → ℝ := fun e => ‖(ArithmeticFunction.moebius e : ℝ)/(e.totient : ℝ)^2‖
  have hs := summable_absolute_moebius_totient
  have h := hs.sum_add_tsum_nat_add 2
  have htail := moebius_totient_tail_bound 1 (by decide)
  have hfin : (∑ e∈range 2,f e) = 1 := by norm_num [f,Finset.sum_range_succ]
  have htotal : (∑' e : ℕ,f e)≤17 := by
    change (∑ e∈range 2,f e)+(∑' j:ℕ,f (j+2))=(∑' e:ℕ,f e) at h
    rw [← h,hfin]
    have ht : (∑' j:ℕ, f (j+2))≤16 := by
      simpa only [show 2 = (1:ℕ)+1 by decide,← Nat.add_assoc,Nat.cast_one,
        Real.one_rpow,mul_one] using htail
    linarith
  have htt : absRest n Q d ≤ (∑' e : ℕ, f e) := by
    unfold absRest
    exact ((hs.subtype (fun e : ℕ => Squarefree e ∧ e.Coprime n ∧ Q<d*e)).tsum_le_tsum_of_inj
      (fun e : AdmissibleRest n Q d => e.val) Subtype.val_injective
      (fun _ _ => norm_nonneg _) (fun _ => le_rfl) hs)
  exact htt.trans htotal

theorem sparse_absolute_tail (B : Finset ℕ) (l Q R : ℕ)
    (hB : ∀ p∈B, p.Prime) (h2 : 2∉B) (hl : l.Prime) (hl2 : l≠2) (hlB : l∉B)
    (hs : ∑ p∈B, 1/((p:ℝ)-1)≤1)
    (hR : 0<R) (hcut : 2*(∏ p∈B,p)*R≤Q) :
    let n := ∏ p∈insert 2 (insert l B),p
    (∑' q : {q : ℕ // Squarefree q ∧ Q<q}, ‖coeff n q.val‖) ≤
      32*Real.exp 1*(R:ℝ)^(-(1/2:ℝ)) + 34*Real.exp 1/((l:ℝ)-1) := by
  classical
  let B₂ := insert 2 B
  let n := ∏ p∈insert l B₂,p
  have hl₂ : l∉B₂ := by simp [B₂,hl2,hlB]
  have hB₂ (p : ℕ) (hp : p∈B₂) : p.Prime := by
    rcases mem_insert.mp hp with rfl|hp
    · decide
    · exact hB p hp
  have hAll (p : ℕ) (hp : p∈insert l B₂) : p.Prime := by
    rcases mem_insert.mp hp with rfl|hp
    · exact hl
    · exact hB₂ p hp
  have hn : n≠0 := prod_ne_zero_iff.mpr (fun p hp => (hAll p hp).ne_zero)
  have he : insert 2 (insert l B)=insert l B₂ := by rw [insert_comm]
  rw [he]
  change (∑' q : {q : ℕ // Squarefree q ∧ Q<q}, ‖coeff n q.val‖) ≤ _
  rw [infiniteAbsoluteCutoffSplit n Q hn]
  change (∑ d∈outerDivisors n, absRest n Q d / (d.totient:ℝ))≤_
  rw [squarefreeDivisors_powerset_sum n hn]
  have hnPF := Nat.primeFactors_prod hAll
  change n.primeFactors=insert l B₂ at hnPF
  rw [hnPF, split_powerset_insert B₂ l hl₂]
  let w (p : ℕ) : ℝ := 1/((p:ℝ)-1)
  have hsum : (∑ S∈B₂.powerset,∏ p∈S,w p)≤2*Real.exp 1 := by
    rw [split_powerset_insert B 2 h2]
    have he' : (∑ S∈B.powerset, ((∏ p∈S,w p)+(∏ p∈insert 2 S,w p))) =
        2*(∑ S∈B.powerset,∏ p∈S,w p) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro S hS
      have hm := notMem_of_mem_powerset_of_notMem hS h2
      rw [prod_insert hm]
      have hwo : w 2=1 := by norm_num [w]
      rw [hwo,one_mul,two_mul]
    rw [he']
    have hw : ∀ p∈B, 0≤w p := fun p hp =>
      div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (hB p hp).one_le))
    exact mul_le_mul_of_nonneg_left
      ((weighted_powerset_upper B w hw).trans (Real.exp_le_exp.mpr hs)) (by norm_num)
  let E := 16*(R:ℝ)^(-(1/2:ℝ))
  have hlr : (1:ℝ)<l := by exact_mod_cast hl.one_lt
  have hE : 0≤E := by dsimp [E]; positivity
  have hwL : 0≤w l := by unfold w; positivity
  calc
    _ ≤ ∑ S∈B₂.powerset, (E + 17*w l)*(∏ p∈S,w p) := by
      apply sum_le_sum
      intro S hS
      let d := ∏ p∈S,p
      let c := ∏ p∈insert l S,p
      have hS' := mem_powerset.mp hS
      have hsp : ∀ p∈S, p.Prime := fun p hp => hB₂ p (hS' hp)
      have hcp : ∀ p∈insert l S,p.Prime := fun p hp =>
        hAll p ((insert_subset_insert l hS') hp)
      have hdR : d*R≤Q := by
        have hd' : d ∣ ∏ p∈B₂,p := prod_dvd_prod_of_subset _ _ id hS'
        have hb₂ : ∏ p∈B₂,p = 2*(∏ p∈B,p) := prod_insert h2
        rw [hb₂] at hd'
        have hp : 0 < ∏ p∈B,p := Nat.pos_of_ne_zero
          (prod_ne_zero_iff.mpr (fun p hp => (hB p hp).ne_zero))
        exact (Nat.mul_le_mul_right R (Nat.le_of_dvd (by positivity) hd')).trans hcut
      have habs : absRest n Q d ≤ E := absolute_rest_tail_bound n Q d R hR
        (fun v hv => (Nat.mul_le_mul_left d hv).trans hdR)
      have huv : absRest n Q c ≤ 17 := absRest_uniform n Q c
      have hlS := notMem_of_mem_powerset_of_notMem hS hl₂
      have hrecD : (1:ℝ)/(d.totient:ℝ)=∏ p∈S,w p := reciprocal_totient_product_primes S hsp
      have hrecC : (1:ℝ)/(c.totient:ℝ)=w l*(∏ p∈S,w p) := by
        rw [show (1:ℝ)/(c.totient:ℝ)=∏ p∈insert l S,w p from reciprocal_totient_product_primes _ hcp]
        exact prod_insert hlS
      change absRest n Q d/(d.totient:ℝ)+absRest n Q c/(c.totient:ℝ) ≤ _
      have heD : absRest n Q d/(d.totient:ℝ) =
          absRest n Q d*(∏ p∈S,w p) := by rw [← hrecD,mul_one_div]
      have heC : absRest n Q c/(c.totient:ℝ) =
          absRest n Q c*(w l*(∏ p∈S,w p)) := by rw [← hrecC,mul_one_div]
      rw [heD,heC]
      have hP : 0≤∏ p∈S,w p := by rw [← hrecD]; positivity
      have h1 := mul_le_mul_of_nonneg_right habs hP
      have h2 := mul_le_mul_of_nonneg_right huv (mul_nonneg hwL hP)
      nlinarith only [h1,h2]
    _ ≤ (E+17*w l)*(2*Real.exp 1) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by unfold E w; ring

end SignedRamanujan
