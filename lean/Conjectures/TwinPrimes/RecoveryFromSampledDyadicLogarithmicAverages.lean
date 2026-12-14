import Conjectures.TwinPrimes.RecoveryFromSampledDyadicLogarithmicAverages.Basics
import Conjectures.TwinPrimes.RecoveryFromSampledDyadicLogarithmicAverages.Tents
import Conjectures.TwinPrimes.RecoveryFromSampledDyadicLogarithmicAverages.Blocks
import Conjectures.TwinPrimes.RecoveryFromSampledDyadicLogarithmicAverages.Grid
import Conjectures.TwinPrimes.RecoveryFromSampledDyadicLogarithmicAverages.Difference


namespace DyadicRec
open Finset Filter
noncomputable section
open scoped Classical Topology

theorem recover {α ν p : ℝ} {a : ℕ → ℕ} (ha : 0 < α) (ha2 : α < 2)
    (hv : 0 < ν) (hv1 : ν ≤ 1) (hp : 0 < p) (hp1 : p < 1)
    (hvp : 1-ν ≤ p) (hap : 1-α/2 ≤ p) (hy : hyp α ν a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → |A a n-n| ≤ C*(n:ℝ)^p := by
  obtain ⟨b,hb,N,app⟩ := approx ha ha2 hv hv1 hp hp1 hvp hap hy
  obtain ⟨w,hw,L,mesh'⟩ := mesh hv hv1 hp hp1 hvp
  obtain ⟨C,_,hc⟩ := hy
  let B := max b C
  have hB : 1 ≤ B := hb.trans (le_max_left _ _)
  have H : ∀ j : ℕ, 0 < j → |step a (4*samp ν j)| ≤ B*(samp ν j:ℝ)^(1-α) := by
    intro j hj
    rw [step4]
    exact (hc j hj).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨q,hq,hq'⟩ := choose_depth hp
  let S := (2:ℕ)^q
  have hs2 : 2 ≤ S := by
    simpa using Nat.pow_le_pow_right (by norm_num : (0:ℕ)<2) hq
  have hs : 1 ≤ S := by omega
  let R := max (max (16*w) (2*(S:ℝ))) (16*(((q:ℝ)+1)^2*(64*S*B)))
  have rw0 : 16*w ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have rs0 : 2*(S:ℝ) ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR : 0 < R := by linarith
  have one : ((q:ℝ)+1)^2*(64*S*B) ≤ R/16 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 16)).mpr
    rw [mul_comm]
    exact le_max_right _ _
  obtain ⟨N',gw⟩ := eventually_atTop.1 (windows hp hp1 hw rw0 mesh')
  let U := max N' (max (16*S) (4*S*(N+1)))
  let g := fun i : ℕ => |err a i| / (i:ℝ)^p
  let K := 1+8*R+∑ i ∈ range U, g i
  have gpos (i : ℕ) : 0 ≤ g i := by unfold g; positivity
  have nn : 0 ≤ ∑ i ∈ range U, g i := sum_nonneg (fun i _ => gpos i)
  have hK : 1 ≤ K := by unfold K; linarith
  have kr : 8*R ≤ K := by unfold K; linarith
  have kp : 0 < K := by linarith
  refine ⟨K,kp,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    change |err a n| ≤ K*(n:ℝ)^p
    by_cases hu0 : n < U
    · have h : g n ≤ ∑ i ∈ range U, g i :=
        single_le_sum (f := g) (fun i _ => gpos i) (mem_range.mpr hu0)
      exact (div_le_iff₀ (by positivity : 0 < (n:ℝ)^p)).mp (h.trans (by unfold K; linarith))
    have hU := not_lt.mp hu0
    have hN' : N' ≤ n := le_trans (le_max_left _ _) hU
    have HL := (le_max_right _ _).trans hU
    have n1 := (le_max_left _ _).trans HL
    have n2 := (le_max_right _ _).trans HL
    have hprev : ∀ i : ℕ, 0 < i → i < n → |err a i| ≤ K*(i:ℝ)^p :=
      fun i ip il => ih i il ip
    have approx' : ∀ t : ℕ, N ≤ t → t < n → |step a t| ≤ B*K*(t:ℝ)^(2*p-1) := by
      intro t ht ht'
      apply (app t ht K hK (fun i ip il => hprev i ip (il.trans_lt ht'))).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) kp.le)
        (by positivity)
    by_contra! bad
    obtain ⟨u,v,us,vs,h1,h2,h3,ht,hf,width,narrow,vu,nu⟩ :=
      gw n hN' (decide (0 ≤ err a n))
    have lower := on_window hn h2 h3 hR (by positivity) kr width vu nu bad
      (fun h => ht (by simp [h])) (fun h => hf (by simp [h]))
    refine lower.not_gt (pull_back (q := q) (S := S) (B := B) (P := (S:ℝ)^p)
      (by positivity) (by positivity) (by positivity) hB hR one hq' ?_ ?_ ?_)
    · intro j hj
      exact step_scale hp hp1 hap hv hB hK hs hn h1 (h3.trans_lt h2) n2 us H approx'
        (show 1 ≤ (2:ℕ)^j from Nat.succ_le_of_lt (by positivity)) (Nat.pow_le_pow_right (by norm_num) hj.le)
    · intro j hj
      exact step_scale hp hp1 hap hv hB hK hs hn (by omega) h2 n2 vs H approx'
        (show 1 ≤ (2:ℕ)^j from Nat.succ_le_of_lt (by positivity)) (Nat.pow_le_pow_right (by norm_num) hj.le)
    · intro j l h
      have left : S ≤ 2^j := Nat.pow_le_pow_right (by norm_num) l
      have right : 2^j ≤ 2*S := by
        rw [mul_comm,show S*2 = 2^(q+1) by rw [pow_succ]]
        exact Nat.pow_le_pow_right (by norm_num) h
      exact tail hp hp1 hK hs left right n1 h1 h2 h3 rs0 narrow hprev (hs2.trans left)

end
end DyadicRec


theorem Conjectures.TwinPrimes.RecoveryFromSampledDyadicLogarithmicAverages : (by
  classical
  exact
    ∀ α ν : ℝ, 0 < α → α < 2 → 0 < ν → ν ≤ 1 →
    let A := fun (a : ℕ → ℕ) (n : ℕ) => ((∑ i ∈ Finset.Icc 1 n, a i):ℝ)
    let F := fun a (n : ℕ) => ∑ i ∈ Finset.Icc 1 n, A a i/i
    let hyp := fun a => ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 0 < j →
     let n := ⌊(j:ℝ)^(1/ν)⌋₊
     |F a (4*n)-2*F a (2*n)+F a n-n| ≤ C*(n:ℝ)^(1-α)
    ∀ r : Bool, IsLeast {b : ℝ | ∀ a : ℕ → ℕ, (r=true → ∀ i : ℕ, 1 ≤ i → a i ≤ 2) → hyp a →
     ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → |A a n-n| ≤ C*(n:ℝ)^b} (max (1-α/2) (1-ν))) := by
  classical
  intro α ν ha ha2 hv hv1
  dsimp only
  intro r
  let p := max (1-α/2) (1-ν)
  have hp : 0 < p := lt_of_lt_of_le (by linarith : 0 < 1-α/2) (le_max_left _ _)
  have hp1 : p < 1 := max_lt (by linarith) (by linarith)
  constructor
  · intro a _ hy
    exact DyadicRec.recover ha ha2 hv hv1 hp hp1 (le_max_right _ _) (le_max_left _ _) hy
  · intro b bound
    by_contra! hb
    apply DyadicRec.disprove (ν := ν) (b := b) ha ha2 hv _ (fun a ha' hy => bound a (fun _ => ha') hy)
    intro T L
    obtain ⟨N,H,X,h1,h2,h3,h4,h5,h6⟩ := DyadicRec.positions ha ha2 hv hv1 hb (L+1) T
    obtain ⟨z,hz⟩ := DyadicRec.tent_exists (by omega : 1 ≤ N) h2 h3
    exact ⟨⟨N,H,X,z,by omega,h2,h3,h4,h5,h6,hz⟩,by dsimp; omega⟩
