import Conjectures.Goldbach.Ff17MeanSquare.Estimate
import Conjectures.Goldbach.Ff17MeanSquare.Model
open Polynomial FqMonicThree.TracePolynomial FqMonicThree.RayApprox FqMonicThree.Jet
open scoped BigOperators Classical
namespace FfBinary
noncomputable section

variable (ψ : AddChar K ℂ)
theorem factor_center {n l : ℕ} (hl : l ≤ n) (t : Tag n) :
    B ψ n l (centreLabel n (n/2) t) =
    ψ (loc n l t - anchor l t.1.1 t.2.1 none) * B ψ l l (label l t.1.1 t.2.1) := by
  unfold B rawCoeffFourier
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro p hp
  obtain ⟨pm,pd⟩ := (mem_monicDegreePolys_iff K l p).mp (Finset.mem_filter.mp hp).1
  have h1 := drift_top l (drift n t.1.1 t.2.1)
    (fun i hi => drift_low _ _ _ i (hi.trans_le hl)) p pm pd
  have h2 := drift_top l _ (drift_low l t.1.1 t.2.1) p pm pd
  have eq : inputLinear (centreLabel n (n/2) t) p =
      loc n l t - anchor l t.1.1 t.2.1 none + inputLinear (label l t.1.1 t.2.1) p := by
    unfold loc anchor
    rw [←h1,←h2]
    simp only [drift,LinearMap.sub_apply,centreLabel]
    abel
  rw [input_character,input_character,eq,AddChar.map_add_eq_mul]
  ring

theorem center_err (hr : HasMixedRootBound K) {n l : ℕ} (hl : l ≤ n) (hp : 0<l)
    (t : Tag n) :
    ‖B ψ n l (centreLabel n (n/2) t) - M ψ n l (centreLabel n (n/2) t)‖ ≤ err n l := by
  let g := t.1.1
  let : Fintype (AdjoinRoot g)ˣ := residueUnitsFintype g t.1.2.1
  have he := center_budget g t.1.2.1 l t.2.1 ψ none hp (hr _ t.1.2.1 0 l hp)
  have hd : g.natDegree+0 ≤ n-n/2 := by have : g.natDegree ≤ n/2 := t.1.2.2;omega
  have h := compareB ψ (k:=0) (hp.trans_le hl) hp hd (label l g t.2.1)
    (ψ (anchor l g t.2.1 none)*finiteMean g t.2.1 ψ) he
  let y := anchor l g t.2.1 none
  rw [M_at,factor_center ψ hl]
  have eq : (2:ℂ)^l * ψ (loc n l t) * tagMean t ψ =
      ψ (loc n l t - y) * ((2:ℂ)^l * (ψ y * finiteMean g t.2.1 ψ)) := by
    have e : ψ (loc n l t) = ψ (loc n l t - y) * ψ y := by
      rw [← AddChar.map_add_eq_mul,sub_add_cancel]
    rw [e]; change _ * _ * finiteMean g t.2.1 ψ = _
    ring
  rw [eq,←mul_sub,norm_mul,AddChar.norm_apply,one_mul]
  exact h

theorem off_err (hr : HasMixedRootBound K) (hψ : ψ ≠ 1) {n : ℕ} (hn : 0<n)
    (a : V n) (ha : a ∉ rationalCentres n (n/2)) : ‖B ψ n n a‖ ≤ err n n := by
  rcases true_partition a (n/2) (n/2) with h | ⟨g,hg,hd,hk,_,hx⟩
  · exact (ha ((mem_rationalCentres _ _ _).mpr h)).elim
  let : Fintype (AdjoinRoot g)ˣ := residueUnitsFintype g hg
  let j := actualLevel (m:=n) (none : Option K) (n/2) g.natDegree
  have hh : g.natDegree + j ≤ n-n/2 := by simp only [j,actualLevel,flagNumber];omega
  have hs := free_spectrum_bound a ψ hψ none (n/2) g hg hk
    (hx.resolve_left (Nat.not_lt.mpr hd)) hn (hr g hg j n hn)
  have e := compareB ψ (k:=actualSaving (none : Option K) j) hn hn hh a 0
    (by rw [sub_zero];exact hs)
  simpa using e

theorem product_bound (hr : HasMixedRootBound K) (hψ : ψ ≠ 1) {n m : ℕ} (h : m≤n)
    (hp : 0<m) (a : V n) :
    ‖B ψ n n a * B ψ n m a - M ψ n n a * M ψ n m a‖^2 ≤
      2*(err n n ^ 2 * ‖B ψ n m a‖^2 + err n m ^ 2 * ‖M ψ n n a‖^2) := by
  have h1 : ‖B ψ n n a - M ψ n n a‖ ≤ err n n := by
    by_cases ha : a ∈ rationalCentres n (n/2)
    · obtain ⟨t,rfl⟩ := (mem_rationalCentres _ _ _).mp ha
      exact center_err ψ hr le_rfl (hp.trans_le h) t
    rw [M_out ψ n n a ha,sub_zero]
    exact off_err ψ hr hψ (hp.trans_le h) a ha
  have h2 : ‖B ψ n m a - M ψ n m a‖ * ‖M ψ n n a‖ ≤ err n m * ‖M ψ n n a‖ := by
    by_cases ha : a ∈ rationalCentres n (n/2)
    · obtain ⟨t,rfl⟩ := (mem_rationalCentres _ _ _).mp ha
      exact mul_le_mul_of_nonneg_right (center_err ψ hr h hp t) (norm_nonneg _)
    simp [M_out ψ n n a ha]
  have hx := mul_le_mul_of_nonneg_right h1 (norm_nonneg (B ψ n m a))
  rw [show B ψ n n a * B ψ n m a - M ψ n n a * M ψ n m a =
    (B ψ n n a - M ψ n n a)*B ψ n m a + (B ψ n m a-M ψ n m a)*M ψ n n a by ring]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (show _ ≤ err n n * ‖B ψ n m a‖ + err n m * ‖M ψ n n a‖ from ?_)) 2).trans ?_
  · simp only [norm_mul]
    exact add_le_add hx h2
  · nlinarith [sq_nonneg (err n n * ‖B ψ n m a‖ - err n m * ‖M ψ n n a‖)]
end
end FfBinary
