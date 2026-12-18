import Conjectures.Goldbach.BuchstabD1aMultibandL1.Take2
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Take4
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Take10
namespace ChenMass.Pack.Hybrid
open WangS1.Split

def Rescue (i : ℕ) : Prop :=
  ∀ {α : Type} {v : α → ℝ} {xs : List α} {m H ν z δ : ℝ},
    Zone m H → m ≤ 0.3328 → 333/1000 ≤ ν → ν ≤ 1/2 →
    z ≤ 9/100 → m+δ+1/100000 ≤ H →
    Profile z δ v xs → i < xs.length →
    0.499835+(1.248617-2*H) < m + acc v xs i + 5/2*term v xs i →
    Good v (xs.take (i+1)) m H ν

set_option maxHeartbeats 1500000 in
theorem allFits (six : Rescue 5) (eight : Rescue 7)
    {m H δ z : ℝ} (hz : Zone m H) (hm : m ≤ 0.3328)
    (hd : m+δ+1/100000 ≤ H) (hc : z ≤ 9/100) :
    Fits z m δ := by
  intro r v ν hl hu p _
  let xs := List.finRange r
  obtain ⟨hL,hU,hB⟩ := bounds hz
  have ha (i j : ℕ) (h : j ≤ i) : (j:ℝ)*term v xs i ≤ acc v xs j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul,acc_succ]
      exact add_le_add (ih (by omega)) (p.mono (by omega : j ≤ i))
  have hall (i : ℕ) (hi : i ≤ xs.length) : Good v (xs.take i) m H ν := by
    induction i with
    | zero =>
      rw [List.take_zero]
      refine ⟨[],[],[],[],List.Perm.refl [],?_⟩
      rw [mass_nil]
      exact ⟨by linarith,by linarith [le_max_left 0 (0.49997-ν)],by linarith,by linarith⟩
    | succ i ih =>
      have hi' : i < xs.length := hi
      have hs : m+acc v xs i+2*term v xs i ≤ H := by
        linarith only [hd,p.square i]
      by_cases hy : m + acc v xs i + 5/2 * term v xs i ≤ 0.499835+(1.248617-2*H)
      · rw [List.take_succ_eq_append_getElem hi']
        rw [term_eq hi'] at hs hy
        exact (ih hi'.le).step hs hy
      have hy' := lt_of_not_ge hy
      have hodd : ¬Even i := by
        intro h
        linarith only [hd,p.cube i h,p.pos i,hU,hy']
      have hsmall : i < 11 := by
        by_contra! h
        have h1 := (mul_le_mul_of_nonneg_right (show (11:ℝ) ≤ i by exact_mod_cast h) (p.pos i)).trans (ha i i le_rfl)
        linarith only [h1,hs,hB,hy']
      have hval : i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 9 := by
        rw [Nat.even_iff] at hodd
        omega
      rcases hval with rfl|rfl|rfl|rfl|rfl
      · exact take2 hz hm hl hu hc hd p hi' hy'
      · exact take4 hz hm hl hu hc hd p hi' hy'
      · exact six hz hm hl hu hc hd p hi' hy'
      · exact eight hz hm hl hu hc hd p hi' hy'
      · exact take10 hz hm hl hu hc hd p hi' hy'
  have hh := hall xs.length le_rfl
  rw [List.take_length] at hh
  apply hh.finish hL hU
  have hsq : acc v xs xs.length + 2*term v xs xs.length ≤ δ+1/100000 := p.square _
  rw [acc,List.take_length] at hsq
  linarith only [hsq,hd,p.pos xs.length]
end ChenMass.Pack.Hybrid
