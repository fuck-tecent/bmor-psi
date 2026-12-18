import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.Cells
namespace OriginSieve
open Finset
open scoped Classical
noncomputable section

def tuples (N T : ℕ) := (labels N).sigma (selected N T)
def addr (t : Tri) : Tri := (Nat.log 2 t.1,Nat.log 2 t.2.1,Nat.log 2 t.2.2)

lemma tuple_info {N T : ℕ} (ht : 8 ≤ T) (hn : 2*T ≤ N) {d t : Tri}
    (h : t ∈ selected N T d) :
    addr t = d ∧ N - prod3 t ∈ carrier N T ∧ prod3 t ≤ N ∧
      [t.1,t.2.1,t.2.2] = (prod3 t).primeFactorsList := by
  obtain ⟨hc,hlo,hhi⟩ := mem_filter.mp h
  obtain ⟨hp,hbc⟩ := mem_filter.mp hc
  obtain ⟨ha,hb,hc⟩ := show t.1 ∈ small N d.1 ∧ t.2.1 ∈ large N d.2.1 ∧ t.2.2 ∈ large N d.2.2 by
    simpa only [mem_product] using hp
  obtain ⟨haz,hay,pa,ea⟩ := mem_band.mp ha
  obtain ⟨hby,_,pb,eb⟩ := mem_band.mp hb
  obtain ⟨_,_,pc,ec⟩ := mem_band.mp hc
  unfold lo at hlo
  unfold hi at hhi
  have hab : t.1 < y N := by have := pa.pos; omega
  have hab' := hab.le.trans hby
  refine ⟨by simp [addr,ea,eb,ec],mem_filter.mpr ⟨mem_Ioc.mpr (by omega),?_⟩,by omega,?_⟩
  · rw [Nat.sub_sub_self (by omega : prod3 t ≤ N)]
    exact ⟨_,_,_,pa,pb,pc,haz,hab,hby,hbc,rfl⟩
  · have he : [t.1,t.2.1,t.2.2].prod = prod3 t := by simp [prod3,mul_assoc]
    have hpr : ∀ p ∈ [t.1,t.2.1,t.2.2], Nat.Prime p := by simp [pa,pb,pc]
    apply (Nat.primeFactorsList_unique he hpr).eq_of_pairwise' _ (Nat.primeFactorsList_sorted _).pairwise
    simp [hab',hbc,hab'.trans hbc]

lemma tuple_sum {N T : ℕ} (ht : 8 ≤ T) (hn : 2*T ≤ N) (w : ℕ → ℂ) :
    (∑ d ∈ labels N, ∑ t ∈ selected N T d, w (prod3 t)) =
      ∑ p ∈ carrier N T, w (N-p) := by
  rw [sum_sigma']
  refine sum_bij (fun x _ => N-prod3 x.2)
    (fun _ h => (tuple_info ht hn (mem_sigma.mp h).2).2.1) ?_ ?_ ?_
  · rintro ⟨d,t⟩ h ⟨e,u⟩ h' he
    obtain ⟨ea,_,ha,fa⟩ := tuple_info ht hn (mem_sigma.mp h).2
    obtain ⟨eb,_,hb,fb⟩ := tuple_info ht hn (mem_sigma.mp h').2
    change prod3 t ≤ N at ha
    change prod3 u ≤ N at hb
    change N-prod3 t = N-prod3 u at he
    have hv : prod3 t = prod3 u := by omega
    have hlist : [t.1,t.2.1,t.2.2] = [u.1,u.2.1,u.2.2] :=
      fa.trans ((congrArg Nat.primeFactorsList hv).trans fb.symm)
    simp only [List.cons.injEq] at hlist
    have heq : t = u := Prod.ext hlist.1 (Prod.ext hlist.2.1 hlist.2.2.1)
    subst u
    have hde : d = e := ea.symm.trans eb
    subst e
    rfl
  · intro p hp
    obtain ⟨hw,a,b,c,pa,pb,pc,haz,hay,hby,hbc,he⟩ := mem_filter.mp hp
    have hh := mem_Ioc.mp hw
    have hc : c ≤ N := (Nat.le_mul_of_pos_left c (Nat.mul_pos pa.pos pb.pos)).trans
      (he.trans_le (Nat.sub_le _ _))
    have hb := hbc.trans hc
    have ha := hay.le.trans (hby.trans hb)
    let t : Tri := (a,b,c)
    have he' : prod3 t = N-p := he
    refine ⟨⟨addr t,t⟩,mem_sigma.mpr ⟨?_,mem_filter.mpr ⟨?_,?_⟩⟩,?_⟩
    · simp only [labels,addr,t,mem_product,mem_range,Nat.lt_succ_iff]
      exact ⟨Nat.log_mono_right ha,Nat.log_mono_right hb,Nat.log_mono_right hc⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_band.mpr ⟨haz,by change a ≤ y N-1; omega,pa,rfl⟩,
        mem_product.mpr ⟨mem_band.mpr ⟨hby,hb,pb,rfl⟩,mem_band.mpr ⟨hby.trans hbc,hc,pc,rfl⟩⟩⟩,hbc⟩
    · change lo N T ≤ prod3 t ∧ prod3 t ≤ hi N T
      unfold lo hi
      omega
    · change N-prod3 t = p
      omega
  · intro x h
    rw [Nat.sub_sub_self (tuple_info ht hn (mem_sigma.mp h).2).2.2.1]
end
end OriginSieve
