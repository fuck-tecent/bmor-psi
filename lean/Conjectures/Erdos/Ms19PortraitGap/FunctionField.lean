import Conjectures.Erdos.Ms19PortraitGap.Marked
import Conjectures.Erdos.Ms19VojtaProductCount.Charts

/-! The parameter is a transcendence basis for the field of the marked point. -/

namespace Portrait
open Polynomial IntermediateField

variable {K : Type} [Field K]

lemma iter_degree (c : K) (i : ℕ) : (it (C c) X i).natDegree = 2^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [it_succ,natDegree_add_C,natDegree_pow,ih,pow_succ,mul_comm]

theorem bounded_algebraic {E : Type} [Field E] [Algebra K E] {c : K} {z : E}
    (h : Bounded (algebraMap K E c) z) : IsAlgebraic K z := by
  obtain ⟨m,n,hn,he⟩ := h
  refine ⟨it (C c) X (m+n) - it (C c) X m,sub_ne_zero.mpr ?_,?_⟩
  · intro e
    have en := congrArg natDegree e
    rw [iter_degree,iter_degree] at en
    exact (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (show m < m+n by omega)).ne' en
  · have ea (i : ℕ) : aeval z (it (C c) X i) = it (aeval z (C c)) (aeval z X) i :=
      it_map (aeval (R := K) z).toRingHom (C c) X i
    rw [map_sub,ea,ea,aeval_C,aeval_X,he,sub_self]

theorem parameter_basis [CharZero K] {c z : K} (ht : Transcendental ℚ c)
    (hg : adjoin ℚ ({c,z} : Set K) = ⊤) (h : Bounded c z) :
    IsTranscendenceBasis ℚ (fun _ : Unit => c) := by
  refine tb_iff.mpr ⟨algebraicIndependent_unique_type_iff.mpr ht,top_unique ?_⟩
  rw [← hg,adjoin_le_iff]
  let L := adjoin ℚ (Set.range (fun _ : Unit => c))
  have hc : c ∈ L := subset_adjoin _ _ ⟨(),rfl⟩
  rintro x (rfl|hx)
  · exact L.le_acl hc
  · rw [Set.mem_singleton_iff] at hx
    subst x
    exact mem_acl.mpr (bounded_algebraic (K := L) (c := ⟨c,hc⟩) h)

end Portrait
