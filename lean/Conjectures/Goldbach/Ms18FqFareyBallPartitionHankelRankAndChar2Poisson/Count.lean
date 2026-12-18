import Mathlib

namespace FareyCount
open Polynomial Finset
variable {F : Type} [Field F] {d : ℕ}
noncomputable def box (v : Fin d → F) : F[X] :=
  ∑ i, C (v i) * X ^ (i : ℕ)

lemma box_low (v : Fin d → F) (i : Fin d) : (box v).coeff i.val = v i := by
  simp [box, Fin.val_inj]

lemma box_deg (v : Fin d → F) : (box v).degree < ↑d := by
  rw [degree_lt_iff_coeff_zero]
  intro n hn
  simp only [box, finsetSum_coeff, coeff_C_mul_X_pow]
  exact sum_eq_zero fun i _ => ite_eq_right (ne_of_gt (i.isLt.trans_le hn))

lemma box_rep {p : F[X]} (hp : p.degree < ↑d) :
    ∃ v : Fin d → F, box v = p := by
  refine ⟨fun i => p.coeff i.val, ?_⟩
  ext n
  by_cases hn : n < d
  · exact box_low _ ⟨n,hn⟩
  · rw [(degree_lt_iff_coeff_zero _ _).mp (box_deg _) n (by omega),
      (degree_lt_iff_coeff_zero _ _).mp hp n (by omega)]

variable [Fintype F]

lemma tails (N k : ℕ) [DecidablePred (fun f : Fin N → F => ∀ i : Fin N, i.val < k → f i = 0)] :
    (univ.filter fun f : Fin N → F => ∀ i : Fin N, i.val < k → f i = 0).card =
    Fintype.card F ^ (N - k) := by
  let pad (v : Fin (N-k) → F) (i : Fin N) : F :=
    if hi : i.val < k then 0 else v ⟨i.val - k, by omega⟩
  let cut (v : Fin N → F) (i : Fin (N-k)) : F := v ⟨i.val+k, by omega⟩
  have h (v) : cut (pad v) = v := by
    funext i
    simp [cut, pad]
  rw [← show (univ : Finset (Fin (N-k) → F)).card = Fintype.card F ^ (N-k) by simp]
  symm
  refine card_bij (fun v _ => pad v) ?_ ?_ ?_
  · intro v _
    exact mem_filter.mpr ⟨mem_univ _, fun i hi => dite_eq_left hi⟩
  · intro v _ w _ he
    exact (h v).symm.trans ((congrArg cut he).trans (h w))
  · intro v hv
    refine ⟨cut v, mem_univ _, ?_⟩
    funext i
    unfold pad
    split
    · exact ((mem_filter.mp hv).2 _ ‹_›).symm
    · unfold cut
      congr 1
      exact Fin.ext (by dsimp; omega)

omit [Fintype F] in
lemma repr_iff (p : F[X] × F[X]) (l : ℕ) :
    (∃ d ∈ Finset.range (l+1), ∃ v : (Fin d → F) × (Fin d → F),
      (X ^ d + box v.1, box v.2) = p) ↔
    p.1.Monic ∧ p.1.natDegree ≤ l ∧ p.2.degree < p.1.degree := by
  constructor
  · rintro ⟨d,hd,⟨v,w⟩,rfl⟩
    dsimp
    have ht : (box v).degree < (X ^ d : F[X]).degree := by
      rw [degree_X_pow]; exact box_deg v
    refine ⟨monic_X_pow_add (box_deg v), ?_, ?_⟩
    · rw [natDegree_add_eq_left_of_degree_lt ht, natDegree_X_pow]
      exact Nat.le_of_lt_succ (mem_range.mp hd)
    · rw [degree_add_eq_left_of_degree_lt ht, degree_X_pow]
      exact box_deg w
  · rintro ⟨hm,hd,ha⟩
    have he := degree_eq_natDegree hm.ne_zero
    have ht : (p.1 - X ^ p.1.natDegree).degree < p.1.degree :=
      degree_sub_lt_left (by rw [he, degree_X_pow]) hm.ne_zero
        (hm.trans (monic_X_pow _).symm)
    obtain ⟨v,hv⟩ := box_rep (ht.trans_eq he)
    obtain ⟨w,hw⟩ := box_rep (ha.trans_eq he)
    refine ⟨p.1.natDegree, mem_range.mpr (Nat.lt_succ_of_le hd), ⟨v,w⟩, ?_⟩
    dsimp
    rw [hv,hw,add_sub_cancel]
end FareyCount
open Finset FareyCount in
theorem countPart : (letI := Classical.propDecidable;
∀ (F : Type) [Field F] [Fintype F],
  let q : ℕ := Fintype.card F
  let ofVec : ∀ d : ℕ, (Fin d → F) → Polynomial F := fun d c =>
    (Finset.univ : Finset (Fin d)).sum (fun i => Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))
  let laurentPrefix : ∀ N : ℕ, Polynomial F → Polynomial F → (Fin N → F) := fun _ a Q i =>
    (Polynomial.X * ((Polynomial.X ^ (i : ℕ) * a).modByMonic Q)).coeff Q.natDegree
  (∀ N : ℕ,
    let l0 : ℕ := N / 2
    (∀ α : Fin N → F,
      ∃! p : Polynomial F × Polynomial F × (Fin N → F),
        p.1.Monic ∧
        p.1.natDegree ≤ l0 ∧
        p.2.1.degree < p.1.degree ∧
        IsCoprime p.2.1 p.1 ∧
        (∀ i : Fin N, (i : ℕ) < min N (l0 + p.1.natDegree) → p.2.2 i = 0) ∧
        α = laurentPrefix N p.2.1 p.1 + p.2.2) →
    (let centers : Finset (Polynomial F × Polynomial F) :=
       ((Finset.range (l0 + 1)).biUnion (fun d =>
         ((Finset.univ : Finset (Fin d → F)) ×ˢ (Finset.univ : Finset (Fin d → F))).image
           (fun pq => (Polynomial.X ^ d + ofVec d pq.1, ofVec d pq.2)))).filter
         (fun p => IsCoprime p.2 p.1)
     centers.sum (fun p => q ^ (N - min N (l0 + p.1.natDegree))) = q ^ N))) := by
  intro F inst ft q ofVec laurentPrefix N l0 unique centers
  classical
  let k (p : Polynomial F × Polynomial F) := min N (l0 + p.1.natDegree)
  let U (p : Polynomial F × Polynomial F) :=
    univ.filter fun f : Fin N → F => ∀ i : Fin N, i.val < k p → f i = 0
  let S := centers.sigma (α := fun _ => Fin N → F) U
  have hc (p : Polynomial F × Polynomial F) :
      p ∈ centers ↔ (p.1.Monic ∧ p.1.natDegree ≤ l0 ∧ p.2.degree < p.1.degree) ∧
        IsCoprime p.2 p.1 := by
    rw [← repr_iff]
    simp only [centers, mem_filter, mem_biUnion, mem_image, mem_product, mem_univ, true_and,
      ofVec, FareyCount.box]
  let A := Σ _ : Polynomial F × Polynomial F, Fin N → F
  let T (a : A) := laurentPrefix N a.1.2 a.1.1 + a.2
  let R (a : A) := (a.1.1,a.1.2,a.2)
  let P (α : Fin N → F) (p : Polynomial F × Polynomial F × (Fin N → F)) :=
    p.1.Monic ∧ p.1.natDegree ≤ l0 ∧ p.2.1.degree < p.1.degree ∧
    IsCoprime p.2.1 p.1 ∧ (∀ i : Fin N, i.val < min N (l0 + p.1.natDegree) → p.2.2 i = 0) ∧
    α = laurentPrefix N p.2.1 p.1 + p.2.2
  have hu (α) : ∃! p, P α p := unique α
  have hs (a : A) (α) : P α (R a) ↔ a ∈ S ∧ α = T a := by
    unfold S
    rw [mem_sigma, hc]
    simp only [P,R,U,mem_filter,mem_univ,true_and,T,k,and_assoc]
  have hb : S.card = (univ : Finset (Fin N → F)).card := by
    refine card_bij (fun a _ => T a) (fun _ _ => mem_univ _) ?_ ?_
    · intro a ha b hb he
      have hr : R a = R b := (hu (T a)).unique ((hs _ _).mpr ⟨ha,rfl⟩) ((hs _ _).mpr ⟨hb,he⟩)
      exact congrArg (fun p => (⟨(p.1,p.2.1), p.2.2⟩ : A)) hr
    · intro α _
      obtain ⟨⟨Q,a,b⟩,hp⟩ := (hu α).exists
      have hm := (hs ⟨(Q,a),b⟩ α).mp hp
      exact ⟨_,hm.1,hm.2.symm⟩
  calc
    _ = S.card := by
      unfold S
      rw [card_sigma]
      exact sum_congr rfl fun p _ => (tails N (k p)).symm
    _ = _ := hb.trans (by simp [q])
