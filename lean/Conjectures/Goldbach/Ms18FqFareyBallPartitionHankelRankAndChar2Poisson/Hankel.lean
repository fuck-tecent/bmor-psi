import Mathlib
namespace FareyHank
open Polynomial Matrix
noncomputable section
variable {F : Type} [Field F]

def trc (Q p : F[X]) : F := (X * (p %ₘ Q)).coeff Q.natDegree

lemma detect {Q p : F[X]} (hq : Q.Monic)
    (hh : ∀ j : ℕ, j < Q.natDegree → trc Q (X^j * p) = 0) : Q ∣ p := by
  rw [← modByMonic_eq_zero_iff_dvd hq]
  by_contra h
  let R := p %ₘ Q
  have hR : R ≠ 0 := h
  have hd := natDegree_lt_natDegree hR (degree_modByMonic_lt p hq)
  let j := Q.natDegree - R.natDegree - 1
  have hj : R.natDegree + j + 1 = Q.natDegree := by unfold j; omega
  have he : (X^j * p) %ₘ Q = X^j * R := by
    have hl : (X^j * R).degree < Q.degree := degree_lt_degree (by
      rw [natDegree_X_pow_mul j hR]; omega)
    calc
      _ = (X^j * R) %ₘ Q := by
        apply modByMonic_eq_of_dvd_sub hq
        rw [← mul_sub]
        exact dvd_mul_of_dvd_right (by unfold R; rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]; exact dvd_mul_right _ _) _
      _ = _ := (modByMonic_eq_self_iff hq).mpr hl
  have hz := hh j (by omega)
  unfold trc at hz
  rw [he, ← hj, coeff_X_mul, coeff_X_pow_mul, coeff_natDegree] at hz
  exact leadingCoeff_ne_zero.mpr hR hz

variable {b : ℕ}
def combo (f : Fin b → ℕ) (g : Fin b → F) := ∑ i, C (g i) * X ^ f i

lemma expand (Q a : F[X]) (f : Fin b → ℕ) (g : Fin b → F) (j : ℕ) :
    trc Q (X^j * (a * combo f g)) = ∑ i, g i * trc Q (X^(f i+j) * a) := by
  have he : X^j * (a * combo f g) = ∑ i, g i • (X^(f i+j) * a) := by
    unfold combo
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_C_mul, pow_add]
    ring
  unfold trc
  rw [he, ← modByMonicHom_apply, map_sum, Finset.mul_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, mul_smul_comm, AddMonoidAlgebra.coeff_smul_apply, modByMonicHom_apply, smul_eq_mul]

lemma largeIndex {Q : F[X]} {f : Fin b → ℕ} {g : Fin b → F} (hf : Function.Injective f)
    (hd : Q ∣ combo f g) (m : Fin b) (hm : g m ≠ 0) (hle : ∀ i, g i ≠ 0 → f i ≤ f m) :
    Q.natDegree ≤ f m := by
  have hn : combo f g ≠ 0 := by
    intro hz
    have h := congrArg (fun p : F[X] => p.coeff (f m)) hz
    simp [combo, hf.eq_iff] at h
    exact hm h
  refine (natDegree_le_of_dvd hd hn).trans (natDegree_le_iff_coeff_eq_zero.mpr ?_)
  intro N hN
  unfold combo
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_C_mul_X_pow]
  split
  · next h => by_contra h'; exact (not_le_of_gt hN) (h ▸ hle i h')
  · rfl

set_option maxHeartbeats 600000 in
lemma rankBound {r w t : ℕ} {Q a : F[X]} (hq : Q.Monic) (hc : IsCoprime a Q)
    (s : ℕ → F) (hs : ∀ z < t, s z = trc Q (X^z * a))
    (hchange : b ≤ Q.natDegree ∨
      (b + t < Q.natDegree + r + w ∧ s t ≠ trc Q (X^t * a)))
    (hb : b ≤ r) (hw : Q.natDegree ≤ w) (ht : r + Q.natDegree ≤ t + 1) :
    b ≤ (Matrix.of (fun i : Fin r => fun j : Fin w => s (i.val+j.val))).rank := by
  classical
  let A := Matrix.of (fun i : Fin r => fun j : Fin w => s (i.val+j.val))
  let f : Fin b → ℕ := fun i => if i.val < Q.natDegree then i.val else r - b + i.val
  have flt (i : Fin b) : f i < r := by unfold f; split <;> omega
  have hf : Function.Injective f := by
    intro i j he
    unfold f at he
    apply Fin.ext
    split_ifs at he <;> omega
  let e : Fin b → Fin r := fun i => ⟨f i, flt i⟩
  suffices hli : LinearIndependent F (A.row ∘ e) by
    change b ≤ A.rank
    rw [Matrix.rank_eq_finrank_span_row]
    have hm := Submodule.finrank_mono (R := F) (Submodule.span_mono
      (R := F) (Set.range_comp_subset_range e A.row))
    rwa [finrank_span_eq_card hli, Fintype.card_fin] at hm
  rw [Fintype.linearIndependent_iff]
  intro g hg u
  by_contra hu
  obtain ⟨m, hmem, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun i => g i ≠ 0)) f ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  have hm := (Finset.mem_filter.mp hmem).2
  have hle (i) (hi : g i ≠ 0) := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hzero (j : ℕ) (hj : j < w) : ∑ i, g i * s (f i+j) = 0 := by
    have h := congrFun hg ⟨j,hj⟩
    rw [Finset.sum_apply] at h
    exact h
  have hd : Q ∣ a * combo f g := by
    apply detect hq
    intro j hj
    rw [expand, ← hzero j (hj.trans_le hw)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs (f i+j) (by have := flt i; omega)]
  have hlarge := largeIndex hf (hc.symm.dvd_of_dvd_mul_left hd) m hm hle
  have hfm : f m = r - b + m.val ∧ Q.natDegree ≤ m.val := by
    unfold f at hlarge ⊢
    split at hlarge
    · omega
    · next h => exact ⟨ite_eq_right h, le_of_not_gt h⟩
  rcases hchange with hsmall | ⟨hbt, hne⟩
  · omega
  let j := t - f m
  have hj : j < w := by unfold j; omega
  have he : f m + j = t := by unfold j; have := flt m; omega
  have htr : trc Q (X^j * (a * combo f g)) = 0 := by
    unfold trc
    rw [(modByMonic_eq_zero_iff_dvd hq).mpr (dvd_mul_of_dvd_right hd _), mul_zero, coeff_zero]
  rw [expand] at htr
  have hh := congrArg₂ (· - ·) (hzero j hj) htr
  rw [sub_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single m] at hh
  · rw [he, ← mul_sub] at hh
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hm))
  · intro i _ hi
    by_cases hgi : g i = 0
    · simp [hgi]
    have hlt := lt_of_le_of_ne (hle i hgi) (fun heq => hi (hf heq))
    rw [hs (f i+j) (by omega), sub_self]
  · simp

lemma rankAny {n k t : ℕ} {Q a : F[X]} (hq : Q.Monic) (hc : IsCoprime a Q)
    (s : ℕ → F) (hs : ∀ z < t, s z = trc Q (X^z * a))
    (hchange : b ≤ Q.natDegree ∨
      (b + t ≤ Q.natDegree + n ∧ s t ≠ trc Q (X^t * a)))
    (hb : b ≤ k) (hr : b ≤ n - k) (hk : k ≤ n)
    (hd : 2 * Q.natDegree ≤ n + 1) (ht : n + 2 * Q.natDegree ≤ 2 * t + 1) :
    b ≤ (Matrix.of (fun i : Fin (n-k) => fun j : Fin (k+1) => s (i.val+j.val))).rank := by
  by_cases h : n-k ≤ k+1
  · apply rankBound hq hc s hs _ hr (by omega) (by omega)
    exact hchange.imp id fun ⟨h1,h2⟩ => ⟨by omega, h2⟩
  · rw [← Matrix.rank_transpose]
    have he :
        (Matrix.of (fun i : Fin (n-k) => fun j : Fin (k+1) => s (i.val+j.val)))ᵀ =
        (Matrix.of (fun j : Fin (k+1) => fun i : Fin (n-k) => s (j.val+i.val))) := by
      ext j i
      exact congrArg s (Nat.add_comm _ _)
    rw [he]
    apply rankBound hq hc s hs _ (by omega) (by omega) (by omega)
    exact hchange.imp id fun ⟨h1,h2⟩ => ⟨by omega, h2⟩

end
end FareyHank
theorem part2 : (letI := Classical.propDecidable;
∀ (F : Type) [Field F] [Fintype F],
  let _q : ℕ := Fintype.card F
  let _ofVec : ∀ d : ℕ, (Fin d → F) → Polynomial F := fun d c =>
    (Finset.univ : Finset (Fin d)).sum (fun i => Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))
  let laurentPrefix : ∀ N : ℕ, Polynomial F → Polynomial F → (Fin N → F) := fun _ a Q i =>
    (Polynomial.X * ((Polynomial.X ^ (i : ℕ) * a).modByMonic Q)).coeff Q.natDegree
  (∀ (N : ℕ), 1 ≤ N →
    let l0 : ℕ := N / 2
    ∀ (α β : Fin N → F) (Q a : Polynomial F),
      Q.Monic → Q.natDegree ≤ l0 → a.degree < Q.degree → IsCoprime a Q →
      (∀ i : Fin N, (i : ℕ) < min N (l0 + Q.natDegree) → β i = 0) →
      α = laurentPrefix N a Q + β →
      ∀ (logB : ℕ),
        (((∀ i : Fin N, β i = 0) ∧ logB = Q.natDegree) ∨
         (∃ idx : Fin N, β idx ≠ 0 ∧ (∀ j : Fin N, j < idx → β j = 0) ∧
           logB = Q.natDegree + (N - 1 - (idx : ℕ)))) →
        let αExt : ℕ → F := fun m => if hm : m < N then α ⟨m, hm⟩ else 0
        ∀ (n k : ℕ), (n = N ∨ n = N - 1) → k ≤ n →
          let H : Matrix (Fin (n - k)) (Fin (k + 1)) F :=
            Matrix.of (fun i j => αExt ((i : ℕ) + (j : ℕ)))
          min k (min (n - k) logB) ≤ Matrix.rank H)) := by
  intro F inst ft q ofVec laurentPrefix N hN l0 α β Q a hq hd _ hc hzero he logB hb αExt n k hn hk H
  have hα (z : ℕ) (hz : z < N) :
      αExt z = FareyHank.trc Q (Polynomial.X^z * a) + β ⟨z,hz⟩ := by
    unfold αExt
    rw [dite_eq_left hz, he]
    rfl
  unfold l0 at hd hzero
  rcases hb with ⟨hz, hlog⟩ | ⟨idx, hne, hbefore, hlog⟩
  · apply FareyHank.rankAny (t := N) hq hc αExt _ (.inl (by omega)) (by omega)
      (by omega) hk (by omega) (by omega)
    intro z hz'
    rw [hα z hz', hz, add_zero]
  · have ht : N / 2 + Q.natDegree ≤ idx.val := by
      by_contra h
      exact hne (hzero idx (by omega))
    apply FareyHank.rankAny (t := idx.val) hq hc αExt _ (.inr ⟨by omega, ?_⟩) (by omega)
      (by omega) hk (by omega) (by omega)
    swap
    · rw [hα idx.val idx.isLt]
      exact fun h => hne (add_left_cancel (h.trans (add_zero _).symm))
    · intro z hz'
      rw [hα z (by omega), hbefore _ (Fin.mk_lt_mk.mpr hz'), add_zero]
