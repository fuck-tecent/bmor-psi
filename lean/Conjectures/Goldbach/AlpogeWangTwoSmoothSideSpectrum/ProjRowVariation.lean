import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjProfile

/- ProjRowVariation -/
section SourceProjRowVariation

namespace WangSieve
open Finset
open scoped Classical
noncomputable section

variable {σ ι κ : Type*} {S : Finset σ} {I : Finset ι} {J : Finset κ}
  {W : σ → ι → κ → ℝ} {B M : ℝ}

def Rows (S : Finset σ) (I : Finset ι) (J : Finset κ) (W : σ → ι → κ → ℝ) (B : ℝ) : Prop :=
  ∀ U ⊆ I, ∀ V ⊆ J, (∑ s ∈ S, |∑ i ∈ U, ∑ j ∈ V, W s i j|) ≤ B

lemma Rows.subset (h : Rows S I J W B) {U : Finset ι} {V : Finset κ}
    (hu : U ⊆ I) (hv : V ⊆ J) : Rows S U V W B :=
  fun _ hx _ hy => h _ (hx.trans hu) _ (hy.trans hv)

lemma Rows.right (h : Rows S I J W B) (hm : 0 ≤ M)
    (A : σ → ℝ) (ha : ∀ s ∈ S, |A s| ≤ M) :
    |∑ j ∈ J, ∑ i ∈ I, ∑ s ∈ S, W s i j * A s| ≤ M * B := by
  have he : (∑ j ∈ J, ∑ i ∈ I, ∑ s ∈ S, W s i j * A s) =
      ∑ s ∈ S, (∑ i ∈ I, ∑ j ∈ J, W s i j) * A s := by
    simp only [sum_mul]
    rw [sum_comm, sum_comm (s := S)]
    refine sum_congr rfl fun _ _ => sum_comm
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (h _ (Subset.refl I) _ (Subset.refl J)) hm))
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (ha s hs) (abs_nonneg _)

lemma Rows.one (h : Rows S I J W B) (hb : 0 ≤ B) (hm : 0 ≤ M) {Y : κ → ℝ}
    (hy : ∀ j ∈ J, 1 ≤ Y j ∧ Y j ≤ 2)
    (F G : σ → ℝ → ℝ) (hf : ∀ s ∈ S, |F s 1| ≤ 5*M)
    (hg : ∀ s ∈ S, ∀ t, 1 ≤ t → t ≤ 2 → |G s t| ≤ 5*M)
    (hd : ∀ s ∈ S, ∀ t, 1 ≤ t → t ≤ 2 → HasDerivAt (F s) (G s t) t) :
    |∑ i ∈ I, ∑ j ∈ J, ∑ s ∈ S, W s i j * F s (Y j)| ≤ 10*M*B := by
  rw [sum_comm]
  let H := fun (D : σ → ℝ → ℝ) j t => ∑ i ∈ I, ∑ s ∈ S, W s i j * D s t
  refine (variation_anchor J Y (H F) (H G) (by norm_num : (1:ℝ) ≤ 2)
    (by positivity : 0 ≤ 5*M*B) hy ?_ (h.right (by positivity) _ hf) ?_).trans_eq (by ring)
  · intro j _ t ht ht'
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun s hs =>
      (hd s hs t ht ht').const_mul _
  · intro U hu t ht ht'
    exact (h.subset (Subset.refl I) hu).right (by positivity) (fun s => G s t)
      (fun s hs => hg s hs t ht ht')

lemma profile_weaken {n : ℕ} {F : ℝ → ℝ} {N : ℝ} (h : Profile n M F) (hm : M ≤ N) :
    Profile n N F := by
  induction n generalizing F with
  | zero => exact fun x hx hx' => (h x hx hx').trans hm
  | succ n ih =>
    rw [Profile] at h ⊢
    obtain ⟨h,G,hG,hd⟩ := h
    exact ⟨ih h,G,ih hG,hd⟩

lemma profile_series {n : ℕ} {F : σ → ℝ → ℝ} (h : ∀ s ∈ S, Profile (n+1) M (F s)) :
    ∃ G : σ → ℝ → ℝ, (∀ s ∈ S, Profile n M (G s)) ∧
      ∀ s ∈ S, ∀ x, 1 ≤ x → x ≤ 16 → HasDerivAt (F s) (G s x) x := by
  have hs := fun s hs => (show ∃ G, Profile n M G ∧
      ∀ x, 1 ≤ x → x ≤ 16 → HasDerivAt (F s) (G x) x from (h s hs).2)
  let G := fun s => if hv : s ∈ S then Classical.choose (hs s hv) else (fun _ => 0)
  refine ⟨G,?_,?_⟩
  · intro s hv
    simp only [G,dite_eq_left hv]
    exact (Classical.choose_spec (hs s hv)).1
  · intro s hv
    simp only [G,dite_eq_left hv]
    exact (Classical.choose_spec (hs s hv)).2

end
end WangSieve

end SourceProjRowVariation

/- ProjRowBoth -/
section SourceProjRowBoth

namespace WangSieve
open Finset
open scoped Classical
noncomputable section

variable {σ ι κ : Type*} {S : Finset σ} {I : Finset ι} {J : Finset κ}
  {W : σ → ι → κ → ℝ} {B M : ℝ}

lemma Rows.both (h : Rows S I J W B) (hb : 0 ≤ B) (hm : 0 ≤ M) {X : ι → ℝ} {Y : κ → ℝ}
    (hx : ∀ i ∈ I, 1 ≤ X i ∧ X i ≤ 2) (hy : ∀ j ∈ J, 1 ≤ Y j ∧ Y j ≤ 2)
    {F : σ → ℝ → ℝ} (hf : ∀ s ∈ S, Profile 2 M (F s)) :
    |∑ i ∈ I, ∑ j ∈ J, ∑ s ∈ S, W s i j * F s (X i * Y j)| ≤ 20*M*B := by
  obtain ⟨G,hg,hd⟩ := profile_series (n := 1) hf
  obtain ⟨H,hh,hd'⟩ := profile_series (n := 0) hg
  let A := fun i t => ∑ j ∈ J, ∑ s ∈ S, W s i j * F s (t * Y j)
  let D := fun i t => ∑ j ∈ J, ∑ s ∈ S, W s i j * (G s (t * Y j) * Y j)
  have h0 (s : σ) (hs : s ∈ S) (t : ℝ) (ht : 1 ≤ t) (ht' : t ≤ 16) :
      |G s t| ≤ M := (hg s hs).1 t ht ht'
  have hp (t v : ℝ) (ht : 1 ≤ t) (ht' : t ≤ 2) (hv : 1 ≤ v) (hv' : v ≤ 2) :
      1 ≤ t*v ∧ t*v ≤ 16 := ⟨one_le_mul_of_one_le_of_one_le ht hv,by nlinarith⟩
  refine (variation_anchor I X A D (by norm_num : (1:ℝ) ≤ 2) (by positivity : 0 ≤ 10*M*B)
    hx ?_ (show |∑ i ∈ I, A i 1| ≤ 10*M*B from ?_) ?_).trans_eq (by ring)
  · intro i _ t ht ht'
    refine HasDerivAt.fun_sum fun j hj => HasDerivAt.fun_sum fun s hs => ?_
    obtain ⟨h₁,h₂⟩ := hp _ _ ht ht' (hy j hj).1 (hy j hj).2
    have he : HasDerivAt (fun z => z*Y j) (Y j) t :=
      by simpa using (hasDerivAt_id' t).mul_const (Y j)
    exact ((hd s hs _ h₁ h₂).comp t he).const_mul _
  · simp only [A,one_mul]
    refine h.one hb hm hy F G ?_ ?_ ?_
    · intro s hs
      have hF : |F s 1| ≤ M := (hf s hs).1.1 _ le_rfl (by norm_num)
      linarith
    · intro s hs t ht ht'
      exact (h0 s hs t ht (by linarith)).trans (by linarith)
    · intro s hs t ht ht'
      exact hd s hs t ht (by linarith)
  · intro U hu t ht ht'
    refine (h.subset hu (Subset.refl J)).one hb hm hy
      (fun s v => G s (t*v) * v) (fun s v => H s (t*v) * t * v + G s (t*v) * 1) ?_ ?_ ?_
    · intro s hs
      simp only [mul_one]
      exact (h0 s hs t ht (by linarith)).trans (by linarith)
    · intro s hs v hv hv'
      obtain ⟨h₁,h₂⟩ := hp _ _ ht ht' hv hv'
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos (zero_lt_one.trans_le ht),
        abs_of_pos (zero_lt_one.trans_le hv),mul_one]
      refine le_trans (add_le_add ?_ (h0 s hs _ h₁ h₂))
        (show M*2*2+M ≤ 5*M by linarith)
      exact mul_le_mul (mul_le_mul (hh s hs _ h₁ h₂) ht' (by linarith) hm)
        hv' (by linarith) (by positivity)
    · intro s hs v hv hv'
      obtain ⟨h₁,h₂⟩ := hp _ _ ht ht' hv hv'
      have he : HasDerivAt (fun z => t*z) t v := by simpa using (hasDerivAt_id' v).const_mul t
      exact ((hd' s hs _ h₁ h₂).comp v he).mul (hasDerivAt_id' v)

lemma Rows.absolute (h : Rows S I J W B) (hb : 0 ≤ B) (hm : 0 ≤ M) {X : ι → ℝ} {Y : κ → ℝ}
    (hx : ∀ i ∈ I, 1 ≤ X i ∧ X i ≤ 2) (hy : ∀ j ∈ J, 1 ≤ Y j ∧ Y j ≤ 2)
    {F : σ → ℝ → ℝ} (hf : ∀ s ∈ S, Profile 2 M (F s)) :
    (∑ s ∈ S, |∑ i ∈ I, ∑ j ∈ J, W s i j * F s (X i * Y j)|) ≤ 20*M*B := by
  let val := fun s => ∑ i ∈ I, ∑ j ∈ J, W s i j * F s (X i * Y j)
  let sign := fun s => if 0 ≤ val s then (1:ℝ) else -1
  have hs : Rows S I J (fun s i j => sign s * W s i j) B := by
    intro P hP Q hQ
    simp only [← mul_sum,abs_mul]
    have hsign (s : σ) : |sign s| = 1 := by unfold sign; split <;> simp
    simp only [hsign,one_mul]
    exact h P hP Q hQ
  refine le_trans ?_ ((le_abs_self _).trans (hs.both hb hm hx hy hf))
  conv_rhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm (s := I)]
  refine sum_le_sum fun s _ => ?_
  simp only [mul_assoc,← mul_sum]
  change |val s| ≤ sign s * val s
  unfold sign
  split
  · rename_i hle
    rw [one_mul,abs_of_nonneg hle]
  · rename_i hn
    rw [neg_one_mul,abs_of_neg (not_le.mp hn)]

end
end WangSieve

end SourceProjRowBoth
