import Mathlib

namespace FoldPB
variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A]

abbrev Vec (R : Type) := Fin 2 → R
def det (u v : Vec R) := u 0 * v 1 - u 1 * v 0

lemma make [Finite R] (u v : Vec R) (hd : IsUnit (det u v)) :
    ∃ e : Vec R ≃+ Vec R, ∀ x, e x = x 0 • u + x 1 • v := by
  let L : Vec R →+ Vec R := {
    toFun := fun x => x 0 • u + x 1 • v
    map_zero' := by simp
    map_add' := by intro x y; simp only [Pi.add_apply, add_smul]; abel }
  have hi : Function.Injective L := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    change x 0 * u 0 + x 1 * v 0 = y 0 * u 0 + y 1 * v 0 at h0
    change x 0 * u 1 + x 1 * v 1 = y 0 * u 1 + y 1 * v 1 at h1
    funext i
    apply hd.mul_left_cancel
    unfold det
    fin_cases i
    · dsimp
      linear_combination v 1 * h0 - v 0 * h1
    · dsimp
      linear_combination u 0 * h1 - u 1 * h0
  exact ⟨AddEquiv.ofBijective L ⟨hi, Finite.surjective_of_injective hi⟩, fun _ => rfl⟩


set_option maxHeartbeats 800000 in
lemma combine [IsLocalRing R] (I : Ideal R) (u v k l : Vec R) (a b c d : R)
    (h : det (a • u + b • v + k) (c • u + d • v + l) = 1)
    (h0 : det u v ∈ I) (h1 : det u (v+l) ∈ I) (h2 : det (u+l) v ∈ I)
    (h3 : det u (v+k) ∈ I) (h4 : det (u+k) v ∈ I)
    (h5 : det (u+k) (v+l) ∈ I) : (1:R) ∈ I := by
  rw [← h, show det (a • u + b • v + k) (c • u + d • v + l) =
      (a*d-b*c) * det u v + a * (det u (v+l) - det u v) +
      b * (det u v - det (u+l) v) + c * (det u v - det u (v+k)) +
      d * (det (u+k) v - det u v) +
      (det (u+k) (v+l) - det (u+k) v - det u (v+l) + det u v) by
        simp only [det, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
  repeat' first | assumption | apply I.add_mem | apply I.sub_mem | apply I.mul_mem_left

lemma transport {m : ℕ} [NeZero m] (f h : Vec (ZMod m) →+ A)
    (u v : Vec (ZMod m)) (hu : f u = h ![1,0]) (hv : f v = h ![0,1]) (x : Vec (ZMod m)) :
    f (x 0 • u + x 1 • v) = h x := by
  have sm (r : ZMod m) (w : Vec (ZMod m)) : r • w = r.val • w := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.natCast_zmod_val]
  have ht : x 0 • (![1,0] : Vec (ZMod m)) + x 1 • (![0,1] : Vec (ZMod m)) = x := by
    funext i
    fin_cases i <;> simp
  conv => rhs; rw [← ht]
  simp only [sm, map_add, map_nsmul, hu, hv]

end FoldPB



theorem Conjectures.Erdos.Ea14PrimaryBasis : (by
  classical
  exact
    ∀ (A : Type) [AddCommGroup A] [Finite A],
    ∀ (p n : ℕ) [Fact (Nat.Prime p)], 1 ≤ n →
    let V := Fin 2 → ZMod (p^n)
    ∀ f h : V →+ A, Function.Surjective f → Function.Surjective h →
    ∃ e : V ≃+ V, ∀ x, f (e x) = h x) := by
  classical
  intro A _ _ p n _ hn V f h hf hh
  have : NeZero n := ⟨by omega⟩
  let e₀ : V := ![1,0]
  let e₁ : V := ![0,1]
  obtain ⟨u,hu⟩ := hf (h e₀)
  obtain ⟨v,hv⟩ := hf (h e₁)
  obtain ⟨x,hx⟩ := hh (f e₀)
  obtain ⟨y,hy⟩ := hh (f e₁)
  let k := e₀ - (x 0 • u + x 1 • v)
  let l := e₁ - (y 0 • u + y 1 • v)
  have hk : f k = 0 := by
    unfold k
    rw [map_sub, FoldPB.transport f h u v hu hv, hx, sub_self]
  have hl : f l = 0 := by
    unfold l
    rw [map_sub, FoldPB.transport f h u v hu hv, hy, sub_self]
  by_contra hnex
  let I := IsLocalRing.maximalIdeal (ZMod (p^n))
  have bad (s t : V) (hs : f s = h e₀) (ht : f t = h e₁) : FoldPB.det s t ∈ I := by
    by_contra hm
    obtain ⟨e,he⟩ := FoldPB.make s t (IsLocalRing.notMem_maximalIdeal.mp hm)
    apply hnex
    refine ⟨e, fun z => ?_⟩
    rw [he]
    exact FoldPB.transport f h s t hs ht z
  have one : FoldPB.det (x 0 • u + x 1 • v + k) (y 0 • u + y 1 • v + l) = 1 := by
    unfold k l
    rw [add_sub_cancel, add_sub_cancel]
    simp [FoldPB.det, e₀, e₁]
  apply IsLocalRing.notMem_maximalIdeal.mpr (isUnit_one : IsUnit (1 : ZMod (p^n)))
  apply FoldPB.combine I u v k l (x 0) (x 1) (y 0) (y 1) one
  all_goals apply bad <;> simp [map_add, hk, hl, hu, hv]
