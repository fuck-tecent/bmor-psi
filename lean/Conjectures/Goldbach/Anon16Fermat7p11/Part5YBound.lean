import Conjectures.Goldbach.Anon16Fermat7p11.Part5Reduced
import Conjectures.Goldbach.Anon16Fermat7p11.Part5XGlobal
import Conjectures.Goldbach.Anon16Fermat7p11.Part5Descent

noncomputable section
namespace F711.Descent
open Polynomial

theorem fg_of_height {h : Jac c3 → ℝ} {C : ℝ} [Northcott h]
    (hn : ∀ x, 0 ≤ h x) (hp : ∀ x y, |h (x+y) + h (x-y) - 2 * (h x + h y)| ≤ C) :
    Module.Finite ℤ (Jac c3) :=
  Module.Finite.iff_addGroup_fg.mpr (AddCommGroup.fg_of_descent' finite_mod_two hn hp)

theorem two_values {G A : Type*} [Zero G] [Zero A] (f : G → A) (hf : f 0 = 0)
    [Finite (Set.range f)] (hb : Nat.card (Set.range f) ≤ 2) :
    ∃ R, ∀ X, f X = 0 ∨ f X = f R := by
  have h0 : 0 ∈ Set.range f := ⟨0,hf⟩
  change (Set.range f).ncard ≤ 2 at hb
  rcases hb.eq_or_lt with h|h
  · obtain ⟨x,y,_,he⟩ := Set.ncard_eq_two.mp h
    have hz := h0
    rw [he,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · obtain ⟨R,hR⟩ : y ∈ Set.range f := by simp [he]
      refine ⟨R,fun X => ?_⟩
      have hx : f X ∈ Set.range f := ⟨X,rfl⟩
      rwa [he,Set.mem_insert_iff,Set.mem_singleton_iff,← hR] at hx
    · obtain ⟨R,hR⟩ : x ∈ Set.range f := by simp [he]
      refine ⟨R,fun X => ?_⟩
      have hx : f X ∈ Set.range f := ⟨X,rfl⟩
      rwa [he,Set.mem_insert_iff,Set.mem_singleton_iff,← hR,or_comm] at hx
  · exact ⟨0,fun X => Or.inl ((Set.ncard_le_one_iff (Set.range f).toFinite).mp
      (by omega) ⟨X,rfl⟩ h0)⟩

def globalMul (x y : D0.Global K L) : D0.Global K L :=
  ⟨x.val * y.val, by
    exact ⟨by rw [map_mul,x.prop.1,y.prop.1,one_mul],
      by rw [map_mul,x.prop.2,y.prop.2,one_mul]⟩⟩

theorem small_candidate (P : Jac c3) :
    ∃ A V : K[X], A.Monic ∧ IsCoprime c3 A ∧ A ∣ c3 - V^2 ∧
      A.natDegree ≤ 5 ∧ V.natDegree < A.natDegree + 1 ∧ deltaC P = sc (candidate A) := by
  obtain ⟨A,V,ha,hc,hv,hd,hdv,he⟩ := reduced_pair c3_irreducible c3_degree P
  refine ⟨A,V,ha,hc,hv,hd,hdv,?_⟩
  rcases he with e|e
  · rw [e]
    exact delta_pair c3_odd ha hc hv
  · rw [e,map_neg,deltaC,delta_pair c3_odd ha hc hv]
    have h := sc_even (sc (candidate A))
    rw [two_smul ℕ (sc (candidate A))] at h
    symm
    exact (eq_neg_iff_add_eq_zero (a := sc (candidate A)) (b := sc (candidate A))).mpr h

/-- Representatives distinguished by a test trivial on local images give
disjoint translates of the descent image in the global group. -/
theorem image_times_tests {ι B : Type} [Finite ι] [CommGroup B]
    (reps : ι → D0.Global K L) (test : D0.SC Lˣ →* B)
    (hi : Function.Injective (fun i => test (reps i).val))
    (ht : ∀ A V : K[X], A.Monic → IsCoprime c3 A → A ∣ c3 - V^2 →
      A.natDegree ≤ 5 → V.natDegree < A.natDegree + 1 → test (sc (candidate A)).toMul = 1) :
    Nat.card imageC * Nat.card ι ≤ Nat.card (D0.ClTwo L) * 32768 := by
  have ht' (x : imageC) : test (embedGlobal x).val = 1 := by
    obtain ⟨P,hP⟩ := x.prop
    obtain ⟨A,V,ha,hc,hv,hd,hdv,he⟩ := small_candidate P
    change test x.val.toMul = 1
    rw [← hP,he]
    exact ht A V ha hc hv hd hdv
  let g : imageC × ι → D0.Global K L := fun p => globalMul (embedGlobal p.1) (reps p.2)
  have hg : Function.Injective g := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    have e : (embedGlobal x).val * (reps i).val = (embedGlobal y).val * (reps j).val :=
      congrArg (fun a : D0.Global K L => a.val) h
    have t := congrArg test e
    rw [map_mul,map_mul,ht',ht',one_mul,one_mul] at t
    have ij : i = j := hi t
    subst j
    have xy := embedGlobal_injective (Subtype.ext (mul_right_cancel e))
    rw [xy]
  let := global_finite
  rw [← Nat.card_prod]
  exact (Nat.card_le_card_of_injective g hg).trans global_bound

private lemma atMostTwo {a b c : ℕ} (hp : 0 < a) (hc : a*16384 ≤ b) (h : c*b ≤ a*32768) :
    c ≤ 2 :=
  Nat.le_of_mul_le_mul_right (h.trans (by
    rw [show 32768 = 16384*2 by decide, ← mul_assoc, mul_comm 2 b]
    exact Nat.mul_le_mul_right 2 hc)) ((Nat.mul_pos hp (by decide)).trans_le hc)

theorem class_two_positive : 0 < Nat.card (D0.ClTwo L) := by
  let : Nonempty (D0.ClTwo L) := ⟨⟨1,one_pow _⟩⟩
  exact Nat.card_pos

theorem small_cover (hb : Nat.card imageC ≤ 2) :
    ∃ R, ∀ X, deltaC X = 0 ∨ deltaC X = deltaC R := by
  let := finite_image
  exact two_values (A := SC L) (G := Jac c3) deltaC (map_zero deltaC) hb

theorem rankC_of_small (hfg : Module.Finite ℤ (Jac c3)) (hb : Nat.card imageC ≤ 2)
    (P Q : Jac c3) : Dependent P Q := by
  obtain ⟨R,hR⟩ := small_cover hb
  exact dependent_of_descent (p := c3) (A := SC L) deltaC (fun X => (deltaC_kernel X).mp) R hR P Q

theorem rankC_of_tests (hfg : Module.Finite ℤ (Jac c3)) {ι B : Type} [Finite ι] [CommGroup B]
    (reps : ι → D0.Global K L) (test : D0.SC Lˣ →* B)
    (hc : Nat.card (D0.ClTwo L) * 16384 ≤ Nat.card ι)
    (hi : Function.Injective (fun i => test (reps i).val))
    (ht : ∀ A V : K[X], A.Monic → IsCoprime c3 A → A ∣ c3 - V^2 →
      A.natDegree ≤ 5 → V.natDegree < A.natDegree + 1 → test (sc (candidate A)).toMul = 1) (P Q : Jac c3) : Dependent P Q := by
  exact rankC_of_small hfg (atMostTwo class_two_positive hc (image_times_tests reps test hi ht)) P Q

end F711.Descent
end
