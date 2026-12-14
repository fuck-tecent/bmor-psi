import Mathlib

namespace ProofMesh.Node_p837_book_halving_from_windows_v1
section ProofMeshHelpers
/- Proof module: StationarityBook9. -/
section PMCombined0
open scoped BigOperators
namespace P837Blowup
variable {V : Type*} [DecidableEq V]

def fiber (S : Finset V) (c : V → ℕ) (i : ℕ) : Finset V :=
  S.filter (fun x => c x = i)

def block (S : Finset V) (c : V → ℕ) (p : ℕ × ℕ × ℕ) : Finset (Finset V) :=
  ((fiber S c p.1 ×ˢ (fiber S c p.2.1 ×ˢ fiber S c p.2.2))).image
    (fun x => {x.1, x.2.1, x.2.2})

theorem block_card (S : Finset V) (c : V → ℕ) (p : ℕ × ℕ × ℕ)
    (h₁ : p.1 < p.2.1) (h₂ : p.2.1 < p.2.2) :
    (block S c p).card = (fiber S c p.1).card *
      ((fiber S c p.2.1).card * (fiber S c p.2.2).card) := by
  unfold block
  rw [Finset.card_image_of_injOn]
  · simp
  intro x hx y hy hxy
  rcases x with ⟨x₁,x₂,x₃⟩
  rcases y with ⟨y₁,y₂,y₃⟩
  simp only [Finset.mem_coe, Finset.mem_product, fiber, Finset.mem_filter] at hx hy
  change ({x₁,x₂,x₃} : Finset V) = {y₁,y₂,y₃} at hxy
  have hx₁ : x₁ ∈ ({y₁,y₂,y₃} : Finset V) := by rw [← hxy]; simp
  have hx₂ : x₂ ∈ ({y₁,y₂,y₃} : Finset V) := by rw [← hxy]; simp
  have hx₃ : x₃ ∈ ({y₁,y₂,y₃} : Finset V) := by rw [← hxy]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂ hx₃
  have elim {a b : V} (h : a = b) : c a = c b := congrArg c h
  have h1 : x₁ = y₁ := by rcases hx₁ with h|h|h <;> first | exact h | have hh := elim h; omega
  have h2 : x₂ = y₂ := by rcases hx₂ with h|h|h <;> first | exact h | have hh := elim h; omega
  have h3 : x₃ = y₃ := by rcases hx₃ with h|h|h <;> first | exact h | have hh := elim h; omega
  simp [h1,h2,h3]

theorem block_image_color (S : Finset V) (c : V → ℕ) (p : ℕ × ℕ × ℕ)
    {e : Finset V} (he : e ∈ block S c p) :
    e.image c = {p.1, p.2.1, p.2.2} := by
  obtain ⟨⟨x,y,z⟩,hm,rfl⟩ := Finset.mem_image.mp he
  simp only [Finset.mem_product, fiber, Finset.mem_filter] at hm
  simp [hm.1.2,hm.2.1.2,hm.2.2.2]

theorem blowup_card (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2)
    (S : Finset V) (c : V → ℕ) :
    (T.biUnion (block S c)).card =
      ∑ p ∈ T, (fiber S c p.1).card * ((fiber S c p.2.1).card * (fiber S c p.2.2).card) := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun p hp => block_card S c p (hT p hp).1 (hT p hp).2)
  intro p hp q hq hn
  change Disjoint (block S c p) (block S c q)
  rw [Finset.disjoint_left]
  intro e hep heq
  apply hn
  have h := (block_image_color S c p hep).symm.trans (block_image_color S c q heq)
  obtain ⟨hp₁,hp₂⟩ := hT p hp
  obtain ⟨hq₁,hq₂⟩ := hT q hq
  have hmem (t : ℕ) :
      (t = p.1 ∨ t = p.2.1 ∨ t = p.2.2) ↔ (t = q.1 ∨ t = q.2.1 ∨ t = q.2.2) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      (show t ∈ ({p.1,p.2.1,p.2.2} : Finset ℕ) ↔ t ∈ ({q.1,q.2.1,q.2.2} : Finset ℕ) by rw [h])
  have h₁ := (hmem p.1).1 (Or.inl rfl)
  have h₂ := (hmem p.2.1).1 (Or.inr (Or.inl rfl))
  have h₃ := (hmem p.2.2).1 (Or.inr (Or.inr rfl))
  have h₄ := (hmem q.1).2 (Or.inl rfl)
  have h₅ := (hmem q.2.2).2 (Or.inr (Or.inr rfl))
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem blowup_induce [Fintype V] (T : Finset (ℕ × ℕ × ℕ)) (S : Finset V) (c : V → ℕ) :
    (T.biUnion (block (Finset.univ : Finset V) c)).filter (fun e => e ⊆ S) =
      T.biUnion (block S c) := by
  classical
  ext e
  simp only [Finset.mem_filter,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨p,hp,he⟩,hs⟩
    obtain ⟨⟨x,y,z⟩,hm,rfl⟩ := Finset.mem_image.mp he
    refine ⟨p,hp,Finset.mem_image.mpr ⟨(x,y,z),?_,rfl⟩⟩
    simp only [Finset.mem_product, fiber, Finset.mem_filter,Finset.mem_univ,true_and] at hm
    simp only [Finset.mem_product, fiber, Finset.mem_filter]
    exact ⟨⟨hs (by simp),hm.1⟩,⟨hs (by simp),hm.2.1⟩,⟨hs (by simp),hm.2.2⟩⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨⟨x,y,z⟩,hm,rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_product, fiber, Finset.mem_filter] at hm
    refine ⟨⟨p,hp,Finset.mem_image.mpr ⟨(x,y,z),?_,rfl⟩⟩,?_⟩
    · simpa [fiber] using And.intro hm.1.2 (And.intro hm.2.1.2 hm.2.2.2)
    · intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      exact hm.1.1
      exact hm.2.1.1
      exact hm.2.2.1

theorem blowup_uniform (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2)
    (S : Finset V) (c : V → ℕ) {e : Finset V} (he : e ∈ T.biUnion (block S c)) :
    e.card = 3 := by
  obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp he
  obtain ⟨⟨x,y,z⟩,hm,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨h₁,h₂⟩ := hT p hp
  simp only [Finset.mem_product, fiber, Finset.mem_filter] at hm
  have hxy : x ≠ y := by intro hh; have := congrArg c hh; omega
  have hxz : x ≠ z := by intro hh; have := congrArg c hh; omega
  have hyz : y ≠ z := by intro hh; have := congrArg c hh; omega
  rw [Finset.card_insert_of_notMem (by simp [hxy,hxz]), Finset.card_insert_of_notMem (by simpa using hyz)]
  simp

end P837Blowup
open Filter
open scoped Topology BigOperators
namespace P837Density

theorem choose_three_mul (m : ℕ) :
    6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  have h₁ := Nat.choose_succ_right_eq m 1
  have h₂ := Nat.choose_succ_right_eq m 2
  norm_num at h₁ h₂
  calc
    6 * m.choose 3 = (m.choose 3 * 3) * 2 := by ring
    _ = (m.choose 2 * 2) * (m - 2) := by rw [h₂]; ring
    _ = m * (m - 1) * (m - 2) := by rw [h₁]

theorem choose_three_real (m : ℕ) (hm : 3 ≤ m) :
    6 * (m.choose 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
  have h := congrArg (fun x : ℕ => (x : ℝ)) (choose_three_mul m)
  push_cast [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_sub (show 2 ≤ m by omega)] at h
  exact h

noncomputable def correction (m : ℕ) : ℝ :=
  ((1 - (m : ℝ)⁻¹) * (1 - 2 * (m : ℝ)⁻¹))⁻¹

theorem correction_tendsto : Tendsto correction atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have h₂ := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul h)
  have hp := h₁.mul h₂
  have hc : Tendsto (fun m : ℕ => (1 - (m : ℝ)⁻¹) * (1 - 2 * (m : ℝ)⁻¹)) atTop (𝓝 1) := by
    convert hp using 1 <;> norm_num
  unfold correction
  simpa only [inv_one] using hc.inv₀ one_ne_zero

theorem density_eq_correction (m e : ℕ) (hm : 3 ≤ m) :
    (e : ℝ) / (m.choose 3 : ℝ) =
      ((6 : ℝ) * e / (m : ℝ)^3) * correction m := by
  have h0 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < (m.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have he := choose_three_real m hm
  unfold correction
  rw [show (m.choose 3 : ℝ) = ((m : ℝ) * ((m : ℝ)-1) * ((m : ℝ)-2)) / 6 by linarith]
  field_simp [show (m : ℝ) ≠ 0 by linarith, show (m : ℝ)-1 ≠ 0 by linarith,
    show (m : ℝ)-2 ≠ 0 by linarith] <;> ring

theorem no_jump_of_density_witness {v : ℕ → ℕ}
    (G : (n : ℕ) → Finset (Finset (Fin (v n)))) {α β c : ℝ}
    (hv : Tendsto v atTop atTop) (hG : ∀ n e, e ∈ G n → e.card = 3)
    (hac : α < c)
    (hglobal : Tendsto (fun n => ((G n).card : ℝ) / ((v n).choose 3 : ℝ)) atTop (𝓝 c))
    (hlocal : ∀ S : (n : ℕ) → Finset (Fin (v n)),
      Tendsto (fun n => (S n).card) atTop atTop →
      ∀ᶠ n in atTop, (((G n).filter (fun e => e ⊆ S n)).card : ℝ) /
        ((S n).card.choose 3 : ℝ) ≤ β) :
    ¬ (∀ w : ℕ → ℕ, Tendsto w atTop atTop →
      ∀ H : (n : ℕ) → Finset (Finset (Fin (w n))),
      (∀ n e, e ∈ H n → e.card = 3) →
      α < liminf (fun n => ((H n).card : ℝ) / ((w n).choose 3 : ℝ)) atTop →
      ∃ S : (n : ℕ) → Finset (Fin (w n)),
        Tendsto (fun n => (S n).card) atTop atTop ∧
        β < liminf (fun n => (((H n).filter (fun e => e ⊆ S n)).card : ℝ) /
          ((S n).card.choose 3 : ℝ)) atTop) := by
  intro h
  obtain ⟨S,hS,hlim⟩ := h v hv G hG (hglobal.liminf_eq.symm ▸ hac)
  apply (not_lt_of_ge ?_) hlim
  exact liminf_le_of_frequently_le (hlocal S hS).frequently
    ⟨0, by
      change ∀ᶠ n in atTop, 0 ≤ (((G n).filter (fun e => e ⊆ S n)).card : ℝ) /
        ((S n).card.choose 3 : ℝ)
      exact Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩

end P837Density
open scoped BigOperators Topology
open Filter
namespace P837Glue
open P837Blowup P837Density

def color {A : ℕ} (a : Fin A → ℕ) (m : ℕ) (x : Fin (A*m)) : ℕ :=
  a (finProdFinEquiv.symm x).1

theorem card_full_fiber {A : ℕ} (a : Fin A → ℕ) (m i : ℕ) :
    (fiber Finset.univ (color a m) i).card = (fiber Finset.univ a i).card * m := by
  classical
  let e : Fin (A*m) ≃ Fin A × Fin m := finProdFinEquiv.symm
  have hmap : (fiber Finset.univ (color a m) i).map e.toEmbedding =
      (fiber Finset.univ a i ×ˢ (Finset.univ : Finset (Fin m))) := by
    ext x
    obtain ⟨u,v⟩ := x
    constructor
    · intro hx
      obtain ⟨z,hz,he⟩ := Finset.mem_map.mp hx
      have hc : color a m z = i := (Finset.mem_filter.mp hz).2
      have hd : (e z).1 = u := congrArg Prod.fst he
      have hf : color a m z = a (e z).1 := rfl
      simp [fiber, ← hd, ← hf, hc]
    · intro hx
      have hc : a u = i := by simpa [fiber] using hx
      refine Finset.mem_map.mpr ⟨e.symm (u,v), ?_,e.apply_symm_apply (u,v)⟩
      have hf : color a m (e.symm (u,v)) = a (e (e.symm (u,v))).1 := rfl
      simp [fiber,hf,hc]
  simpa [Finset.card_product] using congrArg Finset.card hmap

noncomputable def cubic (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) : ℝ :=
  6 * ∑ p ∈ T, w p.1 * (w p.2.1 * w p.2.2)

theorem cubic_uniform_size {V : Type*} [DecidableEq V]
    (T : Finset (ℕ × ℕ × ℕ)) (hT : ∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2)
    (S : Finset V) (a : V → ℕ) :
    ((6 : ℝ) * (T.biUnion (block S a)).card / (S.card : ℝ)^3) =
      cubic T (fun i => (fiber S a i).card / (S.card : ℝ)) := by
  unfold cubic
  rw [blowup_card T hT]
  push_cast
  rw [mul_div_assoc,Finset.sum_div]
  apply congrArg ((6 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hz : (S.card : ℝ) = 0
  · simp [hz]
  field_simp [hz]

theorem sum_fiber_eq {V : Type*} [DecidableEq V]
    (R : Finset ℕ) (S : Finset V) (a : V → ℕ) (ha : ∀ x ∈ S, a x ∈ R)
    (hS : 0 < S.card) :
    ∑ i ∈ R, (fiber S a i).card / (S.card : ℝ) = 1 := by
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have he := Finset.card_eq_sum_card_fiberwise (f:=a) (s:=S) (t:=R)
    (fun x hx => ha x hx)
  change S.card = ∑ i ∈ R, (fiber S a i).card at he
  rw [← he, div_self]
  exact_mod_cast Nat.ne_of_gt hS
theorem no_jump_of_template {α β lam : ℝ} (hlamβ : lam < β) (hlam : 0 ≤ lam)
    (T : Finset (ℕ × ℕ × ℕ)) (hT : ∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2)
    (R : Finset ℕ) (A : ℕ) (hA : 0 < A)
    (a : Fin A → ℕ) (ha : ∀ i, a i ∈ R)
    (hα : α < cubic T (fun i => (fiber Finset.univ a i).card / (A : ℝ)))
    (hb : ∀ w : ℕ → ℝ, (∀ i, 0 ≤ w i) → (∑ i ∈ R, w i) = 1 →
      cubic T w ≤ lam) :
    ¬ (∀ w : ℕ → ℕ, Tendsto w atTop atTop →
      ∀ H : (n : ℕ) → Finset (Finset (Fin (w n))),
      (∀ n e, e ∈ H n → e.card = 3) →
      α < liminf (fun n => ((H n).card : ℝ) / ((w n).choose 3 : ℝ)) atTop →
      ∃ S : (n : ℕ) → Finset (Fin (w n)),
        Tendsto (fun n => (S n).card) atTop atTop ∧
        β < liminf (fun n => (((H n).filter (fun e => e ⊆ S n)).card : ℝ) /
          ((S n).card.choose 3 : ℝ)) atTop) := by
  classical
  let v : ℕ → ℕ := (A * ·)
  let G (n : ℕ) : Finset (Finset (Fin (v n))) := T.biUnion (block Finset.univ (color a n))
  let M := cubic T (fun i => (fiber Finset.univ a i).card / (A : ℝ))
  have hv : Tendsto v atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b,fun n hn => by
      change b ≤ A*n
      exact hn.trans (by simpa using Nat.mul_le_mul_right n (show 1 ≤ A by omega))⟩)
  refine no_jump_of_density_witness G hv (fun n e he => blowup_uniform T hT _ _ he) hα ?_ ?_
  · have ht : Tendsto (fun n => M * correction (v n)) atTop (𝓝 (M * 1)) :=
      tendsto_const_nhds.mul (correction_tendsto.comp hv)
    rw [mul_one] at ht
    apply ht.congr'
    filter_upwards [hv.eventually_ge_atTop 3, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
    rw [density_eq_correction _ _ hn]
    congr 1
    symm
    change ((6 : ℝ) * (T.biUnion (block Finset.univ (color a n))).card /
      (v n : ℝ)^3) = M
    rw [show (v n : ℝ) = ((Finset.univ : Finset (Fin (v n))).card : ℝ) by simp,
      cubic_uniform_size T hT]
    unfold M
    apply congrArg (cubic T)
    funext i
    rw [card_full_fiber]
    simp only [Finset.card_univ,Fintype.card_fin,v,Nat.cast_mul]
    have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact mul_div_mul_right _ _ hnz
  · intro S hs
    have ht : Tendsto (fun n => lam * correction (S n).card) atTop (𝓝 (lam * 1)) :=
      tendsto_const_nhds.mul (correction_tendsto.comp hs)
    rw [mul_one] at ht
    filter_upwards [ht.eventually_lt_const hlamβ, hs.eventually_ge_atTop 3] with n hn h3
    apply le_of_lt
    refine lt_of_le_of_lt ?_ hn
    rw [density_eq_correction _ _ h3]
    apply mul_le_mul_of_nonneg_right _ _
    · change ((6 : ℝ) * ((T.biUnion (block Finset.univ (color a n))).filter
        (fun e => e ⊆ S n)).card / ((S n).card : ℝ)^3) ≤ lam
      rw [blowup_induce T (S n) (color a n),cubic_uniform_size T hT]
      exact hb _ (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (sum_fiber_eq R (S n) (color a n) (fun x _ => ha _) (by omega))
    · unfold correction
      apply inv_nonneg.mpr
      have hmn : (3 : ℝ) ≤ (S n).card := by exact_mod_cast h3
      have hp : 0 < ((S n).card : ℝ) := by linarith
      rw [← one_div, mul_one_div]
      apply mul_nonneg <;> rw [sub_nonneg] <;> apply (div_le_iff₀ hp).2 <;> linarith

end P837Glue

open Filter
open scoped BigOperators Topology

namespace P837Realize

def cubic (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) : ℝ :=
  6 * ∑ p ∈ T, w p.1 * (w p.2.1 * w p.2.2)

theorem floor_limit (w : ℝ) (hw : 0 ≤ w) :
    Tendsto (fun n : ℕ => (⌊(n:ℝ)*w⌋₊:ℝ)/(n:ℝ)) atTop (𝓝 w) := by
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun n : ℕ => w - (n:ℝ)⁻¹) atTop (𝓝 w) := by
    simpa using (tendsto_const_nhds (x := w)).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply (le_div_iff₀ hn').2
    have he : (w-(n:ℝ)⁻¹)*(n:ℝ) = (n:ℝ)*w-1 := by field_simp [hn'.ne']
    rw [he]
    linarith only [Nat.lt_floor_add_one ((n:ℝ)*w)]
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply (div_le_iff₀ hn').2
    simpa [mul_comm] using (Nat.floor_le (mul_nonneg hn'.le hw))

theorem realization (R : Finset ℕ) (m : ℕ → ℕ) :
    ∃ a : Fin (∑ i ∈ R,m i) → ℕ,
      (∀ i, a i ∈ R) ∧
      (∀ j ∈ R, (Finset.univ.filter (fun i => a i = j)).card = m j) := by
  classical
  let X := Σ i : ↥R, Fin (m i.1)
  have hc : Fintype.card X = ∑ i ∈ R, m i := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_attach R m
  let E : Fin (∑ i ∈ R,m i) ≃ X :=
    (Equiv.cast (congrArg Fin hc.symm)).trans (Fintype.equivFin X).symm
  let a := fun i => (E i).1.1
  refine ⟨a, fun i => (E i).1.2, ?_⟩
  intro j hj
  let Y := ↥(Finset.univ.filter (fun i => a i = j))
  let e : Y ≃ Fin (m j) :=
    { toFun := fun i => Fin.cast (congrArg m (Finset.mem_filter.mp i.2).2) (E i.1).2
      invFun := fun b => ⟨E.symm ⟨⟨j,hj⟩,b⟩, by simp [a]⟩
      left_inv := by
        intro i
        apply Subtype.ext
        apply E.injective
        rw [Equiv.apply_symm_apply]
        have hmem := (Finset.mem_filter.mp i.2).2
        have he : (⟨j,hj⟩ : ↥R) = (E i.1).1 := Subtype.ext hmem.symm
        apply Sigma.ext he
        apply (Fin.heq_ext_iff (congrArg (fun r : ↥R => m r.1) he)).2
        rfl
      right_inv := by
        intro b
        apply Fin.ext
        change (E (E.symm ⟨⟨j,hj⟩,b⟩)).2.val = b.val
        rw [Equiv.apply_symm_apply] }
  have h := Fintype.card_congr e
  change Fintype.card ↥(Finset.univ.filter (fun i => a i = j)) = Fintype.card (Fin (m j)) at h
  rw [Fintype.card_coe, Fintype.card_fin] at h
  exact h

theorem exists_empirical (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (w : ℕ → ℝ) (α : ℝ)
    (hw : ∀ i ∈ R, 0 ≤ w i) (hs : ∑ i ∈ R, w i = 1)
    (hT : ∀ p ∈ T, p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R)
    (hα : α < cubic T w) :
    ∃ (A : ℕ) (_ : 0 < A) (a : Fin A → ℕ),
      (∀ i, a i ∈ R) ∧
      α < cubic T (fun i => ((Finset.univ.filter (fun j => a j = i)).card:ℝ)/(A:ℝ)) := by
  classical
  let m : ℕ → ℕ → ℕ := fun n i => ⌊(n:ℝ)*w i⌋₊
  let q : ℕ → ℕ → ℝ := fun n i => (m n i:ℝ)/(n:ℝ)
  let u : ℕ → ℝ := fun n => ∑ i ∈ R, q n i
  let v : ℕ → ℕ → ℝ := fun n i => q n i / u n
  have hq (i : ℕ) (hi : i ∈ R) : Tendsto (fun n => q n i) atTop (𝓝 (w i)) :=
    floor_limit _ (hw i hi)
  have hu : Tendsto u atTop (𝓝 1) := by
    rw [← hs]
    exact tendsto_finsetSum R hq
  have hv (i : ℕ) (hi : i ∈ R) : Tendsto (fun n => v n i) atTop (𝓝 (w i)) := by
    have h := (hq i hi).div hu one_ne_zero
    rw [div_one] at h
    convert h using 1
  have hc : Tendsto (fun n => cubic T (v n)) atTop (𝓝 (cubic T w)) := by
    unfold cubic
    apply tendsto_const_nhds.mul
    apply tendsto_finsetSum
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := hT p hp
    exact (hv p.1 h₁).mul ((hv p.2.1 h₂).mul (hv p.2.2 h₃))
  have hchoose : ∀ᶠ n in atTop, 0 < u n ∧ α < cubic T (v n) :=
    (hu.eventually_const_lt zero_lt_one).and (hc.eventually_const_lt hα)
  obtain ⟨n,hn,hnα⟩ := hchoose.exists
  let A := ∑ i ∈ R,m n i
  have huA : u n = (A:ℝ)/(n:ℝ) := by simp [u,q,A, Finset.sum_div]
  have hA : 0 < A := by
    by_contra! hz
    have he : A=0 := Nat.eq_zero_of_le_zero hz
    simp [huA,he] at hn
  obtain ⟨a,ha,hf⟩ := realization R (m n)
  refine ⟨A,hA,a,ha,?_⟩
  have hvf (i : ℕ) (hi : i ∈ R) :
      ((Finset.univ.filter (fun j => a j = i)).card:ℝ)/(A:ℝ) = v n i := by
    rw [hf i hi]
    have hne : (n:ℝ) ≠ 0 := by intro hh; simp [huA,hh] at hn
    simp [v,q,huA,div_div_div_cancel_right₀,hne]
  convert hnα using 1
  unfold cubic
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := hT p hp
  dsimp only
  rw [hvf p.1 h₁,hvf p.2.1 h₂,hvf p.2.2 h₃]

end P837Realize

namespace P837Glue
theorem exists_empirical_of_real_weights (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (w : ℕ → ℝ) (α : ℝ)
    (hw : ∀ i ∈ R, 0 ≤ w i) (hs : ∑ i ∈ R, w i = 1)
    (hT : ∀ p ∈ T, p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R)
    (hα : α < cubic T w) :
    ∃ (A : ℕ) (_ : 0 < A) (a : Fin A → ℕ),
      (∀ i, a i ∈ R) ∧
      α < cubic T (fun i => ((P837Blowup.fiber Finset.univ a i).card:ℝ)/(A:ℝ)) := by
  exact P837Realize.exists_empirical R T w α hw hs hT hα
end P837Glue

open scoped BigOperators
open Filter
namespace P837Range
open P837Glue

def Valid (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) : Prop :=
  ∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
    p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R

def Weights (R : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ i ∈ R, 0 ≤ w i) ∧ ∑ i ∈ R, w i = 1

def Spectrum : Set ℝ := { x | 0 ≤ x ∧ ∀ ε > (0 : ℝ),
    ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
      Valid R T ∧ Weights R w ∧ x - ε < cubic T w ∧
      ∀ u, Weights R u → cubic T u ≤ x }

theorem spectrum_closed_from_below (x : ℝ)
    (h : ∀ ε > (0 : ℝ), ∃ y ∈ Spectrum, x - ε < y ∧ y ≤ x) :
    x ∈ Spectrum := by
  obtain ⟨z,hz,_,hzx⟩ := h 1 zero_lt_one
  refine ⟨hz.1.trans hzx,?_⟩
  intro ε hε
  obtain ⟨y,hy,hxy,hyx⟩ := h (ε/2) (by positivity)
  obtain ⟨R,T,w,hv,hw,hval,hupper⟩ := hy.2 (ε/2) (by positivity)
  exact ⟨R,T,w,hv,hw,by linarith,fun u hu => (hupper u hu).trans hyx⟩

theorem no_jump_of_spectrum {α β x : ℝ}
    (hα : α < x) (hx : x ∈ Spectrum) (hβ : x < β) :
    ¬ (∀ v : ℕ → ℕ, Tendsto v atTop atTop →
      ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
      (∀ n e, e ∈ G n → e.card = 3) →
      α < liminf (fun n => ((G n).card : ℝ) / ((v n).choose 3 : ℝ)) atTop →
      ∃ S : (n : ℕ) → Finset (Fin (v n)),
        Tendsto (fun n => (S n).card) atTop atTop ∧
        β < liminf (fun n => (((G n).filter (fun e => e ⊆ S n)).card : ℝ) /
          ((S n).card.choose 3 : ℝ)) atTop) := by
  obtain ⟨R,T,w,hT,hw,hval,hupper⟩ := hx.2 (x-α) (sub_pos.mpr hα)
  have hαw : α < cubic T w := by linarith
  obtain ⟨A,hA,a,ha,haval⟩ := exists_empirical_of_real_weights R T w α hw.1 hw.2
    (fun p hp => (hT p hp).2.2) hαw
  exact no_jump_of_template hβ hx.1 T (fun p hp => ⟨(hT p hp).1,(hT p hp).2.1⟩)
    R A hA a ha haval (fun u hu hs => hupper u ⟨fun i _ => hu i,hs⟩)

end P837Range
open scoped BigOperators
namespace P837Pairs

def ltPairs (K : Finset ℕ) := (K ×ˢ K).filter (fun p => p.1 < p.2)

theorem two_sum_pair (K : Finset ℕ) (w : ℕ → ℝ) :
    2 * (∑ p ∈ ltPairs K, w p.1 * w p.2) =
      (∑ i ∈ K, w i)^2 - ∑ i ∈ K, w i ^ 2 := by
  classical
  let L := ltPairs K
  let R := (K ×ˢ K).filter (fun p => p.2 < p.1)
  let D := (K ×ˢ K).filter (fun p => p.1 = p.2)
  have hLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro p hL hR
    exact lt_asymm (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2
  have hLRD : Disjoint (L ∪ R) D := by
    rw [Finset.disjoint_left]
    intro p hU hD
    rcases Finset.mem_union.mp hU with hL|hR
    · exact (ne_of_lt (Finset.mem_filter.mp hL).2) (Finset.mem_filter.mp hD).2
    · exact (ne_of_gt (Finset.mem_filter.mp hR).2) (Finset.mem_filter.mp hD).2
  have hu : K ×ˢ K = (L ∪ R) ∪ D := by
    ext p
    simp [L,R,D,ltPairs]
    have hr := lt_trichotomy p.1 p.2
    tauto
  have hr : (∑ p ∈ R, w p.1*w p.2) = ∑ p ∈ L, w p.1*w p.2 := by
    refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simp [R] at hp
      simp [L,ltPairs,hp.1.1,hp.1.2,hp.2]
    · intro a ha b hb hab
      simpa using congrArg Prod.swap hab
    · intro p hp
      refine ⟨p.swap,?_,by simp⟩
      simp [L,ltPairs] at hp
      simp [R,hp.1.1,hp.1.2,hp.2]
    · intro p hp
      exact mul_comm _ _
  have hd : (∑ p ∈ D, w p.1*w p.2) = ∑ i ∈ K, w i^2 := by
    symm
    refine Finset.sum_bij (fun i _ => (i,i)) ?_ ?_ ?_ ?_
    · intro i hi
      simp [D,hi]
    · intro a ha b hb hab
      exact congrArg Prod.fst hab
    · intro p hp
      simp [D] at hp
      exact ⟨p.1,hp.1.1,Prod.ext rfl hp.2⟩
    · intro i hi
      exact pow_two _
  have h : (∑ i ∈ K, w i)^2 = (∑ p ∈ L, w p.1*w p.2) +
      (∑ p ∈ L, w p.1*w p.2) + ∑ i ∈ K, w i^2 := by
    rw [pow_two,Finset.sum_mul_sum,← Finset.sum_product K K (fun p : ℕ × ℕ => w p.1 * w p.2),hu,Finset.sum_union hLRD,
      Finset.sum_union hLR,hr,hd]
  change 2 * (∑ p ∈ L, w p.1*w p.2) = _
  linarith

theorem pair_upper (K : Finset ℕ) (hK : 0 < K.card) (w : ℕ → ℝ) :
    2 * ∑ p ∈ ltPairs K, w p.1*w p.2 ≤
      (1 - (K.card : ℝ)⁻¹) * (∑ i ∈ K, w i)^2 := by
  have hpos : (0 : ℝ) < K.card := by exact_mod_cast hK
  have hC := Finset.sum_mul_sq_le_sq_mul_sq K w (fun _ => (1 : ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,Nat.cast_one] at hC
  rw [two_sum_pair]
  have hD : (∑ i ∈ K, w i)^2 / (K.card : ℝ) ≤ ∑ i ∈ K, w i^2 :=
    (div_le_iff₀ hpos).2 (by simpa [mul_comm] using hC)
  rw [sub_mul,one_mul,inv_mul_eq_div]
  linarith

end P837Pairs
namespace P837Link

noncomputable def poly (x t b : ℝ) : ℝ := 3*t*(1-b)*b^2 + x*b^3

noncomputable def theta (x t : ℝ) : ℝ := 4*t^3/(3*t-x)^2

theorem factor (x t b : ℝ) (hd : 3*t-x ≠ 0) :
    theta x t - poly x t b =
      (3*t-x)*(b-2*t/(3*t-x))^2*(b+t/(3*t-x)) := by
  unfold theta poly
  set d := 3*t-x with hdd
  have hdn : d ≠ 0 := hd
  have hx : x = 3*t-d := by linarith
  rw [hx]
  field_simp [hdn]
  ring

theorem max_eq {x t : ℝ} (ht : 0 < t) (hx : x ≤ t) :
    (∀ b ∈ Set.Icc (0 : ℝ) 1, poly x t b ≤ theta x t) ∧
    ∃ b ∈ Set.Icc (0 : ℝ) 1, poly x t b = theta x t := by
  have hd : 0 < 3*t-x := by linarith
  constructor
  · intro b hb
    apply sub_nonneg.mp
    rw [factor _ _ _ hd.ne']
    exact mul_nonneg (mul_nonneg hd.le (sq_nonneg _))
      (add_nonneg hb.1 (div_nonneg ht.le hd.le))
  · refine ⟨2*t/(3*t-x),⟨div_nonneg (by positivity) hd.le, (div_le_one hd).2 (by linarith)⟩,?_⟩
    have h := factor x t (2*t/(3*t-x)) hd.ne'
    simp only [sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,zero_mul] at h
    exact (sub_eq_zero.mp h).symm

theorem max_eq_of_ge {x t : ℝ} (ht : 0 ≤ t) (hx : t ≤ x) :
    (∀ b ∈ Set.Icc (0 : ℝ) 1, poly x t b ≤ x) ∧
    ∃ b ∈ Set.Icc (0 : ℝ) 1, poly x t b = x := by
  constructor
  · intro b hb
    apply sub_nonneg.mp
    calc
      x - poly x t b = (1-b)*(x*(1+b-2*b^2)+3*(x-t)*b^2) := by unfold poly; ring
      _ = (1-b)*(x*(1-b)*(1+2*b)+3*(x-t)*b^2) := by ring
      _ ≥ 0 := by
        have := hb.1
        have := sub_nonneg.mpr hb.2
        have := sub_nonneg.mpr hx
        have := ht.trans hx
        positivity
  · exact ⟨1,⟨by norm_num,le_rfl⟩,by simp [poly]⟩

theorem theta_sub (x t : ℝ) (hd : 3*t-x ≠ 0) :
    theta x t - x = (t-x)^2*(4*t-x)/(3*t-x)^2 := by
  unfold theta
  set d := 3*t-x with hdd
  have hdn : d ≠ 0 := hd
  have hx : x = 3*t-d := by linarith
  rw [hx]
  field_simp [hdn]
  ring

theorem theta_strict {x t : ℝ} (ht : 0 < t) (hx : x < t) :
    x < theta x t := by
  apply sub_pos.mp
  rw [theta_sub _ _ (by linarith)]
  have hd : 0 < 3*t-x := by linarith
  have h4 : 0 < 4*t-x := by linarith
  have h1 : 0 < t-x := sub_pos.mpr hx
  positivity

theorem exact_seeds :
    theta (4/9) (1/2) = 162/361 ∧ theta (4/9) (2/3) = 24/49 ∧
    theta (4/9) 1 = 324/529 := by norm_num [theta]

theorem extend_interval {C : Set ℝ} {a b e : ℝ} {f : ℝ → ℝ}
    (ha : a ≤ b) (hbe : b ≤ e)
    (hbase : Set.Icc a b ⊆ C)
    (hleft : ∀ x, (∀ ε > (0 : ℝ), ∃ y ∈ C, x - ε < y ∧ y ≤ x) → x ∈ C)
    (hcont : ContinuousOn f (Set.Icc a e))
    (hs : ∀ x ∈ Set.Icc a e, x ∈ C → f x ∈ C)
    (hup : ∀ x ∈ Set.Icc a e, f x ≤ e)
    (hgt : ∀ x ∈ Set.Ico a e, x < f x)
    (hf : f a ≤ b) : Set.Icc a e ⊆ C := by
  let D := {x | x ∈ Set.Icc b e ∧ Set.Icc a x ⊆ C}
  have hb : b ∈ D := ⟨⟨le_rfl,hbe⟩,hbase⟩
  have hne : D.Nonempty := ⟨b,hb⟩
  have hbd : BddAbove D := ⟨e,fun x hx => hx.1.2⟩
  let u := sSup D
  have hbu : b ≤ u := le_csSup hbd hb
  have hue : u ≤ e := csSup_le hne (fun x hx => hx.1.2)
  have hre : ∀ x, a ≤ x → x < u → x ∈ C := by
    intro x hx hxu
    obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup hne hxu
    exact hy.2 ⟨hx,hxy.le⟩
  have hu : u ∈ C := by
    apply hleft
    intro ε hε
    by_cases h : u ≤ a
    · have heu : u = a := le_antisymm h (ha.trans hbu)
      exact ⟨a,hbase ⟨le_rfl,ha⟩,by linarith, by linarith⟩
    · have hv : (max a (u-ε/2)) < u := max_lt (lt_of_not_ge h) (by linarith)
      refine ⟨_,hre _ (le_max_left _ _) hv,?_,hv.le⟩
      linarith [le_max_right a (u-ε/2)]
  have hi : Set.Icc a u ⊆ C := by
    intro x hx
    rcases hx.2.lt_or_eq with hl|he
    · exact hre x hx.1 hl
    · simpa [he] using hu
  by_cases h : e ≤ u
  · intro x hx
    exact hi ⟨hx.1,hx.2.trans h⟩
  have hfu : u < f u := hgt u ⟨ha.trans hbu,lt_of_not_ge h⟩
  have hfe : f u ≤ e := hup u ⟨ha.trans hbu,hue⟩
  have hfd : f u ∈ D := by
    refine ⟨⟨hbu.trans hfu.le,hfe⟩,?_⟩
    intro x hx
    by_cases hxU : x ≤ u
    · exact hi ⟨hx.1,hxU⟩
    have hIVT := intermediate_value_Icc (ha.trans hbu) (hcont.mono (Set.Icc_subset_Icc_right hue))
    obtain ⟨z,hz,rfl⟩ := hIVT ⟨hf.trans (hbu.trans (le_of_lt (lt_of_not_ge hxU))),hx.2⟩
    exact hs z ⟨hz.1,hz.2.trans hue⟩ (hi hz)
  exact False.elim ((not_lt_of_ge (le_csSup hbd hfd)) hfu)

theorem theta_le {x t : ℝ} (ht : 0 < t) (hx : x ≤ t) :
    theta x t ≤ t := by
  have hd : 0 < 3*t-x := by linarith
  have hp : 2*t ≤ 3*t-x := by linarith
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2*t) hp 2
  unfold theta
  apply (div_le_iff₀ (sq_pos_of_pos hd)).2
  nlinarith [mul_le_mul_of_nonneg_right hs ht.le]

theorem theta_continuousOn {a t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun x => theta x t) (Set.Icc a t) := by
  unfold theta
  apply continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
  intro x hx
  change (3*t-x)^2 ≠ 0
  exact pow_ne_zero 2 (by linarith [hx.2])

theorem extend_three_links {C : Set ℝ}
    (hbase : Set.Icc (4/9 : ℝ) (162/361) ⊆ C)
    (hleft : ∀ x, (∀ ε > (0 : ℝ), ∃ y ∈ C, x - ε < y ∧ y ≤ x) → x ∈ C)
    (hs : ∀ t ∈ ({(1/2 : ℝ), 2/3, 1} : Finset ℝ), ∀ x ∈ Set.Icc (4/9) t,
      x ∈ C → theta x t ∈ C) :
    Set.Icc (4/9 : ℝ) 1 ⊆ C := by
  classical
  have step (b t : ℝ) (hab : 4/9 ≤ b) (hbt : b ≤ t) (ht : 0 < t)
      (hts : t ∈ ({(1/2 : ℝ),2/3,1} : Finset ℝ))
      (hseed : theta (4/9) t ≤ b)
      (hi : Set.Icc (4/9 : ℝ) b ⊆ C) : Set.Icc (4/9 : ℝ) t ⊆ C :=
    extend_interval hab hbt hi hleft (theta_continuousOn ht) (hs t hts)
      (fun _ hx => theta_le ht hx.2) (fun _ hx => theta_strict ht hx.2) hseed
  have h1 := step (162/361) (1/2) (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by rw [exact_seeds.1]) hbase
  have h2 := step (1/2) (2/3) (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by rw [exact_seeds.2.1]; norm_num) h1
  exact step (2/3) 1 (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by rw [exact_seeds.2.2]; norm_num) h2

end P837Link
open scoped BigOperators
open Filter
namespace P837Star
open P837Pairs P837Glue P837Link P837Range

def leaves (m : ℕ) : Finset ℕ := Finset.Icc 1 m

def colors (m : ℕ) : Finset ℕ := insert 0 (leaves m)

def star (m : ℕ) : Finset (ℕ × ℕ × ℕ) := ({0} : Finset ℕ) ×ˢ ltPairs (leaves m)

theorem card_leaves (m : ℕ) : (leaves m).card = m := by simp [leaves, Nat.card_Icc]

theorem valid (m : ℕ) : Valid (colors m) (star m) := by
  intro p hp
  have hh := Finset.mem_product.mp hp
  have h0 : p.1 = 0 := Finset.mem_singleton.mp hh.1
  have hh₂ := Finset.mem_filter.mp hh.2
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hh₂.1
  have hlt := hh₂.2
  have hi₁ : 1 ≤ p.2.1 := (Finset.mem_Icc.mp hi).1
  exact ⟨by omega,hlt,by simp [colors,h0],by simp [colors,hi],by simp [colors,hj]⟩

theorem star_value (m : ℕ) (w : ℕ → ℝ) :
    cubic (star m) w = 6*w 0*(∑ p ∈ ltPairs (leaves m),w p.1*w p.2) := by
  unfold cubic star
  rw [Finset.sum_product]
  simp [Finset.mul_sum, mul_assoc]

noncomputable def level (m : ℕ) : ℝ := (4/9)*(1-(m:ℝ)⁻¹)

theorem star_bound (m : ℕ) (hm : 0 < m) {w : ℕ → ℝ} (hw : Weights (colors m) w) :
    cubic (star m) w ≤ level m := by
  let b := ∑ i ∈ leaves m, w i
  have ha0 : 0 ≤ w 0 := hw.1 0 (Finset.mem_insert_self _ _)
  have hb0 : 0 ≤ b := Finset.sum_nonneg (fun i hi => hw.1 i (Finset.mem_insert_of_mem hi))
  have hz : 0 ∉ leaves m := by simp [leaves]
  have hmass := hw.2
  rw [show colors m = insert 0 (leaves m) from rfl,Finset.sum_insert hz] at hmass
  change w 0 + b = 1 at hmass
  have ht : 0 ≤ (1-(m:ℝ)⁻¹ : ℝ) := by
    have hmr : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hmr)
  have hp := pair_upper (leaves m) (by rw [card_leaves]; exact hm) w
  rw [card_leaves] at hp
  change 2 * ∑ p ∈ ltPairs (leaves m), w p.1*w p.2 ≤ (1-(m:ℝ)⁻¹)*b^2 at hp
  have hk : 0 ≤ 3 * w 0 := by positivity
  have hb1 : b ≤ 1 := by linarith
  have hpoly : 3*(1-b)*b^2 ≤ 4/9 := by
    have hh : (3*b-2)^2*(3*b+1) ≥ 0 := by positivity
    nlinarith
  have hscale := mul_le_mul_of_nonneg_left hpoly ht
  rw [star_value]
  unfold level
  have hpair := mul_le_mul_of_nonneg_left hp hk
  have he : w 0 = 1-b := by linarith
  rw [he] at hpair ⊢
  nlinarith

theorem star_attains (m : ℕ) (hm : 0 < m) :
    ∃ w, Weights (colors m) w ∧ cubic (star m) w = level m := by
  let w : ℕ → ℝ := fun i => if i = 0 then 1/3 else (2/3)/(m:ℝ)
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hz : 0 ∉ leaves m := by simp [leaves]
  have hc (i : ℕ) (hi : i ∈ leaves m) : w i = (2/3)/(m:ℝ) := by
    have hne : i ≠ 0 := fun h => hz (h ▸ hi)
    simp [w,hne]
  have hb : (∑ i ∈ leaves m, w i) = 2/3 := by
    rw [Finset.sum_congr rfl hc,Finset.sum_const,card_leaves,nsmul_eq_mul]
    field_simp
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · intro i _
    dsimp [w]
    split <;> positivity
  · rw [show colors m = insert 0 (leaves m) from rfl,Finset.sum_insert hz,hb]
    norm_num [w]
  · have hs : (∑ i ∈ leaves m, w i^2) = (4/9)/(m:ℝ) := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [hc i hi]),Finset.sum_const,card_leaves,nsmul_eq_mul]
      field_simp
      ring
    have hp := two_sum_pair (leaves m) w
    rw [hb,hs] at hp
    rw [star_value]
    have hw0 : w 0 = 1/3 := by simp [w]
    rw [hw0]
    unfold level
    rw [show (6 : ℝ) * (1/3) = 2 by norm_num, hp]
    field_simp <;> ring

theorem star_mem_spectrum (m : ℕ) (hm : 0 < m) : level m ∈ Spectrum := by
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  refine ⟨mul_nonneg (by norm_num) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hmr)),?_⟩
  intro ε hε
  obtain ⟨w,hw,hval⟩ := star_attains m hm
  exact ⟨colors m,star m,w,valid m,hw,by linarith,fun _ hu => star_bound m hm hu⟩

theorem four_ninths_mem_spectrum : (4/9 : ℝ) ∈ Spectrum := by
  apply spectrum_closed_from_below
  intro ε hε
  have hz : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto level atTop (𝓝 (4/9 : ℝ)) := by
    unfold level
    simpa using (tendsto_const_nhds (x := (4/9 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hz)
  obtain ⟨m,hm,hv⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (ht.eventually_const_lt (show (4/9:ℝ)-ε < 4/9 by linarith))).exists
  refine ⟨level m,star_mem_spectrum m (by omega),hv,?_⟩
  unfold level
  have h1 : 0 ≤ (m:ℝ)⁻¹ := by positivity
  nlinarith

end P837Star
open scoped BigOperators
namespace P837Product
open P837Range P837Glue P837Pairs

def code (k i j : ℕ) := i*k+j+1

theorem code_tag {k i j : ℕ} (hj : j < k) : (code k i j-1) % k = j := by
  simp [code,Nat.add_mod,Nat.mod_eq_of_lt hj]

theorem code_row {k i j : ℕ} (hk : 0 < k) (hj : j < k) :
    (code k i j-1)/k = i := by
  rw [show code k i j-1 = j+k*i by simp [code,Nat.add_comm,Nat.mul_comm]]
  rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hj, zero_add]

theorem code_order {k i i' j j' : ℕ} (hi : i < i') (hj : j < k) :
    code k i j < code k i' j' := by
  have h := Nat.mul_le_mul_right k (show i+1 ≤ i' by omega)
  rw [Nat.add_mul,one_mul] at h
  unfold code
  omega

def grid (k : ℕ) (R : Finset ℕ) : Finset ℕ :=
  (R ×ˢ Finset.range k).image (fun p => code k p.1 p.2)

def gridTriples (k : ℕ) (T : Finset (ℕ × ℕ × ℕ)) :
    Finset (ℕ × ℕ × ℕ) :=
  (T ×ˢ (Finset.range k ×ˢ (Finset.range k ×ˢ Finset.range k))).image
    (fun p => (code k p.1.1 p.2.1,code k p.1.2.1 p.2.2.1,code k p.1.2.2 p.2.2.2))

def apexEdges (k : ℕ) (R : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (ltPairs (Finset.range k) ×ˢ (R ×ˢ R)).image
    (fun p => (0,min (code k p.2.1 p.1.1) (code k p.2.2 p.1.2),
                 max (code k p.2.1 p.1.1) (code k p.2.2 p.1.2)))

theorem no_zero_grid (k : ℕ) (R : Finset ℕ) : 0 ∉ grid k R := by
  intro h
  obtain ⟨⟨i,j⟩,_,hh⟩ := Finset.mem_image.mp h
  simp [code] at hh

theorem valid_grid {k : ℕ} {T : Finset (ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hT : Valid R T) : Valid (insert 0 (grid k R)) (gridTriples k T) := by
  intro p hp
  obtain ⟨⟨⟨i,j,l⟩,u,v,w⟩,hm,rfl⟩ := Finset.mem_image.mp hp
  simp only [Finset.mem_product, Finset.mem_range] at hm
  obtain ⟨hij,hjl,hi,hj,hl⟩ := hT _ hm.1
  refine ⟨code_order hij hm.2.1, code_order hjl hm.2.2.1,?_,?_,?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,u),by simp [hi,hm.2.1],rfl⟩)
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(j,v),by simp [hj,hm.2.2.1],rfl⟩)
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(l,w),by simp [hl,hm.2.2.2],rfl⟩)

theorem code_mem_grid {k : ℕ} {R : Finset ℕ} {i j : ℕ}
    (hi : i ∈ R) (hj : j < k) : code k i j ∈ grid k R :=
  Finset.mem_image.mpr ⟨(i,j),by simp [hi,hj],rfl⟩

theorem valid_apex {k : ℕ} {R : Finset ℕ} :
    Valid (insert 0 (grid k R)) (apexEdges k R) := by
  intro p hp
  obtain ⟨⟨⟨j,j'⟩,i,i'⟩,hm,rfl⟩ := Finset.mem_image.mp hp
  simp only [Finset.mem_product,ltPairs,Finset.mem_filter,Finset.mem_range] at hm
  obtain ⟨⟨⟨hj,hj'⟩,hjj⟩,hi,hi'⟩ := hm
  have he : code k i j ≠ code k i' j' := by
    intro heq
    have h := congrArg (fun x : ℕ => (x-1) % k) heq
    change (code k i j-1) % k = (code k i' j'-1) % k at h
    rw [code_tag hj,code_tag hj'] at h
    omega
  have h1 : code k i j ∈ grid k R := code_mem_grid hi hj
  have h2 : code k i' j' ∈ grid k R := code_mem_grid hi' hj'
  rcases lt_or_gt_of_ne he with h | h
  · simp only [min_eq_left h.le,max_eq_right h.le]
    exact ⟨by simp [code],h,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem h1,Finset.mem_insert_of_mem h2⟩
  · simp only [min_eq_right h.le,max_eq_left h.le]
    exact ⟨by simp [code],h,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem h2,Finset.mem_insert_of_mem h1⟩

theorem disjoint_edges (k : ℕ) (T : Finset (ℕ × ℕ × ℕ)) (R : Finset ℕ) :
    Disjoint (gridTriples k T) (apexEdges k R) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨⟨⟨i,j,l⟩,u,v,w⟩,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q,_,hq⟩ := Finset.mem_image.mp hq
  have h := congrArg Prod.fst hq
  simp [code] at h

def edges (k : ℕ) (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) :=
  gridTriples k T ∪ apexEdges k R

theorem valid_edges {k : ℕ} {T : Finset (ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hT : Valid R T) : Valid (insert 0 (grid k R)) (edges k R T) := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp|hp
  · exact valid_grid hT p hp
  · exact valid_apex p hp

theorem code_inj {k i j i' j' : ℕ} (hj : j < k) (hj' : j' < k)
    (h : code k i j = code k i' j') : i = i' ∧ j = j' := by
  have hk : 0 < k := Nat.zero_lt_of_lt hj
  refine ⟨?_,?_⟩
  · have h' := congrArg (fun x : ℕ => (x-1)/k) h
    change (code k i j-1)/k = (code k i' j'-1)/k at h'
    rwa [code_row hk hj,code_row hk hj'] at h'
  · have h' := congrArg (fun x : ℕ => (x-1) % k) h
    change (code k i j-1) % k = (code k i' j'-1) % k at h'
    rwa [code_tag hj,code_tag hj'] at h'

noncomputable def rowMass (k : ℕ) (w : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ Finset.range k, w (code k i j)

noncomputable def tagMass (k : ℕ) (R : Finset ℕ) (w : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ R, w (code k i j)

theorem grid_cubic (k : ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ→ℝ) :
    cubic (gridTriples k T) w = cubic T (rowMass k w) := by
  unfold cubic gridTriples
  rw [Finset.sum_image]
  · congr 1
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.sum_product]
    unfold rowMass
    calc
      _ = ∑ a ∈ Finset.range k, w (code k p.1 a) *
          ((∑ b ∈ Finset.range k,w (code k p.2.1 b)) *
            (∑ c ∈ Finset.range k,w (code k p.2.2 c))) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_mul (Finset.range k) (fun b => w (code k p.2.1 b))
          (∑ c ∈ Finset.range k, w (code k p.2.2 c))]
        rw [Finset.mul_sum (Finset.range k)
          (fun b => w (code k p.2.1 b) * ∑ c ∈ Finset.range k, w (code k p.2.2 c))
          (w (code k p.1 a))]
        apply Finset.sum_congr rfl
        intro b hb
        simp only [Finset.mul_sum]
      _ = _ := (Finset.sum_mul _ (fun a => w (code k p.1 a)) _).symm
  · intro p hp q hq h
    obtain ⟨⟨i,j,l⟩,a,b,c⟩ := p
    obtain ⟨⟨i',j',l'⟩,a',b',c'⟩ := q
    simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_range] at hp hq
    obtain ⟨hi,ha⟩ := code_inj hp.2.1 hq.2.1 (congrArg Prod.fst h)
    obtain ⟨hj,hb⟩ := code_inj hp.2.2.1 hq.2.2.1 (congrArg (fun p => p.2.1) h)
    obtain ⟨hl,hc⟩ := code_inj hp.2.2.2 hq.2.2.2 (congrArg (fun p => p.2.2) h)
    change i = i' at hi
    change j = j' at hj
    change l = l' at hl
    simp [hi,hj,hl,ha,hb,hc]

theorem sort_code_inj {k i i' j j' u u' v v' : ℕ}
    (hj : j < k) (hj' : j' < k) (hv : v < k) (hv' : v' < k)
    (hjj : j < j') (hvv : v < v')
    (h : (min (code k i j) (code k i' j'),max (code k i j) (code k i' j')) =
          (min (code k u v) (code k u' v'),max (code k u v) (code k u' v'))) :
    i=u ∧ i'=u' ∧ j=v ∧ j'=v' := by
  let a := code k i j
  let b := code k i' j'
  let c := code k u v
  let d := code k u' v'
  change (min a b,max a b) = (min c d,max c d) at h
  have hn : a = c ∧ b = d ∨ a = d ∧ b = c := by
    rcases le_total a b with hab|hab <;> rcases le_total c d with hcd|hcd
    · exact Or.inl (by simpa [min_eq_left hab,max_eq_right hab,min_eq_left hcd,max_eq_right hcd] using h)
    · exact Or.inr (by simpa [min_eq_left hab,max_eq_right hab,min_eq_right hcd,max_eq_left hcd] using h)
    · exact Or.inr ((by simpa [min_eq_right hab,max_eq_left hab,min_eq_left hcd,max_eq_right hcd] using h : b=c ∧ a=d).symm)
    · exact Or.inl ((by simpa [min_eq_right hab,max_eq_left hab,min_eq_right hcd,max_eq_left hcd] using h : b=d ∧ a=c).symm)
  rcases hn with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · obtain ⟨h₁a,h₁b⟩ := code_inj hj hv h₁
    obtain ⟨h₂a,h₂b⟩ := code_inj hj' hv' h₂
    exact ⟨h₁a,h₂a,h₁b,h₂b⟩
  · have h₁b := (code_inj hj hv' h₁).2
    have h₂b := (code_inj hj' hv h₂).2
    omega

theorem apex_cubic (k : ℕ) (R : Finset ℕ) (w : ℕ→ℝ) :
    cubic (apexEdges k R) w =
      6*w 0*(∑ p ∈ ltPairs (Finset.range k), tagMass k R w p.1 * tagMass k R w p.2) := by
  unfold cubic apexEdges
  rw [Finset.sum_image]
  · rw [mul_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p hp
    unfold tagMass
    rw [Finset.sum_mul_sum,← Finset.sum_product R R
      (fun q => w (code k q.1 p.1)*w (code k q.2 p.2)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rcases le_total (code k q.1 p.1) (code k q.2 p.2) with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,mul_comm (w (code k q.1 p.1)) (w (code k q.2 p.2))]
  · intro p hp q hq h
    obtain ⟨⟨j,j'⟩,i,i'⟩ := p
    obtain ⟨⟨v,v'⟩,u,u'⟩ := q
    simp only [Finset.mem_coe,Finset.mem_product,ltPairs,Finset.mem_filter,Finset.mem_range] at hp hq
    obtain ⟨hi,hi',hj,hj'⟩ := sort_code_inj hp.1.1.1 hp.1.1.2 hq.1.1.1 hq.1.1.2
      hp.1.2 hq.1.2 (congrArg Prod.snd h)
    change i = u at hi
    change i' = u' at hi'
    simp [hi,hi',hj,hj']

theorem edge_cubic (k : ℕ) (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ→ℝ) :
    cubic (edges k R T) w = cubic T (rowMass k w) +
      6*w 0*(∑ p ∈ ltPairs (Finset.range k),tagMass k R w p.1 * tagMass k R w p.2) := by
  rw [← grid_cubic, ← apex_cubic]
  unfold cubic edges
  rw [Finset.sum_union (disjoint_edges k T R),mul_add]

open P837Link

theorem mass_grid_row {k : ℕ} (R : Finset ℕ) (w : ℕ→ℝ) :
    (∑ i ∈ grid k R,w i) = ∑ i ∈ R,rowMass k w i := by
  unfold grid rowMass
  rw [Finset.sum_image,Finset.sum_product]
  intro p hp q hq h
  simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_range] at hp hq
  obtain ⟨h1,h2⟩ := code_inj hp.2 hq.2 h
  exact Prod.ext h1 h2

theorem col_eq_row (k : ℕ) (R : Finset ℕ) (w : ℕ→ℝ) :
    (∑ j ∈ Finset.range k,tagMass k R w j) = (∑ i ∈ R,rowMass k w i) := by
  unfold tagMass rowMass
  rw [Finset.sum_comm]

theorem cubic_scale (T : Finset (ℕ × ℕ × ℕ)) (b : ℝ) (w : ℕ→ℝ) :
    cubic T (fun i => b*w i) = b^3 * cubic T w := by
  unfold cubic
  rw [← mul_assoc, mul_comm (b^3) 6,mul_assoc]
  apply congrArg ((6 : ℝ) * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem cubic_congr (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T)
    {w u : ℕ→ℝ} (h : ∀ i ∈ R,w i = u i) : cubic T w = cubic T u := by
  unfold cubic
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨_,_,h1,h2,h3⟩ := hT _ hp
  rw [h _ h1,h _ h2,h _ h3]

theorem cubic_le_mass (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T)
    {w : ℕ→ℝ} (hw : ∀ i ∈ R,0 ≤ w i) {x : ℝ}
    (hx : ∀ u,Weights R u → cubic T u ≤ x) :
    cubic T w ≤ x*(∑ i ∈ R,w i)^3 := by
  let b := ∑ i ∈ R,w i
  have hb : 0 ≤ b := Finset.sum_nonneg hw
  change cubic T w ≤ x*b^3
  rcases hb.eq_or_lt with hb0|hb0
  · have hi (i : ℕ) (hi : i ∈ R) : w i = 0 := by
      apply le_antisymm _ (hw i hi)
      have hn : w i ≤ b := Finset.single_le_sum (f:=w) hw hi
      linarith
    rw [cubic_congr R T hT (u:=fun _ => 0) hi]
    simp [cubic,← hb0]
  · let u : ℕ → ℝ := fun i => w i / b
    have hu : Weights R u := by
      refine ⟨fun i hi => div_nonneg (hw i hi) hb,?_⟩
      dsimp [u]
      rw [← Finset.sum_div]
      exact div_self hb0.ne'
    have he : w = fun i => b*u i := by funext i; simp [u,mul_div_cancel₀,hb0.ne']
    calc
      cubic T w = b^3 * cubic T u := by rw [← cubic_scale,← he]
      _ ≤ x*b^3 := by rw [mul_comm x]; exact mul_le_mul_of_nonneg_left (hx u hu) (by positivity)

theorem linked_upper {k : ℕ} (hk : 0 < k) {T : Finset (ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hT : Valid R T) {x : ℝ} (hbound : ∀ u,Weights R u → cubic T u ≤ x)
    {w : ℕ→ℝ} (hw : Weights (insert 0 (grid k R)) w) :
    cubic (edges k R T) w ≤ poly x (1-(k:ℝ)⁻¹) (∑ i ∈ R,rowMass k w i) := by
  let b := ∑ i ∈ R,rowMass k w i
  have hw0 := hw.1 0 (Finset.mem_insert_self _ _)
  have hm := hw.2
  rw [Finset.sum_insert (no_zero_grid k R),mass_grid_row] at hm
  change w 0 + b = 1 at hm
  have hrows (i : ℕ) (hi : i ∈ R) : 0 ≤ rowMass k w i := by
    exact Finset.sum_nonneg (fun j hj => hw.1 _ (Finset.mem_insert_of_mem (code_mem_grid hi (Finset.mem_range.mp hj))))
  have hrow := cubic_le_mass R T hT hrows hbound
  have hpair := pair_upper (Finset.range k) (by simpa using hk) (tagMass k R w)
  rw [Finset.card_range,col_eq_row] at hpair
  change 2 * (∑ p ∈ ltPairs (Finset.range k), tagMass k R w p.1*tagMass k R w p.2) ≤
    (1-(k:ℝ)⁻¹)*b^2 at hpair
  have hscaled := mul_le_mul_of_nonneg_left hpair (show 0 ≤ 3*w 0 by positivity)
  rw [edge_cubic]
  unfold poly
  have hxw : w 0 = 1-b := by linarith
  rw [hxw] at hscaled ⊢
  change cubic T (rowMass k w) ≤ x*b^3 at hrow
  linarith

noncomputable def testWeight (k : ℕ) (w : ℕ→ℝ) (b : ℝ) (i : ℕ) :=
  if i = 0 then 1-b else b*w ((i-1)/k)/(k:ℝ)

theorem test_on_code {k i j : ℕ} (hk : 0 < k) (hj : j < k) (w : ℕ→ℝ) (b : ℝ) :
    testWeight k w b (code k i j) = b*w i/(k:ℝ) := by
  unfold testWeight
  rw [if_neg (by simp [code]),code_row hk hj]

theorem row_test {k : ℕ} (hk : 0 < k) (w : ℕ→ℝ) (b : ℝ) (i : ℕ) :
    rowMass k (testWeight k w b) i = b*w i := by
  unfold rowMass
  rw [Finset.sum_congr rfl (fun j hj => test_on_code hk (Finset.mem_range.mp hj) w b),
    Finset.sum_const, Finset.card_range,nsmul_eq_mul]
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  field_simp

theorem tag_test {k : ℕ} (hk : 0 < k) {R : Finset ℕ} {w : ℕ→ℝ}
    (hw : Weights R w) (b : ℝ) {j : ℕ} (hj : j < k) :
    tagMass k R (testWeight k w b) j = b/(k:ℝ) := by
  unfold tagMass
  rw [Finset.sum_congr rfl (fun i _ => test_on_code hk hj w b),← Finset.sum_div,
    ← Finset.mul_sum,hw.2,mul_one]

theorem test_feasible {k : ℕ} (hk : 0 < k) {R : Finset ℕ} {w : ℕ→ℝ}
    (hw : Weights R w) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) :
    Weights (insert 0 (grid k R)) (testWeight k w b) := by
  constructor
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · simpa [testWeight] using sub_nonneg.mpr hb.2
    · obtain ⟨⟨x,j⟩,hm,rfl⟩ := Finset.mem_image.mp hi
      simp only [Finset.mem_product,Finset.mem_range] at hm
      rw [test_on_code hk hm.2]
      exact div_nonneg (mul_nonneg hb.1 (hw.1 _ hm.1)) (Nat.cast_nonneg _)
  · rw [Finset.sum_insert (no_zero_grid k R),mass_grid_row]
    simp_rw [row_test hk]
    rw [← Finset.mul_sum,hw.2,mul_one]
    simp [testWeight]

theorem test_objective {k : ℕ} (hk : 0 < k) {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {w : ℕ→ℝ} (hw : Weights R w) (b : ℝ) :
    cubic (edges k R T) (testWeight k w b) =
      poly (cubic T w) (1-(k:ℝ)⁻¹) b := by
  let t := tagMass k R (testWeight k w b)
  have ht (j : ℕ) (hj : j ∈ Finset.range k) : t j = b/(k:ℝ) :=
    tag_test hk hw b (Finset.mem_range.mp hj)
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have ht1 : ∑ j ∈ Finset.range k, t j = b := by
    rw [Finset.sum_congr rfl ht,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  have ht2 : ∑ j ∈ Finset.range k,t j^2 = b^2/(k:ℝ) := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [ht j hj]),Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  have hp := two_sum_pair (Finset.range k) t
  rw [ht1,ht2] at hp
  have hs : 2 * ∑ p ∈ ltPairs (Finset.range k),t p.1*t p.2 =
      (1-(k:ℝ)⁻¹)*b^2 := by
    rw [hp,sub_mul,one_mul,inv_mul_eq_div]
  rw [edge_cubic]
  rw [show rowMass k (testWeight k w b) = (fun i => b*w i) by funext i; exact row_test hk w b i,
    cubic_scale]
  unfold poly
  rw [show testWeight k w b 0 = 1-b by simp [testWeight]]
  change b^3 * cubic T w + 6*(1-b)*(∑ p ∈ ltPairs (Finset.range k),t p.1*t p.2) = _
  linear_combination 3*(1-b)*hs

theorem spectrum_link_finite {x : ℝ} (hx : x ∈ Spectrum) {k : ℕ} (hk : 2 ≤ k)
    (hxt : x ≤ 1-(k:ℝ)⁻¹) : theta x (1-(k:ℝ)⁻¹) ∈ Spectrum := by
  let t := 1-(k:ℝ)⁻¹
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ht : 0 < t := by
    dsimp [t]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  obtain ⟨hu,b,hb,hbm⟩ := max_eq ht hxt
  have hθ : 0 ≤ theta x t := by
    unfold theta
    positivity
  refine ⟨hθ,?_⟩
  intro ε hε
  obtain ⟨R,T,w,hT,hw,hval,hup⟩ := hx.2 ε hε
  refine ⟨insert 0 (grid k R),edges k R T,testWeight k w b,valid_edges hT,
    test_feasible (by omega) hw hb,?_,?_⟩
  · rw [test_objective (by omega) hw,← hbm]
    unfold poly
    have hb3 : b^3 ≤ 1 := by nlinarith [pow_le_pow_left₀ hb.1 hb.2 3]
    have hg : 0 < ε + (cubic T w-x)*b^3 := by
      have hmul : cubic T w-x ≤ (cubic T w-x)*b^3 := by
        simpa using mul_le_mul_of_nonpos_left hb3 (sub_nonpos.mpr (hup _ hw))
      linarith
    linarith
  · intro u hu'
    refine (linked_upper (by omega) hT hup hu').trans (hu _ ?_)
    have hm := hu'.2
    rw [Finset.sum_insert (no_zero_grid k R),mass_grid_row] at hm
    have h0 : 0 ≤ u 0 := hu'.1 0 (Finset.mem_insert_self _ _)
    refine ⟨Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj => ?_)),by linarith⟩
    exact hu'.1 _ (Finset.mem_insert_of_mem (code_mem_grid hi (Finset.mem_range.mp hj)))

theorem theta_increasing_second {x s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (hx : x ≤ s) :
    theta x s ≤ theta x t := by
  obtain ⟨_,b,hb,he⟩ := max_eq hs hx
  rw [← he]
  refine le_trans ?_ ((max_eq (hs.trans_le hst) (hx.trans hst)).1 b hb)
  unfold poly
  have h := mul_le_mul_of_nonneg_right hst (show 0 ≤ 3*(1-b)*b^2 by
    have hb' := sub_nonneg.mpr hb.2
    positivity)
  linarith

theorem spectrum_link_one {x : ℝ} (hx : x ∈ Spectrum) (hx1 : x ≤ 1) :
    theta x 1 ∈ Spectrum := by
  rcases hx1.lt_or_eq with hx1|rfl
  · let t : ℕ → ℝ := fun n => 1-((n+2:ℕ):ℝ)⁻¹
    have hN : Tendsto (fun n : ℕ => n+2) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun b => ⟨b,fun n hn => by omega⟩)
    have hi : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht : Tendsto t atTop (𝓝 1) := by
      unfold t
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hi.comp hN)
    have hθ : Tendsto (fun n => theta x (t n)) atTop (𝓝 (theta x 1)) := by
      unfold theta
      exact ((tendsto_const_nhds (x := (4:ℝ))).mul (ht.pow 3)).div
        (((tendsto_const_nhds (x := (3 : ℝ))).mul ht).sub tendsto_const_nhds |>.pow 2)
        (by
          have hh : (3:ℝ)*1-x ≠ 0 := by linarith
          exact pow_ne_zero 2 hh)
    apply spectrum_closed_from_below
    intro ε hε
    obtain ⟨n,hlt,hn⟩ := ((ht.eventually_const_lt hx1).and
      (hθ.eventually_const_lt (show theta x 1 - ε < theta x 1 by linarith))).exists
    have htn : t n ≤ 1 := by unfold t; exact sub_le_self _ (by positivity)
    have ht0 : 0 < t n := by
      unfold t
      apply sub_pos.mpr
      apply inv_lt_one_of_one_lt₀
      exact_mod_cast (show 1 < n+2 by omega)
    exact ⟨theta x (t n),spectrum_link_finite hx (show 2 ≤ n+2 by omega) hlt.le,
      hn,theta_increasing_second ht0 htn hlt.le⟩
  · norm_num [theta]
    exact hx

theorem full_spectrum_from_book_interval
    (hbase : Set.Icc (4/9 : ℝ) (162/361) ⊆ Spectrum) :
    Set.Icc (4/9 : ℝ) 1 ⊆ Spectrum := by
  apply extend_three_links hbase spectrum_closed_from_below
  intro t ht x hxt hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · have h : (1:ℝ)-(2:ℝ)⁻¹ = 1/2 := by norm_num
    rw [← h]
    apply spectrum_link_finite hx (k:=2) (by decide)
    norm_num at hxt ⊢
    exact hxt.2
  · have h : (1:ℝ)-(3:ℝ)⁻¹ = 2/3 := by norm_num
    rw [← h]
    apply spectrum_link_finite hx (k:=3) (by decide)
    norm_num at hxt ⊢
    exact hxt.2
  · exact spectrum_link_one hx hxt.2

end P837Product

namespace P837Range
theorem complete_frozen_from_spectrum (hR : Set.Icc (4/9 : ℝ) 1 ⊆ Spectrum) :
    (letI := Classical.propDecidable;
    let density {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℝ :=
      (H.card : ℝ) / (n.choose r : ℝ);
    let jump (r : ℕ) (α β : ℝ) (strict : Bool) : Prop :=
      ∀ v : ℕ → ℕ, Filter.Tendsto v Filter.atTop Filter.atTop →
        ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
          (∀ n, ∀ e ∈ G n, e.card = r) →
          (if strict then α < Filter.atTop.liminf (fun n ↦ density r (G n))
            else α ≤ Filter.atTop.liminf (fun n ↦ density r (G n))) →
          ∃ S : (n : ℕ) → Finset (Fin (v n)),
            Filter.Tendsto (fun n ↦ (S n).card) Filter.atTop Filter.atTop ∧
            β < Filter.atTop.liminf
              (fun n ↦ (((G n).filter (fun e ↦ e ⊆ S n)).card : ℝ) /
                ((S n).card.choose r : ℝ));
    (∀ (n r : ℕ) (H : Finset (Finset (Fin n))), (∀ e ∈ H, e.card = r) → 0 ≤ density r H ∧ density r H ≤ 1) →
    (∀ (r : ℕ) (α β : ℝ), jump r α β false → jump r α β true) →
    ∀ α : ℝ, α ∈ Set.Ico (0 : ℝ) 1 →
      (∃ β : ℝ, α < β ∧ jump 3 α β true ∧ ∀ γ : ℝ, β ≤ γ → ¬ jump 3 α γ false) →
      α < 4/9) := by
  dsimp only
  intro _ _ α hα ⟨β,hαβ,hjump,_⟩
  by_contra! hc
  let x := (α + min β 1) / 2
  have hh : α < min β 1 := lt_min hαβ hα.2
  have hax : α < x := by dsimp [x]; linarith
  have hxm : x < min β 1 := by dsimp [x]; linarith
  have hx : x ∈ Spectrum := hR ⟨hc.trans hax.le,hxm.le.trans (min_le_right _ _)⟩
  apply no_jump_of_spectrum hax hx (hxm.trans_le (min_le_left _ _))
  intro v hv G hG ht
  obtain ⟨S,hS,hlim⟩ := hjump v hv G hG (by split <;> first | exact ht | contradiction)
  refine ⟨S,hS,?_⟩
  have heq (n : ℕ) : @Finset.filter (Finset (Fin (v n))) (fun e => e ⊆ S n)
      (Classical.decPred _) (G n) = (G n).filter (fun e => e ⊆ S n) :=
    Finset.filter_congr_decidable _ _ _
  change β < liminf (fun n => (((G n).filter (fun e => e ⊆ S n)).card : ℝ) /
    ((S n).card.choose 3 : ℝ)) atTop
  have hef :
      (fun n : ℕ => ((@Finset.filter (Finset (Fin (v n))) (fun e => e ⊆ S n)
        (Classical.decPred _) (G n)).card : ℝ) / ((S n).card.choose 3 : ℝ)) =
      (fun n : ℕ => (((G n).filter (fun e => e ⊆ S n)).card : ℝ) /
        ((S n).card.choose 3 : ℝ)) := by
    funext n
    rw [heq n]
  exact (congrArg (fun f : ℕ → ℝ => β < liminf f atTop) hef) ▸ hlim

end P837Range
open scoped BigOperators
namespace P837Substitution
open P837Range P837Glue P837Product

def liftWord (k i : ℕ) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (P837Product.code k i p.1,P837Product.code k i p.2.1,P837Product.code k i p.2.2)

def inner (k : ℕ) (R : Finset ℕ) (B : ℕ → Finset (ℕ × ℕ × ℕ)) :=
  R.biUnion (fun i => (B i).image (liftWord k i))

def substitution (k : ℕ) (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (B : ℕ → Finset (ℕ × ℕ × ℕ)) := gridTriples k T ∪ inner k R B

theorem lift_inj (k i : ℕ) : Function.Injective (liftWord k i) := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun q => q.2.1) h
  have h3 := congrArg (fun q => q.2.2) h
  simp only [liftWord,P837Product.code] at h1 h2 h3
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem mem_inner {k : ℕ} {R : Finset ℕ} {B : ℕ → Finset (ℕ × ℕ × ℕ)}
    {p : ℕ × ℕ × ℕ} (hp : p ∈ inner k R B) :
    ∃ i ∈ R, ∃ q ∈ B i, liftWord k i q = p := by
  obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi'
  exact ⟨i,hi,q,hq,rfl⟩

theorem inner_disjoint {k : ℕ} {R : Finset ℕ} {B : ℕ → Finset (ℕ × ℕ × ℕ)}
    (hk : 0 < k) (hB : ∀ i ∈ R, Valid (Finset.range k) (B i)) :
    (R : Set ℕ).PairwiseDisjoint (fun i => (B i).image (liftWord k i)) := by
  intro i hi j hj hij
  change Disjoint ((B i).image (liftWord k i)) ((B j).image (liftWord k j))
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hq
  have h := congrArg Prod.fst he
  change P837Product.code k j v.1 = P837Product.code k i u.1 at h
  have h' := (code_inj (Finset.mem_range.mp (hB j hj v hv).2.2.1)
    (Finset.mem_range.mp (hB i hi u hu).2.2.1) h).1
  exact hij h'.symm

theorem outer_inner_disjoint {k : ℕ} {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {B : ℕ → Finset (ℕ × ℕ × ℕ)} (hT : Valid R T)
    (hB : ∀ i ∈ R, Valid (Finset.range k) (B i)) :
    Disjoint (gridTriples k T) (inner k R B) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨⟨t,a,b,c⟩,ht,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨i,hi,u,hu,he⟩ := mem_inner hq
  simp only [Finset.mem_product,Finset.mem_range] at ht
  have h1 := congrArg Prod.fst he
  have h2 := congrArg (fun q => q.2.1) he
  change P837Product.code k i u.1 = P837Product.code k t.1 a at h1
  change P837Product.code k i u.2.1 = P837Product.code k t.2.1 b at h2
  have hi1 := (code_inj (Finset.mem_range.mp (hB i hi u hu).2.2.1) ht.2.1 h1).1
  have hi2 := (code_inj (Finset.mem_range.mp (hB i hi u hu).2.2.2.1) ht.2.2.1 h2).1
  exact (ne_of_lt (hT t ht.1).1) (hi1.symm.trans hi2)

theorem substitution_valid {k : ℕ} {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {B : ℕ → Finset (ℕ × ℕ × ℕ)} (hT : Valid R T)
    (hB : ∀ i ∈ R, Valid (Finset.range k) (B i)) : Valid (grid k R) (substitution k R T B) := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp|hp
  · obtain ⟨⟨t,a,b,c⟩,ht,rfl⟩ := Finset.mem_image.mp hp
    simp only [Finset.mem_product,Finset.mem_range] at ht
    obtain ⟨h1,h2,h3,h4,h5⟩ := hT t ht.1
    exact ⟨code_order h1 ht.2.1,code_order h2 ht.2.2.1,code_mem_grid h3 ht.2.1,
      code_mem_grid h4 ht.2.2.1,code_mem_grid h5 ht.2.2.2⟩
  · obtain ⟨i,hi,u,hu,rfl⟩ := mem_inner hp
    obtain ⟨h1,h2,h3,h4,h5⟩ := hB i hi u hu
    refine ⟨?_,?_,code_mem_grid hi (Finset.mem_range.mp h3),code_mem_grid hi (Finset.mem_range.mp h4),
      code_mem_grid hi (Finset.mem_range.mp h5)⟩
    · simp only [liftWord,P837Product.code]; omega
    · simp only [liftWord,P837Product.code]; omega

theorem substitution_cubic {k : ℕ} (hk : 0 < k)
    {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)} {B : ℕ → Finset (ℕ × ℕ × ℕ)}
    (hT : Valid R T) (hB : ∀ i ∈ R, Valid (Finset.range k) (B i)) (w : ℕ → ℝ) :
    cubic (substitution k R T B) w = cubic T (rowMass k w) +
      ∑ i ∈ R,cubic (B i) (fun j => w (P837Product.code k i j)) := by
  unfold substitution
  have he (i : ℕ) :
      cubic ((B i).image (liftWord k i)) w = cubic (B i) (fun j => w (P837Product.code k i j)) := by
    unfold cubic
    rw [Finset.sum_image (lift_inj k i).injOn]
    rfl
  have hi : cubic (inner k R B) w = ∑ i ∈ R,cubic (B i) (fun j => w (P837Product.code k i j)) := by
    unfold inner
    simp_rw [← he]
    unfold cubic
    rw [Finset.sum_biUnion (inner_disjoint hk hB),Finset.mul_sum]
  rw [← grid_cubic,← hi]
  unfold cubic
  rw [Finset.sum_union (outer_inner_disjoint hT hB),mul_add]

end P837Substitution
open scoped BigOperators
namespace P837Substitution
open P837Range P837Glue P837Product

noncomputable def functional (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (coeff z : ℕ → ℝ) : ℝ :=
  cubic T z + ∑ i ∈ R, coeff i * (z i)^3

theorem substitution_bound {k : ℕ} (hk : 0 < k)
    {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {B : ℕ → Finset (ℕ × ℕ × ℕ)} {coeff w : ℕ → ℝ}
    (hT : Valid R T) (hB : ∀ i ∈ R, Valid (Finset.range k) (B i))
    (hw : Weights (grid k R) w)
    (hb : ∀ i ∈ R, ∀ p, Weights (Finset.range k) p → cubic (B i) p ≤ coeff i) :
    Weights R (rowMass k w) ∧
    cubic (substitution k R T B) w ≤ functional R T coeff (rowMass k w) := by
  have hnon (i : ℕ) (hi : i ∈ R) (j : ℕ) (hj : j ∈ Finset.range k) :
      0 ≤ w (P837Product.code k i j) := hw.1 _ (code_mem_grid hi (Finset.mem_range.mp hj))
  refine ⟨⟨fun i hi => Finset.sum_nonneg (hnon i hi),?_⟩,?_⟩
  · rw [← mass_grid_row,hw.2]
  · rw [substitution_cubic hk hT hB]
    unfold functional
    apply add_le_add_right
    exact Finset.sum_le_sum (fun i hi => cubic_le_mass _ _ (hB i hi) (hnon i hi) (hb i hi))

noncomputable def productWeight (k : ℕ) (z : ℕ → ℝ) (p : ℕ → ℕ → ℝ) (x : ℕ) : ℝ :=
  z ((x-1)/k) * p ((x-1)/k) ((x-1) % k)

theorem product_on_code {k : ℕ} (hk : 0 < k) (z : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (i j : ℕ) (hj : j < k) :
    productWeight k z p (P837Product.code k i j) = z i * p i j := by
  unfold productWeight
  rw [code_row hk hj,code_tag hj]

theorem product_rows {k : ℕ} (hk : 0 < k)
    {R : Finset ℕ} {z : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    (hp : ∀ i ∈ R, Weights (Finset.range k) (p i))
    (i : ℕ) (hi : i ∈ R) :
    rowMass k (productWeight k z p) i = z i := by
  unfold rowMass
  rw [Finset.sum_congr rfl (fun j hj => product_on_code hk z p i j (Finset.mem_range.mp hj)),
    ← Finset.mul_sum,(hp i hi).2,mul_one]

theorem product_weight {k : ℕ} (hk : 0 < k) {R : Finset ℕ}
    {z : ℕ → ℝ} {p : ℕ → ℕ → ℝ} (hz : Weights R z)
    (hp : ∀ i ∈ R, Weights (Finset.range k) (p i)) :
    Weights (grid k R) (productWeight k z p) := by
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨⟨i,j⟩,hm,rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_product] at hm
    rw [product_on_code hk z p i j (Finset.mem_range.mp hm.2)]
    exact mul_nonneg (hz.1 i hm.1) ((hp i hm.1).1 j hm.2)
  · rw [mass_grid_row,Finset.sum_congr rfl (product_rows hk hp),hz.2]

theorem substitution_product {k : ℕ} (hk : 0 < k)
    {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {B : ℕ → Finset (ℕ × ℕ × ℕ)} {z : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    (hT : Valid R T) (hB : ∀ i ∈ R, Valid (Finset.range k) (B i))
    (hp : ∀ i ∈ R, Weights (Finset.range k) (p i)) :
    cubic (substitution k R T B) (productWeight k z p) =
      functional R T (fun i => cubic (B i) (p i)) z := by
  rw [substitution_cubic hk hT hB]
  unfold functional
  congr 1
  · exact cubic_congr R T hT (product_rows hk hp)
  · apply Finset.sum_congr rfl
    intro i hi
    rw [mul_comm, ← cubic_scale]
    exact cubic_congr _ _ (hB i hi)
      (fun j hj => product_on_code hk z p i j (Finset.mem_range.mp hj))

end P837Substitution
open scoped BigOperators
namespace P837Substitution
open P837Range P837Glue P837Product

noncomputable def zeroPad (R : Finset ℕ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ∈ R then w i else 0

theorem sum_pad {R K : Finset ℕ} (h : R ⊆ K) (w : ℕ → ℝ) :
    (∑ i ∈ K, zeroPad R w i) = ∑ i ∈ R,w i := by
  calc
    _ = ∑ i ∈ R,zeroPad R w i := (Finset.sum_subset h (fun i _ hi => by simp [zeroPad,hi])).symm
    _ = _ := Finset.sum_congr rfl (fun i hi => by simp [zeroPad,hi])

theorem padded_weights {R K : Finset ℕ} (h : R ⊆ K) {w : ℕ → ℝ}
    (hw : Weights R w) : Weights K (zeroPad R w) := by
  refine ⟨?_,(sum_pad h w).trans hw.2⟩
  intro i hi
  by_cases hr : i ∈ R
  · simpa [zeroPad,hr] using hw.1 i hr
  · simp [zeroPad,hr]

theorem valid_mono {R K : Finset ℕ} (h : R ⊆ K) {T : Finset (ℕ × ℕ × ℕ)}
    (hT : Valid R T) : Valid K T := by
  intro p hp
  obtain ⟨h1,h2,h3,h4,h5⟩ := hT p hp
  exact ⟨h1,h2,h h3,h h4,h h5⟩

theorem range_bound_of_subset {R K : Finset ℕ} (h : R ⊆ K) {T : Finset (ℕ × ℕ × ℕ)}
    (hT : Valid R T) {q : ℝ} (hq : 0 ≤ q)
    (hb : ∀ u, Weights R u → cubic T u ≤ q) :
    ∀ u, Weights K u → cubic T u ≤ q := by
  intro u hu
  have h₁ := cubic_le_mass R T hT (fun i hi => hu.1 i (h hi)) hb
  have hnon : 0 ≤ ∑ i ∈ R,u i := Finset.sum_nonneg (fun i hi => hu.1 i (h hi))
  have hle : ∑ i ∈ R,u i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg h (fun i hi _ => hu.1 i hi)).trans_eq hu.2
  have hpow : (∑ i ∈ R,u i)^3 ≤ 1 := by
    simpa using pow_le_pow_left₀ hnon hle 3
  exact h₁.trans (by simpa using mul_le_mul_of_nonneg_left hpow hq)

theorem functional_loss {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)} {q q' z : ℕ → ℝ}
    (hz : Weights R z) {δ : ℝ} (hδ : 0 ≤ δ)
    (hqq : ∀ i ∈ R,q i - δ ≤ q' i) :
    functional R T q z - δ ≤ functional R T q' z := by
  have h1 (i : ℕ) (hi : i ∈ R) : z i ≤ 1 :=
    (Finset.single_le_sum (f:=z) hz.1 hi).trans_eq hz.2
  have h3 (i : ℕ) (hi : i ∈ R) : (z i)^3 ≤ z i := by
    have hsq := pow_le_pow_left₀ (hz.1 i hi) (h1 i hi) 2
    have hprod := mul_le_mul_of_nonneg_left hsq (hz.1 i hi)
    rw [one_pow,mul_one] at hprod
    simpa only [pow_succ',pow_one] using hprod
  have hsum : ∑ i ∈ R,(z i)^3 ≤ 1 := (Finset.sum_le_sum h3).trans_eq hz.2
  have hbig : ∑ i ∈ R,(q i - δ)*(z i)^3 ≤ ∑ i ∈ R,q' i * (z i)^3 :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hqq i hi) (pow_nonneg (hz.1 i hi) 3))
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hbig
  have hprod := mul_le_mul_of_nonneg_left hsum hδ
  unfold functional
  linarith

theorem spectrum_substitution (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (coeff : ℕ → ℝ) {y : ℝ} (hT : Valid R T)
    (hcoeff : ∀ i ∈ R, coeff i ∈ Spectrum)
    (hup : ∀ z, Weights R z → functional R T coeff z ≤ y)
    (hlow : ∀ ε > (0 : ℝ), ∃ z, Weights R z ∧ y - ε < functional R T coeff z) :
    y ∈ Spectrum := by
  classical
  obtain ⟨z₀,hz₀,_⟩ := hlow 1 zero_lt_one
  have hc0 : 0 ≤ cubic T z₀ := by
    unfold cubic
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro p hp
    obtain ⟨_,_,h1,h2,h3⟩ := hT p hp
    exact mul_nonneg (hz₀.1 _ h1) (mul_nonneg (hz₀.1 _ h2) (hz₀.1 _ h3))
  refine ⟨le_trans (add_nonneg hc0 (Finset.sum_nonneg fun i hi =>
    mul_nonneg (hcoeff i hi).1 (pow_nonneg (hz₀.1 i hi) 3))) (hup z₀ hz₀),?_⟩
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨z,hz,hzval⟩ := hlow δ hδ
  have hd (i : R) : ∃ (S : Finset ℕ) (B : Finset (ℕ × ℕ × ℕ)) (p : ℕ → ℝ),
      Valid S B ∧ Weights S p ∧ coeff i - δ < cubic B p ∧
      ∀ u, Weights S u → cubic B u ≤ coeff i :=
    (hcoeff i i.2).2 δ hδ
  choose S B p hV hW hv hU using hd
  let S' (i : ℕ) : Finset ℕ := if h : i ∈ R then S ⟨i,h⟩ else ∅
  let B' (i : ℕ) : Finset (ℕ × ℕ × ℕ) := if h : i ∈ R then B ⟨i,h⟩ else ∅
  let p' (i j : ℕ) : ℝ := if h : i ∈ R then p ⟨i,h⟩ j else 0
  have hV' (i : ℕ) (hi : i ∈ R) : Valid (S' i) (B' i) := by
    simpa [S',B',hi] using hV ⟨i,hi⟩
  have hW' (i : ℕ) (hi : i ∈ R) : Weights (S' i) (p' i) := by
    simpa [S',p',hi] using hW ⟨i,hi⟩
  have hv' (i : ℕ) (hi : i ∈ R) : coeff i - δ < cubic (B' i) (p' i) := by
    simpa [B',p',hi] using hv ⟨i,hi⟩
  have hU' (i : ℕ) (hi : i ∈ R) : ∀ u, Weights (S' i) u → cubic (B' i) u ≤ coeff i := by
    simpa [S',B',hi] using hU ⟨i,hi⟩
  let K := R.biUnion S'
  let k := K.sup id + 1
  have hk : 0 < k := by dsimp [k]; omega
  have hS (i : ℕ) (hi : i ∈ R) : S' i ⊆ Finset.range k := by
    intro j hj
    have hmem : j ∈ K := Finset.mem_biUnion.mpr ⟨i,hi,hj⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hmem))
  let pPad (i : ℕ) : ℕ → ℝ := zeroPad (S' i) (p' i)
  have hVPad (i : ℕ) (hi : i ∈ R) : Valid (Finset.range k) (B' i) :=
    valid_mono (hS i hi) (hV' i hi)
  have hWPad (i : ℕ) (hi : i ∈ R) : Weights (Finset.range k) (pPad i) :=
    padded_weights (hS i hi) (hW' i hi)
  have hpv (i : ℕ) (hi : i ∈ R) : cubic (B' i) (pPad i) = cubic (B' i) (p' i) :=
    cubic_congr (S' i) (B' i) (hV' i hi) (fun j hj => by simp [pPad,zeroPad,hj])
  have hb (i : ℕ) (hi : i ∈ R) : ∀ u, Weights (Finset.range k) u → cubic (B' i) u ≤ coeff i :=
    range_bound_of_subset (hS i hi) (hV' i hi) (hcoeff i hi).1 (hU' i hi)
  refine ⟨grid k R,substitution k R T B',productWeight k z pPad,
    substitution_valid hT hVPad,product_weight hk hz hWPad,?_,?_⟩
  · rw [substitution_product hk hT hVPad hWPad]
    have hp : functional R T coeff z - δ ≤ functional R T (fun i => cubic (B' i) (pPad i)) z :=
      functional_loss hz hδ.le (fun i hi => by rw [hpv i hi]; exact (hv' i hi).le)
    dsimp [δ] at hp hzval
    linarith
  · intro w hw
    obtain ⟨hM,hW⟩ := substitution_bound hk hT hVPad hw hb
    exact hW.trans (hup _ hM)

end P837Substitution
open scoped BigOperators Topology
namespace P837Substitution
open P837Range P837Glue

noncomputable def extendWeight (R : Finset ℕ) (z : R → ℝ) (i : ℕ) : ℝ :=
  if h : i ∈ R then z ⟨i,h⟩ else 0

theorem sum_extend (R : Finset ℕ) (z : R → ℝ) :
    (∑ i ∈ R, extendWeight R z i) = ∑ i : R,z i := by
  classical
  rw [← Finset.sum_attach R (extendWeight R z)]
  apply Finset.sum_congr rfl
  intro i hi
  simp [extendWeight,i.2]

theorem extend_weights {R : Finset ℕ} {z : R → ℝ} (hz : z ∈ stdSimplex ℝ R) :
    Weights R (extendWeight R z) := by
  refine ⟨?_,(sum_extend R z).trans hz.2⟩
  intro i hi
  simpa [extendWeight,hi] using hz.1 ⟨i,hi⟩

theorem restrict_weights {R : Finset ℕ} {z : ℕ → ℝ} (hz : Weights R z) :
    (fun i : R => z i) ∈ stdSimplex ℝ R := by
  refine ⟨fun i => hz.1 i i.2,?_⟩
  change (∑ i ∈ R.attach,z i) = 1
  rw [Finset.sum_attach]
  exact hz.2

theorem extend_continuous (R : Finset ℕ) (i : ℕ) :
    Continuous (fun z : R → ℝ => extendWeight R z i) := by
  by_cases h : i ∈ R
  · simpa only [extendWeight,dif_pos h] using
      (continuous_apply (⟨i,h⟩ : R) : Continuous fun z : R → ℝ => z ⟨i,h⟩)
  · simpa only [extendWeight,dif_neg h] using
      (continuous_const : Continuous fun _ : R → ℝ => (0:ℝ))

theorem exists_functional_maximum (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T) (q : ℕ → ℝ) :
    ∃ u, Weights R u ∧ ∀ v, Weights R v → functional R T q v ≤ functional R T q u := by
  classical
  let f (z : R → ℝ) := functional R T q (extendWeight R z)
  have hc : Continuous f := by
    unfold f functional cubic
    refine (continuous_const.mul (continuous_finsetSum T (fun p _ => ?_))).add
      (continuous_finsetSum R (fun i _ => continuous_const.mul ((extend_continuous R i).pow 3)))
    exact (extend_continuous R p.1).mul
      ((extend_continuous R p.2.1).mul (extend_continuous R p.2.2))
  obtain ⟨i,hi⟩ := hR
  obtain ⟨z,hz,hmax⟩ := (isCompact_stdSimplex ℝ R).exists_isMaxOn
    ⟨Pi.single ⟨i,hi⟩ 1,single_mem_stdSimplex ℝ (⟨i,hi⟩ : R)⟩ hc.continuousOn
  refine ⟨extendWeight R z,extend_weights hz,?_⟩
  intro v hv
  have hm := hmax (restrict_weights hv)
  change functional R T q (extendWeight R (fun i : R => v i)) ≤ _ at hm
  have he (j : ℕ) (hj : j ∈ R) :
      extendWeight R (fun i : R => v i) j = v j := by simp [extendWeight,hj]
  unfold functional at hm ⊢
  rwa [P837Product.cubic_congr R T hT he,
    Finset.sum_congr rfl (fun j hj => by rw [he j hj])] at hm

def IsOptimum (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (q : ℕ → ℝ) (y : ℝ) : Prop :=
  (∀ v, Weights R v → functional R T q v ≤ y) ∧
  ∃ u, Weights R u ∧ functional R T q u = y

theorem optimum_lipschitz {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {q q' : ℕ → ℝ} {y y' δ : ℝ} (hδ : 0 ≤ δ)
    (hy : IsOptimum R T q y) (hy' : IsOptimum R T q' y')
    (h : ∀ i ∈ R, |q i-q' i| ≤ δ) : |y-y'| ≤ δ := by
  obtain ⟨u,hu,huv⟩ := hy.2
  obtain ⟨v,hv,hvv⟩ := hy'.2
  have h1 : functional R T q u - δ ≤ y' := (functional_loss hu hδ (fun i hi => by
    linarith [(abs_le.mp (h i hi)).2])).trans (hy'.1 _ hu)
  have h2 : functional R T q' v - δ ≤ y := (functional_loss hv hδ (fun i hi => by
    linarith [(abs_le.mp (h i hi)).1])).trans (hy.1 _ hv)
  rw [huv] at h1
  rw [hvv] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem optimum_monotone {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {q q' : ℕ → ℝ} {y y' : ℝ}
    (hy : IsOptimum R T q y) (hy' : IsOptimum R T q' y')
    (h : ∀ i ∈ R, q i ≤ q' i) : y ≤ y' := by
  obtain ⟨u,hu,huv⟩ := hy.2
  have h1 := (functional_loss hu (show (0:ℝ) ≤ 0 by rfl) (fun i hi => by simpa using h i hi)).trans
    (hy'.1 _ hu)
  simpa [huv] using h1

theorem spectrum_optimum (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (q : ℕ → ℝ) {y : ℝ} (hT : Valid R T)
    (hq : ∀ i ∈ R, q i ∈ Spectrum) (hy : IsOptimum R T q y) : y ∈ Spectrum := by
  refine spectrum_substitution R T q hT hq hy.1 ?_
  intro ε hε
  obtain ⟨u,hu,huv⟩ := hy.2
  exact ⟨u,hu,by rw [huv]; linarith⟩

end P837Substitution
open scoped BigOperators Topology
namespace P837Substitution
open P837Range

noncomputable def optimum (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T) (q : ℕ → ℝ) : ℝ :=
  functional R T q (Classical.choose (exists_functional_maximum R hR T hT q))

theorem isOptimum_optimum (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T) (q : ℕ → ℝ) :
    IsOptimum R T q (optimum R hR T hT q) := by
  refine ⟨(Classical.choose_spec (exists_functional_maximum R hR T hT q)).2,?_⟩
  exact ⟨_,(Classical.choose_spec (exists_functional_maximum R hR T hT q)).1,rfl⟩

theorem optimum_param_lipschitz (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T) (q : ℝ → ℕ → ℝ)
    (h : ∀ a b, ∀ i ∈ R, |q a i - q b i| ≤ |a-b|) :
    LipschitzWith 1 (fun a => optimum R hR T hT (q a)) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have h' := optimum_lipschitz (abs_nonneg (a-b))
    (isOptimum_optimum R hR T hT (q a)) (isOptimum_optimum R hR T hT (q b)) (h a b)
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h'

noncomputable def moveCoeff (q : ℕ → ℝ) (S : Finset ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  q i + (if i ∈ S then t else 0)

theorem functional_moveCoeff (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (q z : ℕ → ℝ)
    (S : Finset ℕ) (hS : S ⊆ R) (a b : ℝ) :
    functional R T (moveCoeff q S b) z =
      functional R T (moveCoeff q S a) z + (b-a) * ∑ i ∈ S, (z i)^3 := by
  have hf : ∑ i ∈ R, (if i ∈ S then b-a else 0)*z i^3 =
      (b-a) * ∑ i ∈ S, z i^3 := by
    rw [Finset.mul_sum]
    have hsum := Finset.sum_subset hS
      (f := fun i => (if i ∈ S then b-a else 0)*z i^3)
      (fun i _ hi => by simp [hi])
    rw [← hsum]
    exact Finset.sum_congr rfl (fun i hi => by simp [hi])
  have hs : ∑ i ∈ R, moveCoeff q S b i * z i^3 =
      (∑ i ∈ R, moveCoeff q S a i * z i^3) +
        ∑ i ∈ R, (if i ∈ S then b-a else 0)*z i^3 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i ∈ S <;> simp [moveCoeff,h] <;> ring
  unfold functional
  rw [hs,hf,add_assoc]

theorem optimum_moveCoeff_bracket (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (q : ℕ → ℝ) (S : Finset ℕ) (hS : S ⊆ R) {a b y y' : ℝ}
    (hy : IsOptimum R T (moveCoeff q S a) y)
    (hy' : IsOptimum R T (moveCoeff q S b) y') :
    ∃ u v, Weights R u ∧ Weights R v ∧
      functional R T (moveCoeff q S a) u = y ∧
      functional R T (moveCoeff q S b) v = y' ∧
      (b-a)*(∑ i ∈ S,(u i)^3) ≤ y'-y ∧
      y'-y ≤ (b-a)*(∑ i ∈ S,(v i)^3) := by
  obtain ⟨u,hu,huv⟩ := hy.2
  obtain ⟨v,hv,hvv⟩ := hy'.2
  refine ⟨u,v,hu,hv,huv,hvv,?_,?_⟩
  · have hh := hy'.1 u hu
    rw [functional_moveCoeff R T q u S hS a b,huv] at hh
    linarith
  · have hh := hy.1 v hv
    rw [functional_moveCoeff R T q v S hS a b] at hvv
    linarith

end P837Substitution
open Filter
open scoped BigOperators Topology
namespace P837Substitution
open P837Range P837Glue

noncomputable def affineWeight (z d : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  z i + t*d i

theorem affine_total {R : Finset ℕ} {z d : ℕ → ℝ} (hz : Weights R z)
    (hd : ∑ i ∈ R,d i = 0) (t : ℝ) :
    ∑ i ∈ R,affineWeight z d t i = 1 := by
  unfold affineWeight
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hz.2,hd,mul_zero,add_zero]

@[local simp] theorem affine_zero (z d : ℕ → ℝ) : affineWeight z d 0 = z := by
  funext i
  simp [affineWeight]

theorem eventually_affine_weights {R : Finset ℕ} {z d : ℕ → ℝ} (hz : Weights R z)
    (hd : ∑ i ∈ R,d i = 0) (hs : ∀ i ∈ R,z i = 0 → d i = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Weights R (affineWeight z d t) := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ R,0 ≤ affineWeight z d t i := by
    apply (eventually_all_finset R).2
    intro i hi
    rcases (hz.1 i hi).eq_or_lt with he|he
    · exact Eventually.of_forall (fun t => by simp [affineWeight,← he,hs i hi he.symm])
    · have hc : Continuous fun t : ℝ => affineWeight z d t i := by
        unfold affineWeight
        fun_prop
      exact (hc.continuousAt (x:=0)).eventually_const_lt (by simpa using he) |>.mono
        (fun t ht => le_of_lt ht)
  exact h.mono (fun t ht => ⟨ht,affine_total hz hd t⟩)

theorem eventually_affine_right_weights {R : Finset ℕ} {z d : ℕ → ℝ} (hz : Weights R z)
    (hd : ∑ i ∈ R,d i = 0) (hs : ∀ i ∈ R,z i = 0 → 0 ≤ d i) :
    ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] 0, Weights R (affineWeight z d t) := by
  have h : ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] 0, ∀ i ∈ R,0 ≤ affineWeight z d t i := by
    apply (eventually_all_finset R).2
    intro i hi
    rcases (hz.1 i hi).eq_or_lt with he|he
    · filter_upwards [self_mem_nhdsWithin (s:=Set.Ici (0:ℝ)) (a:=0)] with t ht
      simpa [affineWeight,← he] using mul_nonneg ht (hs i hi he.symm)
    · have hc : Continuous fun t : ℝ => affineWeight z d t i := by
        unfold affineWeight
        fun_prop
      exact ((hc.continuousAt (x:=0)).eventually_const_lt (by simpa using he) |>.mono
        (fun t ht => le_of_lt ht)).filter_mono nhdsWithin_le_nhds
  exact h.mono (fun t ht => ⟨ht,affine_total hz hd t⟩)

noncomputable def functionalSlope (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (q z d : ℕ→ℝ) : ℝ :=
  6 * (∑ p ∈ T, (d p.1 * (z p.2.1 * z p.2.2) +
    z p.1 * (d p.2.1 * z p.2.2 + z p.2.1 * d p.2.2))) +
  ∑ i ∈ R, q i * (3 * (z i)^2 * d i)

theorem functional_directional (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (q z d : ℕ→ℝ) :
    HasDerivAt (fun t => functional R T q (affineWeight z d t))
      (functionalSlope R T q z d) 0 := by
  have h (i : ℕ) : HasDerivAt (fun t : ℝ => affineWeight z d t i) (d i) 0 := by
    unfold affineWeight
    apply (hasDerivAt_const_add_iff (z i)).2
    simpa only [one_mul,id_eq] using (hasDerivAt_id (0:ℝ)).mul_const (d i)
  unfold functional functionalSlope cubic
  apply HasDerivAt.add
  · apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro p hp
    have hh := (h p.1).fun_mul ((h p.2.1).fun_mul (h p.2.2))
    simpa [mul_comm,mul_left_comm,mul_assoc,add_comm] using hh
  · apply HasDerivAt.fun_sum
    intro i hi
    have hh := ((h i).fun_pow 3).const_mul (q i)
    simpa using hh

theorem optimum_directional_zero {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {q z d : ℕ→ℝ} (hz : Weights R z)
    (hmax : ∀ w, Weights R w → functional R T q w ≤ functional R T q z)
    (hd : ∑ i ∈ R,d i = 0) (hs : ∀ i ∈ R,z i = 0 → d i = 0) :
    functionalSlope R T q z d = 0 := by
  have hm : IsLocalMax (fun t => functional R T q (affineWeight z d t)) 0 := by
    exact (eventually_affine_weights hz hd hs).mono (fun t ht => by simpa using hmax _ ht)
  exact hm.hasDerivAt_eq_zero (functional_directional R T q z d)

theorem optimum_directional_nonpos {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {q z d : ℕ→ℝ} (hz : Weights R z)
    (hmax : ∀ w, Weights R w → functional R T q w ≤ functional R T q z)
    (hd : ∑ i ∈ R,d i = 0) (hs : ∀ i ∈ R,z i = 0 → 0 ≤ d i) :
    functionalSlope R T q z d ≤ 0 := by
  have hm : IsLocalMaxOn (fun t => functional R T q (affineWeight z d t)) (Set.Ici (0 : ℝ)) 0 := by
    exact (eventually_affine_right_weights hz hd hs).mono (fun t ht => by simpa using hmax _ ht)
  have hc : (1 : ℝ) ∈ posTangentConeAt (Set.Ici (0 : ℝ)) 0 := by
    rw [one_mem_posTangentConeAt_iff_frequently]
    have he : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0, t ∈ Set.Ioi (0:ℝ) := self_mem_nhdsWithin
    exact he.frequently.mono (fun t ht => Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)
  simpa using hm.hasFDerivWithinAt_nonpos
    (functional_directional R T q z d).hasFDerivAt.hasFDerivWithinAt hc

end P837Substitution

namespace P837BookTaylor

variable {K : Type*} [Field K] [CharZero K]

def P (ρ q₁ q₂ a s d : K) : K :=
  let z := 1-a-s
  3*a*((1-a)^2-(s^2+d^2)/2-z^2*ρ) +
  (3/2)*(s^2-d^2)*z + q₁*((s+d)/2)^3 + q₂*((s-d)/2)^3 + 4*z^3*ρ^2/9

def grad (ρ q₁ q₂ a s d : K) : K × K × K :=
  let z := 1-a-s
  let u := (s+d)/2
  let v := (s-d)/2
  let b := (1-a)^2-(s^2+d^2)/2-z^2*ρ
  let ca := 4*z^2*ρ^2/3
  (3*b+3*a*(-2*(1-a)+2*z*ρ)-(3/2)*(s^2-d^2)-ca,
   3*a*(-s+2*z*ρ)+3*s*z-(3/2)*(s^2-d^2)+(3/2)*(q₁*u^2+q₂*v^2)-ca,
   -3*a*d-3*d*z+(3/2)*(q₁*u^2-q₂*v^2))

def hess (ρ q₁ q₂ a s d : K) : K × K × K × K × K × K :=
  let z := 1-a-s
  let u := (s+d)/2
  let v := (s-d)/2
  let k := 8*z*ρ^2/3
  let Q := (3/2)*(q₁*u+q₂*v)
  (6*(-2*(1-a)+2*z*ρ)+3*a*(2-2*ρ)+k,
   3*(-s+2*z*ρ)-6*a*ρ-3*s+k,
   0,
   3*a*(-1-2*ρ)+3*z-6*s+Q+k,
   3*d+(3/2)*(q₁*u-q₂*v),
   -3*a-3*z+Q)

def cubic (ρ q₁ q₂ x y w : K) : K :=
  3*x*(x^2-(y^2+w^2)/2-(x+y)^2*ρ) -
  (3/2)*(y^2-w^2)*(x+y) +
  q₁*((y+w)/2)^3+q₂*((y-w)/2)^3-4*(x+y)^3*ρ^2/9

theorem identity (ρ q₁ q₂ a s d x y w t : K) :
    let (g₁,g₂,g₃) := grad ρ q₁ q₂ a s d
    let (h₁,h₂,h₃,h₄,h₅,h₆) := hess ρ q₁ q₂ a s d
    P ρ q₁ q₂ (a+t*x) (s+t*y) (d+t*w) =
      P ρ q₁ q₂ a s d +
      t*(g₁*x+g₂*y+g₃*w) +
      (t^2/2)*(h₁*x^2+2*h₂*x*y+2*h₃*x*w+h₄*y^2+2*h₅*y*w+h₆*w^2) +
      t^3*cubic ρ q₁ q₂ x y w := by
  dsimp [P, grad, hess, cubic]
  ring

end P837BookTaylor

namespace P837SpectralArithmetic

theorem quadratic_nonneg_of_principal_minors (a b c d e f x y z : ℝ)
    (ha : 0 < a) (hB : 0 < a*d-b^2)
    (hC : 0 < a*d*f+2*b*c*e-a*e^2-d*c^2-f*b^2) :
    0 ≤ a*x^2+2*b*x*y+2*c*x*z+d*y^2+2*e*y*z+f*z^2 := by
  let B := a*d-b^2
  let C := a*d*f+2*b*c*e-a*e^2-d*c^2-f*b^2
  have hB0 : B ≠ 0 := ne_of_gt hB
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hB' : 0 < B := hB
  have hC' : 0 < C := hC
  have h : a*x^2+2*b*x*y+2*c*x*z+d*y^2+2*e*y*z+f*z^2 =
      a*(x+(b*y+c*z)/a)^2+(B/a)*(y+(a*e-b*c)*z/B)^2+(C/B)*z^2 := by
    field_simp [hB0,ha0]
    dsimp [B,C]
    ring
  rw [h]
  exact add_nonneg
    (add_nonneg (mul_nonneg ha.le (sq_nonneg _))
      (mul_nonneg (div_nonneg hB'.le ha.le) (sq_nonneg _)))
    (mul_nonneg (div_nonneg hC'.le hB'.le) (sq_nonneg _))

theorem cubic_stationary_value_bound
    (A B C D g₁ g₂ g₃ v₁ v₂ v₃ : ℝ)
    (hB : B = g₁*v₁+g₂*v₂+g₃*v₃)
    (hC : C ≤ -(v₁^2+v₂^2+v₃^2)/3)
    (hstat : B+2*C+3*D=0) :
    A+B+C+D ≤ A+(g₁^2+g₂^2+g₃^2) := by
  have h₀ : A+B+C+D = A+2*B/3+C/3 := by linarith
  have h₁ := sq_nonneg (g₁-v₁/3)
  have h₂ := sq_nonneg (g₂-v₂/3)
  have h₃ := sq_nonneg (g₃-v₃/3)
  rw [h₀,hB]
  nlinarith [h₁,h₂,h₃]

end P837SpectralArithmetic

open Filter
open scoped Topology
namespace P837BookStationarity
open P837BookTaylor

def feasible (a s d : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ s+d ∧ 0 ≤ s-d ∧ 0 ≤ 1-a-s

def strict (a s d : ℝ) : Prop :=
  0 < a ∧ 0 < s+d ∧ 0 < s-d ∧ 0 < 1-a-s

theorem eventually_feasible (a s d x y w : ℝ) (h : strict x y w) :
    ∀ᶠ t in 𝓝 (1 : ℝ), feasible (a+t*(x-a)) (s+t*(y-s)) (d+t*(w-d)) := by
  have hlin (c v : ℝ) : Tendsto (fun t : ℝ => c+t*(v-c)) (𝓝 1) (𝓝 v) := by
    have hc : Continuous (fun t : ℝ => c+t*(v-c)) := by fun_prop
    have he : c+1*(v-c) = v := by ring
    have ht : Tendsto (fun t : ℝ => c+t*(v-c)) (𝓝 1) (𝓝 (c+1*(v-c))) :=
      hc.continuousAt
    rwa [he] at ht
  have ha := hlin a x
  have hs := hlin s y
  have hd := hlin d w
  have hz := ((tendsto_const_nhds (x:=(1:ℝ))).sub ha).sub hs
  filter_upwards [ha.eventually_const_lt h.1, (hs.add hd).eventually_const_lt h.2.1,
    (hs.sub hd).eventually_const_lt h.2.2.1, hz.eventually_const_lt h.2.2.2] with t h1 h2 h3 h4
  exact ⟨h1.le,h2.le,h3.le,h4.le⟩

noncomputable def lin (ρ q₁ q₂ a s d u v w : ℝ) : ℝ :=
  let g := grad ρ q₁ q₂ a s d
  g.1*u+g.2.1*v+g.2.2*w

noncomputable def quad (ρ q₁ q₂ a s d u v w : ℝ) : ℝ :=
  let h := hess ρ q₁ q₂ a s d
  (h.1*u^2+2*h.2.1*u*v+2*h.2.2.1*u*w+h.2.2.2.1*v^2+
    2*h.2.2.2.2.1*v*w+h.2.2.2.2.2*w^2)/2

theorem line_value (ρ q₁ q₂ a s d u v w t : ℝ) :
    P ρ q₁ q₂ (a+t*u) (s+t*v) (d+t*w) =
    P ρ q₁ q₂ a s d + t*lin ρ q₁ q₂ a s d u v w +
      t^2*quad ρ q₁ q₂ a s d u v w + t^3*cubic ρ q₁ q₂ u v w := by
  simpa only [lin,quad,mul_div_assoc,div_mul_eq_mul_div] using identity ρ q₁ q₂ a s d u v w t

theorem polyDerivOne (A B C D : ℝ) :
    HasDerivAt (fun t => A+t*B+t^2*C+t^3*D) (B+2*C+3*D) 1 := by
  have h : HasDerivAt (fun t : ℝ => t) 1 1 := hasDerivAt_id _
  have ht := (((hasDerivAt_const (1:ℝ) A).add (h.mul_const B)).add
    ((h.fun_pow 2).mul_const C)).add ((h.fun_pow 3).mul_const D)
  change HasDerivAt (fun t : ℝ => A+t*B+t^2*C+t^3*D) _ 1 at ht
  norm_num at ht
  exact ht

theorem chart_max_stationary (ρ q₁ q₂ a s d x y w : ℝ) (h : strict x y w)
    (hmax : ∀ a' s' d', feasible a' s' d' → P ρ q₁ q₂ a' s' d' ≤ P ρ q₁ q₂ x y w) :
    lin ρ q₁ q₂ a s d (x-a) (y-s) (w-d) +
      2*quad ρ q₁ q₂ a s d (x-a) (y-s) (w-d) +
      3*cubic ρ q₁ q₂ (x-a) (y-s) (w-d) = 0 := by
  let F (t : ℝ) := P ρ q₁ q₂ (a+t*(x-a)) (s+t*(y-s)) (d+t*(w-d))
  have hF1 : F 1 = P ρ q₁ q₂ x y w := by
    unfold F
    simp
  have hm : IsLocalMax F 1 := (eventually_feasible a s d x y w h).mono
    (fun t ht => by rw [hF1]; exact hmax _ _ _ ht)
  apply hm.hasDerivAt_eq_zero
  have hh := polyDerivOne (P ρ q₁ q₂ a s d)
    (lin ρ q₁ q₂ a s d (x-a) (y-s) (w-d))
    (quad ρ q₁ q₂ a s d (x-a) (y-s) (w-d))
    (cubic ρ q₁ q₂ (x-a) (y-s) (w-d))
  have he : F = fun t => P ρ q₁ q₂ a s d +
      t*lin ρ q₁ q₂ a s d (x-a) (y-s) (w-d) +
      t^2*quad ρ q₁ q₂ a s d (x-a) (y-s) (w-d) +
      t^3*cubic ρ q₁ q₂ (x-a) (y-s) (w-d) :=
    funext (fun t => line_value ρ q₁ q₂ a s d (x-a) (y-s) (w-d) t)
  rw [he]
  exact hh

theorem certified_book_upper (ρ q₁ q₂ a s d x y w : ℝ) (h : strict x y w)
    (hmax : ∀ a' s' d', feasible a' s' d' → P ρ q₁ q₂ a' s' d' ≤ P ρ q₁ q₂ x y w)
    (hH : ∀ u v w, quad ρ q₁ q₂ a s d u v w ≤ -(u^2+v^2+w^2)/3) :
    let g := grad ρ q₁ q₂ a s d
    P ρ q₁ q₂ x y w ≤ P ρ q₁ q₂ a s d + (g.1^2+g.2.1^2+g.2.2^2) := by
  let A := P ρ q₁ q₂ a s d
  let B := lin ρ q₁ q₂ a s d (x-a) (y-s) (w-d)
  let C := quad ρ q₁ q₂ a s d (x-a) (y-s) (w-d)
  let D := cubic ρ q₁ q₂ (x-a) (y-s) (w-d)
  let g := grad ρ q₁ q₂ a s d
  have hval : P ρ q₁ q₂ x y w = A+B+C+D := by
    simpa [A,B,C,D] using line_value ρ q₁ q₂ a s d (x-a) (y-s) (w-d) 1
  change P ρ q₁ q₂ x y w ≤ A + (g.1^2+g.2.1^2+g.2.2^2)
  rw [hval]
  exact P837SpectralArithmetic.cubic_stationary_value_bound A B C D g.1 g.2.1 g.2.2
    (x-a) (y-s) (w-d) rfl (hH _ _ _) (chart_max_stationary ρ q₁ q₂ a s d x y w h hmax)

end P837BookStationarity
open scoped Topology
namespace P837BookStationarity
open P837BookTaylor

noncomputable def body (ρ q₁ q₂ a u v z : ℝ) : ℝ :=
  3*a*((1-a)^2-u^2-v^2-ρ*z^2) + 6*u*v*z +
    q₁*u^3+q₂*v^3+(4/9)*ρ^2*z^3

theorem p_eq_body (ρ q₁ q₂ a s d : ℝ) :
    P ρ q₁ q₂ a s d = body ρ q₁ q₂ a ((s+d)/2) ((s-d)/2) (1-a-s) := by
  unfold P body
  ring

theorem schur_book {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    u^3+v^3+z^3+24*u*v*z ≤ (u+v+z)^3 := by
  have he : (u+v+z)^3-(u^3+v^3+z^3+24*u*v*z) =
      3*(u*(v-z)^2+v*(u-z)^2+z*(u-v)^2) := by ring
  have h1 := mul_nonneg hu (sq_nonneg (v-z))
  have h2 := mul_nonneg hv (sq_nonneg (u-z))
  have h3 := mul_nonneg hz (sq_nonneg (u-v))
  linarith

theorem body_no_apex {ρ q₁ q₂ u v z : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (hm : u+v+z = 1) :
    body ρ q₁ q₂ 0 u v z ≤ 4/9 := by
  have h := schur_book hu hv hz
  rw [hm] at h
  norm_num at h
  have hp := mul_nonneg (mul_nonneg hu hv) hz
  have h1 := mul_le_mul_of_nonneg_right hq₁ (pow_nonneg hu 3)
  have h2 := mul_le_mul_of_nonneg_right hq₂ (pow_nonneg hv 3)
  have hq : (4/9:ℝ)*ρ^2 ≤ 4/9 := by
    have hsq := pow_le_pow_left₀ hρ0 hρ 2
    linarith
  have h3 := mul_le_mul_of_nonneg_right hq (pow_nonneg hz 3)
  unfold body
  simp only [mul_zero,zero_mul,zero_add]
  nlinarith

theorem body_no_book {ρ q₁ q₂ a u v z : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hm : a+u+v+z = 1) (hbook : u*v*z = 0) :
    body ρ q₁ q₂ a u v z ≤ 4/9 := by
  let b := 1-a
  let Q := u^2+v^2+ρ*z^2
  have hb : b = u+v+z := by dsimp [b]; linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hQ1 : Q ≤ b^2 := by
    rw [hb]
    unfold Q
    nlinarith [mul_le_mul_of_nonneg_right hρ (sq_nonneg z),mul_nonneg hu hv,
      mul_nonneg hu hz,mul_nonneg hv hz]
  have h1 : q₁*u^3 ≤ (4/9)*b*u^2 := by
    have h1a := mul_le_mul_of_nonneg_right hq₁ (pow_nonneg hu 3)
    nlinarith [mul_le_mul_of_nonneg_right (show u ≤ b by linarith) (sq_nonneg u)]
  have h2 : q₂*v^3 ≤ (4/9)*b*v^2 := by
    have h2a := mul_le_mul_of_nonneg_right hq₂ (pow_nonneg hv 3)
    nlinarith [mul_le_mul_of_nonneg_right (show v ≤ b by linarith) (sq_nonneg v)]
  have h3 : (4/9)*ρ^2*z^3 ≤ (4/9)*b*(ρ*z^2) := by
    have h3a := mul_le_mul_of_nonneg_right hρ hz
    have h3b := mul_le_mul_of_nonneg_right (show ρ*z ≤ b by linarith)
      (show 0 ≤ ρ*z^2 by positivity)
    nlinarith
  have hval : body ρ q₁ q₂ a u v z ≤ 3*a*b^2 + ((4/9)*b-3*a)*Q := by
    unfold body
    change 3*a*(b^2-u^2-v^2-ρ*z^2)+6*u*v*z+q₁*u^3+q₂*v^3+(4/9)*ρ^2*z^3 ≤ _
    unfold Q
    nlinarith
  by_cases hc : (4/9)*b-3*a ≤ 0
  · have hh := mul_nonpos_of_nonpos_of_nonneg hc hQ0
    have h0 := mul_nonneg (sq_nonneg (3*a-1)) (show 0 ≤ 4-3*a by dsimp [b] at hb0; linarith)
    dsimp [b] at hval
    nlinarith
  · have hh := mul_le_mul_of_nonneg_left hQ1 (le_of_lt (lt_of_not_ge hc))
    have hpow := pow_le_pow_left₀ hb0 hb1 3
    nlinarith

theorem strict_of_book_value {ρ q₁ q₂ a s d : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9)
    (hf : feasible a s d) (hval : (4/9:ℝ) < P ρ q₁ q₂ a s d) :
    strict a s d := by
  let u := (s+d)/2
  let v := (s-d)/2
  let z := 1-a-s
  have hm : a+u+v+z = 1 := by dsimp [u,v,z]; ring
  have hu : 0 ≤ u := by dsimp [u]; linarith [hf.2.1]
  have hv : 0 ≤ v := by dsimp [v]; linarith [hf.2.2.1]
  have hz : 0 ≤ z := hf.2.2.2
  rw [p_eq_body] at hval
  change (4/9:ℝ) < body ρ q₁ q₂ a u v z at hval
  have ha : 0 < a := by
    by_contra! h
    have he : a = 0 := le_antisymm h hf.1
    rw [he] at hm hval
    exact (not_lt_of_ge (body_no_apex hρ0 hρ hq₁ hq₂ hu hv hz (by linarith))) hval
  have hn : u*v*z ≠ 0 := fun h => (not_lt_of_ge (body_no_book hρ0 hρ hq₁ hq₂ hf.1 hu hv hz hm h)) hval
  have hupos : 0 < u := lt_of_le_of_ne hu (by intro h; rw [←h,zero_mul,zero_mul] at hn; exact hn rfl)
  have hvpos : 0 < v := lt_of_le_of_ne hv (by intro h; rw [←h,mul_zero,zero_mul] at hn; exact hn rfl)
  have hzpos : 0 < z := lt_of_le_of_ne hz (by intro h; rw [←h,mul_zero] at hn; exact hn rfl)
  exact ⟨ha,by dsimp [u] at hupos; linarith,by dsimp [v] at hvpos; linarith,hzpos⟩

end P837BookStationarity
open scoped Topology
namespace P837BookStationarity
open P837BookTaylor

def chart : Set (ℝ × ℝ × ℝ) := {p | feasible p.1 p.2.1 p.2.2}

theorem compact_chart : IsCompact chart := by
  have h1 : IsClosed {p : ℝ×ℝ×ℝ | (0:ℝ) ≤ p.1} :=
    isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {p : ℝ×ℝ×ℝ | (0:ℝ) ≤ p.2.1+p.2.2} :=
    isClosed_le continuous_const (by fun_prop)
  have h3 : IsClosed {p : ℝ×ℝ×ℝ | (0:ℝ) ≤ p.2.1-p.2.2} :=
    isClosed_le continuous_const (by fun_prop)
  have h4 : IsClosed {p : ℝ×ℝ×ℝ | (0:ℝ) ≤ 1-p.1-p.2.1} :=
    isClosed_le continuous_const (by fun_prop)
  have hc : IsClosed chart := h1.inter (h2.inter (h3.inter h4))
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((-1:ℝ),(-1:ℝ),(-1:ℝ))) (b := (1,1,1))) hc ?_
  intro p hp
  obtain ⟨a,s,d⟩ := p
  change feasible a s d at hp
  simp only [Set.mem_Icc,Prod.le_def]
  have h1 := hp.1
  have h2 := hp.2.1
  have h3 := hp.2.2.1
  have h4 := hp.2.2.2
  exact ⟨⟨by linarith,by linarith,by linarith⟩,⟨by linarith,by linarith,by linarith⟩⟩

theorem continuous_book_chart (ρ q₁ q₂ : ℝ) :
    Continuous (fun p : ℝ×ℝ×ℝ => P ρ q₁ q₂ p.1 p.2.1 p.2.2) := by
  have ha : Continuous (fun p : ℝ×ℝ×ℝ => p.1) := continuous_fst
  have hs : Continuous (fun p : ℝ×ℝ×ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have hd : Continuous (fun p : ℝ×ℝ×ℝ => p.2.2) := continuous_snd.comp continuous_snd
  have ho : Continuous (fun _ : ℝ×ℝ×ℝ => (1:ℝ)) := continuous_const
  have hz : Continuous (fun p : ℝ×ℝ×ℝ => 1-p.1-p.2.1) := (ho.sub ha).sub hs
  have hb : Continuous (fun p : ℝ×ℝ×ℝ =>
      (1-p.1)^2-(p.2.1^2+p.2.2^2)/2-(1-p.1-p.2.1)^2*ρ) :=
    (((ho.sub ha).pow 2).sub (((hs.pow 2).add (hd.pow 2)).div_const 2)).sub ((hz.pow 2).mul_const ρ)
  have h1 := (ha.const_mul 3).mul hb
  have h2 := (((hs.pow 2).sub (hd.pow 2)).const_mul (3/2:ℝ)).mul hz
  have h3 := (((hs.add hd).div_const 2).pow 3).const_mul q₁
  have h4 := (((hs.sub hd).div_const 2).pow 3).const_mul q₂
  have h5 := (((hz.pow 3).const_mul 4).mul_const (ρ^2)).div_const 9
  change Continuous (fun p : ℝ×ℝ×ℝ =>
     3*p.1*((1-p.1)^2-(p.2.1^2+p.2.2^2)/2-(1-p.1-p.2.1)^2*ρ)+
     (3/2)*(p.2.1^2-p.2.2^2)*(1-p.1-p.2.1)+
     q₁*((p.2.1+p.2.2)/2)^3+q₂*((p.2.1-p.2.2)/2)^3+
     4*(1-p.1-p.2.1)^3*ρ^2/9)
  exact (((h1.add h2).add h3).add h4).add h5

theorem chart_nonempty : chart.Nonempty := by
  refine ⟨((0:ℝ),0,0),?_⟩
  change (0:ℝ) ≤ 0 ∧ 0 ≤ 0+0 ∧ 0 ≤ 0-0 ∧ 0 ≤ 1-0-0
  norm_num

theorem chart_has_maximum (ρ q₁ q₂ : ℝ) :
    ∃ a s d, feasible a s d ∧
      ∀ a' s' d', feasible a' s' d' → P ρ q₁ q₂ a' s' d' ≤ P ρ q₁ q₂ a s d := by
  let f : ℝ×ℝ×ℝ → ℝ := fun p => P ρ q₁ q₂ p.1 p.2.1 p.2.2
  have hc : Continuous f := continuous_book_chart ρ q₁ q₂
  have hEX : ∃ w ∈ chart, IsMaxOn f chart w :=
    IsCompact.exists_isMaxOn compact_chart chart_nonempty hc.continuousOn
  obtain ⟨x,hx,hmax⟩ := hEX
  refine ⟨x.1,x.2.1,x.2.2,?_ ,?_⟩
  · exact hx
  · intro a' s' d' hf'
    have hmem : (a',s',d') ∈ chart := hf'
    change f (a',s',d') ≤ f x
    exact hmax hmem

theorem half_hessian_le_of_minors (ρ q₁ q₂ a s d : ℝ)
    (hminor :
      let h := hess ρ q₁ q₂ a s d
      let A := -h.1-2/3
      let B := -h.2.1
      let C := -h.2.2.1
      let D := -h.2.2.2.1-2/3
      let E := -h.2.2.2.2.1
      let F := -h.2.2.2.2.2-2/3
      0 < A ∧ 0 < A*D-B^2 ∧ 0 < A*D*F+2*B*C*E-A*E^2-D*C^2-F*B^2) :
    ∀ u v w, quad ρ q₁ q₂ a s d u v w ≤ -(u^2+v^2+w^2)/3 := by
  intro u v w
  let h := hess ρ q₁ q₂ a s d
  have hpos := P837SpectralArithmetic.quadratic_nonneg_of_principal_minors
    (-h.1-2/3) (-h.2.1) (-h.2.2.1) (-h.2.2.2.1-2/3) (-h.2.2.2.2.1)
    (-h.2.2.2.2.2-2/3) u v w hminor.1 hminor.2.1 hminor.2.2
  change (h.1*u^2+2*h.2.1*u*v+2*h.2.2.1*u*w+h.2.2.2.1*v^2+
    2*h.2.2.2.2.1*v*w+h.2.2.2.2.2*w^2)/2 ≤ _
  linarith

theorem chart_certified_bounds (ρ q₁ q₂ a s d : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9)
    (hf : feasible a s d) (hval : (4/9:ℝ) < P ρ q₁ q₂ a s d)
    (hH : ∀ u v w, quad ρ q₁ q₂ a s d u v w ≤ -(u^2+v^2+w^2)/3) :
    ∃ X, P ρ q₁ q₂ a s d ≤ X ∧
      X ≤ (let g := grad ρ q₁ q₂ a s d
        P ρ q₁ q₂ a s d + g.1^2+g.2.1^2+g.2.2^2) ∧
      (∀ a' s' d', feasible a' s' d' → P ρ q₁ q₂ a' s' d' ≤ X) := by
  obtain ⟨x,y,w,hm,hmax⟩ := chart_has_maximum ρ q₁ q₂
  have hlow := hmax a s d hf
  have hstrict := strict_of_book_value hρ0 hρ1 hq₁ hq₂ hm (hval.trans_le hlow)
  refine ⟨P ρ q₁ q₂ x y w,hlow,?_,hmax⟩
  have h := certified_book_upper ρ q₁ q₂ a s d x y w hstrict hmax hH
  simpa only [add_assoc] using h

end P837BookStationarity
open scoped Topology
namespace P837BookStationarity
open P837BookTaylor

theorem k4_cubic_bound {a u v z : ℝ}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hm : a+u+v+z = 1) :
    6*(a*u*v+a*u*z+a*v*z+u*v*z)+(4/9)*(a^3+u^3+v^3+z^3) ≤ 4/9 := by
  have h1 := schur_book ha hu hv
  have h2 := schur_book ha hu hz
  have h3 := schur_book ha hv hz
  have h4 := schur_book hu hv hz
  have hp : 0 ≤ a*u*v+a*u*z+a*v*z+u*v*z := by positivity
  have hm3 := congrArg (fun x : ℝ => x^3) hm
  change (a+u+v+z)^3 = 1^3 at hm3
  nlinarith

theorem body_concentrated_bound {q₁ q₂ a u v z : ℝ}
    (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hm : a+u+v+z = 1) :
    body 1 q₁ q₂ a u v z ≤ 4/9 := by
  have he : body 1 q₁ q₂ a u v z =
      6*(a*u*v+a*u*z+a*v*z+u*v*z)+q₁*u^3+q₂*v^3+(4/9)*z^3 := by
    have he' : 1-a = u+v+z := by linarith
    unfold body
    rw [he']
    ring
  rw [he]
  have h1 := mul_le_mul_of_nonneg_right hq₁ (pow_nonneg hu 3)
  have h2 := mul_le_mul_of_nonneg_right hq₂ (pow_nonneg hv 3)
  have h3 := pow_nonneg ha 3
  linarith [k4_cubic_bound ha hu hv hz hm]

end P837BookStationarity
open scoped Topology
namespace P837Substitution

theorem extend_by_halving {C : Set ℝ} {a b ε : ℝ} (hε : 0 < ε)
    (hbase : Set.Icc a (a+ε) ⊆ C)
    (hstep : ∀ x, a+ε < x → x ≤ b →
      ∃ y ∈ Set.Icc a (a+(x-a)/2), y ∈ C → x ∈ C) :
    Set.Icc a b ⊆ C := by
  have aux (n : ℕ) : ∀ x, x ∈ Set.Icc a b → x ≤ a+(2:ℝ)^n*ε → x ∈ C := by
    induction n with
    | zero =>
      intro x hx hb
      exact hbase ⟨hx.1,by simpa using hb⟩
    | succ n ih =>
      intro x hx hb
      by_cases h : x ≤ a+ε
      · exact hbase ⟨hx.1,h⟩
      · obtain ⟨y,hy,hxy⟩ := hstep x (lt_of_not_ge h) hx.2
        have hyx : y ≤ x := by linarith [hy.2,hx.1]
        apply hxy
        apply ih y ⟨hy.1,hyx.trans hx.2⟩
        rw [pow_succ] at hb
        linarith [hy.2]
  intro x hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((x-a)/ε) (show (1:ℝ) < 2 by norm_num)
  have hp := (div_lt_iff₀ hε).mp hn
  exact aux n x hx (by linarith)

end P837Substitution
end PMCombined0
end ProofMeshHelpers
end ProofMesh.Node_p837_book_halving_from_windows_v1
