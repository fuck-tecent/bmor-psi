import Conjectures.LonelyRunner.TripleProjectionCoverBounds.Fiber

open Set
namespace TripleCover
noncomputable section

variable {a : Idx → ℤ} {c : Idx → ℕ} {t d : ℝ}

theorem projected (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (hb : Broad a c t d)
    (hs : 9 ≤ (triples c).card) :
    ∀ y : ℝ, ∃ i ∈ triples c, near (y + a i * t) d := by
  intro y
  by_contra! hh
  obtain ⟨f,hf,hsu,_⟩ := fiber hc hb (show misses _ _ _ y _ from hh)
  have h := Finset.card_le_card hsu
  rw [count_ex, Finset.card_image_of_injective _ hf, Finset.card_univ,
      Fintype.card_fin] at h
  omega

theorem two_hits (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (hb : Broad a c t d)
    (hs : (triples c).card = 8) {i j : Idx} (hne : i ≠ j) (hi : c i < 3) (hj : c j < 3)
    (y : ℝ) (h : misses (triples c) a t y d) :
    ∃ (k l : Fin 3) (z w : ℤ), k ≠ l ∧
      |err (a i) (c i) t y k z| < width (c i) ∧
      |err (a j) (c j) t y l w| < width (c j) := by
  obtain ⟨f,hf,hsu,hh⟩ := fiber hc hb h
  have eq : Finset.univ.image f = (triples c)ᶜ := by
    apply Finset.eq_of_subset_of_card_le hsu
    rw [count_ex, hs, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hr (r : Idx) (hr : c r < 3) : ∃ k : Fin 3, f k = r := by
    have h0 : r ∈ Finset.univ.image f := by
      rw [eq,Finset.mem_compl,in_triples]
      exact hr.ne
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h0
    exact ⟨k,hk⟩
  obtain ⟨k,rfl⟩ := hr i hi
  obtain ⟨l,rfl⟩ := hr j hj
  obtain ⟨z,hz⟩ := hh k
  obtain ⟨w,hw⟩ := hh l
  exact ⟨k,l,z,w,fun he => hne (congrArg f he),hz,hw⟩

theorem pair_window (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (hb : Broad a c t d)
    (hs : (triples c).card = 8) {i j : Idx} (hne : i ≠ j) (hi : c i < 3) (hj : c j < 3)
    (hd : 0 < d) (hd' : d < 43/800) {m : ℤ} (hm : 0 < m)
    (he : m * (c i:ℤ) = c j) (hw : m * width (c i) + width (c j) ≤ 1/6) :
    Window (((m * a i - a j : ℤ):ℝ) * t) (m*width (c i) + width (c j) - m*(7/150)) := by
  apply narrow (by exact_mod_cast hm) hw
  intro center
  have hpos : (0:ℤ) < c i := by exact_mod_cast (hc i).1
  obtain ⟨y,hy,hy'⟩ := hole (triples c) a t (c i) (3*a i*t-center) (7/100) d
    hd (by linarith) hpos (by norm_num) (by rw [hs]; push_cast; linarith)
  obtain ⟨k,l,z,w,hk,hz,hw'⟩ := two_hits hc hb hs hne hi hj y hy
  refine ⟨_,_,hz,hw',?_,_,?_,nonthird ⟨(hc j).1,hj⟩ hk (m*z-w)⟩
  · by_contra! hh
    apply hy'
    refine ⟨3*z - c i * (k.val:ℤ),?_⟩
    unfold err at hh
    push_cast at hh ⊢
    convert hh using 2
    ring
  · have he' : (m:ℝ) * c i = c j := by exact_mod_cast he
    unfold err
    push_cast
    linear_combination (y+(k.val:ℝ))*he'

end
end TripleCover
