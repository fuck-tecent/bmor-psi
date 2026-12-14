import Conjectures.Goldbach.Ogp14SecondUnion13.Part5Shear

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Matrix
open scoped Classical
noncomputable section
namespace SecondUnion.Geometry.Shear
variable {q : ℕ} [Fact q.Prime]

lemma transitive_moving (H : Subgroup (L q)) {g : L q} (hg : g ∈ H) (hn : g ≠ 1) (ho : g^q = 1)
    (b : L q) {x : V q} (_hx : x ≠ 0) (hg' : g.val *ᵥ x = x) (hb : D x (b.val *ᵥ x) ≠ 0) (hc : b * g * b⁻¹ ∈ H) :
    transitive H := by
  let y := b.val *ᵥ x
  let f := b * g * b⁻¹
  have hy : f.val *ᵥ y = y := by
    unfold f y
    rw [mulVec_mulVec, ← Units.val_mul,inv_mul_cancel_right,Units.val_mul,← mulVec_mulVec,hg']
  have hf : f ≠ 1 := by
    intro he
    apply hn
    calc
      g = b⁻¹ * f * b := by unfold f; group
      _ = 1 := by rw [he]; group
  have hfq : f^q = 1 := by rw [show f = _ from rfl,conj_pow,ho]; group
  have h : D x y ≠ 0 := hb
  have h' : D y x ≠ 0 := by rw [show D y x = -D x y by unfold D; ring]; exact neg_ne_zero.mpr h
  have reach (z : V q) (hz : z ≠ 0) : ∃ a ∈ H, a.val *ᵥ z = x + y := by
    obtain ⟨u,v,rfl⟩ := decompose h z
    by_cases hv : v = 0
    · have hu : u ≠ 0 := fun e => hz (by simp [e,hv])
      obtain ⟨a,ha,ha'⟩ := move H hc hf hfq h' hy v u 1 hu
      obtain ⟨d,hd,hd'⟩ := move H hg hn ho h hg' u 1 1 one_ne_zero
      refine ⟨_,H.mul_mem hd ha,?_⟩
      rw [Units.val_mul,← mulVec_mulVec,add_comm,ha',add_comm,hd',one_smul,one_smul]
    · obtain ⟨a,ha,ha'⟩ := move H hg hn ho h hg' u v 1 hv
      obtain ⟨d,hd,hd'⟩ := move H hc hf hfq h' hy v 1 1 one_ne_zero
      refine ⟨_,H.mul_mem hd ha,?_⟩
      rw [Units.val_mul,← mulVec_mulVec,ha',add_comm,hd',one_smul,one_smul,add_comm]
  intro z w hz hw
  obtain ⟨a,ha,ha'⟩ := reach z hz
  obtain ⟨d,hd,hd'⟩ := reach w hw
  refine ⟨_,H.mul_mem (H.inv_mem hd) ha,?_⟩
  rw [Units.val_mul,← mulVec_mulVec,ha',← hd',mulVec_mulVec,← Units.val_mul, inv_mul_cancel, Units.val_one,one_mulVec]

lemma of_shears (H : Subgroup (L q)) {g b : L q}
    (hg : g ∈ H) (hn : g ≠ 1) (ho : g^q = 1) (hb : b ∈ H)
    {x : V q} (hx : x ≠ 0) (hfix : g.val *ᵥ x = x) (hm : D x (b.val *ᵥ x) ≠ 0)
    (hd : ∀ a : L q, ∃ c ∈ H, c.val.det = a.val.det) :
    ∀ a : L q, a ∈ H := by
  let J : Subgroup (L q) := H ⊓ (GeneralLinearGroup.det : L q →* (ZMod q)ˣ).ker
  have hdet : g.val.det = 1 := by
    rw [← ZMod.pow_card g.val.det, ← Matrix.det_pow, ← Units.val_pow_eq_pow_val,ho]
    simp
  have hgj : g ∈ J := ⟨hg,Units.ext hdet⟩
  have hbj : b*g*b⁻¹ ∈ J := by
    refine ⟨H.mul_mem (H.mul_mem hb hg) (H.inv_mem hb),?_⟩
    have he : GeneralLinearGroup.det g = 1 := Units.ext hdet
    change GeneralLinearGroup.det (b*g*b⁻¹) = 1
    rw [map_mul,map_mul,map_inv,he,mul_one,mul_inv_cancel]
  have ht := transitive_moving J hgj hn ho b hx hfix hm hbj
  let y := b.val *ᵥ x
  have hxy : D x y ≠ 0 := hm
  have nz (u : L q) : u.val *ᵥ x ≠ 0 := by
    intro h
    apply hx
    simpa only [mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mulVec,
      mulVec_zero] using congrArg (fun v => (u⁻¹).val *ᵥ v) h
  intro a
  obtain ⟨c,hc,hca⟩ := hd a
  obtain ⟨u,hu,he⟩ := ht _ _ (nz c) (nz a)
  let z := u*c
  have hz : z ∈ H := H.mul_mem hu.1 hc
  have hzx : z.val *ᵥ x = a.val *ᵥ x := by rw [Units.val_mul,← mulVec_mulVec]; exact he
  have hzd : z.val.det = a.val.det := by
    have h : u.val.det = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hu.2)
    rw [Units.val_mul,det_mul,h,one_mul,hca]
  have hw : D (a.val *ᵥ x) (a.val *ᵥ y - z.val *ᵥ y) = 0 := by
    have h := det_apply z.val x y
    rw [hzx,hzd,← det_apply] at h
    simp only [D,Pi.sub_apply] at h ⊢
    linear_combination -h
  obtain ⟨k,hk⟩ := eq_smul (nz a) hw
  obtain ⟨n,hnx,hny⟩ := shear hn ho hxy hfix k
  have ha : z * g^n = a := by
    apply Units.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    obtain ⟨r,s,rfl⟩ := decompose hxy v
    have hy : z.val *ᵥ (y + k • x) = a.val *ᵥ y := by
      rw [mulVec_add,mulVec_smul,hzx,← hk]
      abel
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply,Units.val_mul,← mulVec_mulVec,mulVec_add,
        mulVec_smul,mulVec_smul,hnx,hny,mulVec_add,mulVec_smul,mulVec_smul,hzx,hy,
        mulVec_add,mulVec_smul,mulVec_smul]
  exact ha ▸ H.mul_mem hz (H.pow_mem hg n)

end SecondUnion.Geometry.Shear
