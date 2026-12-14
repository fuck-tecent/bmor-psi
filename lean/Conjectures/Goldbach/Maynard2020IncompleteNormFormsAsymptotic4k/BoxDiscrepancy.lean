import Mathlib

namespace IncompleteNormTypeI

open Finset

abbrev ZVec (r : ℕ) := Fin r → ℤ

def coeffBox {r : ℕ} (b : ZVec r) (N : ℕ) : Finset (ZVec r) :=
  Fintype.piFinset (fun i => Ico (b i) (b i + (N : ℤ)))

theorem mem_coeffBox {r N : ℕ} {b x : ZVec r} :
    x ∈ coeffBox b N ↔ ∀ i, b i ≤ x i ∧ x i < b i + (N : ℤ) := by
  simp only [coeffBox, Fintype.mem_piFinset, Finset.mem_Ico]

theorem card_coeffBox {r : ℕ} (b : ZVec r) (N : ℕ) : (coeffBox b N).card = N ^ r := by
  simp [coeffBox, Fintype.card_piFinset, Int.card_Ico]

noncomputable def latticeFiber {r : ℕ} {G : Type*} [AddCommGroup G]
    (f : ZVec r →+ G) (a : G) (b : ZVec r) (N : ℕ) : Finset (ZVec r) := by
  classical
  exact (coeffBox b N).filter (fun x => f x = a)

theorem mem_latticeFiber {r N : ℕ} {G : Type*} [AddCommGroup G]
    {f : ZVec r →+ G} {a : G} {b x : ZVec r} :
    x ∈ latticeFiber f a b N ↔ x ∈ coeffBox b N ∧ f x = a := by
  classical
  exact @Finset.mem_filter _ _ _ _ _

theorem box_sandwich {r R N : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (f : ZVec r →+ G) (u : G → ZVec r) (hu : ∀ g, f (u g) = g)
    (hbnd : ∀ g i, 0 ≤ u g i ∧ u g i ≤ (R : ℤ))
    (b : ZVec r) (a : G) (hRN : R ≤ N) :
    (N - R)^r ≤ (latticeFiber f a b N).card * Fintype.card G ∧
      (latticeFiber f a b N).card * Fintype.card G ≤ (N + R)^r := by
  classical
  let S := latticeFiber f a b N
  let pack := fun z : ZVec r × G => z.1 + u z.2
  let trim := fun x : ZVec r => (x - u (f x - a), f x - a)
  have hUpper : (S ×ˢ (univ : Finset G)).card ≤ (coeffBox b (N + R)).card := by
    apply card_le_card_of_injOn pack
    · intro z hz
      obtain ⟨hx,_⟩ := mem_product.mp hz
      have hi := mem_coeffBox.mp (mem_filter.mp hx).1
      apply mem_coeffBox.mpr
      intro i
      have h := hi i
      have h' := hbnd z.2 i
      change b i ≤ z.1 i + u z.2 i ∧ z.1 i + u z.2 i < b i + ((N + R : ℕ) : ℤ)
      omega
    · rintro ⟨v,g⟩ hv ⟨w,h⟩ hw he
      have hvf := (mem_filter.mp (mem_product.mp hv).1).2
      have hwf := (mem_filter.mp (mem_product.mp hw).1).2
      change f v = a at hvf
      change f w = a at hwf
      change v + u g = w + u h at he
      have hval := congrArg f he
      simp only [map_add,hvf, hwf,hu,add_right_inj] at hval
      subst h
      exact Prod.ext (add_right_cancel he) rfl
  have hLower : (coeffBox (fun i => b i + (R : ℤ)) (N-R)).card ≤ (S ×ˢ (univ : Finset G)).card := by
    apply card_le_card_of_injOn trim
    · intro x hx
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨?_,?_⟩, mem_univ _⟩
      · apply mem_coeffBox.mpr
        intro i
        have hi := mem_coeffBox.mp hx i
        have hv := hbnd (f x - a) i
        change b i + (R : ℤ) ≤ x i ∧ x i < b i + (R : ℤ) + ((N-R : ℕ) : ℤ) at hi
        change b i ≤ x i - u (f x-a) i ∧ x i - u (f x-a) i < b i + (N : ℤ)
        omega
      · change f (x - u (f x - a)) = a
        rw [map_sub,hu]; abel
    · intro x _ y _ he
      have hr := congrArg Prod.snd he
      have hl := congrArg Prod.fst he
      change f x - a = f y - a at hr
      change x - u (f x - a) = y - u (f y - a) at hl
      rw [hr] at hl
      exact sub_left_injective hl
  simpa only [card_coeffBox, card_product, card_univ,S] using And.intro hLower hUpper

theorem boundary_error {r R N : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (f : ZVec r →+ G) (u : G → ZVec r) (hu : ∀ g, f (u g) = g)
    (hbnd : ∀ g i, 0 ≤ u g i ∧ u g i ≤ (R : ℤ))
    (b : ZVec r) (a : G) (hRN : R ≤ N) :
    |((latticeFiber f a b N).card : ℝ) * (Fintype.card G : ℝ) - (N : ℝ)^r| ≤
      (R : ℝ) * r * ((N : ℝ) + R)^(r-1) := by
  obtain ⟨h₁,h₂⟩ := box_sandwich f u hu hbnd b a hRN
  have hR : (R : ℝ) ≤ N := by exact_mod_cast hRN
  have hlo : ((N : ℝ) - R)^r ≤ ((latticeFiber f a b N).card : ℝ) * (Fintype.card G : ℝ) := by
    rw [← Nat.cast_sub hRN]; exact_mod_cast h₁
  have hhi : ((latticeFiber f a b N).card : ℝ) * (Fintype.card G : ℝ) ≤ ((N : ℝ)+R)^r := by
    exact_mod_cast h₂
  have hplus := abs_pow_sub_pow_le ((N : ℝ)+R) (N : ℝ) r
  have hminus := abs_pow_sub_pow_le (N : ℝ) ((N : ℝ)-R) r
  have hR0 : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hadd : (N : ℝ) ≤ N+R := by linarith
  have hsub : (N : ℝ)-R ≤ N := by linarith
  simp only [add_sub_cancel_left, abs_of_nonneg hN0, abs_of_nonneg hR0,
    abs_of_nonneg (add_nonneg hN0 hR0), max_eq_left hadd] at hplus
  simp only [sub_sub_cancel, abs_of_nonneg hN0, abs_of_nonneg hR0,
    abs_of_nonneg (sub_nonneg.mpr hR), max_eq_left hsub] at hminus
  have hminus' := hminus.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0 hadd _) (by positivity))
  exact abs_le.mpr ⟨by linarith only [le_abs_self ((N : ℝ)^r-((N : ℝ)-R)^r),hminus',hlo],
    by linarith only [le_abs_self (((N : ℝ)+R)^r-(N : ℝ)^r),hplus,hhi]⟩

private theorem bounded_section {r : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (f : ZVec r →+ G) (hf : Function.Surjective f) :
    ∃ u : G → ZVec r, (∀ g, f (u g) = g) ∧
      ∀ g i, 0 ≤ u g i ∧ u g i ≤ (Fintype.card G : ℤ) := by
  classical
  let m := Fintype.card G
  have hm : 0 < (m : ℤ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  let x := fun g => (hf g).choose
  let u := fun g (i : Fin r) => x g i % (m : ℤ)
  refine ⟨u, ?_, fun g i => ⟨Int.emod_nonneg _ hm.ne', (Int.emod_lt_of_pos _ hm).le⟩⟩
  intro g
  let v := fun i : Fin r => x g i / (m : ℤ)
  have hx : u g + m • v = x g := by
    ext i
    change x g i % (m : ℤ) + (m : ℕ) • (x g i / (m : ℤ)) = x g i
    rw [nsmul_eq_mul]
    exact Int.emod_add_mul_ediv ..
  have h := congrArg f hx
  rw [map_add, map_nsmul, show m • f v = 0 from card_nsmul_eq_zero, add_zero] at h
  exact h.trans (hf g).choose_spec

theorem finite_quotient_box_error {r N : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (f : ZVec r →+ G) (hf : Function.Surjective f) (b : ZVec r) (a : G)
    (hN : Fintype.card G ≤ N) :
    |((latticeFiber f a b N).card : ℝ) - (N : ℝ)^r / Fintype.card G| ≤
      (r : ℝ) * ((N : ℝ) + Fintype.card G)^(r-1) := by
  obtain ⟨u,hu,hb⟩ := bounded_section f hf
  have hh := boundary_error f u hu hb b a hN
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  rw [sub_div' hc.ne', abs_div, abs_of_pos hc, div_le_iff₀ hc]
  nlinarith only [hh]

theorem lattice_box_error {r N : ℕ} (L : AddSubgroup (ZVec r))
    [Fintype (ZVec r ⧸ L)] (b x₀ : ZVec r) (hN : L.index ≤ N) :
    |((latticeFiber (QuotientAddGroup.mk' L) (QuotientAddGroup.mk' L x₀) b N).card : ℝ) -
      (N : ℝ)^r / L.index| ≤ (r : ℝ) * ((N : ℝ) + L.index)^(r-1) := by
  classical
  have hi : L.index = Fintype.card (ZVec r ⧸ L) := by rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [hi] at hN ⊢
  exact finite_quotient_box_error (QuotientAddGroup.mk' L) (QuotientAddGroup.mk'_surjective L) b _ hN

theorem range_box_error {r N : ℕ} {G : Type*} [AddCommGroup G]
    (f : ZVec r →+ G) [Finite f.range] (b x₀ : ZVec r) (hN : f.ker.index ≤ N) :
    |((latticeFiber f (f x₀) b N).card : ℝ) - (N : ℝ)^r / f.ker.index| ≤
      (r : ℝ) * ((N : ℝ) + f.ker.index)^(r-1) := by
  classical
  let _ := Fintype.ofFinite f.range
  have hi := AddSubgroup.index_ker f
  rw [Nat.card_eq_fintype_card] at hi
  rw [hi] at hN ⊢
  have he : latticeFiber f (f x₀) b N = latticeFiber f.rangeRestrict (f.rangeRestrict x₀) b N := by
    ext x
    constructor
    · intro h
      obtain ⟨hb,hx⟩ := mem_latticeFiber.mp h
      exact mem_latticeFiber.mpr ⟨hb,Subtype.ext hx⟩
    · intro h
      obtain ⟨hb,hx⟩ := mem_latticeFiber.mp h
      exact mem_latticeFiber.mpr ⟨hb,congrArg Subtype.val hx⟩
  rw [he]
  exact finite_quotient_box_error f.rangeRestrict f.rangeRestrict_surjective b _ hN

noncomputable def evalCoeffs {O : Type*} [CommRing O] (r : ℕ) (ω : O) : ZVec r →+ O where
  toFun x := ∑ i, (x i : O) * ω ^ i.val
  map_zero' := by simp
  map_add' x y := by simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]

def coeffResidues (r Q : ℕ) : ZVec r →+ (Fin r → ZMod Q) where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

noncomputable def jointResidues {O : Type*} [CommRing O] (r Q : ℕ) (ω : O) (I : Ideal O) :
    ZVec r →+ (Fin r → ZMod Q) × (O ⧸ I) :=
  (coeffResidues r Q).prod ((Ideal.Quotient.mk I).toAddMonoidHom.comp (evalCoeffs r ω))

noncomputable def idealBox {O : Type*} [CommRing O] {r : ℕ} (Q : ℕ) (ω : O) (I : Ideal O)
    (b x₀ : ZVec r) (N : ℕ) : Finset (ZVec r) := by
  classical
  exact (coeffBox b N).filter (fun x =>
    (∀ i, (x i : ZMod Q) = (x₀ i : ZMod Q)) ∧ evalCoeffs r ω x ∈ I)

theorem ideal_box_error {O : Type*} [CommRing O] {r Q N : ℕ} [NeZero Q]
    (ω : O) (I : Ideal O) [Finite (O ⧸ I)] (b x₀ : ZVec r)
    (hx₀ : evalCoeffs r ω x₀ ∈ I) (hN : (jointResidues r Q ω I).ker.index ≤ N) :
    let H := (jointResidues r Q ω I).ker.index
    |((idealBox Q ω I b x₀ N).card : ℝ) - (N : ℝ)^r / H| ≤
      (r : ℝ) * ((N : ℝ) + H)^(r-1) := by
  classical
  let f := jointResidues r Q ω I
  have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hx₀
  have heq : idealBox Q ω I b x₀ N = latticeFiber f (f x₀) b N := by
    ext x
    constructor
    · intro h
      obtain ⟨hb,hmod,hmem⟩ := Finset.mem_filter.mp h
      refine mem_latticeFiber.mpr ⟨hb,Prod.ext (funext hmod) ?_⟩
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr hmem).trans hzero.symm
    · intro h
      obtain ⟨hb,hr⟩ := mem_latticeFiber.mp h
      refine Finset.mem_filter.mpr ⟨hb,fun i => congrFun (congrArg Prod.fst hr) i,?_⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((congrArg Prod.snd hr).trans hzero)
  dsimp only
  rw [heq]
  exact range_box_error f b x₀ hN

theorem coprime_index_inf {A : Type*} [AddCommGroup A] (U V : AddSubgroup A)
    (hU : U.index ≠ 0) (hV : V.index ≠ 0) (hcop : U.index.Coprime V.index) :
    (U ⊓ V).index = U.index * V.index := by
  refine Nat.le_antisymm AddSubgroup.index_inf_le ?_
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (AddSubgroup.index_inf_ne_zero hU hV))
    (hcop.mul_dvd_of_dvd_of_dvd (AddSubgroup.index_dvd_of_le inf_le_left)
      (AddSubgroup.index_dvd_of_le inf_le_right))

theorem coeffResidues_index (r Q : ℕ) [NeZero Q] : (coeffResidues r Q).ker.index = Q^r := by
  have hf : Function.Surjective (coeffResidues r Q) := by
    intro c
    choose x hx using fun i => ZMod.intCast_surjective (c i)
    exact ⟨x,funext hx⟩
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective _ hf, AddSubgroup.card_top,
    Nat.card_pi]
  simp [Nat.card_eq_fintype_card, ZMod.card]

noncomputable def idealResidues {O : Type*} [CommRing O] (r : ℕ) (ω : O) (I : Ideal O) :=
  (Ideal.Quotient.mk I).toAddMonoidHom.comp (evalCoeffs r ω)

theorem joint_index_coprime {O : Type*} [CommRing O] {r Q : ℕ} [NeZero Q]
    (ω : O) (I : Ideal O) [Finite (O ⧸ I)] (hcop : Q.Coprime (Nat.card (O ⧸ I))) :
    (jointResidues r Q ω I).ker.index = Q^r * (idealResidues r ω I).ker.index := by
  let g := idealResidues r ω I
  have hgi : g.ker.index = Nat.card g.range := AddSubgroup.index_ker g
  have hdvd : g.ker.index ∣ Nat.card (O ⧸ I) :=
    hgi ▸ ⟨g.range.index,g.range.card_mul_index.symm⟩
  have hpos : g.ker.index ≠ 0 := hgi ▸ Nat.card_pos.ne'
  change ((coeffResidues r Q).prod g).ker.index = Q^r * g.ker.index
  rw [AddMonoidHom.ker_prod]
  have hci := coeffResidues_index r Q
  rw [← hci]
  exact coprime_index_inf _ _ (hci ▸ pow_ne_zero _ (NeZero.ne Q)) hpos
    (hci ▸ (Nat.Coprime.of_dvd_right hdvd hcop).pow_left r)

end IncompleteNormTypeI

namespace MaynardHyperplane

open Finset

private theorem bin_diff (x y a : ℤ) (q : ℕ) (hq : 0 < q) (hx : a ≤ x) (hy : a ≤ y)
    (hd : (x-a).toNat / q = (y-a).toNat / q) : |x-y| ≤ ((q-1 : ℕ) : ℤ) := by
  have h₁ := Nat.mod_add_div (x-a).toNat q
  have h₂ := Nat.mod_add_div (y-a).toNat q
  rw [hd] at h₁
  have h₃ := Nat.mod_lt (x-a).toNat hq
  have h₄ := Nat.mod_lt (y-a).toNat hq
  have h₅ := Int.toNat_of_nonneg (show 0 ≤ x-a by omega)
  have h₆ := Int.toNat_of_nonneg (show 0 ≤ y-a by omega)
  apply abs_le.mpr
  omega

private theorem lost_coordinate {m : ℕ} (A : Fin m → ℚ) (j : Fin m)
    (hj : 0 < |A j|) (hmax : ∀ i, |A i| ≤ |A j|) (v : Fin m → ℤ) (D : ℕ)
    (hzero : ∑ i, A i * (v i : ℚ) = 0) (hb : ∀ i, i ≠ j → |v i| ≤ (D : ℤ)) :
    |v j| ≤ ((m*D : ℕ) : ℤ) := by
  let f := fun i => A i * (v i : ℚ)
  have hF : f j = -(∑ i ∈ univ.erase j, f i) := by
    have he := univ.sum_erase_add f (mem_univ j)
    change ∑ i, f i = 0 at hzero
    linarith
  have H : |A j| * |(v j : ℚ)| ≤ (m : ℚ) * (|A j| * (D : ℚ)) := by
    calc
      _ = |f j| := (abs_mul ..).symm
      _ = |∑ i ∈ univ.erase j, f i| := by rw [hF, abs_neg]
      _ ≤ ∑ i ∈ univ.erase j, |f i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ univ.erase j, |A j| * (D : ℚ) := by
        apply sum_le_sum
        intro i hi
        dsimp only [f]
        rw [abs_mul]
        apply mul_le_mul (hmax i) _ (abs_nonneg _) hj.le
        exact_mod_cast hb i (mem_erase.mp hi).1
      _ ≤ ∑ _i : Fin m, |A j| * (D : ℚ) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => by positivity)
      _ = _ := by simp
  have h : |(v j : ℚ)| ≤ (m : ℚ) * (D : ℚ) := by
    apply (le_of_mul_le_mul_left _ hj)
    linarith only [H]
  exact_mod_cast h

theorem hyperplane_packing {m : ℕ} (S : Finset (Fin m → ℤ)) (lo : Fin m → ℤ) (A : Fin m → ℚ)
    (c : ℚ) (R sep : ℕ) (hsep_pos : 0 < sep) (hA : A ≠ 0)
    (hbox : ∀ x ∈ S, ∀ i, lo i ≤ x i ∧ x i ≤ lo i + (R : ℤ))
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, (sep : ℤ) ≤ |x i - y i|)
    (hplane : ∀ x ∈ S, ∑ i, A i * (x i : ℚ) = c) :
    (S.card : ℝ) ≤ (1 + (m : ℝ) * R / sep) ^ (m-1) := by
  classical
  have hA' : ∃ i, A i ≠ 0 := by by_contra! h; exact hA (funext h)
  obtain ⟨i₀, hi₀⟩ := hA'
  have hm : 0 < m := Nat.zero_lt_of_lt i₀.isLt
  obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun i => |A i|) ⟨i₀, mem_univ i₀⟩
  have hmax (i : Fin m) : |A i| ≤ |A j| := hj i (mem_univ _)
  have hjpos : 0 < |A j| := (abs_pos.mpr hi₀).trans_le (hmax i₀)
  let q := (sep-1)/m+1
  have hq : 0 < q := Nat.succ_pos _
  have hbudget : m * (q-1) < sep := by
    have hh := Nat.div_mul_le_self (sep-1) m
    rw [Nat.mul_comm] at hh
    dsimp [q]; omega
  have hsize : sep ≤ m*q := by
    have h := Nat.lt_mul_div_succ (sep-1) hm
    change sep ≤ m*((sep-1)/m+1)
    omega
  let idx := {i : Fin m // i ≠ j}
  let code (x : Fin m → ℤ) : idx → ℕ := fun i => (x i - lo i).toNat / q
  let boxes := Fintype.piFinset (fun _ : idx => Finset.range (R/q+1))
  have maps : Set.MapsTo code S boxes := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_range.mpr
    have hxl := hbox x hx i
    have hv : (x i - lo i).toNat ≤ R := by omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hv)
  have hi : Set.InjOn code (S : Set _) := by
    intro x hx y hy hxy
    by_contra hne
    have hb (i : Fin m) (hi : i ≠ j) : |x i-y i| ≤ ((q-1 : ℕ) : ℤ) :=
      bin_diff _ _ _ q hq (hbox x hx i).1 (hbox y hy i).1 (congrFun hxy (⟨i, hi⟩ : idx))
    have hz : ∑ i, A i * ((x i - y i : ℤ) : ℚ) = 0 := by
      simp only [Int.cast_sub, mul_sub, sum_sub_distrib, hplane x hx, hplane y hy, sub_self]
    have hjb := lost_coordinate A j hjpos hmax (fun i => x i-y i) (q-1) hz hb
    obtain ⟨i, hdis⟩ := hsep x hx y hy hne
    by_cases hij : i = j
    · subst i; exact (not_le_of_gt (by exact_mod_cast hbudget : ((m*(q-1) : ℕ) : ℤ) < sep)) (hdis.trans hjb)
    · have hsmall : q-1 < sep := (Nat.le_mul_of_pos_left _ hm).trans_lt hbudget
      exact (not_le_of_gt (by exact_mod_cast hsmall : ((q-1 : ℕ) : ℤ) < sep)) (hdis.trans (hb i hij))
  have hc : Fintype.card idx = m-1 := by
    change Fintype.card {i : Fin m // ¬ i = j} = _
    rw [Fintype.card_subtype_compl (fun i => i = j)]
    simp
  have hnat : S.card ≤ (R/q+1)^(m-1) := by
    have hh := card_le_card_of_injOn code maps hi
    simpa only [boxes, Fintype.card_piFinset, card_range, prod_const, card_univ, hc] using hh
  have hratio : ((R/q : ℕ) : ℝ) ≤ (m : ℝ)*(R : ℝ)/sep := by
    apply (le_div_iff₀ (by exact_mod_cast hsep_pos : 0 < (sep : ℝ))).mpr
    have h₁ := Nat.mul_le_mul_left (R/q) hsize
    have h₂ := Nat.mul_le_mul_left m (Nat.div_mul_le_self R q)
    have h₃ : (R/q)*sep ≤ m*R := by nlinarith only [h₁, h₂]
    exact_mod_cast h₃
  have hreal : (S.card : ℝ) ≤ ((R/q : ℕ) + 1 : ℝ)^(m-1) := by exact_mod_cast hnat
  apply hreal.trans
  apply pow_le_pow_left₀ (by positivity)
  linarith

theorem difference_packing {m : ℕ} (S : Finset (Fin m → ℤ)) (lo : Fin m → ℤ) (A : Fin m → ℚ)
    (R sep : ℕ) (hpos : 0 < sep) (hA : A ≠ 0)
    (hbox : ∀ x ∈ S, ∀ i, lo i ≤ x i ∧ x i ≤ lo i + (R : ℤ))
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, (sep : ℤ) ≤ |x i - y i|)
    (hdiff : ∀ x ∈ S, ∀ y ∈ S, ∑ i, A i * ((x i-y i : ℤ) : ℚ) = 0) :
    (S.card : ℝ) ≤ (1 + (m : ℝ) * R / sep) ^ (m-1) := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨y, hy⟩ := hS
    apply hyperplane_packing S lo A (∑ i, A i * (y i : ℚ)) R sep hpos hA hbox hsep
    intro x hx
    have hh := hdiff x hx y hy
    simpa only [Int.cast_sub, mul_sub, sum_sub_distrib, sub_eq_zero] using hh
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, card_empty, Nat.cast_zero]
    positivity

theorem exists_normal_of_proper_span {m : ℕ} (U : Set (Fin m → ℚ)) (hu : Submodule.span ℚ U ≠ ⊤) :
    ∃ A : Fin m → ℚ, A ≠ 0 ∧ ∀ x ∈ U, ∑ i, A i * x i = 0 := by
  classical
  let W := Submodule.span ℚ U
  have hd : W.dualAnnihilator ≠ ⊥ := fun he => hu (Submodule.dualAnnihilator_eq_bot_iff.mp he)
  obtain ⟨φ, hφ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
  let A : Fin m → ℚ := fun i => φ (Pi.basisFun ℚ (Fin m) i)
  have hlin (v : Fin m → ℚ) : ∑ i, A i * v i = φ v := by
    have hh := congrArg φ ((Pi.basisFun ℚ (Fin m)).sum_repr v)
    simpa only [map_sum, Pi.basisFun_repr, map_smul, smul_eq_mul, A, mul_comm] using hh
  have hA : A ≠ 0 := by
    intro he
    apply hne
    apply LinearMap.ext
    intro v
    change φ v = 0
    rw [← hlin, he]
    simp
  refine ⟨A, hA, fun x hx => ?_⟩
  exact (hlin x).trans ((Submodule.mem_dualAnnihilator φ).mp hφ x (Submodule.subset_span hx))

theorem proper_span_packing {m : ℕ} (S : Finset (Fin m → ℤ)) (lo : Fin m → ℤ) (R sep : ℕ)
    (hpos : 0 < sep) (hbox : ∀ x ∈ S, ∀ i, lo i ≤ x i ∧ x i ≤ lo i + (R : ℤ))
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, (sep : ℤ) ≤ |x i - y i|)
    (hproper : Submodule.span ℚ ((fun (x : Fin m → ℤ) i => (x i : ℚ)) '' (S : Set _)) ≠ ⊤) :
    (S.card : ℝ) ≤ (1 + (m : ℝ) * R / sep) ^ (m-1) := by
  classical
  obtain ⟨A, hA, hzero⟩ := exists_normal_of_proper_span _ hproper
  apply hyperplane_packing S lo A 0 R sep hpos hA hbox hsep
  intro x hx
  exact hzero _ ⟨x, hx, rfl⟩

end MaynardHyperplane

namespace MaynardSpanning
open Finset Module
open scoped Classical

variable {m : ℕ} {G : Type*} [AddCommGroup G]

theorem center_for_vector (f : (Fin m → ℤ) →+ G) (v : Fin m → Fin m → ℤ) (R : ℕ)
    (hv : ∀ j, f (v j) = 0) (hi : LinearIndependent ℚ (fun j i => (v j i : ℚ)))
    (hbnd : ∀ j i, |v j i| ≤ (R : ℤ)) (x : Fin m → ℤ) :
    ∃ u : Fin m → ℤ, f u = f x ∧ ∀ i, |u i| ≤ ((m*R : ℕ) : ℤ) := by
  classical
  let b := basisOfPiSpaceOfLinearIndependent hi
  let xq : Fin m → ℚ := fun i => x i
  let a := b.equivFun xq
  let t : Fin m → ℤ := ∑ j : Fin m, ⌊a j⌋ • v j
  have ht : f t = 0 := by
    rw [show t = ∑ j : Fin m, ⌊a j⌋ • v j from rfl, map_sum]
    refine sum_eq_zero fun j _ => ?_
    rw [map_zsmul, hv, smul_zero]
  have hrepr (i : Fin m) : (∑ j : Fin m, a j * (v j i : ℚ)) = xq i := by
    have h := congrFun (b.sum_equivFun xq) i
    change (∑ j : Fin m, a j • b j) i = xq i at h
    simpa only [b, coe_basisOfPiSpaceOfLinearIndependent, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  refine ⟨x-t, by rw [map_sub, ht, sub_zero], fun i => ?_⟩
  have hfrac (j : Fin m) : |a j - (⌊a j⌋ : ℚ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one (a j)]
  have hc (j : Fin m) : (⌊a j⌋ • v j) i = ⌊a j⌋ * v j i := by
    change (⌊a j⌋ • (v j i : ℤ)) = _
    simp only [zsmul_eq_mul, Int.cast_id]
  have he : (((x-t) i : ℤ) : ℚ) = ∑ j : Fin m, (a j - (⌊a j⌋ : ℚ)) * (v j i : ℚ) := by
    simp only [Pi.sub_apply, t, Finset.sum_apply, hc,
      Int.cast_sub, Int.cast_sum, Int.cast_mul, sub_mul, Finset.sum_sub_distrib, hrepr, xq]
  have hB : |(((x-t) i : ℤ) : ℚ)| ≤ (m : ℚ)*R := by
    rw [he]
    calc
      _ ≤ ∑ j : Fin m, |(a j - (⌊a j⌋ : ℚ)) * (v j i : ℚ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, (R : ℚ) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        have hb : |(v j i : ℚ)| ≤ (R : ℚ) := by exact_mod_cast hbnd j i
        simpa only [one_mul] using mul_le_mul (hfrac j) hb (abs_nonneg _) zero_le_one
      _ = _ := by simp
  exact_mod_cast hB

theorem centered_section (f : (Fin m → ℤ) →+ G) (hs : Function.Surjective f)
    (v : Fin m → Fin m → ℤ) (R : ℕ) (hv : ∀ j, f (v j) = 0)
    (hi : LinearIndependent ℚ (fun j i => (v j i : ℚ))) (hbnd : ∀ j i, |v j i| ≤ (R : ℤ)) :
    ∃ u : G → (Fin m → ℤ), Function.RightInverse u f ∧ ∀ g i, |u g i| ≤ ((m*R : ℕ) : ℤ) := by
  have hex (g : G) : ∃ u : Fin m → ℤ, f u = g ∧ ∀ i, |u i| ≤ ((m*R : ℕ) : ℤ) := by
    obtain ⟨x,rfl⟩ := hs g
    exact center_for_vector f v R hv hi hbnd x
  choose u hrep hbound using hex
  exact ⟨u,hrep,hbound⟩

theorem bounded_section (f : (Fin m → ℤ) →+ G) (hs : Function.Surjective f)
    (v : Fin m → Fin m → ℤ) (R : ℕ) (hv : ∀ j, f (v j) = 0)
    (hi : LinearIndependent ℚ (fun j i => (v j i : ℚ))) (hbnd : ∀ j i, |v j i| ≤ (R : ℤ)) :
    ∃ u : G → (Fin m → ℤ), Function.RightInverse u f ∧
      ∀ g i, 0 ≤ u g i ∧ u g i ≤ ((2*m*R : ℕ) : ℤ) := by
  obtain ⟨c,hc,hcb⟩ := centered_section f hs v R hv hi hbnd
  let offset : Fin m → ℤ := fun _ => (m*R : ℕ)
  refine ⟨fun g => c (g-f offset) + offset, ?_, ?_⟩
  · intro g
    rw [map_add, hc, sub_add_cancel]
  · intro g i
    have h := abs_le.mp (hcb (g-f offset) i)
    change 0 ≤ c (g-f offset) i + ((m*R : ℕ) : ℤ) ∧ _
    change _ ∧ c (g-f offset) i + ((m*R : ℕ) : ℤ) ≤ ((2*m*R : ℕ) : ℤ)
    rw [Nat.mul_assoc 2 m R, two_mul, Nat.cast_add]
    omega

theorem bounded_section_quotient (L : AddSubgroup (Fin m → ℤ)) (v : Fin m → Fin m → ℤ) (R : ℕ)
    (hv : ∀ j, v j ∈ L) (hi : LinearIndependent ℚ (fun j i => (v j i : ℚ)))
    (hbnd : ∀ j i, |v j i| ≤ (R : ℤ)) :
    ∃ u : ((Fin m → ℤ) ⧸ L) → (Fin m → ℤ), Function.RightInverse u (QuotientAddGroup.mk' L) ∧
      ∀ g i, 0 ≤ u g i ∧ u g i ≤ ((2*m*R : ℕ) : ℤ) := by
  apply bounded_section (QuotientAddGroup.mk' L) (QuotientAddGroup.mk'_surjective L) v R _ hi hbnd
  exact fun j => (QuotientAddGroup.eq_zero_iff _).mpr (hv j)

end MaynardSpanning

namespace MaynardRadius

open Finset

abbrev ZVec (m : ℕ) := Fin m → ℤ
abbrev QVec (m : ℕ) := Fin m → ℚ

def ratVec {m : ℕ} (x : ZVec m) : QVec m := fun i => (x i : ℚ)

noncomputable def latticeBox {m : ℕ} (L : AddSubgroup (ZVec m)) (R : ℕ) :
    Finset (ZVec m) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin m => Icc (-(R:ℤ)) (R:ℤ))).filter (fun x => x ∈ L)

theorem mem_latticeBox {m R : ℕ} {L : AddSubgroup (ZVec m)} {x : ZVec m} :
    x ∈ latticeBox L R ↔ (∀ i, |x i| ≤ (R:ℤ)) ∧ x ∈ L := by
  classical
  change x ∈ (Fintype.piFinset (fun _ : Fin m => Icc (-(R:ℤ)) (R:ℤ))).filter _ ↔ _
  rw [mem_filter, Fintype.mem_piFinset]
  simp only [mem_Icc, abs_le]

private theorem card_quotient (m : ℕ) (L : AddSubgroup (ZVec m)) [Fintype (ZVec m ⧸ L)] :
    Fintype.card (ZVec m ⧸ L) = L.index := by rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]

def closedCube (m R : ℕ) : Finset (ZVec m) :=
  Fintype.piFinset fun _ => Icc (0:ℤ) (R:ℤ)

private theorem closedCube_card (m R : ℕ) : (closedCube m R).card = (R+1)^m := by
  have h : (Icc (0:ℤ) (R:ℤ)).card = R+1 := by rw [Int.card_Icc]; omega
  simp [closedCube, Fintype.card_piFinset, h]

theorem cube_le_index_times_box (m : ℕ) (L : AddSubgroup (ZVec m)) [Fintype (ZVec m ⧸ L)] (R : ℕ) :
    (R+1)^m ≤ L.index * (latticeBox L R).card := by
  classical
  let f := QuotientAddGroup.mk' L
  let Q := closedCube m R
  have hcoord {x : ZVec m} (hx : x ∈ Q) (i : Fin m) :
      0 ≤ x i ∧ x i ≤ (R:ℤ) := mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  have hf (q : ZVec m ⧸ L) : (Q.filter (fun x => f x=q)).card ≤ (latticeBox L R).card := by
    by_cases h : (Q.filter (fun x => f x=q)).Nonempty
    · obtain ⟨w,hw⟩ := h
      obtain ⟨hwQ,hwq⟩ := mem_filter.mp hw
      apply card_le_card_of_injOn (fun x : ZVec m => x-w)
      · intro x hx
        obtain ⟨hxQ,hxq⟩ := mem_filter.mp hx
        refine mem_latticeBox.mpr ⟨?_,QuotientAddGroup.eq_iff_sub_mem.mp (hxq.trans hwq.symm)⟩
        intro i
        obtain ⟨hx₀,hx₁⟩ := hcoord hxQ i
        obtain ⟨hw₀,hw₁⟩ := hcoord hwQ i
        change |x i-w i| ≤ _
        rw [abs_le]; omega
      · exact fun x _ y _ hh => sub_left_inj.mp hh
    · simp [not_nonempty_iff_eq_empty.mp h]
  calc
    _ = Q.card := (closedCube_card m R).symm
    _ = ∑ q : ZVec m ⧸ L, (Q.filter (fun x => f x=q)).card :=
      card_eq_sum_card_fiberwise fun x _ => mem_univ (f x)
    _ ≤ ∑ _q : ZVec m ⧸ L, (latticeBox L R).card := sum_le_sum fun q _ => hf q
    _ = _ := by simp [card_quotient m L]

def ShortLower {m : ℕ} (L : AddSubgroup (ZVec m)) (sep : ℕ) : Prop :=
  ∀ x ∈ L, x ≠ 0 → ∃ j, (sep : ℤ) ≤ |x j|

theorem short_pow_le_index {m sep : ℕ} (L : AddSubgroup (ZVec m)) [Fintype (ZVec m ⧸ L)]
    (hl : ShortLower L sep) : sep^m ≤ L.index := by
  classical
  let S : Finset (ZVec m) := Fintype.piFinset fun _ => Ico (0:ℤ) (sep:ℤ)
  have hc : S.card = sep^m := by
    have hI : (Ico (0:ℤ) (sep:ℤ)).card = sep := by rw [Int.card_Ico]; omega
    simp [S,Fintype.card_piFinset,hI]
  have hi : Set.InjOn (QuotientAddGroup.mk' L) (S : Set (ZVec m)) := by
    intro x hx y hy he
    by_contra hxy
    have hh : x-y ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp he
    obtain ⟨j,hj⟩ := hl _ hh (sub_ne_zero.mpr hxy)
    have hxj := mem_Ico.mp (Fintype.mem_piFinset.mp hx j)
    have hyj := mem_Ico.mp (Fintype.mem_piFinset.mp hy j)
    change (sep : ℤ) ≤ |x j-y j| at hj
    exact hj.not_gt (abs_lt.mpr (by omega))
  calc
    _ = S.card := hc.symm
    _ ≤ (univ : Finset (ZVec m ⧸ L)).card :=
      card_le_card_of_injOn (QuotientAddGroup.mk' L) (fun _ _ => mem_univ _) hi
    _ = _ := (Finset.card_univ).trans (card_quotient m L)

noncomputable def uniformRadius (m h sep : ℕ) : ℕ :=
  ⌈((2*(m:ℝ)+1)^(m-1) * (h:ℝ)) / (sep:ℝ)^(m-1)⌉₊

private theorem scale_le_ratio {m h sep : ℕ} (hm : 0 < m) (hsepPos : 0 < sep)
    (hh : sep ^ m ≤ h) : (sep : ℝ) ≤ (h:ℝ)/(sep:ℝ)^(m-1) := by
  apply (le_div_iff₀ (pow_pos (by exact_mod_cast hsepPos) _)).mpr
  rw [← pow_succ', Nat.sub_add_cancel hm]
  exact_mod_cast hh

theorem radius_upper {m h sep : ℕ} (hm : 0 < m) (hsepPos : 0 < sep) (hh : sep^m ≤ h) :
    (uniformRadius m h sep : ℝ) ≤
      ((2*(m:ℝ)+1)^(m-1)+1) * (h:ℝ)/(sep:ℝ)^(m-1) := by
  have hlo := scale_le_ratio hm hsepPos hh
  have hratio : 1 ≤ (h:ℝ)/(sep:ℝ)^(m-1) := (show (1:ℝ) ≤ sep by exact_mod_cast hsepPos).trans hlo
  have hv := (Nat.ceil_lt_add_one (show 0 ≤ ((2*(m:ℝ)+1)^(m-1)*(h:ℝ))/(sep:ℝ)^(m-1) by positivity)).le
  change ((⌈_⌉₊ : ℕ) : ℝ) ≤ _
  apply hv.trans
  rw [add_mul, one_mul, add_div]
  linarith

theorem radius_packing_threshold {m h sep : ℕ} (hm : 0 < m) (hsepPos : 0 < sep) (hh : sep^m ≤ h) :
    let R := uniformRadius m h sep
    (h:ℝ)*(1+(m:ℝ)*((2*R:ℕ):ℝ)/(sep:ℝ))^(m-1) < ((R:ℝ)+1)^m := by
  intro R
  let K : ℝ := (2*(m:ℝ)+1)^(m-1)
  have hk : 1 ≤ K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  have hsepPosR : 0 < (sep : ℝ) := by exact_mod_cast hsepPos
  have hd : 0 < (sep : ℝ)^(m-1) := pow_pos hsepPosR _
  have hceil : K * h/(sep:ℝ)^(m-1) ≤ (R:ℝ) := Nat.le_ceil _
  have hr : (sep : ℝ) ≤ R := (scale_le_ratio hm hsepPos hh).trans (le_trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg h) hk) hd.le) hceil)
  have hbase : 1+(m:ℝ)*((2*R:ℕ):ℝ)/(sep:ℝ) ≤ (2*(m:ℝ)+1)*(R:ℝ)/(sep:ℝ) := by
    have hfit : (1:ℝ) ≤ (R:ℝ)/(sep:ℝ) := (one_le_div hsepPosR).mpr hr
    push_cast
    calc
      _ ≤ (R:ℝ)/(sep:ℝ)+(m:ℝ)*(2*(R:ℝ))/(sep:ℝ) := add_le_add_left hfit _
      _ = _ := by ring
  calc
    _ ≤ (h:ℝ)*((2*(m:ℝ)+1)*(R:ℝ)/(sep:ℝ))^(m-1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (Nat.cast_nonneg h)
    _ = (K*h/(sep:ℝ)^(m-1))*(R:ℝ)^(m-1) := by dsimp [K]; rw [div_pow,mul_pow]; ring
    _ ≤ (R:ℝ)*(R:ℝ)^(m-1) := mul_le_mul_of_nonneg_right hceil (by positivity)
    _ = (R:ℝ)^m := by rw [← pow_succ', Nat.sub_add_cancel hm]
    _ < _ := pow_lt_pow_left₀ (by linarith) (Nat.cast_nonneg _) hm.ne'

theorem independent_vectors_of_span {m R : ℕ} (L : AddSubgroup (ZVec m))
    (hspan : Submodule.span ℚ (ratVec '' (latticeBox L R : Set (ZVec m))) = ⊤) :
    ∃ v : Fin m → ZVec m, (∀ i, v i ∈ L ∧ ∀ j, |v i j| ≤ (R:ℤ)) ∧
      Submodule.span ℚ (Set.range (fun i => ratVec (v i))) = ⊤ ∧
      LinearIndependent ℚ (fun i => ratVec (v i)) := by
  classical
  let S := ratVec '' (latticeBox L R : Set (ZVec m))
  have hb := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  have hdim : Module.finrank ℚ (Submodule.span ℚ S) = m := by
    rw [show Submodule.span ℚ S = ⊤ from hspan]
    simp [QVec,Module.finrank_fintype_fun_eq_card]
  rw [hdim] at hb
  obtain ⟨f,hf,hfs,hfi⟩ := hb
  choose v hv hvi using hf
  have heq : (fun i => ratVec (v i)) = f := funext hvi
  refine ⟨v, fun i => ?_, ?_, ?_⟩
  · obtain ⟨hcoords,hL⟩ := mem_latticeBox.mp (hv i)
    exact ⟨hL,hcoords⟩
  · rw [heq]; exact hfs.trans hspan
  · rwa [heq]

theorem lattice_span_at_radius (m : ℕ) (hm : 0 < m) (L : AddSubgroup (ZVec m))
    [Fintype (ZVec m ⧸ L)] (sep : ℕ) (hsepPos : 0 < sep) (hl : ShortLower L sep) :
    let R := uniformRadius m L.index sep
    Submodule.span ℚ (ratVec '' (latticeBox L R : Set (ZVec m))) = ⊤ := by
  classical
  intro R
  by_contra hproper
  have hb (x : ZVec m) (hx : x ∈ latticeBox L R) (i : Fin m) :
      -(R:ℤ) ≤ x i ∧ x i ≤ -(R:ℤ) + ((2*R:ℕ):ℤ) := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp ((mem_latticeBox.mp hx).1 i)
    exact ⟨hlo,by push_cast; omega⟩
  have hsep (x : ZVec m) (hx : x ∈ latticeBox L R) (y : ZVec m) (hy : y ∈ latticeBox L R)
      (hxy : x ≠ y) : ∃ i : Fin m, (sep:ℤ) ≤ |x i-y i| :=
    hl (x-y) (L.sub_mem (mem_latticeBox.mp hx).2 (mem_latticeBox.mp hy).2) (sub_ne_zero.mpr hxy)
  have hupper := MaynardHyperplane.proper_span_packing (latticeBox L R) (fun _ => -(R:ℤ))
    (2*R) sep hsepPos hb hsep hproper
  have hlow : ((R:ℝ)+1)^m ≤ (L.index:ℝ)*((latticeBox L R).card : ℝ) := by
    exact_mod_cast cube_le_index_times_box m L R
  exact (radius_packing_threshold hm hsepPos (short_pow_le_index L hl)).not_ge
    (hlow.trans (mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg _)))

theorem radius_basis (m : ℕ) (hm : 0 < m) (L : AddSubgroup (ZVec m))
    [Fintype (ZVec m ⧸ L)] (sep : ℕ) (hsepPos : 0 < sep) (hl : ShortLower L sep) :
    let R := uniformRadius m L.index sep
    ∃ v : Fin m → ZVec m, (∀ i, v i ∈ L ∧ ∀ j, |v i j| ≤ (R:ℤ)) ∧
      Submodule.span ℚ (Set.range (fun i => ratVec (v i))) = ⊤ ∧
      LinearIndependent ℚ (fun i => ratVec (v i)) := by
  exact independent_vectors_of_span L (lattice_span_at_radius m hm L sep hsepPos hl)

theorem radius_section (m : ℕ) (hm : 0 < m) (L : AddSubgroup (ZVec m))
    [Fintype (ZVec m ⧸ L)] (sep : ℕ) (hsep : 0 < sep) (hl : ShortLower L sep) :
    let R := uniformRadius m L.index sep
    ∃ u : (ZVec m ⧸ L) → ZVec m, Function.RightInverse u (QuotientAddGroup.mk' L) ∧
      ∀ g i, 0 ≤ u g i ∧ u g i ≤ ((2*m*R : ℕ):ℤ) := by
  intro R
  obtain ⟨v,hv,_,hi⟩ := radius_basis m hm L sep hsep hl
  exact MaynardSpanning.bounded_section_quotient L v R (fun i => (hv i).1)
    hi (fun i => (hv i).2)

theorem radius_section_quantitative (m : ℕ) (hm : 0 < m) (L : AddSubgroup (ZVec m))
    [Fintype (ZVec m ⧸ L)] (sep : ℕ) (hsep : 0 < sep) (hl : ShortLower L sep) :
    ∃ u : (ZVec m ⧸ L) → ZVec m, Function.RightInverse u (QuotientAddGroup.mk' L) ∧
      ∀ g i, 0 ≤ u g i ∧ (u g i : ℝ) ≤
        (2*(m:ℝ))*(((2*(m:ℝ)+1)^(m-1)+1)*(L.index:ℝ)/(sep:ℝ)^(m-1)) := by
  let R := uniformRadius m L.index sep
  obtain ⟨u,hu,hcoords⟩ := radius_section m hm L sep hsep hl
  have hR := radius_upper hm hsep (short_pow_le_index L hl)
  refine ⟨u,hu,fun g i => ⟨(hcoords g i).1,?_⟩⟩
  have hcoord : (u g i : ℝ) ≤ (2*(m:ℝ))*(R:ℝ) := by exact_mod_cast (hcoords g i).2
  exact hcoord.trans (mul_le_mul_of_nonneg_left hR (by positivity))

end MaynardRadius

namespace MaynardBoxDiscrepancy

open Finset IncompleteNormTypeI

private theorem upper_box {m W X : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (f : (Fin m → ℤ) →+ G) (u : G → (Fin m → ℤ)) (hu : Function.RightInverse u f)
    (hbnd : ∀ g i, 0 ≤ u g i ∧ u g i ≤ (W : ℤ)) (b : Fin m → ℤ) (a : G) :
    (latticeFiber f a b X).card * Fintype.card G ≤ (X+W)^m := by
  classical
  let S := latticeFiber f a b X
  let pack := fun z : (Fin m → ℤ) × G => z.1 + u z.2
  have h : (S ×ˢ (univ : Finset G)).card ≤ (coeffBox b (X+W)).card := by
    apply card_le_card_of_injOn pack
    · intro z hz
      obtain ⟨hx,_⟩ := mem_product.mp hz
      obtain ⟨hB,_⟩ := mem_latticeFiber.mp hx
      apply mem_coeffBox.mpr
      intro i
      have hi := mem_coeffBox.mp hB i
      have hj := hbnd z.2 i
      change b i ≤ z.1 i + u z.2 i ∧ z.1 i + u z.2 i < b i + ((X+W : ℕ) : ℤ)
      omega
    · rintro ⟨v,g⟩ hv ⟨w,j⟩ hw he
      have hvf : f v=a := (mem_latticeFiber.mp (mem_product.mp hv).1).2
      have hwf : f w=a := (mem_latticeFiber.mp (mem_product.mp hw).1).2
      change v + u g = w + u j at he
      have hg := congrArg f he
      simp only [map_add,hvf,hwf,hu g,hu j,add_right_inj] at hg
      subst j
      exact Prod.ext (add_right_cancel he) rfl
  simpa only [card_coeffBox,card_product,card_univ,S] using h

theorem boundary_all_sides {m W X : ℕ} (hm : 0 < m) {G : Type*} [AddCommGroup G] [Fintype G]
    (f : (Fin m → ℤ) →+ G) (u : G → (Fin m → ℤ)) (hu : Function.RightInverse u f)
    (hbnd : ∀ g i, 0 ≤ u g i ∧ u g i ≤ (W : ℤ)) (b : Fin m → ℤ) (a : G) :
    |((latticeFiber f a b X).card : ℝ) * (Fintype.card G : ℝ) - (X : ℝ)^m| ≤
      (W : ℝ)*m*((X : ℝ)+W)^(m-1) := by
  by_cases h : W≤X
  · exact boundary_error f u hu hbnd b a h
  have hx : (X:ℝ) ≤ W := by exact_mod_cast (by omega : X≤W)
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have ha : 0 ≤ (X:ℝ) := Nat.cast_nonneg _
  have hb : 0 ≤ (W:ℝ) := Nat.cast_nonneg _
  have hplus : (X:ℝ) ≤ X+W := by linarith
  have hdiff := abs_pow_sub_pow_le ((X:ℝ)+W) (X:ℝ) m
  simp only [add_sub_cancel_left,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg (add_nonneg ha hb),
    max_eq_left hplus] at hdiff
  have htop : ((latticeFiber f a b X).card : ℝ)*(Fintype.card G : ℝ) ≤ ((X:ℝ)+W)^m :=
    by exact_mod_cast upper_box f u hu hbnd b a
  have hlow : (X:ℝ)^m ≤ (W:ℝ)*m*((X:ℝ)+W)^(m-1) := by
    calc
      _ = (X:ℝ)*(X:ℝ)^(m-1) := by rw [←pow_succ',Nat.sub_add_cancel hm]
      _ ≤ ((W:ℝ)*m)*((X:ℝ)+W)^(m-1) := mul_le_mul
        (hx.trans (le_mul_of_one_le_right hb hm1)) (pow_le_pow_left₀ ha hplus _) (by positivity) (by positivity)
  apply abs_le.mpr
  constructor
  · linarith only [hlow,show 0 ≤ ((latticeFiber f a b X).card : ℝ)*(Fintype.card G : ℝ) by positivity]
  · linarith only [htop,hdiff,le_abs_self (((X:ℝ)+W)^m-(X:ℝ)^m)]

private def radiusConstant (m : ℕ) : ℝ := (2*(m:ℝ)+1)^(m-1)+1

noncomputable def boxConstant (m : ℕ) : ℝ :=
  2*(m:ℝ)^2 * radiusConstant m * (1+2*(m:ℝ))^(m-1) + (m:ℝ)^(m-1) + radiusConstant m + 1

private theorem radiusConstant_nonneg (m : ℕ) : 0 ≤ radiusConstant m := by
  unfold radiusConstant; positivity

theorem boxConstant_pos (m : ℕ) : 0 < boxConstant m := by
  unfold boxConstant
  have hr := radiusConstant_nonneg m
  positivity

private theorem dense_numeric {m : ℕ} {x w h l c M : ℝ} (hx : 0≤x) (hl : 0<l) (hh : 0<h)
    (hc : 0≤c) (hw : 0≤w) (hwx : w≤2*m*x) (hwh : w≤2*m*c*h/l^(m-1))
    (herr : |M*h-x^m| ≤ w*m*(x+w)^(m-1)) :
    |M-x^m/h| ≤ (2*(m:ℝ)^2*c*(1+2*(m:ℝ))^(m-1))*(1+x/l)^(m-1) := by
  rw [sub_div' hh.ne',abs_div,abs_of_pos hh,div_le_iff₀ hh]
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hb : x+w ≤ (1+2*(m:ℝ))*x := by linarith only [hwx]
  calc
    _ ≤ _ := herr
    _ ≤ (2*m*c*h/l^(m-1)) * m * (((1+2*(m:ℝ))*x)^(m-1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hwh hm) (pow_le_pow_left₀ (add_nonneg hx hw) hb _)
        (by positivity) (by positivity)
    _ = (2*(m:ℝ)^2*c*(1+2*(m:ℝ))^(m-1))*(x/l)^(m-1)*h := by rw [mul_pow,div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hx hl.le) (by linarith : x/l≤1+x/l) _) (by positivity)) hh.le

private theorem thin_numeric {m : ℕ} (hm : 0 < m) {x h l c M : ℝ} (hx : 0≤x) (hl : 0<l) (hh : 0<h)
    (hc : 0≤c) (hM : 0≤M) (hsmall : x≤c*h/l^(m-1)) (hcount : M≤(1+(m:ℝ)*x/l)^(m-1)) :
    |M-x^m/h| ≤ ((m:ℝ)^(m-1)+c)*(1+x/l)^(m-1) := by
  have hm1 : 1≤(m:ℝ) := by exact_mod_cast hm
  have hbase : (x/l)^(m-1) ≤ (1+x/l)^(m-1) :=
    pow_le_pow_left₀ (div_nonneg hx hl.le) (by linarith) _
  have hmain : x^m/h ≤ c*(1+x/l)^(m-1) := by
    apply (div_le_iff₀ hh).mpr
    calc
      _ = x*x^(m-1) := by rw [←pow_succ',Nat.sub_add_cancel hm]
      _ ≤ (c*h/l^(m-1))*x^(m-1) := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hx _)
      _ = c*(x/l)^(m-1)*h := by rw [div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase hc) hh.le
  have haug : M ≤ (m:ℝ)^(m-1)*(1+x/l)^(m-1) := by
    rw [←mul_pow]
    apply hcount.trans
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ (m:ℝ)+(m:ℝ)*x/l := by linarith only [hm1]
      _ = _ := by ring
  rw [add_mul]
  exact abs_le.mpr ⟨by linarith only [hmain,hM,show 0≤(m:ℝ)^(m-1)*(1+x/l)^(m-1) by positivity],
    by linarith only [haug,show 0≤x^m/h by positivity,show 0≤c*(1+x/l)^(m-1) by positivity]⟩

set_option maxHeartbeats 1000000 in
theorem lattice_discrepancy {m X sep : ℕ} (hm : 0 < m) (hsep : 0 < sep)
    (L : AddSubgroup (Fin m → ℤ)) [Fintype ((Fin m → ℤ) ⧸ L)] (hl : MaynardRadius.ShortLower L sep)
    (b : Fin m → ℤ) (a : (Fin m → ℤ) ⧸ L) :
    |((latticeFiber (QuotientAddGroup.mk' L) a b X).card : ℝ) - (X:ℝ)^m/L.index| ≤
      boxConstant m * (1+(X:ℝ)/sep)^(m-1) := by
  classical
  let R := MaynardRadius.uniformRadius m L.index sep
  let S := latticeFiber (QuotientAddGroup.mk' L) a b X
  let V := (1+(X:ℝ)/sep)^(m-1)
  have hi : Fintype.card ((Fin m → ℤ) ⧸ L) = L.index := by
    rw [AddSubgroup.index_eq_card,Nat.card_eq_fintype_card]
  have hh : 0 < (L.index:ℝ) := by rw [←hi]; exact_mod_cast Fintype.card_pos
  have hsepR : 0 < (sep:ℝ) := by exact_mod_cast hsep
  have hx : 0 ≤ (X:ℝ) := Nat.cast_nonneg _
  have hC := radiusConstant_nonneg m
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hR : (R:ℝ) ≤ radiusConstant m * (L.index:ℝ)/(sep:ℝ)^(m-1) :=
    MaynardRadius.radius_upper hm hsep (MaynardRadius.short_pow_le_index L hl)
  have spanR : Submodule.span ℚ ((@MaynardRadius.ratVec m) '' (MaynardRadius.latticeBox L R : Set (Fin m → ℤ))) = ⊤ :=
    MaynardRadius.lattice_span_at_radius m hm L sep hsep hl
  by_cases spanX : Submodule.span ℚ ((@MaynardRadius.ratVec m) '' (MaynardRadius.latticeBox L X : Set (Fin m → ℤ))) = ⊤
  · let T := min X R
    have hT : Submodule.span ℚ ((@MaynardRadius.ratVec m) '' (MaynardRadius.latticeBox L T : Set (Fin m → ℤ))) = ⊤ := by
      rcases le_total X R with h | h
      · simpa only [T,min_eq_left h] using spanX
      · simpa only [T,min_eq_right h] using spanR
    obtain ⟨v,hv,_,hli⟩ := MaynardRadius.independent_vectors_of_span L hT
    obtain ⟨u,hu,hbnd⟩ := MaynardSpanning.bounded_section_quotient L v T (fun i => (hv i).1) hli (fun i => (hv i).2)
    have hbD := boundary_all_sides (X := X) hm (QuotientAddGroup.mk' L) u hu hbnd b a
    rw [hi] at hbD
    let W := 2*m*T
    have hWpos : 0 ≤ (W:ℝ) := Nat.cast_nonneg _
    have hwx : (W : ℝ) ≤ 2*(m:ℝ)*X := by
      have ht : (T : ℝ) ≤ X := by exact_mod_cast min_le_left X R
      dsimp only [W]; push_cast; exact mul_le_mul_of_nonneg_left ht (by positivity)
    have hwh : (W : ℝ) ≤ 2*(m:ℝ)*radiusConstant m*L.index/(sep:ℝ)^(m-1) := by
      have ht : (T : ℝ) ≤ R := by exact_mod_cast min_le_right X R
      calc
        _ = 2*(m:ℝ)*T := by dsimp [W]; push_cast; ring
        _ ≤ (2*m)*(radiusConstant m*(L.index:ℝ)/(sep:ℝ)^(m-1)) :=
          mul_le_mul_of_nonneg_left (ht.trans hR) (by positivity)
        _ = _ := by ring
    apply (dense_numeric hx hsepR hh hC hWpos hwx hwh hbD).trans
    apply mul_le_mul_of_nonneg_right _ hV
    unfold boxConstant
    linarith only [hC,show 0 ≤ (m:ℝ)^(m-1) by positivity]
  · have hxR : X < R := by
      by_contra! hnot
      have hsub : (MaynardRadius.latticeBox L R : Set (Fin m → ℤ)) ⊆ MaynardRadius.latticeBox L X := by
        intro x hx
        obtain ⟨H,hL⟩ := MaynardRadius.mem_latticeBox.mp hx
        exact MaynardRadius.mem_latticeBox.mpr ⟨fun i => (H i).trans (by exact_mod_cast hnot),hL⟩
      have hh' := Submodule.span_mono (R := ℚ) (Set.image_mono (f := @MaynardRadius.ratVec m) hsub)
      rw [spanR] at hh'
      exact spanX (top_unique hh')
    obtain ⟨A,hA,hzero⟩ := MaynardHyperplane.exists_normal_of_proper_span _ spanX
    have inside (x : Fin m → ℤ) (hx : x ∈ S) := mem_coeffBox.mp (mem_latticeFiber.mp hx).1
    have translates (x : Fin m → ℤ) (hx : x ∈ S) (y : Fin m → ℤ) (hy : y ∈ S) : x-y ∈ L := by
      apply QuotientAddGroup.eq_iff_sub_mem.mp
      exact (mem_latticeFiber.mp hx).2.trans (mem_latticeFiber.mp hy).2.symm
    have hbnd (x : Fin m → ℤ) (hx : x ∈ S) (y : Fin m → ℤ) (hy : y ∈ S) (i : Fin m) :
        |x i - y i| ≤ (X:ℤ) := by
      have h₁ := inside x hx i
      have h₂ := inside y hy i
      exact abs_le.mpr (by omega)
    have hp : (S.card : ℝ) ≤ (1+(m:ℝ)*X/sep)^(m-1) := by
      apply MaynardHyperplane.difference_packing S b A X sep hsep hA
      · exact fun x hx i => ⟨(inside x hx i).1,(inside x hx i).2.le⟩
      · intro x hx y hy hxy
        exact hl _ (translates x hx y hy) (sub_ne_zero.mpr hxy)
      · intro x hx y hy
        have hd : x-y ∈ MaynardRadius.latticeBox L X :=
          MaynardRadius.mem_latticeBox.mpr ⟨hbnd x hx y hy,translates x hx y hy⟩
        exact hzero _ ⟨x-y,hd,rfl⟩
    have hsmall := (show (X:ℝ) ≤ R by exact_mod_cast hxR.le).trans hR
    apply (thin_numeric hm hx hsepR hh hC (Nat.cast_nonneg S.card) hsmall hp).trans
    apply mul_le_mul_of_nonneg_right _ hV
    unfold boxConstant
    have hg : 0 ≤ 2*(m:ℝ)^2*radiusConstant m*(1+2*(m:ℝ))^(m-1) := by positivity
    linarith only [hg]

theorem hom_fiber_discrepancy {G : Type*} [AddCommGroup G] {m X sep : ℕ} (hm : 0 < m)
    (hsep : 0 < sep) (f : (Fin m → ℤ) →+ G) [Finite f.range] (hl : MaynardRadius.ShortLower f.ker sep)
    (b x₀ : Fin m → ℤ) :
    |((latticeFiber f (f x₀) b X).card : ℝ) - (X:ℝ)^m/f.ker.index| ≤
      boxConstant m * (1+(X:ℝ)/sep)^(m-1) := by
  classical
  let _ : Finite ((Fin m → ℤ) ⧸ f.ker) := Finite.of_equiv f.range (QuotientAddGroup.quotientKerEquivRange f).symm.toEquiv
  let _ := Fintype.ofFinite ((Fin m → ℤ) ⧸ f.ker)
  let π := QuotientAddGroup.mk' f.ker
  have heq : latticeFiber f (f x₀) b X = latticeFiber π (π x₀) b X := by
    ext x
    simp only [mem_latticeFiber]
    apply and_congr_right
    intro _
    have hEq : π x = π x₀ ↔ x-x₀ ∈ f.ker := QuotientAddGroup.eq_iff_sub_mem
    rw [hEq]
    change f x = f x₀ ↔ f (x-x₀) = 0
    rw [map_sub,sub_eq_zero]
  rw [heq]
  exact lattice_discrepancy hm hsep f.ker hl b (π x₀)

end MaynardBoxDiscrepancy
