import Mathlib
-- Adapted from KcDeviationProgressionSqrtSavingV2 RankPacking, BohrModel and ProgressionLine.
open Finset
open scoped Pointwise
namespace Ms18Lift
noncomputable section
abbrev Lattice (s : ℕ) := Fin s → ℤ
section
variable (p : ℕ) [Fact p.Prime]
def pack {s r : ℕ} (u : Fin r → Lattice s)
    (t : Lattice s × (Fin r → Fin p)) : Lattice s :=
  fun k => (p:ℤ) * t.1 k + ∑ i, (t.2 i : ℤ) * u i k

theorem pack_injective {s r : ℕ} (u : Fin r → Lattice s)
    (ind : LinearIndependent (ZMod p) (fun i k => (u i k : ZMod p)))  :
    Function.Injective (pack p u) := by
  have hp := (Fact.out : p.Prime).pos
  rintro ⟨b,e⟩ ⟨b',e'⟩ eq
  have rel (k) : (p:ℤ) ∣ ∑ i, ((e i:ℤ)-(e' i:ℤ)) * u i k := by
    refine ⟨b' k-b k,?_⟩
    have hk := congrFun eq k
    simp only [pack] at hk
    simp_rw [sub_mul, sum_sub_distrib]
    linarith
  have hz : ∑ i, (((e i:ℤ)-(e' i:ℤ)) : ZMod p) • (fun k => (u i k : ZMod p)) = 0 := by
    ext k
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (rel k)
  have dg : e=e' := by
    funext i
    have he := Fintype.linearIndependent_iff.mp ind _ hz i
    push_cast at he
    have ht := congrArg ZMod.val (sub_eq_zero.mp he)
    rw [ZMod.val_natCast_of_lt (e i).isLt,ZMod.val_natCast_of_lt (e' i).isLt] at ht
    exact Fin.ext ht
  subst e'
  have hb : b=b' := by
    funext k
    have hk := congrFun eq k
    simp only [pack,add_left_inj] at hk
    exact mul_left_cancel₀ (by positivity : (p:ℤ) ≠ 0) hk
  rw [hb]

theorem packing_lower {s r : ℕ} (u : Fin r → Lattice s)
    (ind : LinearIndependent (ZMod p) (fun i k => (u i k : ZMod p)))
    (B : Finset (Lattice s)) (F : Finset ℤ) (π : Lattice s → ℤ)
    (hmem : ∀ b ∈ B, ∀ e, π (pack p u (b,e)) ∈ F)
    (hbox : Set.InjOn π ((pack p u) '' (↑(B ×ˢ (univ : Finset (Fin r → Fin p))) : Set _))) :
    B.card * p^r ≤ F.card := by
  classical
  have hh := Finset.card_le_card_of_injOn (s := B ×ˢ (univ : Finset (Fin r → Fin p)))
    (t := F) (fun t => π (pack p u t))
    (fun p hp => hmem p.1 (mem_product.mp hp).1 p.2)
    (fun t hp q hq he => pack_injective p u ind (hbox ⟨t,hp,rfl⟩ ⟨q,hq,rfl⟩ he))
  simpa using hh

theorem parity_span {s : ℕ} (B : Finset (Lattice s))
    (h : Submodule.span ℤ (↑B : Set (Lattice s)) = ⊤) :
    Submodule.span (ZMod p) (Set.range (fun b : B => fun k => ((b.val k : ℤ) : ZMod p))) = ⊤ := by
  classical
  let V := Submodule.span (ZMod p) (Set.range (fun b : B => fun k => ((b.val k : ℤ) : ZMod p)))
  have hh (x : Lattice s) : (fun k => (x k : ZMod p)) ∈ V := by
    have hx : x ∈ Submodule.span ℤ (↑B : Set (Lattice s)) := by rw [h]; trivial
    refine Submodule.span_induction (p := fun x _ => (fun k => (x k : ZMod p)) ∈ V) ?_ ?_ ?_ ?_ hx
    · intro x hx; exact Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
    · convert V.zero_mem using 1; ext k; simp
    · intro x y _ _ hx hy
      convert V.add_mem hx hy using 1; ext k; simp
    · intro a x _ hx
      convert V.smul_mem (a : ZMod p) hx using 1; ext k; simp
  apply top_unique
  intro v _
  simpa using hh (fun k => ((v k).val : ℤ))

theorem independent_thin_columns {s r : ℕ} (hrs : r ≤ s) (B : Finset (Lattice s))
    (h : Submodule.span ℤ (↑B : Set (Lattice s)) = ⊤) :
    ∃ u : Fin r → Lattice s, (∀ i, u i ∈ B) ∧
      LinearIndependent (ZMod p) (fun i k => (u i k : ZMod p)) := by
  classical
  let v := fun b : B => fun k => ((b.val k : ℤ) : ZMod p)
  obtain ⟨I,a,hin,hsp,hli⟩ := exists_linearIndependent' (ZMod p) v
  let : Finite I := Finite.of_injective a hin
  let := Fintype.ofFinite I
  have htop : Submodule.span (ZMod p) (Set.range (v ∘ a)) = ⊤ := hsp.trans (parity_span p B h)
  have hcard : Fintype.card I = s := by
    rw [← Module.finrank_eq_card_basis (Module.Basis.mk hli htop.ge)]
    simp
  let e := (Fin.castLEEmb hrs).trans (Fintype.equivFinOfCardEq hcard).symm.toEmbedding
  exact ⟨fun i => (a (e i)).val, fun i => (a (e i)).property, hli.comp e e.injective⟩

theorem rank_of_phase_growth {s : ℕ} {r : ℕ} (h : r ≤ s) {Γ : Type*} (B : Finset (Lattice s))
    (F : Finset ℤ) (π : Lattice s → ℤ) (phase : Γ → Lattice s →+ ℝ)
    {ε R : ℝ} (_hε : 0 ≤ ε)
    (hgen : Submodule.span ℤ (↑B : Set (Lattice s)) = ⊤)
    (hthin : ∀ b ∈ B, ∀ ξ, |phase ξ b| ≤ ε)
    (hwidth : ((p:ℝ) + r*((p:ℝ)-1))*ε ≤ R)
    (hF : ∀ x, (∀ ξ, |phase ξ x| ≤ R) → π x ∈ F)
    (hinj : Set.InjOn π {x | ∀ ξ, |phase ξ x| ≤ R})
    : B.card * p^r ≤ F.card := by
  classical
  obtain ⟨u,hu,hli⟩ := independent_thin_columns p h B hgen
  have hph (b) (hb : b ∈ B) (e : Fin r → Fin p) (ξ) :
      |phase ξ (pack p u (b,e))| ≤ R := by
    let w := phase ξ
    have heq : pack p u (b,e) = ((p:ℤ)) • b + ∑ i, (e i : ℤ) • u i := by
      ext k
      simp [pack, Finset.sum_apply, zsmul_eq_mul]
    rw [heq, map_add, map_sum, map_zsmul]
    simp_rw [map_zsmul, zsmul_eq_mul, Int.cast_natCast]
    have hterm (i : Fin r) : |((e i : ℕ):ℝ) * w (u i)| ≤ ((p:ℝ)-1) * ε := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((e i : ℕ):ℝ))]
      exact mul_le_mul (by rw [le_sub_iff_add_le]; exact_mod_cast (e i).isLt) (hthin _ (hu i) ξ) (abs_nonneg _) (by have := (Fact.out : p.Prime).one_le; exact sub_nonneg.mpr (by exact_mod_cast this))
    have hsum := (Finset.abs_sum_le_sum_abs (fun i : Fin r => ((e i : ℕ):ℝ)*w (u i)) univ).trans
      (Finset.sum_le_sum (fun i _ => hterm i))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    have hb' : |(p:ℝ)*w b| ≤ (p:ℝ)*ε := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ))]
      exact mul_le_mul_of_nonneg_left (hthin b hb ξ) (by positivity)
    exact (abs_add_le _ _).trans <| (add_le_add hb' hsum).trans (by nlinarith)
  have hh := packing_lower p u hli B F π (fun b hb e => hF _ (hph b hb e))
    (hinj.mono (by rintro _ ⟨⟨b,e⟩,hp,rfl⟩; exact hph b (mem_product.mp hp).1 e))
  exact hh
end
def realPoint {r : ℕ} (p : Lattice r) : Fin r → ℝ := fun k => (p k : ℝ)
private def extend {s : ℕ} (f : Lattice s →+ ℝ) :
    (Fin s → ℝ) →ₗ[ℝ] ℝ := ∑ i, f (Pi.single i 1) • LinearMap.proj i

private lemma extend_on_lattice {s : ℕ} (f : Lattice s →+ ℝ) (x : Lattice s) :
    extend f (realPoint x) = f x := by
  classical
  have h (i : Fin s) : Pi.single i (x i) = x i • (Pi.single i (1:ℤ) : Fin s → ℤ) := by
    ext k
    by_cases he : i=k
    · subst k; simp [Pi.smul_apply]
    · simp [Pi.single_eq_of_ne (Ne.symm he),Pi.smul_apply]
  conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
  simp_rw [h, map_zsmul]
  simp [extend,LinearMap.sum_apply,realPoint,zsmul_eq_mul,mul_comm]


lemma cardSet {α : Type} (s : Set α) [Fintype s] : Fintype.card s = s.ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

theorem geometry (d : ℕ) (Q : Set (Fin d → ℝ)) (hc : Convex ℝ Q)
    (hs : ∀ x ∈ Q, -x ∈ Q) :
  let M : Set (Fin d → ℤ) := {m : Fin d → ℤ | (fun i => (m i : ℝ)) ∈ Q}
  M.Finite →
  M.Nonempty →
  ({z : Fin d → ℤ | ∃ x ∈ M, ∃ y ∈ M, z = x + y}.ncard ≤ 5 ^ d * M.ncard) ∧
  (∀ n : ℕ, 1 ≤ n → (1 + 2 * n) ^ d < M.ncard →
    ∃ x : Fin d → ℤ, x ≠ 0 ∧ ∀ k : ℕ, k ≤ n → (k : ℤ) • x ∈ M) := by
  classical
  intro M hf hn
  let := hf.fintype
  have mid {x y : Fin d → ℝ} (hx : x ∈ Q) (hy : y ∈ Q) :
      (1/2:ℝ) • x + (1/2:ℝ) • y ∈ Q :=
    hc hx hy (by norm_num) (by norm_num) (by norm_num)
  constructor
  · let D := {z : Fin d → ℤ | ∃ x ∈ M, ∃ y ∈ M, z = x + y}
    have hd : D.Finite := (hf.add hf).subset (by
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact ⟨x,hx,y,hy,rfl⟩)
    let := hd.fintype
    obtain ⟨a,ha⟩ := hn
    let : Nonempty D := ⟨⟨a+a,a,ha,a,ha,rfl⟩⟩
    let code (x : D) (i : Fin d) := (x.val i : ZMod 4)
    let o := Function.invFun code
    have rep (x : D) : code (o (code x)) = code x :=
      Function.invFun_eq ⟨x,rfl⟩
    have half (x : D) : (1/2:ℝ) • realPoint x.val ∈ Q := by
      obtain ⟨x,b,hb,c,hh,rfl⟩ := x
      convert mid (x := realPoint b) (y := realPoint c) hb hh using 1
      ext i
      simp [realPoint,mul_add]
    have decomp (x : D) : ∃ z : M, (4:ℤ) • z.val = x.val - (o (code x)).val := by
      have hh i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).mp (congrFun (rep x) i)
      choose z hz using hh
      have eq : (4:ℤ) • z = x.val - (o (code x)).val := funext fun i => (hz i).symm
      refine ⟨⟨z,?_⟩,eq⟩
      change realPoint z ∈ Q
      convert mid (half x) (hs _ (half (o (code x)))) using 1
      ext i
      have h : (x.val i : ℝ) - ((o (code x)).val i : ℝ) = 4 * (z i : ℝ) := by
        exact_mod_cast hz i
      simp [realPoint]
      linarith
    choose z hz using decomp
    have hi : Function.Injective (fun x : D => (code x,z x)) := by
      intro x y h
      obtain ⟨h1,h2⟩ := Prod.mk.inj h
      have hh := hz x
      rw [h1,h2,hz] at hh
      exact Subtype.ext (sub_left_inj.mp hh.symm)
    have h := Fintype.card_le_of_injective _ hi
    rw [cardSet D,Fintype.card_prod,cardSet M] at h
    simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 4 ≤ 5) d))
  · intro n hn' hsize
    let l := 1+2*n
    have hl : 0 < l := by unfold l; omega
    let : NeZero l := ⟨hl.ne'⟩
    obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun x : M => fun i => (x.val i : ZMod l))
      (by rw [cardSet M]; simpa [l] using hsize)
    have hv i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ l).mp (congrFun he i)
    choose z hz using hv
    have hnz : z ≠ 0 := by
      intro h
      apply hne
      ext i
      exact (sub_eq_zero.mp (by simpa [h] using hz i : y.val i - x.val i = 0)).symm
    refine ⟨z,hnz,?_⟩
    intro k hk
    have hlR : (0:ℝ) < l := by exact_mod_cast hl
    have hy : realPoint y.val ∈ Q := y.property
    have hx : realPoint x.val ∈ Q := x.property
    have h0 : (0 : Fin d → ℝ) ∈ Q := by
      simpa using mid hx (hs _ hx)
    have ht : (2*(k:ℝ)/l) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_one hlR).mpr (by exact_mod_cast (show 2*k ≤ l by unfold l; omega))⟩
    change realPoint ((k:ℤ) • z) ∈ Q
    convert hc.smul_mem_of_zero_mem h0 (mid hy (hs _ hx)) ht using 1
    ext i
    have hi : (y.val i : ℝ) - (x.val i : ℝ) = (l:ℝ) * (z i : ℝ) := by exact_mod_cast hz i
    simp [realPoint,Pi.smul_apply]
    field_simp
    nlinarith [congrArg (fun t : ℝ => k*t) hi]

variable {Γ : Type}
def remR (x : ℝ) := x - (round x : ℝ)
def liftR (ξ : Γ → ℝ) (z : ℤ) : ℤ × (Γ → ℝ) :=
  (z,fun i => remR (ξ i * z))

lemma canonical (ξ : Γ → ℝ) (S : Set ℤ) (v : ℤ × (Γ → ℝ))
    (hv : v ∈ Submodule.span ℤ (liftR ξ '' S))
    (hb : ∀ i, |v.2 i| ≤ 1/8) : v = liftR ξ v.1 := by
  have h (i : Γ) : ∃ m : ℤ, v.2 i = ξ i * v.1 - m := by
    refine Submodule.span_induction (p := fun w _ => ∃ m : ℤ, w.2 i = ξ i * w.1 - m)
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨z,_,rfl⟩
      exact ⟨round (ξ i * z),rfl⟩
    · exact ⟨0,by simp⟩
    · rintro x y _ _ ⟨a,ha⟩ ⟨b,hb'⟩
      exact ⟨a+b,by simp [ha,hb']; ring⟩
    · rintro a x _ ⟨b,hb'⟩
      exact ⟨a*b,by simp [zsmul_eq_mul,hb']; ring⟩
  refine Prod.ext rfl (funext fun i => ?_)
  obtain ⟨m,hm⟩ := h i
  have h1 := abs_le.mp (hb i)
  have hr : round (ξ i * v.1) = m := round_eq_iff.mpr ⟨by linarith,by linarith⟩
  exact hm.trans (by simp [liftR,remR,hr])
end
end Ms18Lift
open Ms18Lift


theorem Conjectures.Goldbach.Ms18ModpBohrLiftRankAndConvexLatticePacking : (letI := Classical.propDecidable;
(∀ (Γ : Type) (ξ : Γ → ℝ) (ε : ℝ),
  0 < ε → ε < (1 / 8 : ℝ) →
  let srem : ℝ → ℝ := fun t => t - ((round t : ℤ) : ℝ)
  let B : ℝ → Set ℤ := fun r => {z : ℤ | ∀ γ : Γ, |srem (ξ γ * (z : ℝ))| ≤ r}
  (B (1 / 8 : ℝ)).Finite →
  let L : ℤ → ℤ × (Γ → ℝ) := fun z => (z, fun γ => srem (ξ γ * (z : ℝ)))
  let Λ : Submodule ℤ (ℤ × (Γ → ℝ)) := Submodule.span ℤ (L '' B ε)
  (∃ d : ℕ, Nonempty (Λ ≃ₗ[ℤ] (Fin d → ℤ))) ∧
  (∀ (d : ℕ) (e : Λ ≃ₗ[ℤ] (Fin d → ℤ)),
    (∀ (p r : ℕ), p.Prime → r ≤ d →
      ((p : ℝ) + (r : ℝ) * ((p : ℝ) - 1)) * ε ≤ (1 / 8 : ℝ) →
      p ^ r * (B ε).ncard ≤ (B (1 / 8 : ℝ)).ncard) ∧
    (let ι : Λ → (Fin d → ℝ) := fun v i => ((e v i : ℤ) : ℝ)
     let Q : Set (Fin d → ℝ) :=
       convexHull ℝ (ι '' {v : Λ | (v : ℤ × (Γ → ℝ)) ∈ L '' B ε})
     let M : Set (Fin d → ℤ) := {m : Fin d → ℤ | (fun i => (m i : ℝ)) ∈ Q}
     let π : (Fin d → ℤ) → ℤ := fun m => (e.symm m : ℤ × (Γ → ℝ)).1
     Convex ℝ Q ∧
     (∀ x ∈ Q, -x ∈ Q) ∧
     Set.BijOn π M (B ε)))) ∧
(∀ (d : ℕ) (Q : Set (Fin d → ℝ)),
  Convex ℝ Q →
  (∀ x ∈ Q, -x ∈ Q) →
  let M : Set (Fin d → ℤ) := {m : Fin d → ℤ | (fun i => (m i : ℝ)) ∈ Q}
  M.Finite →
  M.Nonempty →
  ({z : Fin d → ℤ | ∃ x ∈ M, ∃ y ∈ M, z = x + y}.ncard ≤ 5 ^ d * M.ncard) ∧
  (∀ n : ℕ, 1 ≤ n → (1 + 2 * n) ^ d < M.ncard →
    ∃ x : Fin d → ℤ, x ≠ 0 ∧ ∀ k : ℕ, k ≤ n → (k : ℤ) • x ∈ M))) := by
  classical
  refine ⟨?_,geometry⟩
  intro Γ ξ ε hε hsmall srem B hf L Λ
  have hfin : (B ε).Finite := hf.subset (fun z hz i => (hz i).trans hsmall.le)
  let : Module.Finite ℤ Λ := Module.Finite.span_of_finite ℤ (hfin.image L)
  refine ⟨⟨_,⟨(Module.finBasis ℤ Λ).equivFun⟩⟩,?_⟩
  intro d e
  let f : Lattice d →ₗ[ℤ] (ℤ × (Γ → ℝ)) := Λ.subtype.comp e.symm.toLinearMap
  have hfi : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  let proj (m : Lattice d) := (f m).1
  let phase (i : Γ) : Lattice d →+ ℝ :=
    { toFun := fun m => (f m).2 i
      map_zero' := by simp
      map_add' := by intros; simp }
  have can (m) (hm : ∀ i, |phase i m| ≤ 1/8) : f m = L (proj m) :=
    canonical ξ (B ε) (f m) (e.symm m).property hm
  have back (m) {r : ℝ} (hr : r ≤ 1/8) (hm : ∀ i, |phase i m| ≤ r) :
      proj m ∈ B r := by
    have eq := can m (fun i => (hm i).trans hr)
    intro i
    change |(L (proj m)).2 i| ≤ r
    rw [← eq]
    exact hm i
  have inj : Set.InjOn proj {m | ∀ i, |phase i m| ≤ 1/8} := by
    intro x hx y hy he
    exact hfi ((can x hx).trans ((congrArg L he).trans (can y hy).symm))
  let := hfin.fintype
  let repr (x : B ε) := e ⟨L x,Submodule.subset_span (Set.mem_image_of_mem L x.property)⟩
  have frep (x : B ε) : f (repr x) = L x := by simp [f,repr]
  have pr (x : B ε) : proj (repr x) = x.val := congrArg Prod.fst (frep x)
  constructor
  · intro p r hp hr hw
    let : Fact p.Prime := ⟨hp⟩
    let P := univ.image repr
    have hcard : P.card = (B ε).ncard := by
      rw [show P = univ.image repr from rfl,card_image_of_injective,card_univ,cardSet]
      intro x y h
      exact Subtype.ext (by simpa only [pr] using congrArg proj h)
    have hgen : Submodule.span ℤ (P : Set (Lattice d)) = ⊤ := by
      apply Submodule.map_injective_of_injective hfi
      rw [Submodule.map_span,Finset.coe_image,Finset.coe_univ,Set.image_univ,← Set.range_comp]
      have hrs : Set.range (f ∘ repr) = L '' B ε := by
        ext v
        constructor
        · rintro ⟨x,rfl⟩
          exact ⟨x,x.property,(frep x).symm⟩
        · rintro ⟨x,hx,rfl⟩
          exact ⟨⟨x,hx⟩,frep _⟩
      rw [hrs]
      change Λ = Submodule.map (Λ.subtype.comp e.symm.toLinearMap) ⊤
      rw [Submodule.map_comp,Submodule.map_top,LinearEquiv.range,Submodule.map_subtype_top]
    have thin (m) (hm : m ∈ P) (i) : |phase i m| ≤ ε := by
      obtain ⟨x,_,rfl⟩ := mem_image.mp hm
      change |(f (repr x)).2 i| ≤ ε
      rw [frep]
      exact x.property i
    have hh := rank_of_phase_growth p hr P hf.toFinset proj phase hε.le hgen thin hw
      (fun m hm => hf.mem_toFinset.mpr (back m le_rfl hm)) inj
    rw [hcard,mul_comm, ← Set.ncard_eq_toFinset_card _ hf] at hh
    exact hh
  · intro ι Q M π
    let S := {v : Λ | v.val ∈ L '' B ε}
    have cv : Convex ℝ Q := convex_convexHull _ _
    have orig (v : Λ) : f (e v) = v.val := by simp [f]
    have bound (v : Λ) (hv : v ∈ S) (i) : |phase i (e v)| ≤ ε := by
      change |(f (e v)).2 i| ≤ ε
      rw [orig]
      obtain ⟨x,hx,he⟩ := hv
      rw [← he]
      exact hx i
    have hm (m) (h : m ∈ M) (i) : |phase i m| ≤ ε := by
      let g := extend (phase i)
      have hs : ι '' S ⊆ g ⁻¹' Set.Icc (-ε) ε := by
        rintro _ ⟨v,hv,rfl⟩
        change extend (phase i) (realPoint (e v)) ∈ Set.Icc (-ε) ε
        rw [extend_on_lattice]
        exact abs_le.mp (bound v hv i)
      have hq := convexHull_min hs ((convex_Icc _ _).linear_preimage g)
      have hh : extend (phase i) (realPoint m) ∈ Set.Icc (-ε) ε := hq h
      rw [extend_on_lattice] at hh
      exact abs_le.mpr hh
    refine ⟨cv,?_,fun m h => back m hsmall.le (hm m h),?_,?_⟩
    · have sub : ι '' S ⊆ -Q := by
        rintro _ ⟨v,hv,rfl⟩
        have hn (i) : |phase i (-e v)| ≤ ε := by
          rw [map_neg,abs_neg]
          exact bound v hv i
        have hneg : -v ∈ S := by
          have eq : f (-e v) = (-v).val := by rw [map_neg,orig]; rfl
          exact ⟨proj (-e v),back _ hsmall.le hn,
            (can _ (fun i => (hn i).trans hsmall.le)).symm.trans eq⟩
        change -ι v ∈ Q
        apply subset_convexHull ℝ (ι '' S)
        exact ⟨-v,hneg,by ext i; simp [ι]⟩
      exact fun _ hx => convexHull_min sub cv.neg hx
    · intro x hx y hy he
      exact inj (fun i => (hm x hx i).trans hsmall.le)
        (fun i => (hm y hy i).trans hsmall.le) he
    · intro z hz
      refine ⟨repr ⟨z,hz⟩,?_,pr _⟩
      apply subset_convexHull ℝ (ι '' S)
      exact ⟨⟨L z,Submodule.subset_span ⟨z,hz,rfl⟩⟩,⟨z,hz,rfl⟩,rfl⟩
