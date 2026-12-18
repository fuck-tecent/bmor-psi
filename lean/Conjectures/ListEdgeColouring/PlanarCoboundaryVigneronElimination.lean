import Mathlib
import Conjectures.ListEdgeColouring.NonzeroSigmaAlonTarsiElimination

section VigneronHelpers

private def triSgn : Fin 3 → Fin 3 → Fin 3 → ℤ :=
  fun a b d => if a + 1 = b ∧ b + 1 = d then 1 else -1

private def xorCol : Fin 4 → Fin 4 → Fin 3 :=
  fun x y => if x.val ^^^ y.val = 1 then 0 else if x.val ^^^ y.val = 2 then 1 else 2

private def k4Sgn (x y : Fin 4) : ℤ :=
  if x = y then 0
  else if x < y then if x = 1 ∧ y = 3 then -1 else 1
  else if y = 1 ∧ x = 3 then 1 else -1

private lemma k4Sgn_mul_symm : ∀ x y : Fin 4, x ≠ y → k4Sgn x y * k4Sgn y x = -1 := by
  decide

private lemma triSgn_xorCol :
    ∀ a b d : Fin 4, a ≠ b → b ≠ d → d ≠ a →
      triSgn (xorCol d a) (xorCol a b) (xorCol b d) =
        k4Sgn d a * k4Sgn a b * k4Sgn b d := by
  decide

private def enc0 (k : Fin 3) : ZMod 2 :=
  if k = 2 then 1 else if k = 0 then 1 else 0

private def enc1 (k : Fin 3) : ZMod 2 :=
  if k = 0 then 0 else 1

private def pack4 (a0 a1 : ZMod 2) : Fin 4 :=
  ⟨a0.val + 2 * a1.val, by have := a0.val_lt; have := a1.val_lt; omega⟩

private lemma enc_sum_eq_zero :
    ∀ a b d : Fin 3, a ≠ b → b ≠ d → d ≠ a →
      enc0 a + enc0 b + enc0 d = 0 ∧ enc1 a + enc1 b + enc1 d = 0 := by
  decide

private lemma xorCol_lift :
    ∀ (k : Fin 3) (a0 b0 a1 b1 : ZMod 2),
      a0 + b0 = enc0 k → a1 + b1 = enc1 k →
      pack4 a0 a1 ≠ pack4 b0 b1 ∧ k = xorCol (pack4 a0 a1) (pack4 b0 b1) := by
  decide

private lemma zmod2_add_self : ∀ x : ZMod 2, x + x = 0 := by decide

private lemma zmod2_add_eq_zero : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide

open scoped Classical
noncomputable section

private abbrev starV {V E : Type} (ends : E → Sym2 V) (S : Finset E) (v : V) : Finset E :=
  S.filter (fun e => v ∈ ends e)

private abbrev actV {V E : Type} (ends : E → Sym2 V) (S : Finset E) : Finset V :=
  S.biUnion (fun e => (ends e).toFinset)

private abbrev cutV {V E : Type} (ends : E → Sym2 V) (S : Finset E) (W : Finset V) : Finset E :=
  S.filter (fun e => (∃ u ∈ W, u ∈ ends e) ∧ ∃ v, v ∉ W ∧ v ∈ ends e)

private abbrev adjV {V E : Type} (ends : E → Sym2 V) (e f : E) : Prop :=
  e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f

private lemma mem_actV_of_mem_ends {V E : Type} {ends : E → Sym2 V} {S : Finset E}
    {e : E} {v : V} (he : e ∈ S) (hv : v ∈ ends e) : v ∈ actV ends S :=
  Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hv⟩

private lemma edge_endpoints {V E : Type} {ends : E → Sym2 V} {S : Finset E}
    (hloop : ∀ e, ¬ (ends e).IsDiag) {e : E} (he : e ∈ S) :
    ∃ u v : V, u ≠ v ∧ ends e = s(u, v) ∧ u ∈ actV ends S ∧ v ∈ actV ends S := by
  obtain ⟨u, v, huv⟩ := Sym2.inductionOn (f := fun z => ∃ u v, z = s(u, v)) (ends e)
    (fun x y => ⟨x, y, rfl⟩)
  have hne : u ≠ v := by
    intro h
    apply hloop e
    rw [huv, Sym2.mk_isDiag_iff]
    exact h
  have hu : u ∈ ends e := by rw [huv]; exact Sym2.mem_mk_left u v
  have hv : v ∈ ends e := by rw [huv]; exact Sym2.mem_mk_right u v
  exact ⟨u, v, hne, huv, mem_actV_of_mem_ends he hu, mem_actV_of_mem_ends he hv⟩

private lemma rot_inj {V E : Type} {ends : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E}
    (hcubic : ∀ v ∈ actV ends S, (starV ends S v).card = 3)
    (hrot : ∀ v ∈ actV ends S, Finset.univ.image (ρ v) = starV ends S v)
    {v : V} (hv : v ∈ actV ends S) : Function.Injective (ρ v) := by
  have hcard : (Finset.univ.image (ρ v)).card = (Finset.univ : Finset (Fin 3)).card := by
    rw [hrot v hv, hcubic v hv, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  exact (Finset.card_image_iff.mp hcard) (Finset.mem_univ i) (Finset.mem_univ j) hij

private lemma rot_mem {V E : Type} {ends : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E}
    (hrot : ∀ v ∈ actV ends S, Finset.univ.image (ρ v) = starV ends S v)
    {v : V} (hv : v ∈ actV ends S) (i : Fin 3) :
    ρ v i ∈ S ∧ v ∈ ends (ρ v i) := by
  have hmem : ρ v i ∈ starV ends S v := by
    rw [← hrot v hv]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  exact Finset.mem_filter.mp hmem

private lemma rot_exists_unique {V E : Type} {ends : E → Sym2 V} {S : Finset E}
    {ρ : V → Fin 3 → E}
    (hcubic : ∀ v ∈ actV ends S, (starV ends S v).card = 3)
    (hrot : ∀ v ∈ actV ends S, Finset.univ.image (ρ v) = starV ends S v)
    {e : E} (he : e ∈ S) {v : V} (hv : v ∈ ends e) :
    ∃! i : Fin 3, ρ v i = e := by
  have hvA : v ∈ actV ends S := mem_actV_of_mem_ends he hv
  have heStar : e ∈ starV ends S v := Finset.mem_filter.mpr ⟨he, hv⟩
  rw [← hrot v hvA] at heStar
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp heStar
  refine ⟨i, hi, fun j hj => ?_⟩
  exact rot_inj hcubic hrot hvA (hj.trans hi.symm)

private lemma handshaking {V E : Type} {ends : E → Sym2 V} {S : Finset E}
    (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v ∈ actV ends S, (starV ends S v).card = 3) :
    2 * S.card = 3 * (actV ends S).card := by
  have h1 : ∑ v ∈ actV ends S, (starV ends S v).card = 3 * (actV ends S).card := by
    calc ∑ v ∈ actV ends S, (starV ends S v).card
        = ∑ _v ∈ actV ends S, 3 := Finset.sum_congr rfl fun v hv => hcubic v hv
      _ = 3 * (actV ends S).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ v ∈ actV ends S, (starV ends S v).card = 2 * S.card := by
    calc ∑ v ∈ actV ends S, (starV ends S v).card
        = ∑ v ∈ actV ends S, ∑ e ∈ S, (if v ∈ ends e then 1 else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [starV, Finset.card_filter]
      _ = ∑ e ∈ S, ∑ v ∈ actV ends S, (if v ∈ ends e then 1 else 0) := Finset.sum_comm
      _ = ∑ e ∈ S, ((ends e).toFinset).card := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [← Finset.card_filter]
          congr 1
          ext v
          rw [Finset.mem_filter, Sym2.mem_toFinset]
          exact ⟨And.right, fun hv => ⟨mem_actV_of_mem_ends he hv, hv⟩⟩
      _ = ∑ _e ∈ S, 2 := Finset.sum_congr rfl fun e _ => Sym2.card_toFinset_of_not_isDiag _ (hloop e)
      _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma neg_one_pow_edges {V E : Type} {ends : E → Sym2 V} {S : Finset E}
    (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v ∈ actV ends S, (starV ends S v).card = 3) :
    (-1 : ℤ) ^ S.card = (-1 : ℤ) ^ ((actV ends S).card / 2) := by
  have hs := handshaking hloop hcubic
  obtain ⟨k, hk⟩ : ∃ k, (actV ends S).card = 2 * k := ⟨S.card - (actV ends S).card, by omega⟩
  have hS : S.card = k + 2 * k := by omega
  have hdiv : (actV ends S).card / 2 = k := by omega
  rw [hS, hdiv, pow_add, pow_mul]
  norm_num

private lemma prod_half_edges_eq_prod_edges {V E M : Type} [CommMonoid M]
    {ends : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E}
    (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v ∈ actV ends S, (starV ends S v).card = 3)
    (hrot : ∀ v ∈ actV ends S, Finset.univ.image (ρ v) = starV ends S v)
    (g : V → Fin 3 → M) (h : E → M)
    (hpair : ∀ e ∈ S, ∀ u v, u ≠ v → ends e = s(u, v) → ∀ i j : Fin 3,
      ρ u i = e → ρ v j = e → g u i * g v j = h e) :
    (∏ v ∈ actV ends S, ∏ i : Fin 3, g v i) = ∏ e ∈ S, h e := by
  have hprod :
      (∏ v ∈ actV ends S, ∏ i : Fin 3, g v i) =
        ∏ p ∈ actV ends S ×ˢ (Finset.univ : Finset (Fin 3)), g p.1 p.2 := by
    rw [Finset.prod_product]
  rw [hprod]
  have hmaps : ∀ p ∈ actV ends S ×ˢ (Finset.univ : Finset (Fin 3)), ρ p.1 p.2 ∈ S := by
    intro p hp
    exact (rot_mem hrot (Finset.mem_product.mp hp).1 p.2).1
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun e he => ?_
  obtain ⟨u, v, huv, heuv, huA, hvA⟩ := edge_endpoints hloop he
  obtain ⟨i, hi, hiU⟩ := rot_exists_unique hcubic hrot he (by rw [heuv]; exact Sym2.mem_mk_left u v)
  obtain ⟨j, hj, hjU⟩ := rot_exists_unique hcubic hrot he (by rw [heuv]; exact Sym2.mem_mk_right u v)
  have hfib :
      (actV ends S ×ˢ (Finset.univ : Finset (Fin 3))).filter (fun p => ρ p.1 p.2 = e) =
        {(u, i), (v, j)} := by
    ext ⟨w, k⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hwA, hwk⟩
      have hwE : w ∈ ends e := hwk ▸ (rot_mem hrot hwA k).2
      rw [heuv, Sym2.mem_iff] at hwE
      rcases hwE with rfl | rfl
      · left; exact ⟨rfl, hiU k hwk⟩
      · right; exact ⟨rfl, hjU k hwk⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨huA, hi⟩
      · exact ⟨hvA, hj⟩
  have hne : (u, i) ≠ (v, j) := fun eq => huv (congrArg Prod.fst eq)
  rw [hfib, Finset.prod_pair hne]
  exact hpair e he u v huv heuv i j hi hj

private lemma sum_half_edges_eq_sum_edges {V E M : Type} [AddCommMonoid M]
    {ends : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E}
    (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v ∈ actV ends S, (starV ends S v).card = 3)
    (hrot : ∀ v ∈ actV ends S, Finset.univ.image (ρ v) = starV ends S v)
    (g : V → Fin 3 → M) (h : E → M)
    (hpair : ∀ e ∈ S, ∀ u v, u ≠ v → ends e = s(u, v) → ∀ i j : Fin 3,
      ρ u i = e → ρ v j = e → g u i + g v j = h e) :
    (∑ v ∈ actV ends S, ∑ i : Fin 3, g v i) = ∑ e ∈ S, h e := by
  have hsum :
      (∑ v ∈ actV ends S, ∑ i : Fin 3, g v i) =
        ∑ p ∈ actV ends S ×ˢ (Finset.univ : Finset (Fin 3)), g p.1 p.2 := by
    rw [Finset.sum_product]
  rw [hsum]
  have hmaps : ∀ p ∈ actV ends S ×ˢ (Finset.univ : Finset (Fin 3)), ρ p.1 p.2 ∈ S := by
    intro p hp
    exact (rot_mem hrot (Finset.mem_product.mp hp).1 p.2).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨u, v, huv, heuv, huA, hvA⟩ := edge_endpoints hloop he
  obtain ⟨i, hi, hiU⟩ := rot_exists_unique hcubic hrot he (by rw [heuv]; exact Sym2.mem_mk_left u v)
  obtain ⟨j, hj, hjU⟩ := rot_exists_unique hcubic hrot he (by rw [heuv]; exact Sym2.mem_mk_right u v)
  have hfib :
      (actV ends S ×ˢ (Finset.univ : Finset (Fin 3))).filter (fun p => ρ p.1 p.2 = e) =
        {(u, i), (v, j)} := by
    ext ⟨w, k⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hwA, hwk⟩
      have hwE : w ∈ ends e := hwk ▸ (rot_mem hrot hwA k).2
      rw [heuv, Sym2.mem_iff] at hwE
      rcases hwE with rfl | rfl
      · left; exact ⟨rfl, hiU k hwk⟩
      · right; exact ⟨rfl, hjU k hwk⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨huA, hi⟩
      · exact ⟨hvA, hj⟩
  have hne : (u, i) ≠ (v, j) := fun eq => huv (congrArg Prod.fst eq)
  rw [hfib, Finset.sum_pair hne]
  exact hpair e he u v huv heuv i j hi hj

private lemma vigneron_sign {V E F : Type} {ends : E → Sym2 V} {S : Finset E}
    {ρ : V → Fin 3 → E} {cr : V → Fin 3 → F}
    (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v ∈ actV ends S, (starV ends S v).card = 3)
    (hrot : ∀ v ∈ actV ends S, Finset.univ.image (ρ v) = starV ends S v)
    (homap : ∀ e ∈ S, ∀ u v, u ≠ v → ends e = s(u, v) → ∀ i j : Fin 3,
      ρ u i = e → ρ v j = e → cr u i = cr v (j + 2) ∧ cr u (i + 2) = cr v j)
    (c : E → Fin 3) (φ : F → Fin 4)
    (hcob : ∀ e ∈ S, ∀ u ∈ actV ends S, ∀ i : Fin 3, ρ u i = e →
      φ (cr u (i + 2)) ≠ φ (cr u i) ∧ c e = xorCol (φ (cr u (i + 2))) (φ (cr u i))) :
    (∏ v ∈ actV ends S, triSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))) =
      (-1 : ℤ) ^ ((actV ends S).card / 2) := by
  have hvterm : ∀ v ∈ actV ends S,
      triSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2)) =
        ∏ i : Fin 3, k4Sgn (φ (cr v (i + 2))) (φ (cr v i)) := by
    intro v hv
    have h0 := hcob (ρ v 0) (rot_mem hrot hv 0).1 v hv 0 rfl
    have h1 := hcob (ρ v 1) (rot_mem hrot hv 1).1 v hv 1 rfl
    have h2 := hcob (ρ v 2) (rot_mem hrot hv 2).1 v hv 2 rfl
    change φ (cr v 2) ≠ φ (cr v 0) ∧ c (ρ v 0) = xorCol (φ (cr v 2)) (φ (cr v 0)) at h0
    change φ (cr v 0) ≠ φ (cr v 1) ∧ c (ρ v 1) = xorCol (φ (cr v 0)) (φ (cr v 1)) at h1
    change φ (cr v 1) ≠ φ (cr v 2) ∧ c (ρ v 2) = xorCol (φ (cr v 1)) (φ (cr v 2)) at h2
    rw [h0.2, h1.2, h2.2, triSgn_xorCol _ _ _ h1.1 h2.1 h0.1, Fin.prod_univ_three]
    rfl
  rw [Finset.prod_congr rfl hvterm]
  have hedge := prod_half_edges_eq_prod_edges hloop hcubic hrot
    (fun u i => k4Sgn (φ (cr u (i + 2))) (φ (cr u i))) (fun _ => (-1 : ℤ))
  rw [hedge, Finset.prod_const, neg_one_pow_edges hloop hcubic]
  intro e he u v huv heuv i j hi hj
  have hord := homap e he u v huv heuv i j hi hj
  have huA : u ∈ actV ends S := mem_actV_of_mem_ends he (by rw [heuv]; exact Sym2.mem_mk_left u v)
  have hne : φ (cr u (i + 2)) ≠ φ (cr u i) := (hcob e he u huA i hi).1
  rw [← hord.1, ← hord.2]
  exact k4Sgn_mul_symm _ _ hne

private lemma plMap_implies_faceCob {V E : Type} [Fintype E] {ends : E → Sym2 V}
    {S : Finset E} {ρ : V → Fin 3 → E}
    (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hconn : S.Nonempty ∧ ∀ W ⊆ actV ends S, W.Nonempty → W ≠ actV ends S → (cutV ends S W).Nonempty)
    (hcubic : ∀ v ∈ actV ends S, (starV ends S v).card = 3)
    (hrot : ∀ v ∈ actV ends S, Finset.univ.image (ρ v) = starV ends S v)
    (col3 : Finset (E → Fin 3))
    (hcol3 : col3 = Finset.univ.filter (fun c =>
      (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, adjV ends e f → c e ≠ c f))
    (F : Type) [Fintype F] (cr : V → Fin 3 → F)
    (homap : ∀ e ∈ S, ∀ u v, u ≠ v → ends e = s(u, v) → ∀ i j : Fin 3,
      ρ u i = e → ρ v j = e → cr u i = cr v (j + 2) ∧ cr u (i + 2) = cr v j)
    (hsurj : ∀ f : F, ∃ v ∈ actV ends S, ∃ i : Fin 3, cr v i = f)
    (heuler : (actV ends S).card + Fintype.card F = S.card + 2) :
    ∀ c ∈ col3, ∃ φ : F → Fin 4, ∀ e ∈ S, ∀ u ∈ actV ends S, ∀ i : Fin 3,
      ρ u i = e → φ (cr u (i + 2)) ≠ φ (cr u i) ∧ c e = xorCol (φ (cr u (i + 2))) (φ (cr u i)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E_S := {e : E // e ∈ S}
  let V_S := {v : V // v ∈ actV ends S}
  have hexE : ∀ e : E_S, ∃ p : V_S × Fin 3, ρ p.1.1 p.2 = e.1 := by
    intro e
    obtain ⟨u, _, _, heuv, huA, _⟩ := edge_endpoints hloop e.2
    obtain ⟨i, hi, _⟩ := rot_exists_unique hcubic hrot e.2 (by rw [heuv]; exact Sym2.mem_mk_left _ _)
    exact ⟨⟨⟨u, huA⟩, i⟩, hi⟩
  let pick (e : E_S) : V_S × Fin 3 := Classical.choose (hexE e)
  have hpick : ∀ e : E_S, ρ (pick e).1.1 (pick e).2 = e.1 := fun e => Classical.choose_spec (hexE e)
  let dF : (F → ZMod 2) →ₗ[ZMod 2] (E_S → ZMod 2) :=
    { toFun := fun ψ e => ψ (cr (pick e).1.1 ((pick e).2 + 2)) + ψ (cr (pick e).1.1 (pick e).2)
      map_add' := fun ψ₁ ψ₂ => by ext e; simp only [Pi.add_apply]; ring
      map_smul' := fun a ψ => by ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hdF_eq : ∀ (ψ : F → ZMod 2) (e : E_S) (u : V_S) (i : Fin 3),
      ρ u.1 i = e.1 → dF ψ e = ψ (cr u.1 (i + 2)) + ψ (cr u.1 i) := by
    intro ψ e u i hui
    change ψ (cr (pick e).1.1 ((pick e).2 + 2)) + ψ (cr (pick e).1.1 (pick e).2) = _
    by_cases hu : (pick e).1 = u
    · have hi : (pick e).2 = i := by
        apply rot_inj hcubic hrot u.2
        rw [← hu] at hui ⊢
        exact (hpick e).trans hui.symm
      rw [hu, hi]
    · have hne : (pick e).1.1 ≠ u.1 := fun h => hu (Subtype.ext h)
      have he1 : (pick e).1.1 ∈ ends e.1 := hpick e ▸ (rot_mem hrot (pick e).1.2 (pick e).2).2
      have he2 : u.1 ∈ ends e.1 := hui ▸ (rot_mem hrot u.2 i).2
      have heuv : ends e.1 = s((pick e).1.1, u.1) := (Sym2.mem_and_mem_iff hne).mp ⟨he1, he2⟩
      have hord := homap e.1 e.2 (pick e).1.1 u.1 hne heuv (pick e).2 i (hpick e) hui
      rw [hord.1, hord.2, add_comm]
  let dV : (E_S → ZMod 2) →ₗ[ZMod 2] (V_S → ZMod 2) :=
    { toFun := fun α v => ∑ i : Fin 3, α ⟨ρ v.1 i, (rot_mem hrot v.2 i).1⟩
      map_add' := fun α₁ α₂ => by ext v; simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun a α => by
        ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  have hle : LinearMap.range dF ≤ LinearMap.ker dV := by
    rintro _ ⟨ψ, rfl⟩
    rw [LinearMap.mem_ker]
    ext v
    simp only [dV, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have hsum : (∑ i : Fin 3, dF ψ ⟨ρ v.1 i, (rot_mem hrot v.2 i).1⟩) =
        ∑ i : Fin 3, (ψ (cr v.1 (i + 2)) + ψ (cr v.1 i)) :=
      Finset.sum_congr rfl fun i _ => hdF_eq ψ ⟨ρ v.1 i, _⟩ v i rfl
    rw [hsum, Fin.sum_univ_three]
    change (ψ (cr v.1 2) + ψ (cr v.1 0)) + (ψ (cr v.1 0) + ψ (cr v.1 1)) +
        (ψ (cr v.1 1) + ψ (cr v.1 2)) = 0
    calc (ψ (cr v.1 2) + ψ (cr v.1 0)) + (ψ (cr v.1 0) + ψ (cr v.1 1)) +
          (ψ (cr v.1 1) + ψ (cr v.1 2))
        = (ψ (cr v.1 0) + ψ (cr v.1 0)) + (ψ (cr v.1 1) + ψ (cr v.1 1)) +
          (ψ (cr v.1 2) + ψ (cr v.1 2)) := by ring
      _ = 0 := by simp only [zmod2_add_self, add_zero]
  obtain ⟨e₀, he₀⟩ := hconn.1
  obtain ⟨v₀_val, _, _, he₀uv, hv₀A, _⟩ := edge_endpoints hloop he₀
  let v₀ : V_S := ⟨v₀_val, hv₀A⟩
  let f₀ : F := cr v₀.1 0
  have hker_dF_const : ∀ ψ ∈ LinearMap.ker dF, ∀ f : F, ψ f = ψ f₀ := by
    intro ψ hψ
    rw [LinearMap.mem_ker] at hψ
    have hconstV : ∀ v : V_S, ∀ i : Fin 3, ψ (cr v.1 i) = ψ (cr v.1 0) := by
      intro v i
      have h0 : dF ψ ⟨ρ v.1 0, (rot_mem hrot v.2 0).1⟩ = 0 := congrFun hψ _
      have h1 : dF ψ ⟨ρ v.1 1, (rot_mem hrot v.2 1).1⟩ = 0 := congrFun hψ _
      rw [hdF_eq ψ _ v 0 rfl] at h0
      rw [hdF_eq ψ _ v 1 rfl] at h1
      have e20 : ψ (cr v.1 2) = ψ (cr v.1 0) := zmod2_add_eq_zero _ _ h0
      have e01 : ψ (cr v.1 0) = ψ (cr v.1 1) := zmod2_add_eq_zero _ _ h1
      fin_cases i
      · rfl
      · exact e01.symm
      · exact e20
    let W := (actV ends S).filter (fun w => ψ (cr w 0) = ψ f₀)
    have hWsub : W ⊆ actV ends S := Finset.filter_subset _ _
    have hWne : W.Nonempty := ⟨v₀.1, Finset.mem_filter.mpr ⟨v₀.2, rfl⟩⟩
    have hWall : W = actV ends S := by
      by_contra hne
      obtain ⟨e, heCut⟩ := hconn.2 W hWsub hWne hne
      obtain ⟨heS, ⟨u, huW, hue⟩, ⟨w, hwW, hwe⟩⟩ := Finset.mem_filter.mp heCut
      have huA : u ∈ actV ends S := hWsub huW
      have hwA : w ∈ actV ends S := mem_actV_of_mem_ends heS hwe
      have huw : u ≠ w := fun h => hwW (h ▸ huW)
      have heuw : ends e = s(u, w) := (Sym2.mem_and_mem_iff huw).mp ⟨hue, hwe⟩
      obtain ⟨i, hi, _⟩ := rot_exists_unique hcubic hrot heS hue
      obtain ⟨j, hj, _⟩ := rot_exists_unique hcubic hrot heS hwe
      have hord := homap e heS u w huw heuw i j hi hj
      have hψw : ψ (cr w 0) = ψ f₀ := by
        calc ψ (cr w 0) = ψ (cr w (j + 2)) := (hconstV ⟨w, hwA⟩ (j + 2)).symm
          _ = ψ (cr u i) := by rw [hord.1]
          _ = ψ (cr u 0) := hconstV ⟨u, huA⟩ i
          _ = ψ f₀ := (Finset.mem_filter.mp huW).2
      exact hwW (Finset.mem_filter.mpr ⟨hwA, hψw⟩)
    intro f
    obtain ⟨v, hvA, i, rfl⟩ := hsurj f
    rw [hconstV ⟨v, hvA⟩ i]
    have hvW : v ∈ W := hWall ▸ hvA
    exact (Finset.mem_filter.mp hvW).2
  have hfin_ker_dF : Module.finrank (ZMod 2) (LinearMap.ker dF) = 1 := by
    let fker : ZMod 2 →ₗ[ZMod 2] LinearMap.ker dF :=
      { toFun := fun a => ⟨fun _ => a, by
          rw [LinearMap.mem_ker]
          ext e
          exact zmod2_add_self a⟩
        map_add' := fun a b => by ext _; rfl
        map_smul' := fun r a => by ext _; rfl }
    let iso : ZMod 2 ≃ₗ[ZMod 2] LinearMap.ker dF :=
      LinearEquiv.ofBijective fker
        ⟨fun a b h => congrFun (congrArg Subtype.val h) f₀,
         fun ⟨ψ, hψ⟩ => ⟨ψ f₀, Subtype.ext (funext fun f => (hker_dF_const ψ hψ f).symm)⟩⟩
    rw [← iso.finrank_eq, Module.finrank_self]
  let sumV : (V_S → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun β => ∑ v : V_S, β v
      map_add' := fun β₁ β₂ => by simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun a β => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  have hrange_sumV : LinearMap.range sumV = ⊤ := by
    rw [eq_top_iff]
    rintro a _
    refine ⟨a • Pi.single v₀ 1, ?_⟩
    simp only [sumV, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single v₀
      (fun v _ hv => Pi.single_eq_of_ne hv _) (fun h => (h (Finset.mem_univ _)).elim),
      Pi.single_eq_same, mul_one]
  have hfin_ker_sumV : Module.finrank (ZMod 2) (LinearMap.ker sumV) = (actV ends S).card - 1 := by
    have hrr := LinearMap.finrank_range_add_finrank_ker sumV
    rw [hrange_sumV, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at hrr
    omega
  have hrange_dV : LinearMap.range dV = LinearMap.ker sumV := by
    apply le_antisymm
    · rintro _ ⟨α, rfl⟩
      rw [LinearMap.mem_ker]
      change ∑ v : V_S, ∑ i : Fin 3, α ⟨ρ v.1 i, (rot_mem hrot v.2 i).1⟩ = 0
      have hrewrite :
          (∑ v : V_S, ∑ i : Fin 3, α ⟨ρ v.1 i, (rot_mem hrot v.2 i).1⟩) =
            ∑ v ∈ actV ends S, ∑ i : Fin 3, if h : ρ v i ∈ S then α ⟨ρ v i, h⟩ else 0 := by
        rw [← Finset.sum_coe_sort (actV ends S)]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
        have hs := (rot_mem hrot v.2 i).1
        simp only [hs, dite_true]
      rw [hrewrite, sum_half_edges_eq_sum_edges hloop hcubic hrot _ (fun _ => 0)]
      · simp
      · intro e he u v _ _ i j hi hj
        rw [hi, hj]
        simp only [he, dite_true]
        exact zmod2_add_self (α ⟨e, he⟩)
    · intro β hβ
      rw [LinearMap.mem_ker] at hβ
      let R := (actV ends S).filter (fun w => ∃ h : w ∈ actV ends S,
        Pi.single (M := fun _ => ZMod 2) ⟨w, h⟩ 1 + Pi.single v₀ 1 ∈ LinearMap.range dV)
      have hRsub : R ⊆ actV ends S := Finset.filter_subset _ _
      have hRne : R.Nonempty := by
        refine ⟨v₀.1, Finset.mem_filter.mpr ⟨v₀.2, v₀.2, ?_⟩⟩
        have hzero : Pi.single (M := fun _ => ZMod 2) v₀ 1 + Pi.single v₀ 1 = 0 := by
          ext x
          simp only [Pi.add_apply, Pi.zero_apply]
          by_cases hx : x = v₀
          · subst hx; simp only [Pi.single_eq_same]; exact zmod2_add_self 1
          · simp only [Pi.single_eq_of_ne hx, add_zero]
        rw [hzero]
        exact Submodule.zero_mem _
      have hRall : R = actV ends S := by
        by_contra hne
        obtain ⟨e, heCut⟩ := hconn.2 R hRsub hRne hne
        obtain ⟨heS, ⟨u, huR, hue⟩, ⟨w, hwR, hwe⟩⟩ := Finset.mem_filter.mp heCut
        have huA : u ∈ actV ends S := hRsub huR
        have hwA : w ∈ actV ends S := mem_actV_of_mem_ends heS hwe
        have huw : u ≠ w := fun h => hwR (h ▸ huR)
        obtain ⟨_, hu_mem⟩ := Finset.mem_filter.mp huR
        obtain ⟨_, hu_span⟩ := hu_mem
        let αe : E_S → ZMod 2 := Pi.single ⟨e, heS⟩ 1
        have hdV_e : dV αe =
            Pi.single (M := fun _ => ZMod 2) ⟨u, huA⟩ 1 +
              Pi.single (M := fun _ => ZMod 2) ⟨w, hwA⟩ 1 := by
          ext x
          simp only [dV, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, αe]
          by_cases hxu : x.1 = u
          · have hxw : x.1 ≠ w := hxu ▸ huw
            have hx_eq : x = ⟨u, huA⟩ := Subtype.ext hxu
            rw [hx_eq, Pi.single_eq_same,
              Pi.single_eq_of_ne (fun h => huw (congrArg Subtype.val h)), add_zero]
            obtain ⟨i, hi, hiU⟩ := rot_exists_unique hcubic hrot heS hue
            rw [Finset.sum_eq_single i]
            · rw [show (⟨ρ u i, (rot_mem hrot huA i).1⟩ : E_S) = ⟨e, heS⟩ from Subtype.ext hi,
                Pi.single_eq_same]
            · intro k _ hki
              exact Pi.single_eq_of_ne (fun h => hki (hiU k (congrArg Subtype.val h))) _
            · intro h; exact (h (Finset.mem_univ _)).elim
          · by_cases hxw : x.1 = w
            · have hx_eq : x = ⟨w, hwA⟩ := Subtype.ext hxw
              rw [hx_eq, Pi.single_eq_of_ne (fun h => huw (congrArg Subtype.val h).symm),
                Pi.single_eq_same, zero_add]
              obtain ⟨j, hj, hjU⟩ := rot_exists_unique hcubic hrot heS hwe
              rw [Finset.sum_eq_single j]
              · rw [show (⟨ρ w j, (rot_mem hrot hwA j).1⟩ : E_S) = ⟨e, heS⟩ from Subtype.ext hj,
                  Pi.single_eq_same]
              · intro k _ hkj
                exact Pi.single_eq_of_ne (fun h => hkj (hjU k (congrArg Subtype.val h))) _
              · intro h; exact (h (Finset.mem_univ _)).elim
            · rw [Pi.single_eq_of_ne (fun h => hxu (congrArg Subtype.val h)),
                Pi.single_eq_of_ne (fun h => hxw (congrArg Subtype.val h)), add_zero]
              refine Finset.sum_eq_zero fun k _ => ?_
              refine Pi.single_eq_of_ne (fun h => ?_) _
              have hxe : x.1 ∈ ends e := by
                have hEq : ρ x.1 k = e := congrArg Subtype.val h
                rw [← hEq]
                exact (rot_mem hrot x.2 k).2
              have heuw : ends e = s(u, w) := (Sym2.mem_and_mem_iff huw).mp ⟨hue, hwe⟩
              rw [heuw, Sym2.mem_iff] at hxe
              rcases hxe with rfl | rfl <;> contradiction
        have hsum_add :
            Pi.single (M := fun _ => ZMod 2) ⟨w, hwA⟩ 1 + Pi.single v₀ 1 =
              (Pi.single (M := fun _ => ZMod 2) ⟨u, huA⟩ 1 + Pi.single v₀ 1) + dV αe := by
          rw [hdV_e]
          ext x
          simp only [Pi.add_apply]
          set a : ZMod 2 := Pi.single (M := fun _ => ZMod 2) ⟨u, huA⟩ 1 x
          set b : ZMod 2 := Pi.single (M := fun _ => ZMod 2) ⟨w, hwA⟩ 1 x
          set c0 : ZMod 2 := Pi.single (M := fun _ => ZMod 2) v₀ 1 x
          have h2 : a + a = 0 := zmod2_add_self a
          change b + c0 = (a + c0) + (a + b)
          rw [show (a + c0) + (a + b) = (a + a) + (b + c0) by ring, h2, zero_add]
        apply hwR
        rw [Finset.mem_filter]
        refine ⟨hwA, hwA, ?_⟩
        rw [hsum_add]
        exact Submodule.add_mem _ hu_span ⟨αe, rfl⟩
      have hpair_mem : ∀ v : V_S,
          Pi.single (M := fun _ => ZMod 2) v 1 + Pi.single v₀ 1 ∈ LinearMap.range dV := by
        intro v
        have hvR : v.1 ∈ R := by rw [hRall]; exact v.2
        obtain ⟨_, hv_mem⟩ := Finset.mem_filter.mp hvR
        exact hv_mem.2
      have hβ_sum : β = ∑ v : V_S, β v • Pi.single (M := fun _ => ZMod 2) v 1 := by
        ext w
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single w
          (fun v _ hvw => by simp [Pi.single_eq_of_ne (Ne.symm hvw)])
          (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same, mul_one]
      have hβeq : β = ∑ v : V_S, β v • (Pi.single (M := fun _ => ZMod 2) v 1 + Pi.single v₀ 1) := by
        calc β = ∑ v : V_S, β v • Pi.single (M := fun _ => ZMod 2) v 1 := hβ_sum
          _ = (∑ v : V_S, β v • Pi.single (M := fun _ => ZMod 2) v 1) +
                (∑ v : V_S, β v) • Pi.single v₀ 1 := by
              change _ = _ + (sumV β) • _
              rw [hβ, zero_smul, add_zero]
          _ = ∑ v : V_S, β v • (Pi.single (M := fun _ => ZMod 2) v 1 + Pi.single v₀ 1) := by
              rw [Finset.sum_smul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [smul_add]
      rw [hβeq]
      exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (hpair_mem v)
  have hfin_eq : Module.finrank (ZMod 2) (LinearMap.range dF) =
      Module.finrank (ZMod 2) (LinearMap.ker dV) := by
    have hrF := LinearMap.finrank_range_add_finrank_ker dF
    have hrV := LinearMap.finrank_range_add_finrank_ker dV
    rw [hfin_ker_dF, Module.finrank_fintype_fun_eq_card] at hrF
    rw [hrange_dV, hfin_ker_sumV, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrV
    have hVpos : 1 ≤ (actV ends S).card := Finset.card_pos.mpr ⟨v₀.1, v₀.2⟩
    have hFpos : 1 ≤ Fintype.card F := Fintype.card_pos_iff.mpr ⟨f₀⟩
    omega
  have hrange_eq : LinearMap.range dF = LinearMap.ker dV :=
    Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  intro c hc
  rw [hcol3, Finset.mem_filter] at hc
  let α0 : E_S → ZMod 2 := fun e => enc0 (c e.1)
  let α1 : E_S → ZMod 2 := fun e => enc1 (c e.1)
  have hker0 : α0 ∈ LinearMap.ker dV := by
    rw [LinearMap.mem_ker]
    ext v
    simp only [dV, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, Pi.zero_apply, α0]
    have h01 := hc.2.2 _ (rot_mem hrot v.2 0).1 _ (rot_mem hrot v.2 1).1
      ⟨fun h => (by decide : (0 : Fin 3) ≠ 1) (rot_inj hcubic hrot v.2 h), v.1,
        (rot_mem hrot v.2 0).2, (rot_mem hrot v.2 1).2⟩
    have h12 := hc.2.2 _ (rot_mem hrot v.2 1).1 _ (rot_mem hrot v.2 2).1
      ⟨fun h => (by decide : (1 : Fin 3) ≠ 2) (rot_inj hcubic hrot v.2 h), v.1,
        (rot_mem hrot v.2 1).2, (rot_mem hrot v.2 2).2⟩
    have h20 := hc.2.2 _ (rot_mem hrot v.2 2).1 _ (rot_mem hrot v.2 0).1
      ⟨fun h => (by decide : (2 : Fin 3) ≠ 0) (rot_inj hcubic hrot v.2 h), v.1,
        (rot_mem hrot v.2 2).2, (rot_mem hrot v.2 0).2⟩
    exact (enc_sum_eq_zero _ _ _ h01 h12 h20).1
  have hker1 : α1 ∈ LinearMap.ker dV := by
    rw [LinearMap.mem_ker]
    ext v
    simp only [dV, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, Pi.zero_apply, α1]
    have h01 := hc.2.2 _ (rot_mem hrot v.2 0).1 _ (rot_mem hrot v.2 1).1
      ⟨fun h => (by decide : (0 : Fin 3) ≠ 1) (rot_inj hcubic hrot v.2 h), v.1,
        (rot_mem hrot v.2 0).2, (rot_mem hrot v.2 1).2⟩
    have h12 := hc.2.2 _ (rot_mem hrot v.2 1).1 _ (rot_mem hrot v.2 2).1
      ⟨fun h => (by decide : (1 : Fin 3) ≠ 2) (rot_inj hcubic hrot v.2 h), v.1,
        (rot_mem hrot v.2 1).2, (rot_mem hrot v.2 2).2⟩
    have h20 := hc.2.2 _ (rot_mem hrot v.2 2).1 _ (rot_mem hrot v.2 0).1
      ⟨fun h => (by decide : (2 : Fin 3) ≠ 0) (rot_inj hcubic hrot v.2 h), v.1,
        (rot_mem hrot v.2 2).2, (rot_mem hrot v.2 0).2⟩
    exact (enc_sum_eq_zero _ _ _ h01 h12 h20).2
  rw [← hrange_eq] at hker0 hker1
  obtain ⟨ψ0, hψ0⟩ := hker0
  obtain ⟨ψ1, hψ1⟩ := hker1
  refine ⟨fun f => pack4 (ψ0 f) (ψ1 f), ?_⟩
  intro e he u hu i hui
  have h0 : ψ0 (cr u (i + 2)) + ψ0 (cr u i) = enc0 (c e) := by
    rw [← hdF_eq ψ0 ⟨e, he⟩ ⟨u, hu⟩ i hui, hψ0]
  have h1 : ψ1 (cr u (i + 2)) + ψ1 (cr u i) = enc1 (c e) := by
    rw [← hdF_eq ψ1 ⟨e, he⟩ ⟨u, hu⟩ i hui, hψ1]
  exact xorCol_lift (c e) _ _ _ _ h0 h1


end
end VigneronHelpers

theorem Conjectures.ListEdgeColouring.PlanarCoboundaryVigneronElimination : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let ActV : SetE → Finset V := fun S => S.biUnion (fun e => (ends e).toFinset)
    let Cut : SetE → Finset V → SetE := fun S W => S.filter (fun e => (∃ u ∈ W, u ∈ ends e) ∧ ∃ v, v ∉ W ∧ v ∈ ends e)
    let Conn : SetE → Prop := fun S => S.Nonempty ∧ ∀ W ⊆ ActV S, W.Nonempty → W ≠ ActV S → (Cut S W).Nonempty
    let Cubic : SetE → Prop := fun S => S.Nonempty ∧ ∀ v ∈ ActV S, (Star S v).card = 3
    let TriSgn : Fin 3 → Fin 3 → Fin 3 → ℤ := fun a b d => if a + 1 = b ∧ b + 1 = d then 1 else -1
    let Col3 : SetE → Finset (E → Fin 3) := fun S => Finset.univ.filter (fun c => (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f)
    let Rot : SetE → (V → Fin 3 → E) → Prop := fun S ρ => ∀ v ∈ ActV S, Finset.univ.image (ρ v) = Star S v
    let ColSgn : SetE → (V → Fin 3 → E) → (E → Fin 3) → ℤ := fun S ρ c => ∏ v ∈ ActV S, TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))
    let SigSum : SetE → (V → Fin 3 → E) → ℤ := fun S ρ => ∑ c ∈ Col3 S, ColSgn S ρ c
    let XorCol : Fin 4 → Fin 4 → Fin 3 := fun x y => if x.val ^^^ y.val = 1 then 0 else if x.val ^^^ y.val = 2 then 1 else 2
    let OMap : SetE → (V → Fin 3 → E) → (F : Type) → (V → Fin 3 → F) → Prop := fun S ρ F cr =>
      ∀ e ∈ S, ∀ u v, u ≠ v → ends e = s(u, v) → ∀ i j : Fin 3, ρ u i = e → ρ v j = e →
        cr u i = cr v (j + 2) ∧ cr u (i + 2) = cr v j
    let FaceCob : SetE → (V → Fin 3 → E) → Prop := fun S ρ =>
      ∃ (F : Type) (cr : V → Fin 3 → F), OMap S ρ F cr ∧
        ∀ c ∈ Col3 S, ∃ φ : F → Fin 4, ∀ e ∈ S, ∀ u ∈ ActV S, ∀ i : Fin 3, ρ u i = e →
          φ (cr u (i + 2)) ≠ φ (cr u i) ∧ c e = XorCol (φ (cr u (i + 2))) (φ (cr u i))
    let PlMap : SetE → (V → Fin 3 → E) → Prop := fun S ρ =>
      ∃ (F : Type) (_ : Fintype F) (cr : V → Fin 3 → F), OMap S ρ F cr ∧
        (∀ f : F, ∃ v ∈ ActV S, ∃ i : Fin 3, cr v i = f) ∧ (ActV S).card + Fintype.card F = S.card + 2
    (Loop → ∀ (S : SetE) (ρ : V → Fin 3 → E), Conn S → Cubic S → Rot S ρ →
      (FaceCob S ρ →
        (∀ c ∈ Col3 S, ColSgn S ρ c = (-1 : ℤ) ^ ((ActV S).card / 2)) ∧
        (Plain S 3 → SigSum S ρ ≠ 0 ∧ ∀ L, Exact S 3 L → Sol S L)) ∧
      (PlMap S ρ → FaceCob S ρ))) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Star ActV Cut
    Conn Cubic TriSgn Col3 Rot ColSgn SigSum XorCol OMap FaceCob PlMap
    hloop S ρ hconn hcubic hrot
  constructor
  · rintro ⟨F, cr, homap, hcob⟩
    have hsign : ∀ c ∈ Col3 S, ColSgn S ρ c = (-1 : ℤ) ^ ((ActV S).card / 2) := by
      intro c hc
      obtain ⟨φ, hφ⟩ := hcob c hc
      exact vigneron_sign hloop hcubic.2 hrot homap c φ hφ
    refine ⟨hsign, ?_⟩
    rintro ⟨c0, hc0_prop, hc0_card⟩
    have hsig : SigSum S ρ ≠ 0 := by
      let k := (S.image c0).card
      let ι : S.image c0 → Fin 3 := fun x => Fin.castLE hc0_card ((S.image c0).equivFinOfCardEq rfl x)
      have hι_inj : Function.Injective ι := fun x y hxy =>
        ((S.image c0).equivFinOfCardEq rfl).injective (Fin.castLE_injective hc0_card hxy)
      let c : E → Fin 3 := fun e => if h : e ∈ S then ι ⟨c0 e, Finset.mem_image_of_mem c0 h⟩ else 0
      have hc_mem : c ∈ Col3 S := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun e he => by simp only [c, he, dite_false], ?_⟩
        intro e he f hf hadj
        simp only [c, he, hf, dite_true]
        intro hEq
        exact hc0_prop e he f hf hadj (congrArg Subtype.val (hι_inj hEq))
      have hsum_eq : SigSum S ρ = ((Col3 S).card : ℤ) * (-1 : ℤ) ^ ((ActV S).card / 2) := by
        calc SigSum S ρ = ∑ c' ∈ Col3 S, ColSgn S ρ c' := rfl
          _ = ∑ _c' ∈ Col3 S, (-1 : ℤ) ^ ((ActV S).card / 2) :=
            Finset.sum_congr rfl fun c' hc' => hsign c' hc'
          _ = ((Col3 S).card : ℤ) * (-1 : ℤ) ^ ((ActV S).card / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      apply mul_ne_zero
      · exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨c, hc_mem⟩).ne'
      · exact pow_ne_zero _ (by norm_num)
    refine ⟨hsig, fun L hL => ?_⟩
    exact Conjectures.ListEdgeColouring.NonzeroSigmaAlonTarsiElimination V E ends hloop S L hcubic hL (Or.inl ⟨ρ, hrot, hsig⟩)
  · rintro ⟨F, _, cr, homap, hsurj, heuler⟩
    refine ⟨F, cr, homap, ?_⟩
    exact plMap_implies_faceCob hloop hconn hcubic.2 hrot (Col3 S) rfl F cr homap hsurj heuler
