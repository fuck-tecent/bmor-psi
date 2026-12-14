import Mathlib

namespace Merel193


private theorem filtrationPart (p : ℕ) (L : Type) [AddCommGroup L]
    [Module.Free ℤ L] [Module.Finite ℤ L] (T : Submodule ℤ L) [Finite (L ⧸ T)]
    (_hp : Nat.Prime p) :
  let powers := fun j : ℕ => LinearMap.range (LinearMap.lsmul ℤ L ((p : ℤ)^j))
  ∀ s : ℕ, powers s ≤ T → (0 < s → ¬ powers (s-1) ≤ T) →
    ∀ j ≤ s, let Tj := T ⊔ powers j
             (∀ r : ℕ, powers r ≤ Tj ↔ j ≤ r) ∧
             (0 < j → ¬ powers (j-1) ≤ Tj) := by
  clear _hp
  intro powers s hs hmin j hj Tj
  have hm (k : ℕ) (x : L) : x ∈ powers k ↔ ∃ y : L, (p : ℤ)^k • y = x := by
    simp only [powers, LinearMap.mem_range, LinearMap.lsmul_apply]
  have hdesc (i k : ℕ) (hik : i ≤ k) : powers k ≤ powers i := by
    intro x hx
    obtain ⟨y, rfl⟩ := (hm k x).mp hx
    apply (hm i _).mpr
    refine ⟨(p : ℤ)^(k-i) • y, ?_⟩
    rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hik]
  have hrange (r : ℕ) : powers r ≤ Tj ↔ j ≤ r := by
    refine ⟨?_, fun h => (hdesc j r h).trans le_sup_right⟩
    intro hr
    by_contra! hlt
    apply hmin (by omega)
    intro x hx
    obtain ⟨y, rfl⟩ := (hm (s-1) x).mp hx
    let k := s - 1 - r
    have hk : k + r = s - 1 := by unfold k; omega
    have hk' : s ≤ k + j := by unfold k; omega
    have hy : (p : ℤ)^r • y ∈ T ⊔ powers j := hr ((hm r _).mpr ⟨y, rfl⟩)
    obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp hy
    have hv' : (p : ℤ)^k • v ∈ T := by
      apply hs
      apply hdesc s (k+j) hk'
      obtain ⟨z, rfl⟩ := (hm j v).mp hv
      exact (hm (k+j) _).mpr ⟨z, by rw [pow_add, mul_smul]⟩
    rw [← hk, pow_add, mul_smul, ← he, smul_add]
    exact T.add_mem (T.smul_mem _ hu) hv'
  refine ⟨hrange, fun hpos hle => ?_⟩
  have hh := (hrange (j-1)).mp hle
  omega

private theorem stablePart (p : ℕ) (D : Type) [AddCommGroup D] :
  ∀ s j : ℕ, (∀ x : D, (p^s : ℕ) • x = 0) →
    Set.range (fun x : D => (p^j : ℕ) • x) = Set.range (fun x : D => (p^(j+1) : ℕ) • x) →
    ∀ x : D, (p^j : ℕ) • x = 0 := by
  intro s j hs he x
  have hstep (y : D) : ∃ z : D, (p^(j+1) : ℕ) • z = (p^j : ℕ) • y := by
    have hy : (p^j : ℕ) • y ∈ Set.range (fun t : D => (p^j : ℕ) • t) := ⟨y, rfl⟩
    rw [he] at hy
    exact hy
  have hiter (k : ℕ) : ∃ y : D, (p^(k+j) : ℕ) • y = (p^j : ℕ) • x := by
    induction k with
    | zero => exact ⟨x, by rw [zero_add]⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨z, hz⟩ := hstep y
      refine ⟨z, ?_⟩
      rw [show k.succ + j = k + (j+1) by omega, pow_add p k (j+1), mul_smul, hz,
        ← mul_smul, ← pow_add, hy]
  obtain ⟨y, hy⟩ := hiter s
  rw [Nat.add_comm s j, pow_add, mul_smul, hs, smul_zero] at hy
  exact hy.symm

set_option maxHeartbeats 750000 in
private theorem snakePart (p : ℕ) (L : Type) [AddCommGroup L] [Module.Free ℤ L]
    [Module.Finite ℤ L] (T : Submodule ℤ L) [Finite (L ⧸ T)] (hp : Nat.Prime p) :
  let D := L ⧸ T
  let pD := LinearMap.lsmul ℤ D (p : ℤ)
  let K := LinearMap.ker pD
  let C := LinearMap.range pD
  let P := LinearMap.range (LinearMap.lsmul ℤ T (p : ℤ))
  let Q := LinearMap.range (LinearMap.lsmul ℤ L ((p : ℤ)^1))
  ∃ (δ : K →ₗ[ℤ] (T ⧸ P)) (f : (T ⧸ P) →ₗ[ℤ] (L ⧸ Q))
      (h : (L ⧸ Q) →ₗ[ℤ] (D ⧸ C)),
    (∀ (u : K) (x : L) (y : T), T.mkQ x = u.val → y.val = (p : ℤ) • x → δ u = P.mkQ y) ∧
    (∀ y : T, f (P.mkQ y) = Q.mkQ y.val) ∧
    (∀ x : L, h (Q.mkQ x) = C.mkQ (T.mkQ x)) ∧
    Function.Injective δ ∧ Function.Exact δ f ∧ Function.Exact f h ∧ Function.Surjective h := by
  classical
  intro D pD K C P Q
  have hQ (x : L) : x ∈ Q ↔ ∃ z : L, (p : ℤ) • z = x := by
    dsimp only [Q]
    rw [pow_one]
    exact LinearMap.mem_range
  have hPQ : P ≤ Q.comap T.subtype := by
    intro y hy
    obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
    exact (hQ _).mpr ⟨z.val, rfl⟩
  have hQC : Q ≤ C.comap T.mkQ := by
    intro x hx
    obtain ⟨z, rfl⟩ := (hQ x).mp hx
    exact ⟨T.mkQ z, (T.mkQ.map_smul (p : ℤ) z).symm⟩
  let f : (T ⧸ P) →ₗ[ℤ] (L ⧸ Q) := P.mapQ Q T.subtype hPQ
  let h : (L ⧸ Q) →ₗ[ℤ] (D ⧸ C) := Q.mapQ C T.mkQ hQC
  have hf (y : T) : f (P.mkQ y) = Q.mkQ y.val := rfl
  have hh (x : L) : h (Q.mkQ x) = C.mkQ (T.mkQ x) := rfl
  choose X hX using fun u : K => T.mkQ_surjective u.val
  have hPX (u : K) : (p : ℤ) • X u ∈ T := by
    apply (Submodule.Quotient.mk_eq_zero T).mp
    change T.mkQ ((p : ℤ) • X u) = 0
    rw [T.mkQ.map_smul, hX]
    exact u.property
  let Y (u : K) : T := ⟨(p : ℤ) • X u, hPX u⟩
  have hδ (u : K) (x : L) (y : T) (hx : T.mkQ x = u.val) (hy : y.val = (p : ℤ) • x) :
      P.mkQ (Y u) = P.mkQ y := by
    have ht : X u - x ∈ T := (Submodule.Quotient.eq T).mp ((hX u).trans hx.symm)
    apply (Submodule.Quotient.eq P).mpr
    refine ⟨⟨X u - x, ht⟩, ?_⟩
    apply Subtype.ext
    change (p : ℤ) • (X u - x) = (p : ℤ) • X u - y.val
    rw [smul_sub, hy]
  let δ : K →ₗ[ℤ] (T ⧸ P) :=
    { toFun := fun u => P.mkQ (Y u)
      map_add' := by
        intro u v
        rw [← P.mkQ.map_add]
        apply hδ (u + v) (X u + X v)
        · change T.mkQ (X u + X v) = u.val + v.val
          rw [map_add, hX, hX]
        · change (p : ℤ) • X u + (p : ℤ) • X v = (p : ℤ) • (X u + X v)
          exact (smul_add _ _ _).symm
      map_smul' := by
        intro r u
        change P.mkQ (Y (r • u)) = r • P.mkQ (Y u)
        rw [← P.mkQ.map_smul]
        apply hδ (r • u) (r • X u)
        · change T.mkQ (r • X u) = r • u.val
          rw [T.mkQ.map_smul, hX]
        · change r • ((p : ℤ) • X u) = (p : ℤ) • (r • X u)
          exact smul_comm _ _ _ }
  refine ⟨δ, f, h, hδ, hf, hh, ?_, ?_, ?_, ?_⟩
  · intro u v he
    change P.mkQ (Y u) = P.mkQ (Y v) at he
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq P).mp he
    have hval := congrArg (fun w : T => w.val) hz
    change (p : ℤ) • z.val = (p : ℤ) • X u - (p : ℤ) • X v at hval
    rw [← smul_sub] at hval
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have heq : z.val = X u - X v := smul_right_injective L hp0 hval
    apply Subtype.ext
    rw [← hX u, ← hX v]
    exact (Submodule.Quotient.eq T).mpr (heq ▸ z.property)
  · intro b
    constructor
    · intro hb
      obtain ⟨y, rfl⟩ := P.mkQ_surjective b
      rw [hf] at hb
      obtain ⟨x, hx⟩ := (hQ y.val).mp ((Submodule.Quotient.mk_eq_zero Q).mp hb)
      have hk : T.mkQ x ∈ K := by
        change (p : ℤ) • T.mkQ x = 0
        rw [← T.mkQ.map_smul, hx]
        exact (Submodule.Quotient.mk_eq_zero T).mpr y.property
      exact ⟨⟨T.mkQ x, hk⟩, hδ _ x y rfl hx.symm⟩
    · rintro ⟨u, rfl⟩
      change f (P.mkQ (Y u)) = 0
      rw [hf]
      exact (Submodule.Quotient.mk_eq_zero Q).mpr ((hQ _).mpr ⟨X u, rfl⟩)
  · intro b
    constructor
    · intro hb
      obtain ⟨x, rfl⟩ := Q.mkQ_surjective b
      rw [hh] at hb
      obtain ⟨d, hd⟩ := (Submodule.Quotient.mk_eq_zero C).mp hb
      obtain ⟨z, rfl⟩ := T.mkQ_surjective d
      change (p : ℤ) • T.mkQ z = T.mkQ x at hd
      have ht : x - (p : ℤ) • z ∈ T := by
        apply (Submodule.Quotient.eq T).mp
        exact hd.symm.trans (T.mkQ.map_smul (p : ℤ) z).symm
      let y : T := ⟨x - (p : ℤ) • z, ht⟩
      refine ⟨P.mkQ y, ?_⟩
      rw [hf]
      change Q.mkQ (x - (p : ℤ) • z) = Q.mkQ x
      have hz : Q.mkQ ((p : ℤ) • z) = 0 :=
        (Submodule.Quotient.mk_eq_zero Q).mpr ((hQ _).mpr ⟨z, rfl⟩)
      rw [map_sub, hz, sub_zero]
    · rintro ⟨b, rfl⟩
      obtain ⟨y, rfl⟩ := P.mkQ_surjective b
      have hy : T.mkQ y.val = 0 := (Submodule.Quotient.mk_eq_zero T).mpr y.property
      rw [hf, hh, hy, map_zero]
  · intro b
    obtain ⟨d, rfl⟩ := C.mkQ_surjective b
    obtain ⟨x, rfl⟩ := T.mkQ_surjective d
    exact ⟨Q.mkQ x, hh x⟩


private theorem cardSource {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module ℤ U] [Module ℤ V] (g : U →ₗ[ℤ] V) :
    Nat.card U = Nat.card (LinearMap.ker g) * Nat.card (LinearMap.range g) := by
  exact (Submodule.card_eq_card_quotient_mul_card (LinearMap.ker g)).trans
    (congrArg (Nat.card (LinearMap.ker g) * ·) (Nat.card_congr g.quotKerEquivRange.toEquiv))

private theorem cardPart (p : ℕ) (L : Type) [AddCommGroup L] [Module.Free ℤ L]
    [Module.Finite ℤ L] (T : Submodule ℤ L) [Finite (L ⧸ T)] (_hp : Nat.Prime p) :
    let D := L ⧸ T
    let pD := LinearMap.lsmul ℤ D (p : ℤ)
    let K := LinearMap.ker pD
    let C := LinearMap.range pD
    let P := LinearMap.range (LinearMap.lsmul ℤ T (p : ℤ))
    let Q := LinearMap.range (LinearMap.lsmul ℤ L ((p : ℤ)^1))
    ∀ (δ : K →ₗ[ℤ] (T ⧸ P)) (f : (T ⧸ P) →ₗ[ℤ] (L ⧸ Q))
      (h : (L ⧸ Q) →ₗ[ℤ] (D ⧸ C)),
      Function.Injective δ → Function.Exact δ f → Function.Exact f h → Function.Surjective h →
      Nat.card K = Nat.card (D ⧸ C) ∧ Nat.card (T ⧸ P) = Nat.card (L ⧸ Q) := by
  clear _hp
  intro D pD K C P Q δ f h hi hδf hfh hs
  have hk : Nat.card K = Nat.card (D ⧸ C) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card C from Nat.card_pos)
    calc
      _ = Nat.card K * Nat.card C := Nat.mul_comm _ _
      _ = Nat.card D := (cardSource pD).symm
      _ = _ := Submodule.card_eq_card_quotient_mul_card C
  refine ⟨hk, ?_⟩
  have hδ : Nat.card (LinearMap.ker f) = Nat.card K := by
    rw [hδf.linearMap_ker_eq]
    exact (Nat.card_congr (LinearEquiv.ofInjective δ hi).toEquiv).symm
  have hh : Nat.card ((L ⧸ Q) ⧸ LinearMap.ker h) = Nat.card (D ⧸ C) :=
    Nat.card_congr (h.quotKerEquivOfSurjective hs).toEquiv
  calc
    _ = Nat.card (LinearMap.ker f) * Nat.card (LinearMap.range f) := cardSource f
    _ = Nat.card (LinearMap.ker h) * Nat.card ((L ⧸ Q) ⧸ LinearMap.ker h) := by
      rw [hδ, hk, hh, hfh.linearMap_ker_eq, Nat.mul_comm]
    _ = _ := (Submodule.card_eq_card_quotient_mul_card (LinearMap.ker h)).symm


private theorem representationPart :
(∀ (F K V G : Type) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [AddCommGroup V] [Module K V] [Module F V] [IsScalarTower F K V]
    [FiniteDimensional K V] [Group G] (ρ : G →* (V ≃ₗ[K] V)),
  2 ≤ Module.finrank K V →
  (∀ W : Submodule K V, (∀ g x, x ∈ W → ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
  ¬ ∃ U₁ U₂ : Submodule F V, U₁ ≤ U₂ ∧
    (∀ g x, x ∈ U₁ → ρ g x ∈ U₁) ∧ (∀ g x, x ∈ U₂ → ρ g x ∈ U₂) ∧
    Module.finrank F (U₂ ⧸ U₁.comap U₂.subtype) = 1) := by
  intro F K V G _ _ _ _ _ _ _ _ _ _ ρ hd hirr
  rintro ⟨U₁,U₂,_,h₁,h₂,hq⟩
  let _ : FiniteDimensional F V := FiniteDimensional.trans F K V
  let Q := U₁.comap U₂.subtype
  obtain ⟨v,hv,hgen⟩ := finrank_eq_one_iff'.mp hq
  obtain ⟨x,rfl⟩ := Q.mkQ_surjective v
  have hx : x.val ∉ U₁ := fun h => hv (LinearMap.mem_ker.mp (by rw [Q.ker_mkQ]; exact h))
  have hx0 : x.val ≠ 0 := by
    intro he
    exact hx (he.symm ▸ U₁.zero_mem)
  have hev (g : G) : ∃ r : F, ρ g x.val - r • x.val ∈ U₁ := by
    let y : U₂ := ⟨ρ g x.val, h₂ g _ x.property⟩
    obtain ⟨r,hr⟩ := hgen (Q.mkQ y)
    have hh : y - r • x ∈ LinearMap.ker Q.mkQ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hr, sub_self]
    rw [Q.ker_mkQ] at hh
    exact ⟨r,hh⟩
  let St := fun A : Submodule F V => ∀ (g : G) (u : V), u ∈ A → ρ g u ∈ A
  obtain ⟨U,⟨hU,hu⟩,hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun A : Submodule F V => St A ∧ ∃ u ∈ A, u ≠ (0 : V))
    ⟨⊤, fun _ _ _ => Submodule.mem_top, x.val, Submodule.mem_top, hx0⟩
  obtain ⟨W,⟨hW,hW₁,hWx⟩,hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun A : Submodule F V => St A ∧ U₁ ≤ A ∧ x.val ∉ A) ⟨U₁,h₁,le_rfl,hx⟩
  have en : ∃ (c : K) (u : V), u ∈ U ∧ c • u ∉ W := by
    by_contra! h
    let P : Submodule K V :=
      Submodule.ofLinearComb (R := K) {z : V | ∀ c : K, c • z ∈ W}
        ⟨0, fun c => by simp⟩ (by
          intro z hz t ht a b c
          rw [smul_add, ← mul_smul, ← mul_smul]
          exact W.add_mem (hz (c*a)) (ht (c*b)))
    have hs : ∀ g z, z ∈ P → ρ g z ∈ P := by
      intro g z hz c
      rw [← map_smul]
      exact hW g _ (hz c)
    rcases hirr P hs with hP | hP
    · obtain ⟨u,hu',hne⟩ := hu
      have huP : u ∈ P := fun c => h c u hu'
      rw [hP, Submodule.mem_bot] at huP
      exact hne huP
    · have hxp : x.val ∈ P := hP.symm ▸ Submodule.mem_top
      exact hWx (by simpa only [one_smul] using hxp (1 : K))
  obtain ⟨c,u,hu',hcu⟩ := en
  let C : V →ₗ[F] V := Algebra.lsmul F F V c
  have hC (g : G) (z : V) : ρ g (C z) = C (ρ g z) := map_smul (ρ g) c z
  have hdis (z : V) (hz : z ∈ U) (hw : C z ∈ W) : z = 0 := by
    by_contra hn
    have st : St (U ⊓ W.comap C) := by
      intro g t ht
      refine ⟨hU g t ht.1, ?_⟩
      change C (ρ g t) ∈ W
      rw [← hC]
      exact hW _ _ ht.2
    have hl : U ≤ U ⊓ W.comap C := hmin ⟨st,z,⟨hz,hw⟩,hn⟩ inf_le_left
    exact hcu (hl hu').2
  have hin : x.val ∈ W ⊔ U.map C := by
    by_contra hn
    have st : St (W ⊔ U.map C) := by
      intro g t ht
      obtain ⟨w,hw,_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp ht
      rw [map_add,hC]
      exact Submodule.add_mem_sup (hW g w hw) (Submodule.mem_map.mpr ⟨_,hU g z hz,rfl⟩)
    have hl : W ⊔ U.map C ≤ W := hmax ⟨st,hW₁.trans le_sup_left,hn⟩ le_sup_left
    exact hcu (hl (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨u,hu',rfl⟩)))
  obtain ⟨w,hw,_,⟨z,hz,rfl⟩,he⟩ := Submodule.mem_sup.mp hin
  have hz0 : z ≠ 0 := by
    intro h
    rw [h,map_zero,add_zero] at he
    exact hWx (he ▸ hw)
  have hline (g : G) : ∃ r : F, ρ g z = r • z := by
    obtain ⟨r,hr⟩ := hev g
    have hh := hW₁ hr
    rw [← he, map_add, smul_add, hC] at hh
    refine ⟨r,sub_eq_zero.mp (hdis _ (U.sub_mem (hU _ _ hz) (U.smul_mem r hz)) ?_)⟩
    rw [map_sub, map_smul]
    convert W.sub_mem hh (W.sub_mem (hW g w hw) (W.smul_mem r hw)) using 1
    abel
  have hs : ∀ g t, t ∈ Submodule.span K ({z} : Set V) →
      ρ g t ∈ Submodule.span K ({z} : Set V) := by
    intro g t ht
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp ht
    obtain ⟨r,hr⟩ := hline g
    rw [map_smul, hr, ← IsScalarTower.algebraMap_smul K r z, ← mul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have hdim : Module.finrank K (Submodule.span K ({z} : Set V)) = 1 :=
    finrank_span_singleton hz0
  rcases hirr _ hs with hb | ht
  · rw [hb, finrank_bot] at hdim
    contradiction
  · rw [ht, finrank_top] at hdim
    omega

end Merel193

open Merel193 in
theorem Conjectures.Erdos.Merel2dRmConductorFiltrationAndSnake : (
(∀ (p : ℕ) (L : Type) [AddCommGroup L] [Module ℤ L] [Module.Free ℤ L]
    [Module.Finite ℤ L] (T : Submodule ℤ L) [Finite (L ⧸ T)], Nat.Prime p →
  let powers := fun j : ℕ => LinearMap.range (LinearMap.lsmul ℤ L ((p : ℤ)^j))
  (∀ s : ℕ, powers s ≤ T → (0 < s → ¬ powers (s-1) ≤ T) →
    ∀ j ≤ s, let Tj := T ⊔ powers j
             (∀ r : ℕ, powers r ≤ Tj ↔ j ≤ r) ∧
             (0 < j → ¬ powers (j-1) ≤ Tj)) ∧
  let D := L ⧸ T
  let pD := LinearMap.lsmul ℤ D (p : ℤ)
  let K := LinearMap.ker pD
  let C := LinearMap.range pD
  let P := LinearMap.range (LinearMap.lsmul ℤ T (p : ℤ))
  let Q := powers 1
  (∀ s j : ℕ, (∀ x : D, (p^s : ℕ) • x = 0) →
    Set.range (fun x : D => (p^j : ℕ) • x) = Set.range (fun x : D => (p^(j+1) : ℕ) • x) →
    ∀ x : D, (p^j : ℕ) • x = 0) ∧
  Nat.card K = Nat.card (D ⧸ C) ∧ Nat.card (T ⧸ P) = Nat.card (L ⧸ Q) ∧
  ∃ (δ : K →ₗ[ℤ] (T ⧸ P)) (f : (T ⧸ P) →ₗ[ℤ] (L ⧸ Q))
      (h : (L ⧸ Q) →ₗ[ℤ] (D ⧸ C)),
    (∀ (u : K) (x : L) (y : T), T.mkQ x = u.val → y.val = (p : ℤ) • x → δ u = P.mkQ y) ∧
    (∀ y : T, f (P.mkQ y) = Q.mkQ y.val) ∧
    (∀ x : L, h (Q.mkQ x) = C.mkQ (T.mkQ x)) ∧
    Function.Injective δ ∧ Function.Exact δ f ∧ Function.Exact f h ∧ Function.Surjective h) ∧
(∀ (F K V G : Type) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [AddCommGroup V] [Module K V] [Module F V] [IsScalarTower F K V]
    [FiniteDimensional K V] [Group G] (ρ : G →* (V ≃ₗ[K] V)),
  2 ≤ Module.finrank K V →
  (∀ W : Submodule K V, (∀ g x, x ∈ W → ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
  ¬ ∃ U₁ U₂ : Submodule F V, U₁ ≤ U₂ ∧
    (∀ g x, x ∈ U₁ → ρ g x ∈ U₁) ∧ (∀ g x, x ∈ U₂ → ρ g x ∈ U₂) ∧
    Module.finrank F (U₂ ⧸ U₁.comap U₂.subtype) = 1)) := by
  refine ⟨?_, representationPart⟩
  intro p L _ inst
  have hinst : inst = AddCommGroup.toIntModule L := Subsingleton.elim _ _
  subst inst
  intro _ _ T _ hp powers
  refine ⟨filtrationPart p L T hp, ?_⟩
  intro D pD K C P Q
  obtain ⟨δ,f,h,hδ,hf,hh,hi,he₁,he₂,hs⟩ := snakePart p L T hp
  obtain ⟨e₁,e₂⟩ := cardPart p L T hp δ f h hi he₁ he₂ hs
  exact ⟨stablePart p D, e₁, e₂, δ, f, h, hδ, hf, hh, hi, he₁, he₂, hs⟩
