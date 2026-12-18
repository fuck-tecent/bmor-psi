import Conjectures.Erdos.P389.Part040


                
section
open Finset

section
variable {V L : Type} (G : E396LiftGraph V L)

                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.mutual (E : Finset (V × L)) : Finset (V × L) := by
  classical
  exact E.filter fun e => G.turn e ∈ E

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mem_mutual {E : Finset (V × L)} {e : V × L} :
    e ∈ G.mutual E ↔ e ∈ E ∧ G.turn e ∈ E := by
  classical
  exact mem_filter

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mutual_loss [Fintype V] [Fintype L] {E : Finset (V × L)} {δ : ℝ}
    (hok : ∀ e ∈ E, G.ok e.1 e.2)
    (hl : (Fintype.card V:ℝ) * Fintype.card L - E.card ≤ δ * Fintype.card V * Fintype.card L) :
    (Fintype.card V:ℝ) * Fintype.card L - (G.mutual E).card ≤
      (2*δ) * Fintype.card V * Fintype.card L := by
  classical
  have hs : G.mutual E ⊆ E := fun _ h => (G.mem_mutual.mp h).1
  have ht (e) (he : e ∈ E) : G.turn (G.turn e) = e := G.turn_turn (hok e he)
  have hc : (E \ G.mutual E).card ≤ Eᶜ.card := by
    refine card_le_card_of_injOn G.turn ?_ ?_
    · intro e he
      obtain ⟨he,hne⟩ := mem_sdiff.mp he
      exact mem_compl.mpr fun h => hne (G.mem_mutual.mpr ⟨he,h⟩)
    · intro e he f hf h
      rw [← ht e (mem_sdiff.mp he).1,← ht f (mem_sdiff.mp hf).1,h]
  rw [card_sdiff_of_subset hs,card_compl] at hc
  have hh := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_sub (card_le_card hs),Nat.cast_sub (card_le_univ E),
    Fintype.card_prod,Nat.cast_mul] at hh
  linarith only [hl,hh]

end

variable {V A J C Y : Type} [Fintype A] [Fintype J] [Fintype V]
  {G : E396LiftGraph V (E396LiftLabel A J)} {R : E396LiftLaw G C}
  {Z T D r M K X k : ℕ} {H : R.Terminal Y D r} {σ η δ ε : ℝ}
  {U : Finset V} {d : V → Y} {π : A → ℕ} {q : V → ℕ}

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Terminal.Fit.periods_paired (h : H.Fit Z T σ η δ U d)
    (hr : ∀ a, (G.rev a).1 = a.2.1)
    (hπ : ∀ a, (π a).Prime) (hi : Function.Injective π)
    (hk : 0 < k) (hη : (Nat.log 2 X:ℝ) ≤ η * Fintype.card A)
    (hq : ∀ x ∈ U, 0 < q x ∧ (q x)^(k*2) ≤ X)
    (hM : 0 < M) (hK : 0 < K) (hs : ∀ a, Nat.Coprime (π a) K)
    (hm : K^(M*(k*2)) ≤ X) (hε : (K.primeFactors.card:ℝ) ≤ ε * M)
    (ht : ∀ x a, (x,a) ∈ G.mutual (G.periodEdges (H.satisfies d) π q U) →
      q x ∣ q (G.step x a) * K ∧ q (G.step x a) ∣ q x * K) :
    G.periodic U (H.satisfies d) π q X k (2*δ+ε) := by
  let E := G.periodEdges (H.satisfies d) π q U
  have hh (x : V) (hx : x ∈ U) :
      0 < q x ∧ (Nat.log 2 (q x):ℝ) ≤ η * Fintype.card A := by
    obtain ⟨hp,hb⟩ := hq x hx
    have hu : q x ≤ X := (Nat.le_self_pow (by positivity : k*2 ≠ 0) _).trans hb
    exact ⟨hp,(Nat.cast_le.mpr (Nat.log_mono_right hu)).trans hη⟩
  have he (e) (he : e ∈ E) : G.ok e.1 e.2 :=
    ((G.mem_periodEdges _ _ _).mp he).2.1
  have hemm (e) (he' : e ∈ G.mutual E) :
      0 < q e.1 ∧ 0 < q (G.step e.1 e.2) ∧ q e.1 ∣ q (G.step e.1 e.2) * K ∧
        q (G.step e.1 e.2) ∣ q e.1 * K := by
    obtain ⟨hx,_,hy,_⟩ := (G.mem_periodEdges _ _ _).mp (G.mem_mutual.mp he').1
    exact ⟨(hq _ hx).1,(hq _ hy).1,ht e.1 e.2 he'⟩
  obtain ⟨B,F,hF,hB,heq,hl⟩ := e396_lift_round_dvd hM hK (G.mutual E) Prod.fst
    (fun z => G.step z.1 z.2) q hemm
  have hsub : F ⊆ E := fun _ h => (G.mem_mutual.mp (hF h)).1
  refine ⟨B,F,hsub,?_,?_,?_⟩
  · intro x hx
    have hu := Nat.mul_pos (hq x hx).1 (pow_pos hK M)
    obtain ⟨hd,hb⟩ := hB x (hq x hx).1
    exact ⟨Nat.pos_of_dvd_of_pos hb hu,hd,
      e396_lift_period_power (Nat.le_of_dvd hu hb) (hq x hx).2 hm⟩
  · intro x a ha
    obtain ⟨hx,_,hy,_,h₁,h₂⟩ := (G.mem_periodEdges _ _ _).mp (hsub ha)
    have hc (z : A) (v : V) (hv : v ∈ U) (hz : ¬π z ∣ q v) : Nat.Coprime (π z) (B v) :=
      Nat.Coprime.of_dvd_right (hB v (hq v hv).1).2
        (((hπ z).coprime_iff_not_dvd.mpr hz).mul_right ((hs z).pow_right M))
    have he' : B x = B (G.step x a) := heq _ ha
    refine ⟨he',(hc _ _ hx h₁).mul_left ?_⟩
    rw [he']
    exact hc _ _ hy h₂
  · have hs' := (div_le_iff₀ (by positivity : 0 < (M:ℝ))).mpr hε
    refine (e396_lift_round_loss hM hF hl
      (G.mutual_loss he (h.period_edges hr hπ hi hh))).trans ?_
    gcongr

                                                                  
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Terminal.Fit.periods_forward (h : H.Fit Z T σ η δ U d)
    (hr : ∀ a, (G.rev a).1 = a.2.1)
    (hπ : ∀ a, (π a).Prime) (hi : Function.Injective π)
    (hk : 0 < k) (hη : (Nat.log 2 X:ℝ) ≤ η * Fintype.card A)
    (hq : ∀ x ∈ U, 0 < q x ∧ (q x)^(k*2) ≤ X)
    (hM : 0 < M) (hK : 0 < K) (hs : ∀ a, Nat.Coprime (π a) K)
    (hm : K^(M*(k*2)) ≤ X) (hε : (K.primeFactors.card:ℝ) ≤ ε * M)
    (ht : ∀ x ∈ U, ∀ a, G.ok x a → G.step x a ∈ U → H.satisfies d x a →
      q (G.step x a) ∣ q x * K * π a.2.1) :
    G.periodic U (H.satisfies d) π q X k (2*δ+ε) := by
  apply h.periods_paired hr hπ hi hk hη hq hM hK hs hm hε
  let E := G.periodEdges (H.satisfies d) π q U
  have hd (e) (he : e ∈ E) : q (G.step e.1 e.2) ∣ q e.1 * K := by
    obtain ⟨hx,ha,hy,hp,_,h₂⟩ := (G.mem_periodEdges _ _ _).mp he
    exact ((hπ _).coprime_iff_not_dvd.mpr h₂).symm.dvd_of_dvd_mul_right
      (ht _ hx _ ha hy hp)
  intro x a hmut
  obtain ⟨hl,hr'⟩ := G.mem_mutual.mp hmut
  obtain ⟨_,ha,_⟩ := (G.mem_periodEdges _ _ _).mp hl
  have hu : q (G.step (G.step x a) (G.rev a)) ∣ q (G.step x a) * K := hd _ hr'
  rw [(G.back _ _ ha).2] at hu
  exact ⟨hu,hd _ hl⟩
end

             
section
open Filter Finset Topology

variable {V A J C Y : Type} [Fintype A] [Fintype J] [Fintype V]
  {G : E396LiftGraph V (E396LiftLabel A J)} {R : E396LiftLaw G C}
  {Z T D r M K X k : ℕ} {H : R.Terminal Y D r} {σ η δ ε : ℝ}
  {U : Finset V} {d : V → Y} {π : A → ℕ} {q : V → ℕ}

                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Terminal.Fit.periods_one (h : H.Fit Z T σ η δ U d)
    (hr : ∀ a, (G.rev a).1 = a.2.1)
    (hπ : ∀ a, (π a).Prime) (hi : Function.Injective π)
    (hk : 0 < k) (hη : (Nat.log 2 X:ℝ) ≤ η * Fintype.card A)
    (hq : ∀ x ∈ U, 0 < q x ∧ (q x)^(k*2) ≤ X)
    (hM : 0 < M) (hK : 0 < K) (hs : ∀ a, Nat.Coprime (π a) K)
    (hm : K^(M*(k*2)) ≤ X) (hε : (K.primeFactors.card:ℝ) ≤ ε * M)
    (ht : G.transfers U (H.satisfies d) π q K) :
    G.periodic U (H.satisfies d) π q X k (2*δ+ε) := by
  apply h.periods_paired hr hπ hi hk hη hq hM hK hs hm hε
  let E := G.periodEdges (H.satisfies d) π q U
  have hd (e) (he : e ∈ E) : q e.1 ∣ q (G.step e.1 e.2) * K := by
    obtain ⟨hx,ha,hy,hp,h₁,_⟩ := (G.mem_periodEdges _ _ _).mp he
    exact ht _ hx _ ha hy hp h₁
  intro x a hmut
  obtain ⟨hl,hr'⟩ := G.mem_mutual.mp hmut
  obtain ⟨_,ha,_⟩ := (G.mem_periodEdges _ _ _).mp hl
  have hu : q (G.step x a) ∣ q (G.step (G.step x a) (G.rev a)) * K := hd _ hr'
  rw [(G.back _ _ ha).2] at hu
  exact ⟨hd _ hl,hu⟩


variable {w : E396Window} {F : w.A} {L P : ℕ → ℕ} {Q : ℕ → Finset ℕ}

                                                                     
                                                                    
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_period_one (hQ : w.StableBand F L P Q)
    (K k : ℕ) (hK : 0 < K) (hk : 0 < k) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ (V J C Y : Type) [Fintype V] [Fintype J]
      (G : E396LiftGraph V (E396LiftLabel (Q X) J))
      (R₀ : E396LiftLaw G C) (D r : ℕ) (H : R₀.Terminal Y D r)
      (Z T : ℕ) (σ δ : ℝ) (U : Finset V) (d : V → Y) (q : V → ℕ),
      H.Fit Z T σ η δ U d →
      (∀ a, (G.rev a).1 = a.2.1) →
      (∀ x ∈ U, 0 < q x ∧ (q x)^(k*2) ≤ X) →
      G.transfers U (H.satisfies d) Subtype.val q K →
      G.periodic U (H.satisfies d) Subtype.val q X k (2*δ+ε) := by
  filter_upwards [hQ.lift_period_data K k hK hη hε] with X h
  obtain ⟨hπ,hs,hηX,M,hp,hM',hh⟩ := h
  intro V J C Y _ _ G R₀ D r H Z T σ δ U d q hf hr hq htrans
  exact hf.periods_one hr hπ Subtype.val_injective hk hηX hq hp hK hs hM' hh htrans
end

                     
section
open Finset Filter Topology

variable {w : E396Window} {F : w.A} {L R : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    {ν : Type} [Fintype ν] {n : ℕ} {μ ι τ K : Fin n → Type}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ι i)] [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_period_exp (j : Fin n → ℕ) (k : ℕ) :=
  e396_lift_prefix_exp j n * (k*2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_period_cost (j : Fin n → ℕ) (k : ℕ) :=
  e396_lift_ops_power j (e396_lift_period_exp j k) 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_tower_period (hQ : w.StableBand F L R Q)
    (hL : w.superScale L) (T : ℕ) (hT : 0 < T) (σ : ℝ)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (k m : ℕ) (hk : 0 < k) (j : Fin n → ℕ) (hj : ∀ i, 0 < j i)
    (f : ∀ i, ι i → ν) (e : ∀ i, μ i → ν)
    (hcover : ∀ a, ∃ i, ∃ b, a = f i b)
    (hlower : ∀ i a, ∃ l < i, ∃ b, e i a = f l b)
    (B : ∀ i, E396LiftOps (μ i) (ι i) (τ i) (K i) (j i)) :
    ∀ᶠ X in w.base, let D := e396_lift_D T (R X) X
      ∀ (V J C Y : Type) [Fintype V] [Fintype J] [Nonempty J]
      (G : E396LiftGraph V (E396LiftLabel (Q X) J))
      (R₀ : E396LiftLaw G C) (r : ℕ) (H : R₀.Terminal Y D r)
      (U : Finset V) (d : V → Y) (δ : ℝ),
      H.Fit (Nat.log 2 X) T σ η δ U d →
      (∀ a, (G.rev a).1 = a.2.1) →
      ∀ (θ : V → ν → ℚ) (S : ℕ) (ξ : V → ℝ) (E : ℝ),
      (∀ i, Nonempty ((B i).Steps G U (H.satisfies d) Subtype.val
        (fun x => θ x ∘ f i) (fun x => θ x ∘ e i))) →
      G.geometric U Subtype.val ξ E → 0 ≤ E → E ≤ S → 0 < S →
      U.card ≤ X*S → S^(e396_lift_period_cost j k) ≤ X →
      (∀ x ∈ U, (X:ℝ) ≤ ξ x ∧ e396LiftDen (θ x) ≤ X^m) →
      G.periodic U (H.satisfies d) Subtype.val (fun x => e396LiftDen (θ x)) X k (2*δ+ε) := by

  obtain ⟨c,hc,h⟩ := e396_lift_prefix_den j hj f e hcover hlower B
  have hp := e396_lift_prefix_pos j n
  have hpos : 0 < e396_lift_period_exp j k := by unfold e396_lift_period_exp; positivity
  filter_upwards [hQ.lift_tower hL T hT σ _ m hpos j hj f e hcover hlower B,
    hQ.lift_period_one c k hc hk hη hε, hQ.lift_period_data c k hc hη hε] with X he hp' hu
  have hπ := hu.1
  intro D V J C Y _ _ _ G R₀ r H U d δ hfit hr θ S ξ E hB hgeo hE hE' hS hU hs hd
  obtain ⟨q,hq,hq'⟩ := h V (Q X) J G U (H.satisfies d) Subtype.val θ hπ hB
  have hsmall : ∀ x ∈ U, 0 < q x ∧ (q x)^(k*2) ≤ X := by
    intro x hx
    refine ⟨(hq' x).1,(Nat.pow_le_pow_left (hq' x).2.1 _).trans ?_⟩
    rw [←pow_mul]
    exact he V J C Y G R₀ r H U d η δ hfit θ S ξ E hB hgeo hE hE' hS hU hs
      x hx (hd x hx).1 (hd x hx).2
  exact (hp' V J C Y G R₀ D r H _ T σ δ U d q hfit hr hsmall hq).of_dvd
    (fun x _ => (hq' x).2.2)


variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_jet_period (hQ : w.StableBand F L R Q)
    (hL : w.superScale L) (T : ℕ) (hT : 0 < T) (σ : ℝ)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (k m : ℕ) (hk : 0 < k) (j : Fin n → ℕ) (hj : ∀ i, 0 < j i)
    (f : ∀ i, ι i → ν) (e : ∀ i, μ i → ν)
    (hcover : ∀ a, ∃ i, ∃ b, a = f i b)
    (hlower : ∀ i a, ∃ l < i, ∃ b, e i a = f l b)
    (B : ∀ i, E396LiftOps (μ i) (ι i) (τ i) (K i) (j i)) :
    ∀ᶠ X in w.base, let D := e396_lift_D T (R X) X
      ∀ (V J C κ : Type) [Fintype V] [Fintype J] [Nonempty J]
      (G : E396LiftGraph V (E396LiftLabel (Q X) J))
      (R₀ : E396LiftLaw G C) (r : ℕ) (H : R₀.JetSystems Ω κ D r)
      (U : Finset V) (d : V → E396Jet Ω) (δ : ℝ),
      H.terminal.Fit (Nat.log 2 X) T σ η δ U d →
      e396_jet_height (Fintype.card Ω) H.size ≤ ((X^m : ℕ):ℤ) →
      (∀ a, (G.rev a).1 = a.2.1) →
      ∀ (proj : ν → Ω) (S : ℕ) (ξ : V → ℝ) (E : ℝ),
      (∀ i, Nonempty ((B i).Steps G U (H.terminal.satisfies d) Subtype.val
        (fun x => (d x).coeff ∘ proj ∘ f i) (fun x => (d x).coeff ∘ proj ∘ e i))) →
      G.geometric U Subtype.val ξ E → 0 ≤ E → E ≤ S → 0 < S →
      U.card ≤ X*S → S^(e396_lift_period_cost j k) ≤ X →
      (∀ x ∈ U, (X:ℝ) ≤ ξ x) →
      G.periodic U (H.terminal.satisfies d) Subtype.val
        (fun x => e396LiftDen ((d x).coeff ∘ proj)) X k (2*δ+ε) := by

  filter_upwards [hQ.lift_tower_period hL T hT σ hη hε k m hk j hj f e hcover hlower B]
    with X he
  intro D V J C κ _ _ _ G R₀ r H U d δ hfit hsize hr proj S ξ E hB hgeo hE hE' hS hu hs hξ
  refine he V J C (E396Jet Ω) G R₀ r H.terminal U d δ hfit hr
    (fun x => (d x).coeff ∘ proj) S ξ E hB hgeo hE hE' hS hu hs ?_
  intro x hx
  have hd : (d x).den ≠ 0 ∧ (d x).bound (e396_jet_height (Fintype.card Ω) H.size) :=
    hfit.legal x hx
  exact ⟨hξ x hx,E396Jet.den_le proj hd.1 hd.2 hsize⟩


                      
end

                  
section
open Finset Matrix
open scoped Matrix

                                                                        
                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftPair (ν τ K : Type) (n : ℕ) where
  layer : ν → Fin n
  time : Fin n → ℕ
  aux : τ → ℕ
  pos : ∀ i, 0 < time i
  aux_pos : ∀ a, 0 < aux a
  fw : K → (ν ⊕ τ → ℝ) → ν → ℝ
  bw : K → (ν ⊕ τ → ℝ) → ν → ℝ
  fw_rank : ∀ k, E396WMap true (Sum.elim (fun a => (layer a).val + 1) aux)
    (fun a => (layer a).val + 1) (fw k)
  bw_rank : ∀ k, E396WMap true (Sum.elim (fun a => (layer a).val + 1) aux)
    (fun a => (layer a).val + 1) (bw k)
  fw_deg : ∀ k, E396WMap true (Sum.elim (time ∘ layer) (fun _ => 0))
    (time ∘ layer) (fw k)
  bw_deg : ∀ k, E396WMap true (Sum.elim (time ∘ layer) (fun _ => 0))
    (time ∘ layer) (bw k)

variable {ν τ K : Type} {n : ℕ} (B : E396LiftPair ν τ K n) (i : Fin n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396LiftPair.Low := {a : ν // B.layer a < i}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396LiftPair.Block := {a : ν // B.layer a = i}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftPair.deg (a : ν) := B.time (B.layer a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftPair.wt (a : B.Low i) := B.deg a.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftPair.pad (x : B.Low i → ℝ) (a : ν) : ℝ :=
  if h : B.layer a < i then x ⟨a,h⟩ else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftPair.extend (x : B.Low i ⊕ τ → ℝ) : ν ⊕ τ → ℝ :=
  Sum.elim (B.pad i (x ∘ Sum.inl)) (x ∘ Sum.inr)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftPair.advance (k : K) (x : B.Low i ⊕ τ → ℝ) (a : B.Low i) : ℝ :=
  B.fw k (B.extend i x) a.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftPair.target (k : K) (x : B.Low i ⊕ τ → ℝ) : ν ⊕ τ → ℝ :=
  Sum.elim (B.pad i (B.advance i k x)) (x ∘ Sum.inr)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftPair.error (k : K) (x : B.Low i ⊕ τ → ℝ) (a : B.Block i) : ℝ :=
  B.bw k (B.target i k x) a.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftPair.extend_poly :
    E396WMap true (Sum.elim (B.wt i) (fun _ => 0))
      (Sum.elim B.deg (fun _ => 0)) (B.extend i) := by
  rintro (a|a)
  · by_cases h : B.layer a < i
    · simp only [extend,Sum.elim_inl,pad,h,↓reduceDIte,Function.comp_apply]
      exact E396WPoly.var (w:=Sum.elim (B.wt i) (fun _ => 0)) (Sum.inl ⟨a,h⟩)
    simp only [extend,Sum.elim_inl,pad,h,↓reduceDIte]
    exact .zero
  exact E396WPoly.var (w:=Sum.elim (B.wt i) (fun _ => 0)) (Sum.inr a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftPair.advance_poly (k : K) :
    E396WMap true (Sum.elim (B.wt i) (fun _ => 0)) (B.wt i) (B.advance i k) :=
  fun a => (B.fw_deg k a.val).comp (B.extend_poly i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftPair.target_poly (k : K) :
    E396WMap true (Sum.elim (B.wt i) (fun _ => 0))
      (Sum.elim B.deg (fun _ => 0)) (B.target i k) := by
  rintro (a|a)
  · by_cases h : B.layer a < i
    · simp only [target,Sum.elim_inl,pad,h,↓reduceDIte]
      exact B.advance_poly i k ⟨a,h⟩
    simp only [target,Sum.elim_inl,pad,h,↓reduceDIte]
    exact .zero
  exact E396WPoly.var (w:=Sum.elim (B.wt i) (fun _ => 0)) (Sum.inr a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftPair.error_poly (k : K) :
    E396WMap true (Sum.elim (B.wt i) (fun _ => 0)) (fun _ => B.time i) (B.error i k) := by
  intro a
  have h := (B.bw_deg k a.val).comp (B.target_poly i k)
  rw [Function.comp_apply,a.property] at h
  exact h


variable [Fintype ν]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftPair.exists_row (k : K) (a : B.Block i) :
    ∃ b : B.Block i → ℚ, ∀ (y : ν → ℝ) (z : τ → ℝ),
      B.bw k (Sum.elim y z) a.val =
        B.bw k (Sum.elim (B.pad i (y ∘ Subtype.val)) z) a.val +
        ∑ l : B.Block i, (b l:ℝ) * y l.val := by
  classical
  let E (c : ν ⊕ τ) (l : B.Block i) : ℚ := if c = Sum.inl l.val then 1 else 0
  have hf := B.bw_rank k a.val
  simp only [a.property] at hf
  obtain ⟨b,hb⟩ := hf.layer_linear
    (by rintro (c|c); exact Nat.succ_pos _; exact B.aux_pos c) E
  refine ⟨b,?_⟩
  intro y z
  apply hb _ _ (y ∘ Subtype.val)
  · rintro (c|c) hc
    · have h : B.layer c < i := Nat.lt_of_succ_lt_succ hc
      simp only [Sum.elim_inl,pad,h,↓reduceDIte,Function.comp_apply]
    rfl
  rintro (c|c) hc
  · have h : B.layer c = i := Fin.ext (Nat.succ.inj hc)
    let l : B.Block i := ⟨c,h⟩
    rw [sum_eq_single l]
    · simp [pad,E,h,l]
    · intro u _ hu
      have hh : c ≠ u.val := fun he => hu (Subtype.ext he.symm)
      simp [E,hh]
    simp
  simp [E]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftPair.mat (k : K) : Matrix (B.Block i) (B.Block i) ℚ :=
  Matrix.of fun a => (B.exists_row i k a).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftPair.ops : E396LiftOps (B.Low i) (B.Block i) τ K (B.time i) where
  wt := B.wt i
  positive _ := B.pos _
  mat := B.mat i
  advance := B.advance i
  error := B.error i
  next_poly := B.advance_poly i
  err_poly := B.error_poly i


                      
end

                 
section
open Finset Matrix
open scoped Matrix

variable {ν τ K : Type} {n : ℕ} (B : E396LiftPair ν τ K n) (i : Fin n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftPair.scale (p : ℕ) (u : ν → ℚ) (a : ν) : ℝ :=
  (p:ℝ)^(B.deg a) * (u a:ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftPair.cut (x : ν → ℝ) (z : τ → ℝ) : B.Low i ⊕ τ → ℝ :=
  Sum.elim (x ∘ Subtype.val) z

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftPair.advance_cut (k : K) (x y : ν → ℝ) (z : τ → ℝ)
    (hf : B.fw k (Sum.elim x z) = y) :
    B.advance i k (B.cut i x z) = y ∘ Subtype.val := by
  funext a
  rw [←hf]
  apply (B.fw_rank k a.val).agree
  rintro (c|c) hc
  · have h : B.layer c < i := lt_of_le_of_lt (Nat.le_of_succ_le_succ hc : B.layer c ≤ B.layer a.val)
      a.property
    simp only [extend,Sum.elim_inl,pad,h,↓reduceDIte,cut,Function.comp_apply]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftPair.target_cut (k : K) (x y : ν → ℝ) (z : τ → ℝ)
    (hf : B.fw k (Sum.elim x z) = y) :
    B.target i k (B.cut i x z) = Sum.elim (B.pad i (y ∘ Subtype.val)) z := by
  rw [target,B.advance_cut i k x y z hf]
  rfl

variable [Fintype ν]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftPair.error_cut (k : K) (x y : ν → ℝ) (z : τ → ℝ)
    (hf : B.fw k (Sum.elim x z) = y) (hb : B.bw k (Sum.elim y z) = x)
    (a : B.Block i) :
    B.error i k (B.cut i x z) a = x a.val -
      ∑ l : B.Block i, (B.mat i k a l:ℝ) * y l.val := by
  have he := (B.exists_row i k a).choose_spec y z
  rw [hb] at he
  rw [error,B.target_cut i k x y z hf]
  exact eq_sub_of_add_eq he.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftPair.error_scale (k : K) (x y : ν → ℚ) (z : τ → ℝ)
    (p q : ℕ) (hf : B.fw k (Sum.elim (B.scale p x) z) = B.scale q y)
    (hb : B.bw k (Sum.elim (B.scale q y) z) = B.scale p x) (a : B.Block i) :
    B.error i k (B.cut i (B.scale p x) z) a =
      (((p:ℚ)^(B.time i)*x a.val -
        (q:ℚ)^(B.time i)*((B.mat i k) *ᵥ (y ∘ Subtype.val)) a:ℚ):ℝ) := by
  rw [B.error_cut i k _ _ z hf hb a]
  simp only [scale,deg,a.property,Matrix.mulVec,dotProduct,Function.comp_apply,Rat.cast_sub,
    Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_sum,mul_sum]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [l.property,mul_left_comm]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftPair.step (p q : ℕ) (u v : ν → ℚ) : Prop :=
  ∃ (k : K) (z : τ → ℤ),
    B.fw k (Sum.elim (B.scale p u) (fun a => (z a:ℝ))) = B.scale q v ∧
    B.bw k (Sum.elim (B.scale q v) (fun a => (z a:ℝ))) = B.scale p u

variable {V A J : Type} {G : E396LiftGraph V (E396LiftLabel A J)}
    {U : Finset V} {P : V → E396LiftLabel A J → Prop} {π : A → ℕ} {θ : V → ν → ℚ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftPair.steps [Nonempty K]
    (h : ∀ x ∈ U, ∀ a, G.ok x a → G.step x a ∈ U → P x a →
      B.step (π a.1) (π a.2.1) (θ x) (θ (G.step x a))) :
    Nonempty ((B.ops i).Steps G U P π (fun x => θ x ∘ Subtype.val) (fun x => θ x ∘ Subtype.val)) := by
  classical
  unfold step at h
  choose! k z hf hb using h
  refine ⟨k,z,?_,?_⟩
  · intro x hx a ha hy hp b
    exact congrFun (B.advance_cut i (k x a) _ _ _ (hf x hx a ha hy hp)) b
  intro x hx a ha hy hp b
  exact B.error_scale i (k x a) _ _ _ _ _ (hf x hx a ha hy hp) (hb x hx a ha hy hp) b

omit [Fintype ν] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftPair.cover (a : ν) :
    ∃ i : Fin n, ∃ b : B.Block i, a = b.val := ⟨B.layer a,⟨a,rfl⟩,rfl⟩

omit [Fintype ν] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftPair.lower (a : B.Low i) :
    ∃ l < i, ∃ b : B.Block l, a.val = b.val := ⟨B.layer a.val,a.property,⟨a.val,rfl⟩,rfl⟩


                      
end

                  
section
open Finset Filter Topology

variable {w : E396Window} {F : w.A} {L R : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    {ν : Type} [Fintype ν] {n : ℕ} {τ K : Type} [Fintype K] [Nonempty K]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_paired (hQ : w.StableBand F L R Q)
    (hL : w.superScale L) (T : ℕ) (hT : 0 < T) (σ : ℝ)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (k m : ℕ) (hk : 0 < k) (B : E396LiftPair ν τ K n) :
    ∀ᶠ X in w.base, let D := e396_lift_D T (R X) X
      ∀ (V J C Y : Type) [Fintype V] [Fintype J] [Nonempty J]
      (G : E396LiftGraph V (E396LiftLabel (Q X) J))
      (R₀ : E396LiftLaw G C) (r : ℕ) (H : R₀.Terminal Y D r)
      (U : Finset V) (d : V → Y) (δ : ℝ),
      H.Fit (Nat.log 2 X) T σ η δ U d →
      (∀ a, (G.rev a).1 = a.2.1) →
      ∀ (θ : V → ν → ℚ) (S : ℕ) (ξ : V → ℝ) (E : ℝ),
      (∀ x ∈ U, ∀ a, G.ok x a → G.step x a ∈ U → H.satisfies d x a →
        B.step a.1.val a.2.1.val (θ x) (θ (G.step x a))) →
      G.geometric U Subtype.val ξ E → 0 ≤ E → E ≤ S → 0 < S →
      U.card ≤ X*S → S^(e396_lift_period_cost B.time k) ≤ X →
      (∀ x ∈ U, (X:ℝ) ≤ ξ x ∧ e396LiftDen (θ x) ≤ X^m) →
      G.periodic U (H.satisfies d) Subtype.val (fun x => e396LiftDen (θ x)) X k (2*δ+ε) := by

  filter_upwards [hQ.lift_tower_period (τ:=fun _ => τ) (K:=fun _ => K)
    hL T hT σ hη hε k m hk B.time B.pos
    (fun i => (Subtype.val : B.Block i → ν)) (fun i => (Subtype.val : B.Low i → ν))
    B.cover B.lower (fun i => B.ops i)] with X he
  intro D V J C Y _ _ _ G R₀ r H U d δ hfit hr θ S ξ E hB
  exact he V J C Y G R₀ r H U d δ hfit hr θ S ξ E
    (fun i => B.steps i (θ:=θ) (π:=Subtype.val) hB)


                      
end

                 
section
open Finset Polynomial

variable {ι κ μ : Type} {rat : Bool} {w : ι → ℕ} {v : ℕ → κ → ℕ} {d : ℕ}
    {f : (ι → ℝ) → ℝ}

                                                                      
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.tower_rank (hf : E396WPoly rat w d f) (p : (κ → ℝ) → ι → ℝ[X])
    (hd : ∀ x i, (p x i).natDegree ≤ w i)
    (hp : ∀ m i j, E396WPoly rat (v m) (m*w i+j) (fun x => (p x i).coeff j)) :
    ∃ r : (κ → ℝ) → ℝ[X],
      (∀ x, (r x).natDegree ≤ d) ∧
      (∀ m j, E396WPoly rat (v m) (m*d+j) (fun x => (r x).coeff j)) ∧
      ∀ x t, (r x).eval t = f (fun i => (p x i).eval t) := by
  induction hf with
  | const a ha =>
    refine ⟨fun _ => C a,fun _ => by simp,fun m j => ?_,fun _ _ => by simp⟩
    cases j with
    | zero => simpa using E396WPoly.const (rat:=rat) (w:=v m) a ha
    | succ j => simp only [coeff_C,Nat.succ_ne_zero,↓reduceIte]; exact .zero
  | var i =>
    exact ⟨fun x => p x i,fun x => hd x i,fun m => hp m i,fun _ _ => rfl⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨r,hr,hc,he⟩ := h₁
    obtain ⟨s,hs,hb,ha⟩ := h₂
    exact ⟨fun x => r x + s x,fun x => (natDegree_add_le _ _).trans (max_le (hr x) (hs x)),
      fun m j => by simp only [coeff_add]; exact (hc m j).add (hb m j),
      fun x t => by simp only [eval_add,he,ha]⟩
  | @mul d e f g _ _ h₁ h₂ =>
    obtain ⟨r,hr,hc,he⟩ := h₁
    obtain ⟨s,hs,hb,ha⟩ := h₂
    refine ⟨fun x => r x * s x,fun x =>
      natDegree_mul_le.trans (Nat.add_le_add (hr x) (hs x)),fun m j => ?_,
      fun x t => by simp only [eval_mul,he,ha]⟩
    simp only [coeff_mul]
    refine E396WPoly.sum (antidiagonal j) (fun (i : ℕ × ℕ) x => (r x).coeff i.1 * (s x).coeff i.2) ?_
    intro i hi
    have hu := (hc m i.1).mul (hb m i.2)
    rw [add_add_add_comm,←Nat.mul_add,mem_antidiagonal.mp hi] at hu
    exact hu
  | mono _ h h₁ =>
    obtain ⟨r,hr,hc,he⟩ := h₁
    exact ⟨r,fun x => (hr x).trans h,
      fun m j => (hc m j).mono (Nat.add_le_add_right (Nat.mul_le_mul_left m h) _),he⟩
end

                
section
open Finset Polynomial
noncomputable section

variable {ι ν μ : Type} {v : ℕ → ν → ℕ} {w : ι → ℕ} {u : μ → ℕ}
    {f g : (ν → ℝ) → ℝ → ι → ℝ}

                                                                         
                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396TowerCurve (v : ℕ → ν → ℕ) (w : ι → ℕ) (f : (ν → ℝ) → ℝ → ι → ℝ) : Prop :=
  ∃ r : (ν → ℝ) → ι → ℝ[X], (∀ x i, (r x i).natDegree ≤ w i) ∧
    (∀ m i j, E396WPoly true (v m) (m*w i+j) (fun x => (r x i).coeff j)) ∧
    ∀ x t i, (r x i).eval t = f x t i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TowerCurve.jet {A : (ν → ℝ) → E396JetIdx w → ℝ}
    (h : ∀ m (j : E396JetIdx w), E396WPoly true (v m) (m*w j.1+j.2.val) (fun x => A x j)) :
    E396TowerCurve v w (fun x => e396_jet_curve w (A x)) := by
  refine ⟨fun x => e396_jet_expand w (A x),fun x => e396_jet_expand_degree w _,?_,
    fun _ _ _ => rfl⟩
  intro m i j
  by_cases hj : j < w i + 1
  · have hh (x : ν → ℝ) : (e396_jet_expand w (A x) i).coeff j = A x ⟨i,⟨j,hj⟩⟩ :=
      e396_rjet_expand_coeff (A x) ⟨i,⟨j,hj⟩⟩
    simp only [hh]
    exact h m ⟨i,⟨j,hj⟩⟩
  · have hh (x : ν → ℝ) : (e396_jet_expand w (A x) i).coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt ((e396_jet_expand_degree _ _ _).trans_lt
        (Nat.lt_of_not_ge (by omega)))
    simp only [hh]
    exact .zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TowerCurve.map (h : E396TowerCurve v w f) {F : (ι → ℝ) → μ → ℝ}
    (hF : E396WMap true w u F) : E396TowerCurve v u (fun x t => F (f x t)) := by
  obtain ⟨r,hd,hp,he⟩ := h
  choose q hq hq' hq'' using fun i => (hF i).tower_rank r hd hp
  refine ⟨fun x i => q i x,fun x i => hq i x,fun m i => hq' i m,fun x t i => ?_⟩
  rw [hq'']
  exact congrArg (fun z => F z i) (funext (he x t))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TowerCurve.pair (h : E396TowerCurve v w f) (h' : E396TowerCurve v w g) :
    E396TowerCurve v (Sum.elim w w) (fun x t => Sum.elim (f x t) (g x t)) := by
  obtain ⟨r,hd,hp,he⟩ := h
  obtain ⟨s,hd',hp',he'⟩ := h'
  refine ⟨fun x => Sum.elim (r x) (s x),?_,?_,?_⟩
  · rintro x (i|i); exact hd x i; exact hd' x i
  · rintro m (i|i); exact hp m i; exact hp' m i
  · rintro x t (i|i); exact he x t i; exact he' x t i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TowerCurve.clip (h : E396TowerCurve v w f) :
    E396TowerCurve v w (fun x _ => f x 0) := by
  obtain ⟨r,hd,hp,he⟩ := h
  refine ⟨fun x i => C ((r x i).eval 0),by simp,?_,by simp [he]⟩
  intro m i j
  cases j with
  | zero =>
    simp only [coeff_C_zero,← coeff_zero_eq_eval_zero]
    exact hp m i 0
  | succ j =>
    simp only [coeff_C,Nat.succ_ne_zero,↓reduceIte]
    exact .zero

variable {G : E396Nil ι}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TowerCurve.mul (h : E396TowerCurve v G.w f) (h' : E396TowerCurve v G.w g) :
    E396TowerCurve v G.w (fun x t => G.mul (f x t) (g x t)) :=
  (h.pair h').map G.mul_poly

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TowerCurve.inv (h : E396TowerCurve v G.w f) :
    E396TowerCurve v G.w (fun x t => G.inv (f x t)) :=
  h.map G.inv_poly

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396TowerCurve.positive (h : E396TowerCurve v G.w f) (x : ν → ℝ)
    (a : G.RJSlot) : ℝ := (h.choose x a.1).coeff (G.slotT a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TowerCurve.positive_poly (h : E396TowerCurve v G.w f) (m : ℕ) :
    E396WMap true (v m) (fun a => m*G.slotW a+G.slotT a) h.positive :=
  fun a => h.choose_spec.2.1 m a.1 (G.slotT a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TowerCurve.positive_eq (h : E396TowerCurve v G.w f)
    {x : ν → ℝ} {y : E396JetIdx G.w → ℝ}
    (he : ∀ t : ℚ, f x (t:ℝ) = e396_jet_curve G.w y (t:ℝ)) :
    h.positive x = G.posRead y := by
  funext a
  have hh : h.choose x a.1 = e396_jet_expand G.w y a.1 := by
    refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
      (Rat.cast_injective (α:=ℝ))).mono ?_)
    rintro _ ⟨t,rfl⟩
    exact (h.choose_spec.2.2 x _ _).trans (congrFun (he t) _)
  rw [positive,hh]
  exact e396_rjet_expand_coeff y ⟨a.1,a.2.succ⟩
end
end

                 
section
open Finset Polynomial
noncomputable section

variable {ι κ : Type} (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.TowerInput := G.RJSlot ⊕ E396JetIdx G.w

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.towerWeight (m : ℕ) : G.TowerInput → ℕ :=
  Sum.elim (fun a => m*G.slotW a+G.slotT a) (fun j => m*G.w j.1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.towerSource (x : G.TowerInput → ℝ) : ℝ → ι → ℝ :=
  e396_jet_curve G.w (G.posEmbed (x ∘ Sum.inl))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.towerData (D : ℕ) (x : G.TowerInput → ℝ) (j : E396JetIdx G.w) :=
  x (.inr j) * (↑((D^G.w j.1 : ℚ)⁻¹) : ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.towerFactor (D : ℕ) (x : G.TowerInput → ℝ) : ℝ → ι → ℝ :=
  e396_jet_curve G.w (G.towerData D x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.towerSource_poly : E396TowerCurve G.towerWeight G.w G.towerSource := by
  refine E396TowerCurve.jet (A := fun x => G.posEmbed (x ∘ Sum.inl)) ?_
  rintro m ⟨i,j⟩
  refine Fin.cases ?_ (fun u => ?_) j
  · simp only [posEmbed,Fin.cases_zero]
    exact .zero
  · simp only [posEmbed,Fin.cases_succ,Function.comp_apply]
    exact E396WPoly.var (w:=G.towerWeight m) (Sum.inl ⟨i,u⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.towerFactor_poly (D : ℕ) :
    E396TowerCurve G.towerWeight G.w (G.towerFactor D) := by
  refine E396TowerCurve.jet (A:=G.towerData D) ?_
  intro m j
  have hh := (E396WPoly.var (rat:=true) (w:=G.towerWeight m) (Sum.inr j)).mul
    (E396WPoly.ratCast (d:=0) ((D^G.w j.1:ℚ)⁻¹))
  exact hh.mono (Nat.le_add_right _ _)

variable {G} (P : G.RJAlphabet κ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.towerF (D : ℕ) (i : κ) (x : G.TowerInput → ℝ) (t : ℝ) :=
  P.Φ (P.rev i) (G.mul (G.mul (G.towerFactor D x t) (G.towerSource x t))
    (G.inv (G.towerFactor D x 0)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.towerB (D : ℕ) (i : κ) (x : G.TowerInput → ℝ) (t : ℝ) :=
  G.mul (G.inv (G.towerFactor D x t))
    (G.mul (P.Φ i (G.towerSource x t)) (G.towerFactor D x 0))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.towerF_poly (D : ℕ) (i : κ) :
    E396TowerCurve G.towerWeight G.w (P.towerF D i) :=
  (((G.towerFactor_poly D).mul G.towerSource_poly).mul
    (G.towerFactor_poly D).clip.inv).map (P.hΦ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.towerB_poly (D : ℕ) (i : κ) :
    E396TowerCurve G.towerWeight G.w (P.towerB D i) :=
  (G.towerFactor_poly D).inv.mul
    ((G.towerSource_poly.map (P.hΦ i)).mul (G.towerFactor_poly D).clip)
end
end

               
section
open Finset Polynomial
noncomputable section

variable {ι κ : Type} {G : E396Nil ι} {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_tower_time (k : ℕ) (i : Fin ((k+1)*(k+1))) : ℕ := i.val % (k+1) + 1

                                                                
                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.towerLayer (G : E396Nil ι) (hw : ∀ i, G.w i ≤ k)
    (a : G.RJSlot) : Fin ((k+1)*(k+1)) :=
  ⟨(k+1)*G.slotW a + a.2.val,by
    have hh := Nat.mul_le_mul_left (k+1) (G.slotW_le hw a)
    have ht := a.2.isLt.trans_le (hw a.1)
    rw [Nat.mul_succ (k+1) k]
    omega⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.towerLayer_succ (hw : ∀ i, G.w i ≤ k) (a : G.RJSlot) :
    (G.towerLayer hw a).val + 1 = (k+1)*G.slotW a + G.slotT a := by
  simp only [towerLayer,slotT,Nat.add_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.towerLayer_time (hw : ∀ i, G.w i ≤ k) (a : G.RJSlot) :
    e396_tower_time k (G.towerLayer hw a) = G.slotT a := by
  have ht := a.2.isLt.trans_le (hw a.1)
  simp only [towerLayer,e396_tower_time,Nat.mul_add_mod,
    Nat.mod_eq_of_lt (ht.trans (Nat.lt_succ_self _)),slotT]

variable {f : (G.TowerInput → ℝ) → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TowerCurve.tower_rank (h : E396TowerCurve G.towerWeight G.w f)
    (hw : ∀ i, G.w i ≤ k) :
    E396WMap true
      (Sum.elim (fun a => (G.towerLayer hw a).val + 1) (fun j => (k+1)*G.w j.1))
      (fun a => (G.towerLayer hw a).val + 1) h.positive := by
  simp only [E396Nil.towerLayer_succ]
  exact h.positive_poly (k+1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TowerCurve.tower_degree (h : E396TowerCurve G.towerWeight G.w f)
    (hw : ∀ i, G.w i ≤ k) :
    E396WMap true (Sum.elim (e396_tower_time k ∘ G.towerLayer hw) (fun _ => 0))
      (e396_tower_time k ∘ G.towerLayer hw) h.positive := by
  have he : e396_tower_time k ∘ G.towerLayer hw = G.slotT :=
    funext (E396Nil.towerLayer_time hw)
  rw [he]
  simpa only [E396Nil.towerWeight,Nat.zero_mul,Nat.zero_add] using h.positive_poly 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.towerPair (P : G.RJAlphabet κ) (hw : ∀ i, G.w i ≤ k) (D : ℕ) :
    E396LiftPair G.RJSlot (E396JetIdx G.w) κ ((k+1)*(k+1)) where
  layer := G.towerLayer hw
  time := e396_tower_time k
  aux := fun j => (k+1)*G.w j.1
  pos := fun _ => Nat.succ_pos _
  aux_pos := fun _ => Nat.mul_pos (Nat.succ_pos _) (G.pos _)
  fw := fun i => (P.towerF_poly D i).positive
  bw := fun i => (P.towerB_poly D i).positive
  fw_rank := fun i => (P.towerF_poly D i).tower_rank hw
  bw_rank := fun i => (P.towerB_poly D i).tower_rank hw
  fw_deg := fun i => (P.towerF_poly D i).tower_degree hw
  bw_deg := fun i => (P.towerB_poly D i).tower_degree hw

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.towerPair_deg (P : G.RJAlphabet κ) (hw : ∀ i, G.w i ≤ k)
    (D : ℕ) (a : G.RJSlot) : (P.towerPair hw D).deg a = G.slotT a :=
  E396Nil.towerLayer_time hw a
end
end

               
section
open Finset Polynomial
noncomputable section

variable {ι κ N : Type} [Group N] {G : E396Nil ι} (P : G.RJAlphabet κ)
    (R : G.RJets N) {k D Hgt : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.tower_scale (hw : ∀ i, G.w i ≤ k) (p : ℕ) (u : N) :
    (P.towerPair hw D).scale p (R.top u) = G.posRead (R.jet (R.scale (p:ℚ) u)) := by
  rw [R.read_jet]
  funext a
  rw [E396LiftPair.scale,P.towerPair_deg,E396Nil.RJets.top,E396Nil.RJets.top,R.coeff_scale,
    Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,mul_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.tower_source (hw : ∀ i, G.w i ≤ k) (p : ℕ) {u : N}
    (hu : R.clip u = 1) (z : E396JetIdx G.w → ℝ) :
    G.towerSource (Sum.elim ((P.towerPair hw D).scale p (R.top u)) z) =
      e396_jet_curve G.w (R.jet (R.scale (p:ℚ) u)) := by
  have hh : R.clip (R.scale (p:ℚ) u) = 1 := by
    rw [R.clip_iff,R.curve_scale,show (p:ℚ)*0 = 0 by simp]
    exact (R.clip_iff _).mp hu
  rw [towerSource,P.tower_scale R]
  change e396_jet_curve _ (G.posEmbed (G.posRead (R.jet _))) = _
  rw [R.read_jet,R.embed_jet hh]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.tower_data {γ : E396JetIdx G.w → ℝ} (h : E396JetHeight G.w D Hgt γ) :
    ∃ z : E396JetIdx G.w → ℤ, ∀ x : G.RJSlot → ℝ,
      G.towerFactor D (Sum.elim x (fun j => (z j:ℝ))) = e396_jet_curve G.w γ := by
  choose z hz using h.den
  refine ⟨z,fun x => congrArg (e396_jet_curve G.w) ?_⟩
  funext j
  simp only [towerData,Sum.elim_inr,hz,e396_jet_w,Rat.cast_inv,Rat.cast_pow,
    Rat.cast_natCast,Nat.cast_pow]
  have hD := h.posD
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.tower_step (hw : ∀ i, G.w i ≤ k)
    {γ : E396JetIdx G.w → ℝ} (h : E396JetHeight G.w D Hgt γ)
    {u v : N} (hu : R.clip u = 1) (hv : R.clip v = 1) (p q : ℕ) (i : κ)
    (he : ∀ t : ℚ, P.Φ i (R.curve v (q*t)) =
      G.mul (G.mul (e396_jet_curve G.w γ t) (R.curve u (p*t)))
        (G.inv (e396_jet_curve G.w γ 0))) :
    (P.towerPair hw D).step p q (R.top u) (R.top v) := by
  obtain ⟨z,hz⟩ := E396Nil.tower_data h
  refine ⟨i,z,?_,?_⟩
  · rw [P.tower_scale R hw q]
    apply (P.towerF_poly D i).positive_eq
    intro t
    rw [towerF,hz,P.tower_source R hw _ hu,R.curve_jet,R.curve_jet,R.curve_scale,
      R.curve_scale,← he]
    exact P.inv _ _
  · rw [P.tower_scale R hw p]
    apply (P.towerB_poly D i).positive_eq
    intro t
    rw [towerB,hz,P.tower_source R hw _ hv,R.curve_jet,R.curve_jet,R.curve_scale,
      R.curve_scale,he,G.assoc (G.mul _ _),G.inv_mul,G.mul_zero,G.inv_mul_cancel]
end
end

                
section
open Finset Polynomial
noncomputable section

variable {V A J κ N : Type} [Group N] {n k M D Hgt : ℕ} {G : E396Nil (Fin n)}
    {P : G.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    (B : E396Nil.RJGraph P W k M D Hgt) (R : G.RJets N)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.tower_one {x : V} {a : E396LiftLabel A J}
    (ha : W.ok x a) {u v : N} (hu : R.clip u = 1) (hv : R.clip v = 1)
    (he : (B.edge R x a).act v =
      (B.edge R x a).factor * u * (R.clip (B.edge R x a).factor)⁻¹) :
    (P.towerPair B.hw D).step (B.label a.1) (B.label a.2.1) (R.top u) (R.top v) := by
  refine P.tower_step R B.hw (B.height x a ha) hu hv _ _ (B.j x a) ?_
  intro t
  have hh := congrArg (fun z => R.curve z ((B.label a.1:ℚ)*t)) he
  have hp := (B.primes a.1).pos
  simp only [B.edge_act,R.curve_mul,R.curve_inv,R.curve_clip,B.edge_factor R ha,
    Rat.cast_mul,Rat.cast_natCast,Rat.cast_zero,zero_div] at hh
  rw [show (B.label a.2.1:ℚ) / B.label a.1 * (B.label a.1*t) = B.label a.2.1*t by field_simp,
    show (B.label a.1:ℝ) * t / B.label a.1 = t by field_simp] at hh
  exact hh

                                                                      
                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.tower_steps [Nonempty κ] {U : Finset V}
    {E : V → E396LiftLabel A J → Prop} {θ : V → N} (hc : ∀ x ∈ U, R.clip (θ x) = 1)
    (he : ∀ x ∈ U, ∀ a, W.ok x a → W.step x a ∈ U → E x a →
      (B.edge R x a).act (θ (W.step x a)) =
        (B.edge R x a).factor * θ x * (R.clip (B.edge R x a).factor)⁻¹)
    (i : Fin ((k+1)*(k+1))) :
    let T := P.towerPair B.hw D
    Nonempty ((T.ops i).Steps W U E B.label
      (fun x => R.top (θ x) ∘ (Subtype.val : T.Block i → G.RJSlot))
      (fun x => R.top (θ x) ∘ (Subtype.val : T.Low i → G.RJSlot))) := by
  intro T
  refine T.steps i (θ:=fun x => R.top (θ x)) ?_
  exact fun x hx a ha hy hp => B.tower_one R ha (hc x hx) (hc _ hy) (he x hx a ha hy hp)
end
end

                  
section
open Finset Filter Topology
noncomputable section

variable {V A J κ N K : Type} [Group N] {n k M D Hgt Dpath r : ℕ} {G : E396Nil (Fin n)}
    {P : G.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    (B : E396Nil.RJGraph P W k M D Hgt) (R : G.RJets N) (h : B.Ready)
    (ht : (G.template k).threshold ≤ M)
    [Fintype V] [Fintype A] [Fintype J] [Nonempty A] [Nonempty J] [LinearOrder (G.RJIndex k)]
    {C : (B.features R h ht).Checks K} (L : C.Recovery Dpath r M)
    {Z T Y : ℕ} {σ η δ : ℝ} {U : Finset V} {d : V → E396Jet (G.RJIndex k)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.tower_den
    (fit : L.terminal.Fit Z T σ η δ U d) (hT : 0 < T) (hz : T ≤ Z^2)
    (hb : e396_jet_height (Fintype.card (G.RJIndex k)) L.size ≤ (Y:ℤ))
    (x : V) (hx : x ∈ U) :
    e396LiftDen (R.top ((B.features R h ht).decode (d x))) ≤ Y := by
  obtain ⟨hd,hb',_,he⟩ := L.present fit hT hz _ hx
  let proj := E396Monom.single (G.slotW_le B.hw)
  have heq : R.top ((B.features R h ht).decode (d x)) = fun a => (d x).coeff (proj a) := by
    funext a
    refine Eq.trans ?_ (congrFun he (proj a))
    exact (E396Monom.valQ_single _ a _).symm
  rw [heq]
  exact E396Jet.den_le proj hd hb' hb

omit [Fintype A] [Fintype J] [Nonempty A] [Nonempty J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.tower_recovery [Nonempty κ] (U : Finset V)
    (d : V → E396Jet (G.RJIndex k)) (i : Fin ((k+1)*(k+1))) :
    let T := P.towerPair B.hw D
    let θ := fun x => R.top ((B.features R h ht).decode (d x))
    Nonempty ((T.ops i).Steps W U (L.terminal.satisfies d) B.label
      (fun x => θ x ∘ (Subtype.val : T.Block i → G.RJSlot))
      (fun x => θ x ∘ (Subtype.val : T.Low i → G.RJSlot))) := by
  exact B.tower_steps R (U:=U) (θ:=fun x => (B.features R h ht).decode (d x))
    (E:=L.terminal.satisfies d) (fun _ _ => (B.features R h ht).decode_base _)
    (fun _ _ _ _ _ he => he.2.2) i
end
end

                
section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wpoly_mono {d e : ℕ} (hde : d ≤ e) {a : (ι → ℕ) → ℝ}
    (ha : e396_wcoeffs d a) : e396_wpoly e a = e396_wpoly d a := by
  funext x
  symm
  apply sum_subset (fun j hj => e396_windices_mem.mpr ((e396_windices_mem.mp hj).trans hde))
  intro j _ hj
  rw [ha j (lt_of_not_ge (mt e396_windices_mem.mpr hj)),zero_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wpoly_add (d : ℕ) (a b : (ι → ℕ) → ℝ) (x : ι → ℝ) :
    e396_wpoly d (a+b) x = e396_wpoly d a x + e396_wpoly d b x := by
  simp only [e396_wpoly,Pi.add_apply,add_mul,sum_add_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wmul (d e : ℕ) (a b : (ι → ℕ) → ℝ) (j : ι → ℕ) :=
  ∑ r ∈ e396_windices ι d, ∑ s ∈ e396_windices ι e, if j = r+s then a r * b s else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wmul_coeffs (d e : ℕ) (a b : (ι → ℕ) → ℝ) :
    e396_wcoeffs (d+e) (e396_wmul d e a b) := by
  intro j hj
  refine sum_eq_zero fun r hr => sum_eq_zero fun s hs => ?_
  have hne : j ≠ r+s := by
    intro he
    rw [he,e396_wdeg_add] at hj
    exact (Nat.not_lt_of_ge (Nat.add_le_add (e396_windices_mem.mp hr)
      (e396_windices_mem.mp hs))) hj
  exact ite_eq_right hne

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wpoly_mul (d e : ℕ) (a b : (ι → ℕ) → ℝ) (x : ι → ℝ) :
    e396_wpoly (d+e) (e396_wmul d e a b) x = e396_wpoly d a x * e396_wpoly e b x := by
  unfold e396_wpoly e396_wmul
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hm : r+s ∈ e396_windices ι (d+e) := by
    rw [e396_windices_mem,e396_wdeg_add]
    exact Nat.add_le_add (e396_windices_mem.mp hr) (e396_windices_mem.mp hs)
  rw [sum_eq_single_of_mem (r+s) hm]
  · rw [ite_eq_left rfl,e396_wprod_add]
    ring
  intro j _ hne
  simp [hne]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wsingle {d : ℕ} (j : ι → ℕ) (a : ℝ) (hj : e396_wdeg j ≤ d) :
    ∃ b : (ι → ℕ) → ℝ, e396_wcoeffs d b ∧ ∀ x, e396_wpoly d b x = a * e396_wprod j x := by
  refine ⟨fun k => if k = j then a else 0,?_,?_⟩
  · intro k hk
    have hne : k ≠ j := by intro he; rw [he] at hk; omega
    exact ite_eq_right hne
  intro x
  rw [e396_wpoly,sum_eq_single_of_mem j (e396_windices_mem.mpr hj),ite_eq_left rfl]
  intro k _ hne
  simp [hne]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.expand {v : ι → ℕ} {rat : Bool} {d : ℕ} {f : (ι → ℝ) → ℝ}
    (hf : E396WPoly rat v d f) (hv : ∀ i, 0 < v i) :
    ∃ a : (ι → ℕ) → ℝ, e396_wcoeffs d a ∧ ∀ x, e396_wpoly d a x = f x := by
  induction hf with
  | const a _ =>
    obtain ⟨b,hb,he⟩ := e396_wsingle (ι:=ι) (d:=0) 0 a (by simp [e396_wdeg])
    exact ⟨b,hb,fun x => by simpa [e396_wprod] using he x⟩
  | var i =>
    obtain ⟨b,hb,he⟩ := e396_wsingle (d:=v i) (Pi.single i 1) 1
      (by rw [e396_wdeg_single]; exact hv i)
    exact ⟨b,hb,fun x => by simpa [e396_wprod_single] using he x⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨a,ha,he⟩ := h₁
    obtain ⟨b,hb,hf⟩ := h₂
    exact ⟨a+b, fun j hj => by simp [ha j hj,hb j hj],fun x => by
      rw [e396_wpoly_add,he,hf]⟩
  | @mul d e _ _ _ _ h₁ h₂ =>
    obtain ⟨a,_,he⟩ := h₁
    obtain ⟨b,_,hf⟩ := h₂
    exact ⟨e396_wmul d e a b,e396_wmul_coeffs _ _ _ _,fun x => by
      rw [e396_wpoly_mul,he,hf]⟩
  | mono _ h h₁ =>
    obtain ⟨a,ha,he⟩ := h₁
    exact ⟨a,fun j hj => ha j (h.trans_lt hj),by rw [e396_wpoly_mono h ha]; exact he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wprod_poly {rat : Bool} (j : ι → ℕ) :
    E396WPoly rat (fun _ => 1) (e396_wdeg j) (e396_wprod j) := by
  have hh (S : Finset ι) :
      E396WPoly rat (fun _ : ι => 1) (∑ i ∈ S, j i) (fun x => ∏ i ∈ S, x i ^ j i) := by
    induction S using Finset.induction_on with
    | empty => simp only [sum_empty,prod_empty]; exact .one
    | insert i S hi ih =>
      rw [sum_insert hi]
      simp only [prod_insert hi]
      have hp := (E396WPoly.var (rat:=rat) (w:=fun _ : ι => 1) i).pow (j i)
      rw [one_mul] at hp
      exact hp.mul ih
  exact hh univ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wpoly_poly {rat : Bool} (d : ℕ) (a : (ι → ℕ) → ℝ)
    (ha : rat = true → ∀ j, ∃ r : ℚ, (r:ℝ) = a j) :
    E396WPoly rat (fun _ => 1) d (e396_wpoly d a) := by
  apply E396WPoly.sum _ (fun j x => a j * e396_wprod j x)
  intro j hj
  exact .mono ((E396WPoly.const (a j) (fun h => ha h j)).mul (e396_wprod_poly j))
    (by simpa using e396_windices_mem.mp hj)
end

                
section
open Finset Filter Topology
open scoped BigOperators
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wprod_scale (j N : ι → ℕ) (x : ι → ℝ) :
    e396_wprod j (fun i => (N i : ℝ) * x i) = e396_wweight N j * e396_wprod j x := by
  simp [e396_wprod,e396_wweight,mul_pow,prod_mul_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_winteger (d : ℕ) (z : (ι → ℕ) → ℤ) :=
  e396_wpoly d (fun j => (z j : ℝ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_winteger_poly (d : ℕ) (z : (ι → ℕ) → ℤ) :
    E396RPoly (fun _ => 1) d (e396_winteger d z) :=
  e396_wpoly_poly d _ fun _ j => ⟨z j,by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_winteger_eval (d : ℕ) (z : (ι → ℕ) → ℤ)
    (x : ι → ℝ) (hx : e396_intPoint x) :
    ∃ r : ℤ, (r:ℝ) = e396_winteger d z x := by
  choose t ht using hx
  refine ⟨∑ j ∈ e396_windices ι d, z j * ∏ i, t i ^ j i,?_⟩
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_prod,Int.cast_pow,ht,
    e396_winteger,e396_wpoly,e396_wprod]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wfactor {d q : ℕ} {a : (ι → ℕ) → ℝ} {C : ℝ} {N : ι → ℕ}
    (h : e396_wcontrol 1 q C N a) :
    ∃ (z : (ι → ℕ) → ℤ) (b : (ι → ℕ) → ℝ), (∀ j, |b j| ≤ max C 1) ∧
      ∀ x : ι → ℝ,
        q * e396_wpoly d a (fun i => (N i : ℝ) * x i) =
        e396_winteger d z (fun i => (N i : ℝ) * x i) + e396_wpoly d b x := by
  let z (j : ι → ℕ) := round (q * a j)
  let b (j : ι → ℕ) := (q*a j - z j) * e396_wweight N j
  refine ⟨z,b,?_,?_⟩
  · intro j
    unfold b z
    rw [abs_mul,abs_of_nonneg (e396_wweight_nonneg _ _)]
    by_cases hj : j = 0
    · subst j
      refine le_trans ?_ (le_max_right _ _)
      have hh := abs_sub_round (q * a (0 : ι → ℕ))
      have he : e396_wweight N 0 = 1 := by simp [e396_wweight,e396_wprod]
      rw [he,mul_one]
      exact hh.trans (by norm_num)
    refine le_trans ?_ (le_max_left _ _)
    exact (by rw [← e396_wdist_eq]; exact h j (Nat.pos_of_ne_zero (mt e396_wdeg_eq_zero.mp hj)))
  intro x
  unfold e396_winteger e396_wpoly
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold b
  rw [e396_wprod_scale]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.weyl {α : Type*} (w : Ultrafilter α)
    {v : ι → ℕ} {rat : Bool} (hv : ∀ i, 0 < v i) (d : ℕ)
    {N : α → ι → ℕ} (hN : ∀ i, Tendsto (fun X => N X i) (w : Filter α) atTop)
    {f : α → (ι → ℝ) → ℝ} (hf : ∀ X, E396WPoly rat v d (f X))
    (h : ¬ Tendsto (fun X => 𝔼 x ∈ e396_wbox (N X), lowDigitChar (f X (e396_wcast x)))
        (w : Filter α) (𝓝 0)) :
    ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 < C ∧ ∀ᶠ X in (w : Filter α),
      ∃ (z : (ι → ℕ) → ℤ) (b : (ι → ℕ) → ℝ), (∀ j, |b j| ≤ C) ∧
        ∀ x : ι → ℝ,
          q * f X (fun i => (N X i : ℝ) * x i) =
          e396_winteger d z (fun i => (N X i : ℝ) * x i) + e396_wpoly d b x := by
  choose a ha he using fun X => (hf X).expand hv
  obtain ⟨δ,hd,hδ⟩ := e396_weyl_bias w h
  obtain ⟨q,C,M,hq,_,hw⟩ := e396_weyl_control ι d hd
  refine ⟨q,max C 1,hq,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  have hm : ∀ᶠ X in (w : Filter α), ∀ i, M+1 ≤ N X i :=
    eventually_all.mpr fun i => (hN i).eventually_ge_atTop (M+1)
  filter_upwards [hδ,hm] with X hp hn
  have hpos := e396_wbox_pos (N:=N X) (fun i => Nat.succ_pos M |>.trans_le (hn i))
  rw [expect_eq_sum_div_card,norm_div,norm_natCast,le_div_iff₀ hpos] at hp
  have hh := hw _ (fun i => (Nat.le_succ _).trans (hn i)) _ (ha X)
    (by simpa only [e396_wphase,he X] using hp)
  simpa only [he X] using e396_wfactor (d:=d) hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wpoly_abs (d : ℕ) (b : (ι → ℕ) → ℝ) {C R : ℝ}
    (hb : ∀ j, |b j| ≤ C) (hR : 1 ≤ R)
    {x : ι → ℝ} (hx : ∀ i, |x i| ≤ R) :
    |e396_wpoly d b x| ≤ (e396_windices ι d).card * (C * R^d) := by
  have hh (j : ι → ℕ) (hj : j ∈ e396_windices ι d) : |e396_wprod j x| ≤ R^d := by
    rw [e396_wprod,Finset.abs_prod]
    refine le_trans ?_ (pow_le_pow_right₀ hR (e396_windices_mem.mp hj))
    rw [e396_wdeg,← Finset.prod_pow_eq_pow_sum]
    apply prod_le_prod₀ (fun i _ => abs_nonneg _)
    intro i _
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
  have hc := (abs_nonneg (b 0)).trans (hb 0)
  rw [e396_wpoly]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hi (j : ι → ℕ) (hj : j ∈ e396_windices ι d) :
      |b j * e396_wprod j x| ≤ C * R^d := by
    rw [abs_mul]
    exact mul_le_mul (hb j) (hh j hj) (abs_nonneg _) hc
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hi
end

                   
section
open Finset

variable {V A J N : Type} [Group N]
    {G : E396LiftGraph V (E396LiftLabel A J)} {H : E396LiftTransport G N}
    {n k M s t a b : ℕ} {x y z : V} {f g : E396LiftAction N}
    (C : H.Coordinates n k M)

                                                                 
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftTransport.Coordinates.Clearance (a b : ℕ) where
  good : N → ℕ → ℕ → Prop
  init : good 1 1 1
  step : ∀ x y f, H.Link x y f → ∀ u c d, good u c d →
    ∃ r : ℕ, 0 < r ∧ r ≤ M^b ∧ good (f.act u * f.factor) (a*c) (r*d)
  zero : ∀ u c d, good u c d → ∀ i, ∃ z : ℤ, (z:ℚ) = c * (C.coord u i).coeff 0
  coeff : ∀ u c d, good u c d → ∀ i j, 0 < j → j ≤ k →
    ∃ z : ℤ, (z:ℚ) = d * (C.coord u i).coeff j

variable {C} (D : C.Clearance a b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.Clearance.control (h : H.Chain s x y f) :
    ∃ d : ℕ, 0 < d ∧ d ≤ M^(b*s) ∧ D.good f.factor (a^s) d := by
  induction h with
  | nil => exact ⟨1,by omega,by simp,by simpa only [pow_zero,E396LiftAction.empty] using D.init⟩
  | cons hl hi ih =>
    obtain ⟨d,hd,hu,hg⟩ := ih
    obtain ⟨r,hr,hv,he⟩ := D.step _ _ _ hl _ _ _ hg
    refine ⟨r*d,Nat.mul_pos hr hd,?_,?_⟩
    · rw [Nat.mul_succ,add_comm,pow_add]
      exact Nat.mul_le_mul hv hu
    rw [pow_succ']
    exact he

include D in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.Clearance.constantForm (h : H.Chain s x y f)
    (ht : s ≤ t) (i : Fin n) : ∃ z : ℤ, (z:ℚ) = (a^t:ℕ) * (C.coord f.factor i).coeff 0 := by
  obtain ⟨d,_,_,hd⟩ := D.control h
  obtain ⟨z,hz⟩ := D.zero _ _ _ hd i
  refine ⟨(a^(t-s):ℕ)*z,?_⟩
  rw [Int.cast_mul,hz,← mul_assoc,Int.cast_natCast,← Nat.cast_mul,← pow_add,Nat.sub_add_cancel ht]

include D in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.Clearance.positive (hm : 0 < M) (h : H.Chain s x y f)
    (ht : s ≤ t) (i : Fin n) : ∃ d : ℕ, 0 < d ∧ d ≤ M^(b*t) ∧
    ∀ j, 0 < j → j ≤ k → ∃ z : ℤ, (z:ℚ) = d * (C.coord f.factor i).coeff j := by
  obtain ⟨d,hd,hu,hg⟩ := D.control h
  exact ⟨d,hd,hu.trans (Nat.pow_le_pow_right hm (Nat.mul_le_mul_left b ht)),
    D.coeff _ _ _ hg i⟩
end

              
section
open Finset Function
open scoped BigOperators Classical

section

variable {X : Type} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_soft_sign (b : Bool) : ℝ := if b then 1 else -1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_soft_prob (r : ℝ) (b : Bool) : ℝ :=
  (2 + e396_soft_sign b * r) / 4

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_soft_cell (s : Fin d → X → ℝ) (x : X) (σ : Fin d → Bool) : ℝ :=
  ∏ i, e396_soft_prob (s i x) (σ i)

variable [Fintype X]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_soft_mass (μ : X → ℝ) (s : Fin d → X → ℝ) (σ : Fin d → Bool) : ℝ :=
  ∑ x, μ x * e396_soft_cell s x σ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_soft_mean (μ f : X → ℝ) (s : Fin d → X → ℝ) (σ : Fin d → Bool) : ℝ :=
  (∑ x, μ x * e396_soft_cell s x σ * f x) / e396_soft_mass μ s σ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_soft_apply (μ f : X → ℝ) (s : Fin d → X → ℝ) (x : X) : ℝ :=
  ∑ σ, e396_soft_cell s x σ * e396_soft_mean μ f s σ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_soft_energy (μ f : X → ℝ) (s : Fin d → X → ℝ) : ℝ :=
  ∑ σ, e396_soft_mass μ s σ * (e396_soft_mean μ f s σ)^2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_prob_sum (r : ℝ) : ∑ b, e396_soft_prob r b = 1 := by
  simp [e396_soft_prob, e396_soft_sign]
  ring

omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_cell_sum (s : Fin d → X → ℝ) (x : X) :
    ∑ σ, e396_soft_cell s x σ = 1 := by
  unfold e396_soft_cell
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => Bool)
      (fun i b => e396_soft_prob (s i x) b)]
  simp only [e396_soft_prob_sum, prod_const_one]

omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_cell_lower {s : Fin d → X → ℝ} (hs : ∀ i x, |s i x| ≤ 1) (x : X)
    (σ : Fin d → Bool) : (1 / 4 : ℝ)^d ≤ e396_soft_cell s x σ := by
  rw [← show ∏ _i : Fin d, (1 / 4 : ℝ) = (1 / 4 : ℝ)^d by simp]
  refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => ?_)
  have h := abs_le.mp (hs i x)
  unfold e396_soft_prob e396_soft_sign
  split <;> linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_mass_lower {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    {s : Fin d → X → ℝ} (hs : ∀ i x, |s i x| ≤ 1) (σ : Fin d → Bool) :
    (1 / 4 : ℝ)^d ≤ e396_soft_mass μ s σ := by
  calc
    _ = ∑ x, μ x * (1 / 4 : ℝ)^d := by rw [← sum_mul, h1, one_mul]
    _ ≤ _ := sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
      (e396_soft_cell_lower hs x σ) (hμ x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_mass_sum {μ : X → ℝ} (h1 : ∑ x, μ x = 1)
    (s : Fin d → X → ℝ) : ∑ σ, e396_soft_mass μ s σ = 1 := by
  unfold e396_soft_mass
  rw [sum_comm]
  simp only [← mul_sum, e396_soft_cell_sum, mul_one, h1]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_mass_pos {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    {s : Fin d → X → ℝ} (hs : ∀ i x, |s i x| ≤ 1) (σ : Fin d → Bool) :
    0 < e396_soft_mass μ s σ :=
  lt_of_lt_of_le (by positivity) (e396_soft_mass_lower hμ h1 hs σ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_mean_mul {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (f : X → ℝ) {s : Fin d → X → ℝ} (hs : ∀ i x, |s i x| ≤ 1) (σ : Fin d → Bool) :
    e396_soft_mean μ f s σ * e396_soft_mass μ s σ =
    ∑ x, μ x * e396_soft_cell s x σ * f x :=
  div_mul_cancel₀ _ (e396_soft_mass_pos hμ h1 hs σ).ne'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_estimate_mean {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    {s : Fin d → X → ℝ} (hs : ∀ i x, |s i x| ≤ 1)
    {f ν : X → ℝ} (hf : ∀ x, |f x| ≤ ν x) {η : ℝ} (hη : 0 ≤ η) (σ : Fin d → Bool)
    (hν : ∑ x, μ x * e396_soft_cell s x σ * (ν x - 1) ≤ η * (1/4:ℝ)^d) :
    |e396_soft_mean μ f s σ| ≤ 1 + η := by
  apply le_of_mul_le_mul_right _ (e396_soft_mass_pos hμ h1 hs σ)
  rw [← abs_of_pos (e396_soft_mass_pos hμ h1 hs σ), ← abs_mul, e396_soft_mean_mul hμ h1 f hs]
  rw [abs_of_pos (e396_soft_mass_pos hμ h1 hs σ)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, μ x * e396_soft_cell s x σ * ν x := by
      refine sum_le_sum fun x _ => ?_
      have hc : 0 ≤ μ x * e396_soft_cell s x σ :=
        mul_nonneg (hμ x) ((show 0 ≤ (1/4:ℝ)^d by positivity).trans
          (e396_soft_cell_lower hs x σ))
      rw [abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (hf x) hc
    _ = e396_soft_mass μ s σ + ∑ x, μ x * e396_soft_cell s x σ * (ν x - 1) := by
      unfold e396_soft_mass
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ e396_soft_mass μ s σ + η * e396_soft_mass μ s σ :=
      (add_le_add) le_rfl (hν.trans (mul_le_mul_of_nonneg_left
        (e396_soft_mass_lower hμ h1 hs σ) hη))
    _ = _ := by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_apply_bound {μ f : X → ℝ} {s : Fin d → X → ℝ}
    (hs : ∀ i x, |s i x| ≤ 1) {B : ℝ} (hB : ∀ σ, |e396_soft_mean μ f s σ| ≤ B)
    (x : X) : |e396_soft_apply μ f s x| ≤ B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ σ, e396_soft_cell s x σ * B := by
      refine sum_le_sum fun σ _ => ?_
      have hc : 0 ≤ e396_soft_cell s x σ :=
        le_trans (by positivity) (e396_soft_cell_lower hs x σ)
      rw [abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (hB σ) hc
    _ = B := by rw [← sum_mul, e396_soft_cell_sum, one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_energy_bounds {μ f : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    {s : Fin d → X → ℝ} (hs : ∀ i x, |s i x| ≤ 1)
    {B : ℝ} (hB : ∀ σ, |e396_soft_mean μ f s σ| ≤ B) :
    0 ≤ e396_soft_energy μ f s ∧ e396_soft_energy μ f s ≤ B^2 := by
  constructor
  · exact sum_nonneg fun σ _ => mul_nonneg (e396_soft_mass_pos hμ h1 hs σ).le (sq_nonneg _)
  · calc
      _ ≤ ∑ σ, e396_soft_mass μ s σ * B^2 := by
        exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
          (sq_le_sq.mpr ((hB σ).trans (le_abs_self B))) (e396_soft_mass_pos hμ h1 hs σ).le
      _ = B^2 := by rw [← sum_mul, e396_soft_mass_sum h1, one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_pair {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (f g : X → ℝ) {s : Fin d → X → ℝ} (hs : ∀ i x, |s i x| ≤ 1) :
    ∑ x, μ x * f x * e396_soft_apply μ g s x =
      ∑ σ, e396_soft_mass μ s σ * e396_soft_mean μ f s σ * e396_soft_mean μ g s σ := by
  simp only [e396_soft_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_comm (e396_soft_mass μ s σ), e396_soft_mean_mul hμ h1 f hs, sum_mul]
  exact sum_congr rfl fun x _ => by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_symmetric {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (f g : X → ℝ) {s : Fin d → X → ℝ} (hs : ∀ i x, |s i x| ≤ 1) :
    ∑ x, μ x * f x * e396_soft_apply μ g s x =
    ∑ x, μ x * g x * e396_soft_apply μ f s x := by
  rw [e396_soft_pair hμ h1 f g hs, e396_soft_pair hμ h1 g f hs]
  exact sum_congr rfl fun σ _ => by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_energy_eq {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (f : X → ℝ) {s : Fin d → X → ℝ} (hs : ∀ i x, |s i x| ≤ 1) :
    e396_soft_energy μ f s = ∑ x, μ x * f x * e396_soft_apply μ f s x := by
  rw [e396_soft_pair hμ h1 f f hs]
  exact sum_congr rfl fun σ _ => by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_jensen {μ f : X → ℝ} {s : Fin d → X → ℝ}
    (hs : ∀ i x, |s i x| ≤ 1) (x : X) :
    (e396_soft_apply μ f s x)^2 ≤ ∑ σ, e396_soft_cell s x σ * (e396_soft_mean μ f s σ)^2 := by
  let a := e396_soft_apply μ f s x
  have ha : a = ∑ σ, e396_soft_cell s x σ * e396_soft_mean μ f s σ := rfl
  calc
    _ = 2 * a * (∑ σ, e396_soft_cell s x σ * e396_soft_mean μ f s σ) -
        a^2 * (∑ σ, e396_soft_cell s x σ) := by
      rw [← ha, e396_soft_cell_sum]
      change a^2 = _
      ring
    _ ≤ _ := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun σ _ => ?_
      have hc : 0 ≤ e396_soft_cell s x σ :=
        le_trans (by positivity) (e396_soft_cell_lower hs x σ)
      nlinarith only [mul_nonneg hc (sq_nonneg (e396_soft_mean μ f s σ - a))]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_contraction {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (f : X → ℝ) {s : Fin d → X → ℝ} (hs : ∀ i x, |s i x| ≤ 1) :
    ∑ x, μ x * (e396_soft_apply μ f s x)^2 ≤ ∑ x, μ x * f x * e396_soft_apply μ f s x := by
  rw [← e396_soft_energy_eq hμ h1 f hs]
  refine (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
    (e396_soft_jensen (μ := μ) (f := f) hs x) (hμ x))).trans ?_
  simp only [e396_soft_energy, e396_soft_mass, mul_sum, sum_mul]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun σ _ => sum_congr rfl fun x _ => by ring)

end
end

                
section
open Finset Function
open scoped BigOperators Classical

section

variable {X : Type} [Fintype X] {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_soft_reward (μ f : X → ℝ) (s : Fin d → X → ℝ)
    (a : (Fin d → Bool) → ℝ) : ℝ :=
  ∑ x, μ x * ∑ σ, e396_soft_cell s x σ * (2 * f x * a σ - (a σ)^2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_reward_gap {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (f : X → ℝ) {s : Fin d → X → ℝ} (hs : ∀ i x, |s i x| ≤ 1) (a : (Fin d → Bool) → ℝ) :
    e396_soft_energy μ f s - e396_soft_reward μ f s a =
      ∑ σ, e396_soft_mass μ s σ * (e396_soft_mean μ f s σ - a σ)^2 := by
  unfold e396_soft_reward e396_soft_energy
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset X)), ← sum_sub_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have h := e396_soft_mean_mul hμ h1 f hs σ
  have he : ∑ x, μ x * (e396_soft_cell s x σ * (2 * f x * a σ - (a σ)^2)) =
      e396_soft_mean μ f s σ * e396_soft_mass μ s σ * (2 * a σ) -
      e396_soft_mass μ s σ * (a σ)^2 := by
    rw [h, e396_soft_mass, sum_mul, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [he]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_reward_le {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (f : X → ℝ) {s : Fin d → X → ℝ} (hs : ∀ i x, |s i x| ≤ 1) (a : (Fin d → Bool) → ℝ) :
    e396_soft_reward μ f s a ≤ e396_soft_energy μ f s := by
  apply sub_nonneg.mp
  rw [e396_soft_reward_gap hμ h1 f hs]
  exact sum_nonneg fun σ _ => mul_nonneg (e396_soft_mass_pos hμ h1 hs σ).le (sq_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_reward_max {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (f : X → ℝ) {s : Fin d → X → ℝ} (hs : ∀ i x, |s i x| ≤ 1) :
    e396_soft_reward μ f s (e396_soft_mean μ f s) = e396_soft_energy μ f s := by
  symm
  apply sub_eq_zero.mp
  rw [e396_soft_reward_gap hμ h1 f hs]
  simp

omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_cell_cons (s : Fin d → X → ℝ) (b : X → ℝ) (x : X) (σ : Fin d → Bool)
    (τ : Bool) :
    e396_soft_cell (Fin.cons b s) x (Fin.cons τ σ) =
      e396_soft_prob (b x) τ * e396_soft_cell s x σ := by
  unfold e396_soft_cell
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_gain (x a b t : ℝ) :
    (∑ τ, e396_soft_prob b τ *
      (2 * x * (a + t * e396_soft_sign τ) - (a + t * e396_soft_sign τ)^2)) =
      (2 * x * a - a^2) + t * ((x - a)*b) - t^2 := by
  simp [e396_soft_prob, e396_soft_sign]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_soft_adjust (a : (Fin d → Bool) → ℝ) (t : ℝ)
    (σ : Fin (d+1) → Bool) : ℝ :=
  a (fun i => σ i.succ) + t * e396_soft_sign (σ 0)

omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_step_site (s : Fin d → X → ℝ) (b : X → ℝ) (x : X)
    (a : (Fin d → Bool) → ℝ) (f t : ℝ) :
    (∑ σ, e396_soft_cell (Fin.cons b s) x σ *
      (2 * f * e396_soft_adjust a t σ - (e396_soft_adjust a t σ)^2)) =
    (∑ σ, e396_soft_cell s x σ * (2 * f * a σ - (a σ)^2)) +
      t * ((f - ∑ σ, e396_soft_cell s x σ * a σ) * b x) - t^2 := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).sum_comp, Fintype.sum_prod_type, sum_comm]
  change (∑ σ : Fin d → Bool, ∑ τ : Bool,
    e396_soft_cell (Fin.cons b s) x (Fin.cons τ σ) *
      (2 * f * e396_soft_adjust a t (Fin.cons τ σ) -
        (e396_soft_adjust a t (Fin.cons τ σ))^2)) = _
  calc
    _ = ∑ σ, e396_soft_cell s x σ * ((2 * f * a σ - (a σ)^2) +
        t * ((f - a σ)*b x) - t^2) := by
      refine sum_congr rfl fun σ _ => ?_
      rw [← e396_soft_gain, mul_sum]
      refine sum_congr rfl fun τ _ => ?_
      simp only [e396_soft_cell_cons, e396_soft_adjust, Fin.cons_zero, Fin.cons_succ]
      ring
    _ = _ := by
      have h : (f - ∑ σ, e396_soft_cell s x σ * a σ) =
          ∑ σ, e396_soft_cell s x σ * (f - a σ) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, e396_soft_cell_sum, one_mul]
      have h' : (∑ σ, e396_soft_cell s x σ * t^2) = t^2 := by
        rw [← sum_mul, e396_soft_cell_sum, one_mul]
      conv_rhs => rw [h, ← h', sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun σ _ => by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_soft_corr (μ f : X → ℝ) (s : Fin d → X → ℝ) (b : X → ℝ) : ℝ :=
  ∑ x, μ x * ((f x - e396_soft_apply μ f s x) * b x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_reward_step {μ : X → ℝ} (h1 : ∑ x, μ x = 1)
    (f : X → ℝ) (s : Fin d → X → ℝ) (b : X → ℝ) (t : ℝ) :
    e396_soft_reward μ f (Fin.cons b s) (e396_soft_adjust (e396_soft_mean μ f s) t) =
      e396_soft_reward μ f s (e396_soft_mean μ f s) + t * e396_soft_corr μ f s b - t^2 := by
  unfold e396_soft_reward e396_soft_corr e396_soft_apply
  simp only [e396_soft_step_site]
  have h : (∑ x, μ x * t^2) = t^2 := by rw [← sum_mul, h1, one_mul]
  conv_rhs => rw [← h, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_cons_bound {s : Fin d → X → ℝ} (hs : ∀ i x, |s i x| ≤ 1)
    {b : X → ℝ} (hb : ∀ x, |b x| ≤ 1) : ∀ i x, |(Fin.cons b s : Fin (d+1) → X → ℝ) i x| ≤ 1 := by
  intro i x
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hb x
  | succ i => simpa only [Fin.cons_succ] using hs i x

                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_energy_step {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (f : X → ℝ) {s : Fin d → X → ℝ} (hs : ∀ i x, |s i x| ≤ 1) {b : X → ℝ}
    (hb : ∀ x, |b x| ≤ 1) :
    e396_soft_energy μ f s + (e396_soft_corr μ f s b)^2 / 4 ≤
      e396_soft_energy μ f (Fin.cons b s) := by
  let t := e396_soft_corr μ f s b / 2
  have ha := e396_soft_reward_le hμ h1 f (e396_soft_cons_bound hs hb)
    (e396_soft_adjust (e396_soft_mean μ f s) t)
  rw [e396_soft_reward_step h1, e396_soft_reward_max hμ h1 f hs] at ha
  unfold t at ha
  nlinarith only [ha]

end
end

                 
section
open Finset Function
open scoped BigOperators Classical

section

variable {X : Type} [Fintype X]

                                                                               
                                                                            
                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_regular {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (f g : X → ℝ) (D : Set (X → ℝ)) (hD : ∀ b ∈ D, ∀ x, |b x| ≤ 1)
    {N : ℕ} {B η : ℝ} (hη : 0 ≤ η) (hN : 8 * B^2 < N * η^2)
    (hB : ∀ d ≤ N, ∀ s : Fin d → X → ℝ, (∀ i, s i ∈ D) →
      ∀ σ, |e396_soft_mean μ f s σ| ≤ B ∧ |e396_soft_mean μ g s σ| ≤ B) :
    ∃ d ≤ N, ∃ s : Fin d → X → ℝ, (∀ i, s i ∈ D) ∧
      ∀ b ∈ D, |e396_soft_corr μ f s b| ≤ η ∧ |e396_soft_corr μ g s b| ≤ η := by
  by_contra! hfail
  have grow : ∀ d ≤ N, ∃ s : Fin d → X → ℝ, (∀ i, s i ∈ D) ∧
      d * η^2 / 4 ≤ e396_soft_energy μ f s + e396_soft_energy μ g s := by
    intro d
    induction d with
    | zero =>
      intro hd
      let s : Fin 0 → X → ℝ := Fin.elim0
      have hs : ∀ i, s i ∈ D := fun i => Fin.elim0 i
      have hsb := fun i => hD _ (hs i)
      have hbf := (e396_soft_energy_bounds hμ h1 hsb (fun σ => (hB 0 hd s hs σ).1)).1
      have hbg := (e396_soft_energy_bounds hμ h1 hsb (fun σ => (hB 0 hd s hs σ).2)).1
      exact ⟨s, hs, by simpa using add_nonneg hbf hbg⟩
    | succ d ih =>
      intro hd
      obtain ⟨s, hs, he⟩ := ih (Nat.le_of_succ_le hd)
      obtain ⟨b, hb, hbad⟩ := hfail d (Nat.le_of_succ_le hd) s hs
      have hsb := fun i => hD _ (hs i)
      have hf := e396_soft_energy_step hμ h1 f hsb (hD _ hb)
      have hg := e396_soft_energy_step hμ h1 g hsb (hD _ hb)
      have hgap : η^2 ≤ (e396_soft_corr μ f s b)^2 + (e396_soft_corr μ g s b)^2 := by
        by_cases h : |e396_soft_corr μ f s b| ≤ η
        · exact le_add_of_nonneg_of_le (sq_nonneg _) (sq_le_sq.mpr
            (by rw [abs_of_nonneg hη]; exact (hbad h).le))
        · exact le_add_of_le_of_nonneg
            (sq_le_sq.mpr (by rw [abs_of_nonneg hη]; exact (lt_of_not_ge h).le))
            (sq_nonneg _)
      refine ⟨Fin.cons b s, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa only [Fin.cons_zero] using hb
        | succ i => simpa only [Fin.cons_succ] using hs i
      · rw [Nat.cast_succ]
        nlinarith only [he, hf, hg, hgap]
  obtain ⟨s, hs, he⟩ := grow N le_rfl
  have hsb := fun i => hD _ (hs i)
  have hbf := (e396_soft_energy_bounds hμ h1 hsb (fun σ => (hB N le_rfl s hs σ).1)).2
  have hbg := (e396_soft_energy_bounds hμ h1 hsb (fun σ => (hB N le_rfl s hs σ).2)).2
  linarith

end
end

              
section
open Finset Function
open scoped BigOperators Classical

section

variable {X : Type} [Fintype X]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_soft_flat (μ χ : X → ℝ) (D : Set (X → ℝ)) (N : ℕ) (δ : ℝ) : Prop :=
  ∀ d ≤ N, ∀ s : Fin d → X → ℝ, (∀ i, s i ∈ D) →
    |∑ x, μ x * χ x * ∏ i, s i x| ≤ δ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_flat_cell {μ χ : X → ℝ} {D : Set (X → ℝ)} {N : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hf : e396_soft_flat μ χ D N δ)
    {d : ℕ} (hd : d ≤ N) (s : Fin d → X → ℝ) (hs : ∀ i, s i ∈ D) (σ : Fin d → Bool) :
    |∑ x, μ x * χ x * e396_soft_cell s x σ| ≤ δ := by
  induction d generalizing N χ with
  | zero =>
    simpa [e396_soft_cell] using hf 0 hd s hs
  | succ d ih =>
    let t := fun i : Fin d => s i.succ
    let τ := fun i : Fin d => σ i.succ
    have ht : ∀ i, t i ∈ D := fun i => hs _
    have hf' : e396_soft_flat μ (fun x => χ x * s 0 x) D d δ := by
      intro m hm b hb
      let c : Fin (m+1) → X → ℝ := Fin.cons (s 0) b
      have hc : ∀ i, c i ∈ D := by
        intro i
        cases i using Fin.cases with
        | zero => simpa only [c, Fin.cons_zero] using hs 0
        | succ i => simpa only [c, Fin.cons_succ] using hb i
      have hu := hf (m+1) ((Nat.succ_le_succ hm).trans hd) c hc
      simpa only [c, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc] using hu
    have h₀ := abs_le.mp (ih hf (Nat.le_of_succ_le hd) t ht τ)
    have h₁ := abs_le.mp (ih hf' le_rfl t ht τ)
    rw [show (∑ x, μ x * χ x * e396_soft_cell s x σ) =
      (∑ x, μ x * χ x * e396_soft_cell t x τ) / 2 +
      e396_soft_sign (σ 0) * (∑ x, μ x * (χ x * s 0 x) * e396_soft_cell t x τ) / 4 from ?_]
    · unfold e396_soft_sign
      split <;> apply abs_le.mpr <;> constructor <;> linarith
    · rw [sum_div, mul_sum, sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      unfold e396_soft_cell
      rw [Fin.prod_univ_succ]
      simp only [t, τ, e396_soft_prob]
      ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_flat_mean {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    {D : Set (X → ℝ)} (hD : ∀ b ∈ D, ∀ x, |b x| ≤ 1) {N : ℕ}
    {f ν : X → ℝ} (hf : ∀ x, |f x| ≤ ν x) {ε : ℝ} (hε : 0 ≤ ε)
    (hν : e396_soft_flat μ (fun x => ν x - 1) D N (ε * (1/4:ℝ)^N))
    {d : ℕ} (hd : d ≤ N) (s : Fin d → X → ℝ) (hs : ∀ i, s i ∈ D) (σ : Fin d → Bool) :
    |e396_soft_mean μ f s σ| ≤ 1 + ε := by
  apply e396_soft_estimate_mean hμ h1 (fun i => hD _ (hs i)) hf hε
  have he := (le_abs_self _).trans (e396_soft_flat_cell (by positivity) hν hd s hs σ)
  calc
    _ = ∑ x, μ x * (ν x - 1) * e396_soft_cell s x σ :=
        sum_congr rfl fun x _ => by ring
    _ ≤ ε * (1/4:ℝ)^N := he
    _ ≤ ε * (1/4:ℝ)^d := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd) hε

                                                                        
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_flat_regular {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    {D : Set (X → ℝ)} (hD : ∀ b ∈ D, ∀ x, |b x| ≤ 1)
    {f g ν w : X → ℝ} (hf : ∀ x, |f x| ≤ ν x) (hg : ∀ x, |g x| ≤ w x)
    {N : ℕ} {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (hN : 8 * (1 + ε)^2 < N * η^2)
    (hν : e396_soft_flat μ (fun x => ν x - 1) D N (ε * (1/4:ℝ)^N))
    (hw : e396_soft_flat μ (fun x => w x - 1) D N (ε * (1/4:ℝ)^N)) :
    ∃ d ≤ N, ∃ s : Fin d → X → ℝ, (∀ i, s i ∈ D) ∧
      (∀ x, |e396_soft_apply μ f s x| ≤ 1 + ε ∧ |e396_soft_apply μ g s x| ≤ 1 + ε) ∧
      (∀ b ∈ D, |e396_soft_corr μ f s b| ≤ η ∧ |e396_soft_corr μ g s b| ≤ η) ∧
      (∑ x, μ x * f x * e396_soft_apply μ g s x =
        ∑ x, μ x * g x * e396_soft_apply μ f s x) ∧
      (∑ x, μ x * (e396_soft_apply μ g s x)^2 ≤
        ∑ x, μ x * g x * e396_soft_apply μ g s x) := by
  have hbf {d : ℕ} (hd : d ≤ N) := e396_soft_flat_mean hμ h1 hD hf hε hν hd
  have hbg {d : ℕ} (hd : d ≤ N) := e396_soft_flat_mean hμ h1 hD hg hε hw hd
  obtain ⟨d,hd,s,hs,hc⟩ := e396_soft_regular hμ h1 f g D hD hη hN
    (fun _ hd s hs σ => ⟨hbf hd s hs σ, hbg hd s hs σ⟩)
  have hsb := fun i => hD _ (hs i)
  exact ⟨d, hd, s, hs, fun x =>
    ⟨e396_soft_apply_bound hsb (hbf hd s hs) x,
     e396_soft_apply_bound hsb (hbg hd s hs) x⟩,
    hc, e396_soft_symmetric hμ h1 f g hsb, e396_soft_contraction hμ h1 g hsb⟩

end
end

                 
section
open Finset Function
open scoped BigOperators Classical

section

variable {Ω I : Type} [Fintype Ω] [Fintype I]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_marks_cs {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) (f g : Ω → ℝ) :
    (∑ a, w a * f a * g a)^2 ≤ (∑ a, w a * (f a)^2) * ∑ a, w a * (g a)^2 := by
  have he (a : Ω) : √(w a) * f a * (√(w a) * g a) = w a * f a * g a := by
    calc
      _ = (√(w a))^2 * f a * g a := by ring
      _ = _ := by rw [Real.sq_sqrt (hw a)]
  simpa only [he, mul_pow, Real.sq_sqrt (hw _)] using Finset.sum_mul_sq_le_sq_mul_sq
    univ (fun a => √(w a) * f a) (fun a => √(w a) * g a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_marks_avg (z : I → Ω → ℝ) (a : Ω) : ℝ := 𝔼 i, z i a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_marks_avg_pair (w : Ω → ℝ) (z : I → Ω → ℝ) (p : Ω → ℝ) :
    ∑ a, w a * e396_marks_avg z a * p a =
      𝔼 i, ∑ a, w a * z i a * p a := by
  simp only [e396_marks_avg, Finset.mul_expect, Finset.expect_mul]
  simp only [Fintype.expect_eq_sum_div_card]
  rw [← sum_div, sum_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_marks_avg_sq (w : Ω → ℝ) (z : I → Ω → ℝ) :
    ∑ a, w a * (e396_marks_avg z a)^2 =
      𝔼 i, 𝔼 j, ∑ a, w a * z i a * z j a := by
  have he (a : Ω) : w a * (e396_marks_avg z a)^2 =
      𝔼 i, 𝔼 j, w a * z i a * z j a := by
    simp only [← expect_mul, ← mul_expect, e396_marks_avg, sq, mul_assoc]
  simp only [he, Fintype.expect_eq_sum_div_card]
  rw [← sum_div, sum_comm (s := (univ : Finset Ω))]
  refine congrArg (fun y : ℝ => y / Fintype.card I) ?_
  exact sum_congr rfl fun i _ => by rw [← sum_div, sum_comm]

variable [Nonempty I]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_marks_first {w : Ω → ℝ} {z : I → Ω → ℝ} {p : Ω → ℝ} {B : ℝ}
    (h : ∀ i, B ≤ ∑ a, w a * z i a * p a) :
    B ≤ ∑ a, w a * e396_marks_avg z a * p a := by
  rw [e396_marks_avg_pair, ← Fintype.expect_const (ι := I) B]
  exact expect_le_expect fun i _ => h i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_marks_second {w : Ω → ℝ} {z : I → Ω → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hz : ∀ i a, |z i a| ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, i ≠ j → ∑ a, w a * z i a * z j a ≤ B) :
    ∑ a, w a * (e396_marks_avg z a)^2 ≤
      B + (∑ a, w a) / Fintype.card I := by
  rw [e396_marks_avg_sq, ← Fintype.expect_const (ι := I)
    (B + (∑ a, w a) / Fintype.card I)]
  refine expect_le_expect fun i _ => ?_
  calc
    _ ≤ 𝔼 j, (B + if j = i then ∑ a, w a else 0) := by
      refine expect_le_expect fun j _ => ?_
      split
      · rename_i he
        subst j
        refine le_add_of_nonneg_of_le hB (sum_le_sum fun a _ => ?_)
        rw [mul_assoc, ← sq]
        exact mul_le_of_le_one_right (hw a)
          (by simpa using sq_le_sq.mpr (show |z i a| ≤ |(1:ℝ)| by simpa using hz i a))
      · rename_i he
        simpa using h i j (Ne.symm he)
    _ = _ := by
      rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card]
      simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_marks_variance {w : Ω → ℝ} {z : I → Ω → ℝ} {p : Ω → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hz : ∀ i a, |z i a| ≤ 1) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (h₀ : ∑ a, w a * (p a)^2 ≤ B + ε)
    (h₁ : ∀ i, B - ε ≤ ∑ a, w a * z i a * p a)
    (h₂ : ∀ i j, i ≠ j → ∑ a, w a * z i a * z j a ≤ B + ε) :
    ∑ a, w a * (e396_marks_avg z a - p a)^2 ≤
      4 * ε + (∑ a, w a) / Fintype.card I := by
  calc
    _ = (∑ a, w a * (e396_marks_avg z a)^2) + (∑ a, w a * (p a)^2) -
        2 * ∑ a, w a * e396_marks_avg z a * p a := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => by ring
    _ ≤ _ := by
      linarith only [h₀, e396_marks_first h₁, e396_marks_second hw hz (add_nonneg hB hε) h₂]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_marks_transfer {w : Ω → ℝ} {z : I → Ω → ℝ} {p : Ω → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hz : ∀ i a, |z i a| ≤ 1) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (h₀ : ∑ a, w a * (p a)^2 ≤ B + ε)
    (h₁ : ∀ i, B - ε ≤ ∑ a, w a * z i a * p a)
    (h₂ : ∀ i j, i ≠ j → ∑ a, w a * z i a * z j a ≤ B + ε)
    {y : Ω → ℝ} (hy : ∀ a, |y a| ≤ 1) :
    ((∑ a, w a * y a * e396_marks_avg z a) - ∑ a, w a * y a * p a)^2 ≤
      (∑ a, w a) * (4 * ε + (∑ a, w a) / Fintype.card I) := by
  simp only [← sum_sub_distrib, ← mul_sub]
  refine (e396_marks_cs hw y (fun a => e396_marks_avg z a - p a)).trans
    (mul_le_mul ?_ (e396_marks_variance hw hz hB hε h₀ h₁ h₂) ?_ ?_)
  · exact sum_le_sum fun a _ => mul_le_of_le_one_right (hw a)
      (by simpa using sq_le_sq.mpr (show |y a| ≤ |(1:ℝ)| by simpa using hy a))
  · exact sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _)
  · exact sum_nonneg fun a _ => hw a

end
end

               
section
open Finset Function
open scoped BigOperators Classical

section

variable {X Ω I : Type} [Fintype X] [Fintype Ω] [Fintype I] [Nonempty I]

                                                                   
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_soft_mark_transfer {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    {d : ℕ} {s : Fin d → X → ℝ} (hs : ∀ i x, |s i x| ≤ 1) (f V : X → ℝ)
    {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) (site : Ω → X)
    {y : Ω → ℝ} (hy : ∀ a, |y a| ≤ 1)
    (hmap : ∀ b : X → ℝ, ∑ a, w a * y a * b (site a) = ∑ x, μ x * f x * b x)
    {z : I → Ω → ℝ} (hz : ∀ i a, |z i a| ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h₀ : ∑ a, w a * (e396_soft_apply μ V s (site a))^2 ≤
      (∑ x, μ x * (e396_soft_apply μ V s x)^2) + ε)
    (h₁ : ∀ i, (∑ x, μ x * V x * e396_soft_apply μ V s x) - ε ≤
      ∑ a, w a * z i a * e396_soft_apply μ V s (site a))
    (h₂ : ∀ i j, i ≠ j → ∑ a, w a * z i a * z j a ≤
      (∑ x, μ x * V x * e396_soft_apply μ V s x) + ε) :
    ((∑ a, w a * y a * e396_marks_avg z a) -
        ∑ x, μ x * V x * e396_soft_apply μ f s x)^2 ≤
      (∑ a, w a) * (4 * ε + (∑ a, w a) / Fintype.card I) := by
  rw [← e396_soft_symmetric hμ h1 f V hs, ← hmap]
  have hc := e396_soft_contraction hμ h1 V hs
  have hB := le_trans (sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)) hc
  exact e396_marks_transfer hw hz hB hε
    (h₀.trans (add_le_add hc le_rfl)) h₁ h₂ hy

end
end

             
section
open Filter Topology MeasureTheory
open scoped ENNReal CompactlySupported BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Law.instMeasurableUltrafilter (Ω : Type) :
    MeasurableSpace (Ultrafilter Ω) := borel (Ultrafilter Ω)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.instBorelUltrafilter (Ω : Type) :
    (let := E396Law.instMeasurableUltrafilter Ω; BorelSpace (Ultrafilter Ω)) :=
  let := E396Law.instMeasurableUltrafilter Ω
  ⟨rfl⟩

                                                                     
                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Law (Ω : Type) where
  w : E396Window
  π : Ω → ℕ
  box : ℕ → Finset Ω
  weight : Ω → ℝ
  nonneg : ∀ X, ∀ a ∈ box X, 0 ≤ weight a
  level : ∀ X, ∀ a ∈ box X, π a = X
  total : ∀ᶠ X in w.base, ∑ a ∈ box X, weight a = 1

variable {Ω : Type} (L : E396Law Ω)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Law.avg (X : ℕ) (f : Ω → ℝ) : ℝ := ∑ a ∈ L.box X, L.weight a * f a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.avg_mono (X : ℕ) {f g : Ω → ℝ}
    (h : ∀ a ∈ L.box X, f a ≤ g a) : L.avg X f ≤ L.avg X g :=
  Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (L.nonneg X a ha)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.avg_const (c : ℝ) :
    ∀ᶠ X in L.w.base, L.avg X (fun _ => c) = c := by
  filter_upwards [L.total] with X hX
  rw [avg,← Finset.sum_mul,hX,one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.avg_bdd {f : Ω → ℝ} {C : ℝ} (hf : ∀ a, |f a| ≤ C) :
    ∀ᶠ X in L.w.base, |L.avg X f| ≤ C := by
  filter_upwards [L.avg_const C] with X hX
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hX.le)
  exact Finset.sum_le_sum fun a ha => by
    rw [abs_mul,abs_of_nonneg (L.nonneg _ _ ha)]
    exact mul_le_mul_of_nonneg_left (hf _) (L.nonneg _ _ ha)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.tendsto_limUnder {f : Ω → ℝ} (V : Ultrafilter Ω)
    {C : ℝ} (h : ∀ᶠ a in V, |f a| ≤ C) :
    Tendsto f V (𝓝 (limUnder V f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨b,_,hb⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (V.map f)
    (le_principal_iff.mpr (h.mono fun _ ha => abs_le.mp ha))
  exact ⟨b,hb⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.tendsto_avg {f : Ω → ℝ} {C : ℝ} (hf : ∀ a, |f a| ≤ C) :
    Tendsto (fun X => L.avg X f) L.w.base
      (𝓝 (limUnder L.w.base (fun X => L.avg X f))) :=
  E396Law.tendsto_limUnder L.w.u (L.avg_bdd hf)
end
end

                
section
open Filter Topology MeasureTheory
open scoped ENNReal CompactlySupported BigOperators
noncomputable section

variable {Ω : Type} (L : E396Law Ω)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.tendsto_eval (f : C_c(Ultrafilter Ω,ℝ)) :
    Tendsto (fun X => L.avg X (fun a => f (pure a))) L.w.base
      (𝓝 (limUnder L.w.base (fun X => L.avg X (fun a => f (pure a))))) := by
  apply L.tendsto_avg (C:=‖f.toContinuousMap‖)
  exact fun a => f.toContinuousMap.norm_coe_le_norm (pure a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Law.functional : C_c(Ultrafilter Ω,ℝ) →ₚ[ℝ] ℝ where
  toFun f := limUnder L.w.base (fun X => L.avg X (fun a => f (pure a)))
  map_add' f g := by
    refine tendsto_nhds_unique (L.tendsto_eval (f+g)) ?_
    apply ((L.tendsto_eval f).add (L.tendsto_eval g)).congr'
    exact Eventually.of_forall fun X => by
      change L.avg X _ + L.avg X _ =
        L.avg X (fun a => f (pure a) + g (pure a))
      simp only [avg,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    refine tendsto_nhds_unique (L.tendsto_eval (c • f)) ?_
    apply ((L.tendsto_eval f).const_mul c).congr'
    exact Eventually.of_forall fun X => by
      change c * L.avg X _ = L.avg X (fun a => c * f (pure a))
      simp only [avg,Finset.mul_sum,mul_left_comm c]
  monotone' f g h := le_of_tendsto_of_tendsto (L.tendsto_eval f) (L.tendsto_eval g)
    (Eventually.of_forall fun X => L.avg_mono X (fun a _ => h (pure a)))

variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

                                                                          
                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Law.μ : Measure (Ultrafilter Ω) := RealRMK.rieszMeasure L.functional

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.regular : L.μ.Regular := RealRMK.regular_rieszMeasure L.functional

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.integral_continuous (f : Ultrafilter Ω → ℝ) (hf : Continuous f) :
    ∫ V, f V ∂L.μ = limUnder L.w.base (fun X => L.avg X (fun a => f (pure a))) :=
  RealRMK.integral_rieszMeasure L.functional
    ⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace _⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.tendsto_integral (f : Ultrafilter Ω → ℝ) (hf : Continuous f) :
    Tendsto (fun X => L.avg X (fun a => f (pure a))) L.w.base (𝓝 (∫ V, f V ∂L.μ)) := by
  rw [L.integral_continuous f hf]
  exact L.tendsto_eval ⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace _⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.probability : IsProbabilityMeasure L.μ := by
  have he := L.tendsto_integral (fun _ => 1) continuous_const
  have hh : ∫ _V, (1:ℝ) ∂L.μ = 1 :=
    tendsto_nhds_unique he (tendsto_const_nhds.congr' ((L.avg_const 1).mono fun _ h => h.symm))
  rw [integral_const,smul_eq_mul,mul_one] at hh
  exact isProbabilityMeasure_iff_real.mpr hh
end
end

              
section
open Filter Topology MeasureTheory
open scoped ENNReal CompactlySupported BigOperators
noncomputable section

variable {Ω : Type} (L : E396Law Ω)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.isClopen_event (s : Set Ω) : IsClopen {V : Ultrafilter Ω | s ∈ V} :=
  ⟨ultrafilter_isClosed_basic _,ultrafilter_isOpen_basic _⟩

variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.clopen_tendsto {S : Set (Ultrafilter Ω)} (hS : IsClopen S) :
    Tendsto (fun X => L.avg X (fun a => S.indicator (fun _ => (1:ℝ)) (pure a)))
      L.w.base (𝓝 (L.μ.real S)) := by
  have := L.probability
  have hh := L.tendsto_integral (S.indicator (fun _ => (1:ℝ)))
    (hS.continuous_indicator continuous_const)
  rw [← integral_indicator_one hS.isOpen.measurableSet]
  exact hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.event_tendsto (s : Set Ω) [DecidablePred (· ∈ s)] :
    Tendsto (fun X => ∑ a ∈ L.box X, if a ∈ s then L.weight a else 0)
      L.w.base (𝓝 (L.μ.real {V | s ∈ V})) := by
  apply (L.clopen_tendsto (isClopen_event s)).congr'
  refine Eventually.of_forall fun X => Finset.sum_congr rfl fun a _ => ?_
  simp only [Set.indicator,Set.mem_ofPred_eq,Ultrafilter.mem_pure]
  split <;> simp_all

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.real_event (s : Set Ω) [DecidablePred (· ∈ s)] :
    L.μ.real {V | s ∈ V} =
      limUnder L.w.base (fun X => ∑ a ∈ L.box X, if a ∈ s then L.weight a else 0) :=
  (L.event_tendsto s).limUnder_eq.symm
end
end

              
section
open Filter Topology MeasureTheory
open scoped ENNReal CompactlySupported BigOperators
noncomputable section

variable {Ω Ξ : Type} (L : E396Law Ω)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.continuous_map (p : Ω → Ξ) :
    Continuous (Ultrafilter.map p) := by
  let f : Ω → Ultrafilter Ξ := fun a => pure (p a)
  have he : Ultrafilter.extend f = Ultrafilter.map p := by
    funext V
    apply ultrafilter_extend_eq_iff.mpr
    change Tendsto ((pure : Ξ → Ultrafilter Ξ) ∘ p) V (𝓝 (V.map p))
    exact (Ultrafilter.tendsto_pure_self (V.map p)).comp (tendsto_map)
  rw [← he]
  exact continuous_ultrafilter_extend _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.continuous_limUnder (f : Ω → ℝ) {C : ℝ} (hf : ∀ a, |f a| ≤ C) :
    Continuous (fun V : Ultrafilter Ω => limUnder V f) := by
  let g : Ω → Set.Icc (-C) C := fun a => ⟨f a,abs_le.mp (hf a)⟩
  have he : (fun V : Ultrafilter Ω => limUnder V f) =
      fun V => (Ultrafilter.extend g V).val := by
    funext V
    have hh : Tendsto g V (𝓝 (Ultrafilter.extend g V)) :=
      ultrafilter_extend_eq_iff.mp rfl
    exact (continuous_subtype_val.continuousAt.tendsto.comp hh).limUnder_eq
  rw [he]
  exact continuous_subtype_val.comp (continuous_ultrafilter_extend g)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.limUnder_pure (f : Ω → ℝ) (a : Ω) :
    limUnder (pure a : Ultrafilter Ω) f = f a :=
  (show Tendsto f (pure a : Ultrafilter Ω) (𝓝 (f a)) from
    tendsto_pure_nhds _ _).limUnder_eq

variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.integral_limUnder (f : Ω → ℝ) {C : ℝ} (hf : ∀ a, |f a| ≤ C) :
    ∫ V, limUnder V f ∂L.μ = limUnder L.w.base (fun X => L.avg X f) := by
  rw [L.integral_continuous _ (continuous_limUnder f hf)]
  simp only [limUnder_pure]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.tendsto_integral_limUnder (f : Ω → ℝ) {C : ℝ} (hf : ∀ a, |f a| ≤ C) :
    Tendsto (fun X => L.avg X f) L.w.base (𝓝 (∫ V, limUnder V f ∂L.μ)) := by
  rw [L.integral_limUnder f hf]
  exact L.tendsto_avg hf
end
end

              
section
open Filter Topology MeasureTheory
open scoped ENNReal CompactlySupported BigOperators
noncomputable section

variable {Ω Ξ : Type} (L : E396Law Ω)
variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

                                                                    
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.open_le_of_clopen (p : Ω → Ξ) {U : Set (Ultrafilter Ξ)}
    (hU : IsOpen U) {r : ℝ≥0∞}
    (h : ∀ S : Set (Ultrafilter Ξ), IsClopen S → S ⊆ U →
      L.μ (Ultrafilter.map p ⁻¹' S) ≤ r) :
    L.μ (Ultrafilter.map p ⁻¹' U) ≤ r := by
  have := L.regular
  have := L.probability
  have hc := continuous_map p
  rw [(hU.preimage hc).measure_eq_iSup_isCompact L.μ]
  refine iSup_le fun K => iSup_le fun hk => iSup_le fun hK => ?_
  obtain ⟨S,hS,h₁,h₂⟩ := exists_clopen_of_closed_subset_open
    (hK.image hc).isClosed hU (Set.image_subset_iff.mpr hk)
  exact (measure_mono (Set.image_subset_iff.mp h₁)).trans (h S hS h₂)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.level_null {S : Set (Ultrafilter ℕ)} (hS : IsClopen S)
    (hu : L.w.u ∉ S) : L.μ (Ultrafilter.map L.π ⁻¹' S) = 0 := by
  have he : ∀ᶠ X in L.w.base, (pure X : Ultrafilter ℕ) ∉ S :=
    (Ultrafilter.tendsto_pure_self L.w.u) (hS.isClosed.isOpen_compl.mem_nhds hu)
  have := L.probability
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  refine tendsto_nhds_unique
    (L.clopen_tendsto (hS.preimage (continuous_map L.π))) (tendsto_const_nhds.congr' ?_)
  filter_upwards [he] with X hX
  symm
  refine Finset.sum_eq_zero fun a ha => ?_
  have h : (pure a : Ultrafilter Ω) ∉ Ultrafilter.map L.π ⁻¹' S := by
    rw [Set.mem_preimage,Ultrafilter.map_pure,L.level _ _ ha]
    exact hX
  simp only [Set.indicator_of_notMem h,mul_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.ae_map_level :
    ∀ᵐ V ∂L.μ, Ultrafilter.map L.π V = L.w.u := by
  rw [ae_iff]
  change L.μ (Ultrafilter.map L.π ⁻¹' ({L.w.u} : Set (Ultrafilter ℕ))ᶜ) = 0
  refine nonpos_iff_eq_zero.mp (L.open_le_of_clopen L.π isClosed_singleton.isOpen_compl ?_)
  intro S hS hs
  exact (L.level_null hS (fun h => hs h rfl)).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.ae_level : ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, Tendsto L.π V L.w.base :=
  L.ae_map_level.mono fun _ h => Ultrafilter.coe_le_coe.mpr h
end
end

            
section
open Filter Topology MeasureTheory
open scoped ENNReal CompactlySupported BigOperators
noncomputable section

variable {Ω Ξ : Type} (L : E396Law Ω) (M : E396Law Ξ)
variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]
variable [MeasurableSpace (Ultrafilter Ξ)] [BorelSpace (Ultrafilter Ξ)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.map_le_clopen (h : L.w = M.w) (p : Ω → Ξ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᶠ X in L.w.base, ∀ f : Ξ → ℝ, (∀ a, 0 ≤ f a) →
      L.avg X (f ∘ p) ≤ C * M.avg X f)
    {S : Set (Ultrafilter Ξ)} (hS : IsClopen S) :
    L.μ (Ultrafilter.map p ⁻¹' S) ≤ (ENNReal.ofReal C • M.μ) S := by
  have he : L.μ.real (Ultrafilter.map p ⁻¹' S) ≤ C * M.μ.real S := by
    have hu := M.clopen_tendsto hS
    rw [← h] at hu
    refine le_of_tendsto_of_tendsto (L.clopen_tendsto
      (hS.preimage (continuous_map p))) (hu.const_mul C) ?_
    let f : Ξ → ℝ := fun a => S.indicator (fun _ => (1:ℝ)) (pure a)
    have hpos : ∀ a, 0 ≤ f a := fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hh : (fun a : Ω => (Ultrafilter.map p ⁻¹' S).indicator
        (fun _ => (1:ℝ)) (pure a)) = f ∘ p := by
      funext a
      have ha : (pure a : Ultrafilter Ω) ∈ Ultrafilter.map p ⁻¹' S ↔
          (pure (p a) : Ultrafilter Ξ) ∈ S := by rw [Set.mem_preimage,Ultrafilter.map_pure]
      by_cases h : (pure (p a) : Ultrafilter Ξ) ∈ S
      · simp only [f,Function.comp_apply,Set.indicator_of_mem (ha.mpr h),Set.indicator_of_mem h]
      · simp only [f,Function.comp_apply,Set.indicator_of_notMem (mt ha.mp h),
          Set.indicator_of_notMem h]
    filter_upwards [hf] with X hX
    rw [hh]
    exact hX f hpos
  have := L.probability
  have := M.probability
  have hh := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul hC,ofReal_measureReal,ofReal_measureReal] at hh
  exact hh

                                                                   
                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.map_le (h : L.w = M.w) (p : Ω → Ξ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᶠ X in L.w.base, ∀ f : Ξ → ℝ, (∀ a, 0 ≤ f a) →
      L.avg X (f ∘ p) ≤ C * M.avg X f) :
    Measure.map (Ultrafilter.map p) L.μ ≤ ENNReal.ofReal C • M.μ := by
  have := M.regular
  let : (ENNReal.ofReal C • M.μ).OuterRegular :=
    Measure.OuterRegular.smul M.μ ENNReal.ofReal_ne_top
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply (continuous_map p).measurable hs,
    s.measure_eq_iInf_isOpen (ENNReal.ofReal C • M.μ)]
  refine le_iInf fun U => le_iInf fun hsU => le_iInf fun hU => ?_
  refine (measure_mono (Set.preimage_mono hsU)).trans (L.open_le_of_clopen p hU ?_)
  exact fun _ hS hSU => (L.map_le_clopen M h p hC hf hS).trans (measure_mono hSU)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.map_absolutelyContinuous (h : L.w = M.w) (p : Ω → Ξ)
    {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᶠ X in L.w.base, ∀ f : Ξ → ℝ, (∀ a, 0 ≤ f a) →
      L.avg X (f ∘ p) ≤ C * M.avg X f) :
    Measure.map (Ultrafilter.map p) L.μ ≪ M.μ := by
  intro s hs
  have hh := Measure.le_iff'.mp (L.map_le M h p hC hf) s
  simpa only [Measure.smul_apply,hs,smul_zero,nonpos_iff_eq_zero] using hh
end
end

               
section
open Filter MeasureTheory Topology
open scoped ENNReal symmDiff

noncomputable section

variable {Ω : Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_law_event (t : Set Ω) : Set (Ultrafilter Ω) := {V | t ∈ V}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_law_event_symmDiff (s t : Set Ω) :
    e396_law_event (s ∆ t) = e396_law_event s ∆ e396_law_event t := by
  ext V
  change ((s \ t) ∪ (t \ s)) ∈ V ↔ (s ∈ V ∧ t ∉ V) ∨ (t ∈ V ∧ s ∉ V)
  rw [Ultrafilter.union_mem_iff,V.sdiff_mem_iff,V.sdiff_mem_iff]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_law_event_clopen {s : Set (Ultrafilter Ω)} (h : IsClopen s) :
    ∃ t : Set Ω, e396_law_event t = s := by
  refine ⟨{x | (pure x : Ultrafilter Ω) ∈ s},?_⟩
  ext V
  constructor
  · intro ht
    by_contra hn
    have hu := V.tendsto_pure_self.eventually (h.isClosed.isOpen_compl.mem_nhds hn)
    obtain ⟨x,hx,hx'⟩ := hu.and (show ∀ᶠ x in (V : Filter Ω), (pure x : Ultrafilter Ω) ∈ s
      from ht) |>.exists
    exact hx hx'
  · intro hs
    exact V.tendsto_pure_self.eventually (h.isOpen.mem_nhds hs)

variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_law_approx (μ : Measure (Ultrafilter Ω)) [IsFiniteMeasure μ] [μ.Regular]
    {s : Set (Ultrafilter Ω)} (hs : MeasurableSet s) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set Ω, μ.real (s ∆ e396_law_event t) < ε := by
  have he : ENNReal.ofReal (ε/2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨K,hK,hKc,hk⟩ := hs.exists_isCompact_sdiff_lt (measure_ne_top μ s) he
  obtain ⟨U,hU,hUo,_,hu⟩ := hs.exists_isOpen_sdiff_lt (measure_ne_top μ s) he
  obtain ⟨C,hC,hKC,hCU⟩ := exists_clopen_of_closed_subset_open hKc.isClosed hUo (hK.trans hU)
  obtain ⟨t,rfl⟩ := e396_law_event_clopen hC
  refine ⟨t,?_⟩
  have hl {u : Set (Ultrafilter Ω)} (h : μ u < ENNReal.ofReal (ε/2)) :
      μ.real u < ε/2 := by
    simpa only [Measure.real,ENNReal.toReal_ofReal (half_pos hε).le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr h
  have hm : s ∆ e396_law_event t ⊆ (s \ K) ∪ (U \ s) := by
    rw [symmDiff_def]
    exact Set.union_subset_union (Set.sdiff_subset_sdiff Set.Subset.rfl hKC)
      (Set.sdiff_subset_sdiff hCU Set.Subset.rfl)
  exact (measureReal_mono hm).trans_lt ((measureReal_union_le _ _).trans_lt
    ((add_lt_add (hl hk) (hl hu)).trans_eq (add_halves ε)))
end
end

               
section
open Filter MeasureTheory Topology

noncomputable section

variable {Ω : Type} {β : Type*} [Countable β]

                                                                                       
                                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_law_choice (t : β → Set Ω) (base : Ω → β) :
    ∃ h : Ω → β, ∀ V : Ultrafilter Ω, ∀ b : β, (∀ c, b = c ↔ t c ∈ V) →
      ∀ᶠ i in (V : Filter Ω), h i = b := by
  classical
  let := Encodable.ofCountable β
  let e : β → ℕ := Encodable.encode
  have he : Function.Injective e := Encodable.encode_injective
  have ht (i : Ω) : ∃ b, ∀ c, i ∈ t c → i ∈ t b ∧ e b ≤ e c := by
    by_cases hz : ∃ n, ∃ c, i ∈ t c ∧ e c = n
    · obtain ⟨b,hb,hb'⟩ := Nat.find_spec hz
      exact ⟨b,fun c hc => ⟨hb,hb' ▸ Nat.find_min' hz ⟨c,hc,rfl⟩⟩⟩
    exact ⟨base i,fun c hc => False.elim (hz ⟨_,c,hc,rfl⟩)⟩
  choose h hh using ht
  refine ⟨h,?_⟩
  intro V b hV
  let S := e ⁻¹' Set.Iio (e b)
  have hS : S.Finite := (Set.finite_Iio _).preimage he.injOn
  have hn : ∀ᶠ i in (V : Filter Ω), ∀ c ∈ S, i ∉ t c := by
    refine hS.eventually_all.mpr ?_
    intro c hc
    exact Ultrafilter.eventually_not.mpr (fun hm => by
      have hh := (hV c).mpr hm
      exact ne_of_lt (show e c < e b from hc) (congrArg e hh.symm))
  have hb : ∀ᶠ i in (V : Filter Ω), i ∈ t b := (hV b).mp rfl
  filter_upwards [hb,hn] with i hi hn
  obtain ⟨hmem,hle⟩ := hh i b hi
  exact he (le_antisymm hle (not_lt.mp fun hl => hn (h i) hl hmem))

variable [MeasurableSpace (Ultrafilter Ω)] {μ : Measure (Ultrafilter Ω)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_law_internal_countable (f : Ultrafilter Ω → β)
    (ht : ∀ b : β, ∃ t : Set Ω, ∀ᵐ V ∂μ, f V = b ↔ t ∈ V) :
    ∃ h : Ω → β, ∀ᵐ V ∂μ, ∀ᶠ i in (V : Filter Ω), h i = f V := by
  choose t he using ht
  obtain ⟨h,hh⟩ := e396_law_choice t (fun i => f (pure i))
  refine ⟨h,?_⟩
  filter_upwards [ae_all_iff.mpr he] with V hV
  exact hh V (f V) hV
end
end
