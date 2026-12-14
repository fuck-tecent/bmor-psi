import Conjectures.LonelyRunner.SparseElevenBinaryGrid
import Conjectures.LonelyRunner.ElevenOpenFaceReduction.Basic
import Conjectures.LonelyRunner.ElevenOpenFaceReduction.Pinned
import Conjectures.LonelyRunner.ElevenOpenFaceReduction.Small
import Conjectures.LonelyRunner.ElevenOpenFaceReduction.Ratio
import Conjectures.LonelyRunner.ElevenOpenFaceReduction.RatioCRT
import Conjectures.LonelyRunner.ElevenOpenFaceReduction.Forest
import Conjectures.LonelyRunner.ElevenOpenFaceReduction.Cuts

theorem Conjectures.LonelyRunner.ElevenOpenFaceReduction : (by
  classical
  exact
    let feasible : ℕ → (Fin 10 → ℕ) → (Fin 10 → ℚ) → ℕ → Prop := fun h a φ j =>
      j < h ∧ ∀ i,
        let x := Int.fract (φ i + (j : ℚ) * (a i : ℚ) / (h : ℚ))
        (1 : ℚ) / 20 < x ∧ x < (19 : ℚ) / 20
    ∀ ten : ℕ → (Fin 10 → ℕ) → (Fin 10 → ℚ) → Option ℕ,
    (∀ (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ), 0 < h →
      ((ten h a φ = none) ↔ ¬ ∃ j : ℕ, feasible h a φ j) ∧
      (∀ j, ten h a φ = some j → feasible h a φ j)) →
    ∀ (pinned eps : Fin 8 → ℕ) (v : Fin 11 → ℕ),
    (∀ i, 0 < pinned i ∧ (eps i = 1 ∨ eps i = 19)) → (∀ i, 0 < v i) →
    let g := (List.ofFn pinned).foldl Nat.gcd 0
    let valid : ℕ → Prop := fun c => 0 < c ∧ c < 20 ∧
      ∀ i, (c * (pinned i / g)) % 20 = eps i
    let time : ℕ → ℕ → ℝ := fun c j =>
      (((c + 20 * j : ℕ) : ℝ) / (20 * (g : ℝ)))
    let target : ℝ → Prop := fun t =>
      0 < t ∧ t < 1 ∧
      (∀ i, Int.fract ((pinned i : ℝ) * t) = (eps i : ℝ) / 20) ∧
      ∀ i, (1 : ℝ) / 20 < Int.fract ((v i : ℝ) * t) ∧
        Int.fract ((v i : ℝ) * t) < (19 : ℝ) / 20
    let phase : ℕ → Fin 11 → ℚ := fun c i =>
      (c : ℚ) * (v i : ℚ) / (20 * (g : ℚ))
    let h := g
    let a := v
    let d : Fin 11 → ℕ := fun i => h / Nat.gcd h (a i)
    let onGrid : ℕ → ℕ → Prop := fun c j => j < h ∧
      ∀ i, let y := Int.fract (phase c i + (j : ℚ) * (a i : ℚ) / (h : ℚ))
           (1 : ℚ) / 20 < y ∧ y < (19 : ℚ) / 20
    0 < h ∧
    ((∃ t : ℝ, target t) ↔ ∃ c j, valid c ∧ onGrid c j) ∧
    (∀ c j, valid c → onGrid c j → target (time c j)) ∧
    (∀ c, valid c →
      let x : Fin 11 → ℕ → ℚ := fun i j =>
        Int.fract (phase c i + (j : ℚ) * (a i : ℚ) / (h : ℚ))
      let good : Fin 11 → ℕ → Prop := fun i j =>
        (1 : ℚ) / 20 < x i j ∧ x i j < (19 : ℚ) / 20
      let sparse : Prop := ∃ color : Fin 11 → Fin 3, Function.Surjective color ∧
        ∀ i j : Fin 11, color i ≠ color j → ∀ p q : ℤ,
          0 < p.natAbs → p.natAbs ≤ 378 → 0 < q.natAbs → q.natAbs ≤ 378 →
          ¬ ((h : ℤ) ∣ p * (a i : ℤ) + q * (a j : ℤ))
      let b := Nat.log 2 (h - 1) + 1
      let M := 2000000 * b
      let key : ℕ → Fin 11 → ℤ := fun j i => ⌊(M : ℚ) * x i j⌋
      let R : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) {0}
        (fun k A =>
          let C := A ∪ A.image (fun j => (j + 2 ^ k) % h)
          C.filter (fun j => ∀ t ∈ C, key t = key j → j ≤ t))
      if ∃ i, d i ≤ 150000 then
        ∃ (i : Fin 11) (f : Fin 10 → Fin 11),
          d i ≤ 150000 ∧ Function.Injective f ∧ (∀ k, f k ≠ i) ∧
          let child : ℕ → Option ℕ := fun z =>
            ten (h / d i) (fun k => a (f k)) (fun k => x (f k) z)
          let C := ((Finset.range (d i)).filter (good i)).biUnion (fun z =>
            match child z with
            | none => (∅ : Finset ℕ)
            | some t => {z + d i * t})
          C.card ≤ 150000 ∧ (∀ j ∈ C, onGrid c j) ∧
          ((∃ j, onGrid c j) ↔ C.Nonempty)
      else if sparse then
        (∀ k ≤ b, (R k).card ≤ M ^ 11) ∧ ∃ j ∈ R b, onGrid c j
      else
        ∃ (col : Fin 11 → Fin 2) (B : ℕ) (s : Fin 11 → ℤ)
          (q u w : Fin 2 → ℕ),
          let cap := 378 ^ (11 - (Finset.univ.image col).card)
          0 < B ∧ B ≤ cap ∧ Nat.gcd B h ≤ cap ∧ cap ≤ 378 ^ 10 ∧
          (∀ t, 0 < q t ∧ q t ∣ h ∧ u t < q t ∧ w t < q t ∧
            Nat.Coprime (u t) (q t) ∧ u t * w t % q t = 1 % q t ∧
            ((∀ i, col i ≠ t) → q t = 1)) ∧
          (∀ i, 0 < (s i).natAbs ∧ (s i).natAbs ≤ cap ∧
            Int.fract ((B : ℚ) * (a i : ℚ) / (h : ℚ)) =
            Int.fract ((s i : ℚ) * (u (col i) : ℚ) / (q (col i) : ℚ))) ∧
          let cuts : ℕ → Fin 2 → Finset ℕ := fun z t =>
            insert 0 (insert (q t)
              ((Finset.univ.filter (fun i => col i = t)).biUnion (fun i =>
                let m := (s i).natAbs
                let y := Int.fract ((if s i < 0 then -x i z else x i z) + 1 / 20)
                (Finset.range (m + 1)).biUnion (fun n =>
                  let l := ⌈(q t : ℚ) * ((n : ℚ) - y) / (m : ℚ)⌉
                  let r := ⌊(q t : ℚ) * ((n : ℚ) + 1 / 10 - y) / (m : ℚ)⌋ + 1
                  {min (q t) l.toNat, min (q t) r.toNat}))))
          let cell : ℕ → Fin 2 → ℕ → ℕ → Prop := fun z t l r =>
            l ∈ cuts z t ∧ r ∈ cuts z t ∧ l < r ∧ r ≤ q t ∧
            (∀ m ∈ cuts z t, l < m → r ≤ m) ∧
            ∀ i, col i = t →
              let y := Int.fract (x i z + (s i : ℚ) * (l : ℚ) / (q t : ℚ))
              (1 : ℚ) / 20 < y ∧ y < (19 : ℚ) / 20
          let G := Nat.gcd (q 0) (q 1)
          let score : ℕ → ℕ → ℕ → ℕ → ℤ := fun L U l r =>
            ∑ y ∈ Finset.Ico L U,
              let p : ℤ := ((u 1 * w 0 * y : ℕ) : ℤ)
              ((r : ℤ) - 1 - p) / (G : ℤ) + (p - (l : ℤ)) / (G : ℤ) + 1
          (∀ z < Nat.gcd B h, ∀ t, (cuts z t).card ≤ 2 + 22 * (cap + 1)) ∧
          (∀ z < Nat.gcd B h, ∀ k : ℕ,
            (onGrid c ((z + B * k) % h) ↔
              ∀ t, ∃ l r, cell z t l r ∧ l ≤ u t * k % q t ∧ u t * k % q t < r)) ∧
          ((∃ j, onGrid c j) ↔
            ∃ z < Nat.gcd B h, ∃ L U l r,
              cell z 0 L U ∧ cell z 1 l r ∧ 0 < score L U l r))) := by
  classical
  intro feasible ten ht pinned eps v hp hv g valid time target phase h a d onGrid
  obtain ⟨hh,hx,hy⟩ := EFace.pinned pinned eps v hp hv
  refine ⟨hh,hx,hy,?_⟩
  intro c _hc x good sparse b M key R
  split
  · next hsmall => exact EFace.small ten ht h a (phase c) hh hsmall
  · next hlarge =>
    split
    · next hs =>
      have hd (i : Fin 11) : 150000 < h / Nat.gcd h (a i) :=
        lt_of_not_ge (fun hi => hlarge ⟨i,hi⟩)
      obtain ⟨_,hr,j,hj,hf⟩ :=
        Conjectures.LonelyRunner.SparseElevenBinaryGrid h a (phase c) hh hd hs
      exact ⟨fun k hk => (hr k hk).1, j, hj, Finset.mem_range.mp ((hr b le_rfl).2 hj), hf⟩
    · next hs =>
      obtain ⟨col,B,s,r,hB,hcap,hg,htop,hzero,hslope⟩ := EFace.forest h a hh hs
      choose q u w hq hratio using fun t => EFace.reduce h (r t) hh
      have htq (t : Fin 2) : 0 < q t := (hq t).1
      have he (i : Fin 11) : Int.fract ((B:ℚ)*a i/h) =
          Int.fract ((s i:ℚ)*u (col i)/q (col i)) :=
        (EFace.slope hh (hslope i).2.2).trans (hratio _ _)
      refine ⟨col,B,s,q,u,w,?_⟩
      intro cap
      refine ⟨hB,hcap,hg,htop,?_,fun i => ⟨(hslope i).1,(hslope i).2.1,he i⟩,?_⟩
      · intro t
        obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hq t
        exact ⟨h1,h2,h3,h4,h5,h6,fun e => h7 (hzero t e)⟩
      intro cuts cell G score
      obtain ⟨hcuts,hcell⟩ := EFace.cells col s q cap x
        (fun i => ⟨(hslope i).1,(hslope i).2.1⟩) htq
      have phase_eq (i : Fin 11) (z k : ℕ) : x i ((z + B*k) % h) =
          Int.fract (x i z + (s i:ℚ)*(u (col i)*k % q (col i):ℕ)/q (col i)) :=
        EFace.changePhase (phase c i) hh (htq _) (he i) z k
      have equiv (z k : ℕ) :
          onGrid c ((z + B*k) % h) ↔ ∀ t, ∃ l r, cell z t l r ∧
            l ≤ u t * k % q t ∧ u t * k % q t < r := by
        constructor
        · intro ok t
          apply (hcell z t _ (Nat.mod_lt _ (htq t))).mp
          intro i ei
          subst t
          dsimp only
          rw [← phase_eq]
          exact ok.2 i
        · intro H
          refine ⟨Nat.mod_lt _ hh, fun i => ?_⟩
          change (1:ℚ)/20 < x i ((z+B*k) % h) ∧ x i ((z+B*k) % h) < 19/20
          rw [phase_eq]
          exact (hcell z (col i) _ (Nat.mod_lt _ (htq _))).mpr (H _) i rfl
      refine ⟨fun z _ t => hcuts z t, fun z _ => equiv z,?_⟩
      have crt := EFace.crt q u w (fun t => ⟨htq t,(hq t).2.2.2.2.1,(hq t).2.2.2.2.2.1⟩)
      constructor
      · rintro ⟨j,hj⟩
        obtain ⟨z,hz,k,hk⟩ := EFace.cover (B := B) hh hj.1
        have allk := (equiv z k).mp (hk.symm ▸ hj)
        obtain ⟨L,U,ha,ha1,ha2⟩ := allk 0
        obtain ⟨l,r',hb,hb1,hb2⟩ := allk 1
        exact ⟨z,hz,L,U,l,r',ha,hb,
          (crt L U l r' ha.2.2.1 ha.2.2.2.1 hb.2.2.1 hb.2.2.2.1).mpr
            ⟨k,ha1,ha2,hb1,hb2⟩⟩
      · rintro ⟨z,_,L,U,l,r',ha,hb,sc⟩
        obtain ⟨k,ha1,ha2,hb1,hb2⟩ :=
          (crt L U l r' ha.2.2.1 ha.2.2.2.1 hb.2.2.1 hb.2.2.2.1).mp sc
        refine ⟨_,(equiv z k).mpr ?_⟩
        intro t
        fin_cases t
        · exact ⟨L,U,ha,ha1,ha2⟩
        · exact ⟨l,r',hb,hb1,hb2⟩
