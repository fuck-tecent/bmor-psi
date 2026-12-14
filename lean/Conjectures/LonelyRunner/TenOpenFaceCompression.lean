import Conjectures.LonelyRunner.TenOpenFaceCompression.Builder
import Conjectures.LonelyRunner.TenOpenFaceCompression.Pinned
import Conjectures.LonelyRunner.TenOpenFaceCompression.Unit
import Conjectures.LonelyRunner.TenOpenFaceCompression.Cand
import Conjectures.LonelyRunner.TenOpenFaceCompression.Gap
import Conjectures.LonelyRunner.TenOpenFaceCompression.Overlap

theorem Conjectures.LonelyRunner.TenOpenFaceCompression : (by
  classical
  exact
    let seek : ℕ → (ℕ → ℤ) → ℕ → Prop := fun n f z =>
      ∃ (m : ℕ) (lo hi : ℕ → ℕ),
        lo 0 = 0 ∧ hi 0 = n ∧ 2 ^ m < 2 * n ∧
        (∀ i ≤ m, lo i < hi i ∧ 0 < ∑ x ∈ Finset.Ico (lo i) (hi i), f x) ∧
        (∀ i < m,
          let mid := (lo i + hi i) / 2
          (lo (i + 1) = lo i ∧ hi (i + 1) = mid) ∨
          (lo (i + 1) = mid ∧ hi (i + 1) = hi i)) ∧
        lo m = z ∧ hi m = z + 1
    let bad : ℕ → ℚ → ℤ := fun r y =>
      ⌊(r : ℚ) * (y + 1 / 20)⌋ + ⌊(r : ℚ) * (1 / 20 - y)⌋ + 1
    ∃ (solve : ℕ → (Fin 10 → ℕ) → (Fin 10 → ℚ) → Finset (Fin 10) → Option ℕ)
      (leaves : ℕ → (Fin 10 → ℕ) → (Fin 10 → ℚ) → Finset (Fin 10) → ℕ),
      (∀ (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (S : Finset (Fin 10)), 0 < h →
        let r := S.card
        let cap := if r = 10 then 12100 else 10 * r / (10 - r)
        let d : Fin 10 → ℕ := fun i => h / Nat.gcd h (a i)
        let x : Fin 10 → ℕ → ℚ := fun i k => φ i + (k : ℚ) * (a i : ℚ) / (h : ℚ)
        let good : Fin 10 → ℕ → Prop := fun i k =>
          (1 : ℚ) / 20 < Int.fract (x i k) ∧ Int.fract (x i k) < (19 : ℚ) / 20
        let ok : ℕ → Prop := fun k => ∀ i ∈ S, good i k
        let score : ℕ → ℤ := fun k => 1 - ∑ i ∈ S, bad 1 (x i k)
        let out := solve h a φ S
        let count := leaves h a φ S
        ((out = none) ↔ ¬ ∃ k < h, ok k) ∧
        (∀ k, out = some k → k < h ∧ ok k) ∧
        count ≤ (if r = 10 then 7213536000000 else
          ∏ i ∈ Finset.range r, (10 * (i + 1)) / (9 - i)) ∧
        (if S = ∅ then out = some 0 ∧ count = 1
         else if ∃ i ∈ S, d i ≤ cap then
           ∃ i ∈ S, d i ≤ cap ∧
             let shift : ℕ → Fin 10 → ℚ := fun z j => x j z
             let child : ℕ → Option ℕ := fun z =>
               if good i z then solve (h / d i) a (shift z) (S.erase i) else none
             ((out = none) ↔ ∀ z < d i, child z = none) ∧
             (∀ k, out = some k → ∃ z < d i, ∃ t,
               child z = some t ∧ k = z + d i * t) ∧
             count = ∑ z ∈ Finset.range (d i),
               if good i z then leaves (h / d i) a (shift z) (S.erase i) else 1
         else if r ≤ 9 then count = 1 ∧ ∃ k, seek h score k ∧ out = some k
         else count = 1 ∧
           ((∃ i ∈ S,
             let D := d i
             let E := h / D
             ∃ w < D, (w * (a i / E)) % D = 1 % D ∧
               let gap : ℕ → ℤ := fun z =>
                 if good i (w * z) then (E : ℤ) - ∑ j ∈ S.erase i,
                   let p := E / Nat.gcd E (a j)
                   ((E / p : ℕ) : ℤ) * bad p (x j (w * z))
                 else 0
               ∃ z l : ℕ, seek D gap z ∧
                 seek E (fun t => score (w * z + D * t)) l ∧
                 out = some ((w * z + D * l) % h)) ∨
            (∃ (R : Fin 10 → ℤ) (q u w : ℕ),
              0 < q ∧ q ∣ h ∧ u < q ∧ w < q ∧ (u * w) % q = 1 % q ∧
              (∀ i ∈ S, 0 < (R i).natAbs ∧ (R i).natAbs ≤ 60 ∧
                Int.fract (60 * (a i : ℚ) / (h : ℚ)) =
                Int.fract ((R i : ℚ) * (u : ℚ) / (q : ℚ))) ∧
              let cand : ℕ → Finset ℕ := fun z =>
                insert 0 ((S.biUnion (fun i =>
                  let m := (R i).natAbs
                  let y := Int.fract ((if R i < 0 then -x i z else x i z) + 1 / 20)
                  (Finset.range (m + 1)).image (fun n =>
                    (⌊(q : ℚ) * ((n : ℚ) + 1 / 10 - y) / (m : ℚ)⌋ + 1).toNat)
                  )).filter (fun t => t < q))
              let C := (Finset.range (Nat.gcd 60 h)).biUnion (fun z =>
                (cand z).image (fun t => (z + 60 * (w * t)) % h))
              (∀ z, (cand z).card ≤ 611) ∧ C.card ≤ 60 * 611 ∧
              ((out = none) ↔ ∀ k ∈ C, ¬ ok k) ∧
              (∀ k, out = some k → k ∈ C))))) ∧
      (∀ (pinned eps : Fin 9 → ℕ) (v : Fin 10 → ℕ),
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
        let phase : ℕ → Fin 10 → ℚ := fun c i =>
          (c : ℚ) * (v i : ℚ) / (20 * (g : ℚ))
        ((∃ t : ℝ, target t) ↔ ∃ c k : ℕ,
          valid c ∧ solve g v (phase c) Finset.univ = some k) ∧
        (∀ c k, valid c → solve g v (phase c) Finset.univ = some k →
          target (time c k)))) := by
  classical
  intro seek bad
  have full : TFace.Large := by
    intro h a φ S hh hc hd
    have hd' (i) (hi : i ∈ S) : 12100 < h / Nat.gcd h (a i) := by
      simpa only [TFace.d,TFace.cap,hc,↓reduceIte] using hd i hi
    by_cases hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ p q : ℤ, 0 < p.natAbs ∧ 0 < q.natAbs ∧
        p.natAbs + q.natAbs ≤ 10 ∧ (h:ℤ) ∣ p*a i+q*a j
    · obtain ⟨o,s,w⟩ := TFace.cand h a φ S hh hc (TFace.forest h a S hh hc hd' hs)
      exact ⟨o,s,Or.inr w⟩
    · push Not at hs
      obtain ⟨i,hi,j,hj,ne,ns⟩ := hs
      have hov := TFace.overlap hh (hd' i hi) (hd' j hj) (φ i) (φ j) ns
      obtain ⟨o,s,w⟩ := TFace.gap h a φ S hh hc hd i j hi hj ne hov
      exact ⟨o,s,Or.inl w⟩
  obtain ⟨f,hf⟩ := TFace.build full 11
  refine ⟨fun h a φ S => (f h a φ S).1, fun h a φ S => (f h a φ S).2, ?_, ?_⟩
  · intro h a φ S hh
    have hc : S.card ≤ 10 := by simpa using Finset.card_le_univ S
    obtain ⟨⟨e,s,b⟩,st⟩ := hf h a φ S hh (by omega)
    refine ⟨e,s,b,?_⟩
    dsimp only [TFace.Small,TFace.Gap,TFace.Dense,TFace.ok,TFace.good,TFace.score,
      TFace.x,TFace.cap,TFace.d,TFace.seek,TFace.bad] at st
    dsimp only [seek,bad]
    have same {α : Type} {P : Prop} {d e : Decidable P} : @ite α P d = @ite α P e :=
      congrArg (fun t => @ite α P t) (Subsingleton.elim d e)
    convert! st using 1
    congr! <;> exact same
  · intro pinned eps v hp hv g valid time target phase
    obtain ⟨hg,eq,ht⟩ := TFace.pinned pinned eps v hp hv
    have spec (c : ℕ) := (hf g v (phase c) Finset.univ hg (by simp)).1
    refine ⟨eq.trans ⟨?_,?_⟩,?_⟩
    · rintro ⟨c,k,hc,hk,hf'⟩
      cases he : (f g v (phase c) Finset.univ).1 with
      | none => exact ((spec c).1.mp he ⟨k,hk,fun i _ => hf' i⟩).elim
      | some z => exact ⟨c,z,hc,he⟩
    · rintro ⟨c,k,hc,he⟩
      obtain ⟨hk,ok⟩ := (spec c).2.1 k he
      exact ⟨c,k,hc,hk,fun i => ok i (Finset.mem_univ _)⟩
    · intro c k hc he
      obtain ⟨hk,ok⟩ := (spec c).2.1 k he
      exact ht c k hc ⟨hk,fun i => ok i (Finset.mem_univ _)⟩
