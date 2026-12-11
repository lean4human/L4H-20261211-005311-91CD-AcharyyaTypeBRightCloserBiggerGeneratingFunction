import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ n k : ℕ,
      let blockIndices := Finset.range (2 * k + 1)
      let signedIndices := (Finset.univ : Finset (Fin (2 * n + 1)))
      let signedLetter := fun (i : Fin (2 * n + 1)) => (i.val : ℤ) - (n : ℤ)
      let letters := signedIndices.image signedLetter
      let block := fun (partition : List (Finset ℤ)) (j : ℕ) => partition[j]?.getD ∅
      let minAbs := fun (s : Finset ℤ) => (s.image Int.natAbs).min.untopD 0
      let maxAbs := fun (s : Finset ℤ) => s.sup Int.natAbs
      let negate := fun (s : Finset ℤ) => s.image fun z => -z
      let standard := fun (partition : List (Finset ℤ)) =>
        (∀ j ∈ blockIndices, (block partition j).Nonempty) ∧
        0 ∈ block partition 0 ∧ negate (block partition 0) = block partition 0 ∧
        (∀ r ∈ Finset.range k,
          block partition (2 * r + 2) = negate (block partition (2 * r + 1))) ∧
        (∀ r ∈ Finset.range k,
          (minAbs (block partition (2 * r + 2)) : ℤ) ∈ block partition (2 * r + 2)) ∧
        (∀ r ∈ Finset.range (k + 1), ∀ t ∈ Finset.range (k + 1), r < t →
          minAbs (block partition (2 * r)) < minAbs (block partition (2 * t)))
      let labelings := (Finset.univ : Finset (Fin (2 * n + 1) → Fin (2 * k + 1)))
      let partitions := (labelings.image fun label =>
        (List.range (2 * k + 1)).map fun j =>
          (signedIndices.filter fun i => (label i).val = j).image signedLetter).filter standard
      let rcb := fun (partition : List (Finset ℤ)) =>
        ((letters.product blockIndices).filter fun p =>
          (∃ i ∈ Finset.range p.2, p.1 ∈ block partition i) ∧
          0 < p.1 ∧ p.1 ≤ (maxAbs (block partition p.2) : ℤ)).card
      let q := (Polynomial.X : Polynomial ℕ)
      let qStirling : ℕ → ℕ → Polynomial ℕ :=
        Nat.rec (motive := fun _ => ℕ → Polynomial ℕ)
          (fun j => if j = 0 then 1 else 0)
          (fun _ prev j =>
            let stayTerm := ((Finset.range (2 * j + 1)).sum fun a => q ^ a) * prev j
            match j with
            | 0 => stayTerm
            | Nat.succ h => prev h + stayTerm)
      (partitions.sum fun partition => q ^ rcb partition) = q ^ (k * (k - 1)) * qStirling n k
