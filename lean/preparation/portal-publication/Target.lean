import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.SetTheory.Cardinal.Finite

def wishpool_target_prop : Prop :=
  ∀ k : ℕ,
    let Cell := Fin (2 * k + 1) × Fin (2 * k + 1)
    let puncturedGrid (hole : Cell) : SimpleGraph {v : Cell // v ≠ hole} :=
      { Adj := fun a b =>
          (a.val.1.val = b.val.1.val ∧
            (a.val.2.val + 1 = b.val.2.val ∨ b.val.2.val + 1 = a.val.2.val)) ∨
          (a.val.2.val = b.val.2.val ∧
            (a.val.1.val + 1 = b.val.1.val ∨ b.val.1.val + 1 = a.val.1.val))
        symm.symm := by
          intro a b hadj
          rcases hadj with ⟨hsame, hnext⟩ | ⟨hsame, hnext⟩
          · exact Or.inl ⟨hsame.symm, hnext.symm⟩
          · exact Or.inr ⟨hsame.symm, hnext.symm⟩
        loopless.irrefl := by
          intro a
          simp }
    let total := Nat.card (Σ hole : Cell,
      {matching : (puncturedGrid hole).Subgraph // matching.IsPerfectMatching})
    ∃ coefficient : ℕ, total = 2 ^ k * coefficient ∧ coefficient % 8 = 1
