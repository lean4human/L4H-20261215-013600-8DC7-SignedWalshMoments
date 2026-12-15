import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def unionDeficitAtLeast {n : ℕ} (F : Family n) (r d : ℕ) : Prop :=
  ∀ A : Fin r → Finset (Fin n), (∀ i, A i ∈ F) →
    ((Finset.univ.biUnion A).card : ℕ) + d ≤ n

def unnormalizedWalsh {n : ℕ} (F : Family n) (S : Finset (Fin n)) : ℤ :=
  ∑ A ∈ F, (-1 : ℤ) ^ (S ∩ A).card

def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k ≤ 4 → ∀ F : Family n, unionDeficitAtLeast F k 1 →
    ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card * unnormalizedWalsh F S ^ k = 0
