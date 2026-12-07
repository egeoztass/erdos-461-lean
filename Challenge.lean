/-
Copyright (c) 2026 Ege Öztaş.
The definitions smoothComponent and f are from Formal Conjectures.
Copyright 2026 The Formal Conjectures Authors.
Adapted file, distributed under Apache-2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two lower bounds related to Erdős problem 461

This statement imports only Mathlib. The requested linear bound remains open.
The two proof placeholders here are intentional. Solution.lean supplies the proofs.
-/

@[expose] public section

namespace Erdos461

open Filter

/-- Product of all prime factors of m strictly below t, with multiplicity.
An empty product is one. The window uses only positive m. -/
def smoothComponent (t n : ℕ) : ℕ :=
  (n.primeFactorsList.filter (· < t)).prod

/-- Number of distinct products among the t integers from n + 1 through n + t. -/
def f (n t : ℕ) : ℕ :=
  ((Finset.Icc (n + 1) (n + t)).image (smoothComponent t)).card

/-- Every window has at least the integer square root of its length in distinct values. -/
theorem sqrt_le_f (n t : ℕ) : Nat.sqrt t ≤ f n t := by
  sorry

/-- For each fixed positive ε the threshold in t is independent of the start n. -/
theorem eventually_rpow_one_sub_le_f (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, (t : ℝ) ^ (1 - ε) ≤ (f n t : ℝ) := by
  sorry

end Erdos461
