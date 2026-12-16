module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

namespace BUB

def charge (x : ℚ) : ℚ := max 1 (x ^ 3 / (8 * (x - 1)))

theorem charge_one (x : ℚ) : 1 ≤ charge x := le_max_left ..

structure Prog (r : ℕ) where
  a : ℕ → ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  start : a 0 = 1
  inc : ∀ i j, i < j → j ≤ r → a i < a j
  ord : ∀ i, 0 < i → i ≤ r → lo i ≤ hi i
  prev : ∀ i, 0 < i → i ≤ r → hi i < i
  step : ∀ i, 0 < i → i ≤ r → a i = a (lo i) + a (hi i)

variable {r : ℕ}

def Prog.ratio (p : Prog r) (i : ℕ) : ℚ := (p.a i : ℚ) / p.a (p.hi i)

def Prog.ratios (p : Prog r) (k : ℕ) : List ℚ :=
  (List.range k).map fun i => p.ratio (i+1)

theorem Prog.pos (p : Prog r) (i : ℕ) (hi : i ≤ r) : 0 < p.a i := by
  rcases i.eq_zero_or_pos with h|h
  · simp [h,p.start]
  · have := p.inc 0 i h hi
    omega

end BUB
