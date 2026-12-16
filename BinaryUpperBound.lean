module

public import Finish
public import Small
public import Witness

/-!
Sharpness of the binary upper bound for every positive binary weight.
The minimization is over arbitrary sums of two earlier terms.
-/

@[expose] public section

namespace BUB

open KS.Endpoint

/-- Whole open intervals at each dyadic scale have the stated lower bound. -/
theorem intervals (w : ℕ) (hw : 2 ≤ w) : Interval w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases h : w ≤ 4
    · exact small_interval w hw h
    · exact interval_step (by omega) (fun j hj hlt => ih j hlt hj)

/-- The displayed binary length is attained and is minimal even for arbitrary
parent choices. Appending any number of doublings preserves equality. -/
theorem binary_upper_bound (w b : ℕ) (hw : 1 ≤ w) :
    (Nat.digits 2 (2^b*x w)).sum = w ∧ Nat.log 2 (2^b*x w) = L w + b ∧
    (∃ c, SiteChain (2^b*x w) (L w+b+w-1) c) ∧
    (∀ r c, SiteChain (2^b*x w) r c → L w+b+w-1 ≤ r) :=
  sharp_binary intervals w b hw

/-- One infinite chain is optimal at every term, with small-step counts
tending to infinity. This implies unbounded minimality in Flammenkamp's sense. -/
theorem infinite_binary_chain :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      (∀ i, SiteChain (a i) i a ∧ i = Nat.log 2 (a i) + (Nat.digits 2 (a i)).sum - 1 ∧
        (∀ r c, SiteChain (a i) r c → i ≤ r)) ∧
      (∀ B : ℕ, ∃ i₀, ∀ i ≥ i₀, Nat.log 2 (a i) + B ≤ i) :=
  sharp_infinite intervals

end BUB

#print axioms BUB.intervals
#print axioms BUB.binary_upper_bound
#print axioms BUB.infinite_binary_chain
