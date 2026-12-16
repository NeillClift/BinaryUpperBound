module

public import Base
public import Endpoint

@[expose] public section

namespace BUB

def L (w : ℕ) : ℕ := if w ≤ 3 then w - 1 else 3 * 2^(w-3) - 2

def x : ℕ → ℕ
  | 0 => 0
  | w+1 => 2^(L (w+1)-L w)*x w + 1

def Interval (w : ℕ) : Prop :=
  ∀ (b n r : ℕ) (c : ℕ → ℕ), KS.Endpoint.SiteChain n r c →
    (x w - 1) * 2^b < n → n < (x w + 1) * 2^b → L w + b + w - 1 ≤ r

theorem L_succ {w : ℕ} (h : 4 ≤ w) : L (w+1) = 2*L w + 2 := by
  unfold L
  rw [ite_eq_right (by omega : ¬w+1 ≤ 3), ite_eq_right (by omega : ¬w ≤ 3),
    show w+1-3 = w-3+1 by omega, pow_succ]
  have := Nat.two_pow_pos (w-3)
  omega

theorem L_lt {w : ℕ} (h : 1 ≤ w) : L w < L (w+1) := by
  by_cases hw : 4 ≤ w
  · rw [L_succ hw]; omega
  · have : w = 1 ∨ w = 2 ∨ w = 3 := by omega
    rcases this with rfl|rfl|rfl <;> decide

theorem x_pos {w : ℕ} (h : 1 ≤ w) : 0 < x w := by
  cases w with
  | zero => omega
  | succ w => rw [x]; omega

theorem x_odd (w : ℕ) : x (w+1) % 2 = 1 := by
  by_cases hw : w = 0
  · subst w; decide
  · have := L_lt (w := w) (by omega)
    rw [x, show L (w+1)-L w = L (w+1)-L w-1 + 1 by omega, pow_succ', mul_assoc]
    omega

theorem x_bounds {w : ℕ} (h : 1 ≤ w) :
    2^(L w) ≤ x w ∧ x w < 2^(L w + 1) := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases hw : w = 0
    · subst w; decide
    · obtain ⟨low,high⟩ := ih (by omega)
      have hl := L_lt (w := w) (by omega)
      let d := L (w+1)-L w
      have sum : d + L w = L (w+1) := by unfold d; omega
      have two : 2 ≤ 2^d :=
        Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ d by omega)
      have lo := Nat.mul_le_mul_left (2^d) low
      have hi := Nat.mul_le_mul_left (2^d) (show x w + 1 ≤ 2^(L w+1) by omega)
      rw [← pow_add, sum] at lo
      rw [mul_add, mul_one, ← pow_add, ← add_assoc, sum] at hi
      rw [x]
      change 2 ^ L (w+1) ≤ 2^d*x w + 1 ∧ 2^d*x w + 1 < 2 ^ (L (w+1)+1)
      omega

end BUB
