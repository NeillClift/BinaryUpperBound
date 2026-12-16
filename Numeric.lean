module

public import Budget

/-!
The comparison charge has a strict margin at weight five. The margin
continues forever by comparing one new ratio against one new dyadic gap.
-/

@[expose] public section

namespace BUB

private theorem budget_five :
    (16:ℚ)^3 * ((budget 4).map charge).prod < 2^(L 5) * (mant 4)^5 := by
  norm_num [budget, x, L, scale, mant, charge, max_def]

private theorem ratio_frac {u v s : ℚ} (hu : 0 < u) (hv : v = u + 1/s) :
    (v/u)^3 / (8*(v/u-1)) = (v^3*s)/(8*u^2) := by
  have h : 8*(v/u-1) = 8/(s*u) := by
    rw [hv, add_div, div_self hu.ne', add_sub_cancel_left, div_div, mul_one_div]
  rw [h, div_pow, div_eq_mul_inv (v^3/u^3), inv_div, div_mul_div_comm]
  apply (div_eq_div_iff (mul_pos (pow_pos hu 3) (by norm_num)).ne'
    (mul_pos (by norm_num) (pow_pos hu 2)).ne').mpr
  ring

private theorem grow_one {u v s : ℚ} (hu : 0 < u) (hu2 : u ≤ 2) (hs : 4 ≤ s)
    (hv : v = u + 1/s) :
    (s * u^5) * (16 * charge (v/u)) ≤ (s^2 * 4) * v^5 := by
  have sp : 0 < s := by linarith
  have huv : u ≤ v := by rw [hv]; exact le_add_of_nonneg_right (div_nonneg zero_le_one sp.le)
  have vp := hu.trans_le huv
  have hu3 : u^3 ≤ 2*v^2 := by
    rw [pow_succ' u 2]
    exact mul_le_mul hu2 (pow_le_pow_left₀ hu.le huv 2) (pow_pos hu _).le (by norm_num)
  rw [charge, max_def]
  split
  · rw [ratio_frac hu hv]
    calc
      s*u^5 * (16 * (v^3*s/(8*u^2))) = u^3 * (2*s^2*v^3) := by
        rw [← mul_div_assoc, ← mul_div_assoc, div_eq_iff (mul_pos (by norm_num) (pow_pos hu 2)).ne']
        ring
      _ ≤ 2*v^2 * (2*s^2*v^3) := mul_le_mul_of_nonneg_right hu3
        (mul_pos (mul_pos (by norm_num) (pow_pos sp _)) (pow_pos vp _)).le
      _ = s^2*4*v^5 := by ring
  · calc
      s*u^5 * (16*1) = 4*u^5 * (4*s) := by ring
      _ ≤ s*v^5 * (4*s) := mul_le_mul_of_nonneg_right
        (mul_le_mul hs (pow_le_pow_left₀ hu.le huv 5) (pow_pos hu _).le sp.le)
        (mul_pos (by norm_num) sp).le
      _ = s^2*4*v^5 := by ring

private theorem grow_step {w : ℕ} (hw : 5 ≤ w) :
    ((2:ℚ)^(L w) * (mant (w-1))^5) * (16 * charge (mant w / mant (w-1))) ≤
      2^(L (w+1)) * (mant w)^5 := by
  have hi : 1 ≤ w-1 := by omega
  have he : mant w = mant (w-1) + 1/scale w := by
    have h := next_mant hi
    rw [Nat.sub_add_cancel (by omega : 1 ≤ w)] at h
    exact h
  have hs : 4 ≤ scale w := by
    have hl : 2 ≤ L w := by
      exact le_trans (by decide : 2 ≤ L 3) (lm (by decide) (by omega))
    change (4:ℚ) ≤ 2^L w
    exact le_trans (by norm_num : (4:ℚ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) hl)
  rw [L_succ (by omega : 4 ≤ w), Nat.mul_comm 2 (L w), pow_add, pow_mul,
    show (2:ℚ)^2 = 4 by norm_num]
  exact grow_one (mpos hi) (mant_bounds hi).2.le hs he

/-- The largest possible charge product from the earlier prefix intervals
cannot pay for the binary gap to the current witness. -/
theorem strict_budget {w : ℕ} (hw : 5 ≤ w) :
    (16:ℚ)^(w-2) * ((budget (w-1)).map charge).prod < 2^(L w) * (mant (w-1))^5 := by
  induction w, hw using Nat.le_induction with
  | base => exact budget_five
  | succ w hw ih =>
    have h : budget w = (mant w / mant (w-1)) :: budget (w-1) := by
      obtain _|w := w
      · omega
      rw [budget, ite_eq_right (by omega : w ≠ 0), Nat.succ_sub_one]
    rw [Nat.succ_sub_one, h, List.map_cons, List.prod_cons,
      show w+1-2 = w-2+1 by omega, pow_succ,
      mul_comm (charge _) _, mul_mul_mul_comm]
    exact (mul_lt_mul_of_pos_right ih
      (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (charge_one _)))).trans_le (grow_step hw)

end BUB
