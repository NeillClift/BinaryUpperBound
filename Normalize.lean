module

public import Pattern
public import Delete

/-! Normalized binary prefixes and their nested open intervals. -/
@[expose] public section

namespace BUB

def scale (j : ℕ) : ℚ := 2 ^ L j
def mant (j : ℕ) : ℚ := x j / scale j
def roof (j : ℕ) : ℚ := (x j + 1 : ℚ) / scale j

theorem scpos (j : ℕ) : 0 < scale j := pow_pos (by norm_num) _
theorem powpos (k : ℕ) : 0 < (2:ℚ)^k := pow_pos (by norm_num) _

theorem lm {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : L i ≤ L j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact ih.trans (L_lt (hi.trans h)).le

theorem mant_bounds {i : ℕ} (hi : 1 ≤ i) : 1 ≤ mant i ∧ mant i < 2 := by
  obtain ⟨hl,hu⟩ := x_bounds hi
  unfold mant
  rw [le_div_iff₀ (scpos i),div_lt_iff₀ (scpos i),one_mul,scale,← pow_succ']
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem mpos {i : ℕ} (hi : 1 ≤ i) : 0 < mant i :=
  lt_of_lt_of_le zero_lt_one (mant_bounds hi).1

theorem step_eq {i : ℕ} (hi : 1 ≤ i) :
    mant i * scale (i+1) + 1 = (x (i+1) : ℚ) := by
  have e : scale (i+1) = scale i * 2^(L (i+1)-L i) := by
    rw [scale,scale, ← pow_add,Nat.add_sub_of_le (L_lt hi).le]
  rw [e,← mul_assoc,mant,div_mul_cancel₀ _ (scpos i).ne',x]
  push_cast
  ring

theorem next_mant {i : ℕ} (hi : 1 ≤ i) : mant (i+1) = mant i + 1/scale (i+1) := by
  unfold mant
  rw [div_eq_iff (scpos _).ne', add_mul,div_mul_cancel₀ _ (scpos _).ne']
  exact (step_eq hi).symm

theorem mant_le {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) : mant i ≤ mant j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    rw [next_mant (hi.trans h)]
    exact le_add_of_le_of_nonneg ih (div_nonneg zero_le_one (scpos _).le)

theorem roof_le {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) : roof j ≤ roof i := by
  have rf (k) : roof k = mant k + 1/scale k := by rw [roof,add_div,mant]
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    apply le_trans _ ih
    rw [rf,rf,next_mant (hi.trans h),add_assoc,← add_div]
    apply add_le_add_right
    rw [div_le_div_iff₀ (scpos _) (scpos _), one_mul,show (1:ℚ)+1=2 by norm_num]
    unfold scale
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (L_lt (hi.trans h))

theorem below {j b n : ℕ} (h : n < (x j+1)*2^b) :
    (n : ℚ) < roof j * 2^(L j+b) := by
  rw [pow_add,← mul_assoc,roof,scale,div_mul_cancel₀ _ (powpos _).ne']
  exact_mod_cast h

theorem above_iff {j b n : ℕ} (hj : 2 ≤ j) :
    (x j-1)*2^b < n ↔ mant (j-1) * 2^(L j+b) < (n : ℚ) := by
  obtain _|j := j
  · omega
  rw [Nat.succ_sub_one,pow_add,← mul_assoc]
  have e : mant j * 2^(L (j+1)) = ((x (j+1)-1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (x_pos (by omega)), Nat.cast_one,← step_eq (by omega : 1≤j),add_sub_cancel_right]
    rfl
  rw [e]
  norm_cast

theorem above_excl {i j b n r : ℕ} {c : ℕ → ℕ}
    (hi : 2 ≤ i) (hij : i ≤ j) (interval : Interval i)
    (hc : KS.Endpoint.SiteChain n r c) (hr : r ≤ L j + b + i - 2)
    (hu : n < (x j+1)*2^b) :
    (n : ℚ) ≤ mant (i-1) * 2^(L j+b) := by
  let u := L j + b - L i
  have e : L i + u = L j+b := by
    unfold u
    have := lm (by omega : 1 ≤ i) hij
    omega
  by_contra! h
  rw [← e,← above_iff hi] at h
  have upper := (below hu).trans_le
    (mul_le_mul_of_nonneg_right (roof_le (by omega : 1≤i) hij) (powpos _).le)
  rw [← e,pow_add,← mul_assoc,roof,scale,div_mul_cancel₀ _ (powpos _).ne'] at upper
  have h' := interval u n r c hc h (by exact_mod_cast upper)
  omega

theorem order_bound {w b n : ℕ} (hw : 2 ≤ w)
    (lo : (x w - 1)*2^b < n) (hi : n < (x w + 1)*2^b) : ¬ 2^(b+1) ∣ n := by
  obtain _|w := w
  · omega
  have hx := x_odd w
  have hd := x_pos (show 1 ≤ w+1 by omega)
  rintro ⟨k,rfl⟩
  rw [pow_succ,Nat.mul_assoc,Nat.mul_comm (2^b)] at lo hi
  have hl := Nat.lt_of_mul_lt_mul_right lo
  have hu := Nat.lt_of_mul_lt_mul_right hi
  omega

end BUB
