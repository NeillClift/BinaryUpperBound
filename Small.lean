module

public import Normalize
public import Path

/-! The initial intervals. A single bypass must send the endpoint below
the preceding interval. At weights three and four this forces every
operand to contribute at least one seventh of its sum. -/
@[expose] public section

namespace BUB

private theorem interval_two : Interval 2 := by
  intro b n r c hc low _
  have h := (KS.Endpoint.entry_bounds hc r le_rfl).2
  rw [hc.2.1] at h
  have xl : x 2 - 1 = 2 := by decide
  have el : L 2 = 1 := by decide
  rw [xl,←pow_succ'] at low
  rw [el]
  by_contra! hr
  exact (low.trans_le (h.trans (Nat.pow_le_pow_right (by decide) (show r ≤ b+1 by omega)))).false

private theorem ratio_cap {r w b : ℕ} (hw : 3 ≤ w) (hw' : w ≤ 4)
    (old : Interval (w-1)) (p : Prog r) (hr : r ≤ L w + b + w - 2)
    (low : (x w-1)*2^b < p.a r) (high : p.a r < (x w+1)*2^b)
    (i : ℕ) (hi : 0 < i) (hi' : i ≤ r) :
    (p.a i : ℚ) ≤ 7 * p.a (p.lo i) := by
  have ht := (List.singleton_sublist.2 (p.mem_ratio hi hi')).subperm
  obtain ⟨m,d,c,hc,hn,hm,he⟩ := bypass p ht
  simp only [List.length_singleton] at hn
  simp only [List.prod_singleton] at he
  have hu := above_excl (i:=w-1) (j:=w) (b:=b) (by omega) (by omega) old hc
    (by omega) (hm.trans_lt high)
  have hl := (above_iff (show 2 ≤ w by omega)).mp low
  have key : 7 * mant (w-1-1) ≤ 6 * mant (w-1) := by
    rcases (show w=3 ∨ w=4 by omega) with rfl|rfl <;> norm_num [mant,scale,L,x]
  have le : (7:ℚ)*m ≤ 6*p.a r := by
    calc
      _ ≤ 7 * (mant (w-1-1) * 2^(L w+b)) :=
        mul_le_mul_of_nonneg_left hu (by norm_num)
      _ = (7 * mant (w-1-1)) * 2^(L w+b) := by ring
      _ ≤ (6 * mant (w-1)) * 2^(L w+b) :=
        mul_le_mul_of_nonneg_right key (powpos _).le
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl.le (by norm_num)
  have rat : (7:ℚ) ≤ 6*p.ratio i := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < p.a r by exact_mod_cast p.pos _ le_rfl)
    calc
      _ ≤ m*p.ratio i*7 := mul_le_mul_of_nonneg_right he (by norm_num)
      _ = 7*m*p.ratio i := by ring
      _ ≤ 6*p.a r*p.ratio i :=
        mul_le_mul_of_nonneg_right le (le_trans zero_le_one (p.range_ratio hi hi').1.le)
      _ = _ := by ring
  have hp := p.prev i hi hi'
  have pos : (0:ℚ)<p.a (p.hi i) := by exact_mod_cast p.pos _ (by omega)
  rw [Prog.ratio, ← mul_div_assoc, le_div_iff₀ pos] at rat
  have eq : (p.a i : ℚ) = p.a (p.lo i)+(p.a (p.hi i):ℚ) := by
    exact_mod_cast p.step i hi hi'
  linarith only [eq,rat]

private theorem interval_next (w : ℕ) (hw : 3 ≤ w) (hw' : w ≤ 4)
    (old : Interval (w-1)) : Interval w := by
  intro b n r c hc low high
  by_contra! h
  obtain ⟨k,hk,p,e⟩ := normalizeProg hc
  subst n
  have cap := ratio_cap hw hw' old p (by omega) low high
  have H : p.a k ^ 2 * 3^b ≤ 4^b * 3^k := by
    exact_mod_cast path_small p b (order_bound (by omega : 2 ≤ w) low high) cap
  have check : 3^(L w+w-2) ≤ (x w-1)^2 := by
    rcases (show w=3 ∨ w=4 by omega) with rfl|rfl <;> decide
  have bound : p.a k ^ 2 ≤ ((x w-1)*2^b)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a:=3) (n:=b) (by decide))
    calc
      _ = p.a k ^ 2 * 3^b := Nat.mul_comm _ _
      _ ≤ 4^b * 3^k := H
      _ ≤ 4^b * 3^(b+(L w+w-2)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 4^b * 3^b * 3^(L w+w-2) := by rw [pow_add 3 b,mul_assoc]
      _ ≤ 4^b * 3^b * (x w-1)^2 := Nat.mul_le_mul_left _ check
      _ = 3^b * ((x w-1)*2^b)^2 := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm b 2, pow_mul]
        ring
  exact low.not_ge ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp bound)

theorem small_interval (w : ℕ) (lo : 2 ≤ w) (hi : w ≤ 4) : Interval w := by
  have h3 := interval_next 3 (by decide) (by decide) interval_two
  rcases (show w=2 ∨ w=3 ∨ w=4 by omega) with rfl|rfl|rfl
  · exact interval_two
  · exact h3
  · exact interval_next 4 (by decide) (by decide) h3

end BUB
