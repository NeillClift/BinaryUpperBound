module

public import Compare
public import Numeric
public import Path

/-!
End of the interval induction. All estimates are over naturals and rationals.
The factors 2^b cancel, so a single proof works at every dyadic scale.
-/
@[expose] public section

namespace BUB
open KS.Endpoint

private theorem count_bound (w : ℕ) (hw : 1 ≤ w) : w-1 ≤ L w := by
  induction w, hw using Nat.le_induction with
  | base => decide
  | succ w h ih =>
    have := L_lt h
    omega

private theorem charge_pos (xs : List ℚ) : 0 < (xs.map charge).prod := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_pos (zero_lt_one.trans_le (charge_one z)) ih

theorem interval_step {w : ℕ} (hw : 5 ≤ w)
    (ih : ∀ j, 2 ≤ j → j < w → Interval j) : Interval w := by
  intro b n r c hc lo hi
  by_contra! he
  obtain ⟨d,hd,p,eq⟩ := normalizeProg hc
  subst n
  have hq := order_bound (by omega : 2 ≤ w) lo hi
  have low := (above_iff (by omega : 2 ≤ w)).mp lo
  have mp := (mant_bounds (show 1 ≤ w-1 by omega)).1
  have pos := powpos (L w+b)
  have le : w-2 ≤ d := by
    have hlo : (2:ℚ)^(L w+b) < p.a d :=
      lt_of_le_of_lt (le_mul_of_one_le_left pos.le mp) low
    have entry (i : ℕ) (h : i ≤ d) : p.a i ≤ 2^i := by
      induction i with
      | zero => simp [p.start]
      | succ i h' =>
        have le (j : ℕ) (hj : j < i+1) : p.a j ≤ 2^i := by
          apply le_trans _ (h' (by omega))
          rcases (show j ≤ i by omega).eq_or_lt with e|e
          · rw [e]
          · exact (p.inc _ _ e (by omega)).le
        have h1 := p.prev _ (Nat.succ_pos _) h
        have h2 := p.ord _ (Nat.succ_pos _) h
        rw [p.step _ (by omega) h,pow_succ,Nat.mul_two]
        exact Nat.add_le_add (le _ (lt_of_le_of_lt h2 h1)) (le _ h1)
    have up : (p.a d : ℚ) ≤ 2^d := by exact_mod_cast entry d le_rfl
    have := count_bound w (by omega)
    by_contra! ht
    exact (hlo.trans_le up).not_ge (pow_le_pow_right₀ (by norm_num) (by omega))
  have cmp := comparison (by omega : 2 ≤ w) ih p (by omega) le lo hi
  have e : 0 < (2:ℚ)^b * 16^(L w+b) := mul_pos (powpos b) (pow_pos (by norm_num) _)
  have upper : (p.a d : ℚ)^5 < (mant (w-1)*2^(L w+b))^5 := by
    calc
      _ ≤ _ := path_bound p b hq
      _ ≤ (2:ℚ)^b*16^(L w+b+(w-2)) * ((budget (w-1)).map charge).prod := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (by omega)) (powpos _).le) cmp
          (charge_pos _).le (mul_nonneg (powpos _).le (pow_pos (by norm_num) _).le)
      _ = 2^b * 16^(L w+b) * (16^(w-2)*((budget (w-1)).map charge).prod) := by
        rw [pow_add 16 (L w+b)]; ring
      _ < 2^b * 16^(L w+b) * (2^L w * mant (w-1)^5) :=
        mul_lt_mul_of_pos_left (strict_budget hw) e
      _ = _ := by
        rw [show (16:ℚ) = 2^4 by norm_num, ← pow_mul, mul_pow (mant _), ← pow_mul]
        rw [← pow_add,← mul_assoc,← pow_add,mul_comm ((mant (w-1)) ^ 5)]
        congr 2
        omega
  exact upper.not_ge (pow_le_pow_left₀ (mul_nonneg (by linarith) pos.le) low.le _)

end BUB
