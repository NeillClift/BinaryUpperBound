module

public import Base

/-!
Multiplicative prefix comparison for the charge on ordinary-chain operand ratios.
All calculations use rationals, including the two-point transfer replacing
convexity in logarithmic coordinates. Only the actual ratios have to be sorted.
-/

@[expose] public section

namespace BUB

private theorem major_charge_pos (x : ℚ) : 0 < charge x :=
  lt_of_lt_of_le zero_lt_one (charge_one x)

private theorem major_prod_pos (xs : List ℚ) : 0 < (xs.map charge).prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_pos (major_charge_pos _) ih

private theorem charge_anti {a b : ℚ} (ha : 1 < a) (hab : a ≤ b) (hb : b ≤ 2) :
    charge b ≤ charge a := by
  have da : 0 < 8 * (a-1) := by linarith
  have db : 0 < 8 * (b-1) := by linarith
  unfold charge
  refine max_le (le_max_left _ _) ?_
  by_cases h : 3 ≤ 2*b
  · apply le_trans _ (le_max_left _ _)
    rw [div_le_iff₀ db]
    have aux : 0 ≤ b^2 + 2*b - 4 := by nlinarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) aux]
  · apply le_trans _ (le_max_right _ _)
    rw [div_le_div_iff₀ db da]
    have p : 0 ≤ a * b := by exact mul_nonneg (by linarith) (by linarith)
    have coeff : 0 ≤ a^2 + a*b + b^2 - (a+b)*(a*b) := by
      nlinarith only [sq_nonneg (b-a), mul_nonneg (show 0 ≤ 3-(a+b) by linarith) p]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) coeff]

/-- Moving two ratios inwards while preserving their product cannot
increase the product of their charges. -/
private theorem charge_transfer {a b x u : ℚ} (ha : 1 < a) (hb : b ≤ 2)
    (ax : a ≤ x) (xb : x ≤ b) (au : a ≤ u) (ub : u ≤ b) (eq : x*u = a*b) :
    charge x * charge u ≤ charge a * charge b := by
  by_cases hx : charge x = 1
  · rw [hx, one_mul]
    exact (charge_anti ha au (ub.trans hb)).trans
      (le_mul_of_one_le_right (major_charge_pos a).le (charge_one _))
  by_cases hu : charge u = 1
  · rw [hu, mul_one]
    exact (charge_anti ha ax (xb.trans hb)).trans
      (le_mul_of_one_le_right (major_charge_pos a).le (charge_one _))
  have hsum : x + u ≤ a + b := by
    apply le_of_mul_le_mul_left _ (show 0 < a by linarith)
    nlinarith only [eq, mul_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr au)]
  have da : 0 < 8*(a-1) := by linarith
  have db : 0 < 8*(b-1) := by linarith
  have dx : 0 < 8*(x-1) := by linarith
  have du : 0 < 8*(u-1) := by linarith
  have hx' : charge x = x ^ 3 / (8 * (x-1)) :=
    max_eq_right (le_of_not_ge fun he => hx (max_eq_left he))
  have hu' : charge u = u ^ 3 / (8 * (u-1)) :=
    max_eq_right (le_of_not_ge fun he => hu (max_eq_left he))
  have pa : 0 ≤ a^3 := pow_nonneg (by linarith) _
  have pb : 0 ≤ b^3 := pow_nonneg (by linarith) _
  rw [hx',hu']
  apply le_trans _ (mul_le_mul (le_max_right 1 (a^3/(8*(a-1))))
    (le_max_right 1 (b^3/(8*(b-1)))) (div_nonneg pb db.le) (major_charge_pos a).le)
  rw [div_mul_div_comm,div_mul_div_comm, ← mul_pow, eq, mul_pow]
  apply div_le_div_of_nonneg_left (mul_nonneg pa pb) (mul_pos da db)
  nlinarith only [hsum, eq]

/-- Take one ratio x out of the comparison list by locating a crossing
a ≤ x ≤ b. Keep scanning while the next value is below x. Ratios before
the crossing stay unchanged. At the crossing replace a,b by ab/x. The
prefixes before x cost at most x^k, and after it conserve the product. -/
private theorem remove_ratio {x a : ℚ} (ys : List ℚ) (ha : 1 < a) (ax : a ≤ x)
    (hx : x ≤ 2) (hys : ∀ z ∈ ys, 1 < z ∧ z ≤ 2) :
    ∃ zs : List ℚ, zs.length = ys.length ∧
      (∀ z ∈ zs, 1 < z ∧ z ≤ 2) ∧
      charge x * (zs.map charge).prod ≤ charge a * (ys.map charge).prod ∧
      (∀ k : ℕ, (zs.take k).prod ≤ x^k ∨
                x * (zs.take k).prod ≤ a * (ys.take k).prod) := by
  have pa : 0 < a := by linarith
  have px : 0 < x := pa.trans_le ax
  induction ys generalizing a with
  | nil =>
    refine ⟨[], rfl, hys, ?_, ?_⟩
    · simpa using charge_anti ha ax hx
    · intro k
      left
      simpa using one_le_pow₀ (ha.le.trans ax) (n := k)
  | cons b ys ih =>
    obtain ⟨⟨hb, hb'⟩, htail⟩ := List.forall_mem_cons.mp hys
    by_cases xb : x ≤ b
    · let u := a*b/x
      have xu : x*u = a*b := by
        rw [mul_comm]
        exact div_mul_cancel₀ _ px.ne'
      have au : a ≤ u := by
        apply (le_div_iff₀ px).mpr
        exact mul_le_mul_of_nonneg_left xb pa.le
      have ub : u ≤ b := by
        apply (div_le_iff₀ px).mpr
        rw [mul_comm b x]
        exact mul_le_mul_of_nonneg_right ax (by linarith)
      refine ⟨u :: ys, rfl, List.forall_mem_cons.mpr ⟨⟨ha.trans_le au, ub.trans hb'⟩, htail⟩, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (charge_transfer ha hb' ax xb au ub xu)
          (major_prod_pos ys).le
      · intro k
        cases k with
        | zero => left; simp
        | succ k =>
          right
          simp only [List.take_succ_cons, List.prod_cons, ← mul_assoc, xu, le_refl]
    · obtain ⟨zs, hz, hzs, hc, hp⟩ := ih hb (le_of_not_ge xb) htail (by linarith)
      refine ⟨a :: zs, by simp [hz],
        List.forall_mem_cons.mpr ⟨⟨ha,ax.trans hx⟩, hzs⟩, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons]
        rw [mul_left_comm (charge x) (charge a)]
        exact mul_le_mul_of_nonneg_left hc (major_charge_pos a).le
      · intro k
        cases k with
        | zero => left; simp
        | succ k =>
          simp only [List.take_succ_cons, List.prod_cons]
          rcases hp k with h|h
          · left
            rw [pow_succ']
            exact (mul_le_mul_of_nonneg_left h pa.le).trans
              (mul_le_mul_of_nonneg_right ax (pow_nonneg px.le _))
          · right
            rw [mul_left_comm x a]
            exact mul_le_mul_of_nonneg_left h pa.le

private theorem power_le_take {x : ℚ} {xs : List ℚ} (px : 0 < x)
    (hx : ∀ z ∈ xs, x ≤ z) (k : ℕ) (hk : k ≤ xs.length) :
    x^k ≤ (xs.take k).prod := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons a xs =>
      obtain ⟨ha, htail⟩ := List.forall_mem_cons.mp hx
      rw [List.take_succ_cons, List.prod_cons, pow_succ']
      exact mul_le_mul ha (ih htail (Nat.le_of_succ_le_succ hk))
        (pow_nonneg px.le _) (px.le.trans ha)

/-- Multiplicative weak majorization. Initial products of the actual ratios
bound those of the comparison list from above. The charge products then
obey the reverse inequality. -/
theorem major {xs ys : List ℚ} (hlen : xs.length = ys.length)
    (hx : xs.Pairwise (· ≤ ·)) (hxs : ∀ z ∈ xs, 1 < z ∧ z ≤ 2)
    (hys : ∀ z ∈ ys, 1 < z ∧ z ≤ 2)
    (h : ∀ k ≤ xs.length, (ys.take k).prod ≤ (xs.take k).prod) :
    (xs.map charge).prod ≤ (ys.map charge).prod := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp hlen.symm
    simp [hy]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons a ys =>
      obtain ⟨⟨p, hx₂⟩, hxt⟩ := List.forall_mem_cons.mp hxs
      obtain ⟨⟨ha, _⟩, hyt⟩ := List.forall_mem_cons.mp hys
      obtain ⟨hl, ht⟩ := List.pairwise_cons.mp hx
      have px : 0 < x := zero_lt_one.trans p
      have ax : a ≤ x := by
        simpa using h 1 (by simp)
      obtain ⟨zs, hz, hzs, hc, hp⟩ := remove_ratio ys ha ax hx₂ hyt
      have len : xs.length = zs.length := (Nat.succ.inj hlen).trans hz.symm
      have tails : (xs.map charge).prod ≤ (zs.map charge).prod := by
        apply ih len ht hxt hzs
        intro k hk
        rcases hp k with hpow|he
        · exact hpow.trans (power_le_take px hl k hk)
        · have hh := h (k+1) (Nat.succ_le_succ hk)
          simp only [List.take_succ_cons, List.prod_cons] at hh
          exact le_of_mul_le_mul_left (he.trans hh) px
      simp only [List.map_cons, List.prod_cons]
      exact (mul_le_mul_of_nonneg_left tails (major_charge_pos x).le).trans hc

end BUB
