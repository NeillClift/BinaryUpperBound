module

public import KnuthStolarsky

/-! The rounded Knuth–Stolarsky bound is attained for every positive binary weight.
The stronger theorem Sharp.sharp_at also fixes any binade L ≥ 2(w−1). -/

@[expose] public section

/-! Base-four repunits and existence of an unrestricted addition chain. -/
namespace Sharp

def rep : ℕ → ℕ
  | 0 => 0
  | i+1 => 4 * rep i + 1

def Reach (n r : ℕ) : Prop := ∃ c : ℕ → ℕ, KS.Endpoint.SiteChain n r c

end Sharp

namespace Sharp

/-- Keep n at the cut, double k times and add the saved copy of n. -/
theorem extend {n r : ℕ} (h : Reach n r) (k : ℕ) :
    Reach (n + 2^k*n) (r+k+1) := by
  obtain ⟨c, start, finish, steps⟩ := h
  let d (i : ℕ) :=
    if i ≤ r then c i else if i ≤ r+k then 2^(i-r)*n else n + 2^k*n
  have before (i : ℕ) (hi : i ≤ r) : d i = c i := by simp [d, hi]
  have shift (a : ℕ) (ha : a ≤ k) : d (r+a) = 2^a*n := by
    cases a with
    | zero => simp [d, finish]
    | succ a =>
      rw [show d (r+a.succ) = 2^(r+a.succ-r)*n from
        (by unfold d; rw [ite_eq_right (by omega), ite_eq_left (by omega)])]
      rw [Nat.add_sub_cancel_left]
  have last : d (r+k+1) = n + 2^k*n := by
    unfold d
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨d, (before 0 (Nat.zero_le r)).trans start, last, ?_⟩
  intro i lo hi
  by_cases early : i ≤ r
  · obtain ⟨j,hj,u,hu,hju⟩ := steps i lo early
    exact ⟨j,hj,u,hu, by rw [before i early, before j (by omega), before u (by omega), hju]⟩
  by_cases endpt : i = r+k+1
  · subst i
    exact ⟨r,by omega,r+k,by omega,by rw [last, before r le_rfl, finish, shift k le_rfl]⟩
  let a := i-r-1
  have eq : i = r+(a+1) := by unfold a; omega
  refine ⟨r+a,by omega,r+a,by omega,?_⟩
  rw [eq, shift (a+1) (by omega), shift a (by omega), pow_succ]
  ring

private theorem rep_join (a b : ℕ) :
    rep (a+b) = rep a + 4^a * rep b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change 4 * rep (a+b) + 1 = (4 * rep a + 1) + 4^(a+1) * rep b
    rw [ih, pow_succ]
    ring

/-- A base-four repunit of power-of-two length is obtained by repeated
concatenation of two copies of the previous repunit. -/
theorem rep_reach (j : ℕ) : Reach (rep (2^j)) (2*(2^j-1)+j) := by
  induction j with
  | zero =>
    change Reach 1 0
    exact ⟨fun _ => 1, rfl, rfl, by intros; omega⟩
  | succ j ih =>
    have pos : 0 < 2^j := Nat.two_pow_pos j
    rw [pow_succ, Nat.mul_two, rep_join]
    rw [show (4:ℕ)^(2^j) = 2^(2*2^j) by rw [pow_mul]; rfl]
    rw [show 2*(2^j + 2^j - 1)+j.succ = 2*(2^j-1)+j + 2*2^j + 1 by omega]
    exact extend ih (2*2^j)

end Sharp

namespace Sharp

open KS.Propagation (population population_step)

private theorem rep_step (a : ℕ) : rep (a+1) = 4*rep a + 1 := by rw [rep]

-- A base-four digit 1 or 2 occupies exactly one of its two binary positions.
private theorem digit_weight (x d : ℕ) (hd : d = 1 ∨ d = 2) :
    population (4*x + d) = population x + 1 := by
  rw [population_step (4*x+d), population_step ((4*x+d)/2),
      show (4*x+d)/2/2 = x by omega]
  omega

private theorem ones_weight (v : ℕ) : population (rep v) = v := by
  induction v with
  | zero => simp [rep]
  | succ v ih => rw [rep, digit_weight _ _ (.inl rfl), ih]

-- The two repunits coincide at their low u digits, giving u twos below v ones.
private theorem overlap_weight (u v : ℕ) :
    population (rep u + rep (v+u)) = v+u := by
  induction u with
  | zero => simp [rep, ones_weight]
  | succ u ih =>
    rw [← Nat.add_assoc, rep_step u, rep_step (v+u),
        show 4*rep u + 1 + (4*rep (v+u) + 1) = 4*(rep u + rep (v+u)) + 2 by omega,
        digit_weight _ _ (.inr rfl), ih]

-- Shifting the second copy leaves k more ones below the overlapping part.
private theorem shifted_weight (k u v : ℕ) :
    population (rep (u+k) + 4^k * rep (v+u)) = v+u+k := by
  induction k with
  | zero => simp [overlap_weight]
  | succ k ih =>
    rw [← Nat.add_assoc u k 1, rep_step (u+k), Nat.pow_succ,
        Nat.mul_comm (4^k) 4, Nat.mul_assoc 4 (4^k),
        show 4*rep (u+k) + 1 + 4*(4^k * rep (v+u)) =
          4*(rep (u+k) + 4^k * rep (v+u)) + 1 by omega,
        digit_weight _ _ (.inl rfl), ih, Nat.add_assoc (v+u) k 1]

/-- From low to high the base-four digits are t ones, m−t twos and t ones. -/
theorem rep_digits (m t : ℕ) (_ht : 0 < t) (hm : t ≤ m) :
    population (rep m + 2^(2*t)*rep m) = m+t := by
  have h := shifted_weight t (m-t) t
  rw [show m-t+t = m by omega, show t+(m-t) = m by omega] at h
  rw [Nat.pow_mul, show (2:ℕ)^2 = 4 by rfl]
  exact h

end Sharp

namespace Sharp
open KS.Propagation (population population_scale)

/-- A base-four repunit has a one in its top digit. -/
private theorem rep_high (m : ℕ) (hm : 0 < m) : 2^(2*(m-1)) ≤ rep m := by
  cases m with
  | zero => omega
  | succ a =>
    rw [Nat.succ_sub_one, pow_mul, show (2:ℕ)^2 = 4 by rfl]
    clear hm
    induction a with
    | zero => decide
    | succ i ih =>
      rw [pow_succ, rep]
      omega

/-- Every positive weight w has a witness in the binade starting at 4^(w-1). -/
theorem witness (w : ℕ) (pos : 0 < w) :
    ∃ n : ℕ, population n = w ∧ 2^(2*(w-1)) ≤ n ∧
      Reach n (2*(w-1) + Nat.clog 2 w) := by
  by_cases one : w = 1
  · subst w
    refine ⟨1, ?_, by decide, ?_⟩
    · rw [KS.Propagation.population_step 1, show 1 / 2 = (0:ℕ) by decide,
        KS.Propagation.population_zero]
    · rw [Nat.clog_of_right_le_one (by decide : (1:ℕ) ≤ 1)]
      exact ⟨fun _ => 1, rfl, rfl, by intros; omega⟩
  have hc := Nat.clog_pos (by decide : (1:ℕ) < 2) (show 1 < w by omega)
  let j := Nat.clog 2 w - 1
  have jeq : Nat.clog 2 w = j + 1 := by unfold j; omega
  let m := 2^j
  have hm : 0 < m := Nat.two_pow_pos j
  have mw : m < w := by
    by_contra! h
    have := (Nat.clog_le_iff_le_pow (by decide : (1:ℕ) < 2)).mpr (show w ≤ 2^j from h)
    omega
  have wm : w ≤ m*2 := by
    have h := Nat.le_pow_clog (by decide : (1:ℕ) < 2) w
    rw [jeq, pow_succ] at h
    exact h
  let t := w-m
  have ht : 0 < t := by unfold t; omega
  have tm : t ≤ m := by unfold t; omega
  have mt : m + t = w := by unfold t; omega
  refine ⟨rep m + 2^(2*t)*rep m, (rep_digits m t ht tm).trans mt, ?_, ?_⟩
  · rw [show 2*(w-1) = 2*t + 2*(m-1) by omega, pow_add]
    exact le_trans (Nat.mul_le_mul_left _ (rep_high m hm)) (Nat.le_add_left _ _)
  · rw [show 2*(w-1) + Nat.clog 2 w = 2*(m-1)+j + 2*t + 1 by omega]
    exact extend (rep_reach j) (2*t)

/-- One more doubling costs one addition. -/
private theorem shift {n r : ℕ} (h : Reach n r) (d : ℕ) :
    Reach (2^d*n) (r+d) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have h' := extend ih 0
    rw [pow_zero, one_mul, ← two_mul] at h'
    rw [pow_succ', mul_assoc, Nat.add_succ]
    exact h'

/-- Every binade of index L ≥ 2(w-1) contains a weight-w integer that
attains the rounded Knuth–Stolarsky lower bound for minimum length. -/
theorem sharp_at (w L : ℕ) (pos : 0 < w) (large : 2*(w-1) ≤ L) :
    ∃ n : ℕ, 0 < n ∧ (Nat.digits 2 n).sum = w ∧ Nat.log 2 n = L ∧
      KS.PhysicalOptimum.length n = L + Nat.clog 2 w := by
  obtain ⟨a, hw, high, reach⟩ := witness w pos
  let d := L - 2*(w-1)
  let n := 2^d * a
  have high' : 2^L ≤ n := by
    have h := Nat.mul_le_mul_left (2^d) high
    rw [← pow_add, show d + 2*(w-1) = L by unfold d; omega] at h
    exact h
  have hn : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos L) high'
  have bits : population n = w := (population_scale d a).trans hw
  have low := Nat.le_log_of_pow_le (by decide : (1:ℕ) < 2) high'
  obtain ⟨c,hc⟩ := shift reach d
  have up : KS.PhysicalOptimum.length n ≤ 2*(w-1) + Nat.clog 2 w + d :=
    KS.PhysicalOptimum.le_site hn hc
  have lower := KS.optimal_population n hn
  rw [bits, ← Nat.clog_le_iff_le_pow (by decide : (1:ℕ) < 2)] at lower
  have base := KS.PhysicalOptimum.log_le_length hn
  unfold KS.PhysicalOptimum.smallSteps at lower
  rw [Nat.log2_eq_log_two] at base lower
  refine ⟨n, hn, (KS.Endpoint.digit_sum_eq_population n).trans bits, ?_, ?_⟩ <;>
    unfold d at up <;> omega

end Sharp

#print axioms Sharp.sharp_at
