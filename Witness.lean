module

public import Pattern

/-!
The binary witnesses and all their left shifts. At each binary digit we
can choose to stop, and the prefix already obtained is shortest even among
unrestricted chains. The infinite construction ends each run of doublings
with a single addition of the initial 1.
-/

@[expose] public section

namespace BUB

open KS.Endpoint (SiteChain)
open KS.Propagation (population population_step population_scale)

private theorem pop_x (w : ℕ) : population (x w) = w := by
  induction w with
  | zero => simp [x]
  | succ w ih =>
    rw [population_step (x (w+1)), x_odd]
    by_cases hw : w = 0
    · subst w
      rw [show x (0+1) / 2 = 0 by decide, KS.Propagation.population_zero]
    · let d := L (w+1) - L w - 1
      have hl := L_lt (w := w) (by omega)
      have h : x (w+1) / 2 = 2 ^ d * x w := by
        rw [x, show L (w+1)-L w = d+1 by unfold d; omega, pow_succ', mul_assoc]
        omega
      rw [h, population_scale, ih]

theorem weight_shift_x (w b : ℕ) : (Nat.digits 2 (2^b*x w)).sum = w := by
  rw [KS.Endpoint.digit_sum_eq_population, population_scale, pop_x]

theorem log_shift_x (w b : ℕ) (hw : 1 ≤ w) : Nat.log 2 (2^b*x w) = L w + b := by
  obtain ⟨lo, hi⟩ := x_bounds hw
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [Nat.add_comm (L w), pow_add]
    exact Nat.mul_le_mul_left _ lo
  · rw [Nat.add_comm (L w), Nat.add_assoc, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos b)

private theorem lower_shift (sharp : ∀ w : ℕ, 2 ≤ w → Interval w)
    (w b : ℕ) (hw : 1 ≤ w) (r : ℕ) (c : ℕ → ℕ) (hc : SiteChain (2^b*x w) r c) :
    L w+b+w-1 ≤ r := by
  by_cases h : w = 1
  · subst w
    have hu := (KS.Endpoint.entry_bounds hc r le_rfl).2
    rw [hc.2.1, show x 1 = 1 by decide, mul_one] at hu
    rw [show L 1 = 0 by decide]
    simpa using (Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2)).mp hu
  · apply sharp w (by omega) b _ r c hc
    · rw [Nat.mul_comm (2^b)]
      have := x_pos hw
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos b)
    · rw [Nat.mul_comm (2^b)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos b)

private def Reach (n r : ℕ) := ∃ c, SiteChain n r c

private theorem append_step {n r m : ℕ} (h : Reach n r)
    (hm : m = n + n ∨ m = n + 1) : Reach m (r+1) := by
  obtain ⟨c,hc⟩ := h
  let d : ℕ → ℕ := fun i => if i ≤ r then c i else m
  have early {i} (hi : i ≤ r) : d i = c i := ite_eq_left hi
  have late : d (r+1) = m := by simp [d]
  refine ⟨d, (early (Nat.zero_le r)).trans hc.1, late, ?_⟩
  intro i hi hr
  by_cases ht : i ≤ r
  · obtain ⟨j,hj,k,hk,hjk⟩ := hc.2.2 i hi ht
    exact ⟨j,hj,k,hk,by rw [early ht, early (hj.le.trans ht), early (hk.le.trans ht), hjk]⟩
  · have he : i = r+1 := by omega
    subst i
    rcases hm with hm | hm
    · exact ⟨r,by omega,r,by omega,by rw [late, early le_rfl, hc.2.1, hm]⟩
    · exact ⟨r,by omega,0,by omega,by rw [late, early le_rfl, early (Nat.zero_le _), hc.2.1, hc.1, hm]⟩

private theorem append_run {n r : ℕ} (h : Reach n r) (b : ℕ) : Reach (2^b*n) (r+b) := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    rw [Nat.add_succ, pow_succ', mul_assoc, two_mul]
    exact append_step ih (.inl rfl)

private theorem chain_x {w : ℕ} (hw : 1 ≤ w) : Reach (x w) (L w+w-1) := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases hw : w = 0
    · subst w
      change Reach 1 0
      exact ⟨fun _ => 1, rfl, rfl, by intros; omega⟩
    · have h := ih (by omega)
      have hl := L_lt (w := w) (by omega)
      rw [show L (w+1)+(w+1)-1 = L w+w-1+(L (w+1)-L w)+1 by omega, x]
      exact append_step (append_run h _) (.inr rfl)

/-- Every binary weight has a witness, in every binade from L w onwards. -/
theorem sharp_binary (sharp : ∀ w : ℕ, 2 ≤ w → Interval w) (w b : ℕ) (hw : 1 ≤ w) :
    (Nat.digits 2 (2^b*x w)).sum = w ∧ Nat.log 2 (2^b*x w) = L w + b ∧
    (∃ c, SiteChain (2^b*x w) (L w+b+w-1) c) ∧
    (∀ r c, SiteChain (2^b*x w) r c → L w+b+w-1 ≤ r) := by
  refine ⟨weight_shift_x w b, log_shift_x w b hw, ?_, lower_shift sharp w b hw⟩
  rw [show L w+b+w-1 = L w+w-1+b by omega]
  exact append_run (chain_x hw) b

/-- The number of ones already inserted, and the number of doublings
since the last insertion. The first 1 is present at index zero. -/
def stage : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | i+1 =>
    let s := stage i
    if s.2 = L (s.1+1) - L s.1 then (s.1+1,0) else (s.1,s.2+1)

/-- One infinite binary chain given by the same shifts as the finite family. -/
def stream (i : ℕ) : ℕ := 2^(stage i).2 * x (stage i).1

theorem stage_spec (i : ℕ) :
    1 ≤ (stage i).1 ∧ (stage i).2 ≤ L ((stage i).1+1) - L (stage i).1 ∧
    L (stage i).1 + (stage i).2 + (stage i).1 - 1 = i := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨hw,hd,hi⟩ := ih
    have hl := L_lt hw
    simp only [stage]
    split <;> simp only <;> omega

theorem stream_step (i : ℕ) :
    stream (i+1) = stream i + 1 ∨ stream (i+1) = stream i + stream i := by
  unfold stream
  simp only [stage]
  split
  · next h =>
    left
    simp only [pow_zero, one_mul]
    rw [x, h]
  · right
    simp only [pow_succ', two_mul, add_mul]

theorem stream_mono : StrictMono stream := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hp : 0 < stream i := Nat.mul_pos (Nat.two_pow_pos _) (x_pos (stage_spec i).1)
  rcases stream_step i with h|h <;> omega

theorem stream_prefix (i : ℕ) : SiteChain (stream i) i stream := by
  have h : stream 0 = 1 := by decide
  refine ⟨h,rfl,?_⟩
  intro j hj _
  cases j with
  | zero => omega
  | succ j =>
    rcases stream_step j with h'|h'
    · exact ⟨j,by omega,0,by omega,by rw [h, h']⟩
    · exact ⟨j,by omega,j,by omega,h'⟩

private theorem index_mono {u v : ℕ} (hu : 1 ≤ u) (h : u ≤ v) : L u ≤ L v := by
  induction h with
  | refl => exact le_rfl
  | step h ih => exact ih.trans (L_lt (hu.trans h)).le

/-- Every prefix of this infinite chain has minimum ordinary length.
The binary upper bound is exact at all its terms, and the small step
count eventually exceeds any prescribed bound. -/
theorem sharp_infinite (sharp : ∀ w : ℕ, 2 ≤ w → Interval w) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      (∀ i, SiteChain (a i) i a ∧ i = Nat.log 2 (a i) + (Nat.digits 2 (a i)).sum - 1 ∧
        (∀ r c, SiteChain (a i) r c → i ≤ r)) ∧
      (∀ B : ℕ, ∃ i₀, ∀ i ≥ i₀, Nat.log 2 (a i) + B ≤ i) := by
  refine ⟨stream, stream_mono, ?_, ?_⟩
  · intro i
    obtain ⟨hw, _, hi⟩ := stage_spec i
    refine ⟨stream_prefix i, ?_, ?_⟩
    · unfold stream
      rw [weight_shift_x, log_shift_x _ _ hw]
      exact hi.symm
    · intro r c hc
      exact hi ▸ lower_shift sharp _ _ hw r c hc
  · intro B
    refine ⟨L (B+1) + B, ?_⟩
    intro i hi
    obtain ⟨hw, hd, he⟩ := stage_spec i
    have hl := L_lt hw
    have hb : B+1 ≤ (stage i).1 := by
      by_contra! hn
      have hm := index_mono (u := (stage i).1+1) (v := B+1) (by omega) (by omega)
      omega
    unfold stream
    rw [log_shift_x _ _ hw]
    omega

end BUB
