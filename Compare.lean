module

public import Budget
public import Major

@[expose] public section

namespace BUB

open KS.Endpoint

theorem bud_len (j : ℕ) : (budget j).length = j-1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases h : j = 0
    · subst j; rfl
    simp [budget,h,ih]; omega

theorem bud_range {j : ℕ} {z : ℚ} (hz : z ∈ budget j) : 1 < z ∧ z ≤ 2 := by
  induction j with
  | zero => simp [budget] at hz
  | succ j ih =>
    by_cases h : j = 0
    · simp [budget,h] at hz
    rw [budget,ite_eq_right h,List.mem_cons] at hz
    rcases hz with rfl | hz
    · have hj : 1 ≤ j := by omega
      have hp := mpos hj
      rw [lt_div_iff₀ hp,div_le_iff₀ hp,one_mul]
      constructor
      · rw [next_mant hj]
        exact lt_add_of_pos_right _ (div_pos zero_lt_one (scpos _))
      · linarith [(mant_bounds hj).1,(mant_bounds (show 1 ≤ j+1 by omega)).2]
    exact ih hz

theorem bud_take {k j : ℕ} (hk : k < j) :
    ((budget j).take k).prod * mant (j-k) = mant j := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    obtain _|j := j
    · omega
    rw [budget,ite_eq_right (by omega : j ≠ 0),List.take_succ_cons,List.prod_cons,
      Nat.succ_sub_succ_eq_sub,mul_assoc,ih (by omega)]
    exact div_mul_cancel₀ _ (mpos (show 1 ≤ j by omega)).ne'

theorem bud_all {j : ℕ} (hj : 1 ≤ j) : (budget j).prod = mant j := by
  have h := bud_take (show j-1 < j by omega)
  rw [List.take_of_length_le (bud_len _).le,show j-(j-1)=1 by omega,
      show mant 1 = 1 by norm_num [mant,scale,show x 1 = 1 by rfl,show L 1 = 0 by rfl], mul_one] at h
  exact h

def fill (w r : ℕ) := budget (w-1) ++ List.replicate (r-(w-2)) (2 : ℚ)

theorem fill_take {w r k : ℕ} (hw : 2 ≤ w) (hk : k ≤ r) (h : w-2 ≤ k) :
    ((fill w r).take k).prod = mant (w-1) * 2^(k-(w-2)) := by
  have le : (budget (w-1)).length ≤ k := by rw [bud_len];omega
  rw [fill,List.take_append, List.take_of_length_le le, List.take_replicate,
    List.prod_append, List.prod_replicate, bud_all (by omega),bud_len,
    show min (k-(w-1-1)) (r-(w-2)) = k-(w-2) by omega]

private theorem prod_pos {l : List ℚ} (h : ∀ z ∈ l, 1 < z ∧ z ≤ 2) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.prod_cons]
    exact mul_pos (zero_lt_one.trans (h _ List.mem_cons_self).1)
      (ih fun t ht => h t (by simp [ht]))

theorem comp_prod {w b r k : ℕ} (hw : 2 ≤ w)
    (ih : ∀ j, 2 ≤ j → j < w → Interval j)
    (p : Prog r) (hr : r ≤ L w + b + w - 2)
    (lo : (x w-1)*2^b < p.a r) (hi : p.a r < (x w+1)*2^b)
    {l : List ℚ} (hl : l.Subperm (p.ratios r)) (len : l.length = k)
    (hk : k ≤ r) : ((fill w r).take k).prod ≤ l.prod := by
  obtain ⟨m,d,c,hc,hle,hm,he⟩ := bypass p hl
  have pos := prod_pos (l:=l) fun z h => p.ratios_range (hl.subset h)
  have lower := ((above_iff hw).mp lo).trans_le he
  have hp := powpos (L w+b)
  by_cases big : w-2 ≤ k
  · rw [fill_take hw hk big]
    have ep : (m:ℚ)*2^(k-(w-2)) ≤ 2^(L w+b) := by
      have h := (entry_bounds hc d le_rfl).2
      rw [hc.2.1] at h
      have g : (m:ℚ) ≤ 2^d := by exact_mod_cast h
      exact le_trans (mul_le_mul_of_nonneg_right g (powpos _).le)
        (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega))
    apply le_of_mul_le_mul_left _ (powpos (L w+b))
    calc
      _ = mant (w-1) * 2^(L w+b) * 2^(k-(w-2)) := by ring
      _ ≤ (m*l.prod)*2^(k-(w-2)) := mul_le_mul_of_nonneg_right lower.le (powpos _).le
      _ = m*2^(k-(w-2))*l.prod := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ep pos.le
  by_cases hz : k = 0
  · have el := List.eq_nil_of_length_eq_zero (len.trans hz)
    simp [el,hz]
  have upper := above_excl (i:=w-k) (j:=w) (b:=b) (by omega) (by omega)
    (ih _ (by omega) (by omega)) hc (by omega) (hm.trans_lt hi)
  have mp := mpos (show 1 ≤ w-k-1 by omega)
  apply le_of_mul_le_mul_right _ (mul_pos mp hp)
  calc
    _ = mant (w-1) * 2^(L w+b) := by
      rw [fill,List.take_append_of_le_length (by rw [bud_len]; omega),
          ← mul_assoc, show w-k-1 = w-1-k by omega,bud_take (by omega)]
    _ ≤ _ := lower.le.trans (by rw [mul_comm l.prod]; exact mul_le_mul_of_nonneg_right upper pos.le)

theorem comparison {w b r : ℕ} (hw : 2 ≤ w)
    (ih : ∀ j, 2 ≤ j → j < w → Interval j)
    (p : Prog r) (hr : r ≤ L w + b + w - 2) (rl : w-2 ≤ r)
    (lo : (x w-1)*2^b < p.a r) (hi : p.a r < (x w+1)*2^b) :
    ((p.ratios r).map charge).prod ≤ ((budget (w-1)).map charge).prod := by
  let xs := (p.ratios r).mergeSort (fun a b => decide (a ≤ b))
  have hp : xs.Perm (p.ratios r) := List.mergeSort_perm ..
  have hx : xs.Pairwise (· ≤ ·) := by
    apply List.Pairwise.imp _ (List.pairwise_mergeSort (le:=fun a b : ℚ => decide (a ≤ b)) ?_ ?_ (p.ratios r))
    · simp
    · simp; exact fun a b c => le_trans
    · simp; exact le_total
  have len : xs.length = r := by rw [hp.length_eq]; simp [Prog.ratios]
  have hlen : xs.length = (fill w r).length := by simp [fill,bud_len,len];omega
  have hy : ∀ z ∈ fill w r, 1 < z ∧ z ≤ 2 := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact bud_range h
    · have := (List.mem_replicate.mp h).2
      subst z
      norm_num
  have h := major hlen hx (fun z hz => p.ratios_range (hp.subset hz)) hy (by
    intro k hk
    exact comp_prod hw ih p hr lo hi
      ((List.take_sublist k xs).subperm.trans hp.subperm)
      (by simp [min_eq_left hk]) (by omega))
  rw [(hp.map charge).prod_eq,fill,List.map_append,List.prod_append,
      List.map_replicate,List.prod_replicate,show charge 2 = 1 by norm_num [charge], one_pow,mul_one] at h
  exact h
end BUB
