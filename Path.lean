module

public import Block

/-! The last block of the valuation path can be located with just a divisibility
test. At level b, follow any nonzero residue modulo 2^(b+1) to an earlier
parent. A unit edge reduces the budget b unless the other summand vanishes
modulo 2^(b+1). In that exceptional case it extends the current block. -/

@[expose] public section

namespace BUB

variable {r : ℕ} (p : Prog r)

private theorem mon {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) : p.a i ≤ p.a j := by
  rcases hij.eq_or_lt with h|h
  · rw [h]
  · exact (p.inc i j h hj).le

private theorem double {j d : ℕ} (h : j+d ≤ r) : p.a (j+d) ≤ 2^d * p.a j := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hj : p.hi (j+d+1) ≤ j+d := Nat.le_of_lt_succ (p.prev _ (by omega) h)
    have hl := p.ord (j+d+1) (by omega) h
    have p₁ := mon p (hl.trans hj) (by omega)
    have p₂ := mon p hj (by omega)
    have H := ih (by omega)
    rw [p.step _ (by omega) h, pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    exact (Nat.add_le_add p₁ p₂).trans (by rw [← Nat.two_mul]; exact Nat.mul_le_mul_left _ H)

private structure Jump (i j b : ℕ) : Prop where
  earlier : j < i
  parent : j=p.lo i ∨ j=p.hi i
  live : ¬ 2^(b+1) ∣ p.a j
  rise : j+1=i → ¬ 2^b ∣ p.a j

private theorem jump_or_extend {i b : ℕ} (h0 : 0 < i) (hi : i ≤ r)
    (hne : ¬ 2^(b+1) ∣ p.a i) :
    (∃ j, Jump p i j b) ∨ (∃ m, m < i-1 ∧ 2^(b+1) ∣ p.a m ∧
      ¬ 2^(b+1) ∣ p.a (i-1) ∧ p.a i = p.a (i-1)+p.a m) := by
  have hp := p.prev _ h0 hi
  have ho := p.ord _ h0 hi
  have hs := p.step _ h0 hi
  rw [hs] at hne
  by_cases hl : 2^(b+1) ∣ p.a (p.lo i)
  · have hn : ¬ 2^(b+1) ∣ p.a (p.hi i) := fun h => hne (Nat.dvd_add hl h)
    by_cases hh : p.hi i + 1 = i ∧ 2^b ∣ p.a (p.hi i)
    · have e : p.hi i=i-1 := by omega
      have strict : p.lo i < p.hi i := lt_of_le_of_ne ho (by intro h; rw [h] at hl; contradiction)
      right
      refine ⟨p.lo i,by omega,hl,?_,?_⟩
      · rwa [← e]
      · rw [← e, Nat.add_comm (p.a (p.hi i)), ← hs]
    · exact .inl ⟨p.hi i,hp,Or.inr rfl,hn,fun he hd => hh ⟨he,hd⟩⟩
  · left
    refine ⟨p.lo i,by omega,Or.inl rfl,hl,?_⟩
    intro he hd
    have eq : p.hi i=p.lo i := by omega
    apply hne
    rw [eq,← Nat.mul_two,pow_succ]
    exact Nat.mul_dvd_mul hd (dvd_refl 2)

private theorem last_block {k b : ℕ} (hk : k ≤ r) (h₀ : 0 < k)
    (hne : ¬ 2^(b+1) ∣ p.a k) :
    ∃ i j, Jump p i j b ∧ i ≤ k ∧ p.a k ≤ p.a i+(k-i)*p.a (i-1) ∧
      ∀ t, i ≤ t → t ≤ k → ¬ 2^(b+1) ∣ p.a t := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases jump_or_extend p h₀ hk hne with ⟨j,hj⟩|⟨m,hm,hd,hn,he⟩
    · exact ⟨k,j,hj,le_rfl,by simp,fun t hlo hhi => by rwa [hlo.antisymm hhi] at hne⟩
    obtain ⟨i,j,hj,hi,hB,hs⟩ := ih (k-1) (by omega) (by omega) (by omega) hn
    have hmi : m<i := lt_of_not_ge (fun h => hs m h hm.le hd)
    refine ⟨i,j,hj,by omega,?_,?_⟩
    · have hsmall := mon p (show m ≤ i-1 by omega) (by omega)
      rw [he,show k-i=(k-1-i)+1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    · intro t lo hi'
      rcases hi'.eq_or_lt with e|lt
      · rwa [e]
      · exact hs t lo (by omega)

private def accum (k : ℕ) : ℚ := ((p.ratios k).map charge).prod

private theorem accum_succ (k : ℕ) :
    accum p (k+1) = accum p k * charge (p.ratio (k+1)) := by
  simp [accum,Prog.ratios,List.range_succ]

private theorem accum_pos (k : ℕ) : 0 ≤ accum p k := by
  induction k with
  | zero => simp [accum,Prog.ratios]
  | succ k ih =>
    rw [accum_succ]
    exact mul_nonneg ih (le_trans zero_le_one (charge_one _))

private theorem accum_mono {k i : ℕ} (h : i ≤ k) : accum p i ≤ accum p k := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [accum_succ]
    exact ih.trans (le_mul_of_one_le_right (accum_pos p k) (charge_one _))

private theorem accum_step {j i k : ℕ} (hji : j < i) (hik : i ≤ k) :
    accum p j * charge (p.ratio i) ≤ accum p k := by
  have h : accum p (i-1) * charge (p.ratio i) = accum p i := by
    cases i with
    | zero => omega
    | succ i => exact (accum_succ p i).symm
  exact (mul_le_mul_of_nonneg_right (accum_mono p (show j≤i-1 by omega))
    (le_trans zero_le_one (charge_one _))).trans (h.le.trans (accum_mono p hik))

private structure Bounds (k b : ℕ) : Prop where
  fifth : (p.a k : ℚ)^5 ≤ 2^b*16^k*accum p k
  mild : (∀ i, 0 < i → i ≤ r → (p.a i : ℚ) ≤ 7 * p.a (p.lo i)) →
    (p.a k)^2*3^b ≤ 4^b*3^k

private theorem combine_unit {i j k b a : ℕ}
    (H : Bounds p j b) (he : j+1=i) (hik : i ≤ k)
    (ha : j+(1+a)=k) (hv : p.a i ≤ p.a j+p.a j)
    (hy : p.a k ≤ p.a i+a*p.a j) : Bounds p k (b+1) := by
  obtain ⟨g,g'⟩ := Block.unit hv hy
  have hg : (p.a k : ℚ)^5 ≤ 2*16^(1+a)*(p.a j : ℚ)^5 := by exact_mod_cast g
  constructor
  · calc
      _ ≤ 2*16^(1+a)*(2^b*16^j*accum p j) :=
        hg.trans (mul_le_mul_of_nonneg_left H.fifth
          (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)))
      _ = 2^(b+1)*16^k*accum p j := by rw [←ha,pow_add 16 j,pow_succ 2 b]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (accum_mono p (show j ≤ k by omega))
        (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
  · intro small
    calc
      _ ≤ (4*3^a*p.a j^2)*3^(b+1) := Nat.mul_le_mul_right _ g'
      _ = 4*3^(1+a)*(p.a j^2*3^b) := by ring
      _ ≤ 4*3^(1+a)*(4^b*3^j) := Nat.mul_le_mul_left _ (H.mild small)
      _ = _ := by rw [←ha,pow_add 3 j,pow_succ 4 b]; ring

private theorem combine_jump {i j d k b a : ℕ}
    (H : Bounds p j b) (he : j+(d+1)=i) (hd : 1 ≤ d)
    (hik : i ≤ k) (hk : k ≤ r) (ha : j+(d+1+a)=k)
    (hp : j=p.lo i ∨ j=p.hi i)
    (hv : p.a i ≤ p.a j+2^d*p.a j)
    (h₁ : p.a k ≤ p.a i+a*(2^d*p.a j)) (h₂ : p.a k ≤ p.a i+a*p.a i) :
    Bounds p k b := by
  have hi : i ≤ r := hik.trans hk
  have h0 : 0 < i := by omega
  have hl := p.ord i h0 hi
  have hhi := p.prev i h0 hi
  have pm := mon p hl (by omega)
  constructor
  · have Hc : p.a j = p.a (p.lo i) ∨ p.a j = p.a (p.hi i) :=
      hp.imp (congrArg p.a) (congrArg p.a)
    have h := Block.general hd Hc pm (p.pos _ (by omega)) (p.pos _ (by omega))
      (p.step i h0 hi) hv h₁ h₂
    calc
      _ ≤ 16^(d+1+a)*(p.a j : ℚ)^5*charge (p.ratio i) := h
      _ ≤ 16^(d+1+a)*(2^b*16^j*accum p j)*charge (p.ratio i) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left H.fifth (pow_nonneg (by norm_num) _))
          (le_trans zero_le_one (charge_one _))
      _ = 2^b*16^k*(accum p j*charge (p.ratio i)) := by
        rw [←ha,pow_add 16 j]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (accum_step p (show j<i by omega) hik)
        (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
  · intro small
    have Hc : p.a i ≤ 7*p.a (p.lo i) := by exact_mod_cast small i h0 hi
    have cap : p.a i ≤ 7*p.a j := by rcases hp with e|e <;> rw [e] <;> omega
    calc
      _ ≤ 3^(d+1+a)*p.a j^2*3^b :=
        Nat.mul_le_mul_right _ (Block.mild hd hv h₁ h₂ (fun _ => cap))
      _ = 3^(d+1+a)*(p.a j^2*3^b) := by ring
      _ ≤ 3^(d+1+a)*(4^b*3^j) := Nat.mul_le_mul_left _ (H.mild small)
      _ = _ := by rw [←ha,pow_add 3 j]; ring

private theorem bounds {k b : ℕ} (hk : k ≤ r) (hq : ¬ 2^(b+1) ∣ p.a k) :
    Bounds p k b := by
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    rcases k.eq_zero_or_pos with e|lo
    · subst k
      constructor
      · simpa [p.start,accum,Prog.ratios] using
          (one_le_pow₀ (show (1:ℚ) ≤ 2 by norm_num) (n:=b))
      · intro _
        simpa [p.start] using (Nat.pow_le_pow_left (show 3 ≤ 4 by decide) b)
    obtain ⟨i,j,J,hik,hB,_⟩ := last_block p hk lo hq
    have hj := J.earlier
    let a := k-i
    let d := i-1-j
    have he : i-1=j+d := by unfold d; omega
    have hv : p.a (i-1) ≤ 2^d*p.a j := by
      rw [he]
      exact double p (by omega)
    have hV : p.a i ≤ p.a j+p.a (i-1) := by
      have h0 : 0 < i := by omega
      have hi := hik.trans hk
      have l := p.ord _ h0 hi
      have h := p.prev _ h0 hi
      have h' := mon p (show p.hi i ≤ i-1 by omega) (by omega)
      have h'' := mon p (show p.lo i ≤ i-1 by omega) (by omega)
      rw [p.step i h0 hi]
      rcases J.parent with e|e <;> rw [e] <;> omega
    by_cases h1 : j+1=i
    · have hr := J.rise h1
      cases b with
      | zero => simp at hr
      | succ b =>
        have HH := ih j (by omega) (by omega) hr
        rw [show i-1=j by omega] at hB hV
        exact combine_unit p HH h1 hik (show j+(1+a)=k by unfold a; omega) hV hB
    have HH := ih j (by omega) (by omega) J.live
    have hi' := mon p (show i-1 ≤ i by omega) (by omega)
    apply combine_jump p HH (show j+(d+1)=i by omega) (by omega) hik hk
      (show j+(d+1+a)=k by unfold a; omega) J.parent (by omega)
    · exact hB.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _)
    · exact hB.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi') _)

/-- General valuation path bound. The argument needs only an upper bound
on the order of two in the endpoint. -/
theorem path_bound (b : ℕ) (hq : ¬ 2^(b+1) ∣ p.a r) :
    (p.a r : ℚ)^5 ≤ 2^b*16^r*((p.ratios r).map charge).prod :=
  (bounds p le_rfl hq).fifth

/-- Sharper square bound when all smaller operands supply at least one
seventh of the corresponding sums. -/
theorem path_small (b : ℕ) (hq : ¬ 2^(b+1) ∣ p.a r)
    (h : ∀ i, 0 < i → i ≤ r → (p.a i : ℚ) ≤ 7 * p.a (p.lo i)) :
    (p.a r : ℚ)^2*3^b ≤ 4^b * 3^r := by
  exact_mod_cast (bounds p le_rfl hq).mild h

end BUB
