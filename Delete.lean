module

public import Base
public import Endpoint

/-!
Simultaneous deletion works even when a selected gate uses a previous one.
The retained fraction is always computed in the original chain.
-/
@[expose] public section

namespace BUB
open KS.Endpoint

variable {r : ℕ}

theorem normalizeProg {n : ℕ} {c : ℕ → ℕ} (hc : SiteChain n r c) :
    ∃ d ≤ r, ∃ p : Prog d, p.a d = n := by
  obtain ⟨d,hd,⟨s⟩⟩ := normalize hc
  let a (i : ℕ) := s.val ⟨min i d, by omega⟩
  have val (i : ℕ) (hi : i ≤ d) : a i = s.val ⟨i, by omega⟩ := by
    simp [a,min_eq_left hi]
  have ex (i : ℕ) : ∃ j k : ℕ, 0 < i → i ≤ d →
      j ≤ k ∧ k < i ∧ a i = a j + a k := by
    by_cases h : 0 < i ∧ i ≤ d
    · obtain ⟨j,hj,k,hk,hadd⟩ :=
        s.parents ⟨i,by omega⟩ (by simp; omega)
      have jlt : j.val < i := hj
      have klt : k.val < i := hk
      have e : a i = a j.val + a k.val := by
        rw [val _ h.2, val _ (by omega : j.val ≤ d), val _ (by omega : k.val ≤ d)]
        exact hadd
      rcases le_total j.val k.val with H | H
      · exact ⟨_,_,fun _ _ => ⟨H,klt,e⟩⟩
      · exact ⟨_,_,fun _ _ => ⟨H,jlt,e.trans (Nat.add_comm _ _)⟩⟩
    · exact ⟨0,0,by intros; omega⟩
  choose lo hi h using ex
  have inc : ∀ i j, i < j → j ≤ d → a i < a j := by
    intro i j ij jd
    rw [val _ (by omega : i ≤ d), val _ jd]
    exact s.increasing ij
  refine ⟨d,hd,⟨a,lo,hi,?_,inc,fun i h1 h2 => (h i h1 h2).1,
           fun i h1 h2 => (h i h1 h2).2.1, fun i h1 h2 => (h i h1 h2).2.2⟩,?_⟩
  · simpa [a] using s.start
  · change a d = n
    rw [val _ le_rfl]
    exact s.finish

theorem Prog.range_ratio (p : Prog r) {i : ℕ} (h : 0 < i) (hi : i ≤ r) :
    1 < p.ratio i ∧ p.ratio i ≤ 2 := by
  have h1 := p.prev i h hi
  have h2 := p.ord i h hi
  have pos : 0 < (p.a (p.hi i) : ℚ) := by exact_mod_cast p.pos _ (by omega)
  have inc : p.a (p.lo i) ≤ p.a (p.hi i) := by
    rcases h2.eq_or_lt with e|lt
    · rw [e]
    · exact (p.inc _ _ lt (by omega)).le
  unfold Prog.ratio
  rw [lt_div_iff₀ pos, div_le_iff₀ pos,one_mul]
  constructor
  · exact_mod_cast p.inc _ _ h1 hi
  · have := p.step i h hi
    exact_mod_cast (show p.a i ≤ 2 * p.a (p.hi i) by omega)

theorem Prog.ratios_range (p : Prog r) {z : ℚ} (h : z ∈ p.ratios r) :
    1 < z ∧ z ≤ 2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact p.range_ratio (by omega) (List.mem_range.mp hi)

theorem Prog.mem_ratio (p : Prog r) {i : ℕ} (h : 0 < i) (hi : i ≤ r) :
    p.ratio i ∈ p.ratios r := by
  exact List.mem_map.mpr ⟨i-1, List.mem_range.mpr (by omega), by simp [Nat.sub_add_cancel h]⟩

private theorem splitSub {x : ℚ} {l u : List ℚ} (h : l.Subperm (u ++ [x])) :
    l.Subperm u ∨ ∃ z : List ℚ, l.Perm (x :: z) ∧ z.Subperm u := by
  have ha : l.Subperm (x :: u) := h.trans (by
    rw [List.subperm_iff_count]
    intro a
    simp [List.count_append, List.count_cons])
  by_cases hx : x ∈ l
  · have hp := List.perm_cons_erase hx
    exact .inr ⟨_, hp, (List.subperm_cons x).mp (hp.symm.subperm.trans ha)⟩
  left
  apply List.subperm_iff_count.mpr
  intro a
  by_cases e : x = a
  · subst a
    simp [List.count_eq_zero_of_not_mem hx]
  simpa [List.count_cons,e,Ne.symm e] using List.subperm_iff_count.mp ha a

private def Sim (p : Prog r) (i : ℕ) (zs : List ℚ) : Prop :=
  ∃ d : ℕ, ∃ c : ℕ → ℕ, d + zs.length = i ∧ SiteChain (c d) d c ∧
      ∀ j ≤ i, ∃ t ≤ d, c t ≤ p.a j ∧ (p.a j : ℚ) ≤ c t * zs.prod

private theorem simulate (p : Prog r) (i : ℕ) (hi : i ≤ r) (zs : List ℚ)
    (hz : zs.Subperm (p.ratios i)) : Sim p i zs := by
  induction i generalizing zs with
  | zero =>
    have h := hz.length_le
    simp [Prog.ratios] at h
    subst zs
    refine ⟨0,fun _ => 1,rfl,⟨rfl,rfl,by intros;omega⟩,?_⟩
    intro j hj
    exact ⟨0,le_rfl,by simp [show j=0 by omega,p.start]⟩
  | succ i ih =>
    have H := p.prev (i+1) (by omega) hi
    have J := p.ord (i+1) (by omega) hi
    have E := p.step (i+1) (by omega) hi
    have hh : p.hi (i+1) ≤ i := by omega
    have hl : p.lo (i+1) ≤ i := by omega
    rw [show p.ratios (i+1) = p.ratios i ++ [p.ratio (i+1)] by
      simp [Prog.ratios, List.range_succ]] at hz
    rcases splitSub hz with hold|⟨us,hu,hu'⟩
    · obtain ⟨d,c,len,hc,sim⟩ := ih (by omega) zs hold
      obtain ⟨l,h1,l1,l2⟩ := sim _ hl
      obtain ⟨k,h2,k1,k2⟩ := sim _ hh
      let f (a : ℕ) := if a ≤ d then c a else c l + c k
      have eq (a : ℕ) (ha : a ≤ d) : f a = c a := ite_eq_left ha
      have last : f (d+1) = c l + c k := ite_eq_right (by omega)
      refine ⟨d+1,f,by omega,⟨(eq 0 (by omega)).trans hc.1,rfl,?_⟩,?_⟩
      · intro a ha hb
        by_cases he : a ≤ d
        · obtain ⟨v,hv,w,hw,hwv⟩ := hc.2.2 a ha he
          exact ⟨_,hv,_,hw, by rw [eq _ he,eq _ (by omega : v ≤ d),eq _ (by omega : w ≤ d),hwv]⟩
        have : a = d+1 := by omega
        subst a
        exact ⟨l,by omega,k,by omega,by rw [last,eq _ h1,eq _ h2]⟩
      · intro j hj
        by_cases e : j ≤ i
        · obtain ⟨t,ht,u,v⟩ := sim j e
          exact ⟨t,by omega,by rw [eq _ ht]; exact ⟨u,v⟩⟩
        have : j=i+1 := by omega
        subst j
        refine ⟨_,le_rfl,?_⟩
        rw [last,E,Nat.cast_add,Nat.cast_add,add_mul]
        exact ⟨Nat.add_le_add l1 k1,add_le_add l2 k2⟩
    · obtain ⟨d,c,len,hc,sim⟩ := ih (by omega) us hu'
      have size := hu.length_eq
      simp at size
      refine ⟨d,c,by omega,hc,?_⟩
      intro j hj
      rw [hu.prod_eq, List.prod_cons]
      have hrat := (p.range_ratio (show 0<i+1 by omega) hi).1
      by_cases e : j ≤ i
      · obtain ⟨t,ht,u,v⟩ := sim j e
        refine ⟨t,ht,u,?_⟩
        rw [mul_left_comm]
        exact v.trans (le_mul_of_one_le_left (by exact le_trans (by exact Nat.cast_nonneg _) v) hrat.le)
      have : j=i+1 := by omega
      subst j
      obtain ⟨t,ht,u,v⟩ := sim _ hh
      refine ⟨t,ht,by omega,?_⟩
      rw [mul_left_comm]
      have pos : 0 < (p.a (p.hi (i+1)) : ℚ) := by exact_mod_cast p.pos _ (by omega)
      have mul : p.ratio (i+1) * p.a (p.hi (i+1)) = (p.a (i+1) : ℚ) :=
        div_mul_cancel₀ _ pos.ne'
      exact mul.ge.trans (mul_le_mul_of_nonneg_left v (by linarith))

theorem bypass (p : Prog r) {zs : List ℚ} (hz : zs.Subperm (p.ratios r)) :
    ∃ m d : ℕ, ∃ c, SiteChain m d c ∧ d + zs.length ≤ r ∧
      m ≤ p.a r ∧ (p.a r : ℚ) ≤ m * zs.prod := by
  obtain ⟨k,c,he,hc,sim⟩ := simulate p r le_rfl zs hz
  obtain ⟨t,ht,h1,h2⟩ := sim r le_rfl
  exact ⟨c t,t,c,⟨hc.1,rfl,fun i a b => hc.2.2 i a (by omega)⟩,by omega,h1,h2⟩
end BUB
