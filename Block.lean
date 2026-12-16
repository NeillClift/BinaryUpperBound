module

public import Base

/-! Arithmetic for the valuation-path blocks in the binary bound.
Here d counts intervening additions, so the first edge crosses d+1 indices.
All block estimates are over natural numbers until the final charge. -/
@[expose] public section

namespace BUB.Block

private theorem mildAux (x z a : ℕ) (hz : z ≤ x) (d : ℕ)
    (h₀ : x^2 ≤ 3^d) (h₁ : (x+z)^2 ≤ 3^(d+1)) :
    (x+a*z)^2 ≤ 3^(d+a) := by
  cases a with
  | zero => simpa
  | succ a =>
    induction a with
    | zero => simpa
    | succ a ih =>
      have le : 2 * (x + (a+1+1)*z) ≤ 3 * (x+(a+1)*z) := by
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      have H := Nat.pow_le_pow_left le 2
      rw [mul_pow, mul_pow] at H
      rw [← Nat.add_assoc d, pow_succ 3]
      omega

/-- A unit-gap block only occurs at a valuation rise. -/
theorem unit {a x v y : ℕ} (hv : v ≤ x+x) (hy : y ≤ v+a*x) :
    y^5 ≤ 2*16^(1+a)*x^5 ∧ y^2 ≤ 4*3^a*x^2 := by
  have h : y ≤ (2+a)*x := by rw [Nat.add_mul]; omega
  have H : (2+a)^5 ≤ 2*16^(1+a) ∧ (2+a)^2 ≤ 4*3^a := by
    clear h hy
    induction a with
    | zero => decide
    | succ a ih =>
      have le : 2*(2+a.succ) ≤ 3*(2+a) := by omega
      simp only [Nat.succ_eq_add_one] at le ih ⊢
      have ha := Nat.pow_le_pow_left le 5
      have hb := Nat.pow_le_pow_left le 2
      rw [mul_pow, mul_pow] at ha hb
      rw [← Nat.add_assoc 1, pow_succ 16, pow_succ 3]
      omega
  constructor
  · exact (Nat.pow_le_pow_left h 5).trans (by rw [mul_pow]; exact Nat.mul_le_mul_right _ H.1)
  · exact (Nat.pow_le_pow_left h 2).trans (by rw [mul_pow]; exact Nat.mul_le_mul_right _ H.2)

private theorem linear (a x v y c z m d : ℕ)
    (hv : v ≤ c*x) (hm : m ≤ z*x) (hy : y ≤ v+a*m)
    (h : (c+a*z)^2 ≤ 3^(d+a)) : y^2 ≤ 3^(d+a) * x^2 := by
  have H : y ≤ (c+a*z)*x := by
    rw [Nat.add_mul, Nat.mul_assoc]
    exact hy.trans (Nat.add_le_add hv (Nat.mul_le_mul_left _ hm))
  exact (Nat.pow_le_pow_left H 2).trans (by rw [mul_pow]; exact Nat.mul_le_mul_right _ h)

/-- Squared form of the growth bound for small ratios and short gaps. -/
theorem mild {d a x v y : ℕ} (hd : 1 ≤ d) (hv : v ≤ x+2^d*x)
    (h₁ : y ≤ v+a*(2^d*x)) (h₂ : y ≤ v+a*v) (hcap : 3 ≤ d → v ≤ 7*x) :
    y^2 ≤ 3^(d+1+a)*x^2 := by
  by_cases e : d = 1
  · subst d
    exact linear a x v y 3 2 _ 2 (by omega) le_rfl h₁
      (mildAux 3 2 a (by decide) 2 (by decide) (by decide))
  by_cases e' : d = 2
  · subst d
    exact linear a x v y 5 4 _ 3 (by omega) le_rfl h₁
      (mildAux 5 4 a (by decide) 3 (by decide) (by decide))
  have cap := hcap (by omega)
  have H := linear a x v y 7 7 _ 4 cap cap h₂
    (mildAux 7 7 a (by decide) 4 (by decide) (by decide))
  exact H.trans (Nat.mul_le_mul_right (x^2) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem fifth {x y d : ℕ} (h : y^2 ≤ 3^d*x^2) :
    y^5 ≤ 16^d*x^5 := by
  have le : (3^5)^d ≤ (16^2)^d := Nat.pow_le_pow_left (by decide) _
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    (y ^ 5) ^ 2 = (y ^ 2) ^ 5 := by ring
    _ ≤ (3 ^ d * x ^ 2) ^ 5 := Nat.pow_le_pow_left h 5
    _ = (3 ^ 5) ^ d * (x ^ 5) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul 3]; ring
    _ ≤ (16 ^ 2) ^ d * (x ^ 5) ^ 2 := Nat.mul_le_mul_right _ le
    _ = (16 ^ d * x ^ 5) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul 16]; ring

private theorem scalar (a : ℕ) (ha : a ≠ 1) : (1+a)^5 ≤ 16^a := by
  cases a with
  | zero => decide
  | succ a =>
    cases a with
    | zero => contradiction
    | succ a =>
      clear ha
      induction a with
      | zero => decide
      | succ a ih =>
        have le : 3*(1+a.succ.succ.succ) ≤ 4*(1+a.succ.succ) := by omega
        have H := Nat.pow_le_pow_left le 5
        rw [mul_pow, mul_pow] at H
        rw [pow_succ 16]
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^5 by decide)
        exact H.trans ((Nat.mul_le_mul_left _ ih).trans (calc
          4^5 * 16^(a+1+1) ≤ (3^5 * 16)*16^(a+1+1) :=
            Nat.mul_le_mul_right _ (by decide)
          _ = 3^5 * (16^(a+1+1)*16) := by ring))

/-- The boundary estimate for a block with just one trailing unit edge. -/
private theorem polynomial {v D : ℕ} (h : D ≤ v) (h' : v ≤ D+D) :
    (v+D)^5 ≤ 32*D^2*v^3 := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show e ≤ D by omega)
  rw [he, ht]
  exact (Nat.le_add_right _ (13*e^5+86*e^4*t+136*e^3*t^2+80*e^2*t^3+16*e*t^4)).trans_eq
    (by ring)

private theorem long {D x w v y a : ℕ} (hv : v=x+w) (hd : 8*x ≤ D) (hw : w ≤ D)
    (h₁ : y ≤ v+a*D) (h₂ : y ≤ v+a*v) :
    y^5*w^2 ≤ 2*16^a*D^4*v^3 := by
  have hD : v ≤ D + D := by omega
  by_cases ha : a = 1
  · subst a
    rw [Nat.one_mul] at h₁ h₂
    rcases le_total D v with h|h
    · calc
        _ ≤ 32*D^2*v^3*D^2 :=
          Nat.mul_le_mul ((Nat.pow_le_pow_left h₁ 5).trans (polynomial h hD))
            (Nat.pow_le_pow_left hw 2)
        _ = _ := by ring
    · calc
        _ ≤ (v+v)^5*D^2 := Nat.mul_le_mul (Nat.pow_le_pow_left h₂ 5)
            (Nat.pow_le_pow_left hw 2)
        _ = 32*v^3*D^2*v^2 := by ring
        _ ≤ 32*v^3*D^2*D^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
        _ = _ := by ring
  have hv2 : v^2 ≤ 2*D^2 := by
    have H := Nat.pow_le_pow_left (show 8*v ≤ 9*D by omega) 2
    rw [mul_pow,mul_pow] at H
    omega
  rw [show v+a*v = (1+a)*v by ring] at h₂
  calc
    _ ≤ ((1+a)*v)^5*D^2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h₂ 5) (Nat.pow_le_pow_left hw 2)
    _ = (1+a)^5*v^2*(D^2*v^3) := by ring
    _ ≤ 16^a*(2*D^2)*(D^2*v^3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (scalar a ha) hv2)
    _ = _ := by ring

private theorem charge_scaled {x w v : ℚ} (hs : v=x+w) (hw : 0<w) (hx : 0<x) :
    v^3 ≤ charge (v/w)*(8*x*w^2) := by
  have e : (v/w)*w = v := div_mul_cancel₀ v hw.ne'
  have e' : 0 < 8*(v/w - 1) := by
    have H : 1 < v/w := (lt_div_iff₀ hw).mpr (by linarith)
    linarith
  have lim : (v/w)^3 ≤ charge (v/w)*(8*(v/w-1)) := by
    apply (div_le_iff₀ e').mp
    exact le_max_right ..
  calc
    _ = (v/w)^3*w^3 := by rw [← mul_pow,e]
    _ ≤ charge (v/w)*(8*(v/w-1))*w^3 :=
      mul_le_mul_of_nonneg_right lim (pow_nonneg hw.le _)
    _ = charge (v/w)*(8*((v/w)*w-w)*w^2) := by ring
    _ = _ := by rw [e, hs, add_sub_cancel_right]

/-- The fifth-power gain bound across any first edge of gap at least two. -/
theorem general {d a x l w v y : ℕ} (hd : 1 ≤ d)
    (hxl : x=l ∨ x=w) (hlw : l ≤ w) (hl : 0<l) (hw : 0<w) (hv : v=l+w)
    (hV : v ≤ x+2^d*x) (h₁ : y ≤ v+a*(2^d*x)) (h₂ : y ≤ v+a*v) :
    (y:ℚ)^5 ≤ 16^(d+1+a)*(x:ℚ)^5*charge ((v:ℚ)/w) := by
  by_cases cap : 3 ≤ d → v ≤ 7*x
  · have H : (y:ℚ)^5 ≤ 16^(d+1+a)*(x:ℚ)^5 := by
      exact_mod_cast fifth (mild hd hV h₁ h₂ cap)
    exact H.trans (le_mul_of_one_le_right
      (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (Nat.cast_nonneg _) _))
      (charge_one _))
  have hdl : 3 ≤ d := by by_contra h; exact cap (fun h' => False.elim (h h'))
  have H : v>7*x := lt_of_not_ge (fun h => cap (fun _ => h))
  rcases hxl with e|e
  · subst l
    have p8 : 8 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0<2) hdl
    have h : y^5*(8*x*w^2) ≤ 16^(d+1+a)*x^5*v^3 := by
      calc
        _ = 8*x*(y^5*w^2) := by ring
        _ ≤ 8*x*(2*16^a*(2^d*x)^4*v^3) :=
          Nat.mul_le_mul_left _ (long hv (Nat.mul_le_mul_right _ p8) (by omega) h₁ h₂)
        _ = _ := by
          rw [mul_pow,← pow_mul, Nat.mul_comm d 4, pow_mul, pow_add 16, pow_succ 16 d]
          ring
    have HH : (y:ℚ)^5*(8*x*w^2 : ℚ) ≤ 16^(d+1+a)*(x:ℚ)^5*(v:ℚ)^3 := by
      exact_mod_cast h
    have qx : (0:ℚ)<x := by exact_mod_cast hl
    have qw : (0:ℚ)<w := by exact_mod_cast hw
    apply le_of_mul_le_mul_right _ (show (0:ℚ)<8*x*w^2 from
      mul_pos (mul_pos (by norm_num) qx) (pow_pos qw 2))
    rw [mul_assoc (16^(d+1+a)*(x:ℚ)^5)]
    exact HH.trans (mul_le_mul_of_nonneg_left
      (charge_scaled (by exact_mod_cast hv) qw qx)
      (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg qx.le _)))
  · omega

end BUB.Block
