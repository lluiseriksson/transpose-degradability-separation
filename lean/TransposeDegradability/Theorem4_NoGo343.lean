import TransposeDegradability.Q3

/-!
# Theorem 4 & Theorem 5: The (3, 4, 3) UPB No-Go Theorem & Componentwise Minimality of (3, 5, 3)
-/

namespace TransposeDegradability
open Z3

theorem upb_nogo_minor_identity (s t r11 r12 r13 r22 r23 : Int)
    (h1 : r11 + s * r13 = 0)
    (h2 : r22 + t * r23 = 0)
    (h3 : -s * r11 - t * r12 + r13 = 0)
    (h4 : -s * r12 - t * r22 + r23 = 0) :
    (s * s) * (t * t) * (r11 * r22 - r12 * r12)
    = -(r11 * r22 * (s * s + t * t + 1)) := by
  have e1 : s * t * r12 = -(s * s + 1) * r11 := by
    have h3s : s * (-s * r11 - t * r12 + r13) = 0 := by rw [h3]; simp
    have hexp : s * (-s * r11 - t * r12 + r13) = -(s * s * r11) - s * t * r12 + s * r13 := by
      rw [Int.mul_add, Int.mul_sub]
      have a1 : s * (-s * r11) = -(s * s * r11) := by
        rw [Int.neg_mul, Int.mul_neg, ← Int.mul_assoc]
      have a2 : s * (t * r12) = s * t * r12 := by rw [← Int.mul_assoc]
      omega
    have hsr : s * r13 = -r11 := by omega
    have hmul : -(s * s + 1) * r11 = -(s * s * r11) - r11 := by
      rw [Int.neg_mul, Int.add_mul, Int.one_mul]; omega
    omega
  have e2 : s * t * r12 = -(t * t + 1) * r22 := by
    have h4t : t * (-s * r12 - t * r22 + r23) = 0 := by rw [h4]; simp
    have hexp : t * (-s * r12 - t * r22 + r23) = -(s * t * r12) - t * t * r22 + t * r23 := by
      rw [Int.mul_add, Int.mul_sub]
      have a1 : t * (-s * r12) = -(s * t * r12) := by
        rw [Int.neg_mul, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm t s]
      have a2 : t * (t * r22) = t * t * r22 := by rw [← Int.mul_assoc]
      omega
    have htr : t * r23 = -r22 := by omega
    have hmul : -(t * t + 1) * r22 = -(t * t * r22) - r22 := by
      rw [Int.neg_mul, Int.add_mul, Int.one_mul]; omega
    omega
  have hprod : (s * t * r12) * (s * t * r12) = (-(s * s + 1) * r11) * (-(t * t + 1) * r22) :=
    Eq.trans (congrArg (· * (s * t * r12)) e1) (congrArg ((-(s * s + 1) * r11) * ·) e2)
  have hlhs : (s * t * r12) * (s * t * r12) = (s * s) * (t * t) * (r12 * r12) := by
    have p1 : (s * t * r12) * (s * t * r12) = ((s * t) * (s * t)) * (r12 * r12) := by
      rw [Int.mul_assoc (s * t) r12 (s * t * r12), ← Int.mul_assoc r12 (s * t) r12,
          Int.mul_comm r12 (s * t), Int.mul_assoc (s * t) r12 r12, ← Int.mul_assoc]
    have p2 : (s * t) * (s * t) = (s * s) * (t * t) := by
      rw [Int.mul_assoc s t (s * t), ← Int.mul_assoc t s t, Int.mul_comm t s,
          Int.mul_assoc s t t, ← Int.mul_assoc]
    rw [p1, p2]
  have hrhs : (-(s * s + 1) * r11) * (-(t * t + 1) * r22)
            = ((s * s) * (t * t) + (s * s + t * t + 1)) * (r11 * r22) := by
    have p1 : (-(s * s + 1) * r11) * (-(t * t + 1) * r22)
            = ((s * s + 1) * (t * t + 1)) * (r11 * r22) := by
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [Int.mul_assoc (s * s + 1) r11 ((t * t + 1) * r22), ← Int.mul_assoc r11 (t * t + 1) r22,
          Int.mul_comm r11 (t * t + 1), Int.mul_assoc (t * t + 1) r11 r22, ← Int.mul_assoc]
    have p2 : (s * s + 1) * (t * t + 1) = (s * s) * (t * t) + (s * s + t * t + 1) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    rw [p1, p2]
  rw [hlhs, hrhs] at hprod
  rw [Int.mul_sub, hprod, Int.add_mul]
  have hcomm2 : (s * s + t * t + 1) * (r11 * r22) = r11 * r22 * (s * s + t * t + 1) :=
    Int.mul_comm _ _
  omega

theorem upb_nogo_contradiction (s t r11 r12 r13 r22 r23 : Int)
    (h1 : r11 + s * r13 = 0)
    (h2 : r22 + t * r23 = 0)
    (h3 : -s * r11 - t * r12 + r13 = 0)
    (h4 : -s * r12 - t * r22 + r23 = 0)
    (hr11 : 0 < r11) (hr22 : 0 < r22)
    (hpd : 0 ≤ r11 * r22 - r12 * r12) : False := by
  have hid := upb_nogo_minor_identity s t r11 r12 r13 r22 r23 h1 h2 h3 h4
  have hs2 : 0 ≤ s * s := sq_nonneg s
  have ht2 : 0 ≤ t * t := sq_nonneg t
  have hst : 0 ≤ (s * s) * (t * t) := Int.mul_nonneg hs2 ht2
  have hlhs : 0 ≤ (s * s) * (t * t) * (r11 * r22 - r12 * r12) := Int.mul_nonneg hst hpd
  have hrr : 0 < r11 * r22 := Int.mul_pos hr11 hr22
  have hpos : 0 < s * s + t * t + 1 := by omega
  have hrhs_pos : 0 < r11 * r22 * (s * s + t * t + 1) := Int.mul_pos hrr hpos
  omega

theorem triple_353_lattice_minimal (a b e : Nat)
    (ha : a ≤ 3) (hb : b ≤ 5) (he : e ≤ 3)
    (hne : ¬(a = 3 ∧ b = 5 ∧ e = 3)) :
    (a ≤ 1 ∨ e ≤ 1) ∨
    ((a = 2 ∧ e ≤ 3) ∨ (a ≤ 3 ∧ e = 2)) ∨
    (b ≤ a ∨ b ≤ e) ∨
    (a = 3 ∧ b = 4 ∧ e = 3) := by
  if h1 : a ≤ 1 then exact Or.inl (Or.inl h1)
  else if h2 : e ≤ 1 then exact Or.inl (Or.inr h2)
  else if h3 : a = 2 then exact Or.inr (Or.inl (Or.inl ⟨h3, he⟩))
  else if h4 : e = 2 then exact Or.inr (Or.inl (Or.inr ⟨ha, h4⟩))
  else if h5 : b ≤ 3 then
    have ha3 : a = 3 := by omega
    exact Or.inr (Or.inr (Or.inl (Or.inl (by omega))))
  else if h6 : b = 4 then
    have ha3 : a = 3 := by omega
    have he3 : e = 3 := by omega
    exact Or.inr (Or.inr (Or.inr ⟨ha3, h6, he3⟩))
  else
    exfalso
    exact hne ⟨by omega, by omega, by omega⟩

/-- Combinatorial global lower bounds: any dimension triple (a, b, e) escaping the
    Horodecki (a<=1, e<=1, 2x2, 2x3, 3x2), HLVC (b <= max(a,e)), and (3,4,3) no-go
    exclusions necessarily satisfies b >= 5 and a + b + e >= 11. -/
theorem global_bounds_dB5_sum11 (a b e : Nat)
    (ha1 : ¬(a ≤ 1)) (he1 : ¬(e ≤ 1))
    (h23 : ¬(a = 2 ∧ e ≤ 3)) (h32 : ¬(a ≤ 3 ∧ e = 2))
    (hba : ¬(b ≤ a)) (hbe : ¬(b ≤ e))
    (h343 : ¬(a = 3 ∧ b = 4 ∧ e = 3)) :
    5 ≤ b ∧ 11 ≤ a + b + e := by
  have ha2 : 2 ≤ a := Nat.gt_of_not_le ha1
  have he2 : 2 ≤ e := Nat.gt_of_not_le he1
  have hba' : a + 1 ≤ b := Nat.gt_of_not_le hba
  have hbe' : e + 1 ≤ b := Nat.gt_of_not_le hbe
  have hsum6 : 6 ≤ a + e := by
    if h1 : a = 2 then
      if he3 : e ≤ 3 then exact False.elim (h23 ⟨h1, he3⟩)
      else
        have he4 : 4 ≤ e := Nat.gt_of_not_le he3
        omega
    else if h2 : e = 2 then
      if ha3 : a ≤ 3 then exact False.elim (h32 ⟨ha3, h2⟩)
      else
        have ha4 : 4 ≤ a := Nat.gt_of_not_le ha3
        omega
    else
      omega
  have hb5 : 5 ≤ b := by
    if ha4 : 4 ≤ a then omega
    else if he4 : 4 ≤ e then omega
    else if h1 : a = 2 then
      have he3 : e ≤ 3 := by omega
      exact False.elim (h23 ⟨h1, he3⟩)
    else if h2 : e = 2 then
      have ha3 : a ≤ 3 := by omega
      exact False.elim (h32 ⟨ha3, h2⟩)
    else
      have ha3 : a = 3 := by omega
      have he3 : e = 3 := by omega
      if hb4 : b = 4 then exact False.elim (h343 ⟨ha3, hb4, he3⟩)
      else omega
  exact ⟨hb5, by omega⟩

end TransposeDegradability
