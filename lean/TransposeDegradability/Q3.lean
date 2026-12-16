/-!
# Exact Cyclotomic Ring Z[i*sqrt(3)] (Pure-Init Lean 4.36.0)

Constructive implementation of the ring Z[i*sqrt(3)] = { a + b * i*sqrt(3) : a, b in Int }
with zero external dependencies (strictly Lean 4 Init, axioms subset {propext, Quot.sound}).
-/

namespace TransposeDegradability

structure Z3 where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace Z3

def zero : Z3 := ⟨0, 0⟩
def one : Z3 := ⟨1, 0⟩

def add (x y : Z3) : Z3 := ⟨x.re + y.re, x.im + y.im⟩
def sub (x y : Z3) : Z3 := ⟨x.re - y.re, x.im - y.im⟩
def neg (x : Z3) : Z3 := ⟨-x.re, -x.im⟩
def mul (x y : Z3) : Z3 := ⟨x.re * y.re - 3 * x.im * y.im, x.re * y.im + x.im * y.re⟩
def smul (c : Int) (x : Z3) : Z3 := ⟨c * x.re, c * x.im⟩
def conj (x : Z3) : Z3 := ⟨x.re, -x.im⟩
def normSq (x : Z3) : Int := x.re * x.re + 3 * (x.im * x.im)

instance : Add Z3 := ⟨add⟩
instance : Sub Z3 := ⟨sub⟩
instance : Neg Z3 := ⟨neg⟩
instance : Mul Z3 := ⟨mul⟩
instance : OfNat Z3 0 := ⟨zero⟩
instance : OfNat Z3 1 := ⟨one⟩

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega

theorem normSq_nonneg (x : Z3) : 0 ≤ x.normSq := by
  unfold normSq
  have h1 : 0 ≤ x.re * x.re := sq_nonneg x.re
  have h2 : 0 ≤ x.im * x.im := sq_nonneg x.im
  omega

theorem sq_pos_of_ne_zero (a : Int) (ha : a ≠ 0) : 0 < a * a := by
  by_cases h : 0 < a
  · exact Int.mul_pos h h
  · have h' : 0 < -a := by omega
    have hmul : 0 < (-a) * (-a) := Int.mul_pos h' h'
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega

theorem normSq_pos_of_ne_zero (x : Z3) (hx : x ≠ zero) : 0 < x.normSq := by
  unfold normSq
  have h1 : 0 ≤ x.re * x.re := sq_nonneg x.re
  have h2 : 0 ≤ x.im * x.im := sq_nonneg x.im
  by_cases hr : x.re = 0
  · by_cases hi : x.im = 0
    · exfalso; apply hx; cases x; simp_all [zero]
    · have hp : 0 < x.im * x.im := sq_pos_of_ne_zero x.im hi
      omega
  · have hp : 0 < x.re * x.re := sq_pos_of_ne_zero x.re hr
    omega

theorem mul_conj_re (x : Z3) : (x * x.conj).re = x.normSq := by
  show x.re * x.re - 3 * x.im * (-x.im) = x.re * x.re + 3 * (x.im * x.im)
  have h : 3 * x.im * (-x.im) = -(3 * (x.im * x.im)) := by
    rw [Int.mul_neg, Int.mul_assoc]
  omega

theorem mul_conj_im (x : Z3) : (x * x.conj).im = 0 := by
  show x.re * (-x.im) + x.im * x.re = 0
  have h1 : x.re * (-x.im) = -(x.re * x.im) := Int.mul_neg x.re x.im
  have h2 : x.im * x.re = x.re * x.im := Int.mul_comm x.im x.re
  omega

theorem add_re (x y : Z3) : (x + y).re = x.re + y.re := rfl
theorem add_im (x y : Z3) : (x + y).im = x.im + y.im := rfl

theorem mul_comm (x y : Z3) : x * y = y * x := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  show Z3.mk (a * c - 3 * b * d) (a * d + b * c) = Z3.mk (c * a - 3 * d * b) (c * b + d * a)
  congr 1
  · have h1 : a * c = c * a := Int.mul_comm a c
    have h2 : 3 * b * d = 3 * d * b := by rw [Int.mul_assoc, Int.mul_comm b d, ← Int.mul_assoc]
    omega
  · have h3 : a * d = d * a := Int.mul_comm a d
    have h4 : b * c = c * b := Int.mul_comm b c
    omega

theorem mul_add (x y z : Z3) : x * (y + z) = x * y + x * z := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  cases z with | mk e f =>
  show Z3.mk (a * (c + e) - 3 * b * (d + f)) (a * (d + f) + b * (c + e))
     = Z3.mk ((a * c - 3 * b * d) + (a * e - 3 * b * f)) ((a * d + b * c) + (a * f + b * e))
  have h1 : a * (c + e) = a * c + a * e := Int.mul_add a c e
  have h2 : 3 * b * (d + f) = 3 * b * d + 3 * b * f := Int.mul_add (3 * b) d f
  have h3 : a * (d + f) = a * d + a * f := Int.mul_add a d f
  have h4 : b * (c + e) = b * c + b * e := Int.mul_add b c e
  congr 1 <;> omega

theorem add_mul (x y z : Z3) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem mul_assoc (x y z : Z3) : (x * y) * z = x * (y * z) := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  cases z with | mk e f =>
  show Z3.mk ((a * c - 3 * b * d) * e - 3 * (a * d + b * c) * f)
             ((a * c - 3 * b * d) * f + (a * d + b * c) * e)
     = Z3.mk (a * (c * e - 3 * d * f) - 3 * b * (c * f + d * e))
             (a * (c * f + d * e) + b * (c * e - 3 * d * f))
  have hm3 : ∀ u v w : Int, u * (3 * v * w) = 3 * u * v * w := by
    intro u v w
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm u 3, Int.mul_assoc 3 u v]
  congr 1
  · have h1 : (a * c - 3 * b * d) * e = a * c * e - 3 * b * d * e := Int.sub_mul _ _ _
    have h2 : 3 * (a * d + b * c) * f = 3 * a * d * f + 3 * b * c * f := by
      rw [Int.mul_add, Int.add_mul, Int.mul_assoc 3 a d, Int.mul_assoc 3 b c]
    have h3 : a * (c * e - 3 * d * f) = a * c * e - 3 * a * d * f := by
      rw [Int.mul_sub, ← Int.mul_assoc a c e, hm3 a d f]
    have h4 : 3 * b * (c * f + d * e) = 3 * b * c * f + 3 * b * d * e := by
      rw [Int.mul_add, ← Int.mul_assoc (3 * b) c f, ← Int.mul_assoc (3 * b) d e]
    omega
  · have h1 : (a * c - 3 * b * d) * f = a * c * f - 3 * b * d * f := Int.sub_mul _ _ _
    have h2 : (a * d + b * c) * e = a * d * e + b * c * e := Int.add_mul _ _ _
    have h3 : a * (c * f + d * e) = a * c * f + a * d * e := by
      rw [Int.mul_add, ← Int.mul_assoc a c f, ← Int.mul_assoc a d e]
    have h4 : b * (c * e - 3 * d * f) = b * c * e - 3 * b * d * f := by
      rw [Int.mul_sub, ← Int.mul_assoc b c e, hm3 b d f]
    omega

theorem conj_add (x y : Z3) : (x + y).conj = x.conj + y.conj := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  show Z3.mk (a + c) (-(b + d)) = Z3.mk (a + c) (-b + -d)
  congr 1; omega

theorem conj_mul (x y : Z3) : (x * y).conj = x.conj * y.conj := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  show Z3.mk (a * c - 3 * b * d) (-(a * d + b * c))
     = Z3.mk (a * c - 3 * (-b) * (-d)) (a * (-d) + (-b) * c)
  congr 1
  · have h1 : 3 * (-b) * (-d) = 3 * b * d := by
      rw [Int.mul_assoc 3 (-b) (-d), Int.neg_mul_neg, ← Int.mul_assoc]
    omega
  · have h1 : a * (-d) = -(a * d) := Int.mul_neg a d
    have h2 : (-b) * c = -(b * c) := Int.neg_mul b c
    omega

theorem conj_conj (x : Z3) : x.conj.conj = x := by
  cases x with | mk a b =>
  show Z3.mk a (-(-b)) = Z3.mk a b
  congr 1; omega

theorem smul_re (c : Int) (x : Z3) : (smul c x).re = c * x.re := rfl

theorem zero_mul (x : Z3) : Z3.mk 0 0 * x = Z3.zero := by
  cases x with | mk a b =>
  show Z3.mk (0 * a - 3 * 0 * b) (0 * b + 0 * a) = Z3.mk 0 0
  congr 1 <;> omega

theorem zero_add (x : Z3) : Z3.zero + x = x := by
  cases x with | mk a b =>
  show Z3.mk (0 + a) (0 + b) = Z3.mk a b
  congr 1 <;> omega

theorem add_zero (x : Z3) : x + Z3.zero = x := by
  cases x with | mk a b =>
  show Z3.mk (a + 0) (b + 0) = Z3.mk a b
  congr 1 <;> omega

theorem mul_zero_right (x : Z3) : x * Z3.zero = Z3.zero := by
  rw [mul_comm]; exact zero_mul x

theorem eq_zero_of_smul_diag {c : Int} (hc : c ≠ 0) {x : Z3} (h : Z3.mk c 0 * x = Z3.zero) :
    x = Z3.zero := by
  cases x with | mk a b =>
  have hre : c * a - 3 * 0 * b = 0 := congrArg Z3.re h
  have him : c * b + 0 * a = 0 := congrArg Z3.im h
  have hca : c * a = 0 := by omega
  have hcb : c * b = 0 := by omega
  have ha : a = 0 := (Int.mul_eq_zero.mp hca).resolve_left hc
  have hb : b = 0 := (Int.mul_eq_zero.mp hcb).resolve_left hc
  subst ha; subst hb; rfl

theorem weighted_normSq_nonneg (w : Int) (hw : 0 ≤ w) (x : Z3) : 0 ≤ w * x.normSq :=
  Int.mul_nonneg hw (normSq_nonneg x)

theorem weighted_normSq_pos (w : Int) (hw : 0 < w) (x : Z3) (hx : x ≠ zero) :
    0 < w * x.normSq :=
  Int.mul_pos hw (normSq_pos_of_ne_zero x hx)

def sumFin {n : Nat} (f : Fin n → Z3) : Z3 :=
  go n (Nat.le_refl n)
where
  go : (k : Nat) → k ≤ n → Z3
  | 0, _ => zero
  | k + 1, hk => go k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

def inner {n : Nat} (u z : Fin n → Z3) : Z3 :=
  sumFin fun i => (u i).conj * z i

def quadForm {n : Nat} (M : Fin n → Fin n → Z3) (z : Fin n → Z3) : Z3 :=
  sumFin fun i => sumFin fun j => (z i).conj * (M i j * z j)

theorem sumFin_add {n : Nat} (f g : Fin n → Z3) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  unfold sumFin
  suffices ∀ (k : Nat) (hk : k ≤ n),
      sumFin.go (fun i => f i + g i) k hk = sumFin.go f k hk + sumFin.go g k hk by
    exact this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin.go, ih (Nat.le_of_succ_le hk)]
    cases sumFin.go f k (Nat.le_of_succ_le hk) with | mk a1 b1 =>
    cases sumFin.go g k (Nat.le_of_succ_le hk) with | mk a2 b2 =>
    cases f ⟨k, hk⟩ with | mk a3 b3 =>
    cases g ⟨k, hk⟩ with | mk a4 b4 =>
    show Z3.mk ((a1 + a2) + (a3 + a4)) ((b1 + b2) + (b3 + b4))
       = Z3.mk ((a1 + a3) + (a2 + a4)) ((b1 + b3) + (b2 + b4))
    congr 1 <;> omega

theorem sumFin_mul_left {n : Nat} (c : Z3) (f : Fin n → Z3) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  unfold sumFin
  suffices ∀ (k : Nat) (hk : k ≤ n),
      sumFin.go (fun i => c * f i) k hk = c * sumFin.go f k hk by
    exact this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero =>
    cases c with | mk a b =>
    show Z3.mk 0 0 = Z3.mk (a * 0 - 3 * b * 0) (a * 0 + b * 0)
    congr 1 <;> omega
  | succ k ih =>
    simp only [sumFin.go, ih (Nat.le_of_succ_le hk)]
    rw [← mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Z3) (c : Z3) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  have h1 : (fun i => f i * c) = (fun i => c * f i) := by
    funext i; exact mul_comm (f i) c
  rw [h1, sumFin_mul_left, mul_comm]

theorem sumFin_conj {n : Nat} (f : Fin n → Z3) :
    (sumFin f).conj = sumFin (fun i => (f i).conj) := by
  unfold sumFin
  suffices ∀ (k : Nat) (hk : k ≤ n),
      (sumFin.go f k hk).conj = sumFin.go (fun i => (f i).conj) k hk by
    exact this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin.go, conj_add, ih (Nat.le_of_succ_le hk)]

theorem sumFin_smul {n : Nat} (c : Int) (f : Fin n → Z3) :
    sumFin (fun i => smul c (f i)) = smul c (sumFin f) := by
  have h1 : ∀ x : Z3, smul c x = Z3.mk c 0 * x := by
    intro x; cases x with | mk a b =>
    show Z3.mk (c * a) (c * b) = Z3.mk (c * a - 3 * 0 * b) (c * b + 0 * a)
    congr 1 <;> omega
  have h2 : (fun i => smul c (f i)) = (fun i => Z3.mk c 0 * f i) := by
    funext i; exact h1 (f i)
  rw [h2, sumFin_mul_left, ← h1]

theorem rank1_quadForm {n : Nat} (u z : Fin n → Z3) :
    quadForm (fun i j => u i * (u j).conj) z = (inner u z).conj * (inner u z) := by
  unfold quadForm inner
  have hinner : ∀ i : Fin n,
      sumFin (fun j => (z i).conj * ((u i * (u j).conj) * z j))
      = ((z i).conj * u i) * sumFin (fun j => (u j).conj * z j) := by
    intro i
    have hfun : (fun j => (z i).conj * ((u i * (u j).conj) * z j))
              = (fun j => ((z i).conj * u i) * ((u j).conj * z j)) := by
      funext j
      rw [mul_assoc (u i) (u j).conj (z j), ← mul_assoc (z i).conj (u i)]
    rw [hfun, sumFin_mul_left]
  have houter : (fun i => sumFin (fun j => (z i).conj * ((u i * (u j).conj) * z j)))
              = (fun i => ((z i).conj * u i) * sumFin (fun j => (u j).conj * z j)) := by
    funext i; exact hinner i
  rw [houter, sumFin_mul_right]
  have hconj : sumFin (fun i => (z i).conj * u i) = (sumFin (fun i => (u i).conj * z i)).conj := by
    rw [sumFin_conj]
    congr 1; funext i
    rw [conj_mul, conj_conj, mul_comm]
  rw [hconj]

theorem rank1_quadForm_re {n : Nat} (u z : Fin n → Z3) :
    (quadForm (fun i j => u i * (u j).conj) z).re = (inner u z).normSq := by
  rw [rank1_quadForm, mul_comm, mul_conj_re]

theorem quadForm_add {n : Nat} (A B : Fin n → Fin n → Z3) (z : Fin n → Z3) :
    quadForm (fun i j => A i j + B i j) z = quadForm A z + quadForm B z := by
  unfold quadForm
  have h1 : ∀ i, sumFin (fun j => (z i).conj * ((A i j + B i j) * z j))
               = sumFin (fun j => (z i).conj * (A i j * z j))
                 + sumFin (fun j => (z i).conj * (B i j * z j)) := by
    intro i
    have hf : (fun j => (z i).conj * ((A i j + B i j) * z j))
            = (fun j => (z i).conj * (A i j * z j) + (z i).conj * (B i j * z j)) := by
      funext j; rw [add_mul, mul_add]
    rw [hf, sumFin_add]
  have h2 : (fun i => sumFin (fun j => (z i).conj * ((A i j + B i j) * z j)))
          = (fun i => sumFin (fun j => (z i).conj * (A i j * z j))
                      + sumFin (fun j => (z i).conj * (B i j * z j))) := by
    funext i; exact h1 i
  rw [h2, sumFin_add]

theorem quadForm_smul {n : Nat} (c : Int) (A : Fin n → Fin n → Z3) (z : Fin n → Z3) :
    quadForm (fun i j => smul c (A i j)) z = smul c (quadForm A z) := by
  unfold quadForm
  have hsc : ∀ x y : Z3, x * smul c y = smul c (x * y) := by
    intro x y; cases x with | mk a b => cases y with | mk d e =>
    show Z3.mk (a * (c * d) - 3 * b * (c * e)) (a * (c * e) + b * (c * d))
       = Z3.mk (c * (a * d - 3 * b * e)) (c * (a * e + b * d))
    congr 1
    · have h1 : a * (c * d) = c * (a * d) := by rw [← Int.mul_assoc, Int.mul_comm a c, Int.mul_assoc]
      have h2 : 3 * b * (c * e) = c * (3 * b * e) := by rw [← Int.mul_assoc, Int.mul_comm (3 * b) c, Int.mul_assoc]
      rw [Int.mul_sub]; omega
    · have h1 : a * (c * e) = c * (a * e) := by rw [← Int.mul_assoc, Int.mul_comm a c, Int.mul_assoc]
      have h2 : b * (c * d) = c * (b * d) := by rw [← Int.mul_assoc, Int.mul_comm b c, Int.mul_assoc]
      rw [Int.mul_add]; omega
  have hsc2 : ∀ x y : Z3, smul c x * y = smul c (x * y) := by
    intro x y; rw [mul_comm, hsc, mul_comm]
  have hf : ∀ i, sumFin (fun j => (z i).conj * (smul c (A i j) * z j))
               = smul c (sumFin (fun j => (z i).conj * (A i j * z j))) := by
    intro i
    have hinner : (fun j => (z i).conj * (smul c (A i j) * z j))
                = (fun j => smul c ((z i).conj * (A i j * z j))) := by
      funext j; rw [hsc2, hsc]
    rw [hinner, sumFin_smul]
  have houter : (fun i => sumFin (fun j => (z i).conj * (smul c (A i j) * z j)))
              = (fun i => smul c (sumFin (fun j => (z i).conj * (A i j * z j)))) := by
    funext i; exact hf i
  rw [houter, sumFin_smul]

theorem quadForm_congr {n : Nat} {A B : Fin n → Fin n → Z3}
    (h : ∀ i j, A i j = B i j) (z : Fin n → Z3) :
    quadForm A z = quadForm B z := by
  have hAB : A = B := by funext i j; exact h i j
  rw [hAB]

end Z3
end TransposeDegradability
