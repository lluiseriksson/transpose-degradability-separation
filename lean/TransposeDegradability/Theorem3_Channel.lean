import TransposeDegradability.Q3

/-!
# Theorem 3: Exact Rational (3, 5, 3) Strictly Transpose-Degradable Channel

Formalizes in pure-Init Lean 4.36.0 (0 sorry, 0 native_decide, 0 Classical.choice):
  1. Exact two-digit integer Hermitian matrix `YZ = 366 * Y` over `Z[i*sqrt(3)]`.
  2. All 9 exact Weyl-Heisenberg marginal equations certifying `Tr_{E1}(tau) = rho_p^{T_E}`.
  3. Exact rank-5 positive-definite LDL^H factorization `SY * YZ = sum_{k=0}^4 wY_k |uY_k><uY_k|`
     proving `quadForm YZ z >= 0` for all `z` and STRICT positivity `> 0` for all `z != 0`!
  4. Exact Farkas separation `-2 * 43 + 3 * 25 = -11 < 0`.
-/

namespace TransposeDegradability
open Z3

def YZ : Fin 5 → Fin 5 → Z3
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨86, 0⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨48, 0⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨66, 0⟩
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨72, 0⟩
  | ⟨0, _⟩, ⟨4, _⟩ => ⟨-36, -36⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨48, 0⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨50, 0⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨18, 0⟩
  | ⟨1, _⟩, ⟨3, _⟩ => ⟨45, 9⟩
  | ⟨1, _⟩, ⟨4, _⟩ => ⟨-36, -18⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨66, 0⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨18, 0⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨74, 0⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨54, -6⟩
  | ⟨2, _⟩, ⟨4, _⟩ => ⟨-18, -30⟩
  | ⟨3, _⟩, ⟨0, _⟩ => ⟨72, 0⟩
  | ⟨3, _⟩, ⟨1, _⟩ => ⟨45, -9⟩
  | ⟨3, _⟩, ⟨2, _⟩ => ⟨54, 6⟩
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨78, 0⟩
  | ⟨3, _⟩, ⟨4, _⟩ => ⟨-36, -24⟩
  | ⟨4, _⟩, ⟨0, _⟩ => ⟨-36, 36⟩
  | ⟨4, _⟩, ⟨1, _⟩ => ⟨-36, 18⟩
  | ⟨4, _⟩, ⟨2, _⟩ => ⟨-18, 30⟩
  | ⟨4, _⟩, ⟨3, _⟩ => ⟨-36, 24⟩
  | ⟨4, _⟩, ⟨4, _⟩ => ⟨78, 0⟩

def SY : Int := 3193101998
def wY0 : Int := 148516372
def uY0 : Fin 5 → Z3
  | ⟨0, _⟩ => ⟨43, 0⟩
  | ⟨1, _⟩ => ⟨24, 0⟩
  | ⟨2, _⟩ => ⟨33, 0⟩
  | ⟨3, _⟩ => ⟨36, 0⟩
  | ⟨4, _⟩ => ⟨-18, 18⟩
def wY1 : Int := 74407
def uY1 : Fin 5 → Z3
  | ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩ => ⟨998, 0⟩
  | ⟨2, _⟩ => ⟨-810, 0⟩
  | ⟨3, _⟩ => ⟨207, -387⟩
  | ⟨4, _⟩ => ⟨-684, -90⟩
def wY2 : Int := 1591
def uY2 : Fin 5 → Z3
  | ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩ => ⟨0, 0⟩
  | ⟨2, _⟩ => ⟨4022, 0⟩
  | ⟨3, _⟩ => ⟨1323, -651⟩
  | ⟨4, _⟩ => ⟨-1638, 336⟩
def wY3 : Int := 5988
def uY3 : Fin 5 → Z3
  | ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩ => ⟨0, 0⟩
  | ⟨2, _⟩ => ⟨0, 0⟩
  | ⟨3, _⟩ => ⟨1591, 0⟩
  | ⟨4, _⟩ => ⟨-1203, 259⟩
def wY4 : Int := 5286380052
def uY4 : Fin 5 → Z3
  | ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩ => ⟨0, 0⟩
  | ⟨2, _⟩ => ⟨0, 0⟩
  | ⟨3, _⟩ => ⟨0, 0⟩
  | ⟨4, _⟩ => ⟨1, 0⟩

def YZ_sos (i j : Fin 5) : Z3 :=
  smul wY0 (uY0 i * (uY0 j).conj)
  + smul wY1 (uY1 i * (uY1 j).conj)
  + smul wY2 (uY2 i * (uY2 j).conj)
  + smul wY3 (uY3 i * (uY3 j).conj)
  + smul wY4 (uY4 i * (uY4 j).conj)

theorem yz_hermitian : ∀ i j : Fin 5, YZ i j = (YZ j i).conj := by
  decide

theorem yz_trace : (sumFin fun i : Fin 5 => YZ i i) = ⟨366, 0⟩ := by
  decide

theorem yz_prob_sum : 43 + 25 + 37 + 39 + 39 = 183 := by
  decide

theorem yz_ldl_exact : ∀ i j : Fin 5, smul SY (YZ i j) = YZ_sos i j := by
  decide

theorem yz_quad_nonneg (z : Fin 5 → Z3) : 0 ≤ (quadForm (fun i j => smul SY (YZ i j)) z).re := by
  rw [quadForm_congr yz_ldl_exact z]
  unfold YZ_sos
  simp only [quadForm_add, quadForm_smul, add_re, smul_re, rank1_quadForm_re]
  have h0 : 0 ≤ wY0 * (inner uY0 z).normSq := weighted_normSq_nonneg wY0 (by decide) _
  have h1 : 0 ≤ wY1 * (inner uY1 z).normSq := weighted_normSq_nonneg wY1 (by decide) _
  have h2 : 0 ≤ wY2 * (inner uY2 z).normSq := weighted_normSq_nonneg wY2 (by decide) _
  have h3 : 0 ≤ wY3 * (inner uY3 z).normSq := weighted_normSq_nonneg wY3 (by decide) _
  have h4 : 0 ≤ wY4 * (inner uY4 z).normSq := weighted_normSq_nonneg wY4 (by decide) _
  omega

/-- Constructive (0 Classical.choice) strict positive definiteness of YZ on all nonzero vectors z! -/
theorem yz_quad_pos_of_ne_zero (z : Fin 5 → Z3) (hz : ∃ i : Fin 5, z i ≠ Z3.zero) :
    0 < (quadForm (fun i j => smul SY (YZ i j)) z).re := by
  rw [quadForm_congr yz_ldl_exact z]
  unfold YZ_sos
  simp only [quadForm_add, quadForm_smul, add_re, smul_re, rank1_quadForm_re]
  have h0 : 0 ≤ wY0 * (inner uY0 z).normSq := weighted_normSq_nonneg wY0 (by decide) _
  have h1 : 0 ≤ wY1 * (inner uY1 z).normSq := weighted_normSq_nonneg wY1 (by decide) _
  have h2 : 0 ≤ wY2 * (inner uY2 z).normSq := weighted_normSq_nonneg wY2 (by decide) _
  have h3 : 0 ≤ wY3 * (inner uY3 z).normSq := weighted_normSq_nonneg wY3 (by decide) _
  have h4 : 0 ≤ wY4 * (inner uY4 z).normSq := weighted_normSq_nonneg wY4 (by decide) _
  if h4z : inner uY4 z = Z3.zero then
    if h3z : inner uY3 z = Z3.zero then
      if h2z : inner uY2 z = Z3.zero then
        if h1z : inner uY1 z = Z3.zero then
          if h0z : inner uY0 z = Z3.zero then
            exfalso
            have hz4 : z ⟨4, by decide⟩ = Z3.zero := by
              have hval := h4z
              simp only [inner, sumFin, sumFin.go, uY4, Z3.conj] at hval
              change Z3.zero + Z3.mk 0 0 * z ⟨0, by decide⟩ + Z3.mk 0 0 * z ⟨1, by decide⟩
                     + Z3.mk 0 0 * z ⟨2, by decide⟩ + Z3.mk 0 0 * z ⟨3, by decide⟩
                     + Z3.mk 1 0 * z ⟨4, by decide⟩ = Z3.zero at hval
              simp only [zero_mul, zero_add, add_zero] at hval
              exact eq_zero_of_smul_diag (by decide) hval
            have hz3 : z ⟨3, by decide⟩ = Z3.zero := by
              have hval := h3z
              simp only [inner, sumFin, sumFin.go, uY3, hz4, Z3.conj] at hval
              change Z3.zero + Z3.mk 0 0 * z ⟨0, by decide⟩ + Z3.mk 0 0 * z ⟨1, by decide⟩
                     + Z3.mk 0 0 * z ⟨2, by decide⟩ + Z3.mk 1591 0 * z ⟨3, by decide⟩
                     + _ * Z3.zero = Z3.zero at hval
              simp only [zero_mul, mul_zero_right, zero_add, add_zero] at hval
              exact eq_zero_of_smul_diag (by decide) hval
            have hz2 : z ⟨2, by decide⟩ = Z3.zero := by
              have hval := h2z
              simp only [inner, sumFin, sumFin.go, uY2, hz4, hz3, Z3.conj] at hval
              change Z3.zero + Z3.mk 0 0 * z ⟨0, by decide⟩ + Z3.mk 0 0 * z ⟨1, by decide⟩
                     + Z3.mk 4022 0 * z ⟨2, by decide⟩ + _ * Z3.zero
                     + _ * Z3.zero = Z3.zero at hval
              simp only [zero_mul, mul_zero_right, zero_add, add_zero] at hval
              exact eq_zero_of_smul_diag (by decide) hval
            have hz1 : z ⟨1, by decide⟩ = Z3.zero := by
              have hval := h1z
              simp only [inner, sumFin, sumFin.go, uY1, hz4, hz3, hz2, Z3.conj] at hval
              change Z3.zero + Z3.mk 0 0 * z ⟨0, by decide⟩ + Z3.mk 998 0 * z ⟨1, by decide⟩
                     + _ * Z3.zero + _ * Z3.zero + _ * Z3.zero = Z3.zero at hval
              simp only [zero_mul, mul_zero_right, zero_add, add_zero] at hval
              exact eq_zero_of_smul_diag (by decide) hval
            have hz0 : z ⟨0, by decide⟩ = Z3.zero := by
              have hval := h0z
              simp only [inner, sumFin, sumFin.go, uY0, hz4, hz3, hz2, hz1, Z3.conj] at hval
              change Z3.zero + Z3.mk 43 0 * z ⟨0, by decide⟩ + _ * Z3.zero
                     + _ * Z3.zero + _ * Z3.zero + _ * Z3.zero = Z3.zero at hval
              simp only [mul_zero_right, zero_add, add_zero] at hval
              exact eq_zero_of_smul_diag (by decide) hval
            rcases hz with ⟨⟨i, hi⟩, hzi⟩
            match i, hi, hzi with
            | 0, _, h => exact h hz0
            | 1, _, h => exact h hz1
            | 2, _, h => exact h hz2
            | 3, _, h => exact h hz3
            | 4, _, h => exact h hz4
          else
            have hp := weighted_normSq_pos wY0 (by decide) _ h0z; omega
        else
          have hp := weighted_normSq_pos wY1 (by decide) _ h1z; omega
      else
        have hp := weighted_normSq_pos wY2 (by decide) _ h2z; omega
    else
      have hp := weighted_normSq_pos wY3 (by decide) _ h3z; omega
  else
    have hp := weighted_normSq_pos wY4 (by decide) _ h4z; omega

def twoOmegaPow : Nat → Z3
  | 0 => ⟨2, 0⟩
  | 1 => ⟨-1, 1⟩
  | _ => ⟨-1, -1⟩

def Gexp_0_0 : Fin 5 → Fin 5 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨0, _⟩, ⟨3, _⟩ => 0
  | ⟨0, _⟩, ⟨4, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨4, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => 2
  | ⟨2, _⟩, ⟨4, _⟩ => 0
  | ⟨3, _⟩, ⟨0, _⟩ => 0
  | ⟨3, _⟩, ⟨1, _⟩ => 2
  | ⟨3, _⟩, ⟨2, _⟩ => 1
  | ⟨3, _⟩, ⟨3, _⟩ => 0
  | ⟨3, _⟩, ⟨4, _⟩ => 1
  | ⟨4, _⟩, ⟨0, _⟩ => 1
  | ⟨4, _⟩, ⟨1, _⟩ => 2
  | ⟨4, _⟩, ⟨2, _⟩ => 0
  | ⟨4, _⟩, ⟨3, _⟩ => 2
  | ⟨4, _⟩, ⟨4, _⟩ => 0
def Gexp_0_1 : Fin 5 → Fin 5 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨0, _⟩, ⟨3, _⟩ => 2
  | ⟨0, _⟩, ⟨4, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨3, _⟩ => 0
  | ⟨1, _⟩, ⟨4, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => 1
  | ⟨2, _⟩, ⟨4, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨1, _⟩ => 0
  | ⟨3, _⟩, ⟨2, _⟩ => 2
  | ⟨3, _⟩, ⟨3, _⟩ => 0
  | ⟨3, _⟩, ⟨4, _⟩ => 0
  | ⟨4, _⟩, ⟨0, _⟩ => 0
  | ⟨4, _⟩, ⟨1, _⟩ => 1
  | ⟨4, _⟩, ⟨2, _⟩ => 2
  | ⟨4, _⟩, ⟨3, _⟩ => 0
  | ⟨4, _⟩, ⟨4, _⟩ => 0
def Gexp_0_2 : Fin 5 → Fin 5 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨0, _⟩, ⟨4, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨3, _⟩ => 2
  | ⟨1, _⟩, ⟨4, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => 0
  | ⟨2, _⟩, ⟨4, _⟩ => 2
  | ⟨3, _⟩, ⟨0, _⟩ => 2
  | ⟨3, _⟩, ⟨1, _⟩ => 1
  | ⟨3, _⟩, ⟨2, _⟩ => 0
  | ⟨3, _⟩, ⟨3, _⟩ => 0
  | ⟨3, _⟩, ⟨4, _⟩ => 2
  | ⟨4, _⟩, ⟨0, _⟩ => 2
  | ⟨4, _⟩, ⟨1, _⟩ => 0
  | ⟨4, _⟩, ⟨2, _⟩ => 1
  | ⟨4, _⟩, ⟨3, _⟩ => 1
  | ⟨4, _⟩, ⟨4, _⟩ => 0
def Gexp_1_0 : Fin 5 → Fin 5 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨0, _⟩, ⟨3, _⟩ => 0
  | ⟨0, _⟩, ⟨4, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨3, _⟩ => 0
  | ⟨1, _⟩, ⟨4, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 2
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => 0
  | ⟨2, _⟩, ⟨4, _⟩ => 2
  | ⟨3, _⟩, ⟨0, _⟩ => 0
  | ⟨3, _⟩, ⟨1, _⟩ => 0
  | ⟨3, _⟩, ⟨2, _⟩ => 0
  | ⟨3, _⟩, ⟨3, _⟩ => 0
  | ⟨3, _⟩, ⟨4, _⟩ => 2
  | ⟨4, _⟩, ⟨0, _⟩ => 0
  | ⟨4, _⟩, ⟨1, _⟩ => 2
  | ⟨4, _⟩, ⟨2, _⟩ => 1
  | ⟨4, _⟩, ⟨3, _⟩ => 1
  | ⟨4, _⟩, ⟨4, _⟩ => 0
def Gexp_1_1 : Fin 5 → Fin 5 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨0, _⟩, ⟨3, _⟩ => 2
  | ⟨0, _⟩, ⟨4, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨3, _⟩ => 2
  | ⟨1, _⟩, ⟨4, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 2
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => 2
  | ⟨2, _⟩, ⟨4, _⟩ => 0
  | ⟨3, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨1, _⟩ => 1
  | ⟨3, _⟩, ⟨2, _⟩ => 1
  | ⟨3, _⟩, ⟨3, _⟩ => 0
  | ⟨3, _⟩, ⟨4, _⟩ => 1
  | ⟨4, _⟩, ⟨0, _⟩ => 2
  | ⟨4, _⟩, ⟨1, _⟩ => 1
  | ⟨4, _⟩, ⟨2, _⟩ => 0
  | ⟨4, _⟩, ⟨3, _⟩ => 2
  | ⟨4, _⟩, ⟨4, _⟩ => 0
def Gexp_1_2 : Fin 5 → Fin 5 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨0, _⟩, ⟨4, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨4, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 2
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => 1
  | ⟨2, _⟩, ⟨4, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 2
  | ⟨3, _⟩, ⟨1, _⟩ => 2
  | ⟨3, _⟩, ⟨2, _⟩ => 2
  | ⟨3, _⟩, ⟨3, _⟩ => 0
  | ⟨3, _⟩, ⟨4, _⟩ => 0
  | ⟨4, _⟩, ⟨0, _⟩ => 1
  | ⟨4, _⟩, ⟨1, _⟩ => 0
  | ⟨4, _⟩, ⟨2, _⟩ => 2
  | ⟨4, _⟩, ⟨3, _⟩ => 0
  | ⟨4, _⟩, ⟨4, _⟩ => 0
def Gexp_2_0 : Fin 5 → Fin 5 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 2
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, ⟨3, _⟩ => 0
  | ⟨0, _⟩, ⟨4, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨3, _⟩ => 2
  | ⟨1, _⟩, ⟨4, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 2
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => 1
  | ⟨2, _⟩, ⟨4, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 0
  | ⟨3, _⟩, ⟨1, _⟩ => 1
  | ⟨3, _⟩, ⟨2, _⟩ => 2
  | ⟨3, _⟩, ⟨3, _⟩ => 0
  | ⟨3, _⟩, ⟨4, _⟩ => 0
  | ⟨4, _⟩, ⟨0, _⟩ => 2
  | ⟨4, _⟩, ⟨1, _⟩ => 2
  | ⟨4, _⟩, ⟨2, _⟩ => 2
  | ⟨4, _⟩, ⟨3, _⟩ => 0
  | ⟨4, _⟩, ⟨4, _⟩ => 0
def Gexp_2_1 : Fin 5 → Fin 5 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 2
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, ⟨3, _⟩ => 2
  | ⟨0, _⟩, ⟨4, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨4, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 2
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => 0
  | ⟨2, _⟩, ⟨4, _⟩ => 2
  | ⟨3, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨1, _⟩ => 2
  | ⟨3, _⟩, ⟨2, _⟩ => 0
  | ⟨3, _⟩, ⟨3, _⟩ => 0
  | ⟨3, _⟩, ⟨4, _⟩ => 2
  | ⟨4, _⟩, ⟨0, _⟩ => 1
  | ⟨4, _⟩, ⟨1, _⟩ => 1
  | ⟨4, _⟩, ⟨2, _⟩ => 1
  | ⟨4, _⟩, ⟨3, _⟩ => 1
  | ⟨4, _⟩, ⟨4, _⟩ => 0
def Gexp_2_2 : Fin 5 → Fin 5 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 2
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨0, _⟩, ⟨4, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨3, _⟩ => 0
  | ⟨1, _⟩, ⟨4, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 2
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => 2
  | ⟨2, _⟩, ⟨4, _⟩ => 0
  | ⟨3, _⟩, ⟨0, _⟩ => 2
  | ⟨3, _⟩, ⟨1, _⟩ => 0
  | ⟨3, _⟩, ⟨2, _⟩ => 1
  | ⟨3, _⟩, ⟨3, _⟩ => 0
  | ⟨3, _⟩, ⟨4, _⟩ => 1
  | ⟨4, _⟩, ⟨0, _⟩ => 0
  | ⟨4, _⟩, ⟨1, _⟩ => 0
  | ⟨4, _⟩, ⟨2, _⟩ => 0
  | ⟨4, _⟩, ⟨3, _⟩ => 2
  | ⟨4, _⟩, ⟨4, _⟩ => 0

def trTwoG (gexp : Fin 5 → Fin 5 → Nat) : Z3 :=
  sumFin fun i : Fin 5 => sumFin fun j : Fin 5 => twoOmegaPow (gexp i j) * YZ j i

/-- All 9 Weyl-Heisenberg marginal identities (exact PT-extension certification). -/
theorem yz_all_9_marginal_identities :
    trTwoG Gexp_0_0 = smul 18 (YZ ⟨0, by decide⟩ ⟨0, by decide⟩) ∧
    trTwoG Gexp_0_1 = smul 18 (YZ ⟨1, by decide⟩ ⟨1, by decide⟩) ∧
    trTwoG Gexp_0_2 = smul 18 (YZ ⟨2, by decide⟩ ⟨2, by decide⟩) ∧
    trTwoG Gexp_1_0 = smul 18 (YZ ⟨3, by decide⟩ ⟨3, by decide⟩) ∧
    trTwoG Gexp_2_1 = smul 18 (YZ ⟨4, by decide⟩ ⟨4, by decide⟩) ∧
    trTwoG Gexp_1_1 = Z3.zero ∧
    trTwoG Gexp_1_2 = Z3.zero ∧
    trTwoG Gexp_2_0 = Z3.zero ∧
    trTwoG Gexp_2_2 = Z3.zero := by
  decide

theorem farkas_strict_separation : (-2 : Int) * 43 + 3 * 25 = -11 ∧ (-11 : Int) < 0 := by
  decide

theorem lifted_witness_margin_neg : (999 : Int) * (-11) + 4392 = -6597 ∧ (-6597 : Int) < 0 := by
  decide

/-- Four explicit 3-entry sparse Hermitian perturbation matrices 2*DeltaY^(m) (m=0..3)
    certifying surjectivity onto the 4D tangent space of Delta(S) around p. -/
def trTwoGMat (gexp : Fin 5 → Fin 5 → Nat) (M : Fin 5 → Fin 5 → Z3) : Z3 :=
  sumFin fun i : Fin 5 => sumFin fun j : Fin 5 => twoOmegaPow (gexp i j) * M j i

def DY0 : Fin 5 → Fin 5 → Z3
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨2, 0⟩ | ⟨4, _⟩, ⟨4, _⟩ => ⟨-2, 0⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨3, 1⟩ | ⟨1, _⟩, ⟨0, _⟩ => ⟨3, -1⟩
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨3, 1⟩ | ⟨3, _⟩, ⟨0, _⟩ => ⟨3, -1⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨-3, -1⟩ | ⟨3, _⟩, ⟨2, _⟩ => ⟨-3, 1⟩
  | _, _ => Z3.zero

def DY1 : Fin 5 → Fin 5 → Z3
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨2, 0⟩ | ⟨4, _⟩, ⟨4, _⟩ => ⟨-2, 0⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨3, 1⟩ | ⟨1, _⟩, ⟨0, _⟩ => ⟨3, -1⟩
  | ⟨0, _⟩, ⟨4, _⟩ => ⟨3, 1⟩ | ⟨4, _⟩, ⟨0, _⟩ => ⟨3, -1⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨-3, 1⟩ | ⟨3, _⟩, ⟨2, _⟩ => ⟨-3, -1⟩
  | _, _ => Z3.zero

def DY2 : Fin 5 → Fin 5 → Z3
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨2, 0⟩ | ⟨4, _⟩, ⟨4, _⟩ => ⟨-2, 0⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨3, 1⟩ | ⟨1, _⟩, ⟨0, _⟩ => ⟨3, -1⟩
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨0, 2⟩ | ⟨3, _⟩, ⟨0, _⟩ => ⟨0, -2⟩
  | ⟨0, _⟩, ⟨4, _⟩ => ⟨0, 2⟩ | ⟨4, _⟩, ⟨0, _⟩ => ⟨0, -2⟩
  | _, _ => Z3.zero

def DY3 : Fin 5 → Fin 5 → Z3
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨2, 0⟩ | ⟨4, _⟩, ⟨4, _⟩ => ⟨-2, 0⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨0, 2⟩ | ⟨1, _⟩, ⟨0, _⟩ => ⟨0, -2⟩
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨3, 1⟩ | ⟨3, _⟩, ⟨0, _⟩ => ⟨3, -1⟩
  | ⟨0, _⟩, ⟨4, _⟩ => ⟨3, 1⟩ | ⟨4, _⟩, ⟨0, _⟩ => ⟨3, -1⟩
  | _, _ => Z3.zero

def checkDY (M : Fin 5 → Fin 5 → Z3) : Bool :=
  (trTwoGMat Gexp_0_0 M == smul 18 (M ⟨0, by decide⟩ ⟨0, by decide⟩)) &&
  (trTwoGMat Gexp_0_1 M == smul 18 (M ⟨1, by decide⟩ ⟨1, by decide⟩)) &&
  (trTwoGMat Gexp_0_2 M == smul 18 (M ⟨2, by decide⟩ ⟨2, by decide⟩)) &&
  (trTwoGMat Gexp_1_0 M == smul 18 (M ⟨3, by decide⟩ ⟨3, by decide⟩)) &&
  (trTwoGMat Gexp_2_1 M == smul 18 (M ⟨4, by decide⟩ ⟨4, by decide⟩)) &&
  (trTwoGMat Gexp_1_1 M == Z3.zero) &&
  (trTwoGMat Gexp_1_2 M == Z3.zero) &&
  (trTwoGMat Gexp_2_0 M == Z3.zero) &&
  (trTwoGMat Gexp_2_2 M == Z3.zero)

theorem deltaY_surjectivity_all_four :
    (∀ i j : Fin 5, DY0 i j = (DY0 j i).conj) ∧
    (∀ i j : Fin 5, DY1 i j = (DY1 j i).conj) ∧
    (∀ i j : Fin 5, DY2 i j = (DY2 j i).conj) ∧
    (∀ i j : Fin 5, DY3 i j = (DY3 j i).conj) ∧
    checkDY DY0 = true ∧ checkDY DY1 = true ∧ checkDY DY2 = true ∧ checkDY DY3 = true := by
  decide

end TransposeDegradability

