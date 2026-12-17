module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Integral identities in the two-generator algebra, including the prime 2.
The topology, Frobenius estimates, and arithmetic application are outside this file. -/
@[expose] public section
namespace PairAlgebra
variable {R : Type*} [CommRing R]
abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R

theorem square (X : M R) (h : X.trace = 0) :
    X * X = (-X.det) • (1 : M R) := by
  simp [Matrix.trace, Fin.sum_univ_two] at h
  have hx : X 1 1 = - X 0 0 := by linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two,
      hx] <;> ring

theorem polar (X Y : M R) (h : X.trace = 0) (k : Y.trace = 0) :
    X * Y + Y * X = (X * Y).trace • (1 : M R) := by
  simp [Matrix.trace, Fin.sum_univ_two] at h k
  have hx : X 1 1 = - X 0 0 := by linear_combination h
  have hy : Y 1 1 = - Y 0 0 := by linear_combination k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, hx, hy] <;> ring

theorem normalized (A : M R) (a : R) (ht : A.trace = 2*a) (hn : A.det = 1) :
    (A - a • (1 : M R)).trace = 0 ∧
    (A - a • (1 : M R)) * (A - a • (1 : M R)) = (a^2 - 1) • (1 : M R) := by
  simp [Matrix.trace, Fin.sum_univ_two] at ht
  have hz : (A - a • (1 : M R)).trace = 0 := by
    simp [Matrix.trace, Fin.sum_univ_two]
    linear_combination ht
  refine ⟨hz, ?_⟩
  rw [square _ hz]
  congr 1
  simp [Matrix.det_fin_two] at hn ⊢
  linear_combination a * ht - hn

/-- The universal algebra in the ordered basis 1, X, Y, XY. -/
@[ext] structure Q (R : Type*) where
  c : R
  u : R
  v : R
  w : R

def mul (x s : R) (a b : Q R) : Q R :=
  ⟨a.c*b.c+x*(a.u*b.u+a.v*b.v)+s*a.v*b.u-x^2*a.w*b.w,
   a.c*b.u+a.u*b.c+s*a.w*b.u+x*(a.w*b.v-a.v*b.w),
   a.c*b.v+a.v*b.c+s*a.v*b.w+x*(a.u*b.w-a.w*b.u),
   a.c*b.w+a.w*b.c+a.u*b.v-a.v*b.u+s*a.w*b.w⟩

def bar (s : R) (a : Q R) : Q R := ⟨a.c+s*a.w,-a.u,-a.v,-a.w⟩
def norm (x s : R) (a : Q R) : R :=
  a.c^2+s*a.c*a.w-x*(a.u^2+a.v^2)-s*a.u*a.v+x^2*a.w^2
def A (a : R) : Q R := ⟨a,1,0,0⟩
def B (a : R) : Q R := ⟨a,0,1,0⟩
def X : Q R := ⟨0,1,0,0⟩
def Y : Q R := ⟨0,0,1,0⟩
def D (s : R) : Q R := ⟨-s,0,0,2⟩

theorem assoc (x s : R) (a b c : Q R) :
    mul x s (mul x s a b) c = mul x s a (mul x s b c) := by
  ext <;> simp only [mul] <;> ring

theorem conjugate (x s : R) (a b : Q R) :
    bar s (mul x s a b) = mul x s (bar s b) (bar s a) := by
  ext <;> simp only [mul, bar] <;> ring

theorem norm_eq (x s : R) (a : Q R) :
    mul x s a (bar s a) = ⟨norm x s a,0,0,0⟩ := by
  ext <;> simp only [mul, bar, norm] <;> ring

theorem norm_generators (a s : R) :
    norm (a^2-1) s (A a) = 1 ∧ norm (a^2-1) s (B a) = 1 := by
  constructor <;> simp only [norm, A, B] <;> ring

def sub (a b : Q R) : Q R := ⟨a.c-b.c,a.u-b.u,a.v-b.v,a.w-b.w⟩
def br (x s : R) (a b : Q R) := sub (mul x s a b) (mul x s b a)
def ad (x s : R) (a b : Q R) := mul x s (mul x s a b) (bar s a)

theorem brackets (x s : R) :
    br x s X Y = D s ∧
    br x s X (D s) = ⟨0,-2*s,4*x,0⟩ ∧
    br x s Y (D s) = ⟨0,-4*x,2*s,0⟩ := by
  refine ⟨?_,?_,?_⟩ <;> ext <;> simp only [br, sub, mul, X, Y, D] <;> ring

theorem operators (s : R) :
    sub (ad 0 s (A 1) Y) Y = ⟨-s,-s,0,2⟩ ∧
    sub (ad 0 s (B 1) X) X = ⟨s,0,-s,-2⟩ := by
  constructor <;> ext <;> simp only [sub,ad,bar,mul,A,B,X,Y] <;> ring

theorem formula (a s : R) (z : Q R) :
    ad (a^2-1) s (A a) z =
    ⟨z.c-a*s*z.v-s*(a^2-1)*z.w, z.u-s*z.v-a*s*z.w,
       (2*a^2-1)*z.v+2*a*(a^2-1)*z.w, 2*a*z.v+(2*a^2-1)*z.w⟩ := by
  ext <;> simp only [ad,bar,mul,A] <;> ring

set_option maxHeartbeats 950000 in
/-- Cubic annihilator on the whole algebra, with no semisimplicity hypothesis. -/
theorem kill (a s : R) (z : Q R) :
    let T := ad (a^2-1) s (A a)
    let y := sub (T z) z
    let b := 4*a^2-2
    sub (T (T y)) ⟨b*(T y).c-y.c,b*(T y).u-y.u,b*(T y).v-y.v,b*(T y).w-y.w⟩ =
      ⟨0,0,0,0⟩ := by
  dsimp only
  ext <;> simp only [sub,formula] <;> ring
end PairAlgebra
