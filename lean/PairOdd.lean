module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Constructions.SumProd

/-!
The odd-characteristic grade calculation for a coefficient field where
two is invertible. As in PairGrade, a formal series is a coefficient array.
The characteristic-two proof uses a different argument at grade four.
-/
@[expose] public section
namespace PairOdd
open Filter Topology
variable {K : Type*} [Field K]

abbrev Series (K : Type*) := ℕ → K
abbrev Triple (K : Type*) := Series K × Series K × Series K

def mono (n : ℕ) : Series K := fun k => if k = n then 1 else 0

def shift (f : Series K) : Series K
  | 0 => 0
  | n+1 => f n

theorem shift_mono (n : ℕ) : shift (mono n : Series K) = mono (n+1) := by
  funext k
  cases k <;> simp [shift, mono]

def X (f : Series K) : Triple K := (f,0,0)
def Y (f : Series K) : Triple K := (0,f,0)
def D (f : Series K) : Triple K := (0,0,f)

def adX (z : Triple K) : Triple K := ((-2 : K) • shift z.2.2,0,z.2.1)
def adY (z : Triple K) : Triple K := (0,(2 : K) • shift z.2.2,-z.1)

theorem grade_monomials (M : Submodule K (Triple K)) (h2 : (2 : K) ≠ 0)
    (hx : X (mono 0) ∈ M) (hy : Y (mono 0) ∈ M)
    (ha : ∀ z ∈ M, adX z ∈ M) (hb : ∀ z ∈ M, adY z ∈ M) (n : ℕ) :
    X (mono n) ∈ M ∧ Y (mono n) ∈ M ∧ D (mono n) ∈ M := by
  have center : ∀ k, Y (mono k) ∈ M → D (mono k) ∈ M := fun k h => by
    have h0 : shift (0 : Series K) = 0 := by funext i; cases i <;> rfl
    simpa [Y, D, adX, h0] using ha _ h
  induction n with
  | zero => exact ⟨hx, hy, center _ hy⟩
  | succ n ih =>
    have x : X (mono (n+1)) ∈ M := by
      have hs := M.smul_mem ((-2 : K)⁻¹) (ha _ ih.2.2)
      simpa [adX, D, X, shift_mono, inv_smul_smul₀ h2] using hs
    have y : Y (mono (n+1)) ∈ M := by
      have hs := M.smul_mem ((2 : K)⁻¹) (hb _ ih.2.2)
      simpa [adY, D, Y, shift_mono, inv_smul_smul₀ h2] using hs
    exact ⟨x,y,center _ y⟩

def cutoff (f : Series K) (n : ℕ) : Series K := fun k => if k < n then f k else 0

theorem cutoff_succ (f : Series K) (n : ℕ) :
    cutoff f (n+1) = cutoff f n + f n • mono n := by
  funext k
  by_cases e : k = n
  · subst k
    simp [cutoff, mono]
  · have he : (k < n+1) = (k < n) := propext (by omega)
    simp [cutoff, mono, e, he]

variable [TopologicalSpace K]

theorem cutoff_limit (f : Series K) : Tendsto (cutoff f) atTop (𝓝 f) := by
  rw [tendsto_pi_nhds]
  intro k
  exact tendsto_atTop_of_eventually_const (i₀ := k+1) fun n hn =>
    by simp [cutoff, show k < n from hn]

/-- An odd-characteristic congruence grade is generated at grade two. -/
theorem grade_two_full (M : Submodule K (Triple K)) (h2 : (2 : K) ≠ 0)
    (hx : X (mono 0) ∈ M) (hy : Y (mono 0) ∈ M)
    (ha : ∀ z ∈ M, adX z ∈ M) (hb : ∀ z ∈ M, adY z ∈ M)
    (hclosed : IsClosed (M : Set (Triple K))) : M = ⊤ := by
  have m := grade_monomials M h2 hx hy ha hb
  rw [Submodule.eq_top_iff']
  rintro ⟨x,y,d⟩
  have lim := (cutoff_limit x).prodMk_nhds ((cutoff_limit y).prodMk_nhds (cutoff_limit d))
  apply hclosed.mem_of_tendsto lim
  refine .of_forall fun n => ?_
  change (cutoff x n, cutoff y n, cutoff d n) ∈ M
  induction n with
  | zero =>
    have e : ∀ f : Series K, cutoff f 0 = 0 := by intro f; funext k; simp [cutoff]
    rw [e, e, e]
    exact M.zero_mem
  | succ n ih =>
    rw [cutoff_succ, cutoff_succ, cutoff_succ]
    have h := M.add_mem ih (M.add_mem (M.smul_mem (x n) (m n).1)
      (M.add_mem (M.smul_mem (y n) (m n).2.1) (M.smul_mem (d n) (m n).2.2)))
    simpa [X,Y,D] using h
end PairOdd
