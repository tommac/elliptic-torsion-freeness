module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Constructions.SumProd

/-!
The prime-two congruence-grade calculation. A series over the field of
two elements is its coefficient sequence. Multiplication by the formal
parameter is the unilateral shift, and the topology is coefficientwise.

The hypotheses of 'grade_four_full' specify the two conjugation differences
on grade two, persistence from squaring, the bracket with the second basis
vector, and closedness of grade four. The theorem proves fullness of the
entire power series grade, with no bound on the degree of a polynomial.
-/
@[expose] public section
namespace PairGrade
open Filter Topology

abbrev Series := ℕ → ZMod 2
abbrev Triple := Series × Series × Series

def mono (n : ℕ) : Series := fun k => if k = n then 1 else 0

def shift (f : Series) : Series
  | 0 => 0
  | n+1 => f n

theorem shift_mono (n : ℕ) : shift (mono n) = mono (n+1) := by
  funext k
  cases k <;> simp [shift, mono]

def X (f : Series) : Triple := (f,0,0)
def Y (f : Series) : Triple := (0,f,0)
def D (f : Series) : Triple := (0,0,f)

/-- 'Ad(A) - 1' and 'Ad(B) - 1' in the basis X,Y,D, in characteristic two. -/
def diffA (z : Triple) : Triple := (shift z.2.1,0,z.2.1)
def diffB (z : Triple) : Triple := (0,shift z.1,z.1)

/-- The bracket of z with Y in characteristic two. -/
def bracketY (z : Triple) : Triple := D z.1

/-- Grade two generates both noncentral coordinates up to central terms. -/
theorem lift_monomials (M : AddSubgroup Triple)
    (hx : X (mono 0) ∈ M) (hy : Y (mono 0) ∈ M)
    (ha : ∀ z ∈ M, diffA z ∈ M) (hb : ∀ z ∈ M, diffB z ∈ M)
    (n : ℕ) :
    ∃ t : Series, (mono n, (0 : Series), t) ∈ M ∧ ((0 : Series), mono n, t) ∈ M := by
  induction n with
  | zero => exact ⟨0, hx, hy⟩
  | succ n ih =>
    obtain ⟨t, h₁, h₂⟩ := ih
    exact ⟨mono n, by simpa only [diffA, shift_mono] using ha _ h₂,
      by simpa only [diffB, shift_mono] using hb _ h₁⟩

/-- One bracket supplies the central monomial at grade four. -/
theorem grade_monomials (M N : AddSubgroup Triple) (hMN : M ≤ N)
    (hx : X (mono 0) ∈ M) (hy : Y (mono 0) ∈ M)
    (ha : ∀ z ∈ M, diffA z ∈ M) (hb : ∀ z ∈ M, diffB z ∈ M)
    (hc : ∀ z ∈ M, bracketY z ∈ N) (n : ℕ) :
    X (mono n) ∈ N ∧ Y (mono n) ∈ N ∧ D (mono n) ∈ N := by
  have center : ∀ k, D (mono k) ∈ N := fun k => by
    obtain ⟨_, h, _⟩ := lift_monomials M hx hy ha hb k
    exact hc _ h
  refine ⟨?_, ?_, center n⟩
  · cases n with
    | zero => exact hMN hx
    | succ n =>
      obtain ⟨_, _, h⟩ := lift_monomials M hx hy ha hb n
      have hs := N.sub_mem (hMN (ha _ h)) (center n)
      simp [diffA, D, shift_mono] at hs
      exact hs
  · cases n with
    | zero => exact hMN hy
    | succ n =>
      obtain ⟨_, h, _⟩ := lift_monomials M hx hy ha hb n
      simpa [diffB, D, Y, shift_mono] using N.sub_mem (hMN (hb _ h)) (center n)

def cutoff (f : Series) (n : ℕ) : Series := fun k => if k < n then f k else 0

theorem cutoff_succ (f : Series) (n : ℕ) :
    cutoff f (n+1) = cutoff f n + (if f n = 0 then 0 else mono n) := by
  funext k
  by_cases e : k = n
  · subst k
    have binary : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases binary (f n) with h | h <;> simp [cutoff, mono, h]
  · have he : (k < n+1) = (k < n) := propext (by omega)
    by_cases h : f n = 0 <;> simp [cutoff, mono, h, e, he]

variable [TopologicalSpace (ZMod 2)]

theorem cutoff_limit (f : Series) : Tendsto (cutoff f) atTop (𝓝 f) := by
  rw [tendsto_pi_nhds]
  intro k
  exact tendsto_atTop_of_eventually_const (i₀ := k+1) fun n hn =>
    by simp [cutoff, show k < n from hn]

/-- A closed additive subgroup containing each monomial on an axis
contains the whole axis, by coefficientwise convergence. -/
theorem full_axis (N : AddSubgroup Triple) (hclosed : IsClosed (N : Set Triple))
    (i : Series → Triple) (hi : Continuous i) (hz : i 0 = 0)
    (hadd : ∀ u v, i (u+v) = i u + i v)
    (hm : ∀ n, i (mono n) ∈ N) (f : Series) : i f ∈ N := by
  apply hclosed.mem_of_tendsto ((hi.tendsto f).comp (cutoff_limit f))
  refine .of_forall fun n => ?_
  change i (cutoff f n) ∈ N
  induction n with
  | zero =>
    have e : cutoff f 0 = 0 := by funext k; simp [cutoff]
    rw [e, hz]
    exact N.zero_mem
  | succ n ih =>
    rw [cutoff_succ, hadd]
    refine N.add_mem ih ?_
    split
    · rw [hz]
      exact N.zero_mem
    · exact hm n

/-- The full, infinite grade-four conclusion at the prime two. -/
theorem grade_four_full (M N : AddSubgroup Triple) (hMN : M ≤ N)
    (hx : X (mono 0) ∈ M) (hy : Y (mono 0) ∈ M)
    (ha : ∀ z ∈ M, diffA z ∈ M) (hb : ∀ z ∈ M, diffB z ∈ M)
    (hc : ∀ z ∈ M, bracketY z ∈ N) (hclosed : IsClosed (N : Set Triple)) :
    N = ⊤ := by
  have m := grade_monomials M N hMN hx hy ha hb hc
  rw [N.eq_top_iff']
  rintro ⟨x,y,d⟩
  have xmem := full_axis N hclosed X
    (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    rfl (by intros; simp [X]) (fun n => (m n).1) x
  have ymem := full_axis N hclosed Y
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    rfl (by intros; simp [Y]) (fun n => (m n).2.1) y
  have dmem := full_axis N hclosed D
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    rfl (by intros; simp [D]) (fun n => (m n).2.2) d
  simpa [X,Y,D] using N.add_mem xmem (N.add_mem ymem dmem)
end PairGrade
