module
public import Mathlib.Topology.Algebra.Group.Subgroup

/-!
Lifting congruence grades in a topological group. The indexing begins at
the first full grade (e.g. U 0 is the group of level p^4). No openness
of U n is needed. This matters for a coefficientwise compact topology.
-/
@[expose] public section
namespace PairLift
open Filter Topology
variable {G : Type*} [Group G] (Γ : Subgroup G) (U : ℕ → Subgroup G)

/-- Every class of U n modulo U (n+1) is represented by a member of Γ. -/
def Full (n : ℕ) : Prop :=
  ∀ x ∈ U n, ∃ y ∈ Γ, y ∈ U n ∧ y⁻¹ * x ∈ U (n+1)

/-- Every class at the next grade has a preceding class such that the
p-th power of any representative of that class represents the next one. -/
def PowersLift (p : ℕ) : Prop :=
  ∀ n, ∀ x ∈ U (n+1), ∃ z ∈ U n, ∀ y ∈ U n, y⁻¹ * z ∈ U (n+1) →
    y^p ∈ U (n+1) ∧ (y^p)⁻¹ * x ∈ U (n+2)

theorem all_full (p : ℕ) (hzero : Full Γ U 0) (hpow : PowersLift U p) :
    ∀ n, Full Γ U n := by
  intro n
  induction n with
  | zero => exact hzero
  | succ n ih =>
    intro x hx
    obtain ⟨z, hz, h⟩ := hpow n x hx
    obtain ⟨y, hy, hlevel, hyz⟩ := ih z hz
    exact ⟨y^p, Γ.pow_mem hy p, h y hlevel hyz⟩

theorem corrections (hfull : ∀ n, Full Γ U n) (x : G) (hx : x ∈ U 0) :
    ∀ n, ∃ y ∈ Γ, y⁻¹ * x ∈ U n := by
  intro n
  induction n with
  | zero => exact ⟨1, Γ.one_mem, by simpa using hx⟩
  | succ n ih =>
    obtain ⟨y, hy, he⟩ := ih
    obtain ⟨z, hz, _, he'⟩ := hfull n _ he
    exact ⟨y*z, Γ.mul_mem hy hz, by simpa only [mul_inv_rev, mul_assoc] using he'⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Closedness and successive corrections give the entire initial level. -/
theorem contains_level (p : ℕ) (hzero : Full Γ U 0) (hpow : PowersLift U p)
    (hclosed : IsClosed (Γ : Set G))
    (hsmall : ∀ W ∈ 𝓝 (1 : G), ∀ᶠ n in atTop, (U n : Set G) ⊆ W) :
    U 0 ≤ Γ := by
  intro x hx
  choose y hy he using corrections Γ U (all_full Γ U p hzero hpow) x hx
  have hlim : Tendsto (fun n => (y n)⁻¹ * x) atTop (𝓝 1) := by
    apply tendsto_def.mpr
    intro W hW
    exact (hsmall W hW).mono fun n hn => hn (he n)
  have hconv : Tendsto y atTop (𝓝 x) := by
    have hc := (tendsto_const_nhds (x := x)).mul hlim.inv
    simpa only [inv_one, mul_one, mul_inv_rev, inv_inv, mul_inv_cancel_left] using hc
  exact hclosed.mem_of_tendsto hconv (.of_forall hy)
end PairLift
