module
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Abel
/-!
Finite block separation, descent across two restriction kernels, and the
central and polynomial obstructions in the affine argument. These lemmas
work with abstract groups and modules. The arithmetic choices of Frobenius,
restriction groups, and differential must be supplied separately.
-/
@[expose] public section
namespace Separation

section Quotients
variable {H K : Type*} [Group H] [Group K] {V : Type*} [AddCommGroup V]
  {f : H → V} {F : V →+ V}

def delta (σ : H → H) (x : H) : H := σ x * x⁻¹

theorem difference (hf : ∀ x y, f (x*y) = f x + f y) (x y : H) :
    f (x * y⁻¹) = f x - f y := by
  rw [eq_sub_iff_add_eq, ← hf, inv_mul_cancel_right]

theorem delta_kernel (π : H →* K) {σ : H → H} {x : H} (h : π (σ x) = π x) :
    delta σ x ∈ π.ker := by
  simp [delta, MonoidHom.mem_ker, h]

/-- Pulling zero back one step in a filtration of the source. -/
theorem step (hf : ∀ x y, f (x*y) = f x + f y) {σ : H → H}
    (he : ∀ x, f (σ x) = F (f x)) (hinj : Function.Injective (fun v => F v - v))
    (x : H) (h : f (delta σ x) = 0) : f x = 0 := by
  rw [delta, difference hf, he] at h
  apply hinj
  simpa only [map_zero, sub_zero] using h

/-- The two quotients need not be finite or have bounded exponent.
In the application, H₁ fixes K₀F and N fixes K₀Fᵃᵇ. -/
theorem two_layers (H₁ N : Subgroup H) (σ : H → H)
    (h₁ : ∀ x, delta σ x ∈ H₁) (h₂ : ∀ x ∈ H₁, delta σ x ∈ N)
    (hf : ∀ x y, f (x*y) = f x + f y) (he : ∀ x, f (σ x) = F (f x))
    (hinj : Function.Injective (fun v => F v - v))
    (hz : ∀ x ∈ N, f x = 0) : ∀ x, f x = 0 :=
  fun x => step hf he hinj x (step hf he hinj _ (hz _ (h₂ _ (h₁ x))))

/-- Version expressed by actual restriction maps. The second restriction
need only be invariant on the kernel of the first. -/
theorem restrictions {L : Type*} [Group L] (π : H →* K) (ρ : H →* L)
    (σ : H → H) (hπ : ∀ x, π (σ x) = π x)
    (hρ : ∀ x ∈ π.ker, ρ (σ x) = ρ x)
    (hf : ∀ x y, f (x*y) = f x + f y) (he : ∀ x, f (σ x) = F (f x))
    (hinj : Function.Injective (fun v => F v - v))
    (hz : ∀ x ∈ ρ.ker, f x = 0) : ∀ x, f x = 0 :=
  two_layers π.ker ρ.ker σ (fun x => delta_kernel π (hπ x))
    (fun x hx => delta_kernel ρ (hρ x hx)) hf he hinj hz

/-- Restrict H to the action on Fᵃᵇ via ρ, and then to F via r.
Conjugation is induced by s fixing F. The abelian kernel of r gives
the second invariance, even if the action on F itself is nonabelian. -/
theorem abelian_stage {L : Type*} [Group L] (ρ : H →* L) (r : L →* K)
    (s : L) (hs : r s = 1) (hab : ∀ x ∈ r.ker, ∀ y ∈ r.ker, x*y = y*x)
    (σ : H → H) (hσ : ∀ x, ρ (σ x) = s * ρ x * s⁻¹)
    (hf : ∀ x y, f (x*y) = f x + f y) (he : ∀ x, f (σ x) = F (f x))
    (hinj : Function.Injective (fun v => F v - v))
    (hz : ∀ x ∈ ρ.ker, f x = 0) : ∀ x, f x = 0 := by
  refine restrictions (r.comp ρ) ρ σ ?_ ?_ hf he hinj hz
  · intro x
    simp [MonoidHom.comp_apply, hσ, hs]
  · intro x hx
    have hx' : ρ x ∈ r.ker := hx
    rw [hσ, hab s (MonoidHom.mem_ker.mpr hs) (ρ x) hx', mul_inv_cancel_right]

/-- An arbitrary finite tower of such quotients can be peeled off. -/
theorem tower (U : ℕ → Subgroup H) (σ : H → H)
    (hf : ∀ x y, f (x*y) = f x + f y) (he : ∀ x, f (σ x) = F (f x))
    (hinj : Function.Injective (fun v => F v - v))
    (n : ℕ) (hδ : ∀ i < n, ∀ x ∈ U i, delta σ x ∈ U (i+1))
    (hz : ∀ x ∈ U n, f x = 0) : ∀ x ∈ U 0, f x = 0 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    exact ih (fun i hi => hδ i (by omega))
      (fun x hx => step hf he hinj x (hz _ (hδ n (by omega) x hx)))

/-- Locate a last nonzero restriction of the additive map in the
filtration defined by the trace blocks. -/
theorem last_block (U : ℕ → Subgroup H) (n : ℕ)
    (hfirst : ∃ x ∈ U 0, f x ≠ 0) (hlast : ∀ x ∈ U n, f x = 0) :
    ∃ i < n, (∃ x ∈ U i, f x ≠ 0) ∧ (∀ x ∈ U (i+1), f x = 0) := by
  induction n with
  | zero =>
    obtain ⟨x,hx,h⟩ := hfirst
    exact (h (hlast x hx)).elim
  | succ n ih =>
    by_cases h : ∀ x ∈ U n, f x = 0
    · obtain ⟨i,hi,hp,hz⟩ := ih h
      exact ⟨i,by omega,hp,hz⟩
    · push Not at h
      exact ⟨n,by omega,h,hlast⟩

/-- Continuous descent to the image of a block projection. Compactness
of the source and Hausdorffness of the target imply the quotient property. -/
theorem block_factor [TopologicalSpace H] [CompactSpace H]
    [TopologicalSpace K] [T2Space K] [TopologicalSpace V] (π : H →* K)
    (hs : Function.Surjective π) (hc : Continuous π)
    (hf : ∀ x y, f (x*y) = f x + f y) (hfc : Continuous f) (hz : ∀ x ∈ π.ker, f x = 0) :
    ∃ g : K → V, Continuous g ∧ (∀ x y, g (x*y) = g x + g y) ∧ ∀ x, g (π x) = f x := by
  have hq := Topology.IsQuotientMap.of_surjective_continuous hs hc
  choose s h using hs
  have hg (x : H) : f (s (π x)) = f x := by
    apply sub_eq_zero.mp
    rw [← difference hf]
    exact hz _ (by simp [MonoidHom.mem_ker, h])
  refine ⟨fun y => f (s y), ?_, ?_, hg⟩
  · apply hq.continuous_iff.mpr
    exact (show (fun y => f (s y)) ∘ π = f from funext hg).symm ▸ hfc
  · intro x y
    have Hxy := hg (s x * s y)
    rwa [map_mul, h, h, hf] at Hxy

end Quotients

section Affine
variable {V : Type*} [AddCommGroup V] {p : ℕ} [Fact p.Prime]

/-- The second affine generator, with the indicated fixed point v. -/
def around (F : V →+ V) (v x : V) := F x + (v - F v)

theorem around_fixed (F : V →+ V) (v : V) : around F v v = v := by
  unfold around
  abel

theorem around_unique {F : V →+ V} (hinj : Function.Injective (fun v => F v - v))
    {v x : V} (h : around F v x = x) : x = v := by
  apply hinj
  change F x - x = F v - v
  calc
    _ = F x - around F v x := by rw [h]
    _ = _ := by unfold around; abel

theorem affine_power (F : V →+ V) (n : ℕ) (v x : V) :
    (around F v)^[n] x = (F : V → V)^[n] x + (v - (F : V → V)^[n] v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply', around, map_add, map_sub]
    abel

theorem affine_translation (F : V →+ V) (n : ℕ) (v : V) (G : V → V)
    (hG : Function.RightInverse G ((F : V → V)^[n])) :
    ∀ x, (around F v)^[n] (G x) = x + (v - (F : V → V)^[n] v) := by
  intro x
  rw [affine_power, hG x]

/-- Any commuting function fixes both marked points. No linearity of g
is needed in this part. -/
theorem central_fixed {F : V →+ V} {g : V → V} {v : V}
    (hinj : Function.Injective (fun v => F v - v))
    (hA : Function.Commute g F) (hB : Function.Commute g (around F v)) :
    g 0 = 0 ∧ g v = v := by
  constructor
  · apply hinj
    have h := hA 0
    rw [map_zero] at h
    simp only [← h, sub_self, map_zero]
  · apply around_unique hinj
    rw [← hB v, around_fixed]

/-- A closed additive submonoid of the p-adic integers containing z ≠ 0
contains the actual power p^valuation(z). -/
theorem padic_power {S : Set ℤ_[p]} (hc : IsClosed S) (h0 : 0 ∈ S)
    (ha : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S) {z : ℤ_[p]} (hne : z ≠ 0) (hz : z ∈ S) :
    (p:ℤ_[p])^z.valuation ∈ S := by
  have hm (a : ℤ_[p]) : a * z ∈ S := by
    refine PadicInt.denseRange_natCast.induction_on a
      (hc.preimage (continuous_id.mul continuous_const)) ?_
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact ha _ ih z hz
  let u := PadicInt.unitCoeff hne
  have h : z = (u : ℤ_[p]) * (p:ℤ_[p])^z.valuation := PadicInt.unitCoeff_spec hne
  have hx := hm (↑(u⁻¹) : ℤ_[p])
  rwa [h, ← mul_assoc, Units.inv_mul, one_mul] at hx

variable [TopologicalSpace V] [T2Space V]

/-- The central image is the identity, including the p-adic exponent
argument. P is the continuous one-parameter action z ↦ F^z. -/
theorem central_identity {F : V →+ V} {v t : V} {z : ℤ_[p]} (P : ℤ_[p] → V →+ V)
    (h0 : ∀ x, P 0 x = x) (ha : ∀ a b x, P (a+b) x = P a (P b x))
    (hc : Continuous fun a => P a v)
    (hpow : ∀ n : ℕ, P ((p:ℤ_[p])^n) v ≠ v)
    (hinj : Function.Injective (fun v => F v - v))
    (hA : Function.Commute (fun x => P z x + t) F)
    (hB : Function.Commute (fun x => P z x + t) (around F v)) :
    t = 0 ∧ z = 0 ∧ ∀ x, P z x + t = x := by
  obtain ⟨ht,hv⟩ := central_fixed hinj hA hB
  simp only [map_zero, zero_add] at ht
  rw [ht, add_zero] at hv
  have hz : z = 0 := by
    by_contra hne
    apply hpow z.valuation
    apply padic_power (S := {a | P a v = v}) (isClosed_eq hc continuous_const) (h0 v) _ hne hv
    intro x hx y hy
    change P x v = v at hx
    change P y v = v at hy
    change P (x+y) v = v
    rw [ha, hy, hx]
  exact ⟨ht,hz,fun x => by rw [ht,hz,h0,add_zero]⟩

end Affine

section Kernel
variable {H K W V : Type*} [Group H] [Group K] [Group W] [AddCommGroup V]
    [TopologicalSpace H] [CompactSpace H] [TopologicalSpace K] [T2Space K]
    [TopologicalSpace W] [TopologicalSpace V] [T2Space V] {p : ℕ} [Fact p.Prime]

/-- The affine representation of the central extension descends
continuously to the quotient. The action of W on V must be faithful. -/
theorem affine_descent (π : H →* K) (φ : H →* W)
    (hs : Function.Surjective π) (hc : Continuous π) (hφ : Continuous φ)
    (ρ : W →* Equiv.Perm V) (hfaith : Function.Injective ρ)
    (A B : H) (F : V →+ V) (v : V)
    (hA : ∀ x, ρ (φ A) x = F x) (hB : ∀ x, ρ (φ B) x = around F v x)
    (P : ℤ_[p] → V →+ V)
    (h0 : ∀ x, P 0 x = x) (ha : ∀ a b x, P (a+b) x = P a (P b x))
    (hp : Continuous fun a => P a v) (hpow : ∀ n : ℕ, P ((p:ℤ_[p])^n) v ≠ v)
    (hinj : Function.Injective (fun v => F v - v))
    (hcentral : ∀ k ∈ π.ker, ∀ x, k*x = x*k)
    (hform : ∀ k ∈ π.ker, ∃ z t, ∀ x, ρ (φ k) x = P z x + t) :
    ∃ ψ : K →* W, Continuous ψ ∧ ψ.comp π = φ := by
  have hker : π.ker ≤ φ.ker := by
    intro k hk
    obtain ⟨z,t,hkt⟩ := hform k hk
    have hcomm (a : H) (x : V) : P z (ρ (φ a) x) + t = ρ (φ a) (P z x + t) := by
      rw [← hkt, ← hkt, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
          ← map_mul, ← map_mul, ← map_mul, ← map_mul, hcentral k hk a]
    have hu : Function.Commute (fun x => P z x + t) F := fun x => by
      simpa only [hA] using hcomm A x
    have hw : Function.Commute (fun x => P z x + t) (around F v) := fun x => by
      simpa only [hB] using hcomm B x
    apply MonoidHom.mem_ker.mpr
    apply hfaith
    rw [map_one]
    ext x
    exact (hkt x).trans ((central_identity P h0 ha hp hpow hinj hu hw).2.2 x)
  let ψ := π.liftOfSurjective hs ⟨φ,hker⟩
  have he : ψ.comp π = φ :=
    π.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hs) ⟨φ,hker⟩
  refine ⟨ψ,?_,he⟩
  apply (Topology.IsQuotientMap.of_surjective_continuous hs hc).continuous_iff.mpr
  change Continuous (ψ.comp π)
  rwa [he]

end Kernel

section Differential
variable {R L V : Type*} [CommRing R] [AddCommGroup L] [AddCommGroup V]
    [Module R L] [Module R V]

/-- Put b = 4a² − 2. The cubic applies the quadratic factor to (T−1)x. -/
def cubic (b : R) (T : L → L) (x : L) : L :=
  T (T (T x - x)) - b • T (T x - x) + (T x - x)

/-- Transfer of the adjoint relation to the translation column, assuming
a linear differential intertwining the two operators. -/
theorem transfer (b : R) (T : L → L) (F : V → V) (d : L →ₗ[R] V)
    (he : ∀ x, d (T x) = F (d x)) (x : L) :
    d (cubic b T x) = cubic b F (d x) := by
  simp only [cubic, map_add, map_sub, map_smul, he]

/-- The algebraic endpoint of the affine obstruction. The hypothesis
on d x identifies the translation column of log φ(BⁿA⁻ⁿ). -/
theorem affine_obstruction (b : R) (T : L → L) (F : V →+ V) (d : L →ₗ[R] V)
    (he : ∀ x, d (T x) = F (d x)) {x : L} (hkill : cubic b T x = 0)
    (n : ℕ) (v : V) (htrans : d x = v - (F : V → V)^[n] v)
    (hpoly : Function.Injective (cubic b F))
    (hinj : Function.Injective (fun y => (F : V → V)^[n] y - y)) : v = 0 := by
  have hd : d x = 0 := by
    apply hpoly
    rw [← transfer b T F d he, hkill]
    simp [cubic]
  have h0 : (F : V → V)^[n] 0 = 0 := by
    clear hinj htrans
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have hv := sub_eq_zero.mp (htrans.symm.trans hd)
  apply hinj
  change (F : V → V)^[n] v - v = (F : V → V)^[n] 0 - 0
  rw [← hv, h0, sub_self, sub_self]

end Differential

section Division
variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
    {n : ℕ} {Q : M} {H : Subgroup G}

def shift (Q : M) (g : G) := g • Q - Q

theorem shift_torsion (hQ : ∀ g : G, g • (n • Q) = n • Q) (g : G) :
    n • shift Q g = 0 := by
  unfold shift
  have he : n • (g • Q) = g • (n • Q) := by
    clear hQ
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, succ_nsmul, ih, smul_add]
  rw [nsmul_sub, he, hQ, sub_self]

theorem shift_add (hQ : ∀ g : G, g • (n • Q) = n • Q)
    (ht : ∀ h ∈ H, ∀ T : M, n • T = 0 → h • T = T)
    (x : G) (hx : x ∈ H) (y : G) : shift Q (x*y) = shift Q x + shift Q y := by
  have he := ht x hx _ (shift_torsion hQ y)
  unfold shift at *
  rw [smul_sub] at he
  rw [mul_smul, ← he]
  abel

theorem shift_choice (ht : ∀ h ∈ H, ∀ T : M, n • T = 0 → h • T = T)
    {Q' : M} (he : n • Q' = n • Q) (x : G) (hx : x ∈ H) :
    shift Q' x = shift Q x := by
  have hh := ht x hx (Q'-Q) (by rw [nsmul_sub, he, sub_self])
  rw [smul_sub] at hh
  unfold shift
  rw [sub_eq_iff_eq_add.mp hh]
  abel

theorem shift_equivariant (hQ : ∀ g : G, g • (n • Q) = n • Q)
    (ht : ∀ h ∈ H, ∀ T : M, n • T = 0 → h • T = T)
    (g x : G) (hx : x ∈ H) : shift Q (g*x*g⁻¹) = g • shift Q x := by
  have he := ht x hx _ (shift_torsion hQ g⁻¹)
  unfold shift at *
  rw [smul_sub] at he
  have hh := congrArg (fun T => g • T) he
  simp only [smul_sub, smul_inv_smul] at hh
  rw [mul_smul, mul_smul, smul_sub]
  rw [sub_eq_iff_eq_add.mp hh]
  abel

/-- Bounded exponent on a further extension clears the descent error. -/
theorem exponent_descent (hQ : ∀ g : G, g • (n • Q) = n • Q)
    (ht : ∀ h ∈ H, ∀ T : M, n • T = 0 → h • T = T)
    (e : ℕ) (hexp : ∀ x ∈ H, x^e = 1) (x : G) (hx : x ∈ H) :
    x • (e • Q) = e • Q := by
  have he (j : ℕ) : shift Q (x^j) = j • shift Q x := by
    induction j with
    | zero => simp [shift]
    | succ j ih =>
      rw [pow_succ', shift_add hQ ht x hx, ih, succ_nsmul, add_comm]
  have hh := he e
  rw [hexp x hx, shift, one_smul, sub_self, shift, nsmul_sub] at hh
  have hs : x • (e • Q) = e • (x • Q) := by
    clear hh he hexp
    induction e with
    | zero => simp
    | succ e ih => rw [succ_nsmul, succ_nsmul, smul_add, ih]
  rw [hs]
  exact sub_eq_zero.mp hh.symm

end Division

section Saturation

/-- A primitive coefficient forces the full prime power into the
saturation multiplier, including for signed coefficients. -/
theorem primitive_dvd {p n c : ℕ} (hp : p.Prime) {a : ℤ}
    (hu : ¬(p:ℤ) ∣ a) (hd : (p:ℤ)^n ∣ (c:ℤ)*a) : p^n ∣ c := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hu
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul,
      Int.natAbs_natCast, mul_comm] at hd
  exact ((hp.coprime_iff_not_dvd.mpr hu).pow_left n).dvd_of_dvd_mul_left hd

/-- The inverse-limit contradiction in the saturation argument. S n
collects candidate coefficient vectors at level n. The hypothesis hbase
encodes the arithmetic descent of a single compatible vector. -/
theorem saturation_bound {X : Type*} [TopologicalSpace X] {p c : ℕ}
    (hp : p.Prime) (hc : 0 < c) (S : ℕ → Set X) (hS : ∀ i, S (i+1) ⊆ S i)
    (hcompact : IsCompact (S 0)) (hclosed : ∀ i, IsClosed (S i))
    (hbase : ∀ x ∈ ⋂ i, S i, ∀ n : ℕ, ∃ a : ℤ, ¬(p:ℤ) ∣ a ∧ (p:ℤ)^n ∣ (c:ℤ)*a) :
    ∃ n, S n = ∅ := by
  by_contra! hn
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    hS hn hcompact hclosed
  obtain ⟨a,hu,hd⟩ := hbase x hx c
  have he := Nat.le_of_dvd hc (primitive_dvd hp hu hd)
  exact (Nat.lt_two_pow_self (n := c)).not_ge ((Nat.pow_le_pow_left hp.two_le c).trans he)

end Saturation
end Separation
