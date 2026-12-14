import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Finiteness

/-!
Non-linearly sofic groups, Lean 4.24.0 and mathlib v4.24.0.
See the README for the statements, conventions, and external hypothesis.
-/

/-! ## Sofic.Projection -/

/-! Orthogonal projections and the real part of the trace in finite dimension. -/
noncomputable section
namespace Sofic.Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →ₗ[ℂ] E
def tr : Op E →+ ℝ := Complex.reAddGroupHom.comp (LinearMap.trace ℂ E).toAddMonoidHom
def hs (x : Op E) := tr (star x * x)
def P (e : Op E) : Op E := (LinearMap.range e).starProjection.toLinearMap

omit [FiniteDimensional ℂ E] in
theorem cyc (a b : Op E) : tr (a*b) = tr (b*a) :=
  congrArg Complex.re (LinearMap.trace_mul_comm ℂ a b)

theorem hs_nonneg (x : Op E) : 0 ≤ hs x := by
  change 0 ≤ (LinearMap.trace ℂ E (star x * x)).re
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ E), Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Module.End.mul_apply, LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right]
  exact inner_self_nonneg (𝕜 := ℂ)

@[simp] theorem starP (e : Op E) : star (P e) = P e :=
  ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mp (LinearMap.range e).starProjection_isSymmetric)

@[simp] theorem Pe (e : Op E) : P e * e = e := by
  apply LinearMap.ext
  intro x
  exact Submodule.starProjection_eq_self_iff.mpr (show e x ∈ LinearMap.range e from ⟨x, rfl⟩)

theorem absorb {e f : Op E} (h : e*f=f) : e * P f = P f := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,hy⟩ := (LinearMap.range f).starProjection_apply_mem x
  change f y = P f x at hy
  rw [Module.End.mul_apply, ← hy, ← Module.End.mul_apply, h]

@[simp] theorem PP (e : Op E) : P e * P e = P e := absorb (Pe e)

theorem P_le {e f : Op E} (h : e*f=f) : P e * P f = P f := by
  calc
    _ = P e * (e * P f) := by rw [absorb h]
    _ = P f := by rw [← mul_assoc, Pe, absorb h]

theorem P_ge {e f : Op E} (h : e*f=f) : P f * P e = P f := by
  simpa only [star_mul, starP] using congrArg star (P_le h)

theorem trP {e : Op E} (he : e*e=e) : tr (P e) = tr e :=
  calc
    _ = tr (e * P e) := by rw [absorb he]
    _ = _ := by rw [cyc, Pe]

theorem hs_star (x : Op E) : hs (star x) = hs x := by
  rw [hs, star_star, cyc, hs]

theorem hs_left (e x : Op E) : hs (P e * x) ≤ hs x := by
  have h := hs_nonneg (x - P e * x)
  simp only [hs, star_sub, star_mul, starP, sub_mul, mul_sub, mul_assoc,
    ← mul_assoc (P e) (P e), PP, map_sub] at h ⊢
  linarith

theorem hs_right (e x : Op E) : hs (x * P e) ≤ hs x := by
  rw [← hs_star (x * P e), star_mul, starP, ← hs_star x]
  exact hs_left _ _

theorem cross (a b : Op E) : hs (P b * P a) = tr (P a * P b) := by
  rw [hs, star_mul, starP, starP, ← mul_assoc, mul_assoc (P a), PP,
    cyc _ (P a), ← mul_assoc, PP]

theorem hs_three (x y z : Op E) :
    hs (x-y-z) ≤ 3 * (hs x + hs y + hs z) := by
  have h₁ := hs_nonneg (x+y)
  have h₂ := hs_nonneg (x+z)
  have h₃ := hs_nonneg (y-z)
  simp only [hs, star_add, star_sub, add_mul, sub_mul, mul_add, mul_sub,
    map_add, map_sub] at h₁ h₂ h₃ ⊢
  linarith

end Sofic.Hilbert
end

/-! ## Sofic.Triple -/

/-! The three-subspace estimate in Lemma 2. We use algebraic idempotents
for the summands, and their orthogonal range projections for the trace. -/
noncomputable section
namespace Sofic.Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def cost (a b c : Op E) : ℝ :=
  tr (P (a+b) * P (a+c)) + tr (P (a+b) * P (b+c)) +
  tr (P (a+c) * P (b+c)) - (tr a + tr b + tr c)

theorem onePair (a b c : Op E)
    (aa : a*a=a) (bb : b*b=b) (cc : c*c=c)
    (ab : a*b=0) (ba : b*a=0) (ac : a*c=0) (ca : c*a=0) (bc : b*c=0) (cb : c*b=0) :
    tr (P a * P b) ≤ 2 * cost a b c := by
  let Z := P (a+b) + P (a+c) + P (b+c) - P (a+b+c) - P (a+b+c)
  have Zpa : Z * P a = P (b+c) * P a := by
    have x := P_le (show (a+b)*a=a by simp [add_mul, aa, ba])
    have y := P_le (show (a+c)*a=a by simp [add_mul, aa, ca])
    have t := P_le (show (a+b+c)*a=a by simp [add_mul, aa, ba, ca])
    simp only [Z, sub_mul, add_mul, x, y, t]
    abel
  have BZ : P b * (Z * P a) = P b * P a := by
    rw [Zpa, ← mul_assoc, P_ge (show (b+c)*b=b by simp [add_mul, bb, cb])]
  have xyz : hs Z = 2 * cost a b c := by
    have ex : (a+b)*(a+b)=a+b := by simp [add_mul, mul_add, aa, bb, ab, ba]
    have ey : (a+c)*(a+c)=a+c := by simp [add_mul, mul_add, aa, cc, ac, ca]
    have ez : (b+c)*(b+c)=b+c := by simp [add_mul, mul_add, bb, cc, bc, cb]
    have et : (a+b+c)*(a+b+c)=a+b+c := by
      simp [add_mul, mul_add, aa, bb, cc, ab, ba, ac, ca, bc, cb]
    have tx : (a+b+c)*(a+b)=a+b := by simp [add_mul, mul_add, aa, bb, ab, ba, ca, cb]
    have ty : (a+b+c)*(a+c)=a+c := by simp [add_mul, mul_add, aa, cc, ac, ca, ba, bc]
    have tz : (a+b+c)*(b+c)=b+c := by simp [add_mul, mul_add, bb, cc, bc, cb, ab, ac]
    simp only [Z, hs, star_add, star_sub, starP, add_mul, mul_add, sub_mul, mul_sub,
      PP, P_le tx, P_le ty, P_le tz, P_ge tx, P_ge ty, P_ge tz, map_add, map_sub,
      trP et, trP ex, trP ey, trP ez, cost]
    linarith only [cyc (P (a+b)) (P (a+c)), cyc (P (a+b)) (P (b+c)),
      cyc (P (a+c)) (P (b+c))]
  rw [← cross, ← BZ, ← xyz]
  exact (hs_left _ _).trans (hs_right _ _)

theorem triBound (a b c : Op E)
    (aa : a*a=a) (bb : b*b=b) (cc : c*c=c)
    (ab : a*b=0) (ba : b*a=0) (ac : a*c=0) (ca : c*a=0) (bc : b*c=0) (cb : c*b=0) :
    tr (P a * P b) + tr (P a * P c) + tr (P b * P c) ≤ 6 * cost a b c := by
  have ab' := onePair a b c aa bb cc ab ba ac ca bc cb
  have ac' := onePair a c b aa cc bb ac ca ab ba cb bc
  have bc' := onePair b c a bb cc aa bc cb ba ab ca ac
  unfold cost at *
  rw [add_comm c b] at ac'
  rw [add_comm b a, add_comm c a] at bc'
  linarith only [ab', ac', bc', cyc (P (a+b)) (P (a+c)), cyc (P (a+b)) (P (b+c)),
    cyc (P (a+c)) (P (b+c))]

def residual (a b : Op E) := P a + P b - P (a+b)

theorem residual_hs (a b : Op E) (aa : a*a=a) (bb : b*b=b) (ab : a*b=0) (ba : b*a=0) :
    hs (residual a b) = 2 * tr (P a * P b) := by
  have ex : (a+b)*(a+b)=a+b := by simp [add_mul, mul_add, aa, bb, ab, ba]
  have x : (a+b)*a=a := by simp [add_mul, aa, ba]
  have y : (a+b)*b=b := by simp [add_mul, ab, bb]
  simp only [residual, hs, star_add, star_sub, starP, add_mul, mul_add, sub_mul, mul_sub,
    PP, P_le x, P_le y, P_ge x, P_ge y, map_add, map_sub, trP ex, trP aa, trP bb]
  linarith only [cyc (P a) (P b)]

end Sofic.Hilbert
end

/-! ## Sofic.Four -/

/-! The four-summand estimate. No summand is required to be nonzero. -/
noncomputable section
namespace Sofic.Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def defect (a b : Op E) := P a + P b - 1
def gap (x y z : Op E) := tr (x*y) + tr (x*z) + tr (y*z)

set_option maxHeartbeats 1500000 in
theorem four (a b c d : Op E) (sum : a+b+c+d=1)
    (aa : a*a=a) (bb : b*b=b) (cc : c*c=c) (dd : d*d=d)
    (ab : a*b=0) (ba : b*a=0) (ac : a*c=0) (ca : c*a=0) (ad : a*d=0) (da : d*a=0)
    (bc : b*c=0) (cb : c*b=0) (bd : b*d=0) (db : d*b=0) (cd : c*d=0) (dc : d*c=0) :
    let X := defect (a+b) (c+d)
    let Y := defect (a+c) (b+d)
    let Z := defect (a+d) (b+c)
    hs X + hs Y + hs Z ≤ 72 * gap X Y Z := by
  intro X Y Z
  let D := P a + P b + P c + P d - 1
  let B := tr (P a * P b) +
    tr (P a * P c) +
    tr (P a * P d) +
    tr (P b * P c) +
    tr (P b * P d) +
    tr (P c * P d)
  have s := congrArg (tr (E := E)) sum
  simp only [map_add] at s
  have sq : hs D = 2 * B := by
    simp only [D, B, hs, star_sub, star_add, starP, star_one, add_mul, sub_mul, mul_add, mul_sub,
      mul_one, one_mul, PP, map_add, map_sub, trP aa, trP bb, trP cc, trP dd]
    linarith only [s, cyc (P a) (P b),
      cyc (P a) (P c),
      cyc (P a) (P d),
      cyc (P b) (P c),
      cyc (P b) (P d),
      cyc (P c) (P d)]
  have sumCost : gap X Y Z = cost a b c + cost a b d + cost a c d + cost b c d := by
    simp only [gap, X, Y, Z, defect, cost, add_mul, mul_add, sub_mul, mul_sub,
      one_mul, mul_one, map_add, map_sub]
    rw [trP (show (a+b)*(a+b)=a+b by simp [add_mul, mul_add, aa, bb, ab, ba])]
    rw [trP (show (a+c)*(a+c)=a+c by simp [add_mul, mul_add, aa, cc, ac, ca])]
    rw [trP (show (a+d)*(a+d)=a+d by simp [add_mul, mul_add, aa, dd, ad, da])]
    rw [trP (show (b+c)*(b+c)=b+c by simp [add_mul, mul_add, bb, cc, bc, cb])]
    rw [trP (show (b+d)*(b+d)=b+d by simp [add_mul, mul_add, bb, dd, bd, db])]
    rw [trP (show (c+d)*(c+d)=c+d by simp [add_mul, mul_add, cc, dd, cd, dc])]
    simp only [map_add]
    linarith only [s, cyc (P (a+b)) (P (a+c)),
      cyc (P (a+b)) (P (b+d)),
      cyc (P (c+d)) (P (a+c)),
      cyc (P (c+d)) (P (b+d)),
      cyc (P (a+b)) (P (a+d)),
      cyc (P (a+b)) (P (b+c)),
      cyc (P (c+d)) (P (a+d)),
      cyc (P (c+d)) (P (b+c)),
      cyc (P (a+c)) (P (a+d)),
      cyc (P (a+c)) (P (b+c)),
      cyc (P (b+d)) (P (a+d)),
      cyc (P (b+d)) (P (b+c))]
  have tabc := triBound a b c aa bb cc ab ba ac ca bc cb
  have tabd := triBound a b d aa bb dd ab ba ad da bd db
  have tacd := triBound a c d aa cc dd ac ca ad da cd dc
  have tbcd := triBound b c d bb cc dd bc cb bd db cd dc
  have bound : 2 * B ≤ 6 * gap X Y Z := by
    unfold B
    linarith only [sumCost, tabc, tabd, tacd, tbcd]
  have rab := residual_hs a b aa bb ab ba
  have rac := residual_hs a c aa cc ac ca
  have rad := residual_hs a d aa dd ad da
  have rbc := residual_hs b c bb cc bc cb
  have rbd := residual_hs b d bb dd bd db
  have rcd := residual_hs c d cc dd cd dc
  have h0 := hs_three D (residual a b) (residual c d)
  rw [show D - residual a b - residual c d = X by
        unfold D residual X defect; abel, sq, rab, rcd] at h0
  have h1 := hs_three D (residual a c) (residual b d)
  rw [show D - residual a c - residual b d = Y by
        unfold D residual Y defect; abel, sq, rac, rbd] at h1
  have h2 := hs_three D (residual a d) (residual b c)
  rw [show D - residual a d - residual b c = Z by
        unfold D residual Z defect; abel, sq, rad, rbc] at h2
  unfold B at h0 h1 h2 bound
  linarith only [h0, h1, h2, bound]

end Sofic.Hilbert
end

/-! ## Sofic.Involutions -/

/-! Lemma 2, for arbitrary endomorphisms of a finite dimensional complex
inner product space. hs is the square of the unnormalized Hilbert--Schmidt norm. -/
noncomputable section
namespace Sofic.Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def plus (A : Op E) := (2⁻¹ : ℂ) • (1 + A)

theorem plus_idem (A : Op E) (h : A*A=1) : plus A * plus A = plus A := by
  simp only [plus, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_one, one_mul, h]
  module

theorem plus_neg (A : Op E) : plus (-A) = 1 - plus A := by
  unfold plus
  module

theorem plus_comm (A B : Op E) (h : A*B=B*A) : Commute (plus A) (plus B) := by
  unfold Commute SemiconjBy
  simp only [plus, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_one, one_mul, h]
  module

theorem plus_prod (A B : Op E) :
    plus A * plus B + (1-plus A)*(1-plus B) = plus (A*B) := by
  simp only [plus, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    add_mul, mul_add, one_mul, mul_one]
  module

theorem plus_range (A : Op E) (h : A*A=1) :
    LinearMap.range (plus A) = LinearMap.ker (A-1) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    have H : (A-1) * plus A = 0 := by
      simp only [plus, mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, h]
      simp
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, H]
    rfl
  · intro v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, Module.End.one_apply] at hv
    refine ⟨v, ?_⟩
    simp only [plus, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, hv]
    module

variable [FiniteDimensional ℂ E]

/-- D(A) is the sum of the two orthogonal eigenspace projections minus the identity. -/
def D (A : Op E) : Op E :=
  (LinearMap.ker (A-1)).starProjection.toLinearMap +
  (LinearMap.ker (A+1)).starProjection.toLinearMap - 1

theorem D_eq (A : Op E) (h : A*A=1) : D A = defect (plus A) (1-plus A) := by
  have H := plus_range (-A) (by simpa using h)
  rw [plus_neg, show -A - 1 = -(A+1) by abel] at H
  have kn : LinearMap.ker (-(A+1)) = LinearMap.ker (A+1) := by
    ext x; simp only [LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero]
  rw [kn] at H
  unfold D defect P
  exact congrArg₂ (fun U V : Submodule ℂ E => U.starProjection.toLinearMap +
    V.starProjection.toLinearMap - 1) (plus_range A h).symm H.symm


omit [FiniteDimensional ℂ E] in
theorem grid (a b c d : Op E) (h : Commute b c) :
    a*b*(c*d) = a*c*(b*d) := by rw [mul_assoc, h.left_comm, mul_assoc]

/-- Lemma 2, inequality (2), with no assumption that A or B is unitary. -/
theorem lemma2 (A B : Op E) (ha : A*A=1) (hb : B*B=1) (hc : A*B=B*A) :
    hs (D A) + hs (D B) + hs (D (A*B)) ≤
      72 * (tr (D A * D B) + tr (D A * D (A*B)) + tr (D B * D (A*B))) := by
  let e := plus A
  let f := plus B
  have ee : e * e = e := plus_idem _ ha
  have ff : f * f = f := plus_idem _ hb
  have ee' : (1-e)*(1-e) = 1-e := by rw [sub_mul, one_mul, mul_sub, mul_one, ee]; abel
  have ff' : (1-f)*(1-f) = 1-f := by rw [sub_mul, one_mul, mul_sub, mul_one, ff]; abel
  have ez : e * (1-e) = 0 := by rw [mul_sub, mul_one, ee, sub_self]
  have ze : (1-e) * e = 0 := by rw [sub_mul, one_mul, ee, sub_self]
  have fz : f * (1-f) = 0 := by rw [mul_sub, mul_one, ff, sub_self]
  have zf : (1-f) * f = 0 := by rw [sub_mul, one_mul, ff, sub_self]
  have fe : Commute f e := (plus_comm _ _ hc).symm
  have fe' : Commute f (1-e) := (Commute.one_right f).sub_right fe
  have f'e : Commute (1-f) e := (Commute.one_left e).sub_left fe
  have f'e' : Commute (1-f) (1-e) := (Commute.one_left _).sub_left fe'
  have sum : e*f + e*(1-f) + (1-e)*f + (1-e)*(1-f) = 1 := by noncomm_ring
  have F : hs (defect (e*f + e*(1-f)) ((1-e)*f + (1-e)*(1-f))) +
      hs (defect (e*f + (1-e)*f) (e*(1-f) + (1-e)*(1-f))) +
      hs (defect (e*f + (1-e)*(1-f)) (e*(1-f) + (1-e)*f)) ≤
      72 * gap (defect (e*f + e*(1-f)) ((1-e)*f + (1-e)*(1-f)))
        (defect (e*f + (1-e)*f) (e*(1-f) + (1-e)*(1-f)))
        (defect (e*f + (1-e)*(1-f)) (e*(1-f) + (1-e)*f)) := by
    apply four _ _ _ _ sum
    all_goals
      first | rw [grid _ _ _ _ fe] | rw [grid _ _ _ _ fe'] |
              rw [grid _ _ _ _ f'e] | rw [grid _ _ _ _ f'e']
    all_goals simp only [ee, ff, ee', ff', ez, ze, fz, zf, zero_mul, mul_zero]
  have ab : A*B*(A*B) = 1 := by
    rw [grid _ _ _ _ (show Commute B A from hc.symm), ha, hb, one_mul]
  have s₁ : e*f + e*(1-f) = e := by noncomm_ring
  have s₂ : (1-e)*f + (1-e)*(1-f) = 1-e := by noncomm_ring
  have s₃ : e*f + (1-e)*f = f := by noncomm_ring
  have s₄ : e*(1-f) + (1-e)*(1-f) = 1-f := by noncomm_ring
  have s₅ : e*f + (1-e)*(1-f) = plus (A*B) := plus_prod A B
  have s₆ : e*(1-f) + (1-e)*f = 1-plus (A*B) := by rw [← s₅]; noncomm_ring
  rw [D_eq A ha, D_eq B hb, D_eq (A*B) ab]
  rw [s₁, s₂, s₃, s₄, s₅, s₆] at F
  exact F

end Sofic.Hilbert
end

/-! ## Sofic.Correction -/

/-! Exact correction on common kernels and control of projection defects. -/
noncomputable section
namespace Sofic.Hilbert
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def proj (U : Submodule ℂ E) : Op E := U.starProjection.toLinearMap

theorem proj_mem (U : Submodule ℂ E) (x : E) : proj U x ∈ U :=
  U.starProjection_apply_mem x

theorem proj_fix {U : Submodule ℂ E} {x : E} (h : x ∈ U) : proj U x = x :=
  Submodule.starProjection_eq_self_iff.mpr h

theorem proj_le {U V : Submodule ℂ E} (h : V ≤ U) : proj U * proj V = proj V := by
  apply LinearMap.ext
  intro x
  exact proj_fix (h (proj_mem V x))

@[simp] theorem star_proj (U : Submodule ℂ E) : star (proj U) = proj U :=
  (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp U.starProjection_isSymmetric

@[simp] theorem proj_sq (U : Submodule ℂ E) : proj U * proj U = proj U :=
  proj_le le_rfl

theorem trace_proj (U : Submodule ℂ E) : tr (proj U) = (finrank ℂ U : ℝ) := by
  let p := U.orthogonalProjection.toLinearMap
  have H : p.comp U.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact U.orthogonalProjection_mem_subspace_eq_self x
  change (LinearMap.trace ℂ E (U.subtype.comp p)).re = _
  rw [LinearMap.trace_comp_comm', H, LinearMap.trace_id]
  simp

theorem overlap (U V : Submodule ℂ E) :
    (finrank ℂ (U ⊓ V : Submodule ℂ E) : ℝ) ≤ tr (proj U * proj V) := by
  let W := U ⊓ V
  have wu := proj_le (show W ≤ U from inf_le_left)
  have wv := proj_le (show W ≤ V from inf_le_right)
  have g : proj W * proj U = proj W := by
    simpa only [star_mul, star_proj] using congrArg star wu
  have k : proj W * proj V = proj W := by
    simpa only [star_mul, star_proj] using congrArg star wv
  have t := hs_nonneg (proj V * proj U - proj W)
  simp only [hs, star_sub, star_mul, star_proj, sub_mul, mul_sub, mul_assoc,
    ← mul_assoc (proj V) (proj V), proj_sq, wu, wv, g, k,
    ← mul_assoc (proj W) (proj V), map_sub] at t
  rw [cyc (proj U) (proj V * proj U), mul_assoc, proj_sq, cyc (proj V) (proj U)] at t
  rw [← trace_proj]
  change tr (proj W) ≤ _
  linarith

theorem dist_proj (U V : Submodule ℂ E) :
    hs (proj U - proj V) ≤ (finrank ℂ U : ℝ) + finrank ℂ V -
      2 * finrank ℂ (U ⊓ V : Submodule ℂ E) := by
  simp only [hs, star_sub, star_proj, sub_mul, mul_sub, proj_sq, map_sub, trace_proj]
  linarith only [overlap U V, cyc (proj U) (proj V)]

def rankR (x : Op E) : ℝ := finrank ℂ (LinearMap.range x)

theorem codim {U V : Submodule ℂ E} {A : Op E}
    (h : ∀ x ∈ U, A x = 0 → x ∈ V) :
    (finrank ℂ U : ℝ) ≤ finrank ℂ (U ⊓ V : Submodule ℂ E) + rankR A := by
  have sub : U ⊓ LinearMap.ker A ≤ U ⊓ V :=
    fun x hx => ⟨hx.1, h x hx.1 hx.2⟩
  have m := Submodule.finrank_mono sub
  have n := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker A)
  have k := LinearMap.finrank_range_add_finrank_ker A
  have j := Submodule.finrank_le (U ⊔ LinearMap.ker A)
  have c : finrank ℂ U ≤ finrank ℂ (U ⊓ V : Submodule ℂ E) + finrank ℂ (LinearMap.range A) := by
    omega
  unfold rankR
  exact_mod_cast c

theorem ker_dist (A B T : Op E) (h : ∀ x, T x = 0 → A x = B x) :
    hs (proj (LinearMap.ker A) - proj (LinearMap.ker B)) ≤ 2 * rankR T := by
  have m := codim (U := LinearMap.ker A) (V := LinearMap.ker B) (A := T)
    (fun x ha hx => show B x = 0 from (h x hx).symm.trans ha)
  have n := codim (U := LinearMap.ker B) (V := LinearMap.ker A) (A := T)
    (fun x hb hx => show A x = 0 from (h x hx).trans hb)
  rw [inf_comm] at n
  linarith only [dist_proj (LinearMap.ker A) (LinearMap.ker B), m, n]

theorem defect_dist (A B : Op E) : hs (D A - D B) ≤ 12 * rankR (A-B) := by
  have u := ker_dist (A-1) (B-1) (A-B) (by
    intro x hx; simp only [LinearMap.sub_apply, sub_eq_zero] at hx; simp [hx])
  have v := ker_dist (B+1) (A+1) (A-B) (by
    intro x hx; simp only [LinearMap.sub_apply, sub_eq_zero] at hx; simp [hx])
  let X := proj (LinearMap.ker (A-1)) - proj (LinearMap.ker (B-1))
  let Y := proj (LinearMap.ker (B+1)) - proj (LinearMap.ker (A+1))
  have eq : D A - D B = X - Y - 0 := by unfold D X Y proj; abel
  rw [eq]
  apply (hs_three X Y 0).trans
  rw [show hs (0 : Op E) = 0 by simp [hs]]
  unfold X Y
  linarith only [u,v]

theorem rank_control {x y : Op E} (h : ∀ a, y a = 0 → x a = 0) : rankR x ≤ rankR y := by
  have H := Submodule.finrank_mono (show LinearMap.ker y ≤ LinearMap.ker x from fun a ha => h a ha)
  have xk := LinearMap.finrank_range_add_finrank_ker x
  have yk := LinearMap.finrank_range_add_finrank_ker y
  have C : finrank ℂ (LinearMap.range x) ≤ finrank ℂ (LinearMap.range y) := by omega
  unfold rankR
  exact_mod_cast C

theorem rank_triangle (A B C : Op E) :
    rankR (A-C) ≤ rankR (A-B) + rankR (B-C) := by
  have H := codim (U := LinearMap.ker (A-B)) (V := LinearMap.ker (A-C)) (A := B-C) (by
    intro x hx hy
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hx hy ⊢
    exact hx.trans hy)
  have H' : (finrank ℂ (LinearMap.ker (A-B) ⊓ LinearMap.ker (A-C) : Submodule ℂ E) : ℝ)
      ≤ finrank ℂ (LinearMap.ker (A-C)) := by
    exact_mod_cast Submodule.finrank_mono (show LinearMap.ker (A-B) ⊓ LinearMap.ker (A-C)
      ≤ LinearMap.ker (A-C) from inf_le_right)
  have dim (T : Op E) : rankR T + finrank ℂ (LinearMap.ker T) = (finrank ℂ E : ℝ) := by
    unfold rankR
    exact_mod_cast LinearMap.finrank_range_add_finrank_ker T
  linarith only [H, H', dim (A-B), dim (A-C)]

/-- Keep T on the kernel of L and use the identity on the orthogonal complement. -/
def repair (L T : Op E) := T * proj (LinearMap.ker L) + (1 - proj (LinearMap.ker L))

theorem repair_rank (L T : Op E) : rankR (repair L T - T) ≤ rankR L := by
  apply rank_control
  intro x hx
  have f := proj_fix (show x ∈ LinearMap.ker L from hx)
  simp [repair, Module.End.mul_apply, f]

theorem repair_mul {L A : Op E} (h : ∀ x, L x = 0 → L (A x) = 0) (B : Op E) :
    repair L B * repair L A = repair L (B*A) := by
  let Q := proj (LinearMap.ker L)
  have fix : Q*(A*Q) = A*Q := by
    apply LinearMap.ext
    intro x
    exact proj_fix (show A (Q x) ∈ LinearMap.ker L from h _ (proj_mem (LinearMap.ker L) x))
  have qq : Q*Q=Q := proj_sq _
  change (B*Q+(1-Q))*(A*Q+(1-Q)) = B*A*Q+(1-Q)
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, fix, qq]
  abel

theorem repair_sq (L T : Op E) (h : ∀ x, L x = 0 → L (T x) = 0)
    (h₂ : ∀ x, L x = 0 → T (T x) = x) : repair L T * repair L T = 1 := by
  rw [repair_mul h]
  have K : T*T*proj (LinearMap.ker L) = proj (LinearMap.ker L) := by
    apply LinearMap.ext
    intro x
    exact h₂ _ (proj_mem (LinearMap.ker L) x)
  rw [repair, K]
  abel

theorem repair_involution (T : Op E) :
    ∃ B : Op E, B*B=1 ∧ rankR (B-T) ≤ rankR (T*T-1) := by
  refine ⟨repair (T*T-1) T, repair_sq _ _ ?_ ?_, repair_rank _ _⟩
  · intro x hx
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, sub_eq_zero] at *
    rw [hx]
  · intro x hx
    simpa only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, sub_eq_zero] using hx

theorem repair_triple (A B C : Op E) (ha : A*A=1) (hb : B*B=1) :
    let r := rankR (A*B-B*A)
    ∃ X Y : Op E, X*X=1 ∧ Y*Y=1 ∧ X*Y=Y*X ∧
      rankR (X-A) ≤ r ∧ rankR (Y-B) ≤ r ∧ rankR (X*Y-C) ≤ r + rankR (A*B-C) := by
  let L := A*B-B*A
  have a : ∀ x, L x = 0 → L (A x) = 0 := by
    intro x hx
    have H : L*A = -(A*L) := by
      unfold L
      rw [sub_mul, mul_sub, mul_assoc B A A, ha, ← mul_assoc A A B, ha]
      simp [mul_assoc]
    rw [← Module.End.mul_apply, H, LinearMap.neg_apply, Module.End.mul_apply, hx, map_zero, neg_zero]
  have b : ∀ x, L x = 0 → L (B x) = 0 := by
    intro x hx
    have H : L*B = -(B*L) := by
      unfold L
      rw [sub_mul, mul_sub, mul_assoc A B B, hb, ← mul_assoc B B A, hb]
      simp [mul_assoc]
    rw [← Module.End.mul_apply, H, LinearMap.neg_apply, Module.End.mul_apply, hx, map_zero, neg_zero]
  refine ⟨repair L A, repair L B, repair_sq _ _ a ?_, repair_sq _ _ b ?_,
    ?_, repair_rank _ _, repair_rank _ _, ?_⟩
  · intro x _; rw [← Module.End.mul_apply, ha, Module.End.one_apply]
  · intro x _; rw [← Module.End.mul_apply, hb, Module.End.one_apply]
  · rw [repair_mul b, repair_mul a]
    unfold repair
    congr 1
    apply LinearMap.ext
    intro x
    have hx : (A*B-B*A) (proj (LinearMap.ker L) x) = 0 := proj_mem (LinearMap.ker L) x
    exact sub_eq_zero.mp hx
  · rw [repair_mul b]
    exact (rank_triangle (repair L (A*B)) (A*B) C).trans (add_le_add (repair_rank L (A*B)) le_rfl)

end Sofic.Hilbert
end

/-! ## Sofic.Averaging -/

/-! The finite averaging step in Proposition 4. We retain the total
error in the triple estimate and the nonzero mean of the matrices. -/
noncomputable section
namespace Sofic
variable {Ω S : Type*} [Fintype Ω]

def avg (p f : Ω → ℝ) : ℝ := ∑ i, p i * f i

@[simp] theorem avg_add (p f g : Ω → ℝ) :
    avg p (fun i => f i + g i) = avg p f + avg p g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

@[simp] theorem avg_sub (p f g : Ω → ℝ) :
    avg p (fun i => f i - g i) = avg p f - avg p g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_sum {I : Type*} [Fintype I] (p : Ω → ℝ) (f : I → Ω → ℝ) :
    avg p (fun i => ∑ j, f j i) = ∑ j, avg p (f j) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avg_scale (p : Ω → ℝ) (a : ℝ) (f : Ω → ℝ) :
    avg p (fun i => a * f i) = a * avg p f := by
  simp only [avg, Finset.mul_sum, mul_left_comm a]

theorem avg_const (p : Ω → ℝ) (h : ∑ i, p i = 1) (a : ℝ) :
    avg p (fun _ => a) = a := by rw [avg, ← Finset.sum_mul, h, one_mul]

theorem avg_mono {p f g : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ∀ i, f i ≤ g i) :
    avg p f ≤ avg p g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)

def Mixing (p : Ω → ℝ) (s t : Ω → S) :=
  ∀ f : S → ℝ, avg p (fun i => f (s i)) = 0 →
    avg p (fun i => f (s i) * f (t i)) ≤
      (1/100 : ℝ) * avg p (fun i => f (s i) * f (s i))

theorem uncenter {p : Ω → ℝ} {s t : Ω → S} (mass : ∑ i, p i = 1)
    (same : ∀ f : S → ℝ, avg p (fun i => f (t i)) = avg p (fun i => f (s i)))
    (mix : Mixing p s t) (f : S → ℝ) :
    avg p (fun i => f (s i) * f (t i)) ≤
      (1/100 : ℝ) * avg p (fun i => f (s i) * f (s i)) +
      avg p (fun i => f (s i)) * avg p (fun i => f (s i)) := by
  let m := avg p (fun i => f (s i))
  have hm : avg p (fun i => f (s i)) = m := rfl
  have H := mix (fun j => f j - m) (by rw [avg_sub, avg_const p mass, hm, sub_self])
  have expand (x y : ℝ) : (x-m)*(y-m) = x*y - m*x - m*y + m*m := by ring
  simp only [expand, avg_add, avg_sub, avg_const p mass, avg_scale p m, same f, hm] at H
  rw [hm]
  linarith only [H, mul_self_nonneg m]

namespace Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {I : Type*} [Fintype I]

def entry (b : OrthonormalBasis I ℂ E) (i j : I) (x : Op E) : ℂ :=
  inner ℂ (b j) (x (b i))

theorem gram (b : OrthonormalBasis I ℂ E) (x y : Op E) :
    tr (star x * y) =
      ∑ i, ∑ j, ((entry b i j x).re * (entry b i j y).re +
                 (entry b i j x).im * (entry b i j y).im) := by
  change (LinearMap.trace ℂ E (star x * y)).re = _
  rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.End.mul_apply, LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right,
    ← b.sum_inner_mul_inner, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← inner_conj_symm (𝕜 := ℂ) (x (b i)) (b j), Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add]
  rfl

def mean (p : Ω → ℝ) (X : Ω → Op E) := ∑ i, (p i : ℂ) • X i

omit [FiniteDimensional ℂ E] in
theorem entry_mean (b : OrthonormalBasis I ℂ E) (i j : I) (p : Ω → ℝ) (X : Ω → Op E) :
    entry b i j (mean p X) = ∑ k, (p k : ℂ) * entry b i j (X k) := by
  simp only [entry, mean, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
    inner_smul_right]

theorem matrix_mix {p : Ω → ℝ} {s t : Ω → S} (mass : ∑ i, p i = 1)
    (same : ∀ f : S → ℝ, avg p (fun i => f (t i)) = avg p (fun i => f (s i)))
    (mix : Mixing p s t) (X : S → Op E) :
    avg p (fun i => tr (star (X (s i)) * X (t i))) ≤
      (1/100 : ℝ) * avg p (fun i => hs (X (s i))) +
        hs (mean p (fun i => X (s i))) := by
  let b := stdOrthonormalBasis ℂ E
  simp only [hs, gram b, avg_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have re := uncenter mass same mix (fun a => (entry b i j (X a)).re)
  have im := uncenter mass same mix (fun a => (entry b i j (X a)).im)
  simp only [avg_add, entry_mean, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  simp only [avg] at re im ⊢
  linarith only [re, im]

/-- A quantitative version of (7) and the next two lines of Proposition 4.
The hypothesis hlocal is the triple inequality with a pointwise error. -/
theorem absorption {p : Ω → ℝ} {s t u : Ω → S}
    (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (mt : ∀ f : S → ℝ, avg p (fun i => f (t i)) = avg p (fun i => f (s i)))
    (mu : ∀ f : S → ℝ, avg p (fun i => f (u i)) = avg p (fun i => f (s i)))
    (su : ∀ f : S → S → ℝ, avg p (fun i => f (s i) (u i)) = avg p (fun i => f (s i) (t i)))
    (tu : ∀ f : S → S → ℝ, avg p (fun i => f (t i) (u i)) = avg p (fun i => f (s i) (t i)))
    (mix : Mixing p s t) (X : S → Op E) (sym : ∀ a, star (X a) = X a)
    (err : Ω → ℝ)
    (hlocal : ∀ i, hs (X (s i)) + hs (X (t i)) + hs (X (u i)) ≤
      72 * gap (X (s i)) (X (t i)) (X (u i)) + err i) :
    (1 - 72/100 : ℝ) * avg p (fun i => hs (X (s i))) ≤
      72 * hs (mean p (fun i => X (s i))) + avg p err / 3 := by
  have H := avg_mono pos hlocal
  unfold gap at H
  simp only [avg_add, avg_scale] at H
  rw [mt (fun a => hs (X a)), mu (fun a => hs (X a)),
    su (fun a b => tr (X a * X b)), tu (fun a b => tr (X a * X b))] at H
  have M := matrix_mix mass mt mix X
  simp only [sym] at M
  linarith only [M, H]

end Hilbert
end Sofic
end

/-! ## Sofic.Estimate -/

/-! A dimension-free version of the perturbation argument before (7).
All ranks and squared Hilbert--Schmidt norms are unnormalized. -/
noncomputable section
namespace Sofic.Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

@[simp] theorem starD (x : Op E) : star (D x) = D x := by
  change star (proj _ + proj _ - (1 : Op E)) = proj _ + proj _ - 1
  rw [star_sub, star_add, star_proj, star_proj, star_one]

theorem hs_neg (x : Op E) : hs (-x) = hs x := by
  rw [hs, star_neg, neg_mul_neg, hs]

theorem hs_sub_swap (x y : Op E) : hs (x-y) = hs (y-x) := by
  rw [← hs_neg (x-y), neg_sub]

theorem hs_bound (x y : Op E) :
    hs x ≤ 1001/1000 * hs y + 1001 * hs (x-y) := by
  have H := hs_nonneg (y - (1000 : ℕ) • (x-y))
  simp only [hs, star_sub, star_nsmul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    map_sub, map_nsmul] at H ⊢
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at H
  linarith only [H]

theorem hs_add_three (x y z : Op E) : hs (x+y+z) ≤ 3 * (hs x + hs y + hs z) := by
  simpa only [sub_neg_eq_add, hs_neg] using hs_three x (-y) (-z)

theorem hs_gap (x y z : Op E) :
    hs (D x + D y + D z) = hs (D x) + hs (D y) + hs (D z) + 2 * gap (D x) (D y) (D z) := by
  simp only [hs, gap, star_add, starD, add_mul, mul_add, map_add]
  linarith only [cyc (D x) (D y), cyc (D x) (D z), cyc (D y) (D z)]

def tripleError (A B C : Op E) : ℝ := 3 * rankR (A*B-B*A) + rankR (A*B-C)

theorem near_triple (A B C : Op E) (ha : A*A=1) (hb : B*B=1) :
    hs (D A) + hs (D B) + hs (D C) ≤ 72 * gap (D A) (D B) (D C) +
      ((hs (D A) + hs (D B) + hs (D C)) / 10 + 2000000 * tripleError A B C) := by
  obtain ⟨X,Y,hx,hy,hxy,r₁,r₂,r₃⟩ := repair_triple A B C ha hb
  have main := lemma2 X Y hx hy hxy
  change _ ≤ 72 * gap (D X) (D Y) (D (X*Y)) at main
  have err := hs_add_three (D X - D A) (D Y - D B) (D (X*Y) - D C)
  rw [show D X - D A + (D Y - D B) + (D (X*Y) - D C) =
      (D X + D Y + D (X*Y)) - (D A + D B + D C) by abel] at err
  have e₁ := hs_bound (D A) (D X)
  have e₂ := hs_bound (D B) (D Y)
  have e₃ := hs_bound (D C) (D (X*Y))
  rw [hs_sub_swap] at e₁ e₂ e₃
  have e₄ := hs_bound (D X + D Y + D (X*Y)) (D A + D B + D C)
  rw [hs_gap, hs_gap] at e₄
  have tot : hs (D X - D A) + hs (D Y - D B) + hs (D (X*Y) - D C) ≤
      12 * tripleError A B C := by
    unfold tripleError
    linarith only [r₁, r₂, r₃, defect_dist X A, defect_dist Y B, defect_dist (X*Y) C]
  have nn : 0 ≤ tripleError A B C := by
    linarith only [tot, hs_nonneg (D X - D A), hs_nonneg (D Y - D B), hs_nonneg (D (X*Y) - D C)]
  linarith only [e₁, e₂, e₃, e₄, main, err, tot, nn, hs_nonneg (D A), hs_nonneg (D B), hs_nonneg (D C)]

variable {Ω S : Type*} [Fintype Ω]

theorem avg_div10 (p f : Ω → ℝ) : avg p (fun i => f i / 10) = avg p f / 10 := by
  simp only [avg, ← mul_div_assoc, Finset.sum_div]

/-- The averaged estimate for arbitrary involutions, including the errors from
the two relations and the residual mean. No limiting or error hypothesis. -/
theorem finite_estimate {p : Ω → ℝ} {s t u : Ω → S}
    (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (mt : ∀ f : S → ℝ, avg p (fun i => f (t i)) = avg p (fun i => f (s i)))
    (mu : ∀ f : S → ℝ, avg p (fun i => f (u i)) = avg p (fun i => f (s i)))
    (su : ∀ f : S → S → ℝ, avg p (fun i => f (s i) (u i)) = avg p (fun i => f (s i) (t i)))
    (tu : ∀ f : S → S → ℝ, avg p (fun i => f (t i) (u i)) = avg p (fun i => f (s i) (t i)))
    (mix : Mixing p s t) (A : S → Op E) (ha : ∀ a, A a * A a = 1) :
    (18/100 : ℝ) * avg p (fun i => hs (D (A (s i)))) ≤
      72 * hs (mean p (fun i => D (A (s i)))) +
      2000000/3 * avg p (fun i => tripleError (A (s i)) (A (t i)) (A (u i))) := by
  have H := absorption pos mass mt mu su tu mix (fun a => D (A a)) (fun _ => starD _)
    (fun i => (hs (D (A (s i))) + hs (D (A (t i))) + hs (D (A (u i)))) / 10 +
      2000000 * tripleError (A (s i)) (A (t i)) (A (u i)))
    (fun i => near_triple _ _ _ (ha _) (ha _))
  simp only [avg_add, avg_div10, avg_scale] at H
  rw [mt (fun a => hs (D (A a))), mu (fun a => hs (D (A a)))] at H
  linarith only [H]

end Sofic.Hilbert
end

/-! ## Sofic.Volume -/

/-! Spectral estimates used to prove the balancing lemma. -/
noncomputable section
namespace Sofic.Hilbert
open Module LinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def ld (X : Op E) := Real.log ‖LinearMap.det X‖
structure Positive (X : Op E) : Prop where
  sym : star X = X
  pos : ∀ x : E, x ≠ 0 → 0 < (inner ℂ x (X x)).re

theorem tr_one : tr (1:Op E) = (finrank ℂ E : ℝ) := by
  change (LinearMap.trace ℂ E LinearMap.id).re = _
  rw [LinearMap.trace_id]; simp

theorem Positive.diag {X : Op E} (h : Positive X) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E) (x : Fin (finrank ℂ E) → ℝ),
      (∀ i, 0 < x i) ∧ toMatrix b.toBasis b.toBasis X = Matrix.diagonal (fun i => (x i : ℂ)) := by
  have H := (isSymmetric_iff_isSelfAdjoint X).mpr h.sym
  let b := H.eigenvectorBasis rfl
  let x := H.eigenvalues rfl
  have e (i : Fin (finrank ℂ E)) : X (b i) = (x i : ℂ) • b i := H.apply_eigenvectorBasis rfl i
  refine ⟨b,x,?_,?_⟩
  · intro i
    have a := h.pos (b i) (b.orthonormal.ne_zero i)
    rw [e,inner_smul_right,inner_self_eq_norm_sq_to_K,b.norm_eq_one] at a
    simpa using a
  · ext i j
    rw [toMatrix_apply]
    change b.toBasis.repr (X (b j)) i = _
    rw [e, map_smul]
    change ((x j : ℂ) • b.toBasis.repr (b.toBasis j)) i = _
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]

theorem Positive.unit {X : Op E} (h : Positive X) : IsUnit X := by
  obtain ⟨b,x,hx,e⟩ := h.diag
  rw [isUnit_iff_isUnit_det,← det_toMatrix b.toBasis,e,Matrix.det_diagonal,isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.ofReal_ne_zero.mpr (hx i).ne')

omit [FiniteDimensional ℂ E] in
theorem ld_mul {X Y : Op E} (a : IsUnit X) (b : IsUnit Y) : ld (X*Y) = ld X + ld Y := by
  unfold ld
  rw [map_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (a.map LinearMap.det).ne_zero)
    (norm_ne_zero_iff.mpr (b.map LinearMap.det).ne_zero)]

theorem Positive.factor {X : Op E} (h : Positive X) :
    ∃ g : (Op E)ˣ, g.val * star g.val = X := by
  obtain ⟨b,x,hx,e⟩ := h.diag
  let y (i : Fin (finrank ℂ E)) : ℂ := ↑(Real.sqrt (x i))
  let T := (toMatrix b.toBasis b.toBasis).symm (Matrix.diagonal y)
  have f : toMatrix b.toBasis b.toBasis T = Matrix.diagonal y := LinearEquiv.apply_symm_apply _ _
  have t : star T = T := by
    apply (toMatrix b.toBasis b.toBasis).injective
    rw [star_eq_adjoint,toMatrix_adjoint,f]
    ext i j
    by_cases hij : i = j
    · subst j; simp [y]
    · simp [Matrix.diagonal_apply_ne _ hij,Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have a : T*T=X := by
    apply (toMatrix b.toBasis b.toBasis).injective
    rw [toMatrix_mul,f,e,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [y, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hx i).le]
  have u : IsUnit T := by
    rw [isUnit_iff_isUnit_det,← det_toMatrix b.toBasis,f,Matrix.det_diagonal,isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ =>
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hx i)).ne')
  exact ⟨u.unit,by rw [u.unit_spec,t,a]⟩

theorem scalar_log {x n : ℝ} (p : 0 < x) (q : x ≤ n) :
    (x-1)^2 ≤ 4*(n+1)*(x-1-Real.log x) := by
  let y := Real.sqrt x
  have e : y^2=x := Real.sq_sqrt p.le
  have h : 0 < y := Real.sqrt_pos.mpr p
  have f : Real.log x = Real.log y + Real.log y := by
    rw [← Real.log_mul h.ne' h.ne',← sq,e]
  have b : (y+1)^2 ≤ 4*(n+1) := by nlinarith [sq_nonneg (y-1)]
  have s : (y-1)^2 ≤ x-1-Real.log x := by linarith [Real.log_le_sub_one_of_pos h]
  calc
    _ = (y+1)^2 * (y-1)^2 := by rw [← e]; ring
    _ ≤ _ := mul_le_mul b s (sq_nonneg _) (by linarith)

theorem Positive.estimate {X : Op E} (h : Positive X) :
    hs (X-1) ≤ 4*(tr X + 1)*(tr X - tr (1:Op E) - ld X) := by
  obtain ⟨b,x,hx,e⟩ := h.diag
  have t : tr X = ∑ i, x i := by
    change (LinearMap.trace ℂ E X).re = _
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis,e,Matrix.trace_diagonal,Complex.re_sum]
    simp
  have l : ld X = ∑ i, Real.log (x i) := by
    unfold ld
    rw [← det_toMatrix b.toBasis,e,Matrix.det_diagonal,norm_prod]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hx _)]
    exact Real.log_prod _ _ (fun i _ => (hx i).ne')
  have z : tr (X*X) = ∑ i, x i ^ 2 := by
    change (LinearMap.trace ℂ E (X*X)).re = _
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis,toMatrix_mul,e,
      Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum]
    simp [← Complex.ofReal_mul,sq]
  have u : tr (1:Op E) = ∑ _ : Fin (finrank ℂ E), (1:ℝ) := by simp [tr_one]
  have m := Finset.sum_le_sum (s := Finset.univ) (fun i _ => scalar_log (hx i)
    (Finset.single_le_sum (f := x) (fun i _ => (hx i).le) (Finset.mem_univ i)))
  simp only [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    mul_one,one_pow] at m
  rw [hs,star_sub,h.sym,star_one,sub_mul,mul_sub,mul_one,one_mul,map_sub,map_sub,map_sub,z,l,t,u]
  linarith only [m]

theorem Positive.ld_le {X : Op E} (h : Positive X) :
    ld X ≤ tr X - tr (1:Op E) := by
  obtain ⟨b,x,hx,e⟩ := h.diag
  have t : 0 ≤ tr X := by
    change 0 ≤ (LinearMap.trace ℂ E X).re
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis,e,Matrix.trace_diagonal,Complex.re_sum]
    exact Finset.sum_nonneg (fun i _ => (hx i).le)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((hs_nonneg _).trans h.estimate) (by linarith))

end Sofic.Hilbert
end

/-! ## Sofic.Metric -/

/-! A square-matrix version of the balancing potential. For an involution A
the inverse of (1 + A* A)/2 is the sum of its two orthogonal projections. -/
noncomputable section
namespace Sofic.Hilbert
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def metricOp (A : Op E) := (2⁻¹:ℂ) • (1 + star A * A)
def R (A : Op E) := 1 + D A

theorem metric_twice (A : Op E) : metricOp A + metricOp A = 1 + star A * A := by
  unfold metricOp
  module

theorem metric_pos (A : Op E) : Positive (metricOp A) := by
  constructor
  · simp [metricOp,star_smul]
  · intro x hx
    have e := congrArg (fun T : Op E => (inner ℂ x (T x)).re) (metric_twice A)
    simp only [LinearMap.add_apply,Module.End.one_apply,inner_add_right,Complex.add_re] at e
    rw [Module.End.mul_apply,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right] at e
    have p : 0 < (inner ℂ x x).re := by
      change 0 < RCLike.re (inner ℂ x x)
      rw [inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr hx) _
    have q : 0 ≤ (inner ℂ (A x) (A x)).re := inner_self_nonneg (𝕜 := ℂ)
    linarith only [e,p,q]

theorem R_split (A : Op E) :
    R A = proj (LinearMap.ker (A-1)) + proj (LinearMap.ker (A+1)) := by
  unfold R D proj
  abel

theorem R_trace (A : Op E) (ha : A*A=1) : tr (R A) = tr (1:Op E) := by
  have p := plus_idem A ha
  have q : (1-plus A)*(1-plus A) = 1-plus A := by
    rw [sub_mul,one_mul,mul_sub,mul_one,p]; abel
  rw [R,D_eq A ha,defect,map_add,map_sub,map_add,trP p,trP q,map_sub]
  abel

theorem R_invar (A : Op E) : A * R A * star A = R A := by
  let p := proj (LinearMap.ker (A-1))
  let q := proj (LinearMap.ker (A+1))
  have a : A*p=p := by
    have h : (A-1)*p=0 := by apply LinearMap.ext; intro x; exact proj_mem (LinearMap.ker (A-1)) x
    rwa [sub_mul,one_mul,sub_eq_zero] at h
  have b : A*q= -q := by
    have h : (A+1)*q=0 := by apply LinearMap.ext; intro x; exact proj_mem (LinearMap.ker (A+1)) x
    rwa [add_mul,one_mul,add_eq_zero_iff_eq_neg] at h
  have a' : p*star A=p := by
    simpa only [star_mul,show star p = p from star_proj _] using congrArg star a
  have b' : q*star A= -q := by
    simpa only [star_mul,star_neg,show star q = q from star_proj _] using congrArg star b
  rw [R_split]
  change A*(p+q)*star A=p+q
  rw [mul_add,a,b,add_mul,a',neg_mul,b',neg_neg]

theorem R_inv (A : Op E) (ha : A*A=1) : R A * metricOp A = 1 := by
  let p := proj (LinearMap.ker (A-1))
  let q := proj (LinearMap.ker (A+1))
  have h (X Y : Op E) (e : X * Y = 0) : proj (LinearMap.ker X) * Y = Y := by
    apply LinearMap.ext
    intro x
    exact proj_fix (show X (Y x) = 0 by rw [← Module.End.mul_apply,e]; rfl)
  have pa : p*(1+A)=1+A := h _ _ (by rw [sub_mul,one_mul,mul_add,mul_one,ha,add_comm,sub_self])
  have qa : q*(1-A)=1-A := h _ _ (by rw [add_mul,one_mul,mul_sub,mul_one,ha]; abel)
  have a : A*p=p := by
    have k : (A-1)*p=0 := by apply LinearMap.ext; intro x; exact proj_mem (LinearMap.ker (A-1)) x
    rwa [sub_mul,one_mul,sub_eq_zero] at k
  have b : A*q= -q := by
    have k : (A+1)*q=0 := by apply LinearMap.ext; intro x; exact proj_mem (LinearMap.ker (A+1)) x
    rwa [add_mul,one_mul,add_eq_zero_iff_eq_neg] at k
  have a' : p*star A=p := by
    simpa only [star_mul,show star p = p from star_proj _] using congrArg star a
  have b' : q*star A= -q := by
    simpa only [star_mul,star_neg,show star q = q from star_proj _] using congrArg star b
  have U : R A * (1+star A*A) = 1+1 := by
    rw [R_split]
    change (p+q)*(1+star A*A) = _
    rw [add_mul,mul_add,mul_add,← mul_assoc,← mul_assoc,a',b',neg_mul,
      ← mul_add,← sub_eq_add_neg,← mul_sub,pa,qa]
    abel
  rw [metricOp,mul_smul_comm,U]
  module

theorem R_pos (A : Op E) (ha : A*A=1) : Positive (R A) := by
  have k := LinearMap.mul_eq_one_comm.mp (R_inv A ha)
  constructor
  · rw [R,star_add,star_one,starD]
  · intro x hx
    have e : metricOp A (R A x) = x := by rw [← Module.End.mul_apply,k,Module.End.one_apply]
    have n : R A x ≠ 0 := by
      intro h; rw [h,map_zero] at e; exact hx e.symm
    have p := (metric_pos A).pos (R A x) n
    rw [e,← inner_conj_symm (𝕜 := ℂ),Complex.conj_re] at p
    exact p

end Sofic.Hilbert
end

/-! ## Sofic.Descent -/

/-! A one-step inequality for the logarithmic determinant potential. -/
noncomputable section
namespace Sofic.Hilbert
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def act (g : (Op E)ˣ) (A : Op E) := g.val * A * g.inv

omit [FiniteDimensional ℂ E] in
theorem act_invol (g : (Op E)ˣ) {A : Op E} (h : A*A=1) : act g A * act g A = 1 := by
  simp only [act,mul_assoc,← mul_assoc g.inv g.val,Units.inv_val,one_mul,
    ← mul_assoc A A,h,Units.val_inv]

omit [FiniteDimensional ℂ E] in
theorem act_prod (g k : (Op E)ˣ) (A : Op E) : act (g*k) A = act g (act k A) := by
  change g.val*k.val*A*(k.inv*g.inv) = g.val*(k.val*A*k.inv)*g.inv
  simp only [mul_assoc]

theorem ld_inverse {X Y : Op E} (hx : Positive X) (hy : Positive Y) (e : X*Y=1) :
    ld X + ld Y = 0 := by
  rw [← ld_mul hx.unit hy.unit,e]
  simp [ld]

theorem metric_lower {A : Op E} (ha : A*A=1) : 0 ≤ ld (metricOp A) := by
  have r := (R_pos A ha).ld_le
  rw [R_trace A ha] at r
  linarith only [r,ld_inverse (R_pos A ha) (metric_pos A) (R_inv A ha)]

theorem Positive.pull {X : Op E} (h : Positive X) (g : (Op E)ˣ) :
    Positive (star g.val * X * g.val) := by
  constructor
  · rw [star_mul,star_mul,star_star,h.sym,mul_assoc]
  · intro x hx
    have e : g.val x ≠ 0 := by
      intro z
      have b := congrArg g.inv z
      rw [← Module.End.mul_apply,g.inv_val,Module.End.one_apply,map_zero] at b
      exact hx b
    rw [mul_assoc, Module.End.mul_apply,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right,
      Module.End.mul_apply]
    exact h.pos _ e

theorem Positive.compare {X Y : Op E} (a : Positive X) (b : Positive Y) :
    ld X + ld Y ≤ tr (X*Y) - tr (1:Op E) := by
  obtain ⟨g,e⟩ := b.factor
  have H := (a.pull g).ld_le
  rw [← e,ld_mul g.isUnit g.isUnit.star]
  rw [ld_mul (g.isUnit.star.mul a.unit) g.isUnit,ld_mul g.isUnit.star a.unit,
      mul_assoc,cyc (star g.val),mul_assoc] at H
  linarith only [H]

theorem metric_conj (A : Op E) (g : (Op E)ˣ) :
    let T := star g.val * metricOp (act g A) * g.val
    T + T = star g.val * g.val + star A * (star g.val * g.val) * A := by
  dsimp only
  rw [← add_mul, ← mul_add,metric_twice,mul_add,mul_one,add_mul]
  have e : act g A * g.val = g.val * A := by rw [act,mul_assoc,g.inv_val,mul_one]
  rw [mul_assoc (star g.val),mul_assoc (star (act g A)),e,
    ← mul_assoc (star g.val) (star (act g A)),← star_mul,e,star_mul]
  simp only [mul_assoc]

theorem conjugated_trace (A : Op E) (g : (Op E)ˣ) :
    tr (star g.val * metricOp (act g A) * g.val * R A) = tr (star g.val * g.val * R A) := by
  let L := star g.val * g.val
  have e : tr (star A * L * A * R A) = tr (L * R A) := by
    rw [mul_assoc,mul_assoc,cyc (star A),mul_assoc,R_invar]
  have m := congrArg (fun T => tr (T * R A)) (metric_conj A g)
  dsimp only at m
  rw [add_mul,add_mul,map_add,map_add,e] at m
  linarith only [m]

theorem point_descent (A : Op E) (ha : A*A=1) (g : (Op E)ˣ) :
    ld (metricOp (act g A)) - ld (metricOp A) ≤
      tr (star g.val * g.val * R A) - tr (1:Op E) - ld (star g.val * g.val) := by
  have b := metric_pos (act g A)
  have m := (b.pull g).compare (R_pos A ha)
  rw [ld_mul (g.isUnit.star.mul b.unit) g.isUnit,ld_mul g.isUnit.star b.unit,
    conjugated_trace] at m
  rw [ld_mul g.isUnit.star g.isUnit]
  linarith only [m,ld_inverse (R_pos A ha) (metric_pos A) (R_inv A ha)]

theorem Positive.normalize {X : Op E} (a : Positive X) :
    ∃ g : (Op E)ˣ, star g.val * g.val * X = 1 ∧ ld (star g.val * g.val) + ld X = 0 := by
  obtain ⟨u,e⟩ := a.factor
  let g := u⁻¹
  have f : g.val * u.val = 1 := u.inv_val
  have h : star g.val * g.val * X = 1 := by
    rw [← e,mul_assoc,← mul_assoc g.val,f,one_mul,← star_mul,show u.val * g.val = 1 from u.val_inv,star_one]
  refine ⟨g,h,?_⟩
  rw [← ld_mul (g.isUnit.star.mul g.isUnit) a.unit,h]
  simp [ld]
end Sofic.Hilbert
end

/-! ## Sofic.Diagonal -/

/-!
The algebraic part of Corollary 8. Matrices and their products are over
possibly noncommutative rings. The group EL is defined by its generators.
-/
namespace Sofic
open Matrix
variable {n G R : Type*} [Fintype n] [DecidableEq n] [Group G] [Ring R]
variable {i j k : n}

theorem trans_mul (h : i ≠ j) (x y : R) :
    (1 + single i j x) * (1 + single i j y) = (1 : Matrix n n R) + single i j (x + y) := by
  simp [Matrix.add_mul, Matrix.mul_add, h.symm, single_add]
  abel

def trans (h : i ≠ j) (x : R) : (Matrix n n R)ˣ where
  val := 1 + single i j x
  inv := 1 + single i j (-x)
  val_inv := by rw [trans_mul h]; simp
  inv_val := by rw [trans_mul h]; simp

variable (n R) in
def EL : Subgroup (Matrix n n R)ˣ :=
  Subgroup.closure {a | ∃ (i j : n) (h : i ≠ j) (x : R), a = trans h x}

theorem trans_mem (h : i ≠ j) (x : R) : trans h x ∈ EL n R :=
  Subgroup.subset_closure ⟨i, j, h, x, rfl⟩

@[simp] theorem trans_val (h : i ≠ j) (x : R) :
    (trans h x).val = 1 + single i j x := rfl

variable (ρ : G →* R)

def diagAt (i : n) : G →* (Matrix n n R)ˣ :=
  MonoidHom.toHomUnits ({
    toFun := fun g => diagonal (fun l => if l = i then ρ g else 1)
    map_one' := by simp
    map_mul' := by
      intro g h
      rw [diagonal_mul_diagonal]
      congr 1
      funext a
      by_cases ha : a = i <;> simp [ha]
  } : G →* Matrix n n R)

@[simp] theorem diagAt_val (i : n) (x : G) :
    (diagAt ρ i x).val = diagonal (fun l => if l = i then ρ x else 1) := rfl

def w (h : i ≠ j) (x : G) :=
  trans h (ρ x) * trans h.symm (-ρ x⁻¹) * trans h (ρ x)

theorem w_mem (h : i ≠ j) (x : G) : w ρ h x ∈ EL n R :=
  (EL n R).mul_mem ((EL n R).mul_mem (trans_mem _ _) (trans_mem _ _)) (trans_mem _ _)

theorem w_val (h : i ≠ j) (x : G) :
    (w ρ h x).val = 1 + single i j (ρ x) + single j i (-ρ x⁻¹)
        + single i i (-1) + single j j (-1) := by
  have h₁ : ρ x * ρ x⁻¹ = 1 := by rw [← map_mul]; simp
  have h₂ : ρ x⁻¹ * ρ x = 1 := by rw [← map_mul]; simp
  have negS (y : R) : single i j (-y) = -single i j y := by
    apply eq_neg_of_add_eq_zero_left
    rw [← single_add, neg_add_cancel, single_zero]
  simp [w, Matrix.add_mul, Matrix.mul_add, h.symm, h₁, h₂, negS]
  abel

def paired (i j : n) (x : G) := diagAt ρ i x * diagAt ρ j x⁻¹

theorem paired_mem (h : i ≠ j) (x : G) : paired ρ i j x ∈ EL n R := by
  have hw : paired ρ i j x * w ρ h 1 = w ρ h x := by
    apply Units.ext
    rw [Units.val_mul, w_val, w_val, paired, Units.val_mul, diagAt_val, diagAt_val,
        diagonal_mul_diagonal]
    ext a b
    rw [diagonal_mul]
    by_cases ha : a = i
    · subst a
      by_cases hi : i = b
      · subst b; simp [h, h.symm]
      by_cases hj : j = b
      · subst b; simp [h, h.symm]
      simp [Matrix.single, hi, hj, h.symm]
    by_cases hb : a = j
    · subst a
      by_cases hi : i = b
      · subst b; simp [h, h.symm]
      by_cases hj : j = b
      · subst b; simp [h, h.symm]
      simp [Matrix.single, hi, hj, h]
    simp [ha, hb, Ne.symm ha, Ne.symm hb, Matrix.single]
  rw [← mul_inv_cancel_right (paired ρ i j x) (w ρ h 1), hw]
  exact (EL n R).mul_mem (w_mem _ _ _) ((EL n R).inv_mem (w_mem _ _ _))

theorem diag_commute (h : i ≠ j) (x y : G) :
    Commute (diagAt ρ i x) (diagAt ρ j y) := by
  apply Units.ext
  simp only [Units.val_mul, diagAt_val, diagonal_mul_diagonal]
  congr 1
  funext a
  by_cases ha : a = i
  · subst a; simp [h]
  · simp [ha]

theorem paired_comm (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x y : G) :
    ⁅paired ρ i j x, paired ρ i k y⁆ = diagAt ρ i ⁅x, y⁆ := by
  rw [map_commutatorElement, commutatorElement_def, commutatorElement_def]
  simp only [paired, _root_.mul_inv_rev, mul_assoc]
  rw [(diag_commute ρ hij.symm x⁻¹ y).left_comm,
    (diag_commute ρ hjk x⁻¹ y⁻¹).left_comm, mul_inv_cancel_left,
    (diag_commute ρ hik.symm y⁻¹ x).inv_right.left_comm, mul_inv_cancel_left]

theorem diag_mem (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (perfect : commutator G = ⊤) (x : G) : diagAt ρ i x ∈ EL n R := by
  have H : commutator G ≤ (EL n R).comap (diagAt ρ i) := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    rw [Subgroup.mem_comap, ← paired_comm ρ hij hik hjk]
    exact (EL n R).mul_mem
      ((EL n R).mul_mem ((EL n R).mul_mem (paired_mem ρ hij a) (paired_mem ρ hik b))
        ((EL n R).inv_mem (paired_mem ρ hij a))) ((EL n R).inv_mem (paired_mem ρ hik b))
  exact H (show x ∈ commutator G by rw [perfect]; trivial)

theorem diag_trans (h : i ≠ j) (g : G) :
    diagAt ρ i g * trans h 1 = trans h (ρ g) * diagAt ρ i g := by
  apply Units.ext
  simp only [Units.val_mul, diagAt_val, trans_val, Matrix.mul_add, Matrix.add_mul,
    mul_one, one_mul]
  congr 1
  ext a b
  rw [diagonal_mul, mul_diagonal]
  by_cases ha : i = a
  · subst a
    by_cases hb : j = b
    · subst b; simp [h.symm]
    · simp [Matrix.single, hb]
  · simp [Matrix.single, ha]

/-- Equation (11) in the manuscript. -/
theorem eq11 (h : i ≠ j) (g : G) :
    ⁅diagAt ρ i g, trans h 1⁆ = trans h (ρ g - 1) := by
  rw [commutatorElement_def, diag_trans ρ h g, mul_inv_cancel_right]
  apply Units.ext
  change (1 + single i j (ρ g)) * (1 + single i j (-1 : R)) =
    1 + single i j (ρ g - 1)
  rw [trans_mul h, sub_eq_add_neg]

variable {U : Type*} [Group U]

/-- Every homomorphism of EL which separates the involutions from 1
restricts injectively to the indicated diagonal copy of a perfect group. -/
theorem faithful_on_diagonal (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (perfect : commutator G = ⊤) (inj : Function.Injective ρ)
    (two : ∀ a : R, a + a = 0)
    (π : (EL n R) →* U)
    (sep : ∀ t : EL n R, t * t = 1 → π t = 1 → t = 1) :
    Function.Injective (π.comp ((diagAt ρ i).codRestrict (EL n R)
      (diag_mem ρ hij hik hjk perfect))) := by
  let d := (diagAt ρ i).codRestrict (EL n R) (diag_mem ρ hij hik hjk perfect)
  let e (x : R) : EL n R := ⟨trans hij x, trans_mem _ _⟩
  have H (g : G) (hg : π (d g) = 1) : g = 1 := by
    have hc : ⁅d g, e 1⁆ = e (ρ g - 1) := by
      apply Subtype.ext
      exact eq11 ρ hij g
    have hp : π (e (ρ g - 1)) = 1 := by
      rw [← hc, map_commutatorElement, hg]
      simp
    have hs (x : R) : e x * e x = 1 := by
      apply Subtype.ext
      apply Units.ext
      change ((1 : Matrix n n R) + single i j x) * (1 + single i j x) = 1
      rw [trans_mul hij, two, single_zero, add_zero]
    have he := sep _ (hs _) hp
    have hz := congrArg (fun t : EL n R => t.val.val i j) he
    change ((1 : Matrix n n R) + single i j (ρ g - 1)) i j = (1 : Matrix n n R) i j at hz
    rw [Matrix.add_apply, single_apply_same, add_eq_left] at hz
    exact inj (by rw [map_one]; exact sub_eq_zero.mp hz)
  intro x y hxy
  change π (d x) = π (d y) at hxy
  apply mul_inv_eq_one.mp
  apply H
  rw [map_mul, map_inv, map_mul, map_inv, hxy, mul_inv_cancel]

theorem group_algebra_embedding {K : Type*} [Field K] [CharP K 2]
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (perfect : commutator G = ⊤)
    (π : (EL n (MonoidAlgebra K G)) →* U)
    (sep : ∀ t : EL n (MonoidAlgebra K G), t * t = 1 → π t = 1 → t = 1) :
    ∃ f : G →* U, Function.Injective f := by
  have two (x : MonoidAlgebra K G) : x + x = 0 := by
    ext a
    exact CharTwo.add_self_eq_zero (x a)
  exact ⟨_, faithful_on_diagonal (MonoidAlgebra.of K G) hij hik hjk
    perfect MonoidAlgebra.of_injective two π sep⟩

end Sofic

/-! ## Sofic.Obstruction -/

/-! The unitary ultraproduct and the obstruction at the end of Corollary 8.
A sequence is identified with 1 when the NORMALIZED SQUARE of the
Hilbert--Schmidt distance to 1 tends to zero along the ultrafilter. -/
noncomputable section
namespace Sofic
open Filter Topology Hilbert
section Unitaries
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem hs_unitary_left (u : unitary (Op E)) (x : Op E) :
    hs (u.val * x) = hs x := by
  rw [hs, star_mul, mul_assoc, ← mul_assoc (star u.val), unitary.star_mul_self_of_mem u.property,
    one_mul, hs]

theorem hs_unitary_right (u : unitary (Op E)) (x : Op E) :
    hs (x * u.val) = hs x := by
  rw [hs, star_mul, mul_assoc, cyc, mul_assoc, mul_assoc,
    unitary.mul_star_self_of_mem u.property, mul_one, hs]

def energy (u : unitary (Op E)) := hs (u.val - 1)

@[simp] theorem energy_one : energy (1 : unitary (Op E)) = 0 := by
  change hs ((1 : Op E) - 1) = 0
  simp [hs]

@[simp] theorem energy_inv (u : unitary (Op E)) : energy u⁻¹ = energy u := by
  change hs (star u.val - 1) = hs (u.val - 1)
  have hh := hs_star (u.val - 1)
  rw [star_sub, star_one] at hh
  exact hh

theorem energy_mul (u v : unitary (Op E)) :
    energy (u*v) ≤ 3 * (energy u + energy v) := by
  have H := hs_three (u.val-1) (u.val*(1-v.val)) 0
  rw [hs_unitary_left, sub_zero, show u.val-1-u.val*(1-v.val) = u.val*v.val - 1 by
    rw [mul_sub, mul_one]; abel, show hs (0 : Op E) = 0 by simp [hs],
    show hs (1-v.val) = hs (v.val-1) by
      have hh (a : Op E) : hs (-a) = hs a := by rw [hs, star_neg, neg_mul_neg, hs]
      rw [← neg_sub (v.val) 1, hh], add_zero] at H
  exact H

theorem energy_conj (u v : unitary (Op E)) : energy (v*u*v⁻¹) = energy u := by
  have h : v.val * (v⁻¹).val = 1 := unitary.mul_star_self_of_mem v.property
  change hs (v.val * u.val * (v⁻¹).val - 1) = hs (u.val-1)
  rw [show v.val * u.val * (v⁻¹).val - 1 = v.val * (u.val-1) * (v⁻¹).val by
    rw [mul_sub, mul_one, sub_mul, h], hs_unitary_right, hs_unitary_left]
end Unitaries

abbrev UnitarySeq (d : ℕ → ℕ) :=
  ∀ i, unitary (Op (EuclideanSpace ℂ (Fin (d i))))

def vanishing (d : ℕ → ℕ) (ω : Ultrafilter ℕ) : Subgroup (UnitarySeq d) where
  carrier := {u | Tendsto (fun i => energy (u i) / (d i : ℝ)) ω.toFilter (𝓝 0)}
  one_mem' := by
    change Tendsto (fun i => energy (1 : unitary (Op (EuclideanSpace ℂ (Fin (d i))))) /
      (d i : ℝ)) ω.toFilter (𝓝 0)
    simp
  inv_mem' := by
    intro x hx
    change Tendsto (fun i => energy (x i)⁻¹ / (d i : ℝ)) ω.toFilter (𝓝 0)
    simp only [energy_inv]
    exact hx
  mul_mem' := by
    intro x y hx hy
    change Tendsto (fun i => energy (x i) / (d i : ℝ)) ω.toFilter (𝓝 0) at hx
    change Tendsto (fun i => energy (y i) / (d i : ℝ)) ω.toFilter (𝓝 0) at hy
    have H := (hx.add hy).const_mul 3
    rw [zero_add, mul_zero] at H
    change Tendsto (fun i => energy (x i * y i) / (d i : ℝ)) ω.toFilter (𝓝 0)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
    · exact fun i => div_nonneg (hs_nonneg _) (Nat.cast_nonneg _)
    · intro i
      simp only [← add_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (energy_mul _ _) (Nat.cast_nonneg _)

instance vanishing_normal (d : ℕ → ℕ) (ω : Ultrafilter ℕ) : (vanishing d ω).Normal where
  conj_mem := by
    intro x hx g
    change Tendsto (fun i => energy (g i * x i * (g i)⁻¹) / (d i : ℝ)) ω.toFilter (𝓝 0)
    simp only [energy_conj]
    exact hx

abbrev UProd (d : ℕ → ℕ) (ω : Ultrafilter ℕ) := (UnitarySeq d) ⧸ (vanishing d ω)

/-- Hyperlinearity in the ultraproduct formulation used in the paper. -/
def Hyperlinear (G : Type*) [Group G] : Prop :=
  ∃ (d : ℕ → ℕ) (ω : Ultrafilter ℕ), (∀ i, 0 < d i) ∧ ω.toFilter ≤ atTop ∧
    ∃ f : G →* UProd d ω, Function.Injective f

variable {G K : Type*} [Group G] [Field K] [CharP K 2]

/-- Every homomorphism to a unitary ultraproduct kills an involution.
Here hALT is the non-hyperlinearity input. Perfection is a separate hypothesis. -/
theorem obstruction (perfect : commutator G = ⊤) (hALT : ¬ Hyperlinear G)
    {d : ℕ → ℕ} {ω : Ultrafilter ℕ} (dim : ∀ i, 0 < d i) (free : ω.toFilter ≤ atTop)
    (π : (EL (Fin 80) (MonoidAlgebra K G)) →* UProd d ω) :
    ∃ t, t ≠ 1 ∧ t * t = 1 ∧ π t = 1 := by
  by_contra h
  have sep : ∀ t, t * t = 1 → π t = 1 → t = 1 := by
    intro t ht hp
    by_contra hn
    exact h ⟨t, hn, ht, hp⟩
  apply hALT
  exact ⟨d, ω, dim, free, group_algebra_embedding
    (i := (0 : Fin 80)) (j := 1) (k := 2) (by decide) (by decide) (by decide) perfect π sep⟩

end Sofic
end

/-! ## Sofic.Cut -/

/-! A rank cut without the spectral theorem. Remove one direction at a time
until the remainder contracts lengths by a factor of at least ten. -/
noncomputable section
namespace Sofic.Hilbert
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

@[simp] theorem rank_zero : rankR (0 : Op E) = 0 := by simp [rankR]
omit [FiniteDimensional ℂ E] in
theorem rank_nn (X : Op E) : 0 ≤ rankR X := Nat.cast_nonneg _
theorem rank_add (X Y : Op E) : rankR (X+Y) ≤ rankR X + rankR Y := by
  simpa using rank_triangle (X+Y) Y 0

theorem rank_left (X Y : Op E) : rankR (X*Y) ≤ rankR X := by
  unfold rankR
  exact_mod_cast Submodule.finrank_mono (LinearMap.range_comp_le_range Y X)

theorem rank_right (X Y : Op E) : rankR (X*Y) ≤ rankR Y := by
  apply rank_control
  intro x hx
  rw [Module.End.mul_apply, hx, map_zero]

theorem rank_proj (U : Submodule ℂ E) : rankR (proj U) ≤ (finrank ℂ U : ℝ) := by
  have H : LinearMap.range (proj U) ≤ U := by
    rintro _ ⟨x,rfl⟩
    exact proj_mem U x
  unfold rankR
  exact_mod_cast Submodule.finrank_mono H

theorem rank_star_le (X : Op E) : rankR (star X) ≤ rankR X := by
  have H : star X * P X = star X := by simpa only [star_mul, starP] using congrArg star (Pe X)
  calc
    _ = rankR (star X * P X) := by rw [H]
    _ ≤ rankR (P X) := rank_right _ _
    _ ≤ rankR X := rank_proj _

@[simp] theorem rank_star (X : Op E) : rankR (star X) = rankR X :=
  le_antisymm (rank_star_le _) (by simpa only [star_star] using rank_star_le (star X))

theorem hs_sum (X : Op E) :
    hs X = ∑ i, ‖X (stdOrthonormalBasis ℂ E i)‖^2 := by
  change (LinearMap.trace ℂ E (star X * X)).re = _
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ E), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.End.mul_apply, LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem hs_cut (X : Op E) (U : Submodule ℂ E) :
    hs (X-X*proj U) = hs X - hs (X*proj U) := by
  have a : tr (proj U * (star X * X) * proj U) = tr (star X * X * proj U) := by
    rw [cyc, ← mul_assoc, proj_sq, cyc]
  have b := cyc (proj U) (star X * X)
  simp only [hs, star_sub, star_mul, star_proj, sub_mul, mul_sub, map_sub, mul_assoc] at *
  linarith only [a,b]

theorem cut (X : Op E) :
    ∃ L : Op E, rankR L ≤ 100 * hs X ∧ ∀ Y : Op E, hs ((X-L)*Y) ≤ hs Y / 100 := by
  by_contra fail
  have step (k : ℕ) : ∃ L : Op E, rankR L ≤ (k : ℝ) ∧
      100 * hs (X-L) + k ≤ 100 * hs X := by
    induction k with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨L,hr,hd⟩ := ih
      have ex : ∃ x : E, ‖x‖^2 < 100 * ‖(X-L) x‖^2 := by
        by_contra! h
        apply fail
        refine ⟨L, by linarith only [hr,hd,hs_nonneg (X-L)], fun Y => ?_⟩
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100), mul_comm, hs_sum, hs_sum, Finset.mul_sum]
        exact Finset.sum_le_sum (fun i _ => h _)
      obtain ⟨x,hx⟩ := ex
      let U := Submodule.span ℂ ({x} : Set E)
      have dim : finrank ℂ U = 1 := finrank_span_singleton (by
        intro hz; rw [hz, map_zero, norm_zero] at hx; norm_num at hx)
      have dec : 1 ≤ 100 * hs ((X-L) * proj U) := by
        have h : hs (proj U) = 1 := by rw [hs, star_proj, proj_sq, trace_proj, dim, Nat.cast_one]
        rw [← h, hs_sum, hs_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [Module.End.mul_apply]
        obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (proj_mem U (stdOrthonormalBasis ℂ E i))
        rw [← ha, map_smul, norm_smul, norm_smul, mul_pow, mul_pow, mul_left_comm (100:ℝ)]
        exact mul_le_mul_of_nonneg_left hx.le (sq_nonneg _)
      refine ⟨L + (X-L)*proj U, ?_, ?_⟩
      · have r := (rank_right (X-L) (proj U)).trans (rank_proj U)
        rw [dim, Nat.cast_one] at r
        rw [Nat.cast_succ]
        exact (rank_add _ _).trans (add_le_add hr r)
      · rw [← sub_sub, hs_cut, Nat.cast_succ]
        linarith only [dec,hd]
  obtain ⟨k,hk⟩ := exists_nat_gt (100 * hs X)
  obtain ⟨L,_,h⟩ := step k
  linarith only [hk,h,hs_nonneg (X-L)]

end Sofic.Hilbert
end

/-! ## Sofic.Reflection -/

/-! Reflection in the positive eigenspace and two separation estimates.
The bounds are in ordinary rank and the unnormalized squared HS norm. -/
noncomputable section
namespace Sofic.Hilbert
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem hs_proj_right (X : Op E) (U : Submodule ℂ E) : hs (X*proj U) ≤ hs X := by
  linarith only [hs_cut X U,hs_nonneg (X-X*proj U)]

theorem kill (L : Op E) : L * proj (LinearMap.ker L) = 0 := by
  apply LinearMap.ext
  intro x
  exact proj_mem (LinearMap.ker L) x

theorem off (X L : Op E) : rankR (X-X*proj (LinearMap.ker L)) ≤ rankR L := by
  apply rank_control
  intro x hx
  rw [LinearMap.sub_apply, Module.End.mul_apply, proj_fix (show x ∈ LinearMap.ker L from hx),
    sub_self]

def J (A : Op E) : unitary (Op E) :=
  let p := proj (LinearMap.ker (A-1))
  ⟨p+p-1, by
    have e : (p+p-1)*(p+p-1) = 1 := by
      have pp : p*p=p := proj_sq _
      simp only [sub_mul, mul_sub, add_mul, mul_add, pp, one_mul, mul_one]
      abel
    have a : star p = p := star_proj _
    exact ⟨by rw [star_sub, star_add, a, star_one, e], by rw [star_sub, star_add, a, star_one, e]⟩⟩

theorem starJ (A : Op E) : star (J A).val = (J A).val := by
  simp only [J, star_sub, star_add, star_proj, star_one]

theorem graph (A : Op E) :
    star (A-(J A).val) + D A * star (A-(J A).val) = -(D A) - D A * (J A).val := by
  let p := proj (LinearMap.ker (A-1))
  let q := proj (LinearMap.ker (A+1))
  have a : A*p=p := by
    have h : (A-1)*p=0 := kill _
    rwa [sub_mul, one_mul, sub_eq_zero] at h
  have b : A*q= -q := by
    have h : (A+1)*q=0 := kill _
    rwa [add_mul, one_mul, add_eq_zero_iff_eq_neg] at h
  have H : A + A * D A = (J A).val - D A := by
    change A + A*(p+q-1) = p+p-1-(p+q-1)
    rw [mul_sub,mul_add,a,b,mul_one]
    abel
  have h := congrArg star H
  simp only [star_add, star_sub, star_mul, starD, starJ] at h
  rw [star_sub, starJ, mul_sub, sub_add_sub_comm, h]
  abel

theorem reflect_bound (A : Op E) :
    ∃ L : Op E, rankR L ≤ 100 * hs (D A) ∧ hs (A-(J A).val-L) ≤ 7 * hs (D A) := by
  obtain ⟨R,r,h⟩ := cut (D A)
  let Z := star (A-(J A).val)
  let W := LinearMap.ker (R*Z)
  let Q := proj W
  have k : R*(Z*Q) = 0 := by rw [← mul_assoc]; exact kill _
  have g : Z*Q = -(D A*Q) - D A*(J A).val*Q - (D A-R)*(Z*Q) := by
    have h₀ : (Z + D A * Z)*Q = (-(D A)-D A*(J A).val)*Q :=
      congrArg (· * Q) (graph A)
    rw [add_mul, sub_mul, neg_mul, mul_assoc] at h₀
    rw [sub_mul (D A) R, k, sub_zero, ← h₀, add_sub_cancel_right]
  refine ⟨star (Z-Z*Q), ?_, ?_⟩
  · rw [rank_star]
    exact (off Z (R*Z)).trans ((rank_left R Z).trans r)
  · rw [← hs_star, star_sub, star_star]
    change hs (Z - (Z-Z*Q)) ≤ _
    rw [sub_sub_cancel]
    have m := hs_three (-(D A*Q)) (D A*(J A).val*Q) ((D A-R)*(Z*Q))
    rw [← g, hs_neg] at m
    have s := hs_proj_right (D A*(J A).val) W
    rw [hs_unitary_right] at s
    linarith only [m,s,h (Z*Q),hs_proj_right (D A) W,hs_nonneg (D A)]

theorem unitary_bound (U : unitary (Op E)) (L : Op E) :
    energy U ≤ hs (U.val-1-L) + 6 * rankR L := by
  let W := LinearMap.ker L
  let Q := proj W
  have q : hs (1-Q) = rankR L := by
    have h : tr (1:Op E) = (finrank ℂ E:ℝ) := by
      change (LinearMap.trace ℂ E LinearMap.id).re = _
      rw [LinearMap.trace_id]; simp
    have n : rankR L + (finrank ℂ W:ℝ) = (finrank ℂ E:ℝ) := by
      unfold rankR W
      exact_mod_cast LinearMap.finrank_range_add_finrank_ker L
    unfold Q
    rw [hs,star_sub,star_one,star_proj,sub_mul,one_mul,mul_sub,mul_one,proj_sq,sub_self,
      sub_zero,map_sub,h,trace_proj]
    linarith only [n]
  have b := hs_three (U.val*(1-Q)) (1-Q) 0
  rw [sub_zero,hs_unitary_left,q,show hs (0:Op E) = 0 by simp [hs]] at b
  rw [show U.val*(1-Q)-(1-Q) = U.val-1-(U.val-1)*Q by
    rw [mul_sub,mul_one,sub_mul,one_mul]; abel, hs_cut] at b
  have a := hs_proj_right (U.val-1-L) W
  rw [sub_mul,kill,sub_zero] at a
  unfold energy
  linarith only [a,b]

theorem involution_bound (B L : Op E) (hb : B*B=1) :
    rankR (B-1) ≤ rankR L + hs (B-1-L) := by
  let W := LinearMap.range (B-1) ⊓ LinearMap.ker L
  have c := codim (U := LinearMap.range (B-1)) (V := LinearMap.ker L) (A := L)
    (fun _ _ h => h)
  have e : (B-1-L)*proj W = -(proj W) - proj W := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨y,hy⟩,hz⟩ := proj_mem W x
    change (B-1-L) (proj W x) = -proj W x - proj W x
    rw [LinearMap.sub_apply, show L (proj W x) = 0 from hz, sub_zero, ← hy]
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, ← Module.End.mul_apply, hb, one_mul]
    abel
  have h := hs_proj_right (B-1-L) W
  rw [e] at h
  simp only [hs, star_sub, star_neg, star_proj, sub_mul, mul_sub, neg_mul, mul_neg,
    proj_sq, map_sub, map_neg, trace_proj] at h
  change rankR (B-1) ≤ (finrank ℂ W:ℝ) + rankR L at c
  simp only [hs, star_sub, sub_mul, mul_sub, map_sub]
  linarith only [c,h,Nat.cast_nonneg (α := ℝ) (finrank ℂ W)]
end Sofic.Hilbert
end

/-! ## Sofic.Errors -/

/-! A calculus of errors for sequences of endomorphisms. No uniform bound
is imposed on the representatives of a rank approximation. -/
noncomputable section
namespace Sofic
open Filter Topology Hilbert
abbrev Space (d : ℕ → ℕ) (i : ℕ) := EuclideanSpace ℂ (Fin (d i))
abbrev Ops (d : ℕ → ℕ) := ∀ i, Op (Space d i)
variable {d : ℕ → ℕ} {ω : Ultrafilter ℕ}
def Tiny (d : ℕ → ℕ) (ω : Ultrafilter ℕ) (f : ℕ → ℝ) :=
  Tendsto (fun i => f i / (d i : ℝ)) ω.toFilter (𝓝 0)

theorem Tiny.add {f g : ℕ → ℝ} (hf : Tiny d ω f) (hg : Tiny d ω g) :
    Tiny d ω (fun i => f i + g i) := by
  unfold Tiny at *
  simp only [add_div]
  simpa only [zero_add] using hf.add hg

theorem Tiny.scale {f : ℕ → ℝ} (hf : Tiny d ω f) (a : ℝ) :
    Tiny d ω (fun i => a * f i) := by
  unfold Tiny at *
  simp only [mul_div_assoc]
  simpa only [mul_zero] using hf.const_mul a

theorem Tiny.le {f g : ℕ → ℝ} (hf : Tiny d ω f) (pos : ∀ i, 0 ≤ g i) (h : ∀ i, g i ≤ f i) :
    Tiny d ω g :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
    (fun i => div_nonneg (pos i) (Nat.cast_nonneg _))
    (fun i => div_le_div_of_nonneg_right (h i) (Nat.cast_nonneg _))

def LR (ω : Ultrafilter ℕ) (X : Ops d) := Tiny d ω (fun i => rankR (X i))
def LH (ω : Ultrafilter ℕ) (X : Ops d) := Tiny d ω (fun i => hs (X i))
def Small (ω : Ultrafilter ℕ) (X : Ops d) := ∃ L : Ops d, LR ω L ∧ LH ω (X-L)
def rep (u : UnitarySeq d) : Ops d := fun i => (u i).val

variable {X Y : Ops d}

theorem LR.zero : LR ω (0 : Ops d) := by simp [LR,Tiny]
theorem LH.zero : LH ω (0 : Ops d) := by simp [LH,Tiny,hs]

theorem LR.add (h : LR ω X) (k : LR ω Y) : LR ω (X+Y) :=
  Tiny.le (Tiny.add h k) (fun _ => rank_nn _) (fun _ => rank_add _ _)

theorem LR.neg (h : LR ω X) : LR ω (-X) := by
  apply Tiny.le h (fun _ => rank_nn _)
  intro i
  apply rank_control
  intro x hx
  change -(X i x) = 0
  rw [hx,neg_zero]

theorem LR.symm (h : LR ω (X-Y)) : LR ω (Y-X) := by
  rw [← neg_sub X Y]
  exact h.neg

theorem LR.trans {Z : Ops d} (h : LR ω (X-Y)) (k : LR ω (Y-Z)) : LR ω (X-Z) := by
  rw [← sub_add_sub_cancel X Y Z]
  exact h.add k

theorem LR.left (h : LR ω X) (Y : Ops d) : LR ω (Y*X) :=
  Tiny.le h (fun _ => rank_nn _) (fun _ => rank_right _ _)
theorem LR.right (h : LR ω X) (Y : Ops d) : LR ω (X*Y) :=
  Tiny.le h (fun _ => rank_nn _) (fun _ => rank_left _ _)
theorem LR.mul {A B : Ops d} (h : LR ω (X-A)) (k : LR ω (Y-B)) : LR ω (X*Y-A*B) := by
  rw [show X*Y-A*B = (X-A)*Y + A*(Y-B) by rw [sub_mul, mul_sub]; abel]
  exact (h.right _).add (k.left _)

theorem LH.add (h : LH ω X) (k : LH ω Y) : LH ω (X+Y) := by
  apply Tiny.le ((Tiny.add h k).scale 3) (fun _ => hs_nonneg _)
  intro i
  simpa only [add_zero, show hs (0:Op (Space d i)) = 0 by simp [hs]] using
    hs_add_three (X i) (Y i) 0

theorem LH.neg (h : LH ω X) : LH ω (-X) := by
  simpa only [LH,Pi.neg_apply,hs_neg] using h

theorem LR.small (h : LR ω X) : Small ω X :=
  ⟨X,h,by rw [sub_self]; exact LH.zero⟩

theorem LH.small (h : LH ω X) : Small ω X :=
  ⟨0,LR.zero,by rw [sub_zero]; exact h⟩

theorem Small.add (h : Small ω X) (k : Small ω Y) : Small ω (X+Y) := by
  obtain ⟨L,hl,el⟩ := h
  obtain ⟨M,hm,em⟩ := k
  exact ⟨L+M,hl.add hm,by rw [add_sub_add_comm]; exact el.add em⟩

theorem Small.neg (h : Small ω X) : Small ω (-X) := by
  obtain ⟨L,hl,el⟩ := h
  exact ⟨-L,hl.neg,by rw [show -X - -L = -(X-L) by abel]; exact el.neg⟩

theorem Small.symm (h : Small ω (X-Y)) : Small ω (Y-X) := by
  rw [← neg_sub X Y]
  exact h.neg

theorem Small.trans {Z : Ops d} (h : Small ω (X-Y)) (k : Small ω (Y-Z)) : Small ω (X-Z) := by
  rw [← sub_add_sub_cancel X Y Z]
  exact h.add k

theorem Small.left (h : Small ω X) (U : UnitarySeq d) : Small ω (rep U * X) := by
  obtain ⟨L,hl,el⟩ := h
  refine ⟨rep U * L, hl.left _, ?_⟩
  rw [← mul_sub]
  simpa only [LH,Pi.mul_apply,rep,hs_unitary_left] using el

theorem Small.right (h : Small ω X) (U : UnitarySeq d) : Small ω (X * rep U) := by
  obtain ⟨L,hl,el⟩ := h
  refine ⟨L * rep U, hl.right _, ?_⟩
  rw [← sub_mul]
  simpa only [LH,Pi.mul_apply,rep,hs_unitary_right] using el

theorem LH.mul (h : LH ω X) (k : LH ω Y) : Small ω (X*Y) := by
  choose L r s using fun i => cut (X i)
  have lr : LR ω L := (Tiny.scale h 100).le (fun _ => rank_nn _) r
  refine ⟨L*Y,lr.right _,?_⟩
  rw [← sub_mul]
  apply Tiny.le k (fun _ => hs_nonneg _)
  intro i
  exact (s i (Y i)).trans (by linarith only [hs_nonneg (Y i)])

theorem Small.mul (h : Small ω X) (k : Small ω Y) : Small ω (X*Y) := by
  obtain ⟨L,hl,el⟩ := h
  obtain ⟨M,hm,em⟩ := k
  have a := (el.mul em).add ((hl.right Y).add (hm.left (X-L))).small
  rwa [show (X-L)*(Y-M)+(L*Y+(X-L)*M) = X*Y by noncomm_ring] at a

theorem prod_close {U V : UnitarySeq d} (h : Small ω (X-rep U)) (k : Small ω (Y-rep V)) :
    Small ω (X*Y-rep (U*V)) := by
  change Small ω (X*Y-rep U * rep V)
  rw [show X*Y-rep U * rep V =
    (X-rep U)*(Y-rep V) + (X-rep U)*rep V + rep U*(Y-rep V) by noncomm_ring]
  exact ((h.mul k).add (h.right _)).add (k.left _)

theorem reflection_close (h : LH ω (fun i => D (X i))) :
    Small ω (X - rep (fun i => J (X i))) := by
  choose L r s using fun i => reflect_bound (X i)
  exact ⟨L, (Tiny.scale h 100).le (fun _ => rank_nn _) r,
    (Tiny.scale h 7).le (fun _ => hs_nonneg _) s⟩

end Sofic
end

/-! ## Sofic.Words -/

/-! Passage to all words, independence of the chosen unitary representative,
and separation of involutions in the resulting homomorphism. -/
noncomputable section
namespace Sofic
open Filter Topology Hilbert
variable {d : ℕ → ℕ} {ω : Ultrafilter ℕ} {X : Ops d}

theorem mem_vanish (U : UnitarySeq d) : U ∈ vanishing d ω ↔ LH ω (rep U - 1) := Iff.rfl

theorem trivial_of_small {U : UnitarySeq d} (h : Small ω (rep U - 1)) :
    U ∈ vanishing d ω := by
  obtain ⟨L,hl,el⟩ := h
  exact Tiny.le (Tiny.add el (Tiny.scale hl 6)) (fun _ => hs_nonneg _)
    (fun i => unitary_bound (U i) (L i))

theorem same_class {U V : UnitarySeq d} (h : Small ω (rep U - rep V)) :
    (QuotientGroup.mk' (vanishing d ω)) U = (QuotientGroup.mk' (vanishing d ω)) V := by
  apply QuotientGroup.eq.mpr
  apply trivial_of_small
  have a := h.symm.left U⁻¹
  have v : rep U⁻¹ * rep U = 1 := by
    change rep (U⁻¹ * U) = _
    rw [inv_mul_cancel]
    rfl
  rw [mul_sub,v] at a
  exact a

theorem rank_repair (h : LR ω (X*X-1)) :
    ∃ B : Ops d, B*B=1 ∧ LR ω (B-X) := by
  choose B sq r using fun i => repair_involution (X i)
  exact ⟨B,funext sq,Tiny.le h (fun _ => rank_nn _) r⟩

theorem separate (h : LR ω (X*X-1)) (k : Small ω (X-1)) : LR ω (X-1) := by
  obtain ⟨B,hb,r⟩ := rank_repair h
  obtain ⟨L,hl,el⟩ := r.small.trans k
  apply r.symm.trans
  exact Tiny.le (Tiny.add hl el) (fun _ => rank_nn _)
    (fun i => involution_bound (B i) (L i) (congrFun hb i))

variable {G S : Type*} [Group G]

/-- Multiplication and faithfulness modulo rank-zero sequences. -/
structure RankModel (ω : Ultrafilter ℕ) (F : G → Ops d) : Prop where
  one : LR ω (F 1-1)
  mul : ∀ x y, LR ω (F (x*y) - F x * F y)
  sep : ∀ x, LR ω (F x - 1) → x = 1

/-- Linear soficity over the complex numbers, using representative sequences
in the general linear groups. Equality modulo the rank metric is LR. -/
def LinearlySofic (G : Type*) [Group G] : Prop :=
  ∃ (d : ℕ → ℕ) (ω : Ultrafilter ℕ), (∀ i, 0 < d i) ∧ ω.toFilter ≤ atTop ∧
    ∃ F : G → Ops d, (∀ g i, IsUnit (F g i)) ∧ RankModel ω F

theorem RankModel.sq {F : G → Ops d} (h : RankModel ω F) {x : G} (hx : x*x=1) :
    LR ω (F x * F x - 1) := by
  have m := (h.mul x x).symm
  rw [hx] at m
  exact m.trans h.one

/-- The last part of Proposition 4. A unitary representative for each
generator suffices. The resulting map separates every involution. -/
theorem words {F : G → Ops d} (h : RankModel ω F) (gen : S → G)
    (generates : Submonoid.closure (Set.range gen) = ⊤)
    (close : ∀ s, ∃ U : UnitarySeq d, Small ω (F (gen s) - rep U)) :
    ∃ π : G →* UProd d ω, ∀ x, x*x=1 → π x=1 → x=1 := by
  have allU (g : G) : ∃ U : UnitarySeq d, Small ω (F g - rep U) := by
    have hg : g ∈ Submonoid.closure (Set.range gen) := by rw [generates]; trivial
    induction hg using Submonoid.closure_induction with
    | mem x hx => obtain ⟨s,rfl⟩ := hx; exact close s
    | one => exact ⟨1,h.one.small⟩
    | mul x y _ _ hx hy =>
      obtain ⟨U,hu⟩ := hx
      obtain ⟨V,hv⟩ := hy
      exact ⟨U*V,(h.mul x y).small.trans (prod_close hu hv)⟩
  choose U hu using allU
  let q := QuotientGroup.mk' (vanishing d ω)
  have m (x y : G) : q (U (x*y)) = q (U x) * q (U y) := by
    rw [← map_mul]
    exact same_class ((hu (x*y)).symm.trans ((h.mul x y).small.trans (prod_close (hu x) (hu y))))
  refine ⟨MonoidHom.mk' (fun g => q (U g)) m, ?_⟩
  intro x hx hx'
  change q (U x) = 1 at hx'
  have k := (mem_vanish (ω := ω) (U x)).mp ((QuotientGroup.eq_one_iff _).mp hx')
  exact h.sep x (separate (h.sq hx) ((hu x).trans k.small))

end Sofic
end

/-! ## Sofic.Law -/

/-! The finite triple law, with the marginal and pair identities actually
used in the argument. Its sample space can be restricted to the support. -/
noncomputable section
namespace Sofic
open Filter Topology Hilbert
variable {G S Ω : Type*} [Group G] [Fintype Ω] {d : ℕ → ℕ} {ω : Ultrafilter ℕ}

structure TripleLaw (Ω S G : Type*) [Group G] [Fintype Ω] where
  gen : S → G
  generates : Submonoid.closure (Set.range gen) = ⊤
  inv : ∀ a, gen a * gen a = 1
  p : Ω → ℝ
  s : Ω → S
  t : Ω → S
  u : Ω → S
  pos : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1
  support : ∀ a, ∃ i, 0 < p i ∧ s i = a
  rel : ∀ i, gen (s i) * gen (t i) = gen (u i)
  mt : ∀ f : S → ℝ, avg p (fun i => f (t i)) = avg p (fun i => f (s i))
  mu : ∀ f : S → ℝ, avg p (fun i => f (u i)) = avg p (fun i => f (s i))
  su : ∀ f : S → S → ℝ, avg p (fun i => f (s i) (u i)) = avg p (fun i => f (s i) (t i))
  tu : ∀ f : S → S → ℝ, avg p (fun i => f (t i) (u i)) = avg p (fun i => f (s i) (t i))
  mix : Mixing p s t

theorem tiny_avg (p : Ω → ℝ) (f : ℕ → Ω → ℝ) (h : ∀ j, Tiny d ω (fun i => f i j)) :
    Tiny d ω (fun i => avg p (f i)) := by
  classical
  have H (s : Finset Ω) : Tiny d ω (fun i => ∑ j ∈ s, p j * f i j) := by
    induction s using Finset.induction_on with
    | empty => simp [Tiny]
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((h j).scale (p j)).add ih
  exact H Finset.univ

namespace TripleLaw
variable (T : TripleLaw Ω S G)

theorem rev (j : Ω) : T.gen (T.t j) * T.gen (T.s j) = T.gen (T.u j) := by
  have e (a : S) : (T.gen a)⁻¹ = T.gen a := inv_eq_of_mul_eq_one_right (T.inv a)
  simpa only [mul_inv_rev,e] using congrArg Inv.inv (T.rel j)

theorem limit_estimate (A : S → Ops d) (sq : ∀ a, A a * A a = 1)
    (balanced : Tiny d ω (fun i => hs (mean T.p (fun j => D (A (T.s j) i)))))
    (err : ∀ j, Tiny d ω (fun i => tripleError (A (T.s j) i) (A (T.t j) i) (A (T.u j) i))) :
    ∀ a, LH ω (fun i => D (A a i)) := by
  have small := (balanced.scale 72).add ((tiny_avg T.p
    (fun i j => tripleError (A (T.s j) i) (A (T.t j) i) (A (T.u j) i)) err).scale (2000000/3))
  intro a
  obtain ⟨j,hj,rfl⟩ := T.support a
  apply Tiny.le (small.scale ((18/100 * T.p j)⁻¹)) (fun _ => hs_nonneg _)
  intro i
  rw [le_inv_mul_iff₀ (by positivity : 0 < 18/100 * T.p j),mul_assoc]
  have m := finite_estimate T.pos T.mass T.mt T.mu T.su T.tu T.mix
    (fun a => A a i) (fun a => congrFun (sq a) i)
  apply le_trans _ m
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.single_le_sum (f := fun b => T.p b * hs (D (A (T.s b) i)))
    (fun b _ => mul_nonneg (T.pos b) (hs_nonneg _)) (Finset.mem_univ j)

theorem relation {F : G → Ops d} (h : RankModel ω F) (A : S → Ops d)
    (r : ∀ a, LR ω (A a - F (T.gen a))) {x y z : S}
    (e : T.gen x * T.gen y = T.gen z) : LR ω (A x * A y - A z) := by
  have m := (h.mul (T.gen x) (T.gen y)).symm
  rw [e] at m
  exact ((r x).mul (r y)).trans (m.trans (r z).symm)

theorem balanced_model {F : G → Ops d} (h : RankModel ω F) (A : S → Ops d)
    (sq : ∀ a, A a * A a = 1) (r : ∀ a, LR ω (A a - F (T.gen a)))
    (balanced : Tiny d ω (fun i => hs (mean T.p (fun j => D (A (T.s j) i))))) :
    ∃ π : G →* UProd d ω, ∀ x, x*x=1 → π x=1 → x=1 := by
  have e (j : Ω) : Tiny d ω
      (fun i => tripleError (A (T.s j) i) (A (T.t j) i) (A (T.u j) i)) := by
    have m := T.relation h A r (T.rel j)
    have n := T.relation h A r (T.rev j)
    exact (Tiny.scale (m.trans n.symm) 3).add m
  have c := T.limit_estimate A sq balanced e
  apply words h T.gen T.generates
  intro a
  exact ⟨fun i => J (A a i), (r a).symm.small.trans (reflection_close (X := A a) (c a))⟩

end TripleLaw
end Sofic
end

/-! ## Sofic.Criterion -/

/-! Proposition 4 with the precise balancing assertion from Lemma 3 as a
hypothesis. This file also gives the conditional conclusion for EL₈₀. -/
noncomputable section
namespace Sofic
open Filter Topology Hilbert
variable {G S Ω : Type*} [Group G] [Fintype Ω] {d : ℕ → ℕ} {ω : Ultrafilter ℕ}

/-- The specific instance of Lemma 3 needed for the law, in squared norm. -/
def Balancing (p : Ω → ℝ) (s : Ω → S) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ A : S → Op (EuclideanSpace ℂ (Fin n)), (∀ a, A a * A a = 1) →
    ∀ ε : ℝ, 0 < ε → ∃ g : (Op (EuclideanSpace ℂ (Fin n)))ˣ,
      hs (mean p (fun j => D (g.val * A (s j) * g.inv))) < ε

section Conjugate
variable (g : ∀ i, (Op (Space d i))ˣ)
def conjOps (X : Ops d) : Ops d := fun i => (g i).val * X i * (g i).inv
theorem conj_one : conjOps g 1 = 1 := by
  funext i; simp [conjOps]
theorem conj_mul (X Y : Ops d) : conjOps g (X*Y) = conjOps g X * conjOps g Y := by
  funext i
  simp only [conjOps, Pi.mul_apply, mul_assoc, ← mul_assoc (g i).inv (g i).val, Units.inv_val,one_mul]

theorem conj_lr {X Y : Ops d} (h : LR ω (X-Y)) : LR ω (conjOps g X-conjOps g Y) := by
  let a : Ops d := fun i => (g i).val
  let b : Ops d := fun i => (g i).inv
  change LR ω (a*X*b-a*Y*b)
  rw [← sub_mul,← mul_sub]
  exact (h.left _).right _

theorem conj_model {F : G → Ops d} (h : RankModel ω F) :
    RankModel ω (fun x => conjOps g (F x)) where
  one := by simpa only [conj_one] using conj_lr g h.one
  mul := fun x y => by simpa only [conj_mul] using conj_lr g (h.mul x y)
  sep := by
    intro x hx
    apply h.sep
    have r := conj_lr (fun i => (g i)⁻¹) hx
    rw [conj_one] at r
    have undo : conjOps (fun i => (g i)⁻¹) (conjOps g (F x)) = F x := by
      funext i
      change (g i).inv * ((g i).val * F x i * (g i).inv) * (g i).val = F x i
      simp only [mul_assoc,
        ← mul_assoc (g i).inv (g i).val, Units.inv_val, one_mul, mul_one]
    rwa [undo] at r
end Conjugate

theorem criterion (T : TripleLaw Ω S G) (bal : Balancing T.p T.s) (sof : LinearlySofic G) :
    ∃ (d : ℕ → ℕ) (ω : Ultrafilter ℕ), (∀ i, 0 < d i) ∧ ω.toFilter ≤ atTop ∧
      ∃ π : G →* UProd d ω, ∀ x, x*x=1 → π x=1 → x=1 := by
  obtain ⟨d,ω,dim,free,F,_,h⟩ := sof
  choose A sq r using fun a => rank_repair (h.sq (T.inv a))
  have pos (i : ℕ) : 0 < (d i : ℝ) * (1 / ((i : ℝ) + 1)) :=
    mul_pos (Nat.cast_pos.mpr (dim i)) (by positivity)
  choose g b using fun i => bal (d i) (dim i) (fun a => A a i) (fun a => congrFun (sq a) i)
    _ (pos i)
  refine ⟨d,ω,dim,free,T.balanced_model (conj_model g h) (fun a => conjOps g (A a))
    (fun a => ?_) (fun a => conj_lr g (r a)) ?_⟩
  · rw [← conj_mul, sq, conj_one]
  · have eps : Tiny d ω (fun i => (d i : ℝ) * (1 / ((i : ℝ) + 1))) := by
      have eq (i : ℕ) : (d i : ℝ) * (1 / ((i : ℝ) + 1)) / d i = 1 / ((i : ℝ) + 1) :=
        mul_div_cancel_left₀ _ (ne_of_gt (Nat.cast_pos.mpr (dim i)))
      unfold Tiny
      simp only [eq]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.mono_left free
    exact eps.le (fun _ => hs_nonneg _) (fun i => (b i).le)

variable {K : Type*} [Field K] [CharP K 2]

/-- The non-hyperlinearity input is hALT. The other three inputs (perfection,
the finite triple law, balancing) are explicit and logically separate. -/
theorem conditional_main (perfect : commutator G = ⊤) (hALT : ¬ Hyperlinear G)
    (T : TripleLaw Ω S (EL (Fin 80) (MonoidAlgebra K G))) (bal : Balancing T.p T.s) :
    ¬ LinearlySofic (EL (Fin 80) (MonoidAlgebra K G)) := by
  intro sof
  obtain ⟨d,ω,dim,free,π,sep⟩ := criterion T bal sof
  obtain ⟨x,hx,sq,e⟩ := obstruction perfect hALT dim free π
  exact hx (sep x sq e)
end Sofic
end

/-! ## Sofic.Balance -/

/-! Simultaneous balancing of a weighted family of involutions. -/
noncomputable section
namespace Sofic.Hilbert
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}

omit [FiniteDimensional ℂ E] in
theorem tr_mean (W : Op E) (p : Ω → ℝ) (X : Ω → Op E) :
    tr (W * mean p X) = avg p (fun j => tr (W * X j)) := by
  simp only [mean, Finset.mul_sum,mul_smul_comm,map_sum,avg]
  apply Finset.sum_congr rfl
  intro j _
  change (LinearMap.trace ℂ E ((p j : ℂ) • (W*X j))).re =
    p j * (LinearMap.trace ℂ E (W*X j)).re
  rw [map_smul, smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem pos_mean (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (X : Ω → Op E) (h : ∀ j, Positive (X j)) : Positive (mean p X) := by
  constructor
  · simp only [mean,star_sum,star_smul,Complex.star_def,Complex.conj_ofReal, (h _).sym]
  · intro x hx
    have ex : ∃ i, 0 < p i := by
      by_contra! h
      have z := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
      linarith
    obtain ⟨i,hi⟩ := ex
    simp only [mean,LinearMap.sum_apply,LinearMap.smul_apply,inner_sum,inner_smul_right,
      Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (pos j) ((h j).pos x hx).le)
      ⟨i,Finset.mem_univ _,mul_pos hi ((h i).pos x hx)⟩

theorem mean_R (mass : ∑ i, p i = 1) (A : Ω → Op E) :
    mean p (fun j => R (A j)) - 1 = mean p (fun j => D (A j)) := by
  simp only [mean,R,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,
    ← Complex.ofReal_sum,mass,Complex.ofReal_one,one_smul]
  abel

def potential (p : Ω → ℝ) (A : Ω → Op E) := avg p (fun i => ld (metricOp (A i)))

theorem lower (pos : ∀ i, 0 ≤ p i) (A : Ω → Op E) (ha : ∀ i, A i * A i = 1) :
    0 ≤ potential p A := Finset.sum_nonneg fun i _ => mul_nonneg (pos i) (metric_lower (ha i))

theorem descend (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (A : Ω → Op E) (ha : ∀ i, A i * A i = 1) :
    ∃ g : (Op E)ˣ, hs (mean p (fun i => D (A i))) ≤
      4*(tr (1:Op E)+1)*(potential p A - potential p (fun i => act g (A i))) := by
  let Q := mean p (fun i => R (A i))
  have a : Positive Q := pos_mean pos mass _ (fun i => R_pos _ (ha i))
  obtain ⟨g,e,l⟩ := a.normalize
  have t : tr Q = tr (1:Op E) := by
    have k := tr_mean (1:Op E) p (fun i => R (A i))
    simp only [one_mul,R_trace _ (ha _),avg_const p mass] at k
    exact k
  have m := avg_mono pos (fun i => point_descent (A i) (ha i) g)
  simp only [avg_sub,avg_const p mass] at m
  rw [← tr_mean (star g.val*g.val) p (fun i => R (A i))] at m
  change potential p (fun i => act g (A i)) - potential p A ≤
    tr (star g.val*g.val*Q) - tr (1:Op E) - ld (star g.val*g.val) at m
  rw [e] at m
  have s := a.estimate
  rw [t] at s
  refine ⟨g,?_⟩
  rw [← mean_R mass]
  apply s.trans
  apply mul_le_mul_of_nonneg_left (by linarith only [m,l])
  rw [tr_one]
  positivity

theorem lemma3 (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (A : Ω → Op E) (ha : ∀ i, A i * A i = 1) (ε : ℝ) (he : 0 < ε) :
    ∃ g : (Op E)ˣ, hs (mean p (fun i => D (act g (A i)))) < ε := by
  let C := 4*(tr (1:Op E)+1)
  have hc : 0 < C := by unfold C; rw [tr_one]; positivity
  let f (g : (Op E)ˣ) := potential p (fun i => act g (A i))
  have inv (g : (Op E)ˣ) (i : Ω) : act g (A i) * act g (A i) = 1 := act_invol _ (ha i)
  have bd : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g,rfl⟩
    exact lower pos _ (inv g)
  obtain ⟨g,hg⟩ := exists_lt_of_ciInf_lt (f := f)
    (show iInf f < iInf f + ε / C from lt_add_of_pos_right _ (div_pos he hc))
  obtain ⟨k,hk⟩ := descend pos mass (fun i => act g (A i)) (inv g)
  simp only [← act_prod] at hk
  refine ⟨g,hk.trans_lt ?_⟩
  change C * (f g - f (k*g)) < ε
  rw [mul_comm,← lt_div_iff₀ hc]
  linarith only [hg,ciInf_le bd (k*g)]

end Sofic.Hilbert

namespace Sofic
open Filter Hilbert
variable {G S Ω : Type*} [Group G] [Fintype Ω] {K : Type*} [Field K] [CharP K 2]

theorem TripleLaw.balancing (T : TripleLaw Ω S G) : Balancing T.p T.s := by
  intro n _ A h ε he
  exact lemma3 T.pos T.mass (fun i => A (T.s i)) (fun i => h _) ε he

theorem proposition4 (T : TripleLaw Ω S G) (sof : LinearlySofic G) :
    ∃ (d : ℕ → ℕ) (ω : Ultrafilter ℕ), (∀ i, 0 < d i) ∧ ω.toFilter ≤ atTop ∧
      ∃ π : G →* UProd d ω, ∀ x, x*x=1 → π x=1 → x=1 :=
  criterion T T.balancing sof

theorem not_linearly_sofic (perfect : commutator G = ⊤) (hALT : ¬ Hyperlinear G)
    (T : TripleLaw Ω S (EL (Fin 80) (MonoidAlgebra K G))) :
    ¬ LinearlySofic (EL (Fin 80) (MonoidAlgebra K G)) :=
  conditional_main perfect hALT T T.balancing
end Sofic
end

/-! ## Sofic.Walk -/

/-! Spectral part of Lemma 5. The minorization of the two-step law is
an entrywise lower bound. No spectral theorem for Markov chains is needed. -/
noncomputable section
namespace Sofic
variable {V : Type*} [Fintype V]

def walk (P : V → V → ℝ) (f : V → ℝ) (a : V) := ∑ b, P a b * f b

def square (P : V → V → ℝ) (a b : V) := ∑ c, P a c * P c b

theorem walk_square (P : V → V → ℝ) (f : V → ℝ) :
    walk (square P) f = walk P (walk P f) := by
  funext a
  simp only [walk,square,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem reversible (P : V → V → ℝ) (sym : ∀ a b, P a b = P b a) (f g : V → ℝ) :
    ∑ a, f a * walk P g a = ∑ a, walk P f a * g a := by
  simp only [walk,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [sym b a]
  ring

theorem residual (T : V → V → ℝ) (sym : ∀ a b, T a b = T b a)
    (pos : ∀ a b, 0 ≤ T a b) {r : ℝ} (mass : ∀ a, ∑ b, T a b = r) (f : V → ℝ) :
    ∑ a, f a * walk T f a ≤ r * ∑ a, f a ^ 2 := by
  let s (a b : V) := T a b * f a ^ 2
  have H : ∑ a, ∑ b, s a b = r * ∑ a, f a ^ 2 := by
    simp only [s,← Finset.sum_mul,mass,Finset.mul_sum]
  have I : ∑ a, ∑ b, s b a = r * ∑ a, f a ^ 2 := by rw [Finset.sum_comm,H]
  have h : ∑ a, 2 * (f a * walk T f a) ≤ ∑ a, ∑ b, (s a b + s b a) := by
    apply Finset.sum_le_sum
    intro a _
    simp only [walk,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    unfold s
    rw [sym b a]
    linarith only [mul_nonneg (pos a b) (sq_nonneg (f a - f b))]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  linarith only [h,H,I]

theorem young_sum {I : Type*} [Fintype I] (p : I → ℝ) (pos : ∀ i, 0 ≤ p i)
    (f g : I → ℝ) (k : ℝ) :
    2*k * avg p (fun i => f i*g i) ≤
      k^2 * avg p (fun i => f i ^ 2) + avg p (fun i => g i ^ 2) := by
  rw [← avg_scale,← avg_scale,← avg_add]
  apply avg_mono pos
  intro i
  linarith only [sq_nonneg (k * f i - g i)]

/-- The gap follows from the numeric two-step lower bound in Lemma 5.
The constant c is allowed to be any common entry of the minorizing matrix. -/
theorem walk_bound (P : V → V → ℝ) (sym : ∀ a b, P a b = P b a)
    (row : ∀ a, ∑ b, P a b = 1) (c : ℝ) (low : ∀ a b, c ≤ square P a b)
    (mass : 1 - Fintype.card V * c ≤ (1/500:ℝ)^2) (f : V → ℝ) (center : ∑ a, f a = 0) :
    |∑ a, f a * walk P f a| ≤ 1/500 * ∑ a, f a^2 := by
  let T (a b : V) := square P a b - c
  have hs (a b : V) : T a b = T b a := by
    unfold T square
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [sym a i,sym i b,mul_comm]
  have hm (a : V) : ∑ b, T a b = 1 - Fintype.card V*c := by
    simp only [T,square,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,row,mul_one]
  have idn : walk T f = walk P (walk P f) := by
    rw [← walk_square]
    funext a
    simp only [T,walk,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,center,mul_zero,sub_zero]
  have h := (residual T hs (fun a b => sub_nonneg.mpr (low a b)) hm f).trans
    (mul_le_mul_of_nonneg_right mass (Finset.sum_nonneg fun i _ => sq_nonneg (f i)))
  rw [idn,reversible P sym f (walk P f)] at h
  have y (k : ℝ) := young_sum (fun _ : V => 1) (fun _ => le_rfl.trans zero_le_one) f (walk P f) k
  simp only [avg,one_mul] at y
  simp only [← sq] at h
  exact abs_le.mpr ⟨by linarith only [h,y (-1/500)], by linarith only [h,y (1/500)]⟩

theorem q_bound : 1 - (1 - 2 / ((2:ℝ)^20 - 1))^2 ≤ (1/500:ℝ)^2 := by norm_num

end Sofic
end

/-! ## Sofic.Shear -/

/-! The shear averaging argument of Lemma 6, using just 500 distinct
parameters. All expectations here are with respect to the same finite law. -/
noncomputable section
namespace Sofic
variable {Ω S : Type*} [Fintype Ω] {p : Ω → ℝ}

theorem shear_sum (H : ℝ) (h : 0 ≤ H) (L : Fin 500 → Ω → ℝ)
    (diag : ∀ j, avg p (fun i => L j i ^ 2) = H)
    (off : ∀ j k, j ≠ k → avg p (fun i => L j i * L k i) ≤ 1/500 * H) :
    avg p (fun i => (∑ j, L j i)^2) ≤ 1000 * H := by
  classical
  have bound (j k : Fin 500) : avg p (fun i => L j i * L k i) ≤
      (if j=k then H else 0) + 1/500 * H := by
    by_cases q : j=k
    · subst k
      simp only [if_true,← sq,diag]
      linarith
    · rw [if_neg q,zero_add]; exact off j k q
  have E := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun k _ => bound j k))
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at E
  simp only [sq,Finset.sum_mul,Finset.mul_sum,avg_sum]
  rw [Finset.sum_comm]
  linarith only [E]

/-- F and F' denote F(a,b) and F(a,c). H is the conditional mean h(a).
L j is h(a+tⱼ b). The inputs are the local-walk inequality and the
moment identities or bounds supplied by the shear and global walk. -/
theorem shear_bound (pos : ∀ i, 0 ≤ p i) (F F' H : Ω → ℝ) (L : Fin 500 → Ω → ℝ)
    (localBound : avg p (fun i => F i * F' i) ≤
      avg p (fun i => H i ^ 2) + 1/500 * avg p (fun i => F i ^ 2))
    (moment : ∀ j, avg p (fun i => F i * L j i) = avg p (fun i => H i ^ 2))
    (diag : ∀ j, avg p (fun i => L j i ^ 2) = avg p (fun i => H i ^ 2))
    (off : ∀ j k, j ≠ k → avg p (fun i => L j i * L k i) ≤
      1/500 * avg p (fun i => H i ^ 2)) :
    avg p (fun i => F i * F' i) ≤ 1/100 * avg p (fun i => F i ^ 2) := by
  have nn (f : Ω → ℝ) : 0 ≤ avg p (fun i => f i ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (pos i) (sq_nonneg _)
  have m := young_sum p pos F (fun i => ∑ j, L j i) 2
  have e : avg p (fun i => F i * ∑ j, L j i) = 500 * avg p (fun i => H i ^ 2) := by
    simp only [Finset.mul_sum,avg_sum,moment,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [e] at m
  have t := shear_sum _ (nn H) L diag off
  linarith only [localBound, m, t, nn F]

/-- Push the moment conditions down to the actual mixing assumption of
Proposition 4. No membership or counting assertion is built into this lemma. -/
theorem mixing_of_moments (pos : ∀ i, 0 ≤ p i) (s t : Ω → S)
    (moments : ∀ f : S → ℝ, avg p (fun i => f (s i)) = 0 →
      ∃ (H : Ω → ℝ) (L : Fin 500 → Ω → ℝ),
        avg p (fun i => f (s i) * f (t i)) ≤
          avg p (fun i => H i ^ 2) + 1/500 * avg p (fun i => f (s i) ^ 2) ∧
        (∀ j, avg p (fun i => f (s i) * L j i) = avg p (fun i => H i ^ 2)) ∧
        (∀ j, avg p (fun i => L j i ^ 2) = avg p (fun i => H i ^ 2)) ∧
        (∀ j k, j ≠ k → avg p (fun i => L j i * L k i) ≤
          1/500 * avg p (fun i => H i ^ 2))) : Mixing p s t := by
  intro f hf
  obtain ⟨H,L,a,b,c,d⟩ := moments f hf
  simpa only [sq] using shear_bound pos (fun i => f (s i)) (fun i => f (t i)) H L a b c d
end Sofic
end

/-! ## Sofic.Uniform -/

/-! The two permutations of the sample space used in Proposition 7 yield
all distributional identities in the criterion. -/
noncomputable section
namespace Sofic
variable {G S Ω : Type*} [Group G] [Fintype Ω] [Nonempty Ω]

def uniform (Ω : Type*) [Fintype Ω] (_ : Ω) : ℝ := (Fintype.card Ω : ℝ)⁻¹

omit [Nonempty Ω] in
theorem perm_avg (σ : Equiv.Perm Ω) (f : Ω → ℝ) :
    avg (uniform Ω) (fun i => f (σ i)) = avg (uniform Ω) f := by
  exact Equiv.sum_comp σ (fun i => (Fintype.card Ω : ℝ)⁻¹ * f i)

theorem uniform_pos (i : Ω) : 0 < uniform Ω i :=
  inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem uniform_mass : ∑ i : Ω, uniform Ω i = 1 := by
  rw [show (fun i : Ω => uniform Ω i) = (fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹) from rfl,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀]
  exact (Nat.cast_pos.mpr Fintype.card_pos).ne'

theorem monoid_generation (gen : S → G) (inv : ∀ i, gen i * gen i = 1)
    (h : Subgroup.closure (Set.range gen) = ⊤) :
    Submonoid.closure (Set.range gen) = ⊤ := by
  let M := Submonoid.closure (Set.range gen)
  apply top_unique
  intro g hg'
  clear hg'
  have hg : g ∈ Subgroup.closure (Set.range gen) := by rw [h]; trivial
  have H : g ∈ M ∧ g⁻¹ ∈ M := by
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [inv_eq_of_mul_eq_one_right (inv i)]
      have a : gen i ∈ M := Submonoid.subset_closure ⟨i,rfl⟩
      exact ⟨a,a⟩
    | one => rw [inv_one]; exact ⟨M.one_mem,M.one_mem⟩
    | mul x y _ _ hx hy =>
      rw [mul_inv_rev]
      exact ⟨M.mul_mem hx.1 hy.1,M.mul_mem hy.2 hx.2⟩
    | inv x _ hx => rw [inv_inv]; exact hx.symm
  exact H.1

def uniformLaw (gen : S → G) (inv : ∀ i, gen i * gen i = 1)
    (gens : Subgroup.closure (Set.range gen) = ⊤)
    (s t u : Ω → S) (onto : Function.Surjective s)
    (prod : ∀ i, gen (s i) * gen (t i) = gen (u i))
    (σ τ : Equiv.Perm Ω) (swap : ∀ i, s (σ i) = t i) (fixU : ∀ i, u (σ i) = u i)
    (fixS : ∀ i, s (τ i) = s i) (add : ∀ i, t (τ i) = u i)
    (gap : Mixing (uniform Ω) s t) : TripleLaw Ω S G where
  gen := gen
  generates := monoid_generation gen inv gens
  inv := inv
  p := uniform Ω
  s := s
  t := t
  u := u
  pos i := (uniform_pos i).le
  mass := uniform_mass
  support a := by
    obtain ⟨i,hi⟩ := onto a
    exact ⟨i,uniform_pos i,hi⟩
  rel := prod
  mt f := by simpa only [swap] using perm_avg σ (fun i => f (s i))
  mu f := by
    have H := (perm_avg τ (fun i => f (t i))).trans
      (show avg (uniform Ω) (fun i => f (t i)) = avg (uniform Ω) (fun i => f (s i)) by
        simpa only [swap] using perm_avg σ (fun i => f (s i)))
    simpa only [add] using H
  su f := by simpa only [fixS,add] using perm_avg τ (fun i => f (s i) (t i))
  tu f := by
    have H := perm_avg σ (fun i => f (s i) (u i))
    simp only [swap,fixU] at H
    exact H.trans (by simpa only [fixS,add] using perm_avg τ (fun i => f (s i) (t i)))
  mix := gap
end Sofic
end

/-! ## Sofic.Elementary -/

/-! Algebraic generation and perfection. The coefficient ring need not commute. -/
namespace Sofic
open Matrix
variable {n G H R : Type*} [Fintype n] [DecidableEq n] [Group G] [Group H] [Ring R]
variable {i j k : n}

def elem (h : i ≠ j) (x : R) : EL n R := ⟨trans h x,trans_mem _ _⟩

theorem elem_add (h : i ≠ j) (x y : R) : elem h (x+y) = elem h x * elem h y := by
  apply Subtype.ext
  apply Units.ext
  exact (trans_mul h x y).symm

theorem elem_comm (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (x y : R) :
    ⁅elem ij x,elem jk y⁆ = elem ik (x*y) := by
  have e : elem ij x * elem jk y = elem ik (x*y) * (elem jk y * elem ij x) := by
    apply Subtype.ext
    apply Units.ext
    change (1+single i j x)*(1+single j k y) =
      (1+single i k (x*y))*((1+single j k y)*(1+single i j x))
    simp [Matrix.add_mul,Matrix.mul_add,jk.symm,ik.symm]
    abel
  rw [commutatorElement_def,e,← mul_assoc (elem ik (x*y)),mul_inv_cancel_right,mul_inv_cancel_right]

def Third (n : Type*) := ∀ i j : n, i ≠ j → ∃ k, i ≠ k ∧ k ≠ j

theorem third_fin {m : ℕ} (hm : 3 ≤ m) : Third (Fin m) := by
  intro i j _
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let c : Fin m := ⟨2,by omega⟩
  by_cases h : i ≠ a ∧ a ≠ j
  · exact ⟨a,h⟩
  by_cases k : i ≠ b ∧ b ≠ j
  · exact ⟨b,k⟩
  refine ⟨c,?_⟩
  simp only [ne_eq, Fin.ext_iff, a, b, c] at h k ⊢
  omega

theorem elementary_span (U : Subgroup (EL n R))
    (h : ∀ (i j : n) (ij : i ≠ j) (x : R), elem ij x ∈ U) : U = ⊤ := by
  have e : EL n R ≤ U.map (EL n R).subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro z ⟨i,j,ij,x,rfl⟩
    exact ⟨elem ij x,h i j ij x,rfl⟩
  apply top_unique
  intro x _
  obtain ⟨z,hz,eq⟩ := e x.property
  exact (show z = x from Subtype.ext eq) ▸ hz

theorem perfect_EL (R : Type*) [Ring R] (third : Third n) : commutator (EL n R) = ⊤ := by
  apply elementary_span
  intro i j ij x
  obtain ⟨k,ik,kj⟩ := third i j ij
  rw [← mul_one x,← elem_comm ik kj ij]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem perfect_image (f : H →* G) (p : commutator H = ⊤) (x : H) :
    f x ∈ commutator G := by
  have u : commutator H ≤ (commutator G).comap f := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    rw [Subgroup.mem_comap,map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact u (show x ∈ commutator H by rw [p]; trivial)

theorem perfect_generated (f : H →* G) {H' : Type*} [Group H'] (g : H' →* G)
    (p : commutator H = ⊤) (p' : commutator H' = ⊤)
    (gen : Subgroup.closure (Set.range f ∪ Set.range g) = ⊤) : commutator G = ⊤ := by
  apply top_unique
  rw [← gen]
  apply (Subgroup.closure_le _).mpr
  rintro _ (⟨x,rfl⟩|⟨x,rfl⟩)
  · exact perfect_image f p x
  · exact perfect_image g p' x

def AllPositions (U : Subgroup (EL n R)) (x : R) :=
  ∀ (i j : n) (ij : i ≠ j), elem ij x ∈ U

theorem AllPositions.mul {U : Subgroup (EL n R)} {x y : R} (a : AllPositions U x)
    (b : AllPositions U y) (third : Third n) : AllPositions U (x*y) := by
  intro i j ij
  obtain ⟨k,ik,kj⟩ := third i j ij
  rw [← elem_comm ik kj ij,commutatorElement_def]
  exact U.mul_mem (U.mul_mem (U.mul_mem (a i k ik) (b k j kj)) (U.inv_mem (a i k ik)))
    (U.inv_mem (b k j kj))

variable {K : Type*} [Field K]

theorem group_ring_span (U : Subgroup (EL n (MonoidAlgebra K G))) (third : Third n)
    (S : Set G) (gens : Submonoid.closure S = ⊤)
    (base : ∀ g ∈ S, ∀ a : K, AllPositions U (MonoidAlgebra.single g a))
    (unit : ∀ a : K, AllPositions U (MonoidAlgebra.single (1:G) a)) : U = ⊤ := by
  have e (g : G) : ∀ a : K, AllPositions U (MonoidAlgebra.single g a) := by
    have hg : g ∈ Submonoid.closure S := by rw [gens]; trivial
    induction hg using Submonoid.closure_induction with
    | mem x hx => exact base x hx
    | one => exact unit
    | mul x y _ _ hx hy =>
      intro a
      have h := (hx a).mul (hy 1) third
      rwa [MonoidAlgebra.single_mul_single,mul_one] at h
  apply elementary_span
  intro i j ij x
  change (elem ij x) ∈ U
  have z : elem ij (0 : MonoidAlgebra K G) = 1 := by
    apply Subtype.ext
    apply Units.ext
    change (1 : Matrix n n (MonoidAlgebra K G)) + single i j 0 = 1
    simp
  induction x using Finsupp.induction with
  | zero => rw [z]; exact U.one_mem
  | single_add g a y _ _ hy =>
    rw [elem_add]
    exact U.mul_mem (e g a i j ij) hy

end Sofic

/-! ## Sofic.Arrays -/

/-! The array formula of Proposition 7 over an arbitrary algebra in
characteristic two. Columns represent vectors, rows represent covectors. -/
namespace Sofic.Arrays
open Matrix
variable {m d K R : Type*} [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d]
  [Field K] [CharP K 2] [Ring R] [Algebra K R]

abbrev Pair (m d K : Type*) := Matrix m d K × Matrix d m K
def zeroPair (a b : Pair m d K) : Prop := a.2 * b.1 = 0

def B (r : d → R) (a b : Pair m d K) : Matrix m m R :=
  a.1.map (algebraMap K R) * diagonal r * b.2.map (algebraMap K R)
def X (r : d → R) (a b : Pair m d K) := B r a b + B r b a
def S (r : d → R) (a b : Pair m d K) := 1 + X r a b

variable (r : d → R) (a b c e : Pair m d K)
omit [DecidableEq m] [CharP K 2] in
theorem vanishes (h : zeroPair b c) : B r a b * B r c e = 0 := by
  change b.2 * c.1 = 0 at h
  have t : b.2.map (algebraMap K R) * c.1.map (algebraMap K R) = 0 := by
    rw [← Matrix.map_mul,h,Matrix.map_zero _ (map_zero _)]
  unfold B
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (b.2.map _),t]
  simp

omit [DecidableEq m] [CharP K 2] in
theorem cross_zero (ba : zeroPair b a) (bc : zeroPair b c)
    (aa : zeroPair a a) (ac : zeroPair a c) : X r a b * X r a c = 0 := by
  rw [X,X,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,vanishes _ _ _ _ _ ba,
    vanishes _ _ _ _ _ bc,vanishes _ _ _ _ _ aa,vanishes _ _ _ _ _ ac]
  simp

omit [CharP K 2] in
theorem triple (ba : zeroPair b a) (bc : zeroPair b c)
    (aa : zeroPair a a) (ac : zeroPair a c) : S r a b * S r a c = S r a (b+c) := by
  simp only [S,Matrix.add_mul,one_mul,Matrix.mul_add,mul_one,cross_zero r a b c ba bc aa ac,
    add_zero]
  simp only [X,B,Prod.fst_add,Prod.snd_add,Matrix.map_add _ (map_add _),
    Matrix.mul_add,Matrix.add_mul]
  abel

omit [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d] in
theorem twice (K : Type*) [Field K] [CharP K 2] [Algebra K R] (Y : Matrix m m R) : Y + Y = 0 := by
  have h (z : R) : z + z = 0 := by
    have e : (1:K) • z + (1:K) • z = 0 := by
      rw [← add_smul,CharTwo.add_self_eq_zero,zero_smul]
    simpa using e
  ext i j
  exact h _

theorem involution (ba : zeroPair b a) (bb : zeroPair b b)
    (aa : zeroPair a a) (ab : zeroPair a b) : S r a b * S r a b = 1 := by
  simp only [S,Matrix.add_mul,one_mul,Matrix.mul_add,mul_one,cross_zero r a b b ba bb aa ab,
    add_zero,add_assoc,twice K]

omit [Fintype m] in
theorem shear (t : K) : S r (a+t • b) b = S r a b := by
  have f (x : K) : algebraMap K R (t • x) = t • algebraMap K R x := by
    rw [smul_eq_mul,map_mul,Algebra.smul_def]
  simp only [S,X,B,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Matrix.map_add _ (map_add _), Matrix.map_smul _ t f,
    Matrix.mul_add, Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul]
  rw [add_add_add_comm (a.1.map _ * _ * _) _ (b.1.map _ * _ * a.2.map _),twice K,add_zero]

end Sofic.Arrays

/-! ## Sofic.RankOne -/

/-! Elementary membership by elimination at one nonzero coordinate.
No generation theorem for the special linear group is needed. -/
namespace Sofic
open Matrix
variable {n K R : Type*} [Fintype n] [DecidableEq n] [Ring R]

def InEL (A : Matrix n n R) := ∃ x : EL n R, x.val.val = A
theorem inEL_one : InEL (1 : Matrix n n R) := ⟨1,rfl⟩
theorem InEL.mul {A B : Matrix n n R} (a : InEL A) (b : InEL B) : InEL (A*B) := by
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,rfl⟩ := b
  exact ⟨x*y,rfl⟩

theorem inEL_single (i j : n) (r : R) (h : i=j → r=0) :
    InEL (1+single i j r) := by
  by_cases e : i=j
  · rw [h e,single_zero,add_zero]; exact inEL_one
  exact ⟨elem e r,rfl⟩

theorem InEL.add {A B : Matrix n n R} (a : InEL (1+A)) (b : InEL (1+B))
    (h : A*B=0) : InEL (1+(A+B)) := by
  have t := a.mul b
  rwa [Matrix.add_mul,one_mul,Matrix.mul_add,mul_one,h,add_zero,add_assoc,add_comm B A] at t

theorem inEL_sum {I : Type*} (s : Finset I) (f : I → Matrix n n R)
    (a : ∀ i, InEL (1+f i)) (h : ∀ i j, f i * f j = 0) : InEL (1+∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,add_zero]; exact inEL_one
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply (a i).add ih
    simp only [Finset.mul_sum,h,Finset.sum_const_zero]

variable [Field K] [Algebra K R]

def outer (x y : n → K) (r : R) : Matrix n n R := Matrix.of fun i j => (x i * y j) • r

omit [Fintype n] [DecidableEq n] in
theorem outer_entry (x y : n → K) (r : R) (i j : n) : outer x y r i j = (x i*y j) • r := rfl

omit [DecidableEq n] in
theorem outer_mul (x y z w : n → K) (r s : R) :
    outer x y r * outer z w s = outer x w ((y ⬝ᵥ z) • (r*s)) := by
  ext i j
  simp only [Matrix.mul_apply,outer_entry,smul_mul_assoc,mul_smul_comm,smul_smul,
    dotProduct,Finset.smul_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

omit [Fintype n] [DecidableEq n] in
theorem outer_zero (x y : n → K) : outer x y (0:R) = 0 := by ext; simp [outer_entry]

theorem column (x : n → K) (j : n) (h : x j=0) (r : R) :
    InEL (1+outer x (Pi.single j 1) r) := by
  have e : outer x (Pi.single j 1) r = ∑ i, single i j (x i • r) := by
    ext a b
    by_cases q : j=b
    · subst b; simp [outer_entry,Matrix.sum_apply,Matrix.single]
    · simp [outer_entry,Matrix.sum_apply,Matrix.single,q,Ne.symm q]
  rw [e]
  apply inEL_sum _ _ (fun i => inEL_single i j _ (by rintro rfl; rw [h,zero_smul]))
  intro i l
  by_cases q : j=l
  · subst l; simp [h]
  · simp [q]

theorem row (y : n → K) (j : n) (h : y j=0) (r : R) :
    InEL (1+outer (Pi.single j 1) y r) := by
  have e : outer (Pi.single j 1) y r = ∑ i, single j i (y i • r) := by
    ext a b
    by_cases q : j=a
    · subst a; simp [outer_entry,Matrix.sum_apply,Matrix.single]
    · simp [outer_entry,Matrix.sum_apply,Matrix.single,q,Ne.symm q]
  rw [e]
  apply inEL_sum _ _ (fun i => inEL_single j i _ (by rintro rfl; rw [h,zero_smul]))
  intro i l
  by_cases q : i=j
  · subst i; simp [h]
  · simp [q]

theorem normalized (x y : n → K) (j : n) (hx : x j=1) (h : y ⬝ᵥ x=0) (r : R) :
    InEL (1+outer x y r) := by
  let e : n → K := Pi.single j 1
  let w := x-e
  let z := y-y j • e
  have ee : e j=1 := Pi.single_eq_same _ _
  have wj : w j=0 := by simp [w,hx,ee]
  have zj : z j=0 := by simp [z,ee]
  let T := outer w e (1:R)
  let L := outer e z r
  have T0 : T*T=0 := by
    unfold T
    rw [outer_mul,show e ⬝ᵥ w = 0 by simp [e,single_dotProduct,wj],zero_smul,outer_zero]
  have a : InEL (1+T) := column w j wj _
  have b : InEL (1+L) := row z j zj _
  have c : InEL (1-T) := by
    have H : outer w e (-1:R) = -T := by ext; simp [T,outer_entry]
    rw [sub_eq_add_neg,← H]
    exact column w j wj _
  have g : (1+T)*L = outer x z r := by
    unfold T L
    rw [Matrix.add_mul,one_mul,outer_mul,one_mul,show e ⬝ᵥ e = 1 by
      rw [show e=Pi.single j (1:K) from rfl,single_dotProduct,Pi.single_eq_same,one_mul],one_smul]
    ext i k
    rw [Matrix.add_apply,outer_entry,outer_entry,outer_entry,← _root_.add_smul,← _root_.add_mul,
      show e i+w i=x i by unfold w; rw [Pi.sub_apply]; abel]
  have zw : z ⬝ᵥ w = -y j := by
    rw [show w=x-e from rfl,dotProduct_sub,show z ⬝ᵥ e=0 by simp [e,dotProduct_single,zj],
      sub_zero,show z=y-y j • e from rfl,sub_dotProduct,h,smul_dotProduct,
      show e ⬝ᵥ x = 1 by simp [e,single_dotProduct,hx],smul_eq_mul,mul_one,zero_sub]
  have f : outer x z r * (1-T) = outer x y r := by
    rw [mul_sub,mul_one,show T=outer w e (1:R) from rfl,outer_mul,zw,mul_one]
    ext i k
    simp only [Matrix.sub_apply,outer_entry,smul_smul,← sub_smul,z,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul]
    congr 1
    ring
  have A := (a.mul b).mul c
  rw [mul_add,mul_one,g,add_mul,f,mul_sub,mul_one,add_mul,one_mul,T0,add_zero,
    add_sub_cancel_right] at A
  exact A

theorem rank_one (x y : n → K) (h : y ⬝ᵥ x=0) (r : R) : InEL (1+outer x y r) := by
  by_cases z : ∀ j, x j=0
  · have H : outer x y r = 0 := by ext; simp [outer_entry,z]
    rw [H,add_zero]; exact inEL_one
  push Not at z
  obtain ⟨j,hj⟩ := z
  have a := normalized ((x j)⁻¹ • x) y j (by simp [hj]) (by rw [dotProduct_smul,h,smul_zero])
    (x j • r)
  have e : outer ((x j)⁻¹ • x) y (x j • r) = outer x y r := by
    ext i k
    simp only [outer_entry,Pi.smul_apply,smul_eq_mul,smul_smul]
    congr 1
    field_simp
  rwa [e] at a
end Sofic

/-! ## Sofic.Frames -/

/-! Counting ordered independent lists modulo an arbitrary forbidden subspace. -/
noncomputable section
namespace Sofic.Flags
open Module Submodule
open scoped Classical
variable {A B : Type*} [Fintype A] [Fintype B]

def pick (f : A → Prop) := Finset.univ.filter f

@[simp] theorem mem_pick {f : A → Prop} {a : A} : a ∈ pick f ↔ f a := by simp [pick]

theorem pick_prod (p : A → Prop) (q : A → B → Prop) :
    (pick (fun z : A × B => p z.1 ∧ q z.1 z.2)).card =
      ∑ a ∈ pick p, (pick (q a)).card := by
  simp only [pick,Finset.card_filter,Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : p a <;> simp [h]

theorem pick_equiv (e : A ≃ B) (p : A → Prop) (q : B → Prop)
    (h : ∀ a, p a ↔ q (e a)) : (pick p).card = (pick q).card := by
  simp only [pick, Finset.card_filter]
  exact Fintype.sum_equiv e _ _ fun a => by simp [h a]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

def sp (K : Type*) [Field K] [Module K V] (v : Fin d → V) : Submodule K V :=
  span K (Set.range v)

theorem sp_le {U : Submodule K V} (v : Fin d → V) : sp K v ≤ U ↔ ∀ i, v i ∈ U := by
  rw [sp,span_le]
  exact ⟨fun h i => h ⟨i,rfl⟩,fun h _ ⟨i,e⟩ => e ▸ h i⟩

theorem mem_sp (K : Type*) [Field K] [Module K V] (v : Fin d → V) (i : Fin d) :
    v i ∈ sp K v := (sp_le v).mp le_rfl i

theorem sp_zero (v : Fin 0 → V) : sp K v = ⊥ :=
  bot_unique ((sp_le v).mpr fun i => Fin.elim0 i)

theorem sp_cons (x : V) (v : Fin d → V) :
    sp K (Fin.cons x v : Fin (d+1) → V) = (K ∙ x) ⊔ sp K v := by
  apply le_antisymm
  · apply (sp_le _).mpr
    intro i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact Submodule.mem_sup_left (mem_span_singleton_self x)
    | succ i => rw [Fin.cons_succ]; exact Submodule.mem_sup_right (mem_sp K v i)
  · apply sup_le
    · rw [span_singleton_le_iff_mem]
      exact mem_sp K (Fin.cons x v : Fin (d+1) → V) 0
    · apply (sp_le v).mpr
      intro i
      simpa only [Fin.cons_succ] using mem_sp K (Fin.cons x v : Fin (d+1) → V) i.succ

def Free (U : Submodule K V) (v : Fin d → V) :=
  finrank K (U ⊔ sp K v : Submodule K V) = finrank K U + d

def Ok (U L : Submodule K V) (v : Fin d → V) := sp K v ≤ L ∧ Free U v

variable [FiniteDimensional K V]

theorem dim_join (U W : Submodule K V) :
    finrank K (U ⊔ W : Submodule K V) ≤ finrank K U + finrank K W := by
  have := finrank_sup_add_finrank_inf_eq U W
  omega

theorem grow {U : Submodule K V} {x : V} (h : x ∉ U) :
    finrank K (U ⊔ (K ∙ x) : Submodule K V) = finrank K U + 1 := by
  have g : U < U ⊔ (K ∙ x) := lt_of_le_not_ge le_sup_left (fun f =>
    h ((span_singleton_le_iff_mem _ _).mp (le_sup_right.trans f)))
  have a := finrank_lt_finrank_of_lt g
  have b := dim_join U ((K ∙ x))
  rw [finrank_span_singleton (show x ≠ 0 by rintro rfl; exact h U.zero_mem)] at b
  omega

theorem size_sp (v : Fin d → V) : finrank K (sp K v) ≤ d := by
  induction d with
  | zero => simp [sp_zero]
  | succ d ih =>
    obtain ⟨⟨x,w⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => V)).surjective v
    change finrank K (sp K (Fin.cons x w : Fin (d+1) → V)) ≤ _
    rw [sp_cons]
    by_cases h : x ∈ sp K w
    · rw [sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr h)]
      exact (ih w).trans (Nat.le_succ _)
    · rw [sup_comm,grow h]; exact Nat.succ_le_succ (ih w)

theorem grow_le (U : Submodule K V) (v : Fin d → V) :
    finrank K (U ⊔ sp K v : Submodule K V) ≤ finrank K U + d :=
  (dim_join _ _).trans (Nat.add_le_add_left (size_sp _) _)

theorem ok_cons (U L : Submodule K V) (x : V) (v : Fin d → V) :
    Ok U L (Fin.cons x v : Fin (d+1) → V) ↔
      (x ∈ L ∧ x ∉ U) ∧ Ok (U ⊔ (K ∙ x)) L v := by
  unfold Ok Free
  rw [sp_cons,sup_le_iff,span_singleton_le_iff_mem,← sup_assoc]
  by_cases h : x ∈ U
  · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h)]
    have g := grow_le U v
    simp [h,show finrank K (U ⊔ sp K v : Submodule K V) ≠ finrank K U + (d+1) by omega]
  · rw [grow h,show finrank K U + (d+1) = finrank K U + 1 + d by omega]
    simp only [h,not_false_eq_true,and_true,and_assoc]

def choices (q r e : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => (q^r - q^e) * choices q r (e+1) k

variable [Fintype K] [Fintype V]

theorem card_sub (L : Submodule K V) :
    (pick (fun x => x ∈ L)).card = Fintype.card K ^ finrank K L := by
  letI : Fintype L := Fintype.ofFinite _
  have E := Fintype.card_congr (Module.finBasis K L).equivFun.toEquiv
  rw [Fintype.card_fun,Fintype.card_fin] at E
  refine Eq.trans ?_ E
  exact (Fintype.card_subtype (fun x => x ∈ L)).symm

theorem card_first (U L : Submodule K V) :
    (pick (fun x => x ∈ L ∧ x ∉ U)).card =
      Fintype.card K ^ finrank K L - Fintype.card K ^ finrank K (U ⊓ L : Submodule K V) := by
  rw [← card_sub,← card_sub]
  have e : pick (fun x => x ∈ L ∧ x ∉ U) =
      pick (fun x => x ∈ L) \ pick (fun x => x ∈ (U ⊓ L : Submodule K V)) := by
    ext x; simp [Submodule.mem_inf]; tauto
  rw [e,Finset.card_sdiff_of_subset]
  intro x hx
  exact mem_pick.mpr (mem_pick.mp hx).2

theorem card_ok (U L : Submodule K V) (d : ℕ) :
    (pick (Ok (d := d) U L)).card =
    choices (Fintype.card K) (finrank K L) (finrank K (U ⊓ L : Submodule K V)) d := by
  induction d generalizing U with
  | zero =>
    have e : pick (Ok (d := 0) U L) = Finset.univ := by
      ext v; rw [mem_pick,Ok,Free,sp_zero v,sup_bot_eq,add_zero]; exact iff_of_true ⟨bot_le,rfl⟩ (Finset.mem_univ _)
    rw [e,Finset.card_univ,choices]; simp
  | succ d ih =>
    let p (x : V) := x ∈ L ∧ x ∉ U
    let q (x : V) := Ok (d := d) (U ⊔ (K ∙ x)) L
    rw [← pick_equiv (Fin.consEquiv (fun _ : Fin (d+1) => V))
      (fun z => p z.1 ∧ q z.1 z.2) (Ok U L) (fun z => (ok_cons U L z.1 z.2).symm)]
    rw [pick_prod,choices,← card_first,← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hl,hu⟩ := mem_pick.mp hx
    have e : (U ⊔ (K ∙ x)) ⊔ L = U ⊔ L := by
      rw [sup_assoc,sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr hl)]
    have a := finrank_sup_add_finrank_inf_eq (U ⊔ (K ∙ x)) L
    rw [e,grow hu] at a
    have b := finrank_sup_add_finrank_inf_eq U L
    have c : finrank K ((U ⊔ (K ∙ x)) ⊓ L : Submodule K V) =
        finrank K (U ⊓ L : Submodule K V) + 1 := by omega
    unfold q
    rw [ih,c]
end Sofic.Flags
end

/-! ## Sofic.Geometry -/

/-! A context records the spans of the vectors and forms already chosen.
It need not be orthogonal when used to count common neighbours. -/
noncomputable section
namespace Sofic.Flags
open Module Submodule
open scoped Classical
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {d s : ℕ}

abbrev Arr (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (d : ℕ) :=
  (Fin d → V) × (Fin d → Dual K V)
abbrev Ctx (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  Submodule K V × Submodule K (Dual K V)
def parts (a : Arr K V d) : Ctx K V := (sp K a.1, sp K a.2)
def inc (B : Ctx K V) (a : Arr K V d) := B ⊔ parts a

def Orth (B : Ctx K V) := B.2 ≤ B.1.dualAnnihilator
def Valid (B : Ctx K V) (s : ℕ) := Orth B ∧ finrank K B.1 = s ∧ finrank K B.2 = s

def Ext (B : Ctx K V) (a : Arr K V d) :=
  Ok B.1 B.2.dualCoannihilator a.1 ∧ Ok B.2 (B.1 ⊔ sp K a.1).dualAnnihilator a.2

theorem valid_bot : Valid (⊥ : Ctx K V) 0 := by
  simp [Valid,Orth]

theorem ext_iff {B : Ctx K V} (h : Orth B) (a : Arr K V d) :
    Ext B a ↔ Orth (inc B a) ∧ Free B.1 a.1 ∧ Free B.2 a.2 := by
  change _ ↔ B.2 ⊔ sp K a.2 ≤ (B.1 ⊔ sp K a.1).dualAnnihilator ∧ _
  rw [sup_le_iff,le_dualAnnihilator_iff_le_dualCoannihilator,sup_le_iff]
  have e := le_dualAnnihilator_iff_le_dualCoannihilator.mp h
  unfold Ext Ok
  tauto

theorem valid_inc {B : Ctx K V} {a : Arr K V d} (h : Valid B s) (ha : Ext B a) :
    Valid (inc B a) (s+d) := by
  obtain ⟨o,f,g⟩ := (ext_iff h.1 a).mp ha
  exact ⟨o,f.trans (congrArg (· + d) h.2.1),g.trans (congrArg (· + d) h.2.2)⟩

theorem inc_comm (B : Ctx K V) (a b : Arr K V d) :
    inc (inc B a) b = inc (inc B b) a := by
  unfold inc; rw [sup_assoc,sup_comm (parts a),← sup_assoc]

variable [FiniteDimensional K V]

theorem free_mono {U W : Submodule K V} {v : Fin d → V} (u : U ≤ W)
    (h : Free W v) : Free U v := by
  have t := finrank_sup_add_finrank_inf_eq W (U ⊔ sp K v)
  rw [← sup_assoc,sup_eq_left.mpr u] at t
  have a := finrank_mono (show U ≤ W ⊓ (U ⊔ sp K v) from le_inf u le_sup_left)
  unfold Free at *
  have b := grow_le U v
  omega

theorem ext_mono {B C : Ctx K V} {a : Arr K V d} (u : B ≤ C) (h : Ext C a) : Ext B a :=
  ⟨⟨h.1.1.trans (dualCoannihilator_anti u.2),free_mono u.1 h.1.2⟩,
   ⟨h.2.1.trans (dualAnnihilator_anti (sup_le_sup u.1 le_rfl)),free_mono u.2 h.2.2⟩⟩

theorem free_swap {U : Submodule K V} {a b : Fin d → V} (fa : Free U a)
    (fb : Free (U ⊔ sp K a) b) : Free (U ⊔ sp K b) a := by
  have f := free_mono (show U ≤ U ⊔ sp K a from le_sup_left) fb
  unfold Free at *
  rw [sup_assoc,sup_comm (sp K b),← sup_assoc,fb,fa,f]

theorem swap {B : Ctx K V} {a b : Arr K V d} (o : Orth B)
    (ha : Ext B a) (hb : Ext (inc B a) b) : Ext (inc B b) a := by
  obtain ⟨oa,fa,ga⟩ := (ext_iff o a).mp ha
  obtain ⟨ob,fb,gb⟩ := (ext_iff oa b).mp hb
  have e := ((ext_iff o b).mp (ext_mono le_sup_left hb)).1
  rw [ext_iff e,← inc_comm]
  exact ⟨ob,free_swap fa fb,free_swap ga gb⟩

theorem two_dim
      (U : Submodule K V) (x y : Fin d → V) (k : finrank K U = s) :
      finrank K ((U ⊔ sp K x) ⊔ sp K y : Submodule K V) ≤ s+2*d := by
    have q := grow_le U x
    have r := grow_le (U ⊔ sp K x) y
    omega

theorem join_dim {B : Ctx K V} (h : Valid B s) (a b : Arr K V d) :
    finrank K (inc (inc B a) b).1 ≤ s+2*d ∧ finrank K (inc (inc B a) b).2 ≤ s+2*d := by
  exact ⟨two_dim B.1 a.1 b.1 h.2.1,two_dim B.2 a.2 b.2 h.2.2⟩
end Sofic.Flags
end

/-! ## Sofic.FrameBounds -/

noncomputable section
namespace Sofic.Flags

def cnt (q r e d : ℕ) : ℝ := choices q r e d

theorem upper_cnt (q r e d : ℕ) : cnt q r e d ≤ ((q:ℝ)^r)^d := by
  induction d generalizing e with
  | zero => simp [cnt,choices]
  | succ d ih =>
    rw [cnt,choices,Nat.cast_mul,pow_succ ((q:ℝ)^r),mul_comm _ ((q:ℝ)^r)]
    apply mul_le_mul _ (ih (e+1)) (Nat.cast_nonneg _) (by positivity)
    exact_mod_cast Nat.sub_le (q^r) (q^e)

theorem loss (q r e d : ℕ) (hq : 1 < (q:ℝ)) :
    ((q:ℝ)-1)*(((q:ℝ)^r)^d - cnt q r e d) * (q:ℝ)^r ≤
      (q:ℝ)^e*((q:ℝ)^d-1)*((q:ℝ)^r)^d := by
  induction d generalizing e with
  | zero => simp [cnt,choices]
  | succ d ih =>
    have step : (q:ℝ)^r * cnt q r (e+1) d - (q:ℝ)^e * ((q:ℝ)^r)^d ≤
        cnt q r e (d+1) := by
      have g : (q:ℝ)^r - (q:ℝ)^e ≤ ↑(q^r - q^e : ℕ) := by
        rw [sub_le_iff_le_add, ← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_add]
        exact_mod_cast (show q^r ≤ q^r - q^e + q^e by omega)
      have a := mul_le_mul_of_nonneg_right g (show 0 ≤ cnt q r (e+1) d from Nat.cast_nonneg _)
      have b := mul_le_mul_of_nonneg_left (upper_cnt q r (e+1) d) (show 0 ≤ (q:ℝ)^e by positivity)
      conv_rhs => unfold cnt; rw [choices,Nat.cast_mul]
      change _ ≤ _ * cnt q r (e+1) d
      linarith only [a,b]
    have a := mul_le_mul_of_nonneg_left step
      (show 0 ≤ ((q:ℝ)-1)*(q:ℝ)^r by have := sub_nonneg.mpr hq.le; positivity)
    have b := mul_le_mul_of_nonneg_right (ih (e+1)) (show 0 ≤ (q:ℝ)^r by positivity)
    rw [pow_succ (q:ℝ) e] at b
    rw [pow_succ ((q:ℝ)^r),pow_succ (q:ℝ) d]
    linarith only [a,b]

def keep : ℝ := 1048574/1048575
def rate : ℝ := 1-2/1048575

theorem keep_pos : 0 < keep := by norm_num [keep]
theorem rate_pos : 0 < rate := by norm_num [rate]

theorem lower_cnt (q r e d : ℕ) (hq : q = 2^20) (he : e+d ≤ r) :
    keep * ((q:ℝ)^r)^d ≤ cnt q r e d := by
  have eq : (q:ℝ) = 1048576 := by exact_mod_cast (show q = 1048576 by omega)
  have h : 1 < (q:ℝ) := by rw [eq]; norm_num
  have k : (q:ℝ)^e * ((q:ℝ)^d - 1) ≤ (q:ℝ)^r := by
    rw [mul_sub,mul_one,← pow_add]
    exact (sub_le_self _ (by positivity)).trans (pow_le_pow_right₀ h.le he)
  have b := (loss q r e d h).trans (mul_le_mul_of_nonneg_right k (by positivity))
  rw [mul_comm ((q:ℝ)^r) (((q:ℝ)^r)^d)] at b
  have hh := le_of_mul_le_mul_right b (show 0 < (q:ℝ)^r by positivity)
  have e' : (q:ℝ)-1 = 1048575 := by rw [eq]; norm_num
  rw [e'] at hh
  unfold keep
  linarith only [hh]

def vol (q m s d : ℕ) : ℝ := ((q:ℝ)^(m-s))^d * ((q:ℝ)^(m-s-d))^d
def number (q m s d : ℕ) := choices q (m-s) s d * choices q (m-s-d) s d

theorem upper_num (q m s d : ℕ) : (number q m s d : ℝ) ≤ vol q m s d := by
  rw [number,Nat.cast_mul]
  exact mul_le_mul (upper_cnt _ _ _ _) (upper_cnt _ _ _ _) (by positivity) (by positivity)

theorem lower_product {q m s d r r' e e' : ℕ} (hq : q = 2^20) (dim : 2*s+2*d ≤ m)
    (a : m-s ≤ r) (b : m-s-d ≤ r') (c : e ≤ s) (f : e' ≤ s) :
    rate * vol q m s d ≤ cnt q r e d * cnt q r' e' d := by
  have q1 : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have h (x y z : ℕ) (le : x ≤ y) (ok : z+d ≤ y) :
      keep * ((q:ℝ)^x)^d ≤ cnt q y z d :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ q1 le) d) keep_pos.le).trans (lower_cnt _ _ _ _ hq ok)
  have u := h _ _ e a (by omega)
  have v := h _ _ e' b (by omega)
  have t := mul_le_mul u v (mul_nonneg keep_pos.le (by positivity)) (show 0 ≤ cnt q r e d from Nat.cast_nonneg _)
  apply le_trans _ t
  rw [vol,mul_mul_mul_comm keep]
  exact mul_le_mul_of_nonneg_right (by norm_num [rate,keep]) (by positivity)

theorem vol_eq (q m s d : ℕ) (h : s+3*d ≤ m) :
    vol q m s d * vol q m (s+2*d) d = vol q m (s+d) d ^ 2 := by
  simp only [vol,← pow_add,← pow_mul]
  congr 1
  have a : (m-s+(m-s-d)) + (m-(s+2*d)+(m-(s+2*d)-d)) =
      (m-(s+d)+(m-(s+d)-d))*2 := by omega
  simp only [← Nat.add_mul,a]
  ring

end Sofic.Flags
end

/-! ## Sofic.Counts -/

/-! Exact extension counts and uniform lower bounds, including incompatible contexts. -/
noncomputable section
namespace Sofic.Flags
open Module Submodule
open scoped Classical
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {d s : ℕ}
variable [FiniteDimensional K V] [Fintype K] [Fintype V] [Fintype (Dual K V)]

def blocks (B : Ctx K V) (d : ℕ) := pick (Ext (d := d) B)

omit [FiniteDimensional K V] [Fintype K] in
@[simp] theorem mem_blocks {a : Arr K V d} {B : Ctx K V} : a ∈ blocks B d ↔ Ext B a :=
  mem_pick

theorem count_exact (B : Ctx K V) (d : ℕ) :
    (blocks B d).card =
      choices (Fintype.card K) (finrank K V - finrank K B.2)
        (finrank K (B.1 ⊓ B.2.dualCoannihilator : Submodule K V)) d *
      choices (Fintype.card K) (finrank K V - finrank K B.1 - d)
        (finrank K (B.2 ⊓ B.1.dualAnnihilator : Submodule K (Dual K V))) d := by
  let p := Ok (d := d) B.1 B.2.dualCoannihilator
  let f (v : Fin d → V) := Ok (d := d) B.2 (B.1 ⊔ sp K v).dualAnnihilator
  have r : finrank K V - finrank K B.2 = finrank K B.2.dualCoannihilator := by
    have := Subspace.finrank_add_finrank_dualCoannihilator_eq B.2
    omega
  change (pick (fun z : Arr K V d => p z.1 ∧ f z.1 z.2)).card = _
  rw [pick_prod p f,r,← card_ok,← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨hl,hu⟩ := mem_pick.mp hv
  have i : B.2 ⊓ (B.1 ⊔ sp K v).dualAnnihilator = B.2 ⊓ B.1.dualAnnihilator := by
    apply le_antisymm (inf_le_inf_left _ (dualAnnihilator_anti le_sup_left))
    refine le_inf inf_le_left (le_dualAnnihilator_iff_le_dualCoannihilator.mpr (sup_le ?_ ?_))
    · exact le_dualAnnihilator_iff_le_dualCoannihilator.mp inf_le_right
    · exact hl.trans (dualCoannihilator_anti inf_le_left)
  have l : finrank K (B.1 ⊔ sp K v).dualAnnihilator =
      finrank K V - finrank K B.1 - d := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq (B.1 ⊔ sp K v)
    unfold Free at hu
    omega
  unfold f
  rw [card_ok,i,l]

theorem count_valid {B : Ctx K V} (h : Valid B s) (d : ℕ) :
    (blocks B d).card = number (Fintype.card K) (finrank K V) s d := by
  have r := le_dualAnnihilator_iff_le_dualCoannihilator.mp h.1
  rw [count_exact,inf_eq_left.mpr r, inf_eq_left.mpr h.1,h.2.1,h.2.2,number]

theorem count_low (B : Ctx K V) (hq : Fintype.card K = 2^20)
    (dim : 2*s+2*d ≤ finrank K V) (a : finrank K B.1 ≤ s) (b : finrank K B.2 ≤ s) :
    rate * vol (Fintype.card K) (finrank K V) s d ≤ ((blocks B d).card : ℝ) := by
  rw [count_exact,Nat.cast_mul]
  exact lower_product hq dim (Nat.sub_le_sub_left b _)
    (Nat.sub_le_sub_right (Nat.sub_le_sub_left a _) _) ((finrank_mono inf_le_left).trans a)
    ((finrank_mono inf_le_left).trans b)

theorem number_pos {q m : ℕ} (hq : q = 2^20) (dim : 2*s+2*d ≤ m) :
    0 < (number q m s d : ℝ) := by
  have p : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [number,Nat.cast_mul]
  apply lt_of_lt_of_le _ (lower_product hq dim le_rfl le_rfl le_rfl le_rfl)
  unfold vol
  exact mul_pos rate_pos (by positivity)

theorem common_low {B : Ctx K V} (h : Valid B s) (hq : Fintype.card K = 2^20)
    (dim : 2*s+6*d ≤ finrank K V) (a b : Arr K V d) :
    rate * vol (Fintype.card K) (finrank K V) (s+2*d) d ≤
    ((blocks (inc B a) d ∩ blocks (inc B b) d).card : ℝ) := by
  obtain ⟨u,v⟩ := join_dim h a b
  apply (count_low (inc (inc B a) b) hq (by omega) u v).trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  rw [Finset.mem_inter,mem_blocks,mem_blocks]
  rw [mem_blocks] at hz
  refine ⟨ext_mono le_sup_left hz,?_⟩
  rw [inc_comm] at hz
  exact ext_mono le_sup_left hz
end Sofic.Flags
end

/-! ## Sofic.FiniteWalk -/

/-! A random walk on an explicitly specified finite subset. All sums here are
unnormalized. The two sides of each correlation estimate have the same size. -/
noncomputable section
namespace Sofic.Flags
open scoped Classical
variable {A : Type*}

structure Regular (S : Finset A) (N : A → Finset A) (k : ℝ) : Prop where
  pos : 0 < k
  sub : ∀ a ∈ S, N a ⊆ S
  deg : ∀ a ∈ S, ((N a).card : ℝ) = k
  sym : ∀ a ∈ S, ∀ b ∈ S, b ∈ N a ↔ a ∈ N b

variable {S : Finset A} {N : A → Finset A} {k : ℝ}

variable [DecidableEq A]

theorem extend_sum {T : Finset A} (h : T ⊆ S) (f : A → ℝ) :
    (∑ x ∈ S, if x ∈ T then f x else 0) = ∑ x ∈ T, f x := by
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr h]

theorem sub_sum {T : Finset A} (h : T ⊆ S) (f : A → ℝ) :
    (∑ x : S, if x.val ∈ T then f x.val else 0) = ∑ x ∈ T, f x := by
  rw [← extend_sum h f]
  exact Finset.sum_attach S (fun x => if x ∈ T then f x else 0)

theorem Regular.flip (R : Regular S N k) (f : A → A → ℝ) :
    ∑ a ∈ S, ∑ b ∈ N a, f a b = ∑ b ∈ S, ∑ a ∈ N b, f a b := by
  calc
    _ = ∑ a ∈ S, ∑ b ∈ S, if b ∈ N a then f a b else 0 :=
      Finset.sum_congr rfl fun a ha => (extend_sum (R.sub _ ha) (f a)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      rw [← extend_sum (R.sub _ hb) (fun a => f a b)]
      apply Finset.sum_congr rfl
      intro a ha
      simp only [R.sym a ha b hb]

omit [DecidableEq A] in
theorem Regular.first (R : Regular S N k) (f : A → ℝ) :
    ∑ a ∈ S, ∑ _ ∈ N a, f a = k * ∑ a ∈ S, f a := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_const,nsmul_eq_mul,R.deg a ha]

theorem Regular.second (R : Regular S N k) (f : A → ℝ) :
    ∑ a ∈ S, ∑ b ∈ N a, f b = k * ∑ b ∈ S, f b := by
  rw [R.flip (fun _ b => f b),R.first]

theorem Regular.mix (R : Regular S N k) (nonempty : S.Nonempty)
    (low : ∀ a ∈ S, ∀ b ∈ S, (1-(1/500:ℝ)^2)*k^2 ≤
      (S.card:ℝ) * ((N a ∩ N b).card:ℝ))
    (f : A → ℝ) (center : ∑ a ∈ S, f a = 0) :
    |∑ a ∈ S, ∑ b ∈ N a, f a * f b| ≤ 1/500 * (k * ∑ a ∈ S, f a ^ 2) := by
  have kp := R.pos
  have sp : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr nonempty)
  let P (a b : S) : ℝ := if b.val ∈ N a.val then 1/k else 0
  have sym (a b : S) : P a b = P b a := by simp only [P,R.sym _ a.property _ b.property]
  have row (a : S) : ∑ b, P a b = 1 := by
    change (∑ b : S, if b.val ∈ N a.val then 1/k else 0) = _
    rw [sub_sum (R.sub _ a.property) (fun _ => 1/k),Finset.sum_const,nsmul_eq_mul,
      R.deg _ a.property,mul_one_div,div_self kp.ne']
  let c : ℝ := (1-(1/500:ℝ)^2)/S.card
  have sqP (a b : S) : square P a b * k^2 = ((N a.val ∩ N b.val).card : ℝ) := by
    unfold square
    rw [Finset.sum_mul]
    have sub : N a.val ∩ N b.val ⊆ S := Finset.inter_subset_left.trans (R.sub _ a.property)
    calc
      _ = ∑ x : S, if x.val ∈ N a.val ∩ N b.val then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [sym x b]
        by_cases h : x.val ∈ N a.val <;> by_cases j : x.val ∈ N b.val <;>
          simp [P,h,j]
        field_simp
      _ = _ := by rw [sub_sum sub (fun _ => 1)]; simp
  have lo (a b : S) : c ≤ square P a b := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos kp)).mp
    rw [sqP,show c*k^2 = (1-(1/500:ℝ)^2)*k^2 / S.card by unfold c; ring]
    rw [div_le_iff₀ sp,mul_comm _ (S.card:ℝ)]
    exact low _ a.property _ b.property
  have mass : 1 - Fintype.card S * c ≤ (1/500:ℝ)^2 := by
    rw [Fintype.card_coe,show (S.card:ℝ)*c = 1-(1/500:ℝ)^2 from mul_div_cancel₀ _ sp.ne']
    linarith
  have h := walk_bound P sym row c lo mass (fun a => f a.val)
    ((Finset.sum_attach S f).trans center)
  have e : (∑ a : S, f a.val * walk P (fun b => f b.val) a) * k =
      ∑ a ∈ S, ∑ b ∈ N a, f a * f b := by
    rw [Finset.sum_mul,← Finset.sum_attach S (fun a => ∑ b ∈ N a, f a * f b)]
    apply Finset.sum_congr rfl
    intro a _
    rw [walk,Finset.mul_sum,Finset.sum_mul,← sub_sum (R.sub _ a.property)
      (fun b => f a.val * f b)]
    apply Finset.sum_congr rfl
    intro b _
    by_cases v : b.val ∈ N a.val <;> simp [P,v]
    field_simp
  rw [← e,abs_mul,abs_of_pos kp]
  have z : (∑ a : S, f a.val ^ 2) = ∑ a ∈ S, f a ^ 2 := Finset.sum_attach S (fun a => f a ^ 2)
  rw [z] at h
  exact (mul_le_mul_of_nonneg_right h kp.le).trans_eq (by ring)

def GoodWalk (S : Finset A) (N : A → Finset A) (k : ℝ) :=
  ∀ f : A → ℝ, (∑ a ∈ S, f a) = 0 →
    |∑ a ∈ S, ∑ b ∈ N a, f a * f b| ≤ 1/500 * (k * ∑ a ∈ S, f a ^ 2)

theorem Regular.uncenter (R : Regular S N k) (h : GoodWalk S N k) (f : A → ℝ)
    (m : ℝ) (mean : ∑ a ∈ S, f a = S.card * m) :
    ∑ a ∈ S, ∑ b ∈ N a, f a * f b ≤
      k * ((S.card:ℝ) * m^2) + 1/500 * (k * ∑ a ∈ S, f a ^ 2) := by
  have z : ∑ a ∈ S, (f a-m) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mean,sub_self]
  have u := (abs_le.mp (h _ z)).2
  have e (x y : ℝ) : (x-m)*(y-m) = x*y - m*x - m*y + m^2 := by ring
  have l (g : A → ℝ) : ∑ a ∈ S, ∑ _ ∈ N a, g a = k * ∑ a ∈ S, g a := R.first g
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib] at u
  rw [l (fun a => m*f a),R.second (fun a => m*f a),l (fun _ => m^2),
    Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,mean] at u
  have v : ∑ a ∈ S, (f a-m)^2 = (∑ a ∈ S, f a^2) - S.card*m^2 := by
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum,mean]
    ring
  rw [v] at u
  have kp := R.pos
  linarith only [u,show 0 ≤ k * (S.card:ℝ) * m^2 by positivity]
end Sofic.Flags
end

/-! ## Sofic.LemmaFive -/

/-! Regularity, the two-step minorization and the walk estimate, both for
the original flags and after fixing an arbitrary compatible prefix. -/
noncomputable section
namespace Sofic.Flags
open Module
open scoped Classical
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K] [Fintype V] [Fintype (Dual K V)]
  {B : Ctx K V} {s d : ℕ}

abbrev size (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Fintype K]
    (s d : ℕ) : ℝ := number (Fintype.card K) (finrank K V) s d

omit [FiniteDimensional K V] [Fintype K] in
def next (B : Ctx K V) (a : Arr K V d) := blocks (inc B a) d

theorem blocks_pos (h : Valid B s) (hq : Fintype.card K = 2^20)
    (dim : 2*s+2*d ≤ finrank K V) : (blocks B d).Nonempty := by
  rw [Finset.card_pos.symm,count_valid h]
  exact_mod_cast number_pos hq dim

theorem regular (h : Valid B s) (hq : Fintype.card K = 2^20)
    (dim : 2*s+4*d ≤ finrank K V) :
    Regular (blocks B d) (next B) (size K V (s+d) d) where
  pos := number_pos hq (by omega)
  sub a _ b hb := mem_blocks.mpr (ext_mono le_sup_left (mem_blocks.mp hb))
  deg a ha := by unfold next; rw [count_valid (valid_inc h (mem_blocks.mp ha))]
  sym a ha b hb := by
    unfold next
    simp only [mem_blocks] at *
    exact ⟨swap h.1 ha,swap h.1 hb⟩

theorem minorize (h : Valid B s) (hq : Fintype.card K = 2^20)
    (dim : 2*s+6*d ≤ finrank K V) (a b : Arr K V d) :
    (1-(1/500:ℝ)^2) * size K V (s+d) d ^ 2 ≤
      ((blocks B d).card:ℝ) * ((next B a ∩ next B b).card:ℝ) := by
  have H := count_low B hq (show 2*s+2*d ≤ finrank K V by omega) h.2.1.le h.2.2.le
  have J := common_low h hq dim a b
  have p := rate_pos
  refine le_trans ?_ (mul_le_mul H J (by unfold vol; positivity) (by positivity))
  rw [mul_mul_mul_comm rate,vol_eq _ _ _ _ (by omega)]
  apply mul_le_mul (by norm_num [rate]) _ (sq_nonneg _) (by positivity)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (upper_num _ _ _ _) 2

theorem walk_after (h : Valid B s) (hq : Fintype.card K = 2^20)
    (dim : 2*s+6*d ≤ finrank K V) :
    GoodWalk (blocks B d) (next B) (size K V (s+d) d) :=
  (regular h hq (by omega)).mix (blocks_pos h hq (by omega))
    (fun a _ b _ => minorize h hq dim a b)

/-- Lemma 5 in sums over ordered compatible pairs. The two marginal identities
are the fields first and second of the returned regularity assertion. -/
theorem lemma5 (hq : Fintype.card K = 2^20) (dim : 6*d ≤ finrank K V) :
    (blocks (⊥ : Ctx K V) d).Nonempty ∧
    Regular (blocks (⊥ : Ctx K V) d) (next ⊥) (size K V d d) ∧
    GoodWalk (blocks (⊥ : Ctx K V) d) (next ⊥) (size K V d d) := by
  have h := valid_bot (K := K) (V := V)
  refine ⟨blocks_pos h hq (by omega),?_,?_⟩
  · simpa only [zero_add] using regular h hq (d := d) (by omega)
  · simpa only [zero_add] using walk_after h hq (d := d) (by omega)

end Sofic.Flags
end

/-! ## Sofic.Changes -/

/-! Changes of variables on compatible ordered pairs. -/
noncomputable section
namespace Sofic.Flags
open Module Submodule
open scoped Classical

variable {A C : Type*}

theorem reindex_self (S : Finset A) (f : A → A)
    (into : ∀ a ∈ S, f a ∈ S) (inj : Function.Injective f) (g : A → ℝ) :
    ∑ a ∈ S, g (f a) = ∑ a ∈ S, g a := by
  have e : S.image f = S := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr into) (Finset.card_image_of_injective S inj).ge
  exact (Finset.sum_image (f := g) (s := S) inj.injOn).symm.trans (by rw [e])

def links [Fintype C] (S : Finset A) (N : A → Finset C) :=
  (S ×ˢ Finset.univ).filter (fun z => z.2 ∈ N z.1)

@[simp] theorem mem_links [Fintype C] {S : Finset A} {N : A → Finset C} {a : A} {b : C} :
    (a,b) ∈ links S N ↔ a ∈ S ∧ b ∈ N a := by simp [links]

theorem sum_links [Fintype C] (S : Finset A) (N : A → Finset C) (f : A × C → ℝ) :
    ∑ z ∈ links S N, f z = ∑ a ∈ S, ∑ b ∈ N a, f (a,b) := by
  rw [links,Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  exact extend_sum (Finset.subset_univ (N a)) (fun b => f (a,b))

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {B : Ctx K V} {s d : ℕ} {a b : Arr K V d}

theorem inside {C : Ctx K V} : parts a ≤ C ↔
    (∀ i, a.1 i ∈ C.1) ∧ (∀ i, a.2 i ∈ C.2) :=
  and_congr (sp_le _) (sp_le _)

theorem inside_add {C : Ctx K V} (ha : parts a ≤ C) (hb : parts b ≤ C) :
    parts (a+b) ≤ C := by
  rw [inside] at *
  exact ⟨fun i => C.1.add_mem (ha.1 i) (hb.1 i),fun i => C.2.add_mem (ha.2 i) (hb.2 i)⟩

theorem inside_sub {C : Ctx K V} (ha : parts a ≤ C) (hb : parts b ≤ C) :
    parts (a-b) ≤ C := by
  rw [inside] at *
  exact ⟨fun i => C.1.sub_mem (ha.1 i) (hb.1 i),fun i => C.2.sub_mem (ha.2 i) (hb.2 i)⟩

theorem inside_smul {C : Ctx K V} (t : K) (ha : parts a ≤ C) :
    parts (t • a) ≤ C := by
  rw [inside] at *
  exact ⟨fun i => C.1.smul_mem t (ha.1 i),fun i => C.2.smul_mem t (ha.2 i)⟩

theorem shear_context (B : Ctx K V) (a b : Arr K V d) (t : K) :
    inc (inc B (a+t • b)) b = inc (inc B a) b := by
  unfold inc
  apply le_antisymm
  · exact sup_le (sup_le (le_sup_left.trans le_sup_left)
      (inside_add (le_sup_right.trans le_sup_left) (inside_smul t le_sup_right))) le_sup_right
  · have x : parts (a+t • b) ≤ B ⊔ parts (a+t • b) ⊔ parts b := le_sup_right.trans le_sup_left
    have y := inside_sub x (inside_smul t (show parts b ≤ B ⊔ parts (a+t • b) ⊔ parts b from le_sup_right))
    rw [add_sub_cancel_right] at y
    exact sup_le (sup_le (le_sup_left.trans le_sup_left) y) le_sup_right

theorem scale_context (B : Ctx K V) (a b : Arr K V d) {t : K} (h : t ≠ 0) :
    inc (inc B a) (t • b) = inc (inc B a) b := by
  unfold inc
  apply le_antisymm (sup_le le_sup_left (inside_smul _ le_sup_right))
  have x := inside_smul t⁻¹ (show parts (t • b) ≤ B ⊔ parts a ⊔ parts (t • b) from le_sup_right)
  rw [inv_smul_smul₀ h] at x
  exact sup_le le_sup_left x

theorem double_context (B : Ctx K V) (a b : Arr K V d) {t u : K} (h : t ≠ u) :
    inc (inc B (a+t • b)) (a+u • b) = inc (inc B a) b := by
  have e : a+u • b = ((u-t) • b) + (1:K) • (a+t • b) := by
    rw [one_smul,_root_.sub_smul u t b]; abel
  rw [e,inc_comm,shear_context,inc_comm,scale_context _ _ _ (sub_ne_zero.mpr h.symm),shear_context]

variable [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem restrict_orth {C : Ctx K V} (h : B ≤ C) (e : Orth C) : Orth B :=
  h.2.trans (e.trans (dualAnnihilator_anti h.1))

omit [FiniteDimensional K V] in
theorem ext_back (v : Valid B s) (h : Valid (inc B a) (s+d)) : Ext B a := by
  rw [ext_iff v.1]
  exact ⟨h.1,h.2.1.trans (congrArg (· + d) v.2.1.symm),h.2.2.trans (congrArg (· + d) v.2.2.symm)⟩

theorem pair_iff (v : Valid B s) :
    Ext B a ∧ Ext (inc B a) b ↔ Valid (inc (inc B a) b) (s+d+d) := by
  constructor
  · exact fun h => valid_inc (valid_inc v h.1) h.2
  · intro h
    have u : Valid (inc B a) (s+d) := by
      refine ⟨restrict_orth le_sup_left h.1,?_,?_⟩
      · have x := grow_le B.1 a.1
        have y := grow_le (inc B a).1 b.1
        change finrank K (inc B a).1 ≤ finrank K B.1 + d at x
        change finrank K (inc (inc B a) b).1 ≤ finrank K (inc B a).1 + d at y
        have := v.2.1
        have := h.2.1
        omega
      · have x := grow_le B.2 a.2
        have y := grow_le (inc B a).2 b.2
        change finrank K (inc B a).2 ≤ finrank K B.2 + d at x
        change finrank K (inc (inc B a) b).2 ≤ finrank K (inc B a).2 + d at y
        have := v.2.2
        have := h.2.2
        omega
    exact ⟨ext_back v u,ext_back u h⟩

variable [Fintype V] [Fintype (Dual K V)]
omit [FiniteDimensional K V] in
def edges (B : Ctx K V) (d : ℕ) := links (blocks B d) (next B)
theorem edge_iff (v : Valid B s) : (a,b) ∈ edges B d ↔ Valid (inc (inc B a) b) (s+d+d) := by
  rw [edges,mem_links,next,mem_blocks,mem_blocks,pair_iff v]

theorem shear_sum_eq (v : Valid B s) (t : K) (f : Arr K V d → Arr K V d → ℝ) :
    ∑ a ∈ blocks B d, ∑ b ∈ next B a, f (a+t • b) b =
      ∑ a ∈ blocks B d, ∑ b ∈ next B a, f a b := by
  have H := reindex_self (edges B d) (fun z => (z.1+t • z.2,z.2)) (by
    rintro ⟨a,b⟩ hab
    rw [edge_iff v,shear_context]
    exact (edge_iff v).mp hab) (by
    rintro ⟨a,b⟩ ⟨c,e⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h,rfl⟩ := h
    rw [add_right_cancel h]) (fun z => f z.1 z.2)
  simpa only [edges,sum_links] using H

theorem double_sum_eq (v : Valid B s) {t u : K} (e : t ≠ u)
    (f : Arr K V d → Arr K V d → ℝ) :
    ∑ a ∈ blocks B d, ∑ b ∈ next B a, f (a+t • b) (a+u • b) =
      ∑ a ∈ blocks B d, ∑ b ∈ next B a, f a b := by
  have H := reindex_self (edges B d) (fun z => (z.1+t • z.2,z.1+u • z.2)) (by
    rintro ⟨a,b⟩ hab
    rw [edge_iff v,double_context _ _ _ e]
    exact (edge_iff v).mp hab) (by
    rintro ⟨a,b⟩ ⟨c,w⟩ h
    simp only [Prod.mk.injEq] at h
    have m : (t-u) • b = (t-u) • w := by
      rw [_root_.sub_smul t u b,_root_.sub_smul t u w,← add_sub_add_left_eq_sub (t • b) (u • b) a,h.1,h.2,
        add_sub_add_left_eq_sub]
    have n := congrArg (fun z : Arr K V d => (t-u)⁻¹ • z) m
    simp only [inv_smul_smul₀ (sub_ne_zero.mpr e)] at n
    subst w
    rw [add_right_cancel h.1]) (fun z => f z.1 z.2)
  simpa only [edges,sum_links] using H
end Sofic.Flags
end

/-! ## Sofic.Conditional -/

/-! Conditional expectations in the graph of compatible pairs after a fixed prefix.
The second neighbour set depends on both earlier vertices. -/
noncomputable section
namespace Sofic.Flags
open scoped Classical
variable {A : Type*} [Fintype A]
def trials (S : Finset A) (N : A → Finset A) (M : A → A → Finset A) :=
  links (links S N) (fun z => M z.1 z.2)

variable {S : Finset A} {N : A → Finset A} {M : A → A → Finset A} {k l : ℝ}

@[simp] theorem mem_trials {a b c : A} :
    ((a,b),c) ∈ trials S N M ↔ (a ∈ S ∧ b ∈ N a) ∧ c ∈ M a b := by simp [trials]

abbrev leftV (z : ↥(trials S N M)) : A := z.val.1.1
abbrev midV (z : ↥(trials S N M)) : A := z.val.1.2
abbrev endV (z : ↥(trials S N M)) : A := z.val.2

def lawSum (S : Finset A) (N : A → Finset A) (M : A → A → Finset A)
    (F : A → A → A → ℝ) :=
  avg (fun _ : ↥(trials S N M) => 1) (fun z => F (leftV z) (midV z) (endV z))

theorem law_sum (F : A → A → A → ℝ) :
    lawSum S N M F = ∑ a ∈ S, ∑ b ∈ N a, ∑ c ∈ M a b, F a b c := by
  let f (z : (A × A) × A) := F z.1.1 z.1.2 z.2
  simp only [lawSum,avg,one_mul]
  change ∑ z : ↥(trials S N M), f z.val = _
  rw [show (∑ z : ↥(trials S N M), f z.val) = ∑ z ∈ trials S N M, f z from
    Finset.sum_attach _ f,trials,sum_links,sum_links]

theorem marginal (reg : ∀ a ∈ S, Regular (N a) (M a) l)
    (F : A → A → ℝ) :
    lawSum S N M (fun a b _ => F a b) = l * ∑ a ∈ S, ∑ b ∈ N a, F a b := by
  rw [law_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => (reg a ha).first (F a)

theorem average_bound (R : Regular S N k) (reg : ∀ a ∈ S, Regular (N a) (M a) l)
    (mix : ∀ a ∈ S, GoodWalk (N a) (M a) l)
    (F : A → A → ℝ) (H : A → ℝ) (h : ∀ a ∈ S, ∑ b ∈ N a, F a b = k * H a) :
    lawSum S N M (fun a b c => F a b * F a c) ≤
      lawSum S N M (fun a _ _ => H a^2) + 1/500 * lawSum S N M (fun a b _ => F a b^2) := by
  rw [law_sum,marginal reg,marginal reg,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  have b := (reg a ha).uncenter (mix a ha) (F a) (H a) (by rw [R.deg a ha,h a ha])
  rw [Finset.sum_const,nsmul_eq_mul]
  exact b

omit [Fintype A] in
theorem moment (R : Regular S N k) (F : A → A → ℝ) (H : A → ℝ)
    (h : ∀ a ∈ S, ∑ b ∈ N a, F a b = k * H a) :
    ∑ a ∈ S, ∑ b ∈ N a, F a b * H a = ∑ a ∈ S, ∑ _ ∈ N a, H a^2 := by
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_mul,h a ha,Finset.sum_const,nsmul_eq_mul,R.deg a ha]
  ring

theorem center_left (R : Regular S N k) (reg : ∀ a ∈ S, Regular (N a) (M a) l)
    (lp : 0 < l) (F : A → A → ℝ) (H : A → ℝ)
    (h : ∀ a ∈ S, ∑ b ∈ N a, F a b = k * H a)
    (z : lawSum S N M (fun a b _ => F a b) = 0) : ∑ a ∈ S, H a = 0 := by
  rw [marginal reg,Finset.sum_congr (s₁ := S) rfl h,← Finset.mul_sum] at z
  exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left lp.ne')).resolve_left R.pos.ne'

end Sofic.Flags
end

/-! ## Sofic.LemmaSix -/

/-! Lemma 6. The uniform sums below can be divided by the common,
strictly positive number of ordered compatible triples. -/
noncomputable section
namespace Sofic.Flags
open Module
open scoped Classical
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K] [Fintype V] [Fintype (Dual K V)]
  {B : Ctx K V} {s d : ℕ}

omit [FiniteDimensional K V] [Fintype K] in
abbrev later (B : Ctx K V) (a : Arr K V d) := next (inc B a) (d := d)

omit [FiniteDimensional K V] [Fintype K] in
abbrev triples (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [Fintype V] [Fintype (Dual K V)] (d : ℕ) :=
  trials (blocks (⊥ : Ctx K V) d) (next ⊥) (later ⊥)

theorem trials_nonempty (v : Valid B s) (hq : Fintype.card K = 2^20)
    (dim : 2*s+6*d ≤ finrank K V) :
    (trials (blocks B d) (next B) (later B)).Nonempty := by
  obtain ⟨a,ha⟩ := blocks_pos v hq (d := d) (by omega)
  have va := valid_inc v (mem_blocks.mp ha)
  obtain ⟨b,hb⟩ := blocks_pos va hq (d := d) (by omega)
  have vb := valid_inc va (mem_blocks.mp hb)
  obtain ⟨c,hc⟩ := blocks_pos vb hq (d := d) (by omega)
  exact ⟨((a,b),c),mem_trials.mpr ⟨⟨ha,hb⟩,hc⟩⟩

set_option maxHeartbeats 800000 in
theorem plane_after (v : Valid B s) (hq : Fintype.card K = 2^20)
    (dim : 2*s+8*d ≤ finrank K V) (F : Arr K V d → Arr K V d → ℝ)
    (shear : ∀ a ∈ blocks B d, ∀ b ∈ next B a, ∀ t : K, F (a+t • b) b = F a b)
    (zero : lawSum (blocks B d) (next B) (later B) (fun a b _ => F a b) = 0) :
    lawSum (blocks B d) (next B) (later B) (fun a b c => F a b * F a c) ≤
    1/100 * lawSum (blocks B d) (next B) (later B) (fun a b _ => F a b ^ 2) := by
  let S := blocks B d
  let N := next B (d := d)
  let M := later B (d := d)
  let k := size K V (s+d) d
  let l := size K V (s+d+d) d
  have R : Regular S N k := regular v hq (by omega)
  have lp : 0 < l := number_pos hq (by omega)
  have reg (a) (ha : a ∈ S) : Regular (N a) (M a) l :=
    regular (valid_inc v (mem_blocks.mp ha)) hq (by omega)
  have mix (a) (ha : a ∈ S) : GoodWalk (N a) (M a) l :=
    walk_after (valid_inc v (mem_blocks.mp ha)) hq (by omega)
  let H (a : Arr K V d) := (∑ b ∈ N a, F a b) / k
  have mean (a) (_ : a ∈ S) : ∑ b ∈ N a, F a b = k * H a :=
    (mul_div_cancel₀ _ R.pos.ne').symm
  have centered := center_left R reg lp F H mean zero
  have W := walk_after v hq (d := d) (by omega) H centered
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 500) ≤ Fintype.card K by rw [Fintype.card_fin,hq]; norm_num)
  refine shear_bound (p := fun _ : ↥(trials S N M) => 1) (fun _ => zero_le_one)
    (fun z => F (leftV z) (midV z)) (fun z => F (leftV z) (endV z))
    (fun z => H (leftV z)) (fun i z => H (leftV z + t i • midV z))
    (average_bound R reg mix F H mean) ?_ ?_ ?_
  · intro j
    change lawSum S N M (fun a b _ => F a b * H (a+t j • b)) =
      lawSum S N M (fun a _ _ => H a^2)
    rw [marginal reg,marginal reg,← moment R F H mean,
      ← shear_sum_eq v (t j) (fun a b => F a b * H a)]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [shear a ha b hb]
  · intro j
    change lawSum S N M (fun a b _ => H (a+t j • b)^2) =
      lawSum S N M (fun a _ _ => H a^2)
    rw [marginal reg,marginal reg,shear_sum_eq v (t j) (fun a _ => H a^2)]
  · intro i j ij
    change lawSum S N M (fun a b _ => H (a+t i • b) * H (a+t j • b)) ≤
      1/500 * lawSum S N M (fun a _ _ => H a^2)
    rw [marginal reg,marginal reg,double_sum_eq v (t.injective.ne ij) (fun a b => H a * H b),
      R.first (fun a => H a^2)]
    exact (mul_le_mul_of_nonneg_left (abs_le.mp W).2 lp.le).trans_eq (by ring)

/-- Uniform ordered triples of pairs of independent d-lists, with all pairings
zero. Only the values of F on compatible ordered pairs enter this assertion. -/
theorem lemma6 (hq : Fintype.card K = 2^20) (dim : 8*d ≤ finrank K V)
    (F : Arr K V d → Arr K V d → ℝ)
    (shear : ∀ a b, (a,b) ∈ edges (⊥ : Ctx K V) d → ∀ t : K, F (a+t • b) b = F a b)
    (zero : ∑ z ∈ triples K V d, F z.1.1 z.1.2 = 0) :
    (∑ z ∈ triples K V d, F z.1.1 z.1.2 * F z.1.1 z.2) ≤
    1/100 * ∑ z ∈ triples K V d, F z.1.1 z.1.2 ^ 2 := by
  have h := plane_after valid_bot hq (by omega) F (fun a ha b hb => shear a b (mem_links.mpr ⟨ha,hb⟩))
  simp only [triples,trials,sum_links] at zero ⊢
  simp only [law_sum] at h
  exact h zero
end Sofic.Flags
end

/-! ## Sofic.FlagLaw -/

/-! Push forward the uniform law of compatible triples, without requiring the
parametrization of generators by pairs of flags to be injective. -/
noncomputable section
namespace Sofic.Flags
open Module
open scoped Classical
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype V] [Fintype (Dual K V)]
  {d : ℕ} {a b c : Arr K V d}

abbrev Sample (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    [Fintype (Dual K V)] (d : ℕ) := ↥(triples K V d)

theorem triple_iff :
    ((a,b),c) ∈ triples K V d ↔
      Ext ⊥ a ∧ Valid (inc (inc (inc ⊥ a) b) c) (d+d+d) := by
  rw [triples,mem_trials,next,later,next,mem_blocks,mem_blocks,mem_blocks,and_assoc]
  apply and_congr_right
  intro h
  have v := valid_inc valid_bot h
  rw [zero_add] at v
  exact pair_iff v

theorem swap_triple (h : ((a,b),c) ∈ triples K V d) : ((a,c),b) ∈ triples K V d := by
  rw [triple_iff] at *
  rw [inc_comm _ c b]
  exact h

theorem sum_triple (h : ((a,b),c) ∈ triples K V d) : ((a,b),b+c) ∈ triples K V d := by
  rw [triple_iff] at *
  rw [inc_comm _ b (b+c),show b+c=c+(1:K) • b by rw [one_smul,add_comm],shear_context,inc_comm _ c b]
  exact h

def swapPerm (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype V] [Fintype (Dual K V)] (d : ℕ) :
    Equiv.Perm (Sample K V d) where
  toFun z := ⟨((leftV z,endV z),midV z),swap_triple z.property⟩
  invFun z := ⟨((leftV z,endV z),midV z),swap_triple z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [CharP K 2]
omit [Fintype V] [Fintype (Dual K V)] [FiniteDimensional K V] in
theorem sum_twice (x y : Arr K V d) : x+(x+y)=y := by
  have z : x+x=0 := by
    simpa only [one_smul,CharTwo.add_self_eq_zero, zero_smul] using (add_smul (1:K) 1 x).symm
  rw [← add_assoc,z,zero_add]

def sumPerm (K V : Type*) [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype V] [Fintype (Dual K V)] (d : ℕ) :
    Equiv.Perm (Sample K V d) where
  toFun z := ⟨((leftV z,midV z),midV z+endV z),sum_triple z.property⟩
  invFun z := ⟨((leftV z,midV z),midV z+endV z),sum_triple z.property⟩
  left_inv z := Subtype.ext (Prod.ext rfl (sum_twice (midV z) (endV z)))
  right_inv z := Subtype.ext (Prod.ext rfl (sum_twice (midV z) (endV z)))

variable {G : Type*} [Group G] (Z : Arr K V d → Arr K V d → G)

def gens : Set G := {g | ∃ a b, (a,b) ∈ edges (⊥ : Ctx K V) d ∧ Z a b = g}

def firstGen (z : Sample K V d) : ↥(gens Z) :=
  ⟨Z (leftV z) (midV z),leftV z,midV z,mem_links.mpr (mem_trials.mp z.property).1,rfl⟩

omit [CharP K 2] [FiniteDimensional K V] in
theorem uniform_sum (F : Arr K V d → Arr K V d → Arr K V d → ℝ) :
    avg (uniform (Sample K V d)) (fun z => F (leftV z) (midV z) (endV z)) =
    (Fintype.card (Sample K V d) : ℝ)⁻¹ * ∑ z ∈ triples K V d, F z.1.1 z.1.2 z.2 := by
  simp only [avg,uniform,← Finset.mul_sum]
  congr 1
  exact Finset.sum_attach (triples K V d) (fun z => F z.1.1 z.1.2 z.2)
variable [Fintype K]

omit [CharP K 2] [Group G] in
theorem onto_first (hq : Fintype.card K = 2^20) (dim : 8*d ≤ finrank K V) :
    Function.Surjective (firstGen Z) := by
  rintro ⟨_,a,b,h,rfl⟩
  have v := (edge_iff valid_bot).mp h
  obtain ⟨c,hc⟩ := blocks_pos v hq (d := d) (by omega)
  exact ⟨⟨((a,b),c),mem_trials.mpr ⟨mem_links.mp h,hc⟩⟩,rfl⟩

omit [CharP K 2] [Group G] in
theorem gen_mixing (hq : Fintype.card K = 2^20) (dim : 8*d ≤ finrank K V)
    (shear : ∀ a b, (a,b) ∈ edges (⊥ : Ctx K V) d → ∀ t : K, Z (a+t • b) b = Z a b) :
    Mixing (uniform (Sample K V d)) (firstGen Z) (fun z => firstGen Z (swapPerm K V d z)) := by
  haveI : Nonempty (Sample K V d) := (trials_nonempty valid_bot hq (d := d) (V := V)
    (by omega)).to_subtype
  intro f hf
  let F (a b : Arr K V d) := if h : Z a b ∈ gens Z then f ⟨Z a b,h⟩ else 0
  have e (z : Sample K V d) : f (firstGen Z z) = F (leftV z) (midV z) := by
    unfold F
    rw [dif_pos (show Z (leftV z) (midV z) ∈ gens Z from (firstGen Z z).property)]
    rfl
  have sh (a b) (h : (a,b) ∈ edges (⊥ : Ctx K V) d) (t : K) :
      F (a+t • b) b = F a b := by
    unfold F; simp only [shear a b h t]
  have w : 0 < (Fintype.card (Sample K V d):ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  simp only [e] at hf ⊢
  rw [uniform_sum (fun a b _ => F a b)] at hf
  have l := lemma6 hq dim F sh ((mul_eq_zero.mp hf).resolve_left w.ne')
  change avg (uniform (Sample K V d)) (fun z => F (leftV z) (midV z)*F (leftV z) (endV z)) ≤
    1/100 * avg (uniform (Sample K V d)) (fun z => F (leftV z) (midV z)*F (leftV z) (midV z))
  rw [uniform_sum (fun a b c => F a b*F a c),uniform_sum (fun a b _ => F a b*F a b)]
  simp only [← sq]
  exact (mul_le_mul_of_nonneg_left l w.le).trans_eq (by ring)

def flagLaw (hq : Fintype.card K = 2^20) (dim : 8*d ≤ finrank K V)
    (inv : ∀ a b, (a,b) ∈ edges (⊥ : Ctx K V) d → Z a b * Z a b = 1)
    (prod : ∀ a b c, ((a,b),c) ∈ triples K V d → Z a b * Z a c = Z a (b+c))
    (shear : ∀ a b, (a,b) ∈ edges (⊥ : Ctx K V) d → ∀ t : K, Z (a+t • b) b = Z a b)
    (gen : Subgroup.closure (gens Z) = ⊤) :
    TripleLaw (Sample K V d) ↥(gens Z) G := by
  haveI : Nonempty (Sample K V d) := (trials_nonempty valid_bot hq (d := d) (V := V)
    (by omega)).to_subtype
  let σ := swapPerm K V d
  let τ := sumPerm K V d
  let s := firstGen Z
  let t (z) := s (σ z)
  let u (z) := t (τ z)
  refine uniformLaw Subtype.val ?_ ?_ s t u (onto_first Z hq dim) ?_ σ τ
    (fun _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) (gen_mixing Z hq dim shear)
  · rintro ⟨_,a,b,h,rfl⟩; exact inv _ _ h
  · rw [Subtype.range_val]; exact gen
  · exact fun z => prod (leftV z) (midV z) (endV z) z.property
  · intro z
    apply Subtype.ext
    change Z (leftV z) (endV z + midV z) = Z (leftV z) (midV z + endV z)
    rw [add_comm]
end Sofic.Flags
end

/-! ## Sofic.FlagMatrices -/

/-! The two descriptions of the generators agree. All elementary
membership assertions hold over arbitrary, possibly noncommutative algebras. -/
noncomputable section
namespace Sofic.Flags
open Matrix Module Submodule
open scoped Classical
variable {n K R : Type*} [Fintype n] [DecidableEq n] [Field K] [Ring R] [Algebra K R]
  {d : ℕ}

abbrev Lists (K n : Type*) [Field K] (d : ℕ) := Arr K (n → K) d
def coeff (φ : Dual K (n → K)) (j : n) := φ (Pi.single j 1)

def mat (a : Lists K n d) : Arrays.Pair n (Fin d) K :=
  (Matrix.of fun j i => a.1 i j, Matrix.of fun i j => coeff (a.2 i) j)

theorem pairing (φ : Dual K (n → K)) (v : n → K) : coeff φ ⬝ᵥ v = φ v := by
  have e : ∑ i, v i • (Pi.single i (1:K) : n → K) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← e,map_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

omit [Fintype n] in
theorem mat_add (a b : Lists K n d) : mat (a+b) = mat a + mat b := by
  apply Prod.ext <;> ext <;> rfl

omit [Fintype n] in
theorem mat_smul (t : K) (a : Lists K n d) : mat (t • a) = t • mat a := by
  apply Prod.ext <;> ext <;> rfl

theorem pair_zero {a b : Lists K n d}
    (h : sp K a.2 ≤ (sp K b.1).dualAnnihilator) : Arrays.zeroPair (mat a) (mat b) := by
  unfold Arrays.zeroPair
  ext i j
  change coeff (a.2 i) ⬝ᵥ b.1 j = 0
  rw [pairing]
  exact ((sp K b.1).mem_dualAnnihilator _).mp (h (mem_sp K a.2 i)) _ (mem_sp K b.1 j)

variable (r : Fin d → R)

omit [Fintype n] in
theorem split_B (a b : Lists K n d) : Arrays.B r (mat a) (mat b) =
    ∑ i, outer (a.1 i) (coeff (b.2 i)) (r i) := by
  ext j k
  rw [Arrays.B,Matrix.mul_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal,Matrix.map_apply,Matrix.map_apply,outer_entry,
    Algebra.smul_def,map_mul]
  change algebraMap K R (a.1 i j) * r i * algebraMap K R (coeff (b.2 i) k) = _
  rw [mul_assoc,← Algebra.commutes,← mul_assoc]

theorem B_good (a b : Lists K n d) (h : Arrays.zeroPair (mat b) (mat a)) :
    InEL (1+Arrays.B r (mat a) (mat b)) := by
  have e (i j : Fin d) : coeff (b.2 i) ⬝ᵥ a.1 j = 0 := by
    exact congrArg (fun M : Matrix (Fin d) (Fin d) K => M i j) h
  rw [split_B]
  apply inEL_sum _ _ (fun i => rank_one _ _ (e i i) _)
  intro i j
  rw [outer_mul,e,zero_smul,outer_zero]

variable [Fintype K] [Fintype (Dual K (n → K))]

theorem zeros {a b : Lists K n d} (h : (a,b) ∈ edges (⊥ : Ctx K (n → K)) d) :
    Arrays.zeroPair (mat a) (mat a) ∧ Arrays.zeroPair (mat b) (mat b) ∧
    Arrays.zeroPair (mat b) (mat a) ∧ Arrays.zeroPair (mat a) (mat b) := by
  have q := ((edge_iff valid_bot).mp h).1
  unfold Orth inc at q
  simp only [bot_sup_eq,Prod.snd_sup,Prod.fst_sup,parts] at q
  exact ⟨pair_zero (le_sup_left.trans (q.trans (dualAnnihilator_anti le_sup_left))),
    pair_zero (le_sup_right.trans (q.trans (dualAnnihilator_anti le_sup_right))),
    pair_zero (le_sup_right.trans (q.trans (dualAnnihilator_anti le_sup_left))),
    pair_zero (le_sup_left.trans (q.trans (dualAnnihilator_anti le_sup_right)))⟩

theorem S_good {a b : Lists K n d} (h : (a,b) ∈ edges (⊥ : Ctx K (n → K)) d) :
    InEL (Arrays.S r (mat a) (mat b)) := by
  obtain ⟨_,bb,ba,ab⟩ := zeros h
  exact (B_good r a b ba).add (B_good r b a ab) (Arrays.vanishes _ _ _ _ _ bb)

def generator (a b : Lists K n d) : EL n R :=
  if h : (a,b) ∈ edges (⊥ : Ctx K (n → K)) d then (S_good r h).choose else 1

theorem gen_val {a b : Lists K n d} (h : (a,b) ∈ edges (⊥ : Ctx K (n → K)) d) :
    (generator r a b).val.val = Arrays.S r (mat a) (mat b) := by
  rw [generator,dif_pos h]
  exact (S_good r h).choose_spec

variable [CharP K 2]

theorem gen_inv (a b : Lists K n d) (h : (a,b) ∈ edges (⊥ : Ctx K (n → K)) d) :
    generator r a b * generator r a b = 1 := by
  obtain ⟨aa,bb,ba,ab⟩ := zeros h
  apply Subtype.ext; apply Units.ext
  change (generator r a b).val.val * (generator r a b).val.val = 1
  rw [gen_val r h,Arrays.involution _ _ _ ba bb aa ab]

omit [CharP K 2] in
theorem gen_prod (a b c : Lists K n d) (h : ((a,b),c) ∈ triples K (n → K) d) :
    generator r a b * generator r a c = generator r a (b+c) := by
  have e : (a,b) ∈ edges (⊥ : Ctx K (n → K)) d := mem_links.mpr (mem_trials.mp h).1
  have f : (a,c) ∈ edges (⊥ : Ctx K (n → K)) d := mem_links.mpr (mem_trials.mp (swap_triple h)).1
  have g : (a,b+c) ∈ edges (⊥ : Ctx K (n → K)) d :=
    mem_links.mpr (mem_trials.mp (swap_triple (sum_triple h))).1
  have p := mem_trials.mp h
  have bc : (b,c) ∈ edges (⊥ : Ctx K (n → K)) d := by
    apply mem_links.mpr
    refine ⟨mem_blocks.mpr (ext_mono bot_le (mem_blocks.mp p.1.2)),mem_blocks.mpr ?_⟩
    exact ext_mono (sup_le_sup bot_le le_rfl) (mem_blocks.mp p.2)
  apply Subtype.ext; apply Units.ext
  change (generator r a b).val.val * (generator r a c).val.val = (generator r a (b+c)).val.val
  rw [gen_val r e,gen_val r f,gen_val r g,mat_add]
  exact Arrays.triple _ _ _ _ (zeros e).2.2.1 (zeros bc).2.2.2 (zeros e).1 (zeros f).2.2.2

theorem gen_shear (a b : Lists K n d) (h : (a,b) ∈ edges (⊥ : Ctx K (n → K)) d) (t : K) :
    generator r (a+t • b) b = generator r a b := by
  have e : (a+t • b,b) ∈ edges (⊥ : Ctx K (n → K)) d := by
    rw [edge_iff valid_bot,shear_context]
    exact (edge_iff valid_bot).mp h
  apply Subtype.ext; apply Units.ext
  rw [gen_val r e,gen_val r h,mat_add,mat_smul,Arrays.shear]

def matrixLaw (hq : Fintype.card K = 2^20) (dim : 8*d ≤ Fintype.card n)
    (gen : Subgroup.closure (gens (generator (K := K) (n := n) r)) = ⊤) :
    TripleLaw (Sample K (n → K) d) ↥(gens (generator (K := K) (n := n) r)) (EL n R) :=
  flagLaw (generator r) hq (by simpa using dim) (gen_inv r) (gen_prod r) (gen_shear r) gen
end Sofic.Flags
end

/-! ## Sofic.Coordinates -/

/-! Complete two prescribed positions to disjoint coordinate lists.
Independent nonzero rescaling preserves compatibility. -/
noncomputable section
namespace Sofic.Flags
open Module Submodule
open scoped Classical
variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] {d : ℕ}

abbrev Two (d : ℕ) := Fin d ⊕ Fin d

structure Slots (n : Type*) (d : ℕ) where
  x : Two d ↪ n
  y : Two d ↪ n
  disj : ∀ i j, x i ≠ y j

theorem slots_at (dim : 4*d ≤ Fintype.card n) (i : Fin d) {j k : n} (e : j ≠ k) :
    ∃ p : Slots n d, p.x (.inl i) = j ∧ p.y (.inr i) = k := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Two d ⊕ Two d) ≤ Fintype.card n by
      simp only [Two,Fintype.card_sum,Fintype.card_fin]; omega)
  let a : Two d ⊕ Two d := .inl (.inl i)
  let b : Two d ⊕ Two d := .inr (.inr i)
  let g := f.trans (Equiv.swap (f a) j).toEmbedding
  have ga : g a = j := Equiv.swap_apply_left _ _
  have gb : j ≠ g b := ga ▸ g.injective.ne (show a ≠ b by simp [a,b])
  let h := g.trans (Equiv.swap (g b) k).toEmbedding
  refine ⟨⟨⟨fun u => h (.inl u),fun _ _ q => Sum.inl.inj (h.injective q)⟩,
    ⟨fun u => h (.inr u),fun _ _ q => Sum.inr.inj (h.injective q)⟩,
    fun u v => h.injective.ne (by simp)⟩,?_,?_⟩
  · change Equiv.swap (g b) k (g a) = j
    rw [ga,Equiv.swap_apply_of_ne_of_ne gb e]
  · exact Equiv.swap_apply_left _ _

def axis (K : Type*) [Field K] (i : n) : n → K := Pi.single i 1
def coord (K : Type*) [Field K] (i : n) : Dual K (n → K) := LinearMap.proj i

omit [Fintype n] in
theorem axis_at (i j : n) : axis K i j = if j=i then (1:K) else 0 := by
  simp [axis,Pi.single_apply]

omit [Fintype n] in
theorem axis_eval (i j : n) : coord K i (axis K j) = if i=j then (1:K) else 0 :=
  axis_at _ _

omit [Fintype n] in
theorem coeff_coord (i : n) : coeff (coord K i) = axis K i := by
  funext j
  change coord K i (axis K j) = _
  by_cases h : i=j <;> simp [axis_eval,axis_at,h,Ne.symm]

variable (p : Slots n d) (w : Two d → K)

def vectors (i : Two d) := w i • axis K (p.x i)
def forms (K : Type*) [Field K] (p : Slots n d) (i : Two d) := coord K (p.y i)

omit [Fintype n] in
theorem indep_vectors (hw : ∀ i, w i ≠ 0) : LinearIndependent K (vectors p w) := by
  rw [Fintype.linearIndependent_iff]
  intro f h i
  have q := congrFun h (p.x i)
  simp only [Finset.sum_apply,vectors,Pi.smul_apply,smul_eq_mul,axis_at,p.x.injective.eq_iff,
    mul_ite,mul_zero,mul_one,Finset.sum_ite_eq,Finset.mem_univ,if_true,Pi.zero_apply] at q
  exact (mul_eq_zero.mp q).resolve_right (hw i)

omit [Fintype n] in
theorem indep_forms : LinearIndependent K (forms K p) := by
  rw [Fintype.linearIndependent_iff]
  intro f h i
  have q := congrArg (fun z : Dual K (n → K) => z (axis K (p.y i))) h
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,forms,axis_eval,p.y.injective.eq_iff,
    smul_eq_mul,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    LinearMap.zero_apply] at q
  exact q

omit [Fintype n] in
theorem cross_slots (i j : Two d) : forms K p i (vectors p w j) = 0 := by
  rw [vectors,map_smul,forms,axis_eval,if_neg (p.disj j i).symm,smul_zero]

def firstList : Lists K n d :=
  (fun i => vectors p w (.inl i),fun i => forms K p (.inl i))
def secondList : Lists K n d :=
  (fun i => vectors p w (.inr i),fun i => forms K p (.inr i))

theorem span_halves {W : Type*} [AddCommGroup W] [Module K W] (x : Two d → W) :
    sp K (fun i => x (.inl i)) ⊔ sp K (fun i => x (.inr i)) = span K (Set.range x) := by
  have e : Sum.elim (fun i => x (.inl i)) (fun i => x (.inr i)) = x := by
    funext j; cases j <;> rfl
  unfold sp
  rw [← Submodule.span_union,← Set.Sum.elim_range,e]

theorem slot_pair [Fintype K] [Fintype (Dual K (n → K))] (hw : ∀ i, w i ≠ 0) :
    (firstList p w,secondList p w) ∈ edges (⊥ : Ctx K (n → K)) d := by
  rw [edge_iff valid_bot,inc,inc,bot_sup_eq]
  simp only [Valid,Orth,parts,firstList,secondList,Prod.snd_sup,Prod.fst_sup,
    span_halves,zero_add]
  refine ⟨?_,?_,?_⟩
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    have h : span K (Set.range (vectors p w)) ≤ LinearMap.ker (forms K p i) := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact cross_slots p w i j
    exact fun x hx => h hx
  · rw [span_halves (vectors p w),finrank_span_eq_card (indep_vectors p w hw)]; simp [Two]
  · rw [span_halves (forms K p),finrank_span_eq_card (indep_forms (K := K) p)]; simp [Two]

end Sofic.Flags
end

/-! ## Sofic.Isolate -/

/-! Isolating one elementary generator as a product of two flag generators. -/
noncomputable section
namespace Sofic.Flags
open Matrix Module
open scoped Classical
variable {n K R : Type*} [Fintype n] [DecidableEq n] [Field K] [Ring R] [Algebra K R] {d : ℕ}

omit [Fintype n] in
theorem outer_coord (j k : n) (x : K) (r : R) :
    outer (x • axis K j) (axis K k) r = single j k (x • r) := by
  ext a b
  by_cases u : j=a <;> by_cases v : k=b
  · subst a; subst b; simp [outer_entry,axis_at]
  · subst a; simp [outer_entry,axis_at,Matrix.single,v,Ne.symm v]
  · subst b; simp [outer_entry,axis_at,Matrix.single,u,Ne.symm u]
  · simp [outer_entry,axis_at,Matrix.single,u,Ne.symm u]

variable (p : Slots n d) (r : Fin d → R)

def sparse (w : Two d → K) : Matrix n n R :=
  ∑ i : Two d, single (p.x i) (p.y (Sum.swap i)) (w i • Sum.elim r r i)

omit [Fintype n] in
theorem sparse_add (u v : Two d → K) :
    sparse p r u + sparse p r v = sparse p r (u+v) := by
  simp only [sparse,Pi.add_apply,add_smul,single_add,Finset.sum_add_distrib]

theorem sparse_mul (u v : Two d → K) : sparse p r u * sparse p r v = 0 := by
  unfold sparse
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j _
  exact Matrix.single_mul_single_of_ne _ _ _ _ (p.disj j (Sum.swap i)).symm _

omit [Fintype n] in
theorem sparse_single (i : Fin d) (x : K) :
    sparse p r (Pi.single (.inl i) x) =
      single (p.x (.inl i)) (p.y (.inr i)) (x • r i) := by
  unfold sparse
  rw [Finset.sum_eq_single (Sum.inl i)]
  · rw [Pi.single_eq_same]; rfl
  · intro j _ h; rw [Pi.single_eq_of_ne h,zero_smul,single_zero]
  · simp

omit [Fintype n] in
theorem sparse_formula (w : Two d → K) :
    Arrays.X r (mat (firstList p w)) (mat (secondList p w)) = sparse p r w := by
  rw [Arrays.X,split_B,split_B,sparse,Fintype.sum_sum_type]
  simp only [firstList,secondList,vectors,forms,coeff_coord,outer_coord,Sum.swap,
    Sum.elim_inl,Sum.elim_inr]

variable [Fintype K]

theorem two_nonzero (hq : Fintype.card K = 2^20) (t : K) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a+b=t := by
  have e := Finset.card_insert_le (0:K) ({t} : Finset K)
  rw [Finset.card_singleton] at e
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (insert 0 ({t} : Finset K)).card < (Finset.univ : Finset K).card by
      rw [Finset.card_univ,hq]; omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
  exact ⟨a,t-a,ha.1,sub_ne_zero.mpr (Ne.symm ha.2),by abel⟩

variable [CharP K 2] [Fintype (Dual K (n → K))]

theorem isolate (hq : Fintype.card K = 2^20) (dim : 4*d ≤ Fintype.card n)
    (i : Fin d) (x : K) : AllPositions
      (Subgroup.closure (gens (generator (K := K) (n := n) r))) (x • r i) := by
  intro j k jk
  obtain ⟨p,hj,hk⟩ := slots_at dim i jk
  obtain ⟨a,b,ha,hb,e⟩ := two_nonzero hq x
  let w (a : K) (t : Two d) := if t = .inl i then a else 1
  let g (a : K) := generator r (firstList p (w a)) (secondList p (w a))
  have ok (c : K) (hc : c ≠ 0) : (firstList p (w c),secondList p (w c)) ∈
      edges (⊥ : Ctx K (n → K)) d := slot_pair p _ (fun t => by unfold w; split <;> simp [hc])
  have val (c : K) (hc : c ≠ 0) : (g c).val.val = 1 + sparse p r (w c) := by
    unfold g
    rw [gen_val r (ok c hc),Arrays.S,sparse_formula]
  have add : w a + w b = Pi.single (.inl i) x := by
    funext t
    by_cases h : t = .inl i
    · subst t; simp [w,e]
    · simp [w,h,CharTwo.add_self_eq_zero]
  have product : g a * g b = elem jk (x • r i) := by
    apply Subtype.ext; apply Units.ext
    change (g a).val.val * (g b).val.val = 1 + single j k (x • r i)
    rw [val _ ha,val _ hb,Matrix.add_mul,one_mul,Matrix.mul_add,mul_one,sparse_mul,add_zero,
      add_assoc,add_comm (sparse p r (w b)),sparse_add,add,sparse_single,hj,hk]
  rw [← product]
  exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨_,_,ok a ha,rfl⟩)
    (Subgroup.subset_closure ⟨_,_,ok b hb,rfl⟩)
end Sofic.Flags
end

/-! ## Sofic.Transfer -/

/-! Proposition 7 and Corollary 8, including production of the law. -/
noncomputable section
namespace Sofic
open Module Flags
variable {K R G : Type} [Field K] [CharP K 2] [Fintype K] [Ring R] [Algebra K R] [Group G]
  {m d : ℕ}

def HasLaw (G : Type) [Group G] : Prop :=
  ∃ (Ω S : Type) (_ : Fintype Ω), Nonempty (TripleLaw Ω S G)

theorem HasLaw.fg (h : HasLaw G) : Group.FG G := by
  obtain ⟨Ω,S,_,⟨T⟩⟩ := h
  haveI : Finite S := Finite.of_surjective T.s (fun a =>
    let ⟨i,_,e⟩ := T.support a; ⟨i,e⟩)
  apply Group.fg_iff.mpr
  refine ⟨Set.range T.gen,top_unique ?_,Set.finite_range _⟩
  have inc : Submonoid.closure (Set.range T.gen) ≤ (Subgroup.closure (Set.range T.gen)).toSubmonoid :=
    Submonoid.closure_le.mpr (fun _ hx => Subgroup.subset_closure hx)
  rw [T.generates] at inc
  exact fun x _ => inc (Submonoid.mem_top x)

omit [CharP K 2] in
def dualFintype (K : Type) [Field K] [Fintype K] (m : ℕ) :
    Fintype (Dual K (Fin m → K)) :=
  Fintype.ofEquiv _ (Module.finBasis K (Dual K (Fin m → K))).equivFun.toEquiv.symm

theorem proposition7 (hq : Fintype.card K = 2^20) (dim : 8*d ≤ m)
    (r : Fin d → R) (unit : ∃ i, r i = 1) (span : Algebra.adjoin K (Set.range r) = ⊤) :
    HasLaw (EL (Fin m) R) := by
  letI := dualFintype K m
  let U := Subgroup.closure (gens (generator (K := K) (n := Fin m) r))
  have el (i : Fin d) (x : K) : AllPositions U (x • r i) :=
    isolate r hq (by rw [Fintype.card_fin]; omega) i x
  obtain ⟨i,hi⟩ := unit
  have H (x : R) : AllPositions U x := by
    have mem : x ∈ Algebra.adjoin K (Set.range r) := by rw [span]; trivial
    induction mem using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      simpa only [one_smul] using el j 1
    | algebraMap a =>
      rw [Algebra.algebraMap_eq_smul_one,← hi]
      exact el i a
    | add x y _ _ hx hy =>
      intro j k jk
      rw [elem_add]
      exact U.mul_mem (hx j k jk) (hy j k jk)
    | mul x y _ _ hx hy => exact hx.mul hy (third_fin (by have := i.isLt; omega))
  have full : U = ⊤ := elementary_span U (fun j k jk x => H x j k jk)
  exact ⟨_,_,_,⟨matrixLaw r hq (by rw [Fintype.card_fin]; exact dim) full⟩⟩

theorem law_group_ring (hq : Fintype.card K = 2^20) (dim : 8*(d+1) ≤ m)
    (x : Fin d → G) (gen : Submonoid.closure (Set.range x) = ⊤) :
    HasLaw (EL (Fin m) (MonoidAlgebra K G)) := by
  letI := dualFintype K m
  let w : Fin (d+1) → G := Fin.cons 1 x
  let r (i : Fin (d+1)) := MonoidAlgebra.single (w i) (1:K)
  let U := Subgroup.closure (gens (generator (K := K) (n := Fin m) r))
  have el (i : Fin (d+1)) (a : K) : AllPositions U (MonoidAlgebra.single (w i) a) := by
    have h : AllPositions U (a • r i) := isolate r hq (by rw [Fintype.card_fin]; omega) i a
    simpa only [r,MonoidAlgebra.smul_single,smul_eq_mul,mul_one] using h
  have full : U = ⊤ := by
    apply group_ring_span U (third_fin (by omega)) (Set.range x) gen
    · rintro _ ⟨i,rfl⟩ a
      simpa only [w,Fin.cons_succ] using el i.succ a
    · intro a; exact el 0 a
  exact ⟨_,_,_,⟨matrixLaw r hq (by rw [Fintype.card_fin]; exact dim) full⟩⟩

theorem corollary8 (hq : Fintype.card K = 2^20) (dim : 8*(d+1) ≤ m)
    (x : Fin d → G) (gen : Submonoid.closure (Set.range x) = ⊤)
    (perfect : commutator G = ⊤) (sof : LinearlySofic (EL (Fin m) (MonoidAlgebra K G))) :
    Hyperlinear G := by
  obtain ⟨_,_,_,⟨T⟩⟩ := law_group_ring hq dim x gen
  obtain ⟨sizes,ω,h,free,π,sep⟩ := proposition4 T sof
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  let k : Fin m := ⟨2,by omega⟩
  have ij : i ≠ j := by simp [i,j]
  have ik : i ≠ k := by simp [i,k]
  have jk : j ≠ k := by simp [j,k]
  exact ⟨sizes,ω,h,free,group_algebra_embedding ij ik jk perfect π sep⟩

theorem transfer80 (hq : Fintype.card K = 2^20)
    (x : Fin 9 → G) (gen : Submonoid.closure (Set.range x) = ⊤)
    (perfect : commutator G = ⊤) (hALT : ¬ Hyperlinear G) :
    Group.FG (EL (Fin 80) (MonoidAlgebra K G)) ∧
    ¬ LinearlySofic (EL (Fin 80) (MonoidAlgebra K G)) :=
  ⟨(law_group_ring hq (m := 80) (by decide) x gen).fg,
    fun sof => hALT (corollary8 hq (by decide) x gen perfect sof)⟩

end Sofic
end

/-! ## Sofic.Cycle -/

/-! Generating the elementary group in degree three. -/
namespace Sofic.ALT
open Matrix
abbrev I := Fin 3
abbrev E (R : Type) [Ring R] := EL I R
def h01 : (0 : I) ≠ 1 := by decide
def h12 : (1 : I) ≠ 2 := by decide
def h20 : (2 : I) ≠ 0 := by decide
variable {R : Type} [Ring R] {i j : I}

def mat (g : E R) : Matrix I I R := g.val.val
theorem mat_mul (g h : E R) : mat (g*h) = mat g * mat h := rfl
theorem mat_one : mat (1 : E R) = 1 := rfl
theorem mat_elem (ij : i ≠ j) (x : R) : mat (elem ij x) = 1 + single i j x := rfl
theorem mat_inj {a b : E R} (e : mat a = mat b) : a = b :=
  Subtype.ext (Units.ext e)

def turn (ij : i ≠ j) : E R :=
  elem ij (-1 : R) * elem ij.symm (1 : R) * elem ij (-1 : R)
def cycle (R : Type) [Ring R] : E R := turn h01 * turn h12

theorem turn_mat (ij : i ≠ j) :
    mat (turn ij : E R) =
      1 + single i j (-1) + single j i 1 + single i i (-1) + single j j (-1) := by
  have negS (a b : I) (y : R) : single a b (-y) = -single a b y := by
    apply eq_neg_of_add_eq_zero_left
    rw [← single_add,neg_add_cancel,single_zero]
  simp [turn,mat_mul,mat_elem,Matrix.add_mul,Matrix.mul_add,ij.symm,negS]
  abel

set_option maxHeartbeats 800000 in
theorem cycle_mat : mat (cycle R) = !![0,0,1;1,0,0;0,1,0] := by
  rw [cycle,mat_mul,turn_mat,turn_mat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single, Matrix.one_apply, I]

theorem cycle_cube : cycle R * cycle R * cycle R = 1 := by
  apply mat_inj
  rw [mat_mul,mat_mul,cycle_mat,mat_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, I]

theorem cycle01 (x : R) : cycle R * elem h01 x = elem h12 x * cycle R := by
  apply mat_inj
  simp only [mat_mul,cycle_mat,mat_elem]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single, Matrix.one_apply,I]

theorem cycle12 (x : R) : cycle R * elem h12 x = elem h20 x * cycle R := by
  apply mat_inj
  simp only [mat_mul,cycle_mat,mat_elem]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single, Matrix.one_apply,I]

theorem elementary_zero (ij : i ≠ j) : elem ij (0 : R) = 1 := by
  apply mat_inj
  simp [mat_elem,mat_one]

theorem elementary_inv (ij : i ≠ j) (x : R) : (elem ij x)⁻¹ = elem ij (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← elem_add,add_neg_cancel,elementary_zero]

theorem all_pos (U : Subgroup (E R)) (p : cycle R ∈ U) (base : elem h01 (1:R) ∈ U)
    {x : R} (a : elem h01 x ∈ U) : AllPositions U x := by
  have cyc (z : R) (u : elem h01 z ∈ U) : elem h12 z ∈ U ∧ elem h20 z ∈ U := by
    have v := U.mul_mem (U.mul_mem p u) (U.inv_mem p)
    rw [cycle01,mul_inv_cancel_right] at v
    have w := U.mul_mem (U.mul_mem p v) (U.inv_mem p)
    rw [cycle12,mul_inv_cancel_right] at w
    exact ⟨v,w⟩
  have other {i j k : I} {ij : i ≠ j} {jk : j ≠ k} (ik : i ≠ k)
      (u : elem ij x ∈ U) (v : elem jk (1:R) ∈ U) : elem ik x ∈ U := by
    rw [← mul_one x,← elem_comm ij jk ik,commutatorElement_def]
    exact U.mul_mem (U.mul_mem (U.mul_mem u v) (U.inv_mem u)) (U.inv_mem v)
  obtain ⟨b,c⟩ := cyc _ a
  obtain ⟨d,e⟩ := cyc _ base
  intro i j ij
  fin_cases i <;> fin_cases j
  · exact (ij rfl).elim
  · exact a
  · exact other h20.symm a d
  · exact other h01.symm b e
  · exact (ij rfl).elim
  · exact b
  · exact c
  · exact other h12.symm c base
  · exact (ij rfl).elim

theorem int_span (U : Subgroup (E ℤ)) (p : cycle ℤ ∈ U) (base : elem h01 (1:ℤ) ∈ U) :
    U = ⊤ := by
  apply elementary_span
  intro i j ij x
  apply all_pos U p base _ i j ij
  induction x using Int.induction_on with
  | zero => rw [elementary_zero]; exact U.one_mem
  | succ n ih => rw [elem_add]; exact U.mul_mem ih base
  | pred n ih =>
    rw [sub_eq_add_neg,elem_add,← elementary_inv h01 (1:ℤ)]
    exact U.mul_mem ih (U.inv_mem base)
end Sofic.ALT

/-! ## Sofic.Euclid -/

/-! Elementary row reduction over the integers. -/
namespace Sofic.ALT
open Matrix
abbrev M3 := Matrix I I ℤ

theorem mat_det (g : E ℤ) : (mat g).det = 1 := by
  let D : Subgroup M3ˣ :=
    { carrier := {u | u.val.det = 1}
      one_mem' := det_one
      mul_mem' := by
        intro a b ha hb
        change (a.val * b.val).det = 1
        rw [det_mul,show a.val.det = 1 from ha,show b.val.det = 1 from hb,one_mul]
      inv_mem' := by
        intro a ha
        have h := congrArg Matrix.det a.val_inv
        rw [det_mul,show a.val.det = 1 from ha,one_mul,det_one] at h
        exact h }
  have le : E ℤ ≤ D := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,j,ij,x,rfl⟩
    exact det_transvection_of_ne i j ij x
  exact le g.property

variable {i j : I}

theorem row (ij : i ≠ j) (x : ℤ) (A : M3) (c : I) :
    (mat (elem ij x) * A) i c = A i c + x * A j c :=
  transvection_mul_apply_same _ _ _ _ _
theorem fixed_row (ij : i ≠ j) (x : ℤ) (A : M3) {k : I} (ki : k ≠ i) (c : I) :
    (mat (elem ij x) * A) k c = A k c :=
  transvection_mul_apply_of_ne _ _ _ _ ki _ _

theorem turn_rows (ij : i ≠ j) (A : M3) (c : I) :
    (mat (turn ij : E ℤ) * A) i c = -A j c ∧ (mat (turn ij : E ℤ) * A) j c = A i c := by
  simp only [turn,mat_mul,Matrix.mul_assoc,row,fixed_row _ _ _ ij,fixed_row _ _ _ ij.symm]
  constructor <;> ring

theorem turn_fixed (ij : i ≠ j) (A : M3) {k : I} (ki : k ≠ i) (kj : k ≠ j) (c : I) :
    (mat (turn ij : E ℤ) * A) k c = A k c := by
  simp only [turn,mat_mul,Matrix.mul_assoc,fixed_row _ _ _ ki,fixed_row _ _ _ kj]

theorem clear_entry (ij : i ≠ j) (c : I) (A : M3) :
    ∃ B : M3, (∃ g : E ℤ, B = mat g * A) ∧ B j c = 0 ∧
      (∀ k, k ≠ i → k ≠ j → ∀ t, B k t = A k t) ∧
      (∀ t, A i t = 0 → A j t = 0 → B i t = 0 ∧ B j t = 0) := by
  by_cases z : A j c = 0
  · exact ⟨A,⟨1,by rw [mat_one,Matrix.one_mul]⟩,z,fun _ _ _ _ => rfl,fun _ a b => ⟨a,b⟩⟩
  let x := -(A i c / A j c)
  let g : E ℤ := turn ij * elem ij x
  let M := mat g * A
  have mi (t : I) : M i t = -A j t := by
    unfold M g
    rw [mat_mul,Matrix.mul_assoc,(turn_rows ij _ _).1,fixed_row _ _ _ ij.symm]
  have mj (t : I) : M j t = A i t + x * A j t := by
    unfold M g
    rw [mat_mul,Matrix.mul_assoc,(turn_rows ij _ _).2,row]
  have dec : (M j c).natAbs < (A j c).natAbs := by
    have e : M j c = A i c % A j c := by
      rw [mj,Int.emod_def]; unfold x; ring
    rw [e]
    have := Int.emod_nonneg (A i c) z
    have := Int.emod_lt (A i c) z
    omega
  obtain ⟨B,⟨h,hh⟩,b,fix,zero⟩ := clear_entry ij c M
  refine ⟨B,⟨h*g,by rw [hh,mat_mul,Matrix.mul_assoc]⟩,b,?_,?_⟩
  · intro k ki kj t
    rw [fix k ki kj t]
    unfold M g
    rw [mat_mul,Matrix.mul_assoc,turn_fixed ij _ ki kj,fixed_row _ _ _ ki]
  · intro t a b
    exact zero t (by rw [mi,b,neg_zero]) (by rw [mj,a,b,mul_zero,add_zero])
termination_by (A j c).natAbs

end Sofic.ALT

/-! ## Sofic.Integer -/

/-! EL₃(ℤ) and SL₃(ℤ) consist of precisely the same matrices. -/
namespace Sofic.ALT
open Matrix

theorem diagonal_el (A : M3) (hd : A 0 0 * A 1 1 * A 2 2 = 1) :
    ∃ g : E ℤ, mat g = diagonal fun i => A i i := by
  let a := A 0 0
  let b := A 1 1
  let c := A 2 2
  change a * b * c = 1 at hd
  let u : ℤˣ := ⟨a,b*c,by linear_combination hd,by linear_combination hd⟩
  let v : ℤˣ := ⟨b,a*c,by linear_combination hd,by linear_combination hd⟩
  let f := Units.coeHom ℤ
  refine ⟨⟨paired f 0 2 u * paired f 1 2 v,
    (E ℤ).mul_mem (paired_mem f h20.symm u) (paired_mem f h12 v)⟩,?_⟩
  change (paired f (0 : I) 2 u * paired f (1 : I) 2 v).val = _
  simp only [paired,Units.val_mul,diagAt_val,diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [I,f,u,v,a,b,c]
  change A 1 1 * A 2 2 * (A 0 0 * A 2 2) = A 2 2
  unfold a b c at hd
  linear_combination A 2 2 * hd

set_option maxHeartbeats 600000 in
theorem upper_el (A : M3) (hd : A.det = 1)
    (a : A 1 0 = 0) (b : A 2 0 = 0) (c : A 2 1 = 0) :
    ∃ g : E ℤ, mat g = A := by
  simp [det_fin_three,a,b,c] at hd
  obtain ⟨g,e⟩ := diagonal_el A hd
  let x := A 1 2 * (A 0 0 * A 1 1)
  let y := A 0 2 * (A 0 0 * A 1 1)
  let z := A 0 1 * (A 0 0 * A 2 2)
  have ex : x * A 2 2 = A 1 2 := by unfold x; linear_combination A 1 2 * hd
  have ey : y * A 2 2 = A 0 2 := by unfold y; linear_combination A 0 2 * hd
  have ez : z * A 1 1 = A 0 1 := by unfold z; linear_combination A 0 1 * hd
  refine ⟨elem h12 x * (elem h20.symm y * (elem h01 z * g)),?_⟩
  simp only [mat_mul,e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [row,fixed_row,I,a,b,c,ex,ey,ez,-Matrix.mul_diagonal]

theorem reduce_el {A B : M3} (e : ∃ g : E ℤ, B = mat g * A)
    (h : ∃ t : E ℤ, mat t = B) : ∃ r : E ℤ, mat r = A := by
  obtain ⟨g,rfl⟩ := e
  obtain ⟨t,ht⟩ := h
  exact ⟨g⁻¹*t, by rw [mat_mul,ht,← Matrix.mul_assoc,← mat_mul,inv_mul_cancel,mat_one,Matrix.one_mul]⟩

theorem reduce_det {A B : M3} (e : ∃ g : E ℤ, B = mat g * A) : B.det = A.det := by
  obtain ⟨g,rfl⟩ := e
  rw [det_mul,mat_det,one_mul]

theorem integer_el (A : M3) (hd : A.det = 1) : ∃ g : E ℤ, mat g = A := by
  obtain ⟨B,hB,b,_,_⟩ := clear_entry h01 0 A
  obtain ⟨C,hC,c,fix,_⟩ := clear_entry h20.symm 0 B
  obtain ⟨D,hD,d,_,zero⟩ := clear_entry h12 1 C
  obtain ⟨u,v⟩ := zero 0 ((fix 1 h01.symm h12 0).trans b) c
  have h : D.det = 1 := by rw [reduce_det hD,reduce_det hC,reduce_det hB,hd]
  exact reduce_el hB (reduce_el hC (reduce_el hD (upper_el D h u v d)))

def toSL : E ℤ →* SpecialLinearGroup I ℤ where
  toFun g := ⟨mat g,mat_det g⟩
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def integerEquiv : E ℤ ≃* SpecialLinearGroup I ℤ :=
  MulEquiv.ofBijective toSL (by
    constructor
    · intro g h e
      exact mat_inj (congrArg Subtype.val e)
    · intro A
      obtain ⟨g,hg⟩ := integer_el A.val A.property
      exact ⟨g,Subtype.ext hg⟩)

end Sofic.ALT

/-! ## Sofic.Double -/

/-! The double in the external theorem, written as a presentation.
The multiplication tables impose the two factors on each side. The action
is specified on monomial transvections. Gluing is on the transvections
whose exponent vectors are nonnegative. -/
noncomputable section
namespace Sofic.ALT
open Matrix
abbrev Power := I → ℤ
abbrev Laurent := AddMonoidAlgebra (ZMod 2) Power
def X (v : Power) : Laurent := AddMonoidAlgebra.single v 1
theorem X_zero : X 0 = 1 := rfl
theorem X_add (v w : Power) : X (v+w) = X v * X w := by
  rw [X,X,X,AddMonoidAlgebra.single_mul_single,one_mul]

inductive Letter where
  | laur (s : Bool) (x : E Laurent)
  | integer (s : Bool) (g : SpecialLinearGroup I ℤ)

def L (s : Bool) (x : E Laurent) : FreeGroup Letter := FreeGroup.of (.laur s x)
def Z (s : Bool) (g : SpecialLinearGroup I ℤ) : FreeGroup Letter := FreeGroup.of (.integer s g)

inductive Rel : FreeGroup Letter → Prop where
  | laur (s x y) : Rel (L s (x*y) * (L s x * L s y)⁻¹)
  | integer (s g h) : Rel (Z s (g*h) * (Z s g * Z s h)⁻¹)
  | action (s g) {i j : I} (ij : i ≠ j) (v : Power) :
      Rel ((Z s g * L s (elem ij (X v)) * (Z s g)⁻¹) *
        (L s (elem ij (X (g.val *ᵥ v))))⁻¹)
  | glue {i j : I} (ij : i ≠ j) (v : Power) (hv : ∀ i, 0 ≤ v i) :
      Rel (L true (elem ij (X v)) * (L false (elem ij (X v)))⁻¹)

def rels : Set (FreeGroup Letter) := {r | Rel r}
abbrev Delta := PresentedGroup rels
def q := PresentedGroup.mk rels
theorem relation {a b : FreeGroup Letter} (r : Rel (a * b⁻¹)) : q a = q b :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem r

def laur (s : Bool) : E Laurent →* Delta where
  toFun x := q (L s x)
  map_one' := by
    have e := relation (Rel.laur s 1 1)
    rw [one_mul,map_mul] at e
    exact (mul_left_cancel ((mul_one _).trans e)).symm
  map_mul' x y := (relation (.laur s x y)).trans (map_mul _ _ _)

def integralSL (s : Bool) : SpecialLinearGroup I ℤ →* Delta where
  toFun g := q (Z s g)
  map_one' := by
    have e := relation (Rel.integer s 1 1)
    rw [one_mul,map_mul] at e
    exact (mul_left_cancel ((mul_one _).trans e)).symm
  map_mul' g h := (relation (.integer s g h)).trans (map_mul _ _ _)

def integer (s : Bool) : E ℤ →* Delta := (integralSL s).comp integerEquiv.toMonoidHom

theorem action (s : Bool) (g : E ℤ) {i j : I} (ij : i ≠ j) (v : Power) :
    integer s g * laur s (elem ij (X v)) * (integer s g)⁻¹ =
      laur s (elem ij (X (mat g *ᵥ v))) := by
  have e := relation (Rel.action s (integerEquiv g) ij v)
  rw [map_mul,map_mul,map_inv] at e
  exact e

theorem glue (s : Bool) {i j : I} (ij : i ≠ j) (v : Power) (hv : ∀ i, 0 ≤ v i) :
    laur s (elem ij (X v)) = laur false (elem ij (X v)) := by
  cases s
  · rfl
  · exact relation (Rel.glue ij v hv)

theorem full (U : Subgroup Delta) (a : ∀ s x, laur s x ∈ U) (b : ∀ s g, integer s g ∈ U) :
    U = ⊤ := by
  apply top_unique
  intro x _
  apply PresentedGroup.generated_by rels U _ x
  rintro (⟨s,y⟩|⟨s,g⟩)
  · exact a s y
  · obtain ⟨y,rfl⟩ := integerEquiv.surjective g
    exact b s y

theorem perfect : commutator Delta = ⊤ :=
  full _ (fun s => perfect_image (laur s) (perfect_EL _ (third_fin (by decide))))
    (fun s => perfect_image (integer s) (perfect_EL _ (third_fin (by decide))))
end Sofic.ALT
end

/-! ## Sofic.Laurent -/

/-! Spanning all Laurent coefficients from the orbit of the first variable. -/
noncomputable section
namespace Sofic.ALT
open Matrix
def basisVec (i : I) : Power := Pi.single i 1

theorem cycle_basis0 : mat (cycle ℤ) *ᵥ basisVec 0 = basisVec 1 := by
  rw [cycle_mat]
  funext i
  fin_cases i <;> simp [mulVec,dotProduct,basisVec,Pi.single_apply,I]

theorem cycle_basis1 : mat (cycle ℤ) *ᵥ basisVec 1 = basisVec 2 := by
  rw [cycle_mat]
  funext i
  fin_cases i <;> simp [mulVec,dotProduct,basisVec,Pi.single_apply,I]

theorem negate_basis0 : mat (turn h01 : E ℤ) *ᵥ (mat (turn h01 : E ℤ) *ᵥ basisVec 0) =
    -basisVec 0 := by
  rw [turn_mat]
  funext i
  fin_cases i <;> simp [mulVec,dotProduct,basisVec,Pi.single_apply,Fin.sum_univ_succ,I,
    Matrix.single,Matrix.one_apply]

theorem orbit (i : I) : ∃ g : E ℤ, mat g *ᵥ basisVec 0 = basisVec i := by
  fin_cases i
  · exact ⟨1,by rw [mat_one,one_mulVec]; rfl⟩
  · exact ⟨cycle ℤ,cycle_basis0⟩
  · exact ⟨cycle ℤ * cycle ℤ,by rw [mat_mul,← mulVec_mulVec,cycle_basis0,cycle_basis1]; rfl⟩

theorem orbit_neg (i : I) : ∃ g : E ℤ, mat g *ᵥ basisVec 0 = -basisVec i := by
  obtain ⟨g,e⟩ := orbit i
  refine ⟨g * (turn h01 * turn h01),?_⟩
  rw [mat_mul,mat_mul,← mulVec_mulVec,← mulVec_mulVec,negate_basis0,mulVec_neg,e]

theorem laurent_span (U : Subgroup (E Laurent)) (p : cycle Laurent ∈ U)
    (base : elem h01 (1:Laurent) ∈ U)
    (orb : ∀ g : E ℤ, elem h01 (X (mat g *ᵥ basisVec 0)) ∈ U) :
    U = ⊤ := by
  let A (v : Power) := AllPositions U (X v)
  have zero : A 0 := all_pos U p base base
  have add (v w : Power) (a : A v) (b : A w) : A (v+w) := by
    unfold A
    rw [X_add]
    exact AllPositions.mul a b (third_fin (by decide))
  have axis (i : I) (z : ℤ) : A (z • basisVec i) := by
    obtain ⟨g,e⟩ := orbit i
    obtain ⟨h,f⟩ := orbit_neg i
    have pos : A (basisVec i) := e ▸ (show A (mat g *ᵥ basisVec 0) from all_pos U p base (orb g))
    have neg : A (-basisVec i) := f ▸ (show A (mat h *ᵥ basisVec 0) from all_pos U p base (orb h))
    induction z using Int.induction_on with
    | zero => rw [zero_smul]; exact zero
    | succ n ih => rw [add_smul,one_smul]; exact add _ _ ih pos
    | pred n ih => rw [sub_smul,one_smul,sub_eq_add_neg]; exact add _ _ ih neg
  have mon (v : Power) : A v := by
    have eq : v = v 0 • basisVec 0 + v 1 • basisVec 1 + v 2 • basisVec 2 := by
      funext i
      fin_cases i <;> simp [basisVec,I]
    exact eq.symm ▸ (show A (v 0 • basisVec 0 + v 1 • basisVec 1 + v 2 • basisVec 2)
      from add _ _ (add _ _ (axis _ _) (axis _ _)) (axis _ _))
  apply elementary_span
  intro i j ij x
  induction x using Finsupp.induction with
  | zero => rw [elementary_zero]; exact U.one_mem
  | single_add v a y _ ha hy =>
    have e : a = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) a ha
    rw [elem_add,e]
    exact U.mul_mem (mon v i j ij) hy

end Sofic.ALT
end

/-! ## Sofic.Nine -/

/-! The nine generators of the double, with no inverse symbols needed. -/
noncomputable section
namespace Sofic.ALT
open Matrix

def nine : Fin 9 → Delta :=
  ![laur false (cycle Laurent), laur false (elem h01 1), laur false (elem h01 (X (basisVec 0))),
    integer false (cycle ℤ), integer false (elem h01 1), integer false (elem h01 (-1)),
    integer true (cycle ℤ), integer true (elem h01 1), integer true (elem h01 (-1))]

def both {G : Type} [Group G] (M : Submonoid G) : Subgroup G where
  carrier := {g | g ∈ M ∧ g⁻¹ ∈ M}
  one_mem' := ⟨M.one_mem,by rw [inv_one]; exact M.one_mem⟩
  mul_mem' {x y} a b := ⟨M.mul_mem a.1 b.1,by rw [_root_.mul_inv_rev]; exact M.mul_mem b.2 a.2⟩
  inv_mem' {x} a := ⟨a.2,by rw [inv_inv]; exact a.1⟩

theorem cycle_both {R : Type} [Ring R] (M : Submonoid Delta) (f : E R →* Delta)
    (h : f (cycle R) ∈ M) : f (cycle R) ∈ both M := by
  refine ⟨h,?_⟩
  rw [← map_inv,inv_eq_of_mul_eq_one_left (cycle_cube (R := R)),map_mul]
  exact M.mul_mem h h

theorem common_one (s : Bool) {i j : I} (ij : i ≠ j) :
    laur s (elem ij 1) = laur false (elem ij 1) := glue s ij 0 (by intro; exact le_rfl)

theorem neg_laurent (x : Laurent) : -x = x := by
  apply Finsupp.ext
  intro v
  exact CharTwo.neg_eq (x v)

theorem common_cycle (s : Bool) : laur s (cycle Laurent) = laur false (cycle Laurent) := by
  simp only [cycle,turn,map_mul,neg_laurent,common_one s]

theorem nine_generate : Submonoid.closure (Set.range nine) = ⊤ := by
  let M := Submonoid.closure (Set.range nine)
  let U := both M
  have gen (i : Fin 9) : nine i ∈ M := Submonoid.subset_closure ⟨i,rfl⟩
  have ints (s : Bool) (g : E ℤ) : integer s g ∈ U := by
    have p : integer s (cycle ℤ) ∈ M := by cases s; exact gen 3; exact gen 6
    have a : integer s (elem h01 1) ∈ M := by cases s; exact gen 4; exact gen 7
    have b : integer s (elem h01 (-1)) ∈ M := by cases s; exact gen 5; exact gen 8
    change g ∈ U.comap (integer s)
    rw [int_span (U.comap (integer s)) (cycle_both M (integer s) p)
      (show integer s (elem h01 1) ∈ U from ⟨a,by rw [← map_inv,elementary_inv]; exact b⟩)]
    trivial
  have common (x : Laurent) (h : laur false (elem h01 x) ∈ M) :
      laur false (elem h01 x) ∈ U :=
    ⟨h,by rw [← map_inv,elementary_inv,neg_laurent]; exact h⟩
  have coeff (s : Bool) (x : E Laurent) : laur s x ∈ U := by
    have p : laur s (cycle Laurent) ∈ U := by
      rw [common_cycle]; exact cycle_both M (laur false) (gen 0)
    have a : laur s (elem h01 1) ∈ U := by rw [common_one]; exact common _ (gen 1)
    have b : laur s (elem h01 (X (basisVec 0))) ∈ U := by
      rw [glue s h01 _ (by intro i; simp [basisVec,Pi.single_apply]; split <;> simp)]
      exact common _ (gen 2)
    have orb (g : E ℤ) : laur s (elem h01 (X (mat g *ᵥ basisVec 0))) ∈ U := by
      rw [← action]
      exact U.mul_mem (U.mul_mem (ints s g) b) (U.inv_mem (ints s g))
    change x ∈ U.comap (laur s)
    rw [laurent_span (U.comap (laur s)) p a orb]
    trivial
  have e := full U coeff ints
  exact top_unique fun g _ => (show g ∈ U by rw [e]; trivial).1

end Sofic.ALT
end

/-! ## Sofic.Example -/

/-! The concrete example over the complex numbers. -/
noncomputable section
namespace Sofic
open ALT
abbrev Coeff := GaloisField 2 20
abbrev Gamma := EL (Fin 80) (MonoidAlgebra Coeff Delta)

theorem example_complex (hALT : ¬ Hyperlinear Delta) :
    Group.FG Gamma ∧ ¬ LinearlySofic Gamma := by
  letI : Fintype Coeff := Fintype.ofFinite Coeff
  have card : Fintype.card Coeff = 2^20 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 20 (by decide)
  exact transfer80 card nine nine_generate perfect hALT
end Sofic
end

/-! ## Sofic.BaseChange -/

/-! Rank is invariant under every field embedding. -/
noncomputable section
namespace Sofic
open Matrix
variable {K L : Type*} [Field K] [Field L] {n : Type} [DecidableEq n] [Fintype n]

theorem rank_change (f : K →+* L) (A : Matrix n n K) :
    (f.mapMatrix A).rank = A.rank := by
  classical
  have diag (d : n → K) : (f.mapMatrix (diagonal d)).rank = (diagonal d).rank := by
    change ((diagonal d).map f).rank = _
    rw [diagonal_map (map_zero f),rank_diagonal,rank_diagonal]
    simp
  have aux (P Q : Matrix n n K) (hp : P.det = 1) (hq : Q.det = 1) (d : n → K) :
      (f.mapMatrix (P * diagonal d * Q)).rank = (P * diagonal d * Q).rank := by
    have hu (B : Matrix n n K) (e : B.det = 1) : IsUnit (f.mapMatrix B).det := by
      rw [← f.map_det,e,map_one]; exact isUnit_one
    rw [_root_.map_mul,_root_.map_mul,
      rank_mul_eq_left_of_isUnit_det _ _ (hu _ hq),
      rank_mul_eq_right_of_isUnit_det _ _ (hu _ hp),
      rank_mul_eq_left_of_isUnit_det Q _ (hq.symm ▸ isUnit_one),
      rank_mul_eq_right_of_isUnit_det P _ (hp.symm ▸ isUnit_one),diag]
  obtain ⟨l,r,d,eq⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  rw [eq]
  exact aux _ _ (TransvectionStruct.det_toMatrix_prod l) (TransvectionStruct.det_toMatrix_prod r) d

theorem unit_change (f : K →+* L) (A : Matrix n n K) :
    IsUnit (f.mapMatrix A) ↔ IsUnit A := by
  rw [isUnit_iff_isUnit_det,isUnit_iff_isUnit_det,← f.map_det]
  simp [isUnit_iff_ne_zero]

end Sofic
end

/-! ## Sofic.Embed -/

/-! Any countable characteristic-zero field embeds into the complex numbers. -/
noncomputable section
namespace Sofic
open Cardinal

theorem complex_embedding (K : Type*) [Field K] [CharZero K] [Countable K] :
    Nonempty (K →+* ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have huge : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact aleph0_lt_continuum
  have eq := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht mk_le_aleph0 huge
  haveI : Infinite t := by
    rw [← aleph0_le_mk_iff,← eq]
    exact huge.le
  let e : s ↪ t := (nonempty_embedding_nat s).some.trans (Infinite.natEmbedding t)
  have hw := ht.1.comp e e.injective
  let B := Algebra.adjoin ℚ (Set.range (Subtype.val : s → K))
  let a := hs.1.aevalEquiv.symm.trans hw.aevalEquiv
  let f : B →+* ℂ := (algebraMap (Algebra.adjoin ℚ
    (Set.range ((Subtype.val : t → ℂ) ∘ e))) ℂ).comp a.toAlgHom.toRingHom
  have inj : Function.Injective f :=
    (show Function.Injective (algebraMap (Algebra.adjoin ℚ
      (Set.range ((Subtype.val : t → ℂ) ∘ e))) ℂ) from Subtype.val_injective).comp a.injective
  letI : Algebra B ℂ := f.toAlgebra
  haveI : NoZeroSMulDivisors B ℂ := by
    constructor
    intro x y h
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).imp_left fun hx => inj (hx.trans (map_zero f).symm)
  haveI : Algebra.IsAlgebraic B K := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := B) (S := K) (M := ℂ)).toRingHom⟩
end Sofic
end

/-! ## Sofic.Transport -/

/-! Transporting a rank model, one coordinate at a time. -/
noncomputable section
namespace Sofic
open Hilbert Filter Topology
variable {G : Type*} [Group G] {K : Type*} [Field K]

theorem fg_countable (h : Group.FG G) : Countable G := by
  obtain ⟨S,hS,fin⟩ := Group.fg_iff.mp h
  haveI : Countable S := fin.countable
  haveI : Countable (FreeGroup S) := by
    have sur : Function.Surjective (FreeGroup.mk : List (S × Bool) → FreeGroup S) := by
      rintro ⟨l⟩
      exact ⟨l,rfl⟩
    exact sur.countable
  rw [FreeGroup.closure_eq_range] at hS
  exact (MonoidHom.range_eq_top.mp hS).countable

abbrev Mat (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K
abbrev Hilb (n : ℕ) := EuclideanSpace ℂ (Fin n)

def interpret (n : ℕ) (f : K →+* ℂ) : Mat n K →+* Op (Hilb n) :=
  (Matrix.toLinAlgEquiv (PiLp.basisFun 2 ℂ (Fin n))).toRingEquiv.toRingHom.comp f.mapMatrix

theorem interpret_rank {n : ℕ} (f : K →+* ℂ) (A : Mat n K) :
    rankR (interpret n f A) = (A.rank : ℝ) := by
  rw [← rank_change f A,Matrix.rank_eq_finrank_range_toLin _
    (PiLp.basisFun 2 ℂ (Fin n)) (PiLp.basisFun 2 ℂ (Fin n))]
  rfl

theorem transport [CharZero K] [Countable G] {n : ℕ} (A : G → Mat n K)
    (hu : ∀ x, IsUnit (A x)) :
    ∃ B : G → Op (Hilb n), (∀ x, IsUnit (B x)) ∧
      (∀ x, rankR (B x - 1) = ((A x - 1).rank : ℝ)) ∧
      (∀ x y, rankR (B (x*y) - B x * B y) = ((A (x*y) - A x * A y).rank : ℝ)) := by
  let c (p : G × Fin n × Fin n) := A p.1 p.2.1 p.2.2
  let F := Subfield.closure (Set.range c)
  haveI : Countable F := by
    haveI : Countable (Set.range c) := Set.countable_range c
    exact Cardinal.mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max _).trans
      (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨f⟩ := complex_embedding F
  let D (x : G) : Mat n F := Matrix.of fun i j =>
    ⟨A x i j,Subfield.subset_closure (show A x i j ∈ Set.range c from ⟨(x,i,j),rfl⟩)⟩
  have e (x : G) : F.subtype.mapMatrix (D x) = A x := rfl
  refine ⟨fun x => interpret n f (D x),fun x => ?_,fun x => ?_,fun x y => ?_⟩
  · exact ((unit_change F.subtype (D x)).mp (hu x)).map (interpret n f)
  · rw [← map_one (interpret n f),← map_sub,interpret_rank,← rank_change F.subtype,
      map_sub,map_one,e]
  · rw [← map_mul,← map_sub,interpret_rank,← rank_change F.subtype,map_sub,map_mul,e,e,e]

end Sofic
end

/-! ## Sofic.Main -/

/-! Theorem 1, including all characteristic-zero approximation fields. -/
noncomputable section
namespace Sofic
open Filter Topology Hilbert ALT

/-- Linear soficity using representative sequences in GL over a field K.
Tiny means that the rank divided by the matrix size tends to zero along ω. -/
def LinearlySoficOver (K : Type*) [Field K] (G : Type*) [Group G] : Prop :=
  ∃ (d : ℕ → ℕ) (ω : Ultrafilter ℕ), (∀ i, 0 < d i) ∧ ω.toFilter ≤ atTop ∧
    ∃ A : G → ∀ i, Mat (d i) K, (∀ x i, IsUnit (A x i)) ∧
      Tiny d ω (fun i => ((A 1 i - 1).rank : ℝ)) ∧
      (∀ x y, Tiny d ω (fun i => ((A (x*y) i - A x i * A y i).rank : ℝ))) ∧
      (∀ x, Tiny d ω (fun i => ((A x i - 1).rank : ℝ)) → x = 1)

theorem assemble {K : Type*} [Field K] {G : Type*} [Group G]
    {d : ℕ → ℕ} (ω : Ultrafilter ℕ) (A : G → ∀ i, Mat (d i) K)
    (F : G → Ops d)
    (single : ∀ i x, rankR (F x i - 1) = ((A x i - 1).rank : ℝ))
    (prod : ∀ i x y, rankR (F (x*y) i - F x i * F y i) =
      ((A (x*y) i - A x i * A y i).rank : ℝ))
    (a : Tiny d ω (fun i => ((A 1 i - 1).rank : ℝ)))
    (b : ∀ x y, Tiny d ω (fun i => ((A (x*y) i - A x i * A y i).rank : ℝ)))
    (c : ∀ x, Tiny d ω (fun i => ((A x i - 1).rank : ℝ)) → x = 1) :
    RankModel ω F := by
  have one (x : G) : LR ω (F x - 1) ↔ Tiny d ω (fun i => ((A x i - 1).rank : ℝ)) :=
    iff_of_eq (congrArg (Tiny d ω) (funext fun i => single i x))
  exact ⟨(one 1).mpr a,fun x y =>
    (congrArg (Tiny d ω) (funext fun i => prod i x y)).mpr (b x y),
    fun x h => c x ((one x).mp h)⟩

theorem to_complex {K : Type*} [Field K] [CharZero K] {G : Type*} [Group G]
    (fg : Group.FG G) (h : LinearlySoficOver K G) : LinearlySofic G := by
  haveI := fg_countable fg
  obtain ⟨d,ω,pos,free,A,u,a,b,c⟩ := h
  choose B hu single prod using fun i => transport (fun x => A x i) (fun x => u x i)
  exact ⟨d,ω,pos,free,fun x i => B i x,fun x i => hu i x,
    assemble ω A (fun x i => B i x) single prod a b c⟩

/-- The only external input is the non-hyperlinearity of the concrete double. -/
theorem theorem1 (hALT : ¬ Hyperlinear Delta) :
    Group.FG Gamma ∧ ∀ (K : Type*) [Field K] [CharZero K], ¬ LinearlySoficOver K Gamma := by
  obtain ⟨fg,ns⟩ := example_complex hALT
  exact ⟨fg,fun _ _ _ h => ns (to_complex fg h)⟩

end Sofic
end

/-! ## Sofic -/

#print axioms Sofic.Hilbert.lemma2
#print axioms Sofic.Hilbert.finite_estimate
#print axioms Sofic.words
#print axioms Sofic.Hilbert.lemma3
#print axioms Sofic.proposition4
#print axioms Sofic.group_algebra_embedding
#print axioms Sofic.obstruction
#print axioms Sofic.not_linearly_sofic
#print axioms Sofic.walk_bound
#print axioms Sofic.mixing_of_moments
#print axioms Sofic.perfect_EL
#print axioms Sofic.perfect_generated
#print axioms Sofic.group_ring_span
#print axioms Sofic.Arrays.triple
#print axioms Sofic.Arrays.involution
#print axioms Sofic.Arrays.shear
#print axioms Sofic.uniformLaw
#print axioms Sofic.Flags.lemma5
#print axioms Sofic.Flags.lemma6
#print axioms Sofic.Flags.flagLaw
#print axioms Sofic.proposition7
#print axioms Sofic.corollary8
#print axioms Sofic.transfer80
#print axioms Sofic.ALT.integerEquiv
#print axioms Sofic.ALT.perfect
#print axioms Sofic.ALT.nine_generate
#print axioms Sofic.example_complex
#print axioms Sofic.rank_change
#print axioms Sofic.complex_embedding
#print axioms Sofic.transport
#print axioms Sofic.to_complex
#print axioms Sofic.theorem1
