module
public import Resonant.Meridian.Compact
public import TauCeti.Analysis.InnerProductSpace.Coercive
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Reindex
public import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal
public import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory
public import TauCeti.Order.Northcott.Enumeration

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}
variable {u₀ u₁ : graph A} {v₀ v₁ : graph S.A}


abbrev Op (S : Scale) := graph S.A →L[ℂ] graph S.A

def dual (S : Scale) := ContinuousLinearMap.adjoint (J S.A)
def base (S : Scale) : Op S := (dual S).comp (J S.A)
def plus (S : Scale) (T : Op S) (a : ℝ) : Op S := T + (a:ℂ) • base S

lemma dual_pair (u : graph S.A) (y : H) : ⟪u,dual S y⟫_ℂ = ⟪J S.A u,y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

lemma dual_pair' (y : H) (u : graph S.A) : ⟪dual S y,u⟫_ℂ = ⟪y,J S.A u⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

lemma dual_injective (S : Scale) : Function.Injective (dual S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  apply total S.L
  intro q
  rw [← J_mode S,← dual_pair,hy,inner_zero_right]

lemma inner_scale_right (v w : graph A) (z : ℂ) : ⟪v,z • w⟫_ℂ = z * ⟪v,w⟫_ℂ :=
  inner_smul_right v w z

lemma inner_scale_left (v w : graph A) (z : ℂ) : ⟪z • v,w⟫_ℂ = conj z * ⟪v,w⟫_ℂ :=
  inner_smul_left v w z

lemma plus_pair (T : Op S) (a : ℝ) (u w : graph S.A) :
    ⟪w,plus S T a u⟫_ℂ = ⟪w,T u⟫_ℂ + (a:ℂ)*⟪J S.A w,J S.A u⟫_ℂ := by
  change ⟪w,T u + (a:ℂ) • dual S (J S.A u)⟫_ℂ = _
  rw [inner_add_right,inner_scale_right,dual_pair]

lemma symm_plus {T : Op S} (h : ∀ u w, ⟪T u,w⟫_ℂ = ⟪u,T w⟫_ℂ) (a : ℝ) (u w : graph S.A) :
    ⟪plus S T a u,w⟫_ℂ = ⟪u,plus S T a w⟫_ℂ := by
  rw [plus_pair]
  change ⟪T u + (a:ℂ) • dual S (J S.A u),w⟫_ℂ = _
  rw [inner_add_left,inner_scale_left,Complex.conj_ofReal,dual_pair',h]

lemma plus_self (T : Op S) (a : ℝ) (u : graph S.A) :
    (⟪u,plus S T a u⟫_ℂ).re = (⟪u,T u⟫_ℂ).re + a*‖J S.A u‖^2 := by
  rw [plus_pair,inner_self_eq_norm_sq_to_K]
  change (⟪u,T u⟫_ℂ + (a:ℂ) * (‖J S.A u‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.add_re,Complex.ofReal_re]

structure Problem (S : Scale) where
  T : Op S
  symm : ∀ u w, ⟪T u,w⟫_ℂ = ⟪u,T w⟫_ℂ
  shift : ℝ
  coef : ℝ
  pos : 0 < coef
  bound : ∀ u, coef*‖u‖^2 ≤ (⟪u,T u⟫_ℂ).re + shift*‖J S.A u‖^2

namespace Problem

variable (P : Problem S)

def R : Op S := plus S P.T P.shift

lemma coercive (u : graph S.A) : P.coef*‖u‖^2 ≤ (⟪u,P.R u⟫_ℂ).re := by
  rw [R,plus_self]
  exact P.bound u

lemma symmetry (u w : graph S.A) : ⟪P.R u,w⟫_ℂ = ⟪u,P.R w⟫_ℂ :=
  symm_plus P.symm _ _ _

lemma unit : IsUnit P.R := P.R.isUnit_of_coercive P.pos (fun u => by
  rw [P.symmetry]; exact P.coercive u)

end Problem


end Corner.Meridian
