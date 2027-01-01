module
public import Resonant.ShellLevels.Count
public import Resonant.Reference.Result
public import Resonant.ShellFree.Invariance

@[expose] public noncomputable section
namespace Corner.ShellInvariant
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}

open RefBuild NormalODE Outside
variable {O S K : Set (E N)} {Y : E N → Line} {ρ γ δ : Field N} {i j : ℕ}
  {W F : Coeff N} {T : Collar d} {P : Layout d}

lemma lap_symmetry (g : E N ≃ₗᵢ[ℝ] E N)
    (ho : IsOpen O) (hu : ∀ x ∈ O, u (g x) = u x) (hx : x ∈ O) :
    Lap u (g x) = Lap u x := by
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  have he : (u ∘ g) =ᶠ[𝓝 x] u :=
    (ho.eventually_mem hx).mono fun y hy => hu y hy
  have ht := g.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right u
    uniqueDiffOn_univ (x := x) (mem_univ _) 2
  rw [preimage_univ,iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at ht
  conv_lhs => rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (e.map g)]
  conv_rhs => rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (he.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
  change _ = iteratedFDeriv ℝ 2 (u ∘ g.toContinuousLinearEquiv) x _
  rw [ht,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [OrthonormalBasis.map_apply]
  congr 1
  ext j
  fin_cases j <;> rfl

def Fixed {α : Type} (g : E N ≃ₗᵢ[ℝ] E N) (O : Set (E N)) (u : E N → α) :=
  ∀ x ∈ O, u (g x) = u x

lemma Fixed.lap (hu : Fixed g O u) (ho : IsOpen O) : Fixed g O (Lap u) :=
  fun _ hx => lap_symmetry g ho hu hx

lemma Fixed.differential (hu : Fixed g O u) (ho : IsOpen O) (hx : x ∈ O) (z : E N) :
    fderiv ℝ u (g x) (g z) = fderiv ℝ u x z := by
  have he : (u ∘ g.toContinuousLinearEquiv) =ᶠ[𝓝 x] u :=
    (ho.eventually_mem hx).mono fun y hy => hu y hy
  rw [← he.fderiv_eq, g.toContinuousLinearEquiv.comp_right_fderiv]
  rfl

lemma Fixed.grad (hu : Fixed g O u) (ho : IsOpen O) (hx : x ∈ O) :
    gradient u (g x) = g (gradient u x) := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨z,rfl⟩ := g.surjective w
  rw [g.inner_map_map,inner_gradient_left,inner_gradient_left,hu.differential ho hx]

lemma slow_eq (hY : Reg O Y) (hx : x ∈ O) (s : ℝ) :
    slow Y x s = Lap (fun y => Y y s) x := by
  rw [lap_axes (hY.at_s hx s)]
  simp only [slow,Finset.sum_apply]
  rfl

lemma mixed_eq (hr : ContDiffAt ℝ ∞ ρ x) (Y : E N → Line) (s : ℝ) :
    mixed ρ Y x s = Lap ρ x * rd Y 1 x s +
      2 * ⟪gradient ρ x,gradient (fun y => rd Y 1 y s) x⟫ := by
  simp only [RefBuild.mixed,Finset.sum_apply,Pi.add_apply,Pi.mul_apply,coeff,Finset.sum_add_distrib,
    lap_axes hr,Physical.inner_eq,Finset.sum_mul,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Physical.fderiv_standard,← Physical.fderiv_standard (fun y => rd Y 1 y s),
    ← mul_assoc]
  rfl


end Corner.ShellInvariant
