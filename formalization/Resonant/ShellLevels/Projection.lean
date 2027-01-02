module
public import Resonant.ShellLevels.System

@[expose] public noncomputable section
namespace Corner.ShellLevels
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}
open ShellRadial
variable {φ η : Line} {j : ℕ}
open Angular RadialGround RadialGap
variable {δ : ℝ} {κ : Line → ℝ}
namespace System
variable (S : System N h F V₀ δ)

lemma mode (hp : Solid l p) (hu : br p p = 1) :
    Mode (shell N) h F (S.val l) (angularLift (S.state l) p) :=
  (S.ground l).mode S.dim S.pos S.pot hp hu

lemma pure_coeff (hl : S.val l < δ) (hψ : Mode (shell N) h F (S.val l) ψ)
    (hp : Solid m p) (hm : m ≠ l) : EqOn (coeff p ψ) 0 band := by
  intro r hr
  by_contra hn
  have he := ShellRadial.project S.dim S.pos S.pot S.cont hψ hp
  obtain ⟨_,_,hf⟩ := he.normalize ⟨r,hr,hn⟩
  exact hm (S.strict.injective (S.identify hl hf).symm)

lemma lift_coeff (hp : Solid l p) (hψ : Mode (shell N) h F (S.val l) ψ) :
    ∃ a : ℝ, EqOn (coeff p ψ) (a • S.state l) band :=
  proportional (S.ground l).toUnitState
    (ShellRadial.project S.dim S.pos S.pot S.cont hψ hp) S.pos S.cont

lemma angular_part (hψ : Mode (shell N) h F (S.val l) ψ) :
    ∃ p, Solid l p ∧ ∀ q, Solid l q → ∀ r ∈ band, coeff q ψ r = S.state l r * br q p := by
  let B := Homogeneous.frame S.dimension l
  choose a ha using fun i => S.lift_coeff (B.solid i) hψ
  let p := ∑ i, a i • B.vec i
  have hp : Solid l p := by
    apply Homogeneous.mem_harmonics.mp
    exact Submodule.sum_mem _ fun i _ => (B.solid i).smul _
  have he (i) : br (B.vec i) p = a i := by
    rw [br_comm,show p = ∑ i, a i • B.vec i from rfl, Homogeneous.br_sum Finset.univ
      (fun j => a j • B.vec j) S.dim (fun j => continuous_const.smul (B.solid j).reg.continuous)
      (B.solid i).reg.continuous.continuousOn]
    simp [br_smul,B.orth]
  refine ⟨p,hp,?_⟩
  intro q hq r hr
  have hc : ContinuousOn (fun y => ψ (r • y)) (sphere N) :=
    (Nonlinear.classical_cont hψ.1).comp (by fun_prop) (fun _ hy => scale_closed hy hr)
  rw [coeff,B.test S.dimension hc hq,B.test S.dimension hp.reg.continuous.continuousOn hq,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have ht : br (B.vec i) (fun y => ψ (r • y)) = a i * S.state l r := ha i hr
  rw [ht,he]
  ring

theorem representation (hl : S.val l < δ) (hψ : Mode (shell N) h F (S.val l) ψ) :
    ∃ p, Solid l p ∧ Same (shell N) ψ (angularLift (S.state l) p) := by
  obtain ⟨p,hp,hb⟩ := S.angular_part hψ
  let u := angularLift (S.state l) p
  have hc := Nonlinear.classical_cont hψ.1
  have hd : ContinuousOn u (shell N).closed := lift_cont (S.ground l).cont hp.reg.continuous.continuousOn
  have hz : Same (shell N) (ψ-u) 0 := by
    apply coeff_zero S.dimension (Homogeneous.frame S.dimension) (hc.sub hd)
    intro m i r hr
    let q := (Homogeneous.frame S.dimension m).vec i
    have hq : Solid m q := (Homogeneous.frame S.dimension m).solid i
    have ht : coeff q (ψ-u) r = coeff q ψ r - coeff q u r := by
      have h₁ : ContinuousOn (fun y => ψ (r • y)) (sphere N) :=
        hc.comp (by fun_prop) (fun _ hy => scale_closed hy hr)
      have h₂ : ContinuousOn (fun y => u (r • y)) (sphere N) :=
        hd.comp (by fun_prop) (fun _ hy => scale_closed hy hr)
      have := ShellPolar.finite S.dim
      have hi := ((hq.reg.continuous.continuousOn.mul h₁).integrableOn_compact
        (μ := (area N).restrict (sphere N)) compact)
      have hj := ((hq.reg.continuous.continuousOn.mul h₂).integrableOn_compact
        (μ := (area N).restrict (sphere N)) compact)
      rw [IntegrableOn,Measure.restrict_restrict_of_subset Subset.rfl] at hi hj
      simp only [coeff,br,avg,Pi.mul_apply,Pi.sub_apply,mul_sub]
      exact integral_sub hi hj
    rw [show (Homogeneous.frame S.dimension m).vec i = q from rfl,ht,sub_eq_zero]
    unfold u
    rw [coeff_lift hr]
    by_cases h : m = l
    · subst m
      exact hb q hq r hr
    rw [S.pure_coeff hl hψ hq h hr,show br q p = 0 from hq.orthogonal hp S.dim h,mul_zero]
    rfl
  exact ⟨p,hp,fun _ hx => sub_eq_zero.mp (hz hx)⟩

end System


end Corner.ShellLevels
