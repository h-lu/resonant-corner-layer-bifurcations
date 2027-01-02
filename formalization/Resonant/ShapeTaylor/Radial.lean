module
public import Resonant.ShapeTaylor.Increment
public import Resonant.Control.Clock

@[expose] public noncomputable section
namespace Corner.ShapeTaylor
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE
variable {E₀ E₁ E₂ : Plane → ℝ → Line} {A : ℝ → Line} {I : Set ℝ} {S : ℕ → Profile}

structure Radial (K : Set ℝ) (F : Profile) : Prop where
  smooth : ∀ p ∈ Sector K, ContDiffAt ℝ ∞ (Function.uncurry F) (p,0)
  periodic : ∀ ρ ∈ K, ∀ x, F (ρ,x+period) = F (ρ,x)

lemma Radial.derivatives (hf : Radial K F) (j : ℕ) : Radial K (rd F j) := by
  induction j with
  | zero => rwa [rd_zero]
  | succ j ih =>
    rw [rd_succ]
    refine ⟨fun p hp => ?_, fun ρ hr x => congrArg deriv (ih.periodic _ hr x)⟩
    have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun q : Plane × ℝ => rd F j q.1))
        ((p,0),0) := (ih.smooth p hp).comp (f := fun q : (Plane × ℝ) × ℝ => (q.1.1,q.2))
      ((p,0),0) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact (hh.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

lemma Radial.cut (hf : Radial K F) (j : ℕ) :
    SmoothPeriodic K (fun ρ x => iteratedDeriv j (F (ρ,x)) 0) := by
  have h := hf.derivatives j
  intro ρ hr
  exact ⟨fun x => congrFun (h.periodic _ hr x) 0,fun x =>
    (h.smooth (ρ,x) ⟨hr,trivial⟩).comp (f := fun p => (p,0)) (ρ,x)
      (contDiffAt_id.prodMk contDiffAt_const)⟩

def radialPath (F : Profile) : Path := fun p s h => F p (h*s)

lemma Radial.path (hf : Radial K F) (ho : IsOpen K) : Orderly K 0 (radialPath F) := by
  refine ⟨?_,fun j => ?_⟩
  · intro p hp s
    have hs := hf.smooth p hp
    rw [← zero_mul s] at hs
    exact hs.comp (f := fun h => (p,h*s)) 0
      (contDiffAt_const.prodMk (contDiffAt_id.mul contDiffAt_const))
  rw [zero_add]
  have hg := (Growing.monomial ho j).mul (Growing.fixed (hf.cut j)) ho
  rw [add_zero] at hg
  apply hg.congr ho
  intro p _ s
  change iteratedDeriv j (fun h => F p (h*s)) 0 = s^j * iteratedDeriv j (F p) 0
  simp_rw [mul_comm _ s]
  exact Control.scale_center s (F p) j

end Corner.ShapeTaylor
