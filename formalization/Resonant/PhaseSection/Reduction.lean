module
public import Resonant.PhaseSection.Blocks

@[expose] public noncomputable section
namespace Corner.PhaseSection
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open NearZero
variable {θ α : E m} {v y₀ : E n} {Y : E m → E n → E n}
    {P : E m → E n → E k} {γ : E m → E n} {L : E n →L[ℝ] E n}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalGraph
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : E m × E n → ℝ} {U : E m × E n → E k} {W : E k → E k}

structure Sheet (Φ : E k → ℝ) (W : E k → E k) (U : E m × E n → E k) : Prop where
  coord : ∀ θ, ContDiffAt ℝ ∞ U (θ,0)
  bij : ∀ θ, Function.Bijective (fderiv ℝ U (θ,0))
  smooth : ∀ θ, ContDiffAt ℝ ∞ Φ (U (θ,0))
  grad : ∀ θ, gradient Φ (U (θ,0)) = W (U (θ,0))
  normal : fixed (Φ ∘ U)

def energy (Φ : E k → ℝ) (U : E m × E n → E k) := fun θ => Φ (U (θ,0))

namespace Sheet
variable (h : Sheet Φ W U)
include h

lemma regular : ContDiff ℝ ∞ (energy Φ U) := by
  refine contDiff_iff_contDiffAt.mpr fun θ => ?_
  have he : ContDiffAt ℝ ∞ (fun t : E m => (t,(0:E n))) θ :=
    contDiffAt_id.prodMk contDiffAt_const
  exact ((h.smooth θ).comp _ (h.coord θ)).comp (f := fun t : E m => (t,(0:E n))) θ he

lemma critical (θ : E m) : gradient (energy Φ U) θ = 0 ↔ W (U (θ,0)) = 0 := by
  have hf := (h.smooth θ).comp _ (h.coord θ)
  unfold energy
  erw [stationary h.normal hf,← h.grad θ,zero_iff,
    fderiv_comp _ ((h.smooth θ).differentiableAt (by simp))
      ((h.coord θ).differentiableAt (by simp))]
  constructor
  · intro hz
    ext z
    obtain ⟨v,rfl⟩ := (h.bij θ).2 z
    exact DFunLike.congr_fun hz v
  · intro hz
    rw [hz]
    rfl

lemma inertia (hc : gradient (energy Φ U) θ = 0)
    (hn : FiniteInertia (fderiv ℝ (gradient (fun v => Φ (U (θ,v)))) 0) j 0)
    (he : fderiv ℝ W (U (θ,0)) = fderiv ℝ (gradient Φ) (U (θ,0))) :
    ∃ q l, FiniteInertia (fderiv ℝ (gradient (energy Φ U)) θ) q l ∧
      FiniteInertia (fderiv ℝ W (U (θ,0))) (j+q) l := by
  have hz := zero_iff.mp ((h.grad θ).trans ((h.critical θ).mp hc))
  let D := LinearEquiv.ofBijective (fderiv ℝ U (θ,0)).toLinearMap (h.bij θ)
  have hs : PhaseIndex.Split D (fderiv ℝ (gradient Φ) (U (θ,0)))
      (fderiv ℝ (gradient (energy Φ U)) θ)
      (fderiv ℝ (gradient (fun v => Φ (U (θ,v)))) 0) := by
    intro y z
    have hf := (h.smooth θ).comp _ (h.coord θ)
    rw [Virial.hess_grad ((h.smooth θ).of_le (by simp))]
    exact (second (h.smooth θ) (h.coord θ) hz y z).symm.trans
      (blocks h.normal hf ((stationary h.normal hf).mp hc) y z)
  have hi := PhaseIndex.inertia (PhaseIndex.hessian (h.regular.contDiffAt (x := θ)))
  refine ⟨_,_,hi,?_⟩
  rw [he,add_comm j]
  exact hs.inertia_add (PhaseIndex.hessian (h.smooth θ)) hi hn

end Sheet

end Corner.PhaseSection
