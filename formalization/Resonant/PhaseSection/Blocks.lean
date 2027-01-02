module
public import Resonant.PhaseSection.Second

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

set_option synthInstance.maxHeartbeats 65000 in
lemma blocks (hs : fixed f) (hf : ContDiffAt ℝ ∞ f (θ,0))
    (hz : fderiv ℝ f (θ,0) = 0) (y z : E m × E n) :
    fderiv ℝ (fderiv ℝ f) (θ,0) y z =
      ⟪fderiv ℝ (gradient (fun t => f (t,0))) θ y.1,z.1⟫ +
      ⟪fderiv ℝ (gradient (fun t => f (θ,t))) 0 y.2,z.2⟫ := by
  have hl := (hasFDerivAt_id (𝕜 := ℝ) θ).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0:E n) θ)
  have hr := (hasFDerivAt_const (𝕜 := ℝ) θ (0:E n)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0:E n))
  have sl : ContDiffAt ℝ ∞ (fun t : E m => (t,(0:E n))) θ :=
    contDiffAt_id.prodMk contDiffAt_const
  have sr : ContDiffAt ℝ ∞ (fun t : E n => (θ,t)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have ht : ContDiffAt ℝ 2 f (θ,0) := hf.of_le (by simp)
  have h₁ := second (u := fun t : E m => (t,(0:E n))) hf sl hz y.1 z.1
  have h₂ := second hf sr hz y.2 z.2
  erw [hl.fderiv] at h₁
  erw [hr.fderiv] at h₂
  erw [Virial.hess_grad ((hf.comp (f := fun t : E m => (t,(0:E n))) θ sl).of_le (by simp)),
      Virial.hess_grad ((hf.comp 0 sr).of_le (by simp))]
  erw [h₁,h₂]
  have rev := ht.isSymmSndFDerivAt (by simp) ((0:E m),y.2) (z.1,0)
  rw [cross hs hf] at rev
  have e (p : E m × E n) : p = (p.1,0) + (0,p.2) := by simp
  conv_lhs =>
    rw [e y,e z]
    simp only [map_add,_root_.add_apply,rev,cross hs hf,add_zero,zero_add]
  rfl

end Corner.PhaseSection
